module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan-Vanja Boroja, Damjana Kokol Bukovšek,
   Nik Stopar, "When does an infinite ring have a finite compressed commuting graph?",
   arXiv:2411.07358v1, https://arxiv.org/abs/2411.07358v1, DOI:
   https://doi.org/10.1142/s0219498826501483. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07358.SemidirectFinite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Semidirect Product Examples over $\mathbb{Z}[1/2]$ and $\mathbb{Z}$

Explicit semidirect product decompositions and unital compressed commuting graphs for the quotient
ring $\mathbb{Z}[x]/(3(2x-1), (2x-1)^2)$ and the noncommutative ring
$\mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `ZeroMulZMod3`, `quotientIdealSemidirectThreeEquiv`, `ker_semidirectThreeProj_iff`,
  `unitalCompressedCommutingGraph_quotientIdealSemidirectThree`:
  $\mathbb{Z}[x]/(3(2x-1), (2x-1)^2) \simeq \mathbb{Z}[1/2] \ltimes I$ ($|I| = 3$, zero
  multiplication, $1/2$ acting as negation) and $\Lambda^1(R) \simeq K^\circ_4$.
* `IntSemidirectRing`, `compressedCommutingGraphIsoIntSemidirect`, `UpperTriangular2F2`,
  `unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2`,
  `natCard_unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2`:
  $\Lambda(I) \simeq \Lambda^1(\mathbb{Z} \ltimes I)$ and
  $\Lambda^1(\mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)) \simeq K^\circ_2 \vee (3 K^\circ_2)$,
  showing tightness of $|V(\Lambda^1(\mathbb{Z} \ltimes I))| \le |V(\Lambda^1(\mathbb{Z}))| |I|$.

## Source correspondence

* `part2_arXiv.tex`, Section 5 (`\label{sec:unital}`):
  first example ($\mathbb{Z}[x]/(3(2x-1), (2x-1)^2)$), `\label{ex:T_2}`, and Figure
  `\label{fig:upper}` (`Z_semi_T.pdf`).
-/

@[expose] public section

namespace Papers.arxiv_2411_07358

universe u v

open scoped Polynomial

/-! ### Section 5, Example 1: $\mathbb{Z}[x]/(3(2x-1), (2x-1)^2)$ -/

section ExampleSemidirectThree

/-- The three-element ring $I$ with underlying additive group $\mathbb{Z}_3$ and zero
multiplication ($x \cdot y = 0$ for all $x, y \in I$). -/
@[ext]
structure ZeroMulZMod3 where
  /-- The underlying residue class in $\mathbb{Z}_3$. -/
  val : ZMod 3

namespace ZeroMulZMod3

instance instZero : Zero ZeroMulZMod3 := ⟨⟨0⟩⟩
instance instAdd : Add ZeroMulZMod3 := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance instNeg : Neg ZeroMulZMod3 := ⟨fun a ↦ ⟨-a.val⟩⟩
instance instSub : Sub ZeroMulZMod3 := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance instMul : Mul ZeroMulZMod3 := ⟨fun _ _ ↦ ⟨0⟩⟩

@[simp] theorem zero_val : (0 : ZeroMulZMod3).val = 0 := rfl
@[simp] theorem add_val (a b : ZeroMulZMod3) : (a + b).val = a.val + b.val := rfl
@[simp] theorem neg_val (a : ZeroMulZMod3) : (-a).val = -a.val := rfl
@[simp] theorem sub_val (a b : ZeroMulZMod3) : (a - b).val = a.val - b.val := rfl
@[simp] theorem mul_val (a b : ZeroMulZMod3) : (a * b).val = 0 := rfl

instance instAddCommGroup : AddCommGroup ZeroMulZMod3 where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext; change (0 : ℕ) • a.val = 0; simp
  nsmul_succ n a := by ext; change (n + 1) • a.val = n • a.val + a.val; rw [succ_nsmul]
  zsmul k a := ⟨k • a.val⟩
  zsmul_zero' a := by ext; change (0 : ℤ) • a.val = 0; simp
  zsmul_succ' n a := by
    ext; change (n.succ : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext; change (Int.negSucc n) • a.val = -((n.succ : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext; simp
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  add_comm a b := by ext; simp [add_comm]

@[simp] theorem nsmul_val (n : ℕ) (a : ZeroMulZMod3) : (n • a).val = n • a.val := rfl
@[simp] theorem zsmul_val (k : ℤ) (a : ZeroMulZMod3) : (k • a).val = k • a.val := rfl

instance instNonUnitalRing : NonUnitalRing ZeroMulZMod3 where
  left_distrib _ _ _ := by ext; simp
  right_distrib _ _ _ := by ext; simp
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  mul_assoc _ _ _ := by ext; simp

/-- Equivalence between `ZeroMulZMod3` and `ZMod 3`. -/
def equivZMod3 : ZeroMulZMod3 ≃ ZMod 3 where
  toFun := ZeroMulZMod3.val
  invFun x := ⟨x⟩
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

@[simp] theorem equivZMod3_apply (a : ZeroMulZMod3) : equivZMod3 a = a.val := rfl
@[simp] theorem equivZMod3_symm_apply (x : ZMod 3) : equivZMod3.symm x = ⟨x⟩ := rfl

instance instFintype : Fintype ZeroMulZMod3 :=
  Fintype.ofEquiv (ZMod 3) equivZMod3.symm

instance instDecidableEq : DecidableEq ZeroMulZMod3 :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ZeroMulZMod3.ext_iff.symm

/-- `ZeroMulZMod3` has `Fintype.card` equal to `3`. -/
theorem fintype_card : Fintype.card ZeroMulZMod3 = 3 := by
  rw [Fintype.card_congr equivZMod3, ZMod.card]

/-- `ZeroMulZMod3` has `Nat.card` equal to `3`. -/
theorem natCard : Nat.card ZeroMulZMod3 = 3 := by
  rw [Nat.card_eq_fintype_card, fintype_card]

end ZeroMulZMod3

/-- The unique unital ring homomorphism $\mathbb{Z}[1/2] \to+* \mathbb{Z}_3$ sending $1/2$ to
$-1 = 2 \in \mathbb{Z}_3$. -/
noncomputable def localizationAwayTwoToZMod3 : Localization.Away (2 : ℤ) →+* ZMod 3 :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom (ZMod 3))
    (by refine ⟨⟨2, 2, by decide, by decide⟩, rfl⟩)

/-- `localizationAwayTwoToZMod3` restricts to the canonical reduction modulo `3` on `ℤ`. -/
theorem localizationAwayTwoToZMod3_intCast (n : ℤ) :
    localizationAwayTwoToZMod3 (algebraMap ℤ (Localization.Away (2 : ℤ)) n) = (n : ZMod 3) :=
  IsLocalization.Away.lift_eq (2 : ℤ) (g := Int.castRingHom (ZMod 3)) _ n

/-- `localizationAwayTwoToZMod3` maps $1/2 \in \mathbb{Z}[1/2]$ to $-1 \in \mathbb{Z}_3$. -/
@[simp]
theorem localizationAwayTwoToZMod3_halfAwayTwo :
    localizationAwayTwoToZMod3 halfAwayTwo = -1 := by
  have h : (2 : ZMod 3) * localizationAwayTwoToZMod3 halfAwayTwo = 1 := by
    have h2 : localizationAwayTwoToZMod3 (2 : Localization.Away (2 : ℤ)) = 2 := by
      simpa using map_ofNat localizationAwayTwoToZMod3 2
    rw [← h2, ← map_mul, two_mul_halfAwayTwo, map_one]
  generalize localizationAwayTwoToZMod3 halfAwayTwo = c at h ⊢
  revert c h
  decide

/-- The two-sided $\mathbb{Z}[1/2]$-ring structure on `ZeroMulZMod3` where $1/2$ acts from both
sides as $i \mapsto -i$. -/
noncomputable scoped instance instTwoSidedZRingLocalizationAwayTwoZeroMulZMod3 :
    TwoSidedZRing (Localization.Away (2 : ℤ)) ZeroMulZMod3 where
  lsmul z x := ⟨localizationAwayTwoToZMod3 z * x.val⟩
  rsmul x z := ⟨x.val * localizationAwayTwoToZMod3 z⟩
  add_lsmul z₁ z₂ x := by ext; simp [map_add, add_mul]
  lsmul_add z x₁ x₂ := by ext; simp [mul_add]
  mul_lsmul z₁ z₂ x := by ext; simp [map_mul, mul_assoc]
  rsmul_add x z₁ z₂ := by ext; simp [map_add, mul_add]
  add_rsmul x₁ x₂ z := by ext; simp [add_mul]
  rsmul_mul x z₁ z₂ := by ext; simp [map_mul, mul_assoc]
  lsmul_rsmul z₁ x z₂ := by ext; simp [mul_assoc]
  lsmul_mul_assoc z x₁ x₂ := by ext; simp
  mul_lsmul_eq_rsmul_mul x₁ z x₂ := by ext; simp
  mul_rsmul_assoc x₁ x₂ z := by ext; simp

/-- Left action of `1` on `ZeroMulZMod3` is the identity. -/
@[simp]
theorem lsmul_one_zeroMulZMod3 (x : ZeroMulZMod3) :
    TwoSidedZRing.lsmul (1 : Localization.Away (2 : ℤ)) x = x := by
  ext; change localizationAwayTwoToZMod3 1 * x.val = x.val; simp

/-- Right action of `1` on `ZeroMulZMod3` is the identity. -/
@[simp]
theorem rsmul_one_zeroMulZMod3 (x : ZeroMulZMod3) :
    TwoSidedZRing.rsmul x (1 : Localization.Away (2 : ℤ)) = x := by
  ext; change x.val * localizationAwayTwoToZMod3 1 = x.val; simp

/-- Left action of $1/2 \in \mathbb{Z}[1/2]$ on `ZeroMulZMod3` negates every element. -/
@[simp]
theorem lsmul_halfAwayTwo_zeroMulZMod3 (x : ZeroMulZMod3) :
    TwoSidedZRing.lsmul halfAwayTwo x = -x := by
  ext; change localizationAwayTwoToZMod3 halfAwayTwo * x.val = -x.val; simp

/-- Right action of $1/2 \in \mathbb{Z}[1/2]$ on `ZeroMulZMod3` negates every element. -/
@[simp]
theorem rsmul_halfAwayTwo_zeroMulZMod3 (x : ZeroMulZMod3) :
    TwoSidedZRing.rsmul x halfAwayTwo = -x := by
  ext; change x.val * localizationAwayTwoToZMod3 halfAwayTwo = -x.val; simp

/-- `e = 0` satisfies `IsUnitalSemidirect (Localization.Away (2 : ℤ)) ZeroMulZMod3 0`. -/
theorem isUnitalSemidirect_zero_zeroMulZMod3 :
    IsUnitalSemidirect (Localization.Away (2 : ℤ)) ZeroMulZMod3 0 :=
  ⟨rfl, fun x ↦ ⟨by simp, by simp⟩⟩

/-- The unital semidirect product $\mathbb{Z}[1/2] \ltimes I$, where $I$ is the three-element
zero-multiplication ring and $1/2$ acts as negation. -/
abbrev SemidirectThreeRing : Type :=
  UnitalRingSemidirectProduct (Localization.Away (2 : ℤ)) ZeroMulZMod3 0
    isUnitalSemidirect_zero_zeroMulZMod3

/-- The unital semidirect product $\mathbb{Z}[1/2] \ltimes I$ is commutative. -/
theorem semidirectThreeRing_commute (a b : SemidirectThreeRing) : Commute a b := by
  rw [commute_iff_eq]
  apply RingSemidirectProduct.ext
  · exact mul_comm a.fst b.fst
  · change (⟨localizationAwayTwoToZMod3 a.fst * b.snd.val⟩ : ZeroMulZMod3) +
        ⟨a.snd.val * localizationAwayTwoToZMod3 b.fst⟩ + a.snd * b.snd =
      ⟨localizationAwayTwoToZMod3 b.fst * a.snd.val⟩ +
        ⟨b.snd.val * localizationAwayTwoToZMod3 a.fst⟩ + b.snd * a.snd
    ext; simp only [ZeroMulZMod3.add_val, ZeroMulZMod3.mul_val, add_zero]; ring

/-- The ideal $(3(2x-1), (2x-1)^2) \subset \mathbb{Z}[x]$. -/
noncomputable def idealSemidirectThree : Ideal ℤ[X] :=
  Ideal.span ({3 * (2 * Polynomial.X - 1), (2 * Polynomial.X - 1) ^ 2} : Set ℤ[X])

/-- The canonical surjection $g : \mathbb{Z}[x]/(3(2x-1), (2x-1)^2) \to+* \mathbb{Z}[1/2]$
sending $p(x) + J \mapsto p(1/2)$. -/
noncomputable def semidirectThreeProj :
    (ℤ[X] ⧸ idealSemidirectThree) →+* Localization.Away (2 : ℤ) :=
  let gtilde : ℤ[X] →+* Localization.Away (2 : ℤ) :=
    Polynomial.eval₂RingHom (algebraMap ℤ (Localization.Away (2 : ℤ))) halfAwayTwo
  have hker : idealSemidirectThree ≤ RingHom.ker gtilde := by
    dsimp only [idealSemidirectThree]
    rw [Ideal.span_le]
    rintro p (rfl | rfl) <;>
      simp [gtilde, Polynomial.coe_eval₂RingHom, two_mul_halfAwayTwo]
  Ideal.Quotient.lift idealSemidirectThree gtilde fun _ hp ↦ hker hp

/-- `semidirectThreeProj` maps $x + J$ to $1/2 \in \mathbb{Z}[1/2]$. -/
@[simp]
theorem semidirectThreeProj_mk_X :
    semidirectThreeProj (Ideal.Quotient.mk idealSemidirectThree Polynomial.X) = halfAwayTwo := by
  change Polynomial.eval₂ (algebraMap ℤ (Localization.Away (2 : ℤ))) halfAwayTwo Polynomial.X =
    halfAwayTwo
  simp

lemma semidirectThree_three_mul_twoXSubOne :
    (3 : ℤ[X] ⧸ idealSemidirectThree) *
      (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) = 0 := by
  have hmem : (3 * (2 * Polynomial.X - 1) : ℤ[X]) ∈ idealSemidirectThree :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  simpa [map_mul, map_sub, map_ofNat, map_one] using hq

lemma semidirectThree_twoXSubOne_sq :
    (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) ^ 2 = 0 := by
  have hmem : ((2 * Polynomial.X - 1) ^ 2 : ℤ[X]) ∈ idealSemidirectThree :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  simpa [map_pow, map_mul, map_sub, map_ofNat, map_one] using hq

lemma semidirectThree_two_mul_threeXSubOne :
    (2 : ℤ[X] ⧸ idealSemidirectThree) *
      (3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) = 1 := by
  let xbar := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  calc (2 : ℤ[X] ⧸ idealSemidirectThree) * (3 * xbar - 1) =
        3 * (2 * xbar - 1) + 1 := by ring
    _ = 1 := by rw [semidirectThree_three_mul_twoXSubOne, zero_add]

lemma semidirectThree_threeXSubOne_mul_twoXSubOne :
    (3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) *
      (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) =
    (2 : ℤ[X] ⧸ idealSemidirectThree) *
      (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by
  let xbar := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  have h3 : (3 : ℤ[X] ⧸ idealSemidirectThree) * (2 * xbar - 1) = 0 :=
    semidirectThree_three_mul_twoXSubOne
  have hsq : (2 * xbar - 1) ^ 2 = 0 := semidirectThree_twoXSubOne_sq
  have h2x2 : 2 * xbar ^ 2 + xbar - 1 = 0 := by
    calc 2 * xbar ^ 2 + xbar - 1 = xbar * (3 * (2 * xbar - 1)) - (2 * xbar - 1) ^ 2 := by ring
      _ = 0 := by rw [h3, hsq]; ring
  calc (3 * xbar - 1) * (2 * xbar - 1) =
        3 * (2 * xbar ^ 2 + xbar - 1) + 2 * (2 * xbar - 1) - 2 * (3 * (2 * xbar - 1)) := by ring
    _ = 2 * (2 * xbar - 1) := by rw [h2x2, h3]; ring

/-- The section homomorphism $h : \mathbb{Z}[1/2] \to+* \mathbb{Z}[x]/(3(2x-1), (2x-1)^2)$
sending $1/2 \mapsto 3x - 1 + J$. -/
noncomputable def semidirectThreeSection :
    Localization.Away (2 : ℤ) →+* (ℤ[X] ⧸ idealSemidirectThree) :=
  let s : ℤ[X] ⧸ idealSemidirectThree :=
    3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1
  have hu : IsUnit ((2 : ℤ) : ℤ[X] ⧸ idealSemidirectThree) := by
    refine ⟨⟨2, s, ?_, ?_⟩, by norm_num⟩
    · exact semidirectThree_two_mul_threeXSubOne
    · rw [mul_comm]; exact semidirectThree_two_mul_threeXSubOne
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom (ℤ[X] ⧸ idealSemidirectThree)) hu

/-- `semidirectThreeSection` maps $1/2$ to $3x - 1 + J$. -/
@[simp]
theorem semidirectThreeSection_halfAwayTwo :
    semidirectThreeSection halfAwayTwo =
      3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1 := by
  let R := ℤ[X] ⧸ idealSemidirectThree
  let s : R := 3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1
  have h2 : semidirectThreeSection (2 : Localization.Away (2 : ℤ)) = (2 : R) := by
    simpa using map_ofNat semidirectThreeSection 2
  have hmul : (2 : R) * semidirectThreeSection halfAwayTwo = (2 : R) * s := by
    calc (2 : R) * semidirectThreeSection halfAwayTwo =
          semidirectThreeSection ((2 : Localization.Away (2 : ℤ)) * halfAwayTwo) := by
            rw [map_mul, h2]
      _ = 1 := by rw [two_mul_halfAwayTwo, map_one]
      _ = (2 : R) * s := semidirectThree_two_mul_threeXSubOne.symm
  calc semidirectThreeSection halfAwayTwo =
        s * ((2 : R) * semidirectThreeSection halfAwayTwo) := by
          rw [← mul_assoc, mul_comm s, semidirectThree_two_mul_threeXSubOne, one_mul]
    _ = s := by rw [hmul, ← mul_assoc, mul_comm s, semidirectThree_two_mul_threeXSubOne, one_mul]

/-- `semidirectThreeSection` is a right inverse to `semidirectThreeProj`:
$g \circ h = \mathrm{id}$. -/
@[simp]
theorem semidirectThreeProj_comp_section (z : Localization.Away (2 : ℤ)) :
    semidirectThreeProj (semidirectThreeSection z) = z := by
  have heq : semidirectThreeProj.comp semidirectThreeSection =
      RingHom.id (Localization.Away (2 : ℤ)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
    ext n; simp [semidirectThreeSection]
  exact DFunLike.congr_fun heq z

/-- Evaluation homomorphism $\mathbb{Z}[x]/(3(2x-1), (2x-1)^2) \to+* \mathbb{Z}_9$ sending
$x \mapsto 2$. -/
noncomputable def semidirectThreeToZMod9 :
    (ℤ[X] ⧸ idealSemidirectThree) →+* ZMod 9 :=
  let ev : ℤ[X] →+* ZMod 9 :=
    Polynomial.eval₂RingHom (Int.castRingHom (ZMod 9)) 2
  have hker : idealSemidirectThree ≤ RingHom.ker ev := by
    dsimp only [idealSemidirectThree]
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [ev, Polynomial.coe_eval₂RingHom, map_mul, map_sub, map_one,
        Polynomial.eval₂_X, Polynomial.eval₂_ofNat]; decide
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [ev, Polynomial.coe_eval₂RingHom, map_pow, map_sub, map_mul, map_one,
        Polynomial.eval₂_X, Polynomial.eval₂_ofNat]; decide
  Ideal.Quotient.lift idealSemidirectThree ev fun _ hp ↦ hker hp

lemma semidirectThree_intCast_mul_twoXSubOne (n : ℤ) :
    ((n : ℤ) : ℤ[X] ⧸ idealSemidirectThree) *
        (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) =
      (((n : ZMod 3).val : ℤ) : ℤ[X] ⧸ idealSemidirectThree) *
        (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by
  let R := ℤ[X] ⧸ idealSemidirectThree
  let e₀ : R := 2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1
  have hz3 : ((n - ((n : ZMod 3).val : ℤ) : ℤ) : ZMod 3) = 0 := by simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - ((n : ZMod 3).val : ℤ)) 3).mp hz3
  have h3 : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [h3] at hk
  have hdiv : n = ((n : ZMod 3).val : ℤ) + 3 * k := by linarith
  calc ((n : ℤ) : R) * e₀ = (((n : ZMod 3).val : ℤ) : R) * e₀ + (k : R) * ((3 : R) * e₀) := by
        conv_lhs => rw [hdiv]
        push_cast; ring
    _ = (((n : ZMod 3).val : ℤ) : R) * e₀ := by
        rw [semidirectThree_three_mul_twoXSubOne, mul_zero, add_zero]

lemma semidirectThreeSection_mul_twoXSubOne (z : Localization.Away (2 : ℤ)) :
    semidirectThreeSection z * (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) =
      ((localizationAwayTwoToZMod3 z).val : ℤ[X] ⧸ idealSemidirectThree) *
        (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by
  let R := ℤ[X] ⧸ idealSemidirectThree
  let e₀ : R := 2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1
  have hmod3 : ∀ a b : ZMod 3, a = b → ((a.val : ℤ) : R) * e₀ = ((b.val : ℤ) : R) * e₀ := by
    rintro a _ rfl; rfl
  have hval_cast : ∀ u : ZMod 3, ((u.val : ℤ) : ZMod 3) = u := by
    intro u; rcases u with ⟨_ | _ | _ | u, hu⟩
    · rfl
    · rfl
    · rfl
    · simp only [Nat.add_assoc] at hu; omega
  obtain ⟨k, n, hk⟩ := IsLocalization.Away.surj (S := Localization.Away (2 : ℤ)) (2 : ℤ) z
  have h2eq : algebraMap ℤ (Localization.Away (2 : ℤ)) 2 = 2 := by simp
  rw [h2eq] at hk
  have hz_eq : z = algebraMap ℤ (Localization.Away (2 : ℤ)) n * halfAwayTwo ^ k := by
    have hmul : (2 : Localization.Away (2 : ℤ)) ^ k * z =
        (2 : Localization.Away (2 : ℤ)) ^ k *
          (algebraMap ℤ (Localization.Away (2 : ℤ)) n * halfAwayTwo ^ k) := by
      calc (2 : Localization.Away (2 : ℤ)) ^ k * z = z * (2 : Localization.Away (2 : ℤ)) ^ k :=
            mul_comm _ _
        _ = algebraMap ℤ (Localization.Away (2 : ℤ)) n := hk
        _ = algebraMap ℤ (Localization.Away (2 : ℤ)) n *
              ((2 : Localization.Away (2 : ℤ)) * halfAwayTwo) ^ k := by
            rw [two_mul_halfAwayTwo, one_pow, mul_one]
        _ = (2 : Localization.Away (2 : ℤ)) ^ k *
              (algebraMap ℤ (Localization.Away (2 : ℤ)) n * halfAwayTwo ^ k) := by
            rw [mul_pow]; ring
    have hu : IsUnit ((2 : Localization.Away (2 : ℤ)) ^ k) := by
      rw [← h2eq]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)).pow k
    exact hu.mul_left_cancel hmul
  have hpow_step : ∀ j : ℕ, (semidirectThreeSection halfAwayTwo) ^ j * e₀ =
      ((((-1 : ZMod 3) ^ j).val : ℤ) : R) * e₀ := by
    intro j
    induction j with
    | zero =>
      have h1 : ((((-1 : ZMod 3) ^ 0).val : ℤ) : R) = 1 := rfl
      rw [pow_zero, one_mul, h1, one_mul]
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih]
      have hcomm : semidirectThreeSection halfAwayTwo *
          (((((-1 : ZMod 3) ^ j).val : ℤ) : R) * e₀) =
          (((((-1 : ZMod 3) ^ j).val : ℤ) : R)) * (semidirectThreeSection halfAwayTwo * e₀) := by
        ring
      rw [hcomm, semidirectThreeSection_halfAwayTwo]
      change (((((-1 : ZMod 3) ^ j).val : ℤ) : R)) *
        ((3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) * e₀) = _
      rw [semidirectThree_threeXSubOne_mul_twoXSubOne]
      have h2eq' : (((((-1 : ZMod 3) ^ j).val : ℤ) : R)) * ((2 : R) * e₀) =
          ((((-1 : ZMod 3) ^ j).val * 2 : ℤ) : R) * e₀ := by push_cast; ring
      rw [h2eq', semidirectThree_intCast_mul_twoXSubOne]
      refine hmod3 _ _ ?_
      push_cast; rw [pow_succ']
      generalize (-1 : ZMod 3) ^ j = u; revert u; decide
  rw [hz_eq, map_mul, map_pow, mul_assoc, hpow_step k]
  have hsec_n : semidirectThreeSection (algebraMap ℤ (Localization.Away (2 : ℤ)) n) = (n : R) := by
    simp [semidirectThreeSection]
  rw [hsec_n]
  have hmul_int : (n : R) * (((((-1 : ZMod 3) ^ k).val : ℤ) : R) * e₀) =
      ((n * (((-1 : ZMod 3) ^ k).val : ℤ) : ℤ) : R) * e₀ := by push_cast; ring
  rw [hmul_int, semidirectThree_intCast_mul_twoXSubOne]
  refine hmod3 _ _ ?_
  simp only [map_mul, map_pow, localizationAwayTwoToZMod3_intCast,
    localizationAwayTwoToZMod3_halfAwayTwo, Int.cast_mul, hval_cast]

/-- Constructor for `SemidirectThreeRing`. -/
noncomputable def mkS3 (z : Localization.Away (2 : ℤ)) (c : ZeroMulZMod3) : SemidirectThreeRing :=
  UnitalRingSemidirectProduct.mk z c

@[simp] theorem mkS3_fst (z : Localization.Away (2 : ℤ)) (c : ZeroMulZMod3) :
    (mkS3 z c).fst = z := rfl
@[simp] theorem mkS3_snd (z : Localization.Away (2 : ℤ)) (c : ZeroMulZMod3) :
    (mkS3 z c).snd = c := rfl

/-- Explicit inverse homomorphism $\mathbb{Z}[1/2] \ltimes I \to+* \mathbb{Z}[x]/J$. -/
noncomputable def semidirectThreeEmbed :
    SemidirectThreeRing →+* (ℤ[X] ⧸ idealSemidirectThree) := by
  let R := ℤ[X] ⧸ idealSemidirectThree
  let e₀ : R := 2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1
  have hmod3 : ∀ a b : ZMod 3, a = b → ((a.val : ℤ) : R) * e₀ = ((b.val : ℤ) : R) * e₀ := by
    rintro a _ rfl; rfl
  have hval_cast : ∀ u : ZMod 3, ((u.val : ℤ) : ZMod 3) = u := by
    intro u; rcases u with ⟨_ | _ | _ | u, hu⟩
    · rfl
    · rfl
    · rfl
    · simp only [Nat.add_assoc] at hu; omega
  exact
    { toFun := fun p ↦ semidirectThreeSection p.fst + ((p.snd.val.val : ℤ) : R) * e₀
      map_one' := by change semidirectThreeSection 1 + ((0 : ℤ) : R) * e₀ = 1; simp
      map_mul' := fun p q ↦ by
        have hfst : (p * q).fst = p.fst * q.fst := rfl
        have hsnd : (p * q).snd.val =
            localizationAwayTwoToZMod3 p.fst * q.snd.val +
              p.snd.val * localizationAwayTwoToZMod3 q.fst + 0 := rfl
        rw [hfst, hsnd, map_mul]
        have hl : semidirectThreeSection p.fst * (((q.snd.val.val : ℤ) : R) * e₀) =
            (((((localizationAwayTwoToZMod3 p.fst * q.snd.val).val : ℤ) : R))) * e₀ := by
          calc semidirectThreeSection p.fst * (((q.snd.val.val : ℤ) : R) * e₀) =
                ((q.snd.val.val : ℤ) : R) * (semidirectThreeSection p.fst * e₀) := by ring
            _ = (((q.snd.val.val : ℤ) * ((localizationAwayTwoToZMod3 p.fst).val : ℤ) : ℤ) : R) *
                  e₀ := by
                rw [semidirectThreeSection_mul_twoXSubOne]; push_cast; ring
            _ = (((((localizationAwayTwoToZMod3 p.fst * q.snd.val).val : ℤ) : R))) * e₀ := by
                rw [semidirectThree_intCast_mul_twoXSubOne]; refine hmod3 _ _ ?_
                simp only [Int.cast_mul, hval_cast]; ring
        have hr : (((p.snd.val.val : ℤ) : R) * e₀) * semidirectThreeSection q.fst =
            (((((p.snd.val * localizationAwayTwoToZMod3 q.fst).val : ℤ) : R))) * e₀ := by
          calc (((p.snd.val.val : ℤ) : R) * e₀) * semidirectThreeSection q.fst =
                ((p.snd.val.val : ℤ) : R) * (semidirectThreeSection q.fst * e₀) := by ring
            _ = (((p.snd.val.val : ℤ) * ((localizationAwayTwoToZMod3 q.fst).val : ℤ) : ℤ) : R) *
                  e₀ := by
                rw [semidirectThreeSection_mul_twoXSubOne]; push_cast; ring
            _ = (((((p.snd.val * localizationAwayTwoToZMod3 q.fst).val : ℤ) : R))) * e₀ := by
                rw [semidirectThree_intCast_mul_twoXSubOne]; refine hmod3 _ _ ?_
                simp only [Int.cast_mul, hval_cast]
        have hzero_mod3 : ∀ m : ℤ, (m : ZMod 3) = 0 → ((m : ℤ) : R) * e₀ = 0 := by
          intro m hm
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
          rcases hm with ⟨k, rfl⟩
          calc ((3 * k : ℤ) : R) * e₀ = (k : R) * (3 * e₀) := by push_cast; ring
            _ = 0 := by rw [semidirectThree_three_mul_twoXSubOne, mul_zero]
        have hsum : (((localizationAwayTwoToZMod3 p.fst * q.snd.val +
                p.snd.val * localizationAwayTwoToZMod3 q.fst + 0).val : ℤ) : R) * e₀ =
              (((((localizationAwayTwoToZMod3 p.fst * q.snd.val).val : ℤ) : R))) * e₀ +
                (((((p.snd.val * localizationAwayTwoToZMod3 q.fst).val : ℤ) : R))) * e₀ := by
          rw [add_zero]
          set u := localizationAwayTwoToZMod3 p.fst * q.snd.val
          set v := p.snd.val * localizationAwayTwoToZMod3 q.fst
          have hdvd : ((((u + v).val : ℤ) - ((u.val : ℤ) + (v.val : ℤ)) : ℤ) : ZMod 3) = 0 := by
            simp
          have hdiff := hzero_mod3 _ hdvd
          push_cast at hdiff
          calc ((u + v).val : R) * e₀ =
                (((u + v).val : R) - ((u.val : R) + (v.val : R))) * e₀ +
                  ((u.val : R) * e₀ + (v.val : R) * e₀) := by ring
            _ = (u.val : R) * e₀ + (v.val : R) * e₀ := by rw [hdiff, zero_add]
        have he0_prod :
            (((p.snd.val.val : ℤ) : R) * e₀) * (((q.snd.val.val : ℤ) : R) * e₀) = 0 := by
          calc (((p.snd.val.val : ℤ) : R) * e₀) * (((q.snd.val.val : ℤ) : R) * e₀) =
                ((p.snd.val.val : ℤ) : R) * ((q.snd.val.val : ℤ) : R) * e₀ ^ 2 := by ring
            _ = 0 := by rw [semidirectThree_twoXSubOne_sq, mul_zero]
        calc semidirectThreeSection p.fst * semidirectThreeSection q.fst +
              (((localizationAwayTwoToZMod3 p.fst * q.snd.val +
                p.snd.val * localizationAwayTwoToZMod3 q.fst + 0).val : ℤ) : R) * e₀ =
            semidirectThreeSection p.fst * semidirectThreeSection q.fst +
              (((((localizationAwayTwoToZMod3 p.fst * q.snd.val).val : ℤ) : R))) * e₀ +
              (((((p.snd.val * localizationAwayTwoToZMod3 q.fst).val : ℤ) : R))) * e₀ + 0 := by
              rw [hsum]; abel
          _ = (semidirectThreeSection p.fst + ((p.snd.val.val : ℤ) : R) * e₀) *
                (semidirectThreeSection q.fst + ((q.snd.val.val : ℤ) : R) * e₀) := by
              rw [← hl, ← hr, ← he0_prod]; ring
      map_zero' := by change semidirectThreeSection 0 + ((0 : ℤ) : R) * e₀ = 0; simp
      map_add' := fun p q ↦ by
        have hfst : (p + q).fst = p.fst + q.fst := rfl
        have hsnd : (p + q).snd.val = p.snd.val + q.snd.val := rfl
        rw [hfst, hsnd, map_add]
        have hsum : (((p.snd.val + q.snd.val).val : ℤ) : R) * e₀ =
            ((p.snd.val.val : ℤ) : R) * e₀ + ((q.snd.val.val : ℤ) : R) * e₀ := by
          have hdvd : ((((p.snd.val + q.snd.val).val : ℤ) -
              ((p.snd.val.val : ℤ) + (q.snd.val.val : ℤ)) : ℤ) : ZMod 3) = 0 := by
            simp
          have hdiff : (((((p.snd.val + q.snd.val).val : ℤ) -
              ((p.snd.val.val : ℤ) + (q.snd.val.val : ℤ)) : ℤ) : R)) * e₀ = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
            rcases hdvd with ⟨k, hk⟩
            rw [hk]; push_cast
            calc ((3 : R) * (k : R)) * e₀ = (k : R) * (3 * e₀) := by ring
              _ = 0 := by rw [semidirectThree_three_mul_twoXSubOne, mul_zero]
          push_cast at hdiff
          calc ((p.snd.val + q.snd.val).val : R) * e₀ =
                (((p.snd.val + q.snd.val).val : R) -
                  ((p.snd.val.val : R) + (q.snd.val.val : R))) * e₀ +
                  ((p.snd.val.val : R) * e₀ + (q.snd.val.val : R) * e₀) := by ring
            _ = (p.snd.val.val : R) * e₀ + (q.snd.val.val : R) * e₀ := by rw [hdiff, zero_add]
        rw [hsum]; abel }

/-- Explicit unital ring isomorphism
$\mathbb{Z}[x]/(3(2x-1), (2x-1)^2) \simeq+* \mathbb{Z}[1/2] \ltimes I$, where $I$ is the
three-element zero-multiplication ring and $1/2$ acts as $i \mapsto -i$. -/
noncomputable def quotientIdealSemidirectThreeEquiv :
    (ℤ[X] ⧸ idealSemidirectThree) ≃+* SemidirectThreeRing := by
  let R := ℤ[X] ⧸ idealSemidirectThree
  let xbar : R := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  let e₀ : R := 2 * xbar - 1
  have hxbar_image : semidirectThreeEmbed (mkS3 halfAwayTwo ⟨2⟩) = xbar := by
    dsimp only [semidirectThreeEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mkS3_fst, mkS3_snd]
    rw [semidirectThreeSection_halfAwayTwo]
    have hval2 : ((2 : ZMod 3).val : ℤ) = 2 := rfl
    rw [hval2]
    calc (3 * xbar - 1) + ((2 : ℤ) : R) * e₀ = xbar + 3 * (2 * xbar - 1) := by dsimp [e₀]; ring
      _ = xbar := by rw [semidirectThree_three_mul_twoXSubOne, add_zero]
  refine (RingEquiv.ofBijective semidirectThreeEmbed ⟨?_, ?_⟩).symm
  · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro p hp; rw [Ideal.mem_bot]
    have hp0 : semidirectThreeEmbed p = 0 := hp
    dsimp only [semidirectThreeEmbed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hp0
    have hfst : p.fst = 0 := by
      have hg := congrArg semidirectThreeProj hp0
      have he₀_proj : semidirectThreeProj e₀ = 0 := by
        simp only [e₀, xbar, map_sub, map_mul, map_ofNat, map_one, semidirectThreeProj_mk_X,
          two_mul_halfAwayTwo, sub_self]
      rw [map_add semidirectThreeProj, semidirectThreeProj_comp_section,
        map_mul semidirectThreeProj, he₀_proj, mul_zero, add_zero,
        map_zero semidirectThreeProj] at hg
      exact hg
    have hsnd : p.snd = 0 := by
      rw [hfst, map_zero, zero_add] at hp0
      have hz9 := congrArg semidirectThreeToZMod9 hp0
      rw [Int.cast_natCast, map_mul, map_natCast, map_zero] at hz9
      have he₀_z9 : semidirectThreeToZMod9 e₀ = 3 := by
        have hx_z9 : semidirectThreeToZMod9 xbar = 2 := by
          change Polynomial.eval₂ (Int.castRingHom (ZMod 9)) 2 Polynomial.X = 2; simp
        simp only [e₀, map_sub, map_mul, map_ofNat, map_one, hx_z9]; decide
      rw [he₀_z9] at hz9
      ext; change p.snd.val = 0
      generalize p.snd.val = u at hz9 ⊢
      fin_cases u <;> first | rfl | exact absurd hz9 (by decide)
    exact RingSemidirectProduct.ext hfst hsnd
  · intro r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hxbar_mem : xbar ∈ semidirectThreeEmbed.range := ⟨mkS3 halfAwayTwo ⟨2⟩, hxbar_image⟩
    change Ideal.Quotient.mk idealSemidirectThree P ∈ semidirectThreeEmbed.range
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, eq_intCast Polynomial.C, map_mul, map_pow,
        map_intCast]
      exact mul_mem (intCast_mem semidirectThreeEmbed.range a) (pow_mem hxbar_mem k)

/-- Evaluation of `quotientIdealSemidirectThreeEquiv.symm` on `(z, c)`. -/
@[simp] theorem quotientIdealSemidirectThreeEquiv_symm_apply
    (z : Localization.Away (2 : ℤ)) (c : ZeroMulZMod3) :
    quotientIdealSemidirectThreeEquiv.symm (mkS3 z c) =
      semidirectThreeSection z +
        ((c.val.val : ℤ) : ℤ[X] ⧸ idealSemidirectThree) *
          (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by
  change semidirectThreeEmbed (mkS3 z c) = _
  dsimp only [semidirectThreeEmbed, mkS3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mkS3_fst, mkS3_snd]
  rfl

/-- `quotientIdealSemidirectThreeEquiv` maps $x + J$ to $(1/2, 2)$. -/
@[simp] theorem quotientIdealSemidirectThreeEquiv_mk_X :
    quotientIdealSemidirectThreeEquiv (Ideal.Quotient.mk idealSemidirectThree Polynomial.X) =
      mkS3 halfAwayTwo ⟨2⟩ := by
  apply quotientIdealSemidirectThreeEquiv.symm.injective
  simp only [RingEquiv.symm_apply_apply, quotientIdealSemidirectThreeEquiv_symm_apply,
    semidirectThreeSection_halfAwayTwo]
  have hval2 : ((2 : ZMod 3).val : ℤ) = 2 := rfl
  rw [hval2]
  calc Ideal.Quotient.mk idealSemidirectThree Polynomial.X =
        Ideal.Quotient.mk idealSemidirectThree Polynomial.X +
          3 * (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by
          rw [semidirectThree_three_mul_twoXSubOne, add_zero]
    _ = 3 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1 +
          ((2 : ℤ) : ℤ[X] ⧸ idealSemidirectThree) *
            (2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1) := by ring

/-- The kernel of $g : \mathbb{Z}[x]/J \to+* \mathbb{Z}[1/2]$ is $\{J, 2x-1 + J, 4x-2 + J\}$. -/
theorem ker_semidirectThreeProj_iff (r : ℤ[X] ⧸ idealSemidirectThree) :
    semidirectThreeProj r = 0 ↔
      r = 0 ∨
        r = 2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1 ∨
        r = 4 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 2 := by
  let xbar := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  obtain ⟨p, rfl⟩ := quotientIdealSemidirectThreeEquiv.symm.surjective r
  obtain ⟨z, c, rfl⟩ : ∃ (z : Localization.Away (2 : ℤ)) (c : ZMod 3),
      p = mkS3 z ⟨c⟩ := ⟨p.fst, p.snd.val, rfl⟩
  rw [quotientIdealSemidirectThreeEquiv_symm_apply, map_add, semidirectThreeProj_comp_section,
    map_mul]
  have he₀ : semidirectThreeProj (2 * xbar - 1) = 0 := by
    simp only [xbar, map_sub, map_mul, map_ofNat, map_one, semidirectThreeProj_mk_X,
      two_mul_halfAwayTwo, sub_self]
  rw [he₀, mul_zero, add_zero]
  constructor
  · rintro rfl; rw [map_zero, zero_add]
    rcases c with ⟨_ | _ | _ | c, hc⟩
    · left
      have h0 : (({ val := ⟨0, hc⟩ } : ZeroMulZMod3).val.val : ℤ) = 0 := rfl
      rw [h0, Int.cast_zero, zero_mul]
    · right; left; change ((1 : ℤ) : ℤ[X] ⧸ idealSemidirectThree) * (2 * xbar - 1) = 2 * xbar - 1
      ring
    · right; right; change ((2 : ℤ) : ℤ[X] ⧸ idealSemidirectThree) * (2 * xbar - 1) = 4 * xbar - 2
      ring
    · simp only [Nat.add_assoc] at hc; omega
  · rintro (h0 | h1 | h2)
    · have h := congrArg semidirectThreeProj h0
      rw [map_add, semidirectThreeProj_comp_section, map_mul, he₀, mul_zero, add_zero,
        map_zero] at h
      exact h
    · have h := congrArg semidirectThreeProj h1
      rw [map_add, semidirectThreeProj_comp_section, map_mul, he₀, mul_zero, add_zero] at h
      exact h
    · have h := congrArg semidirectThreeProj h2
      rw [map_add, semidirectThreeProj_comp_section, map_mul, he₀, mul_zero, add_zero] at h
      have h4 : semidirectThreeProj (4 * xbar - 2) = 0 := by
        simp only [xbar, map_sub, map_mul, map_ofNat, semidirectThreeProj_mk_X]
        calc (4 : Localization.Away (2 : ℤ)) * halfAwayTwo - 2 =
              2 * ((2 : Localization.Away (2 : ℤ)) * halfAwayTwo) - 2 := by ring
          _ = 0 := by rw [two_mul_halfAwayTwo]; ring
      rw [h4] at h; exact h

lemma semidirectThree_closure_one_c2_eq_c1 :
    Subring.closure
        ({UnitalRingSemidirectProduct.mk (1 : Localization.Away (2 : ℤ)) (⟨2⟩ : ZeroMulZMod3)} :
          Set SemidirectThreeRing) =
      Subring.closure
        ({UnitalRingSemidirectProduct.mk (1 : Localization.Away (2 : ℤ)) (⟨1⟩ : ZeroMulZMod3)} :
          Set SemidirectThreeRing) := by
  let y₁ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk 1 ⟨1⟩
  let y₂ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk 1 ⟨2⟩
  have h12 : y₂ = (2 : SemidirectThreeRing) - y₁ := by
    apply RingSemidirectProduct.ext
    · change (1 : Localization.Away (2 : ℤ)) = 2 - 1; norm_num
    · change (⟨2⟩ : ZeroMulZMod3) = 0 - ⟨1⟩; ext; decide
  have h21 : y₁ = (2 : SemidirectThreeRing) - y₂ := by
    apply RingSemidirectProduct.ext
    · change (1 : Localization.Away (2 : ℤ)) = 2 - 1; norm_num
    · change (⟨1⟩ : ZeroMulZMod3) = 0 - ⟨2⟩; ext; decide
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    change y₂ ∈ _; rw [h12]; exact sub_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    change y₁ ∈ _; rw [h21]; exact sub_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)

lemma semidirectThree_closure_half_c1_eq_top :
    Subring.closure
        ({UnitalRingSemidirectProduct.mk halfAwayTwo (⟨1⟩ : ZeroMulZMod3)} :
          Set SemidirectThreeRing) = ⊤ := by
  let y : SemidirectThreeRing := UnitalRingSemidirectProduct.mk halfAwayTwo ⟨1⟩
  have h2 : localizationAwayTwoToZMod3 2 = 2 := by
    simpa using map_ofNat localizationAwayTwoToZMod3 2
  have h02 : mkS3 0 ⟨2⟩ ∈ Subring.closure ({y} : Set SemidirectThreeRing) := by
    have heq : mkS3 0 ⟨2⟩ = (2 : SemidirectThreeRing) * y - 1 := by
      apply RingSemidirectProduct.ext
      · change (0 : Localization.Away (2 : ℤ)) = 2 * halfAwayTwo - 1
        rw [two_mul_halfAwayTwo, sub_self]
      · change (⟨2⟩ : ZeroMulZMod3) =
          ⟨localizationAwayTwoToZMod3 2 * 1⟩ + ⟨0 * localizationAwayTwoToZMod3 halfAwayTwo⟩ + 0 - 0
        ext; simp [h2]
    rw [heq]; exact sub_mem (mul_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)) (one_mem _)
  have h01 : mkS3 0 ⟨1⟩ ∈ Subring.closure ({y} : Set SemidirectThreeRing) := by
    have heq : mkS3 0 ⟨1⟩ = (2 : SemidirectThreeRing) * mkS3 0 ⟨2⟩ := by
      apply RingSemidirectProduct.ext
      · change (0 : Localization.Away (2 : ℤ)) = 2 * 0; ring
      · change (⟨1⟩ : ZeroMulZMod3) =
          ⟨localizationAwayTwoToZMod3 2 * 2⟩ + ⟨0 * localizationAwayTwoToZMod3 0⟩ + 0
        ext; simp only [h2, ZeroMulZMod3.add_val, zero_mul, add_zero]; decide
    rw [heq]; exact mul_mem (ofNat_mem _ 2) h02
  have hh0 : mkS3 halfAwayTwo 0 ∈ Subring.closure ({y} : Set SemidirectThreeRing) := by
    have heq : mkS3 halfAwayTwo 0 = y - mkS3 0 ⟨1⟩ := by
      apply RingSemidirectProduct.ext
      · change halfAwayTwo = halfAwayTwo - 0; ring
      · change (0 : ZeroMulZMod3) = ⟨1⟩ - ⟨1⟩; simp
    rw [heq]; exact sub_mem (Subring.subset_closure rfl) h01
  have hz0 : ∀ z : Localization.Away (2 : ℤ),
      mkS3 z 0 ∈ Subring.closure ({y} : Set SemidirectThreeRing) := by
    intro z
    have hmem : z ∈ Subring.closure ({halfAwayTwo} : Set (Localization.Away (2 : ℤ))) := by
      rcases localizationAway_two_subring_cases z with h1 | h2
      · exact (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (one_mem _)))
          (h1 ▸ Subring.subset_closure rfl)
      · exact h2 ▸ Subring.subset_closure rfl
    induction hmem using Subring.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hh0
    | one => exact one_mem _
    | zero => exact zero_mem _
    | add a b _ _ ha hb =>
      have : mkS3 (a + b) 0 = mkS3 a 0 + mkS3 b 0 := by
        apply RingSemidirectProduct.ext
        · rfl
        · ext; change (0 : ZMod 3) = 0 + 0; ring
      rw [this]; exact add_mem ha hb
    | neg a _ ha =>
      have : mkS3 (-a) 0 = -mkS3 a 0 := by
        apply RingSemidirectProduct.ext
        · rfl
        · ext; change (0 : ZMod 3) = -0; ring
      rw [this]; exact neg_mem ha
    | mul a b _ _ ha hb =>
      have : mkS3 (a * b) 0 = mkS3 a 0 * mkS3 b 0 := by
        apply RingSemidirectProduct.ext
        · rfl
        · ext; change (0 : ZMod 3) =
            localizationAwayTwoToZMod3 a * 0 + 0 * localizationAwayTwoToZMod3 b + 0
          ring
      rw [this]; exact mul_mem ha hb
  apply eq_top_iff.mpr
  rintro ⟨z, ⟨c⟩⟩ _
  have hsplit : (⟨z, ⟨c⟩⟩ : SemidirectThreeRing) = mkS3 z 0 + mkS3 0 ⟨c⟩ := by
    apply RingSemidirectProduct.ext
    · change z = z + 0; ring
    · ext; change c = 0 + c; ring
  change (⟨z, ⟨c⟩⟩ : SemidirectThreeRing) ∈ Subring.closure ({y} : Set SemidirectThreeRing)
  rw [hsplit]
  refine add_mem (hz0 z) ?_
  fin_cases c
  · exact zero_mem _
  · exact h01
  · exact h02

lemma semidirectThree_closure_half_c2_eq_top :
    Subring.closure
        ({UnitalRingSemidirectProduct.mk halfAwayTwo (⟨2⟩ : ZeroMulZMod3)} :
          Set SemidirectThreeRing) = ⊤ := by
  let y : SemidirectThreeRing := UnitalRingSemidirectProduct.mk halfAwayTwo ⟨2⟩
  have hy1 : UnitalRingSemidirectProduct.mk halfAwayTwo (⟨1⟩ : ZeroMulZMod3) ∈
      Subring.closure ({y} : Set SemidirectThreeRing) := by
    have heq : UnitalRingSemidirectProduct.mk halfAwayTwo (⟨1⟩ : ZeroMulZMod3) =
        y - ((2 : SemidirectThreeRing) * y - 1) := by
      apply RingSemidirectProduct.ext
      · change halfAwayTwo = halfAwayTwo - (2 * halfAwayTwo - 1)
        rw [two_mul_halfAwayTwo, sub_self, sub_zero]
      · change (⟨1⟩ : ZeroMulZMod3) =
          ⟨2⟩ - (⟨localizationAwayTwoToZMod3 2 * 2⟩ + ⟨0 * localizationAwayTwoToZMod3 halfAwayTwo⟩ +
            0 - 0)
        ext
        have h2 : localizationAwayTwoToZMod3 2 = 2 := by
          simpa using map_ofNat localizationAwayTwoToZMod3 2
        simp only [h2, ZeroMulZMod3.sub_val, ZeroMulZMod3.add_val, ZeroMulZMod3.zero_val,
          zero_mul, add_zero]
        decide
    rw [heq]
    exact sub_mem (Subring.subset_closure rfl)
      (sub_mem (mul_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)) (one_mem _))
  exact le_antisymm le_top
    (semidirectThree_closure_half_c1_eq_top ▸
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hy1))

lemma semidirectThree_aeval_fst (q : SemidirectThreeRing) (Q : ℤ[X]) :
    (Polynomial.aeval q Q).fst =
      @Polynomial.aeval ℤ (Localization.Away (2 : ℤ)) _ _
        (Ring.toIntAlgebra (Localization.Away (2 : ℤ))) q.fst Q := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    change (Polynomial.aeval q Q₁).fst + (Polynomial.aeval q Q₂).fst = _
    rw [ih₁, ih₂]
  | monomial k a =>
    rw [Polynomial.aeval_monomial,
      @Polynomial.aeval_monomial ℤ (Localization.Away (2 : ℤ)) _ _ (Ring.toIntAlgebra _)]
    have hpow : ∀ (x : SemidirectThreeRing) (j : ℕ), (x ^ j).fst = x.fst ^ j := by
      intro x j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, pow_succ]; exact congrArg (· * x.fst) ih
    change (a : Localization.Away (2 : ℤ)) * (q ^ k).fst = _
    rw [hpow, eq_intCast]

/-- Bijection between vertices of $\Lambda^1(\mathbb{Z}[1/2] \ltimes I)$ and `Fin 4`. -/
noncomputable def vertexEquivFinFourSemidirectThree :
    UnitalCompressedCommutingVertex SemidirectThreeRing ≃ Fin 4 := by
  let Z := Localization.Away (2 : ℤ)
  let φ := algebraMap ℤ Z
  let w₀ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk 1 ⟨0⟩
  let w₁ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk halfAwayTwo ⟨0⟩
  let w₂ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk 1 ⟨1⟩
  let w₃ : SemidirectThreeRing := UnitalRingSemidirectProduct.mk halfAwayTwo ⟨1⟩
  let intFstSub : Subring SemidirectThreeRing :=
    { carrier := { x : SemidirectThreeRing | ∃ n : ℤ, x.fst = φ n }
      mul_mem' := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₁ * n₂, by
        change _ * _ = φ (n₁ * n₂); rw [h₁, h₂, map_mul]⟩
      one_mem' := ⟨1, (map_one φ).symm⟩
      add_mem' := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₁ + n₂, by
        change _ + _ = φ (n₁ + n₂); rw [h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, (map_zero φ).symm⟩
      neg_mem' := fun ⟨n, h₁⟩ ↦ ⟨-n, by change -_ = φ (-n); rw [h₁, map_neg]⟩ }
  let zeroSndSub : Subring SemidirectThreeRing :=
    { carrier := { x : SemidirectThreeRing | x.snd = 0 }
      mul_mem' := fun {a b} ha hb ↦ by
        change TwoSidedZRing.lsmul a.fst b.snd + TwoSidedZRing.rsmul a.snd b.fst + a.snd * b.snd = 0
        rw [ha, hb]; simp
      one_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.snd + b.snd = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      neg_mem' := fun {a} ha ↦ by change -a.snd = 0; rw [ha, neg_zero] }
  have hw₀_int : Subring.closure ({w₀} : Set SemidirectThreeRing) ≤ intFstSub :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨1, (map_one φ).symm⟩)
  have hw₂_int : Subring.closure ({w₂} : Set SemidirectThreeRing) ≤ intFstSub :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨1, (map_one φ).symm⟩)
  have hw₀_snd : Subring.closure ({w₀} : Set SemidirectThreeRing) ≤ zeroSndSub :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr rfl)
  have hw₁_snd : Subring.closure ({w₁} : Set SemidirectThreeRing) ≤ zeroSndSub :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr rfl)
  have hw₁_not_int : w₁ ∉ intFstSub := by
    rintro ⟨n, hn⟩
    have hn' : halfAwayTwo = φ n := hn
    have hint : (1 : ℤ) = 2 * n := intCast_localizationAway_injective (m := 2) (by omega) (by
      calc φ 1 = (2 : Z) * halfAwayTwo := (map_one φ).trans two_mul_halfAwayTwo.symm
        _ = φ (2 * n) := by rw [hn', map_mul, map_ofNat])
    omega
  have hw₂_not_snd : w₂ ∉ zeroSndSub := by
    intro h; exact absurd (congrArg ZeroMulZMod3.val h) (by decide)
  have h01 : Subring.closure ({w₀} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₁} : Set SemidirectThreeRing) := fun h ↦
    hw₁_not_int (hw₀_int (h ▸ Subring.subset_closure rfl))
  have h02 : Subring.closure ({w₀} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₂} : Set SemidirectThreeRing) := fun h ↦
    hw₂_not_snd (hw₀_snd (h ▸ Subring.subset_closure rfl))
  have h12 : Subring.closure ({w₁} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₂} : Set SemidirectThreeRing) := fun h ↦
    hw₂_not_snd (hw₁_snd (h ▸ Subring.subset_closure rfl))
  have h03 : Subring.closure ({w₀} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₃} : Set SemidirectThreeRing) := fun h ↦
    hw₁_not_int (hw₀_int (h ▸ (semidirectThree_closure_half_c1_eq_top.symm ▸ Subring.mem_top w₁)))
  have h13 : Subring.closure ({w₁} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₃} : Set SemidirectThreeRing) := fun h ↦
    hw₂_not_snd (hw₁_snd (h ▸ (semidirectThree_closure_half_c1_eq_top.symm ▸ Subring.mem_top w₂)))
  have h23 : Subring.closure ({w₂} : Set SemidirectThreeRing) ≠
      Subring.closure ({w₃} : Set SemidirectThreeRing) := fun h ↦
    hw₁_not_int (hw₂_int (h ▸ (semidirectThree_closure_half_c1_eq_top.symm ▸ Subring.mem_top w₁)))
  let f : Fin 4 → UnitalCompressedCommutingVertex SemidirectThreeRing
    | 0 => UnitalCompressedCommutingVertex.mk w₀
    | 1 => UnitalCompressedCommutingVertex.mk w₁
    | 2 => UnitalCompressedCommutingVertex.mk w₂
    | 3 => UnitalCompressedCommutingVertex.mk w₃
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [f, UnitalCompressedCommutingVertex.mk_eq_iff] at hij ⊢ <;>
      first | exact absurd hij h01 | exact absurd hij h01.symm |
        exact absurd hij h02 | exact absurd hij h02.symm |
        exact absurd hij h12 | exact absurd hij h12.symm |
        exact absurd hij h03 | exact absurd hij h03.symm |
        exact absurd hij h13 | exact absurd hij h13.symm |
        exact absurd hij h23 | exact absurd hij h23.symm
  · intro v
    refine v.inductionOn fun ⟨z, ⟨c⟩⟩ ↦ ?_
    rcases localizationAway_two_subring_cases z with hz1 | hz2
    · obtain ⟨P, hP⟩ := (mem_subring_closure_singleton_iff_aeval (1 : Z) z).mp
        (hz1 ▸ Subring.subset_closure rfl)
      have heval : ∀ (instA : Algebra ℤ Z) (Q : ℤ[X]),
          @Polynomial.aeval ℤ Z _ _ instA 1 Q = φ (Polynomial.eval (1 : ℤ) Q) := by
        intro instA Q
        have hinst : instA = Ring.toIntAlgebra Z := Subsingleton.elim _ _; subst hinst
        induction Q using Polynomial.induction_on' with
        | add Q₁ Q₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
        | monomial k a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, φ]
      obtain ⟨n, rfl⟩ : ∃ n : ℤ, z = φ n := ⟨Polynomial.eval (1 : ℤ) P, hP.symm.trans (heval _ P)⟩
      let pn : SemidirectThreeRing := UnitalRingSemidirectProduct.mk (φ n) ⟨c⟩
      let p1 : SemidirectThreeRing := UnitalRingSemidirectProduct.mk 1 ⟨c⟩
      have hshift : Subring.closure ({pn} : Set SemidirectThreeRing) =
          Subring.closure ({p1} : Set SemidirectThreeRing) := by
        have h1 : pn = ((n - 1 : ℤ) : SemidirectThreeRing) + p1 := by
          apply RingSemidirectProduct.ext
          · change φ n = ((n - 1 : ℤ) : Z) + 1; dsimp [φ]; rw [eq_intCast]; push_cast; ring
          · change (⟨c⟩ : ZeroMulZMod3) = (n - 1) • (0 : ZeroMulZMod3) + ⟨c⟩; simp
        have h2 : p1 = pn - ((n - 1 : ℤ) : SemidirectThreeRing) := by
          apply RingSemidirectProduct.ext
          · change (1 : Z) = φ n - ((n - 1 : ℤ) : Z); dsimp [φ]; rw [eq_intCast]; push_cast; ring
          · change (⟨c⟩ : ZeroMulZMod3) = ⟨c⟩ - (n - 1) • (0 : ZeroMulZMod3); simp
        apply le_antisymm
        · rw [Subring.closure_le, Set.singleton_subset_iff, h1]
          exact add_mem (intCast_mem _ _) (Subring.subset_closure rfl)
        · rw [Subring.closure_le, Set.singleton_subset_iff, h2]
          exact sub_mem (Subring.subset_closure rfl) (intCast_mem _ _)
      fin_cases c
      · refine ⟨0, ?_⟩
        change UnitalCompressedCommutingVertex.mk w₀ = UnitalCompressedCommutingVertex.mk pn
        rw [UnitalCompressedCommutingVertex.mk_eq_iff, hshift]; rfl
      · refine ⟨2, ?_⟩
        change UnitalCompressedCommutingVertex.mk w₂ = UnitalCompressedCommutingVertex.mk pn
        rw [UnitalCompressedCommutingVertex.mk_eq_iff, hshift]; rfl
      · refine ⟨2, ?_⟩
        change UnitalCompressedCommutingVertex.mk w₂ = UnitalCompressedCommutingVertex.mk pn
        rw [UnitalCompressedCommutingVertex.mk_eq_iff, hshift]
        exact semidirectThree_closure_one_c2_eq_c1.symm
    · obtain ⟨P, hP⟩ := (mem_subring_closure_singleton_iff_aeval z halfAwayTwo).mp
        (hz2 ▸ Subring.subset_closure rfl)
      let p : SemidirectThreeRing := UnitalRingSemidirectProduct.mk z ⟨c⟩
      rcases hP_snd : (Polynomial.aeval p P).snd with ⟨c'⟩
      have haeval_eq : Polynomial.aeval p P = UnitalRingSemidirectProduct.mk halfAwayTwo ⟨c'⟩ :=
        RingSemidirectProduct.ext ((semidirectThree_aeval_fst p P).trans hP) hP_snd
      have hmemP : UnitalRingSemidirectProduct.mk halfAwayTwo ⟨c'⟩ ∈
          Subring.closure ({p} : Set SemidirectThreeRing) :=
        haeval_eq ▸
          ((mem_subring_closure_singleton_iff_aeval p (Polynomial.aeval p P)).mpr ⟨P, rfl⟩)
      fin_cases c'
      · have hw₁_mem : w₁ ∈ Subring.closure ({p} : Set SemidirectThreeRing) := hmemP
        have hz0_w1 : UnitalRingSemidirectProduct.mk z (0 : ZeroMulZMod3) ∈
            Subring.closure ({w₁} : Set SemidirectThreeRing) := by
          obtain ⟨Q, hQ⟩ := (mem_subring_closure_singleton_iff_aeval halfAwayTwo z).mp
            (hz2 ▸ Subring.subset_closure rfl)
          have hsndQ : Polynomial.aeval w₁ Q ∈ zeroSndSub :=
            (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr rfl))
              ((mem_subring_closure_singleton_iff_aeval w₁ (Polynomial.aeval w₁ Q)).mpr ⟨Q, rfl⟩)
          have hQeq : Polynomial.aeval w₁ Q = UnitalRingSemidirectProduct.mk z 0 :=
            RingSemidirectProduct.ext ((semidirectThree_aeval_fst w₁ Q).trans hQ) hsndQ
          exact hQeq ▸
            ((mem_subring_closure_singleton_iff_aeval w₁ (Polynomial.aeval w₁ Q)).mpr ⟨Q, rfl⟩)
        have h0c_mem : UnitalRingSemidirectProduct.mk (0 : Z) (⟨c⟩ : ZeroMulZMod3) ∈
            Subring.closure ({p} : Set SemidirectThreeRing) := by
          have hz0_p := (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem)) hz0_w1
          have hsub : UnitalRingSemidirectProduct.mk (0 : Z) (⟨c⟩ : ZeroMulZMod3) =
              p - UnitalRingSemidirectProduct.mk z 0 := by
            apply RingSemidirectProduct.ext
            · change (0 : Z) = z - z; ring
            · change (⟨c⟩ : ZeroMulZMod3) = ⟨c⟩ - 0; simp
          rw [hsub]; exact sub_mem (Subring.subset_closure rfl) hz0_p
        fin_cases c
        · refine ⟨1, ?_⟩
          change UnitalCompressedCommutingVertex.mk w₁ = UnitalCompressedCommutingVertex.mk p
          rw [UnitalCompressedCommutingVertex.mk_eq_iff]
          refine le_antisymm (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem)) ?_
          rw [Subring.closure_le, Set.singleton_subset_iff]
          have hp0 : p = UnitalRingSemidirectProduct.mk z 0 := by
            apply RingSemidirectProduct.ext <;> rfl
          rw [hp0]; exact hz0_w1
        · refine ⟨3, ?_⟩
          change UnitalCompressedCommutingVertex.mk w₃ = UnitalCompressedCommutingVertex.mk p
          rw [UnitalCompressedCommutingVertex.mk_eq_iff, semidirectThree_closure_half_c1_eq_top]
          refine le_antisymm ?_ le_top
          rw [← semidirectThree_closure_half_c1_eq_top, Subring.closure_le,
            Set.singleton_subset_iff]
          have hsum : w₃ = w₁ + UnitalRingSemidirectProduct.mk (0 : Z) (⟨1⟩ : ZeroMulZMod3) := by
            apply RingSemidirectProduct.ext
            · change halfAwayTwo = halfAwayTwo + 0; ring
            · rfl
          change w₃ ∈ _; rw [hsum]; exact add_mem hw₁_mem h0c_mem
        · refine ⟨3, ?_⟩
          change UnitalCompressedCommutingVertex.mk w₃ = UnitalCompressedCommutingVertex.mk p
          rw [UnitalCompressedCommutingVertex.mk_eq_iff, semidirectThree_closure_half_c1_eq_top]
          refine le_antisymm ?_ le_top
          rw [← semidirectThree_closure_half_c2_eq_top, Subring.closure_le,
            Set.singleton_subset_iff]
          have hsum : UnitalRingSemidirectProduct.mk halfAwayTwo (⟨2⟩ : ZeroMulZMod3) =
              w₁ + UnitalRingSemidirectProduct.mk (0 : Z) (⟨2⟩ : ZeroMulZMod3) := by
            apply RingSemidirectProduct.ext
            · change halfAwayTwo = halfAwayTwo + 0; ring
            · rfl
          rw [hsum]; exact add_mem hw₁_mem h0c_mem
      · refine ⟨3, ?_⟩
        change UnitalCompressedCommutingVertex.mk w₃ = UnitalCompressedCommutingVertex.mk p
        rw [UnitalCompressedCommutingVertex.mk_eq_iff, semidirectThree_closure_half_c1_eq_top]
        refine le_antisymm ?_ le_top
        rw [← semidirectThree_closure_half_c1_eq_top, Subring.closure_le, Set.singleton_subset_iff]
        exact hmemP
      · refine ⟨3, ?_⟩
        change UnitalCompressedCommutingVertex.mk w₃ = UnitalCompressedCommutingVertex.mk p
        rw [UnitalCompressedCommutingVertex.mk_eq_iff, semidirectThree_closure_half_c1_eq_top]
        refine le_antisymm ?_ le_top
        rw [← semidirectThree_closure_half_c2_eq_top, Subring.closure_le, Set.singleton_subset_iff]
        exact hmemP

/-- The unital compressed commuting graph $\Lambda^1(\mathbb{Z}[1/2] \ltimes I)$ is isomorphic
to $K^\circ_4$. -/
noncomputable def unitalCompressedCommutingGraph_semidirect_zeroMulZMod3 :
    unitalCompressedCommutingGraph SemidirectThreeRing ≃ₗᵍ LoopGraph.completeLooped (Fin 4) where
  toEquiv := vertexEquivFinFourSemidirectThree
  map_rel_iff' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b ↦
    iff_of_true trivial (semidirectThreeRing_commute a b)

/-- The unital compressed commuting graph $\Lambda^1(\mathbb{Z}[x]/(3(2x-1), (2x-1)^2))$ is
isomorphic to $K^\circ_4$. -/
noncomputable def unitalCompressedCommutingGraph_quotientIdealSemidirectThree :
    unitalCompressedCommutingGraph (ℤ[X] ⧸ idealSemidirectThree) ≃ₗᵍ
      LoopGraph.completeLooped (Fin 4) :=
  let e := quotientIdealSemidirectThreeEquiv
  { toEquiv :=
      { toFun := fun v ↦
          vertexEquivFinFourSemidirectThree (unitalCompressedCommutingGraphMap e.toRingHom v)
        invFun := fun i ↦
          unitalCompressedCommutingGraphMap e.symm.toRingHom
            (vertexEquivFinFourSemidirectThree.symm i)
        left_inv := fun v ↦ v.inductionOn fun a ↦ by
          dsimp only
          simp only [Equiv.symm_apply_apply]
          change UnitalCompressedCommutingVertex.mk (e.symm (e a)) = _
          simp
        right_inv := fun i ↦ by
          dsimp only
          have hid : unitalCompressedCommutingGraphMap e.toRingHom
              (unitalCompressedCommutingGraphMap e.symm.toRingHom
                (vertexEquivFinFourSemidirectThree.symm i)) =
              vertexEquivFinFourSemidirectThree.symm i :=
            (vertexEquivFinFourSemidirectThree.symm i).inductionOn fun b ↦ by
              change UnitalCompressedCommutingVertex.mk (e (e.symm b)) = _
              simp
          rw [hid, Equiv.apply_symm_apply] }
    map_rel_iff' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b ↦
      iff_of_true trivial (Commute.all a b) }

/-- In $\mathbb{Z}[x]/J$, the elements $2x + J$ and $4x - 1 + J$ generate the same unital
subring. -/
theorem subring_closure_twoX_eq_fourXSubOne :
    Subring.closure
        ({2 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X} :
          Set (ℤ[X] ⧸ idealSemidirectThree)) =
      Subring.closure
        ({4 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 1} :
          Set (ℤ[X] ⧸ idealSemidirectThree)) := by
  let xbar := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  have h1 : 4 * xbar - 1 = 2 - 2 * xbar := by
    calc 4 * xbar - 1 = 2 - 2 * xbar + 3 * (2 * xbar - 1) := by ring
      _ = 2 - 2 * xbar := by rw [semidirectThree_three_mul_twoXSubOne, add_zero]
  have h2 : 2 * xbar = 2 - (4 * xbar - 1) := by
    calc 2 * xbar = 2 - (4 * xbar - 1) + 3 * (2 * xbar - 1) := by ring
      _ = 2 - (4 * xbar - 1) := by rw [semidirectThree_three_mul_twoXSubOne, add_zero]
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff, h2]
    exact sub_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)
  · rw [Subring.closure_le, Set.singleton_subset_iff, h1]
    exact sub_mem (ofNat_mem _ 2) (Subring.subset_closure rfl)

/-- In $\mathbb{Z}[x]/J$, both $x + J$ and $5x - 2 + J$ generate the entire ring. -/
theorem subring_closure_X_eq_fiveXSubTwo_eq_top :
    Subring.closure
        ({Ideal.Quotient.mk idealSemidirectThree Polynomial.X} :
          Set (ℤ[X] ⧸ idealSemidirectThree)) = ⊤ ∧
      Subring.closure
        ({5 * Ideal.Quotient.mk idealSemidirectThree Polynomial.X - 2} :
          Set (ℤ[X] ⧸ idealSemidirectThree)) = ⊤ := by
  let xbar := Ideal.Quotient.mk idealSemidirectThree Polynomial.X
  have hx_eq : xbar = 5 * (5 * xbar - 2) - 2 := by
    calc xbar = 5 * (5 * xbar - 2) - 2 - 4 * (3 * (2 * xbar - 1)) := by ring
      _ = 5 * (5 * xbar - 2) - 2 := by rw [semidirectThree_three_mul_twoXSubOne]; ring
  have hx_top : Subring.closure ({xbar} : Set (ℤ[X] ⧸ idealSemidirectThree)) = ⊤ := by
    apply eq_top_iff.mpr
    intro r _
    clear ‹r ∈ ⊤›
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, eq_intCast Polynomial.C, map_mul, map_pow,
        map_intCast]
      exact mul_mem (intCast_mem _ a) (pow_mem (Subring.subset_closure rfl) k)
  refine ⟨hx_top, le_antisymm le_top ?_⟩
  rw [← hx_top, Subring.closure_le, Set.singleton_subset_iff, hx_eq]
  exact sub_mem (mul_mem (ofNat_mem _ 5) (Subring.subset_closure rfl)) (ofNat_mem _ 2)

end ExampleSemidirectThree

/-! ### Section 5, Example 2 (`ex:T_2`): $R = \mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$ -/

section ExampleUpperTriangular2F2

/-- Canonical local `TwoSidedZRing ℤ I` instance via integer scalar multiplication. -/
local instance instTwoSidedZRingOfZSMul (I : Type v) [NonUnitalRing I] : TwoSidedZRing ℤ I :=
  TwoSidedZRing.ofZSMul I

/-- For any nonunital ring `I` equipped with its canonical two-sided `ℤ`-ring structure
`TwoSidedZRing.ofZSMul I`, `e = 0` satisfies `IsUnitalSemidirect ℤ I 0`. -/
theorem isUnitalSemidirect_zero_of_zsmul (I : Type v) [NonUnitalRing I] :
    IsUnitalSemidirect ℤ I 0 :=
  ⟨zero_mul 0, fun x ↦ ⟨by change (1 : ℤ) • x = x - 0 * x; simp,
    by change (1 : ℤ) • x = x - x * 0; simp⟩⟩

/-- The unital semidirect product $\mathbb{Z} \ltimes I$ with $1 \in \mathbb{Z}$ acting as the
identity on both sides. -/
abbrev IntSemidirectRing (I : Type v) [NonUnitalRing I] : Type v :=
  UnitalRingSemidirectProduct ℤ I 0 (isUnitalSemidirect_zero_of_zsmul I)

lemma mem_subring_closure_zero_mk_iff {I : Type v} [NonUnitalRing I] (a : I)
    (p : IntSemidirectRing I) :
    p ∈ Subring.closure ({UnitalRingSemidirectProduct.mk 0 a} : Set (IntSemidirectRing I)) ↔
      p.snd ∈ NonUnitalSubring.closure ({a} : Set I) := by
  let mk0 : I → IntSemidirectRing I := UnitalRingSemidirectProduct.mk 0
  constructor
  · intro hp
    let U : Subring (IntSemidirectRing I) :=
      { carrier := { q : IntSemidirectRing I | q.snd ∈ NonUnitalSubring.closure ({a} : Set I) }
        mul_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
          change q₁.fst • q₂.snd + q₂.fst • q₁.snd + q₁.snd * q₂.snd ∈
            NonUnitalSubring.closure ({a} : Set I)
          exact add_mem (add_mem (zsmul_mem h₂ _) (zsmul_mem h₁ _)) (mul_mem h₁ h₂)
        one_mem' := show (1 : IntSemidirectRing I).snd ∈ NonUnitalSubring.closure ({a} : Set I) from
          NonUnitalSubring.zero_mem _
        add_mem' := fun {q₁ q₂} h₁ h₂ ↦
          show (q₁ + q₂).snd ∈ NonUnitalSubring.closure ({a} : Set I) from add_mem h₁ h₂
        zero_mem' :=
          show (0 : IntSemidirectRing I).snd ∈ NonUnitalSubring.closure ({a} : Set I) from
            NonUnitalSubring.zero_mem _
        neg_mem' := fun {q} h₁ ↦ show (-q).snd ∈ NonUnitalSubring.closure ({a} : Set I) from
          neg_mem h₁ }
    have hle : Subring.closure ({mk0 a} : Set (IntSemidirectRing I)) ≤ U :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
        (show (mk0 a).snd ∈ NonUnitalSubring.closure ({a} : Set I) from
          NonUnitalSubring.subset_closure rfl))
    exact hle hp
  · intro hp
    have h0b : ∀ b ∈ NonUnitalSubring.closure ({a} : Set I),
        mk0 b ∈ Subring.closure ({mk0 a} : Set (IntSemidirectRing I)) := by
      intro b hb
      induction hb using NonUnitalSubring.closure_induction with
      | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact Subring.subset_closure rfl
      | zero => exact zero_mem _
      | add x y _ _ hx hy =>
        have hadd : mk0 (x + y) = mk0 x + mk0 y := by apply RingSemidirectProduct.ext <;> rfl
        rw [hadd]; exact add_mem hx hy
      | neg x _ hx =>
        have hneg : mk0 (-x) = -mk0 x := by apply RingSemidirectProduct.ext <;> rfl
        rw [hneg]; exact neg_mem hx
      | mul x y _ _ hx hy =>
        have hmul : mk0 (x * y) = mk0 x * mk0 y := by
          apply RingSemidirectProduct.ext
          · change (0 : ℤ) = 0 * 0; ring
          · change x * y = (0 : ℤ) • y + (0 : ℤ) • x + x * y; simp
        rw [hmul]; exact mul_mem hx hy
    have hsplit : p = ((p.fst : ℤ) : IntSemidirectRing I) + mk0 p.snd := by
      apply RingSemidirectProduct.ext
      · change p.fst = p.fst + 0; ring
      · change p.snd = p.fst • (0 : I) + p.snd; simp
    rw [hsplit]
    exact add_mem (intCast_mem _ p.fst) (h0b p.snd hp)

lemma subring_closure_mk_eq_zero_mk {I : Type v} [NonUnitalRing I] (k : ℤ) (a : I) :
    Subring.closure ({UnitalRingSemidirectProduct.mk k a} : Set (IntSemidirectRing I)) =
      Subring.closure ({UnitalRingSemidirectProduct.mk 0 a} : Set (IntSemidirectRing I)) := by
  let mkk : IntSemidirectRing I := UnitalRingSemidirectProduct.mk k a
  let mk0 : IntSemidirectRing I := UnitalRingSemidirectProduct.mk 0 a
  have h1 : mkk = ((k : ℤ) : IntSemidirectRing I) + mk0 := by
    apply RingSemidirectProduct.ext
    · change k = k + 0; ring
    · change a = k • (0 : I) + a; simp
  have h2 : mk0 = mkk - ((k : ℤ) : IntSemidirectRing I) := by
    apply RingSemidirectProduct.ext
    · change 0 = k - k; ring
    · change a = a - k • (0 : I); simp
  apply le_antisymm
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    change mkk ∈ _; rw [h1]; exact add_mem (intCast_mem _ k) (Subring.subset_closure rfl)
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    change mk0 ∈ _; rw [h2]; exact sub_mem (Subring.subset_closure rfl) (intCast_mem _ k)

/-- For any nonunital ring `I`, the nonunital compressed commuting graph $\Lambda(I)$ is
isomorphic to $\Lambda^1(\mathbb{Z} \ltimes I)$ via $[a] \mapsto [(0, a)]_1$. -/
noncomputable def compressedCommutingGraphIsoIntSemidirect (I : Type v) [NonUnitalRing I] :
    compressedCommutingGraph I ≃ₗᵍ unitalCompressedCommutingGraph (IntSemidirectRing I) := by
  let mk0 : I → IntSemidirectRing I := UnitalRingSemidirectProduct.mk 0
  have hiff : ∀ a b : I,
      NonUnitalSubring.closure ({a} : Set I) = NonUnitalSubring.closure ({b} : Set I) ↔
        Subring.closure ({mk0 a} : Set (IntSemidirectRing I)) =
          Subring.closure ({mk0 b} : Set (IntSemidirectRing I)) := by
    intro a b
    constructor
    · intro h; ext p
      rw [mem_subring_closure_zero_mk_iff a p, mem_subring_closure_zero_mk_iff b p, h]
    · intro h; ext x
      have hx := SetLike.ext_iff.mp h (mk0 x)
      rw [mem_subring_closure_zero_mk_iff a (mk0 x),
        mem_subring_closure_zero_mk_iff b (mk0 x)] at hx
      exact hx
  exact
    { toEquiv :=
        { toFun := Quotient.map' mk0 fun a b h ↦ (hiff a b).mp h
          invFun := Quotient.map' (fun p : IntSemidirectRing I ↦ p.snd) fun p₁ p₂ h ↦ by
            change NonUnitalSubring.closure ({p₁.snd} : Set I) =
              NonUnitalSubring.closure ({p₂.snd} : Set I)
            rw [hiff, ← subring_closure_mk_eq_zero_mk p₁.fst p₁.snd,
              ← subring_closure_mk_eq_zero_mk p₂.fst p₂.snd]
            exact h
          left_inv := fun v ↦ v.inductionOn fun _ ↦ rfl
          right_inv := fun w ↦ w.inductionOn fun ⟨k, a⟩ ↦ by
            change UnitalCompressedCommutingVertex.mk (mk0 a) =
              UnitalCompressedCommutingVertex.mk (UnitalRingSemidirectProduct.mk k a)
            rw [UnitalCompressedCommutingVertex.mk_eq_iff]
            exact (subring_closure_mk_eq_zero_mk k a).symm }
      map_rel_iff' {u v} := u.inductionOn fun a ↦ v.inductionOn fun b ↦ by
        change Commute (mk0 a) (mk0 b) ↔ Commute a b
        simp only [commute_iff_eq]
        constructor
        · intro h
          have hsnd : (mk0 a * mk0 b).snd = (mk0 b * mk0 a).snd :=
            congrArg RingSemidirectProduct.snd h
          change (0 : ℤ) • b + (0 : ℤ) • a + a * b = (0 : ℤ) • a + (0 : ℤ) • b + b * a at hsnd
          simpa using hsnd
        · intro h
          apply RingSemidirectProduct.ext
          · change (0 : ℤ) * 0 = 0 * 0; ring
          · change (0 : ℤ) • b + (0 : ℤ) • a + a * b = (0 : ℤ) • a + (0 : ℤ) • b + b * a
            simp [h] }

/-- Evaluation of `compressedCommutingGraphIsoIntSemidirect I` on `mk a`. -/
@[simp] theorem compressedCommutingGraphIsoIntSemidirect_apply (I : Type v) [NonUnitalRing I]
    (a : I) :
    compressedCommutingGraphIsoIntSemidirect I (.mk a) = .mk (UnitalRingSemidirectProduct.mk 0 a) :=
  rfl

/-- The subring of upper-triangular $2 \times 2$ matrices over $\mathbb{F}_2$. -/
def upperTriangular2F2Subring : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := { A | A 1 0 = 0 }
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hA.out, hB.out]
  one_mem' := rfl
  add_mem' {A B} hA hB := by change A 1 0 + B 1 0 = 0; rw [hA.out, hB.out, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by change -A 1 0 = 0; rw [hA.out, neg_zero]

/-- The ring $\mathcal{T}_2(\mathbb{F}_2)$ of all $2 \times 2$ upper-triangular matrices over
$\mathbb{F}_2$. -/
abbrev UpperTriangular2F2 : Type := upperTriangular2F2Subring

namespace UpperTriangular2F2

/-- Construct an upper-triangular $2 \times 2$ matrix $\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}$
over $\mathbb{F}_2$. -/
def mk (a b c : ZMod 2) : UpperTriangular2F2 :=
  ⟨fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => 0 | 1, 1 => c, rfl⟩

@[simp] theorem mk_val_zero_zero (a b c : ZMod 2) : (mk a b c).1 0 0 = a := rfl
@[simp] theorem mk_val_zero_one (a b c : ZMod 2) : (mk a b c).1 0 1 = b := rfl
@[simp] theorem mk_val_one_zero (a b c : ZMod 2) : (mk a b c).1 1 0 = 0 := rfl
@[simp] theorem mk_val_one_one (a b c : ZMod 2) : (mk a b c).1 1 1 = c := rfl

/-- Extensionality for `UpperTriangular2F2` via the three upper-triangular entries. -/
theorem ext {A B : UpperTriangular2F2} (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h11 : A.1 1 1 = B.1 1 1) : A = B := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h11 | exact A.2.trans B.2.symm

/-- Equivalence between `UpperTriangular2F2` and `ZMod 2 × ZMod 2 × ZMod 2`. -/
def equivProd : UpperTriangular2F2 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun A := (A.1 0 0, A.1 0 1, A.1 1 1)
  invFun t := mk t.1 t.2.1 t.2.2
  left_inv _ := ext rfl rfl rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

instance instFintype : Fintype UpperTriangular2F2 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) equivProd.symm

/-- `UpperTriangular2F2` has `Fintype.card` equal to `8`. -/
theorem fintype_card : Fintype.card UpperTriangular2F2 = 8 := by
  rw [Fintype.card_congr equivProd]; decide

/-- `UpperTriangular2F2` has `Nat.card` equal to `8`. -/
theorem natCard : Nat.card UpperTriangular2F2 = 8 := by
  rw [Nat.card_eq_fintype_card, fintype_card]

@[simp] theorem mk_add_mk (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    mk a₁ b₁ c₁ + mk a₂ b₂ c₂ = mk (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by apply ext <;> rfl

@[simp] theorem mk_neg (a b c : ZMod 2) : -mk a b c = mk (-a) (-b) (-c) := by apply ext <;> rfl

@[simp] theorem mk_mul_mk (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 2) :
    mk a₁ b₁ c₁ * mk a₂ b₂ c₂ = mk (a₁ * a₂) (a₁ * b₂ + b₁ * c₂) (c₁ * c₂) := by
  apply ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit four-element nonunital subring $\{0, B, B^2, B + B^2\}$ generated by `B`. -/
def explicitClosure (B : UpperTriangular2F2) : NonUnitalSubring UpperTriangular2F2 where
  carrier := { X | X = 0 ∨ X = B ∨ X = B * B ∨ X = B + B * B }
  zero_mem' := Or.inl rfl
  add_mem' {X Y} hX hY := by
    change X + Y ∈ ({ X | X = 0 ∨ X = B ∨ X = B * B ∨ X = B + B * B } : Set UpperTriangular2F2)
    rcases B with ⟨M, hM⟩
    have hB : (⟨M, hM⟩ : UpperTriangular2F2) = mk (M 0 0) (M 0 1) (M 1 1) := ext rfl rfl rfl
    rw [hB] at hX hY ⊢
    generalize M 0 0 = a, M 0 1 = b, M 1 1 = c at hX hY ⊢
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  neg_mem' {X} hX := by
    change -X ∈ ({ X | X = 0 ∨ X = B ∨ X = B * B ∨ X = B + B * B } : Set UpperTriangular2F2)
    rcases B with ⟨M, hM⟩
    have hB : (⟨M, hM⟩ : UpperTriangular2F2) = mk (M 0 0) (M 0 1) (M 1 1) := ext rfl rfl rfl
    rw [hB] at hX ⊢
    generalize M 0 0 = a, M 0 1 = b, M 1 1 = c at hX ⊢
    rcases hX with rfl | rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  mul_mem' {X Y} hX hY := by
    change X * Y ∈ ({ X | X = 0 ∨ X = B ∨ X = B * B ∨ X = B + B * B } : Set UpperTriangular2F2)
    rcases B with ⟨M, hM⟩
    have hB : (⟨M, hM⟩ : UpperTriangular2F2) = mk (M 0 0) (M 0 1) (M 1 1) := ext rfl rfl rfl
    rw [hB] at hX hY ⊢
    generalize M 0 0 = a, M 0 1 = b, M 1 1 = c at hX hY ⊢
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The nonunital subring generated by `B : UpperTriangular2F2` equals `explicitClosure B`. -/
theorem nonUnitalSubring_closure_eq (B : UpperTriangular2F2) :
    NonUnitalSubring.closure ({B} : Set UpperTriangular2F2) = explicitClosure B := by
  apply le_antisymm
  · exact NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
  · rintro X (rfl | rfl | rfl | rfl)
    · exact NonUnitalSubring.zero_mem _
    · exact NonUnitalSubring.subset_closure rfl
    · exact mul_mem (NonUnitalSubring.subset_closure rfl) (NonUnitalSubring.subset_closure rfl)
    · exact add_mem (NonUnitalSubring.subset_closure rfl)
        (mul_mem (NonUnitalSubring.subset_closure rfl) (NonUnitalSubring.subset_closure rfl))

/-- Distinct matrices in `UpperTriangular2F2` generate distinct nonunital subrings. -/
theorem eq_of_nonUnitalClosure_eq {A B : UpperTriangular2F2}
    (h : NonUnitalSubring.closure ({A} : Set UpperTriangular2F2) =
      NonUnitalSubring.closure ({B} : Set UpperTriangular2F2)) : A = B := by
  rw [nonUnitalSubring_closure_eq, nonUnitalSubring_closure_eq] at h
  have hAB : A ∈ explicitClosure B := h ▸ Or.inr (Or.inl rfl)
  have hBA : B ∈ explicitClosure A := h.symm ▸ Or.inr (Or.inl rfl)
  rcases A with ⟨M₁, hM₁⟩; rcases B with ⟨M₂, hM₂⟩
  have hA : (⟨M₁, hM₁⟩ : UpperTriangular2F2) = mk (M₁ 0 0) (M₁ 0 1) (M₁ 1 1) := ext rfl rfl rfl
  have hB : (⟨M₂, hM₂⟩ : UpperTriangular2F2) = mk (M₂ 0 0) (M₂ 0 1) (M₂ 1 1) := ext rfl rfl rfl
  rw [hA, hB] at hAB hBA ⊢
  generalize M₁ 0 0 = a₁, M₁ 0 1 = b₁, M₁ 1 1 = c₁,
    M₂ 0 0 = a₂, M₂ 0 1 = b₂, M₂ 1 1 = c₂ at hAB hBA ⊢
  change mk a₁ b₁ c₁ = 0 ∨ mk a₁ b₁ c₁ = mk a₂ b₂ c₂ ∨
      mk a₁ b₁ c₁ = mk a₂ b₂ c₂ * mk a₂ b₂ c₂ ∨
      mk a₁ b₁ c₁ = mk a₂ b₂ c₂ + mk a₂ b₂ c₂ * mk a₂ b₂ c₂ at hAB
  change mk a₂ b₂ c₂ = 0 ∨ mk a₂ b₂ c₂ = mk a₁ b₁ c₁ ∨
      mk a₂ b₂ c₂ = mk a₁ b₁ c₁ * mk a₁ b₁ c₁ ∨
      mk a₂ b₂ c₂ = mk a₁ b₁ c₁ + mk a₁ b₁ c₁ * mk a₁ b₁ c₁ at hBA
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases c₁ <;>
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases c₂ <;>
    first | rfl | exact absurd hAB (by decide) | exact absurd hBA (by decide)

end UpperTriangular2F2

/-- Bijection between `Fin 2 ⊕ (Fin 3 × Fin 2)` (the vertex set of $K^\circ_2 \vee (3 K^\circ_2)$)
and `UpperTriangular2F2`:
* `inl 0 ↦ 0`, `inl 1 ↦ I₂` (the two central vertices);
* `inr (0, ·) ↦ {E₁₁, E₂₂}`, `inr (1, ·) ↦ {E₁₁+E₁₂, E₂₂+E₁₂}`, `inr (2, ·) ↦ {E₁₂, I₂+E₁₂}`
  (the three commuting pairs). -/
noncomputable def graphVertexEquivUpperTriangular2F2 :
    (Fin 2 ⊕ (Fin 3 × Fin 2)) ≃ UpperTriangular2F2 :=
  let toMat : Fin 2 ⊕ (Fin 3 × Fin 2) → UpperTriangular2F2
    | Sum.inl 0 => UpperTriangular2F2.mk 0 0 0
    | Sum.inl 1 => UpperTriangular2F2.mk 1 0 1
    | Sum.inr (0, 0) => UpperTriangular2F2.mk 1 0 0
    | Sum.inr (0, 1) => UpperTriangular2F2.mk 0 0 1
    | Sum.inr (1, 0) => UpperTriangular2F2.mk 1 1 0
    | Sum.inr (1, 1) => UpperTriangular2F2.mk 0 1 1
    | Sum.inr (2, 0) => UpperTriangular2F2.mk 0 1 0
    | Sum.inr (2, 1) => UpperTriangular2F2.mk 1 1 1
  Equiv.ofBijective toMat
    ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide),
     fun A ↦ by
      rcases A with ⟨M, hM⟩
      have hA : (⟨M, hM⟩ : UpperTriangular2F2) =
          UpperTriangular2F2.mk (M 0 0) (M 0 1) (M 1 1) := UpperTriangular2F2.ext rfl rfl rfl
      rw [hA]; generalize M 0 0 = a, M 0 1 = b, M 1 1 = c
      fin_cases a <;> fin_cases b <;> fin_cases c
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inr (0, 1), rfl⟩
      · exact ⟨Sum.inr (2, 0), rfl⟩
      · exact ⟨Sum.inr (1, 1), rfl⟩
      · exact ⟨Sum.inr (0, 0), rfl⟩
      · exact ⟨Sum.inl 1, rfl⟩
      · exact ⟨Sum.inr (1, 0), rfl⟩
      · exact ⟨Sum.inr (2, 1), rfl⟩⟩

/-- The nonunital compressed commuting graph $\Lambda(\mathcal{T}_2(\mathbb{F}_2))$ is isomorphic
to $K^\circ_2 \vee (3 K^\circ_2)$. -/
noncomputable def compressedCommutingGraph_upperTriangular2F2 :
    compressedCommutingGraph UpperTriangular2F2 ≃ₗᵍ
      LoopGraph.join (LoopGraph.completeLooped (Fin 2))
        (LoopGraph.replicate (Fin 3) (LoopGraph.completeLooped (Fin 2))) :=
  let matEquiv : UpperTriangular2F2 ≃ CompressedCommutingVertex UpperTriangular2F2 :=
    Equiv.ofBijective (fun A : UpperTriangular2F2 ↦ CompressedCommutingVertex.mk A)
      ⟨fun _ _ h ↦ UpperTriangular2F2.eq_of_nonUnitalClosure_eq
          ((CompressedCommutingVertex.mk_eq_iff _ _).mp h),
       Quotient.mk_surjective⟩
  { toEquiv := matEquiv.symm.trans graphVertexEquivUpperTriangular2F2.symm
    map_rel_iff' {u v} := u.inductionOn fun A ↦ v.inductionOn fun B ↦ by
      obtain ⟨x, rfl⟩ := graphVertexEquivUpperTriangular2F2.surjective A
      obtain ⟨y, rfl⟩ := graphVertexEquivUpperTriangular2F2.surjective B
      have hl : matEquiv.symm
          (CompressedCommutingVertex.mk (graphVertexEquivUpperTriangular2F2 x)) =
          graphVertexEquivUpperTriangular2F2 x := matEquiv.symm_apply_apply _
      have hr : matEquiv.symm
          (CompressedCommutingVertex.mk (graphVertexEquivUpperTriangular2F2 y)) =
          graphVertexEquivUpperTriangular2F2 y := matEquiv.symm_apply_apply _
      change (LoopGraph.join (LoopGraph.completeLooped (Fin 2))
          (LoopGraph.replicate (Fin 3) (LoopGraph.completeLooped (Fin 2)))).Adj
        (graphVertexEquivUpperTriangular2F2.symm _)
        (graphVertexEquivUpperTriangular2F2.symm _) ↔
        Commute (graphVertexEquivUpperTriangular2F2 x) (graphVertexEquivUpperTriangular2F2 y)
      rw [hl, hr, Equiv.symm_apply_apply, Equiv.symm_apply_apply, commute_iff_eq]
      dsimp only [graphVertexEquivUpperTriangular2F2, Equiv.ofBijective_apply]
      fin_cases x <;> fin_cases y <;>
        simp only [LoopGraph.join_adj_inl_inl, LoopGraph.join_adj_inl_inr,
          LoopGraph.join_adj_inr_inl, LoopGraph.join_adj_inr_inr,
          LoopGraph.completeLooped_adj, LoopGraph.replicate_adj] <;>
        decide }

/-- For $R = \mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$, the unital compressed commuting
graph $\Lambda^1(R)$ is isomorphic to $K^\circ_2 \vee (3 K^\circ_2)$. -/
noncomputable def unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2 :
    unitalCompressedCommutingGraph (IntSemidirectRing UpperTriangular2F2) ≃ₗᵍ
      LoopGraph.join (LoopGraph.completeLooped (Fin 2))
        (LoopGraph.replicate (Fin 3) (LoopGraph.completeLooped (Fin 2))) :=
  (compressedCommutingGraphIsoIntSemidirect UpperTriangular2F2).symm.trans
    compressedCommutingGraph_upperTriangular2F2

/-- The ring $R = \mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$ is noncommutative. -/
theorem exists_not_commute_int_semidirect_upperTriangular2F2 :
    ∃ a b : IntSemidirectRing UpperTriangular2F2, ¬Commute a b := by
  refine ⟨UnitalRingSemidirectProduct.mk 0 (UpperTriangular2F2.mk 1 0 0),
    UnitalRingSemidirectProduct.mk 0 (UpperTriangular2F2.mk 0 1 0), ?_⟩
  rw [commute_iff_eq]
  intro h
  have h01 := congrArg (fun p : IntSemidirectRing UpperTriangular2F2 ↦ p.snd.1 0 1) h
  change ((0 : ℤ) • UpperTriangular2F2.mk 0 1 0 + (0 : ℤ) • UpperTriangular2F2.mk 1 0 0 +
      UpperTriangular2F2.mk 1 0 0 * UpperTriangular2F2.mk 0 1 0).1 0 1 =
    ((0 : ℤ) • UpperTriangular2F2.mk 1 0 0 + (0 : ℤ) • UpperTriangular2F2.mk 0 1 0 +
      UpperTriangular2F2.mk 0 1 0 * UpperTriangular2F2.mk 1 0 0).1 0 1 at h01
  simp only [zero_zsmul, zero_add, UpperTriangular2F2.mk_mul_mk,
    UpperTriangular2F2.mk_val_zero_one] at h01
  revert h01; decide

/-- For $R = \mathbb{Z} \ltimes \mathcal{T}_2(\mathbb{F}_2)$, the vertex count satisfies
$|V(\Lambda^1(R))| = |V(\Lambda^1(\mathbb{Z}))| \cdot |\mathcal{T}_2(\mathbb{F}_2)| = 8$. -/
theorem natCard_unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2 :
    Nat.card (UnitalCompressedCommutingVertex (IntSemidirectRing UpperTriangular2F2)) =
      Nat.card (UnitalCompressedCommutingVertex ℤ) * Nat.card UpperTriangular2F2 := by
  rw [Nat.card_congr unitalCompressedCommutingGraph_int_semidirect_upperTriangular2F2.toEquiv,
    Nat.card_congr unitalCompressedCommutingGraph_int.toEquiv, UpperTriangular2F2.natCard]
  simp

end ExampleUpperTriangular2F2

end Papers.arxiv_2411_07358
