module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_12604.SheraliAdams
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ℤ`-Sherali–Adams to `Sink-of-Line` Reduction and Theorem `thm:sa-theorem`

This module completes the equivalence between `PPADS^{dt}` and low-degree, quasipolynomial-weight
`ℤ`-Sherali–Adams proofs of totality (Theorem `thm:sa-theorem`, `main.tex:1418`, Göös et al. 2022).

## Main results

* `sinkOfLine_reduction_of_zSA`: converts any degree-`d`, magnitude-`W` `ℤ`-Sherali–Adams proof
  of totality into a depth-`d` decision-tree reduction to `Sink-of-Line`.
* `mem_PPADSdt_iff_hasPolyLogZSA`: **Theorem `thm:sa-theorem`** (`main.tex:1418`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### Theorem `thm:sa-theorem` Direction 2: `ℤ-SA → PPADS^{dt}` -/

/-- Signed monomial-expansion node type turning a `ℤ`-Sherali–Adams proof into `Sink-of-Line`. -/
private inductive SANode {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} (P : ZSheraliAdamsProof R d W) where
  | root
  | lhs (D : { C : Conjunction k // C.deg ≤ d }) (r : Fin (P.junta D))
      (A : { A : Finset k // A ⊆ D.1.neg })
  | rhs (C : { C : Conjunction k // C.deg ≤ d }) (r : Fin (P.wit C))
      (A : { A : Finset k // A ⊆ C.1.neg })

private noncomputable instance SANode.instFintype {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} (P : ZSheraliAdamsProof R d W) : Fintype (SANode P) := by
  classical
  let E : SANode P ≃
      Unit ⊕
        (Σ D : { C : Conjunction k // C.deg ≤ d },
          Fin (P.junta D) × { A : Finset k // A ⊆ D.1.neg }) ⊕
        (Σ C : { C : Conjunction k // C.deg ≤ d },
          Fin (P.wit C) × { A : Finset k // A ⊆ C.1.neg }) :=
    { toFun := fun
        | .root => Sum.inl ()
        | .lhs D r A => Sum.inr (Sum.inl ⟨D, r, A⟩)
        | .rhs C r A => Sum.inr (Sum.inr ⟨C, r, A⟩)
      invFun := fun
        | Sum.inl () => .root
        | Sum.inr (Sum.inl ⟨D, r, A⟩) => .lhs D r A
        | Sum.inr (Sum.inr ⟨C, r, A⟩) => .rhs C r A
      left_inv := fun u => by cases u <;> rfl
      right_inv := fun v => by rcases v with ⟨⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ E.symm

/-- Monomial subset `S` associated with an `SANode`. -/
private def SANode.mon {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} {P : ZSheraliAdamsProof R d W} : SANode P → Finset k
  | .root => ∅
  | .lhs D _ A => D.1.pos ∪ A.1
  | .rhs C _ A => C.1.pos ∪ A.1

/-- Sign (`true = +`, `false = -`) associated with an `SANode`. -/
private def SANode.sign {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} {P : ZSheraliAdamsProof R d W} : SANode P → Bool
  | .root => true
  | .lhs _ _ A => decide (Even A.1.card)
  | .rhs _ _ A => !decide (Even A.1.card)

/-- Variables queried by an `SANode` (`≤ d` variables). -/
private def SANode.vars {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} {P : ZSheraliAdamsProof R d W} : SANode P → Finset k
  | .root => ∅
  | .lhs D _ _ => D.1.vars
  | .rhs C _ _ => C.1.vars

private theorem SANode.card_vars_le {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} {P : ZSheraliAdamsProof R d W} (u : SANode P) :
    u.vars.card ≤ d := by
  cases u with
  | root => simp [SANode.vars]
  | lhs D _ _ => rw [SANode.vars, D.1.card_vars]; exact D.2
  | rhs C _ _ => rw [SANode.vars, C.1.card_vars]; exact C.2

private theorem SANode.mon_subset_vars {k O : Type*} [Fintype k] [DecidableEq k]
    {R : QueryRel k O} {d W : ℕ} {P : ZSheraliAdamsProof R d W} (u : SANode P) :
    u.mon ⊆ u.vars := by
  cases u with
  | root => exact Finset.Subset.rfl
  | lhs D _ A => exact Finset.union_subset_union_right A.2
  | rhs C _ A => exact Finset.union_subset_union_right A.2

private theorem SANode.card_le {n : ℕ} {O : Type*}
    {R : QueryRel (Fin n) O} {d W : ℕ} (P : ZSheraliAdamsProof R d W) :
    Fintype.card (SANode P) ≤ 1 + 2 * (2 * n + 1) ^ d * W * 2 ^ d := by
  classical
  let E : SANode P ≃
      Unit ⊕
        (Σ D : { C : Conjunction (Fin n) // C.deg ≤ d },
          Fin (P.junta D) × { A : Finset (Fin n) // A ⊆ D.1.neg }) ⊕
        (Σ C : { C : Conjunction (Fin n) // C.deg ≤ d },
          Fin (P.wit C) × { A : Finset (Fin n) // A ⊆ C.1.neg }) :=
    { toFun := fun
        | .root => Sum.inl ()
        | .lhs D r A => Sum.inr (Sum.inl ⟨D, r, A⟩)
        | .rhs C r A => Sum.inr (Sum.inr ⟨C, r, A⟩)
      invFun := fun
        | Sum.inl () => .root
        | Sum.inr (Sum.inl ⟨D, r, A⟩) => .lhs D r A
        | Sum.inr (Sum.inr ⟨C, r, A⟩) => .rhs C r A
      left_inv := fun u => by cases u <;> rfl
      right_inv := fun v => by rcases v with ⟨⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl }
  rw [Fintype.card_congr E, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma, Fintype.card_sigma]
  have hsub_card : ∀ (C : { C : Conjunction (Fin n) // C.deg ≤ d }),
      Fintype.card { A : Finset (Fin n) // A ⊆ C.1.neg } ≤ 2 ^ d := by
    intro C
    have heq : Fintype.card { A : Finset (Fin n) // A ⊆ C.1.neg } = C.1.neg.powerset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powerset.mpr hA⟩
          invFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powerset.mp hA⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powerset]
    have hle : C.1.neg.card ≤ d := by have := C.2; rw [Conjunction.deg_eq_add] at this; omega
    exact Nat.pow_le_pow_right (by omega) hle
  have hlhs : (∑ D : { C : Conjunction (Fin n) // C.deg ≤ d },
      Fintype.card (Fin (P.junta D) × { A : Finset (Fin n) // A ⊆ D.1.neg })) ≤
      (2 * n + 1) ^ d * W * 2 ^ d := by
    calc ∑ D : { C : Conjunction (Fin n) // C.deg ≤ d },
            Fintype.card (Fin (P.junta D) × { A : Finset (Fin n) // A ⊆ D.1.neg })
        ≤ ∑ _D : { C : Conjunction (Fin n) // C.deg ≤ d }, W * 2 ^ d :=
          Finset.sum_le_sum fun D _ => by
            rw [Fintype.card_prod, Fintype.card_fin]
            exact Nat.mul_le_mul (P.junta_le D) (hsub_card D)
      _ = Fintype.card { C : Conjunction (Fin n) // C.deg ≤ d } * (W * 2 ^ d) := by simp
      _ ≤ (2 * n + 1) ^ d * (W * 2 ^ d) := Nat.mul_le_mul_right _ (card_conjunction_deg_le n d)
      _ = (2 * n + 1) ^ d * W * 2 ^ d := by ring
  have hrhs : (∑ C : { C : Conjunction (Fin n) // C.deg ≤ d },
      Fintype.card (Fin (P.wit C) × { A : Finset (Fin n) // A ⊆ C.1.neg })) ≤
      (2 * n + 1) ^ d * W * 2 ^ d := by
    calc ∑ C : { C : Conjunction (Fin n) // C.deg ≤ d },
            Fintype.card (Fin (P.wit C) × { A : Finset (Fin n) // A ⊆ C.1.neg })
        ≤ ∑ _C : { C : Conjunction (Fin n) // C.deg ≤ d }, W * 2 ^ d :=
          Finset.sum_le_sum fun C _ => by
            rw [Fintype.card_prod, Fintype.card_fin]
            exact Nat.mul_le_mul (P.wit_le C) (hsub_card C)
      _ = Fintype.card { C : Conjunction (Fin n) // C.deg ≤ d } * (W * 2 ^ d) := by simp
      _ ≤ (2 * n + 1) ^ d * (W * 2 ^ d) := Nat.mul_le_mul_right _ (card_conjunction_deg_le n d)
      _ = (2 * n + 1) ^ d * W * 2 ^ d := by ring
  have hring : (2 * n + 1) ^ d * W * 2 ^ d + (2 * n + 1) ^ d * W * 2 ^ d =
      2 * (2 * n + 1) ^ d * W * 2 ^ d := by ring
  omega

/-- Monomial-by-monomial sign balance in `SANode P`: for every `S` of size `≤ d`, the number of
`+`-nodes with monomial `S` equals the number of `-`-nodes with monomial `S`. -/
private theorem SANode.card_pos_eq_card_neg {n : ℕ} {O : Type*}
    {R : QueryRel (Fin n) O} {d W : ℕ} (P : ZSheraliAdamsProof R d W)
    (S : { S : Finset (Fin n) // S.card ≤ d }) :
    (Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = true).card =
      (Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = false).card := by
  classical
  -- Express the `S`-th coordinate of `1 + ∑ junta * D - ∑ wit * C = 0` in `lowDegreeBasis d`!
  let lhsVec : lowDegree ℝ (Fin n) d :=
    ⟨1, one_mem_lowDegree d⟩ +
      ∑ D : { C : Conjunction (Fin n) // C.deg ≤ d },
        (P.junta D : ℝ) • ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩
  let rhsVec : lowDegree ℝ (Fin n) d :=
    ∑ C : { C : Conjunction (Fin n) // C.deg ≤ d },
      (P.wit C : ℝ) • ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩
  have hvec_eq : lhsVec = rhsVec := by
    ext x
    simp only [lhsVec, rhsVec, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    exact P.identity x
  have hrepr := congrArg (fun v => (monomialBasis d).repr v S) hvec_eq
  -- Compute `(monomialBasis d).repr (1) S`.
  have h1_repr : (monomialBasis d).repr ⟨1, one_mem_lowDegree d⟩ S =
      if ∅ = S.1 then (1 : ℝ) else 0 := by
    have h1 : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ (Fin n) d) =
        monomialBasis d ⟨∅, Nat.zero_le d⟩ := by
      ext x; simp [monomialBasis_apply, monomial_empty]
    rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hS : (∅ : Finset (Fin n)) = S.1
    · have : (⟨∅, Nat.zero_le d⟩ : { T : Finset (Fin n) // T.card ≤ d }) = S := Subtype.ext hS
      simp [hS]
    · have : (⟨∅, Nat.zero_le d⟩ : { T : Finset (Fin n) // T.card ≤ d }) ≠ S :=
        fun heq => hS (congrArg Subtype.val heq)
      simp [hS, this]
  -- Evaluate the signed count `∑ u, if u.mon = S then (if u.sign then 1 else -1) else 0`!
  have hdiff_zero :
      ∑ u : SANode P, (if u.mon = S.1 then (if u.sign then (1 : ℝ) else -1) else 0) = 0 := by
    let E : SANode P ≃
        Unit ⊕
          (Σ D : { C : Conjunction (Fin n) // C.deg ≤ d },
            Fin (P.junta D) × { A : Finset (Fin n) // A ⊆ D.1.neg }) ⊕
          (Σ C : { C : Conjunction (Fin n) // C.deg ≤ d },
            Fin (P.wit C) × { A : Finset (Fin n) // A ⊆ C.1.neg }) :=
      { toFun := fun
          | .root => Sum.inl ()
          | .lhs D r A => Sum.inr (Sum.inl ⟨D, r, A⟩)
          | .rhs C r A => Sum.inr (Sum.inr ⟨C, r, A⟩)
        invFun := fun
          | Sum.inl () => .root
          | Sum.inr (Sum.inl ⟨D, r, A⟩) => .lhs D r A
          | Sum.inr (Sum.inr ⟨C, r, A⟩) => .rhs C r A
        left_inv := fun u => by cases u <;> rfl
        right_inv := fun v => by rcases v with ⟨⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl }
    rw [Fintype.sum_equiv E
      (fun u => if u.mon = S.1 then (if u.sign then (1 : ℝ) else -1) else 0)
      (fun v => if (E.symm v).mon = S.1 then (if (E.symm v).sign then (1 : ℝ) else -1) else 0)
      (fun u => by simp [E.symm_apply_apply])]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma, Fintype.sum_prod_type]
    have hconj_sum : ∀ (C : { C : Conjunction (Fin n) // C.deg ≤ d }),
        ∑ A : { A : Finset (Fin n) // A ⊆ C.1.neg },
          (if C.1.pos ∪ A.1 = S.1 then (if decide (Even A.1.card) then (1 : ℝ) else -1) else 0) =
          (monomialBasis d).repr ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S := by
      intro C
      rw [lowDegreeBasis_repr_conjunction C.1 C.2 S]
      by_cases hcond : C.1.pos ⊆ S.1 ∧ S.1 ⊆ C.1.vars
      · simp only [hcond, and_self, ↓reduceIte]
        let A₀ : Finset (Fin n) := S.1 \ C.1.pos
        have hA₀_sub : A₀ ⊆ C.1.neg := fun i hi => by
          obtain ⟨hiS, hip⟩ := Finset.mem_sdiff.mp hi
          rcases Finset.mem_union.mp (hcond.2 hiS) with h | h
          · exact False.elim (hip h)
          · exact h
        rw [Finset.sum_eq_single ⟨A₀, hA₀_sub⟩]
        · have hu : C.1.pos ∪ A₀ = S.1 := Finset.union_sdiff_of_subset hcond.1
          simp only [hu, ↓reduceIte]
          by_cases hev : Even A₀.card
          · simp only [hev, decide_true, ↓reduceIte]
            exact (Even.neg_one_pow hev).symm
          · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ((Nat.not_even_iff_odd.mp hev).neg_one_pow).symm
        · intro ⟨A, hA⟩ _ hne
          have hu_ne : C.1.pos ∪ A ≠ S.1 := fun hu => by
            apply hne; apply Subtype.ext
            have hdisj : Disjoint C.1.pos A := Disjoint.mono_right hA C.1.disj
            calc A = (C.1.pos ∪ A) \ C.1.pos := (Finset.union_sdiff_cancel_left hdisj).symm
              _ = A₀ := by rw [hu]
          simp [hu_ne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨A, hA⟩ _ => ?_
        have hu_ne : C.1.pos ∪ A ≠ S.1 := fun hu =>
          hcond ⟨hu ▸ Finset.subset_union_left, hu ▸ Finset.union_subset_union_right hA⟩
        simp [hu_ne]
    have h1 : (if (E.symm (Sum.inl ())).mon = S.1 then
        (if (E.symm (Sum.inl ())).sign then (1 : ℝ) else -1) else 0) =
        (monomialBasis d).repr ⟨1, one_mem_lowDegree d⟩ S := by
      simp [E, SANode.mon, SANode.sign, h1_repr]
    have h2 : (∑ D : { C : Conjunction (Fin n) // C.deg ≤ d },
        ∑ _r : Fin (P.junta D),
          ∑ A : { A : Finset (Fin n) // A ⊆ D.1.neg },
            if (E.symm (Sum.inr (Sum.inl ⟨D, _r, A⟩))).mon = S.1 then
              (if (E.symm (Sum.inr (Sum.inl ⟨D, _r, A⟩))).sign then (1 : ℝ) else -1)
            else 0) =
        ∑ D : { C : Conjunction (Fin n) // C.deg ≤ d },
          (P.junta D : ℝ) *
            (monomialBasis d).repr ⟨D.1.toPoly, lowDegree_mono D.2 D.1.toPoly_mem_lowDegree⟩ S := by
      refine Finset.sum_congr rfl fun D _ => ?_
      have hE : ∀ (_r : Fin (P.junta D)) (A : { A : Finset (Fin n) // A ⊆ D.1.neg }),
          E.symm (Sum.inr (Sum.inl ⟨D, _r, A⟩)) = SANode.lhs D _r A := fun _ _ => rfl
      simp only [hE, SANode.mon, SANode.sign, hconj_sum D, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h3 : (∑ C : { C : Conjunction (Fin n) // C.deg ≤ d },
        ∑ _r : Fin (P.wit C),
          ∑ A : { A : Finset (Fin n) // A ⊆ C.1.neg },
            if (E.symm (Sum.inr (Sum.inr ⟨C, _r, A⟩))).mon = S.1 then
              (if (E.symm (Sum.inr (Sum.inr ⟨C, _r, A⟩))).sign then (1 : ℝ) else -1)
            else 0) =
        - ∑ C : { C : Conjunction (Fin n) // C.deg ≤ d },
          (P.wit C : ℝ) *
            (monomialBasis d).repr ⟨C.1.toPoly, lowDegree_mono C.2 C.1.toPoly_mem_lowDegree⟩ S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hflip : ∀ A : { A : Finset (Fin n) // A ⊆ C.1.neg },
          (if C.1.pos ∪ A.1 = S.1 then
            (if (!decide (Even A.1.card)) = true then (1 : ℝ) else -1) else 0) =
          - (if C.1.pos ∪ A.1 = S.1 then
            (if decide (Even A.1.card) = true then (1 : ℝ) else -1) else 0) := by
        intro A
        by_cases h : C.1.pos ∪ A.1 = S.1 <;> cases decide (Even A.1.card) <;> simp [h]
      have hE : ∀ (_r : Fin (P.wit C)) (A : { A : Finset (Fin n) // A ⊆ C.1.neg }),
          E.symm (Sum.inr (Sum.inr ⟨C, _r, A⟩)) = SANode.rhs C _r A := fun _ _ => rfl
      simp only [hE, SANode.mon, SANode.sign, hflip, Finset.sum_neg_distrib, hconj_sum C,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, h2, h3]
    simp only [lhsVec, rhsVec, map_add, map_sum, map_smul, Finsupp.add_apply,
      finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
    linarith
  have hsplit : ∑ u : SANode P, (if u.mon = S.1 then (if u.sign then (1 : ℝ) else -1) else 0) =
      ((Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = true).card : ℝ) -
      ((Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = false).card : ℝ) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hm : u.mon = S.1 <;> cases hs : u.sign <;> simp [hm]
  rw [hsplit] at hdiff_zero
  have heq_r : ((Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = true).card : ℝ) =
      ((Finset.univ.filter fun u : SANode P => u.mon = S.1 ∧ u.sign = false).card : ℝ) := by
    linarith
  exact_mod_cast heq_r

/-- Finite `ℤ-SA → PPADS` conversion: any degree-`d`, magnitude-`W` `ℤ`-Sherali–Adams proof of
totality for `R` (`ι = Fin n`) yields a depth-`d` decision-tree reduction from `R` to
`Sink-of-Line` on `2 ^ m` nodes, where `m = Nat.clog 2 (Fintype.card (SANode P))`. -/
theorem sinkOfLine_reduction_of_zSA {n : ℕ} {O : Type*}
    {R : QueryRel (Fin n) O} {d W : ℕ} (hTot : IsTotal R) (P : ZSheraliAdamsProof R d W) :
    ∃ (m : ℕ), 2 ^ m ≤ 2 * (1 + 2 * (2 * n + 1) ^ d * W * 2 ^ d) ∧
      ∃ red : DTReduction R (sinkOfLineRel (2 ^ m) (Nat.two_pow_pos m)),
        red.IsDepthBounded d := by
  classical
  let N0 := Fintype.card (SANode P)
  have hN0_pos : 0 < N0 := Fintype.card_pos_iff.mpr ⟨SANode.root⟩
  let m := Nat.clog 2 N0
  let M := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hN0_le_M : N0 ≤ M := Nat.le_pow_clog (by omega) N0
  have hM_le : M ≤ 2 * N0 := by
    by_cases hN1 : N0 ≤ 1
    · have hm0 : m = 0 := by
        have hN01 : N0 = 1 := by omega
        dsimp only [m]; rw [hN01]; decide
      dsimp only [M]; rw [hm0]; omega
    · have hm1 : 1 ≤ m := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (m - 1) < N0 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
      have hpow : M = 2 * 2 ^ (m - 1) := by
        dsimp only [M]; conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      omega
  have hM_bound : M ≤ 2 * (1 + 2 * (2 * n + 1) ^ d * W * 2 ^ d) :=
    hM_le.trans (Nat.mul_le_mul_left 2 (SANode.card_le P))
  -- Embed `SANode P ↪ Fin M` with `SANode.root ↦ 0`!
  let e0 : SANode P ≃ Fin N0 := Fintype.equivFin (SANode P)
  let e1 : SANode P ≃ Fin N0 := e0.trans (Equiv.swap (e0 .root) ⟨0, hN0_pos⟩)
  have he1_root : e1 .root = ⟨0, hN0_pos⟩ := by simp [e1]
  let emb : SANode P ↪ Fin M :=
    e1.toEmbedding.trans ⟨Fin.castLE hN0_le_M, Fin.castLE_injective hN0_le_M⟩
  have hemb_root : emb .root = ⟨0, hM_pos⟩ := by
    ext; simpa [emb] using congrArg Fin.val he1_root
  -- Monomial matching `monMatch : {u // u.sign = true} ≃ {u // u.sign = false}` preserving `mon`!
  have hmon_deg : ∀ u : SANode P, u.mon.card ≤ d := fun u =>
    (Finset.card_le_card u.mon_subset_vars).trans u.card_vars_le
  have hex_fiber : ∀ S : { S : Finset (Fin n) // S.card ≤ d },
      Nonempty ({ u : SANode P // u.mon = S.1 ∧ u.sign = true } ≃
                { u : SANode P // u.mon = S.1 ∧ u.sign = false }) := fun S => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact SANode.card_pos_eq_card_neg P S
  let fibEquiv (S : { S : Finset (Fin n) // S.card ≤ d }) :=
    Classical.choice (hex_fiber S)
  let monMatch : { u : SANode P // u.sign = true } ≃ { u : SANode P // u.sign = false } :=
    { toFun := fun ⟨u, hu⟩ =>
        let w := fibEquiv ⟨u.mon, hmon_deg u⟩ ⟨u, rfl, hu⟩
        ⟨w.1, w.2.2⟩
      invFun := fun ⟨v, hv⟩ =>
        let u := (fibEquiv ⟨v.mon, hmon_deg v⟩).symm ⟨v, rfl, hv⟩
        ⟨u.1, u.2.2⟩
      left_inv := fun ⟨u, hu⟩ => by
        dsimp only
        have hback_aux : ∀ (S₁ S₂ : { S : Finset (Fin n) // S.card ≤ d }) (hEq : S₁ = S₂)
            (a : { u : SANode P // u.mon = S₁.1 ∧ u.sign = true })
            (b : { u : SANode P // u.mon = S₂.1 ∧ u.sign = false }),
            (fibEquiv S₁ a).1 = b.1 → ((fibEquiv S₂).symm b).1 = a.1 := by
          rintro S₁ _ rfl a b hab
          have hb : fibEquiv S₁ a = b := Subtype.ext hab
          rw [← hb, Equiv.symm_apply_apply]
        set w := fibEquiv ⟨u.mon, hmon_deg u⟩ ⟨u, rfl, hu⟩
        exact Subtype.ext (hback_aux ⟨u.mon, hmon_deg u⟩ ⟨w.1.mon, hmon_deg w.1⟩
          (Subtype.ext w.2.1.symm) ⟨u, rfl, hu⟩ ⟨w.1, rfl, w.2.2⟩ rfl)
      right_inv := fun ⟨v, hv⟩ => by
        dsimp only
        have hfwd_aux : ∀ (S₁ S₂ : { S : Finset (Fin n) // S.card ≤ d }) (hEq : S₁ = S₂)
            (b : { u : SANode P // u.mon = S₁.1 ∧ u.sign = false })
            (a : { u : SANode P // u.mon = S₂.1 ∧ u.sign = true }),
            ((fibEquiv S₁).symm b).1 = a.1 → (fibEquiv S₂ a).1 = b.1 := by
          rintro S₁ _ rfl b a hab
          have ha : (fibEquiv S₁).symm b = a := Subtype.ext hab
          rw [← ha, Equiv.apply_symm_apply]
        set u := (fibEquiv ⟨v.mon, hmon_deg v⟩).symm ⟨v, rfl, hv⟩
        exact Subtype.ext (hfwd_aux ⟨v.mon, hmon_deg v⟩ ⟨u.1.mon, hmon_deg u.1⟩
          (Subtype.ext u.2.1.symm) ⟨v, rfl, hv⟩ ⟨u.1, rfl, u.2.2⟩ rfl) }
  have hmonMatch_mon : ∀ u : { u : SANode P // u.sign = true }, (monMatch u).1.mon = u.1.mon := by
    intro ⟨u, hu⟩; exact (fibEquiv ⟨u.mon, hmon_deg u⟩ ⟨u, rfl, hu⟩).2.1
  -- Active predicate and within-conjunction toggle involution!
  let isActive (u : SANode P) (x : Fin n → Bool) : Prop :=
    ∀ i ∈ u.mon, x i = true
  let toggleSet (neg : Finset (Fin n)) (A : { A : Finset (Fin n) // A ⊆ neg })
      (x : Fin n → Bool) : Option { A : Finset (Fin n) // A ⊆ neg } :=
    let Q1 := neg.filter fun j => x j = true
    if hne : Q1.Nonempty then
      let j := Q1.min' hne
      have hj_neg : j ∈ neg := (Finset.mem_filter.mp (Finset.min'_mem Q1 hne)).1
      if hjA : j ∈ A.1 then
        some ⟨A.1.erase j, (Finset.erase_subset j A.1).trans A.2⟩
      else
        some ⟨insert j A.1, Finset.insert_subset hj_neg A.2⟩
    else none
  have htoggle_invol : ∀ (neg : Finset (Fin n)) (A : { A : Finset (Fin n) // A ⊆ neg })
      (x : Fin n → Bool) (B : { A : Finset (Fin n) // A ⊆ neg }),
      toggleSet neg A x = some B →
      toggleSet neg B x = some A ∧ (Even B.1.card ↔ ¬ Even A.1.card) := by
    intro neg A x B hAB
    dsimp only [toggleSet] at hAB ⊢
    by_cases hne : (neg.filter fun j => x j = true).Nonempty
    · simp only [hne, ↓reduceDIte] at hAB ⊢
      by_cases hjA : (neg.filter fun j => x j = true).min' hne ∈ A.1
      · simp only [hjA, ↓reduceDIte, Option.some.injEq] at hAB
        subst hAB
        have hnot : (neg.filter fun j => x j = true).min' hne ∉ A.1.erase _ :=
          Finset.notMem_erase _ _
        simp only [hnot, ↓reduceDIte, Option.some.injEq]
        refine ⟨Subtype.ext (Finset.insert_erase hjA), ?_⟩
        have hcard : (A.1.erase _).card + 1 = A.1.card := Finset.card_erase_add_one hjA
        rw [← hcard, Nat.even_add_one, not_not]
      · simp only [hjA, ↓reduceDIte, Option.some.injEq] at hAB
        subst hAB
        have hmem : (neg.filter fun j => x j = true).min' hne ∈ insert _ A.1 :=
          Finset.mem_insert_self _ _
        simp only [hmem, ↓reduceDIte, Option.some.injEq]
        refine ⟨Subtype.ext (Finset.erase_insert hjA), ?_⟩
        rw [Finset.card_insert_of_notMem hjA, Nat.even_add_one]
    · simp only [hne, ↓reduceDIte, reduceCtorEq] at hAB
  -- Cleaner active-preservation for `toggleSet`:
  have htoggle_active : ∀ (neg : Finset (Fin n)) (A B : { A : Finset (Fin n) // A ⊆ neg })
      (x : Fin n → Bool), toggleSet neg A x = some B →
      ((∀ i ∈ A.1, x i = true) ↔ (∀ i ∈ B.1, x i = true)) := by
    intro neg A B x hAB
    dsimp only [toggleSet] at hAB
    by_cases hne : (neg.filter fun j => x j = true).Nonempty
    · simp only [hne, ↓reduceDIte] at hAB
      have hjx : x ((neg.filter fun j => x j = true).min' hne) = true :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      by_cases hjA : (neg.filter fun j => x j = true).min' hne ∈ A.1
      · simp only [hjA, ↓reduceDIte, Option.some.injEq] at hAB
        subst hAB
        constructor
        · intro h i hi; exact h i (Finset.mem_of_mem_erase hi)
        · intro h i hi
          by_cases heq : i = (neg.filter fun j => x j = true).min' hne
          · rw [heq]; exact hjx
          · exact h i (Finset.mem_erase.mpr ⟨heq, hi⟩)
      · simp only [hjA, ↓reduceDIte, Option.some.injEq] at hAB
        subst hAB
        constructor
        · intro h i hi
          rcases Finset.mem_insert.mp hi with rfl | hiA
          · exact hjx
          · exact h i hiA
        · intro h i hi; exact h i (Finset.mem_insert_of_mem hi)
    · simp only [hne, ↓reduceDIte, reduceCtorEq] at hAB
  -- Within-conjunction matching on `SANode P`:
  let conjMatch (u : SANode P) (x : Fin n → Bool) : Option (SANode P) :=
    match u with
    | .root => none
    | .lhs D r A => (toggleSet D.1.neg A x).map fun B => SANode.lhs D r B
    | .rhs C r A => (toggleSet C.1.neg A x).map fun B => SANode.rhs C r B
  have hconjMatch_spec : ∀ (u w : SANode P) (x : Fin n → Bool),
      conjMatch u x = some w →
      conjMatch w x = some u ∧ w.sign = !u.sign ∧ (isActive u x ↔ isActive w x) := by
    intro u w x huw
    cases u with
    | root => simp [conjMatch] at huw
    | lhs D r A =>
      simp only [conjMatch, Option.map_eq_some_iff] at huw
      obtain ⟨B, hAB, rfl⟩ := huw
      obtain ⟨hBA, hpar⟩ := htoggle_invol D.1.neg A x B hAB
      have hact := htoggle_active D.1.neg A B x hAB
      refine ⟨by simp [conjMatch, hBA], ?_, ?_⟩
      · simp only [SANode.sign]
        by_cases hev : Even A.1.card
        · have hnev : ¬ Even B.1.card := fun h => (hpar.mp h) hev
          simp [hev, hnev]
        · have hevB : Even B.1.card := hpar.mpr hev
          simp [hev, hevB]
      · simp only [isActive, SANode.mon, Finset.mem_union]
        constructor
        · intro h i hi; rcases hi with hi | hi
          · exact h i (Or.inl hi)
          · exact hact.mp (fun j hj => h j (Or.inr hj)) i hi
        · intro h i hi; rcases hi with hi | hi
          · exact h i (Or.inl hi)
          · exact hact.mpr (fun j hj => h j (Or.inr hj)) i hi
    | rhs C r A =>
      simp only [conjMatch, Option.map_eq_some_iff] at huw
      obtain ⟨B, hAB, rfl⟩ := huw
      obtain ⟨hBA, hpar⟩ := htoggle_invol C.1.neg A x B hAB
      have hact := htoggle_active C.1.neg A B x hAB
      refine ⟨by simp [conjMatch, hBA], ?_, ?_⟩
      · simp only [SANode.sign]
        by_cases hev : Even A.1.card
        · have hnev : ¬ Even B.1.card := fun h => (hpar.mp h) hev
          simp [hev, hnev]
        · have hevB : Even B.1.card := hpar.mpr hev
          simp [hev, hevB]
      · simp only [isActive, SANode.mon, Finset.mem_union]
        constructor
        · intro h i hi; rcases hi with hi | hi
          · exact h i (Or.inl hi)
          · exact hact.mp (fun j hj => h j (Or.inr hj)) i hi
        · intro h i hi; rcases hi with hi | hi
          · exact h i (Or.inl hi)
          · exact hact.mpr (fun j hj => h j (Or.inr hj)) i hi
  -- Define `succF` and `predF` on `Fin M`!
  let succNode (u : SANode P) (x : Fin n → Bool) : Fin M :=
    if isActive u x then
      if hs : u.sign = true then
        emb (monMatch ⟨u, hs⟩).1
      else
        match conjMatch u x with
        | some w => emb w
        | none => emb u
    else emb u
  let predNode (u : SANode P) (x : Fin n → Bool) : Fin M :=
    if isActive u x then
      if hs : u.sign = false then
        emb (monMatch.symm ⟨u, hs⟩).1
      else
        match conjMatch u x with
        | some w => emb w
        | none => emb u
    else emb u
  -- Both `succNode u` and `predNode u` depend ONLY on `u.vars`!
  have hdepend : ∀ (u : SANode P) (x y : Fin n → Bool),
      (∀ i ∈ u.vars, x i = y i) → succNode u x = succNode u y ∧ predNode u x = predNode u y := by
    intro u x y hxy
    have hact_iff : isActive u x ↔ isActive u y := by
      simp only [isActive]
      exact forall₂_congr fun i hi => by rw [hxy i (u.mon_subset_vars hi)]
    have htoggle_congr : ∀ (neg : Finset (Fin n)) (A : { A : Finset (Fin n) // A ⊆ neg }),
        (∀ j ∈ neg, x j = y j) → toggleSet neg A x = toggleSet neg A y := by
      intro neg A hneg
      have hf : (neg.filter fun j => x j = true) = neg.filter fun j => y j = true := by
        ext j; simp only [Finset.mem_filter]
        exact and_congr_right fun hj => by rw [hneg j hj]
      dsimp only [toggleSet]
      by_cases hne : (neg.filter fun j => x j = true).Nonempty
      · have hne' : (neg.filter fun j => y j = true).Nonempty := hf ▸ hne
        have hmin : (neg.filter fun j => x j = true).min' hne =
            (neg.filter fun j => y j = true).min' hne' := by
          congr 1
        simp only [hne, hne', ↓reduceDIte]
        by_cases hjA : (neg.filter fun j => x j = true).min' hne ∈ A.1
        · have hjA' : (neg.filter fun j => y j = true).min' hne' ∈ A.1 := hmin ▸ hjA
          simp only [hjA, hjA', ↓reduceDIte, Option.some.injEq]
          exact Subtype.ext (by dsimp only; rw [hmin])
        · have hjA' : (neg.filter fun j => y j = true).min' hne' ∉ A.1 := hmin ▸ hjA
          simp only [hjA, hjA', ↓reduceDIte, Option.some.injEq]
          exact Subtype.ext (by dsimp only; rw [hmin])
      · have hne' : ¬ (neg.filter fun j => y j = true).Nonempty := hf ▸ hne
        simp only [hne, hne', ↓reduceDIte]
    have hcm_eq : conjMatch u x = conjMatch u y := by
      cases u with
      | root => rfl
      | lhs D r A =>
        simp only [conjMatch]
        rw [htoggle_congr D.1.neg A fun j hj => hxy j (Finset.mem_union_right _ hj)]
      | rhs C r A =>
        simp only [conjMatch]
        rw [htoggle_congr C.1.neg A fun j hj => hxy j (Finset.mem_union_right _ hj)]
    constructor <;> simp only [succNode, predNode, hact_iff, hcm_eq]
  -- Map `v : Fin M` to `Option (SANode P)` via `emb`.
  let preImg (v : Fin M) : Option (SANode P) :=
    if h : ∃ u : SANode P, emb u = v then some h.choose else none
  have hpreImg_emb : ∀ u : SANode P, preImg (emb u) = some u := by
    intro u
    have h : ∃ u' : SANode P, emb u' = emb u := ⟨u, rfl⟩
    simp only [preImg, h, ↓reduceDIte, Option.some.injEq]
    exact emb.injective h.choose_spec
  let succF (v : Fin M) (x : Fin n → Bool) : Fin M :=
    match preImg v with
    | some u => succNode u x
    | none => v
  let predF (v : Fin M) (x : Fin n → Bool) : Fin M :=
    match preImg v with
    | some u => predNode u x
    | none => v
  -- Dummy valid output for non-sink leaves of `g`.
  let oDummy : O := (hTot (fun _ => false)).choose
  -- Construct the depth-`d` `DTReduction`!
  let red : DTReduction R (sinkOfLineRel M hM_pos) :=
    { f := fun idx =>
        let p1 := finProdFinEquiv.symm idx
        let v : Fin M := p1.1
        let p2 := finProdFinEquiv.symm p1.2
        let side : Fin 2 := p2.1
        let bit : Fin (bitWidth M) := p2.2
        match preImg v with
        | some u =>
          dtQueryList
            (fun vals =>
              encodeFin (if side.val = 0 then succNode u vals else predNode u vals) bit)
            (u.vars.sort (· ≤ ·)) (fun _ => false)
        | none => .leaf (encodeFin v bit)
      g := fun v =>
        match preImg v with
        | some (.rhs C r _) =>
          have hne : P.wit C ≠ 0 := by have := r.isLt; omega
          .leaf (P.wit_support C hne).choose
        | _ => .leaf oDummy
      correct := fun x v hv => by
        -- Show `decodeSolSucc` / `decodeSolPred` match `succF` / `predF`!
        let y := fun idx =>
          (let p1 := finProdFinEquiv.symm idx
           let v' : Fin M := p1.1
           let p2 := finProdFinEquiv.symm p1.2
           let side : Fin 2 := p2.1
           let bit : Fin (bitWidth M) := p2.2
           match preImg v' with
           | some u =>
             dtQueryList
               (fun vals =>
                 encodeFin (if side.val = 0 then succNode u vals else predNode u vals) bit)
               (u.vars.sort (· ≤ ·)) (fun _ => false)
           | none => .leaf (encodeFin v' bit)).eval x
        have hsucc_eq : ∀ w : Fin M, decodeSolSucc hM_pos y w = succF w x := by
          intro w
          rw [decodeSolSucc_apply]
          unfold succF
          cases hp : preImg w with
          | none =>
            have hbits : (fun b : Fin (bitWidth M) =>
                y (finProdFinEquiv (w, finProdFinEquiv ((0 : Fin 2), b)))) = encodeFin w := by
              funext b
              simp only [y, Equiv.symm_apply_apply, hp, DecisionTree.eval_leaf]
            rw [hbits, decodeFin_encodeFin hM_pos]
          | some u =>
            have hbits : (fun b : Fin (bitWidth M) =>
                y (finProdFinEquiv (w, finProdFinEquiv ((0 : Fin 2), b)))) =
                encodeFin (succNode u x) := by
              funext b
              simp only [y, Equiv.symm_apply_apply, hp, Fin.val_zero, ↓reduceIte, eval_dtQueryList]
              have heq := (hdepend u
                (fun j => if j ∈ u.vars.sort (· ≤ ·) then x j else false) x
                (fun i hi => by
                  have hmem : i ∈ u.vars.sort (· ≤ ·) :=
                    (Finset.mem_sort (r := (· ≤ ·))).mpr hi
                  simp [hmem])).1
              rw [heq]
            rw [hbits, decodeFin_encodeFin hM_pos]
        have hpred_eq : ∀ w : Fin M, decodeSolPred hM_pos y w = predF w x := by
          intro w
          rw [decodeSolPred_apply]
          unfold predF
          cases hp : preImg w with
          | none =>
            have hbits : (fun b : Fin (bitWidth M) =>
                y (finProdFinEquiv (w, finProdFinEquiv ((1 : Fin 2), b)))) = encodeFin w := by
              funext b
              simp only [y, Equiv.symm_apply_apply, hp, DecisionTree.eval_leaf]
            rw [hbits, decodeFin_encodeFin hM_pos]
          | some u =>
            have hbits : (fun b : Fin (bitWidth M) =>
                y (finProdFinEquiv (w, finProdFinEquiv ((1 : Fin 2), b)))) =
                encodeFin (predNode u x) := by
              funext b
              simp only [y, Equiv.symm_apply_apply, hp, eval_dtQueryList]
              have h10 : ((1 : Fin 2).val = 0) = False := by decide
              simp only [h10, ↓reduceIte]
              have heq := (hdepend u
                (fun j => if j ∈ u.vars.sort (· ≤ ·) then x j else false) x
                (fun i hi => by
                  have hmem : i ∈ u.vars.sort (· ≤ ·) :=
                    (Finset.mem_sort (r := (· ≤ ·))).mpr hi
                  simp [hmem])).2
              rw [heq]
            rw [hbits, decodeFin_encodeFin hM_pos]
        -- Helper: every active `+`-node has an outgoing edge in `y`!
        have hout_of_pos : ∀ (u : SANode P) (hs : u.sign = true), isActive u x →
            solHasOut hM_pos y (emb u) := by
          intro u hs hact
          let w := (monMatch ⟨u, hs⟩).1
          have hw_sign : w.sign = false := (monMatch ⟨u, hs⟩).2
          have hw_act : isActive w x := by
            intro i hi; exact hact i (by rwa [← hmonMatch_mon ⟨u, hs⟩])
          have hne : emb u ≠ emb w := fun h => by
            have huw : u = w := emb.injective h
            rw [← huw, hs] at hw_sign; cases hw_sign
          have hs_eq : decodeSolSucc hM_pos y (emb u) = emb w := by
            rw [hsucc_eq]; simp [succF, hpreImg_emb, succNode, hact, hs, w]
          have hp_eq : decodeSolPred hM_pos y (emb w) = emb u := by
            rw [hpred_eq]
            have hback : (monMatch.symm ⟨w, hw_sign⟩).1 = u :=
              congrArg Subtype.val (monMatch.symm_apply_apply ⟨u, hs⟩)
            simp [predF, hpreImg_emb, predNode, hw_act, hw_sign, hback]
          exact ⟨by rw [hs_eq]; exact hne, rfl, by rw [hs_eq]; exact hp_eq⟩
        -- Helper: `0 = emb .root` is ALWAYS a source!
        have hroot_src : solIsSource hM_pos y ⟨0, hM_pos⟩ := by
          rw [← hemb_root]
          refine ⟨?_, hout_of_pos .root rfl (fun _ h => nomatch h)⟩
          intro hin
          have hp0 : decodeSolPred hM_pos y (emb .root) = emb .root := by
            rw [hpred_eq]; simp [predF, hpreImg_emb, predNode, SANode.sign, conjMatch]
          exact hin.1 hp0
        -- Therefore `v ≠ 0` and `solIsSink hM_pos y v`!
        rcases hv with ⟨_, hnsrc⟩ | ⟨hv0, hvin, hvout⟩
        · exact False.elim (hnsrc hroot_src)
        · -- `v` must be `emb u` for some active `u`!
          have hpre : ∃ u : SANode P, preImg v = some u := by
            cases hp : preImg v with
            | some u => exact ⟨u, rfl⟩
            | none =>
              have : decodeSolPred hM_pos y v = v := by rw [hpred_eq]; simp [predF, hp]
              exact False.elim (hvin.1 this)
          obtain ⟨u, hu_pre⟩ := hpre
          have hv_eq : emb u = v := by
            dsimp only [preImg] at hu_pre
            by_cases hex : ∃ u' : SANode P, emb u' = v
            · simp only [hex, ↓reduceDIte, Option.some.injEq] at hu_pre
              rw [← hu_pre]; exact hex.choose_spec
            · simp only [hex, ↓reduceDIte, reduceCtorEq] at hu_pre
          subst hv_eq
          have hu_act : isActive u x := by
            by_contra hna
            have : decodeSolPred hM_pos y (emb u) = emb u := by
              rw [hpred_eq]; simp only [predF, hu_pre, predNode, hna, ↓reduceIte]
            exact hvin.1 this
          have hu_sign : u.sign = false := by
            by_contra hns
            have hs : u.sign = true := by
              cases h : u.sign with
              | false => exact False.elim (hns h)
              | true => rfl
            exact hvout (hout_of_pos u hs hu_act)
          -- Also `conjMatch u x = none`, else `emb u` would have an outgoing edge!
          have hcm_none : conjMatch u x = none := by
            cases hcm : conjMatch u x with
            | none => rfl
            | some w =>
              exfalso; apply hvout
              obtain ⟨hwu, hw_sign, hact_iff⟩ := hconjMatch_spec u w x hcm
              have hw_sign_t : w.sign = true := by rw [hw_sign, hu_sign]; rfl
              have hw_act : isActive w x := hact_iff.mp hu_act
              have hne : emb u ≠ emb w := fun h => by
                have heq := emb.injective h
                rw [← heq, hu_sign] at hw_sign_t; cases hw_sign_t
              have hs_eq : decodeSolSucc hM_pos y (emb u) = emb w := by
                rw [hsucc_eq]
                simp only [succF, hu_pre, succNode, hu_act, ↓reduceIte, hu_sign, Bool.false_eq_true,
                  ↓reduceDIte, hcm]
              have hp_eq : decodeSolPred hM_pos y (emb w) = emb u := by
                rw [hpred_eq]
                simp only [predF, hpreImg_emb, predNode, hw_act, ↓reduceIte, hw_sign_t,
                  Bool.true_eq_false, ↓reduceDIte, hwu]
              exact ⟨by rw [hs_eq]; exact hne, rfl, by rw [hs_eq]; exact hp_eq⟩
          -- Case analysis on `u`: must be `SANode.rhs C r A` with `C.1.Satisfies x`!
          cases u with
          | root => simp only [SANode.sign, Bool.true_eq_false] at hu_sign
          | lhs D r A =>
            exfalso
            have hodd : ¬ Even A.1.card := by simpa [SANode.sign] using hu_sign
            have hAne : A.1.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              rintro h0; exact hodd (by rw [h0]; simp)
            obtain ⟨j, hjA⟩ := hAne
            have hjQ : j ∈ D.1.neg.filter fun i => x i = true :=
              Finset.mem_filter.mpr ⟨A.2 hjA, hu_act j (Finset.mem_union_right _ hjA)⟩
            have hQne : (D.1.neg.filter fun i => x i = true).Nonempty := ⟨j, hjQ⟩
            dsimp only [conjMatch, toggleSet] at hcm_none
            simp only [hQne, ↓reduceDIte] at hcm_none
            by_cases hj : (D.1.neg.filter fun i => x i = true).min' hQne ∈ A.1 <;>
              simp [hj] at hcm_none
          | rhs C r A =>
            have hQempty : (C.1.neg.filter fun i => x i = true) = ∅ := by
              by_contra hne
              have hQne := Finset.nonempty_iff_ne_empty.mpr hne
              dsimp only [conjMatch, toggleSet] at hcm_none
              simp only [hQne, ↓reduceDIte] at hcm_none
              by_cases hj : (C.1.neg.filter fun i => x i = true).min' hQne ∈ A.1 <;>
                simp [hj] at hcm_none
            have hsat : C.1.Satisfies x := by
              refine ⟨fun i hi => hu_act i (Finset.mem_union_left _ hi), fun j hj => ?_⟩
              cases hxj : x j
              · rfl
              · exfalso
                have : j ∈ C.1.neg.filter fun i => x i = true := Finset.mem_filter.mpr ⟨hj, hxj⟩
                rw [hQempty] at this; exact Finset.notMem_empty j this
            have hne : P.wit C ≠ 0 := by have := r.isLt; omega
            dsimp only
            rw [hu_pre]
            exact (P.wit_support C hne).choose_spec x hsat }
  refine ⟨m, hM_bound, red, fun idx => ?_, fun v => ?_⟩
  · dsimp only [red]
    cases preImg (finProdFinEquiv.symm idx).1 with
    | none => simp
    | some u =>
      rw [depth_dtQueryList, Finset.length_sort]
      exact u.card_vars_le
  · dsimp only [red]
    cases preImg v with
    | none => simp
    | some u => cases u <;> simp

/-- **Theorem `thm:sa-theorem`** (`main.tex:1418`, Göös et al. 2022):
`R ∈ PPADS^{dt}` if and only if `R` admits `poly(log n)`-degree, `2^{poly(log n)}`-magnitude
`ℤ`-Sherali–Adams proofs of totality. -/
theorem mem_PPADSdt_iff_hasPolyLogZSA (R : SearchFamily) :
    R ∈ PPADSdt ↔ HasPolyLogZSA R := by
  constructor
  · rintro ⟨C, c, hred⟩
    let K := 20 * (C + 2) ^ 2 + 20
    refine ⟨K, 2 * c + 2, fun n => ?_⟩
    set L := logSize (R.inputLen n)
    have hL1 : 1 ≤ L := one_le_logSize _
    obtain ⟨m, hmSize, red, hred_d⟩ := hred n
    have hm_le : m ≤ logSize (sinkOfLineFamily.inputLen m) := by
      rw [sinkOfLineFamily_inputLen]
      have h1 : 2 ^ m ≤ 2 ^ m * (2 * bitWidth (2 ^ m)) :=
        Nat.le_mul_of_pos_right _ (by have := one_le_bitWidth (2 ^ m); omega)
      exact (Nat.clog_pow 2 m (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
    have hbw : bitWidth (2 ^ m) ≤ m + 1 := by
      rw [bitWidth_two_pow]; omega
    obtain ⟨P⟩ := zSA_of_sinkOfLine_reduction (Nat.two_pow_pos m) red hred_d
    set d₀ := 4 * (C * L ^ c + C) * bitWidth (2 ^ m) + (C * L ^ c + C)
    set W₀ := 2 * 2 ^ m * 2 ^ d₀
    have hCL : C * L ^ c + C ≤ (2 * C) * L ^ c := by
      have : 1 ≤ L ^ c := one_le_pow₀ hL1; nlinarith
    have hmL : m ≤ 2 * C * L ^ c := hm_le.trans (hmSize.trans hCL)
    have h1_bound : (C * L ^ c + C) * bitWidth (2 ^ m) ≤
        (4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2) := by
      have h1 : (C * L ^ c + C) * bitWidth (2 ^ m) ≤ (2 * C * L ^ c) * (2 * C * L ^ c + 1) :=
        Nat.mul_le_mul hCL (by omega)
      have hpow1 : L ^ c ≤ L ^ (2 * c + 2) := Nat.pow_le_pow_right hL1 (by omega)
      have hpow2 : L ^ c * L ^ c ≤ L ^ (2 * c + 2) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right hL1 (by omega)
      calc (C * L ^ c + C) * bitWidth (2 ^ m)
          ≤ (2 * C * L ^ c) * (2 * C * L ^ c + 1) := h1
        _ = 4 * C ^ 2 * (L ^ c * L ^ c) + 2 * C * L ^ c := by ring
        _ ≤ 4 * C ^ 2 * L ^ (2 * c + 2) + 2 * C * L ^ (2 * c + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow2) (Nat.mul_le_mul_left _ hpow1)
        _ = (4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2) := by ring
    have hpow1 : L ^ c ≤ L ^ (2 * c + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have hCL_big : C * L ^ c + C ≤ 2 * C * L ^ (2 * c + 2) :=
      hCL.trans (Nat.mul_le_mul_left _ hpow1)
    have hmL_big : m ≤ 2 * C * L ^ (2 * c + 2) :=
      hmL.trans (Nat.mul_le_mul_left _ hpow1)
    have hL2 : 1 ≤ L ^ (2 * c + 2) := one_le_pow₀ hL1
    have hK_coeff : 4 * (4 * C ^ 2 + 2 * C) + 4 * C + 1 ≤ K := by dsimp only [K]; nlinarith
    have hd₀_le : d₀ ≤ K * L ^ (2 * c + 2) + K := by
      have hmul : 4 * ((C * L ^ c + C) * bitWidth (2 ^ m)) ≤
          4 * ((4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2)) := Nat.mul_le_mul_left 4 h1_bound
      dsimp only [d₀]
      calc 4 * (C * L ^ c + C) * bitWidth (2 ^ m) + (C * L ^ c + C)
          = 4 * ((C * L ^ c + C) * bitWidth (2 ^ m)) + (C * L ^ c + C) := by ring
        _ ≤ 4 * ((4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2)) + 2 * C * L ^ (2 * c + 2) :=
            Nat.add_le_add hmul hCL_big
        _ = (4 * (4 * C ^ 2 + 2 * C) + 2 * C) * L ^ (2 * c + 2) := by ring
        _ ≤ K * L ^ (2 * c + 2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ K * L ^ (2 * c + 2) + K := Nat.le_add_right _ _
    have hW₀_le : W₀ ≤ 2 ^ (K * L ^ (2 * c + 2) + K) := by
      have hexp : 1 + m + d₀ ≤ K * L ^ (2 * c + 2) + K := by
        have hmul : 4 * ((C * L ^ c + C) * bitWidth (2 ^ m)) ≤
            4 * ((4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2)) := Nat.mul_le_mul_left 4 h1_bound
        dsimp only [d₀]
        calc 1 + m + (4 * (C * L ^ c + C) * bitWidth (2 ^ m) + (C * L ^ c + C))
            = 1 + m + 4 * ((C * L ^ c + C) * bitWidth (2 ^ m)) + (C * L ^ c + C) := by ring
          _ ≤ L ^ (2 * c + 2) + 2 * C * L ^ (2 * c + 2) +
              4 * ((4 * C ^ 2 + 2 * C) * L ^ (2 * c + 2)) + 2 * C * L ^ (2 * c + 2) := by
              omega
          _ = (4 * (4 * C ^ 2 + 2 * C) + 4 * C + 1) * L ^ (2 * c + 2) := by ring
          _ ≤ K * L ^ (2 * c + 2) := Nat.mul_le_mul_right _ hK_coeff
          _ ≤ K * L ^ (2 * c + 2) + K := Nat.le_add_right _ _
      calc W₀ = 2 ^ 1 * 2 ^ m * 2 ^ d₀ := by simp [W₀]
        _ = 2 ^ (1 + m + d₀) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (K * L ^ (2 * c + 2) + K) := Nat.pow_le_pow_right (by omega) hexp
    -- Lift `P : ZSheraliAdamsProof (R.rel n) d₀ W₀` to larger degree & weight!
    let liftFn (f : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₀ } → ℕ) :
        { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ K * L ^ (2 * c + 2) + K } → ℕ :=
      fun C => if h : C.1.deg ≤ d₀ then f ⟨C.1, h⟩ else 0
    have hsum_lift' : ∀ (f : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₀ } → ℕ)
        (x : Fin (R.inputLen n) → Bool),
        ∑ C : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ K * L ^ (2 * c + 2) + K },
          (liftFn f C : ℝ) * C.1.toPoly x =
        ∑ C : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₀ },
          (f C : ℝ) * C.1.toPoly x := by
      intro f x
      let Ssub : Finset { C : Conjunction (Fin (R.inputLen n)) //
          C.deg ≤ K * L ^ (2 * c + 2) + K } :=
        Finset.univ.filter fun C => C.1.deg ≤ d₀
      rw [← Finset.sum_subset (Finset.subset_univ Ssub)]
      · refine Finset.sum_bij (fun C hC => ⟨C.1, (Finset.mem_filter.mp hC).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun C₁ _ C₂ _ h => by
            have hv : C₁.1 = C₂.1 :=
              congrArg (fun x : { C : Conjunction (Fin (R.inputLen n)) // C.deg ≤ d₀ } => x.1) h
            exact Subtype.ext hv)
          (fun C _ => ⟨⟨C.1, C.2.trans hd₀_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, Subtype.ext rfl⟩)
          (fun C hC => by simp [liftFn, (Finset.mem_filter.mp hC).2])
      · intro C _ hnot
        have hnd : ¬ C.1.deg ≤ d₀ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [liftFn, hnd]
    refine ⟨⟨liftFn P.junta, liftFn P.wit, ?_, ?_, ?_, ?_⟩⟩
    · intro C hne
      dsimp only [liftFn] at hne
      split_ifs at hne with hle
      · exact P.wit_support ⟨C.1, hle⟩ hne
      · exact False.elim (hne rfl)
    · intro D; dsimp only [liftFn]; split_ifs with hle
      · exact (P.junta_le ⟨D.1, hle⟩).trans hW₀_le
      · exact Nat.zero_le _
    · intro C; dsimp only [liftFn]; split_ifs with hle
      · exact (P.wit_le ⟨C.1, hle⟩).trans hW₀_le
      · exact Nat.zero_le _
    · intro x; rw [hsum_lift', hsum_lift']; exact P.identity x
  · rintro ⟨C, c, hZ⟩
    let K := 20 * (C + 2) + 20
    refine ⟨K, c + 2, fun n => ?_⟩
    set L := logSize (R.inputLen n)
    have hL1 : 1 ≤ L := one_le_logSize _
    set d := C * L ^ c + C
    obtain ⟨P⟩ := hZ n
    obtain ⟨m, hm_bound, red, hred_d⟩ := sinkOfLine_reduction_of_zSA (R.total n) P
    -- Bound `m` via `2^m ≤ 2 * (1 + 2 * (2*R.inputLen n + 1)^d * 2^d * 2^d)`!
    have h2n1 : 2 * R.inputLen n + 1 ≤ 2 ^ (L + 2) := by
      have h1 : R.inputLen n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by omega) _
      have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      omega
    have hm_le : m ≤ d * (L + 3) + d + 6 := by
      have hpow_bound : 2 * (1 + 2 * (2 * R.inputLen n + 1) ^ d * 2 ^ d * 2 ^ d) ≤
          2 ^ (d * (L + 3) + d + 5) := by
        have h1 : (2 * R.inputLen n + 1) ^ d ≤ 2 ^ (d * (L + 2)) := by
          calc (2 * R.inputLen n + 1) ^ d ≤ (2 ^ (L + 2)) ^ d := Nat.pow_le_pow_left h2n1 d
            _ = 2 ^ ((L + 2) * d) := (pow_mul 2 _ _).symm
            _ = 2 ^ (d * (L + 2)) := by rw [Nat.mul_comm]
        have h2 : 2 * (2 * R.inputLen n + 1) ^ d * 2 ^ d * 2 ^ d ≤ 2 ^ (d * (L + 3) + d + 1) := by
          calc 2 * (2 * R.inputLen n + 1) ^ d * 2 ^ d * 2 ^ d
              ≤ 2 * 2 ^ (d * (L + 2)) * 2 ^ d * 2 ^ d := by
                apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
                exact Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (1 + d * (L + 2) + d + d) := by
                have h2p : 2 * 2 ^ (d * (L + 2)) = 2 ^ (1 + d * (L + 2)) := by
                  rw [pow_add, pow_one]
                rw [h2p, ← pow_add, ← pow_add]
            _ = 2 ^ (d * (L + 3) + d + 1) := by congr 1; ring
        have h3 : 1 ≤ 2 ^ (d * (L + 3) + d + 1) := Nat.one_le_two_pow
        have h4 : 2 * (1 + 2 * (2 * R.inputLen n + 1) ^ d * 2 ^ d * 2 ^ d) ≤
            4 * 2 ^ (d * (L + 3) + d + 1) := by omega
        calc 2 * (1 + 2 * (2 * R.inputLen n + 1) ^ d * 2 ^ d * 2 ^ d)
            ≤ 4 * 2 ^ (d * (L + 3) + d + 1) := h4
          _ = 2 ^ 2 * 2 ^ (d * (L + 3) + d + 1) := by norm_num
          _ = 2 ^ (2 + (d * (L + 3) + d + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (d * (L + 3) + d + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_le : 2 ^ m ≤ 2 ^ (d * (L + 3) + d + 5) := hm_bound.trans hpow_bound
      have hm_le' : m ≤ d * (L + 3) + d + 5 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
      omega
    have hlog_sol : logSize (sinkOfLineFamily.inputLen m) ≤ 2 * m + 6 := by
      rw [sinkOfLineFamily_inputLen]
      have hbw : bitWidth (2 ^ m) ≤ m + 1 := by rw [bitWidth_two_pow]; omega
      have h1 : 2 ^ m * (2 * bitWidth (2 ^ m)) ≤ 2 ^ (2 * m + 3) := by
        have hm2 : 2 * (m + 1) ≤ 2 ^ (m + 3) := by
          have := Nat.lt_two_pow_self (n := m + 2)
          have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ']
          omega
        calc 2 ^ m * (2 * bitWidth (2 ^ m))
            ≤ 2 ^ m * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul_left _ hm2
          _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      exact (logSize_mono h1).trans ((logSize_two_pow_le _).trans (by omega))
    have hL_pow : L ^ c * L ≤ L ^ (c + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hL1 (by omega)
    have hL_c : L ^ c ≤ L ^ (c + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have hL_lin : L ≤ L ^ (c + 2) := le_self_pow₀ hL1 (by omega)
    have hL_1 : 1 ≤ L ^ (c + 2) := one_le_pow₀ hL1
    have hbound_size : logSize (sinkOfLineFamily.inputLen m) ≤ K * L ^ (c + 2) + K := by
      have hdL : d * L ≤ 2 * C * L ^ (c + 2) := by dsimp only [d]; nlinarith
      have hd_le : d ≤ 2 * C * L ^ (c + 2) := by dsimp only [d]; nlinarith
      dsimp only [K]; nlinarith
    have hbound_d : d ≤ K * L ^ (c + 2) + K := by dsimp only [d, K]; nlinarith
    exact ⟨m, hbound_size, red,
      fun j => (hred_d.1 j).trans hbound_d, fun o => (hred_d.2 o).trans hbound_d⟩


end Papers.arxiv_2401_12604
