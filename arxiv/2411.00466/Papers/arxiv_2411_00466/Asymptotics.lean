module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v2, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.ActionsSemirigidity
public import Papers.arxiv_2411_00466.OrderEnumeration
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Support

/-!
# Asymptotic Rigidity of 3-Nilpotent Semigroups (`Result 1.1` and `Corollary \label{corPAG}`)

Formalization of Section 1 (`Semirigid_rev1.tex`, lines 159–175) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`), proving Grillet `[PAG2]` Theorem 4.5 and
Corollary `\label{corPAG}` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Result 1.1 (`Grillet [PAG2]`, Theorem 4.5)**: `tendsto_f_div_t_zero`, `tendsto_r_div_t_one`,
  `tendsto_fBarBar_div_tBarBar_zero`, `tendsto_rBarBar_div_tBarBar_one`.
- **Corollary (`\label{corPAG}`)**: `fBar_le_two_mul_fBarBar`, `tBarBar_le_tBar`,
  `fBar_lt_two_mul_fBarBar`, `tBarBar_lt_tBar`, `fBar_div_tBar_lt_two_mul_fBarBar_div_tBarBar`,
  `tendsto_fBar_div_tBar_zero`, `tendsto_rBar_div_tBar_one`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

private abbrev PartSquare (r : ℕ) : Type :=
  PartialFinpartition (Finset.univ : Finset (Fin r × Fin r))

private def fixCount (r k : ℕ) (σ : Equiv.Perm (Fin r)) : ℕ :=
  #{P : PartSquare r | cAction (Fin r) σ • P = P ∧ #P.parts = k}

private lemma card_partSquare_eq (r k : ℕ) :
    #{P : PartSquare r | #P.parts = k} = (r ^ 2 + 1).stirlingSecond (k + 1) := by
  rw [PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, ← sq]

/-! ### 1. Combinatorial Reductions, Burnside Orbit Bounds, and Duality Inequalities -/

/-- Rank-stratified formula for `ThreeNilpSemigroup.f n` via non-rigid partial partitions. -/
theorem ThreeNilpSemigroup.f_eq_sum (n : ℕ) :
    ThreeNilpSemigroup.f n = ∑ r ∈ Finset.Icc 1 (n - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        ¬ IsRigidPart P ∧ #P.parts = n - r - 1} * (n ! / r !) := by
  have hsum : ThreeNilpSemigroup.t n = ThreeNilpSemigroup.r n + ∑ r ∈ Finset.Icc 1 (n - 2),
      #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
        ¬ IsRigidPart P ∧ #P.parts = n - r - 1} * (n ! / r !) := by
    rw [threeNilpSemigroup_card_eq, ThreeNilpSemigroup.r_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr12 := Finset.mem_Icc.1 hr; rw [← add_mul]
    nth_rw 1 [← show n - r - 1 + 1 = n - r by omega]; rw [← card_partSquare_eq]; congr 1
    simpa only [Finset.filter_filter, and_comm] using (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun P : PartSquare r ↦ #P.parts = n - r - 1) IsRigidPart).symm
  have := ThreeNilpSemigroup.t_eq_r_add_f n; omega

/-- Orbit-sum decomposition of `ThreeNilpSemigroup.fBar n` over non-rigid p-orbits. -/
theorem ThreeNilpSemigroup.fBar_eq_sum (n : ℕ) :
    ThreeNilpSemigroup.fBar n = ∑ r ∈ Finset.Icc 1 (n - 2),
      Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // ¬ IsRigidOrbit q} := by
  classical
  have hsum : ThreeNilpSemigroup.tBar n = ThreeNilpSemigroup.rBar n + ∑ r ∈ Finset.Icc 1 (n - 2),
      Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // ¬ IsRigidOrbit q} := by
    rw [ThreeNilpSemigroup.tBar_eq_sum, ThreeNilpSemigroup.rBar_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Nat.card_congr (Equiv.sumCompl fun q :
      Quotient (pOrbitSetoid (Fin r) (n - r - 1)) ↦ IsRigidOrbit q).symm).trans Nat.card_sum
  have := ThreeNilpSemigroup.tBar_eq_rBar_add_fBar n; omega

/-- Every non-rigid equivalence class lifts to at least one non-rigid isomorphism class:
`fBarBar n ≤ fBar n`. -/
theorem fBarBar_le_fBar (n : ℕ) : ThreeNilpSemigroup.fBarBar n ≤ ThreeNilpSemigroup.fBar n := by
  rw [ThreeNilpSemigroup.fBarBar_def, ThreeNilpSemigroup.fBar_def]
  refine Nat.card_le_card_of_surjective (fun c ↦
      ⟨ThreeNilpSemigroup.equivMk c.1, (ThreeNilpSemigroup.isRigidEquivClass_mk c.1).not.mpr c.2⟩)
    fun ⟨e, he⟩ ↦ ?_
  obtain ⟨c, hc⟩ := (ThreeNilpSemigroup.IsoClass.dual_involutive n).orbitMk_surjective e
  have hc' : ThreeNilpSemigroup.equivMk c = e := hc
  exact ⟨⟨c, (ThreeNilpSemigroup.isRigidEquivClass_mk c).not.mp (hc' ▸ he)⟩, Subtype.ext hc'⟩

/-- `tBar n ≤ 2 * tBarBar n` for all `n : ℕ`. -/
theorem tBar_le_two_mul_tBarBar (n : ℕ) :
    ThreeNilpSemigroup.tBar n ≤ 2 * ThreeNilpSemigroup.tBarBar n := by
  have := ThreeNilpSemigroup.two_mul_tBarBar_eq_tBar_add_tBarSD n; omega

private lemma card_filter_not_isRigidPart_le (r k : ℕ) :
    #{P : PartSquare r | ¬ IsRigidPart P ∧ #P.parts = k} ≤
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1, fixCount r k σ := by
  refine (Finset.card_le_card fun P hP ↦ ?_).trans Finset.card_biUnion_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRigidPart_iff, not_forall] at hP
  rcases hP with ⟨⟨σ, hσ, hne⟩, hk⟩
  exact Finset.mem_biUnion.2 ⟨σ, Finset.mem_erase.2 ⟨hne, Finset.mem_univ σ⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ P, hσ, hk⟩⟩

private abbrev pOrbitPred {r k : ℕ} (Q : PartSquare r → Prop)
    (hQ : ∀ (σ : Equiv.Perm (Fin r)) P, Q (cAction (Fin r) σ • P) ↔ Q P)
    (q : Quotient (pOrbitSetoid (Fin r) k)) : Prop :=
  Quotient.liftOn q (fun P ↦ Q P.1) fun P₁ _ ⟨σ, h⟩ ↦ propext (h ▸ (hQ σ P₁.1).symm)

private lemma card_pOrbit_subtype_mul_factorial_eq_sum (r k : ℕ) (Q : PartSquare r → Prop)
    [DecidablePred Q] (hQ : ∀ (σ : Equiv.Perm (Fin r)) P, Q (cAction (Fin r) σ • P) ↔ Q P) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // pOrbitPred Q hQ q} * r ! =
      ∑ σ : Equiv.Perm (Fin r),
        #{P : PartSquare r | cAction (Fin r) σ • P = P ∧ Q P ∧ #P.parts = k} := by
  classical
  let α := {P : PartSquare r // Q P ∧ #P.parts = k}
  let _ : MulAction (Equiv.Perm (Fin r)) α :=
    { smul := fun σ P ↦ ⟨cAction (Fin r) σ • P.1, (hQ σ P.1).2 P.2.1,
        (smul_cAction_card_parts σ P.1).trans P.2.2⟩
      one_smul := fun P ↦ Subtype.ext (by change cAction _ 1 • P.1 = _; rw [map_one, one_smul])
      mul_smul := fun σ₁ σ₂ P ↦ Subtype.ext (by
        change cAction _ (σ₁ * σ₂) • P.1 = cAction _ σ₁ • (cAction _ σ₂ • P.1)
        rw [map_mul, mul_smul]) }
  let toOrb : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) α ≃
      {q : Quotient (pOrbitSetoid (Fin r) k) // pOrbitPred Q hQ q} :=
    Equiv.ofBijective (Quotient.lift
      (fun P : α ↦ ⟨Quotient.mk (pOrbitSetoid (Fin r) k) ⟨P.1, P.2.2⟩, P.2.1⟩) fun _ _ h ↦
        Subtype.ext <| let ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp h
          (Quotient.sound (⟨σ, congrArg Subtype.val hσ⟩ : (pOrbitSetoid (Fin r) k).r _ _)).symm)
      ⟨fun x₁ x₂ h ↦ Quotient.inductionOn₂ x₁ x₂ (fun P₁ P₂ h ↦
        let ⟨σ, hσ⟩ := pOrbitSetoid_rel_iff.1 (Quotient.exact (congrArg Subtype.val h))
        (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨σ, Subtype.ext hσ⟩)).symm) h,
       fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun P hq ↦ ⟨Quotient.mk _ ⟨P.1, hq, P.2⟩, rfl⟩) hq⟩
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin r)) α
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_congr toOrb] at hb
  simp_rw [Nat.card_eq_fintype_card]; rw [← hb]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Fintype.card_congr (⟨fun P ↦ ⟨P.1.1, Finset.mem_filter.2
      ⟨Finset.mem_univ _, congrArg Subtype.val P.2, P.1.2⟩⟩,
    fun P ↦ have h := (Finset.mem_filter.1 P.2).2; ⟨⟨P.1, h.2⟩, Subtype.ext h.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : MulAction.fixedBy α σ ≃
      (Finset.univ.filter fun P : PartSquare r ↦
        cAction (Fin r) σ • P = P ∧ Q P ∧ #P.parts = k)), Fintype.card_coe]

private lemma card_not_isRigidOrbit_mul_factorial_le (r k : ℕ) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // ¬ IsRigidOrbit q} * r ! ≤
      2 * ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1, fixCount r k σ := by
  have hcard : Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // ¬ IsRigidOrbit q} =
      Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        pOrbitPred (fun P ↦ ¬ IsRigidPart P) (fun σ P ↦ (isRigidPart_smul σ P).not) q} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q ↦
      Quotient.inductionOn q fun P ↦ (isRigidOrbit_mk P).not)
  rw [hcard, card_pOrbit_subtype_mul_factorial_eq_sum r k (fun P ↦ ¬ IsRigidPart P)
    (fun σ P ↦ (isRigidPart_smul σ P).not),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin r))), two_mul]
  exact Nat.add_le_add (by simpa using card_filter_not_isRigidPart_le r k)
    (Finset.sum_le_sum fun σ _ ↦ Finset.card_le_card fun P hP ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact ⟨hP.1, hP.2.2⟩)

private lemma stirlingSecond_le_card_pOrbitSetoid_mul_factorial (r k : ℕ) :
    (r ^ 2 + 1).stirlingSecond (k + 1) ≤ Nat.card (Quotient (pOrbitSetoid (Fin r) k)) * r ! := by
  have hcard : Nat.card (Quotient (pOrbitSetoid (Fin r) k)) = Nat.card {q :
      Quotient (pOrbitSetoid (Fin r) k) // pOrbitPred (fun _ ↦ True) (fun _ _ ↦ Iff.rfl) q} :=
    Nat.card_congr ⟨fun q ↦ ⟨q, Quotient.inductionOn q fun _ ↦ trivial⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, card_pOrbit_subtype_mul_factorial_eq_sum r k (fun _ ↦ True) fun _ _ ↦ Iff.rfl,
    ← card_partSquare_eq, show #{P : PartSquare r | #P.parts = k} =
      #{P : PartSquare r | cAction (Fin r) 1 • P = P ∧ True ∧ #P.parts = k} from
      congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp)]
  exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin r) ↦
    #{P : PartSquare r | cAction (Fin r) σ • P = P ∧ True ∧ #P.parts = k})
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Equiv.Perm (Fin r)))

private noncomputable def fixedSum (r k : ℕ) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1, (fixCount r k σ : ℝ)

private noncomputable def numBound (n : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Icc 1 (n - 2), fixedSum r (n - r - 1) / (r ! : ℝ)

private noncomputable def denBound (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (n - 2), ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) / (r ! : ℝ)

private lemma denBound_pos {n : ℕ} (hn : 3 ≤ n) : 0 < denBound n := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := n - 2) (fun _ _ ↦ by positivity)
    (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
  have hsq : 1 ≤ 2 ^ ((n - 2) ^ 2) - 1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.one_le_pow 2 (n - 2) (by omega)); omega
  rw [show n - (n - 2) = 2 by omega, Nat.stirlingSecond_succ_two]
  exact div_pos (Nat.cast_pos.2 hsq) (Nat.cast_pos.2 (Nat.factorial_pos (n - 2)))

private lemma numBound_nonneg (n : ℕ) : 0 ≤ numBound n :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))

private lemma factorial_div_cast_real {n r : ℕ} (hr : r ≤ n) :
    ((n ! / r ! : ℕ) : ℝ) = (n ! : ℝ) / (r ! : ℝ) :=
  Nat.cast_div (Nat.factorial_dvd_factorial hr) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r))

private lemma real_t_eq (n : ℕ) : (ThreeNilpSemigroup.t n : ℝ) = (n ! : ℝ) * denBound n := by
  rw [threeNilpSemigroup_card_eq, Nat.cast_sum, denBound, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [Nat.cast_mul, factorial_div_cast_real ((Finset.mem_Icc.1 hr).2.trans (by omega))]; ring

private lemma f_div_t_le {n : ℕ} (hn : 3 ≤ n) :
    (ThreeNilpSemigroup.f n : ℝ) / (ThreeNilpSemigroup.t n : ℝ) ≤ numBound n / denBound n := by
  have hf_le : (ThreeNilpSemigroup.f n : ℝ) ≤ (n ! : ℝ) * numBound n := by
    rw [ThreeNilpSemigroup.f_eq_sum, numBound, Nat.cast_sum, mul_left_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr ↦ ?_).trans (le_mul_of_one_le_left (Finset.sum_nonneg
      fun r _ ↦ mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity))) one_le_two)
    rw [Nat.cast_mul, factorial_div_cast_real ((Finset.mem_Icc.1 hr).2.trans (by omega)),
      mul_div_assoc', mul_div_assoc', mul_comm (n ! : ℝ) _, fixedSum]
    gcongr; exact_mod_cast card_filter_not_isRigidPart_le r (n - r - 1)
  have hden := denBound_pos hn
  rw [real_t_eq n, div_le_div_iff₀ (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) hden) hden]
  exact (mul_le_mul_of_nonneg_right hf_le hden.le).trans_eq (by ring)

private lemma denBound_le_tBar {n : ℕ} : denBound n ≤ (ThreeNilpSemigroup.tBar n : ℝ) := by
  rw [denBound, ThreeNilpSemigroup.tBar_eq_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun r hr ↦ (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r))).2 ?_
  have hr12 := Finset.mem_Icc.1 hr
  exact_mod_cast ((show n - r - 1 + 1 = n - r by omega) ▸
    stirlingSecond_le_card_pOrbitSetoid_mul_factorial r (n - r - 1))

private lemma real_tBar_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < (ThreeNilpSemigroup.tBar n : ℝ) :=
  lt_of_lt_of_le (denBound_pos hn) denBound_le_tBar

private lemma fBar_le_numBound {n : ℕ} : (ThreeNilpSemigroup.fBar n : ℝ) ≤ numBound n := by
  rw [ThreeNilpSemigroup.fBar_eq_sum, numBound, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_; rw [mul_div_assoc', fixedSum]
  exact (le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r))).2
    (by exact_mod_cast card_not_isRigidOrbit_mul_factorial_le r (n - r - 1))

private lemma fBarBar_div_tBarBar_le {n : ℕ} (hn : 3 ≤ n) :
    (ThreeNilpSemigroup.fBarBar n : ℝ) / (ThreeNilpSemigroup.tBarBar n : ℝ) ≤
      2 * (numBound n / denBound n) := by
  have hbt := div_le_div₀ (numBound_nonneg n) fBar_le_numBound (denBound_pos hn) denBound_le_tBar
  calc (ThreeNilpSemigroup.fBarBar n : ℝ) / (ThreeNilpSemigroup.tBarBar n : ℝ)
      = 2 * (ThreeNilpSemigroup.fBarBar n : ℝ) / (2 * (ThreeNilpSemigroup.tBarBar n : ℝ)) := by ring
    _ ≤ 2 * (ThreeNilpSemigroup.fBar n : ℝ) / (ThreeNilpSemigroup.tBar n : ℝ) :=
        div_le_div₀ (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).2 (fBarBar_le_fBar n)])
          (real_tBar_pos hn) (by exact_mod_cast tBar_le_two_mul_tBarBar n)
    _ ≤ 2 * (numBound n / denBound n) := by rw [mul_div_assoc]; gcongr

/-! ### 2. Frieze Upper Bound on Fixed Partial Partitions -/

private lemma card_sum_eq_le (m j : ℕ) :
    #{y : Fin m → Fin (j + 1) | ∑ i, (y i).1 = j} ≤ m ^ j := by
  induction j with
  | zero => exact Finset.card_le_one.2 fun y₁ _ y₂ _ ↦ funext fun i ↦
      Fin.ext (by have := (y₁ i).2; have := (y₂ i).2; omega)
  | succ j ih =>
    let img : {y : Fin m → Fin (j + 1) // ∑ i, (y i).1 = j} × Fin m →
        {z : Fin m → Fin (j + 2) // ∑ i, (z i).1 = j + 1} := fun ⟨y, i₀⟩ ↦
      ⟨fun i ↦ ⟨(y.1 i).1 + if i = i₀ then 1 else 0, by have := (y.1 i).2; split_ifs <;> omega⟩,
        by simp [Finset.sum_add_distrib, Finset.sum_ite_eq', y.2]⟩
    have hsurj : Function.Surjective img := fun ⟨z, hz⟩ ↦ by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 1 ≤ (z i₀).1 := by
        by_contra h0; push Not at h0
        have := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun i _ ↦
          Nat.lt_one_iff.1 (h0 i); omega
      let y : Fin m → Fin (j + 1) := fun i ↦ ⟨(z i).1 - if i = i₀ then 1 else 0, by
        split_ifs with h; · have := (z i).2; omega
        have := Finset.add_sum_erase Finset.univ (fun a : Fin m ↦ (z a).1) (Finset.mem_univ i₀)
        have := Finset.single_le_sum (f := fun a : Fin m ↦ (z a).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩); omega⟩
      have hstep (i : Fin m) : (y i).1 + (if i = i₀ then 1 else 0) = (z i).1 := by
        dsimp [y]; split_ifs with h <;> [subst h; skip] <;> omega
      have hsum : (∑ i, (y i).1) + 1 = ∑ i, (z i).1 := by
        rw [← Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      exact ⟨(⟨y, by omega⟩, i₀), Subtype.ext (funext fun i ↦ Fin.ext (hstep i))⟩
    rw [← Fintype.card_subtype]; exact (Fintype.card_le_of_surjective img hsurj).trans <| by
      simpa [Fintype.card_subtype, pow_succ] using Nat.mul_le_mul_right m ih

private lemma prod_moduli_pow_le {Y : Type*} [Fintype Y] [DecidableEq Y] (π : Equiv.Perm Y)
    (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
    {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ}
    (hd : PartialFinpartition.IsAdmissibleModuli π G d) :
    ∏ B ∈ G.parts, d B ^ (B.card - 1) ≤ 2 ^ (Fintype.card Y - TauCeti.orbitCount π) := by
  have hsum : ∑ Γ : Equiv.Perm.CycleQuotient π, (Equiv.Perm.cycleLen π Γ - 1) =
      Fintype.card Y - TauCeti.orbitCount π := by
    have hadd : (∑ Γ, (Equiv.Perm.cycleLen π Γ - 1)) + Fintype.card (Equiv.Perm.CycleQuotient π) =
        ∑ Γ, Equiv.Perm.cycleLen π Γ := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Γ _ ↦ Nat.sub_add_cancel (Equiv.Perm.cycleLen_pos π Γ)
    rw [Equiv.Perm.sum_cycleLen_eq_card, Equiv.Perm.card_cycleQuotient] at hadd; omega
  calc ∏ B ∈ G.parts, d B ^ (B.card - 1) ≤ ∏ B ∈ G.parts, ∏ Γ ∈ B, Equiv.Perm.cycleLen π Γ :=
        Finset.prod_le_prod fun B hB ↦ (Nat.pow_le_pow_right (hd.1 B hB).1
          (Nat.sub_le _ _)).trans <| by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod fun Γ hΓ ↦
              Nat.le_of_dvd (Equiv.Perm.cycleLen_pos π Γ) ((hd.1 B hB).2 Γ hΓ)
    _ = ∏ Γ ∈ G.parts.biUnion id, Equiv.Perm.cycleLen π Γ := (Finset.prod_biUnion G.disjoint).symm
    _ ≤ ∏ Γ : Equiv.Perm.CycleQuotient π, Equiv.Perm.cycleLen π Γ :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          fun Γ _ _ ↦ Equiv.Perm.cycleLen_pos π Γ
    _ ≤ ∏ Γ : Equiv.Perm.CycleQuotient π, 2 ^ (Equiv.Perm.cycleLen π Γ - 1) :=
        Finset.prod_le_prod fun Γ _ ↦ by
          have := Equiv.Perm.cycleLen_pos π Γ
          have := @Nat.lt_two_pow_self (Equiv.Perm.cycleLen π Γ - 1); omega
    _ = 2 ^ (Fintype.card Y - TauCeti.orbitCount π) := by rw [Finset.prod_pow_eq_pow_sum, hsum]

private lemma card_filter_cAction_smul_eq_le {r k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin r)) :
    fixCount r k σ ≤ (σ.partition.beta + 1).stirlingSecond (k + 1) + ∑ m ∈ Finset.Ico 1 k,
      (σ.partition.beta + 1).stirlingSecond (m + 1) * k ^ (k - m) *
        2 ^ (r ^ 2 - σ.partition.beta) := by
  let π := cAction (Fin r) σ
  have hcardY : Fintype.card (Fin r × Fin r) = r ^ 2 := by simp [sq]
  have horb : TauCeti.orbitCount π = σ.partition.beta := Equiv.Perm.orbitCount_prodCongr_self σ
  rw [fixCount, PartialFinpartition.card_filter_smul_eq_and_card_parts_eq]
  let partsOf (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))) :=
    (Finset.univ : Finset {d // PartialFinpartition.IsAdmissibleModuli π G d}).filter
      (fun d ↦ ∑ B ∈ G.parts, d.1 B = k)
  let f (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))) : ℕ :=
    ∑ d ∈ partsOf G, ∏ B ∈ G.parts, d.1 B ^ (B.card - 1)
  have hsplit : ∑ G, f G =
      ∑ m ∈ Finset.Icc 1 k, ∑ G ∈ Finset.univ.filter (fun G ↦ #G.parts = m), f G := by
    rw [← Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ Finset.disjoint_filter.2 fun _ _ h1 h2 ↦
      hne (h1.symm.trans h2)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun G _ hG ↦ Finset.sum_eq_zero fun d hd ↦
      False.elim ?_).symm
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hG
    have hsum := (Finset.mem_filter.1 hd).2
    by_cases hm0 : 1 ≤ #G.parts
    · refine hG #G.parts ⟨hm0, ?_⟩ rfl
      calc #G.parts = ∑ _ ∈ G.parts, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ B ∈ G.parts, d.1 B := Finset.sum_le_sum fun B hB ↦ (d.2.1 B hB).1
        _ = k := hsum
    · have hG0 : G.parts = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [hG0, Finset.sum_empty] at hsum; omega
  rw [hsplit, ← Finset.add_sum_erase (Finset.Icc 1 k) _ (Finset.mem_Icc.2 ⟨hk, le_rfl⟩),
    show (Finset.Icc 1 k).erase k = Finset.Ico 1 k by
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega]
  have hG_cnt (m : ℕ) : #{G : PartialFinpartition (Finset.univ : Finset
      (Equiv.Perm.CycleQuotient π)) | #G.parts = m} = (σ.partition.beta + 1).stirlingSecond
      (m + 1) := by
    rw [PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ,
      Equiv.Perm.card_cycleQuotient, horb]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun m hm ↦ ?_)
  · rw [← hG_cnt k, Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun G hG ↦ ?_
    have hGk : #G.parts = k := (Finset.mem_filter.1 hG).2
    have hall1 : ∀ d ∈ partsOf G, ∀ B ∈ G.parts, d.1 B = 1 := fun d hd B hB ↦ by
      have := (Finset.mem_filter.1 hd).2; by_contra hne
      have hge1 : ∀ A ∈ G.parts, 1 ≤ d.1 A := fun A hA ↦ (d.2.1 A hA).1
      have : #G.parts < ∑ A ∈ G.parts, d.1 A := Finset.card_eq_sum_ones _ ▸
        Finset.sum_lt_sum hge1 ⟨B, hB, by have := hge1 B hB; omega⟩; omega
    dsimp [f]; rw [Finset.sum_congr rfl fun d hd ↦ Finset.prod_eq_one fun B hB ↦
      by rw [hall1 d hd B hB, one_pow], Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_le_one.2 fun d₁ hd₁ d₂ hd₂ ↦ Subtype.ext <| funext fun B ↦ by
      by_cases hB : B ∈ G.parts <;> [exact (hall1 d₁ hd₁ B hB).trans (hall1 d₂ hd₂ B hB).symm;
        exact (d₁.2.2 B hB).trans (d₂.2.2 B hB).symm]
  · obtain ⟨_, hmk⟩ := Finset.mem_Ico.1 hm
    rw [← hG_cnt m, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun G hG ↦ ?_; have hGm : #G.parts = m := (Finset.mem_filter.1 hG).2
    refine (Finset.sum_le_sum fun d _ ↦ by
      simpa [hcardY, horb] using prod_moduli_pow_le π G d.2).trans ?_
    rw [Finset.sum_const, smul_eq_mul]; refine Nat.mul_le_mul_right _ ?_
    let e : Fin m ≃ G.parts := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hGm])).symm
    have hsub_sum (d : partsOf G) : ∑ i : Fin m, (d.1.1 (e i).1 - 1) = k - m := by
      have h1 (i : Fin m) : (d.1.1 (e i).1 - 1) + 1 = d.1.1 (e i).1 :=
        Nat.sub_add_cancel (d.1.2.1 (e i).1 (e i).2).1
      have hadd : (∑ i : Fin m, (d.1.1 (e i).1 - 1)) + m = ∑ i : Fin m, d.1.1 (e i).1 := by
        rw [← Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [e.sum_comp (fun B : G.parts ↦ d.1.1 B.1), Finset.sum_coe_sort G.parts,
        (Finset.mem_filter.1 d.2).2] at hadd; omega
    let toY (d : partsOf G) : {y : Fin m → Fin (k - m + 1) // ∑ i, (y i).1 = k - m} :=
      ⟨fun i ↦ ⟨d.1.1 (e i).1 - 1, Nat.lt_succ_of_le <| (Finset.single_le_sum
        (f := fun j : Fin m ↦ d.1.1 (e j).1 - 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq (hsub_sum d)⟩, hsub_sum d⟩
    have hinj : Function.Injective toY := fun d₁ d₂ h ↦ Subtype.ext (Subtype.ext (funext fun B ↦ by
      by_cases hB : B ∈ G.parts
      · have hv := congrArg (fun z ↦ (z.1 (e.symm ⟨B, hB⟩)).1) h; dsimp [toY] at hv
        simp only [Equiv.apply_symm_apply] at hv
        have := (d₁.1.2.1 B hB).1; have := (d₂.1.2.1 B hB).1; omega
      · exact (d₁.1.2.2 B hB).trans (d₂.1.2.2 B hB).symm))
    exact ((Fintype.card_coe _ ▸ Fintype.card_le_of_injective toY hinj).trans
      (by rw [Fintype.card_subtype]; exact card_sum_eq_le m (k - m))).trans
      (Nat.pow_le_pow_left hmk.le (k - m))

/-! ### 3. Stirling Bounds and Permutation Support Counts -/

private lemma half_pow_le_factorial_mul_stirlingSecond {M K : ℕ} (hK : 1 ≤ K)
    (hMK : 4 * K ^ 3 ≤ M ^ 2) :
    (1 / 2 : ℝ) * (K : ℝ) ^ M ≤ (K ! : ℝ) * (M.stirlingSecond K : ℝ) := by
  have hbase : (K : ℝ) ^ M ≤ (K ! : ℝ) * (M.stirlingSecond K : ℝ) +
      (K : ℝ) * ((K - 1 : ℕ) : ℝ) ^ M := by
    exact_mod_cast Nat.pow_le_factorial_mul_stirlingSecond_add M K
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hpow : ((K - 1 : ℕ) : ℝ) ^ M ≤ (K : ℝ) ^ M * Real.exp (-(M : ℝ) / (K : ℝ)) := by
    have h1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ Real.exp (-((1 : ℝ) / (K : ℝ))) := by
      rw [Nat.cast_sub hK, Nat.cast_one, sub_div, div_self hKpos.ne']
      linarith [Real.add_one_le_exp (-((1 : ℝ) / (K : ℝ)))]
    have hp : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) ^ M ≤ Real.exp (-(M : ℝ) / (K : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) h1 M).trans
        (by rw [← Real.exp_nat_mul]; exact le_of_eq (congrArg Real.exp (by ring)))
    rwa [div_pow, div_le_iff₀ (pow_pos hKpos M), mul_comm] at hp
  have hbound : (K : ℝ) * Real.exp (-(M : ℝ) / (K : ℝ)) ≤ 1 / 2 := by
    have hx : (0 : ℝ) ≤ (M : ℝ) / (K : ℝ) := by positivity
    have hle : 2 * (K : ℝ) ≤ ((M : ℝ) / (K : ℝ)) ^ 2 / 2 := by
      have : 4 * (K : ℝ) ^ 3 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hMK
      rw [div_pow, le_div_iff₀ two_pos, le_div_iff₀ (pow_pos hKpos 2)]; linarith
    rw [show -(M : ℝ) / (K : ℝ) = -((M : ℝ) / (K : ℝ)) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]; linarith [Real.quadratic_le_exp_of_nonneg hx, hle, hx]
  have hdrop : (K : ℝ) * ((K - 1 : ℕ) : ℝ) ^ M ≤ (1 / 2 : ℝ) * (K : ℝ) ^ M := by
    nlinarith [mul_le_mul_of_nonneg_left hpow hKpos.le,
      mul_le_mul_of_nonneg_right hbound (pow_nonneg hKpos.le M)]
  linarith

private lemma card_perm_support_eq_le (r s : ℕ) :
    #{σ : Equiv.Perm (Fin r) | σ.support.card = s} ≤ r ^ s := by
  classical
  let A := (Finset.univ : Finset (Equiv.Perm (Fin r))).filter fun σ ↦ σ.support.card = s
  have hsplit : A.card = ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard s,
      #{σ ∈ A | σ.support = S} := by
    simpa [Finset.sum_const, smul_eq_mul] using (Finset.sum_fiberwise_of_maps_to
      (fun σ hσ ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hσ).2⟩)
      (fun _ : Equiv.Perm (Fin r) ↦ (1 : ℕ))).symm
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin r)).powersetCard s,
      #{σ ∈ A | σ.support = S} ≤ s ! := fun S hS ↦ by
    let toPerm : {σ // σ ∈ A.filter (·.support = S)} → Equiv.Perm S := fun σ ↦
      σ.1.subtypePerm fun x ↦ by
        simp only [← (Finset.mem_filter.1 σ.2).2, Equiv.Perm.apply_mem_support]
    rw [← Fintype.card_coe]; refine (Fintype.card_le_of_injective toPerm fun σ₁ σ₂ h ↦
      Subtype.ext (Equiv.Perm.ext fun x ↦ by
        by_cases hx : x ∈ S
        · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
        · rw [Equiv.Perm.notMem_support.1 (by rwa [(Finset.mem_filter.1 σ₁.2).2]),
            Equiv.Perm.notMem_support.1 (by rwa [(Finset.mem_filter.1 σ₂.2).2])])).trans ?_
    rw [Fintype.card_perm, Fintype.card_coe, (Finset.mem_powersetCard.1 hS).2]
  change A.card ≤ r ^ s; rw [hsplit]; refine (Finset.sum_le_sum hfiber).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow r s

private lemma sub_beta_ge_of_ne_one {r : ℕ} {σ : Equiv.Perm (Fin r)} (hσ : σ ≠ 1) :
    2 ≤ σ.support.card ∧ σ.support.card * (r / 2) ≤ r ^ 2 - σ.partition.beta := by
  have ⟨hs2, hquad⟩ := Equiv.Perm.two_mul_beta_add_le_of_ne_one hσ
  have hbeta : σ.partition.beta ≤ r ^ 2 := by simpa using σ.partition.beta_le_sq
  have hss : σ.support.card ^ 2 ≤ σ.support.card * r :=
    (sq σ.support.card).symm ▸ Nat.mul_le_mul_left _ (by simpa using σ.support.card_le_univ)
  have h2sr : 2 * (σ.support.card * (r / 2)) ≤ σ.support.card * r :=
    (by rw [← mul_assoc, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  rw [mul_assoc] at hquad; exact ⟨hs2, by omega⟩

private lemma mul_two_thirds_pow_le {a m : ℕ} (hm : 2 ≤ m) :
    (a : ℝ) * (2 / 3 : ℝ) ^ m ≤ 16 * (a : ℝ) / (m : ℝ) ^ 2 := by
  have h32 : (m : ℝ) ^ 2 / 16 ≤ (3 / 2 : ℝ) ^ m := by
    have hterm : (1 / 2 : ℝ) ^ 2 * (m.choose 2 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, add_pow]
      simpa using Finset.single_le_sum (f := fun k ↦ (1 / 2 : ℝ) ^ k * (1 : ℝ) ^ (m - k) *
        (m.choose k : ℝ)) (fun _ _ ↦ by positivity) (Finset.mem_range.2 (by omega : 2 < m + 1))
    have hdiv : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hch : (m : ℝ) ^ 2 ≤ 4 * (m.choose 2 : ℝ) := by exact_mod_cast
      (by nlinarith [Nat.mul_le_mul_left m (by omega : m ≤ 2 * (m - 1))] : m ^ 2 ≤ 4 * m.choose 2)
    linarith
  calc (a : ℝ) * (2 / 3 : ℝ) ^ m = (a : ℝ) / (3 / 2 : ℝ) ^ m := by rw [div_pow, div_pow]; field_simp
    _ ≤ (a : ℝ) / ((m : ℝ) ^ 2 / 16) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h32
    _ = 16 * (a : ℝ) / (m : ℝ) ^ 2 := by ring

private lemma sum_two_thirds_pow_sub_beta_le {r : ℕ} (hr : 128 ≤ r) :
    ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1,
      (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) ≤ 20736 / (r : ℝ) := by
  classical
  let sSet := (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1
  rw [← Finset.sum_fiberwise_of_maps_to fun σ hσ ↦ Finset.mem_Icc.2
    ⟨(sub_beta_ge_of_ne_one (Finset.mem_erase.1 hσ).1).1, by simpa using σ.support.card_le_univ⟩]
  set m := r / 2; have hm : 64 ≤ m := by omega
  let q : ℝ := (r : ℝ) * (2 / 3 : ℝ) ^ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hr_real : (r : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : r ≤ 3 * m)
  have hq_le : q ≤ 48 / (m : ℝ) := (mul_two_thirds_pow_le (a := r) (by omega)).trans <|
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_real (by norm_num))
      (by positivity)).trans_eq (by field_simp; ring)
  have hq1 : q ≤ 1 := hq_le.trans <| (div_le_one hm_pos).2 (by exact_mod_cast (by omega : 48 ≤ m))
  have hfiber : ∀ s ∈ Finset.Icc 2 r,
      ∑ σ ∈ sSet with σ.support.card = s, (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) ≤ q ^ s :=
    fun s _ ↦ (Finset.sum_le_card_nsmul _ _ (((2 / 3 : ℝ) ^ m) ^ s) fun σ hσ ↦ by
      obtain ⟨hσ_ne, hσ_s⟩ := Finset.mem_filter.1 hσ
      have hsub := (sub_beta_ge_of_ne_one (Finset.mem_erase.1 hσ_ne).1).2
      rw [hσ_s] at hsub; rw [← pow_mul, mul_comm m s]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hsub).trans <| by
        have hcnt : (sSet.filter fun σ ↦ σ.support.card = s).card ≤ r ^ s :=
          (Finset.card_le_card fun σ hσ ↦ Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2⟩).trans (card_perm_support_eq_le r s)
        dsimp [q]; rw [nsmul_eq_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
  refine (Finset.sum_le_sum hfiber).trans ((Finset.sum_le_card_nsmul (Finset.Icc 2 r) _ (q ^ 2)
    fun s hs ↦ pow_le_pow_of_le_one (by positivity) hq1 (Finset.mem_Icc.1 hs).1).trans ?_)
  rw [Nat.card_Icc, nsmul_eq_mul]; have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  calc ((r + 1 - 2 : ℕ) : ℝ) * q ^ 2
      ≤ (3 * (m : ℝ)) * (48 / (m : ℝ)) ^ 2 := mul_le_mul
        ((by exact_mod_cast (by omega : r + 1 - 2 ≤ r) : ((r + 1 - 2 : ℕ) : ℝ) ≤ r).trans hr_real)
        (pow_le_pow_left₀ (by positivity) hq_le 2) (by positivity) (by positivity)
    _ = 6912 / (m : ℝ) := by field_simp; ring
    _ ≤ 20736 / (r : ℝ) := by rw [div_le_div_iff₀ hm_pos hr_pos]; linarith

/-! ### 4. Asymptotic Decay across the Three Regimes -/

private lemma factorial_le_pow_of_le {r n : ℕ} (hr : r ≤ n) (hn : 0 < n) : r ! ≤ n ^ n :=
  (Nat.factorial_le_pow r).trans ((Nat.pow_le_pow_left hr r).trans (Nat.pow_le_pow_right hn hr))

private lemma factorial_add_le_factorial_mul_pow (a j : ℕ) : (a + j)! ≤ a ! * (a + j) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ', mul_left_comm a !]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) j)))

private lemma stirling_lower_real {n r : ℕ} (hn : 1024 ≤ n) (hr : n / 4 < r) (hr2 : r ≤ n - 2) :
    (1 / 2 : ℝ) * ((n - r : ℕ) : ℝ) ^ (r ^ 2 + 1) / ((n - r)! : ℝ) ≤
      ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) := by
  have h4r : n + 1 ≤ 4 * r := by omega
  have hsq : n ^ 2 ≤ 16 * (r ^ 2 + 1) := by nlinarith
  have hK3 : 4 * (n - r) ^ 3 ≤ 4 * n ^ 3 := by gcongr; exact Nat.sub_le n r
  have h1 : 1024 * n ^ 3 ≤ n ^ 4 := (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have h2 := Nat.pow_le_pow_left hsq 2; rw [mul_pow, ← pow_mul] at h2; norm_num at h2
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos _)), mul_comm _ ((n - r)! : ℝ)]
  exact half_pow_le_factorial_mul_stirlingSecond (by omega) (by omega)

private lemma fixCount_le_stirling (r k : ℕ) (σ : Equiv.Perm (Fin r)) :
    fixCount r k σ ≤ (r ^ 2 + 1).stirlingSecond (k + 1) :=
  (card_partSquare_eq r k) ▸ Finset.card_le_card fun _ hP ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hP).2.2⟩

private lemma low_rank_ratio_le {n : ℕ} (hn : 1024 ≤ n) :
    (2 * ∑ r ∈ (Finset.Icc 1 (n - 2)).filter (· ≤ n / 4),
        fixedSum r (n - r - 1) / (r ! : ℝ)) / denBound n ≤ 36 / (n : ℝ) := by
  set r' := n / 2; let A := (n / 4) ^ 2 + 2; let B := r' ^ 2 + 1
  have hden_lb : ((n : ℝ) / 3) ^ B / (2 * (n : ℝ) ^ (2 * n)) ≤ denBound n := by
    refine le_trans ?_ (Finset.single_le_sum (a := r') (fun _ _ ↦ by positivity)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
    have hst := (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos _))).1
      (stirling_lower_real hn (by omega : n / 4 < r') (by omega : r' ≤ n - 2))
    have hn3 : (n : ℝ) ≤ 3 * ((n - r' : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n - r'))
    have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : (n : ℝ) / 3 ≤ ((n - r' : ℕ) : ℝ)) B) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hst
    have hfac : (r' ! : ℝ) * ((n - r')! : ℝ) ≤ (n : ℝ) ^ (2 * n) := by
      have hnat : r' ! * (n - r')! ≤ n ^ (2 * n) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul (factorial_le_pow_of_le (by omega) (by omega))
          (factorial_le_pow_of_le (Nat.sub_le n r') (by omega))
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (Nat.factorial_pos r'))]
    exact (by linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (r' ! : ℝ))] :
      ((n : ℝ) / 3) ^ B * (r' ! : ℝ) ≤ ((r' ^ 2 + 1).stirlingSecond (n - r') : ℝ) *
        (2 * ((r' ! : ℝ) * ((n - r')! : ℝ)))).trans (by gcongr)
  have hnum_ub : 2 * ∑ r ∈ (Finset.Icc 1 (n - 2)).filter (· ≤ n / 4),
      fixedSum r (n - r - 1) / (r ! : ℝ) ≤ 2 * (n : ℝ) ^ A := by
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _
        ((n : ℝ) ^ ((n / 4) ^ 2 + 1)) fun r hr ↦ ?_).trans ?_) (by norm_num)
    · obtain ⟨hrIcc, hrle⟩ := Finset.mem_filter.1 hr; have := (Finset.mem_Icc.1 hrIcc).2
      rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r)), fixedSum]
      refine (Finset.sum_le_card_nsmul _ _ ((n : ℝ) ^ ((n / 4) ^ 2 + 1)) fun σ _ ↦ ?_).trans ?_
      · exact_mod_cast ((show n - r - 1 + 1 = n - r by omega) ▸
          fixCount_le_stirling r (n - r - 1) σ).trans <| (Nat.le_mul_of_pos_left _
          (Nat.factorial_pos _)).trans <| (Nat.factorial_mul_stirlingSecond_le_pow _ _).trans
          ((Nat.pow_le_pow_left (Nat.sub_le n r) _).trans (Nat.pow_le_pow_right (by omega)
            (by nlinarith)))
      · have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1).card ≤ r ! :=
          Finset.card_erase_le.trans (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
        rw [nsmul_eq_mul, mul_comm ((n : ℝ) ^ ((n / 4) ^ 2 + 1)) _]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    · have hcard_le : (((Finset.Icc 1 (n - 2)).filter (· ≤ n / 4)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (by rw [Nat.card_Icc]; omega)
      rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq
        (pow_succ' (n : ℝ) _).symm
  have hr'2 : 4 * (n / 4) ^ 2 ≤ r' ^ 2 := by
    have hp := Nat.pow_le_pow_left (by omega : 2 * (n / 4) ≤ r') 2; rwa [mul_pow] at hp
  have hq2 : 256 * (n / 4) ≤ (n / 4) ^ 2 := by nlinarith [show 256 ≤ n / 4 by omega]
  let C := B - (A + 2 * n); have hBC : B ≤ 2 * C := by omega
  have hC_add : A + 2 * n + C = B := by omega
  have h39 : (3 : ℝ) ^ B ≤ (9 : ℝ) ^ C :=
    (pow_le_pow_right₀ (by norm_num) hBC).trans_eq (by rw [pow_mul]; norm_num)
  calc _ ≤ 2 * (n : ℝ) ^ A / (((n : ℝ) / 3) ^ B / (2 * (n : ℝ) ^ (2 * n))) :=
        div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
    _ = 4 * (3 : ℝ) ^ B / (n : ℝ) ^ C := by
        rw [div_pow, ← hC_add, pow_add _ (A + 2 * n), pow_add _ A]; field_simp; ring
    _ ≤ 4 * (9 / (n : ℝ)) ^ C := by rw [div_pow, mul_div_assoc]; gcongr
    _ ≤ 4 * (9 / (n : ℝ)) ^ 1 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
        ((div_le_one (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast (by omega : 9 ≤ n)))
        (by omega)) (by norm_num)
    _ = 36 / (n : ℝ) := by rw [pow_one]; ring

private lemma high_rank_k1_ratio_le {n : ℕ} (hn : 512 ≤ n) :
    2 * fixedSum (n - 2) 1 / (((n - 2) ^ 2 + 1).stirlingSecond (n - (n - 2)) : ℝ) ≤
      165888 / (n : ℝ) := by
  set r := n - 2; let sSet := (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1
  have hr : 128 ≤ r := by omega
  have h2nat : 2 ^ (r ^ 2) = 2 * 2 ^ (r ^ 2 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow 2 r (by omega))]
  have h2sq : (2 : ℝ) ^ (r ^ 2) = 2 * (2 : ℝ) ^ (r ^ 2 - 1) := by exact_mod_cast h2nat
  have hr2 : (2 : ℝ) ^ (r ^ 2 - 1) ≤ ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) := by
    rw [show n - r = 2 by omega, Nat.stirlingSecond_succ_two]
    have : 1 ≤ 2 ^ (r ^ 2 - 1) := Nat.one_le_pow _ 2 (by omega)
    exact_mod_cast (by omega : 2 ^ (r ^ 2 - 1) ≤ 2 ^ (r ^ 2) - 1)
  have hnum : fixedSum r 1 ≤ (2 : ℝ) ^ (r ^ 2) *
      ∑ σ ∈ sSet, (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) := by
    rw [fixedSum, Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hk := card_filter_cAction_smul_eq_le (r := r) (k := 1) le_rfl σ
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.stirlingSecond_succ_two] at hk
    have hbeta : σ.partition.beta ≤ r ^ 2 := by simpa using σ.partition.beta_le_sq
    refine (by exact_mod_cast hk.trans (Nat.sub_le _ 1) :
      (fixCount r 1 σ : ℝ) ≤ (2 : ℝ) ^ σ.partition.beta).trans ?_
    nth_rw 1 [← Nat.add_sub_cancel' hbeta]; rw [pow_add, mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hsum_nn : 0 ≤ ∑ σ ∈ sSet, (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrn : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * r)
  calc _ ≤ 2 * ((2 : ℝ) ^ (r ^ 2) * ∑ σ ∈ sSet, (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta)) /
          (2 : ℝ) ^ (r ^ 2 - 1) := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hnum (by norm_num)) (pow_pos (by norm_num) _) hr2
    _ = 4 * ∑ σ ∈ sSet, (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) := by rw [h2sq]; field_simp; ring
    _ ≤ 4 * (20736 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_two_thirds_pow_sub_beta_le hr) (by norm_num)
    _ ≤ 165888 / (n : ℝ) := by
        rw [show (4 : ℝ) * (20736 / (r : ℝ)) = 82944 / (r : ℝ) by ring,
          div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))]; linarith

private lemma small_beta_tail_le {n : ℕ} (hn : 600000 ≤ n) :
    4 * (n : ℝ) ^ (3 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32) ≤ 4 * (1 / 2 : ℝ) ^ n := by
  set m := n / 128; have hm : 4687 ≤ m := by omega
  have hexp : (3 * n + 1) * m ≤ n ^ 2 / 32 := (Nat.le_div_iff_mul_le (by omega : 0 < 32)).2 <| by
    have : 128 * m * (3 * n + 1) ≤ n * (3 * n + 1) := Nat.mul_le_mul_right _ (by omega); nlinarith
  have hpow1 : (2 / 3 : ℝ) ^ (n ^ 2 / 32) ≤ ((2 / 3 : ℝ) ^ m) ^ (3 * n + 1) := by
    rw [← pow_mul, mul_comm m]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hbase : (n : ℝ) * (2 / 3 : ℝ) ^ m ≤ 1 / 2 := by
    have hnr : (n : ℝ) ≤ 129 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 129 * m)
    have hmr : (4687 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (n : ℝ) * (2 / 3 : ℝ) ^ m ≤ 16 * (n : ℝ) / (m : ℝ) ^ 2 := mul_two_thirds_pow_le (by omega)
      _ ≤ 16 * (129 * (m : ℝ)) / (m : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  calc 4 * (n : ℝ) ^ (3 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32)
      ≤ 4 * (((n : ℝ) * (2 / 3 : ℝ) ^ m) ^ (3 * n + 1)) := by rw [mul_assoc, mul_pow]; gcongr
    _ ≤ 4 * (1 / 2 : ℝ) ^ (3 * n + 1) := by gcongr
    _ ≤ 4 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)

private lemma high_rank_kge2_term_le {n r k m β : ℕ} (hK3 : 3 ≤ n - r) (hk : k + 1 = n - r)
    (hkn : k ≤ n) (hbeta : β ≤ r ^ 2) (hm1 : 1 ≤ m) (hmk : m < k) :
    4 * ((n - r)! : ℝ) / ((n - r : ℕ) : ℝ) ^ (r ^ 2 + 1) *
      (((β + 1).stirlingSecond (m + 1) : ℝ) * (k : ℝ) ^ (k - m) * (2 : ℝ) ^ (r ^ 2 - β)) ≤
    4 * (n : ℝ) ^ (2 * (k - m)) * (1 - ((k - m : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) ^ (β + 1) *
      (2 / 3 : ℝ) ^ (r ^ 2 - β) := by
  let K := n - r; let j := k - m; have hmj : m + 1 + j = K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hprod : (K ! : ℝ) * ((β + 1).stirlingSecond (m + 1) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) ^ (β + 1) * (K : ℝ) ^ j := by
    have hnat : K ! * (β + 1).stirlingSecond (m + 1) ≤ (m + 1) ^ (β + 1) * K ^ j := by
      refine (Nat.mul_le_mul_right _ (hmj ▸ factorial_add_le_factorial_mul_pow _ _)).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.factorial_mul_stirlingSecond_le_pow _ _)
    exact_mod_cast hnat
  have hsub_eq : ((m + 1 : ℕ) : ℝ) / (K : ℝ) = 1 - (j : ℝ) / (K : ℝ) := by
    have hreal : ((m + 1 : ℕ) : ℝ) + (j : ℝ) = (K : ℝ) := by exact_mod_cast hmj
    rw [eq_sub_iff_add_eq, ← add_div, hreal, div_self hKpos.ne']
  have hKk : (K : ℝ) ^ j * (k : ℝ) ^ j ≤ (n : ℝ) ^ (2 * j) := by
    have hnat : K ^ j * k ^ j ≤ n ^ (2 * j) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le n r) j) (Nat.pow_le_pow_left hkn j)
    exact_mod_cast hnat
  have hK3r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  calc _ = 4 * ((K ! : ℝ) * ((β + 1).stirlingSecond (m + 1) : ℝ)) * (k : ℝ) ^ j *
          (2 : ℝ) ^ (r ^ 2 - β) / (K : ℝ) ^ (r ^ 2 + 1) := by ring
    _ ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ (β + 1) * (K : ℝ) ^ j) * (k : ℝ) ^ j *
          (2 : ℝ) ^ (r ^ 2 - β) / (K : ℝ) ^ (r ^ 2 + 1) := by gcongr
    _ = 4 * ((K : ℝ) ^ j * (k : ℝ) ^ j) * (((m + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (β + 1) *
          (2 / (K : ℝ)) ^ (r ^ 2 - β) := by
        rw [show r ^ 2 + 1 = (β + 1) + (r ^ 2 - β) by omega, pow_add (K : ℝ) (β + 1),
          div_pow, div_pow]; ring
    _ ≤ 4 * (n : ℝ) ^ (2 * j) * (1 - (j : ℝ) / (K : ℝ)) ^ (β + 1) * (2 / 3 : ℝ) ^ (r ^ 2 - β) := by
        rw [← hsub_eq]; gcongr

private lemma sum_Ico_half_pow_le_one (k : ℕ) :
    ∑ m ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ (k - m) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), show k + 1 + 1 - (k + 1) = 1 by omega, pow_one,
        Finset.sum_congr rfl fun m hm ↦ by
          rw [show k + 1 + 1 - m = (k + 1 - m) + 1 by have := (Finset.mem_Ico.1 hm).2; omega,
            pow_succ'], ← Finset.mul_sum]; linarith

private lemma high_rank_kge2_sigma_le {n r : ℕ} (hn : 600000 ≤ n) (hr : n / 4 < r)
    (hr2 : r < n - 2) (σ : Equiv.Perm (Fin r)) :
    4 * ((n - r)! : ℝ) / ((n - r : ℕ) : ℝ) ^ (r ^ 2 + 1) * (fixCount r (n - r - 1) σ : ℝ) ≤
      8 * (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) +
        (if 2 * σ.partition.beta < r ^ 2 then
          4 * (n : ℝ) ^ (2 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32) else 0) := by
  let k := n - r - 1; let K := n - r; let β := σ.partition.beta
  have hK3 : 3 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hbeta : β ≤ r ^ 2 := by simpa using σ.partition.beta_le_sq
  have hcard_r : (fixCount r k σ : ℝ) ≤ ((β + 1).stirlingSecond K : ℝ) + ∑ m ∈ Finset.Ico 1 k,
      ((β + 1).stirlingSecond (m + 1) : ℝ) * (k : ℝ) ^ (k - m) * (2 : ℝ) ^ (r ^ 2 - β) := by
    rw [← show k + 1 = K by omega]
    exact_mod_cast card_filter_cAction_smul_eq_le (r := r) (k := k) (by omega) σ
  have hpartA : 4 * (K ! : ℝ) / (K : ℝ) ^ (r ^ 2 + 1) * ((β + 1).stirlingSecond K : ℝ) ≤
      4 * (2 / 3 : ℝ) ^ (r ^ 2 - β) := by
    have hK3r : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    calc _ = 4 * ((K ! : ℝ) * ((β + 1).stirlingSecond K : ℝ)) / (K : ℝ) ^ (r ^ 2 + 1) := by ring
      _ ≤ 4 * (K : ℝ) ^ (β + 1) / (K : ℝ) ^ (r ^ 2 + 1) := by
          gcongr; exact_mod_cast Nat.factorial_mul_stirlingSecond_le_pow (β + 1) K
      _ = 4 * (1 / (K : ℝ)) ^ (r ^ 2 - β) := by
          rw [show r ^ 2 + 1 = (β + 1) + (r ^ 2 - β) by omega, pow_add (K : ℝ) (β + 1),
            one_div, inv_pow]; field_simp
      _ ≤ 4 * (2 / 3 : ℝ) ^ (r ^ 2 - β) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity) (by rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith) _) (by norm_num)
  have hsumB : 4 * (K ! : ℝ) / (K : ℝ) ^ (r ^ 2 + 1) * (∑ m ∈ Finset.Ico 1 k,
        ((β + 1).stirlingSecond (m + 1) : ℝ) * (k : ℝ) ^ (k - m) * (2 : ℝ) ^ (r ^ 2 - β)) ≤
      4 * (2 / 3 : ℝ) ^ (r ^ 2 - β) + (if 2 * β < r ^ 2 then
        4 * (n : ℝ) ^ (2 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32) else 0) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun m hm ↦ high_rank_kge2_term_le hK3 (by omega) (by omega) hbeta
      (Finset.mem_Ico.1 hm).1 (Finset.mem_Ico.1 hm).2).trans ?_
    split_ifs with hβ
    · refine le_add_of_nonneg_of_le (by positivity) <| (Finset.sum_le_card_nsmul _ _
          (4 * (n : ℝ) ^ (2 * n) * (2 / 3 : ℝ) ^ (n ^ 2 / 32)) fun m hm ↦ ?_).trans ?_
      · have hsub_nn : 0 ≤ 1 - ((k - m : ℕ) : ℝ) / (K : ℝ) :=
          sub_nonneg.2 ((div_le_one hKpos).2 (by exact_mod_cast (by omega : k - m ≤ K)))
        have h1_le : (1 - ((k - m : ℕ) : ℝ) / (K : ℝ)) ^ (β + 1) ≤ 1 :=
          pow_le_one₀ hsub_nn (sub_le_self 1 (by positivity))
        have hpow_n : (n : ℝ) ^ (2 * (k - m)) ≤ (n : ℝ) ^ (2 * n) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
        have hpow_23 : (2 / 3 : ℝ) ^ (r ^ 2 - β) ≤ (2 / 3 : ℝ) ^ (n ^ 2 / 32) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) <| Nat.div_le_of_le_mul <| by
            have h4r : n + 1 ≤ 4 * r := by omega
            nlinarith [show r ^ 2 ≤ 2 * (r ^ 2 - β) by omega]
        have := pow_nonneg hsub_nn (β + 1); exact (by gcongr :
          _ ≤ (4 * (n : ℝ) ^ (2 * n) * 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32)).trans_eq (by ring)
      · have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ n)
        rw [Nat.card_Ico, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hk1 (by positivity)).trans_eq (by rw [pow_succ']; ring)
    · rw [add_zero]; have hexp_ratio : (n : ℝ) / 32 ≤ ((β : ℝ) + 1) / (K : ℝ) := by
        have h4r : n + 1 ≤ 4 * r := by omega
        have h32r : (n : ℝ) ^ 2 ≤ 32 * ((β : ℝ) + 1) := by exact_mod_cast (by nlinarith : n ^ 2 ≤ _)
        have hK_le : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : K ≤ n)
        rw [div_le_div_iff₀ (by norm_num) hKpos]; nlinarith
      have hu_le : (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 32) ≤ 1 / 2 := by
        have hcube := @Real.pow_div_factorial_le_exp ((n : ℝ) / 32) (by positivity) 3
        have hn6 : (600000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hbig : 2 * (n : ℝ) ^ 2 ≤ ((n : ℝ) / 32) ^ 3 / (3 ! : ℝ) := by
          norm_num [Nat.factorial]; nlinarith [sq_nonneg (n : ℝ)]
        rw [show -(n : ℝ) / 32 = -((n : ℝ) / 32) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]; linarith [hbig.trans hcube]
      refine (Finset.sum_le_sum fun m hm ↦ ?_).trans <| (Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_of_le_one_right (by positivity) (sum_Ico_half_pow_le_one k))
      obtain ⟨_, hmk⟩ := Finset.mem_Ico.1 hm; let j := k - m
      have hexp_j : (1 - (j : ℝ) / (K : ℝ)) ^ (β + 1) ≤ (Real.exp (-(n : ℝ) / 32)) ^ j := by
        have h1 : 1 - (j : ℝ) / (K : ℝ) ≤ Real.exp (-((j : ℝ) / (K : ℝ))) := by
          linarith [Real.add_one_le_exp (-((j : ℝ) / (K : ℝ)))]
        refine (pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hKpos).2
          (by exact_mod_cast (by dsimp [j]; omega : j ≤ K)))) h1 (β + 1)).trans ?_
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
        have hj := mul_le_mul_of_nonneg_left hexp_ratio (by positivity : (0 : ℝ) ≤ (j : ℝ))
        linarith [show ((β : ℝ) + 1) * (-((j : ℝ) / (K : ℝ))) =
          -((j : ℝ) * (((β : ℝ) + 1) / (K : ℝ))) by ring,
          show (j : ℝ) * (-(n : ℝ) / 32) = -((j : ℝ) * ((n : ℝ) / 32)) by ring]
      calc _ ≤ 4 * ((n : ℝ) ^ 2) ^ j * (Real.exp (-(n : ℝ) / 32)) ^ j *
            (2 / 3 : ℝ) ^ (r ^ 2 - β) := by rw [pow_mul (n : ℝ) 2 j]; gcongr
        _ = (4 * (2 / 3 : ℝ) ^ (r ^ 2 - β)) * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 32)) ^ j := by
            rw [mul_pow]; ring
        _ ≤ (4 * (2 / 3 : ℝ) ^ (r ^ 2 - β)) * (1 / 2 : ℝ) ^ j := by gcongr
  have hmul_add := (mul_le_mul_of_nonneg_left hcard_r (by positivity :
    (0 : ℝ) ≤ 4 * (K ! : ℝ) / (K : ℝ) ^ (r ^ 2 + 1))).trans_eq (mul_add _ _ _); linarith

private lemma high_rank_kge2_ratio_le {n r : ℕ} (hn : 600000 ≤ n) (hr : n / 4 < r)
    (hr2 : r < n - 2) :
    2 * fixedSum r (n - r - 1) / ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) ≤
      663552 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n := by
  let k := n - r - 1; let K := n - r
  let sSet := (Finset.univ : Finset (Equiv.Perm (Fin r))).erase 1
  have hr128 : 128 ≤ r := by omega
  have hhr : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * r)
  have hcard_sSet : (sSet.card : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast (Finset.card_erase_le.trans (by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])).trans
      (factorial_le_pow_of_le (by omega) (by omega))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  calc _ ≤ 2 * fixedSum r k / ((1 / 2 : ℝ) * (K : ℝ) ^ (r ^ 2 + 1) / (K ! : ℝ)) :=
        div_le_div₀ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
          le_rfl (div_pos (mul_pos (by norm_num) (pow_pos hKpos _))
            (Nat.cast_pos.2 (Nat.factorial_pos K))) (stirling_lower_real (by omega) hr hr2.le)
    _ = ∑ σ ∈ sSet, 4 * (K ! : ℝ) / (K : ℝ) ^ (r ^ 2 + 1) * (fixCount r k σ : ℝ) := by
        rw [fixedSum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp; ring
    _ ≤ ∑ σ ∈ sSet, (8 * (2 / 3 : ℝ) ^ (r ^ 2 - σ.partition.beta) + (if 2 * σ.partition.beta < r ^ 2
          then 4 * (n : ℝ) ^ (2 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32) else 0)) :=
        Finset.sum_le_sum fun σ _ ↦ high_rank_kge2_sigma_le hn hr hr2 σ
    _ ≤ 663552 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add ((mul_le_mul_of_nonneg_left (sum_two_thirds_pow_sub_beta_le hr128)
          (by norm_num)).trans ?_) ((Finset.sum_le_card_nsmul _ _
          (4 * (n : ℝ) ^ (2 * n + 1) * (2 / 3 : ℝ) ^ (n ^ 2 / 32))
          fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity]).trans ?_)
        · rw [show (8 : ℝ) * (20736 / (r : ℝ)) = 165888 / (r : ℝ) by ring,
            div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))]; linarith
        · rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right hcard_sSet (by positivity)).trans
            ((le_of_eq (by rw [show 3 * n + 1 = n + (2 * n + 1) by omega, pow_add]; ring)).trans
              (small_beta_tail_le hn))

private lemma numBound_div_denBound_le {n : ℕ} (hn : 600000 ≤ n) :
    numBound n / denBound n ≤ 663588 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n := by
  let S := Finset.Icc 1 (n - 2); let Slow := S.filter (· ≤ n / 4)
  let Shigh := S.filter (fun r ↦ ¬ r ≤ n / 4)
  have hsplit : numBound n = (2 * ∑ r ∈ Slow, fixedSum r (n - r - 1) / (r ! : ℝ)) +
      ∑ r ∈ Shigh, 2 * fixedSum r (n - r - 1) / (r ! : ℝ) := by
    rw [numBound, ← Finset.sum_filter_add_sum_filter_not S (· ≤ n / 4), mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) ((Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc' _ _ _))
  have hhigh_term : ∀ r ∈ Shigh,
      2 * fixedSum r (n - r - 1) / (r ! : ℝ) ≤ (663552 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n) *
        (((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) / (r ! : ℝ)) := fun r hr ↦ by
    obtain ⟨hrIcc, hrnot⟩ := Finset.mem_filter.1 hr
    have hrle := (Finset.mem_Icc.1 hrIcc).2; have hgt : n / 4 < r := by omega
    have hKpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hst_pos : (0 : ℝ) < ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) :=
      lt_of_lt_of_le (by positivity) (stirling_lower_real (by omega : 1024 ≤ n) hgt hrle)
    have hratio : 2 * fixedSum r (n - r - 1) / ((r ^ 2 + 1).stirlingSecond (n - r) : ℝ) ≤
        663552 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n := by
      rcases eq_or_lt_of_le hrle with rfl | hlt
      · rw [show n - (n - 2) - 1 = 1 by omega]
        have : (165888 : ℝ) / (n : ℝ) ≤ 663552 / (n : ℝ) := by gcongr; norm_num
        linarith [high_rank_k1_ratio_le (by omega : 512 ≤ n),
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      · exact high_rank_kge2_ratio_le hn hgt hlt
    have hr_fac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
    rw [div_le_iff₀ hst_pos] at hratio; rw [div_le_iff₀ hr_fac_pos]
    exact hratio.trans_eq (by rw [mul_assoc, div_mul_cancel₀ _ hr_fac_pos.ne'])
  have hhigh : (∑ r ∈ Shigh, 2 * fixedSum r (n - r - 1) / (r ! : ℝ)) / denBound n ≤
      663552 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n := by
    rw [div_le_iff₀ (denBound_pos (by omega : 3 ≤ n))]
    refine (Finset.sum_le_sum hhigh_term).trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)
  rw [hsplit, add_div]; have hlow := low_rank_ratio_le (by omega : 1024 ≤ n)
  dsimp only [Slow, S] at hlow ⊢; linarith [show (36 : ℝ) / n + 663552 / n = 663588 / n by ring]

private lemma tendsto_numBound_div_denBound_zero :
    Filter.Tendsto (fun n : ℕ ↦ numBound n / denBound n) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 663588 / (n : ℝ) + 4 * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat.const_mul (663588 : ℝ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_atTop.2 ⟨3, fun _ hn ↦ div_nonneg (numBound_nonneg _) (denBound_pos hn).le⟩)
    (Filter.eventually_atTop.2 ⟨600000, fun _ hn ↦ numBound_div_denBound_le hn⟩)

/-! ### 5. Main Theorems: `[PAG2]` Theorem 4.5 (`Result 1.1`) and Corollary `\label{corPAG}` -/

private def twoStepSemigroupN (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Fin n → Bool)
    (hsupp : ∀ i j, P i j = true → (i.1 = 1 ∨ i.1 = 2) ∧ (j.1 = 1 ∨ j.1 = 2))
    (h11 : P ⟨1, by omega⟩ ⟨1, by omega⟩ = true) : ThreeNilpSemigroup n :=
  let p : Fin n := ⟨3, by omega⟩; let z0 : Fin n := ⟨0, by omega⟩
  let m : Fin n → Fin n → Fin n := fun i j ↦ if P i j then p else z0
  have hmv (a b : Fin n) : (m a b).1 = 3 ∨ (m a b).1 = 0 := by dsimp [m]; split_ifs <;> simp [p, z0]
  have hP0 (i j : Fin n) (h : (i.1 = 3 ∨ i.1 = 0) ∨ (j.1 = 3 ∨ j.1 = 0)) : P i j = false :=
    Bool.eq_false_iff.2 fun ht ↦ by have := hsupp i j ht; omega
  have h3 (a b c : Fin n) : m (m a b) c = z0 ∧ m a (m b c) = z0 :=
    ⟨by dsimp [m]; rw [hP0 (m a b) c (Or.inl (hmv a b))]; simp,
     by dsimp [m]; rw [hP0 a (m b c) (Or.inr (hmv b c))]; simp⟩
  let S : Semigroup (Fin n) :=
    @Semigroup.mk (Fin n) ⟨m⟩ fun a b c ↦ (h3 a b c).1.trans (h3 a b c).2.symm
  ⟨S, ⟨⟨z0, fun x hx ↦ by
      rcases (@mem_setMulPow_three_iff (Fin n) S x).mp hx with ⟨a, b, c, rfl⟩; exact (h3 a b c).1⟩,
    fun ⟨z, hz⟩ ↦ by
      have hz0 : m z0 z0 = z := hz z0 z0; have hzp : m ⟨1, by omega⟩ ⟨1, by omega⟩ = z := hz _ _
      dsimp [m] at hz0 hzp; simp [hP0 z0 z0 (Or.inl (Or.inr rfl))] at hz0; simp [h11] at hzp
      have := congrArg Fin.val (hzp.trans hz0.symm); dsimp [p, z0] at this; omega⟩⟩

private def semirigidWitness (n : ℕ) (hn : 4 ≤ n) : ThreeNilpSemigroup n :=
  twoStepSemigroupN n hn (fun i j ↦ (i.1 == 1 && j.1 == 1) || (i.1 == 2 && j.1 == 2))
    (fun _ _ h ↦ by simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; omega) (by simp)

private lemma not_isRigid_semirigidWitness {n : ℕ} (hn : 4 ≤ n) :
    ¬ @IsRigid (Fin n) (semirigidWitness n hn).1 := by
  let S := semirigidWitness n hn; let e1 : Fin n := ⟨1, by omega⟩; let e2 : Fin n := ⟨2, by omega⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap e1 e2
  have hτ (x : Fin n) : ((τ x).1 == 1) = (x.1 == 2) ∧ ((τ x).1 == 2) = (x.1 == 1) := by
    rcases eq_or_ne x e1 with rfl | h1; · simp [τ, e1, e2]
    rcases eq_or_ne x e2 with rfl | h2; · simp [τ, e1, e2]
    have hx1 : x.1 ≠ 1 := fun h ↦ h1 (Fin.ext h); have hx2 : x.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2, hx1, hx2]
  let φ : @MulEquiv (Fin n) (Fin n) S.1.toMul S.1.toMul :=
    @MulEquiv.mk (Fin n) (Fin n) S.1.toMul S.1.toMul τ fun a b ↦ by
      change τ (if ((a.1 == 1 && b.1 == 1) || (a.1 == 2 && b.1 == 2)) = true then ⟨3, by omega⟩
          else ⟨0, by omega⟩) = if (((τ a).1 == 1 && (τ b).1 == 1) ||
          ((τ a).1 == 2 && (τ b).1 == 2)) = true then ⟨3, by omega⟩ else ⟨0, by omega⟩
      rw [(hτ a).1, (hτ b).1, (hτ a).2, (hτ b).2, Bool.or_comm]
      split_ifs <;> exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [e1]))
        (Fin.ne_of_val_ne (by simp [e2]))
  rw [@isRigid_iff_forall_eq_refl (Fin n) S.1]; push Not; exact ⟨φ, fun h ↦ by
    have := congrArg (fun ψ ↦ (@MulEquiv.toEquiv (Fin n) (Fin n) S.1.toMul S.1.toMul ψ e1).1) h
    simp [φ, τ, e1, e2] at this⟩

private lemma isSelfDualClass_semirigidWitness {n : ℕ} (hn : 4 ≤ n) :
    ThreeNilpSemigroup.IsSelfDualClass (ThreeNilpSemigroup.isoMk (semirigidWitness n hn)) :=
  ThreeNilpSemigroup.isSelfDualClass_mk_iff.2 ⟨@MulEquiv.mk (Fin n) (Fin n)
    (ThreeNilpSemigroup.dual (semirigidWitness n hn)).1.toMul (semirigidWitness n hn).1.toMul
    (Equiv.refl (Fin n)) fun a b ↦ by
      change (if ((b.1 == 1 && a.1 == 1) || (b.1 == 2 && a.1 == 2)) = true then ⟨3, by omega⟩
          else (⟨0, by omega⟩ : Fin n)) = if ((a.1 == 1 && b.1 == 1) ||
          (a.1 == 2 && b.1 == 2)) = true then ⟨3, by omega⟩ else ⟨0, by omega⟩
      simp only [Bool.and_comm]⟩

private def chiralWitness (n : ℕ) (hn : 4 ≤ n) : ThreeNilpSemigroup n :=
  twoStepSemigroupN n hn (fun i j ↦ i.1 == 1 && (j.1 == 1 || j.1 == 2))
    (fun _ _ h ↦ by simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega) (by simp)

private lemma not_isSelfDualClass_chiralWitness {n : ℕ} (hn : 4 ≤ n) :
    ¬ ThreeNilpSemigroup.IsSelfDualClass (ThreeNilpSemigroup.isoMk (chiralWitness n hn)) := by
  rw [ThreeNilpSemigroup.isSelfDualClass_mk_iff]; rintro ⟨φ⟩
  let S := chiralWitness n hn; let z0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩; let e2 : Fin n := ⟨2, by omega⟩; let p : Fin n := ⟨3, by omega⟩
  let e := @MulEquiv.toEquiv (Fin n) (Fin n) (ThreeNilpSemigroup.dual S).1.toMul S.1.toMul φ
  have hzS : @IsZeroElem (Fin n) S.1 z0 := fun x ↦ by
    change (if (z0.1 == 1 && _) = true then p else z0) = z0 ∧
      (if (_ && (z0.1 == 1 || z0.1 == 2)) = true then p else z0) = z0; simp [z0]
  have h0 : e z0 = z0 := @IsZeroElem.unique (Fin n) S.1 (e z0) z0
    (@IsZeroElem.map_mulEquiv (Fin n) (Fin n) (ThreeNilpSemigroup.dual S).1 S.1 φ z0
      fun x ↦ ⟨(hzS x).2, (hzS x).1⟩) hzS
  have hm (a : Fin n) (ha : a = e1 ∨ a = e2) : (e a).1 = 1 := by
    have hdm : @Mul.mul (Fin n) (ThreeNilpSemigroup.dual S).1.toMul a e1 = p := by
      rcases ha with rfl | rfl <;>
        change (if (e1.1 == 1 && _) = true then p else z0) = p <;> simp [e1, e2]
    have hmul : @Mul.mul (Fin n) S.1.toMul (e a) (e e1) = e p := hdm ▸ (@MulEquiv.map_mul'
      (Fin n) (Fin n) (ThreeNilpSemigroup.dual S).1.toMul S.1.toMul φ a e1).symm
    by_contra hne; have hpe : e p = z0 := hmul.symm.trans (by
      change (if ((e a).1 == 1 && _) = true then p else z0) = z0; simp [hne])
    have := congrArg Fin.val (e.injective (hpe.trans h0.symm)); dsimp [p, z0] at this; omega
  have h12 := congrArg Fin.val
    (e.injective (Fin.ext ((hm e1 (Or.inl rfl)).trans (hm e2 (Or.inr rfl)).symm)))
  dsimp [e1, e2] at h12; omega

/-- Non-strict duality bound on flexible classes: `fBar n ≤ 2 * fBarBar n` for all `n : ℕ`. -/
theorem fBar_le_two_mul_fBarBar (n : ℕ) :
    ThreeNilpSemigroup.fBar n ≤ 2 * ThreeNilpSemigroup.fBarBar n :=
  ThreeNilpSemigroup.fBar_le_two_mul_fBarBar n

/-- Non-strict duality bound on all classes: `tBarBar n ≤ tBar n` for all `n : ℕ`. -/
theorem tBarBar_le_tBar (n : ℕ) : ThreeNilpSemigroup.tBarBar n ≤ ThreeNilpSemigroup.tBar n :=
  ThreeNilpSemigroup.tBarBar_le_tBar n

/-- Strict non-rigid class bound under duality (`Semirigid_rev1.tex`, line 172):
`fBar n < 2 * fBarBar n` for all `4 ≤ n`. -/
theorem fBar_lt_two_mul_fBarBar {n : ℕ} (hn : 4 ≤ n) :
    ThreeNilpSemigroup.fBar n < 2 * ThreeNilpSemigroup.fBarBar n := by
  let P : ThreeNilpSemigroup.IsoClass n → Prop := fun x ↦ ¬ ThreeNilpSemigroup.IsRigidClass x
  have hinv := (ThreeNilpSemigroup.IsoClass.dual_involutive n).involutive_restrict (P := P)
    fun c ↦ (ThreeNilpSemigroup.isRigidClass_dual c).not
  have hcard2 : 0 < hinv.achiralCount := by
    rw [Function.Involutive.achiralCount_def, Nat.card_pos_iff]
    let c₀ : {c : ThreeNilpSemigroup.IsoClass n // P c} :=
      ⟨ThreeNilpSemigroup.isoMk (semirigidWitness n hn),
        (ThreeNilpSemigroup.isRigidClass_mk _).not.mpr (not_isRigid_semirigidWitness hn)⟩
    refine ⟨⟨⟨c₀, ?_⟩⟩, inferInstance⟩
    rw [Function.isAchiral_iff, Subtype.ext_iff, Function.Involutive.coe_restrict_apply]
    exact ThreeNilpSemigroup.isSelfDualClass_iff.mp (isSelfDualClass_semirigidWitness hn)
  let toQ : hinv.OrbitQuotient →
      {e : ThreeNilpSemigroup.EquivClass n // ¬ ThreeNilpSemigroup.IsRigidEquivClass e} :=
    Quotient.lift (fun c ↦ ⟨ThreeNilpSemigroup.equivMk c.1,
      (ThreeNilpSemigroup.isRigidEquivClass_mk c.1).not.mpr c.2⟩) fun _ _ h ↦ Subtype.ext <| by
        dsimp only; rcases hinv.orbitRel_iff.mp h with rfl | hEq; · rfl
        rw [congrArg Subtype.val hEq, Function.Involutive.coe_restrict_apply,
          ThreeNilpSemigroup.equivMk_dual]
  have hle : hinv.totalOrbitCount ≤ ThreeNilpSemigroup.fBarBar n := by
    rw [Function.Involutive.totalOrbitCount_def, ThreeNilpSemigroup.fBarBar_def]
    refine Nat.card_le_card_of_injective toQ fun x₁ x₂ h ↦ Quotient.inductionOn₂ x₁ x₂
      (fun c₁ c₂ h ↦ Quotient.sound <| hinv.orbitRel_iff.2 <| by
        simp only [toQ, Quotient.lift_mk] at h
        rcases (ThreeNilpSemigroup.IsoClass.dual_involutive n).orbitMk_eq_iff.mp
            (congrArg Subtype.val h) with h1 | h2
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext (h2.trans
            (Function.Involutive.coe_restrict_apply _ _ _).symm))) h
  have hid := hinv.two_mul_totalOrbitCount_eq_card_add_achiralCount
  dsimp only [P] at hid; rw [← ThreeNilpSemigroup.fBar_def] at hid; omega

/-- Strict equivalence-class bound under duality (`Semirigid_rev1.tex`, line 172):
`tBarBar n < tBar n` for all `4 ≤ n`. -/
theorem tBarBar_lt_tBar {n : ℕ} (hn : 4 ≤ n) :
    ThreeNilpSemigroup.tBarBar n < ThreeNilpSemigroup.tBar n := by
  have hSD : ThreeNilpSemigroup.tBarSD n < ThreeNilpSemigroup.tBar n := by
    rw [ThreeNilpSemigroup.tBarSD_def, ThreeNilpSemigroup.tBar_def]
    refine lt_of_le_of_ne (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
      fun heq ↦ ?_
    obtain ⟨⟨c, hc⟩, hc_eq⟩ := ((Nat.bijective_iff_injective_and_card (Subtype.val :
      {c : ThreeNilpSemigroup.IsoClass n // ThreeNilpSemigroup.IsSelfDualClass c} → _)).mpr
      ⟨Subtype.val_injective, heq⟩).2 (ThreeNilpSemigroup.isoMk (chiralWitness n hn))
    exact not_isSelfDualClass_chiralWitness hn (hc_eq ▸ hc)
  have := ThreeNilpSemigroup.two_mul_tBarBar_eq_tBar_add_tBarSD n; omega

/-- Strict ratio inequality (`Semirigid_rev1.tex`, line 173):
`fBar n / tBar n < 2 * (fBarBar n / tBarBar n)` for all `4 ≤ n`. -/
theorem fBar_div_tBar_lt_two_mul_fBarBar_div_tBarBar {n : ℕ} (hn : 4 ≤ n) :
    (ThreeNilpSemigroup.fBar n : ℝ) / (ThreeNilpSemigroup.tBar n : ℝ) <
      2 * ((ThreeNilpSemigroup.fBarBar n : ℝ) / (ThreeNilpSemigroup.tBarBar n : ℝ)) := by
  have ht0 := real_tBar_pos (n := n) (by omega)
  have ht2 : (ThreeNilpSemigroup.tBar n : ℝ) ≤ 2 * (ThreeNilpSemigroup.tBarBar n : ℝ) := by
    exact_mod_cast tBar_le_two_mul_tBarBar n
  have hf_lt : (ThreeNilpSemigroup.fBar n : ℝ) < 2 * (ThreeNilpSemigroup.fBarBar n : ℝ) := by
    exact_mod_cast fBar_lt_two_mul_fBarBar hn
  have ht_lt : (ThreeNilpSemigroup.tBarBar n : ℝ) < (ThreeNilpSemigroup.tBar n : ℝ) := by
    exact_mod_cast tBarBar_lt_tBar hn
  rw [← mul_div_assoc]
  exact (div_lt_div_of_pos_right hf_lt ht0).trans <| div_lt_div_of_pos_left
    (by linarith [show (0 : ℝ) ≤ ThreeNilpSemigroup.fBar n by positivity]) (by linarith) ht_lt

private lemma tendsto_one_sub_of_tendsto_zero {r f t : ℕ → ℕ}
    (hsum : ∀ n, r n + f n = t n) (hpos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < (t n : ℝ))
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / (t n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (r n : ℝ) / (t n : ℝ)) Filter.atTop (nhds 1) := by
  refine (by simpa using tendsto_const_nhds.sub hlim :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (f n : ℝ) / (t n : ℝ)) Filter.atTop (nhds 1)).congr' ?_
  filter_upwards [hpos] with n htn
  have hsr : (r n : ℝ) + (f n : ℝ) = (t n : ℝ) := by exact_mod_cast hsum n
  field_simp [htn.ne']; linarith

/-- **Result 1.1 (`Grillet [PAG2]`, Theorem 4.5, identity proportion of flexible semigroups)**:
$\lim_{n \to \infty} f_n / t_n = 0$. -/
theorem tendsto_f_div_t_zero : Filter.Tendsto
    (fun n : ℕ ↦ (ThreeNilpSemigroup.f n : ℝ) / (ThreeNilpSemigroup.t n : ℝ))
    Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_numBound_div_denBound_zero
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.2 ⟨3, fun _ hn ↦ f_div_t_le hn⟩)

/-- **Result 1.1 (`Grillet [PAG2]`, Theorem 4.5, identity proportion of rigid semigroups)**:
$\lim_{n \to \infty} r_n / t_n = 1$. -/
theorem tendsto_r_div_t_one : Filter.Tendsto
    (fun n : ℕ ↦ (ThreeNilpSemigroup.r n : ℝ) / (ThreeNilpSemigroup.t n : ℝ))
    Filter.atTop (nhds 1) :=
  tendsto_one_sub_of_tendsto_zero (fun n ↦ (ThreeNilpSemigroup.t_eq_r_add_f n).symm)
    (Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      rw [real_t_eq n]
      exact mul_pos (Nat.cast_pos.2 (Nat.factorial_pos n)) (denBound_pos hn)⟩)
    tendsto_f_div_t_zero

/-- **Result 1.1 (`Grillet [PAG2]`, Theorem 4.5, equivalence-class proportion of flexible
semigroups)**: $\lim_{n \to \infty} \bar{\bar{f}}_n / \bar{\bar{t}}_n = 0$. -/
theorem tendsto_fBarBar_div_tBarBar_zero : Filter.Tendsto (fun n : ℕ ↦
    (ThreeNilpSemigroup.fBarBar n : ℝ) / (ThreeNilpSemigroup.tBarBar n : ℝ))
    Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_numBound_div_denBound_zero.const_mul (2 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.2 ⟨3, fun _ hn ↦ fBarBar_div_tBarBar_le hn⟩)

/-- **Result 1.1 (`Grillet [PAG2]`, Theorem 4.5, equivalence-class proportion of rigid
semigroups)**: $\lim_{n \to \infty} \bar{\bar{r}}_n / \bar{\bar{t}}_n = 1$. -/
theorem tendsto_rBarBar_div_tBarBar_one : Filter.Tendsto (fun n : ℕ ↦
    (ThreeNilpSemigroup.rBarBar n : ℝ) / (ThreeNilpSemigroup.tBarBar n : ℝ))
    Filter.atTop (nhds 1) :=
  tendsto_one_sub_of_tendsto_zero
    (fun n ↦ (ThreeNilpSemigroup.tBarBar_eq_rBarBar_add_fBarBar n).symm)
    (Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      have ht2 : (ThreeNilpSemigroup.tBar n : ℝ) ≤ 2 * (ThreeNilpSemigroup.tBarBar n : ℝ) := by
        exact_mod_cast tBar_le_two_mul_tBarBar n
      linarith [real_tBar_pos hn]⟩)
    tendsto_fBarBar_div_tBarBar_zero

/-- **Corollary (`\label{corPAG}`, isomorphism-class proportion of flexible semigroups)**:
$\lim_{n \to \infty} \bar{f}_n / \bar{t}_n = 0$. -/
theorem tendsto_fBar_div_tBar_zero : Filter.Tendsto (fun n : ℕ ↦
    (ThreeNilpSemigroup.fBar n : ℝ) / (ThreeNilpSemigroup.tBar n : ℝ))
    Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_fBarBar_div_tBarBar_zero.const_mul (2 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.2 ⟨4, fun _ hn ↦ (fBar_div_tBar_lt_two_mul_fBarBar_div_tBarBar hn).le⟩)

/-- **Corollary (`\label{corPAG}`, isomorphism-class proportion of rigid semigroups)**:
$\lim_{n \to \infty} \bar{r}_n / \bar{t}_n = 1$. -/
theorem tendsto_rBar_div_tBar_one : Filter.Tendsto (fun n : ℕ ↦
    (ThreeNilpSemigroup.rBar n : ℝ) / (ThreeNilpSemigroup.tBar n : ℝ))
    Filter.atTop (nhds 1) :=
  tendsto_one_sub_of_tendsto_zero (fun n ↦ (ThreeNilpSemigroup.tBar_eq_rBar_add_fBar n).symm)
    (Filter.eventually_atTop.2 ⟨3, fun _ hn ↦ real_tBar_pos hn⟩) tendsto_fBar_div_tBar_zero

end Papers.arxiv_2411_00466

end
