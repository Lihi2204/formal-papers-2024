module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.LowCrossing
public import Papers.arxiv_2409_02932.Planarity
public import Papers.arxiv_2409_02932.ShadowIso
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Combinatorial Classification of Tied Six-Blades (`arXiv:2409.02932v1`)

This module formalizes the combinatorial results and low-crossing classifications of
`arXiv:2409.02932v1`: the enumeration of perfect matchings on six blades, the bijection between
distinct strand-pairing matrices and `PerfectMatching (Fin 6)`, common-column separation,
exhaustive verification of the connectivity table (`120` Type I and `136` Type II pairs),
triviality of all `86` Type II pairs with `≤ 2` crossings, concrete examples, and the exhaustive
`25`-pair list (`50` ordered pairs) of Type II diagrams with `≥ 3` crossings.

## Source correspondence

* `main.tex`:
  * `\label{problem1}` and Solution: `card_perfectMatching_fin6`,
    `card_perfectMatching_fin6_prod`, `card_connectedMatching_fiber`,
    `card_all_connectedMatchingPairs`, `yaglom_connected_probability`.
  * `\label{crosscases}` and Figures `\label{c4c1a}`–`\label{c4c1d}`: `c4c1A`–`c4c1D`,
    `example_crosscases`, `example_crosscases_four`.
  * Section 2 examples: `example_a1c5`,
    `example_a1d1`, `example_c3d3`.
  * `\label{samecolumn}`: `lemma_samecolumn`.
  * `\label{separate}` and Figure `\label{leel}` (`table1.eps`): `theoremSeparateList`,
    `theorem_separate`, `theorem_separate_exhaustive`, `table1_exhaustive`, `card_typeI_endPairs`,
    `card_typeII_endPairs`.
  * `\label{cross12}`: `theorem_cross12`.
  * `\label{trivial}` and remaining `25` pairs: `theoremTrivialPartI`, `theoremTrivialPartII`,
    `omittedB3TrivialPairs`, `theorem_trivial_part_i`, `theorem_trivial_part_ii`,
    `theorem_trivial_omitted_B3`, `all_typeII_le_two_isTrivial`, `remaining25List`,
    `card_typeII_ge_three_endPairs`.

## Formalization Notes

* Problem 1 solution prints `15 × 15 / (15 × 15) = 8/15`; the true ratio is `120 / 225 = 8 / 15`
  (`yaglom_connected_probability`).
* Theorem `\label{separate}` includes `C3C5` (which is Type II: `not_isTypeI_C3_C5`,
  `isTypeII_C3_C5`), includes non-existent `C5C7`, and omits `B3D2` (which is Type I:
  `isTypeI_B3_D2`, matching `(D2, B3) = N` rather than `(B3, D2) = C` in `table1.eps`).
* Theorem `\label{trivial}` part `(i)` omits the `6` Type II `B3` pairs (`omittedB3TrivialPairs`).

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv Equiv.Perm

/-! ### Problem 1 and Yaglom's connectivity count -/

/-- The six upper (or lower) ends of six blades can be paired in `5 * 3 * 1 = 15` ways. -/
theorem card_perfectMatching_fin6 : Fintype.card (PerfectMatching (Fin 6)) = 15 := by
  rw [TauCeti.card_perfectMatching (Fin 6) (m := 3) (by decide)]
  decide

/-- There are `15 * 15 = 225` pairs of upper and lower blade matchings. -/
theorem card_perfectMatching_fin6_prod :
    Fintype.card (PerfectMatching (Fin 6) × PerfectMatching (Fin 6)) = 225 := by
  rw [Fintype.card_prod, card_perfectMatching_fin6]

/-- A pair `(p, q)` of perfect matchings on six blades forms a single connected closed loop
(a single alternating 6-cycle, hence two directed cycles in `p * q`). -/
@[expose] def IsConnectedMatchingPair (p q : PerfectMatching (Fin 6)) : Prop :=
  orbitCount (p.val * q.val) = 2

theorem isConnectedMatchingPair_def (p q : PerfectMatching (Fin 6)) :
    IsConnectedMatchingPair p q ↔ orbitCount (p.val * q.val) = 2 := Iff.rfl

theorem isConnectedMatchingPair_iff_card_quotient_eq_one (p q : PerfectMatching (Fin 6)) :
    IsConnectedMatchingPair p q ↔
      Nat.card (Quotient (Relation.EqvGen.setoid fun a b : Fin 6 ↦
        b = q.val a ∨ b = p.val a)) = 1 := by
  have hp : IsPerfectMatching p.val := isPerfectMatching_iff.mpr ⟨p.apply_apply, p.apply_ne⟩
  have hq : IsPerfectMatching q.val := isPerfectMatching_iff.mpr ⟨q.apply_apply, q.apply_ne⟩
  have htwo := hp.two_mul_card_quotient_eqvGen hq
  rw [isConnectedMatchingPair_def]
  omega

private theorem two_mul_card_le_sum_of_ge_two (m : Multiset ℕ) (hm : ∀ k ∈ m, 2 ≤ k) :
    2 * m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 2 ≤ a := hm a (Multiset.mem_cons_self a s)
    have hs : ∀ k ∈ s, 2 ≤ k := fun k hk ↦ hm k (Multiset.mem_cons_of_mem hk)
    have hih := ih hs
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

/-- Two perfect matchings on six elements form one alternating cycle iff they share no matched
pair. -/
theorem isConnectedMatchingPair_iff_forall_ne (p q : PerfectMatching (Fin 6)) :
    IsConnectedMatchingPair p q ↔ ∀ a : Fin 6, p.val a ≠ q.val a := by
  have hp : IsPerfectMatching p.val := isPerfectMatching_iff.mpr ⟨p.apply_apply, p.apply_ne⟩
  have hq : IsPerfectMatching q.val := isPerfectMatching_iff.mpr ⟨q.apply_apply, q.apply_ne⟩
  let σ : Perm (Fin 6) := p.val * q.val
  have heven : Even (orbitCount σ) := hp.even_orbitCount_mul hq
  have hpos : 0 < orbitCount σ := Equiv.Perm.orbitCount_pos σ
  rw [isConnectedMatchingPair_def]
  constructor
  · intro h2 a heq
    let b : Fin 6 := q.val a
    have hab : a ≠ b := (q.apply_ne a).symm
    have hσa : σ a = a := by
      dsimp only [σ, Perm.mul_apply]
      rw [← heq, p.apply_apply]
    have hσb : σ b = b := by
      dsimp only [σ, Perm.mul_apply, b]
      rw [q.apply_apply, heq]
    have hlt : ({a, b} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
      have hle : ({a, b} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      omega
    obtain ⟨c, _, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hca : c ≠ a := fun h ↦ hcn (by simp [h])
    have hcb : c ≠ b := fun h ↦ hcn (by simp [h])
    have hns1 : ¬ σ.SameCycle a b := fun h ↦ hab (h.eq_of_left hσa)
    have hns2 : ¬ σ.SameCycle a c := fun h ↦ hca.symm (h.eq_of_left hσa)
    have hns3 : ¬ σ.SameCycle b c := fun h ↦ hcb.symm (h.eq_of_left hσb)
    let instF : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
    have hf : @Fintype.card (Quotient (SameCycle.setoid σ)) instF = orbitCount σ := by
      rw [← @Nat.card_eq_fintype_card _ instF, orbitCount_def]
    let q₁ : Quotient (SameCycle.setoid σ) := Quotient.mk _ a
    let q₂ : Quotient (SameCycle.setoid σ) := Quotient.mk _ b
    let q₃ : Quotient (SameCycle.setoid σ) := Quotient.mk _ c
    have hinj : Function.Injective ![q₁, q₂, q₃] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij
      · rfl
      · exact absurd (Quotient.exact hij) hns1
      · exact absurd (Quotient.exact hij) hns2
      · exact absurd (Quotient.exact hij).symm hns1
      · rfl
      · exact absurd (Quotient.exact hij) hns3
      · exact absurd (Quotient.exact hij).symm hns2
      · exact absurd (Quotient.exact hij).symm hns3
      · rfl
    have h3le : 3 ≤ @Fintype.card (Quotient (SameCycle.setoid σ)) instF := by
      simpa using @Fintype.card_le_of_injective _ _ _ instF ![q₁, q₂, q₃] hinj
    have h2' : orbitCount σ = 2 := h2
    omega
  · intro hne
    have hnf : ∀ x : Fin 6, σ x ≠ x := by
      intro x hx
      have hpx : q.val x = p.val x := by
        calc q.val x = p.val (p.val (q.val x)) := (p.apply_apply _).symm
          _ = p.val x := congrArg p.val hx
      exact hne x hpx.symm
    have hge2 : ∀ k ∈ σ.partition.parts, 2 ≤ k := by
      intro k hk
      have hkpos : 0 < k := by
        rw [← Equiv.Perm.fullCycleType_def] at hk
        exact Equiv.Perm.pos_of_mem_fullCycleType hk
      have hk1 : k ≠ 1 := by
        rintro rfl
        have hcnt : 0 < σ.partition.parts.count 1 := Multiset.count_pos.mpr hk
        rw [Equiv.Perm.count_one_parts_partition] at hcnt
        have hsup : σ.support = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x ↦ Equiv.Perm.mem_support.mpr (hnf x)
        rw [hsup, Finset.card_univ, Fintype.card_fin] at hcnt
        omega
      omega
    have hsum : σ.partition.parts.sum = 6 := by
      simpa [Equiv.Perm.fullCycleType_def] using Equiv.Perm.sum_fullCycleType σ
    have hcard : σ.partition.parts.card = orbitCount σ :=
      (Equiv.Perm.orbitCount_eq_card_parts_partition σ).symm
    have hle6 := two_mul_card_le_sum_of_ge_two σ.partition.parts hge2
    rw [hcard, hsum] at hle6
    rcases heven with ⟨m, hm⟩
    change orbitCount σ = 2
    omega

instance instDecidableIsConnectedMatchingPair (p q : PerfectMatching (Fin 6)) :
    Decidable (IsConnectedMatchingPair p q) :=
  decidable_of_iff _ (isConnectedMatchingPair_iff_forall_ne p q).symm

private theorem sum_fin_ite_eq_countP_fin {k : ℕ} (g : Fin k → Bool) :
    (∑ i : Fin k, if g i = true then 1 else 0) = (List.finRange k).countP g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.countP_cons, List.countP_map]
    have hih := ih (fun i ↦ g i.succ)
    dsimp only [Function.comp_def] at hih ⊢
    rw [hih]
    cases g 0 <;> simp [Nat.add_comm]

private theorem card_filter_endType (p : EndType → Prop) [DecidablePred p]
    (f : Fin 16 → Bool) (hf : ∀ e : EndType, p e ↔ f (endTypeEquivFin16 e) = true) :
    (Finset.univ.filter p).card = (List.finRange 16).countP f := by
  rw [← Fintype.card_subtype]
  let e : {x : EndType // p x} ≃ {i : Fin 16 // f i = true} :=
    { toFun := fun x ↦ ⟨endTypeEquivFin16 x.1, (hf x.1).mp x.2⟩
      invFun := fun i ↦ ⟨endTypeEquivFin16.symm i.1, by
        rw [hf, endTypeEquivFin16.apply_symm_apply]; exact i.2⟩
      left_inv := fun x ↦ Subtype.ext (endTypeEquivFin16.symm_apply_apply x.1)
      right_inv := fun i ↦ Subtype.ext (endTypeEquivFin16.apply_symm_apply i.1) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
  exact sum_fin_ite_eq_countP_fin f

private theorem card_filter_endType_prod (p : EndType × EndType → Prop) [DecidablePred p]
    (f : Fin 16 → Fin 16 → Bool)
    (hf : ∀ L R : EndType, p (L, R) ↔ f (endTypeEquivFin16 L) (endTypeEquivFin16 R) = true) :
    (Finset.univ.filter p).card =
      ((List.finRange 16).map fun i ↦ (List.finRange 16).countP (f i)).sum := by
  rw [← Fintype.card_subtype]
  let e₁ : {x : EndType × EndType // p x} ≃ {y : Fin 16 × Fin 16 // f y.1 y.2 = true} :=
    { toFun := fun x ↦ ⟨(endTypeEquivFin16 x.1.1, endTypeEquivFin16 x.1.2),
        (hf x.1.1 x.1.2).mp x.2⟩
      invFun := fun y ↦ ⟨(endTypeEquivFin16.symm y.1.1, endTypeEquivFin16.symm y.1.2), by
        rw [hf, endTypeEquivFin16.apply_symm_apply, endTypeEquivFin16.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨L, R⟩, _⟩
        apply Subtype.ext; apply Prod.ext <;> exact endTypeEquivFin16.symm_apply_apply _
      right_inv := fun y ↦ by
        rcases y with ⟨⟨i, j⟩, _⟩
        apply Subtype.ext; apply Prod.ext <;> exact endTypeEquivFin16.apply_symm_apply _ }
  let e₂ : {y : Fin 16 × Fin 16 // f y.1 y.2 = true} ≃
      Σ i : Fin 16, {j : Fin 16 // f i j = true} :=
    { toFun := fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
  have hsum : (∑ i : Fin 16, Fintype.card {j : Fin 16 // f i j = true}) =
      ∑ i : Fin 16, (List.finRange 16).countP (f i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_subtype, Finset.card_filter]
    exact sum_fin_ite_eq_countP_fin (f i)
  rw [hsum]
  have hlist : ∀ (k : ℕ) (g : Fin k → ℕ),
      (∑ i : Fin k, g i) = ((List.finRange k).map g).sum := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      exact congrArg (g 0 + ·) (ih (fun i ↦ g i.succ))
  exact hlist 16 (fun i ↦ (List.finRange 16).countP (f i))

/-- End types `.E1` and `.E2` induce the same blade-pairing matrix. -/
theorem endMatching_E1_eq_E2 : endMatching .E1 = endMatching .E2 := by
  apply PerfectMatching.ext_of_eqOn (s := Set.univ) (fun _ h ↦ absurd (Set.mem_univ _) h)
  intro x _
  rw [endMatching_val_apply, endMatching_val_apply]
  fin_cases x <;> decide

private theorem endMatchingFun_injective_ne_E2 (L R : EndType) (hL : L ≠ .E2) (hR : R ≠ .E2)
    (h : ∀ x : Fin 6, endMatchingFun L x = endMatchingFun R x) : L = R := by
  cases L <;> cases R <;> revert hL hR h <;> decide

private theorem card_endType_ne_E2 : Fintype.card {e : EndType // e ≠ .E2} = 15 := by
  rw [Fintype.card_subtype,
    card_filter_endType _ (fun i ↦ decide (endTypeEquivFin16.symm i ≠ .E2)) (fun e ↦ by simp)]
  decide

/-- Bijection between the `15` distinct strand-pairing matrices (`EndType` excluding `.E2`) and
all `15` perfect matchings on `Fin 6`. -/
noncomputable def matMatchingEquiv : {e : EndType // e ≠ .E2} ≃ PerfectMatching (Fin 6) :=
  Equiv.ofBijective (fun e ↦ endMatching e.1) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun e₁ e₂ heq ↦ by
      apply Subtype.ext
      apply endMatchingFun_injective_ne_E2 e₁.1 e₂.1 e₁.2 e₂.2
      intro x
      have hval : (endMatching e₁.1).val x = (endMatching e₂.1).val x :=
        congrArg (fun m : PerfectMatching (Fin 6) ↦ m.val x) heq
      rwa [endMatching_val_apply, endMatching_val_apply] at hval,
      by rw [card_endType_ne_E2, card_perfectMatching_fin6]⟩

@[simp] theorem matMatchingEquiv_apply (e : {e : EndType // e ≠ .E2}) :
    matMatchingEquiv e = endMatching e.1 := by
  rw [matMatchingEquiv, Equiv.ofBijective_apply]

/-- Two tangle ends form a connected matching pair iff they are Type II. -/
theorem isConnectedMatchingPair_endMatching_iff (L R : EndType) :
    IsConnectedMatchingPair (endMatching L) (endMatching R) ↔ IsTypeII L R := by
  rw [isConnectedMatchingPair_iff_forall_ne, isTypeII_iff_not_hasCommonColumn,
    hasCommonColumn_iff_exists_fixed]
  simp only [endMatching_val_apply]
  constructor
  · rintro h ⟨a, b, _, hL, hR⟩
    exact h a (hL.trans hR.symm)
  · intro h a heq
    have hne : endMatchingFun L a ≠ a := by
      rw [← endMatching_val_apply]
      exact (endMatching L).apply_ne a
    exact h ⟨a, endMatchingFun L a, hne.symm, rfl, heq.symm⟩

private def hasColBool (L R : EndType) : Bool :=
  (List.finRange 3).any fun i ↦ (List.finRange 3).any fun j ↦ endColumns L i == endColumns R j

private theorem hasColBool_eq_true_iff (L R : EndType) :
    hasColBool L R = true ↔ HasCommonColumn L R := by
  simp [hasColBool, hasCommonColumn_iff]

/-- For each left matching `L`, exactly `8` of the `15` right perfect matchings yield a single
connected closed loop. -/
theorem card_connectedMatching_fiber (L : EndType) :
    Fintype.card {q : PerfectMatching (Fin 6) // IsConnectedMatchingPair (endMatching L) q} =
      8 := by
  let e : {q : PerfectMatching (Fin 6) // IsConnectedMatchingPair (endMatching L) q} ≃
      {R : EndType // R ≠ .E2 ∧ IsTypeII L R} :=
    { toFun := fun q ↦
        let r := matMatchingEquiv.symm q.1
        ⟨r.1, r.2, by
          rw [← isConnectedMatchingPair_endMatching_iff, ← matMatchingEquiv_apply r]
          simpa [r] using q.2⟩
      invFun := fun R ↦
        ⟨endMatching R.1, (isConnectedMatchingPair_endMatching_iff L R.1).mpr R.2.2⟩
      left_inv := fun q ↦ by
        apply Subtype.ext
        simp [← matMatchingEquiv_apply]
      right_inv := fun R ↦ by
        apply Subtype.ext
        have heq : (⟨R.1, R.2.1⟩ : {e : EndType // e ≠ .E2}) =
            matMatchingEquiv.symm (endMatching R.1) := by
          apply matMatchingEquiv.injective
          simp
        change (matMatchingEquiv.symm (endMatching R.1)).1 = R.1
        exact congrArg Subtype.val heq.symm }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [card_filter_endType _ (fun j ↦
      let R := endTypeEquivFin16.symm j
      decide (R ≠ .E2) && !hasColBool L R) (fun R ↦ by
        rw [endTypeEquivFin16.symm_apply_apply]
        simp [← hasColBool_eq_true_iff])]
  cases L <;> decide

/-- Out of all `225` matching pairs on six blades, `15 * 8 = 120` form a connected loop. -/
theorem card_all_connectedMatchingPairs :
    Fintype.card {pq : PerfectMatching (Fin 6) × PerfectMatching (Fin 6) //
      IsConnectedMatchingPair pq.1 pq.2} = 120 := by
  let e : {pq : PerfectMatching (Fin 6) × PerfectMatching (Fin 6) //
        IsConnectedMatchingPair pq.1 pq.2} ≃
      Σ p : PerfectMatching (Fin 6),
        {q : PerfectMatching (Fin 6) // IsConnectedMatchingPair p q} :=
    { toFun := fun pq ↦ ⟨pq.1.1, ⟨pq.1.2, pq.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ p : PerfectMatching (Fin 6),
      Fintype.card {q : PerfectMatching (Fin 6) // IsConnectedMatchingPair p q} = 8 := by
    intro p
    let r := matMatchingEquiv.symm p
    have hp : p = endMatching r.1 :=
      (matMatchingEquiv.apply_symm_apply p).symm.trans (matMatchingEquiv_apply r)
    rw [hp]
    exact card_connectedMatching_fiber r.1
  simp [hfiber, card_perfectMatching_fin6]

/-- Yaglom's probability of forming a connected loop (`120 / 225 = 8 / 15`). -/
theorem yaglom_connected_probability :
    (Fintype.card {pq : PerfectMatching (Fin 6) × PerfectMatching (Fin 6) //
      IsConnectedMatchingPair pq.1 pq.2} : ℚ) /
      (Fintype.card (PerfectMatching (Fin 6) × PerfectMatching (Fin 6)) : ℚ) = 8 / 15 := by
  rw [card_all_connectedMatchingPairs, card_perfectMatching_fin6_prod]
  norm_num

/-- Among the `256` tangle-end pairs `(L, R)`, `120` are Type I. -/
theorem card_typeI_endPairs :
    (Finset.univ.filter fun p : EndType × EndType ↦ IsTypeI p.1 p.2).card = 120 := by
  rw [card_filter_endType_prod _ (fun i j ↦
      hasColBool (endTypeEquivFin16.symm i) (endTypeEquivFin16.symm j)) (fun L R ↦ by
        simp [← hasColBool_eq_true_iff])]
  decide

/-- Among the `256` tangle-end pairs `(L, R)`, `136` are Type II. -/
theorem card_typeII_endPairs :
    (Finset.univ.filter fun p : EndType × EndType ↦ IsTypeII p.1 p.2).card = 136 := by
  rw [card_filter_endType_prod _ (fun i j ↦
      !hasColBool (endTypeEquivFin16.symm i) (endTypeEquivFin16.symm j)) (fun L R ↦ by
        simp [← hasColBool_eq_true_iff])]
  decide

/-! ### Common columns, Type I separation, and connectivity table -/

/-- If the strand-pairing matrices of `L` and `R` share a column, then `(L, R)` is Type I. -/
theorem lemma_samecolumn {L R : EndType} (h : HasCommonColumn L R) : IsTypeI L R :=
  (isTypeI_iff_hasCommonColumn L R).mpr h

/-- Type I is symmetric under swapping left and right ends. -/
theorem typeI_symm {L R : EndType} (h : IsTypeI L R) : IsTypeI R L := by
  rw [isTypeI_iff_hasCommonColumn, hasCommonColumn_iff] at h ⊢
  rcases h with ⟨i, j, hij⟩
  exact ⟨j, i, hij.symm⟩

/-- Type II is symmetric under swapping left and right ends. -/
theorem typeII_symm {L R : EndType} (h : IsTypeII L R) : IsTypeII R L := by
  rw [isTypeII_iff_not_isTypeI] at h ⊢
  exact fun h' ↦ h (typeI_symm h')

/-- Explicit upper-triangular list of all `68` Type I pairs up to left-right reversal. -/
@[expose] def theoremSeparateList : List (EndType × EndType) :=
  [ (.A1, .A1), (.A1, .B1), (.A1, .B2), (.A1, .B3), (.A1, .C1), (.A1, .C3), (.A1, .C5),
    (.A2, .A2), (.A2, .B1), (.A2, .B2), (.A2, .B3), (.A2, .C2), (.A2, .C4), (.A2, .C6),
    (.B1, .B1), (.B1, .C1), (.B1, .C4), (.B1, .D3), (.B1, .E1), (.B1, .E2),
    (.B2, .B2), (.B2, .C2), (.B2, .C5), (.B2, .D1), (.B2, .E1), (.B2, .E2),
    (.B3, .B3), (.B3, .C3), (.B3, .C6), (.B3, .D2), (.B3, .E1), (.B3, .E2),
    (.C1, .C1), (.C1, .C2), (.C1, .C6), (.C1, .D1), (.C1, .D2),
    (.C2, .C2), (.C2, .C3), (.C2, .D2), (.C2, .D3),
    (.C3, .C3), (.C3, .C4), (.C3, .D1), (.C3, .D3),
    (.C4, .C4), (.C4, .C5), (.C4, .D1), (.C4, .D2),
    (.C5, .C5), (.C5, .C6), (.C5, .D2), (.C5, .D3),
    (.C6, .C6), (.C6, .D1), (.C6, .D3),
    (.D1, .D1), (.D1, .E1), (.D1, .E2),
    (.D2, .D2), (.D2, .E1), (.D2, .E2),
    (.D3, .D3), (.D3, .E1), (.D3, .E2),
    (.E1, .E1), (.E1, .E2),
    (.E2, .E2) ]

/-- Every pair in `theoremSeparateList` is Type I. -/
theorem theorem_separate : ∀ p ∈ theoremSeparateList, IsTypeI p.1 p.2 := by
  intro p hp
  rw [isTypeI_iff_hasCommonColumn, ← hasColBool_eq_true_iff]
  have hall : theoremSeparateList.all (fun q ↦ hasColBool q.1 q.2) = true := by decide
  exact List.all_eq_true.mp hall p hp

/-- Witness repairing the Type I membership list: `C3C5` is NOT Type I. -/
theorem not_isTypeI_C3_C5 : ¬ IsTypeI .C3 .C5 := by
  rw [isTypeI_iff_hasCommonColumn, ← hasColBool_eq_true_iff]
  decide

/-- Witness repairing the Type I membership list: `C3C5` is Type II. -/
theorem isTypeII_C3_C5 : IsTypeII .C3 .C5 :=
  (isTypeII_iff_not_isTypeI .C3 .C5).mpr not_isTypeI_C3_C5

/-- Witness repairing the Type I membership list: `B3D2` IS Type I (`(1, 4)` common column). -/
theorem isTypeI_B3_D2 : IsTypeI .B3 .D2 :=
  lemma_samecolumn ⟨1, 1, by decide⟩

/-- Exhaustive matrix criterion for the `16 × 16` connectivity table. -/
theorem table1_exhaustive :
    ∀ L R : EndType, IsTypeI L R ↔ (∃ i j : Fin 3, endColumns L i = endColumns R j) := by
  intro L R
  rw [isTypeI_iff_hasCommonColumn, hasCommonColumn_iff]

/-- Horizontal mirror parity of Type I connectivity (`IsTypeI L R ↔ IsTypeI R L`). -/
theorem isTypeI_symm_iff (L R : EndType) : IsTypeI L R ↔ IsTypeI R L :=
  ⟨typeI_symm, typeI_symm⟩

/-- `theoremSeparateList` is both sound and complete for Type I up to left-right reversal. -/
theorem theorem_separate_exhaustive (L R : EndType) :
    IsTypeI L R ↔ (L, R) ∈ theoremSeparateList ∨ (R, L) ∈ theoremSeparateList := by
  rw [isTypeI_iff_hasCommonColumn, ← hasColBool_eq_true_iff]
  have hall : ∀ a b : Fin 16,
      (hasColBool (endTypeEquivFin16.symm a) (endTypeEquivFin16.symm b) = true) ↔
        ((endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ theoremSeparateList ∨
         (endTypeEquivFin16.symm b, endTypeEquivFin16.symm a) ∈ theoremSeparateList) := by
    decide
  simpa using hall (endTypeEquivFin16 L) (endTypeEquivFin16 R)

/-! ### Low-crossing triviality -/

/-- Every spherical planar diagram with `n ≤ 2` crossings and one component is the trivial knot. -/
theorem theorem_cross12 {n : ℕ} (D : PDCode n) (hn : n ≤ 2) (hp : D.IsPlanar)
    (hc : D.componentCount = 1) : IsTrivialKnot D :=
  (isTrivialKnot_def D).mpr (TauCeti.PDCode.reidemeisterEquiv_unknot_of_le_two D hn hp hc)

/-- Any Type II glued six-blade diagram with at most two crossings is the trivial knot for all
over/under choices. -/
theorem glued_isTrivialKnot_of_le_two {L R : EndType}
    (hle : L.crossingCount + R.crossingCount ≤ 2) (hII : IsTypeII L R)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    IsTrivialKnot (gluedPDCode L R b) :=
  theorem_cross12 (gluedPDCode L R b) hle (isPlanar_gluedPDCode L R b)
    (gluedPDCode_componentCount_of_isTypeII hII b)

/-- The `28` Type II pairs with `≤ 2` crossings in the first low-crossing family (`0 + 0`,
`0 + 1`, and `0 + 2` crossings). -/
@[expose] def theoremTrivialPartI : List (EndType × EndType) :=
  [ (.A1, .A2), (.A1, .C2), (.A1, .C4), (.A1, .C6), (.A1, .D1), (.A1, .D2), (.A1, .D3),
    (.A2, .C1), (.A2, .C3), (.A2, .C5), (.A2, .D1), (.A2, .D2), (.A2, .D3),
    (.B1, .B2), (.B1, .B3), (.B1, .C2), (.B1, .C3), (.B1, .C5), (.B1, .C6),
    (.B1, .D1), (.B1, .D2),
    (.B2, .B3), (.B2, .C1), (.B2, .C3), (.B2, .C4), (.B2, .C6), (.B2, .D2), (.B2, .D3) ]

/-- The `9` Type II pairs with `1 + 1` crossings in the second low-crossing family. -/
@[expose] def theoremTrivialPartII : List (EndType × EndType) :=
  [ (.C1, .C3), (.C1, .C4), (.C1, .C5), (.C2, .C4), (.C2, .C5), (.C2, .C6),
    (.C3, .C5), (.C3, .C6), (.C4, .C6) ]

/-- The `6` Type II `B3`-pairs with `≤ 2` crossings (`0 + 1` and `0 + 2` crossings). -/
@[expose] def omittedB3TrivialPairs : List (EndType × EndType) :=
  [ (.B3, .C1), (.B3, .C2), (.B3, .C4), (.B3, .C5), (.B3, .D1), (.B3, .D3) ]

private theorem trivialList_ok (L : List (EndType × EndType))
    (h : L.all (fun q ↦ decide (q.1.crossingCount + q.2.crossingCount ≤ 2) &&
      !hasColBool q.1 q.2) = true) :
    ∀ p ∈ L, ∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
      IsTrivialKnot (gluedPDCode p.1 p.2 b) := by
  intro p hp b
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  refine glued_isTrivialKnot_of_le_two (of_decide_eq_true hp'.1) ?_ b
  rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff]
  have hfalse : hasColBool p.1 p.2 = false := by simpa using hp'.2
  rw [hfalse]
  decide

/-- Every pair in `theoremTrivialPartI` yields the trivial knot for all crossing assignments. -/
theorem theorem_trivial_part_i :
    ∀ p ∈ theoremTrivialPartI,
      ∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsTrivialKnot (gluedPDCode p.1 p.2 b) :=
  trivialList_ok theoremTrivialPartI (by decide)

/-- Every pair in `theoremTrivialPartII` yields the trivial knot for all crossing assignments. -/
theorem theorem_trivial_part_ii :
    ∀ p ∈ theoremTrivialPartII,
      ∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsTrivialKnot (gluedPDCode p.1 p.2 b) :=
  trivialList_ok theoremTrivialPartII (by decide)

/-- Every pair in `omittedB3TrivialPairs` yields the trivial knot for all crossing assignments. -/
theorem theorem_trivial_omitted_B3 :
    ∀ p ∈ omittedB3TrivialPairs,
      ∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsTrivialKnot (gluedPDCode p.1 p.2 b) :=
  trivialList_ok omittedB3TrivialPairs (by decide)

/-- General low-crossing triviality theorem for every Type II pair with at most two crossings. -/
theorem all_typeII_le_two_isTrivial :
    ∀ L R : EndType, IsTypeII L R → L.crossingCount + R.crossingCount ≤ 2 →
      ∀ b : Fin (L.crossingCount + R.crossingCount) → Bool,
        IsTrivialKnot (gluedPDCode L R b) :=
  fun _ _ hII hle b ↦ glued_isTrivialKnot_of_le_two hle hII b

/-- `theoremTrivialPartI`, `theoremTrivialPartII`, and `omittedB3TrivialPairs` exhaust all
Type II pairs with `≤ 2` crossings up to left-right reversal. -/
theorem theorem_trivial_exhaustive (L R : EndType) :
    (IsTypeII L R ∧ L.crossingCount + R.crossingCount ≤ 2) ↔
      ((L, R) ∈ theoremTrivialPartI ++ theoremTrivialPartII ++ omittedB3TrivialPairs ∨
       (R, L) ∈ theoremTrivialPartI ++ theoremTrivialPartII ++ omittedB3TrivialPairs) := by
  rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff]
  have hall : ∀ a b : Fin 16,
      (hasColBool (endTypeEquivFin16.symm a) (endTypeEquivFin16.symm b) = false ∧
        (endTypeEquivFin16.symm a).crossingCount +
          (endTypeEquivFin16.symm b).crossingCount ≤ 2) ↔
        ((endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈
            theoremTrivialPartI ++ theoremTrivialPartII ++ omittedB3TrivialPairs ∨
          (endTypeEquivFin16.symm b, endTypeEquivFin16.symm a) ∈
            theoremTrivialPartI ++ theoremTrivialPartII ++ omittedB3TrivialPairs) := by
    decide
  have hres := hall (endTypeEquivFin16 L) (endTypeEquivFin16 R)
  rw [endTypeEquivFin16.symm_apply_apply, endTypeEquivFin16.symm_apply_apply] at hres
  simpa [Bool.not_eq_true] using hres

/-- Exhaustive accounting of all `86` Type II pairs with `≤ 2` crossings (`43` pairs up to
left-right symmetry). -/
theorem card_typeII_le_two_endPairs :
    (Finset.univ.filter fun p : EndType × EndType ↦
      IsTypeII p.1 p.2 ∧ p.1.crossingCount + p.2.crossingCount ≤ 2).card = 86 := by
  rw [card_filter_endType_prod _ (fun i j ↦
      let L := endTypeEquivFin16.symm i
      let R := endTypeEquivFin16.symm j
      !hasColBool L R && decide (L.crossingCount + R.crossingCount ≤ 2)) (fun L R ↦ by
        rw [endTypeEquivFin16.symm_apply_apply, endTypeEquivFin16.symm_apply_apply]
        simp [← hasColBool_eq_true_iff])]
  decide

/-! ### Examples (`A1C5`, `A1D1`, `C3D3`, `C4C1A`–`C4C1D`) and the remaining 25 pairs -/

/-- Diagram `A1C5` is Type I. -/
theorem example_a1c5 : IsTypeI .A1 .C5 :=
  lemma_samecolumn ⟨2, 2, by decide⟩

/-- Diagram `A1D1` is Type II and always yields the trivial knot. -/
theorem example_a1d1 :
    IsTypeII .A1 .D1 ∧ ∀ b : Fin 2 → Bool, IsTrivialKnot (gluedPDCode .A1 .D1 b) := by
  have hII : IsTypeII .A1 .D1 := by
    rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff]
    decide
  exact ⟨hII, fun b ↦ glued_isTrivialKnot_of_le_two (by decide) hII b⟩

/-- Diagram `C3D3` is Type I. -/
theorem example_c3d3 : IsTypeI .C3 .D3 :=
  lemma_samecolumn ⟨0, 0, by decide⟩

/-- First crossing case (`C4C1A`) of `C4C1`: both crossings positive (`![true, true]`). -/
def c4c1A : PDCode 2 := gluedPDCode .C4 .C1 ![true, true]

/-- Second crossing case (`C4C1B`) of `C4C1`: `![false, true]`. -/
def c4c1B : PDCode 2 := gluedPDCode .C4 .C1 ![false, true]

/-- Third crossing case (`C4C1C`) of `C4C1`: `![false, false]`. -/
def c4c1C : PDCode 2 := gluedPDCode .C4 .C1 ![false, false]

/-- Fourth crossing case (`C4C1D`) of `C4C1`: `![true, false]`. -/
def c4c1D : PDCode 2 := gluedPDCode .C4 .C1 ![true, false]

theorem c4c1A_def : c4c1A = gluedPDCode .C4 .C1 ![true, true] := by rw [c4c1A]
theorem c4c1B_def : c4c1B = gluedPDCode .C4 .C1 ![false, true] := by rw [c4c1B]
theorem c4c1C_def : c4c1C = gluedPDCode .C4 .C1 ![false, false] := by rw [c4c1C]
theorem c4c1D_def : c4c1D = gluedPDCode .C4 .C1 ![true, false] := by rw [c4c1D]

/-- All four crossing choices on `C4C1` yield the trivial knot. -/
theorem example_crosscases : ∀ b : Fin 2 → Bool, IsTrivialKnot (gluedPDCode .C4 .C1 b) := by
  intro b
  have hII : IsTypeII .C4 .C1 := by
    rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff]
    decide
  exact glued_isTrivialKnot_of_le_two (by decide) hII b

/-- Explicit conjunction for the four diagrams `C4C1A`, `C4C1B`, `C4C1C`, and `C4C1D`. -/
theorem example_crosscases_four :
    IsTrivialKnot c4c1A ∧ IsTrivialKnot c4c1B ∧ IsTrivialKnot c4c1C ∧ IsTrivialKnot c4c1D := by
  rw [c4c1A_def, c4c1B_def, c4c1C_def, c4c1D_def]
  exact ⟨example_crosscases _, example_crosscases _, example_crosscases _, example_crosscases _⟩

/-- The `25` remaining Type II pairs (up to left-right symmetry) with `≥ 3` crossings. -/
@[expose] def remaining25List : List (EndType × EndType) :=
  [ (.A1, .E1), (.A1, .E2), (.A2, .E1), (.A2, .E2),
    (.C1, .D3), (.C1, .E1), (.C1, .E2),
    (.C2, .D1), (.C2, .E1), (.C2, .E2),
    (.C3, .D2), (.C3, .E1), (.C3, .E2),
    (.C4, .D3), (.C4, .E1), (.C4, .E2),
    (.C5, .D1), (.C5, .E1), (.C5, .E2),
    (.C6, .D2), (.C6, .E1), (.C6, .E2),
    (.D1, .D2), (.D1, .D3), (.D2, .D3) ]

/-- Every pair in `remaining25List` is Type II with at least three crossings. -/
theorem remaining25_all_typeII_ge_three :
    ∀ p ∈ remaining25List, IsTypeII p.1 p.2 ∧ 3 ≤ p.1.crossingCount + p.2.crossingCount := by
  intro p hp
  have hall : remaining25List.all (fun q ↦
      !hasColBool q.1 q.2 && decide (3 ≤ q.1.crossingCount + q.2.crossingCount)) = true := by
    decide
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
  refine ⟨?_, of_decide_eq_true hp'.2⟩
  rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff]
  have hfalse : hasColBool p.1 p.2 = false := by simpa using hp'.1
  rw [hfalse]
  decide

/-- Every Type II pair with at least three crossings is in `remaining25List` or its horizontal
reverse. -/
theorem typeII_ge_three_exhaustive :
    ∀ L R : EndType, IsTypeII L R → 3 ≤ L.crossingCount + R.crossingCount →
      (L, R) ∈ remaining25List ∨ (R, L) ∈ remaining25List := by
  intro L R hII hge
  rw [isTypeII_iff_not_hasCommonColumn, ← hasColBool_eq_true_iff] at hII
  have hall : ∀ a b : Fin 16,
      hasColBool (endTypeEquivFin16.symm a) (endTypeEquivFin16.symm b) = false →
      3 ≤ (endTypeEquivFin16.symm a).crossingCount + (endTypeEquivFin16.symm b).crossingCount →
      (endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ remaining25List ∨
        (endTypeEquivFin16.symm b, endTypeEquivFin16.symm a) ∈ remaining25List := by
    decide
  have hres := hall (endTypeEquivFin16 L) (endTypeEquivFin16 R)
  rw [endTypeEquivFin16.symm_apply_apply, endTypeEquivFin16.symm_apply_apply] at hres
  exact hres (Bool.eq_false_iff.mpr hII) hge

/-- There are `50` ordered Type II pairs with `≥ 3` crossings (`25` pairs up to symmetry). -/
theorem card_typeII_ge_three_endPairs :
    (Finset.univ.filter fun p : EndType × EndType ↦
      IsTypeII p.1 p.2 ∧ 3 ≤ p.1.crossingCount + p.2.crossingCount).card = 50 := by
  rw [card_filter_endType_prod _ (fun i j ↦
      let L := endTypeEquivFin16.symm i
      let R := endTypeEquivFin16.symm j
      !hasColBool L R && decide (3 ≤ L.crossingCount + R.crossingCount)) (fun L R ↦ by
        rw [endTypeEquivFin16.symm_apply_apply, endTypeEquivFin16.symm_apply_apply]
        simp [← hasColBool_eq_true_iff])]
  decide

end Papers.arxiv_2409_02932
