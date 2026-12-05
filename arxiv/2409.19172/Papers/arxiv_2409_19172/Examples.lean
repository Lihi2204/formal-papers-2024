module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172, https://arxiv.org/abs/2409.19172.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19172.MainTheorem

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-!
# Running Example $\mathcal{E}_{18}$ and Intended-Domain Witnesses

Formalizes the running example $\mathcal{E}_{18} = \langle \{1, \dots, 18\}, \{a, b, c\} \rangle$
from `arXiv:2409.19172` (Section 4.1, `main.tex:240-254, 276-338, 396-407`), indexing state
$i \in \{1, \dots, 18\}$ by `⟨i - 1, _⟩ : Fin 18`:

- Verifies `excl(a) = {1}`, `dupl(a) = {6}`, `coll(a) = {1, 5}` (standardized), transitivity of
  `G = ⟨b, c⟩`, and the non-trivial blocks `{1, 5}` and `{1, 2, 3, 4, 5, 6}`.
- Verifies all stated edges in $\Gamma_1(\mathcal{E}_{18})$ (`1 →[a] 6`, `1 →[a²] 5`,
  `2 →[ac²] 5`, `1 →[ab³a] 3`) and proves the exact SCC partition
  `C_1^{[1]} = {1..6}`, `B_2 = {7..12}`, `B_3 = {13..18}` via an invariant coloring.
- Verifies the $\Gamma_2(\mathcal{E}_{18})$ cycle
  `C_1^{[1]} →[ab³aca] B_2 →[ab³acab] B_3 →[ab³acabb] C_1^{[1]}`, proving
  `IsStronglyConnectedLevel exampleE18.toFLTS 2`, `rystsovStopIndex exampleE18.toFLTS = 2`,
  and `IsCompletelyReachable exampleE18.toFLTS`.

Also provides a concrete 6-state non-completely-reachable standardized imprimitive almost-group
automaton `exampleImprimitive6` witnessing joint satisfiability of the hypotheses of Theorem 3,
Proposition 1, Corollary 1, Lemma 5, and Corollary 2 on a non-degenerate intended-domain object.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2409_19172

section BlockHelper

/-- If every generator `s ∈ S` preserves the fibers of a map `f : Q → ι` (i.e., `f x = f y →
f (s x) = f (s y)`), then every fiber `f ⁻¹' {i}` is a block of `Subgroup.closure S`. -/
private theorem isBlock_fiber_of_generators {Q ι : Type*} [Finite Q]
    {S : Set (Equiv.Perm Q)} {f : Q → ι}
    (hgen : ∀ s ∈ S, ∀ x y : Q, f x = f y → f (s x) = f (s y)) (i : ι) :
    MulAction.IsBlock (Subgroup.closure S) (f ⁻¹' {i}) := by
  let H : Subgroup (Equiv.Perm Q) :=
    { carrier := {g : Equiv.Perm Q | ∀ x y : Q, f x = f y → f (g x) = f (g y)}
      one_mem' := fun _ _ h ↦ h
      mul_mem' := fun {g₁ g₂} h₁ h₂ x y hxy ↦ h₁ _ _ (h₂ x y hxy)
      inv_mem' := by
        intro g hg x y hxy
        have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
        have hpos : 0 < orderOf g := hfin.orderOf_pos
        have hpow : ∀ n : ℕ, ∀ u v : Q, f u = f v → f ((g ^ n) u) = f ((g ^ n) v) := by
          intro n
          induction n with
          | zero => intro _ _ h; exact h
          | succ n ih =>
            intro u v huv
            rw [pow_succ']
            exact hg _ _ (ih u v huv)
        have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
          refine (eq_inv_of_mul_eq_one_left ?_).symm
          rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [hinv]
        exact hpow (orderOf g - 1) x y hxy }
  have hle : Subgroup.closure S ≤ H := by
    rw [Subgroup.closure_le]
    exact hgen
  rw [MulAction.isBlock_iff_smul_eq_of_mem]
  intro g a ha hga
  have hgH : ∀ x y : Q, f x = f y → f ((g : Equiv.Perm Q) x) = f ((g : Equiv.Perm Q) y) := hle g.2
  have hgiH :
      ∀ x y : Q, f x = f y → f (((g⁻¹ : Subgroup.closure S) : Equiv.Perm Q) x) =
        f (((g⁻¹ : Subgroup.closure S) : Equiv.Perm Q) y) := hle g⁻¹.2
  ext x
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_singleton_iff] at ha hga ⊢
  constructor
  · intro hx
    have h1 := hgH ((g⁻¹ : Subgroup.closure S) • x) a (hx.trans ha.symm)
    change f (g • (g⁻¹ • x)) = f (g • a) at h1
    rw [smul_inv_smul] at h1
    exact h1.trans hga
  · intro hx
    have h1 := hgiH x (g • a) (hx.trans hga.symm)
    change f (g⁻¹ • x) = f (g⁻¹ • (g • a)) at h1
    rw [inv_smul_smul] at h1
    exact h1.trans ha

end BlockHelper

section ExampleE18

/-- Underlying function of permutation `b` in `E₁₈` (`main.tex:244`), 0-indexed (`i - 1`). -/
def e18BFun (x : Fin 18) : Fin 18 :=
  match x.val with
  | 0 => 10
  | 10 => 12
  | 12 => 4
  | 4 => 6
  | 6 => 16
  | 16 => 0
  | 1 => 9
  | 9 => 13
  | 13 => 3
  | 3 => 7
  | 7 => 15
  | 15 => 1
  | 2 => 11
  | 11 => 14
  | 14 => 5
  | 5 => 8
  | 8 => 17
  | 17 => 2
  | _ => x

/-- Inverse of `e18BFun`. -/
def e18BInvFun (x : Fin 18) : Fin 18 :=
  match x.val with
  | 10 => 0
  | 12 => 10
  | 4 => 12
  | 6 => 4
  | 16 => 6
  | 0 => 16
  | 9 => 1
  | 13 => 9
  | 3 => 13
  | 7 => 3
  | 15 => 7
  | 1 => 15
  | 11 => 2
  | 14 => 11
  | 5 => 14
  | 8 => 5
  | 17 => 8
  | 2 => 17
  | _ => x

/-- Permutation `b = (1,11,13,5,7,17)(2,10,14,4,8,16)(3,12,15,6,9,18)` of `E₁₈`. -/
def e18B : Equiv.Perm (Fin 18) where
  toFun := e18BFun
  invFun := e18BInvFun
  left_inv := by decide
  right_inv := by decide

/-- Underlying function of permutation `c` in `E₁₈` (`main.tex:245`), 0-indexed. -/
def e18CFun (x : Fin 18) : Fin 18 :=
  match x.val with
  | 0 => 2
  | 2 => 1
  | 1 => 0
  | 3 => 4
  | 4 => 5
  | 5 => 3
  | 6 => 12
  | 12 => 6
  | 7 => 15
  | 15 => 7
  | 8 => 14
  | 14 => 8
  | 9 => 13
  | 13 => 9
  | 10 => 16
  | 16 => 10
  | 11 => 17
  | 17 => 11
  | _ => x

/-- Inverse of `e18CFun`. -/
def e18CInvFun (x : Fin 18) : Fin 18 :=
  match x.val with
  | 2 => 0
  | 1 => 2
  | 0 => 1
  | 4 => 3
  | 5 => 4
  | 3 => 5
  | 12 => 6
  | 6 => 12
  | 15 => 7
  | 7 => 15
  | 14 => 8
  | 8 => 14
  | 13 => 9
  | 9 => 13
  | 16 => 10
  | 10 => 16
  | 17 => 11
  | 11 => 17
  | _ => x

/-- Permutation `c = (1,3,2)(4,5,6)(7,13)(8,16)(9,15)(10,14)(11,17)(12,18)` of `E₁₈`. -/
def e18C : Equiv.Perm (Fin 18) where
  toFun := e18CFun
  invFun := e18CInvFun
  left_inv := by decide
  right_inv := by decide

/-- Defect-1 transformation `a` of `E₁₈` (`main.tex:249`): `1 ↦ 6, 2 ↦ 8, 5 ↦ 6, 6 ↦ 5, 8 ↦ 2`
(0-indexed: `0 ↦ 5, 1 ↦ 7, 4 ↦ 5, 5 ↦ 4, 7 ↦ 1`), fixing all other states. -/
def e18AFun (x : Fin 18) : Fin 18 :=
  match x.val with
  | 0 => 5
  | 1 => 7
  | 4 => 5
  | 5 => 4
  | 7 => 1
  | _ => x

private theorem e18AFun_compl_range : (Set.range e18AFun)ᶜ = ({0} : Set (Fin 18)) := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff]
  revert y
  decide

private theorem e18AFun_defect_one : (Set.range e18AFun)ᶜ.ncard = 1 := by
  rw [e18AFun_compl_range, Set.ncard_singleton]

/-- The running example automaton `E₁₈ = ⟨{1..18}, {a, b, c}⟩` (`main.tex:242-253`), with
permutation alphabet `Bool` (`false = b`, `true = c`). -/
def exampleE18 : AlmostPermAutomaton (Fin 18) Bool where
  permLetter
    | false => e18B
    | true => e18C
  defectLetter := e18AFun
  defect_eq_one := e18AFun_defect_one

private abbrev e18a : Option Bool := none
private abbrev e18b : Option Bool := some false
private abbrev e18c : Option Bool := some true

/-- Computable single-step transition of `E₁₈`, matching `exampleE18.toFLTS.tr`. -/
private def e18Step (q : Fin 18) : Option Bool → Fin 18
  | none => e18AFun q
  | some false => e18BFun q
  | some true => e18CFun q

/-- Computable word evaluation of `E₁₈`, matching `wordAct exampleE18.toFLTS`. -/
private def e18Word (w : List (Option Bool)) (q : Fin 18) : Fin 18 :=
  w.foldl e18Step q

private theorem wordAct_exampleE18_eq (w : List (Option Bool)) (q : Fin 18) :
    wordAct exampleE18.toFLTS w q = e18Word w q := by
  induction w generalizing q with
  | nil => exact wordAct_nil _ _
  | cons x w ih =>
    rw [wordAct_cons, ih]
    cases x with
    | none => simp [e18Word, e18Step, exampleE18]
    | some b =>
      cases b <;> simp [e18Word, e18Step, exampleE18, e18B, e18C]

theorem exampleE18_exclState : exampleE18.exclState = 0 := by
  have h1 := exampleE18.compl_range_defectLetter
  change (Set.range e18AFun)ᶜ = _ at h1
  rw [e18AFun_compl_range] at h1
  exact (Set.singleton_eq_singleton_iff.mp h1).symm

theorem exampleE18_duplState : exampleE18.duplState = 5 := by
  have h1 := exampleE18.duplSet_defectLetter
  have hmem : (5 : Fin 18) ∈ duplSet exampleE18.toFLTS [none] := by
    rw [mem_duplSet_iff]
    refine ⟨0, 4, by decide, ?_, ?_⟩
    · rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none]; rfl
    · rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none]; rfl
  rw [h1, Set.mem_singleton_iff] at hmem
  exact hmem.symm

theorem exampleE18_isStandardized : exampleE18.IsStandardized := by
  rw [exampleE18.isStandardized_iff, exampleE18_exclState, exampleE18_duplState]
  rfl

theorem exampleE18_collSet : collSet exampleE18.toFLTS [none] = ({0, 4} : Set (Fin 18)) := by
  ext p
  rw [mem_collSet_iff]
  simp only [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  change (∃ p', p' ≠ p ∧ e18AFun p' = e18AFun p) ↔ p = 0 ∨ p = 4
  revert p
  decide

/-- The group `G = ⟨b, c⟩` of `E₁₈` is transitive on `Fin 18` (`main.tex:251`). -/
theorem exampleE18_isAlmostGroup : exampleE18.IsAlmostGroup := by
  rw [exampleE18.isAlmostGroup_iff]
  have hb : e18B ∈ exampleE18.permGroup := exampleE18.permLetter_mem_permGroup false
  have hc : e18C ∈ exampleE18.permGroup := exampleE18.permLetter_mem_permGroup true
  let gb : exampleE18.permGroup := ⟨e18B, hb⟩
  let gc : exampleE18.permGroup := ⟨e18C, hc⟩
  have hact : ∀ (i j : ℕ) (x : Fin 18),
      (gb ^ i * gc ^ j) • x = e18BFun^[i] (e18CFun^[j] x) := by
    intro i j x
    have hpow : ∀ (g : exampleE18.permGroup) (f : Fin 18 → Fin 18),
        (∀ y, g • y = f y) → ∀ n y, (g ^ n) • y = f^[n] y := by
      intro g f hgf n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        rw [pow_succ', mul_smul, ih, hgf, Function.iterate_succ_apply']
    rw [mul_smul, hpow gc e18CFun (fun _ ↦ rfl) j x, hpow gb e18BFun (fun _ ↦ rfl) i]
  have horb0 : ∀ q : Fin 18, ∃ g : exampleE18.permGroup, g • (0 : Fin 18) = q := by
    intro q
    have hex : ∃ i : Fin 6, ∃ j : Fin 3, e18BFun^[i.val] (e18CFun^[j.val] 0) = q := by
      revert q; decide
    obtain ⟨i, j, hij⟩ := hex
    exact ⟨gb ^ i.val * gc ^ j.val, (hact i.val j.val 0).trans hij⟩
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨gp, hgp⟩ := horb0 p
  obtain ⟨gq, hgq⟩ := horb0 q
  refine ⟨gq * gp⁻¹, ?_⟩
  rw [mul_smul, ← hgp, inv_smul_smul, hgq]

/-- Block index `q ↦ q / 6` partitioning `{1..18}` into `{1..6}`, `{7..12}`, `{13..18}`. -/
private def e18Block6 (q : Fin 18) : Fin 3 :=
  ⟨q.val / 6, by omega⟩

/-- Pair index partitioning `{1..18}` into the 9 blocks of size 2 containing `{1, 5}`. -/
private def e18Pair9 (x : Fin 18) : Fin 9 :=
  match x.val with
  | 0 | 4 => 0
  | 1 | 3 => 1
  | 2 | 5 => 2
  | 6 | 10 => 3
  | 7 | 9 => 4
  | 8 | 11 => 5
  | 12 | 16 => 6
  | 13 | 15 => 7
  | _ => 8

/-- Pair color in `ZMod 3` inside each 6-block (`{1,5} ↦ 0`, `{3,6} ↦ 1`, `{2,4} ↦ 2`, etc.),
whose difference is preserved by `b` and `c` on pairs within the same 6-block. -/
private def e18Color3 (x : Fin 18) : ZMod 3 :=
  match x.val with
  | 0 | 4 | 6 | 10 | 12 | 16 => 0
  | 2 | 5 | 8 | 11 | 14 | 17 => 1
  | _ => 2

/-- The set `{1, 5}` (0-indexed `{0, 4}`) is a non-trivial block of `E₁₈` (`main.tex:252`). -/
theorem exampleE18_isNonTrivialBlock_pair :
    IsNonTrivialBlock exampleE18.permGroup ({0, 4} : Set (Fin 18)) := by
  have hfib : ({0, 4} : Set (Fin 18)) = e18Pair9 ⁻¹' {0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
    revert x; decide
  have hblk : MulAction.IsBlock exampleE18.permGroup ({0, 4} : Set (Fin 18)) := by
    rw [hfib, exampleE18.permGroup_eq_closure]
    refine isBlock_fiber_of_generators ?_ 0
    rintro _ ⟨b, rfl⟩ x y hxy
    cases b <;> revert x y hxy <;> decide
  rw [isNonTrivialBlock_iff]
  refine ⟨⟨0, Or.inl rfl⟩, hblk, ?_, ?_⟩
  · intro hsub
    have h04 : (0 : Fin 18) = 4 := hsub (Or.inl rfl) (Or.inr rfl)
    exact absurd h04 (by decide)
  · intro huniv
    have : (1 : Fin 18) ∈ ({0, 4} : Set (Fin 18)) := huniv ▸ Set.mem_univ _
    exact absurd this (by decide)

/-- The set `B₁ = {1..6}` (0-indexed `{0..5}`) is a non-trivial block of `E₁₈` (`main.tex:252`). -/
def e18B1 : Set (Fin 18) := e18Block6 ⁻¹' {0}

/-- The set `B₂ = {7..12}` (0-indexed `{6..11}`) in `E₁₈` (`main.tex:399`). -/
def e18B2 : Set (Fin 18) := e18Block6 ⁻¹' {1}

/-- The set `B₃ = {13..18}` (0-indexed `{12..17}`) in `E₁₈` (`main.tex:399`). -/
def e18B3 : Set (Fin 18) := e18Block6 ⁻¹' {2}

theorem exampleE18_isNonTrivialBlock_B1 :
    IsNonTrivialBlock exampleE18.permGroup e18B1 := by
  have hblk : MulAction.IsBlock exampleE18.permGroup e18B1 := by
    rw [e18B1, exampleE18.permGroup_eq_closure]
    refine isBlock_fiber_of_generators ?_ 0
    rintro _ ⟨b, rfl⟩ x y hxy
    cases b <;> revert x y hxy <;> decide
  rw [isNonTrivialBlock_iff]
  refine ⟨⟨0, by simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff]; decide⟩, hblk, ?_, ?_⟩
  · intro hsub
    have h01 : (0 : Fin 18) = 1 :=
      hsub (by simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff]; decide)
        (by simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff]; decide)
    exact absurd h01 (by decide)
  · intro huniv
    have : (6 : Fin 18) ∈ e18B1 := huniv ▸ Set.mem_univ _
    simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff] at this
    exact absurd this (by decide)

/-- Helper computing `exclSet` and `duplSet` of an explicit word in `exampleE18` via `e18Word`. -/
private theorem e18_word_excl_dupl (w : List (Option Bool)) (E D : Finset (Fin 18))
    (hE : ∀ q : Fin 18, (∀ p : Fin 18, e18Word w p ≠ q) ↔ q ∈ E)
    (hD : ∀ q : Fin 18,
      (∃ p₁ p₂ : Fin 18, p₁ ≠ p₂ ∧ e18Word w p₁ = q ∧ e18Word w p₂ = q) ↔ q ∈ D) :
    exclSet exampleE18.toFLTS w = (E : Set (Fin 18)) ∧
    duplSet exampleE18.toFLTS w = (D : Set (Fin 18)) ∧
    defect exampleE18.toFLTS w = E.card := by
  have hex : exclSet exampleE18.toFLTS w = (E : Set (Fin 18)) := by
    ext q
    rw [mem_exclSet_iff]
    simp only [wordAct_exampleE18_eq]
    exact hE q
  have hdu : duplSet exampleE18.toFLTS w = (D : Set (Fin 18)) := by
    ext q
    rw [mem_duplSet_iff]
    simp only [wordAct_exampleE18_eq]
    exact hD q
  refine ⟨hex, hdu, ?_⟩
  rw [defect_eq_ncard, hex, Set.ncard_coe_finset]

/-- Verified initial edges in `Γ₁(E₁₈)` (`main.tex:253`, Figure 1): `1 →[a] 6`, `1 →[a²] 5`,
`2 →[ac²] 5`, and `1 →[ab³a] 3` (0-indexed: `0 → 5`, `0 → 4`, `1 → 4`, `0 → 2`). -/
theorem exampleE18_gamma1_edges :
    rystsovAdj exampleE18.toFLTS 1 {0} {5} ∧
    rystsovAdj exampleE18.toFLTS 1 {0} {4} ∧
    rystsovAdj exampleE18.toFLTS 1 {1} {4} ∧
    rystsovAdj exampleE18.toFLTS 1 {0} {2} := by
  have h1 := e18_word_excl_dupl [e18a] {0} {5} (by decide) (by decide)
  have h2 := e18_word_excl_dupl [e18a, e18a] {0} {4} (by decide) (by decide)
  have h3 := e18_word_excl_dupl [e18a, e18c, e18c] {1} {4} (by decide) (by decide)
  have h4 := e18_word_excl_dupl [e18a, e18b, e18b, e18b, e18a] {0} {2} (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rystsovAdj_one_singleton_iff]
    exact ⟨[e18a], h1.2.2, by simpa using h1.1, by simpa using h1.2.1⟩
  · rw [rystsovAdj_one_singleton_iff]
    exact ⟨[e18a, e18a], h2.2.2, by simpa using h2.1, by simpa using h2.2.1⟩
  · rw [rystsovAdj_one_singleton_iff]
    exact ⟨[e18a, e18c, e18c], h3.2.2, by simpa using h3.1, by simpa using h3.2.1⟩
  · rw [rystsovAdj_one_singleton_iff]
    exact ⟨[e18a, e18b, e18b, e18b, e18a], h4.2.2, by simpa using h4.1, by simpa using h4.2.1⟩

/-- Every defect-1 word of `E₁₈` has its excluded and duplicated states in the same 6-block
with `e18Color3 d - e18Color3 e ∈ {0, 1}`. -/
private theorem exampleE18_defect_one_same_block :
    ∀ (w : List (Option Bool)) (e d : Fin 18),
      exclSet exampleE18.toFLTS w = {e} → duplSet exampleE18.toFLTS w = {d} →
      e18Block6 e = e18Block6 d ∧
        (e18Color3 d - e18Color3 e = 0 ∨ e18Color3 d - e18Color3 e = 1) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro e _ hex _
    have : e ∈ exclSet exampleE18.toFLTS [] := by rw [hex]; exact Set.mem_singleton e
    exact ((mem_exclSet_iff _ _ _).mp this e (wordAct_nil _ _)).elim
  | append_singleton w x ih =>
    intro e d hex hdu
    cases x with
    | some b =>
      let σ : Equiv.Perm (Fin 18) := exampleE18.permLetter b
      have hfun : wordAct exampleE18.toFLTS [some b] = σ := by
        funext q; rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_some]
      have hbij : Function.Bijective (wordAct exampleE18.toFLTS [some b]) := by
        rw [hfun]; exact σ.bijective
      have hex' : exclSet exampleE18.toFLTS w = {σ.symm e} := by
        rw [exclSet_append_of_bijective exampleE18.toFLTS w [some b] hbij, hfun] at hex
        ext q
        constructor
        · intro hq
          have : σ q ∈ ({e} : Set (Fin 18)) := hex ▸ ⟨q, hq, rfl⟩
          rw [Set.mem_singleton_iff] at this ⊢
          exact (σ.eq_symm_apply).mpr this
        · rintro rfl
          have : e ∈ σ '' exclSet exampleE18.toFLTS w := hex.symm ▸ Set.mem_singleton e
          obtain ⟨q, hq, hqe⟩ := this
          have hqq : q = σ.symm e := (σ.eq_symm_apply).mpr hqe
          exact hqq ▸ hq
      have hdu' : duplSet exampleE18.toFLTS w = {σ.symm d} := by
        rw [duplSet_append_of_bijective exampleE18.toFLTS w [some b] hbij, hfun] at hdu
        ext q
        constructor
        · intro hq
          have : σ q ∈ ({d} : Set (Fin 18)) := hdu ▸ ⟨q, hq, rfl⟩
          rw [Set.mem_singleton_iff] at this ⊢
          exact (σ.eq_symm_apply).mpr this
        · rintro rfl
          have : d ∈ σ '' duplSet exampleE18.toFLTS w := hdu.symm ▸ Set.mem_singleton d
          obtain ⟨q, hq, hqd⟩ := this
          have hqq : q = σ.symm d := (σ.eq_symm_apply).mpr hqd
          exact hqq ▸ hq
      obtain ⟨hblk, hcol⟩ := ih (σ.symm e) (σ.symm d) hex' hdu'
      have hpres : ∀ (b : Bool) (x y : Fin 18),
          e18Block6 x = e18Block6 y →
          (e18Color3 y - e18Color3 x = 0 ∨ e18Color3 y - e18Color3 x = 1) →
          e18Block6 (exampleE18.permLetter b x) = e18Block6 (exampleE18.permLetter b y) ∧
          (e18Color3 (exampleE18.permLetter b y) - e18Color3 (exampleE18.permLetter b x) = 0 ∨
           e18Color3 (exampleE18.permLetter b y) - e18Color3 (exampleE18.permLetter b x) = 1) := by
        decide
      have hres := hpres b (σ.symm e) (σ.symm d) hblk hcol
      simpa [σ] using hres
    | none =>
      have he0 : e = 0 := by
        have h0in : (0 : Fin 18) ∈ exclSet exampleE18.toFLTS (w ++ [none]) :=
          exampleE18_exclState ▸ exampleE18.exclSet_concat_defectLetter_mem w
        rw [hex, Set.mem_singleton_iff] at h0in
        exact h0in.symm
      subst he0
      have hdef_wa : defect exampleE18.toFLTS (w ++ [none]) = 1 := by
        rw [defect_eq_ncard, hex, Set.ncard_singleton]
      have hdef_w_le : defect exampleE18.toFLTS w ≤ 1 := by
        have := defect_le_defect_append exampleE18.toFLTS w [none]
        omega
      rcases Nat.eq_zero_or_pos (defect exampleE18.toFLTS w) with h0 | hpos
      · have hbij := (defect_eq_zero_iff_bijective exampleE18.toFLTS w).mp h0
        have hdu_eq : duplSet exampleE18.toFLTS (w ++ [none]) = {5} := by
          rw [duplSet_append_of_bijective_left exampleE18.toFLTS w [none] hbij,
            exampleE18.duplSet_defectLetter, exampleE18_duplState]
        rw [hdu_eq] at hdu
        have hd5 : d = 5 := (Set.singleton_eq_singleton_iff.mp hdu).symm
        subst hd5
        decide
      · have hdef_w : defect exampleE18.toFLTS w = 1 := by omega
        obtain ⟨e', d', _, hex', hdu', _⟩ := defect_one_word_structure exampleE18.toFLTS hdef_w
        obtain ⟨hblk', hcol'⟩ := ih e' d' hex' hdu'
        have he'_04 : e' = 0 ∨ e' = 4 := by
          by_contra hnot
          have hex_ae' : e18AFun e' ∈ exclSet exampleE18.toFLTS (w ++ [none]) := by
            rw [mem_exclSet_iff]
            intro p hp
            rw [wordAct_concat, AlmostPermAutomaton.toFLTS_tr_none] at hp
            have huniq : ∀ x y : Fin 18, x ≠ 0 → x ≠ 4 → e18AFun y = e18AFun x → y = x := by
              decide
            have hpe' : wordAct exampleE18.toFLTS w p = e' :=
              huniq e' _ (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h)) hp
            have : e' ∈ exclSet exampleE18.toFLTS w := by rw [hex']; exact Set.mem_singleton e'
            exact (mem_exclSet_iff _ _ _).mp this p hpe'
          rw [hex, Set.mem_singleton_iff] at hex_ae'
          exact exampleE18.exclState_notMem_range ⟨e', hex_ae'.trans exampleE18_exclState.symm⟩
        have hd_eq : d = e18AFun d' := by
          have hmem : e18AFun d' ∈ duplSet exampleE18.toFLTS (w ++ [none]) := by
            have hsub := duplSet_image_subset_duplSet_append exampleE18.toFLTS w [none]
            exact hsub ⟨d', by rw [hdu']; exact Set.mem_singleton d',
              by rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none]; rfl⟩
          rw [hdu, Set.mem_singleton_iff] at hmem
          exact hmem.symm
        rw [hd_eq]
        have hstep : ∀ e' d' : Fin 18, (e' = 0 ∨ e' = 4) → e18Block6 e' = e18Block6 d' →
            (e18Color3 d' - e18Color3 e' = 0 ∨ e18Color3 d' - e18Color3 e' = 1) →
            e18Block6 0 = e18Block6 (e18AFun d') ∧
            (e18Color3 (e18AFun d') - e18Color3 0 = 0 ∨
             e18Color3 (e18AFun d') - e18Color3 0 = 1) := by
          decide
        exact hstep e' d' he'_04 hblk' hcol'

/-- Exact SCCs of `Γ₁(E₁₈)` (`main.tex:399`): `C_1^{[1]} = B₁ = {1..6}`, `B₂ = {7..12}`,
`B₃ = {13..18}`. -/
theorem exampleE18_rystsovComp_one :
    rystsovComp exampleE18.toFLTS 1 0 = e18B1 ∧
    rystsovComp exampleE18.toFLTS 1 6 = e18B2 ∧
    rystsovComp exampleE18.toFLTS 1 12 = e18B3 := by
  have hG := exampleE18_isAlmostGroup
  have haut := (exampleE18.rystsov_equivariance_invariants hG 0).2.1
  have ⟨h05, h04, _, h02⟩ := exampleE18_gamma1_edges
  let gc : exampleE18.permGroup := ⟨e18C, exampleE18.permLetter_mem_permGroup true⟩
  let gb : exampleE18.permGroup := ⟨e18B, exampleE18.permLetter_mem_permGroup false⟩
  have h21 : rystsovAdj exampleE18.toFLTS 1 {2} {1} := by
    have := haut gc {0} {2} h02
    simpa [gc, Set.smul_set_singleton, e18C, e18CFun] using this
  have h10 : rystsovAdj exampleE18.toFLTS 1 {1} {0} := by
    have := haut gc {2} {1} h21
    simpa [gc, Set.smul_set_singleton, e18C, e18CFun] using this
  have h23 : rystsovAdj exampleE18.toFLTS 1 {2} {3} := by
    have := haut gc {0} {5} h05
    simpa [gc, Set.smul_set_singleton, e18C, e18CFun] using this
  have h34 : rystsovAdj exampleE18.toFLTS 1 {3} {4} := by
    have := haut (gb ^ 3) {1} {0} h10
    have hgb3 : ∀ x : Fin 18, (gb ^ 3) • x = e18B (e18B (e18B x)) := fun _ ↦ rfl
    simpa [Set.smul_set_singleton, hgb3, e18B, e18BFun] using this
  have h40 : rystsovAdj exampleE18.toFLTS 1 {4} {0} := by
    have := haut (gb ^ 3) {0} {4} h04
    have hgb3 : ∀ x : Fin 18, (gb ^ 3) • x = e18B (e18B (e18B x)) := fun _ ↦ rfl
    simpa [Set.smul_set_singleton, hgb3, e18B, e18BFun] using this
  have h53 : rystsovAdj exampleE18.toFLTS 1 {5} {3} := by
    have := haut (gb ^ 3) {2} {1} h21
    have hgb3 : ∀ x : Fin 18, (gb ^ 3) • x = e18B (e18B (e18B x)) := fun _ ↦ rfl
    simpa [Set.smul_set_singleton, hgb3, e18B, e18BFun] using this
  have hB1_sub : e18B1 ⊆ rystsovComp exampleE18.toFLTS 1 0 := by
    intro q hq
    rw [mem_rystsovComp_succ_iff, rystsovComp_zero, rystsovComp_zero]
    have hq_blk : e18Block6 q = 0 := hq
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
      have hdec : ∀ x : Fin 18, e18Block6 x = 0 →
          x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
      exact hdec q hq_blk
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · exact ⟨(Relation.ReflTransGen.single h02).tail h21, Relation.ReflTransGen.single h10⟩
    · exact ⟨Relation.ReflTransGen.single h02, (Relation.ReflTransGen.single h21).tail h10⟩
    · exact ⟨(Relation.ReflTransGen.single h02).tail h23,
        (Relation.ReflTransGen.single h34).tail h40⟩
    · exact ⟨Relation.ReflTransGen.single h04, Relation.ReflTransGen.single h40⟩
    · exact ⟨Relation.ReflTransGen.single h05,
        ((Relation.ReflTransGen.single h53).tail h34).tail h40⟩
  have hC0_sub : rystsovComp exampleE18.toFLTS 1 0 ⊆ e18B1 := by
    intro q hq
    rw [mem_rystsovComp_succ_iff, rystsovComp_zero, rystsovComp_zero] at hq
    have hpres : ∀ C D : Set (Fin 18), Relation.ReflTransGen (rystsovAdj exampleE18.toFLTS 1) C D →
        ∀ x y : Fin 18, C = {x} → D = {y} → e18Block6 x = e18Block6 y := by
      intro C D hCD
      induction hCD with
      | refl =>
        intro x y hx hy
        rw [hx] at hy
        rw [Set.singleton_eq_singleton_iff.mp hy]
      | tail _ hstep ih =>
        rename_i M N
        intro x y hx hy
        have hM := rystsovAdj_mem_left hstep
        rw [rystsovVerts_one] at hM
        obtain ⟨m, hm⟩ := hM
        rw [← hm, hy, rystsovAdj_one_singleton_iff] at hstep
        obtain ⟨w, _, hexw, hduw⟩ := hstep
        exact (ih x m hx hm.symm).trans (exampleE18_defect_one_same_block w m y hexw hduw).1
    have h0q := hpres {0} {q} hq.1 0 q rfl rfl
    exact h0q.symm
  have hC0 : rystsovComp exampleE18.toFLTS 1 0 = e18B1 := Set.Subset.antisymm hC0_sub hB1_sub
  have hgb_ord : gb ^ 6 = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro y
    change e18BFun (e18BFun (e18BFun (e18BFun (e18BFun (e18BFun y))))) = y
    revert y; decide
  have hC6 : rystsovComp exampleE18.toFLTS 1 6 = e18B2 := by
    have heqv := (exampleE18.rystsov_equivariance_invariants hG 1).2.2.2 (gb ^ 4) 0
    have hgb4 : (gb ^ 4) • (0 : Fin 18) = 6 := by
      change e18BFun (e18BFun (e18BFun (e18BFun 0))) = 6; decide
    rw [hgb4, hC0] at heqv
    rw [heqv]
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, e18B1, e18B2, Set.mem_preimage,
      Set.mem_singleton_iff]
    have hinv : (gb ^ 4)⁻¹ = gb ^ 2 := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_add]; exact hgb_ord
    rw [hinv]
    change e18Block6 (e18BFun (e18BFun x)) = 0 ↔ e18Block6 x = 1
    revert x; decide
  have hC12 : rystsovComp exampleE18.toFLTS 1 12 = e18B3 := by
    have heqv := (exampleE18.rystsov_equivariance_invariants hG 1).2.2.2 (gb ^ 2) 0
    have hgb2 : (gb ^ 2) • (0 : Fin 18) = 12 := by
      change e18BFun (e18BFun 0) = 12; decide
    rw [hgb2, hC0] at heqv
    rw [heqv]
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, e18B1, e18B3, Set.mem_preimage,
      Set.mem_singleton_iff]
    have hinv : (gb ^ 2)⁻¹ = gb ^ 4 := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_add]; exact hgb_ord
    rw [hinv]
    change e18Block6 (e18BFun (e18BFun (e18BFun (e18BFun x)))) = 0 ↔ e18Block6 x = 2
    revert x; decide
  exact ⟨hC0, hC6, hC12⟩

/-- **Example $\mathcal{E}_{18}$ Complete Reachability** (`main.tex:396-407`):
$\Gamma_1(\mathcal{E}_{18})$ is not strongly connected, $\Gamma_2(\mathcal{E}_{18})$ has the cycle
`B₁ →[ab³aca] B₂ →[ab³acab] B₃ →[ab³acabb] B₁` and is strongly connected, so
`rystsovStopIndex exampleE18.toFLTS = 2` and `exampleE18` is completely reachable. -/
theorem exampleE18_completelyReachable :
    ¬ IsStronglyConnectedLevel exampleE18.toFLTS 1 ∧
    IsStronglyConnectedLevel exampleE18.toFLTS 2 ∧
    rystsovStopIndex exampleE18.toFLTS = 2 ∧
    IsCompletelyReachable exampleE18.toFLTS := by
  have hG := exampleE18_isAlmostGroup
  have ⟨hC0, hC6, hC12⟩ := exampleE18_rystsovComp_one
  have hnsc1 : ¬ IsStronglyConnectedLevel exampleE18.toFLTS 1 := by
    rw [isStronglyConnectedLevel_iff_comp_eq_univ exampleE18.toFLTS 0 0, hC0]
    intro huniv
    have : (6 : Fin 18) ∈ e18B1 := huniv ▸ Set.mem_univ _
    simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  let w : List (Option Bool) := [e18a, e18b, e18b, e18b, e18a, e18c, e18a]
  have hw := e18_word_excl_dupl w {0, 2} {5, 7} (by decide) (by decide)
  have hwb := e18_word_excl_dupl (w ++ [e18b]) {10, 11} {8, 15} (by decide) (by decide)
  have hwbb := e18_word_excl_dupl (w ++ [e18b, e18b]) {12, 14} {1, 17} (by decide) (by decide)
  have hB1_mem : e18B1 ∈ rystsovVerts exampleE18.toFLTS 2 :=
    hC0 ▸ rystsovComp_mem_verts exampleE18.toFLTS 1 0
  have hB2_mem : e18B2 ∈ rystsovVerts exampleE18.toFLTS 2 :=
    hC6 ▸ rystsovComp_mem_verts exampleE18.toFLTS 1 6
  have hB3_mem : e18B3 ∈ rystsovVerts exampleE18.toFLTS 2 :=
    hC12 ▸ rystsovComp_mem_verts exampleE18.toFLTS 1 12
  have h12 : rystsovAdj exampleE18.toFLTS 2 e18B1 e18B2 := by
    rw [exampleE18.rystsovAdj_iff_rystsovNewEdge hG (by omega), rystsovNewEdge_iff]
    refine ⟨hB1_mem, hB2_mem, ?_, w, hw.2.2, ?_,
      ⟨7, ?_, by simp only [e18B2, Set.mem_preimage, Set.mem_singleton_iff]; decide⟩⟩
    · intro h
      have h0_1 : (0 : Fin 18) ∈ e18B1 := by
        simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff]; decide
      have h0 : (0 : Fin 18) ∈ e18B2 := h ▸ h0_1
      simp only [e18B2, Set.mem_preimage, Set.mem_singleton_iff] at h0
      exact absurd h0 (by decide)
    · rw [hw.1]
      intro x hx
      simp only [Finset.mem_coe, e18B1, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      revert x hx; decide
    · rw [hw.2.1]; decide
  have h23 : rystsovAdj exampleE18.toFLTS 2 e18B2 e18B3 := by
    rw [exampleE18.rystsovAdj_iff_rystsovNewEdge hG (by omega), rystsovNewEdge_iff]
    refine ⟨hB2_mem, hB3_mem, ?_, w ++ [e18b], hwb.2.2, ?_,
      ⟨15, ?_, by simp only [e18B3, Set.mem_preimage, Set.mem_singleton_iff]; decide⟩⟩
    · intro h
      have h6_2 : (6 : Fin 18) ∈ e18B2 := by
        simp only [e18B2, Set.mem_preimage, Set.mem_singleton_iff]; decide
      have h6 : (6 : Fin 18) ∈ e18B3 := h ▸ h6_2
      simp only [e18B3, Set.mem_preimage, Set.mem_singleton_iff] at h6
      exact absurd h6 (by decide)
    · rw [hwb.1]
      intro x hx
      simp only [Finset.mem_coe, e18B2, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      revert x hx; decide
    · rw [hwb.2.1]; decide
  have h31 : rystsovAdj exampleE18.toFLTS 2 e18B3 e18B1 := by
    rw [exampleE18.rystsovAdj_iff_rystsovNewEdge hG (by omega), rystsovNewEdge_iff]
    refine ⟨hB3_mem, hB1_mem, ?_, w ++ [e18b, e18b], hwbb.2.2, ?_,
      ⟨1, ?_, by simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff]; decide⟩⟩
    · intro h
      have h12_3 : (12 : Fin 18) ∈ e18B3 := by
        simp only [e18B3, Set.mem_preimage, Set.mem_singleton_iff]; decide
      have h12m : (12 : Fin 18) ∈ e18B1 := h ▸ h12_3
      simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff] at h12m
      exact absurd h12m (by decide)
    · rw [hwbb.1]
      intro x hx
      simp only [Finset.mem_coe, e18B3, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      revert x hx; decide
    · rw [hwbb.2.1]; decide
  have hsc2 : IsStronglyConnectedLevel exampleE18.toFLTS 2 := by
    rw [isStronglyConnectedLevel_iff_comp_eq_univ exampleE18.toFLTS 1 0]
    ext q
    simp only [Set.mem_univ, iff_true]
    rw [mem_rystsovComp_succ_iff, hC0]
    have hq_blk : rystsovComp exampleE18.toFLTS 1 q = e18B1 ∨
        rystsovComp exampleE18.toFLTS 1 q = e18B2 ∨
        rystsovComp exampleE18.toFLTS 1 q = e18B3 := by
      have hcases : q ∈ e18B1 ∨ q ∈ e18B2 ∨ q ∈ e18B3 := by
        simp only [e18B1, e18B2, e18B3, Set.mem_preimage, Set.mem_singleton_iff]
        revert q; decide
      rcases hcases with h | h | h
      · exact Or.inl (hC0 ▸ rystsovComp_eq_of_mem (hC0.symm ▸ h))
      · exact Or.inr (Or.inl (hC6 ▸ rystsovComp_eq_of_mem (hC6.symm ▸ h)))
      · exact Or.inr (Or.inr (hC12 ▸ rystsovComp_eq_of_mem (hC12.symm ▸ h)))
    rcases hq_blk with h | h | h <;> rw [h]
    · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · exact ⟨Relation.ReflTransGen.single h12, (Relation.ReflTransGen.single h23).tail h31⟩
    · exact ⟨(Relation.ReflTransGen.single h12).tail h23, Relation.ReflTransGen.single h31⟩
  have hstop2 : rystsovStopIndex exampleE18.toFLTS = 2 := by
    have hle : rystsovStopIndex exampleE18.toFLTS ≤ 2 :=
      rystsovStopIndex_le_of_stops exampleE18.toFLTS
        ((rystsovStops_iff exampleE18.toFLTS 2).mpr ⟨by omega, Or.inl hsc2⟩)
    have hge1 := one_le_rystsovStopIndex exampleE18.toFLTS
    have hne1 : rystsovStopIndex exampleE18.toFLTS ≠ 1 := by
      intro heq
      have hspec := (rystsovStops_iff exampleE18.toFLTS _).mp
        (rystsovStopIndex_spec exampleE18.toFLTS)
      rw [heq] at hspec
      rcases hspec.2 with hsc1 | hsmall
      · exact hnsc1 hsc1
      · have hlt := hsmall e18B1 hB1_mem
        have h6 : e18B1.ncard = 6 := by
          have hfin : e18B1 = (({0, 1, 2, 3, 4, 5} : Finset (Fin 18)) : Set (Fin 18)) := by
            ext x
            simp only [e18B1, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe]
            revert x; decide
          rw [hfin, Set.ncard_coe_finset]
          decide
        omega
    omega
  have hcr : IsCompletelyReachable exampleE18.toFLTS := by
    have hsc_stop : IsStronglyConnectedLevel exampleE18.toFLTS
        (rystsovStopIndex exampleE18.toFLTS) := hstop2 ▸ hsc2
    exact (isCompletelyReachable_of_rystsovGraph_stronglyConnected exampleE18.toFLTS hsc_stop).1
  exact ⟨hnsc1, hsc2, hstop2, hcr⟩

end ExampleE18

section NonVacuityWitness

/-- Cyclic shift permutation `x ↦ x + 1 (mod 6)` on `Fin 6`. -/
def shift6 : Equiv.Perm (Fin 6) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := by simp
  right_inv x := by simp

/-- Idempotent defect-1 map on `Fin 6` sending `0 ↦ 3` and fixing `{1, 2, 3, 4, 5}` (so `{0, 3}`
is an invariant non-trivial block containing `e = 0`). -/
def collapse03 (x : Fin 6) : Fin 6 :=
  if x = 0 then 3 else x

private theorem collapse03_compl_range : (Set.range collapse03)ᶜ = ({0} : Set (Fin 6)) := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff]
  revert y; decide

private theorem collapse03_defect_one : (Set.range collapse03)ᶜ.ncard = 1 := by
  rw [collapse03_compl_range, Set.ncard_singleton]

/-- Concrete 6-state standardized imprimitive almost-group automaton with `G = C₆` and
`a`-invariant non-trivial block `{0, 3}`, witnessing non-vacuity of Theorem 3, Proposition 1,
Corollary 1, Lemma 5, and Corollary 2 on a genuine non-completely-reachable automaton. -/
def exampleImprimitive6 : AlmostPermAutomaton (Fin 6) Unit where
  permLetter _ := shift6
  defectLetter := collapse03
  defect_eq_one := collapse03_defect_one

theorem exampleImprimitive6_exclState : exampleImprimitive6.exclState = 0 := by
  have h1 := exampleImprimitive6.compl_range_defectLetter
  change (Set.range collapse03)ᶜ = _ at h1
  rw [collapse03_compl_range] at h1
  exact (Set.singleton_eq_singleton_iff.mp h1).symm

theorem exampleImprimitive6_duplState : exampleImprimitive6.duplState = 3 := by
  have h1 := exampleImprimitive6.duplSet_defectLetter
  have hmem : (3 : Fin 6) ∈ duplSet exampleImprimitive6.toFLTS [none] := by
    rw [mem_duplSet_iff]
    refine ⟨0, 3, by decide, ?_, ?_⟩
    · rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none]; rfl
    · rw [wordAct_singleton, AlmostPermAutomaton.toFLTS_tr_none]; rfl
  rw [h1, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- Non-vacuity witness for **Theorem 3**, **Corollary 1**, **Lemma 5**, and **Corollary 2**:
`exampleImprimitive6` is a genuine 6-state standardized almost-group automaton whose Rystsov graph
is not strongly connected, whose cores act transitively on every component `C_e^{[ℓ]}`, whose
block `{0, 3}` is `a`-invariant with unreachable complement, and which has an edge `0 → 3` in
`Γ₁`. -/
theorem exampleImprimitive6_witness :
    exampleImprimitive6.IsAlmostGroup ∧
    exampleImprimitive6.IsStandardized ∧
    ¬ IsStronglyConnectedLevel exampleImprimitive6.toFLTS
        (rystsovStopIndex exampleImprimitive6.toFLTS) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ rystsovStopIndex exampleImprimitive6.toFLTS →
      ActsTransitivelyOn
        (blockCore exampleImprimitive6.permGroup
          (rystsovComp exampleImprimitive6.toFLTS ℓ exampleImprimitive6.exclState))
        (rystsovComp exampleImprimitive6.toFLTS ℓ exampleImprimitive6.exclState)) ∧
    rystsovAdj exampleImprimitive6.toFLTS 1 {0} {3} ∧
    IsNonTrivialBlock exampleImprimitive6.permGroup ({0, 3} : Set (Fin 6)) ∧
    IsLetterInvariant exampleImprimitive6.toFLTS none ({0, 3} : Set (Fin 6)) ∧
    ¬ IsCompletelyReachable exampleImprimitive6.toFLTS := by
  have hs_mem : shift6 ∈ exampleImprimitive6.permGroup :=
    exampleImprimitive6.permLetter_mem_permGroup ()
  let gs : exampleImprimitive6.permGroup := ⟨shift6, hs_mem⟩
  have hG : exampleImprimitive6.IsAlmostGroup := by
    rw [exampleImprimitive6.isAlmostGroup_iff]
    refine ⟨fun p q ↦ ?_⟩
    refine ⟨gs ^ (q - p).val, ?_⟩
    have hpow : ∀ n : ℕ, ∀ x : Fin 6, (gs ^ n) • x = x + Fin.ofNat 6 n := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', mul_smul, ih x]
        change (x + Fin.ofNat 6 n) + 1 = x + Fin.ofNat 6 (n + 1)
        rw [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.val_add, Nat.add_mod]
    rw [hpow, Fin.ofNat_val_eq_self]
    simp
  have hcomm : ∀ g h : exampleImprimitive6.permGroup, g * h = h * g := by
    have hsub : exampleImprimitive6.permGroup ≤ Subgroup.zpowers shift6 := by
      rw [exampleImprimitive6.permGroup_eq_closure, Subgroup.closure_le]
      rintro _ ⟨_, rfl⟩
      exact Subgroup.mem_zpowers shift6
    intro g h
    obtain ⟨m, hm⟩ := hsub g.2
    obtain ⟨n, hn⟩ := hsub h.2
    apply Subtype.ext
    change (g : Equiv.Perm (Fin 6)) * (h : Equiv.Perm (Fin 6)) =
      (h : Equiv.Perm (Fin 6)) * (g : Equiv.Perm (Fin 6))
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have hstd : exampleImprimitive6.IsStandardized := by
    rw [exampleImprimitive6.isStandardized_iff, exampleImprimitive6_exclState,
      exampleImprimitive6_duplState]
    rfl
  have hblk03 : IsNonTrivialBlock exampleImprimitive6.permGroup ({0, 3} : Set (Fin 6)) := by
    let mod3 : Fin 6 → Fin 3 := fun x ↦ ⟨x.val % 3, Nat.mod_lt _ (by omega)⟩
    have hfib : ({0, 3} : Set (Fin 6)) = mod3 ⁻¹' {0} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, mod3]
      revert x; decide
    have hblk : MulAction.IsBlock exampleImprimitive6.permGroup ({0, 3} : Set (Fin 6)) := by
      rw [hfib, exampleImprimitive6.permGroup_eq_closure]
      refine isBlock_fiber_of_generators ?_ 0
      rintro _ ⟨⟨⟩, rfl⟩ x y hxy
      change mod3 (shift6 x) = mod3 (shift6 y)
      revert x y hxy; decide
    rw [isNonTrivialBlock_iff]
    refine ⟨⟨0, Or.inl rfl⟩, hblk, ?_, ?_⟩
    · intro hsub
      exact absurd (hsub (Or.inl rfl) (Or.inr rfl)) (by decide)
    · intro huniv
      have : (1 : Fin 6) ∈ ({0, 3} : Set (Fin 6)) := huniv ▸ Set.mem_univ _
      exact absurd this (by decide)
  have hinv03 : IsLetterInvariant exampleImprimitive6.toFLTS none ({0, 3} : Set (Fin 6)) := by
    rw [exampleImprimitive6.isLetterInvariant_none_iff]
    rintro _ ⟨x, rfl | rfl, rfl⟩ <;> exact Or.inr rfl
  have hnotCR : ¬ IsCompletelyReachable exampleImprimitive6.toFLTS := by
    intro hCR
    exact (exampleImprimitive6.isAlmostGroup_and_not_invariant_of_isCompletelyReachable hCR).2
      {0, 3} hblk03 (exampleImprimitive6_exclState ▸ Or.inl rfl) hinv03
  have hnsc : ¬ IsStronglyConnectedLevel exampleImprimitive6.toFLTS
      (rystsovStopIndex exampleImprimitive6.toFLTS) := by
    intro hsc
    exact hnotCR
      (isCompletelyReachable_of_rystsovGraph_stronglyConnected exampleImprimitive6.toFLTS hsc).1
  have hcores : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ rystsovStopIndex exampleImprimitive6.toFLTS →
      ActsTransitivelyOn
        (blockCore exampleImprimitive6.permGroup
          (rystsovComp exampleImprimitive6.toFLTS ℓ exampleImprimitive6.exclState))
        (rystsovComp exampleImprimitive6.toFLTS ℓ exampleImprimitive6.exclState) := by
    have : MulAction.IsPretransitive exampleImprimitive6.permGroup (Fin 6) :=
      (exampleImprimitive6.isAlmostGroup_iff).mp hG
    intro ℓ _ _
    exact actsTransitivelyOn_blockCore_of_comm hcomm (exampleImprimitive6.isBlock_rystsovComp hG ℓ)
  have hedge03 : rystsovAdj exampleImprimitive6.toFLTS 1 {0} {3} := by
    rw [rystsovAdj_one_singleton_iff]
    exact ⟨[none], exampleImprimitive6.defect_defectLetter,
      exampleImprimitive6_exclState ▸ exampleImprimitive6.exclSet_defectLetter,
      exampleImprimitive6_duplState ▸ exampleImprimitive6.duplSet_defectLetter⟩
  exact ⟨hG, hstd, hnsc, hcores, hedge03, hblk03, hinv03, hnotCR⟩

end NonVacuityWitness

end Papers.arxiv_2409_19172
