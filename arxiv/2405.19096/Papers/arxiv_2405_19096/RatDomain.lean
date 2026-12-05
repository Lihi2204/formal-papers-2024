module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.Homogeneous

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.ModelTheory.FinitelyGenerated
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Concrete Domain $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$

This module constructs the paper's flagship concrete domain $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$
(`main.tex:276, 288, 323`) and verifies all properties required in Sections 2 and 4:
`IsConcreteDomainSig`, `IsJEPD`, `IsJD`, `IsHomOmegaCompact`, `IsUltrahomogeneous`, `HasAP`,
polynomial-time decidability of `<`, `=`, `>` under `encRat`, and polynomial-time decidability of
$\mathrm{CSP}(\mathfrak{Q})$ via cycle detection (`ratDomain_cspMemP`), yielding
`ratDomain_isExpTimeOmegaAdmissible`.

## Main definitions

* `RatRel`, `ratLang`, `instRatStructure`, `ratVocab`, `encRat`: first-order signature, structure,
  finite vocabulary, and canonical binary encoding of $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$.

## Main results

* `ratDomain_sig`, `ratDomain_isJEPD`, `ratDomain_isJD`, `ratDomain_isHomOmegaCompact`,
  `ratDomain_isUltrahomogeneous`, `ratDomain_hasAP`, `ratDomain_isPatchwork`,
  `ratDomain_isOmegaAdmissible`: model-theoretic properties of $\mathfrak{Q}$.
* `ratDomain_relMemP`, `ratDomain_relMemEXP`, `ratDomain_cspMemP`, `ratDomain_cspMemEXP`,
  `ratDomain_isExpTimeOmegaAdmissible`: complexity properties of $\mathfrak{Q}$.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### The Concrete Domain $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ (`main.tex:276`) -/

/-- Binary relation symbols `<`, `=`, `>` of $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$. -/
inductive RatRel : Type
  | lt
  | eq
  | gt
  deriving DecidableEq

/-- Relational first-order language of $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$. -/
@[expose] def ratLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => RatRel
    | _ => Empty

/-- Standard structure of $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ on `ℚ`. -/
instance instRatStructure : ratLang.Structure ℚ where
  funMap f := f.elim
  RelMap {n} r x :=
    match n, r with
    | 2, .lt => x 0 < x 1
    | 2, .eq => x 0 = x 1
    | 2, .gt => x 0 > x 1

private theorem ratLang_isRelational : ratLang.IsRelational :=
  fun _ => ⟨Empty.elim⟩

/-- Finite vocabulary for `ratLang` indexing `<` as `0`, `=` as `1`, and `>` as `2`. -/
def ratVocab : Vocabulary ratLang where
  count := 3
  symbol :=
    { toFun := fun
        | ⟨0, _⟩ => ⟨2, RatRel.lt⟩
        | ⟨1, _⟩ => ⟨2, RatRel.eq⟩
        | ⟨2, _⟩ => ⟨2, RatRel.gt⟩
      invFun := fun
        | ⟨2, RatRel.lt⟩ => ⟨0, by decide⟩
        | ⟨2, RatRel.eq⟩ => ⟨1, by decide⟩
        | ⟨2, RatRel.gt⟩ => ⟨2, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨k, r⟩ => by
        match k, r with
        | 2, .lt => rfl
        | 2, .eq => rfl
        | 2, .gt => rfl }

/-- Canonical injective bit-string encoding of rationals `q : ℚ` as `(q.num < 0, (|q.num|, q.den))`.
-/
def encRat : ℚ ↪ List Bool where
  toFun q := encPair encBool (encPair encNat encNat) (decide (q.num < 0), (q.num.natAbs, q.den))
  inj' q₁ q₂ h := by
    have hp := (encPair encBool (encPair encNat encNat)).injective h
    rw [Prod.mk.injEq, Prod.mk.injEq, decide_eq_decide] at hp
    obtain ⟨hsign, habs, hden⟩ := hp
    apply Rat.ext
    · by_cases h1 : q₁.num < 0
      · have h2 : q₂.num < 0 := hsign.mp h1
        omega
      · have h2 : ¬ q₂.num < 0 := fun hc => h1 (hsign.mpr hc)
        omega
    · exact hden

theorem encRat_apply (q : ℚ) :
    encRat q = encPair encBool (encPair encNat encNat)
      (decide (q.num < 0), (q.num.natAbs, q.den)) := by
  rfl

/-- Signature properties of $\mathfrak{Q}$. -/
theorem ratDomain_sig : IsConcreteDomainSig ratLang ℚ where
  isRelational := ratLang_isRelational
  nonemptyDomain := ⟨0⟩
  noNullary := ⟨Empty.elim⟩
  nonemptySig := ⟨⟨2, RatRel.lt⟩⟩

/-- $\mathfrak{Q}$ satisfies `JEPD` by trichotomy of `<` on `ℚ`. -/
theorem ratDomain_isJEPD : IsJEPD ratLang ℚ := by
  rw [isJEPD_iff]
  intro k hk
  match k with
  | 0 => omega
  | 2 =>
    right
    intro x
    rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
    · refine ⟨RatRel.lt, hlt, fun Q hQ => ?_⟩
      cases Q with
      | lt => rfl
      | eq => exact False.elim (hlt.ne hQ)
      | gt => exact False.elim (lt_asymm hlt hQ)
    · refine ⟨RatRel.eq, heq, fun Q hQ => ?_⟩
      cases Q with
      | lt => exact False.elim (hQ.ne heq)
      | eq => rfl
      | gt => exact False.elim (hQ.ne heq.symm)
    · refine ⟨RatRel.gt, hgt, fun Q hQ => ?_⟩
      cases Q with
      | lt => exact False.elim (lt_asymm hgt hQ)
      | eq => exact False.elim (hgt.ne' hQ)
      | gt => rfl
  | 1 => exact Or.inl ⟨Empty.elim⟩
  | k + 3 => exact Or.inl ⟨Empty.elim⟩

/-- $\mathfrak{Q}$ satisfies `JD` via the atomic binary predicate `=`. -/
theorem ratDomain_isJD : IsJD ratLang ℚ := by
  rw [isJD_iff]
  refine ⟨BoundedFormula.rel (l := 2) (RatRel.eq : ratLang.Relations 2)
    ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)], IsQFEqFree.rel _ _, ?_⟩
  intro x y
  rfl

/-! ### Cycle Characterization and Homomorphism $\omega$-Compactness of $\mathfrak{Q}$ -/

private def RatLeStep {V : Type*} (cs : ConstraintSystem ratLang V) (u v : V) : Prop :=
  (∃ args : Fin 2 → V, args 0 = u ∧ args 1 = v ∧
    (⟨2, RatRel.lt, args⟩ ∈ cs ∨ ⟨2, RatRel.eq, args⟩ ∈ cs)) ∨
  (∃ args : Fin 2 → V, args 0 = v ∧ args 1 = u ∧
    (⟨2, RatRel.gt, args⟩ ∈ cs ∨ ⟨2, RatRel.eq, args⟩ ∈ cs))

private def RatLtStep {V : Type*} (cs : ConstraintSystem ratLang V) (u v : V) : Prop :=
  (∃ args : Fin 2 → V, args 0 = u ∧ args 1 = v ∧ ⟨2, RatRel.lt, args⟩ ∈ cs) ∨
  (∃ args : Fin 2 → V, args 0 = v ∧ args 1 = u ∧ ⟨2, RatRel.gt, args⟩ ∈ cs)

private def RatLe {V : Type*} (cs : ConstraintSystem ratLang V) : V → V → Prop :=
  Relation.ReflTransGen (RatLeStep cs)

private def RatLt {V : Type*} (cs : ConstraintSystem ratLang V) (u v : V) : Prop :=
  ∃ a b, RatLe cs u a ∧ RatLtStep cs a b ∧ RatLe cs b v

private theorem ratLeStep_imp_le {V : Type*} {cs : ConstraintSystem ratLang V} {h : V → ℚ}
    (hsol : cs.IsSolution ℚ h) {u v : V} (hstep : RatLeStep cs u v) : h u ≤ h v := by
  rw [ConstraintSystem.isSolution_iff] at hsol
  rcases hstep with ⟨args, rfl, rfl, hlt | heq⟩ | ⟨args, rfl, rfl, hgt | heq⟩
  · exact le_of_lt (hsol ⟨2, RatRel.lt, args⟩ hlt)
  · exact le_of_eq (hsol ⟨2, RatRel.eq, args⟩ heq)
  · exact le_of_lt (hsol ⟨2, RatRel.gt, args⟩ hgt)
  · exact le_of_eq (hsol ⟨2, RatRel.eq, args⟩ heq).symm

private theorem ratLtStep_imp_lt {V : Type*} {cs : ConstraintSystem ratLang V} {h : V → ℚ}
    (hsol : cs.IsSolution ℚ h) {u v : V} (hstep : RatLtStep cs u v) : h u < h v := by
  rw [ConstraintSystem.isSolution_iff] at hsol
  rcases hstep with ⟨args, rfl, rfl, hlt⟩ | ⟨args, rfl, rfl, hgt⟩
  · exact hsol ⟨2, RatRel.lt, args⟩ hlt
  · exact hsol ⟨2, RatRel.gt, args⟩ hgt

private theorem ratLe_imp_le {V : Type*} {cs : ConstraintSystem ratLang V} {h : V → ℚ}
    (hsol : cs.IsSolution ℚ h) {u v : V} (hle : RatLe cs u v) : h u ≤ h v := by
  induction hle with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (ratLeStep_imp_le hsol hstep)

private theorem ratLt_imp_lt {V : Type*} {cs : ConstraintSystem ratLang V} {h : V → ℚ}
    (hsol : cs.IsSolution ℚ h) {u v : V} (hlt : RatLt cs u v) : h u < h v := by
  rcases hlt with ⟨a, b, h1, h2, h3⟩
  exact (ratLe_imp_le hsol h1).trans_lt ((ratLtStep_imp_lt hsol h2).trans_le (ratLe_imp_le hsol h3))

private theorem exists_rat_between_avoid (L U avoid : Finset ℚ)
    (hLU : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ q : ℚ, (∀ l ∈ L, l < q) ∧ (∀ u ∈ U, q < u) ∧ q ∉ avoid := by
  by_cases hL : L.Nonempty
  · by_cases hU : U.Nonempty
    · have hab : L.max' hL < U.min' hU :=
        hLU _ (Finset.max'_mem L hL) _ (Finset.min'_mem U hU)
      obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((Set.Ioo_infinite hab).sdiff avoid.finite_toSet).nonempty
      refine ⟨q, fun l hl => (Finset.le_max' L l hl).trans_lt h1,
        fun u hu => h2.trans_le (Finset.min'_le U u hu), h3⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      obtain ⟨q, h1, h3⟩ := ((Set.Ioi_infinite (L.max' hL)).sdiff avoid.finite_toSet).nonempty
      exact ⟨q, fun l hl => (Finset.le_max' L l hl).trans_lt h1, by simp, h3⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    subst hL
    by_cases hU : U.Nonempty
    · obtain ⟨q, h2, h3⟩ := ((Set.Iio_infinite (U.min' hU)).sdiff avoid.finite_toSet).nonempty
      exact ⟨q, by simp, fun u hu => h2.trans_le (Finset.min'_le U u hu), h3⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      obtain ⟨q, _, h3⟩ := ((Set.infinite_univ (α := ℚ)).sdiff avoid.finite_toSet).nonempty
      exact ⟨q, by simp, by simp, h3⟩

private def InvStrong (cs : ConstraintSystem ratLang ℕ) (vals : List ℚ) : Prop :=
  ∀ (i j : ℕ) (hi : i < vals.length) (hj : j < vals.length),
    (RatLe cs i j → vals[i] ≤ vals[j]) ∧
    (vals[i] = vals[j] → RatLe cs i j ∧ RatLe cs j i)

private theorem exists_extend_invStrong {cs : ConstraintSystem ratLang ℕ}
    {vals : List ℚ} (hinv : InvStrong cs vals) :
    ∃ q : ℚ, InvStrong cs (vals ++ [q]) := by
  classical
  let n := vals.length
  by_cases heq : ∃ i : Fin n, RatLe cs i.val n ∧ RatLe cs n i.val
  · obtain ⟨i₀, hi0_le, hi0_ge⟩ := heq
    refine ⟨vals[i₀.val]'i₀.isLt, ?_⟩
    intro i j hi hj
    rw [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simp only [List.getElem_append_left hi', List.getElem_append_left hj']
        exact hinv i j hi' hj'
      · simp only [List.getElem_append_left hi', List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_singleton]
        constructor
        · intro hle
          exact (hinv i i₀.val hi' i₀.isLt).1 (Relation.ReflTransGen.trans hle hi0_ge)
        · intro hval
          obtain ⟨h1, h2⟩ := (hinv i i₀.val hi' i₀.isLt).2 hval
          exact ⟨Relation.ReflTransGen.trans h1 hi0_le, Relation.ReflTransGen.trans hi0_ge h2⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.getElem_append_left hj']
        constructor
        · intro hle
          exact (hinv i₀.val j i₀.isLt hj').1 (Relation.ReflTransGen.trans hi0_le hle)
        · intro hval
          obtain ⟨h1, h2⟩ := (hinv i₀.val j i₀.isLt hj').2 hval
          exact ⟨Relation.ReflTransGen.trans hi0_ge h1, Relation.ReflTransGen.trans h2 hi0_le⟩
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        exact ⟨fun _ => le_rfl, fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
  · push Not at heq
    let L : Finset ℚ :=
      ((Finset.univ : Finset (Fin n)).filter fun i => RatLe cs i.val n).image
        (fun i => vals[i.val]'i.isLt)
    let U : Finset ℚ :=
      ((Finset.univ : Finset (Fin n)).filter fun i => RatLe cs n i.val).image
        (fun i => vals[i.val]'i.isLt)
    let avoid : Finset ℚ := (Finset.univ : Finset (Fin n)).image (fun i => vals[i.val]'i.isLt)
    have hLU : ∀ l ∈ L, ∀ u ∈ U, l < u := by
      intro l hl u hu
      simp only [L, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hl hu
      rcases hl with ⟨i, hi_le, rfl⟩
      rcases hu with ⟨j, hj_ge, rfl⟩
      have hle : vals[i.val]'i.isLt ≤ vals[j.val]'j.isLt :=
        (hinv i.val j.val i.isLt j.isLt).1 (Relation.ReflTransGen.trans hi_le hj_ge)
      refine lt_of_le_of_ne hle fun hEq => ?_
      have hji := ((hinv i.val j.val i.isLt j.isLt).2 hEq).2
      exact heq i hi_le (Relation.ReflTransGen.trans hj_ge hji)
    obtain ⟨q, hqL, hqU, hqAv⟩ := exists_rat_between_avoid L U avoid hLU
    have hqNe : ∀ i : Fin n, q ≠ vals[i.val]'i.isLt := fun i hEq =>
      hqAv (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq.symm⟩)
    refine ⟨q, ?_⟩
    intro i j hi hj
    rw [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simp only [List.getElem_append_left hi', List.getElem_append_left hj']
        exact hinv i j hi' hj'
      · simp only [List.getElem_append_left hi', List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_singleton]
        constructor
        · intro hle
          exact le_of_lt (hqL _ (Finset.mem_image.mpr ⟨⟨i, hi'⟩, by simp [n, hle], rfl⟩))
        · intro hEq
          exact False.elim (hqNe ⟨i, hi'⟩ hEq.symm)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          List.getElem_append_left hj']
        constructor
        · intro hle
          exact le_of_lt (hqU _ (Finset.mem_image.mpr ⟨⟨j, hj'⟩, by simp [n, hle], rfl⟩))
        · intro hEq
          exact False.elim (hqNe ⟨j, hj'⟩ hEq)
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        exact ⟨fun _ => le_rfl, fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩

private theorem rat_cs_satisfiable_iff_noStrictCycle (cs : ConstraintSystem ratLang ℕ) :
    cs.Satisfiable ℚ ↔ ∀ u : ℕ, ¬ RatLt cs u u := by
  constructor
  · intro hsat u hlt
    obtain ⟨h, hsol⟩ := ConstraintSystem.satisfiable_iff.mp hsat
    exact lt_irrefl (h u) (ratLt_imp_lt hsol hlt)
  · intro hcyc
    let step : {l : List ℚ // InvStrong cs l} → {l : List ℚ // InvStrong cs l} :=
      fun s => ⟨s.1 ++ [Classical.choose (exists_extend_invStrong s.2)],
        Classical.choose_spec (exists_extend_invStrong s.2)⟩
    let base : {l : List ℚ // InvStrong cs l} := ⟨[], fun _ _ hi _ => by simp at hi⟩
    let seq : ℕ → {l : List ℚ // InvStrong cs l} := fun n => step^[n] base
    have hseqSucc : ∀ n, seq (n + 1) = step (seq n) := fun n =>
      Function.iterate_succ_apply' step n base
    have hlen : ∀ n, (seq n).1.length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [hseqSucc n]
        simp [step, ih]
    have hprefix : ∀ m n (hmn : m ≤ n) (i : ℕ) (hi : i < m),
        (seq n).1[i]'(by rw [hlen]; omega) = (seq m).1[i]'(by rw [hlen]; exact hi) := by
      intro m n hmn
      induction hmn with
      | refl => intro _ _; rfl
      | @step k hmk ih =>
        intro i hi
        have hik : i < (seq k).1.length := by rw [hlen]; exact Nat.lt_of_lt_of_le hi hmk
        have hik1 : i < (seq (k + 1)).1.length := by
          rw [hlen]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hi hmk)
        have hstepEq : (seq (k + 1)).1 = (seq k).1 ++
            [Classical.choose (exists_extend_invStrong (seq k).2)] :=
          congrArg Subtype.val (hseqSucc k)
        have hget : (seq (k + 1)).1[i]'hik1 = (seq k).1[i]'hik := by
          simp only [hstepEq, List.getElem_append_left hik]
        exact hget.trans (ih i hi)
    let h : ℕ → ℚ := fun i => (seq (i + 1)).1[i]'(by rw [hlen]; omega)
    have hleAll : ∀ i j, RatLe cs i j → h i ≤ h j := by
      intro i j hij
      let N := max i j + 1
      have hiN : i < N := by omega
      have hjN : j < N := by omega
      have h1 : h i = (seq N).1[i]'(by rw [hlen]; exact hiN) :=
        (hprefix (i + 1) N (by omega) i (by omega)).symm
      have h2 : h j = (seq N).1[j]'(by rw [hlen]; exact hjN) :=
        (hprefix (j + 1) N (by omega) j (by omega)).symm
      rw [h1, h2]
      exact ((seq N).2 i j (by rw [hlen]; exact hiN) (by rw [hlen]; exact hjN)).1 hij
    have heqAll : ∀ i j, h i = h j → RatLe cs i j ∧ RatLe cs j i := by
      intro i j hij
      let N := max i j + 1
      have hiN : i < N := by omega
      have hjN : j < N := by omega
      have h1 : h i = (seq N).1[i]'(by rw [hlen]; exact hiN) :=
        (hprefix (i + 1) N (by omega) i (by omega)).symm
      have h2 : h j = (seq N).1[j]'(by rw [hlen]; exact hjN) :=
        (hprefix (j + 1) N (by omega) j (by omega)).symm
      rw [h1, h2] at hij
      exact ((seq N).2 i j (by rw [hlen]; exact hiN) (by rw [hlen]; exact hjN)).2 hij
    have hltAll : ∀ i j, RatLtStep cs i j → h i < h j := by
      intro i j hst
      have hle : RatLe cs i j := Relation.ReflTransGen.single (by
        rcases hst with ⟨a, ha0, ha1, hmem⟩ | ⟨a, ha0, ha1, hmem⟩
        · exact Or.inl ⟨a, ha0, ha1, Or.inl hmem⟩
        · exact Or.inr ⟨a, ha0, ha1, Or.inl hmem⟩)
      refine lt_of_le_of_ne (hleAll i j hle) fun hEq => ?_
      have hji := (heqAll i j hEq).2
      exact hcyc i ⟨i, j, Relation.ReflTransGen.refl, hst, hji⟩
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨h, ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rcases c with ⟨k, P, args⟩
    match k, P with
    | 2, RatRel.lt => exact hltAll (args 0) (args 1) (Or.inl ⟨args, rfl, rfl, hc⟩)
    | 2, RatRel.gt => exact hltAll (args 1) (args 0) (Or.inr ⟨args, rfl, rfl, hc⟩)
    | 2, RatRel.eq =>
      have h1 : h (args 0) ≤ h (args 1) :=
        hleAll _ _ (Relation.ReflTransGen.single (Or.inl ⟨args, rfl, rfl, Or.inr hc⟩))
      have h2 : h (args 1) ≤ h (args 0) :=
        hleAll _ _ (Relation.ReflTransGen.single (Or.inr ⟨args, rfl, rfl, Or.inr hc⟩))
      exact le_antisymm h1 h2

private theorem ratLe_mono {V : Type*} {cs₁ cs₂ : ConstraintSystem ratLang V}
    (hsub : cs₁ ⊆ cs₂) {u v : V} (hle : RatLe cs₁ u v) : RatLe cs₂ u v := by
  have hmono : Relation.ReflTransGen (RatLeStep cs₁) ≤ Relation.ReflTransGen (RatLeStep cs₂) :=
    Relation.ReflTransGen.mono fun _ _ hs => by
      rcases hs with ⟨a, a0, a1, h1 | h2⟩ | ⟨a, a0, a1, h1 | h2⟩
      · exact Or.inl ⟨a, a0, a1, Or.inl (hsub h1)⟩
      · exact Or.inl ⟨a, a0, a1, Or.inr (hsub h2)⟩
      · exact Or.inr ⟨a, a0, a1, Or.inl (hsub h1)⟩
      · exact Or.inr ⟨a, a0, a1, Or.inr (hsub h2)⟩
  exact hmono u v hle

private theorem ratLe_exists_finSub {cs : ConstraintSystem ratLang ℕ} {u v : ℕ}
    (hle : RatLe cs u v) :
    ∃ F : FinConstraintSystem ratLang, F.toSet ⊆ cs ∧ RatLe F.toSet u v := by
  have hcons : ∀ (c : Constraint ratLang ℕ) (F : FinConstraintSystem ratLang),
      F.toSet ⊆ FinConstraintSystem.toSet (c :: F) := fun _ _ _ hx =>
    FinConstraintSystem.mem_toSet.mpr (List.mem_cons_of_mem _ (FinConstraintSystem.mem_toSet.mp hx))
  induction hle with
  | refl =>
    exact ⟨[], fun _ hx => False.elim (List.not_mem_nil (FinConstraintSystem.mem_toSet.mp hx)),
      Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨F, hFsub, hFle⟩
    have hstepFin : ∃ g ∈ cs, RatLeStep (FinConstraintSystem.toSet (g :: F)) b c := by
      rcases hstep with ⟨args, h0, h1, hlt | heq⟩ | ⟨args, h0, h1, hgt | heq⟩
      · exact ⟨⟨2, RatRel.lt, args⟩, hlt,
          Or.inl ⟨args, h0, h1, Or.inl (FinConstraintSystem.mem_toSet.mpr List.mem_cons_self)⟩⟩
      · exact ⟨⟨2, RatRel.eq, args⟩, heq,
          Or.inl ⟨args, h0, h1, Or.inr (FinConstraintSystem.mem_toSet.mpr List.mem_cons_self)⟩⟩
      · exact ⟨⟨2, RatRel.gt, args⟩, hgt,
          Or.inr ⟨args, h0, h1, Or.inl (FinConstraintSystem.mem_toSet.mpr List.mem_cons_self)⟩⟩
      · exact ⟨⟨2, RatRel.eq, args⟩, heq,
          Or.inr ⟨args, h0, h1, Or.inr (FinConstraintSystem.mem_toSet.mpr List.mem_cons_self)⟩⟩
    obtain ⟨g, hg, hstep'⟩ := hstepFin
    refine ⟨g :: F, fun x hx => ?_, Relation.ReflTransGen.tail (ratLe_mono (hcons g F) hFle) hstep'⟩
    rcases List.mem_cons.mp (FinConstraintSystem.mem_toSet.mp hx) with rfl | hx'
    · exact hg
    · exact hFsub (FinConstraintSystem.mem_toSet.mpr hx')

/-- $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ is homomorphism $\omega$-compact (`main.tex:302, 323`).
-/
theorem ratDomain_isHomOmegaCompact : IsHomOmegaCompact ratLang ℚ := by
  rw [isHomOmegaCompact_iff]
  intro cs hfin
  rw [rat_cs_satisfiable_iff_noStrictCycle]
  intro u ⟨a, b, h1, h2, h3⟩
  obtain ⟨F₁, hF₁sub, hF₁le⟩ := ratLe_exists_finSub h1
  obtain ⟨F₃, hF₃sub, hF₃le⟩ := ratLe_exists_finSub h3
  rcases h2 with ⟨args, ha, hb, hmem⟩ | ⟨args, ha, hb, hmem⟩
  · let F : FinConstraintSystem ratLang := ⟨2, RatRel.lt, args⟩ :: (F₁ ++ F₃)
    have hFsub : F.toSet ⊆ cs := by
      intro c hc
      rcases List.mem_cons.mp (FinConstraintSystem.mem_toSet.mp hc) with rfl | hc'
      · exact hmem
      · rcases List.mem_append.mp hc' with hc₁ | hc₃
        · exact hF₁sub (FinConstraintSystem.mem_toSet.mpr hc₁)
        · exact hF₃sub (FinConstraintSystem.mem_toSet.mpr hc₃)
    have hsat := hfin F hFsub
    have hltF : RatLt F.toSet u u :=
      ⟨a, b, ratLe_mono (fun c hc => FinConstraintSystem.mem_toSet.mpr
          (List.mem_cons_of_mem _ (List.mem_append_left _ (FinConstraintSystem.mem_toSet.mp hc))))
          hF₁le,
        Or.inl ⟨args, ha, hb, FinConstraintSystem.mem_toSet.mpr List.mem_cons_self⟩,
        ratLe_mono (fun c hc => FinConstraintSystem.mem_toSet.mpr
          (List.mem_cons_of_mem _ (List.mem_append_right _ (FinConstraintSystem.mem_toSet.mp hc))))
          hF₃le⟩
    exact (rat_cs_satisfiable_iff_noStrictCycle F.toSet).mp hsat u hltF
  · let F : FinConstraintSystem ratLang := ⟨2, RatRel.gt, args⟩ :: (F₁ ++ F₃)
    have hFsub : F.toSet ⊆ cs := by
      intro c hc
      rcases List.mem_cons.mp (FinConstraintSystem.mem_toSet.mp hc) with rfl | hc'
      · exact hmem
      · rcases List.mem_append.mp hc' with hc₁ | hc₃
        · exact hF₁sub (FinConstraintSystem.mem_toSet.mpr hc₁)
        · exact hF₃sub (FinConstraintSystem.mem_toSet.mpr hc₃)
    have hsat := hfin F hFsub
    have hltF : RatLt F.toSet u u :=
      ⟨a, b, ratLe_mono (fun c hc => FinConstraintSystem.mem_toSet.mpr
          (List.mem_cons_of_mem _ (List.mem_append_left _ (FinConstraintSystem.mem_toSet.mp hc))))
          hF₁le,
        Or.inr ⟨args, ha, hb, FinConstraintSystem.mem_toSet.mpr List.mem_cons_self⟩,
        ratLe_mono (fun c hc => FinConstraintSystem.mem_toSet.mpr
          (List.mem_cons_of_mem _ (List.mem_append_right _ (FinConstraintSystem.mem_toSet.mp hc))))
          hF₃le⟩
    exact (rat_cs_satisfiable_iff_noStrictCycle F.toSet).mp hsat u hltF

/-! ### Homogeneity (`IsUltrahomogeneous`) and Amalgamation (`HasAP`) of $\mathfrak{Q}$ -/

private theorem exists_orderIso_map_sorted :
    ∀ (xs ys : List ℚ) (hlen : xs.length = ys.length),
      xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      ∃ g : ℚ ≃o ℚ, ∀ i (hi : i < xs.length), g xs[i] = ys[i]'(by omega)
  | [], [], _, _, _ => ⟨OrderIso.refl ℚ, fun _ hi => by simp at hi⟩
  | [x₀], [y₀], _, _, _ =>
    ⟨OrderIso.addRight (y₀ - x₀), fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp⟩
  | x₀ :: x₁ :: rest, y₀ :: y₁ :: rest', hlen, hxs, hys => by
    have hxsTail : (x₁ :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hxs).2
    have hysTail : (y₁ :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hys).2
    have hx01 : x₀ < x₁ := (List.pairwise_cons.mp hxs).1 x₁ List.mem_cons_self
    have hy01 : y₀ < y₁ := (List.pairwise_cons.mp hys).1 y₁ List.mem_cons_self
    obtain ⟨g', hg'⟩ := exists_orderIso_map_sorted (x₁ :: rest) (y₁ :: rest')
      (by simp only [List.length_cons] at hlen ⊢; omega) hxsTail hysTail
    have hg'x1 : g' x₁ = y₁ := hg' 0 (by simp)
    have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx01
    have hdy : 0 < y₁ - y₀ := sub_pos.mpr hy01
    let toF : ℚ → ℚ := fun q =>
      if x₁ ≤ q then g' q
      else if x₀ ≤ q then y₀ + (q - x₀) * (y₁ - y₀) / (x₁ - x₀)
      else y₀ + (q - x₀)
    let invF : ℚ → ℚ := fun r =>
      if y₁ ≤ r then g'.symm r
      else if y₀ ≤ r then x₀ + (r - y₀) * (x₁ - x₀) / (y₁ - y₀)
      else x₀ + (r - y₀)
    have hto_ge : ∀ q, x₁ ≤ q → y₁ ≤ g' q := fun q hq => by
      rw [← hg'x1]; exact g'.monotone hq
    have hinv_ge : ∀ r, y₁ ≤ r → x₁ ≤ g'.symm r := fun r hr => by
      have h := g'.symm.monotone hr
      rw [← hg'x1, OrderIso.symm_apply_apply] at h
      exact h
    have hmid_bounds : ∀ q, x₀ ≤ q → q < x₁ →
        y₀ ≤ y₀ + (q - x₀) * (y₁ - y₀) / (x₁ - x₀) ∧
        y₀ + (q - x₀) * (y₁ - y₀) / (x₁ - x₀) < y₁ := by
      intro q hq0 hq1
      have h1 : 0 ≤ (q - x₀) * (y₁ - y₀) / (x₁ - x₀) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hq0) hdy.le) hdx.le
      have h2 : (q - x₀) * (y₁ - y₀) / (x₁ - x₀) < y₁ - y₀ := by
        rw [div_lt_iff₀ hdx]
        nlinarith
      exact ⟨by linarith, by linarith⟩
    have hmid_inv_bounds : ∀ r, y₀ ≤ r → r < y₁ →
        x₀ ≤ x₀ + (r - y₀) * (x₁ - x₀) / (y₁ - y₀) ∧
        x₀ + (r - y₀) * (x₁ - x₀) / (y₁ - y₀) < x₁ := by
      intro r hr0 hr1
      have h1 : 0 ≤ (r - y₀) * (x₁ - x₀) / (y₁ - y₀) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hr0) hdx.le) hdy.le
      have h2 : (r - y₀) * (x₁ - x₀) / (y₁ - y₀) < x₁ - x₀ := by
        rw [div_lt_iff₀ hdy]
        nlinarith
      exact ⟨by linarith, by linarith⟩
    have hleft : Function.LeftInverse invF toF := by
      intro q
      dsimp only [toF, invF]
      by_cases h1 : x₁ ≤ q
      · simp only [h1, ↓reduceIte, hto_ge q h1, OrderIso.symm_apply_apply]
      · simp only [h1, ↓reduceIte]
        have hq1 : q < x₁ := lt_of_not_ge h1
        by_cases h0 : x₀ ≤ q
        · obtain ⟨hb0, hb1⟩ := hmid_bounds q h0 hq1
          have hnot1 : ¬ y₁ ≤ y₀ + (q - x₀) * (y₁ - y₀) / (x₁ - x₀) := not_le.mpr hb1
          simp only [h0, ↓reduceIte, hnot1, hb0]
          have hdx0 : x₁ - x₀ ≠ 0 := hdx.ne'
          have hdy0 : y₁ - y₀ ≠ 0 := hdy.ne'
          field_simp
          ring
        · have hq0 : q < x₀ := lt_of_not_ge h0
          have hnot1 : ¬ y₁ ≤ y₀ + (q - x₀) := by linarith
          have hnot0 : ¬ y₀ ≤ y₀ + (q - x₀) := by linarith
          simp only [h0, ↓reduceIte, hnot1, hnot0]
          ring
    have hright : Function.RightInverse invF toF := by
      intro r
      dsimp only [toF, invF]
      by_cases h1 : y₁ ≤ r
      · simp only [h1, ↓reduceIte, hinv_ge r h1, OrderIso.apply_symm_apply]
      · simp only [h1, ↓reduceIte]
        have hr1 : r < y₁ := lt_of_not_ge h1
        by_cases h0 : y₀ ≤ r
        · obtain ⟨hb0, hb1⟩ := hmid_inv_bounds r h0 hr1
          have hnot1 : ¬ x₁ ≤ x₀ + (r - y₀) * (x₁ - x₀) / (y₁ - y₀) := not_le.mpr hb1
          simp only [h0, ↓reduceIte, hnot1, hb0]
          have hdx0 : x₁ - x₀ ≠ 0 := hdx.ne'
          have hdy0 : y₁ - y₀ ≠ 0 := hdy.ne'
          field_simp
          ring
        · have hr0 : r < y₀ := lt_of_not_ge h0
          have hnot1 : ¬ x₁ ≤ x₀ + (r - y₀) := by linarith
          have hnot0 : ¬ x₀ ≤ x₀ + (r - y₀) := by linarith
          simp only [h0, ↓reduceIte, hnot1, hnot0]
          ring
    have hmono : StrictMono toF := by
      intro a b hab
      dsimp only [toF]
      by_cases ha1 : x₁ ≤ a
      · have hb1 : x₁ ≤ b := ha1.trans hab.le
        simp only [ha1, hb1, ↓reduceIte]
        exact g'.strictMono hab
      · simp only [ha1, ↓reduceIte]
        have ha1' : a < x₁ := lt_of_not_ge ha1
        by_cases ha0 : x₀ ≤ a
        · simp only [ha0, ↓reduceIte]
          obtain ⟨_, haU⟩ := hmid_bounds a ha0 ha1'
          by_cases hb1 : x₁ ≤ b
          · simp only [hb1, ↓reduceIte]
            exact haU.trans_le (hto_ge b hb1)
          · have hb0 : x₀ ≤ b := ha0.trans hab.le
            simp only [hb1, hb0, ↓reduceIte]
            have hlt : (a - x₀) * (y₁ - y₀) < (b - x₀) * (y₁ - y₀) :=
              mul_lt_mul_of_pos_right (by linarith) hdy
            have hdiv : (a - x₀) * (y₁ - y₀) / (x₁ - x₀) <
                (b - x₀) * (y₁ - y₀) / (x₁ - x₀) :=
              div_lt_div_of_pos_right hlt hdx
            linarith
        · simp only [ha0, ↓reduceIte]
          have ha0' : a < x₀ := lt_of_not_ge ha0
          by_cases hb1 : x₁ ≤ b
          · simp only [hb1, ↓reduceIte]
            have := hto_ge b hb1
            linarith
          · simp only [hb1, ↓reduceIte]
            by_cases hb0 : x₀ ≤ b
            · simp only [hb0, ↓reduceIte]
              obtain ⟨hbL, _⟩ := hmid_bounds b hb0 (lt_of_not_ge hb1)
              linarith
            · simp only [hb0, ↓reduceIte]
              linarith
    let g : ℚ ≃o ℚ :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        map_rel_iff' := fun {a b} => hmono.le_iff_le }
    refine ⟨g, fun i hi => ?_⟩
    cases i with
    | zero =>
      change toF x₀ = y₀
      have hnot : ¬ x₁ ≤ x₀ := not_le.mpr hx01
      simp [toF, hnot]
    | succ j =>
      have hj : j < (x₁ :: rest).length := by simp at hi ⊢; omega
      have hge : x₁ ≤ (x₁ :: rest)[j]'hj := by
        cases j with
        | zero => exact le_rfl
        | succ k =>
          exact le_of_lt ((List.pairwise_cons.mp hxsTail).1 _ (List.getElem_mem _))
      have hj' : j < (y₁ :: rest').length := by simp at hlen hi ⊢; omega
      change toF ((x₁ :: rest)[j]'hj) = (y₁ :: rest')[j]'hj'
      simp only [toF, hge, ↓reduceIte]
      exact hg' j hj
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

/-- $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ is ultrahomogeneous (`main.tex:321-323`). -/
theorem ratDomain_isUltrahomogeneous : ratLang.IsUltrahomogeneous ℚ := by
  classical
  intro S hFG f
  have hFinS : Finite S := @Substructure.FG.finite ratLang ℚ _ ratLang_isRelational S hFG
  have hFinSet : S.carrier.Finite := Set.finite_coe_iff.mp hFinS
  let finS : Finset ℚ := hFinSet.toFinset
  let xs : List ℚ := finS.sort (· ≤ ·)
  have hxsMem : ∀ x, x ∈ xs ↔ x ∈ S.carrier := fun x => by
    simp [xs, finS, Set.Finite.mem_toFinset]
  have hxsPair : xs.Pairwise (· < ·) := by
    have hle : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort finS (· ≤ ·)
    have hnd : xs.Nodup := Finset.sort_nodup finS (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  let mapF : ℚ → ℚ := fun x => if hx : x ∈ S.carrier then f ⟨x, hx⟩ else 0
  let ys : List ℚ := xs.map mapF
  have hltPres : ∀ {x y : ℚ} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier),
      x < y → f ⟨x, hx⟩ < f ⟨y, hy⟩ := by
    intro x y hx hy hxy
    have hrel := (f.map_rel' (n := 2) (r := (RatRel.lt : ratLang.Relations 2))
      ![⟨x, hx⟩, ⟨y, hy⟩]).mpr hxy
    exact hrel
  have hysPair : ys.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hxsPair.imp_of_mem fun {a b} ha hb hab => ?_
    have haS : a ∈ S.carrier := (hxsMem a).mp ha
    have hbS : b ∈ S.carrier := (hxsMem b).mp hb
    simp only [mapF, dite_eq_left haS, dite_eq_left hbS]
    exact hltPres haS hbS hab
  obtain ⟨gOrd, hgOrd⟩ := exists_orderIso_map_sorted xs ys (by simp [ys]) hxsPair hysPair
  let g : ℚ ≃[ratLang] ℚ :=
    { toEquiv := gOrd.toEquiv
      map_fun' := fun fn _ => fn.elim
      map_rel' := fun {n} r x => by
        match n, r with
        | 2, RatRel.lt => exact gOrd.lt_iff_lt
        | 2, RatRel.eq => exact gOrd.injective.eq_iff
        | 2, RatRel.gt => exact gOrd.lt_iff_lt }
  refine ⟨g, ?_⟩
  ext ⟨x, hx⟩
  have hxMem : x ∈ xs := (hxsMem x).mpr hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hxMem
  have h1 := hgOrd i hi
  simp only [ys, List.getElem_map, hget, mapF] at h1
  have hxC : x ∈ S.carrier := hx
  rw [dite_eq_left hxC] at h1
  exact h1.symm

/-- $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ satisfies the amalgamation property `HasAP` for complete
constraint systems (`main.tex:297, 323, 886-905`). -/
theorem ratDomain_hasAP : HasAP ratLang ℚ := by
  classical
  rw [hasAP_iff]
  intro cs₁ cs₂ hcomp₁ hcomp₂ hag
  constructor
  · rintro ⟨hsat₁, hsat₂⟩
    obtain ⟨h₁, hh₁⟩ := ConstraintSystem.satisfiable_iff.mp hsat₁
    obtain ⟨h₂, hh₂⟩ := ConstraintSystem.satisfiable_iff.mp hsat₂
    apply (isHomOmegaCompact_iff.mp ratDomain_isHomOmegaCompact) (cs₁ ∪ cs₂)
    intro F hFsub
    let shared : Finset ℕ :=
      (F.flatMap fun c => List.ofFn c.args).toFinset.filter fun v => v ∈ cs₁.vars ∧ v ∈ cs₂.vars
    have hRelEq : ∀ {u v : ℕ} (hu : u ∈ cs₁.vars ∧ u ∈ cs₂.vars)
        (hv : v ∈ cs₁.vars ∧ v ∈ cs₂.vars),
        (h₂ u < h₂ v ↔ h₁ u < h₁ v) ∧ (h₂ u = h₂ v ↔ h₁ u = h₁ v) := by
      intro u v hu hv
      have hRel : ∀ P : ratLang.Relations 2,
          ⟨2, P, ![u, v]⟩ ∈ cs₁ ↔ ⟨2, P, ![u, v]⟩ ∈ cs₂ := fun P =>
        (ConstraintSystem.agreesOnShared_iff.mp hag) 2 P ![u, v] fun i => by
          fin_cases i
          · exact hu
          · exact hv
      have hmem₁ : ∀ P : ratLang.Relations 2,
          Structure.RelMap P ![h₁ u, h₁ v] ↔ ⟨2, P, ![u, v]⟩ ∈ cs₁ := by
        intro P
        constructor
        · intro hP
          rcases (ConstraintSystem.isComplete_iff.mp hcomp₁) 2 with hempty | huniq
          · exact False.elim (hempty.false P)
          · obtain ⟨Q, hQmem, _⟩ := huniq ![u, v] fun i => by
              fin_cases i <;> [exact hu.1; exact hv.1]
            have hQsat : Structure.RelMap Q ![h₁ u, h₁ v] := by
              have := (ConstraintSystem.isSolution_iff.mp hh₁) ⟨2, Q, ![u, v]⟩ hQmem
              convert this using 1; funext i; fin_cases i <;> rfl
            rcases (isJEPD_iff.mp ratDomain_isJEPD) 2 (by decide) with hempty | hpart
            · exact False.elim (hempty.false P)
            · obtain ⟨R, _, hRuniq⟩ := hpart ![h₁ u, h₁ v]
              have hPQ : P = Q := (hRuniq P hP).trans (hRuniq Q hQsat).symm
              exact hPQ ▸ hQmem
        · intro hmem
          have := (ConstraintSystem.isSolution_iff.mp hh₁) ⟨2, P, ![u, v]⟩ hmem
          convert this using 1; funext i; fin_cases i <;> rfl
      have hmem₂ : ∀ P : ratLang.Relations 2,
          Structure.RelMap P ![h₂ u, h₂ v] ↔ ⟨2, P, ![u, v]⟩ ∈ cs₂ := by
        intro P
        constructor
        · intro hP
          rcases (ConstraintSystem.isComplete_iff.mp hcomp₂) 2 with hempty | huniq
          · exact False.elim (hempty.false P)
          · obtain ⟨Q, hQmem, _⟩ := huniq ![u, v] fun i => by
              fin_cases i <;> [exact hu.2; exact hv.2]
            have hQsat : Structure.RelMap Q ![h₂ u, h₂ v] := by
              have := (ConstraintSystem.isSolution_iff.mp hh₂) ⟨2, Q, ![u, v]⟩ hQmem
              convert this using 1; funext i; fin_cases i <;> rfl
            rcases (isJEPD_iff.mp ratDomain_isJEPD) 2 (by decide) with hempty | hpart
            · exact False.elim (hempty.false P)
            · obtain ⟨R, _, hRuniq⟩ := hpart ![h₂ u, h₂ v]
              have hPQ : P = Q := (hRuniq P hP).trans (hRuniq Q hQsat).symm
              exact hPQ ▸ hQmem
        · intro hmem
          have := (ConstraintSystem.isSolution_iff.mp hh₂) ⟨2, P, ![u, v]⟩ hmem
          convert this using 1; funext i; fin_cases i <;> rfl
      exact ⟨(hmem₂ .lt).trans ((hRel .lt).symm.trans (hmem₁ .lt).symm),
        (hmem₂ .eq).trans ((hRel .eq).symm.trans (hmem₁ .eq).symm)⟩
    let S : ratLang.Substructure ℚ :=
      { carrier := h₂ '' (shared : Set ℕ)
        fun_mem := fun fn _ _ => fn.elim }
    have hFinS : Finite S := (shared.finite_toSet.image h₂).to_subtype
    have hSFG : S.FG := Substructure.FG.of_finite
    let preVar : S → ℕ := fun y => Classical.choose y.2
    have hpreSpec : ∀ y : S, preVar y ∈ shared ∧ h₂ (preVar y) = y.1 := fun y =>
      Classical.choose_spec y.2
    have hpreMem : ∀ y : S, preVar y ∈ cs₁.vars ∧ preVar y ∈ cs₂.vars := fun y =>
      (Finset.mem_filter.mp (hpreSpec y).1).2
    let fEmb : S ↪[ratLang] ℚ :=
      { toFun := fun y => h₁ (preVar y)
        inj' := fun y₁ y₂ heq => by
          apply Subtype.ext
          rw [← (hpreSpec y₁).2, ← (hpreSpec y₂).2]
          exact (hRelEq (hpreMem y₁) (hpreMem y₂)).2.mpr heq
        map_fun' := fun fn _ => fn.elim
        map_rel' := fun {n} r ys => by
          match n, r with
          | 2, RatRel.lt =>
            change h₁ (preVar (ys 0)) < h₁ (preVar (ys 1)) ↔ (ys 0).1 < (ys 1).1
            rw [← (hpreSpec (ys 0)).2, ← (hpreSpec (ys 1)).2]
            exact (hRelEq (hpreMem (ys 0)) (hpreMem (ys 1))).1.symm
          | 2, RatRel.eq =>
            change h₁ (preVar (ys 0)) = h₁ (preVar (ys 1)) ↔ (ys 0).1 = (ys 1).1
            rw [← (hpreSpec (ys 0)).2, ← (hpreSpec (ys 1)).2]
            exact (hRelEq (hpreMem (ys 0)) (hpreMem (ys 1))).2.symm
          | 2, RatRel.gt =>
            change h₁ (preVar (ys 1)) < h₁ (preVar (ys 0)) ↔ (ys 1).1 < (ys 0).1
            rw [← (hpreSpec (ys 0)).2, ← (hpreSpec (ys 1)).2]
            exact (hRelEq (hpreMem (ys 1)) (hpreMem (ys 0))).1.symm }
    obtain ⟨g, hg⟩ := ratDomain_isUltrahomogeneous S hSFG fEmb
    have hgShared : ∀ v ∈ shared, g (h₂ v) = h₁ v := by
      intro v hv
      have hmemS : h₂ v ∈ S.carrier := ⟨v, hv, rfl⟩
      have h1 := congrArg (fun (e : S ↪[ratLang] ℚ) => e ⟨h₂ v, hmemS⟩) hg
      have h2 : g (h₂ v) = h₁ (preVar ⟨h₂ v, hmemS⟩) := h1.symm
      rw [h2]
      have h3 := (hpreSpec ⟨h₂ v, hmemS⟩).2
      exact (hRelEq (hpreMem ⟨h₂ v, hmemS⟩) (Finset.mem_filter.mp hv).2).2.mp h3
    let h : ℕ → ℚ := fun v => if v ∈ cs₁.vars then h₁ v else g (h₂ v)
    rw [ConstraintSystem.satisfiable_iff]
    refine ⟨h, ConstraintSystem.isSolution_iff.mpr fun c hc => ?_⟩
    rcases hFsub hc with hc₁ | hc₂
    · have heq : h ∘ c.args = h₁ ∘ c.args := by
        funext i
        have hi : c.args i ∈ cs₁.vars := ConstraintSystem.mem_vars_iff.mpr ⟨c, hc₁, i, rfl⟩
        simp [h, hi]
      rw [heq]
      exact (ConstraintSystem.isSolution_iff.mp hh₁) c hc₁
    · have heq : h ∘ c.args = g ∘ (h₂ ∘ c.args) := by
        funext i
        by_cases hi₁ : c.args i ∈ cs₁.vars
        · have hi₂ : c.args i ∈ cs₂.vars := ConstraintSystem.mem_vars_iff.mpr ⟨c, hc₂, i, rfl⟩
          have hiSh : c.args i ∈ shared := by
            simp only [shared, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap]
            exact ⟨⟨c, FinConstraintSystem.mem_toSet.mp hc, List.mem_ofFn.mpr ⟨i, rfl⟩⟩, hi₁, hi₂⟩
          simp [h, hi₁, hgShared _ hiSh]
        · simp [h, hi₁]
      rw [heq]
      exact (g.toEmbedding.map_rel' c.pred (h₂ ∘ c.args)).mpr
        ((ConstraintSystem.isSolution_iff.mp hh₂) c hc₂)
  · intro hunion
    obtain ⟨h, hh⟩ := ConstraintSystem.satisfiable_iff.mp hunion
    rw [ConstraintSystem.isSolution_iff] at hh
    exact ⟨ConstraintSystem.satisfiable_iff.mpr ⟨h, ConstraintSystem.isSolution_iff.mpr
        fun c hc => hh c (Or.inl hc)⟩,
      ConstraintSystem.satisfiable_iff.mpr ⟨h, ConstraintSystem.isSolution_iff.mpr
        fun c hc => hh c (Or.inr hc)⟩⟩

/-- $\mathfrak{Q}$ is a patchwork (`main.tex:292-298, 323`). -/
theorem ratDomain_isPatchwork : IsPatchwork ratLang ℚ where
  jepd := ratDomain_isJEPD
  jd := ratDomain_isJD
  ap := ratDomain_hasAP

/-- $\mathfrak{Q}$ is $\omega$-admissible (`main.tex:306-323`). -/
theorem ratDomain_isOmegaAdmissible : IsOmegaAdmissible ratVocab ℚ where
  sig := ratDomain_sig
  patchwork := ratDomain_isPatchwork
  omegaCompact := ratDomain_isHomOmegaCompact

/-! ### Polynomial-Time Decidability of $\mathfrak{Q}$'s Relations and $\mathrm{CSP}(\mathfrak{Q})$
-/

private def ratLtDec (q₁ q₂ : ℚ) : Bool :=
  let s₁ := decide (q₁.num < 0)
  let s₂ := decide (q₂.num < 0)
  if s₁ && !s₂ then true
  else if !s₁ && s₂ then false
  else if !s₁ then decide (q₁.num.natAbs * q₂.den < q₂.num.natAbs * q₁.den)
  else decide (q₂.num.natAbs * q₁.den < q₁.num.natAbs * q₂.den)

private theorem ratLtDec_eq_true_iff (q₁ q₂ : ℚ) : ratLtDec q₁ q₂ = true ↔ q₁ < q₂ := by
  have hlt : q₁ < q₂ ↔ q₁.num * (q₂.den : ℤ) < q₂.num * (q₁.den : ℤ) := Rat.lt_iff q₁ q₂
  rw [hlt]
  have hd1 : (0 : ℤ) < q₁.den := Nat.cast_pos.mpr q₁.pos
  have hd2 : (0 : ℤ) < q₂.den := Nat.cast_pos.mpr q₂.pos
  unfold ratLtDec
  by_cases h1 : q₁.num < 0 <;> by_cases h2 : q₂.num < 0
  · simp only [h1, h2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have ha1 : (q₁.num.natAbs : ℤ) = -q₁.num := by omega
    have ha2 : (q₂.num.natAbs : ℤ) = -q₂.num := by omega
    constructor
    · intro h
      have hz : (q₂.num.natAbs : ℤ) * (q₁.den : ℤ) < (q₁.num.natAbs : ℤ) * (q₂.den : ℤ) := by
        exact_mod_cast h
      rw [ha1, ha2] at hz; linarith
    · intro h
      have hz : (q₂.num.natAbs : ℤ) * (q₁.den : ℤ) < (q₁.num.natAbs : ℤ) * (q₂.den : ℤ) := by
        rw [ha1, ha2]; linarith
      exact_mod_cast hz
  · simp only [h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte,
      true_iff]
    nlinarith
  · simp only [h1, h2, decide_false, decide_true, Bool.not_true, Bool.and_false, Bool.not_false,
      Bool.and_true, ↓reduceIte, Bool.false_eq_true, false_iff]
    nlinarith
  · simp only [h1, h2, decide_false, Bool.not_false, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have ha1 : (q₁.num.natAbs : ℤ) = q₁.num := by omega
    have ha2 : (q₂.num.natAbs : ℤ) = q₂.num := by omega
    constructor
    · intro h
      have hz : (q₁.num.natAbs : ℤ) * (q₂.den : ℤ) < (q₂.num.natAbs : ℤ) * (q₁.den : ℤ) := by
        exact_mod_cast h
      rw [ha1, ha2] at hz; linarith
    · intro h
      have hz : (q₁.num.natAbs : ℤ) * (q₂.den : ℤ) < (q₂.num.natAbs : ℤ) * (q₁.den : ℤ) := by
        rw [ha1, ha2]; linarith
      exact_mod_cast hz

private theorem computableInPolyTime_ratLtDec :
    ComputableInPolyTime (fun p : ℚ × ℚ => ratLtDec p.1 p.2) (encPair encRat encRat) encBool := by
  have hQ : ComputableInPolyTime
      (fun q : ℚ => (decide (q.num < 0), (q.num.natAbs, q.den)))
      encRat (encPair encBool (encPair encNat encNat)) :=
    id'.of_enc_eq fun q => by rw [encRat_apply]
  have h1 := hQ.comp (fst encRat encRat)
  have h2 := hQ.comp (snd encRat encRat)
  have hs1 := (fst encBool (encPair encNat encNat)).comp h1
  have hs2 := (fst encBool (encPair encNat encNat)).comp h2
  have ha1 := (fst encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp h1)
  have hb1 := (snd encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp h1)
  have ha2 := (fst encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp h2)
  have hb2 := (snd encNat encNat).comp ((snd encBool (encPair encNat encNat)).comp h2)
  have hpos := binary_lt' (binary_mul' ha1 hb2) (binary_mul' ha2 hb1)
  have hneg := binary_lt' (binary_mul' ha2 hb1) (binary_mul' ha1 hb2)
  exact (ite' (bool_and' hs1 (bool_not.comp hs2)) (const true)
    (ite' (bool_and' (bool_not.comp hs1) hs2) (const false)
      (ite' (bool_not.comp hs1) hpos hneg))).of_enc_eq fun _ => rfl

/-- Every relation `<`, `=`, `>` of $\mathfrak{Q}$ is decidable in polynomial time under `encRat`.
-/
theorem ratDomain_relMemP (k : ℕ) (R : ratLang.Relations k) :
    {t : Fin k → ℚ | Structure.RelMap R t} ∈ P (encTuple encRat k) := by
  match k, R with
  | 2, RatRel.lt =>
    have hOfFn : ComputableInPolyTime (List.ofFn (α := ℚ) (n := 2))
        (encTuple encRat 2) (encList encRat) :=
      id'.of_enc_eq fun t => by rw [encTuple_apply]
    have h0 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 0) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 0) (0 : ℚ)).of_enc_eq fun t => by simp
    have h1 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 1) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 1) (0 : ℚ)).of_enc_eq fun t => by simp
    refine mem_P.mpr ⟨fun t => ratLtDec (t 0) (t 1),
      computableInPolyTime_ratLtDec.comp (h0.prod h1), fun t => ?_⟩
    exact (ratLtDec_eq_true_iff (t 0) (t 1)).symm
  | 2, RatRel.gt =>
    have hOfFn : ComputableInPolyTime (List.ofFn (α := ℚ) (n := 2))
        (encTuple encRat 2) (encList encRat) :=
      id'.of_enc_eq fun t => by rw [encTuple_apply]
    have h0 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 0) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 0) (0 : ℚ)).of_enc_eq fun t => by simp
    have h1 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 1) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 1) (0 : ℚ)).of_enc_eq fun t => by simp
    refine mem_P.mpr ⟨fun t => ratLtDec (t 1) (t 0),
      computableInPolyTime_ratLtDec.comp (h1.prod h0), fun t => ?_⟩
    exact (ratLtDec_eq_true_iff (t 1) (t 0)).symm
  | 2, RatRel.eq =>
    have hOfFn : ComputableInPolyTime (List.ofFn (α := ℚ) (n := 2))
        (encTuple encRat 2) (encList encRat) :=
      id'.of_enc_eq fun t => by rw [encTuple_apply]
    have h0 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 0) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 0) (0 : ℚ)).of_enc_eq fun t => by simp
    have h1 : ComputableInPolyTime (fun t : Fin 2 → ℚ => t 1) (encTuple encRat 2) encRat :=
      (listGetDWithInput hOfFn (const 1) (0 : ℚ)).of_enc_eq fun t => by simp
    refine mem_P.mpr ⟨fun t => decide (t 0 = t 1), h0.decide_eq' h1, fun t => by
      change t 0 = t 1 ↔ decide (t 0 = t 1) = true; simp⟩

/-- Every relation of $\mathfrak{Q}$ is decidable in `EXP` under `encRat`. -/
theorem ratDomain_relMemEXP (k : ℕ) (R : ratLang.Relations k) :
    {t : Fin k → ℚ | Structure.RelMap R t} ∈ EXP (encTuple encRat k) :=
  P_subset_EXP (ratDomain_relMemP k R)

private def ratCSPVars (cs : FinConstraintSystem ratLang) : List ℕ :=
  cs.flatMap fun c => List.ofFn c.args

private noncomputable def ratLeEdges (cs : FinConstraintSystem ratLang) : List (ℕ × ℕ) :=
  let vs := ratCSPVars cs
  cs.flatMap fun c =>
    let idx := ratVocab.index ⟨c.arity, c.pred⟩
    let args := List.ofFn c.args
    let u := vs.idxOf (args.getD 0 0)
    let v := vs.idxOf (args.getD 1 0)
    if idx == 0 then [(u, v)]
    else if idx == 1 then [(u, v), (v, u)]
    else [(v, u)]

private noncomputable def ratLtEdges (cs : FinConstraintSystem ratLang) : List (ℕ × ℕ) :=
  let vs := ratCSPVars cs
  cs.flatMap fun c =>
    let idx := ratVocab.index ⟨c.arity, c.pred⟩
    let args := List.ofFn c.args
    let u := vs.idxOf (args.getD 0 0)
    let v := vs.idxOf (args.getD 1 0)
    if idx == 0 then [(u, v)]
    else if idx == 2 then [(v, u)]
    else []

private def bfsStep (edges : List (ℕ × ℕ)) (vis : List Bool) : List Bool :=
  vis.zipIdx.map fun p => p.1 || edges.any fun e => vis.getD e.1 false && (e.2 == p.2)

private def ratReaches (edges : List (ℕ × ℕ)) (N src dst : ℕ) : Bool :=
  ((bfsStep edges)^[N] ((List.range N).map (· == src))).getD dst false

private noncomputable def ratCSPDec (cs : FinConstraintSystem ratLang) : Bool :=
  let N := (ratCSPVars cs).length
  let leE := ratLeEdges cs
  let ltE := ratLtEdges cs
  !ltE.any fun e => ratReaches leE N e.2 e.1

private theorem length_bfsStep (edges : List (ℕ × ℕ)) (vis : List Bool) :
    (bfsStep edges vis).length = vis.length := by
  simp [bfsStep]

private theorem length_iterate_bfsStep (edges : List (ℕ × ℕ)) (vis : List Bool) (m : ℕ) :
    ((bfsStep edges)^[m] vis).length = vis.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', length_bfsStep, ih]

private theorem getD_bfsStep {edges : List (ℕ × ℕ)} {vis : List Bool} {j : ℕ}
    (hj : j < vis.length) :
    (bfsStep edges vis).getD j false =
      (vis.getD j false || edges.any fun e => vis.getD e.1 false && (e.2 == j)) := by
  have hj' : j < (bfsStep edges vis).length := by rw [length_bfsStep]; exact hj
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
  simp [bfsStep]

private theorem ratLe_of_bfsStep {cs : FinConstraintSystem ratLang} (m : ℕ) (src : ℕ)
    (hsrc : src < (ratCSPVars cs).length) :
    ∀ (j : ℕ) (hj : j < (ratCSPVars cs).length),
      ((bfsStep (ratLeEdges cs))^[m]
          ((List.range (ratCSPVars cs).length).map (· == src))).getD j false = true →
      RatLe cs.toSet ((ratCSPVars cs)[src]'hsrc) ((ratCSPVars cs)[j]'hj) := by
  let vs := ratCSPVars cs
  let N := vs.length
  let leE := ratLeEdges cs
  have hedge : ∀ e ∈ leE,
      ∃ (hu : e.1 < N) (hv : e.2 < N), RatLeStep cs.toSet (vs[e.1]'hu) (vs[e.2]'hv) := by
    intro e he
    simp only [leE, ratLeEdges, List.mem_flatMap] at he
    rcases he with ⟨⟨k, P, args⟩, hc, hmem⟩
    match k, P with
    | 2, RatRel.lt =>
      have h0mem : args 0 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
      have h1mem : args 1 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, List.mem_ofFn.mpr ⟨1, rfl⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.lt⟩ = 0 := rfl
      simp only [hidx, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      have ha0 : (List.ofFn args).getD 0 0 = args 0 := by simp
      have ha1 : (List.ofFn args).getD 1 0 = args 1 := by simp
      rw [ha0, ha1] at hmem
      subst hmem
      have hu : vs.idxOf (args 0) < N := List.idxOf_lt_length_of_mem h0mem
      have hv : vs.idxOf (args 1) < N := List.idxOf_lt_length_of_mem h1mem
      refine ⟨hu, hv, ?_⟩
      exact Or.inl ⟨args, (List.getElem_idxOf hu).symm, (List.getElem_idxOf hv).symm,
        Or.inl (FinConstraintSystem.mem_toSet.mpr hc)⟩
    | 2, RatRel.eq =>
      have h0mem : args 0 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.eq, args⟩, hc, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
      have h1mem : args 1 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.eq, args⟩, hc, List.mem_ofFn.mpr ⟨1, rfl⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.eq⟩ = 1 := rfl
      have ha0 : (List.ofFn args).getD 0 0 = args 0 := by simp
      have ha1 : (List.ofFn args).getD 1 0 = args 1 := by simp
      simp only [hidx, ha0, ha1, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hu : vs.idxOf (args 0) < N := List.idxOf_lt_length_of_mem h0mem
      have hv : vs.idxOf (args 1) < N := List.idxOf_lt_length_of_mem h1mem
      rcases hmem with rfl | rfl
      · refine ⟨hu, hv, ?_⟩
        exact Or.inl ⟨args, (List.getElem_idxOf hu).symm, (List.getElem_idxOf hv).symm,
          Or.inr (FinConstraintSystem.mem_toSet.mpr hc)⟩
      · refine ⟨hv, hu, ?_⟩
        exact Or.inr ⟨args, (List.getElem_idxOf hu).symm, (List.getElem_idxOf hv).symm,
          Or.inr (FinConstraintSystem.mem_toSet.mpr hc)⟩
    | 2, RatRel.gt =>
      have h0mem : args 0 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
      have h1mem : args 1 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, List.mem_ofFn.mpr ⟨1, rfl⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.gt⟩ = 2 := rfl
      have ha0 : (List.ofFn args).getD 0 0 = args 0 := by simp
      have ha1 : (List.ofFn args).getD 1 0 = args 1 := by simp
      simp only [hidx, ha0, ha1, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      have hu : vs.idxOf (args 0) < N := List.idxOf_lt_length_of_mem h0mem
      have hv : vs.idxOf (args 1) < N := List.idxOf_lt_length_of_mem h1mem
      refine ⟨hv, hu, ?_⟩
      exact Or.inr ⟨args, (List.getElem_idxOf hu).symm, (List.getElem_idxOf hv).symm,
        Or.inl (FinConstraintSystem.mem_toSet.mpr hc)⟩
  induction m with
  | zero =>
    intro j hj hget
    rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ (by simp [hj])] at hget
    simp only [List.getElem_map, List.getElem_range, beq_iff_eq] at hget
    subst hget
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro j hj hget
    rw [Function.iterate_succ_apply'] at hget
    have hlenM : ((bfsStep leE)^[m] ((List.range N).map (· == src))).length = N := by
      rw [length_iterate_bfsStep]; simp [N]
    rw [getD_bfsStep (by rw [hlenM]; exact hj), Bool.or_eq_true] at hget
    rcases hget with hprev | hany
    · exact ih j hj hprev
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨e, he, hcond⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨heVis, he2⟩ := hcond
      obtain ⟨hu, hv, hstep⟩ := hedge e he
      have hreach := ih e.1 hu heVis
      have hjeq : vs[e.2]'hv = vs[j]'hj := by simp [he2]
      exact Relation.ReflTransGen.tail hreach (hjeq ▸ hstep)

private theorem bfsStep_of_ratLe {cs : FinConstraintSystem ratLang} {u : ℕ}
    (huMem : u ∈ ratCSPVars cs) :
    ∀ {v : ℕ}, RatLe cs.toSet u v → v ∈ ratCSPVars cs →
      ratReaches (ratLeEdges cs) (ratCSPVars cs).length
        ((ratCSPVars cs).idxOf u) ((ratCSPVars cs).idxOf v) = true := by
  let vs := ratCSPVars cs
  let N := vs.length
  let leE := ratLeEdges cs
  let src := vs.idxOf u
  have hsrc : src < N := List.idxOf_lt_length_of_mem huMem
  let init : List Bool := (List.range N).map (· == src)
  have hmono : ∀ m j, j < N →
      ((bfsStep leE)^[m] init).getD j false = true →
      ((bfsStep leE)^[m + 1] init).getD j false = true := by
    intro m j hj hm
    rw [Function.iterate_succ_apply',
      getD_bfsStep (by rw [length_iterate_bfsStep]; simp [init, N, hj]), hm, Bool.true_or]
  have hmonoLe : ∀ {m₁ m₂}, m₁ ≤ m₂ → ∀ j, j < N →
      ((bfsStep leE)^[m₁] init).getD j false = true →
      ((bfsStep leE)^[m₂] init).getD j false = true := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro _ _ h; exact h
    | @step k _ ih => intro j hj h; exact hmono k j hj (ih j hj h)
  have hstepEdge : ∀ a b, RatLeStep cs.toSet a b →
      a ∈ vs ∧ b ∈ vs ∧ (vs.idxOf a, vs.idxOf b) ∈ leE := by
    intro a b hst
    rcases hst with ⟨args, ha, hb, hlt | heq⟩ | ⟨args, ha, hb, hgt | heq⟩
    · have hc := FinConstraintSystem.mem_toSet.mp hlt
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      refine ⟨ham, hbm, List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, ?_⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.lt⟩ = 0 := rfl
      simp [vs, hidx, ha, hb]
    · have hc := FinConstraintSystem.mem_toSet.mp heq
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      refine ⟨ham, hbm, List.mem_flatMap.mpr ⟨⟨2, RatRel.eq, args⟩, hc, ?_⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.eq⟩ = 1 := rfl
      simp [vs, hidx, ha, hb]
    · have hc := FinConstraintSystem.mem_toSet.mp hgt
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      refine ⟨ham, hbm, List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, ?_⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.gt⟩ = 2 := rfl
      simp [vs, hidx, ha, hb]
    · have hc := FinConstraintSystem.mem_toSet.mp heq
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      refine ⟨ham, hbm, List.mem_flatMap.mpr ⟨⟨2, RatRel.eq, args⟩, hc, ?_⟩⟩
      have hidx : ratVocab.index ⟨2, RatRel.eq⟩ = 1 := rfl
      simp [vs, hidx, ha, hb]
  have hfix : bfsStep leE ((bfsStep leE)^[N] init) = (bfsStep leE)^[N] init := by
    let cnt : List Bool → ℕ := fun l => l.count true
    have hcntInc : ∀ m, cnt ((bfsStep leE)^[m] init) ≤ cnt ((bfsStep leE)^[m + 1] init) ∧
        (bfsStep leE ((bfsStep leE)^[m] init) ≠ (bfsStep leE)^[m] init →
          cnt ((bfsStep leE)^[m] init) < cnt ((bfsStep leE)^[m + 1] init)) := by
      intro m
      let l₁ := (bfsStep leE)^[m] init
      let l₂ := bfsStep leE l₁
      have hlen1 : l₁.length = N := by rw [length_iterate_bfsStep]; simp [init, N]
      have hlen2 : l₂.length = N := by rw [length_bfsStep, hlen1]
      have hpt : ∀ j (hj : j < N), l₁[j]'(by omega) = true → l₂[j]'(by omega) = true := by
        intro j hj h1
        have hm := hmono m j hj (by
          rw [List.getD_eq_getElem _ _ (by change j < l₁.length; rw [hlen1]; exact hj)]
          exact h1)
        rw [Function.iterate_succ_apply'] at hm
        rwa [List.getD_eq_getElem _ _ (by change j < l₂.length; rw [hlen2]; exact hj)] at hm
      have hsub : ∀ {a b : List Bool} (hlen : a.length = b.length),
          (∀ j (hj : j < a.length), a[j] = true → b[j]'(hlen ▸ hj) = true) →
          a.count true ≤ b.count true ∧ (a ≠ b → a.count true < b.count true) := by
        intro a
        induction a with
        | nil =>
          intro b hlen _; cases b with
          | nil => simp
          | cons _ _ => simp at hlen
        | cons x xs ih =>
          intro b hlen himp
          cases b with
          | nil => simp at hlen
          | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            obtain ⟨hle', hlt'⟩ := ih hlen fun j hj hx => by
              simpa using himp (j + 1) (by simp; omega) hx
            have h0 : x = true → y = true := fun hx => by simpa using himp 0 (by simp) hx
            cases x <;> cases y
            · simp only [List.count_cons, show (false == true) = false by rfl, Bool.false_eq_true,
                ↓reduceIte, Nat.add_zero]
              exact ⟨hle', fun hne => hlt' fun heq => hne (by simp [heq])⟩
            · simp only [List.count_cons, show (false == true) = false by rfl, Bool.false_eq_true,
                beq_self_eq_true, ↓reduceIte, Nat.add_zero]
              exact ⟨by omega, fun _ => by omega⟩
            · exact False.elim (Bool.noConfusion (h0 rfl))
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
              exact ⟨by omega, fun hne => by
                have := hlt' fun heq => hne (by simp [heq]); omega⟩
      obtain ⟨hle', hlt'⟩ := hsub (by rw [hlen1, hlen2]) (fun j hj => hpt j (by omega))
      rw [Function.iterate_succ_apply']
      exact ⟨hle', fun hne => hlt' hne.symm⟩
    by_contra hne
    have hstrict : ∀ k ≤ N, k + 1 ≤ cnt ((bfsStep leE)^[k] init) := by
      intro k hk
      induction k with
      | zero =>
        have hsrcT : init[src]'(by simp [init, N, hsrc]) = true := by simp [init]
        have hmem : true ∈ init := hsrcT ▸ List.getElem_mem _
        exact List.count_pos_iff.mpr hmem
      | succ k ih =>
        have hneK : bfsStep leE ((bfsStep leE)^[k] init) ≠ (bfsStep leE)^[k] init := by
          intro hEq
          have hconst : ∀ d, (bfsStep leE)^[k + d] init = (bfsStep leE)^[k] init := by
            intro d
            induction d with
            | zero => rfl
            | succ d ihd =>
              have hadd : k + (d + 1) = (k + d) + 1 := by omega
              rw [hadd, Function.iterate_succ_apply', ihd, hEq]
          have hN := hconst (N - k)
          have hsubN : k + (N - k) = N := by omega
          rw [hsubN] at hN
          exact hne (by rw [hN, hEq])
        have hlt := (hcntInc k).2 hneK
        have := ih (by omega)
        omega
    have hleN : cnt ((bfsStep leE)^[N] init) ≤ N := by
      have hlenInit : init.length = N := by simp [init, N]
      have := List.count_le_length (a := true) (l := (bfsStep leE)^[N] init)
      rwa [length_iterate_bfsStep, hlenInit] at this
    have := hstrict N le_rfl
    omega
  have hvisSrc : ((bfsStep leE)^[N] init).getD src false = true :=
    hmonoLe (Nat.zero_le N) src hsrc (by
      rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ (by simp [init, N, hsrc])]
      simp [init])
  intro v hle
  induction hle with
  | refl => intro _; exact hvisSrc
  | @tail b c _ hstep ih =>
    intro _
    obtain ⟨hbMem, hcMem, hedgeMem⟩ := hstepEdge b c hstep
    have hprev := ih hbMem
    have hcLt : vs.idxOf c < ((bfsStep leE)^[N] init).length := by
      rw [length_iterate_bfsStep]; simp [init, N, List.idxOf_lt_length_of_mem hcMem]
    have hget := getD_bfsStep (edges := leE) hcLt
    rw [hfix] at hget
    change ((bfsStep leE)^[N] init).getD (vs.idxOf c) false = true
    rw [hget, Bool.or_eq_true]
    right
    rw [List.any_eq_true]
    exact ⟨(vs.idxOf b, vs.idxOf c), hedgeMem,
      (Bool.and_eq_true _ _).mpr ⟨by simpa [ratReaches, leE, N, init, src, vs] using hprev,
        beq_self_eq_true _⟩⟩

private theorem ratCSPDec_eq_true_iff (cs : FinConstraintSystem ratLang) :
    ratCSPDec cs = true ↔ cs.toSet.Satisfiable ℚ := by
  rw [rat_cs_satisfiable_iff_noStrictCycle]
  let vs := ratCSPVars cs
  let N := vs.length
  unfold ratCSPDec
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and]
  constructor
  · intro hno u ⟨a, b, h1, h2, h3⟩
    have hba : RatLe cs.toSet b a := Relation.ReflTransGen.trans h3 h1
    rcases h2 with ⟨args, ha, hb, hlt⟩ | ⟨args, ha, hb, hgt⟩
    · have hc := FinConstraintSystem.mem_toSet.mp hlt
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      have heMem : (vs.idxOf a, vs.idxOf b) ∈ ratLtEdges cs := by
        refine List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, ?_⟩
        have hidx : ratVocab.index ⟨2, RatRel.lt⟩ = 0 := rfl
        simp [vs, hidx, ha, hb]
      exact hno _ heMem (bfsStep_of_ratLe hbm hba ham)
    · have hc := FinConstraintSystem.mem_toSet.mp hgt
      have hbm : b ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨0, ha⟩⟩
      have ham : a ∈ vs := List.mem_flatMap.mpr ⟨_, hc, List.mem_ofFn.mpr ⟨1, hb⟩⟩
      have heMem : (vs.idxOf a, vs.idxOf b) ∈ ratLtEdges cs := by
        refine List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, ?_⟩
        have hidx : ratVocab.index ⟨2, RatRel.gt⟩ = 2 := rfl
        simp [vs, hidx, ha, hb]
      exact hno _ heMem (bfsStep_of_ratLe hbm hba ham)
  · intro hno e he hreach
    simp only [ratLtEdges, List.mem_flatMap] at he
    rcases he with ⟨⟨k, P, args⟩, hc, hmem⟩
    match k, P with
    | 2, RatRel.lt =>
      have h0mem : args 0 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
      have h1mem : args 1 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.lt, args⟩, hc, List.mem_ofFn.mpr ⟨1, rfl⟩⟩
      have hu : vs.idxOf (args 0) < N := List.idxOf_lt_length_of_mem h0mem
      have hv : vs.idxOf (args 1) < N := List.idxOf_lt_length_of_mem h1mem
      have hget0 : vs[vs.idxOf (args 0)]'hu = args 0 := List.getElem_idxOf hu
      have hget1 : vs[vs.idxOf (args 1)]'hv = args 1 := List.getElem_idxOf hv
      have hidx : ratVocab.index ⟨2, RatRel.lt⟩ = 0 := rfl
      have ha0 : (List.ofFn args).getD 0 0 = args 0 := by simp
      have ha1 : (List.ofFn args).getD 1 0 = args 1 := by simp
      simp only [hidx, ha0, ha1, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      have hle := ratLe_of_bfsStep N (vs.idxOf (args 1)) hv (vs.idxOf (args 0)) hu (by
        simpa [ratReaches, N] using hreach)
      rw [hget0, hget1] at hle
      exact hno (args 0) ⟨args 0, args 1, Relation.ReflTransGen.refl,
        Or.inl ⟨args, rfl, rfl, FinConstraintSystem.mem_toSet.mpr hc⟩, hle⟩
    | 2, RatRel.eq =>
      have hidx : ratVocab.index ⟨2, RatRel.eq⟩ = 1 := rfl
      simp [hidx] at hmem
    | 2, RatRel.gt =>
      have h0mem : args 0 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
      have h1mem : args 1 ∈ vs :=
        List.mem_flatMap.mpr ⟨⟨2, RatRel.gt, args⟩, hc, List.mem_ofFn.mpr ⟨1, rfl⟩⟩
      have hu : vs.idxOf (args 0) < N := List.idxOf_lt_length_of_mem h0mem
      have hv : vs.idxOf (args 1) < N := List.idxOf_lt_length_of_mem h1mem
      have hget0 : vs[vs.idxOf (args 0)]'hu = args 0 := List.getElem_idxOf hu
      have hget1 : vs[vs.idxOf (args 1)]'hv = args 1 := List.getElem_idxOf hv
      have hidx : ratVocab.index ⟨2, RatRel.gt⟩ = 2 := rfl
      have ha0 : (List.ofFn args).getD 0 0 = args 0 := by simp
      have ha1 : (List.ofFn args).getD 1 0 = args 1 := by simp
      simp only [hidx, ha0, ha1, show (2 == 0) = false by rfl, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem
      have hle := ratLe_of_bfsStep N (vs.idxOf (args 0)) hu (vs.idxOf (args 1)) hv (by
        simpa [ratReaches, N] using hreach)
      rw [hget0, hget1] at hle
      exact hno (args 1) ⟨args 1, args 0, Relation.ReflTransGen.refl,
        Or.inr ⟨args, rfl, rfl, FinConstraintSystem.mem_toSet.mpr hc⟩, hle⟩

private theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => bfsStep p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encBits) encBits := by
  let encE := encList (encPair encUnary encUnary)
  let encIn := encPair encE encBits
  have hE := fst encE encBits
  have hV := snd encE encBits
  have hZ : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool => p.2.zipIdx)
      encIn (encList (encPair encBool encUnary)) :=
    (zipIdx encBool).comp (bitsToList.comp hV)
  refine (mapToBitsWithInput hZ ?_).of_enc_eq fun _ => rfl
  let encElem := encPair encBool encUnary
  let encCtx := encPair encIn encElem
  have hq := fst encIn encElem
  have hp := snd encIn encElem
  have hb := (fst encBool encUnary).comp hp
  have hj := (snd encBool encUnary).comp hp
  have hany : ComputableInPolyTime
      (fun r : (List (ℕ × ℕ) × List Bool) × (Bool × ℕ) =>
        r.1.1.any fun e => r.1.2.getD e.1 false && (e.2 == r.2.2))
      encCtx encBool := by
    refine anyWithInput (hE.comp hq) ?_
    let encA := encPair encCtx (encPair encUnary encUnary)
    have hr := fst encCtx (encPair encUnary encUnary)
    have he := snd encCtx (encPair encUnary encUnary)
    have hvis := bitsGetDWithInput (hV.comp (hq.comp hr)) ((fst encUnary encUnary).comp he) false
    have heq := ((snd encUnary encUnary).comp he).beq (hj.comp hr)
    exact bool_and' hvis heq
  exact bool_or' hb hany

private theorem computableInPolyTime_ratReaches :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => ratReaches p.1.1 p.1.2 p.2.2 p.2.1)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encPair encUnary encUnary)) encBool := by
  let encE := encList (encPair encUnary encUnary)
  let encIn := encPair (encPair encE encUnary) (encPair encUnary encUnary)
  have hE : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1)
      encIn encE := (fst encE encUnary).comp (fst _ _)
  have hN : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.2)
      encIn encUnary := (snd encE encUnary).comp (fst _ _)
  have hDst : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.1)
      encIn encUnary := (fst encUnary encUnary).comp (snd _ _)
  have hSrc : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      encIn encUnary := (snd encUnary encUnary).comp (snd _ _)
  have hInit : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => (List.range p.1.2).map (· == p.2.2))
      encIn encBits :=
    mapToBitsWithInput (range.comp hN) ((snd encIn encUnary).beq (hSrc.comp (fst encIn encUnary)))
  have hIter : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        (bfsStep p.1.1)^[p.1.2] ((List.range p.1.2).map (· == p.2.2)))
      encIn encBits :=
    iterateWith_of_bounded_growth (encPar := encE) (encState := encBits)
      (par := fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.1)
      (count := fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.1.2)
      (init := fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => (List.range p.1.2).map (· == p.2.2))
      (step := bfsStep) hE hN hInit computableInPolyTime_bfsStep
      (growth := fun _ => 0) (.const 0) fun e s => by
        simp [encBits_apply, length_bfsStep]
  exact (bitsGetDWithInput hIter hDst false).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_ratCSPDec :
    ComputableInPolyTime ratCSPDec (encConstraintSystem ratVocab) encBool := by
  have hCSList : ComputableInPolyTime (id : FinConstraintSystem ratLang → _)
      (encConstraintSystem ratVocab) (encList (encConstraint ratVocab)) :=
    id'.of_enc_eq fun cs => by rw [encConstraintSystem_apply]; rfl
  have hCPair : ComputableInPolyTime
      (fun c : Constraint ratLang ℕ => (ratVocab.index ⟨c.arity, c.pred⟩, List.ofFn c.args))
      (encConstraint ratVocab) (encPair encNat (encList encNat)) :=
    id'.of_enc_eq fun c => by rw [encConstraint_apply]
  have hCIdx : ComputableInPolyTime
      (fun c : Constraint ratLang ℕ => ratVocab.index ⟨c.arity, c.pred⟩)
      (encConstraint ratVocab) encNat :=
    (fst encNat (encList encNat)).comp hCPair
  have hCArgs : ComputableInPolyTime (fun c : Constraint ratLang ℕ => List.ofFn c.args)
      (encConstraint ratVocab) (encList encNat) :=
    (snd encNat (encList encNat)).comp hCPair
  have hVars : ComputableInPolyTime ratCSPVars (encConstraintSystem ratVocab) (encList encNat) :=
    ((flatten encNat).comp ((map hCArgs).comp hCSList)).of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime (fun cs => (ratCSPVars cs).length)
      (encConstraintSystem ratVocab) encUnary :=
    (length_list encNat).comp hVars
  have hA0 : ComputableInPolyTime (fun c : Constraint ratLang ℕ => (List.ofFn c.args).getD 0 0)
      (encConstraint ratVocab) encNat :=
    listGetDWithInput hCArgs (const 0) 0
  have hA1 : ComputableInPolyTime (fun c : Constraint ratLang ℕ => (List.ofFn c.args).getD 1 0)
      (encConstraint ratVocab) encNat :=
    listGetDWithInput hCArgs (const 1) 0
  have hLeE : ComputableInPolyTime ratLeEdges
      (encConstraintSystem ratVocab) (encList (encPair encUnary encUnary)) := by
    refine (flatMapWithInput hCSList ?_).of_enc_eq fun _ => rfl
    let encIn := encPair (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hcs := fst (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hc := snd (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hidx := hCIdx.comp hc
    have hu := (idxOf encNat).comp ((hVars.comp hcs).prod (hA0.comp hc))
    have hv := (idxOf encNat).comp ((hVars.comp hcs).prod (hA1.comp hc))
    have huv := (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((hu.prod hv).prod (const []))
    have hvu := (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((hv.prod hu).prod (const []))
    have hboth := (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((hu.prod hv).prod hvu)
    exact ite' (hidx.beq (const 0)) huv (ite' (hidx.beq (const 1)) hboth hvu)
  have hLtE : ComputableInPolyTime ratLtEdges
      (encConstraintSystem ratVocab) (encList (encPair encUnary encUnary)) := by
    refine (flatMapWithInput hCSList ?_).of_enc_eq fun _ => rfl
    let encIn := encPair (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hcs := fst (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hc := snd (encConstraintSystem ratVocab) (encConstraint ratVocab)
    have hidx := hCIdx.comp hc
    have hu := (idxOf encNat).comp ((hVars.comp hcs).prod (hA0.comp hc))
    have hv := (idxOf encNat).comp ((hVars.comp hcs).prod (hA1.comp hc))
    have huv := (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((hu.prod hv).prod (const []))
    have hvu := (ComputableInPolyTime.cons (encPair encUnary encUnary)).comp
      ((hv.prod hu).prod (const []))
    exact ite' (hidx.beq (const 0)) huv (ite' (hidx.beq (const 2)) hvu (const []))
  have hany : ComputableInPolyTime
      (fun cs : FinConstraintSystem ratLang =>
        (ratLtEdges cs).any fun e => ratReaches (ratLeEdges cs) (ratCSPVars cs).length e.2 e.1)
      (encConstraintSystem ratVocab) encBool :=
    anyWith computableInPolyTime_ratReaches (hLeE.prod hN) hLtE
  exact (bool_not.comp hany).of_enc_eq fun _ => rfl

/-- $\mathrm{CSP}(\mathfrak{Q}) \in \mathsf{P}$ (`main.tex:288, 323`). -/
theorem ratDomain_cspMemP : CSP (L := ratLang) ℚ ∈ P (encConstraintSystem ratVocab) :=
  mem_P.mpr ⟨ratCSPDec, computableInPolyTime_ratCSPDec, fun cs => by
    rw [mem_CSP_iff]; exact (ratCSPDec_eq_true_iff cs).symm⟩

/-- $\mathrm{CSP}(\mathfrak{Q}) \in \mathsf{EXP}$ (`main.tex:288, 323`). -/
theorem ratDomain_cspMemEXP : CSP (L := ratLang) ℚ ∈ EXP (encConstraintSystem ratVocab) :=
  P_subset_EXP ratDomain_cspMemP

/-- $\mathfrak{Q} = (\mathbb{Q}, <, =, >)$ is $\textsc{ExpTime}$-$\omega$-admissible
(`dfn:omega-admissible`, `main.tex:306-323`). -/
theorem ratDomain_isExpTimeOmegaAdmissible : IsExpTimeOmegaAdmissible ratVocab ℚ where
  toIsOmegaAdmissible := ratDomain_isOmegaAdmissible
  cspMemEXP := ratDomain_cspMemEXP


end Papers.arxiv_2405_19096
