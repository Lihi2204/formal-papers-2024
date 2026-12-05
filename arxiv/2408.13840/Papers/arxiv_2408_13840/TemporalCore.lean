module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import Papers.arxiv_2408_13840.SymmetryTools
public import Papers.arxiv_2408_13840.Equality
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Mathlib.ModelTheory.Order
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.PSpace
import Mathlib.ModelTheory.Fraisse
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith

/-!
# Temporal Languages: Core Semantics, `lem:temp-1`, and Source-Discrepancy Witnesses

Formalizes the structural foundation of Section 5.2 and the temporal appendix
(`main.tex:426-433`, `749-826`):

* `orderRatStructure`, `IsTemporalLanguage`, `orderVocab`, ultrahomogeneity, finite boundedness,
  `OrderIso ℚ ℚ`-invariance characterization, duality, and `PSPACE` membership.
* Disproof of `lem:temporal-disjunction` (`main.tex:756-759`) for `n = 3`
  (`temporalDisjunction_counterexample`) together with its sharp repairs
  (`temporalDisjunction_sharp_le_two`, `temporalDisjunction_sharp_inj`).
* Strictly-less semantics `RealizeLt` (`∀^<`), `ModelsLt`, `StrictlyLessOptimal`.
* **Lemma `lem:temp-1`** (`breaksOr_of_all_ne_lt_single`), multi-block
  `breaksOr_of_prefix_ne_lt`, and the repaired **Temporal Corollary**
  (`strictlyLessOptimal_iff_not_breaksOr`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity

/-! ### Temporal languages (`main.tex:426-429`) -/

section TemporalSetup

/-- Canonical `Language.order`-structure `(ℚ; ≤)` on `ℚ`. -/
@[instance_reducible, expose] def orderRatStructure : Language.order.Structure ℚ :=
  Language.orderStructure ℚ

/-- A **temporal language** (`main.tex:427-428`) is a first-order reduct of `(ℚ; <)`
(equivalently `(ℚ; ≤)`, since `<` and `≤` are mutually first-order interdefinable via `=`). -/
abbrev IsTemporalLanguage (L : Language.{0, 0}) [L.Structure ℚ] : Prop :=
  @IsFOReduct Language.order L ℚ orderRatStructure _

/-- Finite vocabulary for `Language.order` (single binary relation symbol `≤`). -/
@[expose] def orderVocab : Vocabulary Language.order where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .le⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := by
        rintro ⟨n, r⟩
        cases r
        rfl }

/-- `(ℚ; ≤)` is ultrahomogeneous. -/
theorem isUltrahomogeneous_order_rat :
    @Language.IsUltrahomogeneous Language.order ℚ orderRatStructure := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  exact (Language.isFraisseLimit_of_countable_nonempty_dlo ℚ).ultrahomogeneous

private def isLinOrdBool {d : ℕ} (R : Fin d → Fin d → Bool) : Prop :=
  (∀ x, R x x = true) ∧
  (∀ x y, R x y = true → R y x = true → x = y) ∧
  (∀ x y, R x y = true ∨ R y x = true) ∧
  (∀ x y z, R x y = true → R y z = true → R x z = true)

@[instance_reducible] private def structOfBoolRel {d : ℕ} (R : Fin d → Fin d → Bool) :
    Language.order.Structure (Fin d) where
  RelMap | .le => fun x => R (x 0) (x 1) = true

private theorem models_linearOrderTheory_iff {d : ℕ} (T : Language.order.Structure (Fin d)) :
    (@Theory.Model Language.order (Fin d) T Language.order.linearOrderTheory) ↔
      (∀ x, T.RelMap .le ![x, x]) ∧
      (∀ x y, T.RelMap .le ![x, y] → T.RelMap .le ![y, x] → x = y) ∧
      (∀ x y, T.RelMap .le ![x, y] ∨ T.RelMap .le ![y, x]) ∧
      (∀ x y z, T.RelMap .le ![x, y] → T.RelMap .le ![y, z] → T.RelMap .le ![x, z]) := by
  let _ : Language.order.Structure (Fin d) := T
  simp only [Language.linearOrderTheory, Language.partialOrderTheory, Language.preorderTheory,
    Theory.model_insert_iff, Theory.model_singleton_iff,
    Relations.realize_total, Relations.realize_antisymmetric,
    Relations.realize_reflexive, Relations.realize_transitive]
  exact ⟨fun ⟨ht, ha, hr, htr⟩ =>
      ⟨hr.refl, fun x y h1 h2 => ha.antisymm x y h1 h2, ht.total,
        fun x y z h1 h2 => htr.trans x y z h1 h2⟩,
    fun ⟨hr, ha, ht, htr⟩ => ⟨⟨ht⟩, ⟨ha⟩, ⟨hr⟩, ⟨htr⟩⟩⟩

/-- `(ℚ; ≤)` is finitely bounded: its age is the class of finite linear orders, characterized by
forbidding all non-linear-order structures of size at most `3`. -/
theorem isFinitelyBounded_order_rat :
    @IsFinitelyBounded Language.order ℚ orderRatStructure := by
  classical
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let Bad := { p : Σ d : Fin 4, (Fin d.1 → Fin d.1 → Bool) // ¬ isLinOrdBool p.2 }
  let eBad : Bad ≃ Fin (Fintype.card Bad) := Fintype.equivFin Bad
  refine ⟨Fintype.card Bad, fun i => (eBad.symm i).1.1.1,
    fun i => structOfBoolRel (eBad.symm i).1.2, fun k T => ?_⟩
  have hage :
      Nonempty (@Language.Embedding Language.order (Fin k) ℚ T (Language.orderStructure ℚ)) ↔
      @Theory.Model Language.order (Fin k) T Language.order.linearOrderTheory := by
    let _ : Language.order.Structure (Fin k) := T
    have hmem : (CategoryTheory.Bundled.of (Fin k) :
        CategoryTheory.Bundled.{0} Language.order.Structure) ∈ Language.order.age ℚ ↔
        Finite (Fin k) ∧ Fin k ⊨ Language.order.linearOrderTheory := by
      rw [Language.dlo_age ℚ]; rfl
    have hfin : Finite (CategoryTheory.Bundled.of (Fin k) :
        CategoryTheory.Bundled.{0} Language.order.Structure) := Finite.of_fintype (Fin k)
    have hfin2 : Finite (Fin k) := Finite.of_fintype (Fin k)
    simp only [Language.age, Set.mem_ofPred_eq, Structure.fg_iff_finite, hfin, hfin2,
      true_and] at hmem
    exact hmem
  constructor
  · rintro ⟨emb⟩ i
    let _ : Language.order.Structure (Fin (eBad.symm i).1.1.1) :=
      structOfBoolRel (eBad.symm i).1.2
    let _ : Language.order.Structure (Fin k) := T
    refine ⟨fun emb' => ?_⟩
    have hlin : Fin (eBad.symm i).1.1.1 ⊨ Language.order.linearOrderTheory := by
      have hcomp : Nonempty (Fin (eBad.symm i).1.1.1 ↪[Language.order] ℚ) :=
        ⟨emb.comp emb'⟩
      have hmem : (CategoryTheory.Bundled.of (Fin (eBad.symm i).1.1.1) :
          CategoryTheory.Bundled.{0} Language.order.Structure) ∈ Language.order.age ℚ :=
        ⟨Structure.fg_iff_finite.mpr (Finite.of_fintype (Fin (eBad.symm i).1.1.1)), hcomp⟩
      rw [Language.dlo_age ℚ] at hmem
      exact hmem.2
    exact (eBad.symm i).2 ((models_linearOrderTheory_iff _).mp hlin)
  · intro hforb
    rw [hage, models_linearOrderTheory_iff]
    -- Helper: any injective map `f : Fin d → Fin k` (`d < 4`) induces a linear order on `Fin d`.
    have hind : ∀ (d : Fin 4) (f : Fin d.1 → Fin k), Function.Injective f →
        isLinOrdBool (fun a b => decide (T.RelMap .le ![f a, f b])) := by
      intro d f hf
      by_contra hbad
      let p : Bad := ⟨⟨d, fun a b => decide (T.RelMap .le ![f a, f b])⟩, hbad⟩
      let i : Fin (Fintype.card Bad) := eBad p
      have hi : eBad.symm i = p := eBad.symm_apply_apply p
      have hforb_i : IsEmpty (@Language.Embedding Language.order (Fin (eBad.symm i).1.1.1) (Fin k)
          (structOfBoolRel (eBad.symm i).1.2) T) := hforb i
      have hcast : ∀ q : Bad, eBad.symm i = q →
          IsEmpty (@Language.Embedding Language.order (Fin q.1.1.1) (Fin k)
            (structOfBoolRel q.1.2) T) := by
        rintro _ rfl; exact hforb_i
      have hemp := hcast p hi
      let _ : Language.order.Structure (Fin d.1) := structOfBoolRel p.1.2
      let _ : Language.order.Structure (Fin k) := T
      let emb : @Language.Embedding Language.order (Fin d.1) (Fin k)
          (structOfBoolRel p.1.2) T :=
        { toFun := f
          inj' := hf
          map_fun' := fun fn _ => Empty.elim fn
          map_rel' := by
            rintro _ ⟨⟩ x
            have hfx : f ∘ x = ![f (x 0), f (x 1)] := by
              ext i; fin_cases i <;> rfl
            rw [hfx]
            change T.RelMap .le ![f (x 0), f (x 1)] ↔
              decide (T.RelMap .le ![f (x 0), f (x 1)]) = true
            exact (decide_eq_true_iff).symm }
      exact hemp.elim emb
    have hrefl : ∀ x : Fin k, T.RelMap .le ![x, x] := fun x => by
      have h := (hind ⟨1, by omega⟩ (fun _ => x) (fun a b _ => Subsingleton.elim a b)).1
        ⟨0, Nat.zero_lt_one⟩
      exact of_decide_eq_true h
    have hanti : ∀ x y : Fin k, T.RelMap .le ![x, y] → T.RelMap .le ![y, x] → x = y := by
      intro x y hxy hyx
      by_contra hne
      have hinj : Function.Injective ![x, y] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      have h := (hind ⟨2, by omega⟩ ![x, y] hinj).2.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        (by dsimp; exact decide_eq_true hxy) (by dsimp; exact decide_eq_true hyx)
      exact Nat.zero_ne_one (congrArg Fin.val h)
    have htot : ∀ x y : Fin k, T.RelMap .le ![x, y] ∨ T.RelMap .le ![y, x] := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact Or.inl (hrefl x)
      · have hinj : Function.Injective ![x, y] := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all
        have h := (hind ⟨2, by omega⟩ ![x, y] hinj).2.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        simpa using h.imp of_decide_eq_true of_decide_eq_true
    have htrans : ∀ x y z : Fin k, T.RelMap .le ![x, y] → T.RelMap .le ![y, z] →
        T.RelMap .le ![x, z] := by
      intro x y z hxy hyz
      by_cases h1 : x = y
      · rwa [h1]
      · by_cases h2 : y = z
        · rwa [← h2]
        · by_cases h3 : x = z
          · rw [h3]; exact hrefl z
          · have hinj : Function.Injective ![x, y, z] := by
              intro a b hab
              fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
            have h := (hind ⟨3, by omega⟩ ![x, y, z] hinj).2.2.2
              ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
              (by dsimp; exact decide_eq_true hxy) (by dsimp; exact decide_eq_true hyz)
            simpa using of_decide_eq_true h
    exact ⟨hrefl, hanti, htot, htrans⟩

/-- A relational structure on `ℚ` is a temporal language iff every relation is invariant under
all order automorphisms `ℚ ≃o ℚ` (quantifier elimination for DLO + Ryll-Nardzewski). -/
theorem isTemporalLanguage_iff_orderIso_invariant {L : Language.{0, 0}} [L.Structure ℚ] :
    IsTemporalLanguage L ↔
      ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
        Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a := by
  classical
  let _ : Language.order.Structure ℚ := orderRatStructure
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  constructor
  · intro hred n r σ a
    obtain ⟨φ, hφ⟩ := hred r
    let e : ℚ ≃[Language.order] ℚ :=
      { toEquiv := σ.toEquiv
        map_fun' := fun f _ => Empty.elim f
        map_rel' := by
          rintro _ ⟨⟩ x
          change σ (x 0) ≤ σ (x 1) ↔ x 0 ≤ x 1
          exact σ.le_iff_le }
    rw [hφ, hφ]
    exact StrongHomClass.realize_formula e φ
  · intro hinv n r
    let Pat := Fin n → Fin n → Bool
    let validPats : Finset Pat := Finset.univ.filter fun P =>
      ∃ a : Fin n → ℚ, Structure.RelMap r a ∧ ∀ i j, P i j = decide (a i ≤ a j)
    let pairAtom (i j : Fin n) (b : Bool) : Language.order.Formula (Fin n) :=
      if b then (Term.var (Sum.inl i)).le (Term.var (Sum.inl j))
      else ∼((Term.var (Sum.inl i)).le (Term.var (Sum.inl j)))
    let patConj (P : Pat) : Language.order.Formula (Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).toList.foldr
        (fun p acc => (pairAtom p.1 p.2 (P p.1 p.2)) ⊓ acc) ⊤
    let φ : Language.order.Formula (Fin n) :=
      validPats.toList.foldr (fun P acc => patConj P ⊔ acc) ⊥
    have hpatConj : ∀ (P : Pat) (x : Fin n → ℚ),
        (patConj P).Realize x ↔ ∀ i j : Fin n, P i j = decide (x i ≤ x j) := by
      intro P x
      have hfold : ∀ (l : List (Fin n × Fin n)),
          (l.foldr (fun p acc => (pairAtom p.1 p.2 (P p.1 p.2)) ⊓ acc) ⊤).Realize x ↔
            ∀ p ∈ l, P p.1 p.2 = decide (x p.1 ≤ x p.2) := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.foldr_cons, Formula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]
          refine and_congr_left fun _ => ?_
          dsimp only [pairAtom]
          cases hP : P p.1 p.2 <;> simp [Formula.Realize, Term.realize_le]
      rw [hfold]
      exact ⟨fun h i j => h (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _)),
        fun h p _ => h p.1 p.2⟩
    have hdisj : ∀ (l : List Pat) (x : Fin n → ℚ),
        (l.foldr (fun P acc => patConj P ⊔ acc) ⊥).Realize x ↔
          ∃ P ∈ l, (patConj P).Realize x := by
      intro l x
      induction l with
      | nil => simp
      | cons P l ih =>
        simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]
    refine ⟨φ, fun x => ?_⟩
    rw [hdisj]
    constructor
    · intro hrx
      let P : Pat := fun i j => decide (x i ≤ x j)
      have hPmem : P ∈ validPats :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hrx, fun _ _ => rfl⟩
      exact ⟨P, Finset.mem_toList.mpr hPmem, (hpatConj P x).mpr fun _ _ => rfl⟩
    · rintro ⟨P, hP, hPx⟩
      have hP' := (Finset.mem_filter.mp (Finset.mem_toList.mp hP)).2
      obtain ⟨a, hra, haP⟩ := hP'
      have hxP := (hpatConj P x).mp hPx
      have hord : ∀ i j : Fin n, a i < a j ↔ x i < x j := fun i j => by
        have hle1 : a i ≤ a j ↔ x i ≤ x j := by
          have := (haP i j).symm.trans (hxP i j)
          exact decide_eq_decide.mp this
        have hle2 : a j ≤ a i ↔ x j ≤ x i := by
          have := (haP j i).symm.trans (hxP j i)
          exact decide_eq_decide.mp this
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle1, hle2]
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple a x hord
      have hx_eq : x = σ ∘ a := funext fun i => (hσ i).symm
      rw [hx_eq]
      exact (hinv r σ a).mpr hra

/-- Duality preserves temporal languages. -/
theorem isTemporalLanguage_dual {L : Language.{0, 0}} [L.IsRelational] [S : L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) :
    @IsTemporalLanguage L (@dualStructure L _ ℚ S) := by
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isTemporalLanguage_iff_orderIso_invariant.mp hTemp
  rw [@isTemporalLanguage_iff_orderIso_invariant L (@dualStructure L _ ℚ S)]
  exact fun r σ a => not_congr (hinv r σ a)

/-- Every temporal language has model-checking in `PSPACE` (via `prop:in-Pspace`). -/
theorem mem_PSPACE_MC_of_isTemporalLanguage {L : Language.{0, 0}}
    (v : Vocabulary L) [L.Structure ℚ] (hTemp : IsTemporalLanguage L) :
    MC L ℚ ∈ PSPACE (encPEFSentence v) := by
  let _ : Language.order.Structure ℚ := orderRatStructure
  exact mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous orderVocab v
    hTemp isFinitelyBounded_order_rat isUltrahomogeneous_order_rat

end TemporalSetup

/-! ### Disproof and sharp repairs of `lem:temporal-disjunction` (`main.tex:756-759`) -/

section TemporalDisjunctionNotes

/-- Counterexample to `lem:temporal-disjunction` (`main.tex:756-759`) for `n = 3`:
for the FO relation `ψ(v₀, v₁, v₂) := v₀ < v₁ ∧ v₁ = v₂` over `(ℚ; <)`, its `S₃`-symmetrization
`S(v₀, v₁, v₂) := ⋁_{π ∈ S₃} ψ(v_{π(0)}, v_{π(1)}, v_{π(2)})` holds on `(0, 1, 1)` (at `π = 1`)
but fails on `(1, 0, 0)` (which is the image of `(0, 1, 1)` under the transposition `0 ↔ 1`), so
`S` is not invariant under `Equiv.Perm ℚ` and hence is not FO-definable over `(ℚ; =)`. -/
theorem temporalDisjunction_counterexample :
    ∃ (ψ : Language.order.Formula (Fin 3)),
      let S : (Fin 3 → ℚ) → Prop := fun a =>
        ∃ π : Equiv.Perm (Fin 3), @Formula.Realize Language.order ℚ orderRatStructure _ ψ (a ∘ π)
      (∃ a : Fin 3 → ℚ, S a) ∧
      ¬ (∀ (σ : Equiv.Perm ℚ) (a : Fin 3 → ℚ), S (σ ∘ a) ↔ S a) ∧
      ¬ (∃ φ : Language.empty.Formula (Fin 3),
          ∀ a : Fin 3 → ℚ, S a ↔ @Formula.Realize Language.empty ℚ emptyRatStructure _ φ a) := by
  let _ : Language.order.Structure ℚ := orderRatStructure
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let _ : Language.empty.Structure ℚ := emptyRatStructure
  -- `ψ(v₀, v₁, v₂) := v₀ < v₁ ∧ v₁ = v₂`
  let ψ : Language.order.Formula (Fin 3) :=
    ((Term.var (Sum.inl (0 : Fin 3))).lt (Term.var (Sum.inl (1 : Fin 3)))) ⊓
      ((Term.var (Sum.inl (1 : Fin 3))).bdEqual (Term.var (Sum.inl (2 : Fin 3))))
  have hψ : ∀ a : Fin 3 → ℚ, ψ.Realize a ↔ a 0 < a 1 ∧ a 1 = a 2 := fun a => by
    simp [ψ, Formula.Realize, Term.realize_lt]
  let S : (Fin 3 → ℚ) → Prop := fun a => ∃ π : Equiv.Perm (Fin 3), ψ.Realize (a ∘ π)
  have hS011 : S ![0, 1, 1] := by
    refine ⟨Equiv.refl _, (hψ _).mpr ?_⟩
    simp
  have hnotS100 : ¬ S ![1, 0, 0] := by
    rintro ⟨π, hπ⟩
    rw [hψ] at hπ
    have hlt : (![1, 0, 0] : Fin 3 → ℚ) (π 0) < (![1, 0, 0] : Fin 3 → ℚ) (π 1) := hπ.1
    have heq : (![1, 0, 0] : Fin 3 → ℚ) (π 1) = (![1, 0, 0] : Fin 3 → ℚ) (π 2) := hπ.2
    have hπ1 : π 1 = 0 := by
      by_contra hne
      have h0 : (![1, 0, 0] : Fin 3 → ℚ) (π 1) = 0 := by
        generalize π 1 = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · rfl
        · rfl
      have hge : (0 : ℚ) ≤ (![1, 0, 0] : Fin 3 → ℚ) (π 0) := by
        generalize π 0 = v
        fin_cases v <;> norm_num
      linarith
    have hπ2 : π 2 ≠ 0 := fun h => by
      have : (1 : Fin 3) = 2 := π.injective (hπ1.trans h.symm)
      exact absurd this (by decide)
    have hval1 : (![1, 0, 0] : Fin 3 → ℚ) (π 1) = 1 := by simp [hπ1]
    have hval2 : (![1, 0, 0] : Fin 3 → ℚ) (π 2) = 0 := by
      generalize π 2 = v at hπ2 ⊢
      fin_cases v
      · exact absurd rfl hπ2
      · rfl
      · rfl
    linarith
  have hnotPerm : ¬ (∀ (σ : Equiv.Perm ℚ) (a : Fin 3 → ℚ), S (σ ∘ a) ↔ S a) := by
    intro hinv
    let σ : Equiv.Perm ℚ := Equiv.swap 0 1
    have hcomp : σ ∘ (![0, 1, 1] : Fin 3 → ℚ) = ![1, 0, 0] := by
      funext i; fin_cases i <;> simp [σ]
    exact hnotS100 (hcomp ▸ (hinv σ ![0, 1, 1]).mpr hS011)
  have hnotFO : ¬ (∃ φ : Language.empty.Formula (Fin 3),
      ∀ a : Fin 3 → ℚ, S a ↔ @Formula.Realize Language.empty ℚ emptyRatStructure _ φ a) := by
    rintro ⟨φ, hφ⟩
    apply hnotPerm
    intro σ a
    let e : ℚ ≃[Language.empty] ℚ :=
      { toEquiv := σ
        map_fun' := fun f _ => Empty.elim f
        map_rel' := fun r _ => Empty.elim r }
    rw [hφ (σ ∘ a), hφ a]
    exact StrongHomClass.realize_formula e φ
  exact ⟨ψ, ⟨![0, 1, 1], hS011⟩, hnotPerm, hnotFO⟩

/-- Sharp repair (1) of `lem:temporal-disjunction`: on injective `n`-tuples (for arbitrary `n`),
the `S_n`-symmetrization of any `OrderIso ℚ ℚ`-invariant relation is invariant under all
permutations of `ℚ`. -/
theorem temporalDisjunction_sharp_inj {n : ℕ} (R : (Fin n → ℚ) → Prop)
    (hord : ∀ (σ : ℚ ≃o ℚ) (a : Fin n → ℚ), R (σ ∘ a) ↔ R a) :
    let S : (Fin n → ℚ) → Prop := fun a => ∃ π : Equiv.Perm (Fin n), R (a ∘ π)
    ∀ (σ : Equiv.Perm ℚ) (a : Fin n → ℚ), Function.Injective a → (S (σ ∘ a) ↔ S a) := by
  classical
  intro S σ a hinj
  have haux : ∀ (τ : Equiv.Perm ℚ) (b : Fin n → ℚ), Function.Injective b →
      S b → S (τ ∘ b) := by
    rintro τ b hbinj ⟨π, hπ⟩
    let u : Fin n → ℚ := b ∘ π
    have hu_inj : Function.Injective u := hbinj.comp π.injective
    let v : Fin n → ℚ := τ ∘ b
    have hv_inj : Function.Injective v := τ.injective.comp hbinj
    let Su : Finset ℚ := Finset.univ.image u
    let Sv : Finset ℚ := Finset.univ.image v
    have hcu : Su.card = n := by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
    have hcv : Sv.card = n := by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
    let eu : Fin n ≃o Su := Su.orderIsoOfFin hcu
    let ev : Fin n ≃o Sv := Sv.orderIsoOfFin hcv
    let invU : Fin n → Fin n :=
      fun i => eu.symm ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hinvU_val : ∀ i, (eu (invU i)).1 = u i := fun i => by simp [invU]
    let fromV : Fin n → Fin n := fun j =>
      Classical.choose (Finset.mem_image.mp (ev j).2)
    have hfromV_val : ∀ j, v (fromV j) = (ev j).1 := fun j =>
      (Classical.choose_spec (Finset.mem_image.mp (ev j).2)).2
    have hinvU_inj : Function.Injective invU := fun i j h =>
      hu_inj (by rw [← hinvU_val i, ← hinvU_val j, h])
    have hfromV_inj : Function.Injective fromV := fun i j h => by
      apply ev.injective; apply Subtype.ext; rw [← hfromV_val i, ← hfromV_val j, h]
    let π' : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (fromV ∘ invU)
        (Finite.injective_iff_bijective.mp (hfromV_inj.comp hinvU_inj))
    have hord_uv : ∀ i j : Fin n, u i < u j ↔ (v ∘ π') i < (v ∘ π') j := fun i j => by
      change u i < u j ↔ v (fromV (invU i)) < v (fromV (invU j))
      rw [← hinvU_val i, ← hinvU_val j, hfromV_val, hfromV_val]
      exact (eu.lt_iff_lt).trans (ev.lt_iff_lt).symm
    obtain ⟨g, hg⟩ := exists_orderIso_rat_map_tuple u (v ∘ π') hord_uv
    have heq : v ∘ π' = g ∘ u := funext fun i => (hg i).symm
    refine ⟨π', ?_⟩
    change R (v ∘ π')
    rw [heq, hord g u]
    exact hπ
  exact ⟨fun h => by
      have h1 := haux σ.symm (σ ∘ a) (σ.injective.comp hinj) h
      have h2 : σ.symm ∘ (σ ∘ a) = a := by funext i; simp
      rwa [h2] at h1,
    fun h => haux σ a hinj h⟩

/-- Sharp repair (2) of `lem:temporal-disjunction`: for `n ≤ 2`, the `S_n`-symmetrization of any
`OrderIso ℚ ℚ`-invariant relation IS invariant under all permutations of `ℚ`. -/
theorem temporalDisjunction_sharp_le_two {n : ℕ} (hn : n ≤ 2) (R : (Fin n → ℚ) → Prop)
    (hord : ∀ (σ : ℚ ≃o ℚ) (a : Fin n → ℚ), R (σ ∘ a) ↔ R a) :
    let S : (Fin n → ℚ) → Prop := fun a => ∃ π : Equiv.Perm (Fin n), R (a ∘ π)
    ∀ (σ : Equiv.Perm ℚ) (a : Fin n → ℚ), S (σ ∘ a) ↔ S a := by
  intro S σ a
  by_cases hinj : Function.Injective a
  · exact temporalDisjunction_sharp_inj R hord σ a hinj
  · -- Non-injective tuple of length `n ≤ 2` must be constant!
    have hconst : ∀ i j : Fin n, a i = a j := by
      intro i j
      by_contra hne
      have hn2 : n = 2 := by
        by_contra hlt
        have : i = j := Fin.ext (by omega)
        exact hne (congrArg a this)
      subst hn2
      apply hinj
      intro x y hxy
      fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;> simp_all
    have hord_eq : ∀ i j : Fin n, a i < a j ↔ (σ ∘ a) i < (σ ∘ a) j := fun i j => by
      simp [hconst i j]
    obtain ⟨g, hg⟩ := exists_orderIso_rat_map_tuple a (σ ∘ a) hord_eq
    have heq : σ ∘ a = g ∘ a := funext fun i => (hg i).symm
    dsimp only [S]
    rw [heq]
    exact exists_congr fun π => hord g (a ∘ π)

end TemporalDisjunctionNotes

/-! ### Strictly-less semantics (`∀^<`), `lem:temp-1`, and repaired Temporal Corollary -/

section StrictlyLessSemantics

/-- Evaluation of a prefixed PEF formula under the **strictly-less strategy** `∀^<` for Universal
(`main.tex:750`): every universal variable `x` is evaluated only over elements strictly below all
previously played variables in `played`. -/
@[expose] def RealizeLt {L : Language.{0, 0}} :
    List (QKind × ℕ) → Finset ℕ → PEFFormula L → (ℕ → ℚ) → [L.Structure ℚ] → Prop
  | [], _, φ, ρ, _ => φ.Realize ℚ ρ
  | (.all, x) :: qs, played, φ, ρ, _ =>
      ∀ a : ℚ, (∀ y ∈ played, a < ρ y) →
        RealizeLt qs (insert x played) φ (Function.update ρ x a)
  | (.ex, x) :: qs, played, φ, ρ, _ =>
      ∃ a : ℚ, RealizeLt qs (insert x played) φ (Function.update ρ x a)

@[simp] theorem realizeLt_nil {L : Language.{0, 0}} [L.Structure ℚ]
    (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ) :
    RealizeLt [] played φ ρ ↔ φ.Realize ℚ ρ := Iff.rfl
@[simp] theorem realizeLt_cons_all {L : Language.{0, 0}} [L.Structure ℚ]
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ) :
    RealizeLt ((.all, x) :: qs) played φ ρ ↔
      ∀ a : ℚ, (∀ y ∈ played, a < ρ y) →
        RealizeLt qs (insert x played) φ (Function.update ρ x a) := Iff.rfl
@[simp] theorem realizeLt_cons_ex {L : Language.{0, 0}} [L.Structure ℚ]
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ) :
    RealizeLt ((.ex, x) :: qs) played φ ρ ↔
      ∃ a : ℚ, RealizeLt qs (insert x played) φ (Function.update ρ x a) := Iff.rfl

/-- Closed satisfaction under the strictly-less strategy `∀^<` for Universal. -/
@[expose] def ModelsLt {L : Language.{0, 0}} [L.Structure ℚ]
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) : Prop :=
  ∀ ρ : ℕ → ℚ, RealizeLt qs ∅ φ ρ

/-- The **strictly-less strategy** `∀^<` is optimal for Universal on `(ℚ, L)` if every closed
prefixed PEF formula satisfied under `∀^<` is genuinely true on `ℚ`. -/
@[expose] def StrictlyLessOptimal (L : Language.{0, 0}) [L.Structure ℚ] : Prop :=
  ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L),
    (applyPrefix qs φ).Closed → (ModelsLt qs φ ↔ (applyPrefix qs φ).Models ℚ)

theorem realizeLt_of_realize {L : Language.{0, 0}} [L.Structure ℚ] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
      (applyPrefix qs φ).Realize ℚ ρ → RealizeLt qs played φ ρ
  | [], _, _, _, h => h
  | (.all, x) :: qs, played, φ, ρ, h =>
      fun a _ => realizeLt_of_realize qs (insert x played) φ (Function.update ρ x a) (h a)
  | (.ex, x) :: qs, played, φ, ρ, ⟨a, ha⟩ =>
      ⟨a, realizeLt_of_realize qs (insert x played) φ (Function.update ρ x a) ha⟩

theorem realizeLt_comp_orderIso {L : Language.{0, 0}} [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) (σ : ℚ ≃o ℚ) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
      RealizeLt qs played φ (σ ∘ ρ) ↔ RealizeLt qs played φ ρ
  | [], _, φ, ρ =>
      realize_comp_of_rel_inv σ.toEquiv
        (fun r a => isTemporalLanguage_iff_orderIso_invariant.mp hTemp r σ a) φ ρ
  | (.all, x) :: qs, played, φ, ρ => by
    simp only [RealizeLt]
    constructor
    · intro h a ha
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      have hlt : ∀ y ∈ played, σ a < (σ ∘ ρ) y := fun y hy => σ.lt_iff_lt.mpr (ha y hy)
      exact (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ _).mp (hupd ▸ h (σ a) hlt)
    · intro h b hb
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      have hlt : ∀ y ∈ played, σ.symm b < ρ y := fun y hy => by
        rw [← σ.lt_iff_lt, σ.apply_symm_apply]; exact hb y hy
      rw [← hupd]
      exact (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ _).mpr (h (σ.symm b) hlt)
  | (.ex, x) :: qs, played, φ, ρ => by
    simp only [RealizeLt]
    constructor
    · rintro ⟨b, hb⟩
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      rw [← hupd] at hb
      exact ⟨σ.symm b, (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ _).mp hb⟩
    · rintro ⟨a, ha⟩
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      exact ⟨σ a, by
        rw [← hupd]; exact (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ _).mpr ha⟩

theorem realizeLt_congr {L : Language.{0, 0}} [L.Structure ℚ] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) {ρ₁ ρ₂ : ℕ → ℚ},
      (∀ z ∈ played ∪ (applyPrefix qs φ).freeVars, ρ₁ z = ρ₂ z) →
      (RealizeLt qs played φ ρ₁ ↔ RealizeLt qs played φ ρ₂)
  | [], played, φ, ρ₁, ρ₂, h =>
      φ.realize_congr fun z hz => h z (Finset.mem_union_right _ hz)
  | (.all, x) :: qs, played, φ, ρ₁, ρ₂, h => by
    simp only [RealizeLt]
    have hlt_eq : ∀ a : ℚ, (∀ y ∈ played, a < ρ₁ y) ↔ (∀ y ∈ played, a < ρ₂ y) := fun a =>
      forall₂_congr fun y hy => by rw [h y (Finset.mem_union_left _ hy)]
    refine forall_congr' fun a => imp_congr (hlt_eq a) ?_
    refine realizeLt_congr qs (insert x played) φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      apply h
      simp only [Finset.mem_union, Finset.mem_insert] at hz ⊢
      rcases hz with (rfl | hp) | hf
      · exact absurd rfl hzx
      · exact Or.inl hp
      · exact Or.inr (by simp [hzx, hf])
  | (.ex, x) :: qs, played, φ, ρ₁, ρ₂, h => by
    simp only [RealizeLt]
    refine exists_congr fun a => realizeLt_congr qs (insert x played) φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      apply h
      simp only [Finset.mem_union, Finset.mem_insert] at hz ⊢
      rcases hz with (rfl | hp) | hf
      · exact absurd rfl hzx
      · exact Or.inl hp
      · exact Or.inr (by simp [hzx, hf])

/-- Because there is a unique `<`-type strictly below any finite set `played` up to `ℚ ≃o ℚ`,
`RealizeLt` commutes with `∨` on every temporal language. -/
theorem realizeLt_or_iff {L : Language.{0, 0}} [L.Structure ℚ] (hTemp : IsTemporalLanguage L) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ₁ φ₂ : PEFFormula L) (ρ : ℕ → ℚ),
      (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ played →
      (RealizeLt qs played (φ₁.or φ₂) ρ ↔
        RealizeLt qs played φ₁ ρ ∨ RealizeLt qs played φ₂ ρ)
  | [], _, φ₁, φ₂, ρ, _ => Iff.rfl
  | (.ex, x) :: qs, played, φ₁, φ₂, ρ, hsub => by
    have hsub' : (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ insert x played := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    simp only [RealizeLt]
    simp_rw [realizeLt_or_iff hTemp qs (insert x played) φ₁ φ₂ _ hsub', exists_or]
  | (.all, x) :: qs, played, φ₁, φ₂, ρ, hsub => by
    have hsub' : (applyPrefix qs (φ₁.or φ₂)).freeVars ⊆ insert x played := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    simp only [RealizeLt]
    simp_rw [realizeLt_or_iff hTemp qs (insert x played) φ₁ φ₂ _ hsub']
    constructor
    · intro hall
      -- Pick a single element `a₀` strictly below every `ρ y` (`y ∈ played`)
      have hex : ∃ a₀ : ℚ, ∀ y ∈ played, a₀ < ρ y := by
        by_cases hne : played.Nonempty
        · refine ⟨(played.image ρ).min' (hne.image ρ) - 1, fun y hy => ?_⟩
          have hle := Finset.min'_le (played.image ρ) (ρ y) (Finset.mem_image_of_mem ρ hy)
          linarith
        · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hne⟩
      obtain ⟨a₀, ha₀⟩ := hex
      have hauto : ∀ a : ℚ, (∀ y ∈ played, a < ρ y) →
          ∃ σ : ℚ ≃o ℚ, σ a₀ = a ∧ ∀ y ∈ played, σ (ρ y) = ρ y := by
        intro a ha
        let ps : List ℕ := played.toList
        let m := ps.length
        let tup₁ : Fin (m + 1) → ℚ := fun i =>
          if h : i.1 < m then ρ (ps[i.1]'h) else a₀
        let tup₂ : Fin (m + 1) → ℚ := fun i =>
          if h : i.1 < m then ρ (ps[i.1]'h) else a
        have hord : ∀ i j : Fin (m + 1), tup₁ i < tup₁ j ↔ tup₂ i < tup₂ j := fun i j => by
          by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
          · simp [tup₁, tup₂, hi, hj]
          · simp only [tup₁, tup₂, hi, hj, ↓reduceDIte]
            have hmem : ps[i.1]'hi ∈ played := Finset.mem_toList.mp (List.getElem_mem hi)
            have h1 : ¬ ρ (ps[i.1]'hi) < a₀ := not_lt_of_ge (le_of_lt (ha₀ _ hmem))
            have h2 : ¬ ρ (ps[i.1]'hi) < a := not_lt_of_ge (le_of_lt (ha _ hmem))
            simp [h1, h2]
          · simp only [tup₁, tup₂, hi, hj, ↓reduceDIte]
            have hmem : ps[j.1]'hj ∈ played := Finset.mem_toList.mp (List.getElem_mem hj)
            simp [ha₀ _ hmem, ha _ hmem]
          · simp [tup₁, tup₂, hi, hj]
        obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple tup₁ tup₂ hord
        refine ⟨σ, ?_, fun y hy => ?_⟩
        · simpa [tup₁, tup₂] using hσ ⟨m, Nat.lt_succ_self m⟩
        · obtain ⟨k, hk, hky⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hy)
          have hk' : k < ps.length := hk
          have hsk := hσ ⟨k, Nat.lt_succ_of_lt hk'⟩
          dsimp only [tup₁, tup₂, m] at hsk
          rw [dite_eq_left hk', dite_eq_left hk'] at hsk
          simpa [ps, hky] using hsk
      rcases hall a₀ ha₀ with h1 | h2
      · left
        intro a ha
        obtain ⟨σ, hσa, hσp⟩ := hauto a ha
        have htr := (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ₁
          (Function.update ρ x a₀)).mpr h1
        refine (realizeLt_congr qs (insert x played) φ₁ fun z hz => ?_).mp htr
        have hz' : z ∈ insert x played := by
          rcases Finset.mem_union.mp hz with hp | hf
          · exact hp
          · exact hsub' (by simp only [freeVars_applyPrefix_iff,
              PEFFormula.freeVars_or, Finset.mem_union] at hf ⊢; exact ⟨Or.inl hf.1, hf.2⟩)
        rcases Finset.mem_insert.mp hz' with rfl | hp
        · simp [hσa]
        · by_cases hzx : z = x
          · subst hzx; simp [hσa]
          · simp [Function.update_of_ne hzx, hσp z hp]
      · right
        intro a ha
        obtain ⟨σ, hσa, hσp⟩ := hauto a ha
        have htr := (realizeLt_comp_orderIso hTemp σ qs (insert x played) φ₂
          (Function.update ρ x a₀)).mpr h2
        refine (realizeLt_congr qs (insert x played) φ₂ fun z hz => ?_).mp htr
        have hz' : z ∈ insert x played := by
          rcases Finset.mem_union.mp hz with hp | hf
          · exact hp
          · exact hsub' (by simp only [freeVars_applyPrefix_iff,
              PEFFormula.freeVars_or, Finset.mem_union] at hf ⊢; exact ⟨Or.inr hf.1, hf.2⟩)
        rcases Finset.mem_insert.mp hz' with rfl | hp
        · simp [hσa]
        · by_cases hzx : z = x
          · subst hzx; simp [hσa]
          · simp [Function.update_of_ne hzx, hσp z hp]
    · rintro (h1 | h2) a ha
      · exact Or.inl (h1 a ha)
      · exact Or.inr (h2 a ha)

/-- **Lemma `lem:temp-1`** (`main.tex:786-815`): on any temporal language `B` over `ℚ`, if
`∀ x φ'(x, z₁, ..., z_q)` and `∀^< x φ'(x, z₁, ..., z_q)` are logically distinct, then `∨`
breaks on `B`. -/
theorem breaksOr_of_all_ne_lt_single {L : Language.{0, 0}} [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) :
    ∀ (q : ℕ) (x : ℕ) (zs : Fin q → ℕ) (φ : PEFFormula L),
      φ.freeVars ⊆ insert x (Finset.univ.image zs) →
      (∃ ρ : ℕ → ℚ,
        (∀ a : ℚ, (∀ i : Fin q, a < ρ (zs i)) → φ.Realize ℚ (Function.update ρ x a)) ∧
        ¬ (∀ a : ℚ, φ.Realize ℚ (Function.update ρ x a))) →
      BreaksOr L ℚ := by
  classical
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isTemporalLanguage_iff_orderIso_invariant.mp hTemp
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro x zs φ hfree ⟨ρ₀, hlt₀, hnotAll₀⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0
      exact hnotAll₀ fun a => hlt₀ a fun i => Fin.elim0 i
    -- Reduce to minimal `q`: if `ρ₀ ∘ zs` has duplicates, merge them and invoke IH!
    by_cases hdup : ∃ i j : Fin q, i ≠ j ∧ ρ₀ (zs i) = ρ₀ (zs j)
    · obtain ⟨i₀, j₀, hij, heqij⟩ := hdup
      let d := q - 1
      have hd_lt : d < q := by omega
      let emb : Fin d → Fin q :=
        fun k => if k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
      let proj : Fin q → Fin d := fun k =>
        if hk : k = j₀ then
          if hi : i₀.1 < j₀.1 then ⟨i₀.1, by omega⟩ else ⟨i₀.1 - 1, by omega⟩
        else if hlt : k.1 < j₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 - 1, by omega⟩
      have hproj_val : ∀ k : Fin q, ρ₀ (zs (emb (proj k))) = ρ₀ (zs k) := by
        intro k
        dsimp only [proj, emb]
        by_cases hk : k = j₀
        · rw [hk]; simp only [↓reduceDIte]
          by_cases hi : i₀.1 < j₀.1
          · simp only [hi, ↓reduceDIte, ↓reduceIte]; exact heqij
          · have hgt : j₀.1 < i₀.1 := by
              have hne : i₀.1 ≠ j₀.1 := fun h => hij (Fin.ext h)
              omega
            have hnot : ¬ i₀.1 - 1 < j₀.1 := by omega
            simp only [hi, ↓reduceDIte, hnot, ↓reduceIte]
            have hidx : (⟨i₀.1 - 1 + 1, by omega⟩ : Fin q) = i₀ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact heqij
        · simp only [hk, ↓reduceDIte]
          by_cases hlt : k.1 < j₀.1
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          · have hgt : j₀.1 < k.1 := by
              have hne : k.1 ≠ j₀.1 := fun h => hk (Fin.ext h)
              omega
            have hnot : ¬ k.1 - 1 < j₀.1 := by omega
            simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte]
            have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
            rw [hidx]
      let g : ℕ → ℕ := fun v =>
        if v = x then 0
        else if h : ∃ k : Fin q, zs k = v then (proj (Classical.choose h)).1 + 1
        else 0
      let φ' := φ.substFree g
      let zs' : Fin d → ℕ := fun k => k.1 + 1
      let ρ' : ℕ → ℚ := fun v => if h : 1 ≤ v ∧ v ≤ d then ρ₀ (zs (emb ⟨v - 1, by omega⟩)) else 0
      have hfree' : φ'.freeVars ⊆ insert 0 (Finset.univ.image zs') := by
        intro v hv
        have h1 := PEFFormula.freeVars_substFree_subset g φ hv
        rw [Finset.mem_image] at h1
        obtain ⟨w, hw, rfl⟩ := h1
        dsimp only [g]
        split_ifs with hwx hex
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨proj (Classical.choose hex), Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_insert_self _ _
      have hreal_eq : ∀ a : ℚ,
          φ'.Realize ℚ (Function.update ρ' 0 a) ↔ φ.Realize ℚ (Function.update ρ₀ x a) :=
            fun a => by
        rw [PEFFormula.realize_substFree]
        apply φ.realize_congr
        intro w hw
        by_cases hwx : w = x
        · subst hwx; simp [g]
        · have hwz := hfree hw
          rw [Finset.mem_insert] at hwz
          have hex : ∃ k : Fin q, zs k = w := by
            rcases hwz with h1 | h2
            · exact absurd h1 hwx
            · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2; exact ⟨k, hk⟩
          simp only [Function.comp_apply, g, hwx, hex, ↓reduceIte, ↓reduceDIte,
            Function.update_of_ne (Nat.succ_ne_zero _), Function.update_of_ne hwx]
          have h1 : 1 ≤ (proj (Classical.choose hex)).1 + 1 ∧
              (proj (Classical.choose hex)).1 + 1 ≤ d := ⟨by omega, (proj _).2⟩
          simp only [ρ', h1, and_self, ↓reduceDIte]
          have hidx : (⟨(proj (Classical.choose hex)).1 + 1 - 1, by omega⟩ : Fin d) =
              proj (Classical.choose hex) := Fin.ext rfl
          rw [hidx, hproj_val, Classical.choose_spec hex]
      refine ih d hd_lt 0 zs' φ' hfree' ⟨ρ', fun a ha => ?_, fun hall => hnotAll₀ fun a => ?_⟩
      · rw [hreal_eq]
        refine hlt₀ a fun k => ?_
        have h1 := ha (proj k)
        have h2 : ρ' (zs' (proj k)) = ρ₀ (zs k) := by
          have hb : 1 ≤ (proj k).1 + 1 ∧ (proj k).1 + 1 ≤ d := ⟨by omega, (proj k).2⟩
          simp only [ρ', zs', hb, and_self, ↓reduceDIte, Nat.add_sub_cancel]
          exact hproj_val k
        rwa [← h2]
      · exact (hreal_eq a).mp (hall a)
    · -- All `ρ₀ (zs i)` are pairwise distinct!
      push Not at hdup
      have hzs_inj : Function.Injective (fun i : Fin q => ρ₀ (zs i)) := fun i j h => by
        by_contra hne; exact hdup i j hne h
      -- Case `q = 1`: single formula `∃ u ∃ v ∀ w (ψ(w, u) ∨ ψ(v, w))` handles `<`, `≤`, `≠`!
      by_cases hq1 : q = 1
      · subst hq1
        let g : ℕ → ℕ := fun v => if v = x then 0 else 1
        let θ : PEFFormula L := φ.substFree g
        have hθ_real : ∀ (a b : ℚ) (ρ : ℕ → ℚ), ρ 0 = a → ρ 1 = b →
            (θ.Realize ℚ ρ ↔ φ.Realize ℚ (Function.update
              (Function.update ρ₀ (zs 0) b) x a)) := by
          intro a b ρ h0 h1
          have hmap : ∀ c d : ℚ, (c < d ↔ a < b) → (c = d ↔ a = b) →
              (θ.Realize ℚ ρ ↔
                φ.Realize ℚ (Function.update (Function.update ρ₀ (zs 0) d) x c)) := by
            intro c d hlt_cd heq_cd
            rw [PEFFormula.realize_substFree]
            have hord2 : ∀ i j : Fin 2, (![a, b] : Fin 2 → ℚ) i < ![a, b] j ↔
                (![c, d] : Fin 2 → ℚ) i < ![c, d] j := fun i j => by
              fin_cases i <;> fin_cases j <;> simp only [lt_irrefl]
              · exact hlt_cd.symm
              · rcases lt_trichotomy a b with h | h | h
                · have h' := hlt_cd.mpr h; simp [lt_asymm h, lt_asymm h']
                · have h' := heq_cd.mpr h; simp [h, h']
                · have h1' : ¬ c < d := fun hc => lt_asymm h (hlt_cd.mp hc)
                  have h2' : c ≠ d := fun hc => ne_of_gt h (heq_cd.mp hc)
                  have h' : d < c := lt_of_le_of_ne (le_of_not_gt h1') h2'.symm
                  simp [h, h']
            obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple ![a, b] ![c, d] hord2
            have hσ0 : σ a = c := hσ 0
            have hσ1 : σ b = d := hσ 1
            have hcomp := (realize_comp_of_rel_inv σ.toEquiv (fun r t => hinv r σ t) φ (ρ ∘ g)).symm
            rw [hcomp]
            apply φ.realize_congr
            intro w hw
            by_cases hwx : w = x
            · subst hwx; simp [g, h0, hσ0]
            · have hwz : w = zs 0 := by
                have := hfree hw
                rw [Finset.mem_insert] at this
                rcases this with h' | h'
                · exact absurd h' hwx
                · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h'
                  exact congrArg zs (Subsingleton.elim k 0)
              subst hwz; simp [g, hwx, h1, hσ1]
          exact hmap a b Iff.rfl Iff.rfl
        -- `θ(a, b)` holds whenever `a < b`, and fails for some `(b₀, a₀)` with `b₀ ≥ a₀`
        have hθ_lt : ∀ (ρ : ℕ → ℚ), ρ 0 < ρ 1 → θ.Realize ℚ ρ := by
          intro ρ hlt
          have hσ_ex := exists_orderIso_rat_map_tuple ![ρ 0, ρ 1] ![ρ₀ (zs 0) - 1, ρ₀ (zs 0)]
            (fun i j => by
              fin_cases i <;> fin_cases j <;> simp only [lt_irrefl]
              · simp [hlt]
              · have h1 : ¬ ρ 1 < ρ 0 := not_lt_of_ge (le_of_lt hlt)
                have h2 : ¬ ρ₀ (zs 0) < ρ₀ (zs 0) - 1 := by linarith
                simp [h1, h2])
          obtain ⟨σ, hσ⟩ := hσ_ex
          rw [PEFFormula.realize_substFree,
            ← realize_comp_of_rel_inv σ.toEquiv (fun r t => hinv r σ t) φ (ρ ∘ g)]
          have htrue := hlt₀ (ρ₀ (zs 0) - 1) fun i => by
            rw [Subsingleton.elim i 0]; linarith
          refine (φ.realize_congr fun w hw => ?_).mpr htrue
          by_cases hwx : w = x
          · subst hwx; simp only [Function.comp_apply, g, ↓reduceIte, Function.update_self]
            exact hσ 0
          · have hwz : w = zs 0 := by
              have := hfree hw; rw [Finset.mem_insert] at this
              rcases this with h' | h'
              · exact absurd h' hwx
              · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h'
                exact congrArg zs (Subsingleton.elim k 0)
            subst hwz
            simp only [Function.comp_apply, g, hwx, ↓reduceIte, Function.update_of_ne hwx]
            exact hσ 1
        obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℚ, ¬ φ.Realize ℚ (Function.update ρ₀ x b₀) := by
          by_contra hall; push Not at hall; exact hnotAll₀ hall
        have hb₀_ge : ρ₀ (zs 0) ≤ b₀ := by
          by_contra hlt
          exact hb₀ (hlt₀ b₀ fun i => by rw [Subsingleton.elim i 0]; linarith)
        have hθ_bad : ∀ (ρ : ℕ → ℚ),
            (b₀ = ρ₀ (zs 0) → ρ 0 = ρ 1) →
            (ρ₀ (zs 0) < b₀ → ρ 1 < ρ 0) →
            ¬ θ.Realize ℚ ρ := by
          intro ρ heq_case hgt_case hreal
          have hord : ∀ i j : Fin 2, (![ρ 0, ρ 1] : Fin 2 → ℚ) i < ![ρ 0, ρ 1] j ↔
              (![b₀, ρ₀ (zs 0)] : Fin 2 → ℚ) i < ![b₀, ρ₀ (zs 0)] j := fun i j => by
            rcases eq_or_lt_of_le hb₀_ge with heq | hgt
            · have h01 := heq_case heq.symm
              fin_cases i <;> fin_cases j <;> simp [heq, h01]
            · have h01 := hgt_case hgt
              fin_cases i <;> fin_cases j <;> simp only [lt_irrefl]
              · simp [not_lt_of_ge (le_of_lt h01), not_lt_of_ge (le_of_lt hgt)]
              · simp [h01, hgt]
          obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple ![ρ 0, ρ 1] ![b₀, ρ₀ (zs 0)] hord
          rw [PEFFormula.realize_substFree,
            ← realize_comp_of_rel_inv σ.toEquiv (fun r t => hinv r σ t) φ (ρ ∘ g)] at hreal
          apply hb₀
          refine (φ.realize_congr fun w hw => ?_).mp hreal
          by_cases hwx : w = x
          · subst hwx; simp only [Function.comp_apply, g, ↓reduceIte, Function.update_self]
            exact hσ 0
          · have hwz : w = zs 0 := by
              have := hfree hw; rw [Finset.mem_insert] at this
              rcases this with h' | h'
              · exact absurd h' hwx
              · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h'
                exact congrArg zs (Subsingleton.elim k 0)
            subst hwz
            simp only [Function.comp_apply, g, hwx, ↓reduceIte, Function.update_of_ne hwx]
            exact hσ 1
        -- Witness formula `∃ u ∃ v ∀ w (θ(w, u) ∨ θ(v, w))` breaks `∨`!
        let ψ₁ : PEFFormula L := θ.substFree (fun k => if k = 0 then 2 else 0)
        let ψ₂ : PEFFormula L := θ.substFree (fun k => if k = 0 then 1 else 2)
        let qs : List (QKind × ℕ) := [(.ex, 0), (.ex, 1), (.all, 2)]
        have hcl : (applyPrefix qs (ψ₁.or ψ₂)).Closed := by
          rw [closed_applyPrefix_iff']
          intro v hv
          simp only [PEFFormula.freeVars_or, Finset.mem_union] at hv
          rcases hv with h1 | h2
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset _ _ h1)
            split_ifs
            · exact ⟨(.all, 2), by simp [qs], rfl⟩
            · exact ⟨(.ex, 0), by simp [qs], rfl⟩
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset _ _ h2)
            split_ifs
            · exact ⟨(.ex, 1), by simp [qs], rfl⟩
            · exact ⟨(.all, 2), by simp [qs], rfl⟩
        refine ⟨qs, ψ₁, ψ₂, hcl, ?_, ?_, ?_⟩
        · intro ρ
          simp only [qs, applyPrefix_cons_ex, applyPrefix_cons_all, applyPrefix_nil,
            PEFFormula.realize_ex, PEFFormula.realize_all, PEFFormula.realize_or]
          refine ⟨1, 0, fun w => ?_⟩
          by_cases hw : w < 1
          · left
            rw [PEFFormula.realize_substFree]
            refine hθ_lt _ ?_
            simp [hw]
          · right
            rw [PEFFormula.realize_substFree]
            refine hθ_lt _ ?_
            simp only [Function.comp_apply, ↓reduceIte, Nat.one_ne_zero, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
            linarith
        · intro h
          obtain ⟨u, v, huv⟩ := h (fun _ => 0)
          let w : ℚ := if b₀ = ρ₀ (zs 0) then u else u + 1
          have h1 := huv w
          rw [applyPrefix_nil] at h1
          dsimp only [ψ₁] at h1
          rw [PEFFormula.realize_substFree] at h1
          refine hθ_bad _ (fun heq => ?_) (fun hgt => ?_) h1
          · simp [w, heq]
          · simp [w, ne_of_gt hgt]
        · intro h
          obtain ⟨u, v, huv⟩ := h (fun _ => 0)
          let w : ℚ := if b₀ = ρ₀ (zs 0) then v else v - 1
          have h1 := huv w
          rw [applyPrefix_nil] at h1
          dsimp only [ψ₂] at h1
          rw [PEFFormula.realize_substFree] at h1
          refine hθ_bad _ (fun heq => ?_) (fun hgt => ?_) h1
          · simp [w, heq]
          · simp only [Function.comp_apply, ↓reduceIte, Nat.one_ne_zero, Function.update_self,
              Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), w, ne_of_gt hgt]
            linarith
      · -- Inductive case `q ≥ 2`: symmetrize `ψ` over `S_{q+1}` and apply `lem:little-temp-1`/`2`!
        let g : ℕ → ℕ := fun v =>
          if v = x then 0
          else if h : ∃ k : Fin q, zs k = v then (Classical.choose h).1 + 1
          else 0
        let ψ : PEFFormula L := φ.substFree g
        have hψ_free : ψ.freeVars ⊆ Finset.range (q + 1) := by
          intro v hv
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset g φ hv)
          dsimp only [g]
          split_ifs with hwx hex
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := (Classical.choose hex).2; omega)
          · exact Finset.mem_range.mpr (by omega)
        have hψ_real : ∀ (ρ : ℕ → ℚ) (a : ℚ),
            (∀ k : Fin q, ρ (k.1 + 1) = ρ₀ (zs k)) → ρ 0 = a →
            (ψ.Realize ℚ ρ ↔ φ.Realize ℚ (Function.update ρ₀ x a)) := by
          intro ρ a hρk hρ0
          rw [PEFFormula.realize_substFree]
          apply φ.realize_congr
          intro w hw
          by_cases hwx : w = x
          · subst hwx; simp [g, hρ0]
          · have hex : ∃ k : Fin q, zs k = w := by
              have := hfree hw; rw [Finset.mem_insert] at this
              rcases this with h1 | h2
              · exact absurd h1 hwx
              · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2; exact ⟨k, hk⟩
            have hspec : zs (Classical.choose hex) = w := Classical.choose_spec hex
            simp only [Function.comp_apply, g, hwx, hex, ↓reduceIte, ↓reduceDIte,
              Function.update_of_ne hwx]
            rw [hρk, hspec]
        -- `ψ` holds on every tuple `a : Fin (q + 1) → ℚ` whose `0`-th coordinate is strictly
        -- minimum
        -- and whose remaining coordinates have the same order pattern as `ρ₀ ∘ zs`!
        -- Actually, wait: `ρ₀ ∘ zs` is injective, so `a` with `a 0 < a (i+1)` and `a (i+1)` ordered
        -- like `ρ₀ (zs i)` is order-isomorphic to `(a', ρ₀ (zs 0), ..., ρ₀ (zs (q-1)))`!
        -- Therefore `⋁_{π ∈ S_{q+1}} ψ(v_{π(0)}, ..., v_{π(q)})` holds on EVERY injective
        -- `(q+1)`-tuple!
        let perms : List (Equiv.Perm (Fin (q + 1))) :=
          (Finset.univ : Finset (Equiv.Perm (Fin (q + 1)))).toList
        let permForm (π : Equiv.Perm (Fin (q + 1))) : PEFFormula L :=
          ψ.substFree (fun k => if h : k < q + 1 then (π ⟨k, h⟩).1 else k)
        let Φ : PEFFormula L := pefBigOr ψ (perms.map permForm)
        let toEnv (a : Fin (q + 1) → ℚ) : ℕ → ℚ := fun k => if h : k < q + 1 then a ⟨k, h⟩ else 0
        have hΦ_free : Φ.freeVars ⊆ Finset.range (q + 1) := by
          intro v hv
          rw [mem_freeVars_pefBigOr] at hv
          rcases hv with h0 | ⟨χ, hχ, hvχ⟩
          · exact hψ_free h0
          · rw [List.mem_map] at hχ
            obtain ⟨π, _, rfl⟩ := hχ
            obtain ⟨w, hw, rfl⟩ :=
              Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset _ _ hvχ)
            have hwlt : w < q + 1 := Finset.mem_range.mp (hψ_free hw)
            simp only [hwlt, ↓reduceDIte, Finset.mem_range]
            exact Fin.is_lt _
        have hΦ_inj : ∀ a : Fin (q + 1) → ℚ, Function.Injective a → Φ.Realize ℚ (toEnv a) := by
          intro a hainj
          -- Order-sort both `a` (length `q + 1`) and `b₀ := (min - 1, ρ₀ (zs 0), ..., ρ₀ (zs
          -- (q-1)))`
          let mVal : ℚ := (Finset.univ.image (fun i : Fin q => ρ₀ (zs i))).min'
            (Finset.image_nonempty.mpr ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩) - 1
          let b₀ : Fin (q + 1) → ℚ := fun i =>
            if h : i.1 = 0 then mVal else ρ₀ (zs ⟨i.1 - 1, by omega⟩)
          have hmVal_lt : ∀ i : Fin q, mVal < ρ₀ (zs i) := fun i => by
            have hle := Finset.min'_le (Finset.univ.image (fun j : Fin q => ρ₀ (zs j)))
              (ρ₀ (zs i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            dsimp only [mVal]; linarith
          have hb₀_inj : Function.Injective b₀ := by
            intro i j hij
            by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
            · exact Fin.ext (by omega)
            · simp only [b₀, hi, hj, ↓reduceDIte] at hij
              exact absurd hij (ne_of_lt (hmVal_lt ⟨j.1 - 1, by omega⟩))
            · simp only [b₀, hi, hj, ↓reduceDIte] at hij
              exact absurd hij.symm (ne_of_lt (hmVal_lt ⟨i.1 - 1, by omega⟩))
            · simp only [b₀, hi, hj, ↓reduceDIte] at hij
              have heq := hzs_inj hij
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          let Sa : Finset ℚ := Finset.univ.image a
          let Sb : Finset ℚ := Finset.univ.image b₀
          have hca : Sa.card = q + 1 := by
            rw [Finset.card_image_of_injective _ hainj, Finset.card_fin]
          have hcb : Sb.card = q + 1 := by
            rw [Finset.card_image_of_injective _ hb₀_inj, Finset.card_fin]
          let ea : Fin (q + 1) ≃o Sa := Sa.orderIsoOfFin hca
          let eb : Fin (q + 1) ≃o Sb := Sb.orderIsoOfFin hcb
          let rankB : Fin (q + 1) → Fin (q + 1) := fun i =>
            eb.symm ⟨b₀ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          let fromA : Fin (q + 1) → Fin (q + 1) := fun r =>
            Classical.choose (Finset.mem_image.mp (ea r).2)
          have hrankB_val : ∀ i, (eb (rankB i)).1 = b₀ i := fun i => by simp [rankB]
          have hfromA_val : ∀ r, a (fromA r) = (ea r).1 := fun r =>
            (Classical.choose_spec (Finset.mem_image.mp (ea r).2)).2
          have hrankB_inj : Function.Injective rankB := fun i j h =>
            hb₀_inj (by rw [← hrankB_val i, ← hrankB_val j, h])
          have hfromA_inj : Function.Injective fromA := fun i j h => by
            apply ea.injective; apply Subtype.ext; rw [← hfromA_val i, ← hfromA_val j, h]
          let π : Equiv.Perm (Fin (q + 1)) :=
            Equiv.ofBijective (fromA ∘ rankB)
              (Finite.injective_iff_bijective.mp (hfromA_inj.comp hrankB_inj))
          have hord : ∀ i j : Fin (q + 1), b₀ i < b₀ j ↔ a (π i) < a (π j) := fun i j => by
            change b₀ i < b₀ j ↔ a (fromA (rankB i)) < a (fromA (rankB j))
            rw [← hrankB_val i, ← hrankB_val j, hfromA_val, hfromA_val]
            exact (eb.lt_iff_lt).trans (ea.lt_iff_lt).symm
          obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple b₀ (a ∘ π) hord
          rw [realize_pefBigOr]
          refine Or.inr ⟨permForm π,
            List.mem_map.mpr ⟨π, Finset.mem_toList.mpr (Finset.mem_univ π), rfl⟩, ?_⟩
          rw [PEFFormula.realize_substFree]
          have hψ_b₀ : ψ.Realize ℚ (toEnv b₀) := by
            refine (hψ_real (toEnv b₀) mVal (fun k => ?_) (by simp [toEnv, b₀])).mpr
              (hlt₀ mVal hmVal_lt)
            simp [toEnv, b₀, k.2]
          have htr :=
            (realize_comp_of_rel_inv σ.toEquiv (fun r t => hinv r σ t) ψ (toEnv b₀)).mpr hψ_b₀
          refine (ψ.realize_congr fun z hz => ?_).mp htr
          have hzq : z < q + 1 := Finset.mem_range.mp (hψ_free hz)
          simp only [Function.comp_apply, toEnv, hzq, ↓reduceDIte, Fin.is_lt]
          exact hσ ⟨z, hzq⟩
        let vs : List ℕ := List.range (q + 1)
        have hclΦ : (applyPrefix (vs.map (.all, ·)) Φ).Closed := by
          rw [closed_applyPrefix_iff']
          intro z hz
          exact ⟨(.all, z), List.mem_map.mpr ⟨z,
            List.mem_range.mpr (Finset.mem_range.mp (hΦ_free hz)),
            rfl⟩, rfl⟩
        have hfalse_each : ∀ χ ∈ ψ :: perms.map permForm,
            ¬ (applyPrefix (vs.map (.all, ·)) χ).Models ℚ := by
          intro χ hχ hmod
          obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℚ, ¬ φ.Realize ℚ (Function.update ρ₀ x a₀) := by
            by_contra hall; push Not at hall; exact hnotAll₀ hall
          let b₀ : Fin (q + 1) → ℚ := fun i =>
            if h : i.1 = 0 then a₀ else ρ₀ (zs ⟨i.1 - 1, by omega⟩)
          have hreal_all : ∀ (l : List ℕ) (θ : PEFFormula L) (ρ : ℕ → ℚ),
              l.Nodup → (applyPrefix (l.map (.all, ·)) θ).Realize ℚ ρ →
              ∀ f : ℕ → ℚ, (∀ z, z ∉ l → f z = ρ z) → θ.Realize ℚ f := by
            intro l
            induction l with
            | nil =>
              intro θ ρ _ h f hf
              have : f = ρ := funext fun z => hf z (by simp)
              rwa [this]
            | cons v l ihL =>
              intro θ ρ hnd h f hf
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all] at h
              refine ihL θ (Function.update ρ v (f v)) hnd.2 (h (f v)) f fun z hz => ?_
              by_cases hzv : z = v
              · subst hzv; simp
              · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
          have hvs_nd : vs.Nodup := List.nodup_range
          rcases List.mem_cons.mp hχ with rfl | hmem
          · have h1 := hreal_all vs ψ (fun _ => 0) hvs_nd (hmod (fun _ => 0))
              (toEnv b₀) fun z hz => by
                have hnot : ¬ z < q + 1 := fun h => hz (List.mem_range.mpr h)
                simp only [toEnv, hnot, ↓reduceDIte]
            exact ha₀ ((hψ_real (toEnv b₀) a₀ (fun k => by simp [toEnv, b₀, k.2])
              (by simp [toEnv, b₀])).mp h1)
          · rw [List.mem_map] at hmem
            obtain ⟨π, _, rfl⟩ := hmem
            let f : ℕ → ℚ := toEnv (b₀ ∘ π.symm)
            have h1 := hreal_all vs (permForm π)
              (fun _ => 0) hvs_nd (hmod (fun _ => 0)) f fun z hz => by
              have hnot : ¬ z < q + 1 := fun h => hz (List.mem_range.mpr h)
              simp only [f, toEnv, hnot, ↓reduceDIte]
            rw [PEFFormula.realize_substFree] at h1
            have h2 : ψ.Realize ℚ (toEnv b₀) := by
              refine (ψ.realize_congr fun z hz => ?_).mp h1
              have hzq : z < q + 1 := Finset.mem_range.mp (hψ_free hz)
              simp only [Function.comp_apply, f, toEnv, hzq, ↓reduceDIte, Fin.is_lt, Fin.eta,
                Equiv.symm_apply_apply]
            exact ha₀ ((hψ_real (toEnv b₀) a₀ (fun k => by simp [toEnv, b₀, k.2])
              (by simp [toEnv, b₀])).mp h2)
        by_cases hΦtrue : (applyPrefix (vs.map (.all, ·)) Φ).Models ℚ
        · exact breaksOr_of_forall_disj_false_each vs ψ (perms.map permForm) hclΦ hΦtrue hfalse_each
        · have hΦ_fail : ∃ a : Fin (q + 1) → ℚ, ¬ Φ.Realize ℚ (toEnv a) := by
            by_contra hall
            push Not at hall
            apply hΦtrue
            intro ρ
            have hall_list : ∀ (l : List ℕ) (ρ' : ℕ → ℚ),
                l.Nodup → (∀ f : ℕ → ℚ, (∀ z, z ∉ l → f z = ρ' z) → Φ.Realize ℚ f) →
                (applyPrefix (l.map (.all, ·)) Φ).Realize ℚ ρ' := by
              intro l
              induction l with
              | nil => intro ρ' _ h; exact h ρ' fun _ _ => rfl
              | cons v l ihL =>
                intro ρ' hnd h
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all]
                intro a
                refine ihL _ hnd.2 fun f hf => h f fun z hz => ?_
                rw [List.mem_cons, not_or] at hz
                rw [hf z hz.2, Function.update_of_ne hz.1]
            refine hall_list vs ρ List.nodup_range fun f _ => ?_
            have h1 := hall (fun i : Fin (q + 1) => f i.1)
            refine (Φ.realize_congr fun z hz => ?_).mp h1
            have hzq : z < q + 1 := Finset.mem_range.mp (hΦ_free hz)
            simp only [toEnv, hzq, ↓reduceDIte]
          rcases pef_eq_or_ne_definable_of_orderIso_invariant hinv Φ hΦ_free hΦ_inj hΦ_fail with
            ⟨eqF, heqFree, heqDef⟩ | ⟨neF, _, hneDef⟩
          · -- `=` is PEF-definable: add `x = z_i` and `z_i = z_j` disjuncts and apply
            -- `lem:little-temp-1`.
            let pairs : List (Fin (q + 1) × Fin (q + 1)) :=
              (Finset.univ.filter fun p : Fin (q + 1) × Fin (q + 1) => p.1 ≠ p.2).toList
            let eqDisj (p : Fin (q + 1) × Fin (q + 1)) : PEFFormula L :=
              eqF.substFree (fun k => if k = 0 then p.1.1 else p.2.1)
            let extraDisjs : List (PEFFormula L) := perms.map permForm ++ pairs.map eqDisj
            have hclAll : (applyPrefix (vs.map (.all, ·)) (pefBigOr ψ extraDisjs)).Closed := by
              rw [closed_applyPrefix_iff']
              intro z hz
              rw [mem_freeVars_pefBigOr] at hz
              have hzq : z < q + 1 := by
                rcases hz with h0 | ⟨χ, hχ, hzχ⟩
                · exact Finset.mem_range.mp (hψ_free h0)
                · rw [List.mem_append] at hχ
                  rcases hχ with h1 | h2
                  · rw [List.mem_map] at h1; obtain ⟨π, _, rfl⟩ := h1
                    obtain ⟨w, hw, rfl⟩ :=
                      Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset _ _ hzχ)
                    have hwlt : w < q + 1 := Finset.mem_range.mp (hψ_free hw)
                    simp only [hwlt, ↓reduceDIte]
                    exact Fin.is_lt _
                  · rw [List.mem_map] at h2; obtain ⟨p, _, rfl⟩ := h2
                    obtain ⟨w, _, rfl⟩ :=
                      Finset.mem_image.mp (PEFFormula.freeVars_substFree_subset _ _ hzχ)
                    split_ifs <;> exact Fin.is_lt _
              exact ⟨(.all, z), List.mem_map.mpr ⟨z, List.mem_range.mpr hzq, rfl⟩, rfl⟩
            have htrueAll : (applyPrefix (vs.map (.all, ·)) (pefBigOr ψ extraDisjs)).Models ℚ := by
              intro ρ
              have hall_list : ∀ (l : List ℕ) (ρ' : ℕ → ℚ),
                  l.Nodup → (∀ f : ℕ → ℚ, (∀ z, z ∉ l → f z = ρ' z) →
                    (pefBigOr ψ extraDisjs).Realize ℚ f) →
                  (applyPrefix (l.map (.all, ·)) (pefBigOr ψ extraDisjs)).Realize ℚ ρ' := by
                intro l
                induction l with
                | nil => intro ρ' _ h; exact h ρ' fun _ _ => rfl
                | cons v l ihL =>
                  intro ρ' hnd h
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all]
                  intro a
                  refine ihL _ hnd.2 fun f hf => h f fun z hz => ?_
                  rw [List.mem_cons, not_or] at hz
                  rw [hf z hz.2, Function.update_of_ne hz.1]
              refine hall_list vs ρ List.nodup_range fun f _ => ?_
              rw [realize_pefBigOr]
              by_cases hinj : Function.Injective (fun i : Fin (q + 1) => f i.1)
              · have hΦf : Φ.Realize ℚ f := by
                  refine (Φ.realize_congr fun z hz => ?_).mp (hΦ_inj _ hinj)
                  have hzq : z < q + 1 := Finset.mem_range.mp (hΦ_free hz)
                  simp only [toEnv, hzq, ↓reduceDIte]
                rw [realize_pefBigOr] at hΦf
                rcases hΦf with h0 | ⟨χ, hχ, hχf⟩
                · exact Or.inl h0
                · exact Or.inr ⟨χ, List.mem_append_left _ hχ, hχf⟩
              · unfold Function.Injective at hinj
                push Not at hinj
                obtain ⟨i, j, hfij, hij⟩ := hinj
                refine Or.inr ⟨eqDisj (i, j), List.mem_append_right _ (List.mem_map.mpr
                  ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩),
                    rfl⟩), ?_⟩
                rw [PEFFormula.realize_substFree, heqDef]
                simpa using hfij
            have hfalseAll : ∀ χ ∈ ψ :: extraDisjs,
                ¬ (applyPrefix (vs.map (.all, ·)) χ).Models ℚ := by
              intro χ hχ
              rcases List.mem_cons.mp hχ with rfl | hmem
              · exact hfalse_each ψ List.mem_cons_self
              · rw [List.mem_append] at hmem
                rcases hmem with h1 | h2
                · exact hfalse_each χ (List.mem_cons_of_mem _ h1)
                · rw [List.mem_map] at h2
                  obtain ⟨p, hp, rfl⟩ := h2
                  have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
                  intro hmod
                  have hreal_all : ∀ (l : List ℕ) (θ : PEFFormula L) (ρ : ℕ → ℚ),
                      l.Nodup → (applyPrefix (l.map (.all, ·)) θ).Realize ℚ ρ →
                      ∀ f : ℕ → ℚ, (∀ z, z ∉ l → f z = ρ z) → θ.Realize ℚ f := by
                    intro l
                    induction l with
                    | nil =>
                      intro θ ρ _ h f hf
                      have : f = ρ := funext fun z => hf z (by simp)
                      rwa [this]
                    | cons v l ihL =>
                      intro θ ρ hnd h f hf
                      rw [List.nodup_cons] at hnd
                      simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all] at h
                      refine ihL θ (Function.update ρ v (f v)) hnd.2 (h (f v)) f fun z hz => ?_
                      by_cases hzv : z = v
                      · subst hzv; simp
                      · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
                  let f : ℕ → ℚ := fun z => if z < q + 1 then (z : ℚ) else 0
                  have hf_real := hreal_all vs (eqDisj p) (fun _ => 0) List.nodup_range
                    (hmod (fun _ => 0)) f fun z hz => by
                    have hnot : ¬ z < q + 1 := fun h => hz (List.mem_range.mpr h)
                    simp only [f, hnot, ↓reduceIte]
                  rw [PEFFormula.realize_substFree, heqDef] at hf_real
                  simp only [Function.comp_apply, ↓reduceIte, Nat.one_ne_zero, f, p.1.2, p.2.2]
                    at hf_real
                  exact hpne (Fin.ext (Nat.cast_injective hf_real))
            exact breaksOr_of_forall_disj_false_each vs ψ extraDisjs hclAll htrueAll hfalseAll
          · exact breaksOr_of_pef_ne_definable hneDef

/-- Multi-block induction extending `lem:temp-1` to arbitrary prefixes: if `RealizeLt` and
`PEFFormula.Realize` differ on a prefixed formula, then `∨` breaks on `B`. -/
theorem breaksOr_of_prefix_ne_lt {L : Language.{0, 0}} [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L),
      (applyPrefix qs φ).freeVars ⊆ played →
      (∃ ρ : ℕ → ℚ, RealizeLt qs played φ ρ ∧ ¬ (applyPrefix qs φ).Realize ℚ ρ) →
      BreaksOr L ℚ
  | [], _, _, _, ⟨_, h1, h2⟩ => absurd h1 h2
  | (.ex, x) :: qs, played, φ, hsub, ⟨ρ, ⟨a, ha⟩, hnot⟩ => by
    have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x played := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    exact breaksOr_of_prefix_ne_lt hTemp qs (insert x played) φ hsub'
      ⟨Function.update ρ x a, ha, fun h => hnot ⟨a, h⟩⟩
  | (.all, x) :: qs, played, φ, hsub, ⟨ρ, hlt, hnot⟩ => by
    have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x played := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hsub (by simp [hzx, hz]))
    by_cases hinner : ∀ a : ℚ, (∀ y ∈ played, a < ρ y) →
        (applyPrefix qs φ).Realize ℚ (Function.update ρ x a)
    · let ps := played.toList
      let zs : Fin ps.length → ℕ := fun i => ps[i.1]'i.2
      have himg : Finset.univ.image zs = played := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, zs]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.mem_toList.mp (List.getElem_mem i.2),
          fun hz => let ⟨k, hk, hkz⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hz);
            ⟨⟨k, hk⟩, hkz⟩⟩
      exact breaksOr_of_all_ne_lt_single hTemp ps.length x zs (applyPrefix qs φ)
        (by rwa [himg]) ⟨ρ, fun a ha => hinner a fun y hy => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hy)
          exact ha ⟨k, hk⟩, hnot⟩
    · push Not at hinner
      obtain ⟨a, ha, hnotA⟩ := hinner
      exact breaksOr_of_prefix_ne_lt hTemp qs (insert x played) φ hsub'
        ⟨Function.update ρ x a, hlt a ha, hnotA⟩

/-- Repaired **Temporal Corollary** (`main.tex:817-819`): on any temporal language `B`, the
strictly-less strategy `∀^<` is optimal for Universal iff `∨` does not break on `B`. -/
theorem strictlyLessOptimal_iff_not_breaksOr {L : Language.{0, 0}} [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) :
    StrictlyLessOptimal L ↔ ¬ BreaksOr L ℚ := by
  constructor
  · intro hOpt ⟨qs, φ₁, φ₂, hcl, htrue, hfalse₁, hfalse₂⟩
    have h1 := (hOpt qs (φ₁.or φ₂) hcl).mpr htrue (fun _ => 0)
    have hsplit := (realizeLt_or_iff hTemp qs ∅ φ₁ φ₂ (fun _ => 0)
      (by rw [PEFFormula.closed_iff] at hcl; simp [hcl])).mp h1
    have hcl₁ : (applyPrefix qs φ₁).Closed := by
      rw [closed_applyPrefix_iff'] at hcl ⊢
      exact fun x hx => hcl x (by simp [hx])
    have hcl₂ : (applyPrefix qs φ₂).Closed := by
      rw [closed_applyPrefix_iff'] at hcl ⊢
      exact fun x hx => hcl x (by simp [hx])
    rcases hsplit with hlt₁ | hlt₂
    · apply hfalse₁
      rw [← hOpt qs φ₁ hcl₁]
      intro ρ
      exact (realizeLt_congr qs ∅ φ₁ fun z hz => by
        rw [PEFFormula.closed_iff] at hcl₁; simp [hcl₁] at hz).mp hlt₁
    · apply hfalse₂
      rw [← hOpt qs φ₂ hcl₂]
      intro ρ
      exact (realizeLt_congr qs ∅ φ₂ fun z hz => by
        rw [PEFFormula.closed_iff] at hcl₂; simp [hcl₂] at hz).mp hlt₂
  · intro hnotOr qs φ hcl
    refine ⟨fun hlt ρ => ?_, fun hmod ρ => realizeLt_of_realize qs ∅ φ ρ (hmod ρ)⟩
    by_contra hnot
    exact hnotOr (breaksOr_of_prefix_ne_lt hTemp qs ∅ φ
      (by rw [PEFFormula.closed_iff] at hcl; simp [hcl]) ⟨ρ, hlt ρ, hnot⟩)

end StrictlyLessSemantics

end Papers.arxiv_2408_13840
