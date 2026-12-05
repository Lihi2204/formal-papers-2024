module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.OrderedCSP
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Fagin.Ordered.Completeness
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Tagged
import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Coloring
import Mathlib.Tactic.FinCases

/-!
# `NP`-Completeness of the Intractable OR-Construction (Lemmas 3.18 & 3.19)

This module proves the complexity-theoretic hardness results of Section 3.2:
- **Lemma 3.18 (`lem_intractable_or_NPC_basic`)**: `NP`-completeness of
  `CSP(OR_NPC[1_{R₁}, 1_{R₂}])` via a dimension-4 quantifier-free reduction from ordered
  3-colorability (`Cslib.Logic.FO.Ordered.ThreeColorable`).
- **Lemma 3.19 (`lem_intractable_or_NPC_reduce`)** and `cor_intractable_or_NPC_complete`:
  first-order / logspace / polynomial-time Karp reduction from `CSP(OR_NPC[1_{R₁}, 1_{R₂}])` to
  `CSP(OR_NPC[A₁, A₂])` whenever each `Aᵢ` has an inclusion-wise minimal no-instance of size `≥ 3`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Cslib.Complexity

/-! ### Lemma 3.18: `NP`-Completeness of `CSP(OR_NPC[1_{R₁}, 1_{R₂}])` -/

/-- Relational language with a single ternary relation symbol `R`. -/
@[expose]
def oneRelLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 3 => Unit
    | _ => Empty

/-- The unique ternary relation symbol of `oneRelLang`. -/
abbrev oneRelSym : oneRelLang.Relations 3 := Unit.unit

private abbrev oneLeftRel : (orLang oneRelLang oneRelLang).Relations 3 :=
  OrRel.left (L₁ := oneRelLang) (L₂ := oneRelLang) oneRelSym

private abbrev oneRightRel : (orLang oneRelLang oneRelLang).Relations 3 :=
  OrRel.right (L₁ := oneRelLang) (L₂ := oneRelLang) oneRelSym

instance instIsRelationalOneRelLang : oneRelLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyZeroOneRelLang : IsEmpty (oneRelLang.Relations 0) :=
  inferInstanceAs (IsEmpty Empty)

/-- Vocabulary enumerating the single ternary relation symbol of `oneRelLang`. -/
def oneRelVocab : Vocabulary oneRelLang where
  count := 1
  symbol :=
    { toFun := fun _ ↦ ⟨3, ()⟩
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun ⟨n, R⟩ ↦ by
        match n, R with
        | 3, () => rfl }

/-- The 1-element template `1_R` with empty ternary relation `R^{1_R} = ∅` (Section 3.2). -/
@[instance_reducible, expose]
def oneStruct : oneRelLang.Structure Unit where
  funMap fn := isEmptyElim fn
  RelMap _ _ := False

private def basicTagCode : Bool × Fin 3 → Fin 3 → Bool
  | (false, 0) => ![false, false, false]
  | (false, 1) => ![false, false, true]
  | (false, 2) => ![false, true, false]
  | (true, 0) => ![false, true, true]
  | (true, 1) => ![true, false, false]
  | (true, 2) => ![true, false, true]

private theorem basicTagCode_injective : Function.Injective basicTagCode := by
  intro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases b₁ <;> cases b₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [basicTagCode]

private def HasBinTag {n d m : ℕ} [Fact (2 ≤ n)] (bs : Fin d → Bool)
    (u : Fin (d + m) → Fin n) : Prop :=
  ∀ i : Fin d, u (Fin.castAdd m i) = if bs i then QFNumeric.maxFin n else 0

private theorem hasBinTag_unique {n d m : ℕ} [Fact (2 ≤ n)] {bs₁ bs₂ : Fin d → Bool}
    {u : Fin (d + m) → Fin n} (h₁ : HasBinTag bs₁ u) (h₂ : HasBinTag bs₂ u) : bs₁ = bs₂ := by
  funext i
  have := (Fact.out : 2 ≤ n)
  have hi := congrArg Fin.val ((h₁ i).symm.trans (h₂ i))
  cases hb₁ : bs₁ i <;> cases hb₂ : bs₂ i <;> simp_all [QFNumeric.maxFin] <;> omega

private theorem hasBinTag_mkTagged {n d m : ℕ} [Fact (2 ≤ n)] (bs₁ bs₂ : Fin d → Bool)
    (payload : Fin m → Fin n) : HasBinTag bs₁ (mkTagged bs₂ payload) ↔ bs₁ = bs₂ := by
  constructor
  · intro h; exact hasBinTag_unique h (fun i ↦ mkTagged_tag bs₂ payload i)
  · rintro rfl i; exact mkTagged_tag bs₁ payload i

private theorem eq_mkTagged_of_hasBinTag {n d m : ℕ} [Fact (2 ≤ n)] {bs : Fin d → Bool}
    {u : Fin (d + m) → Fin n} (h : HasBinTag bs u) :
    u = mkTagged bs (fun j ↦ u (Fin.natAdd d j)) := by
  funext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · rw [mkTagged_tag, h i]
  · rw [mkTagged_payload]

@[instance_reducible]
private def localTupleStruct {L L' : Language.{0, 0}} [L'.IsRelational] {k : ℕ}
    (I : FullTupleInterpretation L L' k) (M : Ordered.Structure L) :
    L'.Structure (Fin k → Fin M.size) where
  funMap fn := isEmptyElim fn
  RelMap R u := (I.rel R).Realize (fun p ↦ u p.1 p.2)

private noncomputable def localTupleEquiv {L L' : Language.{0, 0}} [L'.IsRelational] {k : ℕ}
    (I : FullTupleInterpretation L L' k) (hk : 0 < k)
    {hI : I.toDomainInterpretation.Admissible} (M : Ordered.Structure L) :
    let _ := localTupleStruct I M
    (Fin k → Fin M.size) ≃[L'] I.toDomainInterpretation.map hI M := by
  let _ := localTupleStruct I M
  have hI_eq : hI = I.admissible_toDomainInterpretation hk := Subsingleton.elim _ _
  subst hI_eq
  have hc : (I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hk) M).size =
      M.size ^ k :=
    I.card_toDomainInterpretation M
  let e : (Fin k → Fin M.size) ≃
      Fin (I.toDomainInterpretation.map (I.admissible_toDomainInterpretation hk) M).size :=
    lexEquiv.trans (finCongr hc.symm)
  refine { e with map_fun' := fun fn _ ↦ isEmptyElim fn, map_rel' := ?_ }
  intro r R u
  rw [I.relMap_map_toDomainInterpretation hk R (e.toFun ∘ u)]
  change (I.rel R).Realize (fun p ↦ lexEquiv.symm ((Fin.cast hc ∘ (e.toFun ∘ u)) p.1) p.2) ↔
    (I.rel R).Realize (fun p ↦ u p.1 p.2)
  refine iff_of_eq (congrArg (I.rel R).Realize (funext fun ⟨a, j⟩ ↦ ?_))
  change lexEquiv.symm (lexEquiv (u a)) j = u a j
  exact congrFun (lexEquiv.symm_apply_apply (u a)) j

private noncomputable def ordHasTag {L : Language.{0, 0}} {r d : ℕ} (m : ℕ)
    (bs : Fin d → Bool) (a : Fin r) : (Ordered.language L).Formula (Fin r × Fin (d + m)) :=
  Formula.iInf fun i : Fin d ↦
    Term.equal (.var (a, Fin.castAdd m i))
      (if bs i then Ordered.max L else Ordered.zero L)

private theorem realize_ordHasTag {L : Language.{0, 0}} {n r d m : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (bs : Fin d → Bool) (a : Fin r) (x : Fin r × Fin (d + m) → Fin n) :
    (ordHasTag (L := L) m bs a).Realize x ↔ HasBinTag bs (fun j ↦ x (a, j)) := by
  rw [ordHasTag, Formula.realize_iInf]
  refine forall_congr' fun i ↦ ?_
  cases h : bs i
  · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_equal, Term.realize_var]
    exact ⟨fun heq ↦ Fin.ext ((congrArg Fin.val heq).trans (Ordered.realize_zero_val x)),
      fun heq ↦ heq ▸ Fin.ext (Ordered.realize_zero_val x).symm⟩
  · simp only [↓reduceIte, Formula.realize_equal, Term.realize_var]
    exact ⟨fun heq ↦ Fin.ext ((congrArg Fin.val heq).trans (Ordered.realize_max_val x)),
      fun heq ↦ heq ▸ Fin.ext (Ordered.realize_max_val x).symm⟩

private theorem realize_ordRel {L : Language.{0, 0}} {α : Type*} {r : ℕ}
    (R : L.Relations r) (ts : Fin r → (Ordered.language L).Term α)
    {M : Ordered.Structure L} (v : α → M) :
    (Relations.formula (L := Ordered.language L)
      (LHom.sumInl.onRelation R) ts).Realize v ↔
      RelMap (M := M) R (fun j ↦ (ts j).realize v) :=
  Formula.realize_rel

private theorem realize_ordRel₂ {L : Language.{0, 0}} {α : Type*}
    (R : L.Relations 2) (t₁ t₂ : (Ordered.language L).Term α)
    {M : Ordered.Structure L} (v : α → M) :
    (Relations.formula₂ (L := Ordered.language L)
      (LHom.sumInl.onRelation R) t₁ t₂).Realize v ↔
      RelMap (M := M) R ![t₁.realize v, t₂.realize v] :=
  Formula.realize_rel₂

private noncomputable def threeColToBasicOr :
    FullTupleInterpretation Language.graph (orLang oneRelLang oneRelLang) (3 + 1) where
  rel {r} R :=
    match R with
    | .left R₁ =>
      match r, R₁ with
      | 3, () =>
        ordHasTag 1 (basicTagCode (false, 0)) 0 ⊓
        ordHasTag 1 (basicTagCode (false, 1)) 1 ⊓
        ordHasTag 1 (basicTagCode (false, 2)) 2 ⊓
        Term.equal (.var (0, Fin.natAdd 3 0)) (.var (1, Fin.natAdd 3 0)) ⊓
        Term.equal (.var (1, Fin.natAdd 3 0)) (.var (2, Fin.natAdd 3 0))
    | .right R₂ =>
      match r, R₂ with
      | 3, () =>
        Formula.iSup fun j : Fin 3 ↦
          ordHasTag 1 (basicTagCode (true, j)) 0 ⊓
          ordHasTag 1 (basicTagCode (true, j)) 1 ⊓
          ordHasTag 1 (basicTagCode (true, j)) 2 ⊓
          Term.equal (.var (1, Fin.natAdd 3 0)) (.var (2, Fin.natAdd 3 0)) ⊓
          Relations.formula₂ (L := Ordered.language Language.graph)
            (LHom.sumInl.onRelation Language.adj)
            (.var (0, Fin.natAdd 3 0)) (.var (1, Fin.natAdd 3 0))
    | .sep =>
      Formula.iSup fun j : Fin 3 ↦
        ordHasTag 1 (basicTagCode (false, j)) 0 ⊓
        ordHasTag 1 (basicTagCode (true, j)) 1 ⊓
        Term.equal (.var (0, Fin.natAdd 3 0)) (.var (1, Fin.natAdd 3 0))

private theorem threeCol_reduces_basicOr :
    let _ : oneRelLang.Structure Unit := oneStruct
    let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
    Ordered.Reduces Ordered.ThreeColorable
      (cspOrderedQuery (orLang oneRelLang oneRelLang) (OrElem Unit Unit)) := by
  let _ : oneRelLang.Structure Unit := oneStruct
  let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
  refine threeColToBasicOr.reduces (by omega : 0 < 3 + 1) fun M ↦ ?_
  rw [mem_ThreeColorable, mem_cspOrderedQuery]
  let _ := localTupleStruct threeColToBasicOr M
  rw [← inCSP_iff_of_equiv (localTupleEquiv threeColToBasicOr (by omega) M), inCSP_iff]
  let pos (j : Fin 3) (u : M) : Fin (3 + 1) → M := mkTagged (basicTagCode (false, j)) ![u]
  let neg (j : Fin 3) (u : M) : Fin (3 + 1) → M := mkTagged (basicTagCode (true, j)) ![u]
  have hpos_val : ∀ j u, pos j u (Fin.natAdd 3 0) = u := fun j u ↦ mkTagged_payload _ _ 0
  have hneg_val : ∀ j u, neg j u (Fin.natAdd 3 0) = u := fun j u ↦ mkTagged_payload _ _ 0
  constructor
  · rintro ⟨c, hc⟩
    let _ : DecidablePred (fun t : Fin (3 + 1) → M ↦
      ∃ j : Fin 3, HasBinTag (basicTagCode (false, j)) t) := Classical.decPred _
    let _ : DecidablePred (fun t : Fin (3 + 1) → M ↦
      ∃ j : Fin 3, HasBinTag (basicTagCode (true, j)) t) := Classical.decPred _
    let f : (Fin (3 + 1) → M) → OrElem Unit Unit := fun t ↦
      if hpos : ∃ j : Fin 3, HasBinTag (basicTagCode (false, j)) t then
        if c (t (Fin.natAdd 3 0)) = hpos.choose then .c1 else .inl ()
      else if hneg : ∃ j : Fin 3, HasBinTag (basicTagCode (true, j)) t then
        if c (t (Fin.natAdd 3 0)) = hneg.choose then .inr () else .c2
      else .inl ()
    have hf_pos : ∀ j u, f (pos j u) = if c u = j then .c1 else .inl () := by
      intro j u
      have h1 : ∃ j', HasBinTag (basicTagCode (false, j')) (pos j u) :=
        ⟨j, (hasBinTag_mkTagged _ _ _).mpr rfl⟩
      have hj' : h1.choose = j := by
        have := basicTagCode_injective (hasBinTag_unique h1.choose_spec
          ((hasBinTag_mkTagged _ _ _).mpr rfl))
        exact (Prod.mk.inj this).2
      simp only [f, h1, ↓reduceDIte, hj', pos, mkTagged_payload]
      rfl
    have hf_neg : ∀ j u, f (neg j u) = if c u = j then .inr () else .c2 := by
      intro j u
      have h1 : ¬ ∃ j', HasBinTag (basicTagCode (false, j')) (neg j u) := by
        rintro ⟨j', hj'⟩
        have := basicTagCode_injective (hasBinTag_unique hj'
          ((hasBinTag_mkTagged _ _ _).mpr rfl))
        exact Bool.false_ne_true (Prod.mk.inj this).1
      have h2 : ∃ j', HasBinTag (basicTagCode (true, j')) (neg j u) :=
        ⟨j, (hasBinTag_mkTagged _ _ _).mpr rfl⟩
      have hj' : h2.choose = j := by
        have := basicTagCode_injective (hasBinTag_unique h2.choose_spec
          ((hasBinTag_mkTagged _ _ _).mpr rfl))
        exact (Prod.mk.inj this).2
      simp only [f, h1, ↓reduceDIte, h2, hj', neg, mkTagged_payload]
      rfl
    refine ⟨{ toFun := f, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
    intro r R ts hts
    cases R with
    | left R₁ =>
      match r, R₁ with
      | 3, () =>
        change (threeColToBasicOr.rel oneLeftRel).Realize (fun p ↦ ts p.1 p.2) at hts
        simp only [threeColToBasicOr, oneLeftRel, oneRelSym, Formula.realize_inf, realize_ordHasTag,
          Formula.realize_equal, Term.realize_var] at hts
        rcases hts with ⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, h01⟩, h12⟩
        let u := ts 0 (Fin.natAdd 3 0)
        have hts0 : ts 0 = pos 0 u :=
          (eq_mkTagged_of_hasBinTag hm0).trans (by congr 1; funext i; fin_cases i; rfl)
        have hts1 : ts 1 = pos 1 u :=
          (eq_mkTagged_of_hasBinTag hm1).trans (by congr 1; funext i; fin_cases i; exact h01.symm)
        have hts2 : ts 2 = pos 2 u :=
          (eq_mkTagged_of_hasBinTag hm2).trans
            (by congr 1; funext i; fin_cases i; exact h12.symm.trans h01.symm)
        right; right
        refine ⟨fun i ↦ ?_, ?_, ⟨c u, ?_⟩⟩
        · fin_cases i
          · change f (ts 0) = .c1 ∨ ∃ a, f (ts 0) = .inl a
            rw [hts0, hf_pos]; split_ifs <;> simp
          · change f (ts 1) = .c1 ∨ ∃ a, f (ts 1) = .inl a
            rw [hts1, hf_pos]; split_ifs <;> simp
          · change f (ts 2) = .c1 ∨ ∃ a, f (ts 2) = .inl a
            rw [hts2, hf_pos]; split_ifs <;> simp
        · generalize hcu : c u = k
          fin_cases k
          · exact ⟨1, (), trivial, by simp [hts1, hf_pos, hcu]⟩
          · exact ⟨0, (), trivial, by simp [hts0, hf_pos, hcu]⟩
          · exact ⟨0, (), trivial, by simp [hts0, hf_pos, hcu]⟩
        · generalize hcu : c u = k
          fin_cases k <;> simp [hts0, hts1, hts2, hf_pos, hcu]
    | right R₂ =>
      match r, R₂ with
      | 3, () =>
        change (threeColToBasicOr.rel oneRightRel).Realize (fun p ↦ ts p.1 p.2) at hts
        simp only [threeColToBasicOr, oneRightRel, oneRelSym, Formula.realize_iSup,
          Formula.realize_inf, realize_ordHasTag, Formula.realize_equal, Term.realize_var,
          realize_ordRel₂] at hts
        obtain ⟨j, ⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, h12⟩, hadj⟩⟩ := hts
        let u := ts 0 (Fin.natAdd 3 0)
        let w := ts 1 (Fin.natAdd 3 0)
        have hts0 : ts 0 = neg j u :=
          (eq_mkTagged_of_hasBinTag hm0).trans (by congr 1; funext i; fin_cases i; rfl)
        have hts1 : ts 1 = neg j w :=
          (eq_mkTagged_of_hasBinTag hm1).trans (by congr 1; funext i; fin_cases i; rfl)
        have hts2 : ts 2 = neg j w :=
          (eq_mkTagged_of_hasBinTag hm2).trans (by congr 1; funext i; fin_cases i; exact h12.symm)
        have hne : c u ≠ c w := hc u w hadj
        by_cases hcu : c u = j
        · have hcw : c w ≠ j := fun h ↦ hne (hcu.trans h.symm)
          right; right
          refine ⟨fun i ↦ ?_, ⟨0, (), trivial, by simp [hts0, hf_neg, hcu]⟩,
            ⟨1, by simp [hts1, hf_neg, hcw]⟩⟩
          fin_cases i
          · simp [hts0, hf_neg, hcu]
          · simp [hts1, hf_neg, hcw]
          · simp [hts2, hf_neg, hcw]
        · by_cases hcw : c w = j
          · right; right
            refine ⟨fun i ↦ ?_, ⟨1, (), trivial, by simp [hts1, hf_neg, hcw]⟩,
              ⟨0, by simp [hts0, hf_neg, hcu]⟩⟩
            fin_cases i
            · simp [hts0, hf_neg, hcu]
            · simp [hts1, hf_neg, hcw]
            · simp [hts2, hf_neg, hcw]
          · right; left; intro i
            fin_cases i
            · simp [hts0, hf_neg, hcu]
            · simp [hts1, hf_neg, hcw]
            · simp [hts2, hf_neg, hcw]
    | sep =>
      change (threeColToBasicOr.rel .sep).Realize (fun p ↦ ts p.1 p.2) at hts
      simp only [threeColToBasicOr, Formula.realize_iSup, Formula.realize_inf, realize_ordHasTag,
        Formula.realize_equal, Term.realize_var] at hts
      obtain ⟨j, ⟨hm0, hm1⟩, h01⟩ := hts
      let u := ts 0 (Fin.natAdd 3 0)
      have hts0 : ts 0 = pos j u :=
        (eq_mkTagged_of_hasBinTag hm0).trans (by congr 1; funext i; fin_cases i; rfl)
      have hts1 : ts 1 = neg j u :=
        (eq_mkTagged_of_hasBinTag hm1).trans (by congr 1; funext i; fin_cases i; exact h01.symm)
      change ((∃ a₁, f (ts 0) = .inl a₁) ∧ (f (ts 1) = .c2 ∨ ∃ a₂ ∈ Set.univ, f (ts 1) = .inr a₂)) ∨
        ((f (ts 0) = .c1 ∨ ∃ a₁ ∈ Set.univ, f (ts 0) = .inl a₁) ∧ (∃ a₂, f (ts 1) = .inr a₂))
      rw [hts0, hts1, hf_pos, hf_neg]
      by_cases hcu : c u = j
      · right; simp [hcu]
      · left; simp [hcu]
  · rintro ⟨g⟩
    have hpos_ex : ∀ u : M, ∃ j : Fin 3, g (pos j u) = .c1 := by
      intro u
      have hrel : RelMap (L := orLang oneRelLang oneRelLang) oneLeftRel
          ![pos 0 u, pos 1 u, pos 2 u] := by
        change (threeColToBasicOr.rel oneLeftRel).Realize _
        simp only [threeColToBasicOr, oneLeftRel, oneRelSym, Formula.realize_inf, realize_ordHasTag,
          Formula.realize_equal, Term.realize_var]
        exact ⟨⟨⟨⟨by simpa [pos] using (hasBinTag_mkTagged _ _ ![u]).mpr rfl,
          by simpa [pos] using (hasBinTag_mkTagged _ _ ![u]).mpr rfl⟩,
          by simpa [pos] using (hasBinTag_mkTagged _ _ ![u]).mpr rfl⟩,
          by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpos_val]⟩,
          by simp only [Matrix.cons_val_one, Matrix.cons_val, hpos_val]⟩
      rcases g.map_rel' oneLeftRel ![pos 0 u, pos 1 u, pos 2 u] hrel with
        ⟨_, _, hF⟩ | hC | ⟨_, _, ⟨j, hj⟩⟩
      · exact False.elim hF
      · exact ⟨0, hC 0⟩
      · fin_cases j
        · exact ⟨0, hj⟩
        · exact ⟨1, hj⟩
        · exact ⟨2, hj⟩
    choose c hc using hpos_ex
    refine ⟨c, fun u w hadj heq ↦ ?_⟩
    let j := c u
    have hgu : g (pos j u) = .c1 := hc u
    have hgw : g (pos j w) = .c1 := by simpa [j, heq] using hc w
    have hsep_u : RelMap (L := orLang oneRelLang oneRelLang) OrRel.sep ![pos j u, neg j u] := by
      change (threeColToBasicOr.rel .sep).Realize _
      simp only [threeColToBasicOr, Formula.realize_iSup, Formula.realize_inf, realize_ordHasTag,
        Formula.realize_equal, Term.realize_var]
      exact ⟨j, ⟨by simpa [pos] using (hasBinTag_mkTagged (basicTagCode (false, j))
          (basicTagCode (false, j)) ![u]).mpr rfl,
        by simpa [neg] using (hasBinTag_mkTagged (basicTagCode (true, j))
          (basicTagCode (true, j)) ![u]).mpr rfl⟩,
        by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpos_val, hneg_val]⟩
    have hsep_w : RelMap (L := orLang oneRelLang oneRelLang) OrRel.sep ![pos j w, neg j w] := by
      change (threeColToBasicOr.rel .sep).Realize _
      simp only [threeColToBasicOr, Formula.realize_iSup, Formula.realize_inf, realize_ordHasTag,
        Formula.realize_equal, Term.realize_var]
      exact ⟨j, ⟨by simpa [pos] using (hasBinTag_mkTagged (basicTagCode (false, j))
          (basicTagCode (false, j)) ![w]).mpr rfl,
        by simpa [neg] using (hasBinTag_mkTagged (basicTagCode (true, j))
          (basicTagCode (true, j)) ![w]).mpr rfl⟩,
        by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpos_val, hneg_val]⟩
    have hne_u : g (neg j u) ≠ .c2 := by
      rcases g.map_rel' .sep ![pos j u, neg j u] hsep_u with ⟨⟨_, hu⟩, _⟩ | ⟨_, ⟨_, hw⟩⟩
      · change g (pos j u) = .inl () at hu; rw [hgu] at hu; cases hu
      · change g (neg j u) = .inr () at hw; rw [hw]; intro h'; cases h'
    have hne_w : g (neg j w) ≠ .c2 := by
      rcases g.map_rel' .sep ![pos j w, neg j w] hsep_w with ⟨⟨_, hu⟩, _⟩ | ⟨_, ⟨_, hw⟩⟩
      · change g (pos j w) = .inl () at hu; rw [hgw] at hu; cases hu
      · change g (neg j w) = .inr () at hw; rw [hw]; intro h'; cases h'
    have hrel2 : RelMap (L := orLang oneRelLang oneRelLang) oneRightRel
        ![neg j u, neg j w, neg j w] := by
      change (threeColToBasicOr.rel oneRightRel).Realize _
      simp only [threeColToBasicOr, oneRightRel, oneRelSym, Formula.realize_iSup,
        Formula.realize_inf, realize_ordHasTag, Formula.realize_equal, Term.realize_var,
        realize_ordRel₂]
      exact ⟨j, ⟨⟨⟨⟨by simpa [neg] using (hasBinTag_mkTagged _ _ ![u]).mpr rfl,
        by simpa [neg] using (hasBinTag_mkTagged _ _ ![w]).mpr rfl⟩,
        by simpa [neg] using (hasBinTag_mkTagged _ _ ![w]).mpr rfl⟩, rfl⟩,
        by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hneg_val] using hadj⟩⟩
    rcases g.map_rel' oneRightRel ![neg j u, neg j w, neg j w] hrel2 with
      ⟨_, _, hF⟩ | hC | ⟨_, _, ⟨i, hi⟩⟩
    · exact False.elim hF
    · exact hne_u (hC 0)
    · fin_cases i
      · exact hne_u hi
      · exact hne_w hi
      · exact hne_w hi

/-- **Lemma 3.18 (`lem:intractable-or-NPC-basic`)**: `CSP(OR_NPC[1_{R₁}, 1_{R₂}])` is
`NP`-complete. -/
theorem lem_intractable_or_NPC_basic :
    let _ : oneRelLang.Structure Unit := oneStruct
    let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
    NPComplete encStructure
      ((cspOrderedQuery (orLang oneRelLang oneRelLang) (OrElem Unit Unit)).encodedLanguage
        (orVocabulary oneRelVocab oneRelVocab)) := by
  let _ : oneRelLang.Structure Unit := oneStruct
  let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
  refine ⟨cspOrderedQuery_mem_NP _ _, ?_⟩
  have hred := (threeCol_reduces_basicOr.logSpaceReducible graphVocabulary
    (orVocabulary oneRelVocab oneRelVocab)).polyTimeReducible
  exact threeColorable_npComplete.2.trans hred

/-! ### Lemma 3.19: Karp Reduction to General `CSP(OR_NPC[A₁, A₂])` -/

/-- Induced `L`-structure on a subset `S ⊆ C` of an `L`-structure `C`. -/
@[instance_reducible, expose]
def inducedSubStruct {L : Language.{0, 0}} [L.IsRelational] {C : Type*} [L.Structure C]
    (S : Set C) : L.Structure S where
  funMap fn := isEmptyElim fn
  RelMap R t := RelMap (M := C) R (fun j ↦ (t j).val)

/-- A structure `C` is an **inclusion-wise minimal no-instance** of `CSP(A)` if `C ∉ CSP(A)` and
every proper induced substructure of `C` lies in `CSP(A)` (Section 3.2). -/
def IsMinimalNoInstance (L : Language.{0, 0}) [L.IsRelational]
    (A : Type*) [L.Structure A] (C : Type*) [L.Structure C] : Prop :=
  ¬ InCSP L A C ∧
    ∀ S : Set C, S ≠ Set.univ →
      let _ := inducedSubStruct (L := L) S
      InCSP L A S

/-- Characterization of `IsMinimalNoInstance`. -/
theorem isMinimalNoInstance_iff {L : Language.{0, 0}} [L.IsRelational]
    {A : Type*} [L.Structure A] {C : Type*} [L.Structure C] :
    IsMinimalNoInstance L A C ↔
      ¬ InCSP L A C ∧
        ∀ S : Set C, S ≠ Set.univ →
          let _ := inducedSubStruct (L := L) S
          InCSP L A S := Iff.rfl

private theorem exists_surjective_fin3 {C : Type*} [Fintype C] (hC : 3 ≤ Fintype.card C) :
    ∃ part : C → Fin 3, Function.Surjective part := by
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨fun x ↦ if h : (e x).val < 3 then ⟨(e x).val, h⟩ else 0, fun j ↦ ?_⟩
  refine ⟨e.symm ⟨j.val, lt_of_lt_of_le j.2 hC⟩, ?_⟩
  simp [e, j.2]

private theorem minimal_no_instance_nonempty_and_no_isolated {L : Language.{0, 0}} [L.IsRelational]
    {A C : Type*} [Fintype C] [L.Structure A] [L.Structure C]
    (hmin : IsMinimalNoInstance L A C) (hC : 3 ≤ Fintype.card C) :
    Nonempty A ∧ ∀ x : C, ∃ (r : ℕ) (R : L.Relations r) (t : Fin r → C),
      RelMap (M := C) R t ∧ ∃ j, t j = x := by
  have hneC : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hneC
  have h1ne : ({x₀} : Set C) ≠ Set.univ := by
    intro h
    have : Fintype.card C ≤ 1 := by
      have hcard := congrArg (fun S : Set C ↦ (setFinset S).card) h
      have h1 : (setFinset ({x₀} : Set C)).card = 1 := by
        have heq : setFinset ({x₀} : Set C) = {x₀} := by ext y; simp
        rw [heq, Finset.card_singleton]
      have h2 : (setFinset (Set.univ : Set C)).card = Fintype.card C := by
        have heq : setFinset (Set.univ : Set C) = Finset.univ := by ext y; simp
        rw [heq, Finset.card_univ]
      omega
    omega
  have h1CSP := hmin.2 {x₀} h1ne
  let _ := inducedSubStruct (L := L) ({x₀} : Set C)
  obtain ⟨f₁⟩ := inCSP_iff.mp h1CSP
  have hneA : Nonempty A := ⟨f₁ ⟨x₀, Set.mem_singleton x₀⟩⟩
  refine ⟨hneA, fun x ↦ ?_⟩
  by_contra hiso
  push Not at hiso
  have hSne : ({y : C | y ≠ x} : Set C) ≠ Set.univ := by
    intro h
    have : x ∈ ({y : C | y ≠ x} : Set C) := by rw [h]; trivial
    exact this rfl
  let _ := inducedSubStruct (L := L) ({y : C | y ≠ x} : Set C)
  obtain ⟨f⟩ := inCSP_iff.mp (hmin.2 {y : C | y ≠ x} hSne)
  obtain ⟨a₀⟩ := hneA
  let _ : DecidableEq C := Classical.decEq C
  apply hmin.1
  rw [inCSP_iff]
  refine ⟨{ toFun := fun y ↦ if h : y = x then a₀ else f ⟨y, h⟩
            map_fun' := fun fn ↦ isEmptyElim fn
            map_rel' := fun {r} R t ht ↦ ?_ }⟩
  have hnx : ∀ j, t j ≠ x := fun j hj ↦ hiso r R t ht j hj
  have hfeq : (fun j ↦ if h : t j = x then a₀ else f ⟨t j, h⟩) =
      fun j ↦ f ⟨t j, hnx j⟩ :=
    funext fun j ↦ dite_eq_right_of_eq_false (eq_false (hnx j))
  change RelMap R (fun j ↦ if h : t j = x then a₀ else f ⟨t j, h⟩)
  rw [hfeq]
  exact f.map_rel' R (fun j ↦ ⟨t j, hnx j⟩) ht

private theorem exists_binary_code {T : Type*} [Finite T] :
    ∃ (d : ℕ) (code : T → Fin d → Bool), Function.Injective code := by
  let _ : Fintype T := Fintype.ofFinite T
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨Fintype.card T, fun t i ↦ decide (e t = i), fun t₁ t₂ h ↦ ?_⟩
  have := congrFun h (e t₁)
  simp only [decide_true, true_eq_decide_iff] at this
  exact e.injective this.symm

private abbrev oneSepRel : (orLang oneRelLang oneRelLang).Relations 2 :=
  OrRel.sep (L₁ := oneRelLang) (L₂ := oneRelLang)

private noncomputable def basicConflictFormula {r k : ℕ} :
    (Ordered.language (orLang oneRelLang oneRelLang)).Formula (Fin r × Fin k) :=
  let isL : (Ordered.language (orLang oneRelLang oneRelLang)).Formula Unit :=
    Formula.iExs (Fin 3)
      (Relations.formula (L := Ordered.language (orLang oneRelLang oneRelLang))
          (LHom.sumInl.onRelation oneLeftRel) (fun j ↦ .var (.inr j)) ⊓
        Formula.iSup fun j : Fin 3 ↦ Term.equal (.var (.inr j)) (.var (.inl ()))) ⊔
    Formula.iExs Unit
      (Relations.formula₂ (L := Ordered.language (orLang oneRelLang oneRelLang))
        (LHom.sumInl.onRelation oneSepRel) (.var (.inl ())) (.var (.inr ())))
  let isR : (Ordered.language (orLang oneRelLang oneRelLang)).Formula Unit :=
    Formula.iExs (Fin 3)
      (Relations.formula (L := Ordered.language (orLang oneRelLang oneRelLang))
          (LHom.sumInl.onRelation oneRightRel) (fun j ↦ .var (.inr j)) ⊓
        Formula.iSup fun j : Fin 3 ↦ Term.equal (.var (.inr j)) (.var (.inl ()))) ⊔
    Formula.iExs Unit
      (Relations.formula₂ (L := Ordered.language (orLang oneRelLang oneRelLang))
        (LHom.sumInl.onRelation oneSepRel) (.var (.inr ())) (.var (.inl ())))
  (FO.closeEx Unit (isL ⊓ isR)).relabel Empty.elim

private theorem realize_basicConflictFormula {r k : ℕ}
    (M : Ordered.Structure (orLang oneRelLang oneRelLang))
    (x : Fin r × Fin k → M) :
    (basicConflictFormula (r := r) (k := k)).Realize x ↔
      ∃ u : M, IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u ∧
        IsRightVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u := by
  rw [basicConflictFormula, Formula.realize_relabel]
  let body : (Ordered.language (orLang oneRelLang oneRelLang)).Formula Unit :=
    ((Formula.iExs (Fin 3)
        (Relations.formula (L := Ordered.language (orLang oneRelLang oneRelLang))
          (LHom.sumInl.onRelation oneLeftRel) (fun j ↦ .var (.inr j)) ⊓
        Formula.iSup fun j : Fin 3 ↦ Term.equal (.var (.inr j)) (.var (.inl ()))) ⊔
      Formula.iExs Unit
        (Relations.formula₂ (L := Ordered.language (orLang oneRelLang oneRelLang))
          (LHom.sumInl.onRelation oneSepRel) (.var (.inl ())) (.var (.inr ())))) ⊓
      (Formula.iExs (Fin 3)
          (Relations.formula (L := Ordered.language (orLang oneRelLang oneRelLang))
            (LHom.sumInl.onRelation oneRightRel) (fun j ↦ .var (.inr j)) ⊓
          Formula.iSup fun j : Fin 3 ↦ Term.equal (.var (.inr j)) (.var (.inl ()))) ⊔
      Formula.iExs Unit
        (Relations.formula₂ (L := Ordered.language (orLang oneRelLang oneRelLang))
          (LHom.sumInl.onRelation oneSepRel) (.var (.inr ())) (.var (.inl ())))))
  have hreal : Formula.Realize (M := M) (FO.closeEx Unit body)
      (x ∘ (Empty.elim : Empty → Fin r × Fin k)) ↔ (FO.closeEx Unit body).Realize M := by
    unfold FirstOrder.Language.Sentence.Realize
    exact iff_of_eq (congrArg (Formula.Realize (M := M) (FO.closeEx Unit body))
      (funext fun e ↦ Empty.elim e))
  refine (hreal.trans (FO.realize_closeEx (M := M) Unit body)).trans ?_
  dsimp only [body]
  simp only [Formula.realize_inf, Formula.realize_sup, Formula.realize_iExs,
    Formula.realize_iSup, realize_ordRel, realize_ordRel₂, Formula.realize_equal,
    Term.realize_var]
  constructor
  · rintro ⟨f, hL, hR⟩
    refine ⟨f (), ?_, ?_⟩
    · rw [isLeftVert_iff]
      rcases hL with ⟨t, ht, j, hj⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨3, (), t, ht, j, hj⟩
      · exact Or.inr ⟨w (), hw⟩
    · rw [isRightVert_iff]
      rcases hR with ⟨t, ht, j, hj⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨3, (), t, ht, j, hj⟩
      · exact Or.inr ⟨w (), hw⟩
  · rintro ⟨u, hL, hR⟩
    refine ⟨fun _ ↦ u, ?_, ?_⟩
    · rw [isLeftVert_iff] at hL
      rcases hL with ⟨n, R, t, ht, j, hj⟩ | ⟨w, hw⟩
      · match n, R with | 3, () => exact Or.inl ⟨t, ht, j, hj⟩
      · exact Or.inr ⟨fun _ ↦ w, hw⟩
    · rw [isRightVert_iff] at hR
      rcases hR with ⟨n, R, t, ht, j, hj⟩ | ⟨w, hw⟩
      · match n, R with | 3, () => exact Or.inl ⟨t, ht, j, hj⟩
      · exact Or.inr ⟨fun _ ↦ w, hw⟩

/-- **Lemma 3.19 (`lem:intractable-or-NPC-reduce`)**: If each template `Aᵢ` has a finite
inclusion-wise minimal no-instance `Cᵢ` of size at least `3`, then
`CSP(OR_NPC[1_{R₁}, 1_{R₂}])` reduces to `CSP(OR_NPC[A₁, A₂])` by a first-order reduction (hence
a logspace and polynomial-time Karp reduction). -/
theorem lem_intractable_or_NPC_reduce {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂)
    (A₁ A₂ : Type)
    [L₁.Structure A₁] [L₂.Structure A₂]
    (C₁ C₂ : Type) [Fintype C₁] [Fintype C₂]
    [L₁.Structure C₁] [L₂.Structure C₂]
    (hmin₁ : IsMinimalNoInstance L₁ A₁ C₁) (hcard₁ : 3 ≤ Fintype.card C₁)
    (hmin₂ : IsMinimalNoInstance L₂ A₂ C₂) (hcard₂ : 3 ≤ Fintype.card C₂) :
    let _ : oneRelLang.Structure Unit := oneStruct
    let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    PolyTimeReducible encStructure encStructure
      ((cspOrderedQuery (orLang oneRelLang oneRelLang) (OrElem Unit Unit)).encodedLanguage
        (orVocabulary oneRelVocab oneRelVocab))
      ((cspOrderedQuery (orLang L₁ L₂) (OrElem A₁ A₂)).encodedLanguage (orVocabulary v₁ v₂)) := by
  let _ : oneRelLang.Structure Unit := oneStruct
  let _ : (orLang oneRelLang oneRelLang).Structure (OrElem Unit Unit) := orNPCStruct
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
  let _ : DecidableEq C₁ := Classical.decEq C₁
  let _ : DecidableEq C₂ := Classical.decEq C₂
  obtain ⟨part₁, hpart₁⟩ := exists_surjective_fin3 hcard₁
  obtain ⟨part₂, hpart₂⟩ := exists_surjective_fin3 hcard₂
  obtain ⟨hneA₁, hnoIso₁⟩ := minimal_no_instance_nonempty_and_no_isolated hmin₁ hcard₁
  obtain ⟨hneA₂, hnoIso₂⟩ := minimal_no_instance_nonempty_and_no_isolated hmin₂ hcard₂
  let Tag := (Bool × C₁) ⊕ (Bool × C₂)
  obtain ⟨d, code, hcode⟩ := exists_binary_code (T := Tag)
  let L0 := orLang oneRelLang oneRelLang
  let payEq {r : ℕ} (a b : Fin r) : (Ordered.language L0).Formula (Fin r × Fin (d + 3)) :=
    Formula.iInf fun j : Fin 3 ↦ Term.equal (.var (a, Fin.natAdd d j)) (.var (b, Fin.natAdd d j))
  let payZero {r : ℕ} (a : Fin r) : (Ordered.language L0).Formula (Fin r × Fin (d + 3)) :=
    Formula.iInf fun j : Fin 3 ↦ Term.equal (.var (a, Fin.natAdd d j)) (Ordered.zero L0)
  let I : FullTupleInterpretation L0 (orLang L₁ L₂) (d + 3) :=
    { rel := fun {r} R ↦
        match R with
        | .left R₁ =>
          match r with
          | 0 => isEmptyElim R₁
          | r' + 1 =>
            (Formula.iSup fun t : Fin (r' + 1) → C₁ ↦
              @ite _ (@RelMap L₁ C₁ _ (r' + 1) R₁ t) (Classical.propDecidable _)
                ((Formula.iInf fun i ↦ ordHasTag 3 (code (.inl (false, t i))) i) ⊓
                (Formula.iInf fun i ↦ payEq 0 i) ⊓
                Relations.formula (L := Ordered.language L0) (LHom.sumInl.onRelation oneLeftRel)
                  (fun j : Fin 3 ↦ .var (0, Fin.natAdd d j))) ⊥) ⊔
            (basicConflictFormula ⊓
              Formula.iSup fun t : Fin (r' + 1) → C₁ ↦
                @ite _ (@RelMap L₁ C₁ _ (r' + 1) R₁ t) (Classical.propDecidable _)
                  ((Formula.iInf fun i ↦ ordHasTag 3 (code (.inl (true, t i))) i) ⊓
                  (Formula.iInf fun i ↦ payZero i)) ⊥)
        | .right R₂ =>
          match r with
          | 0 => isEmptyElim R₂
          | r' + 1 =>
            (Formula.iSup fun t : Fin (r' + 1) → C₂ ↦
              @ite _ (@RelMap L₂ C₂ _ (r' + 1) R₂ t) (Classical.propDecidable _)
                ((Formula.iInf fun i ↦ ordHasTag 3 (code (.inr (false, t i))) i) ⊓
                (Formula.iInf fun i ↦ payEq 0 i) ⊓
                Relations.formula (L := Ordered.language L0) (LHom.sumInl.onRelation oneRightRel)
                  (fun j : Fin 3 ↦ .var (0, Fin.natAdd d j))) ⊥) ⊔
            (basicConflictFormula ⊓
              Formula.iSup fun t : Fin (r' + 1) → C₂ ↦
                @ite _ (@RelMap L₂ C₂ _ (r' + 1) R₂ t) (Classical.propDecidable _)
                  ((Formula.iInf fun i ↦ ordHasTag 3 (code (.inr (true, t i))) i) ⊓
                  (Formula.iInf fun i ↦ payZero i)) ⊥)
        | .sep =>
          (Formula.iSup fun c₁ : C₁ ↦ Formula.iSup fun c₂ : C₂ ↦
            ordHasTag 3 (code (.inl (false, c₁))) 0 ⊓
            ordHasTag 3 (code (.inr (false, c₂))) 1 ⊓
            Relations.formula (L := Ordered.language L0) (LHom.sumInl.onRelation oneLeftRel)
              (fun j : Fin 3 ↦ .var (0, Fin.natAdd d j)) ⊓
            Relations.formula (L := Ordered.language L0) (LHom.sumInl.onRelation oneRightRel)
              (fun j : Fin 3 ↦ .var (1, Fin.natAdd d j)) ⊓
            Relations.formula₂ (L := Ordered.language L0) (LHom.sumInl.onRelation oneSepRel)
              (.var (0, Fin.natAdd d (part₁ c₁))) (.var (1, Fin.natAdd d (part₂ c₂)))) ⊔
          (basicConflictFormula ⊓
            Formula.iSup fun c₁ : C₁ ↦ Formula.iSup fun c₂ : C₂ ↦
              ordHasTag 3 (code (.inl (true, c₁))) 0 ⊓
              ordHasTag 3 (code (.inr (true, c₂))) 1 ⊓
              payZero 0 ⊓ payZero 1) }
  have hRed : Ordered.Reduces (cspOrderedQuery L0 (OrElem Unit Unit))
      (cspOrderedQuery (orLang L₁ L₂) (OrElem A₁ A₂)) := by
    refine I.reduces (by omega : 0 < d + 3) fun M ↦ ?_
    rw [mem_cspOrderedQuery, mem_cspOrderedQuery]
    let _ := localTupleStruct I M
    rw [← inCSP_iff_of_equiv (localTupleEquiv I (by omega) M), inCSP_iff, inCSP_iff]
    let mkL (b : Bool) (c : C₁) (u : Fin 3 → M) : Fin (d + 3) → M :=
      mkTagged (code (.inl (b, c))) u
    let mkR (b : Bool) (c : C₂) (u : Fin 3 → M) : Fin (d + 3) → M :=
      mkTagged (code (.inr (b, c))) u
    have hpayZero : ∀ {r : ℕ} (a : Fin r) (x : Fin r × Fin (d + 3) → M),
        (payZero a).Realize x ↔ (fun j : Fin 3 ↦ x (a, Fin.natAdd d j)) = fun _ ↦ 0 := by
      intro r a x
      simp only [payZero, Formula.realize_iInf, Formula.realize_equal, Term.realize_var]
      constructor
      · intro h; funext j
        exact Fin.ext ((congrArg Fin.val (h j)).trans (Ordered.realize_zero_val x))
      · intro h j; rw [congrFun h j]; exact Fin.ext (Ordered.realize_zero_val x).symm
    constructor
    · rintro ⟨g⟩
      have hnoConf : ¬ ∃ u : M, IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u ∧
          IsRightVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u := by
        rintro ⟨u, hL, hR⟩
        have h1 : (∃ a, g u = .inl a) ∨ g u = .c1 := by
          rw [isLeftVert_iff] at hL
          rcases hL with ⟨n, R, t, ht, j, hj⟩ | ⟨w, hw⟩
          · match n, R with
            | 3, () =>
              rcases g.map_rel' oneLeftRel t ht with ⟨_, _, hF⟩ | hC | ⟨hAll, _, _⟩
              · exact False.elim hF
              · have hc := hC j; dsimp only [Function.comp_apply] at hc; rw [hj] at hc
                exact Or.inr hc
              · have ha := hAll j; dsimp only [Function.comp_apply] at ha; rw [hj] at ha
                exact ha.symm
          · rcases g.map_rel' .sep ![u, w] hw with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · rcases h1 with h1 | ⟨a, _, ha⟩
              · exact Or.inr h1
              · exact Or.inl ⟨a, ha⟩
        have h2 : (∃ a, g u = .inr a) ∨ g u = .c2 := by
          rw [isRightVert_iff] at hR
          rcases hR with ⟨n, R, t, ht, j, hj⟩ | ⟨w, hw⟩
          · match n, R with
            | 3, () =>
              rcases g.map_rel' oneRightRel t ht with ⟨_, _, hF⟩ | hC | ⟨hAll, _, _⟩
              · exact False.elim hF
              · have hc := hC j; dsimp only [Function.comp_apply] at hc; rw [hj] at hc
                exact Or.inr hc
              · have ha := hAll j; dsimp only [Function.comp_apply] at ha; rw [hj] at ha
                exact ha.symm
          · rcases g.map_rel' .sep ![w, u] hw with ⟨_, h2⟩ | ⟨_, h2⟩
            · rcases h2 with h2 | ⟨a, _, ha⟩
              · exact Or.inr h2
              · exact Or.inl ⟨a, ha⟩
            · exact Or.inl h2
        rcases h1 with ⟨_, h1⟩ | h1 <;> rcases h2 with ⟨_, h2⟩ | h2 <;>
          cases h1.symm.trans h2
      have hLhom : ∀ (u : Fin 3 → M),
          RelMap (M := M) oneLeftRel u →
          ∃ f : {c : C₁ // g (u (part₁ c)) ≠ .c1} → A₁,
            ∀ {r} (R₁ : L₁.Relations r) (t : Fin r → {c : C₁ // g (u (part₁ c)) ≠ .c1}),
              RelMap (M := C₁) R₁ (fun j ↦ (t j).1) → RelMap (M := A₁) R₁ (f ∘ t) := by
        intro u hu
        have hmiss : ∃ j : Fin 3, g (u j) = .c1 := by
          rcases g.map_rel' oneLeftRel u hu with ⟨_, _, hF⟩ | hC | ⟨_, _, ⟨j, hj⟩⟩
          · exact False.elim hF
          · exact ⟨0, hC 0⟩
          · exact ⟨j, hj⟩
        obtain ⟨j₀, hj₀⟩ := hmiss
        obtain ⟨c₀, hc₀⟩ := hpart₁ j₀
        have hne : ({c : C₁ | g (u (part₁ c)) ≠ .c1} : Set C₁) ≠ Set.univ := by
          intro h
          have : c₀ ∈ ({c : C₁ | g (u (part₁ c)) ≠ .c1} : Set C₁) := by rw [h]; trivial
          exact this (by rw [hc₀]; exact hj₀)
        let _ := inducedSubStruct (L := L₁) ({c : C₁ | g (u (part₁ c)) ≠ .c1} : Set C₁)
        obtain ⟨f⟩ := inCSP_iff.mp (hmin₁.2 _ hne)
        exact ⟨f, fun R₁ t ht ↦ f.map_rel' R₁ t ht⟩
      have hRhom : ∀ (u : Fin 3 → M),
          RelMap (M := M) oneRightRel u →
          ∃ f : {c : C₂ // g (u (part₂ c)) ≠ .c2} → A₂,
            ∀ {r} (R₂ : L₂.Relations r) (t : Fin r → {c : C₂ // g (u (part₂ c)) ≠ .c2}),
              RelMap (M := C₂) R₂ (fun j ↦ (t j).1) → RelMap (M := A₂) R₂ (f ∘ t) := by
        intro u hu
        have hmiss : ∃ j : Fin 3, g (u j) = .c2 := by
          rcases g.map_rel' oneRightRel u hu with ⟨_, _, hF⟩ | hC | ⟨_, _, ⟨j, hj⟩⟩
          · exact False.elim hF
          · exact ⟨0, hC 0⟩
          · exact ⟨j, hj⟩
        obtain ⟨j₀, hj₀⟩ := hmiss
        obtain ⟨c₀, hc₀⟩ := hpart₂ j₀
        have hne : ({c : C₂ | g (u (part₂ c)) ≠ .c2} : Set C₂) ≠ Set.univ := by
          intro h
          have : c₀ ∈ ({c : C₂ | g (u (part₂ c)) ≠ .c2} : Set C₂) := by rw [h]; trivial
          exact this (by rw [hc₀]; exact hj₀)
        let _ := inducedSubStruct (L := L₂) ({c : C₂ | g (u (part₂ c)) ≠ .c2} : Set C₂)
        obtain ⟨f⟩ := inCSP_iff.mp (hmin₂.2 _ hne)
        exact ⟨f, fun R₂ t ht ↦ f.map_rel' R₂ t ht⟩
      let _ : DecidablePred (fun x : Fin (d + 3) → M ↦
        ∃ c : C₁, HasBinTag (code (.inl (false, c))) x) := Classical.decPred _
      let _ : DecidablePred (fun x : Fin (d + 3) → M ↦
        ∃ c : C₂, HasBinTag (code (.inr (false, c))) x) := Classical.decPred _
      let _ : DecidablePred (fun u : Fin 3 → M ↦ RelMap (M := M) oneLeftRel u) :=
        Classical.decPred _
      let _ : DecidablePred (fun u : Fin 3 → M ↦ RelMap (M := M) oneRightRel u) :=
        Classical.decPred _
      let evalL (u : Fin 3 → M) (c : C₁) : OrElem A₁ A₂ :=
        if hu : RelMap (M := M) oneLeftRel u then
          if hc : g (u (part₁ c)) = .c1 then .c1
          else .inl ((hLhom u hu).choose ⟨c, hc⟩)
        else .c1
      let evalR (u : Fin 3 → M) (c : C₂) : OrElem A₁ A₂ :=
        if hu : RelMap (M := M) oneRightRel u then
          if hc : g (u (part₂ c)) = .c2 then .c2
          else .inr ((hRhom u hu).choose ⟨c, hc⟩)
        else .c2
      let h : (Fin (d + 3) → M) → OrElem A₁ A₂ := fun x ↦
        if hL : ∃ c : C₁, HasBinTag (code (.inl (false, c))) x then
          evalL (fun j ↦ x (Fin.natAdd d j)) hL.choose
        else if hR : ∃ c : C₂, HasBinTag (code (.inr (false, c))) x then
          evalR (fun j ↦ x (Fin.natAdd d j)) hR.choose
        else .c1
      have hhL : ∀ (c : C₁) (u : Fin 3 → M) (hu : RelMap (M := M) oneLeftRel u),
          h (mkL false c u) =
            if hc : g (u (part₁ c)) = .c1 then .c1
            else .inl ((hLhom u hu).choose ⟨c, hc⟩) := by
        intro c u hu
        have h1 : ∃ c', HasBinTag (code (.inl (false, c'))) (mkL false c u) :=
          ⟨c, (hasBinTag_mkTagged _ _ _).mpr rfl⟩
        have hc' : h1.choose = c := by
          have := hcode (hasBinTag_unique h1.choose_spec
            ((hasBinTag_mkTagged _ _ _).mpr rfl))
          exact (Prod.mk.inj (Sum.inl.inj this)).2
        have hu' : (fun j : Fin 3 ↦ mkL false c u (Fin.natAdd d j)) = u :=
          funext fun j ↦ mkTagged_payload _ _ j
        dsimp only [h]
        rw [dite_eq_left_of_eq_true (eq_true h1), hc', hu']
        exact dite_eq_left_of_eq_true (eq_true hu)
      have hhR : ∀ (c : C₂) (u : Fin 3 → M) (hu : RelMap (M := M) oneRightRel u),
          h (mkR false c u) =
            if hc : g (u (part₂ c)) = .c2 then .c2
            else .inr ((hRhom u hu).choose ⟨c, hc⟩) := by
        intro c u hu
        have h1 : ¬ ∃ c', HasBinTag (code (.inl (false, c'))) (mkR false c u) := by
          rintro ⟨c', hc'⟩
          have := hcode (hasBinTag_unique hc' ((hasBinTag_mkTagged _ _ _).mpr rfl))
          cases this
        have h2 : ∃ c', HasBinTag (code (.inr (false, c'))) (mkR false c u) :=
          ⟨c, (hasBinTag_mkTagged _ _ _).mpr rfl⟩
        have hc' : h2.choose = c := by
          have := hcode (hasBinTag_unique h2.choose_spec
            ((hasBinTag_mkTagged _ _ _).mpr rfl))
          exact (Prod.mk.inj (Sum.inr.inj this)).2
        have hu' : (fun j : Fin 3 ↦ mkR false c u (Fin.natAdd d j)) = u :=
          funext fun j ↦ mkTagged_payload _ _ j
        dsimp only [h]
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), hc', hu']
        exact dite_eq_left_of_eq_true (eq_true hu)
      refine ⟨{ toFun := h, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
      intro r R ts hts
      cases R with
      | left R₁ =>
        cases r with
        | zero => exact isEmptyElim R₁
        | succ r' =>
          change (I.rel (.left R₁)).Realize (fun p ↦ ts p.1 p.2) at hts
          simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
            Formula.realize_iSup] at hts
          rcases hts with ⟨t, ht⟩ | ⟨hconf, _⟩
          · by_cases hR₁ : @RelMap L₁ C₁ _ (r' + 1) R₁ t
            · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd hR₁ h)] at ht
              simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag,
                Formula.realize_equal, Term.realize_var, realize_ordRel, payEq] at ht
              rcases ht with ⟨⟨hmt, hpeq⟩, hu⟩
              let u : Fin 3 → M := fun j ↦ ts 0 (Fin.natAdd d j)
              have hts_eq : ∀ i, ts i = mkL false (t i) u := fun i ↦
                (eq_mkTagged_of_hasBinTag (hmt i)).trans
                  (by congr 1; funext j; exact (hpeq i j).symm)
              by_cases hex : ∃ i, g (u (part₁ (t i))) = .c1
              · by_cases hall : ∀ i, g (u (part₁ (t i))) = .c1
                · right; left; intro i
                  dsimp only [Function.comp_apply]
                  rw [hts_eq i, hhL _ u hu, dite_eq_left_of_eq_true (eq_true (hall i))]
                · push Not at hall
                  obtain ⟨i₁, hi₁⟩ := hall
                  obtain ⟨i₀, hi₀⟩ := hex
                  right; right
                  refine ⟨fun i ↦ ?_,
                    ⟨i₁, (hLhom u hu).choose ⟨t i₁, hi₁⟩, trivial, ?_⟩, ⟨i₀, ?_⟩⟩
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i, hhL _ u hu]; split_ifs <;> simp
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i₁, hhL _ u hu, dite_eq_right_of_eq_false (eq_false hi₁)]
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i₀, hhL _ u hu, dite_eq_left_of_eq_true (eq_true hi₀)]
              · push Not at hex
                left
                refine ⟨fun i ↦ (hLhom u hu).choose ⟨t i, hex i⟩, ?_,
                  (hLhom u hu).choose_spec R₁ (fun i ↦ ⟨t i, hex i⟩) hR₁⟩
                funext i
                change h (ts i) = _
                rw [hts_eq i, hhL _ u hu, dite_eq_right_of_eq_false (eq_false (hex i))]
                rfl
            · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd h hR₁)] at ht
              exact False.elim ht
          · exact False.elim (hnoConf hconf)
      | right R₂ =>
        cases r with
        | zero => exact isEmptyElim R₂
        | succ r' =>
          change (I.rel (.right R₂)).Realize (fun p ↦ ts p.1 p.2) at hts
          simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
            Formula.realize_iSup] at hts
          rcases hts with ⟨t, ht⟩ | ⟨hconf, _⟩
          · by_cases hR₂ : @RelMap L₂ C₂ _ (r' + 1) R₂ t
            · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd hR₂ h)] at ht
              simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag,
                Formula.realize_equal, Term.realize_var, realize_ordRel, payEq] at ht
              rcases ht with ⟨⟨hmt, hpeq⟩, hu⟩
              let u : Fin 3 → M := fun j ↦ ts 0 (Fin.natAdd d j)
              have hts_eq : ∀ i, ts i = mkR false (t i) u := fun i ↦
                (eq_mkTagged_of_hasBinTag (hmt i)).trans
                  (by congr 1; funext j; exact (hpeq i j).symm)
              by_cases hex : ∃ i, g (u (part₂ (t i))) = .c2
              · by_cases hall : ∀ i, g (u (part₂ (t i))) = .c2
                · right; left; intro i
                  dsimp only [Function.comp_apply]
                  rw [hts_eq i, hhR _ u hu, dite_eq_left_of_eq_true (eq_true (hall i))]
                · push Not at hall
                  obtain ⟨i₁, hi₁⟩ := hall
                  obtain ⟨i₀, hi₀⟩ := hex
                  right; right
                  refine ⟨fun i ↦ ?_,
                    ⟨i₁, (hRhom u hu).choose ⟨t i₁, hi₁⟩, trivial, ?_⟩, ⟨i₀, ?_⟩⟩
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i, hhR _ u hu]; split_ifs <;> simp
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i₁, hhR _ u hu, dite_eq_right_of_eq_false (eq_false hi₁)]
                  · dsimp only [Function.comp_apply]
                    rw [hts_eq i₀, hhR _ u hu, dite_eq_left_of_eq_true (eq_true hi₀)]
              · push Not at hex
                left
                refine ⟨fun i ↦ (hRhom u hu).choose ⟨t i, hex i⟩, ?_,
                  (hRhom u hu).choose_spec R₂ (fun i ↦ ⟨t i, hex i⟩) hR₂⟩
                funext i
                change h (ts i) = _
                rw [hts_eq i, hhR _ u hu, dite_eq_right_of_eq_false (eq_false (hex i))]
                rfl
            · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd h hR₂)] at ht
              exact False.elim ht
          · exact False.elim (hnoConf hconf)
      | sep =>
        change (I.rel .sep).Realize (fun p ↦ ts p.1 p.2) at hts
        simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
          Formula.realize_iSup, realize_ordHasTag, realize_ordRel, realize_ordRel₂,
          Term.realize_var] at hts
        rcases hts with ⟨c₁, c₂, ⟨⟨⟨⟨hm0, hm1⟩, hu1⟩, hu2⟩, hsep⟩⟩ | ⟨hconf, _⟩
        · let u₁ : Fin 3 → M := fun j ↦ ts 0 (Fin.natAdd d j)
          let u₂ : Fin 3 → M := fun j ↦ ts 1 (Fin.natAdd d j)
          have hts0 : ts 0 = mkL false c₁ u₁ := eq_mkTagged_of_hasBinTag hm0
          have hts1 : ts 1 = mkR false c₂ u₂ := eq_mkTagged_of_hasBinTag hm1
          have hgsep := g.map_rel' .sep ![u₁ (part₁ c₁), u₂ (part₂ c₂)] hsep
          change ((∃ a₁, h (ts 0) = .inl a₁) ∧
              (h (ts 1) = .c2 ∨ ∃ a₂ ∈ Set.univ, h (ts 1) = .inr a₂)) ∨
            ((h (ts 0) = .c1 ∨ ∃ a₁ ∈ Set.univ, h (ts 0) = .inl a₁) ∧
              (∃ a₂, h (ts 1) = .inr a₂))
          rw [hts0, hts1, hhL c₁ u₁ hu1, hhR c₂ u₂ hu2]
          rcases hgsep with ⟨⟨_, h1⟩, _⟩ | ⟨_, ⟨_, h2⟩⟩
          · have h1' : g (u₁ (part₁ c₁)) ≠ .c1 := by
              change g (u₁ (part₁ c₁)) = .inl () at h1; rw [h1]; intro h'; cases h'
            left
            refine ⟨⟨_, dite_eq_right_of_eq_false (eq_false h1')⟩, ?_⟩
            split_ifs <;> simp
          · have h2' : g (u₂ (part₂ c₂)) ≠ .c2 := by
              change g (u₂ (part₂ c₂)) = .inr () at h2; rw [h2]; intro h'; cases h'
            right
            refine ⟨?_, ⟨_, dite_eq_right_of_eq_false (eq_false h2')⟩⟩
            split_ifs <;> simp
        · exact False.elim (hnoConf hconf)
    · rintro ⟨g⟩
      have hcopy_L : ∀ (b : Bool) (u : Fin 3 → M),
          (∀ {r} (R₁ : L₁.Relations r) (t : Fin r → C₁),
            RelMap (M := C₁) R₁ t →
              RelMap (L := orLang L₁ L₂) (OrRel.left R₁) (fun i ↦ mkL b (t i) u)) →
          ∃ c : C₁, g (mkL b c u) = .c1 := by
        intro b u hrel
        have hall : ∀ c : C₁, (∃ a₁ : A₁, g (mkL b c u) = .inl a₁) ∨ g (mkL b c u) = .c1 := by
          intro c
          obtain ⟨r, R₁, t, ht, j, hj⟩ := hnoIso₁ c
          rcases g.map_rel' (.left R₁) (fun i ↦ mkL b (t i) u) (hrel R₁ t ht) with
            ⟨a, ha, _⟩ | hC | ⟨hAll, _, _⟩
          · left; refine ⟨a j, ?_⟩
            have h1 := congrFun ha j; dsimp only [Function.comp_apply] at h1; rwa [hj] at h1
          · right; have h1 := hC j; dsimp only [Function.comp_apply] at h1; rwa [hj] at h1
          · have h1 := hAll j; dsimp only [Function.comp_apply] at h1; rw [hj] at h1; exact h1.symm
        by_contra hno
        push Not at hno
        have hinl : ∀ c : C₁, ∃ a₁ : A₁, g (mkL b c u) = .inl a₁ := fun c ↦
          (hall c).resolve_right (hno c)
        choose f hf using hinl
        apply hmin₁.1
        rw [inCSP_iff]
        refine ⟨{ toFun := f, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
        intro r R₁ t ht
        rcases g.map_rel' (.left R₁) (fun i ↦ mkL b (t i) u) (hrel R₁ t ht) with
          ⟨a, ha, hRa⟩ | hC | ⟨_, _, ⟨j, hj⟩⟩
        · have hfa : f ∘ t = a := funext fun i ↦ by
            have h1 := (hf (t i)).symm.trans (congrFun ha i)
            exact OrElem.inl.inj h1
          rwa [hfa]
        · cases r with
          | zero => exact isEmptyElim R₁
          | succ _ => exact False.elim (hno (t 0) (hC 0))
        · exact False.elim (hno (t j) hj)
      have hcopy_R : ∀ (b : Bool) (u : Fin 3 → M),
          (∀ {r} (R₂ : L₂.Relations r) (t : Fin r → C₂),
            RelMap (M := C₂) R₂ t →
              RelMap (L := orLang L₁ L₂) (OrRel.right R₂) (fun i ↦ mkR b (t i) u)) →
          ∃ c : C₂, g (mkR b c u) = .c2 := by
        intro b u hrel
        have hall : ∀ c : C₂, (∃ a₂ : A₂, g (mkR b c u) = .inr a₂) ∨ g (mkR b c u) = .c2 := by
          intro c
          obtain ⟨r, R₂, t, ht, j, hj⟩ := hnoIso₂ c
          rcases g.map_rel' (.right R₂) (fun i ↦ mkR b (t i) u) (hrel R₂ t ht) with
            ⟨a, ha, _⟩ | hC | ⟨hAll, _, _⟩
          · left; refine ⟨a j, ?_⟩
            have h1 := congrFun ha j; dsimp only [Function.comp_apply] at h1; rwa [hj] at h1
          · right; have h1 := hC j; dsimp only [Function.comp_apply] at h1; rwa [hj] at h1
          · have h1 := hAll j; dsimp only [Function.comp_apply] at h1; rw [hj] at h1; exact h1.symm
        by_contra hno
        push Not at hno
        have hinr : ∀ c : C₂, ∃ a₂ : A₂, g (mkR b c u) = .inr a₂ := fun c ↦
          (hall c).resolve_right (hno c)
        choose f hf using hinr
        apply hmin₂.1
        rw [inCSP_iff]
        refine ⟨{ toFun := f, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
        intro r R₂ t ht
        rcases g.map_rel' (.right R₂) (fun i ↦ mkR b (t i) u) (hrel R₂ t ht) with
          ⟨a, ha, hRa⟩ | hC | ⟨_, _, ⟨j, hj⟩⟩
        · have hfa : f ∘ t = a := funext fun i ↦ by
            have h1 := (hf (t i)).symm.trans (congrFun ha i)
            exact OrElem.inr.inj h1
          rwa [hfa]
        · cases r with
          | zero => exact isEmptyElim R₂
          | succ _ => exact False.elim (hno (t 0) (hC 0))
        · exact False.elim (hno (t j) hj)
      have hnoConf : ¬ ∃ u : M, IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u ∧
          IsRightVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u := by
        intro hconf
        obtain ⟨c₁, hc₁⟩ := hcopy_L true (fun _ ↦ 0) fun {r} R₁ t ht ↦ by
          cases r with
          | zero => exact isEmptyElim R₁
          | succ r' =>
            change (I.rel (.left R₁)).Realize _
            simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
              Formula.realize_iSup]
            right
            refine ⟨hconf, t, ?_⟩
            rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd ht h)]
            simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag, hpayZero]
            exact ⟨fun i ↦ by simpa [mkL] using (hasBinTag_mkTagged _ _ _).mpr rfl,
              fun _ ↦ funext fun _ ↦ mkTagged_payload _ _ _⟩
        obtain ⟨c₂, hc₂⟩ := hcopy_R true (fun _ ↦ 0) fun {r} R₂ t ht ↦ by
          cases r with
          | zero => exact isEmptyElim R₂
          | succ r' =>
            change (I.rel (.right R₂)).Realize _
            simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
              Formula.realize_iSup]
            right
            refine ⟨hconf, t, ?_⟩
            rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr (fun h ↦ absurd ht h)]
            simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag, hpayZero]
            exact ⟨fun i ↦ by simpa [mkR] using (hasBinTag_mkTagged _ _ _).mpr rfl,
              fun _ ↦ funext fun _ ↦ mkTagged_payload _ _ _⟩
        have hsep : RelMap (L := orLang L₁ L₂) OrRel.sep
            ![mkL true c₁ (fun _ ↦ 0), mkR true c₂ (fun _ ↦ 0)] := by
          change (I.rel .sep).Realize _
          simp only [I, Formula.realize_sup, Formula.realize_inf, realize_basicConflictFormula,
            Formula.realize_iSup, realize_ordHasTag, hpayZero]
          right
          refine ⟨hconf, c₁, c₂, ⟨⟨⟨by simpa [mkL] using (hasBinTag_mkTagged _ _ _).mpr rfl,
            by simpa [mkR] using (hasBinTag_mkTagged _ _ _).mpr rfl⟩,
            funext fun _ ↦ mkTagged_payload _ _ _⟩, funext fun _ ↦ mkTagged_payload _ _ _⟩⟩
        rcases g.map_rel' .sep ![mkL true c₁ (fun _ ↦ 0), mkR true c₂ (fun _ ↦ 0)] hsep with
          ⟨⟨_, h1⟩, _⟩ | ⟨_, ⟨_, h2⟩⟩
        · change g (mkL true c₁ (fun _ ↦ 0)) = .inl _ at h1; rw [hc₁] at h1; cases h1
        · change g (mkR true c₂ (fun _ ↦ 0)) = .inr _ at h2; rw [hc₂] at h2; cases h2
      let _ : DecidablePred (IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M) :=
        Classical.decPred _
      let _ : DecidablePred (fun u : M ↦ ∃ (w : Fin 3 → M) (c : C₁),
          RelMap (M := M) oneLeftRel w ∧ w (part₁ c) = u ∧ g (mkL false c w) = .c1) :=
        Classical.decPred _
      let _ : DecidablePred (fun u : M ↦ ∃ (w : Fin 3 → M) (c : C₂),
          RelMap (M := M) oneRightRel w ∧ w (part₂ c) = u ∧ g (mkR false c w) = .c2) :=
        Classical.decPred _
      let h : M → OrElem Unit Unit := fun u ↦
        if IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M u then
          if ∃ (w : Fin 3 → M) (c : C₁),
              RelMap (M := M) oneLeftRel w ∧ w (part₁ c) = u ∧ g (mkL false c w) = .c1
          then .c1 else .inl ()
        else
          if ∃ (w : Fin 3 → M) (c : C₂),
              RelMap (M := M) oneRightRel w ∧ w (part₂ c) = u ∧ g (mkR false c w) = .c2
          then .c2 else .inr ()
      refine ⟨{ toFun := h, map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := ?_ }⟩
      intro r R u hu
      cases R with
      | left R₁ =>
        match r, R₁ with
        | 3, () =>
          obtain ⟨c, hc⟩ := hcopy_L false u fun {r'} R₁' t ht ↦ by
            cases r' with
            | zero => exact isEmptyElim R₁'
            | succ r'' =>
              change (I.rel (.left R₁')).Realize _
              simp only [I, Formula.realize_sup, Formula.realize_iSup]
              left
              refine ⟨t, ?_⟩
              rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd ht h)]
              simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag, payEq,
                Formula.realize_equal, Term.realize_var, realize_ordRel]
              have hu' : RelMap (M := M) oneLeftRel u := hu
              exact ⟨⟨fun i ↦ by simpa [mkL] using (hasBinTag_mkTagged _ _ _).mpr rfl,
                fun _ _ ↦ by simp [mkL, mkTagged_payload]⟩,
                by simpa [mkL, mkTagged_payload] using hu'⟩
          have hL : ∀ j : Fin 3, IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M (u j) :=
            fun j ↦ (isLeftVert_iff (L₁ := oneRelLang) (L₂ := oneRelLang) M (u j)).mpr
              (Or.inl ⟨3, oneRelSym, u, hu, j, rfl⟩)
          have hc1 : h (u (part₁ c)) = .c1 := by
            simp only [h, hL (part₁ c), ↓reduceIte]
            exact ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨u, c, hu, rfl, hc⟩ hn)
          by_cases hall : ∀ j, h (u j) = .c1
          · right; left; exact hall
          · push Not at hall
            obtain ⟨j₁, hj₁⟩ := hall
            have hj1_inl : h (u j₁) = .inl () := by
              simp only [h, hL j₁, ↓reduceIte] at hj₁ ⊢
              split_ifs at hj₁ ⊢
              · exact False.elim (hj₁ rfl)
              · rfl
            right; right
            refine ⟨fun j ↦ ?_, ⟨j₁, (), trivial, hj1_inl⟩, ⟨part₁ c, hc1⟩⟩
            change h (u j) = .c1 ∨ ∃ _, h (u j) = .inl _
            simp only [h, hL j, ↓reduceIte]
            split_ifs <;> simp
      | right R₂ =>
        match r, R₂ with
        | 3, () =>
          obtain ⟨c, hc⟩ := hcopy_R false u fun {r'} R₂' t ht ↦ by
            cases r' with
            | zero => exact isEmptyElim R₂'
            | succ r'' =>
              change (I.rel (.right R₂')).Realize _
              simp only [I, Formula.realize_sup, Formula.realize_iSup]
              left
              refine ⟨t, ?_⟩
              rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
                (fun h ↦ absurd ht h)]
              simp only [Formula.realize_inf, Formula.realize_iInf, realize_ordHasTag, payEq,
                Formula.realize_equal, Term.realize_var, realize_ordRel]
              have hu' : RelMap (M := M) oneRightRel u := hu
              exact ⟨⟨fun i ↦ by simpa [mkR] using (hasBinTag_mkTagged _ _ _).mpr rfl,
                fun _ _ ↦ by simp [mkR, mkTagged_payload]⟩,
                by simpa [mkR, mkTagged_payload] using hu'⟩
          have hnL : ∀ j : Fin 3, ¬ IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M (u j) :=
            fun j hLj ↦ hnoConf ⟨u j, hLj,
              (isRightVert_iff (L₁ := oneRelLang) (L₂ := oneRelLang) M (u j)).mpr
                (Or.inl ⟨3, oneRelSym, u, hu, j, rfl⟩)⟩
          have hc2 : h (u (part₂ c)) = .c2 := by
            simp only [h, hnL (part₂ c), ↓reduceIte]
            exact ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨u, c, hu, rfl, hc⟩ hn)
          by_cases hall : ∀ j, h (u j) = .c2
          · right; left; exact hall
          · push Not at hall
            obtain ⟨j₁, hj₁⟩ := hall
            have hj1_inr : h (u j₁) = .inr () := by
              simp only [h, hnL j₁, ↓reduceIte] at hj₁ ⊢
              split_ifs at hj₁ ⊢
              · exact False.elim (hj₁ rfl)
              · rfl
            right; right
            refine ⟨fun j ↦ ?_, ⟨j₁, (), trivial, hj1_inr⟩, ⟨part₂ c, hc2⟩⟩
            change h (u j) = .c2 ∨ ∃ _, h (u j) = .inr _
            simp only [h, hnL j, ↓reduceIte]
            split_ifs <;> simp
      | sep =>
        have hpair : ![u 0, u 1] = u := by funext i; fin_cases i <;> rfl
        have hL0 : IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M (u 0) :=
          (isLeftVert_iff (L₁ := oneRelLang) (L₂ := oneRelLang) M (u 0)).mpr
            (Or.inr ⟨u 1, hpair.symm ▸ hu⟩)
        have hR1 : IsRightVert (L₁ := oneRelLang) (L₂ := oneRelLang) M (u 1) :=
          (isRightVert_iff (L₁ := oneRelLang) (L₂ := oneRelLang) M (u 1)).mpr
            (Or.inr ⟨u 0, hpair.symm ▸ hu⟩)
        have hnL1 : ¬ IsLeftVert (L₁ := oneRelLang) (L₂ := oneRelLang) M (u 1) :=
          fun h ↦ hnoConf ⟨u 1, h, hR1⟩
        have hnotBoth : ¬ ((∃ (w₁ : Fin 3 → M) (c₁ : C₁),
            RelMap (M := M) oneLeftRel w₁ ∧ w₁ (part₁ c₁) = u 0 ∧ g (mkL false c₁ w₁) = .c1) ∧
            (∃ (w₂ : Fin 3 → M) (c₂ : C₂),
            RelMap (M := M) oneRightRel w₂ ∧ w₂ (part₂ c₂) = u 1 ∧
              g (mkR false c₂ w₂) = .c2)) := by
          rintro ⟨⟨w₁, c₁, hw₁, heq₁, hc₁⟩, ⟨w₂, c₂, hw₂, heq₂, hc₂⟩⟩
          have hsep : RelMap (L := orLang L₁ L₂) OrRel.sep ![mkL false c₁ w₁, mkR false c₂ w₂] := by
            change (I.rel .sep).Realize _
            simp only [I, Formula.realize_sup, Formula.realize_iSup, Formula.realize_inf,
              realize_ordHasTag, realize_ordRel, realize_ordRel₂, Term.realize_var]
            left
            refine ⟨c₁, c₂, ⟨⟨⟨⟨by simpa [mkL] using (hasBinTag_mkTagged _ _ _).mpr rfl,
              by simpa [mkR] using (hasBinTag_mkTagged _ _ _).mpr rfl⟩,
              by simpa [mkL, mkTagged_payload] using hw₁⟩,
              by simpa [mkR, mkTagged_payload] using hw₂⟩, ?_⟩⟩
            have h0 : mkL false c₁ w₁ (Fin.natAdd d (part₁ c₁)) = u 0 := by
              dsimp only [mkL]; rw [mkTagged_payload]; exact heq₁
            have h1 : mkR false c₂ w₂ (Fin.natAdd d (part₂ c₂)) = u 1 := by
              dsimp only [mkR]; rw [mkTagged_payload]; exact heq₂
            have hpair : ![u 0, u 1] = u := by funext i; fin_cases i <;> rfl
            change RelMap (M := M) oneSepRel
              ![mkL false c₁ w₁ (Fin.natAdd d (part₁ c₁)),
                mkR false c₂ w₂ (Fin.natAdd d (part₂ c₂))]
            rw [h0, h1, hpair]; exact hu
          rcases g.map_rel' .sep ![mkL false c₁ w₁, mkR false c₂ w₂] hsep with
            ⟨⟨_, h1⟩, _⟩ | ⟨_, ⟨_, h2⟩⟩
          · change g (mkL false c₁ w₁) = .inl _ at h1; rw [hc₁] at h1; cases h1
          · change g (mkR false c₂ w₂) = .inr _ at h2; rw [hc₂] at h2; cases h2
        change ((∃ a₁, h (u 0) = .inl a₁) ∧ (h (u 1) = .c2 ∨ ∃ a₂ ∈ Set.univ, h (u 1) = .inr a₂)) ∨
          ((h (u 0) = .c1 ∨ ∃ a₁ ∈ Set.univ, h (u 0) = .inl a₁) ∧ (∃ a₂, h (u 1) = .inr a₂))
        by_cases h1 : ∃ (w₁ : Fin 3 → M) (c₁ : C₁),
            RelMap (M := M) oneLeftRel w₁ ∧ w₁ (part₁ c₁) = u 0 ∧ g (mkL false c₁ w₁) = .c1
        · have h2 : ¬ ∃ (w₂ : Fin 3 → M) (c₂ : C₂),
              RelMap (M := M) oneRightRel w₂ ∧ w₂ (part₂ c₂) = u 1 ∧
                g (mkR false c₂ w₂) = .c2 := fun h2 ↦ hnotBoth ⟨h1, h2⟩
          right
          refine ⟨Or.inl ?_, ⟨(), ?_⟩⟩
          · dsimp only [h]
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL0 hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
          · dsimp only [h]
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnL1),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
        · left
          refine ⟨⟨(), ?_⟩, ?_⟩
          · dsimp only [h]
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL0 hn),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]
          · simp only [h, hnL1, ↓reduceIte]
            split_ifs <;> simp
  exact (hRed.logSpaceReducible (orVocabulary oneRelVocab oneRelVocab)
    (orVocabulary v₁ v₂)).polyTimeReducible

/-- Combined `NP`-completeness of `CSP(OR_NPC[A₁, A₂])` (Lemmas 3.18 and 3.19). -/
theorem cor_intractable_or_NPC_complete {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    (v₁ : Vocabulary L₁) (v₂ : Vocabulary L₂)
    (A₁ A₂ : Type) [Finite A₁] [Finite A₂]
    [L₁.Structure A₁] [L₂.Structure A₂]
    (C₁ C₂ : Type) [Fintype C₁] [Fintype C₂]
    [L₁.Structure C₁] [L₂.Structure C₂]
    (hmin₁ : IsMinimalNoInstance L₁ A₁ C₁) (hcard₁ : 3 ≤ Fintype.card C₁)
    (hmin₂ : IsMinimalNoInstance L₂ A₂ C₂) (hcard₂ : 3 ≤ Fintype.card C₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
    NPComplete encStructure
      ((cspOrderedQuery (orLang L₁ L₂) (OrElem A₁ A₂)).encodedLanguage (orVocabulary v₁ v₂)) := by
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orNPCStruct
  let _ : Fintype A₁ := Fintype.ofFinite A₁
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  refine ⟨cspOrderedQuery_mem_NP _ _, ?_⟩
  exact lem_intractable_or_NPC_basic.2.trans
    (lem_intractable_or_NPC_reduce v₁ v₂ A₁ A₂ C₁ C₂ hmin₁ hcard₁ hmin₂ hcard₂)

end Papers.arxiv_2407_09097
