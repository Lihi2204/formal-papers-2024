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
public import Papers.arxiv_2408_13840.RandomGraphCore
public import CslibFrontier.Computability.Complexity.Classes.NP
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Prenex
import Papers.arxiv_2408_13840.SymmetryTools
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Random Graph: NP and coNP Membership Lemma (`main.tex:483-485`)

Formalizes the polynomial-time verifier for guarded strategies (`∀^N`, `∀^E`, `∃^E`) on
first-order reducts of the Random Graph `(ℕ; E)`:

## Main results

* `Papers.arxiv_2408_13840.mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal`:
  unified NP membership when `∀^N` (`bTarget = false`) or `∀^E` (`bTarget = true`) is optimal.
* `Papers.arxiv_2408_13840.mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal` and
  `mem_NP_MC_of_isFOReductOfRandomGraph_allEOptimal`: **Random Graph NP Lemma**
  (`main.tex:483-485`).
* `Papers.arxiv_2408_13840.mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal`:
  **Random Graph coNP Lemma** (`main.tex:483-485`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

section RandomGraphNP

private def isSimpleGraphBool {a : ℕ} (g : Fin a → Fin a → Bool) : Prop :=
  (∀ i, g i i = false) ∧ (∀ i j, g i j = g j i)

private def validRadoWitness (bTarget : Bool) (kinds : List Bool)
    (w : List ℕ × List (List Bool)) : Bool :=
  let c := w.1
  let adj := w.2
  let ki := kinds.zipIdx
  decide (c.length = kinds.length) &&
  decide (adj.length = kinds.length) &&
  adj.all (fun row => decide (row.length = kinds.length)) &&
  ki.all fun p =>
    !((adj.getD p.2 []).getD p.2 false) &&
    ki.all (fun q =>
      ((adj.getD p.2 []).getD q.2 false == (adj.getD q.2 []).getD p.2 false) &&
      (if decide (c.getD p.2 0 = c.getD q.2 0) then
        !((adj.getD p.2 []).getD q.2 false) &&
        ki.all (fun r =>
          (adj.getD p.2 []).getD r.2 false == (adj.getD q.2 []).getD r.2 false)
      else true)) &&
    (if p.1 then true else
      (ki.take p.2).all fun q =>
        !(decide (c.getD p.2 0 = c.getD q.2 0)) &&
        ((adj.getD p.2 []).getD q.2 false == bTarget))

private noncomputable def evalAtomRadoAtIdx {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℕ] (idx : Fin v.count) (w : List ℕ × List (List Bool)) (args : List ℕ) : Bool :=
  let a := (v.symbol idx).1
  (Finset.univ : Finset ((Fin a → Fin a) × (Fin a → Fin a → Bool))).toList.any fun tg =>
    @decide (isSimpleGraphBool tg.2 ∧
      ∃ emb : Fin a → ℕ, Function.Injective emb ∧
        (∀ u v', TauCeti.radoGraph.Adj (emb u) (emb v') ↔ tg.2 u v' = true) ∧
        Structure.RelMap (v.symbol idx).2 (emb ∘ tg.1)) (Classical.propDecidable _) &&
    (List.finRange a).all fun i =>
      (List.finRange a).all fun j =>
        (decide (w.1.getD (args.getD i.1 0) 0 = w.1.getD (args.getD j.1 0) 0) ==
          decide (tg.1 i = tg.1 j)) &&
        ((w.2.getD (args.getD i.1 0) []).getD (args.getD j.1 0) false ==
          tg.2 (tg.1 i) (tg.1 j))

private noncomputable def evalAtomRado {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℕ]
    (w : List ℕ × List (List Bool)) (relIdx : ℕ) (args : List ℕ) : Bool :=
  (List.finRange v.count).foldr
    (fun idx acc => if decide (relIdx = idx.1) then evalAtomRadoAtIdx v idx w args else acc)
    false

private theorem evalAtomRado_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) (q : ℕ) (w : List ℕ × List (List Bool)) (ρ : ℕ → ℕ)
    (hmatch : ∀ i < q, ∀ j < q,
      (ρ i = ρ j ↔ w.1.getD i 0 = w.1.getD j 0) ∧
      (TauCeti.radoGraph.Adj (ρ i) (ρ j) ↔ (w.2.getD i []).getD j false = true)) :
    ∀ {k : ℕ} (r : L.Relations k) (args : Fin k → ℕ), (∀ i, args i < q) →
      (evalAtomRado v w (v.index ⟨k, r⟩) (List.ofFn args) = true ↔
        Structure.RelMap r (fun i => ρ (args i))) := by
  classical
  intro k r args hlt
  let idx₀ : Fin v.count := ⟨v.index ⟨k, r⟩, v.index_lt ⟨k, r⟩⟩
  have hfold : ∀ (l : List (Fin v.count)),
      l.Nodup → idx₀ ∈ l →
      l.foldr
        (fun idx acc =>
          if decide (idx₀.1 = idx.1) then evalAtomRadoAtIdx v idx w (List.ofFn args) else acc)
        false = evalAtomRadoAtIdx v idx₀ w (List.ofFn args) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons idx l ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hmem
      simp only [List.foldr_cons]
      rcases hmem with rfl | hmem
      · simp
      · have hne : idx₀.1 ≠ idx.1 := fun h => hnd.1 (Fin.ext h ▸ hmem)
        have hdec : decide (idx₀.1 = idx.1) = false := decide_eq_false hne
        rw [hdec, ite_eq_right Bool.false_ne_true]
        exact ih hnd.2 hmem
  have hred : evalAtomRado v w (v.index ⟨k, r⟩) (List.ofFn args) =
      evalAtomRadoAtIdx v idx₀ w (List.ofFn args) :=
    hfold (List.finRange v.count) (List.nodup_finRange _) (List.mem_finRange idx₀)
  rw [hred]
  have hsym : v.symbol idx₀ = ⟨k, r⟩ := by simp [idx₀, Vocabulary.index]
  have hcast : ∀ (s : Σ n, L.Relations n) (hs : v.symbol idx₀ = s) (args' : Fin s.1 → ℕ)
      (_ : ∀ i, args' i < q),
      evalAtomRadoAtIdx v idx₀ w (List.ofFn args') = true ↔
        Structure.RelMap s.2 (fun i => ρ (args' i)) := by
    rintro s hs
    cases hs
    intro args' hlt'
    unfold evalAtomRadoAtIdx
    simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
    have hget : ∀ i : Fin (v.symbol idx₀).1, (List.ofFn args').getD i.1 0 = args' i := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
      simp
    simp_rw [hget]
    constructor
    · rintro ⟨⟨t, g⟩, ⟨_, emb, hemb_inj, hemb_adj, hrel⟩, hpat⟩
      have heq_tup : ∀ i j : Fin (v.symbol idx₀).1,
          emb (t i) = emb (t j) ↔ ρ (args' i) = ρ (args' j) := fun i j => by
        rw [hemb_inj.eq_iff, (hmatch _ (hlt' i) _ (hlt' j)).1]
        exact (decide_eq_decide.mp (hpat i j).1).symm
      have hadj_tup : ∀ i j : Fin (v.symbol idx₀).1,
          TauCeti.radoGraph.Adj (emb (t i)) (emb (t j)) ↔
            TauCeti.radoGraph.Adj (ρ (args' i)) (ρ (args' j)) := fun i j => by
        rw [hemb_adj, (hmatch _ (hlt' i) _ (hlt' j)).2, (hpat i j).2]
      obtain ⟨σ, hσ⟩ := exists_radoGraph_iso_map_tuple (emb ∘ t) (fun i => ρ (args' i))
        heq_tup hadj_tup
      have hcomp : (fun i => ρ (args' i)) = σ ∘ (emb ∘ t) := funext fun i => (hσ i).symm
      rw [hcomp]
      exact (isFOReductOfRandomGraph_aut_invariant hRed _ σ _).mpr hrel
    · intro hrel
      let a := (v.symbol idx₀).1
      let U : Finset ℕ := Finset.univ.image (fun i : Fin a => ρ (args' i))
      have hUle : U.card ≤ a := Finset.card_image_le.trans (by simp)
      let eU : U ≃ Fin U.card := U.equivFin
      let M : ℕ := U.sup id + 1
      let emb : Fin a → ℕ := fun u =>
        if h : u.1 < U.card then (eU.symm ⟨u.1, h⟩).1 else M + u.1
      have hemb_lt : ∀ (u : Fin a) (h : u.1 < U.card), emb u < M := fun u h => by
        simp only [emb, h, ↓reduceDIte]
        have hle : (eU.symm ⟨u.1, h⟩).1 ≤ U.sup id :=
          Finset.le_sup (f := (id : ℕ → ℕ)) (eU.symm ⟨u.1, h⟩).2
        dsimp only [M]; omega
      have hemb_inj : Function.Injective emb := by
        intro u₁ u₂ heq
        by_cases h1 : u₁.1 < U.card <;> by_cases h2 : u₂.1 < U.card
        · simp only [emb, h1, h2, ↓reduceDIte] at heq
          have hsub : eU.symm ⟨u₁.1, h1⟩ = eU.symm ⟨u₂.1, h2⟩ := Subtype.ext heq
          have hfin := eU.symm.injective hsub
          exact Fin.ext (congrArg (Fin.val (n := U.card)) hfin)
        · have hl := hemb_lt u₁ h1
          simp only [emb, h1, h2, ↓reduceDIte] at heq hl; omega
        · have hl := hemb_lt u₂ h2
          simp only [emb, h1, h2, ↓reduceDIte] at heq hl; omega
        · simp only [emb, h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by omega)
      let t : Fin a → Fin a := fun i =>
        let rnk := eU ⟨ρ (args' i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨rnk.1, lt_of_lt_of_le rnk.2 hUle⟩
      have ht_val : ∀ i : Fin a, emb (t i) = ρ (args' i) := fun i => by
        have hltU : (t i).1 < U.card := (eU ⟨ρ (args' i), _⟩).2
        simp only [emb, hltU, ↓reduceDIte]
        have hfin : (⟨(t i).1, hltU⟩ : Fin U.card) = eU ⟨ρ (args' i), _⟩ := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]
      let g : Fin a → Fin a → Bool := fun u v' => decide (TauCeti.radoGraph.Adj (emb u) (emb v'))
      refine ⟨(t, g), ⟨⟨fun u => ?_, fun u v' => ?_⟩, emb, hemb_inj, fun u v' => ?_, ?_⟩,
        fun i j => ⟨?_, ?_⟩⟩
      · exact decide_eq_false (TauCeti.radoGraph.loopless.irrefl (emb u))
      · exact decide_eq_decide.mpr (TauCeti.radoGraph.adj_comm (emb u) (emb v'))
      · exact decide_eq_true_iff.symm
      · have hcomp : emb ∘ t = fun i => ρ (args' i) := funext ht_val
        rwa [hcomp]
      · rw [decide_eq_decide, ← (hmatch _ (hlt' i) _ (hlt' j)).1, ← ht_val i, ← ht_val j,
          hemb_inj.eq_iff]
      · rw [Bool.eq_iff_iff, ← (hmatch _ (hlt' i) _ (hlt' j)).2, ← ht_val i, ← ht_val j]
        exact (decide_eq_true_iff).symm
  exact hcast ⟨k, r⟩ hsym args hlt

private theorem evalQF_eq_true_iff_of_lt {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℕ]
    (q : ℕ) (evalAtom : ℕ → List ℕ → Bool) (ρ : ℕ → ℕ)
    (heval : ∀ {k : ℕ} (r : L.Relations k) (args : Fin k → ℕ), (∀ i, args i < q) →
      (evalAtom (v.index ⟨k, r⟩) (List.ofFn args) = true ↔
        Structure.RelMap r (fun i => ρ (args i)))) :
    ∀ {φ : PEFFormula L}, φ.IsQF → (∀ z ∈ φ.freeVars, z < q) →
      (φ.evalQF v evalAtom = true ↔ φ.Realize ℕ ρ) := by
  intro φ
  induction φ with
  | rel r args =>
    intro _ hlt
    exact heval r args fun i =>
      hlt (args i) (by simp)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hqf hlt
    simp only [PEFFormula.evalQF_and, Bool.and_eq_true, PEFFormula.realize_and]
    exact and_congr
      (ih₁ hqf.1 fun z hz => hlt z (by simp [hz]))
      (ih₂ hqf.2 fun z hz => hlt z (by simp [hz]))
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hqf hlt
    simp only [PEFFormula.evalQF_or, Bool.or_eq_true, PEFFormula.realize_or]
    exact or_congr
      (ih₁ hqf.1 fun z hz => hlt z (by simp [hz]))
      (ih₂ hqf.2 fun z hz => hlt z (by simp [hz]))
  | all _ _ => intro hqf _; exact False.elim hqf
  | ex _ _ => intro hqf _; exact False.elim hqf

private theorem polyTime_congrR {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext h
  rwa [← this]

private theorem computableInPolyTime_listGetDBinR {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hn : ComputableInPolyTime n encIn encNat) (fallback : α) :
    ComputableInPolyTime (fun x => (l x).getD (n x) fallback) encIn encA := by
  have hmin : ComputableInPolyTime (fun x => min (l x).length (n x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' ((ComputableInPolyTime.length_list encA).comp hl) hn
  exact polyTime_congrR (ComputableInPolyTime.listGetDWithInput hl hmin fallback) fun x => by
    by_cases hlt : n x < (l x).length
    · rw [Nat.min_eq_right (le_of_lt hlt)]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt)]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none le_rfl]

private theorem computableInPolyTime_allConstR {α γ : Type} {encIn : γ ↪ List Bool}
    (l : List α) (f : γ → α → Bool)
    (hf : ∀ a ∈ l, ComputableInPolyTime (fun x => f x a) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congrR (ComputableInPolyTime.bool_and' h1 h2) fun x => by simp [List.all_cons]

private theorem computableInPolyTime_anyConstR {α γ : Type} {encIn : γ ↪ List Bool}
    (l : List α) (f : γ → α → Bool)
    (hf : ∀ a ∈ l, ComputableInPolyTime (fun x => f x a) encIn encBool) :
    ComputableInPolyTime (fun x => l.any (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const false
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congrR (ComputableInPolyTime.bool_or' h1 h2) fun x => by simp [List.any_cons]

private theorem computableInPolyTime_validRadoWitness (bTarget : Bool) :
    ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List (List Bool)) => validRadoWitness bTarget x.1 x.2)
      (encPair (encList encBool) (encPair (encList encNat) (encList (encList encBool))))
      encBool := by
  let encW := encPair (encList encNat) (encList (encList encBool))
  let encX := encPair (encList encBool) encW
  let encP := encPair encBool encUnary
  have hK : ComputableInPolyTime (fun x : List Bool × (List ℕ × List (List Bool)) => x.1)
      encX (encList encBool) := ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime (fun x : List Bool × (List ℕ × List (List Bool)) => x.2.1)
      encX (encList encNat) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hA : ComputableInPolyTime (fun x : List Bool × (List ℕ × List (List Bool)) => x.2.2)
      encX (encList (encList encBool)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hlenK : ComputableInPolyTime (fun x : List Bool × (List ℕ × List (List Bool)) => x.1.length)
      encX encUnary := (ComputableInPolyTime.length_list encBool).comp hK
  have hlenC : ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List (List Bool)) => decide (x.2.1.length = x.1.length))
      encX encBool :=
    ComputableInPolyTime.decide_eq' ((ComputableInPolyTime.length_list encNat).comp hC) hlenK
  have hlenA : ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List (List Bool)) => decide (x.2.2.length = x.1.length))
      encX encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list (encList encBool)).comp hA) hlenK
  have hrows : ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List (List Bool)) =>
        x.2.2.all fun row => decide (row.length = x.1.length))
      encX encBool :=
    ComputableInPolyTime.allWithInput hA
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.length_list encBool).comp (ComputableInPolyTime.snd _ _))
        (hlenK.comp (ComputableInPolyTime.fst _ _)))
  have hzip : ComputableInPolyTime (fun x : List Bool × (List ℕ × List (List Bool)) => x.1.zipIdx)
      encX (encList encP) := (ComputableInPolyTime.zipIdx encBool).comp hK
  -- Inner check on `(x, p)` where `p : Bool × ℕ`
  let encXP := encPair encX encP
  have hxpX := ComputableInPolyTime.fst encX encP
  have hxpC := hC.comp hxpX
  have hxpA := hA.comp hxpX
  have hxpZ := hzip.comp hxpX
  have hxpB : ComputableInPolyTime (fun xp : (List Bool × (List ℕ × List (List Bool))) ×
      (Bool × ℕ) => xp.2.1) encXP encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hxpI : ComputableInPolyTime (fun xp : (List Bool × (List ℕ × List (List Bool))) ×
      (Bool × ℕ) => xp.2.2) encXP encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hrowP : ComputableInPolyTime
      (fun xp : (List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ) =>
        xp.1.2.2.getD xp.2.2 []) encXP (encList encBool) :=
    ComputableInPolyTime.listGetDWithInput hxpA hxpI []
  have hirrefl : ComputableInPolyTime
      (fun xp : (List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ) =>
        !((xp.1.2.2.getD xp.2.2 []).getD xp.2.2 false)) encXP encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.listGetDWithInput hrowP hxpI false)
  -- Check over `(xp, q)`
  let encXPQ := encPair encXP encP
  have hqXP := ComputableInPolyTime.fst encXP encP
  have hqJ : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.2.2) encXPQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hqRowP := hrowP.comp hqXP
  have hqRowQ : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.1.1.2.2.getD xpq.2.2 []) encXPQ (encList encBool) :=
    ComputableInPolyTime.listGetDWithInput (hxpA.comp hqXP) hqJ []
  have hqAij : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        (xpq.1.1.2.2.getD xpq.1.2.2 []).getD xpq.2.2 false) encXPQ encBool :=
    ComputableInPolyTime.listGetDWithInput hqRowP hqJ false
  have hqAji : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        (xpq.1.1.2.2.getD xpq.2.2 []).getD xpq.1.2.2 false) encXPQ encBool :=
    ComputableInPolyTime.listGetDWithInput hqRowQ (hxpI.comp hqXP) false
  have hqSym : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        (xpq.1.1.2.2.getD xpq.1.2.2 []).getD xpq.2.2 false ==
          (xpq.1.1.2.2.getD xpq.2.2 []).getD xpq.1.2.2 false) encXPQ encBool :=
    polyTime_congrR (ComputableInPolyTime.decide_eq' hqAij hqAji) fun _ => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  have hqCi : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.1.1.2.1.getD xpq.1.2.2 0) encXPQ encNat :=
    ComputableInPolyTime.listGetDWithInput (hxpC.comp hqXP) (hxpI.comp hqXP) 0
  have hqCj : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.1.1.2.1.getD xpq.2.2 0) encXPQ encNat :=
    ComputableInPolyTime.listGetDWithInput (hxpC.comp hqXP) hqJ 0
  have hqEqC : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        decide (xpq.1.1.2.1.getD xpq.1.2.2 0 = xpq.1.1.2.1.getD xpq.2.2 0)) encXPQ encBool :=
    ComputableInPolyTime.decide_eq' hqCi hqCj
  -- Check over `(xpq, r)` for row agreement
  let encXPQR := encPair encXPQ encP
  have hrXPQ := ComputableInPolyTime.fst encXPQ encP
  have hrK : ComputableInPolyTime
      (fun xpqr : (((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ)) ×
          (Bool × ℕ) => xpqr.2.2) encXPQR encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hqZ : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.1.1.1.zipIdx) encXPQ (encList encP) :=
    hxpZ.comp hqXP
  have hrRowEq : ComputableInPolyTime
      (fun xpqr : (((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ)) ×
          (Bool × ℕ) =>
        (xpqr.1.1.1.2.2.getD xpqr.1.1.2.2 []).getD xpqr.2.2 false ==
          (xpqr.1.1.1.2.2.getD xpqr.1.2.2 []).getD xpqr.2.2 false) encXPQR encBool :=
    polyTime_congrR
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.listGetDWithInput (hqRowP.comp hrXPQ) hrK false)
        (ComputableInPolyTime.listGetDWithInput (hqRowQ.comp hrXPQ) hrK false))
      fun _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; rfl
  have hqRowAll : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        xpq.1.1.1.zipIdx.all fun r =>
          (xpq.1.1.2.2.getD xpq.1.2.2 []).getD r.2 false ==
            (xpq.1.1.2.2.getD xpq.2.2 []).getD r.2 false)
      encXPQ encBool :=
    ComputableInPolyTime.allWithInput hqZ hrRowEq
  have hqEqBranch := hqEqC.ite
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hqAij) hqRowAll)
    (ComputableInPolyTime.const true)
  have hallQ : ComputableInPolyTime
      (fun xp : (List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ) =>
        xp.1.1.zipIdx.all fun q =>
          ((xp.1.2.2.getD xp.2.2 []).getD q.2 false ==
            (xp.1.2.2.getD q.2 []).getD xp.2.2 false) &&
          (if decide (xp.1.2.1.getD xp.2.2 0 = xp.1.2.1.getD q.2 0) then
            !((xp.1.2.2.getD xp.2.2 []).getD q.2 false) &&
            xp.1.1.zipIdx.all (fun r =>
              (xp.1.2.2.getD xp.2.2 []).getD r.2 false ==
                (xp.1.2.2.getD q.2 []).getD r.2 false)
          else true))
      encXP encBool :=
    ComputableInPolyTime.allWithInput hxpZ
      (ComputableInPolyTime.bool_and' hqSym hqEqBranch)
  -- Universal prefix check on `ki.take p.2`
  have htake : ComputableInPolyTime
      (fun xp : (List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ) =>
        xp.1.1.zipIdx.take xp.2.2) encXP (encList encP) :=
    ComputableInPolyTime.listTakeWithInput hxpZ hxpI
  have hqUnivItem : ComputableInPolyTime
      (fun xpq : ((List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ)) × (Bool × ℕ) =>
        !(decide (xpq.1.1.2.1.getD xpq.1.2.2 0 = xpq.1.1.2.1.getD xpq.2.2 0)) &&
          ((xpq.1.1.2.2.getD xpq.1.2.2 []).getD xpq.2.2 false == bTarget))
      encXPQ encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp hqEqC)
      (polyTime_congrR
        (ComputableInPolyTime.decide_eq' hqAij (ComputableInPolyTime.const bTarget))
        fun _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq])
  have hunivAll : ComputableInPolyTime
      (fun xp : (List Bool × (List ℕ × List (List Bool))) × (Bool × ℕ) =>
        (xp.1.1.zipIdx.take xp.2.2).all fun q =>
          !(decide (xp.1.2.1.getD xp.2.2 0 = xp.1.2.1.getD q.2 0)) &&
            ((xp.1.2.2.getD xp.2.2 []).getD q.2 false == bTarget))
      encXP encBool :=
    ComputableInPolyTime.allWithInput htake hqUnivItem
  have huniv := hxpB.ite (ComputableInPolyTime.const true) hunivAll
  have hallP : ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List (List Bool)) =>
        x.1.zipIdx.all fun p =>
          !((x.2.2.getD p.2 []).getD p.2 false) &&
          x.1.zipIdx.all (fun q =>
            ((x.2.2.getD p.2 []).getD q.2 false == (x.2.2.getD q.2 []).getD p.2 false) &&
            (if decide (x.2.1.getD p.2 0 = x.2.1.getD q.2 0) then
              !((x.2.2.getD p.2 []).getD q.2 false) &&
              x.1.zipIdx.all (fun r =>
                (x.2.2.getD p.2 []).getD r.2 false == (x.2.2.getD q.2 []).getD r.2 false)
            else true)) &&
          (if p.1 then true else
            (x.1.zipIdx.take p.2).all fun q =>
              !(decide (x.2.1.getD p.2 0 = x.2.1.getD q.2 0)) &&
              ((x.2.2.getD p.2 []).getD q.2 false == bTarget)))
      encX encBool :=
    ComputableInPolyTime.allWithInput hzip
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hirrefl hallQ) huniv)
  exact polyTime_congrR
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hlenC hlenA) hrows)
      hallP)
    fun _ => rfl

private theorem computableInPolyTime_evalAtomRado {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℕ] :
    ComputableInPolyTime
      (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => evalAtomRado v q.1 q.2.1 q.2.2)
      (encPair (encPair (encList encNat) (encList (encList encBool)))
        (encPair encNat (encList encNat)))
      encBool := by
  set encW := encPair (encList encNat) (encList (encList encBool))
  set encQ := encPair encW (encPair encNat (encList encNat))
  have hC : ComputableInPolyTime
      (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => q.1.1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hA : ComputableInPolyTime
      (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => q.1.2)
      encQ (encList (encList encBool)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hRel : ComputableInPolyTime
      (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hArgs : ComputableInPolyTime
      (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => q.2.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hAtIdx : ∀ idx : Fin v.count,
      ComputableInPolyTime
        (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => evalAtomRadoAtIdx v idx q.1 q.2.2)
        encQ encBool := by
    intro idx
    unfold evalAtomRadoAtIdx
    refine computableInPolyTime_anyConstR _ _ fun tg _ => ?_
    have harg (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime
          (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) => q.2.2.getD i.1 0)
          encQ encNat :=
      ComputableInPolyTime.listGetDWithInput hArgs
        (ComputableInPolyTime.const (encOut := encUnary) i.1) 0
    have hvalC (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime
          (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) =>
            q.1.1.getD (q.2.2.getD i.1 0) 0) encQ encNat :=
      computableInPolyTime_listGetDBinR hC (harg i) 0
    have hrowA (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime
          (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) =>
            q.1.2.getD (q.2.2.getD i.1 0) []) encQ (encList encBool) :=
      computableInPolyTime_listGetDBinR hA (harg i) []
    have hpat : ComputableInPolyTime
        (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) =>
          (List.finRange (v.symbol idx).1).all fun i =>
            (List.finRange (v.symbol idx).1).all fun j =>
              (decide (q.1.1.getD (q.2.2.getD i.1 0) 0 = q.1.1.getD (q.2.2.getD j.1 0) 0) ==
                decide (tg.1 i = tg.1 j)) &&
              ((q.1.2.getD (q.2.2.getD i.1 0) []).getD (q.2.2.getD j.1 0) false ==
                tg.2 (tg.1 i) (tg.1 j)))
        encQ encBool :=
      computableInPolyTime_allConstR (List.finRange (v.symbol idx).1) _ fun i _ =>
        computableInPolyTime_allConstR (List.finRange (v.symbol idx).1) _ fun j _ =>
          ComputableInPolyTime.bool_and'
            (polyTime_congrR
              (ComputableInPolyTime.decide_eq'
                (ComputableInPolyTime.decide_eq' (hvalC i) (hvalC j))
                (ComputableInPolyTime.const (decide (tg.1 i = tg.1 j))))
              fun _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq])
            (polyTime_congrR
              (ComputableInPolyTime.decide_eq'
                (computableInPolyTime_listGetDBinR (hrowA i) (harg j) false)
                (ComputableInPolyTime.const (tg.2 (tg.1 i) (tg.1 j))))
              fun _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq])
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.const (@decide
        (isSimpleGraphBool tg.2 ∧
          ∃ emb : Fin (v.symbol idx).1 → ℕ, Function.Injective emb ∧
            (∀ u v', TauCeti.radoGraph.Adj (emb u) (emb v') ↔ tg.2 u v' = true) ∧
            Structure.RelMap (v.symbol idx).2 (emb ∘ tg.1))
        (Classical.propDecidable _)))
      hpat
  have hfold : ∀ (l : List (Fin v.count)),
      ComputableInPolyTime
        (fun q : (List ℕ × List (List Bool)) × (ℕ × List ℕ) =>
          l.foldr
            (fun idx acc =>
              if decide (q.2.1 = idx.1) then evalAtomRadoAtIdx v idx q.1 q.2.2 else acc)
            false)
        encQ encBool := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const false
    | cons idx l ih =>
      have hcond := ComputableInPolyTime.decide_eq' hRel (ComputableInPolyTime.const idx.1)
      exact polyTime_congrR (hcond.ite (hAtIdx idx) ih) fun q => by simp [List.foldr_cons]
  exact hfold (List.finRange v.count)

/-- Unified **Random Graph NP Lemma** (`main.tex:483-485`): if `B` is a first-order reduct of the
Random Graph `(ℕ; E)` and the `∀^N` (`bTarget = false`) or `∀^E` (`bTarget = true`) strategy is
optimal for Universal on `B`, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal {L : Language.{0, 0}}
    (v : Vocabulary L) [L.Structure ℕ] (bTarget : Bool)
    (hRed : IsFOReductOfRandomGraph L) (hOpt : AllTargetOptimal L bTarget) :
    MC L ℕ ∈ NP (encPEFSentence v) := by
  classical
  let encW := encPair (encList encNat) (encList (encList encBool))
  let check : PEFSentence L × (List ℕ × List (List Bool)) → Bool := fun p =>
    validRadoWitness bTarget ((prenexKinds p.1).map qkindToBool) p.2 &&
      evalQFTokens (evalAtomRado v p.2) ((prenexMatrix p.1).tokens v)
  have hcheck : ComputableInPolyTime check (encPair (encPEFSentence v) encW) encBool := by
    have hs := ComputableInPolyTime.fst (encPEFSentence v) encW
    have hw := ComputableInPolyTime.snd (encPEFSentence v) encW
    have hpren := (computableInPolyTime_prenex (v := v)).comp hs
    have hkinds := (ComputableInPolyTime.fst _ _).comp hpren
    have hmat := (ComputableInPolyTime.snd _ _).comp hpren
    have hval := (computableInPolyTime_validRadoWitness bTarget).comp (hkinds.prod hw)
    have hev := computableInPolyTime_evalQFTokens hw hmat (computableInPolyTime_evalAtomRado v)
    exact ComputableInPolyTime.bool_and' hval hev
  let p : Polynomial ℕ := Polynomial.C 15 * (Polynomial.X + 1) ^ 2
  refine mem_NP_of_check (p := p)
    (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list (Decoder.list Decoder.bool)))
    hcheck (fun s w hw => ?_) (fun s hs => ?_)
  · -- Soundness: valid `(c, adj)` witness certifies `ModelsAllTarget bTarget` hence `s ∈ MC L ℕ`.
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hval_and : validRadoWitness bTarget kinds w = true ∧
        evalQFTokens (evalAtomRado v w) ((prenexMatrix s).tokens v) = true := by
      simpa [check, kinds, Bool.and_eq_true] using hw
    have hparts := (Bool.and_eq_true _ _).mp hval_and.1
    have hparts1 := (Bool.and_eq_true _ _).mp hparts.1
    have hparts0 := (Bool.and_eq_true _ _).mp hparts1.1
    have hclen : w.1.length = q := by simpa [kinds, q] using of_decide_eq_true hparts0.1
    have halen : w.2.length = q := by simpa [kinds, q] using of_decide_eq_true hparts0.2
    have hki_mem : ∀ i < q, (kinds.getD i false, i) ∈ kinds.zipIdx := fun i hi => by
      have hi' : i < kinds.length := by simpa [kinds] using hi
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi'], ?_⟩
      simp only [List.getElem_zipIdx, zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some]
    have hallP := List.all_eq_true.mp hparts.2
    have hirrefl : ∀ i < q, (w.2.getD i []).getD i false = false := fun i hi => by
      have hp := hallP _ (hki_mem i hi)
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp).1).1
      simpa using h1
    have hsymm : ∀ i < q, ∀ j < q,
        (w.2.getD i []).getD j false = (w.2.getD j []).getD i false := fun i hi j hj => by
      have hp := hallP _ (hki_mem i hi)
      have hq := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp).1).2
        _ (hki_mem j hj)
      exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hq).1
    have heq_cons : ∀ i < q, ∀ j < q, w.1.getD i 0 = w.1.getD j 0 →
        (w.2.getD i []).getD j false = false ∧
        ∀ k < q, (w.2.getD i []).getD k false = (w.2.getD j []).getD k false := by
      intro i hi j hj heqc
      have hp := hallP _ (hki_mem i hi)
      have hq := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp).1).2
        _ (hki_mem j hj)
      have hbranch := ((Bool.and_eq_true _ _).mp hq).2
      simp only [decide_eq_true heqc, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, beq_iff_eq] at hbranch
      exact ⟨hbranch.1, fun k hk => hbranch.2 _ (hki_mem k hk)⟩
    have huniv_spec : ∀ i < q, kinds.getD i false = false → ∀ j < i,
        w.1.getD i 0 ≠ w.1.getD j 0 ∧ (w.2.getD i []).getD j false = bTarget := by
      intro i hi hki j hj
      have hp := hallP _ (hki_mem i hi)
      have hu := ((Bool.and_eq_true _ _).mp hp).2
      simp only [hki, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hu
      have hj' : j < kinds.length := by simp [kinds]; omega
      have hmem_take : (kinds.getD j false, j) ∈ kinds.zipIdx.take i := by
        rw [List.mem_iff_getElem]
        refine ⟨j, by simp [List.length_take, hj']; omega, ?_⟩
        simp only [List.getElem_take, List.getElem_zipIdx, zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj', Option.getD_some]
      exact hu _ hmem_take
    -- Realize `(w.1, w.2)` inside `TauCeti.radoGraph` via `exists_radoGraph_embedding_fin`.
    let colors : Finset ℕ := (Finset.range q).image (fun i => w.1.getD i 0)
    let eCol : colors ≃ Fin colors.card := colors.equivFin
    let rep : Fin q → Fin colors.card := fun i =>
      eCol ⟨w.1.getD i.1 0, Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩⟩
    have hrep_eq : ∀ i j : Fin q, rep i = rep j ↔ w.1.getD i.1 0 = w.1.getD j.1 0 := fun i j => by
      constructor
      · intro h; exact congrArg Subtype.val (eCol.injective h)
      · intro h; exact congrArg eCol (Subtype.ext h)
    let H : SimpleGraph (Fin colors.card) :=
      { Adj := fun u v' => ∃ i j : Fin q, rep i = u ∧ rep j = v' ∧
          (w.2.getD i.1 []).getD j.1 false = true
        symm := ⟨by
          rintro u v' ⟨i, j, hi, hj, hadj⟩
          exact ⟨j, i, hj, hi, by rw [hsymm j.1 j.2 i.1 i.2]; exact hadj⟩⟩
        loopless := ⟨by
          rintro u ⟨i, j, hi, hj, hadj⟩
          have hceq := (hrep_eq i j).mp (hi.trans hj.symm)
          rw [(heq_cons i.1 i.2 j.1 j.2 hceq).1] at hadj
          exact Bool.false_ne_true hadj⟩ }
    have hH_iff : ∀ i j : Fin q,
        H.Adj (rep i) (rep j) ↔ (w.2.getD i.1 []).getD j.1 false = true := fun i j => by
      constructor
      · rintro ⟨i', j', hi', hj', hadj⟩
        have hci := (hrep_eq i' i).mp hi'
        have hcj := (hrep_eq j' j).mp hj'
        have h1 := (heq_cons i'.1 i'.2 i.1 i.2 hci).2 j'.1 j'.2
        have h2 := (heq_cons j'.1 j'.2 j.1 j.2 hcj).2 i.1 i.2
        rw [hsymm i.1 i.2 j.1 j.2, ← h2, hsymm j'.1 j'.2 i.1 i.2, ← h1]
        exact hadj
      · intro hadj; exact ⟨i, j, rfl, rfl, hadj⟩
    obtain ⟨emb, hemb_inj, hemb_adj⟩ := exists_radoGraph_embedding_fin H
    let ρw : ℕ → ℕ := fun i => if h : i < q then emb (rep ⟨i, h⟩) else 0
    have hρw_match : ∀ i < q, ∀ j < q,
        (ρw i = ρw j ↔ w.1.getD i 0 = w.1.getD j 0) ∧
        (TauCeti.radoGraph.Adj (ρw i) (ρw j) ↔ (w.2.getD i []).getD j false = true) :=
      fun i hi j hj => by
        simp only [ρw, hi, hj, ↓reduceDIte]
        exact ⟨hemb_inj.eq_iff.trans (hrep_eq ⟨i, hi⟩ ⟨j, hj⟩),
          (hemb_adj _ _).trans (hH_iff ⟨i, hi⟩ ⟨j, hj⟩)⟩
    have hmat_true : (prenexMatrix s).Realize ℕ ρw := by
      have h1 : (prenexMatrix s).evalQF v (evalAtomRado v w) = true := by
        simpa [evalQFTokens_tokens v _ (prenexMatrix_isQF s)] using hval_and.2
      exact (evalQF_eq_true_iff_of_lt v q (evalAtomRado v w) ρw
        (evalAtomRado_eq_true_iff v hRed q w ρw hρw_match)
        (prenexMatrix_isQF s) (prenexMatrix_freeVars_lt s)).mp h1
    -- Walk `t = 0 .. q` preserving the exact `(w.1, w.2)` pattern under `RealizeAllTarget bTarget`.
    have hwalk : ∀ (rem t : ℕ), t + rem = q →
        ∀ ρ : ℕ → ℕ,
          (∀ i < t, ∀ j < t,
            (ρ i = ρ j ↔ w.1.getD i 0 = w.1.getD j 0) ∧
            (TauCeti.radoGraph.Adj (ρ i) (ρ j) ↔ (w.2.getD i []).getD j false = true)) →
          RealizeAllTarget bTarget ((prenexPrefix s).drop t) ((Finset.range t).image ρ)
            (prenexMatrix s) ρ := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ hpat
        have htq : t = q := by omega
        have hdrop : (prenexPrefix s).drop t = [] := by
          rw [List.drop_eq_nil_iff]; simp [q, htq]
        rw [hdrop, realizeAllTarget_nil]
        obtain ⟨σ, hσ⟩ := exists_radoGraph_iso_map_tuple
          (fun i : Fin q => ρw i.1) (fun i : Fin q => ρ i.1)
          (fun i j =>
            (hρw_match i.1 i.2 j.1 j.2).1.trans (hpat i.1 (by omega) j.1 (by omega)).1.symm)
          (fun i j =>
            (hρw_match i.1 i.2 j.1 j.2).2.trans (hpat i.1 (by omega) j.1 (by omega)).2.symm)
        have hcomp := (realize_comp_of_rel_inv σ.toEquiv
          (fun r a => isFOReductOfRandomGraph_aut_invariant hRed r σ a)
          (prenexMatrix s) ρw).mpr hmat_true
        refine ((prenexMatrix s).realize_congr fun z hz => ?_).mp hcomp
        have hzq : z < q := prenexMatrix_freeVars_lt s z hz
        simpa using hσ ⟨z, hzq⟩
      | succ rem ih =>
        intro t ht ρ hpat
        have htk : t < (prenexKinds s).length := by omega
        have htlt : t < (prenexPrefix s).length := by simpa using htk
        have hdrop : (prenexPrefix s).drop t =
            (prenexPrefix s)[t]'htlt :: (prenexPrefix s).drop (t + 1) :=
          List.drop_eq_getElem_cons htlt
        have hget : (prenexPrefix s)[t]'htlt = ((prenexKinds s)[t]'htk, t) := by
          simp
        have himg_ins : ∀ a : ℕ, insert a ((Finset.range t).image ρ) =
            (Finset.range (t + 1)).image (Function.update ρ t a) := fun a => by
          ext u
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨t, Nat.lt_succ_self t, by simp⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, by rw [Function.update_of_ne (by omega)]⟩
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact Or.inr ⟨j, hj', by rw [Function.update_of_ne (by omega)]⟩
            · exact Or.inl (by simp)
        rw [hdrop, hget]
        cases hqk : (prenexKinds s)[t]'htk
        · -- Universal step: `a` is distinct from and `bTarget`-adjacent to all `ρ j` (`j < t`).
          simp only [realizeAllTarget_cons_all]
          intro a ha
          rw [himg_ins a]
          have hkt : kinds.getD t false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem htk, Option.map_some, Option.getD_some, hqk]; rfl
          have hu := huniv_spec t (by omega) hkt
          refine ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpat i hi' j hj'
          · subst j
            rw [Function.update_of_ne (by omega), Function.update_self]
            have hmem : ρ i ∈ (Finset.range t).image ρ :=
              Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', rfl⟩
            obtain ⟨hne, hadj⟩ := ha (ρ i) hmem
            obtain ⟨hcne, hwadj⟩ := hu i hi'
            refine ⟨iff_of_false hne.symm hcne.symm, ?_⟩
            rw [TauCeti.radoGraph.adj_comm, hadj, hsymm i (by omega) t (by omega), hwadj]
          · subst i
            rw [Function.update_self, Function.update_of_ne (by omega)]
            have hmem : ρ j ∈ (Finset.range t).image ρ :=
              Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj', rfl⟩
            obtain ⟨hne, hadj⟩ := ha (ρ j) hmem
            obtain ⟨hcne, hwadj⟩ := hu j hj'
            exact ⟨iff_of_false hne hcne, hadj.trans (by rw [hwadj])⟩
          · subst i j
            rw [Function.update_self]
            exact ⟨by simp, iff_of_false (TauCeti.radoGraph.loopless.irrefl a)
              (by rw [hirrefl t (by omega)]; exact Bool.false_ne_true)⟩
        · -- Existential step: either reuse `ρ j₀` when `c[j₀] = c[t]`, or extend via Rado property.
          simp only [realizeAllTarget_cons_ex]
          by_cases hex : ∃ j < t, w.1.getD j 0 = w.1.getD t 0
          · obtain ⟨j₀, hj₀, hcj₀⟩ := hex
            refine ⟨ρ j₀, ?_⟩
            rw [himg_ins (ρ j₀)]
            refine ih (t + 1) (by omega) (Function.update ρ t (ρ j₀)) fun i hi j hj => ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst j
              rw [Function.update_of_ne (by omega), Function.update_self, ← hcj₀,
                hsymm i (by omega) t (by omega),
                ← (heq_cons j₀ (by omega) t (by omega) hcj₀).2 i (by omega),
                hsymm j₀ (by omega) i (by omega)]
              exact hpat i hi' j₀ hj₀
            · subst i
              rw [Function.update_self, Function.update_of_ne (by omega), ← hcj₀,
                ← (heq_cons j₀ (by omega) t (by omega) hcj₀).2 j (by omega)]
              exact hpat j₀ hj₀ j hj'
            · subst i j
              rw [Function.update_self]
              exact ⟨by simp, iff_of_false (TauCeti.radoGraph.loopless.irrefl (ρ j₀))
                (by rw [hirrefl t (by omega)]; exact Bool.false_ne_true)⟩
          · push Not at hex
            let S : Finset ℕ := ((Finset.range t).filter fun j =>
              (w.2.getD t []).getD j false = true).image ρ
            let U : Finset ℕ := ((Finset.range t).filter fun j =>
              (w.2.getD t []).getD j false = false).image ρ
            have hdisj : Disjoint S U := by
              rw [Finset.disjoint_left]
              intro u huS huU
              obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp huS
              obtain ⟨j₂, hj₂, hρeq⟩ := Finset.mem_image.mp huU
              have hj₁' := Finset.mem_filter.mp hj₁
              have hj₂' := Finset.mem_filter.mp hj₂
              have hj₁t : j₁ < t := Finset.mem_range.mp hj₁'.1
              have hj₂t : j₂ < t := Finset.mem_range.mp hj₂'.1
              have hceq := (hpat j₂ hj₂t j₁ hj₁t).1.mp hρeq
              have hrow := (heq_cons j₂ (by omega) j₁ (by omega) hceq).2 t (by omega)
              rw [hsymm j₂ (by omega) t (by omega), hsymm j₁ (by omega) t (by omega),
                hj₂'.2, hj₁'.2] at hrow
              exact Bool.false_ne_true hrow
            obtain ⟨a, ha_notU, haS, haU⟩ := SimpleGraph.hasExtensionProperty_def.mp
              TauCeti.hasExtensionProperty_radoGraph S U hdisj
            have ha_adj : ∀ j < t,
                TauCeti.radoGraph.Adj a (ρ j) ↔ (w.2.getD t []).getD j false = true :=
                  fun j hj => by
              cases hwtj : (w.2.getD t []).getD j false
              · refine iff_of_false ?_ Bool.false_ne_true
                exact haU (ρ j) (Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwtj⟩, rfl⟩)
              · refine iff_of_true ?_ rfl
                exact haS (ρ j) (Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwtj⟩, rfl⟩)
            have ha_ne : ∀ j < t, a ≠ ρ j := fun j hj heq => by
              cases hwtj : (w.2.getD t []).getD j false
              · exact ha_notU (heq ▸ Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hwtj⟩, rfl⟩)
              · have hadj := (ha_adj j hj).mpr hwtj
                rw [heq] at hadj
                exact TauCeti.radoGraph.loopless.irrefl (ρ j) hadj
            refine ⟨a, ?_⟩
            rw [himg_ins a]
            refine ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst j
              rw [Function.update_of_ne (by omega), Function.update_self]
              refine ⟨iff_of_false (ha_ne i hi').symm (hex i hi'), ?_⟩
              rw [TauCeti.radoGraph.adj_comm, hsymm i (by omega) t (by omega)]
              exact ha_adj i hi'
            · subst i
              rw [Function.update_self, Function.update_of_ne (by omega)]
              exact ⟨iff_of_false (ha_ne j hj') (hex j hj').symm, ha_adj j hj'⟩
            · subst i j
              rw [Function.update_self]
              exact ⟨by simp, iff_of_false (TauCeti.radoGraph.loopless.irrefl a)
                (by rw [hirrefl t (by omega)]; exact Bool.false_ne_true)⟩
    change s.Models ℕ
    rw [models_prenex_iff (B := ℕ) s,
      ← hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)]
    intro ρ
    simpa only [List.drop_zero, Finset.range_zero, Finset.image_empty] using
      hwalk q 0 (Nat.zero_add q) ρ fun _ hi => absurd hi (Nat.not_lt_zero _)
  · -- Completeness + quadratic witness length bound
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hmod_tgt : ModelsAllTarget bTarget (prenexPrefix s) (prenexMatrix s) :=
      (hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)).mpr
        ((models_prenex_iff (B := ℕ) s).mp hs)
    have hextract : ∀ t : ℕ, t ≤ q →
        ∃ ρ : ℕ → ℕ,
          (∀ i < t, kinds.getD i false = false → ∀ j < i,
            ρ i ≠ ρ j ∧ (TauCeti.radoGraph.Adj (ρ i) (ρ j) ↔ bTarget = true)) ∧
          RealizeAllTarget bTarget ((prenexPrefix s).drop t) ((Finset.range t).image ρ)
            (prenexMatrix s) ρ := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _),
          by simpa only [List.drop_zero, Finset.range_zero, Finset.image_empty] using
            hmod_tgt (fun _ => 0)⟩
      | succ t ih =>
        intro ht
        obtain ⟨ρ, hprev, hreal⟩ := ih (Nat.le_of_succ_le ht)
        have htk : t < (prenexKinds s).length := by omega
        have htlt : t < (prenexPrefix s).length := by simpa using htk
        have hdrop : (prenexPrefix s).drop t =
            (prenexPrefix s)[t]'htlt :: (prenexPrefix s).drop (t + 1) :=
          List.drop_eq_getElem_cons htlt
        have hget : (prenexPrefix s)[t]'htlt = ((prenexKinds s)[t]'htk, t) := by
          simp
        have himg_ins : ∀ a : ℕ, insert a ((Finset.range t).image ρ) =
            (Finset.range (t + 1)).image (Function.update ρ t a) := fun a => by
          ext u
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨t, Nat.lt_succ_self t, by simp⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, by rw [Function.update_of_ne (by omega)]⟩
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact Or.inr ⟨j, hj', by rw [Function.update_of_ne (by omega)]⟩
            · exact Or.inl (by simp)
        rw [hdrop, hget] at hreal
        cases hqk : (prenexKinds s)[t]'htk
        · -- Universal step: choose `a` outside `(Finset.range t).image ρ` with `bTarget`-edges.
          rw [hqk] at hreal
          simp only [realizeAllTarget_cons_all] at hreal
          let P := (Finset.range t).image ρ
          have ha_ex : ∃ a : ℕ, ∀ u ∈ P, a ≠ u ∧ (TauCeti.radoGraph.Adj a u ↔ bTarget = true) := by
            cases bTarget
            · obtain ⟨a, ha_not, _, ha_nadj⟩ := SimpleGraph.hasExtensionProperty_def.mp
                TauCeti.hasExtensionProperty_radoGraph ∅ P (Finset.disjoint_empty_left P)
              exact ⟨a, fun u hu => ⟨fun h => ha_not (h ▸ hu),
                iff_of_false (ha_nadj u hu) Bool.false_ne_true⟩⟩
            · obtain ⟨a, _, ha_adj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
                TauCeti.hasExtensionProperty_radoGraph P ∅ (Finset.disjoint_empty_right P)
              exact ⟨a, fun u hu => ⟨fun h => TauCeti.radoGraph.loopless.irrefl u (h ▸ ha_adj u hu),
                iff_of_true (ha_adj u hu) rfl⟩⟩
          obtain ⟨a, ha⟩ := ha_ex
          have hreal' := hreal a ha
          rw [himg_ins a] at hreal'
          refine ⟨Function.update ρ t a, fun i hi hki j hj => ?_, hreal'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hprev i hi' hki j hj
          · rw [Function.update_self, Function.update_of_ne (by omega)]
            exact ha (ρ j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
        · -- Existential step: extract `a` from `RealizeAllTarget`.
          rw [hqk] at hreal
          simp only [realizeAllTarget_cons_ex] at hreal
          obtain ⟨a, ha⟩ := hreal
          rw [himg_ins a] at ha
          have hkt : kinds.getD t false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem htk, Option.map_some, Option.getD_some, hqk]; rfl
          refine ⟨Function.update ρ t a, fun i hi hki j hj => ?_, ha⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hprev i hi' hki j hj
          · rw [hkt] at hki; exact absurd hki (by decide)
    obtain ⟨ρ, hρ_univ, hreal_end⟩ := hextract q le_rfl
    have hdrop_q : (prenexPrefix s).drop q = [] := by
      rw [List.drop_eq_nil_iff]; simp [q]
    rw [hdrop_q, realizeAllTarget_nil] at hreal_end
    -- Construct witness `w = (c, adj)` with `c[i] := min {j ≤ i | ρ j = ρ i} < q`.
    let colSet (i : ℕ) : Finset ℕ := (Finset.range (i + 1)).filter fun j => ρ j = ρ i
    have hcolSet_ne : ∀ i, (colSet i).Nonempty := fun i =>
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩⟩
    let colOf (i : ℕ) : ℕ := (colSet i).min' (hcolSet_ne i)
    have hcol_le : ∀ i, colOf i ≤ i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.min'_mem (colSet i) (hcolSet_ne i))).1)
    have hcol_val : ∀ i, ρ (colOf i) = ρ i := fun i =>
      (Finset.mem_filter.mp (Finset.min'_mem (colSet i) (hcolSet_ne i))).2
    have hcol_eq : ∀ i j, colOf i = colOf j ↔ ρ i = ρ j := fun i j => by
      constructor
      · intro h; rw [← hcol_val i, ← hcol_val j, h]
      · intro h
        apply le_antisymm
        · by_cases hle : colOf j ≤ i
          · exact Finset.min'_le (colSet i) _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), (hcol_val j).trans h.symm⟩)
          · exact (hcol_le i).trans (le_of_not_ge hle)
        · by_cases hle : colOf i ≤ j
          · exact Finset.min'_le (colSet j) _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), (hcol_val i).trans h⟩)
          · exact (hcol_le j).trans (le_of_not_ge hle)
    let c : List ℕ := (List.range q).map colOf
    let adj : List (List Bool) := (List.range q).map fun i =>
      (List.range q).map fun j => decide (TauCeti.radoGraph.Adj (ρ i) (ρ j))
    let w : List ℕ × List (List Bool) := (c, adj)
    have hc_len : c.length = q := by simp [c]
    have ha_len : adj.length = q := by simp [adj]
    have hc_get : ∀ i < q, c.getD i 0 = colOf i := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [c, hi]), Option.getD_some]
      simp [c]
    have ha_get : ∀ i < q, ∀ j < q,
        (adj.getD i []).getD j false = decide (TauCeti.radoGraph.Adj (ρ i) (ρ j)) :=
      fun i hi j hj => by
        have hrow : adj.getD i [] =
            (List.range q).map fun j => decide (TauCeti.radoGraph.Adj (ρ i) (ρ j)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [adj, hi]),
            Option.getD_some]
          simp [adj]
        rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
          Option.getD_some]
        simp
    have hmatch : ∀ i < q, ∀ j < q,
        (ρ i = ρ j ↔ w.1.getD i 0 = w.1.getD j 0) ∧
        (TauCeti.radoGraph.Adj (ρ i) (ρ j) ↔ (w.2.getD i []).getD j false = true) :=
      fun i hi j hj => by
        dsimp only [w]
        rw [hc_get i hi, hc_get j hj, ha_get i hi j hj]
        exact ⟨(hcol_eq i j).symm, decide_eq_true_iff.symm⟩
    have hw_val : validRadoWitness bTarget kinds w = true := by
      unfold validRadoWitness
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        beq_iff_eq]
      refine ⟨⟨⟨by simpa [kinds, q] using hc_len, by simpa [kinds, q] using ha_len⟩, ?_⟩, ?_⟩
      · intro row hrow
        rw [List.mem_map] at hrow
        obtain ⟨i, _, rfl⟩ := hrow
        simp [kinds, q]
      · intro p hp
        rw [List.mem_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        have hiq : i < q := by simpa [kinds, q] using hi
        simp only [List.getElem_zipIdx, zero_add]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp only [w]; rw [ha_get i hiq i hiq]
          exact decide_eq_false (TauCeti.radoGraph.loopless.irrefl (ρ i))
        · intro r hr
          rw [List.mem_iff_getElem] at hr
          obtain ⟨j, hj, rfl⟩ := hr
          have hjq : j < q := by simpa [kinds, q] using hj
          simp only [List.getElem_zipIdx, zero_add]
          refine ⟨?_, ?_⟩
          · dsimp only [w]; rw [ha_get i hiq j hjq, ha_get j hjq i hiq]
            exact decide_eq_decide.mpr (TauCeti.radoGraph.adj_comm (ρ i) (ρ j))
          · by_cases hceq : w.1.getD i 0 = w.1.getD j 0
            · simp only [hceq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                List.all_eq_true, beq_iff_eq]
              have hρeq : ρ i = ρ j := (hmatch i hiq j hjq).1.mpr hceq
              refine ⟨?_, fun u hu => ?_⟩
              · dsimp only [w]; rw [ha_get i hiq j hjq, hρeq]
                exact decide_eq_false (TauCeti.radoGraph.loopless.irrefl (ρ j))
              · rw [List.mem_iff_getElem] at hu
                obtain ⟨k, hk, rfl⟩ := hu
                have hkq : k < q := by simpa [kinds, q] using hk
                simp only [List.getElem_zipIdx, zero_add]
                dsimp only [w]; rw [ha_get i hiq k hkq, ha_get j hjq k hkq, hρeq]
            · simp only [hceq, ↓reduceIte]
        · cases hki : kinds[i]'(by simpa [List.length_zipIdx] using hi)
          · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
            intro u hu
            rw [List.mem_iff_getElem] at hu
            obtain ⟨j, hj, rfl⟩ := hu
            have hji : j < i := by simp [List.length_take, kinds] at hj; omega
            have hjq : j < q := lt_trans hji hiq
            simp only [List.getElem_take, List.getElem_zipIdx, zero_add]
            have hkd : kinds.getD i false = false := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa [List.length_zipIdx] using hi),
                Option.getD_some, hki]
            obtain ⟨hne, hadj⟩ := hρ_univ i hiq hkd j hji
            refine ⟨fun hceq => hne ((hmatch i hiq j hjq).1.mpr hceq), ?_⟩
            dsimp only [w]; rw [ha_get i hiq j hjq]
            rw [Bool.eq_iff_iff, decide_eq_true_iff]
            exact hadj
          · simp
    have hw_mat : evalQFTokens (evalAtomRado v w) ((prenexMatrix s).tokens v) = true := by
      rw [evalQFTokens_tokens v _ (prenexMatrix_isQF s)]
      exact (evalQF_eq_true_iff_of_lt v q (evalAtomRado v w) ρ
        (evalAtomRado_eq_true_iff v hRed q w ρ hmatch)
        (prenexMatrix_isQF s) (prenexMatrix_freeVars_lt s)).mpr hreal_end
    have hw_enc_le : (encW w).length ≤ p.eval (encPEFSentence v s).length := by
      set N := (encPEFSentence v s).length
      have hqN : q ≤ N := (prenexKinds_length_le s).trans (size_le_encPEFSentence v s)
      have hlen_c_elem : ∀ x ∈ c, (encNat x).length ≤ q + 1 := fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hiq : i < q := List.mem_range.mp hi
        have hxle : colOf i ≤ q := (hcol_le i).trans (le_of_lt hiq)
        exact (length_encNat_le_log2 hxle).trans (Nat.add_le_add_right (Nat.log2_le_self q) 1)
      have hlen_list_nat : ∀ l : List ℕ, (∀ x ∈ l, (encNat x).length ≤ q + 1) →
          (encList encNat l).length ≤ l.length * (2 * (q + 1) + 1) := by
        intro l
        induction l with
        | nil => intro _; simp [encList_nil]
        | cons x l ihL =>
          intro hxl
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          have h1 := hxl x List.mem_cons_self
          have h2 := ihL fun y hy => hxl y (List.mem_cons_of_mem _ hy)
          nlinarith
      have hlen_bool : ∀ b : Bool, (encBool b).length ≤ 1 := fun b => by cases b <;> decide
      have hlen_row : ∀ r : List Bool, (encList encBool r).length ≤ 3 * r.length := by
        intro r
        induction r with
        | nil => simp [encList_nil]
        | cons b r ihR =>
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          have := hlen_bool b
          omega
      have hlen_mat : ∀ m : List (List Bool), (∀ r ∈ m, r.length = q) →
          (encList (encList encBool) m).length ≤ m.length * (6 * q + 1) := by
        intro m
        induction m with
        | nil => intro _; simp [encList_nil]
        | cons r m ihM =>
          intro hm
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          have h1 := hlen_row r
          rw [hm r List.mem_cons_self] at h1
          have h2 := ihM fun r' hr' => hm r' (List.mem_cons_of_mem _ hr')
          nlinarith
      have h1 := hlen_list_nat c hlen_c_elem
      rw [hc_len] at h1
      have h2 := hlen_mat adj fun r hr => by
        rw [List.mem_map] at hr; obtain ⟨i, _, rfl⟩ := hr; simp
      rw [ha_len] at h2
      have hpair : (encW w).length =
          2 * (encList encNat c).length + 1 + (encList (encList encBool) adj).length := by
        change (frame (encList encNat c) ++ encList (encList encBool) adj).length = _
        rw [List.length_append, length_frame]
      have hpval : p.eval N = 15 * (N + 1) ^ 2 := by simp [p]
      rw [hpair, hpval]
      nlinarith
    exact ⟨w, by simp [check, kinds, hw_val, hw_mat], hw_enc_le⟩

/-- **Random Graph NP Lemma** (`∀^N` version, `main.tex:483-485`): if `B` is an FO reduct of
`(ℕ; E)` and the all-`N` strategy `∀^N` is optimal for Universal, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℕ] (hRed : IsFOReductOfRandomGraph L) (hOpt : AllNOptimal L) :
    MC L ℕ ∈ NP (encPEFSentence v) :=
  mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal v false hRed hOpt

/-- **Random Graph NP Lemma** (`∀^E` version, `main.tex:483-485`): if `B` is an FO reduct of
`(ℕ; E)` and the all-`E` strategy `∀^E` is optimal for Universal, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_isFOReductOfRandomGraph_allEOptimal {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℕ] (hRed : IsFOReductOfRandomGraph L) (hOpt : AllEOptimal L) :
    MC L ℕ ∈ NP (encPEFSentence v) :=
  mem_NP_MC_of_isFOReductOfRandomGraph_allTargetOptimal v true hRed hOpt

/-- **Random Graph coNP Lemma** (`main.tex:483-485`): if `B` is an FO reduct of `(ℕ; E)` and the
exists-`E` strategy `∃^E` is optimal for Existential, then `MC(B) ∈ coNP`. -/
theorem mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal {L : Language.{0, 0}}
    [L.IsRelational] (v : Vocabulary L) [S : L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) (hOpt : ExistsEOptimal L) :
    MC L ℕ ∈ coNP (encPEFSentence v) := by
  have hDualNP : @MC L ℕ (@dualStructure L _ ℕ S) ∈ NP (encPEFSentence v) :=
    @mem_NP_MC_of_isFOReductOfRandomGraph_allEOptimal L v (@dualStructure L _ ℕ S)
      (isFOReductOfRandomGraph_dual hRed) (allEOptimal_dual_of_existsEOptimal hOpt)
  have h := (@mem_NP_MC_iff_mem_coNP_dual L _ v ℕ _ (@dualStructure L _ ℕ S)).mp hDualNP
  rwa [dualStructure_dualStructure] at h

end RandomGraphNP

end Papers.arxiv_2408_13840
