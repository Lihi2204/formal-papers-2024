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
public import Papers.arxiv_2408_13840.Equality
public import Papers.arxiv_2408_13840.TemporalCore
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2408_13840.SymmetryTools
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.Prenex
import Papers.arxiv_2408_13840.LogSpace
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Temporal Languages: NP Membership, Tetrachotomy (`thm:temp-main`), and Collapse

Completes Section 5.2 and the temporal appendix (`main.tex:426-433`, `821-849`):

* Repaired **Temporal NP Lemma** (`mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal`,
  `main.tex:821-826`): if the strictly-less strategy `∀^<` is optimal for Universal on a
  temporal language `B`, then `MC(B) ∈ NP`.
* **Corollary `cor:temporal-NP`** (`temporal_not_breaksOr_NP_or_coNPHard`, `main.tex:828-831`).
* **Theorem `thm:temp-main`** (`temporal_tetrachotomy`, `temporal_tetrachotomy_or`,
  `main.tex:430-433`, `835-837`): every temporal language has `MC(B)` in `L`, `NP`-complete,
  `coNP`-complete, or `PSPACE`-complete.
* **Temporal Collapse Proposition** (`isEqualityLanguage_of_strictlyLessOptimal`,
  `main.tex:841-848`): every temporal language on which `∀^<` is optimal is already an equality
  language.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

section TemporalMain

/-! ### Repaired Temporal NP Lemma (`main.tex:821-826`) -/

private def validTempWitness (kinds : List Bool) (w : List ℕ) : Bool :=
  decide (w.length = kinds.length) &&
    (kinds.zipIdx).all fun ki =>
      if ki.1 then true
      else (w.take ki.2).all fun wj => decide (w.getD ki.2 0 < wj)

private noncomputable def evalAtomTempAtIdx {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (idx : Fin v.count) (w : List ℕ) (args : List ℕ) : Bool :=
  let a := (v.symbol idx).1
  (Finset.univ : Finset (Fin a → Fin a)).toList.any fun t =>
    @decide (Structure.RelMap (v.symbol idx).2 (fun i => ((t i).1 : ℚ)))
      (Classical.propDecidable _) &&
    (List.finRange a).all fun i =>
      (List.finRange a).all fun j =>
        decide (w.getD (args.getD i.1 0) 0 < w.getD (args.getD j.1 0) 0) == decide (t i < t j)

private noncomputable def evalAtomTemp {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (w : List ℕ) (relIdx : ℕ) (args : List ℕ) : Bool :=
  (List.finRange v.count).foldr
    (fun idx acc => if decide (relIdx = idx.1) then evalAtomTempAtIdx v idx w args else acc)
    false

private theorem evalAtomTemp_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) (w : List ℕ) :
    ∀ {k : ℕ} (r : L.Relations k) (args : Fin k → ℕ),
      evalAtomTemp v w (v.index ⟨k, r⟩) (List.ofFn args) = true ↔
        Structure.RelMap r (fun i => (w.getD (args i) 0 : ℚ)) := by
  classical
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isTemporalLanguage_iff_orderIso_invariant.mp hTemp
  intro k r args
  let idx₀ : Fin v.count := ⟨v.index ⟨k, r⟩, v.index_lt ⟨k, r⟩⟩
  have hfold : ∀ (l : List (Fin v.count)),
      l.Nodup → idx₀ ∈ l →
      l.foldr
        (fun idx acc =>
          if decide (idx₀.1 = idx.1) then evalAtomTempAtIdx v idx w (List.ofFn args) else acc)
        false = evalAtomTempAtIdx v idx₀ w (List.ofFn args) := by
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
  have hred : evalAtomTemp v w (v.index ⟨k, r⟩) (List.ofFn args) =
      evalAtomTempAtIdx v idx₀ w (List.ofFn args) :=
    hfold (List.finRange v.count) (List.nodup_finRange _) (List.mem_finRange idx₀)
  rw [hred]
  have hsym : v.symbol idx₀ = ⟨k, r⟩ := by simp [idx₀, Vocabulary.index]
  have hcast : ∀ (s : Σ n, L.Relations n) (hs : v.symbol idx₀ = s) (args' : Fin s.1 → ℕ)
      (hargs : List.ofFn args' = List.ofFn args),
      evalAtomTempAtIdx v idx₀ w (List.ofFn args') = true ↔
        Structure.RelMap s.2 (fun i => (w.getD (args' i) 0 : ℚ)) := by
    rintro s hs
    cases hs
    intro args' _
    unfold evalAtomTempAtIdx
    simp only [List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
    have hget : ∀ i : Fin (v.symbol idx₀).1, (List.ofFn args').getD i.1 0 = args' i := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
      simp
    simp_rw [hget]
    constructor
    · rintro ⟨t, hrt, hpat⟩
      have hord : ∀ i j : Fin (v.symbol idx₀).1,
          ((t i).1 : ℚ) < ((t j).1 : ℚ) ↔
            (w.getD (args' i) 0 : ℚ) < (w.getD (args' j) 0 : ℚ) := fun i j => by
        rw [Nat.cast_lt, Nat.cast_lt]
        have h1 := decide_eq_decide.mp (hpat i j)
        exact h1.symm
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple
        (fun i => ((t i).1 : ℚ)) (fun i => (w.getD (args' i) 0 : ℚ)) hord
      have hcomp : (fun i => (w.getD (args' i) 0 : ℚ)) = σ ∘ (fun i => ((t i).1 : ℚ)) :=
        funext fun i => (hσ i).symm
      rw [hcomp]
      exact (hinv _ σ _).mpr hrt
    · intro hrel
      let vals : Finset ℕ := Finset.univ.image (fun i : Fin (v.symbol idx₀).1 => w.getD (args' i) 0)
      have hcard_le : vals.card ≤ (v.symbol idx₀).1 :=
        Finset.card_image_le.trans (by simp)
      let eV : Fin vals.card ≃o vals := vals.orderIsoOfFin rfl
      let t : Fin (v.symbol idx₀).1 → Fin (v.symbol idx₀).1 := fun i =>
        let rnk := eV.symm ⟨w.getD (args' i) 0, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨rnk.1, lt_of_lt_of_le rnk.2 hcard_le⟩
      have hord : ∀ i j : Fin (v.symbol idx₀).1,
          w.getD (args' i) 0 < w.getD (args' j) 0 ↔ t i < t j := fun i j => by
        dsimp only [t]
        rw [Fin.lt_def]
        change w.getD (args' i) 0 < w.getD (args' j) 0 ↔
          (eV.symm ⟨w.getD (args' i) 0, _⟩).1 < (eV.symm ⟨w.getD (args' j) 0, _⟩).1
        rw [← Fin.lt_def, eV.symm.lt_iff_lt]
        rfl
      have hordQ : ∀ i j : Fin (v.symbol idx₀).1,
          (w.getD (args' i) 0 : ℚ) < (w.getD (args' j) 0 : ℚ) ↔
            ((t i).1 : ℚ) < ((t j).1 : ℚ) := fun i j => by
        rw [Nat.cast_lt, Nat.cast_lt]
        exact hord i j
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple
        (fun i => (w.getD (args' i) 0 : ℚ)) (fun i => ((t i).1 : ℚ)) hordQ
      have hcomp : (fun i => ((t i).1 : ℚ)) = σ ∘ (fun i => (w.getD (args' i) 0 : ℚ)) :=
        funext fun i => (hσ i).symm
      refine ⟨t, ?_, fun i j => decide_eq_decide.mpr (hord i j)⟩
      rw [hcomp]
      exact (hinv _ σ _).mpr hrel
  exact hcast ⟨k, r⟩ hsym args rfl

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext h
  rwa [← this]

private theorem computableInPolyTime_listGetDBinT {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {n : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hn : ComputableInPolyTime n encIn encNat) (fallback : α) :
    ComputableInPolyTime (fun x => (l x).getD (n x) fallback) encIn encA := by
  have hmin : ComputableInPolyTime (fun x => min (l x).length (n x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' ((ComputableInPolyTime.length_list encA).comp hl) hn
  exact polyTime_congr (ComputableInPolyTime.listGetDWithInput hl hmin fallback) fun x => by
    by_cases hlt : n x < (l x).length
    · rw [Nat.min_eq_right (le_of_lt hlt)]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt)]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem?_eq_none le_rfl]

private theorem computableInPolyTime_allConstT {α γ : Type} {encIn : γ ↪ List Bool}
    (l : List α) (f : γ → α → Bool)
    (hf : ∀ a ∈ l, ComputableInPolyTime (fun x => f x a) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congr (ComputableInPolyTime.bool_and' h1 h2) fun x => by simp [List.all_cons]

private theorem computableInPolyTime_anyConstT {α γ : Type} {encIn : γ ↪ List Bool}
    (l : List α) (f : γ → α → Bool)
    (hf : ∀ a ∈ l, ComputableInPolyTime (fun x => f x a) encIn encBool) :
    ComputableInPolyTime (fun x => l.any (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const false
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congr (ComputableInPolyTime.bool_or' h1 h2) fun x => by simp [List.any_cons]

private theorem computableInPolyTime_validTempWitness :
    ComputableInPolyTime (fun p : List Bool × List ℕ => validTempWitness p.1 p.2)
      (encPair (encList encBool) (encList encNat)) encBool := by
  set encKW := encPair (encList encBool) (encList encNat)
  have hK : ComputableInPolyTime (fun p : List Bool × List ℕ => p.1) encKW (encList encBool) :=
    ComputableInPolyTime.fst _ _
  have hW : ComputableInPolyTime (fun p : List Bool × List ℕ => p.2) encKW (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hlenEq : ComputableInPolyTime (fun p : List Bool × List ℕ => decide (p.2.length =
    p.1.length))
      encKW encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list encNat).comp hW)
      ((ComputableInPolyTime.length_list encBool).comp hK)
  have hzip : ComputableInPolyTime (fun p : List Bool × List ℕ => p.1.zipIdx)
      encKW (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hK
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (Bool × ℕ) =>
        if q.2.1 then true else (q.1.2.take q.2.2).all fun wj => decide (q.1.2.getD q.2.2 0 < wj))
      (encPair encKW (encPair encBool encUnary)) encBool := by
    set encQ := encPair encKW (encPair encBool encUnary)
    have hqW : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (Bool × ℕ) => q.1.2)
        encQ (encList encNat) :=
      hW.comp (ComputableInPolyTime.fst _ _)
    have hqB : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (Bool × ℕ) => q.2.1)
        encQ encBool :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hqI : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (Bool × ℕ) => q.2.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have htake : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (Bool × ℕ) => q.1.2.take q.2.2)
        encQ (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput hqW hqI
    have hwi : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (Bool × ℕ) => q.1.2.getD q.2.2 0)
        encQ encNat :=
      ComputableInPolyTime.listGetDWithInput hqW hqI 0
    have hlt : ComputableInPolyTime
        (fun r : ((List Bool × List ℕ) × (Bool × ℕ)) × ℕ => decide (r.1.1.2.getD r.1.2.2 0 < r.2))
        (encPair encQ encNat) encBool :=
      ComputableInPolyTime.binary_lt'
        (hwi.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have hall : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (Bool × ℕ) =>
          (q.1.2.take q.2.2).all fun wj => decide (q.1.2.getD q.2.2 0 < wj))
        encQ encBool :=
      ComputableInPolyTime.allWithInput htake hlt
    exact hqB.ite (ComputableInPolyTime.const true) hall
  have hallZip : ComputableInPolyTime
      (fun p : List Bool × List ℕ =>
        p.1.zipIdx.all fun ki =>
          if ki.1 then true else (p.2.take ki.2).all fun wj => decide (p.2.getD ki.2 0 < wj))
      encKW encBool :=
    ComputableInPolyTime.allWithInput hzip hstep
  exact polyTime_congr (ComputableInPolyTime.bool_and' hlenEq hallZip) fun p => rfl

private theorem computableInPolyTime_evalAtomTemp {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℚ] :
    ComputableInPolyTime
      (fun q : List ℕ × (ℕ × List ℕ) => evalAtomTemp v q.1 q.2.1 q.2.2)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encBool := by
  set encW := encList encNat
  set encA := encPair encNat (encList encNat)
  set encQ := encPair encW encA
  have hW : ComputableInPolyTime (fun q : List ℕ × (ℕ × List ℕ) => q.1) encQ encW :=
    ComputableInPolyTime.fst _ _
  have hRel : ComputableInPolyTime (fun q : List ℕ × (ℕ × List ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hArgs : ComputableInPolyTime (fun q : List ℕ × (ℕ × List ℕ) => q.2.2) encQ (encList encNat)
    :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hAtIdx : ∀ idx : Fin v.count,
      ComputableInPolyTime
        (fun q : List ℕ × (ℕ × List ℕ) => evalAtomTempAtIdx v idx q.1 q.2.2)
        encQ encBool := by
    intro idx
    unfold evalAtomTempAtIdx
    refine computableInPolyTime_anyConstT _ _ fun t _ => ?_
    have harg (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime (fun q : List ℕ × (ℕ × List ℕ) => q.2.2.getD i.1 0) encQ encNat :=
      ComputableInPolyTime.listGetDWithInput hArgs
        (ComputableInPolyTime.const (encOut := encUnary) i.1) 0
    have hval (i : Fin (v.symbol idx).1) :
        ComputableInPolyTime (fun q : List ℕ × (ℕ × List ℕ) => q.1.getD (q.2.2.getD i.1 0) 0)
          encQ encNat :=
      computableInPolyTime_listGetDBinT hW (harg i) 0
    have hpat : ComputableInPolyTime
        (fun q : List ℕ × (ℕ × List ℕ) =>
          (List.finRange (v.symbol idx).1).all fun i =>
            (List.finRange (v.symbol idx).1).all fun j =>
              decide (q.1.getD (q.2.2.getD i.1 0) 0 < q.1.getD (q.2.2.getD j.1 0) 0) ==
                decide (t i < t j))
        encQ encBool := by
      refine computableInPolyTime_allConstT _ _ fun i _ =>
        computableInPolyTime_allConstT _ _ fun j _ => ?_
      have hlt := ComputableInPolyTime.binary_lt' (hval i) (hval j)
      exact polyTime_congr (ComputableInPolyTime.decide_eq' hlt
        (ComputableInPolyTime.const (decide (t i < t j)))) fun q => by simp
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.const (@decide
        (Structure.RelMap (v.symbol idx).2 (fun i => ((t i).1 : ℚ))) (Classical.propDecidable _)))
      hpat
  have hfold : ∀ (l : List (Fin v.count)),
      ComputableInPolyTime
        (fun q : List ℕ × (ℕ × List ℕ) =>
          l.foldr
            (fun idx acc => if decide (q.2.1 =
              idx.1) then evalAtomTempAtIdx v idx q.1 q.2.2 else acc)
            false)
        encQ encBool := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const false
    | cons idx l ih =>
      have hcond := ComputableInPolyTime.decide_eq' hRel (ComputableInPolyTime.const idx.1)
      exact polyTime_congr (hcond.ite (hAtIdx idx) ih) fun q => by simp [List.foldr_cons]
  exact hfold (List.finRange v.count)

/-- Repaired **Temporal NP Lemma** (`main.tex:821-826`): if `B` is a temporal language and the
strictly-less strategy `∀^<` is optimal for Universal on `B`, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal {L : Language.{0, 0}} (v : Vocabulary L)
    [L.Structure ℚ] (hTemp : IsTemporalLanguage L) (hOpt : StrictlyLessOptimal L) :
    MC L ℚ ∈ NP (encPEFSentence v) := by
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isTemporalLanguage_iff_orderIso_invariant.mp hTemp
  let check : PEFSentence L × List ℕ → Bool := fun p =>
    validTempWitness ((prenexKinds p.1).map qkindToBool) p.2 &&
      evalQFTokens (evalAtomTemp v p.2) ((prenexMatrix p.1).tokens v)
  have hcheck : ComputableInPolyTime check
      (encPair (encPEFSentence v) (encList encNat)) encBool := by
    have hs := ComputableInPolyTime.fst (encPEFSentence v) (encList encNat)
    have hw := ComputableInPolyTime.snd (encPEFSentence v) (encList encNat)
    have hpren := (computableInPolyTime_prenex (v := v)).comp hs
    have hkinds := (ComputableInPolyTime.fst _ _).comp hpren
    have hmat := (ComputableInPolyTime.snd _ _).comp hpren
    have hval := computableInPolyTime_validTempWitness.comp (hkinds.prod hw)
    have hev := computableInPolyTime_evalQFTokens hw hmat (computableInPolyTime_evalAtomTemp v)
    exact ComputableInPolyTime.bool_and' hval hev
  let p : Polynomial ℕ := Polynomial.C 3 * (Polynomial.X + 1) ^ 2
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.nat) hcheck
    (fun s w hw => ?_) (fun s hs => ?_)
  · -- Soundness: valid rank witness `w` induces a winning `RealizeLt` strategy!
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hval_and : validTempWitness kinds w = true ∧
        evalQFTokens (evalAtomTemp v w) ((prenexMatrix s).tokens v) = true := by
      simpa [check, kinds, Bool.and_eq_true] using hw
    have hwlen : w.length = q := by
      have h1 := (Bool.and_eq_true _ _).mp hval_and.1
      simpa [kinds, q] using of_decide_eq_true h1.1
    have hlt_univ : ∀ (i : ℕ), i < q → kinds.getD i false = false →
        ∀ j < i, w.getD i 0 < w.getD j 0 := by
      intro i hi hki j hj
      have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hval_and.1).2
      have hi_len : i < kinds.length := by simp [kinds]; omega
      have hmem : (kinds[i]'hi_len, i) ∈ kinds.zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hi_len], ?_⟩
        simp [List.getElem_zipIdx]
      have hgi : kinds[i]'hi_len = false := by
        have : kinds.getD i false = kinds[i]'hi_len := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
        exact this.symm.trans hki
      have hrow := hall _ hmem
      simp only [hgi, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hrow
      have hjmem : w[j]'(by omega) ∈ w.take i := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
      have hgj : w.getD j 0 = w[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hgj]
      exact hrow _ hjmem
    have hmat_true : (prenexMatrix s).Realize ℚ (fun i => (w.getD i 0 : ℚ)) := by
      have h1 : (prenexMatrix s).evalQF v (evalAtomTemp v w) = true := by
        simpa [evalQFTokens_tokens v _ (prenexMatrix_isQF s)] using hval_and.2
      exact (PEFFormula.evalQF_eq_true_iff v (evalAtomTemp v w)
        (fun r args => evalAtomTemp_eq_true_iff v hTemp w r args) (prenexMatrix_isQF s)).mp h1
    have hwalk : ∀ (rem t : ℕ), t + rem = q →
        ∀ ρ : ℕ → ℚ,
          (∀ i < t, ∀ j < t, ρ i < ρ j ↔ w.getD i 0 < w.getD j 0) →
          RealizeLt ((prenexPrefix s).drop t) (Finset.range t) (prenexMatrix s) ρ := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ hpat
        have htq : t = q := by omega
        have hdrop : (prenexPrefix s).drop t = [] := by
          rw [List.drop_eq_nil_iff]; simp [q, htq]
        rw [hdrop, realizeLt_nil]
        obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple
          (fun i : Fin q => (w.getD i.1 0 : ℚ)) (fun i : Fin q => ρ i.1) fun i j => by
          rw [Nat.cast_lt, ← hpat i.1 (by omega) j.1 (by omega)]
        have hcomp := (realize_comp_of_rel_inv σ.toEquiv (fun r a => hinv r σ a) (prenexMatrix s)
          (fun i => (w.getD i 0 : ℚ))).mpr hmat_true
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
        have hins : insert t (Finset.range t) = Finset.range (t + 1) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_range]; omega
        rw [hdrop, hget]
        cases hqk : (prenexKinds s)[t]'htk
        · -- Universal step: `w[t] < w[j]` for all `j < t`, matching `a < ρ j`!
          simp only [realizeLt_cons_all, hins]
          intro a ha
          have hkt : kinds.getD t false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem htk, Option.map_some, Option.getD_some, hqk]; rfl
          have hw_lt : ∀ j < t, w.getD t 0 < w.getD j 0 := hlt_univ t (by omega) hkt
          refine ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpat i hi' j hj'
          · subst j
            rw [Function.update_of_ne (by omega), Function.update_self]
            have h1 : ¬ ρ i < a := not_lt_of_ge (le_of_lt (ha i (Finset.mem_range.mpr hi')))
            have h2 : ¬ w.getD i 0 < w.getD t 0 := not_lt_of_ge (le_of_lt (hw_lt i hi'))
            exact iff_of_false h1 h2
          · subst i
            rw [Function.update_self, Function.update_of_ne (by omega)]
            exact iff_of_true (ha j (Finset.mem_range.mpr hj')) (hw_lt j hj')
          · subst i j; simp
        · -- Existential step: place `a : ℚ` in the exact `<`-cut of `w[t]` relative to
          -- `{w[j] | j < t}`.
          simp only [realizeLt_cons_ex, hins]
          by_cases hex : ∃ j < t, w.getD j 0 = w.getD t 0
          · obtain ⟨j₀, hj₀, hwj₀⟩ := hex
            refine ⟨ρ j₀, ih (t + 1) (by omega) (Function.update ρ t (ρ j₀)) fun i hi j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst hjEq
              rw [Function.update_of_ne (by omega), Function.update_self, ← hwj₀]
              exact hpat i hi' j₀ hj₀
            · subst hiEq
              rw [Function.update_self, Function.update_of_ne (by omega), ← hwj₀]
              exact hpat j₀ hj₀ j hj'
            · subst hiEq hjEq; simp
          · push Not at hex
            let Lset := ((Finset.range t).filter fun j => w.getD j 0 < w.getD t 0).image ρ
            let Uset := ((Finset.range t).filter fun j => w.getD t 0 < w.getD j 0).image ρ
            have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l < u := by
              intro l hl u hu
              obtain ⟨jl, hjl, rfl⟩ := Finset.mem_image.mp hl
              obtain ⟨ju, hju, rfl⟩ := Finset.mem_image.mp hu
              have hjl' := Finset.mem_filter.mp hjl
              have hju' := Finset.mem_filter.mp hju
              exact (hpat jl (Finset.mem_range.mp hjl'.1) ju (Finset.mem_range.mp hju'.1)).mpr
                (lt_trans hjl'.2 hju'.2)
            have ha_ex : ∃ a : ℚ, (∀ l ∈ Lset, l < a) ∧ (∀ u ∈ Uset, a < u) := by
              by_cases hL : Lset.Nonempty <;> by_cases hU : Uset.Nonempty
              · refine ⟨(Lset.max' hL + Uset.min' hU) / 2, fun l hl => ?_, fun u hu => ?_⟩
                · have := Finset.le_max' Lset l hl
                  have := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU); linarith
                · have := Finset.min'_le Uset u hu
                  have := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU); linarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hU
                refine ⟨Lset.max' hL + 1, fun l hl => ?_, fun u hu => by simp [hU] at hu⟩
                have := Finset.le_max' Lset l hl; linarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hL
                refine ⟨Uset.min' hU - 1, fun l hl => by simp [hL] at hl, fun u hu => ?_⟩
                have := Finset.min'_le Uset u hu; linarith
              · rw [Finset.not_nonempty_iff_eq_empty] at hL hU
                exact ⟨0, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
            obtain ⟨a, haL, haU⟩ := ha_ex
            refine ⟨a, ih (t + 1) (by omega) (Function.update ρ t a) fun i hi j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hiEq <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hjEq
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hpat i hi' j hj'
            · subst j
              rw [Function.update_of_ne (by omega), Function.update_self]
              by_cases hlt : w.getD i 0 < w.getD t 0
              · have hm : ρ i ∈ Lset := Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hlt⟩, rfl⟩
                exact iff_of_true (haL _ hm) hlt
              · have hgt : w.getD t 0 < w.getD i 0 :=
                  lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm (hex i hi'))
                have hm : ρ i ∈ Uset := Finset.mem_image.mpr
                  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', hgt⟩, rfl⟩
                exact iff_of_false (not_lt_of_ge (le_of_lt (haU _ hm))) hlt
            · subst i
              rw [Function.update_self, Function.update_of_ne (by omega)]
              by_cases hlt : w.getD t 0 < w.getD j 0
              · have hm : ρ j ∈ Uset := Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hlt⟩, rfl⟩
                exact iff_of_true (haU _ hm) hlt
              · have hgt : w.getD j 0 < w.getD t 0 :=
                  lt_of_le_of_ne (Nat.le_of_not_lt hlt) (hex j hj')
                have hm : ρ j ∈ Lset := Finset.mem_image.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hgt⟩, rfl⟩
                exact iff_of_false (not_lt_of_ge (le_of_lt (haL _ hm))) hlt
            · subst i j; simp
    change s.Models ℚ
    rw [models_prenex_iff (B := ℚ) s, ← hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)]
    intro ρ
    simpa only [List.drop_zero, Finset.range_zero] using
      hwalk q 0 (Nat.zero_add q) ρ fun _ hi => absurd hi (Nat.not_lt_zero _)
  · -- Completeness + quadratic witness length bound
    let kinds := (prenexKinds s).map qkindToBool
    let q := (prenexKinds s).length
    have hmod_lt : ModelsLt (prenexPrefix s) (prenexMatrix s) :=
      (hOpt (prenexPrefix s) (prenexMatrix s) (closed_prenex s)).mpr
        ((models_prenex_iff (B := ℚ) s).mp hs)
    have hextract : ∀ t : ℕ, t ≤ q →
        ∃ ρ : ℕ → ℚ,
          (∀ i < t, kinds.getD i false = false → ∀ j < i, ρ i < ρ j) ∧
          RealizeLt ((prenexPrefix s).drop t) (Finset.range t) (prenexMatrix s) ρ := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _),
          by simpa only [List.drop_zero, Finset.range_zero] using hmod_lt (fun _ => 0)⟩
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
        have hins : insert t (Finset.range t) = Finset.range (t + 1) := by
          ext z; simp only [Finset.mem_insert, Finset.mem_range]; omega
        rw [hdrop, hget] at hreal
        cases hqk : (prenexKinds s)[t]'htk
        · -- Universal step: choose `a < ρ j` for all `j < t`
          simp only [hqk, realizeLt_cons_all, hins] at hreal
          have ha_ex : ∃ a : ℚ, ∀ j ∈ Finset.range t, a < ρ j := by
            by_cases hne : (Finset.range t).Nonempty
            · refine ⟨((Finset.range t).image ρ).min' (hne.image ρ) - 1, fun j hj => ?_⟩
              have := Finset.min'_le ((Finset.range t).image ρ) (ρ j) (Finset.mem_image_of_mem ρ hj)
              linarith
            · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hne⟩
          obtain ⟨a, ha⟩ := ha_ex
          refine ⟨Function.update ρ t a, fun i hi hki j hj => ?_, hreal a ha⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hprev i hi' hki j hj
          · rw [Function.update_self, Function.update_of_ne (by omega)]
            exact ha j (Finset.mem_range.mpr hj)
        · -- Existential step: witness `a` from `RealizeLt`
          simp only [hqk, realizeLt_cons_ex, hins] at hreal
          obtain ⟨a, ha⟩ := hreal
          have hkt : kinds.getD t false = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : t < (prenexKinds s).length),
              Option.map_some, Option.getD_some, hqk]; rfl
          refine ⟨Function.update ρ t a, fun i hi hki j hj => ?_, ha⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hprev i hi' hki j hj
          · rw [hkt] at hki; exact absurd hki (by decide)
    obtain ⟨ρ, hρ_univ, hreal_end⟩ := hextract q le_rfl
    have hdrop_q : (prenexPrefix s).drop q = [] := by
      rw [List.drop_eq_nil_iff]; simp [q]
    rw [hdrop_q, realizeLt_nil] at hreal_end
    -- Compress `ρ 0, ..., ρ (q - 1)` to natural-number ranks `< q`
    let S : Finset ℚ := (Finset.range q).image ρ
    let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
    have hScard : S.card ≤ q := Finset.card_image_le.trans (by simp)
    let rankOf (i : ℕ) : ℕ :=
      if h : i < q then
        (eS.symm ⟨ρ i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩⟩).1
      else 0
    let w : List ℕ := (List.range q).map rankOf
    have hwlen : w.length = q := by simp [w]
    have hw_get : ∀ i < q, w.getD i 0 = rankOf i := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hi]), Option.getD_some]
      simp [w]
    have hw_lt_iff : ∀ i < q, ∀ j < q, w.getD i 0 < w.getD j 0 ↔ ρ i < ρ j := fun i hi j hj => by
      rw [hw_get i hi, hw_get j hj]
      simp only [rankOf, hi, hj, ↓reduceDIte]
      rw [← Fin.lt_def, eS.symm.lt_iff_lt]
      rfl
    have hw_val : validTempWitness kinds w = true := by
      unfold validTempWitness
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (by simpa [kinds, q] using hwlen), ?_⟩
      rw [List.all_eq_true]
      intro ki hki
      rw [List.mem_iff_getElem] at hki
      obtain ⟨i, hi, rfl⟩ := hki
      have hiq : i < q := by simpa [kinds, q] using hi
      simp only [List.getElem_zipIdx, zero_add]
      cases hki' : kinds[i]'(by simpa [List.length_zipIdx] using hi)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
        intro wj hwj
        rw [List.mem_iff_getElem] at hwj
        obtain ⟨j, hj, rfl⟩ := hwj
        have hji : j < i := by simp [List.length_take, hwlen] at hj; omega
        have hgj : (w.take i)[j]'hj = w.getD j 0 := by
          rw [List.getElem_take, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hgj, hw_lt_iff i hiq j (lt_trans hji hiq)]
        refine hρ_univ i hiq ?_ j hji
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [List.length_zipIdx] using hi), Option.getD_some, hki']
      · simp
    have hw_mat : evalQFTokens (evalAtomTemp v w) ((prenexMatrix s).tokens v) = true := by
      rw [evalQFTokens_tokens v _ (prenexMatrix_isQF s),
        PEFFormula.evalQF_eq_true_iff (ρ := fun i => (w.getD i 0 : ℚ)) v (evalAtomTemp v w)
          (fun r args => evalAtomTemp_eq_true_iff v hTemp w r args)
          (prenexMatrix_isQF s)]
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple
        (fun i : Fin q => ρ i.1) (fun i : Fin q => (w.getD i.1 0 : ℚ)) fun i j => by
        rw [Nat.cast_lt, hw_lt_iff i.1 i.2 j.1 j.2]
      have htr := (realize_comp_of_rel_inv σ.toEquiv (fun r a => hinv r σ a)
        (prenexMatrix s) ρ).mpr hreal_end
      refine ((prenexMatrix s).realize_congr fun z hz => ?_).mp htr
      have hzq : z < q := prenexMatrix_freeVars_lt s z hz
      simpa using hσ ⟨z, hzq⟩
    have hw_enc_le : (encList encNat w).length ≤ p.eval (encPEFSentence v s).length := by
      have hbound_elem : ∀ x ∈ w, (encNat x).length ≤ q + 1 := fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hiq : i < q := List.mem_range.mp hi
        have hxle : rankOf i ≤ q := by
          simp only [rankOf, hiq, ↓reduceDIte]
          exact le_of_lt (lt_of_lt_of_le (eS.symm _).2 hScard)
        exact (length_encNat_le_log2 hxle).trans (Nat.add_le_add_right (Nat.log2_le_self q) 1)
      have hlen_list : ∀ l : List ℕ, (∀ x ∈ l, (encNat x).length ≤ q + 1) →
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
      have hq_le : q ≤ (encPEFSentence v s).length := by
        calc q = (prenexKinds s).length := rfl
          _ ≤ s.formula.size := prenexKinds_length_le s
          _ ≤ (encPEFSentence v s).length := size_le_encPEFSentence v s
      have h1 := hlen_list w hbound_elem
      rw [hwlen] at h1
      have hpval : p.eval (encPEFSentence v s).length =
          3 * ((encPEFSentence v s).length + 1) ^ 2 := by
        simp [p]
      rw [hpval]
      nlinarith
    exact ⟨w, by simp [check, kinds, hw_val, hw_mat], hw_enc_le⟩

/-! ### `cor:temporal-NP`, `thm:temp-main`, and Temporal Collapse Proposition -/

/-- **Corollary `cor:temporal-NP`** (`main.tex:828-831`): for every temporal language `B`, either
`∨` does not break on `B` and `MC(B) ∈ NP`, or `MC(B)` is `coNP`-hard. -/
theorem temporal_not_breaksOr_NP_or_coNPHard {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) [L.Structure ℚ] (hTemp : IsTemporalLanguage L) :
    (¬ BreaksOr L ℚ ∧ MC L ℚ ∈ NP (encPEFSentence v)) ∨
      coNPHard (encPEFSentence v) (MC L ℚ) := by
  by_cases hOr : BreaksOr L ℚ
  · exact Or.inr (coNPHard_MC_of_breaksOr v hOr)
  · exact Or.inl ⟨hOr, mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal v hTemp
      ((strictlyLessOptimal_iff_not_breaksOr hTemp).mpr hOr)⟩

/-- **Theorem `thm:temp-main`** (`main.tex:430-433`, `835-837`, 4-way classification by `∧`/`∨`):
for every temporal language `B` over a finite relational vocabulary `v`:
* neither breaks: `MC(B) ∈ L`;
* only `∧` breaks: `MC(B)` is `NP`-complete;
* only `∨` breaks: `MC(B)` is `coNP`-complete;
* both break: `MC(B)` is `PSPACE`-complete. -/
theorem temporal_tetrachotomy {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [S : L.Structure ℚ] (hTemp : IsTemporalLanguage L) :
    (¬ BreaksAnd L ℚ ∧ ¬ BreaksOr L ℚ → MC L ℚ ∈ Cslib.Complexity.L (encPEFSentence v)) ∧
    (BreaksAnd L ℚ ∧ ¬ BreaksOr L ℚ → NPComplete (encPEFSentence v) (MC L ℚ)) ∧
    (¬ BreaksAnd L ℚ ∧ BreaksOr L ℚ → coNPComplete (encPEFSentence v) (MC L ℚ)) ∧
    (BreaksAnd L ℚ ∧ BreaksOr L ℚ → PSPACEComplete (encPEFSentence v) (MC L ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hAnd, hOr⟩
    exact mem_L_MC_of_not_breaksAnd_not_breaksOr v hAnd hOr
  · rintro ⟨hAnd, hOr⟩
    exact ⟨mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal v hTemp
      ((strictlyLessOptimal_iff_not_breaksOr hTemp).mpr hOr),
      npHard_MC_of_breaksAnd v hAnd⟩
  · rintro ⟨hAnd, hOr⟩
    have hDualOr : ¬ @BreaksOr L ℚ (@dualStructure L _ ℚ S) :=
      fun h => hAnd ((breaksOr_dual_iff (L := L) (B := ℚ)).mp h)
    have hDualNP : @MC L ℚ (@dualStructure L _ ℚ S) ∈ NP (encPEFSentence v) :=
      @mem_NP_MC_of_isTemporalLanguage_strictlyLessOptimal L v (@dualStructure L _ ℚ S)
        (isTemporalLanguage_dual hTemp)
        ((@strictlyLessOptimal_iff_not_breaksOr L (@dualStructure L _ ℚ S)
          (isTemporalLanguage_dual hTemp)).mpr hDualOr)
    have hco : MC L ℚ ∈ coNP (encPEFSentence v) := by
      have h := (@mem_NP_MC_iff_mem_coNP_dual L _ v ℚ _ (@dualStructure L _ ℚ S)).mp hDualNP
      rwa [dualStructure_dualStructure] at h
    exact ⟨hco, coNPHard_MC_of_breaksOr v hOr⟩
  · rintro ⟨hAnd, hOr⟩
    exact ⟨mem_PSPACE_MC_of_isTemporalLanguage v hTemp,
      pspaceHard_MC_of_breaksAnd_breaksOr v hAnd hOr⟩

/-- Disjunctive form of **Theorem `thm:temp-main`** (`main.tex:430-433`, `835-837`). -/
theorem temporal_tetrachotomy_or {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [L.Structure ℚ] (hTemp : IsTemporalLanguage L) :
    MC L ℚ ∈ Cslib.Complexity.L (encPEFSentence v) ∨
      NPComplete (encPEFSentence v) (MC L ℚ) ∨
      coNPComplete (encPEFSentence v) (MC L ℚ) ∨
      PSPACEComplete (encPEFSentence v) (MC L ℚ) := by
  have h := temporal_tetrachotomy v hTemp
  by_cases hAnd : BreaksAnd L ℚ <;> by_cases hOr : BreaksOr L ℚ
  · exact Or.inr (Or.inr (Or.inr (h.2.2.2 ⟨hAnd, hOr⟩)))
  · exact Or.inr (Or.inl (h.2.1 ⟨hAnd, hOr⟩))
  · exact Or.inr (Or.inr (Or.inl (h.2.2.1 ⟨hAnd, hOr⟩)))
  · exact Or.inl (h.1 ⟨hAnd, hOr⟩)

/-- **Temporal Collapse Proposition** (`main.tex:841-848`): every temporal language `B` on which
the strictly-less strategy `∀^<` is optimal for Universal is already an equality language
(a first-order reduct of `(ℚ; =)`). -/
theorem isEqualityLanguage_of_strictlyLessOptimal {L : Language.{0, 0}} [L.Structure ℚ]
    (hTemp : IsTemporalLanguage L) (hOpt : StrictlyLessOptimal L) :
    IsEqualityLanguage L := by
  classical
  have hinv : ∀ {n : ℕ} (r : L.Relations n) (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a :=
    isTemporalLanguage_iff_orderIso_invariant.mp hTemp
  have hnotOr : ¬ BreaksOr L ℚ := (strictlyLessOptimal_iff_not_breaksOr hTemp).mp hOpt
  rw [isEqualityLanguage_iff_perm_invariant]
  -- Clean version with explicit `n = 0` guard:
  intro n r σ a
  have hdir : ∀ (τ : Equiv.Perm ℚ) (b : Fin n → ℚ),
      Structure.RelMap r b → Structure.RelMap r (τ ∘ b) := by
    intro τ b hrb
    by_cases hn : n = 0
    · subst hn
      have : τ ∘ b = b := funext fun i => Fin.elim0 i
      rwa [this]
    · let vals : Finset ℚ := Finset.univ.image b
      let d := vals.card
      have hd_pos : 0 < d := Finset.card_pos.mpr
        ⟨b ⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_image.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
          Finset.mem_univ _, rfl⟩⟩
      let eVals : Fin d ≃o vals := vals.orderIsoOfFin rfl
      let v : Fin d → ℚ := fun j => (eVals j).1
      let cls : Fin n → Fin d := fun i =>
        eVals.symm ⟨b i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      have hv_mono : StrictMono v := fun i j hij => eVals.lt_iff_lt.mpr hij
      have hcls_val : ∀ i : Fin n, v (cls i) = b i := fun i => by simp [v, cls]
      -- Compress `τ ∘ v` to order-equivalent targets `w j := topV + 1 + rank (τ (v j))`
      let Tvals : Finset ℚ := Finset.univ.image (fun j : Fin d => τ (v j))
      let eT : Fin Tvals.card ≃o Tvals := Tvals.orderIsoOfFin rfl
      let topV : ℚ := v ⟨d - 1, by omega⟩
      let w : Fin d → ℚ := fun j =>
        topV + 1 + ((eT.symm ⟨τ (v j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩).1 : ℚ)
      have hv_le_top : ∀ j : Fin d, v j ≤ topV := fun j => by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.2) with h | h
        · have hj : j = ⟨d - 1, by omega⟩ := Fin.ext h
          rw [hj]
        · exact le_of_lt (hv_mono h)
      have hv_lt_w : ∀ j₁ j₂ : Fin d, v j₁ < w j₂ := fun j₁ j₂ => by
        have hle := hv_le_top j₁
        have hnn : (0 : ℚ) ≤
            ((eT.symm ⟨τ (v j₂), Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩).1 : ℚ) :=
          Nat.cast_nonneg _
        dsimp only [w]; linarith
      have hw_ord : ∀ j₁ j₂ : Fin d, w j₁ < w j₂ ↔ τ (v j₁) < τ (v j₂) := fun j₁ j₂ => by
        dsimp only [w]
        constructor
        · intro hlt
          have hq :
              ((eT.symm ⟨τ (v j₁), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩⟩).1 : ℚ) <
              ((eT.symm ⟨τ (v j₂), Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩).1 : ℚ) := by
            linarith
          exact (eT.symm.lt_iff_lt).mp (Fin.lt_def.mpr (Nat.cast_lt.mp hq))
        · intro hlt
          have hfin : eT.symm ⟨τ (v j₁), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩⟩ <
              eT.symm ⟨τ (v j₂), Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩ :=
            eT.symm.lt_iff_lt.mpr hlt
          have hq : ((eT.symm ⟨τ (v j₁), _⟩).1 : ℚ) < ((eT.symm ⟨τ (v j₂), _⟩).1 : ℚ) :=
            Nat.cast_lt.mpr (Fin.lt_def.mp hfin)
          linarith
      -- Left-to-right induction replacing `v k` by `w k` (`k = 0, ..., d - 1`):
      let stepVec (k : ℕ) : Fin d → ℚ := fun j => if j.1 < k then w j else v j
      have hstep : ∀ k : ℕ, k ≤ d → Structure.RelMap r (fun i => stepVec k (cls i)) := by
        intro k
        induction k with
        | zero =>
          intro _
          have heq : (fun i => stepVec 0 (cls i)) = b := funext fun i => by
            simp [stepVec, hcls_val]
          rwa [heq]
        | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          -- At step `k`, `v ⟨k, hk⟩` is strictly less than every OTHER entry of `stepVec k`!
          let φ : PEFFormula L := .rel r (fun i => (cls i).1)
          let otherIdx : List (Fin d) := (List.finRange d).filter fun j => decide (j.1 ≠ k)
          let zs : Fin otherIdx.length → ℕ := fun idx => (otherIdx[idx.1]'idx.2).1
          let ρ : ℕ → ℚ := fun m => if h : m < d then stepVec k ⟨m, h⟩ else 0
          have hfree : φ.freeVars ⊆ insert k (Finset.univ.image zs) := by
            intro z hz
            simp only [φ, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
              true_and] at hz
            obtain ⟨i, rfl⟩ := hz
            by_cases hik : (cls i).1 = k
            · exact hik ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
              have hmem : cls i ∈ otherIdx := List.mem_filter.mpr
                ⟨List.mem_finRange _, decide_eq_true hik⟩
              obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem hmem
              exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, congrArg Fin.val hidxEq⟩
          have hlt_min : ∀ idx : Fin otherIdx.length, v ⟨k, hk⟩ < ρ (zs idx) := by
            intro idx
            let j : Fin d := otherIdx[idx.1]'idx.2
            have hjmem : j ∈ otherIdx := List.getElem_mem idx.2
            have hjne : j.1 ≠ k := of_decide_eq_true (List.mem_filter.mp hjmem).2
            have hρj : ρ (zs idx) = stepVec k j := by simp [ρ, zs, j, j.2]
            rw [hρj]
            dsimp only [stepVec]
            by_cases hjk : j.1 < k
            · simp only [hjk, ↓reduceIte]; exact hv_lt_w ⟨k, hk⟩ j
            · simp only [hjk, ↓reduceIte]
              exact hv_mono (show (⟨k, hk⟩ : Fin d) < j from Fin.lt_def.mpr (by dsimp; omega))
          have hlt_all : ∀ a' : ℚ, (∀ idx : Fin otherIdx.length, a' < ρ (zs idx)) →
              φ.Realize ℚ (Function.update ρ k a') := by
            intro a' ha'
            -- `(stepVec k with k ↦ a')` has the EXACT same strict order as `stepVec k`!
            let tup₁ : Fin d → ℚ := stepVec k
            let tup₂ : Fin d → ℚ := fun j => if j.1 = k then a' else stepVec k j
            have hord_step : ∀ j₁ j₂ : Fin d, tup₁ j₁ < tup₁ j₂ ↔ tup₂ j₁ < tup₂ j₂ := by
              intro j₁ j₂
              by_cases h1 : j₁.1 = k <;> by_cases h2 : j₂.1 = k
              · have heq : j₁ = j₂ := Fin.ext (h1.trans h2.symm)
                subst heq; simp
              · have hm₂ : j₂ ∈ otherIdx := List.mem_filter.mpr
                  ⟨List.mem_finRange _, decide_eq_true h2⟩
                obtain ⟨idx₂, hidx₂, hidxEq₂⟩ := List.getElem_of_mem hm₂
                have hρ₂ : ρ (zs ⟨idx₂, hidx₂⟩) = stepVec k j₂ := by
                  simp [ρ, zs, hidxEq₂, j₂.2]
                have hlt1 : tup₁ j₁ < tup₁ j₂ := by
                  have hj1 : j₁ = ⟨k, hk⟩ := Fin.ext h1
                  rw [hj1]; dsimp only [tup₁, stepVec]; simp only [lt_irrefl, ↓reduceIte]
                  have := hlt_min ⟨idx₂, hidx₂⟩; rwa [hρ₂] at this
                have hlt2 : tup₂ j₁ < tup₂ j₂ := by
                  simp only [tup₂, h1, h2, ↓reduceIte]
                  have := ha' ⟨idx₂, hidx₂⟩; rwa [hρ₂] at this
                simp [hlt1, hlt2]
              · have hm₁ : j₁ ∈ otherIdx := List.mem_filter.mpr
                  ⟨List.mem_finRange _, decide_eq_true h1⟩
                obtain ⟨idx₁, hidx₁, hidxEq₁⟩ := List.getElem_of_mem hm₁
                have hρ₁ : ρ (zs ⟨idx₁, hidx₁⟩) = stepVec k j₁ := by
                  simp [ρ, zs, hidxEq₁, j₁.2]
                have hlt1 : tup₁ j₂ < tup₁ j₁ := by
                  have hj2 : j₂ = ⟨k, hk⟩ := Fin.ext h2
                  rw [hj2]; dsimp only [tup₁, stepVec]; simp only [lt_irrefl, ↓reduceIte]
                  have := hlt_min ⟨idx₁, hidx₁⟩; rwa [hρ₁] at this
                have hlt2 : tup₂ j₂ < tup₂ j₁ := by
                  simp only [tup₂, h1, h2, ↓reduceIte]
                  have := ha' ⟨idx₁, hidx₁⟩; rwa [hρ₁] at this
                simp [not_lt_of_ge (le_of_lt hlt1), not_lt_of_ge (le_of_lt hlt2)]
              · simp [tup₁, tup₂, h1, h2]
            obtain ⟨g, hg⟩ := exists_orderIso_rat_map_tuple tup₁ tup₂ hord_step
            have hcomp : (fun i : Fin n => Function.update ρ k a' (cls i).1) =
                g ∘ (fun i : Fin n => stepVec k (cls i)) := by
              funext i
              have hgi := hg (cls i)
              dsimp only [tup₁, tup₂] at hgi
              by_cases hik : (cls i).1 = k
              · simp only [hik, ↓reduceIte] at hgi
                rw [hik, Function.update_self, Function.comp_apply, hgi]
              · simp only [hik, ↓reduceIte] at hgi
                rw [Function.update_of_ne hik, Function.comp_apply, hgi]
                simp only [ρ, (cls i).2, ↓reduceDIte, Fin.eta]
            change Structure.RelMap r (fun i => Function.update ρ k a' (cls i).1)
            rw [hcomp]
            exact (hinv r g _).mpr hprev
          -- Since `¬ BreaksOr L ℚ`, `lem:temp-1` implies `∀ a', φ.Realize ℚ (update ρ k a')`!
          have hall_a' : ∀ a' : ℚ, φ.Realize ℚ (Function.update ρ k a') := by
            by_contra hnot
            exact hnotOr (breaksOr_of_all_ne_lt_single hTemp otherIdx.length k zs φ hfree
              ⟨ρ, hlt_all, hnot⟩)
          have hwk := hall_a' (w ⟨k, hk⟩)
          have hvec : (fun i : Fin n => Function.update ρ k (w ⟨k, hk⟩) (cls i).1) =
              fun i => stepVec (k + 1) (cls i) := by
            funext i
            dsimp only [stepVec]
            by_cases hik : (cls i).1 = k
            · have hiEq : cls i = ⟨k, hk⟩ := Fin.ext hik
              rw [hik, Function.update_self, ite_eq_left (Nat.lt_succ_self k), hiEq]
            · have hiff : (cls i).1 < k + 1 ↔ (cls i).1 < k := by omega
              rw [Function.update_of_ne hik]
              simp only [ρ, (cls i).2, ↓reduceDIte, Fin.eta, stepVec, hiff]
          change Structure.RelMap r (fun i => Function.update ρ k (w ⟨k, hk⟩) (cls i).1) at hwk
          rwa [hvec] at hwk
      -- Finally, `stepVec d = w` is order-isomorphic to `τ ∘ v`, yielding `R (τ ∘ b)`!
      have hwd : Structure.RelMap r (fun i => w (cls i)) := by
        have h1 := hstep d le_rfl
        have heq : (fun i => stepVec d (cls i)) = fun i => w (cls i) := funext fun i => by
          simp [stepVec, (cls i).2]
        rwa [heq] at h1
      obtain ⟨g, hg⟩ := exists_orderIso_rat_map_tuple w (fun j => τ (v j)) hw_ord
      have hcomp : τ ∘ b = g ∘ (fun i => w (cls i)) := funext fun i => by
        simp [hg (cls i), hcls_val i]
      rw [hcomp]
      exact (hinv r g _).mpr hwd
  exact ⟨fun h => by
      have h1 := hdir σ.symm (σ ∘ a) h
      have h2 : σ.symm ∘ (σ ∘ a) = a := funext fun i => by simp
      rwa [h2] at h1,
    fun h => hdir σ a h⟩

end TemporalMain

/-! ### Counterexample to literal "all-different" wording on `(ℚ; ≤)` (`main.tex:817-826`) -/

section RatLeCounterexample

/-- On `(ℚ; ≤)`, the **all-different** strategy `∀^≠` IS optimal for Universal, yet `(ℚ; ≤)`
breaks BOTH `∧` and `∨`. This refutes the literal "all-different strategy" wording in the
Temporal Corollary (`main.tex:817-819`) and shows that the Temporal NP Lemma (`main.tex:821-826`)
requires the repaired hypothesis `StrictlyLessOptimal` (`∀^<`). -/
theorem allDiff_optimal_ratLe_and_breaksOr :
    @IsTemporalLanguage Language.order orderRatStructure ∧
    @AllDiffOptimal Language.order ℚ orderRatStructure ∧
    @BreaksOr Language.order ℚ orderRatStructure ∧
    @BreaksAnd Language.order ℚ orderRatStructure := by
  let _ : Language.order.Structure ℚ := orderRatStructure
  have hTemp : IsTemporalLanguage Language.order :=
    isTemporalLanguage_iff_orderIso_invariant.mpr fun r σ a => by
      cases r; exact σ.le_iff_le
  have hmono : ∀ (φ : PEFFormula Language.order) (ρ₁ ρ₂ : ℕ → ℚ),
      (∀ x ∈ φ.freeVars, ∀ y ∈ φ.freeVars, ρ₁ x ≤ ρ₁ y → ρ₂ x ≤ ρ₂ y) →
      φ.Realize ℚ ρ₁ → φ.Realize ℚ ρ₂ := by
    intro φ
    induction φ with
    | rel r args =>
      intro ρ₁ ρ₂ h h1
      cases r
      have hfv (i : Fin 2) :
          args i ∈ (PEFFormula.rel (L := Language.order)
            (orderRel.le : Language.order.Relations 2) args).freeVars :=
        (PEFFormula.freeVars_rel (L := Language.order)
          (orderRel.le : Language.order.Relations 2) args) ▸
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact h (args 0) (hfv 0) (args 1) (hfv 1) h1
    | and φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h ⟨h1, h2⟩
      exact ⟨ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx]) y
        (by simp [hy])) h1,
        ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx]) y
        (by simp [hy])) h2⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h h12
      rcases h12 with h1 | h2
      · exact Or.inl (ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx]) y
          (by simp [hy])) h1)
      · exact Or.inr (ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx]) y
          (by simp [hy])) h2)
    | all x φ ih =>
      intro ρ₁ ρ₂ h h1 a
      let S := φ.freeVars.erase x
      let Lset := (S.filter fun y => ρ₂ y < a).image ρ₁
      let Uset := (S.filter fun y => a ≤ ρ₂ y).image ρ₁
      have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l < u := by
        intro l hl u hu
        obtain ⟨yl, hyl, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨yu, hyu, rfl⟩ := Finset.mem_image.mp hu
        have hyl' := Finset.mem_filter.mp hyl
        have hyu' := Finset.mem_filter.mp hyu
        by_contra hge
        have hle := h yu hyu'.1 yl hyl'.1 (le_of_not_gt hge)
        linarith [hyl'.2, hyu'.2]
      have hex : ∃ a₁ : ℚ, (∀ l ∈ Lset, l < a₁) ∧ (∀ u ∈ Uset, a₁ < u) := by
        by_cases hL : Lset.Nonempty <;> by_cases hU : Uset.Nonempty
        · refine ⟨(Lset.max' hL + Uset.min' hU) / 2, fun l hl => ?_, fun u hu => ?_⟩
          · have h1 := Finset.le_max' Lset l hl
            have h2 := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU)
            linarith
          · have h1 := Finset.min'_le Uset u hu
            have h2 := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU)
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          refine ⟨Lset.max' hL + 1, fun l hl => ?_, fun u hu => by simp [hU] at hu⟩
          have := Finset.le_max' Lset l hl; linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hL
          refine ⟨Uset.min' hU - 1, fun l hl => by simp [hL] at hl, fun u hu => ?_⟩
          have := Finset.min'_le Uset u hu; linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hL hU
          exact ⟨0, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
      obtain ⟨a₁, haL, haU⟩ := hex
      refine ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x a) (fun y hy z hz hle => ?_) (h1 a₁)
      by_cases hyx : y = x <;> by_cases hzx : z = x
      · subst hyx hzx; simp
      · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hle ⊢
        have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzx, hz⟩
        by_contra hlt
        have hzL : ρ₁ z ∈ Lset :=
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, not_le.mp hlt⟩, rfl⟩
        linarith [haL _ hzL]
      · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hle ⊢
        have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyx, hy⟩
        by_contra hlt
        have hyU : ρ₁ y ∈ Uset := Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hyS, le_of_lt (not_le.mp hlt)⟩, rfl⟩
        linarith [haU _ hyU]
      · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hle ⊢
        exact h y (by simp [hyx, hy]) z (by simp [hzx,
          hz]) hle
    | ex x φ ih =>
      intro ρ₁ ρ₂ h ⟨a₁, ha₁⟩
      let S := φ.freeVars.erase x
      let Lset := (S.filter fun y => ρ₁ y ≤ a₁).image ρ₂
      let Uset := (S.filter fun y => a₁ ≤ ρ₁ y).image ρ₂
      have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l ≤ u := by
        intro l hl u hu
        obtain ⟨yl, hyl, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨yu, hyu, rfl⟩ := Finset.mem_image.mp hu
        have hyl' := Finset.mem_filter.mp hyl
        have hyu' := Finset.mem_filter.mp hyu
        exact h yl hyl'.1 yu hyu'.1 (le_trans hyl'.2 hyu'.2)
      have hex : ∃ a₂ : ℚ, (∀ l ∈ Lset, l ≤ a₂) ∧ (∀ u ∈ Uset, a₂ ≤ u) := by
        by_cases hL : Lset.Nonempty
        · refine ⟨Lset.max' hL, fun l hl => Finset.le_max' Lset l hl,
            fun u hu => hLU _ (Finset.max'_mem Lset hL) u hu⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hL
          by_cases hU : Uset.Nonempty
          · exact ⟨Uset.min' hU, fun l hl => by simp [hL] at hl,
            fun u hu => Finset.min'_le Uset u hu⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hU
            exact ⟨0, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
      obtain ⟨a₂, haL, haU⟩ := hex
      refine ⟨a₂, ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
        (fun y hy z hz hle => ?_) ha₁⟩
      by_cases hyx : y = x <;> by_cases hzx : z = x
      · subst hyx hzx; simp
      · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hle ⊢
        exact haU (ρ₂ z) (Finset.mem_image.mpr
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hz⟩, hle⟩, rfl⟩)
      · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hle ⊢
        exact haL (ρ₂ y) (Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hy⟩, hle⟩, rfl⟩)
      · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hle ⊢
        exact h y (by simp [hyx, hy]) z (by simp [hzx,
          hz]) hle
  have hstep : ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula Language.order),
      (applyPrefix qs φ).freeVars ⊆ played →
      ∀ ρ₁ ρ₂ : ℕ → ℚ,
        (∀ x ∈ played, ∀ y ∈ played, ρ₁ x ≤ ρ₁ y → ρ₂ x ≤ ρ₂ y) →
        RealizeAllDiff ℚ qs played φ ρ₁ → (applyPrefix qs φ).Realize ℚ ρ₂ := by
    intro qs
    induction qs with
    | nil =>
      intro played φ hsub ρ₁ ρ₂ hinv h1
      exact hmono φ ρ₁ ρ₂ (fun x hx y hy => hinv x (hsub hx) y (hsub hy)) h1
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      intro played φ hsub ρ₁ ρ₂ hinv h1
      have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x played := fun z hz => by
        by_cases hzx : z = x
        · subst hzx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub (by
            cases qk <;> simp [hzx, hz]))
      cases qk with
      | all =>
        simp only [applyPrefix_cons_all, PEFFormula.realize_all]
        intro a₂
        let Lset := (played.filter fun y => ρ₂ y < a₂).image ρ₁
        let Uset := (played.filter fun y => a₂ ≤ ρ₂ y).image ρ₁
        have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l < u := by
          intro l hl u hu
          obtain ⟨yl, hyl, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨yu, hyu, rfl⟩ := Finset.mem_image.mp hu
          have hyl' := Finset.mem_filter.mp hyl
          have hyu' := Finset.mem_filter.mp hyu
          by_contra hge
          have hle := hinv yu hyu'.1 yl hyl'.1 (le_of_not_gt hge)
          linarith [hyl'.2, hyu'.2]
        have hex : ∃ a₁ : ℚ, (∀ l ∈ Lset, l < a₁) ∧ (∀ u ∈ Uset, a₁ < u) := by
          by_cases hL : Lset.Nonempty <;> by_cases hU : Uset.Nonempty
          · refine ⟨(Lset.max' hL + Uset.min' hU) / 2, fun l hl => ?_, fun u hu => ?_⟩
            · have := Finset.le_max' Lset l hl
              have := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU); linarith
            · have := Finset.min'_le Uset u hu
              have := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU); linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hU
            refine ⟨Lset.max' hL + 1, fun l hl => ?_, fun u hu => by simp [hU] at hu⟩
            have := Finset.le_max' Lset l hl; linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hL
            refine ⟨Uset.min' hU - 1, fun l hl => by simp [hL] at hl, fun u hu => ?_⟩
            have := Finset.min'_le Uset u hu; linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hL hU
            exact ⟨0, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
        obtain ⟨a₁, haL, haU⟩ := hex
        have hfresh : ∀ y ∈ played, a₁ ≠ ρ₁ y := fun y hy heq => by
          by_cases hlt : ρ₂ y < a₂
          · have hmem : ρ₁ y ∈ Lset :=
              Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩, rfl⟩
            linarith [haL _ hmem]
          · have hmem : ρ₁ y ∈ Uset := Finset.mem_image.mpr
              ⟨y, Finset.mem_filter.mpr ⟨hy, le_of_not_gt hlt⟩, rfl⟩
            linarith [haU _ hmem]
        refine ih (insert x played) φ hsub' (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
          (fun y hy z hz hle => ?_) (h1 a₁ hfresh)
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hle ⊢
          have hzP : z ∈ played := (Finset.mem_insert.mp hz).resolve_left hzx
          by_contra hlt
          have hzL : ρ₁ z ∈ Lset := Finset.mem_image.mpr
            ⟨z, Finset.mem_filter.mpr ⟨hzP, not_le.mp hlt⟩, rfl⟩
          linarith [haL _ hzL]
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hle ⊢
          have hyP : y ∈ played := (Finset.mem_insert.mp hy).resolve_left hyx
          by_contra hlt
          have hyU : ρ₁ y ∈ Uset := Finset.mem_image.mpr
            ⟨y, Finset.mem_filter.mpr ⟨hyP, le_of_lt (not_le.mp hlt)⟩, rfl⟩
          linarith [haU _ hyU]
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hle ⊢
          exact hinv y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hle
      | ex =>
        obtain ⟨a₁, ha₁⟩ := h1
        let Lset := (played.filter fun y => ρ₁ y ≤ a₁).image ρ₂
        let Uset := (played.filter fun y => a₁ ≤ ρ₁ y).image ρ₂
        have hLU : ∀ l ∈ Lset, ∀ u ∈ Uset, l ≤ u := by
          intro l hl u hu
          obtain ⟨yl, hyl, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨yu, hyu, rfl⟩ := Finset.mem_image.mp hu
          have hyl' := Finset.mem_filter.mp hyl
          have hyu' := Finset.mem_filter.mp hyu
          exact hinv yl hyl'.1 yu hyu'.1 (le_trans hyl'.2 hyu'.2)
        have hex : ∃ a₂ : ℚ, (∀ l ∈ Lset, l ≤ a₂) ∧ (∀ u ∈ Uset, a₂ ≤ u) := by
          by_cases hL : Lset.Nonempty
          · refine ⟨Lset.max' hL, fun l hl => Finset.le_max' Lset l hl,
              fun u hu => hLU _ (Finset.max'_mem Lset hL) u hu⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hL
            by_cases hU : Uset.Nonempty
            · exact ⟨Uset.min' hU, fun l hl => by simp [hL] at hl,
              fun u hu => Finset.min'_le Uset u hu⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hU
              exact ⟨0, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
        obtain ⟨a₂, haL, haU⟩ := hex
        refine ⟨a₂, ih (insert x played) φ hsub' (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
          (fun y hy z hz hle => ?_) ha₁⟩
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hle ⊢
          exact haU (ρ₂ z) (Finset.mem_image.mpr
            ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hz).resolve_left hzx, hle⟩, rfl⟩)
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hle ⊢
          exact haL (ρ₂ y) (Finset.mem_image.mpr
            ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hy).resolve_left hyx, hle⟩, rfl⟩)
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hle ⊢
          exact hinv y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hle
  have hAllDiff : AllDiffOptimal Language.order ℚ := fun qs φ hcl =>
    ⟨fun hmod ρ => hstep qs ∅ φ (by rw [PEFFormula.closed_iff] at hcl; simp [hcl]) ρ ρ
        (fun _ h => by simp at h) (hmod ρ),
     fun hmod ρ => realizeAllDiff_of_realize qs ∅ φ ρ (hmod ρ)⟩
  have hOr : BreaksOr Language.order ℚ := by
    let φ₁ : PEFFormula Language.order := .rel (orderRel.le : Language.order.Relations 2) ![2, 0]
    let φ₂ : PEFFormula Language.order := .rel (orderRel.le : Language.order.Relations 2) ![1, 2]
    let qs : List (QKind × ℕ) := [(.ex, 0), (.ex, 1), (.all, 2)]
    have hcl : (applyPrefix qs (φ₁.or φ₂)).Closed := by
      rw [closed_applyPrefix_iff']
      intro z hz
      have hfv₁ : φ₁.freeVars = Finset.univ.image ![2, 0] :=
        PEFFormula.freeVars_rel (L := Language.order) _ _
      have hfv₂ : φ₂.freeVars = Finset.univ.image ![1, 2] :=
        PEFFormula.freeVars_rel (L := Language.order) _ _
      simp only [PEFFormula.freeVars_or, hfv₁, hfv₂, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨(.all, 2), by simp [qs], rfl⟩
      · exact ⟨(.ex, 0), by simp [qs], rfl⟩
      · exact ⟨(.ex, 1), by simp [qs], rfl⟩
      · exact ⟨(.all, 2), by simp [qs], rfl⟩
    refine ⟨qs, φ₁, φ₂, hcl, ?_, ?_, ?_⟩
    · intro ρ
      refine ⟨1, 0, fun w => ?_⟩
      change w ≤ (1 : ℚ) ∨ (0 : ℚ) ≤ w
      rcases le_or_gt w 1 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · intro h
      obtain ⟨u, _, hu⟩ := h (fun _ => 0)
      have hbad : u + 1 ≤ u := hu (u + 1)
      linarith
    · intro h
      obtain ⟨_, v, hv⟩ := h (fun _ => 0)
      have hbad : v ≤ v - 1 := hv (v - 1)
      linarith
  have hAnd : BreaksAnd Language.order ℚ := by
    let φ₁ : PEFFormula Language.order := .rel (orderRel.le : Language.order.Relations 2) ![0, 2]
    let φ₂ : PEFFormula Language.order := .rel (orderRel.le : Language.order.Relations 2) ![2, 1]
    let qs : List (QKind × ℕ) := [(.all, 0), (.all, 1), (.ex, 2)]
    have hcl : (applyPrefix qs (φ₁.and φ₂)).Closed := by
      rw [closed_applyPrefix_iff']
      intro z hz
      have hfv₁ : φ₁.freeVars = Finset.univ.image ![0, 2] :=
        PEFFormula.freeVars_rel (L := Language.order) _ _
      have hfv₂ : φ₂.freeVars = Finset.univ.image ![2, 1] :=
        PEFFormula.freeVars_rel (L := Language.order) _ _
      simp only [PEFFormula.freeVars_and, hfv₁, hfv₂, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨(.all, 0), by simp [qs], rfl⟩
      · exact ⟨(.ex, 2), by simp [qs], rfl⟩
      · exact ⟨(.ex, 2), by simp [qs], rfl⟩
      · exact ⟨(.all, 1), by simp [qs], rfl⟩
    refine ⟨qs, φ₁, φ₂, hcl, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨w, h1, h2⟩ := h (fun _ => 0) 1 0
      change (1 : ℚ) ≤ w at h1
      change w ≤ (0 : ℚ) at h2
      linarith
    · intro ρ u v
      exact ⟨u, le_rfl⟩
    · intro ρ u v
      exact ⟨v, le_rfl⟩
  exact ⟨hTemp, hAllDiff, hOr, hAnd⟩

/-- Consequence of `allDiff_optimal_ratLe_and_breaksOr`: `MC(ℚ; ≤)` is `PSPACE`-complete even
though `AllDiffOptimal Language.order ℚ` holds. -/
theorem pspaceComplete_MC_ratLe :
    PSPACEComplete (encPEFSentence orderVocab) (@MC Language.order ℚ orderRatStructure) := by
  let _ : Language.order.Structure ℚ := orderRatStructure
  obtain ⟨hTemp, _, hOr, hAnd⟩ := allDiff_optimal_ratLe_and_breaksOr
  exact ⟨mem_PSPACE_MC_of_isTemporalLanguage orderVocab hTemp,
    pspaceHard_MC_of_breaksAnd_breaksOr orderVocab hAnd hOr⟩

end RatLeCounterexample

end Papers.arxiv_2408_13840
