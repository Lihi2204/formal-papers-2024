module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.MaxPopular
public import Papers.arxiv_2409_16173.PopularCritical
public import Papers.arxiv_2409_16173.PolyTimeSRTI
public import Papers.arxiv_2409_16173.PolyTimeTan
public import Papers.arxiv_2409_16173.PolyTimeTanSound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Polynomial-Time Meta-Algorithms for Theorems 3–4 (`Max-fPRI` & `Crit-fPRI`)

Implements and certifies genuine `Turing.MultiTapeTM.ComputableInPolyTime` executable algorithms
together with full semantic correctness wired to Theorems 3 and 4 of Gergely Csáji, *Extending
Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`):

- **Theorem 3 (`Max-fPRI`, `thm:maxpri`, and Remark 3)**: `algMaxPRI`, `algMaxPRI_polyTime`, and
  `algMaxPRI_sound` (maximum-size `IsExtraPopularNoSens4` / `IsExtraPopular` / popular half-matching
  maximizing size over all `IsBarelyDefendableNoSens3` fractional-matchings).
- **Theorem 4 (`Crit-fPRI`, `thm:popcrit`)**: `CritEnc`, `algCritPRIProj`, `algCritPRI`,
  `algCritPRI_polyTime`, `algCritPRI_isSome_iff`, and `algCritPRI_sound` (deciding existence of a
  critical fractional-matching and constructing a half-integral extra-popular critical matching).
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics Turing.MultiTapeTM

/-! ### Private Polytime Combinators and Unary List Summation -/

section Helpers

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem pt_fst {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).1) eI eA :=
  (ComputableInPolyTime.fst eA eB).comp hf

private theorem pt_snd {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).2) eI eB :=
  (ComputableInPolyTime.snd eA eB).comp hf

private theorem pt_range {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) eI (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

private theorem pt_len {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {f : γ → List α} (hf : ComputableInPolyTime f eI (encList eA)) :
    ComputableInPolyTime (fun x => (f x).length) eI encUnary :=
  (ComputableInPolyTime.length (enc := eA)).comp hf

private theorem pt_ite {γ β : Type} {eI : γ ↪ List Bool} {eB : β ↪ List Bool}
    {c : γ → Bool} {t f : γ → β}
    (hc : ComputableInPolyTime c eI encBool)
    (ht : ComputableInPolyTime t eI eB)
    (hf : ComputableInPolyTime f eI eB) :
    ComputableInPolyTime (fun x => if c x then t x else f x) eI eB :=
  ComputableInPolyTime.ite (encC := encBool) hc ht hf

private theorem pt_getD {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l eI (encList eA))
    (hi : ComputableInPolyTime idx eI encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) eI eA :=
  ComputableInPolyTime.listGetDWithInput hl hi d

private theorem pt_and {γ : Type} {eI : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f eI encBool) (hg : ComputableInPolyTime g eI encBool) :
    ComputableInPolyTime (fun x => f x && g x) eI encBool :=
  ComputableInPolyTime.bool_and.comp (hf.prod hg)

private theorem pt_or {γ : Type} {eI : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f eI encBool) (hg : ComputableInPolyTime g eI encBool) :
    ComputableInPolyTime (fun x => f x || g x) eI encBool :=
  ComputableInPolyTime.bool_or.comp (hf.prod hg)

private theorem pt_not {γ : Type} {eI : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f eI encBool) :
    ComputableInPolyTime (fun x => !f x) eI encBool :=
  ComputableInPolyTime.bool_not.comp hf

private theorem pt_intAdd {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x + g x) eI encIntBin :=
  ComputableInPolyTime.intBin_add.comp (hf.prod hg)

private theorem pt_intMul {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x * g x) eI encIntBin :=
  ComputableInPolyTime.intBin_mul.comp (hf.prod hg)

private theorem pt_unaryAdd {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => f x + g x) eI encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem pt_unarySub {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => f x - g x) eI encUnary :=
  ComputableInPolyTime.unary_sub.comp (hf.prod hg)

private theorem pt_unaryMul {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => f x * g x) eI encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

private theorem pt_unaryLt {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) eI encBool :=
  ComputableInPolyTime.unary_lt.comp (hf.prod hg)

private theorem pt_natCast {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => (f x : ℤ)) eI encIntBin :=
  ComputableInPolyTime.intBin_natCast_unary.comp hf

/-- Left-fold sum of a list of unary natural numbers. -/
@[expose] def unaryListSum (l : List ℕ) : ℕ :=
  l.foldl (· + ·) 0

/-- `unaryListSum l` equals `l.sum`. -/
theorem unaryListSum_eq_sum (l : List ℕ) : unaryListSum l = l.sum := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· + ·) acc = acc + l.sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  simpa [unaryListSum] using hgen l 0

private lemma sum_map_range_eq_finset {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- Polynomial-time certificate for `unaryListSum`. -/
theorem unaryListSum_polyTime :
    ComputableInPolyTime unaryListSum (encList encUnary) encUnary := by
  let encS := encPair (encPair encUnary encUnary) encUnary
  have hIdS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q) encS encS := .id'
  have hStep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 + q.2) encS encUnary :=
    pt_unaryAdd (pt_snd (pt_fst hIdS)) (pt_snd hIdS)
  refine (ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encUnary) (encP := encUnary)
    (par := fun _ : List ℕ => 0) (list := fun l => l) (init := fun _ => 0)
    (step := fun _ acc a => acc + a)
    (.const 0) .id' (.const 0) hStep
    (growth := fun l => (encList encUnary l).length) PolyBounded.self ?_).of_enc_eq fun _ => rfl
  intro l acc a ha
  have hle := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) l a ha
  simp only [encUnary_apply, List.length_replicate] at hle ⊢
  omega

end Helpers

/-! ### Algorithm 3: `Max-fPRI` (Theorem 3, `thm:maxpri`, and Remark 3) -/

section AlgMaxPRI

/-- Constructs copy `b` (`false` = good for `u` / bad for `v`, `true` = bad for `u` / good for `v`)
of edge `e` for `Max-fPRI` (`main.tex:452-454`). -/
@[expose] def popCopyEdge (M : ℤ) (b : Bool) (e : EncEdge) : EncEdge :=
  let ku := (if b then 0 else M) + e.2.1
  let kv := (if b then M else 0) + e.2.2
  (e.1, (ku, kv))

/-- Executable reduction from a `StrictEnc` instance to its 2-copy `Max-fPRI` strict roommates
instance. -/
@[expose] def popCopyEnc (inst : StrictEnc) : StrictEnc :=
  (inst.1,
    let M := edgePrefBound inst.2
    inst.2.flatMap fun e => [false, true].map fun b => popCopyEdge M b e)

/-- Projects doubled 2-copy half-matching weights back to the `m` original edges. -/
@[expose] def proj2 (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun i => w.getD (2 * i) 0 + w.getD (2 * i + 1) 0

/-- **Executable polynomial-time algorithm for `Max-fPRI` (Theorem 3, `thm:maxpri`)**:
constructs the 2-copy strict roommates instance, runs Tan's algorithm `tanList`, and projects the
resulting doubled half-matching back to the original edges. -/
@[expose] def algMaxPRI (inst : StrictEnc) : List ℕ :=
  proj2 inst.2.length (tanList (popCopyEnc inst))

private theorem popCopyEdge_polyTime (b : Bool) :
    ComputableInPolyTime (fun q : ℤ × EncEdge => popCopyEdge q.1 b q.2)
      (encPair encIntBin encStrictEdge) encStrictEdge := by
  let encQ := encPair encIntBin encStrictEdge
  have hId : ComputableInPolyTime (fun q : ℤ × EncEdge => q) encQ encQ := .id'
  have hM := pt_fst hId
  have hE := pt_snd hId
  have hP := pt_snd hE
  cases b
  · exact ((pt_fst hE).prod ((pt_intAdd hM (pt_fst hP)).prod
      (pt_intAdd (.const 0) (pt_snd hP)))).of_enc_eq fun _ => rfl
  · exact ((pt_fst hE).prod ((pt_intAdd (.const 0) (pt_fst hP)).prod
      (pt_intAdd hM (pt_snd hP)))).of_enc_eq fun _ => rfl

private theorem popCopyPair_polyTime :
    ComputableInPolyTime (fun q : ℤ × EncEdge => [false, true].map fun b => popCopyEdge q.1 b q.2)
      (encPair encIntBin encStrictEdge) (encList encStrictEdge) :=
  ComputableInPolyTime.mapConst [false, true] fun b _ => popCopyEdge_polyTime b

private theorem popCopyEnc_polyTime :
    ComputableInPolyTime popCopyEnc encStrictEnc encStrictEnc := by
  have hId : ComputableInPolyTime (fun inst : StrictEnc => inst) encStrictEnc encStrictEnc := .id'
  have hEs := pt_snd hId
  have hEdges := ComputableInPolyTime.flatMapWith
    (encP := encIntBin) (encA := encStrictEdge) (encB := encStrictEdge)
    popCopyPair_polyTime (edgePrefBound_polyTime.comp hEs) hEs
  exact ((pt_fst hId).prod hEdges).of_enc_eq fun _ => rfl

private theorem proj2_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => proj2 p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  let encP := encPair encUnary (encList encUnary)
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ℕ × List ℕ => p) encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q) encPN encPN := .id'
  have hW := pt_snd (pt_fst hIdQ)
  have h2I := pt_unaryMul (.const 2) (pt_snd hIdQ)
  have hBody := pt_unaryAdd (pt_getD 0 hW h2I) (pt_getD 0 hW (pt_unaryAdd h2I (.const 1)))
  exact (ComputableInPolyTime.mapWithInput (pt_range (pt_fst hIdP)) hBody).of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for `algMaxPRI` (Theorem 3)**. -/
theorem algMaxPRI_polyTime :
    ComputableInPolyTime algMaxPRI encStrictEnc (encList encUnary) := by
  have hId : ComputableInPolyTime (fun inst : StrictEnc => inst) encStrictEnc encStrictEnc := .id'
  exact (proj2_polyTime.comp
    ((pt_len (pt_snd hId)).prod (tanList_polyTime.comp popCopyEnc_polyTime))).of_enc_eq
      fun _ => rfl

private lemma popCopyEnc_length (inst : StrictEnc) :
    (popCopyEnc inst).2.length = 2 * inst.2.length := by
  unfold popCopyEnc
  rw [length_flatMap_const inst.2 _ 2 (fun _ _ => by simp)]

private lemma popCopyEnc_getElem (inst : StrictEnc) (idx : Fin (popCopyEnc inst).2.length) :
    (popCopyEnc inst).2[idx] =
      popCopyEdge (edgePrefBound inst.2) (idx.val % 2 == 1)
        (inst.2[idx.val / 2]'(by
          have := idx.isLt; have := popCopyEnc_length inst; omega)) := by
  have hidx' : idx.val < 2 * inst.2.length := by
    have := idx.isLt; have := popCopyEnc_length inst; omega
  have hdiv : idx.val / 2 < inst.2.length := by omega
  have hmod : idx.val % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt : idx.val < (inst.2.flatMap fun e =>
      [false, true].map fun b => popCopyEdge (edgePrefBound inst.2) b e).length := idx.isLt
  trans (inst.2.flatMap fun e =>
      [false, true].map fun b => popCopyEdge (edgePrefBound inst.2) b e)[idx.val]'hlt
  · rfl
  · rw [getElem_flatMap_const inst.2 _ 2 (by omega) (fun _ _ => by simp) idx.val hlt hdiv]
    simp only [List.getElem_map]
    have h2 : ([false, true] : List Bool)[idx.val % 2]'(by simpa using hmod) =
        (idx.val % 2 == 1) := by
      have : idx.val % 2 = 0 ∨ idx.val % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [h2]

private lemma popCopyEnc_edgePref (inst : StrictEnc) (hv : inst.Valid) (w : Fin inst.1)
    (idx : Fin (popCopyEnc inst).2.length) :
    let hdiv : idx.val / 2 < inst.2.length := by
      have := idx.isLt; have := popCopyEnc_length inst; omega
    let orient : Fin inst.2.length → Fin inst.1 := fun i => ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
    let g := isGoodCopy orient w ⟨idx.val / 2, hdiv⟩ (idx.val % 2 == 1)
    edgePref (popCopyEnc inst).2[idx] w.val =
      (if g then (1 : ℤ) else 0) * edgePrefBound inst.2 +
        edgePref (inst.2[idx.val / 2]'hdiv) w.val := by
  have hdiv : idx.val / 2 < inst.2.length := by
    have := idx.isLt; have := popCopyEnc_length inst; omega
  rw [popCopyEnc_getElem inst idx]
  simp only [edgePref_eq]; unfold popCopyEdge
  dsimp only
  by_cases hw : w = ⟨(inst.2[idx.val / 2]'hdiv).1.1, (hv.endpoints_lt ⟨idx.val / 2, hdiv⟩).1⟩
  · have hbeq : ((inst.2[idx.val / 2]'hdiv).1.1 == w.val) = true := by
      simp only [beq_iff_eq]; exact (congrArg Fin.val hw).symm
    rw [isGoodCopy_of_eq _ hw, hbeq]
    cases (idx.val % 2 == 1) <;> simp
  · have hbeq : ((inst.2[idx.val / 2]'hdiv).1.1 == w.val) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; exact hw (Fin.ext heq.symm)
    rw [isGoodCopy_of_ne _ hw, hbeq]
    cases (idx.val % 2 == 1) <;> simp

private lemma popCopyEnc_valid (inst : StrictEnc) (hv : inst.Valid) :
    (popCopyEnc inst).Valid := by
  refine ⟨fun idx => ?_, fun idx => ?_, fun idx => ?_, fun w idx₁ idx₂ hi₁ hi₂ hne => ?_⟩
  · rw [popCopyEnc_getElem inst idx]
    have hd : idx.val / 2 < inst.2.length := by
      have := idx.isLt; have := popCopyEnc_length inst; omega
    exact hv.endpoints_lt ⟨idx.val / 2, hd⟩
  · rw [popCopyEnc_getElem inst idx]
    have hd : idx.val / 2 < inst.2.length := by
      have := idx.isLt; have := popCopyEnc_length inst; omega
    exact hv.loopless ⟨idx.val / 2, hd⟩
  · rw [popCopyEnc_getElem inst idx]
    have hd : idx.val / 2 < inst.2.length := by
      have := idx.isLt; have := popCopyEnc_length inst; omega
    have hb := edgePrefBound_bounds inst.2 ⟨idx.val / 2, hd⟩
    have hp := hv.pref_pos ⟨idx.val / 2, hd⟩
    dsimp only [Fin.getElem_fin] at hb hp
    unfold popCopyEdge; dsimp only
    cases (idx.val % 2 == 1) <;> simp <;> omega
  · have hlen := popCopyEnc_length inst
    have hd₁ : idx₁.val / 2 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 2 < inst.2.length := by have := idx₂.isLt; omega
    have hb₁ := edgePrefBound_bounds inst.2 ⟨idx₁.val / 2, hd₁⟩
    have hb₂ := edgePrefBound_bounds inst.2 ⟨idx₂.val / 2, hd₂⟩
    have hp₁ := hv.pref_pos ⟨idx₁.val / 2, hd₁⟩
    have hp₂ := hv.pref_pos ⟨idx₂.val / 2, hd₂⟩
    dsimp only [Fin.getElem_fin] at hb₁ hb₂ hp₁ hp₂
    have hinc₁ : edgeInc (inst.2[idx₁.val / 2]'hd₁) w.val = true := by
      rw [popCopyEnc_getElem inst idx₁] at hi₁; exact hi₁
    have hinc₂ : edgeInc (inst.2[idx₂.val / 2]'hd₂) w.val = true := by
      rw [popCopyEnc_getElem inst idx₂] at hi₂; exact hi₂
    have hpe₁ : 0 ≤ edgePref (inst.2[idx₁.val / 2]'hd₁) w.val ∧
        edgePref (inst.2[idx₁.val / 2]'hd₁) w.val < edgePrefBound inst.2 := by
      rw [edgePref_eq]; split_ifs <;> omega
    have hpe₂ : 0 ≤ edgePref (inst.2[idx₂.val / 2]'hd₂) w.val ∧
        edgePref (inst.2[idx₂.val / 2]'hd₂) w.val < edgePrefBound inst.2 := by
      rw [edgePref_eq]; split_ifs <;> omega
    let w' : Fin inst.1 := w
    rw [popCopyEnc_edgePref inst hv w' idx₁, popCopyEnc_edgePref inst hv w' idx₂]
    intro heq
    have ⟨hg, hpeq⟩ := (mixedRadix_eq_iff hpe₁.1 hpe₁.2 hpe₂.1 hpe₂.2).mp heq
    by_cases hdeq : (⟨idx₁.val / 2, hd₁⟩ : Fin inst.2.length) = ⟨idx₂.val / 2, hd₂⟩
    · have hdiv : idx₁.val / 2 = idx₂.val / 2 := congrArg Fin.val hdeq
      have hmod_ne : (idx₁.val % 2 == 1) ≠ (idx₂.val % 2 == 1) := by
        intro hmeq; apply hne; apply Fin.ext
        have : idx₁.val % 2 = 0 ∨ idx₁.val % 2 = 1 := by omega
        have : idx₂.val % 2 = 0 ∨ idx₂.val % 2 = 1 := by omega
        rcases ‹idx₁.val % 2 = 0 ∨ idx₁.val % 2 = 1› with h1 | h1 <;>
          rcases ‹idx₂.val % 2 = 0 ∨ idx₂.val % 2 = 1› with h2 | h2 <;> simp_all <;> omega
      let orient : Fin inst.2.length → Fin inst.1 :=
        fun i => ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
      change (if isGoodCopy orient w' ⟨idx₁.val / 2, hd₁⟩ (idx₁.val % 2 == 1) = true
          then (1 : ℤ) else 0) =
        (if isGoodCopy orient w' ⟨idx₂.val / 2, hd₂⟩ (idx₂.val % 2 == 1) = true
          then (1 : ℤ) else 0) at hg
      have hgood_eq : isGoodCopy orient w' ⟨idx₁.val / 2, hd₁⟩ (idx₁.val % 2 == 1) =
          isGoodCopy orient w' ⟨idx₂.val / 2, hd₂⟩ (idx₂.val % 2 == 1) := by
        cases h1 : isGoodCopy orient w' ⟨idx₁.val / 2, hd₁⟩ (idx₁.val % 2 == 1) <;>
        cases h2 : isGoodCopy orient w' ⟨idx₂.val / 2, hd₂⟩ (idx₂.val % 2 == 1) <;> simp_all
      rw [hdeq] at hgood_eq
      by_cases hw : w' = orient ⟨idx₂.val / 2, hd₂⟩
      · rw [isGoodCopy_of_eq _ hw, isGoodCopy_of_eq _ hw] at hgood_eq
        exact hmod_ne (by cases (idx₁.val % 2 == 1) <;> cases (idx₂.val % 2 == 1) <;> simp_all)
      · rw [isGoodCopy_of_ne _ hw, isGoodCopy_of_ne _ hw] at hgood_eq
        exact hmod_ne hgood_eq
    · exact hv.pref_strict w' ⟨idx₁.val / 2, hd₁⟩ ⟨idx₂.val / 2, hd₂⟩ hinc₁ hinc₂ hdeq hpeq

/-- **Semantic soundness of `algMaxPRI` (Theorem 3, `thm:maxpri`, `main.tex:456-458`, and
Remark 3)**: for every valid encoded strict roommates instance `inst`, decoding `algMaxPRI inst`
yields a half-integral extra-popular (in fact `IsExtraPopularNoSens4`, hence popular fractional
and popular mixed) matching of maximum size among all `IsBarelyDefendableNoSens3` (in particular,
all `IsBarelyDefendable` and all popular) fractional-matchings. -/
theorem algMaxPRI_sound (inst : StrictEnc) (hv : inst.Valid) :
    let I := inst.toInstance hv
    let M := decodeHalfMatching inst.2.length (algMaxPRI inst)
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularNoSens4 M ∧
    I.IsExtraPopular M ∧
    I.IsPopularFractionalMatching M ∧
    I.IsPopularMixedMatching M ∧
    ∀ N, I.IsBarelyDefendableNoSens3 N → matchingSize N ≤ matchingSize M := by
  let I := inst.toInstance hv
  let PEnc := popCopyEnc inst
  have hPv : PEnc.Valid := popCopyEnc_valid inst hv
  let I₁ : StrictRoommatesInstance (Fin inst.1) (Fin PEnc.2.length) := PEnc.toInstance hPv
  let orient : Fin inst.2.length → Fin inst.1 := fun i => ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
  have horient : ∀ i, I.graph.Inc i (orient i) := fun i =>
    inc_left_of_isLink (inst.toInstance_isLink hv i)
  let I₂ := popularCopyInstance I orient
  have hlen : PEnc.2.length = 2 * inst.2.length := popCopyEnc_length inst
  let eIso : Fin PEnc.2.length ≃ Fin inst.2.length × Bool :=
    { toFun := fun idx => (⟨idx.val / 2, by have := idx.isLt; omega⟩, idx.val % 2 == 1)
      invFun := fun c => ⟨2 * c.1.val + if c.2 then 1 else 0, by
        have := c.1.isLt; cases c.2 <;> simp <;> omega⟩
      left_inv := fun idx => Fin.ext (by
        dsimp only
        have : idx.val % 2 = 0 ∨ idx.val % 2 = 1 := by omega
        rcases this with h | h <;> simp [h] <;> omega)
      right_inv := fun ⟨i, b⟩ => Prod.ext (Fin.ext (by dsimp only; cases b <;> simp; omega))
        (by dsimp only; cases b <;> simp) }
  have hlink : ∀ (idx : Fin PEnc.2.length) (u v : Fin inst.1),
      I₁.graph.IsLink idx u v ↔ I₂.graph.IsLink (eIso idx) u v := by
    intro idx u v
    rw [popularCopyInstance_isLink, Multigraph.isLink_iff, Multigraph.isLink_iff]
    have hget := popCopyEnc_getElem inst idx
    have hd : idx.val / 2 < inst.2.length := by have := idx.isLt; omega
    have hu : (PEnc.2[idx]).1.1 = (inst.2[idx.val / 2]'hd).1.1 := by rw [hget]; rfl
    have hv' : (PEnc.2[idx]).1.2 = (inst.2[idx.val / 2]'hd).1.2 := by rw [hget]; rfl
    have hl1 := PEnc.toInstance_isLink hPv idx
    have hl2 := inst.toInstance_isLink hv ⟨idx.val / 2, hd⟩
    rw [Multigraph.isLink_iff] at hl1 hl2
    change (PEnc.toInstance hPv).graph.ends idx = s(u, v) ↔
      (inst.toInstance hv).graph.ends ⟨idx.val / 2, hd⟩ = s(u, v)
    rw [hl1, hl2]
    simp only [hu, hv']
    exact Iff.rfl
  have hord : ∀ (w : Fin inst.1) (idx₁ idx₂ : Fin PEnc.2.length),
      I₁.graph.Inc idx₁ w → I₁.graph.Inc idx₂ w →
      (I₁.pref w idx₁ < I₁.pref w idx₂ ↔ I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)) := by
    intro w idx₁ idx₂ hi₁ hi₂
    have hinc₁ : edgeInc PEnc.2[idx₁] w.val = true := (PEnc.toInstance_inc_iff hPv idx₁ w).mp hi₁
    have hinc₂ : edgeInc PEnc.2[idx₂] w.val = true := (PEnc.toInstance_inc_iff hPv idx₂ w).mp hi₂
    have hd₁ : idx₁.val / 2 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 2 < inst.2.length := by have := idx₂.isLt; omega
    have hpref₁ : I₁.pref w idx₁ = (edgePref PEnc.2[idx₁] w.val : ℝ) :=
      PEnc.toInstance_pref_of_inc hPv hinc₁
    have hpref₂ : I₁.pref w idx₂ = (edgePref PEnc.2[idx₂] w.val : ℝ) :=
      PEnc.toInstance_pref_of_inc hPv hinc₂
    have hincI₁ : edgeInc (inst.2[idx₁.val / 2]'hd₁) w.val = true := by
      rw [popCopyEnc_getElem inst idx₁] at hinc₁; exact hinc₁
    have hincI₂ : edgeInc (inst.2[idx₂.val / 2]'hd₂) w.val = true := by
      rw [popCopyEnc_getElem inst idx₂] at hinc₂; exact hinc₂
    have hIp₁ : I.pref w ⟨idx₁.val / 2, hd₁⟩ = (edgePref (inst.2[idx₁.val / 2]'hd₁) w.val : ℝ) :=
      inst.toInstance_pref_of_inc hv hincI₁
    have hIp₂ : I.pref w ⟨idx₂.val / 2, hd₂⟩ = (edgePref (inst.2[idx₂.val / 2]'hd₂) w.val : ℝ) :=
      inst.toInstance_pref_of_inc hv hincI₂
    have hb₁ := edgePrefBound_bounds inst.2 ⟨idx₁.val / 2, hd₁⟩
    have hb₂ := edgePrefBound_bounds inst.2 ⟨idx₂.val / 2, hd₂⟩
    have hp₁ := hv.pref_pos ⟨idx₁.val / 2, hd₁⟩
    have hp₂ := hv.pref_pos ⟨idx₂.val / 2, hd₂⟩
    dsimp only [Fin.getElem_fin] at hb₁ hb₂ hp₁ hp₂
    have hpe₁ : 0 ≤ edgePref (inst.2[idx₁.val / 2]'hd₁) w.val ∧
        edgePref (inst.2[idx₁.val / 2]'hd₁) w.val < edgePrefBound inst.2 := by
      rw [edgePref_eq]; split_ifs <;> omega
    have hpe₂ : 0 ≤ edgePref (inst.2[idx₂.val / 2]'hd₂) w.val ∧
        edgePref (inst.2[idx₂.val / 2]'hd₂) w.val < edgePrefBound inst.2 := by
      rw [edgePref_eq]; split_ifs <;> omega
    rw [hpref₁, hpref₂, Int.cast_lt, popCopyEnc_edgePref inst hv w idx₁,
      popCopyEnc_edgePref inst hv w idx₂, mixedRadix_lt_iff hpe₁.1 hpe₁.2 hpe₂.1 hpe₂.2]
    set g₁ := isGoodCopy orient w (eIso idx₁).1 (eIso idx₁).2
    set g₂ := isGoodCopy orient w (eIso idx₂).1 (eIso idx₂).2
    change ((if g₁ = true then (1 : ℤ) else 0) < (if g₂ = true then 1 else 0) ∨
        ((if g₁ = true then (1 : ℤ) else 0) = (if g₂ = true then 1 else 0) ∧
          edgePref (inst.2[idx₁.val / 2]'hd₁) w.val <
            edgePref (inst.2[idx₂.val / 2]'hd₂) w.val)) ↔
      I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)
    constructor
    · rintro (hg | ⟨hg, hp⟩)
      · cases hg1 : g₁ <;> cases hg2 : g₂ <;> simp [hg1, hg2] at hg
        exact popularCopyInstance_pref_gt_of_good_bad I orient hg2 hg1
      · have hgeq : g₁ = g₂ := by cases hg1 : g₁ <;> cases hg2 : g₂ <;> simp_all
        have hIlt : I.pref w (eIso idx₁).1 < I.pref w (eIso idx₂).1 := by
          change I.pref w ⟨idx₁.val / 2, hd₁⟩ < I.pref w ⟨idx₂.val / 2, hd₂⟩
          rw [hIp₁, hIp₂]; exact_mod_cast hp
        exact popularCopyInstance_pref_gt_of_same_good I orient hgeq.symm hIlt
    · intro hlt
      cases hg1 : g₁ <;> cases hg2 : g₂
      · right; refine ⟨rfl, ?_⟩
        have hle := popularCopyInstance_pref_le_of_same_good I orient
          (hg2.trans hg1.symm) (le_of_lt hlt)
        have hne_i : (⟨idx₁.val / 2, hd₁⟩ : Fin inst.2.length) ≠ ⟨idx₂.val / 2, hd₂⟩ := by
          intro heq
          have hceq : eIso idx₁ = eIso idx₂ := by
            apply Prod.ext heq
            have hg12 : isGoodCopy orient w (eIso idx₁).1 (eIso idx₁).2 =
                isGoodCopy orient w (eIso idx₁).1 (eIso idx₂).2 := by
              have h1 : (eIso idx₁).1 = (eIso idx₂).1 := heq
              change g₁ = isGoodCopy orient w (eIso idx₁).1 (eIso idx₂).2
              rw [h1]; exact hg1.trans hg2.symm
            by_cases hw : w = orient (eIso idx₁).1
            · rw [isGoodCopy_of_eq _ hw, isGoodCopy_of_eq _ hw] at hg12
              simpa using congrArg not hg12
            · rw [isGoodCopy_of_ne _ hw, isGoodCopy_of_ne _ hw] at hg12
              exact hg12
          exact lt_irrefl _ (hceq ▸ hlt)
        have hne_p := hv.pref_strict w ⟨idx₁.val / 2, hd₁⟩ ⟨idx₂.val / 2, hd₂⟩ hincI₁ hincI₂ hne_i
        dsimp only [Fin.getElem_fin] at hne_p
        change I.pref w ⟨idx₁.val / 2, hd₁⟩ ≤ I.pref w ⟨idx₂.val / 2, hd₂⟩ at hle
        rw [hIp₁, hIp₂] at hle
        have hleZ : edgePref (inst.2[idx₁.val / 2]'hd₁) w.val ≤
            edgePref (inst.2[idx₂.val / 2]'hd₂) w.val := by exact_mod_cast hle
        omega
      · left; simp
      · exfalso
        exact lt_asymm hlt (popularCopyInstance_pref_gt_of_good_bad I orient hg1 hg2)
      · right; refine ⟨rfl, ?_⟩
        have hle := popularCopyInstance_pref_le_of_same_good I orient
          (hg2.trans hg1.symm) (le_of_lt hlt)
        have hne_i : (⟨idx₁.val / 2, hd₁⟩ : Fin inst.2.length) ≠ ⟨idx₂.val / 2, hd₂⟩ := by
          intro heq
          have hceq : eIso idx₁ = eIso idx₂ := by
            apply Prod.ext heq
            have hg12 : isGoodCopy orient w (eIso idx₁).1 (eIso idx₁).2 =
                isGoodCopy orient w (eIso idx₁).1 (eIso idx₂).2 := by
              have h1 : (eIso idx₁).1 = (eIso idx₂).1 := heq
              change g₁ = isGoodCopy orient w (eIso idx₁).1 (eIso idx₂).2
              rw [h1]; exact hg1.trans hg2.symm
            by_cases hw : w = orient (eIso idx₁).1
            · rw [isGoodCopy_of_eq _ hw, isGoodCopy_of_eq _ hw] at hg12
              simpa using congrArg not hg12
            · rw [isGoodCopy_of_ne _ hw, isGoodCopy_of_ne _ hw] at hg12
              exact hg12
          exact lt_irrefl _ (hceq ▸ hlt)
        have hne_p := hv.pref_strict w ⟨idx₁.val / 2, hd₁⟩ ⟨idx₂.val / 2, hd₂⟩ hincI₁ hincI₂ hne_i
        dsimp only [Fin.getElem_fin] at hne_p
        change I.pref w ⟨idx₁.val / 2, hd₁⟩ ≤ I.pref w ⟨idx₂.val / 2, hd₂⟩ at hle
        rw [hIp₁, hIp₂] at hle
        have hleZ : edgePref (inst.2[idx₁.val / 2]'hd₁) w.val ≤
            edgePref (inst.2[idx₂.val / 2]'hd₂) w.val := by exact_mod_cast hle
        omega
  obtain ⟨hM₁_half, hM₁_stab⟩ := tanList_sound PEnc hPv
  obtain ⟨hM₂_half, hM₂_stab⟩ :=
    StrictRoommatesInstance.isWeaklyStable_of_orderIso (I₁ := I₁) eIso hlink hord hM₁_half hM₁_stab
  have hproj : decodeHalfMatching inst.2.length (algMaxPRI inst) =
      metaProjection Prod.fst (fun c => decodeHalfMatching PEnc.2.length (tanList PEnc)
        (eIso.symm c)) := by
    funext i
    rw [decodeHalfMatching_eq, metaProjection_eq]
    unfold algMaxPRI proj2
    rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : Fin inst.2.length × Bool => c.1 = i),
        decodeHalfMatching PEnc.2.length (tanList PEnc) (eIso.symm c) =
        ∑ b : Bool, decodeHalfMatching PEnc.2.length (tanList PEnc) (eIso.symm (i, b)) :=
      (Finset.sum_bij (fun b _ => (i, b))
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
        (fun c hc => ⟨c.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hc).2.symm rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum, Fintype.sum_bool]
    simp only [decodeHalfMatching_eq, eIso, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
      Nat.add_zero, PEnc]
    push_cast
    ring
  rw [hproj]
  obtain ⟨hhalf, hextra4, hextra, hpopf, hpopm, hmax, _⟩ :=
    thm_maxpri_of_stable I horient hM₂_half hM₂_stab
  exact ⟨hhalf, hextra4, hextra, hpopf, hpopm, hmax⟩

end AlgMaxPRI

/-! ### Algorithm 4: `Crit-fPRI` (Theorem 4, `thm:popcrit`) -/

section AlgCritPRI

/-- Encoded `Crit-fPRI` instance `(inst, isCrit)` where `isCrit[v]` indicates whether vertex `v`
belongs to the critical set `C`. -/
abbrev CritEnc := StrictEnc × List Bool

/-- Bit-string encoding for a `Crit-fPRI` instance. -/
abbrev encCritEnc : CritEnc ↪ List Bool :=
  encPair encStrictEnc (encList encBool)

/-- Decoded set of critical vertices `C ⊆ Fin cinst.1.1`. -/
@[expose] def CritEnc.toCritSet (cinst : CritEnc) : Finset (Fin cinst.1.1) :=
  Finset.univ.filter fun v => cinst.2.getD v.val false = true

/-- Number of critical vertices in `Fin n` indicated by `isCrit`. -/
@[expose] def critCard (n : ℕ) (isCrit : List Bool) : ℕ :=
  ((List.range n).filter fun v => isCrit.getD v false).length

/-- Decides whether shifted level `k ∈ {0, …, 2*c}` is valid for edge `e` in `Crit-fPRI`
(`main.tex:596`). -/
@[expose] def isValidCritPair (isCrit : List Bool) (c : ℕ) (e : EncEdge) (k : ℕ) : Bool :=
  (k == c) || (decide (k < c) && isCrit.getD e.1.1 false) ||
    (decide (c < k) && isCrit.getD e.1.2 false)

/-- Ordered duplicate-free list of valid `(edgeIdx, shiftedLevel)` pairs for `Crit-fPRI`. -/
@[expose] def critCopyPairs (cinst : CritEnc) : List (ℕ × ℕ) :=
  let c := critCard cinst.1.1 cinst.2
  ((List.range cinst.1.2.length).map fun i => (i, cinst.1.2.getD i defaultEncEdge)).flatMap
    fun ie =>
      ((List.range (2 * c + 1)).filter fun k => isValidCritPair cinst.2 c ie.2 k).map
        fun k => (ie.1, k)

/-- Constructs the `k`-th shifted-level copy of edge `e` for `Crit-fPRI`. -/
@[expose] def critCopyEdge (c : ℕ) (M : ℤ) (e : EncEdge) (k : ℕ) : EncEdge :=
  (e.1, ((k : ℤ) * M + e.2.1, ((2 * c - k : ℕ) : ℤ) * M + e.2.2))

/-- Executable reduction from a `Crit-fPRI` instance to its multi-level roommates instance. -/
@[expose] def critCopyEnc (cinst : CritEnc) : StrictEnc :=
  (cinst.1.1,
    let c := critCard cinst.1.1 cinst.2
    let M := edgePrefBound cinst.1.2
    (critCopyPairs cinst).map fun ik =>
      critCopyEdge c M (cinst.1.2.getD ik.1 defaultEncEdge) ik.2)

/-- Projects doubled half-matching weights on `critCopyPairs` back to the `m` original edges. -/
@[expose] def projCrit (m : ℕ) (pairs : List (ℕ × ℕ)) (w : List ℕ) : List ℕ :=
  (List.range m).map fun i =>
    unaryListSum ((List.range pairs.length).map fun idx =>
      if (pairs.getD idx (0, 0)).1 == i then w.getD idx 0 else 0)

/-- Doubled vertex load `2 * vertexLoad` of vertex `v` from doubled edge weights `proj`. -/
@[expose] def doubledVertexLoad (inst : StrictEnc) (proj : List ℕ) (v : ℕ) : ℕ :=
  unaryListSum ((List.range inst.2.length).map fun i =>
    if edgeInc (inst.2.getD i defaultEncEdge) v then proj.getD i 0 else 0)

/-- Checks whether every critical vertex `v ∈ C` is saturated (`doubledVertexLoad = 2`). -/
@[expose] def allCritSat (cinst : CritEnc) (proj : List ℕ) : Bool :=
  (List.range cinst.1.1).all fun v =>
    !cinst.2.getD v false || (doubledVertexLoad cinst.1 proj v == 2)

/-- Core projection computed by running Tan's algorithm on `critCopyEnc` and summing parallel
copies. -/
@[expose] def algCritPRIProj (cinst : CritEnc) : List ℕ :=
  projCrit cinst.1.2.length (critCopyPairs cinst) (tanList (critCopyEnc cinst))

/-- **Executable polynomial-time algorithm for `Crit-fPRI` (Theorem 4, `thm:popcrit`)**:
computes `algCritPRIProj` and returns `some proj` iff every critical vertex `v ∈ C` is saturated,
otherwise returning `none` (certifying that no critical fractional-matching exists). -/
@[expose] def algCritPRI (cinst : CritEnc) : Option (List ℕ) :=
  let proj := algCritPRIProj cinst
  if allCritSat cinst proj then some proj else none

private theorem critCard_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => critCard p.1 p.2)
      (encPair encUnary (encList encBool)) encUnary := by
  let encP := encPair encUnary (encList encBool)
  have hIdP : ComputableInPolyTime (fun p : ℕ × List Bool => p) encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q)
      (encPair encP encUnary) (encPair encP encUnary) := .id'
  have hFilt := ComputableInPolyTime.filterWithInput (test := fun p v => p.2.getD v false)
    (pt_range (pt_fst hIdP)) (pt_getD false (pt_snd (pt_fst hIdQ)) (pt_snd hIdQ))
  exact (pt_len hFilt).of_enc_eq fun _ => rfl

private theorem critCopyFiber_polyTime :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × (ℕ × EncEdge) =>
        ((List.range (2 * q.1.2 + 1)).filter fun k =>
          isValidCritPair q.1.1 q.1.2 q.2.2 k).map fun k => (q.2.1, k))
      (encPair (encPair (encList encBool) encUnary) (encPair encUnary encStrictEdge))
      (encList (encPair encUnary encUnary)) := by
  let encQ := encPair (encPair (encList encBool) encUnary) (encPair encUnary encStrictEdge)
  have hIdQ : ComputableInPolyTime (fun q : (List Bool × ℕ) × (ℕ × EncEdge) => q) encQ encQ := .id'
  have hIdK : ComputableInPolyTime (fun r : ((List Bool × ℕ) × (ℕ × EncEdge)) × ℕ => r)
      (encPair encQ encUnary) (encPair encQ encUnary) := .id'
  have hC := pt_snd (pt_fst hIdQ)
  have hRange := pt_range (pt_unaryAdd (pt_unaryMul (.const 2) hC) (.const 1))
  have hQK := pt_fst hIdK
  have hK := pt_snd hIdK
  have hCritK := pt_fst (pt_fst hQK)
  have hCK := pt_snd (pt_fst hQK)
  have hEK := pt_snd (pt_snd hQK)
  have hPred : ComputableInPolyTime
      (fun r : ((List Bool × ℕ) × (ℕ × EncEdge)) × ℕ =>
        isValidCritPair r.1.1.1 r.1.1.2 r.1.2.2 r.2) (encPair encQ encUnary) encBool :=
    pt_or
      (pt_or (ComputableInPolyTime.unary_beq hK hCK)
        (pt_and (pt_unaryLt hK hCK) (pt_getD false hCritK (pt_fst (pt_fst hEK)))))
      (pt_and (pt_unaryLt hCK hK) (pt_getD false hCritK (pt_snd (pt_fst hEK))))
  have hFilt := ComputableInPolyTime.filterWithInput
    (test := fun (q : (List Bool × ℕ) × (ℕ × EncEdge)) (k : ℕ) =>
      isValidCritPair q.1.1 q.1.2 q.2.2 k)
    hRange hPred
  have hPair : ComputableInPolyTime
      (fun r : ((List Bool × ℕ) × (ℕ × EncEdge)) × ℕ => (r.1.2.1, r.2))
      (encPair encQ encUnary) (encPair encUnary encUnary) :=
    (pt_fst (pt_snd hQK)).prod hK
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (q : (List Bool × ℕ) × (ℕ × EncEdge)) (k : ℕ) => (q.2.1, k))
    hFilt hPair).of_enc_eq fun _ => rfl

private theorem critCopyPairs_polyTime :
    ComputableInPolyTime critCopyPairs encCritEnc (encList (encPair encUnary encUnary)) := by
  have hId : ComputableInPolyTime (fun x : CritEnc => x) encCritEnc encCritEnc := .id'
  have hInst := pt_fst hId
  have hCrit := pt_snd hId
  have hN := pt_fst hInst
  have hEs := pt_snd hInst
  have hC := critCard_polyTime.comp (hN.prod hCrit)
  have hIdQ : ComputableInPolyTime (fun q : CritEnc × ℕ => q)
      (encPair encCritEnc encUnary) (encPair encCritEnc encUnary) := .id'
  have hList : ComputableInPolyTime
      (fun x : CritEnc =>
        (List.range x.1.2.length).map fun i => (i, x.1.2.getD i defaultEncEdge))
      encCritEnc (encList (encPair encUnary encStrictEdge)) :=
    (ComputableInPolyTime.mapWithInput
      (f := fun (x : CritEnc) (i : ℕ) => (i, x.1.2.getD i defaultEncEdge))
      (pt_range (pt_len hEs))
      ((pt_snd hIdQ).prod
        (pt_getD defaultEncEdge (pt_snd (pt_fst (pt_fst hIdQ))) (pt_snd hIdQ)))).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.flatMapWith
    (encP := encPair (encList encBool) encUnary) (encA := encPair encUnary encStrictEdge)
    (encB := encPair encUnary encUnary) critCopyFiber_polyTime (hCrit.prod hC) hList).of_enc_eq
      fun _ => rfl

private theorem critCopyEnc_polyTime :
    ComputableInPolyTime critCopyEnc encCritEnc encStrictEnc := by
  have hId : ComputableInPolyTime (fun x : CritEnc => x) encCritEnc encCritEnc := .id'
  have hIdP : ComputableInPolyTime (fun q : CritEnc × (ℕ × ℕ) => q)
      (encPair encCritEnc (encPair encUnary encUnary))
      (encPair encCritEnc (encPair encUnary encUnary)) := .id'
  have hX := pt_fst hIdP
  have hIK := pt_snd hIdP
  have hInst := pt_fst hX
  have hEs := pt_snd hInst
  have hC := critCard_polyTime.comp ((pt_fst hInst).prod (pt_snd hX))
  have hM := edgePrefBound_polyTime.comp hEs
  have hE := pt_getD defaultEncEdge hEs (pt_fst hIK)
  have hK := pt_snd hIK
  have hP := pt_snd hE
  have hKu := pt_intAdd (pt_intMul (pt_natCast hK) hM) (pt_fst hP)
  have hKv := pt_intAdd (pt_intMul (pt_natCast (pt_unarySub (pt_unaryMul (.const 2) hC) hK)) hM)
    (pt_snd hP)
  have hBody : ComputableInPolyTime
      (fun q : CritEnc × (ℕ × ℕ) =>
        critCopyEdge (critCard q.1.1.1 q.1.2) (edgePrefBound q.1.1.2)
          (q.1.1.2.getD q.2.1 defaultEncEdge) q.2.2)
      (encPair encCritEnc (encPair encUnary encUnary)) encStrictEdge :=
    ((pt_fst hE).prod (hKu.prod hKv)).of_enc_eq fun _ => rfl
  have hEdges := ComputableInPolyTime.mapWithInput
    (f := fun (x : CritEnc) (ik : ℕ × ℕ) =>
      critCopyEdge (critCard x.1.1 x.2) (edgePrefBound x.1.2)
        (x.1.2.getD ik.1 defaultEncEdge) ik.2)
    critCopyPairs_polyTime hBody
  exact ((pt_fst (pt_fst hId)).prod hEdges).of_enc_eq fun _ => rfl

private theorem projCrit_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => projCrit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
      (encList encUnary) := by
  let encP := encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary)
  let encPI := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => p) encP encP := .id'
  have hIdI : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => q)
      encPI encPI := .id'
  have hIdJ : ComputableInPolyTime (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ => r)
      (encPair encPI encUnary) (encPair encPI encUnary) := .id'
  have hPairsI := pt_snd (pt_fst (pt_fst hIdI))
  have hRP := pt_fst hIdJ
  have hIdx := pt_snd hIdJ
  have hPairsJ := pt_snd (pt_fst (pt_fst hRP))
  have hWJ := pt_snd (pt_fst hRP)
  have hIJ := pt_snd hRP
  have hTerm := pt_ite
    (ComputableInPolyTime.unary_beq (pt_fst (pt_getD (0, 0) hPairsJ hIdx)) hIJ)
    (pt_getD 0 hWJ hIdx) (.const 0)
  have hInner : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        (List.range q.1.1.2.length).map fun j =>
          if (q.1.1.2.getD j (0, 0)).1 == q.2 then q.1.2.getD j 0 else 0)
      (encPair encP encUnary) (encList encUnary) :=
    (ComputableInPolyTime.mapWithInput (pt_range (pt_len hPairsI)) hTerm).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWithInput (pt_range (pt_fst (pt_fst hIdP)))
    (unaryListSum_polyTime.comp hInner)).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `algCritPRIProj`. -/
theorem algCritPRIProj_polyTime :
    ComputableInPolyTime algCritPRIProj encCritEnc (encList encUnary) := by
  have hId : ComputableInPolyTime (fun x : CritEnc => x) encCritEnc encCritEnc := .id'
  have hMlen := pt_len (pt_snd (pt_fst hId))
  have hTan := tanList_polyTime.comp critCopyEnc_polyTime
  exact (projCrit_polyTime.comp ((hMlen.prod critCopyPairs_polyTime).prod hTan)).of_enc_eq
    fun _ => rfl

private theorem doubledVertexLoad_polyTime :
    ComputableInPolyTime
      (fun p : (StrictEnc × List ℕ) × ℕ => doubledVertexLoad p.1.1 p.1.2 p.2)
      (encPair (encPair encStrictEnc (encList encUnary)) encUnary) encUnary := by
  let encP := encPair (encPair encStrictEnc (encList encUnary)) encUnary
  have hIdP : ComputableInPolyTime (fun p : (StrictEnc × List ℕ) × ℕ => p) encP encP := .id'
  have hIdI : ComputableInPolyTime (fun q : ((StrictEnc × List ℕ) × ℕ) × ℕ => q)
      (encPair encP encUnary) (encPair encP encUnary) := .id'
  have hEsP := pt_snd (pt_fst (pt_fst hIdP))
  have hQP := pt_fst hIdI
  have hI := pt_snd hIdI
  have hEsQ := pt_snd (pt_fst (pt_fst hQP))
  have hProjQ := pt_snd (pt_fst hQP)
  have hVQ := pt_snd hQP
  have hEQ := pt_getD defaultEncEdge hEsQ hI
  have hInc : ComputableInPolyTime
      (fun q : ((StrictEnc × List ℕ) × ℕ) × ℕ =>
        edgeInc (q.1.1.1.2.getD q.2 defaultEncEdge) q.1.2) (encPair encP encUnary) encBool :=
    pt_or (ComputableInPolyTime.unary_beq (pt_fst (pt_fst hEQ)) hVQ)
      (ComputableInPolyTime.unary_beq (pt_snd (pt_fst hEQ)) hVQ)
  have hList := ComputableInPolyTime.mapWithInput
    (f := fun (p : (StrictEnc × List ℕ) × ℕ) (i : ℕ) =>
      if edgeInc (p.1.1.2.getD i defaultEncEdge) p.2 then p.1.2.getD i 0 else 0)
    (pt_range (pt_len hEsP))
    (pt_ite hInc (pt_getD 0 hProjQ hI) (.const 0))
  exact (unaryListSum_polyTime.comp hList).of_enc_eq fun _ => rfl

private theorem allCritSat_polyTime :
    ComputableInPolyTime (fun p : CritEnc × List ℕ => allCritSat p.1 p.2)
      (encPair encCritEnc (encList encUnary)) encBool := by
  let encP := encPair encCritEnc (encList encUnary)
  let encPV := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : CritEnc × List ℕ => p) encP encP := .id'
  have hIdV : ComputableInPolyTime (fun q : (CritEnc × List ℕ) × ℕ => q) encPV encPV := .id'
  have hQP := pt_fst hIdV
  have hV := pt_snd hIdV
  have hCrit := pt_snd (pt_fst hQP)
  have hLoad := doubledVertexLoad_polyTime.comp (((pt_fst (pt_fst hQP)).prod (pt_snd hQP)).prod hV)
  have hBody := pt_or (pt_not (pt_getD false hCrit hV))
    (ComputableInPolyTime.unary_beq hLoad (.const 2))
  exact (ComputableInPolyTime.allWithInput (pt_range (pt_fst (pt_fst (pt_fst hIdP))))
    hBody).of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for `algCritPRI` (Theorem 4)**. -/
theorem algCritPRI_polyTime :
    ComputableInPolyTime algCritPRI encCritEnc (encOption (encList encUnary)) := by
  have hId : ComputableInPolyTime (fun x : CritEnc => x) encCritEnc encCritEnc := .id'
  have hCond := allCritSat_polyTime.comp (hId.prod algCritPRIProj_polyTime)
  have hSome := (ComputableInPolyTime.optionSome (encList encUnary)).comp algCritPRIProj_polyTime
  have hNone : ComputableInPolyTime (fun _ : CritEnc => (none : Option (List ℕ)))
      encCritEnc (encOption (encList encUnary)) := .const none
  exact (pt_ite hCond hSome hNone).of_enc_eq fun _ => rfl

private lemma critCard_eq_card (cinst : CritEnc) :
    critCard cinst.1.1 cinst.2 = cinst.toCritSet.card := by
  unfold critCard CritEnc.toCritSet
  set l := (List.range cinst.1.1).filter fun v => cinst.2.getD v false
  have hnd : l.Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun v hv => ⟨v, by
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hv)
      exact List.mem_range.mp hm.1⟩)
    (fun v hv => by
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun v hv => ⟨v.val, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, (Finset.mem_filter.mp hv).2⟩), rfl⟩)

private lemma mem_critCopyPairs_iff (cinst : CritEnc) (p : ℕ × ℕ) :
    p ∈ critCopyPairs cinst ↔
      p.1 < cinst.1.2.length ∧ p.2 < 2 * critCard cinst.1.1 cinst.2 + 1 ∧
      isValidCritPair cinst.2 (critCard cinst.1.1 cinst.2)
        (cinst.1.2.getD p.1 defaultEncEdge) p.2 = true := by
  unfold critCopyPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter]
  constructor
  · rintro ⟨⟨i, e⟩, ⟨j, hj, hij⟩, k, ⟨hk, hval⟩, hpk⟩
    cases hij; cases hpk
    exact ⟨hj, hk, hval⟩
  · rintro ⟨hi, hk, hval⟩
    exact ⟨(p.1, cinst.1.2.getD p.1 defaultEncEdge), ⟨p.1, hi, rfl⟩, p.2, ⟨hk, hval⟩, rfl⟩

private lemma critCopyPairs_nodup (cinst : CritEnc) : (critCopyPairs cinst).Nodup := by
  unfold critCopyPairs
  rw [List.nodup_flatMap]
  refine ⟨fun ie _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ?_
    exact List.Nodup.filter _ List.nodup_range
  · refine List.Pairwise.map _ (fun a b hab => ?_) (List.nodup_range (n := cinst.1.2.length))
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hx₂
    exact hab (Prod.mk.inj h2).1.symm

private lemma isValidCritPair_iff_validCritCopy (cinst : CritEnc) (hv : cinst.1.Valid)
    (i : Fin cinst.1.2.length) (k : Fin (2 * cinst.toCritSet.card + 1)) :
    let I := cinst.1.toInstance hv
    let C := cinst.toCritSet
    let orient : Fin cinst.1.2.length → Fin cinst.1.1 :=
      fun e => ⟨(cinst.1.2[e]).1.1, (hv.endpoints_lt e).1⟩
    isValidCritPair cinst.2 (critCard cinst.1.1 cinst.2) (cinst.1.2[i]) k.val = true ↔
      validCritCopy I.graph C orient (i, k) := by
  have hc : critCard cinst.1.1 cinst.2 = cinst.toCritSet.card := critCard_eq_card cinst
  have hlink := cinst.1.toInstance_isLink hv i
  have hoth : otherEnd (cinst.1.toInstance hv).graph i
      ⟨(cinst.1.2[i]).1.1, (hv.endpoints_lt i).1⟩ =
      ⟨(cinst.1.2[i]).1.2, (hv.endpoints_lt i).2⟩ :=
    otherEnd_eq_of_isLink hlink
  have hmemC : ∀ u : Fin cinst.1.1, u ∈ cinst.toCritSet ↔ cinst.2.getD u.val false = true :=
    fun u => by simp [CritEnc.toCritSet]
  unfold isValidCritPair
  dsimp only
  rw [validCritCopy_iff]
  simp only [critShift_eq]
  rw [hc, hoth, hmemC, hmemC]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ((h0 | ⟨hlt, hu⟩) | ⟨hgt, hv'⟩)
    · exact Or.inl (by omega)
    · simp only [decide_eq_true_eq] at hlt
      exact Or.inr (Or.inl ⟨by omega, hu⟩)
    · simp only [decide_eq_true_eq] at hgt
      exact Or.inr (Or.inr ⟨by omega, hv'⟩)
  · rintro (h0 | ⟨hlt, hu⟩ | ⟨hgt, hv'⟩)
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by simp only [decide_eq_true_eq]; omega, hu⟩)
    · exact Or.inr ⟨by simp only [decide_eq_true_eq]; omega, hv'⟩

/-- Canonical edge orientation for a valid encoded strict roommates instance (picking the first
stored endpoint of each edge). -/
@[expose] def strictEncOrient (inst : StrictEnc) (hv : inst.Valid)
    (e : Fin inst.2.length) : Fin inst.1 :=
  ⟨(inst.2[e]).1.1, (hv.endpoints_lt e).1⟩

private lemma edgePref_bounds_of_valid (inst : StrictEnc) (hv : inst.Valid)
    (i : Fin inst.2.length) (w : ℕ) :
    0 ≤ edgePref inst.2[i] w ∧ edgePref inst.2[i] w < edgePrefBound inst.2 := by
  have hb := edgePrefBound_bounds inst.2 i
  have hp := hv.pref_pos i
  rw [edgePref_eq]
  split_ifs <;> omega

private lemma critCopyEnc_length (cinst : CritEnc) :
    (critCopyEnc cinst).2.length = (critCopyPairs cinst).length := by
  simp [critCopyEnc]

private lemma critCopyPair_mem (cinst : CritEnc) (idx : Fin (critCopyPairs cinst).length) :
    ((critCopyPairs cinst)[idx]).1 < cinst.1.2.length ∧
    ((critCopyPairs cinst)[idx]).2 < 2 * critCard cinst.1.1 cinst.2 + 1 ∧
    isValidCritPair cinst.2 (critCard cinst.1.1 cinst.2)
      (cinst.1.2.getD ((critCopyPairs cinst)[idx]).1 defaultEncEdge)
      ((critCopyPairs cinst)[idx]).2 = true :=
  (mem_critCopyPairs_iff cinst (critCopyPairs cinst)[idx]).mp (List.getElem_mem idx.isLt)

private def critCopyEncToCopy (cinst : CritEnc) (hv : cinst.1.Valid)
    (idx : Fin (critCopyEnc cinst).2.length) :
    CritCopy (cinst.1.toInstance hv).graph cinst.toCritSet (strictEncOrient cinst.1 hv) :=
  let hlen := critCopyEnc_length cinst
  let p := (critCopyPairs cinst)[idx.val]'(by have := idx.isLt; omega)
  let hp := critCopyPair_mem cinst ⟨idx.val, by have := idx.isLt; omega⟩
  let i : Fin cinst.1.2.length := ⟨p.1, hp.1⟩
  let k : Fin (2 * cinst.toCritSet.card + 1) := ⟨p.2, by
    have hc := critCard_eq_card cinst
    have hk := hp.2.1; dsimp only [p, Fin.getElem_fin] at hk ⊢; omega⟩
  ⟨(i, k), (isValidCritPair_iff_validCritCopy cinst hv i k).mp (by
    have hv' := hp.2.2; rwa [getD_of_lt _ _ hp.1] at hv')⟩

private lemma critCopyEncToCopy_bijective (cinst : CritEnc) (hv : cinst.1.Valid) :
    Function.Bijective (critCopyEncToCopy cinst hv) := by
  have hlen := critCopyEnc_length cinst
  have hc := critCard_eq_card cinst
  constructor
  · intro idx₁ idx₂ h
    have h1 : (critCopyEncToCopy cinst hv idx₁).1 = (critCopyEncToCopy cinst hv idx₂).1 :=
      congrArg Subtype.val h
    have hp1 : ((critCopyPairs cinst)[idx₁.val]'(by have := idx₁.isLt; omega)).1 =
        ((critCopyPairs cinst)[idx₂.val]'(by have := idx₂.isLt; omega)).1 :=
      congrArg (fun x => x.1.val) h1
    have hp2 : ((critCopyPairs cinst)[idx₁.val]'(by have := idx₁.isLt; omega)).2 =
        ((critCopyPairs cinst)[idx₂.val]'(by have := idx₂.isLt; omega)).2 :=
      congrArg (fun x => x.2.val) h1
    have hpeq : (critCopyPairs cinst)[idx₁.val]'(by have := idx₁.isLt; omega) =
        (critCopyPairs cinst)[idx₂.val]'(by have := idx₂.isLt; omega) := Prod.ext hp1 hp2
    exact Fin.ext ((List.Nodup.getElem_inj_iff (critCopyPairs_nodup cinst)).mp hpeq)
  · rintro ⟨⟨i, k⟩, hval⟩
    have hmem : (i.val, k.val) ∈ critCopyPairs cinst := by
      rw [mem_critCopyPairs_iff, getD_of_lt _ _ i.isLt]
      exact ⟨i.isLt, by have := k.isLt; omega,
        (isValidCritPair_iff_validCritCopy cinst hv i k).mpr hval⟩
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨j, by omega⟩, Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · exact congrArg Prod.fst hjeq
    · exact congrArg Prod.snd hjeq

private noncomputable def critCopyEncEquiv (cinst : CritEnc) (hv : cinst.1.Valid) :
    Fin (critCopyEnc cinst).2.length ≃
      CritCopy (cinst.1.toInstance hv).graph cinst.toCritSet (strictEncOrient cinst.1 hv) :=
  Equiv.ofBijective (critCopyEncToCopy cinst hv) (critCopyEncToCopy_bijective cinst hv)

private lemma critCopyEncEquiv_fst_val (cinst : CritEnc) (hv : cinst.1.Valid)
    (idx : Fin (critCopyEnc cinst).2.length) :
    (critCopyEncEquiv cinst hv idx).1.1.val =
      ((critCopyPairs cinst)[idx.val]'(by
        have := idx.isLt; have := critCopyEnc_length cinst; omega)).1 :=
  rfl

private lemma critCopyEncEquiv_snd_val (cinst : CritEnc) (hv : cinst.1.Valid)
    (idx : Fin (critCopyEnc cinst).2.length) :
    (critCopyEncEquiv cinst hv idx).1.2.val =
      ((critCopyPairs cinst)[idx.val]'(by
        have := idx.isLt; have := critCopyEnc_length cinst; omega)).2 :=
  rfl

private lemma critCopyEnc_getElem (cinst : CritEnc) (hv : cinst.1.Valid)
    (idx : Fin (critCopyEnc cinst).2.length) :
    (critCopyEnc cinst).2[idx] =
      critCopyEdge (critCard cinst.1.1 cinst.2) (edgePrefBound cinst.1.2)
        (cinst.1.2[(critCopyEncEquiv cinst hv idx).1.1])
        (critCopyEncEquiv cinst hv idx).1.2.val := by
  have hlen := critCopyEnc_length cinst
  have hi := critCopyEncEquiv_fst_val cinst hv idx
  have hk := critCopyEncEquiv_snd_val cinst hv idx
  have hlt : ((critCopyPairs cinst)[idx.val]'(by have := idx.isLt; omega)).1 <
      cinst.1.2.length := by
    rw [← hi]; exact (critCopyEncEquiv cinst hv idx).1.1.isLt
  have hstep : (critCopyEnc cinst).2[idx] =
      critCopyEdge (critCard cinst.1.1 cinst.2) (edgePrefBound cinst.1.2)
        (cinst.1.2.getD ((critCopyPairs cinst)[idx.val]'(by have := idx.isLt; omega)).1
          defaultEncEdge)
        ((critCopyPairs cinst)[idx.val]'(by have := idx.isLt; omega)).2 := by
    change (critCopyEnc cinst).2[idx.val]'idx.isLt = _
    simp only [critCopyEnc, List.getElem_map]
  rw [hstep, getD_of_lt _ _ hlt]
  refine congrArg₂ (critCopyEdge (critCard cinst.1.1 cinst.2) (edgePrefBound cinst.1.2)) ?_ hk.symm
  change cinst.1.2[((critCopyPairs cinst)[idx.val]'(by have := idx.isLt; omega)).1]'hlt =
    cinst.1.2[(critCopyEncEquiv cinst hv idx).1.1.val]'(critCopyEncEquiv cinst hv idx).1.1.isLt
  simp only [hi]

private lemma critCopyEnc_edgePref (cinst : CritEnc) (hv : cinst.1.Valid)
    (w : Fin cinst.1.1) (idx : Fin (critCopyEnc cinst).2.length) :
    edgePref (critCopyEnc cinst).2[idx] w.val =
      (critLevel (strictEncOrient cinst.1 hv) w (critCopyEncEquiv cinst hv idx) +
        (critCard cinst.1.1 cinst.2 : ℤ)) * edgePrefBound cinst.1.2 +
        edgePref (cinst.1.2[(critCopyEncEquiv cinst hv idx).1.1]) w.val := by
  have hc : critCard cinst.1.1 cinst.2 = cinst.toCritSet.card := critCard_eq_card cinst
  have hk_le : (critCopyEncEquiv cinst hv idx).1.2.val ≤ 2 * critCard cinst.1.1 cinst.2 := by
    have := (critCopyEncEquiv cinst hv idx).1.2.isLt; omega
  rw [critCopyEnc_getElem cinst hv idx]
  simp only [edgePref_eq]; unfold critCopyEdge
  dsimp only
  by_cases hw : w = strictEncOrient cinst.1 hv (critCopyEncEquiv cinst hv idx).1.1
  · have hbeq : ((cinst.1.2[(critCopyEncEquiv cinst hv idx).1.1]).1.1 == w.val) = true := by
      simp only [beq_iff_eq]; exact (congrArg Fin.val hw).symm
    rw [critLevel_of_eq _ hw, hbeq, critShift_eq]
    simp only [↓reduceIte, hc]
    congr 1; ring
  · have hbeq : ((cinst.1.2[(critCopyEncEquiv cinst hv idx).1.1]).1.1 == w.val) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; exact hw (Fin.ext heq.symm)
    rw [critLevel_of_ne _ hw, hbeq, critShift_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, hc]
    congr 1; congr 1; omega

private lemma critCopyEnc_valid (cinst : CritEnc) (hv : cinst.1.Valid) :
    (critCopyEnc cinst).Valid := by
  let eIso := critCopyEncEquiv cinst hv
  refine ⟨fun idx => ?_, fun idx => ?_, fun idx => ?_, fun w idx₁ idx₂ hi₁ hi₂ hne => ?_⟩
  · rw [critCopyEnc_getElem cinst hv idx]; exact hv.endpoints_lt (eIso idx).1.1
  · rw [critCopyEnc_getElem cinst hv idx]; exact hv.loopless (eIso idx).1.1
  · rw [critCopyEnc_getElem cinst hv idx]
    have hb := edgePrefBound_bounds cinst.1.2 (eIso idx).1.1
    have hp := hv.pref_pos (eIso idx).1.1
    unfold critCopyEdge; dsimp only
    have hM : 0 < edgePrefBound cinst.1.2 := by omega
    have hnn₁ : (0 : ℤ) ≤ ((eIso idx).1.2.val : ℤ) := Nat.cast_nonneg _
    have hnn₂ : (0 : ℤ) ≤ ((2 * critCard cinst.1.1 cinst.2 - (eIso idx).1.2.val : ℕ) : ℤ) :=
      Nat.cast_nonneg _
    refine ⟨by nlinarith, by nlinarith⟩
  · have hinc₁ : edgeInc (cinst.1.2[(eIso idx₁).1.1]) w.val = true := by
      rw [critCopyEnc_getElem cinst hv idx₁] at hi₁; exact hi₁
    have hinc₂ : edgeInc (cinst.1.2[(eIso idx₂).1.1]) w.val = true := by
      rw [critCopyEnc_getElem cinst hv idx₂] at hi₂; exact hi₂
    have hpe₁ := edgePref_bounds_of_valid cinst.1 hv (eIso idx₁).1.1 w.val
    have hpe₂ := edgePref_bounds_of_valid cinst.1 hv (eIso idx₂).1.1 w.val
    let w' : Fin cinst.1.1 := w
    rw [critCopyEnc_edgePref cinst hv w' idx₁, critCopyEnc_edgePref cinst hv w' idx₂]
    intro heq
    have ⟨hl, hp⟩ := (mixedRadix_eq_iff hpe₁.1 hpe₁.2 hpe₂.1 hpe₂.2).mp heq
    by_cases he : (eIso idx₁).1.1 = (eIso idx₂).1.1
    · exact hne (eIso.injective (critCopy_eq_of_edge_level (v := w') he (by
        change critLevel (strictEncOrient cinst.1 hv) w' (critCopyEncEquiv cinst hv idx₁) =
          critLevel (strictEncOrient cinst.1 hv) w' (critCopyEncEquiv cinst hv idx₂)
        omega)))
    · exact hv.pref_strict w' (eIso idx₁).1.1 (eIso idx₂).1.1 hinc₁ hinc₂ he hp

/-- Core semantic soundness for `algCritPRIProj`: the projection is always a half-matching equal to
`metaProjection critCopyProj M'` for a weakly stable half-matching `M'` of `critCopyInstance`. -/
theorem algCritPRIProj_exists_stable (cinst : CritEnc) (hv : cinst.1.Valid)
    [Fintype (CritCopy (cinst.1.toInstance hv).graph cinst.toCritSet
      (strictEncOrient cinst.1 hv))] :
    ∃ M' : CritCopy (cinst.1.toInstance hv).graph cinst.toCritSet
        (strictEncOrient cinst.1 hv) → ℝ,
      IsHalfMatching (critCopyInstance (cinst.1.toInstance hv) cinst.toCritSet
        (strictEncOrient cinst.1 hv)).graph M' ∧
      (critCopyInstance (cinst.1.toInstance hv) cinst.toCritSet
        (strictEncOrient cinst.1 hv)).toRoommatesInstance.IsWeaklyStable M' ∧
      decodeHalfMatching cinst.1.2.length (algCritPRIProj cinst) =
        metaProjection critCopyProj M' := by
  classical
  let I := cinst.1.toInstance hv
  let C := cinst.toCritSet
  let orient := strictEncOrient cinst.1 hv
  let pairs := critCopyPairs cinst
  let CEnc := critCopyEnc cinst
  have hlen : CEnc.2.length = pairs.length := critCopyEnc_length cinst
  let eIso := critCopyEncEquiv cinst hv
  have hCv : CEnc.Valid := critCopyEnc_valid cinst hv
  let I₁ : StrictRoommatesInstance (Fin cinst.1.1) (Fin CEnc.2.length) := CEnc.toInstance hCv
  let I₂ := critCopyInstance I C orient
  have hlink : ∀ (idx : Fin CEnc.2.length) (u v : Fin cinst.1.1),
      I₁.graph.IsLink idx u v ↔ I₂.graph.IsLink (eIso idx) u v := by
    intro idx u v
    rw [critCopyInstance_isLink, Multigraph.isLink_iff, Multigraph.isLink_iff]
    have hgi := critCopyEnc_getElem cinst hv idx
    have hu : (CEnc.2[idx]).1.1 = (cinst.1.2[(eIso idx).1.1]).1.1 := by rw [hgi]; rfl
    have hv' : (CEnc.2[idx]).1.2 = (cinst.1.2[(eIso idx).1.1]).1.2 := by rw [hgi]; rfl
    have hl1 := CEnc.toInstance_isLink hCv idx
    have hl2 := cinst.1.toInstance_isLink hv (eIso idx).1.1
    rw [Multigraph.isLink_iff] at hl1 hl2
    change (CEnc.toInstance hCv).graph.ends idx = s(u, v) ↔
      (cinst.1.toInstance hv).graph.ends (eIso idx).1.1 = s(u, v)
    rw [hl1, hl2]
    simp only [hu, hv']
    exact Iff.rfl
  have hord : ∀ (w : Fin cinst.1.1) (idx₁ idx₂ : Fin CEnc.2.length),
      I₁.graph.Inc idx₁ w → I₁.graph.Inc idx₂ w →
      (I₁.pref w idx₁ < I₁.pref w idx₂ ↔ I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)) := by
    intro w idx₁ idx₂ hi₁ hi₂
    have hinc₁ : edgeInc CEnc.2[idx₁] w.val = true := (CEnc.toInstance_inc_iff hCv idx₁ w).mp hi₁
    have hinc₂ : edgeInc CEnc.2[idx₂] w.val = true := (CEnc.toInstance_inc_iff hCv idx₂ w).mp hi₂
    have hpref₁ : I₁.pref w idx₁ = (edgePref CEnc.2[idx₁] w.val : ℝ) :=
      CEnc.toInstance_pref_of_inc hCv hinc₁
    have hpref₂ : I₁.pref w idx₂ = (edgePref CEnc.2[idx₂] w.val : ℝ) :=
      CEnc.toInstance_pref_of_inc hCv hinc₂
    have hincI₁ : edgeInc (cinst.1.2[(eIso idx₁).1.1]) w.val = true := by
      rw [critCopyEnc_getElem cinst hv idx₁] at hinc₁; exact hinc₁
    have hincI₂ : edgeInc (cinst.1.2[(eIso idx₂).1.1]) w.val = true := by
      rw [critCopyEnc_getElem cinst hv idx₂] at hinc₂; exact hinc₂
    have hIp₁ : I.pref w (eIso idx₁).1.1 = (edgePref (cinst.1.2[(eIso idx₁).1.1]) w.val : ℝ) :=
      cinst.1.toInstance_pref_of_inc hv hincI₁
    have hIp₂ : I.pref w (eIso idx₂).1.1 = (edgePref (cinst.1.2[(eIso idx₂).1.1]) w.val : ℝ) :=
      cinst.1.toInstance_pref_of_inc hv hincI₂
    have hpe₁ := edgePref_bounds_of_valid cinst.1 hv (eIso idx₁).1.1 w.val
    have hpe₂ := edgePref_bounds_of_valid cinst.1 hv (eIso idx₂).1.1 w.val
    rw [hpref₁, hpref₂, Int.cast_lt, critCopyEnc_edgePref cinst hv w idx₁,
      critCopyEnc_edgePref cinst hv w idx₂, mixedRadix_lt_iff hpe₁.1 hpe₁.2 hpe₂.1 hpe₂.2]
    change (critLevel orient w (eIso idx₁) + (critCard cinst.1.1 cinst.2 : ℤ) <
        critLevel orient w (eIso idx₂) + (critCard cinst.1.1 cinst.2 : ℤ) ∨
        (critLevel orient w (eIso idx₁) + (critCard cinst.1.1 cinst.2 : ℤ) =
          critLevel orient w (eIso idx₂) + (critCard cinst.1.1 cinst.2 : ℤ) ∧
          edgePref (cinst.1.2[(eIso idx₁).1.1]) w.val <
            edgePref (cinst.1.2[(eIso idx₂).1.1]) w.val)) ↔
      I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)
    constructor
    · rintro (hl | ⟨hl, hp⟩)
      · exact critCopyInstance_pref_lt_of_level_lt I C orient (by omega)
      · have hleq : critLevel orient w (eIso idx₁) = critLevel orient w (eIso idx₂) := by omega
        by_contra hge
        have hle := critCopyInstance_pref_le_of_same_level I C orient hleq (not_lt.mp hge)
        rw [hIp₁, hIp₂] at hle
        have hleZ : edgePref (cinst.1.2[(eIso idx₂).1.1]) w.val ≤
            edgePref (cinst.1.2[(eIso idx₁).1.1]) w.val := by exact_mod_cast hle
        omega
    · intro hlt
      have hle_lv := critCopyInstance_level_le_of_pref_le I C orient (le_of_lt hlt)
      rcases lt_or_eq_of_le hle_lv with hlt_lv | heq_lv
      · exact Or.inl (by omega)
      · right; refine ⟨by omega, ?_⟩
        have hle_p := critCopyInstance_pref_le_of_same_level I C orient heq_lv.symm (le_of_lt hlt)
        rw [hIp₁, hIp₂] at hle_p
        have hleZ : edgePref (cinst.1.2[(eIso idx₁).1.1]) w.val ≤
            edgePref (cinst.1.2[(eIso idx₂).1.1]) w.val := by exact_mod_cast hle_p
        have hne_e : (eIso idx₁).1.1 ≠ (eIso idx₂).1.1 := fun he =>
          lt_irrefl _ ((critCopy_eq_of_edge_level he heq_lv) ▸ hlt)
        have hne_p := hv.pref_strict w (eIso idx₁).1.1 (eIso idx₂).1.1 hincI₁ hincI₂ hne_e
        omega
  obtain ⟨hM₁_half, hM₁_stab⟩ := tanList_sound CEnc hCv
  obtain ⟨hM₂_half, hM₂_stab⟩ :=
    StrictRoommatesInstance.isWeaklyStable_of_orderIso (I₁ := I₁) eIso hlink hord hM₁_half hM₁_stab
  refine ⟨fun x => decodeHalfMatching CEnc.2.length (tanList CEnc) (eIso.symm x),
    hM₂_half, hM₂_stab, ?_⟩
  funext i
  rw [decodeHalfMatching_eq, metaProjection_eq]
  unfold algCritPRIProj projCrit
  rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range, unaryListSum_eq_sum,
    sum_map_range_eq_finset]
  rw [Nat.cast_sum, Finset.sum_div]
  have hsum_eq : ∑ idx : Fin pairs.length,
      ((if (pairs.getD idx.val (0, 0)).1 == i.val then (tanList CEnc).getD idx.val 0 else 0 : ℕ) :
        ℝ) / 2 =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin CEnc.2.length => (eIso idx).1.1 = i),
        decodeHalfMatching CEnc.2.length (tanList CEnc) idx := by
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun idx => ?_
    rw [getD_of_lt _ _ idx.isLt]
    have hiff : ((pairs[idx.val]'idx.isLt).1 == i.val) = true ↔
        (eIso (finCongr hlen.symm idx)).1.1 = i := by
      simp only [beq_iff_eq, Fin.ext_iff, eIso, critCopyEncEquiv_fst_val]; rfl
    by_cases h : (eIso (finCongr hlen.symm idx)).1.1 = i
    · have ht : ((pairs[idx.val]'idx.isLt).1 == i.val) = true := hiff.mpr h
      simp only [ht, h, ↓reduceIte, decodeHalfMatching_eq]; rfl
    · have hf : ((pairs[idx.val]'idx.isLt).1 == i.val) = false :=
        Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
      simp only [hf, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
  rw [hsum_eq]
  refine Finset.sum_bij (fun idx _ => eIso idx)
    (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
    (fun _ _ _ _ h => eIso.injective h)
    (fun c hc => ⟨eIso.symm c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [critCopyProj_eq] using (Finset.mem_filter.mp hc).2⟩,
      eIso.apply_symm_apply c⟩)
    (fun idx _ => by simp)

private lemma doubledVertexLoad_eq_two_mul_vertexLoad (inst : StrictEnc) (hv : inst.Valid)
    (proj : List ℕ) (v : Fin inst.1) :
    (doubledVertexLoad inst proj v.val : ℝ) / 2 =
      vertexLoad (inst.toInstance hv).graph (decodeHalfMatching inst.2.length proj) v := by
  classical
  unfold doubledVertexLoad
  have hincF : incEdges (inst.toInstance hv).graph v =
      Finset.univ.filter (fun i => (inst.toInstance hv).graph.Inc i v) := by
    ext i; simp [mem_incEdges]
  rw [unaryListSum_eq_sum, sum_map_range_eq_finset, Nat.cast_sum, Finset.sum_div, vertexLoad_eq,
    hincF, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_of_lt _ _ i.isLt, inst.toInstance_inc_iff hv i v]
  dsimp only [Fin.getElem_fin]
  by_cases h : edgeInc (inst.2[i.val]'i.isLt) v.val = true
  · simp only [h, ↓reduceIte, decodeHalfMatching_eq]
  · have hf : edgeInc (inst.2[i.val]'i.isLt) v.val = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]

private lemma allCritSat_eq_true_iff (cinst : CritEnc) (hv : cinst.1.Valid) (proj : List ℕ) :
    allCritSat cinst proj = true ↔
      ∀ v ∈ cinst.toCritSet,
        IsSaturated (cinst.1.toInstance hv).graph (decodeHalfMatching cinst.1.2.length proj) v := by
  unfold allCritSat
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h v hvC
    have hmem := (Finset.mem_filter.mp hvC).2
    have hsat := h v.val v.isLt
    rcases hsat with hf | h2
    · rw [hmem] at hf; cases hf
    · rw [isSaturated_iff, ← doubledVertexLoad_eq_two_mul_vertexLoad cinst.1 hv proj v, h2]
      norm_num
  · intro h v hvlt
    by_cases hc : cinst.2.getD v false = true
    · right
      have hvC : (⟨v, hvlt⟩ : Fin cinst.1.1) ∈ cinst.toCritSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hsat := (isSaturated_iff ..).mp (h ⟨v, hvlt⟩ hvC)
      rw [← doubledVertexLoad_eq_two_mul_vertexLoad cinst.1 hv proj ⟨v, hvlt⟩] at hsat
      have hreal : (doubledVertexLoad cinst.1 proj v : ℝ) = (2 : ℕ) := by norm_num; linarith
      exact Nat.cast_injective hreal
    · exact Or.inl (Bool.eq_false_iff.mpr hc)

/-- **Decision correctness of `algCritPRI` (Theorem 4, `thm:popcrit`)**: `algCritPRI cinst`
succeeds (`isSome = true`) if and only if a critical fractional-matching exists for `C`. -/
theorem algCritPRI_isSome_iff (cinst : CritEnc) (hv : cinst.1.Valid) :
    (algCritPRI cinst).isSome = true ↔
      ∃ N₀, IsCriticalMatching (cinst.1.toInstance hv).graph cinst.toCritSet N₀ := by
  classical
  let I := cinst.1.toInstance hv
  let C := cinst.toCritSet
  let orient : Fin cinst.1.2.length → Fin cinst.1.1 := strictEncOrient cinst.1 hv
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (cinst.1.toInstance_isLink hv e)
  obtain ⟨M', hM'_half, hM'_stab, hproj⟩ := algCritPRIProj_exists_stable cinst hv
  have hM_half :
      IsHalfMatching I.graph (decodeHalfMatching cinst.1.2.length (algCritPRIProj cinst)) := by
    rw [hproj]
    exact isHalfMatching_metaProjection I.graph critCopyProj
      (by rwa [critCopyInstance_graph_eq] at hM'_half)
  unfold algCritPRI
  constructor
  · intro hsome
    have hsat : allCritSat cinst (algCritPRIProj cinst) = true := by
      by_contra hf
      simp only [hf, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hsome
    exact ⟨decodeHalfMatching cinst.1.2.length (algCritPRIProj cinst), hM_half.toFractional,
      (allCritSat_eq_true_iff cinst hv (algCritPRIProj cinst)).mp hsat⟩
  · intro hex
    have hcrit := popCrit_isCritical_of_stable I C horient hM'_half hM'_stab hex
    have hsat : allCritSat cinst (algCritPRIProj cinst) = true := by
      rw [allCritSat_eq_true_iff cinst hv]
      rw [hproj]
      exact hcrit.saturates
    simp only [hsat, ↓reduceIte, Option.isSome_some]

/-- **Semantic soundness of `algCritPRI` (Theorem 4, `thm:popcrit`, `main.tex:601-603`)**:
whenever `algCritPRI cinst = some out`, decoding `out` produces a half-integral extra-popular
(hence popular) critical fractional-matching for `C`. -/
theorem algCritPRI_sound (cinst : CritEnc) (hv : cinst.1.Valid) {out : List ℕ}
    (hout : algCritPRI cinst = some out) :
    let I := cinst.1.toInstance hv
    let C := cinst.toCritSet
    let M := decodeHalfMatching cinst.1.2.length out
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularCritical C M ∧
    I.IsPopularCritical C M := by
  classical
  let I := cinst.1.toInstance hv
  let C := cinst.toCritSet
  let orient : Fin cinst.1.2.length → Fin cinst.1.1 := strictEncOrient cinst.1 hv
  have horient : ∀ e, I.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (cinst.1.toInstance_isLink hv e)
  have hex : ∃ N₀, IsCriticalMatching I.graph C N₀ :=
    (algCritPRI_isSome_iff cinst hv).mp (by simp [hout])
  have hout_eq : out = algCritPRIProj cinst := by
    unfold algCritPRI at hout
    dsimp only at hout
    split_ifs at hout
    exact (Option.some.inj hout).symm
  obtain ⟨M', hM'_half, hM'_stab, hproj⟩ := algCritPRIProj_exists_stable cinst hv
  dsimp only
  rw [hout_eq, hproj]
  exact thm_popcrit_of_stable I C horient hM'_half hM'_stab hex

end AlgCritPRI

end Papers.arxiv_2409_16173
