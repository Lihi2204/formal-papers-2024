module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.Totalization
public import Papers.arxiv_2402_13163.AbstractJump

/-!
# The Totalizing Jump Operator on Weihrauch Degrees

This module defines and studies the totalizing jump operator $\mathsf{tJ}(f)$ (`totJump`) and
its iterates (`totJumpIter`), establishes the input-passing equivalence with `inputTotJump`,
characterizes $\mathsf{tJ}(f)$ as the greatest totalization of problems reducible or equivalent to
$f$ on Baire space (along with the represented-codomain counterexample), and proves that `totJump`
induces a jump operator (`IsJumpOperator` / `JumpPartialOrder`) on both `WeihrauchDegree` and the
strong Weihrauch degrees on Baire space under standard Lean axioms for Andrews, Lempp, Marcone,
Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Definition 3.1 (`totJump`, `totJumpIter`) and Remark 3.2 (`inputTotJump`,
  `strongWeihrauchEquiv_inputTotJump_totJump`).
- Theorem 3.3 (`isGreatest_totJump_degree_le`, `isGreatest_totJump_degree_equiv`) and the
  represented-codomain counterexample
  (`exists_represented_not_weihrauchReducible_totalize_totJump`).
- Theorem 3.4 & Remark 3.5 (`strongWeihrauchStrictLt_totJump`, `weihrauchStrictLt_totJump`,
  `weihrauchReducible_totJump_of_weihrauchReducible`, `totJumpDegree`,
  `isJumpOperator_totJumpDegree`, `instJumpPartialOrderWeihrauchDegree`,
  `StrongWeihrauchDegreeBaire`, `isJumpOperator_strongTotJumpDegree`).

## Main declarations

- `Papers.arxiv_2402_13163.totJumpValid`, `Papers.arxiv_2402_13163.totJump`,
  `Papers.arxiv_2402_13163.totJumpIter`, `Papers.arxiv_2402_13163.inputTotJump`.
- `Papers.arxiv_2402_13163.isGreatest_totJump_degree_le`,
  `Papers.arxiv_2402_13163.isGreatest_totJump_degree_equiv`,
  `Papers.arxiv_2402_13163.exists_represented_not_weihrauchReducible_totalize_totJump`.
- `Papers.arxiv_2402_13163.totJumpDegree`,
  `Papers.arxiv_2402_13163.isJumpOperator_totJumpDegree`,
  `Papers.arxiv_2402_13163.instJumpPartialOrderWeihrauchDegree`,
  `Papers.arxiv_2402_13163.StrongWeihrauchDegreeBaire`,
  `Papers.arxiv_2402_13163.isJumpOperator_strongTotJumpDegree`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 3
  `\label{sec:tot-jump}`, lines 374–569): Definition 3.1 (`\thlabel{def:tot-jump}`), Remark 3.2,
  Theorem 3.3 (`\thlabel{thm:jump=max_tot}`), represented-codomain counterexample (lines
  488–493), Theorem 3.4, and Remark 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section Helpers

private lemma isType2Computable_some_comp {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : IsType2Computable (fun p ↦ Part.some (g p)))
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (g (f p))) := by
  simpa only [Part.bind_some] using hg.comp hf

private lemma isType2Computable_comp_some (F : (ℕ → ℕ) →. (ℕ → ℕ))
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ F (g p)) := by
  have heq : (fun p ↦ (Part.some (g p)).bind fun x ↦ F x) = fun p ↦ F (g p) :=
    funext fun p ↦ Part.bind_some (g p) F
  exact heq ▸ hF.comp hg

private lemma isType2Computable_some_pair {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (pairStream (f p) (g p))) := by
  have heq : (fun p ↦ (Part.some (f p)).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
      fun p ↦ Part.some (pairStream (f p) (g p)) := funext fun _ ↦ by simp
  exact heq ▸ hf.pair hg

private lemma isType2Computable_bind_comp_pair_some {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hG : IsType2Computable G) (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ (F p).bind fun x ↦ G (pairStream x (g p))) := by
  have heq : (fun p ↦ ((F p).bind fun x ↦ (Part.some (g p)).map fun y ↦ pairStream x y).bind G) =
      fun p ↦ (F p).bind fun x ↦ G (pairStream x (g p)) := by
    funext p; refine Part.ext fun z ↦ ?_
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, h1, hz⟩ := Part.mem_bind_iff.mp h
      obtain ⟨a, ha, h2⟩ := Part.mem_bind_iff.mp h1
      obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp h2
      rw [Part.mem_some_iff] at hy; subst hy
      exact Part.mem_bind_iff.mpr ⟨a, ha, hz⟩
    · obtain ⟨a, ha, hz⟩ := Part.mem_bind_iff.mp h
      exact Part.mem_bind_iff.mpr ⟨pairStream a (g p),
        Part.mem_bind_iff.mpr ⟨a, ha, (Part.mem_map_iff _).mpr ⟨g p, Part.mem_some _, rfl⟩⟩, hz⟩
  exact heq ▸ hG.comp (hF.pair hg)

private lemma isType2Computable_tag2 (e i : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (prependTag e (prependTag i p))) :=
  isType2Computable_some_comp (isType2Computable_prependTag e) (isType2Computable_prependTag i)

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

private lemma isType2Computable_tail3 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream (tailStream p)))) :=
  isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
    isType2Computable_tail2 isType2Computable_tailStream

private lemma isType2Computable_fst_tail :
    IsType2Computable (fun s : ℕ → ℕ ↦ Part.some (fstStream (tailStream s))) :=
  isType2Computable_some_comp isType2Computable_fstStream isType2Computable_tailStream

private lemma isType2Computable_snd_tail :
    IsType2Computable (fun s : ℕ → ℕ ↦ Part.some (sndStream (tailStream s))) :=
  isType2Computable_some_comp isType2Computable_sndStream isType2Computable_tailStream

private lemma isType2Computable_evalType2_tail :
    IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) :=
  (funext univType2_def : univType2 = fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) ▸
    isType2Computable_univType2

private lemma isType2Computable_head_transform {k : ℕ}
    (hdr : List ℕ → ℕ → ℕ) (hhdr : Computable₂ hdr)
    (outIdx : ℕ → ℕ) (hout : Computable outIdx) (F : (ℕ → ℕ) → ℕ → ℕ)
    (hF : ∀ (p : ℕ → ℕ) (m : ℕ), m < k → F p m = hdr (prefixWord p k) m)
    (hF_tail : ∀ (p : ℕ → ℕ) (m : ℕ), F p (k + m) = p (outIdx m)) :
    IsType2Computable (fun p ↦ Part.some (F p)) := by
  let req : List ℕ → ℕ → ℕ := fun _ m ↦ bif decide (m < k) then k else outIdx (m - k) + 1
  let out : List ℕ → ℕ → ℕ := fun w m ↦
    bif decide (m < k) then hdr (w.take k) m else w.getD (outIdx (m - k)) 0
  have hlt : Computable fun m : ℕ ↦ decide (m < k) :=
    Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const k)
  have hsub : Computable fun m : ℕ ↦ m - k :=
    Primrec.nat_sub.to_comp.comp Computable.id (Computable.const k)
  have hreq_comp : Computable₂ req :=
    (Computable.cond (hlt.comp Computable.snd) (Computable.const k)
      (Computable.succ.comp (hout.comp (hsub.comp Computable.snd)))).to₂
  have htake : Computable fun wm : List ℕ × ℕ ↦ wm.1.take k :=
    Primrec.list_take.to_comp.comp (Computable.const k) Computable.fst
  have hout_comp : Computable₂ out :=
    (Computable.cond (hlt.comp Computable.snd) (hhdr.comp htake Computable.snd)
      ((Primrec.list_getD 0).to_comp.comp Computable.fst
        (hout.comp (hsub.comp Computable.snd)))).to₂
  refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
    (fun u v m huv hm ↦ ?_) (fun p m ↦ ?_)
  · dsimp only [req, out] at hm ⊢; rcases huv with ⟨t, rfl⟩
    cases hmk : decide (m < k)
    · simp only [hmk, Bool.cond_false] at hm ⊢
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (Nat.lt_of_succ_le hm)]
    · simp only [hmk, Bool.cond_true] at hm ⊢; rw [List.take_append_of_le_length hm]
  · by_cases hmk : m < k
    · refine ⟨k, by simp [req, hmk], ?_⟩
      simp [out, hmk, List.take_of_length_le (length_prefixWord p k).le, hF p m hmk]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hmk)
      refine ⟨outIdx j + 1, by simp [req, hmk], ?_⟩
      simp only [out, hmk, decide_false, Bool.cond_false, Nat.add_sub_cancel_left]
      rw [hF_tail p j, getD_prefixWord p (Nat.lt_succ_self _)]

private lemma isType2Computable_prependTag_head_map (h : ℕ → ℕ) (hh : Computable h)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (h (p 0)) (g p))) := by
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const 0)) hg
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦
      Part.some (prependTag (h (u 0)) (sndStream u))) :=
    isType2Computable_head_transform (k := 1) (fun w _ ↦ h (w.getD 0 0))
      (hh.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const 0))).to₂
      (fun m ↦ 2 * m + 1)
      (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      (fun u ↦ prependTag (h (u 0)) (sndStream u))
      (fun u m hm ↦ by
        obtain rfl : m = 0 := by omega
        rw [prependTag_zero, getD_prefixWord u Nat.zero_lt_one 0])
      (fun u m ↦ by rw [Nat.add_comm 1 m, prependTag_succ, sndStream_apply])
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (h (pairStream (fun _ ↦ p 0) (g p) 0))
        (sndStream (pairStream (fun _ ↦ p 0) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (h (p 0)) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_prependTwoTags_headPair (f₁ f₂ : ℕ × ℕ → ℕ)
    (hf₁ : Computable f₁) (hf₂ : Computable f₂) (outIdx : ℕ → ℕ) (hout : Computable outIdx)
    (F : (ℕ → ℕ) → ℕ → ℕ)
    (hF : ∀ p : ℕ → ℕ, F p = prependTag (f₁ (p 0, p 1))
      (prependTag (f₂ (p 0, p 1)) (fun m ↦ p (outIdx m)))) :
    IsType2Computable (fun p ↦ Part.some (F p)) := by
  refine isType2Computable_head_transform (k := 2)
    (fun w j ↦ Nat.casesOn j (f₁ (w.getD 0 0, w.getD 1 0)) fun _ ↦ f₂ (w.getD 0 0, w.getD 1 0))
    ?_ outIdx hout F ?_ ?_
  · have hw0 : Computable fun w : List ℕ ↦ w.getD 0 0 :=
      (Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0)
    have hw1 : Computable fun w : List ℕ ↦ w.getD 1 0 :=
      (Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 1)
    exact (Computable.nat_casesOn Computable.snd ((hf₁.comp (hw0.pair hw1)).comp Computable.fst)
      ((hf₂.comp (hw0.pair hw1)).comp (Computable.fst.comp Computable.fst)).to₂).to₂
  · intro p m hm
    have hp0 := getD_prefixWord p (by omega : 0 < 2) 0
    have hp1 := getD_prefixWord p (by omega : 1 < 2) 0
    rw [hF p]; rcases m with _ | _ | m
    · rw [prependTag_zero, hp0, hp1]; rfl
    · rw [prependTag_succ, prependTag_zero, hp0, hp1]
    · omega
  · intro p m; rw [hF p, Nat.add_comm 2 m]; simp

private lemma isType2Computable_prependTag_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p c) (g p))) := by
  have hstep := isType2Computable_prependTag_head_map id Computable.id isType2Computable_sndStream
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const c)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p c) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p c) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p c) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_evalType2_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p c) (g p)) := by
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some (fun x ↦ evalType2 (x 0) (tailStream x))
      isType2Computable_evalType2_tail (isType2Computable_prependTag_coord c hg)

private lemma isType2Computable_evalType2_head_map {h : ℕ → ℕ} (hh : Computable h)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun s ↦ Part.some (g s))) :
    IsType2Computable (fun s : ℕ → ℕ ↦ evalType2 (h (s 0)) (g s)) := by
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some (fun x ↦ evalType2 (x 0) (tailStream x))
      isType2Computable_evalType2_tail (isType2Computable_prependTag_head_map _ hh hg)

private lemma exists_primrec_index_pair {F : ℕ × ℕ → (ℕ → ℕ) →. (ℕ → ℕ)}
    (hG : IsType2Computable (fun s : ℕ → ℕ ↦ F (s 0).unpair (tailStream s))) :
    ∃ idx : ℕ × ℕ → ℕ, Primrec idx ∧
      ∀ ab : ℕ × ℕ, ∀ p : ℕ → ℕ, evalType2 (idx ab) p = F ab p := by
  obtain ⟨idx, hprim, hidx⟩ := exists_primrec_index_of_family (α := ℕ × ℕ) (F := F)
    ⟨_, hG, fun ab p ↦ by simp [show Encodable.encode ab = Nat.pair ab.1 ab.2 from rfl]⟩
  exact ⟨idx, hprim, fun ab p ↦ congrFun (hidx ab) p⟩

end Helpers

section TotJumpDef

/-- Validity predicate for input `(e, i, p)` of `totJump f`: `evalType2 e p` halts on a name
in `f.toBaire.dom`, and `evalType2 i (pairStream p q)` halts for every
`q ∈ f.toBaire.toMultifunction r` whenever `r ∈ evalType2 e p`. -/
def totJumpValid {X Y : Type*} (f : Problem X Y) (e i : ℕ) (p : ℕ → ℕ) : Prop :=
  (∃ r ∈ evalType2 e p, r ∈ f.toBaire.dom) ∧
    ∀ r ∈ evalType2 e p, ∀ q ∈ f.toBaire.toMultifunction r,
      (evalType2 i (pairStream p q)).Dom

/-- Definitional equality for `totJumpValid`. -/
theorem totJumpValid_def {X Y : Type*} (f : Problem X Y) (e i : ℕ) (p : ℕ → ℕ) :
    totJumpValid f e i p =
      ((∃ r ∈ evalType2 e p, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 e p, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 i (pairStream p q)).Dom) := by rfl

/-- Characterization of `totJumpValid`. -/
@[grind =] theorem totJumpValid_iff {X Y : Type*} {f : Problem X Y} {e i : ℕ} {p : ℕ → ℕ} :
    totJumpValid f e i p ↔
      (∃ r ∈ evalType2 e p, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 e p, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 i (pairStream p q)).Dom := Iff.rfl

/-- Totalizing jump $\mathsf{tJ}(f)$ of a computational problem `f : Problem X Y`: encodes triples
`(e, i, p)` as `prependTag e (prependTag i p)` and collects all outputs
`evalType2 i (pairStream p q)` for `q ∈ f.toBaire (evalType2 e p)` whenever
`totJumpValid f e i p`, and accepts every stream otherwise. -/
def totJump {X Y : Type*} (f : Problem X Y) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun x ↦
    let e := x 0
    let i := x 1
    let p := tailStream (tailStream x)
    {t : ℕ → ℕ | totJumpValid f e i p →
      ∃ r ∈ evalType2 e p, ∃ q ∈ f.toBaire.toMultifunction r,
        t ∈ evalType2 i (pairStream p q)}⟩

/-- Definitional equality for `totJump`. -/
theorem totJump_def {X Y : Type*} (f : Problem X Y) :
    totJump f = ofBaireMulti ⟨fun x ↦
      let e := x 0
      let i := x 1
      let p := tailStream (tailStream x)
      {t : ℕ → ℕ | totJumpValid f e i p →
        ∃ r ∈ evalType2 e p, ∃ q ∈ f.toBaire.toMultifunction r,
          t ∈ evalType2 i (pairStream p q)}⟩ := by rfl

/-- Input representation of `totJump f`. -/
@[simp, grind =] theorem totJump_ρX {X Y : Type*} (f : Problem X Y) :
    (totJump f).ρX = Representation.idBaire := by
  rw [totJump_def, ofBaireMulti_ρX]

/-- Output representation of `totJump f`. -/
@[simp, grind =] theorem totJump_ρY {X Y : Type*} (f : Problem X Y) :
    (totJump f).ρY = Representation.idBaire := by
  rw [totJump_def, ofBaireMulti_ρY]

/-- `totJump` depends only on the Baire reflection of `f`. -/
@[simp, grind =] theorem totJump_toBaire {X Y : Type*} (f : Problem X Y) :
    totJump f.toBaire = totJump f := by
  simp [totJump_def, totJumpValid_def]

/-- Baire reflection fixes `totJump f`. -/
@[simp, grind =] theorem toBaire_totJump {X Y : Type*} (f : Problem X Y) :
    (totJump f).toBaire = totJump f :=
  toBaire_eq_self (totJump_ρX f) (totJump_ρY f)

/-- Membership characterization for `(totJump f).toMultifunction x`. -/
theorem mem_totJump_toMultifunction_iff {X Y : Type*} {f : Problem X Y} {x t : ℕ → ℕ} :
    t ∈ (totJump f).toMultifunction x ↔
      (totJumpValid f (x 0) (x 1) (tailStream (tailStream x)) →
        ∃ r ∈ evalType2 (x 0) (tailStream (tailStream x)),
          ∃ q ∈ f.toBaire.toMultifunction r,
            t ∈ evalType2 (x 1) (pairStream (tailStream (tailStream x)) q)) := by
  rw [totJump_def, ofBaireMulti_toMultifunction]; rfl

/-- Output set of `totJump f` on valid triples `(e, i, p)`. -/
theorem totJump_toMultifunction_of_totJumpValid {X Y : Type*} {f : Problem X Y}
    {e i : ℕ} {p : ℕ → ℕ} (h : totJumpValid f e i p) :
    (totJump f).toMultifunction (prependTag e (prependTag i p)) =
      {t : ℕ → ℕ | ∃ r ∈ evalType2 e p, ∃ q ∈ f.toBaire.toMultifunction r,
        t ∈ evalType2 i (pairStream p q)} := by
  ext t; simp only [mem_totJump_toMultifunction_iff, prependTag_zero, prependTag_succ,
    tailStream_prependTag, Set.mem_ofPred_eq]
  exact ⟨fun ht ↦ ht h, fun ht _ ↦ ht⟩

/-- Output set of `totJump f` on invalid triples `(e, i, p)` is `Set.univ`. -/
theorem totJump_toMultifunction_of_not_totJumpValid {X Y : Type*} {f : Problem X Y}
    {e i : ℕ} {p : ℕ → ℕ} (h : ¬ totJumpValid f e i p) :
    (totJump f).toMultifunction (prependTag e (prependTag i p)) = Set.univ := by
  ext t; simp only [mem_totJump_toMultifunction_iff, prependTag_zero, prependTag_succ,
    tailStream_prependTag, Set.mem_univ, iff_true]
  exact fun hv ↦ (h hv).elim

/-- The multi-function domain of `totJump f` is `Set.univ`. -/
@[simp, grind =] theorem totJump_toMultifunction_dom {X Y : Type*} (f : Problem X Y) :
    (totJump f).toMultifunction.dom = Set.univ := by
  ext x; simp only [Multifunction.mem_dom_iff, Set.nonempty_def, mem_totJump_toMultifunction_iff,
    Set.mem_univ, iff_true]
  classical
  by_cases hvalid : totJumpValid f (x 0) (x 1) (tailStream (tailStream x))
  · obtain ⟨⟨r, hr, q, hq⟩, hdom⟩ := hvalid
    obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom r hr q hq)
    exact ⟨t, fun _ ↦ ⟨r, hr, q, hq, ht⟩⟩
  · exact ⟨fun _ ↦ 0, fun hv ↦ (hvalid hv).elim⟩

/-- The input domain of `totJump f` is `Set.univ`. -/
@[grind =] theorem totJump_dom {X Y : Type*} (f : Problem X Y) :
    (totJump f).dom = Set.univ := totJump_toMultifunction_dom f

/-- The realizer domain of `totJump f` is `Set.univ`. -/
@[simp, grind =] theorem totJump_realizerDom {X Y : Type*} (f : Problem X Y) :
    (totJump f).realizerDom = Set.univ := by
  ext p; simp [Problem.mem_realizerDom_iff, Representation.isName_iff_mem, Problem.dom_eq]

/-- For every computational problem `f`, `Problem.idBaire` Weihrauch reduces to `totJump f`. -/
theorem weihrauchReducible_idBaire_totJump {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible Problem.idBaire (totJump f) :=
  weihrauchReducible_idBaire_of_realizerDom_eq_univ (totJump_realizerDom f)

/-- Finite iterates of the totalizing jump: `totJumpIter f 0 = f.toBaire` and
`totJumpIter f (n + 1) = totJump (totJumpIter f n)`. -/
def totJumpIter {X Y : Type*} (f : Problem X Y) : ℕ → Problem (ℕ → ℕ) (ℕ → ℕ)
  | 0 => f.toBaire
  | n + 1 => totJump (totJumpIter f n)

/-- Zero-step iterate `totJumpIter f 0`. -/
@[simp, grind =] theorem totJumpIter_zero {X Y : Type*} (f : Problem X Y) :
    totJumpIter f 0 = f.toBaire := by rfl

/-- One-step iterate `totJumpIter f 1`. -/
@[grind =] theorem totJumpIter_one {X Y : Type*} (f : Problem X Y) :
    totJumpIter f 1 = totJump f := by simp [totJumpIter]

/-- Successor-step iterate `totJumpIter f (n + 1)`. -/
@[simp, grind =] theorem totJumpIter_succ {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    totJumpIter f (n + 1) = totJump (totJumpIter f n) := by rfl

/-- Input representation of `totJumpIter f n`. -/
@[simp, grind =] theorem totJumpIter_ρX {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (totJumpIter f n).ρX = Representation.idBaire := by cases n <;> simp

/-- Output representation of `totJumpIter f n`. -/
@[simp, grind =] theorem totJumpIter_ρY {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (totJumpIter f n).ρY = Representation.idBaire := by cases n <;> simp

/-- Baire reflection fixes `totJumpIter f n`. -/
@[simp, grind =] theorem toBaire_totJumpIter {X Y : Type*} (f : Problem X Y) (n : ℕ) :
    (totJumpIter f n).toBaire = totJumpIter f n :=
  toBaire_eq_self (totJumpIter_ρX f n) (totJumpIter_ρY f n)

end TotJumpDef

section RemarkInputTotJump

/-- Alternative version of the totalizing jump (`inputTotJump f`) where `evalType2 (x 0)` and
`evalType2 (x 1)` receive the full stream `x = prependTag e (prependTag i p)` rather than only
the tail `p`. -/
def inputTotJump {X Y : Type*} (f : Problem X Y) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun x ↦
    {t : ℕ → ℕ |
      ((∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 (x 1) (pairStream x q)).Dom) →
      ∃ r ∈ evalType2 (x 0) x, ∃ q ∈ f.toBaire.toMultifunction r,
        t ∈ evalType2 (x 1) (pairStream x q)}⟩

/-- Definitional equality for `inputTotJump`. -/
theorem inputTotJump_def {X Y : Type*} (f : Problem X Y) :
    inputTotJump f = ofBaireMulti ⟨fun x ↦
      {t : ℕ → ℕ |
        ((∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
          ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
            (evalType2 (x 1) (pairStream x q)).Dom) →
        ∃ r ∈ evalType2 (x 0) x, ∃ q ∈ f.toBaire.toMultifunction r,
          t ∈ evalType2 (x 1) (pairStream x q)}⟩ := by rfl

/-- Input representation of `inputTotJump f`. -/
@[simp, grind =] theorem inputTotJump_ρX {X Y : Type*} (f : Problem X Y) :
    (inputTotJump f).ρX = Representation.idBaire := by rw [inputTotJump_def, ofBaireMulti_ρX]

/-- Output representation of `inputTotJump f`. -/
@[simp, grind =] theorem inputTotJump_ρY {X Y : Type*} (f : Problem X Y) :
    (inputTotJump f).ρY = Representation.idBaire := by rw [inputTotJump_def, ofBaireMulti_ρY]

/-- Membership characterization for `(inputTotJump f).toMultifunction x`. -/
theorem mem_inputTotJump_toMultifunction_iff {X Y : Type*} {f : Problem X Y} {x t : ℕ → ℕ} :
    t ∈ (inputTotJump f).toMultifunction x ↔
      (((∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
          ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
            (evalType2 (x 1) (pairStream x q)).Dom) →
        ∃ r ∈ evalType2 (x 0) x, ∃ q ∈ f.toBaire.toMultifunction r,
          t ∈ evalType2 (x 1) (pairStream x q)) := by
  rw [inputTotJump_def, ofBaireMulti_toMultifunction]; rfl

/-- Multi-function domain of `inputTotJump f`. -/
@[simp, grind =] theorem inputTotJump_toMultifunction_dom {X Y : Type*} (f : Problem X Y) :
    (inputTotJump f).toMultifunction.dom = Set.univ := by
  ext x
  simp only [Multifunction.mem_dom_iff, Set.nonempty_def, mem_inputTotJump_toMultifunction_iff,
    Set.mem_univ, iff_true]
  classical
  by_cases hvalid :
      (∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 (x 1) (pairStream x q)).Dom
  · obtain ⟨⟨r, hr, q, hq⟩, hdom⟩ := hvalid
    obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom r hr q hq)
    exact ⟨t, fun _ ↦ ⟨r, hr, q, hq, ht⟩⟩
  · exact ⟨fun _ ↦ 0, fun hv ↦ (hvalid hv).elim⟩

/-- Input domain of `inputTotJump f`. -/
@[grind =] theorem inputTotJump_dom {X Y : Type*} (f : Problem X Y) :
    (inputTotJump f).dom = Set.univ := inputTotJump_toMultifunction_dom f

/-- Remark 3.2 (`jump.tex:389-404`): `inputTotJump f` and `totJump f` are strongly Weihrauch
equivalent (`inputTotJump f ≡_sW totJump f`). -/
theorem strongWeihrauchEquiv_inputTotJump_totJump {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchEquiv (inputTotJump f) (totJump f) := by
  have hc_u1 : Computable fun n : ℕ ↦ n.unpair.1 := Computable.fst.comp Computable.unpair
  have hc_u2 : Computable fun n : ℕ ↦ n.unpair.2 := Computable.snd.comp Computable.unpair
  have hc_2m1 : Computable fun m : ℕ ↦ 2 * m + 1 :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
  have h1_idx1 : ∃ idx₁ : ℕ × ℕ → ℕ, Primrec idx₁ ∧ ∀ ei : ℕ × ℕ, ∀ p : ℕ → ℕ,
      evalType2 (idx₁ ei) p = evalType2 ei.1 (prependTag ei.1 (prependTag ei.2 p)) :=
    exists_primrec_index_pair <| isType2Computable_evalType2_head_map hc_u1 <|
      isType2Computable_prependTwoTags_headPair (fun ab ↦ ab.1.unpair.1) (fun ab ↦ ab.1.unpair.2)
        (hc_u1.comp Computable.fst) (hc_u2.comp Computable.fst) Nat.succ Computable.succ
        (fun s : ℕ → ℕ ↦ prependTag (s 0).unpair.1 (prependTag (s 0).unpair.2 (tailStream s)))
        fun s ↦ by ext (_ | _ | m) <;> simp
  obtain ⟨idx₁, hprim₁, hidx₁⟩ := h1_idx1
  have h1_idx2 : ∃ idx₂ : ℕ × ℕ → ℕ, Primrec idx₂ ∧ ∀ ei : ℕ × ℕ, ∀ pq : ℕ → ℕ,
      evalType2 (idx₂ ei) pq = evalType2 ei.2
        (pairStream (prependTag ei.1 (prependTag ei.2 (fstStream pq))) (sndStream pq)) :=
    exists_primrec_index_pair <| isType2Computable_evalType2_head_map hc_u2 <|
      isType2Computable_some_pair
        (isType2Computable_prependTwoTags_headPair
          (fun ab ↦ ab.1.unpair.1) (fun ab ↦ ab.1.unpair.2)
          (hc_u1.comp Computable.fst) (hc_u2.comp Computable.fst) (fun m ↦ 2 * m + 1) hc_2m1
          (fun s : ℕ → ℕ ↦ prependTag (s 0).unpair.1 (prependTag (s 0).unpair.2
            (fstStream (tailStream s)))) fun s ↦ by ext (_ | _ | m) <;> simp)
        isType2Computable_snd_tail
  obtain ⟨idx₂, hprim₂, hidx₂⟩ := h1_idx2
  have h2_idx1 : ∃ idx₁' : ℕ × ℕ → ℕ, Primrec idx₁' ∧ ∀ ei : ℕ × ℕ, ∀ x : ℕ → ℕ,
      evalType2 (idx₁' ei) x = evalType2 ei.1 (tailStream (tailStream x)) :=
    exists_primrec_index_pair (isType2Computable_evalType2_head_map hc_u1 isType2Computable_tail3)
  obtain ⟨idx₁', hprim₁', hidx₁'⟩ := h2_idx1
  have h2_idx2 : ∃ idx₂' : ℕ × ℕ → ℕ, Primrec idx₂' ∧ ∀ ei : ℕ × ℕ, ∀ xq : ℕ → ℕ,
      evalType2 (idx₂' ei) xq =
        evalType2 ei.2 (pairStream (tailStream (tailStream (fstStream xq))) (sndStream xq)) :=
    exists_primrec_index_pair <| isType2Computable_evalType2_head_map hc_u2 <|
      isType2Computable_some_pair
        (isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
          isType2Computable_tail2 isType2Computable_fst_tail)
        isType2Computable_snd_tail
  obtain ⟨idx₂', hprim₂', hidx₂'⟩ := h2_idx2
  let mkΦ : (ℕ × ℕ → ℕ) → (ℕ × ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) := fun a b x ↦
    prependTag (a (x 0, x 1)) (prependTag (b (x 0, x 1)) (tailStream (tailStream x)))
  have hc_mk : ∀ {a b : ℕ × ℕ → ℕ}, Primrec a → Primrec b →
      IsType2Computable (fun x ↦ Part.some (mkΦ a b x)) := fun ha hb ↦
    isType2Computable_prependTwoTags_headPair _ _ ha.to_comp hb.to_comp (fun m ↦ m + 2)
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)) (mkΦ _ _)
      fun x ↦ by ext (_ | _ | m) <;> simp [mkΦ]
  refine ⟨(strongWeihrauchReducible_baire_iff (inputTotJump_ρX f) (inputTotJump_ρY f)
      (totJump_ρX f) (totJump_ρY f)).mpr ⟨fun x ↦ Part.some (mkΦ idx₁ idx₂ x), PFun.id (ℕ → ℕ),
        hc_mk hprim₁ hprim₂, IsType2Computable.id,
        fun x _ ↦ ⟨mkΦ idx₁ idx₂ x, Part.mem_some _, by simp, fun t ht ↦ ?_⟩⟩,
    (strongWeihrauchReducible_baire_iff (totJump_ρX f) (totJump_ρY f) (inputTotJump_ρX f)
      (inputTotJump_ρY f)).mpr ⟨fun x ↦ Part.some (mkΦ idx₁' idx₂' x), PFun.id (ℕ → ℕ),
        hc_mk hprim₁' hprim₂', IsType2Computable.id,
        fun x _ ↦ ⟨mkΦ idx₁' idx₂' x, Part.mem_some _, by simp, fun t ht ↦ ?_⟩⟩⟩
  · refine ⟨t, Part.mem_some t, mem_inputTotJump_toMultifunction_iff.mpr fun hval ↦ ?_⟩
    have hx_eq : prependTag (x 0) (prependTag (x 1) (tailStream (tailStream x))) = x := by
      ext (_ | _ | n) <;> simp
    have ht' := mem_totJump_toMultifunction_iff.mp ht
    simp only [mkΦ, prependTag_zero, prependTag_succ, tailStream_prependTag] at ht'
    have h1 : evalType2 (idx₁ (x 0, x 1)) (tailStream (tailStream x)) = evalType2 (x 0) x := by
      rw [hidx₁ (x 0, x 1), hx_eq]
    have h2 : ∀ q, evalType2 (idx₂ (x 0, x 1)) (pairStream (tailStream (tailStream x)) q) =
        evalType2 (x 1) (pairStream x q) := fun q ↦ by
      simpa [hx_eq] using hidx₂ (x 0, x 1) (pairStream (tailStream (tailStream x)) q)
    have hval' : totJumpValid f (idx₁ (x 0, x 1)) (idx₂ (x 0, x 1))
        (tailStream (tailStream x)) := by
      refine ⟨?_, fun r hr q hq ↦ ?_⟩
      · obtain ⟨r, hr, hd⟩ := hval.1; exact ⟨r, h1 ▸ hr, hd⟩
      · rw [h2 q]; exact hval.2 r (h1 ▸ hr) q hq
    obtain ⟨r, hr, q, hq, ht_out⟩ := ht' hval'
    rw [h1] at hr; rw [h2 q] at ht_out; exact ⟨r, hr, q, hq, ht_out⟩
  · refine ⟨t, Part.mem_some t, mem_totJump_toMultifunction_iff.mpr fun hval ↦ ?_⟩
    have ht' := mem_inputTotJump_toMultifunction_iff.mp ht
    simp only [mkΦ, prependTag_zero, prependTag_succ] at ht'
    have hx_tail : tailStream (tailStream (mkΦ idx₁' idx₂' x)) = tailStream (tailStream x) := by
      simp [mkΦ]
    have he1 : evalType2 (idx₁' (x 0, x 1)) (mkΦ idx₁' idx₂' x) =
        evalType2 (x 0) (tailStream (tailStream x)) := by
      simpa [hx_tail] using hidx₁' (x 0, x 1) (mkΦ idx₁' idx₂' x)
    have he2 : ∀ q, evalType2 (idx₂' (x 0, x 1)) (pairStream (mkΦ idx₁' idx₂' x) q) =
        evalType2 (x 1) (pairStream (tailStream (tailStream x)) q) := fun q ↦ by
      simpa [hx_tail] using hidx₂' (x 0, x 1) (pairStream (mkΦ idx₁' idx₂' x) q)
    have hval' :
        (∃ r ∈ evalType2 (idx₁' (x 0, x 1)) (mkΦ idx₁' idx₂' x), r ∈ f.toBaire.dom) ∧
          ∀ r ∈ evalType2 (idx₁' (x 0, x 1)) (mkΦ idx₁' idx₂' x),
            ∀ q ∈ f.toBaire.toMultifunction r,
              (evalType2 (idx₂' (x 0, x 1)) (pairStream (mkΦ idx₁' idx₂' x) q)).Dom := by
      rw [he1]; exact ⟨hval.1, fun r hr q hq ↦ by rw [he2 q]; exact hval.2 r hr q hq⟩
    obtain ⟨r, hr, q, hq, ht_out⟩ := ht' hval'
    rw [he1] at hr; rw [he2 q] at ht_out; exact ⟨r, hr, q, hq, ht_out⟩

/-- Remark 3.2: `inputTotJump f` and `totJump f` are Weihrauch equivalent. -/
theorem weihrauchEquiv_inputTotJump_totJump {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv (inputTotJump f) (totJump f) :=
  (strongWeihrauchEquiv_inputTotJump_totJump f).weihrauchEquiv

end RemarkInputTotJump

section TheoremMaxTot

/-- Theorem 3.3(1) (`thm:jump=max_tot`, strong form): for any Baire-space problem `g` with
`Representation.idBaire` on both domain and codomain and `WeihrauchReducible g f`, its
totalization satisfies `StrongWeihrauchReducible (totalize g) (totJump f)`. -/
theorem strongWeihrauchReducible_totalize_totJump_of_weihrauchReducible {X Y : Type*}
    {f : Problem X Y} {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hgf : WeihrauchReducible g f) :
    StrongWeihrauchReducible (totalize g) (totJump f) := by
  have hgf' : WeihrauchReducible g f.toBaire := weihrauchReducible_toBaire_right.mpr hgf
  obtain ⟨H, K, hcH, hcK, hpt⟩ :=
    (weihrauchReducible_baire_iff hgX hgY (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)).mp hgf'
  obtain ⟨e, rfl⟩ := exists_evalType2_eq hcH
  obtain ⟨i, rfl⟩ := exists_evalType2_eq hcK
  refine (strongWeihrauchReducible_baire_iff (by simp [hgX]) (by simp [hgY])
      (totJump_ρX f) (totJump_ρY f)).mpr
    ⟨fun p ↦ Part.some (prependTag e (prependTag i p)), PFun.id (ℕ → ℕ),
      isType2Computable_tag2 e i, IsType2Computable.id,
      fun p _ ↦ ⟨prependTag e (prependTag i p), Part.mem_some _, by simp, fun t ht ↦ ?_⟩⟩
  refine ⟨t, Part.mem_some t, mem_totalize_toMultifunction_iff.mpr fun hp_dom ↦ ?_⟩
  obtain ⟨r, hr, hr_dom, hK⟩ := hpt p hp_dom
  have hvalid : totJumpValid f e i p :=
    ⟨⟨r, hr, hr_dom⟩, fun r' hr' q' hq' ↦ by
      obtain rfl : r' = r := Part.mem_unique hr' hr
      obtain ⟨t', ht', _⟩ := hK q' hq'
      exact Part.dom_iff_mem.mpr ⟨t', ht'⟩⟩
  rw [totJump_toMultifunction_of_totJumpValid hvalid] at ht
  obtain ⟨r', hr', q', hq', ht'⟩ := ht
  obtain rfl : r' = r := Part.mem_unique hr' hr
  obtain ⟨t', ht'', hg_t⟩ := hK q' hq'
  exact (Part.mem_unique ht'' ht') ▸ hg_t

/-- Theorem 3.3(1): if `g` on Baire space Weihrauch reduces to `f`, then
`WeihrauchReducible (totalize g) (totJump f)`. -/
theorem weihrauchReducible_totalize_totJump_of_weihrauchReducible {X Y : Type*}
    {f : Problem X Y} {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hgf : WeihrauchReducible g f) :
    WeihrauchReducible (totalize g) (totJump f) :=
  (strongWeihrauchReducible_totalize_totJump_of_weihrauchReducible hgX hgY hgf).weihrauchReducible

/-- Un-totalized partial problem $h(e, i, p)$ of Theorem 3.3 (`jump.tex:427-434`): defined on
inputs encoding `(e, i, p)` satisfying `totJumpValid f e i p`, producing
`evalType2 i (pairStream p q)` for `q ∈ f.toBaire (evalType2 e p)`. -/
def totJumpPartial {X Y : Type*} (f : Problem X Y) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun x ↦
    {t : ℕ → ℕ | totJumpValid f (x 0) (x 1) (tailStream (tailStream x)) ∧
      ∃ r ∈ evalType2 (x 0) (tailStream (tailStream x)),
        ∃ q ∈ f.toBaire.toMultifunction r,
          t ∈ evalType2 (x 1) (pairStream (tailStream (tailStream x)) q)}⟩

/-- Definitional equality for `totJumpPartial`. -/
theorem totJumpPartial_def {X Y : Type*} (f : Problem X Y) :
    totJumpPartial f = ofBaireMulti ⟨fun x ↦
      {t : ℕ → ℕ | totJumpValid f (x 0) (x 1) (tailStream (tailStream x)) ∧
        ∃ r ∈ evalType2 (x 0) (tailStream (tailStream x)),
          ∃ q ∈ f.toBaire.toMultifunction r,
            t ∈ evalType2 (x 1) (pairStream (tailStream (tailStream x)) q)}⟩ := by rfl

/-- Input representation of `totJumpPartial f`. -/
@[simp, grind =] theorem totJumpPartial_ρX {X Y : Type*} (f : Problem X Y) :
    (totJumpPartial f).ρX = Representation.idBaire := by rw [totJumpPartial_def, ofBaireMulti_ρX]

/-- Output representation of `totJumpPartial f`. -/
@[simp, grind =] theorem totJumpPartial_ρY {X Y : Type*} (f : Problem X Y) :
    (totJumpPartial f).ρY = Representation.idBaire := by rw [totJumpPartial_def, ofBaireMulti_ρY]

/-- Multi-function domain of `totJumpPartial f`. -/
@[simp, grind =] theorem totJumpPartial_toMultifunction_dom {X Y : Type*} (f : Problem X Y) :
    (totJumpPartial f).toMultifunction.dom =
      {x : ℕ → ℕ | totJumpValid f (x 0) (x 1) (tailStream (tailStream x))} := by
  ext x; simp only [Multifunction.mem_dom_iff, Set.nonempty_def, totJumpPartial_def,
    ofBaireMulti_toMultifunction, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hv ↦ ?_⟩
  obtain ⟨⟨r, hr, q, hq⟩, hdom⟩ := hv
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom r hr q hq)
  exact ⟨t, ⟨⟨r, hr, q, hq⟩, hdom⟩, r, hr, q, hq, ht⟩

/-- Domain of `totJumpPartial f`. -/
@[grind =] theorem totJumpPartial_dom {X Y : Type*} (f : Problem X Y) :
    (totJumpPartial f).dom =
      {x : ℕ → ℕ | totJumpValid f (x 0) (x 1) (tailStream (tailStream x))} :=
  totJumpPartial_toMultifunction_dom f

/-- Totalizing `totJumpPartial f` recovers `totJump f` definitionally as problems. -/
theorem totJump_eq_totalize_totJumpPartial {X Y : Type*} (f : Problem X Y) :
    totJump f = totalize (totJumpPartial f) := by
  refine Problem.ext (by simp) (by simp) (Multifunction.ext fun x t ↦ ?_)
  rw [mem_totalize_toMultifunction_iff, totJumpPartial_dom, mem_totJump_toMultifunction_iff]
  simp only [Set.mem_ofPred_eq, totJumpPartial_def, ofBaireMulti_toMultifunction]
  exact ⟨fun h hv ↦ ⟨hv, h hv⟩, fun h hv ↦ (h hv).2⟩

/-- `totJumpPartial f` is Weihrauch equivalent to `f`. -/
theorem weihrauchEquiv_totJumpPartial {X Y : Type*} (f : Problem X Y) :
    WeihrauchEquiv (totJumpPartial f) f := by
  refine ⟨weihrauchReducible_toBaire_right.mp ?_, weihrauchReducible_toBaire_left.mp ?_⟩
  · have hc_H : IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream (tailStream x))) :=
      isType2Computable_evalType2_coord 0 isType2Computable_tail2
    have hc_pair : IsType2Computable (fun xq : ℕ → ℕ ↦
        Part.some (pairStream (tailStream (tailStream (fstStream xq))) (sndStream xq))) :=
      isType2Computable_some_pair
        (isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
          isType2Computable_tail2 isType2Computable_fstStream)
        isType2Computable_sndStream
    refine (weihrauchReducible_baire_iff (totJumpPartial_ρX f) (totJumpPartial_ρY f)
        (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)).mpr
      ⟨_, _, hc_H, isType2Computable_evalType2_coord 2 hc_pair, fun x hx ↦ ?_⟩
    obtain ⟨⟨r, hr, hr_dom⟩, hdom⟩ := (by simpa [totJumpPartial_dom] using hx :
      totJumpValid f (x 0) (x 1) (tailStream (tailStream x)))
    refine ⟨r, hr, hr_dom, fun q hq ↦ ?_⟩
    obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom r hr q hq)
    have hx2 : pairStream x q 2 = x 1 := by simpa using pairStream_two_mul x q 1
    refine ⟨t, by simpa only [hx2, fstStream_pairStream, sndStream_pairStream] using ht, ?_⟩
    simp only [totJumpPartial_def, ofBaireMulti_toMultifunction, Set.mem_ofPred_eq]
    exact ⟨⟨⟨r, hr, hr_dom⟩, hdom⟩, r, hr, q, hq, ht⟩
  · obtain ⟨e, he⟩ := exists_evalType2_eq IsType2Computable.id
    obtain ⟨i, hi⟩ := exists_evalType2_eq isType2Computable_sndStream
    refine (weihrauchReducible_baire_iff (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)
        (totJumpPartial_ρX f) (totJumpPartial_ρY f)).mpr
      ⟨fun p ↦ Part.some (prependTag e (prependTag i p)), fun pq ↦ Part.some (sndStream pq),
        isType2Computable_tag2 e i, isType2Computable_sndStream, fun p hp ↦ ?_⟩
    have hvalid : totJumpValid f e i p :=
      ⟨⟨p, by simp [he], hp⟩, fun r hr q _ ↦ by
        rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr; simp [hi]⟩
    refine ⟨prependTag e (prependTag i p), Part.mem_some _, by simp [hvalid], fun t ht ↦ ?_⟩
    simp only [totJumpPartial_def, ofBaireMulti_toMultifunction, Set.mem_ofPred_eq,
      prependTag_zero, prependTag_succ, tailStream_prependTag] at ht
    obtain ⟨-, r, hr, q, hq, ht'⟩ := ht
    rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr
    rw [hi, Part.mem_some_iff] at ht'; subst ht'; exact ⟨q, by simp, hq⟩

/-- Theorem 3.3(2) (`thm:jump=max_tot`): for every computational problem `f`, there exists a
Baire-space problem `h` (`Representation.idBaire` on domain and codomain) such that
`WeihrauchEquiv h f` and `WeihrauchEquiv (totJump f) (totalize h)`. -/
theorem exists_baire_weihrauchEquiv_and_totJump_weihrauchEquiv_totalize {X Y : Type*}
    (f : Problem X Y) :
    ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ),
      h.ρX = Representation.idBaire ∧ h.ρY = Representation.idBaire ∧
      WeihrauchEquiv h f ∧ WeihrauchEquiv (totJump f) (totalize h) :=
  ⟨totJumpPartial f, totJumpPartial_ρX f, totJumpPartial_ρY f, weihrauchEquiv_totJumpPartial f,
    (totJump_eq_totalize_totJumpPartial f) ▸ WeihrauchEquiv.refl _⟩

/-- Theorem 3.3 (`thm:jump=max_tot`, degree form, `≤_W`): `(totJump f).degree` is the greatest
element of `{(totalize g).degree | g ≤_W f on Baire space}`. -/
theorem isGreatest_totJump_degree_le {X Y : Type*} (f : Problem X Y) :
    IsGreatest
      {d : WeihrauchDegree | ∃ g : Problem (ℕ → ℕ) (ℕ → ℕ),
        g.ρX = Representation.idBaire ∧ g.ρY = Representation.idBaire ∧
        WeihrauchReducible g f ∧ d = (totalize g).degree}
      (totJump f).degree := by
  refine ⟨⟨totJumpPartial f, totJumpPartial_ρX f, totJumpPartial_ρY f,
      (weihrauchEquiv_totJumpPartial f).1,
      congrArg Problem.degree (totJump_eq_totalize_totJumpPartial f)⟩, ?_⟩
  rintro d ⟨g, hgX, hgY, hgf, rfl⟩
  exact Problem.degree_le_degree_iff.mpr
    (weihrauchReducible_totalize_totJump_of_weihrauchReducible hgX hgY hgf)

/-- Theorem 3.3 (`thm:jump=max_tot`, degree form, `≡_W`): `(totJump f).degree` is the greatest
element of `{(totalize g).degree | g ≡_W f on Baire space}`. -/
theorem isGreatest_totJump_degree_equiv {X Y : Type*} (f : Problem X Y) :
    IsGreatest
      {d : WeihrauchDegree | ∃ g : Problem (ℕ → ℕ) (ℕ → ℕ),
        g.ρX = Representation.idBaire ∧ g.ρY = Representation.idBaire ∧
        WeihrauchEquiv g f ∧ d = (totalize g).degree}
      (totJump f).degree := by
  refine ⟨⟨totJumpPartial f, totJumpPartial_ρX f, totJumpPartial_ρY f,
      weihrauchEquiv_totJumpPartial f,
      congrArg Problem.degree (totJump_eq_totalize_totJumpPartial f)⟩, ?_⟩
  rintro d ⟨g, hgX, hgY, hgf, rfl⟩
  exact Problem.degree_le_degree_iff.mpr
    (weihrauchReducible_totalize_totJump_of_weihrauchReducible hgX hgY hgf.1)

/-- Represented-codomain counterexample to Theorem 3.3 (`jump.tex:488-493`): choosing a
represented codomain `Y` with no computable names gives `g : Problem (ℕ → ℕ) Y` with
`WeihrauchReducible g emptyProblem` yet
`¬ WeihrauchReducible (totalize g) (totJump emptyProblem)`. -/
theorem exists_represented_not_weihrauchReducible_totalize_totJump :
    ∃ (Y : Type) (g : Problem (ℕ → ℕ) Y),
      WeihrauchReducible g emptyProblem ∧
        ¬ WeihrauchReducible (totalize g) (totJump emptyProblem) := by
  let Y := {p : ℕ → ℕ // p ∈ noncomputableStreams}
  have : Nonempty Y := let ⟨p, hp⟩ := noncomputableStreams_nonempty; ⟨⟨p, hp⟩⟩
  let ρY : Representation Y :=
    Representation.subtype Representation.idBaire (· ∈ noncomputableStreams)
  let g : Problem (ℕ → ℕ) Y := ⟨Representation.idBaire, ρY, ⟨fun _ ↦ ∅⟩⟩
  refine ⟨Y, g, weihrauchReducible_emptyProblem_iff.mpr (by ext p; simp [g]), fun hred ↦ ?_⟩
  have hid : WeihrauchReducible (totJump emptyProblem) Problem.idBaire :=
    (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
        Problem.idBaire_ρX Problem.idBaire_ρY).mpr
      ⟨PFun.id (ℕ → ℕ), fun pq ↦ Part.some (sndStream pq),
        IsType2Computable.id, isType2Computable_sndStream, fun x _ ↦
        ⟨x, Part.mem_some x, by simp, fun q _ ↦ ⟨q, by simp, by
          rw [mem_totJump_toMultifunction_iff]
          rintro ⟨⟨r, -, q₀, hq₀⟩, -⟩; simp at hq₀⟩⟩⟩
  refine not_weihrauchReducible_totalize_idBaire_of_forall_not_computable_name
    (f := g) (p₀ := fun _ ↦ 0) (x₀ := fun _ ↦ 0) (Computable.const 0) (by simp [g])
    (fun y q hyq hq ↦ ?_) (hred.trans hid)
  have hyq' : y.1 ∈ Representation.idBaire q :=
    (Representation.mem_subtype_iff (ρ := Representation.idBaire)).mp hyq
  have hmem : y.1 = q := by simpa using hyq'
  exact (mem_noncomputableStreams_iff.mp y.2) (hmem ▸ hq)

end TheoremMaxTot

section JumpOperatorProperties

private lemma exists_min_head_of_nonempty {S : Set (ℕ → ℕ)} (hS : S.Nonempty) :
    ∃ q ∈ S, ∀ t ∈ S, q 0 ≤ t 0 := by
  let H : Set ℕ := {n : ℕ | ∃ t ∈ S, t 0 = n}
  obtain ⟨t₀, ht₀⟩ := hS
  have hH : H.Nonempty := ⟨t₀ 0, t₀, ht₀, rfl⟩
  obtain ⟨q, hqS, hqm⟩ := WellFounded.min_mem Nat.lt_wfRel.wf H hH
  refine ⟨q, hqS, fun t htS ↦ ?_⟩
  rw [hqm]; by_contra hlt
  have hlt' : t 0 < WellFounded.min Nat.lt_wfRel.wf H hH := by omega
  exact WellFounded.not_lt_min Nat.lt_wfRel.wf H (⟨t, htS, rfl⟩ : t 0 ∈ H) hlt'

/-- Theorem 3.4(1) (`jump.tex:501-503`): every problem strongly Weihrauch reduces to its
totalizing jump: $f \le_{\mathrm{sW}} \mathsf{tJ}(f)$. -/
theorem strongWeihrauchReducible_self_totJump {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchReducible f (totJump f) := by
  rw [← strongWeihrauchReducible_toBaire_left]
  obtain ⟨e, he⟩ := exists_evalType2_eq IsType2Computable.id
  obtain ⟨i, hi⟩ := exists_evalType2_eq isType2Computable_sndStream
  refine (strongWeihrauchReducible_baire_iff (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)
      (totJump_ρX f) (totJump_ρY f)).mpr
    ⟨fun p ↦ Part.some (prependTag e (prependTag i p)), PFun.id (ℕ → ℕ),
      isType2Computable_tag2 e i, IsType2Computable.id, fun p hp ↦ ?_⟩
  have hvalid : totJumpValid f e i p :=
    ⟨⟨p, by simp [he], hp⟩, fun r hr q _ ↦ by
      rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr; simp [hi]⟩
  refine ⟨prependTag e (prependTag i p), Part.mem_some _, by simp, fun t ht ↦ ?_⟩
  rw [totJump_toMultifunction_of_totJumpValid hvalid] at ht
  obtain ⟨r, hr, q, hq, ht'⟩ := ht
  rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr
  rw [hi, Part.mem_some_iff] at ht'; subst ht'; exact ⟨q, by simp, hq⟩

/-- Theorem 3.4(1): every problem Weihrauch reduces to its totalizing jump:
$f \le_{\mathrm{W}} \mathsf{tJ}(f)$. -/
theorem weihrauchReducible_self_totJump {X Y : Type*} (f : Problem X Y) :
    WeihrauchReducible f (totJump f) :=
  (strongWeihrauchReducible_self_totJump f).weihrauchReducible

private def headShift (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0 + 1
  | n + 1 => p (n + 1)

private def headUnshift (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => if q 0 = 0 then 0 else q 0 - 1
  | n + 1 => q (n + 1)

private def shiftedTotJump {X Y : Type*} (f : Problem X Y) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun x ↦
    {t : ℕ → ℕ |
      ((∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 (x 1) (pairStream x q)).Dom) →
      ∃ r ∈ evalType2 (x 0) x, ∃ q ∈ f.toBaire.toMultifunction r,
        ∃ u ∈ evalType2 (x 1) (pairStream x q), t = headShift u}⟩

private lemma shiftedTotJump_toMultifunction_dom {X Y : Type*} (f : Problem X Y) :
    (shiftedTotJump f).toMultifunction.dom = Set.univ := by
  ext x; simp only [shiftedTotJump, Multifunction.mem_dom_iff, Set.nonempty_def,
    ofBaireMulti_toMultifunction, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  classical
  by_cases hval :
      (∃ r ∈ evalType2 (x 0) x, r ∈ f.toBaire.dom) ∧
        ∀ r ∈ evalType2 (x 0) x, ∀ q ∈ f.toBaire.toMultifunction r,
          (evalType2 (x 1) (pairStream x q)).Dom
  · obtain ⟨⟨r, hr, q, hq⟩, hdom⟩ := hval
    obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp (hdom r hr q hq)
    exact ⟨headShift u, fun _ ↦ ⟨r, hr, q, hq, u, hu, rfl⟩⟩
  · exact ⟨fun _ ↦ 0, fun hv ↦ (hval hv).elim⟩

private lemma shiftedTotJump_dom {X Y : Type*} (f : Problem X Y) :
    (shiftedTotJump f).dom = Set.univ := shiftedTotJump_toMultifunction_dom f

private lemma strongWeihrauchEquiv_shiftedTotJump_inputTotJump {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchEquiv (shiftedTotJump f) (inputTotJump f) := by
  have hc_shift : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (headShift u)) :=
    isType2Computable_head_transform (k := 1) (fun w _ ↦ w.getD 0 0 + 1)
      (Computable.succ.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        (Computable.const 0))).to₂
      (fun m ↦ m + 1) Computable.succ headShift
      (fun p m hm ↦ by
        have hm0 : m = 0 := by omega
        subst hm0; rw [getD_prefixWord p Nat.zero_lt_one]; rfl)
      (fun p m ↦ by simp [headShift, Nat.add_comm 1 m])
  have hc_unshift : IsType2Computable (fun q : ℕ → ℕ ↦ Part.some (headUnshift q)) := by
    have h0 : Computable fun w : List ℕ ↦ w.getD 0 0 :=
      (Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0)
    have hdec : Computable fun w : List ℕ ↦ decide (w.getD 0 0 = 0) :=
      Primrec.eq.decide.to_comp.comp h0 (Computable.const 0)
    have hhdr : Computable₂ fun w (_ : ℕ) ↦
        bif decide (List.getD w 0 0 = 0) then 0 else List.getD w 0 0 - 1 :=
      (Computable.cond (hdec.comp Computable.fst) (Computable.const 0)
        (Primrec.nat_sub.to_comp.comp (h0.comp Computable.fst) (Computable.const 1))).to₂
    refine isType2Computable_head_transform (k := 1) _ hhdr (fun m ↦ m + 1) Computable.succ
      headUnshift (fun p m hm ↦ ?_) (fun p m ↦ by simp [headUnshift, Nat.add_comm 1 m])
    have hm0 : m = 0 := by omega
    subst hm0; rw [getD_prefixWord p Nat.zero_lt_one 0]
    cases h : decide (p 0 = 0) <;> simp_all [headUnshift]
  refine ⟨(strongWeihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)
      (inputTotJump_ρX f) (inputTotJump_ρY f)).mpr
      ⟨PFun.id (ℕ → ℕ), fun u ↦ Part.some (headShift u), IsType2Computable.id, hc_shift,
        fun x _ ↦ ⟨x, Part.mem_some x, by simp, fun u hu ↦ ⟨headShift u, Part.mem_some _, ?_⟩⟩⟩,
    (strongWeihrauchReducible_baire_iff (inputTotJump_ρX f) (inputTotJump_ρY f)
      (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)).mpr
      ⟨PFun.id (ℕ → ℕ), fun q ↦ Part.some (headUnshift q), IsType2Computable.id, hc_unshift,
        fun x _ ↦ ⟨x, Part.mem_some x, shiftedTotJump_dom f ▸ Set.mem_univ x,
          fun q hq ↦ ⟨headUnshift q, Part.mem_some _, ?_⟩⟩⟩⟩
  · rw [ofBaireMulti_toMultifunction]; dsimp only; rw [Set.mem_ofPred_eq]; intro hval
    obtain ⟨r, hr, q, hq, hu⟩ := (mem_inputTotJump_toMultifunction_iff.mp hu) hval
    exact ⟨r, hr, q, hq, u, hu, rfl⟩
  · rw [ofBaireMulti_toMultifunction] at hq; dsimp only at hq; rw [Set.mem_ofPred_eq] at hq
    refine mem_inputTotJump_toMultifunction_iff.mpr fun hval ↦ ?_
    obtain ⟨r, hr, q', hq_rel, u, hu, hqu⟩ := hq hval
    have hun : headUnshift q = u := by
      ext (_ | n)
      · have h0 : q 0 = u 0 + 1 := by simpa [headShift] using congrFun hqu 0
        simp [headUnshift, h0]
      · simpa [headUnshift, headShift] using congrFun hqu (n + 1)
    exact hun ▸ ⟨r, hr, q', hq_rel, hu⟩

/-- Theorem 3.4(2) (`jump.tex:505-541`): no problem reduces from its own totalizing jump:
$\mathsf{tJ}(f) \not\le_{\mathrm{W}} f$. -/
theorem not_weihrauchReducible_totJump_self {X Y : Type*} (f : Problem X Y) :
    ¬ WeihrauchReducible (totJump f) f := by
  intro hred
  have hshift : WeihrauchReducible (shiftedTotJump f) f.toBaire :=
    (strongWeihrauchEquiv_shiftedTotJump_inputTotJump f).1.weihrauchReducible.trans
      ((strongWeihrauchEquiv_inputTotJump_totJump f).1.weihrauchReducible.trans
        (weihrauchReducible_toBaire_right.mpr hred))
  obtain ⟨H, K, hcH, hcK, hpt⟩ := (weihrauchReducible_baire_iff (ofBaireMulti_ρX _)
    (ofBaireMulti_ρY _) (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)).mp hshift
  obtain ⟨e, rfl⟩ := exists_evalType2_eq hcH
  obtain ⟨i, rfl⟩ := exists_evalType2_eq hcK
  let p : ℕ → ℕ := fun _ ↦ 0
  let y : ℕ → ℕ := prependTag e (prependTag i p)
  have hy_dom : y ∈ (shiftedTotJump f).dom := by rw [shiftedTotJump_dom]; trivial
  obtain ⟨r, hr, hr_dom, hK⟩ := hpt y hy_dom
  let S : Set (ℕ → ℕ) :=
    {t : ℕ → ℕ | ∃ q ∈ f.toBaire.toMultifunction r, t ∈ evalType2 i (pairStream y q)}
  have hS : S.Nonempty := by
    obtain ⟨q, hq⟩ := hr_dom; obtain ⟨t, ht, _⟩ := hK q hq; exact ⟨t, q, hq, ht⟩
  obtain ⟨t₀, ⟨q₀, hq₀, ht₀⟩, hmin⟩ := exists_min_head_of_nonempty hS
  obtain ⟨t₁, ht₁, hshift_mem⟩ := hK q₀ hq₀
  have h01 : t₁ = t₀ := Part.mem_unique ht₁ ht₀
  subst h01
  have hy0 : y 0 = e := prependTag_zero e (prependTag i p)
  have hy1 : y 1 = i := by simp [y]
  have hval :
      (∃ r' ∈ evalType2 (y 0) y, r' ∈ f.toBaire.dom) ∧
        ∀ r' ∈ evalType2 (y 0) y, ∀ q' ∈ f.toBaire.toMultifunction r',
          (evalType2 (y 1) (pairStream y q')).Dom := by
    refine ⟨⟨r, hy0 ▸ hr, hr_dom⟩, fun r' hr' q' hq' ↦ ?_⟩
    rw [hy0] at hr'; obtain rfl : r' = r := Part.mem_unique hr' hr
    obtain ⟨t', ht', _⟩ := hK q' hq'; exact hy1 ▸ Part.dom_iff_mem.mpr ⟨t', ht'⟩
  rw [ofBaireMulti_toMultifunction] at hshift_mem; dsimp only at hshift_mem
  rw [Set.mem_ofPred_eq] at hshift_mem
  obtain ⟨r', hr', q', hq', u, hu, htu⟩ := hshift_mem hval
  rw [hy0] at hr'; obtain rfl : r' = r := Part.mem_unique hr' hr; rw [hy1] at hu
  have hu_le := hmin u ⟨q', hq', hu⟩
  have hhead : t₁ 0 = u 0 + 1 := by simpa [headShift] using congrFun htu 0
  omega

/-- Theorem 3.4(2) (strong form): $\mathsf{tJ}(f) \not\le_{\mathrm{sW}} f$. -/
theorem not_strongWeihrauchReducible_totJump_self {X Y : Type*} (f : Problem X Y) :
    ¬ StrongWeihrauchReducible (totJump f) f :=
  fun h ↦ not_weihrauchReducible_totJump_self f h.weihrauchReducible

/-- Theorem 3.4 (strong strictness): $f <_{\mathrm{sW}} \mathsf{tJ}(f)$. -/
theorem strongWeihrauchStrictLt_totJump {X Y : Type*} (f : Problem X Y) :
    StrongWeihrauchStrictLt f (totJump f) :=
  (strongWeihrauchStrictLt_iff).mpr
    ⟨strongWeihrauchReducible_self_totJump f, not_strongWeihrauchReducible_totJump_self f⟩

/-- Theorem 3.4 (strictness): $f <_{\mathrm{W}} \mathsf{tJ}(f)$. -/
theorem weihrauchStrictLt_totJump {X Y : Type*} (f : Problem X Y) :
    WeihrauchStrictLt f (totJump f) :=
  ⟨weihrauchReducible_self_totJump f, not_weihrauchReducible_totJump_self f⟩

/-- Theorem 3.4(3) (`jump.tex:543-560`): `totJump` is strongly monotone under
`WeihrauchReducible`: if $f \le_{\mathrm{W}} g$, then
$\mathsf{tJ}(f) \le_{\mathrm{sW}} \mathsf{tJ}(g)$. -/
theorem strongWeihrauchReducible_totJump_of_weihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (hfg : WeihrauchReducible f g) :
    StrongWeihrauchReducible (totJump f) (totJump g) := by
  have hfg' := weihrauchReducible_toBaire_left.mpr (weihrauchReducible_toBaire_right.mpr hfg)
  obtain ⟨H, K, hcH, hcK, hpt⟩ := (weihrauchReducible_baire_iff
    (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)
    (Problem.toBaire_ρX g) (Problem.toBaire_ρY g)).mp hfg'
  obtain ⟨e, rfl⟩ := exists_evalType2_eq hcH
  obtain ⟨i, rfl⟩ := exists_evalType2_eq hcK
  have hc_u1 : Computable fun n : ℕ ↦ n.unpair.1 := Computable.fst.comp Computable.unpair
  have hc_u2 : Computable fun n : ℕ ↦ n.unpair.2 := Computable.snd.comp Computable.unpair
  obtain ⟨idx₁, hprim₁, hidx₁⟩ := exists_primrec_index_pair
    (F := fun ab p ↦ (evalType2 ab.1 p).bind (evalType2 e))
    ((isType2Computable_evalType2 e).comp
      (isType2Computable_evalType2_head_map hc_u1 isType2Computable_tailStream))
  have hK_mid := isType2Computable_bind_comp_pair_some (isType2Computable_evalType2 i)
    (isType2Computable_evalType2_head_map hc_u1 isType2Computable_fst_tail)
    isType2Computable_snd_tail
  have h_enc : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (prependTag (u 0).unpair.2
      (pairStream (fstStream (tailStream (fstStream u))) (sndStream u)))) :=
    isType2Computable_prependTag_head_map (fun n ↦ n.unpair.2) hc_u2
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_fstStream
          (isType2Computable_some_comp isType2Computable_tailStream isType2Computable_fstStream))
        isType2Computable_sndStream)
  have hfinal : IsType2Computable (fun s : ℕ → ℕ ↦
      (evalType2 (s 0).unpair.1 (fstStream (tailStream s))).bind fun r ↦
        (evalType2 i (pairStream r (sndStream (tailStream s)))).bind fun q ↦
          evalType2 (s 0).unpair.2 (pairStream (fstStream (tailStream s)) q)) := by
    have hc := (isType2Computable_evalType2_tail.comp h_enc).comp
      (IsType2Computable.id.pair hK_mid)
    have heq : (fun s : ℕ → ℕ ↦
          ((PFun.id (ℕ → ℕ) s).bind fun q₁ ↦
            ((evalType2 (s 0).unpair.1 (fstStream (tailStream s))).bind fun r ↦
              evalType2 i (pairStream r (sndStream (tailStream s)))).map fun q₂ ↦
                pairStream q₁ q₂).bind fun u ↦
            (Part.some (prependTag (u 0).unpair.2 (pairStream
              (fstStream (tailStream (fstStream u))) (sndStream u)))).bind
              fun v ↦ evalType2 (v 0) (tailStream v)) =
        fun s ↦ (evalType2 (s 0).unpair.1 (fstStream (tailStream s))).bind fun r ↦
          (evalType2 i (pairStream r (sndStream (tailStream s)))).bind fun q ↦
            evalType2 (s 0).unpair.2 (pairStream (fstStream (tailStream s)) q) := by
      funext s; refine Part.ext fun z ↦ ?_
      have h0 : ∀ q, (pairStream s q 0).unpair.2 = (s 0).unpair.2 := fun q ↦ by
        simpa using congrArg (fun a ↦ a.unpair.2) (pairStream_two_mul s q 0)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨u, hu, hz⟩ := Part.mem_bind_iff.mp h
        obtain ⟨u', hu', huu⟩ := Part.mem_bind_iff.mp hz
        rw [Part.mem_some_iff] at hu'; subst hu'
        obtain ⟨x, hx, hmap⟩ := Part.mem_bind_iff.mp hu
        rw [PFun.id_apply, Part.mem_some_iff] at hx; subst hx
        obtain ⟨q, hq, rfl⟩ := (Part.mem_map_iff _).mp hmap
        obtain ⟨r, hr, hqr⟩ := Part.mem_bind_iff.mp hq
        simp only [prependTag_zero, tailStream_prependTag, fstStream_pairStream,
          sndStream_pairStream, h0] at huu
        exact Part.mem_bind_iff.mpr ⟨r, hr, Part.mem_bind_iff.mpr ⟨q, hqr, huu⟩⟩
      · obtain ⟨r, hr, h1⟩ := Part.mem_bind_iff.mp h
        obtain ⟨q, hq, hz⟩ := Part.mem_bind_iff.mp h1
        refine Part.mem_bind_iff.mpr ⟨pairStream s q, Part.mem_bind_iff.mpr
          ⟨s, Part.mem_some s, (Part.mem_map_iff _).mpr
            ⟨q, Part.mem_bind_iff.mpr ⟨r, hr, hq⟩, rfl⟩⟩,
          Part.mem_bind_iff.mpr ⟨_, Part.mem_some _, ?_⟩⟩
        simpa only [prependTag_zero, tailStream_prependTag, fstStream_pairStream,
          sndStream_pairStream, h0] using hz
    exact heq ▸ hc
  obtain ⟨idx₂, hprim₂, hidx₂⟩ := exists_primrec_index_pair
    (F := fun ab pt ↦ (evalType2 ab.1 (fstStream pt)).bind fun r ↦
      (evalType2 i (pairStream r (sndStream pt))).bind fun q ↦
        evalType2 ab.2 (pairStream (fstStream pt) q))
    hfinal
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun x ↦
    prependTag (idx₁ (x 0, x 1)) (prependTag (idx₂ (x 0, x 1)) (tailStream (tailStream x)))
  have hcΦ : IsType2Computable (fun x ↦ Part.some (Φ x)) :=
    isType2Computable_prependTwoTags_headPair idx₁ idx₂ hprim₁.to_comp hprim₂.to_comp
      (fun m ↦ m + 2) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)) Φ
      fun x ↦ by ext (_ | _ | m) <;> simp [Φ]
  refine (strongWeihrauchReducible_baire_iff (totJump_ρX f) (totJump_ρY f)
      (totJump_ρX g) (totJump_ρY g)).mpr
    ⟨fun x ↦ Part.some (Φ x), PFun.id (ℕ → ℕ), hcΦ, IsType2Computable.id,
      fun x _ ↦ ⟨Φ x, Part.mem_some _, by simp, fun y hy ↦ ?_⟩⟩
  refine ⟨y, Part.mem_some y, mem_totJump_toMultifunction_iff.mpr fun hval ↦ ?_⟩
  obtain ⟨⟨r, hr, hr_dom⟩, hdom⟩ := hval
  obtain ⟨s, hs, hs_dom, hK_pt⟩ := hpt r hr_dom
  have hy' := mem_totJump_toMultifunction_iff.mp hy
  simp only [Φ, prependTag_zero, prependTag_succ, tailStream_prependTag] at hy'
  have h1 : evalType2 (idx₁ (x 0, x 1)) (tailStream (tailStream x)) =
      (evalType2 (x 0) (tailStream (tailStream x))).bind (evalType2 e) := hidx₁ _ _
  have h2 : ∀ t, evalType2 (idx₂ (x 0, x 1)) (pairStream (tailStream (tailStream x)) t) =
      (evalType2 (x 0) (tailStream (tailStream x))).bind fun r' ↦
        (evalType2 i (pairStream r' t)).bind fun q ↦
          evalType2 (x 1) (pairStream (tailStream (tailStream x)) q) := fun t ↦ by
    simpa using hidx₂ (x 0, x 1) (pairStream (tailStream (tailStream x)) t)
  have hval_g :
      totJumpValid g (idx₁ (x 0, x 1)) (idx₂ (x 0, x 1)) (tailStream (tailStream x)) := by
    refine ⟨⟨s, h1 ▸ Part.mem_bind_iff.mpr ⟨r, hr, hs⟩, hs_dom⟩, fun s' hs' t ht ↦ ?_⟩
    rw [h1] at hs'; obtain ⟨r', hr', hs''⟩ := Part.mem_bind_iff.mp hs'
    have hrr : r' = r := Part.mem_unique hr' hr; subst hrr
    have hss : s' = s := Part.mem_unique hs'' hs; subst hss
    obtain ⟨q, hq, hqf⟩ := hK_pt t ht
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (hdom r' hr' q hqf)
    rw [h2 t]; exact Part.dom_iff_mem.mpr ⟨z, Part.mem_bind_iff.mpr
      ⟨r', hr', Part.mem_bind_iff.mpr ⟨q, hq, hz⟩⟩⟩
  obtain ⟨s', hs', t, ht, hy_out⟩ := hy' hval_g
  rw [h1] at hs'; obtain ⟨r', hr', hs''⟩ := Part.mem_bind_iff.mp hs'
  have hrr : r' = r := Part.mem_unique hr' hr; subst hrr
  have hss : s' = s := Part.mem_unique hs'' hs; subst hss
  rw [h2 t] at hy_out
  obtain ⟨r'', hr'', hy_out2⟩ := Part.mem_bind_iff.mp hy_out
  have hrr2 : r'' = r' := Part.mem_unique hr'' hr'; subst hrr2
  obtain ⟨q', hq', hz'⟩ := Part.mem_bind_iff.mp hy_out2
  obtain ⟨q₀, hq₀, hq₀f⟩ := hK_pt t ht
  have hqq : q₀ = q' := Part.mem_unique hq₀ hq'; subst hqq
  exact ⟨r'', hr'', q₀, hq₀f, hz'⟩

/-- Theorem 3.4(3): `totJump` is monotone under `WeihrauchReducible`: if $f \le_{\mathrm{W}} g$,
then $\mathsf{tJ}(f) \le_{\mathrm{W}} \mathsf{tJ}(g)$. -/
theorem weihrauchReducible_totJump_of_weihrauchReducible {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (hfg : WeihrauchReducible f g) :
    WeihrauchReducible (totJump f) (totJump g) :=
  (strongWeihrauchReducible_totJump_of_weihrauchReducible hfg).weihrauchReducible

/-- `totJump` preserves `WeihrauchEquiv`. -/
theorem weihrauchEquiv_totJump_of_weihrauchEquiv {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} (heqv : WeihrauchEquiv f g) :
    WeihrauchEquiv (totJump f) (totJump g) :=
  ⟨weihrauchReducible_totJump_of_weihrauchReducible heqv.1,
    weihrauchReducible_totJump_of_weihrauchReducible heqv.2⟩

/-- Lift of `totJump` to `WeihrauchDegree`. -/
def totJumpDegree : WeihrauchDegree → WeihrauchDegree :=
  Quotient.map (sa := baireWeihrauchSetoid) (sb := baireWeihrauchSetoid) totJump
    fun _ _ heqv ↦ weihrauchEquiv_totJump_of_weihrauchEquiv heqv

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

/-- `totJumpDegree` acts on `f.degree` by `(totJump f).degree`. -/
@[simp, grind =] theorem totJumpDegree_degree {X Y : Type*} (f : Problem X Y) :
    totJumpDegree f.degree = (totJump f).degree := by
  rw [Problem.degree_def]
  change Quotient.mk'' (totJump f.toBaire) = Quotient.mk'' (totJump f).toBaire
  rw [totJump_toBaire, toBaire_totJump]

/-- Theorem 3.4: `totJumpDegree` is a jump operator (`IsJumpOperator`) on `WeihrauchDegree`. -/
theorem isJumpOperator_totJumpDegree : IsJumpOperator totJumpDegree := by
  refine isJumpOperator_iff.mpr ⟨fun d ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq d
    rw [totJumpDegree_degree, Problem.degree_lt_degree_iff]; exact weihrauchStrictLt_totJump f
  · obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq a
    obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq b
    rw [totJumpDegree_degree, totJumpDegree_degree, Problem.degree_le_degree_iff]
    exact weihrauchReducible_totJump_of_weihrauchReducible (Problem.degree_le_degree_iff.mp hab)

/-- Jump partial order structure on `WeihrauchDegree` induced by `totJumpDegree`. -/
noncomputable scoped instance instJumpPartialOrderWeihrauchDegree :
    JumpPartialOrder WeihrauchDegree :=
  JumpPartialOrder.ofIsJumpOperator totJumpDegree isJumpOperator_totJumpDegree

/-- `WeihrauchDegree` has no maximum element. -/
scoped instance instNoMaxOrderWeihrauchDegree : NoMaxOrder WeihrauchDegree :=
  isJumpOperator_totJumpDegree.noMaxOrder

/-- `IsPreorder` instance for `StrongWeihrauchReducible` on Baire-space problems. -/
scoped instance instIsPreorderStrongWeihrauchBaire :
    IsPreorder (Problem (ℕ → ℕ) (ℕ → ℕ)) StrongWeihrauchReducible where
  refl := StrongWeihrauchReducible.refl
  trans _ _ _ := StrongWeihrauchReducible.trans

/-- Setoid of strong Weihrauch equivalence (`AntisymmRel`) on Baire-space problems. -/
@[expose, instance_reducible]
def baireStrongWeihrauchSetoid : Setoid (Problem (ℕ → ℕ) (ℕ → ℕ)) :=
  AntisymmRel.setoid (Problem (ℕ → ℕ) (ℕ → ℕ)) StrongWeihrauchReducible

/-- Remark 3.5: strong Weihrauch degrees on Baire space, constructed as
`Antisymmetrization (Problem (ℕ → ℕ) (ℕ → ℕ)) StrongWeihrauchReducible`. -/
@[expose]
def StrongWeihrauchDegreeBaire : Type :=
  Quotient baireStrongWeihrauchSetoid

/-- Canonical partial order on `StrongWeihrauchDegreeBaire` induced by
`StrongWeihrauchReducible`. -/
scoped instance instPartialOrderStrongWeihrauchDegreeBaire :
    PartialOrder StrongWeihrauchDegreeBaire where
  le := Quotient.lift₂ (s₁ := baireStrongWeihrauchSetoid) (s₂ := baireStrongWeihrauchSetoid)
    StrongWeihrauchReducible fun _ _ _ _ h₁ h₂ ↦
      propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  lt := Quotient.lift₂ (s₁ := baireStrongWeihrauchSetoid) (s₂ := baireStrongWeihrauchSetoid)
    StrongWeihrauchStrictLt fun _ _ _ _ h₁ h₂ ↦
      propext
        ⟨fun h ↦ strongWeihrauchStrictLt_iff.mpr
            ⟨h₁.2.trans ((strongWeihrauchStrictLt_iff.mp h).1.trans h₂.1),
              fun hge ↦ (strongWeihrauchStrictLt_iff.mp h).2 (h₂.1.trans (hge.trans h₁.2))⟩,
          fun h ↦ strongWeihrauchStrictLt_iff.mpr
            ⟨h₁.1.trans ((strongWeihrauchStrictLt_iff.mp h).1.trans h₂.2),
              fun hge ↦ (strongWeihrauchStrictLt_iff.mp h).2 (h₂.2.trans (hge.trans h₁.1))⟩⟩
  le_refl := Quotient.ind fun _ ↦ StrongWeihrauchReducible.refl _
  le_trans a b c := by
    rcases a with ⟨f⟩; rcases b with ⟨g⟩; rcases c with ⟨h⟩
    exact StrongWeihrauchReducible.trans
  lt_iff_le_not_ge a b := by
    rcases a with ⟨f⟩; rcases b with ⟨g⟩
    exact strongWeihrauchStrictLt_iff
  le_antisymm a b := by
    rcases a with ⟨f⟩; rcases b with ⟨g⟩
    intro hab hba
    exact Quotient.sound (s := baireStrongWeihrauchSetoid) ⟨hab, hba⟩

/-- Remark 3.5: lift of `totJump` to `StrongWeihrauchDegreeBaire`. -/
def strongTotJumpDegree : StrongWeihrauchDegreeBaire → StrongWeihrauchDegreeBaire :=
  Quotient.map (sa := baireStrongWeihrauchSetoid) (sb := baireStrongWeihrauchSetoid) totJump
    fun _ _ heqv ↦
      ⟨strongWeihrauchReducible_totJump_of_weihrauchReducible heqv.1.weihrauchReducible,
        strongWeihrauchReducible_totJump_of_weihrauchReducible heqv.2.weihrauchReducible⟩

/-- Remark 3.5 (`jump.tex:562-569`): `strongTotJumpDegree` is a jump operator on
`StrongWeihrauchDegreeBaire`. -/
theorem isJumpOperator_strongTotJumpDegree : IsJumpOperator strongTotJumpDegree := by
  refine isJumpOperator_iff.mpr ⟨fun d ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases d with ⟨f⟩; exact strongWeihrauchStrictLt_totJump f
  · rcases a with ⟨f⟩; rcases b with ⟨g⟩
    exact strongWeihrauchReducible_totJump_of_weihrauchReducible
      (StrongWeihrauchReducible.weihrauchReducible hab)

end JumpOperatorProperties

end Papers.arxiv_2402_13163
