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

public import Papers.arxiv_2402_13163.TotJumpEndomorphism

import PaperLib.Computability.TuringDegree.KleenePost
import TauCeti.Computability.RecursiveIn

/-!
# Fractal Structure, Join-Irreducibility, and Lattice Non-Distributivity of the Totalizing Jump

This module establishes the uniform fractal restriction property of `totJump`, join-irreducibility
of `totJump f` and `totJumpDegree d`, the characterization of join-preservation under `totJump`
via Weihrauch incomparability, and strict meet sub-distributivity via a Kleene–Post incomparable
Turing-degree pair under standard Lean axioms for Andrews, Lempp, Marcone, Miller, and Valenti,
*A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- `zerosPad` and Lemma 3.14 (`exists_totJump_fractal_pair`), together with the exact
  characterization `isBaireFractal_totJump_iff` showing that `totJump f` fails unrestricted
  cylinder fractality whenever `f.dom.Nonempty` (`not_isBaireFractal_totJump`).
- Theorem 3.15 (`isJoinIrreducibleProblem_totJump`, `isJoinIrreducibleDegree_totJumpDegree`).
- Corollary 3.16 (`weihrauchReducible_coprod_totJump_totJump_coprod`, `totJumpDegree_sup_le`,
  `weihrauchStrictLt_coprod_totJump_iff`, `totJumpDegree_sup_lt_iff`,
  `totJumpDegree_sup_eq_iff`).
- Proposition 3.19 (`weihrauchReducible_totJump_meet_meet_totJump`, `totJumpDegree_inf_le`,
  `kleenePostId`, `weihrauchStrictLt_totJump_meet_witness`,
  `exists_weihrauchStrictLt_totJump_meet`, `exists_lt_totJumpDegree_inf`).

## Main declarations

- `Papers.arxiv_2402_13163.zerosPad`,
  `Papers.arxiv_2402_13163.exists_totJump_fractal_pair`,
  `Papers.arxiv_2402_13163.isBaireFractal_totJump_iff`,
  `Papers.arxiv_2402_13163.not_isBaireFractal_totJump`.
- `Papers.arxiv_2402_13163.isJoinIrreducibleProblem_totJump`,
  `Papers.arxiv_2402_13163.isJoinIrreducibleDegree_totJumpDegree`.
- `Papers.arxiv_2402_13163.weihrauchReducible_coprod_totJump_totJump_coprod`,
  `Papers.arxiv_2402_13163.totJumpDegree_sup_le`,
  `Papers.arxiv_2402_13163.weihrauchStrictLt_coprod_totJump_iff`,
  `Papers.arxiv_2402_13163.totJumpDegree_sup_lt_iff`,
  `Papers.arxiv_2402_13163.totJumpDegree_sup_eq_iff`.
- `Papers.arxiv_2402_13163.weihrauchReducible_totJump_meet_meet_totJump`,
  `Papers.arxiv_2402_13163.totJumpDegree_inf_le`,
  `Papers.arxiv_2402_13163.kleenePostStreamClass`,
  `Papers.arxiv_2402_13163.kleenePostId`,
  `Papers.arxiv_2402_13163.kleenePostId_dom_nonempty`,
  `Papers.arxiv_2402_13163.not_weihrauchReducible_kleenePostId`,
  `Papers.arxiv_2402_13163.weihrauchStrictLt_totJump_meet_witness`,
  `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_totJump_meet`,
  `Papers.arxiv_2402_13163.exists_lt_totJumpDegree_inf`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 3
  `\label{sec:tot-jump}`, lines 922–986 and 1026–1069): Lemma 3.14 (`\thlabel{thm:fractal}`),
  Theorem 3.15 (`\thlabel{thm:total_and_join_irreducible}`), Corollary 3.16, and Proposition 3.19
  (`thm:tj-meet`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability
open scoped Computability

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

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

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

private lemma isType2Computable_prependTag_coord0
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p 0) (g p))) := by
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦
      Part.some (prependTag (u 0) (sndStream u))) :=
    isType2Computable_head_transform (k := 1) (fun w _ ↦ w.getD 0 0)
      ((Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const 0)).to₂
      (fun m ↦ 2 * m + 1)
      (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      (fun u ↦ prependTag (u 0) (sndStream u))
      (fun u m hm ↦ by
        obtain rfl : m = 0 := by omega
        rw [prependTag_zero, getD_prefixWord u Nat.zero_lt_one 0])
      (fun u m ↦ by rw [Nat.add_comm 1 m, prependTag_succ, sndStream_apply])
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const 0)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p 0) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p 0) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p 0) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_bind_evalType2_zero {H : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hH : IsType2Computable H) :
    IsType2Computable (fun x : ℕ → ℕ ↦ (H x).bind fun y ↦ evalType2 (x 0) y) := by
  have hcomp := isType2Computable_evalType2_tail.comp
    ((isType2Computable_prependTag_coord0 isType2Computable_sndStream).comp
      (IsType2Computable.id.pair hH))
  have heq : (fun x : ℕ → ℕ ↦
        (((PFun.id (ℕ → ℕ) x).bind fun x' ↦ (H x).map fun y ↦ pairStream x' y).bind
          fun u ↦ Part.some (prependTag (u 0) (sndStream u))).bind
          fun v ↦ evalType2 (v 0) (tailStream v)) =
      fun x ↦ (H x).bind fun y ↦ evalType2 (x 0) y := by
    funext x; refine Part.ext fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨v, hv, hz⟩ := Part.mem_bind_iff.mp h
      obtain ⟨u, hu, hvu⟩ := Part.mem_bind_iff.mp hv
      rw [Part.mem_some_iff] at hvu; subst hvu
      obtain ⟨x', hx', hmap⟩ := Part.mem_bind_iff.mp hu
      rw [PFun.id_apply, Part.mem_some_iff] at hx'
      rw [hx'] at hmap
      obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp hmap
      have h0 : pairStream x y 0 = x 0 := pairStream_two_mul x y 0
      simp only [prependTag_zero, tailStream_prependTag, h0, sndStream_pairStream] at hz
      exact Part.mem_bind_iff.mpr ⟨y, hy, hz⟩
    · obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.mp h
      have h0 : pairStream x y 0 = x 0 := pairStream_two_mul x y 0
      refine Part.mem_bind_iff.mpr ⟨prependTag (x 0) y,
        Part.mem_bind_iff.mpr ⟨pairStream x y, Part.mem_bind_iff.mpr
          ⟨x, Part.mem_some x, (Part.mem_map_iff _).mpr ⟨y, hy, rfl⟩⟩,
          Part.mem_some_iff.mpr (by simp [h0])⟩, ?_⟩
      simpa only [prependTag_zero, tailStream_prependTag] using hz
  exact heq ▸ hcomp

private lemma filterMap_range_prefix_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) :
    (List.range L₁).filterMap g₁ <+: (List.range L₂).filterMap g₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  exact List.prefix_append _ _

private lemma filterMap_pairSub_prefixWord (p : ℕ → ℕ) (offset : ℕ) (hoff : offset < 2) (m : ℕ) :
    (List.range (m / 2)).filterMap (fun j ↦ (prefixWord p m)[2 * j + offset]?) =
      prefixWord (fun j ↦ p (2 * j + offset)) (m / 2) := by
  have hfm : ∀ L, L ≤ m / 2 →
      (List.range L).filterMap (fun j ↦ (prefixWord p m)[2 * j + offset]?) =
        prefixWord (fun j ↦ p (2 * j + offset)) L := fun L hL ↦ by
    induction L with
    | zero => simp [prefixWord_zero]
    | succ d ih =>
      rw [List.range_succ, List.filterMap_append, ih (by omega), prefixWord_succ]
      have hd : 2 * d + offset < (prefixWord p m).length := by simp; omega
      simp [List.getElem?_eq_getElem hd]
  exact hfm (m / 2) le_rfl

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

end Helpers

section ZerosPadAndFractal

/-- Prepends `k` zeroes to a Baire-space stream `y : ℕ → ℕ`. -/
def zerosPad (k : ℕ) (y : ℕ → ℕ) : ℕ → ℕ := fun n ↦ if n < k then 0 else y (n - k)

/-- Definitional equality for `zerosPad`. -/
theorem zerosPad_def (k : ℕ) (y : ℕ → ℕ) :
    zerosPad k y = fun n ↦ if n < k then 0 else y (n - k) := by rfl

/-- Pointwise evaluation of `zerosPad`. -/
@[simp, grind =] theorem zerosPad_apply (k : ℕ) (y : ℕ → ℕ) (n : ℕ) :
    zerosPad k y n = if n < k then 0 else y (n - k) := by rfl

/-- Zero-padding by `0` leaves a stream unchanged. -/
@[simp, grind =] theorem zerosPad_zero (y : ℕ → ℕ) : zerosPad 0 y = y := by
  ext n; simp

/-- Prefix zero-padding composes additively: `zerosPad (a + b) y = zerosPad a (zerosPad b y)`. -/
theorem zerosPad_add (a b : ℕ) (y : ℕ → ℕ) :
    zerosPad (a + b) y = zerosPad a (zerosPad b y) := by
  ext n; simp only [zerosPad_apply]
  split_ifs with h1 h2 h3 <;> try omega
  congr 1; omega

/-- Zero-padding by a fixed length `k : ℕ` is Type-2 computable on Baire space. -/
theorem isType2Computable_zerosPad (k : ℕ) :
    IsType2Computable (fun y : ℕ → ℕ ↦ Part.some (zerosPad k y)) :=
  isType2Computable_head_transform (k := k) (fun _ _ ↦ 0) (Computable.const 0).to₂
    id Computable.id (zerosPad k) (fun _ m hm ↦ by simp [hm])
    (fun y m ↦ by simp [Nat.add_comm k m])

private def firstOneIdx (w : List ℕ) : Option ℕ :=
  ((List.range w.length).filterMap fun s ↦ if w[s]? = some 1 then some s else none).head?

private lemma primrec_firstOneIdx : Primrec firstOneIdx := by
  have hstep : Primrec₂ fun (w : List ℕ) (s : ℕ) ↦ if w[s]? = some 1 then some s else none :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const (some 1)))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact Primrec.list_head?.comp
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.list_length) hstep)

private lemma firstOneIdx_mono {u v : List ℕ} (huv : u <+: v) {s : ℕ}
    (hs : firstOneIdx u = some s) : firstOneIdx v = some s := by
  have hget : ∀ j < u.length, u[j]? = v[j]? := fun j hj ↦ by
    rcases huv with ⟨t, rfl⟩
    rw [List.getElem?_append_left hj]
  obtain ⟨zs, hzs⟩ := filterMap_range_prefix_of_le
    (g₁ := fun a ↦ if u[a]? = some 1 then some a else none)
    (g₂ := fun a ↦ if v[a]? = some 1 then some a else none)
    huv.length_le fun j hj ↦ by rw [hget j hj]
  dsimp only [firstOneIdx] at hs ⊢; rw [← hzs]
  cases hxs : (List.range u.length).filterMap
      (fun a ↦ if u[a]? = some 1 then some a else none) with
  | nil => simp [hxs] at hs
  | cons a xs' => simpa [hxs] using hs

private lemma firstOneIdx_prefixWord_zerosPad (t : ℕ) (p : ℕ → ℕ) :
    firstOneIdx (prefixWord (zerosPad t (prependTag 1 p)) (t + 1)) = some t := by
  have hpre : (List.range t).filterMap (fun s ↦
      if (prefixWord (zerosPad t (prependTag 1 p)) (t + 1))[s]? = some 1
      then some s else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro s hs; rw [List.mem_range] at hs
    have hlt : s < (prefixWord (zerosPad t (prependTag 1 p)) (t + 1)).length := by simp; omega
    rw [List.getElem?_eq_getElem hlt, getElem_prefixWord]
    simp [hs]
  have hlt : t < (prefixWord (zerosPad t (prependTag 1 p)) (t + 1)).length := by simp
  dsimp only [firstOneIdx]
  rw [length_prefixWord, List.range_succ, List.filterMap_append, hpre, List.nil_append]
  simp

private def skipPastOneStep (w : List ℕ) (d : ℕ) : Option ℕ :=
  (firstOneIdx w).bind fun t ↦ w[t + 1 + d]?

private noncomputable def skipPastOne : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep skipPastOneStep)

private lemma isPrefixConsistent_skipPastOneStep : IsPrefixConsistent skipPastOneStep := by
  rw [isPrefixConsistent_iff]; intro u v huv d b hb
  obtain ⟨t, ht, hget⟩ := Option.bind_eq_some_iff.mp hb
  rw [skipPastOneStep, firstOneIdx_mono huv ht, Option.bind_some]
  obtain ⟨hln, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  exact List.prefix_iff_getElem?.mp huv (t + 1 + d) hln

private lemma isType2Computable_skipPastOne : IsType2Computable skipPastOne := by
  have hcomp : Computable₂ skipPastOneStep :=
    (Primrec.option_bind (primrec_firstOneIdx.comp Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.succ.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst))).to₂).to_comp.to₂
  exact IsType2Computable.of_step hcomp isPrefixConsistent_skipPastOneStep fun _ _ ↦
    isPrefixConsistent_skipPastOneStep.mem_evalWordMachine_wordMachineOfStep_iff

private lemma skipPastOne_zerosPad (t : ℕ) (p : ℕ → ℕ) :
    skipPastOne (zerosPad t (prependTag 1 p)) = Part.some p := by
  refine Part.ext fun q ↦ ?_
  rw [skipPastOne, isPrefixConsistent_skipPastOneStep.mem_evalWordMachine_wordMachineOfStep_iff,
    Part.mem_some_iff, funext_iff]
  have hbase := firstOneIdx_prefixWord_zerosPad t p
  refine ⟨fun hall d ↦ ?_, fun hq d ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall d
    obtain ⟨s, hs, hget⟩ := Option.bind_eq_some_iff.mp hn
    have hm1 := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_left n (t + 1))) hs
    have hm2 := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_right n (t + 1))) hbase
    have hst : s = t := Option.some.inj (hm1.symm.trans hm2)
    subst hst
    obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp hget
    rw [getElem_prefixWord, zerosPad_apply] at hval
    split_ifs at hval with hlt
    · omega
    · rw [show s + 1 + d - s = d + 1 from by omega, prependTag_succ] at hval
      exact hval.symm
  · refine ⟨t + 1 + d + 1, ?_⟩
    have hm := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (by omega : t + 1 ≤ t + 1 + d + 1))
      hbase
    have hlt : t + 1 + d < (prefixWord (zerosPad t (prependTag 1 p)) (t + 1 + d + 1)).length := by
      simp
    simp only [skipPastOneStep, hm, Option.bind_some, List.getElem?_eq_getElem hlt,
      getElem_prefixWord]
    rw [zerosPad_apply]; split_ifs with hlt2
    · omega
    · rw [show t + 1 + d - t = d + 1 from by omega, prependTag_succ, hq d]

private def fractalEStep (w : List ℕ) (k : ℕ) : Option ℕ :=
  (firstOneIdx w).bind fun s ↦ (wordMachineType2 s.unpair.1 w)[k]?

private def fractalIStep (w : List ℕ) (k : ℕ) : Option ℕ :=
  let evens := (List.range (w.length / 2)).filterMap fun j ↦ w[2 * j]?
  (firstOneIdx evens).bind fun s ↦ (wordMachineType2 s.unpair.2 w)[k]?

private noncomputable def fractalEOp : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep fractalEStep)

private noncomputable def fractalIOp : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep fractalIStep)

private lemma isPrefixConsistent_fractalEStep : IsPrefixConsistent fractalEStep := by
  rw [isPrefixConsistent_iff]; intro u v huv k b hb
  obtain ⟨s, hs, hget⟩ := Option.bind_eq_some_iff.mp hb
  rw [fractalEStep, firstOneIdx_mono huv hs, Option.bind_some]
  exact (isPrefixMonotone_wordMachineType2 s.unpair.1).getElem?_eq_some huv hget

private lemma isPrefixConsistent_fractalIStep : IsPrefixConsistent fractalIStep := by
  rw [isPrefixConsistent_iff]; intro u v huv k b hb
  obtain ⟨s, hs, hget⟩ := Option.bind_eq_some_iff.mp hb
  have hev : ((List.range (u.length / 2)).filterMap fun j ↦ u[2 * j]?) <+:
      (List.range (v.length / 2)).filterMap fun j ↦ v[2 * j]? :=
    filterMap_range_prefix_of_le (Nat.div_le_div_right huv.length_le) fun j hj ↦ by
      obtain ⟨t, ht⟩ := huv
      rw [← ht]
      exact (List.getElem?_append_left (by omega : 2 * j < u.length)).symm
  dsimp only [fractalIStep]
  rw [firstOneIdx_mono hev hs, Option.bind_some]
  exact (isPrefixMonotone_wordMachineType2 s.unpair.2).getElem?_eq_some huv hget

private lemma isType2Computable_fractalEOp : IsType2Computable fractalEOp := by
  have hcomp : Computable₂ fractalEStep :=
    (Primrec.option_bind (primrec_firstOneIdx.comp Primrec.fst)
      (Primrec.list_getElem?.comp
        (primrec_wordMachineType2.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).to₂).to_comp.to₂
  exact IsType2Computable.of_step hcomp isPrefixConsistent_fractalEStep fun _ _ ↦
    isPrefixConsistent_fractalEStep.mem_evalWordMachine_wordMachineOfStep_iff

private lemma isType2Computable_fractalIOp : IsType2Computable fractalIOp := by
  have hev : Primrec fun w : List ℕ ↦
      (List.range (w.length / 2)).filterMap fun j ↦ w[2 * j]? :=
    Primrec.listFilterMap
      (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  have hcomp : Computable₂ fractalIStep :=
    (Primrec.option_bind (primrec_firstOneIdx.comp (hev.comp Primrec.fst))
      (Primrec.list_getElem?.comp
        (primrec_wordMachineType2.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).to₂).to_comp.to₂
  exact IsType2Computable.of_step hcomp isPrefixConsistent_fractalIStep fun _ _ ↦
    isPrefixConsistent_fractalIStep.mem_evalWordMachine_wordMachineOfStep_iff

private noncomputable def fractalIdxE : ℕ :=
  (exists_evalType2_eq isType2Computable_fractalEOp).choose

private noncomputable def fractalIdxI : ℕ :=
  (exists_evalType2_eq isType2Computable_fractalIOp).choose

private lemma evalType2_fractalIdxE_zerosPad (s : ℕ) (p : ℕ → ℕ) :
    evalType2 fractalIdxE (zerosPad s (prependTag 1 p)) =
      evalType2 s.unpair.1 (zerosPad s (prependTag 1 p)) := by
  dsimp only [fractalIdxE]
  rw [(exists_evalType2_eq isType2Computable_fractalEOp).choose_spec]
  refine Part.ext fun q ↦ ?_
  rw [fractalEOp, isPrefixConsistent_fractalEStep.mem_evalWordMachine_wordMachineOfStep_iff,
    mem_evalType2_iff_exists_getElem?]
  have hbase := firstOneIdx_prefixWord_zerosPad s p
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k
    obtain ⟨s', hs', hget⟩ := Option.bind_eq_some_iff.mp hn
    have hm1 := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_left n (s + 1))) hs'
    have hm2 := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_right n (s + 1))) hbase
    obtain rfl : s' = s := Option.some.inj (hm1.symm.trans hm2)
    exact ⟨n, hget⟩
  · obtain ⟨n, hn⟩ := hall k
    refine ⟨max n (s + 1), ?_⟩
    have hm := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_right n (s + 1))) hbase
    have hget := (isPrefixMonotone_wordMachineType2 s.unpair.1).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_left n (s + 1))) hn
    simp [fractalEStep, hm, hget]

private lemma evalType2_fractalIdxI_zerosPad (s : ℕ) (p q : ℕ → ℕ) :
    evalType2 fractalIdxI (pairStream (zerosPad s (prependTag 1 p)) q) =
      evalType2 s.unpair.2 (pairStream (zerosPad s (prependTag 1 p)) q) := by
  dsimp only [fractalIdxI]
  rw [(exists_evalType2_eq isType2Computable_fractalIOp).choose_spec]
  refine Part.ext fun r ↦ ?_
  rw [fractalIOp, isPrefixConsistent_fractalIStep.mem_evalWordMachine_wordMachineOfStep_iff,
    mem_evalType2_iff_exists_getElem?]
  have hbase := firstOneIdx_prefixWord_zerosPad s p
  have hev_eq : ∀ m : ℕ,
      ((List.range (m / 2)).filterMap fun j ↦
        (prefixWord (pairStream (zerosPad s (prependTag 1 p)) q) m)[2 * j]?) =
      prefixWord (zerosPad s (prependTag 1 p)) (m / 2) := fun m ↦ by
    have h := filterMap_pairSub_prefixWord (pairStream (zerosPad s (prependTag 1 p)) q) 0
      (by omega) m
    have hfun : (fun j ↦ pairStream (zerosPad s (prependTag 1 p)) q (2 * j + 0)) =
        zerosPad s (prependTag 1 p) := funext fun j ↦ pairStream_two_mul _ _ j
    rwa [hfun] at h
  refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k
    dsimp only [fractalIStep] at hn
    rw [length_prefixWord, hev_eq n] at hn
    obtain ⟨s', hs', hget⟩ := Option.bind_eq_some_iff.mp hn
    have hm1 := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_left (n / 2) (s + 1))) hs'
    have hm2 :=
      firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (le_max_right (n / 2) (s + 1))) hbase
    obtain rfl : s' = s := Option.some.inj (hm1.symm.trans hm2)
    exact ⟨n, hget⟩
  · obtain ⟨n, hn⟩ := hall k
    let M := max n (2 * (s + 1))
    refine ⟨M, ?_⟩
    have hm := firstOneIdx_mono (prefixWord_isPrefix_iff.mpr (by omega : s + 1 ≤ M / 2)) hbase
    have hget := (isPrefixMonotone_wordMachineType2 s.unpair.2).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_left n (2 * (s + 1)))) hn
    dsimp only [fractalIStep]
    rw [length_prefixWord, hev_eq M, hm, Option.bind_some]
    exact hget

private lemma exists_fractalPadN :
    ∃ padN : ℕ → ℕ → ℕ, Primrec₂ padN ∧ ∀ (e k : ℕ), k < padN e k ∧
      ∀ (t : ℕ) (p : ℕ → ℕ),
        evalType2 (padN e k) (zerosPad t (prependTag 1 p)) = evalType2 e p := by
  have hG : IsType2Computable (fun x : ℕ → ℕ ↦
      (skipPastOne (tailStream x)).bind fun y ↦ evalType2 (x 0) y) :=
    isType2Computable_bind_evalType2_zero
      (isType2Computable_comp_some skipPastOne isType2Computable_skipPastOne
        isType2Computable_tailStream)
  obtain ⟨padN, hprim, hspec⟩ := exists_primrec_index_gt_of_family (α := ℕ)
    (F := fun e u ↦ (skipPastOne u).bind (evalType2 e))
    ⟨_, hG, fun e u ↦ by simp⟩
  refine ⟨padN, hprim, fun e k ↦ ⟨(hspec e k).1, fun t p ↦ ?_⟩⟩
  rw [congrFun (hspec e k).2 (zerosPad t (prependTag 1 p)), skipPastOne_zerosPad t p]
  exact Part.bind_some p (evalType2 e)

private lemma exists_fractalPadM :
    ∃ padM : ℕ → ℕ, Primrec padM ∧ ∀ (i t : ℕ) (p q : ℕ → ℕ),
      evalType2 (padM i) (pairStream (zerosPad t (prependTag 1 p)) q) =
        evalType2 i (pairStream p q) := by
  have hH : IsType2Computable (fun x : ℕ → ℕ ↦
      (skipPastOne (fstStream (tailStream x))).bind fun p ↦
        (Part.some (sndStream (tailStream x))).map fun q ↦ pairStream p q) :=
    (isType2Computable_comp_some skipPastOne isType2Computable_skipPastOne
      isType2Computable_fst_tail).pair isType2Computable_snd_tail
  have hG := isType2Computable_bind_evalType2_zero hH
  obtain ⟨padM, hprim, hspec⟩ := exists_primrec_index_of_family (α := ℕ)
    (F := fun i u ↦
      (skipPastOne (fstStream u)).bind fun p ↦ evalType2 i (pairStream p (sndStream u)))
    ⟨_, hG, fun i u ↦ Part.ext fun z ↦ by
      simp only [prependTag_zero, tailStream_prependTag, Part.mem_bind_iff, Part.mem_map_iff,
        Part.mem_some_iff]
      exact ⟨fun ⟨_, ⟨p, hp, q, hq, rfl⟩, hz⟩ ↦ ⟨p, hp, hq ▸ hz⟩,
        fun ⟨p, hp, hz⟩ ↦ ⟨pairStream p (sndStream u), ⟨p, hp, sndStream u, rfl, rfl⟩, hz⟩⟩⟩
  refine ⟨padM, hprim, fun i t p q ↦ ?_⟩
  rw [congrFun (hspec i) (pairStream (zerosPad t (prependTag 1 p)) q), fstStream_pairStream,
    sndStream_pairStream, skipPastOne_zerosPad t p, Part.bind_some]

private noncomputable def fractalPadN : ℕ → ℕ → ℕ := exists_fractalPadN.choose
private lemma primrec₂_fractalPadN : Primrec₂ fractalPadN := exists_fractalPadN.choose_spec.1
private lemma fractalPadN_spec (e k : ℕ) : k < fractalPadN e k ∧
    ∀ (t : ℕ) (p : ℕ → ℕ),
      evalType2 (fractalPadN e k) (zerosPad t (prependTag 1 p)) = evalType2 e p :=
  exists_fractalPadN.choose_spec.2 e k

private noncomputable def fractalPadM : ℕ → ℕ := exists_fractalPadM.choose
private lemma primrec_fractalPadM : Primrec fractalPadM := exists_fractalPadM.choose_spec.1
private lemma fractalPadM_spec (i t : ℕ) (p q : ℕ → ℕ) :
    evalType2 (fractalPadM i) (pairStream (zerosPad t (prependTag 1 p)) q) =
      evalType2 i (pairStream p q) :=
  exists_fractalPadM.choose_spec.2 i t p q

private noncomputable def fractalForward (k : ℕ) (x : ℕ → ℕ) : ℕ → ℕ :=
  let s := Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1))
  prependTag fractalIdxE (prependTag fractalIdxI
    (zerosPad s (prependTag 1 (tailStream (tailStream x)))))

private lemma isType2Computable_fractalForward (k : ℕ) :
    IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (fractalForward k x)) := by
  let padLen : ℕ → ℕ → ℕ := fun e i ↦ Nat.pair (fractalPadN e k) (fractalPadM i)
  have hpad : Computable₂ padLen :=
    (Primrec₂.natPair.comp (primrec₂_fractalPadN.comp Primrec.fst (Primrec.const k))
      (primrec_fractalPadM.comp Primrec.snd)).to_comp.to₂
  let req : List ℕ → ℕ → ℕ := fun _ m ↦ m + 3
  let out : List ℕ → ℕ → ℕ := fun w m ↦
    if m = 0 then fractalIdxE
    else if m = 1 then fractalIdxI
    else
      let L := padLen (w.getD 0 0) (w.getD 1 0)
      if m - 2 < L then 0
      else if m - 2 = L then 1
      else w.getD (2 + (m - 2 - L - 1)) 0
  have hreq_comp : Computable₂ req :=
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 3)).to_comp.to₂
  have hw0 : Computable fun wm : List ℕ × ℕ ↦ wm.1.getD 0 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const 0)
  have hw1 : Computable fun wm : List ℕ × ℕ ↦ wm.1.getD 1 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const 1)
  have hL : Computable fun wm : List ℕ × ℕ ↦ padLen (wm.1.getD 0 0) (wm.1.getD 1 0) :=
    hpad.comp hw0 hw1
  have hm2 : Computable fun wm : List ℕ × ℕ ↦ wm.2 - 2 :=
    Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 2)
  have hout_comp : Computable₂ out := by
    have hidx : Computable fun wm : List ℕ × ℕ ↦
        wm.1.getD (2 + (wm.2 - 2 - padLen (wm.1.getD 0 0) (wm.1.getD 1 0) - 1)) 0 :=
      (Primrec.list_getD 0).to_comp.comp Computable.fst
        (Primrec.nat_add.to_comp.comp (Computable.const 2)
          (Primrec.nat_sub.to_comp.comp
            (Primrec.nat_sub.to_comp.comp hm2 hL) (Computable.const 1)))
    have h2 := Computable.cond (Primrec.eq.decide.to_comp.comp hm2 hL) (Computable.const 1) hidx
    have h1 := Computable.cond (Primrec.nat_lt.decide.to_comp.comp hm2 hL) (Computable.const 0) h2
    have h01 := Computable.cond
      (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 1))
      (Computable.const fractalIdxI) h1
    refine (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
      (Computable.const fractalIdxE) h01).of_eq fun ⟨w, m⟩ ↦ ?_
    dsimp only [out, padLen]
    rcases m with _ | _ | m
    · simp
    · simp
    · have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne0, hne1, Bool.cond_decide, ↓reduceIte, show m + 2 - 2 = m from by omega]
  refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
    (fun u v m huv hm ↦ ?_) (fun x m ↦ ⟨m + 3, le_rfl, ?_⟩)
  · rcases huv with ⟨t, rfl⟩
    have hget : ∀ {i : ℕ}, i < u.length → (u ++ t).getD i 0 = u.getD i 0 := fun hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    dsimp only [req] at hm
    dsimp only [out]; rw [hget (by omega), hget (by omega)]
    split_ifs with h0 h1 hlt heq
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hget (by omega)
  · have h0 := getD_prefixWord x (by omega : 0 < m + 3) 0
    have h1 := getD_prefixWord x (by omega : 1 < m + 3) 0
    dsimp only [out, fractalForward, padLen]; rw [h0, h1]
    rcases m with _ | _ | m
    · simp
    · simp
    · have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, show m + 2 - 2 = m from by omega, prependTag_succ,
        zerosPad_apply]
      split_ifs with hlt heq
      · rfl
      · simp [heq]
      · have hgt : Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1)) < m := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
        have hidx_lt :
            2 + (m - Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1)) - 1) < m + 2 + 3 := by
          omega
        rw [getD_prefixWord x hidx_lt 0]
        have hm_sub : m - Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1)) = d + 1 := by omega
        rw [hm_sub, prependTag_succ]
        simp only [tailStream_apply]
        congr 1; omega

private lemma fractalForward_mem_set (k : ℕ) (x : ℕ → ℕ) :
    ∃ y : ℕ → ℕ, fractalForward k x =
      prependTag fractalIdxE (prependTag fractalIdxI (zerosPad k y)) := by
  let s := Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1))
  have hk_lt : k < s := (fractalPadN_spec (x 0) k).1.trans_le (Nat.left_le_pair _ _)
  refine ⟨zerosPad (s - k) (prependTag 1 (tailStream (tailStream x))), ?_⟩
  dsimp only [fractalForward]
  rw [← zerosPad_add k (s - k), Nat.add_sub_of_le hk_lt.le]

private lemma totJump_toMultifunction_fractalForward {X Y : Type*} (f : Problem X Y)
    (k : ℕ) (x : ℕ → ℕ) :
    (totJump f).toMultifunction (fractalForward k x) = (totJump f).toMultifunction x := by
  let p := tailStream (tailStream x)
  let s := Nat.pair (fractalPadN (x 0) k) (fractalPadM (x 1))
  have he1 : evalType2 fractalIdxE (zerosPad s (prependTag 1 p)) = evalType2 (x 0) p := by
    rw [evalType2_fractalIdxE_zerosPad]
    simpa [s] using (fractalPadN_spec (x 0) k).2 s p
  have he2 : ∀ q, evalType2 fractalIdxI (pairStream (zerosPad s (prependTag 1 p)) q) =
      evalType2 (x 1) (pairStream p q) := fun q ↦ by
    rw [evalType2_fractalIdxI_zerosPad]
    simpa [s] using fractalPadM_spec (x 1) s p q
  ext t
  simp only [mem_totJump_toMultifunction_iff, fractalForward, prependTag_zero, prependTag_succ,
    tailStream_prependTag, totJumpValid_iff]
  dsimp only [p, s] at he1 he2; simp_rw [he1, he2]

/-- Lemma 3.14 (`thm:fractal`, `jump.tex:922-947`): there exist uniform indices `e_bar, i_bar : ℕ`
such that for every problem `f` and every `k : ℕ`, `totJump f` is Weihrauch equivalent to its
restriction to `{prependTag e_bar (prependTag i_bar (zerosPad k y)) | y : ℕ → ℕ}`. -/
theorem exists_totJump_fractal_pair :
    ∃ e_bar i_bar : ℕ, ∀ {X Y : Type*} (f : Problem X Y) (k : ℕ),
      WeihrauchEquiv (totJump f) (restrictDom (totJump f)
        {x : ℕ → ℕ | ∃ y : ℕ → ℕ, x = prependTag e_bar (prependTag i_bar (zerosPad k y))}) := by
  refine ⟨fractalIdxE, fractalIdxI, fun {X Y} f k ↦ ⟨?_, weihrauchReducible_restrictDom _ _⟩⟩
  refine (weihrauchReducible_baire_iff (totJump_ρX f) (totJump_ρY f)
      (by simp) (by simp)).mpr
    ⟨fun x ↦ Part.some (fractalForward k x), fun pq ↦ Part.some (sndStream pq),
      isType2Computable_fractalForward k, isType2Computable_sndStream, fun x _ ↦ ?_⟩
  refine ⟨fractalForward k x, Part.mem_some _, ?_, fun q hq ↦ ?_⟩
  · rw [restrictDom_dom, totJump_dom, Set.inter_univ]
    exact fractalForward_mem_set k x
  · obtain ⟨-, hqf⟩ := mem_restrictDom_toMultifunction_iff.mp hq
    rw [totJump_toMultifunction_fractalForward] at hqf
    exact ⟨q, by simp, hqf⟩

private lemma evalType2_encode_none (c : Nat.Partrec.Code) (hc : ∀ n, c.eval n = Part.none)
    (p : ℕ → ℕ) : evalType2 (Encodable.encode c) p = Part.none := by
  refine Part.eq_none_iff.mpr fun q hq ↦ ?_
  obtain ⟨n, hn⟩ := mem_evalType2_iff_exists_getElem?.mp hq 0
  rw [wordMachineType2_def, Denumerable.ofNat_encode, wordMachineOfStep_def] at hn
  obtain ⟨m, -, hget⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hn)
  have hnone : rawStepType2 c (prefixWord p n) m = none := by
    by_contra hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    rw [rawStepType2_def] at hb
    obtain ⟨j, -, hevaln⟩ := List.mem_filterMap.mp (List.mem_of_head? hb)
    have hev := Nat.Partrec.Code.evaln_sound hevaln
    rw [hc] at hev
    exact Part.notMem_none b hev
  rw [hnone] at hget; cases hget

/-- Exact characterization of unrestricted cylinder fractality (`IsBaireFractal`) for `totJump f`:
`totJump f` is a Baire-space fractal over all word cylinders if and only if `f.dom = ∅`. -/
theorem isBaireFractal_totJump_iff {X Y : Type*} {f : Problem X Y} :
    IsBaireFractal (totJump f) ↔ f.dom = ∅ := by
  refine ⟨fun hfrac ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp Nat.Partrec.none
    let e₀ := Encodable.encode c
    have hred_id : WeihrauchReducible (restrictDom (totJump f) (PiNat.wordCylinder [e₀]))
        Problem.idBaire := by
      refine (weihrauchReducible_baire_iff (by simp) (by simp) Problem.idBaire_ρX
          Problem.idBaire_ρY).mpr
        ⟨PFun.id (ℕ → ℕ), fun _ ↦ Part.some (fun _ ↦ 0), IsType2Computable.id,
          IsType2Computable.const (Computable.const 0), fun x hx ↦ ?_⟩
      have hx_cyl : x ∈ PiNat.wordCylinder [e₀] := by
        simpa [restrictDom_dom, totJump_dom] using hx
      have hx0 : x 0 = e₀ := PiNat.mem_wordCylinder_iff.mp hx_cyl 0 (by simp)
      refine ⟨x, Part.mem_some x, by simp, fun q _ ↦ ⟨fun _ ↦ 0, Part.mem_some _, ?_⟩⟩
      refine mem_restrictDom_toMultifunction_iff.mpr ⟨hx_cyl, ?_⟩
      rw [mem_totJump_toMultifunction_iff]
      intro hval
      obtain ⟨⟨r, hr, -⟩, -⟩ := totJumpValid_iff.mp hval
      rw [hx0, evalType2_encode_none c (fun n ↦ congrFun hc n)] at hr
      exact (Part.notMem_none r hr).elim
    exact weihrauchReducible_totJump_idBaire_iff.mp
      (((isBaireFractal_iff.mp hfrac).2 [e₀]).1.trans hred_id)
  · refine isBaireFractal_iff.mpr ⟨by simp, fun σ ↦
      ⟨?_, weihrauchReducible_restrictDom _ _⟩⟩
    have hfe : WeihrauchEquiv f emptyProblem :=
      ⟨weihrauchReducible_emptyProblem_iff.mpr hdom, weihrauchReducible_emptyProblem f⟩
    have htot_eq : WeihrauchEquiv (totJump f) (totJump emptyProblem) :=
      weihrauchEquiv_totJump_of_weihrauchEquiv hfe
    let p₀ : ℕ → ℕ := PiNat.prependWord σ (fun _ ↦ 0)
    have hp₀_comp : Computable p₀ := by
      have hfin : Computable fun n : ℕ ↦ (σ[n]?).getD 0 :=
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const σ) Primrec.id)
          (Primrec.const 0)).to_comp
      refine (Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.id
        (Computable.const σ.length)) hfin (Computable.const 0)).of_eq fun n ↦ ?_
      dsimp only [p₀]
      by_cases hn : n < σ.length
      · simp only [id_eq, hn, decide_true, Bool.cond_true]
        rw [PiNat.prependWord_apply_of_lt hn, List.getElem?_eq_getElem hn, Option.getD_some]
      · simp only [id_eq, hn, decide_false, Bool.cond_false,
          PiNat.prependWord_apply_of_le (not_lt.mp hn)]
    have hp₀_cyl : p₀ ∈ PiNat.wordCylinder σ := PiNat.prependWord_mem_wordCylinder σ _
    have hid_sub : WeihrauchReducible Problem.idBaire
        (restrictDom (totJump f) (PiNat.wordCylinder σ)) := by
      refine weihrauchReducible_idBaire_of_mem_realizerDom (p := p₀) ?_ hp₀_comp
      rw [Problem.mem_realizerDom_iff]
      refine ⟨p₀, by simp, ?_⟩
      rw [Problem.dom_eq, restrictDom_toMultifunction_dom, totJump_toMultifunction_dom]
      exact ⟨hp₀_cyl, trivial⟩
    exact htot_eq.1.trans (weihrauchEquiv_totJump_emptyProblem.1.trans hid_sub)

/-- Whenever `f.dom.Nonempty`, `totJump f` is not an unrestricted word-cylinder `IsBaireFractal`
(as an initial cylinder `[e₀]` can pin the first index `x 0` to an everywhere-diverging code). -/
theorem not_isBaireFractal_totJump {X Y : Type*} {f : Problem X Y} (hf : f.dom.Nonempty) :
    ¬ IsBaireFractal (totJump f) := by
  rw [isBaireFractal_totJump_iff]
  exact Set.nonempty_iff_ne_empty.mp hf

end ZerosPadAndFractal

section JoinIrreducibilityAndSup

/-- Theorem 3.15 (`thm:total_and_join_irreducible`, `jump.tex:950-966`): `totJump f` is
join-irreducible for every computational problem `f`. -/
theorem isJoinIrreducibleProblem_totJump {X Y : Type*} (f : Problem X Y) :
    IsJoinIrreducibleProblem (totJump f) := by
  refine isJoinIrreducibleProblem_iff.mpr ⟨by simp, fun g₀ g₁ heqv ↦ ?_⟩
  have hred : WeihrauchReducible (totJump f) (g₀.toBaire.coprod g₁.toBaire) :=
    heqv.1.trans (coprod_weihrauchReducible_iff.mpr
      ⟨(weihrauchEquiv_toBaire g₀).1.trans (weihrauchReducible_coprod_left _ _),
       (weihrauchEquiv_toBaire g₁).1.trans (weihrauchReducible_coprod_right _ _)⟩)
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  obtain ⟨e_bar, i_bar, hfrac⟩ := exists_totJump_fractal_pair
  let p₀ : ℕ → ℕ := prependTag e_bar (prependTag i_bar (fun _ ↦ 0))
  have hp₀_dom : p₀ ∈ (totJump f).dom := by simp
  obtain ⟨r₀, hr₀, s₀, hs₀, -, -⟩ := hpt (by simp : p₀ ∈ (totJump f).ρX p₀) hp₀_dom
  obtain ⟨m, hm⟩ := hcH.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let Xm : Set (ℕ → ℕ) :=
    {x : ℕ → ℕ | ∃ y : ℕ → ℕ, x = prependTag e_bar (prependTag i_bar (zerosPad m y))}
  have hcyl : ∀ x ∈ Xm, x ∈ PiNat.cylinder p₀ m := by
    rintro x ⟨y, rfl⟩
    refine PiNat.mem_cylinder_iff.mpr fun j hj ↦ ?_
    rcases j with _ | _ | d
    · simp [p₀]
    · simp [p₀]
    · simp [p₀, show d < m by omega]
  let H' : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦ (H x).bind fun r ↦ Part.some (tailStream r)
  have hcH' : IsType2Computable H' := isType2Computable_tailStream.comp hcH
  let Ktag : ℕ → (ℕ → ℕ) →. (ℕ → ℕ) := fun b pr ↦
    K (pairStream (fstStream pr) (prependTag b (sndStream pr)))
  have hcKtag : ∀ b : ℕ, IsType2Computable (Ktag b) := fun b ↦
    isType2Computable_comp_some K hcK (isType2Computable_some_pair isType2Computable_fstStream
      (isType2Computable_some_comp (isType2Computable_prependTag b) isType2Computable_sndStream))
  rcases Representation.mem_sum_iff.mp hs₀ with ⟨hr₀_tag, _, _, _⟩ | ⟨hr₀_tag, _, _, _⟩
  · left
    have hred₀ : WeihrauchReducible (totJump f) g₀ := by
      refine (hfrac f m).1.trans ((weihrauchReducible_iff_pointwise.mpr
        ⟨H', Ktag 0, hcH', hcKtag 0, fun x x' hxx' ⟨y₀, hy₀⟩ ↦ ?_⟩).trans
        (weihrauchEquiv_toBaire g₀).2)
      have hxx : x' = x := by simpa using hxx'
      obtain ⟨hxXm, hy₀f⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
      have hxXm_x : x ∈ Xm := hxx ▸ hxXm
      have hy₀f_x : y₀ ∈ (totJump f).toMultifunction x := hxx ▸ hy₀f
      obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp : x ∈ (totJump f).ρX x) ⟨y₀, hy₀f_x⟩
      have hr0 : r 0 = 0 := (hm x (hcyl x hxXm_x) r hr 0 Nat.zero_lt_one).trans hr₀_tag
      rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
          (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
        ⟨_, rfl⟩ | ⟨hr1, _⟩
      · obtain ⟨_, v₀, hv₀, _⟩ := hnes
        refine ⟨tailStream r, Part.mem_bind_iff.mpr ⟨r, hr, Part.mem_some _⟩,
          tailStream r, by simp, ⟨v₀, hv₀⟩, fun t₀ v₀' hv₀t hv₀u ↦ ?_⟩
        have hv_eq : v₀' = t₀ := by simpa using hv₀t
        obtain ⟨q, hq, y, hyq, hyf⟩ := @hK (prependTag 0 v₀') (Sum.inl v₀') (by simp)
          (by simpa using hv₀u)
        rw [hv_eq] at hq
        exact ⟨q, by simpa [Ktag] using hq, y, by simpa using hyq,
          mem_restrictDom_toMultifunction_iff.mpr ⟨hxXm, hxx ▸ hyf⟩⟩
      · omega
    exact ⟨hred₀, (weihrauchReducible_coprod_left g₀ g₁).trans heqv.2⟩
  · right
    have hred₁ : WeihrauchReducible (totJump f) g₁ := by
      refine (hfrac f m).1.trans ((weihrauchReducible_iff_pointwise.mpr
        ⟨H', Ktag 1, hcH', hcKtag 1, fun x x' hxx' ⟨y₀, hy₀⟩ ↦ ?_⟩).trans
        (weihrauchEquiv_toBaire g₁).2)
      have hxx : x' = x := by simpa using hxx'
      obtain ⟨hxXm, hy₀f⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
      have hxXm_x : x ∈ Xm := hxx ▸ hxXm
      have hy₀f_x : y₀ ∈ (totJump f).toMultifunction x := hxx ▸ hy₀f
      obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp : x ∈ (totJump f).ρX x) ⟨y₀, hy₀f_x⟩
      have hr1 : r 0 = 1 := (hm x (hcyl x hxXm_x) r hr 0 Nat.zero_lt_one).trans hr₀_tag
      rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
          (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
        ⟨hr0, _⟩ | ⟨_, rfl⟩
      · omega
      · obtain ⟨_, v₁, hv₁, _⟩ := hnes
        refine ⟨tailStream r, Part.mem_bind_iff.mpr ⟨r, hr, Part.mem_some _⟩,
          tailStream r, by simp, ⟨v₁, hv₁⟩, fun t₁ v₁' hv₁t hv₁u ↦ ?_⟩
        have hv_eq : v₁' = t₁ := by simpa using hv₁t
        obtain ⟨q, hq, y, hyq, hyf⟩ := @hK (prependTag 1 v₁') (Sum.inr v₁') (by simp)
          (by simpa using hv₁u)
        rw [hv_eq] at hq
        exact ⟨q, by simpa [Ktag] using hq, y, by simpa using hyq,
          mem_restrictDom_toMultifunction_iff.mpr ⟨hxXm, hxx ▸ hyf⟩⟩
    exact ⟨hred₁, (weihrauchReducible_coprod_right g₀ g₁).trans heqv.2⟩

/-- Theorem 3.15: `totJumpDegree d` is join-irreducible in `WeihrauchDegree` for every `d`. -/
theorem isJoinIrreducibleDegree_totJumpDegree (d : WeihrauchDegree) :
    IsJoinIrreducibleDegree (totJumpDegree d) := by
  obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq d
  rw [totJumpDegree_degree, isJoinIrreducibleDegree_degree_iff]
  exact isJoinIrreducibleProblem_totJump f

/-- Corollary 3.16(1) (`jump.tex:971-979`): `totJump` is sub-distributive over coproducts:
$\mathsf{tJ}(f) \sqcup \mathsf{tJ}(g) \le_{\mathrm{W}} \mathsf{tJ}(f \sqcup g)$. -/
theorem weihrauchReducible_coprod_totJump_totJump_coprod {X₁ Y₁ X₂ Y₂ : Type*}
    (f : Problem X₁ Y₁) (g : Problem X₂ Y₂) :
    WeihrauchReducible ((totJump f).coprod (totJump g)) (totJump (f.coprod g)) :=
  coprod_weihrauchReducible_iff.mpr
    ⟨weihrauchReducible_totJump_of_weihrauchReducible (weihrauchReducible_coprod_left f g),
     weihrauchReducible_totJump_of_weihrauchReducible (weihrauchReducible_coprod_right f g)⟩

/-- Corollary 3.16(1): `totJumpDegree a ⊔ totJumpDegree b ≤ totJumpDegree (a ⊔ b)`. -/
theorem totJumpDegree_sup_le (a b : WeihrauchDegree) :
    totJumpDegree a ⊔ totJumpDegree b ≤ totJumpDegree (a ⊔ b) :=
  sup_le (isJumpOperator_totJumpDegree.monotone le_sup_left)
    (isJumpOperator_totJumpDegree.monotone le_sup_right)

/-- Corollary 3.16(2) (`jump.tex:973-986`): strict join sub-distributivity holds iff `f` and `g`
are Weihrauch incomparable. -/
theorem weihrauchStrictLt_coprod_totJump_iff {X₁ Y₁ X₂ Y₂ : Type*}
    {f : Problem X₁ Y₁} {g : Problem X₂ Y₂} :
    WeihrauchStrictLt ((totJump f).coprod (totJump g)) (totJump (f.coprod g)) ↔
      ¬ WeihrauchReducible f g ∧ ¬ WeihrauchReducible g f := by
  rw [weihrauchStrictLt_iff, and_iff_right (weihrauchReducible_coprod_totJump_totJump_coprod f g)]
  refine ⟨fun hnot ↦ ⟨fun hfg ↦ hnot ?_, fun hgf ↦ hnot ?_⟩, fun ⟨hnfg, hngf⟩ hred ↦ ?_⟩
  · have hcop : WeihrauchReducible (f.coprod g) g :=
      coprod_weihrauchReducible_iff.mpr ⟨hfg, WeihrauchReducible.refl g⟩
    exact (weihrauchReducible_totJump_of_weihrauchReducible hcop).trans
      (weihrauchReducible_coprod_right (totJump f) (totJump g))
  · have hcop : WeihrauchReducible (f.coprod g) f :=
      coprod_weihrauchReducible_iff.mpr ⟨WeihrauchReducible.refl f, hgf⟩
    exact (weihrauchReducible_totJump_of_weihrauchReducible hcop).trans
      (weihrauchReducible_coprod_left (totJump f) (totJump g))
  · have heqv : WeihrauchEquiv (totJump (f.coprod g)) ((totJump f).coprod (totJump g)) :=
      ⟨hred, weihrauchReducible_coprod_totJump_totJump_coprod f g⟩
    have hji :=
      (isJoinIrreducibleProblem_iff.mp (isJoinIrreducibleProblem_totJump (f.coprod g))).2
    rcases hji (totJump f) (totJump g) heqv with hleft | hright
    · exact hngf (weihrauchReducible_of_weihrauchReducible_totJump
        ((weihrauchReducible_totJump_of_weihrauchReducible
          (weihrauchReducible_coprod_right f g)).trans hleft.1))
    · exact hnfg (weihrauchReducible_of_weihrauchReducible_totJump
        ((weihrauchReducible_totJump_of_weihrauchReducible
          (weihrauchReducible_coprod_left f g)).trans hright.1))

/-- Corollary 3.16(2) (degree form):
`totJumpDegree a ⊔ totJumpDegree b < totJumpDegree (a ⊔ b) ↔ ¬ a ≤ b ∧ ¬ b ≤ a`. -/
theorem totJumpDegree_sup_lt_iff {a b : WeihrauchDegree} :
    totJumpDegree a ⊔ totJumpDegree b < totJumpDegree (a ⊔ b) ↔ ¬ a ≤ b ∧ ¬ b ≤ a := by
  obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq a
  obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq b
  rw [← Problem.degree_coprod, totJumpDegree_degree, totJumpDegree_degree,
    totJumpDegree_degree, ← Problem.degree_coprod, Problem.degree_lt_degree_iff,
    Problem.degree_le_degree_iff, Problem.degree_le_degree_iff]
  exact weihrauchStrictLt_coprod_totJump_iff

/-- Corollary 3.16 (equality characterization):
`totJumpDegree (a ⊔ b) = totJumpDegree a ⊔ totJumpDegree b ↔ a ≤ b ∨ b ≤ a`. -/
theorem totJumpDegree_sup_eq_iff {a b : WeihrauchDegree} :
    totJumpDegree (a ⊔ b) = totJumpDegree a ⊔ totJumpDegree b ↔ a ≤ b ∨ b ≤ a := by
  have hle : totJumpDegree a ⊔ totJumpDegree b ≤ totJumpDegree (a ⊔ b) :=
    totJumpDegree_sup_le a b
  have hlt : totJumpDegree a ⊔ totJumpDegree b < totJumpDegree (a ⊔ b) ↔
      totJumpDegree (a ⊔ b) ≠ totJumpDegree a ⊔ totJumpDegree b :=
    ⟨fun h heq ↦ h.ne heq.symm, fun hne ↦ lt_of_le_of_ne hle hne.symm⟩
  rw [← not_iff_not, ← ne_eq, ← hlt, totJumpDegree_sup_lt_iff]
  exact not_or.symm

end JoinIrreducibilityAndSup

section MeetNonDistributivity

/-- Proposition 3.19(1) (`thm:tj-meet`, `jump.tex:1026-1033`): `totJump` is sub-distributive over
meets: $\mathsf{tJ}(f \sqcap g) \le_{\mathrm{W}} \mathsf{tJ}(f) \sqcap \mathsf{tJ}(g)$. -/
theorem weihrauchReducible_totJump_meet_meet_totJump {X₁ Y₁ X₂ Y₂ : Type*}
    (f : Problem X₁ Y₁) (g : Problem X₂ Y₂) :
    WeihrauchReducible (totJump (meet f g)) (meet (totJump f) (totJump g)) :=
  weihrauchReducible_meet_iff.mpr
    ⟨weihrauchReducible_totJump_of_weihrauchReducible (weihrauchReducible_meet_left f g),
     weihrauchReducible_totJump_of_weihrauchReducible (weihrauchReducible_meet_right f g)⟩

/-- Proposition 3.19(1): `totJumpDegree (a ⊓ b) ≤ totJumpDegree a ⊓ totJumpDegree b`. -/
theorem totJumpDegree_inf_le (a b : WeihrauchDegree) :
    totJumpDegree (a ⊓ b) ≤ totJumpDegree a ⊓ totJumpDegree b :=
  le_inf (isJumpOperator_totJumpDegree.monotone inf_le_left)
    (isJumpOperator_totJumpDegree.monotone inf_le_right)

private lemma turingReducible_of_isType2Computable_mem {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) {p q : ℕ → ℕ} (hq : q ∈ F p) :
    (q : ℕ →. ℕ) ≤ᵀ (p : ℕ →. ℕ) := by
  obtain ⟨φ, hcomp, hmono, rfl⟩ := isType2Computable_iff.mp hF
  have hall := hmono.mem_evalWordMachine_iff_exists_getElem?.mp hq
  have hp_in : ComputableIn {(p : ℕ →. ℕ)} p := RecursiveIn.oracle (p : ℕ →. ℕ) rfl
  have hp_snd : ComputableIn₂ {(p : ℕ →. ℕ)} (fun (_ : ℕ) (n : ℕ) ↦ p n) :=
    ComputableIn.comp hp_in ComputableIn.snd
  have hmap : ComputableIn₂ {(p : ℕ →. ℕ)} (fun (_ : ℕ) (n : ℕ) ↦ (List.range n).map p) :=
    ComputableIn₂.list_range_map hp_snd
  have hprefix : ComputableIn {(p : ℕ →. ℕ)} (prefixWord p) := by
    have heq : (fun n : ℕ ↦ (List.range n).map p) = prefixWord p := funext fun n ↦
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [← heq]
    have hmap' : ComputableIn {(p : ℕ →. ℕ)} fun xn : ℕ × ℕ ↦ (List.range xn.2).map p := hmap
    exact ComputableIn.comp (f := fun xn : ℕ × ℕ ↦ (List.range xn.2).map p) hmap'
      (ComputableIn.pair (ComputableIn.const 0) ComputableIn.id)
  have hφp : ComputableIn {(p : ℕ →. ℕ)} (fun n ↦ φ (prefixWord p n)) :=
    ComputableIn.comp hcomp.computableIn hprefix
  let check : ℕ → ℕ := fun kn ↦
    bif ((φ (prefixWord p kn.unpair.2))[kn.unpair.1]?).isSome then 0 else 1
  have hprim_step : Primrec fun wk : List ℕ × ℕ ↦ bif (wk.1[wk.2]?).isSome then 0 else 1 :=
    Primrec.cond (Primrec.option_isSome.comp Primrec.list_getElem?)
      (Primrec.const 0) (Primrec.const 1)
  have hcheck : ComputableIn {(p : ℕ →. ℕ)} check :=
    ComputableIn.comp hprim_step.computableIn
      (ComputableIn.pair
        (ComputableIn.comp hφp (ComputableIn.comp ComputableIn.snd ComputableIn.unpair))
        (ComputableIn.comp ComputableIn.fst ComputableIn.unpair))
  have hcheck_nat : Nat.RecursiveIn {(p : ℕ →. ℕ)} (fun kn ↦ Part.some (check kn)) :=
    RecursiveIn.iff_nat.mp hcheck.recursiveIn
  have hrfind : Nat.RecursiveIn {(p : ℕ →. ℕ)} fun k ↦
      Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> Part.some (check (Nat.pair k n)) :=
    Nat.RecursiveIn.rfind hcheck_nat
  have hex : ∀ k : ℕ, ∃ n : ℕ, ((φ (prefixWord p n))[k]?).isSome = true := fun k ↦
    let ⟨n, hn⟩ := hall k; ⟨n, by simp [hn]⟩
  let findN : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hfindN : ComputableIn {(p : ℕ →. ℕ)} findN := by
    refine RecursiveIn.iff_nat.mpr (hrfind.of_eq_tot fun k ↦ Nat.mem_rfind.mpr ?_)
    have hspec : ((φ (prefixWord p (findN k)))[k]?).isSome = true := Nat.find_spec (hex k)
    refine ⟨?_, fun {m} hm ↦ ?_⟩
    · dsimp only [check]; rw [Nat.unpair_pair, hspec]; simp
    · have hmin : ((φ (prefixWord p m))[k]?).isSome = false :=
        Bool.eq_false_iff.mpr (Nat.find_min (hex k) hm)
      dsimp only [check]; rw [Nat.unpair_pair, hmin]; simp
  have hget : ComputableIn {(p : ℕ →. ℕ)} fun k ↦ ((φ (prefixWord p (findN k)))[k]?).getD 0 :=
    ComputableIn.comp
      (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)).computableIn
      (ComputableIn.pair (ComputableIn.comp hφp hfindN) ComputableIn.id)
  refine hget.recursiveIn.of_eq fun k ↦ congrArg Part.some ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hex k))
  obtain ⟨n₀, hn₀⟩ := hall k
  have hb_eq : b = q k := Option.some.inj
    ((hmono.getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_left (findN k) n₀)) hb).symm.trans
      (hmono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right (findN k) n₀)) hn₀))
  rw [hb, Option.getD_some, hb_eq]

/-- The set of Baire-space streams Turing equivalent to the `i`-th Kleene–Post column
`TauCeti.KleenePost.limitSet.cantorColumn i`. -/
noncomputable def kleenePostStreamClass (i : ℕ) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | (x : ℕ →. ℕ) ≡ᵀ (TauCeti.KleenePost.limitSet.cantorColumn i).oracle}

/-- Restriction of `Problem.idBaire` to the `i`-th Kleene–Post Turing-degree equivalence class. -/
noncomputable def kleenePostId (i : ℕ) : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  restrictDom Problem.idBaire (kleenePostStreamClass i)

private lemma kleenePostStreamClass_nonempty (i : ℕ) :
    (kleenePostStreamClass i).Nonempty := by
  let A := TauCeti.KleenePost.limitSet.cantorColumn i
  refine ⟨A.indicator 1, ?_⟩
  have heq : ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) = A.oracle :=
    funext fun n ↦ (A.oracle_apply n).symm
  rw [kleenePostStreamClass, Set.mem_ofPred_eq, heq]

private lemma kleenePostStreamClass_pad {i : ℕ} {z : ℕ → ℕ} (d : ℕ)
    (hz : z ∈ kleenePostStreamClass i) :
    zerosPad d (prependTag 1 z) ∈ kleenePostStreamClass i := by
  have hz' : (z : ℕ →. ℕ) ≡ᵀ (TauCeti.KleenePost.limitSet.cantorColumn i).oracle := hz
  have hcomp_fwd : IsType2Computable
      (fun u : ℕ → ℕ ↦ Part.some (zerosPad d (prependTag 1 u))) :=
    isType2Computable_some_comp (isType2Computable_zerosPad d) (isType2Computable_prependTag 1)
  have hcomp_bwd : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some fun n ↦ u (d + 1 + n)) :=
    isType2Computable_precomp
      (Primrec.nat_add.to_comp.comp (Computable.const (d + 1)) Computable.id)
  have hle₁ : (zerosPad d (prependTag 1 z) : ℕ →. ℕ) ≤ᵀ (z : ℕ →. ℕ) :=
    turingReducible_of_isType2Computable_mem hcomp_fwd (Part.mem_some _)
  have hle₂ : (z : ℕ →. ℕ) ≤ᵀ (zerosPad d (prependTag 1 z) : ℕ →. ℕ) := by
    refine turingReducible_of_isType2Computable_mem hcomp_bwd ?_
    rw [Part.mem_some_iff]; ext n
    simp only [zerosPad_apply, show ¬ d + 1 + n < d by omega, ↓reduceIte,
      show d + 1 + n - d = n + 1 by omega, prependTag_succ]
  exact ⟨hle₁.trans hz'.1, hz'.2.trans hle₂⟩

private lemma not_computable_of_mem_kleenePostStreamClass {i : ℕ} {x : ℕ → ℕ}
    (hx : x ∈ kleenePostStreamClass i) : ¬ Computable x := by
  intro hcx
  have hx' : (x : ℕ →. ℕ) ≡ᵀ (TauCeti.KleenePost.limitSet.cantorColumn i).oracle := hx
  have hcomp_oracle : (TauCeti.KleenePost.limitSet.cantorColumn i).oracle ≤ᵀ
      (∅ : Set ℕ).oracle :=
    hx'.2.trans hcx.partrec.turingReducible
  exact TauCeti.KleenePost.not_computablePred_cantorColumn_limitSet i
    ((Set.turingReducible_empty_iff _).mp hcomp_oracle)

private lemma not_mem_kleenePostStreamClass_of_isType2Computable_mem {i j : ℕ} (hij : i ≠ j)
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F) {p q : ℕ → ℕ}
    (hp : p ∈ kleenePostStreamClass i) (hq : q ∈ F p) :
    q ∉ kleenePostStreamClass j := by
  intro hqj
  have hp' : (p : ℕ →. ℕ) ≡ᵀ (TauCeti.KleenePost.limitSet.cantorColumn i).oracle := hp
  have hq' : (q : ℕ →. ℕ) ≡ᵀ (TauCeti.KleenePost.limitSet.cantorColumn j).oracle := hqj
  have hred := (hq'.2.trans (turingReducible_of_isType2Computable_mem hF hq)).trans hp'.1
  have hkp := TuringDegree.not_kleenePost_le_kleenePost hij.symm
  rw [TuringDegree.kleenePost_def, TuringDegree.kleenePost_def,
    TuringDegree.ofSet_le_ofSet_iff] at hkp
  exact hkp hred

/-- Each `kleenePostId i` has nonempty domain. -/
theorem kleenePostId_dom_nonempty (i : ℕ) : (kleenePostId i).dom.Nonempty := by
  obtain ⟨x, hx⟩ := kleenePostStreamClass_nonempty i
  exact ⟨x, by simp [kleenePostId, hx]⟩

/-- Distinct indices yield Weihrauch-incomparable `kleenePostId` problems. -/
theorem not_weihrauchReducible_kleenePostId {i j : ℕ} (hij : i ≠ j) :
    ¬ WeihrauchReducible (kleenePostId i) (kleenePostId j) := by
  intro hred
  obtain ⟨Φ, hcΦ, hΦ⟩ := weihrauchReducible_restrictDom_idBaire_iff.mp hred
  obtain ⟨p, hp⟩ := kleenePostStreamClass_nonempty i
  obtain ⟨q, hq, hqj⟩ := hΦ p hp
  exact not_mem_kleenePostStreamClass_of_isType2Computable_mem hij hcΦ hp hq hqj

private lemma not_exists_isType2Computable_solver_totJump_restrictDom
    {Z : Set (ℕ → ℕ)} (hZ_ne : Z.Nonempty)
    (hZ_pad : ∀ ⦃z : ℕ → ℕ⦄ (d : ℕ), z ∈ Z → zerosPad d (prependTag 1 z) ∈ Z)
    {k : ℕ} {K : (ℕ → ℕ) →. (ℕ → ℕ)} (hcK : IsType2Computable K)
    (hK : ∀ z ∈ Z, ∃ t ∈ K (prependTag fractalIdxE (prependTag fractalIdxI (zerosPad k z))),
      t ∈ (totJump (restrictDom Problem.idBaire Z)).toMultifunction
        (prependTag fractalIdxE (prependTag fractalIdxI (zerosPad k z)))) :
    False := by
  obtain ⟨e_id, he_id⟩ := exists_evalType2_eq IsType2Computable.id
  have hc_shift : IsType2Computable (fun t : ℕ → ℕ ↦ Part.some (fun n ↦ t n + 1)) := by
    let req : List ℕ → ℕ → ℕ := fun _ m ↦ m + 1
    let out : List ℕ → ℕ → ℕ := fun w m ↦ w.getD m 0 + 1
    have hreq : Computable₂ req := (Primrec.succ.to_comp.comp Computable.snd).to₂
    have hout : Computable₂ out := (Primrec.succ.to_comp.comp
      ((Primrec.list_getD 0).to_comp.comp Computable.fst Computable.snd)).to₂
    refine IsType2Computable.of_req_out hreq hout (fun _ _ _ _ _ ↦ rfl) (fun u v m huv hm ↦ ?_)
      (fun t m ↦ ⟨m + 1, le_rfl, ?_⟩)
    · rcases huv with ⟨s, rfl⟩; dsimp only [req] at hm
      dsimp only [out]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hm]
    · dsimp only [out]; rw [getD_prefixWord t (Nat.lt_succ_self m)]
  have hc_pre : IsType2Computable (fun s : ℕ → ℕ ↦
      Part.some (prependTag e_id (prependTag (s 0) (fstStream (tailStream s))))) :=
    isType2Computable_some_comp (isType2Computable_prependTag e_id)
      (isType2Computable_prependTag_coord0 isType2Computable_fst_tail)
  have hc_body : IsType2Computable (fun s : ℕ → ℕ ↦
      (K (fractalForward k (prependTag e_id (prependTag (s 0) (fstStream (tailStream s)))))).bind
        fun t ↦ Part.some (fun n ↦ t n + 1)) :=
    hc_shift.comp (isType2Computable_comp_some K hcK
      (isType2Computable_some_comp (isType2Computable_fractalForward k) hc_pre))
  obtain ⟨j₀, hj₀⟩ := exists_fixed_point_evalType2
    (F := fun j xr ↦ (K (fractalForward k (prependTag e_id (prependTag j (fstStream xr))))).bind
      fun t ↦ Part.some (fun n ↦ t n + 1))
    ⟨_, hc_body, fun j xr ↦ by simp⟩
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  let d := Nat.pair (fractalPadN e_id k) (fractalPadM j₀) - k
  let y₀ := zerosPad d (prependTag 1 z₀)
  have hy₀ : y₀ ∈ Z := hZ_pad d hz₀
  have hfwd_eq : fractalForward k (prependTag e_id (prependTag j₀ z₀)) =
      prependTag fractalIdxE (prependTag fractalIdxI (zerosPad k y₀)) := by
    have hk_lt : k < Nat.pair (fractalPadN e_id k) (fractalPadM j₀) :=
      (fractalPadN_spec e_id k).1.trans_le (Nat.left_le_pair _ _)
    dsimp only [fractalForward, y₀, d]
    simp only [prependTag_zero, prependTag_succ, tailStream_prependTag]
    rw [← zerosPad_add k (Nat.pair (fractalPadN e_id k) (fractalPadM j₀) - k),
      Nat.add_sub_of_le hk_lt.le]
  obtain ⟨t, htK, ht_jump⟩ := hK y₀ hy₀
  rw [← hfwd_eq, totJump_toMultifunction_fractalForward] at ht_jump
  have heval_j₀ : evalType2 j₀ (pairStream z₀ z₀) = Part.some (fun n ↦ t n + 1) := by
    have hfix := congrFun hj₀ (pairStream z₀ z₀)
    rw [hfix, fstStream_pairStream, hfwd_eq, Part.eq_some_iff.mpr htK, Part.bind_some]
  have hvalid : totJumpValid (restrictDom Problem.idBaire Z) e_id j₀ z₀ := by
    refine totJumpValid_iff.mpr ⟨⟨z₀, by simp [he_id], ?_⟩, fun r hr q hq ↦ ?_⟩
    · rw [Problem.dom_eq, toBaire_toMultifunction_dom, Problem.mem_realizerDom_iff]
      exact ⟨z₀, by simp, ⟨z₀, mem_restrictDom_toMultifunction_iff.mpr ⟨hz₀, by simp⟩⟩⟩
    · have hrz : r = z₀ := by simpa [he_id] using hr
      have hqr : q = r := (by simpa using hq :
        ((restrictDom Problem.idBaire Z).toMultifunction r).Nonempty ∧ r ∈ Z ∧ q = r).2.2
      rw [hqr, hrz, heval_j₀]
      exact trivial
  rw [totJump_toMultifunction_of_totJumpValid hvalid] at ht_jump
  obtain ⟨r, hr, q, hq, ht_out⟩ := ht_jump
  have hrz : r = z₀ := by simpa [he_id] using hr
  have hqr : q = r := (by simpa using hq :
    ((restrictDom Problem.idBaire Z).toMultifunction r).Nonempty ∧ r ∈ Z ∧ q = r).2.2
  rw [hqr, hrz, heval_j₀, Part.mem_some_iff] at ht_out
  have h0 := congrFun ht_out 0
  omega

/-- Proposition 3.19(2) witness (`thm:tj-meet`, `jump.tex:1035-1065`): using two
Turing-incomparable Kleene–Post classes `kleenePostId 0` and `kleenePostId 1`,
$\mathsf{tJ}(f \sqcap g) <_{\mathrm{W}} \mathsf{tJ}(f) \sqcap \mathsf{tJ}(g)$. -/
theorem weihrauchStrictLt_totJump_meet_witness :
    WeihrauchStrictLt
      (totJump (meet (kleenePostId 0) (kleenePostId 1)))
      (meet (totJump (kleenePostId 0)) (totJump (kleenePostId 1))) := by
  let f := kleenePostId 0
  let g := kleenePostId 1
  refine ⟨weihrauchReducible_totJump_meet_meet_totJump f g, fun hred ↦ ?_⟩
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  let evalDiag : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦
    (Φ (pairStream x x)).bind fun hp ↦ evalType2 (hp 0) (tailStream (tailStream hp))
  have hc_evalHp : IsType2Computable
      (fun hp : ℕ → ℕ ↦ evalType2 (hp 0) (tailStream (tailStream hp))) := by
    simpa only [prependTag_zero, tailStream_prependTag] using
      isType2Computable_comp_some (fun x ↦ evalType2 (x 0) (tailStream x))
        isType2Computable_evalType2_tail
        (isType2Computable_prependTag_coord0 isType2Computable_tail2)
  have hc_evalDiag : IsType2Computable evalDiag :=
    hc_evalHp.comp (isType2Computable_comp_some Φ hcΦ
      (isType2Computable_some_pair IsType2Computable.id IsType2Computable.id))
  let E₀ : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦ (evalDiag x).bind fun r ↦ Part.some (fstStream r)
  let E₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦ (evalDiag x).bind fun r ↦ Part.some (sndStream r)
  have hcE₀ : IsType2Computable E₀ := isType2Computable_fstStream.comp hc_evalDiag
  have hcE₁ : IsType2Computable E₁ := isType2Computable_sndStream.comp hc_evalDiag
  have hdiag_mem : ∀ {x hp : ℕ → ℕ}, hp ∈ Φ (pairStream x x) →
      totJumpValid (meet f g) (hp 0) (hp 1) (tailStream (tailStream hp)) →
      ∃ r : ℕ → ℕ, fstStream r ∈ E₀ x ∧ sndStream r ∈ E₁ x ∧
        fstStream r ∈ kleenePostStreamClass 0 ∧ sndStream r ∈ kleenePostStreamClass 1 := by
    intro x hp hhp hval
    obtain ⟨⟨r, hr, hr_dom⟩, -⟩ := totJumpValid_iff.mp hval
    rw [Problem.dom_eq, toBaire_toMultifunction_dom, Problem.mem_realizerDom_iff] at hr_dom
    obtain ⟨⟨x₁, x₂⟩, hrx, hx_dom⟩ := hr_dom
    rw [Problem.dom_eq, meet_toMultifunction_dom, Set.mem_prod] at hx_dom
    obtain ⟨hx₁_dom, hx₂_dom⟩ := hx_dom
    rw [Representation.isName_iff_mem, meet_ρX] at hrx
    obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hrx
    rw [← fstStream_eq_evenSubseq] at h1; rw [← sndStream_eq_oddSubseq] at h2
    have hx₁_eq : x₁ = fstStream r := by simpa [f, kleenePostId] using h1
    have hx₂_eq : x₂ = sndStream r := by simpa [g, kleenePostId] using h2
    have hrD : r ∈ evalDiag x := Part.mem_bind_iff.mpr ⟨hp, hhp, hr⟩
    refine ⟨r, Part.mem_bind_iff.mpr ⟨r, hrD, Part.mem_some _⟩,
      Part.mem_bind_iff.mpr ⟨r, hrD, Part.mem_some _⟩, ?_, ?_⟩
    · simpa [f, kleenePostId, hx₁_eq] using hx₁_dom
    · simpa [g, kleenePostId, hx₂_eq] using hx₂_dom
  have hmeet_ne : ∀ u : ℕ → ℕ, ((meet (totJump f) (totJump g)).toMultifunction (u, u)).Nonempty :=
    fun u ↦ by
      rw [← Multifunction.mem_dom_iff, meet_toMultifunction_dom, Problem.dom_eq, Problem.dom_eq,
        totJump_toMultifunction_dom f, totJump_toMultifunction_dom g]
      trivial
  let x₀ : ℕ → ℕ := fun _ ↦ 0
  let u₀ : ℕ → ℕ := prependTag fractalIdxE (prependTag fractalIdxI x₀)
  have hu₀_comp : Computable u₀ :=
    computable_prependTag fractalIdxE (computable_prependTag fractalIdxI (Computable.const 0))
  obtain ⟨hp₀, hhp₀, hp₀', hhp₀', -, hΨ₀⟩ := hpt (by
    simp [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq] :
      (u₀, u₀) ∈ (meet (totJump f) (totJump g)).ρX (pairStream u₀ u₀)) (hmeet_ne u₀)
  have hpeq₀ : hp₀' = hp₀ := by simpa using hhp₀'
  rw [hpeq₀] at hΨ₀
  have hnot₀ : ¬ totJumpValid (meet f g) (hp₀ 0) (hp₀ 1) (tailStream (tailStream hp₀)) :=
    fun hv ↦ let ⟨_, hE₀, _, h0, _⟩ := hdiag_mem hhp₀ hv
      not_computable_of_mem_kleenePostStreamClass h0 (hcE₀.computable_of_mem hu₀_comp hE₀)
  have hx₀_mem : x₀ ∈ (totJump (meet f g)).toMultifunction hp₀ := by
    rw [mem_totJump_toMultifunction_iff]; exact fun hv ↦ (hnot₀ hv).elim
  obtain ⟨q₀, hq₀, s₀, hs₀, _⟩ := hΨ₀ (r := x₀) (v := x₀) (by simp) hx₀_mem
  obtain ⟨m, hm⟩ := hcΨ.isType2Continuous.exists_cylinder_eq_of_mem hq₀ 1
  let tagPad : (ℕ → ℕ) → (ℕ → ℕ) := fun z ↦
    prependTag fractalIdxE (prependTag fractalIdxI (zerosPad m z))
  have hc_tagPad : IsType2Computable (fun z ↦ Part.some (tagPad z)) := by
    change IsType2Computable
      (fun z ↦ Part.some (prependTag fractalIdxE (prependTag fractalIdxI (zerosPad m z))))
    exact isType2Computable_some_comp (isType2Computable_prependTag fractalIdxE)
      (isType2Computable_some_comp (isType2Computable_prependTag fractalIdxI)
        (isType2Computable_zerosPad m))
  have hcyl_pad : ∀ z : ℕ → ℕ,
      pairStream (pairStream (tagPad z) (tagPad z)) x₀ ∈
        PiNat.cylinder (pairStream (pairStream u₀ u₀) x₀) m := fun z ↦ by
    refine PiNat.mem_cylinder_iff.mpr fun j hj ↦ ?_
    have htag : ∀ i < m, tagPad z i = u₀ i := fun i hi ↦ by
      rcases i with _ | _ | d
      · simp [tagPad, u₀]
      · simp [tagPad, u₀]
      · simp [tagPad, u₀, x₀, show d < m by omega]
    cases hj_b : j.bodd <;> simp only [pairStream_apply, hj_b, Bool.cond_true, Bool.cond_false]
    cases hjd : j.div2.bodd
    · exact htag _ (by simp [Nat.div2_val]; omega)
    · exact htag _ (by simp [Nat.div2_val]; omega)
  rw [meet_ρY] at hs₀
  rcases Representation.mem_sum_iff.mp hs₀ with ⟨hq₀_0, _, _, _⟩ | ⟨hq₀_1, _, _, _⟩
  · let K₀ : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
      (Ψ (pairStream (pairStream v v) x₀)).bind fun q ↦ Part.some (tailStream q)
    have hcK₀ : IsType2Computable K₀ :=
      isType2Computable_tailStream.comp (isType2Computable_comp_some Ψ hcΨ
        (isType2Computable_some_pair
          (isType2Computable_some_pair IsType2Computable.id IsType2Computable.id)
          (IsType2Computable.const (Computable.const 0))))
    refine not_exists_isType2Computable_solver_totJump_restrictDom
      (Z := kleenePostStreamClass 0) (k := m)
      (kleenePostStreamClass_nonempty 0) (fun _ d hz ↦ kleenePostStreamClass_pad d hz)
      hcK₀ fun z hz ↦ ?_
    obtain ⟨hp, hhp, hp', hhp', -, hΨ⟩ := hpt (by
      simp [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq] :
        (tagPad z, tagPad z) ∈ (meet (totJump f) (totJump g)).ρX
          (pairStream (tagPad z) (tagPad z))) (hmeet_ne (tagPad z))
    have hpeq : hp' = hp := by simpa using hhp'
    rw [hpeq] at hΨ
    have hnot : ¬ totJumpValid (meet f g) (hp 0) (hp 1) (tailStream (tailStream hp)) :=
      fun hv ↦ let ⟨_, _, hE₁, _, h1⟩ := hdiag_mem hhp hv
        not_mem_kleenePostStreamClass_of_isType2Computable_mem (by decide : (0 : ℕ) ≠ 1)
          (isType2Computable_comp_some E₁ hcE₁ hc_tagPad) hz hE₁ h1
    have hx_mem : x₀ ∈ (totJump (meet f g)).toMultifunction hp := by
      rw [mem_totJump_toMultifunction_iff]; exact fun hv ↦ (hnot hv).elim
    obtain ⟨q, hq, s, hsq, hs_mem⟩ := hΨ (r := x₀) (v := x₀) (by simp) hx_mem
    have hq0 : q 0 = 0 := (hm _ (hcyl_pad z) q hq 0 Nat.zero_lt_one).trans hq₀_0
    rcases (by simpa [← tailStream_eq_tailSeq] using hsq :
        (q 0 = 0 ∧ s = Sum.inl (tailStream q)) ∨ (q 0 = 1 ∧ s = Sum.inr (tailStream q))) with
      ⟨_, rfl⟩ | ⟨hq1, _⟩
    · rw [mem_meet_toMultifunction_iff] at hs_mem
      obtain ⟨-, -, ⟨y, hyf, heqy⟩ | ⟨_, _, heqy⟩⟩ := hs_mem
      · have hty : tailStream q = y := Sum.inl.inj heqy
        refine ⟨tailStream q, Part.mem_bind_iff.mpr ⟨q, hq, Part.mem_some _⟩, ?_⟩
        rw [hty]; exact hyf
      · cases heqy
    · omega
  · let K₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun v ↦
      (Ψ (pairStream (pairStream v v) x₀)).bind fun q ↦ Part.some (tailStream q)
    have hcK₁ : IsType2Computable K₁ :=
      isType2Computable_tailStream.comp (isType2Computable_comp_some Ψ hcΨ
        (isType2Computable_some_pair
          (isType2Computable_some_pair IsType2Computable.id IsType2Computable.id)
          (IsType2Computable.const (Computable.const 0))))
    refine not_exists_isType2Computable_solver_totJump_restrictDom
      (Z := kleenePostStreamClass 1) (k := m)
      (kleenePostStreamClass_nonempty 1) (fun _ d hz ↦ kleenePostStreamClass_pad d hz)
      hcK₁ fun z hz ↦ ?_
    obtain ⟨hp, hhp, hp', hhp', -, hΨ⟩ := hpt (by
      simp [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq] :
        (tagPad z, tagPad z) ∈ (meet (totJump f) (totJump g)).ρX
          (pairStream (tagPad z) (tagPad z))) (hmeet_ne (tagPad z))
    have hpeq : hp' = hp := by simpa using hhp'
    rw [hpeq] at hΨ
    have hnot : ¬ totJumpValid (meet f g) (hp 0) (hp 1) (tailStream (tailStream hp)) :=
      fun hv ↦ let ⟨_, hE₀, _, h0, _⟩ := hdiag_mem hhp hv
        not_mem_kleenePostStreamClass_of_isType2Computable_mem (by decide : (1 : ℕ) ≠ 0)
          (isType2Computable_comp_some E₀ hcE₀ hc_tagPad) hz hE₀ h0
    have hx_mem : x₀ ∈ (totJump (meet f g)).toMultifunction hp := by
      rw [mem_totJump_toMultifunction_iff]; exact fun hv ↦ (hnot hv).elim
    obtain ⟨q, hq, s, hsq, hs_mem⟩ := hΨ (r := x₀) (v := x₀) (by simp) hx_mem
    have hq1 : q 0 = 1 := (hm _ (hcyl_pad z) q hq 0 Nat.zero_lt_one).trans hq₀_1
    rcases (by simpa [← tailStream_eq_tailSeq] using hsq :
        (q 0 = 0 ∧ s = Sum.inl (tailStream q)) ∨ (q 0 = 1 ∧ s = Sum.inr (tailStream q))) with
      ⟨hq0, _⟩ | ⟨_, rfl⟩
    · omega
    · rw [mem_meet_toMultifunction_iff] at hs_mem
      obtain ⟨-, -, ⟨_, _, heqy⟩ | ⟨y, hyf, heqy⟩⟩ := hs_mem
      · cases heqy
      · have hty : tailStream q = y := Sum.inr.inj heqy
        refine ⟨tailStream q, Part.mem_bind_iff.mpr ⟨q, hq, Part.mem_some _⟩, ?_⟩
        rw [hty]; exact hyf

/-- Proposition 3.19(2): there exist problems `f, g` such that
$\mathsf{tJ}(f \sqcap g) <_{\mathrm{W}} \mathsf{tJ}(f) \sqcap \mathsf{tJ}(g)$. -/
theorem exists_weihrauchStrictLt_totJump_meet :
    ∃ f g : Problem (ℕ → ℕ) (ℕ → ℕ),
      WeihrauchStrictLt (totJump (meet f g)) (meet (totJump f) (totJump g)) :=
  ⟨kleenePostId 0, kleenePostId 1, weihrauchStrictLt_totJump_meet_witness⟩

/-- Proposition 3.19(2) (degree form): there exist Weihrauch degrees `a, b` with
`totJumpDegree (a ⊓ b) < totJumpDegree a ⊓ totJumpDegree b`. -/
theorem exists_lt_totJumpDegree_inf :
    ∃ a b : WeihrauchDegree, totJumpDegree (a ⊓ b) < totJumpDegree a ⊓ totJumpDegree b := by
  refine ⟨(kleenePostId 0).degree, (kleenePostId 1).degree, ?_⟩
  rw [← degree_meet, totJumpDegree_degree, totJumpDegree_degree, totJumpDegree_degree,
    ← degree_meet, Problem.degree_lt_degree_iff]
  exact weihrauchStrictLt_totJump_meet_witness

end MeetNonDistributivity

end Papers.arxiv_2402_13163
