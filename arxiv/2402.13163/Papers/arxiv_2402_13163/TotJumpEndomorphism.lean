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

public import Papers.arxiv_2402_13163.TotJump

/-!
# Endomorphism, Non-Cylinder, and Bottom-Degree Theorems for the Totalizing Jump

This module establishes the order-embedding / endomorphism property of the totalizing jump
$\mathsf{tJ}$ (`weihrauchReducible_of_weihrauchReducible_totJump`,
`totJumpDegreeOrderEmbedding`, Theorem 3.7), proves that $\mathsf{tJ}(f)$ is never a cylinder
(Corollary to Proposition 3.8), and proves $\mathsf{tJ}(\emptyset) \equiv_{\mathrm{W}}
\mathrm{id}_{\mathbb{N}^\mathbb{N}}$ (Theorem 4.1) under standard Lean axioms for Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`).

## Main declarations

- `Papers.arxiv_2402_13163.weihrauchReducible_of_weihrauchReducible_totJump`,
  `Papers.arxiv_2402_13163.weihrauchReducible_totJump_iff`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_iff`,
  `Papers.arxiv_2402_13163.totJumpDegreeOrderEmbedding`,
  `Papers.arxiv_2402_13163.totJumpDegreeOrderEmbedding_apply`,
  `Papers.arxiv_2402_13163.totJumpDegree_injective`.
- `Papers.arxiv_2402_13163.not_isCylinder_totJump`.
- `Papers.arxiv_2402_13163.totJump_emptyProblem_toMultifunction`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_emptyProblem`,
  `Papers.arxiv_2402_13163.totJumpDegree_bot`,
  `Papers.arxiv_2402_13163.weihrauchReducible_totJump_idBaire_iff`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 3 (`\label{sec:tot-jump}`, lines 600–673): Theorem 3.7
    (`\thlabel{thm:jump_endomorphism}`) and Corollary to Proposition 3.8.
  - Section 4, Theorem 4.1 (`\thlabel{thm:J(0)=id}`, lines 1270–1279):
    $\mathsf{tJ}(\emptyset) \equiv_{\mathrm{W}} \mathrm{id}_{\mathbb{N}^\mathbb{N}}$.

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

private lemma isType2Computable_comp_some_bind_pair {f : (ℕ → ℕ) → (ℕ → ℕ)}
    {G H : (ℕ → ℕ) →. (ℕ → ℕ)} (hH : IsType2Computable H)
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).bind fun y ↦ H (pairStream (f p) y)) := by
  have heq : (fun p ↦ ((Part.some (f p)).bind fun x ↦ (G p).map fun y ↦ pairStream x y).bind H) =
      fun p ↦ (G p).bind fun y ↦ H (pairStream (f p) y) := by
    funext p; refine Part.ext fun z ↦ ?_
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, h1, hz⟩ := Part.mem_bind_iff.mp h
      obtain ⟨x, hx, h2⟩ := Part.mem_bind_iff.mp h1
      obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).mp h2
      rw [Part.mem_some_iff] at hx; subst hx
      exact Part.mem_bind_iff.mpr ⟨a, ha, hz⟩
    · obtain ⟨a, ha, hz⟩ := Part.mem_bind_iff.mp h
      exact Part.mem_bind_iff.mpr ⟨pairStream (f p) a,
        Part.mem_bind_iff.mpr ⟨f p, Part.mem_some _, (Part.mem_map_iff _).mpr ⟨a, ha, rfl⟩⟩, hz⟩
  exact heq ▸ hH.comp (hf.pair hG)

private lemma isType2Computable_tag2 (e i : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (prependTag e (prependTag i p))) :=
  isType2Computable_some_comp (isType2Computable_prependTag e) (isType2Computable_prependTag i)

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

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

private lemma filterMap_range_prefix_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) :
    (List.range L₁).filterMap g₁ <+: (List.range L₂).filterMap g₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  exact List.prefix_append _ _

private lemma head?_filterMap_range_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) {b : β}
    (hb : ((List.range L₁).filterMap g₁).head? = some b) :
    ((List.range L₂).filterMap g₂).head? = some b := by
  rcases filterMap_range_prefix_of_le hL hg with ⟨zs, hzs⟩
  rw [← hzs]; cases hxs : (List.range L₁).filterMap g₁ with
  | nil => simp [hxs] at hb
  | cons a xs' => simpa [hxs] using hb

private lemma prefixWord_succ_cons (p : ℕ → ℕ) (n : ℕ) :
    prefixWord p (n + 1) = p 0 :: prefixWord (tailStream p) n := by
  simp only [prefixWord_def, List.ofFn_succ, Fin.val_zero, Fin.val_succ, tailStream_apply]

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

end Helpers

section JumpEndomorphism

private def headCheck (ψ e_id i : ℕ) (w_p : List ℕ) (n : ℕ) : Option ℕ :=
  let w_z := Denumerable.ofNat (List ℕ) n.unpair.2
  let x := e_id :: i :: w_p
  (wordMachineType2 ψ ((List.range n.unpair.1).flatMap fun j ↦ [x.getD j 0, w_z.getD j 0]))[0]?

private def headSearch (ψ e_id i : ℕ) (w_p : List ℕ) : Option ℕ :=
  ((List.range w_p.length).filterMap (headCheck ψ e_id i w_p)).head?

private lemma primrec_headCheck (ψ e_id : ℕ) :
    Primrec fun q : (ℕ × List ℕ) × ℕ ↦ headCheck ψ e_id q.1.1 q.1.2 q.2 := by
  have hwz : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ Denumerable.ofNat (List ℕ) q.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hx : Primrec fun q : (ℕ × List ℕ) × ℕ ↦ e_id :: q.1.1 :: q.1.2 :=
    Primrec.list_cons.comp (Primrec.const e_id)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  have hstep : Primrec₂ fun (q : (ℕ × List ℕ) × ℕ) (j : ℕ) ↦
      [(e_id :: q.1.1 :: q.1.2).getD j 0, (Denumerable.ofNat (List ℕ) q.2.unpair.2).getD j 0] :=
    (Primrec.list_cons.comp ((Primrec.list_getD 0).comp (hx.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.list_cons.comp ((Primrec.list_getD 0).comp (hwz.comp Primrec.fst) Primrec.snd).to₂
        (Primrec.const []))).to₂
  have hwm : Primrec fun q : (ℕ × List ℕ) × ℕ ↦
      wordMachineType2 ψ ((List.range q.2.unpair.1).flatMap fun j ↦
        [(e_id :: q.1.1 :: q.1.2).getD j 0,
          (Denumerable.ofNat (List ℕ) q.2.unpair.2).getD j 0]) :=
    primrec_wordMachineType2.comp (Primrec.const ψ)
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp (Primrec.unpair.comp
        Primrec.snd))) hstep)
  exact Primrec.list_getElem?.comp hwm (Primrec.const 0)

private lemma headCheck_congr_prefix {ψ e_id i : ℕ} {u v : List ℕ} (huv : u <+: v)
    {n : ℕ} (hn : n < u.length) : headCheck ψ e_id i u n = headCheck ψ e_id i v n := by
  rcases huv with ⟨t, rfl⟩; dsimp only [headCheck]
  congr 2; refine List.flatMap_congr fun j hj ↦ ?_
  rw [List.mem_range] at hj
  have hkn := Nat.unpair_left_le n
  have hj_len : j < (e_id :: i :: u).length := by simp; omega
  simp only [List.getD_eq_getElem?_getD,
    show e_id :: i :: (u ++ t) = (e_id :: i :: u) ++ t from rfl,
    List.getElem?_append_left hj_len]

private lemma inList_eq_prefixWord (x z : ℕ → ℕ) (k : ℕ) (w_x w_z : List ℕ)
    (hx : ∀ j < k, w_x.getD j 0 = x j) (hz : ∀ j < k, w_z.getD j 0 = z j) :
    ((List.range k).flatMap fun j ↦ [w_x.getD j 0, w_z.getD j 0]) =
      prefixWord (pairStream x z) (2 * k) := by
  induction k with
  | zero => simp [prefixWord_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)),
      hx k (Nat.lt_succ_self k), hz k (Nat.lt_succ_self k),
      show 2 * (k + 1) = 2 * k + 1 + 1 from by omega, prefixWord_succ, prefixWord_succ,
      List.append_assoc, List.singleton_append]
    simp [pairStream_two_mul, pairStream_two_mul_add_one]

private lemma headSearch_mono {ψ e_id i : ℕ} {u v : List ℕ} (huv : u <+: v) {m : ℕ}
    (hm : headSearch ψ e_id i u = some m) : headSearch ψ e_id i v = some m :=
  head?_filterMap_range_of_le huv.length_le (fun _ hn ↦ headCheck_congr_prefix huv hn) hm

private lemma headCheck_sound_stream {ψ e_id i : ℕ} {p : ℕ → ℕ} {M n m : ℕ}
    (hn : n < M) (hm : headCheck ψ e_id i (prefixWord p M) n = some m) :
    ∃ z : ℕ → ℕ, (wordMachineType2 ψ (prefixWord (pairStream
      (prependTag e_id (prependTag i p)) z) (2 * n.unpair.1)))[0]? = some m := by
  dsimp only [headCheck] at hm
  refine ⟨fun j ↦ (Denumerable.ofNat (List ℕ) n.unpair.2).getD j 0, ?_⟩
  have hin : ((List.range n.unpair.1).flatMap fun j ↦
        [(e_id :: i :: prefixWord p M).getD j 0,
          (Denumerable.ofNat (List ℕ) n.unpair.2).getD j 0]) =
      prefixWord (pairStream (prependTag e_id (prependTag i p))
        (fun j ↦ (Denumerable.ofNat (List ℕ) n.unpair.2).getD j 0)) (2 * n.unpair.1) := by
    refine inList_eq_prefixWord _ _ n.unpair.1 _ _ (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    have hk := (Nat.unpair_left_le n).trans hn.le
    rcases j with _ | _ | r
    · simp
    · simp
    · simpa [List.getD_eq_getElem?_getD] using getD_prefixWord p (by omega : r < M) 0
  rwa [hin] at hm

private lemma headSearch_prefixWord_converges {ψ e_id i : ℕ} {p z y : ℕ → ℕ}
    (hy : y ∈ evalType2 ψ (pairStream (prependTag e_id (prependTag i p)) z)) :
    ∃ M m : ℕ, headSearch ψ e_id i (prefixWord p M) = some m := by
  obtain ⟨k, hk⟩ := mem_evalType2_iff_exists_getElem?.mp hy 0
  have hk2 := (isPrefixMonotone_wordMachineType2 ψ).getElem?_eq_some
    (prefixWord_isPrefix_iff.mpr (by omega : k ≤ 2 * k)) hk
  let w_z := prefixWord z k
  let n₀ := Nat.pair k (Encodable.encode w_z)
  let M := n₀ + 1
  have hcheck : headCheck ψ e_id i (prefixWord p M) n₀ = some (y 0) := by
    have hin : ((List.range k).flatMap fun j ↦
        [(e_id :: i :: prefixWord p M).getD j 0, w_z.getD j 0]) =
        prefixWord (pairStream (prependTag e_id (prependTag i p)) z) (2 * k) := by
      refine inList_eq_prefixWord _ _ k _ _ (fun j hj ↦ ?_) (fun j hj ↦ getD_prefixWord z hj 0)
      rcases j with _ | _ | r
      · simp
      · simp
      · have hkm : k ≤ n₀ := Nat.left_le_pair k _
        simpa [List.getD_eq_getElem?_getD] using getD_prefixWord p (by omega : r < M) 0
    simp only [headCheck, n₀, Nat.unpair_pair, Denumerable.ofNat_encode]
    rwa [hin]
  have hmem : y 0 ∈ (List.range (prefixWord p M).length).filterMap
      (headCheck ψ e_id i (prefixWord p M)) :=
    List.mem_filterMap.mpr ⟨n₀, List.mem_range.mpr (by rw [length_prefixWord]; omega), hcheck⟩
  rcases hxs : (List.range (prefixWord p M).length).filterMap
      (headCheck ψ e_id i (prefixWord p M))
    with _ | ⟨m, _⟩
  · rw [hxs] at hmem; cases hmem
  · exact ⟨M, m, by dsimp only [headSearch]; rw [hxs]; rfl⟩

private lemma headSearch_sound {ψ e_id i : ℕ} {p : ℕ → ℕ} {M m : ℕ}
    (hm : headSearch ψ e_id i (prefixWord p M) = some m) :
    ∃ n < M, ∃ z : ℕ → ℕ, (wordMachineType2 ψ (prefixWord (pairStream
      (prependTag e_id (prependTag i p)) z) (2 * n.unpair.1)))[0]? = some m := by
  obtain ⟨n, hn_mem, hcheck⟩ := List.mem_filterMap.mp (List.mem_of_head? hm)
  rw [length_prefixWord, List.mem_range] at hn_mem
  obtain ⟨z, hz⟩ := headCheck_sound_stream hn_mem hcheck
  exact ⟨n, hn_mem, z, hz⟩

private lemma headSearch_eq_of_eq {ψ e_id i : ℕ} {p : ℕ → ℕ} {M₁ M₂ m₁ m₂ : ℕ}
    (h₁ : headSearch ψ e_id i (prefixWord p M₁) = some m₁)
    (h₂ : headSearch ψ e_id i (prefixWord p M₂) = some m₂) : m₁ = m₂ := by
  have hm₁ := headSearch_mono (prefixWord_isPrefix_iff.mpr (le_max_left M₁ M₂)) h₁
  have hm₂ := headSearch_mono (prefixWord_isPrefix_iff.mpr (le_max_right M₁ M₂)) h₂
  exact Option.some.inj (hm₁.symm.trans hm₂)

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

private noncomputable def headSearchShiftOp (ψ e_id : ℕ) (isAdd : Bool) :
    (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦
  ⟨∃ M m : ℕ, headSearch ψ e_id (x 0) (prefixWord (fstStream (tailStream x)) M) = some m,
    fun h k ↦ if k = 0 then
        if isAdd then sndStream (tailStream x) 0 + h.choose_spec.choose + 1
        else sndStream (tailStream x) 0 - (h.choose_spec.choose + 1)
      else sndStream (tailStream x) k⟩

private lemma mem_headSearchShiftOp_iff {ψ e_id : ℕ} {isAdd : Bool} {x y : ℕ → ℕ} :
    y ∈ headSearchShiftOp ψ e_id isAdd x ↔
      ∃ M m : ℕ, headSearch ψ e_id (x 0) (prefixWord (fstStream (tailStream x)) M) = some m ∧
        (y 0 = if isAdd then sndStream (tailStream x) 0 + m + 1
          else sndStream (tailStream x) 0 - (m + 1)) ∧
        ∀ k, k ≠ 0 → y k = sndStream (tailStream x) k := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨hdom, hfun⟩ := Part.mem_mk_iff.mp hy
    refine ⟨hdom.choose, hdom.choose_spec.choose, hdom.choose_spec.choose_spec, ?_, fun k hk ↦ ?_⟩
    · simpa using (congrFun hfun 0).symm
    · simpa [hk] using (congrFun hfun k).symm
  · rintro ⟨M, m, hm, hy0, hyk⟩
    have hdom : (headSearchShiftOp ψ e_id isAdd x).Dom := ⟨M, m, hm⟩
    have hm_eq := headSearch_eq_of_eq hdom.choose_spec.choose_spec hm
    refine Part.mem_mk_iff.mpr ⟨hdom, funext fun k ↦ ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp [hm_eq, hy0]
    · simp [hk0, hyk k hk0]

private lemma dom_headSearchShiftOp_iff {ψ e_id : ℕ} {isAdd : Bool} {x : ℕ → ℕ} :
    (headSearchShiftOp ψ e_id isAdd x).Dom ↔
      ∃ M m : ℕ, headSearch ψ e_id (x 0) (prefixWord (fstStream (tailStream x)) M) = some m :=
  Iff.rfl

private lemma isType2Computable_headSearchShift (ψ e_id : ℕ) (isAdd : Bool) :
    IsType2Computable (headSearchShiftOp ψ e_id isAdd) := by
  let adj : ℕ → ℕ → ℕ := fun q0 m ↦ if isAdd then q0 + m + 1 else q0 - (m + 1)
  let evens : List ℕ → List ℕ := fun w ↦ (List.range (w.length / 2)).filterMap fun j ↦ w[2 * j]?
  let odds : List ℕ → List ℕ := fun w ↦
    (List.range (w.length / 2)).filterMap fun j ↦ w[2 * j + 1]?
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    w.head?.bind fun i ↦ (headSearch ψ e_id i (evens w.tail)).bind fun m ↦
      if k = 0 then (odds w.tail)[0]?.map fun q0 ↦ adj q0 m else (odds w.tail)[k]?
  have hstep_comp : Computable₂ step := by
    have hlen2 : Primrec fun w : List ℕ ↦ List.range (w.length / 2) :=
      Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
    have h_ev : Primrec evens := Primrec.listFilterMap hlen2
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
    have h_od : Primrec odds := Primrec.listFilterMap hlen2
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂
    have hsr : Primrec fun iw : ℕ × List ℕ ↦ headSearch ψ e_id iw.1 iw.2 :=
      Primrec.list_head?.comp (Primrec.listFilterMap
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
        (primrec_headCheck ψ e_id))
    let hwq : (List ℕ × ℕ) × ℕ → List ℕ := fun q ↦ odds q.1.1.tail
    have hodq : Primrec hwq := h_od.comp (Primrec.list_tail.comp (Primrec.fst.comp Primrec.fst))
    have hsq : Primrec fun q : (List ℕ × ℕ) × ℕ ↦ headSearch ψ e_id q.2 (evens q.1.1.tail) :=
      hsr.comp (Primrec.snd.pair
        (h_ev.comp (Primrec.list_tail.comp (Primrec.fst.comp Primrec.fst))))
    have hadj : Primrec₂ adj := by
      cases isAdd
      · exact (Primrec.nat_sub.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).to₂
      · exact (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂
    have hbind : Primrec₂ fun (q : (List ℕ × ℕ) × ℕ) (m : ℕ) ↦
        if q.1.2 = 0 then (hwq q)[0]?.map fun q0 ↦ adj q0 m else (hwq q)[q.1.2]? :=
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const 0))
        (Primrec.option_map
          (Primrec.list_getElem?.comp (hodq.comp Primrec.fst) (Primrec.const 0))
          (hadj.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
        (Primrec.list_getElem?.comp (hodq.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂
    exact (Primrec.option_bind (Primrec.list_head?.comp Primrec.fst)
      (Primrec.option_bind hsq hbind).to₂).to_comp.to₂
  have hcons : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]; intro u v huv k b hb
    rcases u with _ | ⟨i, u'⟩
    · simp [step] at hb
    · obtain ⟨t, rfl⟩ := huv
      rw [show (i :: u') ++ t = i :: (u' ++ t) from rfl]
      simp only [step, List.head?_cons, List.tail_cons, Option.bind_some] at hb ⊢
      have hev : evens u' <+: evens (u' ++ t) :=
        filterMap_range_prefix_of_le (Nat.div_le_div_right (by simp)) fun j hj ↦ by
          have h2j : 2 * j < u'.length := by omega
          simp [List.getElem?_append_left h2j]
      have hod : odds u' <+: odds (u' ++ t) :=
        filterMap_range_prefix_of_le (Nat.div_le_div_right (by simp)) fun j hj ↦ by
          have h2j : 2 * j + 1 < u'.length := by omega
          simp [List.getElem?_append_left h2j]
      obtain ⟨m, hm_s, hm_k⟩ := Option.bind_eq_some_iff.mp hb
      rw [headSearch_mono hev hm_s, Option.bind_some]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte] at hm_k ⊢
        obtain ⟨q0, hq0, rfl⟩ := Option.map_eq_some_iff.mp hm_k
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq0
        have hq0' := List.prefix_iff_getElem?.mp hod 0 hlt
        rw [heq] at hq0'
        exact Option.map_eq_some_iff.mpr ⟨q0, hq0', rfl⟩
      · simp only [hk0, ↓reduceIte] at hm_k ⊢
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hm_k
        have hk' := List.prefix_iff_getElem?.mp hod k hlt
        rwa [heq] at hk'
  refine IsType2Computable.of_step hstep_comp hcons fun x t ↦ ?_
  have hev_pw : ∀ m : ℕ, evens (prefixWord (tailStream x) m) =
      prefixWord (fstStream (tailStream x)) (m / 2) := fun m ↦ by
    simpa [evens, length_prefixWord, fstStream_def] using
      filterMap_pairSub_prefixWord (tailStream x) 0 (by omega) m
  have hod_pw : ∀ m : ℕ, odds (prefixWord (tailStream x) m) =
      prefixWord (sndStream (tailStream x)) (m / 2) := fun m ↦ by
    simpa [odds, length_prefixWord, sndStream_def] using
      filterMap_pairSub_prefixWord (tailStream x) 1 (by omega) m
  refine ⟨?_, ?_⟩
  · rintro ⟨hdom, rfl⟩ k
    have hdom' : ∃ M m : ℕ, headSearch ψ e_id (x 0)
        (prefixWord (fstStream (tailStream x)) M) = some m := hdom
    obtain ⟨M, m, hm⟩ := hdom'
    have hm_eq : m = hdom.choose_spec.choose :=
      headSearch_eq_of_eq hm hdom.choose_spec.choose_spec
    let N := max M (k + 1)
    refine ⟨2 * N + 1, ?_⟩
    rw [prefixWord_succ_cons]
    simp only [step, List.head?_cons, List.tail_cons, Option.bind_some, hev_pw, hod_pw]
    rw [show (2 * N) / 2 = N from by omega,
      headSearch_mono (prefixWord_isPrefix_iff.mpr (le_max_left M (k + 1))) hm,
      Option.bind_some, hm_eq]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 < (prefixWord (sndStream (tailStream x)) N).length := by simp [N]
      simp [headSearchShiftOp, adj, List.getElem?_eq_getElem h0]
    · have hk' : k < (prefixWord (sndStream (tailStream x)) N).length := by simp [N]
      simp [headSearchShiftOp, hk0, List.getElem?_eq_getElem hk']
  · intro hall
    obtain ⟨n₀, hn₀⟩ := hall 0
    cases n₀ with
    | zero => simp [step, prefixWord_zero] at hn₀
    | succ m₀ =>
      rw [prefixWord_succ_cons] at hn₀
      simp only [step, List.head?_cons, List.tail_cons, Option.bind_some, hev_pw, hod_pw] at hn₀
      obtain ⟨m, hm, _⟩ := Option.bind_eq_some_iff.mp hn₀
      have hdom : (headSearchShiftOp ψ e_id isAdd x).Dom := ⟨m₀ / 2, m, hm⟩
      refine ⟨hdom, funext fun k ↦ ?_⟩
      obtain ⟨n, hn⟩ := hall k
      cases n with
      | zero => simp [step, prefixWord_zero] at hn
      | succ m₁ =>
        rw [prefixWord_succ_cons] at hn
        simp only [step, List.head?_cons, List.tail_cons, Option.bind_some, hev_pw, hod_pw] at hn
        obtain ⟨m', hm', hk⟩ := Option.bind_eq_some_iff.mp hn
        have hm'_eq : m' = hdom.choose_spec.choose :=
          headSearch_eq_of_eq hm' hdom.choose_spec.choose_spec
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte] at hk
          obtain ⟨q0, hq0, hqt⟩ := Option.map_eq_some_iff.mp hk
          obtain ⟨_, hq0_eq⟩ := List.getElem?_eq_some_iff.mp hq0
          rw [getElem_prefixWord] at hq0_eq
          simp only [headSearchShiftOp, ↓reduceIte]
          rw [← hm'_eq, hq0_eq]; exact hqt
        · simp only [hk0, ↓reduceIte] at hk
          obtain ⟨_, hkt⟩ := List.getElem?_eq_some_iff.mp hk
          rw [getElem_prefixWord] at hkt
          simp only [headSearchShiftOp, hk0, ↓reduceIte]
          exact hkt

/-- Theorem 3.7 (`thm:jump_endomorphism`, `jump.tex:600-633`): if
$\mathsf{tJ}(f) \le_{\mathrm{W}} \mathsf{tJ}(g)$, then $f \le_{\mathrm{W}} g$. -/
theorem weihrauchReducible_of_weihrauchReducible_totJump {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V}
    (hred : WeihrauchReducible (totJump f) (totJump g)) :
    WeihrauchReducible f g := by
  rw [← weihrauchReducible_toBaire_left, ← weihrauchReducible_toBaire_right]
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := (weihrauchReducible_baire_iff
    (totJump_ρX f) (totJump_ρY f) (totJump_ρX g) (totJump_ρY g)).mp hred
  obtain ⟨e_id, he_id⟩ := exists_evalType2_eq IsType2Computable.id
  obtain ⟨ψ, hψ⟩ := exists_evalType2_eq hcΨ
  let F := headSearchShiftOp ψ e_id true
  let U := headSearchShiftOp ψ e_id false
  obtain ⟨i, hi⟩ := exists_fixed_point_evalType2 (F := fun j pq ↦ F (prependTag j pq))
    ⟨fun s ↦ F (prependTag (s 0) (tailStream s)),
      isType2Computable_comp_some F (isType2Computable_headSearchShift ψ e_id true)
        (isType2Computable_prependTag_coord 0 isType2Computable_tailStream),
      fun j pq ↦ by simp⟩
  have hi_eval : ∀ pq, evalType2 i pq = F (prependTag i pq) := fun pq ↦ congrFun hi pq
  let H₀ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦
    (Φ (prependTag e_id (prependTag i p))).bind fun abt ↦
      evalType2 (abt 0) (tailStream (tailStream abt))
  let R₀ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦
    ((Φ (prependTag e_id (prependTag i (fstStream pr)))).bind fun abt ↦
      evalType2 (abt 1) (pairStream (tailStream (tailStream abt)) (sndStream pr))).bind fun r ↦
        Ψ (pairStream (prependTag e_id (prependTag i (fstStream pr))) r)
  let K₀ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pr ↦
    (R₀ pr).bind fun y ↦ (Part.some (prependTag i (pairStream (fstStream pr) y))).bind U
  have hcH₀ : IsType2Computable H₀ :=
    (isType2Computable_evalType2_coord 0 isType2Computable_tail2).comp
      (isType2Computable_comp_some Φ hcΦ (isType2Computable_tag2 e_id i))
  have hcR₀ : IsType2Computable R₀ := by
    have h_abt1 := isType2Computable_evalType2_coord 2 (isType2Computable_some_pair
      (isType2Computable_some_comp isType2Computable_tail2 isType2Computable_fstStream)
      isType2Computable_sndStream)
    have htag_fst : IsType2Computable (fun pr : ℕ → ℕ ↦
        Part.some (prependTag e_id (prependTag i (fstStream pr)))) :=
      isType2Computable_some_comp (g := fun p ↦ prependTag e_id (prependTag i p))
        (isType2Computable_tag2 e_id i) isType2Computable_fstStream
    have h_r : IsType2Computable (fun pr : ℕ → ℕ ↦
        (Φ (prependTag e_id (prependTag i (fstStream pr)))).bind fun abt ↦
          evalType2 (abt 1) (pairStream (tailStream (tailStream abt)) (sndStream pr))) := by
      have hc := isType2Computable_bind_comp_pair_some h_abt1
        (isType2Computable_comp_some Φ hcΦ htag_fst) isType2Computable_sndStream
      have heq : (fun pr : ℕ → ℕ ↦ (Φ (prependTag e_id (prependTag i (fstStream pr)))).bind
            fun abt ↦ evalType2 (pairStream abt (sndStream pr) 2)
              (pairStream (tailStream (tailStream (fstStream (pairStream abt (sndStream pr)))))
                (sndStream (pairStream abt (sndStream pr))))) =
          fun pr ↦ (Φ (prependTag e_id (prependTag i (fstStream pr)))).bind fun abt ↦
            evalType2 (abt 1) (pairStream (tailStream (tailStream abt)) (sndStream pr)) := by
        funext pr; ext z
        simp only [Part.mem_bind_iff, fstStream_pairStream, sndStream_pairStream]
        have h2 : ∀ abt : ℕ → ℕ, pairStream abt (sndStream pr) 2 = abt 1 := fun abt ↦
          pairStream_two_mul abt (sndStream pr) 1
        simp only [h2]
      exact heq ▸ hc
    exact isType2Computable_comp_some_bind_pair hcΨ htag_fst h_r
  have hcK₀ : IsType2Computable K₀ :=
    isType2Computable_comp_some_bind_pair
      ((isType2Computable_headSearchShift ψ e_id false).comp (isType2Computable_prependTag i))
      isType2Computable_fstStream hcR₀
  refine (weihrauchReducible_baire_iff (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)
      (Problem.toBaire_ρX g) (Problem.toBaire_ρY g)).mpr ⟨H₀, K₀, hcH₀, hcK₀, fun p hp ↦ ?_⟩
  obtain ⟨abt, habt, -, hΨ⟩ := hpt (prependTag e_id (prependTag i p)) (by simp)
  have hr₀_ne : ((totJump g).toMultifunction abt).Nonempty := by
    rw [← Multifunction.mem_dom_iff, totJump_toMultifunction_dom]; trivial
  obtain ⟨r₀, hr₀⟩ := hr₀_ne
  obtain ⟨y₀, hy₀, -⟩ := hΨ r₀ hr₀
  rw [← hψ] at hy₀
  obtain ⟨M₀, m₀, hm₀⟩ := headSearch_prefixWord_converges hy₀
  have hvalid_f : totJumpValid f e_id i p :=
    totJumpValid_iff.mpr ⟨⟨p, by simp [he_id], hp⟩, fun r hr q _ ↦ by
      rw [he_id, PFun.id_apply, Part.mem_some_iff] at hr; subst hr
      rw [hi_eval, dom_headSearchShiftOp_iff]; exact ⟨M₀, m₀, by simpa using hm₀⟩⟩
  have hab_eq : prependTag (abt 0) (prependTag (abt 1) (tailStream (tailStream abt))) = abt := by
    ext (_ | _ | n) <;> simp
  have hval_g : totJumpValid g (abt 0) (abt 1) (tailStream (tailStream abt)) := by
    by_contra hnot
    have h_univ : (totJump g).toMultifunction abt = Set.univ :=
      hab_eq ▸ totJump_toMultifunction_of_not_totJumpValid hnot
    obtain ⟨n, hn, z, hz_wm⟩ := headSearch_sound hm₀
    obtain ⟨y, hy_ψ, hy_f⟩ := hΨ z (h_univ.symm ▸ Set.mem_univ z)
    rw [← hψ] at hy_ψ
    obtain ⟨k, hk⟩ := mem_evalType2_iff_exists_getElem?.mp hy_ψ 0
    have hy0_eq : y 0 = m₀ := by
      have hm1 := (isPrefixMonotone_wordMachineType2 ψ).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_left (2 * n.unpair.1) k)) hz_wm
      have hm2 := (isPrefixMonotone_wordMachineType2 ψ).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_right (2 * n.unpair.1) k)) hk
      exact Option.some.inj (hm2.symm.trans hm1)
    rw [totJump_toMultifunction_of_totJumpValid hvalid_f] at hy_f
    obtain ⟨r, hr, q, _, hy_F⟩ := hy_f
    have hr_eq : r = p := by simpa [he_id] using hr
    subst hr_eq
    rw [hi_eval] at hy_F
    obtain ⟨M', m', hm', hy0, -⟩ := mem_headSearchShiftOp_iff.mp hy_F
    simp only [prependTag_zero, tailStream_prependTag, fstStream_pairStream, sndStream_pairStream,
      ↓reduceIte] at hm' hy0
    have hm_eq := headSearch_eq_of_eq hm' hm₀
    omega
  have hval_g' := hval_g
  obtain ⟨⟨s, hs, hs_dom⟩, hg_dom⟩ := totJumpValid_iff.mp hval_g
  refine ⟨s, Part.mem_bind_iff.mpr ⟨abt, habt, hs⟩, hs_dom, fun q hq ↦ ?_⟩
  obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp (hg_dom s hs q hq)
  have hr_jump : r ∈ (totJump g).toMultifunction abt := by
    rw [← hab_eq, totJump_toMultifunction_of_totJumpValid hval_g']; exact ⟨s, hs, q, hq, hr⟩
  obtain ⟨y, hy_ψ, hy_f⟩ := hΨ r hr_jump
  have hy_R : y ∈ R₀ (pairStream p q) :=
    Part.mem_bind_iff.mpr ⟨r, Part.mem_bind_iff.mpr ⟨abt, by simpa using habt, by simpa using hr⟩,
      by simpa using hy_ψ⟩
  rw [totJump_toMultifunction_of_totJumpValid hvalid_f] at hy_f
  obtain ⟨r', hr', q', hq', hy_F⟩ := hy_f
  have hr'_eq : r' = p := by simpa [he_id] using hr'
  subst hr'_eq
  rw [hi_eval] at hy_F
  obtain ⟨M', m', hm', hy0, hyk⟩ := mem_headSearchShiftOp_iff.mp hy_F
  simp only [prependTag_zero, tailStream_prependTag, fstStream_pairStream, sndStream_pairStream,
    ↓reduceIte] at hm' hy0 hyk
  have hy_mem_U : q' ∈ U (prependTag i (pairStream r' y)) := by
    refine mem_headSearchShiftOp_iff.mpr ⟨M', m', by simpa using hm', ?_, fun k hk ↦ by
      simp [hyk k hk]⟩
    simp only [tailStream_prependTag, sndStream_pairStream, Bool.false_eq_true, ↓reduceIte]
    omega
  exact ⟨q', Part.mem_bind_iff.mpr ⟨y, hy_R, Part.mem_bind_iff.mpr
    ⟨_, Part.mem_some _, by simpa using hy_mem_U⟩⟩, hq'⟩

/-- Theorem 3.7: $\mathsf{tJ}(f) \le_{\mathrm{W}} \mathsf{tJ}(g) \iff f \le_{\mathrm{W}} g$. -/
@[grind =] theorem weihrauchReducible_totJump_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchReducible (totJump f) (totJump g) ↔ WeihrauchReducible f g :=
  ⟨weihrauchReducible_of_weihrauchReducible_totJump,
    weihrauchReducible_totJump_of_weihrauchReducible⟩

/-- Theorem 3.7: $\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{tJ}(g) \iff f \equiv_{\mathrm{W}} g$.
-/
theorem weihrauchEquiv_totJump_iff {X Y U V : Type*}
    {f : Problem X Y} {g : Problem U V} :
    WeihrauchEquiv (totJump f) (totJump g) ↔ WeihrauchEquiv f g :=
  ⟨fun h ↦ ⟨weihrauchReducible_of_weihrauchReducible_totJump h.1,
      weihrauchReducible_of_weihrauchReducible_totJump h.2⟩,
    weihrauchEquiv_totJump_of_weihrauchEquiv⟩

/-- Theorem 3.7: `totJumpDegree` as an `OrderEmbedding WeihrauchDegree WeihrauchDegree`. -/
def totJumpDegreeOrderEmbedding : WeihrauchDegree ↪o WeihrauchDegree where
  toFun := totJumpDegree
  inj' a b hab := by
    obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq a
    obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq b
    rw [totJumpDegree_degree, totJumpDegree_degree, Problem.degree_eq_degree_iff,
      weihrauchEquiv_totJump_iff, ← Problem.degree_eq_degree_iff] at hab
    exact hab
  map_rel_iff' {a b} := by
    obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq a
    obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq b
    change totJumpDegree f.degree ≤ totJumpDegree g.degree ↔ f.degree ≤ g.degree
    rw [totJumpDegree_degree, totJumpDegree_degree, Problem.degree_le_degree_iff,
      Problem.degree_le_degree_iff, weihrauchReducible_totJump_iff]

/-- Applying `totJumpDegreeOrderEmbedding` evaluates `totJumpDegree`. -/
@[simp, grind =] theorem totJumpDegreeOrderEmbedding_apply (d : WeihrauchDegree) :
    totJumpDegreeOrderEmbedding d = totJumpDegree d := by rfl

/-- Theorem 3.7: `totJumpDegree` is injective on `WeihrauchDegree`. -/
theorem totJumpDegree_injective : Function.Injective totJumpDegree :=
  totJumpDegreeOrderEmbedding.injective

end JumpEndomorphism

section NonCylinderAndBot

/-- Corollary to Proposition 3.8 (`jump.tex:671-673`): `totJump f` is never a cylinder. -/
theorem not_isCylinder_totJump {X Y : Type*} (f : Problem X Y) : ¬ IsCylinder (totJump f) := by
  let h := totJumpPartial f
  have hlt : WeihrauchStrictLt h (totalize h) := by
    rw [← totJump_eq_totalize_totJumpPartial]
    refine ⟨(weihrauchEquiv_totJumpPartial f).1.trans (weihrauchReducible_self_totJump f),
      fun hred ↦ not_weihrauchReducible_totJump_self f
        (hred.trans (weihrauchEquiv_totJumpPartial f).1)⟩
  rw [totJump_eq_totalize_totJumpPartial]
  exact not_isCylinder_totalize_of_weihrauchStrictLt
    (totJumpPartial_ρX f) (totJumpPartial_ρY f) hlt

/-- Every stream is a valid output of `totJump emptyProblem` on every input. -/
@[simp, grind =] theorem totJump_emptyProblem_toMultifunction (x : ℕ → ℕ) :
    (totJump emptyProblem).toMultifunction x = Set.univ := by
  ext t; simp only [mem_totJump_toMultifunction_iff, Set.mem_univ, iff_true, totJumpValid_iff]
  rintro ⟨⟨r, -, q, hq⟩, -⟩; simp at hq

/-- Theorem 4.1 (`thm:J(0)=id`, `jump.tex:1270-1279`): $\mathsf{tJ}(\emptyset) \equiv_{\mathrm{W}}
\mathrm{id}_{\mathbb{N}^\mathbb{N}}$. -/
theorem weihrauchEquiv_totJump_emptyProblem :
    WeihrauchEquiv (totJump emptyProblem) Problem.idBaire :=
  ⟨(weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
      Problem.idBaire_ρX Problem.idBaire_ρY).mpr
    ⟨PFun.id (ℕ → ℕ), fun pq ↦ Part.some (sndStream pq),
      IsType2Computable.id, isType2Computable_sndStream,
      fun x _ ↦ ⟨x, Part.mem_some x, by simp, fun q _ ↦ ⟨q, by simp, by simp⟩⟩⟩,
    weihrauchReducible_idBaire_totJump emptyProblem⟩

/-- Theorem 4.1: `totJumpDegree ⊥ = Problem.idBaire.degree`. -/
@[simp, grind =] theorem totJumpDegree_bot :
    totJumpDegree (⊥ : WeihrauchDegree) = Problem.idBaire.degree := by
  rw [← emptyProblem_degree, totJumpDegree_degree, Problem.degree_eq_degree_iff]
  exact weihrauchEquiv_totJump_emptyProblem

/-- Theorem 4.1: `totJump f ≤_W Problem.idBaire` if and only if `f.dom = ∅`. -/
@[grind =] theorem weihrauchReducible_totJump_idBaire_iff {X Y : Type*}
    {f : Problem X Y} :
    WeihrauchReducible (totJump f) Problem.idBaire ↔ f.dom = ∅ := by
  refine ⟨fun h ↦ ?_, fun hdom ↦ ?_⟩
  · have hfe : WeihrauchReducible f emptyProblem :=
      weihrauchReducible_of_weihrauchReducible_totJump
        (h.trans weihrauchEquiv_totJump_emptyProblem.2)
    exact weihrauchReducible_emptyProblem_iff.mp hfe
  · have hfe : WeihrauchEquiv f emptyProblem :=
      ⟨weihrauchReducible_emptyProblem_iff.mpr hdom, weihrauchReducible_emptyProblem f⟩
    exact (weihrauchEquiv_totJump_of_weihrauchEquiv hfe).1.trans
      weihrauchEquiv_totJump_emptyProblem.1

end NonCylinderAndBot

end Papers.arxiv_2402_13163
