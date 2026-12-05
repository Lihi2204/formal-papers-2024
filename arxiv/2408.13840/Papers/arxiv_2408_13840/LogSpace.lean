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
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import Papers.arxiv_2408_13840.LogSpaceNav

/-!
# Logarithmic-Space Tractability Lemma (`lem:easy`)

Formalizes Lemma `lem:easy` (`main.tex:287-293`) of `arXiv:2408.13840`: if no positive
equality-free sentence breaks `∧` on `B` and no positive equality-free sentence breaks `∨` on `B`,
then `MC(B) ∈ L`.

The proof combines the semantic quantifier-pushdown theorem (`models_applyPrefix_iff_canonicalEval`)
and finite atomic-signature truth table (`atomTruthTable`) from `LogSpaceTable.lean` and
`LogSpaceMachine.lean` with a
complete correctness and `O(log |w|)`-register-bound verification of the zero-stack pointer-free
`QueryMachine` (`logMachine`) over `encPEFSentence v`.

## Main results

* `Papers.arxiv_2408_13840.mem_L_MC_of_not_breaksAnd_not_breaksOr`:
  Lemma `lem:easy` (`main.tex:287-293`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM

section LogSpaceProof


private theorem reaches_cons {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {w : List Bool} {s₁ s₂ s₃ : LogState v}
    (h1 : RegsBounded (logMaxArity v) w.length s₁.2)
    (hstep : (logMachine v B).step w s₁ = s₂)
    (hrest : Reaches v B w s₂ s₃) :
    Reaches v B w s₁ s₃ := by
  obtain ⟨T, hT, hTb⟩ := hrest
  exact (Reaches.step h1 hstep (hTb 0 (Nat.zero_le T))).trans ⟨T, hT, hTb⟩

private theorem Reaches.trans_step {L : Language.{0, 0}} {v : Vocabulary L} {B : Type*}
    [L.Structure B] {w : List Bool} {s₀ s₁ s₂ : LogState v}
    (h01 : Reaches v B w s₀ s₁)
    (hstep : (logMachine v B).step w s₁ = s₂)
    (h2 : RegsBounded (logMaxArity v) w.length s₂.2) :
    Reaches v B w s₀ s₂ := by
  obtain ⟨T, hT, hTb⟩ := h01
  exact Reaches.trans ⟨T, hT, hTb⟩ (Reaches.step (hT ▸ hTb T le_rfl) hstep h2)

/-- Main DFS reachability theorem: for every subformula `ψ` at context `ctx` with closed prefix
`(applyPrefix ctx.qPrefix ψ).Closed`, starting at `(.dfsDown0, ...)` at `cur = tokOff ts k`
reaches `(.dfsUp, ...)` at the SAME `cur` with `val = canonicalEval B ctx.qPrefix ψ`! -/
private theorem reaches_dfs {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [Nonempty B]
    [L.Structure B] :
    ∀ (ψ : PEFFormula L) (ctx : TreeCtx L),
      (applyPrefix ctx.qPrefix ψ).Closed →
      let ts := (ctx.plug ψ).tokens v
      let k := (ctx.preTokens v).length
      ∀ (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
        (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
        (p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ),
        RegsBounded (logMaxArity v) (encList encPEFToken ts).length
          (mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos) →
        ∃ (ret' : LogRet) (b0' b1' bk' ck' : Bool) (ri' : Fin (v.count + 1))
          (pw' : Fin (v.count + 2)) (ai' : Fin (logMaxArity v + 1))
          (bks' : Fin (logMaxArity v) → Bool)
          (p' q' need' best' argPos' cmpA' cmpB' : ℕ) (bindPos' : List ℕ),
          RegsBounded (logMaxArity v) (encList encPEFToken ts).length
            (mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') ∧
          Reaches v B (encList encPEFToken ts)
            ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
              mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
            ((.dfsUp, ret', canonicalEval B ctx.qPrefix ψ, b0', b1', bk', ck', ri', pw', ai', bks'),
              mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') := by
  intro ψ
  induction ψ with
  | rel r args =>
    intro ctx hcl ts k ret val b0 b1 bk ck ri pw ai bks p q need best argPos cmpA cmpB bindPos hb
    set w := encList encPEFToken ts
    set idx : Fin v.count := ⟨v.index ⟨_, r⟩, v.index_lt ⟨_, r⟩⟩
    have hsym : v.symbol idx = ⟨_, r⟩ := v.symbol.apply_symm_apply ⟨_, r⟩
    have hts_eq := ctx.tokens_plug v (.rel r args)
    have hk_lt : k < ts.length := by
      simp only [ts, hts_eq, PEFFormula.tokens_rel, List.length_append, List.length_cons]; omega
    have htok_k : ts[k]'hk_lt = (.rel, idx.1, List.ofFn args) := by
      simp [ts, k, hts_eq, idx]
    have hkb := read_kind_bits hk_lt
    change w[tokOff ts k + 3]? = some _ ∧ w[tokOff ts k + 7]? = some _ ∧
      w[tokOff ts k + 11]? = some _ at hkb
    simp only [htok_k, kindBits_rel, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hbd15 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) p (tokOff ts k + 15) need best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, (by
         have hle : tokOff ts k ≤ w.length := tokOff_le_len ts k
         rw [rQ_mkRegs]; omega), hb.2.2.2⟩
    have sDown : Reaches v B w
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
        ((.relIdxMark, ret, val, false, false, bk, ck, ⟨0, Nat.zero_lt_succ _⟩,
            ⟨min 1 (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
          mkRegs (tokOff ts k) p (tokOff ts k + 15) need best argPos cmpA cmpB bindPos) := by
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown0, hkb.1]; simp) ?_
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown1, hkb.2.1]; simp) ?_
      exact Reaches.step hb (by rw [logMachine_step_dfsDown2]; simp) hbd15
    obtain ⟨pw1, hrelIdx⟩ := reaches_relIdx v B hk_lt htok_k ret val false false bk ck ai bks
      (tokOff ts k) p need best argPos cmpA cmpB bindPos hbd15
    -- Cast `args` to `args' : Fin (v.symbol idx).1 → ℕ` using `hsym`
    have hcast : ∀ (s : Σ a, L.Relations a) (hs : v.symbol idx = s)
        (args' : Fin s.1 → ℕ)
        (hts' : ts = (ctx.plug (.rel s.2 args')).tokens v)
        (hcl' : (applyPrefix ctx.qPrefix (.rel s.2 args')).Closed),
        ∃ (ret' : LogRet) (b0' b1' bk' ck' : Bool) (ai' : Fin (logMaxArity v + 1))
          (bks' : Fin (logMaxArity v) → Bool)
          (p' q' need' best' argPos' cmpA' cmpB' : ℕ) (bindPos' : List ℕ),
          RegsBounded (logMaxArity v) w.length
            (mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') ∧
          Reaches v B w
            ((.argInit, ret, val, false, false, bk, ck, ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw1,
                ⟨0, Nat.zero_lt_succ _⟩, fun _ => false),
              mkRegs (tokOff ts k) p (argOff ts k 0) need best (argOff ts k 0) cmpA cmpB
                (List.replicate (logMaxArity v) 0))
            ((.dfsUp, ret', canonicalEval B ctx.qPrefix (.rel s.2 args'), b0', b1', bk', ck',
                ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw1, ai', bks'),
              mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') := by
      intro s hs
      cases hs
      intro args' hts' hcl'
      have hbound : ∀ i : Fin (v.symbol idx).1,
          ctx.qPrefix.any (fun p => decide (p.2 = args' i)) = true := fun i => by
        by_contra hf
        have hfalse := Bool.eq_false_iff.mpr hf
        have hfv_ap : ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (z : ℕ),
            z ∈ φ.freeVars → qs.any (fun p => decide (p.2 = z)) = false →
            z ∈ (applyPrefix qs φ).freeVars := by
          intro qs
          induction qs with
          | nil => intro φ z hz _; exact hz
          | cons q qs ihQ =>
            intro φ z hz hany
            simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hany
            rcases q with ⟨qk, y⟩
            cases qk <;> simp [Ne.symm hany.1, ihQ φ z hz hany.2]
        have hmem : args' i ∈ (applyPrefix ctx.qPrefix (.rel (v.symbol idx).2 args')).freeVars :=
          hfv_ap ctx.qPrefix (.rel (v.symbol idx).2 args') (args' i)
            (by simp) hfalse
        rw [hcl'] at hmem; simp at hmem
      obtain ⟨hqLen, hqPw, hqGet, _⟩ := ctx.qPrefix_eq_anc v (.rel (v.symbol idx).2 args')
      have hargLoop : ∀ (rem i : ℕ) (hrem : i + rem = (v.symbol idx).1),
          ∀ (retc : LogRet) (b0c b1c bkc ckc : Bool) (bksC : Fin (logMaxArity v) → Bool)
            (pc needc bestc cmpAc cmpBc : ℕ) (bindPosC : List ℕ),
            (∀ (j : Fin (v.symbol idx).1), j.1 < i →
              bksC ⟨j.1, lt_of_lt_of_le j.2 (arity_le_logMaxArity v idx)⟩ =
                lastBindKind ctx.qPrefix (args' j) ∧
              ∃ hlt : lastBindPos ctx.qPrefix (args' j) < (ctx.qIndices v).length,
                bindPosC.getD j.1 0 =
                  tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' j)]'hlt)) →
            RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) pc (argOff ts k i) needc bestc (argOff ts k i) cmpAc cmpBc
                bindPosC) →
            ∃ (ret' : LogRet) (b0' b1' bk' ck' : Bool) (ai' : Fin (logMaxArity v + 1))
              (bks' : Fin (logMaxArity v) → Bool)
              (p' q' need' best' argPos' cmpA' cmpB' : ℕ) (bindPos' : List ℕ),
              RegsBounded (logMaxArity v) w.length
                (mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') ∧
              Reaches v B w
                ((.argInit, retc, val, b0c, b1c, bkc, ckc, ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw1,
                    ⟨i, Nat.lt_succ_of_le (by have := arity_le_logMaxArity v idx; omega)⟩, bksC),
                  mkRegs (tokOff ts k) pc (argOff ts k i) needc bestc (argOff ts k i) cmpAc cmpBc
                    bindPosC)
                ((.dfsUp, ret', canonicalEval B ctx.qPrefix (.rel (v.symbol idx).2 args'),
                    b0', b1', bk', ck', ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw1, ai', bks'),
                  mkRegs (tokOff ts k) p' q' need' best' argPos' cmpA' cmpB' bindPos') := by
        intro rem
        induction rem with
        | zero =>
          intro i hi retc b0c b1c bkc ckc bksC pc needc bestc cmpAc cmpBc bindPosC hinv hbi
          have hieq : i = (v.symbol idx).1 := by omega
          have hsigEq : extractAtomSig v ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ bksC bindPosC =
              some (atomSigOf v ctx.qPrefix idx args') := by
            rw [extractAtomSig_of_lt v idx.2]
            congr 1
            refine eq_atomSigOf v (fun j => ?_) (fun j₁ j₂ => ?_)
            · by_cases hj : j.1 < (v.symbol idx).1
              · simp only [hj, ↓reduceIte, ↓reduceDIte]
                exact (hinv ⟨j.1, hj⟩ (by omega)).1
              · simp [hj]
            · by_cases hj₁ : j₁.1 < (v.symbol idx).1
              · by_cases hj₂ : j₂.1 < (v.symbol idx).1
                · simp only [hj₁, hj₂, ↓reduceIte, ↓reduceDIte]
                  obtain ⟨_, hlt₁, hg₁⟩ := hinv ⟨j₁.1, hj₁⟩ (by omega)
                  obtain ⟨_, hlt₂, hg₂⟩ := hinv ⟨j₂.1, hj₂⟩ (by omega)
                  rw [hg₁, hg₂]
                  set p₁ := lastBindPos ctx.qPrefix (args' ⟨j₁.1, hj₁⟩)
                  set p₂ := lastBindPos ctx.qPrefix (args' ⟨j₂.1, hj₂⟩)
                  have hqi₁ : (ctx.qIndices v)[p₁]'hlt₁ < ts.length := by
                    rw [hts']; exact (hqGet p₁ hlt₁).2.1
                  have hqi₂ : (ctx.qIndices v)[p₂]'hlt₂ < ts.length := by
                    rw [hts']; exact (hqGet p₂ hlt₂).2.1
                  change cmp3 (tokOff ts ((ctx.qIndices v)[p₁]'hlt₁))
                    (tokOff ts ((ctx.qIndices v)[p₂]'hlt₂)) = cmp3 p₁ p₂
                  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
                  · have h1 := List.pairwise_iff_getElem.mp hqPw p₁ p₂ hlt₁ hlt₂ hlt
                    have h2 := tokOff_strictMono h1 (Nat.le_of_lt hqi₂)
                    rw [cmp3_of_lt h2, cmp3_of_lt hlt]
                  · simp [heq]
                  · have h1 := List.pairwise_iff_getElem.mp hqPw p₂ p₁ hlt₂ hlt₁ hgt
                    have h2 := tokOff_strictMono h1 (Nat.le_of_lt hqi₁)
                    rw [cmp3_of_gt h2, cmp3_of_gt hgt]
                · simp [hj₁, hj₂]
              · simp [hj₁]
          have hvalEq : atomTruthTable v B (atomSigOf v ctx.qPrefix idx args') =
              canonicalEval B ctx.qPrefix (.rel (v.symbol idx).2 args') :=
            Bool.eq_iff_iff.mpr ((atomTruthTable_eq_true_iff v hbound).trans
              (canonicalEval_rel_eq_true_iff B ctx.qPrefix (v.symbol idx).2 args').symm)
          refine ⟨retc, b0c, b1c, bkc, ckc, ⟨i, by have := arity_le_logMaxArity v idx; omega⟩,
            bksC, pc, argOff ts k i, needc, bestc, argOff ts k i, cmpAc, cmpBc, bindPosC, hbi,
            Reaches.step hbi ?_ hbi⟩
          rw [logMachine_step_argInit]
          simp [idx.2, hieq, hsigEq, hvalEq]
        | succ rem ih =>
          intro i hi retc b0c b1c bkc ckc bksC pc needc bestc cmpAc cmpBc bindPosC hinv hbi
          have hiLt : i < (v.symbol idx).1 := by omega
          have hiMax : i < logMaxArity v := lt_of_lt_of_le hiLt (arity_le_logMaxArity v idx)
          have hbdAnc : RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) 0 (argOff ts k i) needc 0 (argOff ts k i) cmpAc cmpBc
                bindPosC) :=
            ⟨hbi.1, by rw [rP_mkRegs]; omega, hbi.2.2.1, hbi.2.2.2.1,
             by rw [rBest_mkRegs]; omega, hbi.2.2.2.2.2⟩
          obtain ⟨hltQ, ret1, b01, b11, ck1, need1, cmpA1, cmpB1, hbdSkip, hanc⟩ :=
            reaches_ancLoop v B ctx args' hiLt (hbound ⟨i, hiLt⟩) retc val b0c b1c ckc pw1 bksC
              (argOff ts k i) needc cmpAc cmpBc bindPosC (by simpa [← hts'] using hbdAnc)
          simp only [← hts'] at hbdSkip hanc
          have htok' : ts[k]'hk_lt = (.rel, idx.1, List.ofFn args') := by
            have hidx : v.index ⟨(v.symbol idx).1, (v.symbol idx).2⟩ = idx.1 := by
              simp [Vocabulary.index]
            simp only [hts', k, ctx.tokens_plug v, PEFFormula.tokens_rel, List.append_assoc,
              List.getElem_append_right, le_rfl, Nat.sub_self, List.cons_append,
              List.nil_append, List.getElem_cons_zero, hidx]
          have hi_args : i < (ts[k]'hk_lt).2.2.length := by
            rw [htok']; simp [hiLt]
          have hsk := reaches_argSkip v B hk_lt hi_args hiMax ret1 val b01 b11
            (lastBindKind ctx.qPrefix (args' ⟨i, hiLt⟩)) ck1 ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ pw1
            (fun j => if j.1 = i then lastBindKind ctx.qPrefix (args' ⟨i, hiLt⟩) else bksC j)
            (tokOff ts k) (tokOff ts k) need1
            (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i, hiLt⟩)]'hltQ))
            cmpA1 cmpB1
            (bindPosC.set i
              (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i, hiLt⟩)]'hltQ)))
            hbdSkip
          have hbdNext : RegsBounded (logMaxArity v) w.length
              (mkRegs (tokOff ts k) (tokOff ts k) (argOff ts k (i + 1)) need1
                (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i, hiLt⟩)]'hltQ))
                (argOff ts k (i + 1)) cmpA1 cmpB1
                (bindPosC.set i
                  (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i,
                    hiLt⟩)]'hltQ)))) :=
            ⟨hbdSkip.1, hbdSkip.2.1,
             (by
                have hle : argOff ts k (i + 1) ≤ w.length :=
                  (argOff_le_next hk_lt hi_args).trans (tokOff_le_len ts (k + 1))
                rw [rQ_mkRegs]; omega),
             hbdSkip.2.2.2.1, hbdSkip.2.2.2.2.1,
             (by
                have hle : argOff ts k (i + 1) ≤ w.length :=
                  (argOff_le_next hk_lt hi_args).trans (tokOff_le_len ts (k + 1))
                rw [rArgPos_mkRegs]; omega),
             hbdSkip.2.2.2.2.2.2⟩
          have hinv' : ∀ (j : Fin (v.symbol idx).1), j.1 < i + 1 →
              (if j.1 = i then lastBindKind ctx.qPrefix (args' ⟨i, hiLt⟩)
                else bksC ⟨j.1, lt_of_lt_of_le j.2 (arity_le_logMaxArity v idx)⟩) =
                lastBindKind ctx.qPrefix (args' j) ∧
              ∃ hlt : lastBindPos ctx.qPrefix (args' j) < (ctx.qIndices v).length,
                (bindPosC.set i
                  (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i,
                    hiLt⟩)]'hltQ))).getD
                  j.1 0 =
                  tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' j)]'hlt) := by
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · have hne : j.1 ≠ i := Nat.ne_of_lt hlt
              obtain ⟨hk1, hlt1, hg1⟩ := hinv j hlt
              refine ⟨by simp [hne, hk1], hlt1, ?_⟩
              have hjlen : j.1 < bindPosC.length := by
                have hlen := hbi.2.2.2.2.2.2.2.2.1; rw [rBindPos_mkRegs] at hlen
                rw [hlen]; exact lt_of_lt_of_le j.2 (arity_le_logMaxArity v idx)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjlen]),
                Option.getD_some, List.getElem_set_ne (Ne.symm hne)]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen,
                Option.getD_some] at hg1
              exact hg1
            · have hjEq : j = ⟨i, hiLt⟩ := Fin.ext heq
              subst hjEq
              refine ⟨by simp, hltQ, ?_⟩
              have hilen : i < bindPosC.length := by
                have hlen := hbi.2.2.2.2.2.2.2.2.1; rw [rBindPos_mkRegs] at hlen
                rw [hlen]; exact hiMax
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hilen]),
                Option.getD_some, List.getElem_set_self]
          obtain ⟨ret', b0', b1', bk', ck', ai', bks', p', q', need', best', argPos', cmpA', cmpB',
            bindPos', hbdF, hrest⟩ :=
            ih (i + 1) (by omega) ret1 b01 b11 (lastBindKind ctx.qPrefix (args' ⟨i, hiLt⟩)) ck1
              (fun j => if j.1 = i then lastBindKind ctx.qPrefix (args' ⟨i, hiLt⟩) else bksC j)
              (tokOff ts k) need1
              (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i, hiLt⟩)]'hltQ))
              cmpA1 cmpB1
              (bindPosC.set i
                (tokOff ts ((ctx.qIndices v)[lastBindPos ctx.qPrefix (args' ⟨i, hiLt⟩)]'hltQ)))
              hinv' hbdNext
          exact ⟨ret', b0', b1', bk', ck', ai', bks', p', q', need', best', argPos', cmpA', cmpB',
            bindPos', hbdF,
            reaches_cons v B hbi (by
              rw [logMachine_step_argInit]
              simp [idx.2, hiLt, k])
              ((hanc.trans hsk).trans hrest)⟩
      have hbd0 : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) p (argOff ts k 0) need best (argOff ts k 0) cmpA cmpB
            (List.replicate (logMaxArity v) 0)) :=
        ⟨hb.1, hb.2.1,
         (by
            have hle : argOff ts k 0 ≤ w.length :=
              (argOff_le_next hk_lt (Nat.zero_le _)).trans (tokOff_le_len ts (k + 1))
            rw [rQ_mkRegs]; omega),
         hb.2.2.2.1, hb.2.2.2.2.1,
         (by
            have hle : argOff ts k 0 ≤ w.length :=
              (argOff_le_next hk_lt (Nat.zero_le _)).trans (tokOff_le_len ts (k + 1))
            rw [rArgPos_mkRegs]; omega),
         hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
         by simp, fun x hx => by
           rw [rBindPos_mkRegs] at hx
           rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; omega⟩
      exact hargLoop (v.symbol idx).1 0 (Nat.zero_add _) ret false false bk ck (fun _ => false)
        p need best cmpA cmpB (List.replicate (logMaxArity v) 0)
        (fun j hj => absurd hj (Nat.not_lt_zero _)) hbd0
    obtain ⟨ret', b0', b1', bk', ck', ai', bks', p', q', need', best', argPos', cmpA', cmpB',
      bindPos', hbdF, hloop⟩ := hcast ⟨_, r⟩ hsym args rfl hcl
    exact ⟨ret', b0', b1', bk', ck', ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw1, ai', bks',
      p', q', need', best', argPos', cmpA', cmpB', bindPos', hbdF,
      (sDown.trans hrelIdx).trans hloop⟩
  | all x φ ih =>
    intro ctx hcl ts k ret val b0 b1 bk ck ri pw ai bks p q need best argPos cmpA cmpB bindPos hb
    set w := encList encPEFToken ts
    have hts_eq := ctx.tokens_plug v (.all x φ)
    have hk_lt : k < ts.length := by
      simp only [ts, hts_eq, PEFFormula.tokens_all, List.length_append, List.length_cons]; omega
    have htok_k : ts[k]'hk_lt = (.all, x, []) := by simp [ts, k, hts_eq]
    have hkb := read_kind_bits hk_lt
    change w[tokOff ts k + 3]? = some _ ∧ w[tokOff ts k + 7]? = some _ ∧
      w[tokOff ts k + 11]? = some _ at hkb
    simp only [htok_k, kindBits_all, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hbdSk : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.1, hb.2.2.2⟩
    have sDown : Reaches v B w
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
        ((.skipTok, .toDfsDown, val, true, true, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) := by
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown0, hkb.1]; simp) ?_
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown1, hkb.2.1]; simp) ?_
      exact Reaches.step hb (by rw [logMachine_step_dfsDown2]; simp) hbdSk
    have sSk := reaches_skipTok v B hk_lt .toDfsDown val true true bk ck ri pw ai bks
      (tokOff ts k) p need best argPos cmpA cmpB bindPos hbdSk (Or.inl rfl)
    dsimp only at sSk
    let ctx' := TreeCtx.allC ctx x
    have hplug' : ctx'.plug φ = ctx.plug (.all x φ) := rfl
    have hpre' : (ctx'.preTokens v).length = k + 1 := by simp [ctx', k]
    have hcl' : (applyPrefix ctx'.qPrefix φ).Closed := by
      simpa [ctx', applyPrefix_append] using hcl
    have hbdChild : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) p (tokOff ts (k + 1)) need best argPos cmpA cmpB bindPos) :=
      ⟨(by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rCur_mkRegs]; omega), hb.2.1,
       (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hb.2.2.2⟩
    obtain ⟨ret1, b01, b11, bk1, ck1, ri1, pw1, ai1, bks1, p1, q1, need1, best1, argPos1, cmpA1,
      cmpB1, bindPos1, hbd1, hchild⟩ :=
      ih ctx' hcl' .toDfsDown val true true bk ck ri pw ai bks p (tokOff ts (k + 1)) need best
        argPos cmpA cmpB bindPos (by simpa [ts, hplug', hpre'] using hbdChild)
    simp only [hplug', hpre'] at hbd1 hchild
    have hcurPos : tokOff ts (k + 1) ≠ 0 := by
      have hlt := tokOff_strictMono (ts := ts) (Nat.zero_lt_succ k) (Nat.succ_le_of_lt hk_lt)
      exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
    have hbdPar0 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) 0 q1 need1 0 argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbd1.1, by rw [rP_mkRegs]; omega, hbd1.2.2.1, hbd1.2.2.2.1,
       by rw [rBest_mkRegs]; omega, hbd1.2.2.2.2.2⟩
    have hchildUp := hchild.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurPos]) hbdPar0
    obtain ⟨ret2, b02, b12, q2, need2, hbdParF, hpar⟩ :=
      reaches_parLoop v B ctx' φ (parIdx := k) (by simp [ctx', k]) ret1
        (canonicalEval B ctx'.qPrefix φ) b01 b11 bk1 ck1 ri1 pw1 ai1 bks1 q1 need1 argPos1
        cmpA1 cmpB1 bindPos1 (by simpa [ts, hplug', hpre'] using hbdPar0)
    simp only [hplug', hpre'] at hbdParF hpar
    have hbdSk2 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.1, hbdParF.2.1, hbdParF.2.2.2.2.1, hbdParF.2.2.2.1, hbdParF.2.2.2.2.1,
       hbdParF.2.2.2.2.2⟩
    have sKind : Reaches v B w
        ((.dfsUpKind0, ret2, canonicalEval B ctx'.qPrefix φ, b02, b12, bk1, ck1, ri1, pw1, ai1,
            bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) q2 need2 (tokOff ts k) argPos1 cmpA1 cmpB1
            bindPos1)
        ((.skipTok, .toDfsUpFirst, canonicalEval B ctx'.qPrefix φ, true, true, false, ck1, ri1,
            pw1, ai1, bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k) argPos1
            cmpA1 cmpB1 bindPos1) := by
      refine reaches_cons v B hbdParF
        (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
      refine reaches_cons v B hbdParF
        (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
      exact Reaches.step hbdParF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSk2
    have sSk2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctx'.qPrefix φ) true true
      false ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
      argPos1 cmpA1 cmpB1 bindPos1 hbdSk2 (Or.inr (Or.inr (Or.inl rfl)))
    dsimp only at sSk2
    have hbdFirst : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.1, hbdParF.2.1, hbdParF.1, hbdParF.2.2.2⟩
    have hbdDone : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.2.2.2.2.1, hbdParF.2.1, hbdParF.1, hbdParF.2.2.2⟩
    have hsk2Ret := sSk2.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdDone
    exact ⟨.toDfsUpFirst, true, true, false, ck1, ri1, pw1, ai1, bks1, tokOff ts (k + 1),
      tokOff ts (k + 1), need2, tokOff ts k, argPos1, cmpA1, cmpB1, bindPos1, hbdDone,
      by simpa [ctx'] using
        ((((sDown.trans sSk).trans hchildUp).trans hpar).trans sKind).trans hsk2Ret⟩
  | ex x φ ih =>
    intro ctx hcl ts k ret val b0 b1 bk ck ri pw ai bks p q need best argPos cmpA cmpB bindPos hb
    set w := encList encPEFToken ts
    have hts_eq := ctx.tokens_plug v (.ex x φ)
    have hk_lt : k < ts.length := by
      simp only [ts, hts_eq, PEFFormula.tokens_ex, List.length_append, List.length_cons]; omega
    have htok_k : ts[k]'hk_lt = (.ex, x, []) := by simp [ts, k, hts_eq]
    have hkb := read_kind_bits hk_lt
    change w[tokOff ts k + 3]? = some _ ∧ w[tokOff ts k + 7]? = some _ ∧
      w[tokOff ts k + 11]? = some _ at hkb
    simp only [htok_k, kindBits_ex, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hbdSk : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.1, hb.2.2.2⟩
    have sDown : Reaches v B w
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
        ((.skipTok, .toDfsDown, val, true, true, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) := by
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown0, hkb.1]; simp) ?_
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown1, hkb.2.1]; simp) ?_
      exact Reaches.step hb (by rw [logMachine_step_dfsDown2]; simp) hbdSk
    have sSk := reaches_skipTok v B hk_lt .toDfsDown val true true bk ck ri pw ai bks
      (tokOff ts k) p need best argPos cmpA cmpB bindPos hbdSk (Or.inl rfl)
    dsimp only at sSk
    let ctx' := TreeCtx.exC ctx x
    have hplug' : ctx'.plug φ = ctx.plug (.ex x φ) := rfl
    have hpre' : (ctx'.preTokens v).length = k + 1 := by simp [ctx', k]
    have hcl' : (applyPrefix ctx'.qPrefix φ).Closed := by
      simpa [ctx', applyPrefix_append] using hcl
    have hbdChild : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) p (tokOff ts (k + 1)) need best argPos cmpA cmpB bindPos) :=
      ⟨(by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rCur_mkRegs]; omega), hb.2.1,
       (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hb.2.2.2⟩
    obtain ⟨ret1, b01, b11, bk1, ck1, ri1, pw1, ai1, bks1, p1, q1, need1, best1, argPos1, cmpA1,
      cmpB1, bindPos1, hbd1, hchild⟩ :=
      ih ctx' hcl' .toDfsDown val true true bk ck ri pw ai bks p (tokOff ts (k + 1)) need best
        argPos cmpA cmpB bindPos (by simpa [ts, hplug', hpre'] using hbdChild)
    simp only [hplug', hpre'] at hbd1 hchild
    have hcurPos : tokOff ts (k + 1) ≠ 0 := by
      have hlt := tokOff_strictMono (ts := ts) (Nat.zero_lt_succ k) (Nat.succ_le_of_lt hk_lt)
      exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
    have hbdPar0 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) 0 q1 need1 0 argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbd1.1, by rw [rP_mkRegs]; omega, hbd1.2.2.1, hbd1.2.2.2.1,
       by rw [rBest_mkRegs]; omega, hbd1.2.2.2.2.2⟩
    have hchildUp := hchild.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurPos]) hbdPar0
    obtain ⟨ret2, b02, b12, q2, need2, hbdParF, hpar⟩ :=
      reaches_parLoop v B ctx' φ (parIdx := k) (by simp [ctx', k]) ret1
        (canonicalEval B ctx'.qPrefix φ) b01 b11 bk1 ck1 ri1 pw1 ai1 bks1 q1 need1 argPos1
        cmpA1 cmpB1 bindPos1 (by simpa [ts, hplug', hpre'] using hbdPar0)
    simp only [hplug', hpre'] at hbdParF hpar
    have hbdSk2 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.1, hbdParF.2.1, hbdParF.2.2.2.2.1, hbdParF.2.2.2.1, hbdParF.2.2.2.2.1,
       hbdParF.2.2.2.2.2⟩
    have sKind : Reaches v B w
        ((.dfsUpKind0, ret2, canonicalEval B ctx'.qPrefix φ, b02, b12, bk1, ck1, ri1, pw1, ai1,
            bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) q2 need2 (tokOff ts k) argPos1 cmpA1 cmpB1
            bindPos1)
        ((.skipTok, .toDfsUpFirst, canonicalEval B ctx'.qPrefix φ, true, true, true, ck1, ri1,
            pw1, ai1, bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k) argPos1
            cmpA1 cmpB1 bindPos1) := by
      refine reaches_cons v B hbdParF
        (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
      refine reaches_cons v B hbdParF
        (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
      exact Reaches.step hbdParF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSk2
    have sSk2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctx'.qPrefix φ) true true
      true ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
      argPos1 cmpA1 cmpB1 bindPos1 hbdSk2 (Or.inr (Or.inr (Or.inl rfl)))
    dsimp only at sSk2
    have hbdFirst : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.1, hbdParF.2.1, hbdParF.1, hbdParF.2.2.2⟩
    have hbdDone : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParF.2.2.2.2.1, hbdParF.2.1, hbdParF.1, hbdParF.2.2.2⟩
    have hsk2Ret := sSk2.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdDone
    exact ⟨.toDfsUpFirst, true, true, true, ck1, ri1, pw1, ai1, bks1, tokOff ts (k + 1),
      tokOff ts (k + 1), need2, tokOff ts k, argPos1, cmpA1, cmpB1, bindPos1, hbdDone,
      by simpa [ctx'] using
        ((((sDown.trans sSk).trans hchildUp).trans hpar).trans sKind).trans hsk2Ret⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ctx hcl ts k ret val b0 b1 bk ck ri pw ai bks p q need best argPos cmpA cmpB bindPos hb
    set w := encList encPEFToken ts
    have hts_eq := ctx.tokens_plug v (.and φ₁ φ₂)
    have hk_lt : k < ts.length := by
      simp only [ts, hts_eq, PEFFormula.tokens_and, List.length_append, List.length_cons]; omega
    have htok_k : ts[k]'hk_lt = (.and, 0, []) := by simp [ts, k, hts_eq]
    have hkb := read_kind_bits hk_lt
    change w[tokOff ts k + 3]? = some _ ∧ w[tokOff ts k + 7]? = some _ ∧
      w[tokOff ts k + 11]? = some _ at hkb
    simp only [htok_k, kindBits_and, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hfv : (applyPrefix ctx.qPrefix (φ₁.and φ₂)).freeVars =
        (applyPrefix ctx.qPrefix φ₁).freeVars ∪ (applyPrefix ctx.qPrefix φ₂).freeVars := by
      induction ctx.qPrefix with
      | nil => simp
      | cons q qs ih =>
        rcases q with ⟨qk, y⟩
        cases qk <;> simp [ih, Finset.erase_union_distrib]
    have hcl₁ : (applyPrefix ctx.qPrefix φ₁).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.1
    have hcl₂ : (applyPrefix ctx.qPrefix φ₂).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.2
    have hbdSk : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.1, hb.2.2.2⟩
    have sDown : Reaches v B w
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
        ((.skipTok, .toDfsDown, val, true, false, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) := by
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown0, hkb.1]; simp) ?_
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown1, hkb.2.1]; simp) ?_
      exact Reaches.step hb (by rw [logMachine_step_dfsDown2]; simp) hbdSk
    have sSk := reaches_skipTok v B hk_lt .toDfsDown val true false bk ck ri pw ai bks
      (tokOff ts k) p need best argPos cmpA cmpB bindPos hbdSk (Or.inl rfl)
    dsimp only at sSk
    let ctxL := TreeCtx.andL ctx φ₂
    have hplugL : ctxL.plug φ₁ = ctx.plug (.and φ₁ φ₂) := rfl
    have hpreL : (ctxL.preTokens v).length = k + 1 := by simp [ctxL, k]
    have hbdL : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) p (tokOff ts (k + 1)) need best argPos cmpA cmpB bindPos) :=
      ⟨(by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rCur_mkRegs]; omega), hb.2.1,
       (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hb.2.2.2⟩
    obtain ⟨ret1, b01, b11, bk1, ck1, ri1, pw1, ai1, bks1, p1, q1, need1, best1, argPos1, cmpA1,
      cmpB1, bindPos1, hbd1, hleft⟩ :=
      ih₁ ctxL hcl₁ .toDfsDown val true false bk ck ri pw ai bks p (tokOff ts (k + 1)) need best
        argPos cmpA cmpB bindPos (by simpa [ts, hplugL, hpreL] using hbdL)
    simp only [hplugL, hpreL] at hbd1 hleft
    have hcurLPos : tokOff ts (k + 1) ≠ 0 := by
      have hlt := tokOff_strictMono (ts := ts) (Nat.zero_lt_succ k) (Nat.succ_le_of_lt hk_lt)
      exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
    have hbdParL0 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) 0 q1 need1 0 argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbd1.1, by rw [rP_mkRegs]; omega, hbd1.2.2.1, hbd1.2.2.2.1,
       by rw [rBest_mkRegs]; omega, hbd1.2.2.2.2.2⟩
    have hleftUp := hleft.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurLPos]) hbdParL0
    obtain ⟨ret2, b02, b12, q2, need2, hbdParLF, hparL⟩ :=
      reaches_parLoop v B ctxL φ₁ (parIdx := k) (by simp [ctxL, k]) ret1
        (canonicalEval B ctxL.qPrefix φ₁) b01 b11 bk1 ck1 ri1 pw1 ai1 bks1 q1 need1 argPos1
        cmpA1 cmpB1 bindPos1 (by simpa [ts, hplugL, hpreL] using hbdParL0)
    simp only [hplugL, hpreL] at hbdParLF hparL
    have hbdSkL2 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.2.2.2.2.1, hbdParLF.2.2.2.1, hbdParLF.2.2.2.2.1,
       hbdParLF.2.2.2.2.2⟩
    have sKindL : Reaches v B w
        ((.dfsUpKind0, ret2, canonicalEval B ctxL.qPrefix φ₁, b02, b12, bk1, ck1, ri1, pw1, ai1,
            bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) q2 need2 (tokOff ts k) argPos1 cmpA1 cmpB1
            bindPos1)
        ((.skipTok, .toDfsUpFirst, canonicalEval B ctxL.qPrefix φ₁, true, false, false, ck1, ri1,
            pw1, ai1, bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k) argPos1
            cmpA1 cmpB1 bindPos1) := by
      refine reaches_cons v B hbdParLF
        (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
      refine reaches_cons v B hbdParLF
        (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
      exact Reaches.step hbdParLF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSkL2
    have sSkL2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctxL.qPrefix φ₁) true
      false false ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
      argPos1 cmpA1 cmpB1 bindPos1 hbdSkL2 (Or.inr (Or.inr (Or.inl rfl)))
    dsimp only at sSkL2
    have hbdFirstL : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.1, hbdParLF.2.2.2⟩
    have htoFirstL :=
      ((((sDown.trans sSk).trans hleftUp).trans hparL).trans sKindL).trans
      sSkL2
    cases hv1 : canonicalEval B ctx.qPrefix φ₁
    · -- Short-circuit `false && _ = false`!
      have hbdDone : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.2.2.2.2.1, hbdParLF.2.1, hbdParLF.1, hbdParLF.2.2.2⟩
      simp only [ctxL, TreeCtx.qPrefix_andL, hv1] at htoFirstL
      have hdone := htoFirstL.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdDone
      refine ⟨.toDfsUpFirst, true, false, false, ck1, ri1, pw1, ai1, bks1, tokOff ts (k + 1),
        tokOff ts (k + 1), need2, tokOff ts k, argPos1, cmpA1, cmpB1, bindPos1, hbdDone, ?_⟩
      simpa [hv1] using hdone
    · -- Left child true: jump to right child via `subCheck`, evaluate `φ₂`, return up!
      simp only [ctxL, TreeCtx.qPrefix_andL, hv1] at htoFirstL
      have hbdSub : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) 1 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.1, by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have htoSub := htoFirstL.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdSub
      have htsL : ctxL.preTokens v ++ φ₁.tokens v ++ ctxL.postTokens v = ts := by
        simpa [ts, hplugL] using (ctxL.tokens_plug v φ₁).symm
      have hszL : φ₁.size ≤ ts.length := by
        have := congrArg List.length htsL
        simp only [List.length_append, PEFFormula.length_tokens] at this; omega
      obtain ⟨b0s, b1s, hsubR⟩ := reaches_subCheck_formula v B φ₁ (ctxL.preTokens v)
        (ctxL.postTokens v) .toDfsUpRight true true false false ck1 ri1 pw1 ai1 bks1
        (tokOff ts (k + 1)) (tokOff ts (k + 1)) 0 (tokOff ts k) argPos1 cmpA1 cmpB1 bindPos1
        (by rw [htsL]; omega) (by simpa [htsL, hpreL] using hbdSub)
      simp only [htsL, hpreL] at hsubR
      set kR := k + 1 + φ₁.size
      have hbdSubEnd : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts kR) 0 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.1, hbdParLF.2.1, (by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rQ_mkRegs]; omega),
         by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have hbdDownR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts (k + 1)) (tokOff ts kR) 0 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨(by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rCur_mkRegs]; omega), hbdParLF.2.1,
         (by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rQ_mkRegs]; omega),
         by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have hsubEnter := hsubR.trans_step (by
        conv_lhs => rw [logMachine_step_subCheck]; simp) hbdDownR
      let ctxR := TreeCtx.andR ctx φ₁
      have hplugR : ctxR.plug φ₂ = ctx.plug (.and φ₁ φ₂) := rfl
      have hpreR : (ctxR.preTokens v).length = kR := by
        simp [ctxR, PEFFormula.length_tokens, k, kR]; omega
      obtain ⟨ret3, b03, b13, bk3, ck3, ri3, pw3, ai3, bks3, p3, q3, need3, best3, argPos3, cmpA3,
        cmpB3, bindPos3, hbd3, hright⟩ :=
        ih₂ ctxR hcl₂ .toDfsUpRight true b0s b1s false ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1))
          (tokOff ts kR) 0 (tokOff ts k) argPos1 cmpA1 cmpB1 bindPos1
          (by simpa [ts, hplugR, hpreR] using hbdDownR)
      simp only [hplugR, hpreR] at hbd3 hright
      have hkR_lt : kR < ts.length := by
        have := ctxR.tokens_plug v φ₂
        have hlen := congrArg List.length this
        simp only [List.length_append, hpreR, PEFFormula.length_tokens] at hlen
        have hφ₂ : 1 ≤ φ₂.size := by cases φ₂ <;> simp <;> omega
        have htsR : ts.length = (ctxR.plug φ₂).size := PEFFormula.length_tokens v (ctxR.plug φ₂)
        omega
      have hcurRPos : tokOff ts kR ≠ 0 := by
        have hlt := tokOff_strictMono (ts := ts) (by omega : 0 < kR) (Nat.le_of_lt hkR_lt)
        exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
      have hbdParR0 : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) 0 q3 need3 0 argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbd3.1, by rw [rP_mkRegs]; omega, hbd3.2.2.1, hbd3.2.2.2.1,
         by rw [rBest_mkRegs]; omega, hbd3.2.2.2.2.2⟩
      have hrightUp := hright.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurRPos]) hbdParR0
      obtain ⟨ret4, b04, b14, q4, need4, hbdParRF, hparR⟩ :=
        reaches_parLoop v B ctxR φ₂ (parIdx := k) (by simp [ctxR, k]) ret3
          (canonicalEval B ctxR.qPrefix φ₂) b03 b13 bk3 ck3 ri3 pw3 ai3 bks3 q3 need3 argPos3
          cmpA3 cmpB3 bindPos3 (by simpa [ts, hplugR, hpreR] using hbdParR0)
      simp only [hplugR, hpreR] at hbdParRF hparR
      have hbdSkR2 : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts k) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.1, hbdParRF.2.1, hbdParRF.2.2.2.2.1, hbdParRF.2.2.2.1, hbdParRF.2.2.2.2.1,
         hbdParRF.2.2.2.2.2⟩
      have sKindR : Reaches v B w
          ((.dfsUpKind0, ret4, canonicalEval B ctxR.qPrefix φ₂, b04, b14, bk3, ck3, ri3, pw3, ai3,
              bks3),
            mkRegs (tokOff ts kR) (tokOff ts kR) q4 need4 (tokOff ts k) argPos3 cmpA3 cmpB3
              bindPos3)
          ((.skipTok, .toDfsUpFirst, canonicalEval B ctxR.qPrefix φ₂, true, false, false, ck3, ri3,
              pw3, ai3, bks3),
            mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts k) need4 (tokOff ts k) argPos3 cmpA3
              cmpB3 bindPos3) := by
        refine reaches_cons v B hbdParRF
          (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
        refine reaches_cons v B hbdParRF
          (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
        exact Reaches.step hbdParRF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSkR2
      have sSkR2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctxR.qPrefix φ₂) true
        false false ck3 ri3 pw3 ai3 bks3 (tokOff ts kR) (tokOff ts kR) need4 (tokOff ts k)
        argPos3 cmpA3 cmpB3 bindPos3 hbdSkR2 (Or.inr (Or.inr (Or.inl rfl)))
      dsimp only at sSkR2
      have hneFirst : tokOff ts (k + 1) ≠ tokOff ts kR := by
        have hφ₁ : 1 ≤ φ₁.size := by cases φ₁ <;> simp <;> omega
        exact Nat.ne_of_lt (tokOff_strictMono (by omega) (Nat.le_of_lt hkR_lt))
      have hbdFirstR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts (k + 1)) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.1, hbdParRF.2.1,
         (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hbdParRF.2.2.2⟩
      have hbdDoneR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts kR) (tokOff ts (k + 1)) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.2.2.2.2.1, hbdParRF.2.1,
         (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hbdParRF.2.2.2⟩
      have hskR2Ret := sSkR2.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp [ts, hneFirst]) hbdDoneR
      refine ⟨.toDfsUpFirst, true, false, false, ck3, ri3, pw3, ai3, bks3, tokOff ts kR,
        tokOff ts (k + 1), need4, tokOff ts k, argPos3, cmpA3, cmpB3, bindPos3, hbdDoneR, ?_⟩
      simpa [hv1, ctxR] using
        (((((htoSub.trans hsubEnter).trans hrightUp).trans hparR).trans sKindR).trans hskR2Ret)
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ctx hcl ts k ret val b0 b1 bk ck ri pw ai bks p q need best argPos cmpA cmpB bindPos hb
    set w := encList encPEFToken ts
    have hts_eq := ctx.tokens_plug v (.or φ₁ φ₂)
    have hk_lt : k < ts.length := by
      simp only [ts, hts_eq, PEFFormula.tokens_or, List.length_append, List.length_cons]; omega
    have htok_k : ts[k]'hk_lt = (.or, 0, []) := by simp [ts, k, hts_eq]
    have hkb := read_kind_bits hk_lt
    change w[tokOff ts k + 3]? = some _ ∧ w[tokOff ts k + 7]? = some _ ∧
      w[tokOff ts k + 11]? = some _ at hkb
    simp only [htok_k, kindBits_or, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hfv : (applyPrefix ctx.qPrefix (φ₁.or φ₂)).freeVars =
        (applyPrefix ctx.qPrefix φ₁).freeVars ∪ (applyPrefix ctx.qPrefix φ₂).freeVars := by
      induction ctx.qPrefix with
      | nil => simp
      | cons q qs ih =>
        rcases q with ⟨qk, y⟩
        cases qk <;> simp [ih, Finset.erase_union_distrib]
    have hcl₁ : (applyPrefix ctx.qPrefix φ₁).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.1
    have hcl₂ : (applyPrefix ctx.qPrefix φ₂).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.2
    have hbdSk : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.1, hb.2.2.2⟩
    have sDown : Reaches v B w
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p q need best argPos cmpA cmpB bindPos)
        ((.skipTok, .toDfsDown, val, true, false, bk, ck, ri, pw, ai, bks),
          mkRegs (tokOff ts k) p (tokOff ts k) need best argPos cmpA cmpB bindPos) := by
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown0, hkb.1]; simp) ?_
      refine reaches_cons v B hb (by conv_lhs => rw [logMachine_step_dfsDown1, hkb.2.1]; simp) ?_
      exact Reaches.step hb (by rw [logMachine_step_dfsDown2]; simp) hbdSk
    have sSk := reaches_skipTok v B hk_lt .toDfsDown val true false bk ck ri pw ai bks
      (tokOff ts k) p need best argPos cmpA cmpB bindPos hbdSk (Or.inl rfl)
    dsimp only at sSk
    let ctxL := TreeCtx.orL ctx φ₂
    have hplugL : ctxL.plug φ₁ = ctx.plug (.or φ₁ φ₂) := rfl
    have hpreL : (ctxL.preTokens v).length = k + 1 := by simp [ctxL, k]
    have hbdL : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) p (tokOff ts (k + 1)) need best argPos cmpA cmpB bindPos) :=
      ⟨(by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rCur_mkRegs]; omega), hb.2.1,
       (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hb.2.2.2⟩
    obtain ⟨ret1, b01, b11, bk1, ck1, ri1, pw1, ai1, bks1, p1, q1, need1, best1, argPos1, cmpA1,
      cmpB1, bindPos1, hbd1, hleft⟩ :=
      ih₁ ctxL hcl₁ .toDfsDown val true false bk ck ri pw ai bks p (tokOff ts (k + 1)) need best
        argPos cmpA cmpB bindPos (by simpa [ts, hplugL, hpreL] using hbdL)
    simp only [hplugL, hpreL] at hbd1 hleft
    have hcurLPos : tokOff ts (k + 1) ≠ 0 := by
      have hlt := tokOff_strictMono (ts := ts) (Nat.zero_lt_succ k) (Nat.succ_le_of_lt hk_lt)
      exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
    have hbdParL0 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) 0 q1 need1 0 argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbd1.1, by rw [rP_mkRegs]; omega, hbd1.2.2.1, hbd1.2.2.2.1,
       by rw [rBest_mkRegs]; omega, hbd1.2.2.2.2.2⟩
    have hleftUp := hleft.trans_step (by
      conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurLPos]) hbdParL0
    obtain ⟨ret2, b02, b12, q2, need2, hbdParLF, hparL⟩ :=
      reaches_parLoop v B ctxL φ₁ (parIdx := k) (by simp [ctxL, k]) ret1
        (canonicalEval B ctxL.qPrefix φ₁) b01 b11 bk1 ck1 ri1 pw1 ai1 bks1 q1 need1 argPos1
        cmpA1 cmpB1 bindPos1 (by simpa [ts, hplugL, hpreL] using hbdParL0)
    simp only [hplugL, hpreL] at hbdParLF hparL
    have hbdSkL2 : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.2.2.2.2.1, hbdParLF.2.2.2.1, hbdParLF.2.2.2.2.1,
       hbdParLF.2.2.2.2.2⟩
    have sKindL : Reaches v B w
        ((.dfsUpKind0, ret2, canonicalEval B ctxL.qPrefix φ₁, b02, b12, bk1, ck1, ri1, pw1, ai1,
            bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) q2 need2 (tokOff ts k) argPos1 cmpA1 cmpB1
            bindPos1)
        ((.skipTok, .toDfsUpFirst, canonicalEval B ctxL.qPrefix φ₁, true, false, true, ck1, ri1,
            pw1, ai1, bks1),
          mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts k) need2 (tokOff ts k) argPos1
            cmpA1 cmpB1 bindPos1) := by
      refine reaches_cons v B hbdParLF
        (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
      refine reaches_cons v B hbdParLF
        (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
      exact Reaches.step hbdParLF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSkL2
    have sSkL2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctxL.qPrefix φ₁) true
      false true ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
      argPos1 cmpA1 cmpB1 bindPos1 hbdSkL2 (Or.inr (Or.inr (Or.inl rfl)))
    dsimp only at sSkL2
    have hbdFirstL : RegsBounded (logMaxArity v) w.length
        (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
          argPos1 cmpA1 cmpB1 bindPos1) :=
      ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.1, hbdParLF.2.2.2⟩
    have htoFirstL :=
      ((((sDown.trans sSk).trans hleftUp).trans hparL).trans sKindL).trans
      sSkL2
    cases hv1 : canonicalEval B ctx.qPrefix φ₁
    · -- Left child false: jump to right child via `subCheck`, evaluate `φ₂`, return up!
      simp only [ctxL, TreeCtx.qPrefix_orL, hv1] at htoFirstL
      have hbdSub : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts (k + 1)) 1 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.1, hbdParLF.2.1, hbdParLF.1, by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have htoSub := htoFirstL.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdSub
      have htsL : ctxL.preTokens v ++ φ₁.tokens v ++ ctxL.postTokens v = ts := by
        simpa [ts, hplugL] using (ctxL.tokens_plug v φ₁).symm
      have hszL : φ₁.size ≤ ts.length := by
        have := congrArg List.length htsL
        simp only [List.length_append, PEFFormula.length_tokens] at this; omega
      obtain ⟨b0s, b1s, hsubR⟩ := reaches_subCheck_formula v B φ₁ (ctxL.preTokens v)
        (ctxL.postTokens v) .toDfsUpRight false true false true ck1 ri1 pw1 ai1 bks1
        (tokOff ts (k + 1)) (tokOff ts (k + 1)) 0 (tokOff ts k) argPos1 cmpA1 cmpB1 bindPos1
        (by rw [htsL]; omega) (by simpa [htsL, hpreL] using hbdSub)
      simp only [htsL, hpreL] at hsubR
      set kR := k + 1 + φ₁.size
      have hbdSubEnd : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts (k + 1)) (tokOff ts (k + 1)) (tokOff ts kR) 0 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.1, hbdParLF.2.1, (by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rQ_mkRegs]; omega),
         by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have hbdDownR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts (k + 1)) (tokOff ts kR) 0 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨(by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rCur_mkRegs]; omega), hbdParLF.2.1,
         (by
         have hle : tokOff ts kR ≤ w.length := tokOff_le_len ts kR
         rw [rQ_mkRegs]; omega),
         by rw [rNeed_mkRegs]; omega, hbdParLF.2.2.2.2⟩
      have hsubEnter := hsubR.trans_step (by
        conv_lhs => rw [logMachine_step_subCheck]; simp) hbdDownR
      let ctxR := TreeCtx.orR ctx φ₁
      have hplugR : ctxR.plug φ₂ = ctx.plug (.or φ₁ φ₂) := rfl
      have hpreR : (ctxR.preTokens v).length = kR := by
        simp [ctxR, PEFFormula.length_tokens, k, kR]; omega
      obtain ⟨ret3, b03, b13, bk3, ck3, ri3, pw3, ai3, bks3, p3, q3, need3, best3, argPos3, cmpA3,
        cmpB3, bindPos3, hbd3, hright⟩ :=
        ih₂ ctxR hcl₂ .toDfsUpRight false b0s b1s true ck1 ri1 pw1 ai1 bks1 (tokOff ts (k + 1))
          (tokOff ts kR) 0 (tokOff ts k) argPos1 cmpA1 cmpB1 bindPos1
          (by simpa [ts, hplugR, hpreR] using hbdDownR)
      simp only [hplugR, hpreR] at hbd3 hright
      have hkR_lt : kR < ts.length := by
        have := ctxR.tokens_plug v φ₂
        have hlen := congrArg List.length this
        simp only [List.length_append, hpreR, PEFFormula.length_tokens] at hlen
        have hφ₂ : 1 ≤ φ₂.size := by cases φ₂ <;> simp <;> omega
        have htsR : ts.length = (ctxR.plug φ₂).size := PEFFormula.length_tokens v (ctxR.plug φ₂)
        omega
      have hcurRPos : tokOff ts kR ≠ 0 := by
        have hlt := tokOff_strictMono (ts := ts) (by omega : 0 < kR) (Nat.le_of_lt hkR_lt)
        exact Nat.ne_of_gt (by rwa [tokOff_zero] at hlt)
      have hbdParR0 : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) 0 q3 need3 0 argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbd3.1, by rw [rP_mkRegs]; omega, hbd3.2.2.1, hbd3.2.2.2.1,
         by rw [rBest_mkRegs]; omega, hbd3.2.2.2.2.2⟩
      have hrightUp := hright.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUp]; simp [ts, hcurRPos]) hbdParR0
      obtain ⟨ret4, b04, b14, q4, need4, hbdParRF, hparR⟩ :=
        reaches_parLoop v B ctxR φ₂ (parIdx := k) (by simp [ctxR, k]) ret3
          (canonicalEval B ctxR.qPrefix φ₂) b03 b13 bk3 ck3 ri3 pw3 ai3 bks3 q3 need3 argPos3
          cmpA3 cmpB3 bindPos3 (by simpa [ts, hplugR, hpreR] using hbdParR0)
      simp only [hplugR, hpreR] at hbdParRF hparR
      have hbdSkR2 : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts k) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.1, hbdParRF.2.1, hbdParRF.2.2.2.2.1, hbdParRF.2.2.2.1, hbdParRF.2.2.2.2.1,
         hbdParRF.2.2.2.2.2⟩
      have sKindR : Reaches v B w
          ((.dfsUpKind0, ret4, canonicalEval B ctxR.qPrefix φ₂, b04, b14, bk3, ck3, ri3, pw3, ai3,
              bks3),
            mkRegs (tokOff ts kR) (tokOff ts kR) q4 need4 (tokOff ts k) argPos3 cmpA3 cmpB3
              bindPos3)
          ((.skipTok, .toDfsUpFirst, canonicalEval B ctxR.qPrefix φ₂, true, false, true, ck3, ri3,
              pw3, ai3, bks3),
            mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts k) need4 (tokOff ts k) argPos3 cmpA3
              cmpB3 bindPos3) := by
        refine reaches_cons v B hbdParRF
          (by conv_lhs => rw [logMachine_step_dfsUpKind0, hkb.1]; simp) ?_
        refine reaches_cons v B hbdParRF
          (by conv_lhs => rw [logMachine_step_dfsUpKind1, hkb.2.1]; simp) ?_
        exact Reaches.step hbdParRF (by rw [logMachine_step_dfsUpKind2, hkb.2.2]; simp) hbdSkR2
      have sSkR2 := reaches_skipTok v B hk_lt .toDfsUpFirst (canonicalEval B ctxR.qPrefix φ₂) true
        false true ck3 ri3 pw3 ai3 bks3 (tokOff ts kR) (tokOff ts kR) need4 (tokOff ts k)
        argPos3 cmpA3 cmpB3 bindPos3 hbdSkR2 (Or.inr (Or.inr (Or.inl rfl)))
      dsimp only at sSkR2
      have hneFirst : tokOff ts (k + 1) ≠ tokOff ts kR := by
        have hφ₁ : 1 ≤ φ₁.size := by cases φ₁ <;> simp <;> omega
        exact Nat.ne_of_lt (tokOff_strictMono (by omega) (Nat.le_of_lt hkR_lt))
      have hbdFirstR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts kR) (tokOff ts kR) (tokOff ts (k + 1)) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.1, hbdParRF.2.1,
         (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hbdParRF.2.2.2⟩
      have hbdDoneR : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts kR) (tokOff ts (k + 1)) need4 (tokOff ts k)
            argPos3 cmpA3 cmpB3 bindPos3) :=
        ⟨hbdParRF.2.2.2.2.1, hbdParRF.2.1,
         (by
         have hle : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
         rw [rQ_mkRegs]; omega), hbdParRF.2.2.2⟩
      have hskR2Ret := sSkR2.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp [ts, hneFirst]) hbdDoneR
      refine ⟨.toDfsUpFirst, true, false, true, ck3, ri3, pw3, ai3, bks3, tokOff ts kR,
        tokOff ts (k + 1), need4, tokOff ts k, argPos3, cmpA3, cmpB3, bindPos3, hbdDoneR, ?_⟩
      simpa [hv1, ctxR] using
        (((((htoSub.trans hsubEnter).trans hrightUp).trans hparR).trans sKindR).trans hskR2Ret)
    · -- Short-circuit `true || _ = true`!
      have hbdDone : RegsBounded (logMaxArity v) w.length
          (mkRegs (tokOff ts k) (tokOff ts (k + 1)) (tokOff ts (k + 1)) need2 (tokOff ts k)
            argPos1 cmpA1 cmpB1 bindPos1) :=
        ⟨hbdParLF.2.2.2.2.1, hbdParLF.2.1, hbdParLF.1, hbdParLF.2.2.2⟩
      simp only [ctxL, TreeCtx.qPrefix_orL, hv1] at htoFirstL
      have hdone := htoFirstL.trans_step (by
        conv_lhs => rw [logMachine_step_dfsUpFirst]; simp) hbdDone
      refine ⟨.toDfsUpFirst, true, false, true, ck1, ri1, pw1, ai1, bks1, tokOff ts (k + 1),
        tokOff ts (k + 1), need2, tokOff ts k, argPos1, cmpA1, cmpB1, bindPos1, hbdDone, ?_⟩
      simpa [hv1] using hdone

/-- **Lemma `lem:easy`** (`main.tex:287-293`): If `B` is any nonempty structure over a finite
relational vocabulary `v` such that no sentence breaks `∧` on `B` and no sentence breaks `∨` on
`B`, then `MC(B) ∈ L`. -/
theorem mem_L_MC_of_not_breaksAnd_not_breaksOr
    {L : Language.{0, 0}} (v : Vocabulary L)
    {B : Type*} [Nonempty B] [L.Structure B]
    (hAnd : ¬ BreaksAnd L B) (hOr : ¬ BreaksOr L B) :
    MC L B ∈ Cslib.Complexity.L (encPEFSentence v) := by
  classical
  let f : PEFSentence L → Bool := fun s => canonicalEval B [] s.formula
  refine ⟨f, ?_, fun s => ?_⟩
  · -- Prove `ComputableInLogSpace f (encPEFSentence v) encBool` via `logMachine`
    let M := logMachine v B
    have hreach : ∀ s : PEFSentence L,
        ∃ T : ℕ, M.halted (M.run (encPEFSentence v s) T) = true ∧
          M.finish (M.run (encPEFSentence v s) T) = encBool (f s) ∧
          ∀ t ≤ T, RegsBounded (logMaxArity v) (encPEFSentence v s).length
            (M.run (encPEFSentence v s) t).2 := by
      intro s
      have hbd0 : RegsBounded (logMaxArity v) (encPEFSentence v s).length (initLogRegs v) :=
        regsBounded_initLogRegs v (encPEFSentence v s).length
      obtain ⟨ret', b0', b1', bk', ck', ri', pw', ai', bks', p', q', need', best', argPos', cmpA',
        cmpB', bindPos', hbd1, hdfs⟩ :=
        reaches_dfs v B s.formula .root s.closed .toDfsDown false false false false false
          ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (fun _ => false)
          0 0 0 0 0 0 0 (List.replicate (logMaxArity v) 0) hbd0
      have sDone : Reaches v B (encPEFSentence v s)
          ((.dfsUp, ret', f s, b0', b1', bk', ck', ri', pw', ai', bks'),
            mkRegs 0 p' q' need' best' argPos' cmpA' cmpB' bindPos')
          ((.done, ret', f s, b0', b1', bk', ck', ri', pw', ai', bks'),
            mkRegs 0 p' q' need' best' argPos' cmpA' cmpB' bindPos') :=
        Reaches.step hbd1 (by rw [logMachine_step_dfsUp]; simp) hbd1
      obtain ⟨T, hT, hTb⟩ := hdfs.trans sDone
      change M.runFrom (encPEFSentence v s) M.init T = _ at hT
      refine ⟨T, ?_, ?_, hTb⟩
      · change M.halted (M.runFrom (encPEFSentence v s) M.init T) = true
        rw [hT, logMachine_halted_done]
      · change M.finish (M.runFrom (encPEFSentence v s) M.init T) = encBool (f s)
        rw [hT]; rfl
    let time : PEFSentence L → ℕ := fun s => Nat.find (hreach s |> fun ⟨T, hT, _⟩ => ⟨T, hT⟩)
    have hhalt : ∀ s, M.halted (M.run (encPEFSentence v s) (time s)) = true :=
      fun s => Nat.find_spec (hreach s |> fun ⟨T, hT, _⟩ => ⟨T, hT⟩)
    have hpre : ∀ s, ∀ t < time s, M.halted (M.run (encPEFSentence v s) t) = false :=
      fun s t ht => Bool.eq_false_iff.mpr (Nat.find_min _ ht)
    have htime_le : ∀ s, ∀ T, M.halted (M.run (encPEFSentence v s) T) = true → time s ≤ T :=
      fun s T hT => Nat.find_min' _ hT
    obtain ⟨c, hc⟩ := length_encLogState_le v
    refine M.computableInLogSpace (encS := encLogState v)
      (logMachine_query_inSpace v B)
      (logMachine_next_inSpace v B)
      (logMachine_emit_inSpace v B)
      (logMachine_halted_inSpace v B)
      (logMachine_finish_inSpace v B)
      time hhalt hpre (fun s => ?_) ⟨c, fun s t ht => ?_⟩
    · obtain ⟨T, hT, hfin, _⟩ := hreach s
      have hle := htime_le s T hT
      rw [QueryMachine.output_eq_finish_of_emit_nil _ _ (fun _ => rfl)]
      have hrunEq : M.run (encPEFSentence v s) T = M.run (encPEFSentence v s) (time s) :=
        M.run_eq_of_le (encPEFSentence v s) (hhalt s) hle
      rw [← hrunEq, hfin]
    · obtain ⟨T, hT, _, hTb⟩ := hreach s
      exact hc (encPEFSentence v s).length (M.run (encPEFSentence v s) t)
        (hTb t (ht.trans (htime_le s T hT)))
  · change s.Models B ↔ canonicalEval B [] s.formula = true
    exact models_applyPrefix_iff_canonicalEval hAnd hOr s.formula [] s.closed

end LogSpaceProof

end Papers.arxiv_2408_13840
