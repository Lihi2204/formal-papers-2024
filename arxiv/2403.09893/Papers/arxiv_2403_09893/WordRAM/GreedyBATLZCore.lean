module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.GreedyBATLZParams

/-!
# Unified Polymorphic Greedy BAT-LZ Loop Specification (`arXiv:2403.09893`, §4)

This module proves `greedyLoopProg_spec`: given any dynamic 5-sided geometric oracle
`(queryP, updateP)` (instantiated by both `Geom1` and `Geom2` in `GreedyBATLZ.lean`), the flat
single-loop Greedy BAT-LZ state machine `greedyLoopProg` halts in at most `4 * n` iterations with
`IsGreedyBATLZParse c T ps` written to `bOut` in `O(n * (L + max qCost uCost))` memory operations.

## Main results

* `greedyLoopProg_spec`: end-to-end correctness, frame, and memory-operation bound for
  `greedyLoopProg`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Loop Invariant and Mode-Step Lemmas -/

private theorem match_of_prefix_take {T : List ℕ} {i s ℓ : ℕ}
    (hi : i + ℓ ≤ T.length) (hpre : (T.drop i).take ℓ <+: T.drop s) :
    ∀ l < ℓ, T[i + l]? = T[s + l]? := by
  intro l hl
  have hlen : ((T.drop i).take ℓ).length = ℓ := by simp; omega
  have hl1 : l < ((T.drop i).take ℓ).length := by omega
  have hl2 : l < (T.drop s).length := lt_of_lt_of_le hl1 hpre.length_le
  rw [← List.getElem?_drop, ← List.getElem?_drop,
    List.getElem?_eq_getElem (by simp; omega : l < (T.drop i).length),
    List.getElem?_eq_getElem hl2, ← hpre.getElem hl1, List.getElem_take]

private theorem length_le_totalLen (ps : List (Phrase ℕ)) : ps.length ≤ totalLen ps := by
  induction ps with
  | nil => simp [totalLen_nil]
  | cons p ps ih =>
    rw [totalLen_cons]
    simp only [List.length_cons, Phrase.len_eq_copyLen_add_one]
    omega

private def GreedyModArea (gLo gHi : ℕ) (env : GreedyEnv) (a : ℕ) : Prop :=
  (gLo ≤ a ∧ a < gHi) ∨ (env.bC ≤ a ∧ a < env.bC + env.n) ∨
  (env.bOut ≤ a ∧ a < env.bOut + 3 * env.n + 1)

private def GreedyParsePrefixOk (c n : ℕ) (T : List ℕ) (ps : List (Phrase ℕ)) : Prop :=
  totalLen ps ≤ n ∧
  (∀ k (hk : k < ps.length), IsLeftwardPhraseAt T (phraseStart ps k) ps[k]) ∧
  (∀ k (hk : k < ps.length) (ℓ' : ℕ), phraseStart ps k + ℓ' < T.length →
    IsValidPrefix c T (chainLengths (ps.take k)) ℓ' → ℓ' ≤ ps[k].copyLen)

private def GreedyLoopInv {G : Type}
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (gLo gHi : ℕ) (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (st : GreedyState) (s : Memory.State) : Prop :=
  s.frontier = s₀.frontier ∧
  (∀ a, ¬GreedyModArea gLo gHi env a → s.mem a = s₀.mem a) ∧
  st.mode ≤ 3 ∧
  ∃ (ps : List (Phrase ℕ)) (C : List ℕ) (Dlist : List ℕ),
    GreedyParsePrefixOk env.c env.n T ps ∧
    C.length ≤ env.n ∧
    (∀ t (ht : t < C.length), s.mem (env.bC + t) = C[t]'ht) ∧
    (∀ x ∈ C, x ≤ env.c) ∧
    st.outCnt = ps.length ∧
    (∀ k (hk : k < ps.length),
      s.mem (env.bOut + 1 + 3 * k) = ps[k].source ∧
      s.mem (env.bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
      s.mem (env.bOut + 1 + 3 * k + 2) = ps[k].char) ∧
    GValid g sa (fun r => partialD env.c env.n C st.kPrime (sa.getD r 0)) s ∧
    (st.mode = 0 →
      st.i = totalLen ps ∧ st.i < env.n ∧ C = chainLengths ps ∧
      DArrayInv env.c env.n C Dlist st.kPrime ∧
      st.i + st.ell < env.n ∧ st.lIdx = 0 ∧
      st.lo ≤ st.hi ∧ st.hi ≤ env.n ∧
      (∀ r < env.n, (T.drop st.i).take st.ell <+: T.drop (sa.getD r 0) ↔
        st.lo ≤ r ∧ r < st.hi) ∧
      (st.ell = 0 → st.src = 0) ∧
      (0 < st.ell → st.src < st.i ∧
        (∀ l < st.ell, T[st.i + l]? = T[st.src + l]?) ∧
        (∀ l < st.ell, C.getD (st.src + l % (st.i - st.src)) 0 + 1 ≤ env.c))) ∧
    (st.mode = 1 →
      ∃ (ps0 : List (Phrase ℕ)) (p : Phrase ℕ),
        ps = ps0 ++ [p] ∧ p = ⟨st.src, st.ell, T.getD (st.i + st.ell) 0⟩ ∧
        st.i = totalLen ps0 ∧ st.i + st.ell < env.n ∧ st.lIdx ≤ st.ell ∧
        C = chainLengths ps0 ++ (List.range st.lIdx).map (fun l =>
          (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1) ∧
        DArrayInv env.c env.n C Dlist st.kPrime ∧
        (0 < st.ell → st.src < st.i ∧
          (∀ l < st.ell,
            (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1 ≤ env.c))) ∧
    (st.mode = 2 →
      ∃ (ps0 : List (Phrase ℕ)) (p : Phrase ℕ) (Cprev : List ℕ) (k0 : ℕ),
        ps = ps0 ++ [p] ∧ p = ⟨st.src, st.ell, T.getD (st.i + st.ell) 0⟩ ∧
        st.i = totalLen ps0 ∧ st.i + st.ell < env.n ∧ 1 ≤ st.lIdx ∧ st.lIdx ≤ st.ell ∧
        st.tCur = st.i + (st.lIdx - 1) ∧
        Cprev = chainLengths ps0 ++ (List.range (st.lIdx - 1)).map (fun l =>
          (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1) ∧
        C = Cprev ++ [env.c] ∧
        DArrayInv env.c env.n Cprev Dlist k0 ∧ k0 ≤ st.kPrime ∧ st.kPrime ≤ st.tCur ∧
        0 < st.ell ∧ st.src < st.i ∧
        (chainLengths ps0).getD (st.src + (st.lIdx - 1) % (st.i - st.src)) 0 + 1 = env.c ∧
        (∀ l < st.ell,
          (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1 ≤ env.c)) ∧
    (st.mode = 3 →
      st.i = env.n ∧ totalLen ps = env.n ∧ C = chainLengths ps)

private def GreedyStepPost {G : Type} (w : ℕ)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (st : GreedyState) (s : Memory.State) : Prop :=
  let p := greedyStepProg queryP updateP ((env, g), st)
  let st1 := (Memory.spec 0).clientResult s p
  let s1 := (Memory.spec 0).clientState s p
  GreedyStepSafe queryP QSafe USafe w ((env, g), st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 4 * (env.L + 1) + max qCost uCost + 4 ∧
    GreedyLoopInv GValid gLo gHi env g T sa s₀ st1 s1 ∧
    (st1.mode < 3 → greedyProgress st < greedyProgress st1)

private theorem greedyProgress_lt_four_n {G : Type}
    {GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop}
    {gLo gHi : ℕ} {env : GreedyEnv} {g : G} {T sa : List ℕ} {s₀ : Memory.State}
    {st : GreedyState} {s : Memory.State}
    (hInv : GreedyLoopInv GValid gLo gHi env g T sa s₀ st s) (hlt3 : st.mode < 3) :
    greedyProgress st < 4 * env.n := by
  rcases hInv with ⟨_, _, _, ps, C, _, hpok, _, _, _, hout, _, _, hm0, hm1, hm2, _⟩
  have hps_le : ps.length ≤ env.n := (length_le_totalLen ps).trans hpok.1
  rw [greedyProgress_eq_sum]
  rcases Nat.lt_or_eq_of_le (show st.mode ≤ 2 by omega) with hlt2 | h2
  · rcases Nat.lt_or_eq_of_le (show st.mode ≤ 1 by omega) with hlt1 | h1
    · have h0 : st.mode = 0 := by omega
      obtain ⟨_, _, _, hD, hiell, hlIdx, _⟩ := hm0 h0
      have hk : st.kPrime ≤ env.n := hD.k'_le.trans hD.prefix_le
      omega
    · obtain ⟨_, _, _, _, _, hiell, hlIdx, _, hD, _⟩ := hm1 h1
      have hk : st.kPrime ≤ env.n := hD.k'_le.trans hD.prefix_le
      omega
  · obtain ⟨_, _, _, _, _, _, _, hiell, _, hlIdx, htCur, _, _, _, _, hk2, _⟩ := hm2 h2
    omega

private theorem greedyEmit_ok {G : Type} {w : ℕ}
    {GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop}
    {gLo gHi : ℕ} {env : GreedyEnv} {g : G} {T sa : List ℕ} {s₀ sE : Memory.State}
    {st : GreedyState} {ps : List (Phrase ℕ)} {C Dlist : List ℕ}
    (hT_len : T.length = env.n)
    (hOut_fr : env.bOut + 3 * env.n + 1 ≤ s₀.frontier)
    (hdisj_gOut : gHi ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ gLo)
    (hdisj_COut : env.bC + env.n ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ env.bC)
    (hfit_fr : Fits w s₀.frontier) (hfit_3 : Fits w 3)
    (hiell : st.i + st.ell < env.n)
    (hfit_ch : Fits w (T[st.i + st.ell]'(by omega)))
    (hG_frame : ∀ D s₁ s₂, GValid g sa D s₁ → s₂.frontier = s₁.frontier →
      (∀ a, gLo ≤ a → a < gHi → s₂.mem a = s₁.mem a) → GValid g sa D s₂)
    (hpok : GreedyParsePrefixOk env.c env.n T ps)
    (hClen_le : C.length ≤ env.n) (hCbound : ∀ x ∈ C, x ≤ env.c)
    (hout : st.outCnt = ps.length)
    (hi_eq : st.i = totalLen ps) (hC_eq : C = chainLengths ps)
    (hDinv : DArrayInv env.c env.n C Dlist st.kPrime)
    (hlIdx0 : st.lIdx = 0)
    (hsrc0 : st.ell = 0 → st.src = 0)
    (hsrc_pos : 0 < st.ell → st.src < st.i ∧
      (∀ l < st.ell, T[st.i + l]? = T[st.src + l]?) ∧
      (∀ l < st.ell, C.getD (st.src + l % (st.i - st.src)) 0 + 1 ≤ env.c))
    (hsEfr : sE.frontier = s₀.frontier)
    (hsEframe : ∀ a, ¬GreedyModArea gLo gHi env a → sE.mem a = s₀.mem a)
    (hsEC : ∀ t (ht : t < C.length), sE.mem (env.bC + t) = C[t]'ht)
    (hsEOut : ∀ k (hk : k < ps.length),
      sE.mem (env.bOut + 1 + 3 * k) = ps[k].source ∧
      sE.mem (env.bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
      sE.mem (env.bOut + 1 + 3 * k + 2) = ps[k].char)
    (hsEG : GValid g sa (fun r => partialD env.c env.n C st.kPrime (sa.getD r 0)) sE)
    (hmax_ell : ∀ ℓ' > st.ell, st.i + ℓ' < T.length → ¬IsValidPrefix env.c T C ℓ') :
    let ch := T[st.i + st.ell]'(by omega)
    let pE := greedyEmitStep ((env, st), ch)
    GreedyEmitSafe w ((env, st), ch) sE ∧
      (Memory.spec w).ValidHistory sE ((Memory.spec w).clientHistory sE pE) ∧
      memoryCost pE sE ≤ 3 ∧
      GreedyLoopInv GValid gLo gHi env g T sa s₀
        ((Memory.spec 0).clientResult sE pE) ((Memory.spec 0).clientState sE pE) ∧
      (((Memory.spec 0).clientResult sE pE).mode < 3 →
        greedyProgress st < greedyProgress ((Memory.spec 0).clientResult sE pE)) := by
  have hfit1 : Fits w 1 := hfit_3.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hT_ch_getD : T.getD (st.i + st.ell) 0 = T[st.i + st.ell]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  set ch := T[st.i + st.ell]'(by omega)
  set oBase := env.bOut + 1 + 3 * st.outCnt
  have hps_lt_n : ps.length < env.n := by
    have := length_le_totalLen ps; omega
  have ho_fr : oBase + 2 < sE.frontier := by omega
  have hfit_src : Fits w st.src := by
    rcases Nat.eq_zero_or_pos st.ell with hell0 | hell_pos
    · rw [hsrc0 hell0]; exact hfit0
    · have := (hsrc_pos hell_pos).1; exact hfit_fr.of_le (by omega)
  have hfit_ell : Fits w st.ell := hfit_fr.of_le (by omega)
  have hsEmit : GreedyEmitSafe w ((env, st), ch) sE := by
    rw [greedyEmitSafe_iff]; dsimp only
    exact ⟨hfit0, hfit1, hfit_3, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
  have hvEmit : (Memory.spec w).ValidHistory sE
      ((Memory.spec w).clientHistory sE (greedyEmitStep ((env, st), ch))) := by
    rw [greedyEmitStep_eq_bind]; dsimp only
    exact validHistory_write_bind (by omega) hfit_src
      (validHistory_write_bind (by dsimp only; omega) hfit_ell
        (validHistory_write_bind (by dsimp only; omega) hfit_ch (validHistory_pure w _ _)))
  have hmcEmit : memoryCost (greedyEmitStep ((env, st), ch)) sE ≤ 3 := by
    rw [greedyEmitStep_eq_bind]; dsimp only
    exact memoryCost_write_bind_le (k := 2) fun _ _ =>
      memoryCost_write_bind_le (k := 1) fun _ _ =>
        memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  set st1 : GreedyState :=
    ⟨1, st.i, st.ell, st.src, st.lo, st.hi, 0, st.kPrime, st.tCur, st.outCnt + 1⟩
  set s1 := (Memory.spec 0).clientState sE (greedyEmitStep ((env, st), ch))
  have hresE : (Memory.spec 0).clientResult sE (greedyEmitStep ((env, st), ch)) = st1 := by
    rw [greedyEmitStep_eq_bind]; dsimp only
    rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  have hs1_eq : s1 = ⟨Function.update (Function.update (Function.update sE.mem
      oBase st.src) (oBase + 1) st.ell) (oBase + 2) ch, sE.frontier⟩ := by
    dsimp only [s1]; rw [greedyEmitStep_eq_bind]; dsimp only
    rw [clientState_bind, clientState_write, clientState_bind, clientState_write,
      clientState_bind, clientState_write, clientState_pure]
  have hs1_frame_out : ∀ a, ¬(oBase ≤ a ∧ a ≤ oBase + 2) → s1.mem a = sE.mem a := by
    intro a ha; rw [hs1_eq]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  set pNew : Phrase ℕ := ⟨st.src, st.ell, ch⟩
  have hp_left : IsLeftwardPhraseAt T st.i pNew := by
    refine ⟨by simp [pNew, Phrase.len_eq_copyLen_add_one]; omega,
      by simp [pNew, ch, List.getElem?_eq_getElem (by omega : st.i + st.ell < T.length)],
      fun h => (hsrc_pos h).1, fun l hl => (hsrc_pos (by dsimp only [pNew] at hl; omega)).2.1 l hl⟩
  have hpok' : GreedyParsePrefixOk env.c env.n T (ps ++ [pNew]) := by
    have htot' : totalLen (ps ++ [pNew]) = totalLen ps + pNew.len := by
      rw [totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
    refine ⟨by simp [pNew, Phrase.len_eq_copyLen_add_one] at htot' ⊢; omega, fun k hk => ?_,
      fun k hk ℓ' hlt' hvld => ?_⟩
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < ps.length
      · rw [List.getElem_append_left hkl]
        have hst : phraseStart (ps ++ [pNew]) k = phraseStart ps k := by
          rw [phraseStart_eq_totalLen_take, phraseStart_eq_totalLen_take,
            List.take_append_of_le_length (by omega)]
        rw [hst]; exact hpok.2.1 k hkl
      · have hke : k = ps.length := by omega
        subst hke
        have hget : (ps ++ [pNew])[ps.length]'(by simp) = pNew := by simp
        rw [hget]
        have hst : phraseStart (ps ++ [pNew]) ps.length = st.i := by
          rw [phraseStart_eq_totalLen_take, List.take_left, hi_eq]
        rw [hst]; exact hp_left
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < ps.length
      · rw [List.getElem_append_left hkl]
        have htk : (ps ++ [pNew]).take k = ps.take k :=
          List.take_append_of_le_length (by omega)
        have hst : phraseStart (ps ++ [pNew]) k = phraseStart ps k := by
          rw [phraseStart_eq_totalLen_take, phraseStart_eq_totalLen_take, htk]
        rw [htk] at hvld; rw [hst] at hlt'
        exact hpok.2.2 k hkl ℓ' hlt' hvld
      · have hke : k = ps.length := by omega
        subst hke
        have hget : (ps ++ [pNew])[ps.length]'(by simp) = pNew := by simp
        rw [hget]
        have htk : (ps ++ [pNew]).take ps.length = ps := List.take_left
        have hst : phraseStart (ps ++ [pNew]) ps.length = st.i := by
          rw [phraseStart_eq_totalLen_take, htk, hi_eq]
        rw [htk, ← hC_eq] at hvld; rw [hst] at hlt'
        by_contra hgt
        exact hmax_ell ℓ' (by dsimp only [pNew] at hgt; omega) hlt' hvld
  refine ⟨hsEmit, hvEmit, hmcEmit, ?_, ?_⟩
  · rw [hresE]
    change GreedyLoopInv GValid gLo gHi env g T sa s₀ st1 s1
    refine ⟨by rw [hs1_eq]; exact hsEfr, fun a ha => ?_, by dsimp only [st1]; omega,
      ps ++ [pNew], C, Dlist, hpok', hClen_le, fun t ht => ?_, hCbound,
      by simp [st1, hout], fun k hk => ?_, ?_,
      fun h => by dsimp only [st1] at h; omega, fun _ => ?_,
      fun h => by dsimp only [st1] at h; omega, fun h => by dsimp only [st1] at h; omega⟩
    · rw [hs1_frame_out a (by dsimp only [GreedyModArea] at ha; omega)]; exact hsEframe a ha
    · rw [hs1_frame_out _ (by omega)]; exact hsEC t ht
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < ps.length
      · rw [List.getElem_append_left hkl]
        rw [hs1_frame_out _ (by omega), hs1_frame_out _ (by omega),
          hs1_frame_out _ (by omega)]
        exact hsEOut k hkl
      · have hke : k = ps.length := by omega
        subst hke
        have hget : (ps ++ [pNew])[ps.length]'(by simp) = pNew := by simp
        rw [hget, hs1_eq]; dsimp only [pNew, oBase]
        rw [← hout]
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_self]
        · rw [Function.update_self]
    · exact hG_frame _ sE s1 hsEG (by rw [hs1_eq]) fun a h1 h2 =>
        hs1_frame_out a (by omega)
    · dsimp only [st1]
      refine ⟨ps, pNew, rfl, by rw [hT_ch_getD], hi_eq, hiell, Nat.zero_le _,
        by simp [hC_eq], hDinv, fun hpos => ⟨(hsrc_pos hpos).1,
          by rw [← hC_eq]; exact (hsrc_pos hpos).2.2⟩⟩
  · rw [hresE]; intro _; simp only [greedyProgress_eq_sum, st1]; omega

private theorem greedyStep_mode0 {G : Type} {w : ℕ}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (hT_len : T.length = env.n) (hL_le : env.n ≤ 2 ^ env.L)
    (hT_fr : env.bT + env.n ≤ s₀.frontier) (hSA_fr : env.bSA + env.n ≤ s₀.frontier)
    (hOut_fr : env.bOut + 3 * env.n + 1 ≤ s₀.frontier)
    (hT_mem : memSlice s₀.mem env.bT env.n = T) (hSA_mem : memSlice s₀.mem env.bSA env.n = sa)
    (hsa : IsSuffixArray T sa)
    (hdisj_gT : gHi ≤ env.bT ∨ env.bT + env.n ≤ gLo)
    (hdisj_gSA : gHi ≤ env.bSA ∨ env.bSA + env.n ≤ gLo)
    (hdisj_gC : gHi ≤ env.bC ∨ env.bC + env.n ≤ gLo)
    (hdisj_gOut : gHi ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ gLo)
    (hdisj_CT : env.bC + env.n ≤ env.bT ∨ env.bT + env.n ≤ env.bC)
    (hdisj_CSA : env.bC + env.n ≤ env.bSA ∨ env.bSA + env.n ≤ env.bC)
    (hdisj_COut : env.bC + env.n ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ env.bC)
    (hdisj_OutT : env.bOut + 3 * env.n + 1 ≤ env.bT ∨ env.bT + env.n ≤ env.bOut)
    (hdisj_OutSA : env.bOut + 3 * env.n + 1 ≤ env.bSA ∨ env.bSA + env.n ≤ env.bOut)
    (hfit_fr : Fits w s₀.frontier) (hfit_2n : Fits w (2 * env.n))
    (hfit_3 : Fits w 3) (hfit_T : ∀ k < env.n, Fits w (s₀.mem (env.bT + k)))
    (hG_frame : ∀ D s₁ s₂, GValid g sa D s₁ → s₂.frontier = s₁.frontier →
      (∀ a, gLo ≤ a → a < gHi → s₂.mem a = s₁.mem a) → GValid g sa D s₂)
    (hQ_spec : ∀ (D : ℕ → ℕ) (q : GeomQuery) (s : Memory.State),
      GValid g sa D s → s.frontier = s₀.frontier →
      q.x1 ≤ q.x2 → q.x2 ≤ env.n → q.y2 ≤ 2 ^ env.L → q.ell ≤ env.n →
      let p := queryP (g, q)
      let res := (Memory.spec 0).clientResult s p
      let s' := (Memory.spec 0).clientState s p
      QSafe w (g, q) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
        memoryCost p s ≤ qCost ∧
        s'.frontier = s.frontier ∧
        (∀ a, ¬(gLo ≤ a ∧ a < gHi) → s'.mem a = s.mem a) ∧
        GValid g sa D s' ∧
        (res.1 = 0 ∨ res.1 = 1) ∧
        (res.1 = 1 → ∃ (j : ℕ) (hj : j < sa.length), q.x1 ≤ j ∧ j < q.x2 ∧
          sa[j] = res.2 ∧ q.y1 ≤ res.2 ∧ res.2 < q.y2 ∧ q.ell ≤ D j) ∧
        ((∃ (j : ℕ) (hj : j < sa.length), q.x1 ≤ j ∧ j < q.x2 ∧
          q.y1 ≤ sa[j] ∧ sa[j] < q.y2 ∧ q.ell ≤ D j) → res.1 = 1))
    (st : GreedyState) (s : Memory.State)
    (hInv : GreedyLoopInv GValid gLo gHi env g T sa s₀ st s) (h0 : st.mode = 0) :
    GreedyStepPost w queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀ st s := by
  have hfit2 : Fits w 2 := hfit_3.of_le (by decide)
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hsalen : sa.length = env.n := by rw [hsa.length_eq, hT_len]
  have hsa_lt : ∀ (r : ℕ) (hr : r < env.n), sa[r]'(by omega) < env.n := fun r hr => by
    rw [← hT_len]; exact hsa.getElem_lt (by omega)
  rcases hInv with ⟨hsfr, hsframe, _, ps, C, Dlist, hpok, hClen_le, hCmem, hCbound,
    hout, hOutMem, hGval, hm0, hm1, hm2, hm3⟩
  clear hm1 hm2 hm3
  obtain ⟨hi_eq, hi_lt, hC_eq, hDinv, hiell, hlIdx0, hlo_hi, hhi_n, hiv_spec,
    hsrc0, hsrc_pos⟩ := hm0 h0
  clear hm0
  have hnot_T : ∀ k < env.n, ¬GreedyModArea gLo gHi env (env.bT + k) := fun k hk => by
    dsimp only [GreedyModArea]; omega
  have hnot_SA : ∀ k < env.n, ¬GreedyModArea gLo gHi env (env.bSA + k) := fun k hk => by
    dsimp only [GreedyModArea]; omega
  have hT_eq : memSlice s.mem env.bT env.n = T := by
    rw [← hT_mem]; exact memSlice_congr fun k hk => hsframe _ (hnot_T k hk)
  have hSA_eq : memSlice s.mem env.bSA env.n = sa := by
    rw [← hSA_mem]; exact memSlice_congr fun k hk => hsframe _ (hnot_SA k hk)
  have hT_get : ∀ k (hk : k < env.n), s.mem (env.bT + k) = T[k]'(by omega) := fun k hk => by
    have h1 := getElem_memSlice s.mem env.bT env.n k (by simp [hk])
    simpa [hT_eq] using h1.symm
  have hSA_get : ∀ r (hr : r < env.n), s.mem (env.bSA + r) = sa[r]'(by omega) := fun r hr => by
    have h1 := getElem_memSlice s.mem env.bSA env.n r (by simp [hr])
    simpa [hSA_eq] using h1.symm
  have hC_len : C.length = st.i := by rw [hC_eq, length_chainLengths, hi_eq]
  have hps_le_n : ps.length ≤ env.n := (length_le_totalLen ps).trans hpok.1
  have hnot_gC : ∀ t < C.length, ¬(gLo ≤ env.bC + t ∧ env.bC + t < gHi) := fun t ht => by omega
  have hnot_gOut : ∀ k < ps.length, ∀ off ≤ 2,
      ¬(gLo ≤ env.bOut + 1 + 3 * k + off ∧ env.bOut + 1 + 3 * k + off < gHi) :=
    fun k hk off hoff => by omega
  have hT_ch_fr : env.bT + (st.i + st.ell) < s.frontier := by omega
  have hT_ch_eq : s.mem (env.bT + (st.i + st.ell)) = T[st.i + st.ell]'(by omega) :=
    hT_get (st.i + st.ell) hiell
  have hfit_ch : Fits w (T[st.i + st.ell]'(by omega)) := by
    rw [← hT_ch_eq, hsframe _ (hnot_T _ hiell)]; exact hfit_T _ hiell
  by_cases hlt_n : st.i + st.ell + 1 < env.n
  · have hre_spec :
        let ch := T[st.i + st.ell]'(by omega)
        let re : RefineEnv := ⟨env.n, env.bT, env.bSA, st.ell, ch⟩
        let pr := refineSARangeProg ((re, ⟨st.lo, st.hi⟩), env.L)
        let res := (Memory.spec 0).clientResult s pr
        RefineSafe w ((re, ⟨st.lo, st.hi⟩), env.L) s ∧
          (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s pr) ∧
          memoryCost pr s ≤ 4 * (env.L + 1) ∧
          (Memory.spec 0).clientState s pr = s ∧
          res.lo ≤ res.hi ∧ res.hi ≤ env.n ∧
          (∀ r < env.n, (T.drop st.i).take (st.ell + 1) <+: T.drop (sa.getD r 0) ↔
            res.lo ≤ r ∧ r < res.hi) := by
      have hp_len : ((T.drop st.i).take st.ell).length = st.ell := by simp; omega
      have htake_succ : (T.drop st.i).take st.ell ++ [T[st.i + st.ell]'(by omega)] =
          (T.drop st.i).take (st.ell + 1) := by
        rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; simp
      have hres := refineSARangeProg_spec (w := w)
        ⟨env.n, env.bT, env.bSA, st.ell, T[st.i + st.ell]'(by omega)⟩ ⟨st.lo, st.hi⟩ env.L s
        ((T.drop st.i).take st.ell) (by dsimp only; omega) (by dsimp only; omega)
        (by rw [hT_eq, hSA_eq]; exact hsa) hp_len ⟨hlo_hi, hhi_n⟩ (fun r hr => by
          dsimp only at hr
          rw [hT_eq, hSA_get r hr]
          have hgetD : sa.getD r 0 = sa[r]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [← hgetD]; exact hiv_spec r hr)
        (by dsimp only; omega) (hsfr.symm ▸ hfit_fr) (hfit_2n.of_le (by dsimp only; omega)) hfit2
      refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
        fun r hr => ?_⟩
      have h1 := hres.2.2.2.2.2.2 r hr
      rw [hT_eq, hSA_get r hr, htake_succ] at h1
      have hgetD : sa.getD r 0 = sa[r]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rwa [hgetD]
    obtain ⟨hsRef, hvRef, hmcRef, hstRef, hiv'_lo, hiv'_hi, hiv'_spec⟩ := hre_spec
    set ch := T[st.i + st.ell]'(by omega)
    set iv' := (Memory.spec 0).clientResult s
      (refineSARangeProg ((⟨env.n, env.bT, env.bSA, st.ell, ch⟩, ⟨st.lo, st.hi⟩), env.L))
    have hprep_res : (Memory.spec 0).clientResult s (greedyMode0Prep (env, st)) = (ch, iv') := by
      rw [greedyMode0Prep_eq_bind]; dsimp only
      rw [clientResult_bind, clientState_read, clientResult_read, hT_ch_eq,
        clientResult_bind, clientResult_pure]
    have hprep_st : (Memory.spec 0).clientState s (greedyMode0Prep (env, st)) = s := by
      rw [greedyMode0Prep_eq_bind]; dsimp only
      rw [clientState_bind, clientState_read, clientResult_read, hT_ch_eq,
        clientState_bind, hstRef, clientState_pure]
    have hprep_safe : GreedyMode0PrepSafe w (env, st) s := by
      rw [greedyMode0PrepSafe_iff]; dsimp only
      refine ⟨hfit_fr.of_le (by omega), ?_⟩
      rw [hT_ch_eq]; exact hsRef
    have hprep_vh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (greedyMode0Prep (env, st))) := by
      rw [greedyMode0Prep_eq_bind]; dsimp only
      refine validHistory_read_bind hT_ch_fr ?_
      rw [hT_ch_eq]
      exact validHistory_bind_step hvRef (validHistory_pure w _ _)
    have hprep_mc : memoryCost (greedyMode0Prep (env, st)) s ≤ 4 * (env.L + 1) + 1 := by
      rw [greedyMode0Prep_eq_bind]; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hT_ch_eq,
        memoryCost_bind', memoryCost_pure]; omega
    set q : GeomQuery := ⟨iv'.lo, iv'.hi, 0, st.i, st.ell + 1⟩
    obtain ⟨hsQ, hvQ, hmcQ, hfrQ, hframeQ, hGQ, _, hQhit, hQcomp⟩ :=
      hQ_spec (fun r => partialD env.c env.n C st.kPrime (sa.getD r 0)) q s hGval hsfr
        hiv'_lo hiv'_hi (by dsimp only [q]; omega) (by dsimp only [q]; omega)
    set qRes := (Memory.spec 0).clientResult s (queryP (g, q))
    set sQ := (Memory.spec 0).clientState s (queryP (g, q))
    by_cases hhit : qRes.1 = 1
    · obtain ⟨j, hj, hj1, hj2, hsa_j, _, hj_lt_i, hj_d⟩ := hQhit hhit
      dsimp only [q] at hj1 hj2 hj_lt_i hj_d
      have hj_getD : sa.getD j 0 = sa[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hsrc_lt_n : qRes.2 < env.n := by omega
      have hpre_src : (T.drop st.i).take (st.ell + 1) <+: T.drop qRes.2 := by
        rw [← hsa_j, ← hj_getD]; exact (hiv'_spec j (by omega)).mpr ⟨hj1, hj2⟩
      have hmatch' : ∀ l < st.ell + 1, T[st.i + l]? = T[qRes.2 + l]? :=
        match_of_prefix_take (by omega) hpre_src
      have hd_eq : partialD env.c env.n C st.kPrime (sa.getD j 0) =
          distToCBounded env.c env.n C qRes.2 := by
        rw [hj_getD, hsa_j]; exact partialD_eq_distToCBounded hDinv hsrc_lt_n
      rw [hd_eq] at hj_d
      have hchain' : ∀ l < st.ell + 1, C.getD (qRes.2 + l % (st.i - qRes.2)) 0 + 1 ≤ env.c := by
        rw [← hC_len]
        exact (chain_bound_iff_forall_lt (by omega)).mpr
          ((le_distToC_iff hCbound).mp ((le_distToCBounded_iff (by omega)).mp hj_d))
      set st1 : GreedyState :=
        ⟨0, st.i, st.ell + 1, qRes.2, iv'.lo, iv'.hi, 0, st.kPrime, st.tCur, st.outCnt⟩
      have hstep_eq := (greedyStepProg_of_mode0 queryP updateP (x := ((env, g), st)) h0).trans
        (greedyMode0Step_of_lt queryP (x := ((env, g), st)) hlt_n)
      have hres0 : (Memory.spec 0).clientResult s (greedyStepProg queryP updateP ((env, g), st)) =
          st1 := by
        rw [hstep_eq, clientResult_bind, hprep_st, hprep_res, clientResult_bind]
        dsimp only [q] at hhit ⊢; rw [ite_eq_left hhit, clientResult_pure]
      have hst0 : (Memory.spec 0).clientState s (greedyStepProg queryP updateP ((env, g), st)) =
          sQ := by
        rw [hstep_eq, clientState_bind, hprep_st, hprep_res, clientState_bind]
        dsimp only [q] at hhit ⊢; rw [ite_eq_left hhit, clientState_pure]
      refine ⟨(greedyStepSafe_of_mode0 queryP QSafe USafe h0).mpr ⟨hfit0, hfit1, ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · rw [greedyMode0Safe_of_lt queryP QSafe hlt_n]
        dsimp only; rw [hprep_res, hprep_st]
        exact ⟨hfit0, hfit1, hfit_fr.of_le (by omega), hprep_safe, hsQ, fun h => absurd hhit h⟩
      · rw [hstep_eq]
        refine validHistory_bind_step hprep_vh ?_
        rw [hprep_st, hprep_res]
        refine validHistory_bind_step hvQ ?_
        dsimp only [q] at hhit ⊢; rw [ite_eq_left hhit]; exact validHistory_pure w _ _
      · rw [hstep_eq, memoryCost_bind', hprep_st, hprep_res, memoryCost_bind']
        dsimp only [q] at hhit ⊢; rw [ite_eq_left hhit, memoryCost_pure, Nat.add_zero]
        exact le_trans (Nat.add_le_add hprep_mc hmcQ) (by omega)
      · rw [hres0, hst0]
        refine ⟨hfrQ.trans hsfr, fun a ha => ?_, by dsimp only [st1]; omega,
          ps, C, Dlist, hpok, hClen_le, fun t ht => ?_, hCbound, hout, fun k hk => ?_, hGQ,
          fun _ => ⟨hi_eq, hi_lt, hC_eq, hDinv, hlt_n, rfl, hiv'_lo, hiv'_hi, hiv'_spec,
            fun h => by dsimp only [st1] at h; omega, fun _ => ⟨hj_lt_i, hmatch', hchain'⟩⟩,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega⟩
        · rw [hframeQ a (fun h => ha (Or.inl h))]; exact hsframe a ha
        · rw [hframeQ _ (hnot_gC t ht)]; exact hCmem t ht
        · rw [hframeQ _ (by simpa using hnot_gOut k hk 0 (by decide)),
            hframeQ _ (hnot_gOut k hk 1 (by decide)), hframeQ _ (hnot_gOut k hk 2 (by decide))]
          exact hOutMem k hk
      · rw [hres0]; intro _; simp only [greedyProgress_eq_sum, st1]; omega
    · have hnot_v1 : ¬IsValidPrefix env.c T C (st.ell + 1) := by
        intro hv1
        have hbound1 : C.length + (st.ell + 1) ≤ T.length := by omega
        obtain ⟨j, hj, hj_rng, hj_lt, hj_d⟩ :=
          (observation_grid_3d_iff hsa hCbound (Nat.succ_pos _) hbound1).mp hv1
        have hsearch_eq := refineSARange_eq_search hsa (i := st.i) (d := st.ell) (by omega)
          hiv'_lo (by rw [hT_len]; exact hiv'_hi) (fun r hr => by
            have hgetD : sa.getD r 0 = sa[r]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [← hgetD]; exact hiv'_spec r (by omega))
        rw [hC_len] at hj_rng hj_lt
        have hj_getD : sa.getD j 0 = sa[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hd_eq : partialD env.c env.n C st.kPrime (sa.getD j 0) =
            distToCBounded env.c T.length C (sa[j]'hj) := by
          rw [hj_getD, hT_len]
          exact partialD_eq_distToCBounded hDinv (hsa_lt j (by omega))
        have h1 := hQcomp ⟨j, hj, by dsimp only [q]; rw [hsearch_eq.1]; exact hj_rng.1,
          by dsimp only [q]; rw [hsearch_eq.2]; exact hj_rng.2, Nat.zero_le _, hj_lt,
          by dsimp only [q]; rw [hd_eq]; exact hj_d⟩
        exact hhit h1
      have hmax_ell : ∀ ℓ' > st.ell, st.i + ℓ' < T.length → ¬IsValidPrefix env.c T C ℓ' :=
        fun ℓ' hℓ' _ hv' => hnot_v1 (isValidPrefix_mono (by omega) hv')
      obtain ⟨hsEm, hvEm, hmcEm, hInvEm, hprogEm⟩ :=
        greedyEmit_ok (GValid := GValid) (gLo := gLo) (gHi := gHi) (env := env) (g := g)
          (T := T) (sa := sa) (s₀ := s₀) (sE := sQ) (st := st) (ps := ps) (C := C)
          (Dlist := Dlist) hT_len hOut_fr hdisj_gOut hdisj_COut hfit_fr hfit_3 hiell hfit_ch
          hG_frame hpok hClen_le hCbound hout hi_eq hC_eq hDinv hlIdx0 hsrc0 hsrc_pos
          (hfrQ.trans hsfr)
          (fun a ha => by rw [hframeQ a (fun h => ha (Or.inl h))]; exact hsframe a ha)
          (fun t ht => by rw [hframeQ _ (hnot_gC t ht)]; exact hCmem t ht)
          (fun k hk => by
            rw [hframeQ _ (by simpa using hnot_gOut k hk 0 (by decide)),
              hframeQ _ (hnot_gOut k hk 1 (by decide)), hframeQ _ (hnot_gOut k hk 2 (by decide))]
            exact hOutMem k hk)
          hGQ hmax_ell
      have hstep_eq := (greedyStepProg_of_mode0 queryP updateP (x := ((env, g), st)) h0).trans
        (greedyMode0Step_of_lt queryP (x := ((env, g), st)) hlt_n)
      have hres0 : (Memory.spec 0).clientResult s (greedyStepProg queryP updateP ((env, g), st)) =
          (Memory.spec 0).clientResult sQ (greedyEmitStep ((env, st), ch)) := by
        rw [hstep_eq, clientResult_bind, hprep_st, hprep_res, clientResult_bind]
        dsimp only [q] at hhit ⊢; rw [ite_eq_right hhit]
      have hst0 : (Memory.spec 0).clientState s (greedyStepProg queryP updateP ((env, g), st)) =
          (Memory.spec 0).clientState sQ (greedyEmitStep ((env, st), ch)) := by
        rw [hstep_eq, clientState_bind, hprep_st, hprep_res, clientState_bind]
        dsimp only [q] at hhit ⊢; rw [ite_eq_right hhit]
      refine ⟨(greedyStepSafe_of_mode0 queryP QSafe USafe h0).mpr ⟨hfit0, hfit1, ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · rw [greedyMode0Safe_of_lt queryP QSafe hlt_n]
        dsimp only; rw [hprep_res, hprep_st]
        exact ⟨hfit0, hfit1, hfit_fr.of_le (by omega), hprep_safe, hsQ, fun _ => hsEm⟩
      · rw [hstep_eq]
        refine validHistory_bind_step hprep_vh ?_
        rw [hprep_st, hprep_res]
        refine validHistory_bind_step hvQ ?_
        dsimp only [q] at hhit ⊢; rw [ite_eq_right hhit]; exact hvEm
      · rw [hstep_eq, memoryCost_bind', hprep_st, hprep_res, memoryCost_bind']
        dsimp only [q] at hhit ⊢; rw [ite_eq_right hhit]
        exact le_trans (Nat.add_le_add hprep_mc (Nat.add_le_add hmcQ hmcEm)) (by omega)
      · rw [hres0, hst0]; exact hInvEm
      · rw [hres0]; exact hprogEm
  · have hmax_ell : ∀ ℓ' > st.ell, st.i + ℓ' < T.length → ¬IsValidPrefix env.c T C ℓ' :=
      fun ℓ' hℓ' hlt' _ => by omega
    obtain ⟨hsEm, hvEm, hmcEm, hInvEm, hprogEm⟩ :=
      greedyEmit_ok (GValid := GValid) (gLo := gLo) (gHi := gHi) (env := env) (g := g)
        (T := T) (sa := sa) (s₀ := s₀) (sE := s) (st := st) (ps := ps) (C := C)
        (Dlist := Dlist) hT_len hOut_fr hdisj_gOut hdisj_COut hfit_fr hfit_3 hiell hfit_ch
        hG_frame hpok hClen_le hCbound hout hi_eq hC_eq hDinv hlIdx0 hsrc0 hsrc_pos
        hsfr hsframe hCmem hOutMem hGval hmax_ell
    have hstep_eq := (greedyStepProg_of_mode0 queryP updateP (x := ((env, g), st)) h0).trans
      (greedyMode0Step_of_ge queryP (x := ((env, g), st)) hlt_n)
    have hres0 : (Memory.spec 0).clientResult s (greedyStepProg queryP updateP ((env, g), st)) =
        (Memory.spec 0).clientResult s
          (greedyEmitStep ((env, st), T[st.i + st.ell]'(by omega))) := by
      rw [hstep_eq, clientResult_bind, clientState_read, clientResult_read, hT_ch_eq]
    have hst0 : (Memory.spec 0).clientState s (greedyStepProg queryP updateP ((env, g), st)) =
        (Memory.spec 0).clientState s
          (greedyEmitStep ((env, st), T[st.i + st.ell]'(by omega))) := by
      rw [hstep_eq, clientState_bind, clientState_read, clientResult_read, hT_ch_eq]
    refine ⟨(greedyStepSafe_of_mode0 queryP QSafe USafe h0).mpr ⟨hfit0, hfit1, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [greedyMode0Safe_of_ge queryP QSafe hlt_n]; dsimp only; rw [hT_ch_eq]
      exact ⟨hfit0, hfit1, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hsEm⟩
    · rw [hstep_eq]
      refine validHistory_read_bind hT_ch_fr ?_
      rw [hT_ch_eq]; exact hvEm
    · rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        hT_ch_eq]
      exact le_trans (Nat.add_le_add_left hmcEm 1) (by omega)
    · rw [hres0, hst0]; exact hInvEm
    · rw [hres0]; exact hprogEm

private theorem greedyStep_mode1 {G : Type} {w : ℕ}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (hc : 0 < env.c)
    (hC_fr : env.bC + env.n ≤ s₀.frontier)
    (hdisj_gC : gHi ≤ env.bC ∨ env.bC + env.n ≤ gLo)
    (hdisj_COut : env.bC + env.n ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ env.bC)
    (hfit_fr : Fits w s₀.frontier) (hfit_c : Fits w env.c) (hfit_3 : Fits w 3)
    (hG_frame : ∀ D s₁ s₂, GValid g sa D s₁ → s₂.frontier = s₁.frontier →
      (∀ a, gLo ≤ a → a < gHi → s₂.mem a = s₁.mem a) → GValid g sa D s₂)
    (hG_congr : ∀ D₁ D₂ s, GValid g sa D₁ s → (∀ r < sa.length, D₁ r = D₂ r) →
      GValid g sa D₂ s)
    (st : GreedyState) (s : Memory.State)
    (hInv : GreedyLoopInv GValid gLo gHi env g T sa s₀ st s) (h1 : st.mode = 1) :
    GreedyStepPost w queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀ st s := by
  have hfit2 : Fits w 2 := hfit_3.of_le (by decide)
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  rcases hInv with ⟨hsfr, hsframe, _, ps, C, Dlist, hpok, hClen_le, hCmem, hCbound,
    hout, hOutMem, hGval, hm0, hm1, hm2, hm3⟩
  clear hm0 hm2 hm3
  obtain ⟨ps0, p, hps_eq, hp_eq, hi_eq, hiell, hlIdx_le, hC_eq, hDinv, hsrc_pos⟩ := hm1 h1
  clear hm1
  have hps_le_n : ps.length ≤ env.n := (length_le_totalLen ps).trans hpok.1
  have hC0_len : (chainLengths ps0).length = st.i := by rw [length_chainLengths, hi_eq]
  have hC_len : C.length = st.i + st.lIdx := by rw [hC_eq]; simp [hC0_len]
  by_cases hl_lt : st.lIdx < st.ell
  · obtain ⟨hsrc_lt, hchain_ok⟩ := hsrc_pos (by omega)
    have hper_pos : 0 < st.i - st.src := by omega
    set rem := st.lIdx % (st.i - st.src)
    have hrem_lt : rem < st.i - st.src := Nat.mod_lt _ hper_pos
    have hidx_lt_i : st.src + rem < st.i := by omega
    have hidx_lt_C : st.src + rem < C.length := by omega
    have hcv_eq : s.mem (env.bC + (st.src + rem)) =
        (chainLengths ps0).getD (st.src + rem) 0 := by
      rw [hCmem (st.src + rem) hidx_lt_C]
      simp only [hC_eq]
      rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    set ct := (chainLengths ps0).getD (st.src + rem) 0 + 1
    have hct_le : ct ≤ env.c := hchain_ok st.lIdx hl_lt
    set t := st.i + st.lIdx
    have ht_fr : env.bC + t < s.frontier := by omega
    have hsrc_fr : env.bC + (st.src + rem) < s.frontier := by omega
    set s1 : Memory.State := ⟨Function.update s.mem (env.bC + t) ct, s.frontier⟩
    have hC'_mem : ∀ u (hu : u < (C ++ [ct]).length),
        s1.mem (env.bC + u) = (C ++ [ct])[u]'hu := by
      intro u hu
      rw [List.length_append, List.length_singleton] at hu
      dsimp only [s1]
      by_cases huc : u < C.length
      · rw [List.getElem_append_left huc, Function.update_of_ne (by omega)]
        exact hCmem u huc
      · have hue : u = C.length := by omega
        subst hue
        have hget : (C ++ [ct])[C.length]'(by simp) = ct := by simp
        rw [hget, show t = C.length by omega, Function.update_self]
    have hC'_bound : ∀ x ∈ C ++ [ct], x ≤ env.c := by
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hCbound x hx
      · exact hct_le
    have hC'_eq : C ++ [ct] = chainLengths ps0 ++ (List.range (st.lIdx + 1)).map (fun l =>
        (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1) := by
      rw [hC_eq, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
    have hs1_safe : GreedyMode1Safe w (env, st) s := by
      rw [greedyMode1Safe_of_lt hl_lt]; dsimp only; rw [hcv_eq]
      exact ⟨by omega, by omega, hfit1, hfit2, hfit_fr.of_le (by omega),
        hfit_c.of_le hct_le, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    have hstep_eq := (greedyStepProg_of_mode1 queryP updateP (x := ((env, g), st)) h1).trans
      (greedyMode1Step_of_lt (x := (env, st)) hl_lt)
    have hs1_vh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (greedyStepProg queryP updateP ((env, g), st))) := by
      rw [hstep_eq]
      refine validHistory_read_bind hsrc_fr ?_
      rw [hcv_eq]
      refine validHistory_write_bind ht_fr (hfit_c.of_le hct_le) ?_
      exact validHistory_ite (fun _ => validHistory_pure w _ _)
        (fun _ => validHistory_pure w _ _)
    have hs1_mc : memoryCost (greedyStepProg queryP updateP ((env, g), st)) s ≤ 2 := by
      rw [hstep_eq]
      exact memoryCost_read_bind_le (k := 1) fun _ _ =>
        memoryCost_write_bind_le (k := 0) fun _ _ => by
          split_ifs <;> exact (memoryCost_pure _ _).le
    have hs1_st : (Memory.spec 0).clientState s
        (greedyStepProg queryP updateP ((env, g), st)) = s1 := by
      rw [hstep_eq, clientState_bind, clientState_read, clientResult_read, hcv_eq,
        clientState_bind, clientState_write]
      split_ifs <;> rfl
    have hs1_frame : ∀ a, ¬GreedyModArea gLo gHi env a → s1.mem a = s₀.mem a := fun a ha => by
      dsimp only [s1]
      rw [Function.update_of_ne (by dsimp only [GreedyModArea] at ha; omega)]; exact hsframe a ha
    have hs1_Out : ∀ k (hk : k < ps.length),
        s1.mem (env.bOut + 1 + 3 * k) = ps[k].source ∧
        s1.mem (env.bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
        s1.mem (env.bOut + 1 + 3 * k + 2) = ps[k].char := fun k hk => by
      dsimp only [s1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hOutMem k hk
    have hG1 : GValid g sa (fun r => partialD env.c env.n C st.kPrime (sa.getD r 0)) s1 :=
      hG_frame _ s s1 hGval rfl fun a h1' h2' => by
        dsimp only [s1]; rw [Function.update_of_ne (by omega)]
    by_cases hct_c : ct = env.c
    · set st1 : GreedyState :=
        ⟨2, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx + 1, st.kPrime, t, st.outCnt⟩
      have hs1_res : (Memory.spec 0).clientResult s
          (greedyStepProg queryP updateP ((env, g), st)) = st1 := by
        rw [hstep_eq, clientResult_bind, clientState_read, clientResult_read, hcv_eq,
          clientResult_bind, clientState_write, ite_eq_left hct_c, clientResult_pure]
      have hG1' : GValid g sa
          (fun r => partialD env.c env.n (C ++ [ct]) st.kPrime (sa.getD r 0)) s1 := by
        refine hG_congr _ _ s1 hG1 fun r _ => ?_
        rw [hct_c, partialD_append_eq_same hDinv (by omega)]
      refine ⟨(greedyStepSafe_of_mode1 queryP QSafe USafe h1).mpr ⟨hfit0, hfit1, hs1_safe⟩,
        hs1_vh, by omega, ?_, ?_⟩
      · rw [hs1_res, hs1_st]
        refine ⟨hsfr, hs1_frame, by dsimp only [st1]; omega, ps, C ++ [ct], Dlist, hpok,
          by simp; omega, hC'_mem, hC'_bound, hout, hs1_Out, hG1',
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega, fun _ => ?_,
          fun h => by dsimp only [st1] at h; omega⟩
        dsimp only [st1]
        refine ⟨ps0, p, C, st.kPrime, hps_eq, hp_eq, hi_eq, hiell, by omega, by omega,
          by dsimp only [t]; omega, by simpa using hC_eq, by rw [hct_c], hDinv, le_rfl,
          by have := hDinv.k'_le; dsimp only [t]; omega, by omega, hsrc_lt,
          by simpa [ct, rem] using hct_c, hchain_ok⟩
      · rw [hs1_res]; intro _; simp only [greedyProgress_eq_sum, st1]; omega
    · set st1 : GreedyState :=
        ⟨1, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx + 1, st.kPrime, st.tCur, st.outCnt⟩
      have hs1_res : (Memory.spec 0).clientResult s
          (greedyStepProg queryP updateP ((env, g), st)) = st1 := by
        rw [hstep_eq, clientResult_bind, clientState_read, clientResult_read, hcv_eq,
          clientResult_bind, clientState_write, ite_eq_right hct_c, clientResult_pure]
      have hD' : DArrayInv env.c env.n (C ++ [ct]) Dlist st.kPrime := by
        have h := (updateDStep_preserves_inv hDinv (ct := ct) (by omega)).1
        rwa [updateDStep_of_ne hct_c] at h
      have hG1' : GValid g sa
          (fun r => partialD env.c env.n (C ++ [ct]) st.kPrime (sa.getD r 0)) s1 := by
        refine hG_congr _ _ s1 hG1 fun r _ => ?_
        rw [partialD_append_ne hct_c]
      refine ⟨(greedyStepSafe_of_mode1 queryP QSafe USafe h1).mpr ⟨hfit0, hfit1, hs1_safe⟩,
        hs1_vh, by omega, ?_, ?_⟩
      · rw [hs1_res, hs1_st]
        refine ⟨hsfr, hs1_frame, by dsimp only [st1]; omega, ps, C ++ [ct], Dlist, hpok,
          by simp; omega, hC'_mem, hC'_bound, hout, hs1_Out, hG1',
          fun h => by dsimp only [st1] at h; omega, fun _ => ?_,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega⟩
        dsimp only [st1]
        refine ⟨ps0, p, hps_eq, hp_eq, hi_eq, hiell, by omega, hC'_eq, hD', hsrc_pos⟩
      · rw [hs1_res]; intro _; simp only [greedyProgress_eq_sum, st1]; omega
  · have hl_eq : st.lIdx = st.ell := by omega
    set t := st.i + st.ell
    have ht_fr : env.bC + t < s.frontier := by omega
    set s1 : Memory.State := ⟨Function.update s.mem (env.bC + t) 0, s.frontier⟩
    have hC'_eq : C ++ [0] = chainLengths ps := by
      rw [hps_eq, chainLengths_append, List.foldl_cons, List.foldl_nil, extendChain_eq_append]
      rw [hC_eq, hl_eq, hp_eq]; dsimp only
      by_cases hell0 : st.ell = 0
      · rw [hell0]; simp
      · have hper : st.i - st.src ≠ 0 := by have := (hsrc_pos (by omega)).1; omega
        simp [hC0_len, hper]
    have hC'_mem : ∀ u (hu : u < (C ++ [0]).length),
        s1.mem (env.bC + u) = (C ++ [0])[u]'hu := by
      intro u hu
      rw [List.length_append, List.length_singleton] at hu
      dsimp only [s1]
      by_cases huc : u < C.length
      · rw [List.getElem_append_left huc, Function.update_of_ne (by omega)]
        exact hCmem u huc
      · have hue : u = C.length := by omega
        subst hue
        have hget : (C ++ [0])[C.length]'(by simp) = 0 := by simp
        rw [hget, show t = C.length by omega, Function.update_self]
    have hC'_bound : ∀ x ∈ C ++ [0], x ≤ env.c := by
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hCbound x hx
      · exact Nat.zero_le _
    have hD' : DArrayInv env.c env.n (C ++ [0]) Dlist st.kPrime := by
      have h0ne : (0 : ℕ) ≠ env.c := by omega
      have h := (updateDStep_preserves_inv hDinv (ct := 0) (by omega)).1
      rwa [updateDStep_of_ne h0ne] at h
    have hG1' : GValid g sa
        (fun r => partialD env.c env.n (C ++ [0]) st.kPrime (sa.getD r 0)) s1 := by
      have h1' := hG_frame _ s s1 hGval rfl fun a ha1 ha2 => by
        dsimp only [s1]; rw [Function.update_of_ne (by omega)]
      exact hG_congr _ _ s1 h1' fun r _ => (partialD_append_ne (by omega)).symm
    have htot_ps : totalLen ps = t + 1 := by
      rw [hps_eq, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero, ← hi_eq, hp_eq]
      simp [Phrase.len_eq_copyLen_add_one, t]; omega
    have hs1_safe : GreedyMode1Safe w (env, st) s := by
      rw [greedyMode1Safe_of_ge hl_lt]; dsimp only
      exact ⟨hfit0, hfit_3, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    have hstep_eq := (greedyStepProg_of_mode1 queryP updateP (x := ((env, g), st)) h1).trans
      (greedyMode1Step_of_ge (x := (env, st)) hl_lt)
    have hs1_vh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (greedyStepProg queryP updateP ((env, g), st))) := by
      rw [hstep_eq]
      refine validHistory_write_bind ht_fr hfit0 ?_
      exact validHistory_ite (fun _ => validHistory_pure w _ _)
        (fun _ => validHistory_pure w _ _)
    have hs1_mc : memoryCost (greedyStepProg queryP updateP ((env, g), st)) s ≤ 1 := by
      rw [hstep_eq]
      exact memoryCost_write_bind_le (k := 0) fun _ _ => by
        split_ifs <;> exact (memoryCost_pure _ _).le
    have hs1_st : (Memory.spec 0).clientState s
        (greedyStepProg queryP updateP ((env, g), st)) = s1 := by
      rw [hstep_eq, clientState_bind, clientState_write]
      split_ifs <;> rfl
    have hs1_frame : ∀ a, ¬GreedyModArea gLo gHi env a → s1.mem a = s₀.mem a := fun a ha => by
      dsimp only [s1]
      rw [Function.update_of_ne (by dsimp only [GreedyModArea] at ha; omega)]; exact hsframe a ha
    have hs1_Out : ∀ k (hk : k < ps.length),
        s1.mem (env.bOut + 1 + 3 * k) = ps[k].source ∧
        s1.mem (env.bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
        s1.mem (env.bOut + 1 + 3 * k + 2) = ps[k].char := fun k hk => by
      dsimp only [s1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hOutMem k hk
    by_cases hi'_lt : t + 1 < env.n
    · set st1 : GreedyState := ⟨0, t + 1, 0, 0, 0, env.n, 0, st.kPrime, st.tCur, st.outCnt⟩
      have hs1_res : (Memory.spec 0).clientResult s
          (greedyStepProg queryP updateP ((env, g), st)) = st1 := by
        rw [hstep_eq, clientResult_bind, clientState_write, ite_eq_left hi'_lt, clientResult_pure]
      refine ⟨(greedyStepSafe_of_mode1 queryP QSafe USafe h1).mpr ⟨hfit0, hfit1, hs1_safe⟩,
        hs1_vh, by omega, ?_, ?_⟩
      · rw [hs1_res, hs1_st]
        refine ⟨hsfr, hs1_frame, by dsimp only [st1]; omega, ps, C ++ [0], Dlist, hpok,
          by simp; omega, hC'_mem, hC'_bound, hout, hs1_Out, hG1', fun _ => ?_,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega⟩
        dsimp only [st1]
        exact ⟨htot_ps.symm, hi'_lt, hC'_eq, hD', hi'_lt, rfl, Nat.zero_le _, le_rfl,
          fun r hr => by simp [hr], fun _ => rfl, fun h => by omega⟩
      · rw [hs1_res]; intro _; simp only [greedyProgress_eq_sum, st1, t]; omega
    · set st1 : GreedyState := ⟨3, t + 1, 0, 0, 0, env.n, 0, st.kPrime, st.tCur, st.outCnt⟩
      have hs1_res : (Memory.spec 0).clientResult s
          (greedyStepProg queryP updateP ((env, g), st)) = st1 := by
        rw [hstep_eq, clientResult_bind, clientState_write, ite_eq_right hi'_lt, clientResult_pure]
      refine ⟨(greedyStepSafe_of_mode1 queryP QSafe USafe h1).mpr ⟨hfit0, hfit1, hs1_safe⟩,
        hs1_vh, by omega, ?_, ?_⟩
      · rw [hs1_res, hs1_st]
        refine ⟨hsfr, hs1_frame, by dsimp only [st1]; omega, ps, C ++ [0], Dlist, hpok,
          by simp; omega, hC'_mem, hC'_bound, hout, hs1_Out, hG1',
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega,
          fun h => by dsimp only [st1] at h; omega, fun _ => ?_⟩
        exact ⟨by dsimp only [st1]; omega, by omega, hC'_eq⟩
      · rw [hs1_res]; intro h; dsimp only [st1] at h; omega

private theorem greedyStep_mode2 {G : Type} {w : ℕ}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (hT_len : T.length = env.n)
    (hISA_fr : env.bISA + env.n ≤ s₀.frontier)
    (hsa : IsSuffixArray T sa)
    (hISA_mem : ∀ s < env.n, s₀.mem (env.bISA + s) = (rankArray env.n sa)[s]!)
    (hdisj_gISA : gHi ≤ env.bISA ∨ env.bISA + env.n ≤ gLo)
    (hdisj_gC : gHi ≤ env.bC ∨ env.bC + env.n ≤ gLo)
    (hdisj_gOut : gHi ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ gLo)
    (hdisj_CISA : env.bC + env.n ≤ env.bISA ∨ env.bISA + env.n ≤ env.bC)
    (hdisj_OutISA : env.bOut + 3 * env.n + 1 ≤ env.bISA ∨ env.bISA + env.n ≤ env.bOut)
    (hfit_fr : Fits w s₀.frontier) (hfit_3 : Fits w 3)
    (hG_congr : ∀ D₁ D₂ s, GValid g sa D₁ s → (∀ r < sa.length, D₁ r = D₂ r) →
      GValid g sa D₂ s)
    (hU_spec : ∀ (D : ℕ → ℕ) (j newVal : ℕ) (s : Memory.State),
      GValid g sa D s → s.frontier = s₀.frontier →
      j < env.n → newVal ≤ env.n →
      let p := updateP (g, (j, newVal))
      let s' := (Memory.spec 0).clientState s p
      USafe w (g, (j, newVal)) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
        memoryCost p s ≤ uCost ∧
        s'.frontier = s.frontier ∧
        (∀ a, ¬(gLo ≤ a ∧ a < gHi) → s'.mem a = s.mem a) ∧
        GValid g sa (Function.update D j newVal) s')
    (st : GreedyState) (s : Memory.State)
    (hInv : GreedyLoopInv GValid gLo gHi env g T sa s₀ st s) (h2 : st.mode = 2) :
    GreedyStepPost w queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀ st s := by
  have h0 : st.mode ≠ 0 := by omega
  have h1 : st.mode ≠ 1 := by omega
  have hfit2 : Fits w 2 := hfit_3.of_le (by decide)
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hsalen : sa.length = env.n := by rw [hsa.length_eq, hT_len]
  have hisa_inv : ∀ (r : ℕ) (hr : r < env.n),
      (rankArray env.n sa)[sa[r]'(by omega)]! = r := fun r hr =>
    getElem!_rankArray (n := env.n) hsa.nodup
      (fun x hx => by rw [← hT_len]; exact hsa.mem_iff.mp hx) (by omega : r < sa.length)
  have hsa_rank : ∀ (k : ℕ) (hk : k < env.n),
      (rankArray env.n sa)[k]! < env.n ∧
      sa[(rankArray env.n sa)[k]!]'(by
        obtain ⟨r, hr, hreq⟩ := hsa.exists_getElem_eq (by omega : k < T.length)
        have h2' := hisa_inv r (by omega)
        rw [hreq] at h2'; omega) = k := fun k hk => by
    obtain ⟨r, hr, hreq⟩ := hsa.exists_getElem_eq (by omega : k < T.length)
    have h2' := hisa_inv r (by omega)
    rw [hreq] at h2'
    exact ⟨by omega, by simp [h2', hreq]⟩
  rcases hInv with ⟨hsfr, hsframe, _, ps, C, Dlist, hpok, hClen_le, hCmem, hCbound,
    hout, hOutMem, hGval, hm0, hm1, hm2, hm3⟩
  clear hm0 hm1 hm3
  obtain ⟨ps0, p, Cprev, k0, hps_eq, hp_eq, hi_eq, hiell, hlIdx1, hlIdx_le, htCur_eq,
    hCprev_eq, hC_eq, hDprev, hk0_le, hk_le_t, hell_pos, hsrc_lt, hlast_c, hchain_ok⟩ := hm2 h2
  clear hm2
  have hps_le_n : ps.length ≤ env.n := (length_le_totalLen ps).trans hpok.1
  have hnot_ISA : ∀ k < env.n, ¬GreedyModArea gLo gHi env (env.bISA + k) := fun k hk => by
    dsimp only [GreedyModArea]; omega
  have hISA_eq : ∀ k < env.n, s.mem (env.bISA + k) = (rankArray env.n sa)[k]! := fun k hk => by
    rw [hsframe _ (hnot_ISA k hk)]; exact hISA_mem k hk
  have hC0_len : (chainLengths ps0).length = st.i := by rw [length_chainLengths, hi_eq]
  have hCprev_len : Cprev.length = st.tCur := by rw [hCprev_eq]; simp [hC0_len]; omega
  have htCur_lt_n : st.tCur < env.n := by omega
  have hk_lt_n : st.kPrime < env.n := by omega
  have hISA_fr' : env.bISA + st.kPrime < s.frontier := by omega
  obtain ⟨hj_lt, hj_sa⟩ := hsa_rank st.kPrime hk_lt_n
  set j := (rankArray env.n sa)[st.kPrime]!
  have hread_j : s.mem (env.bISA + st.kPrime) = j := hISA_eq st.kPrime hk_lt_n
  obtain ⟨hsU, hvU, hmcU, hfrU, hframeU, hGU⟩ :=
    hU_spec (fun r => partialD env.c env.n C st.kPrime (sa.getD r 0))
      j (st.tCur - st.kPrime) s hGval hsfr hj_lt (by omega)
  set sU := (Memory.spec 0).clientState s (updateP (g, (j, st.tCur - st.kPrime)))
  have hGU' : GValid g sa
      (fun r => partialD env.c env.n C (st.kPrime + 1) (sa.getD r 0)) sU := by
    refine hG_congr _ _ sU hGU fun r hr => ?_
    have hr_n : r < env.n := by omega
    have hr_getD : sa.getD r 0 = sa[r]'hr := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    rw [hC_eq, partialD_step_k' hDprev (by omega) hk0_le (by omega), hr_getD]
    by_cases hrj : r = j
    · subst hrj; rw [Function.update_self, hj_sa, ite_eq_left rfl, hCprev_len]
    · rw [Function.update_of_ne hrj]
      have hne_s : sa[r]'hr ≠ st.kPrime := by
        intro heq
        have h1' := hisa_inv r hr_n; rw [heq] at h1'; exact hrj h1'.symm
      rw [ite_eq_right hne_s, ← hC_eq, hr_getD]
  set nextMode := if st.kPrime < st.tCur then 2 else 1
  set st1 : GreedyState :=
    ⟨nextMode, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx, st.kPrime + 1, st.tCur, st.outCnt⟩
  have hstep_eq := (greedyStepProg_of_mode2 queryP updateP h0 h1).trans
    (greedyMode2Step_eq_bind updateP ((env, g), st))
  have hres2 : (Memory.spec 0).clientResult s (greedyStepProg queryP updateP ((env, g), st)) =
      st1 := by
    rw [hstep_eq]; dsimp only
    rw [clientResult_bind, clientState_read, clientResult_read, hread_j,
      clientResult_bind, clientResult_pure]
  have hst2 : (Memory.spec 0).clientState s (greedyStepProg queryP updateP ((env, g), st)) =
      sU := by
    rw [hstep_eq]; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read, hread_j,
      clientState_bind, clientState_pure]
  have hsafe2 : GreedyStepSafe queryP QSafe USafe w ((env, g), st) s := by
    rw [greedyStepSafe_of_mode2 queryP QSafe USafe h0 h1, greedyMode2Safe_iff]; dsimp only
    refine ⟨hfit0, hfit1, hk_le_t, hfit1, hfit2, hfit_fr.of_le (by omega),
      hfit_fr.of_le (by omega), ?_⟩
    rw [hread_j]; exact hsU
  have hvh2 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (greedyStepProg queryP updateP ((env, g), st))) := by
    rw [hstep_eq]; dsimp only
    refine validHistory_read_bind hISA_fr' ?_
    rw [hread_j]
    exact validHistory_bind_step hvU (validHistory_pure w _ _)
  have hmc2 : memoryCost (greedyStepProg queryP updateP ((env, g), st)) s ≤ uCost + 1 := by
    rw [hstep_eq]; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hread_j,
      memoryCost_bind', memoryCost_pure]; omega
  refine ⟨hsafe2, hvh2, by omega, ?_, ?_⟩
  · rw [hres2, hst2]
    by_cases hklt : st.kPrime < st.tCur
    · have hnm : nextMode = 2 := ite_eq_left hklt
      refine ⟨hfrU.trans hsfr, fun a ha => by
          rw [hframeU a (by dsimp only [GreedyModArea] at ha; omega)]; exact hsframe a ha,
        by dsimp only [st1]; omega, ps, C, Dlist, hpok, hClen_le,
        fun t ht => by rw [hframeU _ (by omega)]; exact hCmem t ht,
        hCbound, hout, fun k hk => by
          rw [hframeU _ (by omega), hframeU _ (by omega), hframeU _ (by omega)]
          exact hOutMem k hk,
        hGU', fun h => by dsimp only [st1] at h; omega,
        fun h => by dsimp only [st1] at h; omega, fun _ => ?_,
        fun h => by dsimp only [st1] at h; omega⟩
      dsimp only [st1]
      exact ⟨ps0, p, Cprev, k0, hps_eq, hp_eq, hi_eq, hiell, hlIdx1, hlIdx_le, htCur_eq,
        hCprev_eq, hC_eq, hDprev, by omega, by omega, hell_pos, hsrc_lt, hlast_c, hchain_ok⟩
    · have hnm : nextMode = 1 := ite_eq_right hklt
      have hkeq : st.kPrime = st.tCur := by omega
      have hC_map : C = chainLengths ps0 ++ (List.range st.lIdx).map (fun l =>
          (chainLengths ps0).getD (st.src + l % (st.i - st.src)) 0 + 1) := by
        have hl_s : st.lIdx = (st.lIdx - 1) + 1 := by omega
        rw [hC_eq, hCprev_eq]; conv_rhs => rw [hl_s]
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, hlast_c]
      have hD_fin : DArrayInv env.c env.n C
          (updateDStep env.c Dlist k0 Cprev.length env.c).1 (st.kPrime + 1) := by
        have h := (updateDStep_preserves_inv hDprev (ct := env.c) (by omega)).1
        rw [← hC_eq] at h
        have hres2_eq : (updateDStep env.c Dlist k0 Cprev.length env.c).2 = st.kPrime + 1 := by
          rw [updateDStep_of_eq rfl]; dsimp only; omega
        rwa [hres2_eq] at h
      refine ⟨hfrU.trans hsfr, fun a ha => by
          rw [hframeU a (by dsimp only [GreedyModArea] at ha; omega)]; exact hsframe a ha,
        by dsimp only [st1]; omega, ps, C, (updateDStep env.c Dlist k0 Cprev.length env.c).1,
        hpok, hClen_le,
        fun t ht => by rw [hframeU _ (by omega)]; exact hCmem t ht,
        hCbound, hout, fun k hk => by
          rw [hframeU _ (by omega), hframeU _ (by omega), hframeU _ (by omega)]
          exact hOutMem k hk,
        hGU', fun h => by dsimp only [st1] at h; omega, fun _ => ?_,
        fun h => by dsimp only [st1] at h; omega, fun h => by dsimp only [st1] at h; omega⟩
      exact ⟨ps0, p, hps_eq, hp_eq, hi_eq, hiell, hlIdx_le, hC_map, hD_fin,
        fun _ => ⟨hsrc_lt, hchain_ok⟩⟩
  · rw [hres2]; intro _; simp only [greedyProgress_eq_sum, st1]; omega

/-! ## Unified Polymorphic Specification (`greedyLoopProg_spec`) -/

private theorem greedyLoop_aux {G : Type} {w : ℕ}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (hstep : ∀ st s, GreedyLoopInv GValid gLo gHi env g T sa s₀ st s → st.mode < 3 →
      GreedyStepPost w queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀ st s)
    (fuel : ℕ) (st : GreedyState) (s : Memory.State)
    (hI : GreedyLoopInv GValid gLo gHi env g T sa s₀ st s)
    (hrem : st.mode < 3 → 4 * env.n - greedyProgress st ≤ fuel) :
    let p := boundedWhile (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
      (greedyStepProg queryP updateP) (env, g) fuel st
    whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
      (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
      w (env, g) fuel st s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ fuel * (4 * (env.L + 1) + max qCost uCost + 4) ∧
      GreedyLoopInv GValid gLo gHi env g T sa s₀
        ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p) ∧
      ((Memory.spec 0).clientResult s p).mode = 3 := by
  induction fuel generalizing st s with
  | zero =>
    have hge3 : ¬(st.mode < 3) := by
      intro hlt
      have hltp := greedyProgress_lt_four_n hI hlt
      have := hrem hlt; omega
    have hm3_eq : st.mode = 3 := by have := hI.2.2.1; omega
    dsimp only; unfold boundedWhile whileSafe
    exact ⟨hge3, validHistory_pure w _ _, by rw [memoryCost_pure]; exact Nat.zero_le _, hI, hm3_eq⟩
  | succ fuel ih =>
    dsimp only; unfold boundedWhile whileSafe
    by_cases hg : st.mode < 3
    · rw [ite_eq_left hg, ite_eq_left hg]
      obtain ⟨hs1, hv1, hmc1, hI1, hprog1⟩ := hstep st s hI hg
      have hrem1 : ((Memory.spec 0).clientResult s
          (greedyStepProg queryP updateP ((env, g), st))).mode < 3 →
          4 * env.n - greedyProgress ((Memory.spec 0).clientResult s
            (greedyStepProg queryP updateP ((env, g), st))) ≤ fuel := by
        intro hlt1
        have hinc := hprog1 hlt1
        have h0 := hrem hg
        have hltp := greedyProgress_lt_four_n hI hg
        omega
      obtain ⟨hsR, hvR, hmcR, hIR, hmR⟩ := ih _ _ hI1 hrem1
      refine ⟨⟨hs1, hsR⟩, validHistory_bind_step hv1 hvR, ?_, ?_, ?_⟩
      · rw [memoryCost_bind']; rw [Nat.succ_mul]; omega
      · rw [clientResult_bind, clientState_bind]; exact hIR
      · rw [clientResult_bind]; exact hmR
    · rw [ite_eq_right hg, ite_eq_right hg]
      have hm3_eq : st.mode = 3 := by have := hI.2.2.1; omega
      exact ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_pure]; exact Nat.zero_le _, hI,
        hm3_eq⟩

/-- **Unified correctness and complexity of `greedyLoopProg`:** for any geometric oracle
`(queryP, updateP)` satisfying the 5-sided query and point-update contracts on `S = SA`,
`greedyLoopProg` halts in `≤ 4 * n` steps with `st.mode = 3`, preserves `frontier`, leaves memory
outside `[gLo, gHi) ∪ [bC, bC + n) ∪ [bOut, bOut + 3 * n + 1)` untouched, writes a valid
`IsGreedyBATLZParse c T ps` into `bOut[1 .. 3 * ps.length]` (`st.outCnt = ps.length ≤ n`), and
uses `≤ 4 * n * (4 * (L + 1) + max qCost uCost + 4)` memory operations. -/
theorem greedyLoopProg_spec {G : Type} {w : ℕ}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (GValid : G → List ℕ → (ℕ → ℕ) → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (gLo gHi qCost uCost : ℕ)
    (env : GreedyEnv) (g : G) (T sa : List ℕ) (s₀ : Memory.State)
    (hc : 0 < env.c) (hn : 0 < env.n)
    (hT_len : T.length = env.n) (hL_le : env.n ≤ 2 ^ env.L)
    (hT_fr : env.bT + env.n ≤ s₀.frontier)
    (hSA_fr : env.bSA + env.n ≤ s₀.frontier)
    (hISA_fr : env.bISA + env.n ≤ s₀.frontier)
    (hC_fr : env.bC + env.n ≤ s₀.frontier)
    (hOut_fr : env.bOut + 3 * env.n + 1 ≤ s₀.frontier)
    (hT_mem : memSlice s₀.mem env.bT env.n = T)
    (hSA_mem : memSlice s₀.mem env.bSA env.n = sa)
    (hsa : IsSuffixArray T sa)
    (hISA_mem : ∀ s < env.n, s₀.mem (env.bISA + s) = (rankArray env.n sa)[s]!)
    (hdisj_gT : gHi ≤ env.bT ∨ env.bT + env.n ≤ gLo)
    (hdisj_gSA : gHi ≤ env.bSA ∨ env.bSA + env.n ≤ gLo)
    (hdisj_gISA : gHi ≤ env.bISA ∨ env.bISA + env.n ≤ gLo)
    (hdisj_gC : gHi ≤ env.bC ∨ env.bC + env.n ≤ gLo)
    (hdisj_gOut : gHi ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ gLo)
    (hdisj_CT : env.bC + env.n ≤ env.bT ∨ env.bT + env.n ≤ env.bC)
    (hdisj_CSA : env.bC + env.n ≤ env.bSA ∨ env.bSA + env.n ≤ env.bC)
    (hdisj_CISA : env.bC + env.n ≤ env.bISA ∨ env.bISA + env.n ≤ env.bC)
    (hdisj_COut : env.bC + env.n ≤ env.bOut ∨ env.bOut + 3 * env.n + 1 ≤ env.bC)
    (hdisj_OutT : env.bOut + 3 * env.n + 1 ≤ env.bT ∨ env.bT + env.n ≤ env.bOut)
    (hdisj_OutSA : env.bOut + 3 * env.n + 1 ≤ env.bSA ∨ env.bSA + env.n ≤ env.bOut)
    (hdisj_OutISA : env.bOut + 3 * env.n + 1 ≤ env.bISA ∨ env.bISA + env.n ≤ env.bOut)
    (hfit_fr : Fits w s₀.frontier) (hfit_c : Fits w env.c) (hfit_2n : Fits w (2 * env.n))
    (hfit_3 : Fits w 3) (hfit_T : ∀ k < env.n, Fits w (s₀.mem (env.bT + k)))
    (hG_init : GValid g sa (fun _ => env.n) s₀)
    (hG_frame : ∀ D s₁ s₂, GValid g sa D s₁ → s₂.frontier = s₁.frontier →
      (∀ a, gLo ≤ a → a < gHi → s₂.mem a = s₁.mem a) → GValid g sa D s₂)
    (hG_congr : ∀ D₁ D₂ s, GValid g sa D₁ s → (∀ r < sa.length, D₁ r = D₂ r) →
      GValid g sa D₂ s)
    (hQ_spec : ∀ (D : ℕ → ℕ) (q : GeomQuery) (s : Memory.State),
      GValid g sa D s → s.frontier = s₀.frontier →
      q.x1 ≤ q.x2 → q.x2 ≤ env.n → q.y2 ≤ 2 ^ env.L → q.ell ≤ env.n →
      let p := queryP (g, q)
      let res := (Memory.spec 0).clientResult s p
      let s' := (Memory.spec 0).clientState s p
      QSafe w (g, q) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
        memoryCost p s ≤ qCost ∧
        s'.frontier = s.frontier ∧
        (∀ a, ¬(gLo ≤ a ∧ a < gHi) → s'.mem a = s.mem a) ∧
        GValid g sa D s' ∧
        (res.1 = 0 ∨ res.1 = 1) ∧
        (res.1 = 1 → ∃ (j : ℕ) (hj : j < sa.length), q.x1 ≤ j ∧ j < q.x2 ∧
          sa[j] = res.2 ∧ q.y1 ≤ res.2 ∧ res.2 < q.y2 ∧ q.ell ≤ D j) ∧
        ((∃ (j : ℕ) (hj : j < sa.length), q.x1 ≤ j ∧ j < q.x2 ∧
          q.y1 ≤ sa[j] ∧ sa[j] < q.y2 ∧ q.ell ≤ D j) → res.1 = 1))
    (hU_spec : ∀ (D : ℕ → ℕ) (j newVal : ℕ) (s : Memory.State),
      GValid g sa D s → s.frontier = s₀.frontier →
      j < env.n → newVal ≤ env.n →
      let p := updateP (g, (j, newVal))
      let s' := (Memory.spec 0).clientState s p
      USafe w (g, (j, newVal)) s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
        memoryCost p s ≤ uCost ∧
        s'.frontier = s.frontier ∧
        (∀ a, ¬(gLo ≤ a ∧ a < gHi) → s'.mem a = s.mem a) ∧
        GValid g sa (Function.update D j newVal) s') :
    let p := greedyLoopProg queryP updateP env g
    let st' := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
      (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
      w (env, g) (4 * env.n) ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 4 * env.n * (4 * (env.L + 1) + max qCost uCost + 4) ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(gLo ≤ a ∧ a < gHi) → ¬(env.bC ≤ a ∧ a < env.bC + env.n) →
        ¬(env.bOut ≤ a ∧ a < env.bOut + 3 * env.n + 1) → s'.mem a = s₀.mem a) ∧
      st'.mode = 3 ∧
      ∃ ps : List (Phrase ℕ),
        IsGreedyBATLZParse env.c T ps ∧
        st'.outCnt = ps.length ∧
        ps.length ≤ env.n ∧
        (∀ k (hk : k < ps.length),
          s'.mem (env.bOut + 1 + 3 * k) = ps[k].source ∧
          s'.mem (env.bOut + 1 + 3 * k + 1) = ps[k].copyLen ∧
          s'.mem (env.bOut + 1 + 3 * k + 2) = ps[k].char) := by
  dsimp only
  rw [greedyLoopProg_eq_while]
  have hstep : ∀ st s, GreedyLoopInv GValid gLo gHi env g T sa s₀ st s → st.mode < 3 →
      GreedyStepPost w queryP updateP GValid QSafe USafe
        gLo gHi qCost uCost env g T sa s₀ st s := by
    intro st s hI hlt3
    by_cases h0 : st.mode = 0
    · exact greedyStep_mode0 queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀
        hT_len hL_le hT_fr hSA_fr hOut_fr hT_mem hSA_mem hsa hdisj_gT hdisj_gSA hdisj_gC
        hdisj_gOut hdisj_CT hdisj_CSA hdisj_COut hdisj_OutT hdisj_OutSA hfit_fr hfit_2n hfit_3
        hfit_T hG_frame hQ_spec st s hI h0
    · by_cases h1 : st.mode = 1
      · exact greedyStep_mode1 queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀
          hc hC_fr hdisj_gC hdisj_COut hfit_fr hfit_c hfit_3 hG_frame hG_congr st s hI h1
      · exact greedyStep_mode2 queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀
          hT_len hISA_fr hsa hISA_mem hdisj_gISA hdisj_gC hdisj_gOut hdisj_CISA hdisj_OutISA
          hfit_fr hfit_3 hG_congr hU_spec st s hI (by
            have hmle : st.mode ≤ 2 := Nat.lt_succ_iff.mp hlt3
            rcases hmode : st.mode with _ | _ | _ | m
            · exact absurd hmode h0
            · exact absurd hmode h1
            · rfl
            · rw [hmode] at hmle
              exact absurd hmle
                (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ m)))))
  have hinit :
      GreedyLoopInv GValid gLo gHi env g T sa s₀ ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩ s₀ := by
    dsimp only [GreedyLoopInv]
    refine ⟨rfl, fun _ _ => rfl, Nat.zero_le 3, [], [], List.replicate env.n env.n,
      ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h List.not_mem_nil,
      rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_, fun _ => ?_,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · exact hG_congr _ _ s₀ hG_init fun _ _ => (partialD_init env.c env.n _).symm
    · exact ⟨rfl, hn, rfl, dArrayInv_init env.c env.n, hn, rfl, Nat.zero_le _,
        le_rfl, fun r hr => ⟨fun _ => ⟨Nat.zero_le _, hr⟩, fun _ => List.nil_prefix⟩,
        fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  obtain ⟨hsF, hvF, hmcF, hIF, hm3F⟩ :=
    greedyLoop_aux queryP updateP GValid QSafe USafe gLo gHi qCost uCost env g T sa s₀ hstep
      (4 * env.n) ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩ s₀ hinit (fun _ => Nat.sub_le _ _)
  rcases hIF with ⟨hfrF, hframeF, _, ps, C, _, hpokF, _, _, hCboundF, houtF, hOutMemF, _,
    _, _, _, hm3_inv⟩
  obtain ⟨_, htotF, hCF⟩ := hm3_inv hm3F
  have hgreedy : IsGreedyBATLZParse env.c T ps :=
    ⟨⟨⟨htotF.trans hT_len.symm, hpokF.2.1⟩, fun x hx => hCboundF x (hCF ▸ hx)⟩, hpokF.2.2⟩
  refine ⟨hsF, hvF, hmcF, hfrF,
    fun a h1 h2 h3 => hframeF a (fun h => h.elim h1 (fun h' => h'.elim h2 h3)),
    hm3F, ps, hgreedy, houtF, (length_le_totalLen ps).trans hpokF.1, hOutMemF⟩

end Papers.arxiv_2403_09893
