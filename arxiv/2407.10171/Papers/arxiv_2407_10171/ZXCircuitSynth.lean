module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10171.ZXDiagrams
public import Papers.arxiv_2407_10171.ZXFusion
public import Papers.arxiv_2407_10171.ZXCircuitModel

import Papers.arxiv_2407_10171.GraphWidths
import Papers.arxiv_2407_10171.ZXCircuitSynthDiag

/-!
# Interval-Coloring Quantum Circuit Synthesis (Section 5)

This module synthesizes an explicit `Q`-qubit quantum circuit realizing a fusion-equivalent
ZX-diagram from any wire permutation `ord` whose interval track load `trackLoad D ord c` is
bounded by `Q` at every cut `c`, matching Section 5 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:768-787`).

## Main results

* `Papers.arxiv_2407_10171.exists_circuit_of_track_bound`: Given any wire permutation `ord` and
  qubit budget `Q > D.numIn` with `trackLoad D ord c ≤ Q` for all cuts `c`, there exist a
  fusion-equivalent ZX-diagram `D'` and a `Q`-qubit quantum circuit `C'` realizing `D'`.
-/

public section

namespace Papers.arxiv_2407_10171

section IntervalCircuitSynthesis

variable {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires} {Q : ℕ}

private lemma incSpider_of_ep {e b s} (h : epNode D e b = .spider s) : incSpider D s e :=
  incSpider_iff.mpr (by cases b with | false => exact Or.inl h | true => exact Or.inr h)

private noncomputable def SynthCtx.phaseOf (ctx : SynthCtx D ord Q) (c : ctx.CopyType) : ℝ := by
  classical
  exact if ctx.hasSmaller c then 0 else D.phase (ctx.copyOwner c)

private lemma SynthCtx.diag_phase_eq_phaseOf (ctx : SynthCtx D ord Q) (c : ctx.CopyType) :
    ctx.diag.phase (ctx.eCopy c) = ctx.phaseOf c := by
  rw [ctx.diag_phase, ctx.eCopy.symm_apply_apply]; rfl

private noncomputable def SynthCtx.bdrySpGate (ctx : SynthCtx D ord Q) (e : Fin D.numWires)
    (hsp : ∃ s, incSpider D s e) : ZXGate Q := by
  classical
  let s := Classical.choose hsp
  have hinc : incSpider D s e := Classical.choose_spec hsp
  have hex_b : ∃ b, epNode D e b = .spider s := by
    rcases incSpider_iff.mp hinc with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let b := Classical.choose hex_b
  have hb : epNode D e b = .spider s := Classical.choose_spec hex_b
  let c₁ : ctx.CopyType := .inl ⟨(e, b), ⟨s, hb⟩⟩
  exact if haux : ctx.isAux e then
    let c₂ : ctx.CopyType := .inr (.inl ⟨e, haux⟩)
    have hne_q : ctx.copyQubit c₁ ≠ ctx.copyQubit c₂ := by
      rw [ctx.copyQubit_main, ctx.copyOwner_main hb]
      have ho := ctx.copyOwner_aux_eq haux hinc
      have hne := ctx.copyQubit_aux_ne haux
      rw [ho] at hne; exact hne.symm
    .mergeSplit (ctx.copyQubit c₁) (ctx.copyQubit c₂) hne_q (D.color s) (ctx.phaseOf c₁) 0
  else singleSpiderGate (ctx.copyQubit c₁) (D.color s) (ctx.phaseOf c₁)

private noncomputable def SynthCtx.gateAt (ctx : SynthCtx D ord Q) (t : ℕ) : ZXGate Q := by
  classical
  exact
    if ht_iso : t ≤ D.numSpiders then
      if hpos : 0 < t then
        let s : Fin D.numSpiders := ⟨t - 1, by omega⟩
        if isIsoSpider D s then singleSpiderGate ctx.qFree (D.color s) (D.phase s) else .noop
      else .noop
    else if ht_le : t ≤ D.numSpiders + 2 * D.numWires then
      let r : ℕ := (t - D.numSpiders - 1) / 2
      have hr : r < D.numWires := by omega
      let e : Fin D.numWires := ord.symm ⟨r, hr⟩
      if (t - D.numSpiders) % 2 = 0 then
        if hhor : ctx.isHorizSpSp e then
          have hhor' := ctx.isHorizSpSp_iff.mp hhor
          let s₂ := Classical.choose (Classical.choose_spec hhor')
          have ht₂ : epNode D e true = .spider s₂ :=
            (Classical.choose_spec (Classical.choose_spec hhor')).2.1
          let c₂ : ctx.CopyType := .inl ⟨(e, true), ⟨s₂, ht₂⟩⟩
          singleSpiderGate (ctx.copyQubit c₂) (D.color s₂) (ctx.phaseOf c₂)
        else .noop
      else
        match hw : wireClass D e with
        | .inOut => .noop
        | .inSp =>
          ctx.bdrySpGate e
            (let ⟨s, hs⟩ := (wireClass_eq_inSp_iff.mp hw).2; ⟨s, incSpider_iff.mpr hs⟩)
        | .spOut =>
          ctx.bdrySpGate e
            (let ⟨s, hs⟩ := (wireClass_eq_spOut_iff.mp hw).2; ⟨s, incSpider_iff.mpr hs⟩)
        | .spSp =>
          have h12 := wireClass_eq_spSp_iff.mp hw
          let s₁ := Classical.choose h12.1
          let s₂ := Classical.choose h12.2
          have hs₁ : epNode D e false = .spider s₁ := Classical.choose_spec h12.1
          have hs₂ : epNode D e true = .spider s₂ := Classical.choose_spec h12.2
          let c₁ : ctx.CopyType := .inl ⟨(e, false), ⟨s₁, hs₁⟩⟩
          let c₂ : ctx.CopyType := .inl ⟨(e, true), ⟨s₂, hs₂⟩⟩
          if hqeq : ctx.spQ s₁ = ctx.spQ s₂ then
            singleSpiderGate (ctx.copyQubit c₁) (D.color s₁) (ctx.phaseOf c₁)
          else
            have hne_q : ctx.copyQubit c₁ ≠ ctx.copyQubit c₂ := by
              rw [ctx.copyQubit_main, ctx.copyQubit_main,
                ctx.copyOwner_main hs₁, ctx.copyOwner_main hs₂]
              exact hqeq
            twoSpiderGate (ctx.copyQubit c₁) (ctx.copyQubit c₂) hne_q
              (D.color s₁) (D.color s₂) (D.wireKind e) (ctx.phaseOf c₁) (ctx.phaseOf c₂)
    else .noop

private noncomputable def SynthCtx.circuit (ctx : SynthCtx D ord Q) : ZXQuantumCircuit :=
  { numQubits := Q
    numIn := D.numIn
    numOut := D.numOut
    inQubits := ⟨ctx.inQ, ctx.inQ_inj⟩
    outQubits := ⟨ctx.outQ, ctx.outQ_inj⟩
    gates := List.ofFn fun idx : Fin (D.numSpiders + 2 * D.numWires) ↦ ctx.gateAt (idx.1 + 1) }

private lemma SynthCtx.vert_wire (ctx : SynthCtx D ord Q) (w : Fin ctx.diag.numWires) (t : ℕ)
    (hts : ctx.time (ctx.diag.src w) = t) (htt : ctx.time (ctx.diag.tgt w) = t) :
    (∃ e : Fin D.numWires, ctx.eWire.symm w = .inl e ∧ wireClass D e = .spSp ∧
      ¬ ctx.isHorizSpSp e ∧ t = D.numSpiders + 2 * (ord e).1 + 1) ∨
    (∃ (e : Fin D.numWires) (ha : ctx.isAux e) (c : {c : ctx.CopyType // ctx.hasSmaller c}),
      ctx.eWire.symm w = .inr c ∧ c.1 = .inr (.inl ⟨e, ha⟩) ∧
      t = D.numSpiders + 2 * (ord e).1 + 1) := by
  classical
  cases hws : ctx.eWire.symm w with
  | inl e =>
    have hw_eq : w = ctx.eWire (.inl e) := ctx.eWire.symm.injective (by simp [hws])
    rw [hw_eq, ctx.diag_src_inl] at hts
    rw [hw_eq, ctx.diag_tgt_inl] at htt
    cases hw : wireClass D e
    · exfalso; obtain ⟨⟨i, hi⟩, ⟨o, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
      rcases hi with h1 | h1 <;> rcases ho with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [ctx.liftEp_input (b := false) h1, ctx.time_input] at hts
        rw [ctx.liftEp_output (b := true) h2, ctx.time_output] at htt
        omega
      · rw [ctx.liftEp_output (b := false) h2, ctx.time_output] at hts
        rw [ctx.liftEp_input (b := true) h1, ctx.time_input] at htt
        omega
      · rw [h1] at h2; cases h2
    · exfalso; obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := wireClass_eq_inSp_iff.mp hw
      rcases hi with h1 | h1 <;> rcases hs with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [ctx.liftEp_input (b := false) h1, ctx.time_input] at hts
        rw [ctx.liftEp_spider (b := true) h2] at htt
        split_ifs at htt
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_aux] at htt; omega
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main] at htt
          split_ifs at htt <;> omega
      · rw [ctx.liftEp_input (b := true) h1, ctx.time_input] at htt
        rw [ctx.liftEp_spider (b := false) h2] at hts
        split_ifs at hts
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_aux] at hts; omega
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main] at hts
          split_ifs at hts <;> omega
      · rw [h1] at h2; cases h2
    · exfalso; obtain ⟨⟨o, ho⟩, ⟨s, hs⟩⟩ := wireClass_eq_spOut_iff.mp hw
      rcases ho with h1 | h1 <;> rcases hs with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [ctx.liftEp_output (b := false) h1, ctx.time_output] at hts
        rw [ctx.liftEp_spider (b := true) h2] at htt
        have := (ord e).isLt
        split_ifs at htt
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_aux] at htt; omega
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main] at htt
          split_ifs at htt <;> omega
      · rw [ctx.liftEp_output (b := true) h1, ctx.time_output] at htt
        rw [ctx.liftEp_spider (b := false) h2] at hts
        have := (ord e).isLt
        split_ifs at hts
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_aux] at hts; omega
        · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main] at hts
          split_ifs at hts <;> omega
      · rw [h1] at h2; cases h2
    · obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := wireClass_eq_spSp_iff.mp hw
      have hno_aux : ¬ ctx.isAux e := fun ha ↦
        isTrack_inl_iff.mp (Classical.choose (ctx.isAux_iff.mp ha)) hw
      rw [ctx.liftEp_spider (b := false) hs₁] at hts
      rw [ctx.liftEp_spider (b := true) hs₂] at htt
      simp only [hno_aux, ↓reduceDIte] at hts htt
      rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main] at hts htt
      simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte] at hts htt
      by_cases hhor : ctx.isHorizSpSp e
      · simp only [hhor, ↓reduceIte] at htt; omega
      · left; exact ⟨e, rfl, hw, hhor, hts.symm⟩
  | inr c =>
    have hw_eq : w = ctx.eWire (.inr c) := ctx.eWire.symm.injective (by simp [hws])
    rw [hw_eq, ctx.diag_src_inr, ctx.time_spider, ctx.eCopy.symm_apply_apply] at hts
    rw [hw_eq, ctx.diag_tgt_inr, ctx.time_spider, ctx.eCopy.symm_apply_apply] at htt
    rcases (ctx.parent_spec c).2.2 with ⟨_, _, _, _, _, ht_lt, _⟩ | ⟨e, ha, _, hc_eq, _, _, _, _⟩
    · omega
    · right; refine ⟨e, ha, c, rfl, hc_eq, ?_⟩
      rw [← htt, hc_eq, ctx.copyTime_aux]

private lemma SynthCtx.bdrySpGate_matchesLayer (ctx : SynthCtx D ord Q) (e : Fin D.numWires)
    (hne_sp : wireClass D e ≠ .spSp) (hsp : ∃ s, incSpider D s e) (t : ℕ)
    (ht_eq : t = D.numSpiders + 2 * (ord e).1 + 1) :
    (ctx.bdrySpGate e hsp).MatchesLayer ctx.diag ctx.qubit ctx.time t := by
  classical
  let s := Classical.choose hsp
  have hinc : incSpider D s e := Classical.choose_spec hsp
  have hex_b : ∃ b, epNode D e b = .spider s := by
    rcases incSpider_iff.mp hinc with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let b := Classical.choose hex_b
  have hb : epNode D e b = .spider s := Classical.choose_spec hex_b
  let c₁ : ctx.CopyType := .inl ⟨(e, b), ⟨s, hb⟩⟩
  have hno_hor : ¬ ctx.isHorizSpSp e := by
    intro h
    obtain ⟨_, _, hs₁, ht₁, _⟩ := ctx.isHorizSpSp_iff.mp h
    exact hne_sp (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
  have hb_uniq : ∀ b' hm', (⟨(e, b'), hm'⟩ : {p : Fin D.numWires × Bool // isMainCopy D p}) =
      ⟨(e, b), ⟨s, hb⟩⟩ := by
    intro b' ⟨s', hs'⟩
    have hb_eq : b' = b := by
      by_contra hne
      cases hb' : b <;> cases b'
      · exact hne hb'.symm
      · rw [hb'] at hb; exact hne_sp (wireClass_eq_spSp_iff.mpr ⟨⟨s, hb⟩, ⟨s', hs'⟩⟩)
      · rw [hb'] at hb; exact hne_sp (wireClass_eq_spSp_iff.mpr ⟨⟨s', hs'⟩, ⟨s, hb⟩⟩)
      · exact hne hb'.symm
    subst hb_eq; rfl
  have hsp_at_t : ∀ s' : Fin ctx.diag.numSpiders, ctx.time (.spider s') = t →
      (∃ b' hm', ctx.eCopy.symm s' = .inl ⟨(e, b'), hm'⟩) ∨
      (∃ ha, ctx.eCopy.symm s' = .inr (.inl ⟨e, ha⟩)) := by
    intro s' hs'
    rw [ctx.time_spider] at hs'
    rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', ha'⟩ | ⟨s_i, hiso⟩
    · rw [hc', ctx.copyTime_main] at hs'
      split_ifs at hs'
      · omega
      · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
        subst he'_eq; exact Or.inl ⟨b', hm', rfl⟩
    · rw [hc', ctx.copyTime_aux] at hs'
      have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
      subst he'_eq; exact Or.inr ⟨ha', rfl⟩
    · rw [hc', ctx.copyTime_iso] at hs'; have := s_i.isLt; omega
  dsimp only [SynthCtx.bdrySpGate]
  by_cases haux : ctx.isAux e
  · simp only [haux, ↓reduceDIte]
    rw [ZXGate.matchesLayer_mergeSplit_iff, isTwoSpiderLayer_iff]
    let c₂ : ctx.CopyType := .inr (.inl ⟨e, haux⟩)
    have ht_c1 : ctx.copyTime c₁ = ctx.copyTime c₂ := by
      rw [ctx.copyTime_main, ctx.copyTime_aux]; simp [hno_hor]
    have hsm2 : ctx.hasSmaller c₂ := ctx.hasSmaller_iff.mpr
      ⟨c₁, (ctx.copyOwner_main hb).trans (ctx.copyOwner_aux_eq haux hinc).symm,
        ctx.copyRank_main_lt_aux ht_c1⟩
    let ch : {c : ctx.CopyType // ctx.hasSmaller c} := ⟨c₂, hsm2⟩
    have hp_eq : ctx.parentOf ch = c₁ := by
      rcases (ctx.parent_spec ch).2.2 with ⟨_, _, _, hc_eq, _, _, _⟩ |
        ⟨e', ha', p_m, hc_eq, hp_m, hpm_e, _, _⟩
      · cases hc_eq
      · have he'_eq : e' = e := by cases hc_eq; rfl
        subst he'_eq
        rcases p_m with ⟨⟨e_p, b_p⟩, hm_p⟩
        dsimp only at hpm_e; subst hpm_e
        rw [hp_m]; exact congrArg Sum.inl (hb_uniq b_p hm_p)
    refine ⟨ctx.eCopy c₁, ctx.eCopy c₂, ctx.eWire (.inr ch),
      (fun h ↦ by have h' := ctx.eCopy.injective h; dsimp only [c₁, c₂] at h'; cases h'),
      by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ht_c1, ctx.copyTime_aux, ht_eq],
      by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
      by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main hb],
      ctx.diag_phase_eq_phaseOf c₁,
      by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_aux, ht_eq],
      by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
      by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_aux_eq haux hinc],
      by rw [ctx.diag_phase, ctx.eCopy.symm_apply_apply]; simp [hsm2],
      fun s' hs' ↦ ?_,
      ctx.diag_wireKind_inr ch,
      Or.inl ⟨by rw [ctx.diag_src_inr, hp_eq], ctx.diag_tgt_inr ch⟩,
      fun w' h1 h2 ↦ ?_⟩
    · rcases hsp_at_t s' hs' with ⟨b', hm', h'⟩ | ⟨ha', h'⟩
      · left; exact ctx.eCopy.symm.injective (by
          rw [h', ctx.eCopy.symm_apply_apply]; exact congrArg Sum.inl (hb_uniq b' hm'))
      · right; exact ctx.eCopy.symm.injective (by rw [h', ctx.eCopy.symm_apply_apply])
    · rcases ctx.vert_wire w' t h1 h2 with ⟨e', _, hsp', _, ht_e⟩ | ⟨e', ha', c', hw', hc', ht_e⟩
      · exfalso; have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
        exact hne_sp (he'_eq ▸ hsp')
      · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
        subst he'_eq
        have hc_eq : c' = ch := Subtype.ext hc'
        exact ctx.eWire.symm.injective (by rw [hw', hc_eq, ctx.eWire.symm_apply_apply])
  · simp only [haux, ↓reduceDIte]
    apply singleSpiderGate_matchesLayer
    rw [isSingleSpiderLayer_iff]
    refine ⟨⟨ctx.eCopy c₁,
      by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main]; simp [hno_hor, ht_eq],
      by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
      by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main hb],
      ctx.diag_phase_eq_phaseOf c₁,
      fun s' hs' ↦ ?_⟩, fun w' h1 h2 ↦ ?_⟩
    · rcases hsp_at_t s' hs' with ⟨b', hm', h'⟩ | ⟨ha', _⟩
      · exact ctx.eCopy.symm.injective (by
          rw [h', ctx.eCopy.symm_apply_apply]; exact congrArg Sum.inl (hb_uniq b' hm'))
      · exact absurd ha' haux
    · rcases ctx.vert_wire w' t h1 h2 with ⟨e', _, hsp', _, ht_e⟩ | ⟨e', ha', _, _, _, ht_e⟩
      · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
        exact hne_sp (he'_eq ▸ hsp')
      · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
        exact haux (he'_eq ▸ ha')

private lemma SynthCtx.layer_match (ctx : SynthCtx D ord Q) (idx : Fin ctx.circuit.gates.length) :
    (ctx.circuit.gates[idx]).MatchesLayer ctx.diag ctx.qubit ctx.time (idx.1 + 1) := by
  classical
  have hidx_lt : idx.1 < D.numSpiders + 2 * D.numWires := by simpa [SynthCtx.circuit] using idx.isLt
  have hget : ctx.circuit.gates[idx] = ctx.gateAt (idx.1 + 1) := by
    change (List.ofFn fun i : Fin (D.numSpiders + 2 * D.numWires) ↦
      ctx.gateAt (i.1 + 1))[idx.1]'(by simpa using hidx_lt) = _
    simp
  rw [hget]
  let t := idx.1 + 1
  have ht_pos : 0 < t := by omega
  have ht_leT : t ≤ D.numSpiders + 2 * D.numWires := by omega
  change (ctx.gateAt t).MatchesLayer ctx.diag ctx.qubit ctx.time t
  dsimp only [SynthCtx.gateAt]
  by_cases ht_iso : t ≤ D.numSpiders
  · simp only [ht_iso, ht_pos, ↓reduceDIte]
    let s : Fin D.numSpiders := ⟨t - 1, by omega⟩
    have hno_vert : ∀ w : Fin ctx.diag.numWires,
        ctx.time (ctx.diag.src w) = t → ctx.time (ctx.diag.tgt w) ≠ t := by
      intro w h1 h2
      rcases ctx.vert_wire w t h1 h2 with ⟨e, _, _, _, ht_e⟩ | ⟨e, _, _, _, _, ht_e⟩ <;> omega
    split_ifs with hiso
    · change isIsoSpider D s at hiso
      apply singleSpiderGate_matchesLayer; rw [isSingleSpiderLayer_iff]
      refine ⟨⟨ctx.eCopy (.inr (.inr ⟨s, hiso⟩)), ?_, ?_, ?_, ?_, ?_⟩, hno_vert⟩
      · rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_iso]; dsimp only [s]; omega
      · rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply, ctx.copyQubit_iso]
      · rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_iso]
      · rw [ctx.diag_phase, ctx.eCopy.symm_apply_apply]
        have hnot_sm : ¬ ctx.hasSmaller (.inr (.inr ⟨s, hiso⟩)) := by
          intro hsm
          obtain ⟨c', ho', hlt'⟩ := ctx.hasSmaller_iff.mp hsm
          rw [ctx.copyOwner_iso] at ho'
          rcases c' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', ha'⟩ | ⟨s', hiso'⟩
          · obtain ⟨s'', hs''⟩ := hm'
            have hs_eq : s'' = s := (ctx.copyOwner_main hs'').symm.trans ho'
            exact isIsoSpider_iff.mp hiso e' (incSpider_of_ep (hs_eq ▸ hs''))
          · exact isIsoSpider_iff.mp hiso e' (ho' ▸ ctx.copyOwner_aux ha')
          · rw [ctx.copyOwner_iso] at ho'; subst ho'; exact lt_irrefl _ hlt'
        simp only [hnot_sm, ↓reduceIte, ctx.copyOwner_iso]; rfl
      · intro s' hs'
        rw [ctx.time_spider] at hs'
        rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, _⟩ | ⟨e', _⟩ | ⟨s₂, hiso₂⟩
        · rw [hc', ctx.copyTime_main] at hs'; split_ifs at hs' <;> omega
        · rw [hc', ctx.copyTime_aux] at hs'; omega
        · rw [hc', ctx.copyTime_iso] at hs'
          have hs2_eq : s₂ = s := Fin.ext (by dsimp only [s]; omega)
          subst hs2_eq
          exact ctx.eCopy.symm.injective (by rw [hc', ctx.eCopy.symm_apply_apply])
    · change ¬ isIsoSpider D s at hiso
      rw [ZXGate.matchesLayer_noop_iff]
      refine ⟨fun s' hs' ↦ ?_, hno_vert⟩
      rw [ctx.time_spider] at hs'
      rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, _⟩ | ⟨e', _⟩ | ⟨s₂, hiso₂⟩
      · rw [hc', ctx.copyTime_main] at hs'; split_ifs at hs' <;> omega
      · rw [hc', ctx.copyTime_aux] at hs'; omega
      · rw [hc', ctx.copyTime_iso] at hs'
        have hs2_eq : s₂ = s := Fin.ext (by dsimp only [s]; omega)
        exact hiso (hs2_eq ▸ hiso₂)
  · simp only [ht_iso, ht_leT, ↓reduceDIte]
    let r : ℕ := (t - D.numSpiders - 1) / 2
    have hr : r < D.numWires := by omega
    let e : Fin D.numWires := ord.symm ⟨r, hr⟩
    have hord_e : (ord e).1 = r := by simp [e]
    by_cases heven : (t - D.numSpiders) % 2 = 0
    · simp only [heven, ↓reduceIte]
      have ht_eq : t = D.numSpiders + 2 * r + 2 := by omega
      have hno_vert : ∀ w : Fin ctx.diag.numWires,
          ctx.time (ctx.diag.src w) = t → ctx.time (ctx.diag.tgt w) ≠ t := by
        intro w h1 h2
        rcases ctx.vert_wire w t h1 h2 with ⟨e', _, _, _, ht_e⟩ | ⟨e', _, _, _, _, ht_e⟩ <;> omega
      split_ifs with hhor
      · change ctx.isHorizSpSp e at hhor
        apply singleSpiderGate_matchesLayer; rw [isSingleSpiderLayer_iff]
        have hhor' := ctx.isHorizSpSp_iff.mp hhor
        let s₂ := Classical.choose (Classical.choose_spec hhor')
        have ht₂ : epNode D e true = .spider s₂ :=
          (Classical.choose_spec (Classical.choose_spec hhor')).2.1
        let c₂ : ctx.CopyType := .inl ⟨(e, true), ⟨s₂, ht₂⟩⟩
        refine ⟨⟨ctx.eCopy c₂,
          by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main]
             simp [hhor, hord_e, ht_eq],
          by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
          by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main ht₂],
          ctx.diag_phase_eq_phaseOf c₂,
          fun s' hs' ↦ ?_⟩, hno_vert⟩
        rw [ctx.time_spider] at hs'
        rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', _⟩ | ⟨s_i, _⟩
        · rw [hc', ctx.copyTime_main] at hs'
          split_ifs at hs' with hhb
          · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
            subst he'_eq; rcases hhb with ⟨rfl, _⟩
            exact ctx.eCopy.symm.injective (by rw [hc', ctx.eCopy.symm_apply_apply])
          · omega
        · rw [hc', ctx.copyTime_aux] at hs'; omega
        · rw [hc', ctx.copyTime_iso] at hs'; have := s_i.isLt; omega
      · change ¬ ctx.isHorizSpSp e at hhor
        rw [ZXGate.matchesLayer_noop_iff]
        refine ⟨fun s' hs' ↦ ?_, hno_vert⟩
        rw [ctx.time_spider] at hs'
        rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, _⟩ | ⟨e', _⟩ | ⟨s_i, _⟩
        · rw [hc', ctx.copyTime_main] at hs'
          split_ifs at hs' with hhb
          · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
            exact hhor (he'_eq ▸ hhb.2)
          · omega
        · rw [hc', ctx.copyTime_aux] at hs'; omega
        · rw [hc', ctx.copyTime_iso] at hs'; have := s_i.isLt; omega
    · simp only [heven, ↓reduceIte]
      have ht_eq : t = D.numSpiders + 2 * (ord e).1 + 1 := by omega
      have hsp_at_t : ∀ s' : Fin ctx.diag.numSpiders, ctx.time (.spider s') = t →
          (∃ b hm, ctx.eCopy.symm s' = .inl ⟨(e, b), hm⟩ ∧ ¬ (b = true ∧ ctx.isHorizSpSp e)) ∨
          (∃ ha, ctx.eCopy.symm s' = .inr (.inl ⟨e, ha⟩)) := by
        intro s' hs'
        rw [ctx.time_spider] at hs'
        rcases hc' : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', ha'⟩ | ⟨s_i, _⟩
        · rw [hc', ctx.copyTime_main] at hs'
          split_ifs at hs' with hhb
          · omega
          · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
            subst he'_eq; exact Or.inl ⟨b', hm', rfl, hhb⟩
        · rw [hc', ctx.copyTime_aux] at hs'
          have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
          subst he'_eq; exact Or.inr ⟨ha', rfl⟩
        · rw [hc', ctx.copyTime_iso] at hs'; have := s_i.isLt; omega
      split
      · rename_i hw_eq
        rw [ZXGate.matchesLayer_noop_iff]
        have hno_sp : ∀ s, ¬ incSpider D s e := by
          intro s hinc
          obtain ⟨⟨_, hi⟩, ⟨_, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw_eq
          rcases incSpider_iff.mp hinc with h | h <;>
          rcases hi with h1 | h1 <;> rcases ho with h2 | h2
          all_goals first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2) |
            (rw [h1] at h2; cases h2)
        refine ⟨fun s' hs' ↦ ?_, fun w h1 h2 ↦ ?_⟩
        · rcases hsp_at_t s' hs' with ⟨b', ⟨s, hs⟩, _, _⟩ | ⟨ha, _⟩
          · exact hno_sp s (incSpider_of_ep hs)
          · exact hno_sp _ (ctx.copyOwner_aux ha)
        · rcases ctx.vert_wire w t h1 h2 with ⟨e', _, hsp', _, ht_e⟩ | ⟨e', ha', _, _, _, ht_e⟩
          · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
            rw [he'_eq, hw_eq] at hsp'; cases hsp'
          · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
            subst he'_eq; exact hno_sp _ (ctx.copyOwner_aux ha')
      · rename_i hw_eq
        exact ctx.bdrySpGate_matchesLayer e (by rw [hw_eq]; decide)
          (let ⟨s, hs⟩ := (wireClass_eq_inSp_iff.mp hw_eq).2; ⟨s, incSpider_iff.mpr hs⟩) t ht_eq
      · rename_i hw_eq
        exact ctx.bdrySpGate_matchesLayer e (by rw [hw_eq]; decide)
          (let ⟨s, hs⟩ := (wireClass_eq_spOut_iff.mp hw_eq).2; ⟨s, incSpider_iff.mpr hs⟩) t ht_eq
      · rename_i hw_eq
        have h12 := wireClass_eq_spSp_iff.mp hw_eq
        let s₁ := Classical.choose h12.1
        let s₂ := Classical.choose h12.2
        have hs₁ : epNode D e false = .spider s₁ := Classical.choose_spec h12.1
        have hs₂ : epNode D e true = .spider s₂ := Classical.choose_spec h12.2
        let c₁ : ctx.CopyType := .inl ⟨(e, false), ⟨s₁, hs₁⟩⟩
        let c₂ : ctx.CopyType := .inl ⟨(e, true), ⟨s₂, hs₂⟩⟩
        have hno_aux : ¬ ctx.isAux e := fun ha ↦
          isTrack_inl_iff.mp (Classical.choose (ctx.isAux_iff.mp ha)) hw_eq
        split_ifs with hqeq
        · change ctx.spQ s₁ = ctx.spQ s₂ at hqeq
          apply singleSpiderGate_matchesLayer; rw [isSingleSpiderLayer_iff]
          have hhor : ctx.isHorizSpSp e := ctx.isHorizSpSp_iff.mpr ⟨s₁, s₂, hs₁, hs₂, hqeq⟩
          refine ⟨⟨ctx.eCopy c₁,
            by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main]; simp [ht_eq],
            by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
            by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main hs₁],
            ctx.diag_phase_eq_phaseOf c₁,
            fun s' hs' ↦ ?_⟩, fun w' h1 h2 ↦ ?_⟩
          · rcases hsp_at_t s' hs' with ⟨b', hm', h', hnb⟩ | ⟨ha', _⟩
            · cases b'
              · exact ctx.eCopy.symm.injective (by rw [h', ctx.eCopy.symm_apply_apply])
              · exact absurd ⟨rfl, hhor⟩ hnb
            · exact absurd ha' hno_aux
          · rcases ctx.vert_wire w' t h1 h2 with ⟨e', _, _, hnh, ht_e⟩ | ⟨e', ha', _, _, _, ht_e⟩
            · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
              exact hnh (he'_eq ▸ hhor)
            · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
              exact hno_aux (he'_eq ▸ ha')
        · change ctx.spQ s₁ ≠ ctx.spQ s₂ at hqeq
          have hnot_hor : ¬ ctx.isHorizSpSp e := by
            intro h
            obtain ⟨_, _, h1, h2, hq'⟩ := ctx.isHorizSpSp_iff.mp h
            exact hqeq (ZXNode.spider.inj (hs₁.symm.trans h1) ▸
              ZXNode.spider.inj (hs₂.symm.trans h2) ▸ hq')
          apply twoSpiderGate_matchesLayer; rw [isTwoSpiderLayer_iff]
          refine ⟨ctx.eCopy c₁, ctx.eCopy c₂, ctx.eWire (.inl e),
            (fun h ↦ by
              have hc := ctx.eCopy.injective h
              have hf := congrArg (fun x : ctx.CopyType ↦
                match x with | .inl ⟨p, _⟩ => p.2 | _ => false) hc
              cases hf),
            by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main]; simp [ht_eq],
            by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
            by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main hs₁],
            ctx.diag_phase_eq_phaseOf c₁,
            by rw [ctx.time_spider, ctx.eCopy.symm_apply_apply, ctx.copyTime_main]
               simp [hnot_hor, ht_eq],
            by rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply],
            by rw [ctx.diag_color, ctx.eCopy.symm_apply_apply, ctx.copyOwner_main hs₂],
            ctx.diag_phase_eq_phaseOf c₂,
            fun s' hs' ↦ ?_,
            ctx.diag_wireKind_inl e,
            Or.inl ⟨by rw [ctx.diag_src_inl, ctx.liftEp_spider hs₁]; simp [hno_aux, c₁],
                    by rw [ctx.diag_tgt_inl, ctx.liftEp_spider hs₂]; simp [hno_aux, c₂]⟩,
            fun w' h1 h2 ↦ ?_⟩
          · rcases hsp_at_t s' hs' with ⟨b', hm', h', _⟩ | ⟨ha', _⟩
            · cases b'
              · left; exact ctx.eCopy.symm.injective (by rw [h', ctx.eCopy.symm_apply_apply])
              · right; exact ctx.eCopy.symm.injective (by rw [h', ctx.eCopy.symm_apply_apply])
            · exact absurd ha' hno_aux
          · rcases ctx.vert_wire w' t h1 h2 with ⟨e', hw', _, _, ht_e⟩ | ⟨e', ha', _, _, _, ht_e⟩
            · have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
              exact ctx.eWire.symm.injective (by rw [hw', he'_eq, ctx.eWire.symm_apply_apply])
            · exfalso; have he'_eq : e' = e := ord.injective (Fin.ext (by omega))
              exact hno_aux (he'_eq ▸ ha')

/-- **Interval-coloring quantum circuit synthesis (`main.tex:768-787`)**:
Given any wire permutation `ord` and qubit budget `Q > D.numIn` bounding `trackLoad D ord c` at
every cut `c`, there exist a fusion-equivalent ZX-diagram `D'` and a `Q`-qubit quantum circuit
`C'` realizing `D'`. -/
theorem exists_circuit_of_track_bound (D : ZXDiagram)
    (ord : Fin D.numWires ≃ Fin D.numWires) (Q : ℕ) (hIn : D.numIn < Q)
    (hcov : ∀ c : ℕ, trackLoad D ord c ≤ Q) :
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' D ∧ CircuitRealizesZX C' D' ∧ C'.numQubits = Q := by
  classical
  obtain ⟨col, hcol⟩ := exists_intervalColoring (trackL D ord) (trackR D ord)
    (trackL_le_trackR D ord) Q (fun c ↦ by rw [← trackLoad_eq]; exact hcov c)
  have hInWire_bdry : ∀ i : Fin D.numIn,
      ∃ e : Fin D.numWires, (D.src e = .input i ∨ D.tgt e = .input i) ∧ IsTrack D (.inl e) := by
    intro i; obtain ⟨e, he, _⟩ := D.input_deg_one i
    refine ⟨e, he, isTrack_inl_iff.mpr fun hsp ↦ ?_⟩
    obtain ⟨⟨_, hs⟩, ⟨_, ht⟩⟩ := wireClass_eq_spSp_iff.mp hsp
    rcases he with h | h
    · rw [hs] at h; cases h
    · rw [ht] at h; cases h
  let inWire : Fin D.numIn → Fin D.numWires := fun i ↦ Classical.choose (hInWire_bdry i)
  have hinWire_spec := fun i ↦ Classical.choose_spec (hInWire_bdry i)
  have hOutWire_bdry : ∀ o : Fin D.numOut,
      ∃ e : Fin D.numWires, (D.src e = .output o ∨ D.tgt e = .output o) ∧ IsTrack D (.inl e) := by
    intro o; obtain ⟨e, he, _⟩ := D.output_deg_one o
    refine ⟨e, he, isTrack_inl_iff.mpr fun hsp ↦ ?_⟩
    obtain ⟨⟨_, hs⟩, ⟨_, ht⟩⟩ := wireClass_eq_spSp_iff.mp hsp
    rcases he with h | h
    · rw [hs] at h; cases h
    · rw [ht] at h; cases h
  let outWire : Fin D.numOut → Fin D.numWires := fun o ↦ Classical.choose (hOutWire_bdry o)
  have houtWire_spec := fun o ↦ Classical.choose_spec (hOutWire_bdry o)
  let inQ : Fin D.numIn → Fin Q := fun i ↦ col ⟨.inl (inWire i), (hinWire_spec i).2⟩
  let outQ : Fin D.numOut → Fin Q := fun o ↦ col ⟨.inl (outWire o), (houtWire_spec o).2⟩
  have hinQ_inj : Function.Injective inQ := by
    intro i₁ i₂ heq; by_contra hne
    have hwe : inWire i₁ ≠ inWire i₂ := by
      intro hw
      have h1 : D.src (inWire i₁) = .input i₁ ∨ D.tgt (inWire i₁) = .input i₁ :=
        (hinWire_spec i₁).1
      have h2 : D.src (inWire i₂) = .input i₂ ∨ D.tgt (inWire i₂) = .input i₂ :=
        (hinWire_spec i₂).1
      rw [hw] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (ZXNode.input.inj (h1.symm.trans h2))
      · exact D.no_in_in (inWire i₂) i₁ i₂ ⟨h1, h2⟩
      · exact D.no_in_in (inWire i₂) i₂ i₁ ⟨h2, h1⟩
      · exact hne (ZXNode.input.inj (h1.symm.trans h2))
    have h0 : ∀ i, trackL D ord ⟨.inl (inWire i), (hinWire_spec i).2⟩ = 0 := by
      intro i
      cases hw : wireClass D (inWire i)
      · exact trackL_inOut hw
      · exact trackL_inSp hw
      · obtain ⟨⟨_, ho⟩, ⟨_, hs⟩⟩ := wireClass_eq_spOut_iff.mp hw
        rcases (hinWire_spec i).1 with h | h <;>
        rcases ho with h' | h' <;> rcases hs with h'' | h''
        all_goals first | (rw [h] at h'; cases h') | (rw [h] at h''; cases h'') |
          (rw [h'] at h''; cases h'')
      · exact absurd hw (isTrack_inl_iff.mp (hinWire_spec i).2)
    have hneq_u : (⟨.inl (inWire i₁), (hinWire_spec i₁).2⟩ : {x // IsTrack D x}) ≠
        ⟨.inl (inWire i₂), (hinWire_spec i₂).2⟩ := fun h ↦
      hwe (Sum.inl.inj (congrArg Subtype.val h))
    exact hcol _ _ hneq_u (by rw [h0 i₁]; exact Nat.zero_le _)
      (by rw [h0 i₂]; exact Nat.zero_le _) heq
  have houtQ_inj : Function.Injective outQ := by
    intro o₁ o₂ heq; by_contra hne
    have hwe : outWire o₁ ≠ outWire o₂ := by
      intro hw
      have h1 : D.src (outWire o₁) = .output o₁ ∨ D.tgt (outWire o₁) = .output o₁ :=
        (houtWire_spec o₁).1
      have h2 : D.src (outWire o₂) = .output o₂ ∨ D.tgt (outWire o₂) = .output o₂ :=
        (houtWire_spec o₂).1
      rw [hw] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (ZXNode.output.inj (h1.symm.trans h2))
      · exact D.no_out_out (outWire o₂) o₁ o₂ ⟨h1, h2⟩
      · exact D.no_out_out (outWire o₂) o₂ o₁ ⟨h2, h1⟩
      · exact hne (ZXNode.output.inj (h1.symm.trans h2))
    have h2m : ∀ o, trackL D ord ⟨.inl (outWire o), (houtWire_spec o).2⟩ ≤ 2 * D.numWires ∧
        trackR D ord ⟨.inl (outWire o), (houtWire_spec o).2⟩ = 2 * D.numWires := by
      intro o
      cases hw : wireClass D (outWire o)
      · rw [trackL_inOut hw, trackR_inOut hw]; exact ⟨Nat.zero_le _, rfl⟩
      · obtain ⟨⟨_, hi⟩, ⟨_, hs⟩⟩ := wireClass_eq_inSp_iff.mp hw
        exfalso
        rcases (houtWire_spec o).1 with h | h <;>
        rcases hi with h' | h' <;> rcases hs with h'' | h''
        all_goals first | (rw [h] at h'; cases h') | (rw [h] at h''; cases h'') |
          (rw [h'] at h''; cases h'')
      · rw [trackL_spOut hw, trackR_spOut hw]
        exact ⟨by have := (ord (outWire o)).isLt; omega, rfl⟩
      · exact absurd hw (isTrack_inl_iff.mp (houtWire_spec o).2)
    have hneq_u : (⟨.inl (outWire o₁), (houtWire_spec o₁).2⟩ : {x // IsTrack D x}) ≠
        ⟨.inl (outWire o₂), (houtWire_spec o₂).2⟩ := fun h ↦
      hwe (Sum.inl.inj (congrArg Subtype.val h))
    exact hcol _ _ hneq_u (by rw [(h2m o₂).2]; exact (h2m o₁).1)
      (by rw [(h2m o₁).2]; exact (h2m o₂).1) heq
  have hex_free : ∃ qFree : Fin Q, ∀ i : Fin D.numIn, inQ i ≠ qFree := by
    have hcard : (Finset.univ.image inQ).card < (Finset.univ : Finset (Fin Q)).card := by
      rw [Finset.card_image_of_injective _ hinQ_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact hIn
    have hne : (Finset.univ \ Finset.univ.image inQ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact not_le_of_gt hcard (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    obtain ⟨q₀, hq₀⟩ := hne
    exact ⟨q₀, fun i hi ↦ (Finset.mem_sdiff.mp hq₀).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩
  obtain ⟨qFree, hqFree⟩ := hex_free
  let ctx : SynthCtx D ord Q :=
    { col, hcol, inWire, hinWire_inc := fun i ↦ (hinWire_spec i).1,
      hinWire_tr := fun i ↦ (hinWire_spec i).2,
      outWire, houtWire_inc := fun o ↦ (houtWire_spec o).1,
      houtWire_tr := fun o ↦ (houtWire_spec o).2,
      hinQ_inj, houtQ_inj, qFree, hqFree, hQpos := by omega }
  refine ⟨ctx.diag, ctx.circuit, ctx.equiv, ?_, rfl⟩
  refine
    { hIn := rfl
      hOut := rfl
      exists_grid := ⟨ctx.qubit, ctx.time,
        fun i ↦ ctx.time_input i,
        fun i ↦ ctx.qubit_input i,
        fun o ↦ by simp [ctx.time_output, SynthCtx.circuit],
        fun o ↦ ctx.qubit_output o,
        fun s' ↦ by
          simpa [ctx.time_spider, SynthCtx.circuit] using ctx.copyTime_bounds (ctx.eCopy.symm s'),
        fun u v ht hq ↦ by
          cases u with
          | input i₁ =>
            cases v with
            | input i₂ =>
              rw [ctx.qubit_input, ctx.qubit_input] at hq
              exact congrArg ZXNode.input (ctx.inQ_inj hq)
            | spider s₂ =>
              exfalso; rw [ctx.time_input, ctx.time_spider] at ht
              have := (ctx.copyTime_bounds (ctx.eCopy.symm s₂)).1; omega
            | output o₂ => exfalso; rw [ctx.time_input, ctx.time_output] at ht; omega
          | spider s₁ =>
            cases v with
            | input i₂ =>
              exfalso; rw [ctx.time_spider, ctx.time_input] at ht
              have := (ctx.copyTime_bounds (ctx.eCopy.symm s₁)).1; omega
            | spider s₂ =>
              rw [ctx.time_spider, ctx.time_spider] at ht
              rw [ctx.qubit_spider, ctx.qubit_spider] at hq
              exact congrArg ZXNode.spider (ctx.eCopy.symm.injective (ctx.copyPos_inj ht hq))
            | output o₂ =>
              exfalso; rw [ctx.time_spider, ctx.time_output] at ht
              have := (ctx.copyTime_bounds (ctx.eCopy.symm s₁)).2; omega
          | output o₁ =>
            cases v with
            | input i₂ => exfalso; rw [ctx.time_output, ctx.time_input] at ht; omega
            | spider s₂ =>
              exfalso; rw [ctx.time_output, ctx.time_spider] at ht
              have := (ctx.copyTime_bounds (ctx.eCopy.symm s₂)).2; omega
            | output o₂ =>
              rw [ctx.qubit_output, ctx.qubit_output] at hq
              exact congrArg ZXNode.output (ctx.outQ_inj hq),
        ctx.wire_geom,
        ctx.layer_match⟩ }

end IntervalCircuitSynthesis

end Papers.arxiv_2407_10171
