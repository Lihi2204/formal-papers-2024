module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03569.SafetyLiveness

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Automaton Safety-Closure and Liveness-Component Constructions

This module formalizes the automaton-level safety-closure and safety-liveness decomposition
constructions from Section 2.2 of *QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`):

* `QuantAutomaton.incomingTopAuto`: the incoming-transition top-value reweighting (`main.tex:441`),
  proved exact for all prefix-independent bounded value functions (`LimInf`, `LimSup`,
  `LimInfAvg`, `LimSupAvg`).
* `QuantAutomaton.supSafetyClosureAuto`: the running-maximum `Inf`-automaton computing the exact
  safety closure of any `Sup` automaton (`main.tex:496`).
* `QuantAutomaton.detLivenessAuto`: the deterministic liveness-component automaton for `LimSup`
  and `LimInf` (`main.tex:531`).
* `QuantAutomaton.detSupLivenessAuto`: the running-maximum deterministic liveness-component
  automaton for `Sup` (`main.tex:531`).
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter

namespace QuantAutomaton

variable {α Q : Type*}

/-! ### Prefix-independent safety-closure automaton (`main.tex:441, 496`) -/

/-- Safety-closure automaton construction from `main.tex:441`: assign the top value `topQ q'` of
each target state `q'` to all incoming transitions of `q'`. -/
noncomputable def incomingTopAuto (A : QuantAutomaton α Q) (topQ : Q → ℚ) :
    QuantAutomaton α Q :=
  A.reweight fun _ _ _ q' ↦ topQ q'

@[simp]
lemma incomingTopAuto_init (A : QuantAutomaton α Q) (topQ : Q → ℚ) :
    (A.incomingTopAuto topQ).init = A.init := by
  simp [incomingTopAuto]

lemma mem_incomingTopAuto_delta (A : QuantAutomaton α Q) (topQ : Q → ℚ)
    {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ (A.incomingTopAuto topQ).delta q a ↔
      ∃ x, (x, q') ∈ A.delta q a ∧ topQ q' = y := by
  simp [incomingTopAuto, mem_reweight_delta]

/-- For any prefix-independent bounded value function `val` (`LimInf`, `LimSup`, `LimInfAvg`,
`LimSupAvg`) whose per-state top values are rational `topQ : Q → ℚ`, the `Inf`-automaton
`incomingTopAuto A topQ` computes `realSafetyClosure A val` (`main.tex:441, 496`). -/
theorem eval_incomingTopAuto_valInf_eq_realSafetyClosure [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (hpi : IsPrefixIndep val)
    (topQ : Q → ℚ) (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal val)
    (w : ωSequence α) :
    (A.incomingTopAuto topQ).eval valInf w = A.realSafetyClosure val w := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  have hstep_mono : ∀ {q q' : Q} {a : α} {x : ℚ}, (x, q') ∈ A.delta q a →
      topQ q' ≤ topQ q := by
    intro q q' a x h
    rw [← Rat.cast_le (K := ℝ), htop q', htop q]
    refine (A.fromState q').topVal_le_of_forall_eval fun w' ↦ ?_
    refine le_trans ?_ ((A.fromState q).eval_le_topVal hb ([a] ++ω w'))
    refine (A.fromState q').eval_le_of_forall_run fun ρ' ↦ ?_
    let ρ : (A.fromState q).Run ([a] ++ω w') := Run.consStep h ρ'
    have hshift : (fun i ↦ ρ.weights (i + 1)) = ρ'.weights := funext fun i ↦
      Run.consStep_weights_succ h ρ' i
    have hval : val ρ'.weights = val ρ.weights := by
      rw [← hshift]
      exact isPrefixIndep_iff.mp hpi ρ.weights (A.fromState q).minWeight (A.fromState q).maxWeight
        ((A.fromState q).run_seqBounded ρ) 1
    rw [hval]
    exact (A.fromState q).le_eval_of_run hb ρ
  have hfin_mono : ∀ {q₁ q₂ : Q} {u : List α}, FinRun A q₁ u q₂ → topQ q₂ ≤ topQ q₁ := by
    intro q₁ q₂ u r
    induction r with
    | nil _ => exact le_rfl
    | cons x h _ ih => exact ih.trans (hstep_mono h)
  have hprefix_sup : ∀ u : List α,
      (⨆ w' : ωSequence α, A.eval val (u ++ω w')) =
        sSup { r : ℝ | ∃ (q : Q), Nonempty (FinRun A A.init u q) ∧ (topQ q : ℝ) = r } := by
    intro u
    have hset_ne : { r : ℝ | ∃ (q : Q), Nonempty (FinRun A A.init u q) ∧
        (topQ q : ℝ) = r }.Nonempty := by
      obtain ⟨r⟩ := detRunState_exists_finRun A A.init u
      exact ⟨(topQ _ : ℝ), _, ⟨r⟩, rfl⟩
    have hset_bdd : BddAbove { r : ℝ | ∃ (q : Q), Nonempty (FinRun A A.init u q) ∧
        (topQ q : ℝ) = r } := by
      refine ⟨A.topVal val, ?_⟩
      rintro _ ⟨q, ⟨r⟩, rfl⟩
      rw [htop q]
      have h0 : topQ q ≤ topQ A.init := hfin_mono r
      rw [← Rat.cast_le (K := ℝ), htop q, htop A.init, A.fromState_init_self] at h0
      exact h0
    apply le_antisymm
    · refine ciSup_le fun w' ↦ A.eval_le_of_forall_run fun ρ ↦ ?_
      obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 u.length
      have htake : (u ++ω w').extract 0 (0 + u.length) = u := by
        rw [Nat.zero_add, ωSequence.extract_eq_take,
          ωSequence.take_append_of_le_length (h := le_rfl), List.take_length]
      let r' : FinRun A A.init u (ρ.states u.length) :=
        r.cast ρ.start htake (by simp)
      let ρ_tail : (A.fromState (ρ.states u.length)).Run w' := {
        states := fun i ↦ ρ.states (i + u.length)
        weights := fun i ↦ ρ.weights (i + u.length)
        start := by simp
        step := fun i ↦ by
          have hget : (u ++ω w') (i + u.length) = w' i := by
            rw [ωSequence.get_append_right' (Nat.le_add_left _ _), Nat.add_sub_cancel]
          have hadd : i + 1 + u.length = i + u.length + 1 := by omega
          simpa [fromState_delta, hget, hadd] using ρ.step (i + u.length)
      }
      have hval_eq : val ρ.weights = val ρ_tail.weights :=
        (isPrefixIndep_iff.mp hpi ρ.weights A.minWeight A.maxWeight
          (A.run_seqBounded ρ) u.length).symm
      rw [hval_eq]
      have hle_top : val ρ_tail.weights ≤ (topQ (ρ.states u.length) : ℝ) := by
        rw [htop]
        exact ((A.fromState _).le_eval_of_run hb ρ_tail).trans
          ((A.fromState _).eval_le_topVal hb w')
      exact hle_top.trans (le_csSup hset_bdd ⟨ρ.states u.length, ⟨r'⟩, rfl⟩)
    · refine csSup_le hset_ne ?_
      rintro _ ⟨q, ⟨r⟩, rfl⟩
      rw [htop q]
      refine (A.fromState q).topVal_le_of_forall_eval fun w' ↦ ?_
      have hbdd : BddAbove (Set.range fun w'' : ωSequence α ↦ A.eval val (u ++ω w'')) :=
        ⟨A.topVal val, by rintro _ ⟨w'', rfl⟩; exact A.eval_le_topVal hb _⟩
      refine le_trans ?_ (le_ciSup hbdd w')
      refine (A.fromState q).eval_le_of_forall_run fun ρ' ↦ ?_
      let ρ : A.Run (u ++ω w') := r.prependRun ρ'
      have hshift : (fun i ↦ ρ.weights (i + u.length)) = ρ'.weights := funext fun i ↦ by
        rw [FinRun.prependRun_weights_ge r ρ' (Nat.le_add_left _ _), Nat.add_sub_cancel]
      have hval_eq : val ρ'.weights = val ρ.weights := by
        rw [← hshift]
        exact isPrefixIndep_iff.mp hpi ρ.weights A.minWeight A.maxWeight
          (A.run_seqBounded ρ) u.length
      rw [hval_eq]
      exact A.le_eval_of_run hb ρ
  have hinf_bdd : BddBelow (Set.range fun n : ℕ ↦
      ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) :=
    ⟨A.botVal val, by
      rintro _ ⟨n, rfl⟩
      have hbdd : BddAbove (Set.range fun w' ↦ A.eval val (w.take n ++ω w')) :=
        ⟨A.topVal val, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal hb _⟩
      exact (A.botVal_le_eval hb (w.take n ++ω w.drop n)).trans (le_ciSup hbdd (w.drop n))⟩
  apply le_antisymm
  · refine (A.incomingTopAuto topQ).eval_le_of_forall_run fun ρ ↦ ?_
    rw [realSafetyClosure_eq]
    refine le_ciInf fun n ↦ ?_
    cases n with
    | zero =>
      rw [ωSequence.take_zero, hprefix_sup []]
      obtain ⟨x₀, hx₀, hwx₀⟩ := (A.mem_incomingTopAuto_delta topQ).mp (ρ.step 0)
      have hle_init : topQ (ρ.states 1) ≤ topQ A.init := by
        have hst0 : ρ.states 0 = A.init := by simpa using ρ.start
        rw [hst0] at hx₀
        exact hstep_mono hx₀
      have h1 : valInf ρ.weights ≤ (ρ.weights 0 : ℝ) :=
        (le_valInf_iff_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ) _).mp le_rfl 0
      rw [← hwx₀] at h1
      have hset_bdd : BddAbove { r : ℝ | ∃ (q : Q), Nonempty (FinRun A A.init [] q) ∧
          (topQ q : ℝ) = r } := by
        refine ⟨(topQ A.init : ℝ), ?_⟩
        rintro _ ⟨q, ⟨r⟩, rfl⟩
        exact Rat.cast_le.mpr (hfin_mono r)
      exact (h1.trans (Rat.cast_le.mpr hle_init)).trans
        (le_csSup hset_bdd ⟨A.init, ⟨.nil A.init⟩, rfl⟩)
    | succ m =>
      rw [hprefix_sup (w.take (m + 1))]
      have hstep_all : ∀ i, ∃ x, (x, ρ.states (i + 1)) ∈ A.delta (ρ.states i) (w i) ∧
          topQ (ρ.states (i + 1)) = ρ.weights i := fun i ↦
        (A.mem_incomingTopAuto_delta topQ).mp (ρ.step i)
      let ρA : A.Run w := {
        states := ρ.states
        weights := fun i ↦ (hstep_all i).choose
        start := by simpa using ρ.start
        step := fun i ↦ (hstep_all i).choose_spec.1
      }
      obtain ⟨r, _⟩ := ρA.exists_extractFinRun 0 (m + 1)
      have htake : w.extract 0 (0 + (m + 1)) = w.take (m + 1) := by
        rw [Nat.zero_add, ωSequence.extract_eq_take]
      let r' : FinRun A A.init (w.take (m + 1)) (ρ.states (m + 1)) :=
        r.cast ρA.start htake (by simp [ρA])
      have h1 : valInf ρ.weights ≤ (ρ.weights m : ℝ) :=
        (le_valInf_iff_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ) _).mp le_rfl m
      rw [← (hstep_all m).choose_spec.2] at h1
      have hset_bdd : BddAbove { r : ℝ | ∃ (q : Q), Nonempty (FinRun A A.init (w.take (m + 1)) q) ∧
          (topQ q : ℝ) = r } := by
        refine ⟨(topQ A.init : ℝ), ?_⟩
        rintro _ ⟨q, ⟨r₀⟩, rfl⟩
        exact Rat.cast_le.mpr (hfin_mono r₀)
      exact h1.trans (le_csSup hset_bdd ⟨ρ.states (m + 1), ⟨r'⟩, rfl⟩)
  · let Qvals : Finset ℚ := (Finset.univ : Finset Q).image topQ
    have hsup_mem : ∀ n : ℕ, ∃ c ∈ Qvals,
        (⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) = (c : ℝ) := by
      intro n
      rw [hprefix_sup (w.take n)]
      classical
      let Tn : Finset ℚ := Qvals.filter fun c ↦
        ∃ q : Q, Nonempty (FinRun A A.init (w.take n) q) ∧ topQ q = c
      obtain ⟨r₀⟩ := detRunState_exists_finRun A A.init (w.take n)
      have hTn_ne : Tn.Nonempty := ⟨topQ _, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, _, ⟨r₀⟩, rfl⟩⟩
      let c := Tn.max' hTn_ne
      obtain ⟨hcQ, q, ⟨rq⟩, hcq⟩ := Finset.mem_filter.mp (Finset.max'_mem Tn hTn_ne)
      refine ⟨c, hcQ, le_antisymm ?_ ?_⟩
      · refine csSup_le ⟨(c : ℝ), q, ⟨rq⟩, by rw [hcq]⟩ ?_
        rintro _ ⟨q', ⟨rq'⟩, rfl⟩
        exact Rat.cast_le.mpr (Finset.le_max' Tn (topQ q') (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩, q', ⟨rq'⟩, rfl⟩))
      · have hbdd : BddAbove { r : ℝ | ∃ q' : Q, Nonempty (FinRun A A.init (w.take n) q') ∧
            (topQ q' : ℝ) = r } := by
          refine ⟨(c : ℝ), ?_⟩
          rintro _ ⟨q', ⟨rq'⟩, rfl⟩
          exact Rat.cast_le.mpr (Finset.le_max' Tn (topQ q') (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩, q', ⟨rq'⟩, rfl⟩))
        exact le_csSup hbdd ⟨q, ⟨rq⟩, by rw [hcq]⟩
    classical
    let cseq : ℕ → ℚ := fun n ↦ (hsup_mem n).choose
    obtain ⟨c, _, hc_val⟩ := valInf_mem_of_finite_range (fun n ↦ (hsup_mem n).choose_spec.1)
    have hcl_eq : A.realSafetyClosure val w = (c : ℝ) := by
      rw [realSafetyClosure_eq]
      have : (fun n ↦ ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) = fun n ↦ (cseq n : ℝ) :=
        funext fun n ↦ (hsup_mem n).choose_spec.2
      rw [this, ← valInf_eq_iInf]
      exact hc_val
    rw [hcl_eq]
    have hfin : ∀ n : ℕ, ∃ (q : Q) (r : FinRun (A.incomingTopAuto topQ)
        (A.incomingTopAuto topQ).init (w.take n) q), ∀ y ∈ r.weights, c ≤ y := by
      intro n
      have hge : (c : ℝ) ≤ ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w') := by
        rw [← hcl_eq, realSafetyClosure_eq]
        exact ciInf_le hinf_bdd n
      rw [hprefix_sup (w.take n)] at hge
      let Tn : Finset ℚ := Qvals.filter fun d ↦
        ∃ q : Q, Nonempty (FinRun A A.init (w.take n) q) ∧ topQ q = d
      obtain ⟨r₀⟩ := detRunState_exists_finRun A A.init (w.take n)
      have hTn_ne : Tn.Nonempty := ⟨topQ _, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, _, ⟨r₀⟩, rfl⟩⟩
      let d := Tn.max' hTn_ne
      obtain ⟨_, q, ⟨rq⟩, hdq⟩ := Finset.mem_filter.mp (Finset.max'_mem Tn hTn_ne)
      have hcd : c ≤ d := by
        rw [← Rat.cast_le (K := ℝ)]
        refine hge.trans (csSup_le ⟨(d : ℝ), q, ⟨rq⟩, by rw [hdq]⟩ ?_)
        rintro _ ⟨q', ⟨rq'⟩, rfl⟩
        exact Rat.cast_le.mpr (Finset.le_max' Tn (topQ q') (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩, q', ⟨rq'⟩, rfl⟩))
      have hlift : ∀ {q₁ q₂ : Q} {u : List α} (r : FinRun A q₁ u q₂),
          c ≤ topQ q₂ →
          ∃ r' : FinRun (A.incomingTopAuto topQ) q₁ u q₂, ∀ y ∈ r'.weights, c ≤ y := by
        intro q₁ q₂ u r hq₂
        induction r with
        | nil q₀ => exact ⟨.nil q₀, by simp⟩
        | @cons qa qb qc a' u' x h rest ih =>
          obtain ⟨r', hr'⟩ := ih hq₂
          have hqb : c ≤ topQ qb := hq₂.trans (hfin_mono rest)
          have hstep' : (topQ qb, qb) ∈ (A.incomingTopAuto topQ).delta qa a' :=
            (A.mem_incomingTopAuto_delta topQ).mpr ⟨x, h, rfl⟩
          refine ⟨.cons (topQ qb) hstep' r', fun y hy ↦ ?_⟩
          rw [FinRun.weights_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hqb
          · exact hr' y hy'
      obtain ⟨r', hr'⟩ := hlift rq (by rw [hdq]; exact hcd)
      exact ⟨q, r'.cast (by simp) rfl rfl, by simpa using hr'⟩
    obtain ⟨ρ, hρ⟩ := exists_run_ge_of_forall_finRun w c hfin
    exact le_trans ((le_valInf_iff_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ)
      (c : ℝ)).mpr fun i ↦ Rat.cast_le.mpr (hρ i))
      ((A.incomingTopAuto topQ).le_eval_of_run valBounded_valInf ρ)

/-! ### Running-max safety-closure construction for `Sup` automata (`main.tex:496`) -/

/-- State space for the `Inf`-automaton safety closure of a `Sup` automaton: pairs `(q, m)` where
`m : Option { x : ℚ // x ∈ A.weights }` records the maximum weight seen so far (or `none`
initially). -/
abbrev SupClosureState [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :=
  Q × Option { x : ℚ // x ∈ A.weights }

/-- Potential `g(q, m) = max(m, topVal(A^q))` on `SupClosureState A`. -/
noncomputable def supClosurePot [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (topQ : Q → ℚ) : SupClosureState A → ℚ
  | (q, none) => topQ q
  | (q, some m) => max m.1 (topQ q)

/-- Running-max `Inf`-automaton computing the safety closure of a `Sup` automaton
(`main.tex:496`). -/
noncomputable def supSafetyClosureAuto [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (topQ : Q → ℚ) : QuantAutomaton α (SupClosureState A) where
  init := (A.init, none)
  delta s a := by
    classical
    exact (A.delta s.1 a).attach.image fun p ↦
      let m' : { x : ℚ // x ∈ A.weights } :=
        match s.2 with
        | none => ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩
        | some m =>
          if m.1 ≤ p.1.1 then ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩ else m
      (max m'.1 (topQ p.1.2), (p.1.2, some m'))
  total s a := by
    classical
    obtain ⟨p, hp⟩ := A.total s.1 a
    exact ⟨_, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

private lemma supSafetyClosureAuto_step_spec [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (topQ : Q → ℚ) {s s' : SupClosureState A} {a : α} {y : ℚ} :
    (y, s') ∈ (A.supSafetyClosureAuto topQ).delta s a ↔
      ∃ (x : ℚ) (hx : (x, s'.1) ∈ A.delta s.1 a),
        s'.2 = some (match s.2 with
          | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
          | some m => if m.1 ≤ x then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m) ∧
        y = supClosurePot A topQ s' := by
  classical
  simp only [supSafetyClosureAuto, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists]
  constructor
  · rintro ⟨x, q', hx, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hy, hs'⟩
    have hq' : q' = s'.1 := congrArg Prod.fst hs'
    subst hq'
    refine ⟨x, hx, (congrArg Prod.snd hs').symm, ?_⟩
    rw [← hs'] at *
    simp only [supClosurePot, ← hy]
  · rintro ⟨x, hx, hm, hy⟩
    refine ⟨x, s'.1, hx, ?_⟩
    refine Prod.ext ?_ ?_
    · rw [hy]
      rcases s' with ⟨q', ms'⟩
      simp only at hm ⊢
      rw [hm]
      rfl
    · exact Prod.ext rfl hm.symm

/-- `supSafetyClosureAuto A topQ` (with value function `Inf`) computes `realSafetyClosure A valSup`
for every `Sup` automaton `A` (`main.tex:496`). -/
theorem eval_supSafetyClosureAuto_valInf_eq [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (topQ : Q → ℚ)
    (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal valSup) (w : ωSequence α) :
    (A.supSafetyClosureAuto topQ).eval valInf w = A.realSafetyClosure valSup w := by
  classical
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  have hstep_sup : ∀ {q q' : Q} {a : α} {x : ℚ}, (x, q') ∈ A.delta q a →
      max x (topQ q') ≤ topQ q := by
    intro q q' a x h
    rw [← Rat.cast_le (K := ℝ), Rat.cast_max, htop q', htop q]
    refine max_le ?_ ?_
    · obtain ⟨ρ'⟩ := (A.fromState q').run_nonempty (ωSequence.const a)
      let ρ : (A.fromState q).Run ([a] ++ω ωSequence.const a) := Run.consStep h ρ'
      have h0 : ρ.weights 0 = x := Run.consStep_weights_zero h ρ'
      have hle : (x : ℝ) ≤ valSup ρ.weights :=
        (le_valSup_iff_of_finite_range ((A.fromState q).run_weights_mem ρ) (x : ℝ)).mpr
          ⟨0, by rw [h0]⟩
      exact hle.trans (((A.fromState q).le_eval_of_run valBounded_valSup ρ).trans
        ((A.fromState q).eval_le_topVal valBounded_valSup _))
    · refine (A.fromState q').topVal_le_of_forall_eval fun w' ↦ ?_
      refine ((A.fromState q').eval_le_of_forall_run fun ρ' ↦ ?_).trans
        ((A.fromState q).eval_le_topVal valBounded_valSup ([a] ++ω w'))
      let ρ : (A.fromState q).Run ([a] ++ω w') := Run.consStep h ρ'
      obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range ((A.fromState q').run_weights_mem ρ')
      obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range ((A.fromState q').run_weights_mem ρ')
        (y : ℝ)).mp (by rw [hy])
      have hle : (y : ℝ) ≤ valSup ρ.weights := by
        rw [le_valSup_iff_of_finite_range ((A.fromState q).run_weights_mem ρ)]
        exact ⟨i + 1, by rw [Run.consStep_weights_succ h ρ' i]; exact hi⟩
      rw [hy]
      exact hle.trans ((A.fromState q).le_eval_of_run valBounded_valSup ρ)
  have hpot_mono : ∀ {s s' : SupClosureState A} {a : α} {y : ℚ},
      (y, s') ∈ (A.supSafetyClosureAuto topQ).delta s a →
      supClosurePot A topQ s' ≤ supClosurePot A topQ s ∧ y = supClosurePot A topQ s' := by
    intro s s' a y h
    obtain ⟨x, hx, hm, hy⟩ := (supSafetyClosureAuto_step_spec A topQ).mp h
    refine ⟨?_, hy⟩
    have hs_step := hstep_sup hx
    rcases s with ⟨q, ms⟩
    rcases s' with ⟨q', ms'⟩
    simp only at hm hs_step ⊢
    rw [hm]
    cases ms with
    | none => simpa [supClosurePot] using hs_step
    | some m =>
      simp only [supClosurePot]
      split_ifs with hle
      · exact max_le (le_trans (le_max_left _ _) (hs_step.trans (le_max_right _ _)))
          (le_trans (le_max_right _ _) (hs_step.trans (le_max_right _ _)))
      · exact max_le (le_max_left _ _)
          (le_trans (le_max_right _ _) (hs_step.trans (le_max_right _ _)))
  have hrun_max : ∀ {s : SupClosureState A} {u : List α},
      FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u s →
      ∃ r : FinRun A A.init u s.1,
        (s.2 = none → u = []) ∧
        (∀ m : { x : ℚ // x ∈ A.weights }, s.2 = some m →
          ∃ hu : u ≠ [], r.maxWeight hu = m.1) := by
    have hgen : ∀ (n : ℕ) (u : List α), u.length = n → ∀ (s : SupClosureState A),
        FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u s →
        ∃ r : FinRun A A.init u s.1,
          (s.2 = none → u = []) ∧
          (∀ m : { x : ℚ // x ∈ A.weights }, s.2 = some m →
            ∃ hu : u ≠ [], r.maxWeight hu = m.1) := by
      intro n
      induction n with
      | zero =>
        intro u hlen s r
        have hu : u = [] := List.eq_nil_of_length_eq_zero hlen
        subst hu
        cases r
        exact ⟨.nil A.init, fun _ ↦ rfl, fun _ h ↦ nomatch h⟩
      | succ k ih =>
        intro u hlen s r
        have hne : u ≠ [] := by intro h; simp [h] at hlen
        rcases List.eq_nil_or_concat u with rfl | ⟨u₀, a, rfl⟩
        · exact False.elim (hne rfl)
        rw [List.concat_eq_append] at hlen r ⊢
        have hlen₀ : u₀.length = k := by simp at hlen; omega
        obtain ⟨s₀, r₀, r₁, _⟩ := r.exists_split_append
        obtain ⟨rA₀, hnone₀, hsome₀⟩ := ih u₀ hlen₀ s₀ r₀
        cases r₁ with
        | cons y hy rnil =>
          cases rnil
          obtain ⟨x, hx, hm, _⟩ := (supSafetyClosureAuto_step_spec A topQ).mp hy
          let rA : FinRun A A.init (u₀ ++ [a]) s.1 := rA₀.comp (.cons x hx (.nil s.1))
          refine ⟨rA, ⟨fun hnone ↦ by rw [hm] at hnone; exact absurd hnone (Option.some_ne_none _),
            ?_⟩⟩
          intro m hms
          have hne_app : u₀ ++ [a] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil u₀ (List.cons_ne_nil a [])
          refine ⟨hne_app, ?_⟩
          rw [hm] at hms
          have hm_eq := Option.some.inj hms
          have h1 : (FinRun.cons x hx (.nil s.1)).maxWeight (List.cons_ne_nil a []) = x := by
            have hmem := (FinRun.cons x hx (.nil s.1)).maxWeight_mem_weights (List.cons_ne_nil a [])
            simpa using hmem
          cases hs₀ : s₀.2 with
          | none =>
            have hu₀ : u₀ = [] := hnone₀ hs₀
            subst hu₀
            rw [hs₀] at hm_eq
            have hval : m.1 = x := by rw [← hm_eq]
            have hmem := rA.maxWeight_mem_weights hne_app
            have hnil_w : rA₀.weights = [] := List.eq_nil_of_length_eq_zero (by simp)
            rw [hval]
            simpa [rA, hnil_w] using hmem
          | some m₀ =>
            obtain ⟨hu₀, hmax₀⟩ := hsome₀ m₀ hs₀
            rw [hs₀] at hm_eq
            have hcomp := rA₀.maxWeight_comp hu₀ (List.cons_ne_nil a []) (.cons x hx (.nil s.1))
            have hmax_eq : rA.maxWeight hne_app = max m₀.1 x := by
              rw [hcomp, hmax₀, h1]
            rw [hmax_eq, ← hm_eq]
            dsimp only
            split_ifs with hle
            · exact max_eq_right hle
            · exact max_eq_left (le_of_not_ge hle)
    intro s u r
    exact hgen u.length u rfl s r
  have hlift_sup : ∀ {q : Q} {u : List α} (r : FinRun A A.init u q),
      ∃ (m : Option { x : ℚ // x ∈ A.weights }),
        Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u (q, m)) ∧
        (m = none → u = []) ∧
        (∀ m' : { x : ℚ // x ∈ A.weights }, m = some m' →
          ∃ hu : u ≠ [], r.maxWeight hu = m'.1) := by
    have hgen : ∀ (n : ℕ) (u : List α), u.length = n → ∀ (q : Q) (r : FinRun A A.init u q),
        ∃ (m : Option { x : ℚ // x ∈ A.weights }),
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u (q, m)) ∧
          (m = none → u = []) ∧
          (∀ m' : { x : ℚ // x ∈ A.weights }, m = some m' →
            ∃ hu : u ≠ [], r.maxWeight hu = m'.1) := by
      intro n
      induction n with
      | zero =>
        intro u hlen q r
        have hu : u = [] := List.eq_nil_of_length_eq_zero hlen
        subst hu
        cases r
        exact ⟨none, ⟨.nil (A.init, none)⟩, fun _ ↦ rfl, fun _ h ↦ nomatch h⟩
      | succ k ih =>
        intro u hlen q r
        have hne : u ≠ [] := by intro h; simp [h] at hlen
        rcases List.eq_nil_or_concat u with rfl | ⟨u₀, a, rfl⟩
        · exact False.elim (hne rfl)
        revert hne; revert hlen; revert r
        rw [List.concat_eq_append]
        intro r hlen hne
        have hlen₀ : u₀.length = k := by simp at hlen; omega
        obtain ⟨q₀, r₀, r₁, hw⟩ := r.exists_split_append
        obtain ⟨m₀, ⟨r₀'⟩, hnone₀, hsome₀⟩ := ih u₀ hlen₀ q₀ r₀
        cases r₁ with
        | cons x hx rnil =>
          cases rnil
          let m₁ : { x : ℚ // x ∈ A.weights } :=
            match m₀ with
            | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
            | some m => if m.1 ≤ x then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m
          have hstep : (supClosurePot A topQ (q, some m₁), (q, some m₁)) ∈
              (A.supSafetyClosureAuto topQ).delta (q₀, m₀) a :=
            (supSafetyClosureAuto_step_spec A topQ).mpr
              ⟨x, hx, by cases m₀ <;> simp [m₁], rfl⟩
          refine ⟨some m₁, ⟨r₀'.comp (.cons _ hstep (.nil _))⟩,
            fun h ↦ absurd h (Option.some_ne_none _), ?_⟩
          intro m' hm'
          have hm'_eq : m₁ = m' := Option.some.inj hm'
          subst hm'_eq
          refine ⟨hne, ?_⟩
          have hmax_from_weights : ∀ (w_r : ℚ), (∀ z ∈ r.weights, z ≤ w_r) → w_r ∈ r.weights →
              r.maxWeight hne = w_r := fun w_r hle hmem ↦
            le_antisymm (hle _ (r.maxWeight_mem_weights hne))
              (r.le_maxWeight_of_mem_weights hne hmem)
          cases m₀ with
          | none =>
            have hu₀ : u₀ = [] := hnone₀ rfl
            subst hu₀
            cases r₀
            have hrw : r.weights = [x] := by simpa using hw
            exact hmax_from_weights x
              (fun z hz ↦ by rw [hrw, List.mem_singleton] at hz; exact hz.le) (by rw [hrw]; simp)
          | some m =>
            obtain ⟨hu₀, hmax₀⟩ := hsome₀ m rfl
            have hrw : r.weights = r₀.weights ++ [x] := by simpa using hw
            simp only [m₁]
            split_ifs with hle
            · refine hmax_from_weights x (fun z hz ↦ ?_) (by rw [hrw]; simp)
              rw [hrw, List.mem_append, List.mem_singleton] at hz
              rcases hz with h1 | rfl
              · exact (r₀.le_maxWeight_of_mem_weights hu₀ h1).trans (hmax₀.le.trans hle)
              · exact le_rfl
            · refine hmax_from_weights m.1 (fun z hz ↦ ?_) ?_
              · rw [hrw, List.mem_append, List.mem_singleton] at hz
                rcases hz with h1 | rfl
                · exact (r₀.le_maxWeight_of_mem_weights hu₀ h1).trans hmax₀.le
                · exact le_of_not_ge hle
              · rw [hrw, List.mem_append]
                exact Or.inl (hmax₀ ▸ r₀.maxWeight_mem_weights hu₀)
    intro q u r
    exact hgen u.length u rfl q r
  have hfin_pot_mono : ∀ {s₁ s₂ : SupClosureState A} {u : List α},
      FinRun (A.supSafetyClosureAuto topQ) s₁ u s₂ →
      supClosurePot A topQ s₂ ≤ supClosurePot A topQ s₁ := by
    intro s₁ s₂ u r
    induction r with
    | nil _ => exact le_rfl
    | cons _ h _ ih => exact ih.trans (hpot_mono h).1
  have hprefix_sup : ∀ u : List α,
      (⨆ w' : ωSequence α, A.eval valSup (u ++ω w')) =
        sSup { r : ℝ | ∃ s : SupClosureState A,
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u s) ∧
          (supClosurePot A topQ s : ℝ) = r } := by
    intro u
    have hset_ne : { r : ℝ | ∃ s : SupClosureState A,
        Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u s) ∧
        (supClosurePot A topQ s : ℝ) = r }.Nonempty := by
      obtain ⟨r⟩ := detRunState_exists_finRun (A.supSafetyClosureAuto topQ) (A.init, none) u
      exact ⟨(supClosurePot A topQ _ : ℝ), _, ⟨r⟩, rfl⟩
    have hset_bdd : BddAbove { r : ℝ | ∃ s : SupClosureState A,
        Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) u s) ∧
        (supClosurePot A topQ s : ℝ) = r } := by
      refine ⟨(supClosurePot A topQ (A.init, none) : ℝ), ?_⟩
      rintro _ ⟨s, ⟨r⟩, rfl⟩
      exact Rat.cast_le.mpr (hfin_pot_mono r)
    apply le_antisymm
    · refine ciSup_le fun w' ↦ A.eval_le_of_forall_run fun ρ ↦ ?_
      obtain ⟨r, hr⟩ := ρ.exists_extractFinRun 0 u.length
      have htake : (u ++ω w').extract 0 (0 + u.length) = u := by
        rw [Nat.zero_add, ωSequence.extract_eq_take,
          ωSequence.take_append_of_le_length (h := le_rfl), List.take_length]
      let rA : FinRun A A.init u (ρ.states u.length) := r.cast ρ.start htake (by simp)
      obtain ⟨m, ⟨r'⟩, hnone, hsome⟩ := hlift_sup rA
      have hle_pot : valSup ρ.weights ≤ (supClosurePot A topQ (ρ.states u.length, m) : ℝ) := by
        obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (A.run_weights_mem ρ)
        obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) (y : ℝ)).mp
          (by rw [hy])
        rw [hy]
        by_cases hlt : i < u.length
        · cases m with
          | none =>
            have hu := hnone rfl
            simp [hu] at hlt
          | some m' =>
            obtain ⟨hu, hmax⟩ := hsome m' rfl
            have hmem_w : ρ.weights i ∈ rA.weights := by
              rw [FinRun.weights_cast, hr, List.mem_ofFn]
              exact ⟨⟨i, hlt⟩, by simp⟩
            have hle_m : ρ.weights i ≤ m'.1 := hmax ▸ rA.le_maxWeight_of_mem_weights hu hmem_w
            exact hi.trans ((Rat.cast_le.mpr hle_m).trans (by
              simp only [supClosurePot, Rat.cast_max]; exact le_max_left _ _))
        · push Not at hlt
          let ρ_tail : (A.fromState (ρ.states u.length)).Run w' := {
            states := fun j ↦ ρ.states (j + u.length)
            weights := fun j ↦ ρ.weights (j + u.length)
            start := by simp
            step := fun j ↦ by
              have hget : (u ++ω w') (j + u.length) = w' j := by
                rw [ωSequence.get_append_right' (Nat.le_add_left _ _), Nat.add_sub_cancel]
              have hadd : j + 1 + u.length = j + u.length + 1 := by omega
              simpa [fromState_delta, hget, hadd] using ρ.step (j + u.length)
          }
          have hwt : ρ_tail.weights (i - u.length) = ρ.weights i := by
            change ρ.weights (i - u.length + u.length) = ρ.weights i
            rw [Nat.sub_add_cancel hlt]
          have hle_top : (ρ.weights i : ℝ) ≤ (topQ (ρ.states u.length) : ℝ) := by
            rw [htop]
            have h1 : (ρ.weights i : ℝ) ≤ valSup ρ_tail.weights :=
              (le_valSup_iff_of_finite_range ((A.fromState _).run_weights_mem ρ_tail) _).mpr
                ⟨i - u.length, by rw [hwt]⟩
            exact h1.trans (((A.fromState _).le_eval_of_run valBounded_valSup ρ_tail).trans
              ((A.fromState _).eval_le_topVal valBounded_valSup w'))
          exact hi.trans (hle_top.trans (by
            cases m <;> simp [supClosurePot, Rat.cast_max]))
      exact hle_pot.trans (le_csSup hset_bdd ⟨(ρ.states u.length, m), ⟨r'⟩, rfl⟩)
    · refine csSup_le hset_ne ?_
      rintro _ ⟨⟨q, ms⟩, ⟨r'⟩, rfl⟩
      obtain ⟨rA, _, hsome⟩ := hrun_max r'
      have hbdd : BddAbove (Set.range fun w' : ωSequence α ↦ A.eval valSup (u ++ω w')) :=
        ⟨A.topVal valSup, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valSup _⟩
      obtain ⟨w₀, x₀, _, hw₀eq, htop₀⟩ :=
        (A.fromState q).exists_word_eval_eq_topVal_of_val_mem_weights valSup
          (A.fromState q).valSup_run_mem_weights
      obtain ⟨ρ₀, x₁, _, hρ₀eq, hw₁eq⟩ :=
        (A.fromState q).eval_attained_of_val_mem_weights valSup
          (A.fromState q).valSup_run_mem_weights w₀
      have hρ₀_top : valSup ρ₀.weights = (topQ q : ℝ) := by
        rw [hρ₀eq, ← hw₁eq, hw₀eq, ← htop₀, htop q]
      let ρ : A.Run (u ++ω w₀) := rA.prependRun ρ₀
      refine le_trans ?_ ((A.le_eval_of_run valBounded_valSup ρ).trans (le_ciSup hbdd w₀))
      have hge_top : (topQ q : ℝ) ≤ valSup ρ.weights := by
        rw [← hρ₀_top]
        obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range ((A.fromState q).run_weights_mem ρ₀)
        obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range ((A.fromState q).run_weights_mem ρ₀)
          (y : ℝ)).mp (by rw [hy])
        rw [hy, le_valSup_iff_of_finite_range (A.run_weights_mem ρ)]
        exact ⟨i + u.length, by
          rw [FinRun.prependRun_weights_ge rA ρ₀ (Nat.le_add_left _ _), Nat.add_sub_cancel];
          exact hi⟩
      cases ms with
      | none => exact hge_top
      | some m =>
        obtain ⟨hu, hmax⟩ := hsome m rfl
        simp only [supClosurePot, Rat.cast_max]
        refine max_le ?_ hge_top
        have hm_mem : m.1 ∈ rA.weights := hmax ▸ rA.maxWeight_mem_weights hu
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm_mem
        have hi' : i < u.length := by rwa [rA.length_weights] at hi
        rw [le_valSup_iff_of_finite_range (A.run_weights_mem ρ)]
        exact ⟨i, by rw [FinRun.prependRun_weights_lt rA ρ₀ hi', hget]⟩
  have hinf_bdd : BddBelow (Set.range fun n : ℕ ↦
      ⨆ w' : ωSequence α, A.eval valSup (w.take n ++ω w')) :=
    ⟨A.botVal valSup, by
      rintro _ ⟨n, rfl⟩
      have hbdd : BddAbove (Set.range fun w' ↦ A.eval valSup (w.take n ++ω w')) :=
        ⟨A.topVal valSup, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valSup _⟩
      exact (A.botVal_le_eval valBounded_valSup (w.take n ++ω w.drop n)).trans
        (le_ciSup hbdd (w.drop n))⟩
  apply le_antisymm
  · refine (A.supSafetyClosureAuto topQ).eval_le_of_forall_run fun ρ ↦ ?_
    rw [realSafetyClosure_eq]
    refine le_ciInf fun n ↦ ?_
    cases n with
    | zero =>
      rw [ωSequence.take_zero, hprefix_sup []]
      have h0 := hpot_mono (ρ.step 0)
      have hst0 : ρ.states 0 = (A.init, none) := ρ.start
      have hle_init : supClosurePot A topQ (ρ.states 1) ≤ supClosurePot A topQ (A.init, none) := by
        rw [← hst0]; exact h0.1
      have h1 : valInf ρ.weights ≤ (ρ.weights 0 : ℝ) :=
        (le_valInf_iff_of_finite_range ((A.supSafetyClosureAuto topQ).run_weights_mem ρ) _).mp
          le_rfl 0
      rw [h0.2] at h1
      have hset_bdd : BddAbove { r : ℝ | ∃ s : SupClosureState A,
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) [] s) ∧
          (supClosurePot A topQ s : ℝ) = r } := by
        refine ⟨(supClosurePot A topQ (A.init, none) : ℝ), ?_⟩
        rintro _ ⟨s, ⟨r₀⟩, rfl⟩
        exact Rat.cast_le.mpr (hfin_pot_mono r₀)
      exact (h1.trans (Rat.cast_le.mpr hle_init)).trans
        (le_csSup hset_bdd ⟨(A.init, none), ⟨.nil _⟩, rfl⟩)
    | succ m =>
      rw [hprefix_sup (w.take (m + 1))]
      obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 (m + 1)
      have htake : w.extract 0 (0 + (m + 1)) = w.take (m + 1) := by
        rw [Nat.zero_add, ωSequence.extract_eq_take]
      let r' : FinRun (A.supSafetyClosureAuto topQ) (A.init, none)
          (w.take (m + 1)) (ρ.states (m + 1)) := r.cast ρ.start htake (by simp)
      have h1 : valInf ρ.weights ≤ (ρ.weights m : ℝ) :=
        (le_valInf_iff_of_finite_range ((A.supSafetyClosureAuto topQ).run_weights_mem ρ) _).mp
          le_rfl m
      rw [(hpot_mono (ρ.step m)).2] at h1
      have hset_bdd : BddAbove { r : ℝ | ∃ s : SupClosureState A,
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) (w.take (m + 1)) s) ∧
          (supClosurePot A topQ s : ℝ) = r } := by
        refine ⟨(supClosurePot A topQ (A.init, none) : ℝ), ?_⟩
        rintro _ ⟨s, ⟨r₀⟩, rfl⟩
        exact Rat.cast_le.mpr (hfin_pot_mono r₀)
      exact h1.trans (le_csSup hset_bdd ⟨ρ.states (m + 1), ⟨r'⟩, rfl⟩)
  · let Svals : Finset ℚ := (Finset.univ : Finset (SupClosureState A)).image (supClosurePot A topQ)
    have hsup_mem : ∀ n : ℕ, ∃ c ∈ Svals,
        (⨆ w' : ωSequence α, A.eval valSup (w.take n ++ω w')) = (c : ℝ) := by
      intro n
      rw [hprefix_sup (w.take n)]
      let Tn : Finset ℚ := Svals.filter fun c ↦
        ∃ s : SupClosureState A,
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) (w.take n) s) ∧
          supClosurePot A topQ s = c
      obtain ⟨r₀⟩ := detRunState_exists_finRun (A.supSafetyClosureAuto topQ) (A.init, none)
        (w.take n)
      have hTn_ne : Tn.Nonempty := ⟨supClosurePot A topQ _, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, _, ⟨r₀⟩, rfl⟩⟩
      let c := Tn.max' hTn_ne
      obtain ⟨hcS, s, ⟨rs⟩, hcs⟩ := Finset.mem_filter.mp (Finset.max'_mem Tn hTn_ne)
      refine ⟨c, hcS, le_antisymm ?_ ?_⟩
      · refine csSup_le ⟨(c : ℝ), s, ⟨rs⟩, by rw [hcs]⟩ ?_
        rintro _ ⟨s', ⟨rs'⟩, rfl⟩
        exact Rat.cast_le.mpr (Finset.le_max' Tn (supClosurePot A topQ s') (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩, s', ⟨rs'⟩, rfl⟩))
      · have hbdd : BddAbove { r : ℝ | ∃ s' : SupClosureState A,
            Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) (w.take n) s') ∧
            (supClosurePot A topQ s' : ℝ) = r } := by
          refine ⟨(c : ℝ), ?_⟩
          rintro _ ⟨s', ⟨rs'⟩, rfl⟩
          exact Rat.cast_le.mpr (Finset.le_max' Tn (supClosurePot A topQ s') (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩, s', ⟨rs'⟩, rfl⟩))
        exact le_csSup hbdd ⟨s, ⟨rs⟩, by rw [hcs]⟩
    let cseq : ℕ → ℚ := fun n ↦ (hsup_mem n).choose
    obtain ⟨c, _, hc_val⟩ := valInf_mem_of_finite_range (fun n ↦ (hsup_mem n).choose_spec.1)
    have hcl_eq : A.realSafetyClosure valSup w = (c : ℝ) := by
      rw [realSafetyClosure_eq]
      have : (fun n ↦ ⨆ w' : ωSequence α, A.eval valSup (w.take n ++ω w')) =
          fun n ↦ (cseq n : ℝ) := funext fun n ↦ (hsup_mem n).choose_spec.2
      rw [this, ← valInf_eq_iInf]
      exact hc_val
    rw [hcl_eq]
    have hfin : ∀ n : ℕ, ∃ (s : SupClosureState A)
        (r : FinRun (A.supSafetyClosureAuto topQ) (A.supSafetyClosureAuto topQ).init (w.take n) s),
        ∀ y ∈ r.weights, c ≤ y := by
      intro n
      have hge : (c : ℝ) ≤ ⨆ w' : ωSequence α, A.eval valSup (w.take n ++ω w') := by
        rw [← hcl_eq, realSafetyClosure_eq]
        exact ciInf_le hinf_bdd n
      rw [hprefix_sup (w.take n)] at hge
      let Tn : Finset ℚ := Svals.filter fun d ↦
        ∃ s : SupClosureState A,
          Nonempty (FinRun (A.supSafetyClosureAuto topQ) (A.init, none) (w.take n) s) ∧
          supClosurePot A topQ s = d
      obtain ⟨r₀⟩ := detRunState_exists_finRun (A.supSafetyClosureAuto topQ) (A.init, none)
        (w.take n)
      have hTn_ne : Tn.Nonempty := ⟨supClosurePot A topQ _, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, _, ⟨r₀⟩, rfl⟩⟩
      let d := Tn.max' hTn_ne
      obtain ⟨_, s, ⟨rs⟩, hds⟩ := Finset.mem_filter.mp (Finset.max'_mem Tn hTn_ne)
      have hcd : c ≤ d := by
        rw [← Rat.cast_le (K := ℝ)]
        refine hge.trans (csSup_le ⟨(d : ℝ), s, ⟨rs⟩, by rw [hds]⟩ ?_)
        rintro _ ⟨s', ⟨rs'⟩, rfl⟩
        exact Rat.cast_le.mpr (Finset.le_max' Tn (supClosurePot A topQ s') (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩, s', ⟨rs'⟩, rfl⟩))
      have hweights_ge : ∀ {s₁ s₂ : SupClosureState A} {u : List α}
          (r : FinRun (A.supSafetyClosureAuto topQ) s₁ u s₂),
          c ≤ supClosurePot A topQ s₂ → ∀ y ∈ r.weights, c ≤ y := by
        intro s₁ s₂ u r hs₂
        induction r with
        | nil _ => simp
        | @cons sa sb sc a' u' x h rest ih =>
          intro y hy
          rw [FinRun.weights_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · rw [(hpot_mono h).2]
            exact hs₂.trans (hfin_pot_mono rest)
          · exact ih hs₂ y hy'
      exact ⟨s, rs, hweights_ge rs (by rw [hds]; exact hcd)⟩
    obtain ⟨ρ, hρ⟩ := exists_run_ge_of_forall_finRun w c hfin
    exact le_trans ((le_valInf_iff_of_finite_range ((A.supSafetyClosureAuto topQ).run_weights_mem ρ)
      (c : ℝ)).mpr fun i ↦ Rat.cast_le.mpr (hρ i))
      ((A.supSafetyClosureAuto topQ).le_eval_of_run valBounded_valInf ρ)

/-! ### Deterministic safety-liveness decomposition for `LimSup` and `LimInf` (`main.tex:531`) -/

/-- Transition-weight liveness-component automaton for a deterministic `LimSup` or `LimInf`
automaton (`main.tex:531`, Boker–Henzinger–Mazzocchi–Saraç 2023 Thms. 5.10–5.11):
transitions whose weight equals (or exceeds) the target state's top value receive weight `topA`. -/
noncomputable def detLivenessAuto (A : QuantAutomaton α Q) (topQ : Q → ℚ) (topA : ℚ) :
    QuantAutomaton α Q :=
  A.reweight fun _ _ x q' ↦ if topQ q' ≤ x then topA else x

@[simp]
lemma detLivenessAuto_init (A : QuantAutomaton α Q) (topQ : Q → ℚ) (topA : ℚ) :
    (A.detLivenessAuto topQ topA).init = A.init := by
  simp [detLivenessAuto]

lemma mem_detLivenessAuto_delta (A : QuantAutomaton α Q) (topQ : Q → ℚ) (topA : ℚ)
    {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ (A.detLivenessAuto topQ topA).delta q a ↔
      ∃ x, (x, q') ∈ A.delta q a ∧ (if topQ q' ≤ x then topA else x) = y := by
  simp [detLivenessAuto, mem_reweight_delta]

private lemma detLivenessAuto_stabilize [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hb : ValBounded val) (hpi : IsPrefixIndep val)
    (topQ : Q → ℚ) (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal val)
    (w : ωSequence α) (ρ : A.Run w) :
    ∃ (s : ℚ) (N : ℕ), A.realSafetyClosure val w = (s : ℝ) ∧
      (∀ n ≥ N, topQ (ρ.states n) = s) ∧
      (∀ n ≥ N, ∃ m > n, ρ.states m = ρ.states n ∧ ρ.weights m = ρ.weights n) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  classical
  have hstep_mono : ∀ {q q' : Q} {a : α} {x : ℚ}, (x, q') ∈ A.delta q a →
      topQ q' ≤ topQ q := by
    intro q q' a x h
    rw [← Rat.cast_le (K := ℝ), htop q', htop q]
    refine (A.fromState q').topVal_le_of_forall_eval fun w' ↦ ?_
    refine ((A.fromState q').eval_le_of_forall_run fun ρ' ↦ ?_).trans
      ((A.fromState q).eval_le_topVal hb ([a] ++ω w'))
    let ρ₀ : (A.fromState q).Run ([a] ++ω w') := Run.consStep h ρ'
    have hshift : (fun i ↦ ρ₀.weights (i + 1)) = ρ'.weights := funext fun i ↦
      Run.consStep_weights_succ h ρ' i
    have hval : val ρ'.weights = val ρ₀.weights := by
      rw [← hshift]
      exact isPrefixIndep_iff.mp hpi ρ₀.weights (A.fromState q).minWeight
        (A.fromState q).maxWeight ((A.fromState q).run_seqBounded ρ₀) 1
    rw [hval]
    exact (A.fromState q).le_eval_of_run hb ρ₀
  have hcl := A.eval_incomingTopAuto_valInf_eq_realSafetyClosure hb hpi topQ htop w
  have hdet_inc : (A.incomingTopAuto topQ).IsDeterministic := isDeterministic_iff.mpr fun q a ↦ by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet q a)
    have hdelta : (A.incomingTopAuto topQ).delta q a = {(topQ p.2, p.2)} := by
      ext ⟨y, r⟩
      rw [A.mem_incomingTopAuto_delta topQ, hp]
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨x, hxp, rfl⟩
        subst hxp
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨p.1, rfl, rfl⟩
    rw [hdelta, Finset.card_singleton]
  let ρ_inc : (A.incomingTopAuto topQ).Run w := {
    states := ρ.states
    weights := fun i ↦ topQ (ρ.states (i + 1))
    start := by simp [ρ.start]
    step := fun i ↦ (A.mem_incomingTopAuto_delta topQ).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
  }
  have hcl_inf : A.realSafetyClosure val w = valInf ρ_inc.weights := by
    rw [← hcl, eval_eq_of_isDeterministic hdet_inc valInf ρ_inc]
  obtain ⟨s, _, hs_eq⟩ :=
    valInf_mem_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ_inc)
  have hanti : ∀ n, topQ (ρ.states (n + 1)) ≤ topQ (ρ.states n) := fun n ↦ hstep_mono (ρ.step n)
  have hanti_le : ∀ {m n}, m ≤ n → topQ (ρ.states n) ≤ topQ (ρ.states m) := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (hanti _).trans ih
  have hge_s : ∀ n, s ≤ topQ (ρ.states (n + 1)) := fun n ↦
    Rat.cast_le.mp ((le_valInf_iff_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ_inc)
      (s : ℝ)).mp (by rw [hs_eq]) n)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, topQ (ρ.states (n₀ + 1)) = s := by
    by_contra hall
    push Not at hall
    have hgt : ∀ n, s < topQ (ρ.states (n + 1)) := fun n ↦
      lt_of_le_of_ne (hge_s n) (hall n).symm
    let S : Finset ℚ := (A.incomingTopAuto topQ).weights.filter (s < ·)
    have hSne : S.Nonempty := ⟨topQ (ρ.states 1),
      Finset.mem_filter.mpr ⟨(A.incomingTopAuto topQ).run_weights_mem ρ_inc 0, hgt 0⟩⟩
    let c := S.min' hSne
    have hc_gt : s < c := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hle_inf : (c : ℝ) ≤ valInf ρ_inc.weights :=
      (le_valInf_iff_of_finite_range ((A.incomingTopAuto topQ).run_weights_mem ρ_inc) _).mpr fun n ↦
        Rat.cast_le.mpr (Finset.min'_le S _ (Finset.mem_filter.mpr
          ⟨(A.incomingTopAuto topQ).run_weights_mem ρ_inc n, hgt n⟩))
    rw [hs_eq] at hle_inf
    exact not_lt.mpr (Rat.cast_le.mp hle_inf) hc_gt
  have hstab : ∀ n ≥ n₀ + 1, topQ (ρ.states n) = s := fun n hn ↦
    le_antisymm ((hanti_le hn).trans hn₀.le) (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact hge_s k)
  let pairs : Finset (Q × ℚ) := Finset.univ ×ˢ A.weights
  have hpair_mem : ∀ n, (ρ.states n, ρ.weights n) ∈ pairs := fun n ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, A.run_weights_mem ρ n⟩
  have hfin_nonrec : ∀ p ∈ pairs, (¬ ∃ᶠ n in atTop, (ρ.states n, ρ.weights n) = p) →
      ∃ N_p, ∀ n ≥ N_p, (ρ.states n, ρ.weights n) ≠ p := fun p _ hnot ↦ by
    rw [Filter.not_frequently] at hnot
    exact Filter.eventually_atTop.mp hnot
  let bound : (Q × ℚ) → ℕ := fun p ↦
    if h : p ∈ pairs ∧ ¬ ∃ᶠ n in atTop, (ρ.states n, ρ.weights n) = p
    then (hfin_nonrec p h.1 h.2).choose else 0
  let N_rec : ℕ := pairs.sup bound
  let N := max (n₀ + 1) N_rec
  refine ⟨s, N, by rw [hcl_inf, hs_eq], fun n hn ↦ hstab n (le_trans (le_max_left _ _) hn),
    fun n hn ↦ ?_⟩
  have hfreq : ∃ᶠ m in atTop, (ρ.states m, ρ.weights m) = (ρ.states n, ρ.weights n) := by
    by_contra hnot
    have hle : (hfin_nonrec _ (hpair_mem n) hnot).choose ≤ N_rec := by
      have hsup := Finset.le_sup (f := bound) (hpair_mem n)
      have hcond : (ρ.states n, ρ.weights n) ∈ pairs ∧
          ¬ ∃ᶠ k in atTop, (ρ.states k, ρ.weights k) = (ρ.states n, ρ.weights n) :=
        ⟨hpair_mem n, hnot⟩
      have hval : bound (ρ.states n, ρ.weights n) =
          (hfin_nonrec _ (hpair_mem n) hnot).choose := by
        dsimp only [bound]
        split_ifs
        rfl
      exact hval ▸ hsup
    exact (hfin_nonrec _ (hpair_mem n) hnot).choose_spec n
      (hle.trans ((le_max_right _ _).trans hn)) rfl
  obtain ⟨m, hm_gt, hm_eq⟩ := (Filter.frequently_atTop.mp hfreq) (n + 1)
  exact ⟨m, by omega, (Prod.mk.inj hm_eq).1, (Prod.mk.inj hm_eq).2⟩

/-- Pointwise correctness of `detLivenessAuto` for deterministic `LimSup` automata (`main.tex:531`):
it equals `topVal A valLimSup` whenever `A(w) = SafetyCl(A)(w)`, and `A(w)` otherwise. -/
theorem eval_detLivenessAuto_valLimSup_eq [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    (topQ : Q → ℚ) (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal valLimSup)
    (topA : ℚ) (htopA : (topA : ℝ) = A.topVal valLimSup) (w : ωSequence α) :
    (A.detLivenessAuto topQ topA).eval valLimSup w =
      if A.eval valLimSup w = A.realSafetyClosure valLimSup w then A.topVal valLimSup
      else A.eval valLimSup w := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  classical
  have hdet_live : (A.detLivenessAuto topQ topA).IsDeterministic :=
    isDeterministic_iff.mpr fun q a ↦ by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet q a)
      have hdelta : (A.detLivenessAuto topQ topA).delta q a =
          {(if topQ p.2 ≤ p.1 then topA else p.1, p.2)} := by
        ext ⟨y, r⟩
        rw [A.mem_detLivenessAuto_delta topQ topA, hp]
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hxp, rfl⟩
          subst hxp
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨p.1, rfl, rfl⟩
      rw [hdelta, Finset.card_singleton]
  obtain ⟨ρ⟩ := A.run_nonempty w
  let ρL : (A.detLivenessAuto topQ topA).Run w := {
    states := ρ.states
    weights := fun i ↦ if topQ (ρ.states (i + 1)) ≤ ρ.weights i then topA else ρ.weights i
    start := by simp [ρ.start]
    step := fun i ↦ (A.mem_detLivenessAuto_delta topQ topA).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
  }
  rw [eval_eq_of_isDeterministic hdet valLimSup ρ,
    eval_eq_of_isDeterministic hdet_live valLimSup ρL]
  obtain ⟨s, N, hcl, hstab, hrec⟩ := detLivenessAuto_stabilize hdet valBounded_valLimSup
    isPrefixIndep_valLimSup topQ htop w ρ
  have hle_s : ∀ n ≥ N, ρ.weights n ≤ s := by
    intro n hn
    obtain ⟨m, hmn, hmst, _⟩ := hrec n hn
    have hcycle_from_n : (ρ.weights n : ℝ) ≤ (A.fromState (ρ.states n)).topVal valLimSup := by
      obtain ⟨r_seg, hr_seg⟩ := ρ.exists_extractFinRun n (m - n)
      have hmn_eq : n + (m - n) = m := Nat.add_sub_of_le hmn.le
      let v_seg := w.extract n (n + (m - n))
      have hv_ne : v_seg ≠ [] := by
        intro h; have : v_seg.length = 0 := by simp [h]
        simp [v_seg, ωSequence.length_extract] at this; omega
      let r_loop : FinRun A (ρ.states n) v_seg (ρ.states n) :=
        r_seg.cast rfl rfl (by rw [hmn_eq]; exact hmst)
      let ρ_per : (A.fromState (ρ.states n)).Run (periodicWord v_seg hv_ne) :=
        FinRun.chainPeriodic hv_ne (fun _ ↦ ρ.states n) (fun _ ↦ r_loop)
      have hge : (ρ.weights n : ℝ) ≤ valLimSup ρ_per.weights := by
        rw [le_valLimSup_iff_of_finite_range ((A.fromState _).run_weights_mem ρ_per),
          Filter.frequently_atTop]
        intro K
        have hlen : 0 < v_seg.length := List.length_pos_iff.mpr hv_ne
        refine ⟨K * v_seg.length + 0, by have := Nat.le_mul_of_pos_right K hlen; omega, ?_⟩
        rw [FinRun.chainPeriodic_weights hv_ne _ _ K 0 hlen]
        have h0 : r_loop.weights[0]'(by rw [r_loop.length_weights]; exact hlen) = ρ.weights n := by
          have hlen_sub : 0 < m - n := Nat.sub_pos_of_lt hmn
          have hget : r_loop.weights[0]'(by rw [r_loop.length_weights]; exact hlen) =
              (List.ofFn (fun j : Fin (m - n) ↦ ρ.weights (n + j)))[0]'(by simp [hlen_sub]) := by
            simp only [r_loop, FinRun.weights_cast, hr_seg]
          rw [hget, List.getElem_ofFn, Nat.add_zero]
        rw [h0]
      exact hge.trans (((A.fromState _).le_eval_of_run valBounded_valLimSup ρ_per).trans
        ((A.fromState _).eval_le_topVal valBounded_valLimSup _))
    rw [← htop (ρ.states n), hstab n hn] at hcycle_from_n
    exact Rat.cast_le.mp hcycle_from_n
  obtain ⟨x, _, hval_x, hfreq_x, hev_x⟩ :=
    valLimSup_mem_and_iff_of_finite_range (A.run_weights_mem ρ)
  rw [hcl, hval_x]
  split_ifs with heq
  · have hxs : x = s := Rat.cast_inj.mp heq
    subst hxs
    have htop_le : ∀ n ≥ N, topQ (ρ.states (n + 1)) ≤ topA := fun n hn ↦ by
      rw [← Rat.cast_le (K := ℝ), htopA, htop]
      obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 (n + 1)
      have htake : w.extract 0 (0 + (n + 1)) = w.take (n + 1) := by
        rw [Nat.zero_add, ωSequence.extract_eq_take]
      let r' : FinRun A A.init (w.take (n + 1)) (ρ.states (n + 1)) :=
        r.cast ρ.start htake (by simp)
      refine (A.fromState _).topVal_le_of_forall_eval fun w' ↦ ?_
      refine ((A.fromState _).eval_le_of_forall_run fun ρ' ↦ ?_).trans
        (A.eval_le_topVal valBounded_valLimSup (w.take (n + 1) ++ω w'))
      let ρ₀ : A.Run (w.take (n + 1) ++ω w') := r'.prependRun ρ'
      have hsh : (fun i ↦ ρ₀.weights (i + (n + 1))) = ρ'.weights := funext fun i ↦ by
        rw [FinRun.prependRun_weights_ge r' ρ' (by simp), ωSequence.length_take,
          Nat.add_sub_cancel]
      rw [← hsh, isPrefixIndep_iff.mp isPrefixIndep_valLimSup ρ₀.weights A.minWeight A.maxWeight
        (A.run_seqBounded ρ₀) (n + 1)]
      exact A.le_eval_of_run valBounded_valLimSup ρ₀
    rw [← htopA]
    apply le_antisymm
    · have hev_top : ∀ᶠ n in atTop, (ρL.weights n : ℝ) ≤ (topA : ℝ) :=
        Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ Rat.cast_le.mpr (by
          change (if topQ (ρ.states (n + 1)) ≤ ρ.weights n then topA else ρ.weights n) ≤ topA
          split_ifs
          · exact le_rfl
          · exact (hle_s n hn).trans (by rw [← hstab (n + 1) (by omega)]; exact htop_le n hn))⟩
      exact valLimSup_le_of_eventually_le
        ((A.detLivenessAuto topQ topA).run_seqBounded ρL) hev_top
    · rw [le_valLimSup_iff_of_finite_range ((A.detLivenessAuto topQ topA).run_weights_mem ρL)]
      have hfreq' := hfreq_x.and_eventually (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)
      exact hfreq'.mono fun n ⟨hnx, hnN⟩ ↦ by
        have hwL : ρL.weights n = topA := by
          simp [ρL, hstab (n + 1) (by omega), hnx]
        rw [hwL]
  · have hlt : x < s := by
      have hle : x ≤ s := by
        obtain ⟨n, hnx, hnN⟩ := (hfreq_x.and_eventually
          (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)).exists
        rw [← hnx]
        exact hle_s n hnN
      exact lt_of_le_of_ne hle (fun h ↦ heq (by rw [h]))
    have hev_eq : ∀ᶠ n in atTop, ρL.weights n = ρ.weights n := by
      have hboth := hev_x.and (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)
      exact hboth.mono fun n ⟨hnx, hnN⟩ ↦ by
        have hnot : ¬ topQ (ρ.states (n + 1)) ≤ ρ.weights n := by
          rw [hstab (n + 1) (by omega)]
          exact not_le.mpr (lt_of_le_of_lt hnx hlt)
        simp [ρL, hnot]
    rw [valLimSup_congr_of_eventually_eq hev_eq, hval_x]

/-- Pointwise correctness of `detLivenessAuto` for deterministic `LimInf` automata (`main.tex:531`):
it equals `topVal A valLimInf` whenever `A(w) = SafetyCl(A)(w)`, and `A(w)` otherwise. -/
theorem eval_detLivenessAuto_valLimInf_eq [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    (topQ : Q → ℚ) (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal valLimInf)
    (topA : ℚ) (htopA : (topA : ℝ) = A.topVal valLimInf) (w : ωSequence α) :
    (A.detLivenessAuto topQ topA).eval valLimInf w =
      if A.eval valLimInf w = A.realSafetyClosure valLimInf w then A.topVal valLimInf
      else A.eval valLimInf w := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  classical
  have hdet_live : (A.detLivenessAuto topQ topA).IsDeterministic :=
    isDeterministic_iff.mpr fun q a ↦ by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet q a)
      have hdelta : (A.detLivenessAuto topQ topA).delta q a =
          {(if topQ p.2 ≤ p.1 then topA else p.1, p.2)} := by
        ext ⟨y, r⟩
        rw [A.mem_detLivenessAuto_delta topQ topA, hp]
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hxp, rfl⟩
          subst hxp
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨p.1, rfl, rfl⟩
      rw [hdelta, Finset.card_singleton]
  obtain ⟨ρ⟩ := A.run_nonempty w
  let ρL : (A.detLivenessAuto topQ topA).Run w := {
    states := ρ.states
    weights := fun i ↦ if topQ (ρ.states (i + 1)) ≤ ρ.weights i then topA else ρ.weights i
    start := by simp [ρ.start]
    step := fun i ↦ (A.mem_detLivenessAuto_delta topQ topA).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
  }
  rw [eval_eq_of_isDeterministic hdet valLimInf ρ,
    eval_eq_of_isDeterministic hdet_live valLimInf ρL]
  obtain ⟨s, N, hcl, hstab, _⟩ := detLivenessAuto_stabilize hdet valBounded_valLimInf
    isPrefixIndep_valLimInf topQ htop w ρ
  obtain ⟨x, _, hval_x, hfreq_x, hev_x⟩ :=
    valLimInf_mem_and_iff_of_finite_range (A.run_weights_mem ρ)
  have hs_le_topA : s ≤ topA := by
    rw [← Rat.cast_le (K := ℝ), htopA, ← hcl, realSafetyClosure_eq]
    have hinf_bdd : BddBelow (Set.range fun m : ℕ ↦
        ⨆ w' : ωSequence α, A.eval valLimInf (w.take m ++ω w')) :=
      ⟨A.botVal valLimInf, by
        rintro _ ⟨m, rfl⟩
        have hbdd : BddAbove (Set.range fun w' ↦ A.eval valLimInf (w.take m ++ω w')) :=
          ⟨A.topVal valLimInf, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valLimInf _⟩
        exact (A.botVal_le_eval valBounded_valLimInf (w.take m ++ω w.drop m)).trans
          (le_ciSup hbdd (w.drop m))⟩
    exact (ciInf_le hinf_bdd 0).trans (ciSup_le fun w' ↦ A.eval_le_topVal valBounded_valLimInf _)
  rw [hcl, hval_x]
  split_ifs with heq
  · have hxs : x = s := Rat.cast_inj.mp heq
    subst hxs
    have hev_top : ∀ᶠ n in atTop, ρL.weights n = topA :=
      (hev_x.and (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)).mono fun n ⟨hnx, hnN⟩ ↦ by
        simp [ρL, hstab (n + 1) (by omega), hnx]
    rw [← htopA, valLimInf_congr_of_eventually_eq hev_top, valLimInf_const]
  · have hlt : x < s := by
      have hle : (x : ℝ) ≤ (s : ℝ) := by
        rw [← hval_x, ← hcl, ← eval_eq_of_isDeterministic hdet valLimInf ρ, realSafetyClosure_eq]
        refine le_ciInf fun n ↦ ?_
        have hbdd : BddAbove (Set.range fun w' ↦ A.eval valLimInf (w.take n ++ω w')) :=
          ⟨A.topVal valLimInf, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valLimInf _⟩
        have hw : w = w.take n ++ω w.drop n := (ωSequence.append_take_drop n w).symm
        conv_lhs => rw [hw]
        exact le_ciSup hbdd (w.drop n)
      exact lt_of_le_of_ne (Rat.cast_le.mp hle) (fun h ↦ heq (by rw [h]))
    apply le_antisymm
    · refine valLimInf_le_of_frequently_le ((A.detLivenessAuto topQ topA).run_seqBounded ρL) ?_
      exact (hfreq_x.and_eventually (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)).mono
        fun n ⟨hnx, hnN⟩ ↦ by
          have hwL : ρL.weights n = x := by
            have hnot : ¬ topQ (ρ.states (n + 1)) ≤ ρ.weights n := by
              rw [hstab (n + 1) (by omega), hnx]
              exact not_le.mpr hlt
            have hite : (if topQ (ρ.states (n + 1)) ≤ ρ.weights n then topA else ρ.weights n) =
                ρ.weights n := by
              split_ifs
              rfl
            change (if topQ (ρ.states (n + 1)) ≤ ρ.weights n then topA else ρ.weights n) = x
            rw [hite, hnx]
          rw [hwL]
    · rw [le_valLimInf_iff_of_finite_range ((A.detLivenessAuto topQ topA).run_weights_mem ρL)]
      exact (hev_x.and (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hn⟩)).mono
        fun n ⟨hnx, hnN⟩ ↦ by
          apply Rat.cast_le.mpr
          change x ≤ if topQ (ρ.states (n + 1)) ≤ ρ.weights n then topA else ρ.weights n
          split_ifs
          · exact hlt.le.trans hs_le_topA
          · exact hnx

/-- Running-max transition-weight liveness-component automaton for a deterministic `Sup` automaton
(`main.tex:531`, Boker–Henzinger–Mazzocchi–Saraç 2023 Thms. 5.10–5.11): over the state space of
`supSafetyClosureAuto`, whenever the running maximum `m'` matches the safety-closure weight
`max m' (topQ q')` (i.e. `topQ q' ≤ m'`), the transition emits `topA`; otherwise it emits the
original transition weight. -/
noncomputable def detSupLivenessAuto [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (topQ : Q → ℚ) (topA : ℚ) :
    QuantAutomaton α (SupClosureState A) where
  init := (A.init, none)
  delta s a := by
    classical
    exact (A.delta s.1 a).attach.image fun p ↦
      let m' : { x : ℚ // x ∈ A.weights } :=
        match s.2 with
        | none => ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩
        | some m =>
          if m.1 ≤ p.1.1 then ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩ else m
      (if topQ p.1.2 ≤ m'.1 then topA else p.1.1, (p.1.2, some m'))
  total s a := by
    classical
    obtain ⟨p, hp⟩ := A.total s.1 a
    exact ⟨_, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Exact liveness-component evaluation for deterministic `Sup` automata (`main.tex:531`):
`(A.detSupLivenessAuto topQ topA).eval valSup w` equals `topA` if
`A.eval valSup w = A.realSafetyClosure valSup w`, and `A.eval valSup w` otherwise. -/
theorem eval_detSupLivenessAuto_valSup_eq [Fintype Q] [Fintype α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    (topQ : Q → ℚ) (htop : ∀ q : Q, (topQ q : ℝ) = (A.fromState q).topVal valSup)
    (topA : ℚ) (htopA : (topA : ℝ) = A.topVal valSup) (w : ωSequence α) :
    (A.detSupLivenessAuto topQ topA).eval valSup w =
      if A.eval valSup w = A.realSafetyClosure valSup w then A.topVal valSup
      else A.eval valSup w := by
  classical
  have hdetS : (A.supSafetyClosureAuto topQ).IsDeterministic := isDeterministic_iff.mpr fun s a ↦ by
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet s.1 a)
    have hca : (A.delta s.1 a).attach.card = 1 := by rw [Finset.card_attach, hp₀]; simp
    obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp hca
    change ((A.delta s.1 a).attach.image _).card = 1
    rw [hp₁, Finset.image_singleton, Finset.card_singleton]
  have hdetL : (A.detSupLivenessAuto topQ topA).IsDeterministic :=
    isDeterministic_iff.mpr fun s a ↦ by
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet s.1 a)
      have hca : (A.delta s.1 a).attach.card = 1 := by rw [Finset.card_attach, hp₀]; simp
      obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp hca
      change ((A.delta s.1 a).attach.image _).card = 1
      rw [hp₁, Finset.image_singleton, Finset.card_singleton]
  obtain ⟨ρ⟩ := A.run_nonempty w
  let upd : Option { x : ℚ // x ∈ A.weights } → (i : ℕ) → { x : ℚ // x ∈ A.weights } :=
    fun m i ↦ match m with
      | none => ⟨ρ.weights i, A.run_weights_mem ρ i⟩
      | some y => if y.1 ≤ ρ.weights i then ⟨ρ.weights i, A.run_weights_mem ρ i⟩ else y
  let mSeq : ℕ → Option { x : ℚ // x ∈ A.weights } :=
    Nat.rec none fun i prev ↦ some (upd prev i)
  have hmSeq_succ : ∀ i, mSeq (i + 1) = some (upd (mSeq i) i) := fun _ ↦ rfl
  let mVal : ℕ → ℚ := fun i ↦ (upd (mSeq i) i).1
  have hmVal_ge_w : ∀ i, ρ.weights i ≤ mVal i := fun i ↦ by
    dsimp only [mVal, upd]
    cases mSeq i with
    | none => exact le_rfl
    | some y => dsimp only; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
  have hmVal_succ : ∀ k, mVal (k + 1) = max (mVal k) (ρ.weights (k + 1)) := fun k ↦ by
    change (if (upd (mSeq k) k).1 ≤ ρ.weights (k + 1)
      then (⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ : { x : ℚ // x ∈ A.weights })
      else upd (mSeq k) k).1 = max (mVal k) (ρ.weights (k + 1))
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have hmVal_mono : ∀ i, mVal i ≤ mVal (i + 1) := fun i ↦ by
    rw [hmVal_succ i]; exact le_max_left _ _
  have hmVal_mono_le : ∀ {i j}, i ≤ j → mVal i ≤ mVal j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmVal_mono _)
  have hmVal_le_sup : ∀ i, (mVal i : ℝ) ≤ valSup ρ.weights := by
    intro i
    induction i with
    | zero =>
      have h0 : mVal 0 = ρ.weights 0 := rfl
      rw [h0]
      exact (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) _).mpr ⟨0, le_rfl⟩
    | succ k ih =>
      rw [hmVal_succ k, Rat.cast_max]
      exact max_le ih
        ((le_valSup_iff_of_finite_range (A.run_weights_mem ρ) _).mpr ⟨k + 1, le_rfl⟩)
  let ρS : (A.supSafetyClosureAuto topQ).Run w := {
    states := fun i ↦ (ρ.states i, mSeq i)
    weights := fun i ↦ max (mVal i) (topQ (ρ.states (i + 1)))
    start := by simp [supSafetyClosureAuto, ρ.start, mSeq]
    step := fun i ↦ by
      refine Finset.mem_image.mpr ⟨⟨(ρ.weights i, ρ.states (i + 1)), ρ.step i⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [mVal, upd, hmSeq_succ]
  }
  let ρL : (A.detSupLivenessAuto topQ topA).Run w := {
    states := fun i ↦ (ρ.states i, mSeq i)
    weights := fun i ↦ if topQ (ρ.states (i + 1)) ≤ mVal i then topA else ρ.weights i
    start := by simp [detSupLivenessAuto, ρ.start, mSeq]
    step := fun i ↦ by
      refine Finset.mem_image.mpr ⟨⟨(ρ.weights i, ρ.states (i + 1)), ρ.step i⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [mVal, upd, hmSeq_succ]
  }
  have hAw : A.eval valSup w = valSup ρ.weights := eval_eq_of_isDeterministic hdet valSup ρ
  have hSw : A.realSafetyClosure valSup w = valInf ρS.weights := by
    rw [← A.eval_supSafetyClosureAuto_valInf_eq topQ htop w,
      eval_eq_of_isDeterministic hdetS valInf ρS]
  have hLw : (A.detSupLivenessAuto topQ topA).eval valSup w = valSup ρL.weights :=
    eval_eq_of_isDeterministic hdetL valSup ρL
  obtain ⟨M, _, hM⟩ := valSup_mem_of_finite_range (A.run_weights_mem ρ)
  obtain ⟨N₀, hN₀⟩ := (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) (M : ℝ)).mp (by rw [hM])
  have hM_eq : mVal N₀ = M := le_antisymm (Rat.cast_le.mp (hM ▸ hmVal_le_sup N₀))
    ((Rat.cast_le.mp hN₀).trans (hmVal_ge_w N₀))
  obtain ⟨S, _, hS⟩ :=
    valInf_mem_of_finite_range ((A.supSafetyClosureAuto topQ).run_weights_mem ρS)
  have hρS_anti : ∀ i, ρS.weights (i + 1) ≤ ρS.weights i := fun i ↦ by
    have hstep_top : ∀ {q q' : Q} {a : α} {x : ℚ}, (x, q') ∈ A.delta q a →
        max x (topQ q') ≤ topQ q := fun {q q' a x} h ↦ by
      rw [max_le_iff]
      constructor
      · rw [← Rat.cast_le (K := ℝ), htop q]
        obtain ⟨ρ'⟩ := (A.fromState q').run_nonempty (ωSequence.const a)
        let ρ₀ : (A.fromState q).Run ([a] ++ω ωSequence.const a) := Run.consStep h ρ'
        have hx : (x : ℝ) ≤ valSup ρ₀.weights :=
          (le_valSup_iff_of_finite_range ((A.fromState q).run_weights_mem ρ₀) _).mpr
            ⟨0, by simp [ρ₀, Run.consStep_weights_zero]⟩
        exact hx.trans (((A.fromState q).le_eval_of_run valBounded_valSup ρ₀).trans
          ((A.fromState q).eval_le_topVal valBounded_valSup _))
      · rw [← Rat.cast_le (K := ℝ), htop q', htop q]
        refine (A.fromState q').topVal_le_of_forall_eval fun w' ↦ ?_
        refine ((A.fromState q').eval_le_of_forall_run fun ρ' ↦ ?_).trans
          ((A.fromState q).eval_le_topVal valBounded_valSup ([a] ++ω w'))
        let ρ₀ : (A.fromState q).Run ([a] ++ω w') := Run.consStep h ρ'
        have hle : valSup ρ'.weights ≤ valSup ρ₀.weights := by
          obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range ((A.fromState q').run_weights_mem ρ')
          obtain ⟨k, hk⟩ := (le_valSup_iff_of_finite_range ((A.fromState q').run_weights_mem ρ')
            (y : ℝ)).mp (by rw [hy])
          rw [hy]
          exact (le_valSup_iff_of_finite_range ((A.fromState q).run_weights_mem ρ₀) _).mpr
            ⟨k + 1, by simpa [ρ₀, Run.consStep_weights_succ] using hk⟩
        exact hle.trans ((A.fromState q).le_eval_of_run valBounded_valSup ρ₀)
    have h1 := hstep_top (ρ.step (i + 1))
    dsimp only [ρS]
    rw [hmVal_succ i]
    exact max_le (max_le (le_max_left _ _) ((le_max_left _ _).trans (h1.trans (le_max_right _ _))))
      ((le_max_right _ _).trans (h1.trans (le_max_right _ _)))
  have hρS_anti_le : ∀ {i j}, i ≤ j → ρS.weights j ≤ ρS.weights i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (hρS_anti _).trans ih
  have hN₁ : ∃ N₁, ρS.weights N₁ = S := by
    by_contra hnone
    push Not at hnone
    have hS_lt : ∀ i, S < ρS.weights i := fun i ↦
      lt_of_le_of_ne (Rat.cast_le.mp (hS ▸ (le_valInf_iff_of_finite_range
        ((A.supSafetyClosureAuto topQ).run_weights_mem ρS) _).mp le_rfl i)) (Ne.symm (hnone i))
    let T := ((A.supSafetyClosureAuto topQ).weights).filter (S < ·)
    have hT_ne : T.Nonempty := ⟨ρS.weights 0, Finset.mem_filter.mpr
      ⟨(A.supSafetyClosureAuto topQ).run_weights_mem ρS 0, hS_lt 0⟩⟩
    let s' := T.min' hT_ne
    have hlt : S < s' := (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
    have hge : (s' : ℝ) ≤ valInf ρS.weights := (le_valInf_iff_of_finite_range
      ((A.supSafetyClosureAuto topQ).run_weights_mem ρS) _).mpr fun i ↦
        Rat.cast_le.mpr (Finset.min'_le T _ (Finset.mem_filter.mpr
          ⟨(A.supSafetyClosureAuto topQ).run_weights_mem ρS i, hS_lt i⟩))
    rw [hS] at hge
    exact not_lt.mpr (Rat.cast_le.mp hge) hlt
  obtain ⟨N₁, hN₁_eq⟩ := hN₁
  have hρ_le_topA : ∀ i, ρ.weights i ≤ topA := fun i ↦ by
    rw [← Rat.cast_le (K := ℝ), htopA]
    exact ((le_valSup_iff_of_finite_range (A.run_weights_mem ρ) _).mpr ⟨i, le_rfl⟩).trans
      (hAw ▸ A.eval_le_topVal valBounded_valSup w)
  rw [hLw, hAw, hSw, hM, hS]
  split_ifs with heq
  · have hMS : M = S := Rat.cast_inj.mp heq
    let N := max N₀ N₁
    have hmN : mVal N = M := le_antisymm (Rat.cast_le.mp (hM ▸ hmVal_le_sup N))
      (hM_eq ▸ hmVal_mono_le (le_max_left N₀ N₁))
    have hSN : ρS.weights N = M := le_antisymm
      (hMS ▸ hN₁_eq ▸ hρS_anti_le (le_max_right N₀ N₁))
      (hMS ▸ Rat.cast_le.mp (hS ▸ (le_valInf_iff_of_finite_range
        ((A.supSafetyClosureAuto topQ).run_weights_mem ρS) _).mp le_rfl N))
    have hcond : topQ (ρ.states (N + 1)) ≤ mVal N := by
      have : max (mVal N) (topQ (ρ.states (N + 1))) = mVal N := by
        change ρS.weights N = mVal N; rw [hSN, hmN]
      exact max_eq_left_iff.mp this
    rw [← htopA]
    apply le_antisymm
    · obtain ⟨y, _, hy⟩ :=
        valSup_mem_of_finite_range ((A.detSupLivenessAuto topQ topA).run_weights_mem ρL)
      obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range
        ((A.detSupLivenessAuto topQ topA).run_weights_mem ρL) (y : ℝ)).mp (by rw [hy])
      rw [hy]
      have hli : ρL.weights i ≤ topA := by
        dsimp only [ρL]; split_ifs <;> [exact le_rfl; exact hρ_le_topA i]
      exact Rat.cast_le.mpr ((Rat.cast_le.mp hi).trans hli)
    · refine (le_valSup_iff_of_finite_range
        ((A.detSupLivenessAuto topQ topA).run_weights_mem ρL) _).mpr ⟨N, ?_⟩
      dsimp only [ρL]; simp [hcond]
  · have hM_le_S : (M : ℝ) ≤ (S : ℝ) := by
      rw [← hM, ← hS, ← hAw, ← hSw, realSafetyClosure_eq]
      refine le_ciInf fun n ↦ ?_
      have hbdd : BddAbove (Set.range fun w' ↦ A.eval valSup (w.take n ++ω w')) :=
        ⟨A.topVal valSup, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valSup _⟩
      have hw : w = w.take n ++ω w.drop n := (ωSequence.append_take_drop n w).symm
      conv_lhs => rw [hw]
      exact le_ciSup hbdd (w.drop n)
    have hM_lt_S : M < S := lt_of_le_of_ne (Rat.cast_le.mp hM_le_S) (fun h ↦ heq (by rw [h]))
    have hweq : ρL.weights = ρ.weights := funext fun i ↦ by
      have hm_le : mVal i ≤ M := Rat.cast_le.mp (hM ▸ hmVal_le_sup i)
      have hS_le : S ≤ ρS.weights i := Rat.cast_le.mp (hS ▸ (le_valInf_iff_of_finite_range
        ((A.supSafetyClosureAuto topQ).run_weights_mem ρS) _).mp le_rfl i)
      have hnot : ¬ topQ (ρ.states (i + 1)) ≤ mVal i := fun hle ↦ by
        have : ρS.weights i = mVal i := max_eq_left hle
        linarith
      dsimp only [ρL]; simp [hnot]
    rw [hweq, hM]

end QuantAutomaton

end Papers.arxiv_2409_03569
