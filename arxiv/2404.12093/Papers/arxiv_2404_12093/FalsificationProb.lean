module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Evaluating the Security of
   Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities",
   arXiv:2404.12093, https://arxiv.org/abs/2404.12093, DOI:
   https://doi.org/10.3390/cryptography8030033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12093.Defs
public import Papers.arxiv_2404_12093.ExactFormula

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Oracle Falsification Probability Proofs

Connects the probabilistic Merkle tree falsification experiment `P(R = R')` (Eq. (1)) under a
uniform `b`-bit random oracle (Eq. (2)) directly to the closed-form Formula (3) of Section IV of
Kuznetsov et al. (`arXiv:2404.12093`), using `Cslib.RandomOracle.answer`,
`Cslib.BitString.uniformList`, and `Cslib.Crypto.merkleRootOfPathProg`.

## Main results

* `uniformList_apply_of_length`, `uniformList_collision_prob_ennreal`,
  `randomOracle_collision_prob`: two distinct queries to a uniform `b`-bit random oracle collide
  with exact probability `1 / 2 ^ b` (Eq. (2)).
* `levelROFalsificationProb_nil`, `levelROFalsificationProb_singleton`,
  `levelROFalsificationProb_pair`, `levelROFalsificationProb_concat`,
  `levelROFalsificationProb_eq_sum`, `levelROFalsificationProb_eq_exact`: exact derivation of
  Formula (3) from Eq. (1) under a level-domain-separated uniform `b`-bit random oracle for every
  hash length `b`, Merkle path `path`, position `i`, and distinct data blocks `leaf₁ ≠ leaf₂`.
* `singleROFalsificationProb_nil`, `singleROFalsificationProb_eq_exact`,
  `singleROFalsificationProb_nonvacuous`: exact derivation of Formula (3) under a single shared
  untagged uniform `b`-bit random oracle (`Cslib.Crypto.merkleRootOfPathProg`) whenever
  `leaf₁ ≠ leaf₂`, leaves are separated from internal node encodings along `path`, and siblings
  along `path` are pairwise distinct (`path.Nodup`) at position `0`.
* `singleROFalsificationProb_repeated_sibling_b1_m2`,
  `singleROFalsificationProb_repeated_sibling_ne_exact`: sharpness witness demonstrating that
  under a single untagged random oracle with repeated siblings (`b = 1`, `m = 2`, `s₁ = s₂`), the
  true falsification probability is `3 / 4`, strictly below Formula (3)'s `7 / 8`.
-/

public section

namespace Papers.arxiv_2404_12093

open Cslib Cslib.Crypto Cslib.BitString Cslib.RandomOracle Cslib.Probability Turing.MultiTapeTM

/-! ### Uniform `b`-bit word collision probability (Eq. (2)) -/

/-- Every `b`-bit word has exact point mass `1 / 2 ^ b` under `Cslib.BitString.uniformList b`. -/
theorem uniformList_apply_of_length {b : ℕ} {w : List Bool} (hw : w.length = b) :
    uniformList b w = 1 / (2 : ENNReal) ^ b := by
  have h := uniformList_map_apply id b w
  simp only [PMF.map_id, id_eq] at h
  rw [h]
  have hfilter :
      Finset.univ.filter (fun r : Fin b → Bool => List.ofFn r = w) =
        {fun j : Fin b => w.get (j.cast hw.symm)} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      funext j
      subst hr
      simp
    · intro hr
      subst hr
      apply List.ext_getElem
      · simp [hw]
      · intro k hk₁ hk₂
        simp
  rw [hfilter, Finset.card_singleton, Nat.cast_one]

/-- Two independent uniform `b`-bit words coincide with exact probability `1 / 2 ^ b` in
`ENNReal`. -/
theorem uniformList_collision_prob_ennreal (b : ℕ) :
    ((uniformList b).bind fun x => (uniformList b).map fun y => decide (x = y)) true =
      1 / (2 : ENNReal) ^ b := by
  rw [PMF.bind_apply]
  have hinner :
      ∀ x : List Bool,
        uniformList b x * ((uniformList b).map fun y => decide (x = y)) true =
          uniformList b x * (1 / (2 : ENNReal) ^ b) := by
    intro x
    by_cases hx : x ∈ (uniformList b).support
    · have hlen : x.length = b := length_of_mem_support_uniformList hx
      congr 1
      rw [PMF.map_apply]
      trans (∑' y : List Bool, if y = x then uniformList b x else 0)
      · refine tsum_congr fun y => ?_
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy, Ne.symm hy]
      · rw [tsum_ite_eq, uniformList_apply_of_length hlen]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Random-oracle collision assumption (Section III.C, Eq. (2))**: for any two distinct inputs
`q₁ ≠ q₂`, querying a lazy uniform `b`-bit random oracle on `q₁` and `q₂` yields colliding
digests with exact probability `1 / 2 ^ b`. -/
theorem randomOracle_collision_prob {Query : Type} [DecidableEq Query] (b : ℕ)
    {q₁ q₂ : Query} (hne : q₁ ≠ q₂) :
    (((OracleComp.runWith
        (RandomOracle.answer (fun _ : Query => uniformList b))
        (do
          let h₁ ← OracleComp.query (spec := fun _ : Query => List Bool) q₁
          let h₂ ← OracleComp.query (spec := fun _ : Query => List Bool) q₂
          return decide (h₁ = h₂))
        (fun _ => none)).map Prod.fst) true).toReal =
      1 / (2 : ℝ) ^ b := by
  have hrun :
      (OracleComp.runWith
          (RandomOracle.answer (fun _ : Query => uniformList b))
          (do
            let h₁ ← OracleComp.query (spec := fun _ : Query => List Bool) q₁
            let h₂ ← OracleComp.query (spec := fun _ : Query => List Bool) q₂
            return decide (h₁ = h₂))
          (fun _ => none)).map Prod.fst =
        (uniformList b).bind fun h₁ => (uniformList b).map fun h₂ => decide (h₁ = h₂) := by
    simp only [OracleComp.runWith_bind, OracleComp.runWith_query, OracleComp.runWith_pure,
      RandomOracle.answer_of_none _ (fun _ : Query => (none : Option (List Bool))) q₁ rfl,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun h₁ _ => ?_
    have hnone : Function.update (fun _ : Query => (none : Option (List Bool))) q₁ (some h₁) q₂ =
        none := by
      rw [Function.update_of_ne hne.symm]
    simp [RandomOracle.answer_of_none _ _ q₂ hnone, PMF.map, Function.comp_def]
  rw [hrun, uniformList_collision_prob_ennreal, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-! ### Query commutativity and step recurrence for `RandomOracle.answer` -/

private theorem answer_comm {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (q₁ q₂ : Query)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    ((RandomOracle.answer dist q₁ cache).bind fun p₁ =>
        (RandomOracle.answer dist q₂ p₁.2).map fun p₂ => ((p₁.1, p₂.1), p₂.2)) =
      ((RandomOracle.answer dist q₂ cache).bind fun p₂ =>
        (RandomOracle.answer dist q₁ p₂.2).map fun p₁ => ((p₁.1, p₂.1), p₁.2)) := by
  by_cases hq : q₁ = q₂
  · subst hq
    cases hc : cache q₁ with
    | some v =>
      simp [RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_bind, PMF.pure_map]
    | none =>
      simp only [RandomOracle.answer_of_none _ _ _ hc, PMF.bind_map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
      have hup : Function.update cache q₁ (some v) q₁ = some v := by simp
      simp [RandomOracle.answer_of_some _ _ _ _ hup, PMF.pure_map]
  · cases hc₁ : cache q₁ with
    | some v₁ =>
      cases hc₂ : cache q₂ with
      | some v₂ =>
        simp [RandomOracle.answer_of_some _ _ _ _ hc₁, RandomOracle.answer_of_some _ _ _ _ hc₂,
          PMF.pure_bind, PMF.pure_map]
      | none =>
        simp only [RandomOracle.answer_of_some _ _ _ _ hc₁, RandomOracle.answer_of_none _ _ _ hc₂,
          PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun v₂ _ => ?_
        have hup : Function.update cache q₂ (some v₂) q₁ = some v₁ := by
          rw [Function.update_of_ne hq, hc₁]
        simp [RandomOracle.answer_of_some _ _ _ _ hup, PMF.map]
    | none =>
      cases hc₂ : cache q₂ with
      | some v₂ =>
        simp only [RandomOracle.answer_of_none _ _ _ hc₁, RandomOracle.answer_of_some _ _ _ _ hc₂,
          PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun v₁ _ => ?_
        have hup : Function.update cache q₁ (some v₁) q₂ = some v₂ := by
          rw [Function.update_of_ne (Ne.symm hq), hc₂]
        simp [RandomOracle.answer_of_some _ _ _ _ hup, PMF.map]
      | none =>
        simp only [RandomOracle.answer_of_none _ _ _ hc₁, RandomOracle.answer_of_none _ _ _ hc₂,
          PMF.bind_map, Function.comp_def]
        have h1 :
            ((dist q₁).bind fun v₁ =>
                (RandomOracle.answer dist q₂ (Function.update cache q₁ (some v₁))).map
                  fun p₂ => ((v₁, p₂.1), p₂.2)) =
              (dist q₁).bind fun v₁ => (dist q₂).bind fun v₂ =>
                PMF.pure ((v₁, v₂),
                  Function.update (Function.update cache q₁ (some v₁)) q₂ (some v₂)) := by
          refine PMF.bind_congr_on_support _ _ _ fun v₁ _ => ?_
          have hup : Function.update cache q₁ (some v₁) q₂ = none := by
            rw [Function.update_of_ne (Ne.symm hq), hc₂]
          simp [RandomOracle.answer_of_none _ _ _ hup, Function.comp_def, PMF.map]
        have h2 :
            ((dist q₂).bind fun v₂ =>
                (RandomOracle.answer dist q₁ (Function.update cache q₂ (some v₂))).map
                  fun p₁ => ((p₁.1, v₂), p₁.2)) =
              (dist q₂).bind fun v₂ => (dist q₁).bind fun v₁ =>
                PMF.pure ((v₁, v₂),
                  Function.update (Function.update cache q₂ (some v₂)) q₁ (some v₁)) := by
          refine PMF.bind_congr_on_support _ _ _ fun v₂ _ => ?_
          have hup : Function.update cache q₂ (some v₂) q₁ = none := by
            rw [Function.update_of_ne hq, hc₁]
          simp [RandomOracle.answer_of_none _ _ _ hup, Function.comp_def, PMF.map]
        rw [h1, h2, PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun v₁ _ =>
          PMF.bind_congr_on_support _ _ _ fun v₂ _ => ?_
        rw [Function.update_comm hq]

private theorem runWith_answer_query_comm {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (q : Query) (p : OracleComp (fun _ : Query => Value) α)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    ((RandomOracle.answer dist q cache).bind fun r =>
        (OracleComp.runWith (RandomOracle.answer dist) p r.2).map fun s => ((r.1, s.1), s.2)) =
      ((OracleComp.runWith (RandomOracle.answer dist) p cache).bind fun s =>
        (RandomOracle.answer dist q s.2).map fun r => ((r.1, s.1), r.2)) := by
  induction p using OracleComp.induction generalizing cache with
  | pure a =>
    simp [OracleComp.runWith_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  | query_bind q' cont ih =>
    simp only [OracleComp.runWith_freeMBind, OracleComp.runWith_query, PMF.map_bind,
      PMF.bind_bind]
    have hstep1 :
        ((RandomOracle.answer dist q cache).bind fun r =>
            (RandomOracle.answer dist q' r.2).bind fun x =>
              (OracleComp.runWith (RandomOracle.answer dist) (cont x.1) x.2).map
                fun s => ((r.1, s.1), s.2)) =
          (((RandomOracle.answer dist q cache).bind fun r =>
              (RandomOracle.answer dist q' r.2).map fun x => ((r.1, x.1), x.2)).bind
            fun y =>
              (OracleComp.runWith (RandomOracle.answer dist) (cont y.1.2) y.2).map
                fun s => ((y.1.1, s.1), s.2)) := by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hstep1, answer_comm dist q q' cache]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    exact ih x.1 x.2

private theorem runWith_answer_interleave {Query Value α β : Type} [DecidableEq Query]
    (dist : Query → PMF Value)
    (p₁ : OracleComp (fun _ : Query => Value) α)
    (p₂ : OracleComp (fun _ : Query => Value) β)
    (f₁ : α → Query) (f₂ : β → Query)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    OracleComp.runWith (RandomOracle.answer dist)
      (do
        let r₁ ← (p₁ >>= fun a => OracleComp.query (spec := fun _ : Query => Value) (f₁ a))
        let r₂ ← (p₂ >>= fun b => OracleComp.query (spec := fun _ : Query => Value) (f₂ b))
        return (r₁, r₂)) cache =
      (OracleComp.runWith (RandomOracle.answer dist)
        (do
          let a ← p₁
          let b ← p₂
          return (a, b)) cache).bind fun z =>
        (RandomOracle.answer dist (f₁ z.1.1) z.2).bind fun r₁ =>
          (RandomOracle.answer dist (f₂ z.1.2) r₁.2).bind fun r₂ =>
            PMF.pure ((r₁.1, r₂.1), r₂.2) := by
  simp only [OracleComp.runWith_bind, OracleComp.runWith_query, OracleComp.runWith_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  have hcomm := runWith_answer_query_comm dist (f₁ x.1) p₂ x.2
  have hbind := congrArg
    (fun μ => μ.bind fun z =>
      (RandomOracle.answer dist (f₂ z.1.2) z.2).bind fun y => PMF.pure ((z.1.1, y.1), y.2))
    hcomm
  simpa [PMF.bind_bind, PMF.bind_map, PMF.map, Function.comp_def, Prod.map] using hbind

private def CacheSupportedIn {Query Value : Type} (P : Query → Prop)
    (c : RandomOracle.Cache (fun _ : Query => Value)) : Prop :=
  ∀ q, c q ≠ none → P q

private theorem cacheSupportedIn_empty {Query Value : Type} (P : Query → Prop) :
    CacheSupportedIn P (fun _ : Query => (none : Option Value)) := fun _ h => absurd rfl h

private theorem runWith_answer_cacheSupportedIn {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) {P : Query → Prop}
    {p : OracleComp (fun _ : Query => Value) α} (hp : p.QueriesSatisfy P)
    {c c' : RandomOracle.Cache (fun _ : Query => Value)} {a : α}
    (hc : CacheSupportedIn P c)
    (hmem : (a, c') ∈ (OracleComp.runWith (RandomOracle.answer dist) p c).support) :
    CacheSupportedIn P c' := by
  classical
  have haux :
      ∀ {n : ℕ} {prog : OracleComp (fun _ : Query => Value) α},
        OracleComp.IsCostBounded (fun q => if P q then 0 else 1) prog n → n = 0 →
        ∀ {c c' : RandomOracle.Cache (fun _ : Query => Value)} {a : α},
          CacheSupportedIn P c →
          (a, c') ∈ (OracleComp.runWith (RandomOracle.answer dist) prog c).support →
          CacheSupportedIn P c' := by
    intro n prog hcost
    induction hcost with
    | pure b m =>
      intro _ c c' a hc hmem
      rw [OracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]
      exact hc
    | liftBind q cont m hcont ih =>
      intro hzero c c' a hc hmem
      have hm0 : m = 0 := by omega
      have hcostq : (if P q then 0 else 1) = 0 := by omega
      have hqP : P q := by
        by_contra hnot
        simp [hnot] at hcostq
      rw [OracleComp.runWith_bind, OracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨v, c₁⟩, hv, hcont_mem⟩ := hmem
      have hc₁ : CacheSupportedIn P c₁ := by
        cases hcq : c q with
        | some v₀ =>
          rw [RandomOracle.answer_of_some _ _ _ _ hcq, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hv
          rw [hv.2]
          exact hc
        | none =>
          rw [RandomOracle.answer_of_none _ _ _ hcq, PMF.mem_support_map_iff] at hv
          obtain ⟨v', _, hv'⟩ := hv
          have hc₁eq : c₁ = Function.update c q (some v') := (Prod.mk.inj hv').2.symm
          rw [hc₁eq]
          intro q' hq'
          by_cases heq : q' = q
          · exact heq ▸ hqP
          · rw [Function.update_of_ne heq] at hq'
            exact hc q' hq'
      exact ih v hm0 hc₁ hcont_mem
  exact haux hp rfl hc hmem

private theorem pair_step_collision_prob {Query : Type} [DecidableEq Query] (b : ℕ)
    (μ : PMF ((List Bool × List Bool) × RandomOracle.Cache (fun _ : Query => List Bool)))
    (mkQ : List Bool → Query) (hinj : Function.Injective mkQ)
    (hfresh : ∀ z ∈ μ.support, ∀ x, z.2 (mkQ x) = none) :
    let ro := RandomOracle.answer (fun _ : Query => uniformList b)
    let next := μ.bind fun z =>
      (ro (mkQ z.1.1) z.2).bind fun r₁ =>
        (ro (mkQ z.1.2) r₁.2).bind fun r₂ => PMF.pure ((r₁.1, r₂.1), r₂.2)
    ((next.map fun z => decide (z.1.1 = z.1.2)) true).toReal =
      ((μ.map fun z => decide (z.1.1 = z.1.2)) true).toReal +
        (1 - ((μ.map fun z => decide (z.1.1 = z.1.2)) true).toReal) * (1 / (2 : ℝ) ^ b) := by
  intro ro next
  let pEq : ENNReal := (μ.map fun z => decide (z.1.1 = z.1.2)) true
  let pNe : ENNReal := (μ.map fun z => decide (z.1.1 = z.1.2)) false
  have hsum_bool : pEq + pNe = 1 := by
    have hts := PMF.tsum_coe (μ.map fun z => decide (z.1.1 = z.1.2))
    rw [tsum_bool, add_comm] at hts
    exact hts
  have hnext_eq :
      (next.map fun z => decide (z.1.1 = z.1.2)) true =
        pEq + pNe * (1 / (2 : ENNReal) ^ b) := by
    change ((μ.bind fun z =>
      ((ro (mkQ z.1.1) z.2).bind fun r₁ =>
        (ro (mkQ z.1.2) r₁.2).bind fun r₂ => PMF.pure ((r₁.1, r₂.1), r₂.2))).map
        fun z => decide (z.1.1 = z.1.2)) true = _
    rw [PMF.map_bind, PMF.bind_apply]
    have hinner :
        ∀ z, μ z *
          ((((ro (mkQ z.1.1) z.2).bind fun r₁ =>
            (ro (mkQ z.1.2) r₁.2).bind fun r₂ =>
              PMF.pure ((r₁.1, r₂.1), r₂.2)).map fun w => decide (w.1.1 = w.1.2)) true) =
          (if z.1.1 = z.1.2 then μ z else 0) +
            (if z.1.1 ≠ z.1.2 then μ z else 0) * (1 / (2 : ENNReal) ^ b) := by
      intro z
      by_cases hz : z ∈ μ.support
      · have hf₁ : z.2 (mkQ z.1.1) = none := hfresh z hz z.1.1
        have hf₂ : z.2 (mkQ z.1.2) = none := hfresh z hz z.1.2
        by_cases heq : z.1.1 = z.1.2
        · have hstep :
              (((ro (mkQ z.1.1) z.2).bind fun r₁ =>
                (ro (mkQ z.1.2) r₁.2).bind fun r₂ =>
                  PMF.pure ((r₁.1, r₂.1), r₂.2)).map fun w => decide (w.1.1 = w.1.2)) =
                PMF.pure true := by
            simp only [ro, heq, RandomOracle.answer_of_none _ _ (mkQ z.1.2) hf₂, PMF.map_bind,
              PMF.bind_map, Function.comp_def]
            have hconst :
                ((uniformList b).bind fun a =>
                  (RandomOracle.answer (fun _ : Query => uniformList b) (mkQ z.1.2)
                    (Function.update z.2 (mkQ z.1.2) (some a))).bind fun a₁ =>
                      (PMF.pure ((a, a₁.1), a₁.2)).map fun w => decide (w.1.1 = w.1.2)) =
                  (uniformList b).bind fun _ => PMF.pure true := by
              refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
              have hup : Function.update z.2 (mkQ z.1.2) (some v) (mkQ z.1.2) = some v := by simp
              simp [RandomOracle.answer_of_some _ _ _ _ hup, PMF.pure_bind, PMF.pure_map]
            rw [hconst, PMF.bind_const]
          rw [hstep]
          simp [heq]
        · have hqne : mkQ z.1.1 ≠ mkQ z.1.2 := fun h => heq (hinj h)
          have hstep :
              (((ro (mkQ z.1.1) z.2).bind fun r₁ =>
                (ro (mkQ z.1.2) r₁.2).bind fun r₂ =>
                  PMF.pure ((r₁.1, r₂.1), r₂.2)).map fun w => decide (w.1.1 = w.1.2)) =
                (uniformList b).bind fun v₁ => (uniformList b).map fun v₂ => decide (v₁ = v₂) := by
            simp only [ro, RandomOracle.answer_of_none _ _ (mkQ z.1.1) hf₁, PMF.map_bind,
              PMF.bind_map, Function.comp_def]
            refine PMF.bind_congr_on_support _ _ _ fun v₁ _ => ?_
            have hup : Function.update z.2 (mkQ z.1.1) (some v₁) (mkQ z.1.2) = none := by
              rw [Function.update_of_ne (Ne.symm hqne), hf₂]
            simp [RandomOracle.answer_of_none _ _ _ hup, PMF.pure_bind, PMF.map, Function.comp_def]
          rw [hstep, uniformList_collision_prob_ennreal]
          simp [heq]
      · rw [PMF.mem_support_iff, not_not] at hz
        simp [hz]
    simp_rw [hinner]
    rw [tsum_add, ENNReal.tsum_mul_right]
    congr 1
    · change _ = (μ.map fun z => decide (z.1.1 = z.1.2)) true
      rw [PMF.map_apply]
      refine tsum_congr fun z => ?_
      by_cases h : z.1.1 = z.1.2 <;> simp [h]
    · congr 1
      change _ = (μ.map fun z => decide (z.1.1 = z.1.2)) false
      rw [PMF.map_apply]
      refine tsum_congr fun z => ?_
      by_cases h : z.1.1 = z.1.2 <;> simp [h]
  rw [hnext_eq]
  have hpEq_ne_top : pEq ≠ ⊤ := PMF.apply_ne_top _ _
  have hpNe_ne_top : pNe ≠ ⊤ := PMF.apply_ne_top _ _
  have hinv_ne_top : (1 / (2 : ENNReal) ^ b) ≠ ⊤ := by
    rw [one_div]
    exact ENNReal.inv_ne_top.mpr (by positivity)
  have hsum_real : pEq.toReal + pNe.toReal = 1 := by
    have := congrArg ENNReal.toReal hsum_bool
    rwa [ENNReal.toReal_add hpEq_ne_top hpNe_ne_top, ENNReal.toReal_one] at this
  rw [ENNReal.toReal_add hpEq_ne_top (ENNReal.mul_ne_top hpNe_ne_top hinv_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  have hpNe_eq : pNe.toReal = 1 - pEq.toReal := by linarith
  rw [hpNe_eq]

/-! ### Level-domain-separated random oracle (Section IV, general `b`, `m`, `i`, `path`) -/

private def levelPairProg (leaf₁ leaf₂ : List Bool) (i : ℕ) (path : List (List Bool)) :
    OracleComp LevelMerkleHashSpec (List Bool × List Bool) := do
  let r₁ ← levelMerkleRootOfPathProg leaf₁ i path
  let r₂ ← levelMerkleRootOfPathProg leaf₂ i path
  return (r₁, r₂)

private theorem levelROFalsificationProb_eq_pairProg (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    levelROFalsificationProb b leaf₁ leaf₂ i path =
      (((OracleComp.runWith
          (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
          (levelPairProg leaf₁ leaf₂ i path)
          (fun _ => none)).map fun z => decide (z.1.1 = z.1.2)) true).toReal :=
  levelROFalsificationProb_eq_runWith_pair b leaf₁ leaf₂ i path

private theorem queriesSatisfy_levelPairProg (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    (levelPairProg leaf₁ leaf₂ i path).QueriesSatisfy
      (fun q : ℕ × List Bool => q.1 ≤ path.length) := by
  unfold levelPairProg
  exact OracleComp.QueriesSatisfy.bind (queriesSatisfy_levelMerkleRootOfPathProg leaf₁ i path)
    fun _ => OracleComp.QueriesSatisfy.bind (queriesSatisfy_levelMerkleRootOfPathProg leaf₂ i path)
      fun _ => OracleComp.QueriesSatisfy.pure _

/-- **Base case `m = 0` (Section IV)**: for an empty Merkle path and distinct data blocks
`leaf₁ ≠ leaf₂`, the falsification probability equals `1 / 2 ^ b`. -/
theorem levelROFalsificationProb_nil (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) :
    levelROFalsificationProb b leaf₁ leaf₂ i [] = 1 / (2 : ℝ) ^ b := by
  rw [levelROFalsificationProb_eq_runWith_pair]
  have hqne : ((0 : ℕ), leaf₁) ≠ ((0 : ℕ), leaf₂) := fun h => hne (Prod.mk.inj h).2
  have hmap :
      (OracleComp.runWith
          (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
          (do
            let r₁ ← levelMerkleRootOfPathProg leaf₁ i []
            let r₂ ← levelMerkleRootOfPathProg leaf₂ i []
            return (r₁, r₂))
          (fun _ => none)).map (fun z => decide (z.1.1 = z.1.2)) =
        (OracleComp.runWith
          (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
          (do
            let h₁ ← OracleComp.query (spec := LevelMerkleHashSpec) (0, leaf₁)
            let h₂ ← OracleComp.query (spec := LevelMerkleHashSpec) (0, leaf₂)
            return decide (h₁ = h₂))
          (fun _ => none)).map Prod.fst := by
    simp [levelMerkleRootOfPathProg_nil, OracleComp.runWith_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  rw [hmap]
  exact randomOracle_collision_prob b hqne

/-- **Inductive recurrence (Section IV)**: appending a sibling `s` to `path` increases the
level-separated random-oracle falsification probability by `(1 - p) / 2 ^ b`. -/
theorem levelROFalsificationProb_concat (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) (s : List Bool) :
    levelROFalsificationProb b leaf₁ leaf₂ i (path ++ [s]) =
      levelROFalsificationProb b leaf₁ leaf₂ i path +
        (1 - levelROFalsificationProb b leaf₁ leaf₂ i path) * (1 / (2 : ℝ) ^ b) := by
  rw [levelROFalsificationProb_eq_pairProg, levelROFalsificationProb_eq_pairProg]
  let mkQ : List Bool → ℕ × List Bool := fun cur =>
    (path.length + 1,
      if (i / 2 ^ path.length) % 2 = 0 then pairHashInput cur s else pairHashInput s cur)
  have hinj : Function.Injective mkQ := by
    intro a₁ a₂ h
    have h2 := (Prod.mk.inj h).2
    split_ifs at h2
    · exact (pairHashInput_injective h2).1
    · exact (pairHashInput_injective h2).2
  have hinter :
      OracleComp.runWith (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
        (levelPairProg leaf₁ leaf₂ i (path ++ [s])) (fun _ => none) =
      (OracleComp.runWith (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
        (levelPairProg leaf₁ leaf₂ i path) (fun _ => none)).bind fun z =>
        (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b) (mkQ z.1.1) z.2).bind
          fun r₁ =>
            (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b) (mkQ z.1.2) r₁.2).bind
              fun r₂ => PMF.pure ((r₁.1, r₂.1), r₂.2) := by
    have hL :
        levelPairProg leaf₁ leaf₂ i (path ++ [s]) =
          (do
            let r₁ ← (levelMerkleRootOfPathProg leaf₁ i path >>= fun a =>
              OracleComp.query (spec := LevelMerkleHashSpec) (mkQ a))
            let r₂ ← (levelMerkleRootOfPathProg leaf₂ i path >>= fun b =>
              OracleComp.query (spec := LevelMerkleHashSpec) (mkQ b))
            return (r₁, r₂)) := by
      simp [levelPairProg, levelMerkleRootOfPathProg_concat, mkQ]
    rw [hL]
    exact runWith_answer_interleave (fun _ : ℕ × List Bool => uniformList b)
      (levelMerkleRootOfPathProg leaf₁ i path) (levelMerkleRootOfPathProg leaf₂ i path)
      mkQ mkQ (fun _ => none)
  rw [hinter]
  refine pair_step_collision_prob b _ mkQ hinj ?_
  intro z hz x
  have hsupp := runWith_answer_cacheSupportedIn (fun _ : ℕ × List Bool => uniformList b)
    (queriesSatisfy_levelPairProg leaf₁ leaf₂ i path) (cacheSupportedIn_empty _) hz
  by_contra hne
  have hle : (mkQ x).1 ≤ path.length := hsupp (mkQ x) hne
  simp only [mkQ] at hle
  omega

/-- **Main Random-Oracle Theorem (Section IV, Eq. (1) = Eq. (3))**: under a level-domain-separated
uniform `b`-bit random oracle, the falsification probability for any distinct data blocks
`leaf₁ ≠ leaf₂`, any position `i`, and any fixed Merkle sibling path `path` of length `m` equals
the exact Formula (3). -/
theorem levelROFalsificationProb_eq_exact (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) (path : List (List Bool)) :
    levelROFalsificationProb b leaf₁ leaf₂ i path = exactFalsificationProb b path.length := by
  induction path using List.reverseRecOn with
  | nil =>
    rw [levelROFalsificationProb_nil b hne i, List.length_nil, exactFalsificationProb_zero]
  | append_singleton path s ih =>
    rw [levelROFalsificationProb_concat, ih, List.length_append, List.length_singleton,
      exactFalsificationProb_succ]

/-- Stepwise sum form (Section IV, general `m` summation): `levelROFalsificationProb` equals
`exactFalsificationSum b path.length`. -/
theorem levelROFalsificationProb_eq_sum (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) (path : List (List Bool)) :
    levelROFalsificationProb b leaf₁ leaf₂ i path = exactFalsificationSum b path.length := by
  rw [levelROFalsificationProb_eq_exact b hne i path, exactFalsificationSum_eq_exact]

/-- Explicit `m = 1` case of Section IV: `1 / 2^b + (1 - 1 / 2^b) * (1 / 2^b)`. -/
theorem levelROFalsificationProb_singleton (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) (s₁ : List Bool) :
    levelROFalsificationProb b leaf₁ leaf₂ i [s₁] =
      1 / (2 : ℝ) ^ b + (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) := by
  rw [levelROFalsificationProb_eq_exact b hne i [s₁], List.length_singleton,
    exactFalsificationProb_one]

/-- Explicit `m = 2` case of Section IV:
`1 / 2^b + (1 - 1 / 2^b) * (1 / 2^b) + (1 - 1 / 2^b) * (1 - 1 / 2^b) * (1 / 2^b)`. -/
theorem levelROFalsificationProb_pair (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) (s₁ s₂ : List Bool) :
    levelROFalsificationProb b leaf₁ leaf₂ i [s₁, s₂] =
      1 / (2 : ℝ) ^ b + (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) +
        (1 - 1 / (2 : ℝ) ^ b) * (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) := by
  rw [levelROFalsificationProb_eq_exact b hne i [s₁, s₂], List.length_cons, List.length_singleton,
    exactFalsificationProb_two]

/-! ### Single-oracle random-oracle model on `Cslib.Crypto.merkleRootOfPathProg` -/

private theorem foldlM_merkleInputsStepProg_snd {α : Type} (path : List (List Bool))
    (xs : List (List Bool)) (pos : ℕ)
    (cont : List (List Bool) → ℕ → OracleComp MerkleHashSpec α) :
    (path.foldlM merkleInputsStepProg (xs, pos) >>= fun st => cont st.1 st.2) =
      (path.foldlM merkleInputsStepProg (xs, pos) >>= fun st =>
        cont st.1 (pos / 2 ^ path.length)) := by
  induction path generalizing xs pos with
  | nil =>
    simp
  | cons s rest ih =>
    simp only [List.foldlM_cons, merkleInputsStepProg, bind_assoc, pure_bind, List.length_cons]
    congr 1
    funext node
    rw [ih _ (pos / 2)]
    congr 1
    funext st
    rw [Nat.div_div_eq_div_mul, ← pow_succ']

private theorem merkleRootOfPathProg_nil (leaf : List Bool) (i : ℕ) :
    merkleRootOfPathProg leaf i [] = OracleComp.query (spec := MerkleHashSpec) leaf := by
  simp [merkleRootOfPathProg, merkleInputsProg]

/-- Appending one sibling `sibling` to `path` extends `Cslib.Crypto.merkleRootOfPathProg` by one
hash query on the ordered child pair. -/
theorem merkleRootOfPathProg_concat (leaf : List Bool) (i : ℕ) (path : List (List Bool))
    (sibling : List Bool) :
    merkleRootOfPathProg leaf i (path ++ [sibling]) =
      (merkleRootOfPathProg leaf i path >>= fun node =>
        OracleComp.query (spec := MerkleHashSpec)
          (if (i / 2 ^ path.length) % 2 = 0 then
            pairHashInput node sibling
          else
            pairHashInput sibling node)) := by
  unfold merkleRootOfPathProg merkleInputsProg
  rw [List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, merkleInputsStepProg, bind_assoc, pure_bind]
  simpa only [pairHashInput_eq_encPair, List.headD_cons] using
    foldlM_merkleInputsStepProg_snd path [leaf] i fun inputs pos =>
      OracleComp.query (spec := MerkleHashSpec) (inputs.headD []) >>= fun node =>
        OracleComp.query (spec := MerkleHashSpec)
          (if pos % 2 = 0 then pairHashInput node sibling else pairHashInput sibling node)

/-- Specialization of `merkleRootOfPathProg_concat` at left-concatenation position `0`:
`N_{par_j} = H(N_{par_{j-1}} ‖ N_{sib_j})`. -/
theorem merkleRootOfPathProg_concat_zero (leaf : List Bool) (path : List (List Bool))
    (sibling : List Bool) :
    merkleRootOfPathProg leaf 0 (path ++ [sibling]) =
      (merkleRootOfPathProg leaf 0 path >>= fun node =>
        OracleComp.query (spec := MerkleHashSpec) (pairHashInput node sibling)) := by
  rw [merkleRootOfPathProg_concat]
  congr 1
  funext node
  have hif :
      (if (0 / 2 ^ path.length) % 2 = 0 then pairHashInput node sibling
        else pairHashInput sibling node) = pairHashInput node sibling := by
    simp
  rw [hif]

private def singlePairProg (leaf₁ leaf₂ : List Bool) (i : ℕ) (path : List (List Bool)) :
    OracleComp MerkleHashSpec (List Bool × List Bool) := do
  let r₁ ← merkleRootOfPathProg leaf₁ i path
  let r₂ ← merkleRootOfPathProg leaf₂ i path
  return (r₁, r₂)

private theorem singleROFalsificationProb_eq_pairProg (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    singleROFalsificationProb b leaf₁ leaf₂ i path =
      (((OracleComp.runWith
          (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (singlePairProg leaf₁ leaf₂ i path)
          (fun _ => none)).map fun z => decide (z.1.1 = z.1.2)) true).toReal :=
  singleROFalsificationProb_eq_runWith_pair b leaf₁ leaf₂ i path

private theorem queriesSatisfy_merkleRootOfPathProg_zero (leaf : List Bool)
    (path : List (List Bool)) :
    (merkleRootOfPathProg leaf 0 path).QueriesSatisfy
      (fun q => q = leaf ∨ ∃ u, ∃ s ∈ path, q = pairHashInput u s) := by
  induction path using List.reverseRecOn with
  | nil =>
    rw [merkleRootOfPathProg_nil]
    exact OracleComp.QueriesSatisfy.query (Or.inl rfl)
  | append_singleton path s ih =>
    rw [merkleRootOfPathProg_concat_zero]
    refine OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.mono ih fun q hq => ?_) fun node => ?_
    · rcases hq with rfl | ⟨u, s', hs', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, s', List.mem_append_left _ hs', rfl⟩
    · exact OracleComp.QueriesSatisfy.query
        (Or.inr ⟨node, s, List.mem_append_right _ (List.mem_singleton_self s), rfl⟩)

private theorem queriesSatisfy_singlePairProg_zero (leaf₁ leaf₂ : List Bool)
    (path : List (List Bool)) :
    (singlePairProg leaf₁ leaf₂ 0 path).QueriesSatisfy
      (fun q => q = leaf₁ ∨ q = leaf₂ ∨ ∃ u, ∃ s ∈ path, q = pairHashInput u s) := by
  unfold singlePairProg
  refine OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.mono (queriesSatisfy_merkleRootOfPathProg_zero leaf₁ path)
      fun q hq => by
        rcases hq with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)) fun _ =>
    OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.mono (queriesSatisfy_merkleRootOfPathProg_zero leaf₂ path)
        fun q hq => by
          rcases hq with rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h))
      fun _ => OracleComp.QueriesSatisfy.pure _

/-- **Base case `m = 0` under a single random oracle (Section III.C, Eq. (2))**: for an empty
Merkle path and `leaf₁ ≠ leaf₂`, `singleROFalsificationProb b leaf₁ leaf₂ i [] = 1 / 2 ^ b`. -/
theorem singleROFalsificationProb_nil (b : ℕ) {leaf₁ leaf₂ : List Bool} (hne : leaf₁ ≠ leaf₂)
    (i : ℕ) :
    singleROFalsificationProb b leaf₁ leaf₂ i [] = 1 / (2 : ℝ) ^ b := by
  rw [singleROFalsificationProb_eq_runWith_pair]
  have hmap :
      (OracleComp.runWith
          (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (do
            let r₁ ← merkleRootOfPathProg leaf₁ i []
            let r₂ ← merkleRootOfPathProg leaf₂ i []
            return (r₁, r₂))
          (fun _ => none)).map (fun z => decide (z.1.1 = z.1.2)) =
        (OracleComp.runWith
          (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (do
            let h₁ ← OracleComp.query (spec := MerkleHashSpec) leaf₁
            let h₂ ← OracleComp.query (spec := MerkleHashSpec) leaf₂
            return decide (h₁ = h₂))
          (fun _ => none)).map Prod.fst := by
    simp [merkleRootOfPathProg_nil, OracleComp.runWith_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  rw [hmap]
  exact randomOracle_collision_prob b hne

/-- **Single-Oracle Main Theorem (Section IV, Eq. (1) = Eq. (3))**: under a single shared uniform
`b`-bit random oracle (`Cslib.Crypto.merkleRootOfPathProg` with `RandomOracle.answer`), when the
substituted data block differs (`leaf₁ ≠ leaf₂`), the leaves are domain-separated from internal
node pair encodings along `path`, and the sibling hashes along `path` are pairwise distinct
(`path.Nodup`), the exact falsification probability at left-concatenation position `0` equals
Formula (3). -/
theorem singleROFalsificationProb_eq_exact (b : ℕ) {leaf₁ leaf₂ : List Bool}
    (hne : leaf₁ ≠ leaf₂) {path : List (List Bool)} (hnodup : path.Nodup)
    (hsep : ∀ x, ∀ s ∈ path, pairHashInput x s ≠ leaf₁ ∧ pairHashInput x s ≠ leaf₂) :
    singleROFalsificationProb b leaf₁ leaf₂ 0 path = exactFalsificationProb b path.length := by
  induction path using List.reverseRecOn with
  | nil =>
    rw [singleROFalsificationProb_nil b hne 0, List.length_nil, exactFalsificationProb_zero]
  | append_singleton path s ih =>
    have hnodup_prefix : path.Nodup := (List.nodup_append.mp hnodup).1
    have hs_not_mem : s ∉ path := by
      have h := (List.nodup_append.mp hnodup).2.2
      intro hs
      exact h s hs s (List.mem_singleton_self s) rfl
    have hsep_prefix :
        ∀ x, ∀ s' ∈ path, pairHashInput x s' ≠ leaf₁ ∧ pairHashInput x s' ≠ leaf₂ :=
      fun x s' hs' => hsep x s' (List.mem_append_left _ hs')
    have hsep_s : ∀ x, pairHashInput x s ≠ leaf₁ ∧ pairHashInput x s ≠ leaf₂ :=
      fun x => hsep x s (List.mem_append_right _ (List.mem_singleton_self s))
    rw [List.length_append, List.length_singleton, exactFalsificationProb_succ,
      ← ih hnodup_prefix hsep_prefix]
    rw [singleROFalsificationProb_eq_pairProg, singleROFalsificationProb_eq_pairProg]
    let mkQ : List Bool → List Bool := fun cur => pairHashInput cur s
    have hinj : Function.Injective mkQ := fun a₁ a₂ h => (pairHashInput_injective h).1
    have hinter :
        OracleComp.runWith (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (singlePairProg leaf₁ leaf₂ 0 (path ++ [s])) (fun _ => none) =
        (OracleComp.runWith (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (singlePairProg leaf₁ leaf₂ 0 path) (fun _ => none)).bind fun z =>
          (RandomOracle.answer (fun _ : List Bool => uniformList b) (mkQ z.1.1) z.2).bind
            fun r₁ =>
              (RandomOracle.answer (fun _ : List Bool => uniformList b) (mkQ z.1.2) r₁.2).bind
                fun r₂ => PMF.pure ((r₁.1, r₂.1), r₂.2) := by
      have hL :
          singlePairProg leaf₁ leaf₂ 0 (path ++ [s]) =
            (do
              let r₁ ← (merkleRootOfPathProg leaf₁ 0 path >>= fun a =>
                OracleComp.query (spec := MerkleHashSpec) (mkQ a))
              let r₂ ← (merkleRootOfPathProg leaf₂ 0 path >>= fun b =>
                OracleComp.query (spec := MerkleHashSpec) (mkQ b))
              return (r₁, r₂)) := by
        simp [singlePairProg, merkleRootOfPathProg_concat_zero, mkQ]
      rw [hL]
      exact runWith_answer_interleave (fun _ : List Bool => uniformList b)
        (merkleRootOfPathProg leaf₁ 0 path) (merkleRootOfPathProg leaf₂ 0 path)
        mkQ mkQ (fun _ => none)
    rw [hinter]
    refine pair_step_collision_prob b _ mkQ hinj ?_
    intro z hz x
    have hsupp := runWith_answer_cacheSupportedIn (fun _ : List Bool => uniformList b)
      (queriesSatisfy_singlePairProg_zero leaf₁ leaf₂ path) (cacheSupportedIn_empty _) hz
    by_contra hne_none
    rcases hsupp (mkQ x) hne_none with h1 | h2 | ⟨u, s', hs', h3⟩
    · exact (hsep_s x).1 h1
    · exact (hsep_s x).2 h2
    · exact hs_not_mem ((pairHashInput_injective h3).2 ▸ hs')

/-- Non-degenerate intended-domain witness inhabiting all hypotheses of
`singleROFalsificationProb_eq_exact` at hash bit length `b = 4` and path length `m = 3` (with
distinct `4`-bit siblings and non-pair leaves). -/
theorem singleROFalsificationProb_nonvacuous :
    let leaf₁ : List Bool := [false, false]
    let leaf₂ : List Bool := [true, true]
    let path : List (List Bool) :=
      [[false, false, false, false], [false, false, false, true], [false, false, true, false]]
    leaf₁ ≠ leaf₂ ∧ path.Nodup ∧
      (∀ x, ∀ s ∈ path, pairHashInput x s ≠ leaf₁ ∧ pairHashInput x s ≠ leaf₂) ∧
      singleROFalsificationProb 4 leaf₁ leaf₂ 0 path = exactFalsificationProb 4 3 := by
  intro leaf₁ leaf₂ path
  have hne : leaf₁ ≠ leaf₂ := by decide
  have hnodup : path.Nodup := by decide
  have hsep : ∀ x, ∀ s ∈ path, pairHashInput x s ≠ leaf₁ ∧ pairHashInput x s ≠ leaf₂ := by
    intro x s hs
    have hslen : s.length = 4 := by
      simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> rfl
    have hlen : (pairHashInput x s).length = 2 * x.length + 1 + s.length :=
      length_pairHashInput x s
    constructor <;> intro h <;> have hl := congrArg List.length h <;> simp [leaf₁, leaf₂] at hl <;>
      omega
  exact ⟨hne, hnodup, hsep, singleROFalsificationProb_eq_exact 4 hne hnodup hsep⟩

/-! ### Sharpness witness: single untagged RO with repeated siblings (`b = 1`, `m = 2`) -/

private theorem uniformList_one_eq :
    uniformList 1 = (PMF.uniformOfFintype Bool).map (fun bit => [bit]) := by
  rw [uniformList_succ 0, uniformList_zero]
  simp [PMF.map, PMF.pure_bind, Function.comp_def]

private theorem two_steps_repeated_sibling_eq (s : List Bool) (a : List Bool)
    (c : RandomOracle.Cache (fun _ : List Bool => List Bool))
    (hc : ∀ x, c (pairHashInput x s) = none) :
    let ro := RandomOracle.answer (fun _ : List Bool => uniformList 1)
    let q := fun x => pairHashInput x s
    (((ro (q a) c).bind fun r₁ =>
      (ro (q a) r₁.2).bind fun r₂ =>
      (ro (q r₁.1) r₂.2).bind fun w₁ =>
      (ro (q r₂.1) w₁.2).bind fun w₂ =>
        PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) =
      PMF.pure true := by
  intro ro q
  have hca : c (q a) = none := hc a
  simp only [ro, RandomOracle.answer_of_none _ _ (q a) hca, PMF.map_bind, PMF.bind_map,
    Function.comp_def]
  have hconst :
      ((uniformList 1).bind fun a₀ =>
        (RandomOracle.answer (fun _ : List Bool => uniformList 1) (q a)
            (Function.update c (q a) (some a₀))).bind fun r₂ =>
          (RandomOracle.answer (fun _ : List Bool => uniformList 1) (q a₀) r₂.2).bind fun w₁ =>
            (RandomOracle.answer (fun _ : List Bool => uniformList 1) (q r₂.1) w₁.2).bind
              fun w₂ => (PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) =
        (uniformList 1).bind fun _ => PMF.pure true := by
    refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    have hup1 : Function.update c (q a) (some v) (q a) = some v := by simp
    rw [RandomOracle.answer_of_some _ _ _ _ hup1, PMF.pure_bind]
    cases hqv : Function.update c (q a) (some v) (q v) with
    | some u =>
      simp [RandomOracle.answer_of_some _ _ _ _ hqv, PMF.pure_bind, PMF.pure_map]
    | none =>
      simp only [RandomOracle.answer_of_none _ _ _ hqv, PMF.bind_map, Function.comp_def]
      have hconst2 :
          ((uniformList 1).bind fun u =>
            (RandomOracle.answer (fun _ : List Bool => uniformList 1) (q v)
                (Function.update (Function.update c (q a) (some v)) (q v) (some u))).bind
                fun w₂ => (PMF.pure ((u, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) =
            (uniformList 1).bind fun _ => PMF.pure true := by
        refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
        have hup2 :
            Function.update (Function.update c (q a) (some v)) (q v) (some u) (q v) = some u := by
          simp
        simp [RandomOracle.answer_of_some _ _ _ _ hup2, PMF.pure_bind, PMF.pure_map]
      rw [hconst2, PMF.bind_const]
  rw [hconst, PMF.bind_const]

private theorem two_steps_repeated_sibling_ne (s : List Bool) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    (c : RandomOracle.Cache (fun _ : List Bool => List Bool))
    (hc : ∀ x, c (pairHashInput x s) = none) :
    let ro := RandomOracle.answer (fun _ : List Bool => uniformList 1)
    let q := fun x => pairHashInput x s
    (((ro (q [b₁]) c).bind fun r₁ =>
      (ro (q [b₂]) r₁.2).bind fun r₂ =>
      (ro (q r₁.1) r₂.2).bind fun w₁ =>
      (ro (q r₂.1) w₁.2).bind fun w₂ =>
        PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) true =
      1 / 2 := by
  intro ro q
  have hqne : q [b₁] ≠ q [b₂] := fun h => hne (List.cons.inj (pairHashInput_injective h).1).1
  have hc1 : c (q [b₁]) = none := hc [b₁]
  have hc2 : c (q [b₂]) = none := hc [b₂]
  have hstep :
      (((ro (q [b₁]) c).bind fun r₁ =>
        (ro (q [b₂]) r₁.2).bind fun r₂ =>
        (ro (q r₁.1) r₂.2).bind fun w₁ =>
        (ro (q r₂.1) w₁.2).bind fun w₂ =>
          PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) =
        (PMF.uniformOfFintype Bool).bind fun v₁ =>
          (PMF.uniformOfFintype Bool).bind fun v₂ =>
            PMF.pure (decide (v₁ = v₂)) := by
    simp only [ro, RandomOracle.answer_of_none _ _ (q [b₁]) hc1, uniformList_one_eq,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun v₁ _ => ?_
    have hup2 : Function.update c (q [b₁]) (some [v₁]) (q [b₂]) = none := by
      rw [Function.update_of_ne (Ne.symm hqne), hc2]
    simp only [RandomOracle.answer_of_none _ _ (q [b₂]) hup2, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun v₂ _ => ?_
    let c₂ := Function.update (Function.update c (q [b₁]) (some [v₁])) (q [b₂]) (some [v₂])
    have hc2_b1 : c₂ (q [b₁]) = some [v₁] := by
      simp [c₂, Function.update_of_ne hqne]
    have hcases : ∀ b : Bool, b = b₁ ∨ b = b₂ := by
      intro b; cases b <;> cases b₁ <;> cases b₂ <;> simp_all
    rcases hcases v₁ with rfl | rfl <;> rcases hcases v₂ with rfl | rfl
    · simp [c₂, hc2_b1, RandomOracle.answer_of_some, PMF.pure_bind, PMF.pure_map]
    · simp [c₂, hc2_b1, RandomOracle.answer_of_some, PMF.pure_bind, PMF.pure_map, hne]
    · simp [c₂, hc2_b1, RandomOracle.answer_of_some, PMF.pure_bind, PMF.pure_map, hne, Ne.symm hne]
    · simp [RandomOracle.answer_of_some, PMF.pure_bind, PMF.pure_map]
  rw [hstep]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    PMF.pure_apply, tsum_bool]
  norm_num
  rw [← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Sharpness of level separation / distinct siblings under a single random oracle**:
for `b = 1`, `m = 2`, distinct leaves `leaf₁ ≠ leaf₂` separated from internal pair encodings, and
a repeated sibling path `[s, s]`, the true single-oracle falsification probability is `3 / 4`,
strictly smaller than Formula (3)'s value `7 / 8`. -/
theorem singleROFalsificationProb_repeated_sibling_b1_m2 {leaf₁ leaf₂ : List Bool}
    (hne : leaf₁ ≠ leaf₂) (s : List Bool)
    (hsep : ∀ x, pairHashInput x s ≠ leaf₁ ∧ pairHashInput x s ≠ leaf₂) :
    singleROFalsificationProb 1 leaf₁ leaf₂ 0 [s, s] = 3 / 4 := by
  rw [singleROFalsificationProb_eq_pairProg]
  let ro := RandomOracle.answer (fun _ : List Bool => uniformList 1)
  let q : List Bool → List Bool := fun x => pairHashInput x s
  have hinter1 :
      OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 [s, s]) (fun _ => none) =
      (OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 [s]) (fun _ => none)).bind fun z =>
        (ro (q z.1.1) z.2).bind fun w₁ =>
          (ro (q z.1.2) w₁.2).bind fun w₂ => PMF.pure ((w₁.1, w₂.1), w₂.2) := by
    have hL :
        singlePairProg leaf₁ leaf₂ 0 [s, s] =
          (do
            let r₁ ← (merkleRootOfPathProg leaf₁ 0 [s] >>= fun a =>
              OracleComp.query (spec := MerkleHashSpec) (q a))
            let r₂ ← (merkleRootOfPathProg leaf₂ 0 [s] >>= fun b =>
              OracleComp.query (spec := MerkleHashSpec) (q b))
            return (r₁, r₂)) := by
      unfold singlePairProg
      rw [show [s, s] = [s] ++ [s] from rfl, merkleRootOfPathProg_concat_zero,
        merkleRootOfPathProg_concat_zero]
    rw [hL]
    exact runWith_answer_interleave (fun _ : List Bool => uniformList 1)
      (merkleRootOfPathProg leaf₁ 0 [s]) (merkleRootOfPathProg leaf₂ 0 [s])
      q q (fun _ => none)
  have hinter0 :
      OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 [s]) (fun _ => none) =
      (OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 []) (fun _ => none)).bind fun z =>
        (ro (q z.1.1) z.2).bind fun r₁ =>
          (ro (q z.1.2) r₁.2).bind fun r₂ => PMF.pure ((r₁.1, r₂.1), r₂.2) := by
    have hL :
        singlePairProg leaf₁ leaf₂ 0 [s] =
          (do
            let r₁ ← (merkleRootOfPathProg leaf₁ 0 [] >>= fun a =>
              OracleComp.query (spec := MerkleHashSpec) (q a))
            let r₂ ← (merkleRootOfPathProg leaf₂ 0 [] >>= fun b =>
              OracleComp.query (spec := MerkleHashSpec) (q b))
            return (r₁, r₂)) := by
      unfold singlePairProg
      rw [show [s] = [] ++ [s] from rfl, merkleRootOfPathProg_concat_zero,
        merkleRootOfPathProg_concat_zero]
    rw [hL]
    exact runWith_answer_interleave (fun _ : List Bool => uniformList 1)
      (merkleRootOfPathProg leaf₁ 0 []) (merkleRootOfPathProg leaf₂ 0 [])
      q q (fun _ => none)
  have hbase :
      OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 []) (fun _ => none) =
        (PMF.uniformOfFintype Bool).bind fun a₁ =>
          (PMF.uniformOfFintype Bool).bind fun a₂ =>
            PMF.pure (([a₁], [a₂]),
              Function.update (Function.update (fun _ => none) leaf₁ (some [a₁])) leaf₂
                (some [a₂])) := by
    simp only [singlePairProg, merkleRootOfPathProg_nil, OracleComp.runWith_bind,
      OracleComp.runWith_query, OracleComp.runWith_pure, ro,
      RandomOracle.answer_of_none _ (fun _ : List Bool => (none : Option (List Bool))) leaf₁ rfl,
      uniformList_one_eq, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun a₁ _ => ?_
    have hup : Function.update (fun _ : List Bool => (none : Option (List Bool)))
        leaf₁ (some [a₁]) leaf₂ = none := by
      rw [Function.update_of_ne (Ne.symm hne)]
    simp [RandomOracle.answer_of_none _ _ leaf₂ hup, PMF.bind_map, Function.comp_def]
  have hprob_enn :
      ((OracleComp.runWith ro (singlePairProg leaf₁ leaf₂ 0 [s, s]) (fun _ => none)).map
        fun z => decide (z.1.1 = z.1.2)) true = 3 / 4 := by
    rw [hinter1, hinter0, hbase, PMF.bind_bind]
    simp only [PMF.bind_bind, PMF.pure_bind]
    have hfresh : ∀ (a₁ a₂ : Bool) (x : List Bool),
        Function.update (Function.update (fun _ : List Bool => (none : Option (List Bool)))
          leaf₁ (some [a₁])) leaf₂ (some [a₂]) (q x) = none := by
      intro a₁ a₂ x
      rw [Function.update_of_ne (hsep x).2, Function.update_of_ne (hsep x).1]
    have hinner : ∀ a₁ a₂ : Bool,
        (((ro (q [a₁]) (Function.update (Function.update (fun _ => none) leaf₁ (some [a₁]))
            leaf₂ (some [a₂]))).bind fun r₁ =>
          (ro (q [a₂]) r₁.2).bind fun r₂ =>
          (ro (q r₁.1) r₂.2).bind fun w₁ =>
          (ro (q r₂.1) w₁.2).bind fun w₂ =>
            PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) true =
          if a₁ = a₂ then 1 else 1 / 2 := by
      intro a₁ a₂
      by_cases hab : a₁ = a₂
      · subst hab
        rw [two_steps_repeated_sibling_eq s [a₁] _ (hfresh a₁ a₁)]
        simp
      · rw [two_steps_repeated_sibling_ne s hab _ (hfresh a₁ a₂)]
        simp [hab]
    rw [PMF.map_bind, PMF.bind_apply]
    have hsum :
        (∑' a₁ : Bool, (PMF.uniformOfFintype Bool) a₁ *
          (((PMF.uniformOfFintype Bool).bind fun a₂ =>
            (ro (q [a₁]) (Function.update (Function.update (fun _ => none) leaf₁ (some [a₁]))
              leaf₂ (some [a₂]))).bind fun r₁ =>
            (ro (q [a₂]) r₁.2).bind fun r₂ =>
            (ro (q r₁.1) r₂.2).bind fun w₁ =>
            (ro (q r₂.1) w₁.2).bind fun w₂ =>
              PMF.pure ((w₁.1, w₂.1), w₂.2)).map fun z => decide (z.1.1 = z.1.2)) true) =
        ∑' a₁ : Bool, (2 : ENNReal)⁻¹ *
          ∑' a₂ : Bool, (2 : ENNReal)⁻¹ * (if a₁ = a₂ then (1 : ENNReal) else 1 / 2) := by
      refine tsum_congr fun a₁ => ?_
      rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      congr 1
      rw [PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun a₂ => ?_
      rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hinner a₁ a₂]
    rw [hsum]
    simp_rw [tsum_bool]
    have h2 : (2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * 1 + (2 : ENNReal)⁻¹ * (1 / 2)) +
        (2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * (1 / 2) + (2 : ENNReal)⁻¹ * 1) = 3 / 4 := by
      have h4 : (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = 1 / 4 := by
        rw [one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      have h8 : (2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * (1 / 2)) = 1 / 8 := by
        rw [← mul_assoc, h4, one_div, one_div, one_div,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      simp only [mul_add, mul_one, h4, h8]
      rw [show (1 : ENNReal) / 4 + 1 / 8 + (1 / 8 + 1 / 4) = (2 + 1 + 1 + 2) / 8 by
            simp only [ENNReal.add_div]
            have h28 : (2 : ENNReal) / 8 = 1 / 4 := by
              rw [show (2 : ENNReal) = 2 * 1 by norm_num, show (8 : ENNReal) = 2 * 4 by norm_num,
                ENNReal.mul_div_mul_left 1 4 (by norm_num) (by norm_num)]
            rw [h28]; ring]
      norm_num
      rw [show (6 : ENNReal) = 2 * 3 by norm_num, show (8 : ENNReal) = 2 * 4 by norm_num,
        ENNReal.mul_div_mul_left 3 4 (by norm_num) (by norm_num)]
    simpa using h2
  rw [hprob_enn, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]

/-- Concrete witness that without level separation or distinct siblings, the single-oracle
falsification probability differs from Formula (3): `3 / 4 ≠ 7 / 8`. -/
theorem singleROFalsificationProb_repeated_sibling_ne_exact :
    singleROFalsificationProb 1 [false] [true] 0 [[false], [false]] ≠
      exactFalsificationProb 1 2 := by
  have hsep : ∀ x, pairHashInput x [false] ≠ [false] ∧ pairHashInput x [false] ≠ [true] := by
    intro x
    have hlen : (pairHashInput x [false]).length = 2 * x.length + 1 + 1 :=
      length_pairHashInput x [false]
    constructor <;> intro h <;> have hl := congrArg List.length h <;> simp at hl <;> omega
  rw [singleROFalsificationProb_repeated_sibling_b1_m2 (by decide) [false] hsep,
    exactFalsificationProb_eq_one_sub_pow]
  norm_num

end Papers.arxiv_2404_12093
