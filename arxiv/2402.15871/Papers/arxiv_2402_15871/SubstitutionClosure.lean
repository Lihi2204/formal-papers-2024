module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15871.Substitutions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P-Closure of General Resolution Under Substitutions

This module proves that general resolution is p-closed under substitutions
(`pClosedUnderSubstitutions_resolution`) and shows polynomial-time computability of the
collapsing substitution `bussYolcuFiniteSubst` (used in Corollary 4.6 of Sam Buss and Emre Yolcu,
"Regular resolution effectively simulates resolution", `arXiv:2402.15871`).

## Main definitions

* `Papers.arxiv_2402_15871.substResRaw`, `Papers.arxiv_2402_15871.substResProof`:
  polynomial-time substitution rewriter for resolution certificates.

## Main results

* `Papers.arxiv_2402_15871.pClosedUnderSubstitutions_resolution`: general resolution is p-closed
  under substitutions.
* `Papers.arxiv_2402_15871.computableInPolyTime_bussYolcuFiniteSubst`: polynomial-time
  computability of `bussYolcuFiniteSubst`.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time substitution proof rewriter -/

/-- Deduplicate a clause while preserving its literal set. -/
@[expose] def dedupClause (c : Clause ℕ) : Clause ℕ :=
  c.foldl (fun acc l => if decide (l ∈ acc) then acc else acc ++ [l]) []

private theorem dedupClause_spec (c : Clause ℕ) :
    (∀ l, l ∈ dedupClause c ↔ l ∈ c) ∧ (dedupClause c).Nodup := by
  have haux : ∀ (l acc : Clause ℕ), acc.Nodup →
      let r := l.foldl (fun a x => if decide (x ∈ a) then a else a ++ [x]) acc
      (∀ y, y ∈ r ↔ y ∈ acc ∨ y ∈ l) ∧ r.Nodup := by
    intro l
    induction l with
    | nil => intro acc ha; exact ⟨fun _ => by simp, ha⟩
    | cons x t ih =>
      intro acc ha
      simp only [List.foldl_cons]
      split_ifs with hx
      · have hx' : x ∈ acc := of_decide_eq_true hx
        obtain ⟨hmem, hnd⟩ := ih acc ha
        refine ⟨fun y => ?_, hnd⟩
        rw [hmem]
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim Or.inl (fun ht => Or.inr (Or.inr ht)),
          fun h => h.elim Or.inl (fun hxt => hxt.elim (fun heq => Or.inl (heq ▸ hx')) Or.inr)⟩
      · have hx' : x ∉ acc := by simpa using hx
        have ha' : (acc ++ [x]).Nodup := by
          rw [List.nodup_append]
          exact ⟨ha, List.nodup_singleton x, fun a ha_m b hb_m heq => by
            simp only [List.mem_singleton] at hb_m
            rw [hb_m] at heq
            exact hx' (heq ▸ ha_m)⟩
        obtain ⟨hmem, hnd⟩ := ih (acc ++ [x]) ha'
        refine ⟨fun y => ?_, hnd⟩
        rw [hmem]
        simp only [List.mem_append, List.mem_cons]
        tauto
  obtain ⟨hmem, hnd⟩ := haux c [] List.nodup_nil
  exact ⟨fun l => by simpa [dedupClause] using hmem l, hnd⟩

/-- Deduplicated resolvent of two clauses on variable `x`. -/
@[expose] def resolveClauseRaw (c₁ c₂ : Clause ℕ) (x : ℕ) : Clause ℕ :=
  dedupClause ((c₁.filter fun l => decide (l ≠ (x, true))) ++
    (c₂.filter fun l => decide (l ≠ (x, false))))

private theorem isResolvent_resolveClauseRaw {c₁ c₂ : Clause ℕ} {x : ℕ}
    (h1 : (x, true) ∈ c₁) (h2 : (x, false) ∉ c₁)
    (h3 : (x, false) ∈ c₂) (h4 : (x, true) ∉ c₂) :
    IsResolvent c₁ c₂ (resolveClauseRaw c₁ c₂ x) x := by
  refine ⟨h1, h2, h3, h4, fun l => ?_⟩
  rw [resolveClauseRaw, (dedupClause_spec _).1]
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]

/-- Reuse an existing `Clause.SetEq`-equal step in `out` or append `(c, j)`. -/
@[expose] def appendOrFindStep (out : List RawStep) (c : Clause ℕ) (j : RawJust) :
    List RawStep × ℕ :=
  (out.zipIdx.find? fun sk => clauseSetEqBool sk.1.1 c).elim
    (out ++ [(c, j)], out.length)
    fun sk => (out, sk.2)

/-- Handle the literal-pivot resolution branch of `substStep`. -/
@[expose] def substResolveLit (out : List RawStep) (mi mj : Option ℕ) (l : Literal ℕ) :
    List RawStep × Option ℕ :=
  mi.elim (out, mj) fun i' =>
    mj.elim (out, some i') fun j' =>
      let ci := (out.getD i' ([], none)).1
      let cj := (out.getD j' ([], none)).1
      if !decide ((l.1, l.2) ∈ ci) then
        (out, some i')
      else if !decide ((l.1, !l.2) ∈ cj) then
        (out, some j')
      else
        let r := if l.2 then resolveClauseRaw ci cj l.1 else resolveClauseRaw cj ci l.1
        let jst : RawJust := if l.2 then some ((i', j'), l.1) else some ((j', i'), l.1)
        let res := appendOrFindStep out r jst
        (res.1, some res.2)

/-- Handle a single resolution step inside `substStep` when `s.1|_σ = some c_k`. -/
@[expose] def substStepActive (σ : FiniteSubst) (st : List RawStep × List (Option ℕ))
    (c_k : Clause ℕ) (just : RawJust) : List RawStep × List (Option ℕ) :=
  let out := st.1
  let mapIdx := st.2
  just.elim
    (let res := appendOrFindStep out (dedupClause c_k) none
     (res.1, mapIdx ++ [some res.2]))
    fun t =>
      let mi := mapIdx.getD t.1.1 none
      let mj := mapIdx.getD t.1.2 none
      match applySubstLit σ.toSubst (t.2, true) with
      | .const b => (out, mapIdx ++ [if b then mj else mi])
      | .lit l =>
        let res := substResolveLit out mi mj l
        (res.1, mapIdx ++ [res.2])

/-- One step of the polynomial-time substitution proof rewriter. -/
@[expose] def substStep (σ : FiniteSubst) (st : List RawStep × List (Option ℕ))
    (s : RawStep) : List RawStep × List (Option ℕ) :=
  (applySubstClause σ.toSubst s.1).elim
    (st.1, st.2 ++ [none])
    fun c_k => substStepActive σ st c_k s.2

/-- Fold `substStep` over a raw resolution derivation. -/
@[expose] def substResFold (σ : FiniteSubst) (raw : List RawStep) :
    List RawStep × List (Option ℕ) :=
  raw.foldl (substStep σ) ([], [])

/-- Rewrite a raw resolution derivation of `φ` under `σ` into a raw derivation of `φ|_σ`. -/
@[expose] def substResRaw (φ : CNF ℕ) (raw : List RawStep) (σ : FiniteSubst) : List RawStep :=
  if checkResCert (φ, raw) then
    let st := substResFold σ raw
    let lastIdx := (st.2.getD (raw.length - 1) none).getD 0
    st.1.take (lastIdx + 1)
  else
    [([], none)]

/-- Polynomial-time map witnessing p-closure of general resolution under substitutions. -/
@[expose] def substResProof (p : List Bool × FiniteSubst) : List Bool :=
  let cert := resCertDecoder.decode p.1
  if checkResCert cert then
    encResCert (applySubstCNF p.2.toSubst cert.1, substResRaw cert.1 cert.2 p.2)
  else
    encResCert ([[]], [([], none)])

/-! ### Prefix invariant and correctness of `substResRaw` -/

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Invariant maintained after processing a prefix `consumed` of a certified refutation `raw`. -/
private def SubstInv (φ : CNF ℕ) (σ : FiniteSubst)
    (consumed : List RawStep) (st : List RawStep × List (Option ℕ)) : Prop :=
  let φ' := applySubstCNF σ.toSubst φ
  let out := st.1
  let mapIdx := st.2
  IsResDerivation φ' (out.map toResStep) ∧
  out.length ≤ consumed.length ∧
  mapIdx.length = consumed.length ∧
  (∀ k (hk : k < out.length),
    out[k].1.Nodup ∧ ¬ Clause.IsTautology out[k].1 ∧ ∀ l ∈ out[k].1, ∃ c ∈ φ', l ∈ c) ∧
  (∀ k (hk : k < out.length),
    match out[k].2 with
    | none => True
    | some ((a, b), y) => a < k ∧ b < k ∧ ∃ c ∈ φ', ∃ pol : Bool, (y, pol) ∈ c) ∧
  (∀ k (hk : k < consumed.length),
    (applySubstClause σ.toSubst consumed[k].1 = none → mapIdx.getD k none = none) ∧
    ∀ c_k, applySubstClause σ.toSubst consumed[k].1 = some c_k →
      ∃ idx, mapIdx.getD k none = some idx ∧ ∃ (hidx : idx < out.length),
        ∀ l ∈ out[idx].1, l ∈ c_k)

private theorem appendOrFindStep_spec {φ' : CNF ℕ} {out : List RawStep} {c : Clause ℕ}
    {j : RawJust}
    (hder : IsResDerivation φ' (out.map toResStep))
    (hnd : c.Nodup) (hnt : ¬ Clause.IsTautology c)
    (hlits : ∀ l ∈ c, ∃ d ∈ φ', l ∈ d)
    (hstep_ok : match j with
      | none => ∃ d ∈ φ', Clause.SetEq d c
      | some ((a, b), y) => ∃ (ha : a < out.length) (hb : b < out.length),
          IsResolvent out[a].1 out[b].1 c y ∧
          ∃ d ∈ φ', ∃ pol : Bool, (y, pol) ∈ d)
    (hout_cl : ∀ k (hk : k < out.length),
      out[k].1.Nodup ∧ ¬ Clause.IsTautology out[k].1 ∧ ∀ l ∈ out[k].1, ∃ d ∈ φ', l ∈ d)
    (hout_j : ∀ k (hk : k < out.length),
      match out[k].2 with
      | none => True
      | some ((a, b), y) => a < k ∧ b < k ∧ ∃ d ∈ φ', ∃ pol : Bool, (y, pol) ∈ d) :
    let res := appendOrFindStep out c j
    IsResDerivation φ' (res.1.map toResStep) ∧
    out.length ≤ res.1.length ∧
    res.1.length ≤ out.length + 1 ∧
    (∃ (hres2 : res.2 < res.1.length), Clause.SetEq res.1[res.2].1 c) ∧
    (∀ k (hk : k < out.length) (hk' : k < res.1.length), res.1[k] = out[k]) ∧
    (∀ k (hk : k < res.1.length),
      res.1[k].1.Nodup ∧ ¬ Clause.IsTautology res.1[k].1 ∧ ∀ l ∈ res.1[k].1, ∃ d ∈ φ', l ∈ d) ∧
    (∀ k (hk : k < res.1.length),
      match res.1[k].2 with
      | none => True
      | some ((a, b), y) => a < k ∧ b < k ∧ ∃ d ∈ φ', ∃ pol : Bool, (y, pol) ∈ d) := by
  dsimp only [appendOrFindStep]
  cases hfind : out.zipIdx.find? fun sk => clauseSetEqBool sk.1.1 c with
  | some sk =>
    simp only [Option.elim_some]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hget_lt : ∃ hlt : sk.2 < out.length, out[sk.2] = sk.1 := by
      cases hq : out[sk.2]? with
      | none => rw [hq] at hmem; simp at hmem
      | some s =>
        rw [hq] at hmem
        simp only [Option.some.injEq] at hmem
        have hlt' : sk.2 < out.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq
          cases hq
        rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at hq
        exact ⟨hlt', hq.trans hmem⟩
    obtain ⟨hlt, hget⟩ := hget_lt
    have hse : Clause.SetEq (out[sk.2]'hlt).1 c := by
      rw [hget]
      exact clauseSetEqBool_eq_true_iff.1 hpred
    exact ⟨hder, le_rfl, Nat.le_succ _, ⟨hlt, hse⟩, fun _ _ _ => trivial, hout_cl, hout_j⟩
  | none =>
    simp only [Option.elim_none]
    have hno : ∀ k (hk : k < out.length), ¬ Clause.SetEq out[k].1 c := by
      intro k hk hse
      have hmem : (out[k], k) ∈ out.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hk]
      have hfalse := List.find?_eq_none.1 hfind (out[k], k) hmem
      exact hfalse (clauseSetEqBool_eq_true_iff.2 hse)
    have hpres : ∀ k (hk : k < out.length) (hk' : k < (out ++ [(c, j)]).length),
        (out ++ [(c, j)])[k] = out[k] :=
      fun k hk _ => List.getElem_append_left hk
    have hlast : (out ++ [(c, j)])[out.length]'(by simp) = (c, j) := by simp
    have hdag' : IsResDAG φ' ((out ++ [(c, j)]).map toResStep) := by
      intro k hk
      have hk' : k < out.length + 1 := by simpa using hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
      · have hval := (hder.1 k (by simpa using hlt)).2
        refine ⟨hk, ?_⟩
        simp only [List.getElem_map, hpres k hlt (by simp; omega)] at hval ⊢
        cases hj : (toResStep out[k]).just with
        | init => simpa [hj] using hval
        | resolve a b y =>
          rw [hj] at hval
          obtain ⟨ha, hb, hres⟩ := hval
          refine ⟨ha, hb, ?_⟩
          have ha' : a < out.length := ha.trans hlt
          have hb' : b < out.length := hb.trans hlt
          simpa [List.getElem_map, hpres a ha' (by simp; omega),
            hpres b hb' (by simp; omega)] using hres
      · refine ⟨hk, ?_⟩
        simp only [List.getElem_map, hlast]
        cases j with
        | none =>
          rw [toResStep_just_none rfl]
          simpa [toResStep_clause] using hstep_ok
        | some t =>
          obtain ⟨⟨a, b⟩, y⟩ := t
          rw [toResStep_just_some rfl]
          obtain ⟨ha, hb, hres, -⟩ := hstep_ok
          refine ⟨ha, hb, ?_⟩
          simpa [List.getElem_map, hpres a ha (by simp; omega),
            hpres b hb (by simp; omega), toResStep_clause] using hres
    have hdist' : ∀ a b (ha : a < ((out ++ [(c, j)]).map toResStep).length)
        (hb : b < ((out ++ [(c, j)]).map toResStep).length),
        Clause.SetEq (((out ++ [(c, j)]).map toResStep)[a]).clause
          (((out ++ [(c, j)]).map toResStep)[b]).clause → a = b := by
      intro a b ha hb hse
      have ha' : a < out.length + 1 := by simpa using ha
      have hb' : b < out.length + 1 := by simpa using hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha') with h1 | rfl <;>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb') with h2 | rfl
      · simp only [List.getElem_map, hpres a h1 (by simp; omega),
          hpres b h2 (by simp; omega)] at hse
        exact hder.2 a b (by simpa using h1) (by simpa using h2)
          (by simpa [List.getElem_map] using hse)
      · simp only [List.getElem_map, hpres a h1 (by simp; omega), hlast, toResStep_clause] at hse
        exact absurd hse (hno a h1)
      · simp only [List.getElem_map, hpres b h2 (by simp; omega), hlast, toResStep_clause] at hse
        exact absurd hse.symm (hno b h2)
      · rfl
    refine ⟨⟨hdag', hdist'⟩, by simp, by simp, ⟨by simp, by simp [Clause.SetEq.refl]⟩,
      hpres, ?_, ?_⟩
    · intro k hk
      have hk' : k < out.length + 1 := by simpa using hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
      · simpa [hpres k hlt hk] using hout_cl k hlt
      · exact ⟨by simpa [hlast] using hnd, by simpa [hlast] using hnt,
          by simpa [hlast] using hlits⟩
    · intro k hk
      have hk' : k < out.length + 1 := by simpa using hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
      · simpa [hpres k hlt hk] using hout_j k hlt
      · simp only [hlast]
        cases j with
        | none => trivial
        | some t =>
          obtain ⟨⟨a, b⟩, y⟩ := t
          obtain ⟨ha, hb, -, hy⟩ := hstep_ok
          exact ⟨ha, hb, hy⟩

private theorem substInv_preserve {φ : CNF ℕ} {raw : List RawStep} {σ : FiniteSubst}
    (href : IsResRefutation φ (raw.map toResStep))
    {consumed : List RawStep} {s : RawStep} {st : List RawStep × List (Option ℕ)}
    (hpref : consumed ++ [s] <+: raw)
    (hinv : SubstInv φ σ consumed st) :
    SubstInv φ σ (consumed ++ [s]) (substStep σ st s) := by
  obtain ⟨hder, hout_le, hmap_len, hout_cl, hout_j, hmap_spec⟩ := hinv
  obtain ⟨rest, hraw_eq⟩ := hpref
  set k := consumed.length
  have hraw_eq' : raw = consumed ++ (s :: rest) := by
    rw [← hraw_eq, List.append_assoc, List.singleton_append]
  have hk_raw : k < raw.length := by rw [hraw_eq']; simp [k]
  have hs_eq : raw[k] = s := by
    have h1 := List.getElem_of_eq hraw_eq' hk_raw
    rw [List.getElem_append_right le_rfl] at h1
    simpa [k] using h1
  have hcons_eq : ∀ m (hm : m < k), raw[m]'(hm.trans hk_raw) = consumed[m] := by
    intro m hm
    have h1 := List.getElem_of_eq hraw_eq' (hm.trans hk_raw)
    rwa [List.getElem_append_left hm] at h1
  have lift_old : ∀ (out' : List RawStep) (v : Option ℕ)
      (hle : st.1.length ≤ out'.length)
      (hpres : ∀ p (hp : p < st.1.length) (hp' : p < out'.length), out'[p] = st.1[p])
      (hlast_none : applySubstClause σ.toSubst s.1 = none → v = none)
      (hlast_some : ∀ c_k, applySubstClause σ.toSubst s.1 = some c_k →
        ∃ idx, v = some idx ∧ ∃ (hidx : idx < out'.length), ∀ l ∈ out'[idx].1, l ∈ c_k),
      ∀ m (hm : m < (consumed ++ [s]).length),
        (applySubstClause σ.toSubst (consumed ++ [s])[m].1 = none →
          (st.2 ++ [v]).getD m none = none) ∧
        ∀ c_m, applySubstClause σ.toSubst (consumed ++ [s])[m].1 = some c_m →
          ∃ idx, (st.2 ++ [v]).getD m none = some idx ∧ ∃ (hidx : idx < out'.length),
            ∀ l ∈ out'[idx].1, l ∈ c_m := by
    intro out' v hle hpres hln hls m hm
    have hm' : m < k + 1 := by simpa [k] using hm
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm') with hlt | rfl
    · have hget_m : (st.2 ++ [v]).getD m none = st.2.getD m none := by
        rw [getD_eq_getElem_of_lt _ _ (by simp; omega), getD_eq_getElem_of_lt _ _ (by omega),
          List.getElem_append_left (by omega)]
      rw [List.getElem_append_left hlt, hget_m]
      obtain ⟨h1, h2⟩ := hmap_spec m hlt
      refine ⟨h1, fun c_m hcm => ?_⟩
      obtain ⟨idx, hidx_eq, hidx_lt, hsub⟩ := h2 c_m hcm
      exact ⟨idx, hidx_eq, hidx_lt.trans_le hle,
        by simpa [hpres idx hidx_lt (hidx_lt.trans_le hle)] using hsub⟩
    · have hget_k : (st.2 ++ [v]).getD k none = v := by
        rw [getD_eq_getElem_of_lt _ _ (by simp; omega),
          List.getElem_append_right (by omega)]
        simp [hmap_len, k]
      have hcons_k : (consumed ++ [s])[k] = s := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hcons_k, hget_k]
      exact ⟨hln, hls⟩
  unfold substStep
  cases hsc : applySubstClause σ.toSubst s.1 with
  | none =>
    simp only [Option.elim_none]
    refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
      lift_old st.1 none le_rfl (fun _ _ _ => rfl) (fun _ => rfl) (fun _ h => by simp [hsc] at h)⟩
  | some c_k =>
    simp only [Option.elim_some, substStepActive]
    obtain ⟨hnt_ck, hno_true_ck, hmem_ck⟩ := applySubstClause_eq_some_iff hsc
    have hval := (href.1.1 k (by simpa using hk_raw)).2
    simp only [List.getElem_map, hs_eq] at hval
    cases hj : s.2 with
    | none =>
      simp only [Option.elim_none]
      rw [toResStep_just_none hj, toResStep_clause] at hval
      obtain ⟨c₀, hc₀_mem, hse₀⟩ := hval
      obtain ⟨hnone_iff, hsome_se⟩ := applySubstClause_setEq σ.toSubst hse₀
      have hc₀_ne : applySubstClause σ.toSubst c₀ ≠ none := by
        intro h; rw [hnone_iff.1 h] at hsc; cases hsc
      cases hc₀' : applySubstClause σ.toSubst c₀ with
      | none => exact absurd hc₀' hc₀_ne
      | some d₀ =>
        have hse_d : Clause.SetEq d₀ c_k := hsome_se d₀ c_k hc₀' hsc
        have hd₀_in : d₀ ∈ applySubstCNF σ.toSubst φ := mem_applySubstCNF_iff.2 ⟨c₀, hc₀_mem, hc₀'⟩
        have hdd_spec := dedupClause_spec c_k
        have hnt_dd : ¬ Clause.IsTautology (dedupClause c_k) := by
          rintro ⟨x, ht, hf⟩
          exact hnt_ck ⟨x, (hdd_spec.1 _).1 ht, (hdd_spec.1 _).1 hf⟩
        have hlits_dd : ∀ l ∈ dedupClause c_k, ∃ d ∈ applySubstCNF σ.toSubst φ, l ∈ d :=
          fun l hl => ⟨d₀, hd₀_in, (hse_d l).2 ((hdd_spec.1 l).1 hl)⟩
        have hstep_ok : ∃ d ∈ applySubstCNF σ.toSubst φ, Clause.SetEq d (dedupClause c_k) :=
          ⟨d₀, hd₀_in, hse_d.trans fun l => (hdd_spec.1 l).symm⟩
        obtain ⟨hder', hge', hlen', ⟨hidx_lt, hidx_se⟩, hpres, hout_cl', hout_j'⟩ :=
          appendOrFindStep_spec (j := none) hder hdd_spec.2 hnt_dd hlits_dd hstep_ok hout_cl hout_j
        refine ⟨hder', by simp; omega, by simp [hmap_len, k], hout_cl', hout_j',
          lift_old _ _ hge' hpres (fun h => by simp [hsc] at h)
            (fun c' hc' => by
              rw [hsc, Option.some.injEq] at hc'; subst hc'
              exact ⟨_, rfl, hidx_lt, fun l hl => (hdd_spec.1 l).1 ((hidx_se l).1 hl)⟩)⟩
    | some t =>
      obtain ⟨⟨i, j⟩, x⟩ := t
      simp only [Option.elim_some]
      rw [toResStep_just_some hj] at hval
      obtain ⟨hi_k, hj_k, hres⟩ := hval
      simp only [toResStep_clause, hcons_eq i hi_k, hcons_eq j hj_k] at hres
      have hsub_i : ∀ l ∈ consumed[i].1, l ≠ (x, true) → l ∈ s.1 :=
        fun l hl hne => (hres.2.2.2.2 l).2 (Or.inl ⟨hl, hne⟩)
      have hsub_j : ∀ l ∈ consumed[j].1, l ≠ (x, false) → l ∈ s.1 :=
        fun l hl hne => (hres.2.2.2.2 l).2 (Or.inr ⟨hl, hne⟩)
      cases hsv : applySubstLit σ.toSubst (x, true) with
      | const b =>
        cases b with
        | true =>
          simp only [↓reduceIte]
          have hxf : applySubstLit σ.toSubst (x, false) = .const false := by
            have := applySubstLit_neg σ.toSubst x true
            simpa [hsv] using this
          have hj_ne : applySubstClause σ.toSubst consumed[j].1 ≠ none := by
            rw [Ne, applySubstClause_eq_none_iff]
            rintro (⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩)
            · have hne : l ≠ (x, false) := fun heq => by rw [heq, hxf] at hct; cases hct
              exact hno_true_ck l (hsub_j l hl hne) hct
            · have hne1 : l₁ ≠ (x, false) := fun heq => by rw [heq, hxf] at h1; cases h1
              have hne2 : l₂ ≠ (x, false) := fun heq => by rw [heq, hxf] at h2; cases h2
              exact hnt_ck ⟨z, (hmem_ck _).2 ⟨l₁, hsub_j l₁ hl₁ hne1, h1⟩,
                (hmem_ck _).2 ⟨l₂, hsub_j l₂ hl₂ hne2, h2⟩⟩
          cases hcj : applySubstClause σ.toSubst consumed[j].1 with
          | none => exact absurd hcj hj_ne
          | some c_j =>
            obtain ⟨idx, hidx_eq, hidx_lt, hidx_sub⟩ := (hmap_spec j hj_k).2 c_j hcj
            have hcj_sub : ∀ l ∈ c_j, l ∈ c_k := by
              intro l hl
              obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hcj).2.2 l).1 hl
              have hne : l₀ ≠ (x, false) := fun heq => by rw [heq, hxf] at hmap; cases hmap
              exact (hmem_ck l).2 ⟨l₀, hsub_j l₀ hl₀ hne, hmap⟩
            refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
              lift_old st.1 _ le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
                (fun c' hc' => by
                  rw [hsc, Option.some.injEq] at hc'; subst hc'
                  exact ⟨idx, hidx_eq, hidx_lt, fun l hl => hcj_sub l (hidx_sub l hl)⟩)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hi_ne : applySubstClause σ.toSubst consumed[i].1 ≠ none := by
            rw [Ne, applySubstClause_eq_none_iff]
            rintro (⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩)
            · have hne : l ≠ (x, true) := fun heq => by rw [heq, hsv] at hct; cases hct
              exact hno_true_ck l (hsub_i l hl hne) hct
            · have hne1 : l₁ ≠ (x, true) := fun heq => by rw [heq, hsv] at h1; cases h1
              have hne2 : l₂ ≠ (x, true) := fun heq => by rw [heq, hsv] at h2; cases h2
              exact hnt_ck ⟨z, (hmem_ck _).2 ⟨l₁, hsub_i l₁ hl₁ hne1, h1⟩,
                (hmem_ck _).2 ⟨l₂, hsub_i l₂ hl₂ hne2, h2⟩⟩
          cases hci : applySubstClause σ.toSubst consumed[i].1 with
          | none => exact absurd hci hi_ne
          | some c_i =>
            obtain ⟨idx, hidx_eq, hidx_lt, hidx_sub⟩ := (hmap_spec i hi_k).2 c_i hci
            have hci_sub : ∀ l ∈ c_i, l ∈ c_k := by
              intro l hl
              obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hci).2.2 l).1 hl
              have hne : l₀ ≠ (x, true) := fun heq => by rw [heq, hsv] at hmap; cases hmap
              exact (hmem_ck l).2 ⟨l₀, hsub_i l₀ hl₀ hne, hmap⟩
            refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
              lift_old st.1 _ le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
                (fun c' hc' => by
                  rw [hsc, Option.some.injEq] at hc'; subst hc'
                  exact ⟨idx, hidx_eq, hidx_lt, fun l hl => hci_sub l (hidx_sub l hl)⟩)⟩
      | lit p =>
        obtain ⟨y, pol⟩ := p
        have hxf : applySubstLit σ.toSubst (x, false) = .lit (y, !pol) := by
          have := applySubstLit_neg σ.toSubst x true
          simpa [hsv] using this
        have hnone_i_imp : applySubstClause σ.toSubst consumed[i].1 = none → (y, !pol) ∈ c_k := by
          intro hni
          rcases applySubstClause_eq_none_iff.1 hni with
            ⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩
          · have hne : l ≠ (x, true) := fun heq => by rw [heq, hsv] at hct; cases hct
            exact absurd hct (hno_true_ck l (hsub_i l hl hne))
          · by_cases heq1 : l₁ = (x, true)
            · rw [heq1, hsv, SubstVal.lit.injEq, Prod.mk.injEq] at h1
              have hne2 : l₂ ≠ (x, true) := fun heq => by
                rw [heq, hsv, h1.1, h1.2] at h2; cases h2
              rw [h1.1, h1.2]
              exact (hmem_ck _).2 ⟨l₂, hsub_i l₂ hl₂ hne2, h2⟩
            · by_cases heq2 : l₂ = (x, true)
              · rw [heq2, hsv, SubstVal.lit.injEq, Prod.mk.injEq] at h2
                rw [h2.1, h2.2]
                exact (hmem_ck _).2 ⟨l₁, hsub_i l₁ hl₁ heq1, h1⟩
              · exact absurd ⟨z, (hmem_ck _).2 ⟨l₁, hsub_i l₁ hl₁ heq1, h1⟩,
                  (hmem_ck _).2 ⟨l₂, hsub_i l₂ hl₂ heq2, h2⟩⟩ hnt_ck
        have hnone_j_imp : applySubstClause σ.toSubst consumed[j].1 = none → (y, pol) ∈ c_k := by
          intro hnj
          rcases applySubstClause_eq_none_iff.1 hnj with
            ⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩
          · have hne : l ≠ (x, false) := fun heq => by rw [heq, hxf] at hct; cases hct
            exact absurd hct (hno_true_ck l (hsub_j l hl hne))
          · by_cases heq1 : l₁ = (x, false)
            · rw [heq1, hxf, SubstVal.lit.injEq, Prod.mk.injEq] at h1
              have hne2 : l₂ ≠ (x, false) := fun heq => by
                rw [heq, hxf, h1.1, h1.2] at h2; cases h2
              have hpol : pol = false := by cases pol <;> simp at h1 ⊢
              rw [h1.1, hpol]
              exact (hmem_ck _).2 ⟨l₂, hsub_j l₂ hl₂ hne2, h2⟩
            · by_cases heq2 : l₂ = (x, false)
              · rw [heq2, hxf, SubstVal.lit.injEq, Prod.mk.injEq] at h2
                have hpol : pol = true := by cases pol <;> simp at h2 ⊢
                rw [h2.1, hpol]
                exact (hmem_ck _).2 ⟨l₁, hsub_j l₁ hl₁ heq1, h1⟩
              · exact absurd ⟨z, (hmem_ck _).2 ⟨l₁, hsub_j l₁ hl₁ heq1, h1⟩,
                  (hmem_ck _).2 ⟨l₂, hsub_j l₂ hl₂ heq2, h2⟩⟩ hnt_ck
        have hcj_of_mem : (y, !pol) ∈ c_k →
            ∃ c_j, applySubstClause σ.toSubst consumed[j].1 = some c_j ∧ ∀ l ∈ c_j, l ∈ c_k := by
          intro hyp
          have hj_ne : applySubstClause σ.toSubst consumed[j].1 ≠ none := by
            rw [Ne, applySubstClause_eq_none_iff]
            rintro (⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩)
            · have hne : l ≠ (x, false) := fun heq => by rw [heq, hxf] at hct; cases hct
              exact hno_true_ck l (hsub_j l hl hne) hct
            · have hm1 : (z, true) ∈ c_k := by
                by_cases heq : l₁ = (x, false)
                · rw [heq, hxf, SubstVal.lit.injEq] at h1; exact h1 ▸ hyp
                · exact (hmem_ck _).2 ⟨l₁, hsub_j l₁ hl₁ heq, h1⟩
              have hm2 : (z, false) ∈ c_k := by
                by_cases heq : l₂ = (x, false)
                · rw [heq, hxf, SubstVal.lit.injEq] at h2; exact h2 ▸ hyp
                · exact (hmem_ck _).2 ⟨l₂, hsub_j l₂ hl₂ heq, h2⟩
              exact hnt_ck ⟨z, hm1, hm2⟩
          cases hcj : applySubstClause σ.toSubst consumed[j].1 with
          | none => exact absurd hcj hj_ne
          | some c_j =>
            refine ⟨c_j, rfl, fun l hl => ?_⟩
            obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hcj).2.2 l).1 hl
            by_cases heq : l₀ = (x, false)
            · rw [heq, hxf, SubstVal.lit.injEq] at hmap; exact hmap ▸ hyp
            · exact (hmem_ck l).2 ⟨l₀, hsub_j l₀ hl₀ heq, hmap⟩
        have hci_of_mem : (y, pol) ∈ c_k →
            ∃ c_i, applySubstClause σ.toSubst consumed[i].1 = some c_i ∧ ∀ l ∈ c_i, l ∈ c_k := by
          intro hyp
          have hi_ne : applySubstClause σ.toSubst consumed[i].1 ≠ none := by
            rw [Ne, applySubstClause_eq_none_iff]
            rintro (⟨l, hl, hct⟩ | ⟨z, ⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩)
            · have hne : l ≠ (x, true) := fun heq => by rw [heq, hsv] at hct; cases hct
              exact hno_true_ck l (hsub_i l hl hne) hct
            · have hm1 : (z, true) ∈ c_k := by
                by_cases heq : l₁ = (x, true)
                · rw [heq, hsv, SubstVal.lit.injEq] at h1; exact h1 ▸ hyp
                · exact (hmem_ck _).2 ⟨l₁, hsub_i l₁ hl₁ heq, h1⟩
              have hm2 : (z, false) ∈ c_k := by
                by_cases heq : l₂ = (x, true)
                · rw [heq, hsv, SubstVal.lit.injEq] at h2; exact h2 ▸ hyp
                · exact (hmem_ck _).2 ⟨l₂, hsub_i l₂ hl₂ heq, h2⟩
              exact hnt_ck ⟨z, hm1, hm2⟩
          cases hci : applySubstClause σ.toSubst consumed[i].1 with
          | none => exact absurd hci hi_ne
          | some c_i =>
            refine ⟨c_i, rfl, fun l hl => ?_⟩
            obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hci).2.2 l).1 hl
            by_cases heq : l₀ = (x, true)
            · rw [heq, hsv, SubstVal.lit.injEq] at hmap; exact hmap ▸ hyp
            · exact (hmem_ck l).2 ⟨l₀, hsub_i l₀ hl₀ heq, hmap⟩
        cases hci : applySubstClause σ.toSubst consumed[i].1 with
        | none =>
          have hmi_n : st.2.getD i none = none := (hmap_spec i hi_k).1 hci
          obtain ⟨c_j, hcj, hcj_sub⟩ := hcj_of_mem (hnone_i_imp hci)
          obtain ⟨j', hj'_eq, hj'_lt, hj'_sub⟩ := (hmap_spec j hj_k).2 c_j hcj
          simp only [substResolveLit, hmi_n, Option.elim_none, hj'_eq]
          refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
            lift_old st.1 (some j') le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
              (fun c' hc' => by
                rw [hsc, Option.some.injEq] at hc'; subst hc'
                exact ⟨j', rfl, hj'_lt, fun l hl => hcj_sub l (hj'_sub l hl)⟩)⟩
        | some c_i =>
          obtain ⟨i', hi'_eq, hi'_lt, hi'_sub⟩ := (hmap_spec i hi_k).2 c_i hci
          cases hcj : applySubstClause σ.toSubst consumed[j].1 with
          | none =>
            have hmj_n : st.2.getD j none = none := (hmap_spec j hj_k).1 hcj
            obtain ⟨c_i', hci', hci'_sub⟩ := hci_of_mem (hnone_j_imp hcj)
            rw [hci, Option.some.injEq] at hci'; subst hci'
            simp only [substResolveLit, hi'_eq, hmj_n, Option.elim_some, Option.elim_none]
            refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
              lift_old st.1 (some i') le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
                (fun c' hc' => by
                  rw [hsc, Option.some.injEq] at hc'; subst hc'
                  exact ⟨i', rfl, hi'_lt, fun l hl => hci'_sub l (hi'_sub l hl)⟩)⟩
          | some c_j =>
            obtain ⟨j', hj'_eq, hj'_lt, hj'_sub⟩ := (hmap_spec j hj_k).2 c_j hcj
            simp only [substResolveLit, hi'_eq, hj'_eq, Option.elim_some,
              getD_eq_getElem_of_lt st.1 _ hi'_lt, getD_eq_getElem_of_lt st.1 _ hj'_lt]
            have hci_minus : ∀ l ∈ c_i, l ≠ (y, pol) → l ∈ c_k := by
              intro l hl hne
              obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hci).2.2 l).1 hl
              have hl₀_ne : l₀ ≠ (x, true) := fun heq =>
                hne (by rw [heq, hsv, SubstVal.lit.injEq] at hmap; exact hmap.symm)
              exact (hmem_ck l).2 ⟨l₀, hsub_i l₀ hl₀ hl₀_ne, hmap⟩
            have hcj_minus : ∀ l ∈ c_j, l ≠ (y, !pol) → l ∈ c_k := by
              intro l hl hne
              obtain ⟨l₀, hl₀, hmap⟩ := ((applySubstClause_eq_some_iff hcj).2.2 l).1 hl
              have hl₀_ne : l₀ ≠ (x, false) := fun heq =>
                hne (by rw [heq, hxf, SubstVal.lit.injEq] at hmap; exact hmap.symm)
              exact (hmem_ck l).2 ⟨l₀, hsub_j l₀ hl₀ hl₀_ne, hmap⟩
            by_cases hmem_i : (y, pol) ∈ st.1[i'].1
            · by_cases hmem_j : (y, !pol) ∈ st.1[j'].1
              · simp only [hmem_i, hmem_j, decide_true, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte]
                have hnot_i : (y, !pol) ∉ st.1[i'].1 := by
                  intro hbad
                  have hnt_i := (hout_cl i' hi'_lt).2.1
                  cases pol
                  · exact hnt_i ⟨y, hbad, hmem_i⟩
                  · exact hnt_i ⟨y, hmem_i, hbad⟩
                have hnot_j : (y, pol) ∉ st.1[j'].1 := by
                  intro hbad
                  have hnt_j := (hout_cl j' hj'_lt).2.1
                  cases pol
                  · exact hnt_j ⟨y, hmem_j, hbad⟩
                  · exact hnt_j ⟨y, hbad, hmem_j⟩
                set r := if pol then resolveClauseRaw st.1[i'].1 st.1[j'].1 y
                  else resolveClauseRaw st.1[j'].1 st.1[i'].1 y
                set jst : RawJust := if pol then some ((i', j'), y) else some ((j', i'), y)
                have hr_nd : r.Nodup := by
                  cases pol <;> simpa [r, resolveClauseRaw] using (dedupClause_spec _).2
                have hr_sub_ck : ∀ l ∈ r, l ∈ c_k := by
                  intro l hl
                  cases pol
                  · simp only [r, Bool.false_eq_true, ↓reduceIte, resolveClauseRaw,
                      (dedupClause_spec _).1, List.mem_append, List.mem_filter,
                      decide_eq_true_eq] at hl
                    rcases hl with ⟨hlj, hne⟩ | ⟨hli, hne⟩
                    · exact hcj_minus l (hj'_sub l hlj) hne
                    · exact hci_minus l (hi'_sub l hli) hne
                  · simp only [r, ↓reduceIte, resolveClauseRaw, (dedupClause_spec _).1,
                      List.mem_append, List.mem_filter, decide_eq_true_eq] at hl
                    rcases hl with ⟨hli, hne⟩ | ⟨hlj, hne⟩
                    · exact hci_minus l (hi'_sub l hli) hne
                    · exact hcj_minus l (hj'_sub l hlj) hne
                have hr_nt : ¬ Clause.IsTautology r := by
                  rintro ⟨z, hz1, hz2⟩
                  exact hnt_ck ⟨z, hr_sub_ck _ hz1, hr_sub_ck _ hz2⟩
                have hr_lits : ∀ l ∈ r, ∃ d ∈ applySubstCNF σ.toSubst φ, l ∈ d := by
                  intro l hl
                  cases pol
                  · simp only [r, Bool.false_eq_true, ↓reduceIte, resolveClauseRaw,
                      (dedupClause_spec _).1, List.mem_append, List.mem_filter,
                      decide_eq_true_eq] at hl
                    rcases hl with ⟨hlj, _⟩ | ⟨hli, _⟩
                    · exact (hout_cl j' hj'_lt).2.2 l hlj
                    · exact (hout_cl i' hi'_lt).2.2 l hli
                  · simp only [r, ↓reduceIte, resolveClauseRaw, (dedupClause_spec _).1,
                      List.mem_append, List.mem_filter, decide_eq_true_eq] at hl
                    rcases hl with ⟨hli, _⟩ | ⟨hlj, _⟩
                    · exact (hout_cl i' hi'_lt).2.2 l hli
                    · exact (hout_cl j' hj'_lt).2.2 l hlj
                have hy_in : ∃ d ∈ applySubstCNF σ.toSubst φ, ∃ b : Bool, (y, b) ∈ d := by
                  obtain ⟨d, hd, hdm⟩ := (hout_cl i' hi'_lt).2.2 (y, pol) hmem_i
                  exact ⟨d, hd, pol, hdm⟩
                have hstep_ok : match jst with
                    | none => ∃ d ∈ applySubstCNF σ.toSubst φ, Clause.SetEq d r
                    | some ((a, b), v) => ∃ (ha : a < st.1.length) (hb : b < st.1.length),
                        IsResolvent st.1[a].1 st.1[b].1 r v ∧
                        ∃ d ∈ applySubstCNF σ.toSubst φ, ∃ b' : Bool, (v, b') ∈ d := by
                  cases pol
                  · exact ⟨hj'_lt, hi'_lt,
                      isResolvent_resolveClauseRaw hmem_j hnot_j hmem_i hnot_i, hy_in⟩
                  · exact ⟨hi'_lt, hj'_lt,
                      isResolvent_resolveClauseRaw hmem_i hnot_i hmem_j hnot_j, hy_in⟩
                obtain ⟨hder', hge', hlen', ⟨hidx_lt, hidx_se⟩, hpres, hout_cl', hout_j'⟩ :=
                  appendOrFindStep_spec hder hr_nd hr_nt hr_lits hstep_ok hout_cl hout_j
                refine ⟨hder', by simp; omega, by simp [hmap_len, k], hout_cl', hout_j',
                  lift_old _ _ hge' hpres (fun h => by simp [hsc] at h)
                    (fun c' hc' => by
                      rw [hsc, Option.some.injEq] at hc'; subst hc'
                      exact ⟨_, rfl, hidx_lt, fun l hl => hr_sub_ck l ((hidx_se l).1 hl)⟩)⟩
              · simp only [hmem_i, hmem_j, decide_true, decide_false, Bool.not_true,
                  Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
                  lift_old st.1 (some j') le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
                    (fun c' hc' => by
                      rw [hsc, Option.some.injEq] at hc'; subst hc'
                      exact ⟨j', rfl, hj'_lt, fun l hl =>
                        hcj_minus l (hj'_sub l hl) fun heq => hmem_j (heq ▸ hl)⟩)⟩
            · simp only [hmem_i, decide_false, Bool.not_false, ↓reduceIte]
              refine ⟨hder, by simp; omega, by simp [hmap_len, k], hout_cl, hout_j,
                lift_old st.1 (some i') le_rfl (fun _ _ _ => rfl) (fun h => by simp [hsc] at h)
                  (fun c' hc' => by
                    rw [hsc, Option.some.injEq] at hc'; subst hc'
                    exact ⟨i', rfl, hi'_lt, fun l hl =>
                      hci_minus l (hi'_sub l hl) fun heq => hmem_i (heq ▸ hl)⟩)⟩

/-- Correctness of `substResRaw`: if `checkResCert (φ, raw) = true`, then `substResRaw φ raw σ` is
a valid resolution refutation certificate for `applySubstCNF σ.toSubst φ`. -/
theorem checkResCert_substResRaw {φ : CNF ℕ} {raw : List RawStep} (σ : FiniteSubst)
    (hchk : checkResCert (φ, raw) = true) :
    checkResCert (applySubstCNF σ.toSubst φ, substResRaw φ raw σ) = true := by
  have href : IsResRefutation φ (raw.map toResStep) := checkResCert_eq_true_iff.1 hchk
  have htrace : ∀ i ≤ raw.length,
      SubstInv φ σ (raw.take i) ((raw.take i).foldl (substStep σ) ([], [])) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨⟨fun k hk => by simp at hk, fun a b ha => by simp at ha⟩, by simp, by simp,
        fun k hk => by simp at hk, fun k hk => by simp at hk, fun k hk => by simp at hk⟩
    | succ j ih =>
      have hj : j < raw.length := by omega
      have hpref : raw.take j ++ [raw[j]] <+: raw := by
        rw [← List.take_succ_eq_append_getElem hj]
        exact List.take_prefix (j + 1) raw
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact substInv_preserve href hpref (ih hj.le)
  have hfinal := htrace raw.length le_rfl
  rw [List.take_length] at hfinal
  change SubstInv φ σ raw (substResFold σ raw) at hfinal
  obtain ⟨hder, -, hmap_len, -, -, hmap_spec⟩ := hfinal
  have hpos : 0 < raw.length := by simpa using href.2.1
  have hlast_lt : raw.length - 1 < raw.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_nil : raw[raw.length - 1].1 = [] := by
    have := href.2.2
    simpa [List.getElem_map, toResStep_clause] using this
  have hlast_sub : applySubstClause σ.toSubst raw[raw.length - 1].1 = some [] := by
    rw [hlast_nil, applySubstClause_nil]
  obtain ⟨idx, hidx_eq, hidx_lt, hidx_nil⟩ := (hmap_spec (raw.length - 1) hlast_lt).2 [] hlast_sub
  have hidx_clause_nil : (substResFold σ raw).1[idx].1 = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hidx_nil l hl
  have hget_last : (((substResFold σ raw).2.getD (raw.length - 1) none).getD 0) = idx := by
    rw [hidx_eq]; rfl
  simp only [substResRaw, hchk, ↓reduceIte, hget_last]
  rw [checkResCert_eq_true_iff]
  set out := (substResFold σ raw).1
  set out' := out.take (idx + 1)
  have hlen' : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hget' : ∀ p (hp : p < out'.length), out'[p] = out[p]'(by omega) :=
    fun p _ => List.getElem_take
  refine ⟨⟨?_, ?_⟩, by simp [hlen'], ?_⟩
  · intro m hm
    have hm' : m < out'.length := by simpa using hm
    have hm_out : m < out.length := by omega
    have hval := (hder.1 m (by simpa using hm_out)).2
    refine ⟨hm, ?_⟩
    simp only [List.getElem_map, hget' m hm'] at hval ⊢
    cases hj : (toResStep out[m]).just with
    | init => simpa [hj] using hval
    | resolve a b y =>
      rw [hj] at hval
      obtain ⟨ha, hb, hres⟩ := hval
      refine ⟨ha, hb, ?_⟩
      have ha' : a < out'.length := ha.trans hm'
      have hb' : b < out'.length := hb.trans hm'
      simpa [List.getElem_map, hget' a ha', hget' b hb'] using hres
  · intro a b ha hb hse
    have ha' : a < out'.length := by simpa using ha
    have hb' : b < out'.length := by simpa using hb
    apply hder.2 a b (by simp; omega) (by simp; omega)
    simpa [List.getElem_map, hget' a ha', hget' b hb'] using hse
  · have hlt' : (out'.map toResStep).length - 1 < out'.length := by simp [hlen']
    simp only [List.getElem_map, toResStep_clause, List.length_map, hlen', Nat.add_sub_cancel]
    rw [hget' idx (by omega)]
    exact hidx_clause_nil

/-! ### Polynomial-time computability of substitutions and `substResRaw` -/

private theorem computableInPolyTime_substValConst :
    ComputableInPolyTime (SubstVal.const (V := ℕ)) encBool encSubstVal := by
  have h : ComputableInPolyTime (fun b : Bool => (false, (0, b)))
      encBool (encPair encBool (encPair encNat encBool)) :=
    (const false).prod ((const 0).prod id')
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_substValLit :
    ComputableInPolyTime (SubstVal.lit (V := ℕ)) (encPair encNat encBool) encSubstVal := by
  have h : ComputableInPolyTime (fun l : Literal ℕ => (true, l))
      (encPair encNat encBool) (encPair encBool (encPair encNat encBool)) :=
    (const true).prod id'
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_substValToRaw :
    ComputableInPolyTime substValToRaw encSubstVal (encPair encBool (encPair encNat encBool)) :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_substValElim {α γ : Type}
    {encA : α ↪ List Bool} {encC : γ ↪ List Bool}
    {v : α → SubstVal ℕ} {fLit : α → Literal ℕ → γ} {fConst : α → Bool → γ}
    (hv : ComputableInPolyTime v encA encSubstVal)
    (hLit : ComputableInPolyTime (fun p : α × Literal ℕ => fLit p.1 p.2)
      (encPair encA (encPair encNat encBool)) encC)
    (hConst : ComputableInPolyTime (fun p : α × Bool => fConst p.1 p.2)
      (encPair encA encBool) encC) :
    ComputableInPolyTime (fun a => match v a with | .lit l => fLit a l | .const b => fConst a b)
      encA encC := by
  have hraw := computableInPolyTime_substValToRaw.comp hv
  have hcond := hraw.fst'
  have hbr1 := hLit.comp (id'.prod hraw.snd')
  have hbr2 := hConst.comp (id'.prod hraw.snd'.snd')
  exact (hcond.ite' hbr1 hbr2).of_enc_eq fun a => by
    cases h : v a <;> simp [h]

private theorem computableInPolyTime_substValNeg :
    ComputableInPolyTime (SubstVal.neg (V := ℕ)) encSubstVal encSubstVal := by
  have h := computableInPolyTime_substValElim (v := id)
    (fLit := fun (_ : SubstVal ℕ) (l : Literal ℕ) => SubstVal.lit (l.1, !l.2))
    (fConst := fun (_ : SubstVal ℕ) (b : Bool) => SubstVal.const (!b))
    id'
    ((computableInPolyTime_substValLit.comp
      ((snd encSubstVal (encPair encNat encBool)).fst'.prod
        (bool_not.comp (snd encSubstVal (encPair encNat encBool)).snd'))).of_enc_eq fun _ => rfl)
    ((computableInPolyTime_substValConst.comp
      (bool_not.comp (snd encSubstVal encBool))).of_enc_eq fun _ => rfl)
  exact h.of_enc_eq fun a => by cases a <;> rfl

private theorem computableInPolyTime_applySubstLit :
    ComputableInPolyTime (fun p : FiniteSubst × Literal ℕ => applySubstLit p.1.toSubst p.2)
      (encPair encFiniteSubst (encPair encNat encBool)) encSubstVal := by
  let encP := encPair encFiniteSubst (encPair encNat encBool)
  have hp := id' (encIn := encP)
  have hfind : ComputableInPolyTime
      (fun p : FiniteSubst × Literal ℕ => p.1.find? fun q => q.1 == p.2.1)
      encP (encOption (encPair encNat encSubstVal)) :=
    findWithInput hp.fst'
      (beq (snd encP (encPair encNat encSubstVal)).fst'
        (fst encP (encPair encNat encSubstVal)).snd'.fst')
  have hmap : ComputableInPolyTime
      (fun p : FiniteSubst × Literal ℕ => (p.1.find? fun q => q.1 == p.2.1).map Prod.snd)
      encP (encOption encSubstVal) :=
    optionMapWithInput hfind
      ((snd encP (encPair encNat encSubstVal)).snd'.of_enc_eq fun _ => rfl)
  have hbody : ComputableInPolyTime
      (fun q : (FiniteSubst × Literal ℕ) × SubstVal ℕ => if q.1.2.2 then q.2 else q.2.neg)
      (encPair encP encSubstVal) encSubstVal :=
    (fst encP encSubstVal).snd'.snd'.ite' (snd encP encSubstVal)
      ((computableInPolyTime_substValNeg.comp (snd encP encSubstVal)).of_enc_eq fun _ => rfl)
  have helim := optionElimWithInput (body := fun p v => if p.2.2 then v else v.neg)
    hmap (computableInPolyTime_substValLit.comp hp.snd') hbody
  exact helim.of_enc_eq fun p => congrArg encSubstVal (applySubstLit_toSubst p.1 p.2)

private theorem computableInPolyTime_isTautologyBool :
    ComputableInPolyTime (isTautologyBool (V := ℕ)) encClauseNat encBool := by
  have h : ComputableInPolyTime (fun c : Clause ℕ => c.any fun l => decide ((l.1, !l.2) ∈ c))
      encClauseNat encBool := by
    refine anyWithInput id' ?_
    exact decide_mem (fst encClauseNat (encPair encNat encBool))
      ((snd encClauseNat (encPair encNat encBool)).fst'.prod
        (bool_not.comp (snd encClauseNat (encPair encNat encBool)).snd'))
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_applySubstClause :
    ComputableInPolyTime (fun p : FiniteSubst × Clause ℕ => applySubstClause p.1.toSubst p.2)
      (encPair encFiniteSubst encClauseNat) (encOption encClauseNat) := by
  let encP := encPair encFiniteSubst encClauseNat
  have hp := id' (encIn := encP)
  have hmapped : ComputableInPolyTime
      (fun p : FiniteSubst × Clause ℕ => p.2.map (applySubstLit p.1.toSubst))
      encP (encList encSubstVal) :=
    mapWithInput hp.snd'
      ((computableInPolyTime_applySubstLit.comp
        ((fst encP (encPair encNat encBool)).fst'.prod
          (snd encP (encPair encNat encBool)))).of_enc_eq fun _ => rfl)
  have hlit_one : ComputableInPolyTime
      (fun q : (FiniteSubst × Clause ℕ) × SubstVal ℕ => substValToLits q.2)
      (encPair encP encSubstVal) encClauseNat :=
    (computableInPolyTime_substValElim (snd encP encSubstVal)
      (cons' (snd _ _) (const (encOut := encClauseNat) []))
      (const (encOut := encClauseNat) [])).of_enc_eq fun q => by
        cases q.2 <;> rfl
  have hlits : ComputableInPolyTime
      (fun p : FiniteSubst × Clause ℕ =>
        (p.2.map (applySubstLit p.1.toSubst)).flatMap substValToLits)
      encP encClauseNat :=
    flatMapWithInput hmapped hlit_one
  have hany : ComputableInPolyTime
      (fun p : FiniteSubst × Clause ℕ =>
        (p.2.map (applySubstLit p.1.toSubst)).any (· == .const true))
      encP encBool :=
    anyWithInput hmapped (beq (snd encP encSubstVal) (const (encOut := encSubstVal) (.const true)))
  have hcond := bool_or' hany (computableInPolyTime_isTautologyBool.comp hlits)
  exact (hcond.ite' (const none) ((optionSome encClauseNat).comp hlits)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_applySubstCNF :
    ComputableInPolyTime (fun p : FiniteSubst × CNF ℕ => applySubstCNF p.1.toSubst p.2)
      (encPair encFiniteSubst encCNF) encCNF := by
  let encP := encPair encFiniteSubst encCNF
  have hp := id' (encIn := encP)
  have hbody : ComputableInPolyTime
      (fun q : (FiniteSubst × CNF ℕ) × Clause ℕ =>
        (applySubstClause q.1.1.toSubst q.2).elim ([] : CNF ℕ) fun c' => [c'])
      (encPair encP encClauseNat) encCNF :=
    optionElimWithInput
      ((computableInPolyTime_applySubstClause.comp
        ((fst encP encClauseNat).fst'.prod (snd encP encClauseNat))).of_enc_eq fun _ => rfl)
      (const (encOut := encCNF) [])
      (cons' (snd _ _) (const (encOut := encCNF) []))
  exact (flatMapWithInput hp.snd' hbody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_dedupClause :
    ComputableInPolyTime dedupClause encClauseNat encClauseNat := by
  unfold dedupClause
  have hstep : ComputableInPolyTime
      (fun p : Clause ℕ × Literal ℕ => if decide (p.2 ∈ p.1) then p.1 else p.1 ++ [p.2])
      (encPair encClauseNat (encPair encNat encBool)) encClauseNat :=
    (decide_mem (fst _ _) (snd _ _)).ite' (fst _ _)
      (listAppend' (fst _ _) (cons' (snd _ _) (const (encOut := encClauseNat) [])))
  have hstep' : ComputableInPolyTime
      (fun p : (Bool × Clause ℕ) × Literal ℕ =>
        if decide (p.2 ∈ p.1.2) then p.1.2 else p.1.2 ++ [p.2])
      (encPair (encPair encBool encClauseNat) (encPair encNat encBool)) encClauseNat :=
    (hstep.comp ((fst (encPair encBool encClauseNat) _).snd'.prod (snd _ _))).of_enc_eq fun _ => rfl
  refine foldlWith_of_bounded_growth (par := fun _ => false)
    (step := fun (_ : Bool) (acc : Clause ℕ) (l : Literal ℕ) =>
      if decide (l ∈ acc) then acc else acc ++ [l])
    (const false) id' (const []) hstep'
    (growth := fun c => 2 * (encClauseNat c).length + 1)
    ((PolyBounded.const 2).mul .self |>.add (.const 1)) ?_
  intro c acc l hl
  split_ifs
  · omega
  · have hl_le : (encPair encNat encBool l).length ≤ (encClauseNat c).length := by
      have hsum := sum_length_le_length_encList (encPair encNat encBool) c
      have hmem : (encPair encNat encBool l).length ≤
          (c.map fun x => (encPair encNat encBool x).length).sum := by
        have : ∀ {ls : List ℕ} {a : ℕ}, a ∈ ls → a ≤ ls.sum := by
          intro ls a ha
          induction ls with
          | nil => cases ha
          | cons x xs ih =>
            rcases List.mem_cons.1 ha with rfl | hxs
            · simp only [List.sum_cons]; omega
            · have := ih hxs; simp only [List.sum_cons]; omega
        exact this (List.mem_map.2 ⟨l, hl, rfl⟩)
      exact hmem.trans hsum
    change (encList (encPair encNat encBool) (acc ++ [l])).length ≤
      (encList (encPair encNat encBool) acc).length + (2 * (encClauseNat c).length + 1)
    simp only [encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_frame]
    omega

private theorem computableInPolyTime_resolveClauseRaw :
    ComputableInPolyTime
      (fun p : (Clause ℕ × Clause ℕ) × ℕ => resolveClauseRaw p.1.1 p.1.2 p.2)
      (encPair (encPair encClauseNat encClauseNat) encNat) encClauseNat := by
  let encP := encPair (encPair encClauseNat encClauseNat) encNat
  have hp := id' (encIn := encP)
  have hf1 : ComputableInPolyTime
      (fun p : (Clause ℕ × Clause ℕ) × ℕ => p.1.1.filter fun l => decide (l ≠ (p.2, true)))
      encP encClauseNat :=
    filterWithInput hp.fst'.fst'
      (decide_not (decide_eq' (snd encP (encPair encNat encBool))
        ((fst encP (encPair encNat encBool)).snd'.prod (const true))))
  have hf2 : ComputableInPolyTime
      (fun p : (Clause ℕ × Clause ℕ) × ℕ => p.1.2.filter fun l => decide (l ≠ (p.2, false)))
      encP encClauseNat :=
    filterWithInput hp.fst'.snd'
      (decide_not (decide_eq' (snd encP (encPair encNat encBool))
        ((fst encP (encPair encNat encBool)).snd'.prod (const false))))
  exact (computableInPolyTime_dedupClause.comp (listAppend' hf1 hf2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_appendOrFindStep :
    ComputableInPolyTime
      (fun p : (List RawStep × Clause ℕ) × RawJust => appendOrFindStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRawStep) encClauseNat) encRawJust)
      (encPair (encList encRawStep) encUnary) := by
  let encP := encPair (encPair (encList encRawStep) encClauseNat) encRawJust
  have hp := id' (encIn := encP)
  have hzip := (zipIdx encRawStep).comp hp.fst'.fst'
  have htest : ComputableInPolyTime
      (fun q : ((List RawStep × Clause ℕ) × RawJust) × (RawStep × ℕ) =>
        clauseSetEqBool q.2.1.1 q.1.1.2)
      (encPair encP (encPair encRawStep encUnary)) encBool :=
    (computableInPolyTime_clauseSetEqBool.comp
      ((snd encP (encPair encRawStep encUnary)).fst'.fst'.prod
        (fst encP (encPair encRawStep encUnary)).fst'.snd')).of_enc_eq fun _ => rfl
  have hfind := findWithInput
    (test := fun (p : (List RawStep × Clause ℕ) × RawJust) (sk : RawStep × ℕ) =>
      clauseSetEqBool sk.1.1 p.1.2) hzip htest
  have hnone := (listAppend' hp.fst'.fst'
    (cons' (hp.fst'.snd'.prod hp.snd') (const (encOut := encList encRawStep) []))).prod
    ((length_list encRawStep).comp hp.fst'.fst')
  have hsome : ComputableInPolyTime
      (fun q : ((List RawStep × Clause ℕ) × RawJust) × (RawStep × ℕ) => (q.1.1.1, q.2.2))
      (encPair encP (encPair encRawStep encUnary)) (encPair (encList encRawStep) encUnary) :=
    (fst encP (encPair encRawStep encUnary)).fst'.fst'.prod
      (snd encP (encPair encRawStep encUnary)).snd'
  exact (optionElimWithInput hfind hnone hsome).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_substResolveLit :
    ComputableInPolyTime
      (fun p : ((List RawStep × Option ℕ) × Option ℕ) × Literal ℕ =>
        substResolveLit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encRawStep) (encOption encUnary))
        (encOption encUnary)) (encPair encNat encBool))
      (encPair (encList encRawStep) (encOption encUnary)) := by
  let encP := encPair (encPair (encPair (encList encRawStep) (encOption encUnary))
    (encOption encUnary)) (encPair encNat encBool)
  let encOut := encPair (encList encRawStep) (encOption encUnary)
  have hp := id' (encIn := encP)
  have hnone_i : ComputableInPolyTime
      (fun p : ((List RawStep × Option ℕ) × Option ℕ) × Literal ℕ => (p.1.1.1, p.1.2))
      encP encOut :=
    hp.fst'.fst'.fst'.prod hp.fst'.snd'
  refine (optionElimWithInput hp.fst'.fst'.snd' hnone_i ?_).of_enc_eq fun _ => rfl
  let encQ := encPair encP encUnary
  have hq := id' (encIn := encQ)
  have hnone_j : ComputableInPolyTime
      (fun q : (((List RawStep × Option ℕ) × Option ℕ) × Literal ℕ) × ℕ =>
        (q.1.1.1.1, some q.2)) encQ encOut :=
    hq.fst'.fst'.fst'.fst'.prod ((optionSome encUnary).comp hq.snd')
  refine (optionElimWithInput hq.fst'.fst'.snd' hnone_j ?_).of_enc_eq fun _ => rfl
  let encR := encPair encQ encUnary
  have hr := id' (encIn := encR)
  have hout := hr.fst'.fst'.fst'.fst'.fst'
  have hi' := hr.fst'.snd'
  have hj' := hr.snd'
  have hy := hr.fst'.fst'.snd'.fst'
  have hpol := hr.fst'.fst'.snd'.snd'
  have hci := (listGetDWithInput hout hi' ([], none)).fst'
  have hcj := (listGetDWithInput hout hj' ([], none)).fst'
  have hcond1 := bool_not.comp (decide_mem hci (hy.prod hpol))
  have hcond2 := bool_not.comp (decide_mem hcj (hy.prod (bool_not.comp hpol)))
  have hret_i := hout.prod ((optionSome encUnary).comp hi')
  have hret_j := hout.prod ((optionSome encUnary).comp hj')
  have hr_cl := hpol.ite'
    (computableInPolyTime_resolveClauseRaw.comp ((hci.prod hcj).prod hy))
    (computableInPolyTime_resolveClauseRaw.comp ((hcj.prod hci).prod hy))
  have hjst := hpol.ite'
    ((optionSome _).comp ((hi'.prod hj').prod hy))
    ((optionSome _).comp ((hj'.prod hi').prod hy))
  have hres := computableInPolyTime_appendOrFindStep.comp ((hout.prod hr_cl).prod hjst)
  have hret_res := hres.fst'.prod ((optionSome encUnary).comp hres.snd')
  exact (hcond1.ite' hret_i (hcond2.ite' hret_j hret_res)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_substStepActive :
    ComputableInPolyTime
      (fun p : ((FiniteSubst × (List RawStep × List (Option ℕ))) × Clause ℕ) × RawJust =>
        substStepActive p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encFiniteSubst
        (encPair (encList encRawStep) (encList (encOption encUnary)))) encClauseNat) encRawJust)
      (encPair (encList encRawStep) (encList (encOption encUnary))) := by
  let encSt := encPair (encList encRawStep) (encList (encOption encUnary))
  let encP := encPair (encPair (encPair encFiniteSubst encSt) encClauseNat) encRawJust
  have hp := id' (encIn := encP)
  have hσ := hp.fst'.fst'.fst'
  have hout := hp.fst'.fst'.snd'.fst'
  have hmap := hp.fst'.fst'.snd'.snd'
  have hck := hp.fst'.snd'
  have hinit_br : ComputableInPolyTime
      (fun p : ((FiniteSubst × (List RawStep × List (Option ℕ))) × Clause ℕ) × RawJust =>
        let res := appendOrFindStep p.1.1.2.1 (dedupClause p.1.2) none
        (res.1, p.1.1.2.2 ++ [some res.2])) encP encSt := by
    have hres := computableInPolyTime_appendOrFindStep.comp
      ((hout.prod (computableInPolyTime_dedupClause.comp hck)).prod (const none))
    exact (hres.fst'.prod (listAppend' hmap
      (cons' ((optionSome encUnary).comp hres.snd')
        (const (encOut := encList (encOption encUnary)) [])))).of_enc_eq fun _ => rfl
  refine (optionElimWithInput hp.snd' hinit_br ?_).of_enc_eq fun _ => rfl
  let encQ := encPair encP (encPair (encPair encUnary encUnary) encNat)
  have hq := id' (encIn := encQ)
  have hσq := hσ.comp hq.fst'
  have houtq := hout.comp hq.fst'
  have hmapq := hmap.comp hq.fst'
  have hmiq := listGetDWithInput hmapq hq.snd'.fst'.fst' none
  have hmjq := listGetDWithInput hmapq hq.snd'.fst'.snd' none
  have hsvq : ComputableInPolyTime
      (fun q : (((FiniteSubst × (List RawStep × List (Option ℕ))) × Clause ℕ) × RawJust) ×
          ((ℕ × ℕ) × ℕ) => applySubstLit q.1.1.1.1.toSubst (q.2.2, true))
      encQ encSubstVal :=
    (computableInPolyTime_applySubstLit.comp (hσq.prod (hq.snd'.snd'.prod (const true)))).of_enc_eq
      fun _ => rfl
  have hlit_br : ComputableInPolyTime
      (fun r : ((((FiniteSubst × (List RawStep × List (Option ℕ))) × Clause ℕ) × RawJust) ×
          ((ℕ × ℕ) × ℕ)) × Literal ℕ =>
        let res := substResolveLit r.1.1.1.1.2.1 (r.1.1.1.1.2.2.getD r.1.2.1.1 none)
          (r.1.1.1.1.2.2.getD r.1.2.1.2 none) r.2
        (res.1, r.1.1.1.1.2.2 ++ [res.2]))
      (encPair encQ (encPair encNat encBool)) encSt := by
    let encR := encPair encQ (encPair encNat encBool)
    have hr := id' (encIn := encR)
    have hres := computableInPolyTime_substResolveLit.comp
      ((((houtq.comp hr.fst').prod (hmiq.comp hr.fst')).prod (hmjq.comp hr.fst')).prod hr.snd')
    exact (hres.fst'.prod (listAppend' (hmapq.comp hr.fst')
      (cons' hres.snd' (const (encOut := encList (encOption encUnary)) [])))).of_enc_eq fun _ => rfl
  have hconst_br : ComputableInPolyTime
      (fun r : ((((FiniteSubst × (List RawStep × List (Option ℕ))) × Clause ℕ) × RawJust) ×
          ((ℕ × ℕ) × ℕ)) × Bool =>
        (r.1.1.1.1.2.1, r.1.1.1.1.2.2 ++
          [if r.2 then r.1.1.1.1.2.2.getD r.1.2.1.2 none else r.1.1.1.1.2.2.getD r.1.2.1.1 none]))
      (encPair encQ encBool) encSt := by
    let encR := encPair encQ encBool
    have hr := id' (encIn := encR)
    have hchoice := hr.snd'.ite' (hmjq.comp hr.fst') (hmiq.comp hr.fst')
    exact ((houtq.comp hr.fst').prod (listAppend' (hmapq.comp hr.fst')
      (cons' hchoice (const (encOut := encList (encOption encUnary)) [])))).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_substValElim hsvq hlit_br hconst_br).of_enc_eq fun q => by
    dsimp only
    cases applySubstLit q.1.1.1.1.toSubst (q.2.2, true) <;> rfl

private theorem computableInPolyTime_substStep :
    ComputableInPolyTime
      (fun p : (FiniteSubst × (List RawStep × List (Option ℕ))) × RawStep =>
        substStep p.1.1 p.1.2 p.2)
      (encPair (encPair encFiniteSubst
        (encPair (encList encRawStep) (encList (encOption encUnary)))) encRawStep)
      (encPair (encList encRawStep) (encList (encOption encUnary))) := by
  let encSt := encPair (encList encRawStep) (encList (encOption encUnary))
  let encP := encPair (encPair encFiniteSubst encSt) encRawStep
  have hp := id' (encIn := encP)
  have hnone := hp.fst'.snd'.fst'.prod
    (listAppend' hp.fst'.snd'.snd' (const (encOut := encList (encOption encUnary)) [none]))
  have hsome : ComputableInPolyTime
      (fun q : ((FiniteSubst × (List RawStep × List (Option ℕ))) × RawStep) × Clause ℕ =>
        substStepActive q.1.1.1 q.1.1.2 q.2 q.1.2.2)
      (encPair encP encClauseNat) encSt :=
    (computableInPolyTime_substStepActive.comp
      (((fst encP encClauseNat).fst'.prod (snd encP encClauseNat)).prod
        (fst encP encClauseNat).snd'.snd')).of_enc_eq fun _ => rfl
  exact (optionElimWithInput
    (computableInPolyTime_applySubstClause.comp (hp.fst'.fst'.prod hp.snd'.fst'))
    hnone hsome).of_enc_eq fun _ => rfl

private theorem length_encList_le_mul_cl {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hM a List.mem_cons_self
    have ht := ih fun b hb => hM b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul t.length]
    omega

private theorem substInv_enc_length_le {φ : CNF ℕ} {raw consumed : List RawStep}
    {σ : FiniteSubst} {st : List RawStep × List (Option ℕ)} {M : ℕ}
    (hpref : consumed <+: raw) (hinv : SubstInv φ σ consumed st)
    (hM1 : 1 ≤ M) (hphi'_le : (encCNF (applySubstCNF σ.toSubst φ)).length ≤ M)
    (hraw_len_le : raw.length ≤ M) :
    (encPair (encList encRawStep) (encList (encOption encUnary)) st).length ≤ 400 * M ^ 3 := by
  obtain ⟨-, hout_le, hmap_len, hout_cl, hout_j, hmap_spec⟩ := hinv
  set φ' := applySubstCNF σ.toSubst φ
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have hM_sq_cb : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hcons_le : consumed.length ≤ M := hpref.length_le.trans hraw_len_le
  have hlit_enc_phi' : ∀ l : Literal ℕ, (∃ c ∈ φ', l ∈ c) →
      (encPair encNat encBool l).length ≤ (encCNF φ').length := by
    rintro l ⟨c, hc, hl⟩
    have h1 : (encPair encNat encBool l).length ≤ (encClauseNat c).length := by
      have hsum := sum_length_le_length_encList (encPair encNat encBool) c
      have hmem : (encPair encNat encBool l).length ≤
          (c.map fun x => (encPair encNat encBool x).length).sum := by
        have : ∀ {ls : List ℕ} {a : ℕ}, a ∈ ls → a ≤ ls.sum := by
          intro ls a ha
          induction ls with
          | nil => cases ha
          | cons x xs ih =>
            rcases List.mem_cons.1 ha with rfl | hxs
            · simp only [List.sum_cons]; omega
            · have := ih hxs; simp only [List.sum_cons]; omega
        exact this (List.mem_map.2 ⟨l, hl, rfl⟩)
      exact hmem.trans hsum
    have h2 : (encClauseNat c).length ≤ (encCNF φ').length := by
      have hsum := sum_length_le_length_encList encClauseNat φ'
      have hmem : (encClauseNat c).length ≤ (φ'.map fun d => (encClauseNat d).length).sum := by
        have : ∀ {ls : List ℕ} {a : ℕ}, a ∈ ls → a ≤ ls.sum := by
          intro ls a ha
          induction ls with
          | nil => cases ha
          | cons x xs ih =>
            rcases List.mem_cons.1 ha with rfl | hxs
            · simp only [List.sum_cons]; omega
            · have := ih hxs; simp only [List.sum_cons]; omega
        exact this (List.mem_map.2 ⟨c, hc, rfl⟩)
      exact hmem.trans hsum
    exact h1.trans h2
  have hstep_b : ∀ s ∈ st.1, (encRawStep s).length ≤ 60 * M ^ 2 := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hs
    obtain ⟨hnd_k, -, hlits_k⟩ := hout_cl k hk
    have hcl_len : st.1[k].1.length ≤ M := by
      classical
      have hsub : st.1[k].1.toFinset ⊆ φ'.flatten.toFinset := by
        intro l hl
        obtain ⟨c, hc, hlc⟩ := hlits_k l (List.mem_toFinset.1 hl)
        exact List.mem_toFinset.2 (List.mem_flatten.2 ⟨c, hc, hlc⟩)
      have hcard : st.1[k].1.length ≤ φ'.flatten.length := by
        rw [← List.toFinset_card_of_nodup hnd_k]
        exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      have hflat_le : φ'.flatten.length ≤ (encCNF φ').length := by
        have h1 : φ'.flatten.length = (φ'.map List.length).sum := List.length_flatten
        have h2 : (φ'.map List.length).sum ≤ (φ'.map fun c => (encClauseNat c).length).sum := by
          clear h1
          induction φ' with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons]
            have hc_len : c.length ≤ (encClauseNat c).length :=
              length_le_length_encList (encPair encNat encBool) c
            omega
        exact (h1.le.trans h2).trans (sum_length_le_length_encList encClauseNat φ')
      omega
    have hcl_enc : (encClauseNat st.1[k].1).length ≤ 3 * M ^ 2 := by
      have h1 := length_encList_le_mul_cl (encPair encNat encBool) st.1[k].1 M
        fun l hl => (hlit_enc_phi' l (hlits_k l hl)).trans hphi'_le
      have h2 : 2 * M + 1 ≤ 3 * M := by omega
      calc (encClauseNat st.1[k].1).length ≤ st.1[k].1.length * (2 * M + 1) := h1
        _ ≤ M * (3 * M) := Nat.mul_le_mul hcl_len h2
        _ = 3 * M ^ 2 := by ring
    have hj_enc : (encRawJust st.1[k].2).length ≤ 11 * M ^ 2 := by
      have hj_k := hout_j k hk
      cases hjk : st.1[k].2 with
      | none => simp
      | some t =>
        obtain ⟨⟨a, b⟩, y⟩ := t
        rw [hjk] at hj_k
        obtain ⟨ha, hb, c, hc, pol, hmem_y⟩ := hj_k
        have hy_enc : (encNat y).length ≤ M := by
          have h1 := (hlit_enc_phi' (y, pol) ⟨c, hc, hmem_y⟩).trans hphi'_le
          simp only [length_encPair] at h1
          omega
        simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
          List.length_replicate]
        have hlin : 2 * (2 * a + 1 + b) + 1 + (encNat y).length + 1 ≤ 11 * M := by omega
        exact hlin.trans (Nat.mul_le_mul_left 11 hM_le_sq)
    simp only [length_encPair]
    omega
  have hout_enc : (encList encRawStep st.1).length ≤ 121 * M ^ 3 := by
    have h1 := length_encList_le_mul_cl encRawStep st.1 (60 * M ^ 2) hstep_b
    have h2 : 2 * (60 * M ^ 2) + 1 ≤ 121 * M ^ 2 := by omega
    calc (encList encRawStep st.1).length ≤ st.1.length * (2 * (60 * M ^ 2) + 1) := h1
      _ ≤ M * (121 * M ^ 2) := Nat.mul_le_mul (hout_le.trans hcons_le) h2
      _ = 121 * M ^ 3 := by ring
  have hmap_elem : ∀ o ∈ st.2, (encOption encUnary o).length ≤ M + 1 := by
    intro o ho
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ho
    have hm_c : m < consumed.length := by omega
    have hgm : st.2[m] = st.2.getD m none := (getD_eq_getElem_of_lt st.2 none hm).symm
    rw [hgm]
    cases hsc_m : applySubstClause σ.toSubst consumed[m].1 with
    | none =>
      have hn := (hmap_spec m hm_c).1 hsc_m
      rw [hn]
      simp
    | some c_m =>
      obtain ⟨idx, hidx_eq, hidx_lt, -⟩ := (hmap_spec m hm_c).2 c_m hsc_m
      simp only [hidx_eq, encOption_some, List.length_cons, encUnary_apply,
        List.length_replicate]
      omega
  have hmap_enc : (encList (encOption encUnary) st.2).length ≤ 5 * M ^ 2 := by
    have h1 := length_encList_le_mul_cl (encOption encUnary) st.2 (M + 1) hmap_elem
    have h2 : 2 * (M + 1) + 1 ≤ 5 * M := by omega
    calc (encList (encOption encUnary) st.2).length ≤ st.2.length * (2 * (M + 1) + 1) := h1
      _ ≤ M * (5 * M) := Nat.mul_le_mul (hmap_len.le.trans hcons_le) h2
      _ = 5 * M ^ 2 := by ring
  simp only [length_encPair]
  omega

/-- Guarded substitution fold that skips invalid certificates. -/
private def substResFoldChecked (p : ResCert × FiniteSubst) :
    List RawStep × List (Option ℕ) :=
  (if checkResCert p.1 then p.1.2 else []).foldl (substStep p.2) ([], [])

private theorem computableInPolyTime_substResFoldChecked :
    ComputableInPolyTime substResFoldChecked
      (encPair encResCert encFiniteSubst)
      (encPair (encList encRawStep) (encList (encOption encUnary))) := by
  let encIn := encPair encResCert encFiniteSubst
  let encSt := encPair (encList encRawStep) (encList (encOption encUnary))
  have hp := id' (encIn := encIn)
  have hchk := computableInPolyTime_checkResCert.comp hp.fst'
  have hlist : ComputableInPolyTime
      (fun p : ResCert × FiniteSubst => if checkResCert p.1 then p.1.2 else [])
      encIn (encList encRawStep) :=
    (hchk.ite' hp.fst'.snd' (const [])).of_enc_eq fun _ => rfl
  have hphi' : ComputableInPolyTime
      (fun p : ResCert × FiniteSubst => applySubstCNF p.2.toSubst p.1.1) encIn encCNF :=
    (computableInPolyTime_applySubstCNF.comp (hp.snd'.prod hp.fst'.fst')).of_enc_eq fun _ => rfl
  obtain ⟨c_f, d_f, hf_len⟩ := hphi'.polyBounded_length.exists_le
  let B : ResCert × FiniteSubst → ℕ := fun p =>
    400 * (c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1) ^ 3
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    have h1 : PolyBounded (fun p => (encIn p).length)
        (fun p => c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1) :=
      (((PolyBounded.const c_f).mul ((PolyBounded.self.add (.const 1)).pow d_f)).add
        PolyBounded.self).add (.const 1)
    exact (PolyBounded.const 400).mul (h1.pow 3)
  let inv : ResCert × FiniteSubst → List RawStep → List RawStep × List (Option ℕ) → Prop :=
    fun p consumed st =>
      (checkResCert p.1 = true → SubstInv p.1.1 p.2 consumed st) ∧
      (checkResCert p.1 = false → st = ([], []))
  have hbase : ∀ p, inv p [] ([], []) := fun _ =>
    ⟨fun _ => ⟨⟨fun k hk => by simp at hk, fun a b ha => by simp at ha⟩, by simp, by simp,
      fun k hk => by simp at hk, fun k hk => by simp at hk, fun k hk => by simp at hk⟩,
      fun _ => rfl⟩
  have hpres : ∀ p consumed st s,
      consumed ++ [s] <+: (if checkResCert p.1 then p.1.2 else []) →
      inv p consumed st → inv p (consumed ++ [s]) (substStep p.2 st s) := by
    intro p consumed st s hpref hinv
    refine ⟨fun hchk_t => ?_, fun hchk_f => ?_⟩
    · simp only [hchk_t, ↓reduceIte] at hpref
      exact substInv_preserve (checkResCert_eq_true_iff.1 hchk_t) hpref (hinv.1 hchk_t)
    · simp only [hchk_f, Bool.false_eq_true, ↓reduceIte] at hpref
      have hnil := List.prefix_nil.1 hpref
      simp at hnil
  have hbound : ∀ p consumed st,
      consumed <+: (if checkResCert p.1 then p.1.2 else []) →
      inv p consumed st → (encSt st).length ≤ B p := by
    intro p consumed st hpref hinv
    by_cases hchk_t : checkResCert p.1 = true
    · simp only [hchk_t, ↓reduceIte] at hpref
      have hphi'_le : (encCNF (applySubstCNF p.2.toSubst p.1.1)).length ≤
          c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1 := by
        have := hf_len p; omega
      have hraw_len_le : p.1.2.length ≤
          c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1 := by
        have h1 : p.1.2.length ≤ (encList encRawStep p.1.2).length :=
          length_le_length_encList encRawStep p.1.2
        have h2 : (encList encRawStep p.1.2).length ≤ (encResCert p.1).length := by
          simp only [length_encPair]; omega
        have h3 : (encResCert p.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      exact substInv_enc_length_le hpref (hinv.1 hchk_t) (by omega) hphi'_le hraw_len_le
    · have hchk_f : checkResCert p.1 = false := Bool.eq_false_iff.2 hchk_t
      rw [hinv.2 hchk_f]
      have hM1 : 1 ≤ c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1 := by omega
      have hcb : 1 ≤ (c_f * ((encIn p).length + 1) ^ d_f + (encIn p).length + 1) ^ 3 :=
        Nat.one_le_pow _ _ hM1
      simp only [encSt, length_encPair, encList_nil, List.length_nil, B]
      omega
  have hspec := foldlWith_spec (encIn := encIn) (encA := encRawStep) (encB := encSt)
    (encP := encFiniteSubst)
    (par := fun p => p.2) (list := fun p => if checkResCert p.1 then p.1.2 else [])
    (init := fun _ => ([], [])) (step := substStep)
    hp.snd' hlist (const ([], [])) computableInPolyTime_substStep
    inv hbase hpres hB hbound
  exact hspec.1.of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `substResRaw`. -/
theorem computableInPolyTime_substResRaw :
    ComputableInPolyTime (fun p : ResCert × FiniteSubst => substResRaw p.1.1 p.1.2 p.2)
      (encPair encResCert encFiniteSubst) (encList encRawStep) := by
  let encIn := encPair encResCert encFiniteSubst
  have hp := id' (encIn := encIn)
  have hchk := computableInPolyTime_checkResCert.comp hp.fst'
  have hfold := computableInPolyTime_substResFoldChecked
  have hlastIdx : ComputableInPolyTime
      (fun p : ResCert × FiniteSubst =>
        ((substResFoldChecked p).2.getD (p.1.2.length - 1) none).getD 0)
      encIn encUnary :=
    optionGetDWithInput
      (listGetDWithInput hfold.snd'
        (unary_sub' ((length_list encRawStep).comp hp.fst'.snd') (const 1)) none)
      (const 0)
  have htake := listTakeWithInput hfold.fst' (unary_add' hlastIdx (const 1))
  exact (hchk.ite' htake (const [([], none)])).of_enc_eq fun p => by
    rcases p with ⟨⟨φ, raw⟩, σ⟩
    congr 1
    unfold substResRaw substResFold substResFoldChecked
    dsimp only [Function.comp_def]
    by_cases h : checkResCert (φ, raw) = true
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- **General resolution is p-closed under substitutions** (Section 4.1). -/
theorem pClosedUnderSubstitutions_resolution :
    PClosedUnderSubstitutions resolutionProofSystem := by
  refine ⟨substResProof, ?_, ?_⟩
  · unfold substResProof
    obtain ⟨_, _, hD⟩ := resCertDecoder.computable
    have hdec : ComputableInPolyTime resCertDecoder.decode encBits encResCert :=
      hD.computableInPolyTime
    have hp := id' (encIn := encPair encBits encFiniteSubst)
    have hcert := hdec.comp hp.fst'
    have hchk := computableInPolyTime_checkResCert.comp hcert
    have hphi' := computableInPolyTime_applySubstCNF.comp (hp.snd'.prod hcert.fst')
    have hraw' := computableInPolyTime_substResRaw.comp (hcert.prod hp.snd')
    have henc : ComputableInPolyTime encResCert encResCert encBits := of_eq fun _ => rfl
    exact (hchk.ite' (henc.comp (hphi'.prod hraw'))
      (const (encResCert ([[]], [([], none)])))).of_enc_eq fun _ => rfl
  · intro π σ
    rw [resolutionProofSystem_apply, resolutionProofSystem_apply]
    unfold substResProof
    dsimp only
    rcases hdec : resCertDecoder.decode π with ⟨φ, raw⟩
    by_cases hchk : checkResCert (φ, raw) = true
    · simp only [hchk, ↓reduceIte]
      rw [resCertDecoder.decode_enc]
      have hchk' := checkResCert_substResRaw σ hchk
      simp only [hchk', ↓reduceIte]
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      rw [resCertDecoder.decode_enc]
      have hchk_nil : checkResCert ([[]], [([], none)]) = true := by decide
      have hsub_nil : applySubstCNF σ.toSubst [[]] = [[]] := applySubstCNF_singleton_nil _
      simp only [hchk_nil, ↓reduceIte, hsub_nil]

/-! ### Polynomial-time computability of `bussYolcuFiniteSubst` -/

/-- Polynomial-time computability of `bussYolcuFiniteSubst`. -/
theorem computableInPolyTime_bussYolcuFiniteSubst :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bussYolcuFiniteSubst p.1 p.2)
      (encPair encCNF encUnary) encFiniteSubst := by
  have hp := id' (encIn := encPair encCNF encUnary)
  have hdvars : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars)
      (encPair encCNF encUnary) (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hp.fst'
  have hinner : ComputableInPolyTime
      (fun r : (CNF ℕ × ℕ) × ℕ =>
        (List.range (r.1.2 - 1)).map fun j =>
          (levelVar r.1.1 r.1.2 r.2 (j + 1), SubstVal.lit (r.2, true)))
      (encPair (encPair encCNF encUnary) encNat) encFiniteSubst := by
    have hr := id' (encIn := encPair (encPair encCNF encUnary) encNat)
    refine mapWithInput (range.comp (unary_sub' hr.fst'.snd' (const 1))) ?_
    have hs := id' (encIn := encPair (encPair (encPair encCNF encUnary) encNat) encUnary)
    have hv := computableInPolyTime_levelVar.comp (hs.fst'.prod (unary_add' hs.snd' (const 1)))
    have hlit := computableInPolyTime_substValLit.comp (hs.fst'.snd'.prod (const true))
    exact (hv.prod hlit).of_enc_eq fun _ => rfl
  exact (flatMapWithInput hdvars hinner).of_enc_eq fun _ => rfl

end Papers.arxiv_2402_15871
