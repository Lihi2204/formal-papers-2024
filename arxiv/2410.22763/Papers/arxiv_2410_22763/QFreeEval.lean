module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.Encoding
import Mathlib.Data.List.GetD

/-!
# Bitmask Evaluator for Quantifier-Free Epistemic Skill Logics

Formalizes the polynomial-time model checking theorems of Section 3.2 of Xiaolong Liang and
Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing and Forgetting* (`arXiv:2410.22763`,
EPTCS 409, 2024):

* Lemma `lem:mc-el` (`example.tex:627`): model checking for the basic language `L` is in `P`.
* Lemma `thm:complexity` (`example.tex:651`): model checking for every group-knowledge sublanguage
  `L_X` (`X ⊆ {C, D, E, F}`) is in `P`.
* Theorem (`example.tex:733`): model checking for every quantifier-free dynamic sublanguage `L_X`
  (`X ⊆ {C, D, E, F, +, -, =, ≡}`) is in `P`.

All three theorems are established uniformly via a two-pass polynomial-time bitmask evaluator
`valQFree` over the prefix token stream of `FinFormula` (top-down capability-state propagation
followed by bottom-up truth-vector evaluation with `|W|`-step transitive closure for `C_G`).

## Main definitions

* `Papers.arxiv_2410_22763.qfreeOps`: the maximal quantifier-free operator set
  `{C, D, E, F, +, -, =, ≡}`.
* `Papers.arxiv_2410_22763.valQFree`: the polynomial-time decision procedure for quantifier-free
  model checking.

## Main results

* `Papers.arxiv_2410_22763.valQFree_eq_true_iff`: semantic correctness of `valQFree`.
-/

public section

namespace Papers.arxiv_2410_22763

open FinFormula

/-- All eight quantifier-free operators `{C, D, E, F, +, -, =, ≡}`. -/
@[expose]
def qfreeOps : Finset Op :=
  {.C, .D, .E, .F, .add, .sub, .assign, .learn}

/-- Boolean token-tag predicate for `InSublanguage ops`. -/
@[expose]
def qfreeTagOk (ops : Finset Op) (tag : Fin 15) : Bool :=
  match tag.val with
  | 4 => decide (Op.C ∈ ops)
  | 5 => decide (Op.D ∈ ops)
  | 6 => decide (Op.E ∈ ops)
  | 7 => decide (Op.F ∈ ops)
  | 8 => decide (Op.add ∈ ops)
  | 9 => decide (Op.sub ∈ ops)
  | 10 => decide (Op.assign ∈ ops)
  | 11 => decide (Op.learn ∈ ops)
  | 12 => decide (Op.boxplus ∈ ops)
  | 13 => decide (Op.boxminus ∈ ops)
  | 14 => decide (Op.box ∈ ops)
  | _ => true

theorem inSublanguage_iff_qfreeTagOk (ops : Finset Op) (φ : FinFormula) :
    φ.toFormula.InSublanguage ops ↔
      φ.tokens.all (fun t => qfreeTagOk ops t.1) = true := by
  induction φ with
  | atom _ | neg _ | know _ _ =>
    simp_all [qfreeTagOk]
  | imp φ ψ ih₁ ih₂ =>
    simp_all [Formula.inSublanguage_imp, qfreeTagOk]
  | common _ _ ih => simp_all [Formula.inSublanguage_common, qfreeTagOk]
  | distrib _ _ ih => simp_all [Formula.inSublanguage_distrib, qfreeTagOk]
  | everybody _ _ ih => simp_all [Formula.inSublanguage_everybody, qfreeTagOk]
  | field _ _ ih => simp_all [Formula.inSublanguage_field, qfreeTagOk]
  | upskill _ _ _ ih => simp_all [Formula.inSublanguage_upskill, qfreeTagOk]
  | downskill _ _ _ ih => simp_all [Formula.inSublanguage_downskill, qfreeTagOk]
  | reskill _ _ _ ih => simp_all [Formula.inSublanguage_reskill, qfreeTagOk]
  | learn _ _ _ ih => simp_all [Formula.inSublanguage_learn, qfreeTagOk]
  | boxplus _ _ ih => simp_all [Formula.inSublanguage_boxplus, qfreeTagOk]
  | boxminus _ _ ih => simp_all [Formula.inSublanguage_boxminus, qfreeTagOk]
  | box _ _ ih => simp_all [Formula.inSublanguage_box, qfreeTagOk]

/-! ### Bitmask representation of capabilities, edges, and valuations -/

/-- Agents appearing in a token. -/
@[expose]
def tokenAgents (t : FinToken) : List ℕ :=
  match t.1.val with
  | 3 | 12 | 13 | 14 => [t.2.1]
  | 4 | 5 | 6 | 7 => t.2.1 :: t.2.2.2
  | 8 | 9 | 10 => [t.2.2.1]
  | 11 => [t.2.1, t.2.2.1]
  | _ => []

/-- Skills appearing in a token (update modalities `+`, `-`, `=`). -/
@[expose]
def tokenSkills (t : FinToken) : List ℕ :=
  match t.1.val with
  | 8 | 9 | 10 => t.2.1 :: t.2.2.2
  | _ => []

/-- Pool of all agents relevant to `(M, φ)`. -/
@[expose]
def agentPool (M : FinModel) (φ : FinFormula) : List ℕ :=
  M.caps.map Prod.fst ++ φ.tokens.flatMap tokenAgents

/-- Pool of all skills relevant to `(M, φ)`. -/
@[expose]
def skillPool (M : FinModel) (φ : FinFormula) : List ℕ :=
  M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills

/-- Initial flat bitmask of length `|A₀| * |S₀|` for `M.caps`. -/
@[expose]
def initCapBits (A₀ S₀ : List ℕ) (M : FinModel) : List Bool :=
  (List.range (A₀.length * S₀.length)).map fun pos =>
    let a := A₀.getD (pos / S₀.length) 0
    let s := S₀.getD (pos % S₀.length) 0
    M.caps.any fun p => p.1 == a && p.2.contains s

/-- Lookup bit `(a, k)` in a flat capability bitmask `c`. -/
@[expose]
def getCapBit (A₀ S₀ : List ℕ) (c : List Bool) (a k : ℕ) : Bool :=
  if decide (a ∈ A₀) then c.getD (A₀.idxOf a * S₀.length + k) false else false

/-- Apply a capability-update token `t` to flat bitmask `c`. -/
@[expose]
def stepCapBits (A₀ S₀ : List ℕ) (c : List Bool) (t : FinToken) : List Bool :=
  let tag := t.1.val
  if tag == 8 || tag == 9 || tag == 10 || tag == 11 then
    let target := t.2.2.1
    let src := t.2.1
    let S := t.2.1 :: t.2.2.2
    (List.range (A₀.length * S₀.length)).map fun pos =>
      let i := pos / S₀.length
      let k := pos % S₀.length
      if A₀.getD i 0 == target then
        if tag == 8 then c.getD pos false || S.contains (S₀.getD k 0)
        else if tag == 9 then c.getD pos false && !(S.contains (S₀.getD k 0))
        else if tag == 10 then S.contains (S₀.getD k 0)
        else getCapBit A₀ S₀ c src k
      else c.getD pos false
  else c

/-- Test whether skill `s` is in `E(w, u)` of `M`. -/
@[expose]
def edgeContains (M : FinModel) (w u s : ℕ) : Bool :=
  M.edges.any fun t =>
    ((t.1 == w && t.2.1 == u) || (t.1 == u && t.2.1 == w)) && t.2.2.contains s

/-- Test `C(a) ⊆ E(w, u)` using flat capability bitmask `c`. -/
@[expose]
def capSubEdge (M : FinModel) (A₀ S₀ : List ℕ) (c : List Bool) (a w u : ℕ) : Bool :=
  (List.range S₀.length).all fun k =>
    !(getCapBit A₀ S₀ c a k) || edgeContains M w u (S₀.getD k 0)

/-- Test `(⋂_{a ∈ G} C(a)) ⊆ E(w, u)` using flat capability bitmask `c`. -/
@[expose]
def fieldSubEdge (M : FinModel) (A₀ S₀ : List ℕ) (c : List Bool)
    (G : List ℕ) (w u : ℕ) : Bool :=
  (List.range S₀.length).all fun k =>
    !(G.all fun a => getCapBit A₀ S₀ c a k) || edgeContains M w u (S₀.getD k 0)

/-- One Boolean-matrix transitive-closure step on an `n × n` flat adjacency matrix. -/
@[expose]
def tcStep (n : ℕ) (adj reach : List Bool) : List Bool :=
  (List.range (n * n)).map fun pos =>
    let w := pos / n
    let u := pos % n
    reach.getD pos false ||
      (List.range n).any fun v => reach.getD (w * n + v) false && adj.getD (v * n + u) false

/-- Transitive closure of an `n × n` flat Boolean adjacency matrix (`n` iterations). -/
@[expose]
def transClosure (n : ℕ) (adj : List Bool) : List Bool :=
  (List.range n).foldl (fun r _ => tcStep n adj r) adj

/-! ### Two-pass polynomial-time evaluator -/

/-- Pass 1 (top-down): compute the capability bitmask for every token in `φ.tokens`. -/
@[expose]
def pass1Step (A₀ S₀ : List ℕ) (st : List (List Bool) × List (List Bool))
    (t : FinToken) : List (List Bool) × List (List Bool) :=
  let c := st.1.headD []
  let rest := st.1.tail
  let out' := c :: st.2
  let tag := t.1.val
  if tag == 0 then (rest, out')
  else if tag == 2 then (c :: c :: rest, out')
  else if tag == 8 || tag == 9 || tag == 10 || tag == 11 then (stepCapBits A₀ S₀ c t :: rest, out')
  else (c :: rest, out')

/-- Pass 1 driver returning `capsAt : List (List Bool)` aligned 1:1 with `φ.tokens`. -/
@[expose]
def computeCapsAt (M : FinModel) (φ : FinFormula) : List (List Bool) :=
  let A₀ := agentPool M φ
  let S₀ := skillPool M φ
  (φ.tokens.foldl (pass1Step A₀ S₀) ([initCapBits A₀ S₀ M], [])).2.reverse

/-- Pass 2 (bottom-up): evaluate one `(token, capBits)` pair against the truth-vector stack. -/
@[expose]
def pass2Step (M : FinModel) (A₀ S₀ : List ℕ) (valStk : List (List Bool))
    (tc : FinToken × List Bool) : List (List Bool) :=
  let n := M.numWorlds + 1
  let t := tc.1
  let c := tc.2
  let tag := t.1.val
  if tag == 0 then
    let vec := (List.range n).map fun w =>
      M.vals.any fun p => p.1 == w && p.2.contains t.2.1
    vec :: valStk
  else if tag == 1 then
    (valStk.headD []).map (!·) :: valStk.tail
  else if tag == 2 then
    let v1 := valStk.headD []
    let v2 := valStk.tail.headD []
    let vec := (List.range n).map fun w => !(v1.getD w false) || v2.getD w false
    vec :: valStk.tail.tail
  else if tag == 3 then
    let v := valStk.headD []
    let vec := (List.range n).map fun w =>
      (List.range n).all fun u => !(capSubEdge M A₀ S₀ c t.2.1 w u) || v.getD u false
    vec :: valStk.tail
  else if tag == 4 then
    let v := valStk.headD []
    let G := t.2.1 :: t.2.2.2
    let adj := (List.range (n * n)).map fun pos =>
      G.any fun a => capSubEdge M A₀ S₀ c a (pos / n) (pos % n)
    let reach := transClosure n adj
    let vec := (List.range n).map fun w =>
      (List.range n).all fun u => !(reach.getD (w * n + u) false) || v.getD u false
    vec :: valStk.tail
  else if tag == 5 then
    let v := valStk.headD []
    let G := t.2.1 :: t.2.2.2
    let vec := (List.range n).map fun w =>
      (List.range n).all fun u => !(G.all fun a => capSubEdge M A₀ S₀ c a w u) || v.getD u false
    vec :: valStk.tail
  else if tag == 6 then
    let v := valStk.headD []
    let G := t.2.1 :: t.2.2.2
    let vec := (List.range n).map fun w =>
      (List.range n).all fun u => !(G.any fun a => capSubEdge M A₀ S₀ c a w u) || v.getD u false
    vec :: valStk.tail
  else if tag == 7 then
    let v := valStk.headD []
    let G := t.2.1 :: t.2.2.2
    let vec := (List.range n).map fun w =>
      (List.range n).all fun u => !(fieldSubEdge M A₀ S₀ c G w u) || v.getD u false
    vec :: valStk.tail
  else
    valStk

/-- Polynomial-time decision procedure for quantifier-free model checking in `L_{ops}`
(`ops ⊆ qfreeOps`). -/
@[expose]
def valQFree (ops : Finset Op) (x : ModelCheckingInstance) : Bool :=
  let M := x.model
  let φ := x.formula
  if decide (x.world < M.numWorlds + 1) && φ.tokens.all (fun t => qfreeTagOk ops t.1) then
    let A₀ := agentPool M φ
    let S₀ := skillPool M φ
    let capsAt := computeCapsAt M φ
    let valStk := (φ.tokens.zip capsAt).reverse.foldl (pass2Step M A₀ S₀) []
    (valStk.headD []).getD x.world false
  else false

theorem mem_qfreeOps_iff (o : Op) :
    o ∈ qfreeOps ↔ o = .C ∨ o = .D ∨ o = .E ∨ o = .F ∨
      o = .add ∨ o = .sub ∨ o = .assign ∨ o = .learn := by
  simp [qfreeOps]

theorem tokenAgents_eq_match (t : FinToken) :
    tokenAgents t = match t.1.val with
      | 3 | 12 | 13 | 14 => [t.2.1]
      | 4 | 5 | 6 | 7 => t.2.1 :: t.2.2.2
      | 8 | 9 | 10 => [t.2.2.1]
      | 11 => [t.2.1, t.2.2.1]
      | _ => [] := rfl

theorem tokenSkills_eq_match (t : FinToken) :
    tokenSkills t = match t.1.val with
      | 8 | 9 | 10 => t.2.1 :: t.2.2.2
      | _ => [] := rfl

theorem agentPool_eq_append (M : FinModel) (φ : FinFormula) :
    agentPool M φ = M.caps.map Prod.fst ++ φ.tokens.flatMap tokenAgents := rfl

theorem skillPool_eq_append (M : FinModel) (φ : FinFormula) :
    skillPool M φ = M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills := rfl

theorem initCapBits_eq_map (A₀ S₀ : List ℕ) (M : FinModel) :
    initCapBits A₀ S₀ M =
      (List.range (A₀.length * S₀.length)).map fun pos =>
        let a := A₀.getD (pos / S₀.length) 0
        let s := S₀.getD (pos % S₀.length) 0
        M.caps.any fun p => p.1 == a && p.2.contains s := rfl

theorem getCapBit_eq_ite (A₀ S₀ : List ℕ) (c : List Bool) (a k : ℕ) :
    getCapBit A₀ S₀ c a k =
      if decide (a ∈ A₀) then c.getD (A₀.idxOf a * S₀.length + k) false else false := rfl

theorem stepCapBits_eq_ite (A₀ S₀ : List ℕ) (c : List Bool) (t : FinToken) :
    stepCapBits A₀ S₀ c t =
      let tag := t.1.val
      if tag == 8 || tag == 9 || tag == 10 || tag == 11 then
        let target := t.2.2.1
        let src := t.2.1
        let S := t.2.1 :: t.2.2.2
        (List.range (A₀.length * S₀.length)).map fun pos =>
          let i := pos / S₀.length
          let k := pos % S₀.length
          if A₀.getD i 0 == target then
            if tag == 8 then c.getD pos false || S.contains (S₀.getD k 0)
            else if tag == 9 then c.getD pos false && !(S.contains (S₀.getD k 0))
            else if tag == 10 then S.contains (S₀.getD k 0)
            else getCapBit A₀ S₀ c src k
          else c.getD pos false
      else c := rfl

theorem edgeContains_eq_any (M : FinModel) (w u s : ℕ) :
    edgeContains M w u s = M.edges.any fun t =>
      ((t.1 == w && t.2.1 == u) || (t.1 == u && t.2.1 == w)) && t.2.2.contains s := rfl

theorem capSubEdge_eq_all (M : FinModel) (A₀ S₀ : List ℕ) (c : List Bool) (a w u : ℕ) :
    capSubEdge M A₀ S₀ c a w u =
      (List.range S₀.length).all fun k =>
        !(getCapBit A₀ S₀ c a k) || edgeContains M w u (S₀.getD k 0) := rfl

theorem fieldSubEdge_eq_all (M : FinModel) (A₀ S₀ : List ℕ) (c : List Bool)
    (G : List ℕ) (w u : ℕ) :
    fieldSubEdge M A₀ S₀ c G w u =
      (List.range S₀.length).all fun k =>
        !(G.all fun a => getCapBit A₀ S₀ c a k) || edgeContains M w u (S₀.getD k 0) := rfl

theorem tcStep_eq_map (n : ℕ) (adj reach : List Bool) :
    tcStep n adj reach =
      (List.range (n * n)).map fun pos =>
        let w := pos / n
        let u := pos % n
        reach.getD pos false ||
          (List.range n).any fun v => reach.getD (w * n + v) false && adj.getD (v * n + u) false :=
  rfl

theorem pass1Step_eq_ite (A₀ S₀ : List ℕ) (st : List (List Bool) × List (List Bool))
    (t : FinToken) :
    pass1Step A₀ S₀ st t =
      let c := st.1.headD []
      let rest := st.1.tail
      let out' := c :: st.2
      let tag := t.1.val
      if tag == 0 then (rest, out')
      else if tag == 2 then (c :: c :: rest, out')
      else if tag == 8 || tag == 9 || tag == 10 || tag == 11 then
        (stepCapBits A₀ S₀ c t :: rest, out')
      else (c :: rest, out') := rfl

theorem computeCapsAt_eq_foldl (M : FinModel) (φ : FinFormula) :
    computeCapsAt M φ =
      let A₀ := agentPool M φ
      let S₀ := skillPool M φ
      (φ.tokens.foldl (pass1Step A₀ S₀) ([initCapBits A₀ S₀ M], [])).2.reverse := rfl

theorem pass2Step_eq_ite (M : FinModel) (A₀ S₀ : List ℕ) (valStk : List (List Bool))
    (tc : FinToken × List Bool) :
    pass2Step M A₀ S₀ valStk tc =
      let n := M.numWorlds + 1
      let t := tc.1
      let c := tc.2
      let tag := t.1.val
      if tag == 0 then
        let vec := (List.range n).map fun w =>
          M.vals.any fun p => p.1 == w && p.2.contains t.2.1
        vec :: valStk
      else if tag == 1 then
        (valStk.headD []).map (!·) :: valStk.tail
      else if tag == 2 then
        let v1 := valStk.headD []
        let v2 := valStk.tail.headD []
        let vec := (List.range n).map fun w => !(v1.getD w false) || v2.getD w false
        vec :: valStk.tail.tail
      else if tag == 3 then
        let v := valStk.headD []
        let vec := (List.range n).map fun w =>
          (List.range n).all fun u => !(capSubEdge M A₀ S₀ c t.2.1 w u) || v.getD u false
        vec :: valStk.tail
      else if tag == 4 then
        let v := valStk.headD []
        let G := t.2.1 :: t.2.2.2
        let adj := (List.range (n * n)).map fun pos =>
          G.any fun a => capSubEdge M A₀ S₀ c a (pos / n) (pos % n)
        let reach := transClosure n adj
        let vec := (List.range n).map fun w =>
          (List.range n).all fun u => !(reach.getD (w * n + u) false) || v.getD u false
        vec :: valStk.tail
      else if tag == 5 then
        let v := valStk.headD []
        let G := t.2.1 :: t.2.2.2
        let vec := (List.range n).map fun w =>
          (List.range n).all fun u => !(G.all fun a => capSubEdge M A₀ S₀ c a w u) || v.getD u false
        vec :: valStk.tail
      else if tag == 6 then
        let v := valStk.headD []
        let G := t.2.1 :: t.2.2.2
        let vec := (List.range n).map fun w =>
          (List.range n).all fun u => !(G.any fun a => capSubEdge M A₀ S₀ c a w u) || v.getD u false
        vec :: valStk.tail
      else if tag == 7 then
        let v := valStk.headD []
        let G := t.2.1 :: t.2.2.2
        let vec := (List.range n).map fun w =>
          (List.range n).all fun u => !(fieldSubEdge M A₀ S₀ c G w u) || v.getD u false
        vec :: valStk.tail
      else
        valStk := rfl

theorem valQFree_eq_ite (ops : Finset Op) (x : ModelCheckingInstance) :
    valQFree ops x =
      let M := x.model
      let φ := x.formula
      if decide (x.world < M.numWorlds + 1) && φ.tokens.all (fun t => qfreeTagOk ops t.1) then
        let A₀ := agentPool M φ
        let S₀ := skillPool M φ
        let capsAt := computeCapsAt M φ
        let valStk := (φ.tokens.zip capsAt).reverse.foldl (pass2Step M A₀ S₀) []
        (valStk.headD []).getD x.world false
      else false := rfl

/-! ### Correctness of the bitmask evaluator -/

/-- Agreement predicate between a flat capability bitmask `c` and a semantic capability
function `C`. -/
private def CapAgrees (A₀ S₀ : List ℕ) (c : List Bool) (C : ℕ → Set ℕ) : Prop :=
  c.length = A₀.length * S₀.length ∧
  (∀ a, C a ⊆ {s | s ∈ S₀}) ∧
  (∀ i (hi : i < A₀.length) k (hk : k < S₀.length),
    c.getD (i * S₀.length + k) false = true ↔ S₀[k] ∈ C A₀[i])

private theorem getCapBit_eq_true_iff {A₀ S₀ : List ℕ} {c : List Bool} {C : ℕ → Set ℕ}
    (hC : CapAgrees A₀ S₀ c C) {a : ℕ} (ha : a ∈ A₀) {k : ℕ} (hk : k < S₀.length) :
    getCapBit A₀ S₀ c a k = true ↔ S₀[k] ∈ C a := by
  simp only [getCapBit, ha, decide_true, ↓reduceIte]
  have hi : A₀.idxOf a < A₀.length := List.idxOf_lt_length_of_mem ha
  have := hC.2.2 (A₀.idxOf a) hi k hk
  rwa [List.getElem_idxOf] at this

private theorem capAgrees_initCapBits (M : FinModel) (φ : FinFormula) :
    CapAgrees (agentPool M φ) (skillPool M φ) (initCapBits (agentPool M φ) (skillPool M φ) M)
      M.toModel.cap := by
  set A₀ := agentPool M φ
  set S₀ := skillPool M φ
  refine ⟨by simp [initCapBits], ?_, ?_⟩
  · intro a s hs
    simp only [FinModel.toModel_cap_eq, Set.mem_ofPred_eq] at hs
    obtain ⟨p, hp, _, hsp⟩ := hs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hsp⟩)
  · intro i hi k hk
    have hpos : i * S₀.length + k < A₀.length * S₀.length := by
      have : (i + 1) * S₀.length ≤ A₀.length * S₀.length :=
        Nat.mul_le_mul_right _ hi
      have hmul : (i + 1) * S₀.length = i * S₀.length + S₀.length := by ring
      omega
    have hdiv : (i * S₀.length + k) / S₀.length = i := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
    have hmod : (i * S₀.length + k) % S₀.length = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [initCapBits, List.getD_eq_getElem, List.length_map, List.length_range, hpos,
      List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.contains_eq_mem, decide_eq_true_eq, FinModel.toModel_cap_eq, Set.mem_ofPred_eq]

theorem edgeContains_iff (M : FinModel) (w u : Fin (M.numWorlds + 1)) (s : ℕ) :
    edgeContains M w.val u.val s = true ↔ s ∈ M.toModel.edge w u := by
  simp only [edgeContains, FinModel.toModel_edge_eq, Set.mem_ofPred_eq, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]

private theorem capSubEdge_iff {M : FinModel} {A₀ S₀ : List ℕ} {c : List Bool} {C : ℕ → Set ℕ}
    (hC : CapAgrees A₀ S₀ c C) {a : ℕ} (ha : a ∈ A₀) (w u : Fin (M.numWorlds + 1)) :
    capSubEdge M A₀ S₀ c a w.val u.val = true ↔ C a ⊆ M.toModel.edge w u := by
  simp only [capSubEdge, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hs
    have hsS : s ∈ S₀ := hC.2.1 a hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsS
    have hbit : getCapBit A₀ S₀ c a k = true := (getCapBit_eq_true_iff hC ha hk).2 hs
    rcases h k hk with hfalse | hedge
    · rw [hbit] at hfalse; exact Bool.noConfusion hfalse
    · rw [List.getD_eq_getElem _ _ hk] at hedge
      exact (edgeContains_iff M w u _).1 hedge
  · intro hsub k hk
    by_cases hbit : getCapBit A₀ S₀ c a k = true
    · right
      rw [List.getD_eq_getElem _ _ hk, edgeContains_iff]
      exact hsub ((getCapBit_eq_true_iff hC ha hk).1 hbit)
    · left; cases hb : getCapBit A₀ S₀ c a k <;> simp_all

private theorem fieldSubEdge_iff {M : FinModel} {A₀ S₀ : List ℕ} {c : List Bool} {C : ℕ → Set ℕ}
    (hC : CapAgrees A₀ S₀ c C) {G : ℕ × List ℕ} (hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀)
    (w u : Fin (M.numWorlds + 1)) :
    fieldSubEdge M A₀ S₀ c (G.1 :: G.2) w.val u.val = true ↔
      (⋂ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a) ⊆ M.toModel.edge w u := by
  simp only [fieldSubEdge, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hs
    simp only [Set.mem_iInter, Finset.mem_insert, List.mem_toFinset] at hs
    have hsS : s ∈ S₀ := hC.2.1 G.1 (hs G.1 (Or.inl rfl))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsS
    have hall : (G.1 :: G.2).all (fun a => getCapBit A₀ S₀ c a k) = true := by
      rw [List.all_eq_true]
      intro a ha
      refine (getCapBit_eq_true_iff hC (hG a ha) hk).2 (hs a ?_)
      simpa [List.mem_cons] using ha
    rcases h k hk with hf | he
    · rw [hall] at hf; exact Bool.noConfusion hf
    · rw [List.getD_eq_getElem _ _ hk] at he
      exact (edgeContains_iff M w u _).1 he
  · intro hsub k hk
    by_cases hall : (G.1 :: G.2).all (fun a => getCapBit A₀ S₀ c a k) = true
    · right
      rw [List.getD_eq_getElem _ _ hk, edgeContains_iff]
      refine hsub ?_
      simp only [Set.mem_iInter, Finset.mem_insert, List.mem_toFinset]
      intro a ha
      have ha' : a ∈ G.1 :: G.2 := by simpa [List.mem_cons] using ha
      exact (getCapBit_eq_true_iff hC (hG a ha') hk).1 (List.all_eq_true.1 hall a ha')
    · left; cases hb : (G.1 :: G.2).all (fun a => getCapBit A₀ S₀ c a k) <;> simp_all

/-- Reachability in `1` to `k + 1` steps of `R`. -/
private def StepLe {n : ℕ} (R : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, w, u => R w u
  | k + 1, w, u => StepLe R k w u ∨ ∃ v, StepLe R k w v ∧ R v u

private theorem stepLe_mono {n : ℕ} {R : Fin n → Fin n → Prop} {k m : ℕ} (hkm : k ≤ m)
    {w u : Fin n} (h : StepLe R k w u) : StepLe R m w u := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem stepLe_to_transGen {n : ℕ} {R : Fin n → Fin n → Prop} :
    ∀ {k : ℕ} {w u : Fin n}, StepLe R k w u → Relation.TransGen R w u
  | 0, _, _, h => .single h
  | _ + 1, _, _, Or.inl h => stepLe_to_transGen h
  | _ + 1, _, _, Or.inr ⟨_, h1, h2⟩ => (stepLe_to_transGen h1).tail h2

/-- Any nonempty path in `Fin n` can be shortened to at most `n` steps (pigeonhole). -/
private theorem stepLe_of_exists_stepLe {n : ℕ} {R : Fin n → Fin n → Prop} {w u : Fin n}
    (hex : ∃ k, StepLe R k w u) : StepLe R n w u := by
  -- Auxiliary: `StepLe R k w u` iff there is a vertex sequence `f : Fin (k + 2) → Fin n`
  -- with `f 0 = w`, `f (k + 1) = u`, and `R (f i) (f (i + 1))` for some `k' ≤ k`.
  have hpath : ∀ k, ∀ {x y : Fin n}, StepLe R k x y →
      ∃ m ≤ k, ∃ f : Fin (m + 2) → Fin n, f 0 = x ∧ f ⟨m + 1, by omega⟩ = y ∧
        ∀ i : Fin (m + 1), R (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro x y h
      refine ⟨0, le_rfl, fun i => if i.val = 0 then x else y, by simp, by simp, fun i => ?_⟩
      have : i.val = 0 := by omega
      simp only [this, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact h
    | succ k ih =>
      intro x y h
      rcases h with h | ⟨v, hv, hvy⟩
      · obtain ⟨m, hm, f, h0, h1, hR⟩ := ih h
        exact ⟨m, by omega, f, h0, h1, hR⟩
      · obtain ⟨m, hm, f, h0, h1, hR⟩ := ih hv
        refine ⟨m + 1, by omega,
          fun i => if h : i.val < m + 2 then f ⟨i.val, h⟩ else y,
          by simp [h0], by simp, fun i => ?_⟩
        by_cases hi : i.val < m + 1
        · have hi2 : i.val + 1 < m + 2 := by omega
          simp only [show i.val < m + 2 by omega, ↓reduceDIte, hi2]
          exact hR ⟨i.val, hi⟩
        · have hieq : i.val = m + 1 := by omega
          have h1' : ¬ (i.val + 1 < m + 2) := by omega
          simp only [show i.val < m + 2 by omega, ↓reduceDIte, h1']
          have hf1 : f ⟨i.val, by omega⟩ = v := by
            convert h1 using 2; exact Fin.ext hieq
          rw [hf1]; exact hvy
  have hof_path : ∀ (m : ℕ) (f : Fin (m + 2) → Fin n),
      (∀ i : Fin (m + 1), R (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) →
      StepLe R m (f 0) (f ⟨m + 1, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro f hR
      exact hR ⟨0, by omega⟩
    | succ m ih =>
      intro f hR
      right
      refine ⟨f ⟨m + 1, by omega⟩, ?_, hR ⟨m + 1, by omega⟩⟩
      exact ih (fun i => f ⟨i.val, by omega⟩) (fun i => hR ⟨i.val, by omega⟩)
  -- Take minimum `m` with a valid path of `m + 1` edges: if `m ≥ n`, two of `f 0, ..., f n`
  -- collide!
  have hex_path : ∃ m, ∃ f : Fin (m + 2) → Fin n, f 0 = w ∧ f ⟨m + 1, by omega⟩ = u ∧
      ∀ i : Fin (m + 1), R (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
    obtain ⟨k, hk⟩ := hex
    obtain ⟨m, _, f, h0, h1, hR⟩ := hpath k hk
    exact ⟨m, f, h0, h1, hR⟩
  classical
  let m₀ := Nat.find hex_path
  obtain ⟨f, h0, h1, hR⟩ := Nat.find_spec hex_path
  by_cases hm : m₀ ≤ n
  · have := hof_path m₀ f hR
    rw [h0, h1] at this
    exact stepLe_mono hm this
  · -- `n + 1 ≤ m₀`: by pigeonhole on `f 0, ..., f n` (`n + 1` values in `Fin n`), two collide!
    exfalso
    have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => f ⟨i.val, by omega⟩) hlt_card
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hfab.symm (by omega)
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hm_sub : m₀ - d < m₀ := by omega
    refine Nat.find_min hex_path hm_sub ?_
    refine ⟨fun i => if i.val ≤ a.val then f ⟨i.val, by omega⟩ else f ⟨i.val + d, by omega⟩,
      by simp [h0], ?_, fun i => ?_⟩
    · have : ¬ (m₀ - d + 1 ≤ a.val) := by omega
      simp only [this, ↓reduceIte]
      convert h1 using 2; ext; dsimp; omega
    · by_cases hi1 : i.val + 1 ≤ a.val
      · have hi0 : i.val ≤ a.val := by omega
        simp only [hi0, hi1, ↓reduceIte]
        exact hR ⟨i.val, by omega⟩
      · by_cases hi0 : i.val ≤ a.val
        · have hia : i.val = a.val := by omega
          simp only [hi0, hi1, ↓reduceIte]
          have hfa : f ⟨i.val, by omega⟩ = f ⟨b.val, by omega⟩ := by
            have : (⟨i.val, by omega⟩ : Fin (m₀ + 2)) = ⟨a.val, by omega⟩ := Fin.ext hia
            rw [this]; exact hfab
          rw [hfa]
          convert hR ⟨b.val, by omega⟩ using 2
          ext; dsimp; omega
        · simp only [hi0, hi1, ↓reduceIte]
          convert hR ⟨i.val + d, by omega⟩ using 2
          ext; dsimp; omega

/-- `transClosure` computes the transitive closure `Relation.TransGen R` on `Fin n`. -/
theorem transClosure_iff {n : ℕ} {R : Fin n → Fin n → Prop} {adj : List Bool}
    (hadj_len : adj.length = n * n)
    (hadj : ∀ w u : Fin n, adj.getD (w.val * n + u.val) false = true ↔ R w u) :
    (transClosure n adj).length = n * n ∧
    ∀ w u : Fin n, (transClosure n adj).getD (w.val * n + u.val) false = true ↔
      Relation.TransGen R w u := by
  have htcStep : ∀ (r : List Bool), r.length = n * n →
      (tcStep n adj r).length = n * n ∧
      ∀ w u : Fin n, (tcStep n adj r).getD (w.val * n + u.val) false = true ↔
        r.getD (w.val * n + u.val) false = true ∨
        ∃ v : Fin n, r.getD (w.val * n + v.val) false = true ∧ R v u := by
    intro r _
    refine ⟨by simp [tcStep], fun w u => ?_⟩
    have hpos : w.val * n + u.val < n * n := by
      have : (w.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ w.isLt
      have hmul : (w.val + 1) * n = w.val * n + n := by ring
      omega
    have hdiv : (w.val * n + u.val) / n = w.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.isLt, add_zero]
    have hmod : (w.val * n + u.val) % n = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    simp only [tcStep, List.getD_eq_getElem, List.length_map, List.length_range, hpos,
      List.getElem_map,
      List.getElem_range, hdiv, hmod, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro (h | ⟨v, hv, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨v, hv⟩, h1, (hadj ⟨v, hv⟩ u).1 h2⟩
    · rintro (h | ⟨v, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v.val, v.isLt, h1, (hadj v u).2 h2⟩
  have hiter : ∀ k : ℕ,
      let res := (List.range k).foldl (fun r _ => tcStep n adj r) adj
      res.length = n * n ∧
      ∀ w u : Fin n, res.getD (w.val * n + u.val) false = true ↔ StepLe R k w u := by
    intro k
    induction k with
    | zero => exact ⟨hadj_len, fun w u => hadj w u⟩
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hstep_len, hstep_iff⟩ := htcStep _ ih.1
      refine ⟨hstep_len, fun w u => ?_⟩
      rw [hstep_iff, StepLe]
      exact or_congr (ih.2 w u) (exists_congr fun v => and_congr_left fun _ => ih.2 w v)
  obtain ⟨hlen, hiff⟩ := hiter n
  refine ⟨hlen, fun w u => (hiff w u).trans ⟨stepLe_to_transGen, fun h => ?_⟩⟩
  refine stepLe_of_exists_stepLe ?_
  induction h with
  | single h => exact ⟨0, h⟩
  | tail _ h2 ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, Or.inr ⟨_, hk, h2⟩⟩

/-- Update agreement: `stepCapBits` faithfully implements `+`, `-`, `=`, `≡`. -/
private theorem capAgrees_stepCapBits {A₀ S₀ : List ℕ} {c : List Bool} {C : ℕ → Set ℕ}
    (hC : CapAgrees A₀ S₀ c C) :
    (∀ (S : ℕ × List ℕ) (a : ℕ), (∀ s ∈ S.1 :: S.2, s ∈ S₀) →
      CapAgrees A₀ S₀ (stepCapBits A₀ S₀ c (8, S.1, a, S.2))
        (capAdd C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
    (∀ (S : ℕ × List ℕ) (a : ℕ),
      CapAgrees A₀ S₀ (stepCapBits A₀ S₀ c (9, S.1, a, S.2))
        (capSub C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
    (∀ (S : ℕ × List ℕ) (a : ℕ), (∀ s ∈ S.1 :: S.2, s ∈ S₀) →
      CapAgrees A₀ S₀ (stepCapBits A₀ S₀ c (10, S.1, a, S.2))
        (capAssign C a (insert S.1 S.2.toFinset : Finset ℕ))) ∧
    (∀ (b a : ℕ), b ∈ A₀ →
      CapAgrees A₀ S₀ (stepCapBits A₀ S₀ c (11, b, a, [])) (capLearn C a b)) := by
  have hpos_div : ∀ (i k : ℕ), i < A₀.length → k < S₀.length →
      i * S₀.length + k < A₀.length * S₀.length ∧
      (i * S₀.length + k) / S₀.length = i ∧
      (i * S₀.length + k) % S₀.length = k := by
    intro i k hi hk
    refine ⟨?_, ?_, ?_⟩
    · have : (i + 1) * S₀.length ≤ A₀.length * S₀.length := Nat.mul_le_mul_right _ hi
      have hmul : (i + 1) * S₀.length = i * S₀.length + S₀.length := by ring
      omega
    · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S a hS
    refine ⟨by simp [stepCapBits], ?_, ?_⟩
    · intro x s hs
      simp only [capAdd_apply] at hs
      split_ifs at hs
      · rcases hs with hs | hs
        · exact hC.2.1 a hs
        · exact hS s (by simpa [List.mem_cons] using hs)
      · exact hC.2.1 x hs
    · intro i hi k hk
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [stepCapBits, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.or_false,
        ↓reduceIte, List.getD_eq_getElem, List.length_map, List.length_range, hpos,
        List.getElem_map, List.getElem_range, hdiv, hmod, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hk, capAdd_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
          decide_eq_true_eq, Set.mem_union, Finset.mem_coe, Finset.mem_insert, List.mem_toFinset]
        rw [hC.2.2 i hi k hk, hia, List.mem_cons]
      · simp only [beq_iff_eq, hia, ↓reduceIte]
        exact hC.2.2 i hi k hk
  · intro S a
    refine ⟨by simp [stepCapBits], ?_, ?_⟩
    · intro x s hs
      simp only [capSub_apply] at hs
      split_ifs at hs
      · exact hC.2.1 a hs.1
      · exact hC.2.1 x hs
    · intro i hi k hk
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [stepCapBits, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map,
        List.length_range, hpos, List.getElem_map, List.getElem_range, hdiv, hmod,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk, capSub_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not, Set.mem_sdiff, Finset.mem_coe,
          Finset.mem_insert, List.mem_toFinset]
        rw [hC.2.2 i hi k hk, hia, List.mem_cons]
      · simp only [beq_iff_eq, hia, ↓reduceIte]
        exact hC.2.2 i hi k hk
  · intro S a hS
    refine ⟨by simp [stepCapBits], ?_, ?_⟩
    · intro x s hs
      simp only [capAssign_apply] at hs
      split_ifs at hs
      · exact hS s (by simpa [List.mem_cons] using hs)
      · exact hC.2.1 x hs
    · intro i hi k hk
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [stepCapBits, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map,
        List.length_range, hpos, List.getElem_map, List.getElem_range, hdiv, hmod,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk, capAssign_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq,
          Finset.mem_coe, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      · simp only [beq_iff_eq, hia, ↓reduceIte]
        exact hC.2.2 i hi k hk
  · intro b a hb
    refine ⟨by simp [stepCapBits], ?_, ?_⟩
    · intro x s hs
      simp only [capLearn_apply] at hs
      split_ifs at hs
      · exact hC.2.1 b hs
      · exact hC.2.1 x hs
    · intro i hi k hk
      obtain ⟨hpos, hdiv, hmod⟩ := hpos_div i k hi hk
      simp only [stepCapBits, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.or_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem, List.length_map,
        List.length_range, hpos, List.getElem_map, List.getElem_range, hdiv, hmod,
        List.getD_eq_getElem _ _ hi, capLearn_apply]
      by_cases hia : A₀[i] = a
      · simp only [hia, beq_self_eq_true, ↓reduceIte]
        exact getCapBit_eq_true_iff hC hb hk
      · simp only [beq_iff_eq, hia, ↓reduceIte]
        exact hC.2.2 i hi k hk

/-- Semantic spec for Pass 1 (`pass1Step`) on any quantifier-free subformula `ψ`. -/
private theorem pass1_spec {A₀ S₀ : List ℕ} :
    ∀ (ψ : FinFormula) (r : List FinToken) (c : List Bool) (C : ℕ → Set ℕ)
      (stk out : List (List Bool)),
      ψ.toFormula.InSublanguage qfreeOps →
      (∀ t ∈ ψ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀)) →
      CapAgrees A₀ S₀ c C →
      ∃ capsψ : List (List Bool),
        capsψ.length = ψ.tokens.length ∧
        (ψ.tokens ++ r).foldl (pass1Step A₀ S₀) (c :: stk, out) =
          r.foldl (pass1Step A₀ S₀) (stk, capsψ.reverse ++ out) ∧
        ∀ (M : FinModel) (valStk : List (List Bool)),
          (∀ v ∈ valStk, v.length = M.numWorlds + 1) →
          (ψ.tokens.zip capsψ).reverse.foldl (pass2Step M A₀ S₀) valStk =
            ((List.range (M.numWorlds + 1)).map fun w =>
              @decide (∃ hw : w < M.numWorlds + 1,
                Satisfies { M.toModel with cap := C } ⟨w, hw⟩ ψ.toFormula)
                (Classical.propDecidable _)) :: valStk := by
  classical
  intro ψ
  induction ψ with
  | atom p =>
    intro r c C stk out _ _ _
    refine ⟨[c], rfl, by simp [pass1Step], fun M valStk _ => ?_⟩
    simp only [FinFormula.tokens_atom, List.zip_cons_cons, List.zip_nil_left,
      List.reverse_singleton,
      List.foldl_cons, List.foldl_nil, pass2Step, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        beq_self_eq_true, ↓reduceIte,
      List.cons.injEq, and_true]
    refine List.map_congr_left fun w hw => ?_
    have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
    rw [Bool.eq_iff_iff]
    simp only [FinFormula.toFormula_atom, satisfies_atom, FinModel.toModel_val_eq,
      Set.mem_ofPred_eq,
      hw', exists_true_left, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq]
  | neg φ ih =>
    intro r c C stk out hsub hpool hC
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_neg, List.cons_append, List.foldl_cons, pass1Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, Bool.or_self,
        ↓reduceIte, List.headD_cons, List.tail_cons, hp1, List.reverse_cons, List.append_assoc,
        List.nil_append]
    · simp only [FinFormula.tokens_neg, List.zip_cons_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, List.map_map, List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      have hw'' : w ≤ M.numWorlds := Nat.lt_succ_iff.1 hw'
      simp [satisfies_neg, hw', hw'']
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro r c C stk out hsub hpool hC
    have hpool₁ : ∀ t ∈ φ₁.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    have hpool₂ : ∀ t ∈ φ₂.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
    obtain ⟨caps₁, hlen₁, hp1₁, hp2₁⟩ :=
      ih₁ (φ₂.tokens ++ r) c C (c :: stk) (c :: out) hsub.1 hpool₁ hC
    obtain ⟨caps₂, hlen₂, hp1₂, hp2₂⟩ := ih₂ r c C stk (caps₁.reverse ++ c :: out) hsub.2 hpool₂ hC
    refine ⟨c :: (caps₁ ++ caps₂), by simp [hlen₁, hlen₂], ?_,
      fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_imp, List.cons_append, List.append_assoc, List.foldl_cons,
        pass1Step, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hp1₁, hp1₂,
        List.reverse_cons, List.reverse_append, List.nil_append]
    · rw [FinFormula.tokens_imp, List.zip_cons_cons, List.zip_append hlen₁.symm, List.reverse_cons,
        List.reverse_append, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hp2₂ M valStk hvs, hp2₁ M _ (by
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv'
        · simp
        · exact hvs v hv')]
      simp only [pass2Step, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, beq_self_eq_true,
        Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons, List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      simp only [List.getD_eq_getElem, List.length_map, List.length_range, hw', List.getElem_map,
        List.getElem_range, FinFormula.toFormula_imp, satisfies_imp, exists_true_left]
      by_cases h1 : Satisfies { M.toModel with cap := C } ⟨w, hw'⟩ φ₁.toFormula <;>
        by_cases h2 : Satisfies { M.toModel with cap := C } ⟨w, hw'⟩ φ₂.toFormula <;>
        simp [h1, h2]
  | know a φ ih =>
    intro r c C stk out hsub hpool hC
    have ha : a ∈ A₀ := (hpool _ List.mem_cons_self).1 a (by simp [tokenAgents])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_know, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.headD_cons,
          List.tail_cons,
        hp1, List.reverse_cons, List.append_assoc, List.nil_append]
    · simp only [FinFormula.tokens_know, List.zip_cons_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step, Fin.coe_ofNat_eq_mod,
          Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      rw [Bool.eq_iff_iff]
      simp only [FinFormula.toFormula_know, satisfies_know, hw', exists_true_left, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · intro h u hu
        rcases h u.val u.isLt with hf | ht
        · have h := (capSubEdge_iff hC ha ⟨w, hw'⟩ u).2 hu
          rw [h] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
          List.getElem_range] at ht
          simp only [decide_eq_true_eq] at ht; exact ht.2
      · intro h u hu
        by_cases hsub' : C a ⊆ M.toModel.edge ⟨w, hw'⟩ ⟨u, hu⟩
        · right
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
          simp only [decide_eq_true_eq]; exact ⟨hu, h ⟨u, hu⟩ hsub'⟩
        · left
          cases hb : capSubEdge M A₀ S₀ c a w u
          · rfl
          · exact absurd ((capSubEdge_iff hC ha ⟨w, hw'⟩ ⟨u, hu⟩).1 hb) hsub'
  | common G φ ih =>
    intro r c C stk out hsub hpool hC
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ :=
      fun a ha => (hpool _ List.mem_cons_self).1 a (by simp [tokenAgents, ha])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub.2 hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_common, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.headD_cons,
          List.tail_cons,
        hp1, List.reverse_cons, List.append_assoc, List.nil_append]
    · simp only [FinFormula.tokens_common, List.zip_cons_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step, Fin.coe_ofNat_eq_mod,
          Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.cons.injEq, and_true]
      set n := M.numWorlds + 1
      let R : Fin n → Fin n → Prop := fun x y =>
        ∃ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a ⊆ M.toModel.edge x y
      let adj := (List.range (n * n)).map fun pos =>
        (G.1 :: G.2).any fun a => capSubEdge M A₀ S₀ c a (pos / n) (pos % n)
      have hadj : ∀ x y : Fin n, adj.getD (x.val * n + y.val) false = true ↔ R x y := by
        intro x y
        have hpos : x.val * n + y.val < n * n := by
          have : (x.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ x.isLt
          have hmul : (x.val + 1) * n = x.val * n + n := by ring
          omega
        have hdiv : (x.val * n + y.val) / n = x.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt y.isLt, add_zero]
        have hmod : (x.val * n + y.val) % n = y.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
        simp only [adj, List.getD_eq_getElem, List.length_map, List.length_range, hpos,
          List.getElem_map,
          List.getElem_range, hdiv, hmod, List.any_eq_true, R, Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
          (capSubEdge_iff hC (hG a ha) x y).1 hs⟩,
          fun ⟨a, ha, hs⟩ => ⟨a, by simpa [List.mem_cons] using ha,
            (capSubEdge_iff hC (hG a (by simpa [List.mem_cons] using ha)) x y).2 hs⟩⟩
      obtain ⟨_, htc⟩ := transClosure_iff (R := R) (by simp [adj]) hadj
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < n := List.mem_range.1 hw
      rw [Bool.eq_iff_iff]
      simp only [FinFormula.toFormula_common, satisfies_common, List.toFinset_cons, hw',
        exists_true_left, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, n]
      constructor
      · intro h u hu
        rcases h u.val u.isLt with hf | ht
        · have h := (htc ⟨w, hw'⟩ u).2 hu
          rw [h] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
          List.getElem_range] at ht
          simp only [decide_eq_true_eq] at ht; exact ht.2
      · intro h u hu
        by_cases hr : Relation.TransGen R ⟨w, hw'⟩ ⟨u, hu⟩
        · right
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
          simp only [decide_eq_true_eq]; exact ⟨hu, h ⟨u, hu⟩ hr⟩
        · left
          cases hb : (transClosure n adj).getD (w * n + u) false
          · rfl
          · exact absurd ((htc ⟨w, hw'⟩ ⟨u, hu⟩).1 hb) hr
  | distrib G φ ih =>
    intro r c C stk out hsub hpool hC
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ :=
      fun a ha => (hpool _ List.mem_cons_self).1 a (by simp [tokenAgents, ha])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub.2 hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_distrib, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.headD_cons,
          List.tail_cons,
        hp1, List.reverse_cons, List.append_assoc, List.nil_append]
    · simp only [FinFormula.tokens_distrib, List.zip_cons_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      rw [Bool.eq_iff_iff]
      simp only [FinFormula.toFormula_distrib, satisfies_distrib, hw', exists_true_left,
        List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Set.iUnion_subset_iff, List.mem_toFinset, decide_eq_true_eq]
      constructor
      · intro h u hu
        rcases h u.val u.isLt with hf | ht
        · exfalso
          have : (G.1 :: G.2).all (fun a => capSubEdge M A₀ S₀ c a w u.val) = true := by
            rw [List.all_eq_true]
            intro a ha
            exact (capSubEdge_iff hC (hG a ha) ⟨w,
              hw'⟩ u).2 (hu a (by simpa [List.mem_cons] using ha))
          rw [this] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
          List.getElem_range] at ht
          simp only [decide_eq_true_eq] at ht; exact ht.2
      · intro h u hu
        by_cases hall : ∀ a ∈ G.1 :: G.2, C a ⊆ M.toModel.edge ⟨w, hw'⟩ ⟨u, hu⟩
        · right
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
          simp only [decide_eq_true_eq]
          exact ⟨hu, h ⟨u, hu⟩ (fun a ha => hall a (by simpa [List.mem_cons] using ha))⟩
        · left
          cases hb : (G.1 :: G.2).all (fun a => capSubEdge M A₀ S₀ c a w u)
          · rfl
          · exfalso; refine hall fun a ha => ?_
            exact (capSubEdge_iff hC (hG a ha) ⟨w, hw'⟩ ⟨u, hu⟩).1 (List.all_eq_true.1 hb a ha)
  | everybody G φ ih =>
    intro r c C stk out hsub hpool hC
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ :=
      fun a ha => (hpool _ List.mem_cons_self).1 a (by simp [tokenAgents, ha])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub.2 hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_everybody, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.headD_cons,
          List.tail_cons,
        hp1, List.reverse_cons, List.append_assoc, List.nil_append]
    · simp only [FinFormula.tokens_everybody, List.zip_cons_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      rw [Bool.eq_iff_iff]
      simp only [FinFormula.toFormula_everybody, satisfies_everybody, hw', exists_true_left,
        List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.mem_toFinset,
        decide_eq_true_eq]
      constructor
      · intro h a ha u hu
        rcases h u.val u.isLt with hf | ht
        · exfalso
          have ha' : a ∈ G.1 :: G.2 := by simpa [List.mem_cons] using ha
          have : (G.1 :: G.2).any (fun a => capSubEdge M A₀ S₀ c a w u.val) = true :=
            List.any_eq_true.2 ⟨a, ha', (capSubEdge_iff hC (hG a ha') ⟨w, hw'⟩ u).2 hu⟩
          rw [this] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
          List.getElem_range] at ht
          simp only [decide_eq_true_eq] at ht; exact ht.2
      · intro h u hu
        by_cases hex : ∃ a ∈ G.1 :: G.2, C a ⊆ M.toModel.edge ⟨w, hw'⟩ ⟨u, hu⟩
        · right
          obtain ⟨a, ha, hsub'⟩ := hex
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
          simp only [decide_eq_true_eq]
          exact ⟨hu, h a (by simpa [List.mem_cons] using ha) ⟨u, hu⟩ hsub'⟩
        · left
          cases hb : (G.1 :: G.2).any (fun a => capSubEdge M A₀ S₀ c a w u)
          · rfl
          · exfalso; obtain ⟨a, ha, hs⟩ := List.any_eq_true.1 hb
            exact hex ⟨a, ha, (capSubEdge_iff hC (hG a ha) ⟨w, hw'⟩ ⟨u, hu⟩).1 hs⟩
  | field G φ ih =>
    intro r c C stk out hsub hpool hC
    have hG : ∀ a ∈ G.1 :: G.2, a ∈ A₀ :=
      fun a ha => (hpool _ List.mem_cons_self).1 a (by simp [tokenAgents, ha])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r c C stk (c :: out) hsub.2 hpool' hC
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_field, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, Bool.false_eq_true, Bool.or_self, ↓reduceIte, List.headD_cons,
          List.tail_cons,
        hp1, List.reverse_cons, List.append_assoc, List.nil_append]
    · simp only [FinFormula.tokens_field, List.zip_cons_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step, Fin.coe_ofNat_eq_mod,
          Nat.reduceMod, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w hw => ?_
      have hw' : w < M.numWorlds + 1 := List.mem_range.1 hw
      rw [Bool.eq_iff_iff]
      simp only [FinFormula.toFormula_field, satisfies_field, List.toFinset_cons, hw',
        exists_true_left, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      constructor
      · intro h u hu
        rcases h u.val u.isLt with hf | ht
        · have h := (fieldSubEdge_iff hC hG ⟨w, hw'⟩ u).2 hu
          rw [h] at hf; exact Bool.noConfusion hf
        · rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_map,
          List.getElem_range] at ht
          simp only [decide_eq_true_eq] at ht; exact ht.2
      · intro h u hu
        by_cases hf : (⋂ a ∈ (insert G.1 G.2.toFinset : Finset ℕ), C a) ⊆ M.toModel.edge ⟨w,
          hw'⟩ ⟨u, hu⟩
        · right
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]
          simp only [decide_eq_true_eq]; exact ⟨hu, h ⟨u, hu⟩ hf⟩
        · left
          cases hb : fieldSubEdge M A₀ S₀ c (G.1 :: G.2) w u
          · rfl
          · exact absurd ((fieldSubEdge_iff hC hG ⟨w, hw'⟩ ⟨u, hu⟩).1 hb) hf
  | upskill S a φ ih =>
    intro r c C stk out hsub hpool hC
    have hS : ∀ s ∈ S.1 :: S.2, s ∈ S₀ :=
      fun s hs => (hpool _ List.mem_cons_self).2 s (by simp [tokenSkills, hs])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    have hC' := (capAgrees_stepCapBits hC).1 S a hS
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r _ _ stk (c :: out) hsub.2 hpool' hC'
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_upskill, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hp1, List.reverse_cons, List.append_assoc,
        List.nil_append]
    · simp only [FinFormula.tokens_upskill, List.zip_cons_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        FinFormula.toFormula_upskill, List.toFinset_cons, satisfies_upskill, Model.updateAdd_eq,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w _ => by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  | downskill S a φ ih =>
    intro r c C stk out hsub hpool hC
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    have hC' := (capAgrees_stepCapBits hC).2.1 S a
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r _ _ stk (c :: out) hsub.2 hpool' hC'
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_downskill, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hp1, List.reverse_cons, List.append_assoc,
        List.nil_append]
    · simp only [FinFormula.tokens_downskill, List.zip_cons_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        FinFormula.toFormula_downskill, List.toFinset_cons, satisfies_downskill, Model.updateSub_eq,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w _ => by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  | reskill S a φ ih =>
    intro r c C stk out hsub hpool hC
    have hS : ∀ s ∈ S.1 :: S.2, s ∈ S₀ :=
      fun s hs => (hpool _ List.mem_cons_self).2 s (by simp [tokenSkills, hs])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    have hC' := (capAgrees_stepCapBits hC).2.2.1 S a hS
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r _ _ stk (c :: out) hsub.2 hpool' hC'
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_reskill, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hp1, List.reverse_cons, List.append_assoc,
        List.nil_append]
    · simp only [FinFormula.tokens_reskill, List.zip_cons_cons, List.reverse_cons,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        FinFormula.toFormula_reskill, List.toFinset_cons, satisfies_reskill, Model.updateAssign_eq,
        List.cons.injEq, and_true]
      refine List.map_congr_left fun w _ => by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  | learn b a φ ih =>
    intro r c C stk out hsub hpool hC
    have hb : b ∈ A₀ := (hpool _ List.mem_cons_self).1 b (by simp [tokenAgents])
    have hpool' : ∀ t ∈ φ.tokens, (∀ a ∈ tokenAgents t, a ∈ A₀) ∧ (∀ s ∈ tokenSkills t, s ∈ S₀) :=
      fun t ht => hpool t (List.mem_cons_of_mem _ ht)
    have hC' := (capAgrees_stepCapBits hC).2.2.2 b a hb
    obtain ⟨capsφ, hlenφ, hp1, hp2⟩ := ih r _ _ stk (c :: out) hsub.2 hpool' hC'
    refine ⟨c :: capsφ, by simp [hlenφ], ?_, fun M valStk hvs => ?_⟩
    · simp only [FinFormula.tokens_learn, List.cons_append, List.foldl_cons, pass1Step,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        Nat.reduceBEq, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, hp1, List.reverse_cons, List.append_assoc,
        List.nil_append]
    · simp only [FinFormula.tokens_learn, List.zip_cons_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hp2 M valStk hvs, pass2Step, Fin.coe_ofNat_eq_mod,
          Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        FinFormula.toFormula_learn, satisfies_learn, Model.updateLearn_eq, List.cons.injEq,
        and_true]
      refine List.map_congr_left fun w _ => by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  | boxplus _ _ _ =>
    intro _ _ _ _ _ hsub _ _
    simp [Formula.inSublanguage_boxplus, qfreeOps] at hsub
  | boxminus _ _ _ =>
    intro _ _ _ _ _ hsub _ _
    simp [Formula.inSublanguage_boxminus, qfreeOps] at hsub
  | box _ _ _ =>
    intro _ _ _ _ _ hsub _ _
    simp [Formula.inSublanguage_box, qfreeOps] at hsub

/-- **Correctness of `valQFree`**: for any `ops ⊆ qfreeOps`, `valQFree ops x = true` iff
`x ∈ ModelChecking ops`. -/
theorem valQFree_eq_true_iff {ops : Finset Op} (hops : ops ⊆ qfreeOps)
    (x : ModelCheckingInstance) :
    valQFree ops x = true ↔ x ∈ ModelChecking ops := by
  simp only [valQFree, mem_ModelChecking_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← inSublanguage_iff_qfreeTagOk]
  split_ifs with hcond
  · obtain ⟨hw, hsub⟩ := hcond
    have hqfree := hsub.mono hops
    have hpool : ∀ t ∈ x.formula.tokens,
        (∀ a ∈ tokenAgents t, a ∈ agentPool x.model x.formula) ∧
        (∀ s ∈ tokenSkills t, s ∈ skillPool x.model x.formula) := by
      intro t ht
      exact ⟨fun a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, ha⟩),
        fun s hs => List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, hs⟩)⟩
    obtain ⟨caps, hlen, hp1, hp2⟩ :=
      pass1_spec x.formula [] _ x.model.toModel.cap [] [] hqfree hpool
        (capAgrees_initCapBits x.model x.formula)
    have hcaps : computeCapsAt x.model x.formula = caps := by
      unfold computeCapsAt
      dsimp only
      have := hp1
      simp only [List.append_nil, List.foldl_nil] at this
      rw [this]
      simp
    rw [hcaps, hp2 x.model [] (by simp)]
    simp only [List.headD_cons, List.getD_eq_getElem, List.length_map, List.length_range, hw,
      List.getElem_map, List.getElem_range, decide_eq_true_eq]
    exact ⟨fun ⟨_, hs⟩ => ⟨trivial, hsub, hs⟩, fun ⟨_, _, hs⟩ => ⟨trivial, hs⟩⟩
  · refine iff_of_false (by simp) fun ⟨hw, hsub, _⟩ => hcond ⟨hw, hsub⟩


end Papers.arxiv_2410_22763
