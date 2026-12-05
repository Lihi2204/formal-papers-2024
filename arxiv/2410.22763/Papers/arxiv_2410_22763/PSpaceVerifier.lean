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

public import Papers.arxiv_2410_22763.PSpaceMC
public import Papers.arxiv_2410_22763.PolyTimeMC
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Hintikka Game Verifier for Quantified Epistemic Skill Logics

Constructs the alternating Hintikka game verifier `mcVerifier` over the 2-fresh-skill extended pool
`S₂ = S₁ ∪ {s, s'}` and proves that `mcVerifier ops` is computable in polynomial time.

## Main definitions

* `Papers.arxiv_2410_22763.mcVerifier`: the polynomial-time Hintikka game verifier.

## Main results

* `Papers.arxiv_2410_22763.computableInPolyTime_mcVerifier`: `mcVerifier ops` runs in polynomial
  time.
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinFormula

/-! ### Hintikka game definitions -/

/-- Test whether a `FinFormula` token tag belongs to the sublanguage `ops`. -/
@[expose]
def mcTagOk (ops : Finset Op) (tag : Fin 15) : Bool :=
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

/-- Sublanguage membership is equivalent to `mcTagOk` holding on every prefix token. -/
theorem inSublanguage_iff_mcTagOk (ops : Finset Op) (φ : FinFormula) :
    φ.toFormula.InSublanguage ops ↔
      φ.tokens.all (fun t => mcTagOk ops t.1) = true := by
  induction φ with
  | atom _ | neg _ | know _ _ =>
    simp_all [mcTagOk]
  | imp _ _ ih₁ ih₂ =>
    simp_all [Formula.inSublanguage_imp, mcTagOk]
  | common _ _ ih => simp_all [Formula.inSublanguage_common, mcTagOk]
  | distrib _ _ ih => simp_all [Formula.inSublanguage_distrib, mcTagOk]
  | everybody _ _ ih => simp_all [Formula.inSublanguage_everybody, mcTagOk]
  | field _ _ ih => simp_all [Formula.inSublanguage_field, mcTagOk]
  | upskill _ _ _ ih => simp_all [Formula.inSublanguage_upskill, mcTagOk]
  | downskill _ _ _ ih => simp_all [Formula.inSublanguage_downskill, mcTagOk]
  | reskill _ _ _ ih => simp_all [Formula.inSublanguage_reskill, mcTagOk]
  | learn _ _ _ ih => simp_all [Formula.inSublanguage_learn, mcTagOk]
  | boxplus _ _ ih => simp_all [Formula.inSublanguage_boxplus, mcTagOk]
  | boxminus _ _ ih => simp_all [Formula.inSublanguage_boxminus, mcTagOk]
  | box _ _ ih => simp_all [Formula.inSublanguage_box, mcTagOk]

/-- Agents occurring in a single prefix token. -/
@[expose]
def mcTokenAgents (t : FinToken) : List ℕ :=
  match t.1.val with
  | 3 | 12 | 13 | 14 => [t.2.1]
  | 4 | 5 | 6 | 7 => t.2.1 :: t.2.2.2
  | 8 | 9 | 10 => [t.2.2.1]
  | 11 => [t.2.1, t.2.2.1]
  | _ => []

/-- Skills occurring in a single prefix token. -/
@[expose]
def mcTokenSkills (t : FinToken) : List ℕ :=
  match t.1.val with
  | 8 | 9 | 10 => t.2.1 :: t.2.2.2
  | _ => []

/-- Pool of all agents relevant to `(M, φ)`. -/
@[expose]
def mcAgentPool (M : FinModel) (φ : FinFormula) : List ℕ :=
  M.caps.map Prod.fst ++ φ.tokens.flatMap mcTokenAgents

/-- Pool `S₁` of all skills relevant to `(M, φ)` (edges, capabilities, and formula). -/
@[expose]
def mcSkillPool (M : FinModel) (φ : FinFormula) : List ℕ :=
  (M.edges.flatMap fun t => t.2.2) ++ M.caps.flatMap Prod.snd ++ φ.tokens.flatMap mcTokenSkills

/-- Width `|S₁| + 2` of the 2-fresh-skill extended capability pool. -/
@[expose]
def mcPoolWidth (S₁ : List ℕ) : ℕ :=
  S₁.length + 2

/-- Initial flat capability bitmask of length `|A₀| * (|S₁| + 2)` for `M.caps`. -/
@[expose]
def mcInitCapBits (A₀ S₁ : List ℕ) (M : FinModel) : List Bool :=
  let W := mcPoolWidth S₁
  (List.range (A₀.length * W)).map fun pos =>
    let i := pos / W
    let k := pos % W
    if decide (k < S₁.length) then
      let a := A₀.getD i 0
      let s := S₁.getD k 0
      M.caps.any fun p => p.1 == a && p.2.contains s
    else false

/-- Lookup bit `(a, k)` in a flat capability bitmask `c`. -/
@[expose]
def mcGetCapBit (A₀ S₁ : List ℕ) (c : List Bool) (a k : ℕ) : Bool :=
  if decide (a ∈ A₀) then c.getD (A₀.idxOf a * mcPoolWidth S₁ + k) false else false

/-- Test whether skill `s` appears on the undirected edge `(w, u)` in `M`. -/
@[expose]
def mcEdgeContains (M : FinModel) (w u s : ℕ) : Bool :=
  M.edges.any fun t =>
    ((t.1 == w && t.2.1 == u) || (t.1 == u && t.2.1 == w)) && t.2.2.contains s

/-- Test `C(a) ⊆ E(w, u)` using flat capability bitmask `c`. -/
@[expose]
def mcCapSubEdge (M : FinModel) (A₀ S₁ : List ℕ) (c : List Bool) (a w u : ℕ) : Bool :=
  let W := mcPoolWidth S₁
  (List.range W).all fun k =>
    !(mcGetCapBit A₀ S₁ c a k) || (decide (k < S₁.length) && mcEdgeContains M w u (S₁.getD k 0))

/-- Test `(⋂_{a ∈ G} C(a)) ⊆ E(w, u)` using flat capability bitmask `c`. -/
@[expose]
def mcFieldSubEdge (M : FinModel) (A₀ S₁ : List ℕ) (c : List Bool)
    (G : List ℕ) (w u : ℕ) : Bool :=
  let W := mcPoolWidth S₁
  (List.range W).all fun k =>
    !(G.all fun a => mcGetCapBit A₀ S₁ c a k) ||
      (decide (k < S₁.length) && mcEdgeContains M w u (S₁.getD k 0))

/-- Duplicate-safe skill membership test in `Sbits` (of length `|S₁| + 2`):
if `k < |S₁|`, checks whether ANY index `j < |S₁|` with `S₁[j] = S₁[k]` has `Sbits[j] = true`;
otherwise checks `Sbits[k]` directly. -/
@[expose]
def bitInS (S₁ : List ℕ) (Sbits : List Bool) (k : ℕ) : Bool :=
  if decide (k < S₁.length) then
    (List.range S₁.length).any fun j => Sbits.getD j false && (S₁.getD j 0 == S₁.getD k 0)
  else Sbits.getD k false

/-- Compute the token index of the right child of an `imp` token at index `pos`. -/
@[expose]
def rightChildPos (tokens : List FinToken) (pos : ℕ) : ℕ :=
  ((tokens.drop (pos + 1)).foldl
    (fun (acc : ℕ × ℕ) (t : FinToken) =>
      if acc.1 == 0 then acc
      else
        let tag := t.1.val
        let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
        (rem', acc.2 + 1))
    (1, pos + 1)).2

/-- Update flat capability bitmask `c` for update/quantifier token `t` and choice `Sbits`. -/
@[expose]
def mcUpdateCap (A₀ S₁ : List ℕ) (c : List Bool) (t : FinToken)
    (Sbits : List Bool) : List Bool :=
  let W := mcPoolWidth S₁
  let tag := t.1.val
  let target := if tag == 12 || tag == 13 || tag == 14 then t.2.1 else t.2.2.1
  let S := t.2.1 :: t.2.2.2
  (List.range (A₀.length * W)).map fun pos =>
    let i := pos / W
    let k := pos % W
    if A₀.getD i 0 == target then
      if tag == 8 then
        c.getD pos false || (decide (k < S₁.length) && S.contains (S₁.getD k 0))
      else if tag == 9 then
        c.getD pos false && !(decide (k < S₁.length) && S.contains (S₁.getD k 0))
      else if tag == 10 then
        decide (k < S₁.length) && S.contains (S₁.getD k 0)
      else if tag == 11 then
        mcGetCapBit A₀ S₁ c t.2.1 k
      else if tag == 12 then
        c.getD pos false || bitInS S₁ Sbits k
      else if tag == 13 then
        c.getD pos false && !(bitInS S₁ Sbits k)
      else if tag == 14 then
        bitInS S₁ Sbits k
      else c.getD pos false
    else c.getD pos false

/-- State of a Hintikka game play: `(outcome, tokenPos, world, polarity, capBits)`. -/
abbrev MCPlay : Type := Option Bool × ℕ × ℕ × Bool × List Bool

/-- Active player at token index `pos` and polarity `pol`: existential iff `tag = 2` and `pol`,
or `tag ≠ 2` and `!pol`. -/
@[expose]
def mcActivePlayer (tokens : List FinToken) (pos : ℕ) (pol : Bool) : Bool :=
  let t := tokens.getD pos (0, 0, 0, [])
  if t.1.val == 2 then pol else !pol

/-- Advance the Hintikka game state by one move using the active player's `bits`. -/
@[expose]
def mcNextMove (M : FinModel) (A₀ S₁ : List ℕ) (tokens : List FinToken)
    (pos w : ℕ) (pol : Bool) (c bits : List Bool) : MCPlay :=
  let n := M.numWorlds + 1
  let W := mcPoolWidth S₁
  let t := tokens.getD pos (0, 0, 0, [])
  let tag := t.1.val
  if tag == 0 then
    let holds := M.vals.any fun p => p.1 == w && p.2.contains t.2.1
    (some (holds == pol), pos, w, pol, c)
  else if tag == 1 then
    (none, pos + 1, w, !pol, c)
  else if tag == 2 then
    if bits.headD false then (none, rightChildPos tokens pos, w, pol, c)
    else (none, pos + 1, w, !pol, c)
  else if tag == 3 || tag == 4 || tag == 5 || tag == 6 || tag == 7 then
    let u := GeneralizedGeography.choice (bits.take n)
    let acc : Bool :=
      if decide (u < n) then
        if tag == 3 then mcCapSubEdge M A₀ S₁ c t.2.1 w u
        else if tag == 4 then
          let G := t.2.1 :: t.2.2.2
          let adj := (List.range (n * n)).map fun p =>
            G.any fun a => mcCapSubEdge M A₀ S₁ c a (p / n) (p % n)
          (transClosure n adj).getD (w * n + u) false
        else if tag == 5 then (t.2.1 :: t.2.2.2).all fun a => mcCapSubEdge M A₀ S₁ c a w u
        else if tag == 6 then (t.2.1 :: t.2.2.2).any fun a => mcCapSubEdge M A₀ S₁ c a w u
        else mcFieldSubEdge M A₀ S₁ c (t.2.1 :: t.2.2.2) w u
      else false
    if acc then (none, pos + 1, u, pol, c) else (some pol, pos, w, pol, c)
  else if tag == 8 || tag == 9 || tag == 10 || tag == 11 then
    (none, pos + 1, w, pol, mcUpdateCap A₀ S₁ c t [])
  else if tag == 12 || tag == 13 || tag == 14 then
    let Sbits := bits.take W
    if Sbits.any id then (none, pos + 1, w, pol, mcUpdateCap A₀ S₁ c t Sbits)
    else (some pol, pos, w, pol, c)
  else (some false, pos, w, pol, c)

/-- Process one `2 * B`-bit block in the Hintikka game. -/
@[expose]
def mcStepBlock (M : FinModel) (A₀ S₁ : List ℕ) (tokens : List FinToken) (B : ℕ)
    (st : MCPlay) (block : List Bool) : MCPlay :=
  if st.1.isSome then st
  else
    let pos := st.2.1
    let w := st.2.2.1
    let pol := st.2.2.2.1
    let c := st.2.2.2.2
    mcNextMove M A₀ S₁ tokens pos w pol c
      (GeneralizedGeography.moverBits B (mcActivePlayer tokens pos pol) block)

/-- Bit width of one player's move block. -/
@[expose]
def mcBlockWidth (x : ModelCheckingInstance) : ℕ :=
  (x.model.numWorlds + 1) + mcPoolWidth (mcSkillPool x.model x.formula)

/-- Number of alternating rounds sufficient to evaluate `x.formula`. -/
@[expose]
def mcRounds (x : ModelCheckingInstance) : ℕ :=
  x.formula.tokens.length + 1

/-- Polynomial-time Hintikka game verifier for `ModelChecking ops`. -/
@[expose]
def mcVerifier (ops : Finset Op) (p : ModelCheckingInstance × List Bool) : Bool :=
  let x := p.1
  let M := x.model
  let φ := x.formula
  if decide (x.world < M.numWorlds + 1) && φ.tokens.all (fun t => mcTagOk ops t.1) then
    let A₀ := mcAgentPool M φ
    let S₁ := mcSkillPool M φ
    let B := mcBlockWidth x
    let R := mcRounds x
    let bs := GeneralizedGeography.blocks B R p.2
    let init : MCPlay := (none, 0, min x.world M.numWorlds, true, mcInitCapBits A₀ S₁ M)
    (bs.foldl (mcStepBlock M A₀ S₁ φ.tokens B) init).1.getD false
  else false

theorem mcPoolWidth_eq_add_two (S₁ : List ℕ) : mcPoolWidth S₁ = S₁.length + 2 := rfl

theorem mcBlockWidth_eq_add (x : ModelCheckingInstance) :
    mcBlockWidth x = (x.model.numWorlds + 1) + mcPoolWidth (mcSkillPool x.model x.formula) := rfl

theorem mcRounds_eq_succ (x : ModelCheckingInstance) :
    mcRounds x = x.formula.tokens.length + 1 := rfl

theorem mcSkillPool_eq_append (M : FinModel) (φ : FinFormula) :
    mcSkillPool M φ =
      (M.edges.flatMap fun t => t.2.2) ++ M.caps.flatMap Prod.snd ++
        φ.tokens.flatMap mcTokenSkills := rfl

theorem mcTokenAgents_eq_match (t : FinToken) :
    mcTokenAgents t = match t.1.val with
      | 3 | 12 | 13 | 14 => [t.2.1]
      | 4 | 5 | 6 | 7 => t.2.1 :: t.2.2.2
      | 8 | 9 | 10 => [t.2.2.1]
      | 11 => [t.2.1, t.2.2.1]
      | _ => [] := rfl

theorem mcTokenSkills_eq_match (t : FinToken) :
    mcTokenSkills t = match t.1.val with
      | 8 | 9 | 10 => t.2.1 :: t.2.2.2
      | _ => [] := rfl

theorem mcInitCapBits_eq_map (A₀ S₁ : List ℕ) (M : FinModel) :
    mcInitCapBits A₀ S₁ M =
      (List.range (A₀.length * mcPoolWidth S₁)).map fun pos =>
        let i := pos / mcPoolWidth S₁
        let k := pos % mcPoolWidth S₁
        if decide (k < S₁.length) then
          M.caps.any fun p => p.1 == A₀.getD i 0 && p.2.contains (S₁.getD k 0)
        else false := rfl

theorem mcGetCapBit_eq_ite (A₀ S₁ : List ℕ) (c : List Bool) (a k : ℕ) :
    mcGetCapBit A₀ S₁ c a k =
      if decide (a ∈ A₀) then c.getD (A₀.idxOf a * mcPoolWidth S₁ + k) false else false := rfl

theorem mcEdgeContains_eq_any (M : FinModel) (w u s : ℕ) :
    mcEdgeContains M w u s = M.edges.any fun t =>
      ((t.1 == w && t.2.1 == u) || (t.1 == u && t.2.1 == w)) && t.2.2.contains s := rfl

theorem mcCapSubEdge_eq_all (M : FinModel) (A₀ S₁ : List ℕ) (c : List Bool) (a w u : ℕ) :
    mcCapSubEdge M A₀ S₁ c a w u =
      (List.range (mcPoolWidth S₁)).all fun k =>
        !(mcGetCapBit A₀ S₁ c a k) ||
          (decide (k < S₁.length) && mcEdgeContains M w u (S₁.getD k 0)) := rfl

theorem mcFieldSubEdge_eq_all (M : FinModel) (A₀ S₁ : List ℕ) (c : List Bool)
    (G : List ℕ) (w u : ℕ) :
    mcFieldSubEdge M A₀ S₁ c G w u =
      (List.range (mcPoolWidth S₁)).all fun k =>
        !(G.all fun a => mcGetCapBit A₀ S₁ c a k) ||
          (decide (k < S₁.length) && mcEdgeContains M w u (S₁.getD k 0)) := rfl

theorem bitInS_eq_ite (S₁ : List ℕ) (Sbits : List Bool) (k : ℕ) :
    bitInS S₁ Sbits k =
      if decide (k < S₁.length) then
        (List.range S₁.length).any fun j => Sbits.getD j false && (S₁.getD j 0 == S₁.getD k 0)
      else Sbits.getD k false := rfl

theorem rightChildPos_eq_foldl (tokens : List FinToken) (pos : ℕ) :
    rightChildPos tokens pos =
      ((tokens.drop (pos + 1)).foldl
        (fun (acc : ℕ × ℕ) (t : FinToken) =>
          if acc.1 == 0 then acc
          else
            let tag := t.1.val
            let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
            (rem', acc.2 + 1))
        (1, pos + 1)).2 := rfl

theorem mcUpdateCap_eq_map (A₀ S₁ : List ℕ) (c : List Bool) (t : FinToken) (Sbits : List Bool) :
    mcUpdateCap A₀ S₁ c t Sbits =
      let W := mcPoolWidth S₁
      let tag := t.1.val
      let target := if tag == 12 || tag == 13 || tag == 14 then t.2.1 else t.2.2.1
      let S := t.2.1 :: t.2.2.2
      (List.range (A₀.length * W)).map fun pos =>
        let i := pos / W
        let k := pos % W
        if A₀.getD i 0 == target then
          if tag == 8 then
            c.getD pos false || (decide (k < S₁.length) && S.contains (S₁.getD k 0))
          else if tag == 9 then
            c.getD pos false && !(decide (k < S₁.length) && S.contains (S₁.getD k 0))
          else if tag == 10 then
            decide (k < S₁.length) && S.contains (S₁.getD k 0)
          else if tag == 11 then
            mcGetCapBit A₀ S₁ c t.2.1 k
          else if tag == 12 then
            c.getD pos false || bitInS S₁ Sbits k
          else if tag == 13 then
            c.getD pos false && !(bitInS S₁ Sbits k)
          else if tag == 14 then
            bitInS S₁ Sbits k
          else c.getD pos false
        else c.getD pos false := rfl

theorem mcActivePlayer_eq_ite (tokens : List FinToken) (pos : ℕ) (pol : Bool) :
    mcActivePlayer tokens pos pol =
      if (tokens.getD pos (0, 0, 0, [])).1.val == 2 then pol else !pol := rfl

theorem mcNextMove_eq_ite (M : FinModel) (A₀ S₁ : List ℕ) (tokens : List FinToken)
    (pos w : ℕ) (pol : Bool) (c bits : List Bool) :
    mcNextMove M A₀ S₁ tokens pos w pol c bits =
      let n := M.numWorlds + 1
      let W := mcPoolWidth S₁
      let t := tokens.getD pos (0, 0, 0, [])
      let tag := t.1.val
      if tag == 0 then
        let holds := M.vals.any fun p => p.1 == w && p.2.contains t.2.1
        (some (holds == pol), pos, w, pol, c)
      else if tag == 1 then
        (none, pos + 1, w, !pol, c)
      else if tag == 2 then
        if bits.headD false then (none, rightChildPos tokens pos, w, pol, c)
        else (none, pos + 1, w, !pol, c)
      else if tag == 3 || tag == 4 || tag == 5 || tag == 6 || tag == 7 then
        let u := GeneralizedGeography.choice (bits.take n)
        let acc : Bool :=
          if decide (u < n) then
            if tag == 3 then mcCapSubEdge M A₀ S₁ c t.2.1 w u
            else if tag == 4 then
              let G := t.2.1 :: t.2.2.2
              let adj := (List.range (n * n)).map fun p =>
                G.any fun a => mcCapSubEdge M A₀ S₁ c a (p / n) (p % n)
              (transClosure n adj).getD (w * n + u) false
            else if tag == 5 then (t.2.1 :: t.2.2.2).all fun a => mcCapSubEdge M A₀ S₁ c a w u
            else if tag == 6 then (t.2.1 :: t.2.2.2).any fun a => mcCapSubEdge M A₀ S₁ c a w u
            else mcFieldSubEdge M A₀ S₁ c (t.2.1 :: t.2.2.2) w u
          else false
        if acc then (none, pos + 1, u, pol, c) else (some pol, pos, w, pol, c)
      else if tag == 8 || tag == 9 || tag == 10 || tag == 11 then
        (none, pos + 1, w, pol, mcUpdateCap A₀ S₁ c t [])
      else if tag == 12 || tag == 13 || tag == 14 then
        let Sbits := bits.take W
        if Sbits.any id then (none, pos + 1, w, pol, mcUpdateCap A₀ S₁ c t Sbits)
        else (some pol, pos, w, pol, c)
      else (some false, pos, w, pol, c) := rfl

theorem mcStepBlock_eq_ite (M : FinModel) (A₀ S₁ : List ℕ) (tokens : List FinToken) (B : ℕ)
    (st : MCPlay) (block : List Bool) :
    mcStepBlock M A₀ S₁ tokens B st block =
      if st.1.isSome then st
      else
        mcNextMove M A₀ S₁ tokens st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
          (GeneralizedGeography.moverBits B (mcActivePlayer tokens st.2.1 st.2.2.2.1) block) :=
  rfl

theorem mcVerifier_eq_ite (ops : Finset Op) (p : ModelCheckingInstance × List Bool) :
    mcVerifier ops p =
      let x := p.1
      let M := x.model
      let φ := x.formula
      if decide (x.world < M.numWorlds + 1) && φ.tokens.all (fun t => mcTagOk ops t.1) then
        let A₀ := mcAgentPool M φ
        let S₁ := mcSkillPool M φ
        let B := mcBlockWidth x
        let R := mcRounds x
        let bs := GeneralizedGeography.blocks B R p.2
        let init : MCPlay := (none, 0, min x.world M.numWorlds, true, mcInitCapBits A₀ S₁ M)
        (bs.foldl (mcStepBlock M A₀ S₁ φ.tokens B) init).1.getD false
      else false := rfl

/-! ### Polynomial-time computability of `mcVerifier` -/

section PolyTime

private abbrev encVerifierIn : ModelCheckingInstance × List Bool ↪ List Bool :=
  encPair encModelCheckingInstance encBits

private abbrev encMCPlay : MCPlay ↪ List Bool :=
  encPair (encOption encBool)
    (encPair encUnary (encPair encUnary (encPair encBool encBits)))

private theorem computableInPolyTime_listContains {α : Type} {encIn : α ↪ List Bool}
    {l : α → List ℕ} {x : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => (l a).contains (x a)) encIn encBool := by
  have h : ComputableInPolyTime (fun a => (l a).any (fun y => y == x a)) encIn encBool :=
    anyWithInput hl (ComputableInPolyTime.beq (snd _ _) (hx.comp (fst _ _)))
  refine h.of_enc_eq fun a => congrArg encBool ?_
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.any_eq_true, beq_iff_eq, exists_eq_right]

private theorem computableInPolyTime_mcTokenAgents :
    ComputableInPolyTime mcTokenAgents FinFormula.encFinToken (encList encNat) := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun tag (t : FinToken) => mcTokenAgents (tag, t.2))
    (fst _ _) fun tag => ?_
  fin_cases tag <;> simp only [mcTokenAgents] <;> fun_prop

private theorem computableInPolyTime_mcTokenSkills :
    ComputableInPolyTime mcTokenSkills FinFormula.encFinToken (encList encNat) := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun tag (t : FinToken) => mcTokenSkills (tag, t.2))
    (fst _ _) fun tag => ?_
  fin_cases tag <;> simp only [mcTokenSkills] <;> fun_prop

attribute [local fun_prop] computableInPolyTime_mcTokenAgents computableInPolyTime_mcTokenSkills
  computableInPolyTime_transClosure computableInPolyTime_listContains

private theorem computableInPolyTime_mcAgentPool :
    ComputableInPolyTime (fun x : ModelCheckingInstance => mcAgentPool x.model x.formula)
      encModelCheckingInstance (encList encNat) := by
  unfold mcAgentPool; fun_prop

private theorem computableInPolyTime_mcSkillPool :
    ComputableInPolyTime (fun x : ModelCheckingInstance => mcSkillPool x.model x.formula)
      encModelCheckingInstance (encList encNat) := by
  unfold mcSkillPool; fun_prop

attribute [local fun_prop] computableInPolyTime_mcAgentPool computableInPolyTime_mcSkillPool

private theorem computableInPolyTime_mcInitCapBits :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × FinModel => mcInitCapBits p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encFinModel) encBits := by
  let PT := (List ℕ × List ℕ) × FinModel
  let P : PT ↪ List Bool := encPair (encPair (encList encNat) (encList encNat)) encFinModel
  have hA : ComputableInPolyTime (fun p : PT => p.1.1) P (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : PT => p.1.2) P (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hW : ComputableInPolyTime (fun p : PT => mcPoolWidth p.1.2) P encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  have hlen : ComputableInPolyTime (fun p : PT => p.1.1.length * mcPoolWidth p.1.2) P encUnary :=
    unary_mul.comp (((length_list _).comp hA).prod hW)
  have hlist : ComputableInPolyTime
      (fun p : PT => mcInitCapBits p.1.1 p.1.2 p.2) P (encList encBool) := by
    unfold mcInitCapBits
    refine mapWithInput (range.comp hlen) ?_
    have hW' : ComputableInPolyTime (fun q : PT × ℕ => mcPoolWidth q.1.1.2)
        (encPair P encUnary) encUnary := hW.comp (fst _ _)
    have hSlen' : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.length)
        (encPair P encUnary) encUnary := (length_list _).comp (hS.comp (fst _ _))
    have hk : ComputableInPolyTime (fun q : PT × ℕ => q.2 % mcPoolWidth q.1.1.2)
        (encPair P encUnary) encUnary := unary_mod' (snd _ _) hW'
    have hi : ComputableInPolyTime (fun q : PT × ℕ => q.2 / mcPoolWidth q.1.1.2)
        (encPair P encUnary) encUnary := unary_div' (snd _ _) hW'
    have ha : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.1.getD (q.2 / mcPoolWidth q.1.1.2) 0)
        (encPair P encUnary) encNat := listGetDWithInput (hA.comp (fst _ _)) hi 0
    have hs : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.getD (q.2 % mcPoolWidth q.1.1.2) 0)
        (encPair P encUnary) encNat := listGetDWithInput (hS.comp (fst _ _)) hk 0
    have hcaps : ComputableInPolyTime (fun q : PT × ℕ => q.1.2.caps)
        (encPair P encUnary) (encList (encPair encNat (encList encNat))) :=
      encFinModel_caps_polyTime ((snd _ _).comp (fst _ _))
    have hany : ComputableInPolyTime
        (fun q : PT × ℕ => q.1.2.caps.any fun p =>
          p.1 == q.1.1.1.getD (q.2 / mcPoolWidth q.1.1.2) 0 &&
            p.2.contains (q.1.1.2.getD (q.2 % mcPoolWidth q.1.1.2) 0))
        (encPair P encUnary) encBool :=
      anyWithInput hcaps
        (bool_and.comp
          ((ComputableInPolyTime.beq ((fst _ _).comp (snd _ _)) (ha.comp (fst _ _))).prod
            (computableInPolyTime_listContains ((snd _ _).comp (snd _ _)) (hs.comp (fst _ _)))))
    exact (unary_lt' hk hSlen').ite' hany (const false)
  exact ComputableInPolyTime.listToBits.comp hlist

private theorem computableInPolyTime_mcGetCapBit {α : Type} {encIn : α ↪ List Bool}
    {A₀ S₁ : α → List ℕ} {c : α → List Bool} {a k : α → ℕ}
    (hA : ComputableInPolyTime A₀ encIn (encList encNat))
    (hS : ComputableInPolyTime S₁ encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => mcGetCapBit (A₀ x) (S₁ x) (c x) (a x) (k x)) encIn encBool := by
  unfold mcGetCapBit mcPoolWidth
  have hmem : ComputableInPolyTime (fun x => decide (a x ∈ A₀ x)) encIn encBool := by
    have hpred : ComputableInPolyTime (fun q : α × ℕ => q.2 == a q.1)
        (encPair encIn encNat) encBool :=
      ComputableInPolyTime.beq (snd _ _) (ha.comp (fst _ _))
    have hany := anyWithInput (test := fun x y => y == a x) hA hpred
    refine hany.of_enc_eq fun x => congrArg encBool ?_
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp only [beq_iff_eq, exists_eq_right]
  have hidx : ComputableInPolyTime (fun x => (A₀ x).idxOf (a x)) encIn encUnary :=
    idxOfWithInput hA ha
  have hW : ComputableInPolyTime (fun x => (S₁ x).length + 2) encIn encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  have hpos : ComputableInPolyTime (fun x => (A₀ x).idxOf (a x) * ((S₁ x).length + 2) + k x)
      encIn encUnary := unary_add.comp ((unary_mul.comp (hidx.prod hW)).prod hk)
  exact hmem.ite' (bitsGetDWithInput hc hpos false) (const false)

private theorem computableInPolyTime_mcEdgeContains {α : Type} {encIn : α ↪ List Bool}
    {M : α → FinModel} {w u s : α → ℕ}
    (hM : ComputableInPolyTime M encIn encFinModel)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => mcEdgeContains (M x) (w x) (u x) (s x)) encIn encBool := by
  unfold mcEdgeContains
  have hw' := unary_to_binary.comp hw
  have hu' := unary_to_binary.comp hu
  let Q := encPair encIn (encPair encNat (encPair encNat (encList encNat)))
  refine anyWithInput (encFinModel_edges_polyTime hM) ?_
  have ht1 : ComputableInPolyTime (fun q : α × (ℕ × ℕ × List ℕ) => q.2.1) Q encNat :=
    (fst _ _).comp (snd _ _)
  have ht21 : ComputableInPolyTime (fun q : α × (ℕ × ℕ × List ℕ) => q.2.2.1) Q encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have ht22 : ComputableInPolyTime (fun q : α × (ℕ × ℕ × List ℕ) => q.2.2.2) Q (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  exact bool_and.comp
    ((bool_or.comp
      ((bool_and.comp
        ((ComputableInPolyTime.beq ht1 (hw'.comp (fst _ _))).prod
          (ComputableInPolyTime.beq ht21 (hu'.comp (fst _ _))))).prod
        (bool_and.comp
          ((ComputableInPolyTime.beq ht1 (hu'.comp (fst _ _))).prod
            (ComputableInPolyTime.beq ht21 (hw'.comp (fst _ _))))))).prod
      (computableInPolyTime_listContains ht22 (hs.comp (fst _ _))))

private theorem computableInPolyTime_mcCapSubEdge {α : Type} {encIn : α ↪ List Bool}
    {M : α → FinModel} {A₀ S₁ : α → List ℕ} {c : α → List Bool} {a w u : α → ℕ}
    (hM : ComputableInPolyTime M encIn encFinModel)
    (hA : ComputableInPolyTime A₀ encIn (encList encNat))
    (hS : ComputableInPolyTime S₁ encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => mcCapSubEdge (M x) (A₀ x) (S₁ x) (c x) (a x) (w x) (u x))
      encIn encBool := by
  unfold mcCapSubEdge mcPoolWidth
  have hW : ComputableInPolyTime (fun x => (S₁ x).length + 2) encIn encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  refine allWithInput (range.comp hW) ?_
  have hget := computableInPolyTime_mcGetCapBit (hA.comp (fst _ _)) (hS.comp (fst _ _))
    (hc.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _)
  have hlt := unary_lt' (snd _ _) ((length_list _).comp (hS.comp (fst _ _)))
  have hedge := computableInPolyTime_mcEdgeContains (hM.comp (fst _ _)) (hw.comp (fst _ _))
    (hu.comp (fst _ _)) (listGetDWithInput (hS.comp (fst _ _)) (snd _ _) 0)
  exact bool_or.comp ((bool_not.comp hget).prod (bool_and.comp (hlt.prod hedge)))

private theorem computableInPolyTime_mcFieldSubEdge {α : Type} {encIn : α ↪ List Bool}
    {M : α → FinModel} {A₀ S₁ G : α → List ℕ} {c : α → List Bool} {w u : α → ℕ}
    (hM : ComputableInPolyTime M encIn encFinModel)
    (hA : ComputableInPolyTime A₀ encIn (encList encNat))
    (hS : ComputableInPolyTime S₁ encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encBits)
    (hG : ComputableInPolyTime G encIn (encList encNat))
    (hw : ComputableInPolyTime w encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => mcFieldSubEdge (M x) (A₀ x) (S₁ x) (c x) (G x) (w x) (u x))
      encIn encBool := by
  unfold mcFieldSubEdge mcPoolWidth
  have hW : ComputableInPolyTime (fun x => (S₁ x).length + 2) encIn encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  refine allWithInput (range.comp hW) ?_
  have hGcap : ComputableInPolyTime
      (fun q : α × ℕ => (G q.1).all fun a => mcGetCapBit (A₀ q.1) (S₁ q.1) (c q.1) a q.2)
      (encPair encIn encUnary) encBool :=
    allWithInput (hG.comp (fst _ _))
      (computableInPolyTime_mcGetCapBit (hA.comp ((fst _ _).comp (fst _ _)))
        (hS.comp ((fst _ _).comp (fst _ _))) (hc.comp ((fst _ _).comp (fst _ _)))
        (snd _ _) ((snd _ _).comp (fst _ _)))
  have hlt := unary_lt' (snd _ _) ((length_list _).comp (hS.comp (fst _ _)))
  have hedge := computableInPolyTime_mcEdgeContains (hM.comp (fst _ _)) (hw.comp (fst _ _))
    (hu.comp (fst _ _)) (listGetDWithInput (hS.comp (fst _ _)) (snd _ _) 0)
  exact bool_or.comp ((bool_not.comp hGcap).prod (bool_and.comp (hlt.prod hedge)))

private theorem computableInPolyTime_bitInS {α : Type} {encIn : α ↪ List Bool}
    {S₁ : α → List ℕ} {Sbits : α → List Bool} {k : α → ℕ}
    (hS : ComputableInPolyTime S₁ encIn (encList encNat))
    (hSb : ComputableInPolyTime Sbits encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => bitInS (S₁ x) (Sbits x) (k x)) encIn encBool := by
  unfold bitInS
  have hlen : ComputableInPolyTime (fun x => (S₁ x).length) encIn encUnary :=
    (length_list _).comp hS
  have hany : ComputableInPolyTime
      (fun x => (List.range (S₁ x).length).any fun j =>
        (Sbits x).getD j false && ((S₁ x).getD j 0 == (S₁ x).getD (k x) 0))
      encIn encBool :=
    anyWithInput (range.comp hlen)
      (bool_and.comp
        ((bitsGetDWithInput (hSb.comp (fst _ _)) (snd _ _) false).prod
          (ComputableInPolyTime.beq
            (listGetDWithInput (hS.comp (fst _ _)) (snd _ _) 0)
            (listGetDWithInput (hS.comp (fst _ _)) (hk.comp (fst _ _)) 0))))
  exact (unary_lt' hk hlen).ite' hany (bitsGetDWithInput hSb hk false)

private theorem rightChildPos_le (tokens : List FinToken) (pos : ℕ) :
    rightChildPos tokens pos ≤ pos + 1 + tokens.length := by
  have haux : ∀ (l : List FinToken) (acc : ℕ × ℕ),
      (l.foldl
        (fun (acc : ℕ × ℕ) (t : FinToken) =>
          if acc.1 == 0 then acc
          else
            let tag := t.1.val
            let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
            (rem', acc.2 + 1))
        acc).2 ≤ acc.2 + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons t tl ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (if acc.1 == 0 then acc
        else (if t.1.val == 0 then acc.1 - 1 else if t.1.val == 2 then acc.1 + 1 else acc.1,
          acc.2 + 1))
      dsimp only at h ⊢
      split_ifs at h ⊢ <;> omega
  exact (haux (tokens.drop (pos + 1)) (1, pos + 1)).trans (by
    simp only [List.length_drop]; omega)

private theorem computableInPolyTime_rightChildPos :
    ComputableInPolyTime (fun p : List FinToken × ℕ => rightChildPos p.1 p.2)
      (encPair (encList FinFormula.encFinToken) encUnary) encUnary := by
  let stepFn : (List FinToken × ℕ) → (ℕ × ℕ) → FinToken → ℕ × ℕ := fun _ acc t =>
    if acc.1 == 0 then acc
    else
      let tag := t.1.val
      let rem' := if tag == 0 then acc.1 - 1 else if tag == 2 then acc.1 + 1 else acc.1
      (rem', acc.2 + 1)
  have hstep : ComputableInPolyTime
      (fun q : ((List FinToken × ℕ) × (ℕ × ℕ)) × FinToken => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList FinFormula.encFinToken) encUnary)
        (encPair encUnary encUnary)) FinFormula.encFinToken)
      (encPair encUnary encUnary) := by
    let QT := ((List FinToken × ℕ) × (ℕ × ℕ)) × FinToken
    let Q : QT ↪ List Bool := encPair (encPair (encPair (encList FinFormula.encFinToken) encUnary)
      (encPair encUnary encUnary)) FinFormula.encFinToken
    have ha1 : ComputableInPolyTime (fun q : QT => q.1.2.1) Q encUnary :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have ha2 : ComputableInPolyTime (fun q : QT => q.1.2.2) Q encUnary :=
      (snd _ _).comp ((snd _ _).comp (fst _ _))
    have htag : ComputableInPolyTime (fun q : QT => q.2.1.val) Q encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
        Fin.val).comp ((fst _ _).comp (snd _ _))
    have hrem : ComputableInPolyTime
        (fun q : QT => if q.2.1.val == 0 then q.1.2.1 - 1
          else if q.2.1.val == 2 then q.1.2.1 + 1 else q.1.2.1) Q encUnary :=
      (ComputableInPolyTime.beq htag (const 0)).ite' (unary_sub.comp (ha1.prod (const 1)))
        ((ComputableInPolyTime.beq htag (const 2)).ite'
          (unary_add.comp (ha1.prod (const 1))) ha1)
    exact (ComputableInPolyTime.beq ha1 (const 0)).ite'
      ((snd _ _).comp (fst _ _)) (hrem.prod (unary_add.comp (ha2.prod (const 1))))
  have hB : PolyBounded (fun p : List FinToken × ℕ =>
        (encPair (encList FinFormula.encFinToken) encUnary p).length)
      (fun p => 2 * (1 + p.1.length) + 1 + (p.2 + 1 + p.1.length)) := by
    have hL : PolyBounded (fun p : List FinToken × ℕ =>
          (encPair (encList FinFormula.encFinToken) encUnary p).length)
        (fun p => p.1.length) :=
      ((length_list _).comp (fst _ _)).polyBounded
    have hP : PolyBounded (fun p : List FinToken × ℕ =>
          (encPair (encList FinFormula.encFinToken) encUnary p).length)
        (fun p => p.2) := (ComputableInPolyTime.snd _ _).polyBounded
    exact (((PolyBounded.const 2).mul ((PolyBounded.const 1).add hL)).add
      (PolyBounded.const 1)).add ((hP.add (PolyBounded.const 1)).add hL)
  have hfold : ComputableInPolyTime
      (fun p : List FinToken × ℕ => (p.1.drop (p.2 + 1)).foldl (stepFn p) (1, p.2 + 1))
      (encPair (encList FinFormula.encFinToken) encUnary) (encPair encUnary encUnary) := by
    refine ComputableInPolyTime.foldlWith
      (par := id) (list := fun p : List FinToken × ℕ => p.1.drop (p.2 + 1))
      (init := fun p : List FinToken × ℕ => (1, p.2 + 1)) (step := stepFn)
      id' (listDropWithInput (fst _ _) (unary_add.comp ((snd _ _).prod (const 1))))
      ((const 1).prod (unary_add.comp ((snd _ _).prod (const 1)))) hstep hB fun p i _ => ?_
    have hinv : ∀ (l : List FinToken) (acc : ℕ × ℕ),
        (l.foldl (stepFn p) acc).1 ≤ acc.1 + l.length ∧
        (l.foldl (stepFn p) acc).2 ≤ acc.2 + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons t tl ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        obtain ⟨h1, h2⟩ := ih (stepFn p acc t)
        dsimp only [stepFn] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
    obtain ⟨h1, h2⟩ := hinv ((p.1.drop (p.2 + 1)).take i) (1, p.2 + 1)
    have hlen : ((p.1.drop (p.2 + 1)).take i).length ≤ p.1.length :=
      (List.length_take_le' _ _).trans (by simp only [List.length_drop]; omega)
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    dsimp only [id]
    omega
  unfold rightChildPos
  exact (ComputableInPolyTime.snd encUnary encUnary).comp hfold

attribute [local fun_prop] computableInPolyTime_rightChildPos computableInPolyTime_mcInitCapBits

private theorem computableInPolyTime_mcUpdateCap :
    ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × List Bool) × FinToken) × List Bool =>
        mcUpdateCap p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        FinFormula.encFinToken) encBits) encBits := by
  let PT := (((List ℕ × List ℕ) × List Bool) × FinToken) × List Bool
  let P : PT ↪ List Bool :=
    encPair (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
      FinFormula.encFinToken) encBits
  have hA : ComputableInPolyTime (fun p : PT => p.1.1.1.1) P (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hS : ComputableInPolyTime (fun p : PT => p.1.1.1.2) P (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hc : ComputableInPolyTime (fun p : PT => p.1.1.2) P encBits :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have ht : ComputableInPolyTime (fun p : PT => p.1.2) P FinFormula.encFinToken :=
    (snd _ _).comp (fst _ _)
  have hSb : ComputableInPolyTime (fun p : PT => p.2) P encBits := snd _ _
  have hW : ComputableInPolyTime (fun p : PT => mcPoolWidth p.1.1.1.2) P encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  have hlen : ComputableInPolyTime
      (fun p : PT => p.1.1.1.1.length * mcPoolWidth p.1.1.1.2) P encUnary :=
    unary_mul.comp (((length_list _).comp hA).prod hW)
  have hlist : ComputableInPolyTime
      (fun p : PT => mcUpdateCap p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) P (encList encBool) := by
    unfold mcUpdateCap
    refine mapWithInput (range.comp hlen) ?_
    let Q := encPair P encUnary
    have hA' := hA.comp (fst P encUnary)
    have hS' := hS.comp (fst P encUnary)
    have hc' := hc.comp (fst P encUnary)
    have ht' := ht.comp (fst P encUnary)
    have hSb' := hSb.comp (fst P encUnary)
    have hW' := hW.comp (fst P encUnary)
    have htag : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.1.val) Q encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
        Fin.val).comp ((fst _ _).comp ht')
    have ht21 : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.2.1) Q encNat :=
      (fst _ _).comp ((snd _ _).comp ht')
    have ht221 : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.2.2.1) Q encNat :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht'))
    have ht222 : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.2.2.2.2) Q (encList encNat) :=
      (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht'))
    have htarget : ComputableInPolyTime
        (fun q : PT × ℕ =>
          if q.1.1.2.1.val == 12 || q.1.1.2.1.val == 13 || q.1.1.2.1.val == 14 then q.1.1.2.2.1
          else q.1.1.2.2.2.1) Q encNat :=
      (bool_or.comp ((bool_or.comp ((ComputableInPolyTime.beq htag (const 12)).prod
        (ComputableInPolyTime.beq htag (const 13)))).prod
        (ComputableInPolyTime.beq htag (const 14)))).ite' ht21 ht221
    have hi : ComputableInPolyTime (fun q : PT × ℕ => q.2 / mcPoolWidth q.1.1.1.1.2) Q encUnary :=
      unary_div' (snd _ _) hW'
    have hk : ComputableInPolyTime (fun q : PT × ℕ => q.2 % mcPoolWidth q.1.1.1.1.2) Q encUnary :=
      unary_mod' (snd _ _) hW'
    have hgetC : ComputableInPolyTime (fun q : PT × ℕ => q.1.1.1.2.getD q.2 false) Q encBool :=
      bitsGetDWithInput hc' (snd _ _) false
    have hcond : ComputableInPolyTime
        (fun q : PT × ℕ =>
          q.1.1.1.1.1.getD (q.2 / mcPoolWidth q.1.1.1.1.2) 0 ==
            (if q.1.1.2.1.val == 12 || q.1.1.2.1.val == 13 || q.1.1.2.1.val == 14 then q.1.1.2.2.1
             else q.1.1.2.2.2.1)) Q encBool :=
      ComputableInPolyTime.beq (listGetDWithInput hA' hi 0) htarget
    have hinS : ComputableInPolyTime
        (fun q : PT × ℕ =>
          decide (q.2 % mcPoolWidth q.1.1.1.1.2 < q.1.1.1.1.2.length) &&
            (q.1.1.2.2.1 :: q.1.1.2.2.2.2).contains
              (q.1.1.1.1.2.getD (q.2 % mcPoolWidth q.1.1.1.1.2) 0)) Q encBool :=
      bool_and.comp
        ((unary_lt' hk ((length_list _).comp hS')).prod
          (computableInPolyTime_listContains
            ((ComputableInPolyTime.cons encNat).comp (ht21.prod ht222))
            (listGetDWithInput hS' hk 0)))
    have hbitS : ComputableInPolyTime
        (fun q : PT × ℕ => bitInS q.1.1.1.1.2 q.1.2 (q.2 % mcPoolWidth q.1.1.1.1.2)) Q encBool :=
      computableInPolyTime_bitInS hS' hSb' hk
    have hlearn : ComputableInPolyTime
        (fun q : PT × ℕ =>
          mcGetCapBit q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.2.1
            (q.2 % mcPoolWidth q.1.1.1.1.2)) Q encBool :=
      computableInPolyTime_mcGetCapBit hA' hS' hc' ht21 hk
    have h14 := (ComputableInPolyTime.beq htag (const 14)).ite' hbitS hgetC
    have h13 := (ComputableInPolyTime.beq htag (const 13)).ite'
      (bool_and.comp (hgetC.prod (bool_not.comp hbitS))) h14
    have h12 := (ComputableInPolyTime.beq htag (const 12)).ite'
      (bool_or.comp (hgetC.prod hbitS)) h13
    have h11 := (ComputableInPolyTime.beq htag (const 11)).ite' hlearn h12
    have h10 := (ComputableInPolyTime.beq htag (const 10)).ite' hinS h11
    have h9 := (ComputableInPolyTime.beq htag (const 9)).ite'
      (bool_and.comp (hgetC.prod (bool_not.comp hinS))) h10
    have h8 := (ComputableInPolyTime.beq htag (const 8)).ite'
      (bool_or.comp (hgetC.prod hinS)) h9
    exact hcond.ite' h8 hgetC
  exact ComputableInPolyTime.listToBits.comp hlist

attribute [local fun_prop] computableInPolyTime_mcUpdateCap

private theorem computableInPolyTime_bitsChoice {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun x => GeneralizedGeography.choice (f x)) encIn encUnary :=
  (idxOfWithInput bitsToList (const true)).comp hf

private theorem computableInPolyTime_bitsAnyId {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun x => (f x).any id) encIn encBool :=
  (anyWithInput (test := fun _ b => id b) bitsToList (snd _ _)).comp hf

private abbrev Acc4In : Type :=
  ((FinModel × (List ℕ × List ℕ)) × List ℕ) × ((ℕ × ℕ) × List Bool)

private abbrev encAcc4In : Acc4In ↪ List Bool :=
  encPair (encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
    (encList encNat)) (encPair (encPair encUnary encUnary) encBits)

private theorem computableInPolyTime_mcNextMove_acc4 :
    ComputableInPolyTime
      (fun p : Acc4In =>
        (transClosure (p.1.1.1.numWorlds + 1)
          ((List.range ((p.1.1.1.numWorlds + 1) * (p.1.1.1.numWorlds + 1))).map fun q =>
            p.1.2.any fun a => mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a
              (q / (p.1.1.1.numWorlds + 1)) (q % (p.1.1.1.numWorlds + 1)))).getD
          (p.2.1.1 * (p.1.1.1.numWorlds + 1) + p.2.1.2) false)
      encAcc4In encBool := by
  have hM : ComputableInPolyTime (fun p : Acc4In => p.1.1.1) encAcc4In encFinModel :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hA : ComputableInPolyTime (fun p : Acc4In => p.1.1.2.1) encAcc4In (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hS : ComputableInPolyTime (fun p : Acc4In => p.1.1.2.2) encAcc4In (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hG : ComputableInPolyTime (fun p : Acc4In => p.1.2) encAcc4In (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : Acc4In => p.2.1.1) encAcc4In encUnary :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hu : ComputableInPolyTime (fun p : Acc4In => p.2.1.2) encAcc4In encUnary :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hc : ComputableInPolyTime (fun p : Acc4In => p.2.2) encAcc4In encBits :=
    (snd _ _).comp (snd _ _)
  have hn : ComputableInPolyTime (fun p : Acc4In => p.1.1.1.numWorlds + 1) encAcc4In encUnary :=
    unary_add.comp ((encFinModel_numWorlds_polyTime hM).prod (const 1))
  have hadj : ComputableInPolyTime
      (fun p : Acc4In =>
        (List.range ((p.1.1.1.numWorlds + 1) * (p.1.1.1.numWorlds + 1))).map fun q =>
          p.1.2.any fun a => mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a
            (q / (p.1.1.1.numWorlds + 1)) (q % (p.1.1.1.numWorlds + 1)))
      encAcc4In encBits :=
    ComputableInPolyTime.listToBits.comp
      (mapWithInput (range.comp (unary_mul.comp (hn.prod hn)))
        (anyWithInput (hG.comp (fst _ _))
          (computableInPolyTime_mcCapSubEdge
            (hM.comp ((fst _ _).comp (fst _ _)))
            (hA.comp ((fst _ _).comp (fst _ _)))
            (hS.comp ((fst _ _).comp (fst _ _)))
            (hc.comp ((fst _ _).comp (fst _ _)))
            (snd _ _)
            (unary_div' ((snd _ _).comp (fst _ _)) (hn.comp ((fst _ _).comp (fst _ _))))
            (unary_mod' ((snd _ _).comp (fst _ _)) (hn.comp ((fst _ _).comp (fst _ _)))))))
  exact bitsGetDWithInput (computableInPolyTime_transClosure.comp (hn.prod hadj))
    (unary_add.comp ((unary_mul.comp (hw.prod hn)).prod hu)) false

private abbrev AccIn : Type :=
  ((FinModel × (List ℕ × List ℕ)) × FinToken) × ((ℕ × ℕ) × List Bool)

private abbrev encAccIn : AccIn ↪ List Bool :=
  encPair (encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
    FinFormula.encFinToken) (encPair (encPair encUnary encUnary) encBits)

private theorem computableInPolyTime_mcNextMove_acc :
    ComputableInPolyTime
      (fun p : AccIn =>
        if decide (p.2.1.2 < p.1.1.1.numWorlds + 1) then
          if p.1.2.1.val == 3 then
            mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 p.1.2.2.1 p.2.1.1 p.2.1.2
          else if p.1.2.1.val == 4 then
            (transClosure (p.1.1.1.numWorlds + 1)
              ((List.range ((p.1.1.1.numWorlds + 1) * (p.1.1.1.numWorlds + 1))).map fun q =>
                (p.1.2.2.1 :: p.1.2.2.2.2).any fun a =>
                  mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a
                    (q / (p.1.1.1.numWorlds + 1)) (q % (p.1.1.1.numWorlds + 1)))).getD
              (p.2.1.1 * (p.1.1.1.numWorlds + 1) + p.2.1.2) false
          else if p.1.2.1.val == 5 then
            (p.1.2.2.1 :: p.1.2.2.2.2).all fun a =>
              mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a p.2.1.1 p.2.1.2
          else if p.1.2.1.val == 6 then
            (p.1.2.2.1 :: p.1.2.2.2.2).any fun a =>
              mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a p.2.1.1 p.2.1.2
          else
            mcFieldSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2
              (p.1.2.2.1 :: p.1.2.2.2.2) p.2.1.1 p.2.1.2
        else false)
      encAccIn encBool := by
  have hM : ComputableInPolyTime (fun p : AccIn => p.1.1.1) encAccIn encFinModel :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hA : ComputableInPolyTime (fun p : AccIn => p.1.1.2.1) encAccIn (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hS : ComputableInPolyTime (fun p : AccIn => p.1.1.2.2) encAccIn (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have ht : ComputableInPolyTime (fun p : AccIn => p.1.2) encAccIn FinFormula.encFinToken :=
    (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : AccIn => p.2.1.1) encAccIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hu : ComputableInPolyTime (fun p : AccIn => p.2.1.2) encAccIn encUnary :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hc : ComputableInPolyTime (fun p : AccIn => p.2.2) encAccIn encBits :=
    (snd _ _).comp (snd _ _)
  have hn : ComputableInPolyTime (fun p : AccIn => p.1.1.1.numWorlds + 1) encAccIn encUnary :=
    unary_add.comp ((encFinModel_numWorlds_polyTime hM).prod (const 1))
  have htag : ComputableInPolyTime (fun p : AccIn => p.1.2.1.val) encAccIn encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
      Fin.val).comp ((fst _ _).comp ht)
  have ht21 : ComputableInPolyTime (fun p : AccIn => p.1.2.2.1) encAccIn encNat :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hG : ComputableInPolyTime (fun p : AccIn => p.1.2.2.1 :: p.1.2.2.2.2) encAccIn
      (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (ht21.prod ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht))))
  have hacc3 := computableInPolyTime_mcCapSubEdge hM hA hS hc ht21 hw hu
  have hacc4 := computableInPolyTime_mcNextMove_acc4.comp
    ((((hM.prod (hA.prod hS)).prod hG)).prod ((hw.prod hu).prod hc))
  have hacc5 := allWithInput
    (test := fun p a => mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a p.2.1.1 p.2.1.2) hG
    (computableInPolyTime_mcCapSubEdge (hM.comp (fst _ _)) (hA.comp (fst _ _))
      (hS.comp (fst _ _)) (hc.comp (fst _ _)) (snd _ _) (hw.comp (fst _ _)) (hu.comp (fst _ _)))
  have hacc6 := anyWithInput
    (test := fun p a => mcCapSubEdge p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.2 a p.2.1.1 p.2.1.2) hG
    (computableInPolyTime_mcCapSubEdge (hM.comp (fst _ _)) (hA.comp (fst _ _))
      (hS.comp (fst _ _)) (hc.comp (fst _ _)) (snd _ _) (hw.comp (fst _ _)) (hu.comp (fst _ _)))
  have hacc7 := computableInPolyTime_mcFieldSubEdge hM hA hS hc hG hw hu
  exact (unary_lt' hu hn).ite'
    ((ComputableInPolyTime.beq htag (const 3)).ite' hacc3
      ((ComputableInPolyTime.beq htag (const 4)).ite' hacc4
        ((ComputableInPolyTime.beq htag (const 5)).ite' hacc5
          ((ComputableInPolyTime.beq htag (const 6)).ite' hacc6 hacc7))))
    (const false)

private abbrev NextMoveIn : Type :=
  (((FinModel × (List ℕ × List ℕ)) × List FinToken) × MCPlay) × List Bool

private abbrev encNextMoveIn : NextMoveIn ↪ List Bool :=
  encPair (encPair (encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
    (encList FinFormula.encFinToken)) encMCPlay) encBits

private theorem computableInPolyTime_mcNextMove_37 :
    ComputableInPolyTime
      (fun p : NextMoveIn =>
        let n := p.1.1.1.1.numWorlds + 1
        let t := p.1.1.2.getD p.1.2.2.1 (0, 0, 0, [])
        let tag := t.1.val
        let u := GeneralizedGeography.choice (p.2.take n)
        let acc : Bool :=
          if decide (u < n) then
            if tag == 3 then
              mcCapSubEdge p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2.2.2.2 t.2.1 p.1.2.2.2.1 u
            else if tag == 4 then
              let G := t.2.1 :: t.2.2.2
              let adj := (List.range (n * n)).map fun q =>
                G.any fun a =>
                  mcCapSubEdge p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2.2.2.2 a (q / n) (q % n)
              (transClosure n adj).getD (p.1.2.2.2.1 * n + u) false
            else if tag == 5 then
              (t.2.1 :: t.2.2.2).all fun a =>
                mcCapSubEdge p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2.2.2.2 a p.1.2.2.2.1 u
            else if tag == 6 then
              (t.2.1 :: t.2.2.2).any fun a =>
                mcCapSubEdge p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2.2.2.2 a p.1.2.2.2.1 u
            else
              mcFieldSubEdge p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2.2.2.2
                (t.2.1 :: t.2.2.2) p.1.2.2.2.1 u
          else false
        if acc then (none, p.1.2.2.1 + 1, u, p.1.2.2.2.2.1, p.1.2.2.2.2.2)
        else (some p.1.2.2.2.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2))
      encNextMoveIn encMCPlay := by
  have hM : ComputableInPolyTime (fun p : NextMoveIn => p.1.1.1.1) encNextMoveIn encFinModel :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hA : ComputableInPolyTime (fun p : NextMoveIn => p.1.1.1.2.1) encNextMoveIn
      (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hS : ComputableInPolyTime (fun p : NextMoveIn => p.1.1.1.2.2) encNextMoveIn
      (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have htoks : ComputableInPolyTime (fun p : NextMoveIn => p.1.1.2) encNextMoveIn
      (encList FinFormula.encFinToken) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpos : ComputableInPolyTime (fun p : NextMoveIn => p.1.2.2.1) encNextMoveIn encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hw : ComputableInPolyTime (fun p : NextMoveIn => p.1.2.2.2.1) encNextMoveIn encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hpol : ComputableInPolyTime (fun p : NextMoveIn => p.1.2.2.2.2.1) encNextMoveIn encBool :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
  have hc : ComputableInPolyTime (fun p : NextMoveIn => p.1.2.2.2.2.2) encNextMoveIn encBits :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
  have hbits : ComputableInPolyTime (fun p : NextMoveIn => p.2) encNextMoveIn encBits := snd _ _
  have hn : ComputableInPolyTime (fun p : NextMoveIn => p.1.1.1.1.numWorlds + 1) encNextMoveIn
      encUnary := unary_add.comp ((encFinModel_numWorlds_polyTime hM).prod (const 1))
  have ht := listGetDWithInput htoks hpos (0, 0, 0, [])
  have hu : ComputableInPolyTime
      (fun p : NextMoveIn => GeneralizedGeography.choice (p.2.take (p.1.1.1.1.numWorlds + 1)))
      encNextMoveIn encUnary :=
    computableInPolyTime_bitsChoice (bitsTakeWithInput hbits hn)
  have hacc := computableInPolyTime_mcNextMove_acc.comp
    ((((hM.prod (hA.prod hS)).prod ht)).prod ((hw.prod hu).prod hc))
  dsimp only
  exact hacc.ite'
    ((const none).prod ((unary_add.comp (hpos.prod (const 1))).prod (hu.prod (hpol.prod hc))))
    (((optionSome encBool).comp hpol).prod (hpos.prod (hw.prod (hpol.prod hc))))

private theorem computableInPolyTime_mcNextMove :
    ComputableInPolyTime
      (fun p : NextMoveIn =>
        mcNextMove p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2
          p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2)
      encNextMoveIn encMCPlay := by
  let PT := NextMoveIn
  let P := encNextMoveIn
  have hM : ComputableInPolyTime (fun p : PT => p.1.1.1.1) P encFinModel :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hA : ComputableInPolyTime (fun p : PT => p.1.1.1.2.1) P (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hS : ComputableInPolyTime (fun p : PT => p.1.1.1.2.2) P (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have htoks : ComputableInPolyTime (fun p : PT => p.1.1.2) P (encList FinFormula.encFinToken) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpos : ComputableInPolyTime (fun p : PT => p.1.2.2.1) P encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hw : ComputableInPolyTime (fun p : PT => p.1.2.2.2.1) P encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hpol : ComputableInPolyTime (fun p : PT => p.1.2.2.2.2.1) P encBool :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
  have hc : ComputableInPolyTime (fun p : PT => p.1.2.2.2.2.2) P encBits :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
  have hbits : ComputableInPolyTime (fun p : PT => p.2) P encBits := snd _ _
  have hW : ComputableInPolyTime (fun p : PT => mcPoolWidth p.1.1.1.2.2) P encUnary :=
    unary_add.comp (((length_list _).comp hS).prod (const 2))
  have ht : ComputableInPolyTime (fun p : PT => p.1.1.2.getD p.1.2.2.1 (0, 0, 0, [])) P
      FinFormula.encFinToken := listGetDWithInput htoks hpos (0, 0, 0, [])
  have htag : ComputableInPolyTime
      (fun p : PT => (p.1.1.2.getD p.1.2.2.1 (0, 0, 0, [])).1.val) P encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
      Fin.val).comp ((fst _ _).comp ht)
  have ht21 : ComputableInPolyTime
      (fun p : PT => (p.1.1.2.getD p.1.2.2.1 (0, 0, 0, [])).2.1) P encNat :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hpos1 : ComputableInPolyTime (fun p : PT => p.1.2.2.1 + 1) P encUnary :=
    unary_add.comp (hpos.prod (const 1))
  have hmk : ∀ {o : PT → Option Bool} {pos' w' : PT → ℕ} {pol' : PT → Bool} {c' : PT → List Bool},
      ComputableInPolyTime o P (encOption encBool) →
      ComputableInPolyTime pos' P encUnary →
      ComputableInPolyTime w' P encUnary →
      ComputableInPolyTime pol' P encBool →
      ComputableInPolyTime c' P encBits →
      ComputableInPolyTime (fun p : PT => ((o p, pos' p, w' p, pol' p, c' p) : MCPlay))
        P encMCPlay :=
    fun ho hp' hw' hpol' hc' => ho.prod (hp'.prod (hw'.prod (hpol'.prod hc')))
  have hholds : ComputableInPolyTime
      (fun p : PT => p.1.1.1.1.vals.any fun q =>
        q.1 == p.1.2.2.2.1 && q.2.contains (p.1.1.2.getD p.1.2.2.1 (0, 0, 0, [])).2.1)
      P encBool :=
    anyWithInput (encFinModel_vals_polyTime hM)
      (bool_and.comp
        ((ComputableInPolyTime.beq ((fst _ _).comp (snd _ _))
            ((unary_to_binary.comp hw).comp (fst _ _))).prod
          (computableInPolyTime_listContains ((snd _ _).comp (snd _ _)) (ht21.comp (fst _ _)))))
  have hb0 := hmk ((optionSome encBool).comp (ComputableInPolyTime.beq hholds hpol))
    hpos hw hpol hc
  have hb1 := hmk (const none) hpos1 hw (bool_not.comp hpol) hc
  have hhead : ComputableInPolyTime (fun p : PT => p.2.headD false) P encBool :=
    (bitsGetDWithInput hbits (const 0) false).of_enc_eq fun p => congrArg encBool (by
      cases p.2 <;> rfl)
  have hb2 := hhead.ite'
    (hmk (const none) (computableInPolyTime_rightChildPos.comp (htoks.prod hpos)) hw hpol hc)
    (hmk (const none) hpos1 hw (bool_not.comp hpol) hc)
  have hb811 := hmk (const none) hpos1 hw hpol
    (computableInPolyTime_mcUpdateCap.comp
      ((((hA.prod hS).prod hc).prod ht).prod (const [])))
  have hSbits := bitsTakeWithInput hbits hW
  have hb1214 := (computableInPolyTime_bitsAnyId hSbits).ite'
    (hmk (const none) hpos1 hw hpol
      (computableInPolyTime_mcUpdateCap.comp
        ((((hA.prod hS).prod hc).prod ht).prod hSbits)))
    (hmk ((optionSome encBool).comp hpol) hpos hw hpol hc)
  have hcond37 := bool_or.comp ((bool_or.comp ((bool_or.comp ((bool_or.comp
    ((ComputableInPolyTime.beq htag (const 3)).prod (ComputableInPolyTime.beq htag (const 4)))).prod
    (ComputableInPolyTime.beq htag (const 5)))).prod
    (ComputableInPolyTime.beq htag (const 6)))).prod
    (ComputableInPolyTime.beq htag (const 7)))
  have hcond811 := bool_or.comp ((bool_or.comp ((bool_or.comp
    ((ComputableInPolyTime.beq htag (const 8)).prod (ComputableInPolyTime.beq htag (const 9)))).prod
    (ComputableInPolyTime.beq htag (const 10)))).prod
    (ComputableInPolyTime.beq htag (const 11)))
  have hcond1214 := bool_or.comp ((bool_or.comp
    ((ComputableInPolyTime.beq htag (const 12)).prod
      (ComputableInPolyTime.beq htag (const 13)))).prod
    (ComputableInPolyTime.beq htag (const 14)))
  unfold mcNextMove
  dsimp only
  refine (ComputableInPolyTime.beq htag (const 0)).ite' hb0 ?_
  refine (ComputableInPolyTime.beq htag (const 1)).ite' hb1 ?_
  refine (ComputableInPolyTime.beq htag (const 2)).ite' hb2 ?_
  refine hcond37.ite' computableInPolyTime_mcNextMove_37 ?_
  refine hcond811.ite' hb811 ?_
  exact hcond1214.ite' hb1214 (hmk (const (some false)) hpos hw hpol hc)

private theorem mcNextMove_inv (M : FinModel) (A₀ S₁ : List ℕ) (toks : List FinToken)
    (pos w : ℕ) (pol : Bool) (c bits : List Bool)
    (hw : w ≤ M.numWorlds) (hc : c.length = A₀.length * mcPoolWidth S₁) :
    let st' := mcNextMove M A₀ S₁ toks pos w pol c bits
    st'.2.1 ≤ pos + (toks.length + 1) ∧
    st'.2.2.1 ≤ M.numWorlds ∧
    st'.2.2.2.2.length = A₀.length * mcPoolWidth S₁ := by
  have hrc := rightChildPos_le toks pos
  have hupd_len : ∀ t sb, (mcUpdateCap A₀ S₁ c t sb).length = A₀.length * mcPoolWidth S₁ :=
    fun _ _ => by simp [mcUpdateCap]
  unfold mcNextMove
  dsimp only
  set tag := (toks.getD pos (0, 0, 0, [])).1.val
  by_cases h0 : (tag == 0) = true
  · simp only [h0, ↓reduceIte]; exact ⟨by omega, hw, hc⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (tag == 1) = true
  · simp only [h1, ↓reduceIte]; exact ⟨by omega, hw, hc⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (tag == 2) = true
  · simp only [h2, ↓reduceIte]
    cases bits.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by omega, hw, hc⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h37 : (tag == 3 || tag == 4 || tag == 5 || tag == 6 || tag == 7) = true
  · simp only [h37, ↓reduceIte]
    set u := GeneralizedGeography.choice (bits.take (M.numWorlds + 1))
    by_cases hlt : u < M.numWorlds + 1
    · cases hacc : (if tag == 3 then _ else _) <;>
        simp only [hlt, decide_true, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨by omega, hw, hc⟩
      · exact ⟨by omega, by omega, hc⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hw, hc⟩
  simp only [h37, Bool.false_eq_true, ↓reduceIte]
  by_cases h811 : (tag == 8 || tag == 9 || tag == 10 || tag == 11) = true
  · simp only [h811, ↓reduceIte]; exact ⟨by omega, hw, hupd_len _ _⟩
  simp only [h811, Bool.false_eq_true, ↓reduceIte]
  by_cases h1214 : (tag == 12 || tag == 13 || tag == 14) = true
  · simp only [h1214, ↓reduceIte]
    cases (bits.take (mcPoolWidth S₁)).any id <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by omega, hw, hc⟩
    · exact ⟨by omega, hw, hupd_len _ _⟩
  simp only [h1214, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, hw, hc⟩

/-- **The Hintikka game verifier `mcVerifier ops` is computable in polynomial time.** -/
theorem computableInPolyTime_mcVerifier (ops : Finset Op) :
    ComputableInPolyTime (mcVerifier ops) (encPair encModelCheckingInstance encBits) encBool := by
  have htag : ComputableInPolyTime (fun t : FinToken => mcTagOk ops t.1)
      FinFormula.encFinToken encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut :=
      encBool) (mcTagOk ops)).comp (fst _ _)
  have hworld_lt : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool => decide (p.1.world < p.1.model.numWorlds + 1))
      encVerifierIn encBool := by
    have h1 : ComputableInPolyTime
        (fun p : ModelCheckingInstance × List Bool =>
          (List.range (p.1.model.numWorlds + 1)).any fun w => decide (w = p.1.world))
        encVerifierIn encBool := by
      refine anyWithInput (range.comp (unary_add.comp
        ((encFinModel_numWorlds_polyTime (encModelCheckingInstance_model_polyTime (fst _ _))).prod
          (const 1)))) ?_
      exact decide_eq' (unary_to_binary.comp (snd _ _))
        (encModelCheckingInstance_world_polyTime ((fst _ _).comp (fst _ _)))
    refine h1.of_enc_eq fun p => congrArg encBool ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, exists_eq_right]
  have hw0 : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool => min p.1.world p.1.model.numWorlds)
      encVerifierIn encUnary := by
    have hN : ComputableInPolyTime
        (fun p : ModelCheckingInstance × List Bool => p.1.model.numWorlds)
        encVerifierIn encUnary :=
      encFinModel_numWorlds_polyTime (encModelCheckingInstance_model_polyTime (fst _ _))
    have hNp1 : ComputableInPolyTime
        (fun p : ModelCheckingInstance × List Bool => p.1.model.numWorlds + 1)
        encVerifierIn encUnary := unary_add.comp (hN.prod (const 1))
    have hrangeN : ComputableInPolyTime
        (fun p : ModelCheckingInstance × List Bool => (List.range (p.1.model.numWorlds + 1)).map id)
        encVerifierIn (encList encNat) :=
      mapWithInput (range.comp hNp1) (unary_to_binary.comp (snd _ _))
    have hidx : ComputableInPolyTime
        (fun p : ModelCheckingInstance × List Bool =>
          ((List.range (p.1.model.numWorlds + 1)).map id).idxOf p.1.world)
        encVerifierIn encUnary :=
      idxOfWithInput hrangeN (encModelCheckingInstance_world_polyTime (fst _ _))
    refine (unary_min.comp (hidx.prod hN)).of_enc_eq fun p => congrArg encUnary ?_
    simp only [Function.comp_apply, List.map_id]
    by_cases hw : p.1.world < p.1.model.numWorlds + 1
    · have hget : (List.range (p.1.model.numWorlds + 1))[p.1.world]'(by simpa using hw) =
          p.1.world := List.getElem_range (by simpa using hw)
      have hidx_eq : (List.range (p.1.model.numWorlds + 1)).idxOf p.1.world = p.1.world := by
        conv_lhs => rw [← hget]
        exact List.Nodup.idxOf_getElem List.nodup_range _ _
      rw [hidx_eq]
    · rw [List.idxOf_eq_length (by simp [hw]), List.length_range]; omega
  have hM : ComputableInPolyTime (fun p : ModelCheckingInstance × List Bool => p.1.model)
      encVerifierIn encFinModel := encModelCheckingInstance_model_polyTime (fst _ _)
  have hφ : ComputableInPolyTime (fun p : ModelCheckingInstance × List Bool => p.1.formula)
      encVerifierIn FinFormula.encFinFormula := encModelCheckingInstance_formula_polyTime (fst _ _)
  have hA : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool => mcAgentPool p.1.model p.1.formula)
      encVerifierIn (encList encNat) := computableInPolyTime_mcAgentPool.comp (fst _ _)
  have hS : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool => mcSkillPool p.1.model p.1.formula)
      encVerifierIn (encList encNat) := computableInPolyTime_mcSkillPool.comp (fst _ _)
  have htoks : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool => p.1.formula.tokens)
      encVerifierIn (encList FinFormula.encFinToken) :=
    FinFormula.computableInPolyTime_tokens.comp hφ
  have hN : ComputableInPolyTime (fun p : ModelCheckingInstance × List Bool => p.1.model.numWorlds)
      encVerifierIn encUnary := encFinModel_numWorlds_polyTime hM
  have hB : ComputableInPolyTime (fun p : ModelCheckingInstance × List Bool => mcBlockWidth p.1)
      encVerifierIn encUnary :=
    unary_add.comp ((unary_add.comp (hN.prod (const 1))).prod
      (unary_add.comp (((length_list _).comp hS).prod (const 2))))
  have hR : ComputableInPolyTime (fun p : ModelCheckingInstance × List Bool => mcRounds p.1)
      encVerifierIn encUnary := unary_add.comp (((length_list _).comp htoks).prod (const 1))
  have hblocks : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool =>
        GeneralizedGeography.blocks (mcBlockWidth p.1) (mcRounds p.1) p.2)
      encVerifierIn (encList encBits) := by
    have h2B : ComputableInPolyTime
        (fun q : (ModelCheckingInstance × List Bool) × ℕ => 2 * mcBlockWidth q.1.1)
        (encPair encVerifierIn encUnary) encUnary :=
      unary_mul.comp ((const 2).prod (hB.comp (fst _ _)))
    unfold GeneralizedGeography.blocks
    exact mapWithInput (range.comp hR) (bitsTakeWithInput (bitsDropWithInput
      ((snd _ _).comp (fst _ _)) (unary_mul.comp (h2B.prod (snd _ _)))) h2B)
  let parFn : (ModelCheckingInstance × List Bool) →
      (((FinModel × (List ℕ × List ℕ)) × List FinToken) × ℕ) := fun p =>
    (((p.1.model, (mcAgentPool p.1.model p.1.formula, mcSkillPool p.1.model p.1.formula)),
      p.1.formula.tokens), mcBlockWidth p.1)
  have hpar : ComputableInPolyTime parFn encVerifierIn
      (encPair (encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
        (encList FinFormula.encFinToken)) encUnary) :=
    (((hM.prod (hA.prod hS)).prod htoks).prod hB)
  have hinit : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool =>
        ((none, 0, min p.1.world p.1.model.numWorlds, true,
          mcInitCapBits (mcAgentPool p.1.model p.1.formula)
            (mcSkillPool p.1.model p.1.formula) p.1.model) : MCPlay))
      encVerifierIn encMCPlay :=
    (const none).prod ((const 0).prod (hw0.prod ((const true).prod
      (computableInPolyTime_mcInitCapBits.comp ((hA.prod hS).prod hM)))))
  have hstep : ComputableInPolyTime
      (fun q : (((((FinModel × (List ℕ × List ℕ)) × List FinToken) × ℕ) × MCPlay) × List Bool) =>
        mcStepBlock q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encFinModel
        (encPair (encList encNat) (encList encNat))) (encList FinFormula.encFinToken)) encUnary)
        encMCPlay) encBits) encMCPlay := by
    let QT := ((((FinModel × (List ℕ × List ℕ)) × List FinToken) × ℕ) × MCPlay) × List Bool
    let Q : QT ↪ List Bool := encPair (encPair (encPair (encPair (encPair encFinModel
      (encPair (encList encNat) (encList encNat))) (encList FinFormula.encFinToken)) encUnary)
      encMCPlay) encBits
    unfold mcStepBlock
    have hact : ComputableInPolyTime
        (fun q : QT => mcActivePlayer q.1.1.1.2 q.1.2.2.1 q.1.2.2.2.2.1) Q encBool := by
      unfold mcActivePlayer
      have htok : ComputableInPolyTime
          (fun q : QT => q.1.1.1.2.getD q.1.2.2.1 (0, 0, 0, [])) Q FinFormula.encFinToken :=
        listGetDWithInput ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
          ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))) (0, 0, 0, [])
      have htag' : ComputableInPolyTime
          (fun q : QT => (q.1.1.1.2.getD q.1.2.2.1 (0, 0, 0, [])).1.val) Q encUnary :=
        (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
          Fin.val).comp ((fst _ _).comp htok)
      have hpol' : ComputableInPolyTime (fun q : QT => q.1.2.2.2.2.1) Q encBool :=
        (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
      exact (ComputableInPolyTime.beq htag' (const 2)).ite' hpol' (bool_not.comp hpol')
    have hmb : ComputableInPolyTime
        (fun q : QT => GeneralizedGeography.moverBits q.1.1.2
          (mcActivePlayer q.1.1.1.2 q.1.2.2.1 q.1.2.2.2.2.1) q.2) Q encBits := by
      unfold GeneralizedGeography.moverBits
      refine ComputableInPolyTime.listToBits.comp (mapWithInput (range.comp
        ((snd _ _).comp ((fst _ _).comp (fst _ _)))) ?_)
      have h2j := unary_mul.comp ((const 2).prod (snd Q encUnary))
      have hoff : ComputableInPolyTime
          (fun p : QT × ℕ =>
            if mcActivePlayer p.1.1.1.1.2 p.1.1.2.2.1 p.1.1.2.2.2.2.1 then 0 else 1)
          (encPair Q encUnary) encUnary :=
        (hact.comp (fst Q encUnary)).ite' (const 0) (const 1)
      exact bitsGetDWithInput ((snd _ _).comp (fst _ _)) (unary_add.comp (h2j.prod hoff)) false
    have hnext := computableInPolyTime_mcNextMove.comp
      (((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
        ((snd _ _).comp (fst _ _)))).prod hmb)
    exact (optionIsSome ((fst _ _).comp ((snd _ _).comp (fst _ _)))).ite'
      ((snd _ _).comp (fst _ _)) hnext
  let boundFn : (ModelCheckingInstance × List Bool) → ℕ := fun p =>
    let L := p.1.formula.tokens.length + 1
    let N := p.1.model.numWorlds
    let W := (mcAgentPool p.1.model p.1.formula).length *
      mcPoolWidth (mcSkillPool p.1.model p.1.formula)
    50 + 8 * (L * L) + 4 * N + W
  have hbound : PolyBounded (fun p => (encVerifierIn p).length) boundFn := by
    have hL : PolyBounded (fun p => (encVerifierIn p).length)
        (fun p => p.1.formula.tokens.length + 1) := hR.polyBounded
    have hNb : PolyBounded (fun p => (encVerifierIn p).length) (fun p => p.1.model.numWorlds) :=
      hN.polyBounded
    have hW : PolyBounded (fun p => (encVerifierIn p).length)
        (fun p => (mcAgentPool p.1.model p.1.formula).length *
          mcPoolWidth (mcSkillPool p.1.model p.1.formula)) :=
      (unary_mul.comp (((length_list _).comp hA).prod
        (unary_add.comp (((length_list _).comp hS).prod (const 2))))).polyBounded
    dsimp [boundFn]
    exact (((PolyBounded.const 50).add ((PolyBounded.const 8).mul (hL.mul hL))).add
      ((PolyBounded.const 4).mul hNb)).add hW
  have hfold : ComputableInPolyTime
      (fun p : ModelCheckingInstance × List Bool =>
        (GeneralizedGeography.blocks (mcBlockWidth p.1) (mcRounds p.1) p.2).foldl
          (mcStepBlock p.1.model (mcAgentPool p.1.model p.1.formula)
            (mcSkillPool p.1.model p.1.formula) p.1.formula.tokens (mcBlockWidth p.1))
          (none, 0, min p.1.world p.1.model.numWorlds, true,
            mcInitCapBits (mcAgentPool p.1.model p.1.formula)
              (mcSkillPool p.1.model p.1.formula) p.1.model))
      encVerifierIn encMCPlay := by
    refine ComputableInPolyTime.foldlWith (par := parFn)
      (list := fun p => GeneralizedGeography.blocks (mcBlockWidth p.1) (mcRounds p.1) p.2)
      (init := fun p => (none, 0, min p.1.world p.1.model.numWorlds, true,
        mcInitCapBits (mcAgentPool p.1.model p.1.formula)
          (mcSkillPool p.1.model p.1.formula) p.1.model))
      (step := fun par st block =>
        mcStepBlock par.1.1.1 par.1.1.2.1 par.1.1.2.2 par.1.2 par.2 st block)
      hpar hblocks hinit hstep hbound fun p i _ => ?_
    set M := p.1.model
    set A₀ := mcAgentPool M p.1.formula
    set S₁ := mcSkillPool M p.1.formula
    set toks := p.1.formula.tokens
    set B := mcBlockWidth p.1
    have hinv : ∀ (l : List (List Bool)) (st : MCPlay),
        st.2.2.1 ≤ M.numWorlds →
        st.2.2.2.2.length = A₀.length * mcPoolWidth S₁ →
        let st' := l.foldl (mcStepBlock M A₀ S₁ toks B) st
        st'.2.1 ≤ st.2.1 + l.length * (toks.length + 1) ∧
        st'.2.2.1 ≤ M.numWorlds ∧
        st'.2.2.2.2.length = A₀.length * mcPoolWidth S₁ := by
      intro l
      induction l with
      | nil => intro st hw hc; exact ⟨by simp, hw, hc⟩
      | cons blk tl ih =>
        intro st hw hc
        have hstep_inv : (mcStepBlock M A₀ S₁ toks B st blk).2.1 ≤ st.2.1 + (toks.length + 1) ∧
            (mcStepBlock M A₀ S₁ toks B st blk).2.2.1 ≤ M.numWorlds ∧
            (mcStepBlock M A₀ S₁ toks B st blk).2.2.2.2.length = A₀.length * mcPoolWidth S₁ := by
          unfold mcStepBlock
          split_ifs
          · exact ⟨by omega, hw, hc⟩
          · exact mcNextMove_inv M A₀ S₁ toks st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 _ hw hc
        obtain ⟨a1, a2, a3⟩ := ih _ hstep_inv.2.1 hstep_inv.2.2
        refine ⟨?_, a2, a3⟩
        simp only [List.foldl_cons, List.length_cons]
        have hmul : (tl.length + 1) * (toks.length + 1) =
            tl.length * (toks.length + 1) + (toks.length + 1) := by ring
        omega
    set st0 : MCPlay := (none, 0, min p.1.world M.numWorlds, true, mcInitCapBits A₀ S₁ M)
    obtain ⟨hpos, hw_le, hc_len⟩ := hinv
      ((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i) st0
      (Nat.min_le_right _ _) (by simp [st0, mcInitCapBits])
    have htake_le : ((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i).length ≤
        toks.length + 1 :=
      (List.length_take_le' _ _).trans (by simp [GeneralizedGeography.blocks, mcRounds, toks])
    have hpos' : (((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i).foldl
        (mcStepBlock M A₀ S₁ toks B) st0).2.1 ≤ (toks.length + 1) * (toks.length + 1) := by
      have := Nat.mul_le_mul_right (toks.length + 1) htake_le
      have h0 : st0.2.1 = 0 := rfl
      omega
    have ho_le : (encOption encBool
        (((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i).foldl
          (mcStepBlock M A₀ S₁ toks B) st0).1).length ≤ 3 := by
      cases (((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i).foldl
          (mcStepBlock M A₀ S₁ toks B) st0).1 with
      | none => simp [encOption]
      | some b => cases b <;> simp [encOption, encBool_apply]
    change (encMCPlay (((GeneralizedGeography.blocks B (mcRounds p.1) p.2).take i).foldl
      (mcStepBlock M A₀ S₁ toks B) st0)).length ≤ boundFn p
    simp only [encMCPlay, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
      encBits_apply, List.length_singleton, boundFn, M, A₀, S₁, toks, B]
      at ho_le hpos' hw_le hc_len ⊢
    omega
  unfold mcVerifier
  have hall := allWithInput (test := fun _ t => mcTagOk ops t.1) htoks (htag.comp (snd _ _))
  exact ite' (bool_and.comp (hworld_lt.prod hall))
    (optionGetDWithInput ((fst _ _).comp hfold) (const false)) (const false)

end PolyTime

end Papers.arxiv_2410_22763
