module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.PFunctor.Free
public import Papers.arxiv_2404_17502.IPM

import Mathlib.Tactic.Linarith

/-!
# The PILLAR Model of String Computation and Read-Only Implementation

Formalization of the PILLAR model of computation (`main.tex` Section 4, lines 477–502) and its
read-only small-space implementation backed by Corollary 1.1 (`ipmQuery`).

## Main definitions

* `FragmentHandle`: handle `(strIdx, l, r')` referencing fragment `X[strIdx][l .. r')`.
* `PillarOpCmd`, `PillarOpResp`, `PillarF`: polynomial functor for the six PILLAR primitives
  (`extract`, `access`, `length`, `lce`, `lceRev`, `ipm`).
* `PillarCounts`, `evalPillarProg`, `countPillarOps`, `pillarBind`: operational evaluation and
  exact query-count accounting for PILLAR `PFunctor.FreeM` programs.
* `IsValidPillarOracle`: semantic specification of a valid PILLAR oracle over a string family `X`.
* `concretePillarOracle`, `singleStringReadOnlyOracle`: concrete valid PILLAR oracles, the latter
  implementing `.ipm` directly via Corollary 1.1 (`ipmQuery`).
* `ArithProg.memDec`, `ArithProg.dropZero`, `ArithProg.reflect`: arithmetic progression utilities.

## Main results

* `concretePillarOracle_valid`, `singleStringReadOnlyOracle_valid`: unconditional validity proofs.
* `evalPillarProg_bind`, `countPillarOps_bind`: compositional semantics and op-count additivity.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section PillarCore

variable {α : Type u}

/-- Handle representing the fragment `(X strIdx)[l .. r')` in the PILLAR model (`main.tex`
lines 481–488). -/
@[ext]
structure FragmentHandle (r : ℕ) where
  /-- Index of the underlying string in the preprocessed family `X : Fin r → List α`. -/
  strIdx : Fin r
  /-- Inclusive 0-indexed left endpoint. -/
  l : ℕ
  /-- Exclusive 0-indexed right endpoint. -/
  r' : ℕ
  deriving DecidableEq, Repr

/-- Fragment string referenced by a `FragmentHandle`. -/
@[expose] def FragmentHandle.eval {r : ℕ} (X : Fin r → List α) (h : FragmentHandle r) : List α :=
  slice (X h.strIdx) h.l h.r'

theorem FragmentHandle.eval_eq {r : ℕ} (X : Fin r → List α) (h : FragmentHandle r) :
    h.eval X = slice (X h.strIdx) h.l h.r' := rfl

/-- Validity invariant `l ≤ r' ≤ |X[strIdx]|` for a `FragmentHandle`. -/
@[expose] def FragmentHandle.Valid {r : ℕ} (X : Fin r → List α) (h : FragmentHandle r) : Prop :=
  h.l ≤ h.r' ∧ h.r' ≤ (X h.strIdx).length

theorem FragmentHandle.valid_iff {r : ℕ} (X : Fin r → List α) (h : FragmentHandle r) :
    h.Valid X ↔ h.l ≤ h.r' ∧ h.r' ≤ (X h.strIdx).length := Iff.rfl

/-- Initial handle pointing to the entire string `X s`. -/
@[expose] def initialHandle {r : ℕ} (X : Fin r → List α) (s : Fin r) : FragmentHandle r :=
  ⟨s, 0, (X s).length⟩

theorem FragmentHandle.eval_length {r : ℕ} {X : Fin r → List α} {h : FragmentHandle r}
    (hv : h.Valid X) : (h.eval X).length = h.r' - h.l :=
  slice_length (X h.strIdx) hv.2

theorem initialHandle_valid {r : ℕ} (X : Fin r → List α) (s : Fin r) :
    (initialHandle X s).Valid X :=
  ⟨Nat.zero_le _, le_rfl⟩

theorem initialHandle_eval {r : ℕ} (X : Fin r → List α) (s : Fin r) :
    (initialHandle X s).eval X = X s :=
  slice_zero_length (X s)

/-- Primitive operations of the PILLAR model (`main.tex` lines 485–497):
`Extract`, `Access`, `Length`, `LCE`, `LCE^R`, and `IPM`. -/
inductive PillarOpCmd (r : ℕ) : Type
  | extract (h : FragmentHandle r) (l r' : ℕ)
  | access (h : FragmentHandle r) (i : ℕ)
  | length (h : FragmentHandle r)
  | lce (h₁ h₂ : FragmentHandle r)
  | lceRev (h₁ h₂ : FragmentHandle r)
  | ipm (hP hT : FragmentHandle r)
  deriving DecidableEq, Repr

/-- Response type of each PILLAR primitive operation, lifted to universe `u`. -/
abbrev PillarOpResp (α : Type u) {r : ℕ} : PillarOpCmd r → Type u
  | .extract _ _ _ => ULift.{u} (FragmentHandle r)
  | .access _ _ => Option α
  | .length _ => ULift.{u} ℕ
  | .lce _ _ => ULift.{u} ℕ
  | .lceRev _ _ => ULift.{u} ℕ
  | .ipm _ _ => ULift.{u} ArithProg

/-- Polynomial functor of PILLAR primitive operations. -/
abbrev PillarF (α : Type u) (r : ℕ) : PFunctor.{0, u} :=
  ⟨PillarOpCmd r, PillarOpResp α⟩

/-- Helper issuing `Extract(h, l, r')` inside a PILLAR `FreeM` program. -/
@[expose] def pExtract {r : ℕ} {β : Type u} (h : FragmentHandle r) (l r' : ℕ)
    (k : FragmentHandle r → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.extract h l r') (fun res => k res.down)

/-- Helper issuing `Access(h, i)` inside a PILLAR `FreeM` program. -/
@[expose] def pAccess {r : ℕ} {β : Type u} (h : FragmentHandle r) (i : ℕ)
    (k : Option α → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.access h i) k

/-- Helper issuing `Length(h)` inside a PILLAR `FreeM` program. -/
@[expose] def pLength {r : ℕ} {β : Type u} (h : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.length h) (fun res => k res.down)

/-- Helper issuing `LCE(h₁, h₂)` inside a PILLAR `FreeM` program. -/
@[expose] def pLCE {r : ℕ} {β : Type u} (h₁ h₂ : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.lce h₁ h₂) (fun res => k res.down)

/-- Helper issuing `LCE^R(h₁, h₂)` inside a PILLAR `FreeM` program. -/
@[expose] def pLCERev {r : ℕ} {β : Type u} (h₁ h₂ : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.lceRev h₁ h₂) (fun res => k res.down)

/-- Helper issuing `IPM(hP, hT)` inside a PILLAR `FreeM` program. -/
@[expose] def pIPM {r : ℕ} {β : Type u} (hP hT : FragmentHandle r)
    (k : ArithProg → (PillarF α r).FreeM β) : (PillarF α r).FreeM β :=
  PFunctor.FreeM.liftBind (.ipm hP hT) (fun res => k res.down)

/-- Primitive operation counts of a PILLAR program execution. -/
@[ext]
structure PillarCounts where
  /-- Number of `Extract` operations. -/
  extract : ℕ
  /-- Number of `Access` operations. -/
  access : ℕ
  /-- Number of `Length` operations. -/
  length : ℕ
  /-- Number of `LCE` (longest common prefix) operations. -/
  lce : ℕ
  /-- Number of `LCE^R` (longest common suffix) operations. -/
  lceRev : ℕ
  /-- Number of `IPM` operations. -/
  ipm : ℕ
  deriving DecidableEq, Repr

/-- Zero PILLAR operation count. -/
@[expose] def PillarCounts.zero : PillarCounts := ⟨0, 0, 0, 0, 0, 0⟩

@[simp] theorem PillarCounts.zero_extract : PillarCounts.zero.extract = 0 := rfl
@[simp] theorem PillarCounts.zero_access : PillarCounts.zero.access = 0 := rfl
@[simp] theorem PillarCounts.zero_length : PillarCounts.zero.length = 0 := rfl
@[simp] theorem PillarCounts.zero_lce : PillarCounts.zero.lce = 0 := rfl
@[simp] theorem PillarCounts.zero_lceRev : PillarCounts.zero.lceRev = 0 := rfl
@[simp] theorem PillarCounts.zero_ipm : PillarCounts.zero.ipm = 0 := rfl

/-- Componentwise addition of PILLAR operation counts. -/
@[expose] def PillarCounts.add (c₁ c₂ : PillarCounts) : PillarCounts :=
  ⟨c₁.extract + c₂.extract, c₁.access + c₂.access, c₁.length + c₂.length,
    c₁.lce + c₂.lce, c₁.lceRev + c₂.lceRev, c₁.ipm + c₂.ipm⟩

@[simp] theorem PillarCounts.add_extract (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).extract = c₁.extract + c₂.extract := rfl
@[simp] theorem PillarCounts.add_access (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).access = c₁.access + c₂.access := rfl
@[simp] theorem PillarCounts.add_length (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).length = c₁.length + c₂.length := rfl
@[simp] theorem PillarCounts.add_lce (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).lce = c₁.lce + c₂.lce := rfl
@[simp] theorem PillarCounts.add_lceRev (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).lceRev = c₁.lceRev + c₂.lceRev := rfl
@[simp] theorem PillarCounts.add_ipm (c₁ c₂ : PillarCounts) :
    (c₁.add c₂).ipm = c₁.ipm + c₂.ipm := rfl

/-- Total number of `LCE` and `LCE^R` operations. -/
@[expose] def PillarCounts.lceTotal (c : PillarCounts) : ℕ :=
  c.lce + c.lceRev

theorem PillarCounts.lceTotal_eq (c : PillarCounts) : c.lceTotal = c.lce + c.lceRev := rfl

/-- Total number of trivial (`Extract`, `Access`, `Length`) operations. -/
@[expose] def PillarCounts.trivialTotal (c : PillarCounts) : ℕ :=
  c.extract + c.access + c.length

/-- Total number of all PILLAR operations. -/
@[expose] def PillarCounts.total (c : PillarCounts) : ℕ :=
  c.trivialTotal + c.lceTotal + c.ipm

/-- Evaluate a PILLAR `FreeM` program against an oracle `oracle`. -/
@[expose] def evalPillarProg {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) :
    (PillarF α r).FreeM β → β
  | .pure b => b
  | .liftBind c cont => evalPillarProg oracle (cont (oracle c))

theorem evalPillarProg_pure {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (b : β) :
    evalPillarProg oracle (.pure b) = b := rfl

theorem evalPillarProg_pExtract {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h : FragmentHandle r) (l r' : ℕ) (k : FragmentHandle r → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pExtract h l r' k) =
      evalPillarProg oracle (k (oracle (.extract h l r')).down) := rfl

theorem evalPillarProg_pAccess {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h : FragmentHandle r) (i : ℕ) (k : Option α → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pAccess h i k) =
      evalPillarProg oracle (k (oracle (.access h i))) := rfl

theorem evalPillarProg_pLength {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pLength h k) =
      evalPillarProg oracle (k (oracle (.length h)).down) := rfl

theorem evalPillarProg_pLCE {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h₁ h₂ : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pLCE h₁ h₂ k) =
      evalPillarProg oracle (k (oracle (.lce h₁ h₂)).down) := rfl

theorem evalPillarProg_pLCERev {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h₁ h₂ : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pLCERev h₁ h₂ k) =
      evalPillarProg oracle (k (oracle (.lceRev h₁ h₂)).down) := rfl

theorem evalPillarProg_pIPM {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (hP hT : FragmentHandle r) (k : ArithProg → (PillarF α r).FreeM β) :
    evalPillarProg oracle (pIPM hP hT k) =
      evalPillarProg oracle (k (oracle (.ipm hP hT)).down) := rfl

/-- Count the primitive PILLAR operations executed by a `FreeM` program against `oracle`. -/
@[expose] def countPillarOps {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) :
    (PillarF α r).FreeM β → PillarCounts
  | .pure _ => PillarCounts.zero
  | .liftBind c cont =>
    let rest := countPillarOps oracle (cont (oracle c))
    match c with
    | .extract _ _ _ => { rest with extract := rest.extract + 1 }
    | .access _ _ => { rest with access := rest.access + 1 }
    | .length _ => { rest with length := rest.length + 1 }
    | .lce _ _ => { rest with lce := rest.lce + 1 }
    | .lceRev _ _ => { rest with lceRev := rest.lceRev + 1 }
    | .ipm _ _ => { rest with ipm := rest.ipm + 1 }

theorem countPillarOps_pure {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (b : β) :
    countPillarOps oracle (.pure b) = PillarCounts.zero := rfl

theorem countPillarOps_pExtract {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h : FragmentHandle r) (l r' : ℕ) (k : FragmentHandle r → (PillarF α r).FreeM β) :
    countPillarOps oracle (pExtract h l r' k) =
      let rest := countPillarOps oracle (k (oracle (.extract h l r')).down)
      { rest with extract := rest.extract + 1 } := rfl

theorem countPillarOps_pLength {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps oracle (pLength h k) =
      let rest := countPillarOps oracle (k (oracle (.length h)).down)
      { rest with length := rest.length + 1 } := rfl

theorem countPillarOps_pLCE {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h₁ h₂ : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps oracle (pLCE h₁ h₂ k) =
      let rest := countPillarOps oracle (k (oracle (.lce h₁ h₂)).down)
      { rest with lce := rest.lce + 1 } := rfl

theorem countPillarOps_pLCERev {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (h₁ h₂ : FragmentHandle r) (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps oracle (pLCERev h₁ h₂ k) =
      let rest := countPillarOps oracle (k (oracle (.lceRev h₁ h₂)).down)
      { rest with lceRev := rest.lceRev + 1 } := rfl

theorem countPillarOps_pIPM {r : ℕ} {β : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (hP hT : FragmentHandle r) (k : ArithProg → (PillarF α r).FreeM β) :
    countPillarOps oracle (pIPM hP hT k) =
      let rest := countPillarOps oracle (k (oracle (.ipm hP hT)).down)
      { rest with ipm := rest.ipm + 1 } := rfl

/-- Monadic bind for PILLAR `FreeM` programs. -/
@[expose] def pillarBind {r : ℕ} {β γ : Type u}
    (prog : (PillarF α r).FreeM β) (f : β → (PillarF α r).FreeM γ) : (PillarF α r).FreeM γ :=
  match prog with
  | .pure b => f b
  | .liftBind c cont => .liftBind c (fun resp => pillarBind (cont resp) f)

theorem evalPillarProg_bind {r : ℕ} {β γ : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (prog : (PillarF α r).FreeM β) (f : β → (PillarF α r).FreeM γ) :
    evalPillarProg oracle (pillarBind prog f) =
      evalPillarProg oracle (f (evalPillarProg oracle prog)) := by
  induction prog with
  | pure b => rfl
  | lift_bind c cont ih => exact ih (oracle c)

theorem countPillarOps_bind {r : ℕ} {β γ : Type u}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (prog : (PillarF α r).FreeM β) (f : β → (PillarF α r).FreeM γ) :
    countPillarOps oracle (pillarBind prog f) =
      (countPillarOps oracle prog).add
        (countPillarOps oracle (f (evalPillarProg oracle prog))) := by
  match prog with
  | .pure b =>
    cases h : countPillarOps oracle (f b)
    simp [pillarBind, countPillarOps, evalPillarProg, PillarCounts.zero, PillarCounts.add, h]
  | .liftBind c cont =>
    dsimp only [pillarBind, countPillarOps, evalPillarProg]
    rw [countPillarOps_bind oracle (cont (oracle c)) f]
    cases c <;> simp [PillarCounts.add, Nat.add_right_comm]

/-- Semantic correctness contract for a PILLAR oracle over a family of strings `X : Fin r → List α`
(`main.tex` lines 485–497). -/
structure IsValidPillarOracle [DecidableEq α] {r : ℕ} (X : Fin r → List α)
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) : Prop where
  /-- `Extract(h, l, r')` produces a valid handle to `slice (h.eval X) l r'`. -/
  extract_spec : ∀ {h : FragmentHandle r} {l r' : ℕ},
    h.Valid X → l ≤ r' → r' ≤ (h.eval X).length →
    let res := (oracle (.extract h l r')).down
    res.Valid X ∧ res.eval X = slice (h.eval X) l r'
  /-- `Access(h, i)` returns the `i`-th symbol of `h.eval X`. -/
  access_spec : ∀ {h : FragmentHandle r} (i : ℕ),
    h.Valid X → oracle (.access h i) = (h.eval X)[i]?
  /-- `Length(h)` returns `(h.eval X).length`. -/
  length_spec : ∀ {h : FragmentHandle r},
    h.Valid X → (oracle (.length h)).down = (h.eval X).length
  /-- `LCE(h₁, h₂)` returns `List.lcpLen (h₁.eval X) (h₂.eval X)`. -/
  lce_spec : ∀ {h₁ h₂ : FragmentHandle r},
    h₁.Valid X → h₂.Valid X →
    (oracle (.lce h₁ h₂)).down = List.lcpLen (h₁.eval X) (h₂.eval X)
  /-- `LCE^R(h₁, h₂)` returns `List.lcpLen (h₁.eval X).reverse (h₂.eval X).reverse`. -/
  lceRev_spec : ∀ {h₁ h₂ : FragmentHandle r},
    h₁.Valid X → h₂.Valid X →
    (oracle (.lceRev h₁ h₂)).down = List.lcpLen (h₁.eval X).reverse (h₂.eval X).reverse
  /-- `IPM(hP, hT)` returns a single arithmetic progression containing all occurrences of
  `hP.eval X` in `hT.eval X` whenever `0 < |P|` and `|T| < 2 |P|`, with step `> 0` whenever
  `count ≥ 2` and step `minPeriod P` whenever `count ≥ 3`. -/
  ipm_spec : ∀ {hP hT : FragmentHandle r},
    hP.Valid X → hT.Valid X →
    0 < (hP.eval X).length → (hT.eval X).length < 2 * (hP.eval X).length →
    let ap := (oracle (.ipm hP hT)).down
    (∀ j, ap.mem j ↔ OccursAt (hP.eval X) (hT.eval X) j) ∧
    (2 ≤ ap.count → 0 < ap.step) ∧
    (3 ≤ ap.count → ap.step = minPeriod (hP.eval X))

/-- Strengthened version of `occurrences_arithProg_of_lt_two_mul` guaranteeing `0 < ap.step`
whenever `2 ≤ ap.count`. -/
private theorem occurrences_arithProg_with_pos [DecidableEq α] {P T : List α}
    (hP : P ≠ []) (hT : T.length < 2 * P.length) :
    ∃ ap : ArithProg,
      (∀ i, ap.mem i ↔ OccursAt P T i) ∧
      (2 ≤ ap.count → 0 < ap.step) ∧
      (3 ≤ ap.count → ap.step = minPeriod P) := by
  obtain ⟨ap, hap, hstep⟩ := occurrences_arithProg_of_lt_two_mul hP hT
  by_cases h2 : 2 ≤ ap.count
  · by_cases hpos : 0 < ap.step
    · exact ⟨ap, hap, fun _ => hpos, hstep⟩
    · have hs0 : ap.step = 0 := by omega
      refine ⟨ArithProg.singleton ap.start 1, fun i => ?_,
        fun hc => by simp at hc,
        fun hc => by simp at hc⟩
      rw [ArithProg.mem_singleton_iff, ← hap i, ArithProg.mem_iff]
      simp only [hs0, mul_zero, add_zero]
      constructor
      · rintro rfl; exact ⟨0, by omega, rfl⟩
      · rintro ⟨_, _, rfl⟩; rfl
  · exact ⟨ap, hap, fun h => absurd h h2, hstep⟩

/-- Reference concrete PILLAR oracle directly evaluating every primitive on `X`. -/
noncomputable def concretePillarOracle [DecidableEq α] {r : ℕ} (X : Fin r → List α) :
    (c : PillarOpCmd r) → PillarOpResp α c
  | .extract h l r' => ULift.up ⟨h.strIdx, h.l + l, h.l + r'⟩
  | .access h i => (h.eval X)[i]?
  | .length h => ULift.up (h.eval X).length
  | .lce h₁ h₂ => ULift.up (List.lcpLen (h₁.eval X) (h₂.eval X))
  | .lceRev h₁ h₂ => ULift.up (List.lcpLen (h₁.eval X).reverse (h₂.eval X).reverse)
  | .ipm hP hT =>
    if hcond : hP.eval X ≠ [] ∧ (hT.eval X).length < 2 * (hP.eval X).length then
      ULift.up (occurrences_arithProg_with_pos hcond.1 hcond.2).choose
    else
      ULift.up ArithProg.empty

/-- Unconditional validity of `concretePillarOracle`. -/
theorem concretePillarOracle_valid [DecidableEq α] {r : ℕ} (X : Fin r → List α) :
    IsValidPillarOracle X (concretePillarOracle X) where
  extract_spec := by
    intro h l r' hv hlr hr'
    have hv1 := hv.1
    have hv2 := hv.2
    rw [FragmentHandle.eval_length hv] at hr'
    dsimp only [concretePillarOracle, FragmentHandle.Valid, FragmentHandle.eval]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [slice_slice (X h.strIdx) (by omega)]
  access_spec := fun _ _ => rfl
  length_spec := fun _ => rfl
  lce_spec := fun _ _ => rfl
  lceRev_spec := fun _ _ => rfl
  ipm_spec := by
    intro hP hT _ _ hpos hshort
    have hne : hP.eval X ≠ [] := List.ne_nil_of_length_pos hpos
    have hcond : hP.eval X ≠ [] ∧ (hT.eval X).length < 2 * (hP.eval X).length := ⟨hne, hshort⟩
    dsimp only [concretePillarOracle]
    rw [dite_eq_left hcond]
    exact (occurrences_arithProg_with_pos hcond.1 hcond.2).choose_spec

/-- If `ap` has positive step, at least 3 terms, and matches the exact occurrences of `P` in `T`
with `|T| < 2 |P|`, then `ap.step = minPeriod P`. -/
theorem arithProg_step_eq_minPeriod_of_pos [DecidableEq α] {P T : List α}
    (hP : P ≠ []) (hT : T.length < 2 * P.length) {ap : ArithProg}
    (hpos : 0 < ap.step) (hmem : ∀ j, ap.mem j ↔ OccursAt P T j) (h3 : 3 ≤ ap.count) :
    ap.step = minPeriod P := by
  obtain ⟨ap', hap', hstep'⟩ := occurrences_arithProg_of_lt_two_mul hP hT
  have hiff : ∀ j, ap.mem j ↔ ap'.mem j := fun j => (hmem j).trans (hap' j).symm
  have hm0 : ap'.mem ap.start := (hiff _).mp ⟨0, by omega, by simp⟩
  have hm1 : ap'.mem (ap.start + ap.step) := (hiff _).mp ⟨1, by omega, by simp⟩
  have hm2 : ap'.mem (ap.start + 2 * ap.step) := (hiff _).mp ⟨2, by omega, by simp⟩
  have hc'3 : 3 ≤ ap'.count := by
    by_contra hlt
    obtain ⟨k0, hk0, he0⟩ := hm0
    obtain ⟨k1, hk1, he1⟩ := hm1
    obtain ⟨k2, hk2, he2⟩ := hm2
    have h01 : k0 ≠ k1 := by intro h; subst h; omega
    have h02 : k0 ≠ k2 := by intro h; subst h; omega
    have h12 : k1 ≠ k2 := by intro h; subst h; omega
    omega
  have hd' : ap'.step = minPeriod P := hstep' hc'3
  have hstart_eq : ap.start = ap'.start := by
    have h1 : ap'.start ≤ ap.start := by obtain ⟨k, _, hk⟩ := hm0; omega
    have h2 : ap.start ≤ ap'.start := by
      obtain ⟨k, _, hk⟩ := (hiff ap'.start).mpr ⟨0, by omega, by simp⟩
      omega
    omega
  have hsec_eq : ap.start + ap.step = ap'.start + ap'.step := by
    have hmem_sec' : ap.mem (ap'.start + ap'.step) := (hiff _).mpr ⟨1, by omega, by simp⟩
    obtain ⟨k, _, hk⟩ := hmem_sec'
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · simp at hk; have := minPeriod_pos hP; omega
      · omega
    have hle1 : ap.start + ap.step ≤ ap'.start + ap'.step := by
      have : 1 * ap.step ≤ k * ap.step := Nat.mul_le_mul_right _ hk_pos
      omega
    obtain ⟨k', _, hk'⟩ := hm1
    have hk'_pos : 1 ≤ k' := by
      rcases k' with _ | k'
      · simp at hk'; omega
      · omega
    have hle2 : ap'.start + ap'.step ≤ ap.start + ap.step := by
      have : 1 * ap'.step ≤ k' * ap'.step := Nat.mul_le_mul_right _ hk'_pos
      omega
    omega
  omega

/-- Read-only small-space PILLAR oracle on a single string `S` (`r = 1`), implementing `.ipm`
directly via Corollary 1.1 (`ipmQuery S τ P_set`) (`main.tex` lines 499–502). -/
noncomputable def singleStringReadOnlyOracle [LinearOrder α] (S : List α) (τ : ℕ)
    (P_set : Finset ℕ) : (c : PillarOpCmd 1) → PillarOpResp α c
  | .extract h l r' => ULift.up ⟨h.strIdx, h.l + l, h.l + r'⟩
  | .access h i => (slice S h.l h.r')[i]?
  | .length h => ULift.up (h.r' - h.l)
  | .lce h₁ h₂ => ULift.up (List.lcpLen (slice S h₁.l h₁.r') (slice S h₂.l h₂.r'))
  | .lceRev h₁ h₂ =>
    ULift.up (List.lcpLen (slice S h₁.l h₁.r').reverse (slice S h₂.l h₂.r').reverse)
  | .ipm hP hT =>
    let ap := (ipmQuery S τ P_set hP.l hP.r' hT.l hT.r').1
    ULift.up { ap with start := ap.start - hT.l }

/-- Unconditional validity of `singleStringReadOnlyOracle` powered by Corollary 1.1
(`ipmQuery_spec`). -/
theorem singleStringReadOnlyOracle_valid [LinearOrder α] {S : List α} {τ : ℕ}
    {P_set : Finset ℕ}
    (hP : IsTauPartitioningSet S (max τ 20 / 5) P_set)
    (havoid : HasPeriodicAvoidance S (max τ 20 / 5) P_set) :
    IsValidPillarOracle (fun (_ : Fin 1) => S) (singleStringReadOnlyOracle S τ P_set) where
  extract_spec := by
    intro h l r' hv hlr hr'
    have hv1 : h.l ≤ h.r' := hv.1
    have hv2 : h.r' ≤ S.length := hv.2
    rw [FragmentHandle.eval_length hv] at hr'
    dsimp only [singleStringReadOnlyOracle, FragmentHandle.Valid, FragmentHandle.eval]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [slice_slice S (by omega)]
  access_spec := fun _ _ => rfl
  length_spec := by
    intro h hv
    exact (FragmentHandle.eval_length hv).symm
  lce_spec := fun _ _ => rfl
  lceRev_spec := fun _ _ => rfl
  ipm_spec := by
    intro hP_h hT_h hvP hvT hpos hshort
    have hP1 : hP_h.l ≤ hP_h.r' := hvP.1
    have hP2 : hP_h.r' ≤ S.length := hvP.2
    have hT1 : hT_h.l ≤ hT_h.r' := hvT.1
    have hT2 : hT_h.r' ≤ S.length := hvT.2
    rw [FragmentHandle.eval_length hvP] at hpos hshort
    rw [FragmentHandle.eval_length hvT] at hshort
    have hsp := ipmQuery_spec hP havoid (p := hP_h.l) (p' := hP_h.r') (t := hT_h.l) (t' := hT_h.r')
      (by omega) hP2 hT1 hT2 hshort
    dsimp only [singleStringReadOnlyOracle]
    set ap := (ipmQuery S τ P_set hP_h.l hP_h.r' hT_h.l hT_h.r').1
    change (∀ j, ap.mem j ↔ hT_h.l ≤ j ∧ j + (hP_h.r' - hP_h.l) ≤ hT_h.r' ∧
      OccursAt (slice S hP_h.l hP_h.r') S j) ∧ _ at hsp
    have hmem_shift : ∀ j, ({ ap with start := ap.start - hT_h.l } : ArithProg).mem j ↔
        OccursAt (hP_h.eval (fun _ => S)) (hT_h.eval (fun _ => S)) j := by
      intro j
      rw [ArithProg.mem_iff]
      dsimp only [FragmentHandle.eval]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hstart_ge : hT_h.l ≤ ap.start :=
          ((hsp.1 ap.start).mp ⟨0, by omega, by simp⟩).1
        have hj_mem : ap.mem (hT_h.l + (ap.start - hT_h.l + k * ap.step)) :=
          ⟨k, hk, by omega⟩
        obtain ⟨_, hfit, hocc⟩ := (hsp.1 _).mp hj_mem
        have hocc2 := hocc.2
        rw [slice_length S hP2] at hocc2
        refine ⟨by rw [slice_length S hP2, slice_length S hT2]; omega, ?_⟩
        rw [slice_length S hP2, slice_slice S (by omega)]
        simpa only [Nat.add_assoc] using hocc2
      · intro hocc
        have hfit : j + (hP_h.r' - hP_h.l) ≤ hT_h.r' - hT_h.l := by
          have := hocc.1
          rw [slice_length S hP2, slice_length S hT2] at this
          exact this
        have hoccS : OccursAt (slice S hP_h.l hP_h.r') S (hT_h.l + j) := by
          refine ⟨by rw [slice_length S hP2]; omega, ?_⟩
          have h2 := hocc.2
          rw [slice_length S hP2, slice_slice S (by omega)] at h2
          rw [slice_length S hP2]
          simpa only [Nat.add_assoc] using h2
        have hmem_ap : ap.mem (hT_h.l + j) :=
          (hsp.1 (hT_h.l + j)).mpr ⟨by omega, by omega, hoccS⟩
        obtain ⟨k, hk, heq⟩ := hmem_ap
        have hstart_ge : hT_h.l ≤ ap.start :=
          ((hsp.1 ap.start).mp ⟨0, by omega, by simp⟩).1
        exact ⟨k, hk, by omega⟩
    have hstep_pos : 2 ≤ ({ ap with start := ap.start - hT_h.l } : ArithProg).count →
        0 < ({ ap with start := ap.start - hT_h.l } : ArithProg).step := fun h2 =>
      ipmQuery_step_pos S τ P_set hP_h.l hP_h.r' hT_h.l hT_h.r' h2
    refine ⟨hmem_shift, hstep_pos, fun h3 => ?_⟩
    exact arithProg_step_eq_minPeriod_of_pos
      (P := hP_h.eval (fun _ => S)) (T := hT_h.eval (fun _ => S))
      (ap := { ap with start := ap.start - hT_h.l })
      (List.ne_nil_of_length_pos (by rw [FragmentHandle.eval_length hvP]; omega))
      (by rw [FragmentHandle.eval_length hvP, FragmentHandle.eval_length hvT]; omega)
      (hstep_pos (by dsimp only at h3 ⊢; omega)) hmem_shift h3

end PillarCore

section ArithProgOps

/-- Boolean membership test for `ArithProg`. -/
@[expose] def ArithProg.memDec (ap : ArithProg) (j : ℕ) : Bool :=
  if ap.count = 0 then false
  else if ap.step = 0 then decide (j = ap.start)
  else decide (ap.start ≤ j ∧ (j - ap.start) % ap.step = 0 ∧ (j - ap.start) / ap.step < ap.count)

theorem ArithProg.memDec_eq_true (ap : ArithProg) (j : ℕ) :
    ap.memDec j = true ↔ ap.mem j := by
  dsimp only [ArithProg.memDec]
  rw [ArithProg.mem_iff]
  by_cases h0 : ap.count = 0
  · rw [ite_eq_left h0]; simp [h0]
  · rw [ite_eq_right h0]
    by_cases hs : ap.step = 0
    · rw [ite_eq_left hs]
      simp only [decide_eq_true_eq, hs, mul_zero, add_zero]
      constructor
      · rintro rfl; exact ⟨0, by omega, rfl⟩
      · rintro ⟨_, _, rfl⟩; rfl
    · rw [ite_eq_right hs]
      simp only [decide_eq_true_eq]
      have hspos : 0 < ap.step := by omega
      constructor
      · rintro ⟨hle, hmod, hdiv⟩
        refine ⟨(j - ap.start) / ap.step, hdiv, ?_⟩
        have hdm := Nat.div_add_mod (j - ap.start) ap.step
        rw [hmod, add_zero, Nat.mul_comm] at hdm
        omega
      · rintro ⟨k, hk, rfl⟩
        rw [Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.mul_div_cancel _ hspos]
        exact ⟨Nat.le_add_right _ _, rfl, hk⟩

/-- Remove `0` from an arithmetic progression `ap` unconditionally. -/
@[expose] def ArithProg.dropZero (ap : ArithProg) : ArithProg :=
  if ap.count = 0 then ArithProg.empty
  else if ap.start = 0 then
    if ap.count = 1 ∨ ap.step = 0 then ArithProg.empty
    else ⟨ap.step, ap.step, ap.count - 1⟩
  else ap

theorem ArithProg.mem_dropZero_iff (ap : ArithProg) (x : ℕ) :
    ap.dropZero.mem x ↔ 0 < x ∧ ap.mem x := by
  dsimp only [ArithProg.dropZero]
  by_cases hc0 : ap.count = 0
  · rw [ite_eq_left hc0, ArithProg.mem_iff, ArithProg.mem_iff]; simp [hc0]
  · rw [ite_eq_right hc0]
    by_cases hs0 : ap.start = 0
    · rw [ite_eq_left hs0]
      by_cases h10 : ap.count = 1 ∨ ap.step = 0
      · rw [ite_eq_left h10]
        simp only [ArithProg.mem_empty, false_iff, not_and]
        intro hx ⟨k, hk, heq⟩
        rcases h10 with hc1 | hst0
        · have : k = 0 := by omega
          subst this; omega
        · simp [hs0, hst0] at heq; omega
      · rw [ite_eq_right h10]
        have hstep : 0 < ap.step := by omega
        rw [ArithProg.mem_iff, ArithProg.mem_iff]
        dsimp only
        constructor
        · rintro ⟨k, hk, rfl⟩
          refine ⟨by omega, k + 1, by omega, ?_⟩
          rw [hs0, Nat.zero_add, Nat.add_mul, Nat.one_mul]; omega
        · rintro ⟨hx, k, hk, rfl⟩
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp [hs0] at hx
          · refine ⟨k - 1, by omega, ?_⟩
            have := Nat.sub_mul k 1 ap.step; rw [Nat.one_mul] at this
            have : ap.step ≤ k * ap.step := by
              have := Nat.mul_le_mul_right ap.step hkpos; simpa using this
            omega
    · rw [ite_eq_right hs0]
      constructor
      · intro hx; exact ⟨by obtain ⟨k, _, rfl⟩ := hx; omega, hx⟩
      · exact And.right

/-- Reflect an arithmetic progression `ap` across `ℓ` via `δ ↦ ℓ - δ`. -/
@[expose] def ArithProg.reflect (ℓ : ℕ) (ap : ArithProg) : ArithProg :=
  if ap.count = 0 then ArithProg.empty
  else ⟨ℓ - (ap.start + (ap.count - 1) * ap.step), ap.step, ap.count⟩

theorem ArithProg.mem_reflect_iff {ℓ : ℕ} {ap : ArithProg}
    (hle : ∀ δ, ap.mem δ → δ ≤ ℓ) (x : ℕ) :
    (ap.reflect ℓ).mem x ↔ x ≤ ℓ ∧ ap.mem (ℓ - x) := by
  dsimp only [ArithProg.reflect]
  by_cases hc0 : ap.count = 0
  · rw [ite_eq_left hc0, ArithProg.mem_iff, ArithProg.mem_iff]; simp [hc0]
  · rw [ite_eq_right hc0]
    have hlast_le : ap.start + (ap.count - 1) * ap.step ≤ ℓ :=
      hle _ ⟨ap.count - 1, by omega, rfl⟩
    rw [ArithProg.mem_iff, ArithProg.mem_iff]
    dsimp only
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hkd : k * ap.step ≤ (ap.count - 1) * ap.step := Nat.mul_le_mul_right _ (by omega)
      have hsub : (ap.count - 1 - k) * ap.step + k * ap.step = (ap.count - 1) * ap.step := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      refine ⟨by omega, ap.count - 1 - k, by omega, by omega⟩
    · rintro ⟨hxle, k, hk, heq⟩
      have hkd : k * ap.step ≤ (ap.count - 1) * ap.step := Nat.mul_le_mul_right _ (by omega)
      have hsub : (ap.count - 1 - k) * ap.step + k * ap.step = (ap.count - 1) * ap.step := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      exact ⟨ap.count - 1 - k, by omega, by omega⟩

end ArithProgOps

end Papers.arxiv_2404_17502
