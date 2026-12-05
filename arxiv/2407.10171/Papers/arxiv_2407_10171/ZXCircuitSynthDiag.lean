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

import Mathlib.Data.Finset.Max
import Papers.arxiv_2407_10171.ZXUnfuse

/-!
# Interval-Colored Unfused ZX-Diagram and Grid Wire Geometry (Section 5)

This module constructs the interval-colored unfused ZX-diagram `SynthCtx.diag`, proves its
fusion equivalence `SynthCtx.equiv : IsFusionEquiv ctx.diag D` via
`isFusionEquiv_of_fiberUnfusing`, and verifies collision-free horizontal/vertical grid wire
geometry `SynthCtx.wire_geom` for Section 5 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:768-787`).

## Main definitions

* `Papers.arxiv_2407_10171.SynthCtx`, `Papers.arxiv_2407_10171.SynthCtx.diag`,
  `Papers.arxiv_2407_10171.SynthCtx.qubit`, `Papers.arxiv_2407_10171.SynthCtx.time`.

## Main results

* `Papers.arxiv_2407_10171.SynthCtx.equiv`.
* `Papers.arxiv_2407_10171.SynthCtx.wire_geom`.
-/

public section

namespace Papers.arxiv_2407_10171

section SynthDiagram

/-- Bundled proper interval coloring and boundary-wire data for synthesizing a `Q`-qubit circuit
from a ZX-diagram `D` under wire permutation `ord`. -/
structure SynthCtx (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) (Q : ℕ) where
  /-- Proper `Q`-coloring of the closed track intervals `[trackL u, trackR u]`. -/
  col : {x // IsTrack D x} → Fin Q
  /-- Overlapping distinct tracks receive distinct colors. -/
  hcol : ∀ u v, u ≠ v → trackL D ord u ≤ trackR D ord v →
    trackL D ord v ≤ trackR D ord u → col u ≠ col v
  /-- Unique wire incident to each input node. -/
  inWire : Fin D.numIn → Fin D.numWires
  /-- Incidence witness for `inWire`. -/
  hinWire_inc : ∀ i, D.src (inWire i) = .input i ∨ D.tgt (inWire i) = .input i
  /-- Each input wire is a boundary track. -/
  hinWire_tr : ∀ i, IsTrack D (.inl (inWire i))
  /-- Unique wire incident to each output node. -/
  outWire : Fin D.numOut → Fin D.numWires
  /-- Incidence witness for `outWire`. -/
  houtWire_inc : ∀ o, D.src (outWire o) = .output o ∨ D.tgt (outWire o) = .output o
  /-- Each output wire is a boundary track. -/
  houtWire_tr : ∀ o, IsTrack D (.inl (outWire o))
  /-- Input qubits are pairwise distinct. -/
  hinQ_inj : Function.Injective (fun i ↦ col ⟨.inl (inWire i), hinWire_tr i⟩)
  /-- Output qubits are pairwise distinct. -/
  houtQ_inj : Function.Injective (fun o ↦ col ⟨.inl (outWire o), houtWire_tr o⟩)
  /-- Free qubit unused by any input wire (used for isolated spiders). -/
  qFree : Fin Q
  /-- `qFree` does not collide with any input qubit. -/
  hqFree : ∀ i, col ⟨.inl (inWire i), hinWire_tr i⟩ ≠ qFree
  /-- Positivity of the qubit budget `Q`. -/
  hQpos : 0 < Q

variable {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires} {Q : ℕ}

/-- Qubit assigned to open input wire `i`. -/
def SynthCtx.inQ (ctx : SynthCtx D ord Q) (i : Fin D.numIn) : Fin Q :=
  ctx.col ⟨.inl (ctx.inWire i), ctx.hinWire_tr i⟩

/-- Injectivity of `SynthCtx.inQ`. -/
theorem SynthCtx.inQ_inj (ctx : SynthCtx D ord Q) : Function.Injective ctx.inQ :=
  ctx.hinQ_inj

/-- Qubit assigned to open output wire `o`. -/
def SynthCtx.outQ (ctx : SynthCtx D ord Q) (o : Fin D.numOut) : Fin Q :=
  ctx.col ⟨.inl (ctx.outWire o), ctx.houtWire_tr o⟩

/-- Injectivity of `SynthCtx.outQ`. -/
theorem SynthCtx.outQ_inj (ctx : SynthCtx D ord Q) : Function.Injective ctx.outQ :=
  ctx.houtQ_inj

/-- Canonical qubit assigned to spider `s` of `D`. -/
noncomputable def SynthCtx.spQ (ctx : SynthCtx D ord Q) (s : Fin D.numSpiders) : Fin Q := by
  classical
  exact if h : IsTrack D (.inr s) then ctx.col ⟨.inr s, h⟩
    else if h2 : ∃ e, incSpider D s e ∧ IsTrack D (.inl e) then
      ctx.col ⟨.inl (Classical.choose h2), (Classical.choose_spec h2).2⟩
    else ctx.qFree

private lemma SynthCtx.spQ_deg1Bdry (ctx : SynthCtx D ord Q) {s : Fin D.numSpiders}
    {e : Fin D.numWires} (hinc : incSpider D s e) (hnt : ¬ IsTrack D (.inr s)) :
    ∃ he : IsTrack D (.inl e), ctx.spQ s = ctx.col ⟨.inl e, he⟩ := by
  classical
  have huniq : ∀ e', incSpider D s e' → e' = e := fun e' he' ↦ by
    by_contra hne
    exact hnt (isTrack_inr_iff.mpr (Or.inl (isMultiSpider_iff.mpr ⟨e', e, hne, he', hinc⟩)))
  have htr : IsTrack D (.inl e) := isTrack_inl_iff.mpr fun hsp ↦
    hnt (isTrack_inr_iff.mpr (Or.inr (isDeg1SpSpider_iff.mpr ⟨e, hinc, hsp, huniq⟩)))
  refine ⟨htr, ?_⟩
  have hex : ∃ e', incSpider D s e' ∧ IsTrack D (.inl e') := ⟨e, hinc, htr⟩
  simp only [SynthCtx.spQ, hnt, hex, ↓reduceDIte]
  congr 1; apply Subtype.ext; exact congrArg Sum.inl (huniq _ (Classical.choose_spec hex).1)

/-- Endpoint selector `false ↦ src`, `true ↦ tgt` for wire `e`. -/
abbrev epNode (D : ZXDiagram) (e : Fin D.numWires) (b : Bool) : D.Node :=
  if b then D.tgt e else D.src e

private lemma incSpider_of_epNode {D : ZXDiagram} {e b s} (h : epNode D e b = .spider s) :
    incSpider D s e :=
  incSpider_iff.mpr (by cases b with | false => exact Or.inl h | true => exact Or.inr h)

/-- Predicate that endpoint `(e, b)` of `D` is a spider. -/
abbrev isMainCopy (D : ZXDiagram) (p : Fin D.numWires × Bool) : Prop :=
  ∃ s, epNode D p.1 p.2 = .spider s

/-- Predicate that boundary wire `e` requires an auxiliary merge/split copy because its qubit
differs from its incident spider's canonical qubit. -/
def SynthCtx.isAux (ctx : SynthCtx D ord Q) (e : Fin D.numWires) : Prop :=
  ∃ (he : IsTrack D (.inl e)) (s : Fin D.numSpiders),
    incSpider D s e ∧ ctx.col ⟨.inl e, he⟩ ≠ ctx.spQ s

/-- Unfolding characterization of `SynthCtx.isAux`. -/
theorem SynthCtx.isAux_iff (ctx : SynthCtx D ord Q) {e : Fin D.numWires} :
    ctx.isAux e ↔ ∃ (he : IsTrack D (.inl e)) (s : Fin D.numSpiders),
      incSpider D s e ∧ ctx.col ⟨.inl e, he⟩ ≠ ctx.spQ s := by rfl

/-- Index type of spider copies in `ctx.diag`: main wire-incident copies, auxiliary merge/split
copies, and isolated spiders. -/
abbrev SynthCtx.CopyType (ctx : SynthCtx D ord Q) : Type :=
  {p : Fin D.numWires × Bool // isMainCopy D p} ⊕
    ({e : Fin D.numWires // ctx.isAux e} ⊕ {s : Fin D.numSpiders // isIsoSpider D s})

@[implicit_reducible]
private noncomputable def SynthCtx.fintypeCopyType (ctx : SynthCtx D ord Q) :
    Fintype ctx.CopyType := by
  classical exact Fintype.ofFinite _

/-- Number of spider copies in `ctx.diag`. -/
noncomputable def SynthCtx.nSp' (ctx : SynthCtx D ord Q) : ℕ :=
  @Fintype.card ctx.CopyType ctx.fintypeCopyType

/-- Bijection between `ctx.CopyType` and `Fin ctx.nSp'`. -/
noncomputable def SynthCtx.eCopy (ctx : SynthCtx D ord Q) :
    ctx.CopyType ≃ Fin ctx.nSp' :=
  @Fintype.equivFin ctx.CopyType ctx.fintypeCopyType

/-- Spider of `D` owned by copy `c`. -/
noncomputable def SynthCtx.copyOwner (ctx : SynthCtx D ord Q) :
    ctx.CopyType → Fin D.numSpiders := fun
  | .inl ⟨_, hp⟩ => Classical.choose hp
  | .inr (.inl ⟨_, he⟩) => Classical.choose (Classical.choose_spec he)
  | .inr (.inr ⟨s, _⟩) => s

/-- Owner of a main copy at spider endpoint `h`. -/
theorem SynthCtx.copyOwner_main (ctx : SynthCtx D ord Q) {e b s}
    (h : epNode D e b = .spider s) :
    ctx.copyOwner (.inl ⟨(e, b), ⟨s, h⟩⟩) = s :=
  ZXNode.spider.inj ((Classical.choose_spec (⟨s, h⟩ : isMainCopy D (e, b))).symm.trans h)

/-- Owner of an auxiliary copy on wire `e` is incident to `e`. -/
theorem SynthCtx.copyOwner_aux (ctx : SynthCtx D ord Q) {e} (he : ctx.isAux e) :
    incSpider D (ctx.copyOwner (.inr (.inl ⟨e, he⟩))) e :=
  (Classical.choose_spec (Classical.choose_spec he)).1

/-- Owner of an auxiliary copy on wire `e` equals any spider incident to `e`. -/
theorem SynthCtx.copyOwner_aux_eq (ctx : SynthCtx D ord Q) {e s} (he : ctx.isAux e)
    (hinc : incSpider D s e) :
    ctx.copyOwner (.inr (.inl ⟨e, he⟩)) = s := by
  have hsp : wireClass D e ≠ .spSp := isTrack_inl_iff.mp (Classical.choose he)
  rcases incSpider_iff.mp (ctx.copyOwner_aux he) with h1 | h1 <;>
  rcases incSpider_iff.mp hinc with h2 | h2
  · exact ZXNode.spider.inj (h1.symm.trans h2)
  · exact absurd (wireClass_eq_spSp_iff.mpr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩) hsp
  · exact absurd (wireClass_eq_spSp_iff.mpr ⟨⟨_, h2⟩, ⟨_, h1⟩⟩) hsp
  · exact ZXNode.spider.inj (h1.symm.trans h2)

/-- Owner of an isolated spider copy is `s`. -/
theorem SynthCtx.copyOwner_iso (ctx : SynthCtx D ord Q) {s} (h : isIsoSpider D s) :
    ctx.copyOwner (.inr (.inr ⟨s, h⟩)) = s := by rfl

/-- Qubit assigned to spider copy `c`. -/
noncomputable def SynthCtx.copyQubit (ctx : SynthCtx D ord Q) : ctx.CopyType → Fin Q := fun
  | .inl c => ctx.spQ (ctx.copyOwner (.inl c))
  | .inr (.inl ⟨e, he⟩) => ctx.col ⟨.inl e, Classical.choose he⟩
  | .inr (.inr _) => ctx.qFree

/-- `copyQubit` on a main copy. -/
theorem SynthCtx.copyQubit_main (ctx : SynthCtx D ord Q) (c : {p // isMainCopy D p}) :
    ctx.copyQubit (.inl c) = ctx.spQ (ctx.copyOwner (.inl c)) := by rfl

/-- `copyQubit` on an auxiliary copy differs from its owner's canonical qubit. -/
theorem SynthCtx.copyQubit_aux_ne (ctx : SynthCtx D ord Q) {e} (he : ctx.isAux e) :
    ctx.copyQubit (.inr (.inl ⟨e, he⟩)) ≠ ctx.spQ (ctx.copyOwner (.inr (.inl ⟨e, he⟩))) :=
  (Classical.choose_spec (Classical.choose_spec he)).2

/-- `copyQubit` on an isolated copy is `qFree`. -/
theorem SynthCtx.copyQubit_iso (ctx : SynthCtx D ord Q) (s : {s // isIsoSpider D s}) :
    ctx.copyQubit (.inr (.inr s)) = ctx.qFree := by rfl

/-- Predicate that wire `e` is a spider-to-spider wire whose two endpoints share a qubit. -/
def SynthCtx.isHorizSpSp (ctx : SynthCtx D ord Q) (e : Fin D.numWires) : Prop :=
  ∃ s₁ s₂, D.src e = .spider s₁ ∧ D.tgt e = .spider s₂ ∧ ctx.spQ s₁ = ctx.spQ s₂

/-- Unfolding characterization of `SynthCtx.isHorizSpSp`. -/
theorem SynthCtx.isHorizSpSp_iff (ctx : SynthCtx D ord Q) {e : Fin D.numWires} :
    ctx.isHorizSpSp e ↔
      ∃ s₁ s₂, D.src e = .spider s₁ ∧ D.tgt e = .spider s₂ ∧ ctx.spQ s₁ = ctx.spQ s₂ := by rfl

/-- Time coordinate assigned to spider copy `c`. -/
noncomputable def SynthCtx.copyTime (ctx : SynthCtx D ord Q) : ctx.CopyType → ℕ := by
  classical
  exact fun
  | .inl ⟨(e, b), _⟩ =>
    if b = true ∧ ctx.isHorizSpSp e then D.numSpiders + 2 * (ord e).1 + 2
    else D.numSpiders + 2 * (ord e).1 + 1
  | .inr (.inl ⟨e, _⟩) => D.numSpiders + 2 * (ord e).1 + 1
  | .inr (.inr ⟨s, _⟩) => 1 + s.1

/-- `copyTime` on a main copy. -/
theorem SynthCtx.copyTime_main (ctx : SynthCtx D ord Q) {e b} (hm : isMainCopy D (e, b)) :
    ctx.copyTime (.inl ⟨(e, b), hm⟩) = by
      classical
      exact if b = true ∧ ctx.isHorizSpSp e then D.numSpiders + 2 * (ord e).1 + 2
        else D.numSpiders + 2 * (ord e).1 + 1 := by rfl

/-- `copyTime` on an auxiliary copy. -/
theorem SynthCtx.copyTime_aux (ctx : SynthCtx D ord Q) {e} (ha : ctx.isAux e) :
    ctx.copyTime (.inr (.inl ⟨e, ha⟩)) = D.numSpiders + 2 * (ord e).1 + 1 := by rfl

/-- `copyTime` on an isolated copy. -/
theorem SynthCtx.copyTime_iso (ctx : SynthCtx D ord Q) {s} (hi : isIsoSpider D s) :
    ctx.copyTime (.inr (.inr ⟨s, hi⟩)) = 1 + s.1 := by rfl

/-- Every spider copy has time coordinate in `[1, D.numSpiders + 2 * D.numWires]`. -/
theorem SynthCtx.copyTime_bounds (ctx : SynthCtx D ord Q) (c : ctx.CopyType) :
    1 ≤ ctx.copyTime c ∧ ctx.copyTime c ≤ D.numSpiders + 2 * D.numWires := by
  rcases c with ⟨⟨e, b⟩, _⟩ | ⟨e, _⟩ | ⟨s, _⟩
  · dsimp only [SynthCtx.copyTime]; split_ifs <;> (have := (ord e).isLt; omega)
  · dsimp only [SynthCtx.copyTime]; have := (ord e).isLt; omega
  · dsimp only [SynthCtx.copyTime]; have := s.isLt; omega

/-- Distinct spider copies occupy distinct `(time, qubit)` grid positions. -/
theorem SynthCtx.copyPos_inj (ctx : SynthCtx D ord Q) {c₁ c₂ : ctx.CopyType}
    (ht : ctx.copyTime c₁ = ctx.copyTime c₂) (hq : ctx.copyQubit c₁ = ctx.copyQubit c₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨e₁, b₁⟩, h₁⟩ | ⟨e₁, h₁⟩ | ⟨s₁, h₁⟩ <;>
  rcases c₂ with ⟨⟨e₂, b₂⟩, h₂⟩ | ⟨e₂, h₂⟩ | ⟨s₂, h₂⟩
  · have he12 : e₁ = e₂ := ord.injective (by
      dsimp only [SynthCtx.copyTime] at ht; split_ifs at ht <;> exact Fin.ext (by omega))
    subst he12
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso
      obtain ⟨s₁, s₂, hs₁, hs₂⟩ : ∃ s₁ s₂, D.src e₁ = .spider s₁ ∧ D.tgt e₁ = .spider s₂ := by
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · exact ⟨Classical.choose h₁, Classical.choose h₂,
            Classical.choose_spec h₁, Classical.choose_spec h₂⟩
        · exact ⟨Classical.choose h₂, Classical.choose h₁,
            Classical.choose_spec h₂, Classical.choose_spec h₁⟩
        · exact absurd rfl hb
      have hq_eq : ctx.spQ s₁ = ctx.spQ s₂ := by
        dsimp only [SynthCtx.copyQubit] at hq
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · rw [ctx.copyOwner_main (b := false) hs₁, ctx.copyOwner_main (b := true) hs₂] at hq
          exact hq
        · rw [ctx.copyOwner_main (b := true) hs₂, ctx.copyOwner_main (b := false) hs₁] at hq
          exact hq.symm
        · exact absurd rfl hb
      have hhor : ctx.isHorizSpSp e₁ := ⟨s₁, s₂, hs₁, hs₂, hq_eq⟩
      dsimp only [SynthCtx.copyTime] at ht
      cases b₁ <;> cases b₂ <;> simp only [hhor, and_true, Bool.false_eq_true, ↓reduceIte] at ht
      · exact absurd rfl hb
      · omega
      · omega
      · exact absurd rfl hb
  · exfalso
    have he12 : e₁ = e₂ := ord.injective (by
      dsimp only [SynthCtx.copyTime] at ht; split_ifs at ht <;> exact Fin.ext (by omega))
    subst he12
    have hinc : incSpider D (ctx.copyOwner (.inl ⟨(e₁, b₁), h₁⟩)) e₁ :=
      incSpider_of_epNode (Classical.choose_spec h₁)
    have ho_eq := ctx.copyOwner_aux_eq h₂ hinc
    have hne := ctx.copyQubit_aux_ne h₂
    rw [ho_eq] at hne; exact hne hq.symm
  · exfalso; dsimp only [SynthCtx.copyTime] at ht; have := s₂.isLt; split_ifs at ht <;> omega
  · exfalso
    have he12 : e₁ = e₂ := ord.injective (by
      dsimp only [SynthCtx.copyTime] at ht; split_ifs at ht <;> exact Fin.ext (by omega))
    subst he12
    have hinc : incSpider D (ctx.copyOwner (.inl ⟨(e₁, b₂), h₂⟩)) e₁ :=
      incSpider_of_epNode (Classical.choose_spec h₂)
    have ho_eq := ctx.copyOwner_aux_eq h₁ hinc
    have hne := ctx.copyQubit_aux_ne h₁
    rw [ho_eq] at hne; exact hne hq
  · have he12 : e₁ = e₂ := ord.injective (by
      dsimp only [SynthCtx.copyTime] at ht; exact Fin.ext (by omega))
    subst he12; rfl
  · exfalso; dsimp only [SynthCtx.copyTime] at ht; have := s₂.isLt; omega
  · exfalso; dsimp only [SynthCtx.copyTime] at ht; have := s₁.isLt; split_ifs at ht <;> omega
  · exfalso; dsimp only [SynthCtx.copyTime] at ht; have := s₁.isLt; omega
  · dsimp only [SynthCtx.copyTime] at ht
    exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Subtype.ext (Fin.ext (show s₁.1 = s₂.1 by omega)))

/-- Auxiliary-copy tiebreaker bit (`1` for `.aux`, `0` otherwise). -/
def SynthCtx.auxBit (ctx : SynthCtx D ord Q) : ctx.CopyType → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- Globally injective linear rank on spider copies placing every auxiliary copy immediately after
its same-time main copy. -/
noncomputable def SynthCtx.copyRank (ctx : SynthCtx D ord Q) (c : ctx.CopyType) : ℕ :=
  Q * (2 * ctx.copyTime c + ctx.auxBit c) + (ctx.copyQubit c).1

/-- `copyRank` for a main copy is strictly smaller than for a same-time auxiliary copy. -/
theorem SynthCtx.copyRank_main_lt_aux (ctx : SynthCtx D ord Q) {p_m : {p // isMainCopy D p}}
    {e : Fin D.numWires} {ha : ctx.isAux e}
    (ht : ctx.copyTime (.inl p_m) = ctx.copyTime (.inr (.inl ⟨e, ha⟩))) :
    ctx.copyRank (.inl p_m) < ctx.copyRank (.inr (.inl ⟨e, ha⟩)) := by
  dsimp only [SynthCtx.copyRank, SynthCtx.auxBit]
  simp only [Nat.add_zero, ht]
  have hq1 := (ctx.copyQubit (.inl p_m)).isLt
  have hmul : Q * (2 * ctx.copyTime (.inr (.inl ⟨e, ha⟩))) + Q =
      Q * (2 * ctx.copyTime (.inr (.inl ⟨e, ha⟩)) + 1) := by ring
  omega

private lemma SynthCtx.copyRank_inj (ctx : SynthCtx D ord Q) : Function.Injective ctx.copyRank := by
  intro c₁ c₂ heq
  have hq1 : (ctx.copyQubit c₁).1 < Q := (ctx.copyQubit c₁).isLt
  have hq2 : (ctx.copyQubit c₂).1 < Q := (ctx.copyQubit c₂).isLt
  have hq_eq : ctx.copyQubit c₁ = ctx.copyQubit c₂ := by
    apply Fin.ext
    have h1 : ctx.copyRank c₁ % Q = (ctx.copyQubit c₁).1 := by
      dsimp only [SynthCtx.copyRank]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq1]
    have h2 : ctx.copyRank c₂ % Q = (ctx.copyQubit c₂).1 := by
      dsimp only [SynthCtx.copyRank]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
    rw [← h1, ← h2, heq]
  have hdiv : 2 * ctx.copyTime c₁ + ctx.auxBit c₁ = 2 * ctx.copyTime c₂ + ctx.auxBit c₂ := by
    have h1 : ctx.copyRank c₁ / Q = 2 * ctx.copyTime c₁ + ctx.auxBit c₁ := by
      dsimp only [SynthCtx.copyRank]
      rw [Nat.mul_add_div ctx.hQpos, Nat.div_eq_of_lt hq1, Nat.add_zero]
    have h2 : ctx.copyRank c₂ / Q = 2 * ctx.copyTime c₂ + ctx.auxBit c₂ := by
      dsimp only [SynthCtx.copyRank]
      rw [Nat.mul_add_div ctx.hQpos, Nat.div_eq_of_lt hq2, Nat.add_zero]
    rw [← h1, ← h2, heq]
  have hbit : ∀ c : ctx.CopyType, ctx.auxBit c ≤ 1 := by
    intro c; rcases c with _ | _ | _ <;> simp [SynthCtx.auxBit]
  have ht_eq : ctx.copyTime c₁ = ctx.copyTime c₂ := by
    have := hbit c₁; have := hbit c₂; omega
  exact ctx.copyPos_inj ht_eq hq_eq

/-- Predicate that copy `c` is not the minimum-rank copy in its spider fiber. -/
def SynthCtx.hasSmaller (ctx : SynthCtx D ord Q) (c : ctx.CopyType) : Prop :=
  ∃ c' : ctx.CopyType, ctx.copyOwner c' = ctx.copyOwner c ∧ ctx.copyRank c' < ctx.copyRank c

/-- Unfolding characterization of `SynthCtx.hasSmaller`. -/
theorem SynthCtx.hasSmaller_iff (ctx : SynthCtx D ord Q) {c : ctx.CopyType} :
    ctx.hasSmaller c ↔
      ∃ c' : ctx.CopyType,
        ctx.copyOwner c' = ctx.copyOwner c ∧ ctx.copyRank c' < ctx.copyRank c := by
  rfl

private lemma SynthCtx.parent_exists (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) :
    ∃ p : ctx.CopyType, ctx.copyOwner p = ctx.copyOwner c.1 ∧ ctx.copyRank p < ctx.copyRank c.1 ∧
      ((∃ (p_m c_m : {p : Fin D.numWires × Bool // isMainCopy D p}),
          p = .inl p_m ∧ c.1 = .inl c_m ∧
          ctx.copyQubit p = ctx.copyQubit c.1 ∧ ctx.copyTime p < ctx.copyTime c.1 ∧
          ∀ m : ctx.CopyType, ctx.copyOwner m = ctx.copyOwner c.1 →
            ctx.copyQubit m = ctx.copyQubit c.1 →
            ctx.copyTime m < ctx.copyTime c.1 → ctx.copyTime m ≤ ctx.copyTime p) ∨
       (∃ (e : Fin D.numWires) (ha : ctx.isAux e)
            (p_m : {p : Fin D.numWires × Bool // isMainCopy D p}),
          c.1 = .inr (.inl ⟨e, ha⟩) ∧ p = .inl p_m ∧ p_m.1.1 = e ∧
          ctx.copyTime p = ctx.copyTime c.1 ∧ ctx.copyQubit p ≠ ctx.copyQubit c.1)) := by
  classical
  rcases c with ⟨c, hc⟩
  rcases c with ⟨⟨e, b⟩, hm⟩ | ⟨e, ha⟩ | ⟨s, hiso⟩
  · let s := ctx.copyOwner (.inl ⟨(e, b), hm⟩)
    let prevSet : Finset ctx.CopyType := Finset.univ.filter fun m ↦
      ctx.copyOwner m = s ∧ (match m with | .inl _ => True | _ => False) ∧
      ctx.copyTime m < ctx.copyTime (.inl ⟨(e, b), hm⟩)
    have hne_prev : prevSet.Nonempty := by
      obtain ⟨c', ho', hlt'⟩ := hc
      rcases c' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', ha'⟩ | ⟨s', hiso'⟩
      · have ht_lt : ctx.copyTime (.inl ⟨(e', b'), hm'⟩) < ctx.copyTime (.inl ⟨(e, b), hm⟩) := by
          by_contra hge
          have hle : ctx.copyTime (.inl ⟨(e, b), hm⟩) ≤ ctx.copyTime (.inl ⟨(e', b'), hm'⟩) :=
            not_lt.mp hge
          rcases lt_or_eq_of_le hle with hgt | heq
          · dsimp only [SynthCtx.copyRank, SynthCtx.auxBit] at hlt'
            simp only [Nat.add_zero] at hlt'
            have hq2 := (ctx.copyQubit (.inl ⟨(e, b), hm⟩)).isLt
            have hmul : Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) + Q ≤
                Q * (2 * ctx.copyTime (.inl ⟨(e', b'), hm'⟩)) := by
              calc Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) + Q
                  = Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩) + 1) := by ring
                _ ≤ Q * (2 * ctx.copyTime (.inl ⟨(e', b'), hm'⟩)) :=
                    Nat.mul_le_mul_left Q (by omega)
            omega
          · have hqq :
                ctx.copyQubit (.inl ⟨(e, b), hm⟩) = ctx.copyQubit (.inl ⟨(e', b'), hm'⟩) := by
              dsimp only [SynthCtx.copyQubit]; exact congrArg ctx.spQ ho'.symm
            exact lt_irrefl _ ((ctx.copyPos_inj heq hqq) ▸ hlt')
        exact ⟨.inl ⟨(e', b'), hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho', trivial, ht_lt⟩⟩
      · have hinc' : incSpider D s e' := by
          have h := ctx.copyOwner_aux ha'; rw [ho'] at h; exact h
        obtain ⟨b', hb'⟩ : ∃ b', epNode D e' b' = .spider s := by
          rcases incSpider_iff.mp hinc' with h1 | h1
          · exact ⟨false, h1⟩
          · exact ⟨true, h1⟩
        have hno_hor : ¬ ctx.isHorizSpSp e' := by
          rintro ⟨_, _, hs₁, ht₁, _⟩
          exact isTrack_inl_iff.mp (Classical.choose ha')
            (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
        have htm_eq : ctx.copyTime (.inl ⟨(e', b'), ⟨s, hb'⟩⟩) =
            ctx.copyTime (.inr (.inl ⟨e', ha'⟩)) := by
          dsimp only [SynthCtx.copyTime]; simp [hno_hor]
        have htm_lt : ctx.copyTime (.inl ⟨(e', b'), ⟨s, hb'⟩⟩) <
            ctx.copyTime (.inl ⟨(e, b), hm⟩) := by
          rw [htm_eq]
          by_contra hge
          have hle : ctx.copyTime (.inl ⟨(e, b), hm⟩) ≤ ctx.copyTime (.inr (.inl ⟨e', ha'⟩)) :=
            not_lt.mp hge
          dsimp only [SynthCtx.copyRank, SynthCtx.auxBit] at hlt'
          simp only [Nat.add_zero] at hlt'
          have hq2 := (ctx.copyQubit (.inl ⟨(e, b), hm⟩)).isLt
          have hmul : Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) + Q ≤
              Q * (2 * ctx.copyTime (.inr (.inl ⟨e', ha'⟩)) + 1) := by
            calc Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) + Q
                = Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩) + 1) := by ring
              _ ≤ Q * (2 * ctx.copyTime (.inr (.inl ⟨e', ha'⟩)) + 1) :=
                  Nat.mul_le_mul_left Q (by omega)
          omega
        exact ⟨.inl ⟨(e', b'), ⟨s, hb'⟩⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ctx.copyOwner_main hb', trivial, htm_lt⟩⟩
      · exfalso
        have hinc : incSpider D s e := incSpider_of_epNode (Classical.choose_spec hm)
        have hs' : s' = s := ho'
        exact isIsoSpider_iff.mp hiso' e (hs'.symm ▸ hinc)
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image prevSet ctx.copyTime hne_prev
    obtain ⟨hp_own, hp_main, hp_tlt⟩ := (Finset.mem_filter.mp hp_mem).2
    cases hp_eq : p with
    | inr _ => rw [hp_eq] at hp_main; exact hp_main.elim
    | inl cp =>
      rw [hp_eq] at hp_own hp_tlt
      have hp_q : ctx.copyQubit (.inl cp) = ctx.copyQubit (.inl ⟨(e, b), hm⟩) := by
        dsimp only [SynthCtx.copyQubit]; exact congrArg ctx.spQ hp_own
      have hp_rlt : ctx.copyRank (.inl cp) < ctx.copyRank (.inl ⟨(e, b), hm⟩) := by
        dsimp only [SynthCtx.copyRank, SynthCtx.auxBit]
        simp only [Nat.add_zero]
        have hq1 := (ctx.copyQubit (.inl cp)).isLt
        have hmul : Q * (2 * ctx.copyTime (.inl cp)) + Q ≤
            Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) := by
          calc Q * (2 * ctx.copyTime (.inl cp)) + Q
              = Q * (2 * ctx.copyTime (.inl cp) + 1) := by ring
            _ ≤ Q * (2 * ctx.copyTime (.inl ⟨(e, b), hm⟩)) := Nat.mul_le_mul_left Q (by omega)
        omega
      refine ⟨.inl cp, hp_own, hp_rlt, Or.inl ⟨cp, ⟨(e, b), hm⟩, rfl, rfl, hp_q, hp_tlt,
        fun m hm_own hm_q hm_tlt ↦ ?_⟩⟩
      cases m with
      | inl cm =>
        rw [← hp_eq]
        exact hp_max (.inl cm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_own, trivial, hm_tlt⟩)
      | inr m' =>
        cases m' with
        | inl em =>
          exfalso
          have hne := ctx.copyQubit_aux_ne em.2
          rw [hm_own] at hne; exact hne hm_q
        | inr sm =>
          exfalso
          have hinc : incSpider D s e := incSpider_of_epNode (Classical.choose_spec hm)
          have hs_eq : sm.1 = s := hm_own
          exact isIsoSpider_iff.mp sm.2 e (hs_eq.symm ▸ hinc)
  · let s := ctx.copyOwner (.inr (.inl ⟨e, ha⟩))
    obtain ⟨b, hb⟩ : ∃ b, epNode D e b = .spider s := by
      rcases incSpider_iff.mp (ctx.copyOwner_aux ha) with h1 | h1
      · exact ⟨false, h1⟩
      · exact ⟨true, h1⟩
    let p_m : {p : Fin D.numWires × Bool // isMainCopy D p} := ⟨(e, b), ⟨s, hb⟩⟩
    have hno_hor : ¬ ctx.isHorizSpSp e := by
      rintro ⟨_, _, hs₁, ht₁, _⟩
      exact isTrack_inl_iff.mp (Classical.choose ha)
        (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
    have hp_t : ctx.copyTime (.inl p_m) = ctx.copyTime (.inr (.inl ⟨e, ha⟩)) := by
      dsimp only [p_m, SynthCtx.copyTime]; simp [hno_hor]
    have hp_own : ctx.copyOwner (.inl p_m) = s := ctx.copyOwner_main hb
    have hp_rlt : ctx.copyRank (.inl p_m) < ctx.copyRank (.inr (.inl ⟨e, ha⟩)) :=
      ctx.copyRank_main_lt_aux hp_t
    have hp_qne : ctx.copyQubit (.inl p_m) ≠ ctx.copyQubit (.inr (.inl ⟨e, ha⟩)) := by
      dsimp only [SynthCtx.copyQubit, p_m]; rw [ctx.copyOwner_main hb]
      exact (ctx.copyQubit_aux_ne ha).symm
    exact ⟨.inl p_m, hp_own, hp_rlt, Or.inr ⟨e, ha, p_m, rfl, rfl, rfl, hp_t, hp_qne⟩⟩
  · exfalso
    obtain ⟨c', ho', hlt'⟩ := hc
    rcases c' with ⟨⟨e', b'⟩, hm'⟩ | ⟨e', ha'⟩ | ⟨s', _⟩
    · have hm'' := Classical.choose_spec hm'
      have hs_eq : Classical.choose hm' = s := ho'
      rw [hs_eq] at hm''
      exact isIsoSpider_iff.mp hiso e' (incSpider_of_epNode hm'')
    · have h := ctx.copyOwner_aux ha'
      have hs_eq : ctx.copyOwner (.inr (.inl ⟨e', ha'⟩)) = s := ho'
      rw [hs_eq] at h; exact isIsoSpider_iff.mp hiso e' h
    · have hs' : s' = s := ho'; subst hs'; exact lt_irrefl _ hlt'

/-- Parent copy of each non-minimum copy in its spider fiber tree. -/
noncomputable def SynthCtx.parentOf (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) : ctx.CopyType :=
  Classical.choose (ctx.parent_exists c)

/-- Specification of `SynthCtx.parentOf`. -/
theorem SynthCtx.parent_spec (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) :
    ctx.copyOwner (ctx.parentOf c) = ctx.copyOwner c.1 ∧
    ctx.copyRank (ctx.parentOf c) < ctx.copyRank c.1 ∧
    ((∃ (p_m c_m : {p : Fin D.numWires × Bool // isMainCopy D p}),
        ctx.parentOf c = .inl p_m ∧ c.1 = .inl c_m ∧
        ctx.copyQubit (ctx.parentOf c) = ctx.copyQubit c.1 ∧
        ctx.copyTime (ctx.parentOf c) < ctx.copyTime c.1 ∧
        ∀ m : ctx.CopyType, ctx.copyOwner m = ctx.copyOwner c.1 →
          ctx.copyQubit m = ctx.copyQubit c.1 →
          ctx.copyTime m < ctx.copyTime c.1 → ctx.copyTime m ≤ ctx.copyTime (ctx.parentOf c)) ∨
     (∃ (e : Fin D.numWires) (ha : ctx.isAux e)
          (p_m : {p : Fin D.numWires × Bool // isMainCopy D p}),
        c.1 = .inr (.inl ⟨e, ha⟩) ∧ ctx.parentOf c = .inl p_m ∧ p_m.1.1 = e ∧
        ctx.copyTime (ctx.parentOf c) = ctx.copyTime c.1 ∧
        ctx.copyQubit (ctx.parentOf c) ≠ ctx.copyQubit c.1)) :=
  Classical.choose_spec (ctx.parent_exists c)

/-- Index type of wires in `ctx.diag`: original wires of `D` plus fiber tree edges. -/
abbrev SynthCtx.WireType (ctx : SynthCtx D ord Q) : Type :=
  Fin D.numWires ⊕ {c : ctx.CopyType // ctx.hasSmaller c}

@[implicit_reducible]
private noncomputable def SynthCtx.fintypeWireType (ctx : SynthCtx D ord Q) :
    Fintype ctx.WireType := by
  classical exact Fintype.ofFinite _

/-- Number of wires in `ctx.diag`. -/
noncomputable def SynthCtx.nWires' (ctx : SynthCtx D ord Q) : ℕ :=
  @Fintype.card ctx.WireType ctx.fintypeWireType

/-- Bijection between `ctx.WireType` and `Fin ctx.nWires'`. -/
noncomputable def SynthCtx.eWire (ctx : SynthCtx D ord Q) :
    ctx.WireType ≃ Fin ctx.nWires' :=
  @Fintype.equivFin ctx.WireType ctx.fintypeWireType

/-- Lifted endpoint of original wire `e` in `ctx.diag`. -/
noncomputable def SynthCtx.liftEp (ctx : SynthCtx D ord Q) (e : Fin D.numWires)
    (b : Bool) : ZXNode D.numIn ctx.nSp' D.numOut := by
  classical
  exact match h : epNode D e b with
  | .input i => .input i
  | .output o => .output o
  | .spider s =>
    if haux : ctx.isAux e then .spider (ctx.eCopy (.inr (.inl ⟨e, haux⟩)))
    else .spider (ctx.eCopy (.inl ⟨(e, b), ⟨s, h⟩⟩))

/-- `liftEp` at an input endpoint. -/
theorem SynthCtx.liftEp_input (ctx : SynthCtx D ord Q) {e b i} (h : epNode D e b = .input i) :
    ctx.liftEp e b = .input i := by
  classical unfold SynthCtx.liftEp; split <;> simp_all

/-- `liftEp` at an output endpoint. -/
theorem SynthCtx.liftEp_output (ctx : SynthCtx D ord Q) {e b o} (h : epNode D e b = .output o) :
    ctx.liftEp e b = .output o := by
  classical unfold SynthCtx.liftEp; split <;> simp_all

/-- `liftEp` at a spider endpoint. -/
theorem SynthCtx.liftEp_spider (ctx : SynthCtx D ord Q) {e b s} (h : epNode D e b = .spider s) :
    ctx.liftEp e b = by
      classical
      exact if haux : ctx.isAux e then .spider (ctx.eCopy (.inr (.inl ⟨e, haux⟩)))
        else .spider (ctx.eCopy (.inl ⟨(e, b), ⟨s, h⟩⟩)) := by
  classical
  unfold SynthCtx.liftEp
  split
  · rw [h] at *; cases ‹_›
  · rw [h] at *; cases ‹_›
  · rename_i s' h'
    have hs : s' = s := ZXNode.spider.inj (h'.symm.trans h)
    subst hs; rfl

/-- The interval-colored unfused ZX-diagram synthesized from `ctx`. -/
noncomputable abbrev SynthCtx.diag (ctx : SynthCtx D ord Q) : ZXDiagram :=
  { numIn := D.numIn
    numSpiders := ctx.nSp'
    numOut := D.numOut
    numWires := ctx.nWires'
    color := fun s' ↦ D.color (ctx.copyOwner (ctx.eCopy.symm s'))
    phase := fun s' ↦ by
      classical
      exact if ctx.hasSmaller (ctx.eCopy.symm s') then 0
        else D.phase (ctx.copyOwner (ctx.eCopy.symm s'))
    wireKind := fun w ↦ match ctx.eWire.symm w with
      | .inl e => D.wireKind e
      | .inr _ => .regular
    src := fun w ↦ match ctx.eWire.symm w with
      | .inl e => ctx.liftEp e false
      | .inr c => .spider (ctx.eCopy (ctx.parentOf c))
    tgt := fun w ↦ match ctx.eWire.symm w with
      | .inl e => ctx.liftEp e true
      | .inr c => .spider (ctx.eCopy c.1)
    loopless := fun w ↦ by
      classical
      cases hw : ctx.eWire.symm w with
      | inl e =>
        dsimp only
        cases hs : epNode D e false <;> cases ht : epNode D e true
        · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
        · rw [ctx.liftEp_input hs, ctx.liftEp_spider ht]; split_ifs <;> intro h <;> cases h
        · rw [ctx.liftEp_input hs, ctx.liftEp_output ht]; intro h; cases h
        · rw [ctx.liftEp_spider hs, ctx.liftEp_input ht]; split_ifs <;> intro h <;> cases h
        · rw [ctx.liftEp_spider hs, ctx.liftEp_spider ht]
          have hno_aux : ¬ ctx.isAux e := fun ha ↦
            isTrack_inl_iff.mp (Classical.choose ha)
              (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs⟩, ⟨_, ht⟩⟩)
          simp only [hno_aux, ↓reduceDIte]
          intro h
          have hc := ctx.eCopy.injective (ZXNode.spider.inj h)
          have hf := congrArg (fun x : ctx.CopyType ↦
            match x with | .inl ⟨p, _⟩ => p.2 | _ => false) hc
          cases hf
        · rw [ctx.liftEp_spider hs, ctx.liftEp_output ht]; split_ifs <;> intro h <;> cases h
        · rw [ctx.liftEp_output hs, ctx.liftEp_input ht]; intro h; cases h
        · rw [ctx.liftEp_output hs, ctx.liftEp_spider ht]; split_ifs <;> intro h <;> cases h
        · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)
      | inr c =>
        dsimp only
        intro h
        have hc := ctx.eCopy.injective (ZXNode.spider.inj h)
        have hlt := (ctx.parent_spec c).2.1
        rw [hc] at hlt; exact lt_irrefl _ hlt
    input_deg_one := fun i ↦ by
      classical
      obtain ⟨e₀, he₀, huniq⟩ := D.input_deg_one i
      refine ⟨ctx.eWire (.inl e₀), ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rcases he₀ with hs | ht
        · exact Or.inl (ctx.liftEp_input hs)
        · exact Or.inr (ctx.liftEp_input ht)
      · intro w hw
        cases hws : ctx.eWire.symm w with
        | inr c => rw [hws] at hw; dsimp only at hw; rcases hw with h | h <;> cases h
        | inl e =>
          rw [hws] at hw; dsimp only at hw
          have he_in : D.src e = .input i ∨ D.tgt e = .input i := by
            rcases hw with h | h
            · cases hs : epNode D e false with
              | input _ =>
                rw [ctx.liftEp_input hs] at h
                exact Or.inl (hs.trans (congrArg ZXNode.input (ZXNode.input.inj h)))
              | output _ => rw [ctx.liftEp_output hs] at h; cases h
              | spider _ => rw [ctx.liftEp_spider hs] at h; split_ifs at h
            · cases ht : epNode D e true with
              | input _ =>
                rw [ctx.liftEp_input ht] at h
                exact Or.inr (ht.trans (congrArg ZXNode.input (ZXNode.input.inj h)))
              | output _ => rw [ctx.liftEp_output ht] at h; cases h
              | spider _ => rw [ctx.liftEp_spider ht] at h; split_ifs at h
          have he_eq := huniq e he_in; subst he_eq
          exact ctx.eWire.symm.injective (by simp [hws])
    output_deg_one := fun o ↦ by
      classical
      obtain ⟨e₀, he₀, huniq⟩ := D.output_deg_one o
      refine ⟨ctx.eWire (.inl e₀), ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        rcases he₀ with hs | ht
        · exact Or.inl (ctx.liftEp_output hs)
        · exact Or.inr (ctx.liftEp_output ht)
      · intro w hw
        cases hws : ctx.eWire.symm w with
        | inr c => rw [hws] at hw; dsimp only at hw; rcases hw with h | h <;> cases h
        | inl e =>
          rw [hws] at hw; dsimp only at hw
          have he_out : D.src e = .output o ∨ D.tgt e = .output o := by
            rcases hw with h | h
            · cases hs : epNode D e false with
              | output _ =>
                rw [ctx.liftEp_output hs] at h
                exact Or.inl (hs.trans (congrArg ZXNode.output (ZXNode.output.inj h)))
              | input _ => rw [ctx.liftEp_input hs] at h; cases h
              | spider _ => rw [ctx.liftEp_spider hs] at h; split_ifs at h
            · cases ht : epNode D e true with
              | output _ =>
                rw [ctx.liftEp_output ht] at h
                exact Or.inr (ht.trans (congrArg ZXNode.output (ZXNode.output.inj h)))
              | input _ => rw [ctx.liftEp_input ht] at h; cases h
              | spider _ => rw [ctx.liftEp_spider ht] at h; split_ifs at h
          have he_eq := huniq e he_out; subst he_eq
          exact ctx.eWire.symm.injective (by simp [hws])
    no_in_in := fun w i₁ i₂ ⟨h1, h2⟩ ↦ by
      classical
      cases hws : ctx.eWire.symm w with
      | inr c => rw [hws] at h1; dsimp only at h1; cases h1
      | inl e =>
        rw [hws] at h1 h2; dsimp only at h1 h2
        cases hs : epNode D e false with
        | input _ =>
          cases ht : epNode D e true with
          | input _ => exact D.no_in_in e _ _ ⟨hs, ht⟩
          | output _ => rw [ctx.liftEp_output ht] at h2; cases h2
          | spider _ => rw [ctx.liftEp_spider ht] at h2; split_ifs at h2
        | output _ => rw [ctx.liftEp_output hs] at h1; cases h1
        | spider _ => rw [ctx.liftEp_spider hs] at h1; split_ifs at h1
    no_out_out := fun w o₁ o₂ ⟨h1, h2⟩ ↦ by
      classical
      cases hws : ctx.eWire.symm w with
      | inr c => rw [hws] at h1; dsimp only at h1; cases h1
      | inl e =>
        rw [hws] at h1 h2; dsimp only at h1 h2
        cases hs : epNode D e false with
        | output _ =>
          cases ht : epNode D e true with
          | output _ => exact D.no_out_out e _ _ ⟨hs, ht⟩
          | input _ => rw [ctx.liftEp_input ht] at h2; cases h2
          | spider _ => rw [ctx.liftEp_spider ht] at h2; split_ifs at h2
        | input _ => rw [ctx.liftEp_input hs] at h1; cases h1
        | spider _ => rw [ctx.liftEp_spider hs] at h1; split_ifs at h1 }

/-- `ctx.diag.numIn = D.numIn`. -/
theorem SynthCtx.diag_numIn (ctx : SynthCtx D ord Q) : ctx.diag.numIn = D.numIn := by rfl

/-- `ctx.diag.numOut = D.numOut`. -/
theorem SynthCtx.diag_numOut (ctx : SynthCtx D ord Q) : ctx.diag.numOut = D.numOut := by rfl

/-- `ctx.diag.numSpiders = ctx.nSp'`. -/
theorem SynthCtx.diag_numSpiders (ctx : SynthCtx D ord Q) : ctx.diag.numSpiders = ctx.nSp' := by rfl

/-- `ctx.diag.numWires = ctx.nWires'`. -/
theorem SynthCtx.diag_numWires (ctx : SynthCtx D ord Q) : ctx.diag.numWires = ctx.nWires' := by rfl

/-- Spider color in `ctx.diag`. -/
theorem SynthCtx.diag_color (ctx : SynthCtx D ord Q) (s' : Fin ctx.diag.numSpiders) :
    ctx.diag.color s' = D.color (ctx.copyOwner (ctx.eCopy.symm s')) := by rfl

/-- Spider phase in `ctx.diag`. -/
theorem SynthCtx.diag_phase (ctx : SynthCtx D ord Q) (s' : Fin ctx.diag.numSpiders) :
    ctx.diag.phase s' = by
      classical
      exact if ctx.hasSmaller (ctx.eCopy.symm s') then 0
        else D.phase (ctx.copyOwner (ctx.eCopy.symm s')) := by rfl

/-- Wire kind in `ctx.diag` for an original wire. -/
theorem SynthCtx.diag_wireKind_inl (ctx : SynthCtx D ord Q) (e : Fin D.numWires) :
    ctx.diag.wireKind (ctx.eWire (.inl e)) = D.wireKind e := by
  dsimp only [SynthCtx.diag]; simp

/-- Wire kind in `ctx.diag` for a tree wire. -/
theorem SynthCtx.diag_wireKind_inr (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) :
    ctx.diag.wireKind (ctx.eWire (.inr c)) = .regular := by
  dsimp only [SynthCtx.diag]; simp

/-- Source endpoint in `ctx.diag` for an original wire. -/
theorem SynthCtx.diag_src_inl (ctx : SynthCtx D ord Q) (e : Fin D.numWires) :
    ctx.diag.src (ctx.eWire (.inl e)) = ctx.liftEp e false := by
  dsimp only [SynthCtx.diag]; simp

/-- Target endpoint in `ctx.diag` for an original wire. -/
theorem SynthCtx.diag_tgt_inl (ctx : SynthCtx D ord Q) (e : Fin D.numWires) :
    ctx.diag.tgt (ctx.eWire (.inl e)) = ctx.liftEp e true := by
  dsimp only [SynthCtx.diag]; simp

/-- Source endpoint in `ctx.diag` for a tree wire. -/
theorem SynthCtx.diag_src_inr (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) :
    ctx.diag.src (ctx.eWire (.inr c)) = .spider (ctx.eCopy (ctx.parentOf c)) := by
  dsimp only [SynthCtx.diag]; simp

/-- Target endpoint in `ctx.diag` for a tree wire. -/
theorem SynthCtx.diag_tgt_inr (ctx : SynthCtx D ord Q)
    (c : {c : ctx.CopyType // ctx.hasSmaller c}) :
    ctx.diag.tgt (ctx.eWire (.inr c)) = .spider (ctx.eCopy c.1) := by
  dsimp only [SynthCtx.diag]; simp

/-- `ctx.diag` is fusion-equivalent to `D` via `isFusionEquiv_of_fiberUnfusing`. -/
theorem SynthCtx.equiv (ctx : SynthCtx D ord Q) : IsFusionEquiv ctx.diag D := by
  classical
  let eNonMin : {c : ctx.CopyType // ctx.hasSmaller c} ≃
      {s' : Fin ctx.diag.numSpiders // ∃ t' : Fin ctx.diag.numSpiders,
        ctx.copyOwner (ctx.eCopy.symm t') = ctx.copyOwner (ctx.eCopy.symm s') ∧
        ctx.copyRank (ctx.eCopy.symm t') < ctx.copyRank (ctx.eCopy.symm s')} :=
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨ctx.eCopy c, by
          obtain ⟨t, ho, hlt⟩ := hc
          exact ⟨ctx.eCopy t, by simpa using ho, by simpa using hlt⟩⟩
      invFun := fun ⟨s', hs'⟩ ↦
        ⟨ctx.eCopy.symm s', by
          obtain ⟨t', ho, hlt⟩ := hs'
          exact ⟨ctx.eCopy.symm t', ho, hlt⟩⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (ctx.eCopy.symm_apply_apply c)
      right_inv := fun ⟨s', _⟩ ↦ Subtype.ext (ctx.eCopy.apply_symm_apply s') }
  let wSplit : Fin ctx.diag.numWires ≃
      Fin D.numWires ⊕ {s' : Fin ctx.diag.numSpiders // ∃ t' : Fin ctx.diag.numSpiders,
        ctx.copyOwner (ctx.eCopy.symm t') = ctx.copyOwner (ctx.eCopy.symm s') ∧
        ctx.copyRank (ctx.eCopy.symm t') < ctx.copyRank (ctx.eCopy.symm s')} :=
    ctx.eWire.symm.trans (Equiv.sumCongr (Equiv.refl _) eNonMin)
  have hwSplit_inl : ∀ e, wSplit.symm (.inl e) = ctx.eWire (.inl e) := fun _ ↦ rfl
  have hwSplit_inr : ∀ c, wSplit.symm (.inr c) = ctx.eWire (.inr (eNonMin.symm c)) := fun _ ↦ rfl
  refine isFusionEquiv_of_fiberUnfusing
    { hIn := rfl
      hOut := rfl
      owner := fun s' ↦ ctx.copyOwner (ctx.eCopy.symm s')
      owner_surj := fun s ↦ by
        by_cases hinc : ∃ e, incSpider D s e
        · obtain ⟨e, he⟩ := hinc
          rcases incSpider_iff.mp he with hs | ht
          · exact ⟨ctx.eCopy (.inl ⟨(e, false), ⟨s, hs⟩⟩), by
              dsimp only; rw [ctx.eCopy.symm_apply_apply]; exact ctx.copyOwner_main (b := false) hs⟩
          · exact ⟨ctx.eCopy (.inl ⟨(e, true), ⟨s, ht⟩⟩), by
              dsimp only; rw [ctx.eCopy.symm_apply_apply]; exact ctx.copyOwner_main (b := true) ht⟩
        · push Not at hinc
          exact ⟨ctx.eCopy (.inr (.inr ⟨s, isIsoSpider_iff.mpr hinc⟩)), by
            dsimp only; rw [ctx.eCopy.symm_apply_apply]; rfl⟩
      rank := fun s' ↦ ctx.copyRank (ctx.eCopy.symm s')
      rank_inj := fun a b h ↦ ctx.eCopy.symm.injective (ctx.copyRank_inj h)
      color_eq := fun _ ↦ rfl
      phase_eq := fun s' ↦ by
        rw [ctx.diag_phase]
        have hiff : ctx.hasSmaller (ctx.eCopy.symm s') ↔
            ∃ t' : Fin ctx.diag.numSpiders,
              ctx.copyOwner (ctx.eCopy.symm t') = ctx.copyOwner (ctx.eCopy.symm s') ∧
              ctx.copyRank (ctx.eCopy.symm t') < ctx.copyRank (ctx.eCopy.symm s') := by
          constructor
          · rintro ⟨t, ho, hlt⟩; exact ⟨ctx.eCopy t, by simpa using ho, by simpa using hlt⟩
          · rintro ⟨t', ho, hlt⟩; exact ⟨ctx.eCopy.symm t', ho, hlt⟩
        by_cases h : ctx.hasSmaller (ctx.eCopy.symm s')
        · simp only [h, hiff.mp h, ↓reduceIte]
        · simp only [h, mt hiff.mpr h, ↓reduceIte]
      wireSplit := wSplit
      orig_kind := fun e ↦ by rw [hwSplit_inl, ctx.diag_wireKind_inl]
      orig_src := fun e ↦ by
        rw [hwSplit_inl, ctx.diag_src_inl]
        cases hs : epNode D e false with
        | input i => rw [ctx.liftEp_input hs]; exact hs.symm
        | output o => rw [ctx.liftEp_output hs]; exact hs.symm
        | spider s =>
          rw [ctx.liftEp_spider hs]
          split_ifs with haux
          · dsimp only; rw [ctx.eCopy.symm_apply_apply]
            exact (congrArg ZXNode.spider
              (ctx.copyOwner_aux_eq haux (incSpider_iff.mpr (Or.inl hs)))).trans hs.symm
          · dsimp only; rw [ctx.eCopy.symm_apply_apply]
            exact (congrArg ZXNode.spider (ctx.copyOwner_main hs)).trans hs.symm
      orig_tgt := fun e ↦ by
        rw [hwSplit_inl, ctx.diag_tgt_inl]
        cases ht : epNode D e true with
        | input i => rw [ctx.liftEp_input ht]; exact ht.symm
        | output o => rw [ctx.liftEp_output ht]; exact ht.symm
        | spider s =>
          rw [ctx.liftEp_spider ht]
          split_ifs with haux
          · dsimp only; rw [ctx.eCopy.symm_apply_apply]
            exact (congrArg ZXNode.spider
              (ctx.copyOwner_aux_eq haux (incSpider_iff.mpr (Or.inr ht)))).trans ht.symm
          · dsimp only; rw [ctx.eCopy.symm_apply_apply]
            exact (congrArg ZXNode.spider (ctx.copyOwner_main ht)).trans ht.symm
      chain_kind := fun c ↦ by rw [hwSplit_inr, ctx.diag_wireKind_inr]
      chain_src := fun c ↦ by
        let c0 := eNonMin.symm c
        refine ⟨ctx.eCopy (ctx.parentOf c0), ?_, ?_, ?_⟩
        · rw [hwSplit_inr, ctx.diag_src_inr]
        · rw [ctx.eCopy.symm_apply_apply]; exact (ctx.parent_spec c0).1
        · rw [ctx.eCopy.symm_apply_apply]; exact (ctx.parent_spec c0).2.1
      chain_tgt := fun c ↦ by
        rw [hwSplit_inr, ctx.diag_tgt_inr]
        exact congrArg ZXNode.spider (ctx.eCopy.apply_symm_apply c.1) }

/-- Qubit coordinate on nodes of `ctx.diag`. -/
noncomputable def SynthCtx.qubit (ctx : SynthCtx D ord Q) : ctx.diag.Node → Fin Q := fun
  | .input i => ctx.inQ i
  | .spider s' => ctx.copyQubit (ctx.eCopy.symm s')
  | .output o => ctx.outQ o

/-- Time coordinate on nodes of `ctx.diag`. -/
noncomputable def SynthCtx.time (ctx : SynthCtx D ord Q) : ctx.diag.Node → ℕ := fun
  | .input _ => 0
  | .spider s' => ctx.copyTime (ctx.eCopy.symm s')
  | .output _ => D.numSpiders + 2 * D.numWires + 1

/-- `qubit` on an input node. -/
theorem SynthCtx.qubit_input (ctx : SynthCtx D ord Q) (i : Fin ctx.diag.numIn) :
    ctx.qubit (.input i) = ctx.inQ i := by rfl

/-- `qubit` on a spider node. -/
theorem SynthCtx.qubit_spider (ctx : SynthCtx D ord Q) (s' : Fin ctx.diag.numSpiders) :
    ctx.qubit (.spider s') = ctx.copyQubit (ctx.eCopy.symm s') := by rfl

/-- `qubit` on an output node. -/
theorem SynthCtx.qubit_output (ctx : SynthCtx D ord Q) (o : Fin ctx.diag.numOut) :
    ctx.qubit (.output o) = ctx.outQ o := by rfl

/-- `time` on an input node. -/
theorem SynthCtx.time_input (ctx : SynthCtx D ord Q) (i : Fin ctx.diag.numIn) :
    ctx.time (.input i) = 0 := by rfl

/-- `time` on a spider node. -/
theorem SynthCtx.time_spider (ctx : SynthCtx D ord Q) (s' : Fin ctx.diag.numSpiders) :
    ctx.time (.spider s') = ctx.copyTime (ctx.eCopy.symm s') := by rfl

/-- `time` on an output node. -/
theorem SynthCtx.time_output (ctx : SynthCtx D ord Q) (o : Fin ctx.diag.numOut) :
    ctx.time (.output o) = D.numSpiders + 2 * D.numWires + 1 := by rfl

private lemma SynthCtx.copy_near_track (ctx : SynthCtx D ord Q) (c : ctx.CopyType) :
    (∃ s, c = .inr (.inr s) ∧ ctx.copyQubit c = ctx.qFree ∧ ctx.copyTime c ≤ D.numSpiders) ∨
    (∃ (x : ℕ) (u : {y // IsTrack D y}),
      ctx.copyTime c = D.numSpiders + x ∧ 1 ≤ x ∧ x ≤ 2 * D.numWires ∧
      ctx.col u = ctx.copyQubit c ∧
      (∀ e', u.1 = .inl e' → wireClass D e' ≠ .inOut ∧
        ctx.copyTime c = D.numSpiders + 2 * (ord e').1 + 1) ∧
      (∀ s', u.1 = .inr s' → ctx.copyOwner c = s' ∧ ∃ p_m, c = .inl p_m) ∧
      ((trackL D ord u ≤ x ∧ x ≤ trackR D ord u) ∨
       (trackL D ord u ≤ x - 1 ∧ x - 1 ≤ trackR D ord u) ∨
       (∃ (s' : Fin D.numSpiders) (r' : Fin D.numWires),
         u.1 = .inr s' ∧ x = 2 * r'.1 + 1 ∧ x + 1 ≤ 2 * D.numWires ∧
         trackL D ord u ≤ x + 1 ∧ x + 1 ≤ trackR D ord u ∧
         incSpider D s' (ord.symm r') ∧
         spiderCopySlot D ord s' (ord.symm r') = x + 1))) := by
  classical
  rcases c with ⟨⟨e, b⟩, hm⟩ | ⟨e, ha⟩ | ⟨s, hiso⟩
  · right
    let s := ctx.copyOwner (.inl ⟨(e, b), hm⟩)
    have hinc : incSpider D s e := incSpider_of_epNode (Classical.choose_spec hm)
    let x := ctx.copyTime (.inl ⟨(e, b), hm⟩) - D.numSpiders
    have hx_eq : ctx.copyTime (.inl ⟨(e, b), hm⟩) = D.numSpiders + x := by
      dsimp only [x, SynthCtx.copyTime]; split_ifs <;> omega
    have hx1 : 1 ≤ x := by dsimp only [x, SynthCtx.copyTime]; split_ifs <;> omega
    have hx2m : x ≤ 2 * D.numWires := by
      dsimp only [x, SynthCtx.copyTime]; have := (ord e).isLt; split_ifs <;> omega
    by_cases htr : IsTrack D (.inr s)
    · refine ⟨x, ⟨.inr s, htr⟩, hx_eq, hx1, hx2m, ?_, (fun _ h ↦ by cases h),
        fun s' hs' ↦ ⟨Sum.inr.inj hs', ⟨⟨(e, b), hm⟩, rfl⟩⟩, ?_⟩
      · change ctx.col ⟨.inr s, htr⟩ = ctx.spQ s
        dsimp only [SynthCtx.spQ]; simp only [htr, ↓reduceDIte]
      · by_cases hmulti : isMultiSpider D s
        · rw [trackL_multi hmulti, trackR_multi hmulti]
          have hlt_mm := minSlot_lt_maxSlot_of_multi (ord := ord) hmulti
          have hmin_le := minSlot_le_of_inc (ord := ord) hinc
          have hle_max := le_maxSlot_of_inc (ord := ord) hinc
          let x' := spiderCopySlot D ord s e
          have hx'_cases : x' = x ∨
              (x' = x + 1 ∧ x = 2 * (ord e).1 + 1 ∧ x + 1 ≤ 2 * D.numWires) := by
            have hm' := Classical.choose_spec hm
            dsimp only [x, SynthCtx.copyTime]
            cases b
            · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
              left; rw [show x' = 2 * (ord e).1 + 1 from spiderCopySlot_eq_of_src hm']; omega
            · have hslot := spiderCopySlot_eq_of_tgt (ord := ord) (s := s) hm'
              dsimp only at hslot
              split_ifs with hhor
              · obtain ⟨_, _, hs₁, _, _⟩ := hhor.2
                have hx' : x' = 2 * (ord e).1 + 2 := by
                  change spiderCopySlot D ord s e = _; rw [hslot, hs₁]
                left; rw [hx']; omega
              · cases hs₁ : D.src e with
                | input _ =>
                  have hx' : x' = 2 * (ord e).1 + 1 := by
                    change spiderCopySlot D ord s e = _; rw [hslot, hs₁]
                  left; rw [hx']; omega
                | output _ =>
                  have hx' : x' = 2 * (ord e).1 + 1 := by
                    change spiderCopySlot D ord s e = _; rw [hslot, hs₁]
                  left; rw [hx']; omega
                | spider _ =>
                  have hx' : x' = 2 * (ord e).1 + 2 := by
                    change spiderCopySlot D ord s e = _; rw [hslot, hs₁]
                  right; rw [hx']; have := (ord e).isLt; omega
          rcases hx'_cases with hx' | ⟨hx', hodd, hle2m⟩
          · by_cases hlt : x < maxSlot D ord s
            · exact Or.inl ⟨hx' ▸ hmin_le, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · by_cases hlt : x + 1 < maxSlot D ord s
            · by_cases hmin_le_x : minSlot D ord s ≤ x
              · exact Or.inl ⟨hmin_le_x, by omega⟩
              · refine Or.inr (Or.inr ⟨s, ord e, rfl, hodd, hle2m,
                  by omega, by omega, by simpa using hinc, by simpa [x'] using hx'⟩)
            · exact Or.inl ⟨by omega, by omega⟩
        · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
            isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp htr).resolve_left hmulti)
          have he_eq : e = e₀ := huniq₀ e hinc; subst he_eq
          rw [trackL_deg1Sp he₀ huniq₀, trackR_deg1Sp he₀ huniq₀]
          dsimp only [SynthCtx.copyTime] at hx_eq
          split_ifs at hx_eq
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inl ⟨by omega, by omega⟩
    · obtain ⟨he_tr, hspQ_eq⟩ := ctx.spQ_deg1Bdry hinc htr
      have hno_hor : ¬ ctx.isHorizSpSp e := by
        rintro ⟨_, _, hs₁, ht₁, _⟩
        exact isTrack_inl_iff.mp he_tr (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
      have ht_e : ctx.copyTime (.inl ⟨(e, b), hm⟩) = D.numSpiders + 2 * (ord e).1 + 1 := by
        dsimp only [SynthCtx.copyTime]; simp [hno_hor]
      refine ⟨x, ⟨.inl e, he_tr⟩, hx_eq, hx1, hx2m, hspQ_eq.symm, fun e' he' ↦ ?_,
        (fun _ h ↦ by cases h), ?_⟩
      · have heq := Sum.inl.inj he'; subst heq
        refine ⟨fun hio ↦ ?_, ht_e⟩
        obtain ⟨⟨_, hi⟩, ⟨_, ho⟩⟩ := wireClass_eq_inOut_iff.mp hio
        rcases incSpider_iff.mp hinc with h | h <;>
          rcases hi with h1 | h1 <;> rcases ho with h2 | h2
        all_goals first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2) |
          (rw [h1] at h2; cases h2)
      · cases hw : wireClass D e
        · exfalso; obtain ⟨⟨_, hi⟩, ⟨_, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
          rcases incSpider_iff.mp hinc with h | h <;>
            rcases hi with h1 | h1 <;> rcases ho with h2 | h2
          all_goals first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2) |
            (rw [h1] at h2; cases h2)
        · rw [trackL_inSp hw, trackR_inSp hw]; exact Or.inr (Or.inl ⟨Nat.zero_le _, by omega⟩)
        · rw [trackL_spOut hw, trackR_spOut hw]
          exact Or.inl ⟨by omega, by have := (ord e).isLt; omega⟩
        · exact absurd hw (isTrack_inl_iff.mp he_tr)
  · right
    have he_tr : IsTrack D (.inl e) := Classical.choose ha
    have hinc : incSpider D (ctx.copyOwner (.inr (.inl ⟨e, ha⟩))) e := ctx.copyOwner_aux ha
    refine ⟨2 * (ord e).1 + 1, ⟨.inl e, he_tr⟩, by dsimp only [SynthCtx.copyTime]; omega, by omega,
      by have := (ord e).isLt; omega, rfl, fun e' he' ↦ ?_, (fun _ h ↦ by cases h), ?_⟩
    · have heq := Sum.inl.inj he'; subst heq
      refine ⟨fun hio ↦ ?_, by dsimp only [SynthCtx.copyTime]⟩
      obtain ⟨⟨_, hi⟩, ⟨_, ho⟩⟩ := wireClass_eq_inOut_iff.mp hio
      rcases incSpider_iff.mp hinc with h | h <;>
        rcases hi with h1 | h1 <;> rcases ho with h2 | h2
      all_goals first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2) |
        (rw [h1] at h2; cases h2)
    · cases hw : wireClass D e
      · exfalso; obtain ⟨⟨_, hi⟩, ⟨_, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
        rcases incSpider_iff.mp hinc with h | h <;>
          rcases hi with h1 | h1 <;> rcases ho with h2 | h2
        all_goals first | (rw [h] at h1; cases h1) | (rw [h] at h2; cases h2) |
          (rw [h1] at h2; cases h2)
      · rw [trackL_inSp hw, trackR_inSp hw]; exact Or.inr (Or.inl ⟨Nat.zero_le _, by omega⟩)
      · rw [trackL_spOut hw, trackR_spOut hw]
        exact Or.inl ⟨by omega, by have := (ord e).isLt; omega⟩
      · exact absurd hw (isTrack_inl_iff.mp he_tr)
  · left
    exact ⟨⟨s, hiso⟩, rfl, rfl, by dsimp only [SynthCtx.copyTime]; have := s.isLt; omega⟩

/-- Every wire of `ctx.diag` is either a collision-free horizontal qubit wire or a simultaneous
vertical wire connecting two spiders on distinct qubits. -/
theorem SynthCtx.wire_geom (ctx : SynthCtx D ord Q) (w : Fin ctx.diag.numWires) :
    (ctx.qubit (ctx.diag.src w) = ctx.qubit (ctx.diag.tgt w) ∧
      ctx.time (ctx.diag.src w) ≠ ctx.time (ctx.diag.tgt w) ∧
      ∀ u : ctx.diag.Node, ctx.qubit u = ctx.qubit (ctx.diag.src w) →
        min (ctx.time (ctx.diag.src w)) (ctx.time (ctx.diag.tgt w)) < ctx.time u →
        ctx.time u < max (ctx.time (ctx.diag.src w)) (ctx.time (ctx.diag.tgt w)) → False) ∨
    (ctx.time (ctx.diag.src w) = ctx.time (ctx.diag.tgt w) ∧
      ctx.qubit (ctx.diag.src w) ≠ ctx.qubit (ctx.diag.tgt w) ∧
      (∃ s₁, ctx.diag.src w = .spider s₁) ∧ (∃ s₂, ctx.diag.tgt w = .spider s₂)) := by
  classical
  cases hws : ctx.eWire.symm w with
  | inl e =>
    have hw_eq : w = ctx.eWire (.inl e) := ctx.eWire.symm.injective (by simp [hws])
    rw [hw_eq, ctx.diag_src_inl, ctx.diag_tgt_inl]
    cases hw : wireClass D e
    · have he_tr : IsTrack D (.inl e) := isTrack_inl_iff.mpr (by rw [hw]; decide)
      obtain ⟨⟨i, hi⟩, ⟨o, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
      have hin_e : ctx.inWire i = e := by
        obtain ⟨_, _, huniq⟩ := D.input_deg_one i
        exact (huniq (ctx.inWire i) (ctx.hinWire_inc i)).trans (huniq e hi).symm
      have hout_e : ctx.outWire o = e := by
        obtain ⟨_, _, huniq⟩ := D.output_deg_one o
        exact (huniq (ctx.outWire o) (ctx.houtWire_inc o)).trans (huniq e ho).symm
      have hqi : ctx.inQ i = ctx.col ⟨.inl e, he_tr⟩ := by
        dsimp only [SynthCtx.inQ]; congr 1; apply Subtype.ext; exact congrArg Sum.inl hin_e
      have hqo : ctx.outQ o = ctx.col ⟨.inl e, he_tr⟩ := by
        dsimp only [SynthCtx.outQ]; congr 1; apply Subtype.ext; exact congrArg Sum.inl hout_e
      have hno_between : ∀ u : ctx.diag.Node, ctx.qubit u = ctx.col ⟨.inl e, he_tr⟩ →
          0 < ctx.time u → ctx.time u < D.numSpiders + 2 * D.numWires + 1 → False := by
        intro u hqu ht1 ht2
        cases u with
        | input _ => dsimp only [SynthCtx.time] at ht1; omega
        | output _ => dsimp only [SynthCtx.time] at ht2; omega
        | spider s' =>
          rcases ctx.copy_near_track (ctx.eCopy.symm s') with ⟨_, _, hqf, _⟩ |
            ⟨x, u', _, hx1, hx2m, hcol_u', hnot_io, _, hnear⟩
          · exact ctx.hqFree i (hqi.trans (hqu.symm.trans hqf))
          · have hq_eq : ctx.col u' = ctx.col ⟨.inl e, he_tr⟩ := hcol_u'.trans hqu
            have hne_u : u' ≠ ⟨.inl e, he_tr⟩ := fun h ↦
              (hnot_io e (congrArg Subtype.val h)).1 hw
            have hL0 := trackL_inOut (ord := ord) (he := he_tr) hw
            have hR2m := trackR_inOut (ord := ord) (he := he_tr) hw
            rcases hnear with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, _, hle2m, h1, h2, _, _⟩
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
      left
      rcases hi with h1 | h1 <;> rcases ho with h2 | h2
      · rw [h1] at h2; cases h2
      · rw [ctx.liftEp_input (b := false) h1, ctx.liftEp_output (b := true) h2]
        refine ⟨by dsimp only [SynthCtx.qubit]; rw [hqi, hqo], by dsimp only [SynthCtx.time]; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [SynthCtx.qubit, hqi] using hqu)
            (by simpa [SynthCtx.time] using hlo) (by simpa [SynthCtx.time] using hhi)⟩
      · rw [ctx.liftEp_output (b := false) h2, ctx.liftEp_input (b := true) h1]
        refine ⟨by dsimp only [SynthCtx.qubit]; rw [hqi, hqo], by dsimp only [SynthCtx.time]; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [SynthCtx.qubit, hqo] using hqu)
            (by simpa [SynthCtx.time] using hlo) (by simpa [SynthCtx.time] using hhi)⟩
      · rw [h1] at h2; cases h2
    · have he_tr : IsTrack D (.inl e) := isTrack_inl_iff.mpr (by rw [hw]; decide)
      obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := wireClass_eq_inSp_iff.mp hw
      have hin_e : ctx.inWire i = e := by
        obtain ⟨_, _, huniq⟩ := D.input_deg_one i
        exact (huniq (ctx.inWire i) (ctx.hinWire_inc i)).trans (huniq e hi).symm
      have hqi : ctx.inQ i = ctx.col ⟨.inl e, he_tr⟩ := by
        dsimp only [SynthCtx.inQ]; congr 1; apply Subtype.ext; exact congrArg Sum.inl hin_e
      have hno_hor : ¬ ctx.isHorizSpSp e := by
        rintro ⟨_, _, hs₁, ht₁, _⟩
        exact isTrack_inl_iff.mp he_tr (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
      have hsp_qt : ∀ (b : Bool), epNode D e b = .spider s →
          ctx.qubit (ctx.liftEp e b) = ctx.col ⟨.inl e, he_tr⟩ ∧
          ctx.time (ctx.liftEp e b) = D.numSpiders + 2 * (ord e).1 + 1 := by
        intro b hb
        rw [ctx.liftEp_spider hb]
        split_ifs with haux
        · exact ⟨by simp [SynthCtx.qubit, SynthCtx.copyQubit],
            by simp [SynthCtx.time, SynthCtx.copyTime]⟩
        · have hcol_eq : ctx.col ⟨.inl e, he_tr⟩ = ctx.spQ s := by
            by_contra hne
            exact haux ⟨he_tr, s, incSpider_of_epNode hb, hne⟩
          refine ⟨?_, ?_⟩
          · simp only [SynthCtx.qubit, Equiv.symm_apply_apply, SynthCtx.copyQubit,
              ctx.copyOwner_main hb]
            exact hcol_eq.symm
          · simp only [SynthCtx.time, Equiv.symm_apply_apply, SynthCtx.copyTime,
              hno_hor, and_false, ↓reduceIte]
      have hno_between : ∀ u : ctx.diag.Node, ctx.qubit u = ctx.col ⟨.inl e, he_tr⟩ →
          0 < ctx.time u → ctx.time u < D.numSpiders + 2 * (ord e).1 + 1 → False := by
        intro u hqu ht1 ht2
        cases u with
        | input _ => dsimp only [SynthCtx.time] at ht1; omega
        | output _ => dsimp only [SynthCtx.time] at ht2; have := (ord e).isLt; omega
        | spider s' =>
          rcases ctx.copy_near_track (ctx.eCopy.symm s') with ⟨_, _, hqf, _⟩ |
            ⟨x, u', htx, hx1, _, hcol_u', hwire_u', _, hnear⟩
          · exact ctx.hqFree i (hqi.trans (hqu.symm.trans hqf))
          · have hq_eq : ctx.col u' = ctx.col ⟨.inl e, he_tr⟩ := hcol_u'.trans hqu
            have hne_u : u' ≠ ⟨.inl e, he_tr⟩ := fun h ↦ by
              have ht_eq := (hwire_u' e (congrArg Subtype.val h)).2
              dsimp only [SynthCtx.time] at ht2; omega
            have hL0 := trackL_inSp (ord := ord) (he := he_tr) hw
            have hR2r := trackR_inSp (ord := ord) (he := he_tr) hw
            have hx_le : x ≤ 2 * (ord e).1 := by dsimp only [SynthCtx.time] at ht2; omega
            rcases hnear with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, r', _, hodd, _, h1, h2, _, _⟩
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
      left
      rcases hi with h1 | h1 <;> rcases hs with h2 | h2
      · rw [h1] at h2; cases h2
      · obtain ⟨hq2, ht2⟩ := hsp_qt true h2
        rw [ctx.liftEp_input (b := false) h1]
        refine ⟨by rw [ctx.qubit_input, hqi, hq2],
          by rw [ctx.time_input, ht2]; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [ctx.qubit_input, hqi] using hqu)
            (by simpa [ctx.time_input, ht2] using hlo)
            (by simpa [ctx.time_input, ht2] using hhi)⟩
      · obtain ⟨hq1, ht1⟩ := hsp_qt false h2
        rw [ctx.liftEp_input (b := true) h1]
        refine ⟨by rw [ctx.qubit_input, hqi, hq1],
          by rw [ctx.time_input, ht1]; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [hq1] using hqu)
            (by simpa [ctx.time_input, ht1] using hlo)
            (by simpa [ctx.time_input, ht1] using hhi)⟩
      · rw [h1] at h2; cases h2
    · have he_tr : IsTrack D (.inl e) := isTrack_inl_iff.mpr (by rw [hw]; decide)
      obtain ⟨⟨o, ho⟩, ⟨s, hs⟩⟩ := wireClass_eq_spOut_iff.mp hw
      have hout_e : ctx.outWire o = e := by
        obtain ⟨_, _, huniq⟩ := D.output_deg_one o
        exact (huniq (ctx.outWire o) (ctx.houtWire_inc o)).trans (huniq e ho).symm
      have hqo : ctx.outQ o = ctx.col ⟨.inl e, he_tr⟩ := by
        dsimp only [SynthCtx.outQ]; congr 1; apply Subtype.ext; exact congrArg Sum.inl hout_e
      have hno_hor : ¬ ctx.isHorizSpSp e := by
        rintro ⟨_, _, hs₁, ht₁, _⟩
        exact isTrack_inl_iff.mp he_tr (wireClass_eq_spSp_iff.mpr ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩)
      have hsp_qt : ∀ (b : Bool), epNode D e b = .spider s →
          ctx.qubit (ctx.liftEp e b) = ctx.col ⟨.inl e, he_tr⟩ ∧
          ctx.time (ctx.liftEp e b) = D.numSpiders + 2 * (ord e).1 + 1 := by
        intro b hb
        rw [ctx.liftEp_spider hb]
        split_ifs with haux
        · exact ⟨by simp [SynthCtx.qubit, SynthCtx.copyQubit],
            by simp [SynthCtx.time, SynthCtx.copyTime]⟩
        · have hcol_eq : ctx.col ⟨.inl e, he_tr⟩ = ctx.spQ s := by
            by_contra hne
            exact haux ⟨he_tr, s, incSpider_of_epNode hb, hne⟩
          refine ⟨?_, ?_⟩
          · simp only [SynthCtx.qubit, Equiv.symm_apply_apply, SynthCtx.copyQubit,
              ctx.copyOwner_main hb]
            exact hcol_eq.symm
          · simp only [SynthCtx.time, Equiv.symm_apply_apply, SynthCtx.copyTime,
              hno_hor, and_false, ↓reduceIte]
      have hno_between : ∀ u : ctx.diag.Node, ctx.qubit u = ctx.col ⟨.inl e, he_tr⟩ →
          D.numSpiders + 2 * (ord e).1 + 1 < ctx.time u →
          ctx.time u < D.numSpiders + 2 * D.numWires + 1 → False := by
        intro u hqu ht1 ht2
        cases u with
        | input _ => dsimp only [SynthCtx.time] at ht1; omega
        | output _ => dsimp only [SynthCtx.time] at ht2; omega
        | spider s' =>
          rcases ctx.copy_near_track (ctx.eCopy.symm s') with ⟨_, _, _, ht_iso⟩ |
            ⟨x, u', htx, _, hx2m, hcol_u', hwire_u', _, hnear⟩
          · dsimp only [SynthCtx.time] at ht1; omega
          · have hq_eq : ctx.col u' = ctx.col ⟨.inl e, he_tr⟩ := hcol_u'.trans hqu
            have hne_u : u' ≠ ⟨.inl e, he_tr⟩ := fun h ↦ by
              have ht_eq := (hwire_u' e (congrArg Subtype.val h)).2
              dsimp only [SynthCtx.time] at ht1; omega
            have hL2r := trackL_spOut (ord := ord) (he := he_tr) hw
            have hR2m := trackR_spOut (ord := ord) (he := he_tr) hw
            have hx_gt : 2 * (ord e).1 + 1 < x := by dsimp only [SynthCtx.time] at ht1; omega
            rcases hnear with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, _, hle2m, h1, h2, _, _⟩
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
            · exact ctx.hcol u' ⟨.inl e, he_tr⟩ hne_u (by omega) (by omega) hq_eq
      left
      have ht_le_T : D.numSpiders + 2 * (ord e).1 + 1 ≤ D.numSpiders + 2 * D.numWires + 1 := by
        have := (ord e).isLt; omega
      rcases ho with h1 | h1 <;> rcases hs with h2 | h2
      · rw [h1] at h2; cases h2
      · obtain ⟨hq2, ht2⟩ := hsp_qt true h2
        rw [ctx.liftEp_output (b := false) h1]
        refine ⟨by rw [ctx.qubit_output, hqo, hq2],
          by rw [ctx.time_output, ht2]; have := (ord e).isLt; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [ctx.qubit_output, hqo] using hqu)
            (by simpa [ctx.time_output, ht2, min_eq_right ht_le_T] using hlo)
            (by simpa [ctx.time_output, ht2, max_eq_left ht_le_T] using hhi)⟩
      · obtain ⟨hq1, ht1⟩ := hsp_qt false h2
        rw [ctx.liftEp_output (b := true) h1]
        refine ⟨by rw [ctx.qubit_output, hqo, hq1],
          by rw [ctx.time_output, ht1]; have := (ord e).isLt; omega,
          fun u hqu hlo hhi ↦ hno_between u (by simpa [hq1] using hqu)
            (by simpa [ctx.time_output, ht1, min_eq_left ht_le_T] using hlo)
            (by simpa [ctx.time_output, ht1, max_eq_right ht_le_T] using hhi)⟩
      · rw [h1] at h2; cases h2
    · obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := wireClass_eq_spSp_iff.mp hw
      have hno_aux : ¬ ctx.isAux e := fun ha ↦ isTrack_inl_iff.mp (Classical.choose ha) hw
      rw [ctx.liftEp_spider (b := false) hs₁, ctx.liftEp_spider (b := true) hs₂]
      simp only [hno_aux, ↓reduceDIte]
      by_cases hqeq : ctx.spQ s₁ = ctx.spQ s₂
      · left
        have hhor : ctx.isHorizSpSp e := ⟨s₁, s₂, hs₁, hs₂, hqeq⟩
        refine ⟨?_, ?_, fun u _ hlo hhi ↦ ?_⟩
        · simp only [SynthCtx.qubit, Equiv.symm_apply_apply, SynthCtx.copyQubit,
            ctx.copyOwner_main (b := false) hs₁, ctx.copyOwner_main (b := true) hs₂, hqeq]
        · simp only [SynthCtx.time, Equiv.symm_apply_apply, SynthCtx.copyTime, hhor, and_true,
            Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [SynthCtx.time, Equiv.symm_apply_apply, SynthCtx.copyTime, hhor, and_true,
            Bool.false_eq_true, ↓reduceIte] at hlo hhi; omega
      · right
        have hnot_hor : ¬ ctx.isHorizSpSp e := by
          rintro ⟨_, _, h1, h2, hq'⟩
          exact hqeq (ZXNode.spider.inj (hs₁.symm.trans h1) ▸
            ZXNode.spider.inj (hs₂.symm.trans h2) ▸ hq')
        refine ⟨?_, ?_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · simp only [SynthCtx.time, Equiv.symm_apply_apply, SynthCtx.copyTime,
            hnot_hor, and_false, ↓reduceIte]
        · simp only [SynthCtx.qubit, Equiv.symm_apply_apply, SynthCtx.copyQubit,
            ctx.copyOwner_main (b := false) hs₁, ctx.copyOwner_main (b := true) hs₂]
          exact hqeq
  | inr c =>
    have hw_eq : w = ctx.eWire (.inr c) := ctx.eWire.symm.injective (by simp [hws])
    rw [hw_eq, ctx.diag_src_inr, ctx.diag_tgt_inr]
    rcases (ctx.parent_spec c).2.2 with
      ⟨⟨⟨e₁, b₁⟩, h₁⟩, ⟨⟨e₂, b₂⟩, h₂⟩, hp_eq, hc_eq, hq_p, ht_lt, hmax_p⟩ |
      ⟨_, _, _, _, _, _, ht_eq, hq_ne⟩
    · left
      refine ⟨by simp [SynthCtx.qubit, hq_p],
        by simp only [SynthCtx.time, Equiv.symm_apply_apply]; omega, ?_⟩
      intro u hqu hlo hhi
      rw [ctx.time_spider, ctx.time_spider, ctx.eCopy.symm_apply_apply,
        ctx.eCopy.symm_apply_apply, min_eq_left ht_lt.le] at hlo
      rw [ctx.time_spider, ctx.time_spider, ctx.eCopy.symm_apply_apply,
        ctx.eCopy.symm_apply_apply, max_eq_right ht_lt.le] at hhi
      rw [ctx.qubit_spider, ctx.eCopy.symm_apply_apply] at hqu
      cases u with
      | input _ => rw [ctx.time_input] at hlo; omega
      | output _ =>
        rw [ctx.time_output] at hhi; have := (ctx.copyTime_bounds c.1).2; omega
      | spider s' =>
        let s := ctx.copyOwner c.1
        have hown1 : ctx.copyOwner (.inl ⟨(e₁, b₁), h₁⟩) = s := hp_eq ▸ (ctx.parent_spec c).1
        have hown2 : ctx.copyOwner (.inl ⟨(e₂, b₂), h₂⟩) = s := hc_eq ▸ rfl
        have hinc1 : incSpider D s e₁ := by
          rw [← hown1]; exact incSpider_of_epNode (Classical.choose_spec h₁)
        have hinc2 : incSpider D s e₂ := by
          rw [← hown2]; exact incSpider_of_epNode (Classical.choose_spec h₂)
        have he12_ne : e₁ ≠ e₂ := by
          intro heq; subst heq
          rcases h₁ with ⟨s₁, hs₁⟩; rcases h₂ with ⟨s₂, hs₂⟩
          have h1' : s₁ = s := (ctx.copyOwner_main hs₁).symm.trans hown1
          have h2' : s₂ = s := (ctx.copyOwner_main hs₂).symm.trans hown2
          subst h1'; subst h2'
          cases b₁ <;> cases b₂
          · rw [hp_eq, hc_eq] at ht_lt; exact lt_irrefl _ ht_lt
          · exact D.loopless e₁ (hs₁.trans hs₂.symm)
          · exact D.loopless e₁ (hs₂.trans hs₁.symm)
          · rw [hp_eq, hc_eq] at ht_lt; exact lt_irrefl _ ht_lt
        have hmulti : isMultiSpider D s := isMultiSpider_iff.mpr ⟨e₁, e₂, he12_ne, hinc1, hinc2⟩
        have htr_s : IsTrack D (.inr s) := isTrack_inr_iff.mpr (Or.inl hmulti)
        have hspQ_col : ctx.spQ s = ctx.col ⟨.inr s, htr_s⟩ := by
          dsimp only [SynthCtx.spQ]; simp only [htr_s, ↓reduceDIte]
        have hLs := trackL_multi (ord := ord) (hs := htr_s) hmulti
        have hRs := trackR_multi (ord := ord) (hs := htr_s) hmulti
        rcases ctx.copy_near_track (ctx.eCopy.symm s') with ⟨_, _, _, ht_iso⟩ |
          ⟨x, u', htx, hx1, _, hcol_u', _, hsp_u', hnear⟩
        · rw [ctx.time_spider, hp_eq, ctx.copyTime_main] at hlo
          split_ifs at hlo <;> omega
        · rw [ctx.qubit_spider] at hqu
          rw [ctx.time_spider] at hlo hhi
          have hqu_s : ctx.copyQubit (ctx.eCopy.symm s') = ctx.col ⟨.inr s, htr_s⟩ := by
            rw [hqu, hq_p, hc_eq, ctx.copyQubit_main, hown2]; exact hspQ_col
          have hq_eq : ctx.col u' = ctx.col ⟨.inr s, htr_s⟩ := hcol_u'.trans hqu_s
          have hne_u : u' ≠ ⟨.inr s, htr_s⟩ := fun hu_eq ↦ by
            have hown_u := (hsp_u' s (congrArg Subtype.val hu_eq)).1
            have hq_u : ctx.copyQubit (ctx.eCopy.symm s') = ctx.copyQubit c.1 := hqu.trans hq_p
            have hle_p := hmax_p (ctx.eCopy.symm s') hown_u hq_u hhi
            omega
          let x₁ := spiderCopySlot D ord s e₁
          let x₂ := spiderCopySlot D ord s e₂
          have hx1_lt : x₁ < x := by
            rw [hp_eq, htx] at hlo
            have hle_slot : ctx.copyTime (.inl ⟨(e₁, b₁), h₁⟩) ≤ D.numSpiders + x₁ ∧
                D.numSpiders + x₁ ≤ ctx.copyTime (.inl ⟨(e₁, b₁), h₁⟩) + 1 := by
              have hm' := Classical.choose_spec h₁
              cases b₁
              · have hs1 : D.src e₁ = .spider s := by rw [← hown1]; exact hm'
                dsimp only [SynthCtx.copyTime, x₁]; rw [spiderCopySlot_eq_of_src hs1]
                simp only [Bool.false_eq_true, false_and, ↓reduceIte]; omega
              · have ht1 : D.tgt e₁ = .spider s := by rw [← hown1]; exact hm'
                rw [ctx.copyTime_main]
                have hslot := spiderCopySlot_eq_of_tgt (ord := ord) ht1
                split_ifs with hhor
                · obtain ⟨_, _, hs₁, _, _⟩ := hhor.2
                  have hx1 : x₁ = 2 * (ord e₁).1 + 2 := by
                    change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                  rw [hx1]; omega
                · cases hs₁ : D.src e₁ with
                  | input _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 1 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    rw [hx1]; omega
                  | output _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 1 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    rw [hx1]; omega
                  | spider _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 2 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    rw [hx1]; omega
            by_contra hge
            have hx_eq_x1 : x = x₁ := by omega
            have hshift : ctx.copyTime (.inl ⟨(e₁, b₁), h₁⟩) + 1 = D.numSpiders + x₁ := by omega
            have hnot_hor1 : ¬ ctx.isHorizSpSp e₁ ∧ x = 2 * (ord e₁).1 + 2 := by
              have hm' := Classical.choose_spec h₁
              cases b₁
              · have hs1 : D.src e₁ = .spider s := by rw [← hown1]; exact hm'
                rw [ctx.copyTime_main] at hshift
                have hx1 : x₁ = 2 * (ord e₁).1 + 1 := spiderCopySlot_eq_of_src hs1
                rw [hx1] at hshift
                simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hshift; omega
              · have ht1 : D.tgt e₁ = .spider s := by rw [← hown1]; exact hm'
                rw [ctx.copyTime_main] at hshift
                have hslot := spiderCopySlot_eq_of_tgt (ord := ord) ht1
                split_ifs at hshift with hhor
                · obtain ⟨_, _, hs₁, _, _⟩ := hhor.2
                  have hx1 : x₁ = 2 * (ord e₁).1 + 2 := by
                    change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                  rw [hx1] at hshift; omega
                · cases hs₁ : D.src e₁ with
                  | input _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 1 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    rw [hx1] at hshift; omega
                  | spider _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 2 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    exact ⟨fun hh ↦ hhor ⟨rfl, hh⟩, hx_eq_x1.trans hx1⟩
                  | output _ =>
                    have hx1 : x₁ = 2 * (ord e₁).1 + 1 := by
                      change spiderCopySlot D ord s e₁ = _; rw [hslot, hs₁]
                    rw [hx1] at hshift; omega
            rcases hcm : ctx.eCopy.symm s' with ⟨⟨e', b'⟩, _⟩ | ⟨e', _⟩ | ⟨s_i, _⟩
            · rw [hcm] at htx; dsimp only [SynthCtx.copyTime] at htx
              split_ifs at htx with hhor'
              · have he'_eq : e' = e₁ := ord.injective (Fin.ext (by omega))
                exact hnot_hor1.1 (he'_eq ▸ hhor'.2)
              · omega
            · rw [hcm] at htx; dsimp only [SynthCtx.copyTime] at htx; omega
            · rw [hcm] at htx; dsimp only [SynthCtx.copyTime] at htx; have := s_i.isLt; omega
          have hx_lt_x2 : x < x₂ := by
            rw [hc_eq, htx] at hhi
            have hle2 : ctx.copyTime (.inl ⟨(e₂, b₂), h₂⟩) ≤ D.numSpiders + x₂ := by
              have hm' := Classical.choose_spec h₂
              cases b₂
              · have hs2 : D.src e₂ = .spider s := by rw [← hown2]; exact hm'
                rw [ctx.copyTime_main]
                have hx2 : x₂ = 2 * (ord e₂).1 + 1 := spiderCopySlot_eq_of_src hs2
                rw [hx2]; simp only [Bool.false_eq_true, false_and, ↓reduceIte]; omega
              · have ht2 : D.tgt e₂ = .spider s := by rw [← hown2]; exact hm'
                rw [ctx.copyTime_main]
                have hslot := spiderCopySlot_eq_of_tgt (ord := ord) ht2
                split_ifs with hhor
                · obtain ⟨_, _, hs₁, _, _⟩ := hhor.2
                  have hx2 : x₂ = 2 * (ord e₂).1 + 2 := by
                    change spiderCopySlot D ord s e₂ = _; rw [hslot, hs₁]
                  rw [hx2]; omega
                · cases hs₁ : D.src e₂ with
                  | input _ =>
                    have hx2 : x₂ = 2 * (ord e₂).1 + 1 := by
                      change spiderCopySlot D ord s e₂ = _; rw [hslot, hs₁]
                    rw [hx2]; omega
                  | output _ =>
                    have hx2 : x₂ = 2 * (ord e₂).1 + 1 := by
                      change spiderCopySlot D ord s e₂ = _; rw [hslot, hs₁]
                    rw [hx2]; omega
                  | spider _ =>
                    have hx2 : x₂ = 2 * (ord e₂).1 + 2 := by
                      change spiderCopySlot D ord s e₂ = _; rw [hslot, hs₁]
                    rw [hx2]; omega
            omega
          have hmin_le := minSlot_le_of_inc (ord := ord) hinc1
          have hle_max := le_maxSlot_of_inc (ord := ord) hinc2
          rcases hnear with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s', _, hu'_eq, _, _, h1, h2, hinc', hslot'⟩
          · exact ctx.hcol u' ⟨.inr s, htr_s⟩ hne_u (by omega) (by omega) hq_eq
          · exact ctx.hcol u' ⟨.inr s, htr_s⟩ hne_u (by omega) (by omega) hq_eq
          · have hs'_ne : s' ≠ s := fun hs'_eq ↦
              hne_u (Subtype.ext (hu'_eq.trans (congrArg Sum.inr hs'_eq)))
            have hx1_ne_x2 : x + 1 ≠ x₂ := fun heq ↦
              hs'_ne (spiderCopySlot_inj hinc' hinc2 (hslot'.trans heq)).2
            exact ctx.hcol u' ⟨.inr s, htr_s⟩ hne_u (by omega) (by omega) hq_eq
    · right
      exact ⟨by simp [SynthCtx.time, ht_eq], by simp [SynthCtx.qubit, hq_ne], ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end SynthDiagram

end Papers.arxiv_2407_10171
