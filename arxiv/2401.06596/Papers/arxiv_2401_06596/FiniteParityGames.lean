module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.ParityGames
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Computable Zielonka Solver for Finite Parity Games

This module provides a 100% computable Zielonka solver and positional winning strategy extractor
for finite total parity games `FinParityGame V d`, used to decide nonemptiness of nondeterministic
parity tree automata and extract finite-state regular models in Rabin's Tree Theorem of
`arXiv:2401.06596`.

## Main definitions

- `FinParityGame`: computable finite total parity game over vertex type `V` with priorities in
  `Fin d`.
- `FinParityGame.toTotalParityGame`: coercion to `TotalParityGame V d`.
- `FinParityGame.solveEveWin`: computable Zielonka recursion returning Eve's winning region as a
  `Finset V` (requires only `[Fintype V] [DecidableEq V]`).
- `FinParityGame.solveEveStrategy`: computable positional winning strategy `V → V` for Eve on
  `solveEveWin` (requires `[LinearOrder V]` for deterministic tie-breaking).

## Main results

- `FinParityGame.mem_solveEveWin_iff`: soundness and completeness of `solveEveWin` with respect to
  `TotalParityGame.PlayerWins false`.
- `FinParityGame.solveEveStrategy_wins`: the computably extracted strategy `solveEveStrategy` is a
  valid positional winning strategy for Eve on `solveEveWin`.
-/

public section

namespace Papers.arxiv_2401_06596

/-- A computable finite total parity game over vertex type `V` with priorities in `Fin d`. -/
structure FinParityGame (V : Type*) (d : ℕ) where
  /-- Player owning each vertex (`false` = Eve, `true` = Adam). -/
  owner : V → Bool
  /-- Computable Boolean edge relation. -/
  edge : V → V → Bool
  /-- Priority assignment into `Fin d`. -/
  prio : V → Fin d
  /-- Every vertex has at least one outgoing edge. -/
  total : ∀ v, ∃ w, edge v w = true

/-- Convert a `FinParityGame` to a `TotalParityGame`. -/
@[expose] def FinParityGame.toTotalParityGame {V : Type*} {d : ℕ} (G : FinParityGame V d) :
    TotalParityGame V d where
  owner := G.owner
  edge v w := G.edge v w = true
  prio := G.prio
  total := G.total

/-- Owner projection of `FinParityGame.toTotalParityGame`. -/
@[simp] theorem FinParityGame.toTotalParityGame_owner {V : Type*} {d : ℕ} (G : FinParityGame V d)
    (v : V) : G.toTotalParityGame.owner v = G.owner v :=
  rfl

/-- Edge projection of `FinParityGame.toTotalParityGame`. -/
@[simp] theorem FinParityGame.toTotalParityGame_edge {V : Type*} {d : ℕ} (G : FinParityGame V d)
    (v w : V) : G.toTotalParityGame.edge v w ↔ G.edge v w = true :=
  Iff.rfl

/-- Priority projection of `FinParityGame.toTotalParityGame`. -/
@[simp] theorem FinParityGame.toTotalParityGame_prio {V : Type*} {d : ℕ} (G : FinParityGame V d)
    (v : V) : G.toTotalParityGame.prio v = G.prio v :=
  rfl

private theorem parityWins_of_inf_val {V : Type*} {d : ℕ} {G : FinParityGame V d} {c : ℕ}
    {π : ℕ → V} (hle : ∀ n, (G.prio (π n)).val ≤ c)
    (hinf : ∀ N, ∃ n ≥ N, (G.prio (π n)).val = c) :
    G.toTotalParityGame.ParityWins (decide (c % 2 = 1)) π := by
  rcases hinf 0 with ⟨n₀, _, hn₀⟩
  have hcd : c < d := hn₀ ▸ (G.prio (π n₀)).isLt
  refine ⟨⟨c, hcd⟩, ⟨?_, 0, fun n _ => Fin.mk_le_mk.mpr (hle n)⟩, ?_⟩
  · intro N
    rcases hinf N with ⟨n, hn, heq⟩
    exact ⟨n, hn, Fin.ext heq⟩
  · simp

section ComputableZielonka

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- One computable step of the `p`-attractor inside subgame `S : Finset V`. -/
private def finAttrStep (G : FinParityGame V d) (S : Finset V) (p : Bool) (X : Finset V) :
    Finset V :=
  S.filter fun v =>
    v ∈ X ∨
    (G.owner v = p ∧ ∃ w ∈ X, G.edge v w = true) ∨
    (G.owner v ≠ p ∧ ∀ w ∈ S, G.edge v w = true → w ∈ X)

/-- Computable `p`-attractor of `U` inside subgame `S : Finset V` (iterates `S.card` times). -/
private def finAttr (G : FinParityGame V d) (S : Finset V) (p : Bool) (U : Finset V) : Finset V :=
  (finAttrStep G S p)^[S.card] (U ∩ S)

/-- A subset `S : Finset V` is a valid total subgame if every `v ∈ S` has an edge inside `S`. -/
private def IsSubgame (G : FinParityGame V d) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ w ∈ S, G.edge v w = true

/-- Inner structural loop of Zielonka's algorithm at top priority `c` using an explicit step bound
`fuel` (always called with `S.card ≤ fuel`). -/
private def zielonkaLoop (G : FinParityGame V d) (c : ℕ) (recC : Finset V → Finset V) :
    ℕ → Finset V → Finset V
  | 0, _ => ∅
  | fuel + 1, S =>
      let p : Bool := decide (c % 2 = 1)
      let Vtop : Finset V := S.filter fun v => (G.prio v).val = c
      if Vtop.Nonempty then
        let A : Finset V := finAttr G S p Vtop
        let S' : Finset V := S \ A
        let W₀' : Finset V := recC S'
        let Wopp : Finset V := if p then W₀' else S' \ W₀'
        if Wopp.Nonempty then
          let B : Finset V := finAttr G S (!p) Wopp
          let S'' : Finset V := S \ B
          let W₀'' : Finset V := zielonkaLoop G c recC fuel S''
          if p then W₀'' ∪ B else W₀''
        else
          if p then ∅ else S
      else
        recC S

/-- Computable Zielonka recursion (purely structural on `c`) returning Eve's winning region
`W₀ ⊆ S` for vertices of priority `< c` inside a subgame `S`. -/
private def zielonkaSolve (G : FinParityGame V d) : ℕ → Finset V → Finset V
  | 0, _ => ∅
  | c + 1, S => zielonkaLoop G c (zielonkaSolve G c) S.card S

/-- Computable decision procedure for Eve's winning region in `G : FinParityGame V d`. -/
def FinParityGame.solveEveWin (G : FinParityGame V d) : Finset V :=
  zielonkaSolve G d Finset.univ

/-! #### Computable positional strategy extraction (requiring `[LinearOrder V]`) -/

/-- Pick the minimum element of a nonempty `Finset V` (fallback `v` if empty). -/
private def pickMin [LinearOrder V] (S : Finset V) (fallback : V) : V :=
  if h : S.Nonempty then S.min' h else fallback

/-- Build a computable positional attractor strategy on `finAttr G S p U \ (U ∩ S)` by tracking
the layer in which each vertex enters `finAttr`. -/
private def finAttrLayer [LinearOrder V] (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (U : Finset V) : ℕ → Finset V × (V → V)
  | 0 => (U ∩ S, fun v => pickMin (S.filter fun w => G.edge v w = true) v)
  | k + 1 =>
      let prev := finAttrLayer G S p U k
      let X := prev.1
      let σ := prev.2
      let X' := finAttrStep G S p X
      let σ' : V → V := fun v =>
        if v ∈ X then σ v
        else if v ∈ X' ∧ G.owner v = p then
          pickMin (X.filter fun w => G.edge v w = true) (σ v)
        else σ v
      (X', σ')

/-- Inner structural loop of Zielonka's algorithm with strategy extraction at top priority `c`. -/
private def zielonkaLoopStrat [LinearOrder V] (G : FinParityGame V d) (c : ℕ)
    (recC : Finset V → Finset V × (V → V) × (V → V)) :
    ℕ → Finset V → Finset V × (V → V) × (V → V)
  | 0, _ => (∅, id, id)
  | fuel + 1, S =>
      let p : Bool := decide (c % 2 = 1)
      let Vtop : Finset V := S.filter fun v => (G.prio v).val = c
      if Vtop.Nonempty then
        let pairA := finAttrLayer G S p Vtop S.card
        let A : Finset V := pairA.1
        let σA : V → V := pairA.2
        let S' : Finset V := S \ A
        let res' := recC S'
        let W₀' := res'.1
        let σ₀' := res'.2.1
        let σ₁' := res'.2.2
        let Wopp : Finset V := if p then W₀' else S' \ W₀'
        let σopp' : V → V := if p then σ₀' else σ₁'
        let σp' : V → V := if p then σ₁' else σ₀'
        if Wopp.Nonempty then
          let pairB := finAttrLayer G S (!p) Wopp S.card
          let B : Finset V := pairB.1
          let σB : V → V := pairB.2
          let S'' : Finset V := S \ B
          let res'' := zielonkaLoopStrat G c recC fuel S''
          let W₀'' := res''.1
          let σ₀'' := res''.2.1
          let σ₁'' := res''.2.2
          let σopp_comb : V → V := fun v =>
            if v ∈ Wopp then σopp' v
            else if v ∈ B then σB v
            else if p then σ₀'' v else σ₁'' v
          let σp_comb : V → V := if p then σ₁'' else σ₀''
          if p then (W₀'' ∪ B, σopp_comb, σp_comb)
          else (W₀'', σp_comb, σopp_comb)
        else
          let σp_all : V → V := fun v =>
            if v ∈ Vtop then pickMin (S.filter fun w => G.edge v w = true) v
            else if v ∈ A then σA v
            else σp' v
          if p then (∅, id, σp_all) else (S, σp_all, id)
      else
        recC S

/-- Computable Zielonka solver returning BOTH Eve's winning region `W₀ ⊆ S` AND a positional
strategy `σ₀ : V → V` winning for Eve on `W₀` (plus Adam's strategy `σ₁` on `S \ W₀`). -/
private def zielonkaSolveStrat [LinearOrder V] (G : FinParityGame V d) :
    ℕ → Finset V → Finset V × (V → V) × (V → V)
  | 0, _ => (∅, id, id)
  | c + 1, S => zielonkaLoopStrat G c (zielonkaSolveStrat G c) S.card S

/-- Computable positional winning strategy for Eve on `G.solveEveWin`. -/
def FinParityGame.solveEveStrategy [LinearOrder V] (G : FinParityGame V d) : V → V :=
  (zielonkaSolveStrat G d Finset.univ).2.1

/-! #### Correctness proofs for `finAttr`, `zielonkaSolve`, and `zielonkaSolveStrat` -/

private theorem finAttrStep_subset (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (X : Finset V) : finAttrStep G S p X ⊆ S :=
  Finset.filter_subset _ S

private theorem subset_finAttrStep (G : FinParityGame V d) (S : Finset V) (p : Bool)
    {X : Finset V} (hXS : X ⊆ S) : X ⊆ finAttrStep G S p X := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨hXS hv, Or.inl hv⟩

private theorem finAttr_subset (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (U : Finset V) : finAttr G S p U ⊆ S := by
  dsimp only [finAttr]
  have hiter : ∀ k, (finAttrStep G S p)^[k] (U ∩ S) ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.inter_subset_right
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact finAttrStep_subset G S p _
  exact hiter S.card

private theorem inter_subset_finAttr (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (U : Finset V) : U ∩ S ⊆ finAttr G S p U := by
  dsimp only [finAttr]
  have hiter : ∀ k, U ∩ S ⊆ (finAttrStep G S p)^[k] (U ∩ S) ∧
      (finAttrStep G S p)^[k] (U ∩ S) ⊆ S := by
    intro k
    induction k with
    | zero => exact ⟨subset_rfl, Finset.inter_subset_right⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (subset_finAttrStep G S p ih.2), finAttrStep_subset G S p _⟩
  exact (hiter S.card).1

private theorem finAttrIter_mono (G : FinParityGame V d) (S : Finset V) (p : Bool) (U : Finset V)
    {j k : ℕ} (hjk : j ≤ k) :
    (finAttrStep G S p)^[j] (U ∩ S) ⊆ (finAttrStep G S p)^[k] (U ∩ S) := by
  have hsubS : ∀ m, (finAttrStep G S p)^[m] (U ∩ S) ⊆ S := by
    intro m
    induction m with
    | zero => exact Finset.inter_subset_right
    | succ m _ => rw [Function.iterate_succ_apply']; exact finAttrStep_subset G S p _
  have hdiff : k = j + (k - j) := by omega
  rw [hdiff]
  generalize k - j = m
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [show j + (m + 1) = (j + m) + 1 by omega,
      Function.iterate_succ_apply' (finAttrStep G S p) (j + m)]
    exact ihm.trans (subset_finAttrStep G S p (hsubS _))

private theorem finAttr_fixed (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (U : Finset V) : finAttrStep G S p (finAttr G S p U) = finAttr G S p U := by
  let f := finAttrStep G S p
  let A₀ := U ∩ S
  have hsubS : ∀ k, f^[k] A₀ ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.inter_subset_right
    | succ k _ => rw [Function.iterate_succ_apply']; exact finAttrStep_subset G S p _
  have hinc : ∀ k, f^[k] A₀ ⊆ f^[k + 1] A₀ := fun k => by
    rw [Function.iterate_succ_apply']
    exact subset_finAttrStep G S p (hsubS k)
  have hfix_ex : ∃ k ≤ S.card, f^[k + 1] A₀ = f^[k] A₀ := by
    by_contra hall
    push Not at hall
    have hcard : ∀ k ≤ S.card + 1, k ≤ (f^[k] A₀).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (f^[k] A₀).card < (f^[k + 1] A₀).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hinc k, Ne.symm (hall k (by omega))⟩)
        have := ih (by omega)
        omega
    have hbig := hcard (S.card + 1) le_rfl
    have hle := Finset.card_le_card (hsubS (S.card + 1))
    omega
  rcases hfix_ex with ⟨k, hk, hfk⟩
  have hconst : ∀ m, f^[k + m] A₀ = f^[k] A₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega,
        Function.iterate_succ_apply' f (k + m) A₀, ih,
        ← Function.iterate_succ_apply' f k A₀, hfk]
  have heqS : f^[S.card] A₀ = f^[k] A₀ := by
    have := hconst (S.card - k)
    rwa [show k + (S.card - k) = S.card by omega] at this
  have heqS1 : f^[S.card + 1] A₀ = f^[k] A₀ := by
    have := hconst (S.card + 1 - k)
    rwa [show k + (S.card + 1 - k) = S.card + 1 by omega] at this
  change f (f^[S.card] A₀) = f^[S.card] A₀
  rw [← Function.iterate_succ_apply' f S.card A₀, heqS1, heqS]

private theorem isSubgame_sdiff_finAttr (G : FinParityGame V d) {S : Finset V} (hS : IsSubgame G S)
    (p : Bool) (U : Finset V) : IsSubgame G (S \ finAttr G S p U) := by
  intro v hv
  rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvA⟩
  have hfix := finAttr_fixed G S p U
  by_cases hown : G.owner v = p
  · rcases hS v hvS with ⟨w, hwS, he⟩
    have hwA : w ∉ finAttr G S p U := by
      intro hwA
      have : v ∈ finAttrStep G S p (finAttr G S p U) :=
        Finset.mem_filter.mpr ⟨hvS, Or.inr (Or.inl ⟨hown, w, hwA, he⟩)⟩
      rw [hfix] at this
      exact hvA this
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwS, hwA⟩, he⟩
  · by_contra hnone
    push Not at hnone
    have : v ∈ finAttrStep G S p (finAttr G S p U) :=
      Finset.mem_filter.mpr ⟨hvS, Or.inr (Or.inr ⟨hown, fun w hwS he => by
        by_contra hwA
        exact hnone w (Finset.mem_sdiff.mpr ⟨hwS, hwA⟩) he⟩)⟩
    rw [hfix] at this
    exact hvA this

private theorem finAttrLayer_fst [LinearOrder V] (G : FinParityGame V d) (S : Finset V) (p : Bool)
    (U : Finset V) (k : ℕ) :
    (finAttrLayer G S p U k).1 = (finAttrStep G S p)^[k] (U ∩ S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finAttrLayer, ih, Function.iterate_succ_apply']

private theorem finAttrLayer_spec [LinearOrder V] (G : FinParityGame V d) {S : Finset V}
    (hS : IsSubgame G S) (p : Bool) (U : Finset V) :
    let A := finAttr G S p U
    let σ := (finAttrLayer G S p U S.card).2
    (∀ v ∈ S, G.owner v = p → σ v ∈ S ∧ G.edge v (σ v) = true) ∧
    (∀ v ∈ A, v ∉ U ∩ S →
      ∃ k < S.card,
        v ∈ (finAttrStep G S p)^[k + 1] (U ∩ S) ∧
        v ∉ (finAttrStep G S p)^[k] (U ∩ S) ∧
        (G.owner v = p → σ v ∈ (finAttrStep G S p)^[k] (U ∩ S) ∧ G.edge v (σ v) = true) ∧
        (G.owner v ≠ p → ∀ w ∈ S, G.edge v w = true → w ∈ (finAttrStep G S p)^[k] (U ∩ S))) := by
  intro A σ
  have hsubS : ∀ k, (finAttrStep G S p)^[k] (U ∩ S) ⊆ S := by
    intro k
    induction k with
    | zero => exact Finset.inter_subset_right
    | succ k _ => rw [Function.iterate_succ_apply']; exact finAttrStep_subset G S p _
  have hlayer : ∀ k,
      (∀ v ∈ S, G.owner v = p →
        (finAttrLayer G S p U k).2 v ∈ S ∧ G.edge v ((finAttrLayer G S p U k).2 v) = true) ∧
      (∀ j < k, ∀ v,
        v ∈ (finAttrStep G S p)^[j + 1] (U ∩ S) → v ∉ (finAttrStep G S p)^[j] (U ∩ S) →
        G.owner v = p →
        (finAttrLayer G S p U k).2 v ∈ (finAttrStep G S p)^[j] (U ∩ S) ∧
          G.edge v ((finAttrLayer G S p U k).2 v) = true) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun v hvS _ => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      dsimp only [finAttrLayer, pickMin]
      have hne : (S.filter fun w => G.edge v w = true).Nonempty := by
        rcases hS v hvS with ⟨w, hwS, he⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hwS, he⟩⟩
      simp only [hne, ↓reduceDIte]
      exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
    | succ k ih =>
      have hfst : (finAttrLayer G S p U k).1 = (finAttrStep G S p)^[k] (U ∩ S) :=
        finAttrLayer_fst G S p U k
      refine ⟨fun v hvS hown => ?_, fun j hj v hv1 hv0 hown => ?_⟩
      · dsimp only [finAttrLayer]
        rw [hfst]
        split_ifs with h1 h2
        · exact ih.1 v hvS hown
        · rcases h2 with ⟨hvnext, _⟩
          have hvfilt := Finset.mem_filter.mp hvnext
          rcases hvfilt.2 with hx | (⟨_, w, hw, he⟩ | ⟨hne, _⟩)
          · exact absurd hx h1
          · have hne :
                (((finAttrStep G S p)^[k] (U ∩ S)).filter fun w => G.edge v w = true).Nonempty :=
              ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩⟩
            dsimp only [pickMin]
            simp only [hne, ↓reduceDIte]
            have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
            exact ⟨hsubS k hm.1, hm.2⟩
          · exact absurd hown hne
        · exact ih.1 v hvS hown
      · have hle : j ≤ k := Nat.le_of_lt_succ hj
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have hv1' : v ∈ finAttrStep G S p ((finAttrStep G S p)^[j] (U ∩ S)) := by
            rwa [Function.iterate_succ_apply'] at hv1
          dsimp only [finAttrLayer]
          rw [hfst]
          simp only [hv0, ↓reduceIte, hv1', hown, and_self]
          have hvfilt := Finset.mem_filter.mp hv1'
          rcases hvfilt.2 with hx | (⟨_, w, hw, he⟩ | ⟨hne, _⟩)
          · exact absurd hx hv0
          · have hne :
                (((finAttrStep G S p)^[j] (U ∩ S)).filter fun w => G.edge v w = true).Nonempty :=
              ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩⟩
            dsimp only [pickMin]
            simp only [hne, ↓reduceDIte]
            exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
          · exact absurd hown hne
        · have hv_in_k : v ∈ (finAttrStep G S p)^[k] (U ∩ S) :=
            finAttrIter_mono G S p U (by omega) hv1
          dsimp only [finAttrLayer]
          rw [hfst]
          simp only [hv_in_k, ↓reduceIte]
          exact ih.2 j hlt v hv1 hv0 hown
  refine ⟨(hlayer S.card).1, fun v hvA hvnot => ?_⟩
  have hex : ∃ k, v ∈ (finAttrStep G S p)^[k] (U ∩ S) := ⟨S.card, hvA⟩
  let m := Nat.find hex
  have hm_mem : v ∈ (finAttrStep G S p)^[m] (U ∩ S) := Nat.find_spec hex
  have hm_le : m ≤ S.card := Nat.find_min' hex hvA
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_mem
    exact hvnot hm_mem
  let k := m - 1
  have hk_lt : k < S.card := by omega
  have hkm : k + 1 = m := by omega
  have hv1 : v ∈ (finAttrStep G S p)^[k + 1] (U ∩ S) := hkm ▸ hm_mem
  have hv0 : v ∉ (finAttrStep G S p)^[k] (U ∩ S) := Nat.find_min hex (by omega)
  refine ⟨k, hk_lt, hv1, hv0, (hlayer S.card).2 k hk_lt v hv1 hv0, fun hne w hwS he => ?_⟩
  have hv1' : v ∈ finAttrStep G S p ((finAttrStep G S p)^[k] (U ∩ S)) := by
    rwa [Function.iterate_succ_apply'] at hv1
  have hvfilt := Finset.mem_filter.mp hv1'
  rcases hvfilt.2 with hx | (⟨hown, _⟩ | ⟨_, hall⟩)
  · exact absurd hx hv0
  · exact absurd hown hne
  · exact hall w hwS he

/-- Strategy `σ : V → V` wins for player `p` on subset `W ⊆ S` inside subgame `S : Finset V`. -/
private def WinsOnSubgame (G : FinParityGame V d) (S W : Finset V) (p : Bool) (σ : V → V) : Prop :=
  W ⊆ S ∧
  (∀ v ∈ W, G.owner v = p → σ v ∈ W ∧ G.edge v (σ v) = true) ∧
  (∀ v ∈ W, G.owner v ≠ p → ∀ w ∈ S, G.edge v w = true → w ∈ W) ∧
  (∀ π : ℕ → V, π 0 ∈ W → (∀ n, π n ∈ S ∧ G.edge (π n) (π (n + 1)) = true) →
    (∀ n, G.owner (π n) = p → π (n + 1) = σ (π n)) → G.toTotalParityGame.ParityWins p π)

private theorem no_edge_into_finAttr (G : FinParityGame V d) {S U : Finset V} {p : Bool}
    {v w : V} (hvS : v ∈ S) (hvA : v ∉ finAttr G S p U) (hown : G.owner v = p)
    (hwA : w ∈ finAttr G S p U) (he : G.edge v w = true) : False := by
  have hv : v ∈ finAttrStep G S p (finAttr G S p U) :=
    Finset.mem_filter.mpr ⟨hvS, Or.inr (Or.inl ⟨hown, w, hwA, he⟩)⟩
  rw [finAttr_fixed G S p U] at hv
  exact hvA hv

private theorem exists_hit_of_finAttr [LinearOrder V] (G : FinParityGame V d) {S U : Finset V}
    (hS : IsSubgame G S) (p : Bool) {π : ℕ → V} {n₀ : ℕ}
    (hplay : ∀ n, π n ∈ S ∧ G.edge (π n) (π (n + 1)) = true)
    (hstart : π n₀ ∈ finAttr G S p U)
    (hfol : ∀ n ≥ n₀, π n ∈ finAttr G S p U → π n ∉ U ∩ S → G.owner (π n) = p →
      π (n + 1) = (finAttrLayer G S p U S.card).2 (π n)) :
    ∃ k, π (n₀ + k) ∈ U ∩ S ∧ ∀ j ≤ k, π (n₀ + j) ∈ finAttr G S p U := by
  have hspec := (finAttrLayer_spec G hS p U).2
  suffices h : ∀ m, π n₀ ∈ (finAttrStep G S p)^[m] (U ∩ S) → m ≤ S.card →
      ∃ k ≤ m, π (n₀ + k) ∈ U ∩ S ∧ ∀ j ≤ k, π (n₀ + j) ∈ finAttr G S p U by
    rcases h S.card hstart le_rfl with ⟨k, _, hhit, hstay⟩
    exact ⟨k, hhit, hstay⟩
  intro m
  induction m using Nat.strong_induction_on generalizing n₀ with
  | ind m ih =>
    intro hm hmle
    by_cases hhit : π n₀ ∈ U ∩ S
    · exact ⟨0, Nat.zero_le _, by simpa using hhit, fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [finAttr] using finAttrIter_mono G S p U hmle hm⟩
    · have hA : π n₀ ∈ finAttr G S p U := finAttrIter_mono G S p U hmle hm
      rcases hspec (π n₀) hA hhit with ⟨k, hk_lt, _, hk0, hown_dec, hopp_dec⟩
      have hk_lt_m : k < m := by
        by_contra hge
        exact hk0 (finAttrIter_mono G S p U (by omega) hm)
      have hnext : π (n₀ + 1) ∈ (finAttrStep G S p)^[k] (U ∩ S) := by
        by_cases hown : G.owner (π n₀) = p
        · rw [hfol n₀ le_rfl hA hhit hown]
          exact (hown_dec hown).1
        · exact hopp_dec hown (π (n₀ + 1)) (hplay (n₀ + 1)).1 (hplay n₀).2
      have hfol' : ∀ n ≥ n₀ + 1, π n ∈ finAttr G S p U → π n ∉ U ∩ S → G.owner (π n) = p →
          π (n + 1) = (finAttrLayer G S p U S.card).2 (π n) :=
        fun n hn => hfol n (by omega)
      rcases ih k hk_lt_m (n₀ := n₀ + 1) (finAttrIter_mono G S p U (by omega) hnext) hfol'
          hnext (by omega) with ⟨r, hrk, hhit', hstay'⟩
      refine ⟨r + 1, by omega, ?_, fun j hj => ?_⟩
      · simpa [show n₀ + (r + 1) = (n₀ + 1) + r by omega] using hhit'
      · cases j with
        | zero => simpa using hA
        | succ j' =>
          simpa [show n₀ + (j' + 1) = (n₀ + 1) + j' by omega] using hstay' j' (by omega)

/-- Helper lemma for the `Wopp = ∅` branch of Zielonka's algorithm: when player `p` wins all of
`S' = S \ A`, player `p` wins all of `S`. -/
private theorem winsOnSubgame_of_all_sdiff [LinearOrder V] (G : FinParityGame V d)
    {c : ℕ} {S : Finset V} (hS : IsSubgame G S) (hc : ∀ v ∈ S, (G.prio v).val < c + 1)
    {σp' : V → V}
    (hwin' : WinsOnSubgame G (S \ finAttr G S (decide (c % 2 = 1))
        (S.filter fun v => (G.prio v).val = c))
      (S \ finAttr G S (decide (c % 2 = 1)) (S.filter fun v => (G.prio v).val = c))
      (decide (c % 2 = 1)) σp') :
    let p : Bool := decide (c % 2 = 1)
    let Vtop : Finset V := S.filter fun v => (G.prio v).val = c
    let A : Finset V := finAttr G S p Vtop
    let σA : V → V := (finAttrLayer G S p Vtop S.card).2
    let σp_all : V → V := fun v =>
      if v ∈ Vtop then pickMin (S.filter fun w => G.edge v w = true) v
      else if v ∈ A then σA v
      else σp' v
    WinsOnSubgame G S S p σp_all := by
  intro p Vtop A σA σp_all
  have hspecA := finAttrLayer_spec G hS p Vtop
  refine ⟨subset_rfl, fun v hvS hown => ?_, fun _ _ _ w hwS _ => hwS, fun π _ hplay hfol => ?_⟩
  · dsimp only [σp_all]
    split_ifs with hvtop hvA
    · have hne : (S.filter fun w => G.edge v w = true).Nonempty := by
        rcases hS v hvS with ⟨w, hwS, he⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hwS, he⟩⟩
      dsimp only [pickMin]
      simp only [hne, ↓reduceDIte]
      exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
    · exact hspecA.1 v hvS hown
    · have hvS' : v ∈ S \ A := Finset.mem_sdiff.mpr ⟨hvS, hvA⟩
      rcases hwin'.2.1 v hvS' hown with ⟨hwS', he⟩
      exact ⟨(Finset.mem_sdiff.mp hwS').1, he⟩
  · by_cases hinfA : ∀ N, ∃ n ≥ N, π n ∈ A
    · refine parityWins_of_inf_val (c := c) (fun n => Nat.le_of_lt_succ (hc (π n) (hplay n).1)) ?_
      intro N
      rcases hinfA N with ⟨n₀, hn₀, hA₀⟩
      have hfolA : ∀ n ≥ n₀, π n ∈ A → π n ∉ Vtop ∩ S → G.owner (π n) = p →
          π (n + 1) = σA (π n) := by
        intro n _ hnA hnnot hown
        have hvtop : π n ∉ Vtop := fun h => hnnot (Finset.mem_inter.mpr ⟨h, (hplay n).1⟩)
        have hm := hfol n hown
        dsimp only [σp_all] at hm
        simp only [hvtop, ↓reduceIte, hnA] at hm
        exact hm
      rcases exists_hit_of_finAttr G hS p hplay hA₀ hfolA with ⟨k, hhit, _⟩
      exact ⟨n₀ + k, by omega, (Finset.mem_filter.mp (Finset.mem_inter.mp hhit).1).2⟩
    · push Not at hinfA
      rcases hinfA with ⟨N, hN⟩
      let π' : ℕ → V := fun k => π (k + N)
      have hplay' : ∀ k, π' k ∈ S \ A ∧ G.edge (π' k) (π' (k + 1)) = true := fun k =>
        ⟨Finset.mem_sdiff.mpr ⟨(hplay (k + N)).1, hN (k + N) (by omega)⟩,
          by simpa [π', show k + 1 + N = k + N + 1 by omega] using (hplay (k + N)).2⟩
      have hfol' : ∀ k, G.owner (π' k) = p → π' (k + 1) = σp' (π' k) := by
        intro k hown
        have hnotA : π (k + N) ∉ A := hN (k + N) (by omega)
        have hnotTop : π (k + N) ∉ Vtop := fun h =>
          hnotA (inter_subset_finAttr G S p Vtop (Finset.mem_inter.mpr ⟨h, (hplay (k + N)).1⟩))
        have hm := hfol (k + N) hown
        dsimp only [σp_all] at hm
        simp only [hnotTop, ↓reduceIte, hnotA] at hm
        simpa [π', show k + 1 + N = k + N + 1 by omega] using hm
      have hwinπ' := hwin'.2.2.2 π' (hplay' 0).1 hplay' hfol'
      exact (G.toTotalParityGame.parityWins_shift p π N).mp hwinπ'

/-- Helper lemma for the `Wopp.Nonempty` branch of Zielonka's algorithm: lifts the recursive
winning regions and strategies on `S' = S \ A` and `S'' = S \ B` back to `S`. -/
private theorem winsOnSubgame_of_sdiff_B [LinearOrder V] (G : FinParityGame V d)
    {S A Wopp Wp'' Wopp'' : Finset V} {p : Bool} {σopp' σp'' σopp'' : V → V}
    (hS : IsSubgame G S) (hA : ∃ U, A = finAttr G S p U)
    (hwin_opp' : WinsOnSubgame G (S \ A) Wopp (!p) σopp')
    (hwin_p'' : WinsOnSubgame G (S \ finAttr G S (!p) Wopp) Wp'' p σp'')
    (hwin_opp'' : WinsOnSubgame G (S \ finAttr G S (!p) Wopp) Wopp'' (!p) σopp'') :
    let B := finAttr G S (!p) Wopp
    let σopp_comb : V → V := fun v =>
      if v ∈ Wopp then σopp' v
      else if v ∈ B then (finAttrLayer G S (!p) Wopp S.card).2 v
      else σopp'' v
    WinsOnSubgame G S Wp'' p σp'' ∧ WinsOnSubgame G S (Wopp'' ∪ B) (!p) σopp_comb := by
  intro B σopp_comb
  have hB_sub : B ⊆ S := finAttr_subset G S (!p) Wopp
  have hWopp_sub_S : Wopp ⊆ S := hwin_opp'.1.trans Finset.sdiff_subset
  have hWopp_sub_B : Wopp ⊆ B := by
    intro v hv
    exact inter_subset_finAttr G S (!p) Wopp (Finset.mem_inter.mpr ⟨hv, hWopp_sub_S hv⟩)
  have hspecB := finAttrLayer_spec G hS (!p) Wopp
  constructor
  · -- Part A: `WinsOnSubgame G S Wp'' p σp''`.
    refine ⟨hwin_p''.1.trans Finset.sdiff_subset, hwin_p''.2.1, fun v hv hne w hwS he => ?_,
      fun π hπ0 hplay hfol => ?_⟩
    · have hvS'' := hwin_p''.1 hv
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hvS'').1
      have hvnotB : v ∉ B := (Finset.mem_sdiff.mp hvS'').2
      have hown_opp : G.owner v = !p := by cases h1 : G.owner v <;> cases p <;> simp_all
      have hwnotB : w ∉ B := fun hwB => no_edge_into_finAttr G hvS hvnotB hown_opp hwB he
      exact hwin_p''.2.2.1 v hv hne w (Finset.mem_sdiff.mpr ⟨hwS, hwnotB⟩) he
    · have hstay : ∀ n, π n ∈ Wp'' := by
        intro n
        induction n with
        | zero => exact hπ0
        | succ n ih =>
          by_cases hown : G.owner (π n) = p
          · rw [hfol n hown]; exact (hwin_p''.2.1 (π n) ih hown).1
          · have hvS'' := hwin_p''.1 ih
            have hvS := (Finset.mem_sdiff.mp hvS'').1
            have hvnotB := (Finset.mem_sdiff.mp hvS'').2
            have hown_opp : G.owner (π n) = !p := by
              cases h1 : G.owner (π n) <;> cases p <;> simp_all
            have hwnotB : π (n + 1) ∉ B := fun hwB =>
              no_edge_into_finAttr G hvS hvnotB hown_opp hwB (hplay n).2
            exact hwin_p''.2.2.1 (π n) ih hown (π (n + 1))
              (Finset.mem_sdiff.mpr ⟨(hplay (n + 1)).1, hwnotB⟩) (hplay n).2
      exact hwin_p''.2.2.2 π hπ0 (fun n => ⟨hwin_p''.1 (hstay n), (hplay n).2⟩) hfol
  · -- Part B: `WinsOnSubgame G S (Wopp'' ∪ B) (!p) σopp_comb`.
    have hWopp_trap : ∀ v ∈ Wopp, G.owner v ≠ !p → ∀ w ∈ S, G.edge v w = true → w ∈ Wopp := by
      intro v hv hne w hwS he
      have hvS' := hwin_opp'.1 hv
      have hvS := (Finset.mem_sdiff.mp hvS').1
      have hvnotA := (Finset.mem_sdiff.mp hvS').2
      have hown_p : G.owner v = p := by cases h1 : G.owner v <;> cases p <;> simp_all
      have hwnotA : w ∉ A := by
        rcases hA with ⟨U, rfl⟩
        exact fun hwA => no_edge_into_finAttr G hvS hvnotA hown_p hwA he
      exact hwin_opp'.2.2.1 v hv hne w (Finset.mem_sdiff.mpr ⟨hwS, hwnotA⟩) he
    have hB_step_own :
        ∀ v ∈ B, G.owner v = !p → σopp_comb v ∈ B ∧ G.edge v (σopp_comb v) = true := by
      intro v hvB hown
      dsimp only [σopp_comb]
      by_cases hvW : v ∈ Wopp
      · simp only [hvW, ↓reduceIte]
        rcases hwin_opp'.2.1 v hvW hown with ⟨hwW, he⟩
        exact ⟨hWopp_sub_B hwW, he⟩
      · simp only [hvW, ↓reduceIte, hvB]
        have hvnot : v ∉ Wopp ∩ S := fun h => hvW (Finset.mem_inter.mp h).1
        rcases hspecB.2 v hvB hvnot with ⟨k, hk_lt, _, _, hdec, _⟩
        rcases hdec hown with ⟨hwk, he⟩
        exact ⟨finAttrIter_mono G S (!p) Wopp (by omega) hwk, he⟩
    have hB_step_opp : ∀ v ∈ B, G.owner v ≠ !p → ∀ w ∈ S, G.edge v w = true → w ∈ B := by
      intro v hvB hne w hwS he
      by_cases hvW : v ∈ Wopp
      · exact hWopp_sub_B (hWopp_trap v hvW hne w hwS he)
      · have hvnot : v ∉ Wopp ∩ S := fun h => hvW (Finset.mem_inter.mp h).1
        rcases hspecB.2 v hvB hvnot with ⟨k, hk_lt, _, _, _, hdec⟩
        exact finAttrIter_mono G S (!p) Wopp (by omega) (hdec hne w hwS he)
    refine ⟨Finset.union_subset (hwin_opp''.1.trans Finset.sdiff_subset) hB_sub,
      fun v hv hown => ?_, fun v hv hne w hwS he => ?_, fun π hπ0 hplay hfol => ?_⟩
    · rcases Finset.mem_union.mp hv with hv'' | hvB
      · have hvnotB : v ∉ B := (Finset.mem_sdiff.mp (hwin_opp''.1 hv'')).2
        have hvnotW : v ∉ Wopp := fun h => hvnotB (hWopp_sub_B h)
        dsimp only [σopp_comb]
        simp only [hvnotW, ↓reduceIte, hvnotB]
        rcases hwin_opp''.2.1 v hv'' hown with ⟨hw'', he⟩
        exact ⟨Finset.mem_union_left B hw'', he⟩
      · rcases hB_step_own v hvB hown with ⟨hwB, he⟩
        exact ⟨Finset.mem_union_right _ hwB, he⟩
    · rcases Finset.mem_union.mp hv with hv'' | hvB
      · by_cases hwB : w ∈ B
        · exact Finset.mem_union_right _ hwB
        · exact Finset.mem_union_left B
            (hwin_opp''.2.2.1 v hv'' hne w (Finset.mem_sdiff.mpr ⟨hwS, hwB⟩) he)
      · exact Finset.mem_union_right _ (hB_step_opp v hvB hne w hwS he)
    · by_cases hhitB : ∃ n₀, π n₀ ∈ B
      · rcases hhitB with ⟨n₀, hB₀⟩
        have hfolB : ∀ n ≥ n₀, π n ∈ B → π n ∉ Wopp ∩ S → G.owner (π n) = !p →
            π (n + 1) = (finAttrLayer G S (!p) Wopp S.card).2 (π n) := by
          intro n _ hnB hnnot hown
          have hvnotW : π n ∉ Wopp := fun h => hnnot (Finset.mem_inter.mpr ⟨h, (hplay n).1⟩)
          have hm := hfol n hown
          dsimp only [σopp_comb] at hm
          simp only [hvnotW, ↓reduceIte, hnB] at hm
          exact hm
        rcases exists_hit_of_finAttr G hS (!p) hplay hB₀ hfolB with ⟨k, hhitW, _⟩
        let M := n₀ + k
        have hMW : π M ∈ Wopp := (Finset.mem_inter.mp hhitW).1
        have hstayW : ∀ j, π (j + M) ∈ Wopp := by
          intro j
          induction j with
          | zero => simpa using hMW
          | succ j ihj =>
            have hstep_idx : j + 1 + M = j + M + 1 := by omega
            rw [hstep_idx]
            by_cases hown : G.owner (π (j + M)) = !p
            · have hm := hfol (j + M) hown
              dsimp only [σopp_comb] at hm
              simp only [ihj, ↓reduceIte] at hm
              rw [hm]
              exact (hwin_opp'.2.1 (π (j + M)) ihj hown).1
            · exact hWopp_trap (π (j + M)) ihj hown (π (j + M + 1)) (hplay (j + M + 1)).1
                (hplay (j + M)).2
        let π' : ℕ → V := fun j => π (j + M)
        have hplay' : ∀ j, π' j ∈ S \ A ∧ G.edge (π' j) (π' (j + 1)) = true := fun j =>
          ⟨hwin_opp'.1 (hstayW j),
            by simpa [π', show j + 1 + M = j + M + 1 by omega] using (hplay (j + M)).2⟩
        have hfol' : ∀ j, G.owner (π' j) = !p → π' (j + 1) = σopp' (π' j) := by
          intro j hown
          have hm := hfol (j + M) hown
          dsimp only [σopp_comb] at hm
          simp only [hstayW j, ↓reduceIte] at hm
          simpa [π', show j + 1 + M = j + M + 1 by omega] using hm
        exact (G.toTotalParityGame.parityWins_shift (!p) π M).mp
          (hwin_opp'.2.2.2 π' (hstayW 0) hplay' hfol')
      · push Not at hhitB
        have hstay'' : ∀ n, π n ∈ Wopp'' := by
          intro n
          induction n with
          | zero =>
            rcases Finset.mem_union.mp hπ0 with h | hB
            · exact h
            · exact absurd hB (hhitB 0)
          | succ n ih =>
            by_cases hown : G.owner (π n) = !p
            · have hm := hfol n hown
              have hnotW : π n ∉ Wopp := fun h => hhitB n (hWopp_sub_B h)
              dsimp only [σopp_comb] at hm
              simp only [hnotW, ↓reduceIte, hhitB n] at hm
              rw [hm]
              exact (hwin_opp''.2.1 (π n) ih hown).1
            · exact hwin_opp''.2.2.1 (π n) ih hown (π (n + 1))
                (Finset.mem_sdiff.mpr ⟨(hplay (n + 1)).1, hhitB (n + 1)⟩) (hplay n).2
        have hfol'' : ∀ n, G.owner (π n) = !p → π (n + 1) = σopp'' (π n) := by
          intro n hown
          have hm := hfol n hown
          have hnotW : π n ∉ Wopp := fun h => hhitB n (hWopp_sub_B h)
          dsimp only [σopp_comb] at hm
          simp only [hnotW, ↓reduceIte, hhitB n] at hm
          exact hm
        exact hwin_opp''.2.2.2 π (hstay'' 0)
          (fun n => ⟨Finset.mem_sdiff.mpr ⟨(hplay n).1, hhitB n⟩, (hplay n).2⟩) hfol''

omit [Fintype V] [DecidableEq V] in
private theorem winsOnSubgame_empty (G : FinParityGame V d) (S : Finset V) (p : Bool) (σ : V → V) :
    WinsOnSubgame G S ∅ p σ :=
  ⟨Finset.empty_subset _, fun v hv => absurd hv (Finset.notMem_empty v),
    fun v hv => absurd hv (Finset.notMem_empty v), fun _ h0 => absurd h0 (Finset.notMem_empty _)⟩

/-- Soundness and completeness of `zielonkaSolveStrat` (and `zielonkaSolve`) by pure structural
induction on `c` and `fuel`. -/
private theorem zielonkaSolveStrat_spec [LinearOrder V] (G : FinParityGame V d) :
    ∀ (c : ℕ) (S : Finset V), IsSubgame G S → (∀ v ∈ S, (G.prio v).val < c) →
      let res := zielonkaSolveStrat G c S
      res.1 = zielonkaSolve G c S ∧
      WinsOnSubgame G S res.1 false res.2.1 ∧
      WinsOnSubgame G S (S \ res.1) true res.2.2 := by
  intro c
  induction c with
  | zero =>
    intro S _ hc
    have hSemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      Nat.not_lt_zero _ (hc v hv)
    subst hSemp
    refine ⟨rfl, winsOnSubgame_empty G ∅ false id, ?_⟩
    simpa [zielonkaSolveStrat] using winsOnSubgame_empty G ∅ true id
  | succ c ihc =>
    have hloop : ∀ (fuel : ℕ) (S : Finset V), S.card ≤ fuel → IsSubgame G S →
        (∀ v ∈ S, (G.prio v).val < c + 1) →
        let res := zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S
        res.1 = zielonkaLoop G c (zielonkaSolve G c) fuel S ∧
        WinsOnSubgame G S res.1 false res.2.1 ∧
        WinsOnSubgame G S (S \ res.1) true res.2.2 := by
      intro fuel
      induction fuel with
      | zero =>
        intro S hcard _ _
        have hSemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hSemp
        refine ⟨rfl, winsOnSubgame_empty G ∅ false id, ?_⟩
        simpa [zielonkaLoopStrat] using winsOnSubgame_empty G ∅ true id
      | succ fuel ihf =>
        intro S hcard hS hc
        dsimp only [zielonkaLoopStrat, zielonkaLoop]
        let p : Bool := decide (c % 2 = 1)
        let Vtop : Finset V := S.filter fun v => (G.prio v).val = c
        by_cases hne : (S.filter fun v => (G.prio v).val = c).Nonempty
        · simp only [hne, ↓reduceIte]
          have hfstA : (finAttrLayer G S (decide (c % 2 = 1))
              (S.filter fun v => (G.prio v).val = c) S.card).1 = finAttr G S p Vtop :=
            finAttrLayer_fst G S p Vtop S.card
          let A := finAttr G S p Vtop
          let S' := S \ A
          have hVtop_sub_A : Vtop ⊆ A := fun v hv =>
            inter_subset_finAttr G S p Vtop
              (Finset.mem_inter.mpr ⟨hv, (Finset.mem_filter.mp hv).1⟩)
          have hS' : IsSubgame G S' := isSubgame_sdiff_finAttr G hS p Vtop
          have hc' : ∀ v ∈ S', (G.prio v).val < c := by
            intro v hv
            rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvA⟩
            have hne_c : (G.prio v).val ≠ c := fun heq =>
              hvA (hVtop_sub_A (Finset.mem_filter.mpr ⟨hvS, heq⟩))
            have hlt := hc v hvS
            omega
          simp only [hfstA]
          rcases ihc S' hS' hc' with ⟨heq', hwin0', hwin1'⟩
          let W₀' := (zielonkaSolveStrat G c S').1
          let σ₀' := (zielonkaSolveStrat G c S').2.1
          let σ₁' := (zielonkaSolveStrat G c S').2.2
          let Wopp : Finset V := if p then W₀' else S' \ W₀'
          have hWopp_eq : (if p then zielonkaSolve G c S' else S' \ zielonkaSolve G c S') = Wopp :=
            by simp [Wopp, heq', W₀']
          have hWopp_lhs :
              (if decide (c % 2 = 1) then (zielonkaSolveStrat G c (S \ finAttr G S p Vtop)).1
               else (S \ finAttr G S p Vtop) \ (zielonkaSolveStrat G c (S \ finAttr G S p Vtop)).1)
              = Wopp := rfl
          have hWopp_rhs :
              (if decide (c % 2 = 1) then zielonkaSolve G c (S \ finAttr G S (decide (c % 2 = 1))
                (S.filter fun v => (G.prio v).val = c))
               else (S \ finAttr G S (decide (c % 2 = 1)) (S.filter fun v => (G.prio v).val = c)) \
                zielonkaSolve G c (S \ finAttr G S (decide (c % 2 = 1))
                  (S.filter fun v => (G.prio v).val = c))) = Wopp := hWopp_eq
          rw [hWopp_lhs, hWopp_rhs]
          by_cases hne₂ : Wopp.Nonempty
          · simp only [hne₂, ↓reduceIte]
            have hfstB : (finAttrLayer G S (!decide (c % 2 = 1)) Wopp S.card).1 =
                finAttr G S (!p) Wopp :=
              finAttrLayer_fst G S (!p) Wopp S.card
            let B := finAttr G S (!p) Wopp
            let S'' := S \ B
            have hWopp_sub_S : Wopp ⊆ S := by
              cases hp : p <;> simp only [Wopp, hp, ↓reduceIte, Bool.false_eq_true]
              · exact Finset.sdiff_subset.trans Finset.sdiff_subset
              · exact hwin0'.1.trans Finset.sdiff_subset
            have hWopp_sub_B : Wopp ⊆ B := fun v hv =>
              inter_subset_finAttr G S (!p) Wopp (Finset.mem_inter.mpr ⟨hv, hWopp_sub_S hv⟩)
            have hlt₂ : S''.card < S.card := by
              rcases hne₂ with ⟨v, hv⟩
              exact Finset.card_lt_card (Finset.sdiff_ssubset (finAttr_subset G S (!p) Wopp)
                ⟨v, hWopp_sub_B hv⟩)
            have hS'' : IsSubgame G S'' := isSubgame_sdiff_finAttr G hS (!p) Wopp
            have hc'' : ∀ v ∈ S'', (G.prio v).val < c + 1 :=
              fun v hv => hc v (Finset.sdiff_subset hv)
            simp only [hfstB]
            rcases ihf S'' (by omega) hS'' hc'' with ⟨heq'', hwin0'', hwin1''⟩
            let W₀'' := (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S'').1
            cases hp : decide (c % 2 = 1) with
            | true =>
              have hp' : p = true := hp
              have hwin_opp' : WinsOnSubgame G S' Wopp (!p) σ₀' := by
                simpa [Wopp, hp'] using hwin0'
              have hwin_p'' : WinsOnSubgame G S'' (S'' \ W₀'') p
                  (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S'').2.2 := by
                simpa [hp'] using hwin1''
              have hwin_opp'' : WinsOnSubgame G S'' W₀'' (!p)
                  (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S'').2.1 := by
                simpa [hp'] using hwin0''
              rcases winsOnSubgame_of_sdiff_B G hS ⟨Vtop, rfl⟩ hwin_opp' hwin_p'' hwin_opp'' with
                ⟨hP, hOpp⟩
              have hSdiff : S \ (W₀'' ∪ B) = S'' \ W₀'' := by
                ext v; simp only [Finset.mem_sdiff, Finset.mem_union, S'']; tauto
              simp only [↓reduceIte, hp', Bool.not_true]
              refine ⟨congrArg (· ∪ finAttr G S false Wopp) (by simpa [B, S'', hp'] using heq''),
                by simpa [hp', p, Vtop, A, S', B, S'', W₀'', σ₀'] using hOpp, ?_⟩
              have hSdiff' :
                  S \ ((zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel
                    (S \ finAttr G S false Wopp)).1 ∪ finAttr G S false Wopp) =
                  (S \ finAttr G S false Wopp) \ (zielonkaLoopStrat G c (zielonkaSolveStrat G c)
                    fuel (S \ finAttr G S false Wopp)).1 := by
                simpa [B, S'', W₀'', hp'] using hSdiff
              rw [hSdiff']
              simpa [hp', p, Vtop, A, S', B, S'', W₀''] using hP
            | false =>
              have hp' : p = false := hp
              have hwin_opp' : WinsOnSubgame G S' Wopp (!p) σ₁' := by
                simpa [Wopp, hp'] using hwin1'
              have hwin_p'' : WinsOnSubgame G S'' W₀'' p
                  (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S'').2.1 := by
                simpa [hp'] using hwin0''
              have hwin_opp'' : WinsOnSubgame G S'' (S'' \ W₀'') (!p)
                  (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel S'').2.2 := by
                simpa [hp'] using hwin1''
              rcases winsOnSubgame_of_sdiff_B G hS ⟨Vtop, rfl⟩ hwin_opp' hwin_p'' hwin_opp'' with
                ⟨hP, hOpp⟩
              have hSdiff : S \ W₀'' = (S'' \ W₀'') ∪ B := by
                ext v
                simp only [Finset.mem_sdiff, Finset.mem_union, S'']
                have hBsub := finAttr_subset G S (!p) Wopp
                constructor
                · rintro ⟨hvS, hnotW⟩
                  by_cases hvB : v ∈ B
                  · exact Or.inr hvB
                  · exact Or.inl ⟨⟨hvS, hvB⟩, hnotW⟩
                · rintro (⟨⟨hvS, _⟩, hnotW⟩ | hvB)
                  · exact ⟨hvS, hnotW⟩
                  · exact ⟨hBsub hvB, fun hvW => (Finset.mem_sdiff.mp (hwin0''.1 hvW)).2 hvB⟩
              simp only [Bool.false_eq_true, ↓reduceIte, hp', Bool.not_false]
              refine ⟨by simpa [B, S'', hp'] using heq'',
                by simpa [hp', p, Vtop, A, S', B, S'', W₀''] using hP, ?_⟩
              have hSdiff' :
                  S \ (zielonkaLoopStrat G c (zielonkaSolveStrat G c) fuel
                    (S \ finAttr G S true Wopp)).1 =
                  ((S \ finAttr G S true Wopp) \ (zielonkaLoopStrat G c (zielonkaSolveStrat G c)
                    fuel (S \ finAttr G S true Wopp)).1) ∪ finAttr G S true Wopp := by
                simpa [B, S'', W₀'', hp'] using hSdiff
              rw [hSdiff']
              simpa [hp', p, Vtop, A, S', B, S'', W₀'', σ₁'] using hOpp
          · -- `Wopp = ∅`: player `p` wins all of `S`!
            simp only [hne₂, ↓reduceIte]
            have hWopp_emp : Wopp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne₂
            cases hp : decide (c % 2 = 1) with
            | true =>
              have hp' : p = true := hp
              have hW0_emp : W₀' = ∅ := by simpa [Wopp, hp'] using hWopp_emp
              have hS'eq : S' \ W₀' = S' := by rw [hW0_emp, Finset.sdiff_empty]
              have hwinp' : WinsOnSubgame G S' S' p σ₁' := by
                simpa [hp', hS'eq, W₀'] using hwin1'
              have hall :=
                winsOnSubgame_of_all_sdiff G hS hc (by simpa [p, Vtop, A, S'] using hwinp')
              simp only [↓reduceIte, Finset.sdiff_empty]
              exact ⟨trivial, winsOnSubgame_empty G S false id,
                by simpa [hp, p, Vtop, A, S', σ₁'] using hall⟩
            | false =>
              have hp' : p = false := hp
              have hSdiff_emp : S' \ W₀' = ∅ := by simpa [Wopp, hp'] using hWopp_emp
              have hW0_eq : W₀' = S' := Finset.Subset.antisymm hwin0'.1
                (Finset.sdiff_eq_empty_iff_subset.mp hSdiff_emp)
              have hwinp' : WinsOnSubgame G S' S' p σ₀' := by
                simpa [hp', hW0_eq, W₀'] using hwin0'
              have hall :=
                winsOnSubgame_of_all_sdiff G hS hc (by simpa [p, Vtop, A, S'] using hwinp')
              simp only [Bool.false_eq_true, ↓reduceIte, Finset.sdiff_self]
              exact ⟨trivial, by simpa [hp, p, Vtop, A, S', σ₀'] using hall,
                winsOnSubgame_empty G S true id⟩
        · -- `Vtop = ∅`: all vertices in `S` already have priority `< c`.
          simp only [hne, ↓reduceIte]
          have hc' : ∀ v ∈ S, (G.prio v).val < c := by
            intro v hvS
            have hne_c : (G.prio v).val ≠ c := fun heq =>
              hne ⟨v, Finset.mem_filter.mpr ⟨hvS, heq⟩⟩
            have hlt := hc v hvS
            omega
          exact ihc S hS hc'
    intro S hS hc
    exact hloop S.card S le_rfl hS hc

omit [DecidableEq V] in
private theorem winsFrom_of_winsOnSubgame_univ {G : FinParityGame V d} {W : Finset V} {p : Bool}
    {σ : V → V} (h : WinsOnSubgame G Finset.univ W p σ) (v₀ : V) (hv₀ : v₀ ∈ W) :
    ∃ σ', G.toTotalParityGame.WinsFrom p σ' v₀ ∧
      (∀ v ∈ W, G.owner v = p → σ' v = σ v) := by
  classical
  let σ' : V → V := fun v => if v ∈ W then σ v else (G.total v).choose
  refine ⟨σ', ⟨fun v hown => ?_, fun π hπ0 hfol => ?_⟩, fun v hv _ => by simp [σ', hv]⟩
  · dsimp only [σ']
    split_ifs with hvW
    · exact (h.2.1 v hvW hown).2
    · exact (G.total v).choose_spec
  · have hstay : ∀ n, π n ∈ W := by
      intro n
      induction n with
      | zero => exact hπ0 ▸ hv₀
      | succ n ih =>
        by_cases hown : G.owner (π n) = p
        · have hm := hfol.2 n hown
          dsimp only [σ'] at hm
          simp only [ih, ↓reduceIte] at hm
          rw [hm]
          exact (h.2.1 (π n) ih hown).1
        · exact h.2.2.1 (π n) ih hown (π (n + 1)) (Finset.mem_univ _) (hfol.1 n)
    refine h.2.2.2 π (hπ0 ▸ hv₀) (fun n => ⟨Finset.mem_univ _, hfol.1 n⟩) fun n hown => ?_
    have hm := hfol.2 n hown
    dsimp only [σ'] at hm
    simp only [hstay n, ↓reduceIte] at hm
    exact hm

/-- **Soundness and completeness of the computable Zielonka solver**: for any finite total parity
game `G`, `v ∈ G.solveEveWin` iff Eve has a positional winning strategy from `v`. -/
theorem FinParityGame.mem_solveEveWin_iff (G : FinParityGame V d) (v : V) :
    v ∈ G.solveEveWin ↔ G.toTotalParityGame.PlayerWins false v := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  have hS : IsSubgame G Finset.univ := fun u _ => by
    rcases G.total u with ⟨w, hw⟩
    exact ⟨w, Finset.mem_univ w, hw⟩
  have hc : ∀ u ∈ (Finset.univ : Finset V), (G.prio u).val < d := fun u _ => (G.prio u).isLt
  rcases zielonkaSolveStrat_spec G d Finset.univ hS hc with ⟨heq, hwin0, hwin1⟩
  have hsolve : G.solveEveWin = (zielonkaSolveStrat G d Finset.univ).1 := heq.symm
  rw [hsolve]
  constructor
  · intro hv
    rcases winsFrom_of_winsOnSubgame_univ hwin0 v hv with ⟨σ', hwin, _⟩
    exact ⟨σ', hwin⟩
  · intro hEve
    by_contra hnot
    have hv1 : v ∈ Finset.univ \ (zielonkaSolveStrat G d Finset.univ).1 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
    rcases winsFrom_of_winsOnSubgame_univ hwin1 v hv1 with ⟨τ', hwinτ, _⟩
    exact G.toTotalParityGame.not_both_playerWins false v ⟨hEve, ⟨τ', hwinτ⟩⟩

/-- **Computable positional winning strategy theorem**: given `[LinearOrder V]`, the computable
strategy `G.solveEveStrategy` is a valid winning positional strategy for Eve on `G.solveEveWin`
(staying inside `G.solveEveWin` and winning every conforming play). -/
theorem FinParityGame.solveEveStrategy_wins [LinearOrder V] (G : FinParityGame V d) :
    (∀ v ∈ G.solveEveWin, G.owner v = false →
      G.solveEveStrategy v ∈ G.solveEveWin ∧ G.edge v (G.solveEveStrategy v) = true) ∧
    (∀ v ∈ G.solveEveWin, G.owner v = true →
      ∀ w, G.edge v w = true → w ∈ G.solveEveWin) ∧
    (∀ v₀ ∈ G.solveEveWin, ∀ π : ℕ → V, π 0 = v₀ →
      G.toTotalParityGame.IsPlay π →
      (∀ n, G.owner (π n) = false → π (n + 1) = G.solveEveStrategy (π n)) →
      G.toTotalParityGame.ParityWins false π) := by
  have hS : IsSubgame G Finset.univ := fun u _ => by
    rcases G.total u with ⟨w, hw⟩
    exact ⟨w, Finset.mem_univ w, hw⟩
  have hc : ∀ u ∈ (Finset.univ : Finset V), (G.prio u).val < d := fun u _ => (G.prio u).isLt
  rcases zielonkaSolveStrat_spec G d Finset.univ hS hc with ⟨heq, hwin0, _⟩
  have hsolve : G.solveEveWin = (zielonkaSolveStrat G d Finset.univ).1 := heq.symm
  rw [hsolve]
  refine ⟨hwin0.2.1,
    fun v hv hown w he => hwin0.2.2.1 v hv (by simp [hown]) w (Finset.mem_univ w) he,
    fun v₀ hv₀ π hπ0 hplay hfol => ?_⟩
  exact hwin0.2.2.2 π (hπ0 ▸ hv₀) (fun n => ⟨Finset.mem_univ _, hplay n⟩) hfol

end ComputableZielonka

end Papers.arxiv_2401_06596
