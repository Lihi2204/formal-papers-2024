module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Butyrin, Vladimir Gurvich, Anton
   Lutsenko, Mariya Naumova, Maxim Peskin, "A counterexample to conjecture "Catch 22"",
   arXiv:2406.14587, https://arxiv.org/abs/2406.14587. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14587.SinkContraction
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Pre-Terminal Graph Reductions for Deterministic Graphical Games

Formalizes the three graph-reduction operations from Proposition 1 (`arXiv:2406.14587v2`,
`main.tex:701-725`): `restrictReachable`, `deleteBadTerminalEdge`, and `contractForcedMove`.

## Source correspondence & formalization notes
- `arXiv:2406.14587v2` (`main.tex`, lines 701–725). Formalization notes: None.
-/

public section
namespace Papers.arxiv_2406_14587
open Finset Function GameTheory GraphicalGame Relation

section PreTerminalReductions
universe uι uV uE
variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- Pull back a `LinearOrder` along an injective embedding `f : Ω' ↪ Ω`. -/
@[instance_reducible]
def embedLinearOrder {Ω' Ω : Type*} (f : Ω' ↪ Ω) (L : LinearOrder Ω) : LinearOrder Ω' :=
  let _ := L; LinearOrder.lift' f f.injective
@[simp] theorem embedLinearOrder_le_iff {Ω' Ω : Type*} (f : Ω' ↪ Ω) (L : LinearOrder Ω)
    {a b : Ω'} : (embedLinearOrder f L).le a b ↔ L.le (f a) (f b) := Iff.rfl
@[simp] theorem embedLinearOrder_lt_iff {Ω' Ω : Type*} (f : Ω' ↪ Ω) (L : LinearOrder Ω)
    {a b : Ω'} : (embedLinearOrder f L).lt a b ↔ L.lt (f a) (f b) := Iff.rfl

private theorem eq_of_rtg_term (G : GraphicalGame ι V) {u v : V} (hu : IsEmpty (Σ w : V, u ⟶ w))
    (hr : ReflTransGen G.toDigraph.Adj u v) : u = v :=
  (ReflTransGen.cases_head hr).elim id fun ⟨_, h, _⟩ ↦ hu.elim ⟨_, (G.toDigraph_adj.mp h).some⟩
private theorem mem_val_scc_iff {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (hscc : ∀ a b : W, G'.toDigraph.toSCC a =
      G'.toDigraph.toSCC b ↔ G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    {S : G'.toDigraph.SCC} {a b : W} (ha : a ∈ S.carrier) :
    val b ∈ (G.toDigraph.toSCC (val a)).carrier ↔ b ∈ S.carrier := by
  rw [Digraph.SCC.mem_carrier, Digraph.SCC.mem_carrier, ← hscc b a, Digraph.SCC.mem_carrier.mp ha]
private theorem scc_singleton_val_eq {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (hscc : ∀ a b : W, G'.toDigraph.toSCC a =
      G'.toDigraph.toSCC b ↔ G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    {b x : W} (hc : (G'.toDigraph.toSCC b).carrier = {b})
    (hz : G.toDigraph.toSCC (val x) = G.toDigraph.toSCC (val b)) : val x = val b :=
  congrArg val (Set.mem_singleton_iff.mp (hc ▸ Digraph.SCC.mem_carrier.mpr ((hscc x b).mpr hz)))
private theorem isPlayOnce_of_val {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    (G : GraphicalGame ι V) (val : W → V) (hval : Injective val)
    (hne : ∀ a : W, Nonempty (Σ b : W, a ⟶ b) → Nonempty (Σ w : V, val a ⟶ w))
    (hpo : G.IsPlayOnce) (hpl : ∀ a ha, G'.playerOf ⟨a, ha⟩ =
      G.playerOf ⟨val a, hne a ha⟩ := by intros; rfl) : G'.IsPlayOnce :=
  (isPlayOnce_def _).mpr fun i ↦ ⟨fun ⟨⟨a, ha⟩, hpa⟩ ⟨⟨b, hb⟩, hpb⟩ ↦ Subtype.ext (Subtype.ext
    (hval (congrArg (fun z ↦ z.1.1) (((isPlayOnce_def _).mp hpo i).elim ⟨⟨val a, hne a ha⟩,
      (hpl a ha).symm.trans hpa⟩ ⟨⟨val b, hne b hb⟩, (hpl b hb).symm.trans hpb⟩))))⟩
private theorem isTransient_iff_of_val {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (hval : Injective val)
    (hscc : ∀ a b : W, G'.toDigraph.toSCC a = G'.toDigraph.toSCC b ↔
      G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    (hmove : ∀ a : W, Nonempty (Σ b : W, a ⟶ b) ↔ Nonempty (Σ w : V, val a ⟶ w))
    (hnlf : ∀ a : W, (G'.toDigraph.toSCC a).carrier = {a} → IsEmpty (a ⟶ a) →
      IsEmpty (val a ⟶ val a)) (hnlb : ∀ a : W, (G.toDigraph.toSCC (val a)).carrier = {val a} →
      IsEmpty (val a ⟶ val a) → IsEmpty (a ⟶ a)) (hcarv : ∀ a : W,
      (G'.toDigraph.toSCC a).carrier = {a} → IsEmpty (a ⟶ a) →
      ∀ z ∈ (G.toDigraph.toSCC (val a)).carrier, z = val a) (a : W) :
    G'.IsTransientSCC (G'.toDigraph.toSCC a) ↔ G.IsTransientSCC (G.toDigraph.toSCC (val a)) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨b, hc, hne, hnl⟩ := isTransientSCC_iff.mp ht
    obtain rfl : a = b := by simpa [hc] using Digraph.SCC.mem_carrier_self G'.toDigraph a
    exact isTransientSCC_iff.mpr ⟨val a, Set.ext fun z ↦ ⟨hcarv a hc hnl z, fun hz ↦
      (Set.mem_singleton_iff.mp hz) ▸ rfl⟩, (hmove a).mp hne, hnlf a hc hnl⟩
  · obtain ⟨w, hc, hne, hnl⟩ := isTransientSCC_iff.mp ht
    obtain rfl : val a = w := by simpa [hc] using Digraph.SCC.mem_carrier_self G.toDigraph (val a)
    exact isTransientSCC_iff.mpr ⟨a, Set.ext fun b ↦ ⟨fun hb ↦ Set.mem_singleton_iff.mpr (hval
      (by simpa [hc] using Digraph.SCC.mem_carrier.mpr ((hscc b a).mp hb))), fun hb ↦
      (Set.mem_singleton_iff.mp hb) ▸ rfl⟩, (hmove a).mpr hne, hnlb a hc hnl⟩
private noncomputable def outcomeEquivOfMap {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (hscc : ∀ a b : W, G'.toDigraph.toSCC a =
      G'.toDigraph.toSCC b ↔ G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    (htr : ∀ a : W, G'.IsTransientSCC (G'.toDigraph.toSCC a) ↔
      G.IsTransientSCC (G.toDigraph.toSCC (val a)))
    (hrep : ∀ ω : G.Outcome, ∃ a : W, val a ∈ ω.1.carrier) : G'.Outcome ≃ G.Outcome :=
  let toF : G'.Outcome → G.Outcome := fun ω' ↦ let a := ω'.1.carrier_nonempty.choose
    ⟨G.toDigraph.toSCC (val a), fun ht ↦ ω'.2
      ((Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.choose_spec) ▸ (htr a).mpr ht)⟩
  { toFun := toF, invFun := fun ω ↦ let a := (hrep ω).choose; ⟨G'.toDigraph.toSCC a, fun ht ↦ ω.2
      ((Digraph.SCC.mem_carrier.mp (hrep ω).choose_spec) ▸ (htr a).mp ht)⟩
    left_inv := fun ω' ↦ Subtype.ext (((hscc _ _).mpr (Digraph.SCC.mem_carrier.mp
      (hrep (toF ω')).choose_spec)).trans (Digraph.SCC.mem_carrier.mp
      ω'.1.carrier_nonempty.choose_spec))
    right_inv := fun ω ↦ Subtype.ext (((hscc _ _).mp (Digraph.SCC.mem_carrier.mp
      (G'.toDigraph.toSCC (hrep ω).choose).carrier_nonempty.choose_spec)).trans
      (Digraph.SCC.mem_carrier.mp (hrep ω).choose_spec)) }
private theorem outcomeMap_val_of_scc {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (hscc : ∀ a b : W, G'.toDigraph.toSCC a =
      G'.toDigraph.toSCC b ↔ G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    (ω' : G'.Outcome) {a : W} (ha : a ∈ ω'.1.carrier) :
    G.toDigraph.toSCC (val ω'.1.carrier_nonempty.choose) = G.toDigraph.toSCC (val a) :=
  (hscc _ a).mp ((Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.choose_spec).trans
    (Digraph.SCC.mem_carrier.mp ha).symm)
private theorem conditionC0_of_preserve_val {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (f : G'.Outcome → G.Outcome)
    (hscc : ∀ a b : W, G'.toDigraph.toSCC a = G'.toDigraph.toSCC b ↔
      G.toDigraph.toSCC (val a) = G.toDigraph.toSCC (val b))
    (hadj : ∀ x y : W, G'.toDigraph.Adj x y → ReflTransGen G.toDigraph.Adj (val x) (val y))
    (hfval : ∀ (ω' : G'.Outcome) (a : W), a ∈ ω'.1.carrier → (f ω').1 = G.toDigraph.toSCC (val a))
    (pref' : ι → LinearOrder G'.Outcome) (pref : ι → LinearOrder G.Outcome)
    (hlt : ∀ i a b, (pref' i).lt a b ↔ (pref i).lt (f a) (f b)) (hbwd : ∀ (ω' : G'.Outcome)
      (a : W), a ∈ ω'.1.carrier → ω'.1.IsSink → (G.toDigraph.toSCC (val a)).IsSink)
    (hc0 : G.ConditionC0 pref) : G'.ConditionC0 pref' := by
  rw [conditionC0_iff] at hc0 ⊢; intro i ωt' ht ωc' hc; rw [hlt]
  have hterm : ∀ ω' : G'.Outcome, (f ω').IsTerminal ↔ ω'.IsTerminal := fun ω' ↦ by
    obtain ⟨a, ha⟩ := ω'.1.carrier_nonempty; rw [Outcome.isTerminal_iff, Outcome.isTerminal_iff,
      hfval ω' a ha]; exact ⟨fun hs ↦ Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y hxy ↦
      (mem_val_scc_iff val hscc ha).mp (hs.mem_carrier_of_reflTransGen
        ((mem_val_scc_iff val hscc ha).mpr hx) (hadj x y hxy)), hbwd ω' a ha⟩
  exact hc0 i _ ((hterm ωt').mpr ht) _ (Outcome.isInner_iff_not_isTerminal.mpr
    (mt (hterm ωc').mp (Outcome.isInner_iff_not_isTerminal.mp hc)))
private theorem play_val_eq_of_step {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (y' : G'.StrategyProfile) (y : G.StrategyProfile)
    (h0 : val G'.init = G.init) (hmove : ∀ a : W, Nonempty (Σ b : W, a ⟶ b) ↔
      Nonempty (Σ w : V, val a ⟶ w))
    (hs : ∀ a : W, Nonempty (Σ b : W, a ⟶ b) → val (G'.step y' a) = G.step y (val a)) (t : ℕ) :
    val (G'.play y' t) = G.play y t := by
  induction t with | zero => simp only [play_zero, h0] | succ t ih =>
    rw [G'.play_succ, G.play_succ, ← ih]; set a := G'.play y' t
    by_cases hne' : Nonempty (Σ b : W, a ⟶ b); · exact hs a hne'
    · rw [G'.step_of_isEmpty _ (not_nonempty_iff.mp hne'),
        G.step_of_isEmpty _ (not_nonempty_iff.mp (mt (hmove a).mpr hne'))]
private theorem isNashEquilibriumPref_of_proj_lift [DecidableEq ι] [Fintype V] {W : Type*}
    [Quiver W] [Fintype W] {G' : GraphicalGame ι W} {G : GraphicalGame ι V}
    (f : G'.Outcome → G.Outcome) (val : W → V) (hcard : Fintype.card W ≤ Fintype.card V)
    (hf : ∀ (ω' : G'.Outcome) (a : W), a ∈ ω'.1.carrier → (f ω').1 = G.toDigraph.toSCC (val a))
    {pref' : ι → LinearOrder G'.Outcome} {pref : ι → LinearOrder G.Outcome}
    (hle : ∀ i a b, (pref' i).le a b ↔ (pref i).le (f a) (f b))
    (proj : ∀ i, G.Strategy i → G'.Strategy i) (lift : ∀ i, G'.Strategy i → G.Strategy i)
    (hpl : ∀ i x'i, proj i (lift i x'i) = x'i) (htraj : ∀ y : G.StrategyProfile,
      ∃ t : ℕ, Fintype.card V ≤ t ∧ val (G'.play (fun j ↦ proj j (y j)) (Fintype.card V)) =
        G.play y t) {x' : G'.StrategyProfile}
    (hx' : IsNashEquilibriumPref G'.normalForm pref' x') :
    IsNashEquilibriumPref G.normalForm pref (fun i ↦ lift i (x' i)) := by
  have hnf : ∀ y, f (G'.normalForm (fun j ↦ proj j (y j))) = G.normalForm y := fun y ↦ by
    obtain ⟨_, ht, hp⟩ := htraj y
    have hm : G'.play (fun j ↦ proj j (y j)) (Fintype.card V) ∈ (G'.normalForm _).1.carrier :=
      (Digraph.SCC.mem_carrier.trans (by rw [G'.normalForm_val])).mpr (G'.toSCC_play_eq_of_le _
        hcard)
    exact Subtype.ext ((hf _ _ hm).trans ((congrArg G.toDigraph.toSCC hp).trans
      ((G.toSCC_play_eq_of_le y ht).trans (G.normalForm_val y).symm)))
  rw [isNashEquilibriumPref_iff] at hx' ⊢; intro i yi; let x := fun j ↦ lift j (x' j)
  have hpx : (fun j ↦ proj j (x j)) = x' := funext fun j ↦ hpl j (x' j)
  have hpupd : (fun j ↦ proj j (Function.update x i yi j)) = Function.update x' i (proj i yi) :=
    funext fun j ↦ by by_cases hij : j = i <;> [subst hij; skip] <;> simp [x, *]
  have hspec := (hle i _ _).mp (hx' i (proj i yi)); rwa [← hpupd, ← hpx, hnf, hnf] at hspec
private theorem playOnceMeasure_lt_of_inj [Fintype V] {W : Type*} [Quiver W] [Fintype W]
    (G' : GraphicalGame ι W) (G : GraphicalGame ι V) (val : W → V) (hval : Injective val)
    (hterm : ∀ a : W, a ∈ G'.terminals ↔ val a ∈ G.terminals)
    (f : {q : W × W // G'.toDigraph.Adj q.1 q.2} → {p : V × V // G.toDigraph.Adj p.1 p.2})
    (hf : Injective f) (hstrict : Fintype.card W < Fintype.card V ∨
      ∃ p : {p : V × V // G.toDigraph.Adj p.1 p.2}, p ∉ Set.range f) :
    playOnceMeasure G' < playOnceMeasure G := by classical
  have hV := Fintype.card_le_of_injective val hval
  have hnt : nonTerminalCount G' ≤ nonTerminalCount G := by
    rw [nonTerminalCount_def, nonTerminalCount_def]; simp only [← Fintype.card_subtype]
    exact Fintype.card_le_of_injective (fun a : {a : W // a ∉ G'.terminals} ↦
      (⟨val a.1, fun h ↦ a.2 ((hterm a.1).mpr h)⟩ : {v : V // v ∉ G.terminals}))
      fun _ _ h ↦ Subtype.ext (hval (Subtype.ext_iff.mp h))
  rw [playOnceMeasure_def, playOnceMeasure_def]; rcases hstrict with hVlt | ⟨p, hp⟩
  · have hE : digraphEdgeCount G' ≤ digraphEdgeCount G := by
      rw [digraphEdgeCount_def, digraphEdgeCount_def]; simp only [← Fintype.card_subtype]
      exact Fintype.card_le_of_injective f hf
    omega
  · have hElt : digraphEdgeCount G' < digraphEdgeCount G := by
      rw [digraphEdgeCount_def, digraphEdgeCount_def]; simp only [← Fintype.card_subtype]
      exact Fintype.card_lt_of_injective_of_notMem f hf (b := p) hp
    omega
private theorem mem_terminals_of_equiv {W : Type*} [Quiver W] {G' : GraphicalGame ι W}
    {G : GraphicalGame ι V} (val : W → V) (e : ∀ a : W, Nonempty (Σ b : W, a ⟶ b) ↔
      Nonempty (Σ w : V, val a ⟶ w)) (a : W) : a ∈ G'.terminals ↔ val a ∈ G.terminals := by
  rw [G'.mem_terminals_iff, G.mem_terminals_iff, ← not_nonempty_iff, ← not_nonempty_iff, e a]

/-! ### 1. Reachability Pruning (`main.tex:701-706`) -/
/-- Positions of `G` reachable from `G.init` by a directed walk. -/
@[ext] structure ReachableVertex (G : GraphicalGame ι V) : Type uV where
  /-- Underlying position in `V`. -/
  val : V
  /-- Reachability witness from `G.init`. -/
  reachable : ReflTransGen G.toDigraph.Adj G.init val
instance instQuiverReachableVertex (G : GraphicalGame ι V) : Quiver (ReachableVertex G) where
  Hom a b := a.val ⟶ b.val
noncomputable instance instFintypeReachableVertex [Fintype V] (G : GraphicalGame ι V) :
    Fintype (ReachableVertex G) := by classical
  let e : {v : V // ReflTransGen G.toDigraph.Adj G.init v} ≃ ReachableVertex G :=
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun a ↦ ⟨a.1, a.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact Fintype.ofEquiv _ e
/-- Bijection between outgoing moves from `a : ReachableVertex G` and from `a.val : V`. -/
def reachableOutMoveEquiv {G : GraphicalGame ι V} (a : ReachableVertex G) :
    (Σ b : ReachableVertex G, a ⟶ b) ≃ (Σ w : V, a.val ⟶ w) where
  toFun p := ⟨p.1.val, p.2⟩
  invFun m := ⟨⟨m.1, a.reachable.tail (G.toDigraph_adj.mpr ⟨m.2⟩)⟩, m.2⟩
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | ⟨_, _⟩ => rfl
/-- Pruned DG game structure restricted to vertices reachable from `G.init`. -/
def restrictReachable (G : GraphicalGame ι V) : GraphicalGame ι (ReachableVertex G) where
  playerOf := fun ⟨a, hne⟩ ↦ G.playerOf ⟨a.val, ⟨reachableOutMoveEquiv a hne.some⟩⟩
  init := ⟨G.init, .refl⟩
theorem restrictReachable_mem_terminals_iff (G : GraphicalGame ι V) (a : ReachableVertex G) :
    a ∈ (restrictReachable G).terminals ↔ a.val ∈ G.terminals :=
  mem_terminals_of_equiv ReachableVertex.val (fun b ↦ (reachableOutMoveEquiv b).nonempty_congr) a
/-- Reachability pruning preserves `IsPlayOnce`. -/
theorem restrictReachable_isPlayOnce (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) :
    (restrictReachable G).IsPlayOnce := isPlayOnce_of_val G ReachableVertex.val
  (fun _ _ ↦ ReachableVertex.ext) (fun a ha ↦ ⟨reachableOutMoveEquiv a ha.some⟩) hpo
private theorem restrictReachable_scc_eq_iff (G : GraphicalGame ι V) (a b : ReachableVertex G) :
    (restrictReachable G).toDigraph.toSCC a = (restrictReachable G).toDigraph.toSCC b ↔
      G.toDigraph.toSCC a.val = G.toDigraph.toSCC b.val := by
  have hr : ∀ x y : ReachableVertex G, ReflTransGen (restrictReachable G).toDigraph.Adj x y ↔
      ReflTransGen G.toDigraph.Adj x.val y.val := fun x y ↦
    ⟨fun h ↦ h.head_induction_on .refl fun hpq _ ih ↦ .head (G.toDigraph_adj.mpr
      ⟨((restrictReachable G).toDigraph_adj.mp hpq).some⟩) ih, fun h ↦ (h.head_induction_on
        (motive := fun u _ ↦ ∀ hu, ReflTransGen (restrictReachable G).toDigraph.Adj ⟨u, hu⟩ y)
        (fun _ ↦ by cases y; exact .refl) fun hpq _ ih hx ↦ .head ((restrictReachable
          G).toDigraph_adj.mpr ⟨(G.toDigraph_adj.mp hpq).some⟩) (ih (hx.tail hpq))) x.reachable⟩
  simp only [Digraph.toSCC_eq_iff, hr]
private theorem restrictReachable_isTransient_iff (G : GraphicalGame ι V)
    (a : ReachableVertex G) : (restrictReachable G).IsTransientSCC
      ((restrictReachable G).toDigraph.toSCC a) ↔ G.IsTransientSCC (G.toDigraph.toSCC a.val) :=
  isTransient_iff_of_val ReachableVertex.val (fun _ _ ↦ ReachableVertex.ext)
    (restrictReachable_scc_eq_iff G) (fun b ↦ (reachableOutMoveEquiv b).nonempty_congr)
    (fun _ _ hnl ↦ ⟨fun e ↦ hnl.false e⟩) (fun _ _ hnl ↦ ⟨fun e ↦ hnl.false e⟩)
    (fun b hcar _ z hz ↦ scc_singleton_val_eq ReachableVertex.val (restrictReachable_scc_eq_iff G)
      (x := ⟨z, b.reachable.trans (Digraph.toSCC_eq_iff.mp
        (Digraph.SCC.mem_carrier.mp hz).symm).1⟩) hcar (Digraph.SCC.mem_carrier.mp hz)) a
/-- Canonical outcome embedding from `(restrictReachable G).Outcome` into `G.Outcome`. -/
noncomputable def restrictReachableOutcomeEmb (G : GraphicalGame ι V) :
    (restrictReachable G).Outcome ↪ G.Outcome where
  toFun ω' := let a := ω'.1.carrier_nonempty.choose; ⟨G.toDigraph.toSCC a.val, fun ht ↦ ω'.2
    ((Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.choose_spec) ▸
      (restrictReachable_isTransient_iff G a).mpr ht)⟩
  inj' ω₁ ω₂ heq := Subtype.ext ((Digraph.SCC.mem_carrier.mp
    ω₁.1.carrier_nonempty.choose_spec).symm.trans (((restrictReachable_scc_eq_iff G _ _).mpr
      (Subtype.ext_iff.mp heq)).trans
      (Digraph.SCC.mem_carrier.mp ω₂.1.carrier_nonempty.choose_spec)))
theorem restrictReachableOutcomeEmb_val (G : GraphicalGame ι V)
    (ω' : (restrictReachable G).Outcome) {a : ReachableVertex G} (ha : a ∈ ω'.1.carrier) :
    (restrictReachableOutcomeEmb G ω').1 = G.toDigraph.toSCC a.val :=
  outcomeMap_val_of_scc ReachableVertex.val (restrictReachable_scc_eq_iff G) ω' ha
theorem restrictReachable_conditionC0 (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome)
    (hc0 : G.ConditionC0 pref) : (restrictReachable G).ConditionC0
      (fun i ↦ embedLinearOrder (restrictReachableOutcomeEmb G) (pref i)) :=
  conditionC0_of_preserve_val ReachableVertex.val (restrictReachableOutcomeEmb G)
    (restrictReachable_scc_eq_iff G) (fun _ _ hxy ↦
      .single (G.toDigraph_adj.mpr ⟨((restrictReachable G).toDigraph_adj.mp hxy).some⟩))
    (fun ω' _ ha ↦ restrictReachableOutcomeEmb_val G ω' ha) _ pref
    (fun _ _ _ ↦ embedLinearOrder_lt_iff _ _) (fun _ a ha hs' ↦ by
      rw [Digraph.SCC.isSink_iff_forall_adj] at hs' ⊢; intro x hx y hxy
      have hxr := a.reachable.trans (Digraph.toSCC_eq_iff.mp
        (Digraph.SCC.mem_carrier.mp hx).symm).1
      exact (mem_val_scc_iff _ (restrictReachable_scc_eq_iff G) ha).mpr (hs' ⟨x, hxr⟩
        ((mem_val_scc_iff _ (restrictReachable_scc_eq_iff G) ha).mp hx) ⟨y, hxr.tail hxy⟩
        ((restrictReachable G).toDigraph_adj.mpr ⟨(G.toDigraph_adj.mp hxy).some⟩))) hc0
/-- Lift a strategy of `restrictReachable G` to `G`. -/
noncomputable def liftStrategyRestrictReachable (G : GraphicalGame ι V) (i : ι)
    (x'i : (restrictReachable G).Strategy i) : G.Strategy i := by classical
  exact fun v ↦ if hr : ReflTransGen G.toDigraph.Adj G.init v.1.1 then
    let p := reachableOutMoveEquiv ⟨v.1.1, hr⟩ (let m := x'i ⟨⟨⟨v.1.1, hr⟩,
      ⟨(reachableOutMoveEquiv ⟨v.1.1, hr⟩).symm v.1.2.some⟩⟩, v.2⟩; ⟨m.1, m.2⟩)
    ⟨p.1, p.2⟩ else ⟨v.1.2.some.1, v.1.2.some.2⟩
/-- Project a strategy of `G` to `restrictReachable G`. -/
def projStrategyRestrictReachable (G : GraphicalGame ι V) (i : ι) (xi : G.Strategy i) :
    (restrictReachable G).Strategy i := fun ⟨⟨a, hne⟩, hp⟩ ↦
  let m := xi ⟨⟨a.val, ⟨reachableOutMoveEquiv a hne.some⟩⟩, hp⟩
  let p := (reachableOutMoveEquiv a).symm ⟨m.1, m.2⟩; ⟨p.1, p.2⟩
/-- Lifting a pure Nash equilibrium from `restrictReachable G` yields one for `G`. -/
theorem isNashEquilibriumPref_lift_of_restrictReachable [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome)
    (x' : (restrictReachable G).StrategyProfile)
    (hx' : IsNashEquilibriumPref (restrictReachable G).normalForm
      (fun i ↦ embedLinearOrder (restrictReachableOutcomeEmb G) (pref i)) x') :
    IsNashEquilibriumPref G.normalForm pref (fun i ↦ liftStrategyRestrictReachable G i (x' i)) :=
  isNashEquilibriumPref_of_proj_lift (restrictReachableOutcomeEmb G) ReachableVertex.val
    (Fintype.card_le_of_injective _ fun _ _ ↦ ReachableVertex.ext)
    (fun ω' _ ha ↦ restrictReachableOutcomeEmb_val G ω' ha) (fun _ _ _ ↦ embedLinearOrder_le_iff _
    _) (projStrategyRestrictReachable G) (liftStrategyRestrictReachable G)
    (fun _ x'j ↦ funext fun ⟨⟨⟨u, hu⟩, hne⟩, hp⟩ ↦ by
      dsimp [projStrategyRestrictReachable, liftStrategyRestrictReachable]
      rw [dite_eq_left_of_eq_true (eq_true hu)]; rcases x'j ⟨⟨⟨u, hu⟩, hne⟩, hp⟩ with ⟨⟨_, _⟩, _⟩
      rfl) (fun y ↦ ⟨Fintype.card V, le_rfl, play_val_eq_of_step ReachableVertex.val
      (fun j ↦ projStrategyRestrictReachable G j (y j)) y rfl
      (fun a ↦ (reachableOutMoveEquiv a).nonempty_congr) (fun a hne ↦ by
        rw [(restrictReachable G).step_of_nonempty _ hne,
          G.step_of_nonempty _ ⟨reachableOutMoveEquiv a hne.some⟩]; rfl) _⟩) hx'
/-- If `G` has an unreachable vertex, `playOnceMeasure` strictly decreases. -/
theorem playOnceMeasure_restrictReachable_lt [Fintype V] (G : GraphicalGame ι V) {u : V}
    (hunreach : ¬ ReflTransGen G.toDigraph.Adj G.init u) :
    playOnceMeasure (restrictReachable G) < playOnceMeasure G :=
  playOnceMeasure_lt_of_inj (restrictReachable G) G ReachableVertex.val
    (fun _ _ ↦ ReachableVertex.ext) (restrictReachable_mem_terminals_iff G)
    (fun q ↦ ⟨(q.1.1.val, q.1.2.val), G.toDigraph_adj.mpr
      ⟨((restrictReachable G).toDigraph_adj.mp q.2).some⟩⟩)
    (fun _ _ h ↦ by obtain ⟨_, _⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp h); ext <;> assumption)
    (Or.inl (Fintype.card_lt_of_injective_of_notMem _ (fun _ _ ↦ ReachableVertex.ext) (b := u)
      fun ⟨a, ha⟩ ↦ hunreach (ha ▸ a.reachable)))

/-! ### 2. Deleting a Bad Terminal Move (`main.tex:708-716`) -/
/-- Vertex wrapper for the subquiver obtained by deleting all arcs from `v₀` to `t₂`. -/
@[ext] structure DeleteArcVertex (V : Type uV) (_v₀ _t₂ : V) : Type uV where
  /-- Underlying position in `V`. -/
  val : V
instance instQuiverDeleteArcVertex (v₀ t₂ : V) : Quiver (DeleteArcVertex V v₀ t₂) where
  Hom a b := {_e : a.val ⟶ b.val // ¬ (a.val = v₀ ∧ b.val = t₂)}
instance instFintypeDeleteArcVertex [Fintype V] (v₀ t₂ : V) : Fintype (DeleteArcVertex V v₀ t₂) :=
  Fintype.ofEquiv V ⟨DeleteArcVertex.mk, DeleteArcVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
private theorem deleteArc_out_nonempty_iff {v₀ t₁ t₂ : V} (ht_ne : t₁ ≠ t₂)
    (he₁ : Nonempty (v₀ ⟶ t₁)) (a : DeleteArcVertex V v₀ t₂) :
    Nonempty (Σ b : DeleteArcVertex V v₀ t₂, a ⟶ b) ↔ Nonempty (Σ w : V, a.val ⟶ w) := by
  classical exact ⟨fun ⟨⟨b, e⟩⟩ ↦ ⟨⟨b.val, e.1⟩⟩, fun ⟨⟨w, e⟩⟩ ↦ if h : a.val = v₀ ∧ w = t₂
    then ⟨⟨⟨t₁⟩, ⟨h.1.symm ▸ he₁.some, fun h' ↦ ht_ne h'.2⟩⟩⟩ else ⟨⟨⟨w⟩, ⟨e, h⟩⟩⟩⟩
/-- Reduced DG game obtained by deleting arcs `(v₀, t₂)` when `v₀` has an arc to `t₁ ≠ t₂`. -/
def deleteBadTerminalEdge (G : GraphicalGame ι V) (v₀ t₁ t₂ : V) (ht_ne : t₁ ≠ t₂)
    (he₁ : Nonempty (v₀ ⟶ t₁)) : GraphicalGame ι (DeleteArcVertex V v₀ t₂) where
  playerOf := fun ⟨a, hne⟩ ↦ G.playerOf ⟨a.val, (deleteArc_out_nonempty_iff ht_ne he₁ a).mp hne⟩
  init := ⟨G.init⟩
theorem deleteBadTerminalEdge_mem_terminals_iff (G : GraphicalGame ι V) (v₀ t₁ t₂ : V)
    (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁)) (a : DeleteArcVertex V v₀ t₂) :
    a ∈ (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).terminals ↔ a.val ∈ G.terminals :=
  mem_terminals_of_equiv DeleteArcVertex.val (deleteArc_out_nonempty_iff ht_ne he₁) a
/-- Deleting `(v₀, t₂)` preserves `IsPlayOnce`. -/
theorem deleteBadTerminalEdge_isPlayOnce (G : GraphicalGame ι V) (v₀ t₁ t₂ : V) (ht_ne : t₁ ≠ t₂)
    (he₁ : Nonempty (v₀ ⟶ t₁)) (hpo : G.IsPlayOnce) :
    (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).IsPlayOnce := isPlayOnce_of_val G
  DeleteArcVertex.val (fun _ _ ↦ DeleteArcVertex.ext)
  (fun a ↦ (deleteArc_out_nonempty_iff ht_ne he₁ a).mp) hpo
private theorem deleteBadTerminalEdge_scc_eq_iff (G : GraphicalGame ι V) {v₀ t₁ t₂ : V}
    (ht₂ : t₂ ∈ G.terminals) (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁))
    (a b : DeleteArcVertex V v₀ t₂) : (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).toDigraph.toSCC
      a = (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).toDigraph.toSCC b ↔
      G.toDigraph.toSCC a.val = G.toDigraph.toSCC b.val := by classical
  let G' := deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁; have hemp₂ := G.mem_terminals_iff.mp ht₂
  have hsub : ∀ {x y : DeleteArcVertex V v₀ t₂}, ReflTransGen G'.toDigraph.Adj x y →
      ReflTransGen G.toDigraph.Adj x.val y.val := fun h ↦ h.head_induction_on .refl fun hpq _ ih ↦
    .head (G.toDigraph_adj.mpr ⟨(G'.toDigraph_adj.mp hpq).some.1⟩) ih
  have hmut : ∀ {x y : V}, x ≠ y → ReflTransGen G.toDigraph.Adj x y → ReflTransGen G.toDigraph.Adj
      y x → ReflTransGen G'.toDigraph.Adj ⟨x⟩ ⟨y⟩ := fun {x y} hxy h1 h2 ↦ by
    have hnt₂ : y ≠ t₂ := fun hy ↦ by subst hy; exact hxy (eq_of_rtg_term G hemp₂ h2).symm
    induction h1 using ReflTransGen.head_induction_on with
    | refl => exact .refl | @head p q hpq hqy ih =>
      by_cases hbad : p = v₀ ∧ q = t₂
      · exact (hnt₂ (eq_of_rtg_term G hemp₂ (hbad.2 ▸ hqy)).symm).elim
      · exact .head (G'.toDigraph_adj.mpr ⟨⟨(G.toDigraph_adj.mp hpq).some, hbad⟩⟩)
          (if hqy_eq : q = y then hqy_eq ▸ .refl else ih hqy_eq (h2.trans (.single hpq)))
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hsub h1, hsub h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hab : a.val = b.val
  · cases a; cases b; subst hab; exact ⟨.refl, .refl⟩
  · exact ⟨hmut hab h1 h2, hmut (Ne.symm hab) h2 h1⟩
private theorem deleteBadTerminalEdge_isTransient_iff (G : GraphicalGame ι V) {v₀ t₁ t₂ : V}
    (ht₂ : t₂ ∈ G.terminals) (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁))
    (a : DeleteArcVertex V v₀ t₂) : (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).IsTransientSCC
      ((deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).toDigraph.toSCC a) ↔
      G.IsTransientSCC (G.toDigraph.toSCC a.val) :=
  have hv₀t₂ : v₀ ≠ t₂ := fun h ↦ (G.mem_terminals_iff.mp ht₂).elim ⟨t₁, h ▸ he₁.some⟩
  isTransient_iff_of_val DeleteArcVertex.val (fun _ _ ↦ DeleteArcVertex.ext)
    (deleteBadTerminalEdge_scc_eq_iff G ht₂ ht_ne he₁) (deleteArc_out_nonempty_iff ht_ne he₁)
    (fun _ _ hnl ↦ ⟨fun e ↦ hnl.false ⟨e, fun h ↦ hv₀t₂ (h.1.symm.trans h.2)⟩⟩)
    (fun _ _ hnl ↦ ⟨fun e ↦ hnl.false e.1⟩) (fun _b hcar _ z hz ↦ scc_singleton_val_eq
      DeleteArcVertex.val (deleteBadTerminalEdge_scc_eq_iff G ht₂ ht_ne he₁) (x := ⟨z⟩) hcar
      (Digraph.SCC.mem_carrier.mp hz)) a
/-- Canonical outcome bijection between `deleteBadTerminalEdge` and `G`. -/
noncomputable def deleteBadTerminalEdgeOutcomeEquiv (G : GraphicalGame ι V) {v₀ t₁ t₂ : V}
    (ht₂ : t₂ ∈ G.terminals) (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁)) :
    (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).Outcome ≃ G.Outcome :=
  outcomeEquivOfMap DeleteArcVertex.val (deleteBadTerminalEdge_scc_eq_iff G ht₂ ht_ne he₁)
    (deleteBadTerminalEdge_isTransient_iff G ht₂ ht_ne he₁)
    (fun ω ↦ ⟨⟨ω.1.carrier_nonempty.choose⟩, ω.1.carrier_nonempty.choose_spec⟩)
theorem deleteBadTerminalEdgeOutcomeEquiv_val (G : GraphicalGame ι V) {v₀ t₁ t₂ : V}
    (ht₂ : t₂ ∈ G.terminals) (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁))
    (ω' : (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).Outcome)
    {a : DeleteArcVertex V v₀ t₂} (ha : a ∈ ω'.1.carrier) :
    (deleteBadTerminalEdgeOutcomeEquiv G ht₂ ht_ne he₁ ω').1 = G.toDigraph.toSCC a.val :=
  outcomeMap_val_of_scc DeleteArcVertex.val
    (deleteBadTerminalEdge_scc_eq_iff G ht₂ ht_ne he₁) ω' ha
/-- Deleting a bad terminal move preserves `ConditionC0`. -/
theorem deleteBadTerminalEdge_conditionC0 (G : GraphicalGame ι V) {v₀ t₁ t₂ : V}
    (ht₁ : t₁ ∈ G.terminals) (ht₂ : t₂ ∈ G.terminals) (ht_ne : t₁ ≠ t₂)
    (he₁ : Nonempty (v₀ ⟶ t₁)) (pref : ι → LinearOrder G.Outcome) (hc0 : G.ConditionC0 pref) :
    (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).ConditionC0 (fun i ↦
      transferLinearOrder (deleteBadTerminalEdgeOutcomeEquiv G ht₂ ht_ne he₁) (pref i)) := by
  let G' := deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁
  have hsc := deleteBadTerminalEdge_scc_eq_iff G ht₂ ht_ne he₁
  refine conditionC0_of_preserve_val DeleteArcVertex.val
    (deleteBadTerminalEdgeOutcomeEquiv G ht₂ ht_ne he₁) hsc
    (fun _ _ hxy ↦ .single (G.toDigraph_adj.mpr ⟨(G'.toDigraph_adj.mp hxy).some.1⟩))
    (fun ω' _ ha ↦ deleteBadTerminalEdgeOutcomeEquiv_val G ht₂ ht_ne he₁ ω' ha) _ pref
    (fun _ _ _ ↦ transferLinearOrder_lt_iff _ _) (fun _ a ha hs' ↦ by
      rw [Digraph.SCC.isSink_iff_forall_adj] at hs' ⊢; intro x hx y hxy
      have hxm := (mem_val_scc_iff DeleteArcVertex.val hsc ha (b := ⟨x⟩)).mp hx
      by_cases hbad : x = v₀ ∧ y = t₂
      · rcases hbad with ⟨rfl, rfl⟩
        have ht₁_o := (mem_val_scc_iff DeleteArcVertex.val hsc ha (b := ⟨t₁⟩)).mpr
          (hs' ⟨x⟩ hxm ⟨t₁⟩ (G'.toDigraph_adj.mpr ⟨⟨he₁.some, fun h ↦ ht_ne h.2⟩⟩))
        have hxt₁ := (eq_of_rtg_term G (G.mem_terminals_iff.mp ht₁) (Digraph.toSCC_eq_iff.mp
          ((Digraph.SCC.mem_carrier.mp ht₁_o).trans (Digraph.SCC.mem_carrier.mp hx).symm)).1).symm
        exact (G.mem_terminals_iff.mp ht₁).elim ⟨t₁, hxt₁ ▸ he₁.some⟩
      · exact (mem_val_scc_iff DeleteArcVertex.val hsc ha (b := ⟨y⟩)).mpr
          (hs' ⟨x⟩ hxm ⟨y⟩ (G'.toDigraph_adj.mpr ⟨⟨(G.toDigraph_adj.mp hxy).some, hbad⟩⟩))) hc0
/-- Lift a strategy of `deleteBadTerminalEdge` to `G` via subquiver inclusion. -/
def liftStrategyDeleteBadTerminalEdge (G : GraphicalGame ι V) (v₀ t₁ t₂ : V) (ht_ne : t₁ ≠ t₂)
    (he₁ : Nonempty (v₀ ⟶ t₁)) (i : ι)
    (x'i : (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).Strategy i) : G.Strategy i :=
  fun ⟨⟨u, hne⟩, hp⟩ ↦ let m := x'i ⟨⟨⟨u⟩,
    (deleteArc_out_nonempty_iff ht_ne he₁ ⟨u⟩).mpr hne⟩, hp⟩; ⟨m.1.val, m.2.1⟩
/-- Deleting a bad terminal move never creates a pure Nash equilibrium. -/
theorem isNashEquilibriumPref_lift_of_deleteBadTerminalEdge [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) {v₀ t₁ t₂ : V} (ht₁ : t₁ ∈ G.terminals) (ht₂ : t₂ ∈ G.terminals)
    (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁)) {i₀ : ι} (hown : G.owner v₀ = some i₀)
    (pref : ι → LinearOrder G.Outcome) (hpref : (pref i₀).le
      (G.toOutcomeOfTerminal t₂ (G.mem_terminals_iff.mp ht₂))
      (G.toOutcomeOfTerminal t₁ (G.mem_terminals_iff.mp ht₁)))
    (x' : (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).StrategyProfile)
    (hx' : IsNashEquilibriumPref (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).normalForm
      (fun i ↦ transferLinearOrder
        (deleteBadTerminalEdgeOutcomeEquiv G ht₂ ht_ne he₁) (pref i)) x') :
    IsNashEquilibriumPref G.normalForm pref
      (fun j ↦ liftStrategyDeleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁ j (x' j)) := by classical
  let G' := deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁
  let L := liftStrategyDeleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁; let x := fun j ↦ L j (x' j)
  have hnf_lift : ∀ y' : G'.StrategyProfile, deleteBadTerminalEdgeOutcomeEquiv G ht₂ ht_ne he₁
      (G'.normalForm y') = G.normalForm (fun j ↦ L j (y' j)) := fun y' ↦ by
    have hm : G'.play y' (Fintype.card V) ∈ (G'.normalForm y').1.carrier :=
      (Digraph.SCC.mem_carrier.trans (by rw [G'.normalForm_val])).mpr (G'.toSCC_play_eq_of_le _
        (Fintype.card_congr (Equiv.mk DeleteArcVertex.val DeleteArcVertex.mk
          (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl) : DeleteArcVertex V v₀ t₂ ≃ V)).le)
    exact Subtype.ext ((deleteBadTerminalEdgeOutcomeEquiv_val G ht₂ ht_ne he₁ _ hm).trans
      ((congrArg G.toDigraph.toSCC (play_val_eq_of_step DeleteArcVertex.val y'
        (fun j ↦ L j (y' j)) rfl (deleteArc_out_nonempty_iff ht_ne he₁) (fun a hne ↦ by
          rw [G'.step_of_nonempty _ hne, G.step_of_nonempty _
            ((deleteArc_out_nonempty_iff ht_ne he₁ a).mp hne)]; rfl) _)).trans
        (G.normalForm_val _).symm))
  rw [isNashEquilibriumPref_iff] at hx' ⊢; intro i yi
  let yi' : G'.Strategy i := fun ⟨⟨a, hne'⟩, hp⟩ ↦
    let m := yi ⟨⟨a.val, (deleteArc_out_nonempty_iff ht_ne he₁ a).mp hne'⟩, hp⟩
    if hb : a.val = v₀ ∧ m.1 = t₂ then ⟨⟨t₁⟩, ⟨hb.1.symm ▸ he₁.some, fun h ↦ ht_ne h.2⟩⟩
    else ⟨⟨m.1⟩, ⟨m.2, hb⟩⟩
  have hx'_le : (pref i).le (G.normalForm (Function.update x i (L i yi'))) (G.normalForm x) := by
    have hlu : Function.update x i (L i yi') = fun j ↦ L j (Function.update x' i yi' j) :=
      funext fun j ↦ by by_cases hij : j = i <;> [subst hij; skip] <;> simp [x, *]
    have hs := (transferLinearOrder_le_iff _ _).mp (hx' i yi')
    rwa [hnf_lift, hnf_lift, ← hlu] at hs
  have hplay : ∀ N : ℕ, (∀ k < N, ¬ (G.play (Function.update x i yi) k = v₀ ∧
      G.step (Function.update x i yi) v₀ = t₂)) → G.play (Function.update x i (L i yi')) N =
        G.play (Function.update x i yi) N := fun N hN ↦ by
    induction N with | zero => simp only [play_zero] | succ k ih =>
      rw [G.play_succ, G.play_succ, ih fun m hm ↦ hN m (Nat.lt_succ_of_lt hm)]
      by_cases hne : Nonempty (Σ w : V, G.play (Function.update x i yi) k ⟶ w)
      · by_cases hij : G.playerOf ⟨_, hne⟩ = i
        · rw [G.step_eq_of_playerOf _ hne hij, G.step_eq_of_playerOf _ hne hij,
            Function.update_self, Function.update_self]
          dsimp [L, liftStrategyDeleteBadTerminalEdge, yi']; split_ifs with hb
          · exact (hN k (Nat.lt_succ_self k) ⟨hb.1, by rw [← hb.1,
              G.step_eq_of_playerOf _ hne hij, Function.update_self]; exact hb.2⟩).elim
          · rfl
        · rw [G.step_of_nonempty _ hne, G.step_of_nonempty _ hne,
            Function.update_of_ne hij, Function.update_of_ne hij]
      · have he := not_nonempty_iff.mp hne; rw [G.step_of_isEmpty _ he, G.step_of_isEmpty _ he]
  by_cases hex : ∃ k : ℕ, G.play (Function.update x i yi) k = v₀ ∧
      G.step (Function.update x i yi) v₀ = t₂
  · let k₀ := Nat.find hex; obtain ⟨hk₀, hs₂⟩ := Nat.find_spec hex
    obtain rfl : i = i₀ := by_contra fun hne_i ↦ by
      have hne₀ : Nonempty (Σ w : V, v₀ ⟶ w) := ⟨⟨t₁, he₁.some⟩⟩
      have hsx := (G.step_update_ne x yi
        (hown ▸ fun h ↦ hne_i (Option.some.inj h).symm)).symm.trans hs₂
      rw [G.step_of_nonempty x hne₀] at hsx; exact (x' _ ⟨⟨⟨v₀⟩,
        (deleteArc_out_nonempty_iff ht_ne he₁ ⟨v₀⟩).mpr hne₀⟩, rfl⟩).2.2 ⟨rfl, hsx⟩
    obtain ⟨hne₀, hp₀⟩ := G.owner_eq_some_iff.mp hown
    have hs₁ : G.step (Function.update x i (L i yi')) v₀ = t₁ := by
      rw [G.step_eq_of_playerOf _ hne₀ hp₀, Function.update_self]
      dsimp [L, liftStrategyDeleteBadTerminalEdge, yi']; split_ifs with h
      · rfl
      · exact (h ⟨rfl, by have hs := G.step_eq_of_playerOf (Function.update x i yi) hne₀ hp₀
                          rw [Function.update_self, hs₂] at hs; exact hs.symm⟩).elim
    have hnf₂ : G.normalForm (Function.update x i yi) =
        G.toOutcomeOfTerminal t₂ (G.mem_terminals_iff.mp ht₂) := Subtype.ext
      ((G.normalForm_eq_of_terminal _ (G.mem_terminals_iff.mp ht₂) (t := k₀ + 1)
        (by rw [G.play_succ, hk₀, hs₂])).trans (G.toOutcomeOfTerminal_val _ _).symm)
    have hnf₁ : G.normalForm (Function.update x i (L i yi')) =
        G.toOutcomeOfTerminal t₁ (G.mem_terminals_iff.mp ht₁) := Subtype.ext
      ((G.normalForm_eq_of_terminal _ (G.mem_terminals_iff.mp ht₁) (t := k₀ + 1)
        (by rw [G.play_succ, hplay k₀ fun k hk hb ↦ Nat.find_min hex hk hb, hk₀, hs₁])).trans
        (G.toOutcomeOfTerminal_val _ _).symm)
    rw [hnf₂]; rw [hnf₁] at hx'_le; exact (pref i).le_trans _ _ _ hpref hx'_le
  · push Not at hex; have heq : G.normalForm (Function.update x i (L i yi')) =
        G.normalForm (Function.update x i yi) := Subtype.ext ((G.normalForm_val _).trans
      ((congrArg G.toDigraph.toSCC (hplay _ fun k _ ⟨hk, hs⟩ ↦ hex k hk hs)).trans
        (G.normalForm_val _).symm)); rwa [← heq]
/-- Deleting `(v₀, t₂)` strictly decreases `digraphEdgeCount` and `playOnceMeasure`. -/
theorem playOnceMeasure_deleteBadTerminalEdge_lt [Fintype V] (G : GraphicalGame ι V)
    {v₀ t₁ t₂ : V} (ht_ne : t₁ ≠ t₂) (he₁ : Nonempty (v₀ ⟶ t₁)) (he₂ : Nonempty (v₀ ⟶ t₂)) :
    playOnceMeasure (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁) < playOnceMeasure G :=
  playOnceMeasure_lt_of_inj (deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁) G DeleteArcVertex.val
    (fun _ _ ↦ DeleteArcVertex.ext) (deleteBadTerminalEdge_mem_terminals_iff G v₀ t₁ t₂ ht_ne he₁)
    (fun q ↦ ⟨(q.1.1.val, q.1.2.val), G.toDigraph_adj.mpr
      ⟨((deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).toDigraph_adj.mp q.2).some.1⟩⟩)
    (fun _ _ h ↦ by obtain ⟨_, _⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp h); ext <;> assumption)
    (Or.inr ⟨⟨(v₀, t₂), G.toDigraph_adj.mpr he₂⟩, fun ⟨q, hq⟩ ↦
      ((deleteBadTerminalEdge G v₀ t₁ t₂ ht_ne he₁).toDigraph_adj.mp q.2).some.2
        (Prod.ext_iff.mp (Subtype.ext_iff.mp hq))⟩)

/-! ### 3. Forced-Move Contraction (`main.tex:720-724`) -/
/-- Positions remaining after contracting a forced-move vertex `v₀` into `w₀`. -/
@[ext] structure ContractForcedVertex (V : Type uV) [Quiver.{uE} V] (v₀ _w₀ : V) : Type uV where
  /-- Underlying position in `V`. -/
  val : V
  /-- Proof that this vertex is not the contracted vertex `v₀`. -/
  ne : val ≠ v₀
/-- Directed edges in `ContractForcedVertex V v₀ w₀`: direct and rerouted arcs. -/
inductive ContractForcedEdge (V : Type uV) [Quiver.{uE} V] (v₀ w₀ : V) :
    ContractForcedVertex V v₀ w₀ → ContractForcedVertex V v₀ w₀ → Type (max uV uE)
  | direct {a b : ContractForcedVertex V v₀ w₀} (e : a.val ⟶ b.val) :
      ContractForcedEdge V v₀ w₀ a b
  | reroute {a b : ContractForcedVertex V v₀ w₀} (hb : b.val = w₀) (e : a.val ⟶ v₀) :
      ContractForcedEdge V v₀ w₀ a b
instance instQuiverContractForcedVertex (v₀ w₀ : V) :
    Quiver (ContractForcedVertex V v₀ w₀) where Hom := ContractForcedEdge V v₀ w₀
noncomputable instance instFintypeContractForcedVertex [Fintype V] (v₀ w₀ : V) :
    Fintype (ContractForcedVertex V v₀ w₀) := by classical
  let e : {v : V // v ≠ v₀} ≃ ContractForcedVertex V v₀ w₀ :=
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun a ↦ ⟨a.1, a.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact Fintype.ofEquiv _ e
/-- Bijection between outgoing moves from `a` in `ContractForcedVertex` and `a.val` in `V`. -/
noncomputable def forcedOutMoveEquiv {v₀ w₀ : V} (hne : v₀ ≠ w₀)
    (a : ContractForcedVertex V v₀ w₀) :
    (Σ b : ContractForcedVertex V v₀ w₀, a ⟶ b) ≃ (Σ w : V, a.val ⟶ w) := by classical exact
  { toFun := fun | ⟨b, .direct e⟩ => ⟨b.val, e⟩ | ⟨_, .reroute _ e⟩ => ⟨v₀, e⟩
    invFun := fun ⟨w, e⟩ ↦ if hm : w = v₀ then ⟨⟨w₀, hne.symm⟩, .reroute rfl (hm ▸ e)⟩
      else ⟨⟨w, hm⟩, .direct e⟩
    left_inv := fun ⟨⟨bv, bne⟩, edge⟩ ↦ by cases edge with
      | direct e => simp [dite_eq_right_of_eq_false (eq_false bne)]
      | reroute hb e => have hbv : bv = w₀ := hb; subst hbv; simp
    right_inv := fun ⟨w, e⟩ ↦ by by_cases hw : w = v₀ <;> [subst hw; skip] <;> simp [*] }
/-- DG game obtained by contracting forced-move vertex `v₀` into `w₀ ≠ v₀`. -/
noncomputable def contractForcedMove (G : GraphicalGame ι V) (v₀ w₀ : V) (hne : v₀ ≠ w₀) :
    GraphicalGame ι (ContractForcedVertex V v₀ w₀) where
  playerOf := fun ⟨a, hne'⟩ ↦ G.playerOf ⟨a.val, ⟨forcedOutMoveEquiv hne a hne'.some⟩⟩
  init := by classical exact if h : G.init = v₀ then ⟨w₀, hne.symm⟩ else ⟨G.init, h⟩
theorem contractForcedMove_mem_terminals_iff (G : GraphicalGame ι V) (v₀ w₀ : V) (hne : v₀ ≠ w₀)
    (a : ContractForcedVertex V v₀ w₀) :
    a ∈ (contractForcedMove G v₀ w₀ hne).terminals ↔ a.val ∈ G.terminals :=
  mem_terminals_of_equiv ContractForcedVertex.val
    (fun b ↦ (forcedOutMoveEquiv hne b).nonempty_congr) a
/-- Contracting a forced move preserves `IsPlayOnce`. -/
theorem contractForcedMove_isPlayOnce (G : GraphicalGame ι V) (v₀ w₀ : V) (hne : v₀ ≠ w₀)
    (hpo : G.IsPlayOnce) : (contractForcedMove G v₀ w₀ hne).IsPlayOnce :=
  isPlayOnce_of_val G ContractForcedVertex.val (fun _ _ ↦ ContractForcedVertex.ext)
    (fun a ha ↦ ⟨forcedOutMoveEquiv hne a ha.some⟩) hpo
private theorem reflTransGen_contractForcedMove_iff (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) (a b : ContractForcedVertex V v₀ w₀) :
    ReflTransGen (contractForcedMove G v₀ w₀ hne).toDigraph.Adj a b ↔
      ReflTransGen G.toDigraph.Adj a.val b.val := by classical
  let G' := contractForcedMove G v₀ w₀ hne; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.head_induction_on .refl fun hxy _ ih ↦ by
      rcases (G'.toDigraph_adj.mp hxy).some with ⟨e⟩ | ⟨hyw, e⟩
      · exact .head (G.toDigraph_adj.mpr ⟨e⟩) ih
      · rw [hyw] at ih; exact .head (G.toDigraph_adj.mpr ⟨e⟩) (.head (G.toDigraph_adj.mpr hw₀) ih)
  · have aux : ∀ {x : V}, ReflTransGen G.toDigraph.Adj x b.val →
        (∀ hx : x ≠ v₀, ReflTransGen G'.toDigraph.Adj ⟨x, hx⟩ b) ∧
        (x = v₀ → ReflTransGen G'.toDigraph.Adj ⟨w₀, hne.symm⟩ b) := fun hr ↦ by
      induction hr using ReflTransGen.head_induction_on with
      | refl => exact ⟨fun _ ↦ .refl, fun hb ↦ (b.ne hb).elim⟩
      | @head _ z hxz _ ih =>
        refine ⟨fun hx ↦ ?_, fun hxv ↦ ?_⟩
        · by_cases hz : z = v₀
          · subst hz; exact .head (G'.toDigraph_adj.mpr ⟨.reroute rfl
              (G.toDigraph_adj.mp hxz).some⟩) (ih.2 rfl)
          · exact .head (G'.toDigraph_adj.mpr ⟨.direct (G.toDigraph_adj.mp hxz).some⟩) (ih.1 hz)
        · subst hxv; obtain rfl := huniq z (G.toDigraph_adj.mp hxz); exact ih.1 hne.symm
    exact (aux h).1 a.ne
private theorem contractForcedMove_scc_eq_iff (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) (a b : ContractForcedVertex V v₀ w₀) :
    (contractForcedMove G v₀ w₀ hne).toDigraph.toSCC a =
      (contractForcedMove G v₀ w₀ hne).toDigraph.toSCC b ↔
      G.toDigraph.toSCC a.val = G.toDigraph.toSCC b.val := by
  simp only [Digraph.toSCC_eq_iff, reflTransGen_contractForcedMove_iff G hne hw₀ huniq]
private theorem reflTransGen_from_forced (G : GraphicalGame ι V) {v₀ w₀ y : V}
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) (hy : y ≠ v₀)
    (hr : ReflTransGen G.toDigraph.Adj v₀ y) : ReflTransGen G.toDigraph.Adj w₀ y :=
  (hr.head_induction_on (motive := fun x _ ↦ x = v₀ → ReflTransGen G.toDigraph.Adj w₀ y)
    (fun h ↦ (hy h).elim) fun hpq hqz _ hp ↦ by
      subst hp; obtain rfl := huniq _ (G.toDigraph_adj.mp hpq); exact hqz) rfl
private theorem contractForcedMove_isTransient_iff (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) (a : ContractForcedVertex V v₀ w₀) :
    (contractForcedMove G v₀ w₀ hne).IsTransientSCC ((contractForcedMove G v₀ w₀
      hne).toDigraph.toSCC a) ↔ G.IsTransientSCC (G.toDigraph.toSCC a.val) := by classical
  let G' := contractForcedMove G v₀ w₀ hne
  have hsc := contractForcedMove_scc_eq_iff G hne hw₀ huniq
  have hnlb : ∀ b : ContractForcedVertex V v₀ w₀,
      (G.toDigraph.toSCC b.val).carrier = {b.val} → IsEmpty (b.val ⟶ b.val) → IsEmpty (b ⟶ b) :=
    fun b hcar hnl ↦ ⟨fun (e' : ContractForcedEdge V v₀ w₀ b b) ↦ match e' with
      | .direct e => hnl.false e
      | .reroute haw e => b.ne (Set.mem_singleton_iff.mp (hcar ▸ Digraph.SCC.mem_carrier.mpr
          (Digraph.toSCC_eq_iff.mpr ⟨.single (G.toDigraph_adj.mpr ⟨haw.symm ▸ hw₀.some⟩),
            .single (G.toDigraph_adj.mpr ⟨e⟩)⟩))).symm⟩
  have hcarv : ∀ b : ContractForcedVertex V v₀ w₀, (G'.toDigraph.toSCC b).carrier = {b} →
      IsEmpty (b ⟶ b) → ∀ z ∈ (G.toDigraph.toSCC b.val).carrier, z = b.val := by
    intro b hc hl z hz; by_cases hzv : z = v₀
    · subst hzv; obtain ⟨hza, haz⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hz)
      have hbw₀ : b.val = w₀ := (congrArg ContractForcedVertex.val (Set.mem_singleton_iff.mp
        (hc ▸ Digraph.SCC.mem_carrier.mpr ((hsc ⟨w₀, hne.symm⟩ b).mpr (Digraph.toSCC_eq_iff.mpr
          ⟨reflTransGen_from_forced G huniq b.ne hza,
            haz.tail (G.toDigraph_adj.mpr hw₀)⟩))))).symm
      rcases ReflTransGen.cases_tail haz with hb_eq | ⟨p, hbp, hpz⟩
      · exact (b.ne hb_eq.symm).elim
      · have hep := G.toDigraph_adj.mp hpz
        have hm := Digraph.SCC.mem_carrier.mpr ((hsc ⟨p, fun hp ↦ hne (huniq z (hp ▸ hep))⟩ b).mpr
          (Digraph.toSCC_eq_iff.mpr ⟨(ReflTransGen.single hpz).trans hza, hbp⟩))
        exact (hl.false (.reroute hbw₀ ((congrArg ContractForcedVertex.val
          (Set.mem_singleton_iff.mp (hc ▸ hm))) ▸ hep.some))).elim
    · exact scc_singleton_val_eq ContractForcedVertex.val hsc (x := ⟨z, hzv⟩) hc
        (Digraph.SCC.mem_carrier.mp hz)
  exact isTransient_iff_of_val ContractForcedVertex.val (fun _ _ ↦ ContractForcedVertex.ext) hsc
    (fun b ↦ (forcedOutMoveEquiv hne b).nonempty_congr)
    (fun _ _ hnl ↦ ⟨fun e ↦ hnl.false (.direct e)⟩) hnlb hcarv a
/-- Canonical outcome bijection between `contractForcedMove G v₀ w₀ hne` and `G`. -/
noncomputable def contractForcedMoveOutcomeEquiv (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) :
    (contractForcedMove G v₀ w₀ hne).Outcome ≃ G.Outcome :=
  outcomeEquivOfMap ContractForcedVertex.val (contractForcedMove_scc_eq_iff G hne hw₀ huniq)
    (contractForcedMove_isTransient_iff G hne hw₀ huniq) (fun ω ↦ by
      by_contra hnone; push Not at hnone; obtain ⟨u₀, hu₀⟩ := ω.1.carrier_nonempty
      have hcar : ω.1.carrier = {v₀} := Set.ext fun z ↦
        ⟨fun hz ↦ Set.mem_singleton_iff.mpr (by_contra fun hn ↦ hnone ⟨z, hn⟩ hz), fun hz ↦
          (Set.mem_singleton_iff.mp hz).symm ▸
            ((by_contra fun hn ↦ hnone ⟨u₀, hn⟩ hu₀ : u₀ = v₀) ▸ hu₀)⟩
      exact ω.2 (isTransientSCC_iff.mpr
        ⟨v₀, hcar, ⟨⟨w₀, hw₀.some⟩⟩, ⟨fun e ↦ hne (huniq v₀ ⟨e⟩)⟩⟩))
theorem contractForcedMoveOutcomeEquiv_val (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀)
    (ω' : (contractForcedMove G v₀ w₀ hne).Outcome)
    {a : ContractForcedVertex V v₀ w₀} (ha : a ∈ ω'.1.carrier) :
    (contractForcedMoveOutcomeEquiv G hne hw₀ huniq ω').1 = G.toDigraph.toSCC a.val :=
  outcomeMap_val_of_scc ContractForcedVertex.val
    (contractForcedMove_scc_eq_iff G hne hw₀ huniq) ω' ha
/-- Contracting a forced move preserves `ConditionC0`. -/
theorem contractForcedMove_conditionC0 (G : GraphicalGame ι V) {v₀ w₀ : V}
    (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀)
    (pref : ι → LinearOrder G.Outcome) (hc0 : G.ConditionC0 pref) :
    (contractForcedMove G v₀ w₀ hne).ConditionC0 (fun i ↦
      transferLinearOrder (contractForcedMoveOutcomeEquiv G hne hw₀ huniq) (pref i)) := by
  let G' := contractForcedMove G v₀ w₀ hne
  have hsc := contractForcedMove_scc_eq_iff G hne hw₀ huniq
  refine conditionC0_of_preserve_val ContractForcedVertex.val
    (contractForcedMoveOutcomeEquiv G hne hw₀ huniq) hsc
    (fun x y hxy ↦ (reflTransGen_contractForcedMove_iff G hne hw₀ huniq x y).mp (.single hxy))
    (fun ω' _ ha ↦ contractForcedMoveOutcomeEquiv_val G hne hw₀ huniq ω' ha) _ pref
    (fun _ _ _ ↦ transferLinearOrder_lt_iff _ _) (fun _ a ha hs' ↦ by
      rw [Digraph.SCC.isSink_iff_forall_adj] at hs' ⊢; intro x hx y hxy
      by_cases hxv : x = v₀
      · subst hxv; obtain rfl := huniq y (G.toDigraph_adj.mp hxy)
        obtain ⟨hva, hav⟩ := Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hx)
        exact Digraph.SCC.mem_carrier.mpr (Digraph.toSCC_eq_iff.mpr
          ⟨reflTransGen_from_forced G huniq a.ne hva, hav.tail hxy⟩)
      · have hxm := (mem_val_scc_iff ContractForcedVertex.val hsc ha (b := ⟨x, hxv⟩)).mp hx
        by_cases hyv : y = v₀
        · subst hyv; have hw_o := (mem_val_scc_iff ContractForcedVertex.val hsc ha
            (b := ⟨w₀, hne.symm⟩)).mpr (hs' ⟨x, hxv⟩ hxm ⟨w₀, hne.symm⟩
              (G'.toDigraph_adj.mpr ⟨.reroute rfl (G.toDigraph_adj.mp hxy).some⟩))
          exact Digraph.SCC.mem_carrier.mpr (Digraph.toSCC_eq_iff.mpr
            ⟨(ReflTransGen.single (G.toDigraph_adj.mpr hw₀)).trans
                (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hw_o)).1,
              (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hx)).2.tail hxy⟩)
        · exact (mem_val_scc_iff ContractForcedVertex.val hsc ha (b := ⟨y, hyv⟩)).mpr
            (hs' ⟨x, hxv⟩ hxm ⟨y, hyv⟩
              (G'.toDigraph_adj.mpr ⟨.direct (G.toDigraph_adj.mp hxy).some⟩))) hc0
/-- Lift a strategy of `contractForcedMove` to `G`. -/
noncomputable def liftStrategyForcedMove (G : GraphicalGame ι V) (v₀ w₀ : V) (hne : v₀ ≠ w₀)
    (hw₀ : Nonempty (v₀ ⟶ w₀)) (i : ι) (x'i : (contractForcedMove G v₀ w₀ hne).Strategy i) :
    G.Strategy i := by classical
  exact fun v ↦ if hv : v.1.1 = v₀ then ⟨w₀, hv ▸ hw₀.some⟩ else
    let a : ContractForcedVertex V v₀ w₀ := ⟨v.1.1, hv⟩
    let p := forcedOutMoveEquiv hne a
      (let m := x'i ⟨⟨a, ⟨(forcedOutMoveEquiv hne a).symm v.1.2.some⟩⟩, v.2⟩; ⟨m.1, m.2⟩)
    ⟨p.1, p.2⟩
/-- Project a strategy of `G` to `contractForcedMove`. -/
noncomputable def projStrategyForcedMove (G : GraphicalGame ι V) (v₀ w₀ : V) (hne : v₀ ≠ w₀)
    (i : ι) (xi : G.Strategy i) : (contractForcedMove G v₀ w₀ hne).Strategy i :=
  fun ⟨⟨a, hne'⟩, hp⟩ ↦ let m := xi ⟨⟨a.val, ⟨forcedOutMoveEquiv hne a hne'.some⟩⟩, hp⟩
    let p := (forcedOutMoveEquiv hne a).symm ⟨m.1, m.2⟩; ⟨p.1, p.2⟩
/-- Lifting a pure Nash equilibrium from `contractForcedMove` yields one for `G`. -/
theorem isNashEquilibriumPref_lift_of_contractForcedMove [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) {v₀ w₀ : V} (hne : v₀ ≠ w₀) (hw₀ : Nonempty (v₀ ⟶ w₀))
    (huniq : ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) (pref : ι → LinearOrder G.Outcome)
    (x' : (contractForcedMove G v₀ w₀ hne).StrategyProfile)
    (hx' : IsNashEquilibriumPref (contractForcedMove G v₀ w₀ hne).normalForm (fun i ↦
      transferLinearOrder (contractForcedMoveOutcomeEquiv G hne hw₀ huniq) (pref i)) x') :
    IsNashEquilibriumPref G.normalForm pref
      (fun i ↦ liftStrategyForcedMove G v₀ w₀ hne hw₀ i (x' i)) := by classical
  let G' := contractForcedMove G v₀ w₀ hne
  refine isNashEquilibriumPref_of_proj_lift (contractForcedMoveOutcomeEquiv G hne hw₀ huniq)
    ContractForcedVertex.val (Fintype.card_le_of_injective _ fun _ _ ↦ ContractForcedVertex.ext)
    (fun ω' _ ha ↦ contractForcedMoveOutcomeEquiv_val G hne hw₀ huniq ω' ha)
    (fun _ _ _ ↦ transferLinearOrder_le_iff _ _) (projStrategyForcedMove G v₀ w₀ hne)
    (liftStrategyForcedMove G v₀ w₀ hne hw₀) (fun _ x'j ↦ funext fun ⟨⟨a, hne'⟩, hp⟩ ↦ by
      dsimp [projStrategyForcedMove, liftStrategyForcedMove]
      rw [dite_eq_right_of_eq_false (eq_false a.ne)]; rcases x'j ⟨⟨a, hne'⟩, hp⟩ with ⟨b, e⟩
      exact congrArg (fun p : Σ c, a ⟶ c ↦ (⟨p.1, p.2⟩ : PSigma _))
        ((forcedOutMoveEquiv hne a).symm_apply_apply ⟨b, e⟩)) (fun y ↦ ?_) hx'
  let y' : G'.StrategyProfile := fun j ↦ projStrategyForcedMove G v₀ w₀ hne j (y j)
  have hstep_v₀ : G.step y v₀ = w₀ := by
    have hne₀ : Nonempty (Σ w : V, v₀ ⟶ w) := ⟨⟨w₀, hw₀.some⟩⟩; rw [G.step_of_nonempty y hne₀]
    exact huniq _ ⟨(y (G.playerOf ⟨v₀, hne₀⟩) ⟨⟨v₀, hne₀⟩, rfl⟩).2⟩
  have hstep_rel : ∀ a : ContractForcedVertex V v₀ w₀,
      (G'.step y' a).val = if G.step y a.val = v₀ then w₀ else G.step y a.val := fun a ↦ by
    by_cases hne' : Nonempty (Σ b : ContractForcedVertex V v₀ w₀, a ⟶ b)
    · rw [G'.step_of_nonempty _ hne', G.step_of_nonempty _ ⟨forcedOutMoveEquiv hne a hne'.some⟩]
      dsimp [y', projStrategyForcedMove, G', contractForcedMove, forcedOutMoveEquiv]
      split_ifs <;> rfl
    · have hemp' := not_nonempty_iff.mp hne'
      rw [G'.step_of_isEmpty _ hemp', G.step_of_isEmpty _
        ((forcedOutMoveEquiv hne a).isEmpty_congr.mp hemp'), ite_eq_right_iff.mpr fun h ↦
        (a.ne h).elim]
  have htraj : ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ (G'.play y' k).val = G.play y t := fun k ↦ by
    induction k with
    | zero =>
      rw [G'.play_zero]; dsimp [G', contractForcedMove]; by_cases hi : G.init = v₀
      · exact ⟨1, Nat.zero_le _, by
          rw [dite_eq_left_of_eq_true (eq_true hi), G.play_succ, G.play_zero, hi, hstep_v₀]⟩
      · exact ⟨0, le_rfl, by rw [dite_eq_right_of_eq_false (eq_false hi), G.play_zero]⟩
    | succ k ih =>
      obtain ⟨t, _, ht_eq⟩ := ih; rw [G'.play_succ, hstep_rel, ht_eq]
      by_cases hs : G.step y (G.play y t) = v₀
      · exact ⟨t + 2, by omega, by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, G.play_succ, G.play_succ, hs, hstep_v₀]⟩
      · exact ⟨t + 1, by omega, by rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, G.play_succ]⟩
  exact htraj (Fintype.card V)
/-- Contracting a forced move `(v₀, w₀)` strictly decreases `playOnceMeasure`. -/
theorem playOnceMeasure_contractForcedMove_lt [Fintype V] (G : GraphicalGame ι V)
    {v₀ w₀ : V} (hne : v₀ ≠ w₀) (_hw₀ : Nonempty (v₀ ⟶ w₀)) :
    playOnceMeasure (contractForcedMove G v₀ w₀ hne) < playOnceMeasure G := by classical
  let G' := contractForcedMove G v₀ w₀ hne
  have hbw : ∀ {a b : ContractForcedVertex V v₀ w₀}, G'.toDigraph.Adj a b →
      ¬ G.toDigraph.Adj a.val b.val → b.val = w₀ := fun hab hn ↦ by
    rcases (G'.toDigraph_adj.mp hab).some with ⟨e⟩ | ⟨hb, _⟩
    · exact (hn (G.toDigraph_adj.mpr ⟨e⟩)).elim
    · exact hb
  let f : {p : ContractForcedVertex V v₀ w₀ × ContractForcedVertex V v₀ w₀ //
        G'.toDigraph.Adj p.1 p.2} → {q : V × V // G.toDigraph.Adj q.1 q.2} :=
    fun ⟨⟨a, b⟩, hab⟩ ↦ if h : G.toDigraph.Adj a.val b.val then ⟨(a.val, b.val), h⟩
      else ⟨(a.val, v₀), match (G'.toDigraph_adj.mp hab).some with
        | .direct e => False.elim (h (G.toDigraph_adj.mpr ⟨e⟩))
        | .reroute _ e => G.toDigraph_adj.mpr ⟨e⟩⟩
  have hinj : Injective f := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq; dsimp [f] at heq; split_ifs at heq with hg₁ hg₂ hg₂
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
      exact Subtype.ext (Prod.ext (ContractForcedVertex.ext ha) (ContractForcedVertex.ext hb))
    · exact (b₁.ne (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).2).elim
    · exact (b₂.ne (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).2.symm).elim
    · obtain ⟨ha, _⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq); exact Subtype.ext (Prod.ext
        (ContractForcedVertex.ext ha) (ContractForcedVertex.ext ((hbw h₁ hg₁).trans
          (hbw h₂ hg₂).symm)))
  exact playOnceMeasure_lt_of_inj G' G ContractForcedVertex.val
    (fun _ _ ↦ ContractForcedVertex.ext) (contractForcedMove_mem_terminals_iff G v₀ w₀ hne) f
    hinj (Or.inl (Fintype.card_lt_of_injective_of_notMem ContractForcedVertex.val
      (fun _ _ ↦ ContractForcedVertex.ext) (b := v₀) (fun ⟨a, ha⟩ ↦ a.ne ha)))
end PreTerminalReductions
end Papers.arxiv_2406_14587
