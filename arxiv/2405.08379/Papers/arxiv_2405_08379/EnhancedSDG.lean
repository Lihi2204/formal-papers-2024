module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.ColoredGraphSDG
public import Papers.arxiv_2405_08379.DiskPackingExamples
public import Papers.arxiv_2405_08379.GluedSDG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enhanced Symmetry Detection Graphs and Algebraic Gadgets

Formalizes the basic-versus-enhanced symmetry detection comparison on the shifted four-variable
linear program and all four enhanced symmetry detection graph (SDG) constructions from Christopher
Hojny, *"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`) under
standard Lean axioms:
- **Section 4.1 (`\label{sec:basicdetection}`, lines 1666–1683), Equation (4), Figure 5**:
  `fig5BasicSDG`,
  `fig5BasicSDG_inducedSignedPerm_iff`, `fig5BasicSDG_not_induces_sdgSym2_sdgSym3`.
- **Section 4.2 (`\label{sec:enhanceddetection}`, lines 1684–1720), Figure 6**: `sumExprSDG`,
  `sumExprSDG_areSignedConstraintCompatible`,
  `sumExprSDG_isSDGCore`, `sumExprSDG_exists_aut_of_coeff_eq`, `sdgExampleEnhancedSDG`,
  `sdgExampleEnhancedSDG_valNode_color`, `sdgExampleEnhancedSDG_inducedSignedPerm_iff`.
- **Section 4.2 (`\label{sec:enhanceddetection}`, lines 1820–1882), Figure 6**: `sqDiffSDG`,
  `sqDiffSDG_isSDGCore`,
  `sqDiffSwapAut`, `sqDiffReflAut`, `bilinearProdSDG`, `bilinearProdSDG_isSDGCore`,
  `bilinearSwapAut`, `bilinearReflAut`.
- **Section 4.2 (`\label{sec:enhanceddetection}`, lines 1884–1901)**: `evenFuncSDG`,
  `evenFuncSDG_isSDGCore`, `evenFuncReflAut`, `evenFuncSDG_induces_singleNeg`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

/-- Node color palette for enhanced symmetry detection graphs and algebraic gadgets. -/
inductive EnhNodeColor (OpId : Type*) where
  /-- Color of a distinguished signed-variable node encoding its relative `VarType`. -/
  | varType (vt : VarType) : EnhNodeColor OpId
  /-- Unique color of the constraint anchor node. -/ | anchor : EnhNodeColor OpId
  /-- Color of a numerical constant value node. -/ | val (c : ℝ) : EnhNodeColor OpId
  /-- Color of an addition (`+`) operator node. -/ | sumOp : EnhNodeColor OpId
  /-- Color of a squared-difference operator node with offset `c₀`. -/ | sqDiffOp (c₀ : ℝ)
  /-- Color of a bilinear-product operator node with offset `c₀`. -/ | bilinearOp (c₀ : ℝ)
  /-- Color of a univariate even-function operator node labeled by `opId`. -/ | evenOp (opId : OpId)

/-- Edge color palette for enhanced symmetry detection graphs and algebraic gadgets. -/
inductive EnhEdgeColor where
  /-- Edge connecting a reflected pair `{v_i, v_{-i}}` of variable nodes. -/ | reflPair
  /-- Unweighted structural edge (anchor-to-root, operator-to-value, or gadget edge). -/ | uncolored
  /-- Weighted edge carrying real coefficient `w : ℝ`. -/ | weight (w : ℝ)

/-- Canonical variable-type node color constructor `EnhNodeColor.varType`. -/
def enhVarColor {OpId : Type*} (vt : VarType) : EnhNodeColor OpId := .varType vt
/-- `enhVarColor` is injective. -/
theorem enhVarColor_injective {OpId : Type*} : Function.Injective (enhVarColor (OpId := OpId)) :=
  fun _ _ h ↦ by cases h; rfl

section GadgetFramework
variable {n m : ℕ} {A OpId : Type*}

private lemma toSignedEquiv_neg_iff (γ : SignedPerm n) (p q : SignedIdx n) :
    toSignedEquiv γ q = SignedIdx.neg (toSignedEquiv γ p) ↔ q = SignedIdx.neg p := by
  rcases p with ⟨_, _⟩; rw [signedIdx_neg_def, ← toSignedEquiv_neg, ← signedIdx_neg_def]
  exact (toSignedEquiv γ).injective.eq_iff

private lemma iso_maps_unique_color {V₁ V₂ NC EC : Type*} {G₁ : ColoredGraph V₁ NC EC}
    {G₂ : ColoredGraph V₂ NC EC} (ψ : ColoredGraphIso G₁ G₂) {v₁ : V₁} {v₂ : V₂} {c : NC}
    (hc₁ : G₁.nodeColor v₁ = c) (huniq₂ : ∀ w : V₂, G₂.nodeColor w = c → w = v₂) :
    ψ.toEquiv v₁ = v₂ := huniq₂ (ψ.toEquiv v₁) ((ψ.map_nodeColor v₁).trans hc₁)

/-- Constructs an enhanced symmetry detection graph on `SignedIdx n ⊕ A` from variable-to-auxiliary
incidences `varAdj`, symmetric irreflexive auxiliary incidences `auxAdj`, auxiliary node colors
`auxColor`, and variable-to-auxiliary edge colors `varEdge`. -/
noncomputable def mkGadgetSDG (P : MINLP n m) (varAdj : SignedIdx n → A → Prop)
    (auxAdj : A → A → Prop) (hSymm : ∀ a b, auxAdj a b → auxAdj b a) (hIrrefl : ∀ a, ¬auxAdj a a)
    (auxColor : A → EnhNodeColor OpId) (varEdge : SignedIdx n → A → EnhEdgeColor) :
    ColoredGraph (SignedIdx n ⊕ A) (EnhNodeColor OpId) EnhEdgeColor where
  graph :=
    { Adj | .inl p, .inl q => q = SignedIdx.neg p | .inl p, .inr a => varAdj p a
          | .inr a, .inl p => varAdj p a | .inr a, .inr b => auxAdj a b
      symm := ⟨fun u v h ↦ by
        rcases u with _ | a <;> rcases v with _ | b
        · dsimp only at h ⊢; rw [h, signedIdx_neg_neg]
        exacts [h, h, hSymm a b h]⟩
      loopless := ⟨fun u h ↦ by
        rcases u with ⟨b, _⟩ | a
        · have hb := congrArg Prod.fst h; cases b <;> simp [signedIdx_neg_fst] at hb
        · exact hIrrefl a h⟩ }
  nodeColor | .inl p => .varType (P.varType p) | .inr a => auxColor a
  edgeColor := Sym2.lift ⟨fun
    | .inl _, .inl _ => .reflPair | .inl p, .inr a => varEdge p a
    | .inr a, .inl p => varEdge p a | .inr _, .inr _ => .uncolored,
    fun u v ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> rfl⟩

/-- Assembles a color-preserving automorphism of `mkGadgetSDG` from `γ : SignedPerm n` and
`e : Equiv.Perm A`. -/
noncomputable def mkGadgetAut {P : MINLP n m} {varAdj : SignedIdx n → A → Prop}
    {auxAdj : A → A → Prop} {hSymm : ∀ a b, auxAdj a b → auxAdj b a} {hIrrefl : ∀ a, ¬auxAdj a a}
    {auxColor : A → EnhNodeColor OpId} {varEdge : SignedIdx n → A → EnhEdgeColor}
    (γ : SignedPerm n) (e : Equiv.Perm A)
    (hvt : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p)
    (hcol : ∀ a, auxColor (e a) = auxColor a)
    (hvadj : ∀ p a, varAdj (toSignedEquiv γ p) (e a) ↔ varAdj p a)
    (haadj : ∀ a b, auxAdj (e a) (e b) ↔ auxAdj a b)
    (hvedge : ∀ p a, varAdj p a → varEdge (toSignedEquiv γ p) (e a) = varEdge p a) :
    ColoredGraphAut (mkGadgetSDG P varAdj auxAdj hSymm hIrrefl auxColor varEdge) where
  toEquiv := (toSignedEquiv γ).sumCongr e
  map_adj_iff {u v} := by
    rcases u with p | a <;> rcases v with q | b
    exacts [toSignedEquiv_neg_iff γ p q, hvadj p b, hvadj q a, haadj a b]
  map_nodeColor | .inl p => congrArg EnhNodeColor.varType (hvt p) | .inr a => hcol a
  map_edgeColor {u v} hadj := by
    rcases u with p | a <;> rcases v with q | b; exacts [rfl, hvedge p b hadj, hvedge q a hadj, rfl]

private lemma mkGadget_isVarColorCompatible (P : MINLP n m) {varAdj : SignedIdx n → A → Prop}
    {auxAdj : A → A → Prop} {hSymm : ∀ a b, auxAdj a b → auxAdj b a} {hIrrefl : ∀ a, ¬auxAdj a a}
    {auxColor : A → EnhNodeColor OpId} {varEdge : SignedIdx n → A → EnhEdgeColor}
    (haux : ∀ a vt, auxColor a ≠ .varType vt) :
    IsVarColorCompatible P (mkGadgetSDG P varAdj auxAdj hSymm hIrrefl auxColor varEdge)
      Sum.inl enhVarColor :=
  ⟨enhVarColor_injective, fun _ ↦ rfl, fun v hv vt ↦ by
    rcases v with p | a; exacts [absurd ⟨p, rfl⟩ hv, haux a vt]⟩

private lemma isSDGCore_single_of_eq {NC EC : Type*} {P : MINLP n 1}
    {G : ColoredGraph (SignedIdx n ⊕ A) NC EC} {vc : VarType → NC} {rc : EC}
    (hVar : IsVarColorCompatible P G Sum.inl vc) (hRefl : HasOnlyReflectedVarEdges G Sum.inl rc)
    (hInt : P.IntegralBoundsOnIntVars)
    (heq : ∀ (φ : ColoredGraphAut G) (γ : SignedPerm n),
      (∀ p, φ (.inl p) = .inl (toSignedEquiv γ p)) →
      ∀ x, P.g 0 (reflAction P.center γ x) = P.g 0 x) : IsSDGCore P G Sum.inl :=
  isSDGCore_of_varColorCompatible Sum.inl_injective hVar hRefl hInt fun φ γ hγ x ↦
    ⟨fun h k ↦ by rw [Subsingleton.elim k 0, ← heq φ γ hγ x]; exact h 0,
     fun h k ↦ by rw [Subsingleton.elim k 0, heq φ γ hγ x]; exact h 0⟩

private lemma inr_notMem (a : A) : (Sum.inr a : SignedIdx n ⊕ A) ∉ Set.range Sum.inl := by
  rintro ⟨_, ⟨⟩⟩

private lemma isAnchored_of_star {NC EC : Type*} (G : ColoredGraph (SignedIdx n ⊕ A) NC EC)
    (anc op : A) (hao : G.graph.Adj (.inr anc) (.inr op))
    (hop : ∀ a : A, a ≠ anc → a ≠ op → G.graph.Adj (.inr op) (.inr a)) :
    IsAnchored G Sum.inl (.inr anc) :=
  ⟨inr_notMem anc, fun v hv ↦ by
    rcases v with p | a
    · exact absurd ⟨p, rfl⟩ hv
    · by_cases ha : a = anc
      · subst ha; exact ⟨.nil, fun _ hu ↦ List.mem_singleton.mp hu ▸ inr_notMem a⟩
      · by_cases ho : a = op
        · subst ho; exact ⟨.cons hao .nil, fun _ hu ↦ (List.mem_cons.mp hu).elim
            (fun h ↦ h ▸ inr_notMem anc) fun h ↦ List.mem_singleton.mp h ▸ inr_notMem a⟩
        · exact ⟨.cons hao (.cons (hop a ha ho) .nil), fun _ hu ↦ (List.mem_cons.mp hu).elim
            (fun h ↦ h ▸ inr_notMem anc) fun h ↦ (List.mem_cons.mp h).elim
              (fun h' ↦ h' ▸ inr_notMem op) fun h' ↦ List.mem_singleton.mp h' ▸ inr_notMem a⟩⟩

private lemma walk1_int {G : SimpleGraph (SignedIdx n ⊕ A)} {a : A} {v : SignedIdx n ⊕ A}
    (h : G.Adj (.inr a) v) :
    ∃ w : G.Walk (.inr a) v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range Sum.inl :=
  ⟨.cons h .nil, fun _ hu ↦ nomatch hu⟩
private lemma walk2_int {G : SimpleGraph (SignedIdx n ⊕ A)} {a m : A} {v : SignedIdx n ⊕ A}
    (h₁ : G.Adj (.inr a) (.inr m)) (h₂ : G.Adj (.inr m) v) :
    ∃ w : G.Walk (.inr a) v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range Sum.inl :=
  ⟨.cons h₁ (.cons h₂ .nil), fun _ hu ↦ List.mem_singleton.mp hu ▸ inr_notMem m⟩
private lemma walk3_int {G : SimpleGraph (SignedIdx n ⊕ A)} {a m₁ m₂ : A} {v : SignedIdx n ⊕ A}
    (h₁ : G.Adj (.inr a) (.inr m₁)) (h₂ : G.Adj (.inr m₁) (.inr m₂)) (h₃ : G.Adj (.inr m₂) v) :
    ∃ w : G.Walk (.inr a) v, ∀ u ∈ w.support.tail.dropLast, u ∉ Set.range Sum.inl :=
  ⟨.cons h₁ (.cons h₂ (.cons h₃ .nil)), fun _ hu ↦ (List.mem_cons.mp hu).elim
    (fun h ↦ h ▸ inr_notMem m₁) fun h ↦ List.mem_singleton.mp h ▸ inr_notMem m₂⟩
end GadgetFramework

/-! ## Aggregated Linear-Sum Symmetry Detection Graphs (Section 4.2, Figure 6a) -/

/-- Auxiliary non-distinguished vertices of an aggregated linear-sum SDG. -/
inductive SumExprAux where
  /-- Constraint anchor vertex. -/ | anchor
  /-- Addition (`+`) root operator vertex. -/ | root
  /-- Aggregated shifted-constant value leaf `c₀ + ∑ i, α_i * ξ_i`. -/ | valNode
  deriving DecidableEq

/-- Vertex type of `sumExprSDG` on `n` variables. -/
abbrev SumExprVertex (n : ℕ) := SignedIdx n ⊕ SumExprAux
/-- Distinguished signed-variable node embedding into `SumExprVertex n`. -/
abbrev sumExprDistNode {n : ℕ} : SignedIdx n → SumExprVertex n := Sum.inl
/-- Constraint anchor vertex of `SumExprVertex n`. -/
abbrev sumExprAnchor {n : ℕ} : SumExprVertex n := .inr .anchor

section SumExpressions
variable {n m : ℕ}

/-- Aggregated linear-sum symmetry detection graph for `c₀ + ∑ i, α i * x i ≤ 0` rewritten around
`P.center` as `(c₀ + ∑ i, α i * P.center i) + ∑ i, α i * (x i - P.center i) ≤ 0`. -/
noncomputable def sumExprSDG (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) :
    ColoredGraph (SumExprVertex n) (EnhNodeColor Unit) EnhEdgeColor :=
  mkGadgetSDG P (fun (_, i) a ↦ a = .root ∧ α i ≠ 0)
    (fun a b ↦ xor (a == .root) (b == .root) = true)
    (fun a b h ↦ by cases a <;> cases b <;> exact h) (fun a h ↦ by cases a <;> cases h)
    (fun | .anchor => .anchor | .root => .sumOp | .valNode => .val (c₀ + ∑ i, α i * P.center i))
    (fun (b, i) _ ↦ .weight (if b then -α i else α i))

/-- The value leaf of `sumExprSDG P c₀ α` receives color `c₀ + ∑ i, α i * P.center i`. -/
@[simp, grind =] theorem sumExprSDG_valNode_color (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) :
    (sumExprSDG P c₀ α).nodeColor (.inr .valNode) = .val (c₀ + ∑ i, α i * P.center i) := rfl
/-- `sumExprSDG` is variable-color compatible with `P` and `enhVarColor`. -/
theorem sumExprSDG_isVarColorCompatible (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) :
    IsVarColorCompatible P (sumExprSDG P c₀ α) sumExprDistNode enhVarColor :=
  mkGadget_isVarColorCompatible P fun a _ h ↦ by cases a <;> cases h
/-- `sumExprSDG` has only reflected variable-to-variable edges `{v_i, v_{-i}}`. -/
theorem sumExprSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) :
    HasOnlyReflectedVarEdges (sumExprSDG P c₀ α) sumExprDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
/-- `sumExprSDG` is anchored at `sumExprAnchor` on non-distinguished vertices. -/
theorem sumExprSDG_isAnchored (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) :
    IsAnchored (sumExprSDG P c₀ α) sumExprDistNode sumExprAnchor :=
  isAnchored_of_star (sumExprSDG P c₀ α) .anchor .root rfl
    fun a _ _ ↦ by cases a <;> first | contradiction | rfl
/-- When all `α i` are nonzero, `sumExprSDG` is strongly anchored at `sumExprAnchor`. -/
theorem sumExprSDG_isStronglyAnchored (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, α i ≠ 0) : IsStronglyAnchored (sumExprSDG P c₀ α) sumExprDistNode sumExprAnchor :=
  ⟨inr_notMem SumExprAux.anchor, fun v hv ↦ by
    rcases v with ⟨_, i⟩ | (_ | _ | _)
    exacts [walk2_int (G := (sumExprSDG P c₀ α).graph) (m := .root) rfl ⟨rfl, hα i⟩, absurd rfl hv,
      walk1_int (G := (sumExprSDG P c₀ α).graph) rfl,
      walk2_int (G := (sumExprSDG P c₀ α).graph) (m := .root) rfl rfl]⟩

private lemma sumExprSDG_eval_eq_of_iso (P : MINLP n m) {c₁ c₂ : ℝ} {α₁ α₂ : Fin n → ℝ}
    (ψ : ColoredGraphIso (sumExprSDG P c₁ α₁) (sumExprSDG P c₂ α₂)) {γ : SignedPerm n}
    (hψ : ∀ p, ψ (sumExprDistNode p) = sumExprDistNode (toSignedEquiv γ p)) (x : Fin n → ℝ) :
    c₂ + (∑ j, α₂ j * reflAction P.center γ x j) = c₁ + ∑ i, α₁ i * x i := by
  have hroot : ψ.toEquiv (.inr .root) = .inr .root :=
    iso_maps_unique_color ψ rfl fun w hw ↦ by rcases w with _ | (_ | _ | _) <;> cases hw; rfl
  have hval : ψ.toEquiv (.inr .valNode) = .inr .valNode := by
    have hcol := ψ.map_nodeColor (.inr .valNode)
    rcases h : ψ.toEquiv (.inr .valNode) with _ | (_ | _ | _) <;> [skip; skip; skip; rfl] <;>
      (rw [h] at hcol; cases hcol)
  have hconst : c₂ + (∑ j, α₂ j * P.center j) = c₁ + ∑ i, α₁ i * P.center i :=
    EnhNodeColor.val.inj (hval ▸ ψ.map_nodeColor (.inr .valNode))
  have hcoeff (i : Fin n) : α₂ (γ.perm i) * (if γ.sign i then (-1 : ℝ) else 1) = α₁ i := by
    have hp : ψ.toEquiv (.inl (false, i)) = .inl (γ.sign i, γ.perm i) := by
      simpa [toSignedEquiv_apply] using hψ (false, i)
    have h := ψ.map_adj_iff (u := .inr .root) (v := .inl (false, i)); rw [hroot, hp] at h
    by_cases h0 : α₁ i = 0
    · simp [h0, show α₂ (γ.perm i) = 0 from not_not.mp fun h₂ ↦ (h.mp ⟨rfl, h₂⟩).2 h0]
    · have hedge := ψ.map_edgeColor (show (sumExprSDG P c₁ α₁).graph.Adj (.inr .root)
        (.inl (false, i)) from ⟨rfl, h0⟩)
      rw [hroot, hp] at hedge; have hw := EnhEdgeColor.weight.inj hedge
      cases hs : γ.sign i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;> linarith
  have hshift (c₀ : ℝ) (α : Fin n → ℝ) (z : Fin n → ℝ) :
      c₀ + (∑ k, α k * z k) = (c₀ + ∑ k, α k * P.center k) + ∑ k, α k * (z k - P.center k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hshift c₂ α₂, hshift c₁ α₁, hconst,
    ← Equiv.sum_comp γ.perm (fun j ↦ α₂ j * (reflAction P.center γ x j - P.center j))]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [reflAction_apply_perm, ← hcoeff i]; ring

/-- A family of `sumExprSDG` graphs for linear constraints `P.g k x = c₀ k + ∑ i, α k i * x i`
satisfies `AreSignedConstraintCompatible`. -/
theorem sumExprSDG_areSignedConstraintCompatible (P : MINLP n m) (c₀ : Fin m → ℝ)
    (α : Fin m → Fin n → ℝ)
    (hg : ∀ (k : Fin m) (x : Fin n → ℝ), P.g k x = c₀ k + ∑ i, α k i * x i) :
    AreSignedConstraintCompatible P (fun k ↦ sumExprSDG P (c₀ k) (α k)) (fun _ ↦ sumExprDistNode) :=
  areSignedConstraintCompatible_of_eq fun k₁ k₂ ψ γ hψ x ↦ by
    rw [hg k₂, hg k₁]; exact sumExprSDG_eval_eq_of_iso P ψ hψ x

/-- Under `P.IntegralBoundsOnIntVars`, `sumExprSDG P c₀ α` is an SDG (`IsSDGCore`) for
`P : MINLP n 1` with `P.g 0 x = c₀ + ∑ i, α i * x i`. -/
theorem sumExprSDG_isSDGCore {P : MINLP n 1} (c₀ : ℝ) (α : Fin n → ℝ)
    (hInt : P.IntegralBoundsOnIntVars) (hg : ∀ x, P.g 0 x = c₀ + ∑ i, α i * x i) :
    IsSDGCore P (sumExprSDG P c₀ α) sumExprDistNode :=
  isSDGCore_single_of_eq (sumExprSDG_isVarColorCompatible P c₀ α)
    (sumExprSDG_hasOnlyReflectedVarEdges P c₀ α) hInt fun φ γ hγ x ↦ by
      rw [hg, hg]; exact sumExprSDG_eval_eq_of_iso P φ hγ x

/-- Color-preserving automorphism of `sumExprSDG P c₀ α` induced by `γ` preserving `P.varType`
and signed linear coefficients `α`. -/
noncomputable def sumExprAutOfCoeffEq (P : MINLP n m) (c₀ : ℝ) (α : Fin n → ℝ) (γ : SignedPerm n)
    (hvt : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p)
    (hα : ∀ i, α (γ.perm i) * (if γ.sign i then (-1 : ℝ) else 1) = α i) :
    ColoredGraphAut (sumExprSDG P c₀ α) :=
  mkGadgetAut γ (Equiv.refl SumExprAux) hvt (fun _ ↦ rfl)
    (fun (b, i) a ↦ by
      change (a = .root ∧ α (toSignedEquiv γ (b, i)).2 ≠ 0) ↔ a = .root ∧ α i ≠ 0
      rw [toSignedEquiv_apply]; refine and_congr_right fun _ ↦ ⟨fun h h0 ↦ h ?_, fun h h0 ↦ h ?_⟩
      · have hi := hα i; rw [h0] at hi
        cases hs : γ.sign i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi <;> linarith
      · have hi := (hα i).symm; rw [h0, zero_mul] at hi; exact hi)
    (fun _ _ ↦ Iff.rfl)
    (fun (b, i) _ _ ↦ by
      change EnhEdgeColor.weight (if (toSignedEquiv γ (b, i)).1 then
        -α (toSignedEquiv γ (b, i)).2 else α (toSignedEquiv γ (b, i)).2) = _
      rw [toSignedEquiv_apply]; congr 1
      have hi := hα i; cases b <;> cases hs : γ.sign i <;> simp [hs] at hi ⊢ <;> linarith)

/-- Completeness of `sumExprSDG`: every `γ` preserving `P.varType` and signed coefficients `α` is
induced by a color-preserving automorphism of `sumExprSDG P c₀ α`. -/
theorem sumExprSDG_exists_aut_of_coeff_eq {P : MINLP n 1} {c₀ : ℝ} {α : Fin n → ℝ}
    (hSDG : IsSDGCore P (sumExprSDG P c₀ α) sumExprDistNode) {γ : SignedPerm n}
    (hvt : ∀ p, P.varType (toSignedEquiv γ p) = P.varType p)
    (hα : ∀ i, α (γ.perm i) * (if γ.sign i then (-1 : ℝ) else 1) = α i) :
    ∃ φ : ColoredGraphAut (sumExprSDG P c₀ α), hSDG.inducedSignedPerm φ = γ :=
  ⟨sumExprAutOfCoeffEq P c₀ α γ hvt hα,
    (hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm⟩
end SumExpressions

/-! ## Basic versus Enhanced SDG Comparison on Equation (4) (Section 4.1 Figure 5a & Figure 6a) -/

/-- Auxiliary non-distinguished vertices of the un-aggregated basic SDG `fig5BasicSDG`. -/
inductive Fig5Aux where
  /-- Constraint anchor vertex. -/ | anchor
  /-- Top-level `+` operator vertex. -/ | root
  /-- Sub-expression `+` vertex for `x_3 - 2 + 2`. -/ | p3
  /-- Sub-expression `+` vertex for `-x_4 - 1 + 1`. -/ | p4
  /-- Shifted-constant value leaf `2` attached to `p3`. -/ | val3
  /-- Shifted-constant value leaf `1` attached to `p4`. -/ | val4
  deriving DecidableEq

/-- Vertex type of `fig5BasicSDG`. -/
abbrev Fig5Vertex := SignedIdx 4 ⊕ Fig5Aux
/-- Distinguished signed-variable node embedding into `Fig5Vertex`. -/
abbrev fig5DistNode : SignedIdx 4 → Fig5Vertex := Sum.inl
/-- Constraint anchor vertex of `Fig5Vertex`. -/
abbrev fig5Anchor : Fig5Vertex := .inr .anchor
/-- Parent operator vertex of variable `i : Fin 4` in `fig5BasicSDG`. -/
def fig5VarParent : Fin 4 → Fig5Aux := ![.root, .root, .p3, .p4]
/-- Linear coefficient of variable `i : Fin 4` in `sdgExampleMINLP`. -/
def fig5Coeff : Fin 4 → ℝ := ![4, -4, 1, -1]
/-- Directed parent-child edge test on `Fig5Aux` for `fig5BasicSDG`. -/
def fig5DirEdge (x y : Fig5Aux) : Bool :=
  (x == .anchor && y == .root) || (x == .root && (y == .p3 || y == .p4)) ||
    (x == .p3 && y == .val3) || (x == .p4 && y == .val4)

/-- Un-aggregated basic symmetry detection graph for `sdgExampleMINLP`, attaching separate
shifted-constant subtrees `p3` (value leaf `2`) and `p4` (value leaf `1`) to `x_{±3}, x_{±4}`. -/
noncomputable def fig5BasicSDG : ColoredGraph Fig5Vertex (EnhNodeColor Unit) EnhEdgeColor :=
  mkGadgetSDG sdgExampleMINLP (fun (_, i) u ↦ u = fig5VarParent i)
    (fun a b ↦ (fig5DirEdge a b || fig5DirEdge b a) = true)
    (fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl) (fun a h ↦ by cases a <;> cases h)
    (fun | .anchor => .anchor | .root | .p3 | .p4 => .sumOp | .val3 => .val 2 | .val4 => .val 1)
    (fun (b, i) _ ↦ .weight (if b then -fig5Coeff i else fig5Coeff i))

private lemma sdgExampleMINLP_varType_const (p : SignedIdx 4) :
    sdgExampleMINLP.varType p = ⟨((-1 : ℝ) : WithBot ℝ), ((1 : ℝ) : WithTop ℝ), 0, False⟩ := by
  have hc (i : Fin 4) : sdgExampleMINLP.c i = 0 := rfl
  have hlo : sdgExampleMINLP.lower = ![((-1 : ℝ) : WithBot ℝ), (-1 : ℝ), (1 : ℝ), (-2 : ℝ)] := rfl
  have hhi : sdgExampleMINLP.upper = ![((1 : ℝ) : WithTop ℝ), (1 : ℝ), (3 : ℝ), (0 : ℝ)] := rfl
  have hint : sdgExampleMINLP.intVars = ∅ := rfl
  revert p; simp only [Prod.forall, Bool.forall_bool, Fin.forall_fin_succ, IsEmpty.forall_iff,
    MINLP.varType_false, MINLP.varType_true, sdgExampleMINLP_center, hc, hlo, hhi, hint,
    Matrix.cons_val_zero, Matrix.cons_val_succ, subBot_coe, subTop_coe, reflUpperToBot_coe,
    reflLowerToTop_coe, Set.mem_empty_iff_false, VarType.mk.injEq, WithBot.coe_inj, WithTop.coe_inj]
  norm_num

/-- `fig5BasicSDG` is strongly anchored at `fig5Anchor`. -/
theorem fig5BasicSDG_isStronglyAnchored :
    IsStronglyAnchored fig5BasicSDG fig5DistNode fig5Anchor :=
  let w2 {v : Fig5Vertex} (h2 : fig5BasicSDG.graph.Adj (.inr .root) v) :=
    walk2_int (G := fig5BasicSDG.graph) (a := .anchor) (m := .root) rfl h2
  let w3 {v : Fig5Vertex} (m : Fig5Aux) (h2 : fig5BasicSDG.graph.Adj (.inr .root) (.inr m))
      (h3 : fig5BasicSDG.graph.Adj (.inr m) v) :=
    walk3_int (G := fig5BasicSDG.graph) (a := .anchor) (m₁ := .root) (m₂ := m) rfl h2 h3
  ⟨inr_notMem Fig5Aux.anchor, fun v hv ↦ by
    rcases v with ⟨_, i⟩ | (_ | _ | _ | _ | _ | _)
    · fin_cases i; exacts [w2 rfl, w2 rfl, w3 .p3 rfl rfl, w3 .p4 rfl rfl]
    exacts [absurd rfl hv, walk1_int (G := fig5BasicSDG.graph) rfl, w2 rfl, w2 rfl,
      w3 .p3 rfl rfl, w3 .p4 rfl rfl]⟩

/-- `fig5BasicSDG` is anchored at `fig5Anchor`. -/
theorem fig5BasicSDG_isAnchored : IsAnchored fig5BasicSDG fig5DistNode fig5Anchor :=
  fig5BasicSDG_isStronglyAnchored.isAnchored

private lemma fig5_aut_action_cases (φ : ColoredGraphAut fig5BasicSDG) :
    (∀ p, φ (fig5DistNode p) = fig5DistNode (toSignedEquiv 1 p)) ∨
      (∀ p, φ (fig5DistNode p) = fig5DistNode (toSignedEquiv sdgSym1 p)) := by
  have hVar : IsVarColorCompatible sdgExampleMINLP fig5BasicSDG fig5DistNode enhVarColor :=
    mkGadget_isVarColorCompatible sdgExampleMINLP fun a _ h ↦ by cases a <;> cases h
  have hanch : φ.toEquiv (.inr .anchor) = .inr .anchor := iso_maps_unique_color φ rfl fun w hw ↦ by
    rcases w with _ | (_ | _ | _ | _ | _ | _) <;> cases hw; rfl
  have hval3 : φ.toEquiv (.inr .val3) = .inr .val3 := iso_maps_unique_color φ rfl fun w hw ↦ by
    rcases w with _ | (_ | _ | _ | _ | _ | _) <;> simp [fig5BasicSDG, mkGadgetSDG] at hw ⊢
  have hval4 : φ.toEquiv (.inr .val4) = .inr .val4 := iso_maps_unique_color φ rfl fun w hw ↦ by
    rcases w with _ | (_ | _ | _ | _ | _ | _) <;> simp [fig5BasicSDG, mkGadgetSDG] at hw ⊢
  have hleaf {leaf par : Fig5Aux} (hl : φ.toEquiv (.inr leaf) = .inr leaf)
      (hp : ∀ j, leaf ≠ fig5VarParent j)
      (he : ∀ b, (fig5DirEdge leaf b || fig5DirEdge b leaf) = true ↔ b = par) :
      φ.toEquiv (.inr par) = .inr par := by
    have hadj := φ.map_adj_iff (u := .inr leaf) (v := .inr par) |>.mpr ((he par).mpr rfl)
    rw [hl] at hadj; rcases h : φ.toEquiv (.inr par) with ⟨_, j⟩ | b <;> rw [h] at hadj
    exacts [absurd hadj (hp j), congrArg Sum.inr ((he b).mp hadj)]
  have hroot := hleaf hanch (by decide) (par := .root) fun b ↦ by cases b <;> decide
  have hp3 := hleaf hval3 (by decide) (par := .p3) fun b ↦ by cases b <;> decide
  have hp4 := hleaf hval4 (by decide) (par := .p4) fun b ↦ by cases b <;> decide
  have hvar (u : Fig5Aux) (hu : φ.toEquiv (.inr u) = .inr u) (i : Fin 4)
      (hpar : u = fig5VarParent i) :
      ∃ q : SignedIdx 4, φ.toEquiv (.inl (false, i)) = .inl q ∧ u = fig5VarParent q.2 ∧
        (if q.1 then -fig5Coeff q.2 else fig5Coeff q.2) = fig5Coeff i := by
    obtain ⟨q, hq⟩ := hVar.aut_maps_distNode φ (false, i)
    have hq' : φ.toEquiv (.inl (false, i)) = .inl q := hq
    have hadj := φ.map_adj_iff (u := .inr u) (v := .inl (false, i)) |>.mpr hpar
    have hec := φ.map_edgeColor (show fig5BasicSDG.graph.Adj (.inr u) (.inl (false, i)) from hpar)
    rw [hu, hq'] at hadj hec
    exact ⟨q, hq', hadj, by simpa [fig5BasicSDG, mkGadgetSDG] using EnhEdgeColor.weight.inj hec⟩
  obtain ⟨⟨b2, j2⟩, hq2, hp2, hc2⟩ := hvar .p3 hp3 2 rfl
  have hfix2 : φ (.inl (false, 2)) = .inl (false, 2) := by
    fin_cases j2 <;> cases b2 <;> simp [fig5VarParent, fig5Coeff] at hp2 hc2 <;>
      try norm_num at hc2
    exact hq2
  obtain ⟨⟨b3, j3⟩, hq3, hp3', hc3⟩ := hvar .p4 hp4 3 rfl
  have hfix3 : φ (.inl (false, 3)) = .inl (false, 3) := by
    fin_cases j3 <;> cases b3 <;> simp [fig5VarParent, fig5Coeff] at hp3' hc3 <;>
      try norm_num at hc3
    exact hq3
  obtain ⟨⟨b0, j0⟩, hq0, hp0, hc0⟩ := hvar .root hroot 0 rfl
  have h0 : φ (.inl (false, 0)) = .inl (false, 0) ∨ φ (.inl (false, 0)) = .inl (true, 1) := by
    fin_cases j0 <;> cases b0 <;> simp [fig5VarParent, fig5Coeff] at hp0 hc0 <;>
      try norm_num at hc0
    exacts [Or.inl hq0, Or.inr hq0]
  obtain ⟨⟨b1, j1⟩, hq1, hp1, hc1⟩ := hvar .root hroot 1 rfl
  have h1 : φ (.inl (false, 1)) = .inl (false, 1) ∨ φ (.inl (false, 1)) = .inl (true, 0) := by
    fin_cases j1 <;> cases b1 <;> simp [fig5VarParent, fig5Coeff] at hp1 hc1 <;>
      try norm_num at hc1
    exacts [Or.inr hq1, Or.inl hq1]
  have hneg {p q : SignedIdx 4} (hpq : φ (.inl p) = .inl q) :
      φ (.inl (!p.1, p.2)) = .inl (!q.1, q.2) :=
    aut_comm_neg_of_hasOnlyReflectedVarEdges hVar ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩ φ hpq
  have hsym1_app (p : SignedIdx 4) :
      toSignedEquiv sdgSym1 p = (xor (p.2 == 0 || p.2 == 1) p.1, Equiv.swap 0 1 p.2) := rfl
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; rintro ⟨b, i⟩; fin_cases i <;> cases b
    exacts [h0, hneg h0, h1, hneg h1, hfix2, hneg hfix2, hfix3, hneg hfix3]
  · exact absurd (φ.injective ((hneg h0).trans h1.symm)) (by decide)
  · exact absurd (φ.injective (h0.trans (hneg h1).symm)) (by decide)
  · right; rintro ⟨b, i⟩; rw [hsym1_app]; fin_cases i <;> cases b
    exacts [h0, hneg h0, h1, hneg h1, hfix2, hneg hfix2, hfix3, hneg hfix3]

/-- `fig5BasicSDG` is an SDG (`IsSDGCore`) for `sdgExampleMINLP`. -/
theorem fig5BasicSDG_isSDGCore : IsSDGCore sdgExampleMINLP fig5BasicSDG fig5DistNode := by
  have hVar : IsVarColorCompatible sdgExampleMINLP fig5BasicSDG fig5DistNode enhVarColor :=
    mkGadget_isVarColorCompatible sdgExampleMINLP fun a _ h ↦ by cases a <;> cases h
  refine ⟨Sum.inl_injective, hVar.aut_maps_distNode,
    fun φ _ _ hpq ↦ aut_comm_neg_of_hasOnlyReflectedVarEdges hVar ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
      φ hpq, fun φ γ hγ ↦ ?_⟩
  have heq_of {σ} (h : ∀ p, φ (.inl p) = .inl (toSignedEquiv σ p)) : γ = σ :=
    equivSignedBijection.injective <| SignedBijection.ext <| Equiv.Perm.ext fun p ↦
      Sum.inl_injective ((hγ p).symm.trans (h p))
  rcases fig5_aut_action_cases φ with h1 | hs1
  · exact heq_of h1 ▸ sdgExampleMINLP.reflectionSymmetryGroup.one_mem
  · exact heq_of hs1 ▸ (sdgExampleMINLP_isReflectionSymmetry_iff sdgSym1).mpr (Or.inr (Or.inl rfl))

/-- `fig5BasicSDG` is a connected SDG (`IsConnectedSDG`) for `sdgExampleMINLP`. -/
theorem fig5BasicSDG_isConnectedSDG : IsConnectedSDG sdgExampleMINLP fig5BasicSDG fig5DistNode :=
  ⟨fig5BasicSDG_isStronglyAnchored.connected, fig5BasicSDG_isSDGCore⟩

/-- Color-preserving automorphism of `fig5BasicSDG` inducing `sdgSym1`. -/
noncomputable def fig5Sym1Aut : ColoredGraphAut fig5BasicSDG :=
  mkGadgetAut sdgSym1 (Equiv.refl Fig5Aux)
    (fun p ↦ by rw [sdgExampleMINLP_varType_const, sdgExampleMINLP_varType_const]) (fun _ ↦ rfl)
    (fun (_, i) _ ↦ by
      have hp : sdgSym1.perm = Equiv.swap 0 1 := rfl
      fin_cases i <;> simp [toSignedEquiv_apply, hp, fig5VarParent, Equiv.swap_apply_def])
    (fun _ _ ↦ Iff.rfl)
    (fun (b, i) _ _ ↦ congrArg EnhEdgeColor.weight <| by
      have hp : sdgSym1.perm = Equiv.swap 0 1 := rfl
      have hs (k : Fin 4) : sdgSym1.sign k = (k == 0 || k == 1) := rfl
      fin_cases i <;> cases b <;>
        simp [toSignedEquiv_apply, hp, hs, fig5Coeff, Equiv.swap_apply_def])

/-- The signed permutations induced by automorphisms of `fig5BasicSDG` are `{1, sdgSym1}`. -/
theorem fig5BasicSDG_inducedSignedPerm_iff (γ : SignedPerm 4) :
    (∃ φ : ColoredGraphAut fig5BasicSDG, fig5BasicSDG_isSDGCore.inducedSignedPerm φ = γ) ↔
      γ = 1 ∨ γ = sdgSym1 :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ (fig5_aut_action_cases φ).imp
      (fun h ↦ (fig5BasicSDG_isSDGCore.eq_inducedSignedPerm_of_map_distNode φ h).symm)
      (fun h ↦ (fig5BasicSDG_isSDGCore.eq_inducedSignedPerm_of_map_distNode φ h).symm),
   fun h ↦ h.elim (fun h ↦ h ▸ ⟨1, fig5BasicSDG_isSDGCore.inducedSignedPerm_one⟩) fun h ↦
      h ▸ ⟨fig5Sym1Aut,
        (fig5BasicSDG_isSDGCore.eq_inducedSignedPerm_of_map_distNode fig5Sym1Aut fun _ ↦ rfl).symm⟩⟩

/-- Neither `sdgSym2` nor `sdgSym3` can be detected by `fig5BasicSDG`. -/
theorem fig5BasicSDG_not_induces_sdgSym2_sdgSym3 :
    (∀ φ : ColoredGraphAut fig5BasicSDG, fig5BasicSDG_isSDGCore.inducedSignedPerm φ ≠ sdgSym2) ∧
      (∀ φ : ColoredGraphAut fig5BasicSDG, fig5BasicSDG_isSDGCore.inducedSignedPerm φ ≠ sdgSym3) :=
  ⟨fun φ h ↦ ((fig5BasicSDG_inducedSignedPerm_iff sdgSym2).mp ⟨φ, h⟩).elim
      (fun h1 ↦ absurd (congrArg (fun σ : SignedPerm 4 ↦ σ.perm 2) h1) (by decide))
      (fun hs1 ↦ absurd (congrArg (fun σ : SignedPerm 4 ↦ σ.perm 2) hs1) (by decide)),
   fun φ h ↦ ((fig5BasicSDG_inducedSignedPerm_iff sdgSym3).mp ⟨φ, h⟩).elim
      (fun h1 ↦ absurd (congrArg (fun σ : SignedPerm 4 ↦ σ.perm 2) h1) (by decide))
      (fun hs1 ↦ absurd (congrArg (fun σ : SignedPerm 4 ↦ σ.perm 2) hs1) (by decide))⟩

/-- Enhanced linear-sum SDG for `sdgExampleMINLP` (`4 x_1 - 4 x_2 + x_3 - x_4 ≤ 0`). -/
noncomputable def sdgExampleEnhancedSDG :
    ColoredGraph (SumExprVertex 4) (EnhNodeColor Unit) EnhEdgeColor :=
  sumExprSDG sdgExampleMINLP 0 ![4, -4, 1, -1]
/-- The aggregated shifted-constant value leaf of `sdgExampleEnhancedSDG` has value `3`. -/
theorem sdgExampleEnhancedSDG_valNode_color :
    sdgExampleEnhancedSDG.nodeColor (.inr .valNode) = .val 3 := by
  simp only [sdgExampleEnhancedSDG, sumExprSDG_valNode_color, sdgExampleMINLP_center,
    Fin.sum_univ_four, EnhNodeColor.val.injEq]; norm_num

/-- `sdgExampleEnhancedSDG` is a connected SDG (`IsConnectedSDG`) for `sdgExampleMINLP`. -/
theorem sdgExampleEnhancedSDG_isConnectedSDG :
    IsConnectedSDG sdgExampleMINLP sdgExampleEnhancedSDG sumExprDistNode :=
  ⟨(sumExprSDG_isStronglyAnchored sdgExampleMINLP 0 _
      fun i ↦ by fin_cases i <;> norm_num).connected,
   sumExprSDG_isSDGCore 0 _ (by have h : sdgExampleMINLP.intVars = ∅ := rfl
                                simp [MINLP.integralBoundsOnIntVars_iff, h]) fun x ↦ by
     have hg0 : sdgExampleMINLP.g 0 x = 4 * x 0 - 4 * x 1 + x 2 - x 3 := rfl
     rw [hg0, Fin.sum_univ_four]; norm_num; ring⟩

/-- `sdgExampleEnhancedSDG` detects all four reflection symmetries of `sdgExampleMINLP`. -/
theorem sdgExampleEnhancedSDG_inducedSignedPerm_iff (γ : SignedPerm 4) :
    (∃ φ : ColoredGraphAut sdgExampleEnhancedSDG,
        sdgExampleEnhancedSDG_isConnectedSDG.isSDGCore.inducedSignedPerm φ = γ) ↔
      sdgExampleMINLP.IsReflectionSymmetry γ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸
    sdgExampleEnhancedSDG_isConnectedSDG.isSDGCore.inducedSignedPerm_isReflectionSymmetry φ,
    fun hsym ↦ sumExprSDG_exists_aut_of_coeff_eq sdgExampleEnhancedSDG_isConnectedSDG.isSDGCore
      (fun p ↦ by rw [sdgExampleMINLP_varType_const, sdgExampleMINLP_varType_const]) fun i ↦ ?_⟩
  have hp1 : sdgSym1.perm = Equiv.swap 0 1 := rfl
  have hs1 (k : Fin 4) : sdgSym1.sign k = (k == 0 || k == 1) := rfl
  have hp2 : sdgSym2.perm = Equiv.swap 2 3 := rfl
  have hs2 (k : Fin 4) : sdgSym2.sign k = (k == 2 || k == 3) := rfl
  have h3 : sdgSym3 = sdgSym2 * sdgSym1 := rfl
  rcases (sdgExampleMINLP_isReflectionSymmetry_iff γ).mp hsym with rfl | rfl | rfl | rfl <;>
    fin_cases i <;> simp [h3, hp1, hs1, hp2, hs2, Equiv.swap_apply_def]

/-! ## Squared-Difference and Bilinear-Product Gadgets (Section 4.2, Figure 6c) -/

/-- Auxiliary non-distinguished vertices of the binary pair gadget. -/
inductive PairGadgetAux where
  /-- Constraint anchor vertex. -/ | anchor
  /-- Operator vertex (`.sqDiffOp c₀` or `.bilinearOp c₀`). -/ | opNode
  /-- First auxiliary value-`1` vertex adjacent to `(false, i)` and `(false, j)`. -/ | aux1
  /-- Second auxiliary value-`1` vertex adjacent to `(true, i)` and `(true, j)`. -/ | aux2
  deriving DecidableEq

/-- Vertex type of `sqDiffSDG` and `bilinearProdSDG` on `n` variables. -/
abbrev PairGadgetVertex (n : ℕ) := SignedIdx n ⊕ PairGadgetAux
/-- Distinguished signed-variable node embedding into `PairGadgetVertex n`. -/
abbrev pairGadgetDistNode {n : ℕ} : SignedIdx n → PairGadgetVertex n := Sum.inl
/-- Constraint anchor vertex of `PairGadgetVertex n`. -/
abbrev pairGadgetAnchor {n : ℕ} : PairGadgetVertex n := .inr .anchor
/-- Signed permutation negating coordinates `i` and `j` while fixing all other variables. -/
def pairNegSignedPerm {n : ℕ} (i j : Fin n) : SignedPerm n := ⟨1, fun k ↦ decide (k = i ∨ k = j)⟩
/-- Variable-to-auxiliary incidence of the binary pair gadget on coordinates `i, j`. -/
def pairVarAdj {n : ℕ} (i j : Fin n) : SignedIdx n → PairGadgetAux → Prop
  | p, .aux1 => p = (false, i) ∨ p = (false, j)
  | p, .aux2 => p = (true, i) ∨ p = (true, j)
  | _, _ => False

section PairGadgets
variable {n m : ℕ}

/-- Shared binary pair-gadget colored graph with operator color `opColor` and two value-`1`
auxiliary nodes adjacent to `{(false, i), (false, j)}` and `{(true, i), (true, j)}`. -/
noncomputable def pairGadgetSDG (P : MINLP n m) (i j : Fin n) (opColor : EnhNodeColor Unit) :
    ColoredGraph (PairGadgetVertex n) (EnhNodeColor Unit) EnhEdgeColor :=
  mkGadgetSDG P (pairVarAdj i j) (fun a b ↦ xor (a == .opNode) (b == .opNode) = true)
    (fun a b h ↦ by cases a <;> cases b <;> exact h) (fun a h ↦ by cases a <;> cases h)
    (fun | .anchor => .anchor | .opNode => opColor | .aux1 | .aux2 => .val 1)
    (fun _ _ ↦ .uncolored)

private lemma pairGadget_isVarColorCompatible (P : MINLP n m) (i j : Fin n)
    {opColor : EnhNodeColor Unit} (hop : ∀ vt, opColor ≠ .varType vt) :
    IsVarColorCompatible P (pairGadgetSDG P i j opColor) pairGadgetDistNode enhVarColor :=
  mkGadget_isVarColorCompatible P fun a vt ↦ by
    cases a <;> [(intro h; cases h); exact hop vt; (intro h; cases h); (intro h; cases h)]

private lemma pairGadget_isAnchored (P : MINLP n m) (i j : Fin n) (opColor : EnhNodeColor Unit) :
    IsAnchored (pairGadgetSDG P i j opColor) pairGadgetDistNode pairGadgetAnchor :=
  isAnchored_of_star (pairGadgetSDG P i j opColor) .anchor .opNode rfl
    fun a _ _ ↦ by cases a <;> first | contradiction | rfl

private lemma pairGadget_shifted_cases {P : MINLP n m} {i j : Fin n} (hij : i ≠ j)
    {opColor : EnhNodeColor Unit} (hopVal : opColor ≠ .val 1)
    (φ : ColoredGraphAut (pairGadgetSDG P i j opColor)) {γ : SignedPerm n}
    (hγ : ∀ p, φ (pairGadgetDistNode p) = pairGadgetDistNode (toSignedEquiv γ p)) (x : Fin n → ℝ) :
    ∃ s : ℝ, s ^ 2 = 1 ∧
      ((reflAction P.center γ x i - P.center i = s * (x i - P.center i) ∧
        reflAction P.center γ x j - P.center j = s * (x j - P.center j)) ∨
       (reflAction P.center γ x i - P.center i = s * (x j - P.center j) ∧
        reflAction P.center γ x j - P.center j = s * (x i - P.center i))) := by
  obtain ⟨b, ha⟩ : ∃ b : Bool,
      φ.symm.toEquiv (.inr .aux1) = .inr (if b then .aux2 else .aux1) := by
    have hcol := φ.symm.map_nodeColor (.inr .aux1)
    rcases h : φ.symm.toEquiv (.inr .aux1) with _ | (_ | _ | _ | _) <;> rw [h] at hcol
    exacts [(by cases hcol), (by cases hcol), absurd hcol hopVal, ⟨false, rfl⟩, ⟨true, rfl⟩]
  have hpre_var (k : Fin n) :
      φ.symm.toEquiv (.inl (false, k)) = .inl ((toSignedEquiv γ).symm (false, k)) :=
    φ.injective <| (φ.apply_symm_apply _).trans <| ((hγ ((toSignedEquiv γ).symm (false, k))).trans
      (congrArg Sum.inl (Equiv.apply_symm_apply _ _))).symm
  have hu' (k : Fin n) {m₀ : Fin n} (hkm : (toSignedEquiv γ).symm (false, k) = (b, m₀)) :
      reflAction P.center γ x k - P.center k = (if b then -1 else 1) * (x m₀ - P.center m₀) := by
    have hinv : toSignedEquiv γ⁻¹ (false, k) = (b, m₀) := by rwa [toSignedEquiv_inv]
    have hs : γ⁻¹.sign k = b := by simpa [toSignedEquiv_apply] using congrArg Prod.fst hinv
    have hp : γ⁻¹.perm k = m₀ := by simpa [toSignedEquiv_apply] using congrArg Prod.snd hinv
    rw [reflAction_apply, hs, hp]; ring
  have hm (k : Fin n) (hk : (false, k) = (false, i) ∨ (false, k) = (false, j)) :
      (toSignedEquiv γ).symm (false, k) = (b, i) ∨ (toSignedEquiv γ).symm (false, k) = (b, j) := by
    have h := φ.symm.map_adj_iff (u := .inr .aux1) (v := .inl (false, k)) |>.mpr hk
    rw [ha, hpre_var k] at h; cases b <;> exact h
  have hne : (toSignedEquiv γ).symm (false, i) ≠ (toSignedEquiv γ).symm (false, j) :=
    fun h ↦ hij (Prod.mk.inj ((toSignedEquiv γ).symm.injective h)).2
  refine ⟨if b then -1 else 1, by cases b <;> norm_num, ?_⟩
  rcases hm i (Or.inl rfl) with hi | hi <;> rcases hm j (Or.inr rfl) with hj | hj
  exacts [absurd (hi.trans hj.symm) hne, Or.inl ⟨hu' i hi, hu' j hj⟩,
    Or.inr ⟨hu' i hi, hu' j hj⟩, absurd (hi.trans hj.symm) hne]

private lemma swap_mem_pair (i j k : Fin n) :
    Equiv.swap i j k = i ∨ Equiv.swap i j k = j ↔ k = i ∨ k = j := by
  by_cases h1 : k = i
  · subst h1; rw [Equiv.swap_apply_left]
    exact ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun _ ↦ Or.inr rfl) fun h ↦ Or.inl h.symm⟩
  · by_cases h2 : k = j
    · subst h2; rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Generator automorphism of `pairGadgetSDG` exchanging `i` and `j` while fixing `aux1, aux2`. -/
noncomputable def pairGadgetSwapAut (P : MINLP n m) (i j : Fin n) (opColor : EnhNodeColor Unit)
    (hvtF : P.varType (false, i) = P.varType (false, j))
    (hvtT : P.varType (true, i) = P.varType (true, j)) :
    ColoredGraphAut (pairGadgetSDG P i j opColor) :=
  mkGadgetAut (signedPermOfPerm (Equiv.swap i j)) (Equiv.refl PairGadgetAux)
    (fun ⟨b, k⟩ ↦ by
      simp only [toSignedEquiv_apply, signedPermOfPerm_sign, Bool.false_xor, signedPermOfPerm_perm]
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left]; cases b <;> [exact hvtF.symm; exact hvtT.symm]
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right]; cases b <;> [exact hvtF; exact hvtT]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj])
    (fun _ ↦ rfl)
    (fun ⟨_, k⟩ a ↦ by
      cases a <;> try exact Iff.rfl
      all_goals simp only [pairVarAdj, Equiv.refl_apply, toSignedEquiv_apply, signedPermOfPerm_sign,
        Bool.false_xor, signedPermOfPerm_perm, Prod.mk.injEq, ← and_or_left, swap_mem_pair])
    (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)

/-- Generator automorphism of `pairGadgetSDG` exchanging `aux1 ↔ aux2` and reflecting `i, j`. -/
noncomputable def pairGadgetReflAut (P : MINLP n m) (i j : Fin n) (opColor : EnhNodeColor Unit)
    (hvtI : P.varType (true, i) = P.varType (false, i))
    (hvtJ : P.varType (true, j) = P.varType (false, j)) :
    ColoredGraphAut (pairGadgetSDG P i j opColor) :=
  mkGadgetAut (pairNegSignedPerm i j) (Equiv.swap .aux1 .aux2)
    (fun ⟨b, k⟩ ↦ by
      simp only [toSignedEquiv_apply, pairNegSignedPerm, Equiv.Perm.one_apply]
      by_cases hki : k = i
      · subst hki; cases b <;> simp [hvtI]
      · by_cases hkj : k = j
        · subst hkj; cases b <;> simp [hki, hvtJ]
        · simp [hki, hkj])
    (fun a ↦ by cases a <;> rfl)
    (fun ⟨bp, k⟩ a ↦ by
      cases a <;> try exact Iff.rfl
      all_goals
        change pairVarAdj i j (xor (decide (k = i ∨ k = j)) bp, k)
          (Equiv.swap PairGadgetAux.aux1 .aux2 _) ↔ _
        by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl <;> cases bp <;> simp [pairVarAdj]
        · rcases not_or.mp hk with ⟨h1, h2⟩; simp [pairVarAdj, h1, h2])
    (fun a b ↦ by cases a <;> cases b <;> decide) (fun _ _ _ ↦ rfl)

/-- Squared-difference gadget SDG for `((x i - P.center i) - (x j - P.center j)) ^ 2 + c₀ ≤ 0`. -/
noncomputable abbrev sqDiffSDG (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetSDG P i j (.sqDiffOp c₀)
/-- `sqDiffSDG` is variable-color compatible with `P` and `enhVarColor`. -/
theorem sqDiffSDG_isVarColorCompatible (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    IsVarColorCompatible P (sqDiffSDG P i j c₀) pairGadgetDistNode enhVarColor :=
  pairGadget_isVarColorCompatible P i j fun _ h ↦ by cases h
/-- `sqDiffSDG` has only reflected variable-to-variable edges `{v_k, v_{-k}}`. -/
theorem sqDiffSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    HasOnlyReflectedVarEdges (sqDiffSDG P i j c₀) pairGadgetDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
/-- `sqDiffSDG` is anchored at `pairGadgetAnchor`. -/
theorem sqDiffSDG_isAnchored (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    IsAnchored (sqDiffSDG P i j c₀) pairGadgetDistNode pairGadgetAnchor :=
  pairGadget_isAnchored P i j _

/-- For `i ≠ j` and `P.IntegralBoundsOnIntVars`, `sqDiffSDG P i j c₀` is an SDG (`IsSDGCore`) for
`P : MINLP n 1` with constraint `P.g 0 x = ((x i - P.center i) - (x j - P.center j)) ^ 2 + c₀`. -/
theorem sqDiffSDG_isSDGCore {P : MINLP n 1} {i j : Fin n} (hij : i ≠ j) (c₀ : ℝ)
    (hInt : P.IntegralBoundsOnIntVars)
    (hg : ∀ x, P.g 0 x = ((x i - P.center i) - (x j - P.center j)) ^ 2 + c₀) :
    IsSDGCore P (sqDiffSDG P i j c₀) pairGadgetDistNode :=
  isSDGCore_single_of_eq (sqDiffSDG_isVarColorCompatible P i j c₀)
    (sqDiffSDG_hasOnlyReflectedVarEdges P i j c₀) hInt fun φ γ hγ x ↦ by
      rw [hg, hg]
      obtain ⟨s, hs, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ :=
        pairGadget_shifted_cases hij (fun h ↦ by cases h) φ hγ x <;>
        (rw [hi, hj]; calc _ = s ^ 2 * (x i - P.center i - (x j - P.center j)) ^ 2 + c₀ := by ring
          _ = _ := by rw [hs, one_mul])

/-- Specialization of `sqDiffSDG_isSDGCore` when `P.center i = P.center j`. -/
theorem sqDiffSDG_isSDGCore_same_center {P : MINLP n 1} {i j : Fin n} (hij : i ≠ j) (c₀ : ℝ)
    (hInt : P.IntegralBoundsOnIntVars) (hc : P.center i = P.center j)
    (hg : ∀ x, P.g 0 x = (x i - x j) ^ 2 + c₀) :
    IsSDGCore P (sqDiffSDG P i j c₀) pairGadgetDistNode :=
  sqDiffSDG_isSDGCore hij c₀ hInt fun x ↦ by rw [hg x, hc]; ring

/-- Generator automorphism of `sqDiffSDG` exchanging `i` and `j` while fixing `aux1, aux2`. -/
noncomputable abbrev sqDiffSwapAut (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetSwapAut P i j (.sqDiffOp c₀)
/-- Generator automorphism of `sqDiffSDG` exchanging `aux1 ↔ aux2` and reflecting `i, j`. -/
noncomputable abbrev sqDiffReflAut (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetReflAut P i j (.sqDiffOp c₀)

/-- `sqDiffSwapAut` and `sqDiffReflAut` induce `signedPermOfPerm (Equiv.swap i j)` and
`pairNegSignedPerm i j`. -/
theorem sqDiffSDG_induces_swap_and_refl {P : MINLP n 1} {i j : Fin n} {c₀ : ℝ}
    (hSDG : IsSDGCore P (sqDiffSDG P i j c₀) pairGadgetDistNode)
    (hvtI : P.varType (true, i) = P.varType (false, i))
    (hvtIJ : P.varType (false, j) = P.varType (false, i))
    (hvtJ : P.varType (true, j) = P.varType (false, j)) :
    hSDG.inducedSignedPerm (sqDiffSwapAut P i j c₀ hvtIJ.symm
        (hvtI.trans (hvtIJ.symm.trans hvtJ.symm))) = signedPermOfPerm (Equiv.swap i j) ∧
      hSDG.inducedSignedPerm (sqDiffReflAut P i j c₀ hvtI hvtJ) = pairNegSignedPerm i j :=
  ⟨(hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm,
   (hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm⟩

/-- Bilinear-product gadget SDG for `x i * x j + c₀ ≤ 0` when `P.center i = P.center j = 0`. -/
noncomputable abbrev bilinearProdSDG (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetSDG P i j (.bilinearOp c₀)
/-- `bilinearProdSDG` is variable-color compatible with `P` and `enhVarColor`. -/
theorem bilinearProdSDG_isVarColorCompatible (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    IsVarColorCompatible P (bilinearProdSDG P i j c₀) pairGadgetDistNode enhVarColor :=
  pairGadget_isVarColorCompatible P i j fun _ h ↦ by cases h
/-- `bilinearProdSDG` has only reflected variable-to-variable edges `{v_k, v_{-k}}`. -/
theorem bilinearProdSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    HasOnlyReflectedVarEdges (bilinearProdSDG P i j c₀) pairGadgetDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
/-- `bilinearProdSDG` is anchored at `pairGadgetAnchor`. -/
theorem bilinearProdSDG_isAnchored (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :
    IsAnchored (bilinearProdSDG P i j c₀) pairGadgetDistNode pairGadgetAnchor :=
  pairGadget_isAnchored P i j _

/-- For `i ≠ j` with `P.center i = 0`, `P.center j = 0`, and `P.IntegralBoundsOnIntVars`,
`bilinearProdSDG P i j c₀` is an SDG (`IsSDGCore`) for `P.g 0 x = x i * x j + c₀`. -/
theorem bilinearProdSDG_isSDGCore {P : MINLP n 1} {i j : Fin n} (hij : i ≠ j) (c₀ : ℝ)
    (hInt : P.IntegralBoundsOnIntVars) (hci : P.center i = 0) (hcj : P.center j = 0)
    (hg : ∀ x, P.g 0 x = x i * x j + c₀) :
    IsSDGCore P (bilinearProdSDG P i j c₀) pairGadgetDistNode :=
  isSDGCore_single_of_eq (bilinearProdSDG_isVarColorCompatible P i j c₀)
    (bilinearProdSDG_hasOnlyReflectedVarEdges P i j c₀) hInt fun φ γ hγ x ↦ by
      rw [hg, hg]
      obtain ⟨s, hs, hcases⟩ := pairGadget_shifted_cases hij (fun h ↦ by cases h) φ hγ x
      simp only [hci, hcj, sub_zero] at hcases
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        (rw [hi, hj]; calc _ = s ^ 2 * (x i * x j) + c₀ := by ring
          _ = _ := by rw [hs, one_mul])

/-- Generator automorphism of `bilinearProdSDG` exchanging `i` and `j`. -/
noncomputable abbrev bilinearSwapAut (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetSwapAut P i j (.bilinearOp c₀)
/-- Generator automorphism of `bilinearProdSDG` exchanging `aux1 ↔ aux2` and negating `i, j`. -/
noncomputable abbrev bilinearReflAut (P : MINLP n m) (i j : Fin n) (c₀ : ℝ) :=
  pairGadgetReflAut P i j (.bilinearOp c₀)

/-- `bilinearSwapAut` and `bilinearReflAut` induce `signedPermOfPerm (Equiv.swap i j)` and
`pairNegSignedPerm i j`. -/
theorem bilinearProdSDG_induces_swap_and_refl {P : MINLP n 1} {i j : Fin n} {c₀ : ℝ}
    (hSDG : IsSDGCore P (bilinearProdSDG P i j c₀) pairGadgetDistNode)
    (hvtI : P.varType (true, i) = P.varType (false, i))
    (hvtIJ : P.varType (false, j) = P.varType (false, i))
    (hvtJ : P.varType (true, j) = P.varType (false, j)) :
    hSDG.inducedSignedPerm (bilinearSwapAut P i j c₀ hvtIJ.symm
        (hvtI.trans (hvtIJ.symm.trans hvtJ.symm))) = signedPermOfPerm (Equiv.swap i j) ∧
      hSDG.inducedSignedPerm (bilinearReflAut P i j c₀ hvtI hvtJ) = pairNegSignedPerm i j :=
  ⟨(hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm,
   (hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm⟩
end PairGadgets

/-! ## Univariate Even-Function Symmetry Detection Graphs (Section 4.2) -/

/-- Auxiliary non-distinguished vertices of `evenFuncSDG`: constraint anchor and operator node. -/
inductive EvenFuncAux where
  /-- Constraint anchor vertex. -/ | anchor
  /-- Univariate even-function operator vertex. -/ | opNode
  deriving DecidableEq

/-- Vertex type of `evenFuncSDG` on `n` variables. -/
abbrev EvenFuncVertex (n : ℕ) := SignedIdx n ⊕ EvenFuncAux
/-- Distinguished signed-variable node embedding into `EvenFuncVertex n`. -/
abbrev evenFuncDistNode {n : ℕ} : SignedIdx n → EvenFuncVertex n := Sum.inl
/-- Constraint anchor vertex of `EvenFuncVertex n`. -/
abbrev evenFuncAnchor {n : ℕ} : EvenFuncVertex n := .inr .anchor
/-- Signed permutation reflecting coordinate `i` while fixing all other variables. -/
def singleNegSignedPerm {n : ℕ} (i : Fin n) : SignedPerm n := ⟨1, fun k ↦ k == i⟩

section EvenFunctions
variable {n m : ℕ} {OpId : Type*}

/-- Symmetry detection graph for an even univariate constraint `f (x i - P.center i) ≤ 0`,
connecting `opNode` (colored `.evenOp opId`) to `(false, i)` and `(true, i)` with weight `1`. -/
noncomputable def evenFuncSDG (P : MINLP n m) (i : Fin n) (opId : OpId) :
    ColoredGraph (EvenFuncVertex n) (EnhNodeColor OpId) EnhEdgeColor :=
  mkGadgetSDG P (fun p a ↦ a = .opNode ∧ p.2 = i) (fun a b ↦ a ≠ b)
    (fun _ _ h ↦ h.symm) (fun _ h ↦ h rfl)
    (fun | .anchor => .anchor | .opNode => .evenOp opId) (fun _ _ ↦ .weight 1)

/-- `evenFuncSDG` is variable-color compatible with `P` and `enhVarColor`. -/
theorem evenFuncSDG_isVarColorCompatible (P : MINLP n m) (i : Fin n) (opId : OpId) :
    IsVarColorCompatible P (evenFuncSDG P i opId) evenFuncDistNode enhVarColor :=
  mkGadget_isVarColorCompatible P fun a _ h ↦ by cases a <;> cases h
/-- `evenFuncSDG` has only reflected variable-to-variable edges `{v_k, v_{-k}}`. -/
theorem evenFuncSDG_hasOnlyReflectedVarEdges (P : MINLP n m) (i : Fin n) (opId : OpId) :
    HasOnlyReflectedVarEdges (evenFuncSDG P i opId) evenFuncDistNode .reflPair :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
/-- `evenFuncSDG` is anchored at `evenFuncAnchor`. -/
theorem evenFuncSDG_isAnchored (P : MINLP n m) (i : Fin n) (opId : OpId) :
    IsAnchored (evenFuncSDG P i opId) evenFuncDistNode evenFuncAnchor :=
  isAnchored_of_star (evenFuncSDG P i opId) .anchor .opNode
    (show EvenFuncAux.anchor ≠ .opNode by decide) fun a _ _ ↦ by cases a <;> contradiction

/-- Under `P.IntegralBoundsOnIntVars` and `∀ u, f (-u) = f u`, `evenFuncSDG P i opId` is an SDG
(`IsSDGCore`) for `P : MINLP n 1` with constraint `P.g 0 x = f (x i - P.center i)`. -/
theorem evenFuncSDG_isSDGCore {P : MINLP n 1} {f : ℝ → ℝ} (i : Fin n) (opId : OpId)
    (hInt : P.IntegralBoundsOnIntVars) (heven : ∀ u, f (-u) = f u)
    (hg : ∀ x, P.g 0 x = f (x i - P.center i)) :
    IsSDGCore P (evenFuncSDG P i opId) evenFuncDistNode :=
  isSDGCore_single_of_eq (evenFuncSDG_isVarColorCompatible P i opId)
    (evenFuncSDG_hasOnlyReflectedVarEdges P i opId) hInt fun φ γ hγ x ↦ by
      have hop : φ.toEquiv (.inr .opNode) = .inr .opNode :=
        iso_maps_unique_color φ rfl fun w hw ↦ by rcases w with _ | (_ | _) <;> cases hw; rfl
      have hp_pre : φ.toEquiv (.inl (toSignedEquiv γ⁻¹ (false, i))) = .inl (false, i) := by
        rw [toSignedEquiv_inv]; simpa using hγ ((toSignedEquiv γ).symm (false, i))
      have hperm : γ⁻¹.perm i = i := by
        have hadj : (evenFuncSDG P i opId).graph.Adj (φ.toEquiv (.inr .opNode))
            (φ.toEquiv (.inl (toSignedEquiv γ⁻¹ (false, i)))) := by
          rw [hop, hp_pre]; exact ⟨rfl, rfl⟩
        exact (φ.map_adj_iff.mp hadj).2
      rw [hg, hg, reflAction_apply, hperm]
      cases γ⁻¹.sign i
      · simp
      · simp only [↓reduceIte]; rw [show P.center i + -1 * (x i - P.center i) - P.center i =
          -(x i - P.center i) by ring, heven]

/-- Specialization of `evenFuncSDG_isSDGCore` when `P.center i = 0` and `P.g 0 x = f (x i)`. -/
theorem evenFuncSDG_isSDGCore_center_zero {P : MINLP n 1} {f : ℝ → ℝ} (i : Fin n) (opId : OpId)
    (hInt : P.IntegralBoundsOnIntVars) (heven : ∀ u, f (-u) = f u) (hc : P.center i = 0)
    (hg : ∀ x, P.g 0 x = f (x i)) : IsSDGCore P (evenFuncSDG P i opId) evenFuncDistNode :=
  evenFuncSDG_isSDGCore i opId hInt heven fun x ↦ by rw [hg x, hc, sub_zero]

/-- Color-preserving automorphism of `evenFuncSDG P i opId` reflecting `(false, i) ↔ (true, i)`. -/
noncomputable def evenFuncReflAut (P : MINLP n m) (i : Fin n) (opId : OpId)
    (hvt : P.varType (true, i) = P.varType (false, i)) :
    ColoredGraphAut (evenFuncSDG P i opId) :=
  mkGadgetAut (singleNegSignedPerm i) (Equiv.refl EvenFuncAux)
    (fun ⟨b, k⟩ ↦ by
      simp only [toSignedEquiv_apply, singleNegSignedPerm, Equiv.Perm.one_apply]
      by_cases hki : k = i
      · subst hki; cases b <;> simp [hvt]
      · simp [beq_eq_false_iff_ne.mpr hki])
    (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)

/-- Whenever `P.varType (true, i) = P.varType (false, i)`, `evenFuncReflAut` induces
`singleNegSignedPerm i`. -/
theorem evenFuncSDG_induces_singleNeg {P : MINLP n 1} {i : Fin n} {opId : OpId}
    (hSDG : IsSDGCore P (evenFuncSDG P i opId) evenFuncDistNode)
    (hvt : P.varType (true, i) = P.varType (false, i)) :
    hSDG.inducedSignedPerm (evenFuncReflAut P i opId hvt) = singleNegSignedPerm i :=
  (hSDG.eq_inducedSignedPerm_of_map_distNode _ fun _ ↦ rfl).symm
end EvenFunctions

end Papers.arxiv_2405_08379
