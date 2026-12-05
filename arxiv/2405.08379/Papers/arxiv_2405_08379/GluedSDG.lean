module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.ColoredGraphSDG

/-!
# Constraint Gluing Construction for Symmetry Detection Graphs

This module formalizes the disjoint-union gluing construction assembling a global symmetry
detection graph (SDG) for an MINLP from single-constraint colored graphs along shared
distinguished signed-variable nodes, alignment-aware signed constraint compatibility, and the
disconnected and connected gluing theorems from Christopher Hojny, *"Detecting and Handling
Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Glued vertex type and colored graph construction** (`Papers.arxiv_2405_08379`):
  - `GluedVertex`, `gluedDistNode`, `gluedDistNode_injective`: disjoint union of shared
    signed-variable indices `SignedIdx n` and per-constraint non-distinguished vertices.
  - `buildSDG`, `buildSDG_hasOnlyReflectedVarEdges`, `buildSDG_isVarColorCompatible`: glued
    colored graph identifying distinguished variable nodes across all constraints `k : Fin m` with
    reflected-pair edges `{v_i, v_{-i}}`, and its variable-edge and variable-color properties.
- **Signed constraint compatibility and single-constraint SDG criterion**
  (`Papers.arxiv_2405_08379`):
  - `AreSignedConstraintCompatible`, `areSignedConstraintCompatible_of_eq`,
    `isSDGCore_singleConstraint_of_compat`: alignment-aware signed constraint compatibility under
    color-preserving isomorphisms `Gk k₁ ≃ Gk k₂` and induced single-constraint `IsSDGCore`.
- **Main SDG gluing and connectivity theorems** (`Papers.arxiv_2405_08379`):
  - `thm_buildSDG`, `buildSDG_connected`, `thm_buildSDG_connected`: soundness and connectivity of
    `buildSDG` assembled from anchored or strongly anchored single-constraint SDGs.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 4 (lines 1199–1206) and Section 5.1 (`\label{P1}`–`\label{P3}`, Remark 5.1,
  lines 1998–2065): `AreSignedConstraintCompatible`, `areSignedConstraintCompatible_of_eq`,
  `isSDGCore_singleConstraint_of_compat`.
- Section 4, Theorem 4.2 (`\label{thm:buildSDG}`, lines 1208–1260): `GluedVertex`,
  `gluedDistNode`, `gluedDistNode_injective`, `buildSDG`, `buildSDG_hasOnlyReflectedVarEdges`,
  `buildSDG_isVarColorCompatible`, `thm_buildSDG`, `buildSDG_connected`, `thm_buildSDG_connected`.

## Formalization Notes

1. **Alignment-aware signed constraint compatibility (`\label{thm:buildSDG}`, Section 4,
   lines 1203–1206 & 1254–1260; Section 5.1 `\label{P3}`, Remark 5.1)**: In Theorem 4.2, closing
   the constraint-invariance argument when a color-preserving isomorphism `G_k ≃ G_{k'}` acts on
   `v^k_i` (`i ∈ [±n]`) by a signed permutation `γ` requires `g_{k'}(γ(x)) ≤ 0 ↔ g_k(x) ≤ 0` for
   that aligned `γ` (`AreSignedConstraintCompatible`); counterexamples to the unaligned unsigned
   formulation are proved in `SDGDiscrepancies.lean`.
2. **Explicit hypotheses in Theorem 4.2**: `thm_buildSDG` makes explicit
   `0 < m`, `MINLP.IntegralBoundsOnIntVars`, and `HasOnlyReflectedVarEdges`, using
   non-distinguished walk anchoring (`IsAnchored`); `thm_buildSDG_connected` establishes
   `IsConnectedSDG` under `IsStronglyAnchored`, `0 < m`, and `0 < n`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

section GluingConstruction

variable {n m : ℕ} {NC EC : Type*}

/-- Vertex type of the glued symmetry detection graph built from a family of single-constraint
graphs `Gk`: the disjoint union of shared distinguished variable nodes `SignedIdx n` and the
non-distinguished nodes `{v : Vk k // v ∉ Set.range (distNodek k)}` of each constraint `k`. -/
abbrev GluedVertex (n : ℕ) {m : ℕ} (Vk : Fin m → Type*)
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k) :=
  SignedIdx n ⊕ Σ k : Fin m, {v : Vk k // v ∉ Set.range (distNodek k)}

/-- Canonical injection of signed variable indices into `GluedVertex`. -/
def gluedDistNode {Vk : Fin m → Type*} {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    (p : SignedIdx n) : GluedVertex n Vk distNodek :=
  Sum.inl p

lemma gluedDistNode_def {Vk : Fin m → Type*} {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    (p : SignedIdx n) :
    gluedDistNode (Vk := Vk) (distNodek := distNodek) p = Sum.inl p := rfl

/-- `gluedDistNode` is injective. -/
theorem gluedDistNode_injective {Vk : Fin m → Type*}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k} :
    Function.Injective (gluedDistNode (Vk := Vk) (distNodek := distNodek)) :=
  Sum.inl_injective

@[simp, grind =] lemma gluedDistNode_inj {Vk : Fin m → Type*}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k} (p q : SignedIdx n) :
    gluedDistNode (Vk := Vk) (distNodek := distNodek) p = gluedDistNode q ↔ p = q :=
  Sum.inl_injective.eq_iff

@[simp] lemma gluedDistNode_ne_inr {Vk : Fin m → Type*}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k} (p : SignedIdx n)
    (u : Σ k : Fin m, {v : Vk k // v ∉ Set.range (distNodek k)}) :
    gluedDistNode (Vk := Vk) (distNodek := distNodek) p ≠ Sum.inr u := by
  rintro ⟨⟩

lemma inr_notMem_range_gluedDistNode {Vk : Fin m → Type*}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    (u : Σ k : Fin m, {v : Vk k // v ∉ Set.range (distNodek k)}) :
    Sum.inr u ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek)) := by
  rintro ⟨_, ⟨⟩⟩

/-- Glued symmetry detection graph constructed from single-constraint colored graphs `Gk` by
identifying the distinguished variable nodes `distNodek k p` across all `k : Fin m`, adding only
reflected-pair edges `{gluedDistNode p, gluedDistNode (SignedIdx.neg p)}` between distinguished
nodes, and retaining all edges incident to non-distinguished nodes from each `Gk k`. -/
noncomputable def buildSDG (P : MINLP n m) (Vk : Fin m → Type*)
    (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC)
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k)
    (varColor : VarType → NC) (reflEdgeColor : EC) :
    ColoredGraph (GluedVertex n Vk distNodek) NC EC where
  graph :=
    { Adj
        | .inl p, .inl q => q = SignedIdx.neg p
        | .inl p, .inr ⟨k, w, _⟩ => (Gk k).graph.Adj (distNodek k p) w
        | .inr ⟨k, w, _⟩, .inl p => (Gk k).graph.Adj w (distNodek k p)
        | .inr ⟨k₁, w₁, _⟩, .inr ⟨k₂, w₂, _⟩ => ∃ h : k₁ = k₂, (Gk k₁).graph.Adj w₁ (h ▸ w₂)
      symm := ⟨fun u v huv ↦ by
        rcases u with p | ⟨k₁, w₁, _⟩ <;> rcases v with q | ⟨k₂, w₂, _⟩
        · change p = SignedIdx.neg q
          have hq : q = SignedIdx.neg p := huv
          rw [hq, signedIdx_neg_neg]
        · exact huv.symm
        · exact huv.symm
        · rcases huv with ⟨rfl, hadj⟩
          exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨fun u hu ↦ by
        rcases u with p | ⟨k, w, _⟩
        · have h1 := congrArg Prod.fst hu
          simp only [signedIdx_neg_fst] at h1
          cases p.1 <;> simp at h1
        · rcases hu with ⟨_, hadj⟩
          exact (Gk k).graph.loopless.irrefl w hadj⟩ }
  nodeColor
    | .inl p => varColor (P.varType p)
    | .inr ⟨k, w, _⟩ => (Gk k).nodeColor w
  edgeColor := Sym2.lift ⟨fun
    | .inl _, .inl _ => reflEdgeColor
    | .inl p, .inr ⟨k, w, _⟩ => (Gk k).edgeColor s(distNodek k p, w)
    | .inr ⟨k, w, _⟩, .inl p => (Gk k).edgeColor s(w, distNodek k p)
    | .inr ⟨k₁, w₁, _⟩, .inr ⟨k₂, w₂, _⟩ =>
      if h : k₁ = k₂ then (Gk k₁).edgeColor s(w₁, h ▸ w₂) else reflEdgeColor,
    fun u v ↦ by
      rcases u with p | ⟨k₁, w₁, _⟩ <;> rcases v with q | ⟨k₂, w₂, _⟩
      · rfl
      · exact congrArg (Gk k₂).edgeColor Sym2.eq_swap
      · exact congrArg (Gk k₁).edgeColor Sym2.eq_swap
      · dsimp only
        by_cases h : k₁ = k₂
        · subst h
          simp only [↓reduceDIte]
          exact congrArg (Gk k₁).edgeColor Sym2.eq_swap
        · have h' : k₂ ≠ k₁ := Ne.symm h
          simp only [h, h', ↓reduceDIte]⟩

section BuildSDGAPI

variable (P : MINLP n m) (Vk : Fin m → Type*)
  (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC)
  (distNodek : ∀ k : Fin m, SignedIdx n → Vk k)
  (varColor : VarType → NC) (reflEdgeColor : EC)

@[simp, grind =] lemma buildSDG_adj_inl_inl (p q : SignedIdx n) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj (.inl p) (.inl q) ↔
      q = SignedIdx.neg p := Iff.rfl
@[simp, grind =] lemma buildSDG_adj_inl_inr (p : SignedIdx n) (k : Fin m)
    (w : {v : Vk k // v ∉ Set.range (distNodek k)}) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj (.inl p) (.inr ⟨k, w⟩) ↔
      (Gk k).graph.Adj (distNodek k p) w.1 := Iff.rfl
@[simp, grind =] lemma buildSDG_adj_inr_inl (k : Fin m)
    (w : {v : Vk k // v ∉ Set.range (distNodek k)}) (p : SignedIdx n) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj (.inr ⟨k, w⟩) (.inl p) ↔
      (Gk k).graph.Adj w.1 (distNodek k p) := Iff.rfl
@[simp, grind =] lemma buildSDG_adj_inr_inr (k₁ k₂ : Fin m)
    (w₁ : {v : Vk k₁ // v ∉ Set.range (distNodek k₁)})
    (w₂ : {v : Vk k₂ // v ∉ Set.range (distNodek k₂)}) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj
        (.inr ⟨k₁, w₁⟩) (.inr ⟨k₂, w₂⟩) ↔
      ∃ h : k₁ = k₂, (Gk k₁).graph.Adj w₁.1 (h ▸ w₂.1) := Iff.rfl
@[simp, grind =] lemma buildSDG_nodeColor_inl (p : SignedIdx n) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).nodeColor (.inl p) =
      varColor (P.varType p) := rfl
@[simp, grind =] lemma buildSDG_nodeColor_inr (k : Fin m)
    (w : {v : Vk k // v ∉ Set.range (distNodek k)}) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).nodeColor (.inr ⟨k, w⟩) =
      (Gk k).nodeColor w.1 := rfl
@[simp, grind =] lemma buildSDG_edgeColor_inl_inl (p q : SignedIdx n) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).edgeColor s(.inl p, .inl q) =
      reflEdgeColor := rfl
@[simp, grind =] lemma buildSDG_edgeColor_inl_inr (p : SignedIdx n) (k : Fin m)
    (w : {v : Vk k // v ∉ Set.range (distNodek k)}) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).edgeColor s(.inl p, .inr ⟨k, w⟩) =
      (Gk k).edgeColor s(distNodek k p, w.1) := rfl
@[simp, grind =] lemma buildSDG_edgeColor_inr_inl (k : Fin m)
    (w : {v : Vk k // v ∉ Set.range (distNodek k)}) (p : SignedIdx n) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).edgeColor s(.inr ⟨k, w⟩, .inl p) =
      (Gk k).edgeColor s(w.1, distNodek k p) := rfl
@[simp, grind =] lemma buildSDG_edgeColor_inr_inr_same (k : Fin m)
    (w₁ w₂ : {v : Vk k // v ∉ Set.range (distNodek k)}) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).edgeColor
        s(.inr ⟨k, w₁⟩, .inr ⟨k, w₂⟩) =
      (Gk k).edgeColor s(w₁.1, w₂.1) := by
  change (if h : k = k then (Gk k).edgeColor s(w₁.1, h ▸ w₂.1) else reflEdgeColor) = _
  simp

/-- The glued graph `buildSDG` always satisfies `HasOnlyReflectedVarEdges` with respect to
`gluedDistNode` and `reflEdgeColor`. -/
theorem buildSDG_hasOnlyReflectedVarEdges :
    HasOnlyReflectedVarEdges (buildSDG P Vk Gk distNodek varColor reflEdgeColor)
      gluedDistNode reflEdgeColor :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

end BuildSDGAPI

/-- If `varColor` is injective and every single-constraint graph `Gk k` is variable-color
compatible, then `buildSDG` is variable-color compatible for `P`. -/
theorem buildSDG_isVarColorCompatible {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    {varColor : VarType → NC} (reflEdgeColor : EC)
    (hVarInj : Function.Injective varColor)
    (hVar : ∀ k : Fin m,
      IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor) :
    IsVarColorCompatible P (buildSDG P Vk Gk distNodek varColor reflEdgeColor)
      gluedDistNode varColor := by
  refine ⟨hVarInj, fun _ ↦ rfl, fun v hv vt ↦ ?_⟩
  rcases v with p | ⟨k, w, hw⟩
  · exact absurd ⟨p, rfl⟩ hv
  · exact (hVar k).nonDist_color hw vt

/-- Signed constraint compatibility of single-constraint colored graphs `Gk` with distinguished
nodes `distNodek` for `P`: whenever a color-preserving isomorphism `ψ` from `Gk k₁` to `Gk k₂`
aligns `distNodek k₁ p` with `distNodek k₂ (toSignedEquiv γ p)` for a signed permutation `γ`, the
reflected point satisfies `P.g k₂ (reflAction P.center γ x) ≤ 0 ↔ P.g k₁ x ≤ 0` for all `x`. -/
def AreSignedConstraintCompatible (P : MINLP n m) {Vk : Fin m → Type*}
    (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC)
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k) : Prop :=
  ∀ (k₁ k₂ : Fin m) (ψ : ColoredGraphIso (Gk k₁) (Gk k₂)) (γ : SignedPerm n),
    (∀ p : SignedIdx n, ψ (distNodek k₁ p) = distNodek k₂ (toSignedEquiv γ p)) →
    ∀ x : Fin n → ℝ, P.g k₂ (reflAction P.center γ x) ≤ 0 ↔ P.g k₁ x ≤ 0

lemma areSignedConstraintCompatible_def (P : MINLP n m) {Vk : Fin m → Type*}
    (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC)
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k) :
    AreSignedConstraintCompatible P Gk distNodek =
      (∀ (k₁ k₂ : Fin m) (ψ : ColoredGraphIso (Gk k₁) (Gk k₂)) (γ : SignedPerm n),
        (∀ p : SignedIdx n, ψ (distNodek k₁ p) = distNodek k₂ (toSignedEquiv γ p)) →
        ∀ x : Fin n → ℝ, P.g k₂ (reflAction P.center γ x) ≤ 0 ↔ P.g k₁ x ≤ 0) := rfl

@[simp, grind =] lemma areSignedConstraintCompatible_iff (P : MINLP n m) {Vk : Fin m → Type*}
    (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC)
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k) :
    AreSignedConstraintCompatible P Gk distNodek ↔
      ∀ (k₁ k₂ : Fin m) (ψ : ColoredGraphIso (Gk k₁) (Gk k₂)) (γ : SignedPerm n),
        (∀ p : SignedIdx n, ψ (distNodek k₁ p) = distNodek k₂ (toSignedEquiv γ p)) →
        ∀ x : Fin n → ℝ, P.g k₂ (reflAction P.center γ x) ≤ 0 ↔ P.g k₁ x ≤ 0 := Iff.rfl

/-- Sufficient condition for `AreSignedConstraintCompatible` from exact equality
`P.g k₂ (reflAction P.center γ x) = P.g k₁ x` under aligned color-preserving isomorphisms. -/
theorem areSignedConstraintCompatible_of_eq {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    (heq : ∀ (k₁ k₂ : Fin m) (ψ : ColoredGraphIso (Gk k₁) (Gk k₂)) (γ : SignedPerm n),
      (∀ p : SignedIdx n, ψ (distNodek k₁ p) = distNodek k₂ (toSignedEquiv γ p)) →
      ∀ x : Fin n → ℝ, P.g k₂ (reflAction P.center γ x) = P.g k₁ x) :
    AreSignedConstraintCompatible P Gk distNodek :=
  fun k₁ k₂ ψ γ hψ x ↦ by rw [heq k₁ k₂ ψ γ hψ x]

/-- Each single-constraint graph `Gk k` in a signed constraint-compatible family satisfying
`IsVarColorCompatible`, `HasOnlyReflectedVarEdges`, and `P.IntegralBoundsOnIntVars` is
automatically an SDG (`IsSDGCore`) for `P.singleConstraint k`. -/
theorem isSDGCore_singleConstraint_of_compat {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    {varColor : VarType → NC} {reflEdgeColor : EC}
    (hInt : P.IntegralBoundsOnIntVars)
    (hCompat : AreSignedConstraintCompatible P Gk distNodek)
    (k : Fin m) (hInj : Function.Injective (distNodek k))
    (hVar : IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor)
    (hRefl : HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor) :
    IsSDGCore (P.singleConstraint k) (Gk k) (distNodek k) := by
  have hIntk : (P.singleConstraint k).IntegralBoundsOnIntVars := by
    rw [MINLP.integralBoundsOnIntVars_iff]
    simpa [MINLP.integralBoundsOnIntVars_iff] using hInt
  refine isSDGCore_of_varColorCompatible hInj hVar hRefl hIntk fun φ γ hγ x ↦ ?_
  have hk := hCompat k k φ γ hγ x
  exact ⟨fun h _ ↦ hk.mp (by simpa using h 0), fun h j ↦ by simpa using hk.mpr (h j)⟩

section EmbeddingHelpers

variable {P : MINLP n m} {Vk : Fin m → Type*}
  {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
  {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
  {varColor : VarType → NC} {reflEdgeColor : EC}

private noncomputable def constraintVertexEquiv (k : Fin m)
    (hInj : Function.Injective (distNodek k)) :
    SignedIdx n ⊕ {v : Vk k // v ∉ Set.range (distNodek k)} ≃ Vk k :=
  Equiv.ofBijective (Sum.elim (distNodek k) Subtype.val) ⟨by
    rintro (p₁ | ⟨w₁, hw₁⟩) (p₂ | ⟨w₂, hw₂⟩) h
    · exact congrArg Sum.inl (hInj h)
    · exact absurd ⟨p₁, h⟩ hw₂
    · exact absurd ⟨p₂, h.symm⟩ hw₁
    · exact congrArg Sum.inr (Subtype.ext h),
    fun v ↦ by
      classical
      by_cases hv : v ∈ Set.range (distNodek k)
      · obtain ⟨p, rfl⟩ := hv
        exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩⟩

private noncomputable def embedConstraintVertex (k : Fin m)
    (hInj : Function.Injective (distNodek k)) (v : Vk k) :
    GluedVertex n Vk distNodek :=
  match (constraintVertexEquiv k hInj).symm v with
  | .inl p => .inl p
  | .inr w => .inr ⟨k, w⟩

private lemma embedConstraintVertex_distNode (k : Fin m)
    (hInj : Function.Injective (distNodek k)) (p : SignedIdx n) :
    embedConstraintVertex k hInj (distNodek k p) = .inl p := by
  have heq : (constraintVertexEquiv k hInj).symm (distNodek k p) = .inl p :=
    (constraintVertexEquiv k hInj).injective (by rw [Equiv.apply_symm_apply]; rfl)
  simp [embedConstraintVertex, heq]

private lemma embedConstraintVertex_nonDist (k : Fin m)
    (hInj : Function.Injective (distNodek k)) {w : Vk k}
    (hw : w ∉ Set.range (distNodek k)) :
    embedConstraintVertex k hInj w = .inr ⟨k, w, hw⟩ := by
  have heq : (constraintVertexEquiv k hInj).symm w = .inr ⟨w, hw⟩ :=
    (constraintVertexEquiv k hInj).injective (by rw [Equiv.apply_symm_apply]; rfl)
  simp [embedConstraintVertex, heq]

private lemma embedConstraintVertex_injective (k : Fin m)
    (hInj : Function.Injective (distNodek k)) :
    Function.Injective (embedConstraintVertex k hInj) := by
  intro u v huv
  apply (constraintVertexEquiv k hInj).symm.injective
  dsimp only [embedConstraintVertex] at huv
  cases h₁ : (constraintVertexEquiv k hInj).symm u <;>
    cases h₂ : (constraintVertexEquiv k hInj).symm v <;>
    rw [h₁, h₂] at huv
  · exact congrArg Sum.inl (Sum.inl.inj huv)
  · cases huv
  · cases huv
  · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj huv)).2)

private lemma constraint_vertex_cases
    (distNodek : ∀ k : Fin m, SignedIdx n → Vk k) (k : Fin m) (v : Vk k) :
    (∃ p : SignedIdx n, v = distNodek k p) ∨ v ∉ Set.range (distNodek k) := by
  classical
  by_cases hv : v ∈ Set.range (distNodek k)
  · obtain ⟨p, rfl⟩ := hv
    exact Or.inl ⟨p, rfl⟩
  · exact Or.inr hv

private lemma buildSDG_adj_embed_iff (k : Fin m)
    (hInj : Function.Injective (distNodek k))
    (hRefl : HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor) (u v : Vk k) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj
        (embedConstraintVertex k hInj u) (embedConstraintVertex k hInj v) ↔
      (Gk k).graph.Adj u v := by
  rcases constraint_vertex_cases distNodek k u with ⟨p, rfl⟩ | hu <;>
    rcases constraint_vertex_cases distNodek k v with ⟨q, rfl⟩ | hv
  · rw [embedConstraintVertex_distNode k hInj p, embedConstraintVertex_distNode k hInj q,
      buildSDG_adj_inl_inl, hRefl.adj_distNode_iff]
  · rw [embedConstraintVertex_distNode k hInj p, embedConstraintVertex_nonDist k hInj hv,
      buildSDG_adj_inl_inr]
  · rw [embedConstraintVertex_nonDist k hInj hu, embedConstraintVertex_distNode k hInj q,
      buildSDG_adj_inr_inl]
  · rw [embedConstraintVertex_nonDist k hInj hu, embedConstraintVertex_nonDist k hInj hv,
      buildSDG_adj_inr_inr]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

private lemma buildSDG_nodeColor_embed (reflEdgeColor : EC) (k : Fin m)
    (hInj : Function.Injective (distNodek k))
    (hVar : IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor)
    (u : Vk k) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).nodeColor
        (embedConstraintVertex k hInj u) = (Gk k).nodeColor u := by
  rcases constraint_vertex_cases distNodek k u with ⟨p, rfl⟩ | hu
  · rw [embedConstraintVertex_distNode k hInj p, buildSDG_nodeColor_inl, hVar.distNode_color p]
    simp
  · rw [embedConstraintVertex_nonDist k hInj hu, buildSDG_nodeColor_inr]

private lemma buildSDG_edgeColor_embed (k : Fin m)
    (hInj : Function.Injective (distNodek k))
    (hRefl : HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor)
    {u v : Vk k} (hadj : (Gk k).graph.Adj u v) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).edgeColor
        s(embedConstraintVertex k hInj u, embedConstraintVertex k hInj v) =
      (Gk k).edgeColor s(u, v) := by
  rcases constraint_vertex_cases distNodek k u with ⟨p, rfl⟩ | hu <;>
    rcases constraint_vertex_cases distNodek k v with ⟨q, rfl⟩ | hv
  · have hq : q = SignedIdx.neg p := (hRefl.adj_distNode_iff p q).mp hadj
    subst hq
    rw [embedConstraintVertex_distNode k hInj p,
      embedConstraintVertex_distNode k hInj (SignedIdx.neg p),
      buildSDG_edgeColor_inl_inl, hRefl.edgeColor_distNode_neg p]
  · rw [embedConstraintVertex_distNode k hInj p, embedConstraintVertex_nonDist k hInj hv,
      buildSDG_edgeColor_inl_inr]
  · rw [embedConstraintVertex_nonDist k hInj hu, embedConstraintVertex_distNode k hInj q,
      buildSDG_edgeColor_inr_inl]
  · rw [embedConstraintVertex_nonDist k hInj hu, embedConstraintVertex_nonDist k hInj hv,
      buildSDG_edgeColor_inr_inr_same]

private lemma lift_nonDist_walk {k : Fin m} {u v : Vk k} (w : (Gk k).graph.Walk u v)
    (havoid : ∀ z ∈ w.support, z ∉ Set.range (distNodek k)) :
    ∃ W : (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Walk
        (.inr ⟨k, u, havoid u w.start_mem_support⟩)
        (.inr ⟨k, v, havoid v w.end_mem_support⟩),
      ∀ z ∈ W.support, z ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek)) := by
  induction w with
  | nil =>
    refine ⟨.nil, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact inr_notMem_range_gluedDistNode _
  | @cons x y t hadj w' ih =>
    have hx : x ∉ Set.range (distNodek k) :=
      havoid x (by simp [SimpleGraph.Walk.support_cons])
    have havoid' : ∀ z ∈ w'.support, z ∉ Set.range (distNodek k) :=
      fun z hz ↦ havoid z (by simp [SimpleGraph.Walk.support_cons, hz])
    obtain ⟨W', hW'⟩ := ih havoid'
    have hadjG : (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj
        (.inr ⟨k, x, hx⟩) (.inr ⟨k, y, havoid' y w'.start_mem_support⟩) := ⟨rfl, hadj⟩
    refine ⟨.cons hadjG W', fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact inr_notMem_range_gluedDistNode _
    · exact hW' z hz'

private lemma same_component_of_nonDist_walk {u v : GluedVertex n Vk distNodek}
    (W : (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Walk u v)
    (havoid : ∀ z ∈ W.support,
      z ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek))) :
    ∀ {kw₁ kw₂ : Σ k : Fin m, {x : Vk k // x ∉ Set.range (distNodek k)}},
      u = .inr kw₁ → v = .inr kw₂ → kw₁.1 = kw₂.1 := by
  induction W with
  | nil =>
    intro kw₁ kw₂ hu hv
    cases hu.symm.trans hv
    rfl
  | @cons x y t hadj W' ih =>
    intro kw₁ kw₂ hx ht
    have hy_not : y ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek)) :=
      havoid y (by simp [SimpleGraph.Walk.support_cons, W'.start_mem_support])
    cases hy_eq : y with
    | inl p => exact absurd ⟨p, rfl⟩ (hy_eq ▸ hy_not)
    | inr kwy =>
      subst hx
      rw [hy_eq] at hadj
      obtain ⟨hkeq, _⟩ := hadj
      have havoid' : ∀ z ∈ W'.support,
          z ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek)) :=
        fun z hz ↦ havoid z (by simp [SimpleGraph.Walk.support_cons, hz])
      exact hkeq.trans (ih havoid' hy_eq ht)

private lemma exists_constraint_perm
    (hVarG : IsVarColorCompatible P (buildSDG P Vk Gk distNodek varColor reflEdgeColor)
      gluedDistNode varColor)
    (hAnchor : ∀ k : Fin m, ∃ a : Vk k, IsAnchored (Gk k) (distNodek k) a)
    (φ : ColoredGraphAut (buildSDG P Vk Gk distNodek varColor reflEdgeColor)) :
    ∃ τ : Equiv.Perm (Fin m),
      (∀ (k : Fin m) (w : {v : Vk k // v ∉ Set.range (distNodek k)}),
        ∃ w' : {v : Vk (τ k) // v ∉ Set.range (distNodek (τ k))},
          φ (.inr ⟨k, w⟩) = .inr ⟨τ k, w'⟩) ∧
      (∀ (k : Fin m) (w : {v : Vk (τ k) // v ∉ Set.range (distNodek (τ k))}),
        ∃ w' : {v : Vk k // v ∉ Set.range (distNodek k)},
          φ⁻¹ (.inr ⟨τ k, w⟩) = .inr ⟨k, w'⟩) := by
  let G := buildSDG P Vk Gk distNodek varColor reflEdgeColor
  let anch : ∀ k : Fin m, {v : Vk k // v ∉ Set.range (distNodek k)} :=
    fun k ↦ ⟨(hAnchor k).choose, (hAnchor k).choose_spec.1⟩
  have hAnchWalk : ∀ (k : Fin m) (w : {v : Vk k // v ∉ Set.range (distNodek k)}),
      ∃ W : (Gk k).graph.Walk (anch k).1 w.1, ∀ u ∈ W.support, u ∉ Set.range (distNodek k) :=
    fun k w ↦ (hAnchor k).choose_spec.2 w.1 w.2
  have mapInr : ∀ (ψ : ColoredGraphAut G) (k : Fin m)
      (w : {v : Vk k // v ∉ Set.range (distNodek k)}),
      ∃ kw' : Σ k' : Fin m, {v : Vk k' // v ∉ Set.range (distNodek k')},
        ψ (.inr ⟨k, w⟩) = .inr kw' := by
    intro ψ k w
    have hnot := hVarG.aut_maps_nonDist ψ (inr_notMem_range_gluedDistNode ⟨k, w⟩)
    cases hψ : ψ (.inr ⟨k, w⟩) with
    | inl p => exact absurd ⟨p, rfl⟩ (hψ ▸ hnot)
    | inr kw' => exact ⟨kw', rfl⟩
  let compOf : ColoredGraphAut G → Fin m → Fin m :=
    fun ψ k ↦ (mapInr ψ k (anch k)).choose.1
  have compOf_eq : ∀ (ψ : ColoredGraphAut G) (k : Fin m)
      (w : {v : Vk k // v ∉ Set.range (distNodek k)}),
      (mapInr ψ k w).choose.1 = compOf ψ k := by
    intro ψ k w
    obtain ⟨wGk, hwGk⟩ := hAnchWalk k w
    obtain ⟨WG, hWG⟩ := lift_nonDist_walk (P := P) (varColor := varColor)
      (reflEdgeColor := reflEdgeColor) wGk hwGk
    let Wimg := ψ.mapWalk WG
    have hWimg : ∀ z ∈ Wimg.support,
        z ∉ Set.range (gluedDistNode (Vk := Vk) (distNodek := distNodek)) := by
      intro z hz
      rw [ColoredGraphIso.support_mapWalk, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hVarG.aut_maps_nonDist ψ (hWG y hy)
    exact (same_component_of_nonDist_walk Wimg hWimg
      (mapInr ψ k (anch k)).choose_spec (mapInr ψ k w).choose_spec).symm
  have inv_comp : ∀ (ψ : ColoredGraphAut G) (k : Fin m), compOf ψ⁻¹ (compOf ψ k) = k := by
    intro ψ k
    let kw' := (mapInr ψ k (anch k)).choose
    have h1 : ψ (.inr ⟨k, anch k⟩) = .inr kw' := (mapInr ψ k (anch k)).choose_spec
    have h2 : ψ⁻¹ (.inr kw') = .inr ⟨k, anch k⟩ := by rw [← h1]; exact ψ.symm_apply_apply _
    have h4 : (mapInr ψ⁻¹ kw'.1 kw'.2).choose = ⟨k, anch k⟩ :=
      Sum.inr.inj ((mapInr ψ⁻¹ kw'.1 kw'.2).choose_spec.symm.trans h2)
    have h5 := compOf_eq ψ⁻¹ kw'.1 kw'.2
    rw [h4] at h5
    exact h5.symm
  let τ : Equiv.Perm (Fin m) :=
    ⟨compOf φ, compOf φ⁻¹, inv_comp φ, fun k' ↦ by simpa using inv_comp φ⁻¹ k'⟩
  refine ⟨τ, fun k w ↦ ?_, fun k w ↦ ?_⟩
  · let kw' := (mapInr φ k w).choose
    have hkw' : φ (.inr ⟨k, w⟩) = .inr kw' := (mapInr φ k w).choose_spec
    have hk : kw'.1 = τ k := compOf_eq φ k w
    rcases kw' with ⟨k', w'⟩
    dsimp only at hk
    subst hk
    exact ⟨w', hkw'⟩
  · let kw' := (mapInr φ⁻¹ (τ k) w).choose
    have hkw' : φ⁻¹ (.inr ⟨τ k, w⟩) = .inr kw' := (mapInr φ⁻¹ (τ k) w).choose_spec
    have hk : kw'.1 = k := (compOf_eq φ⁻¹ (τ k) w).trans (inv_comp φ k)
    rcases kw' with ⟨k', w'⟩
    dsimp only at hk
    subst hk
    exact ⟨w', hkw'⟩

private lemma restrict_aut_to_constraint_iso
    (hInj : ∀ k : Fin m, Function.Injective (distNodek k))
    (hVar : ∀ k : Fin m,
      IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor)
    (hRefl : ∀ k : Fin m, HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor)
    (φ : ColoredGraphAut (buildSDG P Vk Gk distNodek varColor reflEdgeColor))
    {γ : SignedPerm n}
    (hγ : ∀ p : SignedIdx n, φ (gluedDistNode p) = gluedDistNode (toSignedEquiv γ p))
    (τ : Equiv.Perm (Fin m)) (k : Fin m)
    (hfwdInr : ∀ w : {v : Vk k // v ∉ Set.range (distNodek k)},
      ∃ w' : {v : Vk (τ k) // v ∉ Set.range (distNodek (τ k))},
        φ (.inr ⟨k, w⟩) = .inr ⟨τ k, w'⟩)
    (hbwdInr : ∀ w : {v : Vk (τ k) // v ∉ Set.range (distNodek (τ k))},
      ∃ w' : {v : Vk k // v ∉ Set.range (distNodek k)},
        φ⁻¹ (.inr ⟨τ k, w⟩) = .inr ⟨k, w'⟩) :
    ∃ ψk : ColoredGraphIso (Gk k) (Gk (τ k)),
      ∀ p : SignedIdx n, ψk (distNodek k p) = distNodek (τ k) (toSignedEquiv γ p) := by
  let G := buildSDG P Vk Gk distNodek varColor reflEdgeColor
  have hmem_fwd : ∀ u : Vk k,
      φ (embedConstraintVertex k (hInj k) u) ∈
        Set.range (embedConstraintVertex (τ k) (hInj (τ k))) := by
    intro u
    rcases constraint_vertex_cases distNodek k u with ⟨p, rfl⟩ | hu
    · rw [embedConstraintVertex_distNode k (hInj k) p]
      exact ⟨distNodek (τ k) (toSignedEquiv γ p),
        (embedConstraintVertex_distNode (τ k) (hInj (τ k)) _).trans (hγ p).symm⟩
    · rw [embedConstraintVertex_nonDist k (hInj k) hu]
      obtain ⟨w', hw'⟩ := hfwdInr ⟨u, hu⟩
      exact ⟨w'.1, (embedConstraintVertex_nonDist (τ k) (hInj (τ k)) w'.2).trans hw'.symm⟩
  have hmem_bwd : ∀ v : Vk (τ k),
      φ⁻¹ (embedConstraintVertex (τ k) (hInj (τ k)) v) ∈
        Set.range (embedConstraintVertex k (hInj k)) := by
    intro v
    rcases constraint_vertex_cases distNodek (τ k) v with ⟨q, rfl⟩ | hv
    · rw [embedConstraintVertex_distNode (τ k) (hInj (τ k)) q]
      have hq_inv : φ⁻¹ (gluedDistNode q) = gluedDistNode (toSignedEquiv γ⁻¹ q) := by
        have h1 := hγ (toSignedEquiv γ⁻¹ q)
        rw [toSignedEquiv_inv] at h1 ⊢
        have h2 : toSignedEquiv γ ((toSignedEquiv γ)⁻¹ q) = q :=
          (toSignedEquiv γ).apply_symm_apply q
        rw [h2] at h1
        have h3 := congrArg (fun x ↦ φ⁻¹ x) h1
        simpa using h3.symm
      exact ⟨distNodek k (toSignedEquiv γ⁻¹ q),
        (embedConstraintVertex_distNode k (hInj k) _).trans hq_inv.symm⟩
    · rw [embedConstraintVertex_nonDist (τ k) (hInj (τ k)) hv]
      obtain ⟨w', hw'⟩ := hbwdInr ⟨v, hv⟩
      exact ⟨w'.1, (embedConstraintVertex_nonDist k (hInj k) w'.2).trans hw'.symm⟩
  let f : Vk k → Vk (τ k) := fun u ↦ (hmem_fwd u).choose
  have hf : ∀ u, embedConstraintVertex (τ k) (hInj (τ k)) (f u) =
      φ (embedConstraintVertex k (hInj k) u) := fun u ↦ (hmem_fwd u).choose_spec
  let g : Vk (τ k) → Vk k := fun v ↦ (hmem_bwd v).choose
  have hg : ∀ v, embedConstraintVertex k (hInj k) (g v) =
      φ⁻¹ (embedConstraintVertex (τ k) (hInj (τ k)) v) := fun v ↦ (hmem_bwd v).choose_spec
  have hfg : Function.LeftInverse g f := fun u ↦ by
    apply embedConstraintVertex_injective k (hInj k)
    rw [hg (f u), hf u]
    exact φ.symm_apply_apply _
  have hgf : Function.RightInverse g f := fun v ↦ by
    apply embedConstraintVertex_injective (τ k) (hInj (τ k))
    rw [hf (g v), hg v]
    exact φ.apply_symm_apply _
  let ψk : ColoredGraphIso (Gk k) (Gk (τ k)) :=
    { toEquiv := ⟨f, g, hfg, hgf⟩
      map_adj_iff := fun {u₁ u₂} ↦ by
        change (Gk (τ k)).graph.Adj (f u₁) (f u₂) ↔ (Gk k).graph.Adj u₁ u₂
        rw [← buildSDG_adj_embed_iff (P := P) (varColor := varColor) (τ k)
            (hInj (τ k)) (hRefl (τ k)),
          hf u₁, hf u₂, φ.map_adj_iff,
          buildSDG_adj_embed_iff (P := P) (varColor := varColor) k (hInj k) (hRefl k)]
      map_nodeColor := fun u ↦ by
        change (Gk (τ k)).nodeColor (f u) = (Gk k).nodeColor u
        rw [← buildSDG_nodeColor_embed reflEdgeColor (τ k) (hInj (τ k)) (hVar (τ k)),
          hf u, φ.map_nodeColor,
          buildSDG_nodeColor_embed reflEdgeColor k (hInj k) (hVar k)]
      map_edgeColor := fun {u₁ u₂} hadj ↦ by
        change (Gk (τ k)).edgeColor s(f u₁, f u₂) = (Gk k).edgeColor s(u₁, u₂)
        have hadj' : (Gk (τ k)).graph.Adj (f u₁) (f u₂) := by
          rw [← buildSDG_adj_embed_iff (P := P) (varColor := varColor) (τ k)
              (hInj (τ k)) (hRefl (τ k)),
            hf u₁, hf u₂, φ.map_adj_iff,
            buildSDG_adj_embed_iff (P := P) (varColor := varColor) k (hInj k) (hRefl k)]
          exact hadj
        have hadjG : G.graph.Adj (embedConstraintVertex k (hInj k) u₁)
            (embedConstraintVertex k (hInj k) u₂) :=
          (buildSDG_adj_embed_iff (P := P) (varColor := varColor) k (hInj k)
            (hRefl k) u₁ u₂).mpr hadj
        rw [← buildSDG_edgeColor_embed (P := P) (varColor := varColor) (τ k)
            (hInj (τ k)) (hRefl (τ k)) hadj',
          hf u₁, hf u₂, φ.map_edgeColor hadjG,
          buildSDG_edgeColor_embed (P := P) (varColor := varColor) k (hInj k) (hRefl k) hadj] }
  refine ⟨ψk, fun p ↦ ?_⟩
  apply embedConstraintVertex_injective (τ k) (hInj (τ k))
  change embedConstraintVertex (τ k) (hInj (τ k)) (f (distNodek k p)) = _
  rw [hf, embedConstraintVertex_distNode k (hInj k) p,
    embedConstraintVertex_distNode (τ k) (hInj (τ k)) (toSignedEquiv γ p)]
  exact hγ p

private lemma reachable_embed_of_interior_avoid {k : Fin m}
    (hInj : Function.Injective (distNodek k))
    {u v : Vk k} (w : (Gk k).graph.Walk u v) (hu : u ∉ Set.range (distNodek k))
    (hint : ∀ z ∈ w.support.tail.dropLast, z ∉ Set.range (distNodek k)) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Reachable
      (.inr ⟨k, u, hu⟩) (embedConstraintVertex k hInj v) := by
  induction w with
  | nil => rw [embedConstraintVertex_nonDist k hInj hu]
  | @cons a b c hadj w' ih =>
    cases w' with
    | nil =>
      rcases constraint_vertex_cases distNodek k b with ⟨p, rfl⟩ | hb
      · rw [embedConstraintVertex_distNode k hInj p]
        exact SimpleGraph.Adj.reachable hadj
      · rw [embedConstraintVertex_nonDist k hInj hb]
        exact SimpleGraph.Adj.reachable ⟨rfl, hadj⟩
    | cons hadj₂ w'' =>
      have hne : w''.support ≠ [] := w''.support_ne_nil
      have hdrop : (b :: w''.support).dropLast = b :: w''.support.dropLast :=
        List.dropLast_cons_of_ne_nil hne
      have hb : b ∉ Set.range (distNodek k) := by
        apply hint b
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        rw [hdrop]
        exact List.mem_cons_self
      have hint' : ∀ z ∈ (SimpleGraph.Walk.cons hadj₂ w'').support.tail.dropLast,
          z ∉ Set.range (distNodek k) := by
        intro z hz
        apply hint z
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz ⊢
        rw [hdrop]
        exact List.mem_cons_of_mem b hz
      have hstep : (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Adj
          (.inr ⟨k, a, hu⟩) (.inr ⟨k, b, hb⟩) := ⟨rfl, hadj⟩
      exact hstep.reachable.trans (ih hb hint')

end EmbeddingHelpers

/-- Gluing anchored, variable-color compatible, signed constraint-compatible single-constraint SDGs
satisfying `HasOnlyReflectedVarEdges` on an MINLP `P` with `0 < m` and
`P.IntegralBoundsOnIntVars` yields an SDG (`IsSDGCore`) for `P`. -/
theorem thm_buildSDG {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    {varColor : VarType → NC} {reflEdgeColor : EC}
    (hm : 0 < m)
    (hInt : P.IntegralBoundsOnIntVars)
    (hSDG : ∀ k : Fin m, IsSDGCore (P.singleConstraint k) (Gk k) (distNodek k))
    (hAnchor : ∀ k : Fin m, ∃ a : Vk k, IsAnchored (Gk k) (distNodek k) a)
    (hVar : ∀ k : Fin m,
      IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor)
    (hRefl : ∀ k : Fin m, HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor)
    (hCompat : AreSignedConstraintCompatible P Gk distNodek) :
    IsSDGCore P (buildSDG P Vk Gk distNodek varColor reflEdgeColor) gluedDistNode := by
  have hVarInj : Function.Injective varColor := (hVar ⟨0, hm⟩).varColor_injective
  have hVarG := buildSDG_isVarColorCompatible reflEdgeColor hVarInj hVar
  have hReflG := buildSDG_hasOnlyReflectedVarEdges P Vk Gk distNodek varColor reflEdgeColor
  refine isSDGCore_of_varColorCompatible gluedDistNode_injective hVarG hReflG hInt
    fun φ γ hγ x ↦ ?_
  have hInj : ∀ k : Fin m, Function.Injective (distNodek k) := fun k ↦ (hSDG k).distNode_injective
  obtain ⟨τ, hfwdInr, hbwdInr⟩ := exists_constraint_perm hVarG hAnchor φ
  have hiso : ∀ k : Fin m, ∃ ψk : ColoredGraphIso (Gk k) (Gk (τ k)),
      ∀ p : SignedIdx n, ψk (distNodek k p) = distNodek (τ k) (toSignedEquiv γ p) :=
    fun k ↦ restrict_aut_to_constraint_iso hInj hVar hRefl φ hγ τ k (hfwdInr k) (hbwdInr k)
  refine ⟨fun h k ↦ ?_, fun h k' ↦ ?_⟩
  · obtain ⟨ψk, hψk⟩ := hiso k
    exact (hCompat k (τ k) ψk γ hψk x).mp (h (τ k))
  · let k := τ.symm k'
    obtain ⟨ψk, hψk⟩ := hiso k
    have hstep := (hCompat k (τ k) ψk γ hψk x).mpr (h k)
    simpa [k] using hstep

/-- If `0 < m`, `0 < n`, distinguished variable nodes are pairwise distinct in each `Gk k`, and
every `Gk k` is strongly anchored (`IsStronglyAnchored`), then the glued graph `buildSDG` is
connected. -/
theorem buildSDG_connected {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    {varColor : VarType → NC} {reflEdgeColor : EC}
    (hm : 0 < m) (hn : 0 < n)
    (hInj : ∀ k : Fin m, Function.Injective (distNodek k))
    (hStrongAnchor : ∀ k : Fin m, ∃ a : Vk k, IsStronglyAnchored (Gk k) (distNodek k) a) :
    (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Connected := by
  let p₀ : SignedIdx n := (false, ⟨0, hn⟩)
  let k₀ : Fin m := ⟨0, hm⟩
  have hreach_anch_dist : ∀ (k : Fin m) (p : SignedIdx n),
      (buildSDG P Vk Gk distNodek varColor reflEdgeColor).graph.Reachable
        (.inr ⟨k, (hStrongAnchor k).choose, (hStrongAnchor k).choose_spec.1⟩) (.inl p) := by
    intro k p
    have hne : distNodek k p ≠ (hStrongAnchor k).choose :=
      fun heq ↦ (hStrongAnchor k).choose_spec.1 ⟨p, heq⟩
    obtain ⟨w, hw⟩ := (hStrongAnchor k).choose_spec.2 (distNodek k p) hne
    have hr := reachable_embed_of_interior_avoid (P := P) (varColor := varColor)
      (reflEdgeColor := reflEdgeColor) (hInj k) w (hStrongAnchor k).choose_spec.1 hw
    rwa [embedConstraintVertex_distNode k (hInj k) p] at hr
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl p₀, fun z ↦ ?_⟩
  rcases z with p | ⟨k, w, hw⟩
  · exact (hreach_anch_dist k₀ p₀).symm.trans (hreach_anch_dist k₀ p)
  · have hAnch := (hStrongAnchor k).choose_spec.isAnchored
    obtain ⟨wGk, hwGk⟩ := hAnch.2 w hw
    obtain ⟨WG, _⟩ := lift_nonDist_walk (P := P) (varColor := varColor)
      (reflEdgeColor := reflEdgeColor) wGk hwGk
    exact (hreach_anch_dist k p₀).symm.trans ⟨WG⟩

/-- Connected version of the SDG gluing theorem: when `0 < m`, `0 < n`,
`P.IntegralBoundsOnIntVars`, and each single-constraint SDG `Gk k` is strongly anchored,
variable-color compatible, reflected-edge restricted, and signed constraint compatible, `buildSDG`
is a connected symmetry detection graph (`IsConnectedSDG`) for `P`. -/
theorem thm_buildSDG_connected {P : MINLP n m} {Vk : Fin m → Type*}
    {Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC}
    {distNodek : ∀ k : Fin m, SignedIdx n → Vk k}
    {varColor : VarType → NC} {reflEdgeColor : EC}
    (hm : 0 < m) (hn : 0 < n)
    (hInt : P.IntegralBoundsOnIntVars)
    (hSDG : ∀ k : Fin m, IsSDGCore (P.singleConstraint k) (Gk k) (distNodek k))
    (hStrongAnchor : ∀ k : Fin m, ∃ a : Vk k, IsStronglyAnchored (Gk k) (distNodek k) a)
    (hVar : ∀ k : Fin m,
      IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) varColor)
    (hRefl : ∀ k : Fin m, HasOnlyReflectedVarEdges (Gk k) (distNodek k) reflEdgeColor)
    (hCompat : AreSignedConstraintCompatible P Gk distNodek) :
    IsConnectedSDG P (buildSDG P Vk Gk distNodek varColor reflEdgeColor) gluedDistNode := by
  have hAnchor : ∀ k : Fin m, ∃ a : Vk k, IsAnchored (Gk k) (distNodek k) a :=
    fun k ↦ ⟨(hStrongAnchor k).choose, (hStrongAnchor k).choose_spec.isAnchored⟩
  exact ⟨buildSDG_connected hm hn (fun k ↦ (hSDG k).distNode_injective) hStrongAnchor,
    thm_buildSDG hm hInt hSDG hAnchor hVar hRefl hCompat⟩

end GluingConstruction

end Papers.arxiv_2405_08379
