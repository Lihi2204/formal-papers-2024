module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.GluedSDG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constraint-Compatibility Discrepancies and Intended-Domain SDG Witness

This module formalizes the literal unsigned constraint-compatibility predicate, two continuous-MINLP
counterexamples contrasting unsigned constraint compatibility with alignment-aware signed constraint
compatibility (`AreSignedConstraintCompatible`), and a non-degenerate shifted mixed-integer witness
jointly inhabiting all hypotheses of `thm_buildSDG_connected` with a non-identity induced
reflection symmetry, adapted from Christopher Hojny, *"Detecting and Handling Reflection Symmetries
in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Unsigned constraint-compatibility predicate and counterexamples**
  (`Papers.arxiv_2405_08379`):
  - `ArePaperConstraintCompatible`: unsigned constraint-compatibility predicate requiring
    `P.g k₁ x = P.g k₂ (permAction π x)` for some `π : Equiv.Perm (Fin n)` whenever `Gk k₁` and
    `Gk k₂` admit a color-preserving graph isomorphism.
  - `counterexample_thm_buildSDG_literal`: continuous two-variable LP showing that
    `ArePaperConstraintCompatible` (together with connected, strongly anchored, variable-color
    compatible single-constraint SDGs satisfying `HasOnlyReflectedVarEdges` and
    `MINLP.IntegralBoundsOnIntVars`) does not imply `IsSDGCore` for `buildSDG`.
  - `counterexample_paperConstraintCompatible_signed_constraints`: continuous two-variable LP with
    isomorphic reflected linear constraints `x_0 ≤ 0` and `-x_1 ≤ 0` satisfying
    `AreSignedConstraintCompatible` and `IsSDGCore` on `buildSDG`, yet violating
    `ArePaperConstraintCompatible`.
- **Non-degenerate intended-domain witness** (`Papers.arxiv_2405_08379`):
  - `exists_connected_buildSDG_nontrivial_shifted`: shifted mixed-integer program with nonzero
    reflection centers and nonzero objective whose glued graph `buildSDG` is a connected SDG
    (`IsConnectedSDG`) admitting an automorphism that induces a non-identity reflection symmetry
    moving a feasible integer solution.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 4 (lines 1199–1206), Theorem 4.2 (`\label{thm:buildSDG}`, lines 1208–1260), and
  Section 5.1 (`\label{P1}`–`\label{P3}`, Remark 5.1, lines 1998–2065):
  `ArePaperConstraintCompatible`, `counterexample_thm_buildSDG_literal`,
  `counterexample_paperConstraintCompatible_signed_constraints`,
  `exists_connected_buildSDG_nontrivial_shifted`.

## Formalization Notes

In Section 4 (lines 1203–1206), constraint compatibility of `G_k` and `G_{k'}` is stated as
non-isomorphism or `g_k(x) = g_{k'}(π(x))` for an unsigned permutation `π ∈ S_n`
(`ArePaperConstraintCompatible`), without tying the color-preserving isomorphism `G_k ≃ G_{k'}` to
its induced signed action on the distinguished variable nodes `v^k_i` (`i ∈ [±n]`). On
`min {0 : x_0 ≤ 0, x_1 ≤ 0, x ∈ [-1, 1]^2}`, `counterexample_thm_buildSDG_literal` exhibits
connected, strongly anchored, variable-color compatible single-constraint SDGs satisfying
`HasOnlyReflectedVarEdges` and `ArePaperConstraintCompatible` whose glued graph `buildSDG` admits
the signed automorphism `(0 ↦ -1, 1 ↦ -0)` mapping feasible `(-1, -1)` to infeasible `(1, 1)`.
Conversely, on `min {0 : x_0 ≤ 0, -x_1 ≤ 0, x ∈ [-1, 1]^2}`,
`counterexample_paperConstraintCompatible_signed_constraints` shows that no unsigned permutation
relates `g_0` and `g_1` even though their star-graph SDGs are color-preserving isomorphic and
`buildSDG` satisfies `IsSDGCore` via `AreSignedConstraintCompatible`.
-/

public section

namespace Papers.arxiv_2405_08379

section PaperCompatibilityAndWitnesses

/-- Unsigned constraint-compatibility predicate: for all `k₁, k₂ : Fin m`, if `Gk k₁` and `Gk k₂`
admit any color-preserving graph isomorphism, then there exists an unsigned coordinate permutation
`π : Equiv.Perm (Fin n)` such that `P.g k₁ x = P.g k₂ (permAction π x)` for all `x`. -/
def ArePaperConstraintCompatible {n m : ℕ} {NC EC : Type*} (P : MINLP n m)
    {Vk : Fin m → Type*} (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC) : Prop :=
  ∀ k₁ k₂ : Fin m, Nonempty (ColoredGraphIso (Gk k₁) (Gk k₂)) →
    ∃ π : Equiv.Perm (Fin n), ∀ x : Fin n → ℝ, P.g k₁ x = P.g k₂ (permAction π x)

lemma arePaperConstraintCompatible_def {n m : ℕ} {NC EC : Type*} (P : MINLP n m)
    {Vk : Fin m → Type*} (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC) :
    ArePaperConstraintCompatible P Gk =
      (∀ k₁ k₂ : Fin m, Nonempty (ColoredGraphIso (Gk k₁) (Gk k₂)) →
        ∃ π : Equiv.Perm (Fin n), ∀ x : Fin n → ℝ, P.g k₁ x = P.g k₂ (permAction π x)) :=
  propext Iff.rfl

@[simp, grind =] lemma arePaperConstraintCompatible_iff {n m : ℕ} {NC EC : Type*} (P : MINLP n m)
    {Vk : Fin m → Type*} (Gk : ∀ k : Fin m, ColoredGraph (Vk k) NC EC) :
    ArePaperConstraintCompatible P Gk ↔
      ∀ k₁ k₂ : Fin m, Nonempty (ColoredGraphIso (Gk k₁) (Gk k₂)) →
        ∃ π : Equiv.Perm (Fin n), ∀ x : Fin n → ℝ, P.g k₁ x = P.g k₂ (permAction π x) :=
  Iff.rfl

section StarGraphHelpers

private abbrev StarVertex (n : ℕ) := SignedIdx n ⊕ Unit

private def starDistNode {n : ℕ} (p : SignedIdx n) : StarVertex n := .inl p

private def starAnchor {n : ℕ} : StarVertex n := .inr ()

private def starAdj {n : ℕ} (weights : SignedIdx n → ℤ) :
    StarVertex n → StarVertex n → Prop
  | .inl p, .inl q => q = SignedIdx.neg p
  | .inl p, .inr () => weights p ≠ 0
  | .inr (), .inl p => weights p ≠ 0
  | .inr (), .inr () => False

private lemma starAdj_symm {n : ℕ} (weights : SignedIdx n → ℤ) :
    Std.Symm (starAdj weights) := by
  refine ⟨?_⟩
  rintro (p | ⟨⟩) (q | ⟨⟩) h
  · change p = SignedIdx.neg q
    have hq : q = SignedIdx.neg p := h
    rw [hq, signedIdx_neg_neg]
  · exact h
  · exact h
  · exact h

private lemma starAdj_loopless {n : ℕ} (weights : SignedIdx n → ℤ) :
    Std.Irrefl (starAdj weights) := by
  refine ⟨fun u hu ↦ ?_⟩
  rcases u with p | ⟨⟩
  · have h1 := congrArg Prod.fst hu
    simp only [signedIdx_neg_fst] at h1
    cases p.1 <;> simp at h1
  · exact hu

private def starEdgeColorPair {n : ℕ} (weights : SignedIdx n → ℤ) :
    StarVertex n → StarVertex n → ℤ
  | .inl _, .inl _ => 0
  | .inl p, .inr () => weights p
  | .inr (), .inl p => weights p
  | .inr (), .inr () => 0

private lemma starEdgeColorPair_symm {n : ℕ} (weights : SignedIdx n → ℤ) (u v : StarVertex n) :
    starEdgeColorPair weights u v = starEdgeColorPair weights v u := by
  cases u <;> cases v <;> rfl

private noncomputable def starConstraintGraph {n m : ℕ} (P : MINLP n m)
    (weights : SignedIdx n → ℤ) :
    ColoredGraph (StarVertex n) (Option VarType) ℤ where
  graph :=
    { Adj := starAdj weights
      symm := starAdj_symm weights
      loopless := starAdj_loopless weights }
  nodeColor
    | .inl p => some (P.varType p)
    | .inr () => none
  edgeColor := Sym2.lift ⟨starEdgeColorPair weights, starEdgeColorPair_symm weights⟩

private lemma starConstraintGraph_isVarColorCompatible {n m : ℕ} (P : MINLP n m) (k : Fin m)
    (weights : SignedIdx n → ℤ) :
    IsVarColorCompatible (P.singleConstraint k) (starConstraintGraph P weights)
      starDistNode Option.some := by
  refine ⟨Option.some_injective _, fun p ↦ ?_, fun v hv vt ↦ ?_⟩
  · change some (P.varType p) = some ((P.singleConstraint k).varType p)
    rw [P.singleConstraint_varType k]
  · rcases v with p | ⟨⟩
    · exact absurd ⟨p, rfl⟩ hv
    · rintro ⟨⟩

private lemma starConstraintGraph_hasOnlyReflectedVarEdges {n m : ℕ} (P : MINLP n m)
    (weights : SignedIdx n → ℤ) :
    HasOnlyReflectedVarEdges (starConstraintGraph P weights) starDistNode 0 :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

private lemma starFamily_varColor_and_reflEdges {n m : ℕ} (P : MINLP n m)
    (w : Fin m → SignedIdx n → ℤ) :
    (∀ k : Fin m, IsVarColorCompatible (P.singleConstraint k)
      (starConstraintGraph P (w k)) starDistNode Option.some) ∧
    (∀ k : Fin m, HasOnlyReflectedVarEdges (starConstraintGraph P (w k)) starDistNode 0) :=
  ⟨fun k ↦ starConstraintGraph_isVarColorCompatible P k (w k),
    fun k ↦ starConstraintGraph_hasOnlyReflectedVarEdges P (w k)⟩

private lemma starAnchor_notMem_range {n : ℕ} :
    (starAnchor : StarVertex n) ∉ Set.range starDistNode := by
  rintro ⟨_, ⟨⟩⟩

private lemma starConstraintGraph_isAnchored {n m : ℕ} (P : MINLP n m)
    (weights : SignedIdx n → ℤ) :
    IsAnchored (starConstraintGraph P weights) starDistNode starAnchor := by
  refine ⟨starAnchor_notMem_range, fun v hv ↦ ?_⟩
  rcases v with p | ⟨⟩
  · exact absurd ⟨p, rfl⟩ hv
  · refine ⟨.nil, fun z hz ↦ ?_⟩
    have hz' : z = starAnchor := by simpa [starAnchor] using hz
    exact hz' ▸ starAnchor_notMem_range

private lemma starConstraintGraph_isStronglyAnchored {n m : ℕ} (P : MINLP n m)
    {weights : SignedIdx n → ℤ} (hw : ∀ p : SignedIdx n, weights p ≠ 0) :
    IsStronglyAnchored (starConstraintGraph P weights) starDistNode starAnchor := by
  refine ⟨starAnchor_notMem_range, fun v hv ↦ ?_⟩
  rcases v with p | ⟨⟩
  · have hadj : (starConstraintGraph P weights).graph.Adj starAnchor (.inl p) := hw p
    exact ⟨.cons hadj .nil, fun u hu ↦ by simp at hu⟩
  · exact absurd rfl hv

private lemma starConstraintGraph_iso_weights_eq {n m : ℕ} {P : MINLP n m}
    {w₁ w₂ : SignedIdx n → ℤ}
    (ψ : ColoredGraphIso (starConstraintGraph P w₁) (starConstraintGraph P w₂))
    {γ : SignedPerm n}
    (hψ : ∀ p : SignedIdx n, ψ (starDistNode p) = starDistNode (toSignedEquiv γ p))
    (p : SignedIdx n) :
    w₂ (toSignedEquiv γ p) = w₁ p := by
  have hanch : ψ starAnchor = starAnchor := by
    rcases h : ψ starAnchor with q | ⟨⟩
    · have hcol := ψ.map_nodeColor starAnchor
      rw [h] at hcol
      cases hcol
    · rfl
  by_cases hp : w₁ p = 0
  · have hnot_adj₁ : ¬ (starConstraintGraph P w₁).graph.Adj (.inl p) starAnchor :=
      not_not.mpr hp
    have hnot_adj₂ : ¬ (starConstraintGraph P w₂).graph.Adj
        (ψ (starDistNode p)) (ψ starAnchor) :=
      fun hadj ↦ hnot_adj₁ (ψ.map_adj_iff.mp hadj)
    rw [hψ p, hanch] at hnot_adj₂
    change ¬ w₂ (toSignedEquiv γ p) ≠ 0 at hnot_adj₂
    exact (not_not.mp hnot_adj₂).trans hp.symm
  · have hadj₁ : (starConstraintGraph P w₁).graph.Adj (starDistNode p) starAnchor := hp
    have hedge := ψ.map_edgeColor hadj₁
    rw [hψ p, hanch] at hedge
    exact hedge

private noncomputable def starConstraintGraphIsoOf {n m : ℕ} {P : MINLP n m}
    {w₁ w₂ : SignedIdx n → ℤ} {γ : SignedPerm n}
    (hvt : ∀ p : SignedIdx n, P.varType (toSignedEquiv γ p) = P.varType p)
    (hw : ∀ p : SignedIdx n, w₂ (toSignedEquiv γ p) = w₁ p) :
    ColoredGraphIso (starConstraintGraph P w₁) (starConstraintGraph P w₂) where
  toEquiv := (toSignedEquiv γ).sumCongr (Equiv.refl Unit)
  map_adj_iff {u v} := by
    rcases u with p | ⟨⟩ <;> rcases v with q | ⟨⟩
    · change toSignedEquiv γ q = SignedIdx.neg (toSignedEquiv γ p) ↔ q = SignedIdx.neg p
      have hneg : SignedIdx.neg (toSignedEquiv γ p) = toSignedEquiv γ (SignedIdx.neg p) := by
        rw [signedIdx_neg_def, signedIdx_neg_def, toSignedEquiv_neg]
      rw [hneg]
      exact (toSignedEquiv γ).injective.eq_iff
    · change w₂ (toSignedEquiv γ p) ≠ 0 ↔ w₁ p ≠ 0
      rw [hw p]
    · change w₂ (toSignedEquiv γ q) ≠ 0 ↔ w₁ q ≠ 0
      rw [hw q]
    · exact Iff.rfl
  map_nodeColor
    | .inl p => congrArg some (hvt p)
    | .inr () => rfl
  map_edgeColor {u v} _ := by
    rcases u with p | ⟨⟩ <;> rcases v with q | ⟨⟩
    · rfl
    · exact hw p
    · exact hw q
    · rfl

private noncomputable def starGluedSwapAut {n : ℕ} (P : MINLP n 2)
    (w : Fin 2 → SignedIdx n → ℤ) {γ : SignedPerm n}
    (hγ_inv : γ * γ = 1)
    (hvt : ∀ p : SignedIdx n, P.varType (toSignedEquiv γ p) = P.varType p)
    (hw01 : ∀ p : SignedIdx n, w 1 (toSignedEquiv γ p) = w 0 p)
    (hw10 : ∀ p : SignedIdx n, w 0 (toSignedEquiv γ p) = w 1 p) :
    ColoredGraphAut (buildSDG P (fun _ : Fin 2 ↦ StarVertex n)
      (fun k ↦ starConstraintGraph P (w k)) (fun _ ↦ starDistNode) Option.some 0) where
  toEquiv :=
    { toFun
        | .inl p => .inl (toSignedEquiv γ p)
        | .inr ⟨k, u⟩ => .inr ⟨Equiv.swap 0 1 k, u⟩
      invFun
        | .inl p => .inl (toSignedEquiv γ p)
        | .inr ⟨k, u⟩ => .inr ⟨Equiv.swap 0 1 k, u⟩
      left_inv v := by
        rcases v with p | ⟨k, u⟩
        · have hsq : toSignedEquiv (γ * γ) p = p := by simp [hγ_inv]
          rw [toSignedEquiv_mul] at hsq
          exact congrArg Sum.inl hsq
        · simp
      right_inv v := by
        rcases v with p | ⟨k, u⟩
        · have hsq : toSignedEquiv (γ * γ) p = p := by simp [hγ_inv]
          rw [toSignedEquiv_mul] at hsq
          exact congrArg Sum.inl hsq
        · simp }
  map_adj_iff {u v} := by
    have hw_swap : ∀ (k : Fin 2) (p : SignedIdx n),
        w (Equiv.swap 0 1 k) (toSignedEquiv γ p) = w k p := by
      intro k p
      fin_cases k
      · exact hw01 p
      · exact hw10 p
    rcases u with p | ⟨k₁, ⟨u₁ | ⟨⟩, hu₁⟩⟩
    · rcases v with q | ⟨k, ⟨u₀ | ⟨⟩, hu⟩⟩
      · change toSignedEquiv γ q = SignedIdx.neg (toSignedEquiv γ p) ↔ q = SignedIdx.neg p
        have hneg : SignedIdx.neg (toSignedEquiv γ p) = toSignedEquiv γ (SignedIdx.neg p) := by
          rw [signedIdx_neg_def, signedIdx_neg_def, toSignedEquiv_neg]
        rw [hneg]
        exact (toSignedEquiv γ).injective.eq_iff
      · exact absurd ⟨u₀, rfl⟩ hu
      · change w (Equiv.swap 0 1 k) (toSignedEquiv γ p) ≠ 0 ↔ w k p ≠ 0
        rw [hw_swap k p]
    · exact absurd ⟨u₁, rfl⟩ hu₁
    · rcases v with q | ⟨k₂, ⟨u₂ | ⟨⟩, hu₂⟩⟩
      · change w (Equiv.swap 0 1 k₁) (toSignedEquiv γ q) ≠ 0 ↔ w k₁ q ≠ 0
        rw [hw_swap k₁ q]
      · exact absurd ⟨u₂, rfl⟩ hu₂
      · simp only [buildSDG_adj_inr_inr]
        refine ⟨?_, ?_⟩
        · rintro ⟨hswap, hf⟩
          have hk : k₁ = k₂ := (Equiv.swap (0 : Fin 2) 1).injective hswap
          subst hk
          exact False.elim hf
        · rintro ⟨rfl, hf⟩; exact False.elim hf
  map_nodeColor v := by
    rcases v with p | ⟨_, ⟨u₀ | ⟨⟩, hu⟩⟩
    · exact congrArg some (hvt p)
    · exact absurd ⟨u₀, rfl⟩ hu
    · rfl
  map_edgeColor {u v} hadj := by
    have hw_swap : ∀ (k : Fin 2) (p : SignedIdx n),
        w (Equiv.swap 0 1 k) (toSignedEquiv γ p) = w k p := by
      intro k p
      fin_cases k
      · exact hw01 p
      · exact hw10 p
    rcases u with p | ⟨k₁, ⟨u₁ | ⟨⟩, hu₁⟩⟩
    · rcases v with q | ⟨k, ⟨u₀ | ⟨⟩, hu⟩⟩
      · rfl
      · exact absurd ⟨u₀, rfl⟩ hu
      · exact hw_swap k p
    · exact absurd ⟨u₁, rfl⟩ hu₁
    · rcases v with q | ⟨k₂, ⟨u₂ | ⟨⟩, hu₂⟩⟩
      · exact hw_swap k₁ q
      · exact absurd ⟨u₂, rfl⟩ hu₂
      · obtain ⟨rfl, hadj'⟩ := hadj
        exact False.elim hadj'

private def swapNegPerm2 : SignedPerm 2 := ⟨Equiv.swap 0 1, fun _ ↦ true⟩

private lemma swapNegPerm2_mul_self : swapNegPerm2 * swapNegPerm2 = 1 := by
  ext i <;> fin_cases i <;> decide

private lemma swapNegPerm2_ne_one : swapNegPerm2 ≠ 1 := by
  intro h
  have h0 := congrArg (fun a : SignedPerm 2 ↦ a.perm 0) h
  simp [swapNegPerm2] at h0

private lemma signedPerm_eq_of_star_weights_inj {n : ℕ} {w₁ w₂ : SignedIdx n → ℤ}
    {γ γ₀ : SignedPerm n} (hinj : Function.Injective w₂)
    (heq : ∀ p : SignedIdx n, w₂ (toSignedEquiv γ p) = w₁ p)
    (h0 : ∀ p : SignedIdx n, w₂ (toSignedEquiv γ₀ p) = w₁ p) :
    γ = γ₀ := by
  apply equivSignedBijection.injective
  ext p : 2
  change toSignedEquiv γ p = toSignedEquiv γ₀ p
  exact hinj ((heq p).trans (h0 p).symm)

private lemma integralBoundsOnIntVars_of_empty {n m : ℕ} {P : MINLP n m}
    (h : P.intVars = ∅) : P.IntegralBoundsOnIntVars := by
  rw [P.integralBoundsOnIntVars_iff, h]
  intro _ hi
  exact False.elim hi

private lemma boxBoxCenter_eq_zero {m : ℕ} (cVec : Fin 2 → ℝ) (gFn : Fin m → (Fin 2 → ℝ) → ℝ) :
    let P : MINLP 2 m :=
      { c := cVec, g := gFn, lower := fun _ ↦ ((-1 : ℝ) : WithBot ℝ),
        upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ), intVars := ∅ }
    ∀ i : Fin 2, P.center i = 0 := by
  intro P i
  have h := P.center_coe_coe (i := i) (a := -1) (b := 1) rfl rfl
  linarith

private lemma boxZeroObj_varType_eq {m : ℕ} (gFn : Fin m → (Fin 2 → ℝ) → ℝ) :
    let P : MINLP 2 m :=
      { c := fun _ ↦ 0, g := gFn, lower := fun _ ↦ ((-1 : ℝ) : WithBot ℝ),
        upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ), intVars := ∅ }
    ∀ p q : SignedIdx 2, P.varType p = P.varType q := by
  intro P p q
  have hc : ∀ i : Fin 2, P.center i = 0 := boxBoxCenter_eq_zero (fun _ ↦ 0) gFn
  have hzero : ∀ r : SignedIdx 2,
      P.varType r = ⟨((-1 : ℝ) : WithBot ℝ), ((1 : ℝ) : WithTop ℝ), 0, False⟩ := by
    rintro ⟨b, i⟩
    have hci := hc i
    cases b
    · simp only [MINLP.varType_false, P, hci, subBot_coe, subTop_coe]; ext <;> norm_num
    · simp only [MINLP.varType_true, P, hci, reflUpperToBot_coe, reflLowerToTop_coe]
      ext <;> norm_num
  rw [hzero p, hzero q]

private def counterexampleLiteralWeights : Fin 2 → SignedIdx 2 → ℤ
  | 0, (false, 0) => 1
  | 0, (true, 0) => 2
  | 0, (false, 1) => 3
  | 0, (true, 1) => 4
  | 1, (false, 0) => 4
  | 1, (true, 0) => 3
  | 1, (false, 1) => 2
  | 1, (true, 1) => 1

private def counterexampleSignedWeights : Fin 2 → SignedIdx 2 → ℤ
  | 0, (false, 0) => 1
  | 0, (true, 0) => -1
  | 0, (_, 1) => 0
  | 1, (_, 0) => 0
  | 1, (false, 1) => -1
  | 1, (true, 1) => 1

private def shiftedWitnessWeights : Fin 2 → SignedIdx 2 → ℤ
  | 0, (false, 0) => 1
  | 0, (true, 0) => -1
  | 0, (false, 1) => 2
  | 0, (true, 1) => -2
  | 1, (false, 0) => -2
  | 1, (true, 0) => 2
  | 1, (false, 1) => -1
  | 1, (true, 1) => 1

end StarGraphHelpers

/-- Counterexample on the continuous two-variable LP `min {0 : x_0 ≤ 0, x_1 ≤ 0, x ∈ [-1, 1]^2}`
showing that the unsigned `ArePaperConstraintCompatible` hypothesis is insufficient for `buildSDG`
to be an SDG: there exist connected, strongly anchored, variable-color compatible single-constraint
SDGs `Gk` satisfying `HasOnlyReflectedVarEdges` and `ArePaperConstraintCompatible`, yet `buildSDG`
is not an SDG (`¬ IsSDGCore`) because it admits an automorphism inducing `(0 ↦ -1, 1 ↦ -0)`, which
maps feasible `(-1, -1)` to infeasible `(1, 1)`. -/
theorem counterexample_thm_buildSDG_literal :
    ∃ (P : MINLP 2 2) (Vk : Fin 2 → Type)
      (Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ)
      (distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k),
      P.intVars = ∅ ∧ P.IntegralBoundsOnIntVars ∧
      (∀ k : Fin 2, IsConnectedSDG (P.singleConstraint k) (Gk k) (distNodek k)) ∧
      (∀ k : Fin 2, ∃ a : Vk k, IsStronglyAnchored (Gk k) (distNodek k) a) ∧
      (∀ k : Fin 2,
        IsVarColorCompatible (P.singleConstraint k) (Gk k) (distNodek k) Option.some) ∧
      (∀ k : Fin 2, HasOnlyReflectedVarEdges (Gk k) (distNodek k) 0) ∧
      ArePaperConstraintCompatible P Gk ∧
      ¬ IsSDGCore P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode := by
  let P : MINLP 2 2 :=
    { c := fun _ ↦ 0
      g := ![fun x ↦ x 0, fun x ↦ x 1]
      lower := fun _ ↦ ((-1 : ℝ) : WithBot ℝ)
      upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ)
      intVars := ∅ }
  let w := counterexampleLiteralWeights
  let Vk : Fin 2 → Type := fun _ ↦ StarVertex 2
  let Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ :=
    fun k ↦ starConstraintGraph P (w k)
  let distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k := fun _ ↦ starDistNode
  have hInt : P.IntegralBoundsOnIntVars := integralBoundsOnIntVars_of_empty rfl
  have hw_nz : ∀ (k : Fin 2) (p : SignedIdx 2), w k p ≠ 0 := by
    intro k ⟨b, i⟩
    fin_cases k <;> fin_cases i <;> cases b <;> decide
  have hw_inj : ∀ k : Fin 2, Function.Injective (w k) := by
    intro k ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;>
      first | rfl | (exfalso; revert heq; decide)
  have hStrong : ∀ k : Fin 2, ∃ a : Vk k, IsStronglyAnchored (Gk k) (distNodek k) a :=
    fun k ↦ ⟨starAnchor, starConstraintGraph_isStronglyAnchored P (hw_nz k)⟩
  obtain ⟨hVar, hRefl⟩ := starFamily_varColor_and_reflEdges P w
  have hSDG : ∀ k : Fin 2, IsConnectedSDG (P.singleConstraint k) (Gk k) (distNodek k) := by
    intro k
    refine ⟨(hStrong k).choose_spec.connected, ?_⟩
    have hIntk : (P.singleConstraint k).IntegralBoundsOnIntVars :=
      integralBoundsOnIntVars_of_empty rfl
    refine isSDGCore_of_varColorCompatible Sum.inl_injective (hVar k) (hRefl k) hIntk
      fun ψ γ hγ x ↦ ?_
    have hγ_one : γ = 1 :=
      signedPerm_eq_of_star_weights_inj (hw_inj k) (starConstraintGraph_iso_weights_eq ψ hγ)
        (fun _ ↦ by simp)
    subst hγ_one
    simp
  have hPaper : ArePaperConstraintCompatible P Gk := by
    intro k₁ k₂ _
    fin_cases k₁ <;> fin_cases k₂
    · exact ⟨1, fun x ↦ by simp⟩
    · refine ⟨Equiv.swap 0 1, fun x ↦ ?_⟩
      change x 0 = x ((Equiv.swap (0 : Fin 2) 1)⁻¹ 1)
      simp
    · refine ⟨Equiv.swap 0 1, fun x ↦ ?_⟩
      change x 1 = x ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0)
      simp
    · exact ⟨1, fun x ↦ by simp⟩
  have hvt_all : ∀ p : SignedIdx 2, P.varType (toSignedEquiv swapNegPerm2 p) = P.varType p :=
    fun _ ↦ boxZeroObj_varType_eq ![fun x ↦ x 0, fun x ↦ x 1] _ _
  have hw01 : ∀ p : SignedIdx 2, w 1 (toSignedEquiv swapNegPerm2 p) = w 0 p := by
    rintro ⟨b, i⟩; fin_cases i <;> cases b <;> rfl
  have hw10 : ∀ p : SignedIdx 2, w 0 (toSignedEquiv swapNegPerm2 p) = w 1 p := by
    rintro ⟨b, i⟩; fin_cases i <;> cases b <;> rfl
  let φ := starGluedSwapAut P w swapNegPerm2_mul_self hvt_all hw01 hw10
  have hNotSDG : ¬ IsSDGCore P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode := by
    intro hCore
    have hsym : P.IsReflectionSymmetry swapNegPerm2 :=
      hCore.aut_induces_reflectionSymmetry φ fun _ ↦ rfl
    let x : Fin 2 → ℝ := fun _ ↦ -1
    have hx_feas : P.IsFeasible x := by
      rw [P.isFeasible_iff]
      refine ⟨fun k ↦ ?_, fun _ ↦ ⟨WithBot.coe_le_coe.mpr le_rfl,
        WithTop.coe_le_coe.mpr (by norm_num)⟩, fun _ hi ↦ False.elim hi⟩
      fin_cases k <;> simp [P, x]
    have hrx_feas : P.IsFeasible (reflAction P.center swapNegPerm2 x) :=
      ((P.isReflectionSymmetry_iff swapNegPerm2).mp hsym).1 x |>.mpr hx_feas
    have hc : ∀ i : Fin 2, P.center i = 0 :=
      boxBoxCenter_eq_zero (fun _ ↦ 0) ![fun y ↦ y 0, fun y ↦ y 1]
    have hrx0 : reflAction P.center swapNegPerm2 x 0 = 1 := by
      have hp1 : swapNegPerm2.perm 1 = 0 := by decide
      have hs1 : swapNegPerm2.sign 1 = true := rfl
      have h0 := reflAction_apply_perm P.center swapNegPerm2 x 1
      rw [hp1, hs1, hc 0, hc 1] at h0
      simp only [↓reduceIte, x] at h0
      linarith
    have hg0 : P.g 0 (reflAction P.center swapNegPerm2 x) ≤ 0 :=
      ((P.isFeasible_iff _).mp hrx_feas).1 0
    change reflAction P.center swapNegPerm2 x 0 ≤ 0 at hg0
    linarith
  exact ⟨P, Vk, Gk, distNodek, rfl, hInt, hSDG, hStrong, hVar, hRefl, hPaper, hNotSDG⟩

/-- Counterexample on the continuous two-variable LP `min {0 : x_0 ≤ 0, -x_1 ≤ 0, x ∈ [-1, 1]^2}`
showing that isomorphic single-constraint SDGs for reflected constraints satisfy
`AreSignedConstraintCompatible` (so `buildSDG` is a valid SDG by `thm_buildSDG`) yet violate the
unsigned `ArePaperConstraintCompatible` predicate because no unsigned coordinate permutation
`π : Equiv.Perm (Fin 2)` satisfies `x_0 = -(permAction π x)_1` for all `x`. -/
theorem counterexample_paperConstraintCompatible_signed_constraints :
    ∃ (P : MINLP 2 2) (Vk : Fin 2 → Type)
      (Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ)
      (distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k),
      P.intVars = ∅ ∧ P.IntegralBoundsOnIntVars ∧
      Nonempty (ColoredGraphIso (Gk 0) (Gk 1)) ∧
      (¬ ∃ π : Equiv.Perm (Fin 2), ∀ x : Fin 2 → ℝ, P.g 0 x = P.g 1 (permAction π x)) ∧
      ¬ ArePaperConstraintCompatible P Gk ∧
      AreSignedConstraintCompatible P Gk distNodek ∧
      IsSDGCore P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode := by
  let P : MINLP 2 2 :=
    { c := fun _ ↦ 0
      g := ![fun x ↦ x 0, fun x ↦ -x 1]
      lower := fun _ ↦ ((-1 : ℝ) : WithBot ℝ)
      upper := fun _ ↦ ((1 : ℝ) : WithTop ℝ)
      intVars := ∅ }
  let w := counterexampleSignedWeights
  let Vk : Fin 2 → Type := fun _ ↦ StarVertex 2
  let Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ :=
    fun k ↦ starConstraintGraph P (w k)
  let distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k := fun _ ↦ starDistNode
  have hInt : P.IntegralBoundsOnIntVars := integralBoundsOnIntVars_of_empty rfl
  have hc : ∀ i : Fin 2, P.center i = 0 :=
    boxBoxCenter_eq_zero (fun _ ↦ 0) ![fun x ↦ x 0, fun x ↦ -x 1]
  have hvt_all : ∀ p : SignedIdx 2, P.varType (toSignedEquiv swapNegPerm2 p) = P.varType p :=
    fun _ ↦ boxZeroObj_varType_eq ![fun x ↦ x 0, fun x ↦ -x 1] _ _
  have hw01 : ∀ p : SignedIdx 2, w 1 (toSignedEquiv swapNegPerm2 p) = w 0 p := by
    rintro ⟨b, i⟩; fin_cases i <;> cases b <;> rfl
  have hiso01 : Nonempty (ColoredGraphIso (Gk 0) (Gk 1)) :=
    ⟨starConstraintGraphIsoOf hvt_all hw01⟩
  have hno_perm : ¬ ∃ π : Equiv.Perm (Fin 2),
      ∀ x : Fin 2 → ℝ, P.g 0 x = P.g 1 (permAction π x) := by
    rintro ⟨π, hπ⟩
    have h1 := hπ (fun _ ↦ 1)
    simp [P] at h1
    linarith
  have hnot_paper : ¬ ArePaperConstraintCompatible P Gk :=
    fun h ↦ hno_perm (h 0 1 hiso01)
  have hSigned : AreSignedConstraintCompatible P Gk distNodek := by
    apply areSignedConstraintCompatible_of_eq
    intro k₁ k₂ ψ γ hψ x
    have hweq : ∀ p : SignedIdx 2, w k₂ (toSignedEquiv γ p) = w k₁ p :=
      starConstraintGraph_iso_weights_eq ψ hψ
    have huniq0 : ∀ q : SignedIdx 2, w 0 q = 1 → q = (false, 0) := by
      rintro ⟨b, i⟩ hq
      fin_cases i <;> cases b <;> first | rfl | (exfalso; revert hq; decide)
    have huniq1 : ∀ q : SignedIdx 2, w 1 q = 1 → q = (true, 1) := by
      rintro ⟨b, i⟩ hq
      fin_cases i <;> cases b <;> first | rfl | (exfalso; revert hq; decide)
    fin_cases k₁ <;> fin_cases k₂
    · have hq := huniq0 _ (hweq (false, 0))
      have hp : γ.perm 0 = 0 := congrArg Prod.snd hq
      have hs : γ.sign 0 = false := by simpa using congrArg Prod.fst hq
      have hr := reflAction_apply_perm P.center γ x 0
      rw [hp, hs, hc 0] at hr
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      change reflAction P.center γ x 0 = x 0
      linarith
    · have hq := huniq1 _ (hweq (false, 0))
      have hp : γ.perm 0 = 1 := congrArg Prod.snd hq
      have hs : γ.sign 0 = true := by simpa using congrArg Prod.fst hq
      have hr := reflAction_apply_perm P.center γ x 0
      rw [hp, hs, hc 0, hc 1] at hr
      simp only [↓reduceIte] at hr
      change -reflAction P.center γ x 1 = x 0
      linarith
    · have hq := huniq0 _ (hweq (true, 1))
      have hp : γ.perm 1 = 0 := congrArg Prod.snd hq
      have hs' : γ.sign 1 = true := by simpa using congrArg Prod.fst hq
      have hr := reflAction_apply_perm P.center γ x 1
      rw [hp, hs', hc 0, hc 1] at hr
      simp only [↓reduceIte] at hr
      change reflAction P.center γ x 0 = -x 1
      linarith
    · have hq := huniq1 _ (hweq (true, 1))
      have hp : γ.perm 1 = 1 := congrArg Prod.snd hq
      have hs' : γ.sign 1 = false := by simpa using congrArg Prod.fst hq
      have hr := reflAction_apply_perm P.center γ x 1
      rw [hp, hs', hc 1] at hr
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      change -reflAction P.center γ x 1 = -x 1
      linarith
  obtain ⟨hVar, hRefl⟩ := starFamily_varColor_and_reflEdges P w
  have hSDGk : ∀ k : Fin 2, IsSDGCore (P.singleConstraint k) (Gk k) (distNodek k) :=
    fun k ↦ isSDGCore_singleConstraint_of_compat hInt hSigned k Sum.inl_injective (hVar k) (hRefl k)
  have hAnchor : ∀ k : Fin 2, ∃ a : Vk k, IsAnchored (Gk k) (distNodek k) a :=
    fun k ↦ ⟨starAnchor, starConstraintGraph_isAnchored P (w k)⟩
  have hGlued : IsSDGCore P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode :=
    thm_buildSDG (by decide) hInt hSDGk hAnchor hVar hRefl hSigned
  exact ⟨P, Vk, Gk, distNodek, rfl, hInt, hiso01, hno_perm, hnot_paper, hSigned, hGlued⟩

/-- Non-degenerate intended-domain witness for `thm_buildSDG_connected`: a two-variable,
two-constraint mixed-integer program (`x_0 ∈ [1, 3] ∩ ℤ`, `x_1 ∈ [-3, -1] ∩ ℤ`) with nonzero
reflection centers `(2, -2)` and nonzero objective `x_0 - x_1`, equipped with strongly anchored,
variable-color compatible, signed constraint-compatible SDGs whose glued graph `buildSDG` is a
connected SDG admitting a color-preserving automorphism that induces a non-identity reflection
symmetry moving a feasible integer solution. -/
theorem exists_connected_buildSDG_nontrivial_shifted :
    ∃ (P : MINLP 2 2) (Vk : Fin 2 → Type)
      (Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ)
      (distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k)
      (hConnSDG : IsConnectedSDG P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode)
      (φ : ColoredGraphAut (buildSDG P Vk Gk distNodek Option.some 0))
      (x : Fin 2 → ℝ),
      P.intVars.Nonempty ∧ P.center ≠ 0 ∧ P.IntegralBoundsOnIntVars ∧
      hConnSDG.isSDGCore.inducedSignedPerm φ ≠ 1 ∧
      P.IsFeasible x ∧
      reflAction P.center (hConnSDG.isSDGCore.inducedSignedPerm φ) x ≠ x := by
  let P : MINLP 2 2 :=
    { c := ![1, -1]
      g := ![fun x ↦ (x 0 - 2) + 2 * (x 1 + 2) - 1,
             fun x ↦ -(x 1 + 2) - 2 * (x 0 - 2) - 1]
      lower := ![((1 : ℝ) : WithBot ℝ), ((-3 : ℝ) : WithBot ℝ)]
      upper := ![((3 : ℝ) : WithTop ℝ), ((-1 : ℝ) : WithTop ℝ)]
      intVars := Set.univ }
  let w := shiftedWitnessWeights
  let Vk : Fin 2 → Type := fun _ ↦ StarVertex 2
  let Gk : ∀ k : Fin 2, ColoredGraph (Vk k) (Option VarType) ℤ :=
    fun k ↦ starConstraintGraph P (w k)
  let distNodek : ∀ k : Fin 2, SignedIdx 2 → Vk k := fun _ ↦ starDistNode
  have hc0 : P.center 0 = 2 := by
    have h := P.center_coe_coe (i := 0) (a := 1) (b := 3) (by simp [P]) (by simp [P])
    linarith
  have hc1 : P.center 1 = -2 := by
    have h := P.center_coe_coe (i := 1) (a := -3) (b := -1) (by simp [P]) (by simp [P])
    linarith
  have hcenter_ne : P.center ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [hc0] at h0
  have hInt : P.IntegralBoundsOnIntVars := by
    rw [P.integralBoundsOnIntVars_iff]
    intro i _
    fin_cases i
    · constructor <;> intro a ha
      · have ha' : (1 : ℝ) = a := WithBot.coe_injective ha
        exact ⟨1, by norm_num [← ha']⟩
      · have ha' : (3 : ℝ) = a := WithTop.coe_injective ha
        exact ⟨3, by norm_num [← ha']⟩
    · constructor <;> intro a ha
      · have ha' : (-3 : ℝ) = a := WithBot.coe_injective ha
        exact ⟨-3, by norm_num [← ha']⟩
      · have ha' : (-1 : ℝ) = a := WithTop.coe_injective ha
        exact ⟨-1, by norm_num [← ha']⟩
  have hw_nz : ∀ (k : Fin 2) (p : SignedIdx 2), w k p ≠ 0 := by
    intro k ⟨b, i⟩; fin_cases k <;> fin_cases i <;> cases b <;> decide
  have hw_inj : ∀ k : Fin 2, Function.Injective (w k) := by
    intro k ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;>
      first | rfl | (exfalso; revert heq; decide)
  have hw01 : ∀ p : SignedIdx 2, w 1 (toSignedEquiv swapNegPerm2 p) = w 0 p := by
    rintro ⟨b, i⟩; fin_cases i <;> cases b <;> rfl
  have hw10 : ∀ p : SignedIdx 2, w 0 (toSignedEquiv swapNegPerm2 p) = w 1 p := by
    rintro ⟨b, i⟩; fin_cases i <;> cases b <;> rfl
  have hvt_swap : ∀ p : SignedIdx 2, P.varType (toSignedEquiv swapNegPerm2 p) = P.varType p := by
    have hvt01 : P.varType (true, 1) = P.varType (false, 0) := by
      simp only [MINLP.varType_true, MINLP.varType_false, P, Matrix.cons_val_zero,
        Matrix.cons_val_one, hc0, hc1, reflUpperToBot_coe, reflLowerToTop_coe, subBot_coe,
        subTop_coe]
      ext <;> norm_num
    have hvt10 : P.varType (true, 0) = P.varType (false, 1) := by
      simp only [MINLP.varType_true, MINLP.varType_false, P, Matrix.cons_val_zero,
        Matrix.cons_val_one, hc0, hc1, reflUpperToBot_coe, reflLowerToTop_coe, subBot_coe,
        subTop_coe]
      ext <;> norm_num
    rintro ⟨b, i⟩
    fin_cases i <;> cases b
    · exact hvt01
    · exact hvt10.symm
    · exact hvt10
    · exact hvt01.symm
  have hrx_swap : ∀ v : Fin 2 → ℝ,
      reflAction P.center swapNegPerm2 v 0 = -v 1 ∧
        reflAction P.center swapNegPerm2 v 1 = -v 0 := by
    intro v
    have hp0 : swapNegPerm2.perm 0 = 1 := by decide
    have hp1 : swapNegPerm2.perm 1 = 0 := by decide
    have hs0 : swapNegPerm2.sign 0 = true := rfl
    have hs1 : swapNegPerm2.sign 1 = true := rfl
    have r0 := reflAction_apply_perm P.center swapNegPerm2 v 1
    have r1 := reflAction_apply_perm P.center swapNegPerm2 v 0
    rw [hp1, hs1, hc0, hc1] at r0
    rw [hp0, hs0, hc1, hc0] at r1
    simp only [↓reduceIte] at r0 r1
    exact ⟨by linarith, by linarith⟩
  have hSigned : AreSignedConstraintCompatible P Gk distNodek := by
    apply areSignedConstraintCompatible_of_eq
    intro k₁ k₂ ψ γ hψ v
    have hweq : ∀ p : SignedIdx 2, w k₂ (toSignedEquiv γ p) = w k₁ p :=
      starConstraintGraph_iso_weights_eq ψ hψ
    fin_cases k₁ <;> fin_cases k₂
    · have hγ_eq : γ = 1 :=
        signedPerm_eq_of_star_weights_inj (hw_inj 0) hweq (fun _ ↦ by simp)
      subst hγ_eq; simp
    · have hγ_eq : γ = swapNegPerm2 :=
        signedPerm_eq_of_star_weights_inj (hw_inj 1) hweq hw01
      subst hγ_eq
      obtain ⟨r0, r1⟩ := hrx_swap v
      change -(reflAction P.center swapNegPerm2 v 1 + 2) -
          2 * (reflAction P.center swapNegPerm2 v 0 - 2) - 1 =
        (v 0 - 2) + 2 * (v 1 + 2) - 1
      rw [r0, r1]; ring
    · have hγ_eq : γ = swapNegPerm2 :=
        signedPerm_eq_of_star_weights_inj (hw_inj 0) hweq hw10
      subst hγ_eq
      obtain ⟨r0, r1⟩ := hrx_swap v
      change (reflAction P.center swapNegPerm2 v 0 - 2) +
          2 * (reflAction P.center swapNegPerm2 v 1 + 2) - 1 =
        -(v 1 + 2) - 2 * (v 0 - 2) - 1
      rw [r0, r1]; ring
    · have hγ_eq : γ = 1 :=
        signedPerm_eq_of_star_weights_inj (hw_inj 1) hweq (fun _ ↦ by simp)
      subst hγ_eq; simp
  have hStrong : ∀ k : Fin 2, ∃ a : Vk k, IsStronglyAnchored (Gk k) (distNodek k) a :=
    fun k ↦ ⟨starAnchor, starConstraintGraph_isStronglyAnchored P (hw_nz k)⟩
  obtain ⟨hVar, hRefl⟩ := starFamily_varColor_and_reflEdges P w
  have hSDGk : ∀ k : Fin 2, IsSDGCore (P.singleConstraint k) (Gk k) (distNodek k) :=
    fun k ↦ isSDGCore_singleConstraint_of_compat hInt hSigned k Sum.inl_injective (hVar k) (hRefl k)
  let hConnSDG : IsConnectedSDG P (buildSDG P Vk Gk distNodek Option.some 0) gluedDistNode :=
    thm_buildSDG_connected (by decide) (by decide) hInt hSDGk hStrong hVar hRefl hSigned
  let φ := starGluedSwapAut P w swapNegPerm2_mul_self hvt_swap hw01 hw10
  have hφ_perm : hConnSDG.isSDGCore.inducedSignedPerm φ = swapNegPerm2 :=
    (hConnSDG.isSDGCore.eq_inducedSignedPerm_of_map_distNode φ fun _ ↦ rfl).symm
  let x : Fin 2 → ℝ := ![2, -3]
  have hx_feas : P.IsFeasible x := by
    rw [P.isFeasible_iff]
    refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases k
      · change ((2 : ℝ) - 2) + 2 * (-3 + 2) - 1 ≤ 0; norm_num
      · change -((-3 : ℝ) + 2) - 2 * (2 - 2) - 1 ≤ 0; norm_num
    · fin_cases i
      · exact ⟨WithBot.coe_le_coe.mpr (by norm_num [x]), WithTop.coe_le_coe.mpr (by norm_num [x])⟩
      · exact ⟨WithBot.coe_le_coe.mpr (by norm_num [x]), WithTop.coe_le_coe.mpr (by norm_num [x])⟩
    · fin_cases i
      · exact ⟨2, by simp [x]⟩
      · exact ⟨-3, by simp [x]⟩
  have hx_move : reflAction P.center (hConnSDG.isSDGCore.inducedSignedPerm φ) x ≠ x := by
    rw [hφ_perm]
    intro heq
    have h0 := congrFun heq 0
    rw [(hrx_swap x).1] at h0
    simp [x] at h0
  exact ⟨P, Vk, Gk, distNodek, hConnSDG, φ, x, ⟨0, Set.mem_univ 0⟩, hcenter_ne, hInt,
    hφ_perm ▸ swapNegPerm2_ne_one, hx_feas, hx_move⟩

end PaperCompatibilityAndWitnesses

end Papers.arxiv_2405_08379
