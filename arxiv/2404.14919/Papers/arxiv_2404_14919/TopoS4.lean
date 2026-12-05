module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura P. Gamboa Guzman, Kristin Y. Rozier,
   "Stalnaker's Epistemic Logic in Isabelle/HOL", arXiv:2404.14919,
   https://arxiv.org/abs/2404.14919v1, DOI: https://doi.org/10.4204/EPTCS.402.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14919.CanonicalUtility
public import Mathlib.Topology.Order

/-!
# Topological Semantics, Specialization/Alexandroff Bridge, and Topological S4

This module formalizes under standard Lean axioms the topological semantics of multi-agent
epistemic logic, the specialization-preorder and Alexandroff-topology correspondence, and the
topological axiomatization $\mathrm{topoS4}$ from Gamboa Guzman and Rozier, *Stalnaker's
Epistemic Logic in Isabelle/HOL* (`arXiv:2404.14919`):

- Multi-agent topological satisfaction (`Formula.TopologicalSatisfies`), truth sets
  (`Formula.topologicalTruthSet`), interior-operator characterization of knowledge
  (`Formula.topologicalSatisfies_know_iff_mem_interior`,
  `Formula.topologicalTruthSet_know_eq_interior`), and topological model/space validity
  (`Formula.TopologicalValidInModel`, `Formula.TopologicalValidOnSpace`).
- The specialization preorder (`specializationFrame`, reflexive and transitive for every family of
  topologies) and the Alexandroff topology (`alexandroffTopology`) of a reflexive-transitive
  frame, proving exact round-trip recovery (`specializationFrame_alexandroffTopology`) and
  satisfaction equivalence (`topologicalSatisfies_alexandroffTopology_iff`).
- The topological proof system `TopoS4Derives` (tautologies, `axR`, `axT`, `ax4`, `axN`, modus
  ponens, and monotonicity `rm`), topological soundness (`TopoS4Derives.topologicalSound`),
  derived distribution `K` (`topoS4_axK_comm`, `topoS4_axK`) and necessitation (`topoS4_nec`),
  and full deductive equivalence with `SystemS4` (`systemS4_to_topoS4`, `topoS4_to_systemS4`,
  `topoS4Derives_iff_systemS4`) for arbitrary agent and variable types without countability
  assumptions.
- Relational and topological soundness and completeness of `TopoS4Derives`
  (`validS4Frames_iff_topoS4Derives`, `validS4KripkeModels_iff_topoS4Derives`,
  `validTopologicalSpaces_iff_topoS4Derives`, `validTopologicalSpaces_iff_systemS4`, and the
  single-agent specialization `validSingleTopologicalSpace_iff_topoS4Derives`).
- Concrete non-vacuity on Sierpiński space (`sierpinskiSpace`) separating open and non-open truth
  sets via `interior`, plus a formal counterexample (`NaiveTable2TopoS4`) for the Axiom T
  typographical discrepancy in Table 2.

## Main declarations

- `Formula.TopologicalSatisfies`, `Formula.topologicalTruthSet`,
  `Formula.topologicalSatisfies_know_iff_mem_interior`,
  `Formula.topologicalTruthSet_know_eq_interior`,
  `Formula.TopologicalValidInModel`, `Formula.TopologicalValidOnSpace`.
- `specializationFrame`, `isReflexiveFrame_specializationFrame`,
  `isTransitiveFrame_specializationFrame`, `alexandroffTopology`,
  `specializationFrame_alexandroffTopology`, `topologicalSatisfies_alexandroffTopology_iff`.
- `TopoS4Derives`, `TopoS4Derives.topologicalSound`, `NaiveTable2TopoS4`,
  `naiveTable2TopoS4_derives_bot`, `not_topoS4Derives_bot`, `not_systemS4_bot`.
- `topoS4_trans`, `topoS4_axK_comm`, `topoS4_axK`, `topoS4_nec`, `systemS4_to_topoS4`,
  `topoS4_to_systemS4`, `topoS4Derives_iff_systemS4`.
- `validS4Frames_iff_topoS4Derives`, `validS4KripkeModels_iff_topoS4Derives`,
  `validTopologicalSpaces_iff_topoS4Derives`, `validTopologicalSpaces_iff_systemS4`,
  `validSingleTopologicalSpace_iff_topoS4Derives`.
- `sierpinskiSpace`, `not_topoS4Derives_var_imp_know`, `not_systemS4_var_imp_know`.

## Source correspondence

- `document.tex` (§2.3, lines 293–325; Table 2
  `\label{tab_axioms_TopoS4}`): `Formula.TopologicalSatisfies`, `Formula.topologicalTruthSet`,
  `Formula.topologicalSatisfies_know_iff_mem_interior`,
  `Formula.topologicalTruthSet_know_eq_interior`, `Formula.TopologicalValidInModel`,
  `Formula.TopologicalValidOnSpace`, `specializationFrame`, `alexandroffTopology`,
  `specializationFrame_alexandroffTopology`, `topologicalSatisfies_alexandroffTopology_iff`,
  `NaiveTable2TopoS4`.
- `document.tex` (§4 `\label{sec_topoS4}`, lines 551–589;
  `\label{fig:dependency}`, `\Snippet{inductive:System-topoS4}`,
  `\SnippetPart{0}{0}{lemma:S4-topoS4}`, `\SnippetPart{0}{2}{lemma:topoS4-S4}`,
  `\SnippetPart{0}{0}{theorem:mainS4'}`): `TopoS4Derives`, `TopoS4Derives.topologicalSound`,
  `topoS4_trans`, `topoS4_axK_comm`, `topoS4_axK`, `topoS4_nec`, `systemS4_to_topoS4`,
  `topoS4_to_systemS4`, `topoS4Derives_iff_systemS4`, `validS4Frames_iff_topoS4Derives`,
  `validS4KripkeModels_iff_topoS4Derives`, `validTopologicalSpaces_iff_topoS4Derives`,
  `validTopologicalSpaces_iff_systemS4`.

## Formalization Notes

Table 2 in `document.tex` (line 318)
prints Axiom T as $\square \phi \to \psi$ rather than $\square \phi \to \phi$, whereas Section 4's
formal inductive definition `System_topoS4` (`document.tex`, line 556;
`\Snippet{inductive:System-topoS4}`) states the intended schema $K_i p \to p$. In
`NaiveTable2TopoS4`, we formalize the literal Table 2 schema and prove both inconsistency
(`naiveTable2TopoS4_derives_bot`) and failure of topological soundness on the discrete space
`Bool`, whereas `TopoS4Derives` and `SystemS4` are consistent (`not_topoS4Derives_bot`,
`not_systemS4_bot`). In addition, `topoS4_to_systemS4` and the completeness theorems remove the
countability restriction on agent labels `I` stated in `document.tex` (§4, line 577).
-/

@[expose] public section

namespace Papers.arxiv_2404_14919

universe u v w

/-! ### 1. Multi-Agent Topological Semantics and Specialization/Alexandroff Bridge -/

namespace Formula

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Multi-agent topological satisfaction $(W, \tau, v), w \models \varphi$: an agent $i$ knows
$\varphi$ at $w$ if there exists an open neighborhood $U$ of $w$ in topology $\tau_i$ on every
point of which $\varphi$ holds. -/
def TopologicalSatisfies (τ : I → TopologicalSpace W) (v : Var → Set W) (w : W) :
    Formula I Var → Prop
  | .bot => False
  | .var x => w ∈ v x
  | .or φ ψ => TopologicalSatisfies τ v w φ ∨ TopologicalSatisfies τ v w ψ
  | .and φ ψ => TopologicalSatisfies τ v w φ ∧ TopologicalSatisfies τ v w ψ
  | .imp φ ψ => TopologicalSatisfies τ v w φ → TopologicalSatisfies τ v w ψ
  | .know i φ =>
      ∃ U : Set W, @IsOpen W (τ i) U ∧ w ∈ U ∧ ∀ y ∈ U, TopologicalSatisfies τ v y φ

@[simp] theorem topologicalSatisfies_bot (τ : I → TopologicalSpace W) (v : Var → Set W) (w : W) :
    ¬ (Formula.bot : Formula I Var).TopologicalSatisfies τ v w := id

@[simp, grind =] theorem topologicalSatisfies_var {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {x : Var} :
    (Formula.var x : Formula I Var).TopologicalSatisfies τ v w ↔ w ∈ v x := Iff.rfl

@[simp, grind =] theorem topologicalSatisfies_or {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {φ ψ : Formula I Var} :
    (φ.or ψ).TopologicalSatisfies τ v w ↔
      φ.TopologicalSatisfies τ v w ∨ ψ.TopologicalSatisfies τ v w := Iff.rfl

@[simp, grind =] theorem topologicalSatisfies_and {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {φ ψ : Formula I Var} :
    (φ.and ψ).TopologicalSatisfies τ v w ↔
      φ.TopologicalSatisfies τ v w ∧ ψ.TopologicalSatisfies τ v w := Iff.rfl

@[simp, grind =] theorem topologicalSatisfies_imp {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {φ ψ : Formula I Var} :
    (φ.imp ψ).TopologicalSatisfies τ v w ↔
      (φ.TopologicalSatisfies τ v w → ψ.TopologicalSatisfies τ v w) := Iff.rfl

@[simp, grind =] theorem topologicalSatisfies_know {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {i : I} {φ : Formula I Var} :
    (Formula.know i φ).TopologicalSatisfies τ v w ↔
      ∃ U : Set W, @IsOpen W (τ i) U ∧ w ∈ U ∧ ∀ y ∈ U, φ.TopologicalSatisfies τ v y :=
  Iff.rfl

@[simp, grind =] theorem topologicalSatisfies_neg {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {φ : Formula I Var} :
    φ.neg.TopologicalSatisfies τ v w ↔ ¬ φ.TopologicalSatisfies τ v w := Iff.rfl

@[simp] theorem topologicalSatisfies_top (τ : I → TopologicalSpace W) (v : Var → Set W) (w : W) :
    (Formula.top : Formula I Var).TopologicalSatisfies τ v w := id

@[simp, grind =] theorem topologicalSatisfies_iff {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {φ ψ : Formula I Var} :
    (φ.iff ψ).TopologicalSatisfies τ v w ↔
      (φ.TopologicalSatisfies τ v w ↔ ψ.TopologicalSatisfies τ v w) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

@[simp, grind =] theorem topologicalSatisfies_dualKnow {τ : I → TopologicalSpace W}
    {v : Var → Set W} {w : W} {i : I} {φ : Formula I Var} :
    (Formula.dualKnow i φ).TopologicalSatisfies τ v w ↔
      ∀ U : Set W, @IsOpen W (τ i) U → w ∈ U → ∃ y ∈ U, φ.TopologicalSatisfies τ v y := by
  simp only [dualKnow_def, topologicalSatisfies_neg, topologicalSatisfies_know]
  push Not
  rfl

/-- Truth set $\llbracket \varphi \rrbracket_{\tau, v} := \{w \in W \mid (W, \tau, v), w
\models \varphi\}$ of a formula in a topological model. -/
def topologicalTruthSet (τ : I → TopologicalSpace W) (v : Var → Set W) (φ : Formula I Var) :
    Set W :=
  {w : W | φ.TopologicalSatisfies τ v w}

lemma topologicalTruthSet_def (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ : Formula I Var) :
    φ.topologicalTruthSet τ v = {w : W | φ.TopologicalSatisfies τ v w} := rfl

@[simp, grind =] theorem mem_topologicalTruthSet_iff {τ : I → TopologicalSpace W}
    {v : Var → Set W} {w : W} {φ : Formula I Var} :
    w ∈ φ.topologicalTruthSet τ v ↔ φ.TopologicalSatisfies τ v w := Iff.rfl

/-- Interior-operator characterization of topological knowledge: $K_i \varphi$ holds at $w$ iff
$w$ belongs to the $\tau_i$-interior of the truth set of $\varphi$. -/
theorem topologicalSatisfies_know_iff_mem_interior {τ : I → TopologicalSpace W} {v : Var → Set W}
    {w : W} {i : I} {φ : Formula I Var} :
    (Formula.know i φ).TopologicalSatisfies τ v w ↔
      w ∈ @interior W (τ i) (φ.topologicalTruthSet τ v) := by
  let _ : TopologicalSpace W := τ i
  rw [topologicalSatisfies_know, mem_interior]
  constructor
  · rintro ⟨U, hU, hwU, hsat⟩
    exact ⟨U, fun y hy ↦ hsat y hy, hU, hwU⟩
  · rintro ⟨U, hsub, hU, hwU⟩
    exact ⟨U, hU, hwU, fun y hy ↦ hsub hy⟩

/-- Truth set of $K_i \varphi$ equals the $\tau_i$-interior of the truth set of $\varphi$. -/
theorem topologicalTruthSet_know_eq_interior (τ : I → TopologicalSpace W) (v : Var → Set W)
    (i : I) (φ : Formula I Var) :
    (Formula.know i φ).topologicalTruthSet τ v =
      @interior W (τ i) (φ.topologicalTruthSet τ v) := by
  ext w
  exact topologicalSatisfies_know_iff_mem_interior

/-- Truth set of $\bot$ is empty. -/
theorem topologicalTruthSet_bot (τ : I → TopologicalSpace W) (v : Var → Set W) :
    (Formula.bot : Formula I Var).topologicalTruthSet τ v = ∅ := by
  ext w; simp

/-- Truth set of $\top$ is the whole space `Set.univ`. -/
theorem topologicalTruthSet_top (τ : I → TopologicalSpace W) (v : Var → Set W) :
    (Formula.top : Formula I Var).topologicalTruthSet τ v = Set.univ := by
  ext w; simp

/-- Truth set of $\varphi \land \psi$ is the intersection of the truth sets. -/
theorem topologicalTruthSet_and (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ ψ : Formula I Var) :
    (φ.and ψ).topologicalTruthSet τ v =
      φ.topologicalTruthSet τ v ∩ ψ.topologicalTruthSet τ v := rfl

/-- Truth set of $\varphi \lor \psi$ is the union of the truth sets. -/
theorem topologicalTruthSet_or (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ ψ : Formula I Var) :
    (φ.or ψ).topologicalTruthSet τ v =
      φ.topologicalTruthSet τ v ∪ ψ.topologicalTruthSet τ v := rfl

/-- Truth set of $\neg \varphi$ is the complement of the truth set of $\varphi$. -/
theorem topologicalTruthSet_neg (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ : Formula I Var) :
    φ.neg.topologicalTruthSet τ v = (φ.topologicalTruthSet τ v)ᶜ := rfl

/-- Topological model validity $(W, \tau, v) \models \varphi$: satisfaction at all $w \in W$. -/
def TopologicalValidInModel (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ : Formula I Var) : Prop :=
  ∀ w : W, φ.TopologicalSatisfies τ v w

lemma topologicalValidInModel_def (τ : I → TopologicalSpace W) (v : Var → Set W)
    (φ : Formula I Var) :
    φ.TopologicalValidInModel τ v = ∀ w : W, φ.TopologicalSatisfies τ v w := rfl

@[simp, grind =] theorem topologicalValidInModel_iff {τ : I → TopologicalSpace W}
    {v : Var → Set W} {φ : Formula I Var} :
    φ.TopologicalValidInModel τ v ↔ ∀ w : W, φ.TopologicalSatisfies τ v w := Iff.rfl

/-- Topological validity holds in `(τ, v)` iff the truth set of `φ` is `Set.univ`. -/
theorem topologicalValidInModel_iff_truthSet_eq_univ {τ : I → TopologicalSpace W}
    {v : Var → Set W} {φ : Formula I Var} :
    φ.TopologicalValidInModel τ v ↔ φ.topologicalTruthSet τ v = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- Topological frame/space validity $(W, \tau) \models \varphi$: validity for all valuations
`v : Var → Set W`. -/
def TopologicalValidOnSpace (τ : I → TopologicalSpace W) (φ : Formula I Var) : Prop :=
  ∀ v : Var → Set W, φ.TopologicalValidInModel τ v

lemma topologicalValidOnSpace_def (τ : I → TopologicalSpace W) (φ : Formula I Var) :
    φ.TopologicalValidOnSpace τ = ∀ v : Var → Set W, φ.TopologicalValidInModel τ v := rfl

@[simp, grind =] theorem topologicalValidOnSpace_iff {τ : I → TopologicalSpace W}
    {φ : Formula I Var} :
    φ.TopologicalValidOnSpace τ ↔ ∀ (v : Var → Set W) (w : W), φ.TopologicalSatisfies τ v w :=
  Iff.rfl

/-- Every propositional tautology holds at every point of every topological model. -/
theorem IsTautology.topologicalSatisfies {φ : Formula I Var} (h : φ.IsTautology)
    (τ : I → TopologicalSpace W) (v : Var → Set W) (w : W) :
    φ.TopologicalSatisfies τ v w := by
  classical
  have heval : ∀ ψ : Formula I Var,
      ψ.propEval (fun x ↦ decide (w ∈ v x)) (fun χ ↦ decide (χ.TopologicalSatisfies τ v w)) =
        decide (ψ.TopologicalSatisfies τ v w) := by
    intro ψ
    induction ψ with
    | bot => simp
    | var _ | know _ _ => rfl
    | or _ _ ih₁ ih₂ =>
      simp only [propEval_or, ih₁, ih₂, topologicalSatisfies_or, Bool.decide_or]
    | and _ _ ih₁ ih₂ =>
      simp only [propEval_and, ih₁, ih₂, topologicalSatisfies_and, Bool.decide_and]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [propEval_imp, ih₁, ih₂, topologicalSatisfies_imp]
      by_cases h₁ : ψ₁.TopologicalSatisfies τ v w <;>
        by_cases h₂ : ψ₂.TopologicalSatisfies τ v w <;> simp [h₁, h₂]
  exact of_decide_eq_true (heval φ ▸ h _ _)

end Formula

section SpecializationAndAlexandroff

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Multi-agent specialization preorder induced by a family of topologies `τ : I →
TopologicalSpace W`: `(w, y) ∈ specializationFrame τ i` iff every $\tau_i$-open neighborhood of
`w` also contains `y`. -/
def specializationFrame (τ : I → TopologicalSpace W) : I → SetRel W W :=
  fun i ↦ {p : W × W | ∀ U : Set W, @IsOpen W (τ i) U → p.1 ∈ U → p.2 ∈ U}

lemma specializationFrame_def (τ : I → TopologicalSpace W) :
    specializationFrame τ =
      fun i ↦ {p : W × W | ∀ U : Set W, @IsOpen W (τ i) U → p.1 ∈ U → p.2 ∈ U} := rfl

@[simp, grind =] theorem mem_specializationFrame_iff {τ : I → TopologicalSpace W} {i : I}
    {w y : W} :
    (w, y) ∈ specializationFrame τ i ↔ ∀ U : Set W, @IsOpen W (τ i) U → w ∈ U → y ∈ U := Iff.rfl

/-- Every specialization frame is reflexive. -/
theorem isReflexiveFrame_specializationFrame (τ : I → TopologicalSpace W) :
    IsReflexiveFrame (specializationFrame τ) := by
  rw [isReflexiveFrame_iff]
  exact fun _ _ _ _ hw ↦ hw

/-- Every specialization frame is transitive. -/
theorem isTransitiveFrame_specializationFrame (τ : I → TopologicalSpace W) :
    IsTransitiveFrame (specializationFrame τ) := by
  rw [isTransitiveFrame_iff]
  exact fun _ _ _ _ hwv hvu U hU hwU ↦ hvu U hU (hwv U hU hwU)

/-- Epistemic states $K_i \varphi$ are upward closed along the specialization preorder of
$\tau_i$. -/
theorem topologicalSatisfies_know_of_mem_specializationFrame {τ : I → TopologicalSpace W}
    {v : Var → Set W} {i : I} {w y : W} {φ : Formula I Var}
    (hk : (Formula.know i φ).TopologicalSatisfies τ v w)
    (hwy : (w, y) ∈ specializationFrame τ i) :
    (Formula.know i φ).TopologicalSatisfies τ v y := by
  obtain ⟨U, hU, hwU, hsat⟩ := hk
  exact ⟨U, hU, hwy U hU hwU, hsat⟩

/-- Multi-agent Alexandroff topology induced by a reflexive and transitive frame `R : I → SetRel W
W`: a subset `U` is open for agent `i` iff it is upward closed under `R i`. -/
@[instance_reducible]
def alexandroffTopology (R : I → SetRel W W) (_hrefl : IsReflexiveFrame R)
    (_htrans : IsTransitiveFrame R) : I → TopologicalSpace W :=
  fun i ↦
    { IsOpen := fun U ↦ ∀ ⦃x y : W⦄, x ∈ U → (x, y) ∈ R i → y ∈ U
      isOpen_univ := fun _ _ _ _ ↦ Set.mem_univ _
      isOpen_inter := fun _ _ hs ht _ _ ⟨hx₁, hx₂⟩ hR ↦ ⟨hs hx₁ hR, ht hx₂ hR⟩
      isOpen_sUnion := fun _ hS _ _ ⟨U, hUS, hxU⟩ hR ↦ ⟨U, hUS, hS U hUS hxU hR⟩ }

@[simp] theorem isOpen_alexandroffTopology_iff {R : I → SetRel W W}
    {hrefl : IsReflexiveFrame R} {htrans : IsTransitiveFrame R} {i : I} {U : Set W} :
    @IsOpen W ((alexandroffTopology R hrefl htrans) i) U ↔
      ∀ ⦃x y : W⦄, x ∈ U → (x, y) ∈ R i → y ∈ U := Iff.rfl

/-- Taking the specialization frame of the Alexandroff topology of a reflexive-transitive frame `R`
recovers `R` identically. -/
theorem specializationFrame_alexandroffTopology (R : I → SetRel W W)
    (hrefl : IsReflexiveFrame R) (htrans : IsTransitiveFrame R) :
    specializationFrame (alexandroffTopology R hrefl htrans) = R := by
  funext i
  ext ⟨w, y⟩
  simp only [mem_specializationFrame_iff, isOpen_alexandroffTopology_iff]
  constructor
  · intro h
    refine h ((R i).succ w) (fun a b hwa hab ↦ ?_) (isReflexiveFrame_iff.mp hrefl i w)
    exact isTransitiveFrame_iff.mp htrans i hwa hab
  · exact fun hwy U hU hwU ↦ hU hwU hwy

/-- Topological satisfaction on the Alexandroff topology of a reflexive-transitive frame `(R,
hrefl, htrans)` agrees pointwise with Kripke satisfaction on `R`. -/
@[simp] theorem topologicalSatisfies_alexandroffTopology_iff {R : I → SetRel W W}
    {hrefl : IsReflexiveFrame R} {htrans : IsTransitiveFrame R} {v : Var → Set W} {w : W}
    {φ : Formula I Var} :
    φ.TopologicalSatisfies (alexandroffTopology R hrefl htrans) v w ↔ φ.Satisfies R v w := by
  induction φ generalizing w with
  | bot | var _ => rfl
  | or _ _ ih₁ ih₂ =>
    simp only [Formula.topologicalSatisfies_or, Formula.satisfies_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp only [Formula.topologicalSatisfies_and, Formula.satisfies_and, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.topologicalSatisfies_imp, Formula.satisfies_imp, ih₁, ih₂]
  | know i ψ ih =>
    simp only [Formula.topologicalSatisfies_know, isOpen_alexandroffTopology_iff,
      Formula.satisfies_know]
    constructor
    · rintro ⟨U, hU, hwU, hsat⟩ y hwy
      exact (ih).mp (hsat y (hU hwU hwy))
    · intro hsat
      refine ⟨(R i).succ w, fun a b hwa hab ↦ ?_, isReflexiveFrame_iff.mp hrefl i w, ?_⟩
      · exact isTransitiveFrame_iff.mp htrans i hwa hab
      · exact fun y hy ↦ (ih).mpr (hsat y hy)

/-- Model validity on the Alexandroff topology of `(R, hrefl, htrans)` coincides with Kripke model
validity on `(R, v)`. -/
theorem topologicalValidInModel_alexandroffTopology_iff {R : I → SetRel W W}
    {hrefl : IsReflexiveFrame R} {htrans : IsTransitiveFrame R} {v : Var → Set W}
    {φ : Formula I Var} :
    φ.TopologicalValidInModel (alexandroffTopology R hrefl htrans) v ↔ φ.ValidInModel R v := by
  simp only [Formula.topologicalValidInModel_iff, topologicalSatisfies_alexandroffTopology_iff,
    Formula.validInModel_iff]

/-- Space validity on the Alexandroff topology of `(R, hrefl, htrans)` coincides with Kripke frame
validity on `R`. -/
theorem topologicalValidOnSpace_alexandroffTopology_iff {R : I → SetRel W W}
    {hrefl : IsReflexiveFrame R} {htrans : IsTransitiveFrame R} {φ : Formula I Var} :
    φ.TopologicalValidOnSpace (alexandroffTopology R hrefl htrans) ↔ φ.ValidOnFrame R := by
  simp only [Formula.topologicalValidOnSpace_iff, topologicalSatisfies_alexandroffTopology_iff,
    Formula.validOnFrame_iff]

end SpecializationAndAlexandroff

/-! ### 2. Topological S4 Proof System, Topological Soundness, and Counterexample -/

section TopologicalS4System

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Topological Hilbert axiomatization $\mathrm{topoS4}$ for multi-agent epistemic logic:
propositional tautologies, finite conjunction distribution `R` ($K_i (\varphi \land \psi)
\leftrightarrow (K_i \varphi \land K_i \psi)$), veridicality `T`, positive introspection `4`,
normality `N` ($K_i \top$), modus ponens `mp`, and knowledge monotonicity `rm`. -/
inductive TopoS4Derives : Formula I Var → Prop
  | taut {φ : Formula I Var} : φ.IsTautology → TopoS4Derives φ
  | axR (i : I) (φ ψ : Formula I Var) :
      TopoS4Derives ((Formula.know i (φ.and ψ)).iff ((Formula.know i φ).and (.know i ψ)))
  | axT (i : I) (φ : Formula I Var) : TopoS4Derives ((Formula.know i φ).imp φ)
  | ax4 (i : I) (φ : Formula I Var) :
      TopoS4Derives ((Formula.know i φ).imp (.know i (.know i φ)))
  | axN (i : I) : TopoS4Derives (.know i .top)
  | mp {φ ψ : Formula I Var} :
      TopoS4Derives φ → TopoS4Derives (φ.imp ψ) → TopoS4Derives ψ
  | rm (i : I) {φ ψ : Formula I Var} :
      TopoS4Derives (φ.imp ψ) → TopoS4Derives ((Formula.know i φ).imp (.know i ψ))

/-- Topological soundness of `TopoS4Derives`: every theorem of `TopoS4Derives` is valid on every
multi-agent family of topological spaces `τ : I → TopologicalSpace W`. -/
theorem TopoS4Derives.topologicalSound {φ : Formula I Var} (h : TopoS4Derives φ)
    (τ : I → TopologicalSpace W) : φ.TopologicalValidOnSpace τ := by
  induction h with
  | taut ht => exact fun v w ↦ ht.topologicalSatisfies τ v w
  | axR i ψ χ =>
    intro v w
    rw [Formula.topologicalSatisfies_iff, Formula.topologicalSatisfies_and]
    constructor
    · rintro ⟨U, hU, hwU, hsat⟩
      exact ⟨⟨U, hU, hwU, fun y hy ↦ (hsat y hy).1⟩, ⟨U, hU, hwU, fun y hy ↦ (hsat y hy).2⟩⟩
    · rintro ⟨⟨U, hU, hwU, h₁⟩, ⟨V, hV, hwV, h₂⟩⟩
      let _ : TopologicalSpace W := τ i
      exact ⟨U ∩ V, hU.inter hV, ⟨hwU, hwV⟩, fun y ⟨hyU, hyV⟩ ↦ ⟨h₁ y hyU, h₂ y hyV⟩⟩
  | axT i ψ =>
    intro v w ⟨U, _, hwU, hsat⟩
    exact hsat w hwU
  | ax4 i ψ =>
    intro v w ⟨U, hU, hwU, hsat⟩
    exact ⟨U, hU, hwU, fun y hy ↦ ⟨U, hU, hy, hsat⟩⟩
  | axN i =>
    intro v w
    let _ : TopologicalSpace W := τ i
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ w, fun _ _ ↦ id⟩
  | mp _ _ ih₁ ih₂ =>
    exact fun v w ↦ ih₂ v w (ih₁ v w)
  | rm i _ ih =>
    intro v w ⟨U, hU, hwU, hsat⟩
    exact ⟨U, hU, hwU, fun y hy ↦ ih v y (hsat y hy)⟩

/-- Topological model validity for theorems of `TopoS4Derives`. -/
theorem TopoS4Derives.topologicalValidInModel {φ : Formula I Var} (h : TopoS4Derives φ)
    (τ : I → TopologicalSpace W) (v : Var → Set W) : φ.TopologicalValidInModel τ v :=
  h.topologicalSound τ v

/-- Consistency of `TopoS4Derives`: $\bot$ is not derivable for any agent and variable types. -/
theorem not_topoS4Derives_bot : ¬ TopoS4Derives (I := I) (Var := Var) .bot :=
  fun h ↦ h.topologicalSound (fun _ ↦ (⊥ : TopologicalSpace Bool)) (fun _ ↦ ∅) true

/-- Consistency of `SystemS4`: $\bot$ is not derivable for any agent and variable types. -/
theorem not_systemS4_bot : ¬ SystemS4 (I := I) (Var := Var) .bot := by
  intro h
  let R : I → SetRel Bool Bool := fun _ ↦ {p : Bool × Bool | p.1 = p.2}
  have hrefl : IsReflexiveFrame R := isReflexiveFrame_iff.mpr fun _ _ ↦ rfl
  have htrans : IsTransitiveFrame R :=
    isTransitiveFrame_iff.mpr fun _ _ _ _ h₁ h₂ ↦ Eq.trans h₁ h₂
  exact h.sound hrefl htrans (fun _ ↦ ∅) true

/-- Literal Axiom-T variant corresponding to the typographical schema $\square \phi \to \psi$
with unconstrained consequent $\psi$. -/
inductive NaiveTable2TopoS4 : Formula I Var → Prop
  | taut {φ : Formula I Var} : φ.IsTautology → NaiveTable2TopoS4 φ
  | axR (i : I) (φ ψ : Formula I Var) :
      NaiveTable2TopoS4 ((Formula.know i (φ.and ψ)).iff ((Formula.know i φ).and (.know i ψ)))
  | axT_unbound (i : I) (φ ψ : Formula I Var) :
      NaiveTable2TopoS4 ((Formula.know i φ).imp ψ)
  | ax4 (i : I) (φ : Formula I Var) :
      NaiveTable2TopoS4 ((Formula.know i φ).imp (.know i (.know i φ)))
  | axN (i : I) : NaiveTable2TopoS4 (.know i .top)
  | mp {φ ψ : Formula I Var} :
      NaiveTable2TopoS4 φ → NaiveTable2TopoS4 (φ.imp ψ) → NaiveTable2TopoS4 ψ
  | rm (i : I) {φ ψ : Formula I Var} :
      NaiveTable2TopoS4 (φ.imp ψ) → NaiveTable2TopoS4 ((Formula.know i φ).imp (.know i ψ))

/-- Every theorem of `TopoS4Derives` is also derivable in `NaiveTable2TopoS4`. -/
theorem topoS4Derives_to_naiveTable2TopoS4 {φ : Formula I Var} (h : TopoS4Derives φ) :
    NaiveTable2TopoS4 φ := by
  induction h with
  | taut ht => exact .taut ht
  | axR i ψ χ => exact .axR i ψ χ
  | axT i ψ => exact .axT_unbound i ψ ψ
  | ax4 i ψ => exact .ax4 i ψ
  | axN i => exact .axN i
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | rm i _ ih => exact .rm i ih

/-- Whenever `I` is nonempty, `NaiveTable2TopoS4` is inconsistent and derives $\bot$. -/
theorem naiveTable2TopoS4_derives_bot [Nonempty I] :
    NaiveTable2TopoS4 (I := I) (Var := Var) .bot :=
  let ⟨i⟩ := ‹Nonempty I›
  .mp (.axN i) (.axT_unbound i .top .bot)

/-- Whenever `I` is nonempty, `NaiveTable2TopoS4` derives every formula. -/
theorem naiveTable2TopoS4_derives_all [Nonempty I] (ψ : Formula I Var) :
    NaiveTable2TopoS4 ψ :=
  let ⟨i⟩ := ‹Nonempty I›
  .mp (.axN i) (.axT_unbound i .top ψ)

/-- On the discrete two-point topological space `Bool`, $K_i \top$ holds at `true`. -/
theorem discreteBool_topologicalSatisfies_know_top (i : I) :
    (Formula.know i (.top : Formula I Var)).TopologicalSatisfies
      (fun _ ↦ (⊥ : TopologicalSpace Bool)) (fun _ ↦ ∅) true := by
  let _ : TopologicalSpace Bool := ⊥
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ true, fun _ _ ↦ id⟩

/-- On the discrete two-point topological space `Bool`, the `NaiveTable2TopoS4` axiom instance
$K_i \top \to \bot$ is false at `true`, refuting topological soundness of `NaiveTable2TopoS4`. -/
theorem not_discreteBool_topologicalSatisfies_know_top_imp_bot (i : I) :
    ¬ ((Formula.know i (.top : Formula I Var)).imp .bot).TopologicalSatisfies
      (fun _ ↦ (⊥ : TopologicalSpace Bool)) (fun _ ↦ ∅) true :=
  fun h ↦ h (discreteBool_topologicalSatisfies_know_top i)

/-- On the discrete two-point space `Bool`, $K_i \top \to \bot$ is not valid even though it is
an axiom of `NaiveTable2TopoS4`. -/
theorem not_discreteBool_topologicalValidOnSpace_know_top_imp_bot (i : I) :
    ¬ ((Formula.know i (.top : Formula I Var)).imp .bot).TopologicalValidOnSpace
      (fun _ ↦ (⊥ : TopologicalSpace Bool)) :=
  fun h ↦ not_discreteBool_topologicalSatisfies_know_top_imp_bot i (h (fun _ ↦ ∅) true)

/-- On the discrete two-point space `Bool`, $\bot$ is not valid even though it is derivable in
`NaiveTable2TopoS4` whenever `I` is nonempty. -/
theorem not_discreteBool_topologicalValidOnSpace_bot :
    ¬ (Formula.bot : Formula I Var).TopologicalValidOnSpace
      (fun _ ↦ (⊥ : TopologicalSpace Bool)) :=
  fun h ↦ h (fun _ ↦ ∅) true

/-- Whenever `I` is nonempty, `NaiveTable2TopoS4` is not topologically sound (witnessed by the
discrete topology on `Bool`). -/
theorem not_naiveTable2TopoS4_topologicalSound [Nonempty I] :
    ¬ (∀ φ : Formula I Var, NaiveTable2TopoS4 φ →
      φ.TopologicalValidOnSpace (fun _ ↦ (⊥ : TopologicalSpace Bool))) :=
  fun h ↦ not_discreteBool_topologicalValidOnSpace_bot
    (h .bot naiveTable2TopoS4_derives_bot)

/-- `K_i ⊤ → ⊥` is not derivable in `TopoS4Derives`. -/
theorem not_topoS4Derives_know_top_imp_bot (i : I) :
    ¬ TopoS4Derives ((Formula.know i (.top : Formula I Var)).imp .bot) :=
  fun h ↦ not_discreteBool_topologicalValidOnSpace_know_top_imp_bot i (h.topologicalSound _)

end TopologicalS4System

/-! ### 3. Equivalence with `SystemS4`, Kripke & Topological Completeness, and Non-Vacuity -/

section EquivalenceAndCompleteness

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Propositional hypothetical syllogism tautology inside `TopoS4Derives`. -/
theorem topoS4_trans (φ ψ χ : Formula I Var) :
    TopoS4Derives ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) := by
  refine .taut fun v g ↦ ?_
  simp only [Formula.propEval_imp]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> cases χ.propEval v g <;> rfl

namespace TopoS4Derives

/-- Implication reflexivity in `TopoS4Derives`. -/
theorem imp_refl (φ : Formula I Var) : TopoS4Derives (φ.imp φ) :=
  .taut fun v g ↦ by simp only [Formula.propEval_imp]; cases φ.propEval v g <;> rfl

/-- Implication transitivity rule in `TopoS4Derives`. -/
theorem imp_trans {φ ψ χ : Formula I Var} (h₁ : TopoS4Derives (φ.imp ψ))
    (h₂ : TopoS4Derives (ψ.imp χ)) : TopoS4Derives (φ.imp χ) :=
  .mp h₂ (.mp h₁ (topoS4_trans φ ψ χ))

/-- Biconditional introduction in `TopoS4Derives`. -/
theorem iff_intro {φ ψ : Formula I Var} (h₁ : TopoS4Derives (φ.imp ψ))
    (h₂ : TopoS4Derives (ψ.imp φ)) : TopoS4Derives (φ.iff ψ) := by
  refine .mp h₂ (.mp h₁ (.taut fun v g ↦ ?_))
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Forward implication extraction from a derivable biconditional in `TopoS4Derives`. -/
theorem imp_of_iff_left {φ ψ : Formula I Var} (h : TopoS4Derives (φ.iff ψ)) :
    TopoS4Derives (φ.imp ψ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Backward implication extraction from a derivable biconditional in `TopoS4Derives`. -/
theorem imp_of_iff_right {φ ψ : Formula I Var} (h : TopoS4Derives (φ.iff ψ)) :
    TopoS4Derives (ψ.imp φ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_iff]
  cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl

/-- Conjunction introduction into the consequent in `TopoS4Derives`. -/
theorem imp_and {α β γ : Formula I Var} (h₁ : TopoS4Derives (α.imp β))
    (h₂ : TopoS4Derives (α.imp γ)) : TopoS4Derives (α.imp (β.and γ)) := by
  refine .mp h₂ (.mp h₁ (.taut fun v g ↦ ?_))
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases α.propEval v g <;> cases β.propEval v g <;> cases γ.propEval v g <;> rfl

/-- Uncurrying rule in `TopoS4Derives`. -/
theorem and_imp {α β γ : Formula I Var} (h : TopoS4Derives (α.imp (β.imp γ))) :
    TopoS4Derives ((α.and β).imp γ) := by
  refine .mp h (.taut fun v g ↦ ?_)
  simp only [Formula.propEval_imp, Formula.propEval_and]
  cases α.propEval v g <;> cases β.propEval v g <;> cases γ.propEval v g <;> rfl

/-- Forward distribution of $K_i$ over binary conjunction in `TopoS4Derives`. -/
theorem know_and (i : I) (φ ψ : Formula I Var) :
    TopoS4Derives ((Formula.know i (φ.and ψ)).imp ((Formula.know i φ).and (.know i ψ))) :=
  imp_of_iff_left (.axR i φ ψ)

/-- Backward distribution of $K_i$ over binary conjunction in `TopoS4Derives`. -/
theorem and_know (i : I) (φ ψ : Formula I Var) :
    TopoS4Derives (((Formula.know i φ).and (.know i ψ)).imp (.know i (φ.and ψ))) :=
  imp_of_iff_right (.axR i φ ψ)

end TopoS4Derives

/-- Commuted distribution law $(K_i \varphi \land K_i (\varphi \to \psi)) \to K_i \psi$ in
`TopoS4Derives`. -/
theorem topoS4_axK_comm (i : I) (φ ψ : Formula I Var) :
    TopoS4Derives (((Formula.know i φ).and (.know i (φ.imp ψ))).imp (.know i ψ)) := by
  have hmp : TopoS4Derives ((φ.and (φ.imp ψ)).imp ψ) := by
    refine .taut fun v g ↦ ?_
    simp only [Formula.propEval_imp, Formula.propEval_and]
    cases φ.propEval v g <;> cases ψ.propEval v g <;> rfl
  have hrm : TopoS4Derives ((Formula.know i (φ.and (φ.imp ψ))).imp (.know i ψ)) :=
    .rm i hmp
  exact TopoS4Derives.imp_trans (TopoS4Derives.imp_of_iff_right (.axR i φ (φ.imp ψ))) hrm

/-- Standard distribution axiom `K` ($(K_i (\varphi \to \psi) \land K_i \varphi) \to K_i \psi$)
derived in `TopoS4Derives`. -/
theorem topoS4_axK (i : I) (φ ψ : Formula I Var) :
    TopoS4Derives (((Formula.know i (φ.imp ψ)).and (.know i φ)).imp (.know i ψ)) := by
  have hswap : TopoS4Derives
      (((Formula.know i (φ.imp ψ)).and (.know i φ)).imp
        ((Formula.know i φ).and (.know i (φ.imp ψ)))) := by
    refine .taut fun v g ↦ ?_
    simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_know]
    cases g (.know i (φ.imp ψ)) <;> cases g (.know i φ) <;> rfl
  exact TopoS4Derives.imp_trans hswap (topoS4_axK_comm i φ ψ)

/-- Necessitation rule derived in `TopoS4Derives`: from $\vdash_{\mathrm{Top}} \varphi$ infer
$\vdash_{\mathrm{Top}} K_i \varphi$. -/
theorem topoS4_nec (i : I) {φ : Formula I Var} (h : TopoS4Derives φ) :
    TopoS4Derives (.know i φ) := by
  have htop : TopoS4Derives (Formula.top.imp φ) := by
    refine .mp h (.taut fun v g ↦ ?_)
    simp only [Formula.propEval_imp, Formula.propEval_top]
    cases φ.propEval v g <;> rfl
  exact .mp (.axN i) (.rm i htop)

/-- Every theorem of multi-modal `SystemS4` is derivable in `TopoS4Derives`. -/
theorem systemS4_to_topoS4 {φ : Formula I Var} (h : SystemS4 φ) : TopoS4Derives φ := by
  induction h with
  | taut ht => exact .taut ht
  | axK i ψ χ => exact topoS4_axK i ψ χ
  | ax ha =>
    rcases ha with ⟨i, ψ, rfl⟩ | ⟨i, ψ, rfl⟩
    · exact .axT i ψ
    · exact .ax4 i ψ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec i _ ih => exact topoS4_nec i ih

/-- `K_i ⊤ → ⊥` is not derivable in `SystemS4`. -/
theorem not_systemS4_know_top_imp_bot (i : I) :
    ¬ SystemS4 ((Formula.know i (.top : Formula I Var)).imp .bot) :=
  fun h ↦ not_topoS4Derives_know_top_imp_bot i (systemS4_to_topoS4 h)

/-- Every theorem of `TopoS4Derives` is derivable in multi-modal `SystemS4`, for arbitrary agent
and variable types `I : Type u`, `Var : Type v` without countability hypotheses. -/
theorem topoS4_to_systemS4 {φ : Formula I Var} (h : TopoS4Derives φ) : SystemS4 φ := by
  induction h with
  | taut ht => exact .taut ht
  | axR i ψ χ => exact Derives.know_and_iff i ψ χ
  | axT i ψ => exact .ax (.inl ⟨i, ψ, rfl⟩)
  | ax4 i ψ => exact .ax (.inr ⟨i, ψ, rfl⟩)
  | axN i => exact .nec i (.taut fun _ _ ↦ rfl)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | rm i _ ih => exact Derives.know_imp i ih

/-- Deductive equivalence of `TopoS4Derives` and `SystemS4` over arbitrary agent and variable
types. -/
theorem topoS4Derives_iff_systemS4 {φ : Formula I Var} : TopoS4Derives φ ↔ SystemS4 φ :=
  ⟨topoS4_to_systemS4, systemS4_to_topoS4⟩

/-- Strong completeness of `TopoS4Derives` over reflexive and transitive `SetRel` frames. -/
theorem imply_completeness_topoS4 {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsReflexiveFrame R → IsTransitiveFrame R →
        (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ TopoS4Derives (Formula.imply ps φ) := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS4 hvalid
  exact ⟨ps, hps, systemS4_to_topoS4 hd⟩

/-- Weak completeness of `TopoS4Derives` over reflexive and transitive `SetRel` frames. -/
theorem completeness_topoS4 {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsReflexiveFrame R → IsTransitiveFrame R → φ.ValidOnFrame R) :
    TopoS4Derives φ :=
  systemS4_to_topoS4 (completeness_systemS4 hvalid)

/-- Soundness and completeness of `TopoS4Derives` with respect to all reflexive and transitive
multi-agent `SetRel` frames. -/
theorem validS4Frames_iff_topoS4Derives {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsReflexiveFrame R → IsTransitiveFrame R → φ.ValidOnFrame R) ↔ TopoS4Derives φ := by
  rw [validS4Frames_iff_systemS4, topoS4Derives_iff_systemS4]

/-- Soundness and completeness of `TopoS4Derives` with respect to all reflexive and transitive
subcarrier `KripkeModel`s over `Set (Formula I Var)`. -/
theorem validS4KripkeModels_iff_topoS4Derives {φ : Formula I Var} :
    (∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsReflexive → M.IsTransitive → M.Satisfies w φ) ↔ TopoS4Derives φ := by
  rw [validS4KripkeModels_iff_systemS4, topoS4Derives_iff_systemS4]

/-- **Topological Soundness and Completeness of `TopoS4Derives`**: a formula is valid on all
multi-agent topological spaces `(W, τ)` iff it is derivable in `TopoS4Derives`. -/
theorem validTopologicalSpaces_iff_topoS4Derives {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (τ : I → TopologicalSpace W), φ.TopologicalValidOnSpace τ) ↔
      TopoS4Derives φ := by
  refine ⟨fun hvalid ↦ ?_, fun h _ τ ↦ h.topologicalSound τ⟩
  refine completeness_topoS4 fun W R hrefl htrans ↦ ?_
  rw [← topologicalValidOnSpace_alexandroffTopology_iff (hrefl := hrefl) (htrans := htrans)]
  exact hvalid W (alexandroffTopology R hrefl htrans)

/-- **Topological Soundness and Completeness of `SystemS4`**: a formula is valid on all
multi-agent topological spaces `(W, τ)` iff it is derivable in `SystemS4`. -/
theorem validTopologicalSpaces_iff_systemS4 {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (τ : I → TopologicalSpace W), φ.TopologicalValidOnSpace τ) ↔
      SystemS4 φ := by
  rw [validTopologicalSpaces_iff_topoS4Derives, topoS4Derives_iff_systemS4]

/-- Single-modality topological soundness and completeness (`I = Unit`): a formula is valid on all
single-agent topological spaces `(W, t)` iff it is derivable in `TopoS4Derives`. -/
theorem validSingleTopologicalSpace_iff_topoS4Derives {φ : Formula Unit Var} :
    (∀ (W : Type v) (t : TopologicalSpace W), φ.TopologicalValidOnSpace (fun _ : Unit ↦ t)) ↔
      TopoS4Derives φ := by
  rw [← validTopologicalSpaces_iff_topoS4Derives]
  constructor
  · intro h W τ
    have heq : (fun _ : Unit ↦ τ ()) = τ := funext fun () ↦ rfl
    simpa only [heq] using h W (τ ())
  · exact fun h W t ↦ h W (fun _ ↦ t)

/-! #### Concrete Non-Vacuity Witness on Sierpiński Space -/

/-- Sierpiński topology on `Bool`: a subset `U : Set Bool` is open iff `false ∈ U → true ∈ U`, so
the open sets are `∅`, `{true}`, and `Set.univ`. -/
@[instance_reducible]
def sierpinskiSpace : TopologicalSpace Bool where
  IsOpen U := false ∈ U → true ∈ U
  isOpen_univ _ := Set.mem_univ _
  isOpen_inter _ _ hs ht h := ⟨hs h.1, ht h.2⟩
  isOpen_sUnion _ hS := fun ⟨U, hUS, hU⟩ ↦ ⟨U, hUS, hS U hUS hU⟩

@[simp] theorem isOpen_sierpinskiSpace_iff {U : Set Bool} :
    @IsOpen Bool sierpinskiSpace U ↔ (false ∈ U → true ∈ U) := Iff.rfl

/-- `sierpinskiSpace` is strictly coarser than the discrete topology `⊥` on `Bool`. -/
theorem sierpinskiSpace_ne_bot : sierpinskiSpace ≠ (⊥ : TopologicalSpace Bool) := by
  intro h
  have hopen : @IsOpen Bool sierpinskiSpace {false} := h ▸ trivial
  have htf : true ∈ ({false} : Set Bool) := hopen (Set.mem_singleton false)
  exact Bool.false_ne_true.symm (Set.mem_singleton_iff.mp htf)

/-- `sierpinskiSpace` is strictly finer than the indiscrete topology `⊤` on `Bool`. -/
theorem sierpinskiSpace_ne_top : sierpinskiSpace ≠ (⊤ : TopologicalSpace Bool) := by
  intro h
  have hopen : @IsOpen Bool (⊤ : TopologicalSpace Bool) {true} :=
    h ▸ (fun hft ↦ False.elim (Bool.false_ne_true (Set.mem_singleton_iff.mp hft)))
  rcases TopologicalSpace.isOpen_top_iff {true} |>.mp hopen with h0 | h1
  · exact Set.singleton_ne_empty true h0
  · have hmem : false ∈ ({true} : Set Bool) := h1 ▸ Set.mem_univ false
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hmem)

/-- In `sierpinskiSpace`, `{true}` is open and coincides with its own interior. -/
theorem interior_sierpinskiSpace_singleton_true :
    @interior Bool sierpinskiSpace {true} = {true} := by
  let _ : TopologicalSpace Bool := sierpinskiSpace
  have hopen : IsOpen ({true} : Set Bool) :=
    fun hft ↦ False.elim (Bool.false_ne_true (Set.mem_singleton_iff.mp hft))
  exact hopen.interior_eq

/-- In `sierpinskiSpace`, `{false}` is not open and has empty interior. -/
theorem interior_sierpinskiSpace_singleton_false :
    @interior Bool sierpinskiSpace {false} = ∅ := by
  let _ : TopologicalSpace Bool := sierpinskiSpace
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  rw [mem_interior] at hb
  obtain ⟨U, hUsub, hUopen, hbU⟩ := hb
  cases b
  · exact Bool.false_ne_true.symm (Set.mem_singleton_iff.mp (hUsub (hUopen hbU)))
  · exact Bool.false_ne_true.symm (Set.mem_singleton_iff.mp (hUsub hbU))

/-- In `sierpinskiSpace`, when `x` is assigned to the open singleton `{true}`, the truth set of
$K_i p_x$ agrees with $\{true\}$ and `p → K_i p` is valid in that model. -/
theorem sierpinskiSpace_validInModel_var_imp_know_of_open (i : I) (x : Var) :
    ((Formula.var x).imp (.know i (.var x))).TopologicalValidInModel
      (fun _ ↦ sierpinskiSpace) (fun _ ↦ {true}) := by
  intro w hw
  rw [Formula.topologicalSatisfies_know_iff_mem_interior]
  have htr : (Formula.var x : Formula I Var).topologicalTruthSet
      (fun _ ↦ sierpinskiSpace) (fun _ ↦ {true}) = {true} := rfl
  rw [htr, interior_sierpinskiSpace_singleton_true]
  exact hw

/-- In `sierpinskiSpace`, the non-S4 schema `p → K_i p` fails at `false` under the valuation
sending `x` to the non-open singleton `{false}`. -/
theorem not_sierpinskiSpace_satisfies_var_imp_know (i : I) (x : Var) :
    ¬ ((Formula.var x).imp (.know i (.var x))).TopologicalSatisfies
      (fun _ ↦ sierpinskiSpace) (fun _ ↦ {false}) false := by
  intro h
  have hknow : (Formula.know i (.var x : Formula I Var)).TopologicalSatisfies
      (fun _ ↦ sierpinskiSpace) (fun _ ↦ {false}) false :=
    h (Set.mem_singleton false)
  rw [Formula.topologicalSatisfies_know_iff_mem_interior] at hknow
  have htr : (Formula.var x : Formula I Var).topologicalTruthSet
      (fun _ ↦ sierpinskiSpace) (fun _ ↦ {false}) = {false} := rfl
  rw [htr, interior_sierpinskiSpace_singleton_false] at hknow
  exact hknow

/-- `p → K_i p` is not derivable in `TopoS4Derives` (witnessed by `sierpinskiSpace`). -/
theorem not_topoS4Derives_var_imp_know (i : I) (x : Var) :
    ¬ TopoS4Derives ((Formula.var x).imp (.know i (.var x))) :=
  fun h ↦ not_sierpinskiSpace_satisfies_var_imp_know i x
    (h.topologicalSound (fun _ ↦ sierpinskiSpace) (fun _ ↦ {false}) false)

/-- `p → K_i p` is not derivable in `SystemS4` (witnessed by `sierpinskiSpace`). -/
theorem not_systemS4_var_imp_know (i : I) (x : Var) :
    ¬ SystemS4 ((Formula.var x).imp (.know i (.var x))) :=
  fun h ↦ not_topoS4Derives_var_imp_know i x (systemS4_to_topoS4 h)

end EquivalenceAndCompleteness

end Papers.arxiv_2404_14919
