module

/- Source paper attribution (adapted work):
Title: Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal
Logic
Authors: Xiaolong Liang, Yì N. Wáng
Source: arXiv:2407.00687 (v1), https://arxiv.org/abs/2407.00687v1
Published in: Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation
Artificial Intelligence (LNGAI 2024), pp. 9--31, College Publications, 2024.
Copyright: Copyright (c) 2024 Xiaolong Liang, Yì N. Wáng
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2407_00687.SyntaxSemantics

/-!
# Pointed Similarity-Model Examples, Non-Validities, and Modal Validities

Concrete pointed similarity models separating individual, mutual, common, distributed, and field
knowledge (Examples 2.3 and 2.5), refutations of the eight invalid implication schemes, validity of
$C_G \varphi \to D_G \varphi$, and the nine fundamental modal validities of Proposition 2.6.

## Main declarations

* `Papers.arxiv_2407_00687.example1Model`, `Papers.arxiv_2407_00687.example1_s1_alice`,
  `Papers.arxiv_2407_00687.example1_s1_bob`,
  `Papers.arxiv_2407_00687.example1_s1_not_printed_second`,
  `Papers.arxiv_2407_00687.example1_s1_dist`, `Papers.arxiv_2407_00687.example1_s1_field`:
  four-state model of Example 2.3 (Figure 1) and evaluation of its four statements at `s₁`.
* `Papers.arxiv_2407_00687.example2Model`, `Papers.arxiv_2407_00687.example2_s2_first`,
  `Papers.arxiv_2407_00687.example2_s2_second`, `Papers.arxiv_2407_00687.example2_s3_third`:
  four-state model of Example 2.5 (Figure 2) separating $C_{ab}, E_{ab}, D_{ab}, F_{ab}, K_a, K_b$.
* `Papers.arxiv_2407_00687.not_valid_common_imp_field` through
  `Papers.arxiv_2407_00687.not_valid_dist_imp_know`: refutations of all eight non-validities.
* `Papers.arxiv_2407_00687.valid_everyone_imp_dist`,
  `Papers.arxiv_2407_00687.valid_common_imp_dist`, and
  `Papers.arxiv_2407_00687.valid_know_imp`--`Papers.arxiv_2407_00687.valid_field_imp`:
  validities of Section 2.2 and Proposition 2.6.

## Source correspondence

* Section 2.2, Example 2.3 (`\label{ex1}`, Figure 1, `main.tex` lines 235--292): `example1Model`,
  `example1_s1_alice`, `example1_s1_bob`, `example1_s1_not_printed_second`, `example1_s1_dist`,
  `example1_s1_field`.
* Section 2.2, Example 2.5 (`\label{ex2}`, Figure 2, lines 326--360): `example2Model`,
  `example2_s2_first`, `example2_s2_second`, `example2_s3_third`.
* Section 2.2, Invalidities and $C_G \varphi \to D_G \varphi$ (lines 362--363):
  `not_valid_common_imp_field`--`not_valid_dist_imp_know`, `valid_common_imp_dist`.
* Section 2.2, Proposition 2.6 (lines 366--382): `valid_know_imp`--`valid_field_imp`.

## Formalization Notes

* In Example 2.3 (`\label{ex1}`, `main.tex` line 288 of `arXiv:2407.00687v1`), the second bulleted
  formula is printed as $K_b (p \wedge r) \land \neg (K_a q \vee K_a \neg q)$ alongside "(Bob knows
  that $p$ and $r$, but doesn't know whether $q$.)". Since Alice knows $\neg q$ at $s_1$
  (`example1_s1_alice`), the printed subscript $K_a$ makes the second conjunct false at $s_1$
  (`example1_s1_not_printed_second`); replacing $K_a$ by $K_b$ matches the prose gloss and holds at
  $s_1$ (`example1_s1_bob`).
-/

@[expose] public section

namespace Papers.arxiv_2407_00687

/-! ### Concrete Pointed Models: Example 1 and Example 2 -/

/-- Two-agent type `{alice, bob}` for Example 1 (`a` = Alice, `b` = Bob). -/
inductive Example1Agent | alice | bob deriving DecidableEq, Inhabited
/-- `Example1Agent` is finite. -/
instance instFintypeExample1Agent : Fintype Example1Agent :=
  ⟨{.alice, .bob}, fun x ↦ by cases x <;> simp⟩
/-- Three epistemic abilities `{alpha, beta, gamma}` for Example 1 (`α, β, γ`). -/
inductive Example1Ability | alpha | beta | gamma deriving DecidableEq, Inhabited
/-- Four states `{s1, s2, s3, s4}` of the pointed model in Example 1. -/
inductive Example1World | s1 | s2 | s3 | s4 deriving DecidableEq, Inhabited
/-- Three atomic propositions `{p, q, r}` for Example 1. -/
inductive Example1Prop | p | q | r deriving DecidableEq, Inhabited

/-- Edge-labeling function `E` of Example 1 (Figure 1). -/
def example1Edge : Example1World → Example1World → Set Example1Ability
  | .s1, .s1 | .s2, .s2 | .s3, .s3 | .s4, .s4 => Set.univ
  | .s1, .s2 | .s2, .s1 | .s3, .s4 | .s4, .s3 => {.alpha, .gamma}
  | .s1, .s3 | .s3, .s1 | .s2, .s4 | .s4, .s2 => {.alpha, .beta}
  | .s1, .s4 | .s4, .s1 | .s2, .s3 | .s3, .s2 => {.alpha}

/-- Agent capability assignment `C` of Example 1 (`C(a) = {α, β}`, `C(b) = {α, γ}`). -/
def example1Cap : Example1Agent → Set Example1Ability
  | .alice => {.alpha, .beta} | .bob => {.alpha, .gamma}

/-- Propositional valuation `ν` of Example 1 (`ν(s₁) = {p, r}`, `ν(s₂) = {p, q, r}`,
`ν(s₃) = {p}`, `ν(s₄) = {p, q}`). -/
def example1Val : Example1World → Set Example1Prop
  | .s1 => {.p, .r} | .s2 => {.p, .q, .r} | .s3 => {.p} | .s4 => {.p, .q}

/-- The four-state weighted similarity model `M` of Example 1 (Figure 1). -/
def example1Model : SimilarityModel Example1Prop Example1Agent where
  World := Example1World
  world_nonempty := ⟨.s1⟩
  Ability := Example1Ability
  edge := example1Edge
  cap := example1Cap
  val := example1Val
  positivity s t h := by
    have hβ : Example1Ability.beta ∈ example1Edge s t := h.symm ▸ trivial
    have hγ : Example1Ability.gamma ∈ example1Edge s t := h.symm ▸ trivial
    cases s <;> cases t <;> simp [example1Edge] at hβ hγ ⊢
  symm s t := by cases s <;> cases t <;> rfl

/-- First sentence of Example 1 at `s₁`: `K_a (p ∧ ¬q) ∧ ¬(K_a r ∨ K_a ¬r)`. -/
theorem example1_s1_alice :
    example1Model.Satisfies .s1
      ((Formula.know .alice ((Formula.var .p).and (Formula.neg (.var .q)))).and
        (Formula.neg ((Formula.know .alice (.var .r)).or
          (Formula.know .alice (Formula.neg (.var .r)))))) := by
  dsimp only [example1Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg,
    SimilarityModel.satisfies_or, SimilarityModel.satisfies_know, SimilarityModel.satisfies_var,
    not_or]
  refine ⟨fun t ht ↦ ?_, fun hr ↦ absurd (hr .s3 fun _ hx ↦ hx) (by simp [example1Val]),
    fun hnr ↦ hnr .s1 (fun _ _ ↦ trivial) (by simp [example1Val])⟩
  cases t with
  | s1 | s3 => simp [example1Val]
  | s2 | s4 =>
    have hβ : Example1Ability.beta ∈ example1Edge .s1 _ := ht (by simp [example1Cap])
    simp [example1Edge] at hβ

/-- Second sentence of Example 1 at `s₁` (matching the prose gloss for Bob):
`K_b (p ∧ r) ∧ ¬(K_b q ∨ K_b ¬q)`. -/
theorem example1_s1_bob :
    example1Model.Satisfies .s1
      ((Formula.know .bob ((Formula.var .p).and (.var .r))).and
        (Formula.neg ((Formula.know .bob (.var .q)).or
          (Formula.know .bob (Formula.neg (.var .q)))))) := by
  dsimp only [example1Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg,
    SimilarityModel.satisfies_or, SimilarityModel.satisfies_know, SimilarityModel.satisfies_var,
    not_or]
  refine ⟨fun t ht ↦ ?_, fun hq ↦ absurd (hq .s1 fun _ _ ↦ trivial) (by simp [example1Val]),
    fun hnq ↦ hnq .s2 (fun _ hx ↦ hx) (by simp [example1Val])⟩
  cases t with
  | s1 | s2 => simp [example1Val]
  | s3 | s4 =>
    have hγ : Example1Ability.gamma ∈ example1Edge .s1 _ := ht (by simp [example1Cap])
    simp [example1Edge] at hγ

/-- Refutation of the literal printed second bullet `K_b (p ∧ r) ∧ ¬(K_a q ∨ K_a ¬q)` at `s₁`. -/
theorem example1_s1_not_printed_second :
    ¬ example1Model.Satisfies .s1
      ((Formula.know .bob ((Formula.var .p).and (.var .r))).and
        (Formula.neg ((Formula.know .alice (.var .q)).or
          (Formula.know .alice (Formula.neg (.var .q)))))) := by
  have halice := example1_s1_alice; intro h; dsimp only [example1Model] at halice h
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg,
    SimilarityModel.satisfies_or, SimilarityModel.satisfies_know] at halice h
  exact h.2 (Or.inr fun t ht ↦ (halice.1 t ht).2)

/-- Third sentence of Example 1 at `s₁`: `D_{ab} (p ∧ ¬q ∧ r)`. -/
theorem example1_s1_dist :
    example1Model.Satisfies .s1
      (Formula.dist (Group.pair .alice .bob)
        ((Formula.var .p).and ((Formula.neg (.var .q)).and (.var .r)))) := by
  dsimp only [example1Model]; rw [SimilarityModel.satisfies_dist]; intro t ht
  have hβ : Example1Ability.beta ∈ example1Edge .s1 t :=
    ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.alice, by simp, by simp [example1Cap]⟩)
  have hγ : Example1Ability.gamma ∈ example1Edge .s1 t :=
    ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.bob, by simp, by simp [example1Cap]⟩)
  cases t <;> simp_all [example1Edge, example1Val]

/-- Fourth sentence of Example 1 at `s₁`:
`F_{ab} p ∧ ¬(F_{ab} q ∨ F_{ab} ¬q) ∧ ¬(F_{ab} r ∨ F_{ab} ¬r)`. -/
theorem example1_s1_field :
    example1Model.Satisfies .s1
      ((Formula.field (Group.pair .alice .bob) (.var .p)).and
        ((Formula.neg ((Formula.field (Group.pair .alice .bob) (.var .q)).or
            (Formula.field (Group.pair .alice .bob) (Formula.neg (.var .q))))).and
          (Formula.neg ((Formula.field (Group.pair .alice .bob) (.var .r)).or
            (Formula.field (Group.pair .alice .bob) (Formula.neg (.var .r))))))) := by
  dsimp only [example1Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg,
    SimilarityModel.satisfies_or, SimilarityModel.satisfies_field, SimilarityModel.satisfies_var,
    SimilarityModel.fieldCap_def, not_or]
  have hc : ∀ t : Example1World,
      (⋂ a ∈ (Group.pair Example1Agent.alice .bob).carrier, example1Cap a) ⊆
        example1Edge .s1 t := fun t x hx ↦ by
    have h1 := Set.mem_iInter₂.mp hx .alice (by simp)
    have h2 := Set.mem_iInter₂.mp hx .bob (by simp)
    cases x <;> cases t <;> simp_all [example1Cap, example1Edge]
  exact ⟨fun t _ ↦ by cases t <;> simp [example1Val],
    ⟨fun hq ↦ absurd (hq .s1 (hc .s1)) (by simp [example1Val]),
     fun hnq ↦ hnq .s2 (hc .s2) (by simp [example1Val])⟩,
    ⟨fun hr ↦ absurd (hr .s3 (hc .s3)) (by simp [example1Val]),
     fun hnr ↦ hnr .s1 (hc .s1) (by simp [example1Val])⟩⟩

/-- Two-agent type `{a, b}` for Example 2. -/
inductive Example2Agent | a | b deriving DecidableEq, Inhabited
/-- `Example2Agent` is finite. -/
instance instFintypeExample2Agent : Fintype Example2Agent :=
  ⟨{.a, .b}, fun x ↦ by cases x <;> simp⟩
/-- Three epistemic abilities `{lam, pi, mu}` (`λ, π, μ`) for Example 2. -/
inductive Example2Ability | lam | pi | mu deriving DecidableEq, Inhabited
/-- Four states `{s1, s2, s3, s4}` of the model in Example 2 (Figure 2). -/
inductive Example2World | s1 | s2 | s3 | s4 deriving DecidableEq, Inhabited
/-- Three atomic propositions `{p, q, r}` for Example 2. -/
inductive Example2Prop | p | q | r deriving DecidableEq, Inhabited

/-- Edge-labeling function `E` of Example 2 (Figure 2), with unlabeled pairs assigned `∅`. -/
def example2Edge : Example2World → Example2World → Set Example2Ability
  | .s1, .s1 | .s1, .s2 | .s2, .s1 => {.lam}
  | .s2, .s2 | .s3, .s3 => Set.univ
  | .s2, .s3 | .s3, .s2 | .s4, .s4 => {.lam, .pi}
  | .s3, .s4 | .s4, .s3 => {.lam, .mu}
  | .s1, .s3 | .s3, .s1 | .s1, .s4 | .s4, .s1 | .s2, .s4 | .s4, .s2 => ∅

/-- Capability assignment `C` of Example 2 (`C(a) = {λ, π}`, `C(b) = {λ, μ}`). -/
def example2Cap : Example2Agent → Set Example2Ability
  | .a => {.lam, .pi} | .b => {.lam, .mu}

/-- Valuation `ν` of Example 2 (`ν(s₁) = {q}`, `ν(s₂) = {p, q}`, `ν(s₃) = {p, q, r}`,
`ν(s₄) = {p}`). -/
def example2Val : Example2World → Set Example2Prop
  | .s1 => {.q} | .s2 => {.p, .q} | .s3 => {.p, .q, .r} | .s4 => {.p}

/-- The four-state weighted similarity model `M` of Example 2 (Figure 2). -/
def example2Model : SimilarityModel Example2Prop Example2Agent where
  World := Example2World
  world_nonempty := ⟨.s1⟩
  Ability := Example2Ability
  edge := example2Edge
  cap := example2Cap
  val := example2Val
  positivity s t h := by
    have hπ : Example2Ability.pi ∈ example2Edge s t := h.symm ▸ trivial
    have hμ : Example2Ability.mu ∈ example2Edge s t := h.symm ▸ trivial
    cases s <;> cases t <;> simp [example2Edge] at hπ hμ ⊢
  symm s t := by cases s <;> cases t <;> rfl

private abbrev ex2Step (s t : Example2World) : Prop :=
  ∃ ag ∈ (Group.pair Example2Agent.a .b).carrier, example2Cap ag ⊆ example2Edge s t

private lemma ex2Step_not_s1 {s t : Example2World} (hs : s ≠ .s1) (hstep : ex2Step s t) :
    t ≠ .s1 := by
  rintro rfl; rcases hstep with ⟨ag, _, hcap⟩
  cases ag with
  | a =>
    have hπ : Example2Ability.pi ∈ example2Edge s .s1 := hcap (by simp [example2Cap])
    cases s <;> simp [example2Edge] at hπ
  | b =>
    have hμ : Example2Ability.mu ∈ example2Edge s .s1 := hcap (by simp [example2Cap])
    cases s <;> simp [example2Edge] at hμ

private lemma ex2TransGen_not_s1 {s t : Example2World} (hs : s ≠ .s1)
    (hpath : Relation.TransGen ex2Step s t) : t ≠ .s1 := by
  induction hpath with
  | single hstep => exact ex2Step_not_s1 hs hstep
  | tail _ hstep ih => exact ex2Step_not_s1 ih hstep

/-- First conjunction of Example 2 at `s₂`:
`M, s₂ ⊨ C_{ab} p ∧ E_{ab} p ∧ D_{ab} p ∧ ¬F_{ab} p`. -/
theorem example2_s2_first :
    example2Model.Satisfies .s2
      ((Formula.common (Group.pair .a .b) (.var .p)).and
        ((Formula.everyone (Group.pair .a .b) (.var .p)).and
          ((Formula.dist (Group.pair .a .b) (.var .p)).and
            (Formula.neg (Formula.field (Group.pair .a .b) (.var .p)))))) := by
  dsimp only [example2Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_common_iff_transGen,
    SimilarityModel.satisfies_everyone_iff_groupStep, SimilarityModel.satisfies_dist,
    SimilarityModel.satisfies_neg, SimilarityModel.satisfies_field, SimilarityModel.satisfies_var]
  refine ⟨fun t hpath ↦ ?_, fun t hstep ↦ ?_, fun t ht ↦ ?_, fun hf ↦ ?_⟩
  · have hne := ex2TransGen_not_s1 (by decide) hpath; cases t <;> simp_all [example2Val]
  · have hne := ex2Step_not_s1 (by decide) hstep; cases t <;> simp_all [example2Val]
  · have hμ : Example2Ability.mu ∈ example2Edge .s2 t :=
      ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.b, by simp, by simp [example2Cap]⟩)
    cases t <;> simp_all [example2Edge, example2Val]
  · refine absurd (hf .s1 fun x hx ↦ ?_) (by simp [example2Val])
    have ha := (SimilarityModel.mem_fieldCap_iff _ _ x).mp hx .a (by simp)
    have hb := (SimilarityModel.mem_fieldCap_iff _ _ x).mp hx .b (by simp)
    cases x <;> simp_all [example2Cap, example2Edge]

/-- Second conjunction of Example 2 at `s₂`:
`M, s₂ ⊨ F_{ab} q ∧ E_{ab} q ∧ D_{ab} q ∧ ¬C_{ab} q`. -/
theorem example2_s2_second :
    example2Model.Satisfies .s2
      ((Formula.field (Group.pair .a .b) (.var .q)).and
        ((Formula.everyone (Group.pair .a .b) (.var .q)).and
          ((Formula.dist (Group.pair .a .b) (.var .q)).and
            (Formula.neg (Formula.common (Group.pair .a .b) (.var .q)))))) := by
  dsimp only [example2Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_field,
    SimilarityModel.satisfies_everyone_iff_groupStep, SimilarityModel.satisfies_dist,
    SimilarityModel.satisfies_neg, SimilarityModel.satisfies_common_iff_transGen,
    SimilarityModel.satisfies_var]
  refine ⟨fun t ht ↦ ?_, fun t hstep ↦ ?_, fun t ht ↦ ?_, fun hc ↦ ?_⟩
  · have hlam : Example2Ability.lam ∈ example2Edge .s2 t :=
      ht ((SimilarityModel.mem_fieldCap_iff _ _ _).mpr fun ag _ ↦ by
        cases ag <;> simp [example2Cap])
    cases t <;> simp_all [example2Edge, example2Val]
  · rcases hstep with ⟨ag, _, hcap⟩
    cases ag with
    | a =>
      have hπ : Example2Ability.pi ∈ example2Edge .s2 t := hcap (by simp [example2Cap])
      cases t <;> simp_all [example2Edge, example2Val]
    | b =>
      have hμ : Example2Ability.mu ∈ example2Edge .s2 t := hcap (by simp [example2Cap])
      cases t <;> simp_all [example2Edge, example2Val]
  · have hμ : Example2Ability.mu ∈ example2Edge .s2 t :=
      ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.b, by simp, by simp [example2Cap]⟩)
    cases t <;> simp_all [example2Edge, example2Val]
  · have h23 : ex2Step .s2 .s3 := ⟨.a, by simp, fun _ hx ↦ hx⟩
    have h34 : ex2Step .s3 .s4 := ⟨.b, by simp, fun _ hx ↦ hx⟩
    have hpath : Relation.TransGen ex2Step .s2 .s4 :=
      Relation.TransGen.tail (Relation.TransGen.single h23) h34
    exact absurd (hc .s4 hpath) (by simp [example2Val])

/-- Third conjunction of Example 2 at `s₃`:
`M, s₃ ⊨ D_{ab} r ∧ ¬K_a r ∧ ¬K_b r ∧ ¬E_{ab} r`. -/
theorem example2_s3_third :
    example2Model.Satisfies .s3
      ((Formula.dist (Group.pair .a .b) (.var .r)).and
        ((Formula.neg (Formula.know .a (.var .r))).and
          ((Formula.neg (Formula.know .b (.var .r))).and
            (Formula.neg (Formula.everyone (Group.pair .a .b) (.var .r)))))) := by
  dsimp only [example2Model]
  simp only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_dist,
    SimilarityModel.satisfies_neg, SimilarityModel.satisfies_everyone,
    SimilarityModel.satisfies_know, SimilarityModel.satisfies_var]
  refine ⟨fun t ht ↦ ?_, fun ha ↦ absurd (ha .s2 fun _ hx ↦ hx) (by simp [example2Val]),
    fun hb ↦ absurd (hb .s4 fun _ hx ↦ hx) (by simp [example2Val]),
    fun he ↦ absurd (he .a (by simp) .s2 fun _ hx ↦ hx) (by simp [example2Val])⟩
  have hπ : Example2Ability.pi ∈ example2Edge .s3 t :=
    ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.a, by simp, by simp [example2Cap]⟩)
  have hμ : Example2Ability.mu ∈ example2Edge .s3 t :=
    ht ((SimilarityModel.mem_distCap_iff _ _ _).mpr ⟨.b, by simp, by simp [example2Cap]⟩)
  cases t <;> simp_all [example2Edge, example2Val]

/-! ### Non-Validities and Fundamental Modal Validities -/

section Invalidities

universe w w'

private lemma not_isValid_of_example2 {φ ψ : Formula Example2Prop Example2Agent}
    {s : example2Model.World} (hφ : example2Model.Satisfies s φ)
    (hψ : ¬ example2Model.Satisfies s ψ) : ¬ IsValid.{0, 0, w, w'} (Formula.imp φ ψ) := fun hval ↦
  hψ <| (example2Model.satisfies_imp s φ ψ).mp
    ((SimilarityModel.satisfies_ulift_iff example2Model (ULift.up s) _).mp
      (hval (example2Model.ulift.{w, w', 0, 0, 0, 0}) (ULift.up s))) hφ

private abbrev ex2ab : Group Example2Agent := Group.pair .a .b

private lemma ex2_s2_first_parts :
    let s : example2Model.World := Example2World.s2
    example2Model.Satisfies s (.common ex2ab (.var .p)) ∧
      example2Model.Satisfies s (.everyone ex2ab (.var .p)) ∧
      example2Model.Satisfies s (.dist ex2ab (.var .p)) ∧
      ¬ example2Model.Satisfies s (.field ex2ab (.var .p)) := by
  have h := example2_s2_first; dsimp only [example2Model] at h ⊢
  simpa only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg] using h

private lemma ex2_s2_second_parts :
    let s : example2Model.World := Example2World.s2
    example2Model.Satisfies s (.field ex2ab (.var .q)) ∧
      example2Model.Satisfies s (.everyone ex2ab (.var .q)) ∧
      example2Model.Satisfies s (.dist ex2ab (.var .q)) ∧
      ¬ example2Model.Satisfies s (.common ex2ab (.var .q)) := by
  have h := example2_s2_second; dsimp only [example2Model] at h ⊢
  simpa only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg] using h

private lemma ex2_s3_third_parts :
    let s : example2Model.World := Example2World.s3
    example2Model.Satisfies s (.dist ex2ab (.var .r)) ∧
      ¬ example2Model.Satisfies s (.know .a (.var .r)) ∧
      ¬ example2Model.Satisfies s (.know .b (.var .r)) ∧
      ¬ example2Model.Satisfies s (.everyone ex2ab (.var .r)) := by
  have h := example2_s3_third; dsimp only [example2Model] at h ⊢
  simpa only [SimilarityModel.satisfies_and, SimilarityModel.satisfies_neg] using h

/-- The implication scheme `C_G φ → F_G φ` is not valid (`⊭ C_{ab} p → F_{ab} p`). -/
theorem not_valid_common_imp_field : ¬ IsValid.{0, 0, w, w'}
    (.imp (.common (Group.pair Example2Agent.a .b) (.var Example2Prop.p))
      (.field (Group.pair .a .b) (.var .p))) :=
  not_isValid_of_example2 ex2_s2_first_parts.1 ex2_s2_first_parts.2.2.2
/-- The implication scheme `E_G φ → F_G φ` is not valid (`⊭ E_{ab} p → F_{ab} p`). -/
theorem not_valid_everyone_imp_field : ¬ IsValid.{0, 0, w, w'}
    (.imp (.everyone (Group.pair Example2Agent.a .b) (.var Example2Prop.p))
      (.field (Group.pair .a .b) (.var .p))) :=
  not_isValid_of_example2 ex2_s2_first_parts.2.1 ex2_s2_first_parts.2.2.2
/-- The implication scheme `D_G φ → F_G φ` is not valid (`⊭ D_{ab} p → F_{ab} p`). -/
theorem not_valid_dist_imp_field : ¬ IsValid.{0, 0, w, w'}
    (.imp (.dist (Group.pair Example2Agent.a .b) (.var Example2Prop.p))
      (.field (Group.pair .a .b) (.var .p))) :=
  not_isValid_of_example2 ex2_s2_first_parts.2.2.1 ex2_s2_first_parts.2.2.2
/-- The implication scheme `F_G φ → C_G φ` is not valid (`⊭ F_{ab} q → C_{ab} q`). -/
theorem not_valid_field_imp_common : ¬ IsValid.{0, 0, w, w'}
    (.imp (.field (Group.pair Example2Agent.a .b) (.var Example2Prop.q))
      (.common (Group.pair .a .b) (.var .q))) :=
  not_isValid_of_example2 ex2_s2_second_parts.1 ex2_s2_second_parts.2.2.2
/-- The implication scheme `E_G φ → C_G φ` is not valid (`⊭ E_{ab} q → C_{ab} q`). -/
theorem not_valid_everyone_imp_common : ¬ IsValid.{0, 0, w, w'}
    (.imp (.everyone (Group.pair Example2Agent.a .b) (.var Example2Prop.q))
      (.common (Group.pair .a .b) (.var .q))) :=
  not_isValid_of_example2 ex2_s2_second_parts.2.1 ex2_s2_second_parts.2.2.2
/-- The implication scheme `D_G φ → C_G φ` is not valid (`⊭ D_{ab} q → C_{ab} q`). -/
theorem not_valid_dist_imp_common : ¬ IsValid.{0, 0, w, w'}
    (.imp (.dist (Group.pair Example2Agent.a .b) (.var Example2Prop.q))
      (.common (Group.pair .a .b) (.var .q))) :=
  not_isValid_of_example2 ex2_s2_second_parts.2.2.1 ex2_s2_second_parts.2.2.2
/-- The implication scheme `D_G φ → E_G φ` is not valid (`⊭ D_{ab} r → E_{ab} r`). -/
theorem not_valid_dist_imp_everyone : ¬ IsValid.{0, 0, w, w'}
    (.imp (.dist (Group.pair Example2Agent.a .b) (.var Example2Prop.r))
      (.everyone (Group.pair .a .b) (.var .r))) :=
  not_isValid_of_example2 ex2_s3_third_parts.1 ex2_s3_third_parts.2.2.2
/-- The implication scheme `D_G φ → K_a φ` (`a ∈ G`) is not valid (`⊭ D_{ab} r → K_a r`). -/
theorem not_valid_dist_imp_know :
    Example2Agent.a ∈ Group.pair Example2Agent.a .b ∧ ¬ IsValid.{0, 0, w, w'}
      (.imp (.dist (Group.pair Example2Agent.a .b) (.var Example2Prop.r))
        (.know .a (.var .r))) :=
  ⟨by simp, not_isValid_of_example2 ex2_s3_third_parts.1 ex2_s3_third_parts.2.1⟩

end Invalidities

section Validities

universe u v w w'

variable {PropVar : Type u} {Ag : Type v}

/-- Mutual knowledge implies distributed knowledge: `⊨ E_G φ → D_G φ`. -/
theorem valid_everyone_imp_dist (G : Group Ag) (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} (Formula.imp (Formula.everyone G φ) (Formula.dist G φ)) := by
  intro M s
  simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_everyone_iff_groupStep,
    SimilarityModel.satisfies_dist]
  intro he t hcap; obtain ⟨a, ha⟩ := G.exists_mem
  exact he t ⟨a, ha, fun x hx ↦ hcap ((M.mem_distCap_iff G x).mpr ⟨a, ha, hx⟩)⟩

/-- Common knowledge implies distributed knowledge: `⊨ C_G φ → D_G φ`. -/
theorem valid_common_imp_dist (G : Group Ag) (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} (Formula.imp (Formula.common G φ) (Formula.dist G φ)) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_common]
  exact fun hc ↦ (M.satisfies_imp s _ _).mp (valid_everyone_imp_dist G φ M s) (hc 1 Nat.zero_lt_one)

/-- Validity of distribution axiom `K` (`⊨ K_a (φ → ψ) → (K_a φ → K_a ψ)`). -/
theorem valid_know_imp (a : Ag) (φ ψ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ))) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_know]
  exact fun h₁ h₂ t ht ↦ h₁ t ht (h₂ t ht)

/-- Validity of symmetry axiom `B` (`⊨ φ → K_a ¬K_a ¬φ`). -/
theorem valid_know_symm (a : Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp φ (.know a (.neg (.know a (.neg φ))))) := by
  intro M s
  simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_know,
    SimilarityModel.satisfies_neg]
  exact fun hφ t hst hkt ↦ hkt s (M.symm s t ▸ hst) hφ

/-- Validity of fixed-point unfolding `(C1)` (`⊨ C_G φ → ⋀_{a ∈ G} K_a (φ ∧ C_G φ)`). -/
theorem valid_common_unfold (G : Group Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp (.common G φ) (Formula.everyone G (φ.and (.common G φ)))) := by
  intro M s
  simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_common_iff_transGen,
    SimilarityModel.satisfies_everyone_iff_groupStep, SimilarityModel.satisfies_and]
  exact fun hc t hstep ↦
    ⟨hc t (Relation.TransGen.single hstep), fun u hpath ↦ hc u (Relation.TransGen.head hstep hpath)⟩

/-- Validity of singleton collapse `(D1)` (`⊨ D_{a} φ ↔ K_a φ`). -/
theorem valid_dist_singleton (a : Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.iff (.dist (Group.singleton a) φ) (.know a φ)) := fun _ _ ↦ by simp

/-- Validity of group monotonicity `(D2)` (`G ⊆ H → ⊨ D_G φ → D_H φ`). -/
theorem valid_dist_mono {G H : Group Ag} (h : G ⊆ H) (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} (Formula.imp (.dist G φ) (.dist H φ)) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_dist]
  exact fun hd t ht ↦ hd t (Set.Subset.trans (M.distCap_mono h) ht)

/-- Validity of symmetry `(BD)` (`⊨ φ → D_G ¬D_G ¬φ`). -/
theorem valid_dist_symm (G : Group Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp φ (.dist G (.neg (.dist G (.neg φ))))) := by
  intro M s
  simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_dist,
    SimilarityModel.satisfies_neg]
  exact fun hφ t hst hdt ↦ hdt s (M.symm s t ▸ hst) hφ

/-- Validity of distribution `(KD)` (`⊨ D_G (φ → ψ) → (D_G φ → D_G ψ)`). -/
theorem valid_dist_imp (G : Group Ag) (φ ψ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp (.dist G (.imp φ ψ)) (.imp (.dist G φ) (.dist G ψ))) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_dist]
  exact fun h₁ h₂ t ht ↦ h₁ t ht (h₂ t ht)

/-- Validity of singleton collapse `(F1)` (`⊨ F_{a} φ ↔ K_a φ`). -/
theorem valid_field_singleton (a : Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.iff (.field (Group.singleton a) φ) (.know a φ)) := fun _ _ ↦ by simp

/-- Validity of group antitonicity `(F2)` (`H ⊆ G → ⊨ F_G φ → F_H φ`). -/
theorem valid_field_anti {G H : Group Ag} (h : H ⊆ G) (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} (Formula.imp (.field G φ) (.field H φ)) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_field]
  exact fun hf t ht ↦ hf t (Set.Subset.trans (M.fieldCap_anti h) ht)

/-- Validity of symmetry `(BF)` (`⊨ φ → F_G ¬F_G ¬φ`). -/
theorem valid_field_symm (G : Group Ag) (φ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp φ (.field G (.neg (.field G (.neg φ))))) := by
  intro M s
  simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_field,
    SimilarityModel.satisfies_neg]
  exact fun hφ t hst hft ↦ hft s (M.symm s t ▸ hst) hφ

/-- Validity of distribution `(KF)` (`⊨ F_G (φ → ψ) → (F_G φ → F_G ψ)`). -/
theorem valid_field_imp (G : Group Ag) (φ ψ : Formula PropVar Ag) : IsValid.{u, v, w, w'}
    (Formula.imp (.field G (.imp φ ψ)) (.imp (.field G φ) (.field G ψ))) := by
  intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_field]
  exact fun h₁ h₂ t ht ↦ h₁ t ht (h₂ t ht)

end Validities

end Papers.arxiv_2407_00687
