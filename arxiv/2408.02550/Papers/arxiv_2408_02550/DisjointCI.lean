module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.Defs
public import Papers.arxiv_2408_02550.EntropyTools

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs

/-!
# Reduction from General Bounded CI Implication to Disjoint Bounded CI Implication

Formalization of Section 6 of Michał Makowski's paper
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`), constructing the reduction `reduceToDisjointCI` from
`Bounded CI Implication` (and `Constant-bounded CI Implication`) to its pairwise-disjoint
variant (`Disjoint Bounded CI Implication` and `Disjoint Constant-bounded CI Implication`) and
proving its semantic equivalence. Polynomial-time computability is proved in `DisjointCIPoly`.

## Main declarations

- **Range-restricted information measures & resolvability predicates**: `rvCMI`, `rvCE`,
  `predResc`, `predResc_def`, `predResc_iff`, `predRes`, `predRes_def`, `predRes_iff`,
  `predResThree`, `predResThree_def`, `predResThree_iff`, `predEqres`, `predEqres_def`,
  `predEqres_iff`.
- **Gács–Körner common-part & exchange lemmas**: `predRes_iff_exists_predResThree`,
  `exists_common_part_of_predResThree`, `predResc_func_equiv`, `predEqres_iff_condEntropyBits`,
  `subTuple`, `lemma_xy_left`, `lemma_xy_right`.
- **Disjoint CI reduction (`thm:disjoint`)**: `reduceToDisjointCI`,
  `reduceToDisjointCI_bounds_mem`, `reduceToDisjointCI_bounds_mem_rev`,
  `reduceToDisjointCI_isDisjoint`, `reduceToDisjointCI_isConstantBounded`,
  `mem_boundedCILang_iff_reduceToDisjointCI`.

## Source correspondence

- `ci-conexptime.tex`, Section 6:
  predicates $\mathrm{Res}_c$, $\mathrm{Res}$, $\mathrm{Res}_3$, $\mathrm{Eqres}$, common-part
  characterization via the double Markov property, two-way functional equivalence characterization
  of $\mathrm{Eqres}$, exchange lemma, and semantic equivalence of Theorem
  `\label{thm:disjoint}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

/-! ### Section 1: Range-Restricted Information Helpers and Resolvability Predicates -/

section Resolvability
private noncomputable def rvImgFinset {Ω α : Type*} [Fintype Ω] (X : Ω → α) : Finset α :=
  @Finset.image Ω α (Classical.decEq α) X Finset.univ
private noncomputable instance instFintypeRvImg {Ω α : Type*} [Fintype Ω] (X : Ω → α) :
    Fintype {a : α // a ∈ rvImgFinset X} := @Finset.fintypeCoeSort α (rvImgFinset X)
private noncomputable def restrictRV {Ω α : Type*} [Fintype Ω] (X : Ω → α) (ω : Ω) :
    {a : α // a ∈ rvImgFinset X} :=
  ⟨X ω, (@Finset.mem_image Ω α (Classical.decEq α) X Finset.univ (X ω)).2
    ⟨ω, Finset.mem_univ ω, rfl⟩⟩

/-- Base-2 conditional mutual information $I(X; Y \mid Z)$ for discrete random variables on a
finite sample space `Ω`, evaluated by restricting each variable to its finite image. -/
noncomputable def rvCMI {Ω α β γ : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  @condMutualInfoBits Ω _ _ _ (instFintypeRvImg X) (instFintypeRvImg Y) (instFintypeRvImg Z)
    p (restrictRV X) (restrictRV Y) (restrictRV Z)

/-- Base-2 conditional entropy $H(X \mid Y)$ for discrete random variables on a finite sample
space `Ω`, evaluated by restricting each variable to its finite image. -/
noncomputable def rvCE {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  @condEntropyBits Ω _ _ (instFintypeRvImg X) (instFintypeRvImg Y) p (restrictRV X) (restrictRV Y)
private lemma supportCardRV_comp_inj {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α)
    {f : α → β} (hf : Function.Injective f) : supportCardRV p (f ∘ X) = supportCardRV p X := by
  classical
  rw [supportCardRV_def, supportCardRV_def]
  convert Finset.card_image_of_injective _ hf using 2; rw [← Finset.image_image]
private lemma ce_of_fun {Ω α β : Type*} [Fintype α] [Fintype β] {p : PMF Ω}
    {X : Ω → α} {Y : Ω → β} (g : β → α) (h : ∀ ω ∈ p.support, X ω = g (Y ω)) :
    condEntropyBits p X Y = 0 := (condEntropyBits_eq_zero_iff_exists_fun p X Y).2 ⟨g, h⟩
private lemma ce_id {Ω α : Type*} [Fintype α] (p : PMF Ω) (X : Ω → α) :
    condEntropyBits p X X = 0 := condEntropyBits_comp_self p id X
private lemma ce_swap {Ω α β : Type*} [Fintype α] [Fintype β] (p : PMF Ω)
    (A : Ω → α) (B : Ω → β) : condEntropyBits p (fun ω ↦ (A ω, B ω)) (fun ω ↦ (B ω, A ω)) = 0 :=
  ce_of_fun Prod.swap fun _ _ ↦ rfl
private lemma cmi_congr_func_right {Ω α β β' γ : Type*} [Fintype α] [Fintype β]
    [Fintype β'] [Fintype γ] {p : PMF Ω} {Y : Ω → β} {Y' : Ω → β'} (h1 : condEntropyBits p Y' Y = 0)
    (h2 : condEntropyBits p Y Y' = 0) (X : Ω → α) (Z : Ω → γ) :
    condMutualInfoBits p X Y' Z = condMutualInfoBits p X Y Z := by
  rw [condMutualInfoBits_comm, condMutualInfoBits_congr_func_left h1 h2, condMutualInfoBits_comm]
private lemma cmi_congr_all {Ω α α' β β' γ γ' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ'] {p : PMF Ω}
    {X : Ω → α} {X' : Ω → α'} {Y : Ω → β} {Y' : Ω → β'} {Z : Ω → γ} {Z' : Ω → γ'}
    (hX1 : condEntropyBits p X' X = 0) (hX2 : condEntropyBits p X X' = 0)
    (hY1 : condEntropyBits p Y' Y = 0) (hY2 : condEntropyBits p Y Y' = 0)
    (hZ1 : condEntropyBits p Z' Z = 0) (hZ2 : condEntropyBits p Z Z' = 0) :
    condMutualInfoBits p X' Y' Z' = condMutualInfoBits p X Y Z := by
  rw [condMutualInfoBits_congr_func_left hX1 hX2, cmi_congr_func_right hY1 hY2,
    condMutualInfoBits_congr_func_cond hZ1 hZ2]
private lemma condEntropyBits_restrictRV_left {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω)
    (X : Ω → α) : @condEntropyBits Ω _ _ (instFintypeRvImg X) _ p (restrictRV X) X = 0 := by
  classical
  refine ce_of_fun (fun a ↦ if ha : a ∈ rvImgFinset X then ⟨a, ha⟩ else
      restrictRV X p.support_nonempty.some) fun ω _ ↦ ?_
  have hmem : X ω ∈ rvImgFinset X := (restrictRV X ω).2; simp only [dite_eq_left hmem]; rfl
private lemma condEntropyBits_restrictRV_right {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    @condEntropyBits Ω _ _ _ (instFintypeRvImg X) p X (restrictRV X) = 0 :=
  ce_of_fun Subtype.val fun _ _ ↦ rfl
private lemma rvCMI_eq_condMutualInfoBits {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    rvCMI p X Y Z = condMutualInfoBits p X Y Z :=
  cmi_congr_all (condEntropyBits_restrictRV_left p X) (condEntropyBits_restrictRV_right p X)
    (condEntropyBits_restrictRV_left p Y) (condEntropyBits_restrictRV_right p Y)
    (condEntropyBits_restrictRV_left p Z) (condEntropyBits_restrictRV_right p Z)
private lemma rvCE_eq_condEntropyBits {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : rvCE p X Y = condEntropyBits p X Y := by
  unfold rvCE
  rw [condEntropyBits_eq_condMutualInfoBits_self, condEntropyBits_eq_condMutualInfoBits_self]
  exact cmi_congr_all (condEntropyBits_restrictRV_left p X) (condEntropyBits_restrictRV_right p X)
    (condEntropyBits_restrictRV_left p X) (condEntropyBits_restrictRV_right p X)
    (condEntropyBits_restrictRV_left p Y) (condEntropyBits_restrictRV_right p Y)
private lemma supportCardRV_restrictRV {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α) :
    supportCardRV p (restrictRV X) = supportCardRV p X :=
  (supportCardRV_comp_inj p (restrictRV X) Subtype.val_injective).symm

/-- Predicate $\mathrm{Res}_c(Y, Z, X)$: conditional independence $I(Y; Z \mid X) = 0$ together with
deterministic dependence $H(X \mid Y) = H(X \mid Z) = 0$. -/
def predResc {Ω α β γ : Type*} [Fintype Ω] (p : PMF Ω) (Y : Ω → α) (Z : Ω → β)
    (X : Ω → γ) : Prop := rvCMI p Y Z X = 0 ∧ rvCE p X Y = 0 ∧ rvCE p X Z = 0

/-- Definitional unfolding of `predResc`. -/
lemma predResc_def {Ω α β γ : Type*} [Fintype Ω] (p : PMF Ω) (Y : Ω → α) (Z : Ω → β)
    (X : Ω → γ) : predResc p Y Z X = (rvCMI p Y Z X = 0 ∧ rvCE p X Y = 0 ∧ rvCE p X Z = 0) := by
  unfold predResc; rfl

/-- Characterization of `predResc` in terms of `condMutualInfoBits` and `condEntropyBits`. -/
@[simp] theorem predResc_iff {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) (X : Ω → γ) : predResc p Y Z X ↔
      condMutualInfoBits p Y Z X = 0 ∧ condEntropyBits p X Y = 0 ∧ condEntropyBits p X Z = 0 := by
  unfold predResc
  rw [rvCMI_eq_condMutualInfoBits, rvCE_eq_condEntropyBits, rvCE_eq_condEntropyBits]

/-- Perfect resolvability $\mathrm{Res}(Y, Z)$: existence of a common part $X$ with
$\mathrm{card}(X) \le \min(\mathrm{card}(Y), \mathrm{card}(Z))$ and $\mathrm{Res}_c(Y, Z, X)$. -/
def predRes {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) : Prop :=
  ∃ X : Ω → ℕ, supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z) ∧ predResc p Y Z X

/-- Definitional unfolding of `predRes`. -/
lemma predRes_def {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) :
    predRes p Y Z = (∃ X : Ω → ℕ,
      supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z) ∧ predResc p Y Z X) := by
  unfold predRes; rfl

/-- Equivalence characterization of `predRes`. -/
@[simp] theorem predRes_iff {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) :
    predRes p Y Z ↔ ∃ X : Ω → ℕ,
      supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z) ∧ predResc p Y Z X := Iff.rfl

/-- Three-variable cyclic conditional independence predicate
$\mathrm{Res}_3(Y_1, Y_2, Y_3) : I(Y_1; Y_2 \mid Y_3) = I(Y_2; Y_3 \mid Y_1) =
I(Y_3; Y_1 \mid Y_2) = 0$. -/
def predResThree {Ω α β γ : Type*} [Fintype Ω] (p : PMF Ω) (Y₁ : Ω → α) (Y₂ : Ω → β)
    (Y₃ : Ω → γ) : Prop := rvCMI p Y₁ Y₂ Y₃ = 0 ∧ rvCMI p Y₂ Y₃ Y₁ = 0 ∧ rvCMI p Y₃ Y₁ Y₂ = 0

/-- Definitional unfolding of `predResThree`. -/
lemma predResThree_def {Ω α β γ : Type*} [Fintype Ω] (p : PMF Ω) (Y₁ : Ω → α) (Y₂ : Ω → β)
    (Y₃ : Ω → γ) : predResThree p Y₁ Y₂ Y₃ =
      (rvCMI p Y₁ Y₂ Y₃ = 0 ∧ rvCMI p Y₂ Y₃ Y₁ = 0 ∧ rvCMI p Y₃ Y₁ Y₂ = 0) := by
  unfold predResThree; rfl

/-- Characterization of `predResThree` in terms of `condMutualInfoBits`. -/
@[simp] theorem predResThree_iff {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (Y₁ : Ω → α) (Y₂ : Ω → β) (Y₃ : Ω → γ) : predResThree p Y₁ Y₂ Y₃ ↔
      condMutualInfoBits p Y₁ Y₂ Y₃ = 0 ∧ condMutualInfoBits p Y₂ Y₃ Y₁ = 0 ∧
      condMutualInfoBits p Y₃ Y₁ Y₂ = 0 := by
  unfold predResThree
  rw [rvCMI_eq_condMutualInfoBits, rvCMI_eq_condMutualInfoBits, rvCMI_eq_condMutualInfoBits]

/-- Equivalence of common parts $\mathrm{Eqres}(Y_1, Z_1, Y_2, Z_2)$ via four overlapping
$\mathrm{Res}_3$ triples with cardinality bounds
$\le \min(\mathrm{card}(Y_1), \mathrm{card}(Y_2))$. -/
def predEqres {Ω α₁ β₁ α₂ β₂ : Type*} [Fintype Ω] (p : PMF Ω) (Y₁ : Ω → α₁) (Z₁ : Ω → β₁)
    (Y₂ : Ω → α₂) (Z₂ : Ω → β₂) : Prop := ∃ U₁ U₂ : Ω → ℕ,
  supportCardRV p U₁ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧
  supportCardRV p U₂ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧ predResThree p Y₁ Z₁ U₁ ∧
  predResThree p Z₁ U₁ U₂ ∧ predResThree p U₁ U₂ Y₂ ∧ predResThree p U₂ Y₂ Z₂

/-- Definitional unfolding of `predEqres`. -/
lemma predEqres_def {Ω α₁ β₁ α₂ β₂ : Type*} [Fintype Ω] (p : PMF Ω) (Y₁ : Ω → α₁) (Z₁ : Ω → β₁)
    (Y₂ : Ω → α₂) (Z₂ : Ω → β₂) : predEqres p Y₁ Z₁ Y₂ Z₂ = (∃ U₁ U₂ : Ω → ℕ,
      supportCardRV p U₁ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧
      supportCardRV p U₂ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧ predResThree p Y₁ Z₁ U₁ ∧
      predResThree p Z₁ U₁ U₂ ∧ predResThree p U₁ U₂ Y₂ ∧ predResThree p U₂ Y₂ Z₂) := by
  unfold predEqres; rfl

/-- Equivalence characterization of `predEqres`. -/
@[simp] theorem predEqres_iff {Ω α₁ β₁ α₂ β₂ : Type*} [Fintype Ω] (p : PMF Ω) (Y₁ : Ω → α₁)
    (Z₁ : Ω → β₁) (Y₂ : Ω → α₂) (Z₂ : Ω → β₂) : predEqres p Y₁ Z₁ Y₂ Z₂ ↔ ∃ U₁ U₂ : Ω → ℕ,
      supportCardRV p U₁ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧
      supportCardRV p U₂ ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) ∧ predResThree p Y₁ Z₁ U₁ ∧
      predResThree p Z₁ U₁ U₂ ∧ predResThree p U₁ U₂ Y₂ ∧ predResThree p U₂ Y₂ Z₂ := Iff.rfl
end Resolvability

/-! ### Section 2: Information Inequalities, Gács–Körner Common Parts, and Lemma `lemma:xy` -/

section InformationCalculus
private lemma cmi_le_of_ce_left {Ω α α' β γ : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype γ] {p : PMF Ω} {U : Ω → α} {V : Ω → α'} (hUV : condEntropyBits p U V = 0)
    (W : Ω → β) (Z : Ω → γ) : condMutualInfoBits p U W Z ≤ condMutualInfoBits p V W Z := by
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U V).1 hUV
  have h1 : condEntropyBits p (fun ω ↦ (V ω, U ω)) V = 0 :=
    ce_of_fun (fun v ↦ (v, g v)) fun ω hω ↦ Prod.ext rfl (hg ω hω)
  have hcongr := condMutualInfoBits_congr_func_left h1
    (condEntropyBits_comp_self p Prod.fst (fun ω ↦ (V ω, U ω))) W Z
  have hchain := condMutualInfoBits_chain_rule p V U W Z
  linarith [condMutualInfoBits_nonneg p V W (fun ω ↦ (U ω, Z ω))]
private lemma cmi_le_of_ce_right {Ω α β β' γ : Type*} [Fintype α] [Fintype β]
    [Fintype β'] [Fintype γ] {p : PMF Ω} {U : Ω → β} {V : Ω → β'} (hUV : condEntropyBits p U V = 0)
    (W : Ω → α) (Z : Ω → γ) : condMutualInfoBits p W U Z ≤ condMutualInfoBits p W V Z := by
  rw [condMutualInfoBits_comm p W U Z, condMutualInfoBits_comm p W V Z]
  exact cmi_le_of_ce_left hUV W Z
private lemma cmi_swap_left {Ω α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (p : PMF Ω) (A : Ω → α) (B : Ω → β) (W : Ω → γ) (Z : Ω → δ) :
    condMutualInfoBits p (fun ω ↦ (A ω, B ω)) W Z = condMutualInfoBits p (fun ω ↦ (B ω, A ω)) W Z :=
  condMutualInfoBits_congr_func_left (ce_swap p A B) (ce_swap p B A) W Z
private lemma cmi_swap_cond {Ω α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (p : PMF Ω) (U : Ω → α) (W : Ω → β) (A : Ω → γ) (B : Ω → δ) :
    condMutualInfoBits p U W (fun ω ↦ (A ω, B ω)) = condMutualInfoBits p U W (fun ω ↦ (B ω, A ω)) :=
  condMutualInfoBits_congr_func_cond (ce_swap p A B) (ce_swap p B A) U W
private lemma cmi_proj_left {Ω α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (p : PMF Ω) (A : Ω → α) (B : Ω → β) (W : Ω → γ) (Z : Ω → δ) :
    condMutualInfoBits p A W Z ≤ condMutualInfoBits p (fun ω ↦ (A ω, B ω)) W Z ∧
    condMutualInfoBits p B W Z ≤ condMutualInfoBits p (fun ω ↦ (A ω, B ω)) W Z :=
  ⟨cmi_le_of_ce_left (condEntropyBits_comp_self p Prod.fst fun ω ↦ (A ω, B ω)) W Z,
   cmi_le_of_ce_left (condEntropyBits_comp_self p Prod.snd fun ω ↦ (A ω, B ω)) W Z⟩
private lemma cmi_proj_right {Ω α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (p : PMF Ω) (U : Ω → α) (A : Ω → β) (B : Ω → γ) (Z : Ω → δ) :
    condMutualInfoBits p U A Z ≤ condMutualInfoBits p U (fun ω ↦ (A ω, B ω)) Z ∧
    condMutualInfoBits p U B Z ≤ condMutualInfoBits p U (fun ω ↦ (A ω, B ω)) Z :=
  ⟨cmi_le_of_ce_right (condEntropyBits_comp_self p Prod.fst fun ω ↦ (A ω, B ω)) U Z,
   cmi_le_of_ce_right (condEntropyBits_comp_self p Prod.snd fun ω ↦ (A ω, B ω)) U Z⟩
private lemma condEntropyBits_trans_of_eq_zero {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXY : condEntropyBits p X Y = 0) (hYZ : condEntropyBits p Y Z = 0) :
    condEntropyBits p X Z = 0 := by
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X Y).1 hXY
  obtain ⟨h, hh⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Y Z).1 hYZ
  exact ce_of_fun (g ∘ h) fun ω hω ↦ by dsimp; rw [hg ω hω, hh ω hω]
private lemma condEntropyBits_prod_of_left_right {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXZ : condEntropyBits p X Z = 0) (hYZ : condEntropyBits p Y Z = 0) :
    condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z = 0 := by
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X Z).1 hXZ
  obtain ⟨h, hh⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Y Z).1 hYZ
  exact ce_of_fun (fun z ↦ (g z, h z)) fun ω hω ↦ Prod.ext (hg ω hω) (hh ω hω)
private lemma cmi_pair_dup_zero {Ω α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] {p : PMF Ω} {V : Ω → α} {Y : Ω → β} {Z : Ω → γ} {U : Ω → δ}
    (hVY : condEntropyBits p V Y = 0) (hVZ : condEntropyBits p V Z = 0)
    (hYZU : condMutualInfoBits p Y Z U = 0) :
    condMutualInfoBits p (fun ω ↦ (V ω, Y ω)) (fun ω ↦ (V ω, Z ω)) U = 0 :=
  (cmi_congr_all (condEntropyBits_prod_of_left_right hVY (ce_id p Y))
    (condEntropyBits_comp_self p Prod.snd fun ω ↦ (V ω, Y ω))
    (condEntropyBits_prod_of_left_right hVZ (ce_id p Z))
    (condEntropyBits_comp_self p Prod.snd fun ω ↦ (V ω, Z ω)) (ce_id p U) (ce_id p U)).trans hYZU
private lemma predResThree_of_predResc {Ω α β γ : Type*} [Fintype Ω] {p : PMF Ω}
    {Y : Ω → α} {Z : Ω → β} {X : Ω → γ} (h : predResc p Y Z X) : predResThree p Y Z X := by
  refine ⟨h.1, ?_, condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left h.2.2 (restrictRV Y)⟩
  change condMutualInfoBits p (restrictRV Z) (restrictRV X) (restrictRV Y) = 0
  rw [condMutualInfoBits_comm]
  exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left h.2.1 (restrictRV Z)
private lemma predResThree_cycle {Ω α β γ : Type*} [Fintype Ω] {p : PMF Ω}
    {Y₁ : Ω → α} {Y₂ : Ω → β} {Y₃ : Ω → γ} (h : predResThree p Y₁ Y₂ Y₃) :
    predResThree p Y₂ Y₃ Y₁ := ⟨h.2.1, h.2.2, h.1⟩
private lemma predResThree_of_self_right {Ω α β : Type*} [Fintype Ω] {p : PMF Ω}
    {Y : Ω → α} {X : Ω → β} (hXY : rvCE p X Y = 0) : predResThree p Y X X := by
  refine ⟨?_, ?_, condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left (ce_id p _) _⟩
  · change condMutualInfoBits p (restrictRV Y) (restrictRV X) (restrictRV X) = 0
    rw [condMutualInfoBits_comm]
    exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left (ce_id p _) _
  · change condMutualInfoBits p (restrictRV X) (restrictRV X) (restrictRV Y) = 0
    rwa [← condEntropyBits_eq_condMutualInfoBits_self]
private lemma ce_finVal_nat {Ω : Type*} [Fintype Ω] {m : ℕ} (p : PMF Ω) (V : Ω → Fin m) :
    @condEntropyBits Ω _ _ (instFintypeRvImg fun ω ↦ (V ω).1) _ p
      (restrictRV fun ω ↦ (V ω).1) V = 0 ∧
    @condEntropyBits Ω _ _ _ (instFintypeRvImg fun ω ↦ (V ω).1) p V
      (restrictRV fun ω ↦ (V ω).1) = 0 := by
  classical
  let X : Ω → ℕ := fun ω ↦ (V ω).1
  refine ⟨ce_of_fun (fun v ↦ if hv : v.1 ∈ rvImgFinset X then ⟨v.1, hv⟩
      else restrictRV X p.support_nonempty.some) fun ω _ ↦ by
      have hm : X ω ∈ rvImgFinset X := (restrictRV X ω).2
      change restrictRV X ω = _; rw [dite_eq_left hm]; rfl,
    ce_of_fun (fun n ↦ if hn : n.1 < m then ⟨n.1, hn⟩ else V p.support_nonempty.some) fun ω _ ↦ by
      have hlt : (restrictRV X ω).1 < m := (V ω).2
      change V ω = _; rw [dite_eq_left hlt]; exact Fin.ext rfl⟩

/-- Any `predResThree p Y Z U` admits a Gács–Körner common part `X : Ω → ℕ` simultaneously
satisfying `predResc p Y Z X`, `predResc p Y U X`, and `predResc p Z U X` with
`supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z)` (`Section 6`, line 1267). -/
theorem exists_common_part_of_predResThree {Ω α β γ : Type*} [Fintype Ω] {p : PMF Ω}
    {Y : Ω → α} {Z : Ω → β} {U : Ω → γ} (h : predResThree p Y Z U) : ∃ X : Ω → ℕ,
      supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z) ∧
      predResc p Y Z X ∧ predResc p Y U X ∧ predResc p Z U X := by
  let rY := restrictRV Y; let rZ := restrictRV Z; let rU := restrictRV U
  obtain ⟨hYZU, _, hUYZ⟩ := h
  change condMutualInfoBits p rY rZ rU = 0 at hYZU; change condMutualInfoBits p rU rY rZ = 0 at hUYZ
  have hUZY : condMutualInfoBits p rU rZ rY = 0 := by rwa [condMutualInfoBits_comm]
  obtain ⟨V, hVY, hVZ, hYZ_U_V, hcardV⟩ := double_markov_property p rU rY rZ hUYZ hUZY
  have hV_YU := condEntropyBits_trans_of_eq_zero hVY
    (condEntropyBits_comp_self p Prod.fst fun ω ↦ (rY ω, rU ω))
  have hVU : condEntropyBits p V rU = 0 := by
    have h1 := cmi_pair_dup_zero hVY hVZ hYZU; rw [condEntropyBits_eq_condMutualInfoBits_self]
    exact le_antisymm (by linarith [(cmi_proj_left p V rY (fun ω ↦ (V ω, rZ ω)) rU).1,
      (cmi_proj_right p V V rZ rU).1]) (condMutualInfoBits_nonneg p V V rU)
  have hYZV : condMutualInfoBits p rY rZ V = 0 := by
    have hVZU : condMutualInfoBits p (fun ω ↦ (V ω, rY ω)) rZ rU = 0 := by
      rw [condMutualInfoBits_chain_rule, hYZU,
        condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left hV_YU rZ, add_zero]
    rw [cmi_swap_left, condMutualInfoBits_chain_rule] at hVZU
    have hYZ_UV : condMutualInfoBits p rY rZ (fun ω ↦ (rU ω, V ω)) = 0 := by
      rw [← cmi_swap_cond]; linarith [condMutualInfoBits_nonneg p V rZ rU,
        condMutualInfoBits_nonneg p rY rZ (fun ω ↦ (V ω, rU ω))]
    have hUZV : condMutualInfoBits p rU rZ V = 0 := by
      rw [condMutualInfoBits_comm] at hYZ_U_V; exact le_antisymm
        (hYZ_U_V ▸ (cmi_proj_right p rU rY rZ V).2) (condMutualInfoBits_nonneg p rU rZ V)
    have hUY_ZV : condMutualInfoBits p (fun ω ↦ (rU ω, rY ω)) rZ V = 0 := by
      rw [cmi_swap_left, condMutualInfoBits_chain_rule, hUZV, hYZ_UV, add_zero]
    rw [condMutualInfoBits_chain_rule] at hUY_ZV; linarith [condMutualInfoBits_nonneg p rY rZ V,
      condMutualInfoBits_nonneg p rU rZ (fun ω ↦ (rY ω, V ω))]
  have hYUV : condMutualInfoBits p rY rU V = 0 := by
    linarith [(cmi_proj_left p rY rZ rU V).1, condMutualInfoBits_nonneg p rY rU V]
  have hZUV : condMutualInfoBits p rZ rU V = 0 := by
    linarith [(cmi_proj_left p rY rZ rU V).2, condMutualInfoBits_nonneg p rZ rU V]
  let X : Ω → ℕ := fun ω ↦ (V ω).1; obtain ⟨hXV, hVX⟩ := ce_finVal_nat p V
  have hcardX : supportCardRV p X ≤ min (supportCardRV p Y) (supportCardRV p Z) := by
    change supportCardRV p (Fin.val ∘ V) ≤ _
    rw [supportCardRV_comp_inj p V Fin.val_injective, ← supportCardRV_restrictRV p Y,
      ← supportCardRV_restrictRV p Z]; exact hcardV
  have hXY := condEntropyBits_trans_of_eq_zero hXV hVY
  have hXZ := condEntropyBits_trans_of_eq_zero hXV hVZ
  have hXU := condEntropyBits_trans_of_eq_zero hXV hVU
  refine ⟨X, hcardX, ⟨?_, hXY, hXZ⟩, ⟨?_, hXY, hXU⟩, ⟨?_, hXZ, hXU⟩⟩ <;>
    · unfold rvCMI; rwa [condMutualInfoBits_congr_func_cond hXV hVX]

/-- Equivalence characterization of `predRes`: `predRes p Y Z` holds iff there exists `U : Ω → ℕ`
with `supportCardRV p U ≤ min (supportCardRV p Y) (supportCardRV p Z)` and
`predResThree p Y Z U` (`Section 6`, line 1267). -/
theorem predRes_iff_exists_predResThree {Ω α β : Type*} [Fintype Ω] (p : PMF Ω)
    (Y : Ω → α) (Z : Ω → β) : predRes p Y Z ↔ ∃ U : Ω → ℕ,
      supportCardRV p U ≤ min (supportCardRV p Y) (supportCardRV p Z) ∧ predResThree p Y Z U :=
  ⟨fun ⟨X, hc, hr⟩ ↦ ⟨X, hc, predResThree_of_predResc hr⟩,
   fun ⟨_, _, h3⟩ ↦ let ⟨X, hc, hr, _, _⟩ := exists_common_part_of_predResThree h3; ⟨X, hc, hr⟩⟩
private lemma predResc_rvCE_half {Ω α β γ₁ γ₂ : Type*} [Fintype Ω]
    {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} {W₁ : Ω → γ₁} {W₂ : Ω → γ₂}
    (hw1 : predResc p Y Z W₁) (hw2 : predResc p Y Z W₂) : rvCE p W₁ W₂ = 0 := by
  rw [predResc_def] at hw1 hw2; have hY := cmi_pair_dup_zero hw1.2.1 hw1.2.2 hw2.1
  change condEntropyBits p (restrictRV W₁) (restrictRV W₂) = 0
  rw [condEntropyBits_eq_condMutualInfoBits_self]
  exact le_antisymm (by linarith [(cmi_proj_left p (restrictRV W₁) (restrictRV Y)
      (fun ω ↦ (restrictRV W₁ ω, restrictRV Z ω)) (restrictRV W₂)).1,
    (cmi_proj_right p (restrictRV W₁) (restrictRV W₁) (restrictRV Z) (restrictRV W₂)).1])
    (condMutualInfoBits_nonneg p (restrictRV W₁) (restrictRV W₁) (restrictRV W₂))
private lemma predResc_rvCE_equiv {Ω α β γ₁ γ₂ : Type*} [Fintype Ω] {p : PMF Ω}
    {Y : Ω → α} {Z : Ω → β} {X₁ : Ω → γ₁} {X₂ : Ω → γ₂} (h₁ : predResc p Y Z X₁)
    (h₂ : predResc p Y Z X₂) : rvCE p X₁ X₂ = 0 ∧ rvCE p X₂ X₁ = 0 :=
  ⟨predResc_rvCE_half h₁ h₂, predResc_rvCE_half h₂ h₁⟩

/-- Uniqueness of the Gács–Körner common part up to two-way functional equivalence: if both `X₁`
and `X₂` satisfy `predResc p Y Z ·`, then `condEntropyBits p X₁ X₂ = 0` and
`condEntropyBits p X₂ X₁ = 0`. -/
theorem predResc_func_equiv {Ω α β γ₁ γ₂ : Type*} [Fintype Ω] [Fintype γ₁] [Fintype γ₂]
    {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} {X₁ : Ω → γ₁} {X₂ : Ω → γ₂} (h₁ : predResc p Y Z X₁)
    (h₂ : predResc p Y Z X₂) : condEntropyBits p X₁ X₂ = 0 ∧ condEntropyBits p X₂ X₁ = 0 := by
  have h := predResc_rvCE_equiv h₁ h₂; rwa [rvCE_eq_condEntropyBits, rvCE_eq_condEntropyBits] at h
private lemma rvCE_trans {Ω α β γ : Type*} [Fintype Ω] {p : PMF Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXY : rvCE p X Y = 0) (hYZ : rvCE p Y Z = 0) : rvCE p X Z = 0 :=
  condEntropyBits_trans_of_eq_zero hXY hYZ

/-- Two-way functional equivalence characterization of `predEqres` (`Section 6`, line 1289): when
`X₁` is a common part of `(Y₁, Z₁)` (`predResc p Y₁ Z₁ X₁`) and `X₂` is a common part of
`(Y₂, Z₂)` (`predResc p Y₂ Z₂ X₂`), `predEqres p Y₁ Z₁ Y₂ Z₂` holds iff
`condEntropyBits p X₁ X₂ = 0 ∧ condEntropyBits p X₂ X₁ = 0`. -/
theorem predEqres_iff_condEntropyBits {Ω α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*} [Fintype Ω] [Fintype γ₁]
    [Fintype γ₂] {p : PMF Ω} {Y₁ : Ω → α₁} {Z₁ : Ω → β₁} {X₁ : Ω → γ₁} {Y₂ : Ω → α₂}
    {Z₂ : Ω → β₂} {X₂ : Ω → γ₂} (h₁ : predResc p Y₁ Z₁ X₁) (h₂ : predResc p Y₂ Z₂ X₂) :
    predEqres p Y₁ Z₁ Y₂ Z₂ ↔ condEntropyBits p X₁ X₂ = 0 ∧ condEntropyBits p X₂ X₁ = 0 := by
  rw [← rvCE_eq_condEntropyBits p X₁ X₂, ← rvCE_eq_condEntropyBits p X₂ X₁]
  refine ⟨fun ⟨U₁, U₂, _, _, ht1, ht2, ht3, ht4⟩ ↦ ?_, fun ⟨h12, h21⟩ ↦ ?_⟩
  · obtain ⟨_, _, hw1a, _, hw1b⟩ := exists_common_part_of_predResThree ht1
    obtain ⟨_, _, hw2a, _, hw2b⟩ := exists_common_part_of_predResThree ht2
    obtain ⟨_, _, hw3a, _, hw3b⟩ := exists_common_part_of_predResThree ht3
    obtain ⟨_, _, hw4a, _, hw4b⟩ := exists_common_part_of_predResThree ht4
    have e0 := predResc_rvCE_equiv h₁ hw1a; have e1 := predResc_rvCE_equiv hw1b hw2a
    have e2 := predResc_rvCE_equiv hw2b hw3a; have e3 := predResc_rvCE_equiv hw3b hw4a
    have e4 := predResc_rvCE_equiv hw4b h₂
    exact ⟨rvCE_trans e0.1 (rvCE_trans e1.1 (rvCE_trans e2.1 (rvCE_trans e3.1 e4.1))),
      rvCE_trans e4.2 (rvCE_trans e3.2 (rvCE_trans e2.2 (rvCE_trans e1.2 e0.2)))⟩
  · let eqv := Fintype.equivFin γ₁; let U : Ω → ℕ := fun ω ↦ (eqv (X₁ ω)).1
    obtain ⟨hUf, hfU⟩ := ce_finVal_nat p (eqv ∘ X₁)
    have hUX₁ : rvCE p U X₁ = 0 := condEntropyBits_trans_of_eq_zero hUf
      (condEntropyBits_trans_of_eq_zero (ce_of_fun eqv fun _ _ ↦ rfl)
        (condEntropyBits_restrictRV_right p X₁))
    have hX₁U : rvCE p X₁ U = 0 := condEntropyBits_trans_of_eq_zero
      (condEntropyBits_restrictRV_left p X₁) (condEntropyBits_trans_of_eq_zero
        (ce_of_fun eqv.symm fun ω _ ↦ (eqv.symm_apply_apply (X₁ ω)).symm) hfU)
    have hUY₁ := condEntropyBits_trans_of_eq_zero hUX₁ h₁.2.1
    have hUY₂ := condEntropyBits_trans_of_eq_zero hUX₁ (condEntropyBits_trans_of_eq_zero h12 h₂.2.1)
    have hcardU : supportCardRV p U ≤ min (supportCardRV p Y₁) (supportCardRV p Y₂) := by
      rw [← supportCardRV_restrictRV p U, ← supportCardRV_restrictRV p Y₁,
        ← supportCardRV_restrictRV p Y₂]
      exact le_min (supportCardRV_le_of_condEntropyBits_eq_zero hUY₁)
        (supportCardRV_le_of_condEntropyBits_eq_zero hUY₂)
    have hUX₂ := condEntropyBits_trans_of_eq_zero hUX₁ h12
    have hX₂U := condEntropyBits_trans_of_eq_zero h21 hX₁U
    exact ⟨U, U, hcardU, hcardU,
      predResThree_of_predResc ⟨by
        unfold rvCMI; rw [condMutualInfoBits_congr_func_cond hUX₁ hX₁U]; exact h₁.1,
        hUY₁, condEntropyBits_trans_of_eq_zero hUX₁ h₁.2.2⟩,
      predResThree_of_self_right (condEntropyBits_trans_of_eq_zero hUX₁ h₁.2.2),
      predResThree_cycle (predResThree_of_self_right hUY₂),
      predResThree_cycle (predResThree_cycle (predResThree_of_predResc ⟨by
        unfold rvCMI; rw [condMutualInfoBits_congr_func_cond hUX₂ hX₂U]; exact h₂.1,
        hUY₂, condEntropyBits_trans_of_eq_zero hUX₂ h₂.2.2⟩))⟩

/-- Sub-tuple restriction `fun i : S ↦ X i.1 ω` of an indexed family of random variables
`X : Fin m → Ω → α` to an index subset `S : Finset (Fin m)`. -/
def subTuple {m : ℕ} {Ω α : Type*} (X : Fin m → Ω → α) (S : Finset (Fin m)) (ω : Ω) : S → α :=
  fun i ↦ X i.1 ω
private lemma subTuple_det_of_erase {m : ℕ} {Ω α : Type*} [Fintype α] {p : PMF Ω}
    {X Y : Fin m → Ω → α} (hXY : ∀ i, condEntropyBits p (X i) (Y i) = 0) (j : Fin m)
    {S : Finset (Fin m)} (hj : j ∉ S) :
    condEntropyBits p (subTuple X S) (subTuple Y (Finset.univ.erase j)) = 0 ∧
    condEntropyBits p (subTuple Y S) (subTuple Y (Finset.univ.erase j)) = 0 := by
  have hY : condEntropyBits p (subTuple Y S) (subTuple Y (Finset.univ.erase j)) = 0 :=
    ce_of_fun (fun v i ↦ v ⟨i.1, Finset.mem_erase.2 ⟨fun h ↦ hj (h ▸ i.2), Finset.mem_univ _⟩⟩)
      fun _ _ ↦ rfl
  have hfun : ∀ i : S, ∃ g : α → α, ∀ ω ∈ p.support, X i.1 ω = g (Y i.1 ω) := fun i ↦
    (condEntropyBits_eq_zero_iff_exists_fun p (X i.1) (Y i.1)).1 (hXY i.1)
  have hX : condEntropyBits p (subTuple X S) (subTuple Y S) = 0 :=
    ce_of_fun (fun v i ↦ Classical.choose (hfun i) (v i))
      fun ω hω ↦ funext fun i ↦ Classical.choose_spec (hfun i) ω hω
  exact ⟨condEntropyBits_trans_of_eq_zero hX hY, hY⟩
private lemma exchange_W_cond_zero {m : ℕ} {Ω α : Type*} [Fintype α] {p : PMF Ω}
    {X Y : Fin m → Ω → α} (hXY : ∀ i, condEntropyBits p (X i) (Y i) = 0)
    (hMarkov : ∀ i, condMutualInfoBits p (Y i) (subTuple Y (Finset.univ.erase i)) (X i) = 0)
    (j : Fin m) {A B C D E F : Finset (Fin m)} (hjA : j ∉ A) (hjB : j ∉ B) (hjC : j ∉ C)
    (hjD : j ∉ D) (hjE : j ∉ E) (hjF : j ∉ F) :
    condMutualInfoBits p (Y j) (fun ω ↦ (subTuple X C ω, subTuple Y D ω))
      (fun ω ↦ (((subTuple X A ω, subTuple Y B ω), X j ω),
        (subTuple X E ω, subTuple Y F ω))) = 0 ∧
    condMutualInfoBits p (fun ω ↦ (subTuple X A ω, subTuple Y B ω)) (Y j)
      (fun ω ↦ ((subTuple X E ω, subTuple Y F ω), X j ω)) = 0 := by
  let U₁ := fun ω ↦ (subTuple X A ω, subTuple Y B ω)
  let W := fun ω ↦ (subTuple X C ω, subTuple Y D ω)
  let Z := fun ω ↦ (subTuple X E ω, subTuple Y F ω); let pr := @condEntropyBits_prod_of_left_right
  have hdet := pr (pr (pr (subTuple_det_of_erase hXY j hjA).1 (subTuple_det_of_erase hXY j hjB).2)
      (pr (subTuple_det_of_erase hXY j hjE).1 (subTuple_det_of_erase hXY j hjF).2))
    (pr (subTuple_det_of_erase hXY j hjC).1 (subTuple_det_of_erase hXY j hjD).2)
  have hUZ_W : condMutualInfoBits p (Y j) (fun ω ↦ ((U₁ ω, Z ω), W ω)) (X j) = 0 :=
    le_antisymm ((hMarkov j) ▸ cmi_le_of_ce_right hdet (Y j) (X j))
      (condMutualInfoBits_nonneg p (Y j) _ (X j))
  have hUZ_W' := hUZ_W; rw [condMutualInfoBits_comm p (Y j) _ (X j), cmi_swap_left] at hUZ_W'
  rw [condMutualInfoBits_chain_rule] at hUZ_W'
  have hW_UZ : condMutualInfoBits p (Y j) W (fun ω ↦ ((U₁ ω, Z ω), X j ω)) = 0 := by
    rw [condMutualInfoBits_comm]; linarith [condMutualInfoBits_nonneg p (fun ω ↦ (U₁ ω, Z ω))
      (Y j) (X j), condMutualInfoBits_nonneg p W (Y j) (fun ω ↦ ((U₁ ω, Z ω), X j ω))]
  have hc1 : condEntropyBits p (fun ω ↦ ((U₁ ω, X j ω), Z ω)) (fun ω ↦ ((U₁ ω, Z ω), X j ω)) =
      0 := ce_of_fun (fun t ↦ ((t.1.1, t.2), t.1.2)) fun _ _ ↦ rfl
  have hc2 : condEntropyBits p (fun ω ↦ ((U₁ ω, Z ω), X j ω)) (fun ω ↦ ((U₁ ω, X j ω), Z ω)) =
      0 := ce_of_fun (fun t ↦ ((t.1.1, t.2), t.1.2)) fun _ _ ↦ rfl
  have hW_cond := (condMutualInfoBits_congr_func_cond hc1 hc2 (Y j) W).trans hW_UZ
  have hUZ : condMutualInfoBits p (Y j) (fun ω ↦ (U₁ ω, Z ω)) (X j) = 0 := le_antisymm
    (hUZ_W ▸ (cmi_proj_right p (Y j) (fun ω ↦ (U₁ ω, Z ω)) W (X j)).1)
    (condMutualInfoBits_nonneg p (Y j) _ (X j))
  rw [condMutualInfoBits_comm p (Y j) _ (X j), condMutualInfoBits_chain_rule] at hUZ
  exact ⟨hW_cond, by linarith [condMutualInfoBits_nonneg p Z (Y j) (X j),
    condMutualInfoBits_nonneg p U₁ (Y j) (fun ω ↦ (Z ω, X j ω))]⟩

/-- First exchange equivalence of `lemma:xy` (`Section 6`, line 1337): under
$H(X_i \mid Y_i) = 0$ and $I(Y_i; Y_{-i} \mid X_i) = 0$ for all $i$, replacing $X_j$ with $Y_j$
in the left argument preserves vanishing of conditional mutual information. -/
theorem lemma_xy_left {m : ℕ} {Ω α : Type*} [Fintype α] {p : PMF Ω}
    {X Y : Fin m → Ω → α} (hXY : ∀ i : Fin m, condEntropyBits p (X i) (Y i) = 0) (hMarkov : ∀ i,
      condMutualInfoBits p (Y i) (subTuple Y (Finset.univ.erase i)) (X i) = 0)
    (j : Fin m) {A B C D E F : Finset (Fin m)} (hjA : j ∉ A) (hjB : j ∉ B) (hjC : j ∉ C)
    (hjD : j ∉ D) (hjE : j ∉ E) (hjF : j ∉ F) :
    condMutualInfoBits p (fun ω ↦ ((subTuple X A ω, subTuple Y B ω), X j ω))
      (fun ω ↦ (subTuple X C ω, subTuple Y D ω)) (fun ω ↦ (subTuple X E ω, subTuple Y F ω)) = 0 ↔
    condMutualInfoBits p (fun ω ↦ ((subTuple X A ω, subTuple Y B ω), Y j ω))
      (fun ω ↦ (subTuple X C ω, subTuple Y D ω)) (fun ω ↦ (subTuple X E ω, subTuple Y F ω)) = 0
    := by
  let U₁ := fun ω ↦ (subTuple X A ω, subTuple Y B ω)
  let W := fun ω ↦ (subTuple X C ω, subTuple Y D ω)
  let Z := fun ω ↦ (subTuple X E ω, subTuple Y F ω)
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p (X j) (Y j)).1 (hXY j)
  have hXjYj : condEntropyBits p (fun ω ↦ (U₁ ω, X j ω)) (fun ω ↦ (U₁ ω, Y j ω)) = 0 :=
    ce_of_fun (fun z ↦ (z.1, g z.2)) fun ω hω ↦ Prod.ext rfl (hg ω hω)
  refine ⟨fun hl ↦ ?_, fun hr ↦ ?_⟩
  · obtain ⟨hW_cond, _⟩ := exchange_W_cond_zero hXY hMarkov j hjA hjB hjC hjD hjE hjF
    have htot : condMutualInfoBits p (fun ω ↦ ((U₁ ω, X j ω), Y j ω)) W Z = 0 := by
      rw [cmi_swap_left, condMutualInfoBits_chain_rule, hl, hW_cond, add_zero]
    have hce : condEntropyBits p (fun ω ↦ (U₁ ω, Y j ω)) (fun ω ↦ ((U₁ ω, X j ω), Y j ω)) = 0 :=
      ce_of_fun (fun z ↦ (z.1.1, z.2)) fun _ _ ↦ rfl
    exact le_antisymm (htot ▸ cmi_le_of_ce_left hce W Z)
      (condMutualInfoBits_nonneg p (fun ω ↦ (U₁ ω, Y j ω)) W Z)
  · exact le_antisymm (hr ▸ cmi_le_of_ce_left hXjYj W Z)
      (condMutualInfoBits_nonneg p (fun ω ↦ (U₁ ω, X j ω)) W Z)

/-- Second exchange equivalence of `lemma:xy` (`Section 6`, line 1337): under
$H(X_i \mid Y_i) = 0$ and $I(Y_i; Y_{-i} \mid X_i) = 0$ for all $i$, replacing $X_j$ with $Y_j$
in the conditioning set preserves vanishing of conditional mutual information. -/
theorem lemma_xy_right {m : ℕ} {Ω α : Type*} [Fintype α] {p : PMF Ω}
    {X Y : Fin m → Ω → α} (hXY : ∀ i : Fin m, condEntropyBits p (X i) (Y i) = 0) (hMarkov : ∀ i,
      condMutualInfoBits p (Y i) (subTuple Y (Finset.univ.erase i)) (X i) = 0)
    (j : Fin m) {A B C D E F : Finset (Fin m)} (hjA : j ∉ A) (hjB : j ∉ B) (hjC : j ∉ C)
    (hjD : j ∉ D) (hjE : j ∉ E) (hjF : j ∉ F) :
    condMutualInfoBits p (fun ω ↦ (subTuple X A ω, subTuple Y B ω))
      (fun ω ↦ (subTuple X C ω, subTuple Y D ω))
      (fun ω ↦ ((subTuple X E ω, subTuple Y F ω), X j ω)) = 0 ↔
    condMutualInfoBits p (fun ω ↦ (subTuple X A ω, subTuple Y B ω))
      (fun ω ↦ (subTuple X C ω, subTuple Y D ω))
      (fun ω ↦ ((subTuple X E ω, subTuple Y F ω), Y j ω)) = 0 := by
  let U₁ := fun ω ↦ (subTuple X A ω, subTuple Y B ω)
  let W := fun ω ↦ (subTuple X C ω, subTuple Y D ω)
  let Z := fun ω ↦ (subTuple X E ω, subTuple Y F ω)
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p (X j) (Y j)).1 (hXY j)
  have hc1 : condEntropyBits p (fun ω ↦ (Z ω, Y j ω)) (fun ω ↦ (Y j ω, (Z ω, X j ω))) = 0 :=
    ce_of_fun (fun t ↦ (t.2.1, t.1)) fun _ _ ↦ rfl
  have hc2 : condEntropyBits p (fun ω ↦ (Y j ω, (Z ω, X j ω))) (fun ω ↦ (Z ω, Y j ω)) = 0 :=
    ce_of_fun (fun t ↦ (t.2, (t.1, g t.2))) fun ω hω ↦ Prod.ext rfl (Prod.ext rfl (hg ω hω))
  have hcongr := condMutualInfoBits_congr_func_cond hc1 hc2 U₁ W
  obtain ⟨hW_cond, hU_cond⟩ := exchange_W_cond_zero hXY hMarkov j hjA hjB hjC hjD hjE hjF
  have hd1 : condEntropyBits p (fun ω ↦ (U₁ ω, (Z ω, X j ω))) (fun ω ↦ ((U₁ ω, X j ω), Z ω)) = 0 :=
    ce_of_fun (fun z ↦ (z.1.1, (z.2, z.1.2))) fun _ _ ↦ rfl
  have hd2 : condEntropyBits p (fun ω ↦ ((U₁ ω, X j ω), Z ω)) (fun ω ↦ (U₁ ω, (Z ω, X j ω))) = 0 :=
    ce_of_fun (fun z ↦ ((z.1, z.2.2), z.2.1)) fun _ _ ↦ rfl
  have hW_cond' := (condMutualInfoBits_congr_func_cond hd1 hd2 (Y j) W).trans hW_cond
  refine ⟨fun hl ↦ ?_, fun hr ↦ ?_⟩
  · have h1 := condMutualInfoBits_chain_rule p U₁ (Y j) W (fun ω ↦ (Z ω, X j ω))
    have h2 := condMutualInfoBits_chain_rule p (Y j) U₁ W (fun ω ↦ (Z ω, X j ω))
    have hsum : condMutualInfoBits p (Y j) W (fun ω ↦ (Z ω, X j ω)) +
        condMutualInfoBits p U₁ W (fun ω ↦ (Y j ω, (Z ω, X j ω))) =
        condMutualInfoBits p U₁ W (fun ω ↦ (Z ω, X j ω)) +
        condMutualInfoBits p (Y j) W (fun ω ↦ (U₁ ω, (Z ω, X j ω))) := by
      rw [← h1, cmi_swap_left p U₁ (Y j) W (fun ω ↦ (Z ω, X j ω)), h2]
    rw [hl, hW_cond', add_zero] at hsum; rw [hcongr]
    exact le_antisymm (by linarith [condMutualInfoBits_nonneg p (Y j) W (fun ω ↦ (Z ω, X j ω))])
      (condMutualInfoBits_nonneg p U₁ W (fun ω ↦ (Y j ω, (Z ω, X j ω))))
  · rw [hcongr] at hr
    have h1 := condMutualInfoBits_chain_rule p W (Y j) U₁ (fun ω ↦ (Z ω, X j ω))
    rw [condMutualInfoBits_comm p (Y j) U₁ (fun ω ↦ (Z ω, X j ω)), hU_cond, zero_add,
      condMutualInfoBits_comm p W U₁ (fun ω ↦ (Y j ω, (Z ω, X j ω))), hr,
      condMutualInfoBits_comm p (fun ω ↦ (W ω, Y j ω)) U₁ (fun ω ↦ (Z ω, X j ω)),
      condMutualInfoBits_comm p U₁ (fun ω ↦ (W ω, Y j ω)) (fun ω ↦ (Z ω, X j ω))] at h1
    have hle := (cmi_proj_right p U₁ W (Y j) (fun ω ↦ (Z ω, X j ω))).1
    rw [condMutualInfoBits_comm p U₁ (fun ω ↦ (W ω, Y j ω)) (fun ω ↦ (Z ω, X j ω)), h1] at hle
    exact le_antisymm hle (condMutualInfoBits_nonneg p U₁ W (fun ω ↦ (Z ω, X j ω)))
end InformationCalculus

/-! ### Section 3: Reduction Construction `reduceToDisjointCI` and Semantic Equivalence -/

section DisjointReduction
@[reducible] private def yVar {n : ℕ} (i : Fin (3 * n)) : Fin (6 * n) := ⟨i.1, by omega⟩
@[reducible] private def zVar {n : ℕ} (i : Fin (3 * n)) : Fin (6 * n) := ⟨3 * n + i.1, by omega⟩
/-- Equality-resolvability premise gadget triples for the disjoint CI reduction (`Section 6`). -/
def eqresPremise {n : ℕ} (i : ℕ) (hi : i < 2 * n) (sub : ℕ) : CITriple (6 * n) :=
  let a : Fin (6 * n) := ⟨i, by omega⟩; let b : Fin (6 * n) := ⟨3 * n + i, by omega⟩
  let c : Fin (6 * n) := ⟨i + n, by omega⟩; let d : Fin (6 * n) := ⟨3 * n + (i + n), by omega⟩
  match sub with
  | 0 => ⟨{a}, {b}, {c}⟩ | 1 => ⟨{b}, {c}, {a}⟩ | 2 => ⟨{c}, {a}, {b}⟩
  | 3 => ⟨{a}, {c}, {d}⟩ | 4 => ⟨{c}, {d}, {a}⟩ | _ => ⟨{d}, {a}, {c}⟩

/-- Definitional unfolding of `eqresPremise`. -/
lemma eqresPremise_def {n : ℕ} (i : ℕ) (hi : i < 2 * n) (sub : ℕ) :
    eqresPremise i hi sub =
      let a : Fin (6 * n) := ⟨i, by omega⟩; let b : Fin (6 * n) := ⟨3 * n + i, by omega⟩
      let c : Fin (6 * n) := ⟨i + n, by omega⟩
      let d : Fin (6 * n) := ⟨3 * n + (i + n), by omega⟩
      match sub with
      | 0 => ⟨{a}, {b}, {c}⟩ | 1 => ⟨{b}, {c}, {a}⟩ | 2 => ⟨{c}, {a}, {b}⟩
      | 3 => ⟨{a}, {c}, {d}⟩ | 4 => ⟨{c}, {d}, {a}⟩ | _ => ⟨{d}, {a}, {c}⟩ := by
  unfold eqresPremise; rfl

/-- Markov-blanket premise gadget triples for the disjoint CI reduction (`Section 6`). -/
def markovPremise {n : ℕ} (i : ℕ) (hi : i < 3 * n) (sub : ℕ) : CITriple (6 * n) :=
  let a : Fin (6 * n) := ⟨i, by omega⟩; let b : Fin (6 * n) := ⟨3 * n + i, by omega⟩
  let rest : Finset (Fin (6 * n)) := (Finset.univ.erase a).erase b
  match sub with | 0 => ⟨{a}, rest, {b}⟩ | _ => ⟨{b}, rest, {a}⟩

/-- Definitional unfolding of `markovPremise`. -/
lemma markovPremise_def {n : ℕ} (i : ℕ) (hi : i < 3 * n) (sub : ℕ) :
    markovPremise i hi sub =
      let a : Fin (6 * n) := ⟨i, by omega⟩; let b : Fin (6 * n) := ⟨3 * n + i, by omega⟩
      let rest : Finset (Fin (6 * n)) := (Finset.univ.erase a).erase b
      match sub with | 0 => ⟨{a}, rest, {b}⟩ | _ => ⟨{b}, rest, {a}⟩ := by
  unfold markovPremise; rfl

/-- Shifted disjoint copy of a CI triple `t : CITriple n` into `Fin (6 * n)`. -/
def shiftTriple {n : ℕ} (t : CITriple n) : CITriple (6 * n) where
  A := t.A.image fun j ↦ ⟨j.1, by omega⟩; B := t.B.image fun j ↦ ⟨n + j.1, by omega⟩
  C := t.C.image fun j ↦ ⟨2 * n + j.1, by omega⟩

/-- Definitional unfolding of `shiftTriple`. -/
lemma shiftTriple_def {n : ℕ} (t : CITriple n) :
    shiftTriple t =
      { A := t.A.image fun j ↦ ⟨j.1, by omega⟩
        B := t.B.image fun j ↦ ⟨n + j.1, by omega⟩
        C := t.C.image fun j ↦ ⟨2 * n + j.1, by omega⟩ } := by
  unfold shiftTriple; rfl

/-- Indexed premise list of `reduceToDisjointCI inst`. -/
def disjointPremise (inst : BoundedCIInst)
    (idx : Fin (18 * inst.numVars + inst.numPremises)) : CITriple (6 * inst.numVars) :=
  let n := inst.numVars
  if h1 : idx.1 < 12 * n then eqresPremise (idx.1 / 6) (by omega) (idx.1 % 6)
  else if h2 : idx.1 < 18 * n then
    markovPremise ((idx.1 - 12 * n) / 2) (by omega) ((idx.1 - 12 * n) % 2)
  else shiftTriple (inst.premises ⟨idx.1 - 18 * n, by omega⟩)

/-- Definitional unfolding of `disjointPremise`. -/
lemma disjointPremise_def (inst : BoundedCIInst)
    (idx : Fin (18 * inst.numVars + inst.numPremises)) :
    disjointPremise inst idx =
      let n := inst.numVars
      if h1 : idx.1 < 12 * n then eqresPremise (idx.1 / 6) (by omega) (idx.1 % 6)
      else if h2 : idx.1 < 18 * n then
        markovPremise ((idx.1 - 12 * n) / 2) (by omega) ((idx.1 - 12 * n) % 2)
      else shiftTriple (inst.premises ⟨idx.1 - 18 * n, by omega⟩) := by
  unfold disjointPremise; rfl

/-- Polynomial-time many-one reduction from general `BoundedCIInst` to pairwise-disjoint
`BoundedCIInst` over `6 * inst.numVars` variables (`Section 6`). -/
def reduceToDisjointCI (inst : BoundedCIInst) : BoundedCIInst where
  numPremises := 18 * inst.numVars + inst.numPremises; numVars := 6 * inst.numVars
  premises := disjointPremise inst; conclusion := shiftTriple inst.conclusion
  bounds := fun k ↦ inst.bounds ⟨k.1 % inst.numVars, Nat.mod_lt _ (by have := k.2; omega)⟩

/-- Every variable bound in `reduceToDisjointCI inst` occurs in `inst.bounds`. -/
theorem reduceToDisjointCI_bounds_mem (inst : BoundedCIInst)
    (k : Fin (reduceToDisjointCI inst).numVars) :
    ∃ j : Fin inst.numVars, (reduceToDisjointCI inst).bounds k = inst.bounds j :=
  ⟨⟨k.1 % inst.numVars, Nat.mod_lt _ (by have hk : k.1 < 6 * inst.numVars := k.2; omega)⟩, rfl⟩

/-- Every variable bound in `inst.bounds` occurs in `reduceToDisjointCI inst`. -/
theorem reduceToDisjointCI_bounds_mem_rev (inst : BoundedCIInst) (j : Fin inst.numVars) :
    ∃ k : Fin (reduceToDisjointCI inst).numVars,
      (reduceToDisjointCI inst).bounds k = inst.bounds j :=
  ⟨⟨j.1, by change j.1 < 6 * inst.numVars; omega⟩,
    congrArg inst.bounds (Fin.ext (Nat.mod_eq_of_lt j.2))⟩
private lemma disjoint_singletons {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    ({ A := ({x} : Finset (Fin n)), B := {y}, C := {z} } : CITriple n).IsDisjoint := by
  rw [ciTriple_isDisjoint_def]; exact ⟨Finset.disjoint_singleton.2 hxy,
    Finset.disjoint_singleton.2 hyz, Finset.disjoint_singleton.2 hxz⟩
private lemma shiftTriple_isDisjoint {n : ℕ} (t : CITriple n) : (shiftTriple t).IsDisjoint := by
  rw [ciTriple_isDisjoint_def]; unfold shiftTriple
  refine ⟨Finset.disjoint_left.2 fun x h1 h2 ↦ ?_, Finset.disjoint_left.2 fun x h1 h2 ↦ ?_,
    Finset.disjoint_left.2 fun x h1 h2 ↦ ?_⟩ <;>
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
      have := congrArg Fin.val h; dsimp at this; omega

/-- Every premise and conclusion triple of `reduceToDisjointCI inst` is pairwise disjoint
(`Section 6`). -/
theorem reduceToDisjointCI_isDisjoint (inst : BoundedCIInst) :
    (reduceToDisjointCI inst).IsDisjoint := by
  rw [boundedCIInst_isDisjoint_def]; refine ⟨fun idx ↦ ?_, shiftTriple_isDisjoint inst.conclusion⟩
  change (disjointPremise inst idx).IsDisjoint; unfold disjointPremise; dsimp only; split_ifs
  · unfold eqresPremise
    let a : Fin (6 * inst.numVars) := ⟨idx.1 / 6, by omega⟩
    let b : Fin (6 * inst.numVars) := ⟨3 * inst.numVars + idx.1 / 6, by omega⟩
    let c : Fin (6 * inst.numVars) := ⟨idx.1 / 6 + inst.numVars, by omega⟩
    let d : Fin (6 * inst.numVars) := ⟨3 * inst.numVars + (idx.1 / 6 + inst.numVars), by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
    have hac : a ≠ c := Fin.ne_of_val_ne (by dsimp [a, c]; omega)
    have had : a ≠ d := Fin.ne_of_val_ne (by dsimp [a, d]; omega)
    have hbc : b ≠ c := Fin.ne_of_val_ne (by dsimp [b, c]; omega)
    have hcd : c ≠ d := Fin.ne_of_val_ne (by dsimp [c, d]; omega)
    rcases idx.1 % 6 with _ | _ | _ | _ | _ | _ <;> first
      | exact disjoint_singletons hab hbc hac | exact disjoint_singletons hbc hac.symm hab.symm
      | exact disjoint_singletons hac.symm hab hbc.symm | exact disjoint_singletons hac hcd had
      | exact disjoint_singletons hcd had.symm hac.symm
      | exact disjoint_singletons had.symm hac hcd.symm
  · unfold markovPremise
    let a : Fin (6 * inst.numVars) := ⟨(idx.1 - 12 * inst.numVars) / 2, by omega⟩
    let b : Fin (6 * inst.numVars) := ⟨3 * inst.numVars + (idx.1 - 12 * inst.numVars) / 2, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
    have ha : a ∉ (Finset.univ.erase a).erase b := by simp
    have hb : b ∉ (Finset.univ.erase a).erase b := by simp
    cases (idx.1 - 12 * inst.numVars) % 2 <;> rw [ciTriple_isDisjoint_def]
    · exact ⟨Finset.disjoint_singleton_left.2 ha, Finset.disjoint_singleton_right.2 hb,
        Finset.disjoint_singleton.2 hab⟩
    · exact ⟨Finset.disjoint_singleton_left.2 hb, Finset.disjoint_singleton_right.2 ha,
        Finset.disjoint_singleton.2 hab.symm⟩
  · exact shiftTriple_isDisjoint _

/-- `reduceToDisjointCI` preserves constant-boundedness (`bounds j = 2` for all `j`). -/
theorem reduceToDisjointCI_isConstantBounded (inst : BoundedCIInst)
    (h : inst.IsConstantBounded) : (reduceToDisjointCI inst).IsConstantBounded := by
  rw [boundedCIInst_isConstantBounded_def] at h ⊢
  intro k; obtain ⟨j, hj⟩ := reduceToDisjointCI_bounds_mem inst k; exact hj.trans (h j)
private lemma proj_singleton_ce {n : ℕ} (T : JointDiscreteTuple n) (k : Fin n) :
    condEntropyBits T.pmf (T.proj {k}) (T.var k) = 0 ∧
    condEntropyBits T.pmf (T.var k) (T.proj {k}) = 0 :=
  ⟨ce_of_fun (fun v _ ↦ v) fun _ _ ↦ funext fun i ↦ by
      change T.var i.1 _ = T.var k _; rw [Finset.mem_singleton.1 i.2],
   ce_of_fun (fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩) fun _ _ ↦ rfl⟩
private lemma cmi_singleton_triple_iff {n : ℕ} (T : JointDiscreteTuple n) (a b c : Fin n) :
    condMutualInfoBits T.pmf (T.proj {a}) (T.proj {b}) (T.proj {c}) = 0 ↔
      condMutualInfoBits T.pmf (T.var a) (T.var b) (T.var c) = 0 :=
  cmi_congr_all (proj_singleton_ce T a).1 (proj_singleton_ce T a).2 (proj_singleton_ce T b).1
    (proj_singleton_ce T b).2 (proj_singleton_ce T c).1 (proj_singleton_ce T c).2 ▸ Iff.rfl
private lemma ce_subTuple_pair_swap {m : ℕ} {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X Y : Fin m → Ω → α) (A S : Finset (Fin m)) (j : Fin m)
    (hjA : j ∈ A) (hjS : j ∉ S) :
    condEntropyBits p (fun ω ↦ (subTuple X (A \ S) ω, subTuple Y S ω))
      (fun ω ↦ ((subTuple X (A \ insert j S) ω, subTuple Y S ω), X j ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ ((subTuple X (A \ insert j S) ω, subTuple Y S ω), X j ω))
      (fun ω ↦ (subTuple X (A \ S) ω, subTuple Y S ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ (subTuple X (A \ insert j S) ω, subTuple Y (insert j S) ω))
      (fun ω ↦ ((subTuple X (A \ insert j S) ω, subTuple Y S ω), Y j ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ ((subTuple X (A \ insert j S) ω, subTuple Y S ω), Y j ω))
      (fun ω ↦ (subTuple X (A \ insert j S) ω, subTuple Y (insert j S) ω)) = 0 := by
  have hins : A \ S = insert j (A \ insert j S) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
    · rintro ⟨hxA, hxS⟩; by_cases hxj : x = j <;> [exact Or.inl hxj; exact Or.inr ⟨hxA, by tauto⟩]
    · rintro (rfl | ⟨hxA, h⟩) <;> [exact ⟨hjA, hjS⟩; exact ⟨hxA, fun hxS ↦ h (Or.inr hxS)⟩]
  refine ⟨ce_of_fun (fun z ↦ (fun i ↦ if hi : i.1 = j then z.2 else z.1.1 ⟨i.1,
      (Finset.mem_insert.1 (hins ▸ i.2)).resolve_left hi⟩, z.1.2))
      (fun _ _ ↦ Prod.ext (funext fun i ↦ by by_cases hi : i.1 = j <;> simp [subTuple, hi]) rfl),
    ce_of_fun (fun z ↦ ((fun i ↦ z.1 ⟨i.1, hins ▸ Finset.mem_insert_of_mem i.2⟩, z.2),
      z.1 ⟨j, hins ▸ Finset.mem_insert_self j _⟩)) (fun _ _ ↦ rfl),
    ce_of_fun (fun z ↦ (z.1.1, fun i ↦ if hi : i.1 = j then z.2 else z.1.2 ⟨i.1,
      (Finset.mem_insert.1 i.2).resolve_left hi⟩))
      (fun _ _ ↦ Prod.ext rfl (funext fun i ↦ by by_cases hi : i.1 = j <;> simp [subTuple, hi])),
    ce_of_fun (fun z ↦ ((z.1, fun i ↦ z.2 ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
      z.2 ⟨j, Finset.mem_insert_self j S⟩)) (fun _ _ ↦ rfl)⟩
private lemma ce_pair_empty_fst {m : ℕ} {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X Y : Fin m → Ω → α) (S : Finset (Fin m)) :
    condEntropyBits p (subTuple Y S) (fun ω ↦ (subTuple X ∅ ω, subTuple Y S ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ (subTuple X ∅ ω, subTuple Y S ω)) (subTuple Y S) = 0 :=
  ⟨ce_of_fun Prod.snd fun _ _ ↦ rfl, ce_of_fun (fun f ↦ (fun i ↦ False.elim
    (Finset.notMem_empty i.1 i.2), f)) fun _ _ ↦ Prod.ext (funext fun i ↦ False.elim
      (Finset.notMem_empty i.1 i.2)) rfl⟩
private lemma ce_pair_empty_snd {m : ℕ} {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X Y : Fin m → Ω → α) (S : Finset (Fin m)) :
    condEntropyBits p (subTuple X S) (fun ω ↦ (subTuple X S ω, subTuple Y ∅ ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ (subTuple X S ω, subTuple Y ∅ ω)) (subTuple X S) = 0 :=
  ⟨ce_of_fun Prod.fst fun _ _ ↦ rfl, ce_of_fun (fun f ↦ (f, fun i ↦ False.elim
    (Finset.notMem_empty i.1 i.2))) fun _ _ ↦ Prod.ext rfl (funext fun i ↦ False.elim
      (Finset.notMem_empty i.1 i.2))⟩
private lemma ce_sdiff_empty {m : ℕ} {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X Y : Fin m → Ω → α) (A : Finset (Fin m)) :
    condEntropyBits p (subTuple X A) (fun ω ↦ (subTuple X (A \ ∅) ω, subTuple Y ∅ ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ (subTuple X (A \ ∅) ω, subTuple Y ∅ ω)) (subTuple X A) = 0 :=
  ⟨ce_of_fun (fun z i ↦ z.1 ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, Finset.notMem_empty _⟩⟩) fun _ _ ↦ rfl,
   ce_of_fun (fun f ↦ (fun i ↦ f ⟨i.1, (Finset.mem_sdiff.1 i.2).1⟩,
     fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)))
     fun _ _ ↦ Prod.ext rfl (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))⟩
private lemma exchange_left_finset {m : ℕ} {Ω α : Type*} [Fintype α]
    {p : PMF Ω} {X Y : Fin m → Ω → α}
    (hXY : ∀ i : Fin m, condEntropyBits p (X i) (Y i) = 0)
    (hMarkov : ∀ i : Fin m,
      condMutualInfoBits p (Y i) (subTuple Y (Finset.univ.erase i)) (X i) = 0)
    {A C D E F : Finset (Fin m)} (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hAE : Disjoint A E) (hAF : Disjoint A F) :
    condMutualInfoBits p (subTuple X A) (fun ω ↦ (subTuple X C ω, subTuple Y D ω))
      (fun ω ↦ (subTuple X E ω, subTuple Y F ω)) = 0 ↔
    condMutualInfoBits p (subTuple Y A) (fun ω ↦ (subTuple X C ω, subTuple Y D ω))
      (fun ω ↦ (subTuple X E ω, subTuple Y F ω)) = 0 := by
  let W := fun ω ↦ (subTuple X C ω, subTuple Y D ω)
  let Z := fun ω ↦ (subTuple X E ω, subTuple Y F ω)
  have hsub : ∀ S ⊆ A, condMutualInfoBits p (subTuple X A) W Z = 0 ↔
      condMutualInfoBits p (fun ω ↦ (subTuple X (A \ S) ω, subTuple Y S ω)) W Z = 0 := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _; obtain ⟨e1, e2⟩ := ce_sdiff_empty p X Y A
      rw [condMutualInfoBits_congr_func_left e2 e1]
    | @insert j S hjS ih =>
      intro hSA; have hjA : j ∈ A := hSA (Finset.mem_insert_self j S)
      obtain ⟨h1, h2, h3, h4⟩ := ce_subTuple_pair_swap p X Y A S j hjA hjS
      have hjs : j ∉ A \ insert j S := fun h ↦ (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self j S)
      have hexc := lemma_xy_left hXY hMarkov j hjs hjS (Finset.disjoint_left.1 hAC hjA)
        (Finset.disjoint_left.1 hAD hjA) (Finset.disjoint_left.1 hAE hjA)
        (Finset.disjoint_left.1 hAF hjA)
      rw [← cmi_congr_all h1 h2 (ce_id p W) (ce_id p W) (ce_id p Z) (ce_id p Z),
        ← cmi_congr_all h3 h4 (ce_id p W) (ce_id p W) (ce_id p Z) (ce_id p Z)] at hexc
      exact (ih (fun x hx ↦ hSA (Finset.mem_insert_of_mem hx))).trans hexc
  obtain ⟨e1, e2⟩ := ce_pair_empty_fst p X Y A; have hAA := hsub A (Finset.Subset.refl A)
  rw [Finset.sdiff_self] at hAA; rwa [condMutualInfoBits_congr_func_left e2 e1] at hAA
private lemma exchange_triple_finset {m : ℕ} {Ω α : Type*} [Fintype α]
    {p : PMF Ω} {X Y : Fin m → Ω → α}
    (hXY : ∀ i : Fin m, condEntropyBits p (X i) (Y i) = 0)
    (hMarkov : ∀ i : Fin m,
      condMutualInfoBits p (Y i) (subTuple Y (Finset.univ.erase i)) (X i) = 0)
    {A B C : Finset (Fin m)} (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    condMutualInfoBits p (subTuple Y A) (subTuple Y B) (subTuple Y C) = 0 ↔
    condMutualInfoBits p (subTuple X A) (subTuple X B) (subTuple X C) = 0 := by
  obtain ⟨hb1, hb2⟩ := ce_pair_empty_fst p X Y B; obtain ⟨hc1, hc2⟩ := ce_pair_empty_fst p X Y C
  obtain ⟨ha1, ha2⟩ := ce_pair_empty_snd p X Y A
  have hA : condMutualInfoBits p (subTuple Y A) (subTuple Y B) (subTuple Y C) = 0 ↔
      condMutualInfoBits p (subTuple X A) (subTuple Y B) (subTuple Y C) = 0 := by
    rw [cmi_congr_all (ce_id p _) (ce_id p _) hb1 hb2 hc1 hc2,
      cmi_congr_all (ce_id p _) (ce_id p _) hb1 hb2 hc1 hc2]
    exact (exchange_left_finset hXY hMarkov (C := ∅) (D := B) (E := ∅) (F := C)
      (Finset.disjoint_empty_right A) hAB (Finset.disjoint_empty_right A) hAC).symm
  have hB : condMutualInfoBits p (subTuple X A) (subTuple Y B) (subTuple Y C) = 0 ↔
      condMutualInfoBits p (subTuple X A) (subTuple X B) (subTuple Y C) = 0 := by
    rw [condMutualInfoBits_comm p (subTuple X A) (subTuple Y B),
      condMutualInfoBits_comm p (subTuple X A) (subTuple X B),
      cmi_congr_all (ce_id p _) (ce_id p _) ha1 ha2 hc1 hc2,
      cmi_congr_all (ce_id p _) (ce_id p _) ha1 ha2 hc1 hc2]
    exact (exchange_left_finset hXY hMarkov (A := B) (C := A) (D := ∅) (E := ∅) (F := C)
      hAB.symm (Finset.disjoint_empty_right B) (Finset.disjoint_empty_right B) hBC).symm
  have hC : condMutualInfoBits p (subTuple X A) (subTuple X B) (subTuple X C) = 0 ↔
      condMutualInfoBits p (subTuple X A) (subTuple X B) (subTuple Y C) = 0 := by
    have hsub : ∀ S ⊆ C, condMutualInfoBits p (subTuple X A) (subTuple X B) (subTuple X C) = 0 ↔
        condMutualInfoBits p (subTuple X A) (subTuple X B)
          (fun ω ↦ (subTuple X (C \ S) ω, subTuple Y S ω)) = 0 := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro _; obtain ⟨e1, e2⟩ := ce_sdiff_empty p X Y C
        rw [condMutualInfoBits_congr_func_cond e2 e1]
      | @insert j S hjS ih =>
        intro hSC; have hjC : j ∈ C := hSC (Finset.mem_insert_self j S)
        obtain ⟨h1, h2, h3, h4⟩ := ce_subTuple_pair_swap p X Y C S j hjC hjS
        obtain ⟨hu1, hu2⟩ := ce_pair_empty_snd p X Y A
        obtain ⟨hw1, hw2⟩ := ce_pair_empty_snd p X Y B
        have hjs : j ∉ C \ insert j S :=
          fun h ↦ (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self j S)
        have hexc := lemma_xy_right hXY hMarkov j (Finset.disjoint_right.1 hAC hjC)
          (Finset.notMem_empty j) (Finset.disjoint_right.1 hBC hjC) (Finset.notMem_empty j) hjs hjS
        rw [← cmi_congr_all hu1 hu2 hw1 hw2 h1 h2, ← cmi_congr_all hu1 hu2 hw1 hw2 h3 h4] at hexc
        exact (ih (fun x hx ↦ hSC (Finset.mem_insert_of_mem hx))).trans hexc
    have hCC := hsub C (Finset.Subset.refl C); rw [Finset.sdiff_self] at hCC
    rwa [condMutualInfoBits_congr_func_cond hc2 hc1] at hCC
  exact hA.trans (hB.trans hC.symm)
private lemma subTuple_image_ce_congr {n n₁ n₂ : ℕ} {Ω α : Type*} [Fintype α]
    {p : PMF Ω} {X : Fin n₁ → Ω → α} {X₀ : Fin n₂ → Ω → α} (S : Finset (Fin n))
    (f : Fin n → Fin n₁) (g : Fin n → Fin n₂)
    (hfg : ∀ j ∈ S, condEntropyBits p (X (f j)) (X₀ (g j)) = 0 ∧
      condEntropyBits p (X₀ (g j)) (X (f j)) = 0) :
    condEntropyBits p (subTuple X (S.image f)) (subTuple X₀ (S.image g)) = 0 ∧
    condEntropyBits p (subTuple X₀ (S.image g)) (subTuple X (S.image f)) = 0 := by
  have hside : ∀ {m₁ m₂ : ℕ} (U : Fin m₁ → Ω → α) (V : Fin m₂ → Ω → α) (φ : Fin n → Fin m₁)
      (ψ : Fin n → Fin m₂), (∀ j ∈ S, condEntropyBits p (U (φ j)) (V (ψ j)) = 0) →
      condEntropyBits p (subTuple U (S.image φ)) (subTuple V (S.image ψ)) = 0 := by
    intro m₁ m₂ U V φ ψ hUV
    have hf : ∀ i : S.image φ, ∃ (j : S) (χ : α → α), φ j.1 = i.1 ∧
        ∀ ω ∈ p.support, U i.1 ω = χ (V (ψ j.1) ω) := fun i ↦ by
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 i.2
      obtain ⟨χ, hχ⟩ := (condEntropyBits_eq_zero_iff_exists_fun p (U (φ j)) (V (ψ j))).1 (hUV j hj)
      exact ⟨⟨j, hj⟩, χ, hij, fun ω hω ↦ hij ▸ hχ ω hω⟩
    exact ce_of_fun (fun v i ↦ Classical.choose (Classical.choose_spec (hf i))
        (v ⟨ψ (Classical.choose (hf i)).1, Finset.mem_image_of_mem ψ (Classical.choose (hf i)).2⟩))
      fun ω hω ↦ funext fun i ↦ (Classical.choose_spec (Classical.choose_spec (hf i))).2 ω hω
  exact ⟨hside X X₀ f g fun j hj ↦ (hfg j hj).1, hside X₀ X g f fun j hj ↦ (hfg j hj).2⟩
private lemma fin_restrict_to_finBound {Ω α : Type*} [Fintype Ω] [Fintype α] {p : PMF Ω}
    {Y : Ω → α} {W : Ω → ℕ} (hcard : supportCardRV p W ≤ supportCardRV p Y)
    (hWY : rvCE p W Y = 0) {B : ℕ} (hYB : supportCardRV p Y ≤ B) (hB : 0 < B) :
    ∃ X : Ω → Fin B, rvCE p X W = 0 ∧ rvCE p W X = 0 ∧
      condEntropyBits p X Y = 0 ∧ supportCardRV p X ≤ supportCardRV p Y := by
  classical
  let suppΩ := Finset.univ.filter fun ω : Ω ↦ p ω ≠ 0; let S : Finset ℕ := suppΩ.image W
  have hSB : S.card ≤ B := by
    have h1 : S.card = supportCardRV p W := by
      rw [supportCardRV_def]; exact congrArg Finset.card (by ext; simp [S, suppΩ])
    exact h1 ▸ hcard.trans hYB
  let e := S.equivFin; let X : Ω → Fin B := fun ω ↦
    if hω : W ω ∈ S then ⟨(e ⟨W ω, hω⟩).1, (e ⟨W ω, hω⟩).2.trans_le hSB⟩ else ⟨0, hB⟩
  have hXW : rvCE p X W = 0 :=
    condEntropyBits_trans_of_eq_zero (condEntropyBits_restrictRV_left p X)
      (ce_of_fun (fun w ↦ if hw : w.1 ∈ S then ⟨(e ⟨w.1, hw⟩).1, (e ⟨w.1, hw⟩).2.trans_le hSB⟩
        else ⟨0, hB⟩) fun ω _ ↦ by by_cases hmem : W ω ∈ S <;> simp [X, restrictRV, hmem])
  have hWX : rvCE p W X = 0 := by
    obtain ⟨ω₀, _⟩ := p.support_nonempty
    refine condEntropyBits_trans_of_eq_zero (ce_of_fun (fun b ↦ if hb : b.1 < S.card then
        ⟨(e.symm ⟨b.1, hb⟩).1, by
          obtain ⟨ω', _, hω'⟩ := Finset.mem_image.1 (e.symm ⟨b.1, hb⟩).2
          exact hω' ▸ (restrictRV W ω').2⟩
      else restrictRV W ω₀) fun ω hω ↦ ?_) (condEntropyBits_restrictRV_right p X)
    have hmem : W ω ∈ S := Finset.mem_image.2 ⟨ω, Finset.mem_filter.2
      ⟨Finset.mem_univ ω, (p.mem_support_iff ω).1 hω⟩, rfl⟩
    simp only [X, hmem, ↓reduceDIte, (e ⟨W ω, hmem⟩).2]
    exact Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨W ω, hmem⟩)).symm
  have hXY : condEntropyBits p X Y = 0 := condEntropyBits_trans_of_eq_zero
    (condEntropyBits_restrictRV_right p X) (condEntropyBits_trans_of_eq_zero hXW
      (condEntropyBits_trans_of_eq_zero hWY (condEntropyBits_restrictRV_left p Y)))
  exact ⟨X, hXW, hWX, hXY, supportCardRV_le_of_condEntropyBits_eq_zero hXY⟩
private lemma ce_of_rvCE_zero {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : rvCE p X Y = 0) : condEntropyBits p X Y = 0 :=
  condEntropyBits_trans_of_eq_zero (condEntropyBits_restrictRV_right p X)
    (condEntropyBits_trans_of_eq_zero h (condEntropyBits_restrictRV_left p Y))
private lemma cmi_proj_empty_left {n : ℕ} (T : JointDiscreteTuple n) (t : CITriple n)
    (hn0 : n = 0) : condMutualInfoBits T.pmf (T.proj t.A) (T.proj t.B) (T.proj t.C) = 0 :=
  condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left
    (ce_of_fun (fun _ i ↦ False.elim (Nat.not_lt_zero i.1.1 (hn0 ▸ i.1.2)))
      fun _ _ ↦ funext fun i ↦ False.elim (Nat.not_lt_zero i.1.1 (hn0 ▸ i.1.2))) _
private lemma disjointPremise_eqres (inst : BoundedCIInst) (i sub : ℕ) (hi : i < 2 * inst.numVars)
    (hsub : sub < 6) (hlt : 6 * i + sub < 18 * inst.numVars + inst.numPremises) :
    disjointPremise inst ⟨6 * i + sub, hlt⟩ = eqresPremise i hi sub := by
  unfold disjointPremise; dsimp only; rw [dite_eq_left (by omega)]
  simp only [show (6 * i + sub) / 6 = i by omega, show (6 * i + sub) % 6 = sub by omega]
private lemma disjointPremise_markov (inst : BoundedCIInst) (i sub : ℕ)
    (hi : i < 3 * inst.numVars) (hsub : sub < 2)
    (hlt : 12 * inst.numVars + (2 * i + sub) < 18 * inst.numVars + inst.numPremises) :
    disjointPremise inst ⟨12 * inst.numVars + (2 * i + sub), hlt⟩ = markovPremise i hi sub := by
  unfold disjointPremise; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [show (12 * inst.numVars + (2 * i + sub) - 12 * inst.numVars) / 2 = i by omega,
    show (12 * inst.numVars + (2 * i + sub) - 12 * inst.numVars) % 2 = sub by omega]
private lemma disjointPremise_shift (inst : BoundedCIInst) (k : Fin inst.numPremises) :
    disjointPremise inst ⟨18 * inst.numVars + k.1, by omega⟩ = shiftTriple (inst.premises k) := by
  unfold disjointPremise; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun j ↦ shiftTriple (inst.premises j)) (Fin.ext (Nat.add_sub_cancel_left _ _))
private lemma cmi_eq_zero_of_var_eq_cond {n : ℕ} (T : JointDiscreteTuple n) {u v w : Fin n}
    (h : T.var u = T.var w ∨ T.var v = T.var w) :
    condMutualInfoBits T.pmf (T.proj {u}) (T.proj {v}) (T.proj {w}) = 0 := by
  rw [cmi_singleton_triple_iff]; rcases h with huw | hvw
  · rw [huw]; exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left (ce_id _ _) _
  · rw [condMutualInfoBits_comm, hvw]
    exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left (ce_id _ _) _
private noncomputable def pullModTuple {n : ℕ} (hn : 0 < n) (T : JointDiscreteTuple n) :
    JointDiscreteTuple (6 * n) :=
  ⟨T.cardΩ, T.cardΩ_pos, T.valBound, T.pmf, fun k ↦ T.var ⟨k.1 % n, Nat.mod_lt _ hn⟩⟩
private lemma pullModTuple_var_shift {n : ℕ} (hn : 0 < n) (T : JointDiscreteTuple n) {a b : ℕ}
    (ha : a < 6 * n) (hb : b < 6 * n) (hmod : a % n = b % n) :
    (pullModTuple hn T).var ⟨a, ha⟩ = (pullModTuple hn T).var ⟨b, hb⟩ :=
  funext fun ω ↦ congrArg (fun k ↦ T.var k ω) (Fin.ext hmod)
private lemma cmi_shiftTriple_mod {n : ℕ} (hn : 0 < n) (T : JointDiscreteTuple n) (t : CITriple n) :
    let T' := pullModTuple hn T
    condMutualInfoBits T'.pmf (T'.proj (shiftTriple t).A) (T'.proj (shiftTriple t).B)
      (T'.proj (shiftTriple t).C) =
      condMutualInfoBits T.pmf (T.proj t.A) (T.proj t.B) (T.proj t.C) := by
  intro T'
  let mkCe (S : Finset (Fin n)) (f : Fin n → Fin (6 * n)) (hm : ∀ j, (f j).1 % n = j.1) := by
    have h := subTuple_image_ce_congr (p := T.pmf) (X := T'.var) (X₀ := T.var) S f id fun j _ ↦
      ⟨ce_of_fun id fun ω _ ↦ congrArg (fun k ↦ T.var k ω) (Fin.ext (hm j)),
       ce_of_fun id fun ω _ ↦ congrArg (fun k ↦ T.var k ω) (Fin.ext (hm j).symm)⟩
    rwa [Finset.image_id] at h
  have hA := mkCe t.A (fun j ↦ ⟨j.1, by omega⟩) fun j ↦ Nat.mod_eq_of_lt j.2
  have hB := mkCe t.B (fun j ↦ ⟨n + j.1, by omega⟩) fun j ↦ by
    dsimp; rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt j.2
  have hC := mkCe t.C (fun j ↦ ⟨2 * n + j.1, by omega⟩) fun j ↦ by
    dsimp; rw [show 2 * n + j.1 = j.1 + n * 2 by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt j.2
  exact cmi_congr_all hA.1 hA.2 hB.1 hB.2 hC.1 hC.2
private lemma cmi_eq_zero_of_markov_mod {n : ℕ} (hn : 0 < n) (T : JointDiscreteTuple n) (i : ℕ)
    (hi : i < 3 * n) (sub : ℕ) : let T' := pullModTuple hn T
    condMutualInfoBits T'.pmf (T'.proj (markovPremise i hi sub).A)
      (T'.proj (markovPremise i hi sub).B) (T'.proj (markovPremise i hi sub).C) = 0 := by
  intro T'
  have heq := pullModTuple_var_shift hn T (a := i) (b := 3 * n + i) (by omega) (by omega)
    (by rw [add_comm, show i + 3 * n = i + n * 3 by ring, Nat.add_mul_mod_self_left])
  cases sub
  · exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left
      (condEntropyBits_trans_of_eq_zero (proj_singleton_ce T' _).1
        (heq ▸ (proj_singleton_ce T' _).2)) _
  · exact condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left
      (condEntropyBits_trans_of_eq_zero (proj_singleton_ce T' _).1
        (heq.symm ▸ (proj_singleton_ce T' _).2)) _
private lemma cmi_eq_zero_of_eqres_mod {n : ℕ} (hn : 0 < n) (T : JointDiscreteTuple n) (i : ℕ)
    (hi : i < 2 * n) (sub : ℕ) : let T' := pullModTuple hn T
    condMutualInfoBits T'.pmf (T'.proj (eqresPremise i hi sub).A)
      (T'.proj (eqresPremise i hi sub).B) (T'.proj (eqresPremise i hi sub).C) = 0 := by
  intro T'
  have hac := pullModTuple_var_shift hn T (a := i) (b := i + n) (by omega) (by omega) (by simp)
  have hab := pullModTuple_var_shift hn T (a := i) (b := 3 * n + i) (by omega) (by omega)
    (by rw [add_comm, show i + 3 * n = i + n * 3 by ring, Nat.add_mul_mod_self_left])
  have hcd := pullModTuple_var_shift hn T (a := i + n) (b := 3 * n + (i + n)) (by omega) (by omega)
    (by rw [show 3 * n + (i + n) = (i + n) + n * 3 by ring, Nat.add_mul_mod_self_left])
  rcases sub with _ | _ | _ | _ | _ | _ <;> unfold eqresPremise <;> dsimp only <;> first
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inl hac)
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inr hac.symm)
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inr hab)
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inr hcd)
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inl hac.symm)
    | exact cmi_eq_zero_of_var_eq_cond T' (Or.inl hcd.symm)
private lemma supportCard_eq_supportCardRV {n : ℕ} (T : JointDiscreteTuple n) (j : Fin n) :
    T.supportCard j = supportCardRV T.pmf (T.var j) := by
  classical
  change ((Finset.univ.filter fun ω : Fin T.cardΩ ↦ T.pmf ω ≠ 0).image (T.var j)).card = _
  rw [supportCardRV_def]; exact congrArg Finset.card (Finset.ext fun x ↦ by simp)
private lemma eqresPremises_to_predResThree {inst : BoundedCIInst}
    (T' : JointDiscreteTuple (6 * inst.numVars))
    (hprem' : ∀ idx : Fin (18 * inst.numVars + inst.numPremises),
      condMutualInfoBits T'.pmf (T'.proj (disjointPremise inst idx).A)
        (T'.proj (disjointPremise inst idx).B) (T'.proj (disjointPremise inst idx).C) = 0)
    (i : ℕ) (hi : i < 2 * inst.numVars) :
    predResThree T'.pmf (T'.var ⟨i, by omega⟩) (T'.var ⟨3 * inst.numVars + i, by omega⟩)
      (T'.var ⟨i + inst.numVars, by omega⟩) ∧
    predResThree T'.pmf (T'.var ⟨i, by omega⟩) (T'.var ⟨i + inst.numVars, by omega⟩)
      (T'.var ⟨3 * inst.numVars + (i + inst.numVars), by omega⟩) := by
  let a : Fin (6 * inst.numVars) := ⟨i, by omega⟩
  let b : Fin (6 * inst.numVars) := ⟨3 * inst.numVars + i, by omega⟩
  let c : Fin (6 * inst.numVars) := ⟨i + inst.numVars, by omega⟩
  let d : Fin (6 * inst.numVars) := ⟨3 * inst.numVars + (i + inst.numVars), by omega⟩
  have hp : ∀ sub < 6, condMutualInfoBits T'.pmf
      (T'.proj (eqresPremise (n := inst.numVars) i hi sub).A)
      (T'.proj (eqresPremise (n := inst.numVars) i hi sub).B)
      (T'.proj (eqresPremise (n := inst.numVars) i hi sub).C) = 0 := fun sub hs ↦ by
    have h := hprem' ⟨6 * i + sub, by omega⟩; rwa [disjointPremise_eqres inst i sub hi hs] at h
  exact ⟨(predResThree_iff T'.pmf (T'.var a) (T'.var b) (T'.var c)).2
      ⟨(cmi_singleton_triple_iff T' a b c).1 (hp 0 (by omega)),
       (cmi_singleton_triple_iff T' b c a).1 (hp 1 (by omega)),
       (cmi_singleton_triple_iff T' c a b).1 (hp 2 (by omega))⟩,
    (predResThree_iff T'.pmf (T'.var a) (T'.var c) (T'.var d)).2
      ⟨(cmi_singleton_triple_iff T' a c d).1 (hp 3 (by omega)),
       (cmi_singleton_triple_iff T' c d a).1 (hp 4 (by omega)),
       (cmi_singleton_triple_iff T' d a c).1 (hp 5 (by omega))⟩⟩
private lemma disjoint_markov_of_premise {inst : BoundedCIInst}
    (T' : JointDiscreteTuple (6 * inst.numVars))
    (hprem' : ∀ idx : Fin (18 * inst.numVars + inst.numPremises),
      condMutualInfoBits T'.pmf (T'.proj (disjointPremise inst idx).A)
        (T'.proj (disjointPremise inst idx).B) (T'.proj (disjointPremise inst idx).C) = 0)
    (X : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound)
    (hXZ_ce : ∀ i, condEntropyBits T'.pmf (X i) (T'.var (zVar i)) = 0)
    (hX_resc : ∀ i, condMutualInfoBits T'.pmf (T'.var (yVar i)) (T'.var (zVar i)) (X i) = 0)
    (i : Fin (3 * inst.numVars)) : condMutualInfoBits T'.pmf (T'.var (yVar i))
      (subTuple (fun k ↦ T'.var (yVar k)) (Finset.univ.erase i)) (X i) = 0 := by
  let Y : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound := fun k ↦ T'.var (yVar k)
  let Z : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound := fun k ↦ T'.var (zVar k)
  have hp := hprem' ⟨12 * inst.numVars + (2 * i.1 + 0), by omega⟩
  rw [disjointPremise_markov inst i.1 0 i.2 (by omega)] at hp
  change condMutualInfoBits T'.pmf (T'.proj {yVar i})
    (T'.proj ((Finset.univ.erase (yVar i)).erase (zVar i))) (T'.proj {zVar i}) = 0 at hp
  rw [condMutualInfoBits_congr_func_left (proj_singleton_ce T' (yVar i)).1
      (proj_singleton_ce T' (yVar i)).2, condMutualInfoBits_congr_func_cond
      (proj_singleton_ce T' (zVar i)).1 (proj_singleton_ce T' (zVar i)).2] at hp
  have hce : condEntropyBits T'.pmf
      (fun ω ↦ (subTuple Y (Finset.univ.erase i) ω, subTuple Z (Finset.univ.erase i) ω))
      (T'.proj ((Finset.univ.erase (yVar i)).erase (zVar i))) = 0 :=
    ce_of_fun (fun v ↦ (fun k ↦ v ⟨yVar k.1, Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by
          have := Fin.val_ne_of_ne (Finset.mem_erase.1 k.2).1; exact this), Finset.mem_univ _⟩⟩⟩,
      fun k ↦ v ⟨zVar k.1, Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by
          have := Fin.val_ne_of_ne (Finset.mem_erase.1 k.2).1; dsimp; omega),
        Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩⟩)) fun _ _ ↦ rfl
  have hp'' : condMutualInfoBits T'.pmf (Y i) (fun ω ↦ (subTuple Y (Finset.univ.erase i) ω,
      subTuple Z (Finset.univ.erase i) ω)) (Z i) = 0 :=
    le_antisymm (hp ▸ cmi_le_of_ce_right hce (Y i) (Z i)) (condMutualInfoBits_nonneg _ _ _ _)
  have hYZ_S : condMutualInfoBits T'.pmf (Y i) (fun ω ↦ ((subTuple Y (Finset.univ.erase i) ω,
      subTuple Z (Finset.univ.erase i) ω), Z i ω)) (X i) = 0 := by
    let S := fun ω ↦ (subTuple Y (Finset.univ.erase i) ω, subTuple Z (Finset.univ.erase i) ω)
    rw [condMutualInfoBits_comm T'.pmf (Y i) _ (X i)]
    change condMutualInfoBits T'.pmf (fun ω ↦ (S ω, Z i ω)) (Y i) (X i) = 0
    rw [cmi_swap_left T'.pmf S (Z i) (Y i) (X i)]
    have hchain := condMutualInfoBits_chain_rule T'.pmf S (Z i) (Y i) (X i)
    rw [cmi_swap_left] at hchain
    have hp_XZ : condMutualInfoBits T'.pmf S (Y i) (fun ω ↦ (Z i ω, X i ω)) = 0 := by
      rw [condMutualInfoBits_congr_func_cond
          (condEntropyBits_prod_of_left_right (ce_id T'.pmf (Z i)) (hXZ_ce i))
          (ce_of_fun Prod.fst fun _ _ ↦ rfl) S (Y i), condMutualInfoBits_comm]; exact hp''
    have hXZ := hX_resc i; rw [condMutualInfoBits_comm T'.pmf (Y i) (Z i) (X i)] at hXZ
    rw [hchain, hXZ, hp_XZ, add_zero]
  have hle := (cmi_proj_right T'.pmf (Y i) (subTuple Y (Finset.univ.erase i))
    (subTuple Z (Finset.univ.erase i)) (X i)).1.trans (cmi_proj_right T'.pmf (Y i)
    (fun ω ↦ (subTuple Y (Finset.univ.erase i) ω, subTuple Z (Finset.univ.erase i) ω))
    (Z i) (X i)).1
  rw [hYZ_S] at hle; exact le_antisymm hle (condMutualInfoBits_nonneg _ _ _ _)
private lemma disjoint_shift_cmi_Y {n : ℕ} (T' : JointDiscreteTuple (6 * n)) (t : CITriple n) :
    let Y : Fin (3 * n) → Fin T'.cardΩ → Fin T'.valBound := fun k ↦ T'.var (yVar k)
    condMutualInfoBits T'.pmf (T'.proj (shiftTriple t).A) (T'.proj (shiftTriple t).B)
      (T'.proj (shiftTriple t).C) =
    condMutualInfoBits T'.pmf (subTuple Y (t.A.image fun j ↦ ⟨j.1, by omega⟩))
      (subTuple Y (t.B.image fun j ↦ ⟨n + j.1, by omega⟩))
      (subTuple Y (t.C.image fun j ↦ ⟨2 * n + j.1, by omega⟩)) := by
  intro Y
  let c (o : ℕ) (ho : o + n ≤ 3 * n) (S : Finset (Fin n)) :=
    subTuple_image_ce_congr (p := T'.pmf) (X := T'.var) (X₀ := Y) S
      (fun j ↦ ⟨o + j.1, by omega⟩) (fun j ↦ ⟨o + j.1, by omega⟩)
      fun _ _ ↦ ⟨ce_of_fun id fun _ _ ↦ rfl, ce_of_fun id fun _ _ ↦ rfl⟩
  have hA := subTuple_image_ce_congr (p := T'.pmf) (X := T'.var) (X₀ := Y) t.A
    (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨j.1, by omega⟩)
    fun _ _ ↦ ⟨ce_of_fun id fun _ _ ↦ rfl, ce_of_fun id fun _ _ ↦ rfl⟩
  have hB := c n (by omega) t.B; have hC := c (2 * n) (by omega) t.C
  exact cmi_congr_all hA.1 hA.2 hB.1 hB.2 hC.1 hC.2
private lemma disjoint_shift_cmi_X {n : ℕ} (T' : JointDiscreteTuple (6 * n))
    (X : Fin (3 * n) → Fin T'.cardΩ → Fin T'.valBound)
    (hX_step : ∀ (i : ℕ) (hi : i < 2 * n),
      condEntropyBits T'.pmf (X ⟨i, by omega⟩) (X ⟨i + n, by omega⟩) = 0 ∧
      condEntropyBits T'.pmf (X ⟨i + n, by omega⟩) (X ⟨i, by omega⟩) = 0) (t : CITriple n) :
    let T : JointDiscreteTuple n :=
      ⟨T'.cardΩ, T'.cardΩ_pos, T'.valBound, T'.pmf, fun j ↦ X ⟨j.1, by omega⟩⟩
    condMutualInfoBits T'.pmf (subTuple X (t.A.image fun j ↦ ⟨j.1, by omega⟩))
      (subTuple X (t.B.image fun j ↦ ⟨n + j.1, by omega⟩))
      (subTuple X (t.C.image fun j ↦ ⟨2 * n + j.1, by omega⟩)) =
    condMutualInfoBits T.pmf (T.proj t.A) (T.proj t.B) (T.proj t.C) := by
  intro T
  have hA := subTuple_image_ce_congr (p := T'.pmf) (X := X) (X₀ := T.var) t.A
    (fun j ↦ ⟨j.1, by omega⟩) id fun _ _ ↦ ⟨ce_of_fun id fun _ _ ↦ rfl, ce_of_fun id fun _ _ ↦ rfl⟩
  have hB := subTuple_image_ce_congr (p := T'.pmf) (X := X) (X₀ := T.var)
    t.B (fun j ↦ ⟨n + j.1, by omega⟩) id fun j _ ↦ by
      have s := hX_step j.1 (by omega)
      rw [show (⟨j.1 + n, by omega⟩ : Fin (3 * n)) = ⟨n + j.1, by omega⟩ from
        Fin.ext (Nat.add_comm _ _)] at s
      exact ⟨s.2, s.1⟩
  have hC := subTuple_image_ce_congr (p := T'.pmf) (X := X) (X₀ := T.var)
    t.C (fun j ↦ ⟨2 * n + j.1, by omega⟩) id fun j _ ↦ by
      have s1 := hX_step j.1 (by omega); have s2 := hX_step (n + j.1) (by omega)
      rw [show (⟨j.1 + n, by omega⟩ : Fin (3 * n)) = ⟨n + j.1, by omega⟩ from
        Fin.ext (Nat.add_comm _ _)] at s1
      rw [show (⟨n + j.1 + n, by omega⟩ : Fin (3 * n)) = ⟨2 * n + j.1, by omega⟩ from
        Fin.ext (by dsimp; omega)] at s2
      exact ⟨condEntropyBits_trans_of_eq_zero s2.2 s1.2, condEntropyBits_trans_of_eq_zero s1.1 s2.1⟩
  rw [Finset.image_id] at hA hB hC; exact cmi_congr_all hA.1 hA.2 hB.1 hB.2 hC.1 hC.2
private lemma disjoint_image_offset {n : ℕ} (S₁ S₂ : Finset (Fin n)) (o₁ o₂ : ℕ)
    (ho₁ : o₁ + n ≤ 3 * n) (ho₂ : o₂ + n ≤ 3 * n) (hne : o₁ + n ≤ o₂) :
    Disjoint (S₁.image fun j ↦ (⟨o₁ + j.1, by omega⟩ : Fin (3 * n)))
      (S₂.image fun j ↦ (⟨o₂ + j.1, by omega⟩ : Fin (3 * n))) :=
  Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    have _ := ho₁; have _ := ho₂
    obtain ⟨_, _, ha⟩ := Finset.mem_image.1 hx₁; obtain ⟨_, _, hb⟩ := Finset.mem_image.1 hx₂
    have := congrArg Fin.val (ha.trans hb.symm); dsimp at this; omega
private lemma disjoint_shift_transfer {inst : BoundedCIInst}
    (T' : JointDiscreteTuple (6 * inst.numVars))
    (X : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound)
    (hXY : ∀ i, condEntropyBits T'.pmf (X i) (T'.var (yVar i)) = 0)
    (hMarkovX : ∀ i, condMutualInfoBits T'.pmf (T'.var (yVar i))
      (subTuple (fun k ↦ T'.var (yVar k)) (Finset.univ.erase i)) (X i) = 0)
    (hX_step : ∀ (i : ℕ) (hi : i < 2 * inst.numVars),
      condEntropyBits T'.pmf (X ⟨i, by omega⟩) (X ⟨i + inst.numVars, by omega⟩) = 0 ∧
      condEntropyBits T'.pmf (X ⟨i + inst.numVars, by omega⟩) (X ⟨i, by omega⟩) = 0)
    (t : CITriple inst.numVars) :
    let T : JointDiscreteTuple inst.numVars :=
      ⟨T'.cardΩ, T'.cardΩ_pos, T'.valBound, T'.pmf, fun j ↦ X ⟨j.1, by omega⟩⟩
    condMutualInfoBits T'.pmf (T'.proj (shiftTriple t).A) (T'.proj (shiftTriple t).B)
      (T'.proj (shiftTriple t).C) = 0 ↔
    condMutualInfoBits T.pmf (T.proj t.A) (T.proj t.B) (T.proj t.C) = 0 := by
  intro T; rw [disjoint_shift_cmi_Y T' t, ← disjoint_shift_cmi_X T' X hX_step t]
  have h1 : Disjoint (t.A.image fun j ↦ (⟨j.1, by omega⟩ : Fin (3 * inst.numVars)))
      (t.B.image fun j ↦ (⟨inst.numVars + j.1, by omega⟩ : Fin (3 * inst.numVars))) := by
    simpa using disjoint_image_offset t.A t.B 0 inst.numVars (by omega) (by omega) (by omega)
  have h2 := disjoint_image_offset t.B t.C inst.numVars (2 * inst.numVars)
    (by omega) (by omega) (by omega)
  have h3 : Disjoint (t.A.image fun j ↦ (⟨j.1, by omega⟩ : Fin (3 * inst.numVars)))
      (t.C.image fun j ↦ (⟨2 * inst.numVars + j.1, by omega⟩ : Fin (3 * inst.numVars))) := by
    simpa using disjoint_image_offset t.A t.C 0 (2 * inst.numVars) (by omega) (by omega) (by omega)
  exact exchange_triple_finset hXY hMarkovX h1 h2 h3

/-- Semantic equivalence of the disjoint reduction (`Section 6`):
`inst ∈ boundedCILang` iff `reduceToDisjointCI inst ∈ boundedCILang`. -/
theorem mem_boundedCILang_iff_reduceToDisjointCI (inst : BoundedCIInst) :
    inst ∈ boundedCILang ↔ reduceToDisjointCI inst ∈ boundedCILang := by
  rw [mem_boundedCILang_iff, mem_boundedCILang_iff]
  change _ ↔ ∀ T' : JointDiscreteTuple (6 * inst.numVars), (∀ k : Fin (6 * inst.numVars),
      T'.supportCard k ≤ inst.bounds ⟨k.1 % inst.numVars, Nat.mod_lt _ (by have := k.2; omega)⟩) →
    (∀ idx : Fin (18 * inst.numVars + inst.numPremises),
      condMutualInfoBits T'.pmf (T'.proj (disjointPremise inst idx).A)
        (T'.proj (disjointPremise inst idx).B) (T'.proj (disjointPremise inst idx).C) = 0) →
    condMutualInfoBits T'.pmf (T'.proj (shiftTriple inst.conclusion).A)
      (T'.proj (shiftTriple inst.conclusion).B) (T'.proj (shiftTriple inst.conclusion).C) = 0
  refine ⟨fun h T' hbounds' hprem' ↦ ?_, fun h' T hbounds hprem ↦ ?_⟩
  · by_cases hn0 : inst.numVars = 0
    · exact cmi_proj_empty_left T' _ (by omega)
    have hn : 0 < inst.numVars := Nat.pos_of_ne_zero hn0
    let Y : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound := fun i ↦ T'.var (yVar i)
    let Z : Fin (3 * inst.numVars) → Fin T'.cardΩ → Fin T'.valBound := fun i ↦ T'.var (zVar i)
    have hEqres := fun i hi ↦ eqresPremises_to_predResThree T' hprem' i hi
    have hX₀_all : ∀ i : Fin (3 * inst.numVars), ∃ W : Fin T'.cardΩ → ℕ,
        supportCardRV T'.pmf W ≤ supportCardRV T'.pmf (Y i) ∧ predResc T'.pmf (Y i) (Z i) W := by
      intro i; by_cases hi : i.1 < 2 * inst.numVars
      · obtain ⟨W, hc, h1, _, _⟩ := exists_common_part_of_predResThree (hEqres i.1 hi).1
        exact ⟨W, hc.trans (min_le_left _ _), h1⟩
      · obtain ⟨W, hc, _, _, h3⟩ :=
          exists_common_part_of_predResThree (hEqres (i.1 - inst.numVars) (by omega)).2
        have hYeq : T'.var ⟨i.1 - inst.numVars + inst.numVars, by omega⟩ = Y i :=
          congrArg T'.var (Fin.ext (by dsimp; omega))
        have hZeq : T'.var ⟨3 * inst.numVars + (i.1 - inst.numVars + inst.numVars), by omega⟩ =
            Z i :=
          congrArg T'.var (Fin.ext (by dsimp; omega))
        rw [hYeq] at hc h3; rw [hZeq] at h3; exact ⟨W, hc.trans (min_le_right _ _), h3⟩
    let X₀ : Fin (3 * inst.numVars) → Fin T'.cardΩ → ℕ := fun i ↦ Classical.choose (hX₀_all i)
    have hX₀_spec := fun i ↦ Classical.choose_spec (hX₀_all i)
    have hX₀_step : ∀ (i : ℕ) (hi : i < 2 * inst.numVars),
        rvCE T'.pmf (X₀ ⟨i, by omega⟩) (X₀ ⟨i + inst.numVars, by omega⟩) = 0 ∧
        rvCE T'.pmf (X₀ ⟨i + inst.numVars, by omega⟩) (X₀ ⟨i, by omega⟩) = 0 := fun i hi ↦ by
      obtain ⟨_, _, hw1a, hw1b, _⟩ := exists_common_part_of_predResThree (hEqres i hi).1
      obtain ⟨_, _, hw2a, _, hw2b⟩ := exists_common_part_of_predResThree (hEqres i hi).2
      have e1 := predResc_rvCE_equiv (hX₀_spec ⟨i, by omega⟩).2 hw1a
      have e2 := predResc_rvCE_equiv hw1b hw2a
      have e3 := predResc_rvCE_equiv hw2b (hX₀_spec ⟨i + inst.numVars, by omega⟩).2
      exact ⟨rvCE_trans e1.1 (rvCE_trans e2.1 e3.1), rvCE_trans e3.2 (rvCE_trans e2.2 e1.2)⟩
    have hvb_pos : 0 < T'.valBound := Fin.pos (Y ⟨0, by omega⟩ ⟨0, T'.cardΩ_pos⟩)
    have hY_vb : ∀ i, supportCardRV T'.pmf (Y i) ≤ T'.valBound := fun i ↦ by
      classical
      rw [supportCardRV_def]; exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have hXfin := fun i ↦
      fin_restrict_to_finBound (hX₀_spec i).1 (hX₀_spec i).2.2.1 (hY_vb i) hvb_pos
    let X := fun i ↦ Classical.choose (hXfin i)
    have hXX₀ := fun i ↦ Classical.choose_spec (hXfin i)
    have hX_ceZ := fun i ↦
      ce_of_rvCE_zero (condEntropyBits_trans_of_eq_zero (hXX₀ i).1 (hX₀_spec i).2.2.2)
    have hX_resc : ∀ i, condMutualInfoBits T'.pmf (Y i) (Z i) (X i) = 0 := fun i ↦ (cmi_congr_all
      (condEntropyBits_restrictRV_right _ _) (condEntropyBits_restrictRV_left _ _)
      (condEntropyBits_restrictRV_right _ _) (condEntropyBits_restrictRV_left _ _)
      (condEntropyBits_trans_of_eq_zero (condEntropyBits_restrictRV_right _ _) (hXX₀ i).1)
      (condEntropyBits_trans_of_eq_zero (hXX₀ i).2.1 (condEntropyBits_restrictRV_left _ _))).trans
      (hX₀_spec i).2.1
    have hX_step : ∀ (i : ℕ) (hi : i < 2 * inst.numVars),
        condEntropyBits T'.pmf (X ⟨i, by omega⟩) (X ⟨i + inst.numVars, by omega⟩) = 0 ∧
        condEntropyBits T'.pmf (X ⟨i + inst.numVars, by omega⟩) (X ⟨i, by omega⟩) = 0 := fun i hi ↦
      ⟨ce_of_rvCE_zero (rvCE_trans (hXX₀ ⟨i, by omega⟩).1
          (rvCE_trans (hX₀_step i hi).1 (hXX₀ ⟨i + inst.numVars, by omega⟩).2.1)),
       ce_of_rvCE_zero (rvCE_trans (hXX₀ ⟨i + inst.numVars, by omega⟩).1
          (rvCE_trans (hX₀_step i hi).2 (hXX₀ ⟨i, by omega⟩).2.1))⟩
    have hMarkovX := disjoint_markov_of_premise T' hprem' X hX_ceZ hX_resc
    let T : JointDiscreteTuple inst.numVars :=
      ⟨T'.cardΩ, T'.cardΩ_pos, T'.valBound, T'.pmf, fun j ↦ X ⟨j.1, by omega⟩⟩
    have hT_bounds : ∀ j : Fin inst.numVars, T.supportCard j ≤ inst.bounds j := fun j ↦ by
      have h3 := hbounds' ⟨j.1, by omega⟩
      rw [show (⟨j.1 % inst.numVars, Nat.mod_lt _ hn⟩ : Fin inst.numVars) = j from
        Fin.ext (Nat.mod_eq_of_lt j.2), supportCard_eq_supportCardRV T' ⟨j.1, by omega⟩] at h3
      rw [supportCard_eq_supportCardRV T j]; exact (hXX₀ ⟨j.1, by omega⟩).2.2.2.trans h3
    have hT_prem : ∀ k : Fin inst.numPremises, condMutualInfoBits T.pmf (T.proj (inst.premises k).A)
        (T.proj (inst.premises k).B) (T.proj (inst.premises k).C) = 0 := fun k ↦ by
      have hk := hprem' ⟨18 * inst.numVars + k.1, by omega⟩; rw [disjointPremise_shift inst k] at hk
      exact (disjoint_shift_transfer T' X
        (fun i ↦ (hXX₀ i).2.2.1) hMarkovX hX_step (inst.premises k)).1 hk
    exact (disjoint_shift_transfer T' X (fun i ↦ (hXX₀ i).2.2.1) hMarkovX hX_step
      inst.conclusion).2 (h T hT_bounds hT_prem)
  · by_cases hn0 : inst.numVars = 0
    · exact cmi_proj_empty_left T _ hn0
    have hn : 0 < inst.numVars := Nat.pos_of_ne_zero hn0; let T' := pullModTuple hn T
    have hbounds' : ∀ k : Fin (6 * inst.numVars),
        T'.supportCard k ≤ inst.bounds ⟨k.1 % inst.numVars, Nat.mod_lt _ hn⟩ := fun k ↦ by
      classical
      exact hbounds ⟨k.1 % inst.numVars, Nat.mod_lt _ hn⟩
    have hprem' : ∀ idx : Fin (18 * inst.numVars + inst.numPremises),
        condMutualInfoBits T'.pmf (T'.proj (disjointPremise inst idx).A)
          (T'.proj (disjointPremise inst idx).B) (T'.proj (disjointPremise inst idx).C) = 0 := by
      intro idx; by_cases h1 : idx.1 < 12 * inst.numVars
      · rw [show disjointPremise inst idx = eqresPremise (idx.1 / 6) (by omega) (idx.1 % 6) by
          unfold disjointPremise; dsimp only; exact dite_eq_left h1]
        exact cmi_eq_zero_of_eqres_mod hn T (idx.1 / 6) (by omega) (idx.1 % 6)
      · by_cases h2 : idx.1 < 18 * inst.numVars
        · rw [show disjointPremise inst idx = markovPremise ((idx.1 - 12 * inst.numVars) / 2)
            (by omega) ((idx.1 - 12 * inst.numVars) % 2) by
            unfold disjointPremise; dsimp only; rw [dite_eq_right h1, dite_eq_left h2]]
          exact cmi_eq_zero_of_markov_mod hn T _ _ _
        · rw [show disjointPremise inst idx =
            shiftTriple (inst.premises ⟨idx.1 - 18 * inst.numVars, by omega⟩) by
            unfold disjointPremise; dsimp only; rw [dite_eq_right h1, dite_eq_right h2]]
          exact (cmi_shiftTriple_mod hn T _).trans (hprem _)
    exact (cmi_shiftTriple_mod hn T inst.conclusion).symm.trans (h' T' hbounds' hprem')
end DisjointReduction

/-- Unfolding of `encodeBoundedCIInst (reduceToDisjointCI inst)`. -/
lemma encodeBoundedCIInst_reduceToDisjointCI_eq (inst : BoundedCIInst) :
    encodeBoundedCIInst (reduceToDisjointCI inst) =
      List.replicate (18 * inst.numVars + inst.numPremises) true ++ [false] ++
        List.replicate (6 * inst.numVars) true ++ [false] ++
        ((List.finRange (18 * inst.numVars + inst.numPremises)).flatMap fun i ↦
          encodeCITriple (disjointPremise inst i)) ++
        encodeCITriple (shiftTriple inst.conclusion) ++
        Computability.encodeBinaryNatList ((List.finRange (6 * inst.numVars)).map fun k ↦
          inst.bounds ⟨k.1 % inst.numVars, Nat.mod_lt _ (by have := k.2; omega)⟩) := by
  rw [encodeBoundedCIInst_def]; unfold reduceToDisjointCI; rfl

end Papers.arxiv_2408_02550
