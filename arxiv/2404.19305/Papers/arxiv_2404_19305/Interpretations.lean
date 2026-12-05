module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2404_19305.GravitySymmetries
public import Papers.arxiv_2404_19305.GravityDilations
public import Papers.arxiv_2404_19305.SpeciesOfStructure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active, Passive, and Leibniz Interpretations of Automorphisms

Formalizes Section 6 (`sec:AP`, lines 1518–1709, equations `AFB` and `symbolactive`) of
Schmidt's *Species of structure and physical dimensions* (`SSPDRevision.tex`,
`arXiv:2404.19305v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.EchelonProj`, `Papers.arxiv_2404_19305.EchelonSentence`,
  `Papers.arxiv_2404_19305.ObservationalReport`, and `Papers.arxiv_2404_19305.FramedReport`:
  observational reports (Ludwig's *Realtext*) and their frame decomposition `ℱ ∧ ℬ`.
* `Papers.arxiv_2404_19305.ModelConfirms` and `Papers.arxiv_2404_19305.IsConsistentWith`:
  naive confirmation of an observational report by a species of structure.
* `Papers.arxiv_2404_19305.leibnizReport` and `Papers.arxiv_2404_19305.leibniz_consistent_iff`:
  Leibniz transformation of observational reports and consistency invariance from transportability
  alone.
* `Papers.arxiv_2404_19305.activeReport`, `Papers.arxiv_2404_19305.active_modelConfirms_iff`,
  `Papers.arxiv_2404_19305.active_consistent_iff`, and
  `Papers.arxiv_2404_19305.active_fails_for_non_automorphism`: active interpretation of
  automorphisms fixing the frame `ℱ` and counterexample showing the necessity of `f ∈ Aut`.
* `Papers.arxiv_2404_19305.passiveReport`,
  `Papers.arxiv_2404_19305.passive_modelConfirms_iff`, and
  `Papers.arxiv_2404_19305.passive_consistent_iff`: passive interpretation of `f⁻¹` obtained by
  transforming frame objects while keeping proper objects and recalibrated numbers fixed.
* `Papers.arxiv_2404_19305.UnitRatioSentence`, `Papers.arxiv_2404_19305.massScheme`,
  `Papers.arxiv_2404_19305.IsMassStructure`, `Papers.arxiv_2404_19305.massSpecies`,
  `Papers.arxiv_2404_19305.mass_doubling_example`,
  `Papers.arxiv_2404_19305.mass_doubling_species_bridge`, and
  `Papers.arxiv_2404_19305.massSpecies_doubling_nonvacuous_witness`: mass-measurement species
  of structure, concrete framed mass-doubling theorems mapping `(2.3, μ, μ₁) ∈ σ₂` to
  `(4.6, f(μ), μ₁) ∈ σ₂` (active) and `(4.6, μ, f⁻¹(μ₁)) ∈ σ₂` (passive), and
  confirmation/consistency bridges.
* `Papers.arxiv_2404_19305.escapeVelocitySq`, `Papers.arxiv_2404_19305.escapeVelocity`,
  `Papers.arxiv_2404_19305.leibniz_massScaling_escapeVelocity_invariant`,
  `Papers.arxiv_2404_19305.leibniz_massScaling_nonvacuous_witness`,
  `Papers.arxiv_2404_19305.active_massScaling_impossible`, and
  `Papers.arxiv_2404_19305.active_massScaling_nonvacuous_witness`: Leibniz vs. active analysis
  of exclusive mass dilation `(1, 1, μ)` in Newtonian gravitation `TN` with concrete
  non-vacuous witnesses on `canonicalNewtonianGravityModel`.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v1`), Section `sec:AP` (lines 1518–1709): observational
  reports and frame decomposition `AFB` (lines 1536–1594), Leibniz interpretation (lines
  1595–1614), active interpretation `symbolactive` and mass-doubling example (lines 1616–1651),
  passive interpretation (lines 1655–1677), and exclusive mass scaling `(1, 1, μ)` in `TN`
  (lines 1684–1709).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u v w

/-! ### Observational reports, echelon sentences, and frame decomposition -/

/-- Path selecting a power-set component `σ_s ∈ 𝒫(τ_s(A, B))` inside a composite echelon
construction scheme `τ`. -/
inductive EchelonProj {a b : ℕ} : EchelonScheme a b → EchelonScheme a b → Type where
  /-- Direct power-set component `σ ∈ 𝒫(τ_s(A, B))`. -/
  | here (τs : EchelonScheme a b) : EchelonProj (.power τs) τs
  /-- Left projection from a product scheme `τ₁ × τ₂`. -/
  | left {τ₁ τ₂ τs : EchelonScheme a b} : EchelonProj τ₁ τs → EchelonProj (.prod τ₁ τ₂) τs
  /-- Right projection from a product scheme `τ₁ × τ₂`. -/
  | right {τ₁ τ₂ τs : EchelonScheme a b} : EchelonProj τ₂ τs → EchelonProj (.prod τ₁ τ₂) τs

namespace EchelonProj

/-- Extract the subset `σ_s ⊆ τ_s(A, B)` selected by an echelon projection `p` from a structure
`σ : τ.eval A B`. -/
@[expose] def select {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {τ τs : EchelonScheme a b} : EchelonProj τ τs → τ.eval A B → Set (τs.eval A B)
  | .here _, σ => EchelonScheme.toSet σ
  | .left p, σ => p.select (EchelonScheme.toProd σ).1
  | .right p, σ => p.select (EchelonScheme.toProd σ).2

@[simp] theorem select_here {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {τs : EchelonScheme a b} (σ : (EchelonScheme.power τs).eval A B) :
    (EchelonProj.here τs).select σ = EchelonScheme.toSet σ := rfl
@[simp] theorem select_left {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {τ₁ τ₂ τs : EchelonScheme a b} (p : EchelonProj τ₁ τs)
    (σ : (EchelonScheme.prod τ₁ τ₂).eval A B) :
    (EchelonProj.left (τ₂ := τ₂) p).select σ = p.select (EchelonScheme.toProd σ).1 := rfl
@[simp] theorem select_right {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {τ₁ τ₂ τs : EchelonScheme a b} (p : EchelonProj τ₂ τs)
    (σ : (EchelonScheme.prod τ₁ τ₂).eval A B) :
    (EchelonProj.right (τ₁ := τ₁) p).select σ = p.select (EchelonScheme.toProd σ).2 := rfl

private lemma toProd_map_prod {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {B' : Fin b → Type w} {τ₁ τ₂ : EchelonScheme a b} (f : ∀ j, B j ≃ B' j)
    (σ : (EchelonScheme.prod τ₁ τ₂).eval A B) :
    EchelonScheme.toProd ((EchelonScheme.prod τ₁ τ₂).map f σ) =
      (τ₁.map f (EchelonScheme.toProd σ).1, τ₂.map f (EchelonScheme.toProd σ).2) := by
  cases σ; rfl

/-- Naturality of structural component selection under echelon transport along arbitrary bijections
`f : ∀ j, B j ≃ B' j`. -/
theorem mem_select_map {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {B' : Fin b → Type w}
    {τ τs : EchelonScheme a b} (p : EchelonProj τ τs) (f : ∀ j, B j ≃ B' j) (σ : τ.eval A B)
    (x : τs.eval A B) : τs.map f x ∈ p.select (τ.map f σ) ↔ x ∈ p.select σ := by
  induction p with
  | here τs =>
    rw [select_here, select_here, EchelonScheme.mem_toSet_map, EchelonScheme.map_symm_apply_apply]
  | left p ih =>
    rw [select_left, select_left, toProd_map_prod]; exact ih (EchelonScheme.toProd σ).1 x
  | right p ih =>
    rw [select_right, select_right, toProd_map_prod]; exact ih (EchelonScheme.toProd σ).2 x

end EchelonProj

@[simp] private lemma echelonMap_ofAux {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {B' : Fin b → Type w} (i : Fin a) (f : ∀ j, B j ≃ B' j) (x : A i) :
    (EchelonScheme.aux i).map (B := B) f (EchelonScheme.ofAux x) = EchelonScheme.ofAux x := rfl
@[simp] private lemma echelonMap_ofProd {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    {B' : Fin b → Type w} (τ₁ τ₂ : EchelonScheme a b) (f : ∀ j, B j ≃ B' j)
    (p : τ₁.eval A B) (q : τ₂.eval A B) :
    (EchelonScheme.prod τ₁ τ₂).map f (EchelonScheme.ofProd (p, q)) =
      EchelonScheme.ofProd (τ₁.map f p, τ₂.map f q) := rfl

/-- An atomic echelon membership assertion `X_{ν s} ∈ σ_s` of an observational report over
auxiliary sets `A`, principal base sets `B`, and echelon scheme `τ`. -/
structure EchelonSentence {a b : ℕ} (A : Fin a → Type u) (B : Fin b → Type v)
    (τ : EchelonScheme a b) where
  /-- Component echelon scheme `τ_s` such that `σ_s ∈ 𝒫(τ_s(A, B))`. -/
  compScheme : EchelonScheme a b
  /-- Projection selecting the structural component `σ_s` from `σ : τ.eval A B`. -/
  proj : EchelonProj τ compScheme
  /-- Element `X_{ν s} ∈ τ_s(A, B)` constructed from object denotations and auxiliary values. -/
  elem : compScheme.eval A B

namespace EchelonSentence

variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {B' : Fin b → Type w}
  {τ : EchelonScheme a b}

/-- Truth of an atomic membership sentence `X_{ν s} ∈ σ_s` in a structure `σ : τ.eval A B`. -/
def Holds (s : EchelonSentence A B τ) (σ : τ.eval A B) : Prop := s.elem ∈ s.proj.select σ

theorem holds_def (s : EchelonSentence A B τ) (σ : τ.eval A B) :
    s.Holds σ ↔ s.elem ∈ s.proj.select σ := Iff.rfl

/-- Transport of an atomic sentence along principal-base bijections `f : ∀ j, B j ≃ B' j`,
replacing every principal object denotation `x_{kj}` by `f j x_{kj}` while fixing auxiliary
values `λ_ℓ`. -/
@[expose] def map (f : ∀ j, B j ≃ B' j) (s : EchelonSentence A B τ) :
    EchelonSentence A B' τ where
  compScheme := s.compScheme; proj := s.proj; elem := s.compScheme.map f s.elem

@[simp] theorem map_compScheme (f : ∀ j, B j ≃ B' j) (s : EchelonSentence A B τ) :
    (s.map f).compScheme = s.compScheme := rfl
@[simp] theorem map_proj (f : ∀ j, B j ≃ B' j) (s : EchelonSentence A B τ) :
    (s.map f).proj = s.proj := rfl
@[simp] theorem map_elem (f : ∀ j, B j ≃ B' j) (s : EchelonSentence A B τ) :
    (s.map f).elem = s.compScheme.map f s.elem := rfl
@[simp] theorem map_refl (s : EchelonSentence A B τ) :
    s.map (fun j ↦ Equiv.refl (B j)) = s := by cases s; simp [map]
@[simp] theorem map_trans {B₂ : Fin b → Type*} (f : ∀ j, B j ≃ B' j) (g : ∀ j, B' j ≃ B₂ j)
    (s : EchelonSentence A B τ) :
    s.map (fun j ↦ (f j).trans (g j)) = (s.map f).map g := by cases s; simp [map]; rfl

/-- Transport naturality of atomic sentence satisfaction: `(s.map f).Holds (τ.map f σ) ↔ s.Holds σ`
for arbitrary principal-base bijections `f`. -/
@[simp] theorem holds_map (f : ∀ j, B j ≃ B' j) (s : EchelonSentence A B τ) (σ : τ.eval A B) :
    (s.map f).Holds (τ.map f σ) ↔ s.Holds σ := s.proj.mem_select_map f σ s.elem

end EchelonSentence

/-- Observational report (Ludwig's *Realtext*) `𝒜` consisting of typified physical objects
`x_{kj} ∈ B_j`, concrete auxiliary values `λ_ℓ ∈ A_i` (such as real numbers), and a finite
conjunction of atomic echelon membership assertions `X_{ν s} ∈ σ_s`. -/
structure ObservationalReport {a b : ℕ} (A : Fin a → Type u) (B : Fin b → Type v)
    (τ : EchelonScheme a b) where
  /-- Typified physical object denotations `x_{kj} ∈ B_j` for each principal base set `B_j`. -/
  objects : ∀ j : Fin b, List (B j)
  /-- Concrete auxiliary values `λ_ℓ ∈ A_i` (for `A = ![ℝ]`, concrete real numbers). -/
  auxValues : ∀ i : Fin a, List (A i)
  /-- Finite conjunction of atomic echelon membership sentences `X_{ν s} ∈ σ_s`. -/
  sentences : List (EchelonSentence A B τ)

namespace ObservationalReport

variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {τ : EchelonScheme a b}

/-- Satisfaction of an observational report `R` by a structure `σ : τ.eval A B`: every atomic
measurement assertion `X_{ν s} ∈ σ_s` in `R` holds in `σ`. -/
def SatisfiedBy (R : ObservationalReport A B τ) (σ : τ.eval A B) : Prop :=
  ∀ s ∈ R.sentences, s.Holds σ

theorem satisfiedBy_def (R : ObservationalReport A B τ) (σ : τ.eval A B) :
    R.SatisfiedBy σ ↔ ∀ s ∈ R.sentences, s.Holds σ := Iff.rfl

/-- Conjunction `R₁ ∧ R₂` of two observational reports. -/
@[expose] def conj (R₁ R₂ : ObservationalReport A B τ) : ObservationalReport A B τ where
  objects j := R₁.objects j ++ R₂.objects j
  auxValues i := R₁.auxValues i ++ R₂.auxValues i
  sentences := R₁.sentences ++ R₂.sentences

@[simp] theorem satisfiedBy_conj (R₁ R₂ : ObservationalReport A B τ) (σ : τ.eval A B) :
    (R₁.conj R₂).SatisfiedBy σ ↔ R₁.SatisfiedBy σ ∧ R₂.SatisfiedBy σ := by
  simp only [satisfiedBy_def, conj, List.mem_append, or_imp, forall_and]

end ObservationalReport

/-- Frame decomposition `𝒜 = ℱ ∧ ℬ` separating frame-preparation statements `ℱ` (units,
coordinate bases, and reference objects) from proper measurement statements `ℬ`. -/
structure FramedReport {a b : ℕ} (A : Fin a → Type u) (B : Fin b → Type v)
    (τ : EchelonScheme a b) where
  /-- Frame sub-report `ℱ` declaring reference units and coordinate systems. -/
  frame : ObservationalReport A B τ
  /-- Proper observational report `ℬ` recording measurements relative to `ℱ`. -/
  proper : ObservationalReport A B τ

namespace FramedReport

variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {τ : EchelonScheme a b}

/-- Combined observational report `𝒜 = ℱ ∧ ℬ` associated with a framed report. -/
@[expose] def toReport (R : FramedReport A B τ) : ObservationalReport A B τ :=
  R.frame.conj R.proper

@[simp] theorem satisfiedBy_toReport (R : FramedReport A B τ) (σ : τ.eval A B) :
    R.toReport.SatisfiedBy σ ↔ R.frame.SatisfiedBy σ ∧ R.proper.SatisfiedBy σ :=
  ObservationalReport.satisfiedBy_conj R.frame R.proper σ

end FramedReport

/-- Fixed-model confirmation: the structure `(B, σ)` satisfies both the species axiom
`α(A, B, σ)` and all observational sentences of `R`. -/
def ModelConfirms {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (σ : S.scheme.eval S.A B) (R : ObservationalReport S.A B S.scheme) : Prop :=
  S.axiomPred B σ ∧ R.SatisfiedBy σ

theorem modelConfirms_def {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (σ : S.scheme.eval S.A B) (R : ObservationalReport S.A B S.scheme) :
    ModelConfirms S B σ R ↔ S.axiomPred B σ ∧ R.SatisfiedBy σ := Iff.rfl

/-- Naive confirmation criterion: `α(A, B, σ) ∧ 𝒜` is consistent on principal base sets `B`,
meaning there exists a structure `σ : S.scheme.eval S.A B` satisfying both `S.axiomPred B σ`
and `R`. -/
def IsConsistentWith {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (R : ObservationalReport S.A B S.scheme) : Prop :=
  ∃ σ : S.scheme.eval S.A B, ModelConfirms S B σ R

theorem isConsistentWith_def {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (R : ObservationalReport S.A B S.scheme) :
    IsConsistentWith S B R ↔ ∃ σ : S.scheme.eval S.A B, S.axiomPred B σ ∧ R.SatisfiedBy σ :=
  Iff.rfl

/-! ### Leibniz, active, and passive interpretations -/

section Interpretations

variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {B' : Fin b → Type w}
  {τ : EchelonScheme a b}

/-- **Leibniz transformation** `𝒜^f` of an observational report along any family of principal-base
bijections `f : ∀ j, B j ≃ B' j`: every physical object denotation `x_{kj}` is replaced by
`f j x_{kj}`, while all auxiliary values `λ_ℓ` (concrete numbers) remain fixed. -/
@[expose] def leibnizReport (f : ∀ j, B j ≃ B' j) (R : ObservationalReport A B τ) :
    ObservationalReport A B' τ where
  objects j := (R.objects j).map (f j)
  auxValues := R.auxValues
  sentences := R.sentences.map (EchelonSentence.map f)

@[simp] theorem leibnizReport_auxValues (f : ∀ j, B j ≃ B' j) (R : ObservationalReport A B τ) :
    (leibnizReport f R).auxValues = R.auxValues := rfl

@[simp]
theorem leibnizReport_refl (R : ObservationalReport A B τ) :
    leibnizReport (fun j ↦ Equiv.refl (B j)) R = R := by
  cases R with
  | mk objs aux sents =>
    simp only [leibnizReport]
    have ho : (fun j ↦ (objs j).map (Equiv.refl (B j))) = objs := by
      funext j; exact List.map_id' _
    have hs : sents.map (EchelonSentence.map fun j ↦ Equiv.refl (B j)) = sents :=
      (List.map_congr_left fun s _ ↦ EchelonSentence.map_refl s).trans (List.map_id' _)
    rw [ho, hs]

theorem leibnizReport_trans {B₂ : Fin b → Type*} (f : ∀ j, B j ≃ B' j) (g : ∀ j, B' j ≃ B₂ j)
    (R : ObservationalReport A B τ) :
    leibnizReport (fun j ↦ (f j).trans (g j)) R = leibnizReport g (leibnizReport f R) := by
  cases R; simp [leibnizReport, List.map_map, Function.comp_def]

/-- Satisfaction of the Leibniz-transformed report `𝒜^f` in the transported structure `τ(f)(σ)`
is equivalent to satisfaction of `𝒜` in `σ` for any bijections `f`. -/
@[simp]
theorem satisfiedBy_leibnizReport_map (f : ∀ j, B j ≃ B' j) (R : ObservationalReport A B τ)
    (σ : τ.eval A B) :
    (leibnizReport f R).SatisfiedBy (τ.map f σ) ↔ R.SatisfiedBy σ := by
  simp only [ObservationalReport.satisfiedBy_def, leibnizReport, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, EchelonSentence.holds_map]

/-- Fixed-model Leibniz invariance: `(B, σ)` confirms `𝒜` iff `(B', τ(f)(σ))` confirms `𝒜^f`,
using only `S.transportable` and requiring no automorphism condition on `f`. -/
theorem leibniz_modelConfirms_iff (S : SpeciesOfStructure.{u, v} a b) {B B' : Fin b → Type v}
    (f : ∀ j, B j ≃ B' j) (σ : S.scheme.eval S.A B) (R : ObservationalReport S.A B S.scheme) :
    ModelConfirms S B σ R ↔ ModelConfirms S B' (S.scheme.map f σ) (leibnizReport f R) := by
  rw [modelConfirms_def, modelConfirms_def, SpeciesOfStructure.axiomPred_def,
    SpeciesOfStructure.axiomPred_def, S.transportable f σ, satisfiedBy_leibnizReport_map]

/-- **Leibniz consistency invariance**: `α(A, B, σ) ∧ 𝒜` is consistent iff
`α(A, B', σ') ∧ 𝒜^f` is consistent for any family of bijections `f : ∀ j, B j ≃ B' j`. The proof
uses only `S.transportable` and does not require `f` to be an automorphism. -/
theorem leibniz_consistent_iff (S : SpeciesOfStructure.{u, v} a b) {B B' : Fin b → Type v}
    (f : ∀ j, B j ≃ B' j) (R : ObservationalReport S.A B S.scheme) :
    IsConsistentWith S B R ↔ IsConsistentWith S B' (leibnizReport f R) := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨S.scheme.map f σ, (leibniz_modelConfirms_iff S f σ R).mp h⟩
  · rintro ⟨σ', h'⟩
    refine ⟨S.scheme.map (fun j ↦ (f j).symm) σ', (leibniz_modelConfirms_iff S f _ R).mpr ?_⟩
    rwa [← Equiv.trans_apply, ← EchelonScheme.map_trans,
      show (fun j ↦ (f j).symm.trans (f j)) = fun j ↦ Equiv.refl (B' j) from
        funext fun j ↦ Equiv.symm_trans_self (f j),
      EchelonScheme.map_refl, Equiv.refl_apply]

/-- **Active transformation** `𝒜' = ℱ ∧ ℬ'` of a framed report `𝒜 = ℱ ∧ ℬ` along bijections `f`
(when `ℬ` has no frame-object references): the frame `ℱ` is fixed while `ℬ` is transformed by
`f`. -/
@[expose] def activeReport (f : ∀ j, B j ≃ B j) (R : FramedReport A B τ) :
    FramedReport A B τ where
  frame := R.frame
  proper := leibnizReport f R.proper

/-- **Passive transformation** `𝒜'' = ℱ'' ∧ ℬ''` for `f⁻¹` obtained from the actively transformed
report `𝒜'` by applying `f⁻¹` to every object denotation (transforming frame objects in `ℱ` by
`f⁻¹` while restoring proper objects in `ℬ` and keeping all numbers fixed). -/
@[expose] def passiveReport (f : ∀ j, B j ≃ B j) (R : FramedReport A B τ) :
    FramedReport A B τ where
  frame := leibnizReport (fun j ↦ (f j).symm) (activeReport f R).frame
  proper := leibnizReport (fun j ↦ (f j).symm) (activeReport f R).proper

@[simp]
theorem passiveReport_proper (f : ∀ j, B j ≃ B j) (R : FramedReport A B τ) :
    (passiveReport f R).proper = R.proper := by
  simp only [passiveReport, activeReport, ← leibnizReport_trans]
  have h : (fun j ↦ (f j).trans (f j).symm) = fun j ↦ Equiv.refl (B j) :=
    funext fun j ↦ Equiv.self_trans_symm (f j)
  rw [h, leibnizReport_refl]

theorem passiveReport_toReport_eq_leibniz_active (f : ∀ j, B j ≃ B j) (R : FramedReport A B τ) :
    (passiveReport f R).toReport =
      leibnizReport (fun j ↦ (f j).symm) (activeReport f R).toReport := by
  cases R with
  | mk frame proper =>
    cases frame; cases proper
    simp [passiveReport, activeReport, FramedReport.toReport, ObservationalReport.conj,
      leibnizReport, List.map_append]

/-- Fixed-model active confirmation invariance: for an automorphism `f ∈ Aut(A, B, σ)`, the model
`(B, σ)` confirms `ℱ ∧ ℬ` iff it confirms the actively transformed report `ℱ ∧ ℬ'`. The proof
crucially relies on `f.2 : τ.map f.1 σ = σ`. -/
theorem active_modelConfirms_iff (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (σ : S.scheme.eval S.A B) (f : AutGroup S.A B S.scheme σ) (R : FramedReport S.A B S.scheme) :
    ModelConfirms S B σ R.toReport ↔ ModelConfirms S B σ (activeReport f.1 R).toReport := by
  simp only [modelConfirms_def, FramedReport.satisfiedBy_toReport, activeReport]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmap := satisfiedBy_leibnizReport_map f.1 R.proper σ
  rw [f.2] at hmap
  exact hmap.symm

/-- **Active consistency invariance**: when `f` acts as an automorphism on every model of `S`
confirming the frame `ℱ`, `α(A, B, σ) ∧ (ℱ ∧ ℬ)` is consistent iff
`α(A, B, σ) ∧ (ℱ ∧ ℬ')` is consistent. -/
theorem active_consistent_iff (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (f : ∀ j, B j ≃ B j) (R : FramedReport S.A B S.scheme)
    (hAut : ∀ σ : S.scheme.eval S.A B, S.axiomPred B σ → R.frame.SatisfiedBy σ →
      S.scheme.map f σ = σ) :
    IsConsistentWith S B R.toReport ↔ IsConsistentWith S B (activeReport f R).toReport := by
  refine exists_congr fun σ ↦ ?_
  by_cases h : S.axiomPred B σ ∧ R.frame.SatisfiedBy σ
  · exact active_modelConfirms_iff S B σ ⟨f, hAut σ h.1 h.2⟩ R
  · constructor <;> intro hc <;>
      exact (h ⟨hc.1, (FramedReport.satisfiedBy_toReport ..).mp hc.2 |>.1⟩).elim

/-- Fixed-model passive confirmation invariance: for an automorphism `f ∈ Aut(A, B, σ)`, the model
`(B, σ)` confirms `ℱ ∧ ℬ` iff it confirms the passively transformed report `ℱ'' ∧ ℬ''`. -/
theorem passive_modelConfirms_iff (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (σ : S.scheme.eval S.A B) (f : AutGroup S.A B S.scheme σ) (R : FramedReport S.A B S.scheme) :
    ModelConfirms S B σ R.toReport ↔ ModelConfirms S B σ (passiveReport f.1 R).toReport := by
  rw [active_modelConfirms_iff S B σ f R, passiveReport_toReport_eq_leibniz_active]
  have hinv : S.scheme.map (fun j ↦ (f.1 j).symm) σ = σ := f⁻¹.2
  have hleib := leibniz_modelConfirms_iff S (fun j ↦ (f.1 j).symm) σ (activeReport f.1 R).toReport
  rw [hinv] at hleib
  exact hleib

/-- **Passive consistency invariance**: when `f` acts as an automorphism on every model of `S`
confirming the frame `ℱ`, `α(A, B, σ) ∧ (ℱ ∧ ℬ)` is consistent iff
`α(A, B, σ) ∧ (ℱ'' ∧ ℬ'')` is consistent. -/
theorem passive_consistent_iff (S : SpeciesOfStructure.{u, v} a b) (B : Fin b → Type v)
    (f : ∀ j, B j ≃ B j) (R : FramedReport S.A B S.scheme)
    (hAut : ∀ σ : S.scheme.eval S.A B, S.axiomPred B σ → R.frame.SatisfiedBy σ →
      S.scheme.map f σ = σ) :
    IsConsistentWith S B R.toReport ↔ IsConsistentWith S B (passiveReport f R).toReport := by
  rw [active_consistent_iff S B f R hAut, passiveReport_toReport_eq_leibniz_active]
  exact leibniz_consistent_iff S (fun j ↦ (f j).symm) (activeReport f R).toReport

/-- Counterexample demonstrating why the active interpretation requires `f ∈ Aut`: on the species
of strict orders (`strictOrderScheme`), the non-automorphism swapping `0 ↔ 3` and `1 ↔ 2` on `ℝ`
preserves consistency under the Leibniz interpretation (`leibniz_consistent_iff`), yet turns the
consistent framed report `(0 < 1) ∧ (2 < 3)` into the contradictory active report
`(0 < 1) ∧ (1 < 0)`. -/
theorem active_fails_for_non_automorphism :
    ∃ (S : SpeciesOfStructure.{0, 0} 0 1) (B : Fin 1 → Type) (f : ∀ j, B j ≃ B j)
      (R : FramedReport S.A B S.scheme),
      IsConsistentWith S B R.toReport ∧
      IsConsistentWith S B (leibnizReport f R.toReport) ∧
      ¬ IsConsistentWith S B (activeReport f R).toReport := by
  classical
  let S : SpeciesOfStructure.{0, 0} 0 1 :=
    { A := emptyAux
      scheme := strictOrderScheme
      axiomSet := fun B ↦ {σ | IsStrictOrder (B 0) (strictOrderRel σ)}
      transportable := fun f σ ↦ ⟨fun (h : IsStrictOrder _ _) ↦
        { irrefl := fun x hx ↦ h.irrefl _ ((strictOrderRel_map f σ x x).mp hx)
          trans := fun _ _ _ hxy hyz ↦ (strictOrderRel_map f σ _ _).mpr <|
            h.trans _ _ _ ((strictOrderRel_map f σ _ _).mp hxy)
              ((strictOrderRel_map f σ _ _).mp hyz) },
        fun (h : IsStrictOrder _ _) ↦
        { irrefl := fun x hx ↦ h.irrefl _ ((strictOrderRel_map f σ (f 0 x) (f 0 x)).mpr
            (by simpa using hx))
          trans := fun x y z hxy hyz ↦ by
            have h1 := (strictOrderRel_map f σ (f 0 x) (f 0 y)).mpr (by simpa using hxy)
            have h2 := (strictOrderRel_map f σ (f 0 y) (f 0 z)).mpr (by simpa using hyz)
            simpa using (strictOrderRel_map f σ (f 0 x) (f 0 z)).mp (h.trans _ _ _ h1 h2) }⟩ }
  let g : ℝ ≃ ℝ := (Equiv.swap (0 : ℝ) 3).trans (Equiv.swap (1 : ℝ) 2)
  let f : ∀ j : Fin 1, (fun _ : Fin 1 ↦ ℝ) j ≃ (fun _ : Fin 1 ↦ ℝ) j := fun _ ↦ g
  let mkLt (x y : ℝ) : EchelonSentence emptyAux (fun _ : Fin 1 ↦ ℝ) strictOrderScheme :=
    ⟨.prod (.prin 0) (.prin 0), .here _,
      EchelonScheme.ofProd (EchelonScheme.ofPrin x, EchelonScheme.ofPrin y)⟩
  let R : FramedReport emptyAux (fun _ : Fin 1 ↦ ℝ) strictOrderScheme :=
    { frame := ⟨fun _ ↦ [0, 1], fun i ↦ i.elim0, [mkLt 0 1]⟩
      proper := ⟨fun _ ↦ [2, 3], fun i ↦ i.elim0, [mkLt 2 3]⟩ }
  let σR : strictOrderScheme.eval emptyAux (fun _ : Fin 1 ↦ ℝ) :=
    EchelonScheme.ofSet {p | (EchelonScheme.toProd p).1.down < (EchelonScheme.toProd p).2.down}
  have hcons : IsConsistentWith S (fun _ ↦ ℝ) R.toReport := by
    refine ⟨σR, inferInstanceAs (IsStrictOrder ℝ (· < ·)),
      (FramedReport.satisfiedBy_toReport R σR).mpr ⟨?_, ?_⟩⟩
    · intro s hs; simp only [R, List.mem_singleton] at hs; subst hs
      exact show (0 : ℝ) < 1 by norm_num
    · intro s hs; simp only [R, List.mem_singleton] at hs; subst hs
      exact show (2 : ℝ) < 3 by norm_num
  refine ⟨S, fun _ ↦ ℝ, f, R, hcons, (leibniz_consistent_iff S f R.toReport).mp hcons, ?_⟩
  rintro ⟨σ, (hord : IsStrictOrder ℝ (strictOrderRel σ)), hsat⟩
  have hpair := (FramedReport.satisfiedBy_toReport (activeReport f R) σ).mp hsat
  have h01 : strictOrderRel σ 0 1 := hpair.1 (mkLt 0 1) (by simp [activeReport, R])
  have h23 : (mkLt 2 3 |>.map f).Holds σ := hpair.2 _ (by simp [activeReport, leibnizReport, R])
  have hg2 : g 2 = 1 := by simp [g, Equiv.swap_apply_def]
  have hg3 : g 3 = 0 := by simp [g, Equiv.swap_apply_def]
  have h10 : strictOrderRel σ 1 0 := by
    change strictOrderRel σ (g 2) (g 3) at h23
    rwa [hg2, hg3] at h23
  exact hord.irrefl 0 (hord.trans 0 1 0 h01 h10)

end Interpretations

/-! ### Unit-relative measurements and the mass-doubling example -/

/-- A unit-relative scalar-multiplication assertion `(λ, x, u) ∈ σ_s` over a single real auxiliary
base set `A₁ = ℝ`, expressing `x = λ • u` relative to a frame unit `u ∈ B j`. -/
structure UnitRatioSentence {b : ℕ} (B : Fin b → Type v) (τ : EchelonScheme 1 b) where
  /-- Index `j` of the principal base set `B j` (e.g. mass range `ℳ`). -/
  idx : Fin b
  /-- Projection selecting the external scalar-multiplication relation
  `σ_s ∈ 𝒫(ℝ × B_j × B_j)`. -/
  proj : EchelonProj τ (.prod (.aux 0) (.prod (.prin idx) (.prin idx)))
  /-- Numerical measurement value `λ ∈ ℝ`. -/
  val : ℝ
  /-- Measured non-frame quantity `x ∈ B j`. -/
  obj : B idx
  /-- Frame unit `u ∈ B j`. -/
  unit : B idx

namespace UnitRatioSentence

variable {b : ℕ} {B : Fin b → Type v} {B' : Fin b → Type w} {τ : EchelonScheme 1 b}

/-- Convert a `UnitRatioSentence` into its atomic `EchelonSentence` `(val, obj, unit) ∈ σ_s`. -/
@[expose] def toSentence (u : UnitRatioSentence B τ) : EchelonSentence ohmAux B τ where
  compScheme := .prod (.aux 0) (.prod (.prin u.idx) (.prin u.idx))
  proj := u.proj
  elem := EchelonScheme.ofProd (EchelonScheme.ofAux u.val,
    EchelonScheme.ofProd (EchelonScheme.ofPrin u.obj, EchelonScheme.ofPrin u.unit))

theorem toSentence_def (u : UnitRatioSentence B τ) :
    u.toSentence =
      { compScheme := .prod (.aux 0) (.prod (.prin u.idx) (.prin u.idx))
        proj := u.proj
        elem := EchelonScheme.ofProd (EchelonScheme.ofAux u.val,
          EchelonScheme.ofProd (EchelonScheme.ofPrin u.obj, EchelonScheme.ofPrin u.unit)) } :=
  rfl

/-- Leibniz transformation `(λ, f(x), f(u)) ∈ σ_s`: transforms both object and unit while keeping
the numerical value `λ` fixed. -/
@[expose] def leibniz (f : ∀ j, B j ≃ B' j) (u : UnitRatioSentence B τ) :
    UnitRatioSentence B' τ where
  idx := u.idx; proj := u.proj; val := u.val; obj := f u.idx u.obj; unit := f u.idx u.unit

@[simp] theorem toSentence_leibniz (f : ∀ j, B j ≃ B' j) (u : UnitRatioSentence B τ) :
    (u.leibniz f).toSentence = u.toSentence.map f := rfl

/-- Active transformation `(k · λ, f(x), u) ∈ σ_s` for an automorphism scaling `B j` by `k`:
keeps the frame unit `u` fixed, transforms the measured quantity `x ↦ f(x)`, and recalibrates the
numerical reading `λ ↦ k · λ`. -/
@[expose] def active (f : ∀ j, B j ≃ B j) (k : ℝ) (u : UnitRatioSentence B τ) :
    UnitRatioSentence B τ where
  idx := u.idx; proj := u.proj; val := k * u.val; obj := f u.idx u.obj; unit := u.unit

theorem active_def (f : ∀ j, B j ≃ B j) (k : ℝ) (u : UnitRatioSentence B τ) :
    u.active f k =
      { idx := u.idx, proj := u.proj, val := k * u.val,
        obj := f u.idx u.obj, unit := u.unit } :=
  rfl

/-- Passive transformation `(k · λ, x, f⁻¹(u)) ∈ σ_s` for `f⁻¹`, obtained by applying `leibniz f⁻¹`
to the active sentence: keeps the measured object `x` and recalibrated number `k · λ` fixed while
replacing the frame unit `u` by `f⁻¹(u)`. -/
@[expose] def passive (f : ∀ j, B j ≃ B j) (k : ℝ) (u : UnitRatioSentence B τ) :
    UnitRatioSentence B τ where
  idx := u.idx; proj := u.proj; val := k * u.val; obj := u.obj; unit := (f u.idx).symm u.unit

theorem passive_def (f : ∀ j, B j ≃ B j) (k : ℝ) (u : UnitRatioSentence B τ) :
    u.passive f k =
      { idx := u.idx, proj := u.proj, val := k * u.val,
        obj := u.obj, unit := (f u.idx).symm u.unit } :=
  rfl

theorem toSentence_passive_eq_leibniz_active (f : ∀ j, B j ≃ B j) (k : ℝ)
    (u : UnitRatioSentence B τ) :
    (u.passive f k).toSentence = (u.active f k).toSentence.map (fun j ↦ (f j).symm) := by
  simp only [passive, active, toSentence, EchelonSentence.map]
  congr 1
  change EchelonScheme.ofProd (EchelonScheme.ofAux (A := ohmAux) (B := B) (k * u.val),
      EchelonScheme.ofProd (EchelonScheme.ofPrin u.obj,
        EchelonScheme.ofPrin ((f u.idx).symm u.unit))) =
    EchelonScheme.ofProd (EchelonScheme.ofAux (A := ohmAux) (B := B) (k * u.val),
      EchelonScheme.ofProd (EchelonScheme.ofPrin ((f u.idx).symm (f u.idx u.obj)),
        EchelonScheme.ofPrin ((f u.idx).symm u.unit)))
  simp

/-- Active equivalence for a unit-relative scalar-multiplication sentence: when `σ_s` encodes
external multiplication `(c, w, v) ∈ σ_s ↔ w = c • v` and `f ∈ Aut(ℝ, B, σ)` satisfies
`f(u) = k • u`, `(λ, x, u) ∈ σ_s` holds in `σ` iff `(k · λ, f(x), u) ∈ σ_s` holds in `σ`. -/
theorem active_holds_iff (σ : τ.eval ohmAux B) (f : AutGroup ohmAux B τ σ) (k : ℝ)
    (u : UnitRatioSentence B τ) [AddCommGroup (B u.idx)] [Module ℝ (B u.idx)]
    (hsmul : ∀ (c : ℝ) (w v : B u.idx),
      EchelonScheme.ofProd (EchelonScheme.ofAux c,
        EchelonScheme.ofProd (EchelonScheme.ofPrin w, EchelonScheme.ofPrin v)) ∈ u.proj.select σ ↔
        w = c • v)
    (hfunit : f.1 u.idx u.unit = k • u.unit) :
    u.toSentence.Holds σ ↔ (u.active f.1 k).toSentence.Holds σ := by
  have h1 : u.toSentence.Holds σ ↔ (u.leibniz f.1).toSentence.Holds σ := by
    rw [toSentence_leibniz]
    have hmap := EchelonSentence.holds_map f.1 u.toSentence σ
    rw [f.2] at hmap
    exact hmap.symm
  rw [h1, EchelonSentence.holds_def, EchelonSentence.holds_def]
  change EchelonScheme.ofProd (EchelonScheme.ofAux u.val,
        EchelonScheme.ofProd (EchelonScheme.ofPrin (f.1 u.idx u.obj),
          EchelonScheme.ofPrin (f.1 u.idx u.unit))) ∈ u.proj.select σ ↔
      EchelonScheme.ofProd (EchelonScheme.ofAux (k * u.val),
        EchelonScheme.ofProd (EchelonScheme.ofPrin (f.1 u.idx u.obj),
          EchelonScheme.ofPrin u.unit)) ∈ u.proj.select σ
  rw [hsmul, hsmul, hfunit, smul_smul, mul_comm]

/-- Passive equivalence for a unit-relative scalar-multiplication sentence: under the same
hypotheses as `active_holds_iff`, `(λ, x, u) ∈ σ_s` holds in `σ` iff
`(k · λ, x, f⁻¹(u)) ∈ σ_s` holds in `σ`. -/
theorem passive_holds_iff (σ : τ.eval ohmAux B) (f : AutGroup ohmAux B τ σ) (k : ℝ)
    (u : UnitRatioSentence B τ) [AddCommGroup (B u.idx)] [Module ℝ (B u.idx)]
    (hsmul : ∀ (c : ℝ) (w v : B u.idx),
      EchelonScheme.ofProd (EchelonScheme.ofAux c,
        EchelonScheme.ofProd (EchelonScheme.ofPrin w, EchelonScheme.ofPrin v)) ∈ u.proj.select σ ↔
        w = c • v)
    (hfunit : f.1 u.idx u.unit = k • u.unit) :
    u.toSentence.Holds σ ↔ (u.passive f.1 k).toSentence.Holds σ := by
  rw [active_holds_iff σ f k u hsmul hfunit, toSentence_passive_eq_leibniz_active]
  have hmap := EchelonSentence.holds_map (fun j ↦ (f.1 j).symm) (u.active f.1 k).toSentence σ
  have hinv : τ.map (fun j ↦ (f.1 j).symm) σ = σ := f⁻¹.2
  rw [hinv] at hmap
  exact hmap.symm

end UnitRatioSentence

section MassMeasurementExample

/-- Principal base family `B = ⟨𝒫, ℳ⟩` for point particles and a mass space. -/
@[expose, reducible] def massPrincipal (Particles ℳ : Type v) : Fin 2 → Type v
  | 0 => Particles
  | 1 => ℳ

/-- Echelon scheme `𝒫(𝒫 × ℳ) × 𝒫(ℝ × ℳ × ℳ)` for the mass-assignment component `σ₁` and external
scalar multiplication `σ₂`. -/
@[expose, reducible] def massScheme : EchelonScheme 1 2 :=
  (EchelonScheme.power (.prod (.prin 0) (.prin 1))).prod
    (EchelonScheme.power (.prod (.aux 0) (.prod (.prin 1) (.prin 1))))

/-- Projection selecting `σ₁ ∈ 𝒫(𝒫 × ℳ)` from `massScheme`. -/
@[expose] def massGraphProj : EchelonProj massScheme (.prod (.prin 0) (.prin 1)) :=
  .left (.here _)

/-- Projection selecting `σ₂ ∈ 𝒫(ℝ × ℳ × ℳ)` from `massScheme`. -/
@[expose] def massSmulProj : EchelonProj massScheme (.prod (.aux 0) (.prod (.prin 1) (.prin 1))) :=
  .right (.here _)

/-- Atomic echelon sentence `(p, μ) ∈ σ₁` asserting that particle `p` has mass `μ`. -/
@[expose] def massGraphSentence {Particles ℳ : Type v} (p : Particles) (μ : ℳ) :
    EchelonSentence ohmAux (massPrincipal Particles ℳ) massScheme where
  compScheme := .prod (.prin 0) (.prin 1)
  proj := massGraphProj
  elem := EchelonScheme.ofProd (EchelonScheme.ofPrin p, EchelonScheme.ofPrin μ)

@[simp] theorem massGraphSentence_map {Particles ℳ : Type v}
    (f : ∀ j : Fin 2, massPrincipal Particles ℳ j ≃ massPrincipal Particles ℳ j)
    (p : Particles) (μ : ℳ) :
    (massGraphSentence p μ).map f = massGraphSentence (f 0 p) (f 1 μ) := rfl

/-- Structural element `(σ₁, σ₂)` induced by a mass assignment `m : Particles → ℳ` on a real vector
space `ℳ`. -/
@[expose] def massStructure {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles → ℳ) : massScheme.eval ohmAux (massPrincipal Particles ℳ) :=
  EchelonScheme.ofProd
    (EchelonScheme.ofSet {p | m p.1.down = p.2.down},
     EchelonScheme.ofSet {q | q.2.1.down = q.1.down • q.2.2.down})

/-- Automorphism of `massStructure m` scaling masses by `c : PosReal` when `m : Particles ≃ ℳ` is
bijective (acting on particles by `p ↦ m⁻¹(c • m(p))` and on `ℳ` by `μ ↦ c • μ`). -/
noncomputable def massDilationAut {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles ≃ ℳ) (c : PosReal) :
    AutGroup ohmAux (massPrincipal Particles ℳ) massScheme (massStructure m) := by
  let fM : ℳ ≃ ℳ := ⟨(c.1 • ·), (c.1⁻¹ • ·), inv_smul_smul₀ c.2.ne', smul_inv_smul₀ c.2.ne'⟩
  let fP : Particles ≃ Particles := (m.trans fM).trans m.symm
  let f : ∀ j : Fin 2, massPrincipal Particles ℳ j ≃ massPrincipal Particles ℳ j :=
    fun | 0 => fP | 1 => fM
  refine ⟨f, Prod.ext (Set.ext fun x ↦ ?_) (Set.ext fun q ↦ ?_)⟩
  · change x ∈ EchelonScheme.toSet ((EchelonScheme.power (.prod (.prin 0) (.prin 1))).map f
        (massStructure m).1) ↔ _
    rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm]
    rcases x with ⟨⟨p⟩, ⟨μ⟩⟩
    have hfp : m (fP.symm p) = c.1⁻¹ • m p := by
      change m (m.symm (fM.symm (m p))) = _; simp [fM]
    change m (fP.symm p) = fM.symm μ ↔ m p = μ
    rw [hfp]; change c.1⁻¹ • m p = c.1⁻¹ • μ ↔ m p = μ
    exact (smul_right_injective ℳ (inv_ne_zero c.2.ne')).eq_iff
  · change q ∈ EchelonScheme.toSet
        ((EchelonScheme.power (.prod (.aux 0) (.prod (.prin 1) (.prin 1)))).map f
          (massStructure m).2) ↔ _
    rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm]
    rcases q with ⟨⟨r⟩, ⟨w⟩, ⟨u⟩⟩
    change fM.symm w = r • fM.symm u ↔ w = r • u
    change c.1⁻¹ • w = r • (c.1⁻¹ • u) ↔ w = r • u
    rw [smul_comm]
    exact (smul_right_injective ℳ (inv_ne_zero c.2.ne')).eq_iff

/-- Concrete instantiation of Schmidt's framed mass-doubling example (`L1557–1570`, `L1622–1626`,
`L1664–1671`): under mass doubling `f` (`c = 2`), the framed report
`ℱ ∧ ((p, μ) ∈ σ₁ ∧ (2.3, μ, μ₁) ∈ σ₂)` transforms actively to
`ℱ ∧ ((f(p), f(μ)) ∈ σ₁ ∧ (4.6, f(μ), μ₁) ∈ σ₂)` and passively (via `leibnizReport f⁻¹`) to
`ℱ^{f⁻¹} ∧ ((p, μ) ∈ σ₁ ∧ (4.6, μ, f⁻¹(μ₁)) ∈ σ₂)`, all equivalent in `massStructure m`. -/
theorem mass_doubling_example {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles ≃ ℳ) (p : Particles) (μ μ₁ : ℳ) :
    let two : PosReal := ⟨2, two_pos⟩
    let f := massDilationAut m two
    let u : UnitRatioSentence (massPrincipal Particles ℳ) massScheme :=
      ⟨1, massSmulProj, (2.3 : ℝ), μ, μ₁⟩
    let frameR : ObservationalReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨fun | 0 => [] | 1 => [μ₁], fun _ => [], []⟩
    let R : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨frameR, ⟨fun | 0 => [p] | 1 => [μ], fun _ => [(2.3 : ℝ)],
        [massGraphSentence p μ, u.toSentence]⟩⟩
    let R_act : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨frameR, ⟨fun | 0 => [f.1 0 p] | 1 => [f.1 1 μ], fun _ => [(4.6 : ℝ)],
        [(massGraphSentence p μ).map f.1, (u.active f.1 2).toSentence]⟩⟩
    let R_pas : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨leibnizReport (fun j ↦ (f.1 j).symm) R_act.frame,
        leibnizReport (fun j ↦ (f.1 j).symm) R_act.proper⟩
    (u.active f.1 2).val = (4.6 : ℝ) ∧ (u.passive f.1 2).val = (4.6 : ℝ) ∧
    (u.active f.1 2).obj = f.1 1 μ ∧ (u.active f.1 2).unit = μ₁ ∧
    (u.passive f.1 2).obj = μ ∧ (u.passive f.1 2).unit = (f.1 1).symm μ₁ ∧
    R_pas.frame.objects 1 = [(f.1 1).symm μ₁] ∧
    R_pas.proper.sentences = [massGraphSentence p μ, (u.passive f.1 2).toSentence] ∧
    (R.toReport.SatisfiedBy (massStructure m) ↔ R_act.toReport.SatisfiedBy (massStructure m)) ∧
    (R.toReport.SatisfiedBy (massStructure m) ↔ R_pas.toReport.SatisfiedBy (massStructure m)) := by
  intro two f u frameR R R_act R_pas
  have hsmul : ∀ (r : ℝ) (w v : ℳ),
      EchelonScheme.ofProd (EchelonScheme.ofAux r,
        EchelonScheme.ofProd (EchelonScheme.ofPrin w, EchelonScheme.ofPrin v)) ∈
          massSmulProj.select (massStructure m) ↔ w = r • v := fun _ _ _ ↦ Iff.rfl
  have hfunit : f.1 1 μ₁ = (2 : ℝ) • μ₁ := rfl
  have hgraph : (massGraphSentence p μ).Holds (massStructure m) ↔
      ((massGraphSentence p μ).map f.1).Holds (massStructure m) := by
    have hmap := EchelonSentence.holds_map f.1 (massGraphSentence p μ) (massStructure m)
    rw [f.2] at hmap; exact hmap.symm
  have hact_iff : R.toReport.SatisfiedBy (massStructure m) ↔
      R_act.toReport.SatisfiedBy (massStructure m) := by
    rw [FramedReport.satisfiedBy_toReport, FramedReport.satisfiedBy_toReport]
    refine and_congr Iff.rfl ?_
    simp only [ObservationalReport.satisfiedBy_def, R, R_act, List.mem_cons,
      forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact and_congr hgraph (UnitRatioSentence.active_holds_iff (massStructure m) f 2 u hsmul hfunit)
  have hpas_iff : R.toReport.SatisfiedBy (massStructure m) ↔
      R_pas.toReport.SatisfiedBy (massStructure m) := by
    refine hact_iff.trans ?_
    have heq : R_pas.toReport = leibnizReport (fun j ↦ (f.1 j).symm) R_act.toReport := by
      simp [R_pas, FramedReport.toReport, ObservationalReport.conj, leibnizReport]
    rw [heq]
    have hleib := satisfiedBy_leibnizReport_map (fun j ↦ (f.1 j).symm) R_act.toReport
      (massStructure m)
    rw [show massScheme.map (fun j ↦ (f.1 j).symm) (massStructure m) = massStructure m from f⁻¹.2]
      at hleib
    exact hleib.symm
  have hsent_pas : R_pas.proper.sentences = [massGraphSentence p μ, (u.passive f.1 2).toSentence] :=
    by
    simp only [R_pas, R_act, leibnizReport, List.map_cons, List.map_nil,
      ← EchelonSentence.map_trans, ← UnitRatioSentence.toSentence_passive_eq_leibniz_active]
    congr 1; simp [Equiv.self_trans_symm]
  exact ⟨by norm_num [UnitRatioSentence.active, u], by norm_num [UnitRatioSentence.passive, u],
    rfl, rfl, rfl, rfl, rfl, hsent_pas, hact_iff, hpas_iff⟩

/-- Mass-assignment relation `⊆ B 0 × B 1` encoded in the first component of `σ`. -/
@[expose] def massGraphSet {B : Fin 2 → Type v} (σ : massScheme.eval ohmAux B) : Set (B 0 × B 1) :=
  {p | EchelonScheme.ofProd (EchelonScheme.ofPrin p.1, EchelonScheme.ofPrin p.2) ∈
    massGraphProj.select σ}

/-- External scalar-multiplication relation `⊆ ℝ × B 1 × B 1` encoded in the second component of
`σ`. -/
@[expose] def massSmulSet {B : Fin 2 → Type v} (σ : massScheme.eval ohmAux B) :
    Set (ℝ × B 1 × B 1) :=
  {q | EchelonScheme.ofProd (EchelonScheme.ofAux q.1,
    EchelonScheme.ofProd (EchelonScheme.ofPrin q.2.1, EchelonScheme.ofPrin q.2.2)) ∈
    massSmulProj.select σ}

@[simp] theorem mem_massGraphSet_map {B B' : Fin 2 → Type v} (f : ∀ j : Fin 2, B j ≃ B' j)
    (σ : massScheme.eval ohmAux B) (p : B' 0) (μ : B' 1) :
    (p, μ) ∈ massGraphSet (massScheme.map f σ) ↔ ((f 0).symm p, (f 1).symm μ) ∈ massGraphSet σ :=
  (EchelonScheme.mem_toSet_map (.prod (.prin 0) (.prin 1)) f (EchelonScheme.toProd σ).1
    (EchelonScheme.ofProd (EchelonScheme.ofPrin p, EchelonScheme.ofPrin μ))).trans Iff.rfl

@[simp] theorem mem_massSmulSet_map {B B' : Fin 2 → Type v} (f : ∀ j : Fin 2, B j ≃ B' j)
    (σ : massScheme.eval ohmAux B) (r : ℝ) (w u : B' 1) :
    (r, w, u) ∈ massSmulSet (massScheme.map f σ) ↔
      (r, (f 1).symm w, (f 1).symm u) ∈ massSmulSet σ :=
  (EchelonScheme.mem_toSet_map (.prod (.aux 0) (.prod (.prin 1) (.prin 1))) f
    (EchelonScheme.toProd σ).2 (EchelonScheme.ofProd (EchelonScheme.ofAux r,
      EchelonScheme.ofProd (EchelonScheme.ofPrin w, EchelonScheme.ofPrin u)))).trans Iff.rfl

/-- Axiom predicate `α_M(ℝ, B, σ)` of the mass-measurement species: `massGraphSet σ` is the graph
of a bijection `B 0 ≃ B 1`, and `B 1` carries a real vector space structure whose scalar
multiplication matches `massSmulSet σ`. -/
def IsMassStructure (B : Fin 2 → Type v) (σ : massScheme.eval ohmAux B) : Prop :=
  (∃ m : B 0 ≃ B 1, massGraphSet σ = {p | m p.1 = p.2}) ∧
  ∃ (hAdd : AddCommGroup (B 1)) (hMod : @Module ℝ (B 1) _ hAdd.toAddCommMonoid),
    let _ := hAdd; let _ := hMod; massSmulSet σ = {q | q.2.1 = q.1 • q.2.2}

theorem isMassStructure_def (B : Fin 2 → Type v) (σ : massScheme.eval ohmAux B) :
    IsMassStructure B σ ↔ (∃ m : B 0 ≃ B 1, massGraphSet σ = {p | m p.1 = p.2}) ∧
      ∃ (hAdd : AddCommGroup (B 1)) (hMod : @Module ℝ (B 1) _ hAdd.toAddCommMonoid),
        let _ := hAdd; let _ := hMod; massSmulSet σ = {q | q.2.1 = q.1 • q.2.2} :=
  Iff.rfl

private lemma transport_smul_eq {α β : Type v} [AddCommGroup β] [Module ℝ β] (e : α ≃ β) :
    ∃ (hAdd : AddCommGroup α) (hMod : @Module ℝ α _ hAdd.toAddCommMonoid),
      let _ := hAdd; let _ := hMod; ∀ (r : ℝ) (x : α), r • x = e.symm (r • e x) := by
  let iA := e.addCommGroup
  let eA : α ≃+ β := ⟨e, fun _ _ ↦ by change e (e.symm _) = _; simp⟩
  let iM := eA.module ℝ
  let eL := eA.linearEquiv ℝ
  refine ⟨iA, iM, fun r x ↦ ?_⟩
  exact eL.injective (by rw [map_smul]; exact (e.apply_symm_apply _).symm)

private theorem isMassStructure_transport_fwd {B B' : Fin 2 → Type v}
    (f : ∀ j : Fin 2, B j ≃ B' j) {σ : massScheme.eval ohmAux B} (h : IsMassStructure B σ) :
    IsMassStructure B' (massScheme.map f σ) := by
  rcases h with ⟨⟨m, hm⟩, hAdd, hMod, hsmul⟩
  let _ := hAdd; let _ := hMod
  refine ⟨⟨(f 0).symm.trans (m.trans (f 1)), Set.ext fun ⟨p', μ'⟩ ↦ ?_⟩, ?_⟩
  · rw [mem_massGraphSet_map, hm]; simp only [Set.mem_ofPred_eq, Equiv.trans_apply]
    exact (f 1).eq_symm_apply
  · obtain ⟨hAdd', hMod', htr⟩ := transport_smul_eq (f 1).symm
    refine ⟨hAdd', hMod', Set.ext fun ⟨r, w', u'⟩ ↦ ?_⟩
    let _ := hAdd'; let _ := hMod'
    rw [mem_massSmulSet_map, hsmul]; simp only [Set.mem_ofPred_eq]
    change (f 1).symm w' = r • (f 1).symm u' ↔ w' = r • u'
    rw [htr r u', Equiv.symm_symm, (f 1).symm_apply_eq]

/-- Transportability of `IsMassStructure` under arbitrary principal-base bijections. -/
theorem isMassStructure_transportable {B B' : Fin 2 → Type v} (f : ∀ j : Fin 2, B j ≃ B' j)
    (σ : massScheme.eval ohmAux B) :
    IsMassStructure B σ ↔ IsMassStructure B' (massScheme.map f σ) :=
  transport_iff_of_fwd massScheme IsMassStructure isMassStructure_transport_fwd f σ

/-- Species of structure `Σ_M = ⟨ℝ, ⟨𝒫, ℳ⟩, τ_M, σ_M, α_M⟩` for mass measurement. -/
@[expose] def massSpecies : SpeciesOfStructure.{0, v} 1 2 where
  A := ohmAux; scheme := massScheme
  axiomSet := fun B ↦ {σ | IsMassStructure B σ}; transportable := isMassStructure_transportable

/-- Every bijective mass assignment `m : Particles ≃ ℳ` into a real vector space `ℳ` induces a
structure `massStructure m` satisfying `IsMassStructure`. -/
theorem isMassStructure_massStructure {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles ≃ ℳ) : IsMassStructure (massPrincipal Particles ℳ) (massStructure m) :=
  ⟨⟨m, rfl⟩, inferInstance, inferInstance, rfl⟩

/-- Fixed-model confirmation of `R` by `(massPrincipal Particles ℳ, massStructure m)` in
`massSpecies` reduces to `R.SatisfiedBy (massStructure m)`. -/
theorem modelConfirms_massSpecies_iff {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles ≃ ℳ) (R : ObservationalReport ohmAux (massPrincipal Particles ℳ) massScheme) :
    ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R ↔
      R.SatisfiedBy (massStructure m) :=
  and_iff_right (isMassStructure_massStructure m)

/-- Fixed-model Leibniz confirmation invariance for `massSpecies` under `massDilationAut m c`. -/
theorem massDilationAut_leibniz_modelConfirms_iff {Particles ℳ : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] (m : Particles ≃ ℳ) (c : PosReal)
    (R : ObservationalReport ohmAux (massPrincipal Particles ℳ) massScheme) :
    ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m)
        (leibnizReport (massDilationAut m c).1 R) := by
  have hmap := satisfiedBy_leibnizReport_map (massDilationAut m c).1 R (massStructure m)
  rw [(massDilationAut m c).2] at hmap
  exact and_congr_right fun _ ↦ hmap.symm

/-- Leibniz consistency invariance for `massSpecies` under arbitrary principal-base bijections. -/
theorem massDilationAut_leibniz_consistent_iff {Particles ℳ : Type v}
    {B' : Fin 2 → Type v} (f : ∀ j : Fin 2, massPrincipal Particles ℳ j ≃ B' j)
    (R : ObservationalReport ohmAux (massPrincipal Particles ℳ) massScheme) :
    IsConsistentWith massSpecies (massPrincipal Particles ℳ) R ↔
      IsConsistentWith massSpecies B' (leibnizReport f R) :=
  leibniz_consistent_iff massSpecies f R

/-- Fixed-model active confirmation invariance for `massSpecies` under `massDilationAut m c`. -/
theorem massDilationAut_active_modelConfirms_iff {Particles ℳ : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] (m : Particles ≃ ℳ) (c : PosReal)
    (R : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme) :
    ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m)
        (activeReport (massDilationAut m c).1 R).toReport :=
  active_modelConfirms_iff massSpecies (massPrincipal Particles ℳ) (massStructure m)
    (massDilationAut m c) R

/-- Fixed-model passive confirmation invariance for `massSpecies` under `massDilationAut m c`. -/
theorem massDilationAut_passive_modelConfirms_iff {Particles ℳ : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] (m : Particles ≃ ℳ) (c : PosReal)
    (R : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme) :
    ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m)
        (passiveReport (massDilationAut m c).1 R).toReport :=
  passive_modelConfirms_iff massSpecies (massPrincipal Particles ℳ) (massStructure m)
    (massDilationAut m c) R

/-- Framed unit-ratio report asserting that particle `p` has mass `μ = r • μ₁` relative to the
frame mass unit `μ₁`. -/
@[expose] def massUnitFramedReport {Particles ℳ : Type v} (p : Particles) (r : ℝ) (μ μ₁ : ℳ) :
    FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
  ⟨⟨fun | 0 => [] | 1 => [μ₁], fun _ => [], []⟩,
    ⟨fun | 0 => [p] | 1 => [μ], fun _ => [r], [massGraphSentence p μ,
      (⟨1, massSmulProj, r, μ, μ₁⟩ :
        UnitRatioSentence (massPrincipal Particles ℳ) massScheme).toSentence]⟩⟩

private lemma isConsistentWith_massUnitReport_of_ne {Particles ℳ : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] (m : Particles ≃ ℳ) (p : Particles)
    {r : ℝ} (hr1 : r ≠ 1) (μ μ₁ : ℳ) :
    IsConsistentWith massSpecies (massPrincipal Particles ℳ)
      (massUnitFramedReport p r μ μ₁).toReport := by
  classical
  have hex : ∃ (φ : ℳ ≃ ℳ) (x : ℳ), φ x = μ₁ ∧ φ (r • x) = μ := by
    by_cases hμ : μ = μ₁
    · subst hμ; exact ⟨Equiv.addRight μ, 0, zero_add μ, by simp [smul_zero]⟩
    · have : Nontrivial ℳ := ⟨⟨μ, μ₁, hμ⟩⟩; obtain ⟨x, hx0⟩ := exists_ne (0 : ℳ)
      have hrx : r • x ≠ x := fun h ↦ by
        rcases smul_eq_zero.mp (by rw [sub_smul, one_smul, h, sub_self] : (r - 1) • x = 0) with
          hr | hx
        · exact hr1 (sub_eq_zero.mp hr)
        · exact hx0 hx
      refine ⟨(Equiv.swap x μ₁).trans (Equiv.swap (Equiv.swap x μ₁ (r • x)) μ), x, ?_,
        Equiv.swap_apply_left _ _⟩
      dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hrx.symm ((Equiv.swap x μ₁).injective (by simpa using h))) (Ne.symm hμ)
  obtain ⟨φ, x, hφx, hφrx⟩ := hex
  obtain ⟨hAdd', hMod', htr⟩ := transport_smul_eq φ.symm
  refine ⟨@massStructure Particles ℳ hAdd' hMod' (m.trans (Equiv.swap (m p) μ)),
    @isMassStructure_massStructure Particles ℳ hAdd' hMod' _, ?_⟩
  change (massUnitFramedReport p r μ μ₁).toReport.SatisfiedBy
    (@massStructure Particles ℳ hAdd' hMod' (m.trans (Equiv.swap (m p) μ)))
  rw [FramedReport.satisfiedBy_toReport]
  refine ⟨fun s hs ↦ by simp [massUnitFramedReport] at hs, ?_⟩
  simp only [ObservationalReport.satisfiedBy_def, massUnitFramedReport, List.mem_cons,
    forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨Equiv.swap_apply_left (m p) μ, ?_⟩
  change μ = @HSMul.hSMul ℝ ℳ ℳ (@instHSMul ℝ ℳ hMod'.toSMul) r μ₁
  rw [htr r μ₁, Equiv.symm_symm, φ.symm_apply_eq.mpr hφx.symm, hφrx]

/-- Section 6 `massSpecies` confirmation and consistency bridge for `mass_doubling_example` and
`massDilationAut`: connects the framed mass-doubling report `R`, its Leibniz transform `R^f`, its
active transform `R_act`, and its passive transform `R_pas` to `ModelConfirms massSpecies` and
`IsConsistentWith massSpecies`. -/
theorem mass_doubling_species_bridge {Particles ℳ : Type v} [AddCommGroup ℳ] [Module ℝ ℳ]
    (m : Particles ≃ ℳ) (p : Particles) (μ μ₁ : ℳ) :
    let two : PosReal := ⟨2, two_pos⟩; let f := massDilationAut m two
    let R := massUnitFramedReport p (2.3 : ℝ) μ μ₁
    let R_act : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨R.frame, ⟨fun | 0 => [f.1 0 p] | 1 => [f.1 1 μ], fun _ => [(4.6 : ℝ)],
        [(massGraphSentence p μ).map f.1, ((⟨1, massSmulProj, (2.3 : ℝ), μ, μ₁⟩ :
          UnitRatioSentence (massPrincipal Particles ℳ) massScheme).active f.1 2).toSentence]⟩⟩
    let R_pas : FramedReport ohmAux (massPrincipal Particles ℳ) massScheme :=
      ⟨leibnizReport (fun j ↦ (f.1 j).symm) R_act.frame,
        leibnizReport (fun j ↦ (f.1 j).symm) R_act.proper⟩
    (ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      (m p = μ ∧ μ = (2.3 : ℝ) • μ₁)) ∧
    (ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m)
        (leibnizReport f.1 R.toReport)) ∧
    (ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R_act.toReport) ∧
    (ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R_pas.toReport) ∧
    IsConsistentWith massSpecies (massPrincipal Particles ℳ) R.toReport ∧
    IsConsistentWith massSpecies (massPrincipal Particles ℳ) (leibnizReport f.1 R.toReport) ∧
    IsConsistentWith massSpecies (massPrincipal Particles ℳ) R_act.toReport ∧
    IsConsistentWith massSpecies (massPrincipal Particles ℳ) R_pas.toReport := by
  intro two f R R_act R_pas
  have hex := mass_doubling_example m p μ μ₁
  have hconfR : ModelConfirms massSpecies (massPrincipal Particles ℳ) (massStructure m) R.toReport ↔
      (m p = μ ∧ μ = (2.3 : ℝ) • μ₁) := by
    rw [modelConfirms_massSpecies_iff, FramedReport.satisfiedBy_toReport]
    simp only [ObservationalReport.satisfiedBy_def, massUnitFramedReport, R, List.mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, forall_eq_or_imp, and_true, true_and]; rfl
  have hconsR := isConsistentWith_massUnitReport_of_ne m p (r := (2.3 : ℝ)) (by norm_num) μ μ₁
  have hconsAct : IsConsistentWith massSpecies (massPrincipal Particles ℳ) R_act.toReport := by
    rw [show R_act = massUnitFramedReport (f.1 0 p) (4.6 : ℝ) (f.1 1 μ) μ₁ by
      simp only [R_act, R, massUnitFramedReport, UnitRatioSentence.active,
        UnitRatioSentence.toSentence, massGraphSentence_map]
      rw [show (2 : ℝ) * (2.3 : ℝ) = (4.6 : ℝ) by norm_num]]
    exact isConsistentWith_massUnitReport_of_ne m (f.1 0 p) (r := (4.6 : ℝ)) (by norm_num)
      (f.1 1 μ) μ₁
  have hconsPas : IsConsistentWith massSpecies (massPrincipal Particles ℳ) R_pas.toReport := by
    rw [show R_pas.toReport = leibnizReport (fun j ↦ (f.1 j).symm) R_act.toReport by
      simp [R_pas, FramedReport.toReport, ObservationalReport.conj, leibnizReport]]
    exact (leibniz_consistent_iff massSpecies (fun j ↦ (f.1 j).symm) R_act.toReport).mp hconsAct
  refine ⟨hconfR, massDilationAut_leibniz_modelConfirms_iff m two R.toReport, ?_, ?_, hconsR,
    (leibniz_consistent_iff massSpecies f.1 R.toReport).mp hconsR, hconsAct, hconsPas⟩ <;>
    simp only [modelConfirms_massSpecies_iff]
  exacts [hex.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2]

/-- Concrete non-vacuous witness for `massSpecies` on `Particles = ℝ`, `ℳ = ℝ`, `m = Equiv.refl ℝ`,
`μ₁ = 1`, `μ = 2.3`, and `p = 2.3` under mass doubling `f = massDilationAut m ⟨2, two_pos⟩`. -/
theorem massSpecies_doubling_nonvacuous_witness :
    let m : ℝ ≃ ℝ := Equiv.refl ℝ; let f := massDilationAut m ⟨2, two_pos⟩
    let R := massUnitFramedReport (2.3 : ℝ) (2.3 : ℝ) (2.3 : ℝ) (1 : ℝ)
    let R_act := massUnitFramedReport (f.1 0 (2.3 : ℝ)) (4.6 : ℝ) (f.1 1 (2.3 : ℝ)) (1 : ℝ)
    let R_pas : FramedReport ohmAux (massPrincipal ℝ ℝ) massScheme :=
      ⟨leibnizReport (fun j ↦ (f.1 j).symm) R_act.frame,
        leibnizReport (fun j ↦ (f.1 j).symm) R_act.proper⟩
    IsMassStructure (massPrincipal ℝ ℝ) (massStructure m) ∧
    f.1 0 (2.3 : ℝ) = (4.6 : ℝ) ∧ f.1 1 (2.3 : ℝ) = (4.6 : ℝ) ∧
    (f.1 1).symm (1 : ℝ) = (0.5 : ℝ) ∧
    ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R.toReport ∧
    ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m)
      (leibnizReport f.1 R.toReport) ∧
    ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R_act.toReport ∧
    ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R_pas.toReport ∧
    IsConsistentWith massSpecies (massPrincipal ℝ ℝ) R.toReport ∧
    IsConsistentWith massSpecies (massPrincipal ℝ ℝ) (leibnizReport f.1 R.toReport) ∧
    IsConsistentWith massSpecies (massPrincipal ℝ ℝ) R_act.toReport ∧
    IsConsistentWith massSpecies (massPrincipal ℝ ℝ) R_pas.toReport := by
  intro m f R R_act R_pas
  have hb := mass_doubling_species_bridge m (2.3 : ℝ) (2.3 : ℝ) (1 : ℝ)
  have hact : R_act =
      ⟨R.frame, ⟨fun | 0 => [f.1 0 (2.3 : ℝ)] | 1 => [f.1 1 (2.3 : ℝ)], fun _ => [(4.6 : ℝ)],
        [(massGraphSentence (2.3 : ℝ) (2.3 : ℝ)).map f.1,
          ((⟨1, massSmulProj, (2.3 : ℝ), (2.3 : ℝ), (1 : ℝ)⟩ :
            UnitRatioSentence (massPrincipal ℝ ℝ) massScheme).active f.1 2).toSentence]⟩⟩ := by
    simp only [R_act, R, massUnitFramedReport, UnitRatioSentence.active,
      UnitRatioSentence.toSentence, massGraphSentence_map]
    rw [show (2 : ℝ) * (2.3 : ℝ) = (4.6 : ℝ) by norm_num]
  have hc : ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R.toReport :=
    hb.1.mpr ⟨rfl, by norm_num⟩
  have hact_conf :
      ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R_act.toReport := by
    rw [hact]; exact hb.2.2.1.mp hc
  have hpas_conf :
      ModelConfirms massSpecies (massPrincipal ℝ ℝ) (massStructure m) R_pas.toReport := by
    simp only [R_pas, hact]; exact hb.2.2.2.1.mp hc
  have hact_cons : IsConsistentWith massSpecies (massPrincipal ℝ ℝ) R_act.toReport := by
    rw [hact]; exact hb.2.2.2.2.2.2.1
  have hpas_cons : IsConsistentWith massSpecies (massPrincipal ℝ ℝ) R_pas.toReport := by
    simp only [R_pas, hact]; exact hb.2.2.2.2.2.2.2
  exact ⟨isMassStructure_massStructure m,
    by change (2 : ℝ) * (2.3 : ℝ) = (4.6 : ℝ); norm_num,
    by change (2 : ℝ) * (2.3 : ℝ) = (4.6 : ℝ); norm_num,
    by change (2 : ℝ)⁻¹ * (1 : ℝ) = (0.5 : ℝ); norm_num,
    hc, hb.2.1.mp hc, hact_conf, hpas_conf,
    hb.2.2.2.2.1, hb.2.2.2.2.2.1, hact_cons, hpas_cons⟩

end MassMeasurementExample

/-! ### Exclusive mass scaling `(1, 1, μ)` and escape velocity in `TN` -/

section ExclusiveMassScaling

variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]

/-- Dimensional exponent vector `(1, -1, 0)` of scalar speed (`ℒ¹ 𝒯⁻¹`). -/
abbrev velDim : Fin 3 → ℤ := ![(1 : ℤ), -1, 0]

/-- Dimensional exponent vector `(2, -2, 0)` of squared speed (`ℒ² 𝒯⁻²`). -/
abbrev velSqDim : Fin 3 → ℤ := ![(2 : ℤ), -2, 0]

/-- Squared escape velocity `v_esc² = 2 Γ M / R` in `derivedRange (mechRanges ℒ 𝒯 ℳ) velSqDim`,
canonically independent of the choice of units `(uℒ, u𝒯, uℳ)`. -/
noncomputable def escapeVelocitySq (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (M_body : ℳ) (R : ℒ) : derivedRange (mechRanges ℒ 𝒯 ℳ) velSqDim :=
  let huℒ := hPℒ.nonempty.some_mem
  let hu𝒯 := hP𝒯.nonempty.some_mem
  let huℳ := hPℳ.nonempty.some_mem
  (2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ M_body /
      rayRatio hPℒ huℒ R) •
    mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ velSqDim

/-- Escape velocity `v_esc = √(2 Γ M / R)` in `derivedRange (mechRanges ℒ 𝒯 ℳ) velDim`,
canonically independent of the choice of units `(uℒ, u𝒯, uℳ)`. -/
noncomputable def escapeVelocity (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (M_body : ℳ) (R : ℒ) : derivedRange (mechRanges ℒ 𝒯 ℳ) velDim :=
  let huℒ := hPℒ.nonempty.some_mem
  let hu𝒯 := hP𝒯.nonempty.some_mem
  let huℳ := hPℳ.nonempty.some_mem
  Real.sqrt (2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ M_body /
      rayRatio hPℒ huℒ R) •
    mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ velDim

/-- Unit-independence of `escapeVelocitySq`: for any positive units `(uℒ, u𝒯, uℳ)`,
`escapeVelocitySq = (2 Γ_num M_num / R_num) • (uℒ² u𝒯⁻²)`. -/
theorem escapeVelocitySq_eq_units (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (M_body : ℳ) (R : ℒ) :
    escapeVelocitySq hPℒ hP𝒯 hPℳ Γ M_body R =
      (2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ M_body /
          rayRatio hPℒ huℒ R) •
        mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ velSqDim := by
  dsimp only [escapeVelocitySq]
  set uℒ₀ := hPℒ.nonempty.some; set u𝒯₀ := hP𝒯.nonempty.some; set uℳ₀ := hPℳ.nonempty.some
  have huℒ₀ := hPℒ.nonempty.some_mem; have hu𝒯₀ := hP𝒯.nonempty.some_mem
  have huℳ₀ := hPℳ.nonempty.some_mem
  have hcℒ := (rayRatio_pos hPℒ huℒ huℒ₀).ne'
  have hc𝒯 := (rayRatio_pos hP𝒯 hu𝒯 hu𝒯₀).ne'
  have hcℳ := (rayRatio_pos hPℳ huℳ huℳ₀).ne'
  rw [mechRayRatio_change_units hPℒ hP𝒯 hPℳ huℒ₀ huℒ hu𝒯₀ hu𝒯 huℳ₀ huℳ Γ,
    rayRatio_change_base hPℳ huℳ₀ huℳ M_body,
    rayRatio_change_base hPℒ huℒ₀ huℒ R,
    mechUnitMonomial_change_units hPℒ hP𝒯 hPℳ huℒ₀ huℒ hu𝒯₀ hu𝒯 huℳ₀ huℳ velSqDim, smul_smul]
  rw [show gammaDim 0 = 3 from rfl, show gammaDim 1 = -2 from rfl, show gammaDim 2 = -1 from rfl,
    show velSqDim 0 = 2 from rfl, show velSqDim 1 = -2 from rfl, show velSqDim 2 = 0 from rfl]
  simp only [zpow_zero, mul_one, zpow_neg, zpow_one, zpow_two]
  congr 1
  field_simp [hcℒ, hc𝒯, hcℳ]

/-- Unit-independence of `escapeVelocity`: for any positive units `(uℒ, u𝒯, uℳ)`,
`escapeVelocity = √(2 Γ_num M_num / R_num) • (uℒ u𝒯⁻¹)`. -/
theorem escapeVelocity_eq_units (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (M_body : ℳ) (R : ℒ) :
    escapeVelocity hPℒ hP𝒯 hPℳ Γ M_body R =
      Real.sqrt (2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ M_body /
          rayRatio hPℒ huℒ R) •
        mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ velDim := by
  dsimp only [escapeVelocity]
  set uℒ₀ := hPℒ.nonempty.some; set u𝒯₀ := hP𝒯.nonempty.some; set uℳ₀ := hPℳ.nonempty.some
  have huℒ₀ := hPℒ.nonempty.some_mem; have hu𝒯₀ := hP𝒯.nonempty.some_mem
  have huℳ₀ := hPℳ.nonempty.some_mem
  have hcℒ := rayRatio_pos hPℒ huℒ huℒ₀
  have hc𝒯 := rayRatio_pos hP𝒯 hu𝒯 hu𝒯₀
  have hcℳ := rayRatio_pos hPℳ huℳ huℳ₀
  rw [mechRayRatio_change_units hPℒ hP𝒯 hPℳ huℒ₀ huℒ hu𝒯₀ hu𝒯 huℳ₀ huℳ Γ,
    rayRatio_change_base hPℳ huℳ₀ huℳ M_body,
    rayRatio_change_base hPℒ huℒ₀ huℒ R,
    mechUnitMonomial_change_units hPℒ hP𝒯 hPℳ huℒ₀ huℒ hu𝒯₀ hu𝒯 huℳ₀ huℳ velDim, smul_smul]
  rw [show gammaDim 0 = 3 from rfl, show gammaDim 1 = -2 from rfl, show gammaDim 2 = -1 from rfl,
    show velDim 0 = 1 from rfl, show velDim 1 = -1 from rfl, show velDim 2 = 0 from rfl]
  simp only [zpow_zero, mul_one, zpow_neg, zpow_one, zpow_two]
  have h1 := hcℒ.ne'; have h2 := hc𝒯.ne'; have h3 := hcℳ.ne'
  have hfactor :
      2 * (mechRayRatio hPℒ hP𝒯 hPℳ huℒ₀ hu𝒯₀ huℳ₀ Γ /
          (rayRatio hPℒ huℒ₀ uℒ ^ (3 : ℤ) * (rayRatio hP𝒯 hu𝒯₀ u𝒯 * rayRatio hP𝒯 hu𝒯₀ u𝒯)⁻¹ *
            (rayRatio hPℳ huℳ₀ uℳ)⁻¹)) *
        (rayRatio hPℳ huℳ₀ M_body / rayRatio hPℳ huℳ₀ uℳ) /
        (rayRatio hPℒ huℒ₀ R / rayRatio hPℒ huℒ₀ uℒ) =
      (rayRatio hP𝒯 hu𝒯₀ u𝒯 / rayRatio hPℒ huℒ₀ uℒ) ^ 2 *
        (2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ₀ hu𝒯₀ huℳ₀ Γ * rayRatio hPℳ huℳ₀ M_body /
          rayRatio hPℒ huℒ₀ R) := by
    field_simp [h1, h2, h3]
  rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hc𝒯 hcℒ).le]
  field_simp [h1, h2]

/-- Escape velocity is positive (and hence nonzero) whenever `Γ`, `M_body`, and `R` lie in their
respective positive rays. -/
theorem escapeVelocity_mem_derivedPos (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) {M_body : ℳ} (hM : M_body ∈ Pℳ)
    {R : ℒ} (hR : R ∈ Pℒ) :
    escapeVelocity hPℒ hP𝒯 hPℳ Γ M_body R ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) velDim := by
  dsimp only [escapeVelocity]
  have huℒ := hPℒ.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  have hnum : 0 < 2 * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ * rayRatio hPℳ huℳ M_body /
      rayRatio hPℒ huℒ R := by
    have h1 := rayRatio_pos (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ)
      gammaDim) hΓ (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ gammaDim)
    have h2 := rayRatio_pos hPℳ hM huℳ
    have h3 := rayRatio_pos hPℒ hR huℒ
    positivity
  exact (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) velDim).smul_mem
    (Real.sqrt_pos.mpr hnum) (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ velDim)

private lemma dilateMass_val (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ}) (mu : PosReal)
    (p : Particles) : (dilateMass hPℳ mass mu p).1 = mu.1 • (mass p).1 := by
  let hPℒ := EV.posRay_𝒱
  obtain ⟨uℒ, huℒ⟩ := hPℒ.nonempty; obtain ⟨u𝒯, hu𝒯⟩ := hP𝒯.nonempty
  obtain ⟨uℳ, huℳ⟩ := hPℳ.nonempty
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ EV.finrank_V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let x : Fin 2 → PUnit.{1} → V := fun j _ ↦ if j = 0 then (0 : V) else v₀
  have h10 : x 1 PUnit.unit ≠ x 0 PUnit.unit := by simp [x, hv₀]
  have hsum := gravSum_dilateMetric EV hP𝒯 hPℳ mass (1 : PosReal) mu (fun _ ↦ p) x PUnit.unit 0
  rw [gravSum_eq_sum_units (dilateSpaceMetric EV 1) hP𝒯 hPℳ (dilateMass hPℳ mass mu)
      huℒ hu𝒯 huℳ,
    gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    Finset.sum_singleton, Finset.sum_singleton, TensorProduct.smul_tmul'] at hsum
  simp only [Positive.val_one, one_zpow, one_mul, h10, ↓reduceIte,
    dimNorm_dilateEuclideanSpace, one_smul] at hsum
  have hdiff : x 1 PUnit.unit -ᵥ x 0 PUnit.unit = v₀ := by simp [x]
  rw [hdiff] at hsum
  have hunit : mechUnitMonomial (dilateSpaceMetric EV 1).posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ
      gravSumDim = mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ gravSumDim := rfl
  rw [hunit, smul_smul] at hsum
  let hu_ne := derivedMonomial_ne_zero (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple uℒ u𝒯 uℳ)
    (mechTriple_ne_zero (hPℒ.ne_zero_of_mem huℒ) (hP𝒯.ne_zero_of_mem hu𝒯)
      (hPℳ.ne_zero_of_mem huℳ)) gravSumDim
  let eqv := rTensorUnitEquiv V (finrank_derivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ)
    gravSumDim) hu_ne
  have hvec : (rayRatio hPℳ huℳ (dilateMass hPℳ mass mu p).1 *
        (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ)) • v₀ =
      (mu.1 * (rayRatio hPℳ huℳ (mass p).1 *
        (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ))) • v₀ := by
    apply eqv.injective
    rw [rTensorUnitEquiv_apply V (finrank_derivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ)
        gravSumDim) hu_ne,
      rTensorUnitEquiv_apply V (finrank_derivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ)
        gravSumDim) hu_ne]
    exact hsum
  have hvec_c := smul_left_injective ℝ hv₀ hvec
  have hr3 : (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ) ≠ 0 :=
    zpow_ne_zero (-3) (rayRatio_pos hPℒ (EV.dimNorm_mem_pos hv₀) huℒ).ne'
  have hratio : rayRatio hPℳ huℳ (dilateMass hPℳ mass mu p).1 =
      mu.1 * rayRatio hPℳ huℳ (mass p).1 := by
    have hm : rayRatio hPℳ huℳ (dilateMass hPℳ mass mu p).1 *
          (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ) =
        (mu.1 * rayRatio hPℳ huℳ (mass p).1) *
          (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ) := by
      simp [mul_assoc]
    exact mul_right_cancel₀ hr3 hm
  rw [← rayRatio_smul_right hPℳ huℳ (dilateMass hPℳ mass mu p).1, hratio, mul_smul,
    rayRatio_smul_right]

private lemma dilateGamma_pure_mass_eq_inv_smul
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (mu : PosReal)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    dilateGamma (1 : PosReal) (1 : PosReal) mu Γ = mu.1⁻¹ • Γ := by
  let hPℒ := M.spaceMetric.posRay_𝒱; let hP𝒯 := M.timeMetric.posRay_𝒱
  let hPℳ := M.posRay_ℳ; let EV := M.spaceMetric
  obtain ⟨uℒ, huℒ⟩ := hPℒ.nonempty; obtain ⟨u𝒯, hu𝒯⟩ := hP𝒯.nonempty
  obtain ⟨uℳ, huℳ⟩ := hPℳ.nonempty; obtain ⟨p, _⟩ := M.mass_bijective.2 ⟨uℳ, huℳ⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ EV.finrank_V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let a₀ : A := Classical.arbitrary A; let t₀ : mathsfT := Classical.arbitrary mathsfT
  let P : Fin 2 → Particles := fun _ ↦ p
  let x : Fin 2 → mathsfT → A := fun j _ ↦ if j = 0 then a₀ else v₀ +ᵥ a₀
  have hcoll : ∀ j : Fin 2, j ≠ 0 → x j t₀ ≠ x 0 t₀ := fun j hj h ↦ by
    have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
    subst hj1
    have hs : x 1 t₀ -ᵥ x 0 t₀ = 0 := vsub_eq_zero_iff_eq.mpr h
    exact hv₀ (by simpa [x] using hs)
  have hacc := gravAcc_dilateIso EV hP𝒯 hPℳ M.mass 1 1 mu Γ P x t₀ 0
  have hPγ := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) gammaDim
  have huγ := mechUnitMonomial_mem hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ gammaDim
  conv_lhs at hacc => rw [(rayRatio_smul_right hPγ huγ (dilateGamma 1 1 mu Γ)).symm]
  conv_rhs at hacc => rw [(rayRatio_smul_right hPγ huγ Γ).symm]
  rw [gravAcc_eq_with_units (dilateSpaceMetric EV 1) hP𝒯 hPℳ (dilateMass hPℳ M.mass mu)
      huℒ hu𝒯 huℳ _ P x t₀ 0 hcoll,
    gravAcc_eq_with_units EV hP𝒯 hPℳ M.mass huℒ hu𝒯 huℳ _ P x t₀ 0 hcoll,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    Finset.sum_singleton, Finset.sum_singleton] at hacc
  simp only [Positive.val_one, one_zpow, one_smul, P,
    dimNorm_dilateEuclideanSpace] at hacc
  have hdiff : x 1 t₀ -ᵥ x 0 t₀ = v₀ := by simp [x]
  rw [hdiff, dilateMass_val EV hP𝒯 hPℳ M.mass mu p, rayRatio_smul_left, smul_smul, smul_smul]
    at hacc
  let eqv := rTensorUnitEquiv V (finrank_intTensorPow hP𝒯.finrank_eq_one (-2))
    (zpowQuantity_ne_zero hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu𝒯) (-2))
  have hvec : (mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ (dilateGamma 1 1 mu Γ) *
        (mu.1 * rayRatio hPℳ huℳ (M.mass p).1 *
          (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ))) • v₀ =
      (mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ *
        (rayRatio hPℳ huℳ (M.mass p).1 *
          (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ))) • v₀ := by
    apply eqv.injective
    rw [rTensorUnitEquiv_apply V (finrank_intTensorPow hP𝒯.finrank_eq_one (-2))
        (zpowQuantity_ne_zero hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu𝒯) (-2)),
      rTensorUnitEquiv_apply V (finrank_intTensorPow hP𝒯.finrank_eq_one (-2))
        (zpowQuantity_ne_zero hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu𝒯) (-2))]
    exact hacc
  have hvec_c := smul_left_injective ℝ hv₀ hvec
  have hm_ne : rayRatio hPℳ huℳ (M.mass p).1 *
      (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ) ≠ 0 :=
    mul_ne_zero (rayRatio_pos hPℳ (M.mass p).2 huℳ).ne'
      (zpow_ne_zero (-3) (rayRatio_pos hPℒ (EV.dimNorm_mem_pos hv₀) huℒ).ne')
  have hratio : mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ (dilateGamma 1 1 mu Γ) =
      mu.1⁻¹ * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ := by
    have hmul : (mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ (dilateGamma 1 1 mu Γ) * mu.1) *
          (rayRatio hPℳ huℳ (M.mass p).1 * (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ)) =
        mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ *
          (rayRatio hPℳ huℳ (M.mass p).1 * (rayRatio hPℒ huℒ (EV.dimNorm v₀)) ^ (-3 : ℤ)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hvec_c
    have h1 := mul_right_cancel₀ hm_ne hmul
    exact (eq_inv_mul_iff_mul_eq₀ mu.2.ne').mpr (by linarith)
  rw [← rayRatio_smul_right hPγ huγ (dilateGamma 1 1 mu Γ),
    show rayRatio hPγ huγ (dilateGamma 1 1 mu Γ) =
      mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ (dilateGamma 1 1 mu Γ) from rfl,
    hratio, mul_smul, rayRatio_smul_right]

/-- **Leibniz interpretation of exclusive mass scaling `(1, 1, μ)` in `TN`**:
under the dilation isomorphism `dilateModel M 1 1 mu`, (1) the unique gravitational constant
transforms as `Γ' = dilateGamma 1 1 mu Γ = μ⁻¹ • Γ`, (2) the numerical value of `Γ'` relative to
the dilated mass unit `μ • uℳ` equals that of `Γ` relative to `uℳ`, (3) the numerical mass ratio
of every particle relative to `μ • uℳ` is unchanged, and (4) the escape velocity
`v_esc = √(2 Γ M / R)` is strictly invariant (and positive for `R ∈ Pℒ`). -/
theorem leibniz_massScaling_escapeVelocity_invariant
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (mu : PosReal)
    {Γ Γ' : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    (hax' : ∀ exp, exp ∈ (dilateModel M 1 1 mu).experiments ↔
      SatisfiesGravAxiom (dilateModel M 1 1 mu).spaceMetric (dilateModel M 1 1 mu).timeMetric
        (dilateModel M 1 1 mu).posRay_ℳ (dilateModel M 1 1 mu).mass Γ' exp)
    {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ)
    (p : Particles) {R : ℒ} (hR : R ∈ Pℒ) :
    let hPℒ := M.spaceMetric.posRay_𝒱
    let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ
    let huℳ' : mu.1 • uℳ ∈ Pℳ := hPℳ.smul_mem mu.2 huℳ
    Γ' = dilateGamma 1 1 mu Γ ∧
    Γ' = mu.1⁻¹ • Γ ∧
    mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ' Γ' = mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ ∧
    rayRatio hPℳ huℳ' ((dilateModel M 1 1 mu).mass p).1 = rayRatio hPℳ huℳ (M.mass p).1 ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ' ((dilateModel M 1 1 mu).mass p).1 R =
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) velDim := by
  intro hPℒ hP𝒯 hPℳ huℳ'
  have hΓ_dil : Γ' = dilateGamma 1 1 mu Γ :=
    dilateModel_gravitationalConstant M 1 1 mu hΓ hax hax'
  have hΓ' : Γ' = mu.1⁻¹ • Γ :=
    hΓ_dil.trans (dilateGamma_pure_mass_eq_inv_smul M mu Γ)
  have hGammaNum :
      mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ' Γ' = mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ := by
    rw [hΓ']
    change rayRatio _ _ (mu.1⁻¹ • Γ) = _
    rw [rayRatio_smul_left]
    change mu.1⁻¹ * mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ' Γ = _
    rw [mechRayRatio_change_units hPℒ hP𝒯 hPℳ huℒ huℒ hu𝒯 hu𝒯 huℳ huℳ' Γ]
    rw [show gammaDim 0 = 3 from rfl, show gammaDim 1 = -2 from rfl, show gammaDim 2 = -1 from rfl]
    simp only [rayRatio_self, rayRatio_smul_left, mul_one, one_zpow, one_mul, zpow_neg, zpow_one]
    field_simp [mu.2.ne']
  have hMassNum :
      rayRatio hPℳ huℳ' ((dilateModel M 1 1 mu).mass p).1 = rayRatio hPℳ huℳ (M.mass p).1 := by
    rw [dilateModel_mass, dilateMass_val M.spaceMetric hP𝒯 hPℳ M.mass mu p,
      rayRatio_smul_left, rayRatio_smul_base hPℳ huℳ mu.2]
    field_simp [mu.2.ne']
  refine ⟨hΓ_dil, hΓ', hGammaNum, hMassNum, ?_,
    escapeVelocity_mem_derivedPos hPℒ hP𝒯 hPℳ hΓ (M.mass p).2 hR⟩
  rw [escapeVelocity_eq_units hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ' Γ' ((dilateModel M 1 1 mu).mass p).1 R,
    escapeVelocity_eq_units hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ (M.mass p).1 R, hGammaNum, hMassNum]
  congr 1
  rw [mechUnitMonomial_change_units hPℒ hP𝒯 hPℳ huℒ huℒ hu𝒯 hu𝒯 huℳ huℳ' velDim]
  simp [velDim]

/-- **Active interpretation of exclusive mass scaling `(1, 1, μ)` (`μ ≠ 1`) in `TN` is
impossible**: (1) the pure mass dilation `(1, 1, μ)` fails to be an automorphism of `M`,
(2) the gravitational constant `Γ` is uniquely fixed within `M`, (3) scaling `M(p) ↦ μ • M(p)`
relative to the fixed unit `uℳ` multiplies the numerical mass by `μ ≠ 1`, and (4) keeping `Γ` and
`R` fixed changes the escape velocity by the non-unit factor `√μ ≠ 1`. -/
theorem active_massScaling_impossible
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) {mu : PosReal} (hmu : mu ≠ 1)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) (p : Particles) {R : ℒ} (hR : R ∈ Pℒ) :
    let hPℒ := M.spaceMetric.posRay_𝒱
    let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ
    (¬ ∀ exp, simTransformExp hPℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu exp ∈ M.experiments ↔
      exp ∈ M.experiments) ∧
    (∀ Γ', (∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric hPℳ M.mass Γ' exp) → Γ' = Γ) ∧
    rayRatio hPℳ huℳ (mu.1 • (M.mass p).1) = mu.1 * rayRatio hPℳ huℳ (M.mass p).1 ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R =
      Real.sqrt mu.1 • escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R ≠
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R := by
  intro hPℒ hP𝒯 hPℳ
  have hvelScale :
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R =
        Real.sqrt mu.1 • escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R := by
    rw [escapeVelocity_eq_units hPℒ hP𝒯 hPℳ hPℒ.nonempty.some_mem hP𝒯.nonempty.some_mem huℳ,
      escapeVelocity_eq_units hPℒ hP𝒯 hPℳ hPℒ.nonempty.some_mem hP𝒯.nonempty.some_mem huℳ,
      rayRatio_smul_left, smul_smul]
    congr 1
    rw [show 2 * mechRayRatio hPℒ hP𝒯 hPℳ hPℒ.nonempty.some_mem hP𝒯.nonempty.some_mem
          huℳ Γ * (mu.1 * rayRatio hPℳ huℳ (M.mass p).1) /
          rayRatio hPℒ hPℒ.nonempty.some_mem R =
        mu.1 * (2 * mechRayRatio hPℒ hP𝒯 hPℳ hPℒ.nonempty.some_mem hP𝒯.nonempty.some_mem
          huℳ Γ * rayRatio hPℳ huℳ (M.mass p).1 /
          rayRatio hPℒ hPℒ.nonempty.some_mem R) by ring,
      Real.sqrt_mul mu.2.le]
  have hvelNe :
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R ≠
        escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R := by
    rw [hvelScale]
    intro heq
    have hvne : escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ≠ 0 :=
      (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) velDim).ne_zero_of_mem
        (escapeVelocity_mem_derivedPos hPℒ hP𝒯 hPℳ hΓ (M.mass p).2 hR)
    have hsqrt1 : Real.sqrt mu.1 = 1 :=
      smul_left_injective ℝ hvne (heq.trans (one_smul ℝ _).symm)
    have hmu1 : mu.1 = 1 := by
      have hsq := congrArg (· ^ 2) hsqrt1
      simpa [Real.sq_sqrt mu.2.le] using hsq
    exact hmu (Subtype.ext hmu1)
  exact ⟨pure_mass_dilation_ne_one_not_automorphism M A₀ t₀ hmu,
    fun Γ' hax' ↦ (unique_gravitationalConstant M hΓ hax hax').symm,
    rayRatio_smul_left hPℳ huℳ mu.1 (M.mass p).1, hvelScale, hvelNe⟩

/-- Concrete non-vacuous witness instantiating `leibniz_massScaling_escapeVelocity_invariant` on
`canonicalNewtonianGravityModel` with `mu = ⟨2, by norm_num⟩`, `M_body = 1`, `R = 2`, and
`Γ = mechUnitMonomial ... gammaDim`. -/
theorem leibniz_massScaling_nonvacuous_witness :
    let M := canonicalNewtonianGravityModel
    let hPℒ := M.spaceMetric.posRay_𝒱; let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ; let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let mu : PosReal := ⟨2, by norm_num⟩
    let huℳ' : (mu.1 • (1 : ℝ)) ∈ posRay ℝ := hPℳ.smul_mem mu.2 hu
    let Γ := mechUnitMonomial hPℒ hP𝒯 hPℳ hu hu hu gammaDim; let Γ' := dilateGamma 1 1 mu Γ
    let M_body : ℝ := 1; let p : {m : ℝ // m ∈ posRay ℝ} := ⟨M_body, hu⟩; let R : ℝ := 2
    (M.mass p).1 = M_body ∧ Γ' = (2 : ℝ)⁻¹ • Γ ∧
    mechRayRatio hPℒ hP𝒯 hPℳ hu hu huℳ' Γ' = 1 ∧
    rayRatio hPℳ huℳ' ((dilateModel M 1 1 mu).mass p).1 = 1 ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ' ((dilateModel M 1 1 mu).mass p).1 R =
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R =
      mechUnitMonomial hPℒ hP𝒯 hPℳ hu hu hu velDim ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∈
      derivedPos (mechPos (posRay ℝ) (posRay ℝ) (posRay ℝ)) velDim := by
  intro M hPℒ hP𝒯 hPℳ hu mu huℳ' Γ Γ' M_body p R
  have hax' : ∀ exp, exp ∈ (dilateModel M 1 1 mu).experiments ↔
      SatisfiesGravAxiom (dilateModel M 1 1 mu).spaceMetric (dilateModel M 1 1 mu).timeMetric
        (dilateModel M 1 1 mu).posRay_ℳ (dilateModel M 1 1 mu).mass Γ' exp := fun exp ↦ by
    dsimp only [Γ']
    simp only [dilateModel_experiments, dilateModel_spaceMetric, dilateModel_timeMetric,
      dilateModel_mass, satisfiesGravAxiom_dilateIso_iff]
    exact canonicalNewtonianGravityModel_mem_experiments exp
  have hinv := leibniz_massScaling_escapeVelocity_invariant M mu
    (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ hu hu hu gammaDim)
    canonicalNewtonianGravityModel_mem_experiments hax' hu hu hu p
    (mem_posRay_iff.mpr (by norm_num : (0 : ℝ) < R))
  have hγ1 : mechRayRatio hPℒ hP𝒯 hPℳ hu hu hu Γ = 1 :=
    rayRatio_self (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hPℒ hP𝒯 hPℳ) gammaDim) _
  have hm1 : rayRatio hPℳ hu (M.mass p).1 = 1 := by
    rw [canonicalNewtonianGravityModel_mass]; exact rayRatio_self hPℳ hu
  have hvel : escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R =
      mechUnitMonomial hPℒ hP𝒯 hPℳ hu hu hu velDim := by
    rw [escapeVelocity_eq_units hPℒ hP𝒯 hPℳ hu hu hu Γ (M.mass p).1 R, hγ1, hm1,
      show R = (2 : ℝ) • (1 : ℝ) by norm_num, rayRatio_smul_left, rayRatio_self, mul_one]; norm_num
  exact ⟨by simp [M, p, M_body], hinv.2.1, hinv.2.2.1.trans hγ1, hinv.2.2.2.1.trans hm1,
    hinv.2.2.2.2.1, hvel, hinv.2.2.2.2.2⟩

/-- Concrete non-vacuous witness instantiating `active_massScaling_impossible` on
`canonicalNewtonianGravityModel` with `mu = ⟨2, by norm_num⟩` (`mu ≠ 1`), `M_body = 1`, `R = 2`,
and `Γ = mechUnitMonomial ... gammaDim`. -/
theorem active_massScaling_nonvacuous_witness :
    let M := canonicalNewtonianGravityModel
    let hPℒ := M.spaceMetric.posRay_𝒱; let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ; let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let A₀ : Fin 3 → ℝ := 0; let t₀ : Fin 1 → ℝ := 0; let mu : PosReal := ⟨2, by norm_num⟩
    let Γ := mechUnitMonomial hPℒ hP𝒯 hPℳ hu hu hu gammaDim
    let M_body : ℝ := 1; let p : {m : ℝ // m ∈ posRay ℝ} := ⟨M_body, hu⟩; let R : ℝ := 2
    (M.mass p).1 = M_body ∧ mu ≠ 1 ∧
    (¬ ∀ exp, simTransformExp hPℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu exp ∈ M.experiments ↔
      exp ∈ M.experiments) ∧
    (∀ Γ', (∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric hPℳ M.mass Γ' exp) → Γ' = Γ) ∧
    rayRatio hPℳ hu (mu.1 • (M.mass p).1) = 2 ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R =
      Real.sqrt 2 • escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R ≠
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R := by
  intro M hPℒ hP𝒯 hPℳ hu A₀ t₀ mu Γ M_body p R
  have hmu : mu ≠ 1 := fun h ↦ by
    have hval : (2 : ℝ) = 1 := Subtype.ext_iff.mp h; norm_num at hval
  have himp := active_massScaling_impossible M A₀ t₀ hmu
    (mechUnitMonomial_mem hPℒ hP𝒯 hPℳ hu hu hu gammaDim)
    canonicalNewtonianGravityModel_mem_experiments hu p
    (mem_posRay_iff.mpr (by norm_num : (0 : ℝ) < R))
  have hm2 : rayRatio hPℳ hu (mu.1 • (M.mass p).1) = 2 := by
    rw [himp.2.2.1, canonicalNewtonianGravityModel_mass,
      show (id p : {m : ℝ // m ∈ posRay ℝ}).1 = 1 from rfl, rayRatio_self hPℳ hu]; norm_num
  exact ⟨by simp [M, p, M_body], hmu, himp.1, himp.2.1, hm2, himp.2.2.2.1, himp.2.2.2.2⟩

end ExclusiveMassScaling

end Papers.arxiv_2404_19305
