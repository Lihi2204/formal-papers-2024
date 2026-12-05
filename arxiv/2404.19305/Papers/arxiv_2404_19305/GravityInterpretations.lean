module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_19305.GravitySpeciesAut
public import Papers.arxiv_2404_19305.Interpretations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observational Reports and Active/Passive/Leibniz Interpretations on `ΣN`

Bridges Section 6 (`sec:AP`, lines 1518–1710, `SSPDRevision.tex`, `arXiv:2404.19305v1`) onto
the Bourbaki species of structure `ΣN` (`gravitySpecies`) for Newtonian gravitation under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.gravLSmulProj`, `Papers.arxiv_2404_19305.gravTSmulProj`,
  `Papers.arxiv_2404_19305.gravMSmulProj`, `Papers.arxiv_2404_19305.gravVInnerProj`,
  `Papers.arxiv_2404_19305.gravTInnerProj`, `Papers.arxiv_2404_19305.gravMassGraphProj`,
  and `Papers.arxiv_2404_19305.gravExpProj`: echelon projections into `gravityScheme` (`τ_N`)
  and `.select` evaluation theorems on `gravStructure M`.
* `Papers.arxiv_2404_19305.gravMassSentence`,
  `Papers.arxiv_2404_19305.gravMassRatioSentence`,
  `Papers.arxiv_2404_19305.gravLengthRatioSentence`,
  `Papers.arxiv_2404_19305.gravTimeRatioSentence`,
  `Papers.arxiv_2404_19305.gravVInnerSentence`, `Papers.arxiv_2404_19305.gravTInnerSentence`,
  `Papers.arxiv_2404_19305.gravExpSentence`, and
  `Papers.arxiv_2404_19305.gravMassFramedReport`: atomic observational sentences and framed
  reports in `gravitySpecies`.
* `Papers.arxiv_2404_19305.gravitySpecies_leibniz_modelConfirms_iff`,
  `Papers.arxiv_2404_19305.gravitySpecies_leibniz_consistent_iff`,
  `Papers.arxiv_2404_19305.gravitySpecies_active_modelConfirms_iff`, and
  `Papers.arxiv_2404_19305.gravitySpecies_passive_modelConfirms_iff`: general Leibniz,
  active, and passive invariance on `gravitySpecies`.
* `Papers.arxiv_2404_19305.gravitySpecies_mass_doubling_bridge` and
  `Papers.arxiv_2404_19305.gravitySpecies_mass_doubling_witness`: framed mass-doubling
  `(2.3, μ₁, μ) ∈ σ_2` (`μ = 2.3 • μ₁`) under the `ΣN` similarity automorphism
  `gravitySimilarityAut M A₀ t₀ 2 2 2`.
* `Papers.arxiv_2404_19305.gravitySpecies_leibniz_exclusive_massScaling`,
  `Papers.arxiv_2404_19305.gravitySpecies_active_exclusive_massScaling_impossible`,
  `Papers.arxiv_2404_19305.gravitySpecies_active_massScaling_inconsistent`,
  `Papers.arxiv_2404_19305.gravitySpecies_leibniz_massScaling_witness`, and
  `Papers.arxiv_2404_19305.gravitySpecies_active_massScaling_impossible_witness`: Leibniz
  transportability vs. `ΣN`-level active impossibility and inconsistency of exclusive mass
  scaling `(1, 1, μ)` (`μ ≠ 1`).

## Formalization notes

In `GravityScheme` and `GravitySpecies`, `gravVecPosScheme j` encodes external scalar
multiplication `ℝ × B_j → B_j` as `{p | p.2.2 = p.1 • p.2.1}` (input unit before output
quantity, so `μ = r • μ₁` corresponds to `(r, μ₁, μ) ∈ σ_2`), whereas `UnitRatioSentence`
in `Interpretations` orders `(r, obj, unit)` (`obj = r • unit`). Accordingly,
`gravMassRatioSentence r μ μ₁` places `(r, μ₁, μ)` in `gravMSmulProj` so it asserts
`μ = r • μ₁` for every `r : ℝ`, and `gravMassRatioSentence_holds_iff_inv_unitRatio` bridges
it to `UnitRatioSentence` for `r ≠ 0`.
-/

public section

namespace Papers.arxiv_2404_19305

universe v

open Module TensorProduct
open EchelonScheme (ofAux ofPrin ofProd ofSet toSet)

/-! ### Echelon projections into `gravityScheme` (`ΣN`) -/

section EchelonProjections

/-- Projection selecting length scalar multiplication `σ_{L,·} ∈ 𝒫(ℝ × ℒ × ℒ)`. -/
@[expose] def gravLSmulProj :
    EchelonProj gravityScheme (.prod (.aux 0) (.prod (.prin 0) (.prin 0))) :=
  .right (.left (.right (.right (.here _))))

/-- Projection selecting time scalar multiplication `σ_{T,·} ∈ 𝒫(ℝ × 𝒯 × 𝒯)`. -/
@[expose] def gravTSmulProj :
    EchelonProj gravityScheme (.prod (.aux 0) (.prod (.prin 1) (.prin 1))) :=
  .right (.right (.left (.right (.right (.here _)))))

/-- Projection selecting mass scalar multiplication `σ_2 ∈ 𝒫(ℝ × ℳ × ℳ)`. -/
@[expose] def gravMSmulProj :
    EchelonProj gravityScheme (.prod (.aux 0) (.prod (.prin 2) (.prin 2))) :=
  .right (.right (.right (.left (.right (.right (.here _))))))

/-- Projection selecting spatial scalar product `σ_{V,⟨·,·⟩} ∈ 𝒫((V × V) × (ℒ × ℒ))`. -/
@[expose] def gravVInnerProj :
    EchelonProj gravityScheme (.prod (.prod (.prin 5) (.prin 5)) (.prod (.prin 0) (.prin 0))) :=
  .right (.right (.right (.right (.right (.right (.left (.here _)))))))

/-- Projection selecting temporal scalar product `σ_{T,⟨·,·⟩} ∈ 𝒫((T × T) × (𝒯 × 𝒯))`. -/
@[expose] def gravTInnerProj :
    EchelonProj gravityScheme (.prod (.prod (.prin 7) (.prin 7)) (.prod (.prin 1) (.prin 1))) :=
  .right (.right (.right (.right (.right (.right (.right (.right (.right (.left (.here _))))))))))

/-- Projection selecting particle mass assignment graph `σ_1 ∈ 𝒫(𝖯 × ℳ)`. -/
@[expose] def gravMassGraphProj : EchelonProj gravityScheme (.prod (.prin 3) (.prin 2)) :=
  .right (.right (.right (.right (.right (.right (.right (.right (.right (.right (.left
    (.here _)))))))))))

/-- Projection selecting encoded gravitational experiments `𝐗 ∈ 𝒫(gravExpItemScheme)`. -/
@[expose] def gravExpProj : EchelonProj gravityScheme gravExpItemScheme :=
  .right (.right (.right (.right (.right (.right (.right (.right (.right (.right (.right
    (.here _)))))))))))

theorem mem_gravLSmulProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (r : ℝ) (x y : B 0) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈ gravLSmulProj.select σ ↔
      (r, x, y) ∈ gravVecPosSmulSet (gravLPart σ) := Iff.rfl

theorem mem_gravTSmulProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (r : ℝ) (x y : B 1) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈ gravTSmulProj.select σ ↔
      (r, x, y) ∈ gravVecPosSmulSet (gravTPart σ) := Iff.rfl

theorem mem_gravMSmulProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (r : ℝ) (x y : B 2) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈ gravMSmulProj.select σ ↔
      (r, x, y) ∈ gravVecPosSmulSet (gravMPart σ) := Iff.rfl

theorem mem_gravMassGraphProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (p : B 3) (μ : B 2) :
    ofProd (ofPrin p, ofPrin μ) ∈ gravMassGraphProj.select σ ↔
      (p, μ) ∈ gravMassSet (gravMassPart σ) := Iff.rfl

theorem mem_gravVInnerProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (v₁ v₂ : B 5) (s₁ s₂ : B 0) :
    ofProd (ofProd (ofPrin v₁, ofPrin v₂), ofProd (ofPrin s₁, ofPrin s₂)) ∈
        gravVInnerProj.select σ ↔
      ((v₁, v₂), (s₁, s₂)) ∈ gravInnerSet (gravVInnerPart σ) := Iff.rfl

theorem mem_gravTInnerProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B)
    (t₁ t₂ : B 7) (s₁ s₂ : B 1) :
    ofProd (ofProd (ofPrin t₁, ofPrin t₂), ofProd (ofPrin s₁, ofPrin s₂)) ∈
        gravTInnerProj.select σ ↔
      ((t₁, t₂), (s₁, s₂)) ∈ gravInnerSet (gravTInnerPart σ) := Iff.rfl

theorem gravExpProj_select {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :
    gravExpProj.select σ = toSet (gravExpPart σ) := rfl

section GravStructureSelect
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)

@[simp] theorem gravLSmulProj_select_gravStructure (r : ℝ) (x y : ℒ) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈
      gravLSmulProj.select (gravStructure M) ↔ y = r • x := Iff.rfl
@[simp] theorem gravTSmulProj_select_gravStructure (r : ℝ) (x y : 𝒯) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈
      gravTSmulProj.select (gravStructure M) ↔ y = r • x := Iff.rfl
@[simp] theorem gravMSmulProj_select_gravStructure (r : ℝ) (x y : ℳ) :
    ofProd (ofAux r, ofProd (ofPrin x, ofPrin y)) ∈
      gravMSmulProj.select (gravStructure M) ↔ y = r • x := Iff.rfl
@[simp] theorem gravMassGraphProj_select_gravStructure (p : Particles) (μ : ℳ) :
    ofProd (ofPrin p, ofPrin μ) ∈ gravMassGraphProj.select (gravStructure M) ↔
      (M.mass p).1 = μ := Iff.rfl
@[simp] theorem gravVInnerProj_select_gravStructure (v₁ v₂ : V) (s₁ s₂ : ℒ) :
    ofProd (ofProd (ofPrin v₁, ofPrin v₂), ofProd (ofPrin s₁, ofPrin s₂)) ∈
      gravVInnerProj.select (gravStructure M) ↔ M.spaceMetric.inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂ := Iff.rfl
@[simp] theorem gravTInnerProj_select_gravStructure (t₁ t₂ : T) (s₁ s₂ : 𝒯) :
    ofProd (ofProd (ofPrin t₁, ofPrin t₂), ofProd (ofPrin s₁, ofPrin s₂)) ∈
      gravTInnerProj.select (gravStructure M) ↔ M.timeMetric.inner t₁ t₂ = s₁ ⊗ₜ[ℝ] s₂ := Iff.rfl
@[simp] theorem gravExpProj_select_gravStructure :
    gravExpProj.select (gravStructure M) = encodeGravExp '' M.experiments := rfl
end GravStructureSelect

end EchelonProjections

/-! ### Observational sentences and framed reports in `ΣN` (`L1557–1585`) -/

section SentencesAndReports

/-- Atomic echelon sentence `(p, μ) ∈ σ_1` asserting that particle `p` has mass `μ` (`L1560`). -/
@[expose] def gravMassSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (p : Particles) (μ : ℳ) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.prin 3) (.prin 2)
  proj := gravMassGraphProj
  elem := ofProd (ofPrin p, ofPrin μ)

/-- Atomic echelon sentence asserting `μ = r • μ₁` in `σ_2` (`L1564–1570`), encoded in the
`(r, μ₁, μ)` graph order of `gravVecPosScheme 2`. -/
@[expose] def gravMassRatioSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (r : ℝ) (μ μ₁ : ℳ) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.aux 0) (.prod (.prin 2) (.prin 2))
  proj := gravMSmulProj
  elem := ofProd (ofAux r, ofProd (ofPrin μ₁, ofPrin μ))

/-- Atomic echelon sentence asserting `ℓ = r • ℓ₁` in `σ_{L,·}`. -/
@[expose] def gravLengthRatioSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (r : ℝ) (ℓ ℓ₁ : ℒ) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.aux 0) (.prod (.prin 0) (.prin 0))
  proj := gravLSmulProj
  elem := ofProd (ofAux r, ofProd (ofPrin ℓ₁, ofPrin ℓ))

/-- Atomic echelon sentence asserting `τ = r • τ₁` in `σ_{T,·}`. -/
@[expose] def gravTimeRatioSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (r : ℝ) (τ τ₁ : 𝒯) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.aux 0) (.prod (.prin 1) (.prin 1))
  proj := gravTSmulProj
  elem := ofProd (ofAux r, ofProd (ofPrin τ₁, ofPrin τ))

/-- Atomic echelon sentence asserting `⟨v₁, v₂⟩_V = s₁ ⊗ s₂` (`L1582–1585`). -/
@[expose] def gravVInnerSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (v₁ v₂ : V) (s₁ s₂ : ℒ) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.prod (.prin 5) (.prin 5)) (.prod (.prin 0) (.prin 0))
  proj := gravVInnerProj
  elem := ofProd (ofProd (ofPrin v₁, ofPrin v₂), ofProd (ofPrin s₁, ofPrin s₂))

/-- Atomic echelon sentence asserting `⟨t₁, t₂⟩_T = s₁ ⊗ s₂` (`L1582–1585`). -/
@[expose] def gravTInnerSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (t₁ t₂ : T) (s₁ s₂ : 𝒯) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := .prod (.prod (.prin 7) (.prin 7)) (.prod (.prin 1) (.prin 1))
  proj := gravTInnerProj
  elem := ofProd (ofProd (ofPrin t₁, ofPrin t₂), ofProd (ofPrin s₁, ofPrin s₂))

/-- Atomic echelon sentence `encodeGravExp exp ∈ 𝐗`. -/
@[expose] def gravExpSentence {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (exp : GravitationalExperiment Particles mathsfT A) :
    EchelonSentence ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme where
  compScheme := gravExpItemScheme
  proj := gravExpProj
  elem := encodeGravExp exp

/-- Framed mass-measurement report in `gravitySpecies` (`L1557–1585`): the frame `ℱ` introduces
the mass unit `μ₁ ∈ ℳ` and the proper report `ℬ` asserts `(p, μ) ∈ σ_1` and `μ = r • μ₁`. -/
@[expose] def gravMassFramedReport {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    (p : Particles) (r : ℝ) (μ μ₁ : ℳ) :
    FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme :=
  ⟨⟨fun | 2 => [μ₁] | _ => [], fun _ => [], []⟩,
    ⟨fun | 2 => [μ] | 3 => [p] | _ => [], fun _ => [r],
      [gravMassSentence p μ, gravMassRatioSentence r μ μ₁]⟩⟩

section SentenceLemmas
variable {ℒ 𝒯 ℳ Particles A V mathsfT T ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' : Type v}

@[simp] theorem gravMassSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (p : Particles) (μ : ℳ) :
    (gravMassSentence (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT) (T := T)
        p μ).map f = gravMassSentence (f 3 p) (f 2 μ) := rfl

@[simp] theorem gravMassRatioSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (r : ℝ) (μ μ₁ : ℳ) :
    (gravMassRatioSentence (ℒ := ℒ) (𝒯 := 𝒯) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r μ μ₁).map f =
      gravMassRatioSentence r (f 2 μ) (f 2 μ₁) := rfl

@[simp] theorem gravLengthRatioSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (r : ℝ) (ℓ ℓ₁ : ℒ) :
    (gravLengthRatioSentence (𝒯 := 𝒯) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r ℓ ℓ₁).map f =
      gravLengthRatioSentence r (f 0 ℓ) (f 0 ℓ₁) := rfl

@[simp] theorem gravTimeRatioSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (r : ℝ) (τ τ₁ : 𝒯) :
    (gravTimeRatioSentence (ℒ := ℒ) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r τ τ₁).map f =
      gravTimeRatioSentence r (f 1 τ) (f 1 τ₁) := rfl

@[simp] theorem gravVInnerSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (v₁ v₂ : V) (s₁ s₂ : ℒ) :
    (gravVInnerSentence (𝒯 := 𝒯) (ℳ := ℳ) (Particles := Particles) (A := A)
        (mathsfT := mathsfT) (T := T) v₁ v₂ s₁ s₂).map f =
      gravVInnerSentence (f 5 v₁) (f 5 v₂) (f 0 s₁) (f 0 s₂) := rfl

@[simp] theorem gravTInnerSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (t₁ t₂ : T) (s₁ s₂ : 𝒯) :
    (gravTInnerSentence (ℒ := ℒ) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) t₁ t₂ s₁ s₂).map f =
      gravTInnerSentence (f 7 t₁) (f 7 t₂) (f 1 s₁) (f 1 s₂) := rfl

@[simp] theorem gravExpSentence_map
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T' j)
    (exp : GravitationalExperiment Particles mathsfT A) :
    (gravExpSentence (ℒ := ℒ) (𝒯 := 𝒯) (ℳ := ℳ) (V := V) (T := T) exp).map f =
      gravExpSentence (transportGravExp (f 3) (f 6) (f 4) exp) := by
  change (⟨gravExpItemScheme, gravExpProj,
      gravExpItemScheme.map f (encodeGravExp exp)⟩ :
      EchelonSentence ohmAux (gravityPrincipal ℒ' 𝒯' ℳ' Particles' A' V' mathsfT' T')
        gravityScheme) =
    ⟨gravExpItemScheme, gravExpProj,
      encodeGravExp (transportGravExp (f 3) (f 6) (f 4) exp)⟩
  rw [encodeGravExp_map f exp]

end SentenceLemmas

/-- Bridge from `gravMassRatioSentence r μ μ₁` to `UnitRatioSentence` with `r⁻¹` for `r ≠ 0`
in any `MatchesGravVecPos` mass component. -/
theorem gravMassRatioSentence_holds_iff_inv_unitRatio
    {B : Fin 8 → Type v} [AddCommGroup (B 2)] [Module ℝ (B 2)]
    {σ : gravityScheme.eval ohmAux B} (hM : MatchesGravVecPos (gravMPart σ))
    {r : ℝ} (hr : r ≠ 0) (μ μ₁ : B 2) :
    (ofProd (ofAux r, ofProd (ofPrin μ₁, ofPrin μ)) ∈ gravMSmulProj.select σ) ↔
      (⟨2, gravMSmulProj, r⁻¹, μ, μ₁⟩ : UnitRatioSentence B gravityScheme).toSentence.Holds σ := by
  rw [EchelonSentence.holds_def, UnitRatioSentence.toSentence_def]
  change ofProd (ofAux r, ofProd (ofPrin μ₁, ofPrin μ)) ∈ gravMSmulProj.select σ ↔
    ofProd (ofAux r⁻¹, ofProd (ofPrin μ, ofPrin μ₁)) ∈ gravMSmulProj.select σ
  rw [mem_gravMSmulProj_select, mem_gravMSmulProj_select, (matchesGravVecPos_def _).mp hM |>.2.1]
  change μ = r • μ₁ ↔ μ₁ = r⁻¹ • μ
  constructor <;> intro h <;> rw [h, smul_smul]
  · rw [inv_mul_cancel₀ hr, one_smul]
  · rw [mul_inv_cancel₀ hr, one_smul]

section SentenceHolds
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)

@[simp] theorem gravMassSentence_holds_gravStructure (p : Particles) (μ : ℳ) :
    (gravMassSentence (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT) (T := T)
        p μ).Holds (gravStructure M) ↔ (M.mass p).1 = μ := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravMassRatioSentence_holds_gravStructure (r : ℝ) (μ μ₁ : ℳ) :
    (gravMassRatioSentence (ℒ := ℒ) (𝒯 := 𝒯) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r μ μ₁).Holds (gravStructure M) ↔ μ = r • μ₁ := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravLengthRatioSentence_holds_gravStructure (r : ℝ) (ℓ ℓ₁ : ℒ) :
    (gravLengthRatioSentence (𝒯 := 𝒯) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r ℓ ℓ₁).Holds (gravStructure M) ↔ ℓ = r • ℓ₁ := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravTimeRatioSentence_holds_gravStructure (r : ℝ) (τ τ₁ : 𝒯) :
    (gravTimeRatioSentence (ℒ := ℒ) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) r τ τ₁).Holds (gravStructure M) ↔ τ = r • τ₁ := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravVInnerSentence_holds_gravStructure (v₁ v₂ : V) (s₁ s₂ : ℒ) :
    (gravVInnerSentence (𝒯 := 𝒯) (ℳ := ℳ) (Particles := Particles) (A := A)
        (mathsfT := mathsfT) (T := T) v₁ v₂ s₁ s₂).Holds (gravStructure M) ↔
      M.spaceMetric.inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂ := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravTInnerSentence_holds_gravStructure (t₁ t₂ : T) (s₁ s₂ : 𝒯) :
    (gravTInnerSentence (ℒ := ℒ) (ℳ := ℳ) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) t₁ t₂ s₁ s₂).Holds (gravStructure M) ↔
      M.timeMetric.inner t₁ t₂ = s₁ ⊗ₜ[ℝ] s₂ := by
  rw [EchelonSentence.holds_def]; rfl

theorem gravExpSentence_holds_gravStructure
    (exp : GravitationalExperiment Particles mathsfT A) :
    (gravExpSentence (ℒ := ℒ) (𝒯 := 𝒯) (ℳ := ℳ) (V := V) (T := T) exp).Holds
        (gravStructure M) ↔
      encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp ∈
        encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) '' M.experiments := by
  rw [EchelonSentence.holds_def]; rfl

@[simp] theorem gravExpSentence_holds_gravStructure_iff_mem
    (exp : GravitationalExperiment Particles mathsfT A) :
    (gravExpSentence (ℒ := ℒ) (𝒯 := 𝒯) (ℳ := ℳ) (V := V) (T := T) exp).Holds
        (gravStructure M) ↔ exp ∈ M.experiments :=
  (gravExpSentence_holds_gravStructure M exp).trans (encodeGravExp_mem_image_experiments_iff M exp)

theorem gravMassFramedReport_satisfiedBy_gravStructure
    (p : Particles) (r : ℝ) (μ μ₁ : ℳ) :
    (gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT) (T := T)
        p r μ μ₁).toReport.SatisfiedBy (gravStructure M) ↔ (M.mass p).1 = μ ∧ μ = r • μ₁ := by
  rw [FramedReport.satisfiedBy_toReport, ObservationalReport.satisfiedBy_def,
    ObservationalReport.satisfiedBy_def]
  simp [gravMassFramedReport]

end SentenceHolds
end SentencesAndReports

/-! ### General Leibniz, active, and passive invariance on `gravitySpecies` -/

section GeneralInterpretations

/-- Fixed-model confirmation on `gravStructure M` reduces to `R.SatisfiedBy (gravStructure M)`. -/
theorem gravitySpecies_modelConfirms_gravStructure_iff
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (R : ObservationalReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme) :
    ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R ↔ R.SatisfiedBy (gravStructure M) := by
  rw [modelConfirms_def]
  exact and_iff_right (gravStructure_mem_axiomPred M)

/-- **Leibniz fixed-model invariance on `gravitySpecies`** (`L1598–1613`). -/
theorem gravitySpecies_leibniz_modelConfirms_iff
    {B B' : Fin 8 → Type v} (f : ∀ j, B j ≃ B' j) (σ : gravityScheme.eval ohmAux B)
    (R : ObservationalReport ohmAux B gravityScheme) :
    ModelConfirms gravitySpecies B σ R ↔
      ModelConfirms gravitySpecies B' (gravityScheme.map f σ) (leibnizReport f R) :=
  leibniz_modelConfirms_iff gravitySpecies f σ R

/-- **Leibniz consistency invariance on `gravitySpecies`** (`L1601–1613`): holds for arbitrary
8-tuples `f`, including non-automorphisms such as `pureDilationEquiv`. -/
theorem gravitySpecies_leibniz_consistent_iff
    {B B' : Fin 8 → Type v} (f : ∀ j, B j ≃ B' j)
    (R : ObservationalReport ohmAux B gravityScheme) :
    IsConsistentWith gravitySpecies B R ↔
      IsConsistentWith gravitySpecies B' (leibnizReport f R) :=
  leibniz_consistent_iff gravitySpecies f R

/-- **Active fixed-model invariance on `gravitySpecies`** (`L1631–1650`): holds for any
`g ∈ AutGroup`, including `gravitySimilarityAut`, `spaceIsometryAut`, and `timeIsometryAut`. -/
theorem gravitySpecies_active_modelConfirms_iff
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (g : AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M))
    (R : FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme) :
    ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) (activeReport g.1 R).toReport :=
  active_modelConfirms_iff gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
    (gravStructure M) g R

/-- **Passive fixed-model invariance on `gravitySpecies`** (`L1655–1676`): holds for any
`g ∈ AutGroup`. -/
theorem gravitySpecies_passive_modelConfirms_iff
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (g : AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M))
    (R : FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme) :
    ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) (passiveReport g.1 R).toReport :=
  passive_modelConfirms_iff gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
    (gravStructure M) g R

end GeneralInterpretations

/-! ### Framed mass-doubling `(2.3, μ₁, μ) ∈ σ_2` in `ΣN` (`L1557–1678`) -/

section MassDoubling

private lemma toReport_eq {a b : ℕ} {A : Fin a → Type*} {B : Fin b → Type v}
    {τ : EchelonScheme a b} (R : FramedReport A B τ) :
    R.toReport = ⟨fun j ↦ R.frame.objects j ++ R.proper.objects j,
      fun i ↦ R.frame.auxValues i ++ R.proper.auxValues i,
      R.frame.sentences ++ R.proper.sentences⟩ := rfl

private lemma leibnizReport_eq {a b : ℕ} {A : Fin a → Type*} {B B' : Fin b → Type v}
    {τ : EchelonScheme a b} (f : ∀ j, B j ≃ B' j) (R : ObservationalReport A B τ) :
    leibnizReport f R = ⟨fun j ↦ (R.objects j).map (f j), R.auxValues,
      R.sentences.map (EchelonSentence.map f)⟩ := rfl

private lemma passiveReport_toReport_of_active {a b : ℕ} {A : Fin a → Type*} {B : Fin b → Type v}
    {τ : EchelonScheme a b} (f : ∀ j, B j ≃ B j) (R_act : FramedReport A B τ) :
    FramedReport.toReport
        ⟨leibnizReport (fun j ↦ (f j).symm) R_act.frame,
          leibnizReport (fun j ↦ (f j).symm) R_act.proper⟩ =
      leibnizReport (fun j ↦ (f j).symm) R_act.toReport := by
  cases R_act with
  | mk fr pr =>
    cases fr; cases pr
    rw [toReport_eq, leibnizReport_eq, leibnizReport_eq, leibnizReport_eq, toReport_eq]
    simp [List.map_append]

private lemma isConsistentWith_of_modelConfirms {a b : ℕ}
    {S : SpeciesOfStructure.{0, v} a b} {B : Fin b → Type v}
    {σ : S.scheme.eval S.A B} {R : ObservationalReport S.A B S.scheme}
    (h : ModelConfirms S B σ R) : IsConsistentWith S B R :=
  (isConsistentWith_def S B R).mpr ⟨σ, (modelConfirms_def S B σ R).mp h⟩

private lemma isConsistentWith_gravMassFramedReport_of_pos_ne_one
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (p : Particles) {r : ℝ} (hrpos : 0 < r) (hr1 : r ≠ 1) {μ μ₁ : ℳ} (hμ : μ ≠ μ₁) :
    IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      (gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT) (T := T)
        p r μ μ₁).toReport := by
  classical
  obtain ⟨uℳ, huℳ⟩ := M.posRay_ℳ.nonempty
  let v : ℳ := r • uℳ
  have hv : v ∈ Pℳ := M.posRay_ℳ.smul_mem hrpos huℳ
  have hvu : v ≠ uℳ := fun h ↦
    hr1 (smul_left_injective ℝ (M.posRay_ℳ.ne_zero_of_mem huℳ) (h.trans (one_smul ℝ uℳ).symm))
  obtain ⟨p_v, hp_v⟩ := M.mass_bijective.2 ⟨v, hv⟩
  let φ₁ : ℳ ≃ ℳ := Equiv.swap uℳ μ₁
  let φ : ℳ ≃ ℳ := φ₁.trans (Equiv.swap (φ₁ v) μ)
  have hφu : φ uℳ = μ₁ := by
    dsimp only [φ, Equiv.trans_apply, φ₁]; rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hvu.symm (φ₁.injective (by simpa [φ₁] using h))) hμ.symm
  have hφv : φ v = μ := by dsimp only [φ, Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
  let f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j := fun
    | 2 => φ | 3 => Equiv.swap p_v p | 0 => Equiv.refl ℒ | 1 => Equiv.refl 𝒯
    | 4 => Equiv.refl A | 5 => Equiv.refl V | 6 => Equiv.refl mathsfT | 7 => Equiv.refl T
  have hf3 : f 3 p_v = p := Equiv.swap_apply_left p_v p
  have hf2u : f 2 uℳ = μ₁ := hφu
  have hf2v : f 2 v = μ := hφv
  let R₀ := gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT)
    (T := T) p_v r v uℳ
  have hsat₀ : R₀.toReport.SatisfiedBy (gravStructure M) :=
    (gravMassFramedReport_satisfiedBy_gravStructure M p_v r v uℳ).mpr
      ⟨congrArg Subtype.val hp_v, rfl⟩
  have hleib : (leibnizReport f R₀.toReport).SatisfiedBy
      (gravityScheme.map f (gravStructure M)) :=
    (satisfiedBy_leibnizReport_map f R₀.toReport (gravStructure M)).mpr hsat₀
  have hR : leibnizReport f R₀.toReport =
      (gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT) (T := T)
        p r μ μ₁).toReport := by
    rw [leibnizReport_eq, toReport_eq, toReport_eq]
    simp only [R₀, gravMassFramedReport, List.nil_append, List.map_nil, List.map_cons,
      gravMassSentence_map, gravMassRatioSentence_map, hf3, hf2u, hf2v]
    congr 1; funext j; fin_cases j <;> simp [f, hf3, hf2u, hf2v]
  rw [hR] at hleib
  rw [isConsistentWith_def]
  exact ⟨gravityScheme.map f (gravStructure M),
    (gravitySpecies.transportable f (gravStructure M)).mp (gravStructure_mem_axiomPred M), hleib⟩

/-- **Section 6 framed mass-doubling in `ΣN`** (`L1557–1678`): under the similarity
automorphism `g := gravitySimilarityAut M A₀ t₀ 2 2 2` (`2³ · 2⁻² · 2⁻¹ = 1`), the framed
report `R := gravMassFramedReport p 2.3 μ μ₁` (`(p, μ) ∈ σ_1` and `μ = 2.3 • μ₁`), its
Leibniz transform, its active transform `R_act` (preserving `uℳ = μ₁` and recording
`(4.6, μ₁, g.1 2 μ) ∈ σ_2`), and its passive transform `R_pas` (halving `μ₁ ↦ (g.1 2)⁻¹ μ₁`
and recording `(4.6, (g.1 2)⁻¹ μ₁, μ) ∈ σ_2`) satisfy all confirmation equivalences
unconditionally and all consistency criteria whenever `μ ≠ μ₁` and `g.1 2 μ ≠ μ₁` (in
particular whenever `gravStructure M` confirms `R`). -/
theorem gravitySpecies_mass_doubling_bridge
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (p : Particles) (μ μ₁ : ℳ) :
    let two : PosReal := ⟨2, two_pos⟩
    let g := gravitySimilarityAut M A₀ t₀ two two two (by norm_num [two, zpow_neg])
    let R := gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT)
      (T := T) p (2.3 : ℝ) μ μ₁
    let R_act : FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        gravityScheme :=
      ⟨R.frame, ⟨fun | 2 => [g.1 2 μ] | 3 => [g.1 3 p] | _ => [], fun _ => [(4.6 : ℝ)],
        [(gravMassSentence p μ).map g.1,
          gravMassRatioSentence (4.6 : ℝ) (g.1 2 μ) μ₁]⟩⟩
    let R_pas : FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        gravityScheme :=
      ⟨leibnizReport (fun j ↦ (g.1 j).symm) R_act.frame,
        leibnizReport (fun j ↦ (g.1 j).symm) R_act.proper⟩
    (ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔ ((M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁)) ∧
    (ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) (leibnizReport g.1 R.toReport)) ∧
    (ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R_act.toReport) ∧
    (ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R_pas.toReport) ∧
    R_act.frame.objects 2 = [μ₁] ∧
    R_pas.frame.objects 2 = [(g.1 2).symm μ₁] ∧
    (g.1 2).symm μ₁ = (2 : ℝ)⁻¹ • μ₁ ∧
    R_pas.proper.sentences =
      [gravMassSentence p μ, gravMassRatioSentence (4.6 : ℝ) μ ((g.1 2).symm μ₁)] ∧
    (IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R.toReport ↔
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g.1 R.toReport)) ∧
    (IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ↔
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport) ∧
    (μ ≠ μ₁ →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g.1 R.toReport)) ∧
    (g.1 2 μ ≠ μ₁ →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport) ∧
    (((M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁) →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g.1 R.toReport) ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport) := by
  intro two g R R_act R_pas
  have hg2 : ∀ x : ℳ, g.1 2 x = (2 : ℝ) • x := fun x ↦ by simp [g, two, smulEquiv_apply]
  have hg2symm : ∀ x : ℳ, (g.1 2).symm x = (2 : ℝ)⁻¹ • x := fun x ↦ by
    simp [g, two, smulEquiv_symm_apply]
  have hg3 : (M.mass (g.1 3 p)).1 = (2 : ℝ) • (M.mass p).1 := by
    simp [g, two, mass_particleMassDilateEquiv]
  have hconfR : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔ ((M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁) := by
    rw [gravitySpecies_modelConfirms_gravStructure_iff,
      gravMassFramedReport_satisfiedBy_gravStructure]
  have hconfLeib : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) (leibnizReport g.1 R.toReport) := by
    have h := gravitySpecies_leibniz_modelConfirms_iff g.1 (gravStructure M) R.toReport
    rwa [g.2] at h
  have hact_sat : R_act.toReport.SatisfiedBy (gravStructure M) ↔
      ((M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁) := by
    rw [FramedReport.satisfiedBy_toReport, ObservationalReport.satisfiedBy_def,
      ObservationalReport.satisfiedBy_def]
    simp only [R_act, R, gravMassFramedReport, List.mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, forall_eq_or_imp, and_true, true_and, gravMassSentence_map,
      gravMassSentence_holds_gravStructure, gravMassRatioSentence_holds_gravStructure, hg2, hg3]
    constructor <;> rintro ⟨h1, h2⟩
    · have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have h1' : (M.mass p).1 = μ := smul_right_injective ℳ h2ne h1
      rw [show (4.6 : ℝ) • μ₁ = (2 : ℝ) • ((2.3 : ℝ) • μ₁) by rw [smul_smul]; norm_num] at h2
      exact ⟨h1', smul_right_injective ℳ h2ne h2⟩
    · exact ⟨congrArg ((2 : ℝ) • ·) h1, by rw [h2, smul_smul]; norm_num⟩
  have hconfAct : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R_act.toReport := by
    rw [hconfR, gravitySpecies_modelConfirms_gravStructure_iff, hact_sat]
  have hpas_eq : R_pas.toReport = leibnizReport (fun j ↦ (g.1 j).symm) R_act.toReport :=
    passiveReport_toReport_of_active g.1 R_act
  have hconfPas : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R_pas.toReport := by
    rw [hconfAct, hpas_eq]
    have h := gravitySpecies_leibniz_modelConfirms_iff (fun j ↦ (g.1 j).symm) (gravStructure M)
      R_act.toReport
    have hinv : gravityScheme.map (fun j ↦ (g.1 j).symm) (gravStructure M) =
        gravStructure M := g⁻¹.2
    rwa [hinv] at h
  have hsent_pas : R_pas.proper.sentences =
      [gravMassSentence p μ, gravMassRatioSentence (4.6 : ℝ) μ ((g.1 2).symm μ₁)] := by
    change (leibnizReport (fun j ↦ (g.1 j).symm) R_act.proper).sentences = _
    rw [leibnizReport_eq]
    simp only [R_act, List.map_cons, List.map_nil, gravMassSentence_map,
      gravMassRatioSentence_map, Equiv.symm_apply_apply]
  have hconsLeib := gravitySpecies_leibniz_consistent_iff g.1 R.toReport
  have hconsPasIff :
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ↔
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport := by
    rw [hpas_eq]; exact gravitySpecies_leibniz_consistent_iff (fun j ↦ (g.1 j).symm) R_act.toReport
  have hconsR_of : μ ≠ μ₁ →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g.1 R.toReport) := fun hne ↦ by
    have hc := isConsistentWith_gravMassFramedReport_of_pos_ne_one M p (r := (2.3 : ℝ))
      (by norm_num) (by norm_num) hne
    exact ⟨hc, hconsLeib.mp hc⟩
  have hconsAct_of : g.1 2 μ ≠ μ₁ →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport := fun hne ↦ by
    have hact_eq : R_act.toReport = (gravMassFramedReport (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) (g.1 3 p) (4.6 : ℝ) (g.1 2 μ) μ₁).toReport := by
      rw [toReport_eq, toReport_eq]
      simp only [R_act, R, gravMassFramedReport, gravMassSentence_map]
    have hc : IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport := by
      rw [hact_eq]
      exact isConsistentWith_gravMassFramedReport_of_pos_ne_one M (g.1 3 p) (r := (4.6 : ℝ))
        (by norm_num) (by norm_num) hne
    exact ⟨hc, hconsPasIff.mp hc⟩
  have hconsAll : ((M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁) →
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g.1 R.toReport) ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_act.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R_pas.toReport := fun h ↦ by
    have hcR := hconfR.mpr h
    exact ⟨isConsistentWith_of_modelConfirms hcR,
      isConsistentWith_of_modelConfirms (hconfLeib.mp hcR),
      isConsistentWith_of_modelConfirms (hconfAct.mp hcR),
      isConsistentWith_of_modelConfirms (hconfPas.mp hcR)⟩
  exact ⟨hconfR, hconfLeib, hconfAct, hconfPas, rfl, rfl, hg2symm μ₁, hsent_pas,
    hconsLeib, hconsPasIff, hconsR_of, hconsAct_of, hconsAll⟩

end MassDoubling

/-! ### Leibniz vs. active exclusive mass scaling `(1, 1, μ)` in `ΣN` (`L1687–1708`) -/

section ExclusiveMassScaling

/-- **Leibniz interpretation of exclusive mass scaling `(1, 1, μ)` in `ΣN`** (`L1687–1698`). -/
theorem gravitySpecies_leibniz_exclusive_massScaling
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (mu : PosReal)
    (R : ObservationalReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme)
    {Γ Γ' : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    (hax' : ∀ exp, exp ∈ (dilateModel M 1 1 mu).experiments ↔
      SatisfiesGravAxiom (dilateModel M 1 1 mu).spaceMetric (dilateModel M 1 1 mu).timeMetric
        (dilateModel M 1 1 mu).posRay_ℳ (dilateModel M 1 1 mu).mass Γ' exp)
    {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ)
    (p : Particles) {R_len : ℒ} (hR_len : R_len ∈ Pℒ) :
    let f := pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T 1 1 mu
    let hPℒ := M.spaceMetric.posRay_𝒱
    let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ
    let huℳ' : mu.1 • uℳ ∈ Pℳ := hPℳ.smul_mem mu.2 huℳ
    gravityScheme.map f (gravStructure M) = gravStructure (dilateModel M 1 1 mu) ∧
    (ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure (dilateModel M 1 1 mu)) (leibnizReport f R)) ∧
    (IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) R ↔
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport f R)) ∧
    (gravMassRatioSentence (ℒ := ℒ) (𝒯 := 𝒯) (Particles := Particles) (A := A) (V := V)
        (mathsfT := mathsfT) (T := T) (1 : ℝ) (f 2 uℳ) (f 2 uℳ)).Holds
      (gravStructure (dilateModel M 1 1 mu)) ∧
    rayRatio hPℳ huℳ' ((dilateModel M 1 1 mu).mass p).1 = rayRatio hPℳ huℳ (M.mass p).1 ∧
    Γ' = mu.1⁻¹ • Γ ∧
    mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ' Γ' = mechRayRatio hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ' ((dilateModel M 1 1 mu).mass p).1 R_len =
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R_len := by
  intro f hPℒ hP𝒯 hPℳ huℳ'
  have hmap := gravityScheme_map_pureDilationEquiv M 1 1 mu
  have hconf : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R ↔
      ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure (dilateModel M 1 1 mu)) (leibnizReport f R) := by
    have h := gravitySpecies_leibniz_modelConfirms_iff f (gravStructure M) R
    rwa [hmap] at h
  have h1kg : (gravMassRatioSentence (ℒ := ℒ) (𝒯 := 𝒯) (Particles := Particles) (A := A)
      (V := V) (mathsfT := mathsfT) (T := T) (1 : ℝ) (f 2 uℳ) (f 2 uℳ)).Holds
      (gravStructure (dilateModel M 1 1 mu)) := by
    rw [gravMassRatioSentence_holds_gravStructure, one_smul]
  have hinv := leibniz_massScaling_escapeVelocity_invariant M mu hΓ hax hax' huℒ hu𝒯 huℳ p hR_len
  exact ⟨hmap, hconf, gravitySpecies_leibniz_consistent_iff f R, h1kg, hinv.2.2.2.1,
    hinv.2.1, hinv.2.2.1, hinv.2.2.2.2.1⟩

/-- **Active interpretation of exclusive mass scaling `(1, 1, μ)` (`μ ≠ 1`) in `ΣN` is
impossible** (`L1699–1708`): non-automorphism in `AutGroup`, uniqueness of `Γ` from
`gravExpPart`, `μ`-scaling of numerical masses, and `√μ ≠ 1` shift of `escapeVelocity`. -/
theorem gravitySpecies_active_exclusive_massScaling_impossible
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) {mu : PosReal} (hmu : mu ≠ 1)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) (p : Particles) {R_len : ℒ} (hR_len : R_len ∈ Pℒ) :
    let g := gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
      M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu
    let hPℒ := M.spaceMetric.posRay_𝒱
    let hP𝒯 := M.timeMetric.posRay_𝒱
    let hPℳ := M.posRay_ℳ
    (gravityScheme.map g (gravStructure M) ≠ gravStructure M ∧
      ¬ ∃ f : AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
          gravityScheme (gravStructure M), f.1 = g) ∧
    (∀ Γ', (∀ exp, encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp ∈
        toSet (gravExpPart (gravStructure M)) ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric hPℳ M.mass Γ' exp) → Γ' = Γ) ∧
    rayRatio hPℳ huℳ (mu.1 • (M.mass p).1) = mu.1 * rayRatio hPℳ huℳ (M.mass p).1 ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R_len =
      Real.sqrt mu.1 • escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R_len ∧
    escapeVelocity hPℒ hP𝒯 hPℳ Γ (mu.1 • (M.mass p).1) R_len ≠
      escapeVelocity hPℒ hP𝒯 hPℳ Γ (M.mass p).1 R_len := by
  intro g hPℒ hP𝒯 hPℳ
  have hnotAut := pure_mass_dilation_not_in_AutGroup M A₀ t₀ hmu
  have himp := active_massScaling_impossible M A₀ t₀ hmu hΓ hax huℳ p hR_len
  refine ⟨hnotAut, fun Γ' hax' ↦ himp.2.1 Γ' fun exp ↦ ?_,
    himp.2.2.1, himp.2.2.2.1, himp.2.2.2.2⟩
  rw [← encodeGravExp_mem_image_experiments_iff M exp]
  exact hax' exp

/-- Concrete framed probe report for active vs. Leibniz exclusive mass scaling `(1, 1, μ)` in
`ΣN`. -/
@[expose] noncomputable def gravMassScalingReport
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (p₀ : Particles) (uℳ : ℳ) (mu : PosReal) :
    FramedReport ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) gravityScheme :=
  let exp0 := circularTwoBodyOrbit (A := A) (mathsfT := mathsfT)
    M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ p₀ p₀
  ⟨⟨fun | 2 => [uℳ, mu.1 • uℳ] | 3 => [p₀] | _ => [], fun _ => [mu.1],
    [gravMassSentence p₀ uℳ, gravMassRatioSentence mu.1 (mu.1 • uℳ) uℳ,
      gravExpSentence exp0]⟩,
   ⟨fun | 2 => [uℳ] | 3 => [p₀] | _ => [], fun _ => [],
    [gravMassSentence p₀ uℳ, gravExpSentence exp0]⟩⟩

private lemma eq_one_of_two_body_scaled_experiments
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [hAL : AddCommGroup ℒ] [hML : @Module ℝ ℒ _ hAL.toAddCommMonoid]
    [hAT : AddCommGroup 𝒯] [hMT : @Module ℝ 𝒯 _ hAT.toAddCommMonoid]
    [hAM : AddCommGroup ℳ] [hMM : @Module ℝ ℳ _ hAM.toAddCommMonoid]
    [hAV : AddCommGroup V] [hMV : @Module ℝ V _ hAV.toAddCommMonoid]
    [hAA : @AddTorsor V A hAV.toAddGroup]
    [hATv : AddCommGroup T] [hMTv : @Module ℝ T _ hATv.toAddCommMonoid]
    [hATs : @AddTorsor T mathsfT hATv.toAddGroup]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : @NewtonianGravityModel ℒ 𝒯 ℳ hAL hML hAT hMT hAM hMM Pℒ P𝒯 Pℳ
      V A T mathsfT Particles hAV hMV hAA hATv hMTv hATs)
    {p₀ p₁ : Particles} {uℳ m₁ : ℳ} (hp₀ : (M.mass p₀).1 = uℳ)
    (hp₁ : (M.mass p₁).1 = m₁) {r : ℝ} (hm₁ : m₁ = r • uℳ)
    {exp₀ exp₁ : GravitationalExperiment Particles mathsfT A}
    (hexp₀ : exp₀ ∈ M.experiments) (hexp₁ : exp₁ ∈ M.experiments)
    (hN₀ : exp₀.numParticles = 2) (hN₁ : exp₁.numParticles = 2)
    (hp₀_1 : exp₀.particles (Fin.cast hN₀.symm 1) = p₀)
    (hp₁_1 : exp₁.particles (Fin.cast hN₁.symm 1) = p₁)
    (hI₀ : exp₀.timeDomain = Set.univ) (hI₁ : exp₁.timeDomain = Set.univ)
    (htraj : ∀ i : Fin 2, ∀ t : mathsfT,
      exp₁.trajectory (i.cast hN₁.symm) t = exp₀.trajectory (i.cast hN₀.symm) t) :
    r = 1 := by
  let _ := hAL; let _ := hML; let _ := hAT; let _ := hMT; let _ := hAM; let _ := hMM
  let _ := hAV; let _ := hMV; let _ := hAA; let _ := hATv; let _ := hMTv; let _ := hATs
  rcases exp₀ with ⟨N₀, P₀, I₀, x₀⟩; rcases exp₁ with ⟨N₁, P₁, I₁, x₁⟩
  dsimp only at hN₀ hN₁ hp₀_1 hp₁_1 hI₀ hI₁ htraj
  subst hN₀; subst hN₁; subst hI₀; subst hI₁
  obtain ⟨Γ, hΓ, hax⟩ := M.axTN
  have hsat₀ := (hax ⟨2, P₀, Set.univ, x₀⟩).mp hexp₀
  have hsat₁ := (hax ⟨2, P₁, Set.univ, x₁⟩).mp hexp₁
  rw [satisfiesGravAxiom_def] at hsat₀ hsat₁
  have hx_eq : x₁ = x₀ := funext fun i ↦ funext (htraj i)
  rw [hx_eq] at hsat₁
  let t₁ : mathsfT := Classical.arbitrary mathsfT
  have hacc_eq :
      gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ P₁ x₀ t₁ 0 =
      gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ P₀ x₀ t₁ 0 :=
    (hsat₁.2.2.2.2.1 t₁ (Set.mem_univ t₁) 0).symm.trans (hsat₀.2.2.2.2.1 t₁ (Set.mem_univ t₁) 0)
  have huℒ := M.spaceMetric.posRay_𝒱.nonempty.some_mem
  have hu𝒯 := M.timeMetric.posRay_𝒱.nonempty.some_mem
  have huℳ : uℳ ∈ Pℳ := hp₀ ▸ (M.mass p₀).2
  have hPγ := isOneDimPosRay_derivedPos
    (isOneDimPosRay_mechPos M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ) gammaDim
  have huγ := mechUnitMonomial_mem M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ
    huℒ hu𝒯 huℳ gammaDim
  have hΓ_eq := (rayRatio_smul_right hPγ huγ Γ).symm
  have hcoll : ∀ j : Fin 2, j ≠ 0 → x₀ j t₁ ≠ x₀ 0 t₁ := fun j hj ↦
    hsat₀.2.2.2.1 t₁ (Set.mem_univ t₁) j 0 hj
  rw [hΓ_eq] at hacc_eq
  rw [gravAcc_eq_with_units M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass
      huℒ hu𝒯 huℳ _ P₁ x₀ t₁ 0 hcoll,
    gravAcc_eq_with_units M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass
      huℒ hu𝒯 huℳ _ P₀ x₀ t₁ 0 hcoll,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    Finset.sum_singleton, Finset.sum_singleton] at hacc_eq
  change P₀ 1 = p₀ at hp₀_1; change P₁ 1 = p₁ at hp₁_1
  have hm₀1 : rayRatio M.posRay_ℳ huℳ (M.mass (P₀ 1)).1 = 1 := by
    rw [hp₀_1, hp₀, rayRatio_self M.posRay_ℳ huℳ]
  have hm₁1 : rayRatio M.posRay_ℳ huℳ (M.mass (P₁ 1)).1 = r := by
    rw [hp₁_1, hp₁, hm₁, rayRatio_smul_left, rayRatio_self M.posRay_ℳ huℳ, mul_one]
  rw [hm₀1, hm₁1, one_mul, smul_smul, ← mul_assoc,
    mul_comm (rayRatio hPγ huγ Γ) r, mul_assoc, ← smul_smul, ← TensorProduct.smul_tmul']
    at hacc_eq
  conv_rhs at hacc_eq => rw [smul_smul]
  have hne : gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ P₀ x₀ t₁ 0 ≠ 0 :=
    gravAcc_ne_zero_of_numParticles_two M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass
      hΓ P₀ x₀ t₁ (hsat₀.2.2.2.1 t₁ (Set.mem_univ t₁) 0 1 zero_ne_one) 0
  rw [hΓ_eq, gravAcc_eq_with_units M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass
      huℒ hu𝒯 huℳ _ P₀ x₀ t₁ 0 hcoll,
    show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    Finset.sum_singleton, hm₀1, one_mul, smul_smul] at hne
  exact smul_left_injective ℝ hne (hacc_eq.trans (one_smul ℝ _).symm)

private lemma eq_one_of_isGravityStructure_active_report
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    {σ : gravityScheme.eval ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)}
    (hgrav : IsGravityStructure (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) σ)
    {p₀ p₁ : Particles} {uℳ m₁ : ℳ} {r : ℝ}
    (hf1 : (gravMassSentence (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT)
      (T := T) p₀ uℳ).Holds σ)
    (hf2 : (gravMassRatioSentence (ℒ := ℒ) (𝒯 := 𝒯) (Particles := Particles) (A := A)
      (V := V) (mathsfT := mathsfT) (T := T) r m₁ uℳ).Holds σ)
    (hp1 : (gravMassSentence (ℒ := ℒ) (𝒯 := 𝒯) (A := A) (V := V) (mathsfT := mathsfT)
      (T := T) p₁ m₁).Holds σ)
    {exp₀ exp₁ : GravitationalExperiment Particles mathsfT A}
    (hf3 : (gravExpSentence (ℒ := ℒ) (𝒯 := 𝒯) (ℳ := ℳ) (V := V) (T := T) exp₀).Holds σ)
    (hp2 : (gravExpSentence (ℒ := ℒ) (𝒯 := 𝒯) (ℳ := ℳ) (V := V) (T := T) exp₁).Holds σ)
    (hN₀ : exp₀.numParticles = 2) (hN₁ : exp₁.numParticles = 2)
    (hp₀_1 : exp₀.particles (Fin.cast hN₀.symm 1) = p₀)
    (hp₁_1 : exp₁.particles (Fin.cast hN₁.symm 1) = p₁)
    (hI₀ : exp₀.timeDomain = Set.univ) (hI₁ : exp₁.timeDomain = Set.univ)
    (htraj : ∀ i : Fin 2, ∀ t : mathsfT,
      exp₁.trajectory (i.cast hN₁.symm) t = exp₀.trajectory (i.cast hN₀.symm) t) :
    r = 1 := by
  rw [isGravityStructure_def] at hgrav
  rcases hgrav with ⟨_, hAL', hML', hAT', hMT', hAM', hMM', hAV', hMV', hAA', hATv', hMTv',
    hATs', _, _, hM', _, _, _, _, M', _, _, hMass', hExp'⟩
  let _ := hAL'; let _ := hML'; let _ := hAT'; let _ := hMT'; let _ := hAM'; let _ := hMM'
  let _ := hAV'; let _ := hMV'; let _ := hAA'; let _ := hATv'; let _ := hMTv'; let _ := hATs'
  rw [matchesGravVecPos_def] at hM'
  have hf1' : (M'.mass p₀).1 = uℳ := by
    rw [EchelonSentence.holds_def] at hf1
    change ofProd (ofPrin p₀, ofPrin uℳ) ∈ gravMassGraphProj.select σ at hf1
    rw [mem_gravMassGraphProj_select, hMass'] at hf1; exact hf1
  have hp1' : (M'.mass p₁).1 = m₁ := by
    rw [EchelonSentence.holds_def] at hp1
    change ofProd (ofPrin p₁, ofPrin m₁) ∈ gravMassGraphProj.select σ at hp1
    rw [mem_gravMassGraphProj_select, hMass'] at hp1; exact hp1
  have hm_rel : m₁ = r • uℳ := by
    rw [EchelonSentence.holds_def] at hf2
    change ofProd (ofAux r, ofProd (ofPrin uℳ, ofPrin m₁)) ∈ gravMSmulProj.select σ at hf2
    rw [mem_gravMSmulProj_select, hM'.2.1] at hf2; exact hf2
  have hexp0' : exp₀ ∈ M'.experiments := by
    rw [EchelonSentence.holds_def] at hf3
    change encodeGravExp exp₀ ∈ gravExpProj.select σ at hf3
    rw [gravExpProj_select, hExp', encodeGravExp_mem_image_experiments_iff M'] at hf3
    exact hf3
  have hexp1' : exp₁ ∈ M'.experiments := by
    rw [EchelonSentence.holds_def] at hp2
    change encodeGravExp exp₁ ∈ gravExpProj.select σ at hp2
    rw [gravExpProj_select, hExp', encodeGravExp_mem_image_experiments_iff M'] at hp2
    exact hp2
  exact eq_one_of_two_body_scaled_experiments M' hf1' hp1' hm_rel
    hexp0' hexp1' hN₀ hN₁ hp₀_1 hp₁_1 hI₀ hI₁ htraj

/-- **Genuine `ΣN`-level inconsistency of active exclusive mass scaling `(1, 1, μ)` (`μ ≠ 1`)**:
for `R := gravMassScalingReport M Γ p₀ uℳ mu`, both `R.toReport` and `leibnizReport g R.toReport`
are consistent with `gravitySpecies`, yet `(activeReport g R).toReport` is rejected by
`gravStructure M` and inconsistent with `gravitySpecies` across ALL structures `σ` of `ΣN`. -/
theorem gravitySpecies_active_massScaling_inconsistent
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) {mu : PosReal} (hmu : mu ≠ 1)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    {p₀ : Particles} {uℳ : ℳ} (hp₀ : (M.mass p₀).1 = uℳ) :
    let g := gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
      M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu
    let R := gravMassScalingReport M Γ p₀ uℳ mu
    ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        R.toReport ∧
      IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (leibnizReport g R.toReport) ∧
      ¬ ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravStructure M) (activeReport g R).toReport ∧
      ¬ IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (activeReport g R).toReport := by
  intro g R
  let exp0 := circularTwoBodyOrbit (A := A) (mathsfT := mathsfT)
    M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ p₀ p₀
  have hexp0 : exp0 ∈ M.experiments :=
    (hax exp0).mpr (satisfiesGravAxiom_circularTwoBodyOrbit
      M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ hΓ p₀ p₀)
  have hconfR : ModelConfirms gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      (gravStructure M) R.toReport := by
    rw [gravitySpecies_modelConfirms_gravStructure_iff, FramedReport.satisfiedBy_toReport]
    refine ⟨?_, ?_⟩ <;> simp [R, gravMassScalingReport, ObservationalReport.satisfiedBy_def,
      hp₀, exp0, hexp0]
  have hconsR : IsConsistentWith gravitySpecies (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      R.toReport := isConsistentWith_of_modelConfirms hconfR
  have hconsLeib := (gravitySpecies_leibniz_consistent_iff g R.toReport).mp hconsR
  let exp1 := transportGravExp (g 3) (g 6) (g 4) exp0
  have hg4 : ∀ a : A, g 4 a = a := fun a ↦ by
    simp [g, affineDilate_apply, one_smul]
  have hg6symm : ∀ t : mathsfT, (g 6).symm t = t := fun t ↦ by
    simp [g, affineDilate_symm_apply, one_smul]
  have hN₀ : exp0.numParticles = 2 := circularTwoBodyOrbit_numParticles _ _ _ _ _ _ _
  have hN₁ : exp1.numParticles = 2 := (transportGravExp_numParticles _ _ _ exp0).trans hN₀
  have hI₀ : exp0.timeDomain = Set.univ := circularTwoBodyOrbit_timeDomain _ _ _ _ _ _ _
  have hI₁ : exp1.timeDomain = Set.univ := by
    rw [transportGravExp_timeDomain, hI₀, Set.image_univ]; exact (g 6).surjective.range_eq
  have hp₀_1 : exp0.particles (Fin.cast hN₀.symm 1) = p₀ :=
    circularTwoBodyOrbit_particles _ _ _ _ _ _ _ 1
  have hp₁_1 : exp1.particles (Fin.cast hN₁.symm 1) = g 3 p₀ := by
    change (g 3) (exp0.particles (Fin.cast hN₀.symm 1)) = g 3 p₀
    exact congrArg (g 3) hp₀_1
  have htraj : ∀ i : Fin 2, ∀ t : mathsfT,
      exp1.trajectory (i.cast hN₁.symm) t = exp0.trajectory (i.cast hN₀.symm) t := fun i t ↦ by
    change (g 4) (exp0.trajectory (i.cast hN₀.symm) ((g 6).symm t)) = _
    rw [hg4, hg6symm]
  have hnotCons : ¬ IsConsistentWith gravitySpecies
      (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) (activeReport g R).toReport := by
    rw [isConsistentWith_def]; rintro ⟨σ, hgrav, hsat⟩
    rw [FramedReport.satisfiedBy_toReport, ObservationalReport.satisfiedBy_def,
      ObservationalReport.satisfiedBy_def] at hsat
    have hf1 := hsat.1 (gravMassSentence p₀ uℳ) List.mem_cons_self
    have hf2 := hsat.1 (gravMassRatioSentence mu.1 (mu.1 • uℳ) uℳ)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have hf3 := hsat.1 (gravExpSentence exp0)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hp1 := hsat.2 ((gravMassSentence p₀ uℳ).map g) (by
      change _ ∈ [(gravMassSentence p₀ uℳ).map g, (gravExpSentence exp0).map g]
      exact List.mem_cons_self)
    have hp2 := hsat.2 ((gravExpSentence exp0).map g) (by
      change _ ∈ [(gravMassSentence p₀ uℳ).map g, (gravExpSentence exp0).map g]
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    rw [gravMassSentence_map, show g 2 uℳ = mu.1 • uℳ by simp [g, smulEquiv_apply]] at hp1
    rw [gravExpSentence_map] at hp2
    rw [SpeciesOfStructure.axiomPred_def] at hgrav
    exact hmu (Subtype.ext (eq_one_of_isGravityStructure_active_report hgrav
      hf1 hf2 hp1 hf3 hp2 hN₀ hN₁ hp₀_1 hp₁_1 hI₀ hI₁ htraj))
  exact ⟨hconfR, hconsR, hconsLeib, fun hc ↦ hnotCons (isConsistentWith_of_modelConfirms hc),
    hnotCons⟩

end ExclusiveMassScaling

/-! ### Non-vacuous concrete witnesses on `canonicalNewtonianGravityModel` -/

section Witnesses

/-- Concrete mass-doubling witness on `canonicalNewtonianGravityModel` (`μ₁ = 1`, `μ = 2.3`,
`p = 2.3`, similarity automorphism `2³ · 2⁻² · 2⁻¹ = 1`). -/
theorem gravitySpecies_mass_doubling_witness :
    let B := gravityPrincipal ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ}
      (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ)
    let M := canonicalNewtonianGravityModel
    let two : PosReal := ⟨2, two_pos⟩
    let A₀ : Fin 3 → ℝ := 0; let t₀ : Fin 1 → ℝ := 0
    let g := gravitySimilarityAut M A₀ t₀ two two two (by norm_num [two, zpow_neg])
    let μ₁ : ℝ := 1; let μ : ℝ := 2.3
    let p : {m : ℝ // m ∈ posRay ℝ} := ⟨2.3, mem_posRay_iff.mpr (by norm_num)⟩
    let R := gravMassFramedReport (ℒ := ℝ) (𝒯 := ℝ) (A := Fin 3 → ℝ) (V := Fin 3 → ℝ)
      (mathsfT := Fin 1 → ℝ) (T := Fin 1 → ℝ) p (2.3 : ℝ) μ μ₁
    let R_act : FramedReport ohmAux B gravityScheme :=
      ⟨R.frame, ⟨fun | 2 => [g.1 2 μ] | 3 => [g.1 3 p] | _ => [], fun _ => [(4.6 : ℝ)],
        [(gravMassSentence p μ).map g.1, gravMassRatioSentence (4.6 : ℝ) (g.1 2 μ) μ₁]⟩⟩
    let R_pas : FramedReport ohmAux B gravityScheme :=
      ⟨leibnizReport (fun j ↦ (g.1 j).symm) R_act.frame,
        leibnizReport (fun j ↦ (g.1 j).symm) R_act.proper⟩
    IsGravityStructure B (gravStructure M) ∧
    (g.1 3 p).1 = (4.6 : ℝ) ∧ g.1 2 μ = (4.6 : ℝ) ∧ (g.1 2).symm μ₁ = (0.5 : ℝ) ∧
    ModelConfirms gravitySpecies B (gravStructure M) R.toReport ∧
    ModelConfirms gravitySpecies B (gravStructure M) (leibnizReport g.1 R.toReport) ∧
    ModelConfirms gravitySpecies B (gravStructure M) R_act.toReport ∧
    ModelConfirms gravitySpecies B (gravStructure M) R_pas.toReport ∧
    IsConsistentWith gravitySpecies B R.toReport ∧
    IsConsistentWith gravitySpecies B (leibnizReport g.1 R.toReport) ∧
    IsConsistentWith gravitySpecies B R_act.toReport ∧
    IsConsistentWith gravitySpecies B R_pas.toReport := by
  intro B M two A₀ t₀ g μ₁ μ p R R_act R_pas
  have hb := gravitySpecies_mass_doubling_bridge M A₀ t₀ p μ μ₁
  have hcond : (M.mass p).1 = μ ∧ μ = (2.3 : ℝ) • μ₁ := by
    refine ⟨by simp [M, p, μ], ?_⟩; dsimp only [μ, μ₁]; norm_num
  have hc := hb.1.mpr hcond
  have hcons := hb.2.2.2.2.2.2.2.2.2.2.2.2 hcond
  have hg3 : (g.1 3 p).1 = (4.6 : ℝ) := by
    have hmid : (g.1 3 p).1 = (M.mass (g.1 3 p)).1 := by
      simp [M, canonicalNewtonianGravityModel_mass]
    rw [hmid]
    simp only [g, gravitySimilarityAut_coe, gravityDilationEquiv_apply_3,
      mass_particleMassDilateEquiv]
    simp only [M, canonicalNewtonianGravityModel_mass, id_eq, two, p, smul_eq_mul]; norm_num
  exact ⟨gravStructure_mem_axiomPred M, hg3,
    by simp [g, two, μ, smulEquiv_apply]; norm_num,
    by simp [g, two, μ₁, smulEquiv_symm_apply]; norm_num,
    hc, hb.2.1.mp hc, hb.2.2.1.mp hc, hb.2.2.2.1.mp hc,
    hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2⟩

/-- Concrete Leibniz exclusive mass-scaling witness (`mu = 2`) on
`canonicalNewtonianGravityModel`. -/
theorem gravitySpecies_leibniz_massScaling_witness :
    let B := gravityPrincipal ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ}
      (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ)
    let M := canonicalNewtonianGravityModel
    let hP := isOneDimPosRay_posRay ℝ
    let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let mu : PosReal := ⟨2, two_pos⟩
    let huℳ' : (mu.1 • (1 : ℝ)) ∈ posRay ℝ := M.posRay_ℳ.smul_mem mu.2 hu
    let Γ := mechUnitMonomial hP hP hP hu hu hu gammaDim
    let Γ' := dilateGamma 1 1 mu Γ
    let p : {m : ℝ // m ∈ posRay ℝ} := ⟨1, hu⟩; let R_len : ℝ := 2
    let f := pureDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
      (Fin 1 → ℝ) (Fin 1 → ℝ) 1 1 mu
    let R := (gravMassFramedReport (ℒ := ℝ) (𝒯 := ℝ) (A := Fin 3 → ℝ) (V := Fin 3 → ℝ)
      (mathsfT := Fin 1 → ℝ) (T := Fin 1 → ℝ) p 1 1 1).toReport
    gravityScheme.map f (gravStructure M) = gravStructure (dilateModel M 1 1 mu) ∧
    ModelConfirms gravitySpecies B (gravStructure M) R ∧
    ModelConfirms gravitySpecies B
      (gravStructure (dilateModel M 1 1 mu)) (leibnizReport f R) ∧
    IsConsistentWith gravitySpecies B (leibnizReport f R) ∧
    (gravMassRatioSentence (ℒ := ℝ) (𝒯 := ℝ) (Particles := {m : ℝ // m ∈ posRay ℝ})
      (A := Fin 3 → ℝ) (V := Fin 3 → ℝ) (mathsfT := Fin 1 → ℝ) (T := Fin 1 → ℝ)
      (1 : ℝ) (f 2 1) (f 2 1)).Holds (gravStructure (dilateModel M 1 1 mu)) ∧
    Γ' = (2 : ℝ)⁻¹ • Γ ∧
    mechRayRatio hP hP hP hu hu huℳ' Γ' = 1 ∧
    rayRatio hP huℳ' ((dilateModel M 1 1 mu).mass p).1 = 1 ∧
    escapeVelocity hP hP hP Γ' ((dilateModel M 1 1 mu).mass p).1 R_len =
      escapeVelocity hP hP hP Γ (M.mass p).1 R_len := by
  intro B M hP hu mu huℳ' Γ Γ' p R_len f R
  have hax' : ∀ exp, exp ∈ (dilateModel M 1 1 mu).experiments ↔
      SatisfiesGravAxiom (dilateModel M 1 1 mu).spaceMetric (dilateModel M 1 1 mu).timeMetric
        (dilateModel M 1 1 mu).posRay_ℳ (dilateModel M 1 1 mu).mass Γ' exp := fun exp ↦ by
    dsimp only [Γ']
    simp only [dilateModel_experiments, dilateModel_spaceMetric, dilateModel_timeMetric,
      dilateModel_mass, satisfiesGravAxiom_dilateIso_iff]
    exact canonicalNewtonianGravityModel_mem_experiments exp
  have hL := gravitySpecies_leibniz_exclusive_massScaling M mu R
    (mechUnitMonomial_mem hP hP hP hu hu hu gammaDim)
    canonicalNewtonianGravityModel_mem_experiments hax' hu hu hu p
    (mem_posRay_iff.mpr (by norm_num : (0 : ℝ) < R_len))
  have hc : ModelConfirms gravitySpecies B (gravStructure M) R := by
    rw [gravitySpecies_modelConfirms_gravStructure_iff,
      gravMassFramedReport_satisfiedBy_gravStructure]
    exact ⟨by simp [M, p], (one_smul ℝ (1 : ℝ)).symm⟩
  have hγ1 : mechRayRatio hP hP hP hu hu hu Γ = 1 :=
    rayRatio_self (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos hP hP hP) gammaDim) _
  have hm1 : rayRatio hP hu (M.mass p).1 = 1 := by
    rw [canonicalNewtonianGravityModel_mass]; exact rayRatio_self hP hu
  exact ⟨hL.1, hc, hL.2.1.mp hc, hL.2.2.1.mp (isConsistentWith_of_modelConfirms hc),
    hL.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1.trans hγ1, hL.2.2.2.2.1.trans hm1,
    hL.2.2.2.2.2.2.2⟩

/-- Concrete impossibility and `ΣN`-inconsistency witness (`mu = 2`) for active exclusive mass
scaling on `canonicalNewtonianGravityModel`. -/
theorem gravitySpecies_active_massScaling_impossible_witness :
    let B := gravityPrincipal ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ}
      (Fin 3 → ℝ) (Fin 3 → ℝ) (Fin 1 → ℝ) (Fin 1 → ℝ)
    let M := canonicalNewtonianGravityModel
    let hP := isOneDimPosRay_posRay ℝ
    let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let A₀ : Fin 3 → ℝ := 0; let t₀ : Fin 1 → ℝ := 0; let mu : PosReal := ⟨2, two_pos⟩
    let Γ := mechUnitMonomial hP hP hP hu hu hu gammaDim
    let p₀ : {m : ℝ // m ∈ posRay ℝ} := ⟨1, hu⟩; let R_len : ℝ := 2
    let g := gravityDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
      (Fin 1 → ℝ) (Fin 1 → ℝ) M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu
    let R := gravMassScalingReport M Γ p₀ (1 : ℝ) mu
    gravityScheme.map g (gravStructure M) ≠ gravStructure M ∧
    (¬ ∃ f : AutGroup ohmAux B gravityScheme (gravStructure M), f.1 = g) ∧
    (∀ Γ', (∀ exp, encodeGravExp (B := B) exp ∈
        toSet (gravExpPart (gravStructure M)) ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric hP M.mass Γ' exp) → Γ' = Γ) ∧
    rayRatio hP hu (mu.1 • (M.mass p₀).1) = 2 ∧
    escapeVelocity hP hP hP Γ (mu.1 • (M.mass p₀).1) R_len =
      Real.sqrt 2 • escapeVelocity hP hP hP Γ (M.mass p₀).1 R_len ∧
    escapeVelocity hP hP hP Γ (mu.1 • (M.mass p₀).1) R_len ≠
      escapeVelocity hP hP hP Γ (M.mass p₀).1 R_len ∧
    ModelConfirms gravitySpecies B (gravStructure M) R.toReport ∧
    IsConsistentWith gravitySpecies B R.toReport ∧
    IsConsistentWith gravitySpecies B (leibnizReport g R.toReport) ∧
    ¬ ModelConfirms gravitySpecies B (gravStructure M) (activeReport g R).toReport ∧
    ¬ IsConsistentWith gravitySpecies B (activeReport g R).toReport := by
  intro B M hP hu A₀ t₀ mu Γ p₀ R_len g R
  have hmu : mu ≠ 1 := fun h ↦ by
    have hval : (2 : ℝ) = 1 := Subtype.ext_iff.mp h; norm_num at hval
  have hΓ := mechUnitMonomial_mem hP hP hP hu hu hu gammaDim
  have himp := gravitySpecies_active_exclusive_massScaling_impossible M A₀ t₀ hmu hΓ
    canonicalNewtonianGravityModel_mem_experiments hu p₀
    (mem_posRay_iff.mpr (by norm_num : (0 : ℝ) < R_len))
  have hinc := gravitySpecies_active_massScaling_inconsistent M A₀ t₀ hmu hΓ
    canonicalNewtonianGravityModel_mem_experiments (p₀ := p₀) (uℳ := 1) (by simp [M, p₀])
  have hm2 : rayRatio hP hu (mu.1 • (M.mass p₀).1) = 2 := by
    rw [himp.2.2.1, canonicalNewtonianGravityModel_mass,
      show (id p₀ : {m : ℝ // m ∈ posRay ℝ}).1 = 1 from rfl, rayRatio_self hP hu]; norm_num
  exact ⟨himp.1.1, himp.1.2, himp.2.1, hm2, himp.2.2.2.1, himp.2.2.2.2,
    hinc.1, hinc.2.1, hinc.2.2.1, hinc.2.2.2.1, hinc.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2404_19305
