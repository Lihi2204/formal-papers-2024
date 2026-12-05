module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2404_19305.NewtonianGravity
public import Papers.arxiv_2404_19305.SpeciesOfStructure

/-!
# Echelon Scheme and Structure Predicate for Newtonian Gravitation `ΣN`

Defines the principal base set tuple `gravityPrincipal`, the echelon construction scheme
`gravityScheme` (`τ_N`), component projections, canonical set decoders, experiment encodings
`encodeGravExp` and `transportGravExp`, component transport lemmas, and the structure predicate
`IsGravityStructure` (`α_N`) for the Bourbaki species of structure `ΣN` of Newtonian gravitation
from Sections 5.1–5.3 (`SSPDRevision.tex`, `arXiv:2404.19305v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.gravityPrincipal` and `Papers.arxiv_2404_19305.gravityScheme`:
  principal base sets `⟨ℒ, 𝒯, ℳ, 𝖯, 𝖠, V, 𝖳, T⟩` and echelon construction scheme `τ_N`.
* `Papers.arxiv_2404_19305.gravRealPart` through `Papers.arxiv_2404_19305.gravExpPart`:
  reducible component projections of a `gravityScheme` structure.
* `Papers.arxiv_2404_19305.gravCanonReal`, `Papers.arxiv_2404_19305.gravVecPosSet`,
  `Papers.arxiv_2404_19305.gravTorsorSet`, `Papers.arxiv_2404_19305.gravInnerSet`,
  `Papers.arxiv_2404_19305.gravMassSet`, `Papers.arxiv_2404_19305.encodeGravExp`, and
  `Papers.arxiv_2404_19305.transportGravExp`: canonical real structure, set decoders, and
  experiment encoding and transport.
* `Papers.arxiv_2404_19305.MatchesGravVecPos`, `Papers.arxiv_2404_19305.MatchesGravVecOps`,
  `Papers.arxiv_2404_19305.MatchesGravInner`, and
  `Papers.arxiv_2404_19305.IsGravityStructure`: compatibility predicates and the axiom
  predicate `α_N` of `ΣN`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u v w

open Module TensorProduct
open EchelonScheme (ofAux ofPrin ofProd ofSet toProd toSet)

/-! ### Principal base sets and echelon scheme for `ΣN` -/

/-- Principal base set family `B = ⟨ℒ, 𝒯, ℳ, 𝖯, 𝖠, V, 𝖳, T⟩` (`Fin 8 → Type v`) for `ΣN`. -/
@[expose, reducible]
def gravityPrincipal (ℒ 𝒯 ℳ Particles A V mathsfT T : Type v) : Fin 8 → Type v
  | 0 => ℒ | 1 => 𝒯 | 2 => ℳ | 3 => Particles | 4 => A | 5 => V | 6 => mathsfT | 7 => T

/-- Auxiliary scheme `τ_ℝ` on `A₀ = ℝ` encoding `(ℝ_{>0}, +, ·)` for `a = 1, b = 8`. -/
@[expose, reducible]
def gravRealRelScheme : EchelonScheme 1 8 :=
  (EchelonScheme.power (.aux 0)).prod
    ((EchelonScheme.power (.prod (.aux 0) (.prod (.aux 0) (.aux 0)))).prod
      (EchelonScheme.power (.prod (.aux 0) (.prod (.aux 0) (.aux 0)))))

/-- Echelon scheme for a real vector space with positive ray `(W_{>0}, +, ·)` on `B j`. -/
@[expose, reducible]
def gravVecPosScheme (j : Fin 8) : EchelonScheme 1 8 :=
  (EchelonScheme.power (.prin j)).prod
    ((EchelonScheme.power (.prod (.prin j) (.prod (.prin j) (.prin j)))).prod
      (EchelonScheme.power (.prod (.aux 0) (.prod (.prin j) (.prin j)))))

/-- Echelon scheme `(+, ·)` for a real vector space structure on `B j`. -/
@[expose, reducible]
def gravVecOpsScheme (j : Fin 8) : EchelonScheme 1 8 :=
  (EchelonScheme.power (.prod (.prin j) (.prod (.prin j) (.prin j)))).prod
    (EchelonScheme.power (.prod (.aux 0) (.prod (.prin j) (.prin j))))

/-- Echelon scheme for an affine torsor operation `+ᵥ : B jV × B jA → B jA`. -/
@[expose, reducible]
def gravTorsorScheme (jV jA : Fin 8) : EchelonScheme 1 8 :=
  EchelonScheme.power (.prod (.prin jV) (.prod (.prin jA) (.prin jA)))

/-- Echelon scheme for a scalar product `⟨·, ·⟩ : B jV × B jV → B jS × B jS` encoded as a
bilinear-coordinate subset of `(B jV × B jV) × (B jS × B jS)`. -/
@[expose, reducible]
def gravInnerScheme (jV jS : Fin 8) : EchelonScheme 1 8 :=
  EchelonScheme.power (.prod (.prod (.prin jV) (.prin jV)) (.prod (.prin jS) (.prin jS)))

/-- Echelon scheme `𝒫(𝖯 × ℳ)` for the mass assignment `m : 𝖯 → ℳ`. -/
@[expose, reducible]
def gravMassScheme : EchelonScheme 1 8 := EchelonScheme.power (.prod (.prin 3) (.prin 2))

/-- Echelon scheme encoding a gravitational experiment `(N, P, I, x)` via
`ℕ_ℝ × 𝒫(ℝ × 𝖯) × 𝒫(𝖳) × 𝒫(ℝ × 𝖳 × 𝖠)`. -/
@[expose, reducible]
def gravExpItemScheme : EchelonScheme 1 8 :=
  (EchelonScheme.aux 0).prod ((EchelonScheme.power (.prod (.aux 0) (.prin 3))).prod
    ((EchelonScheme.power (.prin 6)).prod
      (EchelonScheme.power (.prod (.aux 0) (.prod (.prin 6) (.prin 4))))))

/-- Echelon scheme `𝒫(gravExpItemScheme)` for the set `𝐗` of gravitational experiments. -/
@[expose, reducible]
def gravExpSetScheme : EchelonScheme 1 8 := EchelonScheme.power gravExpItemScheme

/-- Complete echelon construction scheme `τ_N` for Newtonian gravitation `ΣN` over
`A = ![ℝ]` and `B = ⟨ℒ, 𝒯, ℳ, 𝖯, 𝖠, V, 𝖳, T⟩`. -/
@[expose, reducible]
def gravityScheme : EchelonScheme 1 8 :=
  gravRealRelScheme.prod ((gravVecPosScheme 0).prod ((gravVecPosScheme 1).prod
    ((gravVecPosScheme 2).prod ((gravVecOpsScheme 5).prod ((gravTorsorScheme 5 4).prod
      ((gravInnerScheme 5 0).prod ((gravVecOpsScheme 7).prod ((gravTorsorScheme 7 6).prod
        ((gravInnerScheme 7 1).prod (gravMassScheme.prod gravExpSetScheme))))))))))

/-! ### Component projections and canonical encodings -/

/-- Second projection on a product echelon evaluation for `a = 1, b = 8`. -/
abbrev gravCdr {s₁ s₂ : EchelonScheme 1 8} {B : Fin 8 → Type v}
    (x : (s₁.prod s₂).eval ohmAux B) : s₂.eval ohmAux B := (toProd x).2

/-- Threefold right projection on nested product echelon evaluations. -/
abbrev gravCdr3 {s₁ s₂ s₃ s₄ : EchelonScheme 1 8} {B : Fin 8 → Type v}
    (x : (s₁.prod (s₂.prod (s₃.prod s₄))).eval ohmAux B) : s₄.eval ohmAux B :=
  gravCdr (gravCdr (gravCdr x))

/-- Auxiliary real structure component of a `gravityScheme` element. -/
@[expose, reducible]
def gravRealPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) := (toProd σ).1

/-- Length-ray vector space component of a `gravityScheme` element. -/
@[expose, reducible]
def gravLPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr σ)).1

/-- Time-ray vector space component of a `gravityScheme` element. -/
@[expose, reducible]
def gravTPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr σ))).1

/-- Mass-ray vector space component of a `gravityScheme` element. -/
@[expose, reducible]
def gravMPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr3 σ)).1

/-- Spatial translation vector space component of a `gravityScheme` element. -/
@[expose, reducible]
def gravVPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr3 σ))).1

/-- Spatial affine torsor component of a `gravityScheme` element. -/
@[expose, reducible]
def gravATorsorPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr (gravCdr3 σ)))).1

/-- Spatial scalar product component of a `gravityScheme` element. -/
@[expose, reducible]
def gravVInnerPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr3 (gravCdr3 σ))).1

/-- Temporal translation vector space component of a `gravityScheme` element. -/
@[expose, reducible]
def gravTVecPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr3 (gravCdr3 σ)))).1

/-- Temporal affine torsor component of a `gravityScheme` element. -/
@[expose, reducible]
def gravTTorsorPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr (gravCdr3 (gravCdr3 σ))))).1

/-- Temporal scalar product component of a `gravityScheme` element. -/
@[expose, reducible]
def gravTInnerPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr3 (gravCdr3 (gravCdr3 σ)))).1

/-- Particle mass assignment component of a `gravityScheme` element. -/
@[expose, reducible]
def gravMassPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  (toProd (gravCdr (gravCdr3 (gravCdr3 (gravCdr3 σ))))).1

/-- Gravitational experiments component of a `gravityScheme` element. -/
@[expose, reducible]
def gravExpPart {B : Fin 8 → Type v} (σ : gravityScheme.eval ohmAux B) :=
  gravCdr (gravCdr (gravCdr3 (gravCdr3 (gravCdr3 σ))))

/-- Canonical auxiliary real structure `σ_ℝ = (ℝ_{>0}, +, ·)` for `a = 1, b = 8`. -/
@[expose] def gravCanonReal {B : Fin 8 → Type v} : gravRealRelScheme.eval ohmAux B :=
  ofProd (ofSet {x | 0 < x.down}, ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
    ofSet {p | p.2.2.down = p.1.down * p.2.1.down}))

/-- Definitional unfolding of `gravCanonReal`. -/
theorem gravCanonReal_def {B : Fin 8 → Type v} :
    (gravCanonReal (B := B)) =
      (ofProd (ofSet {x | 0 < x.down}, ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
        ofSet {p | p.2.2.down = p.1.down * p.2.1.down})) : gravRealRelScheme.eval ohmAux B) :=
  rfl

/-- Positive ray subset `W_{>0} ⊆ B j` decoded from a `gravVecPosScheme j` component. -/
@[expose, reducible] def gravVecPosSet {j : Fin 8} {B : Fin 8 → Type v}
    (σj : (gravVecPosScheme j).eval ohmAux B) : Set (B j) :=
  {w | ofPrin w ∈ toSet (toProd σj).1}

/-- Addition graph subset decoded from a `gravVecPosScheme j` component. -/
@[expose, reducible] def gravVecPosAddSet {j : Fin 8} {B : Fin 8 → Type v}
    (σj : (gravVecPosScheme j).eval ohmAux B) : Set (B j × B j × B j) :=
  {p | ofProd (ofPrin p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd (toProd σj).2).1}

/-- Scalar multiplication graph subset decoded from a `gravVecPosScheme j` component. -/
@[expose, reducible] def gravVecPosSmulSet {j : Fin 8} {B : Fin 8 → Type v}
    (σj : (gravVecPosScheme j).eval ohmAux B) : Set (ℝ × B j × B j) :=
  {p | ofProd (ofAux p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd (toProd σj).2).2}

/-- Addition graph subset decoded from a `gravVecOpsScheme j` component. -/
@[expose, reducible] def gravVecOpsAddSet {j : Fin 8} {B : Fin 8 → Type v}
    (σj : (gravVecOpsScheme j).eval ohmAux B) : Set (B j × B j × B j) :=
  {p | ofProd (ofPrin p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd σj).1}

/-- Scalar multiplication graph subset decoded from a `gravVecOpsScheme j` component. -/
@[expose, reducible] def gravVecOpsSmulSet {j : Fin 8} {B : Fin 8 → Type v}
    (σj : (gravVecOpsScheme j).eval ohmAux B) : Set (ℝ × B j × B j) :=
  {p | ofProd (ofAux p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd σj).2}

/-- Torsor `+ᵥ` graph subset decoded from a `gravTorsorScheme jV jA` component. -/
@[expose, reducible] def gravTorsorSet {jV jA : Fin 8} {B : Fin 8 → Type v}
    (σT : (gravTorsorScheme jV jA).eval ohmAux B) : Set (B jV × B jA × B jA) :=
  {p | ofProd (ofPrin p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet σT}

/-- Scalar-product relation decoded from a `gravInnerScheme jV jS` component. -/
@[expose, reducible] def gravInnerSet {jV jS : Fin 8} {B : Fin 8 → Type v}
    (σI : (gravInnerScheme jV jS).eval ohmAux B) : Set ((B jV × B jV) × (B jS × B jS)) :=
  {p | ofProd (ofProd (ofPrin p.1.1, ofPrin p.1.2), ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈
    toSet σI}

/-- Mass graph subset decoded from `gravMassScheme`. -/
@[expose, reducible] def gravMassSet {B : Fin 8 → Type v} (σm : gravMassScheme.eval ohmAux B) :
    Set (B 3 × B 2) :=
  {p | ofProd (ofPrin p.1, ofPrin p.2) ∈ toSet σm}

/-- Encode a `GravitationalExperiment (B 3) (B 6) (B 4)` into `gravExpItemScheme`. -/
@[expose] def encodeGravExp {B : Fin 8 → Type v}
    (exp : GravitationalExperiment (B 3) (B 6) (B 4)) : gravExpItemScheme.eval ohmAux B :=
  let sP : Set ((EchelonScheme.prod (.aux 0) (.prin 3)).eval ohmAux B) :=
    {p | ∃ i : Fin exp.numParticles, p.1.down = (i : ℝ) ∧ p.2.down = exp.particles i}
  let sI : Set ((EchelonScheme.prin 6).eval ohmAux B) := {t | t.down ∈ exp.timeDomain}
  let sX : Set ((EchelonScheme.prod (.aux 0) (.prod (.prin 6) (.prin 4))).eval ohmAux B) :=
    {q | ∃ i : Fin exp.numParticles, q.1.down = (i : ℝ) ∧ q.2.1.down ∈ exp.timeDomain ∧
      q.2.2.down = exp.trajectory i q.2.1.down}
  ofProd (ofAux (exp.numParticles : ℝ), ofProd (ofSet sP, ofProd (ofSet sI, ofSet sX)))

/-- Definitional unfolding of `encodeGravExp`. -/
theorem encodeGravExp_def {B : Fin 8 → Type v}
    (exp : GravitationalExperiment (B 3) (B 6) (B 4)) :
    encodeGravExp exp =
      (ofProd (ofAux (exp.numParticles : ℝ),
        ofProd (ofSet {p | ∃ i : Fin exp.numParticles,
            p.1.down = (i : ℝ) ∧ p.2.down = exp.particles i},
          ofProd (ofSet {t | t.down ∈ exp.timeDomain},
            ofSet {q | ∃ i : Fin exp.numParticles, q.1.down = (i : ℝ) ∧
              q.2.1.down ∈ exp.timeDomain ∧ q.2.2.down = exp.trajectory i q.2.1.down}))) :
        gravExpItemScheme.eval ohmAux B) :=
  rfl

/-- Transport a `GravitationalExperiment` along particle, time, and space bijections. -/
@[expose] def transportGravExp {P T A P' T' A' : Type*} (eP : P ≃ P') (eT : T ≃ T')
    (eA : A ≃ A') (exp : GravitationalExperiment P T A) :
    GravitationalExperiment P' T' A' where
  numParticles := exp.numParticles
  particles i := eP (exp.particles i)
  timeDomain := eT '' exp.timeDomain
  trajectory i t' := eA (exp.trajectory i (eT.symm t'))

/-- Definitional unfolding of `transportGravExp`. -/
theorem transportGravExp_def {P T A P' T' A' : Type*} (eP : P ≃ P') (eT : T ≃ T')
    (eA : A ≃ A') (exp : GravitationalExperiment P T A) :
    transportGravExp eP eT eA exp =
      ⟨exp.numParticles, fun i ↦ eP (exp.particles i), eT '' exp.timeDomain,
        fun i t' ↦ eA (exp.trajectory i (eT.symm t'))⟩ :=
  rfl

/-- Particle count of a transported gravitational experiment. -/
@[simp] theorem transportGravExp_numParticles {P T A P' T' A' : Type*} (eP : P ≃ P')
    (eT : T ≃ T') (eA : A ≃ A') (exp : GravitationalExperiment P T A) :
    (transportGravExp eP eT eA exp).numParticles = exp.numParticles :=
  rfl

/-- Particle labeling of a transported gravitational experiment. -/
@[simp] theorem transportGravExp_particles {P T A P' T' A' : Type*} (eP : P ≃ P')
    (eT : T ≃ T') (eA : A ≃ A') (exp : GravitationalExperiment P T A) (i : Fin exp.numParticles) :
    (transportGravExp eP eT eA exp).particles i = eP (exp.particles i) :=
  rfl

/-- Time domain of a transported gravitational experiment. -/
@[simp] theorem transportGravExp_timeDomain {P T A P' T' A' : Type*} (eP : P ≃ P')
    (eT : T ≃ T') (eA : A ≃ A') (exp : GravitationalExperiment P T A) :
    (transportGravExp eP eT eA exp).timeDomain = eT '' exp.timeDomain :=
  rfl

/-- Trajectory of a transported gravitational experiment. -/
@[simp] theorem transportGravExp_trajectory {P T A P' T' A' : Type*} (eP : P ≃ P')
    (eT : T ≃ T') (eA : A ≃ A') (exp : GravitationalExperiment P T A) (i : Fin exp.numParticles)
    (t' : T') :
    (transportGravExp eP eT eA exp).trajectory i t' = eA (exp.trajectory i (eT.symm t')) :=
  rfl

/-! ### Component transport lemmas -/

/-- A linear equivalence maps a one-dimensional positive ray onto a one-dimensional positive ray. -/
theorem isOneDimPosRay_image_linearEquiv' {W : Type u} {W' : Type w}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (e : W ≃ₗ[ℝ] W') {P : Set W} (hP : IsOneDimPosRay P) : IsOneDimPosRay (e '' P) := by
  obtain ⟨g, hgP, hg0, hgen⟩ := hP.exists_generator
  refine ⟨by rw [← LinearEquiv.finrank_eq e, hP.finrank_eq_one], e g, ⟨g, hgP, rfl⟩,
    fun h0 ↦ hg0 (e.injective (by simpa using h0)), fun w' ↦ ⟨fun ⟨w, hw, hw'⟩ ↦
      let ⟨c, hc, h⟩ := (hgen w).mp hw; ⟨c, hc, hw' ▸ h ▸ map_smul e c g⟩,
      fun ⟨c, hc, hw'⟩ ↦ ⟨c • g, (hgen _).mpr ⟨c, hc, rfl⟩, by rw [map_smul, ← hw']⟩⟩⟩

/-- Transport along any 8-tuple of bijections preserves `gravCanonReal`. -/
theorem gravRealScheme_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w} (f : ∀ j, B j ≃ B' j) :
    gravRealRelScheme.map f (gravCanonReal (B := B)) = gravCanonReal (B := B') := by
  refine Prod.ext (Set.ext fun _ ↦ ?_) (Prod.ext (Set.ext fun _ ↦ ?_) (Set.ext fun _ ↦ ?_)) <;>
    exact (EchelonScheme.mem_toSet_map _ f _ _).trans Iff.rfl

/-- Transport of the decoded positive-ray subset under `gravVecPosScheme`. -/
theorem gravVecPosSet_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w}
    (f : ∀ k, B k ≃ B' k) (j : Fin 8) (σj : (gravVecPosScheme j).eval ohmAux B) :
    gravVecPosSet ((gravVecPosScheme j).map f σj) = f j '' gravVecPosSet σj := by
  ext w'; change ofPrin w' ∈ toSet ((EchelonScheme.power (.prin j)).map f (toProd σj).1) ↔ _
  rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm, EchelonScheme.map_ofPrin]
  exact ⟨fun hw ↦ ⟨_, hw, (f j).apply_symm_apply _⟩,
    fun ⟨_, hw, h⟩ ↦ by rwa [← h, (f j).symm_apply_apply]⟩

/-- Transport of vector space addition and scalar-multiplication graphs under `gravVecOpsScheme`. -/
theorem gravVecOps_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w}
    (f : ∀ k, B k ≃ B' k) (j : Fin 8) [AddCommGroup (B j)] [Module ℝ (B j)]
    [AddCommGroup (B' j)] [Module ℝ (B' j)] (e : B j ≃ₗ[ℝ] B' j) (he : ∀ x, e x = f j x)
    {σj : (gravVecOpsScheme j).eval ohmAux B}
    (ha : gravVecOpsAddSet σj = {p | p.2.2 = p.1 + p.2.1})
    (hs : gravVecOpsSmulSet σj = {p | p.2.2 = p.1 • p.2.1}) :
    gravVecOpsAddSet ((gravVecOpsScheme j).map f σj) = {p | p.2.2 = p.1 + p.2.1} ∧
      gravVecOpsSmulSet ((gravVecOpsScheme j).map f σj) = {p | p.2.2 = p.1 • p.2.1} := by
  have hsymm : ∀ x', e.symm x' = (f j).symm x' :=
    fun x' ↦ e.injective (by rw [e.apply_symm_apply, he, (f j).apply_symm_apply])
  refine ⟨Set.ext fun ⟨x, y, z⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_,
    Set.ext fun ⟨c, x, z⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_⟩
  · change ((f j).symm x, (f j).symm y, (f j).symm z) ∈ gravVecOpsAddSet σj ↔ _
    rw [ha]; simp [← hsymm, ← map_add]
  · change (c, (f j).symm x, (f j).symm z) ∈ gravVecOpsSmulSet σj ↔ _
    rw [hs]; simp [← hsymm, ← map_smul]

/-- Transport of vector space operations and positive-ray property under `gravVecPosScheme`. -/
theorem gravVecPos_ops_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w}
    (f : ∀ k, B k ≃ B' k) (j : Fin 8) [AddCommGroup (B j)] [Module ℝ (B j)]
    [AddCommGroup (B' j)] [Module ℝ (B' j)] (e : B j ≃ₗ[ℝ] B' j) (he : ∀ x, e x = f j x)
    {σj : (gravVecPosScheme j).eval ohmAux B}
    (ha : gravVecPosAddSet σj = {p | p.2.2 = p.1 + p.2.1})
    (hs : gravVecPosSmulSet σj = {p | p.2.2 = p.1 • p.2.1})
    (hp : IsOneDimPosRay (gravVecPosSet σj)) :
    gravVecPosAddSet ((gravVecPosScheme j).map f σj) = {p | p.2.2 = p.1 + p.2.1} ∧
      gravVecPosSmulSet ((gravVecPosScheme j).map f σj) = {p | p.2.2 = p.1 • p.2.1} ∧
      IsOneDimPosRay (gravVecPosSet ((gravVecPosScheme j).map f σj)) := by
  have hops := gravVecOps_map f j e he (σj := (toProd σj).2) ha hs
  refine ⟨hops.1, hops.2, ?_⟩
  rw [gravVecPosSet_map, show f j '' gravVecPosSet σj = e '' gravVecPosSet σj by ext w; simp [he]]
  exact isOneDimPosRay_image_linearEquiv' e hp

/-- Transporting an encoded gravitational experiment commutes with `encodeGravExp`. -/
theorem encodeGravExp_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w}
    (f : ∀ j, B j ≃ B' j) (exp : GravitationalExperiment (B 3) (B 6) (B 4)) :
    gravExpItemScheme.map f (encodeGravExp exp) =
      encodeGravExp (transportGravExp (f 3) (f 6) (f 4) exp) := by
  rw [encodeGravExp_def, encodeGravExp_def]
  simp only [EchelonScheme.map_ofProd, EchelonScheme.map_ofAux, EchelonScheme.map_ofSet,
    transportGravExp_numParticles, transportGravExp_particles,
    transportGravExp_timeDomain, transportGravExp_trajectory]
  refine congrArg ofProd (Prod.ext rfl (congrArg ofProd (Prod.ext
    (congrArg ofSet (Set.ext fun ⟨⟨r⟩, ⟨p'⟩⟩ ↦ ?_))
    (congrArg ofProd (Prod.ext (congrArg ofSet (Set.ext fun ⟨t'⟩ ↦ ?_))
      (congrArg ofSet (Set.ext fun ⟨⟨r⟩, ⟨t'⟩, ⟨a'⟩⟩ ↦ ?_)))))))
  · refine ⟨?_, fun ⟨i, hr, hp⟩ ↦ ⟨(ofAux (i : ℝ), ofPrin (exp.particles i)),
      ⟨i, rfl, rfl⟩, Prod.ext (congrArg ULift.up hr.symm) (congrArg ULift.up hp.symm)⟩⟩
    rintro ⟨⟨⟨r₀⟩, ⟨p₀⟩⟩, ⟨i, hr0, hp0⟩, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨i, (congrArg ULift.down h1).symm.trans hr0,
      (EchelonScheme.ofPrin_injective h2).symm.trans (congrArg (f 3) hp0)⟩
  · exact ⟨fun ⟨⟨t₀⟩, ht0, h⟩ ↦ ⟨t₀, ht0, EchelonScheme.ofPrin_injective h⟩,
      fun ⟨t₀, ht0, ht⟩ ↦ ⟨ofPrin t₀, ht0, congrArg ULift.up ht⟩⟩
  · refine ⟨?_, fun ⟨i, hr, ⟨t₀, ht0, ht⟩, ha⟩ ↦
      ⟨(ofAux (i : ℝ), ofPrin t₀, ofPrin (exp.trajectory i t₀)), ⟨i, rfl, ht0, rfl⟩,
        Prod.ext (congrArg ULift.up hr.symm) (Prod.ext (congrArg ULift.up ht) (congrArg ULift.up
          (by dsimp only at ht ha; rw [← ht, (f 6).symm_apply_apply] at ha; exact ha.symm)))⟩⟩
    rintro ⟨⟨⟨r₀⟩, ⟨t₀⟩, ⟨a₀⟩⟩, ⟨i, hr0, ht0, ha0⟩, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h21, h22⟩ := Prod.mk.inj h2
    obtain rfl : f 6 t₀ = t' := EchelonScheme.ofPrin_injective h21
    obtain rfl : f 4 a₀ = a' := EchelonScheme.ofPrin_injective h22
    exact ⟨i, (congrArg ULift.down h1).symm.trans hr0, ⟨t₀, ht0, rfl⟩, by
      dsimp only at ha0 ⊢; rw [ha0, (f 6).symm_apply_apply]⟩

/-! ### Component compatibility predicates and `IsGravityStructure` -/

/-- Compatibility of `[AddCommGroup (B j)] [Module ℝ (B j)]` and `IsOneDimPosRay` with a
`gravVecPosScheme j` structural component. -/
def MatchesGravVecPos {j : Fin 8} {B : Fin 8 → Type v} [AddCommGroup (B j)] [Module ℝ (B j)]
    (σj : (gravVecPosScheme j).eval ohmAux B) : Prop :=
  gravVecPosAddSet σj = {p | p.2.2 = p.1 + p.2.1} ∧
  gravVecPosSmulSet σj = {p | p.2.2 = p.1 • p.2.1} ∧
  IsOneDimPosRay (gravVecPosSet σj)

/-- Definitional unfolding of `MatchesGravVecPos`. -/
theorem matchesGravVecPos_def {j : Fin 8} {B : Fin 8 → Type v} [AddCommGroup (B j)]
    [Module ℝ (B j)] (σj : (gravVecPosScheme j).eval ohmAux B) :
    MatchesGravVecPos σj ↔
      gravVecPosAddSet σj = {p | p.2.2 = p.1 + p.2.1} ∧
      gravVecPosSmulSet σj = {p | p.2.2 = p.1 • p.2.1} ∧
      IsOneDimPosRay (gravVecPosSet σj) :=
  Iff.rfl

/-- Compatibility of `[AddCommGroup (B j)] [Module ℝ (B j)]` with a `gravVecOpsScheme j`
component. -/
def MatchesGravVecOps {j : Fin 8} {B : Fin 8 → Type v} [AddCommGroup (B j)] [Module ℝ (B j)]
    (σj : (gravVecOpsScheme j).eval ohmAux B) : Prop :=
  gravVecOpsAddSet σj = {p | p.2.2 = p.1 + p.2.1} ∧
  gravVecOpsSmulSet σj = {p | p.2.2 = p.1 • p.2.1}

/-- Definitional unfolding of `MatchesGravVecOps`. -/
theorem matchesGravVecOps_def {j : Fin 8} {B : Fin 8 → Type v} [AddCommGroup (B j)]
    [Module ℝ (B j)] (σj : (gravVecOpsScheme j).eval ohmAux B) :
    MatchesGravVecOps σj ↔
      gravVecOpsAddSet σj = {p | p.2.2 = p.1 + p.2.1} ∧
      gravVecOpsSmulSet σj = {p | p.2.2 = p.1 • p.2.1} :=
  Iff.rfl

/-- Compatibility of a `DimEuclideanSpace d P𝒱 V` inner product with `gravInnerSet`. -/
def MatchesGravInner {d : ℕ} {jV jS : Fin 8} {B : Fin 8 → Type v}
    [AddCommGroup (B jS)] [Module ℝ (B jS)] [AddCommGroup (B jV)] [Module ℝ (B jV)]
    {P𝒱 : Set (B jS)} (E : DimEuclideanSpace d P𝒱 (B jV))
    (σI : (gravInnerScheme jV jS).eval ohmAux B) : Prop :=
  gravInnerSet σI = {p | E.inner p.1.1 p.1.2 = p.2.1 ⊗ₜ[ℝ] p.2.2}

/-- Definitional unfolding of `MatchesGravInner`. -/
theorem matchesGravInner_def {d : ℕ} {jV jS : Fin 8} {B : Fin 8 → Type v}
    [AddCommGroup (B jS)] [Module ℝ (B jS)] [AddCommGroup (B jV)] [Module ℝ (B jV)]
    {P𝒱 : Set (B jS)} (E : DimEuclideanSpace d P𝒱 (B jV))
    (σI : (gravInnerScheme jV jS).eval ohmAux B) :
    MatchesGravInner E σI ↔
      gravInnerSet σI = {p | E.inner p.1.1 p.1.2 = p.2.1 ⊗ₜ[ℝ] p.2.2} :=
  Iff.rfl

/-- Transportable axiom predicate `α_N` of the Newtonian gravity species `ΣN`. -/
def IsGravityStructure (B : Fin 8 → Type v) (σ : gravityScheme.eval ohmAux B) : Prop :=
  gravRealPart σ = gravCanonReal ∧
  ∃ (hAL : AddCommGroup (B 0)) (hML : @Module ℝ (B 0) _ hAL.toAddCommMonoid)
    (hAT : AddCommGroup (B 1)) (hMT : @Module ℝ (B 1) _ hAT.toAddCommMonoid)
    (hAM : AddCommGroup (B 2)) (hMM : @Module ℝ (B 2) _ hAM.toAddCommMonoid)
    (hAV : AddCommGroup (B 5)) (hMV : @Module ℝ (B 5) _ hAV.toAddCommMonoid)
    (hAA : @AddTorsor (B 5) (B 4) hAV.toAddGroup)
    (hATv : AddCommGroup (B 7)) (hMTv : @Module ℝ (B 7) _ hATv.toAddCommMonoid)
    (hATs : @AddTorsor (B 7) (B 6) hATv.toAddGroup),
    @MatchesGravVecPos 0 B hAL hML (gravLPart σ) ∧
    @MatchesGravVecPos 1 B hAT hMT (gravTPart σ) ∧
    @MatchesGravVecPos 2 B hAM hMM (gravMPart σ) ∧
    @MatchesGravVecOps 5 B hAV hMV (gravVPart σ) ∧
    @MatchesGravVecOps 7 B hATv hMTv (gravTVecPart σ) ∧
    gravTorsorSet (gravATorsorPart σ) = {p | @VAdd.vadd (B 5) (B 4) hAA.toVAdd p.1 p.2.1 = p.2.2} ∧
    gravTorsorSet (gravTTorsorPart σ) =
      {p | @VAdd.vadd (B 7) (B 6) hATs.toVAdd p.1 p.2.1 = p.2.2} ∧
    ∃ M : @NewtonianGravityModel (B 0) (B 1) (B 2) hAL hML hAT hMT hAM hMM
        (gravVecPosSet (gravLPart σ)) (gravVecPosSet (gravTPart σ)) (gravVecPosSet (gravMPart σ))
        (B 5) (B 4) (B 7) (B 6) (B 3) hAV hMV hAA hATv hMTv hATs,
      @MatchesGravInner 3 5 0 B hAL hML hAV hMV (gravVecPosSet (gravLPart σ))
        M.spaceMetric (gravVInnerPart σ) ∧
      @MatchesGravInner 1 7 1 B hAT hMT hATv hMTv (gravVecPosSet (gravTPart σ))
        M.timeMetric (gravTInnerPart σ) ∧
      gravMassSet (gravMassPart σ) = {p | (M.mass p.1).1 = p.2} ∧
      toSet (gravExpPart σ) = encodeGravExp '' M.experiments

/-- Definitional unfolding of `IsGravityStructure`. -/
theorem isGravityStructure_def (B : Fin 8 → Type v) (σ : gravityScheme.eval ohmAux B) :
    IsGravityStructure B σ ↔
      gravRealPart σ = gravCanonReal ∧
      ∃ (hAL : AddCommGroup (B 0)) (hML : @Module ℝ (B 0) _ hAL.toAddCommMonoid)
        (hAT : AddCommGroup (B 1)) (hMT : @Module ℝ (B 1) _ hAT.toAddCommMonoid)
        (hAM : AddCommGroup (B 2)) (hMM : @Module ℝ (B 2) _ hAM.toAddCommMonoid)
        (hAV : AddCommGroup (B 5)) (hMV : @Module ℝ (B 5) _ hAV.toAddCommMonoid)
        (hAA : @AddTorsor (B 5) (B 4) hAV.toAddGroup)
        (hATv : AddCommGroup (B 7)) (hMTv : @Module ℝ (B 7) _ hATv.toAddCommMonoid)
        (hATs : @AddTorsor (B 7) (B 6) hATv.toAddGroup),
        @MatchesGravVecPos 0 B hAL hML (gravLPart σ) ∧
        @MatchesGravVecPos 1 B hAT hMT (gravTPart σ) ∧
        @MatchesGravVecPos 2 B hAM hMM (gravMPart σ) ∧
        @MatchesGravVecOps 5 B hAV hMV (gravVPart σ) ∧
        @MatchesGravVecOps 7 B hATv hMTv (gravTVecPart σ) ∧
        gravTorsorSet (gravATorsorPart σ) =
          {p | @VAdd.vadd (B 5) (B 4) hAA.toVAdd p.1 p.2.1 = p.2.2} ∧
        gravTorsorSet (gravTTorsorPart σ) =
          {p | @VAdd.vadd (B 7) (B 6) hATs.toVAdd p.1 p.2.1 = p.2.2} ∧
        ∃ M : @NewtonianGravityModel (B 0) (B 1) (B 2) hAL hML hAT hMT hAM hMM
            (gravVecPosSet (gravLPart σ)) (gravVecPosSet (gravTPart σ))
            (gravVecPosSet (gravMPart σ)) (B 5) (B 4) (B 7) (B 6) (B 3)
            hAV hMV hAA hATv hMTv hATs,
          @MatchesGravInner 3 5 0 B hAL hML hAV hMV (gravVecPosSet (gravLPart σ))
            M.spaceMetric (gravVInnerPart σ) ∧
          @MatchesGravInner 1 7 1 B hAT hMT hATv hMTv (gravVecPosSet (gravTPart σ))
            M.timeMetric (gravTInnerPart σ) ∧
          gravMassSet (gravMassPart σ) = {p | (M.mass p.1).1 = p.2} ∧
          toSet (gravExpPart σ) = encodeGravExp '' M.experiments :=
  Iff.rfl

end Papers.arxiv_2404_19305
