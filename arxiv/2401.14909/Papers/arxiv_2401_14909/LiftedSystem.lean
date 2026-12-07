module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v2),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2401_14909.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Koopman-like Lifted Control Systems, Domains, Solutions, and Behaviors

Formalizes Section 3.1 (Koopman-like lifted control systems, affine and unlifted specializations,
lifted domains, solutions, maximal solutions, open-loop and closed-loop behaviors, specification
satisfaction, and coincidence between unlifted systems and systems) of Antoine Aspeel and Necmiye
Ozay, *A Simulation Preorder for Koopman-like Lifted Control Systems* (`arXiv:2401.14909v2`).

## Main declarations

- `Papers.arxiv_2401_14909.LiftedSystem`, `Papers.arxiv_2401_14909.LiftedSystem.dimension`,
  `Papers.arxiv_2401_14909.LiftedSystem.ψ_injective`,
  `Papers.arxiv_2401_14909.LiftedSystem.g_surjective`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsAffine`,
  `Papers.arxiv_2401_14909.LiftedSystem.ofAffine`,
  `Papers.arxiv_2401_14909.System.toLiftedSystem`,
  `Papers.arxiv_2401_14909.LiftedSystem.toSystem`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsUnlifted`,
  `Papers.arxiv_2401_14909.LiftedSystem.domain`
- `Papers.arxiv_2401_14909.LiftedSystem.IsSolutionOn`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsMaximalConditionOn`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsMaximalOn`,
  `Papers.arxiv_2401_14909.LiftedSystem.behavior`,
  `Papers.arxiv_2401_14909.LiftedSystem.closedLoopBehavior`,
  `Papers.arxiv_2401_14909.LiftedSystem.Satisfies`,
  `Papers.arxiv_2401_14909.System.behavior_toLiftedSystem`,
  `Papers.arxiv_2401_14909.System.closedLoopBehavior_toLiftedSystem`,
  `Papers.arxiv_2401_14909.System.satisfies_toLiftedSystem_iff`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsUnlifted.behavior_eq`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsUnlifted.closedLoopBehavior_eq`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v2`):
- `\label{sec:liftedSystems}`, `\label{def:liftedSystem}` (lines 92–107): `LiftedSystem`,
  `LiftedSystem.dimension`, `LiftedSystem.ψ_injective`, `LiftedSystem.g_surjective`,
  `LiftedSystem.IsAffine`, `LiftedSystem.ofAffine`, `System.toLiftedSystem`,
  `LiftedSystem.toSystem`, `LiftedSystem.IsUnlifted`.
- Unlabeled Definition of lifted solution and maximality, domain $\mathcal{D}_{\mathcal{Y}}$
  (lines 110–125): `LiftedSystem.domain`, `LiftedSystem.IsSolutionOn`,
  `LiftedSystem.IsMaximalConditionOn`, `LiftedSystem.IsMaximalOn`,
  `LiftedSystem.not_image_g_subset_iff_not_subset_domain`.
- `\label{def:behavior}` and unlifted behavior coincidence (lines 127–142):
  `LiftedSystem.behavior`, `LiftedSystem.closedLoopBehavior`,
  `System.behavior_toLiftedSystem`, `System.closedLoopBehavior_toLiftedSystem`,
  `LiftedSystem.IsUnlifted.behavior_eq`, `LiftedSystem.IsUnlifted.closedLoopBehavior_eq`.
- Unlabeled Definition of lifted specification satisfaction (lines 144–146):
  `LiftedSystem.Satisfies`, `System.satisfies_toLiftedSystem_iff`,
  `LiftedSystem.IsUnlifted.satisfies_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix
open scoped Pointwise

/-! ### Section 3.1: Lifted Systems, Domains, Solutions, and Behaviors -/

section LiftedSystems

variable {nX : ℕ} {U_amb : Type*} {nY : ℕ}

/-- A lifted control system `LifSys_Y = (X, U, ψ_Y, f_Y, g_Y)` with output set `X ⊆ ℝ^{n_X}`,
input set `U ⊆ U_amb`, lifting function `ψ_Y : ℝ^{n_X} → ℝ^{n_Y}`, set-valued lifted dynamics
`f_Y : ℝ^{n_Y} × U_amb ⇉ ℝ^{n_Y}`, and output map `g_Y : ℝ^{n_Y} → ℝ^{n_X}` satisfying the
left-inverse identity `g_Y(ψ_Y(x)) = x` for all `x ∈ ℝ^{n_X}`. -/
@[ext]
structure LiftedSystem (X : Set (Fin nX → ℝ)) (U : Set U_amb) (nY : ℕ) where
  /-- The lifting function `ψ_Y : ℝ^{n_X} → ℝ^{n_Y}`. -/
  ψ : (Fin nX → ℝ) → (Fin nY → ℝ)
  /-- The set-valued lifted dynamics `f_Y : ℝ^{n_Y} × U_amb ⇉ ℝ^{n_Y}`. -/
  f : (Fin nY → ℝ) → U_amb → Set (Fin nY → ℝ)
  /-- The output map `g_Y : ℝ^{n_Y} → ℝ^{n_X}`. -/
  g : (Fin nY → ℝ) → (Fin nX → ℝ)
  /-- The output map `g_Y` is a left inverse of the lifting function `ψ_Y` on `ℝ^{n_X}`. -/
  left_inv : ∀ x : Fin nX → ℝ, g (ψ x) = x

variable {X : Set (Fin nX → ℝ)} {U : Set U_amb}

/-- The output set `X ⊆ ℝ^{n_X}` of a lifted system `LifSys_Y`. -/
def LiftedSystem.outputSet (_lsys : LiftedSystem X U nY) : Set (Fin nX → ℝ) := X

/-- The input set `U ⊆ U_amb` of a lifted system `LifSys_Y`. -/
def LiftedSystem.inputSet (_lsys : LiftedSystem X U nY) : Set U_amb := U

/-- The dimension `n_Y` of a lifted system `LifSys_Y`. -/
def LiftedSystem.dimension (_lsys : LiftedSystem X U nY) : ℕ := nY

@[simp]
theorem LiftedSystem.dimension_eq (lsys : LiftedSystem X U nY) :
    lsys.dimension = nY := rfl

@[simp, grind =]
theorem LiftedSystem.g_ψ (lsys : LiftedSystem X U nY) (x : Fin nX → ℝ) :
    lsys.g (lsys.ψ x) = x :=
  lsys.left_inv x

/-- The output map `g_Y` is a `Function.LeftInverse` of the lifting function `ψ_Y`. -/
theorem LiftedSystem.leftInverse_g_ψ (lsys : LiftedSystem X U nY) :
    LeftInverse lsys.g lsys.ψ :=
  lsys.left_inv

/-- Since `g_Y` is a left inverse of `ψ_Y`, the lifting function `ψ_Y` is injective. -/
theorem LiftedSystem.ψ_injective (lsys : LiftedSystem X U nY) :
    Injective lsys.ψ :=
  lsys.leftInverse_g_ψ.injective

/-- Since `g_Y` is a left inverse of `ψ_Y`, the output map `g_Y` is surjective. -/
theorem LiftedSystem.g_surjective (lsys : LiftedSystem X U nY) :
    Surjective lsys.g :=
  lsys.leftInverse_g_ψ.surjective

/-- A lifted system `LifSys_Y` with input space `ℝ^{n_U}` is *affine* if there exist matrices
`A_Y ∈ ℝ^{n_Y × n_Y}`, `B_Y ∈ ℝ^{n_Y × n_U}`, `C_Y ∈ ℝ^{n_X × n_Y}`, and a (possibly unbounded)
convex polyhedron `W_Y ⊆ ℝ^{n_Y}` such that `f_Y(y, u) = {A_Y y + B_Y u} + W_Y` and
`g_Y(y) = C_Y y`. -/
def LiftedSystem.IsAffine {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (lsys : LiftedSystem X U' nY) : Prop :=
  ∃ (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ)),
    TauCeti.IsConvexPolyhedron W ∧
      (∀ y u, lsys.f y u = {A *ᵥ y + B *ᵥ u} + W) ∧
      (∀ y, lsys.g y = C *ᵥ y)

theorem LiftedSystem.isAffine_def {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (lsys : LiftedSystem X U' nY) :
    lsys.IsAffine =
      ∃ (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
        (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ)),
        TauCeti.IsConvexPolyhedron W ∧
          (∀ y u, lsys.f y u = {A *ᵥ y + B *ᵥ u} + W) ∧
          (∀ y, lsys.g y = C *ᵥ y) := rfl

/-- Constructs an affine lifted system from lifting map `ψ`, matrices `A, B, C`, disturbance set
`W ⊆ ℝ^{n_Y}`, and the left-inverse proof `∀ x, C *ᵥ ψ x = x`. -/
def LiftedSystem.ofAffine {nU : ℕ} (X : Set (Fin nX → ℝ)) (U' : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    LiftedSystem X U' nY where
  ψ := ψ
  f := fun y u ↦ {A *ᵥ y + B *ᵥ u} + W
  g := fun y ↦ C *ᵥ y
  left_inv := hleft

@[simp, grind =]
theorem LiftedSystem.ofAffine_ψ {nU : ℕ} (X : Set (Fin nX → ℝ)) (U' : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    (ofAffine X U' ψ A B C W hleft).ψ = ψ := rfl

@[simp, grind =]
theorem LiftedSystem.ofAffine_f {nU : ℕ} (X : Set (Fin nX → ℝ)) (U' : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) (y : Fin nY → ℝ) (u : Fin nU → ℝ) :
    (ofAffine X U' ψ A B C W hleft).f y u = {A *ᵥ y + B *ᵥ u} + W := rfl

@[simp, grind =]
theorem LiftedSystem.ofAffine_g {nU : ℕ} (X : Set (Fin nX → ℝ)) (U' : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) (W : Set (Fin nY → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) (y : Fin nY → ℝ) :
    (ofAffine X U' ψ A B C W hleft).g y = C *ᵥ y := rfl

/-- `LiftedSystem.ofAffine` produces an affine lifted system when `W` is a convex polyhedron. -/
theorem LiftedSystem.isAffine_ofAffine {nU : ℕ} (X : Set (Fin nX → ℝ)) (U' : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ) {W : Set (Fin nY → ℝ)}
    (hW : TauCeti.IsConvexPolyhedron W) (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    (ofAffine X U' ψ A B C W hleft).IsAffine :=
  ⟨A, B, C, W, hW, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- A lifted system `LifSys_X` of dimension `n_X` is *unlifted* if both its lifting function and
its output map are the identity map on `ℝ^{n_X}`. -/
def LiftedSystem.IsUnlifted (lsys : LiftedSystem X U nX) : Prop :=
  lsys.ψ = id ∧ lsys.g = id

theorem LiftedSystem.isUnlifted_def (lsys : LiftedSystem X U nX) :
    lsys.IsUnlifted = (lsys.ψ = id ∧ lsys.g = id) := rfl

@[simp, grind =]
theorem LiftedSystem.isUnlifted_iff {lsys : LiftedSystem X U nX} :
    lsys.IsUnlifted ↔ lsys.ψ = id ∧ lsys.g = id := Iff.rfl

/-- Canonical identification of a system `Sys_X = (X, U, f_X)` with the unlifted system
`LifSys_X = (X, U, id, f_X, id)`. -/
def System.toLiftedSystem (sys : System X U) : LiftedSystem X U nX where
  ψ := id
  f := sys.f
  g := id
  left_inv := fun _ ↦ rfl

@[simp, grind =]
theorem System.toLiftedSystem_ψ (sys : System X U) :
    sys.toLiftedSystem.ψ = id := rfl

@[simp, grind =]
theorem System.toLiftedSystem_f (sys : System X U) :
    sys.toLiftedSystem.f = sys.f := rfl

@[simp, grind =]
theorem System.toLiftedSystem_g (sys : System X U) :
    sys.toLiftedSystem.g = id := rfl

theorem System.isUnlifted_toLiftedSystem (sys : System X U) :
    sys.toLiftedSystem.IsUnlifted :=
  ⟨rfl, rfl⟩

/-- The domain `D_Y = g_Y⁻¹[X] = {y ∈ ℝ^{n_Y} | g_Y(y) ∈ X}` of a lifted system `LifSys_Y`. -/
def LiftedSystem.domain (lsys : LiftedSystem X U nY) : Set (Fin nY → ℝ) :=
  lsys.g ⁻¹' X

theorem LiftedSystem.domain_def (lsys : LiftedSystem X U nY) :
    lsys.domain = lsys.g ⁻¹' X := rfl

@[simp, grind =]
theorem LiftedSystem.mem_domain_iff {lsys : LiftedSystem X U nY} {y : Fin nY → ℝ} :
    y ∈ lsys.domain ↔ lsys.g y ∈ X := Iff.rfl

@[grind =]
theorem LiftedSystem.ψ_mem_domain_iff (lsys : LiftedSystem X U nY) {x : Fin nX → ℝ} :
    lsys.ψ x ∈ lsys.domain ↔ x ∈ X := by
  simp [LiftedSystem.domain]

/-- The lifted image `ψ_Y(X)` of the output set `X` is contained in the domain `D_Y`. -/
theorem LiftedSystem.image_ψ_subset_domain (lsys : LiftedSystem X U nY) :
    lsys.ψ '' X ⊆ lsys.domain := by
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

@[simp]
theorem System.toLiftedSystem_domain (sys : System X U) :
    sys.toLiftedSystem.domain = X := rfl

/-- Equivalence between `g_Y(S) ⊆ X` and `S ⊆ D_Y` for any set of lifted states `S ⊆ ℝ^{n_Y}`. -/
theorem LiftedSystem.image_g_subset_iff_subset_domain
    (lsys : LiftedSystem X U nY) {S : Set (Fin nY → ℝ)} :
    lsys.g '' S ⊆ X ↔ S ⊆ lsys.domain :=
  image_subset_iff

/-- Equivalence between `g_Y(S) ⊄ X` and `S ⊄ D_Y`, corresponding to maximality condition (iii). -/
theorem LiftedSystem.not_image_g_subset_iff_not_subset_domain
    (lsys : LiftedSystem X U nY) {S : Set (Fin nY → ℝ)} :
    ¬ (lsys.g '' S ⊆ X) ↔ ¬ (S ⊆ lsys.domain) :=
  not_congr (lsys.image_g_subset_iff_subset_domain)

/-- A triple `(x, u, y) ∈ X^{[0; T[} × U^{[0; T[} × (ℝ^{n_Y})^{[0; T[}` is a solution of the lifted
system `LifSys_Y` on `[0; T[` if `y(0) = ψ_Y(x(0))`, `y(t + 1) ∈ f_Y(y(t), u(t))` for all
`t ∈ [0; T - 1[`, and `x(t) = g_Y(y(t))` for all `t ∈ [0; T[`. -/
def LiftedSystem.IsSolutionOn (lsys : LiftedSystem X U nY)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nY → ℝ)) : Prop :=
  (∀ t : discreteIco T, x t ∈ X) ∧
    (∀ t : discreteIco T, u t ∈ U) ∧
    y ⟨0, hT⟩ = lsys.ψ (x ⟨0, hT⟩) ∧
    (∀ (t : ℕ) (ht1 : ((t + 1 : ℕ) : ℕ∞) < T),
      y ⟨t + 1, ht1⟩ ∈
        lsys.f (y ⟨t, mem_discreteIco_of_succ ht1⟩) (u ⟨t, mem_discreteIco_of_succ ht1⟩)) ∧
    (∀ t : discreteIco T, x t = lsys.g (y t))

theorem LiftedSystem.isSolutionOn_def (lsys : LiftedSystem X U nY)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nY → ℝ)) :
    lsys.IsSolutionOn T hT x u y =
      ((∀ t : discreteIco T, x t ∈ X) ∧
        (∀ t : discreteIco T, u t ∈ U) ∧
        y ⟨0, hT⟩ = lsys.ψ (x ⟨0, hT⟩) ∧
        (∀ (t : ℕ) (ht1 : ((t + 1 : ℕ) : ℕ∞) < T),
          y ⟨t + 1, ht1⟩ ∈
            lsys.f (y ⟨t, mem_discreteIco_of_succ ht1⟩) (u ⟨t, mem_discreteIco_of_succ ht1⟩)) ∧
        (∀ t : discreteIco T, x t = lsys.g (y t))) := rfl

/-- Every state `y(t)` along a solution `(x, u, y)` of `LifSys_Y` lies in the domain `D_Y`. -/
theorem LiftedSystem.IsSolutionOn.y_mem_domain {lsys : LiftedSystem X U nY}
    {T : ℕ∞} {hT : 0 < T} {x : discreteIco T → (Fin nX → ℝ)}
    {u : discreteIco T → U_amb} {y : discreteIco T → (Fin nY → ℝ)}
    (hsol : lsys.IsSolutionOn T hT x u y) (t : discreteIco T) :
    y t ∈ lsys.domain := by
  rw [LiftedSystem.mem_domain_iff, ← hsol.2.2.2.2 t]
  exact hsol.1 t

/-- The initial state `y(0)` of a solution `(x, u, y)` of `LifSys_Y` lies in `ψ_Y(X)`. -/
theorem LiftedSystem.IsSolutionOn.y_zero_mem_image_ψ {lsys : LiftedSystem X U nY}
    {T : ℕ∞} {hT : 0 < T} {x : discreteIco T → (Fin nX → ℝ)}
    {u : discreteIco T → U_amb} {y : discreteIco T → (Fin nY → ℝ)}
    (hsol : lsys.IsSolutionOn T hT x u y) :
    y ⟨0, hT⟩ ∈ lsys.ψ '' X :=
  ⟨x ⟨0, hT⟩, hsol.1 ⟨0, hT⟩, hsol.2.2.1.symm⟩

/-- The maximality stopping condition for a lifted solution `(x, u, y)` of `LifSys_Y` on `[0; T[`:
either (i) `T = ∞`, (ii) `T < ∞` and `f_Y(y(T - 1), u(T - 1)) = ∅`, or (iii) `T < ∞` and
`g_Y(f_Y(y(T - 1), u(T - 1))) ⊄ X`. -/
def LiftedSystem.IsMaximalConditionOn (lsys : LiftedSystem X U nY)
    (T : ℕ∞) (_hT : 0 < T)
    (u : discreteIco T → U_amb) (y : discreteIco T → (Fin nY → ℝ)) : Prop :=
  T = ⊤ ∨
    (∃ (N : ℕ) (_hN : T = ((N + 1 : ℕ) : ℕ∞)) (hlast : (N : ℕ∞) < T),
      lsys.f (y ⟨N, hlast⟩) (u ⟨N, hlast⟩) = ∅) ∨
    (∃ (N : ℕ) (_hN : T = ((N + 1 : ℕ) : ℕ∞)) (hlast : (N : ℕ∞) < T),
      ¬ (lsys.g '' lsys.f (y ⟨N, hlast⟩) (u ⟨N, hlast⟩) ⊆ X))

/-- A triple `(x, u, y)` is a maximal solution of `LifSys_Y` on `[0; T[` if it is a solution on
`[0; T[` and satisfies the maximality stopping condition. -/
def LiftedSystem.IsMaximalOn (lsys : LiftedSystem X U nY)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nY → ℝ)) : Prop :=
  lsys.IsSolutionOn T hT x u y ∧ lsys.IsMaximalConditionOn T hT u y

theorem LiftedSystem.isMaximalOn_def (lsys : LiftedSystem X U nY)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nY → ℝ)) :
    lsys.IsMaximalOn T hT x u y =
      (lsys.IsSolutionOn T hT x u y ∧ lsys.IsMaximalConditionOn T hT u y) := rfl

/-- The open-loop behavior `B[LifSys_Y]` of a lifted system `LifSys_Y`: the set of all input-output
signal pairs `(x, u)` for which there exists a lifted state trajectory `y` such that `(x, u, y)` is
a maximal solution on `[0; T[`. -/
def LiftedSystem.behavior (lsys : LiftedSystem X U nY) : Set (SignalPair nX U_amb) :=
  {w | ∃ y : discreteIco w.horizon → (Fin nY → ℝ),
    lsys.IsMaximalOn w.horizon w.horizon_pos w.x w.u y}

theorem LiftedSystem.behavior_def (lsys : LiftedSystem X U nY) :
    lsys.behavior =
      {w | ∃ y : discreteIco w.horizon → (Fin nY → ℝ),
        lsys.IsMaximalOn w.horizon w.horizon_pos w.x w.u y} := rfl

@[simp, grind =]
theorem LiftedSystem.mem_behavior_iff {lsys : LiftedSystem X U nY}
    {w : SignalPair nX U_amb} :
    w ∈ lsys.behavior ↔
      ∃ y : discreteIco w.horizon → (Fin nY → ℝ),
        lsys.IsMaximalOn w.horizon w.horizon_pos w.x w.u y := Iff.rfl

/-- Every signal pair in `B[LifSys_Y]` takes values in `X` and `U`. -/
theorem LiftedSystem.behavior_subset_signalPairDomain (lsys : LiftedSystem X U nY) :
    lsys.behavior ⊆ signalPairDomain X U := by
  rintro w ⟨y, hy⟩
  exact ⟨hy.1.1, hy.1.2.1⟩

/-- The closed-loop behavior `B_π[LifSys_Y]` of a lifted system `LifSys_Y` under a policy
`π : X^* → U_amb`: the set of `(x, u) ∈ B[LifSys_Y]` satisfying `u(t) = π(x(0), ..., x(t))` for all
`t ∈ [0; T[`. -/
def LiftedSystem.closedLoopBehavior (lsys : LiftedSystem X U nY)
    (π : FiniteSignal X → U_amb) : Set (SignalPair nX U_amb) :=
  {w | w ∈ lsys.behavior ∧ ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
    ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t)}

theorem LiftedSystem.closedLoopBehavior_def (lsys : LiftedSystem X U nY)
    (π : FiniteSignal X → U_amb) :
    lsys.closedLoopBehavior π =
      {w | w ∈ lsys.behavior ∧ ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
        ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t)} := rfl

@[simp, grind =]
theorem LiftedSystem.mem_closedLoopBehavior_iff {lsys : LiftedSystem X U nY}
    {π : FiniteSignal X → U_amb} {w : SignalPair nX U_amb} :
    w ∈ lsys.closedLoopBehavior π ↔
      w ∈ lsys.behavior ∧ ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
        ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t) := Iff.rfl

/-- The closed-loop behavior `B_π[LifSys_Y]` equals `B[LifSys_Y] ∩ Π`, where `Π` is the
policy-consistent signal set `policySignalSet X U π`. -/
theorem LiftedSystem.closedLoopBehavior_eq_inter_policySignalSet
    (lsys : LiftedSystem X U nY) (π : FiniteSignal X → U_amb) :
    lsys.closedLoopBehavior π = lsys.behavior ∩ policySignalSet X U π := by
  ext w
  constructor
  · rintro ⟨hw, hx, hπ⟩
    rcases hw with ⟨y, hy⟩
    exact ⟨⟨y, hy⟩, hx, hy.1.2.1, hπ⟩
  · rintro ⟨hw, hx, _hu, hπ⟩
    exact ⟨hw, hx, hπ⟩

/-- A lifted system `LifSys_Y` under a policy `π : X^* → U_amb` satisfies a specification `S`
(written `LifSys_Y ⊨_π S`) if `B_π[LifSys_Y] ⊆ S`. -/
def LiftedSystem.Satisfies (lsys : LiftedSystem X U nY)
    (π : FiniteSignal X → U_amb) (S : Set (SignalPair nX U_amb)) : Prop :=
  lsys.closedLoopBehavior π ⊆ S

theorem LiftedSystem.satisfies_def (lsys : LiftedSystem X U nY)
    (π : FiniteSignal X → U_amb) (S : Set (SignalPair nX U_amb)) :
    lsys.Satisfies π S = (lsys.closedLoopBehavior π ⊆ S) := rfl

@[simp, grind =]
theorem LiftedSystem.satisfies_iff {lsys : LiftedSystem X U nY}
    {π : FiniteSignal X → U_amb} {S : Set (SignalPair nX U_amb)} :
    lsys.Satisfies π S ↔ lsys.closedLoopBehavior π ⊆ S := Iff.rfl

/-- For the unlifted system `sys.toLiftedSystem`, `(x, u, y)` is a lifted solution on `[0; T[`
if and only if `y = x` and `(x, u)` is a solution of `sys` on `[0; T[`. -/
theorem System.isSolutionOn_toLiftedSystem_iff (sys : System X U)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nX → ℝ)) :
    sys.toLiftedSystem.IsSolutionOn T hT x u y ↔
      y = x ∧ sys.IsSolutionOn T hT x u := by
  constructor
  · rintro ⟨hx, hu, _hy0, hdyn, hxy⟩
    have hyx : y = x := funext fun t ↦ (hxy t).symm
    subst hyx
    exact ⟨rfl, hx, hu, hdyn⟩
  · rintro ⟨rfl, hx, hu, hdyn⟩
    exact ⟨hx, hu, rfl, hdyn, fun _ ↦ rfl⟩

/-- For the unlifted system `sys.toLiftedSystem`, `(x, u, y)` is a maximal lifted solution on
`[0; T[` if and only if `y = x` and `(x, u)` is a maximal solution of `sys` on `[0; T[`. -/
theorem System.isMaximalOn_toLiftedSystem_iff (sys : System X U)
    (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb)
    (y : discreteIco T → (Fin nX → ℝ)) :
    sys.toLiftedSystem.IsMaximalOn T hT x u y ↔
      y = x ∧ sys.IsMaximalOn T hT x u := by
  rw [LiftedSystem.isMaximalOn_def, sys.isSolutionOn_toLiftedSystem_iff, System.isMaximalOn_def]
  constructor
  · rintro ⟨⟨rfl, hsol⟩, hmax⟩
    refine ⟨rfl, hsol, ?_⟩
    rcases hmax with htop | hblock | hdom
    · exact Or.inl htop
    · exact Or.inr (Or.inl hblock)
    · refine Or.inr (Or.inr ?_)
      rcases hdom with ⟨N, hN, hlast, hnsub⟩
      exact ⟨N, hN, hlast, by simpa using hnsub⟩
  · rintro ⟨rfl, hsol, hmax⟩
    refine ⟨⟨rfl, hsol⟩, ?_⟩
    rcases hmax with htop | hblock | hdom
    · exact Or.inl htop
    · exact Or.inr (Or.inl hblock)
    · refine Or.inr (Or.inr ?_)
      rcases hdom with ⟨N, hN, hlast, hnsub⟩
      exact ⟨N, hN, hlast, by simpa using hnsub⟩

/-- For an unlifted system `sys.toLiftedSystem`, the lifted open-loop behavior coincides with the
system open-loop behavior `B[sys]`. -/
@[simp]
theorem System.behavior_toLiftedSystem (sys : System X U) :
    sys.toLiftedSystem.behavior = sys.behavior := by
  ext w
  simp [sys.isMaximalOn_toLiftedSystem_iff]

/-- For an unlifted system `sys.toLiftedSystem`, the lifted closed-loop behavior under any policy
`π` coincides with the system closed-loop behavior `B_π[sys]`. -/
@[simp]
theorem System.closedLoopBehavior_toLiftedSystem (sys : System X U)
    (π : FiniteSignal X → U_amb) :
    sys.toLiftedSystem.closedLoopBehavior π = sys.closedLoopBehavior π := by
  rw [LiftedSystem.closedLoopBehavior_eq_inter_policySignalSet,
    System.closedLoopBehavior_eq_inter_policySignalSet, sys.behavior_toLiftedSystem]

/-- For an unlifted system `sys.toLiftedSystem`, specification satisfaction coincides with system
specification satisfaction. -/
theorem System.satisfies_toLiftedSystem_iff (sys : System X U)
    (π : FiniteSignal X → U_amb) (S : Set (SignalPair nX U_amb)) :
    sys.toLiftedSystem.Satisfies π S ↔ sys.Satisfies π S := by
  simp

/-- Identifies an `n_X`-dimensional lifted system `LifSys = (X, U, ψ, f, g)` with the underlying
Section 2 system `(X, U, f)`. -/
def LiftedSystem.toSystem (lsys : LiftedSystem X U nX) : System X U where
  f := lsys.f

@[simp, grind =]
theorem LiftedSystem.toSystem_f (lsys : LiftedSystem X U nX) :
    lsys.toSystem.f = lsys.f := rfl

@[simp, grind =]
theorem System.toSystem_toLiftedSystem (sys : System X U) :
    sys.toLiftedSystem.toSystem = sys := by
  ext x u
  rfl

/-- Any unlifted lifted system (`lsys.IsUnlifted`) equals `lsys.toSystem.toLiftedSystem`. -/
theorem LiftedSystem.IsUnlifted.eq_toLiftedSystem {lsys : LiftedSystem X U nX}
    (hunl : lsys.IsUnlifted) :
    lsys = lsys.toSystem.toLiftedSystem := by
  ext x i
  · exact congrFun (congrFun hunl.1 x) i
  · rfl
  · exact congrFun (congrFun hunl.2 x) i

/-- Section 3.1 (line 141): for any unlifted lifted system `lsys`, its lifted open-loop behavior
coincides with `lsys.toSystem.behavior`. -/
theorem LiftedSystem.IsUnlifted.behavior_eq {lsys : LiftedSystem X U nX}
    (hunl : lsys.IsUnlifted) :
    lsys.behavior = lsys.toSystem.behavior := by
  conv_lhs => rw [hunl.eq_toLiftedSystem]
  exact lsys.toSystem.behavior_toLiftedSystem

/-- Section 3.1 (line 141): for any unlifted lifted system `lsys` and policy `π`, its closed-loop
behavior coincides with `lsys.toSystem.closedLoopBehavior π`. -/
theorem LiftedSystem.IsUnlifted.closedLoopBehavior_eq {lsys : LiftedSystem X U nX}
    (hunl : lsys.IsUnlifted) (π : FiniteSignal X → U_amb) :
    lsys.closedLoopBehavior π = lsys.toSystem.closedLoopBehavior π := by
  conv_lhs => rw [hunl.eq_toLiftedSystem]
  exact lsys.toSystem.closedLoopBehavior_toLiftedSystem π

/-- For any unlifted lifted system `lsys`, specification satisfaction coincides with
`lsys.toSystem.Satisfies π S`. -/
theorem LiftedSystem.IsUnlifted.satisfies_iff {lsys : LiftedSystem X U nX}
    (hunl : lsys.IsUnlifted) (π : FiniteSignal X → U_amb) (S : Set (SignalPair nX U_amb)) :
    lsys.Satisfies π S ↔ lsys.toSystem.Satisfies π S := by
  conv_lhs => rw [hunl.eq_toLiftedSystem]
  exact lsys.toSystem.satisfies_toLiftedSystem_iff π S

end LiftedSystems

end Papers.arxiv_2401_14909
