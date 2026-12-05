module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import PaperLib.Algebra.YangBaxter.SetTheoretic

/-!
# Yang--Baxter Solution Classes and Reflection Foundations

This module formalizes Section 1.1 and the Yang--Baxter preliminaries from the introduction of
Andrea Albano, Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of
the Yang-Baxter equation* (`arXiv:2405.19105`): one-sided non-degeneracy, idempotent solutions,
component equations `(Y1)`--`(Y3)`, set-theoretic reflections `(RE)`, equivalence invariance,
inversion, the `(T)` and `(Q)` characterization, and $\lambda/\rho$-centralizing and invariance
classes.

## Main declarations

- `Papers.«arxiv-2405.19105».IsLeftNondegenerate`,
  `Papers.«arxiv-2405.19105».IsRightNondegenerate`,
  `Papers.«arxiv-2405.19105».IsLeftNondegenerateYBESolution`,
  `Papers.«arxiv-2405.19105».IsRightNondegenerateYBESolution`,
  `Papers.«arxiv-2405.19105».IsIdempotentYBESolution`,
  `Papers.«arxiv-2405.19105».ybeLeftEquiv`,
  `Papers.«arxiv-2405.19105».ybeRightEquiv`,
  `Papers.«arxiv-2405.19105».isYBESolution_iff_y1_y2_y3`: one-sided non-degeneracy,
  idempotence, translation equivalences, and `(Y1)`--`(Y3)`.
- `Papers.«arxiv-2405.19105».IsReflection`,
  `Papers.«arxiv-2405.19105».IsInvolutiveReflection`,
  `Papers.«arxiv-2405.19105».reflectionSet`,
  `Papers.«arxiv-2405.19105».injReflectionSet`,
  `Papers.«arxiv-2405.19105».bijReflectionSet`,
  `Papers.«arxiv-2405.19105».isReflection_conj_solEquiv_iff`,
  `Papers.«arxiv-2405.19105».IsReflection.inv_of_bijective`: reflections, equivalence
  invariance, and inversion.
- `Papers.«arxiv-2405.19105».reflT`, `Papers.«arxiv-2405.19105».reflQ`,
  `Papers.«arxiv-2405.19105».isReflection_iff_reflT_reflQ`,
  `Papers.«arxiv-2405.19105».isReflection_iff_reflT_of_involutive_leftNondegenerate`,
  `Papers.«arxiv-2405.19105».isReflection_iff_reflQ_of_involutive_rightNondegenerate`: `(T)` and
  `(Q)` characterizations.
- `Papers.«arxiv-2405.19105».IsLambdaCentralizing`,
  `Papers.«arxiv-2405.19105».IsRhoCentralizing`,
  `Papers.«arxiv-2405.19105».IsLambdaInvariant`,
  `Papers.«arxiv-2405.19105».IsRhoInvariant`,
  `Papers.«arxiv-2405.19105».isLambdaInvariant_iff_left_comp_of_leftNondegenerate_rhoInvariant`,
  `Papers.«arxiv-2405.19105».isRhoInvariant_iff_right_comp_of_rightNondegenerate_lambdaInvariant`,
  `Papers.«arxiv-2405.19105».isReflection_and_isRhoInvariant_of_involutive_leftNondegenerate`,
  `Papers.«arxiv-2405.19105».isReflection_and_isRhoInvariant_of_involutive_rightNondegenerate`:
  centralizing/invariance classes and sufficient reflection criteria.

## Source correspondence

- `\label{first}`, `\label{second}`, `\label{third}`: `isYBESolution_iff_y1_y2_y3`,
  `ybe_y1`, `ybe_y2`, `ybe_y3`.
- `\label{RE}`, `\label{iso:refl}`: `IsReflection`, `IsInvolutiveReflection`,
  `reflectionSet`, `injReflectionSet`, `bijReflectionSet`, `isReflection_id`,
  `isReflection_conj_solEquiv_iff`, `IsReflection.conj_solEquiv`,
  `IsReflection.of_leftInverse_rightInverse`, `IsReflection.inv_of_bijective`.
- `\label{lemma_rifl_qt}` (`\label{t}`, `\label{q}`): `reflT`, `reflQ`,
  `isReflection_iff_reflT_reflQ`.
- `\label{reflec_invol}`:
  `isReflection_iff_reflT_of_involutive_leftNondegenerate`,
  `isReflection_iff_reflQ_of_involutive_rightNondegenerate`.
- `\label{lambda-centr}`, `\label{left}`, `\label{rho_inv}`, `\label{right}`:
  `IsLambdaCentralizing`, `IsRhoCentralizing`, `IsLambdaInvariant`, `IsRhoInvariant`,
  `IsLambdaCentralizing.isReflection_of_involutive_leftNondegenerate`,
  `IsRhoInvariant.isReflection_of_involutive_rightNondegenerate`,
  `isLambdaCentralizing_conj_solEquiv_iff`, `isRhoInvariant_conj_solEquiv_iff`.
- `\label{rem:obs}`:
  `isLambdaInvariant_iff_left_comp_of_leftNondegenerate_rhoInvariant`,
  `isRhoInvariant_iff_right_comp_of_rightNondegenerate_lambdaInvariant`.
- `\label{prop:lambdakappa}`:
  `isReflection_and_isRhoInvariant_of_involutive_leftNondegenerate`,
  `isReflection_and_isRhoInvariant_of_involutive_rightNondegenerate`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter

/-! ### Solution Classes and `(Y1)`--`(Y3)` Component Equations -/

section SolutionClasses
variable {X : Type*}

/-- A map $r : X \times X \to X \times X$ is left non-degenerate if every left translation
$\lambda_x(y) = (r(x, y))_1$ is bijective. -/
def IsLeftNondegenerate (r : X × X → X × X) : Prop :=
  ∀ x : X, Function.Bijective (ybeLeft r x)

lemma isLeftNondegenerate_def (r : X × X → X × X) :
    IsLeftNondegenerate r = ∀ x : X, Function.Bijective (ybeLeft r x) := rfl

@[simp, grind =] lemma isLeftNondegenerate_iff (r : X × X → X × X) :
    IsLeftNondegenerate r ↔ ∀ x : X, Function.Bijective (ybeLeft r x) := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is right non-degenerate if every right translation
$\rho_y(x) = (r(x, y))_2$ is bijective. -/
def IsRightNondegenerate (r : X × X → X × X) : Prop :=
  ∀ y : X, Function.Bijective (ybeRight r y)

lemma isRightNondegenerate_def (r : X × X → X × X) :
    IsRightNondegenerate r = ∀ y : X, Function.Bijective (ybeRight r y) := rfl

@[simp, grind =] lemma isRightNondegenerate_iff (r : X × X → X × X) :
    IsRightNondegenerate r ↔ ∀ y : X, Function.Bijective (ybeRight r y) := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is a left non-degenerate Yang--Baxter solution if it
satisfies the YBE and is left non-degenerate. -/
def IsLeftNondegenerateYBESolution (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ IsLeftNondegenerate r

lemma isLeftNondegenerateYBESolution_def (r : X × X → X × X) :
    IsLeftNondegenerateYBESolution r = (IsYBESolution r ∧ IsLeftNondegenerate r) := rfl

@[simp, grind =] lemma isLeftNondegenerateYBESolution_iff (r : X × X → X × X) :
    IsLeftNondegenerateYBESolution r ↔ IsYBESolution r ∧ IsLeftNondegenerate r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is a right non-degenerate Yang--Baxter solution if it
satisfies the YBE and is right non-degenerate. -/
def IsRightNondegenerateYBESolution (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ IsRightNondegenerate r

lemma isRightNondegenerateYBESolution_def (r : X × X → X × X) :
    IsRightNondegenerateYBESolution r = (IsYBESolution r ∧ IsRightNondegenerate r) := rfl

@[simp, grind =] lemma isRightNondegenerateYBESolution_iff (r : X × X → X × X) :
    IsRightNondegenerateYBESolution r ↔ IsYBESolution r ∧ IsRightNondegenerate r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is an idempotent Yang--Baxter solution if it satisfies
the YBE and $r(r(p)) = r(p)$ for all $p \in X \times X$. -/
def IsIdempotentYBESolution (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ ∀ p : X × X, r (r p) = r p

lemma isIdempotentYBESolution_def (r : X × X → X × X) :
    IsIdempotentYBESolution r = (IsYBESolution r ∧ ∀ p : X × X, r (r p) = r p) := rfl

@[simp, grind =] lemma isIdempotentYBESolution_iff (r : X × X → X × X) :
    IsIdempotentYBESolution r ↔ IsYBESolution r ∧ ∀ p : X × X, r (r p) = r p := Iff.rfl

/-- A non-degenerate Yang--Baxter solution is both left and right non-degenerate. -/
theorem isLeftNondegenerateYBESolution_of_nondeg {r : X × X → X × X}
    (h : IsNondegenerateYBESolution r) : IsLeftNondegenerateYBESolution r :=
  ⟨h.1, h.2.1⟩

/-- A non-degenerate Yang--Baxter solution is right non-degenerate. -/
theorem isRightNondegenerateYBESolution_of_nondeg {r : X × X → X × X}
    (h : IsNondegenerateYBESolution r) : IsRightNondegenerateYBESolution r :=
  ⟨h.1, h.2.2⟩

/-- Equivalence $\lambda_x : X \simeq X$ associated with a left non-degenerate map $r$. -/
noncomputable def ybeLeftEquiv {r : X × X → X × X} (hl : IsLeftNondegenerate r) (x : X) :
    X ≃ X :=
  Equiv.ofBijective (ybeLeft r x) (hl x)

lemma ybeLeftEquiv_def {r : X × X → X × X} (hl : IsLeftNondegenerate r) (x : X) :
    ybeLeftEquiv hl x = Equiv.ofBijective (ybeLeft r x) (hl x) := rfl

@[simp, grind =] lemma ybeLeftEquiv_apply {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) : ybeLeftEquiv hl x y = ybeLeft r x y := rfl

@[grind =] lemma ybeLeft_ybeLeftEquiv_symm {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) : ybeLeft r x ((ybeLeftEquiv hl x).symm y) = y :=
  (ybeLeftEquiv hl x).apply_symm_apply y

@[grind =] lemma ybeLeftEquiv_symm_ybeLeft {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (x y : X) : (ybeLeftEquiv hl x).symm (ybeLeft r x y) = y :=
  (ybeLeftEquiv hl x).symm_apply_apply y

/-- Equivalence $\rho_y : X \simeq X$ associated with a right non-degenerate map $r$. -/
noncomputable def ybeRightEquiv {r : X × X → X × X} (hr : IsRightNondegenerate r) (y : X) :
    X ≃ X :=
  Equiv.ofBijective (ybeRight r y) (hr y)

lemma ybeRightEquiv_def {r : X × X → X × X} (hr : IsRightNondegenerate r) (y : X) :
    ybeRightEquiv hr y = Equiv.ofBijective (ybeRight r y) (hr y) := rfl

@[simp, grind =] lemma ybeRightEquiv_apply {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (y x : X) : ybeRightEquiv hr y x = ybeRight r y x := rfl

@[grind =] lemma ybeRight_ybeRightEquiv_symm {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (y x : X) : ybeRight r y ((ybeRightEquiv hr y).symm x) = x :=
  (ybeRightEquiv hr y).apply_symm_apply x

@[grind =] lemma ybeRightEquiv_symm_ybeRight {r : X × X → X × X} (hr : IsRightNondegenerate r)
    (y x : X) : (ybeRightEquiv hr y).symm (ybeRight r y x) = x :=
  (ybeRightEquiv hr y).symm_apply_apply x

/-- Component characterization of the set-theoretic Yang--Baxter equation via `(Y1)`--`(Y3)`. -/
theorem isYBESolution_iff_y1_y2_y3 (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X,
        ybeLeft r x (ybeLeft r y z) = ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) ∧
      (∀ x y z : X,
        ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
          ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧
      (∀ x y z : X,
        ybeRight r z (ybeRight r y x) =
          ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) := by
  rw [isYBESolution_iff_forall]
  constructor
  · intro h
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · have h' := congr_arg Prod.fst (h x y z)
      simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using h'.symm
    · have h' := congr_arg (fun t ↦ t.2.1) (h x y z)
      simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using h'.symm
    · have h' := congr_arg (fun t ↦ t.2.2) (h x y z)
      simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using h'
  · rintro ⟨h1, h2, h3⟩ x y z
    simp only [map12_apply, map23_apply, Prod.mk.injEq]
    exact ⟨(h1 x y z).symm, (h2 x y z).symm, h3 x y z⟩

/-- First component identity `(Y1)` of a set-theoretic Yang--Baxter solution. -/
theorem ybe_y1 {r : X × X → X × X} (h : IsYBESolution r) (x y z : X) :
    ybeLeft r x (ybeLeft r y z) = ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) :=
  ((isYBESolution_iff_y1_y2_y3 r).mp h).1 x y z

/-- Second component identity `(Y2)` of a set-theoretic Yang--Baxter solution. -/
theorem ybe_y2 {r : X × X → X × X} (h : IsYBESolution r) (x y z : X) :
    ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
      ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) :=
  ((isYBESolution_iff_y1_y2_y3 r).mp h).2.1 x y z

/-- Third component identity `(Y3)` of a set-theoretic Yang--Baxter solution. -/
theorem ybe_y3 {r : X × X → X × X} (h : IsYBESolution r) (x y z : X) :
    ybeRight r z (ybeRight r y x) =
      ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x) :=
  ((isYBESolution_iff_y1_y2_y3 r).mp h).2.2 x y z

end SolutionClasses

/-! ### Reflections, `(T)`/`(Q)`, and Centralizing/Invariance Classes -/

section Reflections
variable {X Y : Type*}

/-- A map $\kappa : X \to X$ is a set-theoretic solution of the reflection equation (a reflection)
for $r : X \times X \to X \times X$ if
$r(\mathrm{id}_X \times \kappa)r(\mathrm{id}_X \times \kappa) =
(\mathrm{id}_X \times \kappa)r(\mathrm{id}_X \times \kappa)r$. -/
def IsReflection (r : X × X → X × X) (κ : X → X) : Prop :=
  r ∘ Prod.map id κ ∘ r ∘ Prod.map id κ = Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r

lemma isReflection_def (r : X × X → X × X) (κ : X → X) :
    IsReflection r κ =
      (r ∘ Prod.map id κ ∘ r ∘ Prod.map id κ = Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r) := rfl

@[simp, grind =] lemma isReflection_iff (r : X × X → X × X) (κ : X → X) :
    IsReflection r κ ↔
      r ∘ Prod.map id κ ∘ r ∘ Prod.map id κ = Prod.map id κ ∘ r ∘ Prod.map id κ ∘ r := Iff.rfl

/-- Pointwise characterization of `IsReflection` on pairs $(x, y) \in X \times X$. -/
theorem isReflection_iff_forall (r : X × X → X × X) (κ : X → X) :
    IsReflection r κ ↔
      ∀ x y : X,
        r (Prod.map id κ (r (x, κ y))) = Prod.map id κ (r (Prod.map id κ (r (x, y)))) :=
  ⟨fun h x y ↦ congr_fun h (x, y), fun h ↦ funext fun ⟨x, y⟩ ↦ h x y⟩

/-- A reflection $\kappa : X \to X$ is involutive if $\kappa^2 = \mathrm{id}_X$. -/
def IsInvolutiveReflection (r : X × X → X × X) (κ : X → X) : Prop :=
  IsReflection r κ ∧ Function.Involutive κ

lemma isInvolutiveReflection_def (r : X × X → X × X) (κ : X → X) :
    IsInvolutiveReflection r κ = (IsReflection r κ ∧ Function.Involutive κ) := rfl

@[simp, grind =] lemma isInvolutiveReflection_iff (r : X × X → X × X) (κ : X → X) :
    IsInvolutiveReflection r κ ↔ IsReflection r κ ∧ Function.Involutive κ := Iff.rfl

/-- The set $\mathcal{K}(X, r)$ of all reflections for $r : X \times X \to X \times X$. -/
def reflectionSet (r : X × X → X × X) : Set (X → X) :=
  {κ | IsReflection r κ}

lemma reflectionSet_def (r : X × X → X × X) :
    reflectionSet r = {κ | IsReflection r κ} := rfl

@[simp, grind =] lemma mem_reflectionSet_iff (r : X × X → X × X) (κ : X → X) :
    κ ∈ reflectionSet r ↔ IsReflection r κ := Iff.rfl

/-- The set $\mathcal{K}_{\mathrm{inj}}(X, r)$ of all injective reflections for $r$. -/
def injReflectionSet (r : X × X → X × X) : Set (X → X) :=
  {κ | IsReflection r κ ∧ Function.Injective κ}

lemma injReflectionSet_def (r : X × X → X × X) :
    injReflectionSet r = {κ | IsReflection r κ ∧ Function.Injective κ} := rfl

@[simp, grind =] lemma mem_injReflectionSet_iff (r : X × X → X × X) (κ : X → X) :
    κ ∈ injReflectionSet r ↔ IsReflection r κ ∧ Function.Injective κ := Iff.rfl

/-- The set $\mathcal{K}_{\mathrm{bij}}(X, r)$ of all bijective reflections for $r$. -/
def bijReflectionSet (r : X × X → X × X) : Set (X → X) :=
  {κ | IsReflection r κ ∧ Function.Bijective κ}

lemma bijReflectionSet_def (r : X × X → X × X) :
    bijReflectionSet r = {κ | IsReflection r κ ∧ Function.Bijective κ} := rfl

@[simp, grind =] lemma mem_bijReflectionSet_iff (r : X × X → X × X) (κ : X → X) :
    κ ∈ bijReflectionSet r ↔ IsReflection r κ ∧ Function.Bijective κ := Iff.rfl

/-- The identity map on $X$ is always a reflection for any map $r : X \times X \to X \times X$. -/
theorem isReflection_id (r : X × X → X × X) : IsReflection r id :=
  (isReflection_iff_forall r id).mpr fun _ _ ↦ rfl

/-- The set $\mathcal{K}(X, r)$ is always nonempty since it contains $\mathrm{id}_X$. -/
theorem reflectionSet_nonempty (r : X × X → X × X) : (reflectionSet r).Nonempty :=
  ⟨id, isReflection_id r⟩

private theorem prodMap_id_conj_comp {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) (p : X × X) :
    Prod.map id (fun y ↦ φ (κ (SolEquiv.symm φ y))) (Prod.map φ φ p) =
      Prod.map φ φ (Prod.map id κ p) := by
  rcases p with ⟨x₁, x₂⟩
  simp only [Prod.map_apply, id_eq, SolEquiv.symm_apply_apply]

/-- Equivalence invariance of reflections: if $\varphi : (X, r) \simeq (Y, s)$ is an equivalence
of solutions, then $\kappa$ is a reflection for $r$ iff $\varphi \circ \kappa \circ \varphi^{-1}$
is a reflection for $s$. -/
theorem isReflection_conj_solEquiv_iff {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) :
    IsReflection r κ ↔ IsReflection s (fun y ↦ φ (κ (SolEquiv.symm φ y))) := by
  let κ' : Y → Y := fun y ↦ φ (κ (SolEquiv.symm φ y))
  rw [isReflection_iff_forall, isReflection_iff_forall]
  constructor
  · intro h y₁ y₂
    have hp : (y₁, y₂) = Prod.map φ φ (SolEquiv.symm φ y₁, SolEquiv.symm φ y₂) := by
      simp only [Prod.map_apply, SolEquiv.apply_symm_apply]
    have h1 : (y₁, κ' y₂) =
        Prod.map id κ' (Prod.map φ φ (SolEquiv.symm φ y₁, SolEquiv.symm φ y₂)) := by
      simp only [Prod.map_apply, id_eq, SolEquiv.apply_symm_apply]
    rw [h1, prodMap_id_conj_comp, φ.map_prod, prodMap_id_conj_comp, φ.map_prod]
    rw [hp, φ.map_prod, prodMap_id_conj_comp, φ.map_prod, prodMap_id_conj_comp]
    exact congr_arg (Prod.map φ φ) (h (SolEquiv.symm φ y₁) (SolEquiv.symm φ y₂))
  · intro h x₁ x₂
    have h' := h (φ x₁) (φ x₂)
    have h1 : (φ x₁, κ' (φ x₂)) = Prod.map φ φ (x₁, κ x₂) := by
      simp only [κ', Prod.map_apply, SolEquiv.symm_apply_apply]
    have h2 : (φ x₁, φ x₂) = Prod.map φ φ (x₁, x₂) := rfl
    rw [h1, φ.map_prod, prodMap_id_conj_comp, φ.map_prod, h2, φ.map_prod, prodMap_id_conj_comp,
      φ.map_prod, prodMap_id_conj_comp] at h'
    exact Prod.ext (φ.injective (congr_arg Prod.fst h')) (φ.injective (congr_arg Prod.snd h'))

/-- Forward direction of equivalence invariance for reflections under `YangBaxter.SolEquiv`. -/
theorem IsReflection.conj_solEquiv {r : X × X → X × X} {s : Y × Y → Y × Y} {κ : X → X}
    (h : IsReflection r κ) (φ : SolEquiv r s) :
    IsReflection s (fun y ↦ φ (κ (SolEquiv.symm φ y))) :=
  (isReflection_conj_solEquiv_iff φ κ).mp h

/-- Inversion property for reflections: if $r'$ is a two-sided inverse of $r$ and $\kappa'$ is a
two-sided inverse of $\kappa$, then $\kappa \in \mathcal{K}(X, r)$ implies
$\kappa' \in \mathcal{K}(X, r')$. -/
theorem IsReflection.of_leftInverse_rightInverse {r r' : X × X → X × X} {κ κ' : X → X}
    (h : IsReflection r κ) (hrl : Function.LeftInverse r' r) (hrr : Function.RightInverse r' r)
    (hκl : Function.LeftInverse κ' κ) (hκr : Function.RightInverse κ' κ) :
    IsReflection r' κ' := by
  have hml : Function.LeftInverse (Prod.map (@id X) κ') (Prod.map (@id X) κ) := fun p ↦
    Prod.ext rfl (hκl p.2)
  have hmr : Function.RightInverse (Prod.map (@id X) κ') (Prod.map (@id X) κ) := fun p ↦
    Prod.ext rfl (hκr p.2)
  rw [isReflection_iff] at h ⊢
  funext p
  simp only [Function.comp_apply]
  have hp : p = r (Prod.map id κ (r (Prod.map id κ
      (Prod.map id κ' (r' (Prod.map id κ' (r' p))))))) := by
    simp only [hmr _, hrr _]
  have hstep := congr_fun h (Prod.map id κ' (r' (Prod.map id κ' (r' p))))
  simp only [Function.comp_apply] at hstep
  have hcancel :
      Prod.map id κ' (r' (Prod.map id κ' (r' p))) =
        r' (Prod.map id κ' (r' (Prod.map id κ' p))) := by
    calc Prod.map id κ' (r' (Prod.map id κ' (r' p)))
        = r' (Prod.map id κ' (r' (Prod.map id κ' (Prod.map id κ (r (Prod.map id κ (r
            (Prod.map id κ' (r' (Prod.map id κ' (r' p))))))))))) := by
          simp only [hml _, hrl _]
      _ = r' (Prod.map id κ' (r' (Prod.map id κ' (r (Prod.map id κ (r (Prod.map id κ
            (Prod.map id κ' (r' (Prod.map id κ' (r' p))))))))))) := by
          rw [← hstep]
      _ = r' (Prod.map id κ' (r' (Prod.map id κ' p))) := by rw [← hp]
  exact hcancel.symm

/-- If $r : X \times X \to X \times X$ is bijective and $\kappa : X \to X$ is a bijective
reflection for $r$, then $\kappa^{-1}$ is a bijective reflection for $r^{-1}$. -/
theorem IsReflection.inv_of_bijective {r : X × X → X × X} {κ : X → X}
    (hr : Function.Bijective r) (hκ : κ ∈ bijReflectionSet r) :
    ((Equiv.ofBijective κ hκ.2).symm : X → X) ∈
      bijReflectionSet ((Equiv.ofBijective r hr).symm : X × X → X × X) := by
  let er := Equiv.ofBijective r hr
  let eκ := Equiv.ofBijective κ hκ.2
  exact ⟨hκ.1.of_leftInverse_rightInverse er.symm_apply_apply er.apply_symm_apply
    eκ.symm_apply_apply eκ.apply_symm_apply, eκ.symm.bijective⟩

/-- Auxiliary map $t(x, y) = \lambda_{\lambda_x(y)}(\kappa(\rho_y(x)))$ associated with $r$ and
$\kappa$. -/
def reflT (r : X × X → X × X) (κ : X → X) (x y : X) : X :=
  ybeLeft r (ybeLeft r x y) (κ (ybeRight r y x))

lemma reflT_def (r : X × X → X × X) (κ : X → X) (x y : X) :
    reflT r κ x y = ybeLeft r (ybeLeft r x y) (κ (ybeRight r y x)) := rfl

@[simp, grind =] lemma reflT_apply (r : X × X → X × X) (κ : X → X) (x y : X) :
    reflT r κ x y = ybeLeft r (ybeLeft r x y) (κ (ybeRight r y x)) := rfl

/-- Auxiliary map $q(x, y) = \rho_{\kappa(\rho_y(x))}(\lambda_x(y))$ associated with $r$ and
$\kappa$. -/
def reflQ (r : X × X → X × X) (κ : X → X) (x y : X) : X :=
  ybeRight r (κ (ybeRight r y x)) (ybeLeft r x y)

lemma reflQ_def (r : X × X → X × X) (κ : X → X) (x y : X) :
    reflQ r κ x y = ybeRight r (κ (ybeRight r y x)) (ybeLeft r x y) := rfl

@[simp, grind =] lemma reflQ_apply (r : X × X → X × X) (κ : X → X) (x y : X) :
    reflQ r κ x y = ybeRight r (κ (ybeRight r y x)) (ybeLeft r x y) := rfl

/-- A map $\kappa : X \to X$ is a reflection for $r$ if and only if the identities
$t(x, \kappa(y)) = t(x, y)$ and $q(x, \kappa(y)) = \kappa(q(x, y))$ hold for all $x, y \in X$. -/
theorem isReflection_iff_reflT_reflQ (r : X × X → X × X) (κ : X → X) :
    IsReflection r κ ↔
      (∀ x y : X, reflT r κ x (κ y) = reflT r κ x y) ∧
      (∀ x y : X, reflQ r κ x (κ y) = κ (reflQ r κ x y)) := by
  rw [isReflection_iff_forall]
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hxy := congr_arg Prod.fst (h x y)
      exact hxy
    · have hxy := congr_arg Prod.snd (h x y)
      exact hxy
  · rintro ⟨ht, hq⟩ x y
    exact Prod.ext (ht x y) (hq x y)

/-- For an involutive left non-degenerate solution $r$, a map $\kappa : X \to X$ is a reflection
for $r$ if and only if $t(x, \kappa(y)) = t(x, y)$ for all $x, y \in X$. -/
theorem isReflection_iff_reflT_of_involutive_leftNondegenerate {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r) (κ : X → X) :
    IsReflection r κ ↔ ∀ x y : X, reflT r κ x (κ y) = reflT r κ x y := by
  rw [isReflection_iff_reflT_reflQ]
  refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun x y ↦ ?_⟩⟩
  have hfst : ∀ a b : X, ybeLeft r (ybeLeft r a b) (ybeRight r b a) = a := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.fst (hinv.2 (a, b))
  have hsnd : ∀ a b : X, ybeRight r (ybeRight r b a) (ybeLeft r a b) = b := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.snd (hinv.2 (a, b))
  have h1 : ybeLeft r (reflT r κ x y) (κ (reflQ r κ x y)) = ybeLeft r x (κ y) := by
    have hstep := ht (ybeLeft r x y) (ybeRight r y x)
    rw [reflT_apply, reflQ_apply]
    simp only [reflT_apply, hfst, hsnd] at hstep
    exact hstep
  have h2 : ybeLeft r (reflT r κ x y) (reflQ r κ x (κ y)) = ybeLeft r x (κ y) := by
    rw [← ht x y]
    exact hfst (ybeLeft r x (κ y)) (κ (ybeRight r (κ y) x))
  exact (hl (reflT r κ x y)).1 (h2.trans h1.symm)

/-- For an involutive right non-degenerate solution $r$, a map $\kappa : X \to X$ is a reflection
for $r$ if and only if $q(x, \kappa(y)) = \kappa(q(x, y))$ for all $x, y \in X$. -/
theorem isReflection_iff_reflQ_of_involutive_rightNondegenerate {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r) (κ : X → X) :
    IsReflection r κ ↔ ∀ x y : X, reflQ r κ x (κ y) = κ (reflQ r κ x y) := by
  rw [isReflection_iff_reflT_reflQ]
  refine ⟨fun h ↦ h.2, fun hq ↦ ⟨fun x y ↦ ?_, hq⟩⟩
  have hfst : ∀ a b : X, ybeLeft r (ybeLeft r a b) (ybeRight r b a) = a := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.fst (hinv.2 (a, b))
  have hsnd : ∀ a b : X, ybeRight r (ybeRight r b a) (ybeLeft r a b) = b := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.snd (hinv.2 (a, b))
  have h1 : ybeRight r (κ (reflQ r κ x y)) (reflT r κ x y) = κ (ybeRight r (κ y) x) := by
    have hstep := hq (ybeLeft r x y) (ybeRight r y x)
    rw [reflQ_apply, reflT_apply]
    simp only [reflQ_apply, hfst, hsnd] at hstep
    exact hstep
  have h2 : ybeRight r (κ (reflQ r κ x y)) (reflT r κ x (κ y)) = κ (ybeRight r (κ y) x) := by
    rw [← hq x y]
    exact hsnd (ybeLeft r x (κ y)) (κ (ybeRight r (κ y) x))
  exact (hr (κ (reflQ r κ x y))).1 (h2.trans h1.symm)

/-- A map $\kappa : X \to X$ is $\lambda$-centralizing for $r$ if
$\lambda_x \circ \kappa = \kappa \circ \lambda_x$ for all $x \in X$. -/
def IsLambdaCentralizing (r : X × X → X × X) (κ : X → X) : Prop :=
  ∀ x y : X, ybeLeft r x (κ y) = κ (ybeLeft r x y)

lemma isLambdaCentralizing_def (r : X × X → X × X) (κ : X → X) :
    IsLambdaCentralizing r κ = ∀ x y : X, ybeLeft r x (κ y) = κ (ybeLeft r x y) := rfl

@[simp, grind =] lemma isLambdaCentralizing_iff (r : X × X → X × X) (κ : X → X) :
    IsLambdaCentralizing r κ ↔ ∀ x y : X, ybeLeft r x (κ y) = κ (ybeLeft r x y) := Iff.rfl

/-- A map $\kappa : X \to X$ is $\rho$-centralizing for $r$ if
$\rho_y \circ \kappa = \kappa \circ \rho_y$ for all $y \in X$. -/
def IsRhoCentralizing (r : X × X → X × X) (κ : X → X) : Prop :=
  ∀ y x : X, ybeRight r y (κ x) = κ (ybeRight r y x)

lemma isRhoCentralizing_def (r : X × X → X × X) (κ : X → X) :
    IsRhoCentralizing r κ = ∀ y x : X, ybeRight r y (κ x) = κ (ybeRight r y x) := rfl

@[simp, grind =] lemma isRhoCentralizing_iff (r : X × X → X × X) (κ : X → X) :
    IsRhoCentralizing r κ ↔ ∀ y x : X, ybeRight r y (κ x) = κ (ybeRight r y x) := Iff.rfl

/-- A map $\kappa : X \to X$ is $\lambda$-invariant for $r$ if $\lambda_{\kappa(x)} = \lambda_x$
for all $x \in X$. -/
def IsLambdaInvariant (r : X × X → X × X) (κ : X → X) : Prop :=
  ∀ x y : X, ybeLeft r (κ x) y = ybeLeft r x y

lemma isLambdaInvariant_def (r : X × X → X × X) (κ : X → X) :
    IsLambdaInvariant r κ = ∀ x y : X, ybeLeft r (κ x) y = ybeLeft r x y := rfl

@[simp, grind =] lemma isLambdaInvariant_iff (r : X × X → X × X) (κ : X → X) :
    IsLambdaInvariant r κ ↔ ∀ x y : X, ybeLeft r (κ x) y = ybeLeft r x y := Iff.rfl

/-- A map $\kappa : X \to X$ is $\rho$-invariant for $r$ if $\rho_{\kappa(y)} = \rho_y$ for all
$y \in X$. -/
def IsRhoInvariant (r : X × X → X × X) (κ : X → X) : Prop :=
  ∀ y x : X, ybeRight r (κ y) x = ybeRight r y x

lemma isRhoInvariant_def (r : X × X → X × X) (κ : X → X) :
    IsRhoInvariant r κ = ∀ y x : X, ybeRight r (κ y) x = ybeRight r y x := rfl

@[simp, grind =] lemma isRhoInvariant_iff (r : X × X → X × X) (κ : X → X) :
    IsRhoInvariant r κ ↔ ∀ y x : X, ybeRight r (κ y) x = ybeRight r y x := Iff.rfl

/-- For an involutive left non-degenerate solution $r$, every $\lambda$-centralizing map is a
reflection for $r$. -/
theorem IsLambdaCentralizing.isReflection_of_involutive_leftNondegenerate {r : X × X → X × X}
    {κ : X → X} (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r)
    (hκ : IsLambdaCentralizing r κ) : IsReflection r κ := by
  rw [isReflection_iff_reflT_of_involutive_leftNondegenerate hinv hl]
  have hfst : ∀ a b : X, ybeLeft r (ybeLeft r a b) (ybeRight r b a) = a := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.fst (hinv.2 (a, b))
  have hkey : ∀ a b : X, ybeLeft r (ybeLeft r a b) (κ (ybeRight r b a)) = κ a := fun a b ↦ by
    rw [hκ (ybeLeft r a b) (ybeRight r b a), hfst a b]
  intro x y
  simp only [reflT_apply, hkey x (κ y), hkey x y]

/-- For an involutive right non-degenerate solution $r$, every $\rho$-invariant map is a
reflection for $r$. -/
theorem IsRhoInvariant.isReflection_of_involutive_rightNondegenerate {r : X × X → X × X}
    {κ : X → X} (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r)
    (hκ : IsRhoInvariant r κ) : IsReflection r κ := by
  rw [isReflection_iff_reflQ_of_involutive_rightNondegenerate hinv hr]
  have hsnd : ∀ a b : X, ybeRight r (ybeRight r b a) (ybeLeft r a b) = b := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.snd (hinv.2 (a, b))
  intro x y
  rw [reflQ_apply, reflQ_apply, (isRhoInvariant_iff r κ).mp hκ (ybeRight r (κ y) x), hsnd,
    (isRhoInvariant_iff r κ).mp hκ (ybeRight r y x), hsnd]

/-- Equivalence invariance of $\lambda$-centralizing maps under `YangBaxter.SolEquiv`. -/
theorem isLambdaCentralizing_conj_solEquiv_iff {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) :
    IsLambdaCentralizing r κ ↔ IsLambdaCentralizing s (fun y ↦ φ (κ (SolEquiv.symm φ y))) := by
  have hmap : ∀ a b : X, ybeLeft s (φ a) (φ b) = φ (ybeLeft r a b) := fun a b ↦ by
    simpa only [ybeLeft_apply] using congr_arg Prod.fst (φ.map_pair a b)
  rw [isLambdaCentralizing_iff, isLambdaCentralizing_iff]
  constructor
  · intro h u v
    have hu : u = φ (SolEquiv.symm φ u) := (φ.apply_symm_apply u).symm
    have hv : v = φ (SolEquiv.symm φ v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [hu]
    rw [hmap, h]
    conv_rhs => rw [hu, hv, hmap, SolEquiv.symm_apply_apply]
  · intro h a b
    have h' := h (φ a) (φ b)
    simp only [SolEquiv.symm_apply_apply, hmap] at h'
    exact φ.injective h'

/-- Equivalence invariance of $\rho$-centralizing maps under `YangBaxter.SolEquiv`. -/
theorem isRhoCentralizing_conj_solEquiv_iff {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) :
    IsRhoCentralizing r κ ↔ IsRhoCentralizing s (fun y ↦ φ (κ (SolEquiv.symm φ y))) := by
  have hmap : ∀ b a : X, ybeRight s (φ b) (φ a) = φ (ybeRight r b a) := fun b a ↦ by
    simpa only [ybeRight_apply] using congr_arg Prod.snd (φ.map_pair a b)
  rw [isRhoCentralizing_iff, isRhoCentralizing_iff]
  constructor
  · intro h u v
    have hu : u = φ (SolEquiv.symm φ u) := (φ.apply_symm_apply u).symm
    have hv : v = φ (SolEquiv.symm φ v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [hu]
    rw [hmap, h]
    conv_rhs => rw [hu, hv, hmap, SolEquiv.symm_apply_apply]
  · intro h b a
    have h' := h (φ b) (φ a)
    simp only [SolEquiv.symm_apply_apply, hmap] at h'
    exact φ.injective h'

/-- Equivalence invariance of $\lambda$-invariant maps under `YangBaxter.SolEquiv`. -/
theorem isLambdaInvariant_conj_solEquiv_iff {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) :
    IsLambdaInvariant r κ ↔ IsLambdaInvariant s (fun y ↦ φ (κ (SolEquiv.symm φ y))) := by
  have hmap : ∀ a b : X, ybeLeft s (φ a) (φ b) = φ (ybeLeft r a b) := fun a b ↦ by
    simpa only [ybeLeft_apply] using congr_arg Prod.fst (φ.map_pair a b)
  rw [isLambdaInvariant_iff, isLambdaInvariant_iff]
  constructor
  · intro h u v
    have hu : u = φ (SolEquiv.symm φ u) := (φ.apply_symm_apply u).symm
    have hv : v = φ (SolEquiv.symm φ v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [hv]
    rw [hmap, h]
    conv_rhs => rw [hu, hv, hmap]
  · intro h a b
    have h' := h (φ a) (φ b)
    simp only [SolEquiv.symm_apply_apply, hmap] at h'
    exact φ.injective h'

/-- Equivalence invariance of $\rho$-invariant maps under `YangBaxter.SolEquiv`. -/
theorem isRhoInvariant_conj_solEquiv_iff {r : X × X → X × X} {s : Y × Y → Y × Y}
    (φ : SolEquiv r s) (κ : X → X) :
    IsRhoInvariant r κ ↔ IsRhoInvariant s (fun y ↦ φ (κ (SolEquiv.symm φ y))) := by
  have hmap : ∀ a b : X, ybeRight s (φ b) (φ a) = φ (ybeRight r b a) := fun a b ↦ by
    simpa only [ybeRight_apply] using congr_arg Prod.snd (φ.map_pair a b)
  rw [isRhoInvariant_iff, isRhoInvariant_iff]
  constructor
  · intro h u v
    have hu : u = φ (SolEquiv.symm φ u) := (φ.apply_symm_apply u).symm
    have hv : v = φ (SolEquiv.symm φ v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [hv]
    rw [hmap, h]
    conv_rhs => rw [hu, hv, hmap]
  · intro h b a
    have h' := h (φ b) (φ a)
    simp only [SolEquiv.symm_apply_apply, hmap] at h'
    exact φ.injective h'

/-- For a left non-degenerate solution $r$ and a $\rho$-invariant map $\kappa$, $\kappa$ is
$\lambda$-invariant if and only if $\lambda_{\lambda_x(\kappa(y))} = \lambda_{\lambda_x(y)}$ for
all $x, y \in X$. -/
theorem isLambdaInvariant_iff_left_comp_of_leftNondegenerate_rhoInvariant {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) {κ : X → X} (hrho : IsRhoInvariant r κ) :
    IsLambdaInvariant r κ ↔
      ∀ x y z : X, ybeLeft r (ybeLeft r x (κ y)) z = ybeLeft r (ybeLeft r x y) z := by
  constructor
  · intro hlam x y z
    obtain ⟨w, hw⟩ := (hsol.2 (ybeRight r y x)).2 z
    rw [← hw]
    have h1 := ybe_y1 hsol.1 x (κ y) w
    have h2 := ybe_y1 hsol.1 x y w
    rw [(isLambdaInvariant_iff r κ).mp hlam y w, (isRhoInvariant_iff r κ).mp hrho y x] at h1
    exact h1.symm.trans h2
  · intro h x y
    have h1 : ∀ a b c : X,
        ybeLeft r a (ybeLeft r (κ b) c) = ybeLeft r a (ybeLeft r b c) := fun a b c ↦ by
      rw [ybe_y1 hsol.1 a (κ b) c, ybe_y1 hsol.1 a b c, (isRhoInvariant_iff r κ).mp hrho b a, h a b]
    exact (hsol.2 x).1 (h1 x x y)

/-- For a right non-degenerate solution $r$ and a $\lambda$-invariant map $\kappa$, $\kappa$ is
$\rho$-invariant if and only if $\rho_{\rho_x(\kappa(y))} = \rho_{\rho_x(y)}$ for all
$x, y \in X$. -/
theorem isRhoInvariant_iff_right_comp_of_rightNondegenerate_lambdaInvariant {r : X × X → X × X}
    (hsol : IsRightNondegenerateYBESolution r) {κ : X → X} (hlam : IsLambdaInvariant r κ) :
    IsRhoInvariant r κ ↔
      ∀ x y z : X, ybeRight r (ybeRight r x (κ y)) z = ybeRight r (ybeRight r x y) z := by
  constructor
  · intro hrho x y z
    obtain ⟨w, hw⟩ := (hsol.2 (ybeLeft r y x)).2 z
    rw [← hw]
    have h1 := ybe_y3 hsol.1 w (κ y) x
    have h2 := ybe_y3 hsol.1 w y x
    rw [(isRhoInvariant_iff r κ).mp hrho y w, (isLambdaInvariant_iff r κ).mp hlam y x] at h1
    exact h1.symm.trans h2
  · intro h x y
    have h1 : ∀ a b c : X,
        ybeRight r a (ybeRight r (κ b) c) = ybeRight r a (ybeRight r b c) := fun a b c ↦ by
      rw [ybe_y3 hsol.1 c (κ b) a, ybe_y3 hsol.1 c b a,
        (isLambdaInvariant_iff r κ).mp hlam b a, h a b]
    exact (hsol.2 x).1 (h1 x x y)

/-- For an involutive left non-degenerate solution $r$, if
$\lambda_{\lambda_x(\kappa(y))} = \lambda_{\lambda_x(y)}$ for all $x, y \in X$, then $\kappa$ is
a $\rho$-invariant reflection for $r$. -/
theorem isReflection_and_isRhoInvariant_of_involutive_leftNondegenerate {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hl : IsLeftNondegenerate r) {κ : X → X}
    (h : ∀ x y z : X, ybeLeft r (ybeLeft r x (κ y)) z = ybeLeft r (ybeLeft r x y) z) :
    IsReflection r κ ∧ IsRhoInvariant r κ := by
  have hfst : ∀ a b : X, ybeLeft r (ybeLeft r a b) (ybeRight r b a) = a := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.fst (hinv.2 (a, b))
  have hrho : IsRhoInvariant r κ := by
    intro y x
    apply (hl (ybeLeft r x y)).1
    rw [hfst x y, ← h x y (ybeRight r (κ y) x), hfst x (κ y)]
  refine ⟨?_, hrho⟩
  rw [isReflection_iff_reflT_of_involutive_leftNondegenerate hinv hl]
  intro x y
  rw [reflT_apply, reflT_apply, (isRhoInvariant_iff r κ).mp hrho y x, h x y (κ (ybeRight r y x))]

/-- For an involutive right non-degenerate solution $r$, if
$\rho_{\rho_x(\kappa(y))} = \rho_{\rho_x(y)}$ for all $x, y \in X$, then $\kappa$ is a
$\rho$-invariant reflection for $r$. -/
theorem isReflection_and_isRhoInvariant_of_involutive_rightNondegenerate {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hr : IsRightNondegenerate r) {κ : X → X}
    (h : ∀ x y z : X, ybeRight r (ybeRight r x (κ y)) z = ybeRight r (ybeRight r x y) z) :
    IsReflection r κ ∧ IsRhoInvariant r κ := by
  have hsnd : ∀ a b : X, ybeRight r (ybeRight r b a) (ybeLeft r a b) = b := fun a b ↦ by
    simpa only [ybeLeft_apply, ybeRight_apply] using congr_arg Prod.snd (hinv.2 (a, b))
  have hlam : IsLambdaInvariant r κ := by
    intro x y
    apply (hr (ybeRight r y x)).1
    rw [hsnd x y, ← h y x (ybeLeft r (κ x) y), hsnd (κ x) y]
  have hrho : IsRhoInvariant r κ :=
    (isRhoInvariant_iff_right_comp_of_rightNondegenerate_lambdaInvariant ⟨hinv.1, hr⟩ hlam).mpr h
  exact ⟨hrho.isReflection_of_involutive_rightNondegenerate hinv hr, hrho⟩

end Reflections

end Papers.arxiv_2405_19105
