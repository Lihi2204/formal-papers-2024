module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter F. Faul, Zurab Janelidze, Gideo
   Joubert, "The Reverse Representation Problem", arXiv:2410.00146v1,
   https://arxiv.org/abs/2410.00146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_00146/README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Operations

/-!
# The Reverse Representation Problem for Semigroups (Section 2 & Core Carriers)

This module formalizes Section 2 ("The Reverse Representation Problem for Semigroups") and the
shared algebraic carriers for *The Reverse Representation Problem* (`arXiv:2410.00146v1`) by
Peter F. Faul, Zurab Janelidze, and Gideo Joubert.

## Source correspondence
- Representing map $\varphi_{\mathbf{X}} : \mathbf{X} \to (\mathrm{End}(X), \circ)$ and
  representation subsemigroup $\mathbf{S} = \varphi_{\mathbf{X}}(X)$
  (`ReverseRepresentation.tex`, L162–164).
- Canonical $\mathbf{S}$-actions $\varepsilon_{\mathbf{S}}$ (evaluation on $X$) and
  $\circ_{\mathbf{S}}$ (composition on $\mathbf{S}$) (`ReverseRepresentation.tex`, L164).
- **Proposition 2.1** (`\label{prp:repact}`, `ReverseRepresentation.tex`, L166–178):
  `representingMapToSubsemigroup_isActionSurj`.
- **Definition 2.2** (`ReverseRepresentation.tex`, L180–182): `GeneralUnrepresentation` and
  `Unrepresentation` (faithful unrepresentations per Section 3, L257–265).
- **Corollary 2.3** (`\label{cor:fun}`, `ReverseRepresentation.tex`, L186–188):
  `generalUnrepToActionSurj`.
- **Proposition 2.4** (`\label{prp:actmul}`, `ReverseRepresentation.tex`, L194–217):
  `ActionHom.inducedSemigroup`, `ActionHom.map_inducedMul`,
  `ActionSurj.representationSubsemigroup_eq`.
- **Corollary 2.5** (`ReverseRepresentation.tex`, L219–221): `actionSurjToGeneralUnrep`.
- **Proposition 2.6** (`ReverseRepresentation.tex`, L223–239): `actionSurjEquivGeneralUnrep`.
- **Remark 2.7** (`ReverseRepresentation.tex`, L241–248): `actionHomEquivCompatibleSemigroup`.
-/

public section

namespace Papers.arxiv_2410_00146

universe u

variable {X : Type u}

/-! ### 1. The Representing Map and Transformation Semigroups -/

/-- The left Cayley representing homomorphism $\varphi_{\mathbf{X}} : X \to_{\mathrm{n}*}
\mathrm{End}(X)$ of a semigroup $(X, \cdot)$, defined by $\varphi_{\mathbf{X}}(x)(y) = x \cdot y$
(`ReverseRepresentation.tex`, L162). -/
def representingMap (X : Type u) [Semigroup X] : X →ₙ* Function.End X where
  toFun x y := x * y
  map_mul' x y := by
    funext z
    exact mul_assoc x y z

lemma representingMap_def (X : Type u) [Semigroup X] :
    (representingMap X : X → X → X) = fun x y ↦ x * y := by rfl

@[simp, grind =]
theorem representingMap_apply [Semigroup X] (x y : X) :
    representingMap X x y = x * y := by rfl

/-- The *representation* $\mathbf{S} = \varphi_{\mathbf{X}}(X) \le (\mathrm{End}(X), \circ)$ of a
semigroup $(X, \cdot)$ (`ReverseRepresentation.tex`, L162). -/
def representationSubsemigroup (X : Type u) [Semigroup X] : Subsemigroup (Function.End X) :=
  Subsemigroup.map (representingMap X) ⊤

lemma representationSubsemigroup_def (X : Type u) [Semigroup X] :
    representationSubsemigroup X = Subsemigroup.map (representingMap X) ⊤ := by rfl

@[simp, grind =]
theorem mem_representationSubsemigroup_iff [Semigroup X] {f : Function.End X} :
    f ∈ representationSubsemigroup X ↔ ∃ x : X, representingMap X x = f := by
  simp [representationSubsemigroup]

/-- The representing map $\varphi_{\mathbf{X}} : X \to \mathbf{S}$ corestricted to its image
$\mathbf{S} = \varphi_{\mathbf{X}}(X)$ (`ReverseRepresentation.tex`, L162). -/
def representingMapToSubsemigroup (X : Type u) [Semigroup X] :
    X →ₙ* representationSubsemigroup X where
  toFun x := ⟨representingMap X x, mem_representationSubsemigroup_iff.mpr ⟨x, rfl⟩⟩
  map_mul' x y := by
    apply Subtype.ext
    funext z
    exact mul_assoc x y z

@[simp, grind =]
theorem representingMapToSubsemigroup_coe [Semigroup X] (x : X) :
    (representingMapToSubsemigroup X x : representationSubsemigroup X).1 =
      representingMap X x := by rfl

@[simp, grind =]
theorem representingMapToSubsemigroup_apply [Semigroup X] (x y : X) :
    (representingMapToSubsemigroup X x : representationSubsemigroup X).1 y = x * y := by rfl

/-- Corestricted representing map $\varphi_{\mathbf{X}} : X \to \mathbf{S}$ is surjective
(`ReverseRepresentation.tex`, L171). -/
theorem representingMapToSubsemigroup_surjective (X : Type u) [Semigroup X] :
    Function.Surjective (representingMapToSubsemigroup X) := by
  rintro ⟨f, hf⟩
  rcases mem_representationSubsemigroup_iff.mp hf with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-! ### 2. Canonical Actions of a Transformation Semigroup -/

/-- The evaluation action $\varepsilon_{\mathbf{S}} : \mathbf{S} \times X \to X$ of a
transformation semigroup $\mathbf{S} \le (\mathrm{End}(X), \circ)$, given by
$(f, x) \mapsto f(x)$ (`ReverseRepresentation.tex`, L164). -/
def evalAction (S : Subsemigroup (Function.End X)) (f : S) (x : X) : X :=
  f.1 x

lemma evalAction_def (S : Subsemigroup (Function.End X)) :
    evalAction S = fun (f : S) (x : X) ↦ f.1 x := by rfl

@[simp, grind =]
theorem evalAction_apply (S : Subsemigroup (Function.End X)) (f : S) (x : X) :
    evalAction S f x = f.1 x := by rfl

theorem evalAction_mul (S : Subsemigroup (Function.End X)) (f g : S) (x : X) :
    evalAction S (f * g) x = evalAction S f (evalAction S g x) := by rfl

/-- The composition action $\circ_{\mathbf{S}} : \mathbf{S} \times \mathbf{S} \to \mathbf{S}$ of a
transformation semigroup $\mathbf{S} \le (\mathrm{End}(X), \circ)$ on itself by left composition
(`ReverseRepresentation.tex`, L164). -/
def compAction (S : Subsemigroup (Function.End X)) (f g : S) : S :=
  f * g

lemma compAction_def (S : Subsemigroup (Function.End X)) :
    compAction S = fun f g : S ↦ f * g := by rfl

@[simp, grind =]
theorem compAction_apply (S : Subsemigroup (Function.End X)) (f g : S) :
    compAction S f g = f * g := by rfl

theorem compAction_mul (S : Subsemigroup (Function.End X)) (f g h : S) :
    compAction S (f * g) h = compAction S f (compAction S g h) :=
  mul_assoc f g h

/-! ### 3. Action Morphisms $\mathrm{Hom}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$,
$\mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$, and
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ -/

/-- A homomorphism of $\mathbf{S}$-actions $\varphi \in
\mathrm{Hom}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ is a function $\varphi : X \to
\mathbf{S}$ such that $\varphi(f(x)) = f \circ \varphi(x)$ for all $f \in \mathbf{S}$ and $x \in X$
(`ReverseRepresentation.tex`, L173–175, L195–198). -/
structure ActionHom (S : Subsemigroup (Function.End X)) where
  /-- Underlying map $\varphi : X \to \mathbf{S}$. -/
  toFun : X → S
  /-- Equivariance $\varphi(\varepsilon_{\mathbf{S}}(f, x)) = \circ_{\mathbf{S}}(f, \varphi(x))$. -/
  map_smul' : ∀ (f : S) (x : X), toFun (evalAction S f x) = compAction S f (toFun x)

instance (S : Subsemigroup (Function.End X)) : CoeFun (ActionHom S) (fun _ ↦ X → S) :=
  ⟨ActionHom.toFun⟩

@[ext]
theorem ActionHom.ext {S : Subsemigroup (Function.End X)} {φ₁ φ₂ : ActionHom S}
    (h : ∀ x : X, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  cases φ₁
  cases φ₂
  congr
  exact funext h

@[simp, grind =]
theorem ActionHom.map_eval {S : Subsemigroup (Function.End X)} (φ : ActionHom S)
    (f : S) (x : X) : φ (f.1 x) = f * φ x :=
  φ.map_smul' f x

theorem ActionHom.map_evalAction {S : Subsemigroup (Function.End X)} (φ : ActionHom S)
    (f : S) (x : X) : φ (evalAction S f x) = compAction S f (φ x) :=
  φ.map_smul' f x

/-- A surjective homomorphism of $\mathbf{S}$-actions $\varphi \in
\mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ (`ReverseRepresentation.tex`, L187). -/
structure ActionSurj (S : Subsemigroup (Function.End X)) extends ActionHom S where
  /-- Surjectivity of $\varphi : X \to \mathbf{S}$. -/
  surjective' : Function.Surjective toFun

instance (S : Subsemigroup (Function.End X)) : CoeFun (ActionSurj S) (fun _ ↦ X → S) :=
  ⟨fun φ ↦ φ.toFun⟩

@[ext]
theorem ActionSurj.ext {S : Subsemigroup (Function.End X)} {φ₁ φ₂ : ActionSurj S}
    (h : ∀ x : X, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  rcases φ₁ with ⟨a₁, s₁⟩
  rcases φ₂ with ⟨a₂, s₂⟩
  congr
  exact ActionHom.ext h

theorem ActionSurj.map_eval {S : Subsemigroup (Function.End X)} (φ : ActionSurj S)
    (f : S) (x : X) : φ (f.1 x) = f * φ x :=
  φ.map_smul' f x

theorem ActionSurj.surjective {S : Subsemigroup (Function.End X)} (φ : ActionSurj S) :
    Function.Surjective φ :=
  φ.surjective'

/-- An isomorphism of $\mathbf{S}$-actions $\varphi \in
\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ (`ReverseRepresentation.tex`, L264). -/
structure ActionIso (S : Subsemigroup (Function.End X)) where
  /-- Underlying bijection $\varphi : X \simeq \mathbf{S}$. -/
  toEquiv : X ≃ S
  /-- Equivariance $\varphi(f(x)) = f \circ \varphi(x)$. -/
  map_smul' : ∀ (f : S) (x : X), toEquiv (evalAction S f x) = compAction S f (toEquiv x)

instance (S : Subsemigroup (Function.End X)) : CoeFun (ActionIso S) (fun _ ↦ X → S) :=
  ⟨fun φ ↦ φ.toEquiv⟩

@[ext]
theorem ActionIso.ext {S : Subsemigroup (Function.End X)} {φ₁ φ₂ : ActionIso S}
    (h : ∀ x : X, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  rcases φ₁ with ⟨e₁, m₁⟩
  rcases φ₂ with ⟨e₂, m₂⟩
  congr
  exact Equiv.ext h

@[simp, grind =]
theorem ActionIso.map_eval {S : Subsemigroup (Function.End X)} (φ : ActionIso S)
    (f : S) (x : X) : φ (f.1 x) = f * φ x :=
  φ.map_smul' f x

/-- Coercion of an `ActionIso S` to an `ActionSurj S`. -/
def ActionIso.toActionSurj {S : Subsemigroup (Function.End X)} (φ : ActionIso S) :
    ActionSurj S where
  toFun := φ
  map_smul' := φ.map_smul'
  surjective' := φ.toEquiv.surjective

@[simp, grind =]
theorem ActionIso.toActionSurj_apply {S : Subsemigroup (Function.End X)} (φ : ActionIso S)
    (x : X) : φ.toActionSurj x = φ x := by rfl

theorem ActionIso.apply_symm_apply {S : Subsemigroup (Function.End X)} (φ : ActionIso S)
    (f : S) : φ (φ.toEquiv.symm f) = f :=
  φ.toEquiv.apply_symm_apply f

theorem ActionIso.symm_apply_apply {S : Subsemigroup (Function.End X)} (φ : ActionIso S)
    (x : X) : φ.toEquiv.symm (φ x) = x :=
  φ.toEquiv.symm_apply_apply x

/-- The inverse $\varphi^{-1} : \mathbf{S} \to X$ of an `ActionIso S` is equivariant:
$\varphi^{-1}(f \circ g) = f(\varphi^{-1}(g))$. -/
@[simp, grind =]
theorem ActionIso.symm_map_mul {S : Subsemigroup (Function.End X)} (φ : ActionIso S)
    (f g : S) : φ.toEquiv.symm (f * g) = f.1 (φ.toEquiv.symm g) := by
  apply φ.toEquiv.injective
  rw [φ.apply_symm_apply, φ.map_eval, φ.apply_symm_apply]

/-! ### 4. Proposition 2.1, Definition 2.2, Corollary 2.3 -/

/-- **Proposition 2.1** (`\label{prp:repact}`, `ReverseRepresentation.tex`, L166–178):
Let $\mathbf{X} = (X, \cdot)$ be a semigroup and $\mathbf{S}$ its representation. Then the
representing map $\varphi_{\mathbf{X}} : (X, \cdot) \to \mathbf{S}$ is a surjective homomorphism of
the canonical $\mathbf{S}$-actions $\varepsilon_{\mathbf{S}}$ and $\circ_{\mathbf{S}}$. -/
def representingMapActionSurj (X : Type u) [Semigroup X] :
    ActionSurj (representationSubsemigroup X) where
  toFun x := representingMapToSubsemigroup X x
  map_smul' := by
    rintro ⟨f, hf⟩ x
    rcases mem_representationSubsemigroup_iff.mp hf with ⟨w, rfl⟩
    apply Subtype.ext
    funext y
    exact mul_assoc w x y
  surjective' := representingMapToSubsemigroup_surjective X

@[simp, grind =]
theorem representingMapActionSurj_apply [Semigroup X] (x : X) :
    representingMapActionSurj X x = representingMapToSubsemigroup X x := by rfl

/-- **Proposition 2.1** (commutativity of the action diagram, `ReverseRepresentation.tex`,
L166–178): for every semigroup $(X, \cdot)$, $\varphi_{\mathbf{X}} : X \to \mathbf{S}$ is surjective
and satisfies $\varphi_{\mathbf{X}}(\varepsilon_{\mathbf{S}}(f, x)) =
\circ_{\mathbf{S}}(f, \varphi_{\mathbf{X}}(x))$ for all $f \in \mathbf{S}$ and $x \in X$. -/
theorem representingMapToSubsemigroup_isActionSurj (X : Type u) [Semigroup X] :
    Function.Surjective (representingMapToSubsemigroup X) ∧
      ∀ (f : representationSubsemigroup X) (x : X),
        representingMapToSubsemigroup X (evalAction (representationSubsemigroup X) f x) =
          compAction (representationSubsemigroup X) f (representingMapToSubsemigroup X x) :=
  ⟨representingMapToSubsemigroup_surjective X, (representingMapActionSurj X).map_smul'⟩

/-- **Definition 2.2** (`ReverseRepresentation.tex`, L180–182):
The set $\mathcal{S}(\mathbf{S})$ of *unrepresentations* of a transformation semigroup
$\mathbf{S} \le (\mathrm{End}(X), \circ)$ in the general (not necessarily faithful) sense of
Section 2: semigroup structures $(X, \cdot)$ on $X$ whose representation subsemigroup is
$\mathbf{S}$. -/
structure GeneralUnrepresentation (S : Subsemigroup (Function.End X)) where
  /-- The semigroup structure $(X, \cdot)$ on the underlying set $X$. -/
  toSemigroup : Semigroup X
  /-- The representation of $(X, \cdot)$ equals $\mathbf{S}$. -/
  representation_eq : @representationSubsemigroup X toSemigroup = S

private theorem semigroup_ext {s₁ s₂ : Semigroup X}
    (h : ∀ x y : X, @Mul.mul X s₁.toMul x y = @Mul.mul X s₂.toMul x y) : s₁ = s₂ := by
  cases s₁ with
  | mk a₁ =>
    cases s₂ with
    | mk a₂ =>
      cases ‹Mul X›
      cases ‹Mul X›
      congr
      exact funext fun x ↦ funext (h x)

/-- Two `GeneralUnrepresentation`s are equal iff their multiplications agree. -/
@[ext]
theorem GeneralUnrepresentation.ext {S : Subsemigroup (Function.End X)}
    {U₁ U₂ : GeneralUnrepresentation S}
    (h : ∀ x y : X,
      @Mul.mul X U₁.toSemigroup.toMul x y = @Mul.mul X U₂.toSemigroup.toMul x y) :
    U₁ = U₂ := by
  rcases U₁ with ⟨s₁, r₁⟩
  rcases U₂ with ⟨s₂, r₂⟩
  have hs : s₁ = s₂ := semigroup_ext h
  subst hs
  rfl

/-- **Corollary 2.3** (`\label{cor:fun}`, `ReverseRepresentation.tex`, L186–188):
The function $\ell : \mathcal{S}(\mathbf{S}) \to
\mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ sending an unrepresentation
$\mathbf{X} = (X, \cdot)$ of $\mathbf{S}$ to its representing map $\varphi_{\mathbf{X}}$. -/
def generalUnrepToActionSurj {S : Subsemigroup (Function.End X)}
    (U : GeneralUnrepresentation S) : ActionSurj S where
  toFun x := ⟨@representingMap X U.toSemigroup x, by
    have hmem :
        @representingMap X U.toSemigroup x ∈ @representationSubsemigroup X U.toSemigroup :=
      (@mem_representationSubsemigroup_iff X U.toSemigroup _).mpr ⟨x, rfl⟩
    rwa [U.representation_eq] at hmem⟩
  map_smul' := by
    rintro ⟨f, hf⟩ x
    have hf' : f ∈ @representationSubsemigroup X U.toSemigroup :=
      U.representation_eq.symm ▸ hf
    rcases (@mem_representationSubsemigroup_iff X U.toSemigroup _).mp hf' with ⟨w, rfl⟩
    apply Subtype.ext
    funext y
    exact @mul_assoc X U.toSemigroup w x y
  surjective' := by
    rintro ⟨f, hf⟩
    have hf' : f ∈ @representationSubsemigroup X U.toSemigroup :=
      U.representation_eq.symm ▸ hf
    rcases (@mem_representationSubsemigroup_iff X U.toSemigroup _).mp hf' with ⟨x, rfl⟩
    exact ⟨x, rfl⟩

@[simp, grind =]
theorem generalUnrepToActionSurj_apply_coe {S : Subsemigroup (Function.End X)}
    (U : GeneralUnrepresentation S) (x y : X) :
    (generalUnrepToActionSurj U x : S).1 y = @Mul.mul X U.toSemigroup.toMul x y := by rfl

/-! ### 5. Proposition 2.4, Corollary 2.5, Proposition 2.6, Remark 2.7 -/

/-- **Proposition 2.4** (part 1, `ReverseRepresentation.tex`, L194–210):
Given an $\mathbf{S}$-action morphism $\varphi : X \to \mathbf{S}$, the binary operation
$x \cdot y = \varphi(x)(y)$ equips $X$ with a semigroup structure. -/
@[instance_reducible]
def ActionHom.inducedSemigroup {S : Subsemigroup (Function.End X)} (φ : ActionHom S) :
    Semigroup X where
  mul x y := (φ x).1 y
  mul_assoc x y z := by
    change (φ ((φ x).1 y)).1 z = (φ x).1 ((φ y).1 z)
    rw [φ.map_eval]
    rfl

theorem ActionHom.inducedSemigroup_mul {S : Subsemigroup (Function.End X)} (φ : ActionHom S)
    (x y : X) :
    @Mul.mul X φ.inducedSemigroup.toMul x y = (φ x).1 y := by rfl

/-- **Proposition 2.4** (part 2, `ReverseRepresentation.tex`, L199, L211–215):
With respect to the induced semigroup multiplication $x \cdot y = \varphi(x)(y)$, $\varphi : X \to
\mathbf{S}$ is a semigroup homomorphism: $\varphi(x \cdot y) = \varphi(x) \circ \varphi(y)$. -/
theorem ActionHom.map_inducedMul {S : Subsemigroup (Function.End X)} (φ : ActionHom S)
    (x y : X) :
    φ (@Mul.mul X φ.inducedSemigroup.toMul x y) = φ x * φ y :=
  φ.map_eval (φ x) y

theorem ActionHom.representingMap_inducedSemigroup {S : Subsemigroup (Function.End X)}
    (φ : ActionHom S) (x : X) :
    @representingMap X φ.inducedSemigroup x = (φ x).1 := by rfl

/-- **Proposition 2.4** (part 3, `ReverseRepresentation.tex`, L199–200,
L216): When $\varphi \in \mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ is surjective,
its image is $\mathbf{S}$ and $\varphi$ is the representing map of $(X, \cdot)$. -/
theorem ActionSurj.representationSubsemigroup_eq {S : Subsemigroup (Function.End X)}
    (φ : ActionSurj S) :
    @representationSubsemigroup X φ.toActionHom.inducedSemigroup = S := by
  ext f
  rw [@mem_representationSubsemigroup_iff X φ.toActionHom.inducedSemigroup]
  constructor
  · rintro ⟨x, rfl⟩
    exact (φ x).2
  · intro hf
    rcases φ.surjective ⟨f, hf⟩ with ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- **Corollary 2.5** (`ReverseRepresentation.tex`, L219–221):
The function $k : \mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to
\mathcal{S}(\mathbf{S})$ sending a surjective action morphism $\varphi$ to the semigroup
$(X, \varepsilon_{\mathbf{S}} \circ (\varphi \times 1_X))$. -/
def actionSurjToGeneralUnrep {S : Subsemigroup (Function.End X)} (φ : ActionSurj S) :
    GeneralUnrepresentation S where
  toSemigroup := φ.toActionHom.inducedSemigroup
  representation_eq := φ.representationSubsemigroup_eq

@[simp, grind =]
theorem generalUnrepToActionSurj_actionSurjToGeneralUnrep
    {S : Subsemigroup (Function.End X)} (φ : ActionSurj S) :
    generalUnrepToActionSurj (actionSurjToGeneralUnrep φ) = φ := by
  ext x
  rfl

@[simp, grind =]
theorem actionSurjToGeneralUnrep_generalUnrepToActionSurj
    {S : Subsemigroup (Function.End X)} (U : GeneralUnrepresentation S) :
    actionSurjToGeneralUnrep (generalUnrepToActionSurj U) = U := by
  ext x y
  rfl

/-- **Proposition 2.6** (`ReverseRepresentation.tex`, L223–239):
The function $k : \mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to
\mathcal{S}(\mathbf{S})$, $\varphi \mapsto (X, \varepsilon_{\mathbf{S}} \circ (\varphi \times 1_X))$
is a bijection with inverse $\ell$. -/
def actionSurjEquivGeneralUnrep (S : Subsemigroup (Function.End X)) :
    ActionSurj S ≃ GeneralUnrepresentation S where
  toFun := actionSurjToGeneralUnrep
  invFun := generalUnrepToActionSurj
  left_inv := generalUnrepToActionSurj_actionSurjToGeneralUnrep
  right_inv := actionSurjToGeneralUnrep_generalUnrepToActionSurj

@[simp, grind =]
theorem actionSurjEquivGeneralUnrep_apply {S : Subsemigroup (Function.End X)}
    (φ : ActionSurj S) :
    actionSurjEquivGeneralUnrep S φ = actionSurjToGeneralUnrep φ := by rfl

@[simp, grind =]
theorem actionSurjEquivGeneralUnrep_symm_apply {S : Subsemigroup (Function.End X)}
    (U : GeneralUnrepresentation S) :
    (actionSurjEquivGeneralUnrep S).symm U = generalUnrepToActionSurj U := by rfl

/-- **Proposition 2.6** (bijectivity statement, `ReverseRepresentation.tex`, L223–225):
$k : \mathrm{Surj}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to \mathcal{S}(\mathbf{S})$ is
bijective. -/
theorem actionSurjToGeneralUnrep_bijective (S : Subsemigroup (Function.End X)) :
    Function.Bijective (actionSurjToGeneralUnrep (S := S)) :=
  (actionSurjEquivGeneralUnrep S).bijective

/-- **Remark 2.7** (carrier, `ReverseRepresentation.tex`, L241–248):
The set of semigroup structures $(X, \cdot)$ on $X$ such that:
(1) the image of $\varphi_{\mathbf{X}}$ lies in $\mathbf{S}$, and
(2) $s(x \cdot y) = s(x) \cdot y$ holds for all $s \in \mathbf{S}$ and $x, y \in X$. -/
structure CompatibleSemigroup (S : Subsemigroup (Function.End X)) where
  /-- Semigroup structure on $X$. -/
  toSemigroup : Semigroup X
  /-- (1) The image of $\varphi_{\mathbf{X}}$ lies in $\mathbf{S}$. -/
  representingMap_mem : ∀ x : X, @representingMap X toSemigroup x ∈ S
  /-- (2) $s(x \cdot y) = s(x) \cdot y$ for all $s \in \mathbf{S}$ and $x, y \in X$. -/
  map_mul_left : ∀ (s : S) (x y : X),
    s.1 (@Mul.mul X toSemigroup.toMul x y) = @Mul.mul X toSemigroup.toMul (s.1 x) y

@[ext]
theorem CompatibleSemigroup.ext {S : Subsemigroup (Function.End X)}
    {C₁ C₂ : CompatibleSemigroup S}
    (h : ∀ x y : X,
      @Mul.mul X C₁.toSemigroup.toMul x y = @Mul.mul X C₂.toSemigroup.toMul x y) :
    C₁ = C₂ := by
  rcases C₁ with ⟨s₁, r₁, l₁⟩
  rcases C₂ with ⟨s₂, r₂, l₂⟩
  have hs : s₁ = s₂ := semigroup_ext h
  subst hs
  rfl

/-- **Remark 2.7** (`ReverseRepresentation.tex`, L241–248):
$\mathrm{Hom}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ is in bijection with the set of
semigroup structures on $X$ satisfying conditions (1) and (2). -/
def actionHomEquivCompatibleSemigroup (S : Subsemigroup (Function.End X)) :
    ActionHom S ≃ CompatibleSemigroup S where
  toFun φ :=
    { toSemigroup := φ.inducedSemigroup
      representingMap_mem := fun x ↦ (φ x).2
      map_mul_left := fun s x y ↦ by
        change s.1 ((φ x).1 y) = (φ (s.1 x)).1 y
        rw [φ.map_eval]
        rfl }
  invFun C :=
    { toFun := fun x ↦ ⟨@representingMap X C.toSemigroup x, C.representingMap_mem x⟩
      map_smul' := fun s x ↦ by
        apply Subtype.ext
        funext y
        exact (C.map_mul_left s x y).symm }
  left_inv φ := by
    ext x
    rfl
  right_inv C := by
    ext x y
    rfl

/-! ### 6. Faithful Semigroups and Faithful Unrepresentations (Section 3 Carriers) -/

/-- **Definition 3.1** (`ReverseRepresentation.tex`, L257–259):
A semigroup $(X, \cdot)$ is *faithful* if its representing map $\varphi_{\mathbf{X}}$ is
injective. -/
def IsFaithfulSemigroup (X : Type u) [Semigroup X] : Prop :=
  Function.Injective (representingMap X)

lemma isFaithfulSemigroup_def (X : Type u) [Semigroup X] :
    IsFaithfulSemigroup X = Function.Injective (representingMap X) := by rfl

@[simp, grind =]
theorem isFaithfulSemigroup_iff (X : Type u) [Semigroup X] :
    IsFaithfulSemigroup X ↔ ∀ ⦃x y : X⦄, (∀ z : X, x * z = y * z) → x = y := by
  constructor
  · intro h x y hxy
    apply h
    funext z
    exact hxy z
  · intro h x y hxy
    exact h fun z ↦ congrFun hxy z

/-- Every monoid is a faithful semigroup (`ReverseRepresentation.tex`, L267). -/
theorem IsFaithfulSemigroup.of_monoid (X : Type u) [Monoid X] :
    IsFaithfulSemigroup X := by
  rw [isFaithfulSemigroup_iff]
  intro x y h
  simpa using h 1

/-- From Section 3 onwards (`ReverseRepresentation.tex`, L261–265), *representation* means faithful
representation, and $\mathcal{S}(\mathbf{S})$ denotes the set of faithful semigroup structures on
$X$ with representation $\mathbf{S}$. -/
structure Unrepresentation (S : Subsemigroup (Function.End X))
    extends GeneralUnrepresentation S where
  /-- Faithfulness of the semigroup $(X, \cdot)$. -/
  faithful : @IsFaithfulSemigroup X toSemigroup

/-- Two `Unrepresentation`s are equal iff their multiplications agree. -/
@[ext]
theorem Unrepresentation.ext {S : Subsemigroup (Function.End X)}
    {U₁ U₂ : Unrepresentation S}
    (h : ∀ x y : X,
      @Mul.mul X U₁.toSemigroup.toMul x y = @Mul.mul X U₂.toSemigroup.toMul x y) :
    U₁ = U₂ := by
  rcases U₁ with ⟨g₁, f₁⟩
  rcases U₂ with ⟨g₂, f₂⟩
  have hg : g₁ = g₂ := GeneralUnrepresentation.ext h
  subst hg
  rfl

/-- Map $k : \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to \mathcal{S}(\mathbf{S})$
sending an action isomorphism $\varphi$ to the faithful unrepresentation
$(X, \varepsilon_{\mathbf{S}} \circ (\varphi \times 1_X))$
(**Corollary 3.2**, `ReverseRepresentation.tex`, L263–265). -/
def actionIsoToUnrep {S : Subsemigroup (Function.End X)} (φ : ActionIso S) :
    Unrepresentation S where
  toGeneralUnrepresentation := actionSurjToGeneralUnrep φ.toActionSurj
  faithful := by
    intro x y h
    apply φ.toEquiv.injective
    exact Subtype.ext h

/-- Map $\ell : \mathcal{S}(\mathbf{S}) \to
\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ sending a faithful unrepresentation
$\mathbf{X} = (X, \cdot)$ to its representing action isomorphism $\varphi_{\mathbf{X}}$. -/
noncomputable def unrepToActionIso {S : Subsemigroup (Function.End X)}
    (U : Unrepresentation S) : ActionIso S :=
  let φ := generalUnrepToActionSurj U.toGeneralUnrepresentation
  have hinj : Function.Injective φ := by
    intro x y h
    exact U.faithful (congrArg Subtype.val h)
  { toEquiv := Equiv.ofBijective φ ⟨hinj, φ.surjective⟩
    map_smul' := φ.map_smul' }

@[simp, grind =]
theorem unrepToActionIso_apply {S : Subsemigroup (Function.End X)}
    (U : Unrepresentation S) (x : X) :
    unrepToActionIso U x = generalUnrepToActionSurj U.toGeneralUnrepresentation x := by rfl

@[simp, grind =]
theorem unrepToActionIso_actionIsoToUnrep {S : Subsemigroup (Function.End X)}
    (φ : ActionIso S) :
    unrepToActionIso (actionIsoToUnrep φ) = φ := by
  ext x
  rfl

@[simp, grind =]
theorem actionIsoToUnrep_unrepToActionIso {S : Subsemigroup (Function.End X)}
    (U : Unrepresentation S) :
    actionIsoToUnrep (unrepToActionIso U) = U := by
  ext x y
  rfl

/-- **Corollary 3.2** (`ReverseRepresentation.tex`, L263–265):
The function $k : \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to
\mathcal{S}(\mathbf{S})$, $\varphi \mapsto (X, \varepsilon_{\mathbf{S}} \circ (\varphi \times 1_X))$
is a bijection. -/
noncomputable def actionIsoEquivUnrep (S : Subsemigroup (Function.End X)) :
    ActionIso S ≃ Unrepresentation S where
  toFun := actionIsoToUnrep
  invFun := unrepToActionIso
  left_inv := unrepToActionIso_actionIsoToUnrep
  right_inv := actionIsoToUnrep_unrepToActionIso

@[simp, grind =]
theorem actionIsoEquivUnrep_apply {S : Subsemigroup (Function.End X)} (φ : ActionIso S) :
    actionIsoEquivUnrep S φ = actionIsoToUnrep φ := by rfl

@[simp, grind =]
theorem actionIsoEquivUnrep_symm_apply {S : Subsemigroup (Function.End X)}
    (U : Unrepresentation S) :
    (actionIsoEquivUnrep S).symm U = unrepToActionIso U := by rfl

/-- **Corollary 3.2** (bijectivity statement, `ReverseRepresentation.tex`, L263–265):
$k : \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \to \mathcal{S}(\mathbf{S})$ is
bijective. -/
theorem actionIsoToUnrep_bijective (S : Subsemigroup (Function.End X)) :
    Function.Bijective (actionIsoToUnrep (S := S)) :=
  (actionIsoEquivUnrep S).bijective

/-! ### 7. Pseudounits $P(\mathbf{S})$ (Definition 3.8 & Corollary 3.9) -/

/-- **Definition 3.8** (`ReverseRepresentation.tex`, L317–319):
Let $\mathbf{S}$ be a semigroup. A *pseudounit* of $\mathbf{S}$ is a bijective function
$\alpha : \mathbf{S} \to \mathbf{S}$ satisfying $\alpha(x y) = x \alpha(y)$ for all
$x, y \in \mathbf{S}$. -/
structure Pseudounit (S : Type u) [Semigroup S] where
  /-- Underlying bijection $\alpha : \mathbf{S} \simeq \mathbf{S}$. -/
  toEquiv : S ≃ S
  /-- Left-action equivariance $\alpha(x y) = x \alpha(y)$. -/
  map_mul_right' : ∀ x y : S, toEquiv (x * y) = x * toEquiv y

instance (S : Type u) [Semigroup S] : CoeFun (Pseudounit S) (fun _ ↦ S → S) :=
  ⟨fun α ↦ α.toEquiv⟩

@[ext]
theorem Pseudounit.ext {S : Type u} [Semigroup S] {α₁ α₂ : Pseudounit S}
    (h : ∀ x : S, α₁ x = α₂ x) : α₁ = α₂ := by
  rcases α₁ with ⟨e₁, m₁⟩
  rcases α₂ with ⟨e₂, m₂⟩
  congr
  exact Equiv.ext h

@[simp, grind =]
theorem Pseudounit.map_mul {S : Type u} [Semigroup S] (α : Pseudounit S) (x y : S) :
    α (x * y) = x * α y :=
  α.map_mul_right' x y

/-- **Corollary 3.9** (`ReverseRepresentation.tex`, L321–323):
For any semigroup $\mathbf{S}$, the set $P(\mathbf{S})$ of pseudounits forms a group with respect
to composition. -/
instance Pseudounit.instGroup (S : Type u) [Semigroup S] : Group (Pseudounit S) where
  mul α β :=
    { toEquiv := β.toEquiv.trans α.toEquiv
      map_mul_right' := fun x y ↦ by
        change α (β (x * y)) = x * α (β y)
        rw [β.map_mul, α.map_mul] }
  one :=
    { toEquiv := Equiv.refl S
      map_mul_right' := fun _ _ ↦ rfl }
  inv α :=
    { toEquiv := α.toEquiv.symm
      map_mul_right' := fun x y ↦ by
        apply α.toEquiv.injective
        rw [α.toEquiv.apply_symm_apply, α.map_mul, α.toEquiv.apply_symm_apply] }
  mul_assoc _ _ _ := by
    ext x
    rfl
  one_mul _ := by
    ext x
    rfl
  mul_one _ := by
    ext x
    rfl
  inv_mul_cancel α := by
    ext x
    exact α.toEquiv.symm_apply_apply x

@[simp, grind =]
theorem Pseudounit.mul_apply {S : Type u} [Semigroup S] (α β : Pseudounit S) (x : S) :
    (α * β) x = α (β x) := by rfl

@[simp, grind =]
theorem Pseudounit.one_apply {S : Type u} [Semigroup S] (x : S) :
    (1 : Pseudounit S) x = x := by rfl

@[simp, grind =]
theorem Pseudounit.inv_apply {S : Type u} [Semigroup S] (α : Pseudounit S) (x : S) :
    α⁻¹ x = α.toEquiv.symm x := by rfl

theorem Pseudounit.inv_map_mul {S : Type u} [Semigroup S] (α : Pseudounit S) (x y : S) :
    α⁻¹ (x * y) = x * α⁻¹ y :=
  (α⁻¹).map_mul_right' x y

end Papers.arxiv_2410_00146
