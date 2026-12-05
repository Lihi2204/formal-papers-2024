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

public import Papers.arxiv_2410_00146.Defs
public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Clifford and Inverse Semigroups (Subsection 4.2)

This module formalizes Subsection 4.2 ("Clifford and Inverse Semigroups") of *The Reverse
Representation Problem* (`arXiv:2410.00146v1`) by Peter F. Faul, Zurab Janelidze, and
Gideo Joubert.

## Source correspondence
- **Theorem 4.7** (`\label{ThmB}`, `ReverseRepresentation.tex`, L449–456):
  `inverseSemigroup_actionIso_symm_apply`,
  `inverseSemigroup_actionIso_symm_apply_star_mul_self`,
  `inverseSemigroup_actionIso_ext_of_idempotents`.
- **Definition 4.8** (`ReverseRepresentation.tex`, L464–473):
  `IsActionInvariant`, `IsActionSurjectiveOn`, `Underrepresentation`,
  `Underrepresentation.inducedSemigroup`,
  `Underrepresentation.isActionSurjectiveOn_of_exists_left_unit`.
- **Definition 4.9** (`ReverseRepresentation.tex`, L477–481):
  `restrictToSubset`, `restrictToSubset_mul`, `deflationHom`, `deflationSubsemigroup`.
- **Lemma 4.10** (`\label{LemB}`, `ReverseRepresentation.tex`, L485–498):
  `restrictEquivOfEquiv`, `isActionInvariant_preimageSubset`,
  `underrepresentationOfClosedSubset`, `underrepresentationOfSubsemigroup`.
- **Theorem 4.11** (`\label{ThmC}`, `ReverseRepresentation.tex`, L502–565):
  `cliffordComponent`, `cliffordPreimage`,
  `clifford_unrepresentation_iff_component_underrepresentations`.
- **Lemma 4.12** (`ReverseRepresentation.tex`, L569–590):
  counterexample on `Fin 4` (`cliffordMonoid_component_underrep_not_unrep_counterexample`,
  `counterexamplePartition_partition_and_singleCycle`) and sharp repaired theorem
  (`cliffordMonoid_eval_is_unrepresentation`, `cliffordMonoid_has_unrepresentation_iff`).
- **Corollary 4.13** (`ReverseRepresentation.tex`, L592–594):
  `IsSingleCycleComponentOn`, `underrepresentationOfSingleCycleComponent`,
  `cliffordMonoid_unrepresentation_of_singleCycle_components`,
  `twoIdemCliffordMonoid_nonvacuity`.
-/

public section

namespace Papers.arxiv_2410_00146

open Semigroup

universe u

variable {X : Type u}

/-! ### 1. Theorem 4.7: Unrepresentations of Inverse Semigroups -/

/-- An inverse semigroup structure on a semigroup $(S, \cdot)$ whose multiplication is already
fixed (such as a transformation semigroup $\mathbf{S} \le (\mathrm{End}(X), \circ)$). -/
class IsInverseSemigroup (S : Type u) [Semigroup S] extends StarMul S where
  /-- Every element $s \in S$ satisfies $s s^* s = s$. -/
  mul_star_mul_self : ∀ s : S, s * star s * s = s
  /-- Any two idempotents in $S$ commute. -/
  comm_of_idempotent : ∀ {e f : S}, e * e = e → f * f = f → e * f = f * e

instance instInverseSemigroupOfIsInverseSemigroup (S : Type u) [Semigroup S]
    [IsInverseSemigroup S] : InverseSemigroup S where
  mul_star_mul_self := IsInverseSemigroup.mul_star_mul_self
  comm_of_idempotent := IsInverseSemigroup.comm_of_idempotent

private lemma isIdempotentElem_mul_star_self {S : Type u} [InverseSemigroup S] (s : S) :
    IsIdempotentElem (s * star s) :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
    (InverseSemigroup.mul_star_self_mem_idempotents s)

private lemma isIdempotentElem_star_mul_self {S : Type u} [InverseSemigroup S] (s : S) :
    IsIdempotentElem (star s * s) :=
  InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
    (InverseSemigroup.star_mul_self_mem_idempotents s)

private lemma star_eq_self_of_isIdempotentElem {S : Type u} [InverseSemigroup S] {e : S}
    (he : IsIdempotentElem e) : star e = e :=
  InverseSemigroup.star_eq_self_of_mem_idempotents
    (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr he)

/-- On idempotents $e_1, e_2$ of an inverse semigroup, the natural partial order
`InverseSemigroup.NaturalLE e₁ e₂` is equivalent to $e_1 e_2 = e_1$. -/
theorem inverseSemigroup_naturalLE_idempotent_iff {S : Type u} [InverseSemigroup S]
    {e₁ e₂ : S} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) :
    InverseSemigroup.NaturalLE e₁ e₂ ↔ e₁ * e₂ = e₁ := by
  rw [InverseSemigroup.naturalLE_iff]
  have hs₁ : star e₁ = e₁ := star_eq_self_of_isIdempotentElem he₁
  rw [hs₁, mul_assoc, he₁.eq, InverseSemigroup.comm_of_idempotent he₂.eq he₁.eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- In an inverse semigroup $S$, if $f^* f \le e$ in the natural partial order for some
idempotent $e \in S$, then $f e = f$ (`ReverseRepresentation.tex`, L455). -/
theorem inverseSemigroup_mul_eq_self_of_star_mul_self_le {S : Type u} [InverseSemigroup S]
    (f : S) {e : S} (he : IsIdempotentElem e)
    (hle : InverseSemigroup.NaturalLE (star f * f) e) : f * e = f := by
  have hff : IsIdempotentElem (star f * f) := isIdempotentElem_star_mul_self f
  have hmul : (star f * f) * e = star f * f :=
    (inverseSemigroup_naturalLE_idempotent_iff hff he).mp hle
  calc
    f * e = (f * star f * f) * e := by rw [InverseSemigroup.mul_star_mul_self f]
    _ = f * ((star f * f) * e) := by simp only [mul_assoc]
    _ = f * (star f * f) := by rw [hmul]
    _ = f * star f * f := by simp only [mul_assoc]
    _ = f := InverseSemigroup.mul_star_mul_self f

/-- **Theorem 4.7** (`\label{ThmB}`, `ReverseRepresentation.tex`, L449–456):
For any unrepresentation $\varphi$ of an inverse semigroup of transformations $\mathbf{S}$ over
$X$, any $f \in \mathbf{S}$, and any idempotent $e \ge f^{-1} f$,
$\varphi^{-1}(f) = f(\varphi^{-1}(e))$. -/
theorem inverseSemigroup_actionIso_symm_apply {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (φ : ActionIso S) (f : S) {e : S} (he : IsIdempotentElem e)
    (hle : InverseSemigroup.NaturalLE (star f * f) e) :
    φ.toEquiv.symm f = f.1 (φ.toEquiv.symm e) := by
  have hfe : f * e = f := inverseSemigroup_mul_eq_self_of_star_mul_self_le f he hle
  calc
    φ.toEquiv.symm f = φ.toEquiv.symm (f * e) := by rw [hfe]
    _ = f.1 (φ.toEquiv.symm e) := φ.symm_map_mul f e

/-- **Theorem 4.7** (special case $e = f^{-1} f$, `ReverseRepresentation.tex`, L450–451):
For any unrepresentation $\varphi$ of an inverse semigroup of transformations $\mathbf{S}$,
$\varphi^{-1}(f) = f(\varphi^{-1}(f^{-1} f))$ for all $f \in \mathbf{S}$. -/
theorem inverseSemigroup_actionIso_symm_apply_star_mul_self {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (φ : ActionIso S) (f : S) :
    φ.toEquiv.symm f = f.1 (φ.toEquiv.symm (star f * f)) :=
  inverseSemigroup_actionIso_symm_apply φ f
    (isIdempotentElem_star_mul_self f)
    (InverseSemigroup.NaturalLE.refl (star f * f))

/-- **Theorem 4.7** (determination by idempotents, `ReverseRepresentation.tex`, L449–450):
An unrepresentation $\varphi$ of an inverse semigroup of transformations $\mathbf{S}$ is
completely determined by the preimages $\varphi^{-1}(e)$ of the idempotents $e \in \mathbf{S}$. -/
theorem inverseSemigroup_actionIso_ext_of_idempotents {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] {φ₁ φ₂ : ActionIso S}
    (h : ∀ e : S, IsIdempotentElem e → φ₁.toEquiv.symm e = φ₂.toEquiv.symm e) :
    φ₁ = φ₂ := by
  have hsymm : ∀ f : S, φ₁.toEquiv.symm f = φ₂.toEquiv.symm f := by
    intro f
    rw [inverseSemigroup_actionIso_symm_apply_star_mul_self φ₁ f,
      inverseSemigroup_actionIso_symm_apply_star_mul_self φ₂ f,
      h (star f * f) (isIdempotentElem_star_mul_self f)]
  apply ActionIso.ext
  intro x
  apply φ₁.toEquiv.symm.injective
  rw [φ₁.symm_apply_apply, hsymm (φ₂ x), φ₂.symm_apply_apply]

/-! ### 2. Definition 4.8 (Underrepresentation) & Definition 4.9 (Deflation) -/

/-- A subset $Y \subseteq X$ is invariant under a set of transformations
$T \subseteq \mathrm{End}(X)$ if $f(y) \in Y$ for all $f \in T$ and $y \in Y$, so that the
restricted evaluation map $\varepsilon_Y : T \times Y \to Y$ is well-defined
(`ReverseRepresentation.tex`, L465, L492). -/
@[expose]
def IsActionInvariant (T : Set (Function.End X)) (Y : Set X) : Prop :=
  ∀ f ∈ T, ∀ y ∈ Y, f y ∈ Y

lemma isActionInvariant_def (T : Set (Function.End X)) (Y : Set X) :
    IsActionInvariant T Y = ∀ f ∈ T, ∀ y ∈ Y, f y ∈ Y := by rfl

@[simp, grind =]
theorem isActionInvariant_iff {T : Set (Function.End X)} {Y : Set X} :
    IsActionInvariant T Y ↔ ∀ f ∈ T, ∀ y ∈ Y, f y ∈ Y := Iff.rfl

/-- The restricted evaluation map $\varepsilon_Y : T \times Y \to Y$ satisfies
$\mathrm{Im}(\varepsilon_Y) = Y$ (`ReverseRepresentation.tex`, L465, L478). -/
def IsActionSurjectiveOn (T : Set (Function.End X)) (Y : Set X) : Prop :=
  IsActionInvariant T Y ∧ ∀ y ∈ Y, ∃ f ∈ T, ∃ y' ∈ Y, f y' = y

lemma isActionSurjectiveOn_def (T : Set (Function.End X)) (Y : Set X) :
    IsActionSurjectiveOn T Y =
      (IsActionInvariant T Y ∧ ∀ y ∈ Y, ∃ f ∈ T, ∃ y' ∈ Y, f y' = y) := by rfl

@[simp, grind =]
theorem isActionSurjectiveOn_iff {T : Set (Function.End X)} {Y : Set X} :
    IsActionSurjectiveOn T Y ↔
      IsActionInvariant T Y ∧ ∀ y ∈ Y, ∃ f ∈ T, ∃ y' ∈ Y, f y' = y := Iff.rfl

/-- **Definition 4.8** (`ReverseRepresentation.tex`, L464–473):
An *underrepresentation* of a family of transformations $T \subseteq \mathrm{End}(X)$ on an
invariant subset $Y \subseteq X$ is a bijection $\varphi : Y \simeq T$ such that
$\varphi(\varepsilon_Y(s, y)) = s \circ \varphi(y)$ for all $s \in T$ and $y \in Y$. -/
structure Underrepresentation (T : Set (Function.End X)) (Y : Set X) where
  /-- Well-definedness of $\varepsilon_Y : T \times Y \to Y$. -/
  invariant : IsActionInvariant T Y
  /-- Underlying bijection $\varphi : Y \simeq T$. -/
  toEquiv : Y ≃ T
  /-- Commutativity of the underrepresentation square:
  $\varphi(\varepsilon_Y(s, y)) = s \circ \varphi(y)$. -/
  map_smul' : ∀ (s : T) (y : Y),
    (toEquiv ⟨s.1 y.1, invariant s.1 s.2 y.1 y.2⟩).1 = s.1 * (toEquiv y).1

instance (T : Set (Function.End X)) (Y : Set X) :
    CoeFun (Underrepresentation T Y) (fun _ ↦ Y → T) :=
  ⟨fun U ↦ U.toEquiv⟩

@[ext]
theorem Underrepresentation.ext {T : Set (Function.End X)} {Y : Set X}
    {U₁ U₂ : Underrepresentation T Y} (h : ∀ y : Y, U₁ y = U₂ y) : U₁ = U₂ := by
  rcases U₁ with ⟨i₁, e₁, m₁⟩
  rcases U₂ with ⟨i₂, e₂, m₂⟩
  congr
  exact Equiv.ext h

/-- The restricted evaluation action $\varepsilon_Y : T \times Y \to Y$ of an
`Underrepresentation T Y` (`ReverseRepresentation.tex`, L465). -/
def Underrepresentation.evalY {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (s : T) (y : Y) : Y :=
  ⟨s.1 y.1, U.invariant s.1 s.2 y.1 y.2⟩

@[simp, grind =]
theorem Underrepresentation.coe_evalY {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (s : T) (y : Y) :
    (U.evalY s y : X) = s.1 y.1 := by rfl

@[simp, grind =]
theorem Underrepresentation.map_evalY {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (s : T) (y : Y) :
    (U (U.evalY s y)).1 = s.1 * (U y).1 :=
  U.map_smul' s y

theorem Underrepresentation.symm_map_mul {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (s t : T) (hst : s.1 * t.1 ∈ T) :
    (U.toEquiv.symm ⟨s.1 * t.1, hst⟩).1 = s.1 (U.toEquiv.symm t).1 := by
  have h : U.toEquiv.symm ⟨s.1 * t.1, hst⟩ = U.evalY s (U.toEquiv.symm t) := by
    apply U.toEquiv.injective
    apply Subtype.ext
    rw [U.toEquiv.apply_symm_apply, U.map_evalY, U.toEquiv.apply_symm_apply]
  exact congrArg Subtype.val h

/-- The induced binary operation $y_1 \cdot y_2 = \varphi(y_1)(y_2)$ on $Y$ from **Definition 4.8**
(`ReverseRepresentation.tex`, L465). -/
def Underrepresentation.inducedMul {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (y₁ y₂ : Y) : Y :=
  U.evalY (U y₁) y₂

@[simp, grind =]
theorem Underrepresentation.coe_inducedMul {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) (y₁ y₂ : Y) :
    (U.inducedMul y₁ y₂ : X) = (U y₁).1 y₂.1 := by rfl

/-- **Definition 4.8** (`ReverseRepresentation.tex`, L465):
For any underrepresentation $\varphi : Y \simeq T$, the operation
$y_1 \cdot y_2 = \varphi(y_1)(y_2)$ equips $Y$ with a semigroup structure $\mathbf{Y}$ such that
$\varphi(y_1 \cdot y_2) = \varphi(y_1) \circ \varphi(y_2)$. -/
@[instance_reducible]
def Underrepresentation.inducedSemigroup {T : Set (Function.End X)} {Y : Set X}
    (U : Underrepresentation T Y) : Semigroup Y where
  mul := U.inducedMul
  mul_assoc y₁ y₂ y₃ := by
    apply Subtype.ext
    change (U (U.evalY (U y₁) y₂)).1 y₃.1 = (U y₁).1 ((U y₂).1 y₃.1)
    rw [U.map_evalY]
    rfl

/-- Whenever every element $t \in T$ has a left unit $e \in T$ ($e \circ t = t$, as in any monoid,
group, inverse semigroup, or maximal subgroup $F(e)$ of a Clifford semigroup), any
`Underrepresentation T Y` automatically satisfies $\mathrm{Im}(\varepsilon_Y) = Y$
(`IsActionSurjectiveOn T Y`, `ReverseRepresentation.tex`, L465). -/
theorem Underrepresentation.isActionSurjectiveOn_of_exists_left_unit
    {T : Set (Function.End X)} {Y : Set X} (U : Underrepresentation T Y)
    (hUnit : ∀ t ∈ T, ∃ e ∈ T, e * t = t) : IsActionSurjectiveOn T Y := by
  refine ⟨U.invariant, fun y hy ↦ ?_⟩
  let ySub : Y := ⟨y, hy⟩
  rcases hUnit (U ySub).1 (U ySub).2 with ⟨e, he, het⟩
  refine ⟨e, he, y, hy, ?_⟩
  have hEq : U.evalY ⟨e, he⟩ ySub = ySub := by
    apply U.toEquiv.injective
    apply Subtype.ext
    rw [U.map_evalY]
    exact het
  exact congrArg Subtype.val hEq

/-- **Definition 4.9** (`ReverseRepresentation.tex`, L477–479):
Restriction $f_Y : Y \to Y$, $y \mapsto f(y)$ of a transformation $f \in \mathrm{End}(X)$ leaving
$Y \subseteq X$ invariant. -/
def restrictToSubset (f : Function.End X) (Y : Set X) (hf : ∀ y ∈ Y, f y ∈ Y) :
    Function.End Y :=
  fun y ↦ ⟨f y.1, hf y.1 y.2⟩

@[simp, grind =]
theorem restrictToSubset_apply (f : Function.End X) (Y : Set X) (hf : ∀ y ∈ Y, f y ∈ Y)
    (y : Y) : (restrictToSubset f Y hf y : X) = f y.1 := by rfl

/-- **Definition 4.9** (`ReverseRepresentation.tex`, L481):
Restriction to an invariant subset $Y \subseteq X$ respects composition:
$f_Y \circ g_Y = (f \circ g)_Y$. -/
theorem restrictToSubset_mul (f g : Function.End X) (Y : Set X)
    (hf : ∀ y ∈ Y, f y ∈ Y) (hg : ∀ y ∈ Y, g y ∈ Y) :
    restrictToSubset (f * g) Y (fun y hy ↦ hf (g y) (hg y hy)) =
      restrictToSubset f Y hf * restrictToSubset g Y hg := by rfl

/-- The restriction homomorphism $\mathbf{S} \to_{\mathrm{n}*} \mathrm{End}(Y)$, $f \mapsto f_Y$
for an $\mathbf{S}$-invariant subset $Y \subseteq X$ (**Definition 4.9**,
`ReverseRepresentation.tex`, L477–481). -/
def deflationHom (S : Subsemigroup (Function.End X)) (Y : Set X)
    (hInv : IsActionInvariant (S : Set (Function.End X)) Y) :
    S →ₙ* Function.End Y where
  toFun f := restrictToSubset f.1 Y (hInv f.1 f.2)
  map_mul' _ _ := by rfl

@[simp, grind =]
theorem deflationHom_apply_coe (S : Subsemigroup (Function.End X)) (Y : Set X)
    (hInv : IsActionInvariant (S : Set (Function.End X)) Y) (f : S) (y : Y) :
    (deflationHom S Y hInv f y : X) = f.1 y.1 := by rfl

/-- **Definition 4.9** (`ReverseRepresentation.tex`, L477–481):
The *deflation* $\mathbf{S}_Y = \{f_Y : f \in \mathbf{S}\} \le (\mathrm{End}(Y), \circ)$ of a
transformation semigroup $\mathbf{S}$ with respect to an invariant subset $Y \subseteq X$. -/
def deflationSubsemigroup (S : Subsemigroup (Function.End X)) (Y : Set X)
    (hInv : IsActionInvariant (S : Set (Function.End X)) Y) :
    Subsemigroup (Function.End Y) :=
  Subsemigroup.map (deflationHom S Y hInv) ⊤

@[simp, grind =]
theorem mem_deflationSubsemigroup_iff {S : Subsemigroup (Function.End X)} {Y : Set X}
    {hInv : IsActionInvariant (S : Set (Function.End X)) Y} {g : Function.End Y} :
    g ∈ deflationSubsemigroup S Y hInv ↔
      ∃ f : S, restrictToSubset f.1 Y (hInv f.1 f.2) = g := by
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, trivial, rfl⟩

/-! ### 3. Lemma 4.10: Induced Underrepresentation on a Subsemigroup -/

/-- The subset of $\mathrm{End}(X)$ underlying a subset $T \subseteq \mathbf{S}$. -/
@[expose]
def subsemigroupCarrier (S : Subsemigroup (Function.End X)) (T : Set S) :
    Set (Function.End X) :=
  Subtype.val '' T

@[simp, grind =]
theorem mem_subsemigroupCarrier_iff {S : Subsemigroup (Function.End X)} {T : Set S}
    {f : Function.End X} :
    f ∈ subsemigroupCarrier S T ↔ ∃ s ∈ T, s.1 = f := Iff.rfl

/-- The preimage $Y = \varphi^{-1}(T) = \{x \in X \mid \varphi(x) \in T\}$ of a subset
$T \subseteq \mathbf{S}$ under $\varphi : X \to \mathbf{S}$ (`ReverseRepresentation.tex`, L486). -/
@[expose]
def preimageSubset {S : Subsemigroup (Function.End X)} (φ : X → S) (T : Set S) : Set X :=
  {x : X | φ x ∈ T}

@[simp, grind =]
theorem mem_preimageSubset_iff {S : Subsemigroup (Function.End X)} {φ : X → S}
    {T : Set S} {x : X} :
    x ∈ preimageSubset φ T ↔ φ x ∈ T := Iff.rfl

/-- **Lemma 4.10**, Step (1) (`\label{LemB}`, `ReverseRepresentation.tex`, L491):
If $\varphi : X \simeq \mathbf{S}$ is a bijection and $Y = \varphi^{-1}(T)$, then the domain
restriction $\varphi_Y : Y \to T$ is a bijection. -/
def restrictEquivOfEquiv {S : Subsemigroup (Function.End X)} (φ : X ≃ S) (T : Set S) :
    preimageSubset φ T ≃ subsemigroupCarrier S T where
  toFun y := ⟨(φ y.1).1, ⟨φ y.1, y.2, rfl⟩⟩
  invFun s :=
    let sSub : S := ⟨s.1, by rcases s.2 with ⟨t, _, hval⟩; exact hval ▸ t.2⟩
    have hs : sSub ∈ T := by
      rcases s.2 with ⟨t, ht, hval⟩
      have hEq : t = sSub := Subtype.ext hval
      exact hEq ▸ ht
    ⟨φ.symm sSub, by rw [mem_preimageSubset_iff, φ.apply_symm_apply]; exact hs⟩
  left_inv y := by
    apply Subtype.ext
    exact φ.symm_apply_apply y.1
  right_inv s := by
    apply Subtype.ext
    change (φ (φ.symm ⟨s.1, _⟩)).1 = s.1
    rw [φ.apply_symm_apply]

@[simp, grind =]
theorem restrictEquivOfEquiv_apply_coe {S : Subsemigroup (Function.End X)} (φ : X ≃ S)
    (T : Set S) (y : preimageSubset φ T) :
    (restrictEquivOfEquiv φ T y : Function.End X) = (φ y.1).1 := by rfl

/-- **Lemma 4.10**, Step (2) (`\label{LemB}`, `ReverseRepresentation.tex`, L492, L495–497):
If $\varphi$ is an unrepresentation of $\mathbf{S}$ and $T \subseteq \mathbf{S}$ is closed under
multiplication, then $Y = \varphi^{-1}(T)$ is invariant under $T$ (i.e.
$\varepsilon_Y : T \times Y \to Y$ is well-defined). -/
theorem isActionInvariant_preimageSubset {S : Subsemigroup (Function.End X)}
    (φ : ActionIso S) (T : Set S) (hMul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) :
    IsActionInvariant (subsemigroupCarrier S T) (preimageSubset φ T) := by
  rintro f ⟨s₁, hs₁, rfl⟩ y hy
  rw [mem_preimageSubset_iff, φ.map_eval]
  exact hMul s₁ hs₁ (φ y) hy

/-- **Lemma 4.10** (`\label{LemB}`, `ReverseRepresentation.tex`, L485–498):
If $\varphi$ is an unrepresentation of $\mathbf{S}$ and $T \subseteq \mathbf{S}$ is closed under
multiplication, then the domain restriction $\varphi_Y : Y \to T$ on $Y = \varphi^{-1}(T)$ is an
underrepresentation of $T$. -/
def underrepresentationOfClosedSubset {S : Subsemigroup (Function.End X)}
    (φ : ActionIso S) (T : Set S) (hMul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) :
    Underrepresentation (subsemigroupCarrier S T) (preimageSubset φ T) where
  invariant := isActionInvariant_preimageSubset φ T hMul
  toEquiv := restrictEquivOfEquiv φ.toEquiv T
  map_smul' := by
    rintro ⟨f, s, hs, rfl⟩ y
    change (φ (s.1 y.1)).1 = s.1 * (φ y.1).1
    rw [φ.map_eval]
    rfl

/-- **Lemma 4.10** (for a `Subsemigroup S`, `ReverseRepresentation.tex`,
L485–498):
If $\varphi$ is an unrepresentation of $\mathbf{S}$ and $\mathbf{S}' \le \mathbf{S}$ is a
subsemigroup, then the domain restriction $\varphi_Y : Y \to \mathbf{S}'$ on
$Y = \varphi^{-1}(\mathbf{S}')$ is an underrepresentation of $\mathbf{S}'$. -/
def underrepresentationOfSubsemigroup {S : Subsemigroup (Function.End X)}
    (φ : ActionIso S) (S' : Subsemigroup S) :
    Underrepresentation (subsemigroupCarrier S (S' : Set S))
      (preimageSubset φ (S' : Set S)) :=
  underrepresentationOfClosedSubset φ (S' : Set S) (fun _ ha _ hb ↦ S'.mul_mem ha hb)

/-! ### 4. Theorem 4.11: Unrepresentations of Clifford Semigroups -/

/-- The component group $F(e) = \{g \in \mathbf{S} \mid g g^{-1} = e\}$ of a Clifford semigroup
$\mathbf{S}$ at an idempotent $e \in E(\mathbf{S})$ (`ReverseRepresentation.tex`, L458). -/
@[expose]
def cliffordComponent (S : Subsemigroup (Function.End X)) [IsInverseSemigroup S]
    (e : IdempotentPoset S) : Set S :=
  {g : S | g * star g = e.val}

@[simp, grind =]
theorem mem_cliffordComponent_iff {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    {e : IdempotentPoset S} {g : S} :
    g ∈ cliffordComponent S e ↔ g * star g = e.val := Iff.rfl

/-- In a Clifford semigroup $\mathbf{S}$, the component $F(e) = \{g \in \mathbf{S} \mid g g^* = e\}$
coincides with Green's $\mathcal{H}$-class $H_e$ (`Semigroup.greenHClass e.val`). -/
theorem cliffordComponent_eq_greenHClass {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (hC : IsCliffordSemigroup S) (e : IdempotentPoset S) :
    cliffordComponent S e = greenHClass e.val := by
  ext g
  exact (hC.mem_greenHClass_iff e.isIdempotent).symm

/-- Each idempotent $e$ belongs to its own component group $F(e)$. -/
theorem mem_cliffordComponent_self {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    (e : IdempotentPoset S) : e.val ∈ cliffordComponent S e := by
  rw [mem_cliffordComponent_iff,
    InverseSemigroup.star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]

/-- Every element $g \in \mathbf{S}$ belongs to the component group $F(g g^*)$ of the idempotent
$e = g g^*$. -/
def cliffordIdempotentOf {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S] (g : S) :
    IdempotentPoset S :=
  ⟨g * star g, InverseSemigroup.mul_star_self_mem_idempotents g⟩

theorem mem_cliffordComponent_cliffordIdempotentOf {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (g : S) :
    g ∈ cliffordComponent S (cliffordIdempotentOf g) := by rfl

/-- If $g \in F(e)$ in a Clifford semigroup, then $g^* \in F(e)$ and $e$ is a two-sided identity
for $g$. -/
theorem star_mem_cliffordComponent {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    (hC : IsCliffordSemigroup S) {e : IdempotentPoset S} {g : S}
    (hg : g ∈ cliffordComponent S e) : star g ∈ cliffordComponent S e := by
  rw [mem_cliffordComponent_iff, star_star, ← hC.mul_star_eq_star_mul g]
  exact hg

theorem idem_mul_eq_self_of_mem_cliffordComponent {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (hC : IsCliffordSemigroup S) {e : IdempotentPoset S} {g : S}
    (hg : g ∈ cliffordComponent S e) : e.val * g = g ∧ g * e.val = g := by
  have h1 : e.val * g = g := by
    rw [← mem_cliffordComponent_iff.mp hg, InverseSemigroup.mul_star_mul_self g]
  exact ⟨h1, (hC e.val e.isIdempotent g).symm.trans h1⟩

/-- The component group $F(e)$ of a Clifford semigroup is closed under multiplication. -/
theorem mul_mem_cliffordComponent {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    (hC : IsCliffordSemigroup S) (e : IdempotentPoset S) {a b : S}
    (ha : a ∈ cliffordComponent S e) (hb : b ∈ cliffordComponent S e) :
    a * b ∈ cliffordComponent S e := by
  rw [mem_cliffordComponent_iff, hC.mul_star_mul, mem_cliffordComponent_iff.mp ha,
    mem_cliffordComponent_iff.mp hb, e.isIdempotent.eq]

/-- For any idempotents $e, f \in E(\mathbf{S})$ in a Clifford semigroup and any $g \in F(e)$,
$f \circ g \in F(e \wedge f)$ (`ReverseRepresentation.tex`, L458, L536–538). -/
theorem idem_mul_mem_cliffordComponent_inf {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (hC : IsCliffordSemigroup S) (e f : IdempotentPoset S)
    {g : S} (hg : g ∈ cliffordComponent S e) :
    f.val * g ∈ cliffordComponent S (e ⊓ f) := by
  rw [mem_cliffordComponent_iff, hC.mul_star_mul,
    InverseSemigroup.star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq,
    mem_cliffordComponent_iff.mp hg,
    InverseSemigroup.comm_of_idempotent f.isIdempotent e.isIdempotent]
  rfl

/-- For $f \le e$ in $E(\mathbf{S})$ and $g \in F(e)$, the connecting homomorphism
$F(f \le e)(g) = f \circ g$ lands in $F(f)$ (`ReverseRepresentation.tex`, L458, L521). -/
theorem connectingMul_mem_cliffordComponent {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (hC : IsCliffordSemigroup S) {e f : IdempotentPoset S}
    (hfe : f ≤ e) {g : S} (hg : g ∈ cliffordComponent S e) :
    f.val * g ∈ cliffordComponent S f := by
  have h := idem_mul_mem_cliffordComponent_inf hC e f hg
  have hinf : e ⊓ f = f := inf_eq_right.mpr hfe
  rwa [hinf] at h

/-- The preimage $Y_e = \varphi^{-1}(F(e)) \subseteq X$ of the component group $F(e)$ under a map
$\varphi : X \to \mathbf{S}$ (`ReverseRepresentation.tex`, L503). -/
@[expose]
def cliffordPreimage {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    (φ : X → S) (e : IdempotentPoset S) : Set X :=
  preimageSubset φ (cliffordComponent S e)

@[simp, grind =]
theorem mem_cliffordPreimage_iff {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S]
    {φ : X → S} {e : IdempotentPoset S} {x : X} :
    x ∈ cliffordPreimage φ e ↔ (φ x) * star (φ x) = e.val := Iff.rfl

/-- Componentwise underrepresentation and compatibility conditions for a bijection
$\varphi : X \simeq \mathbf{S}$ on a Clifford semigroup $\mathbf{S}$ (**Theorem 4.11**,
`ReverseRepresentation.tex`, L502–512):
1. For every idempotent $e \in L$, $Y_e = \varphi^{-1}(F(e))$ is invariant under $F(e)$ and the
   restriction $\varphi_e : Y_e \to F(e)$ satisfies $\varphi(g(y)) = g \circ \varphi(y)$ for all
   $g \in F(e)$ and $y \in Y_e$ (making $\varphi_e$ an `Underrepresentation` of $F(e)$ on $Y_e$).
2. For all idempotents $f \le e$ and $y \in Y_e$, $f(y) \in Y_f$ and
   $\varphi_f(f(y)) = f \circ \varphi_e(y) = F(f \le e)(\varphi_e(y))$. -/
structure IsCliffordComponentUnderrepFamily {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] (φ : X ≃ S) : Prop where
  /-- Each $Y_e = \varphi^{-1}(F(e))$ is invariant under $F(e)$. -/
  component_invariant : ∀ (e : IdempotentPoset S),
    ∀ g ∈ cliffordComponent S e, ∀ y ∈ cliffordPreimage φ e,
      g.1 y ∈ cliffordPreimage φ e
  /-- Each restriction $\varphi_e : Y_e \to F(e)$ is an underrepresentation of $F(e)$. -/
  component_map_eval : ∀ (e : IdempotentPoset S),
    ∀ g ∈ cliffordComponent S e, ∀ y ∈ cliffordPreimage φ e,
      φ (g.1 y) = g * φ y
  /-- For $f \le e$, $f(Y_e) \subseteq Y_f$. -/
  connecting_mem : ∀ ⦃e f : IdempotentPoset S⦄, f ≤ e →
    ∀ y ∈ cliffordPreimage φ e, f.val.1 y ∈ cliffordPreimage φ f
  /-- For $f \le e$, the connecting square commutes:
  $\varphi_f(f(y)) = f \circ \varphi_e(y) = F(f \le e)(\varphi_e(y))$. -/
  connecting_map_eval : ∀ ⦃e f : IdempotentPoset S⦄, f ≤ e →
    ∀ y ∈ cliffordPreimage φ e, φ (f.val.1 y) = f.val * φ y

/-- Packaging the $e$-th component of `IsCliffordComponentUnderrepFamily φ` as a genuine
`Underrepresentation` of $F(e)$ on $Y_e = \varphi^{-1}(F(e))$
(`ReverseRepresentation.tex`, L503). -/
def IsCliffordComponentUnderrepFamily.underrepresentation {S : Subsemigroup (Function.End X)}
    [IsInverseSemigroup S] {φ : X ≃ S} (h : IsCliffordComponentUnderrepFamily φ)
    (e : IdempotentPoset S) :
    Underrepresentation (subsemigroupCarrier S (cliffordComponent S e))
      (cliffordPreimage φ e) where
  invariant := by
    rintro f ⟨g, hg, rfl⟩ y hy
    exact h.component_invariant e g hg y hy
  toEquiv := restrictEquivOfEquiv φ (cliffordComponent S e)
  map_smul' := by
    rintro ⟨f, g, hg, rfl⟩ y
    change (φ (g.1 y.1)).1 = g.1 * (φ y.1).1
    rw [h.component_map_eval e g hg y.1 y.2]
    rfl

/-- **Theorem 4.11** (`\label{ThmC}`, `ReverseRepresentation.tex`, L502–565):
Let $\mathbf{S}$ be a transformation Clifford semigroup over $X$ and $\varphi : X \simeq \mathbf{S}$
a bijection. Then $\varphi$ defines an unrepresentation of $\mathbf{S}$ (`ActionIso S`) if and only
if for every idempotent $e \in E(\mathbf{S})$, the restriction $\varphi_e : Y_e \to F(e)$ on
$Y_e = \varphi^{-1}(F(e))$ is an underrepresentation of $F(e)$ and the connecting square
$\varphi_f(f(y_e)) = F(f \le e)(\varphi_e(y_e)) = f \circ \varphi_e(y_e)$ commutes for all
idempotents $f \le e$. -/
theorem clifford_unrepresentation_iff_component_underrepresentations
    {S : Subsemigroup (Function.End X)} [IsInverseSemigroup S] (hC : IsCliffordSemigroup S)
    (φ : X ≃ S) :
    (∀ (g : S) (x : X), φ (g.1 x) = g * φ x) ↔ IsCliffordComponentUnderrepFamily φ := by
  constructor
  · -- Direction (⇒) (`ReverseRepresentation.tex`, L515–528):
    intro hIso
    let φIso : ActionIso S := ⟨φ, fun f x ↦ by
      simp only [evalAction_apply, compAction_apply]
      exact hIso f x⟩
    refine
      { component_invariant := fun e g hg y hy ↦
          isActionInvariant_preimageSubset φIso (cliffordComponent S e)
            (fun _ ha _ hb ↦ mul_mem_cliffordComponent hC e ha hb)
            g.1 ⟨g, hg, rfl⟩ y hy
        component_map_eval := fun _ g _ y _ ↦ hIso g y
        connecting_mem := fun e f hfe y hy ↦ by
          rw [mem_cliffordPreimage_iff, hIso f.val y]
          exact connectingMul_mem_cliffordComponent hC hfe hy
        connecting_map_eval := fun _ f _ y _ ↦ hIso f.val y }
  · -- Direction (⇐) (`ReverseRepresentation.tex`, L529–564):
    intro hFam g y
    let e : IdempotentPoset S := cliffordIdempotentOf g
    have hg : g ∈ cliffordComponent S e := mem_cliffordComponent_cliffordIdempotentOf g
    let f : IdempotentPoset S := cliffordIdempotentOf (φ y)
    have hy : y ∈ cliffordPreimage φ f := mem_cliffordComponent_cliffordIdempotentOf (φ y)
    -- First show `f(y_f) = y_f` (`ReverseRepresentation.tex`, L533):
    have hfy_eq : f.val.1 y = y := by
      apply φ.injective
      rw [hFam.component_map_eval f f.val (mem_cliffordComponent_self f) y hy,
        (idem_mul_eq_self_of_mem_cliffordComponent hC hy).1]
    -- Observe `e(y_f) = (e ⊓ f)(y_f) ∈ Y_{e ⊓ f}` (`ReverseRepresentation.tex`, L538):
    have hey_eq : e.val.1 y = (e ⊓ f).val.1 y := by
      conv_lhs => rw [← hfy_eq]
      rfl
    have hey_mem : e.val.1 y ∈ cliffordPreimage φ (e ⊓ f) := by
      rw [hey_eq]
      exact hFam.connecting_mem inf_le_right y hy
    -- Diagram (2) (`ReverseRepresentation.tex`, L545–549, L558–559):
    have hφ_ey : φ (e.val.1 y) = e.val * φ y := by
      rw [hey_eq, hFam.connecting_map_eval inf_le_right y hy]
      change (e.val * f.val) * φ y = e.val * φ y
      rw [mul_assoc, (idem_mul_eq_self_of_mem_cliffordComponent hC hy).1]
    -- Rewrite `g_e(y_f) = (f ∘ g_e)(e(y_f))` (`ReverseRepresentation.tex`, L533–537, L552–555):
    have hgy_eq : g.1 y = (f.val * g).1 (e.val.1 y) := by
      have heg : e.val * g = g := (idem_mul_eq_self_of_mem_cliffordComponent hC hg).1
      have hcomm : (e.val * g) * f.val = (f.val * g) * e.val := by
        rw [mul_assoc, ← hC f.val f.isIdempotent g, ← mul_assoc,
          InverseSemigroup.comm_of_idempotent e.isIdempotent f.isIdempotent,
          mul_assoc, hC e.val e.isIdempotent g, ← mul_assoc]
      calc
        g.1 y = (e.val * g).1 (f.val.1 y) := by rw [heg, hfy_eq]
        _ = ((e.val * g) * f.val).1 y := by rfl
        _ = ((f.val * g) * e.val).1 y := by rw [hcomm]
        _ = (f.val * g).1 (e.val.1 y) := by rfl
    -- Note `f ∘ g_e ∈ F(e ⊓ f)` (`ReverseRepresentation.tex`, L538, L551):
    have hfg_mem : f.val * g ∈ cliffordComponent S (e ⊓ f) :=
      idem_mul_mem_cliffordComponent_inf hC e f hg
    -- Conclude `φ(g_e(y_f)) = g_e ∘ φ(y_f)` (`ReverseRepresentation.tex`, L552–562):
    calc
      φ (g.1 y) = φ ((f.val * g).1 (e.val.1 y)) := by rw [hgy_eq]
      _ = (f.val * g) * φ (e.val.1 y) :=
        hFam.component_map_eval (e ⊓ f) (f.val * g) hfg_mem (e.val.1 y) hey_mem
      _ = (f.val * g) * (e.val * φ y) := by rw [hφ_ey]
      _ = ((f.val * g) * e.val) * φ y := by rw [← mul_assoc]
      _ = (e.val * g) * (f.val * φ y) := by
        rw [mul_assoc f.val g e.val, ← hC e.val e.isIdempotent g, ← mul_assoc f.val e.val g,
          InverseSemigroup.comm_of_idempotent f.isIdempotent e.isIdempotent,
          mul_assoc e.val f.val g, hC f.val f.isIdempotent g,
          ← mul_assoc e.val g f.val, mul_assoc (e.val * g) f.val]
      _ = g * φ y := by
        rw [(idem_mul_eq_self_of_mem_cliffordComponent hC hg).1,
          (idem_mul_eq_self_of_mem_cliffordComponent hC hy).1]

/-! ### 5. Lemma 4.12 & Corollary 4.13: Counterexample and Sharp Repaired Theorems -/

/-- Idempotent transformation $e_1 = \mathrm{id}$ on `Fin 4`. -/
def counterexampleIdem1 : Function.End (Fin 4) := id

/-- Idempotent transformation $e_a$ on `Fin 4` sending $0, 1, 3 \mapsto 0$ and $2 \mapsto 2$. -/
def counterexampleIdemA : Function.End (Fin 4)
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 0

/-- Idempotent transformation $e_b$ on `Fin 4` sending $0, 2, 3 \mapsto 0$ and $1 \mapsto 1$. -/
def counterexampleIdemB : Function.End (Fin 4)
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0

/-- Idempotent transformation $e_0$ on `Fin 4` sending all of $0, 1, 2, 3 \mapsto 0$. -/
def counterexampleIdem0 : Function.End (Fin 4) := fun _ ↦ 0

/-- The 4-element set $\{e_1, e_a, e_b, e_0\} \subseteq \mathrm{End}(\mathrm{Fin}\, 4)$. -/
@[expose]
def counterexampleCarrier : Set (Function.End (Fin 4)) :=
  {counterexampleIdem1, counterexampleIdemA, counterexampleIdemB, counterexampleIdem0}

private lemma counterexample_mul_table :
    (counterexampleIdem1 * counterexampleIdem1 = counterexampleIdem1) ∧
    (counterexampleIdem1 * counterexampleIdemA = counterexampleIdemA) ∧
    (counterexampleIdem1 * counterexampleIdemB = counterexampleIdemB) ∧
    (counterexampleIdem1 * counterexampleIdem0 = counterexampleIdem0) ∧
    (counterexampleIdemA * counterexampleIdem1 = counterexampleIdemA) ∧
    (counterexampleIdemA * counterexampleIdemA = counterexampleIdemA) ∧
    (counterexampleIdemA * counterexampleIdemB = counterexampleIdem0) ∧
    (counterexampleIdemA * counterexampleIdem0 = counterexampleIdem0) ∧
    (counterexampleIdemB * counterexampleIdem1 = counterexampleIdemB) ∧
    (counterexampleIdemB * counterexampleIdemA = counterexampleIdem0) ∧
    (counterexampleIdemB * counterexampleIdemB = counterexampleIdemB) ∧
    (counterexampleIdemB * counterexampleIdem0 = counterexampleIdem0) ∧
    (counterexampleIdem0 * counterexampleIdem1 = counterexampleIdem0) ∧
    (counterexampleIdem0 * counterexampleIdemA = counterexampleIdem0) ∧
    (counterexampleIdem0 * counterexampleIdemB = counterexampleIdem0) ∧
    (counterexampleIdem0 * counterexampleIdem0 = counterexampleIdem0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact funext fun x ↦ by fin_cases x <;> rfl

/-- The 4-element Clifford monoid of idempotent transformations
$\mathbf{M} = \{e_1, e_a, e_b, e_0\} \le \mathrm{End}(\mathrm{Fin}\, 4)$. -/
def counterexampleCliffordMonoid : Subsemigroup (Function.End (Fin 4)) where
  carrier := counterexampleCarrier
  mul_mem' := by
    obtain ⟨h11, h1a, h1b, h10, ha1, haa, hab, ha0, hb1, hba, hbb, hb0, h01, h0a, h0b, h00⟩ :=
      counterexample_mul_table
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · rw [h11]; exact Or.inl rfl
    · rw [h1a]; exact Or.inr (Or.inl rfl)
    · rw [h1b]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [h10]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [ha1]; exact Or.inr (Or.inl rfl)
    · rw [haa]; exact Or.inr (Or.inl rfl)
    · rw [hab]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [ha0]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hb1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hba]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hbb]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hb0]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h01]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h0a]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h0b]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h00]; exact Or.inr (Or.inr (Or.inr rfl))

@[simp]
theorem mem_counterexampleCliffordMonoid_iff {f : Function.End (Fin 4)} :
    f ∈ counterexampleCliffordMonoid ↔
      f = counterexampleIdem1 ∨ f = counterexampleIdemA ∨
      f = counterexampleIdemB ∨ f = counterexampleIdem0 := Iff.rfl

theorem counterexampleCliffordMonoid_mul_self (x : counterexampleCliffordMonoid) :
    x * x = x := by
  obtain ⟨h11, _, _, _, _, haa, _, _, _, _, hbb, _, _, _, _, h00⟩ := counterexample_mul_table
  apply Subtype.ext
  change x.1 * x.1 = x.1
  rcases mem_counterexampleCliffordMonoid_iff.mp x.2 with hx | hx | hx | hx <;> rw [hx]
  · exact h11
  · exact haa
  · exact hbb
  · exact h00

theorem counterexampleCliffordMonoid_mul_comm (x y : counterexampleCliffordMonoid) :
    x * y = y * x := by
  obtain ⟨_, h1a, h1b, h10, ha1, _, hab, ha0, hb1, hba, _, hb0, h01, h0a, h0b, _⟩ :=
    counterexample_mul_table
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rcases mem_counterexampleCliffordMonoid_iff.mp x.2 with hx | hx | hx | hx <;>
    rcases mem_counterexampleCliffordMonoid_iff.mp y.2 with hy | hy | hy | hy <;>
    rw [hx, hy] <;>
    simp only [h1a, ha1, h1b, hb1, h10, h01, hab, hba, ha0, h0a, hb0, h0b]

instance instIsInverseSemigroupCounterexampleCliffordMonoid :
    IsInverseSemigroup counterexampleCliffordMonoid where
  star x := x
  star_involutive _ := rfl
  star_mul x y := counterexampleCliffordMonoid_mul_comm x y
  mul_star_mul_self x := by
    rw [counterexampleCliffordMonoid_mul_self x, counterexampleCliffordMonoid_mul_self x]
  comm_of_idempotent _ _ := counterexampleCliffordMonoid_mul_comm _ _

theorem isCliffordSemigroup_counterexampleCliffordMonoid :
    IsCliffordSemigroup counterexampleCliffordMonoid :=
  fun e _ x ↦ counterexampleCliffordMonoid_mul_comm e x

/-- The identity element $1 = \mathrm{id}$ of `counterexampleCliffordMonoid`. -/
def counterexampleOne : counterexampleCliffordMonoid :=
  ⟨counterexampleIdem1, Or.inl rfl⟩

/-- Partition $Y_e$ of `Fin 4` assigning a fixed singleton subset to each of the 4 idempotents in
`counterexampleCliffordMonoid`. -/
def counterexamplePartition (e : IdempotentPoset counterexampleCliffordMonoid) :
    Set (Fin 4) :=
  {x : Fin 4 |
    (e.val.1 = counterexampleIdem1 ∧ x = 3) ∨
    (e.val.1 = counterexampleIdemA ∧ x = 2) ∨
    (e.val.1 = counterexampleIdemB ∧ x = 1) ∨
    (e.val.1 = counterexampleIdem0 ∧ x = 0)}

/-- **Counterexample to the unguarded statement of Lemma 4.12 / Corollary 4.13**
(`ReverseRepresentation.tex`, L569–594):
The 4-element Clifford monoid `counterexampleCliffordMonoid` on `Fin 4` satisfies:
1. It is a Clifford monoid of transformations of `Fin 4` containing $1 = \mathrm{id}$.
2. For every idempotent $e \in E(\mathbf{M})$, the component group $F(e) = \{e\}$ is a 1-element
   cyclic group acting on $Y_e$ (`counterexamplePartition e`) as a single 1-cycle, and admits a
   genuine `Underrepresentation` on $Y_e$.
3. Yet `counterexampleCliffordMonoid` has NO unrepresentation (`IsEmpty (Unrepresentation _)`),
   because $e_a(Y_1) = \{0\} \nsubseteq Y_{e_a} = \{2\}$ and for every $y \in \mathrm{Fin}\, 4$,
   $e_a(y) = e_0(y)$ or $e_b(y) = e_0(y)$. -/
theorem cliffordMonoid_component_underrep_not_unrep_counterexample :
    IsCliffordSemigroup counterexampleCliffordMonoid ∧
      counterexampleOne.1 = id ∧
      (∀ e : IdempotentPoset counterexampleCliffordMonoid,
        Nonempty (Underrepresentation
          (subsemigroupCarrier counterexampleCliffordMonoid
            (cliffordComponent counterexampleCliffordMonoid e))
          (counterexamplePartition e))) ∧
      IsEmpty (Unrepresentation counterexampleCliffordMonoid) := by
  refine ⟨isCliffordSemigroup_counterexampleCliffordMonoid, rfl, ?_, ?_⟩
  · intro e
    have hfe : subsemigroupCarrier counterexampleCliffordMonoid
        (cliffordComponent counterexampleCliffordMonoid e) = {e.val.1} := by
      ext f
      simp only [mem_subsemigroupCarrier_iff, mem_cliffordComponent_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgg : g * star g = g := counterexampleCliffordMonoid_mul_self g
        rw [hgg] at hg
        exact congrArg Subtype.val hg
      · rintro rfl
        exact ⟨e.val, counterexampleCliffordMonoid_mul_self e.val, rfl⟩
    have hdisj :
        counterexampleIdem1 ≠ counterexampleIdemA ∧
        counterexampleIdem1 ≠ counterexampleIdemB ∧
        counterexampleIdem1 ≠ counterexampleIdem0 ∧
        counterexampleIdemA ≠ counterexampleIdemB ∧
        counterexampleIdemA ≠ counterexampleIdem0 ∧
        counterexampleIdemB ≠ counterexampleIdem0 := by
      refine ⟨fun h ↦ by have := congrFun h 1; revert this; decide,
        fun h ↦ by have := congrFun h 2; revert this; decide,
        fun h ↦ by have := congrFun h 1; revert this; decide,
        fun h ↦ by have := congrFun h 2; revert this; decide,
        fun h ↦ by have := congrFun h 2; revert this; decide,
        fun h ↦ by have := congrFun h 1; revert this; decide⟩
    rcases hdisj with ⟨h1a, h1b, h10, hab, ha0, hb0⟩
    have hYe : ∃ y₀ : Fin 4, counterexamplePartition e = {y₀} ∧ e.val.1 y₀ = y₀ := by
      rcases mem_counterexampleCliffordMonoid_iff.mp e.val.2 with he | he | he | he
      · refine ⟨3, ?_, by rw [he]; rfl⟩
        ext x
        simp only [counterexamplePartition, he, Set.mem_ofPred, Set.mem_singleton_iff,
          true_and, h1a, h1b, h10, false_and, or_false]
      · refine ⟨2, ?_, by rw [he]; rfl⟩
        ext x
        simp only [counterexamplePartition, he, Set.mem_ofPred, Set.mem_singleton_iff,
          true_and, Ne.symm h1a, hab, ha0, false_and, or_false, false_or]
      · refine ⟨1, ?_, by rw [he]; rfl⟩
        ext x
        simp only [counterexamplePartition, he, Set.mem_ofPred, Set.mem_singleton_iff,
          true_and, Ne.symm h1b, Ne.symm hab, hb0, false_and, or_false, false_or]
      · refine ⟨0, ?_, by rw [he]; rfl⟩
        ext x
        simp only [counterexamplePartition, he, Set.mem_ofPred, Set.mem_singleton_iff,
          true_and, Ne.symm h10, Ne.symm ha0, Ne.symm hb0, false_and, false_or]
    rcases hYe with ⟨y₀, hYeq, hfix⟩
    have hInv : IsActionInvariant
        (subsemigroupCarrier counterexampleCliffordMonoid
          (cliffordComponent counterexampleCliffordMonoid e))
        (counterexamplePartition e) := by
      intro f hf y hy
      rw [hfe, Set.mem_singleton_iff] at hf
      rw [hYeq, Set.mem_singleton_iff] at hy ⊢
      rw [hf, hy, hfix]
    have heMem : e.val.1 ∈ subsemigroupCarrier counterexampleCliffordMonoid
        (cliffordComponent counterexampleCliffordMonoid e) := by
      rw [hfe]; exact Set.mem_singleton e.val.1
    have hyMem : y₀ ∈ counterexamplePartition e := by
      rw [hYeq]; exact Set.mem_singleton y₀
    refine ⟨{
      invariant := hInv
      toEquiv :=
        { toFun := fun _ ↦ ⟨e.val.1, heMem⟩
          invFun := fun _ ↦ ⟨y₀, hyMem⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            apply Subtype.ext
            rw [hYeq, Set.mem_singleton_iff] at hy
            exact hy.symm
          right_inv := fun ⟨f, hf⟩ ↦ by
            apply Subtype.ext
            rw [hfe, Set.mem_singleton_iff] at hf
            exact hf.symm }
      map_smul' := fun ⟨f, hf⟩ _ ↦ by
        rw [hfe, Set.mem_singleton_iff] at hf
        subst hf
        exact (congrArg Subtype.val (counterexampleCliffordMonoid_mul_self e.val)).symm }⟩
  · refine ⟨fun U ↦ ?_⟩
    let φ : ActionIso counterexampleCliffordMonoid := unrepToActionIso U
    let y : Fin 4 := φ.toEquiv.symm counterexampleOne
    let sA : counterexampleCliffordMonoid := ⟨counterexampleIdemA, Or.inr (Or.inl rfl)⟩
    let sB : counterexampleCliffordMonoid := ⟨counterexampleIdemB, Or.inr (Or.inr (Or.inl rfl))⟩
    let s0 : counterexampleCliffordMonoid := ⟨counterexampleIdem0, Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨_, _, _, _, ha1, _, _, _, hb1, _, _, _, h01, _, _, _⟩ := counterexample_mul_table
    have hAy : φ.toEquiv.symm sA = counterexampleIdemA y := by
      have hmul : sA * counterexampleOne = sA := Subtype.ext ha1
      calc φ.toEquiv.symm sA = φ.toEquiv.symm (sA * counterexampleOne) := by rw [hmul]
        _ = counterexampleIdemA y := φ.symm_map_mul sA counterexampleOne
    have hBy : φ.toEquiv.symm sB = counterexampleIdemB y := by
      have hmul : sB * counterexampleOne = sB := Subtype.ext hb1
      calc φ.toEquiv.symm sB = φ.toEquiv.symm (sB * counterexampleOne) := by rw [hmul]
        _ = counterexampleIdemB y := φ.symm_map_mul sB counterexampleOne
    have h0y : φ.toEquiv.symm s0 = counterexampleIdem0 y := by
      have hmul : s0 * counterexampleOne = s0 := Subtype.ext h01
      calc φ.toEquiv.symm s0 = φ.toEquiv.symm (s0 * counterexampleOne) := by rw [hmul]
        _ = counterexampleIdem0 y := φ.symm_map_mul s0 counterexampleOne
    have hcoll_all : ∀ z : Fin 4, counterexampleIdemA z = counterexampleIdem0 z ∨
        counterexampleIdemB z = counterexampleIdem0 z :=
      fun z ↦ by fin_cases z <;> decide
    rcases hcoll_all y with hA0 | hB0
    · have hEq : sA = s0 := φ.toEquiv.symm.injective (by rw [hAy, h0y, hA0])
      have hval : counterexampleIdemA 2 = counterexampleIdem0 2 :=
        congrFun (congrArg Subtype.val hEq) 2
      revert hval; decide
    · have hEq : sB = s0 := φ.toEquiv.symm.injective (by rw [hBy, h0y, hB0])
      have hval : counterexampleIdemB 1 = counterexampleIdem0 1 :=
        congrFun (congrArg Subtype.val hEq) 1
      revert hval; decide

/-- A compatible partition $(Y_e)_{e \in E(\mathbf{M})}$ of $X$ into component underrepresentations
for a Clifford monoid $\mathbf{M}$ of transformations with identity `one : M`
(`ReverseRepresentation.tex`, L569–582):
1. $(Y_e)_{e \in E(\mathbf{M})}$ partitions $X$: every $x \in X$ belongs to $Y_e$ for a unique
   idempotent $e \in E(\mathbf{M})$.
2. Each component group $F(e)$ has an `Underrepresentation` on $Y_e$.
3. For every idempotent $e \in E(\mathbf{M})$ and every $y \in Y_1$, $e(y) \in Y_e$ (the step
   invoked at `ReverseRepresentation.tex`, L581). -/
structure CliffordComponentPartition (M : Subsemigroup (Function.End X))
    [IsInverseSemigroup M] (one : IdempotentPoset M) where
  /-- Family of subsets $Y_e \subseteq X$ indexed by idempotents $e \in E(\mathbf{M})$. -/
  Y : IdempotentPoset M → Set X
  /-- Every $x \in X$ belongs to $Y_e$ for a unique idempotent $e \in E(\mathbf{M})$. -/
  partition : ∀ x : X, ∃! e : IdempotentPoset M, x ∈ Y e
  /-- Underrepresentation of each component group $F(e)$ on $Y_e$. -/
  underrep : ∀ e : IdempotentPoset M,
    Underrepresentation (subsemigroupCarrier M (cliffordComponent M e)) (Y e)
  /-- Idempotent compatibility $e(Y_1) \subseteq Y_e$ (`ReverseRepresentation.tex`, L581). -/
  idem_maps_one : ∀ (e : IdempotentPoset M), ∀ y ∈ Y one, e.val.1 y ∈ Y e

/-- **Lemma 4.12** (evaluation at $y \in Y_1$ is an unrepresenting map,
`ReverseRepresentation.tex`, L572, L577–590):
Given `CliffordComponentPartition M one` on a Clifford monoid $\mathbf{M}$ of transformations of
$X$, for every $y \in Y_1$, the evaluation map $\varepsilon_y : \mathbf{M} \to X$,
$g \mapsto g(y)$ is bijective and its inverse $\varepsilon_y^{-1} : X \simeq \mathbf{M}$ is an
unrepresentation (`ActionIso M`) of $\mathbf{M}$. -/
noncomputable def cliffordMonoid_eval_is_unrepresentation
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M) {one : IdempotentPoset M}
    (D : CliffordComponentPartition M one) (y : X) (hy : y ∈ D.Y one) :
    {φ : ActionIso M // ∀ g : M, φ.toEquiv.symm g = g.1 y} := by
  -- For each `e`, `y_e = e(y) ∈ Y_e` (`ReverseRepresentation.tex`, L580–581):
  have h_mem_Ye : ∀ (e : IdempotentPoset M) {g : M},
      g ∈ cliffordComponent M e → g.1 y ∈ D.Y e := by
    intro e g hg
    have hge : g * e.val = g := (idem_mul_eq_self_of_mem_cliffordComponent hC hg).2
    have hgy : g.1 y = g.1 (e.val.1 y) := by
      conv_lhs => rw [← hge]
      rfl
    rw [hgy]
    exact (D.underrep e).invariant g.1 ⟨g, hg, rfl⟩ (e.val.1 y) (D.idem_maps_one e y hy)
  -- Show `g ↦ g(y)` is injective on `M`:
  have hInj : Function.Injective (fun g : M ↦ g.1 y) := by
    intro g₁ g₂ hEq
    have hEq' : g₁.1 y = g₂.1 y := hEq
    let e₁ : IdempotentPoset M := cliffordIdempotentOf g₁
    let e₂ : IdempotentPoset M := cliffordIdempotentOf g₂
    have hg₁ : g₁ ∈ cliffordComponent M e₁ := mem_cliffordComponent_cliffordIdempotentOf g₁
    have hg₂ : g₂ ∈ cliffordComponent M e₂ := mem_cliffordComponent_cliffordIdempotentOf g₂
    have hm₁ : g₁.1 y ∈ D.Y e₁ := h_mem_Ye e₁ hg₁
    have hm₂ : g₁.1 y ∈ D.Y e₂ := by
      rw [hEq']
      exact h_mem_Ye e₂ hg₂
    have he12 : e₁ = e₂ := (D.partition (g₁.1 y)).unique hm₁ hm₂
    have hg₂' : g₂ ∈ cliffordComponent M e₁ := he12 ▸ hg₂
    let ye : D.Y e₁ := ⟨e₁.val.1 y, D.idem_maps_one e₁ y hy⟩
    have hge₁ : g₁ * e₁.val = g₁ := (idem_mul_eq_self_of_mem_cliffordComponent hC hg₁).2
    have hge₂ : g₂ * e₁.val = g₂ := (idem_mul_eq_self_of_mem_cliffordComponent hC hg₂').2
    have hEvalEq :
        (D.underrep e₁).evalY ⟨g₁.1, ⟨g₁, hg₁, rfl⟩⟩ ye =
          (D.underrep e₁).evalY ⟨g₂.1, ⟨g₂, hg₂', rfl⟩⟩ ye := by
      apply Subtype.ext
      change (g₁ * e₁.val).1 y = (g₂ * e₁.val).1 y
      rw [hge₁, hge₂, hEq']
    have hMapEq := congrArg Subtype.val (congrArg (D.underrep e₁) hEvalEq)
    rw [(D.underrep e₁).map_evalY, (D.underrep e₁).map_evalY] at hMapEq
    rcases ((D.underrep e₁) ye).2 with ⟨h, hh, hval⟩
    have hMulEq : g₁ * h = g₂ * h := Subtype.ext (by simpa [hval] using hMapEq)
    have hsh : h * star h = e₁.val := mem_cliffordComponent_iff.mp hh
    calc
      g₁ = g₁ * e₁.val := hge₁.symm
      _ = (g₁ * h) * star h := by rw [← hsh, ← mul_assoc]
      _ = (g₂ * h) * star h := by rw [hMulEq]
      _ = g₂ * e₁.val := by rw [mul_assoc, hsh]
      _ = g₂ := hge₂
  -- Show `g ↦ g(y)` is surjective onto `X`:
  have hSurj : Function.Surjective (fun g : M ↦ g.1 y) := by
    intro x
    rcases D.partition x with ⟨e, hxe, _⟩
    let ye : D.Y e := ⟨e.val.1 y, D.idem_maps_one e y hy⟩
    rcases ((D.underrep e) ⟨x, hxe⟩).2 with ⟨k, hk, hkval⟩
    rcases ((D.underrep e) ye).2 with ⟨h, hh, hhval⟩
    let g : M := k * star h
    have hsh : star h ∈ cliffordComponent M e := star_mem_cliffordComponent hC hh
    have hg : g ∈ cliffordComponent M e := mul_mem_cliffordComponent hC e hk hsh
    refine ⟨g, ?_⟩
    have hge : g * e.val = g := (idem_mul_eq_self_of_mem_cliffordComponent hC hg).2
    have hgy_ye : g.1 y = ((D.underrep e).evalY ⟨g.1, ⟨g, hg, rfl⟩⟩ ye).1 := by
      change g.1 y = (g * e.val).1 y
      rw [hge]
    change g.1 y = x
    rw [hgy_ye]
    suffices hSub : (D.underrep e).evalY ⟨g.1, ⟨g, hg, rfl⟩⟩ ye = ⟨x, hxe⟩ from
      congrArg Subtype.val hSub
    apply (D.underrep e).toEquiv.injective
    apply Subtype.ext
    rw [(D.underrep e).map_evalY, ← hhval, ← hkval]
    have hkh : (k * star h) * h = k := by
      rw [mul_assoc, ← hC.mul_star_eq_star_mul h, mem_cliffordComponent_iff.mp hh,
        (idem_mul_eq_self_of_mem_cliffordComponent hC hk).2]
    exact congrArg Subtype.val hkh
  let ψ : M ≃ X := Equiv.ofBijective (fun g : M ↦ g.1 y) ⟨hInj, hSurj⟩
  refine ⟨{
    toEquiv := ψ.symm
    map_smul' := fun f x ↦ by
      simp only [evalAction_apply, compAction_apply]
      apply ψ.injective
      rw [ψ.apply_symm_apply]
      change f.1 x = f.1 ((ψ.symm x).1 y)
      have hx : (ψ.symm x).1 y = x := ψ.apply_symm_apply x
      rw [hx] }, fun g ↦ rfl⟩

/-- **Lemma 4.12** (converse of the second sentence, `ReverseRepresentation.tex`, L572):
For any `CliffordComponentPartition M one` (with `one.val.1 = id`) and any unrepresentation
`φ : ActionIso M`, the element $y = \varphi^{-1}(1_X)$ necessarily lies in `D.Y one`, and
$\varphi^{-1}(g) = g(y)$ for every $g \in \mathbf{M}$. -/
theorem cliffordMonoid_actionIso_symm_one_mem
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M) {one : IdempotentPoset M} (hone : one.val.1 = id)
    (D : CliffordComponentPartition M one) (φ : ActionIso M) :
    φ.toEquiv.symm one.val ∈ D.Y one ∧
      ∀ g : M, φ.toEquiv.symm g = g.1 (φ.toEquiv.symm one.val) := by
  have hmul_one : ∀ g : M, g * one.val = g := fun g ↦
    Subtype.ext (show g.1 * one.val.1 = g.1 by rw [hone]; rfl)
  have hEval : ∀ g : M, φ.toEquiv.symm g = g.1 (φ.toEquiv.symm one.val) := fun g ↦ by
    rw [← φ.symm_map_mul, hmul_one g]
  refine ⟨?_, hEval⟩
  let y : X := φ.toEquiv.symm one.val
  rcases D.partition y with ⟨e, hye, _⟩
  have hfix : e.val.1 y = y := by
    let ySub : D.Y e := ⟨y, hye⟩
    let eSub : subsemigroupCarrier M (cliffordComponent M e) :=
      ⟨e.val.1, ⟨e.val, mem_cliffordComponent_self e, rfl⟩⟩
    suffices hSub : (D.underrep e).evalY eSub ySub = ySub from congrArg Subtype.val hSub
    apply (D.underrep e).toEquiv.injective
    apply Subtype.ext
    rw [(D.underrep e).map_evalY]
    rcases ((D.underrep e) ySub).2 with ⟨h, hh, hval⟩
    rw [← hval]
    exact congrArg Subtype.val (idem_mul_eq_self_of_mem_cliffordComponent hC hh).1
  have hEq : e.val = one.val := by
    calc
      e.val = e.val * one.val := (hmul_one e.val).symm
      _ = e.val * φ y := by rw [φ.apply_symm_apply]
      _ = φ (e.val.1 y) := (φ.map_eval e.val y).symm
      _ = φ y := by rw [hfix]
      _ = one.val := φ.apply_symm_apply one.val
  exact Eq.mp (congrArg (fun i ↦ y ∈ D.Y i) (IdempotentPoset.ext hEq)) hye

/-- **Lemma 4.12** (bijection between $Y_{1_X}$ and unrepresentations,
`ReverseRepresentation.tex`, L572):
For any `CliffordComponentPartition M one` (with `one.val.1 = id`), assigning $y \in Y_{1_X}$ to
$\varepsilon_y^{-1} \in \mathrm{Iso}(\varepsilon_{\mathbf{M}}, \circ_{\mathbf{M}})$ gives a
bijection `D.Y one ≃ ActionIso M` with inverse $\varphi \mapsto \varphi^{-1}(1_X)$. -/
noncomputable def cliffordMonoid_actionIso_equiv_one_component
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M) {one : IdempotentPoset M} (hone : one.val.1 = id)
    (D : CliffordComponentPartition M one) : D.Y one ≃ ActionIso M where
  toFun y := (cliffordMonoid_eval_is_unrepresentation hC D y.1 y.2).1
  invFun φ := ⟨φ.toEquiv.symm one.val,
    (cliffordMonoid_actionIso_symm_one_mem hC hone D φ).1⟩
  left_inv y := by
    apply Subtype.ext
    change (cliffordMonoid_eval_is_unrepresentation hC D y.1 y.2).1.toEquiv.symm one.val = y.1
    rw [(cliffordMonoid_eval_is_unrepresentation hC D y.1 y.2).2 one.val, hone]
    rfl
  right_inv φ := by
    let y : D.Y one := ⟨φ.toEquiv.symm one.val,
      (cliffordMonoid_actionIso_symm_one_mem hC hone D φ).1⟩
    let ψ := (cliffordMonoid_eval_is_unrepresentation hC D y.1 y.2).1
    have hSymm : ∀ g : M, ψ.toEquiv.symm g = φ.toEquiv.symm g := by
      intro g
      rw [(cliffordMonoid_eval_is_unrepresentation hC D y.1 y.2).2 g]
      exact ((cliffordMonoid_actionIso_symm_one_mem hC hone D φ).2 g).symm
    apply ActionIso.ext
    intro x
    apply φ.toEquiv.symm.injective
    rw [← hSymm (ψ x), ψ.symm_apply_apply, φ.symm_apply_apply]

/-- **Sharp Repaired Lemma 4.12** (`ReverseRepresentation.tex`, L569–590):
Let $\mathbf{M}$ be a Clifford monoid of transformations of $X$ with identity element
`one : IdempotentPoset M` (`one.val.1 = id`). Then $\mathbf{M}$ has an unrepresentation
(`Nonempty (Unrepresentation M)`) if and only if $X$ admits a partition
$(Y_e)_{e \in E(\mathbf{M})}$ into component underrepresentations satisfying $e(Y_1) \subseteq Y_e$
for all $e \in E(\mathbf{M})$ (`Nonempty (CliffordComponentPartition M one)`). -/
theorem cliffordMonoid_has_unrepresentation_iff
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M) (one : IdempotentPoset M) (hone : one.val.1 = id) :
    Nonempty (Unrepresentation M) ↔ Nonempty (CliffordComponentPartition M one) := by
  have hone_le : ∀ e : IdempotentPoset M, e ≤ one := by
    intro e
    rw [IdempotentPoset.le_iff_mul_eq_left]
    apply Subtype.ext
    change e.val.1 * one.val.1 = e.val.1
    rw [hone]
    rfl
  constructor
  · rintro ⟨U⟩
    let φ : ActionIso M := unrepToActionIso U
    have hFam : IsCliffordComponentUnderrepFamily φ.toEquiv :=
      (clifford_unrepresentation_iff_component_underrepresentations hC φ.toEquiv).mp φ.map_eval
    refine ⟨{
      Y := cliffordPreimage φ
      partition := fun x ↦
        ⟨cliffordIdempotentOf (φ x), mem_cliffordComponent_cliffordIdempotentOf (φ x),
          fun e he ↦ IdempotentPoset.ext he.symm⟩
      underrep := fun e ↦ hFam.underrepresentation e
      idem_maps_one := fun e y hy ↦ hFam.connecting_mem (hone_le e) y hy }⟩
  · rintro ⟨D⟩
    have hOneMem : one.val ∈ cliffordComponent M one := mem_cliffordComponent_self one
    let y₁ : D.Y one := (D.underrep one).toEquiv.symm ⟨one.val.1, ⟨one.val, hOneMem, rfl⟩⟩
    exact ⟨actionIsoToUnrep (cliffordMonoid_eval_is_unrepresentation hC D y₁.1 y₁.2).1⟩

/-- If a multiplicatively closed set of transformations $T \subseteq \mathrm{End}(X)$ leaves
$Y \subseteq X$ invariant and acts sharply transitively on $Y$ from a basepoint $y_0 \in Y$
(i.e. $t \mapsto t(y_0)$ is a bijection $T \simeq Y$), then the inverse bijection
$\varphi : Y \simeq T$ is an `Underrepresentation T Y`. -/
noncomputable def underrepresentationOfRegularOrbit {T : Set (Function.End X)} {Y : Set X}
    (hInv : IsActionInvariant T Y) (hMul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (y₀ : Y) (hBij : Function.Bijective
      (fun t : T ↦ (⟨t.1 y₀.1, isActionInvariant_iff.mp hInv t.1 t.2 y₀.1 y₀.2⟩ : Y))) :
    Underrepresentation T Y :=
  let ψ : T ≃ Y := Equiv.ofBijective
    (fun t : T ↦ ⟨t.1 y₀.1, isActionInvariant_iff.mp hInv t.1 t.2 y₀.1 y₀.2⟩) hBij
  { invariant := hInv
    toEquiv := ψ.symm
    map_smul' := fun s y ↦ by
      let t : T := ψ.symm y
      have ht : (⟨t.1 y₀.1, isActionInvariant_iff.mp hInv t.1 t.2 y₀.1 y₀.2⟩ : Y) = y :=
        ψ.apply_symm_apply y
      have hty : t.1 y₀.1 = y.1 := congrArg Subtype.val ht
      let st : T := ⟨s.1 * t.1, hMul s.1 s.2 t.1 t.2⟩
      have hst : ψ st = ⟨s.1 y.1, isActionInvariant_iff.mp hInv s.1 s.2 y.1 y.2⟩ := by
        apply Subtype.ext
        change s.1 (t.1 y₀.1) = s.1 y.1
        rw [hty]
      have hsymm : ψ.symm ⟨s.1 y.1, isActionInvariant_iff.mp hInv s.1 s.2 y.1 y.2⟩ = st := by
        rw [← hst, ψ.symm_apply_apply]
      exact congrArg Subtype.val hsymm }

/-- Hypothesis of **Corollary 4.13** (`ReverseRepresentation.tex`, L592–594) on a component group
$F(e)$ and subset $Y_e \subseteq X$:
1. $Y_e$ is invariant under $F(e)$ and nonempty.
2. $F(e) = \{p^n : n \in \mathbb{Z}\}$ is a cyclic group generated by an element
   $p \in \mathrm{MaximalSubgroup}\, e$ that acts on $Y_e$ as a single cycle (transitively via
   integer powers $p^n$, parallel to `IsSingleCyclePerm` in Proposition 3.12). -/
structure IsSingleCycleComponentOn (M : Subsemigroup (Function.End X)) [IsInverseSemigroup M]
    (e : IdempotentPoset M) (Ye : Set X) : Prop where
  /-- Invariance of $Y_e$ under $F(e)$. -/
  invariant : IsActionInvariant (subsemigroupCarrier M (cliffordComponent M e)) Ye
  /-- Nonemptiness of the component domain $Y_e$. -/
  nonempty : Ye.Nonempty
  /-- $F(e) = \{p^n : n \in \mathbb{Z}\}$ is cyclic and $p$ acts on $Y_e$ as a single cycle. -/
  exists_single_cycle_gen : ∃ p : IdempotentPoset.MaximalSubgroup e,
    (∀ g : IdempotentPoset.MaximalSubgroup e, ∃ n : ℤ, p ^ n = g) ∧
    (∀ x ∈ Ye, ∀ y ∈ Ye, ∃ n : ℤ, (p ^ n).val.1 x = y)

private theorem clifford_mul_comm_of_cyclic_components
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M)
    (hCyclic : ∀ e : IdempotentPoset M, ∃ p : IdempotentPoset.MaximalSubgroup e,
      ∀ g : IdempotentPoset.MaximalSubgroup e, ∃ n : ℤ, p ^ n = g)
    (g₁ g₂ : M) : g₁ * g₂ = g₂ * g₁ := by
  let e₁ : IdempotentPoset M := cliffordIdempotentOf g₁
  let e₂ : IdempotentPoset M := cliffordIdempotentOf g₂
  let f : IdempotentPoset M := e₁ ⊓ e₂
  have hfg₁ : f.val * g₁ ∈ cliffordComponent M f :=
    connectingMul_mem_cliffordComponent hC inf_le_left
      (mem_cliffordComponent_cliffordIdempotentOf g₁)
  have hfg₂ : f.val * g₂ ∈ cliffordComponent M f :=
    connectingMul_mem_cliffordComponent hC inf_le_right
      (mem_cliffordComponent_cliffordIdempotentOf g₂)
  let a₁ : IdempotentPoset.MaximalSubgroup f :=
    ⟨f.val * g₁, by rwa [← cliffordComponent_eq_greenHClass hC f]⟩
  let a₂ : IdempotentPoset.MaximalSubgroup f :=
    ⟨f.val * g₂, by rwa [← cliffordComponent_eq_greenHClass hC f]⟩
  rcases hCyclic f with ⟨p, hp⟩
  rcases hp a₁ with ⟨n₁, hn₁⟩
  rcases hp a₂ with ⟨n₂, hn₂⟩
  have ha_comm : a₁ * a₂ = a₂ * a₁ := by
    rw [← hn₁, ← hn₂, ← zpow_add, add_comm, zpow_add]
  have hprod_comm : (f.val * g₁) * (f.val * g₂) = (f.val * g₂) * (f.val * g₁) := by
    simpa [IdempotentPoset.MaximalSubgroup.val_mul] using
      congrArg IdempotentPoset.MaximalSubgroup.val ha_comm
  have hf_mul_g1g2 : f.val * (g₁ * g₂) = g₁ * g₂ := by
    have h12 : g₁ * g₂ ∈ cliffordComponent M f := by
      rw [mem_cliffordComponent_iff, hC.mul_star_mul]
      rfl
    exact (idem_mul_eq_self_of_mem_cliffordComponent hC h12).1
  have hf_mul_g2g1 : f.val * (g₂ * g₁) = g₂ * g₁ := by
    have h21 : g₂ * g₁ ∈ cliffordComponent M f := by
      rw [mem_cliffordComponent_iff, hC.mul_star_mul]
      exact InverseSemigroup.comm_of_idempotent e₂.isIdempotent e₁.isIdempotent
    exact (idem_mul_eq_self_of_mem_cliffordComponent hC h21).1
  have hsimp : ∀ x y : M, (f.val * x) * (f.val * y) = f.val * (x * y) := by
    intro x y
    calc
      (f.val * x) * (f.val * y) = f.val * (x * f.val) * y := by simp only [mul_assoc]
      _ = f.val * (f.val * x) * y := by rw [← hC f.val f.isIdempotent x]
      _ = (f.val * f.val) * (x * y) := by simp only [mul_assoc]
      _ = f.val * (x * y) := by rw [f.isIdempotent.eq]
  rw [← hf_mul_g1g2, ← hf_mul_g2g1, ← hsimp g₁ g₂, ← hsimp g₂ g₁, hprod_comm]

/-- **Sharp Repaired Corollary 4.13** (`ReverseRepresentation.tex`, L592–594):
Let $\mathbf{M}$ be a Clifford monoid of transformations of $X$ with identity element
`one : IdempotentPoset M` (`one.val.1 = id`), and let $(Y_e)_{e \in E(\mathbf{M})}$ be a partition
of $X$ satisfying $e(Y_1) \subseteq Y_e$ for all $e \in E(\mathbf{M})$. If each component group
$F(e) = \{p_e^n : n \in \mathbb{Z}\}$ is a cyclic group whose generator $p_e$ acts on $Y_e$ as a
single cycle (`IsSingleCycleComponentOn M e (Y e)`), then $\mathbf{M}$ has an unrepresentation
(`Nonempty (Unrepresentation M)`).

The proof genuinely derives commutativity of $\mathbf{M}$ from cyclicity of the component groups
and deduces bijectivity of each component orbit map $g \mapsto g(y_0)$ from single-cycle
transitivity, commutativity, the partition, and $e(Y_1) \subseteq Y_e$. -/
theorem cliffordMonoid_unrepresentation_of_singleCycle_components
    {M : Subsemigroup (Function.End X)} [IsInverseSemigroup M]
    (hC : IsCliffordSemigroup M) (one : IdempotentPoset M) (hone : one.val.1 = id)
    (Y : IdempotentPoset M → Set X)
    (hPart : ∀ x : X, ∃! e : IdempotentPoset M, x ∈ Y e)
    (hIdem : ∀ (e : IdempotentPoset M), ∀ y ∈ Y one, e.val.1 y ∈ Y e)
    (hCycle : ∀ e : IdempotentPoset M, IsSingleCycleComponentOn M e (Y e)) :
    Nonempty (Unrepresentation M) := by
  -- Step A: Every component group is cyclic, hence `M` is commutative.
  have hComm : ∀ g₁ g₂ : M, g₁ * g₂ = g₂ * g₁ :=
    clifford_mul_comm_of_cyclic_components hC (fun e ↦ by
      rcases (hCycle e).exists_single_cycle_gen with ⟨p, hpGen, _⟩
      exact ⟨p, hpGen⟩)
  -- Pick a basepoint `y₁ ∈ Y one`.
  rcases (hCycle one).nonempty with ⟨y₁, hy₁⟩
  -- For any `e`, `F(e)` acts transitively on `Y e`.
  have hTrans : ∀ (e : IdempotentPoset M), ∀ x ∈ Y e, ∀ y ∈ Y e,
      ∃ h : M, h ∈ cliffordComponent M e ∧ h.1 x = y := by
    intro e x hx y hy
    rcases (hCycle e).exists_single_cycle_gen with ⟨p, _, hpTrans⟩
    rcases hpTrans x hx y hy with ⟨n, hn⟩
    refine ⟨(p ^ n).val, ?_, hn⟩
    rw [cliffordComponent_eq_greenHClass hC e]
    exact (p ^ n).mem
  -- Construct an underrepresentation of each `F(e)` on `Y e` via its regular orbit from `e(y₁)`.
  have hUnderrep : ∀ e : IdempotentPoset M,
      Underrepresentation (subsemigroupCarrier M (cliffordComponent M e)) (Y e) := by
    intro e
    have hMul : ∀ a ∈ subsemigroupCarrier M (cliffordComponent M e),
        ∀ b ∈ subsemigroupCarrier M (cliffordComponent M e),
        a * b ∈ subsemigroupCarrier M (cliffordComponent M e) := by
      rintro a ⟨ga, hga, rfl⟩ b ⟨gb, hgb, rfl⟩
      exact ⟨ga * gb, mul_mem_cliffordComponent hC e hga hgb, rfl⟩
    let ye : Y e := ⟨e.val.1 y₁, hIdem e y₁ hy₁⟩
    refine underrepresentationOfRegularOrbit (hCycle e).invariant hMul ye ⟨?_, ?_⟩
    · -- Injectivity of `t ↦ t(e(y₁))` on `F(e)`.
      rintro ⟨_, g₁, hg₁, rfl⟩ ⟨_, g₂, hg₂, rfl⟩ hEq
      have hEq_ye : g₁.1 (e.val.1 y₁) = g₂.1 (e.val.1 y₁) := congrArg Subtype.val hEq
      have hEq_y1 : g₁.1 y₁ = g₂.1 y₁ := by
        have h1 : g₁ * e.val = g₁ := (idem_mul_eq_self_of_mem_cliffordComponent hC hg₁).2
        have h2 : g₂ * e.val = g₂ := (idem_mul_eq_self_of_mem_cliffordComponent hC hg₂).2
        calc
          g₁.1 y₁ = (g₁ * e.val).1 y₁ := by rw [h1]
          _ = g₁.1 (e.val.1 y₁) := rfl
          _ = g₂.1 (e.val.1 y₁) := hEq_ye
          _ = (g₂ * e.val).1 y₁ := rfl
          _ = g₂.1 y₁ := by rw [h2]
      apply Subtype.ext
      funext x
      rcases hPart x with ⟨f, hxf, _⟩
      rcases hTrans f (f.val.1 y₁) (hIdem f y₁ hy₁) x hxf with ⟨h, hh, hhx⟩
      have hhf : h * f.val = h := (idem_mul_eq_self_of_mem_cliffordComponent hC hh).2
      have hhy1 : h.1 y₁ = x := by
        calc
          h.1 y₁ = (h * f.val).1 y₁ := by rw [hhf]
          _ = h.1 (f.val.1 y₁) := rfl
          _ = x := hhx
      calc
        g₁.1 x = g₁.1 (h.1 y₁) := by rw [hhy1]
        _ = (g₁ * h).1 y₁ := rfl
        _ = (h * g₁).1 y₁ := by rw [hComm g₁ h]
        _ = h.1 (g₁.1 y₁) := rfl
        _ = h.1 (g₂.1 y₁) := by rw [hEq_y1]
        _ = (h * g₂).1 y₁ := rfl
        _ = (g₂ * h).1 y₁ := by rw [hComm h g₂]
        _ = g₂.1 (h.1 y₁) := rfl
        _ = g₂.1 x := by rw [hhy1]
    · -- Surjectivity of `t ↦ t(e(y₁))` onto `Y e`.
      intro y
      rcases hTrans e ye.1 ye.2 y.1 y.2 with ⟨h, hh, hhy⟩
      refine ⟨⟨h.1, ⟨h, hh, rfl⟩⟩, ?_⟩
      exact Subtype.ext hhy
  rw [cliffordMonoid_has_unrepresentation_iff hC one hone]
  exact ⟨{
    Y := Y
    partition := hPart
    underrep := hUnderrep
    idem_maps_one := hIdem }⟩

/-- The family `counterexamplePartition` partitions `Fin 4` and every component group $F(e)$ of
`counterexampleCliffordMonoid` satisfies `IsSingleCycleComponentOn`, demonstrating that even with
the partition hypothesis and the single-cycle component hypothesis of **Corollary 4.13**, the
compatibility condition $e(Y_1) \subseteq Y_e$ (`idem_maps_one`) cannot be omitted. -/
theorem counterexamplePartition_partition_and_singleCycle :
    (∀ x : Fin 4, ∃! e : IdempotentPoset counterexampleCliffordMonoid,
      x ∈ counterexamplePartition e) ∧
    (∀ e : IdempotentPoset counterexampleCliffordMonoid,
      IsSingleCycleComponentOn counterexampleCliffordMonoid e (counterexamplePartition e)) := by
  constructor
  · intro x
    let e1 : IdempotentPoset counterexampleCliffordMonoid :=
      ⟨counterexampleOne, counterexampleCliffordMonoid_mul_self _⟩
    let eA : IdempotentPoset counterexampleCliffordMonoid :=
      ⟨⟨counterexampleIdemA, Or.inr (Or.inl rfl)⟩, counterexampleCliffordMonoid_mul_self _⟩
    let eB : IdempotentPoset counterexampleCliffordMonoid :=
      ⟨⟨counterexampleIdemB, Or.inr (Or.inr (Or.inl rfl))⟩,
        counterexampleCliffordMonoid_mul_self _⟩
    let e0 : IdempotentPoset counterexampleCliffordMonoid :=
      ⟨⟨counterexampleIdem0, Or.inr (Or.inr (Or.inr rfl))⟩,
        counterexampleCliffordMonoid_mul_self _⟩
    fin_cases x
    · refine ⟨e0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      rintro e (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨he, _⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact IdempotentPoset.ext (Subtype.ext he)
    · refine ⟨eB, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rintro e (⟨_, h⟩ | ⟨_, h⟩ | ⟨he, _⟩ | ⟨_, h⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact IdempotentPoset.ext (Subtype.ext he)
      · exact absurd h (by decide)
    · refine ⟨eA, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro e (⟨_, h⟩ | ⟨he, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · exact absurd h (by decide)
      · exact IdempotentPoset.ext (Subtype.ext he)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · refine ⟨e1, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro e (⟨he, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · exact IdempotentPoset.ext (Subtype.ext he)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro e
    rcases (cliffordMonoid_component_underrep_not_unrep_counterexample.2.2.1 e) with ⟨U⟩
    have hfe : subsemigroupCarrier counterexampleCliffordMonoid
        (cliffordComponent counterexampleCliffordMonoid e) = {e.val.1} := by
      ext f
      simp only [mem_subsemigroupCarrier_iff, mem_cliffordComponent_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hgg : g * star g = g := counterexampleCliffordMonoid_mul_self g
        rw [hgg] at hg
        exact congrArg Subtype.val hg
      · rintro rfl
        exact ⟨e.val, counterexampleCliffordMonoid_mul_self e.val, rfl⟩
    have heMem : e.val.1 ∈ subsemigroupCarrier counterexampleCliffordMonoid
        (cliffordComponent counterexampleCliffordMonoid e) := by
      rw [hfe]; exact Set.mem_singleton e.val.1
    let t₀ : subsemigroupCarrier counterexampleCliffordMonoid
        (cliffordComponent counterexampleCliffordMonoid e) := ⟨e.val.1, heMem⟩
    let y₀ : counterexamplePartition e := U.toEquiv.symm t₀
    have hUnique : ∀ y : counterexamplePartition e, y = y₀ := by
      intro y
      have hy : U y = t₀ := by
        apply Subtype.ext
        have h : (U y).1 ∈ ({e.val.1} : Set (Function.End (Fin 4))) := by
          rw [← hfe]; exact (U y).2
        exact Set.mem_singleton_iff.mp h
      exact U.toEquiv.injective (by rw [hy, U.toEquiv.apply_symm_apply])
    have hFix : e.val.1 y₀.1 = y₀.1 := by
      have hSub : U.evalY t₀ y₀ = y₀ := by
        apply U.toEquiv.injective
        apply Subtype.ext
        rw [U.map_evalY, U.toEquiv.apply_symm_apply]
        exact congrArg Subtype.val (counterexampleCliffordMonoid_mul_self e.val)
      exact congrArg Subtype.val hSub
    refine
      { invariant := U.invariant
        nonempty := ⟨y₀.1, y₀.2⟩
        exists_single_cycle_gen := ⟨1, ?_, ?_⟩ }
    · intro g
      refine ⟨0, ?_⟩
      apply IdempotentPoset.MaximalSubgroup.ext
      rw [zpow_zero, IdempotentPoset.MaximalSubgroup.val_one]
      have hg :=
        (isCliffordSemigroup_counterexampleCliffordMonoid.mem_greenHClass_iff
          e.isIdempotent).mp g.mem
      have hgg : g.val * star g.val = g.val := counterexampleCliffordMonoid_mul_self g.val
      rw [hgg] at hg
      exact hg.symm
    · intro x hx y hy
      refine ⟨0, ?_⟩
      rw [zpow_zero, IdempotentPoset.MaximalSubgroup.val_one]
      have hx0 : x = y₀.1 := congrArg Subtype.val (hUnique ⟨x, hx⟩)
      have hy0 : y = y₀.1 := congrArg Subtype.val (hUnique ⟨y, hy⟩)
      rw [hx0, hy0, hFix]

/-! ### 6. Non-Vacuity Witness on a Multi-Idempotent Clifford Monoid -/

/-- Constant-zero idempotent transformation on `Fin 2`. -/
def twoIdemConst0 : Function.End (Fin 2) := fun _ ↦ 0

/-- The 2-element set $\{\mathrm{id}, 0\} \subseteq \mathrm{End}(\mathrm{Fin}\, 2)$. -/
@[expose]
def twoIdemCarrier : Set (Function.End (Fin 2)) :=
  {id, twoIdemConst0}

/-- The 2-element Clifford monoid
$\mathbf{M} = \{\mathrm{id}, 0\} \le \mathrm{End}(\mathrm{Fin}\, 2)$ with two distinct
idempotents. -/
def twoIdemCliffordMonoid : Subsemigroup (Function.End (Fin 2)) where
  carrier := twoIdemCarrier
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

theorem twoIdemCliffordMonoid_mul_self (x : twoIdemCliffordMonoid) : x * x = x := by
  apply Subtype.ext
  change x.1 * x.1 = x.1
  rcases x.2 with hx | hx <;> rw [hx] <;> rfl

theorem twoIdemCliffordMonoid_mul_comm (x y : twoIdemCliffordMonoid) : x * y = y * x := by
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;> rw [hx, hy] <;> rfl

instance instIsInverseSemigroupTwoIdemCliffordMonoid :
    IsInverseSemigroup twoIdemCliffordMonoid where
  star x := x
  star_involutive _ := rfl
  star_mul x y := twoIdemCliffordMonoid_mul_comm x y
  mul_star_mul_self x := by
    rw [twoIdemCliffordMonoid_mul_self x, twoIdemCliffordMonoid_mul_self x]
  comm_of_idempotent _ _ := twoIdemCliffordMonoid_mul_comm _ _

theorem isCliffordSemigroup_twoIdemCliffordMonoid :
    IsCliffordSemigroup twoIdemCliffordMonoid :=
  fun e _ x ↦ twoIdemCliffordMonoid_mul_comm e x

/-- The identity idempotent $1 = \mathrm{id}$ in `IdempotentPoset twoIdemCliffordMonoid`. -/
def twoIdemOne : IdempotentPoset twoIdemCliffordMonoid :=
  ⟨⟨id, Or.inl rfl⟩, twoIdemCliffordMonoid_mul_self _⟩

/-- The constant-zero idempotent $0$ in `IdempotentPoset twoIdemCliffordMonoid`. -/
def twoIdemZero : IdempotentPoset twoIdemCliffordMonoid :=
  ⟨⟨twoIdemConst0, Or.inr rfl⟩, twoIdemCliffordMonoid_mul_self _⟩

/-- Canonical `ActionIso` on `twoIdemCliffordMonoid` sending $0 \mapsto 0$ and
$1 \mapsto \mathrm{id}$. -/
def twoIdemActionIso : ActionIso twoIdemCliffordMonoid where
  toEquiv :=
    { toFun := fun x ↦ if x = 0 then twoIdemZero.val else twoIdemOne.val
      invFun := fun f ↦ f.1 1
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        rcases hf with rfl | rfl <;> rfl }
  map_smul' := fun ⟨f, hf⟩ x ↦ by
    simp only [evalAction_apply, compAction_apply]
    apply Subtype.ext
    rcases hf with rfl | rfl <;> fin_cases x <;> rfl

/-- Joint non-vacuity witness for **Theorem 4.11**, **Repaired Lemma 4.12**, and
**Repaired Corollary 4.13**: `twoIdemCliffordMonoid` is a Clifford monoid with two distinct
idempotents (`twoIdemOne ≠ twoIdemZero`) that jointly satisfies `IsCliffordComponentUnderrepFamily`,
`Nonempty (CliffordComponentPartition _ _)`, and `Nonempty (Unrepresentation _)`. -/
theorem twoIdemCliffordMonoid_nonvacuity :
    IsCliffordSemigroup twoIdemCliffordMonoid ∧
      twoIdemOne ≠ twoIdemZero ∧
      IsCliffordComponentUnderrepFamily twoIdemActionIso.toEquiv ∧
      Nonempty (CliffordComponentPartition twoIdemCliffordMonoid twoIdemOne) ∧
      Nonempty (Unrepresentation twoIdemCliffordMonoid) := by
  have hne : twoIdemOne ≠ twoIdemZero := by
    intro h
    have hval : (id : Function.End (Fin 2)) 1 = twoIdemConst0 1 :=
      congrFun (congrArg (fun e : IdempotentPoset twoIdemCliffordMonoid ↦ e.val.1) h) 1
    exact absurd hval (by decide)
  have hFam : IsCliffordComponentUnderrepFamily twoIdemActionIso.toEquiv :=
    (clifford_unrepresentation_iff_component_underrepresentations
      isCliffordSemigroup_twoIdemCliffordMonoid twoIdemActionIso.toEquiv).mp
      twoIdemActionIso.map_eval
  have hUnrep : Nonempty (Unrepresentation twoIdemCliffordMonoid) :=
    ⟨actionIsoToUnrep twoIdemActionIso⟩
  have hData : Nonempty (CliffordComponentPartition twoIdemCliffordMonoid twoIdemOne) :=
    (cliffordMonoid_has_unrepresentation_iff
      isCliffordSemigroup_twoIdemCliffordMonoid twoIdemOne rfl).mp hUnrep
  exact ⟨isCliffordSemigroup_twoIdemCliffordMonoid, hne, hFam, hData, hUnrep⟩

end Papers.arxiv_2410_00146
