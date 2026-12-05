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

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Algebra.Semiheap.Defs
public import Mathlib.GroupTheory.Submonoid.Centralizer
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2410_00146.Defs

/-!
# The Heap of Unrepresentations (Section 3)

This module formalizes Section 3 ("The Heap of Unrepresentations") of *The Reverse Representation
Problem* (`arXiv:2410.00146v1`) by Peter F. Faul, Zurab Janelidze, and Gideo Joubert.

## Source correspondence
- **Proposition 3.3** (`ReverseRepresentation.tex`, L269–275):
  `IsFaithfulSemigroup.of_inverseSemigroup`.
- **Definition 3.4** (`ReverseRepresentation.tex`, L279–285):
  `IsPaperHeap`, `Heap.ofIsPaperHeap`, `Heap.isPaperHeap`, `isPaperHeap_iff_heap`.
- **Proposition 3.5** (`ReverseRepresentation.tex`, L289–291):
  `ActionIso.heapOp`, `ActionIso.instTernar`, `ActionIso.instSemiheap`, `ActionIso.instHeap`.
- **Corollary 3.6** (`ReverseRepresentation.tex`, L293–295):
  `Unrepresentation.heapOp`, `Unrepresentation.instTernar`, `Unrepresentation.instSemiheap`,
  `Unrepresentation.instHeap`, `Unrepresentation.heapOp_mul`, `actionIsoTernarEquivUnrep`.
- **Theorem 3.7 & L297–323** (`ReverseRepresentation.tex`, L297–323):
  `ActionIso.retractGroup`, `Unrepresentation.retractGroup`, `EvalActionAut`, `CentralizerUnits`,
  `evalActionAutMulEquivActionIso`, `evalActionAutMulEquivCentralizerUnits`,
  `unrepresentationGroupMulEquivCentralizerUnits`, `nonempty_unrep_mulEquiv_centralizerUnits`,
  `pseudounitMulEquivActionIso`, `actionIsoGroupMulEquivPseudounit`.
- **Proposition 3.10** (`ReverseRepresentation.tex`, L330–336):
  `unrepresentationMulEquivSubsemigroup`, `nonempty_equiv_of_nonempty_unrepresentation`,
  `cardinal_eq_of_nonempty_unrepresentation`.
- **Example 3.11 & Left-Zero Band Characterization** (`ReverseRepresentation.tex`, L339–354):
  `example311F`, `example311G`, `example311H`, `example311J`, `example311Subsemigroup`,
  `example311_mul_left_zero`, `example311_cardinal_eq`, `example311_no_unrepresentation`,
  `IsLeftZeroBand`, `constEndSubsemigroup`,
  `leftZeroBand_nonempty_unrepresentation_iff_eq_constFunctions`,
  `leftZeroBand_unrepresentation_mul`.
- **Proposition 3.12** (`ReverseRepresentation.tex`, L358–376):
  `IsSingleCyclePerm`, `cyclicTransSubsemigroup`, `singleCycleActionIso`,
  `nonempty_unrepresentation_of_singleCycle`.
-/

public section

namespace Papers.arxiv_2410_00146

universe u

variable {X : Type u}

/-! ### 1. Proposition 3.3: Inverse Semigroups Are Faithful -/

/-- **Proposition 3.3** (`ReverseRepresentation.tex`, L269–275):
Let $\mathbf{X}$ be an inverse semigroup. Then $\mathbf{X}$ is faithful. -/
theorem IsFaithfulSemigroup.of_inverseSemigroup (X : Type u) [InverseSemigroup X] :
    IsFaithfulSemigroup X := by
  rw [isFaithfulSemigroup_iff]
  intro x y h
  have h1 : star x * y * star x = star x := by
    calc star x * y * star x
      _ = star x * (y * star x) := mul_assoc (star x) y (star x)
      _ = star x * (x * star x) := by rw [← h (star x)]
      _ = star x * x * star x := (mul_assoc (star x) x (star x)).symm
      _ = star x := InverseSemigroup.star_mul_self_mul_star x
  have h2 : star y * x * star y = star y := by
    calc star y * x * star y
      _ = star y * (x * star y) := mul_assoc (star y) x (star y)
      _ = star y * (y * star y) := by rw [h (star y)]
      _ = star y * y * star y := (mul_assoc (star y) y (star y)).symm
      _ = star y := InverseSemigroup.star_mul_self_mul_star y
  have h3 : y * star x * y = y := by
    have h2' := congrArg star h2
    rw [star_mul, star_mul, star_star, ← mul_assoc] at h2'
    exact h2'
  have hinv : IsSemigroupInverse y (star x) :=
    isSemigroupInverse_iff.mpr ⟨h3, h1⟩
  have hstar : star x = star y :=
    (InverseSemigroup.isSemigroupInverse_iff_eq_star y (star x)).mp hinv
  have hxy := congrArg star hstar
  simpa only [star_star] using hxy

/-! ### 2. Definition 3.4: Paper Heap Equations and Equivalence with `Heap` -/

/-- **Definition 3.4** (`ReverseRepresentation.tex`, L279–285):
A ternary operation $t : H \to H \to H \to H$ on a type $H$ satisfies the paper's heap equations
if (1) $t(x, x, y) = y = t(y, x, x)$ and (2) $t(v, w, t(x, y, z)) = t(t(v, w, x), y, z)$. -/
structure IsPaperHeap {H : Type u} (t : H → H → H → H) : Prop where
  /-- Left biunit equation $t(x, x, y) = y$. -/
  self_left : ∀ x y : H, t x x y = y
  /-- Right biunit equation $t(y, x, x) = y$. -/
  self_right : ∀ x y : H, t y x x = y
  /-- Right para-associativity $t(v, w, t(x, y, z)) = t(t(v, w, x), y, z)$. -/
  assoc_right : ∀ v w x y z : H, t v w (t x y z) = t (t v w x) y z

/-- From the paper's two heap equations (1) and (2) in **Definition 3.4**
(`ReverseRepresentation.tex`, L279–285), left para-associativity
$t(t(a, b, c), d, e) = t(a, t(d, c, b), e)$ follows automatically, yielding a canonical `Heap`. -/
@[instance_reducible]
def Heap.ofIsPaperHeap {H : Type u} (t : H → H → H → H) (ht : IsPaperHeap t) : Heap H where
  br := t
  br_self_left := ht.self_left
  br_self_right a x := ht.self_right a x
  br_assoc_right a b c d e := (ht.assoc_right a b c d e).symm
  br_assoc_left a b c d e := by
    have h1 : t (t a (t d c b) d) c b = a := by
      rw [← ht.assoc_right a (t d c b) d c b, ht.self_right (t d c b) a]
    have h2 : t a (t d c b) d = t a b c := by
      calc t a (t d c b) d
        _ = t (t a (t d c b) d) c c := (ht.self_right c _).symm
        _ = t (t a (t d c b) d) c (t b b c) := by rw [ht.self_left b c]
        _ = t (t (t a (t d c b) d) c b) b c := ht.assoc_right _ c b b c
        _ = t a b c := by rw [h1]
    calc t (t a b c) d e
      _ = t (t a (t d c b) d) d e := by rw [h2]
      _ = t a (t d c b) (t d d e) := (ht.assoc_right a (t d c b) d d e).symm
      _ = t a (t d c b) e := by rw [ht.self_left d e]

/-- Every canonical `Heap` satisfies the paper's heap equations (**Definition 3.4**,
`ReverseRepresentation.tex`, L279–285). -/
theorem Heap.isPaperHeap (H : Type u) [Heap H] : IsPaperHeap (Ternar.br (T := H)) where
  self_left := Heap.br_self_left
  self_right a x := Heap.br_self_right a x
  assoc_right v w x y z := (Semiheap.br_assoc_right v w x y z).symm

/-- Equivalence between the paper's Definition 3.4 (`IsPaperHeap Ternar.br`) and a canonical
`Heap H` (`ReverseRepresentation.tex`, L279–285). -/
theorem isPaperHeap_iff_heap {H : Type u} [inst : Ternar H] :
    IsPaperHeap (Ternar.br (T := H)) ↔ ∃ h : Heap H, h.toTernar = inst := by
  constructor
  · intro ht
    exact ⟨Heap.ofIsPaperHeap Ternar.br ht, rfl⟩
  · rintro ⟨h, rfl⟩
    exact @Heap.isPaperHeap H h

/-! ### 3. Proposition 3.5: The Heap of Action Isomorphisms -/

/-- **Proposition 3.5** (ternary operation, `ReverseRepresentation.tex`, L289–291):
Given a transformation semigroup $\mathbf{S} \le (\mathrm{End}(X), \circ)$, the ternary operation
$t(f, g, h) = f \circ g^{-1} \circ h$ on $\mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}})$. -/
def ActionIso.heapOp {S : Subsemigroup (Function.End X)} (f g h : ActionIso S) : ActionIso S where
  toEquiv := h.toEquiv.trans (g.toEquiv.symm.trans f.toEquiv)
  map_smul' s x := by
    simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
    change f (g.toEquiv.symm (h (s.1 x))) = s * f (g.toEquiv.symm (h x))
    rw [h.map_eval, g.symm_map_mul, f.map_eval]

lemma ActionIso.heapOp_def {S : Subsemigroup (Function.End X)} (f g h : ActionIso S) :
    (ActionIso.heapOp f g h : X → S) = fun x ↦ f (g.toEquiv.symm (h x)) := by rfl

@[simp, grind =]
theorem ActionIso.heapOp_apply {S : Subsemigroup (Function.End X)} (f g h : ActionIso S) (x : X) :
    ActionIso.heapOp f g h x = f (g.toEquiv.symm (h x)) := by rfl

@[simp, grind =]
theorem ActionIso.heapOp_symm_apply {S : Subsemigroup (Function.End X)} (f g h : ActionIso S)
    (s : S) :
    (ActionIso.heapOp f g h).toEquiv.symm s = h.toEquiv.symm (g (f.toEquiv.symm s)) := by rfl

@[simp, grind =]
theorem ActionIso.heapOp_self_left {S : Subsemigroup (Function.End X)} (f g : ActionIso S) :
    ActionIso.heapOp f f g = g := by
  apply ActionIso.ext
  intro x
  exact f.apply_symm_apply (g x)

@[simp, grind =]
theorem ActionIso.heapOp_self_right {S : Subsemigroup (Function.End X)} (f g : ActionIso S) :
    ActionIso.heapOp g f f = g := by
  apply ActionIso.ext
  intro x
  exact congrArg g (f.symm_apply_apply x)

theorem ActionIso.heapOp_assoc {S : Subsemigroup (Function.End X)} (v w x y z : ActionIso S) :
    ActionIso.heapOp v w (ActionIso.heapOp x y z) =
      ActionIso.heapOp (ActionIso.heapOp v w x) y z := by
  apply ActionIso.ext
  intro a
  rfl

/-- **Proposition 3.5** (`IsPaperHeap` form, `ReverseRepresentation.tex`, L289–291):
$t(f, g, h) = f \circ g^{-1} \circ h$ satisfies the paper's heap equations on
$\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$. -/
theorem ActionIso.isPaperHeap (S : Subsemigroup (Function.End X)) :
    IsPaperHeap (ActionIso.heapOp (S := S)) where
  self_left := ActionIso.heapOp_self_left
  self_right := ActionIso.heapOp_self_right
  assoc_right := ActionIso.heapOp_assoc

instance ActionIso.instTernar (S : Subsemigroup (Function.End X)) : Ternar (ActionIso S) where
  br := ActionIso.heapOp

@[simp, grind =]
theorem ActionIso.br_eq_heapOp {S : Subsemigroup (Function.End X)} (f g h : ActionIso S) :
    Ternar.br f g h = ActionIso.heapOp f g h := by rfl

instance ActionIso.instSemiheap (S : Subsemigroup (Function.End X)) : Semiheap (ActionIso S) :=
  (Heap.ofIsPaperHeap ActionIso.heapOp (ActionIso.isPaperHeap S)).toSemiheap

/-- **Proposition 3.5** (`ReverseRepresentation.tex`, L289–291):
Let $\mathbf{S}$ be a transformation semigroup over some set $X$. Then
$(\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}), t)$ where
$t(f, g, h) = f \circ g^{-1} \circ h$ is a heap. -/
instance ActionIso.instHeap (S : Subsemigroup (Function.End X)) : Heap (ActionIso S) :=
  Heap.ofIsPaperHeap ActionIso.heapOp (ActionIso.isPaperHeap S)

/-! ### 4. Corollary 3.6: The Heap of Unrepresentations -/

/-- Multiplication in a faithful unrepresentation $U \in \mathcal{S}(\mathbf{S})$ is evaluation of
its representing action isomorphism `unrepToActionIso U`. -/
theorem unrep_mul_eq {S : Subsemigroup (Function.End X)} (U : Unrepresentation S) (x y : X) :
    @Mul.mul X U.toSemigroup.toMul x y = (unrepToActionIso U x : S).1 y := by
  rw [unrepToActionIso_apply, generalUnrepToActionSurj_apply_coe]

/-- Multiplication in `actionIsoToUnrep φ` is evaluation of $\varphi(x)$ on $y$. -/
theorem actionIsoToUnrep_mul {S : Subsemigroup (Function.End X)} (φ : ActionIso S) (x y : X) :
    @Mul.mul X (actionIsoToUnrep φ).toSemigroup.toMul x y = (φ x : S).1 y := by
  rw [unrep_mul_eq, unrepToActionIso_actionIsoToUnrep]

/-- **Corollary 3.6** (ternary operation, `ReverseRepresentation.tex`, L293–295):
The ternary heap operation on the set $\mathcal{S}(\mathbf{S})$ of faithful unrepresentations of
$\mathbf{S}$, transported across the bijection $k : \mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}}) \simeq \mathcal{S}(\mathbf{S})$. -/
noncomputable def Unrepresentation.heapOp {S : Subsemigroup (Function.End X)}
    (U₁ U₂ U₃ : Unrepresentation S) : Unrepresentation S :=
  actionIsoToUnrep
    (ActionIso.heapOp (unrepToActionIso U₁) (unrepToActionIso U₂) (unrepToActionIso U₃))

lemma Unrepresentation.heapOp_def {S : Subsemigroup (Function.End X)}
    (U₁ U₂ U₃ : Unrepresentation S) :
    Unrepresentation.heapOp U₁ U₂ U₃ =
      actionIsoToUnrep
        (ActionIso.heapOp (unrepToActionIso U₁) (unrepToActionIso U₂) (unrepToActionIso U₃)) := by
  rfl

/-- **Corollary 3.6** (explicit multiplication formula, `ReverseRepresentation.tex`, L293–295):
If $\mathbf{X}_1 = (X, \cdot^1)$, $\mathbf{X}_2 = (X, \cdot^2)$, and $\mathbf{X}_3 = (X, \cdot^3)$
are three unrepresentations of $\mathbf{S}$, then $t(\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3)$ has
multiplication given by
$x \cdot y = \varphi_{\mathbf{X}_2}^{-1}\varphi_{\mathbf{X}_3}(x) \cdot^1 y$. -/
theorem Unrepresentation.heapOp_mul {S : Subsemigroup (Function.End X)}
    (U₁ U₂ U₃ : Unrepresentation S) (x y : X) :
    @Mul.mul X (Unrepresentation.heapOp U₁ U₂ U₃).toSemigroup.toMul x y =
      @Mul.mul X U₁.toSemigroup.toMul
        ((unrepToActionIso U₂).toEquiv.symm (unrepToActionIso U₃ x)) y := by
  rw [Unrepresentation.heapOp_def, actionIsoToUnrep_mul, ActionIso.heapOp_apply, unrep_mul_eq]

@[simp, grind =]
theorem unrepToActionIso_heapOp {S : Subsemigroup (Function.End X)}
    (U₁ U₂ U₃ : Unrepresentation S) :
    unrepToActionIso (Unrepresentation.heapOp U₁ U₂ U₃) =
      ActionIso.heapOp (unrepToActionIso U₁) (unrepToActionIso U₂) (unrepToActionIso U₃) :=
  unrepToActionIso_actionIsoToUnrep _

@[simp, grind =]
theorem actionIsoToUnrep_heapOp {S : Subsemigroup (Function.End X)} (f g h : ActionIso S) :
    actionIsoToUnrep (ActionIso.heapOp f g h) =
      Unrepresentation.heapOp (actionIsoToUnrep f) (actionIsoToUnrep g) (actionIsoToUnrep h) := by
  simp [Unrepresentation.heapOp]

@[simp, grind =]
theorem Unrepresentation.heapOp_self_left {S : Subsemigroup (Function.End X)}
    (U₁ U₂ : Unrepresentation S) :
    Unrepresentation.heapOp U₁ U₁ U₂ = U₂ := by
  rw [Unrepresentation.heapOp_def, ActionIso.heapOp_self_left, actionIsoToUnrep_unrepToActionIso]

@[simp, grind =]
theorem Unrepresentation.heapOp_self_right {S : Subsemigroup (Function.End X)}
    (U₁ U₂ : Unrepresentation S) :
    Unrepresentation.heapOp U₂ U₁ U₁ = U₂ := by
  rw [Unrepresentation.heapOp_def, ActionIso.heapOp_self_right, actionIsoToUnrep_unrepToActionIso]

theorem Unrepresentation.heapOp_assoc {S : Subsemigroup (Function.End X)}
    (V W U₁ U₂ U₃ : Unrepresentation S) :
    Unrepresentation.heapOp V W (Unrepresentation.heapOp U₁ U₂ U₃) =
      Unrepresentation.heapOp (Unrepresentation.heapOp V W U₁) U₂ U₃ := by
  simp only [Unrepresentation.heapOp_def, unrepToActionIso_actionIsoToUnrep,
    ActionIso.heapOp_assoc]

theorem Unrepresentation.isPaperHeap (S : Subsemigroup (Function.End X)) :
    IsPaperHeap (Unrepresentation.heapOp (S := S)) where
  self_left := Unrepresentation.heapOp_self_left
  self_right := Unrepresentation.heapOp_self_right
  assoc_right := Unrepresentation.heapOp_assoc

noncomputable instance Unrepresentation.instTernar (S : Subsemigroup (Function.End X)) :
    Ternar (Unrepresentation S) where
  br := Unrepresentation.heapOp

@[simp, grind =]
theorem Unrepresentation.br_eq_heapOp {S : Subsemigroup (Function.End X)}
    (U₁ U₂ U₃ : Unrepresentation S) :
    Ternar.br U₁ U₂ U₃ = Unrepresentation.heapOp U₁ U₂ U₃ := by rfl

noncomputable instance Unrepresentation.instSemiheap (S : Subsemigroup (Function.End X)) :
    Semiheap (Unrepresentation S) :=
  (Heap.ofIsPaperHeap Unrepresentation.heapOp (Unrepresentation.isPaperHeap S)).toSemiheap

/-- **Corollary 3.6** (`ReverseRepresentation.tex`, L293–295):
The set $\mathcal{S}(\mathbf{S})$ of unrepresentations of $\mathbf{S}$ forms a heap under
$t(\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3)$. -/
noncomputable instance Unrepresentation.instHeap (S : Subsemigroup (Function.End X)) :
    Heap (Unrepresentation S) :=
  Heap.ofIsPaperHeap Unrepresentation.heapOp (Unrepresentation.isPaperHeap S)

/-- The bijection $k : \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}) \simeq
\mathcal{S}(\mathbf{S})$ is an isomorphism of heaps (`TernarEquiv`,
`ReverseRepresentation.tex`, L293–295). -/
noncomputable def actionIsoTernarEquivUnrep (S : Subsemigroup (Function.End X)) :
    TernarEquiv (ActionIso S) (Unrepresentation S) where
  toEquiv := actionIsoEquivUnrep S
  map_br' f g h := by
    simp [actionIsoToUnrep_heapOp]

/-! ### 5. Theorem 3.7, Definition 3.8 & Corollary 3.9: Retract Groups, Centralizer Units, and
Pseudounits -/

/-- Fixing an action isomorphism $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$
imbues $\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$ with a group structure
$f \cdot g = f \circ e^{-1} \circ g$ with identity $e$ (`ReverseRepresentation.tex`, L297). -/
@[instance_reducible]
def ActionIso.retractGroup {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    Group (ActionIso S) where
  mul f g := ActionIso.heapOp f e g
  one := e
  inv f := ActionIso.heapOp e f e
  mul_assoc f g h := (ActionIso.heapOp_assoc f e g e h).symm
  one_mul f := ActionIso.heapOp_self_left e f
  mul_one f := ActionIso.heapOp_self_right e f
  inv_mul_cancel f := by
    change ActionIso.heapOp (ActionIso.heapOp e f e) e f = e
    rw [← ActionIso.heapOp_assoc, ActionIso.heapOp_self_left, ActionIso.heapOp_self_right]

/-- Fixing a base unrepresentation $U_0 \in \mathcal{S}(\mathbf{S})$ imbues
$\mathcal{S}(\mathbf{S})$ with a group structure $U_1 \cdot U_2 = t(U_1, U_0, U_2)$ with identity
$U_0$ (**Theorem 3.7**, `ReverseRepresentation.tex`, L300–305). -/
@[instance_reducible]
noncomputable def Unrepresentation.retractGroup {S : Subsemigroup (Function.End X)}
    (U₀ : Unrepresentation S) : Group (Unrepresentation S) where
  mul U₁ U₂ := Unrepresentation.heapOp U₁ U₀ U₂
  one := U₀
  inv U := Unrepresentation.heapOp U₀ U U₀
  mul_assoc U₁ U₂ U₃ := (Unrepresentation.heapOp_assoc U₁ U₀ U₂ U₀ U₃).symm
  one_mul U := Unrepresentation.heapOp_self_left U₀ U
  mul_one U := Unrepresentation.heapOp_self_right U₀ U
  inv_mul_cancel U := by
    change Unrepresentation.heapOp (Unrepresentation.heapOp U₀ U U₀) U₀ U = U₀
    rw [← Unrepresentation.heapOp_assoc, Unrepresentation.heapOp_self_left,
      Unrepresentation.heapOp_self_right]

/-- With respect to a fixed basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}},
\circ_{\mathbf{S}})$ and $U_0 = k(e) \in \mathcal{S}(\mathbf{S})$, the bijection $k$ is a group
isomorphism (`ReverseRepresentation.tex`, L297–305). -/
noncomputable def actionIsoGroupMulEquivUnrepGroup {S : Subsemigroup (Function.End X)}
    (e : ActionIso S) :
    @MulEquiv (ActionIso S) (Unrepresentation S)
      (ActionIso.retractGroup e).toMul (Unrepresentation.retractGroup (actionIsoToUnrep e)).toMul :=
  let _ : Group (ActionIso S) := ActionIso.retractGroup e
  let _ : Group (Unrepresentation S) := Unrepresentation.retractGroup (actionIsoToUnrep e)
  { toEquiv := actionIsoEquivUnrep S
    map_mul' := fun f g ↦ by
      change actionIsoEquivUnrep S (ActionIso.heapOp f e g) =
        Unrepresentation.heapOp (actionIsoEquivUnrep S f) (actionIsoToUnrep e)
          (actionIsoEquivUnrep S g)
      simp [actionIsoToUnrep_heapOp] }

/-- The automorphism group $\mathrm{Aut}(\varepsilon_{\mathbf{S}})$ of the evaluation action
$\varepsilon_{\mathbf{S}} : \mathbf{S} \times X \to X$, consisting of bijections
$\psi : X \simeq X$ such that $\psi(f(x)) = f(\psi(x))$ for all $f \in \mathbf{S}$ and $x \in X$
(`ReverseRepresentation.tex`, L297, L305–312). -/
structure EvalActionAut (S : Subsemigroup (Function.End X)) where
  /-- Underlying permutation $\psi : X \simeq X$. -/
  toEquiv : Equiv.Perm X
  /-- Commutation with the evaluation action $\psi(f(x)) = f(\psi(x))$. -/
  map_eval' : ∀ (f : S) (x : X), toEquiv (f.1 x) = f.1 (toEquiv x)

instance (S : Subsemigroup (Function.End X)) : CoeFun (EvalActionAut S) (fun _ ↦ X → X) :=
  ⟨fun ψ ↦ ψ.toEquiv⟩

@[ext]
theorem EvalActionAut.ext {S : Subsemigroup (Function.End X)} {ψ₁ ψ₂ : EvalActionAut S}
    (h : ∀ x : X, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  rcases ψ₁ with ⟨e₁, m₁⟩
  rcases ψ₂ with ⟨e₂, m₂⟩
  congr
  exact Equiv.ext h

@[simp, grind =]
theorem EvalActionAut.map_eval {S : Subsemigroup (Function.End X)} (ψ : EvalActionAut S)
    (f : S) (x : X) : ψ (f.1 x) = f.1 (ψ x) :=
  ψ.map_eval' f x

instance EvalActionAut.instGroup (S : Subsemigroup (Function.End X)) :
    Group (EvalActionAut S) where
  mul ψ₁ ψ₂ :=
    { toEquiv := ψ₂.toEquiv.trans ψ₁.toEquiv
      map_eval' := fun f x ↦ by
        change ψ₁ (ψ₂ (f.1 x)) = f.1 (ψ₁ (ψ₂ x))
        rw [ψ₂.map_eval, ψ₁.map_eval] }
  one :=
    { toEquiv := Equiv.refl X
      map_eval' := fun _ _ ↦ rfl }
  inv ψ :=
    { toEquiv := ψ.toEquiv.symm
      map_eval' := fun f x ↦ by
        apply ψ.toEquiv.injective
        rw [ψ.toEquiv.apply_symm_apply, ψ.map_eval, ψ.toEquiv.apply_symm_apply] }
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel ψ := by
    ext x
    exact ψ.toEquiv.symm_apply_apply x

@[simp, grind =]
theorem EvalActionAut.mul_apply {S : Subsemigroup (Function.End X)}
    (ψ₁ ψ₂ : EvalActionAut S) (x : X) : (ψ₁ * ψ₂) x = ψ₁ (ψ₂ x) := by rfl

@[simp, grind =]
theorem EvalActionAut.one_apply {S : Subsemigroup (Function.End X)} (x : X) :
    (1 : EvalActionAut S) x = x := by rfl

@[simp, grind =]
theorem EvalActionAut.inv_apply {S : Subsemigroup (Function.End X)}
    (ψ : EvalActionAut S) (x : X) : ψ⁻¹ x = ψ.toEquiv.symm x := by rfl

/-- Given $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$, the group
$(\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}), \cdot_e)$ is isomorphic to
$\mathrm{Aut}(\varepsilon_{\mathbf{S}})$ via $\psi \mapsto e \circ \psi$
(`ReverseRepresentation.tex`, L297). -/
def evalActionAutMulEquivActionIso {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    @MulEquiv (EvalActionAut S) (ActionIso S) _ (ActionIso.retractGroup e).toMul :=
  let _ : Group (ActionIso S) := ActionIso.retractGroup e
  { toFun := fun ψ ↦
      { toEquiv := ψ.toEquiv.trans e.toEquiv
        map_smul' := fun s x ↦ by
          simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
          change e (ψ (s.1 x)) = s * e (ψ x)
          rw [ψ.map_eval, e.map_eval] }
    invFun := fun f ↦
      { toEquiv := f.toEquiv.trans e.toEquiv.symm
        map_eval' := fun s x ↦ by
          change e.toEquiv.symm (f (s.1 x)) = s.1 (e.toEquiv.symm (f x))
          rw [f.map_eval, e.symm_map_mul] }
    left_inv := fun ψ ↦ by
      apply EvalActionAut.ext
      intro x
      exact e.symm_apply_apply (ψ x)
    right_inv := fun f ↦ by
      apply ActionIso.ext
      intro x
      exact e.apply_symm_apply (f x)
    map_mul' := fun ψ₁ ψ₂ ↦ by
      apply ActionIso.ext
      intro x
      change e (ψ₁ (ψ₂ x)) = e (ψ₁ (e.toEquiv.symm (e (ψ₂ x))))
      rw [e.symm_apply_apply] }

/-- The group $C_{\mathrm{End}(X)}(\mathbf{S})^\times$ of invertible elements of the centralizer of
$\mathbf{S}$ in $\mathrm{End}(X)$ (**Theorem 3.7**, `ReverseRepresentation.tex`, L300–313). -/
abbrev CentralizerUnits (S : Subsemigroup (Function.End X)) : Type u :=
  (Submonoid.centralizer (S : Set (Function.End X)))ˣ

/-- An endomorphism $\psi \in \mathrm{End}(X)$ lies in the centralizer
$C_{\mathrm{End}(X)}(\mathbf{S})$ iff $\psi(f(x)) = f(\psi(x))$ for all $f \in \mathbf{S}$ and
$x \in X$ (`ReverseRepresentation.tex`, L308–313). -/
theorem mem_centralizer_iff {S : Subsemigroup (Function.End X)} {ψ : Function.End X} :
    ψ ∈ Submonoid.centralizer (S : Set (Function.End X)) ↔
      ∀ (f : S) (x : X), ψ (f.1 x) = f.1 (ψ x) := by
  rw [Submonoid.mem_centralizer_iff]
  constructor
  · intro h f x
    exact (congrFun (h f.1 f.2) x).symm
  · intro h f hf
    funext x
    exact (h ⟨f, hf⟩ x).symm

/-- **Theorem 3.7** (key diagram identification, `ReverseRepresentation.tex`, L308–313):
$\mathrm{Aut}(\varepsilon_{\mathbf{S}})$ is canonically isomorphic as a group to the invertible
elements $C_{\mathrm{End}(X)}(\mathbf{S})^\times$ of the centralizer of $\mathbf{S}$ in
$\mathrm{End}(X)$. -/
def evalActionAutMulEquivCentralizerUnits (S : Subsemigroup (Function.End X)) :
    EvalActionAut S ≃* CentralizerUnits S where
  toFun ψ :=
    { val := ⟨(ψ.toEquiv : X → X), mem_centralizer_iff.mpr ψ.map_eval⟩
      inv := ⟨((ψ⁻¹).toEquiv : X → X), mem_centralizer_iff.mpr (ψ⁻¹).map_eval⟩
      val_inv := by
        apply Subtype.ext
        funext x
        exact ψ.toEquiv.apply_symm_apply x
      inv_val := by
        apply Subtype.ext
        funext x
        exact ψ.toEquiv.symm_apply_apply x }
  invFun u :=
    { toEquiv :=
        { toFun := u.val.1
          invFun := u.inv.1
          left_inv := fun x ↦ congrFun (congrArg Subtype.val u.inv_val) x
          right_inv := fun x ↦ congrFun (congrArg Subtype.val u.val_inv) x }
      map_eval' := mem_centralizer_iff.mp u.val.2 }
  left_inv ψ := by
    ext x
    rfl
  right_inv u := by
    apply Units.ext
    apply Subtype.ext
    rfl
  map_mul' ψ₁ ψ₂ := by
    apply Units.ext
    apply Subtype.ext
    rfl

/-- **Theorem 3.7** (basepoint-explicit group isomorphism, `ReverseRepresentation.tex`, L300–313):
Given a base unrepresentation $U_0 \in \mathcal{S}(\mathbf{S})$, the retract group
$(\mathcal{S}(\mathbf{S}), \cdot_{U_0})$ of unrepresentations of $\mathbf{S}$ is isomorphic to the
group $C_{\mathrm{End}(X)}(\mathbf{S})^\times$ of invertible elements of the centralizer of
$\mathbf{S}$ in $\mathrm{End}(X)$. -/
noncomputable def unrepresentationGroupMulEquivCentralizerUnits
    {S : Subsemigroup (Function.End X)} (U₀ : Unrepresentation S) :
    @MulEquiv (Unrepresentation S) (CentralizerUnits S)
      (Unrepresentation.retractGroup U₀).toMul _ :=
  let e := unrepToActionIso U₀
  let _ : Group (ActionIso S) := ActionIso.retractGroup e
  let _ : Group (Unrepresentation S) := Unrepresentation.retractGroup U₀
  have e₁ : Unrepresentation S ≃* ActionIso S :=
    { toEquiv := (actionIsoEquivUnrep S).symm
      map_mul' := fun U₁ U₂ ↦ by
        change (actionIsoEquivUnrep S).symm (Unrepresentation.heapOp U₁ U₀ U₂) =
          ActionIso.heapOp ((actionIsoEquivUnrep S).symm U₁) e ((actionIsoEquivUnrep S).symm U₂)
        simp [e, unrepToActionIso_heapOp] }
  e₁.trans ((evalActionAutMulEquivActionIso e).symm.trans
    (evalActionAutMulEquivCentralizerUnits S))

/-- **Theorem 3.7** (existential statement, `ReverseRepresentation.tex`, L300–302):
Let $\mathbf{S}$ be a transformation semigroup over the set $X$. When the set
$\mathcal{S}(\mathbf{S})$ of unrepresentations is nonempty, there is a group structure on
$\mathcal{S}(\mathbf{S})$ isomorphic to the group $C_{\mathrm{End}(X)}(\mathbf{S})^\times$ of
invertible elements of the centralizer of $\mathbf{S}$ in $\mathrm{End}(X)$. -/
theorem nonempty_unrep_mulEquiv_centralizerUnits {S : Subsemigroup (Function.End X)}
    (hS : Nonempty (Unrepresentation S)) :
    ∃ (inst : Group (Unrepresentation S)),
      Nonempty (@MulEquiv (Unrepresentation S) (CentralizerUnits S) inst.toMul _) := by
  rcases hS with ⟨U₀⟩
  exact ⟨Unrepresentation.retractGroup U₀, ⟨unrepresentationGroupMulEquivCentralizerUnits U₀⟩⟩

/-- Given a basepoint $e \in \mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}})$, the
pseudounit group $P(\mathbf{S})$ (**Definition 3.8** & **Corollary 3.9**) is isomorphic to the
retract group $(\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}), \cdot_e)$ via
$\alpha \mapsto \alpha \circ e$ (`ReverseRepresentation.tex`, L315–323). -/
def pseudounitMulEquivActionIso {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    @MulEquiv (Pseudounit S) (ActionIso S) _ (ActionIso.retractGroup e).toMul :=
  let _ : Group (ActionIso S) := ActionIso.retractGroup e
  { toFun := fun α ↦
      { toEquiv := e.toEquiv.trans α.toEquiv
        map_smul' := fun s x ↦ by
          simp only [evalAction_apply, compAction_apply, Equiv.trans_apply]
          change α (e (s.1 x)) = s * α (e x)
          rw [e.map_eval, α.map_mul] }
    invFun := fun f ↦
      { toEquiv := e.toEquiv.symm.trans f.toEquiv
        map_mul_right' := fun s t ↦ by
          change f (e.toEquiv.symm (s * t)) = s * f (e.toEquiv.symm t)
          rw [e.symm_map_mul, f.map_eval] }
    left_inv := fun α ↦ by
      apply Pseudounit.ext
      intro s
      exact congrArg α (e.apply_symm_apply s)
    right_inv := fun f ↦ by
      apply ActionIso.ext
      intro x
      exact congrArg f (e.symm_apply_apply x)
    map_mul' := fun α β ↦ by
      apply ActionIso.ext
      intro x
      change α (β (e x)) = α (e (e.toEquiv.symm (β (e x))))
      rw [e.apply_symm_apply] }

/-- Inverse form of `pseudounitMulEquivActionIso`:
$(\mathrm{Iso}(\varepsilon_{\mathbf{S}}, \circ_{\mathbf{S}}), \cdot_e) \simeq^* P(\mathbf{S})$
(`ReverseRepresentation.tex`, L315–323). -/
def actionIsoGroupMulEquivPseudounit {S : Subsemigroup (Function.End X)} (e : ActionIso S) :
    @MulEquiv (ActionIso S) (Pseudounit S) (ActionIso.retractGroup e).toMul _ :=
  let _ : Group (ActionIso S) := ActionIso.retractGroup e
  (pseudounitMulEquivActionIso e).symm

/-! ### 6. Proposition 3.10: Cardinality Necessary Condition -/

/-- Every faithful unrepresentation $U \in \mathcal{S}(\mathbf{S})$ equips $X$ with a semigroup
multiplication making $(X, \cdot)$ isomorphic to $\mathbf{S}$ (`ReverseRepresentation.tex`,
L261, L335). -/
noncomputable def unrepresentationMulEquivSubsemigroup {S : Subsemigroup (Function.End X)}
    (U : Unrepresentation S) :
    @MulEquiv X S U.toSemigroup.toMul _ :=
  let _ : Semigroup X := U.toSemigroup
  { toEquiv := (unrepToActionIso U).toEquiv
    map_mul' := fun x y ↦ by
      have hxy : @Mul.mul X U.toSemigroup.toMul x y = (unrepToActionIso U x : S).1 y :=
        unrep_mul_eq U x y
      change unrepToActionIso U (@Mul.mul X U.toSemigroup.toMul x y) =
        unrepToActionIso U x * unrepToActionIso U y
      rw [hxy, (unrepToActionIso U).map_eval] }

/-- **Proposition 3.10** (equivalence form, `ReverseRepresentation.tex`, L330–336):
If $\mathbf{S}$ has an unrepresentation, then $X$ and $\mathbf{S}$ are in bijection. -/
theorem nonempty_equiv_of_nonempty_unrepresentation {S : Subsemigroup (Function.End X)}
    (hS : Nonempty (Unrepresentation S)) : Nonempty (X ≃ S) := by
  rcases hS with ⟨U⟩
  exact ⟨(unrepToActionIso U).toEquiv⟩

/-- **Proposition 3.10** (`ReverseRepresentation.tex`, L330–336):
A transformation semigroup $\mathbf{S}$ over some set $X$ has an unrepresentation only if
$|\mathbf{S}| = |X|$. -/
theorem cardinal_eq_of_nonempty_unrepresentation {S : Subsemigroup (Function.End X)}
    (hS : Nonempty (Unrepresentation S)) :
    Cardinal.mk S = Cardinal.mk X := by
  rcases nonempty_equiv_of_nonempty_unrepresentation hS with ⟨e⟩
  exact Cardinal.mk_congr e.symm

/-! ### 7. Example 3.11 and Left-Zero Band Characterization -/

/-- Function $f : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ from **Example 3.11**
(`ReverseRepresentation.tex`, L343): $f(1, 2) = 1$ and $f(3, 4) = 3$ (represented on `Fin 4` as
$0, 1 \mapsto 0$ and $2, 3 \mapsto 2$). -/
def example311F : Function.End (Fin 4)
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2

/-- Function $g : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ from **Example 3.11**
(`ReverseRepresentation.tex`, L344): $g(1, 2) = 2$ and $g(3, 4) = 3$ ($0, 1 \mapsto 1$ and
$2, 3 \mapsto 2$). -/
def example311G : Function.End (Fin 4)
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2

/-- Function $h : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ from **Example 3.11**
(`ReverseRepresentation.tex`, L345): $h(1, 2) = 1$ and $h(3, 4) = 4$ ($0, 1 \mapsto 0$ and
$2, 3 \mapsto 3$). -/
def example311H : Function.End (Fin 4)
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 3

/-- Function $j : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ from **Example 3.11**
(`ReverseRepresentation.tex`, L346): $j(1, 2) = 2$ and $j(3, 4) = 4$ ($0, 1 \mapsto 1$ and
$2, 3 \mapsto 3$). -/
def example311J : Function.End (Fin 4)
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 3

private theorem end_fin4_eq {a b : Function.End (Fin 4)}
    (h : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3) :
    a = b := by
  funext x
  match x with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2

/-- The 4-element left-zero band $\mathbf{S} = \{f, g, h, j\} \le \mathrm{End}(\mathrm{Fin}\ 4)$ of
**Example 3.11** (`ReverseRepresentation.tex`, L340–349). -/
def example311Subsemigroup : Subsemigroup (Function.End (Fin 4)) where
  carrier := {example311F, example311G, example311H, example311J}
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      first
      | exact Or.inl (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inl (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inl (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩)))

@[simp, grind =]
theorem mem_example311Subsemigroup_iff {m : Function.End (Fin 4)} :
    m ∈ example311Subsemigroup ↔
      m = example311F ∨ m = example311G ∨ m = example311H ∨ m = example311J := by
  rfl

/-- **Example 3.11** (left-zero band property, `ReverseRepresentation.tex`, L349):
For all $m, n \in \mathbf{S}$, $m \circ n = m$. -/
theorem example311_mul_left_zero (m n : example311Subsemigroup) : m * n = m := by
  rcases m with ⟨m, rfl | rfl | rfl | rfl⟩ <;>
    rcases n with ⟨n, rfl | rfl | rfl | rfl⟩ <;>
    exact Subtype.ext (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩)

/-- The 4 functions $f, g, h, j$ of **Example 3.11** give an explicit equivalence
$\mathrm{Fin}\ 4 \simeq \mathbf{S}$, showing $|\mathbf{S}| = |\mathrm{Fin}\ 4| = 4$
(`ReverseRepresentation.tex`, L349). -/
def example311EquivFin4 : Fin 4 ≃ example311Subsemigroup where
  toFun
    | 0 => ⟨example311F, Or.inl rfl⟩
    | 1 => ⟨example311G, Or.inr (Or.inl rfl)⟩
    | 2 => ⟨example311H, Or.inr (Or.inr (Or.inl rfl))⟩
    | 3 => ⟨example311J, Or.inr (Or.inr (Or.inr rfl))⟩
  invFun m :=
    if m.1 0 = 0 then
      if m.1 2 = 2 then 0 else 2
    else
      if m.1 2 = 2 then 1 else 3
  left_inv
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  right_inv := by
    rintro ⟨m, rfl | rfl | rfl | rfl⟩ <;>
      exact Subtype.ext (end_fin4_eq ⟨rfl, rfl, rfl, rfl⟩)

/-- **Example 3.11** (cardinality equality, `ReverseRepresentation.tex`, L349):
$|\mathbf{S}| = |\mathrm{Fin}\ 4|$. -/
theorem example311_cardinal_eq :
    Cardinal.mk example311Subsemigroup = Cardinal.mk (Fin 4) :=
  Cardinal.mk_congr example311EquivFin4.symm

/-- **Example 3.11** (`ReverseRepresentation.tex`, L349–352):
There is no $\mathbf{S}$-action homomorphism $\varphi : \mathrm{Fin}\ 4 \to \mathbf{S}$ (and hence
no unrepresentation of $\mathbf{S}$), because $\varphi(0) = \varphi(f(0)) = f \circ \varphi(0) = f$
and simultaneously $\varphi(0) = \varphi(h(0)) = h \circ \varphi(0) = h$, contradicting
$f \neq h$. -/
theorem example311_isEmpty_actionHom : IsEmpty (ActionHom example311Subsemigroup) := by
  refine ⟨fun φ ↦ ?_⟩
  let fElem : example311Subsemigroup := ⟨example311F, Or.inl rfl⟩
  let hElem : example311Subsemigroup := ⟨example311H, Or.inr (Or.inr (Or.inl rfl))⟩
  have hf0 : fElem.1 0 = 0 := rfl
  have hh0 : hElem.1 0 = 0 := rfl
  have hφf : φ 0 = fElem := by
    calc φ 0
      _ = φ (fElem.1 0) := by rw [hf0]
      _ = fElem * φ 0 := φ.map_eval fElem 0
      _ = fElem := example311_mul_left_zero fElem (φ 0)
  have hφh : φ 0 = hElem := by
    calc φ 0
      _ = φ (hElem.1 0) := by rw [hh0]
      _ = hElem * φ 0 := φ.map_eval hElem 0
      _ = hElem := example311_mul_left_zero hElem (φ 0)
  have hfh : fElem = hElem := hφf.symm.trans hφh
  have hne : fElem.1 2 ≠ hElem.1 2 := by decide
  exact hne (congrFun (congrArg Subtype.val hfh) 2)

/-- **Example 3.11** (no unrepresentations, `ReverseRepresentation.tex`, L349–352):
The 4-element left-zero band $\mathbf{S} \le \mathrm{End}(\mathrm{Fin}\ 4)$ has no
unrepresentations despite satisfying $|\mathbf{S}| = |\mathrm{Fin}\ 4| = 4$. -/
theorem example311_no_unrepresentation :
    IsEmpty (Unrepresentation example311Subsemigroup) :=
  ⟨fun U ↦ example311_isEmpty_actionHom.false (unrepToActionIso U).toActionSurj.toActionHom⟩

/-- A transformation semigroup $\mathbf{S} \le (\mathrm{End}(X), \circ)$ is a *left-zero band* if
$m \circ n = m$ for all $m, n \in \mathbf{S}$ (`ReverseRepresentation.tex`, L349, L354). -/
def IsLeftZeroBand (S : Subsemigroup (Function.End X)) : Prop :=
  ∀ m n : S, m * n = m

lemma isLeftZeroBand_def (S : Subsemigroup (Function.End X)) :
    IsLeftZeroBand S = ∀ m n : S, m * n = m := by rfl

@[simp, grind =]
theorem isLeftZeroBand_iff (S : Subsemigroup (Function.End X)) :
    IsLeftZeroBand S ↔ ∀ m n : S, m * n = m := Iff.rfl

/-- The transformation subsemigroup of $(\mathrm{End}(X), \circ)$ consisting of all constant
functions on $X$ (`ReverseRepresentation.tex`, L354). -/
def constEndSubsemigroup (X : Type u) : Subsemigroup (Function.End X) where
  carrier := {f : Function.End X | ∃ c : X, f = Function.const X c}
  mul_mem' := by
    rintro f g ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁, rfl⟩

@[simp, grind =]
theorem mem_constEndSubsemigroup_iff {f : Function.End X} :
    f ∈ constEndSubsemigroup X ↔ ∃ c : X, f = Function.const X c := Iff.rfl

theorem constEndSubsemigroup_isLeftZeroBand (X : Type u) :
    IsLeftZeroBand (constEndSubsemigroup X) := by
  rintro ⟨f, c₁, rfl⟩ ⟨g, c₂, rfl⟩
  rfl

/-- The left-zero band semigroup structure $x \cdot y = x$ on $X$ (`ReverseRepresentation.tex`,
L354). -/
@[instance_reducible]
def leftZeroSemigroup (X : Type u) : Semigroup X where
  mul x _ := x
  mul_assoc _ _ _ := rfl

/-- The left-zero band on $X$ is an unrepresentation of `constEndSubsemigroup X`
(`ReverseRepresentation.tex`, L354). -/
def constEndUnrepresentation (X : Type u) : Unrepresentation (constEndSubsemigroup X) where
  toSemigroup := leftZeroSemigroup X
  representation_eq := by
    ext f
    rw [@mem_representationSubsemigroup_iff X (leftZeroSemigroup X), mem_constEndSubsemigroup_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      funext y
      exact @representingMap_apply X (leftZeroSemigroup X) c y
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      funext y
      exact @representingMap_apply X (leftZeroSemigroup X) c y
  faithful := by
    rw [@isFaithfulSemigroup_iff X (leftZeroSemigroup X)]
    intro x y h
    exact h x

/-- **Left-Zero Band Characterization** (`ReverseRepresentation.tex`, L354):
A left-zero band $\mathbf{S}$ of transformations of $X$ has an unrepresentation if and only if
$\mathbf{S}$ is the subsemigroup `constEndSubsemigroup X` consisting of all constant functions on
$X$. -/
theorem leftZeroBand_nonempty_unrepresentation_iff_eq_constFunctions
    {S : Subsemigroup (Function.End X)} (hS : IsLeftZeroBand S) :
    Nonempty (Unrepresentation S) ↔ S = constEndSubsemigroup X := by
  constructor
  · rintro ⟨U⟩
    let φ := unrepToActionIso U
    have hconst : ∀ x y : X, (φ x).1 y = x := by
      intro x y
      apply φ.toEquiv.injective
      rw [φ.map_eval, hS]
    ext f
    rw [mem_constEndSubsemigroup_iff]
    constructor
    · intro hf
      refine ⟨φ.toEquiv.symm ⟨f, hf⟩, ?_⟩
      funext y
      have h1 := hconst (φ.toEquiv.symm ⟨f, hf⟩) y
      rw [φ.apply_symm_apply] at h1
      exact h1
    · rintro ⟨c, rfl⟩
      have hc : Function.const X c = (φ c).1 := by
        funext y
        exact (hconst c y).symm
      rw [hc]
      exact (φ c).2
  · rintro rfl
    exact ⟨constEndUnrepresentation X⟩

/-- **Left-Zero Band Unrepresentation Structure** (`ReverseRepresentation.tex`, L354):
When a left-zero band $\mathbf{S} \le \mathrm{End}(X)$ has an unrepresentation $U$, the
multiplication of $U$ is necessarily the left-zero band $x \cdot y = x$ on $X$. -/
theorem leftZeroBand_unrepresentation_mul {S : Subsemigroup (Function.End X)}
    (hS : IsLeftZeroBand S) (U : Unrepresentation S) (x y : X) :
    @Mul.mul X U.toSemigroup.toMul x y = x := by
  let φ := unrepToActionIso U
  apply φ.toEquiv.injective
  rw [unrep_mul_eq, φ.map_eval, hS]

/-! ### 8. Proposition 3.12: Single-Cycle Cyclic Transformation Groups -/

/-- The endomorphism $p^n \in \mathrm{End}(X)$ induced by a permutation $p \in \mathrm{Perm}(X)$
and $n \in \mathbb{Z}$. -/
def permZPowEnd (p : Equiv.Perm X) (n : ℤ) : Function.End X :=
  ⇑(p ^ n)

lemma permZPowEnd_def (p : Equiv.Perm X) (n : ℤ) :
    permZPowEnd p n = ⇑(p ^ n) := by rfl

@[simp, grind =]
theorem permZPowEnd_apply (p : Equiv.Perm X) (n : ℤ) (x : X) :
    permZPowEnd p n x = (p ^ n) x := by rfl

theorem permZPowEnd_add (p : Equiv.Perm X) (m n : ℤ) :
    permZPowEnd p (m + n) = permZPowEnd p m * permZPowEnd p n := by
  funext x
  simp [permZPowEnd, zpow_add]
  rfl

/-- The cyclic transformation group $\mathbf{S} = \{p^n : n \in \mathbb{Z}\} \le (\mathrm{End}(X),
\circ)$ generated by a permutation $p \in \mathrm{Perm}(X)$
(**Proposition 3.12**, `ReverseRepresentation.tex`, L358–360). -/
def cyclicTransSubsemigroup (p : Equiv.Perm X) : Subsemigroup (Function.End X) where
  carrier := Set.range (permZPowEnd p)
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, permZPowEnd_add p m n⟩

@[simp, grind =]
theorem mem_cyclicTransSubsemigroup_iff {p : Equiv.Perm X} {f : Function.End X} :
    f ∈ cyclicTransSubsemigroup p ↔ ∃ n : ℤ, permZPowEnd p n = f := Iff.rfl

/-- Element $p^n \in \mathbf{S}$ of `cyclicTransSubsemigroup p`. -/
def cyclicTransElem (p : Equiv.Perm X) (n : ℤ) : cyclicTransSubsemigroup p :=
  ⟨permZPowEnd p n, ⟨n, rfl⟩⟩

@[simp, grind =]
theorem cyclicTransElem_coe_apply (p : Equiv.Perm X) (n : ℤ) (x : X) :
    (cyclicTransElem p n).1 x = (p ^ n) x := by rfl

/-- A permutation $p \in \mathrm{Perm}(X)$ comprises a single cycle on $X$ if $X$ is nonempty and
$\langle p \rangle$ acts transitively on $X$ (`ReverseRepresentation.tex`, L358–363). -/
def IsSingleCyclePerm (p : Equiv.Perm X) : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y

lemma isSingleCyclePerm_def (p : Equiv.Perm X) :
    IsSingleCyclePerm p = (Nonempty X ∧ ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y) := by rfl

@[simp, grind =]
theorem isSingleCyclePerm_iff (p : Equiv.Perm X) :
    IsSingleCyclePerm p ↔ Nonempty X ∧ ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y := Iff.rfl

private theorem cyclicTransSubsemigroup_eval_bijective {p : Equiv.Perm X}
    (htrans : ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y) (z : X) :
    Function.Bijective (fun f : cyclicTransSubsemigroup p ↦ f.1 z) := by
  constructor
  · rintro ⟨f, m, rfl⟩ ⟨g, n, rfl⟩ (h : (p ^ m) z = (p ^ n) z)
    apply Subtype.ext
    funext x
    rcases htrans z x with ⟨k, rfl⟩
    simp only [permZPowEnd_apply]
    have hcomm : ∀ a b : ℤ, (p ^ a) ((p ^ b) z) = (p ^ b) ((p ^ a) z) := by
      intro a b
      change ((p ^ a) * (p ^ b)) z = ((p ^ b) * (p ^ a)) z
      rw [← zpow_add, ← zpow_add, add_comm]
    rw [hcomm m k, h, ← hcomm n k]
  · intro x
    rcases htrans z x with ⟨k, hk⟩
    exact ⟨cyclicTransElem p k, hk⟩

/-- Given a single-cycle permutation $p \in \mathrm{Perm}(X)$ and a distinguished basepoint
$z \in X$, the action isomorphism $\varphi : X \to \mathbf{S}$ sending $p^k(z) \mapsto p^k$
constructed in the proof of **Proposition 3.12** (`ReverseRepresentation.tex`, L362–376). -/
noncomputable def singleCycleActionIso {p : Equiv.Perm X}
    (htrans : ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y) (z : X) :
    ActionIso (cyclicTransSubsemigroup p) :=
  let evalEquiv := Equiv.ofBijective (fun f : cyclicTransSubsemigroup p ↦ f.1 z)
    (cyclicTransSubsemigroup_eval_bijective htrans z)
  { toEquiv := evalEquiv.symm
    map_smul' := fun s x ↦ by
      simp only [evalAction_apply, compAction_apply]
      apply evalEquiv.injective
      have h1 : evalEquiv (evalEquiv.symm (s.1 x)) = s.1 x :=
        evalEquiv.apply_symm_apply (s.1 x)
      have h2 : evalEquiv (s * evalEquiv.symm x) = s.1 (evalEquiv (evalEquiv.symm x)) := rfl
      rw [h1, h2, evalEquiv.apply_symm_apply] }

/-- Explicit formula $\varphi(p^k(z)) = p^k$ for `singleCycleActionIso`
(`ReverseRepresentation.tex`, L363). -/
@[simp, grind =]
theorem singleCycleActionIso_apply_zpow {p : Equiv.Perm X}
    (htrans : ∀ x y : X, ∃ n : ℤ, (p ^ n) x = y) (z : X) (k : ℤ) :
    singleCycleActionIso htrans z ((p ^ k) z) = cyclicTransElem p k := by
  let evalEquiv := Equiv.ofBijective (fun f : cyclicTransSubsemigroup p ↦ f.1 z)
    (cyclicTransSubsemigroup_eval_bijective htrans z)
  exact evalEquiv.injective (evalEquiv.apply_symm_apply ((p ^ k) z))

/-- **Proposition 3.12** (`ReverseRepresentation.tex`, L358–376):
Let $\mathbf{S} = \{p^n : n \in \mathbb{Z}\}$ be a cyclic transformation group over the set $X$,
such that the permutation $p$ comprises a single cycle. Then $\mathbf{S}$ has an
unrepresentation. -/
theorem nonempty_unrepresentation_of_singleCycle {p : Equiv.Perm X}
    (hp : IsSingleCyclePerm p) :
    Nonempty (Unrepresentation (cyclicTransSubsemigroup p)) := by
  rcases hp with ⟨⟨z⟩, htrans⟩
  exact ⟨actionIsoToUnrep (singleCycleActionIso htrans z)⟩

end Papers.arxiv_2410_00146
