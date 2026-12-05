module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Simplicial Distributions and Bundle Scenarios

Foundational definitions and basic characterizations for simplicial scenarios, the distribution
monad on simplicial sets, deterministic distributions, outcome spaces $\Delta_U$ and
$\Delta_{\mathbb{Z}_m}$, indexed disjoint unions of simplicial sets, and bundle scenarios from
Section 2.1 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.ConvexEquiv`: bundled affine equivalence (isomorphism in
  $\mathbf{Conv}$) between `Convexity.ConvexSpace ℝ` types.
- `Papers.arxiv_2412_10963.IsDegenerateSimplex`,
  `Papers.arxiv_2412_10963.IsNonDegenerateSimplex`,
  `Papers.arxiv_2412_10963.IsGeneratingSimplex`: simplex classification in `SSet`.
- `Papers.arxiv_2412_10963.distFunctor`, `Papers.arxiv_2412_10963.distUnit`,
  `Papers.arxiv_2412_10963.distMul`: the distribution monad $D$ on `SSet.{0}` together with its
  unit and associativity laws.
- `Papers.arxiv_2412_10963.sDist`, `Papers.arxiv_2412_10963.detDist`,
  `Papers.arxiv_2412_10963.deltaSSet`, `Papers.arxiv_2412_10963.deltaZMod`,
  `Papers.arxiv_2412_10963.sigmaSSet`, `Papers.arxiv_2412_10963.pushforwardOut`: simplicial
  distributions, deterministic distributions, outcome spaces $\Delta_U$ and
  $\Delta_{\mathbb{Z}_m}$, indexed disjoint unions, and outcome push-forward.
- `Papers.arxiv_2412_10963.IsBundleScenario`, `Papers.arxiv_2412_10963.projBundle`,
  `Papers.arxiv_2412_10963.sDistBundle`, `Papers.arxiv_2412_10963.mem_sDistBundle_iff`,
  `Papers.arxiv_2412_10963.pushforwardBundle`, `Papers.arxiv_2412_10963.sSect`,
  `Papers.arxiv_2412_10963.pushforwardSect`, `Papers.arxiv_2412_10963.detBundleDist`: bundle
  scenarios, projection bundles, fiberwise support characterization, bundle push-forward, and
  simplicial sections.
- `Papers.arxiv_2412_10963.BellTerm`, `Papers.arxiv_2412_10963.BellInequality`: formal linear
  Bell inequality expressions and evaluation.

## Source correspondence

- Section 2.1 and
  Section 2.2 of `main.tex`
  (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2412_10963

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-! ### 1. Isomorphisms of Real Convex Spaces -/

/-- An isomorphism in the category $\mathbf{Conv}$ of real convex spaces
(`Convexity.ConvexSpace ℝ`), bundled as an equivalence whose forward map (and hence also inverse
map) preserves formal convex combinations. -/
@[ext]
structure ConvexEquiv (A : Type u) (B : Type v)
    [Convexity.ConvexSpace ℝ A] [Convexity.ConvexSpace ℝ B] extends A ≃ B where
  /-- Preservation of formal convex combinations by the forward map. -/
  isAffineMap_toFun : Convexity.IsAffineMap ℝ toFun

namespace ConvexEquiv

/-- The identity `ConvexEquiv` on a real convex space. -/
def refl (A : Type u) [Convexity.ConvexSpace ℝ A] : ConvexEquiv A A where
  toEquiv := Equiv.refl A
  isAffineMap_toFun := Convexity.IsAffineMap.id

section Basic

variable {A : Type u} {B : Type v} {C : Type*}
  [Convexity.ConvexSpace ℝ A] [Convexity.ConvexSpace ℝ B] [Convexity.ConvexSpace ℝ C]

/-- `EquivLike` instance for convex equivalences `ConvexEquiv A B`. -/
instance instEquivLike : EquivLike (ConvexEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁ with | mk eq₁ h₁ =>
    cases e₂ with | mk eq₂ h₂ =>
    congr
    exact DFunLike.coe_injective h

/-- Underlying `Convexity.ConvexSpace.AffineMap` of a `ConvexEquiv`. -/
def toAffineMap (e : ConvexEquiv A B) : Convexity.ConvexSpace.AffineMap ℝ A B where
  toFun := e
  isAffineMap_toFun := e.isAffineMap_toFun

@[simp, grind =]
theorem coe_toAffineMap (e : ConvexEquiv A B) : ⇑e.toAffineMap = ⇑e := by rfl

@[simp, grind =]
theorem toAffineMap_apply (e : ConvexEquiv A B) (a : A) : e.toAffineMap a = e a := by rfl

@[simp]
theorem apply_symm_apply (e : ConvexEquiv A B) (a : A) : e.toEquiv.symm (e a) = a :=
  e.left_inv a

@[simp]
theorem map_sConvexComb (e : ConvexEquiv A B) (w : Convexity.StdSimplex ℝ A) :
    e (Convexity.ConvexSpace.sConvexComb w) = Convexity.ConvexSpace.sConvexComb (w.map e) :=
  e.isAffineMap_toFun.map_sConvexComb w

@[simp]
theorem map_iConvexComb {ι : Type*} (e : ConvexEquiv A B) (w : Convexity.StdSimplex ℝ ι)
    (f : ι → A) :
    e (Convexity.iConvexComb w f) = Convexity.iConvexComb w (fun i ↦ e (f i)) :=
  e.isAffineMap_toFun.map_iConvexComb w f

@[simp]
theorem map_convexCombPair (e : ConvexEquiv A B) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (x y : A) :
    e (Convexity.convexCombPair s t hs ht hst x y) =
      Convexity.convexCombPair s t hs ht hst (e x) (e y) := by
  rw [Convexity.convexCombPair_def, Convexity.convexCombPair_def, e.map_iConvexComb]
  refine Convexity.iConvexComb_congr fun i _ ↦ ?_
  fin_cases i <;> rfl

@[simp]
theorem refl_apply (a : A) : ConvexEquiv.refl A a = a := by rfl

/-- Inverse of a `ConvexEquiv`; the inverse of a bijective affine map of convex spaces is
automatically affine. -/
def symm (e : ConvexEquiv A B) : ConvexEquiv B A where
  toEquiv := e.toEquiv.symm
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply e.toEquiv.injective
        change e.toFun (e.invFun (Convexity.ConvexSpace.sConvexComb w)) =
          e (Convexity.ConvexSpace.sConvexComb (w.map e.invFun))
        rw [e.right_inv, e.map_sConvexComb, Convexity.StdSimplex.map_map]
        have hinv : (fun x ↦ e (e.invFun x)) = id := funext e.right_inv
        rw [hinv, Convexity.StdSimplex.map_id] }

@[simp]
theorem symm_apply_apply (e : ConvexEquiv A B) (a : A) : e.symm (e a) = a :=
  e.left_inv a

@[simp]
theorem apply_symm_apply' (e : ConvexEquiv A B) (b : B) : e (e.symm b) = b :=
  e.right_inv b

@[simp]
theorem symm_symm (e : ConvexEquiv A B) : e.symm.symm = e := by rfl

/-- Composition of two `ConvexEquiv`s. -/
def trans (e₁ : ConvexEquiv A B) (e₂ : ConvexEquiv B C) : ConvexEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  isAffineMap_toFun := e₂.isAffineMap_toFun.comp e₁.isAffineMap_toFun

@[simp]
theorem trans_apply (e₁ : ConvexEquiv A B) (e₂ : ConvexEquiv B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := by rfl

end Basic

end ConvexEquiv

/-! ### 2. Simplicial Simplex Classification -/

/-- An $n$-simplex $x \in X_n$ of a simplicial set $X$ is degenerate if it lies in
`X.degenerate n` (equivalently, in the image of a degeneracy map $s_i^X$). -/
def IsDegenerateSimplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) : Prop :=
  x ∈ X.degenerate n

theorem isDegenerateSimplex_def (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsDegenerateSimplex X x = (x ∈ X.degenerate n) := by rfl

@[simp, grind =]
theorem isDegenerateSimplex_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsDegenerateSimplex X x ↔ x ∈ X.degenerate n := by rfl

theorem not_isDegenerateSimplex_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    ¬ IsDegenerateSimplex X x := by
  simp

/-- An $(n + 1)$-simplex is degenerate if and only if it lies in the image of some degeneracy
map $s_i^X \colon X_n \to X_{n+1}$. -/
theorem isDegenerateSimplex_succ_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n + 1⦌) :
    IsDegenerateSimplex X x ↔ ∃ (i : Fin (n + 1)) (y : X _⦋n⦌), X.σ i y = x := by
  simp [IsDegenerateSimplex, SSet.degenerate_eq_iUnion_range_σ]

/-- An $n$-simplex $x \in X_n$ of a simplicial set $X$ is non-degenerate if it is not
degenerate. -/
def IsNonDegenerateSimplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) : Prop :=
  ¬ IsDegenerateSimplex X x

theorem isNonDegenerateSimplex_def (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsNonDegenerateSimplex X x = ¬ IsDegenerateSimplex X x := by rfl

@[simp, grind =]
theorem isNonDegenerateSimplex_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsNonDegenerateSimplex X x ↔ x ∈ X.nonDegenerate n := by rfl

theorem isNonDegenerateSimplex_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    IsNonDegenerateSimplex X x := by
  simp

/-- An $n$-simplex $x \in X_n$ of a simplicial set $X$ is a generating simplex if it is
non-degenerate and is not an iterated face of any non-degenerate higher-dimensional simplex. -/
def IsGeneratingSimplex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) : Prop :=
  IsNonDegenerateSimplex X x ∧
    ∀ (m : ℕ), n < m → ∀ (θ : ⦋n⦌ ⟶ ⦋m⦌) (y : X _⦋m⦌),
      IsNonDegenerateSimplex X y → X.map θ.op y ≠ x

theorem isGeneratingSimplex_def (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsGeneratingSimplex X x =
      (IsNonDegenerateSimplex X x ∧
        ∀ (m : ℕ), n < m → ∀ (θ : ⦋n⦌ ⟶ ⦋m⦌) (y : X _⦋m⦌),
          IsNonDegenerateSimplex X y → X.map θ.op y ≠ x) := by rfl

@[simp, grind =]
theorem isGeneratingSimplex_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    IsGeneratingSimplex X x ↔
      x ∈ X.nonDegenerate n ∧
        ∀ (m : ℕ), n < m → ∀ (θ : ⦋n⦌ ⟶ ⦋m⦌) (y : X _⦋m⦌),
          y ∈ X.nonDegenerate m → X.map θ.op y ≠ x := by
  simp [IsGeneratingSimplex]

/-- A generating $n$-simplex is in particular not a face $d_i(y)$ of any non-degenerate
$(n + 1)$-simplex $y$. -/
theorem IsGeneratingSimplex.ne_δ {X : SSet.{u}} {n : ℕ} {x : X _⦋n⦌}
    (hx : IsGeneratingSimplex X x) (i : Fin (n + 2)) {y : X _⦋n + 1⦌}
    (hy : IsNonDegenerateSimplex X y) :
    X.δ i y ≠ x :=
  hx.2 (n + 1) (Nat.lt_succ_self n) (SimplexCategory.δ i) y hy

/-! ### 3. The Distribution Monad on Simplicial Sets -/

/-- The distribution endofunctor $D \colon \mathbf{sSet} \to \mathbf{sSet}$ sending a simplicial
set $X$ to the simplicial set $D(X)$ whose $n$-simplices are finitely supported probability
distributions `Convexity.StdSimplex ℝ (X _⦋n⦌)` with structure maps given by push-forward
(marginalization) along the simplicial operators of $X$. -/
@[expose, reducible]
noncomputable def distFunctor : SSet.{0} ⥤ SSet.{0} where
  obj X :=
    { obj := fun m ↦ Convexity.StdSimplex ℝ (X.obj m)
      map := fun f ↦ ↾(Convexity.StdSimplex.map (X.map f))
      map_id := fun m ↦ by
        ext P a
        simp [X.map_id]
      map_comp := fun f g ↦ by
        ext P a
        simp [X.map_comp, ← Finsupp.mapDomain_comp] }
  map {X Y} g :=
    { app := fun m ↦ ↾(Convexity.StdSimplex.map (g.app m))
      naturality := fun m n f ↦ by
        ext P a
        change ((P.map (X.map f)).map (g.app n)).weights a =
          ((P.map (g.app m)).map (Y.map f)).weights a
        have hnat : (g.app n ∘ X.map f : X.obj m → Y.obj n) = Y.map f ∘ g.app m :=
          funext fun x ↦ NatTrans.naturality_apply g f x
        rw [← Convexity.StdSimplex.map_comp, ← Convexity.StdSimplex.map_comp, hnat] }
  map_id _ := by
    ext m P a
    simp
  map_comp _ _ := by
    ext m P a
    simp [← Finsupp.mapDomain_comp]

@[grind =]
theorem distFunctor_obj_obj (X : SSet.{0}) (m : SimplexCategoryᵒᵖ) :
    (distFunctor.obj X).obj m = Convexity.StdSimplex ℝ (X.obj m) := by rfl

@[simp, grind =]
theorem distFunctor_obj_map_apply (X : SSet.{0}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (P : Convexity.StdSimplex ℝ (X.obj m)) :
    (distFunctor.obj X).map f P = P.map (X.map f) := by rfl

@[simp, grind =]
theorem distFunctor_obj_δ_apply (X : SSet.{0}) {n : ℕ} (i : Fin (n + 2))
    (P : Convexity.StdSimplex ℝ (X _⦋n + 1⦌)) :
    (distFunctor.obj X).δ i P = P.map (X.δ i) := by rfl

@[simp, grind =]
theorem distFunctor_obj_σ_apply (X : SSet.{0}) {n : ℕ} (i : Fin (n + 1))
    (P : Convexity.StdSimplex ℝ (X _⦋n⦌)) :
    (distFunctor.obj X).σ i P = P.map (X.σ i) := by rfl

@[simp, grind =]
theorem distFunctor_map_app_apply {X Y : SSet.{0}} (g : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (P : Convexity.StdSimplex ℝ (X.obj m)) :
    (distFunctor.map g).app m P = P.map (g.app m) := by rfl

/-- The monad unit $\delta \colon \mathrm{Id} \Longrightarrow D$ sending each simplex $x \in X_n$
to the Dirac delta distribution $\delta^x = \mathrm{StdSimplex.single}\ x$. -/
noncomputable def distUnit : 𝟭 SSet.{0} ⟶ distFunctor where
  app X :=
    { app := fun _ ↦ ↾(Convexity.StdSimplex.single (R := ℝ))
      naturality := fun _ _ _ ↦ by
        ext x : 3
        exact (Convexity.StdSimplex.map_single _ _).symm }
  naturality _ _ _ := by
    apply SSet.hom_ext
    intro m
    ext x : 3
    exact (Convexity.StdSimplex.map_single _ _).symm

@[grind =]
theorem distUnit_app_app_apply (X : SSet.{0}) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (distUnit.app X).app m x = Convexity.StdSimplex.single (R := ℝ) x := by rfl

/-- The monad multiplication $\mu \colon D \circ D \Longrightarrow D$ flattening a distribution
over distributions via `Convexity.StdSimplex.join`. -/
noncomputable def distMul : distFunctor ⋙ distFunctor ⟶ distFunctor where
  app X :=
    { app := fun _ ↦ ↾Convexity.StdSimplex.join
      naturality := fun _ _ f ↦ by
        ext P : 3
        exact (Convexity.StdSimplex.map_sConvexComb P (X.map f)).symm }
  naturality _ _ g := by
    apply SSet.hom_ext
    intro m
    ext P : 3
    exact (Convexity.StdSimplex.map_sConvexComb P (g.app m)).symm

@[grind =]
theorem distMul_app_app_apply (X : SSet.{0}) (m : SimplexCategoryᵒᵖ)
    (P : Convexity.StdSimplex ℝ (Convexity.StdSimplex ℝ (X.obj m))) :
    (distMul.app X).app m P = P.join := by rfl

/-- Left unit law $\mu_X \circ \delta_{D(X)} = \mathrm{id}_{D(X)}$ for the distribution monad on
simplicial sets. -/
theorem distUnit_app_comp_distMul_app (X : SSet.{0}) :
    distUnit.app (distFunctor.obj X) ≫ distMul.app X = 𝟙 (distFunctor.obj X) := by
  apply SSet.hom_ext
  intro m
  ext P : 3
  exact @Convexity.ConvexSpace.sConvexComb_single ℝ (Convexity.StdSimplex ℝ (X.obj m))
    inferInstance inferInstance inferInstance inferInstance P

/-- Right unit law $\mu_X \circ D(\delta_X) = \mathrm{id}_{D(X)}$ for the distribution monad on
simplicial sets. -/
theorem distFunctor_map_distUnit_app_comp_distMul_app (X : SSet.{0}) :
    distFunctor.map (distUnit.app X) ≫ distMul.app X = 𝟙 (distFunctor.obj X) := by
  apply SSet.hom_ext
  intro m
  ext P : 3
  exact Convexity.StdSimplex.iConvexComb_single (P : Convexity.StdSimplex ℝ (X.obj m))

/-- Associativity law $\mu_X \circ \mu_{D(X)} = \mu_X \circ D(\mu_X)$ for the distribution monad
on simplicial sets. -/
theorem distMul_app_comp_distMul_app (X : SSet.{0}) :
    distMul.app (distFunctor.obj X) ≫ distMul.app X =
      distFunctor.map (distMul.app X) ≫ distMul.app X := by
  apply SSet.hom_ext
  intro m
  ext P : 3
  exact @Convexity.sConvexComb_sConvexComb ℝ (Convexity.StdSimplex ℝ (X.obj m))
    inferInstance inferInstance inferInstance inferInstance P

/-! ### 4. Simplicial Scenarios, Simplicial Distributions, and Outcome Spaces -/

/-- The type $\mathrm{sDist}(X, Y) = \mathbf{sSet}(X, D(Y))$ of simplicial distributions on a
simplicial scenario $(X, Y)$ with measurement space $X$ and outcome space $Y$. -/
abbrev sDist (X Y : SSet.{0}) : Type :=
  X ⟶ distFunctor.obj Y

theorem sDist_def (X Y : SSet.{0}) :
    sDist X Y = (X ⟶ distFunctor.obj Y) := by rfl

namespace sDist

variable {X Y : SSet.{0}}

/-- Two simplicial distributions $p, q \in \mathrm{sDist}(X, Y)$ are equal if and only if they
agree on every $n$-simplex $x \in X_n$. -/
@[ext]
theorem ext {p q : sDist X Y}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), p.app (op ⦋n⦌) x = q.app (op ⦋n⦌) x) :
    p = q := by
  apply SSet.hom_ext
  intro m
  induction m using Opposite.rec with
  | op m =>
    induction m using SimplexCategory.rec with
    | _ n =>
      ext x : 3
      exact h n x

/-- Evaluate a simplicial distribution $p \in \mathrm{sDist}(X, Y)$ at an $n$-simplex $x \in X_n$
to obtain the probability distribution $p_x \in D(Y_n)$. -/
def eval (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) : Convexity.StdSimplex ℝ (Y _⦋n⦌) :=
  p.app (op ⦋n⦌) x

theorem eval_def (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) :
    p.eval x = p.app (op ⦋n⦌) x := by rfl

@[simp, grind =]
theorem eval_apply (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) :
    p.eval x = p.app (op ⦋n⦌) x := by rfl

/-- The probability weight $p_x(y) \in \mathbb{R}$ assigned by a simplicial distribution
$p \in \mathrm{sDist}(X, Y)$ to an outcome simplex $y \in Y_n$ at a measurement simplex
$x \in X_n$. -/
def prob (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) : ℝ :=
  (p.app (op ⦋n⦌) x).weights y

theorem prob_def (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    p.prob x y = (p.app (op ⦋n⦌) x).weights y := by rfl

@[simp]
theorem prob_nonneg (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    0 ≤ p.prob x y :=
  (p.app (op ⦋n⦌) x).weights_nonneg y

@[simp]
theorem prob_le_one (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    p.prob x y ≤ 1 :=
  (p.app (op ⦋n⦌) x).weights_apply_le_one y

/-- Two simplicial distributions are equal if and only if they assign the same probability
weight $p_x(y) = q_x(y)$ to every pair of $n$-simplices $(x, y) \in X_n \times Y_n$. -/
theorem ext_prob {p q : sDist X Y}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌), p.prob x y = q.prob x y) :
    p = q := by
  ext n x y
  exact h n x y

/-- Naturality of a simplicial distribution $p \in \mathrm{sDist}(X, Y)$ along a morphism in
`SimplexCategoryᵒᵖ`. -/
theorem app_map (p : sDist X Y) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : X.obj m) :
    p.app n (X.map f x) = (p.app m x).map (Y.map f) :=
  NatTrans.naturality_apply p f x

/-- Compatibility of a simplicial distribution $p \in \mathrm{sDist}(X, Y)$ with face maps
$d_i$: $p_{d_i(x)} = D(d_i)(p_x)$. -/
@[simp, grind =]
theorem app_δ (p : sDist X Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    p.app (op ⦋n⦌) (X.δ i x) = (p.app (op ⦋n + 1⦌) x).map (Y.δ i) :=
  p.app_map (SimplexCategory.δ i).op x

/-- Compatibility of a simplicial distribution $p \in \mathrm{sDist}(X, Y)$ with degeneracy maps
$s_i$: $p_{s_i(x)} = D(s_i)(p_x)$. -/
@[simp, grind =]
theorem app_σ (p : sDist X Y) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    p.app (op ⦋n + 1⦌) (X.σ i x) = (p.app (op ⦋n⦌) x).map (Y.σ i) :=
  p.app_map (SimplexCategory.σ i).op x

/-- Pointwise convex space structure on $\mathrm{sDist}(X, Y)$. -/
noncomputable instance instConvexSpace (X Y : SSet.{0}) :
    Convexity.ConvexSpace ℝ (sDist X Y) where
  sConvexComb w :=
    ({ app := fun m ↦ ↾fun x ↦
         Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y.obj m)) w (fun p ↦ p.app m x)
       naturality := fun m n f ↦ by
         ext x : 3
         change Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y.obj n)) w
             (fun p ↦ p.app n (X.map f x)) =
           (Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y.obj m)) w
             (fun p ↦ p.app m x)).map (Y.map f)
         rw [Convexity.map_iConvexComb]
         exact Convexity.iConvexComb_congr fun p _ ↦ p.app_map f x } : sDist X Y)
  sConvexComb_single p := by
    apply sDist.ext
    intro n x
    exact Convexity.iConvexComb_single (R := ℝ) (X := Convexity.StdSimplex ℝ (Y _⦋n⦌)) p
      (fun q : sDist X Y ↦ q.app (op ⦋n⦌) x)
  assoc f := by
    apply sDist.ext
    intro n x
    dsimp
    rw [Convexity.iConvexComb_map]
    exact (Convexity.iConvexComb_assoc (X := Convexity.StdSimplex ℝ (Y _⦋n⦌)) f (fun w ↦ w)
      (fun p : sDist X Y ↦ p.app (op ⦋n⦌) x)).trans
      (by rw [Convexity.iConvexComb_id']; rfl)

@[simp, grind =]
theorem sConvexComb_app (w : Convexity.StdSimplex ℝ (sDist X Y))
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (Convexity.ConvexSpace.sConvexComb w).app m x =
      Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y.obj m)) w (fun p ↦ p.app m x) := by
  rfl

@[simp, grind =]
theorem iConvexComb_app {ι : Type*} (w : Convexity.StdSimplex ℝ ι) (f : ι → sDist X Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (Convexity.iConvexComb w f).app m x =
      Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y.obj m)) w
        (fun i ↦ (f i).app m x) := by
  change (Convexity.ConvexSpace.sConvexComb (w.map f)).app m x = _
  rw [sConvexComb_app, Convexity.iConvexComb_map]

@[simp, grind =]
theorem convexCombPair_app (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q : sDist X Y) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (Convexity.convexCombPair s t hs ht hst p q).app m x =
      Convexity.convexCombPair (X := Convexity.StdSimplex ℝ (Y.obj m)) s t hs ht hst
        (p.app m x) (q.app m x) := by
  rw [Convexity.convexCombPair, sConvexComb_app, ← Convexity.sConvexComb_map,
    Convexity.StdSimplex.map_duple]
  rfl

private lemma weights_iConvexComb_stdSimplex {ι α : Type*} (w : Convexity.StdSimplex ℝ ι)
    (f : ι → Convexity.StdSimplex ℝ α) (y : α) :
    (Convexity.iConvexComb w f).weights y = w.weights.sum (fun i r ↦ r * (f i).weights y) := by
  rw [Convexity.iConvexComb, Convexity.StdSimplex.weights_sConvexComb,
    Convexity.StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun d ↦ zero_smul ℝ d.weights)
      (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights),
    Finsupp.sum_apply]
  rfl

@[grind =]
theorem weights_sConvexComb_app (w : Convexity.StdSimplex ℝ (sDist X Y))
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) (y : Y.obj m) :
    ((Convexity.ConvexSpace.sConvexComb w).app m x).weights y =
      w.weights.sum (fun p r ↦ r * (p.app m x).weights y) := by
  rw [sConvexComb_app, weights_iConvexComb_stdSimplex]

@[grind =]
theorem weights_iConvexComb_app {ι : Type*} (w : Convexity.StdSimplex ℝ ι) (f : ι → sDist X Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) (y : Y.obj m) :
    ((Convexity.iConvexComb w f).app m x).weights y =
      w.weights.sum (fun i r ↦ r * ((f i).app m x).weights y) := by
  rw [iConvexComb_app, weights_iConvexComb_stdSimplex]

@[grind =]
theorem weights_convexCombPair_app (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q : sDist X Y) (m : SimplexCategoryᵒᵖ) (x : X.obj m) (y : Y.obj m) :
    ((Convexity.convexCombPair s t hs ht hst p q).app m x).weights y =
      s * (p.app m x).weights y + t * (q.app m x).weights y := by
  rw [convexCombPair_app, Convexity.StdSimplex.weights_convexCombPair]
  rfl

@[simp, grind =]
theorem prob_sConvexComb (w : Convexity.StdSimplex ℝ (sDist X Y))
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (Convexity.ConvexSpace.sConvexComb w).prob x y =
      w.weights.sum (fun p r ↦ r * p.prob x y) :=
  weights_sConvexComb_app w (op ⦋n⦌) x y

@[simp, grind =]
theorem prob_iConvexComb {ι : Type*} (w : Convexity.StdSimplex ℝ ι) (f : ι → sDist X Y)
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (Convexity.iConvexComb w f).prob x y =
      w.weights.sum (fun i r ↦ r * (f i).prob x y) :=
  weights_iConvexComb_app w f (op ⦋n⦌) x y

@[simp, grind =]
theorem prob_convexCombPair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q : sDist X Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (Convexity.convexCombPair s t hs ht hst p q).prob x y =
      s * p.prob x y + t * q.prob x y :=
  weights_convexCombPair_app s t hs ht hst p q (op ⦋n⦌) x y

end sDist

/-- The deterministic simplicial distribution $\delta^\varphi = \delta_Y \circ \varphi \in
\mathrm{sDist}(X, Y)$ associated with a simplicial map $\varphi \colon X \to Y$. -/
noncomputable def detDist {X Y : SSet.{0}} (φ : X ⟶ Y) : sDist X Y :=
  φ ≫ distUnit.app Y

theorem detDist_def {X Y : SSet.{0}} (φ : X ⟶ Y) :
    detDist φ = φ ≫ distUnit.app Y := by rfl

@[simp, grind =]
theorem detDist_app {X Y : SSet.{0}} (φ : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (detDist φ).app m x = Convexity.StdSimplex.single (R := ℝ) (φ.app m x) := by rfl

@[simp, grind =]
theorem detDist_prob {X Y : SSet.{0}} (φ : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌)
    [Decidable (φ.app (op ⦋n⦌) x = y)] :
    (detDist φ).prob x y = if φ.app (op ⦋n⦌) x = y then 1 else 0 := by
  rw [sDist.prob_def, detDist_app, Convexity.StdSimplex.weights_single, Finsupp.single_apply]

/-- Deterministic distributions are injective in the underlying simplicial map
$\varphi \colon X \to Y$. -/
theorem detDist_injective (X Y : SSet.{0}) :
    Function.Injective (detDist (X := X) (Y := Y)) := by
  intro φ ψ h
  apply SSet.hom_ext
  intro m
  ext x
  have hm := congrArg (fun p : sDist X Y ↦ p.app m x) h
  rw [detDist_app, detDist_app] at hm
  exact Convexity.StdSimplex.single_injective hm

/-- For a type $U$, the simplicial set $\Delta_U$ whose $n$-simplices are $(n + 1)$-tuples
$\mathrm{Fin}(n + 1) \to U$ with face maps $d_i(a) = a \circ \mathrm{succAbove}(i)$ and degeneracy
maps $s_j(a) = a \circ \mathrm{predAbove}(j)$. -/
@[expose]
def deltaSSet (U : Type) : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → U
  map f := ↾fun a ↦ a ∘ f.unop.toOrderHom

@[grind =]
theorem deltaSSet_obj (U : Type) (m : SimplexCategoryᵒᵖ) :
    (deltaSSet U).obj m = (Fin (m.unop.len + 1) → U) := by rfl

@[simp, grind =]
theorem deltaSSet_map_apply (U : Type) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (a : Fin (m.unop.len + 1) → U) :
    (deltaSSet U).map f a = a ∘ f.unop.toOrderHom := by rfl

@[simp, grind =]
theorem deltaSSet_δ (U : Type) {n : ℕ} (i : Fin (n + 2)) (a : (deltaSSet U) _⦋n + 1⦌) :
    (deltaSSet U).δ i a = a ∘ i.succAbove := by rfl

@[simp, grind =]
theorem deltaSSet_σ (U : Type) {n : ℕ} (j : Fin (n + 1)) (a : (deltaSSet U) _⦋n⦌) :
    (deltaSSet U).σ j a = a ∘ j.predAbove := by rfl

/-- The canonical outcome space $\Delta_{\mathbb{Z}_m} = \Delta_{\mathrm{ZMod}\ m}$. -/
@[expose]
def deltaZMod (m : ℕ) : SSet.{0} :=
  deltaSSet (ZMod m)

theorem deltaZMod_def (m : ℕ) :
    deltaZMod m = deltaSSet (ZMod m) := by rfl

/-- The indexed disjoint union (coproduct) $\bigsqcup_{i \in \iota} Y_i$ of a family of simplicial
sets in `SSet.{0}`, with $n$-simplices `Σ i : ι, (Y i) _⦋n⦌`. -/
@[expose]
def sigmaSSet {ι : Type} (Y : ι → SSet.{0}) : SSet.{0} where
  obj m := Σ i : ι, (Y i).obj m
  map f := ↾fun ⟨i, y⟩ ↦ ⟨i, (Y i).map f y⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨i, y⟩ ↦ by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun ⟨i, y⟩ ↦ by simp

@[simp, grind =]
theorem sigmaSSet_map_apply {ι : Type} (Y : ι → SSet.{0}) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (i : ι) (y : (Y i).obj m) :
    (sigmaSSet Y).map f ⟨i, y⟩ = ⟨i, (Y i).map f y⟩ := by rfl

/-- Canonical inclusion $\alpha^{(i)} \colon Y_i \hookrightarrow \bigsqcup_{j \in \iota} Y_j$ into
an indexed disjoint union of simplicial sets. -/
def sigmaSSetIncl {ι : Type} (Y : ι → SSet.{0}) (i : ι) : Y i ⟶ sigmaSSet Y where
  app _ := ↾fun y ↦ ⟨i, y⟩

@[simp, grind =]
theorem sigmaSSetIncl_app_apply {ι : Type} (Y : ι → SSet.{0}) (i : ι)
    (m : SimplexCategoryᵒᵖ) (y : (Y i).obj m) :
    (sigmaSSetIncl Y i).app m y = ⟨i, y⟩ := by rfl

/-- Push-forward $\alpha_* \colon \mathrm{sDist}(X, Y) \to \mathrm{sDist}(X, Y')$ of simplicial
distributions along a simplicial map $\alpha \colon Y \to Y'$ between outcome spaces, bundled as
an affine map of convex spaces. -/
noncomputable def pushforwardOut {X Y Y' : SSet.{0}} (α : Y ⟶ Y') :
    Convexity.ConvexSpace.AffineMap ℝ (sDist X Y) (sDist X Y') where
  toFun p := p ≫ distFunctor.map α
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply sDist.ext
        intro n x
        change (Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y _⦋n⦌)) w
            (fun p ↦ p.app (op ⦋n⦌) x)).map (α.app (op ⦋n⦌)) =
          Convexity.iConvexComb (X := Convexity.StdSimplex ℝ (Y' _⦋n⦌))
            (w.map (fun p : sDist X Y ↦ p ≫ distFunctor.map α))
            (fun p ↦ p.app (op ⦋n⦌) x)
        rw [Convexity.map_iConvexComb, Convexity.iConvexComb_map]
        rfl }

theorem pushforwardOut_def {X Y Y' : SSet.{0}} (α : Y ⟶ Y') (p : sDist X Y) :
    pushforwardOut α p = p ≫ distFunctor.map α := by rfl

@[simp, grind =]
theorem pushforwardOut_apply {X Y Y' : SSet.{0}} (α : Y ⟶ Y') (p : sDist X Y) :
    pushforwardOut α p = p ≫ distFunctor.map α := by rfl

@[grind =]
theorem pushforwardOut_app {X Y Y' : SSet.{0}} (α : Y ⟶ Y') (p : sDist X Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (pushforwardOut α p).app m x = (p.app m x).map (α.app m) := by rfl

theorem pushforwardOut_detDist {X Y Y' : SSet.{0}} (α : Y ⟶ Y') (φ : X ⟶ Y) :
    pushforwardOut α (detDist φ) = detDist (φ ≫ α) := by
  rw [pushforwardOut_apply, detDist_def, detDist_def, Category.assoc, ← distUnit.naturality α]
  rfl

/-- Pullback (precomposition) $g^* \colon \mathrm{sDist}(X', Y) \to \mathrm{sDist}(X, Y)$ along a
simplicial map $g \colon X \to X'$ of measurement spaces, bundled as an affine map of convex
spaces. -/
noncomputable def pullbackMeas {X X' : SSet.{0}} (g : X ⟶ X') (Y : SSet.{0}) :
    Convexity.ConvexSpace.AffineMap ℝ (sDist X' Y) (sDist X Y) where
  toFun p := g ≫ p
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply sDist.ext
        intro n x
        change Convexity.iConvexComb w (fun p ↦ p.app (op ⦋n⦌) (g.app (op ⦋n⦌) x)) =
          Convexity.iConvexComb (w.map (fun p : sDist X' Y ↦ g ≫ p))
            (fun p ↦ p.app (op ⦋n⦌) x)
        rw [Convexity.iConvexComb_map]
        rfl }

@[simp, grind =]
theorem pullbackMeas_apply {X X' : SSet.{0}} (g : X ⟶ X') (Y : SSet.{0}) (p : sDist X' Y) :
    pullbackMeas g Y p = g ≫ p := by rfl

theorem pullbackMeas_detDist {X X' : SSet.{0}} (g : X ⟶ X') {Y : SSet.{0}} (φ : X' ⟶ Y) :
    pullbackMeas g Y (detDist φ) = detDist (g ≫ φ) := by
  rw [pullbackMeas_apply, detDist_def, detDist_def, Category.assoc]

/-! ### 5. Bundle Scenarios, Sections, and Fiberwise Support Characterization -/

/-- A simplicial map $f \colon E \to X$ is a (simplicial) bundle scenario if $f_n \colon E_n \to
X_n$ is surjective for every $n \ge 0$. -/
def IsBundleScenario {E X : SSet.{0}} (f : E ⟶ X) : Prop :=
  ∀ n : ℕ, Function.Surjective (f.app (op ⦋n⦌))

theorem isBundleScenario_def {E X : SSet.{0}} (f : E ⟶ X) :
    IsBundleScenario f = ∀ n : ℕ, Function.Surjective (f.app (op ⦋n⦌)) := by rfl

@[simp, grind =]
theorem isBundleScenario_iff {E X : SSet.{0}} (f : E ⟶ X) :
    IsBundleScenario f ↔ ∀ n : ℕ, Function.Surjective (f.app (op ⦋n⦌)) := by rfl

/-- The trivial projection bundle $f_{X,Y} \colon X \times Y \to X$ associated with a simplicial
scenario $(X, Y)$. -/
@[expose]
def projBundle (X Y : SSet.{0}) : X ⊗ Y ⟶ X :=
  fst X Y

@[grind =]
theorem projBundle_app_apply (X Y : SSet.{0}) (m : SimplexCategoryᵒᵖ) (z : (X ⊗ Y).obj m) :
    (projBundle X Y).app m z = z.1 := by rfl

/-- When $Y$ has at least one vertex, the projection $f_{X,Y} \colon X \times Y \to X$ is a
simplicial bundle scenario. -/
theorem isBundleScenario_projBundle (X Y : SSet.{0}) [hY : Nonempty (Y _⦋0⦌)] :
    IsBundleScenario (projBundle X Y) := by
  intro n x
  obtain ⟨y₀⟩ := hY
  exact ⟨(x, Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y₀), rfl⟩

/-- The type $\mathrm{sDist}(f)$ of simplicial distributions on a bundle scenario $f \colon E \to
X$, consisting of simplicial maps $p \colon X \to D(E)$ such that $D(f) \circ p = \delta_X$. -/
abbrev sDistBundle {E X : SSet.{0}} (f : E ⟶ X) : Type :=
  {p : sDist X E // p ≫ distFunctor.map f = distUnit.app X}

theorem sDistBundle_def {E X : SSet.{0}} (f : E ⟶ X) :
    sDistBundle f = {p : sDist X E // p ≫ distFunctor.map f = distUnit.app X} := by rfl

/-- A pushed-forward distribution $P.\mathrm{map}\ g$ on a standard simplex equals a point mass
$\delta^x$ if and only if the support of $P$ is contained in the fiber $g^{-1}(x)$. -/
theorem stdSimplex_map_eq_single_iff {α β : Type*} (P : Convexity.StdSimplex ℝ α)
    (g : α → β) (x : β) :
    P.map g = Convexity.StdSimplex.single x ↔ ∀ a : α, P.weights a ≠ 0 → g a = x := by
  classical
  constructor
  · intro h a ha
    by_contra hga
    have h0 : (P.map g).weights (g a) = 0 := by
      rw [h, Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne hga]
    have hle : P.weights a ≤ (P.map g).weights (g a) := by
      rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
      have hmem : a ∈ P.weights.support := Finsupp.mem_support_iff.2 ha
      calc
        P.weights a = Finsupp.single (g a) (P.weights a) (g a) := by simp
        _ ≤ ∑ b ∈ P.weights.support, Finsupp.single (g b) (P.weights b) (g a) :=
          Finset.single_le_sum
            (f := fun b ↦ Finsupp.single (g b) (P.weights b) (g a))
            (fun b _ ↦ by
              rw [Finsupp.single_apply]
              split_ifs
              · exact P.weights_nonneg b
              · exact le_rfl)
            hmem
    exact ha (le_antisymm (h0 ▸ hle) (P.weights_nonneg a))
  · intro h
    rw [← Convexity.StdSimplex.map_const P x]
    ext y
    simp only [Convexity.StdSimplex.weights_map]
    exact DFunLike.congr_fun
      (Finsupp.mapDomain_congr fun a ha ↦ h a (Finsupp.mem_support_iff.1 ha)) y

/-- Fiberwise support characterization of bundle simplicial distributions: a simplicial map
$p \colon X \to D(E)$ belongs to $\mathrm{sDist}(f)$ if and only if for every $n \ge 0$ and
$x \in X_n$, $\{e \in E_n \mid p_n(x)(e) \ne 0\} \subseteq f_n^{-1}(x)$. -/
theorem mem_sDistBundle_iff {E X : SSet.{0}} (f : E ⟶ X) (p : X ⟶ distFunctor.obj E) :
    p ≫ distFunctor.map f = distUnit.app X ↔
      ∀ (n : ℕ) (x : X _⦋n⦌) (e : E _⦋n⦌),
        (p.app (op ⦋n⦌) x).weights e ≠ 0 → f.app (op ⦋n⦌) e = x := by
  constructor
  · intro h n x e he
    have hx : (p.app (op ⦋n⦌) x).map (f.app (op ⦋n⦌)) = Convexity.StdSimplex.single x :=
      congrArg (fun q : sDist X X ↦ q.app (op ⦋n⦌) x) h
    exact (stdSimplex_map_eq_single_iff (p.app (op ⦋n⦌) x) (f.app (op ⦋n⦌)) x).1 hx e he
  · intro h
    apply sDist.ext
    intro n x
    exact (stdSimplex_map_eq_single_iff (p.app (op ⦋n⦌) x) (f.app (op ⦋n⦌)) x).2 (h n x)

namespace sDistBundle

variable {E X : SSet.{0}} {f : E ⟶ X}

@[ext]
theorem ext {p q : sDistBundle f}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), p.val.app (op ⦋n⦌) x = q.val.app (op ⦋n⦌) x) :
    p = q :=
  Subtype.ext (sDist.ext h)

/-- Evaluate a bundle simplicial distribution $p \in \mathrm{sDist}(f)$ at $x \in X_n$. -/
def eval (p : sDistBundle f) {n : ℕ} (x : X _⦋n⦌) : Convexity.StdSimplex ℝ (E _⦋n⦌) :=
  p.val.app (op ⦋n⦌) x

theorem eval_def (p : sDistBundle f) {n : ℕ} (x : X _⦋n⦌) :
    p.eval x = p.val.app (op ⦋n⦌) x := by rfl

@[simp, grind =]
theorem eval_apply (p : sDistBundle f) {n : ℕ} (x : X _⦋n⦌) :
    p.eval x = p.val.app (op ⦋n⦌) x := by rfl

/-- The probability weight $p_x(e) \in \mathbb{R}$ assigned by a bundle distribution
$p \in \mathrm{sDist}(f)$ to an event $e \in E_n$ over $x \in X_n$. -/
def prob (p : sDistBundle f) {n : ℕ} (x : X _⦋n⦌) (e : E _⦋n⦌) : ℝ :=
  p.val.prob x e

theorem prob_def (p : sDistBundle f) {n : ℕ} (x : X _⦋n⦌) (e : E _⦋n⦌) :
    p.prob x e = (p.val.app (op ⦋n⦌) x).weights e := by rfl

/-- If $p \in \mathrm{sDist}(f)$ assigns nonzero weight to $e \in E_n$ at $x \in X_n$, then
$f_n(e) = x$. -/
theorem app_eq_of_weights_ne_zero (p : sDistBundle f) {n : ℕ} {x : X _⦋n⦌} {e : E _⦋n⦌}
    (he : (p.val.app (op ⦋n⦌) x).weights e ≠ 0) :
    f.app (op ⦋n⦌) e = x :=
  (mem_sDistBundle_iff f p.val).1 p.property n x e he

/-- Canonical `Convexity.ConvexSpace ℝ` structure on $\mathrm{sDist}(f)$ inherited from
$\mathrm{sDist}(X, E)$. -/
noncomputable instance instConvexSpace {E X : SSet.{0}} (f : E ⟶ X) :
    Convexity.ConvexSpace ℝ (sDistBundle f) where
  sConvexComb w :=
    ⟨Convexity.iConvexComb w Subtype.val, by
      rw [← pushforwardOut_apply, (pushforwardOut f).isAffineMap.map_iConvexComb]
      have hconst : (pushforwardOut f ∘ Subtype.val : sDistBundle f → sDist X X) =
          fun _ ↦ distUnit.app X :=
        funext fun p ↦ p.property
      rw [hconst, Convexity.iConvexComb_const]⟩
  sConvexComb_single p := by
    apply Subtype.ext
    exact Convexity.iConvexComb_single p Subtype.val
  assoc w := by
    apply Subtype.ext
    dsimp
    rw [Convexity.iConvexComb_map]
    exact (Convexity.iConvexComb_assoc w (fun v ↦ v) Subtype.val).trans
      (by rw [Convexity.iConvexComb_id']; rfl)

@[simp, grind =]
theorem coe_sConvexComb (w : Convexity.StdSimplex ℝ (sDistBundle f)) :
    (Convexity.ConvexSpace.sConvexComb w : sDistBundle f).val =
      Convexity.iConvexComb w Subtype.val := by rfl

@[simp, grind =]
theorem coe_iConvexComb {ι : Type*} (w : Convexity.StdSimplex ℝ ι) (g : ι → sDistBundle f) :
    (Convexity.iConvexComb w g).val = Convexity.iConvexComb w (fun i ↦ (g i).val) := by
  change (Convexity.ConvexSpace.sConvexComb (w.map g)).val = _
  rw [coe_sConvexComb, Convexity.iConvexComb_map]

@[simp, grind =]
theorem coe_convexCombPair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q : sDistBundle f) :
    (Convexity.convexCombPair s t hs ht hst p q).val =
      Convexity.convexCombPair s t hs ht hst p.val q.val := by
  rw [Convexity.convexCombPair, coe_sConvexComb, ← Convexity.sConvexComb_map,
    Convexity.StdSimplex.map_duple]
  rfl

end sDistBundle

/-- Push-forward $\alpha_* \colon \mathrm{sDist}(f) \to \mathrm{sDist}(g)$ along a bundle
morphism $\alpha \colon E \to E'$ satisfying $g \circ \alpha = f$, bundled as an affine map of
convex spaces. -/
noncomputable def pushforwardBundle {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) :
    Convexity.ConvexSpace.AffineMap ℝ (sDistBundle f) (sDistBundle g) where
  toFun p :=
    ⟨p.val ≫ distFunctor.map α, by
      rw [Category.assoc, ← distFunctor.map_comp, hα, p.property]⟩
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply Subtype.ext
        change pushforwardOut α (Convexity.iConvexComb w Subtype.val) =
          Convexity.iConvexComb (w.map _) Subtype.val
        rw [(pushforwardOut α).isAffineMap.map_iConvexComb, Convexity.iConvexComb_map]
        rfl }

theorem pushforwardBundle_def {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) (p : sDistBundle f) :
    (pushforwardBundle α hα p).val = p.val ≫ distFunctor.map α := by rfl

@[simp, grind =]
theorem coe_pushforwardBundle {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) (p : sDistBundle f) :
    (pushforwardBundle α hα p).val = pushforwardOut α p.val := by rfl

/-- The type $\mathrm{sSect}(f)$ of simplicial sections $\varphi \colon X \to E$ of a bundle
scenario $f \colon E \to X$ satisfying $f \circ \varphi = \mathrm{id}_X$. -/
abbrev sSect {E X : SSet.{0}} (f : E ⟶ X) : Type :=
  {φ : X ⟶ E // φ ≫ f = 𝟙 X}

theorem sSect_def {E X : SSet.{0}} (f : E ⟶ X) :
    sSect f = {φ : X ⟶ E // φ ≫ f = 𝟙 X} := by rfl

@[ext]
theorem sSect.ext {E X : SSet.{0}} {f : E ⟶ X} {φ ψ : sSect f} (h : φ.val = ψ.val) :
    φ = ψ :=
  Subtype.ext h

/-- Push-forward $\alpha_* \colon \mathrm{sSect}(f) \to \mathrm{sSect}(g)$ of sections along a
bundle morphism $\alpha \colon E \to E'$ satisfying $g \circ \alpha = f$. -/
def pushforwardSect {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) (φ : sSect f) : sSect g :=
  ⟨φ.val ≫ α, by rw [Category.assoc, hα, φ.property]⟩

@[simp, grind =]
theorem coe_pushforwardSect {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) (φ : sSect f) :
    (pushforwardSect α hα φ).val = φ.val ≫ α := by rfl

/-- The deterministic bundle distribution $\delta^\varphi \in \mathrm{sDist}(f)$ associated with a
section $\varphi \in \mathrm{sSect}(f)$. -/
noncomputable def detBundleDist {E X : SSet.{0}} {f : E ⟶ X} (φ : sSect f) :
    sDistBundle f :=
  ⟨detDist φ.val, by
    rw [← pushforwardOut_apply, pushforwardOut_detDist, φ.property, detDist_def,
      Category.id_comp]⟩

theorem detBundleDist_def {E X : SSet.{0}} {f : E ⟶ X} (φ : sSect f) :
    (detBundleDist φ).val = detDist φ.val := by rfl

@[simp, grind =]
theorem coe_detBundleDist {E X : SSet.{0}} {f : E ⟶ X} (φ : sSect f) :
    (detBundleDist φ).val = detDist φ.val := by rfl

@[simp]
theorem pushforwardBundle_detBundleDist {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) (φ : sSect f) :
    pushforwardBundle α hα (detBundleDist φ) = detBundleDist (pushforwardSect α hα φ) := by
  apply Subtype.ext
  rw [coe_pushforwardBundle, coe_detBundleDist, pushforwardOut_detDist, coe_detBundleDist,
    coe_pushforwardSect]

/-! ### 6. Bell Terms and Linear Inequalities -/

/-- A single linear probability term $B \cdot p_x(y)$ in a Bell expression on $(X, Y)$. -/
structure BellTerm (X Y : SSet.{0}) where
  /-- Simplex dimension $n$. -/
  dim : ℕ
  /-- Real coefficient $B \in \mathbb{R}$. -/
  coeff : ℝ
  /-- Measurement simplex $x \in X_n$. -/
  meas : X _⦋dim⦌
  /-- Outcome simplex $y \in Y_n$. -/
  out : Y _⦋dim⦌

/-- A formal linear inequality $\sum_{r} B_r p_{x_r}(y_r) \le R$ on a simplicial scenario
$(X, Y)$. -/
structure BellInequality (X Y : SSet.{0}) where
  /-- Finite list of linear terms $(B_r, x_r, y_r)$. -/
  terms : List (BellTerm X Y)
  /-- Right-hand side bound $R \in \mathbb{R}$. -/
  bound : ℝ

namespace BellInequality

variable {X Y : SSet.{0}}

/-- Evaluate the left-hand side $\sum_r B_r p_{x_r}(y_r)$ of a `BellInequality` at a simplicial
distribution $p \in \mathrm{sDist}(X, Y)$. -/
def lhs (I : BellInequality X Y) (p : sDist X Y) : ℝ :=
  (I.terms.map fun t ↦ t.coeff * p.prob t.meas t.out).sum

theorem lhs_def (I : BellInequality X Y) (p : sDist X Y) :
    I.lhs p = (I.terms.map fun t ↦ t.coeff * p.prob t.meas t.out).sum := by rfl

/-- Predicate that $p \in \mathrm{sDist}(X, Y)$ satisfies $I$: $\mathrm{lhs}(I, p) \le R$. -/
def Holds (I : BellInequality X Y) (p : sDist X Y) : Prop :=
  I.lhs p ≤ I.bound

@[simp, grind =]
theorem holds_iff (I : BellInequality X Y) (p : sDist X Y) :
    I.Holds p ↔ I.lhs p ≤ I.bound := by rfl

/-- Predicate that $p$ saturates $I$: $\mathrm{lhs}(I, p) = R$. -/
def Saturated (I : BellInequality X Y) (p : sDist X Y) : Prop :=
  I.lhs p = I.bound

@[simp, grind =]
theorem saturated_iff (I : BellInequality X Y) (p : sDist X Y) :
    I.Saturated p ↔ I.lhs p = I.bound := by rfl

end BellInequality

end Papers.arxiv_2412_10963
