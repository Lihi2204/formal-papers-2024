module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.MooreCubePath

/-!
# Dependent Cubical Moore Paths `PathP_n Y a b`

Formalizes dependent cubical Moore path spaces `MoorePathP n Y a b` over families of spaces
embedded fiberwise in a common ambient topological space (`HasAmbientSpace`), their inductive
compact-open subspace topology to arbitrary iterated dimension, constant-family comparison
`constHomeomorph`, dependent concatenation `comp` and `compOver`, and ambient associativity, from
the Interlude of Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`).

## Main declarations

* `HasAmbientSpace`: typeclass equipping an indexed family `Y : I → Type u` with fiberwise
  injective maps into a common ambient topological space `E`.
* `MoorePathP`: dependent cubical Moore paths `PathP_n Y a b` with compact-open subspace topology.
* `HasAmbientSpace.instMoorePathP`: inductive ambient-space instance for iterated `MoorePathP`.
* `MoorePathP.constHomeomorph`: homeomorphism
  `MoorePathP n (fun _ ↦ X) a b ≃ₜ MooreCubePath n X a b`.
* `MoorePathP.familyComp`, `MoorePathP.comp`, `MoorePathP.compOver`: dependent concatenation and
  ambient associativity (`ambientMap_comp_assoc_apply`).

## Source correspondence

* Interlude (`main.tex`, lines 595–614): `HasAmbientSpace`, `MoorePathP`,
  `HasAmbientSpace.instMoorePathP`, `MoorePathP.constHomeomorph`, `MoorePathP.comp`,
  `MoorePathP.compOver`, `MoorePathP.ambientMap_comp_assoc_apply`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public noncomputable section

open scoped Topology

universe u v w

/-! ### Ambient-space typeclass for dependent path families -/

/-- Typeclass equipping an indexed family of fiber types `Y : I → Type u` with fiberwise injective
inclusions into a common ambient topological space `E`, giving dependent sections `(i : I) → Y i`
a canonical subspace topology inside `C(I, E)`. -/
class HasAmbientSpace (I : Type*) (Y : I → Type u) (E : outParam (Type u))
    [outParam (TopologicalSpace E)] where
  /-- Fiberwise inclusion of `Y i` into the ambient topological space `E`. -/
  val : ∀ i, Y i → E
  /-- Injectivity of the inclusion on each fiber `Y i`. -/
  val_injective : ∀ i, Function.Injective (val i)

namespace HasAmbientSpace

/-- Pullback of an ambient-space structure along a map `f : J → I` of parameter spaces. -/
instance instPullback {I J : Type*} {Y : I → Type u} {E : Type u} [TopologicalSpace E]
    [HasAmbientSpace I Y E] (f : J → I) : HasAmbientSpace J (fun j ↦ Y (f j)) E where
  val j := val (f j)
  val_injective j := val_injective (f j)

/-- A constant family `fun _ ↦ X` embeds into `X` itself via the identity (lower priority so
families of Moore paths uniformly use their mapping-space ambient carrier). -/
instance (priority := 50) instConst (I : Type*) (X : Type u) [TopologicalSpace X] :
    HasAmbientSpace I (fun _ ↦ X) X where
  val _ x := x
  val_injective _ := Function.injective_id

/-- A family of cubical Moore paths `fun i ↦ MooreCubePath m X (lhs i) (rhs i)` embeds fiberwise
into the fixed ambient mapping space `C(MooreInterval m, X)`. -/
instance instMooreCubePath {I : Type*} (m : ℕ) (X : Type u) [TopologicalSpace X]
    (lhs rhs : I → X) :
    HasAmbientSpace I (fun i ↦ MooreCubePath m X (lhs i) (rhs i)) C(MooreInterval m, X) where
  val _ α := α.toContinuousMap
  val_injective _ := MooreCubePath.toContinuousMap_injective

@[simp, grind =] theorem val_eq_rec {I : Type*} {Y : I → Type u} {E : Type u} [TopologicalSpace E]
    [HasAmbientSpace I Y E] {i₁ i₂ : I} (h : i₁ = i₂) (x : Y i₁) :
    val i₂ (h ▸ x) = val i₁ x := by cases h; rfl

@[simp, grind =] theorem val_pullback {I J : Type*} {Y : I → Type u} {E : Type u}
    [TopologicalSpace E] [HasAmbientSpace I Y E] (f : J → I) (j : J) (x : Y (f j)) :
    val (Y := fun j ↦ Y (f j)) j x = val (f j) x := rfl

@[simp, grind =] theorem val_const {I : Type*} {X : Type u} [TopologicalSpace X]
    (i : I) (x : X) :
    val (Y := fun _ : I ↦ X) i x = x := rfl

@[simp, grind =] theorem val_mooreCubePath {I : Type*} (m : ℕ) {X : Type u} [TopologicalSpace X]
    (lhs rhs : I → X) (i : I) (α : MooreCubePath m X (lhs i) (rhs i)) :
    val (Y := fun j ↦ MooreCubePath m X (lhs j) (rhs j)) i α = α.toContinuousMap := rfl

end HasAmbientSpace

/-! ### Dependent cubical Moore paths `PathP_n Y a b` -/

/-- Dependent cubical Moore path space `PathP_n Y a b` over a line of spaces
`Y : MooreInterval n → Type u` embedded fiberwise in an ambient topological space `E`: dependent
sections `α : (i : MooreInterval n) → Y i` whose ambient trace `i ↦ val i (α i)` is continuous and
which satisfy `α 0 = a` and `α n = b`. -/
structure MoorePathP (n : ℕ) (Y : MooreInterval n → Type u) {E : Type u} [TopologicalSpace E]
    [HasAmbientSpace (MooreInterval n) Y E] (a : Y (MooreInterval.zero n))
    (b : Y (MooreInterval.last n)) where
  /-- Underlying dependent section over `[0, n]`. -/
  toFun : (i : MooreInterval n) → Y i
  /-- Continuity of the path in the ambient topological space `E`. -/
  continuous_ambient : Continuous fun i ↦ HasAmbientSpace.val i (toFun i)
  /-- Left endpoint condition at `0`. -/
  source_eq : toFun (MooreInterval.zero n) = a
  /-- Right endpoint condition at `n`. -/
  target_eq : toFun (MooreInterval.last n) = b

namespace MoorePathP

section Basic

variable {n m k : ℕ} {E : Type u} [TopologicalSpace E]

/-- Dependent function-like coercion evaluating `α : MoorePathP n Y a b` at
`i : MooreInterval n`. -/
instance instDFunLike {Y : MooreInterval n → Type u} [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    DFunLike (MoorePathP n Y a b) (MooreInterval n) Y where
  coe α := α.toFun
  coe_injective := by rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h; congr

@[ext] theorem ext {Y : MooreInterval n → Type u} [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)}
    {α β : MoorePathP n Y a b} (h : ∀ i, α i = β i) : α = β := DFunLike.ext _ _ h

theorem ext_ambient {Y : MooreInterval n → Type u} [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} {α β : MoorePathP n Y a b}
    (h : ∀ i, HasAmbientSpace.val i (α i) = HasAmbientSpace.val i (β i)) : α = β :=
  ext fun i ↦ HasAmbientSpace.val_injective i (h i)

@[simp, grind =] theorem apply_zero {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E] {a : Y (MooreInterval.zero n)}
    {b : Y (MooreInterval.last n)} (α : MoorePathP n Y a b) :
    α (MooreInterval.zero n) = a := α.source_eq

@[simp, grind =] theorem apply_last {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E] {a : Y (MooreInterval.zero n)}
    {b : Y (MooreInterval.last n)} (α : MoorePathP n Y a b) :
    α (MooreInterval.last n) = b := α.target_eq

/-- Continuous map `MooreInterval n → E` underlying a dependent cubical Moore path. -/
def ambientMap {Y : MooreInterval n → Type u} [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)}
    (α : MoorePathP n Y a b) : C(MooreInterval n, E) :=
  ⟨fun i ↦ HasAmbientSpace.val i (α i), α.continuous_ambient⟩

theorem ambientMap_def {Y : MooreInterval n → Type u} [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)}
    (α : MoorePathP n Y a b) (i : MooreInterval n) :
    α.ambientMap i = HasAmbientSpace.val i (α i) := by rfl

@[simp, grind =] theorem ambientMap_apply {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E] {a : Y (MooreInterval.zero n)}
    {b : Y (MooreInterval.last n)} (α : MoorePathP n Y a b) (i : MooreInterval n) :
    α.ambientMap i = HasAmbientSpace.val i (α i) := by rfl

theorem ambientMap_injective {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    Function.Injective (ambientMap : MoorePathP n Y a b → C(MooreInterval n, E)) :=
  fun _ _ h ↦ ext_ambient fun i ↦ by simpa [ambientMap_apply] using congr($h i)

/-- Subspace topology on `MoorePathP n Y a b` induced from `C(MooreInterval n, E)` via
`ambientMap`. -/
instance instTopologicalSpace {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    TopologicalSpace (MoorePathP n Y a b) :=
  TopologicalSpace.induced ambientMap inferInstance

/-- `ambientMap` embeds `MoorePathP n Y a b` topologically into `C(MooreInterval n, E)`. -/
theorem isEmbedding_ambientMap {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    Topology.IsEmbedding (ambientMap : MoorePathP n Y a b → C(MooreInterval n, E)) :=
  ⟨⟨rfl⟩, ambientMap_injective⟩

@[fun_prop] theorem continuous_ambientMap {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    Continuous (ambientMap : MoorePathP n Y a b → C(MooreInterval n, E)) :=
  isEmbedding_ambientMap.continuous

/-- Joint continuity of ambient evaluation `(α, i) ↦ val i (α i)`. -/
theorem continuous_eval_ambient {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)} :
    Continuous fun p : MoorePathP n Y a b × MooreInterval n ↦ HasAmbientSpace.val p.2 (p.1 p.2) :=
  (ContinuousEval.continuous_eval (F := C(MooreInterval n, E))).comp
    (continuous_ambientMap.prodMap continuous_id)

/-- A family of dependent Moore paths `Z → MoorePathP n Y a b` is continuous iff its uncurried
ambient evaluation `Z × MooreInterval n → E` is continuous. -/
theorem continuous_iff {Z : Type w} [TopologicalSpace Z] {Y : MooreInterval n → Type u}
    [HasAmbientSpace (MooreInterval n) Y E]
    {a : Y (MooreInterval.zero n)} {b : Y (MooreInterval.last n)}
    {f : Z → MoorePathP n Y a b} :
    Continuous f ↔
      Continuous fun p : Z × MooreInterval n ↦ HasAmbientSpace.val p.2 (f p.1 p.2) := by
  refine ⟨fun hf ↦ continuous_eval_ambient.comp (hf.prodMap continuous_id), fun hf ↦ ?_⟩
  rw [isEmbedding_ambientMap.continuous_iff]
  exact ContinuousMap.continuous_of_continuous_uncurry _ hf

end Basic

end MoorePathP

/-- Inductive ambient-space instance for iterated `MoorePathP` families
`fun i ↦ MoorePathP m (Z i) (lhs i) (rhs i)`, embedding into `C(MooreInterval m, E)` to arbitrary
iterated cubical dimension. -/
instance HasAmbientSpace.instMoorePathP {I : Type*} (m : ℕ) (Z : I → MooreInterval m → Type u)
    {E : Type u} [TopologicalSpace E] [∀ i, HasAmbientSpace (MooreInterval m) (Z i) E]
    (lhs : (i : I) → Z i (MooreInterval.zero m))
    (rhs : (i : I) → Z i (MooreInterval.last m)) :
    HasAmbientSpace I (fun i ↦ MoorePathP m (Z i) (lhs i) (rhs i)) C(MooreInterval m, E) where
  val _ α := α.ambientMap
  val_injective _ := MoorePathP.ambientMap_injective

@[simp, grind =] theorem HasAmbientSpace.val_moorePathP {I : Type*} (m : ℕ)
    (Z : I → MooreInterval m → Type u) {E : Type u} [TopologicalSpace E]
    [∀ i, HasAmbientSpace (MooreInterval m) (Z i) E]
    (lhs : (i : I) → Z i (MooreInterval.zero m))
    (rhs : (i : I) → Z i (MooreInterval.last m))
    (i : I) (α : MoorePathP m (Z i) (lhs i) (rhs i)) :
    HasAmbientSpace.val (Y := fun j ↦ MoorePathP m (Z j) (lhs j) (rhs j)) i α =
      α.ambientMap := by rfl

namespace MoorePathP

section Operations

variable {n m k : ℕ}

/-- Over a constant family `fun _ ↦ X`, `MoorePathP n (fun _ ↦ X) a b` is canonically homeomorphic
to `MooreCubePath n X a b`. -/
def constHomeomorph (n : ℕ) (X : Type u) [TopologicalSpace X] (a b : X) :
    MoorePathP (E := X) n (fun _ ↦ X) a b ≃ₜ MooreCubePath n X a b where
  toFun α := ⟨⟨α.toFun, α.continuous_ambient⟩, α.source_eq, α.target_eq⟩
  invFun α := ⟨α, map_continuous α, α.apply_zero, α.apply_last⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := MooreCubePath.ext fun _ ↦ rfl
  continuous_toFun := MooreCubePath.continuous_iff.2 continuous_eval_ambient
  continuous_invFun := continuous_iff.2 MooreCubePath.continuous_eval

@[simp, grind =] theorem constHomeomorph_apply (n : ℕ) (X : Type u) [TopologicalSpace X] (a b : X)
    (α : MoorePathP (E := X) n (fun _ ↦ X) a b) (t : MooreInterval n) :
    constHomeomorph n X a b α t = α t := by rfl

@[simp, grind =] theorem constHomeomorph_symm_apply (n : ℕ) (X : Type u) [TopologicalSpace X]
    (a b : X) (α : MooreCubePath n X a b) (t : MooreInterval n) :
    (constHomeomorph n X a b).symm α t = α t := by rfl

/-- Concatenation `Y₀ · Y₁` of two lines of spaces `Y₀ : MooreInterval n → Type u` and
`Y₁ : MooreInterval m → Type u` over `[0, n + m]`. -/
def familyComp (Y₀ : MooreInterval n → Type u) (Y₁ : MooreInterval m → Type u)
    (t : MooreInterval (n + m)) : Type u :=
  if (t : ℝ) ≤ (n : ℝ) then Y₀ (MooreInterval.leftProj n m t)
  else Y₁ (MooreInterval.rightProj n m t)

/-- Equivalence identifying `familyComp Y₀ Y₁ t` with `Y₀ (leftProj n m t)` when `t ≤ n`. -/
def familyCompOfLe {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    Y₀ (MooreInterval.leftProj n m t) ≃ familyComp Y₀ Y₁ t :=
  Equiv.cast (ite_eq_left ht).symm

/-- Equivalence identifying `familyComp Y₀ Y₁ t` with `Y₁ (rightProj n m t)` when `¬ t ≤ n`. -/
def familyCompOfNotLe {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    {t : MooreInterval (n + m)} (ht : ¬ (t : ℝ) ≤ (n : ℝ)) :
    Y₁ (MooreInterval.rightProj n m t) ≃ familyComp Y₀ Y₁ t :=
  Equiv.cast (ite_eq_right ht).symm

/-- Ambient-space structure on a concatenated family `familyComp Y₀ Y₁` when `Y₀` and `Y₁` share
an ambient topological space `E`. -/
instance instHasAmbientSpaceFamilyComp {E : Type u} [TopologicalSpace E]
    (Y₀ : MooreInterval n → Type u) (Y₁ : MooreInterval m → Type u)
    [HasAmbientSpace (MooreInterval n) Y₀ E] [HasAmbientSpace (MooreInterval m) Y₁ E] :
    HasAmbientSpace (MooreInterval (n + m)) (familyComp Y₀ Y₁) E where
  val t x :=
    if h : (t : ℝ) ≤ (n : ℝ) then
      HasAmbientSpace.val (MooreInterval.leftProj n m t) ((familyCompOfLe h).symm x)
    else
      HasAmbientSpace.val (MooreInterval.rightProj n m t) ((familyCompOfNotLe h).symm x)
  val_injective t x y hxy := by
    split_ifs at hxy with h
    · exact (familyCompOfLe h).symm.injective (HasAmbientSpace.val_injective _ hxy)
    · exact (familyCompOfNotLe h).symm.injective (HasAmbientSpace.val_injective _ hxy)

/-- Embedding an element of `Y₀ (zero n)` as the left endpoint of `familyComp Y₀ Y₁`. -/
def familyCompZero (Y₀ : MooreInterval n → Type u) (Y₁ : MooreInterval m → Type u)
    (a : Y₀ (MooreInterval.zero n)) : familyComp Y₀ Y₁ (MooreInterval.zero (n + m)) :=
  have hz : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) := by simp
  familyCompOfLe hz ((MooreInterval.leftProj_zero n m).symm ▸ a)

/-- Right endpoint value of `familyComp Y₀ Y₁` obtained from composable dependent Moore paths. -/
def familyCompLast {E : Type u} [TopologicalSpace E]
    {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    [HasAmbientSpace (MooreInterval n) Y₀ E] [HasAmbientSpace (MooreInterval m) Y₁ E]
    {a : Y₀ (MooreInterval.zero n)} {b₀ : Y₀ (MooreInterval.last n)}
    {b₁ : Y₁ (MooreInterval.zero m)} {c : Y₁ (MooreInterval.last m)}
    (α : MoorePathP n Y₀ a b₀) (β : MoorePathP m Y₁ b₁ c) :
    familyComp Y₀ Y₁ (MooreInterval.last (n + m)) :=
  if h : (MooreInterval.last (n + m) : ℝ) ≤ (n : ℝ) then
    familyCompOfLe h (α (MooreInterval.leftProj n m (MooreInterval.last (n + m))))
  else
    familyCompOfNotLe h (β (MooreInterval.rightProj n m (MooreInterval.last (n + m))))

/-- Dependent concatenation `· : PathP_n Y₀ a b₀ → PathP_m Y₁ b₁ c → PathP_{n+m} (Y₀ · Y₁) a' c'`
along matching ambient seam values `val (last n) b₀ = val (zero m) b₁`. -/
def comp {E : Type u} [TopologicalSpace E]
    {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    [HasAmbientSpace (MooreInterval n) Y₀ E] [HasAmbientSpace (MooreInterval m) Y₁ E]
    {a : Y₀ (MooreInterval.zero n)} {b₀ : Y₀ (MooreInterval.last n)}
    {b₁ : Y₁ (MooreInterval.zero m)} {c : Y₁ (MooreInterval.last m)}
    (α : MoorePathP n Y₀ a b₀) (β : MoorePathP m Y₁ b₁ c)
    (hseam : HasAmbientSpace.val (MooreInterval.last n) b₀ =
      HasAmbientSpace.val (MooreInterval.zero m) b₁) :
    MoorePathP (n + m) (familyComp Y₀ Y₁)
      (familyCompZero Y₀ Y₁ a) (familyCompLast α β) where
  toFun t :=
    if h : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h (α (MooreInterval.leftProj n m t))
    else familyCompOfNotLe h (β (MooreInterval.rightProj n m t))
  continuous_ambient := by
    have heq : (fun t : MooreInterval (n + m) ↦
        HasAmbientSpace.val (Y := familyComp Y₀ Y₁) t
          (if h : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h (α (MooreInterval.leftProj n m t))
           else familyCompOfNotLe h (β (MooreInterval.rightProj n m t)))) =
        fun t : MooreInterval (n + m) ↦
          if (t : ℝ) ≤ (n : ℝ) then α.ambientMap (MooreInterval.leftProj n m t)
          else β.ambientMap (MooreInterval.rightProj n m t) := by
      funext t
      change (if h : (t : ℝ) ≤ (n : ℝ) then
          HasAmbientSpace.val (MooreInterval.leftProj n m t)
            ((familyCompOfLe h).symm
              (if h' : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h' (α (MooreInterval.leftProj n m t))
               else familyCompOfNotLe h' (β (MooreInterval.rightProj n m t))))
        else
          HasAmbientSpace.val (MooreInterval.rightProj n m t)
            ((familyCompOfNotLe h).symm
              (if h' : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h' (α (MooreInterval.leftProj n m t))
               else familyCompOfNotLe h' (β (MooreInterval.rightProj n m t))))) = _
      split_ifs with h <;> simp [ambientMap]
    rw [heq]
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      MooreInterval.continuous_coe continuous_const ?_
    intro t ht
    have htn : (t : ℝ) = (n : ℝ) := ht
    rw [MooreInterval.leftProj_of_ge htn.ge, MooreInterval.rightProj_of_le htn.le,
      ambientMap_apply, ambientMap_apply, apply_last, apply_zero, hseam]
  source_eq := by
    apply HasAmbientSpace.val_injective (MooreInterval.zero (n + m))
    have hz : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) := by simp
    change (if h : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) then
        HasAmbientSpace.val (MooreInterval.leftProj n m (MooreInterval.zero (n + m)))
          ((familyCompOfLe h).symm
            (if h' : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) then
              familyCompOfLe h' (α (MooreInterval.leftProj n m (MooreInterval.zero (n + m))))
             else familyCompOfNotLe h'
              (β (MooreInterval.rightProj n m (MooreInterval.zero (n + m))))))
      else _) =
      (if h : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) then
        HasAmbientSpace.val (MooreInterval.leftProj n m (MooreInterval.zero (n + m)))
          ((familyCompOfLe h).symm
            (familyCompOfLe hz ((MooreInterval.leftProj_zero n m).symm ▸ a)))
      else _)
    rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    simp only [Equiv.symm_apply_apply, HasAmbientSpace.val_eq_rec]
    rw [MooreInterval.leftProj_zero, α.apply_zero]
  target_eq := rfl

/-- Pointwise ambient evaluation of a dependent concatenation `α.comp β hseam`. -/
@[grind =] theorem ambientMap_comp_apply {E : Type u} [TopologicalSpace E]
    {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    [HasAmbientSpace (MooreInterval n) Y₀ E] [HasAmbientSpace (MooreInterval m) Y₁ E]
    {a : Y₀ (MooreInterval.zero n)} {b₀ : Y₀ (MooreInterval.last n)}
    {b₁ : Y₁ (MooreInterval.zero m)} {c : Y₁ (MooreInterval.last m)}
    (α : MoorePathP n Y₀ a b₀) (β : MoorePathP m Y₁ b₁ c)
    (hseam : HasAmbientSpace.val (MooreInterval.last n) b₀ =
      HasAmbientSpace.val (MooreInterval.zero m) b₁)
    (t : MooreInterval (n + m)) :
    (α.comp β hseam).ambientMap t =
      if (t : ℝ) ≤ (n : ℝ) then α.ambientMap (MooreInterval.leftProj n m t)
      else β.ambientMap (MooreInterval.rightProj n m t) := by
  rw [ambientMap_apply]
  change (if h : (t : ℝ) ≤ (n : ℝ) then
      HasAmbientSpace.val (MooreInterval.leftProj n m t)
        ((familyCompOfLe h).symm
          (if h' : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h' (α (MooreInterval.leftProj n m t))
           else familyCompOfNotLe h' (β (MooreInterval.rightProj n m t))))
    else
      HasAmbientSpace.val (MooreInterval.rightProj n m t)
        ((familyCompOfNotLe h).symm
          (if h' : (t : ℝ) ≤ (n : ℝ) then familyCompOfLe h' (α (MooreInterval.leftProj n m t))
           else familyCompOfNotLe h' (β (MooreInterval.rightProj n m t))))) = _
  split_ifs with h <;> simp [ambientMap]

/-- Pointwise associativity of dependent Moore path concatenation in the ambient space `E`. -/
theorem ambientMap_comp_assoc_apply {E : Type u} [TopologicalSpace E]
    {Y₀ : MooreInterval n → Type u} {Y₁ : MooreInterval m → Type u}
    {Y₂ : MooreInterval k → Type u}
    [HasAmbientSpace (MooreInterval n) Y₀ E] [HasAmbientSpace (MooreInterval m) Y₁ E]
    [HasAmbientSpace (MooreInterval k) Y₂ E]
    {a : Y₀ (MooreInterval.zero n)} {b₀ : Y₀ (MooreInterval.last n)}
    {b₁ : Y₁ (MooreInterval.zero m)} {c₁ : Y₁ (MooreInterval.last m)}
    {c₂ : Y₂ (MooreInterval.zero k)} {d : Y₂ (MooreInterval.last k)}
    (α : MoorePathP n Y₀ a b₀) (β : MoorePathP m Y₁ b₁ c₁) (γ : MoorePathP k Y₂ c₂ d)
    (h₁ : HasAmbientSpace.val (MooreInterval.last n) b₀ =
      HasAmbientSpace.val (MooreInterval.zero m) b₁)
    (h₂ : HasAmbientSpace.val (MooreInterval.last m) c₁ =
      HasAmbientSpace.val (MooreInterval.zero k) c₂)
    (h₁₂ : HasAmbientSpace.val (MooreInterval.last (n + m)) (familyCompLast α β) =
      HasAmbientSpace.val (MooreInterval.zero k) c₂)
    (h₀₁ : HasAmbientSpace.val (MooreInterval.last n) b₀ =
      HasAmbientSpace.val (MooreInterval.zero (m + k)) (familyCompZero Y₁ Y₂ b₁))
    (t₁ : MooreInterval ((n + m) + k)) (t₂ : MooreInterval (n + (m + k)))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    ((α.comp β h₁).comp γ h₁₂).ambientMap t₁ =
      (α.comp (β.comp γ h₂) h₀₁).ambientMap t₂ := by
  let p₀ : MooreCubePath n E (HasAmbientSpace.val _ a) (HasAmbientSpace.val _ b₀) :=
    ⟨α.ambientMap, by simp, by simp⟩
  let p₁ : MooreCubePath m E (HasAmbientSpace.val _ b₀) (HasAmbientSpace.val _ c₁) :=
    ⟨β.ambientMap, by simp [h₁], by simp⟩
  let p₂ : MooreCubePath k E (HasAmbientSpace.val _ c₁) (HasAmbientSpace.val _ d) :=
    ⟨γ.ambientMap, by simp [h₂], by simp⟩
  have hL : ((α.comp β h₁).comp γ h₁₂).ambientMap t₁ = (p₀.comp p₁).comp p₂ t₁ := by
    simp only [ambientMap_comp_apply, MooreCubePath.comp_def]; split_ifs <;> rfl
  have hR : (α.comp (β.comp γ h₂) h₀₁).ambientMap t₂ = p₀.comp (p₁.comp p₂) t₂ := by
    simp only [ambientMap_comp_apply, MooreCubePath.comp_def]; split_ifs <;> rfl
  rw [hL, hR]
  exact MooreCubePath.comp_assoc_apply p₀ p₁ p₂ t₁ t₂ ht

/-- Concatenating two dependent Moore paths `α` on `[0, n]` and `β` on `[n, n + m]` directly into
`MoorePathP (n + m) Y a c` over a given family `Y : MooreInterval (n + m) → Type u` when their
ambient values match at the endpoints and seam. -/
def compOver {E : Type u} [TopologicalSpace E] (Y : MooreInterval (n + m) → Type u)
    [HasAmbientSpace (MooreInterval (n + m)) Y E]
    {a : Y (MooreInterval.zero (n + m))} {c : Y (MooreInterval.last (n + m))}
    {a₀ : Y (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : Y (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : Y (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : Y (MooreInterval.inr n m (MooreInterval.last m))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.inl n m t)) a₀ b₀)
    (β : MoorePathP m (fun t ↦ Y (MooreInterval.inr n m t)) b₁ c₁)
    (ha : HasAmbientSpace.val _ a₀ = HasAmbientSpace.val _ a)
    (hseam : HasAmbientSpace.val _ b₀ = HasAmbientSpace.val _ b₁)
    (hc : HasAmbientSpace.val _ c₁ = HasAmbientSpace.val _ c) :
    MoorePathP (n + m) Y a c where
  toFun t :=
    if h : (t : ℝ) ≤ (n : ℝ) then
      (MooreInterval.ext (by simp [min_eq_left h]) :
        MooreInterval.inl n m (MooreInterval.leftProj n m t) = t) ▸
        α (MooreInterval.leftProj n m t)
    else
      (MooreInterval.ext (by
        have hge : (n : ℝ) ≤ (t : ℝ) := le_of_not_ge h
        rw [MooreInterval.coe_inr, MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 hge)]
        ring) : MooreInterval.inr n m (MooreInterval.rightProj n m t) = t) ▸
        β (MooreInterval.rightProj n m t)
  continuous_ambient := by
    have heq : (fun t : MooreInterval (n + m) ↦ HasAmbientSpace.val t
        (if h : (t : ℝ) ≤ (n : ℝ) then
          (MooreInterval.ext (by simp [min_eq_left h]) :
            MooreInterval.inl n m (MooreInterval.leftProj n m t) = t) ▸
            α (MooreInterval.leftProj n m t)
        else
          (MooreInterval.ext (by
            have hge : (n : ℝ) ≤ (t : ℝ) := le_of_not_ge h
            rw [MooreInterval.coe_inr, MooreInterval.coe_rightProj,
              max_eq_left (sub_nonneg.2 hge)]
            ring) : MooreInterval.inr n m (MooreInterval.rightProj n m t) = t) ▸
            β (MooreInterval.rightProj n m t))) =
        fun t : MooreInterval (n + m) ↦
          if (t : ℝ) ≤ (n : ℝ) then α.ambientMap (MooreInterval.leftProj n m t)
          else β.ambientMap (MooreInterval.rightProj n m t) := by
      funext t; split_ifs <;> exact HasAmbientSpace.val_eq_rec _ _
    rw [heq]
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      MooreInterval.continuous_coe continuous_const ?_
    intro t ht
    have htn : (t : ℝ) = (n : ℝ) := ht
    rw [MooreInterval.leftProj_of_ge htn.ge, MooreInterval.rightProj_of_le htn.le,
      ambientMap_apply, ambientMap_apply, apply_last, apply_zero]
    exact hseam
  source_eq := by
    apply HasAmbientSpace.val_injective (MooreInterval.zero (n + m))
    have hz : (MooreInterval.zero (n + m) : ℝ) ≤ (n : ℝ) := by simp
    rw [dite_eq_left hz, HasAmbientSpace.val_eq_rec]
    have hlz : MooreInterval.leftProj n m (MooreInterval.zero (n + m)) = MooreInterval.zero n :=
      MooreInterval.leftProj_zero n m
    rw [hlz]
    change HasAmbientSpace.val (MooreInterval.inl n m (MooreInterval.zero n))
      (α (MooreInterval.zero n)) = _
    rw [α.apply_zero, ha]
  target_eq := by
    apply HasAmbientSpace.val_injective (MooreInterval.last (n + m))
    split_ifs with h
    · rw [HasAmbientSpace.val_eq_rec]
      have hm0 : m = 0 := by
        have h' : ((n + m : ℕ) : ℝ) ≤ (n : ℝ) := by simpa using h
        have h'' : n + m ≤ n := by exact_mod_cast h'
        omega
      subst hm0
      have hl : MooreInterval.leftProj n 0 (MooreInterval.last (n + 0)) = MooreInterval.last n :=
        MooreInterval.leftProj_of_ge (by simp)
      rw [hl]
      change HasAmbientSpace.val (MooreInterval.inl n 0 (MooreInterval.last n))
        (α (MooreInterval.last n)) = _
      rw [α.apply_last, hseam]
      have hb0 : β.ambientMap (MooreInterval.zero 0) =
          HasAmbientSpace.val (MooreInterval.inr n 0 (MooreInterval.zero 0)) b₁ := by
        rw [ambientMap_apply, β.apply_zero]; rfl
      have hb1 : β.ambientMap (MooreInterval.last 0) =
          HasAmbientSpace.val (MooreInterval.inr n 0 (MooreInterval.last 0)) c₁ := by
        rw [ambientMap_apply, β.apply_last]; rfl
      have h01 : MooreInterval.zero 0 = MooreInterval.last 0 := Subsingleton.elim _ _
      rw [← hb0, h01, hb1, hc]
    · rw [HasAmbientSpace.val_eq_rec, MooreInterval.rightProj_last, β.apply_last, hc]

/-- Pointwise ambient evaluation of `compOver Y α β ha hseam hc`. -/
@[grind =] theorem ambientMap_compOver_apply {E : Type u} [TopologicalSpace E]
    (Y : MooreInterval (n + m) → Type u) [HasAmbientSpace (MooreInterval (n + m)) Y E]
    {a : Y (MooreInterval.zero (n + m))} {c : Y (MooreInterval.last (n + m))}
    {a₀ : Y (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : Y (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : Y (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : Y (MooreInterval.inr n m (MooreInterval.last m))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.inl n m t)) a₀ b₀)
    (β : MoorePathP m (fun t ↦ Y (MooreInterval.inr n m t)) b₁ c₁)
    (ha : HasAmbientSpace.val _ a₀ = HasAmbientSpace.val _ a)
    (hseam : HasAmbientSpace.val _ b₀ = HasAmbientSpace.val _ b₁)
    (hc : HasAmbientSpace.val _ c₁ = HasAmbientSpace.val _ c)
    (t : MooreInterval (n + m)) :
    (compOver Y α β ha hseam hc).ambientMap t =
      if (t : ℝ) ≤ (n : ℝ) then α.ambientMap (MooreInterval.leftProj n m t)
      else β.ambientMap (MooreInterval.rightProj n m t) := by
  rw [ambientMap_apply]
  change HasAmbientSpace.val t (if h : (t : ℝ) ≤ (n : ℝ) then _ else _) = _
  split_ifs <;> exact HasAmbientSpace.val_eq_rec _ _

/-- Pointwise ambient evaluation of `compOver` on the first half `t ≤ n`. -/
theorem ambientMap_compOver_of_le {E : Type u} [TopologicalSpace E]
    (Y : MooreInterval (n + m) → Type u) [HasAmbientSpace (MooreInterval (n + m)) Y E]
    {a : Y (MooreInterval.zero (n + m))} {c : Y (MooreInterval.last (n + m))}
    {a₀ : Y (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : Y (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : Y (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : Y (MooreInterval.inr n m (MooreInterval.last m))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.inl n m t)) a₀ b₀)
    (β : MoorePathP m (fun t ↦ Y (MooreInterval.inr n m t)) b₁ c₁)
    (ha : HasAmbientSpace.val _ a₀ = HasAmbientSpace.val _ a)
    (hseam : HasAmbientSpace.val _ b₀ = HasAmbientSpace.val _ b₁)
    (hc : HasAmbientSpace.val _ c₁ = HasAmbientSpace.val _ c)
    {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    (compOver Y α β ha hseam hc).ambientMap t = α.ambientMap (MooreInterval.leftProj n m t) := by
  rw [ambientMap_compOver_apply, ite_eq_left ht]

/-- Pointwise ambient evaluation of `compOver` on the second half `n ≤ t`. -/
theorem ambientMap_compOver_of_ge {E : Type u} [TopologicalSpace E]
    (Y : MooreInterval (n + m) → Type u) [HasAmbientSpace (MooreInterval (n + m)) Y E]
    {a : Y (MooreInterval.zero (n + m))} {c : Y (MooreInterval.last (n + m))}
    {a₀ : Y (MooreInterval.inl n m (MooreInterval.zero n))}
    {b₀ : Y (MooreInterval.inl n m (MooreInterval.last n))}
    {b₁ : Y (MooreInterval.inr n m (MooreInterval.zero m))}
    {c₁ : Y (MooreInterval.inr n m (MooreInterval.last m))}
    (α : MoorePathP n (fun t ↦ Y (MooreInterval.inl n m t)) a₀ b₀)
    (β : MoorePathP m (fun t ↦ Y (MooreInterval.inr n m t)) b₁ c₁)
    (ha : HasAmbientSpace.val _ a₀ = HasAmbientSpace.val _ a)
    (hseam : HasAmbientSpace.val _ b₀ = HasAmbientSpace.val _ b₁)
    (hc : HasAmbientSpace.val _ c₁ = HasAmbientSpace.val _ c)
    {t : MooreInterval (n + m)} (ht : (n : ℝ) ≤ (t : ℝ)) :
    (compOver Y α β ha hseam hc).ambientMap t = β.ambientMap (MooreInterval.rightProj n m t) := by
  rw [ambientMap_compOver_apply]
  split_ifs with h
  · rw [MooreInterval.leftProj_of_ge ht, MooreInterval.rightProj_of_le h,
      ambientMap_apply, ambientMap_apply, apply_last, apply_zero]
    exact hseam
  · rfl

end Operations

end MoorePathP

end

end Papers.arxiv_2407_10891
