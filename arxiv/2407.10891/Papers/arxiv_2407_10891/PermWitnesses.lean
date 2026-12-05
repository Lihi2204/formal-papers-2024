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

public import Papers.arxiv_2407_10891.PermFive

/-!
# Weak Associator, Base-Path Discrepancy Counterexamples, and Intended-Domain Witnesses

Formalizes the weak-associator construction `weakMulDeriv`, the syntactic path algebra
`WeakPathExpr` with denotational evaluation `WeakPathExpr.eval` and associator counter
`WeakPathExpr.assocCount`, counterexamples to the printed base path in `\label{eq:dep-assoc}`
(`depAssoc_printed_base_ne`, `depAssoc_printed_base_ne_leftProj`), the sharp repaired dependent
associator `WeakDepAssoc` with its 14-associator boundary count (`weakDepAssoc_boundary_count`),
and intended-domain witnesses for arbitrary commutative topological semigroups and the
non-commutative strictly associative semigroup `(ℝ, fun x _ ↦ x)`, from Part II of Kolomatskaia,
*You Wouldn't Permutahedron* (`arXiv:2407.10891`).

## Main declarations

* `WeakAssociator`, `WeakAssociator.ofStrict`: homotopy-associative multiplication and strict
  instance.
* `WeakPathExpr`, `WeakPathExpr.eval`, `WeakPathExpr.assocCount`: syntactic path expressions over
  `MooreCubePath`, `assoc`/`assocInv`, concatenation, and whiskering, with denotational evaluation
  and associator counting.
* `weakMulDeriv`, `weakMulDerivExpr`, `eval_weakMulDerivExpr`, `assocCount_weakMulDerivExpr`:
  five-factor dependent multiplication and its path-algebra expression.
* `weakDepAssocLine`, `weakDepAssocLHS`, `weakDepAssocRHS`, `WeakDepAssoc`,
  `weakDepAssocLHSExpr`, `weakDepAssocRHSExpr`, `weakDepAssocTopExpr`, `weakDepAssocBotExpr`,
  `weakDepAssocLHS_eq_eval`, `weakDepAssocRHS_eq_eval`, `weakDepAssocLHSExpr_eval_eq`,
  `weakDepAssocRHSExpr_eval_eq`, `weakDepAssocTopExpr_eval_eq`, `weakDepAssocBotExpr_eval_eq`,
  `weakDepAssoc_boundary_count`: sharp repaired dependent associator, its four boundary rectangle
  expressions, edge-evaluation identities, and verified `6 + 6 + 1 + 1 = 14` associator count.
* `depAssoc_printed_base_ne`, `depAssoc_printed_base_ne_leftProj`: counterexamples showing the
  printed base path `a A B C` in `\label{eq:dep-assoc}` has mismatched fiber endpoints.
* `commPerm1`–`commPerm4`, `commWeakDepAssoc`: witnesses for `[CommSemigroup X] [ContinuousMul X]`.
* `leftProjMul`, `leftProjMul_not_comm`, `leftProjPerm1`–`leftProjPerm4`, `leftProjPerm1_nonconst`,
  `leftProjWeakDepAssoc`: non-constant, non-commutative witnesses on `(ℝ, fun x _ ↦ x)`.

## Source correspondence

* Part II (`main.tex`, lines 661–684): `WeakAssociator`, `WeakPathExpr`, `weakMulDeriv`,
  `weakMulDerivExpr`, `WeakDepAssoc`, `weakDepAssoc_boundary_count`.

## Formalization notes

* Part II (`main.tex`, line 675): printed base path `a A B C i` instead of
  `a B C D i`; disproved in `depAssoc_printed_base_ne` and `depAssoc_printed_base_ne_leftProj`, and
  repaired in `WeakDepAssoc`.
-/

namespace Papers.arxiv_2407_10891

universe u

public noncomputable section

open scoped Topology

/-! ### Weak Associator, `weakMulDeriv`, Base-Path Discrepancy, and Sharp Repair -/

/-- A jointly continuous multiplication `μ : X → X → X` equipped with a continuous homotopy
associator `a x y z : Path₁ X (μ x (μ y z)) (μ (μ x y) z)` (`main.tex`, lines 663–665). -/
structure WeakAssociator (X : Type u) [TopologicalSpace X] (μ : X → X → X) where
  /-- Joint continuity of `μ`. -/
  continuous_uncurry : Continuous (Function.uncurry μ)
  /-- Homotopy associator path from `μ x (μ y z)` to `μ (μ x y) z`. -/
  assoc : ∀ x y z : X, MooreCubePath 1 X (μ x (μ y z)) (μ (μ x y) z)
  /-- Joint continuity of the associator in `(x, y, z, t)`. -/
  continuous_assoc : Continuous fun p : (X × X × X) × MooreInterval 1 ↦
    assoc p.1.1 p.1.2.1 p.1.2.2 p.2

/-- Every strictly associative topological multiplication induces a canonical constant
`WeakAssociator`. -/
def WeakAssociator.ofStrict {X : Type u} [TopologicalSpace X] (μ : X → X → X)
    [IsStrictlyAssociativeMul X μ] : WeakAssociator X μ where
  continuous_uncurry := IsStrictlyAssociativeMul.continuous_uncurry
  assoc x y z :=
    MooreCubePath.cast rfl rfl (IsStrictlyAssociativeMul.assoc x y z).symm
      (MooreCubePath.const 1 (μ x (μ y z)))
  continuous_assoc :=
    (IsStrictlyAssociativeMul.continuous_uncurry.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (IsStrictlyAssociativeMul.continuous_uncurry.comp
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).congr fun p ↦ by
      change Function.uncurry μ (p.1.1, Function.uncurry μ (p.1.2.1, p.1.2.2)) = _
      rw [MooreCubePath.cast_apply, MooreCubePath.const_apply]; rfl

@[simp, grind =] theorem WeakAssociator.ofStrict_assoc_apply {X : Type u} [TopologicalSpace X]
    (μ : X → X → X) [IsStrictlyAssociativeMul X μ] (x y z : X) (t : MooreInterval 1) :
    (WeakAssociator.ofStrict μ).assoc x y z t = μ x (μ y z) := by
  change (MooreCubePath.cast rfl rfl _ (MooreCubePath.const 1 (μ x (μ y z)))) t = _; simp

/-- Syntactic path-algebra expressions over cubical Moore paths, associators `assoc`/`assocInv`,
concatenation, and whiskering by `μ`. -/
inductive WeakPathExpr (X : Type u) [TopologicalSpace X] (μ : X → X → X) :
    ℕ → X → X → Type u where
  /-- Embedded cubical Moore path atom. -/
  | atom {n : ℕ} {x y : X} (p : MooreCubePath n X x y) : WeakPathExpr X μ n x y
  /-- Forward associator `μ x (μ y z) → μ (μ x y) z`. -/
  | assoc (x y z : X) : WeakPathExpr X μ 1 (μ x (μ y z)) (μ (μ x y) z)
  /-- Inverse associator `μ (μ x y) z → μ x (μ y z)`. -/
  | assocInv (x y z : X) : WeakPathExpr X μ 1 (μ (μ x y) z) (μ x (μ y z))
  /-- Path concatenation. -/
  | comp {n m : ℕ} {x y z : X} :
      WeakPathExpr X μ n x y → WeakPathExpr X μ m y z → WeakPathExpr X μ (n + m) x z
  /-- Left whiskering `a · -`. -/
  | whiskerLeft {n : ℕ} (a : X) {b c : X} :
      WeakPathExpr X μ n b c → WeakPathExpr X μ n (μ a b) (μ a c)
  /-- Right whiskering `- · c`. -/
  | whiskerRight {n : ℕ} {a b : X} (c : X) :
      WeakPathExpr X μ n a b → WeakPathExpr X μ n (μ a c) (μ b c)

namespace WeakPathExpr

/-- Denotational evaluation of a syntactic `WeakPathExpr` under a weak associator
`W : WeakAssociator X μ`. -/
def eval {X : Type u} [TopologicalSpace X] {μ : X → X → X} (W : WeakAssociator X μ) :
    ∀ {n : ℕ} {x y : X}, WeakPathExpr X μ n x y → MooreCubePath n X x y
  | _, _, _, .atom p => p
  | _, _, _, .assoc x y z => W.assoc x y z
  | _, _, _, .assocInv x y z => (W.assoc x y z).symm
  | _, _, _, .comp e₁ e₂ => (eval W e₁).comp (eval W e₂)
  | _, _, _, .whiskerLeft a e =>
      MooreCubePath.whiskerLeft μ W.continuous_uncurry a (eval W e)
  | _, _, _, .whiskerRight c e =>
      MooreCubePath.whiskerRight μ W.continuous_uncurry (eval W e) c

@[simp] theorem eval_atom {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) {n : ℕ} {x y : X} (p : MooreCubePath n X x y) :
    (WeakPathExpr.atom p : WeakPathExpr X μ n x y).eval W = p := by rfl

@[simp] theorem eval_assoc {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) (x y z : X) :
    (WeakPathExpr.assoc x y z : WeakPathExpr X μ 1 _ _).eval W = W.assoc x y z := by rfl

@[simp] theorem eval_assocInv {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) (x y z : X) :
    (WeakPathExpr.assocInv x y z : WeakPathExpr X μ 1 _ _).eval W = (W.assoc x y z).symm := by rfl

@[simp] theorem eval_comp {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) {n m : ℕ} {x y z : X}
    (e₁ : WeakPathExpr X μ n x y) (e₂ : WeakPathExpr X μ m y z) :
    (e₁.comp e₂).eval W = (e₁.eval W).comp (e₂.eval W) := by rfl

@[simp] theorem eval_whiskerLeft {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) {n : ℕ} (a : X) {b c : X} (e : WeakPathExpr X μ n b c) :
    (WeakPathExpr.whiskerLeft a e).eval W =
      MooreCubePath.whiskerLeft μ W.continuous_uncurry a (e.eval W) := by rfl

@[simp] theorem eval_whiskerRight {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (W : WeakAssociator X μ) {n : ℕ} {a b : X} (c : X) (e : WeakPathExpr X μ n a b) :
    (WeakPathExpr.whiskerRight c e).eval W =
      MooreCubePath.whiskerRight μ W.continuous_uncurry (e.eval W) c := by rfl

/-- Syntactic count of associator (`assoc` and `assocInv`) operations in a `WeakPathExpr`. -/
def assocCount {X : Type u} [TopologicalSpace X] {μ : X → X → X} :
    ∀ {n : ℕ} {x y : X}, WeakPathExpr X μ n x y → ℕ
  | _, _, _, .atom _ => 0
  | _, _, _, .assoc _ _ _ => 1
  | _, _, _, .assocInv _ _ _ => 1
  | _, _, _, .comp e₁ e₂ => assocCount e₁ + assocCount e₂
  | _, _, _, .whiskerLeft _ e => assocCount e
  | _, _, _, .whiskerRight _ e => assocCount e

@[simp] theorem assocCount_atom {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    {n : ℕ} {x y : X} (p : MooreCubePath n X x y) :
    (WeakPathExpr.atom p : WeakPathExpr X μ n x y).assocCount = 0 := by rfl

@[simp] theorem assocCount_assoc {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (x y z : X) :
    (WeakPathExpr.assoc x y z : WeakPathExpr X μ 1 (μ x (μ y z)) (μ (μ x y) z)).assocCount =
      1 := by rfl

@[simp] theorem assocCount_assocInv {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    (x y z : X) :
    (WeakPathExpr.assocInv x y z : WeakPathExpr X μ 1 (μ (μ x y) z) (μ x (μ y z))).assocCount =
      1 := by rfl

@[simp] theorem assocCount_comp {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    {n m : ℕ} {x y z : X} (e₁ : WeakPathExpr X μ n x y) (e₂ : WeakPathExpr X μ m y z) :
    (e₁.comp e₂).assocCount = e₁.assocCount + e₂.assocCount := by rfl

@[simp] theorem assocCount_whiskerLeft {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    {n : ℕ} (a : X) {b c : X} (e : WeakPathExpr X μ n b c) :
    (WeakPathExpr.whiskerLeft a e).assocCount = e.assocCount := by rfl

@[simp] theorem assocCount_whiskerRight {X : Type u} [TopologicalSpace X] {μ : X → X → X}
    {n : ℕ} {a b : X} (c : X) (e : WeakPathExpr X μ n a b) :
    (WeakPathExpr.whiskerRight c e).assocCount = e.assocCount := by rfl

end WeakPathExpr

section WeakAssocSection

variable {X : Type u} [TopologicalSpace X]

/-- Five-factor dependent multiplication `μ'` under a weak associator `W` (`main.tex`, line 669):
`(a A B C) · (λ i. μ (AB i) C) · (a B A C)⁻¹ · (λ i. μ B (AC i)) · (a B C A)`.
It contains 3 associator factors and has length `1 + nB + 1 + nC + 1`. -/
def weakMulDeriv {nB nC : ℕ} {μ : X → X → X} (W : WeakAssociator X μ)
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A)) :
    MooreCubePath ((((1 + nB) + 1) + nC) + 1) X (μ A (μ B C)) (μ (μ B C) A) :=
  ((((W.assoc A B C).comp (MooreCubePath.whiskerRight μ W.continuous_uncurry AB C)).comp
    (W.assoc B A C).symm).comp
      (MooreCubePath.whiskerLeft μ W.continuous_uncurry B AC)).comp (W.assoc B C A)

/-- Syntactic path-algebra expression for the five-factor dependent multiplication `μ'`
(`main.tex`, line 669), matching `weakMulDeriv` term-for-term. -/
def weakMulDerivExpr {nB nC : ℕ} (μ : X → X → X) (A B : X)
    (tAB : WeakPathExpr X μ nB (μ A B) (μ B A))
    (C : X) (tAC : WeakPathExpr X μ nC (μ A C) (μ C A)) :
    WeakPathExpr X μ ((((1 + nB) + 1) + nC) + 1) (μ A (μ B C)) (μ (μ B C) A) :=
  ((((WeakPathExpr.assoc A B C).comp (WeakPathExpr.whiskerRight C tAB)).comp
    (WeakPathExpr.assocInv B A C)).comp
      (WeakPathExpr.whiskerLeft B tAC)).comp (WeakPathExpr.assoc B C A)

@[simp] theorem eval_weakMulDerivExpr {nB nC : ℕ} {μ : X → X → X} (W : WeakAssociator X μ)
    (A B : X) (tAB : WeakPathExpr X μ nB (μ A B) (μ B A))
    (C : X) (tAC : WeakPathExpr X μ nC (μ A C) (μ C A)) :
    (weakMulDerivExpr μ A B tAB C tAC).eval W =
      weakMulDeriv W A B (tAB.eval W) C (tAC.eval W) := by rfl

@[simp] theorem assocCount_weakMulDerivExpr {nB nC : ℕ} (μ : X → X → X) (A B : X)
    (tAB : WeakPathExpr X μ nB (μ A B) (μ B A))
    (C : X) (tAC : WeakPathExpr X μ nC (μ A C) (μ C A)) :
    (weakMulDerivExpr μ A B tAB C tAC).assocCount = 3 + tAB.assocCount + tAC.assocCount := by
  simp [weakMulDerivExpr]; omega

/-- Fiber family `λ i. Path_{nB + nC + nD + 6} X (μ A (a B C D i)) (μ (a B C D i) A)` for the
repaired dependent associator `WeakDepAssoc` over the true base path `a B C D` (repairing the
printed `a A B C` in `\label{eq:dep-assoc}`, `main.tex`, line 675). -/
abbrev weakDepAssocLine {nB nC nD : ℕ} {μ : X → X → X} (W : WeakAssociator X μ) (A B C D : X)
    (i : MooreInterval 1) : Type u :=
  MooreCubePath (nB + nC + nD + 6) X (μ A (W.assoc B C D i)) (μ (W.assoc B C D i) A)

/-- Left endpoint of `WeakDepAssoc`: `μ' B AB (μ C D) (μ' C AC D AD)`, cast to length
`nB + nC + nD + 6` (`main.tex`, line 676). -/
def weakDepAssocLHS {nB nC nD : ℕ} {μ : X → X → X} (W : WeakAssociator X μ)
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    weakDepAssocLine (nB := nB) (nC := nC) (nD := nD) W A B C D (MooreInterval.zero 1) :=
  MooreCubePath.cast (by omega)
    (congrArg (μ A) (W.assoc B C D).apply_zero.symm)
    (congrArg (fun x ↦ μ x A) (W.assoc B C D).apply_zero.symm)
    (weakMulDeriv W A B AB (μ C D) (weakMulDeriv W A C AC D AD))

/-- Right endpoint of `WeakDepAssoc`: `μ' (μ B C) (μ' B AB C AC) D AD`, cast to length
`nB + nC + nD + 6` (`main.tex`, line 677). -/
def weakDepAssocRHS {nB nC nD : ℕ} {μ : X → X → X} (W : WeakAssociator X μ)
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    weakDepAssocLine (nB := nB) (nC := nC) (nD := nD) W A B C D (MooreInterval.last 1) :=
  MooreCubePath.cast (by omega)
    (congrArg (μ A) (W.assoc B C D).apply_last.symm)
    (congrArg (fun x ↦ μ x A) (W.assoc B C D).apply_last.symm)
    (weakMulDeriv W A (μ B C) (weakMulDeriv W A B AB C AC) D AD)

end WeakAssocSection

/-- Sharp repair of the dependent associator `a'` from equation `\label{eq:dep-assoc}`
(`main.tex`, lines 672–681): a dependent Moore path over the true base path `a B C D` (instead of
the misprinted `a A B C`) connecting `μ' B AB (μ C D) (μ' C AC D AD)` and
`μ' (μ B C) (μ' B AB C AC) D AD`. -/
abbrev WeakDepAssoc {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ} {μ : X → X → X}
    (W : WeakAssociator X μ) (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) : Type u :=
  MoorePathP 1 (weakDepAssocLine (nB := nB) (nC := nC) (nD := nD) W A B C D)
    (weakDepAssocLHS W A B AB C AC D AD) (weakDepAssocRHS W A B AB C AC D AD)

/-- Syntactic path expression for the left (`i = 0`) boundary edge `weakDepAssocLHS` of
`WeakDepAssoc` (`main.tex`, line 676). -/
def weakDepAssocLHSExpr {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ} (μ : X → X → X)
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    WeakPathExpr X μ ((((1 + nB) + 1) + ((((1 + nC) + 1) + nD) + 1)) + 1)
      (μ A (μ B (μ C D))) (μ (μ B (μ C D)) A) :=
  weakMulDerivExpr μ A B (.atom AB) (μ C D) (weakMulDerivExpr μ A C (.atom AC) D (.atom AD))

/-- Syntactic path expression for the right (`i = 1`) boundary edge `weakDepAssocRHS` of
`WeakDepAssoc` (`main.tex`, line 677). -/
def weakDepAssocRHSExpr {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ} (μ : X → X → X)
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    WeakPathExpr X μ ((((1 + ((((1 + nB) + 1) + nC) + 1)) + 1) + nD) + 1)
      (μ A (μ (μ B C) D)) (μ (μ (μ B C) D) A) :=
  weakMulDerivExpr μ A (μ B C) (weakMulDerivExpr μ A B (.atom AB) C (.atom AC)) D (.atom AD)

/-- Syntactic path expression for the top (`t = 0`) boundary edge `i ↦ μ A (a B C D i)` of
`WeakDepAssoc` (`main.tex`, lines 675, 682). -/
def weakDepAssocTopExpr {X : Type u} [TopologicalSpace X] (μ : X → X → X) (A B C D : X) :
    WeakPathExpr X μ 1 (μ A (μ B (μ C D))) (μ A (μ (μ B C) D)) :=
  WeakPathExpr.whiskerLeft A (.assoc B C D)

/-- Syntactic path expression for the bottom (`t = last`) boundary edge `i ↦ μ (a B C D i) A`
of `WeakDepAssoc` (`main.tex`, lines 675, 682). -/
def weakDepAssocBotExpr {X : Type u} [TopologicalSpace X] (μ : X → X → X) (A B C D : X) :
    WeakPathExpr X μ 1 (μ (μ B (μ C D)) A) (μ (μ (μ B C) D) A) :=
  WeakPathExpr.whiskerRight A (.assoc B C D)

/-- `weakDepAssocLHS` evaluates `weakDepAssocLHSExpr` under `W` up to the length-cast
reparametrization. -/
theorem weakDepAssocLHS_eq_eval {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} (W : WeakAssociator X μ) (A B : X)
    (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (t : MooreInterval (nB + nC + nD + 6)) :
    weakDepAssocLHS W A B AB C AC D AD t =
      (weakDepAssocLHSExpr μ A B AB C AC D AD).eval W
        (MooreInterval.castHomeomorph (by omega) t) := by
  simp only [weakDepAssocLHS, weakDepAssocLHSExpr, MooreCubePath.cast_apply,
    eval_weakMulDerivExpr, WeakPathExpr.eval_atom]

/-- `weakDepAssocRHS` evaluates `weakDepAssocRHSExpr` under `W` up to the length-cast
reparametrization. -/
theorem weakDepAssocRHS_eq_eval {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} (W : WeakAssociator X μ) (A B : X)
    (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (t : MooreInterval (nB + nC + nD + 6)) :
    weakDepAssocRHS W A B AB C AC D AD t =
      (weakDepAssocRHSExpr μ A B AB C AC D AD).eval W
        (MooreInterval.castHomeomorph (by omega) t) := by
  simp only [weakDepAssocRHS, weakDepAssocRHSExpr, MooreCubePath.cast_apply,
    eval_weakMulDerivExpr, WeakPathExpr.eval_atom]

/-- For any `p : WeakDepAssoc W A B AB C AC D AD`, the left boundary `p 0 t` equals the
evaluation of `weakDepAssocLHSExpr` under `W`. -/
theorem weakDepAssocLHSExpr_eval_eq {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} {W : WeakAssociator X μ} {A B : X}
    {AB : MooreCubePath nB X (μ A B) (μ B A)}
    {C : X} {AC : MooreCubePath nC X (μ A C) (μ C A)}
    {D : X} {AD : MooreCubePath nD X (μ A D) (μ D A)}
    (p : WeakDepAssoc W A B AB C AC D AD) (t : MooreInterval (nB + nC + nD + 6)) :
    p (MooreInterval.zero 1) t =
      (weakDepAssocLHSExpr μ A B AB C AC D AD).eval W
        (MooreInterval.castHomeomorph (by omega) t) := by
  rw [p.apply_zero]
  exact weakDepAssocLHS_eq_eval W A B AB C AC D AD t

/-- For any `p : WeakDepAssoc W A B AB C AC D AD`, the right boundary `p 1 t` equals the
evaluation of `weakDepAssocRHSExpr` under `W`. -/
theorem weakDepAssocRHSExpr_eval_eq {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} {W : WeakAssociator X μ} {A B : X}
    {AB : MooreCubePath nB X (μ A B) (μ B A)}
    {C : X} {AC : MooreCubePath nC X (μ A C) (μ C A)}
    {D : X} {AD : MooreCubePath nD X (μ A D) (μ D A)}
    (p : WeakDepAssoc W A B AB C AC D AD) (t : MooreInterval (nB + nC + nD + 6)) :
    p (MooreInterval.last 1) t =
      (weakDepAssocRHSExpr μ A B AB C AC D AD).eval W
        (MooreInterval.castHomeomorph (by omega) t) := by
  rw [p.apply_last]
  exact weakDepAssocRHS_eq_eval W A B AB C AC D AD t

/-- For any `p : WeakDepAssoc W A B AB C AC D AD`, the top boundary `p i 0` equals the
evaluation of `weakDepAssocTopExpr` under `W`. -/
theorem weakDepAssocTopExpr_eval_eq {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} {W : WeakAssociator X μ} {A B : X}
    {AB : MooreCubePath nB X (μ A B) (μ B A)}
    {C : X} {AC : MooreCubePath nC X (μ A C) (μ C A)}
    {D : X} {AD : MooreCubePath nD X (μ A D) (μ D A)}
    (p : WeakDepAssoc W A B AB C AC D AD) (i : MooreInterval 1) :
    p i (MooreInterval.zero (nB + nC + nD + 6)) =
      (weakDepAssocTopExpr μ A B C D).eval W i := by
  simp only [MooreCubePath.apply_zero, weakDepAssocTopExpr, WeakPathExpr.eval_whiskerLeft,
    WeakPathExpr.eval_assoc, MooreCubePath.whiskerLeft_apply]

/-- For any `p : WeakDepAssoc W A B AB C AC D AD`, the bottom boundary `p i last` equals the
evaluation of `weakDepAssocBotExpr` under `W`. -/
theorem weakDepAssocBotExpr_eval_eq {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    {μ : X → X → X} {W : WeakAssociator X μ} {A B : X}
    {AB : MooreCubePath nB X (μ A B) (μ B A)}
    {C : X} {AC : MooreCubePath nC X (μ A C) (μ C A)}
    {D : X} {AD : MooreCubePath nD X (μ A D) (μ D A)}
    (p : WeakDepAssoc W A B AB C AC D AD) (i : MooreInterval 1) :
    p i (MooreInterval.last (nB + nC + nD + 6)) =
      (weakDepAssocBotExpr μ A B C D).eval W i := by
  simp only [MooreCubePath.apply_last, weakDepAssocBotExpr, WeakPathExpr.eval_whiskerRight,
    WeakPathExpr.eval_assoc, MooreCubePath.whiskerRight_apply]

@[simp] theorem assocCount_weakDepAssocLHSExpr {X : Type u} [TopologicalSpace X]
    {nB nC nD : ℕ} (μ : X → X → X) (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    (weakDepAssocLHSExpr μ A B AB C AC D AD).assocCount = 6 := by
  simp [weakDepAssocLHSExpr]

@[simp] theorem assocCount_weakDepAssocRHSExpr {X : Type u} [TopologicalSpace X]
    {nB nC nD : ℕ} (μ : X → X → X) (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    (weakDepAssocRHSExpr μ A B AB C AC D AD).assocCount = 6 := by
  simp [weakDepAssocRHSExpr]

@[simp] theorem assocCount_weakDepAssocTopExpr {X : Type u} [TopologicalSpace X]
    (μ : X → X → X) (A B C D : X) :
    (weakDepAssocTopExpr μ A B C D).assocCount = 1 := by
  simp [weakDepAssocTopExpr]

@[simp] theorem assocCount_weakDepAssocBotExpr {X : Type u} [TopologicalSpace X]
    (μ : X → X → X) (A B C D : X) :
    (weakDepAssocBotExpr μ A B C D).assocCount = 1 := by
  simp [weakDepAssocBotExpr]

/-- The four boundary edges of the `WeakDepAssoc` rectangle (`weakDepAssocLHSExpr`,
`weakDepAssocRHSExpr`, `weakDepAssocTopExpr`, and `weakDepAssocBotExpr`) contain
`6 + 6 + 1 + 1 = 14` associator operations in total (`main.tex`, line 682). -/
theorem weakDepAssoc_boundary_count {X : Type u} [TopologicalSpace X] {nB nC nD : ℕ}
    (μ : X → X → X) (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A))
    (C : X) (AC : MooreCubePath nC X (μ A C) (μ C A))
    (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A)) :
    (weakDepAssocLHSExpr μ A B AB C AC D AD).assocCount +
      (weakDepAssocRHSExpr μ A B AB C AC D AD).assocCount +
      (weakDepAssocTopExpr μ A B C D).assocCount +
      (weakDepAssocBotExpr μ A B C D).assocCount = 14 := by
  simp

/-- Counterexample to the printed base path in equation `\label{eq:dep-assoc}` (`main.tex`,
line 675) on `(ℝ, +)`: with `A = 1`, `B = C = D = 0` and the canonical strict associator
`W = WeakAssociator.ofStrict (· + ·)`, the printed base path `a A B C` has endpoints
`a A B C 0 = 1` and `a A B C 1 = 1`, which differ from the true fiber basepoints
`μ B (μ C D) = 0` and `μ (μ B C) D = 0` of the LHS and RHS. -/
theorem depAssoc_printed_base_ne :
    let W := WeakAssociator.ofStrict (X := ℝ) (· + ·)
    W.assoc 1 0 0 (MooreInterval.zero 1) ≠ (0 : ℝ) + ((0 : ℝ) + 0) ∧
      W.assoc 1 0 0 (MooreInterval.last 1) ≠ ((0 : ℝ) + 0) + 0 := by
  refine ⟨?_, ?_⟩
  · rw [((WeakAssociator.ofStrict (X := ℝ) (· + ·)).assoc 1 0 0).apply_zero]; norm_num
  · rw [((WeakAssociator.ofStrict (X := ℝ) (· + ·)).assoc 1 0 0).apply_last]; norm_num

/-! ### Intended-Domain Witnesses (Commutative Semigroups & Left Projection) -/

section ConstPathHelpers

variable {X : Type u} [TopologicalSpace X]

private def constCubePath {n : ℕ} {a b : X} (c : X) (ha : c = a) (hb : c = b) :
    MooreCubePath n X a b :=
  MooreCubePath.cast rfl ha hb (MooreCubePath.const n c)

private theorem constCubePath_apply {n : ℕ} {a b : X} (c : X) (ha : c = a) (hb : c = b)
    (t : MooreInterval n) : constCubePath c ha hb t = c := by simp [constCubePath]

private theorem continuous_const_moorePathP {n m : ℕ} {lhs rhs : MooreInterval n → X}
    (c : X) (ha : ∀ i, c = lhs i) (hb : ∀ i, c = rhs i) :
    Continuous fun i : MooreInterval n ↦
      HasAmbientSpace.val (Y := fun i ↦ MooreCubePath m X (lhs i) (rhs i)) i
        (constCubePath c (ha i) (hb i)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_const.congr fun p ↦ (constCubePath_apply c (ha p.1) (hb p.1) p.2).symm)

private def constPerm2Gen {nB nC nBC : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (c : X) (h0 : ∀ j, c = μ A (BC j)) (h1 : ∀ j, c = μ (BC j) A)
    (hL : ∀ t, c = mulDeriv μ A B C AB AC t)
    (hR : ∀ t, c = mulDeriv μ A C B AC AB t) : Perm2Gen X μ A B AB C AC BC where
  toFun j := constCubePath c (h0 j) (h1 j)
  continuous_ambient := continuous_const_moorePathP c h0 h1
  source_eq := by ext t; rw [constCubePath_apply, perm2GenLHS_apply]; exact hL t
  target_eq := by ext t; rw [constCubePath_apply, perm2GenRHS_apply]; exact hR _

private def constPerm3Gen {nB nC nD nBC nBD nCD : ℕ} (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (A B : X) (AB : MooreCubePath nB X (μ A B) (μ B A)) (C : X)
    (AC : MooreCubePath nC X (μ A C) (μ C A)) (BC : MooreCubePath nBC X (μ B C) (μ C B))
    (ABC : Perm2Gen X μ A B AB C AC BC) (D : X) (AD : MooreCubePath nD X (μ A D) (μ D A))
    (BD : MooreCubePath nBD X (μ B D) (μ D B)) (ABD : Perm2Gen X μ A B AB D AD BD)
    (CD : MooreCubePath nCD X (μ C D) (μ D C)) (ACD : Perm2Gen X μ A C AC D AD CD)
    (BCD : Perm2Gen X μ B C BC D BD CD) (c : X) (h0 : ∀ i j, c = μ A (BCD i j))
    (h1 : ∀ i j, c = μ (BCD i j) A) (hL2 : ∀ i t, c = mulDeriv μ A B (CD i) AB (ACD i) t)
    (hR2 : ∀ i t, c = mulDeriv μ A (CD i) B (ACD i) AB t)
    (hL3 : ∀ j k, c = perm3GenLHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k)
    (hR3 : ∀ j k, c = perm3GenRHS μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD j k) :
    Perm3Gen X μ A B AB C AC BC ABC D AD BD ABD CD ACD BCD where
  toFun i := constPerm2Gen μ A B AB (CD i) (ACD i) (BCD i) c (h0 i) (h1 i) (hL2 i) (hR2 i)
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine (continuous_const (y := c)).congr fun p ↦ ?_
    change _ = (HasAmbientSpace.val (Y := perm3GenLine μ A B AB C AC BC D AD BD CD ACD BCD)
      p.1.1 _ p.1.2) p.2
    rw [val_perm3Gen_eval]; exact (constCubePath_apply _ _ _ p.2).symm
  source_eq := by ext j k; exact (constCubePath_apply _ _ _ k).trans (hL3 j k)
  target_eq := by ext j k; exact (constCubePath_apply _ _ _ k).trans (hR3 j k)

end ConstPathHelpers

section CommutativeWitnesses

variable {X : Type u} [TopologicalSpace X] [CommSemigroup X]

/-- Constant `Perm1` witness in any commutative topological semigroup. -/
def commPerm1 (A B : X) : Perm1 X (· * ·) A B :=
  constCubePath (A * B) rfl (mul_comm A B)

@[simp, grind =] theorem commPerm1_apply (A B : X) (t : MooreInterval 1) :
    commPerm1 A B t = A * B := constCubePath_apply _ _ _ t

variable [ContinuousMul X]

private abbrev cp1 := commPerm1 (X := X)

private theorem comm_mulDeriv_eq {n m : ℕ} {A B C b c r : X}
    (AB : MooreCubePath n X (A * B) (B * A)) (AC : MooreCubePath m X (A * C) (C * A))
    (hB : B = b) (hC : C = c) (hAB : ∀ t, AB t = A * b) (hAC : ∀ t, AC t = A * c)
    (hr : r = A * (b * c)) (t : MooreInterval (n + m)) :
    r = mulDeriv (· * ·) A B C AB AC t := by
  subst hB; subst hC; rw [hr, mulDeriv_def]; split_ifs
  · rw [hAB]; ac_rfl
  · rw [hAC]; ac_rfl

/-- Constant `Perm2` witness in any commutative topological semigroup. -/
def commPerm2 (A B C : X) :
    Perm2 X (· * ·) A B (commPerm1 A B) C (commPerm1 A C) (commPerm1 B C) :=
  constPerm2Gen (· * ·) A B (cp1 A B) C (cp1 A C) (cp1 B C) (A * (B * C))
    (fun i ↦ by rw [cp1, commPerm1_apply]) (fun i ↦ by rw [cp1, commPerm1_apply, mul_comm])
    (fun t ↦ comm_mulDeriv_eq _ _ rfl rfl (commPerm1_apply A B) (commPerm1_apply A C) rfl t)
    (fun t ↦ comm_mulDeriv_eq _ _ rfl rfl (commPerm1_apply A C) (commPerm1_apply A B)
      (by ac_rfl) t)

@[simp, grind =] theorem commPerm2_apply (A B C : X) (i : MooreInterval 1) (j : MooreInterval 2) :
    commPerm2 A B C i j = A * (B * C) := constCubePath_apply _ _ _ j

private abbrev cp2 := commPerm2 (X := X)

/-- Constant `Perm3` witness in any commutative topological semigroup. -/
def commPerm3 (A B C D : X) :
    Perm3 X (· * ·) A B (commPerm1 A B) C (commPerm1 A C) (commPerm1 B C) (commPerm2 A B C)
      D (commPerm1 A D) (commPerm1 B D) (commPerm2 A B D) (commPerm1 C D)
      (commPerm2 A C D) (commPerm2 B C D) :=
  constPerm3Gen (· * ·) A B (cp1 A B) C (cp1 A C) (cp1 B C) (cp2 A B C)
    D (cp1 A D) (cp1 B D) (cp2 A B D) (cp1 C D) (cp2 A C D) (cp2 B C D) (A * (B * (C * D)))
    (fun _ _ ↦ by rw [cp2, commPerm2_apply]) (fun _ _ ↦ by rw [cp2, commPerm2_apply, mul_comm])
    (fun i t ↦ comm_mulDeriv_eq _ _ rfl (commPerm1_apply C D i) (commPerm1_apply A B)
      (commPerm2_apply A C D i) rfl t)
    (fun i t ↦ comm_mulDeriv_eq _ _ (commPerm1_apply C D i) rfl (commPerm2_apply A C D i)
      (commPerm1_apply A B) (by ac_rfl) t)
    (fun j k ↦ by
      rcases le_total (j : ℝ) 1 with hj | hj
      · rw [perm3LHS_apply_of_le (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
        exact comm_mulDeriv_eq _ _ (commPerm1_apply B C _) rfl
          (commPerm2_apply A B C _) (commPerm1_apply A D) (by ac_rfl) k
      · rw [perm3LHS_apply_of_ge (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
        exact comm_mulDeriv_eq _ _ rfl (commPerm1_apply B D _)
          (commPerm1_apply A C) (commPerm2_apply A B D _) (by ac_rfl) k)
    (fun j k ↦ by
      rcases le_total (j : ℝ) 1 with hj | hj
      · rw [perm3RHS_apply_of_le (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
        exact comm_mulDeriv_eq _ _ (commPerm1_apply B D _) rfl
          (commPerm2_apply A B D _) (commPerm1_apply A C) (by ac_rfl) k
      · rw [perm3RHS_apply_of_ge (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj]
        exact comm_mulDeriv_eq _ _ rfl (commPerm1_apply B C _)
          (commPerm1_apply A D) (commPerm2_apply A B C _) (by ac_rfl) k)

@[simp, grind =] theorem commPerm3_apply (A B C D : X) (i : MooreInterval 1)
    (j : MooreInterval 2) (k : MooreInterval 3) :
    commPerm3 A B C D i j k = A * (B * (C * D)) := constCubePath_apply _ _ _ k

private abbrev cp3 := commPerm3 (X := X)

private def commPerm4Slice (A B C D E : X) (i : MooreInterval 1) :
    perm4Line (· * ·) A B (cp1 A B) C (cp1 A C) (cp1 B C) (cp2 A B C)
      D (cp1 A D) (cp1 B D) (cp2 A B D) (cp1 C D) (cp2 A C D) (cp2 B C D)
      E (cp1 A E) (cp1 B E) (cp2 A B E) (cp1 C E) (cp2 A C E) (cp2 B C E)
      (cp1 D E) (cp2 A D E) (cp2 B D E) (cp3 A B D E) (cp2 C D E) (cp3 A C D E)
      (cp3 B C D E) i :=
  constPerm3Gen (· * ·) A B (cp1 A B) C (cp1 A C) (cp1 B C) (cp2 A B C)
    (cp1 D E i) (cp2 A D E i) (cp2 B D E i) (cp3 A B D E i) (cp2 C D E i) (cp3 A C D E i)
    (cp3 B C D E i) (A * (B * (C * (D * E))))
    (fun _ _ ↦ by rw [cp3, commPerm3_apply]) (fun _ _ ↦ by rw [cp3, commPerm3_apply, mul_comm])
    (fun j t ↦ comm_mulDeriv_eq _ _ rfl (commPerm2_apply C D E i j) (commPerm1_apply A B)
      (commPerm3_apply A C D E i j) rfl t)
    (fun j t ↦ comm_mulDeriv_eq _ _ (commPerm2_apply C D E i j) rfl (commPerm3_apply A C D E i j)
      (commPerm1_apply A B) (by ac_rfl) t)
    (fun k l ↦ by
      rcases le_total (k : ℝ) ((1 : ℕ) : ℝ) with hk | hk
      · rw [perm3GenLHS_apply_of_le (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk l]
        exact comm_mulDeriv_eq _ _ (commPerm1_apply B C _) (commPerm1_apply D E i)
          (commPerm2_apply A B C _) (commPerm2_apply A D E i) (by ac_rfl) _
      · rw [perm3GenLHS_apply_of_ge (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk l]
        exact comm_mulDeriv_eq _ _ rfl (commPerm2_apply B D E i _)
          (commPerm1_apply A C) (commPerm3_apply A B D E i _) (by ac_rfl) _)
    (fun k l ↦ by
      rcases le_total (k : ℝ) ((2 : ℕ) : ℝ) with hk | hk
      · rw [perm3GenRHS_apply_of_le (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk l]
        exact comm_mulDeriv_eq _ _ (commPerm2_apply B D E i _) rfl
          (commPerm3_apply A B D E i _) (commPerm1_apply A C) (by ac_rfl) _
      · rw [perm3GenRHS_apply_of_ge (X := X) (· * ·) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk l]
        exact comm_mulDeriv_eq _ _ (commPerm1_apply D E i) (commPerm1_apply B C _)
          (commPerm2_apply A D E i) (commPerm2_apply A B C _) (by ac_rfl) _)

/-- Constant `Perm4` witness in any commutative topological semigroup. -/
def commPerm4 (A B C D E : X) :
    Perm4 X (· * ·) A B (commPerm1 A B) C (commPerm1 A C) (commPerm1 B C) (commPerm2 A B C)
      D (commPerm1 A D) (commPerm1 B D) (commPerm2 A B D) (commPerm1 C D)
      (commPerm2 A C D) (commPerm2 B C D) (commPerm3 A B C D)
      E (commPerm1 A E) (commPerm1 B E) (commPerm2 A B E) (commPerm1 C E)
      (commPerm2 A C E) (commPerm2 B C E) (commPerm3 A B C E)
      (commPerm1 D E) (commPerm2 A D E) (commPerm2 B D E) (commPerm3 A B D E)
      (commPerm2 C D E) (commPerm3 A C D E) (commPerm3 B C D E) where
  toFun := commPerm4Slice A B C D E
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _
        (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
    refine (continuous_const (y := A * (B * (C * (D * E))))).congr fun p ↦ ?_
    change _ = ((commPerm4Slice A B C D E p.1.1.1).ambientMap p.1.1.2 p.1.2) p.2
    rw [MoorePathP.ambientMap_apply, val_perm3Gen_eval]
    exact (constCubePath_apply _ _ _ p.2).symm
  source_eq := by
    ext j k l; change constCubePath (A * (B * (C * (D * E)))) _ _ l = _
    rw [constCubePath_apply]
    rcases le_total (j : ℝ) 1 with hj | hj
    · rw [perm4LHS_apply_of_le (X := X) (μ := ((· * ·) : X → X → X)) (hj := hj)]; split_ifs
      · exact comm_mulDeriv_eq _ _ (commPerm2_apply B C D _ _) rfl
          (commPerm3_apply A B C D _ _) (commPerm1_apply A E) (by ac_rfl) l
      · exact comm_mulDeriv_eq _ _ (commPerm1_apply C D _) (commPerm1_apply B E _)
          (commPerm2_apply A C D _) (commPerm2_apply A B E _) (by ac_rfl) l
    · rw [perm4LHS_apply_of_ge (X := X) (μ := ((· * ·) : X → X → X)) (hj := hj)]; split_ifs
      · exact comm_mulDeriv_eq _ _ (commPerm1_apply B D _) (commPerm1_apply C E _)
          (commPerm2_apply A B D _) (commPerm2_apply A C E _) (by ac_rfl) l
      · exact comm_mulDeriv_eq _ _ rfl (commPerm2_apply B C E _ _)
          (commPerm1_apply A D) (commPerm3_apply A B C E _ _) (by ac_rfl) l
  target_eq := by
    ext j k l; change constCubePath (A * (B * (C * (D * E)))) _ _ l = _
    rw [constCubePath_apply]
    rcases le_total (j : ℝ) 1 with hj | hj
    · rw [perm4RHS_apply_of_le (X := X) (μ := ((· * ·) : X → X → X)) (hj := hj)]; split_ifs
      · exact comm_mulDeriv_eq _ _ (commPerm2_apply B C E _ _) rfl
          (commPerm3_apply A B C E _ _) (commPerm1_apply A D) (by ac_rfl) l
      · exact comm_mulDeriv_eq _ _ (commPerm1_apply C E _) (commPerm1_apply B D _)
          (commPerm2_apply A C E _) (commPerm2_apply A B D _) (by ac_rfl) l
    · rw [perm4RHS_apply_of_ge (X := X) (μ := ((· * ·) : X → X → X)) (hj := hj)]; split_ifs
      · exact comm_mulDeriv_eq _ _ (commPerm1_apply B E _) (commPerm1_apply C D _)
          (commPerm2_apply A B E _) (commPerm2_apply A C D _) (by ac_rfl) l
      · exact comm_mulDeriv_eq _ _ rfl (commPerm2_apply B C D _ _)
          (commPerm1_apply A E) (commPerm3_apply A B C D _ _) (by ac_rfl) l

private theorem commWeakMulDeriv_apply {nB nC : ℕ} (A B C : X)
    (AB : MooreCubePath nB X (A * B) (B * A)) (hAB : ∀ t, AB t = A * B)
    (AC : MooreCubePath nC X (A * C) (C * A)) (hAC : ∀ t, AC t = A * C)
    (t : MooreInterval ((((1 + nB) + 1) + nC) + 1)) :
    weakMulDeriv (WeakAssociator.ofStrict (X := X) (· * ·)) A B AB C AC t = A * (B * C) := by
  dsimp only [weakMulDeriv]; repeat rw [MooreCubePath.comp_def]
  split_ifs <;> simp [hAB, hAC, mul_left_comm, mul_comm]

/-- Constant `WeakDepAssoc` witness in any commutative topological semigroup with its canonical
strict associator. -/
def commWeakDepAssoc (A B C D : X) :
    WeakDepAssoc (WeakAssociator.ofStrict (X := X) (· * ·))
      A B (commPerm1 A B) C (commPerm1 A C) D (commPerm1 A D) where
  toFun i := constCubePath (A * (B * (C * D))) (by simp) (by simp [mul_comm])
  continuous_ambient := continuous_const_moorePathP (A * (B * (C * D)))
    (fun i ↦ by simp) (fun i ↦ by simp [mul_comm])
  source_eq := by
    ext t; rw [constCubePath_apply]; change _ = (MooreCubePath.cast _ _ _ _) t
    rw [MooreCubePath.cast_apply, commWeakMulDeriv_apply A B (C * D) (cp1 A B) (commPerm1_apply A B)
      _ (commWeakMulDeriv_apply A C D (cp1 A C) (commPerm1_apply A C) (cp1 A D)
        (commPerm1_apply A D))]
  target_eq := by
    ext t; rw [constCubePath_apply]; change _ = (MooreCubePath.cast _ _ _ _) t
    rw [MooreCubePath.cast_apply, commWeakMulDeriv_apply A (B * C) D _
      (commWeakMulDeriv_apply A B C (cp1 A B) (commPerm1_apply A B) (cp1 A C) (commPerm1_apply A C))
      (cp1 A D) (commPerm1_apply A D), mul_assoc]

end CommutativeWitnesses

/-! ### Non-commutative, non-constant witnesses on `(ℝ, fun x _ ↦ x)` -/

section LeftProjectionWitnesses

/-- The left-projection binary operation `μ x y = x` on `ℝ`, a strictly associative but
non-commutative topological semigroup. -/
@[expose] def leftProjMul (x _ : ℝ) : ℝ := x

@[simp, grind =] theorem leftProjMul_apply (x y : ℝ) : leftProjMul x y = x := rfl

/-- `(ℝ, leftProjMul)` is strictly associative and jointly continuous. -/
instance instIsStrictlyAssociativeMulLeftProj : IsStrictlyAssociativeMul ℝ leftProjMul where
  continuous_uncurry := continuous_fst
  assoc _ _ _ := rfl

/-- `leftProjMul` is genuinely non-commutative (`leftProjMul 0 1 = 0 ≠ 1 = leftProjMul 1 0`). -/
theorem leftProjMul_not_comm : ¬ ∀ x y : ℝ, leftProjMul x y = leftProjMul y x := by
  intro h; have h01 := h 0 1; simp [leftProjMul] at h01

/-- Counterexample to the printed base path in equation `\label{eq:dep-assoc}` (`main.tex`,
line 675) on the non-commutative semigroup `(ℝ, leftProjMul)`: with `A = 1`, `B = C = D = 0`,
`a A B C` evaluates to `1` at both endpoints, whereas `μ B (μ C D) = 0 = μ (μ B C) D`. -/
theorem depAssoc_printed_base_ne_leftProj :
    let W := WeakAssociator.ofStrict leftProjMul
    W.assoc 1 0 0 (MooreInterval.zero 1) ≠ leftProjMul 0 (leftProjMul 0 0) ∧
      W.assoc 1 0 0 (MooreInterval.last 1) ≠ leftProjMul (leftProjMul 0 0) 0 := by
  refine ⟨?_, ?_⟩
  · rw [((WeakAssociator.ofStrict leftProjMul).assoc 1 0 0).apply_zero]; norm_num [leftProjMul]
  · rw [((WeakAssociator.ofStrict leftProjMul).assoc 1 0 0).apply_last]; norm_num [leftProjMul]

/-- Straight-line path `t ↦ (1 - t) * A + t * B` witnessing `Perm1 ℝ leftProjMul A B`. -/
def leftProjPerm1 (A B : ℝ) : Perm1 ℝ leftProjMul A B where
  toContinuousMap := ⟨fun t ↦ (1 - (t : ℝ)) * A + (t : ℝ) * B, by fun_prop⟩
  source_eq := by simp [leftProjMul]
  target_eq := by simp [leftProjMul]

@[simp, grind =] theorem leftProjPerm1_apply (A B : ℝ) (t : MooreInterval 1) :
    leftProjPerm1 A B t = (1 - (t : ℝ)) * A + (t : ℝ) * B := by
  change (⟨fun t ↦ (1 - (t : ℝ)) * A + (t : ℝ) * B, _⟩ : C(MooreInterval 1, ℝ)) t = _; rfl

/-- `leftProjPerm1 0 1` is genuinely non-constant. -/
theorem leftProjPerm1_nonconst :
    leftProjPerm1 0 1 (MooreInterval.zero 1) ≠ leftProjPerm1 0 1 (MooreInterval.last 1) := by
  rw [leftProjPerm1_apply, leftProjPerm1_apply]; norm_num

private theorem leftProj_mulDeriv_apply {n m : ℕ} (A B C : ℝ)
    (AB : MooreCubePath n ℝ (leftProjMul A B) (leftProjMul B A))
    (AC : MooreCubePath m ℝ (leftProjMul A C) (leftProjMul C A))
    (t : MooreInterval (n + m)) :
    mulDeriv leftProjMul A B C AB AC t =
      if (t : ℝ) ≤ (n : ℝ) then AB (MooreInterval.leftProj n m t) else B := by
  rw [mulDeriv_def]; simp [leftProjMul]

private theorem continuous_lerp {α : Type*} [TopologicalSpace α] {a f g : α → ℝ}
    (ha : Continuous a) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (1 - a x) * f x + a x * g x :=
  ((continuous_const.sub ha).mul hf).add (ha.mul hg)

private def lerpCubePath {n : ℕ} {a b₀ b₁ b : ℝ} (i : MooreInterval 1)
    (p₀ : MooreCubePath n ℝ a b₀) (p₁ : MooreCubePath n ℝ a b₁)
    (hb : (1 - (i : ℝ)) * b₀ + (i : ℝ) * b₁ = b) : MooreCubePath n ℝ a b where
  toContinuousMap := ⟨fun t ↦ (1 - (i : ℝ)) * p₀ t + (i : ℝ) * p₁ t, by fun_prop⟩
  source_eq := by simp only [ContinuousMap.coe_mk, MooreCubePath.apply_zero]; ring
  target_eq := by simp only [ContinuousMap.coe_mk, MooreCubePath.apply_last, hb]

private def lerpCubePathP {n : ℕ} {a : ℝ} {b : MooreInterval 1 → ℝ}
    (lhs : MooreCubePath n ℝ a (b (MooreInterval.zero 1)))
    (rhs : MooreCubePath n ℝ a (b (MooreInterval.last 1)))
    (hb : ∀ i : MooreInterval 1,
      (1 - (i : ℝ)) * b (MooreInterval.zero 1) + (i : ℝ) * b (MooreInterval.last 1) = b i) :
    MoorePathP 1 (fun i ↦ MooreCubePath n ℝ a (b i)) lhs rhs where
  toFun i := lerpCubePath i lhs rhs (hb i)
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : MooreInterval 1 × MooreInterval n ↦
      (1 - (p.1 : ℝ)) * lhs p.2 + (p.1 : ℝ) * rhs p.2; fun_prop
  source_eq := by ext t; change (1 - (MooreInterval.zero 1 : ℝ)) * _ + _ * _ = _; simp
  target_eq := by ext t; change (1 - (MooreInterval.last 1 : ℝ)) * _ + _ * _ = _; simp

private def lerpPerm2Gen {nB nC nBC : ℕ} (A B : ℝ)
    (AB : MooreCubePath nB ℝ (leftProjMul A B) (leftProjMul B A)) {c₀ c₁ c : ℝ}
    {ac₀ : MooreCubePath nC ℝ (leftProjMul A c₀) (leftProjMul c₀ A)}
    {ac₁ : MooreCubePath nC ℝ (leftProjMul A c₁) (leftProjMul c₁ A)}
    {ac : MooreCubePath nC ℝ (leftProjMul A c) (leftProjMul c A)}
    {bc₀ : MooreCubePath nBC ℝ (leftProjMul B c₀) (leftProjMul c₀ B)}
    {bc₁ : MooreCubePath nBC ℝ (leftProjMul B c₁) (leftProjMul c₁ B)}
    {bc : MooreCubePath nBC ℝ (leftProjMul B c) (leftProjMul c B)} (i : MooreInterval 1)
    (lhs : Perm2Gen ℝ leftProjMul A B AB c₀ ac₀ bc₀)
    (rhs : Perm2Gen ℝ leftProjMul A B AB c₁ ac₁ bc₁)
    (hc : (1 - (i : ℝ)) * c₀ + (i : ℝ) * c₁ = c)
    (hac : ∀ t, (1 - (i : ℝ)) * ac₀ t + (i : ℝ) * ac₁ t = ac t)
    (hbc : ∀ j, (1 - (i : ℝ)) * bc₀ j + (i : ℝ) * bc₁ j = bc j) :
    Perm2Gen ℝ leftProjMul A B AB c ac bc where
  toFun j := lerpCubePath i (lhs j) (rhs j) (hbc j)
  continuous_ambient := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_lerp (continuous_const (y := (i : ℝ)))
      (continuous_eval_mooreCubePath lhs) (continuous_eval_mooreCubePath rhs))
  source_eq := by
    ext k; change (1 - (i : ℝ)) * lhs _ k + (i : ℝ) * rhs _ k = _
    rw [perm2GenLHS_apply, lhs.apply_zero, rhs.apply_zero, perm2GenLHS_apply, perm2GenLHS_apply]
    repeat rw [leftProj_mulDeriv_apply]
    split_ifs <;> ring
  target_eq := by
    ext k; change (1 - (i : ℝ)) * lhs _ k + (i : ℝ) * rhs _ k = _
    rw [perm2GenRHS_apply, lhs.apply_last, rhs.apply_last, perm2GenRHS_apply, perm2GenRHS_apply]
    repeat rw [leftProj_mulDeriv_apply]
    split_ifs
    · exact hac _
    · exact hc

/-- Affine interpolation filling `Perm2 ℝ leftProjMul A B C`. -/
def leftProjPerm2 (A B C : ℝ) :
    Perm2 ℝ leftProjMul A B (leftProjPerm1 A B) C (leftProjPerm1 A C) (leftProjPerm1 B C) :=
  lerpCubePathP
    (perm2LHS leftProjMul A B (leftProjPerm1 A B) C (leftProjPerm1 A C) (leftProjPerm1 B C))
    (perm2RHS leftProjMul A B (leftProjPerm1 A B) C (leftProjPerm1 A C) (leftProjPerm1 B C))
    (fun i ↦ by rw [leftProjPerm1_apply, leftProjPerm1_apply, leftProjPerm1_apply]; simp)

@[simp, grind =] theorem leftProjPerm2_apply (A B C : ℝ) (i : MooreInterval 1)
    (j : MooreInterval 2) :
    leftProjPerm2 A B C i j =
      (1 - (i : ℝ)) * leftProjPerm2 A B C (MooreInterval.zero 1) j +
      (i : ℝ) * leftProjPerm2 A B C (MooreInterval.last 1) j := by
  rw [(leftProjPerm2 A B C).apply_zero, (leftProjPerm2 A B C).apply_last]; rfl

private abbrev lp1 := leftProjPerm1
private abbrev lp2 := leftProjPerm2

private abbrev lp3LHS (A B C D : ℝ) :=
  perm3LHS leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) (lp2 A B C)
    D (lp1 A D) (lp1 B D) (lp2 A B D) (lp1 C D) (lp2 A C D) (lp2 B C D)

private abbrev lp3RHS (A B C D : ℝ) :=
  perm3RHS leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) (lp2 A B C)
    D (lp1 A D) (lp1 B D) (lp2 A B D) (lp1 C D) (lp2 A C D) (lp2 B C D)

private def leftProjPerm3Slice (A B C D : ℝ) (i : MooreInterval 1) :
    perm3Line leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) D (lp1 A D) (lp1 B D)
      (lp1 C D) (lp2 A C D) (lp2 B C D) i :=
  lerpPerm2Gen A B (lp1 A B) i (lp3LHS A B C D) (lp3RHS A B C D)
    (by rw [leftProjPerm1_apply, leftProjPerm1_apply, leftProjPerm1_apply]; simp)
    (fun t ↦ (leftProjPerm2_apply A C D i t).symm)
    (fun j ↦ (leftProjPerm2_apply B C D i j).symm)

/-- Affine interpolation filling `Perm3 ℝ leftProjMul A B C D`. -/
def leftProjPerm3 (A B C D : ℝ) :
    Perm3 ℝ leftProjMul A B (leftProjPerm1 A B) C (leftProjPerm1 A C) (leftProjPerm1 B C)
      (leftProjPerm2 A B C) D (leftProjPerm1 A D) (leftProjPerm1 B D) (leftProjPerm2 A B D)
      (leftProjPerm1 C D) (leftProjPerm2 A C D) (leftProjPerm2 B C D) where
  toFun := leftProjPerm3Slice A B C D
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine (continuous_lerp (MooreInterval.continuous_coe.comp (continuous_fst.comp continuous_fst))
      ((continuous_eval_mooreCubePath (lp3LHS A B C D)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      ((continuous_eval_mooreCubePath (lp3RHS A B C D)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).congr fun p ↦ ?_
    change _ = (HasAmbientSpace.val (Y := perm3Line leftProjMul _ _ _ _ _ _ _ _ _ _ _ _)
      p.1.1 (leftProjPerm3Slice A B C D p.1.1) p.1.2) p.2
    rw [val_perm3Gen_eval]; rfl
  source_eq := by ext j k; change (1 - (MooreInterval.zero 1 : ℝ)) * _ + _ * _ = _; simp
  target_eq := by ext j k; change (1 - (MooreInterval.last 1 : ℝ)) * _ + _ * _ = _; simp

@[simp, grind =] theorem leftProjPerm3_apply (A B C D : ℝ) (i : MooreInterval 1)
    (j : MooreInterval 2) (k : MooreInterval 3) :
    leftProjPerm3 A B C D i j k =
      (1 - (i : ℝ)) * leftProjPerm3 A B C D (MooreInterval.zero 1) j k +
      (i : ℝ) * leftProjPerm3 A B C D (MooreInterval.last 1) j k := by
  rw [(leftProjPerm3 A B C D).apply_zero, (leftProjPerm3 A B C D).apply_last]; rfl

private abbrev lp3 := leftProjPerm3

private abbrev lp4LHS (A B C D E : ℝ) :=
  perm4LHS leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) (lp2 A B C)
    D (lp1 A D) (lp1 B D) (lp2 A B D) (lp1 C D) (lp2 A C D) (lp2 B C D) (lp3 A B C D)
    E (lp1 A E) (lp1 B E) (lp2 A B E) (lp1 C E) (lp2 A C E) (lp2 B C E) (lp3 A B C E)
    (lp1 D E) (lp2 A D E) (lp2 B D E) (lp3 A B D E) (lp2 C D E) (lp3 A C D E) (lp3 B C D E)

private abbrev lp4RHS (A B C D E : ℝ) :=
  perm4RHS leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) (lp2 A B C)
    D (lp1 A D) (lp1 B D) (lp2 A B D) (lp1 C D) (lp2 A C D) (lp2 B C D) (lp3 A B C D)
    E (lp1 A E) (lp1 B E) (lp2 A B E) (lp1 C E) (lp2 A C E) (lp2 B C E) (lp3 A B C E)
    (lp1 D E) (lp2 A D E) (lp2 B D E) (lp3 A B D E) (lp2 C D E) (lp3 A C D E) (lp3 B C D E)

private def leftProjPerm4Slice (A B C D E : ℝ) (i : MooreInterval 1) :
    perm4Line leftProjMul A B (lp1 A B) C (lp1 A C) (lp1 B C) (lp2 A B C)
      D (lp1 A D) (lp1 B D) (lp2 A B D) (lp1 C D) (lp2 A C D) (lp2 B C D)
      E (lp1 A E) (lp1 B E) (lp2 A B E) (lp1 C E) (lp2 A C E) (lp2 B C E)
      (lp1 D E) (lp2 A D E) (lp2 B D E) (lp3 A B D E) (lp2 C D E) (lp3 A C D E)
      (lp3 B C D E) i where
  toFun j := lerpPerm2Gen A B (lp1 A B) i (lp4LHS A B C D E j) (lp4RHS A B C D E j)
    (leftProjPerm2_apply C D E i j).symm (fun t ↦ (leftProjPerm3_apply A C D E i j t).symm)
    (fun k ↦ (leftProjPerm3_apply B C D E i j k).symm)
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine (continuous_lerp (continuous_const (y := (i : ℝ)))
      (continuous_eval_perm2Gen (lp4LHS A B C D E))
      (continuous_eval_perm2Gen (lp4RHS A B C D E))).congr fun p ↦ ?_
    change _ = (HasAmbientSpace.val
      (Y := perm3GenLine (nB := 1) (nC := 1) (nD := 2) leftProjMul _ _ _ _ _ _ _ _ _ _ _ _)
      p.1.1 _ p.1.2) p.2
    rw [val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2)]; rfl
  source_eq := by
    ext k l; change (1 - (i : ℝ)) * lp4LHS A B C D E _ k l + (i : ℝ) * lp4RHS A B C D E _ k l = _
    rw [(lp4LHS A B C D E).apply_zero, (lp4RHS A B C D E).apply_zero]
    rcases le_total (k : ℝ) ((1 : ℕ) : ℝ) with hk | hk
    · repeat rw [perm3GenLHS_apply_of_le leftProjMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      repeat rw [leftProj_mulDeriv_apply]
      split_ifs <;> ring
    · repeat rw [perm3GenLHS_apply_of_ge leftProjMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      repeat rw [leftProj_mulDeriv_apply]
      split_ifs <;> ring
  target_eq := by
    ext k l; change (1 - (i : ℝ)) * lp4LHS A B C D E _ k l + (i : ℝ) * lp4RHS A B C D E _ k l = _
    rw [(lp4LHS A B C D E).apply_last, (lp4RHS A B C D E).apply_last]
    rcases le_total (k : ℝ) ((2 : ℕ) : ℝ) with hk | hk
    · repeat rw [perm3GenRHS_apply_of_le leftProjMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      repeat rw [leftProj_mulDeriv_apply]
      split_ifs
      · exact (leftProjPerm3_apply A B D E i _ _).symm
      · exact (leftProjPerm2_apply B D E i _).symm
    · repeat rw [perm3GenRHS_apply_of_ge leftProjMul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk]
      repeat rw [leftProj_mulDeriv_apply]
      split_ifs
      · exact (leftProjPerm2_apply A D E i _).symm
      · rw [leftProjPerm1_apply, leftProjPerm1_apply, leftProjPerm1_apply]; simp

/-- Affine interpolation filling `Perm4 ℝ leftProjMul A B C D E`. -/
def leftProjPerm4 (A B C D E : ℝ) :
    Perm4 ℝ leftProjMul A B (leftProjPerm1 A B) C (leftProjPerm1 A C) (leftProjPerm1 B C)
      (leftProjPerm2 A B C) D (leftProjPerm1 A D) (leftProjPerm1 B D) (leftProjPerm2 A B D)
      (leftProjPerm1 C D) (leftProjPerm2 A C D) (leftProjPerm2 B C D) (leftProjPerm3 A B C D)
      E (leftProjPerm1 A E) (leftProjPerm1 B E) (leftProjPerm2 A B E) (leftProjPerm1 C E)
      (leftProjPerm2 A C E) (leftProjPerm2 B C E) (leftProjPerm3 A B C E)
      (leftProjPerm1 D E) (leftProjPerm2 A D E) (leftProjPerm2 B D E) (leftProjPerm3 A B D E)
      (leftProjPerm2 C D E) (leftProjPerm3 A C D E) (leftProjPerm3 B C D E) where
  toFun := leftProjPerm4Slice A B C D E
  continuous_ambient := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (ContinuousMap.continuous_of_continuous_uncurry _
        (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
    have harg : Continuous fun p :
        ((MooreInterval 1 × MooreInterval 2) × MooreInterval 3) × MooreInterval 4 ↦
        ((p.1.1.2, p.1.2), p.2) :=
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    refine (continuous_lerp
      (MooreInterval.continuous_coe.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
      ((continuous_eval_perm2Gen (lp4LHS A B C D E)).comp harg)
      ((continuous_eval_perm2Gen (lp4RHS A B C D E)).comp harg)).congr fun p ↦ ?_
    change _ = ((leftProjPerm4Slice A B C D E p.1.1.1).ambientMap p.1.1.2 p.1.2) p.2
    rw [MoorePathP.ambientMap_apply,
      val_perm3Gen_eval (nB := 1) (nC := 1) (nD := 2) (nBC := 1) (nBD := 2) (nCD := 2)]; rfl
  source_eq := by ext j k l; change (1 - (MooreInterval.zero 1 : ℝ)) * _ + _ * _ = _; simp
  target_eq := by ext j k l; change (1 - (MooreInterval.last 1 : ℝ)) * _ + _ * _ = _; simp

/-- Affine interpolation filling `WeakDepAssoc` on the non-commutative semigroup
`(ℝ, leftProjMul)`. -/
def leftProjWeakDepAssoc (A B C D : ℝ) :
    WeakDepAssoc (WeakAssociator.ofStrict leftProjMul)
      A B (leftProjPerm1 A B) C (leftProjPerm1 A C) D (leftProjPerm1 A D) :=
  lerpCubePathP
    (weakDepAssocLHS (WeakAssociator.ofStrict leftProjMul) A B (lp1 A B) C (lp1 A C) D (lp1 A D))
    (weakDepAssocRHS (WeakAssociator.ofStrict leftProjMul) A B (lp1 A B) C (lp1 A C) D (lp1 A D))
    (fun i ↦ by simp only [WeakAssociator.ofStrict_assoc_apply]; ring)

end LeftProjectionWitnesses

end

end Papers.arxiv_2407_10891
