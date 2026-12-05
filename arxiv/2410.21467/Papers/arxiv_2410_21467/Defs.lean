module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SubadditiveDuality
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions for Generator Subadditive Functions in Mixed-Integer Programming

Foundational definitions and evaluation/membership APIs for equality-constrained mixed-integer
programs over additive submonoids, Lagrangian relaxations, generator subadditive functions,
integral generating sets, subadditive duals, and conic monotonicity:

1. **Vector embeddings and equality-constrained MIPs**: `intVec`, `embedPoint`, `toEucl`,
`joinEucl`,
   `constraintMap`, `primalObj`, `primalFeasible`, `primalOptVal`, `OmegaEq`, `OmegaLe`,
   `sliceLe`, `lagrangianVal`.
2. **Generator subadditive functions**: `generatorFun`,
   `IsWellDefinedGenerator`, `generatorReal`.
3. **Subadditive duals and integral generating sets**:
   `IsSubadditiveOn`, `IsIntegralGeneratingSet`, `IsSubadditiveDualFeasible`,
   `subadditiveDualOptVal` (paired with `Subadditive.upperDirDeriv` from
   `PaperLib.Optimization.Conic.SubadditiveDuality`).
4. **Conic inequalities and conic monoids**: `conicGe`, `conicMixedIntMonoid` (paired with
   `ProperCone.IsNondecreasing` from `PaperLib.Optimization.Conic.SubadditiveDuality`).

## Main declarations

- `intVec`, `embedPoint`, `toEucl`, `joinEucl`, `constraintMap`, `primalObj`, `primalFeasible`,
  `primalOptVal`, `OmegaEq`, `OmegaLe`, `sliceLe`, `lagrangianVal`.
- `generatorFun`, `IsWellDefinedGenerator`, `generatorReal`.
- `IsSubadditiveOn`, `IsIntegralGeneratingSet`, `IsSubadditiveDualFeasible`,
  `subadditiveDualOptVal`.
- `conicGe`, `conicMixedIntMonoid`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2410.21467`):
- Section 1: primal MIP over a monoid $\mathcal{M}$.
- Section 2.1: $\Omega^\le$,
  $\mathcal{M}^\le(\omega)$, $\mathcal{L}(\alpha)$, and $F_\alpha(\omega)$.
- Section 2.2: $\mathcal{F}_{\mathcal{D}}$,
  $\mathcal{I}(\mathcal{M})$, subadditive dual, regular cone $K$, $x \succeq_K y$, and $K_*$
  (with $\bar{f}$ from `Subadditive.upperDirDeriv`).
- Section 3.1: $K$-nondecreasing functions (`ProperCone.IsNondecreasing`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_21467

open Matrix

/-! ### 1. Coordinate embeddings and Euclidean bridges -/

section Embeddings

/-- Coordinatewise cast from `Fin n → ℤ` to `Fin n → ℝ`. -/
def intVec {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (x i : ℝ)

lemma intVec_def {n : ℕ} (x : Fin n → ℤ) : intVec x = fun i ↦ (x i : ℝ) := rfl

@[simp, grind =] lemma intVec_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    intVec x i = (x i : ℝ) := rfl

@[simp] lemma intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by ext i; simp

@[simp] lemma intVec_add {n : ℕ} (x₁ x₂ : Fin n → ℤ) :
    intVec (x₁ + x₂) = intVec x₁ + intVec x₂ := by ext i; simp

@[simp] lemma intVec_neg {n : ℕ} (x : Fin n → ℤ) : intVec (-x) = -intVec x := by ext i; simp

@[simp] lemma intVec_sub {n : ℕ} (x₁ x₂ : Fin n → ℤ) :
    intVec (x₁ - x₂) = intVec x₁ - intVec x₂ := by ext i; simp

lemma intVec_nsmul {n : ℕ} (k : ℕ) (x : Fin n → ℤ) :
    intVec (k • x) = (k : ℝ) • intVec x := by ext i; simp

lemma intVec_injective {n : ℕ} : Function.Injective (intVec : (Fin n → ℤ) → (Fin n → ℝ)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

/-- Embed a mixed-integer pair `(x, y) ∈ ℤ^{n₁} × ℝ^{n₂}` into `ℝ^{n₁} × ℝ^{n₂}`. -/
def embedPoint {n₁ n₂ : ℕ} (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
  (intVec p.1, p.2)

lemma embedPoint_def {n₁ n₂ : ℕ} (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    embedPoint p = (intVec p.1, p.2) := rfl

@[simp, grind =] lemma embedPoint_apply {n₁ n₂ : ℕ} (x : Fin n₁ → ℤ) (y : Fin n₂ → ℝ) :
    embedPoint (x, y) = (intVec x, y) := rfl

@[simp] lemma embedPoint_zero {n₁ n₂ : ℕ} :
    embedPoint (0 : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) = 0 := by simp [embedPoint_def]

@[simp] lemma embedPoint_add {n₁ n₂ : ℕ} (p q : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    embedPoint (p + q) = embedPoint p + embedPoint q := by simp [embedPoint_def]

lemma embedPoint_nsmul {n₁ n₂ : ℕ} (k : ℕ) (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    embedPoint (k • p) = (k : ℝ) • embedPoint p := by
  rw [embedPoint_def, Prod.smul_fst, Prod.smul_snd, intVec_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ k p.2, Prod.smul_def, embedPoint_def]

lemma embedPoint_injective {n₁ n₂ : ℕ} :
    Function.Injective
      (embedPoint : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) → (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) := by
  intro p q h
  rw [embedPoint_def, embedPoint_def] at h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (intVec_injective h1) h2

/-- Canonical `L²` embedding `Fin n → ℝ → EuclideanSpace ℝ (Fin n)`. -/
def toEucl {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

lemma toEucl_def {n : ℕ} (x : Fin n → ℝ) : toEucl x = WithLp.toLp 2 x := rfl

@[simp] lemma toEucl_ofLp {n : ℕ} (x : Fin n → ℝ) : (toEucl x).ofLp = x := rfl

@[simp] lemma toEucl_zero {n : ℕ} : toEucl (0 : Fin n → ℝ) = 0 := rfl

@[simp] lemma toEucl_add {n : ℕ} (x y : Fin n → ℝ) :
    toEucl (x + y) = toEucl x + toEucl y := rfl

@[simp] lemma toEucl_sub {n : ℕ} (x y : Fin n → ℝ) :
    toEucl (x - y) = toEucl x - toEucl y := rfl

@[simp] lemma toEucl_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    toEucl (r • x) = r • toEucl x := rfl

lemma inner_toEucl_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    inner ℝ (toEucl u) (toEucl v) = dotProduct u v := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toEucl_ofLp, mul_comm]

/-- Concatenate `(x, y) ∈ ℝ^{n₁} × ℝ^{n₂}` into a single Euclidean vector in
`EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def joinEucl {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  toEucl (Fin.append x y)

lemma joinEucl_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    joinEucl x y = toEucl (Fin.append x y) := rfl

@[simp] lemma joinEucl_zero {n₁ n₂ : ℕ} :
    joinEucl (0 : Fin n₁ → ℝ) (0 : Fin n₂ → ℝ) = 0 := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [joinEucl_def]

@[simp] lemma joinEucl_add {n₁ n₂ : ℕ} (x₁ x₂ : Fin n₁ → ℝ) (y₁ y₂ : Fin n₂ → ℝ) :
    joinEucl (x₁ + x₂) (y₁ + y₂) = joinEucl x₁ y₁ + joinEucl x₂ y₂ := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [joinEucl_def]

@[simp] lemma joinEucl_smul {n₁ n₂ : ℕ} (r : ℝ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    joinEucl (r • x) (r • y) = r • joinEucl x y := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [joinEucl_def]

end Embeddings

/-! ### 2. Equality-constrained MIPs, slices, and Lagrangian relaxation -/

section PrimalMIP

variable {m n₁ n₂ : ℕ}

/-- Linear constraint operator `(x, y) ↦ A x + G y` for mixed-integer points. -/
def constraintMap (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) : Fin m → ℝ :=
  A *ᵥ intVec p.1 + G *ᵥ p.2

lemma constraintMap_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    constraintMap A G p = A *ᵥ intVec p.1 + G *ᵥ p.2 := rfl

@[simp, grind =] lemma constraintMap_apply (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (x : Fin n₁ → ℤ) (y : Fin n₂ → ℝ) :
    constraintMap A G (x, y) = A *ᵥ intVec x + G *ᵥ y := rfl

@[simp] lemma constraintMap_zero (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) :
    constraintMap A G 0 = 0 := by simp [constraintMap_def]

@[simp] lemma constraintMap_add (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (p q : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    constraintMap A G (p + q) = constraintMap A G p + constraintMap A G q := by
  simp only [constraintMap_def, Prod.fst_add, Prod.snd_add, intVec_add, mulVec_add]
  abel

lemma constraintMap_nsmul (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (k : ℕ) (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    constraintMap A G (k • p) = (k : ℝ) • constraintMap A G p := by
  rw [constraintMap_def, Prod.smul_fst, Prod.smul_snd, intVec_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ k p.2, mulVec_smul, mulVec_smul, ← smul_add, constraintMap_def]

/-- Linear objective `(x, y) ↦ cᵀ x + dᵀ y` for mixed-integer points. -/
def primalObj (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) : ℝ :=
  dotProduct c (intVec p.1) + dotProduct d p.2

lemma primalObj_def (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    primalObj c d p = dotProduct c (intVec p.1) + dotProduct d p.2 := rfl

@[simp, grind =] lemma primalObj_apply (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (x : Fin n₁ → ℤ) (y : Fin n₂ → ℝ) :
    primalObj c d (x, y) = dotProduct c (intVec x) + dotProduct d y := rfl

@[simp] lemma primalObj_zero (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) :
    primalObj c d 0 = 0 := by simp [primalObj_def]

@[simp] lemma primalObj_add (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (p q : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    primalObj c d (p + q) = primalObj c d p + primalObj c d q := by
  simp only [primalObj_def, Prod.fst_add, Prod.snd_add, intVec_add, dotProduct_add]
  ring

lemma primalObj_nsmul (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (k : ℕ) (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    primalObj c d (k • p) = (k : ℝ) * primalObj c d p := by
  rw [primalObj_def, Prod.smul_fst, Prod.smul_snd, intVec_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ k p.2, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_add, primalObj_def]

/-- Feasible set `{(x, y) ∈ M | A x + G y = b}` of the equality-constrained MIP. -/
def primalFeasible (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :=
  { p ∈ M | constraintMap A G p = b }

lemma primalFeasible_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    primalFeasible A G b M = { p ∈ M | constraintMap A G p = b } := rfl

@[simp, grind =] lemma mem_primalFeasible_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {b : Fin m → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ primalFeasible A G b M ↔ p ∈ M ∧ constraintMap A G p = b := .rfl

/-- Primal optimal value `z* = inf { cᵀ x + dᵀ y | A x + G y = b, (x, y) ∈ M }` in `EReal`. -/
noncomputable def primalOptVal (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) : EReal :=
  sInf ((fun p ↦ (primalObj c d p : EReal)) '' primalFeasible A G b M)

lemma primalOptVal_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    primalOptVal A G b c d M =
      sInf ((fun p ↦ (primalObj c d p : EReal)) '' primalFeasible A G b M) := rfl

/-- Set `Ω = { A x + G y | (x, y) ∈ M }` of equality-feasible right-hand sides. -/
def OmegaEq (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) : Set (Fin m → ℝ) :=
  { ω | ∃ p ∈ M, constraintMap A G p = ω }

lemma OmegaEq_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    OmegaEq A G M = { ω | ∃ p ∈ M, constraintMap A G p = ω } := rfl

@[simp, grind =] lemma mem_OmegaEq_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {ω : Fin m → ℝ} :
    ω ∈ OmegaEq A G M ↔ ∃ p ∈ M, constraintMap A G p = ω := .rfl

lemma zero_mem_OmegaEq (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    (0 : Fin m → ℝ) ∈ OmegaEq A G M :=
  ⟨0, M.zero_mem, constraintMap_zero A G⟩

lemma add_mem_OmegaEq {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {ω₁ ω₂ : Fin m → ℝ}
    (h₁ : ω₁ ∈ OmegaEq A G M) (h₂ : ω₂ ∈ OmegaEq A G M) :
    ω₁ + ω₂ ∈ OmegaEq A G M := by
  obtain ⟨p₁, hp₁, rfl⟩ := h₁
  obtain ⟨p₂, hp₂, rfl⟩ := h₂
  exact ⟨p₁ + p₂, M.add_mem hp₁ hp₂, constraintMap_add A G p₁ p₂⟩

/-- Set `Ω^≤ = { ω | ∃ (x, y) ∈ M, A x + G y ≤ ω }` of inequality-feasible right-hand sides. -/
def OmegaLe (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) : Set (Fin m → ℝ) :=
  { ω | ∃ p ∈ M, constraintMap A G p ≤ ω }

lemma OmegaLe_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    OmegaLe A G M = { ω | ∃ p ∈ M, constraintMap A G p ≤ ω } := rfl

@[simp, grind =] lemma mem_OmegaLe_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {ω : Fin m → ℝ} :
    ω ∈ OmegaLe A G M ↔ ∃ p ∈ M, constraintMap A G p ≤ ω := .rfl

lemma OmegaEq_subset_OmegaLe (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    OmegaEq A G M ⊆ OmegaLe A G M :=
  fun _ ⟨p, hp, hEq⟩ ↦ ⟨p, hp, hEq.le⟩

lemma zero_mem_OmegaLe (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    (0 : Fin m → ℝ) ∈ OmegaLe A G M :=
  OmegaEq_subset_OmegaLe A G M (zero_mem_OmegaEq A G M)

lemma add_mem_OmegaLe {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {ω₁ ω₂ : Fin m → ℝ}
    (h₁ : ω₁ ∈ OmegaLe A G M) (h₂ : ω₂ ∈ OmegaLe A G M) :
    ω₁ + ω₂ ∈ OmegaLe A G M := by
  obtain ⟨p₁, hp₁, hle₁⟩ := h₁
  obtain ⟨p₂, hp₂, hle₂⟩ := h₂
  refine ⟨p₁ + p₂, M.add_mem hp₁ hp₂, ?_⟩
  rw [constraintMap_add]
  exact add_le_add hle₁ hle₂

/-- Inequality-relaxed slice `M^≤(ω) = { (x, y) ∈ M | A x + G y ≤ ω }`. -/
def sliceLe (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (ω : Fin m → ℝ) :
    Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :=
  { p ∈ M | constraintMap A G p ≤ ω }

lemma sliceLe_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (ω : Fin m → ℝ) :
    sliceLe A G M ω = { p ∈ M | constraintMap A G p ≤ ω } := rfl

@[simp, grind =] lemma mem_sliceLe_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {ω : Fin m → ℝ} {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ sliceLe A G M ω ↔ p ∈ M ∧ constraintMap A G p ≤ ω := .rfl

lemma primalFeasible_subset_sliceLe (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    primalFeasible A G b M ⊆ sliceLe A G M b :=
  fun _ ⟨hp, hEq⟩ ↦ ⟨hp, hEq.le⟩

lemma zero_mem_sliceLe_zero (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) :
    (0 : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) ∈ sliceLe A G M 0 :=
  ⟨M.zero_mem, (constraintMap_zero A G).le⟩

lemma add_mem_sliceLe {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {ω₁ ω₂ : Fin m → ℝ}
    {p₁ p₂ : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)}
    (hp₁ : p₁ ∈ sliceLe A G M ω₁) (hp₂ : p₂ ∈ sliceLe A G M ω₂) :
    p₁ + p₂ ∈ sliceLe A G M (ω₁ + ω₂) := by
  refine ⟨M.add_mem hp₁.1 hp₂.1, ?_⟩
  rw [constraintMap_add]
  exact add_le_add hp₁.2 hp₂.2

/-- Lagrangian dual function `L(α) = inf { cᵀ x + dᵀ y + αᵀ (b - A x - G y) | (x, y) ∈ S }`
in `EReal`. -/
noncomputable def lagrangianVal (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (S : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) : EReal :=
  sInf ((fun p ↦ ((primalObj c d p + dotProduct α (b - constraintMap A G p) : ℝ) : EReal)) '' S)

lemma lagrangianVal_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (S : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (α : Fin m → ℝ) :
    lagrangianVal A G b c d S α =
      sInf ((fun p ↦
        ((primalObj c d p + dotProduct α (b - constraintMap A G p) : ℝ) : EReal)) '' S) := rfl

end PrimalMIP

/-! ### 3. Generator subadditive functions -/

section GeneratorFunctions

variable {m n₁ n₂ : ℕ}

/-- Generator subadditive function `F_α(ω) = αᵀ ω - sup { (Aᵀ α - c)ᵀ x + (Gᵀ α - d)ᵀ y :
(x, y) ∈ M^≤(ω) }` valued in `EReal`. -/
noncomputable def generatorFun (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) (ω : Fin m → ℝ) : EReal :=
  ((dotProduct α ω : ℝ) : EReal) -
    sSup ((fun p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) ↦
      ((dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α - d) p.2 : ℝ) : EReal)) ''
        sliceLe A G M ω)

lemma generatorFun_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) (ω : Fin m → ℝ) :
    generatorFun A G c d M α ω =
      ((dotProduct α ω : ℝ) : EReal) -
        sSup ((fun p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) ↦
          ((dotProduct (Aᵀ *ᵥ α - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α - d) p.2 : ℝ) : EReal)) ''
            sliceLe A G M ω) := rfl

/-- `F_α : Ω^≤ → ℝ` is well-defined (finite-valued) on `Ω^≤`. -/
def IsWellDefinedGenerator (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) : Prop :=
  ∀ ω ∈ OmegaLe A G M, generatorFun A G c d M α ω ≠ ⊥ ∧ generatorFun A G c d M α ω ≠ ⊤

lemma isWellDefinedGenerator_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) :
    IsWellDefinedGenerator A G c d M α =
      ∀ ω ∈ OmegaLe A G M, generatorFun A G c d M α ω ≠ ⊥ ∧ generatorFun A G c d M α ω ≠ ⊤ := rfl

/-- Real-valued extraction of `generatorFun` when well-defined. -/
noncomputable def generatorReal (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) (ω : Fin m → ℝ) : ℝ :=
  (generatorFun A G c d M α ω).toReal

lemma generatorReal_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (α : Fin m → ℝ) (ω : Fin m → ℝ) :
    generatorReal A G c d M α ω = (generatorFun A G c d M α ω).toReal := rfl

lemma IsWellDefinedGenerator.coe_generatorReal {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) {ω : Fin m → ℝ} (hω : ω ∈ OmegaLe A G M) :
    (generatorReal A G c d M α ω : EReal) = generatorFun A G c d M α ω :=
  EReal.coe_toReal (hwd ω hω).2 (hwd ω hω).1

lemma IsWellDefinedGenerator.le_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) {ω : Fin m → ℝ} (hω : ω ∈ OmegaLe A G M) (r : ℝ) :
    generatorReal A G c d M α ω ≤ r ↔ generatorFun A G c d M α ω ≤ (r : EReal) := by
  rw [← hwd.coe_generatorReal hω, EReal.coe_le_coe_iff]

lemma IsWellDefinedGenerator.ge_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) {ω : Fin m → ℝ} (hω : ω ∈ OmegaLe A G M) (r : ℝ) :
    r ≤ generatorReal A G c d M α ω ↔ (r : EReal) ≤ generatorFun A G c d M α ω := by
  rw [← hwd.coe_generatorReal hω, EReal.coe_le_coe_iff]

lemma IsWellDefinedGenerator.eq_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) {ω : Fin m → ℝ} (hω : ω ∈ OmegaLe A G M) (r : ℝ) :
    generatorReal A G c d M α ω = r ↔ generatorFun A G c d M α ω = (r : EReal) := by
  rw [← hwd.coe_generatorReal hω, EReal.coe_eq_coe_iff]

end GeneratorFunctions

/-! ### 4. Subadditive functions, directional derivatives, and subadditive dual -/

section SubadditiveDuality

/-- `f : E → ℝ` is subadditive on a domain `D ⊆ E` (`\mathcal{F}_D`). -/
def IsSubadditiveOn {E : Type*} [Add E] (D : Set E) (f : E → ℝ) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D → f (u + v) ≤ f u + f v

lemma isSubadditiveOn_def {E : Type*} [Add E] (D : Set E) (f : E → ℝ) :
    IsSubadditiveOn D f = ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D → f (u + v) ≤ f u + f v := rfl

@[simp, grind =] lemma isSubadditiveOn_iff {E : Type*} [Add E] {D : Set E} {f : E → ℝ} :
    IsSubadditiveOn D f ↔ ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D → f (u + v) ≤ f u + f v := .rfl

lemma isSubadditiveOn_univ_iff {E : Type*} [Add E] {f : E → ℝ} :
    IsSubadditiveOn Set.univ f ↔ Subadditive f :=
  ⟨fun h u v ↦ h u trivial v trivial trivial, fun h u _ v _ _ ↦ h u v⟩

lemma IsSubadditiveOn.zero_le_zero {E : Type*} [AddZeroClass E] {D : Set E} {f : E → ℝ}
    (hf : IsSubadditiveOn D f) (h0 : (0 : E) ∈ D) : 0 ≤ f 0 := by
  have h := hf 0 h0 0 h0 (by simpa using h0)
  rw [add_zero] at h
  linarith

/-- `I` is an integral generating set of an additive submonoid `M`. -/
def IsIntegralGeneratingSet {G : Type*} [AddCommMonoid G]
    (M : AddSubmonoid G) (I : Set G) : Prop :=
  I ⊆ (M : Set G) ∧ AddSubmonoid.closure I = M

lemma isIntegralGeneratingSet_def {G : Type*} [AddCommMonoid G]
    (M : AddSubmonoid G) (I : Set G) :
    IsIntegralGeneratingSet M I = (I ⊆ (M : Set G) ∧ AddSubmonoid.closure I = M) := rfl

@[simp, grind =] lemma isIntegralGeneratingSet_iff {G : Type*} [AddCommMonoid G]
    {M : AddSubmonoid G} {I : Set G} :
    IsIntegralGeneratingSet M I ↔ I ⊆ (M : Set G) ∧ AddSubmonoid.closure I = M := .rfl

lemma isIntegralGeneratingSet_self {G : Type*} [AddCommMonoid G] (M : AddSubmonoid G) :
    IsIntegralGeneratingSet M (M : Set G) :=
  ⟨Set.Subset.rfl, AddSubmonoid.closure_eq M⟩

/-- Equivalence with the finite nonnegative integer linear combination characterization: `I` is an
integral generating set of `M` iff `I ⊆ M` and every `x ∈ M` is a finite `ℕ`-linear combination of
elements of `I`. -/
theorem isIntegralGeneratingSet_iff_exists_finset_nsmul {G : Type*} [AddCommMonoid G]
    {M : AddSubmonoid G} {I : Set G} :
    IsIntegralGeneratingSet M I ↔
      I ⊆ (M : Set G) ∧
        ∀ x, x ∈ M ↔ ∃ (s : Finset G) (c : G → ℕ), (↑s : Set G) ⊆ I ∧ x = ∑ g ∈ s, c g • g := by
  have hcl : ∀ x : G, x ∈ AddSubmonoid.closure I ↔
      ∃ (s : Finset G) (c : G → ℕ), (↑s : Set G) ⊆ I ∧ x = ∑ g ∈ s, c g • g := by
    intro x; refine ⟨fun hx ↦ ?_, ?_⟩
    · classical
      induction hx using AddSubmonoid.closure_induction with
      | mem g hg => exact ⟨{g}, fun _ ↦ 1, by simpa using hg, by simp⟩
      | zero => exact ⟨∅, 0, by simp, by simp⟩
      | add y z _ _ ihy ihz =>
        rcases ihy with ⟨sy, cy, hsy, rfl⟩
        rcases ihz with ⟨sz, cz, hsz, rfl⟩
        refine ⟨sy ∪ sz, fun g ↦ (if g ∈ sy then cy g else 0) + (if g ∈ sz then cz g else 0),
          by intro g hg; simp only [Finset.mem_coe, Finset.mem_union] at hg
             exact hg.elim (fun h ↦ hsy h) (fun h ↦ hsz h), ?_⟩
        simp only [add_nsmul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
          · intro g _ hgs; simp [hgs]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
          · intro g _ hgs; simp [hgs]
    · rintro ⟨s, c, hs, rfl⟩
      exact sum_mem fun g hg ↦ nsmul_mem (AddSubmonoid.subset_closure (hs hg)) (c g)
  rw [isIntegralGeneratingSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, hcl x]
  · ext x; rw [hcl x, h x]

section DualProgram

variable {m n₁ n₂ : ℕ}

/-- Dual feasibility for the subadditive dual: `f` is subadditive
on `D`, satisfies `f 0 = 0`, and `f (A u + G v) ≤ cᵀ u + dᵀ v` for all `(u, v) ∈ I`. -/
def IsSubadditiveDualFeasible (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (D : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) : Prop :=
  IsSubadditiveOn D f ∧ f 0 = 0 ∧ ∀ p ∈ I, f (constraintMap A G p) ≤ primalObj c d p

lemma isSubadditiveDualFeasible_def (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (D : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) :
    IsSubadditiveDualFeasible A G c d I D f =
      (IsSubadditiveOn D f ∧ f 0 = 0 ∧ ∀ p ∈ I, f (constraintMap A G p) ≤ primalObj c d p) := rfl

@[simp, grind =] lemma isSubadditiveDualFeasible_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → ℝ} :
    IsSubadditiveDualFeasible A G c d I D f ↔
      IsSubadditiveOn D f ∧ f 0 = 0 ∧ ∀ p ∈ I, f (constraintMap A G p) ≤ primalObj c d p := .rfl

/-- Subadditive dual optimal value `ρ* = sup { f(b) | f dual feasible }` in `EReal`. -/
noncomputable def subadditiveDualOptVal (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (D : Set (Fin m → ℝ)) : EReal :=
  sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
    { f | IsSubadditiveDualFeasible A G c d I D f })

lemma subadditiveDualOptVal_def (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) (D : Set (Fin m → ℝ)) :
    subadditiveDualOptVal A G b c d I D =
      sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
        { f | IsSubadditiveDualFeasible A G c d I D f }) := rfl

end DualProgram

end SubadditiveDuality

/-! ### 5. Conic inequalities, conic monoids, and conic monotonicity -/

section Cones

/-- Conic inequality `x ⪰_K y`, defined as `x - y ∈ K`. -/
def conicGe {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (x y : E) : Prop :=
  x - y ∈ K

lemma conicGe_def {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (x y : E) :
    conicGe K x y = (x - y ∈ K) := rfl

@[simp, grind =] lemma conicGe_iff {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    {K : ProperCone ℝ E} {x y : E} :
    conicGe K x y ↔ x - y ∈ K := .rfl

lemma conicGe_refl {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (x : E) : conicGe K x x := by
  rw [conicGe_iff, sub_self]
  exact K.zero_mem

lemma conicGe_trans {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    {K : ProperCone ℝ E} {x y z : E} (hxy : conicGe K x y) (hyz : conicGe K y z) :
    conicGe K x z := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [conicGe_iff, h]
  exact K.add_mem hxy hyz

/-- The additive submonoid `K ∩ (ℤ^{n₁} × ℝ^{n₂})` of mixed-integer points in a cone
`K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))`. -/
def conicMixedIntMonoid {n₁ n₂ : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) where
  carrier := { p | joinEucl (intVec p.1) p.2 ∈ K }
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change joinEucl (intVec (p + q).1) (p + q).2 ∈ K
    rw [Prod.fst_add, Prod.snd_add, intVec_add, joinEucl_add]
    exact K.add_mem hp hq

@[simp, grind =] lemma mem_conicMixedIntMonoid_iff {n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ conicMixedIntMonoid K ↔ joinEucl (intVec p.1) p.2 ∈ K := .rfl

end Cones

end Papers.arxiv_2410_21467
