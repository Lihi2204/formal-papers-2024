module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02428.Preliminaries
public import PaperLib.Analysis.SignRegularity.OrderBounded
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Matrix.PEquiv

/-!
# Preserver Generators, Elementary Maps, and Direct Monomiality

Shared algebraic and matrix-theoretic infrastructure for classifying linear preservers of
sign-regular and strictly sign-regular matrices across arbitrary rectangular and square sizes:

* Nonempty generator-composition predicate `IsCompOf`, setwise invariance, and
  conjugation under linear equivalences.
* Elementary preserver maps on `Matrix (Fin m) (Fin n) ℝ` (`diagEquivLin`,
  `leftExchangeLin`, `rightExchangeLin`, `bothExchangeLin`,
  `castTransposeLin`, `hadamardLin`, `swapBottomRowLin`,
  `leftPermLin`, `rightPermLin`), transposition conjugation, and setwise invariance
  of sign-regular and strictly sign-regular classes.
* Direct Section 2 and Section 3 monomiality propositions for preservers of
  `IsSignRegularOfOrder r`, `IsSignRegular`, `IsSignRegularOfOrderWith r ε`, and
  `IsSignRegularWith ε` (for arbitrary `ε : ℕ → ℤˣ`).

## Main declarations

* `IsCompOf`, `isCompOf_def`, `isCompOf_iff`,
  `IsCompOf.single`, `IsCompOf.comp`, `IsCompOf.mono`,
  `IsCompOf.image_eq_of_forall`, `image_eq_of_inv`, `IsCompOf.conj`.
* `diagEquivLin`, `leftExchangeLin`, `rightExchangeLin`,
  `bothExchangeLin`, `castTransposeLin`, `hadamardLin`,
  `swapBottomRowLin`, `leftPermLin`, `rightPermLin`, and
  `Matrix.transposeLinearEquiv` conjugation and sign-regularity invariance lemmas.
* `isSignRegularOfOrderWith_single_one`, `isSignRegularOfOrderWith_neg_single_one`,
  `single_image_same_sign_of_preserves_isSignRegularOfOrder`,
  `single_image_same_sign_of_preserves_isSignRegular`,
  `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder`,
  `isPosMonomial_and_exists_perm_of_preserves_isSignRegular`,
  `image_isSignRegularOfOrderWith_negSign_iff`, `image_isSignRegularWith_negSign_iff`,
  `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith`,
  `isPosMonomial_and_exists_perm_of_preserves_isSignRegularWith`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - `\label{D}`, `\label{Theorem_SSR2}` generator maps ->
    `IsCompOf`, `diagEquivLin`, `leftExchangeLin`,
    `rightExchangeLin`, `bothExchangeLin`, `castTransposeLin`,
    `hadamardLin`, `swapBottomRowLin`, `leftPermLin`, `rightPermLin`
  - `\label{SR_square_image_same_epsilon_1_sign}` ->
    `single_image_same_sign_of_preserves_isSignRegularOfOrder`,
    `single_image_same_sign_of_preserves_isSignRegular`
  - `\label{Ato-Awlog}` -> `Matrix.image_isSignRegularOfOrder_neg_comp_iff`,
    `image_isSignRegularOfOrderWith_negSign_iff`
  - `\label{SR_square_monomial}`, `\label{Sij_singleton}` ->
    `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder`,
    `isPosMonomial_and_exists_perm_of_preserves_isSignRegular`
  - `\label{SR_epsilon_monomial}` ->
    `isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith`,
    `isPosMonomial_and_exists_perm_of_preserves_isSignRegularWith`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Nonempty generator-composition predicate and setwise invariance -/

section GeneratorComposition

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- `IsCompOf G L` states that `L` is the composition of one or more maps from `G`. -/
def IsCompOf (G : Set (M →ₗ[R] M)) (L : M →ₗ[R] M) : Prop :=
  ∃ l : List (M →ₗ[R] M), l ≠ [] ∧ (∀ g ∈ l, g ∈ G) ∧ l.foldr LinearMap.comp LinearMap.id = L

theorem isCompOf_def (G : Set (M →ₗ[R] M)) (L : M →ₗ[R] M) :
    IsCompOf G L ↔
      ∃ l : List (M →ₗ[R] M),
        l ≠ [] ∧ (∀ g ∈ l, g ∈ G) ∧ l.foldr LinearMap.comp LinearMap.id = L :=
  Iff.rfl

@[simp, grind =] theorem isCompOf_iff (G : Set (M →ₗ[R] M)) (L : M →ₗ[R] M) :
    IsCompOf G L ↔
      ∃ l : List (M →ₗ[R] M),
        l ≠ [] ∧ (∀ g ∈ l, g ∈ G) ∧ l.foldr LinearMap.comp LinearMap.id = L :=
  Iff.rfl

/-- Any element of `G` belongs to `IsCompOf G`. -/
theorem IsCompOf.single {G : Set (M →ₗ[R] M)} {g : M →ₗ[R] M} (hg : g ∈ G) :
    IsCompOf G g :=
  ⟨[g], List.cons_ne_nil _ _, by simp [hg], by simp⟩

private lemma foldr_comp_append (l₁ l₂ : List (M →ₗ[R] M)) :
    (l₁ ++ l₂).foldr LinearMap.comp LinearMap.id =
      (l₁.foldr LinearMap.comp LinearMap.id).comp (l₂.foldr LinearMap.comp LinearMap.id) := by
  induction l₁ with
  | nil => ext x; simp
  | cons g tl ih => simp only [List.cons_append, List.foldr_cons, ih]; rfl

/-- `IsCompOf G` is closed under composition of linear endomorphisms. -/
theorem IsCompOf.comp {G : Set (M →ₗ[R] M)} {L₁ L₂ : M →ₗ[R] M}
    (h₁ : IsCompOf G L₁) (h₂ : IsCompOf G L₂) :
    IsCompOf G (L₁.comp L₂) := by
  obtain ⟨l₁, hl₁_ne, hl₁_mem, rfl⟩ := h₁
  obtain ⟨l₂, _, hl₂_mem, rfl⟩ := h₂
  refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁_ne l₂, ?_, foldr_comp_append l₁ l₂⟩
  intro g hg
  rcases List.mem_append.mp hg with hg₁ | hg₂
  · exact hl₁_mem g hg₁
  · exact hl₂_mem g hg₂

/-- Monotonicity of `IsCompOf` in the generator set. -/
theorem IsCompOf.mono {G₁ G₂ : Set (M →ₗ[R] M)} {L : M →ₗ[R] M}
    (hG : G₁ ⊆ G₂) (hL : IsCompOf G₁ L) : IsCompOf G₂ L := by
  obtain ⟨l, hl_ne, hl_mem, hfold⟩ := hL
  exact ⟨l, hl_ne, fun g hg ↦ hG (hl_mem g hg), hfold⟩

/-- If every generator in `G` maps `S` onto `S`, then so does any nonempty composition from `G`. -/
theorem IsCompOf.image_eq_of_forall {G : Set (M →ₗ[R] M)} {S : Set M} {L : M →ₗ[R] M}
    (hG : ∀ g ∈ G, g '' S = S) (hL : IsCompOf G L) : L '' S = S := by
  obtain ⟨l, _, hl_mem, rfl⟩ := hL
  suffices ∀ l' : List (M →ₗ[R] M), (∀ g ∈ l', g ∈ G) →
      ((l'.foldr LinearMap.comp (LinearMap.id : M →ₗ[R] M) : M →ₗ[R] M)) '' S = S from
    this l hl_mem
  intro l' hl'
  induction l' with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldr_cons, LinearMap.coe_comp, Set.image_comp]
    rw [ih fun h hh ↦ hl' h (List.mem_cons_of_mem g hh),
      hG g (hl' g List.mem_cons_self)]

/-- If two mutually inverse linear maps both map `S` into `S`, then `g₁ '' S = S`. -/
theorem image_eq_of_inv {S : Set M} {g₁ g₂ : M →ₗ[R] M}
    (h₁₂ : g₁.comp g₂ = LinearMap.id)
    (hS₁ : ∀ x ∈ S, g₁ x ∈ S) (hS₂ : ∀ x ∈ S, g₂ x ∈ S) : g₁ '' S = S := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hS₁ x hx, fun hy ↦ ⟨g₂ y, hS₂ y hy, LinearMap.congr_fun h₁₂ y⟩⟩

private lemma foldr_conj (e : M ≃ₗ[R] N) (l : List (M →ₗ[R] M)) :
    (l.map fun g ↦ e.toLinearMap.comp (g.comp e.symm.toLinearMap)).foldr
        LinearMap.comp LinearMap.id =
      e.toLinearMap.comp ((l.foldr LinearMap.comp LinearMap.id).comp e.symm.toLinearMap) := by
  induction l with
  | nil => ext y; simp
  | cons g tl ih => simp only [List.map_cons, List.foldr_cons, ih]; ext y; simp

/-- Conjugating a nonempty composition of generators in `G` by a linear equivalence `e` yields a
nonempty composition of the conjugated generators. -/
theorem IsCompOf.conj (e : M ≃ₗ[R] N) {G : Set (M →ₗ[R] M)} {L : M →ₗ[R] M}
    (hL : IsCompOf G L) :
    IsCompOf {g' | ∃ g ∈ G, g' = e.toLinearMap.comp (g.comp e.symm.toLinearMap)}
      (e.toLinearMap.comp (L.comp e.symm.toLinearMap)) := by
  obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hL
  refine ⟨l.map fun g ↦ e.toLinearMap.comp (g.comp e.symm.toLinearMap),
    fun h ↦ hl_ne (List.map_eq_nil_iff.mp h), ?_, foldr_conj e l⟩
  intro g' hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  exact ⟨g, hl_mem g hg, rfl⟩

end GeneratorComposition

/-! ### 2. Elementary preserver linear maps on `Matrix (Fin m) (Fin n) ℝ` -/


section ElementaryPreservers

/-- Two-sided diagonal equivalence `A ↦ diagonal d₁ * A * diagonal d₂`. -/
def diagEquivLin {m n : ℕ} (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Matrix.diagonal d₁ * A * Matrix.diagonal d₂
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem diagEquivLin_def {m n : ℕ} (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    diagEquivLin d₁ d₂ A = Matrix.diagonal d₁ * A * Matrix.diagonal d₂ := rfl

@[simp, grind =] theorem diagEquivLin_apply {m n : ℕ} (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    diagEquivLin d₁ d₂ A i j = d₁ i * A i j * d₂ j := by
  rw [diagEquivLin_def, mul_diagonal, diagonal_mul]

@[simp] theorem diagEquivLin_one_one (m n : ℕ) :
    diagEquivLin (1 : Fin m → ℝ) (1 : Fin n → ℝ) = LinearMap.id := by ext A i j; simp

@[simp] theorem diagEquivLin_comp {m n : ℕ} (d₁ d₁' : Fin m → ℝ) (d₂ d₂' : Fin n → ℝ) :
    (diagEquivLin d₁ d₂).comp (diagEquivLin d₁' d₂') = diagEquivLin (d₁ * d₁') (d₂ * d₂') := by
  ext A i j; simp only [LinearMap.comp_apply, diagEquivLin_apply, Pi.mul_apply]; ring

/-- Two-sided inverse of `diagEquivLin d₁ d₂` when `d₁` and `d₂` are nonzero entrywise. -/
theorem diagEquivLin_comp_inv {m n : ℕ} {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ}
    (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    (diagEquivLin d₁ d₂).comp (diagEquivLin d₁⁻¹ d₂⁻¹) = LinearMap.id ∧
      (diagEquivLin d₁⁻¹ d₂⁻¹).comp (diagEquivLin d₁ d₂) = LinearMap.id := by
  have h1 : d₁ * d₁⁻¹ = 1 := funext fun i ↦ mul_inv_cancel₀ (hd₁ i)
  have h2 : d₂ * d₂⁻¹ = 1 := funext fun j ↦ mul_inv_cancel₀ (hd₂ j)
  have h3 : d₁⁻¹ * d₁ = 1 := funext fun i ↦ inv_mul_cancel₀ (hd₁ i)
  have h4 : d₂⁻¹ * d₂ = 1 := funext fun j ↦ inv_mul_cancel₀ (hd₂ j)
  rw [diagEquivLin_comp, diagEquivLin_comp, h1, h2, h3, h4, diagEquivLin_one_one]
  exact ⟨rfl, rfl⟩

/-- Equivalence between `L = diagEquivLin d₁ d₂` (`d₁, d₂ > 0`) and positive diagonal matrices
`F, E` (`∀ i ≠ j, F i j = 0`, `∀ i, 0 < F i i`, etc.) with `∀ A, L A = F * A * E`. -/
theorem exists_pos_diagEquivLin_iff_exists_diag {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ L = diagEquivLin d₁ d₂) ↔
      ∃ (F : Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, i ≠ j → F i j = 0) ∧ (∀ i j, i ≠ j → E i j = 0) ∧
          (∀ i, 0 < F i i) ∧ (∀ j, 0 < E j j) ∧ ∀ A, L A = F * A * E := by
  constructor
  · rintro ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    refine ⟨Matrix.diagonal d₁, Matrix.diagonal d₂,
      fun i j h ↦ diagonal_apply_ne d₁ h, fun i j h ↦ diagonal_apply_ne d₂ h,
      fun i ↦ by simpa using hd₁ i, fun j ↦ by simpa using hd₂ j, fun _ ↦ rfl⟩
  · rintro ⟨F, E, hF, hE, hFpos, hEpos, hL⟩
    refine ⟨F.diag, E.diag, hFpos, hEpos, ?_⟩
    have hFd : Matrix.diagonal F.diag = F := by
      ext i j; by_cases hij : i = j <;> simp [hij, hF]
    have hEd : Matrix.diagonal E.diag = E := by
      ext i j; by_cases hij : i = j <;> simp [hij, hE]
    ext A i j
    rw [hL A, diagEquivLin_def, hFd, hEd]

/-- Left multiplication by the exchange matrix `A ↦ exchangeMatrix m ℝ * A`. -/
def leftExchangeLin (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Matrix.exchangeMatrix m ℝ * A
  map_add' A B := Matrix.mul_add _ A B
  map_smul' c A := by simp [Matrix.mul_smul]

theorem leftExchangeLin_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    leftExchangeLin m n A = Matrix.exchangeMatrix m ℝ * A := rfl

@[simp, grind =] theorem leftExchangeLin_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : leftExchangeLin m n A i j = A (Fin.rev i) j := by
  rw [leftExchangeLin_def, exchangeMatrix_mul, submatrix_apply, id_eq]

@[simp] theorem leftExchangeLin_comp_self (m n : ℕ) :
    (leftExchangeLin m n).comp (leftExchangeLin m n) = LinearMap.id := by ext A i j; simp

/-- Right multiplication by the exchange matrix `A ↦ A * exchangeMatrix n ℝ`. -/
def rightExchangeLin (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := A * Matrix.exchangeMatrix n ℝ
  map_add' A B := Matrix.add_mul A B _
  map_smul' c A := by simp [Matrix.smul_mul]

theorem rightExchangeLin_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rightExchangeLin m n A = A * Matrix.exchangeMatrix n ℝ := rfl

@[simp, grind =] theorem rightExchangeLin_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : rightExchangeLin m n A i j = A i (Fin.rev j) := by
  rw [rightExchangeLin_def, mul_exchangeMatrix, submatrix_apply, id_eq]

@[simp] theorem rightExchangeLin_comp_self (m n : ℕ) :
    (rightExchangeLin m n).comp (rightExchangeLin m n) = LinearMap.id := by ext A i j; simp

/-- Two-sided exchange multiplication `A ↦ exchangeMatrix m ℝ * A * exchangeMatrix n ℝ`. -/
def bothExchangeLin (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Matrix.exchangeMatrix m ℝ * A * Matrix.exchangeMatrix n ℝ
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem bothExchangeLin_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    bothExchangeLin m n A = Matrix.exchangeMatrix m ℝ * A * Matrix.exchangeMatrix n ℝ := rfl

theorem bothExchangeLin_eq_submatrix_rev (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    bothExchangeLin m n A = A.submatrix Fin.rev Fin.rev := by
  ext i j; rw [bothExchangeLin_def, mul_exchangeMatrix, exchangeMatrix_mul]; rfl

@[simp, grind =] theorem bothExchangeLin_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : bothExchangeLin m n A i j = A (Fin.rev i) (Fin.rev j) := by
  rw [bothExchangeLin_eq_submatrix_rev, submatrix_apply]

theorem bothExchangeLin_eq_comp (m n : ℕ) :
    bothExchangeLin m n = (leftExchangeLin m n).comp (rightExchangeLin m n) := by ext A i j; simp

@[simp] theorem bothExchangeLin_comp_self (m n : ℕ) :
    (bothExchangeLin m n).comp (bothExchangeLin m n) = LinearMap.id := by ext A i j; simp

/-- Casted transposition on `Matrix (Fin m) (Fin n) ℝ` when `h : m = n`. -/
def castTransposeLin {m n : ℕ} (h : m = n) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Aᵀ.submatrix (Fin.cast h) (Fin.cast h.symm)
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp

theorem castTransposeLin_def {m n : ℕ} (h : m = n) (A : Matrix (Fin m) (Fin n) ℝ) :
    castTransposeLin h A = Aᵀ.submatrix (Fin.cast h) (Fin.cast h.symm) := rfl

@[simp, grind =] theorem castTransposeLin_apply {m n : ℕ} (h : m = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    castTransposeLin h A i j = A (Fin.cast h.symm j) (Fin.cast h i) := rfl

@[simp] theorem castTransposeLin_rfl_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    castTransposeLin (rfl : n = n) A = Aᵀ := rfl

theorem castTransposeLin_rfl (n : ℕ) :
    castTransposeLin (rfl : n = n) =
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap := rfl

@[simp] theorem castTransposeLin_comp_self {m n : ℕ} (h : m = n) :
    (castTransposeLin h).comp (castTransposeLin h) = LinearMap.id := by ext A i j; simp

/-- Hadamard multiplication `A ↦ H ⊙ A`. -/
def hadamardLin {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := Matrix.hadamard H A
  map_add' A B := Matrix.hadamard_add H A B
  map_smul' c A := by simp

theorem hadamardLin_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    hadamardLin H A = Matrix.hadamard H A := rfl

@[simp, grind =] theorem hadamardLin_apply {m n : ℕ} (H A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : hadamardLin H A i j = H i j * A i j := rfl

@[simp] theorem hadamardLin_comp {m n : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin n) ℝ) :
    (hadamardLin H₁).comp (hadamardLin H₂) = hadamardLin (Matrix.hadamard H₁ H₂) := by
  ext A i j; simp [mul_assoc]

/-- Two-sided inverse of `hadamardLin H` when every entry of `H` is nonzero. -/
theorem hadamardLin_comp_inv {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} (hH : ∀ i j, H i j ≠ 0) :
    (hadamardLin H).comp (hadamardLin (Matrix.of fun i j ↦ (H i j)⁻¹)) = LinearMap.id ∧
      (hadamardLin (Matrix.of fun i j ↦ (H i j)⁻¹)).comp (hadamardLin H) = LinearMap.id := by
  constructor <;> · ext A i j; simp [hH i j]

/-- The `2 × 2` bottom-row entry swap `[[a₁₁, a₁₂], [a₂₁, a₂₂]] ↦ [[a₁₁, a₁₂], [a₂₂, a₂₁]]`. -/
def swapBottomRowLin : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun A := Matrix.of fun i j ↦ if i = 1 then A 1 (Fin.rev j) else A i j
  map_add' A B := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c A := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

theorem swapBottomRowLin_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    swapBottomRowLin A = Matrix.of fun i j ↦ if i = 1 then A 1 (Fin.rev j) else A i j := rfl

@[simp, grind =] theorem swapBottomRowLin_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    swapBottomRowLin A i j = if i = 1 then A 1 (Fin.rev j) else A i j := rfl

@[simp] theorem swapBottomRowLin_comp_self :
    swapBottomRowLin.comp swapBottomRowLin = LinearMap.id := by
  ext A i j; fin_cases i <;> fin_cases j <;> simp

/-- Left multiplication by a permutation matrix `A ↦ σ.toPEquiv.toMatrix * A`. -/
def leftPermLin {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := σ.toPEquiv.toMatrix * A
  map_add' A B := Matrix.mul_add _ A B
  map_smul' c A := by simp [Matrix.mul_smul]

theorem leftPermLin_def {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) :
    leftPermLin n σ A = σ.toPEquiv.toMatrix * A := rfl

theorem leftPermLin_eq_submatrix {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) : leftPermLin n σ A = A.submatrix σ id :=
  PEquiv.toMatrix_toPEquiv_mul σ A

@[simp, grind =] theorem leftPermLin_apply {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    leftPermLin n σ A i j = A (σ i) j := by
  rw [leftPermLin_eq_submatrix, submatrix_apply, id_eq]

@[simp] theorem leftPermLin_comp_symm {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m)) :
    (leftPermLin n σ).comp (leftPermLin n σ.symm) = LinearMap.id ∧
      (leftPermLin n σ.symm).comp (leftPermLin n σ) = LinearMap.id := by
  constructor <;> · ext A i j; simp

/-- Right multiplication by a permutation matrix `A ↦ A * τ.toPEquiv.toMatrix`. -/
def rightPermLin (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun A := A * τ.toPEquiv.toMatrix
  map_add' A B := Matrix.add_mul A B _
  map_smul' c A := by simp [Matrix.smul_mul]

theorem rightPermLin_def (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    rightPermLin m τ A = A * τ.toPEquiv.toMatrix := rfl

theorem rightPermLin_eq_submatrix (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) : rightPermLin m τ A = A.submatrix id τ.symm :=
  PEquiv.mul_toMatrix_toPEquiv A τ

@[simp, grind =] theorem rightPermLin_apply (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rightPermLin m τ A i j = A i (τ.symm j) := by
  rw [rightPermLin_eq_submatrix, submatrix_apply, id_eq]

@[simp] theorem rightPermLin_comp_symm (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (rightPermLin m τ).comp (rightPermLin m τ.symm) = LinearMap.id ∧
      (rightPermLin m τ.symm).comp (rightPermLin m τ) = LinearMap.id := by
  constructor <;> · ext A i j; simp

/-- Conjugating `diagEquivLin d₁ d₂` by matrix transposition swaps the left and right diagonal
weights. -/
theorem transposeLinearEquiv_conj_diagEquivLin {m n : ℕ} (d₁ : Fin m → ℝ)
    (d₂ : Fin n → ℝ) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((diagEquivLin d₁ d₂).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      diagEquivLin d₂ d₁ := by
  ext A i j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transposeLinearEquiv_symm,
    transposeLinearEquiv_apply, diagEquivLin_apply]
  have h1 : (transposeAddEquiv (Fin m) (Fin n) ℝ).toFun
      ((diagEquivLin d₁ d₂) ((transposeAddEquiv (Fin n) (Fin m) ℝ).toFun A)) i j =
      d₁ j * A i j * d₂ i := by
    simp [transposeAddEquiv, diagEquivLin_apply]
  rw [h1]
  ring

/-- Conjugating `-LinearMap.id` by matrix transposition yields `-LinearMap.id`. -/
theorem transposeLinearEquiv_conj_neg_id (m n : ℕ) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((-LinearMap.id).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      -LinearMap.id := by ext A i j; simp

/-- Conjugating `leftExchangeLin m n` by matrix transposition yields `rightExchangeLin n m`. -/
theorem transposeLinearEquiv_conj_leftExchangeLin (m n : ℕ) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((leftExchangeLin m n).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      rightExchangeLin n m := by ext A i j; simp

/-- Conjugating `rightExchangeLin m n` by matrix transposition yields `leftExchangeLin n m`. -/
theorem transposeLinearEquiv_conj_rightExchangeLin (m n : ℕ) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((rightExchangeLin m n).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      leftExchangeLin n m := by ext A i j; simp

/-- Conjugating `bothExchangeLin m n` by matrix transposition yields `bothExchangeLin n m`. -/
theorem transposeLinearEquiv_conj_bothExchangeLin (m n : ℕ) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((bothExchangeLin m n).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      bothExchangeLin n m := by ext A i j; simp

/-- Conjugating `leftPermLin n σ` by matrix transposition yields `rightPermLin n σ.symm`. -/
theorem transposeLinearEquiv_conj_leftPermLin {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m)) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((leftPermLin n σ).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      rightPermLin n σ.symm := by ext A i j; simp

/-- Conjugating `rightPermLin m τ` by matrix transposition yields `leftPermLin m τ.symm`. -/
theorem transposeLinearEquiv_conj_rightPermLin (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
      ((rightPermLin m τ).comp
        (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap) =
      leftPermLin m τ.symm := by ext A i j; simp

end ElementaryPreservers

/-! ### 3. Setwise invariance of sign-regular classes under elementary preservers -/

section ElementaryPreserverInvariance

private lemma image_eq_of_involutive_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V →ₗ[ℝ] V} (hinv : g.comp g = LinearMap.id) {P : V → Prop}
    (hP : ∀ x, P (g x) ↔ P x) : g '' {x | P x} = {x | P x} :=
  image_eq_of_inv hinv (fun x hx ↦ (hP x).mpr hx) (fun x hx ↦ (hP x).mpr hx)

private lemma image_diagEquivLin_eq {m n : ℕ} {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) {P : Matrix (Fin m) (Fin n) ℝ → Prop}
    (hiff : ∀ (u₁ : Fin m → ℝ) (u₂ : Fin n → ℝ), (∀ i, 0 < u₁ i) → (∀ j, 0 < u₂ j) →
      ∀ A, P (Matrix.diagonal u₁ * A * Matrix.diagonal u₂) ↔ P A) :
    diagEquivLin d₁ d₂ '' {A | P A} = {A | P A} :=
  have ⟨h12, _⟩ := diagEquivLin_comp_inv (fun i ↦ (hd₁ i).ne') (fun j ↦ (hd₂ j).ne')
  image_eq_of_inv h12
    (fun A hA ↦ (hiff d₁ d₂ hd₁ hd₂ A).mpr hA)
    (fun A hA ↦ (hiff d₁⁻¹ d₂⁻¹ (fun i ↦ inv_pos.mpr (hd₁ i))
      (fun j ↦ inv_pos.mpr (hd₂ j)) A).mpr hA)

theorem image_diagEquivLin_isSignRegularOfOrderWith {m n r : ℕ} (ε : ℕ → ℤˣ)
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε} :=
  image_diagEquivLin_eq hd₁ hd₂ fun _ _ h₁ h₂ A ↦
    isSignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff r ε A h₁ h₂

theorem image_diagEquivLin_isStrictlySignRegularOfOrderWith {m n r : ℕ} (ε : ℕ → ℤˣ)
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ ''
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrderWith r ε} =
      {A | A.IsStrictlySignRegularOfOrderWith r ε} :=
  image_diagEquivLin_eq hd₁ hd₂ fun _ _ h₁ h₂ A ↦
    isStrictlySignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff r ε A h₁ h₂

theorem image_diagEquivLin_isSignRegularOfOrder {m n r : ℕ}
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r} :=
  image_diagEquivLin_eq hd₁ hd₂ fun _ _ h₁ h₂ A ↦
    isSignRegularOfOrder_diagonal_mul_mul_diagonal_iff r A h₁ h₂

theorem image_diagEquivLin_isStrictlySignRegularOfOrder {m n r : ℕ}
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A | A.IsStrictlySignRegularOfOrder r} :=
  image_diagEquivLin_eq hd₁ hd₂ fun _ _ h₁ h₂ A ↦
    isStrictlySignRegularOfOrder_diagonal_mul_mul_diagonal_iff r A h₁ h₂

theorem image_diagEquivLin_isSignRegularWith {m n : ℕ} (ε : ℕ → ℤˣ)
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularWith ε} := by
  simpa using image_diagEquivLin_isSignRegularOfOrderWith (r := min m n) ε hd₁ hd₂

theorem image_diagEquivLin_isStrictlySignRegularWith {m n : ℕ} (ε : ℕ → ℤˣ)
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularWith ε} =
      {A | A.IsStrictlySignRegularWith ε} := by
  simpa using image_diagEquivLin_isStrictlySignRegularOfOrderWith (r := min m n) ε hd₁ hd₂

theorem image_diagEquivLin_isSignRegular {m n : ℕ}
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} := by
  simpa using image_diagEquivLin_isSignRegularOfOrder (r := min m n) hd₁ hd₂

theorem image_diagEquivLin_isStrictlySignRegular {m n : ℕ}
    {d₁ : Fin m → ℝ} {d₂ : Fin n → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    diagEquivLin d₁ d₂ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular} := by
  simpa using image_diagEquivLin_isStrictlySignRegularOfOrder (r := min m n) hd₁ hd₂

theorem image_neg_id_isSignRegularOfOrder (m n r : ℕ) :
    (-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) ''
        {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} :=
  image_eq_of_involutive_iff (by ext A; simp) fun A ↦ isSignRegularOfOrder_neg_iff r A

theorem image_neg_id_isStrictlySignRegularOfOrder (m n r : ℕ) :
    (-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) ''
        {A | A.IsStrictlySignRegularOfOrder r} = {A | A.IsStrictlySignRegularOfOrder r} :=
  image_eq_of_involutive_iff (by ext A; simp) fun A ↦ isStrictlySignRegularOfOrder_neg_iff r A

theorem image_neg_id_isSignRegular (m n : ℕ) :
    (-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) ''
        {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
  simp

theorem image_neg_id_isStrictlySignRegular (m n : ℕ) :
    (-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) ''
        {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} := by
  simp

theorem image_leftExchangeLin_isSignRegularOfOrder (m n r : ℕ) :
    leftExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r} :=
  image_eq_of_involutive_iff (leftExchangeLin_comp_self m n) fun A ↦
    isSignRegularOfOrder_exchangeMatrix_mul_iff r A

theorem image_leftExchangeLin_isStrictlySignRegularOfOrder (m n r : ℕ) :
    leftExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A | A.IsStrictlySignRegularOfOrder r} :=
  image_eq_of_involutive_iff (leftExchangeLin_comp_self m n) fun A ↦
    isStrictlySignRegularOfOrder_exchangeMatrix_mul_iff r A

theorem image_leftExchangeLin_isSignRegular (m n : ℕ) :
    leftExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} := by
  simpa using image_leftExchangeLin_isSignRegularOfOrder m n (min m n)

theorem image_leftExchangeLin_isStrictlySignRegular (m n : ℕ) :
    leftExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular} := by
  simpa using image_leftExchangeLin_isStrictlySignRegularOfOrder m n (min m n)

theorem image_rightExchangeLin_isSignRegularOfOrder (m n r : ℕ) :
    rightExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r} :=
  image_eq_of_involutive_iff (rightExchangeLin_comp_self m n) fun A ↦
    isSignRegularOfOrder_mul_exchangeMatrix_iff r A

theorem image_rightExchangeLin_isStrictlySignRegularOfOrder (m n r : ℕ) :
    rightExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A | A.IsStrictlySignRegularOfOrder r} :=
  image_eq_of_involutive_iff (rightExchangeLin_comp_self m n) fun A ↦
    isStrictlySignRegularOfOrder_mul_exchangeMatrix_iff r A

theorem image_rightExchangeLin_isSignRegular (m n : ℕ) :
    rightExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} := by
  simpa using image_rightExchangeLin_isSignRegularOfOrder m n (min m n)

theorem image_rightExchangeLin_isStrictlySignRegular (m n : ℕ) :
    rightExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular} := by
  simpa using image_rightExchangeLin_isStrictlySignRegularOfOrder m n (min m n)

theorem image_bothExchangeLin_isSignRegularOfOrderWith (m n r : ℕ) (ε : ℕ → ℤˣ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε} :=
  image_eq_of_involutive_iff (bothExchangeLin_comp_self m n) fun A ↦ by
    rw [bothExchangeLin_eq_submatrix_rev, isSignRegularOfOrderWith_rev_iff]

theorem image_bothExchangeLin_isStrictlySignRegularOfOrderWith (m n r : ℕ) (ε : ℕ → ℤˣ) :
    bothExchangeLin m n ''
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrderWith r ε} =
      {A | A.IsStrictlySignRegularOfOrderWith r ε} :=
  image_eq_of_involutive_iff (bothExchangeLin_comp_self m n) fun A ↦ by
    rw [bothExchangeLin_eq_submatrix_rev, isStrictlySignRegularOfOrderWith_rev_iff]

theorem image_bothExchangeLin_isSignRegularOfOrder (m n r : ℕ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r} :=
  image_eq_of_involutive_iff (bothExchangeLin_comp_self m n) fun A ↦ by
    rw [bothExchangeLin_eq_submatrix_rev, isSignRegularOfOrder_rev_iff]

theorem image_bothExchangeLin_isStrictlySignRegularOfOrder (m n r : ℕ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A | A.IsStrictlySignRegularOfOrder r} :=
  image_eq_of_involutive_iff (bothExchangeLin_comp_self m n) fun A ↦ by
    rw [bothExchangeLin_eq_submatrix_rev, isStrictlySignRegularOfOrder_rev_iff]

theorem image_bothExchangeLin_isSignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularWith ε} := by
  simpa using image_bothExchangeLin_isSignRegularOfOrderWith m n (min m n) ε

theorem image_bothExchangeLin_isStrictlySignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularWith ε} =
      {A | A.IsStrictlySignRegularWith ε} := by
  simpa using image_bothExchangeLin_isStrictlySignRegularOfOrderWith m n (min m n) ε

theorem image_bothExchangeLin_isSignRegular (m n : ℕ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} := by
  simpa using image_bothExchangeLin_isSignRegularOfOrder m n (min m n)

theorem image_bothExchangeLin_isStrictlySignRegular (m n : ℕ) :
    bothExchangeLin m n '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular} := by
  simpa using image_bothExchangeLin_isStrictlySignRegularOfOrder m n (min m n)

@[simp] theorem isSignRegularOfOrderWith_castTransposeLin_iff {m n : ℕ} (h : m = n) (r : ℕ)
    (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsSignRegularOfOrderWith r ε ↔ A.IsSignRegularOfOrderWith r ε := by
  subst h; simp

@[simp] theorem isStrictlySignRegularOfOrderWith_castTransposeLin_iff {m n : ℕ} (h : m = n)
    (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r ε := by
  subst h; simp

@[simp] theorem isSignRegularOfOrder_castTransposeLin_iff {m n : ℕ} (h : m = n) (r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  subst h; simp

@[simp] theorem isStrictlySignRegularOfOrder_castTransposeLin_iff {m n : ℕ} (h : m = n) (r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r := by
  subst h; simp

@[simp] theorem isSignRegularWith_castTransposeLin_iff {m n : ℕ} (h : m = n) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsSignRegularWith ε ↔ A.IsSignRegularWith ε := by
  subst h; simp

@[simp] theorem isStrictlySignRegularWith_castTransposeLin_iff {m n : ℕ} (h : m = n) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsStrictlySignRegularWith ε ↔ A.IsStrictlySignRegularWith ε := by
  subst h; simp

@[simp] theorem isSignRegular_castTransposeLin_iff {m n : ℕ} (h : m = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsSignRegular ↔ A.IsSignRegular := by
  subst h; simp

@[simp] theorem isStrictlySignRegular_castTransposeLin_iff {m n : ℕ} (h : m = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (castTransposeLin h A).IsStrictlySignRegular ↔ A.IsStrictlySignRegular := by
  subst h; simp

theorem image_castTransposeLin_isSignRegularOfOrderWith {m n : ℕ} (h : m = n) (r : ℕ)
    (ε : ℕ → ℤˣ) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isSignRegularOfOrderWith_castTransposeLin_iff h r ε A

theorem image_castTransposeLin_isStrictlySignRegularOfOrderWith {m n : ℕ} (h : m = n) (r : ℕ)
    (ε : ℕ → ℤˣ) :
    castTransposeLin h ''
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrderWith r ε} =
      {A | A.IsStrictlySignRegularOfOrderWith r ε} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isStrictlySignRegularOfOrderWith_castTransposeLin_iff h r ε A

theorem image_castTransposeLin_isSignRegularOfOrder {m n : ℕ} (h : m = n) (r : ℕ) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isSignRegularOfOrder_castTransposeLin_iff h r A

theorem image_castTransposeLin_isStrictlySignRegularOfOrder {m n : ℕ} (h : m = n) (r : ℕ) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A | A.IsStrictlySignRegularOfOrder r} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isStrictlySignRegularOfOrder_castTransposeLin_iff h r A

theorem image_castTransposeLin_isSignRegularWith {m n : ℕ} (h : m = n) (ε : ℕ → ℤˣ) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularWith ε} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isSignRegularWith_castTransposeLin_iff h ε A

theorem image_castTransposeLin_isStrictlySignRegularWith {m n : ℕ} (h : m = n) (ε : ℕ → ℤˣ) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularWith ε} =
      {A | A.IsStrictlySignRegularWith ε} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isStrictlySignRegularWith_castTransposeLin_iff h ε A

theorem image_castTransposeLin_isSignRegular {m n : ℕ} (h : m = n) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isSignRegular_castTransposeLin_iff h A

theorem image_castTransposeLin_isStrictlySignRegular {m n : ℕ} (h : m = n) :
    castTransposeLin h '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegular} :=
  image_eq_of_involutive_iff (castTransposeLin_comp_self h) fun A ↦
    isStrictlySignRegular_castTransposeLin_iff h A

theorem image_hadamardLin_isSignRegularOfOrder_one {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ}
    (hH : ∀ i j, 0 < H i j) :
    hadamardLin H '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder 1} =
      {A | A.IsSignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := hadamardLin_comp_inv fun i j ↦ (hH i j).ne'
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_)
  · rw [Set.mem_ofPred_eq, isSignRegularOfOrder_one_iff_nonneg_or_nonpos] at hA ⊢
    rcases hA with h | h
    · exact Or.inl fun i j ↦ mul_nonneg (hH i j).le (h i j)
    · exact Or.inr fun i j ↦ mul_nonpos_of_nonneg_of_nonpos (hH i j).le (h i j)
  · rw [Set.mem_ofPred_eq, isSignRegularOfOrder_one_iff_nonneg_or_nonpos] at hA ⊢
    rcases hA with h | h
    · exact Or.inl fun i j ↦ mul_nonneg (inv_pos.mpr (hH i j)).le (h i j)
    · exact Or.inr fun i j ↦ mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hH i j)).le (h i j)

theorem image_hadamardLin_isStrictlySignRegularOfOrder_one {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) ℝ} (hH : ∀ i j, 0 < H i j) :
    hadamardLin H '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder 1} =
      {A | A.IsStrictlySignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := hadamardLin_comp_inv fun i j ↦ (hH i j).ne'
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_)
  · rw [Set.mem_ofPred_eq, isStrictlySignRegularOfOrder_one_iff_pos_or_neg] at hA ⊢
    rcases hA with h | h
    · exact Or.inl fun i j ↦ mul_pos (hH i j) (h i j)
    · exact Or.inr fun i j ↦ mul_neg_of_pos_of_neg (hH i j) (h i j)
  · rw [Set.mem_ofPred_eq, isStrictlySignRegularOfOrder_one_iff_pos_or_neg] at hA ⊢
    rcases hA with h | h
    · exact Or.inl fun i j ↦ mul_pos (inv_pos.mpr (hH i j)) (h i j)
    · exact Or.inr fun i j ↦ mul_neg_of_pos_of_neg (inv_pos.mpr (hH i j)) (h i j)

theorem image_hadamardLin_isSignRegular_finTwo {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : ∀ i j, 0 < H i j) :
    hadamardLin H '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} = {A | A.IsSignRegular} := by
  have heq : {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder 1} := by
    ext A; exact isSignRegular_finTwo_iff_isSignRegularOfOrder_one A
  rw [heq]; exact image_hadamardLin_isSignRegularOfOrder_one hH

private lemma swapBottomRowLin_nonneg_of {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, 0 ≤ A i j) (i j : Fin 2) : 0 ≤ swapBottomRowLin A i j := by
  rw [swapBottomRowLin_apply]; split_ifs <;> exact h _ _

private lemma swapBottomRowLin_nonpos_of {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, A i j ≤ 0) (i j : Fin 2) : swapBottomRowLin A i j ≤ 0 := by
  rw [swapBottomRowLin_apply]; split_ifs <;> exact h _ _

private lemma swapBottomRowLin_pos_of {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, 0 < A i j) (i j : Fin 2) : 0 < swapBottomRowLin A i j := by
  rw [swapBottomRowLin_apply]; split_ifs <;> exact h _ _

private lemma swapBottomRowLin_neg_of {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, A i j < 0) (i j : Fin 2) : swapBottomRowLin A i j < 0 := by
  rw [swapBottomRowLin_apply]; split_ifs <;> exact h _ _

theorem image_swapBottomRowLin_isSignRegularOfOrder_one :
    swapBottomRowLin '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegularOfOrder 1} =
      {A | A.IsSignRegularOfOrder 1} := by
  refine image_eq_of_involutive_iff swapBottomRowLin_comp_self fun A ↦ ?_
  rw [isSignRegularOfOrder_one_iff_nonneg_or_nonpos, isSignRegularOfOrder_one_iff_nonneg_or_nonpos]
  refine ⟨fun h ↦ ?_, fun h ↦ h.imp swapBottomRowLin_nonneg_of swapBottomRowLin_nonpos_of⟩
  have hcomp : A = swapBottomRowLin (swapBottomRowLin A) :=
    (LinearMap.congr_fun swapBottomRowLin_comp_self A).symm
  rw [hcomp]
  exact h.imp swapBottomRowLin_nonneg_of swapBottomRowLin_nonpos_of

theorem image_swapBottomRowLin_isStrictlySignRegularOfOrder_one :
    swapBottomRowLin '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsStrictlySignRegularOfOrder 1} =
      {A | A.IsStrictlySignRegularOfOrder 1} := by
  refine image_eq_of_involutive_iff swapBottomRowLin_comp_self fun A ↦ ?_
  rw [isStrictlySignRegularOfOrder_one_iff_pos_or_neg,
    isStrictlySignRegularOfOrder_one_iff_pos_or_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ h.imp swapBottomRowLin_pos_of swapBottomRowLin_neg_of⟩
  have hcomp : A = swapBottomRowLin (swapBottomRowLin A) :=
    (LinearMap.congr_fun swapBottomRowLin_comp_self A).symm
  rw [hcomp]
  exact h.imp swapBottomRowLin_pos_of swapBottomRowLin_neg_of

theorem image_swapBottomRowLin_isSignRegular :
    swapBottomRowLin '' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegular} := by
  have heq : {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder 1} := by
    ext A; exact isSignRegular_finTwo_iff_isSignRegularOfOrder_one A
  rw [heq]; exact image_swapBottomRowLin_isSignRegularOfOrder_one

theorem image_leftPermLin_isSignRegularOfOrder_one {m : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin m)) :
    leftPermLin n σ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder 1} =
      {A | A.IsSignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := leftPermLin_comp_symm n σ
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_) <;>
  · rw [Set.mem_ofPred_eq, isSignRegularOfOrder_one_iff_nonneg_or_nonpos] at hA ⊢
    exact hA.imp (fun h i j ↦ by simpa using h _ j) (fun h i j ↦ by simpa using h _ j)

theorem image_leftPermLin_isStrictlySignRegularOfOrder_one {m : ℕ} (n : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    leftPermLin n σ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder 1} =
      {A | A.IsStrictlySignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := leftPermLin_comp_symm n σ
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_) <;>
  · rw [Set.mem_ofPred_eq, isStrictlySignRegularOfOrder_one_iff_pos_or_neg] at hA ⊢
    exact hA.imp (fun h i j ↦ by simpa using h _ j) (fun h i j ↦ by simpa using h _ j)

theorem image_rightPermLin_isSignRegularOfOrder_one (m : ℕ) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    rightPermLin m τ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder 1} =
      {A | A.IsSignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := rightPermLin_comp_symm m τ
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_) <;>
  · rw [Set.mem_ofPred_eq, isSignRegularOfOrder_one_iff_nonneg_or_nonpos] at hA ⊢
    exact hA.imp (fun h i j ↦ by simpa using h i _) (fun h i j ↦ by simpa using h i _)

theorem image_rightPermLin_isStrictlySignRegularOfOrder_one (m : ℕ) {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    rightPermLin m τ '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder 1} =
      {A | A.IsStrictlySignRegularOfOrder 1} := by
  have ⟨h12, h21⟩ := rightPermLin_comp_symm m τ
  refine image_eq_of_inv h12 (fun A hA ↦ ?_) (fun A hA ↦ ?_) <;>
  · rw [Set.mem_ofPred_eq, isStrictlySignRegularOfOrder_one_iff_pos_or_neg] at hA ⊢
    exact hA.imp (fun h i j ↦ by simpa using h i _) (fun h i j ↦ by simpa using h i _)

end ElementaryPreserverInvariance

/-! ### 4. Direct Section 2 and Section 3 monomiality propositions -/

section DirectMonomiality

/-- Every standard matrix unit `Matrix.single i j 1` belongs to `IsSignRegularWith ε` whenever
`ε 1 = 1`. -/
theorem isSignRegularWith_single_one {m n : ℕ} (i : Fin m) (j : Fin n) {ε : ℕ → ℤˣ}
    (hε : ε 1 = 1) : (Matrix.single i j (1 : ℝ)).IsSignRegularWith ε := by
  intro k hk1 rows cols hrows _
  by_cases hk : k = 1
  · subst hk; rw [hε]; simp [single_apply]; split_ifs <;> norm_num
  · have ha : rows ⟨0, by omega⟩ ≠ i ∨ rows ⟨1, by omega⟩ ≠ i := by
      by_contra hboth; push Not at hboth
      have hlt : rows ⟨0, by omega⟩ < rows ⟨1, by omega⟩ := hrows (by simp)
      rw [hboth.1, hboth.2] at hlt; exact lt_irrefl i hlt
    rcases ha with ha0 | ha1
    · rw [det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun b ↦ by simp [Ne.symm ha0]), mul_zero]
    · rw [det_eq_zero_of_row_eq_zero ⟨1, by omega⟩ (fun b ↦ by simp [Ne.symm ha1]), mul_zero]

/-- Every standard matrix unit `Matrix.single i j 1` belongs to `IsSignRegularOfOrderWith r ε`
whenever `ε 1 = 1`. -/
theorem isSignRegularOfOrderWith_single_one {m n : ℕ} (r : ℕ) (i : Fin m) (j : Fin n)
    {ε : ℕ → ℤˣ} (hε : ε 1 = 1) : (Matrix.single i j (1 : ℝ)).IsSignRegularOfOrderWith r ε :=
  (isSignRegularWith_single_one i j hε).ofOrder r

/-- Whenever `ε 1 = -1`, `-Matrix.single i j 1` belongs to `IsSignRegularWith ε`. -/
theorem isSignRegularWith_neg_single_one {m n : ℕ} (i : Fin m) (j : Fin n) {ε : ℕ → ℤˣ}
    (hε : ε 1 = -1) : (-Matrix.single i j (1 : ℝ)).IsSignRegularWith ε := by
  let ε' : ℕ → ℤˣ := fun k ↦ (-1) ^ k * ε k
  exact (isSignRegularWith_single_one i j (ε := ε') (by simp [ε', hε])).neg.congr_pattern
    fun k _ ↦ by simp only [ε', ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]

/-- Whenever `ε 1 = -1`, `-Matrix.single i j 1` belongs to `IsSignRegularOfOrderWith r ε`. -/
theorem isSignRegularOfOrderWith_neg_single_one {m n : ℕ} (r : ℕ) (i : Fin m) (j : Fin n)
    {ε : ℕ → ℤˣ} (hε : ε 1 = -1) :
    (-Matrix.single i j (1 : ℝ)).IsSignRegularOfOrderWith r ε :=
  (isSignRegularWith_neg_single_one i j hε).ofOrder r

theorem isSignRegular_single_one {m n : ℕ} (i : Fin m) (j : Fin n) :
    (Matrix.single i j (1 : ℝ)).IsSignRegular := ⟨1, isSignRegularWith_single_one i j rfl⟩

theorem isSignRegularOfOrder_single_one {m n : ℕ} (r : ℕ) (i : Fin m) (j : Fin n) :
    (Matrix.single i j (1 : ℝ)).IsSignRegularOfOrder r := (isSignRegular_single_one i j).ofOrder r

private lemma single_neg_one_eq_neg {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.single i j (-1 : ℝ) = -Matrix.single i j (1 : ℝ) := by
  ext p q
  by_cases h : i = p ∧ j = q
  · simp [h]
  · simp [h]

theorem exists_single_mem_isSignRegularOfOrderWith (m n r : ℕ) (ε : ℕ → ℤˣ) (i : Fin m)
    (j : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} := by
  rcases Int.units_eq_one_or (ε 1) with h1 | h1
  · exact ⟨1, one_ne_zero, isSignRegularOfOrderWith_single_one r i j h1⟩
  · exact ⟨-1, by norm_num, by
      rw [Set.mem_ofPred_eq, single_neg_one_eq_neg]
      exact isSignRegularOfOrderWith_neg_single_one r i j h1⟩

theorem exists_single_mem_isSignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) (i : Fin m) (j : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} := by
  rcases Int.units_eq_one_or (ε 1) with h1 | h1
  · exact ⟨1, one_ne_zero, isSignRegularWith_single_one i j h1⟩
  · exact ⟨-1, by norm_num, by
      rw [Set.mem_ofPred_eq, single_neg_one_eq_neg]
      exact isSignRegularWith_neg_single_one i j h1⟩

theorem exists_single_mem_isSignRegularOfOrder (m n r : ℕ) (i : Fin m) (j : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} :=
  ⟨1, one_ne_zero, isSignRegularOfOrder_single_one r i j⟩

theorem exists_single_mem_isSignRegular (m n : ℕ) (i : Fin m) (j : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ Matrix.single i j c ∈ {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} :=
  ⟨1, one_ne_zero, isSignRegular_single_one i j⟩

/-- Post-composing `L` with `-LinearMap.id` preserves the `IsSignRegularOfOrder r`-preserver
property. -/
theorem image_isSignRegularOfOrder_neg_comp_iff {m n r : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    ((-LinearMap.id).comp L) '' {A | A.IsSignRegularOfOrder r} =
        {A | A.IsSignRegularOfOrder r} ↔
      L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
  constructor
  · intro h
    have hneg := congrArg (fun S ↦
      (-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) '' S) h
    simp only [← Set.image_comp] at hneg
    have hid : ((-LinearMap.id : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) ∘
        ⇑((-LinearMap.id).comp L)) = ⇑L := by ext A; simp
    rwa [hid, image_neg_id_isSignRegularOfOrder] at hneg
  · intro h
    rw [LinearMap.coe_comp, Set.image_comp, h, image_neg_id_isSignRegularOfOrder]

/-- Post-composing `L` with `-LinearMap.id` preserves the `IsSignRegular`-preserver property. -/
theorem image_isSignRegular_neg_comp_iff {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    ((-LinearMap.id).comp L) '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ↔
      L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
  simpa using image_isSignRegularOfOrder_neg_comp_iff (r := min m n) L

/-- Uniform entry sign of all basis images `L (Matrix.single i j 1)` for any linear preserver of
`IsSignRegularOfOrder r` (`1 ≤ r`). -/
theorem single_image_same_sign_of_preserves_isSignRegularOfOrder {m n r : ℕ} (hr : 1 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r}) :
    (∀ i j p q, 0 ≤ L (Matrix.single i j 1) p q) ∨
      (∀ i j p q, L (Matrix.single i j 1) p q ≤ 0) := by
  have hbij := bijective_of_image_eq_of_exists_single_mem
    (exists_single_mem_isSignRegularOfOrder m n r) hL
  refine single_image_same_sign hbij.1 (fun i j ↦ ?_) (fun e f k l _ c hc ↦ ?_)
  · have hmem : L (Matrix.single i j 1) ∈
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} := by
      rw [← hL]; exact ⟨Matrix.single i j 1, isSignRegularOfOrder_single_one r i j, rfl⟩
    exact (isSignRegularOfOrder_one_iff_nonneg_or_nonpos _).mp (hmem.mono hr)
  · have hsmul : c • Matrix.single k l (1 : ℝ) = Matrix.single k l c := by
      ext p q; simp [Matrix.single]
    have hcomb : (Matrix.single e f (1 : ℝ) + c • Matrix.single k l 1).IsSignRegularOfOrder r := by
      rw [hsmul]
      exact (isSignRegular_single_add_single e k f l zero_le_one hc.le).ofOrder r
    have hmem : L (Matrix.single e f 1 + c • Matrix.single k l 1) ∈
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} := by
      rw [← hL]; exact ⟨_, hcomb, rfl⟩
    exact (isSignRegularOfOrder_one_iff_nonneg_or_nonpos _).mp (hmem.mono hr)

/-- Uniform entry sign of all basis images `L (Matrix.single i j 1)` for any linear preserver of
`IsSignRegular` (`1 ≤ m`, `1 ≤ n`). -/
theorem single_image_same_sign_of_preserves_isSignRegular {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} = {A | A.IsSignRegular}) :
    (∀ i j p q, 0 ≤ L (Matrix.single i j 1) p q) ∨
      (∀ i j p q, L (Matrix.single i j 1) p q ≤ 0) := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq] at hL
  exact single_image_same_sign_of_preserves_isSignRegularOfOrder (le_min hm hn) hL

private lemma isPosMonomial_package_of_equiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Set (Matrix (Fin m) (Fin n) ℝ)}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (heL : e.toLinearMap = L) (hesymm_S : e.symm '' S = S)
    (he_nn : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q)
    (hesymm_sign : (∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q) ∨
      (∀ i j p q, e.symm (Matrix.single i j 1) p q ≤ 0)) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n) L) ∧
      ∃ (e' : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
        (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
        e'.toLinearMap = L ∧ e'.symm '' S = S ∧ (∀ p, 0 < w p) ∧
        (∀ i j, L (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
        (∀ i j, supportSingle L i j =
          {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
        (∀ i j k l, (i, j) ≠ (k, l) →
          Disjoint (supportSingle L i j) (supportSingle L k l)) := by
  have hmono : IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n)
      L) :=
    heL ▸ toMatrix_diagFirstBasis_isPosMonomial hm hn e he_nn hesymm_sign
  obtain ⟨σ, w, hw, he_act, _⟩ :=
    exists_perm_pos_weight_of_nonneg_and_symm_same_sign hm hn e he_nn hesymm_sign
  have hL_act : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1 := fun i j ↦ heL ▸ he_act i j
  have hsing : ∀ i j, supportSingle L i j =
      {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1} := by
    intro i j; ext E
    simp only [mem_supportSingle_iff, Set.mem_singleton_iff, hL_act, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply]
    constructor
    · rintro ⟨p, q, rfl, hne⟩
      have hpq : (σ (i, j)).1 = p ∧ (σ (i, j)).2 = q := by
        by_contra h; simp [h] at hne
      rw [hpq.1, hpq.2]
    · rintro rfl
      exact ⟨(σ (i, j)).1, (σ (i, j)).2, rfl, by simpa using (hw (i, j)).ne'⟩
  have hdisj : ∀ i j k l, (i, j) ≠ (k, l) →
      Disjoint (supportSingle L i j) (supportSingle L k l) := by
    intro i j k l hne
    rw [hsing i j, hsing k l, Set.disjoint_singleton]
    intro heq
    have h1 := congrFun (congrFun heq (σ (i, j)).1) (σ (i, j)).2
    simp only [Matrix.single_apply, and_self, ↓reduceIte] at h1
    have hσeq : σ (i, j) = σ (k, l) := by
      by_contra hneq
      have hnot : ¬((σ (k, l)).1 = (σ (i, j)).1 ∧ (σ (k, l)).2 = (σ (i, j)).2) :=
        fun ⟨h1', h2'⟩ ↦ hneq (Prod.ext h1'.symm h2'.symm)
      simp [hnot] at h1
    exact hne (σ.injective hσeq)
  exact ⟨hmono, e, σ, w, heL, hesymm_S, hw, hL_act, hsing, hdisj⟩

/-- Direct monomiality and singleton-support package for any linear preserver `L` of
`IsSignRegularOfOrder r` (`1 ≤ m`, `1 ≤ n`, `1 ≤ r`) whose standard-unit images are entrywise
nonnegative. -/
theorem isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder {m n r : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      {A | A.IsSignRegularOfOrder r})
    (hnonneg : ∀ i j p q, 0 ≤ L (Matrix.single i j 1) p q) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n) L) ∧
      ∃ (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
        (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
        e.toLinearMap = L ∧
        e.symm '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
          {A | A.IsSignRegularOfOrder r} ∧
        (∀ p, 0 < w p) ∧
        (∀ i j, L (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
        (∀ i j, supportSingle L i j =
          {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
        (∀ i j k l, (i, j) ≠ (k, l) →
          Disjoint (supportSingle L i j) (supportSingle L k l)) := by
  obtain ⟨e, heL, hesymm_S⟩ := exists_linearEquiv_of_image_eq_of_exists_single_mem
    (exists_single_mem_isSignRegularOfOrder m n r) hL
  exact isPosMonomial_package_of_equiv hm hn e heL hesymm_S
    (by simpa [← heL] using hnonneg)
    (single_image_same_sign_of_preserves_isSignRegularOfOrder (L := e.symm.toLinearMap) hr
      hesymm_S)

/-- Direct monomiality and singleton-support package for any linear preserver `L` of
`IsSignRegular` (`1 ≤ m`, `1 ≤ n`) whose standard-unit images are entrywise nonnegative. -/
theorem isPosMonomial_and_exists_perm_of_preserves_isSignRegular {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} = {A | A.IsSignRegular})
    (hnonneg : ∀ i j p q, 0 ≤ L (Matrix.single i j 1) p q) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n) L) ∧
      ∃ (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
        (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
        e.toLinearMap = L ∧
        e.symm '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} = {A | A.IsSignRegular} ∧
        (∀ p, 0 < w p) ∧
        (∀ i j, L (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
        (∀ i j, supportSingle L i j =
          {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
        (∀ i j k l, (i, j) ≠ (k, l) →
          Disjoint (supportSingle L i j) (supportSingle L k l)) := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq] at hL ⊢
  exact isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder hm hn (le_min hm hn)
    hL hnonneg

/-- Section 3 negation symmetry on `L`: `L` preserves `IsSignRegularOfOrderWith r` with pattern
`fun k ↦ (-1) ^ k * ε k` if and only if `L` preserves `IsSignRegularOfOrderWith r ε`. -/
theorem image_isSignRegularOfOrderWith_negSign_iff {m n r : ℕ} (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k)} =
        {A | A.IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k)} ↔
      L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  have hneg_set : ∀ η : ℕ → ℤˣ,
      {A : Matrix (Fin m) (Fin n) ℝ |
          A.IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * η k)} =
        (fun A ↦ -A) '' {A | A.IsSignRegularOfOrderWith r η} := by
    intro η; ext A; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hA ↦ ⟨-A, (isSignRegularOfOrderWith_neg_iff r η (-A)).mp (by simpa using hA),
      neg_neg A⟩, fun ⟨B, hB, hBA⟩ ↦ hBA ▸ hB.neg⟩
  have fwd : ∀ η : ℕ → ℤˣ,
      L '' {A | A.IsSignRegularOfOrderWith r η} = {A | A.IsSignRegularOfOrderWith r η} →
      L '' {A | A.IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * η k)} =
        {A | A.IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * η k)} := by
    intro η hη
    rw [hneg_set η, ← Set.image_comp]
    have hcomm : (⇑L ∘ fun A : Matrix (Fin m) (Fin n) ℝ ↦ -A) = (fun A ↦ -A) ∘ ⇑L := by
      ext A; simp
    rw [hcomm, Set.image_comp, hη]
  refine ⟨fun h ↦ ?_, fwd ε⟩
  have h' := fwd (fun k ↦ (-1) ^ k * ε k) h
  have hpat : (fun k ↦ (-1 : ℤˣ) ^ k * ((-1) ^ k * ε k)) = ε := by
    ext k; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rwa [hpat] at h'

/-- Section 3 negation symmetry on `L` for `IsSignRegularWith`. -/
theorem image_isSignRegularWith_negSign_iff {m n : ℕ} (ε : ℕ → ℤˣ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularWith (fun k ↦ (-1) ^ k * ε k)} =
        {A | A.IsSignRegularWith (fun k ↦ (-1) ^ k * ε k)} ↔
      L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε} := by
  simpa using image_isSignRegularOfOrderWith_negSign_iff (m := m) (n := n) (r := min m n) ε L

/-- Direct Section 3 monomiality proposition: for any
`1 ≤ m`, `1 ≤ n`, `1 ≤ r`, and any sign pattern `ε : ℕ → ℤˣ` (without assuming `ε 1 = 1`),
if `L` maps `{A | A.IsSignRegularOfOrderWith r ε}` onto itself, then the matrix of `L` in
`diagFirstBasis m n` is positive monomial and `L` acts via a permutation `σ` and
positive weights `w`. -/
theorem isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith {m n r : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε}) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n) L) ∧
      ∃ (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
        (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
        e.toLinearMap = L ∧
        e.symm '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
          {A | A.IsSignRegularOfOrderWith r ε} ∧
        (∀ p, 0 < w p) ∧
        (∀ i j, L (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
        (∀ i j, supportSingle L i j =
          {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
        (∀ i j k l, (i, j) ≠ (k, l) →
          Disjoint (supportSingle L i j) (supportSingle L k l)) := by
  obtain ⟨e, heL, hesymm_S⟩ := exists_linearEquiv_of_image_eq_of_exists_single_mem
    (exists_single_mem_isSignRegularOfOrderWith m n r ε) hL
  let ε_pos : ℕ → ℤˣ := if ε 1 = 1 then ε else fun k ↦ (-1) ^ k * ε k
  have hε_pos : ε_pos 1 = 1 := by
    by_cases h1 : ε 1 = 1
    · simp [ε_pos, h1]
    · have hm1 : ε 1 = -1 := (Int.units_eq_one_or (ε 1)).resolve_left h1
      simp [ε_pos, hm1]
  have hL_pos : L '' {A | A.IsSignRegularOfOrderWith r ε_pos} =
      {A | A.IsSignRegularOfOrderWith r ε_pos} := by
    by_cases h1 : ε 1 = 1
    · simpa [ε_pos, h1] using hL
    · simpa [ε_pos, h1] using (image_isSignRegularOfOrderWith_negSign_iff ε L).mpr hL
  have hesymm_pos : e.symm '' {A | A.IsSignRegularOfOrderWith r ε_pos} =
      {A | A.IsSignRegularOfOrderWith r ε_pos} := by
    by_cases h1 : ε 1 = 1
    · simpa [ε_pos, h1] using hesymm_S
    · simpa [ε_pos, h1] using
        (image_isSignRegularOfOrderWith_negSign_iff ε e.symm.toLinearMap).mpr hesymm_S
  have he_nn : ∀ i j p q, 0 ≤ e (Matrix.single i j 1) p q := fun i j p q ↦ by
    have hmem : L (Matrix.single i j 1) ∈
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε_pos} := by
      rw [← hL_pos]
      exact ⟨Matrix.single i j 1, isSignRegularOfOrderWith_single_one r i j hε_pos, rfl⟩
    exact (heL ▸ hmem).entry_nonneg hr hε_pos p q
  have hesymm_nn : ∀ i j p q, 0 ≤ e.symm (Matrix.single i j 1) p q := fun i j p q ↦ by
    have hmem : e.symm (Matrix.single i j 1) ∈
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε_pos} := by
      rw [← hesymm_pos]
      exact ⟨Matrix.single i j 1, isSignRegularOfOrderWith_single_one r i j hε_pos, rfl⟩
    exact hmem.entry_nonneg hr hε_pos p q
  exact isPosMonomial_package_of_equiv hm hn e heL hesymm_S he_nn (Or.inl hesymm_nn)

/-- Direct Section 3 monomiality corollary for `IsSignRegularWith ε` (`1 ≤ m`, `1 ≤ n`). -/
theorem isPosMonomial_and_exists_perm_of_preserves_isSignRegularWith {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularWith ε}) :
    IsPosMonomial (LinearMap.toMatrix (diagFirstBasis m n) (diagFirstBasis m n) L) ∧
      ∃ (e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)
        (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → ℝ),
        e.toLinearMap = L ∧
        e.symm '' {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
          {A | A.IsSignRegularWith ε} ∧
        (∀ p, 0 < w p) ∧
        (∀ i j, L (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) ∧
        (∀ i j, supportSingle L i j =
          {Matrix.single (σ (i, j)).1 (σ (i, j)).2 1}) ∧
        (∀ i j k l, (i, j) ≠ (k, l) →
          Disjoint (supportSingle L i j) (supportSingle L k l)) := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularOfOrderWith (min m n) ε} := by ext A; simp
  rw [heq] at hL ⊢
  exact isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrderWith hm hn
    (le_min hm hn) ε hL

end DirectMonomiality

end Papers.arxiv_2408_02428
