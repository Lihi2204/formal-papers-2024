module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine subtraction law on semigroups", arXiv:2401.06147 (v1),
   https://arxiv.org/abs/2401.06147. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2401_06147.MainResults

/-!
# Section 7 Example on `ℕ+ × ℕ+`

Formalization of Section 7 (`kannappan_sine_sub.tex`, Example 7.1) of Ahmed Jafar,
Omar Ajebbar, and Elhoucien Elqorachi, *A Kannappan-sine subtraction law on semigroups*
(`arXiv:2401.06147v1`), illustrating Theorem 5.1 on the commutative semigroup $S = \mathbb{N}
\times \mathbb{N}$ ($\mathbb{N} = \{1, 2, \dots\}$) equipped with componentwise addition and the
swap involution $\sigma(x, y) = (y, x)$.

## Main declarations

* `Papers.arxiv_2401_06147.ExampleSemigroup`: `Multiplicative (ℕ+ × ℕ+)`, the commutative
  semigroup $(\mathbb{N}^+ \times \mathbb{N}^+, +)$ written multiplicatively.
* `Papers.arxiv_2401_06147.exampleSemigroup_not_monoid`: proof that `ExampleSemigroup` has no
  identity element (hence is neither a group nor a monoid).
* `Papers.arxiv_2401_06147.exampleSigma`: the involutive automorphism $\sigma(x, y) = (y, x)$.
* `Papers.arxiv_2401_06147.mem_shiftMulSq_exampleSemigroup_iff`: explicit characterization
  $S^2 z_0 = \{(n, m) \mid n \ge s_0 + 2,\; m \ge t_0 + 2\}$.
* `Papers.arxiv_2401_06147.example_exponential_classification`: classification of all
  exponentials $\chi(x, y) = a_1^x a_2^y$ ($a_1, a_2 \in \mathbb{C}^*$).
* `Papers.arxiv_2401_06147.example_addHom_classification`: classification of all additive
  maps $A(x, y) = b_1 x + b_2 y$.
* `Papers.arxiv_2401_06147.example_7_1_family4_impossible_of_diff_one`: proof that family (4)
  of Theorem 5.1 does not occur when $|s_0 - t_0| = 1$ (see `README.md#formalization-notes` for
  $|s_0 - t_0| \ge 2$).
* `Papers.arxiv_2401_06147.example_7_1_classification_of_diff_one`: explicit realization of
  families (1)–(3) and (5)–(7) of Theorem 5.1 on `ExampleSemigroup`.
-/

public section

namespace Papers.arxiv_2401_06147

open SemigroupFunctionalEquation

section Section7Example

/-- The commutative semigroup `S = ℕ+ × ℕ+` (`ℕ+ = {1, 2, ...}`) with componentwise addition,
written multiplicatively via `Multiplicative (ℕ+ × ℕ+)`. -/
abbrev ExampleSemigroup : Type :=
  Multiplicative (ℕ+ × ℕ+)

/-- Helper constructor for elements of `ExampleSemigroup`. -/
@[expose] def mkEx (x y : ℕ+) : ExampleSemigroup :=
  Multiplicative.ofAdd (x, y)

@[simp]
theorem mkEx_mul (x₁ y₁ x₂ y₂ : ℕ+) :
    mkEx x₁ y₁ * mkEx x₂ y₂ = mkEx (x₁ + x₂) (y₁ + y₂) :=
  rfl

/-- `ExampleSemigroup` has no identity element, hence is neither a group nor a monoid. -/
theorem exampleSemigroup_not_monoid :
    ¬ ∃ e : ExampleSemigroup, ∀ w : ExampleSemigroup, e * w = w ∧ w * e = w := by
  rintro ⟨e, he⟩
  have h : (Multiplicative.toAdd e).1 + 1 = (1 : ℕ+) :=
    congr_arg (fun w : ExampleSemigroup ↦ (Multiplicative.toAdd w).1) (he (mkEx 1 1)).1
  have hlt : (1 : ℕ+) < (Multiplicative.toAdd e).1 + 1 :=
    PNat.lt_add_left 1 (Multiplicative.toAdd e).1
  exact (ne_of_gt hlt) h

/-- The swap involutive automorphism `σ(x, y) = (y, x)` on `ExampleSemigroup`. -/
@[expose] def exampleSigma : ExampleSemigroup ≃* ExampleSemigroup where
  toFun w := mkEx (Multiplicative.toAdd w).2 (Multiplicative.toAdd w).1
  invFun w := mkEx (Multiplicative.toAdd w).2 (Multiplicative.toAdd w).1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem exampleSigma_mkEx (x y : ℕ+) :
    exampleSigma (mkEx x y) = mkEx y x :=
  rfl

/-- `exampleSigma` is an involution. -/
theorem exampleSigma_involutive : Function.Involutive exampleSigma :=
  fun _ ↦ rfl

/-- Explicit description of the shifted product square `S² z₀` for `z₀ = (s₀, t₀)`:
`(x, y) ∈ S² (s₀, t₀) ↔ s₀ + 2 ≤ x ∧ t₀ + 2 ≤ y`. -/
theorem mem_shiftMulSq_exampleSemigroup_iff (s₀ t₀ x y : ℕ+) :
    mkEx x y ∈ shiftMulSq (mkEx s₀ t₀) Set.univ ↔ s₀ + 2 ≤ x ∧ t₀ + 2 ≤ y := by
  rw [mem_shiftMulSq_iff]
  constructor
  · rintro ⟨w₁, _, w₂, _, h⟩
    have hx : x = (Multiplicative.toAdd w₁).1 + (Multiplicative.toAdd w₂).1 + s₀ :=
      congr_arg (fun w : ExampleSemigroup ↦ (Multiplicative.toAdd w).1) h
    have hy : y = (Multiplicative.toAdd w₁).2 + (Multiplicative.toAdd w₂).2 + t₀ :=
      congr_arg (fun w : ExampleSemigroup ↦ (Multiplicative.toAdd w).2) h
    refine ⟨?_, ?_⟩
    · change (s₀ : ℕ) + 2 ≤ (x : ℕ)
      have hx' : (x : ℕ) =
          ((Multiplicative.toAdd w₁).1 : ℕ) + ((Multiplicative.toAdd w₂).1 : ℕ) + (s₀ : ℕ) :=
        congr_arg PNat.val hx
      have hx₁ : 1 ≤ ((Multiplicative.toAdd w₁).1 : ℕ) := (Multiplicative.toAdd w₁).1.pos
      have hx₂ : 1 ≤ ((Multiplicative.toAdd w₂).1 : ℕ) := (Multiplicative.toAdd w₂).1.pos
      omega
    · change (t₀ : ℕ) + 2 ≤ (y : ℕ)
      have hy' : (y : ℕ) =
          ((Multiplicative.toAdd w₁).2 : ℕ) + ((Multiplicative.toAdd w₂).2 : ℕ) + (t₀ : ℕ) :=
        congr_arg PNat.val hy
      have hy₁ : 1 ≤ ((Multiplicative.toAdd w₁).2 : ℕ) := (Multiplicative.toAdd w₁).2.pos
      have hy₂ : 1 ≤ ((Multiplicative.toAdd w₂).2 : ℕ) := (Multiplicative.toAdd w₂).2.pos
      omega
  · rintro ⟨hx, hy⟩
    have hx_sub : 1 ≤ (x : ℕ) - ((s₀ : ℕ) + 1) := by
      change (s₀ : ℕ) + 2 ≤ (x : ℕ) at hx
      omega
    have hy_sub : 1 ≤ (y : ℕ) - ((t₀ : ℕ) + 1) := by
      change (t₀ : ℕ) + 2 ≤ (y : ℕ) at hy
      omega
    refine ⟨mkEx 1 1, Set.mem_univ _,
      mkEx ⟨(x : ℕ) - ((s₀ : ℕ) + 1), hx_sub⟩ ⟨(y : ℕ) - ((t₀ : ℕ) + 1), hy_sub⟩,
      Set.mem_univ _, ?_⟩
    ext
    · apply PNat.eq
      change (x : ℕ) = 1 + ((x : ℕ) - ((s₀ : ℕ) + 1)) + (s₀ : ℕ)
      change (s₀ : ℕ) + 2 ≤ (x : ℕ) at hx
      omega
    · apply PNat.eq
      change (y : ℕ) = 1 + ((y : ℕ) - ((t₀ : ℕ) + 1)) + (t₀ : ℕ)
      change (t₀ : ℕ) + 2 ≤ (y : ℕ) at hy
      omega

/-- `S ≠ S² z₀` for every `z₀ ∈ ExampleSemigroup`. -/
theorem exampleSemigroup_ne_shiftMulSq (z₀ : ExampleSemigroup) :
    Set.univ ≠ shiftMulSq z₀ Set.univ := by
  let s₀ := (Multiplicative.toAdd z₀).1
  let t₀ := (Multiplicative.toAdd z₀).2
  have hz₀ : z₀ = mkEx s₀ t₀ := rfl
  intro h
  have hmem : mkEx 1 1 ∈ shiftMulSq (mkEx s₀ t₀) Set.univ := by
    rw [← hz₀, ← h]
    exact Set.mem_univ _
  obtain ⟨hs, _⟩ := (mem_shiftMulSq_exampleSemigroup_iff s₀ t₀ 1 1).mp hmem
  change (s₀ : ℕ) + 2 ≤ 1 at hs
  have hs0 : 1 ≤ (s₀ : ℕ) := s₀.pos
  omega

/-- The exponential `χ_{a₁, a₂}(x, y) = a₁^x * a₂^y` on `ExampleSemigroup` for `a₁, a₂ ≠ 0`. -/
@[expose] def exampleExp (a₁ a₂ : ℂ) : ExampleSemigroup →ₙ* ℂ where
  toFun w := a₁ ^ ((Multiplicative.toAdd w).1 : ℕ) * a₂ ^ ((Multiplicative.toAdd w).2 : ℕ)
  map_mul' w₁ w₂ := by
    change a₁ ^ (((Multiplicative.toAdd w₁).1 + (Multiplicative.toAdd w₂).1 : ℕ+) : ℕ) *
        a₂ ^ (((Multiplicative.toAdd w₁).2 + (Multiplicative.toAdd w₂).2 : ℕ+) : ℕ) =
      (a₁ ^ ((Multiplicative.toAdd w₁).1 : ℕ) * a₂ ^ ((Multiplicative.toAdd w₁).2 : ℕ)) *
        (a₁ ^ ((Multiplicative.toAdd w₂).1 : ℕ) * a₂ ^ ((Multiplicative.toAdd w₂).2 : ℕ))
    rw [PNat.add_coe, PNat.add_coe, pow_add, pow_add]
    ring

@[simp]
theorem exampleExp_mkEx (a₁ a₂ : ℂ) (x y : ℕ+) :
    exampleExp a₁ a₂ (mkEx x y) = a₁ ^ (x : ℕ) * a₂ ^ (y : ℕ) :=
  rfl

/-- Every `exampleExp a₁ a₂` with `a₁, a₂ ≠ 0` is an exponential on `ExampleSemigroup`. -/
theorem exampleExp_isExponential {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    IsExponential (exampleExp a₁ a₂) := by
  rw [isExponential_iff]
  refine ⟨mkEx 1 1, ?_⟩
  rw [exampleExp_mkEx]
  exact mul_ne_zero (pow_ne_zero _ ha₁) (pow_ne_zero _ ha₂)

/-- The null space `I_χ` of `exampleExp a₁ a₂` (`a₁, a₂ ≠ 0`) is empty. -/
theorem exampleExp_nullSpace_eq_empty {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    nullSpace (exampleExp a₁ a₂) = ∅ := by
  ext w
  rw [mem_nullSpace_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  change exampleExp a₁ a₂ (mkEx (Multiplicative.toAdd w).1 (Multiplicative.toAdd w).2) ≠ 0
  rw [exampleExp_mkEx]
  exact mul_ne_zero (pow_ne_zero _ ha₁) (pow_ne_zero _ ha₂)

/-- Classification of all exponentials on `ExampleSemigroup`: every exponential has the form
`χ(x, y) = a₁^x * a₂^y` for unique `a₁, a₂ ∈ ℂ*`. -/
theorem example_exponential_classification (χ : ExampleSemigroup →ₙ* ℂ)
    (hχ : IsExponential χ) :
    ∃ a₁ a₂ : ℂ, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      ∀ x y : ℕ+, χ (mkEx x y) = a₁ ^ (x : ℕ) * a₂ ^ (y : ℕ) := by
  rw [isExponential_iff] at hχ
  have h11 : χ (mkEx 1 1) ≠ 0 := by
    intro h0
    have hstep : ∀ x y : ℕ+, χ (mkEx (x + 1) (y + 1)) = 0 := by
      intro x y
      rw [← mkEx_mul, χ.map_mul, h0, mul_zero]
    obtain ⟨w, hw⟩ := hχ
    let x := (Multiplicative.toAdd w).1
    let y := (Multiplicative.toAdd w).2
    have hw_eq : w = mkEx x y := rfl
    rw [hw_eq] at hw
    apply hw
    have hsq : χ (mkEx x y) * χ (mkEx x y) = 0 := by
      rw [← χ.map_mul, mkEx_mul]
      have hx : x + x = ⟨(x : ℕ) + (x : ℕ) - 1, by have := x.pos; omega⟩ + 1 := by
        apply PNat.eq
        change (x : ℕ) + (x : ℕ) = ((x : ℕ) + (x : ℕ) - 1) + 1
        have hx1 : 1 ≤ (x : ℕ) := x.pos
        omega
      have hy : y + y = ⟨(y : ℕ) + (y : ℕ) - 1, by have := y.pos; omega⟩ + 1 := by
        apply PNat.eq
        change (y : ℕ) + (y : ℕ) = ((y : ℕ) + (y : ℕ) - 1) + 1
        have hy1 : 1 ≤ (y : ℕ) := y.pos
        omega
      rw [hx, hy]
      exact hstep _ _
    exact (mul_eq_zero.mp hsq).elim id id
  have h21_12 : χ (mkEx 2 1) * χ (mkEx 1 2) = χ (mkEx 1 1) ^ 3 := by
    rw [← χ.map_mul, mkEx_mul]
    have h21 : (2 : ℕ+) + 1 = 1 + 1 + 1 := rfl
    have h12 : (1 : ℕ+) + 2 = 1 + 1 + 1 := rfl
    rw [h21, h12, ← mkEx_mul, ← mkEx_mul, χ.map_mul, χ.map_mul]
    ring
  have h21_ne : χ (mkEx 2 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h21_12
    exact pow_ne_zero 3 h11 h21_12.symm
  have h12_ne : χ (mkEx 1 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h21_12
    exact pow_ne_zero 3 h11 h21_12.symm
  let a₁ : ℂ := χ (mkEx 2 1) / χ (mkEx 1 1)
  let a₂ : ℂ := χ (mkEx 1 2) / χ (mkEx 1 1)
  have ha₁ : a₁ ≠ 0 := div_ne_zero h21_ne h11
  have ha₂ : a₂ ≠ 0 := div_ne_zero h12_ne h11
  have ha₁a₂ : a₁ * a₂ = χ (mkEx 1 1) := by
    dsimp [a₁, a₂]
    field_simp [h11]
    linear_combination h21_12
  have ha₁_def : a₁ * χ (mkEx 1 1) = χ (mkEx 2 1) := div_mul_cancel₀ _ h11
  have ha₂_def : a₂ * χ (mkEx 1 1) = χ (mkEx 1 2) := div_mul_cancel₀ _ h11
  clear_value a₁ a₂
  have hstep_x : ∀ x y : ℕ+, χ (mkEx (x + 1) y) = χ (mkEx x y) * a₁ := by
    intro x y
    have h := χ.map_mul (mkEx (x + 1) y) (mkEx 1 1)
    rw [mkEx_mul] at h
    have hx : x + 1 + 1 = x + 2 := by
      apply PNat.eq
      change (x : ℕ) + 1 + 1 = (x : ℕ) + 2
      omega
    rw [hx, ← mkEx_mul, χ.map_mul] at h
    have hmul : χ (mkEx 1 1) * (χ (mkEx (x + 1) y) - χ (mkEx x y) * a₁) = 0 := by
      linear_combination -h - χ (mkEx x y) * ha₁_def
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h11)
  have hstep_y : ∀ x y : ℕ+, χ (mkEx x (y + 1)) = χ (mkEx x y) * a₂ := by
    intro x y
    have h := χ.map_mul (mkEx x (y + 1)) (mkEx 1 1)
    rw [mkEx_mul] at h
    have hy : y + 1 + 1 = y + 2 := by
      apply PNat.eq
      change (y : ℕ) + 1 + 1 = (y : ℕ) + 2
      omega
    rw [hy, ← mkEx_mul, χ.map_mul] at h
    have hmul : χ (mkEx 1 1) * (χ (mkEx x (y + 1)) - χ (mkEx x y) * a₂) = 0 := by
      linear_combination -h - χ (mkEx x y) * ha₂_def
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h11)
  refine ⟨a₁, a₂, ha₁, ha₂, ?_⟩
  intro x y
  induction x using PNat.recOn with
  | one =>
    induction y using PNat.recOn with
    | one =>
      simp only [PNat.val_ofNat, pow_one]
      exact ha₁a₂.symm
    | succ y ihy =>
      rw [hstep_y 1 y, ihy, PNat.add_coe, PNat.val_ofNat, pow_succ]
      ring
  | succ x ihx =>
    rw [hstep_x x y, ihx, PNat.add_coe, PNat.val_ofNat, pow_succ]
    ring

/-- The additive map `A_{b₁, b₂}(x, y) = b₁ * x + b₂ * y` on `ExampleSemigroup`. -/
@[expose] def exampleAdd (b₁ b₂ : ℂ) (w : ExampleSemigroup) : ℂ :=
  b₁ * ((Multiplicative.toAdd w).1 : ℕ) + b₂ * ((Multiplicative.toAdd w).2 : ℕ)

@[simp]
theorem exampleAdd_mkEx (b₁ b₂ : ℂ) (x y : ℕ+) :
    exampleAdd b₁ b₂ (mkEx x y) = b₁ * (x : ℕ) + b₂ * (y : ℕ) :=
  rfl

/-- `exampleAdd b₁ b₂` is an additive homomorphism on `Set.univ`. -/
theorem exampleAdd_isAddHomOn (b₁ b₂ : ℂ) :
    IsAddHomOn Set.univ (exampleAdd b₁ b₂) := by
  rw [isAddHomOn_iff]
  intro w₁ _ w₂ _
  change exampleAdd b₁ b₂
      (mkEx ((Multiplicative.toAdd w₁).1 + (Multiplicative.toAdd w₂).1)
        ((Multiplicative.toAdd w₁).2 + (Multiplicative.toAdd w₂).2)) =
    exampleAdd b₁ b₂ (mkEx (Multiplicative.toAdd w₁).1 (Multiplicative.toAdd w₁).2) +
      exampleAdd b₁ b₂ (mkEx (Multiplicative.toAdd w₂).1 (Multiplicative.toAdd w₂).2)
  simp only [exampleAdd_mkEx, PNat.add_coe, Nat.cast_add]
  ring

/-- Classification of all additive functions on `ExampleSemigroup`: every additive map has the
form `A(x, y) = b₁ * x + b₂ * y`. -/
theorem example_addHom_classification {A : ExampleSemigroup → ℂ} (hA : IsAddHomOn Set.univ A) :
    ∃ b₁ b₂ : ℂ, ∀ x y : ℕ+, A (mkEx x y) = b₁ * (x : ℕ) + b₂ * (y : ℕ) := by
  rw [isAddHomOn_iff] at hA
  let b₁ : ℂ := A (mkEx 2 1) - A (mkEx 1 1)
  let b₂ : ℂ := A (mkEx 1 2) - A (mkEx 1 1)
  have h21_12 : A (mkEx 2 1) + A (mkEx 1 2) = 3 * A (mkEx 1 1) := by
    rw [← hA _ (Set.mem_univ _) _ (Set.mem_univ _), mkEx_mul]
    have h21 : (2 : ℕ+) + 1 = 1 + 1 + 1 := rfl
    have h12 : (1 : ℕ+) + 2 = 1 + 1 + 1 := rfl
    rw [h21, h12, ← mkEx_mul, ← mkEx_mul,
      hA _ (Set.mem_univ _) _ (Set.mem_univ _),
      hA _ (Set.mem_univ _) _ (Set.mem_univ _)]
    ring
  have hb₁b₂ : b₁ + b₂ = A (mkEx 1 1) := by
    dsimp [b₁, b₂]
    linear_combination h21_12
  have hb₁_def : b₁ = A (mkEx 2 1) - A (mkEx 1 1) := rfl
  have hb₂_def : b₂ = A (mkEx 1 2) - A (mkEx 1 1) := rfl
  clear_value b₁ b₂
  have hstep_x : ∀ x y : ℕ+, A (mkEx (x + 1) y) = A (mkEx x y) + b₁ := by
    intro x y
    have h := hA (mkEx (x + 1) y) (Set.mem_univ _) (mkEx 1 1) (Set.mem_univ _)
    rw [mkEx_mul] at h
    have hx : x + 1 + 1 = x + 2 := by
      apply PNat.eq
      change (x : ℕ) + 1 + 1 = (x : ℕ) + 2
      omega
    rw [hx, ← mkEx_mul, hA (mkEx x y) (Set.mem_univ _) (mkEx 2 1) (Set.mem_univ _)] at h
    linear_combination -h - hb₁_def
  have hstep_y : ∀ x y : ℕ+, A (mkEx x (y + 1)) = A (mkEx x y) + b₂ := by
    intro x y
    have h := hA (mkEx x (y + 1)) (Set.mem_univ _) (mkEx 1 1) (Set.mem_univ _)
    rw [mkEx_mul] at h
    have hy : y + 1 + 1 = y + 2 := by
      apply PNat.eq
      change (y : ℕ) + 1 + 1 = (y : ℕ) + 2
      omega
    rw [hy, ← mkEx_mul, hA (mkEx x y) (Set.mem_univ _) (mkEx 1 2) (Set.mem_univ _)] at h
    linear_combination -h - hb₂_def
  refine ⟨b₁, b₂, ?_⟩
  intro x y
  induction x using PNat.recOn with
  | one =>
    induction y using PNat.recOn with
    | one =>
      simp only [PNat.val_ofNat, Nat.cast_one, mul_one]
      exact hb₁b₂.symm
    | succ y ihy =>
      rw [hstep_y 1 y, ihy, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
      ring
  | succ x ihx =>
    rw [hstep_x x y, ihx, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    ring

/-- When `|(s₀ : ℤ) - (t₀ : ℤ)| = 1` (i.e. `s₀ = t₀ + 1` or `t₀ = s₀ + 1`), solution family (4) of
Theorem 5.1 cannot occur on `ExampleSemigroup` (`z₀ = (s₀, t₀)`), because
`a₁ ^ s₀ * a₂ ^ t₀ = a₂ ^ s₀ * a₁ ^ t₀` with `a₁, a₂ ≠ 0` forces `a₁ = a₂`, contradicting
`χ ∘ σ ≠ χ`. -/
theorem example_7_1_family4_impossible_of_diff_one {s₀ t₀ : ℕ+}
    (hdiff : s₀ = t₀ + 1 ∨ t₀ = s₀ + 1) {f g : ExampleSemigroup → ℂ} :
    ¬ KannappanSineSubSol4 exampleSigma (mkEx s₀ t₀) f g := by
  rintro ⟨β, b, c, χ, _, _, hχ_exp, hχσ_ne, hz₀, hσz₀, _, _⟩
  obtain ⟨a₁, a₂, ha₁, ha₂, hχ_form⟩ := example_exponential_classification χ hχ_exp
  have heq : a₁ ^ (s₀ : ℕ) * a₂ ^ (t₀ : ℕ) = a₂ ^ (s₀ : ℕ) * a₁ ^ (t₀ : ℕ) := by
    have h1 : χ (mkEx s₀ t₀) = χ (exampleSigma (mkEx s₀ t₀)) := hz₀.trans hσz₀.symm
    simp only [exampleSigma_mkEx, hχ_form] at h1
    rw [h1, mul_comm]
  have ha_eq : a₁ = a₂ := by
    rcases hdiff with rfl | rfl
    · rw [PNat.add_coe, PNat.val_ofNat, pow_succ, pow_succ] at heq
      have hmul : (a₁ ^ (t₀ : ℕ) * a₂ ^ (t₀ : ℕ)) * (a₁ - a₂) = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (pow_ne_zero _ ha₁) (pow_ne_zero _ ha₂)))
    · rw [PNat.add_coe, PNat.val_ofNat, pow_succ, pow_succ] at heq
      have hmul : (a₁ ^ (s₀ : ℕ) * a₂ ^ (s₀ : ℕ)) * (a₂ - a₁) = 0 := by
        linear_combination heq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (pow_ne_zero _ ha₁) (pow_ne_zero _ ha₂)))).symm
  obtain ⟨w, hw⟩ := hχσ_ne
  let x := (Multiplicative.toAdd w).1
  let y := (Multiplicative.toAdd w).2
  have hw_eq : w = mkEx x y := rfl
  rw [hw_eq] at hw
  apply hw
  simp only [exampleSigma_mkEx, hχ_form, ha_eq]
  ring

/-- Explicit realization of Example 7.1 on `ExampleSemigroup` (`z₀ = (s₀, t₀)`): when
`s₀ = t₀ + 1 ∨ t₀ = s₀ + 1`, every solution `(f, g)` of the Kannappan-sine subtraction law on
`ExampleSemigroup` belongs to one of the six remaining families (1), (2), (3), (5), (6), or (7)
of Theorem 5.1. -/
theorem example_7_1_classification_of_diff_one {s₀ t₀ : ℕ+}
    (hdiff : s₀ = t₀ + 1 ∨ t₀ = s₀ + 1) {f g : ExampleSemigroup → ℂ}
    (hfg : IsKannappanSineSubEq exampleSigma (mkEx s₀ t₀) f g) :
    KannappanSineSubSol1 f g ∨
      KannappanSineSubSol2 (mkEx s₀ t₀) f g ∨
      KannappanSineSubSol3 exampleSigma (mkEx s₀ t₀) f g ∨
      KannappanSineSubSol5 exampleSigma (mkEx s₀ t₀) f g ∨
      KannappanSineSubSol6 exampleSigma (mkEx s₀ t₀) f g ∨
      KannappanSineSubSol7 exampleSigma (mkEx s₀ t₀) f g := by
  rcases (theorem_5_1 exampleSigma_involutive).mp hfg with
    h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact False.elim (example_7_1_family4_impossible_of_diff_one hdiff h4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))

end Section7Example

end Papers.arxiv_2401_06147
