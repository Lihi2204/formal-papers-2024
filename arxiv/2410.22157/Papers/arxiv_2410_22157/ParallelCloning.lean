module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22157.CloningGame
public import Papers.arxiv_2410_22157.ProjectorNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Repetition of the 2-Party Quantum Cloning Game (`QCG_2^{\times n}`)

Formalizes Theorem 4 (`\label{thm:optimal2QCGparallel}`, `eq:parallel_rep_2_parties`,
`main.tex:298-315` and Supplemental Material `main.tex:507-576`) of arXiv:2410.22157:

- `ParallelQCG2Strategy`: a general strategy for `n` parallel repetitions of `QCG_2` with an
  arbitrary joint density matrix `ρ` on `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)` and local CPTP channels
  `{E^x_{A E_A → A}}` and `{F^x_{B E_B → B}}` for `x ∈ {0, 1}^n`.
- `parallelQCG2_winProb_le`: every strategy (over arbitrary finite auxiliary Hilbert spaces and
  CPTP channels) wins with probability at most `(1 / 2 + 1 / (2 * √2)) ^ n`.
- `parallelQCG2_productState_winProb`: the `n`-fold tensor product of the optimal `QCG_2` state
  wins with probability `(3 / 4) ^ n`.
- `parallelQCG2_optimalWinProb_bounds` (Theorem 4):
  `(3 / 4) ^ n ≤ ω*(QCG_2^{\times n}) ≤ (1 / 2 + 1 / (2 * √2)) ^ n`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-! ### Single-coordinate and subset EPR projectors -/

/-- Single-coordinate winning projector on `(R_i, A_i, B_i) : Bool × Bool × Bool`:
`|Φ⁺⟩⟨Φ⁺|_{R_i A_i} ⊗ I_{B_i}` when `b = false` and `|Φ⁺⟩⟨Φ⁺|_{R_i B_i} ⊗ I_{A_i}` when
`b = true`. -/
noncomputable def coordBellProj (b : Bool) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    if b = false then
      if p.2.2 = q.2.2 then pureState Cslib.Quantum.bell (p.1, p.2.1) (q.1, q.2.1) else 0
    else
      if p.2.1 = q.2.1 then pureState Cslib.Quantum.bell (p.1, p.2.2) (q.1, q.2.2) else 0

theorem coordBellProj_apply (b : Bool) (p q : Bool × Bool × Bool) :
    coordBellProj b p q =
      if b = false then
        if p.2.2 = q.2.2 then pureState Cslib.Quantum.bell (p.1, p.2.1) (q.1, q.2.1) else 0
      else
        if p.2.1 = q.2.1 then pureState Cslib.Quantum.bell (p.1, p.2.2) (q.1, q.2.2) else 0 := by
  rfl

private theorem pureState_bell_entry (r₁ c₁ r₂ c₂ : Bool) :
    pureState Cslib.Quantum.bell (r₁, c₁) (r₂, c₂) =
      if r₁ = c₁ ∧ r₂ = c₂ then ((1 / 2 : ℝ) : ℂ) else 0 := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases r₁ <;> cases c₁ <;> cases r₂ <;> cases c₂ <;>
    simp only [pureState_apply, bell_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, false_and, star_zero, mul_zero, zero_mul, hsqrt]

/-- `coordBellProj b` is an orthogonal projector for each `b : Bool`. -/
theorem isOrthProj_coordBellProj (b : Bool) : IsOrthProj (coordBellProj b) := by
  refine ⟨?_, ?_⟩
  · change (coordBellProj b)ᴴ = coordBellProj b
    ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
    cases b <;> cases r₁ <;> cases a₁ <;> cases b₁ <;> cases r₂ <;> cases a₂ <;> cases b₂ <;>
      simp only [coordBellProj, conjTranspose_apply, Matrix.of_apply, pureState_bell_entry,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        star_zero, Complex.star_def, Complex.conj_ofReal]
  · ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> cases r₁ <;> cases a₁ <;> cases b₁ <;> cases r₂ <;> cases a₂ <;> cases b₂ <;>
      simp only [coordBellProj, Matrix.of_apply, pureState_bell_entry, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, mul_zero,
        zero_mul, add_zero, zero_add] <;>
      norm_num

/-- Exact 8×8 operator identity (`main.tex:566`):
`(P_{RA} P_{RB})ᴴ (P_{RA} P_{RB}) = (1 / 4) P_{RB}`. -/
theorem coordBellProj_false_mul_true_conjTranspose_mul_self :
    (coordBellProj false * coordBellProj true)ᴴ * (coordBellProj false * coordBellProj true) =
      ((1 / 4 : ℝ) : ℂ) • coordBellProj true := by
  ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases r₁ <;> cases a₁ <;> cases b₁ <;> cases r₂ <;> cases a₂ <;> cases b₂ <;>
    simp only [coordBellProj, Matrix.of_apply, pureState_bell_entry, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, star_zero,
      star_mul', Complex.star_def, Complex.conj_ofReal, mul_zero, zero_mul,
      add_zero, zero_add] <;>
    norm_num

/-- Subset EPR projector on `(Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)` placing
`coordBellProj (x i)` on coordinates `i ∈ S` and the identity on `i ∉ S`. -/
noncomputable def subsetBellProj (n : ℕ) (S : Finset (Fin n)) (x : Fin n → Bool) :
    Matrix ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q =>
    ∏ i : Fin n,
      if i ∈ S then
        coordBellProj (x i) (p.1 i, p.2.1 i, p.2.2 i) (q.1 i, q.2.1 i, q.2.2 i)
      else
        if (p.1 i, p.2.1 i, p.2.2 i) = (q.1 i, q.2.1 i, q.2.2 i) then 1 else 0

/-- The full `n`-parallel winning projector `⨂_{i ∈ [n]} |Φ⁺⟩⟨Φ⁺|_{R_i Q_{x_i}} ⊗ I_{Q_{1-x_i}}`
(`main.tex:512`). -/
noncomputable def parallelBellProj (n : ℕ) (x : Fin n → Bool) :
    Matrix ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ℂ :=
  subsetBellProj n Finset.univ x

theorem parallelBellProj_apply (n : ℕ) (x : Fin n → Bool)
    (p q : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :
    parallelBellProj n x p q =
      ∏ i : Fin n, coordBellProj (x i) (p.1 i, p.2.1 i, p.2.2 i) (q.1 i, q.2.1 i, q.2.2 i) := by
  simp [parallelBellProj, subsetBellProj]

private def tripleBitEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool × Bool) where
  toFun p i := (p.1 i, p.2.1 i, p.2.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv _ := rfl

private theorem subsetBellProj_mul_eq (n : ℕ) (S₁ S₂ : Finset (Fin n)) (x₁ x₂ : Fin n → Bool) :
    subsetBellProj n S₁ x₁ * subsetBellProj n S₂ x₂ =
      Matrix.of fun p q =>
        ∏ i : Fin n,
          ((if i ∈ S₁ then coordBellProj (x₁ i) else 1) *
            (if i ∈ S₂ then coordBellProj (x₂ i) else 1))
            (p.1 i, p.2.1 i, p.2.2 i) (q.1 i, q.2.1 i, q.2.2 i) := by
  ext p q
  simp only [Matrix.mul_apply, subsetBellProj, Matrix.of_apply]
  rw [Fintype.sum_equiv (tripleBitEquiv n) _ (fun f =>
    (∏ i : Fin n, (if i ∈ S₁ then coordBellProj (x₁ i) else 1) (p.1 i, p.2.1 i, p.2.2 i) (f i)) *
    (∏ i : Fin n, (if i ∈ S₂ then coordBellProj (x₂ i) else 1) (f i) (q.1 i, q.2.1 i, q.2.2 i)))]
  · simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (m : Bool × Bool × Bool) =>
      (if i ∈ S₁ then coordBellProj (x₁ i) else 1) (p.1 i, p.2.1 i, p.2.2 i) m *
        (if i ∈ S₂ then coordBellProj (x₂ i) else 1) m (q.1 i, q.2.1 i, q.2.2 i))]
  · intro m
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
    · by_cases hi : i ∈ S₁ <;> simp [hi, tripleBitEquiv, Matrix.one_apply]
    · by_cases hi : i ∈ S₂ <;> simp [hi, tripleBitEquiv, Matrix.one_apply]

/-- Every `subsetBellProj n S x` is an orthogonal projector. -/
theorem isOrthProj_subsetBellProj (n : ℕ) (S : Finset (Fin n)) (x : Fin n → Bool) :
    IsOrthProj (subsetBellProj n S x) := by
  refine ⟨?_, ?_⟩
  · change (subsetBellProj n S x)ᴴ = subsetBellProj n S x
    ext p q
    simp only [conjTranspose_apply, subsetBellProj, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hh := congrFun (congrFun (isOrthProj_coordBellProj (x i)).isHermitian.eq
        (p.1 i, p.2.1 i, p.2.2 i)) (q.1 i, q.2.1 i, q.2.2 i)
      simpa [conjTranspose_apply] using hh
    · simp only [hi, ↓reduceIte]
      by_cases heq : (p.1 i, p.2.1 i, p.2.2 i) = (q.1 i, q.2.1 i, q.2.2 i)
      · simp [heq]
      · simp [heq, Ne.symm heq]
  · rw [subsetBellProj_mul_eq]
    ext p q
    simp only [subsetBellProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, (isOrthProj_coordBellProj (x i)).mul_self]
    · simp [hi, Matrix.one_apply]

/-- Monotonicity of `subsetBellProj` under inclusion: if `S₁ ⊆ S₂`, then
`subsetBellProj n S₂ x ≤ subsetBellProj n S₁ x` (`main.tex:528, 537`). -/
theorem subsetBellProj_le_of_subset {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂)
    (x : Fin n → Bool) :
    subsetBellProj n S₂ x ≤ subsetBellProj n S₁ x := by
  have hmul1 : subsetBellProj n S₁ x * subsetBellProj n S₂ x = subsetBellProj n S₂ x := by
    rw [subsetBellProj_mul_eq]
    ext p q
    simp only [subsetBellProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ S₁
    · have h2 : i ∈ S₂ := hS h1
      simp [h1, h2, (isOrthProj_coordBellProj (x i)).mul_self]
    · by_cases h2 : i ∈ S₂
      · simp [h1, h2]
      · simp [h1, h2, Matrix.one_apply]
  have hmul2 : subsetBellProj n S₂ x * subsetBellProj n S₁ x = subsetBellProj n S₂ x := by
    rw [subsetBellProj_mul_eq]
    ext p q
    simp only [subsetBellProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ S₁
    · have h2 : i ∈ S₂ := hS h1
      simp [h1, h2, (isOrthProj_coordBellProj (x i)).mul_self]
    · by_cases h2 : i ∈ S₂
      · simp [h1, h2]
      · simp [h1, h2, Matrix.one_apply]
  have hdiff : IsOrthProj (subsetBellProj n S₁ x - subsetBellProj n S₂ x) := by
    refine ⟨(isOrthProj_subsetBellProj n S₁ x).isHermitian.sub
      (isOrthProj_subsetBellProj n S₂ x).isHermitian, ?_⟩
    simp only [Matrix.sub_mul, Matrix.mul_sub, (isOrthProj_subsetBellProj n S₁ x).mul_self,
      (isOrthProj_subsetBellProj n S₂ x).mul_self, hmul1, hmul2]
    abel
  exact Matrix.le_iff.mpr hdiff.posSemidef

/-- Norm bound for the product of Alice-only and Bob-only subset projectors (`main.tex:556-562`):
if `x i = false` and `x' i = true` for all `i ∈ S`, then
`‖subsetBellProj n S x * subsetBellProj n S x'‖ ≤ (1 / 2) ^ S.card`. -/
theorem l2_opNorm_subsetBellProj_mul_le {n : ℕ} (S : Finset (Fin n)) (x x' : Fin n → Bool)
    (hx : ∀ i ∈ S, x i = false) (hx' : ∀ i ∈ S, x' i = true) :
    ‖subsetBellProj n S x * subsetBellProj n S x'‖ ≤ (1 / 2 : ℝ) ^ S.card := by
  let C := subsetBellProj n S x * subsetBellProj n S x'
  have hCC : Cᴴ * C = (((1 / 4 : ℝ) ^ S.card : ℝ) : ℂ) • subsetBellProj n S x' := by
    have hCh : Cᴴ = subsetBellProj n S x' * subsetBellProj n S x := by
      simp only [C, conjTranspose_mul, (isOrthProj_subsetBellProj n S x).isHermitian.eq,
        (isOrthProj_subsetBellProj n S x').isHermitian.eq]
    have hmul : Cᴴ * C =
        subsetBellProj n S x' * (subsetBellProj n S x * subsetBellProj n S x') := by
      rw [hCh]
      simp only [C, Matrix.mul_assoc,
        ← Matrix.mul_assoc (subsetBellProj n S x) (subsetBellProj n S x),
        (isOrthProj_subsetBellProj n S x).mul_self]
    rw [hmul, subsetBellProj_mul_eq]
    ext p q
    simp only [Matrix.mul_apply, subsetBellProj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_equiv (tripleBitEquiv n) _ (fun f =>
      (∏ i : Fin n, (if i ∈ S then coordBellProj (x' i) else 1) (p.1 i, p.2.1 i, p.2.2 i) (f i)) *
      (∏ i : Fin n, ((if i ∈ S then coordBellProj (x i) else 1) *
        (if i ∈ S then coordBellProj (x' i) else 1)) (f i) (q.1 i, q.2.1 i, q.2.2 i)))]
    · simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i (m : Bool × Bool × Bool) =>
        (if i ∈ S then coordBellProj (x' i) else 1) (p.1 i, p.2.1 i, p.2.2 i) m *
          ((if i ∈ S then coordBellProj (x i) else 1) *
            (if i ∈ S then coordBellProj (x' i) else 1)) m (q.1 i, q.2.1 i, q.2.2 i))]
      have hfactor : ∀ i : Fin n,
          (∑ m : Bool × Bool × Bool,
            (if i ∈ S then coordBellProj (x' i) else 1) (p.1 i, p.2.1 i, p.2.2 i) m *
              ((if i ∈ S then coordBellProj (x i) else 1) *
                (if i ∈ S then coordBellProj (x' i) else 1)) m (q.1 i, q.2.1 i, q.2.2 i)) =
          (if i ∈ S then ((1 / 4 : ℝ) : ℂ) else 1) *
            (if i ∈ S then coordBellProj (x' i) (p.1 i, p.2.1 i, p.2.2 i) (q.1 i, q.2.1 i, q.2.2 i)
              else if (p.1 i, p.2.1 i, p.2.2 i) = (q.1 i, q.2.1 i, q.2.2 i) then 1 else 0) := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, hx i hi, hx' i hi]
          have h8 := congrFun (congrFun coordBellProj_false_mul_true_conjTranspose_mul_self
            (p.1 i, p.2.1 i, p.2.2 i)) (q.1 i, q.2.1 i, q.2.2 i)
          have hch8 : (coordBellProj false * coordBellProj true)ᴴ *
              (coordBellProj false * coordBellProj true) =
              coordBellProj true * (coordBellProj false * coordBellProj true) := by
            rw [conjTranspose_mul, (isOrthProj_coordBellProj false).isHermitian.eq,
              (isOrthProj_coordBellProj true).isHermitian.eq, Matrix.mul_assoc,
              ← Matrix.mul_assoc (coordBellProj false) (coordBellProj false),
              (isOrthProj_coordBellProj false).mul_self]
          rw [hch8] at h8
          simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using h8
        · simp [hi, Matrix.one_apply]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hfilt]
      push_cast; rfl
    · intro m
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi, tripleBitEquiv, Matrix.one_apply]
  have hsq : ‖C‖ * ‖C‖ ≤ ((1 / 2 : ℝ) ^ S.card) * ((1 / 2 : ℝ) ^ S.card) := by
    calc
      ‖C‖ * ‖C‖ = ‖Cᴴ * C‖ := (Matrix.l2_opNorm_conjTranspose_mul_self C).symm
      _ = ‖(((1 / 4 : ℝ) ^ S.card : ℝ) : ℂ) • subsetBellProj n S x'‖ := by rw [hCC]
      _ = (1 / 4 : ℝ) ^ S.card * ‖subsetBellProj n S x'‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 4 : ℝ) ^ S.card * 1 :=
            mul_le_mul_of_nonneg_left (isOrthProj_subsetBellProj n S x').l2_opNorm_le_one
              (by positivity)
      _ = ((1 / 2 : ℝ) ^ S.card) * ((1 / 2 : ℝ) ^ S.card) := by
            rw [mul_one, ← mul_pow]
            norm_num
  nlinarith [norm_nonneg C, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) S.card]

/-! ### Unitary lifting on `(R, (A, E_A), (B, E_B))` and upper bound for unitary strategies -/

/-- Lift an operator on `(R, A, B)` to `R × (A × E_A) × (B × E_B)` acting as identity on
`E_A` and `E_B`. -/
def liftAux {n : ℕ} {E_A E_B : Type*} [DecidableEq E_A] [DecidableEq E_B]
    (M : Matrix ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ℂ) :
    Matrix ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))
      ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) ℂ :=
  Matrix.of fun p q =>
    if p.2.1.2 = q.2.1.2 ∧ p.2.2.2 = q.2.2.2 then
      M (p.1, p.2.1.1, p.2.2.1) (q.1, q.2.1.1, q.2.2.1)
    else 0

/-- Equivalence grouping `(R, A, B)` and `(E_A, E_B)`. -/
def liftAuxEquiv (n : ℕ) (E_A E_B : Type*) :
    ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) ≃
      (((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) × (E_A × E_B)) where
  toFun p := ((p.1, p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2))
  invFun q := (q.1.1, (q.1.2.1, q.2.1), (q.1.2.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem liftAuxEquiv_apply (n : ℕ) (E_A E_B : Type*)
    (p : (Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) :
    liftAuxEquiv n E_A E_B p = ((p.1, p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)) := by
  rfl

theorem liftAuxEquiv_symm_apply (n : ℕ) (E_A E_B : Type*)
    (q : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) × (E_A × E_B)) :
    (liftAuxEquiv n E_A E_B).symm q = (q.1.1, (q.1.2.1, q.2.1), (q.1.2.2, q.2.2)) := by
  rfl

private theorem liftAux_eq_reindex {n : ℕ} {E_A E_B : Type*} [DecidableEq E_A] [DecidableEq E_B]
    (M : Matrix ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ℂ) :
    liftAux (E_A := E_A) (E_B := E_B) M =
      Matrix.reindex (liftAuxEquiv n E_A E_B).symm (liftAuxEquiv n E_A E_B).symm
        (M ⊗ₖ (1 : Matrix (E_A × E_B) (E_A × E_B) ℂ)) := by
  ext p q
  simp only [liftAux, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, liftAuxEquiv, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero]

private theorem liftAux_mul {n : ℕ} {E_A E_B : Type*} [Fintype E_A] [Fintype E_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (M N : Matrix ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ℂ) :
    liftAux (E_A := E_A) (E_B := E_B) M * liftAux N = liftAux (M * N) := by
  ext p q
  simp only [Matrix.mul_apply, liftAux, Matrix.of_apply]
  rw [Fintype.sum_equiv (liftAuxEquiv n E_A E_B) _ (fun z =>
    (if p.2.1.2 = z.2.1 ∧ p.2.2.2 = z.2.2 then M (p.1, p.2.1.1, p.2.2.1) z.1 else 0) *
    (if z.2.1 = q.2.1.2 ∧ z.2.2 = q.2.2.2 then N z.1 (q.1, q.2.1.1, q.2.2.1) else 0))]
  · rw [Fintype.sum_prod_type_right]
    by_cases h : p.2.1.2 = q.2.1.2 ∧ p.2.2.2 = q.2.2.2
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (q.2.1.2, q.2.2.2)]
      · simp
      · intro e _ he
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : ¬(e.1 = q.2.1.2 ∧ e.2 = q.2.2.2) := fun ⟨a, b⟩ => he (Prod.ext a b)
        simp [hne]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : p.2.1.2 = e.1 ∧ p.2.2.2 = e.2
      · have h2 : ¬(e.1 = q.2.1.2 ∧ e.2 = q.2.2.2) := fun ⟨a, b⟩ =>
          h ⟨h1.1.trans a, h1.2.trans b⟩
        simp [h2]
      · simp [h1]
  · intro z; rfl

/-- Tensor unitary `I_R ⊗ U_{A E_A} ⊗ V_{B E_B}` on `R × (A × E_A) × (B × E_B)`. -/
def localUnitary {n : ℕ} {E_A E_B : Type*}
    (U : Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ)
    (V : Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ) :
    Matrix ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))
      ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) ℂ :=
  (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (U ⊗ₖ V)

private theorem localUnitary_mem_unitaryGroup {n : ℕ} {E_A E_B : Type*}
    [Fintype E_A] [Fintype E_B] [DecidableEq E_A] [DecidableEq E_B]
    {U : Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ}
    {V : Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hV : V ∈ unitaryGroup _ ℂ) :
    localUnitary U V ∈ unitaryGroup _ ℂ := by
  have hUV : U ⊗ₖ V ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,
      show U * Uᴴ = 1 from by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU,
      show V * Vᴴ = 1 from by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV,
      one_kronecker_one]
  rw [localUnitary, mem_unitaryGroup_iff]
  change ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (U ⊗ₖ V)) *
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (U ⊗ₖ V))ᴴ = 1
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    show (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 from by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUV,
    one_kronecker_one]

private theorem localUnitary_conj_subsetBellProj_false {n : ℕ} {E_A E_B : Type*}
    [Fintype E_A] [Fintype E_B] [DecidableEq E_A] [DecidableEq E_B]
    (S : Finset (Fin n)) (x : Fin n → Bool) (hx : ∀ i ∈ S, x i = false)
    (U : Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ)
    {V₁ V₂ : Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ}
    (hV₁ : V₁ ∈ unitaryGroup _ ℂ) (hV₂ : V₂ ∈ unitaryGroup _ ℂ) :
    (localUnitary U V₁)ᴴ * liftAux (subsetBellProj n S x) * localUnitary U V₁ =
      (localUnitary U V₂)ᴴ * liftAux (subsetBellProj n S x) * localUnitary U V₂ := by
  have hformula : ∀ (V : Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ),
      V ∈ unitaryGroup _ ℂ →
      (localUnitary U V)ᴴ * liftAux (subsetBellProj n S x) * localUnitary U V =
        Matrix.of fun p q =>
          if p.2.2 = q.2.2 then
            ∑ a₁ : (Fin n → Bool) × E_A, ∑ a₂ : (Fin n → Bool) × E_A,
              star (U a₁ p.2.1) *
                (if a₁.2 = a₂.2 then
                  ∏ i : Fin n,
                    if i ∈ S then pureState Cslib.Quantum.bell (p.1 i, a₁.1 i) (q.1 i, a₂.1 i)
                    else if p.1 i = q.1 i ∧ a₁.1 i = a₂.1 i then 1 else 0
                else 0) *
                U a₂ q.2.1
          else 0 := by
    intro V hV
    have hVV : Vᴴ * V = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
    ext ⟨r₁, ae₁, be₁⟩ ⟨r₂, ae₂, be₂⟩
    simp only [Matrix.mul_apply, localUnitary, conjTranspose_kronecker, conjTranspose_one,
      kroneckerMap_apply, Matrix.one_apply, liftAux, Matrix.of_apply, subsetBellProj]
    have hproj_eq : ∀ (r₁' r₂' : Fin n → Bool) (a₁ a₂ : (Fin n → Bool) × E_A)
        (b₁ b₂ : (Fin n → Bool) × E_B),
        (if a₁.2 = a₂.2 ∧ b₁.2 = b₂.2 then
          ∏ i : Fin n,
            if i ∈ S then coordBellProj (x i) (r₁' i, a₁.1 i, b₁.1 i) (r₂' i, a₂.1 i, b₂.1 i)
            else if (r₁' i, a₁.1 i, b₁.1 i) = (r₂' i, a₂.1 i, b₂.1 i) then 1 else 0
        else 0) =
        (if b₁ = b₂ then (1 : ℂ) else 0) *
        (if a₁.2 = a₂.2 then
          ∏ i : Fin n, if i ∈ S then pureState Cslib.Quantum.bell (r₁' i, a₁.1 i) (r₂' i, a₂.1 i)
            else if r₁' i = r₂' i ∧ a₁.1 i = a₂.1 i then 1 else 0
        else 0) := by
      intro r₁' r₂' a₁ a₂ b₁ b₂
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [and_true, ↓reduceIte, one_mul]
        by_cases ha : a₁.2 = a₂.2
        · simp only [ha, ↓reduceIte]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [hi, hx i hi, coordBellProj]
          · simp [hi]
        · simp [ha]
      · simp only [hb, ↓reduceIte, zero_mul]
        by_cases ha : a₁.2 = a₂.2 ∧ b₁.2 = b₂.2
        · simp only [ha]
          have hb1 : b₁.1 ≠ b₂.1 := fun h => hb (Prod.ext h ha.2)
          have hex : ∃ i : Fin n, b₁.1 i ≠ b₂.1 i := by
            by_contra hall; push Not at hall; exact hb1 (funext hall)
          rcases hex with ⟨i₀, hi₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          by_cases hi : i₀ ∈ S
          · simp [hi, hx i₀ hi, coordBellProj, hi₀]
          · simp [hi, hi₀]
        · simp [ha]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ (a₂ : (Fin n → Bool) × E_A) (b₂ : (Fin n → Bool) × E_B),
          (∑ z : (Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B),
            (if r₁ = z.1 then (1 : ℂ) else 0) * (Uᴴ ae₁ z.2.1 * Vᴴ be₁ z.2.2) *
              (if z.2.1.2 = a₂.2 ∧ z.2.2.2 = b₂.2 then
                ∏ i : Fin n,
                  if i ∈ S then coordBellProj (x i) (z.1 i, z.2.1.1 i, z.2.2.1 i)
                    (r₂ i, a₂.1 i, b₂.1 i)
                  else if (z.1 i, z.2.1.1 i, z.2.2.1 i) = (r₂ i, a₂.1 i, b₂.1 i) then 1 else 0
              else 0)) =
          Vᴴ be₁ b₂ * ∑ a₁ : (Fin n → Bool) × E_A,
            star (U a₁ ae₁) *
              (if a₁.2 = a₂.2 then
                ∏ i : Fin n,
                  if i ∈ S then pureState Cslib.Quantum.bell (r₁ i, a₁.1 i) (r₂ i, a₂.1 i)
                  else if r₁ i = r₂ i ∧ a₁.1 i = a₂.1 i then 1 else 0
              else 0) := by
        intro a₂ b₂
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          simp_rw [hproj_eq]
          rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, conjTranspose_apply]
            ring
          · intro b₁ _ hb₁; simp [hb₁]
          · simp
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
        · simp
      simp_rw [hinner]
      calc
        ∑ a₂ : (Fin n → Bool) × E_A, ∑ b₂ : (Fin n → Bool) × E_B,
            Vᴴ be₁ b₂ *
              (∑ a₁ : (Fin n → Bool) × E_A, star (U a₁ ae₁) *
                (if a₁.2 = a₂.2 then
                  ∏ i : Fin n,
                    if i ∈ S then pureState Cslib.Quantum.bell (r₁ i, a₁.1 i) (r₂ i, a₂.1 i)
                    else if r₁ i = r₂ i ∧ a₁.1 i = a₂.1 i then 1 else 0
                else 0)) * (U a₂ ae₂ * V b₂ be₂)
            = (∑ b₂ : (Fin n → Bool) × E_B, Vᴴ be₁ b₂ * V b₂ be₂) *
              (∑ a₁ : (Fin n → Bool) × E_A, ∑ a₂ : (Fin n → Bool) × E_A,
                star (U a₁ ae₁) *
                  (if a₁.2 = a₂.2 then
                    ∏ i : Fin n,
                      if i ∈ S then pureState Cslib.Quantum.bell (r₁ i, a₁.1 i) (r₂ i, a₂.1 i)
                      else if r₁ i = r₂ i ∧ a₁.1 i = a₂.1 i then 1 else 0
                  else 0) * U a₂ ae₂) := by
              conv_rhs => arg 2; rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b₂ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₁ _ => by ring
        _ = (if be₁ = be₂ then (1 : ℂ) else 0) *
              (∑ a₁ : (Fin n → Bool) × E_A, ∑ a₂ : (Fin n → Bool) × E_A,
                star (U a₁ ae₁) *
                  (if a₁.2 = a₂.2 then
                    ∏ i : Fin n,
                      if i ∈ S then pureState Cslib.Quantum.bell (r₁ i, a₁.1 i) (r₂ i, a₂.1 i)
                      else if r₁ i = r₂ i ∧ a₁.1 i = a₂.1 i then 1 else 0
                  else 0) * U a₂ ae₂) := by
              congr 1
              have hcomp := congrFun (congrFun hVV be₁) be₂
              simpa [Matrix.mul_apply, Matrix.one_apply] using hcomp
        _ = _ := by split_ifs <;> simp
    · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
    · simp
  rw [hformula V₁ hV₁, hformula V₂ hV₂]

private theorem localUnitary_conj_subsetBellProj_true {n : ℕ} {E_A E_B : Type*}
    [Fintype E_A] [Fintype E_B] [DecidableEq E_A] [DecidableEq E_B]
    (S : Finset (Fin n)) (x : Fin n → Bool) (hx : ∀ i ∈ S, x i = true)
    {U₁ U₂ : Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup _ ℂ) (hU₂ : U₂ ∈ unitaryGroup _ ℂ)
    (V : Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ) :
    (localUnitary U₁ V)ᴴ * liftAux (subsetBellProj n S x) * localUnitary U₁ V =
      (localUnitary U₂ V)ᴴ * liftAux (subsetBellProj n S x) * localUnitary U₂ V := by
  -- Reduce to `localUnitary_conj_subsetBellProj_false` by swapping A and B!
  let swap : ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) ≃
      ((Fin n → Bool) × ((Fin n → Bool) × E_B) × ((Fin n → Bool) × E_A)) :=
    { toFun := fun p => (p.1, p.2.2, p.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hnot : ∀ i ∈ S, (!(x i)) = false := fun i hi => by simp [hx i hi]
  have hsw := localUnitary_conj_subsetBellProj_false (E_A := E_B) (E_B := E_A)
    S (fun i => !(x i)) hnot V hU₁ hU₂
  ext p q
  have h1 := congrFun (congrFun hsw (swap p)) (swap q)
  have hre : ∀ (U : Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ),
      ((localUnitary U V)ᴴ * liftAux (E_A := E_A) (E_B := E_B) (subsetBellProj n S x) *
        localUnitary U V) p q =
      ((localUnitary V U)ᴴ *
        liftAux (E_A := E_B) (E_B := E_A) (subsetBellProj n S (fun i => !(x i))) *
        localUnitary V U) (swap p) (swap q) := by
    intro U
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv swap _ _ fun z₁ => ?_
    congr 1
    · refine Fintype.sum_equiv swap _ _ fun z₂ => ?_
      congr 1
      · simp only [localUnitary, conjTranspose_apply, kroneckerMap_apply, swap, Equiv.coe_fn_mk,
          Matrix.one_apply, star_mul']
        ring
      · simp only [liftAux, Matrix.of_apply, subsetBellProj, swap, Equiv.coe_fn_mk]
        by_cases haux : z₂.2.1.2 = z₁.2.1.2 ∧ z₂.2.2.2 = z₁.2.2.2
        · simp only [haux, and_self, ↓reduceIte]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [hi, hx i hi, coordBellProj]
          · simp only [hi, ↓reduceIte, Prod.mk.injEq]
            by_cases h1 : z₂.1 i = z₁.1 i <;> by_cases h2 : z₂.2.1.1 i = z₁.2.1.1 i <;>
              by_cases h3 : z₂.2.2.1 i = z₁.2.2.1 i <;> simp [h1, h2, h3]
        · have haux' : ¬(z₂.2.2.2 = z₁.2.2.2 ∧ z₂.2.1.2 = z₁.2.1.2) :=
            fun ⟨a, b⟩ => haux ⟨b, a⟩
          simp [haux, haux']
    · simp only [localUnitary, kroneckerMap_apply, swap, Equiv.coe_fn_mk, Matrix.one_apply]; ring
  rw [hre U₁, hre U₂, h1]

/-- Key pairwise product norm bound (`main.tex:542-571`):
`‖M^x * M^{x'}‖ ≤ (1 / √2) ^ #{i | x i ≠ x' i}`. -/
theorem l2_opNorm_unitary_parallelBellProj_mul_le {n : ℕ} {E_A E_B : Type*}
    [Fintype E_A] [Fintype E_B] [Nonempty E_A] [Nonempty E_B] [DecidableEq E_A] [DecidableEq E_B]
    (U : (Fin n → Bool) → Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ)
    (V : (Fin n → Bool) → Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ)
    (hU : ∀ x, U x ∈ unitaryGroup _ ℂ) (hV : ∀ x, V x ∈ unitaryGroup _ ℂ)
    (x x' : Fin n → Bool) :
    let M (y : Fin n → Bool) :=
      (localUnitary (U y) (V y))ᴴ * liftAux (parallelBellProj n y) * localUnitary (U y) (V y)
    ‖M x * M x'‖ ≤ (1 / Real.sqrt 2) ^ (Finset.univ.filter fun i : Fin n => x i ≠ x' i).card := by
  intro M
  have hbound_given : ∀ (y y' : Fin n → Bool),
      let T := Finset.univ.filter fun i : Fin n => y i ≠ y' i
      let TA := T.filter fun i : Fin n => y i = false
      ‖M y * M y'‖ ≤ (1 / 2 : ℝ) ^ TA.card := by
    intro y y' T TA
    have hTA_y : ∀ i ∈ TA, y i = false := fun i hi => (Finset.mem_filter.mp hi).2
    have hTA_y' : ∀ i ∈ TA, y' i = true := by
      intro i hi
      have hne : y i ≠ y' i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hf : y i = false := (Finset.mem_filter.mp hi).2
      cases h : y' i
      · exact (hne (hf.trans h.symm)).elim
      · rfl
    let MyA := (localUnitary (U y) (V y))ᴴ * liftAux (subsetBellProj n TA y) *
      localUnitary (U y) (V y)
    let My'B := (localUnitary (U y') (V y'))ᴴ * liftAux (subsetBellProj n TA y') *
      localUnitary (U y') (V y')
    have hproj_lift : ∀ (S : Finset (Fin n)) (z : Fin n → Bool),
        IsOrthProj (liftAux (E_A := E_A) (E_B := E_B) (subsetBellProj n S z)) := by
      intro S z
      rw [liftAux_eq_reindex]
      exact ((isOrthProj_subsetBellProj n S z).kronecker IsOrthProj.one).reindex _
    have hMy : IsOrthProj (M y) :=
      (hproj_lift Finset.univ y).conj_unitary (localUnitary_mem_unitaryGroup (hU y) (hV y))
    have hMy' : IsOrthProj (M y') :=
      (hproj_lift Finset.univ y').conj_unitary (localUnitary_mem_unitaryGroup (hU y') (hV y'))
    have hMyA : IsOrthProj MyA :=
      (hproj_lift TA y).conj_unitary (localUnitary_mem_unitaryGroup (hU y) (hV y))
    have hMy'B : IsOrthProj My'B :=
      (hproj_lift TA y').conj_unitary (localUnitary_mem_unitaryGroup (hU y') (hV y'))
    have hle_lift : ∀ (S : Finset (Fin n)) (z : Fin n → Bool),
        liftAux (E_A := E_A) (E_B := E_B) (parallelBellProj n z) ≤
          liftAux (subsetBellProj n S z) := by
      intro S z
      rw [Matrix.le_iff, liftAux_eq_reindex, liftAux_eq_reindex]
      have hsub :
          Matrix.reindex (liftAuxEquiv n E_A E_B).symm (liftAuxEquiv n E_A E_B).symm
            (subsetBellProj n S z ⊗ₖ (1 : Matrix (E_A × E_B) (E_A × E_B) ℂ)) -
          Matrix.reindex (liftAuxEquiv n E_A E_B).symm (liftAuxEquiv n E_A E_B).symm
            (parallelBellProj n z ⊗ₖ (1 : Matrix (E_A × E_B) (E_A × E_B) ℂ)) =
          Matrix.reindex (liftAuxEquiv n E_A E_B).symm (liftAuxEquiv n E_A E_B).symm
            ((subsetBellProj n S z - parallelBellProj n z) ⊗ₖ
              (1 : Matrix (E_A × E_B) (E_A × E_B) ℂ)) := by
        ext p q
        simp [Matrix.reindex_apply, kroneckerMap_apply, sub_mul]
      rw [hsub]
      exact ((Matrix.le_iff.mp (subsetBellProj_le_of_subset (Finset.subset_univ S) z)).kronecker
        Matrix.PosSemidef.one).submatrix _
    have hleA : M y ≤ MyA := by
      rw [Matrix.le_iff]
      have hsub : MyA - M y = (localUnitary (U y) (V y))ᴴ *
          (liftAux (subsetBellProj n TA y) - liftAux (parallelBellProj n y)) *
          localUnitary (U y) (V y) := by
        simp [MyA, M, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      exact (Matrix.le_iff.mp (hle_lift TA y)).conjTranspose_mul_mul_same _
    have hleB : M y' ≤ My'B := by
      rw [Matrix.le_iff]
      have hsub : My'B - M y' = (localUnitary (U y') (V y'))ᴴ *
          (liftAux (subsetBellProj n TA y') - liftAux (parallelBellProj n y')) *
          localUnitary (U y') (V y') := by
        simp [My'B, M, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      exact (Matrix.le_iff.mp (hle_lift TA y')).conjTranspose_mul_mul_same _
    have h1 : ‖M y * M y'‖ ≤ ‖MyA * My'B‖ :=
      norm_mul_le_of_le_proj hMy hMyA hMy' hMy'B hleA hleB
    let W := localUnitary (U y) (V y')
    have hW : W ∈ unitaryGroup _ ℂ := localUnitary_mem_unitaryGroup (hU y) (hV y')
    have hW_mul : W * Wᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
    have hMyA_eq : MyA = Wᴴ * liftAux (subsetBellProj n TA y) * W :=
      localUnitary_conj_subsetBellProj_false TA y hTA_y (U y) (hV y) (hV y')
    have hMy'B_eq : My'B = Wᴴ * liftAux (subsetBellProj n TA y') * W :=
      localUnitary_conj_subsetBellProj_true TA y' hTA_y' (hU y') (hU y) (V y')
    have hprod_eq :
        MyA * My'B = Wᴴ * liftAux (subsetBellProj n TA y * subsetBellProj n TA y') * W := by
      rw [hMyA_eq, hMy'B_eq, ← liftAux_mul]
      calc
        Wᴴ * liftAux (subsetBellProj n TA y) * W * (Wᴴ * liftAux (subsetBellProj n TA y') * W)
            = Wᴴ * liftAux (subsetBellProj n TA y) * (W * Wᴴ) *
                liftAux (subsetBellProj n TA y') * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (liftAux (subsetBellProj n TA y) * liftAux (subsetBellProj n TA y')) * W := by
              rw [hW_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hWh : Wᴴ ∈ unitaryGroup _ ℂ := by
      simpa only [star_eq_conjTranspose] using Unitary.star_mem hW
    calc
      ‖M y * M y'‖ ≤ ‖MyA * My'B‖ := h1
      _ = ‖Wᴴ * liftAux (subsetBellProj n TA y * subsetBellProj n TA y') * W‖ := by rw [hprod_eq]
      _ = ‖liftAux (E_A := E_A) (E_B := E_B)
            (subsetBellProj n TA y * subsetBellProj n TA y')‖ := by
            rw [l2_opNorm_mul_unitary _ hW, l2_opNorm_unitary_mul hWh]
      _ = ‖subsetBellProj n TA y * subsetBellProj n TA y'‖ := by
            rw [liftAux_eq_reindex, l2_opNorm_reindex, l2_opNorm_kronecker_one]
      _ ≤ (1 / 2 : ℝ) ^ TA.card := l2_opNorm_subsetBellProj_mul_le TA y y' hTA_y hTA_y'
  let T := Finset.univ.filter fun i : Fin n => x i ≠ x' i
  let TA := T.filter fun i : Fin n => x i = false
  let TB := T.filter fun i : Fin n => x' i = false
  have hT_card : TA.card + TB.card = T.card := by
    have hdisj : Disjoint TA TB := by
      rw [Finset.disjoint_filter]
      intro i hi h1 h2
      have hne : x i ≠ x' i := (Finset.mem_filter.mp hi).2
      exact hne (h1.trans h2.symm)
    have hunion : TA ∪ TB = T := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, TA, TB]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have hne : x i ≠ x' i := (Finset.mem_filter.mp hi).2
        cases hx : x i
        · exact Or.inl ⟨hi, rfl⟩
        · cases hx' : x' i
          · exact Or.inr ⟨hi, rfl⟩
          · exact (hne (hx.trans hx'.symm)).elim
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpow_le : ∀ m : ℕ, T.card ≤ 2 * m →
      (1 / 2 : ℝ) ^ m ≤ (1 / Real.sqrt 2) ^ T.card := by
    intro m hm
    have hhalf : (1 / 2 : ℝ) ^ m = (1 / Real.sqrt 2) ^ (2 * m) := by
      rw [pow_mul]
      congr 1
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hhalf]
    have hle1 : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num)
    exact pow_le_pow_of_le_one (by positivity) hle1 hm
  by_cases hcase : T.card ≤ 2 * TA.card
  · exact (hbound_given x x').trans (hpow_le TA.card hcase)
  · have hcase' : T.card ≤ 2 * TB.card := by omega
    have hT_symm : (Finset.univ.filter fun i : Fin n => x' i ≠ x i) = T := by
      ext i; simp [T, ne_comm]
    have hTA_symm : ((Finset.univ.filter fun i : Fin n => x' i ≠ x i).filter
        fun i : Fin n => x' i = false) = TB := by
      rw [hT_symm]
    have hcomm : ‖M x * M x'‖ = ‖M x' * M x‖ := by
      have hproj : ∀ y, (M y)ᴴ = M y := fun y => by
        have h1 : IsOrthProj (liftAux (E_A := E_A) (E_B := E_B) (parallelBellProj n y)) := by
          rw [liftAux_eq_reindex]
          exact ((isOrthProj_subsetBellProj n Finset.univ y).kronecker IsOrthProj.one).reindex _
        exact (h1.conj_unitary (localUnitary_mem_unitaryGroup (hU y) (hV y))).isHermitian.eq
      rw [← Matrix.l2_opNorm_conjTranspose (M x * M x'), conjTranspose_mul, hproj x, hproj x']
    rw [hcomm]
    have hb := hbound_given x' x
    dsimp only at hb
    rw [hTA_symm] at hb
    exact hb.trans (hpow_le TB.card hcase')

/-- Unitary-strategy upper bound (`main.tex:523, 575`):
`(1 / 2^n) * ‖∑ x, M^x‖ ≤ (1 / 2 + 1 / (2 * √2)) ^ n`. -/
theorem parallelQCG2_unitary_norm_le {n : ℕ} {E_A E_B : Type*}
    [Fintype E_A] [Fintype E_B] [Nonempty E_A] [Nonempty E_B] [DecidableEq E_A] [DecidableEq E_B]
    (U : (Fin n → Bool) → Matrix ((Fin n → Bool) × E_A) ((Fin n → Bool) × E_A) ℂ)
    (V : (Fin n → Bool) → Matrix ((Fin n → Bool) × E_B) ((Fin n → Bool) × E_B) ℂ)
    (hU : ∀ x, U x ∈ unitaryGroup _ ℂ) (hV : ∀ x, V x ∈ unitaryGroup _ ℂ) :
    (1 / (2 : ℝ) ^ n) *
      ‖∑ x : Fin n → Bool,
        (localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) * localUnitary (U x) (V x)‖ ≤
      (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  let M (y : Fin n → Bool) :=
    (localUnitary (U y) (V y))ᴴ * liftAux (parallelBellProj n y) * localUnitary (U y) (V y)
  have hMproj : ∀ y : Fin n → Bool, IsOrthProj (M y) := fun y => by
    have h1 : IsOrthProj (liftAux (E_A := E_A) (E_B := E_B) (parallelBellProj n y)) := by
      rw [liftAux_eq_reindex]
      exact ((isOrthProj_subsetBellProj n Finset.univ y).kronecker IsOrthProj.one).reindex _
    exact h1.conj_unitary (localUnitary_mem_unitaryGroup (hU y) (hV y))
  have hlem :=
    norm_sum_orthProj_le M hMproj (xorShiftPerm n) (mutuallyOrthogonalPerms_xorShiftPerm n)
  have hsup : ∀ k : Fin n → Bool,
      Finset.univ.sup' Finset.univ_nonempty
          (fun x : Fin n → Bool => ‖M x * M (xorShiftPerm n k x)‖) ≤
        (1 / Real.sqrt 2) ^ (Finset.univ.filter fun i : Fin n => k i = true).card := by
    intro k
    refine Finset.sup'_le _ _ fun x _ => ?_
    have hfilt : (Finset.univ.filter fun i : Fin n => x i ≠ xorShiftPerm n k x i) =
        Finset.univ.filter fun i : Fin n => k i = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xorShiftPerm_apply]
      cases x i <;> cases k i <;> simp
    simpa only [hfilt] using
      l2_opNorm_unitary_parallelBellProj_mul_le U V hU hV x (xorShiftPerm n k x)
  have hsum_eval :
      ∑ k : Fin n → Bool,
          (1 / Real.sqrt 2) ^ (Finset.univ.filter fun i : Fin n => k i = true).card =
        (1 + 1 / Real.sqrt 2) ^ n := by
    have hprod : ∀ k : Fin n → Bool,
        (1 / Real.sqrt 2) ^ (Finset.univ.filter fun i : Fin n => k i = true).card =
          ∏ i : Fin n, if k i = true then (1 / Real.sqrt 2 : ℝ) else 1 := by
      intro k
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      if b = true then (1 / Real.sqrt 2 : ℝ) else 1)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring_nf
  calc
    (1 / (2 : ℝ) ^ n) * ‖∑ x : Fin n → Bool, M x‖
        ≤ (1 / (2 : ℝ) ^ n) * ∑ k : Fin n → Bool,
            Finset.univ.sup' Finset.univ_nonempty (fun x => ‖M x * M (xorShiftPerm n k x)‖) :=
          mul_le_mul_of_nonneg_left hlem (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ n) * ∑ k : Fin n → Bool,
          (1 / Real.sqrt 2) ^ (Finset.univ.filter fun i : Fin n => k i = true).card :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hsup k) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) * (1 + 1 / Real.sqrt 2) ^ n := by rw [hsum_eval]
    _ = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
          rw [one_div, ← inv_pow, ← mul_pow]
          congr 1
          ring

/-! ### General CPTP strategies for `QCG_2^{\times n}` and Theorem 4 -/

/-- A general strategy for `n` parallel repetitions of `QCG_2` (`main.tex:305`):
a joint density matrix `ρ` on `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)` and local CPTP channels
`aliceChannel x : (A ⊗ E_A) → A` and `bobChannel x : (B ⊗ E_B) → B` for `x ∈ {0, 1}^n`. -/
structure ParallelQCG2Strategy (n : ℕ) (E_A E_B J_A J_B : Type*)
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B] where
  /-- Initial joint state shared among the referee, Alice, and Bob. -/
  rho : Matrix ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))
    ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) ℂ
  /-- The initial state is a valid density matrix. -/
  isDensityMatrix_rho : IsDensityMatrix rho
  /-- Alice's local CPTP channel on input `x : Fin n → Bool`. -/
  aliceChannel : (Fin n → Bool) → KrausChannel ((Fin n → Bool) × E_A) (Fin n → Bool) J_A
  /-- Bob's local CPTP channel on input `x : Fin n → Bool`. -/
  bobChannel : (Fin n → Bool) → KrausChannel ((Fin n → Bool) × E_B) (Fin n → Bool) J_B

/-- Apply `I_R ⊗ E_A ⊗ E_B` to a tripartite state on `R × (A × E_A) × (B × E_B)`. -/
def applyParallelChannels {n : ℕ} {E_A E_B J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (chA : KrausChannel ((Fin n → Bool) × E_A) (Fin n → Bool) J_A)
    (chB : KrausChannel ((Fin n → Bool) × E_B) (Fin n → Bool) J_B) :
    KrausChannel ((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B))
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) (Unit × J_A × J_B) :=
  (KrausChannel.id (Fin n → Bool)).tensor (chA.tensor chB)

theorem applyParallelChannels_kraus {n : ℕ} {E_A E_B J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (chA : KrausChannel ((Fin n → Bool) × E_A) (Fin n → Bool) J_A)
    (chB : KrausChannel ((Fin n → Bool) × E_B) (Fin n → Bool) J_B) (jA : J_A) (jB : J_B) :
    (applyParallelChannels chA chB).kraus ((), jA, jB) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (chA.kraus jA ⊗ₖ chB.kraus jB) := by
  simp [applyParallelChannels]

/-- Winning probability `ω(QCG_2^{\times n}, S)` of a strategy `S` (`main.tex:512`). -/
noncomputable def parallelQCG2WinProb {n : ℕ} {E_A E_B J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (S : ParallelQCG2Strategy n E_A E_B J_A J_B) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
    (parallelBellProj n x *
      (applyParallelChannels (S.aliceChannel x) (S.bobChannel x)).apply S.rho).trace.re

theorem parallelQCG2WinProb_eq {n : ℕ} {E_A E_B J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (S : ParallelQCG2Strategy n E_A E_B J_A J_B) :
    parallelQCG2WinProb S = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool,
      (parallelBellProj n x *
        (applyParallelChannels (S.aliceChannel x) (S.bobChannel x)).apply S.rho).trace.re := by
  rfl

/-- Optimal winning probability `ω*(QCG_2^{\times n})` over all finite-dimensional strategies
(`main.tex:309-313`). -/
noncomputable def parallelQCG2OptimalWinProb (n : ℕ) : ℝ :=
  sSup { p : ℝ | ∃ (dEA dEB dJA dJB : ℕ)
      (S : ParallelQCG2Strategy n (Fin dEA) (Fin dEB) (Fin dJA) (Fin dJB)),
      parallelQCG2WinProb S = p }

/-- **Upper bound of Theorem 4 (`\label{thm:optimal2QCGparallel}`, `main.tex:309-313`)**:
every strategy `S` for `QCG_2^{\times n}` over arbitrary finite-dimensional auxiliary spaces and
CPTP channels has winning probability at most `(1 / 2 + 1 / (2 * √2)) ^ n`. -/
theorem parallelQCG2_winProb_le {n : ℕ} {E_A E_B J_A J_B : Type*}
    [Fintype E_A] [Fintype E_B] [Fintype J_A] [Fintype J_B]
    [DecidableEq E_A] [DecidableEq E_B]
    (S : ParallelQCG2Strategy n E_A E_B J_A J_B) :
    parallelQCG2WinProb S ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  classical
  have hEA_ne : Nonempty E_A := by
    by_contra h
    have : IsEmpty E_A := not_nonempty_iff.mp h
    have htr : S.rho.trace = 0 := by simp [Matrix.trace]
    rw [S.isDensityMatrix_rho.trace_eq_one] at htr
    exact one_ne_zero htr
  have hEB_ne : Nonempty E_B := by
    by_contra h
    have : IsEmpty E_B := not_nonempty_iff.mp h
    have htr : S.rho.trace = 0 := by simp [Matrix.trace]
    rw [S.isDensityMatrix_rho.trace_eq_one] at htr
    exact one_ne_zero htr
  obtain ⟨eA₀⟩ := hEA_ne
  obtain ⟨eB₀⟩ := hEB_ne
  have hJA_ne : Nonempty J_A := by
    by_contra h
    have : IsEmpty J_A := not_nonempty_iff.mp h
    have hcomp := (S.aliceChannel (fun _ => false)).sum_conjTranspose_mul
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcomp
    have h00 := congrFun (congrFun hcomp (fun _ => false, eA₀)) (fun _ => false, eA₀)
    simp at h00
  have hJB_ne : Nonempty J_B := by
    by_contra h
    have : IsEmpty J_B := not_nonempty_iff.mp h
    have hcomp := (S.bobChannel (fun _ => false)).sum_conjTranspose_mul
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcomp
    have h00 := congrFun (congrFun hcomp (fun _ => false, eB₀)) (fun _ => false, eB₀)
    simp at h00
  obtain ⟨jA₀⟩ := hJA_ne
  obtain ⟨jB₀⟩ := hJB_ne
  -- Stinespring unitary dilation for Alice and Bob for every x
  let U : (Fin n → Bool) → Matrix ((Fin n → Bool) × (E_A × J_A))
      ((Fin n → Bool) × (E_A × J_A)) ℂ :=
    fun x => Classical.choose ((S.aliceChannel x).exists_unitary_dilation eA₀ jA₀)
  have hU_spec : ∀ x, U x ∈ unitaryGroup _ ℂ ∧ ∀ a' e' j' a e,
      U x (a', e', j') (a, e, jA₀) =
        if e' = eA₀ then (S.aliceChannel x).kraus j' a' (a, e) else 0 :=
    fun x => Classical.choose_spec ((S.aliceChannel x).exists_unitary_dilation eA₀ jA₀)
  let V : (Fin n → Bool) → Matrix ((Fin n → Bool) × (E_B × J_B))
      ((Fin n → Bool) × (E_B × J_B)) ℂ :=
    fun x => Classical.choose ((S.bobChannel x).exists_unitary_dilation eB₀ jB₀)
  have hV_spec : ∀ x, V x ∈ unitaryGroup _ ℂ ∧ ∀ b' f' k' b f,
      V x (b', f', k') (b, f, jB₀) =
        if f' = eB₀ then (S.bobChannel x).kraus k' b' (b, f) else 0 :=
    fun x => Classical.choose_spec ((S.bobChannel x).exists_unitary_dilation eB₀ jB₀)
  let rhoDil : Matrix ((Fin n → Bool) × ((Fin n → Bool) × (E_A × J_A)) ×
      ((Fin n → Bool) × (E_B × J_B)))
      ((Fin n → Bool) × ((Fin n → Bool) × (E_A × J_A)) × ((Fin n → Bool) × (E_B × J_B))) ℂ :=
    Matrix.of fun p q =>
      if p.2.1.2.2 = jA₀ ∧ p.2.2.2.2 = jB₀ ∧ q.2.1.2.2 = jA₀ ∧ q.2.2.2.2 = jB₀ then
        S.rho (p.1, (p.2.1.1, p.2.1.2.1), (p.2.2.1, p.2.2.2.1))
          (q.1, (q.2.1.1, q.2.1.2.1), (q.2.2.1, q.2.2.2.1))
      else 0
  have hrhoDil : IsDensityMatrix rhoDil := by
    let eDil : ((Fin n → Bool) × ((Fin n → Bool) × (E_A × J_A)) ×
        ((Fin n → Bool) × (E_B × J_B))) ≃
        (((Fin n → Bool) × ((Fin n → Bool) × E_A) × ((Fin n → Bool) × E_B)) × (J_A × J_B)) :=
      { toFun := fun p => ((p.1, (p.2.1.1, p.2.1.2.1), (p.2.2.1, p.2.2.2.1)),
          (p.2.1.2.2, p.2.2.2.2))
        invFun := fun q => (q.1.1, (q.1.2.1.1, q.1.2.1.2, q.2.1), (q.1.2.2.1, q.1.2.2.2, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hre : rhoDil = Matrix.reindex eDil.symm eDil.symm
        (S.rho ⊗ₖ pureState (ket (jA₀, jB₀))) := by
      ext p q
      simp only [rhoDil, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eDil, Equiv.coe_fn_mk, kroneckerMap_apply, pureState_apply, ket_apply,
        Prod.mk.injEq]
      by_cases h1 : p.2.1.2.2 = jA₀ ∧ p.2.2.2.2 = jB₀ <;>
        by_cases h2 : q.2.1.2.2 = jA₀ ∧ q.2.2.2.2 = jB₀ <;>
        simp [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact (S.isDensityMatrix_rho.posSemidef.kronecker (posSemidef_pureState _)).submatrix _
    · rw [hre]
      have htr : (Matrix.reindex eDil.symm eDil.symm
          (S.rho ⊗ₖ pureState (ket (jA₀, jB₀)))).trace =
          (S.rho ⊗ₖ pureState (ket (jA₀, jB₀))).trace :=
        Fintype.sum_equiv eDil (fun x => (S.rho ⊗ₖ pureState (ket (jA₀, jB₀))) (eDil x) (eDil x))
          (fun y => (S.rho ⊗ₖ pureState (ket (jA₀, jB₀))) y y) fun _ => rfl
      rw [htr, Matrix.trace_kronecker, S.isDensityMatrix_rho.trace_eq_one,
        (isDensityMatrix_pureState (norm_ket (jA₀, jB₀))).trace_eq_one, mul_one]
  have htrace_eq : ∀ x : Fin n → Bool,
      ((localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
          localUnitary (U x) (V x) * rhoDil).trace =
        (parallelBellProj n x *
          (applyParallelChannels (S.aliceChannel x) (S.bobChannel x)).apply S.rho).trace := by
    intro x
    have hcyc : ((localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
        localUnitary (U x) (V x) * rhoDil).trace =
        (liftAux (parallelBellProj n x) *
          (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)).trace := by
      calc
        ((localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
            localUnitary (U x) (V x) * rhoDil).trace
            = ((localUnitary (U x) (V x))ᴴ *
                (liftAux (parallelBellProj n x) * localUnitary (U x) (V x) * rhoDil)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (liftAux (parallelBellProj n x) * localUnitary (U x) (V x) * rhoDil *
              (localUnitary (U x) (V x))ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    -- Compute the reduced matrix entry after tracing out (E_A × J_A) and (E_B × J_B)
    have hred : ∀ (r₁ a₁ b₁ r₂ a₂ b₂ : Fin n → Bool),
        (∑ e : E_A × J_A, ∑ f : E_B × J_B,
          (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)
            (r₂, (a₂, e), (b₂, f)) (r₁, (a₁, e), (b₁, f))) =
        ((applyParallelChannels (S.aliceChannel x) (S.bobChannel x)).apply S.rho)
          (r₂, a₂, b₂) (r₁, a₁, b₁) := by
      intro r₁ a₁ b₁ r₂ a₂ b₂
      have hentry : ∀ (e : E_A × J_A) (f : E_B × J_B),
          (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)
            (r₂, (a₂, e), (b₂, f)) (r₁, (a₁, e), (b₁, f)) =
          if e.1 = eA₀ ∧ f.1 = eB₀ then
            ∑ q₁ : (Fin n → Bool) × E_A, ∑ p₁ : (Fin n → Bool) × E_B,
            ∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
              ((S.aliceChannel x).kraus e.2 a₂ q₂ * (S.bobChannel x).kraus f.2 b₂ p₂) *
                S.rho (r₂, q₂, p₂) (r₁, q₁, p₁) *
                star ((S.aliceChannel x).kraus e.2 a₁ q₁ * (S.bobChannel x).kraus f.2 b₁ p₁)
          else 0 := by
        intro ⟨e', j'⟩ ⟨f', k'⟩
        simp only [Matrix.mul_apply, localUnitary, conjTranspose_kronecker, conjTranspose_one,
          kroneckerMap_apply, Matrix.one_apply, rhoDil, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Fintype.sum_prod_type]
          have hcollapse1 : ∀ (x₁ : (Fin n → Bool) × (E_A × J_A))
              (y₁ : (Fin n → Bool) × (E_B × J_B)),
              (∑ z : (Fin n → Bool) × ((Fin n → Bool) × (E_A × J_A)) ×
                  ((Fin n → Bool) × (E_B × J_B)),
                (if r₂ = z.1 then (1 : ℂ) else 0) * (U x (a₂, e', j') z.2.1 *
                  V x (b₂, f', k') z.2.2) *
                (if z.2.1.2.2 = jA₀ ∧ z.2.2.2.2 = jB₀ ∧ x₁.2.2 = jA₀ ∧ y₁.2.2 = jB₀ then
                  S.rho (z.1, (z.2.1.1, z.2.1.2.1), (z.2.2.1, z.2.2.2.1))
                    (r₁, (x₁.1, x₁.2.1), (y₁.1, y₁.2.1))
                else 0)) * ((1 : ℂ) * ((U x)ᴴ x₁ (a₁, e', j') * (V x)ᴴ y₁ (b₁, f', k'))) =
              if x₁.2.2 = jA₀ ∧ y₁.2.2 = jB₀ then
                (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                  (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                    S.rho (r₂, q₂, p₂) (r₁, (x₁.1, x₁.2.1), (y₁.1, y₁.2.1))) *
                  (star (U x (a₁, e', j') (x₁.1, x₁.2.1, jA₀)) *
                    star (V x (b₁, f', k') (y₁.1, y₁.2.1, jB₀)))
              else 0 := by
            intro x₁ y₁
            by_cases hxy : x₁.2.2 = jA₀ ∧ y₁.2.2 = jB₀
            · rcases hxy with ⟨hxj, hyk⟩
              simp only [hxj, hyk, and_self, and_true, ↓reduceIte, one_mul]
              congr 1
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
                · rw [Fintype.sum_prod_type]
                  let e1 : ((Fin n → Bool) × (E_A × J_A)) ≃ (((Fin n → Bool) × E_A) × J_A) :=
                    (Equiv.prodAssoc _ _ _).symm
                  let e2 : ((Fin n → Bool) × (E_B × J_B)) ≃ (((Fin n → Bool) × E_B) × J_B) :=
                    (Equiv.prodAssoc _ _ _).symm
                  rw [Fintype.sum_equiv e1 _ (fun qa => ∑ yb : (Fin n → Bool) × (E_B × J_B),
                    (1 : ℂ) * (U x (a₂, e', j') (qa.1.1, qa.1.2, qa.2) *
                      V x (b₂, f', k') yb) *
                    (if qa.2 = jA₀ ∧ yb.2.2 = jB₀ then
                      S.rho (r₂, qa.1, (yb.1, yb.2.1)) (r₁, (x₁.1, x₁.2.1), (y₁.1, y₁.2.1))
                    else 0)) (fun _ => by simp [e1])]
                  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single jA₀]
                  · refine Finset.sum_congr rfl fun q₂ _ => ?_
                    rw [Fintype.sum_equiv e2 _ (fun pb =>
                      (1 : ℂ) * (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) *
                        V x (b₂, f', k') (pb.1.1, pb.1.2, pb.2)) *
                      (if pb.2 = jB₀ then
                        S.rho (r₂, q₂, pb.1) (r₁, (x₁.1, x₁.2.1), (y₁.1, y₁.2.1))
                      else 0)) (fun _ => by simp [e2])]
                    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single jB₀]
                    · simp
                    · intro jb _ hjb; exact Finset.sum_eq_zero fun _ _ => by simp [hjb]
                    · simp
                  · intro ja _ hja
                    exact Finset.sum_eq_zero fun _ _ =>
                      Finset.sum_eq_zero fun _ _ => by simp [hja]
                  · simp
                · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
                · simp
              · simp only [conjTranspose_apply]
                have hx1 : x₁ = (x₁.1, x₁.2.1, jA₀) := by
                  rcases x₁ with ⟨a, e, j⟩; dsimp at hxj; subst hxj; rfl
                have hy1 : y₁ = (y₁.1, y₁.2.1, jB₀) := by
                  rcases y₁ with ⟨b, f, k⟩; dsimp at hyk; subst hyk; rfl
                conv_lhs => rw [hx1, hy1]
            · simp only [hxy, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
          simp only [↓reduceIte]
          simp_rw [hcollapse1]
          let e1 : ((Fin n → Bool) × (E_A × J_A)) ≃ (((Fin n → Bool) × E_A) × J_A) :=
            (Equiv.prodAssoc _ _ _).symm
          let e2 : ((Fin n → Bool) × (E_B × J_B)) ≃ (((Fin n → Bool) × E_B) × J_B) :=
            (Equiv.prodAssoc _ _ _).symm
          rw [Fintype.sum_equiv e1 _ (fun qa => ∑ y₁ : (Fin n → Bool) × (E_B × J_B),
            if qa.2 = jA₀ ∧ y₁.2.2 = jB₀ then
              (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                  S.rho (r₂, q₂, p₂) (r₁, qa.1, (y₁.1, y₁.2.1))) *
                (star (U x (a₁, e', j') (qa.1.1, qa.1.2, jA₀)) *
                  star (V x (b₁, f', k') (y₁.1, y₁.2.1, jB₀)))
            else 0) (fun _ => by simp [e1])]
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single jA₀]
          · have hstep2 : ∀ q₁ : (Fin n → Bool) × E_A,
                (∑ y₁ : (Fin n → Bool) × (E_B × J_B),
                  if jA₀ = jA₀ ∧ y₁.2.2 = jB₀ then
                    (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                      (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                        S.rho (r₂, q₂, p₂) (r₁, q₁, (y₁.1, y₁.2.1))) *
                      (star (U x (a₁, e', j') (q₁.1, q₁.2, jA₀)) *
                        star (V x (b₁, f', k') (y₁.1, y₁.2.1, jB₀)))
                  else 0) =
                ∑ p₁ : (Fin n → Bool) × E_B,
                  (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                    (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                      S.rho (r₂, q₂, p₂) (r₁, q₁, p₁)) *
                    (star (U x (a₁, e', j') (q₁.1, q₁.2, jA₀)) *
                      star (V x (b₁, f', k') (p₁.1, p₁.2, jB₀))) := by
              intro q₁
              rw [Fintype.sum_equiv e2 _ (fun pb =>
                if jA₀ = jA₀ ∧ pb.2 = jB₀ then
                  (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                    (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                      S.rho (r₂, q₂, p₂) (r₁, q₁, pb.1)) *
                    (star (U x (a₁, e', j') (q₁.1, q₁.2, jA₀)) *
                      star (V x (b₁, f', k') (pb.1.1, pb.1.2, jB₀)))
                else 0) (fun _ => by simp [e2])]
              rw [Fintype.sum_prod_type_right, Finset.sum_eq_single jB₀]
              · simp
              · intro jb _ hjb; exact Finset.sum_eq_zero fun _ _ => by simp [hjb]
              · simp
            trans (∑ q₁ : (Fin n → Bool) × E_A, ∑ p₁ : (Fin n → Bool) × E_B,
                (∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                  (U x (a₂, e', j') (q₂.1, q₂.2, jA₀) * V x (b₂, f', k') (p₂.1, p₂.2, jB₀)) *
                    S.rho (r₂, q₂, p₂) (r₁, q₁, p₁)) *
                  (star (U x (a₁, e', j') (q₁.1, q₁.2, jA₀)) *
                    star (V x (b₁, f', k') (p₁.1, p₁.2, jB₀))))
            · exact Finset.sum_congr rfl fun q₁ _ => hstep2 q₁
            by_cases hef : e' = eA₀ ∧ f' = eB₀
            · rcases hef with ⟨he', hf'⟩
              simp only [he', hf', and_self, ↓reduceIte]
              refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p₂ _ => ?_
              simp only [(hU_spec x).2, (hV_spec x).2, ↓reduceIte, star_mul']
            · simp only [hef, ↓reduceIte]
              refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun p₁ _ => ?_
              by_cases he' : e' = eA₀
              · have hf' : f' ≠ eB₀ := fun hf => hef ⟨he', hf⟩
                simp [(hV_spec x).2, hf']
              · simp [(hU_spec x).2, he']
          · intro ja _ hja
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hja]
          · simp
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · simp
      simp_rw [hentry]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single eA₀]
      · have hsplitB : ∀ j' : J_A,
            (∑ f : E_B × J_B,
              if eA₀ = eA₀ ∧ f.1 = eB₀ then
                ∑ q₁ : (Fin n → Bool) × E_A, ∑ p₁ : (Fin n → Bool) × E_B,
                ∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                  ((S.aliceChannel x).kraus j' a₂ q₂ * (S.bobChannel x).kraus f.2 b₂ p₂) *
                    S.rho (r₂, q₂, p₂) (r₁, q₁, p₁) *
                    star ((S.aliceChannel x).kraus j' a₁ q₁ * (S.bobChannel x).kraus f.2 b₁ p₁)
              else 0) =
            ∑ k' : J_B,
              ∑ q₁ : (Fin n → Bool) × E_A, ∑ p₁ : (Fin n → Bool) × E_B,
              ∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
                ((S.aliceChannel x).kraus j' a₂ q₂ * (S.bobChannel x).kraus k' b₂ p₂) *
                  S.rho (r₂, q₂, p₂) (r₁, q₁, p₁) *
                  star ((S.aliceChannel x).kraus j' a₁ q₁ * (S.bobChannel x).kraus k' b₁ p₁) := by
          intro j'
          rw [Fintype.sum_prod_type, Finset.sum_eq_single eB₀]
          · simp
          · intro f' _ hf'; exact Finset.sum_eq_zero fun _ _ => by simp [hf']
          · simp
        trans (∑ j' : J_A, ∑ k' : J_B,
            ∑ q₁ : (Fin n → Bool) × E_A, ∑ p₁ : (Fin n → Bool) × E_B,
            ∑ q₂ : (Fin n → Bool) × E_A, ∑ p₂ : (Fin n → Bool) × E_B,
              ((S.aliceChannel x).kraus j' a₂ q₂ * (S.bobChannel x).kraus k' b₂ p₂) *
                S.rho (r₂, q₂, p₂) (r₁, q₁, p₁) *
                star ((S.aliceChannel x).kraus j' a₁ q₁ * (S.bobChannel x).kraus k' b₁ p₁))
        · exact Finset.sum_congr rfl fun j' _ => hsplitB j'
        symm
        rw [KrausChannel.apply_eq]
        simp only [applyParallelChannels, KrausChannel.tensor_kraus, KrausChannel.id_kraus,
          Matrix.sum_apply, Matrix.mul_apply, conjTranspose_kronecker, conjTranspose_one,
          kroneckerMap_apply, Matrix.one_apply]
        conv_lhs =>
          rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
            Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
        conv_lhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r₁]
        · conv_lhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
          conv_lhs => rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r₂]
          · conv_lhs => rw [Fintype.sum_prod_type]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₂ _ => ?_
            simp only [↓reduceIte, one_mul, conjTranspose_apply, star_mul']
          · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
          · simp
        · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
        · simp
      · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [he']
      · simp
    -- Now pair `liftAux (parallelBellProj n x)` with the reduced matrix
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [Matrix.mul_apply (M := liftAux (E_A := E_A × J_A) (E_B := E_B × J_B)
        (parallelBellProj n x)),
      Matrix.mul_apply (M := parallelBellProj n x)]
    let eL := liftAuxEquiv n (E_A × J_A) (E_B × J_B)
    rw [Fintype.sum_equiv eL _ (fun q₁ =>
      ∑ q₂ : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) × ((E_A × J_A) × (E_B × J_B)),
        (if q₁.2 = q₂.2 then parallelBellProj n x q₁.1 q₂.1 else 0) *
          (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)
            (eL.symm q₂) (eL.symm q₁))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨r₁, a₁, b₁⟩ _ => ?_
      have hcoll : ∀ ef : (E_A × J_A) × (E_B × J_B),
          (∑ q₂ : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) × ((E_A × J_A) × (E_B × J_B)),
            (if ef = q₂.2 then parallelBellProj n x (r₁, a₁, b₁) q₂.1 else 0) *
              (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)
                (eL.symm q₂) (eL.symm ((r₁, a₁, b₁), ef))) =
          ∑ p₂ : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool),
            parallelBellProj n x (r₁, a₁, b₁) p₂ *
              (localUnitary (U x) (V x) * rhoDil * (localUnitary (U x) (V x))ᴴ)
                (p₂.1, (p₂.2.1, ef.1), (p₂.2.2, ef.2)) (r₁, (a₁, ef.1), (b₁, ef.2)) := by
        intro ef
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single ef]
        · simp [eL, liftAuxEquiv]
        · intro ef' _ hef'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hef']
        · simp
      simp_rw [hcoll]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨r₂, a₂, b₂⟩ _ => ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type, hred r₁ a₁ b₁ r₂ a₂ b₂]
    · intro p₁
      refine Fintype.sum_equiv eL _ _ fun p₂ => ?_
      simp [eL, liftAuxEquiv, liftAux, Prod.ext_iff]
  rw [parallelQCG2WinProb]
  simp_rw [← htrace_eq]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have hle1 : ((∑ x : Fin n → Bool,
      (localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
        localUnitary (U x) (V x)) * rhoDil).trace.re ≤
      ‖∑ x : Fin n → Bool,
        (localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
          localUnitary (U x) (V x)‖ :=
    re_trace_mul_le_l2_opNorm _ hrhoDil
  calc
    (1 / (2 : ℝ) ^ n) *
        ((∑ x : Fin n → Bool,
          (localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
            localUnitary (U x) (V x)) * rhoDil).trace.re
        ≤ (1 / (2 : ℝ) ^ n) *
          ‖∑ x : Fin n → Bool,
            (localUnitary (U x) (V x))ᴴ * liftAux (parallelBellProj n x) *
              localUnitary (U x) (V x)‖ :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
          have : Nonempty (E_A × J_A) := ⟨(eA₀, jA₀)⟩
          have : Nonempty (E_B × J_B) := ⟨(eB₀, jB₀)⟩
          exact parallelQCG2_unitary_norm_le U V (fun x => (hU_spec x).1) (fun x => (hV_spec x).1)

/-! ### Lower bound `(3 / 4) ^ n` via `n`-fold tensor product of the optimal `QCG_2` state -/

/-- Optimal single-copy 3-qubit cloning state `|φ₂⟩ = (1/√6)(2|000⟩ + |110⟩ + |101⟩)` on
`(R, A, B) : Bool × Bool × Bool` (`main.tex:282, 368`). -/
noncomputable def optimalQCG2TripleState : EuclideanSpace ℂ (Bool × Bool × Bool) :=
  WithLp.toLp 2 fun q =>
    match q with
    | (false, false, false) => ((2 / Real.sqrt 6 : ℝ) : ℂ)
    | (true, true, false) => ((1 / Real.sqrt 6 : ℝ) : ℂ)
    | (true, false, true) => ((1 / Real.sqrt 6 : ℝ) : ℂ)
    | _ => 0

theorem norm_optimalQCG2TripleState : ‖optimalQCG2TripleState‖ = 1 := by
  have hsq : ‖optimalQCG2TripleState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, optimalQCG2TripleState, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  nlinarith [norm_nonneg optimalQCG2TripleState]

theorem trace_coordBellProj_optimalQCG2TripleState (b : Bool) :
    (coordBellProj b * pureState optimalQCG2TripleState).trace = ((3 / 4 : ℝ) : ℂ) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, coordBellProj, Matrix.of_apply, pureState_bell_entry]
  simp only [pureState_apply, optimalQCG2TripleState, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, and_self, and_false, false_and, star_zero, mul_zero, zero_mul, add_zero,
    zero_add, Complex.star_def, Complex.conj_ofReal]
  cases b <;>
    simp only [↓reduceIte, Bool.true_eq_false, zero_mul, add_zero, zero_add] <;>
    norm_cast <;> field_simp <;> linarith [hsq6]

/-- The `n`-fold tensor product of `optimalQCG2TripleState` on
`(Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)`. -/
noncomputable def parallelProductState (n : ℕ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 fun p => ∏ i : Fin n, optimalQCG2TripleState.ofLp (p.1 i, p.2.1 i, p.2.2 i)

theorem norm_parallelProductState (n : ℕ) : ‖parallelProductState n‖ = 1 := by
  have hsq : ‖parallelProductState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_equiv (tripleBitEquiv n) _
      (fun f => ∏ i : Fin n, ‖optimalQCG2TripleState.ofLp (f i)‖ ^ 2)
      (fun p => by simp [parallelProductState, norm_prod, Finset.prod_pow, tripleBitEquiv])]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (q : Bool × Bool × Bool) =>
      ‖optimalQCG2TripleState.ofLp q‖ ^ 2)]
    refine Finset.prod_eq_one fun _ _ => ?_
    have h1 := norm_optimalQCG2TripleState
    have h2 : ‖optimalQCG2TripleState‖ ^ 2 = 1 := by rw [h1, one_pow]
    simpa [EuclideanSpace.norm_sq_eq] using h2
  nlinarith [norm_nonneg (parallelProductState n)]

/-- The `n`-fold independent product strategy for `QCG_2^{\times n}` with trivial `Fin 1`
ancillas and identity local channels. -/
noncomputable def parallelProductStrategy (n : ℕ) :
    ParallelQCG2Strategy n (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  rho :=
    let e : ((Fin n → Bool) × ((Fin n → Bool) × Fin 1) × ((Fin n → Bool) × Fin 1)) ≃
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
      { toFun := fun p => (p.1, p.2.1.1, p.2.2.1)
        invFun := fun q => (q.1, (q.2.1, 0), (q.2.2, 0))
        left_inv := fun ⟨r, ⟨a, eA⟩, ⟨b, eB⟩⟩ =>
          Prod.ext rfl (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
            (Prod.ext rfl (Subsingleton.elim _ _)))
        right_inv := fun _ => rfl }
    Matrix.reindex e.symm e.symm (pureState (parallelProductState n))
  isDensityMatrix_rho := by
    let e : ((Fin n → Bool) × ((Fin n → Bool) × Fin 1) × ((Fin n → Bool) × Fin 1)) ≃
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
      { toFun := fun p => (p.1, p.2.1.1, p.2.2.1)
        invFun := fun q => (q.1, (q.2.1, 0), (q.2.2, 0))
        left_inv := fun ⟨r, ⟨a, eA⟩, ⟨b, eB⟩⟩ =>
          Prod.ext rfl (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
            (Prod.ext rfl (Subsingleton.elim _ _)))
        right_inv := fun _ => rfl }
    have hρ := isDensityMatrix_pureState (norm_parallelProductState n)
    refine ⟨hρ.posSemidef.submatrix _, ?_⟩
    have htr : (Matrix.reindex e.symm e.symm (pureState (parallelProductState n))).trace =
        (pureState (parallelProductState n)).trace :=
      Fintype.sum_equiv e (fun x => (pureState (parallelProductState n)) (e x) (e x))
        (fun y => (pureState (parallelProductState n)) y y) fun _ => rfl
    rw [htr, hρ.trace_eq_one]
  aliceChannel _ :=
    { kraus _ := Matrix.of fun a ae => if a = ae.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
          Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          and_true]
        rw [Finset.sum_eq_single a₁]
        · simp
        · intro a _ ha; simp [ha]
        · simp }
  bobChannel _ :=
    { kraus _ := Matrix.of fun b be => if b = be.1 then 1 else 0
      sum_conjTranspose_mul := by
        ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
          Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          and_true]
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b _ hb; simp [hb]
        · simp }

/-- The `n`-fold independent product strategy attains winning probability `(3 / 4) ^ n`
(`main.tex:311`). -/
theorem parallelQCG2_productStrategy_winProb (n : ℕ) :
    parallelQCG2WinProb (parallelProductStrategy n) = (3 / 4 : ℝ) ^ n := by
  have happly : ∀ x : Fin n → Bool,
      (applyParallelChannels ((parallelProductStrategy n).aliceChannel x)
        ((parallelProductStrategy n).bobChannel x)).apply (parallelProductStrategy n).rho =
      pureState (parallelProductState n) := by
    intro x
    rw [KrausChannel.apply_eq]
    ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
    simp only [applyParallelChannels, KrausChannel.tensor_kraus, KrausChannel.id_kraus,
      parallelProductStrategy, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_kronecker,
      conjTranspose_one, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single ((), (0 : Fin 1), (0 : Fin 1))]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a₂, (0 : Fin 1))]
        · rw [Finset.sum_eq_single (b₂, (0 : Fin 1))]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a₁, (0 : Fin 1))]
              · rw [Finset.sum_eq_single (b₁, (0 : Fin 1))]
                · simp
                · intro be _ hbe
                  have hne : b₁ ≠ be.1 := fun h =>
                    hbe (Prod.ext h.symm (Subsingleton.elim _ _))
                  simp [hne]
                · simp
              · intro ae _ hae
                have hne : a₁ ≠ ae.1 := fun h =>
                  hae (Prod.ext h.symm (Subsingleton.elim _ _))
                exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · simp
            · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
            · simp
          · intro be _ hbe
            have hne : b₂ ≠ be.1 := fun h => hbe (Prod.ext h.symm (Subsingleton.elim _ _))
            simp [hne]
          · simp
        · intro ae _ hae
          have hne : a₂ ≠ ae.1 := fun h => hae (Prod.ext h.symm (Subsingleton.elim _ _))
          exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ => by simp [hr']
      · simp
    · intro p _ hp; exfalso
      rcases p with ⟨⟨⟩, a, b⟩
      exact hp (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
    · simp
  have hterm : ∀ x : Fin n → Bool,
      (parallelBellProj n x * pureState (parallelProductState n)).trace =
        ((3 / 4 : ℝ) : ℂ) ^ n := by
    intro x
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parallelBellProj,
      subsetBellProj, Matrix.of_apply, Finset.mem_univ, ↓reduceIte, pureState_apply,
      parallelProductState, star_prod]
    rw [Fintype.sum_equiv (tripleBitEquiv n) _ (fun f₁ => ∑ f₂ : Fin n → Bool × Bool × Bool,
      ∏ i : Fin n, coordBellProj (x i) (f₁ i) (f₂ i) *
        (optimalQCG2TripleState.ofLp (f₂ i) * star (optimalQCG2TripleState.ofLp (f₁ i))))]
    · have h1 : ∀ f₁ : Fin n → Bool × Bool × Bool,
          (∑ f₂ : Fin n → Bool × Bool × Bool,
            ∏ i : Fin n, coordBellProj (x i) (f₁ i) (f₂ i) *
              (optimalQCG2TripleState.ofLp (f₂ i) * star (optimalQCG2TripleState.ofLp (f₁ i)))) =
          ∏ i : Fin n, ∑ q₂ : Bool × Bool × Bool,
            coordBellProj (x i) (f₁ i) q₂ *
              (optimalQCG2TripleState.ofLp q₂ * star (optimalQCG2TripleState.ofLp (f₁ i))) :=
        fun f₁ => (Fintype.prod_sum (fun i (q₂ : Bool × Bool × Bool) =>
          coordBellProj (x i) (f₁ i) q₂ *
            (optimalQCG2TripleState.ofLp q₂ * star (optimalQCG2TripleState.ofLp (f₁ i))))).symm
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i (q₁ : Bool × Bool × Bool) =>
        ∑ q₂ : Bool × Bool × Bool, coordBellProj (x i) q₁ q₂ *
          (optimalQCG2TripleState.ofLp q₂ * star (optimalQCG2TripleState.ofLp q₁)))]
      have hcoord : ∀ i : Fin n,
          (∑ q₁ : Bool × Bool × Bool, ∑ q₂ : Bool × Bool × Bool,
            coordBellProj (x i) q₁ q₂ *
              (optimalQCG2TripleState.ofLp q₂ * star (optimalQCG2TripleState.ofLp q₁))) =
          ((3 / 4 : ℝ) : ℂ) := fun i => by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply] using
          trace_coordBellProj_optimalQCG2TripleState (x i)
      simp_rw [hcoord]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro p₁
      refine Fintype.sum_equiv (tripleBitEquiv n) _ _ fun p₂ => ?_
      simp [tripleBitEquiv, Finset.prod_mul_distrib]
  rw [parallelQCG2WinProb]
  simp_rw [happly, hterm]
  have hre : (((3 / 4 : ℝ) : ℂ) ^ n).re = (3 / 4 : ℝ) ^ n := by norm_cast
  simp_rw [hre]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Theorem 4 (`\label{thm:optimal2QCGparallel}`, `eq:parallel_rep_2_parties`,
`main.tex:309-313`)**:
for every `n : ℕ`, the optimal winning probability of `n` parallel repetitions of `QCG_2`
satisfies `(3 / 4) ^ n ≤ ω*(QCG_2^{\times n}) ≤ (1 / 2 + 1 / (2 * √2)) ^ n`. -/
theorem parallelQCG2_optimalWinProb_bounds (n : ℕ) :
    (3 / 4 : ℝ) ^ n ≤ parallelQCG2OptimalWinProb n ∧
      parallelQCG2OptimalWinProb n ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  have hbdd : BddAbove { p : ℝ | ∃ (dEA dEB dJA dJB : ℕ)
      (S : ParallelQCG2Strategy n (Fin dEA) (Fin dEB) (Fin dJA) (Fin dJB)),
      parallelQCG2WinProb S = p } := by
    refine ⟨(1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n, ?_⟩
    rintro p ⟨dEA, dEB, dJA, dJB, S, rfl⟩
    exact parallelQCG2_winProb_le S
  have hmem : (3 / 4 : ℝ) ^ n ∈ { p : ℝ | ∃ (dEA dEB dJA dJB : ℕ)
      (S : ParallelQCG2Strategy n (Fin dEA) (Fin dEB) (Fin dJA) (Fin dJB)),
      parallelQCG2WinProb S = p } :=
    ⟨1, 1, 1, 1, parallelProductStrategy n, parallelQCG2_productStrategy_winProb n⟩
  refine ⟨le_csSup hbdd hmem, ?_⟩
  refine csSup_le ⟨_, hmem⟩ ?_
  rintro p ⟨dEA, dEB, dJA, dJB, S, rfl⟩
  exact parallelQCG2_winProb_le S

end Papers.arxiv_2410_22157
