module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.SingleQubit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Dense Fixed-Encoding Universality (`th.multidimension`)

This module formalizes **Theorem 2** (`th.multidimension`, `main.tex:364-370` & `905-948`) of
`arXiv:2411.19152` together with shared `SU(d)` permutation-conjugation and multi-qubit circuit
realizability infrastructure reused in `CondensedMultiQubit`:

- Signed permutation matrices `signedPermSU σ ∈ SU(n)` and diagonal conjugation.
- `IsMQRealizable V L P`: closure of `L`-query `multiQubitCircuit` families under composition,
  products, and padding.
- `O(log m)` qubit scaling bounds (`qubitCount_two_mul_eq`, `qubitCount_succ_le_qubitCount_two_mul`,
  `qubitCount_two_mul_le_log`).
- **Theorem 2** (`th.multidimension`): exact factor-1 embedding of single-qubit
  `multiFixedCircuit (π / 2)` into `denseMultiQubitSet` (`denseMultiQubit_embeds_multiFixed`),
  monotonicity `denseMultiQubitFamily_mono`, and uniform universality on `Cube m = [0, 1]^m` both
  in `SU(2m)` (`universal_multidimension`) and on `qubitCount (2 * m) = ⌈log₂(2m)⌉` qubits
  (`universal_multidimension_qubits`).
-/

public section

namespace Papers.arxiv_2411_19152

open Complex
open scoped Matrix ComplexConjugate

/-! ### Signed Permutation Matrices in `SU(n)` and Multi-Qubit Realizability -/

/-- Row-`0`-signed permutation matrix in `SU(n)` associated to `σ : Equiv.Perm (Fin n)`. -/
noncomputable def signedPermSU {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n ↦ if i = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) *
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ

/-- The conjugate transpose of an element of `SU(n)` lies in `SU(n)`. -/
theorem specialUnitaryGroup_conjTranspose_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    Aᴴ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hA ⊢
  exact ⟨by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hA.1,
    by simp [Matrix.det_conjTranspose, hA.2]⟩

/-- Every `signedPermSU σ` lies in `SU(n)`. -/
theorem signedPermSU_mem_specialUnitaryGroup {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    signedPermSU σ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i : Fin n ↦ if i = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1)
  let P : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hD_u : D ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def]
      split_ifs
      · simp only [map_intCast, hsign_sq]
      · simp
    · simp [hij]
  have hP_u : P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, ← Equiv.sum_comp σ.symm]
    have hterm : ∀ k : Fin n,
        P i (σ.symm k) * Pᴴ (σ.symm k) j =
          (if i = k then (1 : ℂ) else 0) * (if j = k then (1 : ℂ) else 0) := fun k ↦ by
      simp only [P, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        Equiv.apply_symm_apply, Matrix.one_apply, Complex.star_def]
      split_ifs <;> simp
    refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
    simp [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have hD_det : D.det = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_det : P.det = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simpa [P] using Matrix.det_permute' σ (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨mul_mem hD_u hP_u, ?_⟩
  change (D * P).det = 1
  rw [Matrix.det_mul, hD_det, hP_det, hsign_sq]

/-- Conjugating any diagonal matrix by `signedPermSU σ` permutes its diagonal entries by `σ⁻¹`
with exact cancellation of the row-`0` sign factor. -/
theorem signedPermSU_conj_diagonal {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (f : Fin n → ℂ) :
    signedPermSU σ * Matrix.diagonal f * (signedPermSU σ)ᴴ =
      Matrix.diagonal (fun i ↦ f (σ.symm i)) := by
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i : Fin n ↦ if i = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1)
  let P : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hP_conj : P * Matrix.diagonal f * Pᴴ = Matrix.diagonal (fun i ↦ f (σ.symm i)) := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ.symm]
    have hterm : ∀ k : Fin n,
        (P * Matrix.diagonal f) i (σ.symm k) * Pᴴ (σ.symm k) j =
          if i = k then (if j = k then f (σ.symm k) else 0) else 0 := fun k ↦ by
      rw [Matrix.mul_diagonal]
      simp only [P, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        Equiv.apply_symm_apply, Matrix.one_apply, Complex.star_def]
      split_ifs <;> simp
    refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hD_conj : ∀ g : Fin n → ℂ, D * Matrix.diagonal g * Dᴴ = Matrix.diagonal g := fun g ↦ by
    ext i j
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def]
      split_ifs
      · simp only [map_intCast]
        calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * g i * ((Equiv.Perm.sign σ : ℤ) : ℂ)
            = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) * g i := by ring
          _ = g i := by rw [hsign_sq, one_mul]
      · simp
    · simp [hij]
  calc signedPermSU σ * Matrix.diagonal f * (signedPermSU σ)ᴴ
      = (D * P) * Matrix.diagonal f * (Pᴴ * Dᴴ) := by
        simp only [signedPermSU, Matrix.conjTranspose_mul]; rfl
    _ = D * (P * Matrix.diagonal f * Pᴴ) * Dᴴ := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ f (σ.symm i)) := by rw [hP_conj, hD_conj]

/-- A matrix family `P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ` is `L`-query realizable with
encoding gate `V` if `P x = (∏_{j=1}^L R_j V(x)) R_0` for fixed `R_j, R_0 ∈ SU(d)`. -/
def IsMQRealizable {m d : ℕ}
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ) (L : ℕ)
    (P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin d) ℂ),
    ∀ x : Fin m → ℝ,
      P x = matProd L (fun j ↦ (R j : Matrix (Fin d) (Fin d) ℂ) * V x) *
        (R₀ : Matrix (Fin d) (Fin d) ℂ)

/-- Characterization of `IsMQRealizable`. -/
theorem isMQRealizable_iff {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} {L : ℕ}
    {P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} :
    IsMQRealizable V L P ↔
      ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin d) ℂ)
        (R₀ : Matrix.specialUnitaryGroup (Fin d) ℂ),
        ∀ x : Fin m → ℝ,
          P x = matProd L (fun j ↦ (R j : Matrix (Fin d) (Fin d) ℂ) * V x) *
            (R₀ : Matrix (Fin d) (Fin d) ℂ) := by rfl

/-- Any constant `U ∈ SU(d)` is `0`-query realizable. -/
theorem isMQRealizable_const {m d : ℕ}
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) :
    IsMQRealizable V 0 (fun _ ↦ U) :=
  ⟨Fin.elim0, ⟨U, hU⟩, fun _ ↦ by rw [matProd_zero, Matrix.one_mul]⟩

/-- Any `A * V(x) * B` with `A, B ∈ SU(d)` is `1`-query realizable. -/
theorem isMQRealizable_single {m d : ℕ}
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hB : B ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) :
    IsMQRealizable V 1 (fun x ↦ A * V x * B) :=
  ⟨fun _ ↦ ⟨A, hA⟩, ⟨B, hB⟩, fun _ ↦ by rw [matProd_succ, matProd_zero, Matrix.mul_one]⟩

/-- Left-multiplication by a constant `A ∈ SU(d)` preserves query count. -/
theorem isMQRealizable_mul_left {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} {L : ℕ}
    {P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hP : IsMQRealizable V L P) :
    IsMQRealizable V L (fun x ↦ A * P x) := by
  obtain ⟨R, R₀, hR⟩ := hP
  cases L with
  | zero =>
    refine ⟨Fin.elim0, ⟨A, hA⟩ * R₀, fun x ↦ ?_⟩
    have hx := hR x
    simp only [matProd_zero, Matrix.one_mul] at hx ⊢
    rw [hx]
    rfl
  | succ L' =>
    let R' : Fin (L' + 1) → Matrix.specialUnitaryGroup (Fin d) ℂ :=
      fun j ↦ if j = Fin.last L' then ⟨A, hA⟩ * R j else R j
    refine ⟨R', R₀, fun x ↦ ?_⟩
    dsimp only
    rw [hR x, matProd_succ, matProd_succ]
    have hlast : (R' (Fin.last L') : Matrix (Fin d) (Fin d) ℂ) =
        A * (R (Fin.last L') : Matrix (Fin d) (Fin d) ℂ) := by
      simp [R']
    have hinit : (fun i : Fin L' ↦ (R' i.castSucc : Matrix (Fin d) (Fin d) ℂ) * V x) =
        (fun i : Fin L' ↦ (R i.castSucc : Matrix (Fin d) (Fin d) ℂ) * V x) := by
      funext i
      have hne : i.castSucc ≠ Fin.last L' := Fin.castSucc_ne_last i
      simp [R', hne]
    rw [hlast, hinit]
    simp only [Matrix.mul_assoc]

/-- Right-multiplication by a constant `B ∈ SU(d)` preserves query count. -/
theorem isMQRealizable_mul_right {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} {L : ℕ}
    {P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin d) (Fin d) ℂ} (hB : B ∈ Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hP : IsMQRealizable V L P) :
    IsMQRealizable V L (fun x ↦ P x * B) := by
  obtain ⟨R, R₀, hR⟩ := hP
  refine ⟨R, R₀ * ⟨B, hB⟩, fun x ↦ ?_⟩
  dsimp only
  rw [hR x, Matrix.mul_assoc]
  rfl

/-- Multiplying an `L₂`-query realization by an `L₁`-query realization uses `L₁ + L₂` queries. -/
theorem isMQRealizable_mul {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ}
    {P₁ P₂ : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (hP₂ : IsMQRealizable V L₂ P₂) (hP₁ : IsMQRealizable V L₁ P₁) :
    IsMQRealizable V (L₁ + L₂) (fun x ↦ P₂ x * P₁ x) := by
  obtain ⟨R₂, R₀₂, hR₂⟩ := hP₂
  obtain ⟨R₁', R₀₁', hR₁'⟩ := isMQRealizable_mul_left R₀₂.2 hP₁
  let R : Fin (L₁ + L₂) → Matrix.specialUnitaryGroup (Fin d) ℂ :=
    fun j ↦ if h : j.1 < L₁ then R₁' ⟨j.1, h⟩ else R₂ ⟨j.1 - L₁, by omega⟩
  refine ⟨R, R₀₁', fun x ↦ ?_⟩
  dsimp only
  rw [matProd_add]
  have htop : (fun i : Fin L₂ ↦ (R (Fin.natAdd L₁ i) : Matrix (Fin d) (Fin d) ℂ) * V x) =
      (fun i : Fin L₂ ↦ (R₂ i : Matrix (Fin d) (Fin d) ℂ) * V x) := by
    funext i
    have hnot : ¬ (L₁ + i.1) < L₁ := by omega
    simp only [R, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hbot : (fun i : Fin L₁ ↦ (R (Fin.castAdd L₂ i) : Matrix (Fin d) (Fin d) ℂ) * V x) =
      (fun i : Fin L₁ ↦ (R₁' i : Matrix (Fin d) (Fin d) ℂ) * V x) := by
    funext i
    simp only [R, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
  have h1x : (R₀₂ : Matrix (Fin d) (Fin d) ℂ) * P₁ x =
      matProd L₁ (fun j ↦ (R₁' j : Matrix (Fin d) (Fin d) ℂ) * V x) *
        (R₀₁' : Matrix (Fin d) (Fin d) ℂ) := hR₁' x
  rw [htop, hbot, hR₂ x, Matrix.mul_assoc, h1x, Matrix.mul_assoc]

/-- Casting the query count along an equality `L₁ = L₂`. -/
theorem isMQRealizable_cast {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} {L₁ L₂ : ℕ} (h : L₁ = L₂)
    {P : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hP : IsMQRealizable V L₁ P) :
    IsMQRealizable V L₂ P := by
  subst h
  exact hP

/-- A `matProd` of `n` realizations of `k` queries each is `n * k`-query realizable. -/
theorem isMQRealizable_matProd {m d : ℕ}
    {V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ} (n k : ℕ)
    (P : Fin n → (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i : Fin n, IsMQRealizable V k (P i)) :
    IsMQRealizable V (n * k) (fun x ↦ matProd n (fun i ↦ P i x)) := by
  induction n with
  | zero =>
    have h0 : (fun x : Fin m → ℝ ↦ matProd 0 (fun i : Fin 0 ↦ P i x)) = fun _ ↦ 1 :=
      funext fun _ ↦ matProd_zero _
    rw [Nat.zero_mul, h0]
    exact isMQRealizable_const V (one_mem _)
  | succ n ih =>
    have hhead := hP (Fin.last n)
    have htail := ih (fun i ↦ P i.castSucc) (fun i ↦ hP i.castSucc)
    have hmul := isMQRealizable_cast (by ring : n * k + k = (n + 1) * k)
      (isMQRealizable_mul hhead htail)
    have heq : (fun x : Fin m → ℝ ↦ P (Fin.last n) x * matProd n (fun i ↦ P i.castSucc x)) =
        fun x ↦ matProd (n + 1) (fun i ↦ P i x) :=
      funext fun x ↦ (matProd_succ n (fun i ↦ P i x)).symm
    rwa [heq] at hmul

/-- Ordered product of diagonal matrices is diagonal with entrywise products. -/
theorem matProd_diagonal {n : ℕ} (L : ℕ) (f : Fin L → Fin n → ℂ) :
    matProd L (fun r ↦ Matrix.diagonal (f r)) =
      Matrix.diagonal (fun i ↦ ∏ r : Fin L, f r i) := by
  induction L with
  | zero =>
    rw [matProd_zero]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ L ih =>
    rw [matProd_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Fin.prod_univ_castSucc, mul_comm]

/-- `padWithIdentity` commutes with `multiQubitCircuit` when `d ≤ D`. -/
theorem padWithIdentity_multiQubitCircuit {m d D L : ℕ} (hdD : d ≤ D)
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (R : Fin L → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin d) ℂ) (lam x : Fin m → ℝ) :
    padWithIdentity (D := D) (multiQubitCircuit V L R R₀ lam x) =
      multiQubitCircuit (fun y ↦ padWithIdentity (D := D) (V y)) L
        (fun j ↦ ⟨padWithIdentity (D := D) (R j : Matrix (Fin d) (Fin d) ℂ),
          padWithIdentity_mem_specialUnitaryGroup hdD (R j).2⟩)
        ⟨padWithIdentity (D := D) (R₀ : Matrix (Fin d) (Fin d) ℂ),
          padWithIdentity_mem_specialUnitaryGroup hdD R₀.2⟩
        lam x := by
  have hprod : ∀ n (M : Fin n → Matrix (Fin d) (Fin d) ℂ),
      padWithIdentity (D := D) (matProd n M) =
        matProd n (fun i ↦ padWithIdentity (D := D) (M i)) := by
    intro n M
    induction n with
    | zero => rw [matProd_zero, matProd_zero, padWithIdentity_one]
    | succ n ih => simp only [matProd_succ, padWithIdentity_mul hdD, ih]
  rw [multiQubitCircuit_eq, multiQubitCircuit_eq, padWithIdentity_mul hdD,
    padWithIdentity_mul hdD, hprod]
  congr 2
  funext j
  exact padWithIdentity_mul hdD _ _

/-- Predicate asserting that `A : Matrix (Fin d) (Fin d) ℂ` is block-diagonal with top-left
`2 × 2` block `B`. -/
private def IsTopLeftBlock {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ (i j : Fin d) (hi : i.1 < 2) (hj : j.1 < 2), A i j = B ⟨i.1, hi⟩ ⟨j.1, hj⟩) ∧
  (∀ i j : Fin d, i.1 < 2 → ¬ j.1 < 2 → A i j = 0) ∧
  (∀ i j : Fin d, ¬ i.1 < 2 → j.1 < 2 → A i j = 0)

private lemma isTopLeftBlock_one {d : ℕ} :
    IsTopLeftBlock (1 : Matrix (Fin d) (Fin d) ℂ) 1 := by
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · simp [Matrix.one_apply, Fin.ext_iff]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hne]

private lemma isTopLeftBlock_padWithIdentity {d : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ) :
    IsTopLeftBlock (padWithIdentity (D := d) B) B := by
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · simp [padWithIdentity_apply, hi, hj]
  · simp [padWithIdentity_apply, hi, hj]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [padWithIdentity_apply, hi, hne]

private lemma isTopLeftBlock_diagonal {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℂ) :
    IsTopLeftBlock (Matrix.diagonal f)
      (Matrix.diagonal (fun b : Fin 2 ↦ f ⟨b.1, lt_of_lt_of_le b.isLt hd⟩)) := by
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp
    · have hne : (⟨i.1, hi⟩ : Fin 2) ≠ ⟨j.1, hj⟩ :=
        fun h ↦ hij (Fin.ext (congr_arg (Fin.val (n := 2)) h))
      simp [hij, hne]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hne]

private lemma isTopLeftBlock_mul {d : ℕ} (hd : 2 ≤ d)
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsTopLeftBlock A₁ B₁) (h₂ : IsTopLeftBlock A₂ B₂) :
    IsTopLeftBlock (A₁ * A₂) (B₁ * B₂) := by
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.filter (fun k : Fin d ↦ k.1 < 2) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro b _
        exact ⟨⟨b.1, lt_of_lt_of_le b.isLt hd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
      · intro k hk
        have hk2 : k.1 < 2 := (Finset.mem_filter.mp hk).2
        rw [h₁.1 i k hi hk2, h₂.1 k j hk2 hj]
    · intro k _ hk
      have hk2 : ¬ k.1 < 2 := by simpa using hk
      rw [h₁.2.1 i k hi hk2, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < 2
    · rw [h₂.2.1 k j hk hj, mul_zero]
    · rw [h₁.2.1 i k hi hk, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < 2
    · rw [h₁.2.2 i k hi hk, zero_mul]
    · rw [h₂.2.2 k j hk hj, mul_zero]

private lemma isTopLeftBlock_matProd {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i : Fin n, IsTopLeftBlock (A i) (B i)) :
    IsTopLeftBlock (matProd n A) (matProd n B) := by
  induction n with
  | zero =>
    rw [matProd_zero, matProd_zero]
    exact isTopLeftBlock_one
  | succ n ih =>
    simp only [matProd_succ]
    exact isTopLeftBlock_mul hd (h (Fin.last n))
      (ih (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) (fun i ↦ h i.castSucc))

private lemma isTopLeftBlock_apply_00 {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsTopLeftBlock A B) : A 0 0 = B 0 0 := by
  have h0 : (0 : Fin d).1 < 2 := by simp
  exact h.1 0 0 h0 h0

/-! ### Qubit Scaling Lemmas (`O(log m)` Qubits) -/

/-- For every `m ≥ 1`, `qubitCount (2 * m) = qubitCount m + 1`. -/
theorem qubitCount_two_mul_eq {m : ℕ} (hm : 1 ≤ m) :
    qubitCount (2 * m) = qubitCount m + 1 := by
  rw [qubitCount_eq, qubitCount_eq,
    Nat.clog_of_two_le (by norm_num : 2 ≤ 2) (by omega : 2 ≤ 2 * m)]
  have hdiv : (2 * m + 2 - 1) / 2 = m := by omega
  rw [hdiv]

/-- For every `m ≥ 1`, the condensed `(m + 1)`-dimensional encoding requires at most as many qubits
as the dense `2m`-dimensional encoding (`main.tex:1025`). -/
theorem qubitCount_succ_le_qubitCount_two_mul {m : ℕ} (hm : 1 ≤ m) :
    qubitCount (m + 1) ≤ qubitCount (2 * m) := by
  rw [qubitCount_eq, qubitCount_eq]
  exact Nat.clog_mono_right 2 (by omega)

/-- Explicit `O(log m)` qubit upper bound for `qubitCount (2 * m)` (`th.multidimension`,
`main.tex:365`). -/
theorem qubitCount_two_mul_le_log {m : ℕ} (hm : 1 ≤ m) :
    (qubitCount (2 * m) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 2 := by
  rw [qubitCount_two_mul_eq hm, qubitCount_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · have hm2 : 2 ≤ m := by omega
    have hq1 : 1 ≤ Nat.clog 2 m := by
      rw [Nat.clog_of_two_le (by norm_num) hm2]
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (Nat.sub_lt (by omega) one_pos)
    have hpow_le_r : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ (m : ℝ) := by exact_mod_cast hpow_lt.le
    have hlog_le : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      calc ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) := (Real.log_pow 2 _).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hpow_le_r
    have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_le
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    push_cast
    linarith

/-! ### Theorem 2: Multi-Qubit Dense Fixed-Encoding Universality (`th.multidimension`) -/

/-- Set of output functions of depth-`L` multi-qubit circuits with `denseEncodingGate m`
(`def.dru_fixed_large`, `main.tex:349-357`). -/
def denseMultiQubitSet (m : ℕ) [NeZero m] (L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ) (lam : Fin m → ℝ),
    h = fun x : Cube m ↦ circuitOutput (multiQubitCircuit (denseEncodingGate m) L R R₀ lam x.1)}

/-- Monotone sequence of multi-qubit dense-encoding output families at even depths `2 * L`
(`th.multidimension`, `main.tex:364-370`). -/
def denseMultiQubitFamily (m : ℕ) [NeZero m] (L : ℕ) : Set (Cube m → ℂ) :=
  denseMultiQubitSet m (2 * L)

/-- Characterization of membership in `denseMultiQubitSet`. -/
theorem mem_denseMultiQubitSet_iff {m : ℕ} [NeZero m] {L : ℕ} {h : Cube m → ℂ} :
    h ∈ denseMultiQubitSet m L ↔
      ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ)
        (R₀ : Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ) (lam : Fin m → ℝ),
        h = fun x : Cube m ↦
          circuitOutput (multiQubitCircuit (denseEncodingGate m) L R R₀ lam x.1) := by
  rfl

/-- Characterization of membership in `denseMultiQubitFamily`. -/
theorem mem_denseMultiQubitFamily_iff {m : ℕ} [NeZero m] {L : ℕ} {h : Cube m → ℂ} :
    h ∈ denseMultiQubitFamily m L ↔
      ∃ (R : Fin (2 * L) → Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ)
        (R₀ : Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ) (lam : Fin m → ℝ),
        h = fun x : Cube m ↦
          circuitOutput (multiQubitCircuit (denseEncodingGate m) (2 * L) R R₀ lam x.1) := by
  rfl

private lemma denseEncodingGate_zero (m : ℕ) :
    denseEncodingGate m 0 = 1 := by
  rw [denseEncodingGate_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.zero_apply]
    split_ifs <;> simp
  · simp [hij]

private lemma denseEncodingGate_cancel_two (m : ℕ) [NeZero m] :
    IsMQRealizable (denseEncodingGate m) 2 (fun _ ↦ 1) := by
  let flip : Equiv.Perm (Fin (2 * m)) :=
    { toFun := fun i ↦ ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
      invFun := fun i ↦ ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
      left_inv := fun i ↦ by ext; dsimp; split_ifs <;> omega
      right_inv := fun i ↦ by ext; dsimp; split_ifs <;> omega }
  have hS := signedPermSU_mem_specialUnitaryGroup flip
  have h1 := isMQRealizable_single (denseEncodingGate m) hS
    (specialUnitaryGroup_conjTranspose_mem hS)
  have h2 := isMQRealizable_single (denseEncodingGate m) (one_mem _) (one_mem _)
  have hmul := isMQRealizable_mul h1 h2
  have heq : (fun x : Fin m → ℝ ↦
      (signedPermSU flip * denseEncodingGate m x * (signedPermSU flip)ᴴ) *
        (1 * denseEncodingGate m x * 1)) = fun _ ↦ 1 := by
    funext x
    rw [Matrix.one_mul, Matrix.mul_one, denseEncodingGate_eq_diagonal,
      signedPermSU_conj_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hpar : i.1 % 2 = 0
      · have hval : (flip.symm i).1 = i.1 + 1 := by simp [flip, hpar]
        have hdiv : (flip.symm i).1 / 2 = i.1 / 2 := by rw [hval]; omega
        have hmod : (flip.symm i).1 % 2 ≠ 0 := by rw [hval]; omega
        simp only [hpar, hmod, ↓reduceIte, ← Complex.exp_add]
        have hfin : (⟨(flip.symm i).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) =
            ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext hdiv
        rw [hfin, neg_add_cancel, Complex.exp_zero]
      · have hval : (flip.symm i).1 = i.1 - 1 := by simp [flip, hpar]
        have hdiv : (flip.symm i).1 / 2 = i.1 / 2 := by rw [hval]; omega
        have hmod : (flip.symm i).1 % 2 = 0 := by rw [hval]; omega
        simp only [hpar, hmod, ↓reduceIte, ← Complex.exp_add]
        have hfin : (⟨(flip.symm i).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) =
            ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext hdiv
        rw [hfin, add_neg_cancel, Complex.exp_zero]
    · simp [hij]
  rwa [heq] at hmul

/-- Monotonicity of `denseMultiQubitFamily m`: every depth-`2L` circuit embeds into depth
`2(L + 1)` by prepending two paired layers whose encoding phases cancel identically. -/
theorem denseMultiQubitFamily_mono (m : ℕ) [NeZero m] (L : ℕ) :
    denseMultiQubitFamily m L ⊆ denseMultiQubitFamily m (L + 1) := by
  rintro h ⟨R, R₀, lam, rfl⟩
  have hreal : IsMQRealizable (denseEncodingGate m) (2 * L)
      (fun x ↦ multiQubitCircuit (denseEncodingGate m) (2 * L) R R₀ lam x) := by
    refine ⟨R, R₀ * ⟨denseEncodingGate m lam, denseEncodingGate_mem_specialUnitaryGroup m lam⟩,
      fun x ↦ ?_⟩
    dsimp only
    rw [multiQubitCircuit_eq]
    rfl
  obtain ⟨R', R₀', hR'⟩ := isMQRealizable_mul (denseEncodingGate_cancel_two m) hreal
  refine ⟨R', R₀', 0, ?_⟩
  funext x
  have hmat : multiQubitCircuit (denseEncodingGate m) (2 * (L + 1)) R' R₀' 0 x.1 =
      multiQubitCircuit (denseEncodingGate m) (2 * L) R R₀ lam x.1 := by
    rw [multiQubitCircuit_eq, denseEncodingGate_zero, Matrix.mul_one]
    have hx := hR' x.1
    dsimp only at hx
    rw [Matrix.one_mul] at hx
    exact hx.symm
  rw [hmat]

/-- Exact factor-1 embedding of any single-qubit `multiFixedCircuit (π / 2) L (2 * K)` into
`denseMultiQubitSet m (2 * (L * m * K))` (exact query count `L * m * (2 * K)`, `O(1)` overhead). -/
theorem denseMultiQubit_embeds_multiFixed {m : ℕ} [NeZero m] (L K : ℕ)
    (θ φ : Fin L → Fin m → Fin (2 * K) → ℝ) (θ₀ φ₀ lam : ℝ) :
    ∃ (R : Fin (2 * (L * m * K)) → Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ)
      (R₀ : Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ),
      ∀ x : Fin m → ℝ,
        circuitOutput (multiQubitCircuit (denseEncodingGate m) (2 * (L * m * K)) R R₀ 0 x) =
          circuitOutput (multiFixedCircuit (Real.pi / 2) L (2 * K) θ φ θ₀ φ₀ lam x) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h2le : 2 ≤ 2 * m := by omega
  let e : Fin 2 × Fin m ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.2.1 + p.1.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 % 2, Nat.mod_lt _ zero_lt_two⟩,
        ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
      left_inv := fun ⟨b, k⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  let swapBlk : Fin m → Equiv.Perm (Fin (2 * m)) := fun k ↦
    (e.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap 0 k))).trans e
  have hlayer : ∀ (k : Fin m) (a b : ℝ),
      ∃ P : (Fin m → ℝ) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        IsMQRealizable (denseEncodingGate m) 1 P ∧
        ∀ x : Fin m → ℝ,
          IsTopLeftBlock (P x) (rotZ a * rotY b * rotZ (Real.pi / 2 * x k)) := by
    intro k a b
    let U : Matrix (Fin 2) (Fin 2) ℂ := rotZ a * rotY b
    have hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      mul_mem (rotZ_mem_specialUnitaryGroup a) (rotY_mem_specialUnitaryGroup b)
    have hUpad : padWithIdentity (D := 2 * m) U ∈ Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ :=
      padWithIdentity_mem_specialUnitaryGroup h2le hU
    have hS := signedPermSU_mem_specialUnitaryGroup (swapBlk k)
    refine ⟨fun x ↦ padWithIdentity (D := 2 * m) U *
        (signedPermSU (swapBlk k) * denseEncodingGate m x * (signedPermSU (swapBlk k))ᴴ),
      ?_, fun x ↦ ?_⟩
    · have hr := isMQRealizable_single (denseEncodingGate m) (mul_mem hUpad hS)
        (specialUnitaryGroup_conjTranspose_mem hS)
      simpa [Matrix.mul_assoc] using hr
    · dsimp only
      rw [denseEncodingGate_eq_diagonal, signedPermSU_conj_diagonal]
      have hblk_diag := isTopLeftBlock_diagonal h2le
        (fun idx : Fin (2 * m) ↦
          let j : Fin m := ⟨((swapBlk k).symm idx).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          if ((swapBlk k).symm idx).1 % 2 = 0 then Complex.exp (I * (Real.pi * x j / 2))
          else Complex.exp (-(I * (Real.pi * x j / 2))))
      have hdiag_eq :
          Matrix.diagonal (fun b' : Fin 2 ↦
            let idx : Fin (2 * m) := ⟨b'.1, lt_of_lt_of_le b'.isLt h2le⟩
            let j : Fin m := ⟨((swapBlk k).symm idx).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
            if ((swapBlk k).symm idx).1 % 2 = 0 then Complex.exp (I * (Real.pi * x j / 2))
            else Complex.exp (-(I * (Real.pi * x j / 2)))) =
          rotZ (Real.pi / 2 * x k) := by
        ext r c
        have h0 : ((swapBlk k).symm ⟨0, by omega⟩).1 = 2 * k.1 := by
          simp [swapBlk, e]
        have h1 : ((swapBlk k).symm ⟨1, by omega⟩).1 = 2 * k.1 + 1 := by
          simp [swapBlk, e]
        fin_cases r <;> fin_cases c
        · simp only [Matrix.diagonal_apply_eq, Fin.zero_eta, Fin.val_zero, h0,
            Nat.mul_mod_right, ↓reduceIte, rotZ_apply_00]
          have hk' : (⟨2 * k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = k := by
            ext; simp
          rw [hk']
          congr 1; push_cast; ring
        · simp
        · simp
        · simp only [Matrix.diagonal_apply_eq, Fin.mk_one, Fin.val_one, h1, rotZ_apply_11]
          have hmod1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          have hk' : (⟨(2 * k.1 + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = k := by
            ext; simp; omega
          simp only [hmod1, ↓reduceIte, hk']
          congr 2; push_cast; ring
      rw [hdiag_eq] at hblk_diag
      exact isTopLeftBlock_mul h2le (isTopLeftBlock_padWithIdentity U) hblk_diag
  choose P_step hP_real hP_blk using hlayer
  let P_block : Fin L → Fin m → (Fin m → ℝ) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun j k x ↦ matProd (2 * K) (fun n ↦ P_step k (θ j k n) (φ j k n) x)
  have hP_block_real : ∀ j k, IsMQRealizable (denseEncodingGate m) (2 * K) (P_block j k) :=
    fun j k ↦ by
      have h := isMQRealizable_matProd (2 * K) 1 (fun n ↦ P_step k (θ j k n) (φ j k n))
        (fun n ↦ hP_real k (θ j k n) (φ j k n))
      simpa using h
  have hP_block_blk : ∀ j k x,
      IsTopLeftBlock (P_block j k x) (oneGateBlock (Real.pi / 2) (2 * K) (θ j k) (φ j k) (x k)) :=
    fun j k x ↦ by
      rw [oneGateBlock_eq_matProd]
      exact isTopLeftBlock_matProd h2le (2 * K) _ _ (fun n ↦ hP_blk k (θ j k n) (φ j k n) x)
  let P_layer : Fin L → (Fin m → ℝ) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun j x ↦ matProd m (fun k ↦ P_block j k x)
  have hP_layer_real : ∀ j, IsMQRealizable (denseEncodingGate m) (m * (2 * K)) (P_layer j) :=
    fun j ↦ isMQRealizable_matProd m (2 * K) (P_block j) (hP_block_real j)
  have hP_layer_blk : ∀ j x,
      IsTopLeftBlock (P_layer j x)
        (matProd m (fun k ↦ oneGateBlock (Real.pi / 2) (2 * K) (θ j k) (φ j k) (x k))) :=
    fun j x ↦ isTopLeftBlock_matProd h2le m _ _ (fun k ↦ hP_block_blk j k x)
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := rotZ θ₀ * rotY φ₀ * rotZ lam
  have hU₀ : U₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup θ₀) (rotY_mem_specialUnitaryGroup φ₀))
      (rotZ_mem_specialUnitaryGroup lam)
  let P_all : (Fin m → ℝ) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun x ↦ matProd L (fun j ↦ P_layer j x) * padWithIdentity (D := 2 * m) U₀
  have hP_all_real : IsMQRealizable (denseEncodingGate m) (2 * (L * m * K)) P_all := by
    have h1 := isMQRealizable_matProd L (m * (2 * K)) P_layer hP_layer_real
    have h2 := isMQRealizable_mul_right (padWithIdentity_mem_specialUnitaryGroup h2le hU₀) h1
    exact isMQRealizable_cast (by ring) h2
  have hP_all_blk : ∀ x,
      IsTopLeftBlock (P_all x) (multiFixedCircuit (Real.pi / 2) L (2 * K) θ φ θ₀ φ₀ lam x) :=
    fun x ↦ by
      rw [multiFixedCircuit_eq]
      exact isTopLeftBlock_mul h2le
        (isTopLeftBlock_matProd h2le L _ _ (fun j ↦ hP_layer_blk j x))
        (isTopLeftBlock_padWithIdentity U₀)
  obtain ⟨R, R₀, hR⟩ := hP_all_real
  refine ⟨R, R₀, fun x ↦ ?_⟩
  have hmat : multiQubitCircuit (denseEncodingGate m) (2 * (L * m * K)) R R₀ 0 x = P_all x := by
    rw [multiQubitCircuit_eq, denseEncodingGate_zero, Matrix.mul_one, ← hR x]
  rw [hmat, circuitOutput_eq, circuitOutput_eq]
  exact isTopLeftBlock_apply_00 (hP_all_blk x)

/-- **Theorem 2** (`th.multidimension`, `main.tex:364-370` & `905-948`): for every dimension
`m ≥ 1`, the monotone family `denseMultiQubitFamily m` of multi-qubit fixed-encoding circuits
built from `denseEncodingGate m` in `SU(2m)` is uniformly universal on `[0, 1]^m` for all
continuous complex functions `f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multidimension (m : ℕ) [NeZero m] :
    IsUniversalUniform (denseMultiQubitFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨denseMultiQubitFamily_mono m, fun f hf ε hε ↦ ?_⟩
  have hu := isUniversalUniform_iff.mp (universal_multiFixed_halfPi m)
  obtain ⟨K, g, hg_mem, hfg⟩ := hu.2 f hf ε hε
  obtain ⟨θ, φ, θ₀, φ₀, lam, rfl⟩ := mem_multiFixedFamily_iff.mp hg_mem
  obtain ⟨R, R₀, hR⟩ := denseMultiQubit_embeds_multiFixed K K θ φ θ₀ φ₀ lam
  refine ⟨K * m * K,
    fun x : Cube m ↦
      circuitOutput (multiQubitCircuit (denseEncodingGate m) (2 * (K * m * K)) R R₀ 0 x.1),
    ⟨R, R₀, 0, rfl⟩, fun x ↦ ?_⟩
  dsimp only
  rw [hR x.1]
  exact hfg x

/-- Set of output functions of depth-`L` multi-qubit circuits on `qubitCount (2 * m)` qubits
(Hilbert space dimension `2 ^ qubitCount (2 * m)`) using padded `denseEncodingGate m`. -/
def denseMultiQubitQubitSet (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (2 * m))) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (2 * m))) ℂ) (lam : Fin m → ℝ),
    h = fun x : Cube m ↦
      circuitOutput (multiQubitCircuit
        (fun y ↦ padWithIdentity (D := 2 ^ qubitCount (2 * m)) (denseEncodingGate m y))
        L R R₀ lam x.1)}

/-- Monotone sequence of multi-qubit dense-encoding circuits on `qubitCount (2 * m) = O(log m)`
qubits (`th.multidimension`, `main.tex:364-370`). -/
def denseMultiQubitQubitFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  denseMultiQubitQubitSet m (2 * L)

/-- **Theorem 2 (explicit `O(log m)`-qubit Hilbert-space version)**: the monotone family
`denseMultiQubitQubitFamily m` on `qubitCount (2 * m)` qubits is uniformly universal on
`[0, 1]^m` for all continuous `f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multidimension_qubits (m : ℕ) [NeZero m] :
    IsUniversalUniform (denseMultiQubitQubitFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  have hle : 2 * m ≤ 2 ^ qubitCount (2 * m) := le_two_pow_qubitCount (2 * m)
  rw [isUniversalUniform_iff]
  refine ⟨fun L ↦ ?_, fun f hf ε hε ↦ ?_⟩
  · rintro h ⟨R, R₀, lam, rfl⟩
    let Vq : (Fin m → ℝ) → Matrix (Fin (2 ^ qubitCount (2 * m)))
        (Fin (2 ^ qubitCount (2 * m))) ℂ :=
      fun y ↦ padWithIdentity (D := 2 ^ qubitCount (2 * m)) (denseEncodingGate m y)
    have hVq_su : ∀ y, Vq y ∈ Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (2 * m))) ℂ :=
      fun y ↦ padWithIdentity_mem_specialUnitaryGroup hle
        (denseEncodingGate_mem_specialUnitaryGroup m y)
    have hVq_zero : Vq 0 = 1 := by
      dsimp only [Vq]; rw [denseEncodingGate_zero, padWithIdentity_one]
    have hcancel_q : IsMQRealizable Vq 2 (fun _ ↦ 1) := by
      obtain ⟨Rc, R₀c, hRc⟩ := denseEncodingGate_cancel_two m
      refine ⟨fun j ↦ ⟨padWithIdentity (D := 2 ^ qubitCount (2 * m)) (Rc j : Matrix _ _ ℂ),
          padWithIdentity_mem_specialUnitaryGroup hle (Rc j).2⟩,
        ⟨padWithIdentity (D := 2 ^ qubitCount (2 * m)) (R₀c : Matrix _ _ ℂ),
          padWithIdentity_mem_specialUnitaryGroup hle R₀c.2⟩,
        fun x ↦ ?_⟩
      have hpad := padWithIdentity_multiQubitCircuit hle (denseEncodingGate m) Rc R₀c 0 x
      rw [multiQubitCircuit_eq, denseEncodingGate_zero, Matrix.mul_one, ← hRc x,
        padWithIdentity_one] at hpad
      rw [multiQubitCircuit_eq] at hpad
      have h0 : padWithIdentity (D := 2 ^ qubitCount (2 * m)) (denseEncodingGate m 0) = 1 :=
        hVq_zero
      simpa [Vq, h0, Matrix.mul_one] using hpad
    have hreal : IsMQRealizable Vq (2 * L)
        (fun x ↦ multiQubitCircuit Vq (2 * L) R R₀ lam x) := by
      refine ⟨R, R₀ * ⟨Vq lam, hVq_su lam⟩, fun x ↦ ?_⟩
      dsimp only
      rw [multiQubitCircuit_eq]; rfl
    obtain ⟨R', R₀', hR'⟩ := isMQRealizable_mul hcancel_q hreal
    refine ⟨R', R₀', 0, ?_⟩
    funext x
    have hmat : multiQubitCircuit Vq (2 * (L + 1)) R' R₀' 0 x.1 =
        multiQubitCircuit Vq (2 * L) R R₀ lam x.1 := by
      rw [multiQubitCircuit_eq, hVq_zero, Matrix.mul_one]
      have hx := hR' x.1
      dsimp only at hx
      rw [Matrix.one_mul] at hx
      exact hx.symm
    exact congr_arg circuitOutput hmat.symm
  · have hu := isUniversalUniform_iff.mp (universal_multidimension m)
    obtain ⟨L, g, hg_mem, hfg⟩ := hu.2 f hf ε hε
    obtain ⟨R, R₀, lam, rfl⟩ := mem_denseMultiQubitFamily_iff.mp hg_mem
    refine ⟨L,
      fun x : Cube m ↦
        circuitOutput (multiQubitCircuit
          (fun y ↦ padWithIdentity (D := 2 ^ qubitCount (2 * m)) (denseEncodingGate m y))
          (2 * L)
          (fun j ↦ ⟨padWithIdentity (D := 2 ^ qubitCount (2 * m)) (R j : Matrix _ _ ℂ),
            padWithIdentity_mem_specialUnitaryGroup hle (R j).2⟩)
          ⟨padWithIdentity (D := 2 ^ qubitCount (2 * m)) (R₀ : Matrix _ _ ℂ),
            padWithIdentity_mem_specialUnitaryGroup hle R₀.2⟩
          lam x.1),
      ⟨_, _, lam, rfl⟩, fun x ↦ ?_⟩
    dsimp only
    have hmat := padWithIdentity_multiQubitCircuit hle (denseEncodingGate m) R R₀ lam x.1
    rw [circuitOutput_eq, ← hmat, padWithIdentity_apply_00]
    have h1 := hfg x
    dsimp only at h1
    rwa [circuitOutput_eq] at h1

end Papers.arxiv_2411_19152
