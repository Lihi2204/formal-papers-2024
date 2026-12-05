module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Linear Combinations of Unitaries: Large and Two-Qubit Ancillas (Lemmas 7–8)

This module formalizes the LCU circuits of Section 3 (`main.tex:320-346`) of Cunningham and Roland
(`arXiv:2406.03972`), while Theorem 6 (Dolph–Chebyshev eigenstate filtering) is formalized in
`Papers.arxiv_2406_03972.EigenstateFiltering`:

* **Lemma 7** (`\label{LCUlargeAncilla}`, `main.tex:320-341`): Linear Combinations of Unitaries
  using an `(2n + 1)`-dimensional ancilla register, including the exact block identity
  (`main.tex:332`), commuting projector factorization of `exp(-i t ∑_m m H ⊗ |m⟩⟨m|)`, and exact
  post-selected state and failure probability.
* **Lemma 8** (`\label{LCUsmallAncilla}`, `main.tex:343-346`): Sequential two-ancilla-qubit LCU
  (`ℂ² ⊗ ℂ²`, Costa et al. 2022) realizing the exact same Kraus operator
  `∑_{k=-n}^n |a_k|² e^{-itkH}` using only `2n` controlled-`H` evolutions of time `t`, one shift
  `e^{itnH}`, and explicit two-qubit Givens rotations `R₁(θ)`, `R₂(φ)`.

## Main definitions

* `Papers.arxiv_2406_03972.lcuOp`: The LCU Kraus operator `∑_{k=-n}^n |a_k|² e^{-i t k H}`.

## Main results

* `Papers.arxiv_2406_03972.lemma_LCUlargeAncilla` (Lemma 7).
* `Papers.arxiv_2406_03972.lemma_LCUsmallAncilla` (Lemma 8).
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators Kronecker
open Polynomial

namespace Papers.arxiv_2406_03972

section LCUOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealEF : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Local `NormedAlgebra ℚ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRatEF : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)

/-- Index type `{-n, ..., n}` for the ancilla register in Lemma 7. -/
public abbrev LCUIndex (n : ℕ) : Type := { k : ℤ // k ∈ Finset.Icc (-(n : ℤ)) n }

/-- The LCU Kraus operator `K = ∑_{k=-n}^n |a_k|² e^{-i t k H}` from Lemma 7 (`main.tex:323`). -/
@[expose] public noncomputable def lcuOp (n : ℕ) (a : ℤ → ℂ) (t : ℝ) (H : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    ((‖a k‖ ^ 2 : ℝ) : ℂ) • NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H)

/-- Sum expansion of `lcuOp`. -/
public lemma lcuOp_eq_sum (n : ℕ) (a : ℤ → ℂ) (t : ℝ) (H : Matrix ι ι ℂ) :
    lcuOp n a t H = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      ((‖a k‖ ^ 2 : ℝ) : ℂ) • NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H) := rfl

/-- At `n = 0`, `lcuOp 0 a t H = |a 0|² • 1`. -/
public lemma lcuOp_zero (a : ℤ → ℂ) (t : ℝ) (H : Matrix ι ι ℂ) :
    lcuOp 0 a t H = ((‖a 0‖ ^ 2 : ℝ) : ℂ) • 1 := by
  simp [lcuOp]

/-- Controlled Hamiltonian `∑_{m=-n}^n m H ⊗ |m⟩⟨m|` on `ι × LCUIndex n`. -/
public noncomputable def lcuControlledHam (n : ℕ) (H : Matrix ι ι ℂ) :
    Matrix (ι × LCUIndex n) (ι × LCUIndex n) ℂ :=
  Matrix.kroneckerMap (· * ·) H (Matrix.diagonal (fun m : LCUIndex n => (m.1 : ℂ)))

/-- Positive-step orthogonal projector `Π̃_m^0 = ∑_{k=m+1}^n |k⟩⟨k|` on `LCUIndex n`. -/
public def lcuPosProjector (n m : ℕ) : Matrix (LCUIndex n) (LCUIndex n) ℂ :=
  Matrix.diagonal (fun k : LCUIndex n => if (m : ℤ) < k.1 then 1 else 0)

/-- Negative-step orthogonal projector `Π̃_m^1 = ∑_{k=-n}^{-(m+1)} |k⟩⟨k|` on `LCUIndex n`. -/
public def lcuNegProjector (n m : ℕ) : Matrix (LCUIndex n) (LCUIndex n) ℂ :=
  Matrix.diagonal (fun k : LCUIndex n => if k.1 < -(m : ℤ) then 1 else 0)

/-- Ancilla state vector `|f⟩ = ∑_{k=-n}^n conj(a_k) |k⟩` on `LCUIndex n`. -/
public def lcuAncillaKet (n : ℕ) (a : ℤ → ℂ) : LCUIndex n → ℂ :=
  fun k => starRingEnd ℂ (a k.1)

/-- Ancilla state projector `|f⟩⟨f|` on `LCUIndex n`. -/
public def lcuAncillaProj (n : ℕ) (a : ℤ → ℂ) : Matrix (LCUIndex n) (LCUIndex n) ℂ :=
  Matrix.vecMulVec (lcuAncillaKet n a) (star (lcuAncillaKet n a))

/-- Exact telescoping sum of `Π̃_m^0 - Π̃_m^1` over `m ∈ Finset.range n`. -/
private lemma sum_lcuPosProjector_sub_lcuNegProjector (n : ℕ) :
    ∑ m ∈ Finset.range n, (lcuPosProjector n m - lcuNegProjector n m) =
      Matrix.diagonal (fun k : LCUIndex n => (k.1 : ℂ)) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.sub_apply, lcuPosProjector, lcuNegProjector,
    Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hcount : ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ n →
        ∑ m ∈ Finset.range n,
          ((if (m : ℤ) < k then (1 : ℂ) else 0) - (if k < -(m : ℤ) then (1 : ℂ) else 0)) =
          (k : ℂ) := by
      intro k hlo hhi
      by_cases hk : 0 ≤ k
      · lift k to ℕ using hk
        have hle : k ≤ n := by exact_mod_cast hhi
        have hneg : ∀ m ∈ Finset.range n, ¬((k : ℤ) < -(m : ℤ)) := fun m _ => by omega
        have hpos : ∀ m ∈ Finset.range n, ((m : ℤ) < (k : ℤ)) ↔ m < k := fun m _ => by omega
        calc
          ∑ m ∈ Finset.range n,
              ((if (m : ℤ) < (k : ℤ) then (1 : ℂ) else 0) -
                (if (k : ℤ) < -(m : ℤ) then (1 : ℂ) else 0))
              = ∑ m ∈ Finset.range n, (if m < k then (1 : ℂ) else 0) := by
                  refine Finset.sum_congr rfl fun m hm => ?_
                  simp [hneg m hm, hpos m hm]
          _ = ((Finset.filter (· < k) (Finset.range n)).card : ℂ) := by
                simp
          _ = (k : ℂ) := by
                have hfilt : Finset.filter (· < k) (Finset.range n) = Finset.range k := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hfilt, Finset.card_range]
      · push Not at hk
        have hnegk : 0 ≤ -k := by omega
        obtain ⟨r, hr⟩ : ∃ r : ℕ, -k = r := ⟨(-k).toNat, by omega⟩
        have hk_eq : k = -(r : ℤ) := by omega
        have hle : r ≤ n := by omega
        have hpos : ∀ m ∈ Finset.range n, ¬((m : ℤ) < -(r : ℤ)) := fun m _ => by omega
        have hneg : ∀ m ∈ Finset.range n, (-(r : ℤ) < -(m : ℤ)) ↔ m < r := fun m _ => by omega
        rw [hk_eq]
        calc
          ∑ m ∈ Finset.range n,
              ((if (m : ℤ) < -(r : ℤ) then (1 : ℂ) else 0) -
                (if -(r : ℤ) < -(m : ℤ) then (1 : ℂ) else 0))
              = -∑ m ∈ Finset.range n, (if m < r then (1 : ℂ) else 0) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun m hm => ?_
                  simp [hpos m hm, hneg m hm]
          _ = -((Finset.filter (· < r) (Finset.range n)).card : ℂ) := by
                simp
          _ = ((-(r : ℤ) : ℤ) : ℂ) := by
                have hfilt : Finset.filter (· < r) (Finset.range n) = Finset.range r := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hfilt, Finset.card_range]; push_cast; ring
    exact hcount a.1 (Finset.mem_Icc.mp a.2).1 (Finset.mem_Icc.mp a.2).2
  · simp [hab]

/-- Exponential of a block-diagonal Kronecker product `A ⊗ diag(d)` equals
`∑_m exp(d_m A) ⊗ E_mm`. -/
private lemma matrixExp_kronecker_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (d : κ → ℂ) :
    NormedSpace.exp (Matrix.kroneckerMap (· * ·) A (Matrix.diagonal d)) =
      Matrix.of fun (i, k) (j, l) =>
        if k = l then (NormedSpace.exp (d k • A)) i j else 0 := by
  let M : Matrix (ι × κ) (ι × κ) ℂ := Matrix.kroneckerMap (· * ·) A (Matrix.diagonal d)
  have hpow : ∀ r : ℕ, M ^ r =
      Matrix.of fun (i, k) (j, l) =>
        if k = l then ((d k • A) ^ r) i j else 0 := by
    intro r
    induction r with
    | zero =>
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hkl : k = l
      · subst hkl; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hkl]
    | succ r ih =>
      rw [pow_succ, ih]
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, M,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · subst hkl
        have hsum : ∀ x : ι, ∑ y : κ, (if k = y then ((d k • A) ^ r) i x else 0) *
            (A x j * (if y = k then d y else 0)) =
            ((d k • A) ^ r) i x * (d k * A x j) := by
          intro x
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]; ring
          · intro y _ hy; simp [hy]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        simp only [↓reduceIte, hsum]
        rw [pow_succ, Matrix.mul_apply]
        simp [Matrix.smul_apply, smul_eq_mul]
      · simp only [hkl, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : k = y
        · subst hy; simp [hkl]
        · simp [hy]
  -- Match the exponential power series entrywise
  let ev : (ι × κ) → (ι × κ) → Matrix (ι × κ) (ι × κ) ℂ →L[ℂ] ℂ := fun p q =>
    { toLinearMap :=
        { toFun := fun X => X p q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply q).comp (continuous_apply p) }
  let ev' : ι → ι → Matrix ι ι ℂ →L[ℂ] ℂ := fun i j =>
    { toLinearMap :=
        { toFun := fun X => X i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  ext ⟨i, k⟩ ⟨j, l⟩
  change ev (i, k) (j, l) (NormedSpace.exp M) = _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), (ev (i, k) (j, l)).map_tsum
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) M)]
  by_cases hkl : k = l
  · subst hkl
    simp only [Matrix.of_apply, ↓reduceIte]
    change _ = ev' i j (NormedSpace.exp (d k • A))
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), (ev' i j).map_tsum
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (d k • A))]
    congr 1; ext r
    change ((r.factorial : ℂ)⁻¹ • M ^ r) (i, k) (j, k) =
      ((r.factorial : ℂ)⁻¹ • (d k • A) ^ r) i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hpow r]
    simp
  · simp only [Matrix.of_apply, hkl, ↓reduceIte]
    have hz : ∀ r : ℕ, ev (i, k) (j, l) ((r.factorial : ℂ)⁻¹ • M ^ r) = 0 := fun r => by
      change ((r.factorial : ℂ)⁻¹ • M ^ r) (i, k) (j, l) = 0
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hpow r]
      simp [hkl]
    simp_rw [hz]
    exact tsum_zero

/-- Commuting projector factorization of the controlled evolution in Lemma 7 (`main.tex:338`):
`exp(-i t H_ctrl) = ∏_{m=0}^{n-1} (exp(-i t (H ⊗ Π̃_m^0)) * exp(i t (H ⊗ Π̃_m^1)))`. -/
public theorem lcuControlledExp_eq_prod_projectors (n : ℕ) (t : ℝ) (H : Matrix ι ι ℂ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • lcuControlledHam n H) =
      (List.range n).foldl (fun acc m =>
        acc * NormedSpace.exp ((-Complex.I * (t : ℂ)) •
            Matrix.kroneckerMap (· * ·) H (lcuPosProjector n m)) *
          NormedSpace.exp ((Complex.I * (t : ℂ)) •
            Matrix.kroneckerMap (· * ·) H (lcuNegProjector n m))) 1 := by
  have hdiag_step : ∀ (c : ℂ) (d : LCUIndex n → ℂ),
      c • Matrix.kroneckerMap (· * ·) H (Matrix.diagonal d) =
        Matrix.kroneckerMap (· * ·) H (Matrix.diagonal (fun k => c * d k)) := by
    intro c d
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hfold : ∀ (L : List ℕ),
      L.foldl (fun acc m =>
        acc * NormedSpace.exp ((-Complex.I * (t : ℂ)) •
            Matrix.kroneckerMap (· * ·) H (lcuPosProjector n m)) *
          NormedSpace.exp ((Complex.I * (t : ℂ)) •
            Matrix.kroneckerMap (· * ·) H (lcuNegProjector n m))) 1 =
      Matrix.of fun (i, k) (j, l) =>
        if k = l then
          (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
            (L.map fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
              (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)).sum) • H)) i j
        else 0 := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hkl : k = l
      · subst hkl; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hkl]
    | append_singleton L m ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [lcuPosProjector, lcuNegProjector, hdiag_step, matrixExp_kronecker_diagonal]
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        have hsum1 : ∀ x : ι, ∑ y : LCUIndex n,
            (∑ a : ι, ∑ b : LCUIndex n,
              (if k = b then (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
                (List.map (fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
                  (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) L).sum) • H)) i a else 0) *
              (if b = y then (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
                (if (m : ℤ) < b.1 then (1 : ℂ) else 0)) • H)) a x else 0)) *
            (if y = k then (NormedSpace.exp (((Complex.I * (t : ℂ)) *
              (if y.1 < -(m : ℤ) then (1 : ℂ) else 0)) • H)) x j else 0) =
            (∑ a : ι, (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
              (List.map (fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
                (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) L).sum) • H)) i a *
              (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
                (if (m : ℤ) < k.1 then (1 : ℂ) else 0)) • H)) a x) *
            (NormedSpace.exp (((Complex.I * (t : ℂ)) *
              (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) • H)) x j := by
          intro x
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]; congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hb; simp [hb]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          · intro y _ hy; simp [hy]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        simp_rw [hsum1]
        let c1 : ℂ := (-Complex.I * (t : ℂ)) *
          (List.map (fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
            (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) L).sum
        let c2 : ℂ := (-Complex.I * (t : ℂ)) * (if (m : ℤ) < k.1 then (1 : ℂ) else 0)
        let c3 : ℂ := (Complex.I * (t : ℂ)) * (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)
        have hmul : ∑ x : ι, (∑ a : ι, NormedSpace.exp (c1 • H) i a *
              NormedSpace.exp (c2 • H) a x) * NormedSpace.exp (c3 • H) x j =
            (NormedSpace.exp (c1 • H) * NormedSpace.exp (c2 • H) *
              NormedSpace.exp (c3 • H)) i j := by
          simp only [Matrix.mul_apply]
        rw [hmul]
        have hcomm12 : Commute (c1 • H) (c2 • H) := by
          simp [Commute, SemiconjBy, smul_smul, mul_comm]
        have hcomm123 : Commute ((c1 + c2) • H) (c3 • H) := by
          simp [Commute, SemiconjBy, smul_smul, mul_comm]
        rw [← NormedSpace.exp_add_of_commute hcomm12, ← add_smul,
          ← NormedSpace.exp_add_of_commute hcomm123, ← add_smul]
        exact congrArg (fun c => (NormedSpace.exp (c • H)) i j) (by dsimp only [c1, c2, c3]; ring)
      · simp only [hkl, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y = l
        · have hzero : ∀ a : ι, ∑ b : LCUIndex n,
              (if k = b then (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
                (List.map (fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
                  (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) L).sum) • H)) i a else 0) *
              (if b = y then (NormedSpace.exp (((-Complex.I * (t : ℂ)) *
                (if (m : ℤ) < b.1 then (1 : ℂ) else 0)) • H)) a x else 0) = 0 := by
            intro a
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hkb : k = b
            · subst hkb
              have hky : k ≠ y := fun h => hkl (h.trans hy)
              simp [hky]
            · simp [hkb]
          rw [Finset.sum_eq_zero fun a _ => hzero a, zero_mul]
        · simp [hy]
  rw [hfold (List.range n), lcuControlledHam, hdiag_step, matrixExp_kronecker_diagonal]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.of_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hsum_eq : (List.map (fun (m : ℕ) => (if (m : ℤ) < k.1 then (1 : ℂ) else 0) -
        (if k.1 < -(m : ℤ) then (1 : ℂ) else 0)) (List.range n)).sum = (k.1 : ℂ) := by
      have h := congrFun (congrFun (sum_lcuPosProjector_sub_lcuNegProjector n) k) k
      simp only [Matrix.sum_apply, Matrix.sub_apply, lcuPosProjector, lcuNegProjector,
        Matrix.diagonal_apply, ↓reduceIte] at h
      have hlist : ∀ (N : ℕ) (f : ℕ → ℂ),
          ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
        intro N f
        induction N with
        | zero => simp
        | succ N ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hlist]
      exact h
    rw [hsum_eq]
  · simp [hkl]

/-- **Lemma 7** (`\label{LCUlargeAncilla}`, `main.tex:320-341`):
LCU with a `(2n + 1)`-dimensional ancilla register. Applying `U = exp(-i t ∑_{m=-n}^n m H ⊗ |m⟩⟨m|)`
(factored into `2n` commuting projector evolutions of time `|t|` each) to `ρ ⊗ |f⟩⟨f|` and
projecting the ancilla onto `|f⟩⟨f|` yields:
1. the exact block identity (`main.tex:332`) with Kraus operator `K = ∑_{m=-n}^n |a_m|² e^{-itmH}`,
2. post-selected reduced state `K ρ Kᴴ`,
3. success probability `Tr(K ρ Kᴴ) ∈ [0, 1]`, and
4. failure probability `1 - Tr(K ρ Kᴴ) = Tr((1 ⊗ (1 - |f⟩⟨f|)) U (ρ ⊗ |f⟩⟨f|) Uᴴ)`. -/
public theorem lemma_LCUlargeAncilla (n : ℕ) (a : ℤ → ℂ)
    (ha : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1)
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : Cslib.Quantum.IsDensityMatrix ρ) (t : ℝ) :
    let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • lcuControlledHam n H)
    let K := lcuOp n a t H
    let Pf := lcuAncillaProj n a
    let ρOut := (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
      (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) *
      (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)
    -- (1) Exact block identity (`main.tex:332`)
    (∀ i j : ι, ∑ k : LCUIndex n, ∑ l : LCUIndex n,
        a k.1 * U (i, k) (j, l) * starRingEnd ℂ (a l.1) = K i j) ∧
    -- (2) Post-selected reduced system state (partial trace over ancilla) equals `K * ρ * Kᴴ`
    (∀ i j : ι, ∑ k : LCUIndex n, ρOut (i, k) (j, k) = (K * ρ * Kᴴ) i j) ∧
    -- (3) Failure probability equals `1 - Tr(K * ρ * Kᴴ)` and success probability lies in `[0, 1]`
    (Matrix.trace ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (1 - Pf)) *
        (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ)) = 1 - Matrix.trace (K * ρ * Kᴴ)) ∧
    0 ≤ (Matrix.trace (K * ρ * Kᴴ)).re ∧ (Matrix.trace (K * ρ * Kᴴ)).re ≤ 1 := by
  dsimp only
  let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • lcuControlledHam n H)
  let K := lcuOp n a t H
  let Pf := lcuAncillaProj n a
  -- Explicit block-diagonal form of `U`
  have hU_eq : U = Matrix.of fun (i, k) (j, l) =>
      if k = l then (NormedSpace.exp ((-Complex.I * (t : ℂ) * (k.1 : ℂ)) • H)) i j else 0 := by
    have hdiag : (-Complex.I * (t : ℂ)) • lcuControlledHam n H =
        Matrix.kroneckerMap (· * ·) H (Matrix.diagonal (fun k : LCUIndex n =>
          -Complex.I * (t : ℂ) * (k.1 : ℂ))) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [lcuControlledHam, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    dsimp only [U]
    rw [hdiag, matrixExp_kronecker_diagonal]
  -- `U` is unitary since `lcuControlledHam n H` is Hermitian
  have hHctrl_herm : (lcuControlledHam n H).IsHermitian := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.conjTranspose_apply, lcuControlledHam, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply]
    by_cases hkl : l = k
    · subst hkl
      have hHij : star (H j i) = H i j := congrFun (congrFun hH.eq i) j
      simp [hHij]
    · simp [hkl, Ne.symm hkl]
  have hU_unitary : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matrixExp_hermitian_mem_unitaryGroup hHctrl_herm t)
  -- Normalization `∑ k : LCUIndex n, ‖a k.1‖ ^ 2 = 1`
  have hnorm_f : ∑ k : LCUIndex n, a k.1 * starRingEnd ℂ (a k.1) = 1 := by
    have h1 : ∀ k : LCUIndex n,
        a k.1 * starRingEnd ℂ (a k.1) = ((‖a k.1‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    have hbij : ∑ k : LCUIndex n, ‖a k.1‖ ^ 2 = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 := by
      refine Finset.sum_nbij (fun k => k.1) ?_ ?_ ?_ ?_
      · intro k _; exact k.2
      · intro k₁ _ k₂ _ h; exact Subtype.ext h
      · intro k hk; exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · intro k _; rfl
    rw [hbij, ha, Complex.ofReal_one]
  -- (1) Block identity (`main.tex:332`)
  have hblock : ∀ i j : ι, ∑ k : LCUIndex n, ∑ l : LCUIndex n,
      a k.1 * U (i, k) (j, l) * starRingEnd ℂ (a l.1) = K i j := by
    intro i j
    rw [hU_eq]
    have hinner : ∀ k : LCUIndex n, ∑ l : LCUIndex n,
        a k.1 * (if k = l then
            (NormedSpace.exp ((-Complex.I * (t : ℂ) * (k.1 : ℂ)) • H)) i j
          else 0) * starRingEnd ℂ (a l.1) =
        ((‖a k.1‖ ^ 2 : ℝ) : ℂ) *
          (NormedSpace.exp ((-Complex.I * (t : ℂ) * (k.1 : ℂ)) • H)) i j := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hsq : a k.1 * starRingEnd ℂ (a k.1) = ((‖a k.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          a k.1 * (NormedSpace.exp ((-Complex.I * (t : ℂ) * (k.1 : ℂ)) • H)) i j *
              starRingEnd ℂ (a k.1)
              = (a k.1 * starRingEnd ℂ (a k.1)) *
                (NormedSpace.exp ((-Complex.I * (t : ℂ) * (k.1 : ℂ)) • H)) i j := by ring
          _ = _ := by rw [hsq]
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [Matrix.of_apply, hinner]
    dsimp only [K, lcuOp]
    rw [Matrix.sum_apply]
    refine Finset.sum_nbij (fun k => k.1) ?_ ?_ ?_ ?_
    · intro k _; exact k.2
    · intro k₁ _ k₂ _ h; exact Subtype.ext h
    · intro k hk; exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    · intro k _; simp [Matrix.smul_apply, smul_eq_mul]
  -- Helper: `(1 ⊗ Pf) * U * (ρ ⊗ Pf) * Uᴴ * (1 ⊗ Pf) = (K * ρ * Kᴴ) ⊗ Pf`
  have hρOut_eq : (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
      (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) *
      (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) =
      Matrix.kroneckerMap (· * ·) (K * ρ * Kᴴ) Pf := by
    -- First show `(1 ⊗ Pf) * U * (1 ⊗ Pf) = K ⊗ Pf`
    have hPUP : (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) * U *
        (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) =
        Matrix.kroneckerMap (· * ·) K Pf := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Pf, lcuAncillaProj, Matrix.vecMulVec_apply, lcuAncillaKet,
        Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have h1 : ∀ x : ι, ∑ y : LCUIndex n,
          (∑ p : ι, ∑ q : LCUIndex n,
            (if i = p then (1 : ℂ) else 0) * (starRingEnd ℂ (a k.1) * a q.1) * U (p, q) (x, y)) *
          ((if x = j then (1 : ℂ) else 0) * (starRingEnd ℂ (a y.1) * a l.1)) =
          if x = j then
            starRingEnd ℂ (a k.1) * a l.1 *
              ∑ q : LCUIndex n, ∑ y : LCUIndex n, a q.1 * U (i, q) (j, y) * starRingEnd ℂ (a y.1)
          else 0 := by
        intro x
        by_cases hxj : x = j
        · subst hxj
          simp only [↓reduceIte, one_mul]
          have hinner : ∀ y : LCUIndex n,
              ∑ p : ι, ∑ q : LCUIndex n,
                (if i = p then (1 : ℂ) else 0) * (starRingEnd ℂ (a k.1) * a q.1) * U (p, q) (x, y) =
              ∑ q : LCUIndex n, starRingEnd ℂ (a k.1) * a q.1 * U (i, q) (x, y) := by
            intro y
            rw [Finset.sum_eq_single i]
            · simp
            · intro p _ hpi; simp [Ne.symm hpi]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          simp_rw [hinner]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · simp [hxj]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte, hblock i j]
      ring
    have hPf_idem : Pf * Pf = Pf := by
      ext k l
      simp only [Matrix.mul_apply, Pf, lcuAncillaProj, Matrix.vecMulVec_apply, lcuAncillaKet,
        Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hfac : ∑ m : LCUIndex n,
          (starRingEnd ℂ (a k.1) * a m.1) * (starRingEnd ℂ (a m.1) * a l.1) =
          (starRingEnd ℂ (a k.1) * a l.1) * ∑ m : LCUIndex n, a m.1 * starRingEnd ℂ (a m.1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfac, hnorm_f, mul_one]
    have hPf_herm : Pfᴴ = Pf := by
      ext k l
      simp [Matrix.conjTranspose_apply, Pf, lcuAncillaProj, Matrix.vecMulVec_apply, Pi.star_apply,
        RCLike.star_def, mul_comm]
    have hPUP_adj : (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) * Uᴴ *
        (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) =
        Matrix.kroneckerMap (· * ·) Kᴴ Pf := by
      have hkron_adj : ∀ (X : Matrix ι ι ℂ) (Y : Matrix (LCUIndex n) (LCUIndex n) ℂ),
          (Matrix.kroneckerMap (· * ·) X Y)ᴴ = Matrix.kroneckerMap (· * ·) Xᴴ Yᴴ := fun X Y => by
        ext ⟨i, k⟩ ⟨j, l⟩
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      have h := congrArg Matrix.conjTranspose hPUP
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hkron_adj, hkron_adj,
        Matrix.conjTranspose_one, hPf_herm, ← Matrix.mul_assoc] at h
      exact h
    calc
      (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
          (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)
          = ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) * U *
              (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)) *
            (Matrix.kroneckerMap (· * ·) ρ Pf) *
            ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) * Uᴴ *
              (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)) := by
              have hρ_split : Matrix.kroneckerMap (· * ·) ρ Pf =
                  Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf *
                  Matrix.kroneckerMap (· * ·) ρ Pf *
                  Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                  Matrix.one_mul, Matrix.mul_one, hPf_idem, hPf_idem]
              conv_lhs => rw [hρ_split]
              simp only [Matrix.mul_assoc]
      _ = Matrix.kroneckerMap (· * ·) K Pf * Matrix.kroneckerMap (· * ·) ρ Pf *
          Matrix.kroneckerMap (· * ·) Kᴴ Pf := by rw [hPUP, hPUP_adj]
      _ = Matrix.kroneckerMap (· * ·) (K * ρ * Kᴴ) Pf := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPf_idem, hPf_idem]
  -- (2) Partial trace over ancilla
  have htr_Pf : Matrix.trace Pf = 1 := by
    simp only [Matrix.trace, Matrix.diag, Pf, lcuAncillaProj, Matrix.vecMulVec_apply,
      lcuAncillaKet, Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simpa [mul_comm] using hnorm_f
  have hptrace : ∀ i j : ι, ∑ k : LCUIndex n,
      ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
        (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) *
        (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)) (i, k) (j, k) =
      (K * ρ * Kᴴ) i j := by
    intro i j
    rw [hρOut_eq]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    have hsum : ∑ k : LCUIndex n, Pf k k = Matrix.trace Pf := rfl
    rw [hsum, htr_Pf, mul_one]
  -- (3) Failure probability & bounds
  have hPf_idem : Pf * Pf = Pf := by
    ext k l
    simp only [Matrix.mul_apply, Pf, lcuAncillaProj, Matrix.vecMulVec_apply, lcuAncillaKet,
      Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hfac : ∑ m : LCUIndex n,
        (starRingEnd ℂ (a k.1) * a m.1) * (starRingEnd ℂ (a m.1) * a l.1) =
        (starRingEnd ℂ (a k.1) * a l.1) * ∑ m : LCUIndex n, a m.1 * starRingEnd ℂ (a m.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfac, hnorm_f, mul_one]
  have htr_total : Matrix.trace (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) = 1 := by
    rw [Matrix.trace_mul_cycle, hU_unitary, Matrix.one_mul, Matrix.trace_kronecker, hρ.2, htr_Pf,
      mul_one]
  have htr_succ : Matrix.trace ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
      (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ)) = Matrix.trace (K * ρ * Kᴴ) := by
    have h1 : Matrix.trace ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
        (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ)) =
        Matrix.trace ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf) *
          (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ) *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf)) := by
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        hPf_idem]
      simp only [Matrix.mul_assoc]
    rw [h1, hρOut_eq, Matrix.trace_kronecker, htr_Pf, mul_one]
  have hfail : Matrix.trace ((Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (1 - Pf)) *
      (U * Matrix.kroneckerMap (· * ·) ρ Pf * Uᴴ)) = 1 - Matrix.trace (K * ρ * Kᴴ) := by
    have hsub : Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (1 - Pf) =
        1 - Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) Pf := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
    rw [hsub, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr_total, htr_succ]
  -- Bounds `0 ≤ (Tr(K * ρ * Kᴴ)).re ≤ 1`
  have hKρK_psd : (K * ρ * Kᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hρ.1.conjTranspose_mul_mul_same Kᴴ
  have hnonneg : 0 ≤ (Matrix.trace (K * ρ * Kᴴ)).re := by
    have h0 := hKρK_psd.trace_nonneg
    exact (Complex.le_def.mp h0).1
  have hle_one : (Matrix.trace (K * ρ * Kᴴ)).re ≤ 1 := by
    have hK_norm : ‖K‖ ≤ 1 := by
      dsimp only [K, lcuOp]
      calc
        ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            ((‖a k‖ ^ 2 : ℝ) : ℂ) • NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H)‖
            ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
                ‖((‖a k‖ ^ 2 : ℝ) : ℂ) •
                  NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hsc : ((‖a k‖ ^ 2 : ℝ) : ℂ) •
                  NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H) =
                  (‖a k‖ ^ 2 : ℝ) • NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H) := by
                ext i j; simp [Complex.real_smul]
              rw [hsc, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
              have hexp : NormedSpace.exp ((-Complex.I * (t : ℂ) * (k : ℂ)) • H) =
                  NormedSpace.exp ((-Complex.I * ((t * (k : ℝ) : ℝ) : ℂ)) • H) := by
                congr 2; push_cast; ring
              rw [hexp]
              have hle := l2_opNorm_matrixExp_hermitian_le_one hH (t * (k : ℝ))
              nlinarith [sq_nonneg ‖a k‖]
        _ = 1 := ha
    have hle := norm_trace_mul_le_of_isDensityMatrix (Kᴴ * K) hρ
    have htr_cyc : Matrix.trace (K * ρ * Kᴴ) = Matrix.trace (Kᴴ * K * ρ) := by
      rw [Matrix.trace_mul_cycle]
    calc
      (Matrix.trace (K * ρ * Kᴴ)).re ≤ ‖Matrix.trace (K * ρ * Kᴴ)‖ := Complex.re_le_norm _
      _ = ‖Matrix.trace (Kᴴ * K * ρ)‖ := by rw [htr_cyc]
      _ ≤ ‖Kᴴ * K‖ := hle
      _ ≤ ‖Kᴴ‖ * ‖K‖ := norm_mul_le _ _
      _ = ‖K‖ * ‖K‖ := by
            have hKstar : ‖Kᴴ‖ = ‖K‖ := by
              change ‖star K‖ = ‖K‖
              exact norm_star K
            rw [hKstar]
      _ ≤ 1 * 1 := mul_le_mul hK_norm hK_norm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨hblock, hptrace, hfail, hnonneg, hle_one⟩

end LCUOperators

section SmallAncillaLCU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealSmall : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Local `NormedAlgebra ℚ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRatSmall : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)

/-- Local `NormedAlgebra ℝ` instance on 2-qubit matrices `Matrix (Bool × Bool) (Bool × Bool) ℂ`. -/
noncomputable local instance instL2OpNormedAlgebraRealTwoQubit :
    NormedAlgebra ℝ (Matrix (Bool × Bool) (Bool × Bool) ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- First 2-qubit Givens rotation `R₁(θ)` acting in the `(|00⟩, |01⟩)` plane of `Bool × Bool`
(qubit `A` first, qubit `B` second, `false = |0⟩`, `true = |1⟩`). -/
public noncomputable def twoQubitRot1 (θ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (false, false), (false, false) => Real.cos θ
    | (false, true), (false, false) => Real.sin θ
    | (false, false), (false, true) => -Real.sin θ
    | (false, true), (false, true) => Real.cos θ
    | (true, false), (true, false) => 1
    | (true, true), (true, true) => 1
    | _, _ => 0

/-- Second 2-qubit Givens rotation `R₂(φ)` acting in the `(|10⟩, |01⟩)` plane of `Bool × Bool`. -/
public noncomputable def twoQubitRot2 (φ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (false, false), (false, false) => 1
    | (true, false), (true, false) => Real.cos φ
    | (false, true), (true, false) => -Real.sin φ
    | (true, false), (false, true) => Real.sin φ
    | (false, true), (false, true) => Real.cos φ
    | (true, true), (true, true) => 1
    | _, _ => 0

/-- Controlled-`H` projector `|0⟩⟨0|_A ⊗ I_B` on two ancilla qubits `Bool × Bool`. -/
public def twoQubitCtrlProj : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal (fun p : Bool × Bool => if p.1 = false then (1 : ℂ) else 0)

/-- `twoQubitCtrlProj` is an orthogonal projector (hence Hermitian with `‖·‖ ≤ 1`). -/
public theorem isOrthogonalProjector_twoQubitCtrlProj :
    IsOrthogonalProjector twoQubitCtrlProj := by
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, twoQubitCtrlProj, Matrix.diagonal_apply]
    by_cases hpq : q = p
    · subst hpq; split_ifs <;> simp
    · simp [hpq, Ne.symm hpq]
  · ext p q
    simp only [Matrix.mul_apply, twoQubitCtrlProj, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p]
      · split_ifs <;> simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    · simp [hpq]

/-- `twoQubitRot1 θ` is unitary for every `θ : ℝ`. -/
public theorem twoQubitRot1_mem_unitaryGroup (θ : ℝ) :
    twoQubitRot1 θ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcos : starRingEnd ℂ (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [Matrix.mul_apply, twoQubitRot1, Fintype.sum_prod_type, RCLike.star_def, hcos, hsin]
  · linear_combination Complex.sin_sq_add_cos_sq (θ : ℂ)
  · ring
  · ring
  · linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)

/-- `twoQubitRot2 φ` is unitary for every `φ : ℝ`. -/
public theorem twoQubitRot2_mem_unitaryGroup (φ : ℝ) :
    twoQubitRot2 φ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcos : starRingEnd ℂ (Complex.cos (φ : ℂ)) = Complex.cos (φ : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (φ : ℂ)) = Complex.sin (φ : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [Matrix.mul_apply, twoQubitRot2, Fintype.sum_prod_type, RCLike.star_def, hcos, hsin]
  · linear_combination Complex.sin_sq_add_cos_sq (φ : ℂ)
  · ring
  · ring
  · linear_combination Complex.cos_sq_add_sin_sq (φ : ℂ)

/-- Post-selected 1-qubit (`A`) block `⟨0|_B (R₂(φ) R₁(θ)) |0⟩_B` on `Bool`. -/
private noncomputable def twoQubitStepBlock (θ φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a₁ a₂ => ((twoQubitRot2 φ * twoQubitRot1 θ) (a₁, false) (a₂, false))

private lemma twoQubitStepBlock_apply (θ φ : ℝ) :
    twoQubitStepBlock θ φ false false = Real.cos θ ∧
    twoQubitStepBlock θ φ true false = Real.sin θ * Real.sin φ ∧
    twoQubitStepBlock θ φ false true = 0 ∧
    twoQubitStepBlock θ φ true true = Real.cos φ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [twoQubitStepBlock, Matrix.mul_apply, twoQubitRot1, twoQubitRot2,
      Fintype.sum_prod_type]
  ring

/-- **Lemma 8** (`\label{LCUsmallAncilla}`, `main.tex:343-346`, Costa et al. 2022 sequential LCU):
The exact LCU Kraus operator `K = ∑_{k=-n}^n |a_k|² e^{-i t k H}` of Lemma 7 can be implemented
using only two ancilla qubits (`Bool × Bool`), `2n` controlled-`H` evolutions
`exp(-i t (H ⊗ |0⟩⟨0|_A ⊗ I_B))` plus one shift `exp(i t n H)` (total Hamiltonian evolution time
`3 n |t|`), and `2n + 1` elementary 2-qubit unitaries `W_k = R₂(φ_k) R₁(θ_k)` with intermediate
measurements/resets of ancilla qubit `B` to `|0⟩_B`. -/
public theorem lemma_LCUsmallAncilla (n : ℕ) (a : ℤ → ℂ)
    (ha : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 = 1)
    (H : Matrix ι ι ℂ) (t : ℝ) :
    ∃ (θ φ : Fin (2 * n + 1) → ℝ),
      let W : Fin (2 * n + 1) → Matrix (Bool × Bool) (Bool × Bool) ℂ :=
        fun k => twoQubitRot2 (φ k) * twoQubitRot1 (θ k)
      -- Each step unitary `W k` is unitary on the 2-qubit ancilla space `Bool × Bool`
      (∀ k, W k ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) ∧
      -- The sequential Kraus operator on `ι × Bool` obtained by interleaving
      -- `I ⊗ ⟨0|_B W_k |0⟩_B` and `exp(-i t (H ⊗ |0⟩⟨0|_A))` (`2n` times), followed by
      -- `exp(i t n H)` on the system, equals `lcuOp n a t H` in the `(A = true ← A = false)` block:
      let Ustep : Matrix (ι × Bool) (ι × Bool) ℂ :=
        NormedSpace.exp ((-Complex.I * (t : ℂ)) •
          Matrix.kroneckerMap (· * ·) H
            (Matrix.diagonal (fun b : Bool => if b = false then (1 : ℂ) else 0)))
      let stepMat : Fin (2 * n + 1) → Matrix (ι × Bool) (ι × Bool) ℂ :=
        fun k => Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ)
          (Matrix.of fun a₁ a₂ => (W k) (a₁, false) (a₂, false))
      let totalKraus : Matrix (ι × Bool) (ι × Bool) ℂ :=
        (List.finRange (2 * n + 1)).foldl
          (fun acc k =>
            if k.1 = 0 then stepMat k * acc
            else stepMat k * Ustep * acc) 1
      ∀ i j : ι,
        (NormedSpace.exp ((Complex.I * (t : ℂ) * (n : ℂ)) • H) *
          Matrix.of (fun r c => totalKraus (r, true) (c, false))) i j =
        lcuOp n a t H i j := by
  -- Nonnegative weights `c j = ‖a (j - n)‖²` for `j ∈ {0, ..., 2n}` summing to `1`
  let M : ℕ := 2 * n
  let c : ℕ → ℝ := fun j => if j ≤ M then ‖a ((j : ℤ) - (n : ℤ))‖ ^ 2 else 0
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j => by dsimp only [c]; split_ifs <;> positivity
  have hc_sum : ∑ j ∈ Finset.range (M + 1), c j = 1 := by
    have hbij : ∑ j ∈ Finset.range (M + 1), c j = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖a k‖ ^ 2 := by
      refine Finset.sum_nbij (fun j => (j : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨(k + n).toNat, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]; omega
        · dsimp only; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        have hle : j ≤ M := by omega
        simp [c, hle]
    rw [hbij, ha]
  -- Partial sums `S k = ∑_{j < k} c j` and tails `T k = ∑_{j = k}^M c j = 1 - S k`
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, c j
  let T : ℕ → ℝ := fun k => 1 - S k
  have hS_zero : S 0 = 0 := by simp [S]
  have hS_succ : ∀ k, S (k + 1) = S k + c k := fun k => Finset.sum_range_succ c k
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ => hc_nonneg j
  have hS_mono : ∀ {a b}, a ≤ b → S a ≤ S b := fun hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => hc_nonneg _
  have hS_end : S (M + 1) = 1 := hc_sum
  have hT_zero : T 0 = 1 := by simp [T, hS_zero]
  have hT_end : T (M + 1) = 0 := by simp [T, hS_end]
  have hT_nonneg : ∀ k ≤ M + 1, 0 ≤ T k := fun k hk => by
    dsimp only [T]; linarith [hS_mono hk, hS_end]
  have hT_step : ∀ k, T k = c k + T (k + 1) := fun k => by dsimp only [T]; rw [hS_succ]; ring
  -- Choose angles `θ k, φ k ∈ [0, π/2]` via `arccos`
  let θ : Fin (M + 1) → ℝ := fun k =>
    if T k.1 = 0 then 0 else Real.arccos (Real.sqrt (T (k.1 + 1) / T k.1))
  let φ : Fin (M + 1) → ℝ := fun k =>
    if S (k.1 + 1) = 0 then 0 else Real.arccos (Real.sqrt (S k.1 / S (k.1 + 1)))
  have htrig_θ : ∀ k : Fin (M + 1),
      Real.cos (θ k) = (if T k.1 = 0 then 1 else Real.sqrt (T (k.1 + 1) / T k.1)) ∧
      Real.sin (θ k) = (if T k.1 = 0 then 0 else Real.sqrt (c k.1 / T k.1)) := by
    intro k
    dsimp only [θ]
    split_ifs with hT0
    · simp
    · have hTk_pos : 0 < T k.1 := lt_of_le_of_ne (hT_nonneg k.1 (by omega)) (Ne.symm hT0)
      have hT1_nn : 0 ≤ T (k.1 + 1) := hT_nonneg (k.1 + 1) (by omega)
      have hdiv_le : T (k.1 + 1) / T k.1 ≤ 1 := by
        rw [div_le_one hTk_pos]; linarith [hT_step k.1, hc_nonneg k.1]
      have hsqrt_le : Real.sqrt (T (k.1 + 1) / T k.1) ≤ 1 :=
        Real.sqrt_le_one.mpr hdiv_le
      have hsqrt_nn : 0 ≤ Real.sqrt (T (k.1 + 1) / T k.1) := Real.sqrt_nonneg _
      refine ⟨Real.cos_arccos (by linarith) hsqrt_le, ?_⟩
      rw [Real.sin_arccos, Real.sq_sqrt (div_nonneg hT1_nn (le_of_lt hTk_pos))]
      congr 1
      have hsub : 1 - T (k.1 + 1) / T k.1 = c k.1 / T k.1 := by
        field_simp [ne_of_gt hTk_pos]; linarith [hT_step k.1]
      rw [hsub]
  have htrig_φ : ∀ k : Fin (M + 1),
      Real.cos (φ k) = (if S (k.1 + 1) = 0 then 1 else Real.sqrt (S k.1 / S (k.1 + 1))) ∧
      Real.sin (φ k) = (if S (k.1 + 1) = 0 then 0 else Real.sqrt (c k.1 / S (k.1 + 1))) := by
    intro k
    dsimp only [φ]
    split_ifs with hS0
    · simp
    · have hS1_pos : 0 < S (k.1 + 1) := lt_of_le_of_ne (hS_nonneg (k.1 + 1)) (Ne.symm hS0)
      have hSk_nn : 0 ≤ S k.1 := hS_nonneg k.1
      have hdiv_le : S k.1 / S (k.1 + 1) ≤ 1 := by
        rw [div_le_one hS1_pos]; linarith [hS_succ k.1, hc_nonneg k.1]
      have hsqrt_le : Real.sqrt (S k.1 / S (k.1 + 1)) ≤ 1 := Real.sqrt_le_one.mpr hdiv_le
      have hsqrt_nn : 0 ≤ Real.sqrt (S k.1 / S (k.1 + 1)) := Real.sqrt_nonneg _
      refine ⟨Real.cos_arccos (by linarith) hsqrt_le, ?_⟩
      rw [Real.sin_arccos, Real.sq_sqrt (div_nonneg hSk_nn (le_of_lt hS1_pos))]
      congr 1
      have hsub : 1 - S k.1 / S (k.1 + 1) = c k.1 / S (k.1 + 1) := by
        rw [one_sub_div (ne_of_gt hS1_pos), hS_succ k.1]; ring
      rw [hsub]
  refine ⟨θ, φ, ?_, ?_⟩
  · intro k
    exact Submonoid.mul_mem _ (twoQubitRot2_mem_unitaryGroup (φ k))
      (twoQubitRot1_mem_unitaryGroup (θ k))
  · -- Prove the exact inductive invariant on prefix `r ≤ M + 1` of `List.finRange (M + 1)`
    let W : Fin (M + 1) → Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      fun k => twoQubitRot2 (φ k) * twoQubitRot1 (θ k)
    let Ustep : Matrix (ι × Bool) (ι × Bool) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        Matrix.kroneckerMap (· * ·) H
          (Matrix.diagonal (fun b : Bool => if b = false then (1 : ℂ) else 0)))
    let stepMat : Fin (M + 1) → Matrix (ι × Bool) (ι × Bool) ℂ :=
      fun k => Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (twoQubitStepBlock (θ k) (φ k))
    let U0 : Matrix ι ι ℂ := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
    have hUstep_eq : Ustep = Matrix.of fun (i, a) (j, b) =>
        if a = b then (if a = false then U0 i j else (1 : Matrix ι ι ℂ) i j) else 0 := by
      have hdiag : (-Complex.I * (t : ℂ)) • Matrix.kroneckerMap (· * ·) H
            (Matrix.diagonal (fun b : Bool => if b = false then (1 : ℂ) else 0)) =
          Matrix.kroneckerMap (· * ·) H
            (Matrix.diagonal (fun b : Bool => if b = false then -Complex.I * (t : ℂ) else 0)) := by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
      dsimp only [Ustep]
      rw [hdiag, matrixExp_kronecker_diagonal]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · rfl
      · simp
      · rfl
    -- Action of `stepMat k` and `Ustep` on column `(_, false)`
    let prefixKraus : (r : ℕ) → Matrix (ι × Bool) (ι × Bool) ℂ := fun r =>
      ((List.finRange (M + 1)).take r).foldl
        (fun acc k => if k.1 = 0 then stepMat k * acc else stepMat k * Ustep * acc) 1
    have hinv : ∀ r : ℕ, (hr : r ≤ M + 1) → 1 ≤ r →
        (∀ i j : ι, prefixKraus r (i, false) (j, false) =
          (Real.sqrt (T r) : ℂ) * (U0 ^ (r - 1)) i j) ∧
        (∀ i j : ι, prefixKraus r (i, true) (j, false) =
          (if S r = 0 then 0 else ((1 / Real.sqrt (S r) : ℝ) : ℂ)) *
            (∑ m ∈ Finset.range r, ((c m : ℝ) : ℂ) • (U0 ^ m)) i j) := by
      intro r hr hr1
      induction r with
      | zero => omega
      | succ r ih =>
        have htake : (List.finRange (M + 1)).take (r + 1) =
            (List.finRange (M + 1)).take r ++ [⟨r, by omega⟩] := by
          have hlen : r < (List.finRange (M + 1)).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlen]
          simp
        let k : Fin (M + 1) := ⟨r, by omega⟩
        have hstep_apply : ∀ (X : Matrix (ι × Bool) (ι × Bool) ℂ) (i j : ι),
            (stepMat k * X) (i, false) (j, false) =
              (Real.cos (θ k) : ℂ) * X (i, false) (j, false) ∧
            (stepMat k * X) (i, true) (j, false) =
              ((Real.sin (θ k) * Real.sin (φ k) : ℝ) : ℂ) * X (i, false) (j, false) +
              (Real.cos (φ k) : ℂ) * X (i, true) (j, false) := by
          intro X i j
          have hb := twoQubitStepBlock_apply (θ k) (φ k)
          constructor
          · simp only [stepMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Fintype.sum_bool]
            rw [Finset.sum_eq_single i]
            · simp [hb.1, hb.2.2.1]
            · intro x _ hxi; simp [Ne.symm hxi]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · simp only [stepMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Fintype.sum_bool]
            rw [Finset.sum_eq_single i]
            · simp [hb.2.1, hb.2.2.2, Complex.ofReal_mul]; ring
            · intro x _ hxi; simp [Ne.symm hxi]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        by_cases hr0 : r = 0
        · subst hr0
          have hpk : prefixKraus 1 = stepMat k * 1 := by
            dsimp only [prefixKraus]
            rw [htake, List.take_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
            simp [k]
          rw [hpk]
          have h1 := htrig_θ k
          have h2 := htrig_φ k
          have hT0_ne : T 0 ≠ 0 := by rw [hT_zero]; norm_num
          constructor
          · intro i j
            rw [(hstep_apply 1 i j).1, h1.1]
            dsimp only [k]
            rw [ite_eq_right_iff.mpr (fun h => (hT0_ne h).elim), hT_zero, div_one]
            simp [Matrix.one_apply]
          · intro i j
            rw [(hstep_apply 1 i j).2, h1.2, h2.2]
            dsimp only [k]
            rw [ite_eq_right_iff.mpr (fun h => (hT0_ne h).elim), hT_zero, div_one]
            simp only [Matrix.one_apply, Prod.mk.injEq, Bool.true_eq_false, and_false, ↓reduceIte,
              mul_zero, add_zero]
            have hS1 : S 1 = c 0 := by rw [hS_succ, hS_zero, zero_add]
            rw [hS1]
            by_cases hc0 : c 0 = 0
            · simp [hc0]
            · rw [ite_eq_right_iff.mpr (fun h => (hc0 h).elim),
                ite_eq_right_iff.mpr (fun h => (hc0 h).elim)]
              have hpos : 0 < c 0 := lt_of_le_of_ne (hc_nonneg 0) (Ne.symm hc0)
              have hval : Real.sqrt (c 0) * Real.sqrt (c 0 / c 0) =
                (1 / Real.sqrt (c 0)) * c 0 := by
                rw [div_self hc0, Real.sqrt_one, mul_one, one_div, inv_mul_eq_div]
                symm
                rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hpos)),
                  Real.mul_self_sqrt (le_of_lt hpos)]
              have hcast : ((Real.sqrt (c 0) * Real.sqrt (c 0 / c 0) : ℝ) : ℂ) =
                  ((1 / Real.sqrt (c 0) : ℝ) : ℂ) * ((c 0 : ℝ) : ℂ) := by
                exact_mod_cast hval
              rw [hcast, Finset.sum_range_one, pow_zero, Matrix.smul_apply, smul_eq_mul,
                Matrix.one_apply, mul_assoc]
              by_cases hij : i = j <;> simp [hij]
        · have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
          have ih' := ih (by omega) hr_pos
          have hpk : prefixKraus (r + 1) = stepMat k * (Ustep * prefixKraus r) := by
            dsimp only [prefixKraus]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp only [hr0, ↓reduceIte, Matrix.mul_assoc]
            rfl
          rw [hpk]
          have hU_apply : ∀ i j : ι,
              (Ustep * prefixKraus r) (i, false) (j, false) =
                (Real.sqrt (T r) : ℂ) * (U0 ^ r) i j ∧
              (Ustep * prefixKraus r) (i, true) (j, false) =
                prefixKraus r (i, true) (j, false) := by
            intro i j
            constructor
            · rw [hUstep_eq]
              simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
                Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add]
              simp_rw [ih'.1]
              have hpull : ∑ x : ι, U0 i x * ((Real.sqrt (T r) : ℂ) * (U0 ^ (r - 1)) x j) =
                  (Real.sqrt (T r) : ℂ) * ∑ x : ι, U0 i x * (U0 ^ (r - 1)) x j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hpull]
              congr 1
              have hpow : U0 * U0 ^ (r - 1) = U0 ^ r := by
                rw [← pow_succ', Nat.sub_add_cancel hr_pos]
              rw [← hpow, Matrix.mul_apply]
            · rw [hUstep_eq]
              simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
                Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero]
              rw [Finset.sum_eq_single i]
              · simp
              · intro x _ hxi; simp [Ne.symm hxi]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
          have h1 := htrig_θ k
          have h2 := htrig_φ k
          constructor
          · intro i j
            rw [(hstep_apply _ i j).1, (hU_apply i j).1, h1.1, Nat.add_sub_cancel]
            dsimp only [k]
            by_cases hTr : T r = 0
            · have hT1 : T (r + 1) = 0 := by
                have hle := hT_nonneg (r + 1) (by omega)
                have hcr := hc_nonneg r
                linarith [hT_step r]
              simp [hTr, hT1]
            · rw [ite_eq_right_iff.mpr (fun h => (hTr h).elim), ← mul_assoc]
              have hTr_pos : 0 < T r := lt_of_le_of_ne (hT_nonneg r (by omega)) (Ne.symm hTr)
              have hT1_nn : 0 ≤ T (r + 1) := hT_nonneg (r + 1) (by omega)
              have hprod : Real.sqrt (T (r + 1) / T r) * Real.sqrt (T r) =
                Real.sqrt (T (r + 1)) := by
                rw [← Real.sqrt_mul (div_nonneg hT1_nn (le_of_lt hTr_pos)),
                  div_mul_cancel₀ _ (ne_of_gt hTr_pos)]
              congr 1
              exact_mod_cast hprod
          · intro i j
            rw [(hstep_apply _ i j).2, (hU_apply i j).1, (hU_apply i j).2, ih'.2 i j, h1.2, h2.2,
              h2.1]
            dsimp only [k]
            rw [Finset.sum_range_succ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases hS1 : S (r + 1) = 0
            · have hSr : S r = 0 := le_antisymm (by linarith [hS_succ r, hc_nonneg r]) (hS_nonneg r)
              have hcr : c r = 0 := by linarith [hS_succ r]
              simp [hS1, hSr, hcr]
            · rw [ite_eq_right_iff.mpr (fun h => (hS1 h).elim),
                ite_eq_right_iff.mpr (fun h => (hS1 h).elim),
                ite_eq_right_iff.mpr (fun h => (hS1 h).elim), mul_add]
              have hS1_pos : 0 < S (r + 1) := lt_of_le_of_ne (hS_nonneg (r + 1)) (Ne.symm hS1)
              have hterm1 : (((if T r = 0 then (0 : ℝ) else Real.sqrt (c r / T r)) *
                  Real.sqrt (c r / S (r + 1)) : ℝ) : ℂ) * ((Real.sqrt (T r) : ℂ) * (U0 ^ r) i j) =
                  ((1 / Real.sqrt (S (r + 1)) : ℝ) : ℂ) * (((c r : ℝ) : ℂ) * (U0 ^ r) i j) := by
                by_cases hTr : T r = 0
                · have hcr : c r = 0 := by
                    have hle := hT_nonneg (r + 1) (by omega)
                    have hnn := hc_nonneg r
                    linarith [hT_step r]
                  simp [hTr, hcr]
                · rw [ite_eq_right_iff.mpr (fun h => (hTr h).elim)]
                  have hTr_pos : 0 < T r := lt_of_le_of_ne (hT_nonneg r (by omega)) (Ne.symm hTr)
                  have hcr_nn : 0 ≤ c r := hc_nonneg r
                  have halg : Real.sqrt (c r / T r) * Real.sqrt (c r / S (r +
                    1)) * Real.sqrt (T r) =
                      (1 / Real.sqrt (S (r + 1))) * c r := by
                    rw [mul_right_comm, ← Real.sqrt_mul (div_nonneg hcr_nn (le_of_lt hTr_pos)),
                      div_mul_cancel₀ _ (ne_of_gt hTr_pos), Real.sqrt_div hcr_nn,
                      ← mul_div_assoc, Real.mul_self_sqrt hcr_nn, one_div, inv_mul_eq_div]
                  have hcast : (((Real.sqrt (c r / T r) * Real.sqrt (c r / S (r + 1)) : ℝ) : ℂ)) *
                      (Real.sqrt (T r) : ℂ) =
                        ((1 / Real.sqrt (S (r + 1)) : ℝ) : ℂ) * (c r : ℂ) := by
                    exact_mod_cast halg
                  calc
                    (((Real.sqrt (c r / T r) * Real.sqrt (c r / S (r + 1)) : ℝ) : ℂ)) *
                        ((Real.sqrt (T r) : ℂ) * (U0 ^ r) i j)
                        = ((((Real.sqrt (c r / T r) * Real.sqrt (c r / S (r + 1)) : ℝ) : ℂ)) *
                            (Real.sqrt (T r) : ℂ)) * (U0 ^ r) i j := by ring
                    _ = _ := by rw [hcast, mul_assoc]
              have hterm2 : (Real.sqrt (S r / S (r + 1)) : ℂ) *
                  ((if S r = 0 then (0 : ℂ) else ((1 / Real.sqrt (S r) : ℝ) : ℂ)) *
                    (∑ x ∈ Finset.range r, ((c x : ℝ) : ℂ) • U0 ^ x) i j) =
                  ((1 / Real.sqrt (S (r + 1)) : ℝ) : ℂ) *
                    (∑ x ∈ Finset.range r, ((c x : ℝ) : ℂ) • U0 ^ x) i j := by
                by_cases hSr : S r = 0
                · have hcz : ∀ x ∈ Finset.range r, c x = 0 := by
                    intro x hx
                    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hc_nonneg m).mp hSr x hx
                  have hsum_mat : (∑ x ∈ Finset.range r, ((c x : ℝ) : ℂ) • U0 ^ x) = 0 :=
                    Finset.sum_eq_zero fun x hx => by simp [hcz x hx]
                  rw [hsum_mat]
                  simp [hSr]
                · rw [ite_eq_right_iff.mpr (fun h => (hSr h).elim), ← mul_assoc]
                  have hSr_pos : 0 < S r := lt_of_le_of_ne (hS_nonneg r) (Ne.symm hSr)
                  have halg : Real.sqrt (S r / S (r + 1)) * (1 / Real.sqrt (S r)) =
                      1 / Real.sqrt (S (r + 1)) := by
                    rw [Real.sqrt_div (le_of_lt hSr_pos)]
                    field_simp [ne_of_gt (Real.sqrt_pos.mpr hSr_pos),
                      ne_of_gt (Real.sqrt_pos.mpr hS1_pos)]
                  congr 1
                  exact_mod_cast halg
              rw [hterm1, hterm2, add_comm]
    -- Apply `hinv` at `r = M + 1` where `S (M + 1) = 1`
    have hfinal := (hinv (M + 1) (le_refl _) (by omega)).2
    have htake_all : (List.finRange (M + 1)).take (M + 1) = List.finRange (M + 1) := by
      rw [List.take_of_length_le]; simp
    dsimp only
    intro i j
    have hentry : ∀ r c' : ι, prefixKraus (M + 1) (r, true) (c', false) =
        (∑ m ∈ Finset.range (M + 1), ((c m : ℝ) : ℂ) • (U0 ^ m)) r c' := by
      intro r c'
      have h := hfinal r c'
      rw [hS_end] at h
      simpa using h
    have hmat : Matrix.of (fun r c' =>
        ((List.finRange (M + 1)).foldl
          (fun acc (k : Fin (M + 1)) =>
            if k.1 = 0 then stepMat k * acc else stepMat k * Ustep * acc)
          (1 : Matrix (ι × Bool) (ι × Bool) ℂ))
          (r, true) (c', false)) =
        ∑ m ∈ Finset.range (M + 1), ((c m : ℝ) : ℂ) • (U0 ^ m) := by
      ext r c'
      have h := hentry r c'
      dsimp only [prefixKraus] at h
      rw [htake_all] at h
      exact h
    change (NormedSpace.exp ((Complex.I * (t : ℂ) * (n : ℂ)) • H) *
        Matrix.of (fun r c' =>
          ((List.finRange (M + 1)).foldl
            (fun acc (k : Fin (M + 1)) =>
              if k.1 = 0 then stepMat k * acc else stepMat k * Ustep * acc)
            (1 : Matrix (ι × Bool) (ι × Bool) ℂ))
            (r, true) (c', false))) i j = lcuOp n a t H i j
    rw [hmat, Matrix.mul_sum]
    have hterm : ∀ m ∈ Finset.range (M + 1),
        NormedSpace.exp ((Complex.I * (t : ℂ) * (n : ℂ)) • H) * (((c m : ℝ) : ℂ) • U0 ^ m) =
          ((c m : ℝ) : ℂ) • NormedSpace.exp ((-Complex.I * (t : ℂ) * (((m : ℤ) -
            (n : ℤ)) : ℂ)) • H) := by
      intro m _
      rw [Matrix.mul_smul]
      congr 1
      have hpow_exp : U0 ^ m = NormedSpace.exp (((m : ℂ) * (-Complex.I * (t : ℂ))) • H) := by
        dsimp only [U0]
        rw [← NormedSpace.exp_nsmul]
        congr 1
        ext r c
        simp [nsmul_eq_mul]
        ring
      rw [hpow_exp]
      have hcomm : Commute ((Complex.I * (t : ℂ) * (n : ℂ)) • H)
          (((m : ℂ) * (-Complex.I * (t : ℂ))) • H) := by
        simp [Commute, SemiconjBy, smul_smul, mul_comm]
      rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
      congr 2; push_cast; ring
    have hsum_eq : ∑ m ∈ Finset.range (M + 1),
        NormedSpace.exp ((Complex.I * (t : ℂ) * (n : ℂ)) • H) * (((c m : ℝ) : ℂ) • U0 ^ m) =
        lcuOp n a t H := by
      rw [Finset.sum_congr rfl hterm]
      dsimp only [lcuOp]
      refine Finset.sum_nbij (fun m => (m : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨(k + n).toNat, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]; omega
        · dsimp only; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        have hle : m ≤ M := by omega
        simp [c, hle]
    rw [hsum_eq]

end SmallAncillaLCU

end Papers.arxiv_2406_03972
