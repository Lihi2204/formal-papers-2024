module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06321.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Algebraic Scope, Global Existence of Minimizers, and Gauge Non-Uniqueness

This module formalizes the foundational structural results for core-conditioned regularized matrix
tri-factorization (`arXiv:2409.06321`):

1. **Algebraic Scope**: Exact representability in `modelClass m n r` coincides with `A.rank ≤ r`;
   in particular, every matrix of rank `s ≤ r` admits a tri-factorization `A = P * D * Q`, whereas
   no matrix of rank `s > r` lies in `modelClass m n r`.
2. **Existence of Minimizers**: Under `IsCoerciveReg R`, the full-data objective `mainObjective`
   and the weighted objective `weightedObjectiveEReal` are proper, lower semicontinuous, and have
   bounded sublevels, hence attain global minimizers. Existence also holds for the explicit
   quadratic objective both unconstrained and constrained to `coreAdmissibleSet r δ M`.
3. **Gauge Invariance and Non-Uniqueness**: Invertible gauge transformations `(S, T)` leave the
   tri-factor product invariant, orthogonal/unitary gauge transformations preserve Frobenius norms
   and hence `quadraticObjective`, and for `1 ≤ r` every matrix in `modelClass m n r` admits
   infinitely many representing factor triples `(P, D, Q)`.

## Main declarations

* `Papers.arxiv_2409_06321.rank_mul_three_le`,
  `Papers.arxiv_2409_06321.mem_modelClass_iff_rank_le`,
  `Papers.arxiv_2409_06321.modelClass_eq_setOf_rank_le`,
  `Papers.arxiv_2409_06321.exists_triFactor_of_rank_eq_of_le`,
  `Papers.arxiv_2409_06321.not_mem_modelClass_of_lt_rank`,
  `Papers.arxiv_2409_06321.exists_rank_eq_not_mem_modelClass`.
* `Papers.arxiv_2409_06321.lowerSemicontinuous_mainObjective`,
  `Papers.arxiv_2409_06321.hasBoundedSublevels_mainObjective`,
  `Papers.arxiv_2409_06321.isProperEReal_mainObjective`,
  `Papers.arxiv_2409_06321.exists_global_minimizer_mainObjective`,
  `Papers.arxiv_2409_06321.exists_global_minimizer_quadraticObjective`,
  `Papers.arxiv_2409_06321.exists_constrained_minimizer_quadraticObjective`,
  `Papers.arxiv_2409_06321.exists_global_minimizer_weightedObjective`.
* `Papers.arxiv_2409_06321.gauge_transform_eq`,
  `Papers.arxiv_2409_06321.gauge_transform_gl_eq`,
  `Papers.arxiv_2409_06321.quadraticObjective_unitary_gauge`,
  `Papers.arxiv_2409_06321.infinite_factor_triples_of_mem_modelClass`.

## Source correspondence

Corresponds to `preprint.tex`, Sections 2.1–2.3:

* Section 2.1 (Algebraic Scope): Proposition 1 (`Exact representability at sufficient rank`,
  `preprint.tex:239-255`).
* Section 2.2 (Existence of Minimizers): Assumption 1 (`Coercive regularization`,
  `preprint.tex:263-272`) and Proposition 2 (`Existence of a global minimizer`,
  `preprint.tex:274-290`), together with the core-constrained and weighted extensions.
* Section 2.3 (Non-Uniqueness and Identifiability): `\label{eq:gauge_transform}` and factor
  non-uniqueness (`preprint.tex:294-307`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology

/-! ### Algebraic Scope and Exact Representability -/

section AlgebraicScope

/-- Any tri-factor product `P * D * Q` with inner dimension `r` has rank at most `r`. -/
theorem rank_mul_three_le {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    (P * D * Q).rank ≤ r := by
  calc (P * D * Q).rank ≤ (P * D).rank := Matrix.rank_mul_le_left (P * D) Q
    _ ≤ D.rank := Matrix.rank_mul_le_right P D
    _ ≤ r := D.rank_le_width

/-- A real `m × n` matrix lies in the rank-`r` tri-factorized model class if and only if its
matrix rank is at most `r`. -/
theorem mem_modelClass_iff_rank_le {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ modelClass m n r ↔ A.rank ≤ r := by
  rw [mem_modelClass_iff]
  constructor
  · rintro ⟨P, D, Q, rfl⟩
    exact rank_mul_three_le P D Q
  · intro hAr
    let V : Submodule ℝ (Fin m → ℝ) := LinearMap.range A.mulVecLin
    let k : ℕ := Module.finrank ℝ V
    have hk_eq : k = A.rank := rfl
    have hkr : k ≤ r := hk_eq ▸ hAr
    let b : Module.Basis (Fin k) ℝ V := Module.finBasis ℝ V
    have hcol : ∀ j : Fin n, A.col j ∈ V := fun j ↦
      ⟨Pi.single j 1, by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    let P : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i l ↦
      if hl : (l : ℕ) < k then (b ⟨l, hl⟩ : Fin m → ℝ) i else 0
    let Q : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun l j ↦
      if hl : (l : ℕ) < k then b.repr ⟨A.col j, hcol j⟩ ⟨l, hl⟩ else 0
    refine ⟨P, 1, Q, ?_⟩
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply]
    have hterm :
        ∀ l : Fin r,
          (if hl : (l : ℕ) < k then (b ⟨l, hl⟩ : Fin m → ℝ) i else 0) *
            (if hl : (l : ℕ) < k then b.repr ⟨A.col j, hcol j⟩ ⟨l, hl⟩ else 0) =
            if hl : (l : ℕ) < k then
              b.repr ⟨A.col j, hcol j⟩ ⟨l, hl⟩ * (b ⟨l, hl⟩ : Fin m → ℝ) i
            else 0 := by
      intro l
      by_cases hl : (l : ℕ) < k
      · simp [hl, mul_comm]
      · simp [hl]
    simp_rw [hterm]
    have hsum_eq :
        (∑ l : Fin r,
          if hl : (l : ℕ) < k then
            b.repr ⟨A.col j, hcol j⟩ ⟨l, hl⟩ * (b ⟨l, hl⟩ : Fin m → ℝ) i
          else 0) =
          ∑ t : Fin k, b.repr ⟨A.col j, hcol j⟩ t * (b t : Fin m → ℝ) i := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hkr))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [Fin.val_castLE, t.isLt, ↓reduceDIte]
        · intro a _ c _ hac
          exact Fin.castLE_injective hkr hac
      · intro l _ hl_not
        have hge : ¬ (l : ℕ) < k := fun hlt ↦ hl_not <|
          Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hge]
    rw [hsum_eq]
    have hrepr :
        ∑ t : Fin k, b.repr ⟨A.col j, hcol j⟩ t • b t = ⟨A.col j, hcol j⟩ :=
      b.sum_repr ⟨A.col j, hcol j⟩
    have hcoord := congrArg (fun v : V ↦ (v : Fin m → ℝ) i) hrepr
    rw [Submodule.coe_sum] at hcoord
    simp only [Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    exact hcoord.symm

/-- Set-theoretic equality identifying `modelClass m n r` with matrices of rank at most `r`. -/
theorem modelClass_eq_setOf_rank_le (m n r : ℕ) :
    modelClass m n r = { A | A.rank ≤ r } := by
  ext A
  exact mem_modelClass_iff_rank_le

/-- If `A : Matrix (Fin m) (Fin n) ℝ` has rank `s ≤ r`, then there exist factors `P, D, Q` with
inner dimension `r` satisfying `A = P * D * Q`. -/
theorem exists_triFactor_of_rank_eq_of_le {m n r s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hAs : A.rank = s) (hrs : s ≤ r) :
    ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ), A = P * D * Q :=
  mem_modelClass_iff.mp (mem_modelClass_iff_rank_le.mpr (hAs ▸ hrs))

/-- No matrix of rank `s > r` belongs to `modelClass m n r`. -/
theorem not_mem_modelClass_of_lt_rank {m n r s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hAs : A.rank = s) (hrs : r < s) :
    A ∉ modelClass m n r := by
  rw [mem_modelClass_iff_rank_le, hAs]
  exact not_le_of_gt hrs

/-- Whenever `r < s ≤ min m n`, there exists an `m × n` matrix of rank `s` that cannot be
represented in `modelClass m n r`. -/
theorem exists_rank_eq_not_mem_modelClass {m n r s : ℕ} (hrs : r < s) (hs : s ≤ min m n) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, A.rank = s ∧ A ∉ modelClass m n r := by
  have hsm : s ≤ m := hs.trans (min_le_left m n)
  have hsn : s ≤ n := hs.trans (min_le_right m n)
  let B : Matrix (Fin m) (Fin s) ℝ := Matrix.of fun i k ↦
    if (i : ℕ) = (k : ℕ) then 1 else 0
  let C : Matrix (Fin s) (Fin n) ℝ := Matrix.of fun k j ↦
    if (k : ℕ) = (j : ℕ) then 1 else 0
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < s then 1 else 0
  have hABC : A = B * C := by
    ext i j
    simp only [A, B, C, Matrix.mul_apply, Matrix.of_apply]
    by_cases hij : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      let k₀ : Fin s := ⟨i.1, hij.2⟩
      symm
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, hij.1]
      · intro k _ hk
        have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : (i : ℕ) = (k : ℕ)
      · have his : (i : ℕ) < s := hik ▸ k.isLt
        have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hij ⟨hik.trans h, his⟩
        simp [hik, hkj]
      · simp [hik]
  have hBB : Bᵀ * B = 1 := by
    ext k₁ k₂
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    let i₀ : Fin m := ⟨k₁.1, lt_of_lt_of_le k₁.isLt hsm⟩
    rw [Finset.sum_eq_single i₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [i₀]
      · have hne : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h ↦ hk (Fin.ext h)
        simp [i₀, hk, hne]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · simp
  have hCC : C * Cᵀ = 1 := by
    ext k₁ k₂
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    let j₀ : Fin n := ⟨k₁.1, lt_of_lt_of_le k₁.isLt hsn⟩
    rw [Finset.sum_eq_single j₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [j₀]
      · have hne : (k₂ : ℕ) ≠ (k₁ : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [j₀, hk, hne]
    · intro j _ hj
      have hne : (k₁ : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · simp
  have hrank_le : A.rank ≤ s := by
    rw [hABC]
    exact (Matrix.rank_mul_le_left B C).trans B.rank_le_width
  have hrank_ge : s ≤ A.rank := by
    have hprod : Bᵀ * A * Cᵀ = (1 : Matrix (Fin s) (Fin s) ℝ) := by
      calc Bᵀ * A * Cᵀ = Bᵀ * (B * C) * Cᵀ := by rw [hABC]
        _ = (Bᵀ * B) * (C * Cᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hBB, hCC]
        _ = 1 := Matrix.one_mul 1
    calc s = (1 : Matrix (Fin s) (Fin s) ℝ).rank := by simp
      _ = (Bᵀ * A * Cᵀ).rank := by rw [hprod]
      _ ≤ (Bᵀ * A).rank := Matrix.rank_mul_le_left (Bᵀ * A) Cᵀ
      _ ≤ A.rank := Matrix.rank_mul_le_right Bᵀ A
  have hAs : A.rank = s := le_antisymm hrank_le hrank_ge
  exact ⟨A, hAs, not_mem_modelClass_of_lt_rank hAs hrs⟩

end AlgebraicScope

/-! ### Existence of Global and Core-Constrained Minimizers -/

section ExistenceOfMinimizers

open scoped Matrix.Norms.Frobenius

private lemma continuous_triFactor_prod (m r n : ℕ) :
    Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ z.1 * z.2.1 * z.2.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

private lemma lowerSemicontinuous_coe_add {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {R : X → EReal} (hf : Continuous f) (hR : LowerSemicontinuous R)
    (hRbot : ∀ x, R x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + R x) :=
  Optimization.lowerSemicontinuous_add_of_ne_bot
    (EReal.continuous_coe_iff.mpr hf).lowerSemicontinuous hR
    (fun x ↦ EReal.coe_ne_bot (f x)) hRbot

private lemma hasBoundedSublevels_coe_add {X : Type*} [Bornology X] {f : X → ℝ}
    {R : X → EReal} (hf : ∀ x, 0 ≤ f x) (hR : Optimization.HasBoundedSublevels R) :
    Optimization.HasBoundedSublevels (fun x ↦ (f x : EReal) + R x) := by
  have hadd := hR.add_nonneg (fun x ↦ EReal.coe_nonneg.mpr (hf x))
  simpa only [add_comm] using hadd

private lemma isProperEReal_coe_add {X : Type*} {f : X → ℝ} {R : X → EReal}
    (hR : Optimization.IsProperEReal R) :
    Optimization.IsProperEReal (fun x ↦ (f x : EReal) + R x) := by
  have hadd := hR.add_coe f
  simpa only [add_comm] using hadd

/-- Under `IsCoerciveReg R`, `mainObjective` is lower semicontinuous on the product factor
space. -/
theorem lowerSemicontinuous_mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    LowerSemicontinuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ mainObjective A R z.1 z.2.1 z.2.2) := by
  simp only [mainObjective_def]
  have hres : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖A - z.1 * z.2.1 * z.2.2‖ ^ 2) :=
    continuous_const.mul ((continuous_const.sub (continuous_triFactor_prod m r n)).norm.pow 2)
  exact lowerSemicontinuous_coe_add hres hR.lowerSemicontinuous hR.isProperEReal.ne_bot

/-- Under `IsCoerciveReg R`, `mainObjective` has bounded real sublevel sets. -/
theorem hasBoundedSublevels_mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    Optimization.HasBoundedSublevels (fun z : Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      mainObjective A R z.1 z.2.1 z.2.2) := by
  simp only [mainObjective_def]
  exact hasBoundedSublevels_coe_add (fun _ ↦ by positivity) hR.hasBoundedSublevels

/-- Under `IsCoerciveReg R`, `mainObjective` is proper as an extended-real functional. -/
theorem isProperEReal_mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    Optimization.IsProperEReal (fun z : Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      mainObjective A R z.1 z.2.1 z.2.2) := by
  simp only [mainObjective_def]
  exact isProperEReal_coe_add hR.isProperEReal

/-- Every coercive regularized objective `mainObjective A R` attains a global minimizer. -/
theorem exists_global_minimizer_mainObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ),
      IsMinOn (fun z ↦ mainObjective A R z.1 z.2.1 z.2.2) Set.univ (P, D, Q) := by
  obtain ⟨z₀, hz₀⟩ := Optimization.exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels
    (isProperEReal_mainObjective A hR) (lowerSemicontinuous_mainObjective A hR)
    (hasBoundedSublevels_mainObjective A hR)
  exact ⟨z₀.1, z₀.2.1, z₀.2.2, hz₀⟩

/-- For strictly positive ridge parameters `αP, αD, αQ > 0`, `quadraticObjective` attains a
global minimizer. -/
theorem exists_global_minimizer_quadraticObjective {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hP : 0 < αP) (hD : 0 < αD) (hQ : 0 < αQ) :
    ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ),
      IsMinOn (fun z ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2) Set.univ (P, D, Q) := by
  let R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal :=
    fun z ↦ (quadraticReg αP αD αQ z.1 z.2.1 z.2.2 : EReal)
  have hR : IsCoerciveReg R := isCoerciveReg_quadraticReg hP hD hQ
  obtain ⟨P, D, Q, hmin⟩ := exists_global_minimizer_mainObjective A hR
  refine ⟨P, D, Q, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  rw [← EReal.coe_le_coe_iff, coe_quadraticObjective_eq_mainObjective,
    coe_quadraticObjective_eq_mainObjective]
  exact isMinOn_iff.mp hmin z hz

/-- For `[NeZero r]`, `αP, αD, αQ > 0`, and `0 < δ ≤ M`, the quadratic objective attains a
minimizer over the core-conditioning constraint `D ∈ coreAdmissibleSet r δ M`. -/
theorem exists_constrained_minimizer_quadraticObjective {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) {αP αD αQ δ M : ℝ}
    (hP : 0 < αP) (hD : 0 < αD) (hQ : 0 < αQ) (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ),
      D ∈ coreAdmissibleSet r δ M ∧
        IsMinOn (fun z ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2)
          { z | z.2.1 ∈ coreAdmissibleSet r δ M } (P, D, Q) := by
  let R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal :=
    fun z ↦ (quadraticReg αP αD αQ z.1 z.2.1 z.2.2 : EReal)
  have hR : IsCoerciveReg R := isCoerciveReg_quadraticReg hP hD hQ
  let F : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal :=
    fun z ↦ mainObjective A R z.1 z.2.1 z.2.2
  let S : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :=
    { z | z.2.1 ∈ coreAdmissibleSet r δ M }
  have hS_closed : IsClosed S :=
    (isClosed_coreAdmissibleSet r δ M).preimage (continuous_fst.comp continuous_snd)
  let z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ :=
    (0, δ • (1 : Matrix (Fin r) (Fin r) ℝ), 0)
  have hz₀_mem : z₀ ∈ S := smul_one_mem_coreAdmissibleSet hδ hδM
  have hz₀_dom : z₀ ∈ Optimization.effectiveDomain F := by
    rw [Optimization.mem_effectiveDomain_iff]
    dsimp [F, R]
    rw [← coe_quadraticObjective_eq_mainObjective]
    exact EReal.coe_lt_top _
  obtain ⟨zStar, hzStar_S, -, -, hzStar_min, -⟩ :=
    Optimization.exists_isMinOn_add_charIndicator_of_isClosed hS_closed
      (isProperEReal_mainObjective A hR) (lowerSemicontinuous_mainObjective A hR)
      (hasBoundedSublevels_mainObjective A hR) ⟨z₀, hz₀_dom, hz₀_mem⟩
  refine ⟨zStar.1, zStar.2.1, zStar.2.2, hzStar_S, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  rw [← EReal.coe_le_coe_iff, coe_quadraticObjective_eq_mainObjective,
    coe_quadraticObjective_eq_mainObjective]
  exact isMinOn_iff.mp hzStar_min z hz

/-- Under `IsCoerciveReg R`, the extended-real weighted objective `weightedObjectiveEReal A W R`
is lower semicontinuous on the product factor space. -/
theorem lowerSemicontinuous_weightedObjectiveEReal {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    LowerSemicontinuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ weightedObjectiveEReal A W R z.1 z.2.1 z.2.2) := by
  simp only [weightedObjectiveEReal_def]
  have hhad : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ ↦ W ⊙ (A - z.1 * z.2.1 * z.2.2)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.hadamard_apply, Matrix.sub_apply]
    have hmul_ij : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ ↦ (z.1 * z.2.1 * z.2.2) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_triFactor_prod m r n))
    fun_prop
  have hres : Continuous (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖W ⊙ (A - z.1 * z.2.1 * z.2.2)‖ ^ 2) :=
    continuous_const.mul (hhad.norm.pow 2)
  exact lowerSemicontinuous_coe_add hres hR.lowerSemicontinuous hR.isProperEReal.ne_bot

/-- Under `IsCoerciveReg R`, `weightedObjectiveEReal A W R` has bounded real sublevel sets. -/
theorem hasBoundedSublevels_weightedObjectiveEReal {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    Optimization.HasBoundedSublevels (fun z : Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      weightedObjectiveEReal A W R z.1 z.2.1 z.2.2) := by
  simp only [weightedObjectiveEReal_def]
  exact hasBoundedSublevels_coe_add (fun _ ↦ by positivity) hR.hasBoundedSublevels

/-- Under `IsCoerciveReg R`, `weightedObjectiveEReal A W R` is proper. -/
theorem isProperEReal_weightedObjectiveEReal {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    Optimization.IsProperEReal (fun z : Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      weightedObjectiveEReal A W R z.1 z.2.1 z.2.2) := by
  simp only [weightedObjectiveEReal_def]
  exact isProperEReal_coe_add hR.isProperEReal

/-- Every coercive regularized weighted objective `weightedObjectiveEReal A W R` attains a global
minimizer. -/
theorem exists_global_minimizer_weightedObjective {m r n : ℕ} (A W : Matrix (Fin m) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → EReal}
    (hR : IsCoerciveReg R) :
    ∃ (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin n) ℝ),
      IsMinOn (fun z ↦ weightedObjectiveEReal A W R z.1 z.2.1 z.2.2) Set.univ (P, D, Q) := by
  obtain ⟨z₀, hz₀⟩ := Optimization.exists_isMinOn_of_lowerSemicontinuous_of_hasBoundedSublevels
    (isProperEReal_weightedObjectiveEReal A W hR)
    (lowerSemicontinuous_weightedObjectiveEReal A W hR)
    (hasBoundedSublevels_weightedObjectiveEReal A W hR)
  exact ⟨z₀.1, z₀.2.1, z₀.2.2, hz₀⟩

end ExistenceOfMinimizers

/-! ### Gauge Invariance and Non-Uniqueness -/

section GaugeAndNonUniqueness

/-- Invertible gauge equivalence: for any invertible matrices `S` and `T`, transforming
`(P, D, Q)` to `(P * S, S⁻¹ * D * T⁻¹, T * Q)` preserves the product `P * D * Q`. -/
theorem gauge_transform_eq {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ)
    {S T : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S) (hT : IsUnit T) :
    (P * S) * (S⁻¹ * D * T⁻¹) * (T * Q) = P * D * Q := by
  have hSS : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hTT : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  calc (P * S) * (S⁻¹ * D * T⁻¹) * (T * Q)
      = P * (S * S⁻¹) * (D * (T⁻¹ * T)) * Q := by simp only [Matrix.mul_assoc]
    _ = P * D * Q := by rw [hSS, hTT, Matrix.mul_one, Matrix.mul_one]

/-- General linear group version of invertible gauge invariance for `S, T : GL (Fin r) ℝ`. -/
theorem gauge_transform_gl_eq {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ)
    (S T : Matrix.GeneralLinearGroup (Fin r) ℝ) :
    (P * (S : Matrix (Fin r) (Fin r) ℝ)) *
      (((S⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * D *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) *
      ((T : Matrix (Fin r) (Fin r) ℝ) * Q) = P * D * Q := by
  have hSS : (S : Matrix (Fin r) (Fin r) ℝ) *
      ((S⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    congrArg Units.val (mul_inv_cancel (S : (Matrix (Fin r) (Fin r) ℝ)ˣ))
  have hTT : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
      (T : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    congrArg Units.val (inv_mul_cancel (T : (Matrix (Fin r) (Fin r) ℝ)ˣ))
  calc (P * (S : Matrix (Fin r) (Fin r) ℝ)) *
        (((S⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * D *
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) *
        ((T : Matrix (Fin r) (Fin r) ℝ) * Q)
      = P * ((S : Matrix (Fin r) (Fin r) ℝ) *
          ((S⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) *
          (D * (((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
            (T : Matrix (Fin r) (Fin r) ℝ))) * Q := by simp only [Matrix.mul_assoc]
    _ = P * D * Q := by rw [hSS, hTT, Matrix.mul_one, Matrix.mul_one]

section FrobeniusGauge

open scoped Matrix.Norms.Frobenius

private lemma unitary_mul_transpose {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℝ) :
    (U : Matrix (Fin r) (Fin r) ℝ) * (U : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp U.2

private lemma frob_norm_sq_unitary_transpose_mul {k l : ℕ} (U : Matrix.unitaryGroup (Fin k) ℝ)
    (M : Matrix (Fin k) (Fin l) ℝ) :
    ‖(U : Matrix (Fin k) (Fin k) ℝ)ᵀ * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frob_norm_sq_eq_trace_transpose_mul, frob_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix (Fin k) (Fin k) ℝ), unitary_mul_transpose U, Matrix.one_mul]

private lemma frob_norm_sq_mul_unitary {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (V : Matrix.unitaryGroup (Fin l) ℝ) :
    ‖M * (V : Matrix (Fin l) (Fin l) ℝ)‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frob_norm_sq_eq_trace_transpose_mul, frob_norm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc (V : Matrix (Fin l) (Fin l) ℝ)ᵀ Mᵀ,
    ← Matrix.mul_assoc Mᵀ M (V : Matrix (Fin l) (Fin l) ℝ),
    ← Matrix.mul_assoc (V : Matrix (Fin l) (Fin l) ℝ)ᵀ (Mᵀ * M) (V : Matrix (Fin l) (Fin l) ℝ),
    Matrix.trace_mul_cycle, unitary_mul_transpose V, Matrix.one_mul]

/-- Orthogonal/unitary gauge invariance of `quadraticObjective`: replacing `(P, D, Q)` with
`(P * U, Uᵀ * D * V, Vᵀ * Q)` for `U, V ∈ O(r)` leaves both the residual and every Frobenius
regularization term unchanged. -/
theorem quadraticObjective_unitary_gauge {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (U V : Matrix.unitaryGroup (Fin r) ℝ) :
    quadraticObjective A αP αD αQ
        (P * (U : Matrix (Fin r) (Fin r) ℝ))
        ((U : Matrix (Fin r) (Fin r) ℝ)ᵀ * D * (V : Matrix (Fin r) (Fin r) ℝ))
        ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ * Q) =
      quadraticObjective A αP αD αQ P D Q := by
  have hprod :
      (P * (U : Matrix (Fin r) (Fin r) ℝ)) *
          ((U : Matrix (Fin r) (Fin r) ℝ)ᵀ * D * (V : Matrix (Fin r) (Fin r) ℝ)) *
          ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ * Q) =
        P * D * Q := by
    calc (P * (U : Matrix (Fin r) (Fin r) ℝ)) *
          ((U : Matrix (Fin r) (Fin r) ℝ)ᵀ * D * (V : Matrix (Fin r) (Fin r) ℝ)) *
          ((V : Matrix (Fin r) (Fin r) ℝ)ᵀ * Q)
        = P * ((U : Matrix (Fin r) (Fin r) ℝ) * (U : Matrix (Fin r) (Fin r) ℝ)ᵀ) *
            (D * ((V : Matrix (Fin r) (Fin r) ℝ) * (V : Matrix (Fin r) (Fin r) ℝ)ᵀ)) * Q := by
          simp only [Matrix.mul_assoc]
      _ = P * D * Q := by
          rw [unitary_mul_transpose U, unitary_mul_transpose V, Matrix.mul_one, Matrix.mul_one]
  have hPnorm : ‖P * (U : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = ‖P‖ ^ 2 :=
    frob_norm_sq_mul_unitary P U
  have hDnorm :
      ‖(U : Matrix (Fin r) (Fin r) ℝ)ᵀ * D * (V : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = ‖D‖ ^ 2 := by
    rw [frob_norm_sq_mul_unitary ((U : Matrix (Fin r) (Fin r) ℝ)ᵀ * D) V,
      frob_norm_sq_unitary_transpose_mul U D]
  have hQnorm : ‖(V : Matrix (Fin r) (Fin r) ℝ)ᵀ * Q‖ ^ 2 = ‖Q‖ ^ 2 :=
    frob_norm_sq_unitary_transpose_mul V Q
  simp only [quadraticObjective_def, quadraticReg_def, hprod, hPnorm, hDnorm, hQnorm]

end FrobeniusGauge

/-- Whenever `1 ≤ r`, every matrix `X ∈ modelClass m n r` admits infinitely many tri-factor
representations `(P, D, Q)` with `P * D * Q = X`. -/
theorem infinite_factor_triples_of_mem_modelClass {m n r : ℕ} (hr : 1 ≤ r)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ modelClass m n r) :
    Set.Infinite { z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ | z.1 * z.2.1 * z.2.2 = X } := by
  classical
  rcases mem_modelClass_iff.mp hX with ⟨P, D, Q, rfl⟩
  by_cases hD : D = 0
  · subst hD
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    let g : ℝ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ :=
      fun c ↦ (0, c • (1 : Matrix (Fin r) (Fin r) ℝ), 0)
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ hc
      have hmid : c₁ • (1 : Matrix (Fin r) (Fin r) ℝ) = c₂ • 1 := congrArg (fun z ↦ z.2.1) hc
      have h00 := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M ⟨0, hr⟩ ⟨0, hr⟩) hmid
      simpa using h00
    have hsub :
        Set.range g ⊆
          { z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
              Matrix (Fin r) (Fin n) ℝ | z.1 * z.2.1 * z.2.2 = 0 } := by
      rintro z ⟨c, rfl⟩
      simp [g]
    exact (Set.infinite_range_of_injective hg_inj).mono hsub
  · have hDne : ∃ i j : Fin r, D i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hD (Matrix.ext hall)
    rcases hDne with ⟨i₀, j₀, hDij⟩
    let f : ℝ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ :=
      fun c ↦ (c • P, c⁻¹ • D, Q)
    have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
      intro c₁ _ c₂ _ hc
      have hmid : c₁⁻¹ • D = c₂⁻¹ • D := congrArg (fun z ↦ z.2.1) hc
      have hentry := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M i₀ j₀) hmid
      simp only [Matrix.smul_apply, smul_eq_mul] at hentry
      exact inv_injective (mul_right_cancel₀ hDij hentry)
    have hsub :
        f '' Set.Ioi (0 : ℝ) ⊆
          { z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
              Matrix (Fin r) (Fin n) ℝ | z.1 * z.2.1 * z.2.2 = P * D * Q } := by
      rintro z ⟨c, hc, rfl⟩
      have hc0 : c ≠ 0 := ne_of_gt hc
      simp [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0]
    exact ((Set.Ioi_infinite (0 : ℝ)).image hf_inj).mono hsub

end GaugeAndNonUniqueness

end Papers.arxiv_2409_06321
