module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Analytic 1D Integrability, Lax Gauge Invariance, and Explicit Lax Pairs

Formalization of Lax pair gauge invariance (Section `\ref{sec:ML}`), the no-scalar 1D model
(Section `\ref{sec:nosc}`), and the 1D parametric `2 × 2` Lax pair families and rescaled
`4 × 4` decoupling construction (Appendix `\ref{sec:A}`) of Cardoso–Mayorga Peña–Nampuri
(`arXiv:2404.18247v3`), proved under standard Lean axioms.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`):
  Section `\ref{sec:nosc}`, Section `\ref{sec:ML}`, and Appendix `\ref{sec:A}`.
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix

/-! ### 1. Lax Pair Gauge Invariance -/

section GaugeInvariance

private theorem differentiableAt_finset_prod {α : Type*} {f : α → ℝ → ℝ} {t : ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (f a) t) (S : Finset α) :
    DifferentiableAt ℝ (fun s ↦ ∏ a ∈ S, f a s) t := by
  classical
  induction S using Finset.induction with
  | empty => simp [differentiableAt_const]
  | insert a S ha ih =>
    have hEq : (fun s ↦ ∏ b ∈ insert a S, f b s) = fun s ↦ f a s * ∏ b ∈ S, f b s := by
      funext s; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a).mul ih

private theorem differentiableAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} (hA : HasEntryDerivAt A A' t) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) t := by
  have hDet : DifferentiableAt ℝ
      (fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A s (σ i) i) t :=
    DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_finset_prod (fun i ↦ (hA.apply (σ i) i).differentiableAt)
        Finset.univ).const_mul _
  exact hDet.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [Matrix.det_apply'])

private theorem differentiableAt_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} (hA : HasEntryDerivAt A A' t)
    (i j : ι) :
    DifferentiableAt ℝ (fun s ↦ (A s).adjugate i j) t := by
  have hUpd : HasEntryDerivAt (fun s ↦ (A s).updateRow j (Pi.single i (1 : ℝ)))
      (A'.updateRow j 0) t := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro k l
    by_cases hk : k = j
    · subst hk; simp only [Matrix.updateRow_self]; exact hasDerivAt_const t _
    · simpa [Matrix.updateRow_ne hk] using hA.apply k l
  exact (differentiableAt_matrix_det hUpd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ Matrix.adjugate_apply (A s) i j)

private theorem hasEntryDerivAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ℝ → Matrix ι ι ℝ} {U' : Matrix ι ι ℝ} {t : ℝ}
    (hU : HasEntryDerivAt U U' t) (hUnit : IsUnit (U t)) :
    HasEntryDerivAt (fun s ↦ (U s)⁻¹) (-(U t)⁻¹ * U' * (U t)⁻¹) t := by
  have hDetDiff := differentiableAt_matrix_det hU
  have hDetUnit : IsUnit (U t).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have ⟨uDet, huDet⟩ := hDetUnit
  have hDetNe : (U t).det ≠ 0 := by rw [← huDet]; exact uDet.ne_zero
  have hInvDiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ (U s)⁻¹ i j) t := fun i j ↦ by
    refine ((hDetDiff.inv hDetNe).mul
      (differentiableAt_matrix_adjugate hU i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [Matrix.inv_def, Ring.inverse_eq_inv, smul_eq_mul]
  let V' : Matrix ι ι ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ (U s)⁻¹ i j) t
  have hV' : HasEntryDerivAt (fun s ↦ (U s)⁻¹) V' t := by
    rw [Matrix.hasEntryDerivAt_iff]
    exact fun i j ↦ (hInvDiff i j).hasDerivAt
  have hDetEv : ∀ᶠ s in nhds t, (U s).det ≠ 0 := hDetDiff.continuousAt.eventually_ne hDetNe
  have hMulOne : HasEntryDerivAt (fun s ↦ U s * (U s)⁻¹) 0 t := by
    rw [Matrix.hasEntryDerivAt_iff]
    intro i j
    refine (hasDerivAt_const t ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq ?_
    filter_upwards [hDetEv] with s hs
    simp only [Matrix.mul_nonsing_inv (U s) (IsUnit.mk0 _ hs)]
  have hZero : U' * (U t)⁻¹ + U t * V' = 0 := by
    ext i j
    exact ((hU.mul hV').apply i j).unique (hMulOne.apply i j)
  have hV'Eq : V' = -(U t)⁻¹ * U' * (U t)⁻¹ := by
    have hLeft := congrArg ((U t)⁻¹ * ·) hZero
    have hAssoc : (U t)⁻¹ * (U t * V') = V' := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDetUnit, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.mul_zero] at hLeft
    rw [hAssoc] at hLeft
    simpa [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hLeft
  exact hV'.congr_deriv hV'Eq

/-- Gauge invariance of the matrix Lax equation under scaling by `c : ℝ` and conjugation by a
differentiable invertible matrix curve `U : ℝ → Matrix ι ι ℝ`: `L̃ = c • (U L U⁻¹)` and
`M̃ = U M U⁻¹ - U' U⁻¹` satisfy `IsLaxPairAt L̃ M̃ t`. -/
theorem isLaxPairAt_gaugeTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L M U U' : ℝ → Matrix ι ι ℝ} {c : ℝ} {t : ℝ}
    (hLM : IsLaxPairAt L M t) (hU : HasEntryDerivAt U (U' t) t) (hUnit : IsUnit (U t)) :
    IsLaxPairAt (fun s ↦ c • (U s * L s * (U s)⁻¹))
      (fun s ↦ U s * M s * (U s)⁻¹ - U' s * (U s)⁻¹) t := by
  rw [Matrix.isLaxPairAt_iff] at hLM ⊢
  have hInv := hasEntryDerivAt_matrix_inv hU hUnit
  have hConj : HasEntryDerivAt (fun s ↦ U s * L s * (U s)⁻¹)
      ((U' t * L t + U t * adCommutator (L t) (M t)) * (U t)⁻¹ +
        (U t * L t) * (-(U t)⁻¹ * U' t * (U t)⁻¹)) t :=
    (hU.mul hLM).mul hInv
  refine (hConj.const_smul c).congr_deriv ?_
  have hUU' : (U t)⁻¹ * U t = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hM : (U t)⁻¹ * (U t * (M t * (U t)⁻¹)) = M t * (U t)⁻¹ := by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hL : (U t)⁻¹ * (U t * (L t * (U t)⁻¹)) = L t * (U t)⁻¹ := by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  simp only [adCommutator_apply, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, smul_add, smul_sub, smul_neg, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_assoc]
  rw [hM, hL]
  abel

/-- Neighborhood-inverse formulation of Lax pair gauge invariance: if `Uinv` is a two-sided
inverse to `U` in a neighborhood of `t`, then `(c • (U L Uinv), U M Uinv - U' Uinv)` satisfies
`IsLaxPairAt` at `t`. -/
theorem isLaxPairAt_gaugeTransform_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L M U U' Uinv : ℝ → Matrix ι ι ℝ} {c : ℝ} {t : ℝ}
    (hLM : IsLaxPairAt L M t) (hU : HasEntryDerivAt U (U' t) t)
    (hInv : ∀ᶠ s in nhds t, U s * Uinv s = 1 ∧ Uinv s * U s = 1) :
    IsLaxPairAt (fun s ↦ c • (U s * L s * Uinv s))
      (fun s ↦ U s * M s * Uinv s - U' s * Uinv s) t := by
  have hInv_t := hInv.self_of_nhds
  have hUnit : IsUnit (U t) := ⟨⟨U t, Uinv t, hInv_t.1, hInv_t.2⟩, rfl⟩
  have hEq : ∀ᶠ s in nhds t, Uinv s = (U s)⁻¹ := by
    filter_upwards [hInv] with s hs
    have hUnit_s : IsUnit (U s) := ⟨⟨U s, Uinv s, hs.1, hs.2⟩, rfl⟩
    calc
      Uinv s = 1 * Uinv s := (Matrix.one_mul _).symm
      _ = ((U s)⁻¹ * U s) * Uinv s := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit_s)]
      _ = (U s)⁻¹ * (U s * Uinv s) := Matrix.mul_assoc _ _ _
      _ = (U s)⁻¹ := by rw [hs.1, Matrix.mul_one]
  have hBase := isLaxPairAt_gaugeTransform (L := L) (M := M) (U := U) (U' := U')
    (c := c) hLM hU hUnit
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at hBase ⊢
  rw [hEq.self_of_nhds]
  intro i j
  refine (hBase i j).congr_of_eventuallyEq ?_
  filter_upwards [hEq] with s hs
  rw [hs]

/-- Conjugation and scaling transform power traces as
`Tr((c • (U L U⁻¹)) ^ k) = c ^ k * Tr(L ^ k)`. -/
theorem trace_pow_gaugeTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {U L : Matrix ι ι ℝ} (hUnit : IsUnit U) (k : ℕ) :
    ((c • (U * L * U⁻¹)) ^ k).trace = c ^ k * (L ^ k).trace := by
  have hConjPow : ∀ m : ℕ, (U * L * U⁻¹) ^ m = U * L ^ m * U⁻¹ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)).symm
    | succ m ih =>
      calc
        (U * L * U⁻¹) ^ (m + 1) = (U * L * U⁻¹) ^ m * (U * L * U⁻¹) := pow_succ _ m
        _ = (U * L ^ m * U⁻¹) * (U * L * U⁻¹) := by rw [ih]
        _ = U * L ^ m * ((U⁻¹ * U) * (L * U⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = U * L ^ (m + 1) * U⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
            Matrix.one_mul]
          simp only [pow_succ, Matrix.mul_assoc]
  rw [smul_pow, hConjPow k, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_cycle U (L ^ k) U⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mul]

/-- Trace first integrals of the gauge-transformed Lax matrix are constant on any convex
interval where `(L, M)` is a Lax pair and `U` is differentiable and invertible. -/
theorem trace_pow_eq_of_gaugeTransformOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L M U U' : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hs : Convex ℝ s) (c : ℝ)
    (hLM : ∀ t ∈ s, IsLaxPairAt L M t) (hU : ∀ t ∈ s, HasEntryDerivAt U (U' t) t)
    (hUnit : ∀ t ∈ s, IsUnit (U t)) (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ((c • (U t₁ * L t₁ * (U t₁)⁻¹)) ^ k).trace =
      ((c • (U t₂ * L t₂ * (U t₂)⁻¹)) ^ k).trace :=
  Matrix.trace_pow_eq_of_isLaxPairOn hs
    (fun t ht ↦ isLaxPairAt_gaugeTransform (hLM t ht) (hU t ht) (hUnit t ht)) k ht₁ ht₂

end GaugeInvariance

/-! ### 2. Parametric 2×2 Lax Pair Families for 1D Hamiltonians -/

section AppendixBFamilies

/-- Standard 1D Hamiltonian `H(p, q) = (1 / 2) * p² + V(q)`. -/
noncomputable def hamiltonian1D (V : ℝ → ℝ) (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p ^ 2 + V q

theorem hamiltonian1D_def (V : ℝ → ℝ) (p q : ℝ) :
    hamiltonian1D V p q = (1 / 2 : ℝ) * p ^ 2 + V q := by rfl

/-- General parametric `2 × 2` Lax matrix `L` for 1D systems with `V(q) = (1 / 2) f(q)²`. -/
noncomputable def lax1DL (p h f lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo p (h * f / lam) (lam * f / h) (-p)

theorem lax1DL_def (p h f lam : ℝ) :
    lax1DL p h f lam = matrixTwo p (h * f / lam) (lam * f / h) (-p) := by rfl

@[simp]
theorem lax1DL_zero_zero (p h f lam : ℝ) : lax1DL p h f lam 0 0 = p := by
  simp [lax1DL, matrixTwo_zero_zero]

@[simp]
theorem lax1DL_zero_one (p h f lam : ℝ) : lax1DL p h f lam 0 1 = h * f / lam := by
  simp [lax1DL, matrixTwo_zero_one]

@[simp]
theorem lax1DL_one_zero (p h f lam : ℝ) : lax1DL p h f lam 1 0 = lam * f / h := by
  simp [lax1DL, matrixTwo_one_zero]

@[simp]
theorem lax1DL_one_one (p h f lam : ℝ) : lax1DL p h f lam 1 1 = -p := by
  simp [lax1DL, matrixTwo_one_one]

/-- Accompanying `2 × 2` matrix `M` in the general parametric 1D Lax pair family. -/
noncomputable def lax1DM (p a c h h_q h_p f f' lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo a (c * h ^ 2 / lam ^ 2 + h * f' / (2 * lam)) (c - lam * f' / (2 * h))
    (a - 2 * c * p * h / (lam * f) + p * h_q / h - f * f' * h_p / h)

theorem lax1DM_def (p a c h h_q h_p f f' lam : ℝ) :
    lax1DM p a c h h_q h_p f f' lam =
      matrixTwo a (c * h ^ 2 / lam ^ 2 + h * f' / (2 * lam)) (c - lam * f' / (2 * h))
        (a - 2 * c * p * h / (lam * f) + p * h_q / h - f * f' * h_p / h) := by rfl

/-- Trace of the square of `lax1DL`: `Tr(L²) = 4 * ((1 / 2) p² + (1 / 2) f²)`. -/
theorem trace_lax1DL_sq {p h f lam : ℝ} (hh : h ≠ 0) (hlam : lam ≠ 0) :
    ((lax1DL p h f lam) ^ 2).trace = 4 * ((1 / 2 : ℝ) * p ^ 2 + (1 / 2 : ℝ) * f ^ 2) := by
  rw [lax1DL_def, sq, Matrix.matrixTwo_mul, Matrix.trace_matrixTwo]
  field_simp; ring

/-- When `f² = 2 V(q)`, `Tr(L²) = 4 * hamiltonian1D V p q`. -/
theorem trace_lax1DL_sq_hamiltonian {V : ℝ → ℝ} {p q h f lam : ℝ}
    (hh : h ≠ 0) (hlam : lam ≠ 0) (hfV : f ^ 2 = 2 * V q) :
    ((lax1DL p h f lam) ^ 2).trace = 4 * hamiltonian1D V p q := by
  rw [trace_lax1DL_sq hh hlam, hamiltonian1D_def]
  linarith

/-- Along any solution `(q, p)` of Hamilton's equations `q' = p`, `p' = -f(q) f'(q)` for
`V(q) = (1 / 2) f(q)²`, `(lax1DL, lax1DM)` satisfies `IsLaxPairAt` for any `a, c` and
differentiable nonvanishing `h`. -/
theorem isLaxPairAt_lax1D {q p f f' : ℝ → ℝ} {a c h h_p h_q : ℝ × ℝ → ℝ}
    {lam t : ℝ} (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(f (q t) * f' (q t))) t)
    (hf : HasDerivAt f (f' (q t)) (q t))
    (hh : HasFDerivAt h (h_p (p t, q t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      h_q (p t, q t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p t, q t))
    (hh_ne : h (p t, q t) ≠ 0) (hf_ne : f (q t) ≠ 0) (hlam : lam ≠ 0) :
    IsLaxPairAt
      (fun s ↦ lax1DL (p s) (h (p s, q s)) (f (q s)) lam)
      (fun s ↦ lax1DM (p s) (a (p s, q s)) (c (p s, q s)) (h (p s, q s))
        (h_q (p s, q s)) (h_p (p s, q s)) (f (q s)) (f' (q s)) lam) t := by
  have hfq : HasDerivAt (fun s ↦ f (q s)) (f' (q t) * p t) t := hf.comp t hq
  have hh_s : HasDerivAt (fun s ↦ h (p s, q s))
      (h_p (p t, q t) * (-(f (q t) * f' (q t))) + h_q (p t, q t) * p t) t :=
    (hh.comp t (hp.prodMk hq)).hasDerivAt.congr_deriv (by simp [smul_eq_mul])
  rw [Matrix.isLaxPairAt_iff]
  simp only [lax1DL_def, lax1DM_def]
  rw [Matrix.adCommutator_matrixTwo, Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨hp.congr_deriv ?_, ((hh_s.mul hfq).div_const lam).congr_deriv ?_,
    ((hfq.const_mul lam).div hh_s hh_ne).congr_deriv ?_, hp.neg.congr_deriv ?_⟩ <;>
    · field_simp; ring

/-- Family I `2 × 2` Lax matrix `L` obtained from `a = c = 0, h = 1`. -/
noncomputable def lax1DFamilyIL (p f lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo p (f / lam) (lam * f) (-p)

theorem lax1DFamilyIL_def (p f lam : ℝ) :
    lax1DFamilyIL p f lam = matrixTwo p (f / lam) (lam * f) (-p) := by rfl

/-- Family I `2 × 2` companion matrix `M` obtained from `a = c = 0, h = 1`. -/
noncomputable def lax1DFamilyIM (f' lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo 0 (f' / (2 * lam)) (-(lam * f' / 2)) 0

theorem lax1DFamilyIM_def (f' lam : ℝ) :
    lax1DFamilyIM f' lam = matrixTwo 0 (f' / (2 * lam)) (-(lam * f' / 2)) 0 := by rfl

theorem lax1DL_familyI (p f lam : ℝ) : lax1DL p 1 f lam = lax1DFamilyIL p f lam := by
  simp [lax1DL_def, lax1DFamilyIL_def]

theorem lax1DM_familyI (p f f' lam : ℝ) :
    lax1DM p 0 0 1 0 0 f f' lam = lax1DFamilyIM f' lam := by
  simp only [lax1DM_def, lax1DFamilyIM_def]; congr 1 <;> ring

/-- Family I satisfies the Lax equation along `q' = p`, `p' = -f(q) f'(q)` for `lam ≠ 0`. -/
theorem isLaxPairAt_lax1DFamilyI {q p f f' : ℝ → ℝ} {lam t : ℝ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(f (q t) * f' (q t))) t)
    (hf : HasDerivAt f (f' (q t)) (q t)) (hlam : lam ≠ 0) :
    IsLaxPairAt (fun s ↦ lax1DFamilyIL (p s) (f (q s)) lam)
      (fun s ↦ lax1DFamilyIM (f' (q s)) lam) t := by
  have hfq : HasDerivAt (fun s ↦ f (q s)) (f' (q t) * p t) t := hf.comp t hq
  rw [Matrix.isLaxPairAt_iff]
  simp only [lax1DFamilyIL_def, lax1DFamilyIM_def]
  rw [Matrix.adCommutator_matrixTwo, Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨hp.congr_deriv ?_, (hfq.div_const lam).congr_deriv ?_,
    (hfq.const_mul lam).congr_deriv ?_, hp.neg.congr_deriv ?_⟩ <;>
    · field_simp; ring

/-- Family II `2 × 2` Lax matrix `L`, valid directly in terms of `W(q) = 2 V(q)` even when
`V(q) < 0`. -/
noncomputable def lax1DFamilyIIL (p W lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo p (W / lam) lam (-p)

theorem lax1DFamilyIIL_def (p W lam : ℝ) :
    lax1DFamilyIIL p W lam = matrixTwo p (W / lam) lam (-p) := by rfl

/-- Family II `2 × 2` companion matrix `M` in terms of `W'(q) = 2 V'(q)`. -/
noncomputable def lax1DFamilyIIM (W' lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo 0 (W' / (2 * lam)) 0 0

theorem lax1DFamilyIIM_def (W' lam : ℝ) :
    lax1DFamilyIIM W' lam = matrixTwo 0 (W' / (2 * lam)) 0 0 := by rfl

theorem lax1DL_familyII {p f lam : ℝ} (hf : f ≠ 0) :
    lax1DL p f f lam = lax1DFamilyIIL p (f ^ 2) lam := by
  simp only [lax1DL_def, lax1DFamilyIIL_def]
  rw [show f * f / lam = f ^ 2 / lam by ring, mul_div_cancel_right₀ _ hf]

theorem lax1DM_familyII {p f f' lam : ℝ} (hf : f ≠ 0) (hlam : lam ≠ 0) :
    lax1DM p 0 (lam * f' / (2 * f)) f f' 0 f f' lam = lax1DFamilyIIM (2 * f * f') lam := by
  simp only [lax1DM_def, lax1DFamilyIIM_def]
  congr 1
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- Family II satisfies the Lax equation along `q' = p`, `p' = -W'(q) / 2` (i.e. `p' = -V'(q)`
with `W = 2 V`) for any differentiable `W`, including negative potentials `V(q) < 0`. -/
theorem isLaxPairAt_lax1DFamilyII {q p W W' : ℝ → ℝ} {lam t : ℝ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(W' (q t) / 2)) t)
    (hW : HasDerivAt W (W' (q t)) (q t)) (hlam : lam ≠ 0) :
    IsLaxPairAt (fun s ↦ lax1DFamilyIIL (p s) (W (q s)) lam)
      (fun s ↦ lax1DFamilyIIM (W' (q s)) lam) t := by
  have hWq : HasDerivAt (fun s ↦ W (q s)) (W' (q t) * p t) t := hW.comp t hq
  rw [Matrix.isLaxPairAt_iff]
  simp only [lax1DFamilyIIL_def, lax1DFamilyIIM_def]
  rw [Matrix.adCommutator_matrixTwo, Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨hp.congr_deriv ?_, (hWq.div_const lam).congr_deriv ?_,
    (hasDerivAt_const t lam).congr_deriv ?_, hp.neg.congr_deriv ?_⟩ <;>
    · field_simp; ring

/-- Trace invariant for Family II: `Tr(L_II²) = 4 * ((1 / 2) p² + V)`. -/
theorem trace_lax1DFamilyIIL_sq {p V lam : ℝ} (hlam : lam ≠ 0) :
    ((lax1DFamilyIIL p (2 * V) lam) ^ 2).trace = 4 * ((1 / 2 : ℝ) * p ^ 2 + V) := by
  rw [lax1DFamilyIIL_def, sq, Matrix.matrixTwo_mul, Matrix.trace_matrixTwo]
  field_simp; ring

end AppendixBFamilies

/-! ### 3. Section 5.1: No-Scalar 1D Model -/

section NoScalarModel

/-- Construct a vector in `Config2 = EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def config2Vec (a b : ℝ) : Config2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

theorem config2Vec_def (a b : ℝ) :
    config2Vec a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] := by rfl

@[simp]
theorem config2Vec_zero (a b : ℝ) : config2Vec a b 0 = a := by rfl

@[simp]
theorem config2Vec_one (a b : ℝ) : config2Vec a b 1 = b := by rfl

private theorem config2_ext {x y : Config2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> assumption

private theorem inner_config2 (x y : Config2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- No-scalar bulk 1D Lagrangian in `(U, ψ)` variables:
`L((U, ψ), (U', ψ')) = exp(2ψ) ((U')² - (ψ')² + (1/4) Q₀² exp(2U - 4ψ) - (3/4) h₀² exp(-2U))`.
-/
noncomputable def noScalarUVLagrangian (Q₀ h₀ : ℝ) (x : Config2 × Config2) : ℝ :=
  Real.exp (2 * x.1 1) *
    ((x.2 0) ^ 2 - (x.2 1) ^ 2 +
      (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0 - 4 * x.1 1) -
      (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * x.1 0))

theorem noScalarUVLagrangian_def (Q₀ h₀ : ℝ) (x : Config2 × Config2) :
    noScalarUVLagrangian Q₀ h₀ x =
      Real.exp (2 * x.1 1) *
        ((x.2 0) ^ 2 - (x.2 1) ^ 2 +
          (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * x.1 0 - 4 * x.1 1) -
          (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * x.1 0)) := by rfl

/-- Pointwise coordinate equivalence between `(U, ψ)` and `(A, B) = (exp(ψ + U), exp(ψ - U))`
for `noScalarLagrangian`. -/
theorem noScalarLagrangian_changeOfVars (Q₀ h₀ U ψ U' ψ' : ℝ) :
    noScalarLagrangian Q₀ h₀
      (config2Vec (Real.exp (ψ + U)) (Real.exp (ψ - U)),
        config2Vec ((ψ' + U') * Real.exp (ψ + U)) ((ψ' - U') * Real.exp (ψ - U))) =
      noScalarUVLagrangian Q₀ h₀ (config2Vec U ψ, config2Vec U' ψ') := by
  rw [noScalarLagrangian_def, noScalarUVLagrangian_def]
  simp only [config2Vec_zero, config2Vec_one]
  have h1 : Real.exp (2 * ψ) * Real.exp (2 * U - 4 * ψ) = ((Real.exp (ψ - U)) ^ 2)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have h2 : Real.exp (2 * ψ) * Real.exp (-2 * U) = (Real.exp (ψ - U)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hAB : Real.exp (ψ + U) * Real.exp (ψ - U) = Real.exp (2 * ψ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show Q₀ ^ 2 / (4 * (Real.exp (ψ - U)) ^ 2) =
      (1 / 4 : ℝ) * Q₀ ^ 2 * ((Real.exp (ψ - U)) ^ 2)⁻¹ by ring, ← h1, ← h2]
  calc
    -((ψ' + U') * Real.exp (ψ + U) * ((ψ' - U') * Real.exp (ψ - U))) +
        (1 / 4 : ℝ) * Q₀ ^ 2 * (Real.exp (2 * ψ) * Real.exp (2 * U - 4 * ψ)) -
        (3 / 4 : ℝ) * h₀ ^ 2 * (Real.exp (2 * ψ) * Real.exp (-2 * U))
      = Real.exp (ψ + U) * Real.exp (ψ - U) * (U' ^ 2 - ψ' ^ 2) +
          Real.exp (2 * ψ) * ((1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U - 4 * ψ) -
            (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * U)) := by ring
    _ = Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2 +
          (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U - 4 * ψ) -
          (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * U)) := by rw [hAB]; ring

/-- Differentiable trajectory lift of `noScalarLagrangian_changeOfVars`. -/
theorem noScalarLagrangian_comp_exp_eq_uv {U ψ U' ψ' : ℝ → ℝ} (Q₀ h₀ r : ℝ)
    (hU : HasDerivAt U (U' r) r) (hψ : HasDerivAt ψ (ψ' r) r) :
    HasDerivAt (fun s ↦ Real.exp (ψ s + U s)) ((ψ' r + U' r) * Real.exp (ψ r + U r)) r ∧
      HasDerivAt (fun s ↦ Real.exp (ψ s - U s)) ((ψ' r - U' r) * Real.exp (ψ r - U r)) r ∧
      noScalarLagrangian Q₀ h₀
        (config2Vec (Real.exp (ψ r + U r)) (Real.exp (ψ r - U r)),
          config2Vec ((ψ' r + U' r) * Real.exp (ψ r + U r))
            ((ψ' r - U' r) * Real.exp (ψ r - U r))) =
        noScalarUVLagrangian Q₀ h₀ (config2Vec (U r) (ψ r), config2Vec (U' r) (ψ' r)) :=
  ⟨(hψ.add hU).exp.congr_deriv (mul_comm _ _),
    (hψ.sub hU).exp.congr_deriv (mul_comm _ _),
    noScalarLagrangian_changeOfVars Q₀ h₀ (U r) (ψ r) (U' r) (ψ' r)⟩

private noncomputable def coordCLM (i : Fin 2) : Config2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private theorem coordCLM_apply (i : Fin 2) (x : Config2) : coordCLM i x = x i := by rfl

private theorem hasFDerivAt_noScalarLagrangian_vel (Q₀ h₀ : ℝ) (q v : Config2) :
    HasFDerivAt (fun u : Config2 ↦ noScalarLagrangian Q₀ h₀ (q, u))
      (innerSL ℝ (config2Vec (-v 1) (-v 0))) v := by
  have hProd := (((coordCLM 0).hasFDerivAt.mul (coordCLM 1).hasFDerivAt).neg).add
    (hasFDerivAt_const (Q₀ ^ 2 / (4 * (q 1) ^ 2) - (3 / 4 : ℝ) * h₀ ^ 2 * (q 1) ^ 2) v)
  refine (hProd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · simp [noScalarLagrangian_def, coordCLM_apply]; ring
  · ext w
    simp only [add_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul,
      coordCLM_apply, innerSL_apply_apply, inner_config2, config2Vec_zero, config2Vec_one]
    ring

/-- The Legendre map of `noScalarLagrangian` sends `((A, B), (A', B'))` to `(A, B)` and the
dual vector corresponding to `(-B', -A')`. -/
theorem linearLegendreMap_noScalarLagrangian (Q₀ h₀ : ℝ) (x : Config2 × Config2) :
    TauCeti.linearLegendreMap (noScalarLagrangian Q₀ h₀) x =
      (x.1, InnerProductSpace.toDual ℝ Config2 (config2Vec (-x.2 1) (-x.2 0))) := by
  ext1
  · exact TauCeti.linearLegendreMap_fst _ _
  · rw [TauCeti.linearLegendreMap_snd,
      (hasFDerivAt_noScalarLagrangian_vel Q₀ h₀ x.1 x.2).fderiv]
    ext w
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Inverse velocity map `(q, P) ↦ (-P_B, -P_A)` for `noScalarLagrangian`. -/
noncomputable def noScalarVelocityMap (z : Config2 × StrongDual ℝ Config2) : Config2 :=
  config2Vec (-((InnerProductSpace.toDual ℝ Config2).symm z.2 1))
    (-((InnerProductSpace.toDual ℝ Config2).symm z.2 0))

theorem noScalarVelocityMap_def (z : Config2 × StrongDual ℝ Config2) :
    noScalarVelocityMap z =
      config2Vec (-((InnerProductSpace.toDual ℝ Config2).symm z.2 1))
        (-((InnerProductSpace.toDual ℝ Config2).symm z.2 0)) := by rfl

@[simp]
theorem noScalarVelocityMap_linearLegendreMap (Q₀ h₀ : ℝ) (x : Config2 × Config2) :
    noScalarVelocityMap (TauCeti.linearLegendreMap (noScalarLagrangian Q₀ h₀) x) = x.2 := by
  rw [noScalarVelocityMap_def, linearLegendreMap_noScalarLagrangian]
  apply config2_ext <;> simp

@[simp]
theorem linearLegendreMap_noScalarVelocityMap (Q₀ h₀ : ℝ)
    (z : Config2 × StrongDual ℝ Config2) :
    TauCeti.linearLegendreMap (noScalarLagrangian Q₀ h₀) (z.1, noScalarVelocityMap z) = z := by
  rw [linearLegendreMap_noScalarLagrangian, noScalarVelocityMap_def]
  ext1
  · rfl
  · simp only [config2Vec_zero, config2Vec_one, neg_neg]
    have hEq : config2Vec ((InnerProductSpace.toDual ℝ Config2).symm z.2 0)
        ((InnerProductSpace.toDual ℝ Config2).symm z.2 1) =
        (InnerProductSpace.toDual ℝ Config2).symm z.2 := by apply config2_ext <;> simp
    rw [hEq, LinearIsometryEquiv.apply_symm_apply]

/-- The Legendre Hamiltonian of `noScalarLagrangian` equals `noScalarHamiltonian` under the
Riesz identification of `StrongDual ℝ Config2` with `Config2`. -/
theorem legendreHamiltonian_noScalarLagrangian (Q₀ h₀ : ℝ)
    (z : Config2 × StrongDual ℝ Config2) :
    TauCeti.legendreHamiltonian (noScalarLagrangian Q₀ h₀) noScalarVelocityMap z =
      noScalarHamiltonian Q₀ h₀ (z.1, (InnerProductSpace.toDual ℝ Config2).symm z.2) := by
  have hPair : z.2 (noScalarVelocityMap z) =
      inner ℝ ((InnerProductSpace.toDual ℝ Config2).symm z.2) (noScalarVelocityMap z) :=
    (InnerProductSpace.toDual_symm_apply).symm
  rw [TauCeti.legendreHamiltonian_apply, hPair, inner_config2, noScalarLagrangian_def,
    noScalarHamiltonian_def, noScalarVelocityMap_def]
  simp only [config2Vec_zero, config2Vec_one]
  ring

/-- Fréchet derivative of `noScalarHamiltonian` away from `B = 0`. -/
theorem hasFDerivAt_noScalarHamiltonian {Q₀ h₀ : ℝ} {z : Config2 × Config2}
    (hB : z.1 1 ≠ 0) :
    HasFDerivAt (noScalarHamiltonian Q₀ h₀)
      ((innerSL ℝ (config2Vec 0
          (Q₀ ^ 2 / (2 * (z.1 1) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * z.1 1))).coprod
        (innerSL ℝ (config2Vec (-z.2 1) (-z.2 0)))) z := by
  have hq1 := (coordCLM 1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ Config2 Config2).hasFDerivAt
  have hp0 := (coordCLM 0).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ Config2 Config2).hasFDerivAt
  have hp1 := (coordCLM 1).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ Config2 Config2).hasFDerivAt
  have hBsq_ne : 4 * (z.1 1 * z.1 1) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hB hB)
  have hInv := (hasDerivAt_inv hBsq_ne).comp_hasFDerivAt z ((hq1.mul hq1).const_mul 4)
  have hSum := ((hp0.mul hp1).neg.add (hInv.const_mul (Q₀ ^ 2)).neg).add
    ((hq1.mul hq1).const_mul ((3 / 4 : ℝ) * h₀ ^ 2))
  refine (hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', coordCLM_apply,
      noScalarHamiltonian_def, div_eq_mul_inv]
    ring
  · apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coprod_apply, coordCLM_apply, smul_eq_mul,
      innerSL_apply_apply, inner_config2, config2Vec_zero, config2Vec_one]
    field_simp
    ring

/-- Explicit Hamiltonian vector field of `noScalarHamiltonian`. -/
theorem hamiltonianVectorField_noScalarHamiltonian {Q₀ h₀ : ℝ} {z : Config2 × Config2}
    (hB : z.1 1 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := Config2)).hamiltonianVectorField
        (noScalarHamiltonian Q₀ h₀) z =
      (config2Vec (-z.2 1) (-z.2 0),
        config2Vec 0 (-(Q₀ ^ 2 / (2 * (z.1 1) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * z.1 1))) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_noScalarHamiltonian hB)]
  exact Prod.ext (config2_ext (by simp) (by simp)) (config2_ext (by simp) (by simp))

private theorem hasFDerivAt_momentumA (z : Config2 × Config2) :
    HasFDerivAt (fun y : Config2 × Config2 ↦ y.2 0)
      ((innerSL ℝ (0 : Config2)).coprod (innerSL ℝ (config2Vec 1 0))) z := by
  refine ((coordCLM 0).comp
    (ContinuousLinearMap.snd ℝ Config2 Config2)).hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coprod_apply, coordCLM_apply, innerSL_apply_apply,
    inner_zero_left, inner_config2, config2Vec_zero, config2Vec_one]
  ring

/-- The canonical momentum `P_A` Poisson-commutes with `noScalarHamiltonian`. -/
theorem poissonBracket_momentumA_noScalarHamiltonian {Q₀ h₀ : ℝ} {z : Config2 × Config2}
    (hB : z.1 1 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := Config2)).poissonBracket
        (fun y : Config2 × Config2 ↦ y.2 0) (noScalarHamiltonian Q₀ h₀) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_momentumA z)
    (hasFDerivAt_noScalarHamiltonian hB)]
  simp only [inner_config2, config2Vec_zero, config2Vec_one, PiLp.zero_apply]
  ring

/-- The differential of `P_A` is nonzero everywhere on phase space, so `P_A` alone provides a
nondegenerate first integral on the `H = 0` reduced 1-DOF subspace. -/
theorem fderiv_momentumA_ne_zero (z : Config2 × Config2) :
    fderiv ℝ (fun w : Config2 × Config2 ↦ w.2 0) z ≠ 0 := by
  rw [(hasFDerivAt_momentumA z).fderiv]
  intro h
  have h1 := DFunLike.congr_fun h (0, config2Vec 1 0)
  simp only [ContinuousLinearMap.coprod_apply, zero_apply, innerSL_apply_apply,
    inner_zero_left, inner_config2, config2Vec_zero, config2Vec_one] at h1
  norm_num at h1

/-- Linear independence of the differentials `(dP_A, dH)` of the two commuting integrals
`(P_A, H)` away from `B = 0` whenever `(P_A, ∂_B H) ≠ (0, 0)`. -/
theorem linearIndependent_noScalar_integrals (Q₀ h₀ : ℝ) {z : Config2 × Config2}
    (hz₁ : z.1 1 ≠ 0)
    (hnondeg : z.2 0 ≠ 0 ∨ Q₀ ^ 2 / (2 * (z.1 1) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * z.1 1 ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (fun w : Config2 × Config2 ↦ w.2 0) z,
      fderiv ℝ (noScalarHamiltonian Q₀ h₀) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    (hasFDerivAt_momentumA z).fderiv, (hasFDerivAt_noScalarHamiltonian hz₁).fderiv] at hc
  have hPA : c 1 = 0 := by
    rcases hnondeg with hPA_ne | hB_ne
    · have h0 := DFunLike.congr_fun hc (0, config2Vec 0 1)
      simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply, smul_eq_mul,
        innerSL_apply_apply, inner_zero_left, inner_config2, config2Vec_zero, config2Vec_one,
        PiLp.zero_apply, mul_zero, mul_one, add_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hPA_ne)
    · have h0 := DFunLike.congr_fun hc (config2Vec 0 1, 0)
      simp only [add_apply, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply, smul_eq_mul,
        innerSL_apply_apply, inner_zero_left, inner_config2, config2Vec_zero, config2Vec_one,
        PiLp.zero_apply, mul_zero, mul_one, add_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hB_ne
  have hc0 : c 0 = 0 := by
    have h0 := DFunLike.congr_fun hc (0, config2Vec 1 0)
    simp only [hPA, zero_smul, add_zero, smul_apply, zero_apply, ContinuousLinearMap.coprod_apply,
      smul_eq_mul, innerSL_apply_apply, inner_zero_left, inner_config2, config2Vec_zero,
      config2Vec_one, mul_zero, mul_one, add_zero, zero_add] at h0
    exact h0
  fin_cases i
  · exact hc0
  · exact hPA

/-- Hamilton's equations for `noScalarHamiltonian`: `A' = -P_B`, `B' = -P_A`, `P_A' = 0`, and
`P_B' = -(Q₀² / (2 B³) + (3 / 2) h₀² B)`. -/
theorem hamiltonEqs_noScalarHamiltonian {Q₀ h₀ : ℝ} {z : ℝ → Config2 × Config2} {r : ℝ}
    (hB : (z r).1 1 ≠ 0)
    (hz : HasDerivAt z ((TauCeti.stdSymplecticForm (V := Config2)).hamiltonianVectorField
      (noScalarHamiltonian Q₀ h₀) (z r)) r) :
    HasDerivAt (fun s ↦ (z s).1 0) (-(z r).2 1) r ∧
      HasDerivAt (fun s ↦ (z s).1 1) (-(z r).2 0) r ∧
      HasDerivAt (fun s ↦ (z s).2 0) 0 r ∧
      HasDerivAt (fun s ↦ (z s).2 1)
        (-(Q₀ ^ 2 / (2 * ((z r).1 1) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * (z r).1 1)) r := by
  rw [hamiltonianVectorField_noScalarHamiltonian hB] at hz
  have hfst : ∀ i : Fin 2, HasDerivAt (fun s ↦ (z s).1 i)
      (config2Vec (-(z r).2 1) (-(z r).2 0) i) r := fun i ↦
    ((coordCLM i).comp (ContinuousLinearMap.fst ℝ Config2 Config2)).hasFDerivAt.comp_hasDerivAt r
      hz
  have hsnd : ∀ i : Fin 2, HasDerivAt (fun s ↦ (z s).2 i)
      (config2Vec 0 (-(Q₀ ^ 2 / (2 * ((z r).1 1) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * (z r).1 1)) i)
      r := fun i ↦
    ((coordCLM i).comp (ContinuousLinearMap.snd ℝ Config2 Config2)).hasFDerivAt.comp_hasDerivAt r
      hz
  exact ⟨(hfst 0).congr_deriv (config2Vec_zero _ _), (hfst 1).congr_deriv (config2Vec_one _ _),
    (hsnd 0).congr_deriv (config2Vec_zero _ _), (hsnd 1).congr_deriv (config2Vec_one _ _)⟩

/-- Canonical `2 × 2` Lax matrix `diag(P_A, H)` for the no-scalar model. -/
noncomputable def noScalarCanonLaxL (Q₀ h₀ : ℝ) (z : Config2 × Config2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  matrixTwo (z.2 0) 0 0 (noScalarHamiltonian Q₀ h₀ z)

theorem noScalarCanonLaxL_def (Q₀ h₀ : ℝ) (z : Config2 × Config2) :
    noScalarCanonLaxL Q₀ h₀ z = matrixTwo (z.2 0) 0 0 (noScalarHamiltonian Q₀ h₀ z) := by rfl

/-- Along any solution `(A, B)` of `B'' = 0` and `A'' = Q₀² / (2 B³) + (3 / 2) h₀² B`, the
canonical `2 × 2` pair `(diag(P_A, H), I₂)` satisfies `IsLaxPairAt`. -/
theorem isLaxPairAt_noScalarCanonLax {Q₀ h₀ : ℝ} {A A' B B' : ℝ → ℝ} {r : ℝ}
    (hB : HasDerivAt B (B' r) r) (hB' : HasDerivAt B' 0 r)
    (hA' : HasDerivAt A' (Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r) r)
    (hB_ne : B r ≠ 0) :
    IsLaxPairAt
      (fun s ↦ noScalarCanonLaxL Q₀ h₀ (config2Vec (A s) (B s), config2Vec (-B' s) (-A' s)))
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) r := by
  have hH_deriv : HasDerivAt
      (fun s ↦ noScalarHamiltonian Q₀ h₀
        (config2Vec (A s) (B s), config2Vec (-B' s) (-A' s))) 0 r := by
    have hBsq : 4 * (B r * B r) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hB_ne hB_ne)
    have hInv := HasDerivAt.inv ((hB.mul hB).const_mul 4) hBsq
    have hSum := ((hA'.mul hB').neg.add (hInv.const_mul (Q₀ ^ 2)).neg).add
      ((hB.mul hB).const_mul ((3 / 4 : ℝ) * h₀ ^ 2))
    refine (hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.inv_apply,
        noScalarHamiltonian_def, config2Vec_zero, config2Vec_one, div_eq_mul_inv, mul_inv]
      ring
    · field_simp; simp only [Pi.mul_apply]; ring
  have hNegB' : HasDerivAt (fun s ↦ -B' s) 0 r :=
    ((hB'.const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
  rw [Matrix.isLaxPairAt_iff]
  simp only [noScalarCanonLaxL_def, ← Matrix.matrixTwo_one]
  rw [Matrix.adCommutator_matrixTwo, Matrix.hasEntryDerivAt_matrixTwo_iff]
  exact ⟨by simpa using hNegB', by simpa using hasDerivAt_const r (0 : ℝ),
    by simpa using hasDerivAt_const r (0 : ℝ), by simpa using hH_deriv⟩

/-- First coupling function `G₁(B) = -Q₀ / (2 B) + (√3 / 2) h₀ B` in the `3 × 3` Lax pair. -/
noncomputable def noScalarG1 (Q₀ h₀ B : ℝ) : ℝ :=
  -Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B

theorem noScalarG1_def (Q₀ h₀ B : ℝ) :
    noScalarG1 Q₀ h₀ B = -Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B := by rfl

/-- Second coupling function `G₂(B) = Q₀ / (2 B) + (√3 / 2) h₀ B` in the `3 × 3` Lax pair. -/
noncomputable def noScalarG2 (Q₀ h₀ B : ℝ) : ℝ :=
  Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B

theorem noScalarG2_def (Q₀ h₀ B : ℝ) :
    noScalarG2 Q₀ h₀ B = Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B := by rfl

/-- Derivative expression `G₁'(B, B') = (Q₀ / (2 B²) + (√3 / 2) h₀) B'`. -/
noncomputable def noScalarG1Deriv (Q₀ h₀ B B' : ℝ) : ℝ :=
  (Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B'

theorem noScalarG1Deriv_def (Q₀ h₀ B B' : ℝ) :
    noScalarG1Deriv Q₀ h₀ B B' = (Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B' := by rfl

/-- Derivative expression `G₂'(B, B') = (-Q₀ / (2 B²) + (√3 / 2) h₀) B'`. -/
noncomputable def noScalarG2Deriv (Q₀ h₀ B B' : ℝ) : ℝ :=
  (-Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B'

theorem noScalarG2Deriv_def (Q₀ h₀ B B' : ℝ) :
    noScalarG2Deriv Q₀ h₀ B B' = (-Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B' := by rfl

private theorem hasDerivAt_noScalarG1 {Q₀ h₀ : ℝ} {B B' : ℝ → ℝ} {r : ℝ}
    (hB : HasDerivAt B (B' r) r) (hB_ne : B r ≠ 0) :
    HasDerivAt (fun s ↦ noScalarG1 Q₀ h₀ (B s))
      (noScalarG1Deriv Q₀ h₀ (B r) (B' r)) r := by
  have hSum := ((HasDerivAt.inv (hB.const_mul 2) (mul_ne_zero two_ne_zero hB_ne)).const_mul
    (-Q₀)).add (hB.const_mul (Real.sqrt 3 / 2 * h₀))
  refine (hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.inv_apply, noScalarG1_def, mul_inv]; ring
  · rw [noScalarG1Deriv_def]; field_simp

private theorem hasDerivAt_noScalarG2 {Q₀ h₀ : ℝ} {B B' : ℝ → ℝ} {r : ℝ}
    (hB : HasDerivAt B (B' r) r) (hB_ne : B r ≠ 0) :
    HasDerivAt (fun s ↦ noScalarG2 Q₀ h₀ (B s))
      (noScalarG2Deriv Q₀ h₀ (B r) (B' r)) r := by
  have hSum := ((HasDerivAt.inv (hB.const_mul 2) (mul_ne_zero two_ne_zero hB_ne)).const_mul
    Q₀).add (hB.const_mul (Real.sqrt 3 / 2 * h₀))
  refine (hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.inv_apply, noScalarG2_def, mul_inv]; ring
  · rw [noScalarG2Deriv_def]; field_simp

private theorem fin3_iff {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem fin4_iff {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Non-canonical `3 × 3` Lax matrix `L` for the no-scalar model. -/
noncomputable def noScalarLaxL3 (Q₀ h₀ A' B B' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -A'
    | 0, 2 => noScalarG2 Q₀ h₀ B
    | 1, 0 => B'
    | 2, 0 => noScalarG1 Q₀ h₀ B
    | _, _ => 0

theorem noScalarLaxL3_def (Q₀ h₀ A' B B' : ℝ) :
    noScalarLaxL3 Q₀ h₀ A' B B' = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => -A' | 0, 2 => noScalarG2 Q₀ h₀ B
      | 1, 0 => B'  | 2, 0 => noScalarG1 Q₀ h₀ B | _, _ => 0 := by rfl

/-- Accompanying `3 × 3` matrix `M` for the no-scalar model. -/
noncomputable def noScalarLaxM3 (Q₀ h₀ B B' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 2, 1 => -(noScalarG1Deriv Q₀ h₀ B B' * noScalarG2 Q₀ h₀ B +
        noScalarG2Deriv Q₀ h₀ B B' * noScalarG1 Q₀ h₀ B) / (B' * noScalarG2 Q₀ h₀ B)
    | 2, 2 => noScalarG2Deriv Q₀ h₀ B B' / noScalarG2 Q₀ h₀ B
    | _, _ => 0

theorem noScalarLaxM3_def (Q₀ h₀ B B' : ℝ) :
    noScalarLaxM3 Q₀ h₀ B B' = Matrix.of fun i j ↦ match i, j with
      | 2, 1 => -(noScalarG1Deriv Q₀ h₀ B B' * noScalarG2 Q₀ h₀ B +
          noScalarG2Deriv Q₀ h₀ B B' * noScalarG1 Q₀ h₀ B) / (B' * noScalarG2 Q₀ h₀ B)
      | 2, 2 => noScalarG2Deriv Q₀ h₀ B B' / noScalarG2 Q₀ h₀ B | _, _ => 0 := by rfl

private theorem noScalarG_deriv_prod (Q₀ h₀ B B' : ℝ) :
    noScalarG1Deriv Q₀ h₀ B B' * noScalarG2 Q₀ h₀ B +
      noScalarG2Deriv Q₀ h₀ B B' * noScalarG1 Q₀ h₀ B =
      (Q₀ ^ 2 / (2 * B ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B) * B' := by
  rw [noScalarG1_def, noScalarG2_def, noScalarG1Deriv_def, noScalarG2Deriv_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B' * (Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B) +
        (-Q₀ / (2 * B ^ 2) + Real.sqrt 3 / 2 * h₀) * B' *
          (-Q₀ / (2 * B) + Real.sqrt 3 / 2 * h₀ * B)
      = (Q₀ ^ 2 / (2 * B ^ 3) + Real.sqrt 3 ^ 2 / 2 * h₀ ^ 2 * B) * B' := by ring
    _ = (Q₀ ^ 2 / (2 * B ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B) * B' := by rw [hsq]

/-- Trace of the square of the `3 × 3` Lax matrix: `Tr(L₃²) = 2 H` away from `B = 0`. -/
theorem trace_noScalarLaxL3_sq (Q₀ h₀ A A' B B' : ℝ) (hB : B ≠ 0) :
    ((noScalarLaxL3 Q₀ h₀ A' B B') ^ 2).trace =
      2 * noScalarHamiltonian Q₀ h₀ (config2Vec A B, config2Vec (-B') (-A')) := by
  rw [noScalarLaxL3_def, noScalarHamiltonian_def, sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    config2Vec_zero, config2Vec_one, noScalarG1_def, noScalarG2_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hB]
  ring_nf
  rw [hsq]
  ring

/-- Along any on-shell trajectory `(A', B, B')` with `B r ≠ 0`, `B' r ≠ 0`, `G₂(B r) ≠ 0`,
`B'' = 0`, and `A'' = Q₀² / (2 B³) + (3 / 2) h₀² B`, `(noScalarLaxL3, noScalarLaxM3)` satisfies
`IsLaxPairAt`. -/
theorem isLaxPairAt_noScalarLax3 {Q₀ h₀ : ℝ} {A' B B' : ℝ → ℝ} {r : ℝ}
    (hB : HasDerivAt B (B' r) r) (hB' : HasDerivAt B' 0 r)
    (hA' : HasDerivAt A' (Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r) r)
    (hB_ne : B r ≠ 0) (hB'_ne : B' r ≠ 0) (hG₂_ne : noScalarG2 Q₀ h₀ (B r) ≠ 0) :
    IsLaxPairAt
      (fun s ↦ noScalarLaxL3 Q₀ h₀ (A' s) (B s) (B' s))
      (fun s ↦ noScalarLaxM3 Q₀ h₀ (B s) (B' s)) r := by
  rw [Matrix.isLaxPairAt_iff]
  have hG₁ := hasDerivAt_noScalarG1 (Q₀ := Q₀) (h₀ := h₀) hB hB_ne
  have hG₂ := hasDerivAt_noScalarG2 (Q₀ := Q₀) (h₀ := h₀) hB hB_ne
  have hComm : adCommutator (noScalarLaxL3 Q₀ h₀ (A' r) (B r) (B' r))
      (noScalarLaxM3 Q₀ h₀ (B r) (B' r)) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => -(Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r)
        | 0, 2 => noScalarG2Deriv Q₀ h₀ (B r) (B' r)
        | 2, 0 => noScalarG1Deriv Q₀ h₀ (B r) (B' r)
        | _, _ => 0 := by
    have h01 : noScalarG2 Q₀ h₀ (B r) *
        (-(noScalarG1Deriv Q₀ h₀ (B r) (B' r) * noScalarG2 Q₀ h₀ (B r) +
            noScalarG2Deriv Q₀ h₀ (B r) (B' r) * noScalarG1 Q₀ h₀ (B r)) /
          (B' r * noScalarG2 Q₀ h₀ (B r))) =
        -(Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r) := by
      rw [noScalarG_deriv_prod, div_eq_mul_inv, mul_inv]
      have hMul : noScalarG2 Q₀ h₀ (B r) *
          (-((Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r) * B' r) *
            ((B' r)⁻¹ * (noScalarG2 Q₀ h₀ (B r))⁻¹)) =
          -((Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r) *
            (B' r * (B' r)⁻¹) *
            (noScalarG2 Q₀ h₀ (B r) * (noScalarG2 Q₀ h₀ (B r))⁻¹)) := by ring
      rw [hMul, mul_inv_cancel₀ hB'_ne, mul_inv_cancel₀ hG₂_ne]
      ring
    have h02 : noScalarG2 Q₀ h₀ (B r) *
        (noScalarG2Deriv Q₀ h₀ (B r) (B' r) / noScalarG2 Q₀ h₀ (B r)) =
        noScalarG2Deriv Q₀ h₀ (B r) (B' r) :=
      mul_div_cancel₀ _ hG₂_ne
    have h20 : -(-(noScalarG1Deriv Q₀ h₀ (B r) (B' r) * noScalarG2 Q₀ h₀ (B r) +
          noScalarG2Deriv Q₀ h₀ (B r) (B' r) * noScalarG1 Q₀ h₀ (B r)) /
          (B' r * noScalarG2 Q₀ h₀ (B r)) * B' r +
        noScalarG2Deriv Q₀ h₀ (B r) (B' r) / noScalarG2 Q₀ h₀ (B r) *
          noScalarG1 Q₀ h₀ (B r)) =
        noScalarG1Deriv Q₀ h₀ (B r) (B' r) := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      have hStep : -(-(noScalarG1Deriv Q₀ h₀ (B r) (B' r) * noScalarG2 Q₀ h₀ (B r) +
            noScalarG2Deriv Q₀ h₀ (B r) (B' r) * noScalarG1 Q₀ h₀ (B r)) *
            ((B' r)⁻¹ * (noScalarG2 Q₀ h₀ (B r))⁻¹) * B' r +
          noScalarG2Deriv Q₀ h₀ (B r) (B' r) * (noScalarG2 Q₀ h₀ (B r))⁻¹ *
            noScalarG1 Q₀ h₀ (B r)) =
          noScalarG1Deriv Q₀ h₀ (B r) (B' r) *
            (noScalarG2 Q₀ h₀ (B r) * (noScalarG2 Q₀ h₀ (B r))⁻¹) * (B' r * (B' r)⁻¹) +
          noScalarG2Deriv Q₀ h₀ (B r) (B' r) * noScalarG1 Q₀ h₀ (B r) *
            (noScalarG2 Q₀ h₀ (B r))⁻¹ * (B' r * (B' r)⁻¹ - 1) := by ring
      rw [hStep, mul_inv_cancel₀ hG₂_ne, mul_inv_cancel₀ hB'_ne]
      ring
    rw [adCommutator_apply, noScalarLaxL3_def, noScalarLaxM3_def]
    ext i j
    revert i j
    simp only [fin3_iff, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
    refine ⟨⟨?_, h01, h02⟩, ⟨?_, ?_, ?_⟩, ⟨h20, ?_, ?_⟩⟩ <;> trivial
  rw [hComm, Matrix.hasEntryDerivAt_iff]
  simp only [fin3_iff, noScalarLaxL3_def, Matrix.of_apply]
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 r := hasDerivAt_const r 0
  have hNegA' : HasDerivAt (fun s ↦ -A' s)
      (-(Q₀ ^ 2 / (2 * (B r) ^ 3) + (3 / 2 : ℝ) * h₀ ^ 2 * B r)) r :=
    ((hA'.const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  exact ⟨⟨h0, hNegA', hG₂⟩, ⟨hB', h0, h0⟩, ⟨hG₁, h0, h0⟩⟩

/-- Translation symmetry `A ↦ A + c` preserves `noScalarLagrangian`. -/
theorem noScalarLagrangian_add_const (Q₀ h₀ A B c : ℝ) (v : Config2) :
    noScalarLagrangian Q₀ h₀ (config2Vec (A + c) B, v) =
      noScalarLagrangian Q₀ h₀ (config2Vec A B, v) := by simp [noScalarLagrangian_def]

/-- Translation symmetry `A ↦ A + c` preserves `noScalarHamiltonian`. -/
theorem noScalarHamiltonian_add_const (Q₀ h₀ A B c : ℝ) (p : Config2) :
    noScalarHamiltonian Q₀ h₀ (config2Vec (A + c) B, p) =
      noScalarHamiltonian Q₀ h₀ (config2Vec A B, p) := by simp [noScalarHamiltonian_def]

/-- Radial `AdS₄`-Schwarzschild metric profile `A(r) = r - 2 m + r³ / L²`. -/
noncomputable def adsSchwarzschildSol (m L r : ℝ) : ℝ :=
  r - 2 * m + r ^ 3 / L ^ 2

theorem adsSchwarzschildSol_def (m L r : ℝ) :
    adsSchwarzschildSol m L r = r - 2 * m + r ^ 3 / L ^ 2 := by rfl

/-- Translation by `-2 m` maps pure `AdS₄` (`m = 0`) to `AdS₄`-Schwarzschild, which solves the
`Q₀ = 0`, `h₀ = 2 / L` no-scalar EOMs with constant `P_A = -1` and `H = -1`. -/
theorem adsSchwarzschildSol_eom {m L r : ℝ} (hL : L ≠ 0) (hr : r ≠ 0) :
    adsSchwarzschildSol m L r = adsSchwarzschildSol 0 L r + (-2 * m) ∧
      adsSchwarzschildSol m L r = r * adsSchwarzschildFactor m L r ∧
      HasDerivAt (adsSchwarzschildSol m L) (1 + 3 * r ^ 2 / L ^ 2) r ∧
      HasDerivAt (fun s : ℝ ↦ 1 + 3 * s ^ 2 / L ^ 2)
        ((0 : ℝ) ^ 2 / (2 * r ^ 3) + (3 / 2 : ℝ) * (2 / L) ^ 2 * r) r ∧
      noScalarHamiltonian 0 (2 / L)
        (config2Vec (adsSchwarzschildSol m L r) r,
          config2Vec (-1) (-(1 + 3 * r ^ 2 / L ^ 2))) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [adsSchwarzschildSol_def]; ring
  · rw [adsSchwarzschildSol_def, adsSchwarzschildFactor_def]; field_simp
  · have h3 := ((hasDerivAt_id r).sub (hasDerivAt_const r (2 * m))).add
      ((hasDerivAt_pow 3 r).div_const (L ^ 2))
    exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      (adsSchwarzschildSol_def m L s).symm)).congr_deriv (by ring)
  · have h2 := (hasDerivAt_const r (1 : ℝ)).add
      (((hasDerivAt_pow 2 r).const_mul 3).div_const (L ^ 2))
    exact h2.congr_deriv (by field_simp; ring)
  · rw [noScalarHamiltonian_def]
    simp only [config2Vec_zero, config2Vec_one]
    field_simp; ring

/-- Change of independent variable `dR = exp(-2 ψ) dr` transforms `noScalarUVLagrangian` into
`exp(-2 ψ) * noScalarRescaledLagrangian`. -/
theorem noScalarUVLagrangian_rescaled (Q₀ h₀ U ψ U' ψ' : ℝ) :
    noScalarUVLagrangian Q₀ h₀
      (config2Vec U ψ, config2Vec (Real.exp (-2 * ψ) * U') (Real.exp (-2 * ψ) * ψ')) =
      Real.exp (-2 * ψ) *
        noScalarRescaledLagrangian Q₀ h₀ (config2Vec U ψ, config2Vec U' ψ') := by
  rw [noScalarUVLagrangian_def, noScalarRescaledLagrangian_def]
  simp only [config2Vec_zero, config2Vec_one]
  have hA : Real.exp (2 * ψ) * (Real.exp (-2 * ψ)) ^ 2 = Real.exp (-2 * ψ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hB : Real.exp (2 * ψ) * Real.exp (2 * U - 4 * ψ) =
      Real.exp (-2 * ψ) * Real.exp (2 * U) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hC : Real.exp (2 * ψ) * Real.exp (-2 * U) =
      Real.exp (-2 * ψ) * Real.exp (-2 * U + 4 * ψ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp (2 * ψ) * ((Real.exp (-2 * ψ) * U') ^ 2 - (Real.exp (-2 * ψ) * ψ') ^ 2 +
          (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U - 4 * ψ) -
          (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * U))
      = (Real.exp (2 * ψ) * (Real.exp (-2 * ψ)) ^ 2) * (U' ^ 2 - ψ' ^ 2) +
          (1 / 4 : ℝ) * Q₀ ^ 2 * (Real.exp (2 * ψ) * Real.exp (2 * U - 4 * ψ)) -
          (3 / 4 : ℝ) * h₀ ^ 2 * (Real.exp (2 * ψ) * Real.exp (-2 * U)) := by ring
    _ = Real.exp (-2 * ψ) * (U' ^ 2 - ψ' ^ 2 + (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U) -
          (3 / 4 : ℝ) * h₀ ^ 2 * Real.exp (-2 * U + 4 * ψ)) := by rw [hA, hB, hC]; ring

/-- Decoupled `4 × 4` Lax matrix `L₄` for the rescaled `h₀ = 0` no-scalar model. -/
noncomputable def noScalarLaxL4 (Q₀ U U' ψ' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => U' | 0, 1 => (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U)
    | 1, 0 => -1 | 1, 1 => -U'
    | 2, 3 => ψ' | 3, 2 => -ψ' | _, _ => 0

theorem noScalarLaxL4_def (Q₀ U U' ψ' : ℝ) :
    noScalarLaxL4 Q₀ U U' ψ' = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => U' | 0, 1 => (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U)
      | 1, 0 => -1 | 1, 1 => -U'
      | 2, 3 => ψ' | 3, 2 => -ψ' | _, _ => 0 := by rfl

/-- Companion `4 × 4` matrix `M₄` for the rescaled `h₀ = 0` no-scalar model. -/
noncomputable def noScalarLaxM4 (Q₀ U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U) | _, _ => 0

theorem noScalarLaxM4_def (Q₀ U : ℝ) :
    noScalarLaxM4 Q₀ U = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U) | _, _ => 0 := by rfl

/-- Along any solution of `U'' = (1 / 4) Q₀² exp(2 U)` and `ψ'' = 0`,
`(noScalarLaxL4, noScalarLaxM4)` satisfies `IsLaxPairAt`. -/
theorem isLaxPairAt_noScalarLax4 {Q₀ : ℝ} {U U' ψ' : ℝ → ℝ} {R : ℝ}
    (hU : HasDerivAt U (U' R) R)
    (hU' : HasDerivAt U' ((1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R)) R)
    (hψ' : HasDerivAt ψ' 0 R) :
    IsLaxPairAt
      (fun s ↦ noScalarLaxL4 Q₀ (U s) (U' s) (ψ' s))
      (fun s ↦ noScalarLaxM4 Q₀ (U s)) R := by
  rw [Matrix.isLaxPairAt_iff]
  have hExp : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U s))
      ((1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R) * U' R) R :=
    (((hU.const_mul 2).exp.const_mul ((1 / 4 : ℝ) * Q₀ ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hComm : adCommutator (noScalarLaxL4 Q₀ (U R) (U' R) (ψ' R)) (noScalarLaxM4 Q₀ (U R)) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R)
        | 0, 1 => (1 / 2 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R) * U' R
        | 1, 1 => -((1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R))
        | _, _ => 0 := by
    rw [adCommutator_apply, noScalarLaxL4_def, noScalarLaxM4_def]
    ext i j
    revert i j
    simp only [fin4_iff, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
    refine ⟨⟨by ring, by ring, ?_, ?_⟩, ⟨?_, by ring, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> trivial
  rw [hComm, Matrix.hasEntryDerivAt_iff]
  simp only [fin4_iff, noScalarLaxL4_def, Matrix.of_apply]
  have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 R := hasDerivAt_const R 0
  have hNegU' : HasDerivAt (fun s ↦ -U' s)
      (-((1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U R))) R :=
    ((hU'.const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  have hNegPsi' : HasDerivAt (fun s ↦ -ψ' s) 0 R :=
    ((hψ'.const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  exact ⟨⟨hU', hExp, h0, h0⟩, ⟨hasDerivAt_const R (-1), hNegU', h0, h0⟩,
    ⟨h0, h0, h0, hψ'⟩, ⟨h0, h0, hNegPsi', h0⟩⟩

/-- Trace invariant for the `4 × 4` Lax matrix:
`Tr(L₄²) = 2 ((U')² - (ψ')² - (1 / 4) Q₀² exp(2 U))`. -/
theorem trace_noScalarLaxL4_sq (Q₀ U U' ψ' : ℝ) :
    ((noScalarLaxL4 Q₀ U U' ψ') ^ 2).trace =
      2 * ((U') ^ 2 - (ψ') ^ 2 - (1 / 4 : ℝ) * Q₀ ^ 2 * Real.exp (2 * U)) := by
  rw [noScalarLaxL4_def, sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
    mul_zero, add_zero, zero_add]
  ring

end NoScalarModel

end Papers.arxiv_2404_18247
