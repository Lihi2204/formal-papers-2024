module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J.M. Aldaz, H. Render, "Fischer
   decompositions for entire functions of sufficiently low order", arXiv:2403.10419,
   https://arxiv.org/abs/2403.10419, DOI: https://doi.org/10.1016/j.jmaa.2024.129201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.SeveralComplexVariables.EntireOrder.BargmannDiffOp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.MvPolynomial.FischerInner.Bombieri
import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
import Papers.arxiv_2403_10419.Sequence

/-!
# Fischer Pairs, Homogeneous Injectivity, and Main Uniqueness Theorems

This module formalizes the Fischer operator, Fischer pairs, apolar inner-product identities,
homogeneous-polynomial injectivity, and the main uniqueness theorems (`Theorem` `\label{main}` and
`Theorem` `\label{mainSp}`) of J. M. Aldaz and H. Render, *"Fischer decompositions for entire
functions of sufficiently low order"* (`arXiv:2403.10419`,
`AlRe6UniquenessJMAA.tex`).

## Main declarations

* `Papers.arxiv_2403_10419.fischerOp`: the Fischer operator `F_{QP}(φ) = Q(D)(P · φ)`.
* `Papers.arxiv_2403_10419.IsWeakFischerPair`, `Papers.arxiv_2403_10419.IsFischerPair`:
  weak and unique Fischer pair predicates for a space of entire functions on `ℂᵈ`.
* `Papers.arxiv_2403_10419.fischerOp_sub_eq_zero_of_fischerDecomp_eq`,
  `Papers.arxiv_2403_10419.fischerDecomp_eq_of_sub_eq_zero`,
  `Papers.arxiv_2403_10419.isFischerPair_of_isWeakFischerPair`: reduction of uniqueness of
  Fischer decompositions to the kernel of the Fischer operator.
* `Papers.arxiv_2403_10419.eval_zero_diffOp_conj_eq_fischerInner`,
  `fischerInner_diffOp_conj_eq_mul`: differential representation and adjointness of the apolar
  inner product.
* `Papers.arxiv_2403_10419.fischerOp_homogeneous_eq_zero`: injectivity of `F_{P* P}` on all
  entire functions for any nonzero homogeneous polynomial `P` (Section 1 remark, line 159).
* `Papers.arxiv_2403_10419.fischerNorm_principal_mul_le_sum`: the Section 5 Cauchy--Schwarz
  recurrence `‖P_k φ_m‖_F ≤ ∑_{j ∈ E} ‖P_{k-j} φ_{m+j}‖_F`.
* `Papers.arxiv_2403_10419.fischer_uniqueness_main`: main uniqueness theorem
  (`Theorem` `\label{main}`, Section 3 & Section 5) under Khavinson--Shapiro bounds.
* `Papers.arxiv_2403_10419.fischer_uniqueness_special`: special case `τ = 0` via Bombieri's
  inequality (`Theorem` `\label{mainSp}`, Section 1).
* `Papers.arxiv_2403_10419.fischerDecomp_unique_main`,
  `Papers.arxiv_2403_10419.fischerDecomp_unique_special`: uniqueness of Fischer decompositions
  for entire functions of order strictly below the corresponding thresholds.

## Source correspondence

In `AlRe6UniquenessJMAA.tex` (`arXiv:2403.10419`):

* Section 1 (`\label{eqDecomp}`, lines 114--132, 152--160):
  `fischerOp`, `IsWeakFischerPair`, `IsFischerPair`,
  `fischerOp_sub_eq_zero_of_fischerDecomp_eq`, `fischerDecomp_eq_of_sub_eq_zero`,
  `isFischerPair_of_isWeakFischerPair`, `fischerOp_homogeneous_eq_zero`.
* `Theorem` `\label{mainSp}` (lines 144--150): `fischer_uniqueness_special` (strictly generalized
  to `β < k` and allowing homogeneous `P`) and `fischerDecomp_unique_special`.
* Section 3 (`\label{apolar}`, lines 403--420):
  `eval_zero_diffOp_conj_eq_fischerInner`, `fischerInner_diffOp_conj_eq_mul`.
* `Theorem` `\label{main}` (lines 432--450) and Section 5 proof (lines 606--739):
  `fischerNorm_principal_mul_le_sum`, `fischer_uniqueness_main` (strictly generalized to `β₂ < k`
  and arbitrary `τ ≤ k - 1`), and `fischerDecomp_unique_main`.

## Formalization Notes

See `README.md#formalization-notes` (Proposition `\label{cond2}` in Section 4; Sections 1, 3,
and 5 theorems are unaffected via the uniform-constant Stirling bound).
-/

public section

namespace Papers.arxiv_2403_10419

/-! ### 1. Fischer Operator, Fischer Pairs, and Apolar Identities -/

/-- The Fischer operator `F_{QP}(φ) = Q(D)(P · φ)` acting on functions `φ : (Fin d → ℂ) → ℂ`,
where `Q(D)` is the constant-coefficient differential operator `Complex.polyDiffOp Q`. -/
noncomputable def fischerOp {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ) (φ : (Fin d → ℂ) → ℂ) :
    (Fin d → ℂ) → ℂ :=
  Complex.polyDiffOp Q (fun z ↦ MvPolynomial.eval z P * φ z)

/-- Definitional unfolding of `fischerOp`. -/
theorem fischerOp_def {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ) (φ : (Fin d → ℂ) → ℂ) :
    fischerOp Q P φ = Complex.polyDiffOp Q (fun z ↦ MvPolynomial.eval z P * φ z) := by
  rw [fischerOp]

/-- `fischerOp Q P` maps the zero function to `0`. -/
@[simp, grind =]
theorem fischerOp_zero_fun {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ) :
    fischerOp Q P (0 : (Fin d → ℂ) → ℂ) = 0 := by
  have h0 : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * (0 : (Fin d → ℂ) → ℂ) z) = 0 := by
    ext z; simp
  rw [fischerOp_def, h0, Complex.polyDiffOp_zero_fun]

private lemma differentiable_finset_prod_local {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin d → ℂ) → ℂ} (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul : Differentiable ℂ (fun z ↦ F a z * ∏ i ∈ s, F i z) :=
      (hF a (Finset.mem_insert_self a s)).fun_mul
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using hmul

private lemma differentiable_eval_mvPoly_local {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) =
      fun z ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j := by
    ext z; exact MvPolynomial.eval_eq' z P
  rw [heq]
  exact Differentiable.fun_sum fun α _ ↦
    (differentiable_finset_prod_local Finset.univ fun j _ ↦
      (differentiable_apply j).pow _).const_mul _

/-- `fischerOp Q P` preserves entire functions. -/
theorem differentiable_fischerOp {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ)
    {φ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ) :
    Differentiable ℂ (fischerOp Q P φ) :=
  Complex.differentiable_polyDiffOp Q ((differentiable_eval_mvPoly_local P).fun_mul hφ)

/-- `fischerOp Q P` is additive on entire functions. -/
theorem fischerOp_add {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ)
    {φ ψ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    fischerOp Q P (φ + ψ) = fischerOp Q P φ + fischerOp Q P ψ := by
  have hmul : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * (φ + ψ) z) =
      (fun z ↦ MvPolynomial.eval z P * φ z) + (fun z ↦ MvPolynomial.eval z P * ψ z) := by
    ext z; simp [mul_add]
  rw [fischerOp_def, hmul, Complex.polyDiffOp_add Q
    ((differentiable_eval_mvPoly_local P).fun_mul hφ)
    ((differentiable_eval_mvPoly_local P).fun_mul hψ), fischerOp_def, fischerOp_def]

/-- `fischerOp Q P` preserves subtraction of entire functions. -/
theorem fischerOp_sub {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ)
    {φ ψ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    fischerOp Q P (φ - ψ) = fischerOp Q P φ - fischerOp Q P ψ := by
  have hmul : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * (φ - ψ) z) =
      (fun z ↦ MvPolynomial.eval z P * φ z) - (fun z ↦ MvPolynomial.eval z P * ψ z) := by
    ext z; simp [mul_sub]
  rw [fischerOp_def, hmul, Complex.polyDiffOp_sub Q
    ((differentiable_eval_mvPoly_local P).fun_mul hφ)
    ((differentiable_eval_mvPoly_local P).fun_mul hψ), fischerOp_def, fischerOp_def]

/-- `fischerOp Q P` commutes with scalar multiplication. -/
@[simp]
theorem fischerOp_const_smul {d : ℕ} (Q P : MvPolynomial (Fin d) ℂ) (c : ℂ)
    (φ : (Fin d → ℂ) → ℂ) :
    fischerOp Q P (c • φ) = c • fischerOp Q P φ := by
  have hmul : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * (c • φ) z) =
      c • (fun z ↦ MvPolynomial.eval z P * φ z) := by
    ext z; simp [mul_left_comm]
  rw [fischerOp_def, hmul, Complex.polyDiffOp_const_smul, fischerOp_def]

/-- `(P, Q(D))` is a *weak Fischer pair* for a space `E` of functions on `ℂᵈ` if every `f ∈ E`
admits a decomposition `f = P · q + r` with `q, r ∈ E` and `Q(D) r = 0`. -/
def IsWeakFischerPair {d : ℕ} (E : Set ((Fin d → ℂ) → ℂ))
    (P Q : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ f ∈ E, ∃ q ∈ E, ∃ r ∈ E,
    (∀ z, f z = MvPolynomial.eval z P * q z + r z) ∧ Complex.polyDiffOp Q r = 0

/-- Characterization of `IsWeakFischerPair`. -/
@[simp, grind =]
theorem isWeakFischerPair_iff {d : ℕ} {E : Set ((Fin d → ℂ) → ℂ)}
    {P Q : MvPolynomial (Fin d) ℂ} :
    IsWeakFischerPair E P Q ↔
      ∀ f ∈ E, ∃ q ∈ E, ∃ r ∈ E,
        (∀ z, f z = MvPolynomial.eval z P * q z + r z) ∧ Complex.polyDiffOp Q r = 0 :=
  Iff.rfl

/-- `(P, Q(D))` is a *Fischer pair* for a space `E` of functions on `ℂᵈ` if every `f ∈ E` admits a
unique decomposition `f = P · q + r` with `q, r ∈ E` and `Q(D) r = 0`. -/
def IsFischerPair {d : ℕ} (E : Set ((Fin d → ℂ) → ℂ))
    (P Q : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ f ∈ E, ∃! qr : ((Fin d → ℂ) → ℂ) × ((Fin d → ℂ) → ℂ),
    qr.1 ∈ E ∧ qr.2 ∈ E ∧
      (∀ z, f z = MvPolynomial.eval z P * qr.1 z + qr.2 z) ∧ Complex.polyDiffOp Q qr.2 = 0

/-- Characterization of `IsFischerPair`. -/
@[simp, grind =]
theorem isFischerPair_iff {d : ℕ} {E : Set ((Fin d → ℂ) → ℂ)}
    {P Q : MvPolynomial (Fin d) ℂ} :
    IsFischerPair E P Q ↔
      ∀ f ∈ E, ∃! qr : ((Fin d → ℂ) → ℂ) × ((Fin d → ℂ) → ℂ),
        qr.1 ∈ E ∧ qr.2 ∈ E ∧
          (∀ z, f z = MvPolynomial.eval z P * qr.1 z + qr.2 z) ∧
          Complex.polyDiffOp Q qr.2 = 0 :=
  Iff.rfl

/-- Reduction of Fischer decomposition uniqueness to the kernel of the Fischer operator: if two
Fischer decompositions `P · q₁ + r₁ = P · q₂ + r₂` have entire
components with `Q(D) r₁ = Q(D) r₂ = 0`, then `F_{QP}(q₂ - q₁) = Q(D)(P · (q₂ - q₁)) = 0`. -/
theorem fischerOp_sub_eq_zero_of_fischerDecomp_eq {d : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    {q₁ q₂ r₁ r₂ : (Fin d → ℂ) → ℂ} (hr₁ : Differentiable ℂ r₁) (hr₂ : Differentiable ℂ r₂)
    (heq : ∀ z, MvPolynomial.eval z P * q₁ z + r₁ z = MvPolynomial.eval z P * q₂ z + r₂ z)
    (hQ₁ : Complex.polyDiffOp Q r₁ = 0) (hQ₂ : Complex.polyDiffOp Q r₂ = 0) :
    fischerOp Q P (q₂ - q₁) = 0 := by
  have hprod_eq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * (q₂ - q₁) z) = -(r₂ - r₁) := by
    ext z
    have hz := heq z
    simp only [Pi.sub_apply, Pi.neg_apply]
    linear_combination -hz
  rw [fischerOp_def, hprod_eq, Complex.polyDiffOp_neg, Complex.polyDiffOp_sub Q hr₂ hr₁,
    hQ₂, hQ₁, sub_self, neg_zero]

/-- If two Fischer decompositions `P · q₁ + r₁ = P · q₂ + r₂` satisfy `q₂ - q₁ = 0`, then both
components coincide (`q₁ = q₂` and `r₁ = r₂`). -/
theorem fischerDecomp_eq_of_sub_eq_zero {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    {q₁ q₂ r₁ r₂ : (Fin d → ℂ) → ℂ}
    (heq : ∀ z, MvPolynomial.eval z P * q₁ z + r₁ z = MvPolynomial.eval z P * q₂ z + r₂ z)
    (hq : q₂ - q₁ = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hqeq : q₁ = q₂ := (sub_eq_zero.mp hq).symm
  refine ⟨hqeq, funext fun z ↦ ?_⟩
  have hz := heq z
  rw [hqeq] at hz
  exact add_left_cancel hz

/-- **Fischer pair criterion from weak existence and kernel triviality**:
if `E` is a set of entire functions closed under subtraction, `(P, Q(D))` is a weak Fischer pair
for `E`, and `fischerOp Q P` has trivial kernel on `E`, then `(P, Q(D))` is a Fischer pair
for `E`. -/
theorem isFischerPair_of_isWeakFischerPair {d : ℕ} {E : Set ((Fin d → ℂ) → ℂ)}
    (hE_diff : ∀ f ∈ E, Differentiable ℂ f)
    (hE_sub : ∀ q₁ ∈ E, ∀ q₂ ∈ E, q₂ - q₁ ∈ E)
    {P Q : MvPolynomial (Fin d) ℂ}
    (hweak : IsWeakFischerPair E P Q)
    (hinj : ∀ φ ∈ E, fischerOp Q P φ = 0 → φ = 0) :
    IsFischerPair E P Q := by
  intro f hf
  obtain ⟨q, hq, r, hr, heq, hQr⟩ := hweak f hf
  refine ⟨(q, r), ⟨hq, hr, heq, hQr⟩, ?_⟩
  rintro ⟨q', r'⟩ ⟨hq', hr', heq', hQr'⟩
  have hsub_eq : ∀ z, MvPolynomial.eval z P * q z + r z = MvPolynomial.eval z P * q' z + r' z :=
    fun z ↦ (heq z).symm.trans (heq' z)
  have hker := fischerOp_sub_eq_zero_of_fischerDecomp_eq (hE_diff r hr) (hE_diff r' hr')
    hsub_eq hQr hQr'
  have hq_zero := hinj (q' - q) (hE_sub q hq q' hq') hker
  obtain ⟨hq_eq, hr_eq⟩ := fischerDecomp_eq_of_sub_eq_zero hsub_eq hq_zero
  exact Prod.ext hq_eq.symm hr_eq.symm

/-- Differential representation of the apolar (Fischer) inner product:
`(Q*(D) P)(0) = ⟨Q, P⟩_F = ∑_α α! c_α(P) conj(c_α(Q))`. Note that `MvPolynomial.fischerInner`
is conjugate-linear in its first argument and linear in its second, so
`⟨P, Q⟩_a = fischerInner Q P`. -/
theorem eval_zero_diffOp_conj_eq_fischerInner {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval 0 (MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) Q) P) =
      MvPolynomial.fischerInner Q P := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_diffOp_eq_fischerBilin,
    MvPolynomial.fischerInner_eq_fischerBilin_map_conj]

/-- Adjointness of multiplication and conjugated differentiation under the apolar inner product:
`⟨g, Q*(D) f⟩_F = ⟨Q · g, f⟩_F`. -/
theorem fischerInner_diffOp_conj_eq_mul {d : ℕ} (Q f g : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.fischerInner g (MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) Q) f) =
      MvPolynomial.fischerInner (Q * g) f :=
  (MvPolynomial.fischerInner_mul_left Q g f).symm

/-! ### 2. Injectivity in the Homogeneous Case -/

private lemma isHomogeneous_map_star {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) :
    (MvPolynomial.map (starRingEnd ℂ) P).IsHomogeneous k := by
  intro α hα
  rw [MvPolynomial.coeff_map] at hα
  have hne : P.coeff α ≠ 0 := fun h ↦ hα (by simp [h])
  exact hP hne

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {d k j : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hjk : j ≠ k) :
    MvPolynomial.homogeneousComponent j P = 0 := by
  rw [MvPolynomial.homogeneousComponent_of_mem hP, ite_eq_right hjk]

private lemma homogeneousComponent_eq_self_of_isHomogeneous {d k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent k P = P :=
  MvPolynomial.homogeneousComponent_eq_self hP

/-- **Homogeneous-polynomial injectivity (Section 1 remark, line 159)**:
if `P ∈ ℂ[z₁, ..., z_d]` is nonzero and homogeneous of degree `k`, then `P*(D)(P · φ) = 0` implies
`φ = 0` for every entire function `φ : (Fin d → ℂ) → ℂ` (without any growth-order restriction). -/
theorem fischerOp_homogeneous_eq_zero {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP_hom : P.IsHomogeneous k) (hP_ne : P ≠ 0) {φ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hker : fischerOp (MvPolynomial.map (starRingEnd ℂ) P) P φ = 0) :
    φ = 0 := by
  apply Complex.eq_zero_of_forall_homogTaylorMvPoly_eq_zero hφ
  intro m
  let u : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z P * φ z
  have hu : Differentiable ℂ u := (differentiable_eval_mvPoly_local P).fun_mul hφ
  have hPstar_hom : (MvPolynomial.map (starRingEnd ℂ) P).IsHomogeneous k :=
    isHomogeneous_map_star hP_hom
  have hdiff0 : MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) P)
      (Complex.homogTaylorMvPoly u (m + k)) = 0 := by
    rw [← Complex.homogTaylorMvPoly_polyDiffOp hPstar_hom hu m]
    change Complex.homogTaylorMvPoly (fischerOp (MvPolynomial.map (starRingEnd ℂ) P) P φ) m = 0
    rw [hker, Complex.homogTaylorMvPoly_zero]
  have hu_mk : Complex.homogTaylorMvPoly u (m + k) = P * Complex.homogTaylorMvPoly φ m := by
    rw [Complex.homogTaylorMvPoly_mul_eval P hφ (m + k), Finset.sum_eq_single k]
    · rw [homogeneousComponent_eq_self_of_isHomogeneous hP_hom, Nat.add_sub_cancel]
    · intro j _ hjk
      rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne hP_hom hjk, zero_mul]
    · intro hk_not
      exact False.elim (hk_not (Finset.mem_range.mpr (by omega)))
  have hnorm_sq : MvPolynomial.fischerNorm (P * Complex.homogTaylorMvPoly φ m) ^ 2 = 0 := by
    have hinner : MvPolynomial.fischerInner (P * Complex.homogTaylorMvPoly φ m)
        (P * Complex.homogTaylorMvPoly φ m) = 0 := by
      rw [MvPolynomial.fischerInner_mul_left, ← hu_mk, hdiff0, MvPolynomial.fischerInner_zero_right]
    rw [MvPolynomial.fischerNorm_sq_eq_re_fischerInner, hinner, map_zero]
  have hprod_norm : MvPolynomial.fischerNorm (P * Complex.homogTaylorMvPoly φ m) = 0 :=
    sq_eq_zero_iff.mp hnorm_sq
  have hbomb :=
    MvPolynomial.mul_fischerNorm_le_fischerNorm_mul hP_hom (Complex.homogTaylorMvPoly φ m)
  rw [hprod_norm] at hbomb
  have hP_pos : 0 < MvPolynomial.fischerNorm P :=
    lt_of_le_of_ne (MvPolynomial.fischerNorm_nonneg P)
      (Ne.symm (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hP_ne))
  have hφm_zero : MvPolynomial.fischerNorm (Complex.homogTaylorMvPoly φ m) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hbomb hP_pos) (MvPolynomial.fischerNorm_nonneg _)
  exact MvPolynomial.fischerNorm_eq_zero_iff.mp hφm_zero

/-! ### 3. Section 5 Principal-Part Recurrence and Main Uniqueness (`Theorem \label{main}`) -/

private lemma fischerInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin d) ℂ) (q : ι → MvPolynomial (Fin d) ℂ) :
    MvPolynomial.fischerInner p (∑ i ∈ s, q i) = ∑ i ∈ s, MvPolynomial.fischerInner p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.fischerInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.fischerInner_add_right, ih]

private lemma homogeneousComponent_eq_zero_outside {d k β₁ β₂ : ℕ}
    {P : MvPolynomial (Fin d) ℂ}
    (hP_exp : P = (∑ n ∈ Finset.Icc β₁ β₂, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent k P)
    {j : ℕ} (hj_icc : j ∉ Finset.Icc β₁ β₂) (hjk : j ≠ k) :
    MvPolynomial.homogeneousComponent j P = 0 := by
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hα
  · conv_lhs => rw [hP_exp]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    have hsum0 : ∑ n ∈ Finset.Icc β₁ β₂, (MvPolynomial.homogeneousComponent n P).coeff α = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hne : α.degree ≠ n := by rw [hα]; intro h; exact hj_icc (h ▸ hn)
      rw [ite_eq_right hne]
    rw [hsum0, zero_add, MvPolynomial.coeff_homogeneousComponent,
      ite_eq_right (by rw [hα]; exact hjk)]
  · rfl

private lemma one_le_dim_of_homogeneousComponent_ne_zero {d k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin d) ℂ} (hPk : MvPolynomial.homogeneousComponent k P ≠ 0) :
    1 ≤ d := by
  by_contra hd0
  have hd : d = 0 := by omega
  subst hd
  apply hPk
  ext α
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hα0 : α = 0 := Subsingleton.elim α 0
  have hdeg0 : α.degree = 0 := by rw [hα0, map_zero]
  rw [ite_eq_right (by omega)]

/-- **Section 5 Cauchy--Schwarz recurrence (lines 616--643)**:
if `P ∈ ℂ[z₁, ..., z_d]` has no homogeneous components of degree `> k`, `φ` is entire, and
`P_k*(D)(P · φ) = 0`, then for every `m : ℕ`,
`‖P_k · φ_m‖_F ≤ ∑_{j ∈ E} ‖P_{k-j} · φ_{m+j}‖_F`,
where `E = {j ∈ {1, ..., k} | P_{k-j} ≠ 0}`. -/
theorem fischerNorm_principal_mul_le_sum {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hdeg : ∀ j > k, MvPolynomial.homogeneousComponent j P = 0)
    {φ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hker : fischerOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) P φ = 0)
    (m : ℕ) :
    MvPolynomial.fischerNorm
        (MvPolynomial.homogeneousComponent k P * Complex.homogTaylorMvPoly φ m) ≤
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ MvPolynomial.homogeneousComponent (k - j) P ≠ 0),
        MvPolynomial.fischerNorm
          (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j)) := by
  classical
  let Pk := MvPolynomial.homogeneousComponent k P
  let u : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z P * φ z
  let E : Finset ℕ :=
    (Finset.Icc 1 k).filter (fun j ↦ MvPolynomial.homogeneousComponent (k - j) P ≠ 0)
  have hu : Differentiable ℂ u := (differentiable_eval_mvPoly_local P).fun_mul hφ
  have hPk_hom : Pk.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k P
  have hPstar_hom : (MvPolynomial.map (starRingEnd ℂ) Pk).IsHomogeneous k :=
    isHomogeneous_map_star hPk_hom
  have hdiff0 : MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) Pk)
      (Complex.homogTaylorMvPoly u (m + k)) = 0 := by
    rw [← Complex.homogTaylorMvPoly_polyDiffOp hPstar_hom hu m]
    change Complex.homogTaylorMvPoly (fischerOp (MvPolynomial.map (starRingEnd ℂ) Pk) P φ) m = 0
    rw [hker, Complex.homogTaylorMvPoly_zero]
  have hu_mk : Complex.homogTaylorMvPoly u (m + k) =
      Pk * Complex.homogTaylorMvPoly φ m +
        ∑ j ∈ E,
          MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j) := by
    rw [Complex.homogTaylorMvPoly_mul_eval P hφ (m + k)]
    have htrunc : ∑ i ∈ Finset.range (m + k + 1),
        MvPolynomial.homogeneousComponent i P * Complex.homogTaylorMvPoly φ (m + k - i) =
        ∑ i ∈ Finset.range (k + 1),
          MvPolynomial.homogeneousComponent i P * Complex.homogTaylorMvPoly φ (m + k - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi_not ↦ ?_
      have hik : i > k := by
        rw [Finset.mem_range] at hi_not
        omega
      rw [hdeg i hik, zero_mul]
    rw [htrunc, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
    congr 1
    have hbij : ∑ i ∈ Finset.range k,
        MvPolynomial.homogeneousComponent i P * Complex.homogTaylorMvPoly φ (m + k - i) =
        ∑ j ∈ Finset.Icc 1 k,
          MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j) := by
      refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have h1 : k - (k - i) = i := by omega
        have h2 : m + k - i = m + (k - i) := by omega
        rw [h1, h2]
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_not ↦ ?_
    have hzero : MvPolynomial.homogeneousComponent (k - j) P = 0 := by
      by_contra hne
      exact hj_not (Finset.mem_filter.mpr ⟨hj, hne⟩)
    rw [hzero, zero_mul]
  have hinner0 : MvPolynomial.fischerInner (Pk * Complex.homogTaylorMvPoly φ m)
      (Complex.homogTaylorMvPoly u (m + k)) = 0 := by
    rw [MvPolynomial.fischerInner_mul_left, hdiff0, MvPolynomial.fischerInner_zero_right]
  rw [hu_mk, MvPolynomial.fischerInner_add_right, fischerInner_sum_right] at hinner0
  have hsq_eq : ((MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) ^ 2 : ℝ) : ℂ) =
      -(∑ j ∈ E, MvPolynomial.fischerInner (Pk * Complex.homogTaylorMvPoly φ m)
        (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j))) := by
    have h := eq_neg_of_add_eq_zero_left hinner0
    rw [MvPolynomial.fischerInner_self_eq_fischerNorm_sq] at h
    exact h
  have hsq_le : MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) ^ 2 ≤
      (∑ j ∈ E, MvPolynomial.fischerNorm
        (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j))) *
        MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) := by
    have hnorm_lhs :
        ‖((MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) ^ 2 : ℝ) : ℂ)‖ =
          MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) ^ 2
        = ‖-(∑ j ∈ E, MvPolynomial.fischerInner (Pk * Complex.homogTaylorMvPoly φ m)
            (MvPolynomial.homogeneousComponent (k - j) P *
              Complex.homogTaylorMvPoly φ (m + j)))‖ := by rw [← hnorm_lhs, hsq_eq]
      _ = ‖∑ j ∈ E, MvPolynomial.fischerInner (Pk * Complex.homogTaylorMvPoly φ m)
            (MvPolynomial.homogeneousComponent (k - j) P *
              Complex.homogTaylorMvPoly φ (m + j))‖ := norm_neg _
      _ ≤ ∑ j ∈ E, ‖MvPolynomial.fischerInner (Pk * Complex.homogTaylorMvPoly φ m)
            (MvPolynomial.homogeneousComponent (k - j) P *
              Complex.homogTaylorMvPoly φ (m + j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ E, MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) *
            MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent (k - j) P *
              Complex.homogTaylorMvPoly φ (m + j)) :=
          Finset.sum_le_sum fun j _ ↦ MvPolynomial.norm_fischerInner_le _ _
      _ = (∑ j ∈ E, MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent (k - j) P *
            Complex.homogTaylorMvPoly φ (m + j))) *
            MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) := by
          rw [← Finset.mul_sum, mul_comm]
  by_cases h0 : MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) = 0
  · rw [h0]
    exact Finset.sum_nonneg fun j _ ↦ MvPolynomial.fischerNorm_nonneg _
  · have hpos : 0 < MvPolynomial.fischerNorm (Pk * Complex.homogTaylorMvPoly φ m) :=
      lt_of_le_of_ne (MvPolynomial.fischerNorm_nonneg _) (Ne.symm h0)
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_right hsq_le hpos

/-- **Main uniqueness theorem (`Theorem` `\label{main}`, Section 3 & Section 5)**:
Let `β₁ ≤ β₂ < k` and let `P ∈ ℂ[z₁, ..., z_d]` have homogeneous expansion
`P = P_{β₁} + ⋯ + P_{β₂} + P_k` with `P_{β₁} ≠ 0` and `P_{β₂} ≠ 0`. Suppose there exist `τ ≤ k - 1`
and `C > 0` satisfying the Khavinson--Shapiro bound
`‖P_k g_m‖_F ≥ C (m + 1)^{τ/2} ‖g_m‖_F` for all `m ∈ ℕ` and homogeneous `g_m` of degree `m`.
If `φ : ℂᵈ → ℂ` is entire with `P_k*(D)(P · φ) = 0` and growth order strictly below
`2 (k - β₂) / (k - τ)` when `β₂ - τ ≥ 0`, or strictly below
`2 (k - β₁) / (k + β₂ - β₁ - τ)` when `β₂ - τ < 0`, then `φ = 0`. -/
theorem fischer_uniqueness_main {d k β₁ β₂ : ℕ}
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂k : β₂ < k)
    {P : MvPolynomial (Fin d) ℂ}
    (hP_exp : P = (∑ n ∈ Finset.Icc β₁ β₂, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent k P)
    (hP_β₁ : MvPolynomial.homogeneousComponent β₁ P ≠ 0)
    (hP_β₂ : MvPolynomial.homogeneousComponent β₂ P ≠ 0)
    {τ C : ℝ} (hτk : τ ≤ (k : ℝ) - 1) (hC : 0 < C)
    (hKS : ∀ (m : ℕ) (g : MvPolynomial (Fin d) ℂ), g.IsHomogeneous m →
      C * ((m : ℝ) + 1) ^ (τ / 2) * MvPolynomial.fischerNorm g ≤
        MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent k P * g))
    {φ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hord : Complex.mvEntireOrder φ <
      ((if 0 ≤ (β₂ : ℝ) - τ then
          2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ)
        else
          2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) : ℝ) : EReal))
    (hker : fischerOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) P φ = 0) :
    φ = 0 := by
  classical
  have hk_pos : 1 ≤ k := by omega
  have hP_k : MvPolynomial.homogeneousComponent k P ≠ 0 := by
    intro h0
    have h1 := hKS 0 (1 : MvPolynomial (Fin d) ℂ) (MvPolynomial.isHomogeneous_one (Fin d) ℂ)
    rw [h0, zero_mul, MvPolynomial.fischerNorm_zero] at h1
    have hnorm1 : MvPolynomial.fischerNorm (1 : MvPolynomial (Fin d) ℂ) = 1 := by
      have h1m : (1 : MvPolynomial (Fin d) ℂ) = MvPolynomial.monomial 0 1 := rfl
      rw [h1m, MvPolynomial.fischerNorm_monomial]
      simp
    rw [hnorm1, mul_one, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h1
    linarith
  have hd : 1 ≤ d := one_le_dim_of_homogeneousComponent_ne_zero hk_pos hP_k
  have hdeg : ∀ j > k, MvPolynomial.homogeneousComponent j P = 0 := fun j hj ↦
    homogeneousComponent_eq_zero_outside hP_exp
      (by rw [Finset.mem_Icc]; omega) (by omega)
  let E : Finset ℕ :=
    (Finset.Icc 1 k).filter (fun j ↦ MvPolynomial.homogeneousComponent (k - j) P ≠ 0)
  have hmem_min : k - β₂ ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [show k - (k - β₂) = β₂ by omega]
  have hmem_max : k - β₁ ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [show k - (k - β₁) = β₁ by omega]
  have hE : E.Nonempty := ⟨k - β₂, hmem_min⟩
  have hE_pos : ∀ e ∈ E, 0 < e := fun e he ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    omega
  have hE_bounds : ∀ e ∈ E, k - β₂ ≤ e ∧ e ≤ k - β₁ := by
    intro e he
    obtain ⟨he_icc, hne⟩ := Finset.mem_filter.mp he
    have he_le := (Finset.mem_Icc.mp he_icc).2
    have he_ge := (Finset.mem_Icc.mp he_icc).1
    have hmem_P : k - e ∈ Finset.Icc β₁ β₂ := by
      by_contra hnot
      exact hne (homogeneousComponent_eq_zero_outside hP_exp hnot (by omega))
    rw [Finset.mem_Icc] at hmem_P
    omega
  have hE_min : E.min' hE = k - β₂ := by
    apply le_antisymm
    · exact Finset.min'_le E _ hmem_min
    · exact (Finset.le_min'_iff E hE).mpr fun e he ↦ (hE_bounds e he).1
  have hE_max : E.max' hE = k - β₁ := by
    apply le_antisymm
    · exact (Finset.max'_le_iff E hE).mpr fun e he ↦ (hE_bounds e he).2
    · exact Finset.le_max' E _ hmem_max
  let a : ℕ → ℝ := fun m ↦ MvPolynomial.fischerNorm (Complex.homogTaylorMvPoly φ m)
  have ha : ∀ m, 0 ≤ a m := fun m ↦ MvPolynomial.fischerNorm_nonneg _
  let Dcoeff : ℕ → ℝ := fun n ↦
    ∑ α ∈ (MvPolynomial.homogeneousComponent n P).support,
      ‖(MvPolynomial.homogeneousComponent n P).coeff α‖ *
        Real.sqrt (MvPolynomial.multiFactorial α)
  let M_const : ℝ := ((1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2)) * ∑ j ∈ E, Dcoeff (k - j)
  let A : ℝ := max 1 (C⁻¹ * M_const)
  have hA : 1 ≤ A := le_max_left _ _
  have hrec : ∀ m : ℕ,
      a m ≤ A * ((m : ℝ) + 1) ^ (((β₂ : ℝ) - τ) / 2) *
        (E.image (fun j ↦ a (m + j))).max' (hE.image _) := by
    intro m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hks_m :=
      hKS m (Complex.homogTaylorMvPoly φ m) (Complex.isHomogeneous_homogTaylorMvPoly φ m)
    have hcs_m := fischerNorm_principal_mul_le_sum hdeg hφ hker m
    have hsum_bound :
        ∑ j ∈ E, MvPolynomial.fischerNorm
            (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j)) ≤
          M_const * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
            (E.image (fun j ↦ a (m + j))).max' (hE.image _) := by
      have hterm : ∀ j ∈ E,
          MvPolynomial.fischerNorm
            (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j)) ≤
          ((1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * Dcoeff (k - j)) *
            ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
            (E.image (fun s ↦ a (m + s))).max' (hE.image _) := by
        intro j hj
        have hbeau := MvPolynomial.fischerNorm_mul_le_beauzamy_of_isHomogeneous
          (MvPolynomial.homogeneousComponent_isHomogeneous (k - j) P)
          (Complex.isHomogeneous_homogTaylorMvPoly φ (m + j))
        have hj_le_k : j ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
        have hkj_le_β₂ : k - j ≤ β₂ := by have := (hE_bounds j hj).1; omega
        have h1mj_le : 1 + ((m + j : ℕ) : ℝ) ≤ (1 + (k : ℝ)) * ((m : ℝ) + 1) := by
          have hjr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_le_k
          have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast
          nlinarith
        have h1k_ge1 : 1 ≤ (1 + (k : ℝ)) * ((m : ℝ) + 1) := by
          have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hpow_le : (1 + ((m + j : ℕ) : ℝ)) ^ (((k - j : ℕ) : ℝ) / 2) ≤
            (1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) := by
          calc (1 + ((m + j : ℕ) : ℝ)) ^ (((k - j : ℕ) : ℝ) / 2)
              ≤ ((1 + (k : ℝ)) * ((m : ℝ) + 1)) ^ (((k - j : ℕ) : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) h1mj_le (by positivity)
            _ ≤ ((1 + (k : ℝ)) * ((m : ℝ) + 1)) ^ ((β₂ : ℝ) / 2) := by
                refine Real.rpow_le_rpow_of_exponent_le h1k_ge1 ?_
                have hkj_r : ((k - j : ℕ) : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hkj_le_β₂
                linarith
            _ = (1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) :=
                Real.mul_rpow (by positivity) (by positivity)
        have hmax_ge : a (m + j) ≤ (E.image (fun s ↦ a (m + s))).max' (hE.image _) :=
          Finset.le_max' (E.image (fun s ↦ a (m + s))) (a (m + j))
            (Finset.mem_image_of_mem (fun s ↦ a (m + s)) hj)
        have hDnn : 0 ≤ Dcoeff (k - j) := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hmax_nn : 0 ≤ (E.image (fun s ↦ a (m + s))).max' (hE.image _) :=
          (ha (m + j)).trans hmax_ge
        calc MvPolynomial.fischerNorm
              (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j))
            ≤ a (m + j) * (1 + ((m + j : ℕ) : ℝ)) ^ (((k - j : ℕ) : ℝ) / 2) *
                Dcoeff (k - j) := hbeau
          _ ≤ (E.image (fun s ↦ a (m + s))).max' (hE.image _) *
                ((1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2)) *
                Dcoeff (k - j) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hmax_ge hpow_le (Real.rpow_nonneg (by positivity) _) hmax_nn) hDnn
          _ = ((1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * Dcoeff (k - j)) *
                ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
                (E.image (fun s ↦ a (m + s))).max' (hE.image _) := by ring
      calc ∑ j ∈ E, MvPolynomial.fischerNorm
              (MvPolynomial.homogeneousComponent (k - j) P * Complex.homogTaylorMvPoly φ (m + j))
          ≤ ∑ j ∈ E, ((1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * Dcoeff (k - j)) *
              ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
              (E.image (fun s ↦ a (m + s))).max' (hE.image _) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ E, (1 + (k : ℝ)) ^ ((β₂ : ℝ) / 2) * Dcoeff (k - j)) *
              ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
              (E.image (fun s ↦ a (m + s))).max' (hE.image _) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = M_const * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
              (E.image (fun s ↦ a (m + s))).max' (hE.image _) := by
            dsimp only [M_const]; rw [Finset.mul_sum]
    have hcomb : C * ((m : ℝ) + 1) ^ (τ / 2) * a m ≤
        M_const * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
          (E.image (fun j ↦ a (m + j))).max' (hE.image _) :=
      hks_m.trans (hcs_m.trans hsum_bound)
    have hdiv_pos : 0 < C * ((m : ℝ) + 1) ^ (τ / 2) :=
      mul_pos hC (Real.rpow_pos_of_pos hm1_pos _)
    have hdiv := (le_div_iff₀' hdiv_pos).mpr hcomb
    have hrpow_div : ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) / ((m : ℝ) + 1) ^ (τ / 2) =
        ((m : ℝ) + 1) ^ (((β₂ : ℝ) - τ) / 2) := by
      rw [← Real.rpow_sub hm1_pos]
      congr 1; ring
    have hrhs_eq : M_const * ((m : ℝ) + 1) ^ ((β₂ : ℝ) / 2) *
        (E.image (fun j ↦ a (m + j))).max' (hE.image _) / (C * ((m : ℝ) + 1) ^ (τ / 2)) =
        (C⁻¹ * M_const) * ((m : ℝ) + 1) ^ (((β₂ : ℝ) - τ) / 2) *
          (E.image (fun j ↦ a (m + j))).max' (hE.image _) := by
      rw [← hrpow_div]
      field_simp [hC.ne', (Real.rpow_pos_of_pos hm1_pos (τ / 2)).ne']
    rw [hrhs_eq] at hdiv
    have hmax_nn : 0 ≤ (E.image (fun j ↦ a (m + j))).max' (hE.image _) := by
      obtain ⟨e, he⟩ := hE
      exact (ha (m + e)).trans (Finset.le_max' (E.image (fun j ↦ a (m + j))) (a (m + e))
        (Finset.mem_image_of_mem (fun j ↦ a (m + j)) he))
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hm1_pos.le _)) hmax_nn)
  set T : ℝ := if 0 ≤ (β₂ : ℝ) - τ then
      2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ)
    else
      2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ)
  have hord_nn : (0 : EReal) ≤ Complex.mvEntireOrder φ := Complex.mvEntireOrder_nonneg φ
  have hord_ne_bot : Complex.mvEntireOrder φ ≠ ⊥ := by
    intro hbot; rw [hbot] at hord_nn; exact absurd hord_nn (by decide)
  have hord_ne_top : Complex.mvEntireOrder φ ≠ ⊤ := ne_top_of_lt hord
  set ρ : ℝ := (Complex.mvEntireOrder φ).toReal
  have hρ_eq : Complex.mvEntireOrder φ = (ρ : EReal) :=
    (EReal.coe_toReal hord_ne_top hord_ne_bot).symm
  have hρ_nn : 0 ≤ ρ := by
    have : ((0 : ℝ) : EReal) ≤ (ρ : EReal) := hρ_eq ▸ hord_nn
    exact_mod_cast this
  have hρ_lt : ρ < T := by
    have : (ρ : EReal) < (T : EReal) := hρ_eq ▸ hord
    exact_mod_cast this
  have hε_exists : ∃ ε > 0, ρ + ε < T ∧ ρ + ε ≠ 2 := by
    by_cases hmid : (ρ + T) / 2 = 2
    · refine ⟨(T - ρ) / 4, by linarith, by linarith, by linarith⟩
    · refine ⟨(T - ρ) / 2, by linarith, by linarith, ?_⟩
      intro h2; exact hmid (by linarith)
  obtain ⟨ε, hε, hρε_lt, hρε_ne2⟩ := hε_exists
  have hρε_pos : 0 < ρ + ε := by linarith
  have hinv_ne : 1 / (ρ + ε) - 1 / 2 ≠ 0 := by
    intro h0
    have h1 : 1 / (ρ + ε) = 1 / 2 := sub_eq_zero.mp h0
    have h2 : ρ + ε = 2 := by
      have h1' : (ρ + ε)⁻¹ = (2 : ℝ)⁻¹ := by simpa [one_div] using h1
      exact inv_inj.mp h1'
    exact hρε_ne2 h2
  let σ : ℝ := (1 / (ρ + ε) - 1 / 2)⁻¹
  have hσ_ne : σ ≠ 0 := inv_ne_zero hinv_ne
  have hinv_σ : 1 / σ = 1 / (ρ + ε) - 1 / 2 := by
    dsimp only [σ]; rw [one_div, inv_inv]
  obtain ⟨A₀, hA₀, hstirl⟩ := Complex.exists_pos_fischerNorm_homogTaylorMvPoly_le_stirling
    hd hφ hρ_nn hρ_eq.le hε
  have hdec : ∀ m : ℕ, 0 < m →
      a m ≤ A₀ * (((m : ℝ) + ((d - 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) / Real.exp (1 / 2) ^ m) *
        (m : ℝ) ^ (-(m : ℝ) / σ) := by
    intro m hm
    have h1 := hstirl m hm
    have hmd : ((m + d - 1 : ℕ) : ℝ) = (m : ℝ) + ((d - 1 : ℕ) : ℝ) := by
      have hnat : m + d - 1 = m + (d - 1) := by omega
      rw [hnat, Nat.cast_add]
    have hexp : (m : ℝ) * (1 / 2 - 1 / (ρ + ε)) = -(m : ℝ) / σ := by
      rw [show -(m : ℝ) / σ = -(m : ℝ) * (1 / σ) by ring, hinv_σ]; ring
    simpa only [a, hmd, hexp] using h1
  have hcrit :
      (0 ≤ ((β₂ : ℝ) - τ) / 2 ∧ ((β₂ : ℝ) - τ) / 2 < (E.min' hE : ℝ) / σ) ∨
      (((β₂ : ℝ) - τ) / 2 < 0 ∧ ((β₂ : ℝ) - τ) / 2 < (E.max' hE : ℝ) / σ) := by
    by_cases hcase : 0 ≤ (β₂ : ℝ) - τ
    · left
      refine ⟨by linarith, ?_⟩
      have hT_eq : T = 2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ) := ite_eq_left hcase
      rw [hT_eq] at hρε_lt
      have hkt_pos : 0 < (k : ℝ) - τ := by linarith
      have hkβ₂_cast : (E.min' hE : ℝ) = (k : ℝ) - (β₂ : ℝ) := by
        rw [hE_min, Nat.cast_sub hβ₂k.le]
      rw [hkβ₂_cast, show ((k : ℝ) - (β₂ : ℝ)) / σ = ((k : ℝ) - (β₂ : ℝ)) * (1 / σ) by ring,
        hinv_σ, mul_sub]
      have h1 : (ρ + ε) * ((k : ℝ) - τ) < 2 * ((k : ℝ) - (β₂ : ℝ)) :=
        (lt_div_iff₀ hkt_pos).mp hρε_lt
      have h2 : ((k : ℝ) - τ) / 2 < ((k : ℝ) - (β₂ : ℝ)) * (1 / (ρ + ε)) := by
        rw [mul_one_div, lt_div_iff₀ hρε_pos]
        linarith
      linarith
    · right
      push Not at hcase
      refine ⟨by linarith, ?_⟩
      have hT_eq : T = 2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) :=
        ite_eq_right (not_le.mpr hcase)
      rw [hT_eq] at hρε_lt
      have hβ₁₂_r : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ₁₂
      have hden_pos : 0 < (k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ := by linarith
      have hkβ₁_cast : (E.max' hE : ℝ) = (k : ℝ) - (β₁ : ℝ) := by
        rw [hE_max, Nat.cast_sub (hβ₁₂.trans hβ₂k.le)]
      rw [hkβ₁_cast, show ((k : ℝ) - (β₁ : ℝ)) / σ = ((k : ℝ) - (β₁ : ℝ)) * (1 / σ) by ring,
        hinv_σ, mul_sub]
      have h1 : (ρ + ε) * ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) < 2 * ((k : ℝ) - (β₁ : ℝ)) :=
        (lt_div_iff₀ hden_pos).mp hρε_lt
      have h2 : ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) / 2 <
          ((k : ℝ) - (β₁ : ℝ)) * (1 / (ρ + ε)) := by
        rw [mul_one_div, lt_div_iff₀ hρε_pos]
        linarith
      linarith
  have hall0 : ∀ m : ℕ, a m = 0 :=
    lemma_seq ha hE hE_pos hA zero_le_one hA₀ (Real.exp_pos _) (Nat.cast_nonneg _)
      hσ_ne hrec hdec hcrit
  exact Complex.eq_zero_of_forall_homogTaylorMvPoly_eq_zero hφ fun m ↦
    MvPolynomial.fischerNorm_eq_zero_iff.mp (hall0 m)

/-! ### 4. Special Case `τ = 0` (`Theorem \label{mainSp}`) and Uniqueness Corollaries -/

/-- **Special uniqueness theorem (`Theorem` `\label{mainSp}`, Section 1)**:
Let `β < k` and let `P ∈ ℂ[z₁, ..., z_d]` be a polynomial of degree `k` with homogeneous expansion
`P = P_0 + ⋯ + P_β + P_k` (`P_k ≠ 0`). If `φ : ℂᵈ → ℂ` is an entire function of growth order
strictly less than `2 (k - β) / k` satisfying `P_k*(D)(P · φ) = 0`, then `φ = 0`.
(This handles both non-homogeneous `P`, via Bombieri's inequality and `fischer_uniqueness_main`
with `τ = 0`, and homogeneous `P = P_k`, via `fischerOp_homogeneous_eq_zero`.) -/
theorem fischer_uniqueness_special {d k β : ℕ} (hβk : β < k)
    {P : MvPolynomial (Fin d) ℂ}
    (hP_exp : P = (∑ n ∈ Finset.range (β + 1), MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent k P)
    (hP_k : MvPolynomial.homogeneousComponent k P ≠ 0)
    {φ : (Fin d → ℂ) → ℂ} (hφ : Differentiable ℂ φ)
    (hord : Complex.mvEntireOrder φ < ((2 * ((k : ℝ) - (β : ℝ)) / (k : ℝ) : ℝ) : EReal))
    (hker : fischerOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) P φ = 0) :
    φ = 0 := by
  classical
  let S : Finset ℕ :=
    (Finset.range (β + 1)).filter (fun n ↦ MvPolynomial.homogeneousComponent n P ≠ 0)
  by_cases hS : S.Nonempty
  · set β₁ : ℕ := S.min' hS
    set β₂ : ℕ := S.max' hS
    have hβ₁_mem : β₁ ∈ S := Finset.min'_mem S hS
    have hβ₂_mem : β₂ ∈ S := Finset.max'_mem S hS
    have hβ₁₂ : β₁ ≤ β₂ := Finset.min'_le S β₂ hβ₂_mem
    have hβ₂_le : β₂ ≤ β :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hβ₂_mem).1)
    have hβ₂k : β₂ < k := lt_of_le_of_lt hβ₂_le hβk
    have hP_β₁ : MvPolynomial.homogeneousComponent β₁ P ≠ 0 := (Finset.mem_filter.mp hβ₁_mem).2
    have hP_β₂ : MvPolynomial.homogeneousComponent β₂ P ≠ 0 := (Finset.mem_filter.mp hβ₂_mem).2
    have hP_exp' : P = (∑ n ∈ Finset.Icc β₁ β₂, MvPolynomial.homogeneousComponent n P) +
        MvPolynomial.homogeneousComponent k P := by
      conv_lhs => rw [hP_exp]
      congr 1
      have hsub1 : S ⊆ Finset.range (β + 1) := Finset.filter_subset _ _
      have hsub2 : S ⊆ Finset.Icc β₁ β₂ := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
      have h1 : ∑ n ∈ Finset.range (β + 1), MvPolynomial.homogeneousComponent n P =
          ∑ n ∈ S, MvPolynomial.homogeneousComponent n P := by
        symm
        refine Finset.sum_subset hsub1 fun n hn hn_not ↦ ?_
        by_contra hne
        exact hn_not (Finset.mem_filter.mpr ⟨hn, hne⟩)
      have h2 : ∑ n ∈ Finset.Icc β₁ β₂, MvPolynomial.homogeneousComponent n P =
          ∑ n ∈ S, MvPolynomial.homogeneousComponent n P := by
        symm
        refine Finset.sum_subset hsub2 fun n hn hn_not ↦ ?_
        have hn_lt : n < β + 1 := by
          have := (Finset.mem_Icc.mp hn).2; omega
        by_contra hne
        exact hn_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hne⟩)
      rw [h1, h2]
    have hC_pos : 0 < MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent k P) :=
      lt_of_le_of_ne (MvPolynomial.fischerNorm_nonneg _)
        (Ne.symm (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hP_k))
    have hKS : ∀ (m : ℕ) (g : MvPolynomial (Fin d) ℂ), g.IsHomogeneous m →
        MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent k P) *
          ((m : ℝ) + 1) ^ ((0 : ℝ) / 2) * MvPolynomial.fischerNorm g ≤
          MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent k P * g) := by
      intro m g _
      rw [zero_div, Real.rpow_zero, mul_one]
      exact MvPolynomial.mul_fischerNorm_le_fischerNorm_mul
        (MvPolynomial.homogeneousComponent_isHomogeneous k P) g
    have hτk : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have hord' : Complex.mvEntireOrder φ <
        ((if 0 ≤ (β₂ : ℝ) - (0 : ℝ) then
            2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - (0 : ℝ))
          else
            2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - (0 : ℝ)) : ℝ) : EReal) := by
      have hcond : 0 ≤ (β₂ : ℝ) - (0 : ℝ) := by simp
      rw [ite_eq_left hcond, sub_zero]
      refine hord.trans_le ?_
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hβ_le : (β₂ : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ₂_le
      have hle : 2 * ((k : ℝ) - (β : ℝ)) / (k : ℝ) ≤ 2 * ((k : ℝ) - (β₂ : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hk_pos.le
      exact_mod_cast hle
    exact fischer_uniqueness_main hβ₁₂ hβ₂k hP_exp' hP_β₁ hP_β₂ hτk hC_pos hKS hφ hord' hker
  · have hsum0 : ∑ n ∈ Finset.range (β + 1), MvPolynomial.homogeneousComponent n P = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      by_contra hne
      exact hS ⟨n, Finset.mem_filter.mpr ⟨hn, hne⟩⟩
    rw [hsum0, zero_add] at hP_exp
    have hP_hom : P.IsHomogeneous k := by
      rw [hP_exp]; exact MvPolynomial.homogeneousComponent_isHomogeneous k P
    have hP_ne : P ≠ 0 := by rw [hP_exp]; exact hP_k
    have hker' : fischerOp (MvPolynomial.map (starRingEnd ℂ) P) P φ = 0 := by
      rwa [← hP_exp] at hker
    exact fischerOp_homogeneous_eq_zero hP_hom hP_ne hφ hker'

private lemma mvEntireOrder_sub_lt_of_lt {d : ℕ} {q₁ q₂ : (Fin d → ℂ) → ℂ} {T : ℝ}
    (hq₁ : Differentiable ℂ q₁) (hq₂ : Differentiable ℂ q₂)
    (hord₁ : Complex.mvEntireOrder q₁ < (T : EReal))
    (hord₂ : Complex.mvEntireOrder q₂ < (T : EReal)) :
    Complex.mvEntireOrder (q₂ - q₁) < (T : EReal) := by
  have h1_ne_bot : Complex.mvEntireOrder q₁ ≠ ⊥ := fun h ↦ by
    have := Complex.mvEntireOrder_nonneg q₁; rw [h] at this; exact absurd this (by decide)
  have h2_ne_bot : Complex.mvEntireOrder q₂ ≠ ⊥ := fun h ↦ by
    have := Complex.mvEntireOrder_nonneg q₂; rw [h] at this; exact absurd this (by decide)
  let ρ : ℝ := max (Complex.mvEntireOrder q₁).toReal (Complex.mvEntireOrder q₂).toReal
  have hρ₁ : Complex.mvEntireOrder q₁ ≤ (ρ : EReal) := by
    rw [← EReal.coe_toReal (ne_top_of_lt hord₁) h1_ne_bot]
    exact_mod_cast le_max_left _ _
  have hρ₂ : Complex.mvEntireOrder q₂ ≤ (ρ : EReal) := by
    rw [← EReal.coe_toReal (ne_top_of_lt hord₂) h2_ne_bot]
    exact_mod_cast le_max_right _ _
  have hρ_nn : 0 ≤ ρ := by
    have h0 : ((0 : ℝ) : EReal) ≤ (ρ : EReal) := (Complex.mvEntireOrder_nonneg q₁).trans hρ₁
    exact_mod_cast h0
  have hρ_lt : (ρ : EReal) < (T : EReal) := by
    have hlt1 : (Complex.mvEntireOrder q₁).toReal < T := by
      have : ((Complex.mvEntireOrder q₁).toReal : EReal) < (T : EReal) := by
        rwa [EReal.coe_toReal (ne_top_of_lt hord₁) h1_ne_bot]
      exact_mod_cast this
    have hlt2 : (Complex.mvEntireOrder q₂).toReal < T := by
      have : ((Complex.mvEntireOrder q₂).toReal : EReal) < (T : EReal) := by
        rwa [EReal.coe_toReal (ne_top_of_lt hord₂) h2_ne_bot]
      exact_mod_cast this
    exact_mod_cast max_lt hlt1 hlt2
  exact (Complex.mvEntireOrder_sub_le hq₂.continuous hq₁.continuous hρ_nn hρ₂ hρ₁).trans_lt hρ_lt

/-- **Uniqueness of Fischer decompositions under Khavinson--Shapiro bounds**:
under the polynomial and Khavinson--Shapiro hypotheses of `fischer_uniqueness_main`, if
`P · q₁ + r₁ = P · q₂ + r₂` with entire `q₁, q₂, r₁, r₂`, `P_k*(D) r₁ = P_k*(D) r₂ = 0`, and both
`q₁` and `q₂` have growth order strictly below the threshold of `Theorem` `\label{main}`, then
`q₁ = q₂` and `r₁ = r₂`. -/
theorem fischerDecomp_unique_main {d k β₁ β₂ : ℕ}
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂k : β₂ < k)
    {P : MvPolynomial (Fin d) ℂ}
    (hP_exp : P = (∑ n ∈ Finset.Icc β₁ β₂, MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent k P)
    (hP_β₁ : MvPolynomial.homogeneousComponent β₁ P ≠ 0)
    (hP_β₂ : MvPolynomial.homogeneousComponent β₂ P ≠ 0)
    {τ C : ℝ} (hτk : τ ≤ (k : ℝ) - 1) (hC : 0 < C)
    (hKS : ∀ (m : ℕ) (g : MvPolynomial (Fin d) ℂ), g.IsHomogeneous m →
      C * ((m : ℝ) + 1) ^ (τ / 2) * MvPolynomial.fischerNorm g ≤
        MvPolynomial.fischerNorm (MvPolynomial.homogeneousComponent k P * g))
    {q₁ q₂ r₁ r₂ : (Fin d → ℂ) → ℂ}
    (hq₁ : Differentiable ℂ q₁) (hq₂ : Differentiable ℂ q₂)
    (hr₁ : Differentiable ℂ r₁) (hr₂ : Differentiable ℂ r₂)
    (hord₁ : Complex.mvEntireOrder q₁ <
      ((if 0 ≤ (β₂ : ℝ) - τ then
          2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ)
        else
          2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) : ℝ) : EReal))
    (hord₂ : Complex.mvEntireOrder q₂ <
      ((if 0 ≤ (β₂ : ℝ) - τ then
          2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ)
        else
          2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) : ℝ) : EReal))
    (heq : ∀ z, MvPolynomial.eval z P * q₁ z + r₁ z = MvPolynomial.eval z P * q₂ z + r₂ z)
    (hQ₁ : Complex.polyDiffOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) r₁ = 0)
    (hQ₂ : Complex.polyDiffOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) r₂ = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hord_sub := mvEntireOrder_sub_lt_of_lt hq₁ hq₂ hord₁ hord₂
  have hker := fischerOp_sub_eq_zero_of_fischerDecomp_eq hr₁ hr₂ heq hQ₁ hQ₂
  have hsub0 := fischer_uniqueness_main hβ₁₂ hβ₂k hP_exp hP_β₁ hP_β₂ hτk hC hKS
    (hq₂.sub hq₁) hord_sub hker
  exact fischerDecomp_eq_of_sub_eq_zero heq hsub0

/-- **Uniqueness of Fischer decompositions in the `τ = 0` case (`Theorem` `\label{mainSp}`)**:
if `P = P_0 + ⋯ + P_β + P_k` (`β < k`, `P_k ≠ 0`) and `P · q₁ + r₁ = P · q₂ + r₂` with entire
`q₁, q₂, r₁, r₂`, `P_k*(D) r₁ = P_k*(D) r₂ = 0`, and `q₁, q₂` of growth order strictly below
`2 (k - β) / k`, then `q₁ = q₂` and `r₁ = r₂`. -/
theorem fischerDecomp_unique_special {d k β : ℕ} (hβk : β < k)
    {P : MvPolynomial (Fin d) ℂ}
    (hP_exp : P = (∑ n ∈ Finset.range (β + 1), MvPolynomial.homogeneousComponent n P) +
      MvPolynomial.homogeneousComponent k P)
    (hP_k : MvPolynomial.homogeneousComponent k P ≠ 0)
    {q₁ q₂ r₁ r₂ : (Fin d → ℂ) → ℂ}
    (hq₁ : Differentiable ℂ q₁) (hq₂ : Differentiable ℂ q₂)
    (hr₁ : Differentiable ℂ r₁) (hr₂ : Differentiable ℂ r₂)
    (hord₁ : Complex.mvEntireOrder q₁ < ((2 * ((k : ℝ) - (β : ℝ)) / (k : ℝ) : ℝ) : EReal))
    (hord₂ : Complex.mvEntireOrder q₂ < ((2 * ((k : ℝ) - (β : ℝ)) / (k : ℝ) : ℝ) : EReal))
    (heq : ∀ z, MvPolynomial.eval z P * q₁ z + r₁ z = MvPolynomial.eval z P * q₂ z + r₂ z)
    (hQ₁ : Complex.polyDiffOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) r₁ = 0)
    (hQ₂ : Complex.polyDiffOp (MvPolynomial.map (starRingEnd ℂ)
      (MvPolynomial.homogeneousComponent k P)) r₂ = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hord_sub := mvEntireOrder_sub_lt_of_lt hq₁ hq₂ hord₁ hord₂
  have hker := fischerOp_sub_eq_zero_of_fischerDecomp_eq hr₁ hr₂ heq hQ₁ hQ₂
  have hsub0 := fischer_uniqueness_special hβk hP_exp hP_k (hq₂.sub hq₁) hord_sub hker
  exact fischerDecomp_eq_of_sub_eq_zero heq hsub0

end Papers.arxiv_2403_10419
