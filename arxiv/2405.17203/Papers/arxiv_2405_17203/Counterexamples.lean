module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Multivariate Mond-Pecaric
   Method with Applications to Hypercomplex Function Sobolev Embedding", arXiv:2405.17203,
   https://arxiv.org/abs/2405.17203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17203.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt

/-!
# Counterexamples and Discrepancy Witnesses (`arXiv:2405.17203v2`)

Formal counterexamples on concrete bounded self-adjoint operators on `EuclideanSpace ℂ (Fin 2)`
and `EuclideanSpace ℂ (Fin 1)` witnessing the three formalization notes documented in
`README.md#formalization-notes` for Shih-Yu Chang, *Multivariate Mond-Pecaric Method with
Applications to Hypercomplex Function Sobolev Embedding* (`arXiv:2405.17203v2`).

## Main declarations

- `symMatOp2`, `symMatOp2_apply`: real symmetric `2 × 2` operator on `EuclideanSpace ℂ (Fin 2)`.
- `counterexample_ratio_noncommuting`: refutes multivariate ratio lower bounds without
  commutativity via `B₁ = diag(1, 9)`, `B₂ = [[5, 4], [4, 5]]`, `f(x) = x₀ + 4 x₁`, and
  `g(x) = (x₀ + x₁)²` (`-1212 / 25 < 0` at `v = ![-3, 8]`).
- `counterexample_diff_noncommuting`: refutes fundamental/difference upper bounds without
  commutativity via `B₁ = diag(1, 26)`, `B₂ = [[35, 30], [30, 35]]`, `f(x) = x₀ / 20 + x₁ / 10`,
  and `g(x) = (x₀ + x₁) ^ (1 / 2)` (Rayleigh quotient `-8997 / 5785 > -39 / 25` at
  `v = ![-16, -10]`).
- `counterexample_sobolev_constant_depends_on_f`, `counterexample_lemma_c2_depends_on_h`,
  `counterexample_lemma_c3_depends_on_f`: refute independence of `C₁`, `C₂`, `C₃` from `f` and `h`
  using the shift family `f_C(x) = x₀ + C` and constant scaling `h(x) = t³`.
- `counterexample_cor3_extraneous_x`: refutes the literal `x_i` factor in the difference-type
  power, logarithmic, and exponential lower bounds on `n = 1`, `A = 1`, `x₀ = 2 ∈ [1, 2]`.

## Source correspondence

Refutes literal formulations in `MultivariateMP_Linear_v2.tex` (`arXiv:2405.17203v2`) as
summarized in `README.md#formalization-notes`:
- Note 1 (`thm: main 2.3`, `thm:main 2.4`, `cor: special cases of g func`, `thm: 2.9`,
  `cor: 2.11-14`, `thm: cor 2.15`): `counterexample_ratio_noncommuting`,
  `counterexample_diff_noncommuting`.
- Note 2 (`lma: C p/q` L773, `lma: C p q` L795, `thm: Sobolev Inequality for Hypercomplex
  Function` L809): `counterexample_lemma_c2_depends_on_h`, `counterexample_lemma_c3_depends_on_f`,
  `counterexample_sobolev_constant_depends_on_f`.
- Note 3 (`cor: 2.17 ext` L645--697): `counterexample_cor3_extraneous_x`.
-/

public section

namespace Papers.arxiv_2405_17203

open scoped ComplexStarModule InnerProductSpace

section Helpers

/-- Real symmetric `2 × 2` operator `(x₀, x₁) ↦ (a x₀ + b x₁, b x₀ + d x₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def symMatOp2 (a b d : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]

/-- Pointwise evaluation formula for `symMatOp2`. -/
@[simp, grind =]
theorem symMatOp2_apply (a b d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    symMatOp2 a b d x =
      WithLp.toLp 2 ![(a : ℂ) * x 0 + (b : ℂ) * x 1, (b : ℂ) * x 0 + (d : ℂ) * x 1] := by
  ext i
  fin_cases i <;> simp [symMatOp2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma symMatOp2_isSelfAdjoint (a b d : ℝ) : IsSelfAdjoint (symMatOp2 a b d) := by
  have hm : IsSelfAdjoint !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact hm.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

private lemma symMatOp2_add (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    symMatOp2 a₁ b₁ d₁ + symMatOp2 a₂ b₂ d₂ = symMatOp2 (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  simp only [symMatOp2, ← map_add]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma symMatOp2_sub (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    symMatOp2 a₁ b₁ d₁ - symMatOp2 a₂ b₂ d₂ = symMatOp2 (a₁ - a₂) (b₁ - b₂) (d₁ - d₂) := by
  simp only [symMatOp2, ← map_sub]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma symMatOp2_real_smul (r a b d : ℝ) :
    r • symMatOp2 a b d = symMatOp2 (r * a) (r * b) (r * d) := by
  ext x i
  fin_cases i <;> simp [symMatOp2_apply, Complex.real_smul] <;> ring

private lemma symMatOp2_comp_self (a b d : ℝ) :
    symMatOp2 a b d ∘L symMatOp2 a b d =
      symMatOp2 (a * a + b * b) (b * (a + d)) (b * b + d * d) := by
  change symMatOp2 a b d * symMatOp2 a b d = _
  simp only [symMatOp2, ← map_mul]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma symMatOp2_one :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = symMatOp2 1 0 1 := by
  rw [symMatOp2, ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma symMatOp2_re_inner (a b d : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    RCLike.re ⟪symMatOp2 a b d x, x⟫_ℂ =
      (a * (x 0).re ^ 2 + 2 * b * (x 0).re * (x 1).re + d * (x 1).re ^ 2) +
        (a * (x 0).im ^ 2 + 2 * b * (x 0).im * (x 1).im + d * (x 1).im ^ 2) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, symMatOp2_apply]
  simp only [RCLike.re_to_complex, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma quad2_nonneg {a b d u v : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : b ^ 2 ≤ a * d) :
    0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb : b = 0 := by nlinarith
    subst hb
    nlinarith [sq_nonneg v]
  · have h1 : 0 ≤ (a * u + b * v) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (a * d - b ^ 2) * v ^ 2 := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg v)
    have hprod : a * (a * u ^ 2 + 2 * b * u * v + d * v ^ 2) =
        (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 := by ring
    nlinarith

private lemma symMatOp2_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : b ^ 2 ≤ a * d) :
    0 ≤ symMatOp2 a b d := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨symMatOp2_isSelfAdjoint a b d, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, symMatOp2_re_inner]
  exact add_nonneg (quad2_nonneg ha hd hdet) (quad2_nonneg ha hd hdet)

private lemma symMatOp2_spectrum_subset_Icc {a b d m M : ℝ}
    (hm0 : 0 ≤ a - m) (hm1 : 0 ≤ d - m) (hmdet : b ^ 2 ≤ (a - m) * (d - m))
    (hM0 : 0 ≤ M - a) (hM1 : 0 ≤ M - d) (hMdet : b ^ 2 ≤ (M - a) * (M - d)) :
    spectrum ℝ (symMatOp2 a b d) ⊆ Set.Icc m M := by
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    (symMatOp2_isSelfAdjoint a b d) m M]
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg, symMatOp2_one, symMatOp2_real_smul, mul_one, mul_zero, symMatOp2_sub,
      sub_zero]
    exact symMatOp2_nonneg hm0 hm1 hmdet
  · rw [← sub_nonneg, symMatOp2_one, symMatOp2_real_smul, mul_one, mul_zero, symMatOp2_sub,
      zero_sub]
    have hneg : (-b) ^ 2 ≤ (M - a) * (M - d) := by simpa only [neg_sq] using hMdet
    exact symMatOp2_nonneg hM0 hM1 hneg

private lemma re_inner_real_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (v : E) :
    RCLike.re ⟪(r • (1 : E →L[ℂ] E)) v, v⟫_ℂ = r * ‖v‖ ^ 2 := by
  rw [← Complex.coe_smul r (1 : E →L[ℂ] E), smul_apply, one_apply_eq_self, inner_smul_left,
    Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq]

private lemma not_le_of_re_inner_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S T : E →L[ℂ] E} (v : E)
    (h : RCLike.re ⟪T v, v⟫_ℂ < RCLike.re ⟪S v, v⟫_ℂ) : ¬ (S ≤ T) := by
  intro hST
  have hpos : (0 : E →L[ℂ] E) ≤ T - S := sub_nonneg.mpr hST
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hpos
  have hv := hpos.2 v
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub] at hv
  linarith

private lemma not_smul_one_le_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {a b : ℝ} (h : b < a) :
    ¬ (a • (1 : H →L[ℂ] H) ≤ b • (1 : H →L[ℂ] H)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine not_le_of_re_inner_lt v ?_
  rw [re_inner_real_smul_one, re_inner_real_smul_one]
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

private lemma cfc_rpow_smul_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) (q : ℝ) :
    (c • (1 : H →L[ℂ] H)) ^ q = (c ^ q) • (1 : H →L[ℂ] H) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  have hnn : 0 ≤ algebraMap ℝ (H →L[ℂ] H) c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc zero_le_one
  rw [CFC.rpow_eq_cfc_real hnn, cfc_algebraMap]

private lemma cfcLog_smul_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℝ) :
    CFC.log (c • (1 : H →L[ℂ] H)) = (Real.log c) • (1 : H →L[ℂ] H) := by
  change cfc Real.log (c • (1 : H →L[ℂ] H)) = (Real.log c) • (1 : H →L[ℂ] H)
  rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma exp_smul_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℝ) :
    NormedSpace.exp (c • (1 : H →L[ℂ] H)) = (Real.exp c) • (1 : H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint (c • (1 : H →L[ℂ] H)) := by
    rw [← Complex.coe_smul, IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_one]
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one]

private lemma pi_fin_one_sum_apply {n : ℕ} {α : Type*} [AddCommMonoid α]
    (g : (Fin n → Fin 1) → α) : (∑ j : Fin n → Fin 1, g j) = g (fun _ ↦ 0) := by
  refine Finset.sum_eq_single (fun _ ↦ 0) (fun j _ hj ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_univ _)))
  exact False.elim (hj (Subsingleton.elim j (fun _ ↦ 0)))

private lemma box_fin2_iff (m₀ m₁ M₀ M₁ : ℝ) (x : Fin 2 → ℝ) :
    x ∈ box ![m₀, m₁] ![M₀, M₁] ↔ (m₀ ≤ x 0 ∧ x 0 ≤ M₀) ∧ (m₁ ≤ x 1 ∧ x 1 ≤ M₁) := by
  rw [mem_box_iff, Fin.forall_fin_two]
  rfl

private lemma box_fin1_iff (m₀ M₀ : ℝ) (x : Fin 1 → ℝ) :
    x ∈ box ![m₀] ![M₀] ↔ m₀ ≤ x 0 ∧ x 0 ≤ M₀ := by
  rw [mem_box_iff]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

private lemma partialDeriv_affine_fin1 (C : ℝ) (x : Fin 1 → ℝ) :
    partialDeriv (fun y : Fin 1 → ℝ ↦ y 0 + C) 0 x = 1 := by
  rw [partialDeriv_apply]
  have hf : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 + C)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.add_const C
  rw [hf.fderiv]
  simp

end Helpers

section Erratum1Ratio

private lemma ratio_scalar_lower_bound (x : Fin 2 → ℝ) (hx : x ∈ box ![1, 1] ![9, 9]) :
    (13 / 100 : ℝ) ≤ (x 0 + 4 * x 1) / (x 0 + x 1) ^ 2 := by
  rw [box_fin2_iff] at hx
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  have hden : 0 < (x 0 + x 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hden]
  have h1 : 13 * (x 0 + x 1) ^ 2 ≤ 13 * (9 + x 1) ^ 2 + 100 * (x 0 - 9) := by
    nlinarith [sq_nonneg (x 0 - 9)]
  have h2 : 13 * (9 + x 1) ^ 2 + 100 * (x 0 - 9) ≤ 100 * (x 0 + 4 * x 1) := by
    have hdiff : 100 * (x 0 + 4 * x 1) - (13 * (9 + x 1) ^ 2 + 100 * (x 0 - 9)) =
        (x 1 - 1) * (153 - 13 * x 1) := by ring
    have hprod : 0 ≤ (x 1 - 1) * (153 - 13 * x 1) := by nlinarith
    linarith
  linarith

/-- **Ratio counterexample without commutativity.**
On `H = EuclideanSpace ℂ (Fin 2)` with `n = 2`, `k = fun _ ↦ 1` (`![1, 1]`),
`w = fun _ _ ↦ 1`, `Φ = fun _ ↦ PositiveLinearMap.id`, `B₁ = diag(1, 9)`,
`B₂ = [[5, 4], [4, 5]]`, `f(x) = x₀ + 4 x₁`, and `g(x) = (x₀ + x₁)²`, all non-commutativity
hypotheses of the multivariate Mond-Pečarić ratio lower bounds hold with
`boxMin ((x₀ + 4 x₁) / g(x)) ![1, 1] ![9, 9] = 13 / 100`, yet
`(13 / 100) • (B₁ + B₂)² ≤ B₁ + 4 • B₂` fails at `v = ![-3, 8]`, where the quadratic form
difference evaluates to `-1212 / 25 < 0`. -/
theorem counterexample_ratio_noncommuting :
    let H := EuclideanSpace ℂ (Fin 2)
    let m : Fin 2 → ℝ := ![1, 1]
    let M : Fin 2 → ℝ := ![9, 9]
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let w : (i : Fin 2) → Fin (k i) → ℝ := fun _ _ ↦ 1
    let Φ : ((i : Fin 2) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H)) :=
      fun _ ↦ PositiveLinearMap.id ℂ (H →L[ℂ] H)
    let B₁ : H →L[ℂ] H := symMatOp2 1 0 9
    let B₂ : H →L[ℂ] H := symMatOp2 5 4 5
    let A : (i : Fin 2) → Fin (k i) → (H →L[ℂ] H) := fun i _ ↦ ![B₁, B₂] i
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + 4 * x 1
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 + x 1) ^ (2 : ℝ)
    let fOp : H →L[ℂ] H := ∑ j, prodWeight w j • Φ j (A 0 (j 0) + (4 : ℝ) • A 1 (j 1))
    let gOp : H →L[ℂ] H := (avgOp A Φ w 0 + avgOp A Φ w 1) ^ (2 : ℝ)
    let v : H := WithLp.toLp 2 ![(-3 : ℂ), (8 : ℂ)]
    (∀ i, m i < M i) ∧
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i)) ∧
      ¬ Commute (A 0 0) (A 1 0) ∧
      (∀ i, IsProbVec (w i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      ContinuousOn f (box m M) ∧
      ContinuousOn g (box m M) ∧
      (∀ x ∈ box m M, 0 < g x) ∧
      boxMin (fun x ↦ f x / g x) m M = 13 / 100 ∧
      RCLike.re ⟪(fOp - (13 / 100 : ℝ) • gOp) v, v⟫_ℂ = -1212 / 25 ∧
      ¬ ((boxMin (fun x ↦ f x / g x) m M) • gOp ≤ fOp) := by
  intro H m M k w Φ B₁ B₂ A f g fOp gOp v
  have hmM : ∀ i, m i < M i := by intro i; fin_cases i <;> norm_num [m, M]
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := by
    intro i l
    fin_cases i <;> exact symMatOp2_isSelfAdjoint _ _ _
  have hB1_spec : spectrum ℝ B₁ ⊆ Set.Icc 1 9 :=
    symMatOp2_spectrum_subset_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hB2_spec : spectrum ℝ B₂ ⊆ Set.Icc 1 9 :=
    symMatOp2_spectrum_subset_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i) := by
    intro i l
    fin_cases i
    · exact hB1_spec
    · exact hB2_spec
  have hnc : ¬ Commute (A 0 0) (A 1 0) := by
    intro hcomm
    have h12 : (B₁ ∘L B₂) = (B₂ ∘L B₁) := hcomm
    have hev := congrArg (fun T : H →L[ℂ] H ↦
      ((T (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)])) 1).re) h12
    change ((B₁ (B₂ (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]))) 1).re =
      ((B₂ (B₁ (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]))) 1).re at hev
    rw [show B₁ = symMatOp2 1 0 9 from rfl, show B₂ = symMatOp2 5 4 5 from rfl] at hev
    dsimp only [H] at hev
    simp at hev
  have hw : ∀ i, IsProbVec (w i) := by
    intro i
    rw [isProbVec_iff]
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    simp [w]
  have hΦ : ∀ j, Φ j 1 = 1 := fun _ ↦ rfl
  have hf_cont : ContinuousOn f (box m M) :=
    ((continuous_apply 0).continuousOn).add
      (continuousOn_const.mul (continuous_apply 1).continuousOn)
  have hg_cont : ContinuousOn g (box m M) :=
    (((continuous_apply 0).continuousOn).add (continuous_apply 1).continuousOn).rpow_const
      fun x hx ↦ Or.inl (by
        rw [box_fin2_iff] at hx
        linarith)
  have hg_pos : ∀ x ∈ box m M, 0 < g x := by
    intro x hx
    rw [box_fin2_iff] at hx
    exact Real.rpow_pos_of_pos (by linarith) 2
  have hratio_cont : ContinuousOn (fun x ↦ f x / g x) (box m M) :=
    hf_cont.div hg_cont fun x hx ↦ (hg_pos x hx).ne'
  have hmin : boxMin (fun x ↦ f x / g x) m M = 13 / 100 := by
    refine le_antisymm ?_ ?_
    · have hx91 : ![9, 1] ∈ box m M := by
        rw [box_fin2_iff]
        norm_num [m, M]
      have hle := boxMin_le hratio_cont hx91
      have hval : f ![9, 1] / g ![9, 1] = 13 / 100 := by
        norm_num [f, g, Real.rpow_natCast]
      linarith
    · rw [boxMin_def]
      refine le_csInf ((box_nonempty fun i ↦ (hmM i).le).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hbd := ratio_scalar_lower_bound x hx
      have h2 : (x 0 + x 1) ^ (2 : ℝ) = (x 0 + x 1) ^ 2 := by
        simpa only [Real.rpow_natCast] using
          congrArg ((x 0 + x 1) ^ ·) (by norm_num : (2 : ℝ) = ((2 : ℕ) : ℝ))
      dsimp only [f, g]
      rw [h2]
      exact hbd
  have havg0 : avgOp A Φ w 0 = B₁ := by
    rw [avgOp_apply, pi_fin_one_sum_apply]
    simp [prodWeight_apply, w, Φ, A]
  have havg1 : avgOp A Φ w 1 = B₂ := by
    rw [avgOp_apply, pi_fin_one_sum_apply]
    simp [prodWeight_apply, w, Φ, A]
  have hfOp : fOp = symMatOp2 21 16 29 := by
    dsimp [fOp]
    rw [pi_fin_one_sum_apply]
    simp only [prodWeight_apply, Fin.prod_univ_two, w, mul_one, one_smul, Φ,
      PositiveLinearMap.id_apply, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show B₁ = symMatOp2 1 0 9 from rfl, show B₂ = symMatOp2 5 4 5 from rfl,
      symMatOp2_real_smul, symMatOp2_add]
    norm_num
  have hgOp : gOp = symMatOp2 52 80 212 := by
    dsimp [gOp]
    rw [havg0, havg1]
    have hS : B₁ + B₂ = symMatOp2 6 4 14 := by
      rw [show B₁ = symMatOp2 1 0 9 from rfl, show B₂ = symMatOp2 5 4 5 from rfl, symMatOp2_add]
      norm_num
    have hS_nn : 0 ≤ symMatOp2 6 4 14 :=
      symMatOp2_nonneg (by norm_num) (by norm_num) (by norm_num)
    rw [hS, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast _ 2 hS_nn, sq]
    change symMatOp2 6 4 14 ∘L symMatOp2 6 4 14 = symMatOp2 52 80 212
    rw [symMatOp2_comp_self]
    norm_num
  have hdiff : fOp - (13 / 100 : ℝ) • gOp = symMatOp2 (356 / 25) (28 / 5) (36 / 25) := by
    rw [hfOp, hgOp, symMatOp2_real_smul, symMatOp2_sub]
    norm_num
  have hquad : RCLike.re ⟪(fOp - (13 / 100 : ℝ) • gOp) v, v⟫_ℂ = -1212 / 25 := by
    rw [hdiff]
    change RCLike.re ⟪symMatOp2 (356 / 25) (28 / 5) (36 / 25) v, v⟫_ℂ = -1212 / 25
    rw [symMatOp2_re_inner]
    simp only [v]
    norm_num
  have hnot : ¬ ((boxMin (fun x ↦ f x / g x) m M) • gOp ≤ fOp) := by
    rw [hmin]
    intro hle
    have hpos : (0 : H →L[ℂ] H) ≤ fOp - (13 / 100 : ℝ) • gOp := sub_nonneg.mpr hle
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hpos
    have hv := hpos.2 v
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hquad] at hv
    norm_num at hv
  exact ⟨hmM, hA_sa, hA_spec, hnc, hw, hΦ, hf_cont, hg_cont, hg_pos, hmin, hquad, hnot⟩

end Erratum1Ratio

section Erratum1Diff

private lemma diff_quad_bound (x₀ x₁ : ℝ) (hx₀ : 1 ≤ x₀ ∧ x₀ ≤ 26) (hx₁ : 5 ≤ x₁ ∧ x₁ ≤ 65) :
    (x₀ / 20 + x₁ / 10 + 39 / 25) ^ 2 ≤ x₀ + x₁ := by
  set Q : ℝ → ℝ → ℝ := fun u v ↦ u + v - (u / 20 + v / 10 + 39 / 25) ^ 2
  have hQ_y : ∀ u, Q u x₁ = ((65 - x₁) * Q u 5 + (x₁ - 5) * Q u 65) / 60 +
      (x₁ - 5) * (65 - x₁) / 100 := by
    intro u
    dsimp [Q]
    ring
  have hQ_x5 : Q x₀ 5 = ((26 - x₀) * Q 1 5 + (x₀ - 1) * Q 26 5) / 25 +
      (x₀ - 1) * (26 - x₀) / 400 := by
    dsimp [Q]
    ring
  have hQ_x65 : Q x₀ 65 = ((26 - x₀) * Q 1 65 + (x₀ - 1) * Q 26 65) / 25 +
      (x₀ - 1) * (26 - x₀) / 400 := by
    dsimp [Q]
    ring
  have h15 : 0 ≤ Q 1 5 := by dsimp [Q]; norm_num
  have h26_5 : 0 ≤ Q 26 5 := by dsimp [Q]; norm_num
  have h1_65 : 0 ≤ Q 1 65 := by dsimp [Q]; norm_num
  have h26_65 : 0 ≤ Q 26 65 := by dsimp [Q]; norm_num
  have hQx5_nn : 0 ≤ Q x₀ 5 := by
    rw [hQ_x5]
    nlinarith [hx₀.1, hx₀.2]
  have hQx65_nn : 0 ≤ Q x₀ 65 := by
    rw [hQ_x65]
    nlinarith [hx₀.1, hx₀.2]
  have hQ_nn : 0 ≤ Q x₀ x₁ := by
    rw [hQ_y]
    nlinarith [hx₁.1, hx₁.2]
  dsimp [Q] at hQ_nn
  linarith

private lemma diff_scalar_upper_bound (x : Fin 2 → ℝ) (hx : x ∈ box ![1, 5] ![26, 65]) :
    x 0 / 20 + x 1 / 10 - (x 0 + x 1) ^ (1 / 2 : ℝ) ≤ -(39 / 25) := by
  rw [box_fin2_iff] at hx
  have hq := diff_quad_bound (x 0) (x 1) hx.1 hx.2
  have hsqrt : x 0 / 20 + x 1 / 10 + 39 / 25 ≤ Real.sqrt (x 0 + x 1) :=
    Real.le_sqrt_of_sq_le hq
  rw [← Real.sqrt_eq_rpow]
  linarith

/-- **Difference / fundamental counterexample without commutativity.**
On `H = EuclideanSpace ℂ (Fin 2)` with `n = 2`, `k = fun _ ↦ 1` (`![1, 1]`),
`w = fun _ _ ↦ 1`, `Φ = fun _ ↦ PositiveLinearMap.id`, `B₁ = diag(1, 26)` (spectrum in `[1, 26]`),
`B₂ = [[35, 30], [30, 35]]` (spectrum in `[5, 65]`), `f(x) = x₀ / 20 + x₁ / 10`,
`g(x) = (x₀ + x₁) ^ (1 / 2)`, and `α = 1`, we have
`(B₁ + B₂)^{1/2} = [[72/13, 30/13], [30/13, 97/13]]` and
`boxMax (f - g) ![1, 5] ![26, 65] ≤ -39 / 25 < -8997 / 5785`, whereas at `v = ![-16, -10]` the
Rayleigh quotient of `B₁ / 20 + B₂ / 10 - (B₁ + B₂)^{1/2}` equals `-8997 / 5785`. This refutes
the fundamental `F(u, v) = u - v`, affine `α = 1`, `q = 1 / 2` power, and difference upper bounds
when commutativity is omitted. -/
theorem counterexample_diff_noncommuting :
    let H := EuclideanSpace ℂ (Fin 2)
    let m : Fin 2 → ℝ := ![1, 5]
    let M : Fin 2 → ℝ := ![26, 65]
    let k : Fin 2 → ℕ := fun _ ↦ 1
    let w : (i : Fin 2) → Fin (k i) → ℝ := fun _ _ ↦ 1
    let Φ : ((i : Fin 2) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H)) :=
      fun _ ↦ PositiveLinearMap.id ℂ (H →L[ℂ] H)
    let B₁ : H →L[ℂ] H := symMatOp2 1 0 26
    let B₂ : H →L[ℂ] H := symMatOp2 35 30 35
    let A : (i : Fin 2) → Fin (k i) → (H →L[ℂ] H) := fun i _ ↦ ![B₁, B₂] i
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 / 20 + x 1 / 10
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 + x 1) ^ (1 / 2 : ℝ)
    let fOp : H →L[ℂ] H :=
      ∑ j, prodWeight w j • Φ j ((1 / 20 : ℝ) • A 0 (j 0) + (1 / 10 : ℝ) • A 1 (j 1))
    let gOp : H →L[ℂ] H := (avgOp A Φ w 0 + avgOp A Φ w 1) ^ (1 / 2 : ℝ)
    let v : H := WithLp.toLp 2 ![(-16 : ℂ), (-10 : ℂ)]
    (∀ i, m i < M i) ∧
      (∀ i, 0 ≤ m i) ∧
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i)) ∧
      ¬ Commute (A 0 0) (A 1 0) ∧
      (∀ i, IsProbVec (w i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      ContinuousOn f (box m M) ∧
      ContinuousOn g (box m M) ∧
      gOp = symMatOp2 (72 / 13) (30 / 13) (97 / 13) ∧
      boxMax (fun x ↦ f x - g x) m M ≤ -(39 / 25) ∧
      boxMax (fun x ↦ f x - g x) m M < -(8997 / 5785) ∧
      RCLike.re ⟪(fOp - gOp) v, v⟫_ℂ / ‖v‖ ^ 2 = -(8997 / 5785) ∧
      ¬ (fOp ≤ (1 : ℝ) • gOp + (boxMax (fun x ↦ f x - g x) m M) • (1 : H →L[ℂ] H)) ∧
      ¬ (fOp - gOp ≤ (boxMax (fun x ↦ f x - g x) m M) • (1 : H →L[ℂ] H)) := by
  intro H m M k w Φ B₁ B₂ A f g fOp gOp v
  have hmM : ∀ i, m i < M i := by intro i; fin_cases i <;> norm_num [m, M]
  have hm0 : ∀ i, 0 ≤ m i := by intro i; fin_cases i <;> norm_num [m]
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := by
    intro i l
    fin_cases i <;> exact symMatOp2_isSelfAdjoint _ _ _
  have hB1_spec : spectrum ℝ B₁ ⊆ Set.Icc 1 26 :=
    symMatOp2_spectrum_subset_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hB2_spec : spectrum ℝ B₂ ⊆ Set.Icc 5 65 :=
    symMatOp2_spectrum_subset_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m i) (M i) := by
    intro i l
    fin_cases i
    · exact hB1_spec
    · exact hB2_spec
  have hnc : ¬ Commute (A 0 0) (A 1 0) := by
    intro hcomm
    have h12 : (B₁ ∘L B₂) = (B₂ ∘L B₁) := hcomm
    have hev := congrArg (fun T : H →L[ℂ] H ↦
      ((T (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)])) 1).re) h12
    change ((B₁ (B₂ (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]))) 1).re =
      ((B₂ (B₁ (WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]))) 1).re at hev
    rw [show B₁ = symMatOp2 1 0 26 from rfl, show B₂ = symMatOp2 35 30 35 from rfl] at hev
    dsimp only [H] at hev
    simp at hev
  have hw : ∀ i, IsProbVec (w i) := by
    intro i
    rw [isProbVec_iff]
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    simp [w]
  have hΦ : ∀ j, Φ j 1 = 1 := fun _ ↦ rfl
  have hf_cont : ContinuousOn f (box m M) :=
    (((continuous_apply 0).continuousOn).div_const 20).add
      (((continuous_apply 1).continuousOn).div_const 10)
  have hg_cont : ContinuousOn g (box m M) :=
    (((continuous_apply 0).continuousOn).add (continuous_apply 1).continuousOn).rpow_const
      fun x hx ↦ Or.inl (by rw [box_fin2_iff] at hx; linarith)
  have havg0 : avgOp A Φ w 0 = B₁ := by
    rw [avgOp_apply, pi_fin_one_sum_apply]
    simp [prodWeight_apply, w, Φ, A]
  have havg1 : avgOp A Φ w 1 = B₂ := by
    rw [avgOp_apply, pi_fin_one_sum_apply]
    simp [prodWeight_apply, w, Φ, A]
  have hS : avgOp A Φ w 0 + avgOp A Φ w 1 = symMatOp2 36 30 61 := by
    rw [havg0, havg1]
    rw [show B₁ = symMatOp2 1 0 26 from rfl, show B₂ = symMatOp2 35 30 35 from rfl, symMatOp2_add]
    norm_num
  have hS_nn : 0 ≤ symMatOp2 36 30 61 :=
    symMatOp2_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hgOp : gOp = symMatOp2 (72 / 13) (30 / 13) (97 / 13) := by
    dsimp [gOp]
    rw [hS, ← CFC.sqrt_eq_rpow]
    have hR_nn : 0 ≤ symMatOp2 (72 / 13) (30 / 13) (97 / 13) :=
      symMatOp2_nonneg (by norm_num) (by norm_num) (by norm_num)
    have hR_sq : symMatOp2 (72 / 13) (30 / 13) (97 / 13) ∘L
        symMatOp2 (72 / 13) (30 / 13) (97 / 13) = symMatOp2 36 30 61 := by
      rw [symMatOp2_comp_self]
      norm_num
    exact ((ContinuousLinearMap.eq_cfcSqrt_iff hS_nn).mpr ⟨hR_nn, hR_sq⟩).symm
  have hmax_le : boxMax (fun x ↦ f x - g x) m M ≤ -(39 / 25) := by
    rw [boxMax_def]
    refine csSup_le ((box_nonempty fun i ↦ (hmM i).le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact diff_scalar_upper_bound x hx
  have hmax_lt : boxMax (fun x ↦ f x - g x) m M < -(8997 / 5785) :=
    lt_of_le_of_lt hmax_le (by norm_num)
  have hfOp : fOp = symMatOp2 (71 / 20) 3 (24 / 5) := by
    dsimp [fOp]
    rw [pi_fin_one_sum_apply]
    simp only [prodWeight_apply, Fin.prod_univ_two, w, mul_one, one_smul, Φ,
      PositiveLinearMap.id_apply, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show B₁ = symMatOp2 1 0 26 from rfl, show B₂ = symMatOp2 35 30 35 from rfl,
      symMatOp2_real_smul, symMatOp2_real_smul, symMatOp2_add]
    norm_num
  have hdiff : fOp - gOp = symMatOp2 (-517 / 260) (9 / 13) (-173 / 65) := by
    rw [hfOp, hgOp, symMatOp2_sub]
    norm_num
  have hv_norm : ‖v‖ ^ 2 = 356 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_ofNat]
    norm_num
  have hinner : RCLike.re ⟪(fOp - gOp) v, v⟫_ℂ = -35988 / 65 := by
    rw [hdiff]
    change RCLike.re ⟪symMatOp2 (-517 / 260) (9 / 13) (-173 / 65) v, v⟫_ℂ = -35988 / 65
    rw [symMatOp2_re_inner]
    simp only [v]
    norm_num
  have hray : RCLike.re ⟪(fOp - gOp) v, v⟫_ℂ / ‖v‖ ^ 2 = -(8997 / 5785) := by
    rw [hinner, hv_norm]
    norm_num
  have hnot_sub : ¬ (fOp - gOp ≤ (boxMax (fun x ↦ f x - g x) m M) • (1 : H →L[ℂ] H)) := by
    refine not_le_of_re_inner_lt v ?_
    rw [re_inner_real_smul_one, hinner, hv_norm]
    linarith
  have hnot_add :
      ¬ (fOp ≤ (1 : ℝ) • gOp + (boxMax (fun x ↦ f x - g x) m M) • (1 : H →L[ℂ] H)) := by
    intro hle
    apply hnot_sub
    rw [one_smul] at hle
    exact sub_le_iff_le_add'.mpr hle
  exact ⟨hmM, hm0, hA_sa, hA_spec, hnc, hw, hΦ, hf_cont, hg_cont, hgOp,
    hmax_le, hmax_lt, hray, hnot_add, hnot_sub⟩

end Erratum1Diff

section Erratum2Sobolev

/-- **Sobolev constant `C₁` depends on `f`.**
On `H = EuclideanSpace ℂ (Fin 1)`, `n = 1`, `k = fun _ ↦ 1` (`![1]`), `w = fun _ _ ↦ 1`,
`Φ = fun _ ↦ PositiveLinearMap.id`, `m = 3`, `p = 2`, `q = 6`, `box ![1] ![2]`, and
`A = fun _ _ ↦ 1`, for every `C > 0` the smooth function `f_C(x) = x₀ + C` has constant gradient
norm `|f_C'(x)| = 1 > 0` on `[1, 2]`, yet `(avgEval |f_C|^p)^{1/p} = (1 + C) • 1` exceeds
`C • (avgEval |f_C'|^q)^{1/q} = C • 1`. Hence no constant `C₁` independent of `f` satisfies the
hypercomplex Sobolev inequality. -/
theorem counterexample_sobolev_constant_depends_on_f :
    let H := EuclideanSpace ℂ (Fin 1)
    let m : ℕ := 3
    let p : ℝ := 2
    let q : ℝ := (m : ℝ) * p / ((m : ℝ) - p)
    let m₀ : Fin 1 → ℝ := ![1]
    let M₀ : Fin 1 → ℝ := ![2]
    let k : Fin 1 → ℕ := fun _ ↦ 1
    let w : (i : Fin 1) → Fin (k i) → ℝ := fun _ _ ↦ 1
    let Φ : ((i : Fin 1) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H)) :=
      fun _ ↦ PositiveLinearMap.id ℂ (H →L[ℂ] H)
    let A : (i : Fin 1) → Fin (k i) → (H →L[ℂ] H) := fun _ _ ↦ 1
    (1 < m) ∧ (1 < p) ∧ (p < (m : ℝ)) ∧ (q = 6) ∧
      (∀ i, m₀ i < M₀ i) ∧
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m₀ i) (M₀ i)) ∧
      (∀ i, IsProbVec (w i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      (∀ C : ℝ, 0 < C →
        let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 + C
        let lhs : H →L[ℂ] H :=
          (∑ j, prodWeight w j •
            Φ j (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) ^ p)) ^ (1 / p)
        let rhs : H →L[ℂ] H :=
          (∑ j, prodWeight w j •
            Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)
        ContDiff ℝ ⊤ f ∧
          (∀ x ∈ box m₀ M₀, (1 : ℝ) ≤ gradNorm f x) ∧
          lhs = (1 + C) • (1 : H →L[ℂ] H) ∧
          rhs = (1 : H →L[ℂ] H) ∧
          ¬ (lhs ≤ C • rhs)) ∧
      ¬ (∃ C₁ : ℝ, ∀ f : (Fin 1 → ℝ) → ℝ,
        ContDiff ℝ ⊤ f →
        (∃ δ > 0, ∀ x ∈ box m₀ M₀, δ ≤ gradNorm f x) →
        (∑ j, prodWeight w j •
          Φ j (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) ^ p)) ^ (1 / p) ≤
          C₁ • (∑ j, prodWeight w j •
            Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)) := by
  intro H m p q m₀ M₀ k w Φ A
  have hm_gt : 1 < m := by norm_num [m]
  have hp_gt : 1 < p := by norm_num [p]
  have hp_lt : p < (m : ℝ) := by norm_num [p, m]
  have hq_eq : q = 6 := by norm_num [q, m, p]
  have hmM : ∀ i, m₀ i < M₀ i := fun i ↦ by fin_cases i; norm_num [m₀, M₀]
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := fun _ _ ↦ IsSelfAdjoint.one _
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m₀ i) (M₀ i) := by
    intro i l
    fin_cases i
    change spectrum ℝ (1 : H →L[ℂ] H) ⊆ Set.Icc 1 2
    rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
      (IsSelfAdjoint.one _) 1 2]
    refine ⟨by rw [one_smul], ?_⟩
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)
  have hw : ∀ i, IsProbVec (w i) := by
    intro i
    rw [isProbVec_iff]
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    simp [w]
  have hΦ : ∀ j, Φ j 1 = 1 := fun _ ↦ rfl
  have hforC : ∀ C : ℝ, 0 < C →
      let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 + C
      let lhs : H →L[ℂ] H :=
        (∑ j, prodWeight w j •
          Φ j (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) ^ p)) ^ (1 / p)
      let rhs : H →L[ℂ] H :=
        (∑ j, prodWeight w j •
          Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)
      ContDiff ℝ ⊤ f ∧
        (∀ x ∈ box m₀ M₀, (1 : ℝ) ≤ gradNorm f x) ∧
        lhs = (1 + C) • (1 : H →L[ℂ] H) ∧
        rhs = (1 : H →L[ℂ] H) ∧
        ¬ (lhs ≤ C • rhs) := by
    intro C hC f lhs rhs
    have hf_smooth : ContDiff ℝ ⊤ f :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.add
        contDiff_const
    have hgrad : ∀ x, gradNorm f x = 1 := by
      intro x
      rw [gradNorm_apply, Fin.sum_univ_one, partialDeriv_affine_fin1 C x]
      norm_num
    have hgrad_bd : ∀ x ∈ box m₀ M₀, (1 : ℝ) ≤ gradNorm f x := fun x _ ↦ (hgrad x).ge
    have ha_sa : ∀ i : Fin 1, IsSelfAdjoint (1 : H →L[ℂ] H) := fun _ ↦ IsSelfAdjoint.one _
    have ha_comm : ∀ i j : Fin 1, Commute (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) :=
      fun _ _ ↦ Commute.refl _
    have hspec_one : ∀ x ∈ CStarAlgebra.jointSpectrum (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H)),
        x 0 = 1 := by
      intro x hx
      have hsub : CStarAlgebra.jointSpectrum (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H)) ⊆
          Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (1 : ℝ) 1 :=
        CStarAlgebra.jointSpectrum_subset_pi ha_sa fun _ ↦ ⟨by simp, by simp⟩
      have hmem := hsub hx 0 (Set.mem_univ 0)
      exact le_antisymm hmem.2 hmem.1
    have hf_cont_all : Continuous f := (continuous_apply 0).add continuous_const
    have habs_f : CFC.abs (CStarAlgebra.jointCfc f (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H))) =
        (1 + C) • (1 : H →L[ℂ] H) := by
      rw [CStarAlgebra.cfcAbs_jointCfc ha_sa ha_comm hf_cont_all.continuousOn,
        ← CStarAlgebra.jointCfc_const ha_sa ha_comm (1 + C)]
      refine CStarAlgebra.jointCfc_congr fun x hx ↦ ?_
      simp only [f, hspec_one x hx]
      exact abs_of_pos (by linarith)
    have hlhs : lhs = (1 + C) • (1 : H →L[ℂ] H) := by
      dsimp [lhs]
      rw [pi_fin_one_sum_apply]
      simp only [prodWeight_apply, Fin.prod_univ_one, w, one_smul, Φ,
        PositiveLinearMap.id_apply, A]
      rw [habs_f, cfc_rpow_smul_one (by linarith) p,
        cfc_rpow_smul_one (Real.rpow_nonneg (by linarith) p) (1 / p)]
      have hexp : ((1 + C) ^ p) ^ (1 / p) = 1 + C := by
        rw [one_div]
        exact Real.rpow_rpow_inv (by linarith) (by norm_num [p])
      rw [hexp]
    have hop_deriv : opAbsDeriv f (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H)) = (1 : H →L[ℂ] H) := by
      have hpd_cont : ∀ i : Fin 1, ContinuousOn (partialDeriv f i)
          (CStarAlgebra.jointSpectrum (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H))) := by
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        rw [hi, show partialDeriv f 0 = fun _ ↦ (1 : ℝ) from funext (partialDeriv_affine_fin1 C)]
        exact continuousOn_const
      rw [opAbsDeriv_eq_jointCfc ha_sa ha_comm hpd_cont]
      calc CStarAlgebra.jointCfc (gradNorm f) (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H))
          = CStarAlgebra.jointCfc (1 : (Fin 1 → ℝ) → ℝ) (fun _ : Fin 1 ↦ (1 : H →L[ℂ] H)) :=
            CStarAlgebra.jointCfc_congr fun x _ ↦ hgrad x
        _ = 1 := CStarAlgebra.jointCfc_one ha_sa ha_comm
    have hrhs : rhs = (1 : H →L[ℂ] H) := by
      dsimp [rhs]
      rw [pi_fin_one_sum_apply]
      simp only [prodWeight_apply, Fin.prod_univ_one, w, one_smul, Φ,
        PositiveLinearMap.id_apply, A]
      rw [hop_deriv, CFC.one_rpow, CFC.one_rpow]
    have hnot : ¬ (lhs ≤ C • rhs) := by
      rw [hlhs, hrhs]
      exact not_smul_one_le_smul_one (by linarith : C < 1 + C)
    exact ⟨hf_smooth, hgrad_bd, hlhs, hrhs, hnot⟩
  have hno_const : ¬ (∃ C₁ : ℝ, ∀ f : (Fin 1 → ℝ) → ℝ,
      ContDiff ℝ ⊤ f →
      (∃ δ > 0, ∀ x ∈ box m₀ M₀, δ ≤ gradNorm f x) →
      (∑ j, prodWeight w j •
        Φ j (CFC.abs (CStarAlgebra.jointCfc f fun i ↦ A i (j i)) ^ p)) ^ (1 / p) ≤
        C₁ • (∑ j, prodWeight w j •
          Φ j ((opAbsDeriv f fun i ↦ A i (j i)) ^ q)) ^ (1 / q)) := by
    rintro ⟨C₁, hC₁⟩
    set C : ℝ := max C₁ 1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
    obtain ⟨hf_smooth, hgrad_bd, hlhs, hrhs, _⟩ := hforC C hCpos
    have hle := hC₁ (fun x ↦ x 0 + C) hf_smooth ⟨1, zero_lt_one, hgrad_bd⟩
    change (∑ j, prodWeight w j • Φ j (CFC.abs (CStarAlgebra.jointCfc (fun x ↦ x 0 + C)
      fun i ↦ A i (j i)) ^ p)) ^ (1 / p) ≤
      C₁ • (∑ j, prodWeight w j • Φ j ((opAbsDeriv (fun x ↦ x 0 + C)
      fun i ↦ A i (j i)) ^ q)) ^ (1 / q) at hle
    rw [hlhs, hrhs] at hle
    exact not_smul_one_le_smul_one (by linarith [le_max_left C₁ 1] : C₁ < 1 + C) hle
  exact ⟨hm_gt, hp_gt, hp_lt, hq_eq, hmM, hA_sa, hA_spec, hw, hΦ, hforC, hno_const⟩

/-- **Power-comparison constant `C₂` depends on `h`.**
With `m = 3`, `p = 2`, `q = 6`, and `X₁ = 1` on `EuclideanSpace ℂ (Fin 1)`, no constant `C₂ > 0`
depending only on `(p, q)` satisfies `C₂ • h(X₁) ≤ h(X₁)^{p/q}` for every positive continuous
function `h`. -/
theorem counterexample_lemma_c2_depends_on_h :
    let H := EuclideanSpace ℂ (Fin 1)
    let m : ℕ := 3
    let p : ℝ := 2
    let q : ℝ := (m : ℝ) * p / ((m : ℝ) - p)
    let X : Fin 1 → (H →L[ℂ] H) := fun _ ↦ 1
    ¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ h : (Fin 1 → ℝ) → ℝ,
      Continuous h →
      (∀ x, 0 < h x) →
      C₂ • CStarAlgebra.jointCfc h X ≤ (CStarAlgebra.jointCfc h X) ^ (p / q) := by
  intro H m p q X ⟨C₂, hC₂_pos, hC₂⟩
  set t : ℝ := C₂⁻¹ + 2
  have ht_gt_one : 1 < t := by
    have : 0 < C₂⁻¹ := inv_pos.mpr hC₂_pos
    linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  have hX_sa : ∀ i : Fin 1, IsSelfAdjoint (X i) := fun _ ↦ IsSelfAdjoint.one _
  have hX_comm : ∀ i j : Fin 1, Commute (X i) (X j) := fun _ _ ↦ Commute.refl _
  have hle_const := hC₂ (fun _ ↦ t ^ 3) continuous_const (fun _ ↦ by positivity)
  rw [CStarAlgebra.jointCfc_const hX_sa hX_comm (t ^ 3), smul_smul,
    cfc_rpow_smul_one (by positivity) (p / q)] at hle_const
  have hpq : p / q = 1 / 3 := by norm_num [q, m, p]
  rw [hpq] at hle_const
  have hpow : (t ^ 3) ^ (1 / 3 : ℝ) = t := by
    rw [show t ^ 3 = t ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast t 3).symm, one_div]
    exact Real.rpow_rpow_inv ht_pos.le (by norm_num)
  rw [hpow] at hle_const
  have hC2t : 1 < C₂ * t := by
    have h1 : C₂ * t = 1 + 2 * C₂ := by
      dsimp [t]
      field_simp [hC₂_pos.ne']
    linarith
  have ht_sq : t < t * t := lt_mul_of_one_lt_right ht_pos ht_gt_one
  have hlt : t < C₂ * t ^ 3 := by
    have h1 : t * t < C₂ * t * (t * t) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hC2t (mul_pos ht_pos ht_pos)
    linarith [show C₂ * t * (t * t) = C₂ * t ^ 3 by ring]
  exact not_smul_one_le_smul_one hlt hle_const

/-- **Pointwise gradient-dominance constant `C₃` depends on `f`.**
With `m = 3`, `p = 2`, `q = 6`, and spectrum point `x = ![1]`, the constant-shift family
`f_C(x) = x₀ + C` satisfies `|f_C'(1)| = 1 > 0` while `|f_C(1)|^p = (1 + C)^2`, so no constant
`C₃` independent of `f` satisfies `|f(λ)|^p ≤ C₃ |f'(λ)|^q`. -/
theorem counterexample_lemma_c3_depends_on_f :
    let m : ℕ := 3
    let p : ℝ := 2
    let q : ℝ := (m : ℝ) * p / ((m : ℝ) - p)
    let x : Fin 1 → ℝ := ![1]
    ¬ ∃ C₃ : ℝ, ∀ f : (Fin 1 → ℝ) → ℝ,
      ContDiff ℝ ⊤ f →
      (0 < gradNorm f x) →
      |f x| ^ p ≤ C₃ * gradNorm f x ^ q := by
  intro m p q x ⟨C₃, hC₃⟩
  set C : ℝ := max C₃ 1
  set f : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0 + C
  have hf_smooth : ContDiff ℝ ⊤ f :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff.add
      contDiff_const
  have hgrad : gradNorm f x = 1 := by
    rw [gradNorm_apply, Fin.sum_univ_one, partialDeriv_affine_fin1 C x]
    norm_num
  have hbd := hC₃ f hf_smooth (by rw [hgrad]; exact zero_lt_one)
  rw [hgrad, Real.one_rpow, mul_one] at hbd
  have hfx : f x = 1 + C := by simp [f, x]
  rw [hfx, abs_of_pos (by linarith [le_max_right C₃ 1])] at hbd
  have hp2 : (1 + C) ^ p = (1 + C) ^ 2 := by
    dsimp [p]
    norm_cast
  rw [hp2] at hbd
  have hC_ge1 : 1 ≤ C := le_max_right C₃ 1
  have hC_geC3 : C₃ ≤ C := le_max_left C₃ 1
  nlinarith

end Erratum2Sobolev

section Erratum3ExtraneousX

private lemma cor3_part1_boxMin :
    boxMin (fun x : Fin 1 → ℝ ↦ x 0 - (x 0) ^ (2 : ℝ)) ![1] ![2] = -2 := by
  have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ x 0 - (x 0) ^ (2 : ℝ)) (box ![1] ![2]) :=
    ((continuous_apply 0).continuousOn).sub
      (((continuous_apply 0).continuousOn).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  refine le_antisymm ?_ ?_
  · have hx2 : ![2] ∈ box ![1] ![2] := by
      rw [box_fin1_iff]
      norm_num
    have hle := boxMin_le hcont hx2
    have hval : (![2] : Fin 1 → ℝ) 0 - ((![2] : Fin 1 → ℝ) 0) ^ (2 : ℝ) = -2 := by
      norm_num [Real.rpow_natCast]
    linarith
  · rw [boxMin_def]
    refine le_csInf ((box_nonempty fun i ↦ by fin_cases i; norm_num).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [box_fin1_iff] at hx
    dsimp only
    have hpow : (x 0) ^ (2 : ℝ) = (x 0) ^ 2 := by
      simpa only [Real.rpow_natCast] using
        congrArg ((x 0) ^ ·) (by norm_num : (2 : ℝ) = ((2 : ℕ) : ℝ))
    rw [hpow]
    nlinarith [hx.1, hx.2]

private lemma cor3_part2_boxMin :
    boxMin (fun x : Fin 1 → ℝ ↦ x 0 - Real.log (x 0)) ![1] ![2] = 1 := by
  have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ x 0 - Real.log (x 0)) (box ![1] ![2]) :=
    ((continuous_apply 0).continuousOn).sub
      (Real.continuousOn_log.comp (continuous_apply 0).continuousOn fun x hx ↦ by
        rw [box_fin1_iff] at hx
        exact ne_of_gt (by linarith))
  refine le_antisymm ?_ ?_
  · have hx1 : ![1] ∈ box ![1] ![2] := by
      rw [box_fin1_iff]
      norm_num
    have hle := boxMin_le hcont hx1
    have hval : (![1] : Fin 1 → ℝ) 0 - Real.log ((![1] : Fin 1 → ℝ) 0) = 1 := by simp
    linarith
  · rw [boxMin_def]
    refine le_csInf ((box_nonempty fun i ↦ by fin_cases i; norm_num).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [box_fin1_iff] at hx
    dsimp only
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < x 0)
    linarith

private lemma cor3_part3_boxMin :
    boxMin (fun x : Fin 1 → ℝ ↦ x 0 - Real.exp (x 0)) ![1] ![2] = 2 - Real.exp 2 := by
  have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ x 0 - Real.exp (x 0)) (box ![1] ![2]) :=
    ((continuous_apply 0).continuousOn).sub
      (Real.continuous_exp.continuousOn.comp (continuous_apply 0).continuousOn
        fun _ _ ↦ Set.mem_univ _)
  refine le_antisymm ?_ ?_
  · have hx2 : ![2] ∈ box ![1] ![2] := by
      rw [box_fin1_iff]
      norm_num
    have hle := boxMin_le hcont hx2
    have hval : (![2] : Fin 1 → ℝ) 0 - Real.exp ((![2] : Fin 1 → ℝ) 0) = 2 - Real.exp 2 := by
      simp
    linarith
  · rw [boxMin_def]
    refine le_csInf ((box_nonempty fun i ↦ by fin_cases i; norm_num).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [box_fin1_iff] at hx
    dsimp only
    have hexp_diff : 2 - x 0 + 1 ≤ Real.exp (2 - x 0) := Real.add_one_le_exp (2 - x 0)
    have hexp_ge1 : 1 ≤ Real.exp (x 0) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul : Real.exp (x 0) * (2 - x 0) ≤ Real.exp 2 - Real.exp (x 0) := by
      have h1 : Real.exp (x 0) * (Real.exp (2 - x 0) - 1) = Real.exp 2 - Real.exp (x 0) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h2 : 2 - x 0 ≤ Real.exp (x 0) * (2 - x 0) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_ge1 (by linarith : 0 ≤ 2 - x 0)
    linarith

/-- **Extraneous `x_i` factor in the difference-type special-case corollaries.**
On `H = EuclideanSpace ℂ (Fin 1)`, `n = 1`, `k = fun _ ↦ 1` (`![1]`), `box ![1] ![2]`,
`A = fun _ _ ↦ 1`, `Φ = fun _ ↦ PositiveLinearMap.id`, `w = fun _ _ ↦ 1`, `β = ![1]`,
`f(x) = x₀`, and `x = ![2] ∈ box ![1] ![2]`, the literal lower-bound inequalities in the power
(`q = 2`), logarithmic (`log`), and exponential (`exp`) difference-type corollaries — which include
an extraneous `x_i` factor inside the operator sum — all fail:
- Power (`q = 2`): `1 - (2 * 1)² = -3 < -2 = boxMin (x₀ - x₀²) ![1] ![2]`.
- Logarithm (`log`): `1 - log(2 * 1) < 1 = boxMin (x₀ - log x₀) ![1] ![2]`.
- Exponential (`exp`): `1 - exp(2 * 1) < 2 - exp(2) = boxMin (x₀ - exp x₀) ![1] ![2]`. -/
theorem counterexample_cor3_extraneous_x :
    let H := EuclideanSpace ℂ (Fin 1)
    let m₀ : Fin 1 → ℝ := ![1]
    let M₀ : Fin 1 → ℝ := ![2]
    let k : Fin 1 → ℕ := fun _ ↦ 1
    let w : (i : Fin 1) → Fin (k i) → ℝ := fun _ _ ↦ 1
    let Φ : ((i : Fin 1) → Fin (k i)) → ((H →L[ℂ] H) →ₚ[ℂ] (H →L[ℂ] H)) :=
      fun _ ↦ PositiveLinearMap.id ℂ (H →L[ℂ] H)
    let A : (i : Fin 1) → Fin (k i) → (H →L[ℂ] H) := fun _ _ ↦ 1
    let β : Fin 1 → ℝ := ![1]
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let x : Fin 1 → ℝ := ![2]
    let litArg : H →L[ℂ] H := ∑ i, (β i * x i) • avgOp A Φ w i
    x ∈ box m₀ M₀ ∧
      (∀ i, 0 ≤ β i) ∧
      (∀ i, 0 < m₀ i) ∧
      (∀ i, m₀ i < M₀ i) ∧
      (∀ i l, IsSelfAdjoint (A i l)) ∧
      (∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m₀ i) (M₀ i)) ∧
      (∀ i, IsProbVec (w i)) ∧
      (∀ j, Φ j 1 = 1) ∧
      avgEval f A Φ w = (1 : H →L[ℂ] H) ∧
      litArg = (2 : ℝ) • (1 : H →L[ℂ] H) ∧
      boxMin (fun y ↦ y 0 - (y 0) ^ (2 : ℝ)) m₀ M₀ = -2 ∧
      avgEval f A Φ w - litArg ^ (2 : ℝ) = (-3 : ℝ) • (1 : H →L[ℂ] H) ∧
      ¬ ((boxMin (fun y ↦ y 0 - (y 0) ^ (2 : ℝ)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
          avgEval f A Φ w - litArg ^ (2 : ℝ)) ∧
      boxMin (fun y ↦ y 0 - Real.log (y 0)) m₀ M₀ = 1 ∧
      avgEval f A Φ w - CFC.log litArg = (1 - Real.log 2) • (1 : H →L[ℂ] H) ∧
      ¬ ((boxMin (fun y ↦ y 0 - Real.log (y 0)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
          avgEval f A Φ w - CFC.log litArg) ∧
      boxMin (fun y ↦ y 0 - Real.exp (y 0)) m₀ M₀ = 2 - Real.exp 2 ∧
      avgEval f A Φ w - NormedSpace.exp litArg = (1 - Real.exp 2) • (1 : H →L[ℂ] H) ∧
      ¬ ((boxMin (fun y ↦ y 0 - Real.exp (y 0)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
          avgEval f A Φ w - NormedSpace.exp litArg) := by
  intro H m₀ M₀ k w Φ A β f x litArg
  have hx : x ∈ box m₀ M₀ := by
    rw [box_fin1_iff]
    norm_num [x, m₀, M₀]
  have hβ : ∀ i, 0 ≤ β i := fun i ↦ by fin_cases i; norm_num [β]
  have hm_pos : ∀ i, 0 < m₀ i := fun i ↦ by fin_cases i; norm_num [m₀]
  have hmM : ∀ i, m₀ i < M₀ i := fun i ↦ by fin_cases i; norm_num [m₀, M₀]
  have hA_sa : ∀ i l, IsSelfAdjoint (A i l) := fun _ _ ↦ IsSelfAdjoint.one _
  have hA_spec : ∀ i l, spectrum ℝ (A i l) ⊆ Set.Icc (m₀ i) (M₀ i) := by
    intro i l
    fin_cases i
    change spectrum ℝ (1 : H →L[ℂ] H) ⊆ Set.Icc 1 2
    rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
      (IsSelfAdjoint.one _) 1 2]
    refine ⟨by rw [one_smul], ?_⟩
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (zero_le_one : (0 : H →L[ℂ] H) ≤ 1)
  have hw : ∀ i, IsProbVec (w i) := by
    intro i
    rw [isProbVec_iff]
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    simp [w]
  have hΦ : ∀ j, Φ j 1 = 1 := fun _ ↦ rfl
  have havgEval : avgEval f A Φ w = (1 : H →L[ℂ] H) := by
    rw [avgEval_apply, pi_fin_one_sum_apply]
    simp only [prodWeight_apply, Fin.prod_univ_one, w, one_smul, Φ,
      PositiveLinearMap.id_apply]
    have ha_sa : ∀ i : Fin 1, IsSelfAdjoint (A i 0) := fun i ↦ hA_sa i 0
    have ha_comm : ∀ i₁ i₂ : Fin 1, Commute (A i₁ 0) (A i₂ 0) := fun _ _ ↦ Commute.refl _
    have hproj : CStarAlgebra.jointCfc f (fun i : Fin 1 ↦ A i 0) = A 0 0 :=
      CStarAlgebra.jointCfc_proj ha_sa ha_comm 0
    simpa [A] using hproj
  have havgOp0 : avgOp A Φ w 0 = (1 : H →L[ℂ] H) := by
    rw [avgOp_apply, pi_fin_one_sum_apply]
    simp [prodWeight_apply, w, Φ, A]
  have hlitArg : litArg = (2 : ℝ) • (1 : H →L[ℂ] H) := by
    dsimp [litArg]
    rw [Fin.sum_univ_one, havgOp0]
    simp [β, x]
  have hp1_min := cor3_part1_boxMin
  have hp1_lhs : avgEval f A Φ w - litArg ^ (2 : ℝ) = (-3 : ℝ) • (1 : H →L[ℂ] H) := by
    rw [havgEval, hlitArg, cfc_rpow_smul_one (by norm_num) 2]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h2]
    module
  have hp1_not : ¬ ((boxMin (fun y ↦ y 0 - (y 0) ^ (2 : ℝ)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
      avgEval f A Φ w - litArg ^ (2 : ℝ)) := by
    rw [hp1_min, hp1_lhs]
    exact not_smul_one_le_smul_one (by norm_num)
  have hp2_min := cor3_part2_boxMin
  have hp2_lhs : avgEval f A Φ w - CFC.log litArg = (1 - Real.log 2) • (1 : H →L[ℂ] H) := by
    rw [havgEval, hlitArg, cfcLog_smul_one]
    module
  have hp2_not : ¬ ((boxMin (fun y ↦ y 0 - Real.log (y 0)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
      avgEval f A Φ w - CFC.log litArg) := by
    rw [hp2_min, hp2_lhs]
    exact not_smul_one_le_smul_one (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hp3_min := cor3_part3_boxMin
  have hp3_lhs : avgEval f A Φ w - NormedSpace.exp litArg =
      (1 - Real.exp 2) • (1 : H →L[ℂ] H) := by
    rw [havgEval, hlitArg, exp_smul_one]
    module
  have hp3_not : ¬ ((boxMin (fun y ↦ y 0 - Real.exp (y 0)) m₀ M₀) • (1 : H →L[ℂ] H) ≤
      avgEval f A Φ w - NormedSpace.exp litArg) := by
    rw [hp3_min, hp3_lhs]
    exact not_smul_one_le_smul_one (by norm_num)
  exact ⟨hx, hβ, hm_pos, hmM, hA_sa, hA_spec, hw, hΦ, havgEval, hlitArg,
    hp1_min, hp1_lhs, hp1_not, hp2_min, hp2_lhs, hp2_not, hp3_min, hp3_lhs, hp3_not⟩

end Erratum3ExtraneousX

end Papers.arxiv_2405_17203
