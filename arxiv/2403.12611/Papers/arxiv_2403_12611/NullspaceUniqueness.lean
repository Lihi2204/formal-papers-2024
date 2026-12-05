module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v1), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.NullspaceResultant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions

/-!
# Almost-Sure Nullspace Uniqueness for the MOCCA Calibration Matrix

Lebesgue almost-everywhere one-dimensionality of the nullspace of the full-grid MOCCA calibration
matrix $\mathbf{A}_N$ for $N_c \ge 2$ coils:

1. **Real-analyticity of Sylvester resultants and slice coefficients**: coefficient functionals,
   finite sums/products, and Sylvester resultants of `slicePolyX1` and `slicePolyX2` are
   real-analytic on the finite-dimensional complex parameter space
   $\mathbb{C}^{N_c \times \Lambda_L}$, so any polynomial locus that fails to vanish at a single
   witness vector has Lebesgue measure zero.
2. **Almost-sure nullspace uniqueness**: for $N_c \ge 2$, odd $L$, and any magnetization image
   $\mathbf{m}$ satisfying $\mathrm{rank}(\mathbf{V}_{\mathbf{m}}) = (2L - 1)^2$, Lebesgue-almost
   every coil parameter vector satisfies `hasFullLaurentDegree` on every coil and yields
   $\dim \ker \mathbf{A}_N = 1$ (`ae_finrank_ker_moccaMatrix_eq_one`,
   `ae_imp_finrank_ker_moccaMatrix_eq_one`), with specializations to full ACS support
   (`ae_finrank_ker_moccaMatrix_eq_one_of_acsSubgrid`) and single-zero-coset support
   (`ae_finrank_ker_moccaMatrix_eq_one_of_single_zero_coset`).
3. **Deterministic joint non-vacuity witness**: explicit instantiation on $N = 8$, $N_c = 2$,
   $L = 3$ satisfying all hypotheses of `finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero`
   together with `hasFullLaurentDegree` on each coil
   (`exists_finrank_ker_moccaMatrix_eq_one_witness`).

## Main declarations

- `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one`,
  `Papers.«arxiv-2403.12611».ae_imp_finrank_ker_moccaMatrix_eq_one`,
  `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one_of_acsSubgrid`,
  `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one_of_single_zero_coset`,
  `Papers.«arxiv-2403.12611».exists_finrank_ker_moccaMatrix_eq_one_witness`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 4.1 (`\label{sec:ana1}`), Theorem 4.2 (`\label{theoana1}`):
  `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one`,
  `Papers.«arxiv-2403.12611».ae_imp_finrank_ker_moccaMatrix_eq_one`.
- `Parallel-MRItrig_new.tex` Section 4.1, Remark 4.3:
  `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one_of_acsSubgrid`,
  `Papers.«arxiv-2403.12611».ae_finrank_ker_moccaMatrix_eq_one_of_single_zero_coset`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2403_12611

/-! ### 1. Analyticity of Slice Coefficients and Sylvester Resultants -/

section AnalyticResultants

private lemma analyticOnNhd_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ ∑ i ∈ s, f i x) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ s, f i x) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = f a * fun x ↦ ∏ i ∈ s, f i x :=
      funext fun _ ↦ Finset.prod_insert ha
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_proj {ι : Type*} [Fintype ι] (q : ι) :
    AnalyticOnNhd ℝ (fun x : ι → ℂ ↦ x q) Set.univ :=
  fun x _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) q).analyticAt x

private lemma analyticOnNhd_resultant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ[X]} (m n : ℕ)
    (hf : ∀ d : ℕ, AnalyticOnNhd ℝ (fun x ↦ (f x).coeff d) Set.univ)
    (hg : ∀ d : ℕ, AnalyticOnNhd ℝ (fun x ↦ (g x).coeff d) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ Polynomial.resultant (f x) (g x) m n) Set.univ := by
  have hentry : ∀ i j : Fin (m + n),
      AnalyticOnNhd ℝ (fun x ↦ Polynomial.sylvester (f x) (g x) m n i j) Set.univ := fun i j ↦
    Fin.addCases (fun j₁ ↦ by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + n)
      · simpa [hmem] using hg (i - j₁)
      · simpa [hmem] using analyticOnNhd_const) (fun j₁ ↦ by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      by_cases hmem : (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + m)
      · simpa [hmem] using hf (i - j₁)
      · simpa [hmem] using analyticOnNhd_const) j
  have hdet : (fun x ↦ Polynomial.resultant (f x) (g x) m n) = fun x ↦
      ∑ σ : Equiv.Perm (Fin (m + n)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin (m + n), Polynomial.sylvester (f x) (g x) m n (σ i) i := funext fun x ↦ by
    rw [Polynomial.resultant, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact analyticOnNhd_finset_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul
    (analyticOnNhd_finset_prod Finset.univ fun i _ ↦ hentry (σ i) i)

private lemma ae_ne_zero_of_analyticOnNhd {ι : Type*} [Fintype ι]
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x : ι → ℂ, f x ≠ 0) :
    ∀ᵐ x : ι → ℂ ∂MeasureTheory.volume, f x ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  have hset : {x : ι → ℂ | ¬ f x ≠ 0} = {x ∈ (Set.univ : Set (ι → ℂ)) | f x = 0} := by
    ext x; simp
  rw [hset]
  rcases hne with ⟨x₀, hx₀⟩
  exact hf.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, Set.mem_univ x₀, hx₀⟩

private lemma analyticOnNhd_coeff_slicePolyX1 {Nc L : ℕ} (j : Fin Nc) (ζ : ℂ) (d : ℕ) :
    AnalyticOnNhd ℝ
      (fun cVec : Fin Nc × Grid2D L → ℂ ↦ (slicePolyX1 (Function.curry cVec j) ζ).coeff d)
      Set.univ := by
  by_cases hd : d < L
  · have heq : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
        (slicePolyX1 (Function.curry cVec j) ζ).coeff d) =
        fun cVec ↦ ∑ b : Fin L,
          cVec (j, (finEquivGrid1D L ⟨d, hd⟩, finEquivGrid1D L b)) * ζ ^ b.1 :=
      funext fun _ ↦ by simp [coeff_slicePolyX1, hd]
    rw [heq]
    exact analyticOnNhd_finset_sum Finset.univ fun b _ ↦
      (analyticOnNhd_proj _).mul analyticOnNhd_const
  · have heq : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
        (slicePolyX1 (Function.curry cVec j) ζ).coeff d) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [coeff_slicePolyX1, hd]
    rw [heq]; exact analyticOnNhd_const

private lemma analyticOnNhd_coeff_slicePolyX2 {Nc L : ℕ} (j : Fin Nc) (ζ : ℂ) (d : ℕ) :
    AnalyticOnNhd ℝ
      (fun cVec : Fin Nc × Grid2D L → ℂ ↦ (slicePolyX2 (Function.curry cVec j) ζ).coeff d)
      Set.univ := by
  by_cases hd : d < L
  · have heq : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
        (slicePolyX2 (Function.curry cVec j) ζ).coeff d) =
        fun cVec ↦ ∑ a : Fin L,
          cVec (j, (finEquivGrid1D L a, finEquivGrid1D L ⟨d, hd⟩)) * ζ ^ a.1 :=
      funext fun _ ↦ by simp [coeff_slicePolyX2, hd]
    rw [heq]
    exact analyticOnNhd_finset_sum Finset.univ fun a _ ↦
      (analyticOnNhd_proj _).mul analyticOnNhd_const
  · have heq : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
        (slicePolyX2 (Function.curry cVec j) ζ).coeff d) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [coeff_slicePolyX2, hd]
    rw [heq]; exact analyticOnNhd_const

end AnalyticResultants

/-! ### 2. Binomial Witness Polynomials and Explicit Coil Witness -/

section WitnessConstruction

private noncomputable def binomPoly (α β : ℂ) (d : ℕ) : ℂ[X] :=
  Polynomial.C α * Polynomial.X ^ d + Polynomial.C β

private lemma coeff_binomPoly (α β : ℂ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (binomPoly α β d).coeff k = if k = d then α else if k = 0 then β else 0 := by
  have hd0 : d ≠ 0 := by omega
  rw [binomPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, mul_ite, mul_one, mul_zero]
  by_cases hkd : k = d
  · simp only [hkd, hd0, ↓reduceIte, add_zero]
  · by_cases hk0 : k = 0
    · simp only [hk0, hd0.symm, ↓reduceIte, zero_add]
    · simp only [hkd, hk0, ↓reduceIte, add_zero]

private lemma natDegree_binomPoly {α : ℂ} (hα : α ≠ 0) (β : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    (binomPoly α β d).natDegree = d := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_binomPoly α β hd d]; simpa using hα))
  rw [coeff_binomPoly α β hd k]
  simp [show k ≠ d by omega, show k ≠ 0 by omega]

private lemma add_binomPoly (α₁ β₁ α₂ β₂ : ℂ) (d : ℕ) :
    binomPoly α₁ β₁ d + binomPoly α₂ β₂ d = binomPoly (α₁ + α₂) (β₁ + β₂) d := by
  simp only [binomPoly, map_add]; ring

private lemma nsmul_binomPoly (n : ℕ) (α β : ℂ) (d : ℕ) :
    n • binomPoly α β d = binomPoly ((n : ℂ) * α) ((n : ℂ) * β) d := by
  induction n with
  | zero => simp [binomPoly]
  | succ n ih => rw [succ_nsmul, ih, add_binomPoly]; push_cast; congr 1 <;> ring

private lemma resultant_binomPoly_ne_zero {α₁ β₁ α₂ β₂ : ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hdet : α₁ * β₂ - α₂ * β₁ ≠ 0) :
    Polynomial.resultant (binomPoly α₁ β₁ d) (binomPoly α₂ β₂ d) d d ≠ 0 := by
  let Δ : ℂ := α₁ * β₂ - α₂ * β₁
  have hΔ : Δ ≠ 0 := hdet
  have hcop : IsCoprime (binomPoly α₁ β₁ d) (binomPoly α₂ β₂ d) := by
    refine ⟨Polynomial.C (-α₂ * Δ⁻¹), Polynomial.C (α₁ * Δ⁻¹), ?_⟩
    simp only [binomPoly]
    have hX : Polynomial.C (-α₂ * Δ⁻¹) * (Polynomial.C α₁ * Polynomial.X ^ d + Polynomial.C β₁) +
          Polynomial.C (α₁ * Δ⁻¹) * (Polynomial.C α₂ * Polynomial.X ^ d + Polynomial.C β₂) =
        Polynomial.C ((-α₂ * α₁ + α₁ * α₂) * Δ⁻¹) * Polynomial.X ^ d +
          Polynomial.C ((α₁ * β₂ - α₂ * β₁) * Δ⁻¹) := by
      simp only [map_add, map_mul, map_sub, map_neg]; ring
    rw [hX, show (-α₂ * α₁ + α₁ * α₂) * Δ⁻¹ = 0 by ring, mul_inv_cancel₀ hΔ,
      map_zero, zero_mul, zero_add, map_one]
  have hres := Polynomial.resultant_ne_zero (binomPoly α₁ β₁ d) (binomPoly α₂ β₂ d) hcop
  rwa [natDegree_binomPoly hα₁ β₁ hd, natDegree_binomPoly hα₂ β₂ hd] at hres

private noncomputable def witnessCoilVec {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L) :
    Fin Nc × Grid2D L → ℂ :=
  let j₀ : Fin Nc := ⟨0, by omega⟩
  let aPos : Fin L := ⟨L - 1, by omega⟩
  let aNeg : Fin L := ⟨0, by omega⟩
  let rPos : Grid2D L := (finEquivGrid1D L aPos, finEquivGrid1D L aPos)
  let rNeg : Grid2D L := (finEquivGrid1D L aNeg, finEquivGrid1D L aNeg)
  fun p ↦
    if p.2 = rPos then 1
    else if p.2 = rNeg then (if p.1 = j₀ then 2 else 1)
    else 0

private lemma witnessCoilVec_apply {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (j : Fin Nc) (a b : Fin L) :
    witnessCoilVec hNc hL3 (j, (finEquivGrid1D L a, finEquivGrid1D L b)) =
      if a.1 = L - 1 ∧ b.1 = L - 1 then 1
      else if a.1 = 0 ∧ b.1 = 0 then (if j = ⟨0, by omega⟩ then 2 else 1)
      else 0 := by
  simp only [witnessCoilVec, Prod.ext_iff, (finEquivGrid1D L).injective.eq_iff, Fin.ext_iff]

private lemma slicePolyX1_witnessCoilVec {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (j : Fin Nc) (ζ : ℂ) :
    slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j) ζ =
      binomPoly (ζ ^ (L - 1)) (if j = ⟨0, by omega⟩ then 2 else 1) (L - 1) := by
  let aPos : Fin L := ⟨L - 1, by omega⟩
  let aNeg : Fin L := ⟨0, by omega⟩
  have hne : aPos ≠ aNeg := by simp [aPos, aNeg, Fin.ext_iff]; omega
  rw [slicePolyX1_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aPos),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ aNeg⟩)]
  have hrest : ∑ a ∈ (Finset.univ.erase aPos).erase aNeg, Polynomial.C
      (∑ b : Fin L, Function.curry (witnessCoilVec hNc hL3) j
        (finEquivGrid1D L a, finEquivGrid1D L b) * ζ ^ b.1) * Polynomial.X ^ a.1 = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have ha1 : a.1 ≠ L - 1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1 (Fin.ext h)
      have ha0 : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [Function.curry_apply, witnessCoilVec_apply, ha1, ha0]
  have hpos : (∑ b : Fin L, Function.curry (witnessCoilVec hNc hL3) j
      (finEquivGrid1D L aPos, finEquivGrid1D L b) * ζ ^ b.1) = ζ ^ (L - 1) := by
    rw [Finset.sum_eq_single aPos]
    · simp [Function.curry_apply, witnessCoilVec_apply, aPos]
    · intro b _ hb
      have hb1 : b.1 ≠ L - 1 := fun h ↦ hb (Fin.ext h)
      have ha0 : aPos.1 ≠ 0 := by dsimp [aPos]; omega
      simp [Function.curry_apply, witnessCoilVec_apply, hb1, ha0]
    · simp
  have hneg : (∑ b : Fin L, Function.curry (witnessCoilVec hNc hL3) j
      (finEquivGrid1D L aNeg, finEquivGrid1D L b) * ζ ^ b.1) =
      if j = ⟨0, by omega⟩ then 2 else 1 := by
    rw [Finset.sum_eq_single aNeg]
    · have ha1 : aNeg.1 ≠ L - 1 := by dsimp [aNeg]; omega
      simp [Function.curry_apply, witnessCoilVec_apply, aNeg, ha1]
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      have ha1 : aNeg.1 ≠ L - 1 := by dsimp [aNeg]; omega
      simp [Function.curry_apply, witnessCoilVec_apply, hb0, ha1]
    · simp
  rw [hrest, add_zero, hpos, hneg]
  simp [binomPoly, aPos, aNeg]

private lemma slicePolyX2_witnessCoilVec {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (j : Fin Nc) (ζ : ℂ) :
    slicePolyX2 (Function.curry (witnessCoilVec hNc hL3) j) ζ =
      slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j) ζ := by
  rw [slicePolyX2_eq_slicePolyX1_swap]
  congr 1; funext ⟨r₁, r₂⟩
  simp only [Function.curry_apply, witnessCoilVec, Prod.ext_iff, and_comm]

private lemma resultant_witnessCoilVec_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (j : Fin Nc) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Polynomial.resultant (slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j) ζ)
      (∑ l ∈ Finset.univ.erase j, slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) l) ζ)
      (L - 1) (L - 1) ≠ 0 := by
  let j₀ : Fin Nc := ⟨0, by omega⟩
  let α : ℂ := ζ ^ (L - 1)
  have hα : α ≠ 0 := pow_ne_zero _ hζ
  let M : ℕ := Nc - 1
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : 1 ≤ L - 1 := by omega
  have hcard_erase : (Finset.univ.erase j).card = M := by simp [M]
  by_cases hj : j = j₀
  · subst hj
    have hf_eq : slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j₀) ζ =
        binomPoly α 2 (L - 1) := by
      simpa [j₀, α] using slicePolyX1_witnessCoilVec hNc hL3 j₀ ζ
    have hg_eq : (∑ l ∈ Finset.univ.erase j₀,
          slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) l) ζ) =
        binomPoly ((M : ℂ) * α) (M : ℂ) (L - 1) := by
      have hterms : ∀ l ∈ Finset.univ.erase j₀,
          slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) l) ζ = binomPoly α 1 (L - 1) :=
        fun l hl ↦ by
          simpa [j₀, α, Finset.ne_of_mem_erase hl] using slicePolyX1_witnessCoilVec hNc hL3 l ζ
      rw [Finset.sum_congr rfl hterms, Finset.sum_const, hcard_erase, nsmul_binomPoly, mul_one]
    rw [hf_eq, hg_eq]
    refine resultant_binomPoly_ne_zero hd hα (mul_ne_zero hM hα) ?_
    rw [show α * (M : ℂ) - (M : ℂ) * α * 2 = -((M : ℂ) * α) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hM hα)
  · have hf_eq : slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j) ζ =
        binomPoly α 1 (L - 1) := by
      simpa [j₀, α, hj] using slicePolyX1_witnessCoilVec hNc hL3 j ζ
    have hg_eq : (∑ l ∈ Finset.univ.erase j,
          slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) l) ζ) =
        binomPoly ((M : ℂ) * α) ((M : ℂ) + 1) (L - 1) := by
      have hj0_mem : j₀ ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j₀⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hj0_mem]
      have hterms : ∀ l ∈ (Finset.univ.erase j).erase j₀,
          slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) l) ζ = binomPoly α 1 (L - 1) :=
        fun l hl ↦ by
          simpa [j₀, α, Finset.ne_of_mem_erase hl] using slicePolyX1_witnessCoilVec hNc hL3 l ζ
      have hcard2 : ((Finset.univ.erase j).erase j₀).card = M - 1 := by
        rw [Finset.card_erase_of_mem hj0_mem, hcard_erase]
      have hj0_eq : slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j₀) ζ =
          binomPoly α 2 (L - 1) := by
        simpa [j₀, α] using slicePolyX1_witnessCoilVec hNc hL3 j₀ ζ
      have hM1 : ((M - 1 : ℕ) : ℂ) = (M : ℂ) - 1 := by
        simpa using Nat.cast_sub (R := ℂ) (show 1 ≤ M by omega)
      rw [hj0_eq, Finset.sum_congr rfl hterms, Finset.sum_const, hcard2, nsmul_binomPoly,
        add_binomPoly, hM1]
      congr 1 <;> ring
    rw [hf_eq, hg_eq]
    refine resultant_binomPoly_ne_zero hd hα (mul_ne_zero hM hα) ?_
    rwa [show α * ((M : ℂ) + 1) - (M : ℂ) * α * 1 = α by ring]

private lemma coe_finEquivGrid1D_last {L : ℕ} (hL : Odd L) (hL1 : 1 ≤ L) :
    ((finEquivGrid1D L ⟨L - 1, by omega⟩ : Grid1D L) : ℤ) = (L : ℤ) / 2 := by
  rcases hL with ⟨k, rfl⟩; simp only [coe_finEquivGrid1D]; omega

private lemma witnessCoilVec_pos_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L) (j : Fin Nc) :
    witnessCoilVec hNc hL3
      (j, (finEquivGrid1D L ⟨L - 1, by omega⟩, finEquivGrid1D L ⟨L - 1, by omega⟩)) ≠ 0 := by
  simp [witnessCoilVec_apply]

private lemma witnessCoilVec_neg_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L) (j : Fin Nc) :
    witnessCoilVec hNc hL3
      (j, (finEquivGrid1D L ⟨0, by omega⟩, finEquivGrid1D L ⟨0, by omega⟩)) ≠ 0 := by
  have hne : (0 : ℕ) ≠ L - 1 := by omega
  rw [witnessCoilVec_apply]; simp [hne]; split_ifs <;> norm_num

private lemma witnessCoilVec_hasFullLaurentDegree {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL : Odd L)
    (hL3 : 3 ≤ L) (j : Fin Nc) :
    hasFullLaurentDegree (Function.curry (witnessCoilVec hNc hL3) j) := by
  let rPos : Grid2D L := (finEquivGrid1D L ⟨L - 1, by omega⟩, finEquivGrid1D L ⟨L - 1, by omega⟩)
  let rNeg : Grid2D L := (finEquivGrid1D L ⟨0, by omega⟩, finEquivGrid1D L ⟨0, by omega⟩)
  have hpos_val : ((rPos.1 : Grid1D L) : ℤ) = (L : ℤ) / 2 := coe_finEquivGrid1D_last hL (by omega)
  have hneg_val : ((rNeg.1 : Grid1D L) : ℤ) = -((L : ℤ) / 2) := by simp [rNeg]
  rw [hasFullLaurentDegree_iff_exists]
  exact ⟨⟨rPos, hpos_val, witnessCoilVec_pos_ne_zero hNc hL3 j⟩,
    ⟨rNeg, hneg_val, witnessCoilVec_neg_ne_zero hNc hL3 j⟩,
    ⟨rPos, hpos_val, witnessCoilVec_pos_ne_zero hNc hL3 j⟩,
    ⟨rNeg, hneg_val, witnessCoilVec_neg_ne_zero hNc hL3 j⟩⟩

private lemma witnessCoilVec_coeff_X1_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (i : Fin L) (j : Fin Nc) :
    (slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) j) ((i.1 : ℂ) + 1)).coeff (L - 1) ≠
      0 := by
  rw [slicePolyX1_witnessCoilVec hNc hL3, coeff_binomPoly _ _ (by omega)]
  simp only [↓reduceIte]
  exact pow_ne_zero _ (Nat.cast_add_one_ne_zero (R := ℂ) i.1)

private lemma witnessCoilVec_eval_one_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L)
    (i : Fin L) :
    (slicePolyX1 (Function.curry (witnessCoilVec hNc hL3) ⟨0, by omega⟩)
      ((i.1 : ℂ) + 1)).eval 1 ≠ 0 := by
  rw [slicePolyX1_witnessCoilVec hNc hL3]
  simp only [↓reduceIte, binomPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  intro hzero
  have hre := congrArg Complex.re hzero
  have hcast : (((i.1 : ℂ) + 1) ^ (L - 1) + 2 : ℂ) =
      ((((i.1 : ℝ) + 1) ^ (L - 1) + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [show 0 < ((i.1 : ℝ) + 1) ^ (L - 1) + 2 by positivity]

private lemma witnessCoilVec_coeff_X2_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L) :
    (slicePolyX2 (Function.curry (witnessCoilVec hNc hL3) ⟨0, by omega⟩) 1).coeff (L - 1) ≠
      0 := by
  rw [slicePolyX2_witnessCoilVec, slicePolyX1_witnessCoilVec, coeff_binomPoly _ _ (by omega)]
  simp

private lemma witnessCoilVec_resultant_X2_ne_zero {Nc L : ℕ} (hNc : 2 ≤ Nc) (hL3 : 3 ≤ L) :
    Polynomial.resultant
      (slicePolyX2 (Function.curry (witnessCoilVec hNc hL3) ⟨0, by omega⟩) 1)
      (∑ l ∈ Finset.univ.erase ⟨0, by omega⟩,
        slicePolyX2 (Function.curry (witnessCoilVec hNc hL3) l) 1)
      (L - 1) (L - 1) ≠ 0 := by
  rw [slicePolyX2_witnessCoilVec,
    Finset.sum_congr rfl fun l _ ↦ slicePolyX2_witnessCoilVec hNc hL3 l 1]
  exact resultant_witnessCoilVec_ne_zero hNc hL3 ⟨0, by omega⟩ one_ne_zero

end WitnessConstruction

/-! ### 3. Almost-Sure Nullspace Uniqueness and Joint Non-Vacuity Witness -/

section AlmostSureUniqueness

/-- For $N_c \ge 2$ coils, odd $L$, and any image $m$ whose support-restricted Fourier matrix
`supportFourierMatrix m L` has full column rank $(2L - 1)^2$, Lebesgue-almost every coil parameter
vector `cVec : Fin Nc × Grid2D L → ℂ` simultaneously satisfies the full Laurent degree boundary
condition on every coil and yields a one-dimensional nullspace for the full-grid MOCCA matrix
`moccaMatrix N N L`. -/
theorem ae_finrank_ker_moccaMatrix_eq_one {N Nc L : ℕ} [NeZero N]
    (hNc : 2 ≤ Nc) (hL : Odd L)
    {m : Grid2D N → ℂ} (hrank : Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2) :
    ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
      (∀ j : Fin Nc, hasFullLaurentDegree (Function.curry cVec j)) ∧
        Module.finrank ℂ (LinearMap.ker (moccaMatrix N N L
          (fun j ↦ kSpaceData m
            (coilSensitivity (N := N) (Function.curry cVec j)))).mulVecLin) = 1 := by
  have hLpos : 1 ≤ L := hL.pos
  rcases eq_or_lt_of_le hLpos with rfl | hLgt
  · let r₀ : Grid2D 1 := (finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩,
      finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩)
    have hae_coord : ∀ᵐ cVec : Fin Nc × Grid2D 1 → ℂ ∂MeasureTheory.volume,
        ∀ j : Fin Nc, cVec (j, r₀) ≠ 0 :=
      Filter.eventually_all.mpr fun j ↦ ae_ne_zero_of_analyticOnNhd (analyticOnNhd_proj (j, r₀))
        ⟨fun _ ↦ 1, one_ne_zero⟩
    have hae_sum : ∀ᵐ cVec : Fin Nc × Grid2D 1 → ℂ ∂MeasureTheory.volume,
        ∑ l : Fin Nc, cVec (l, r₀) ≠ 0 := by
      refine ae_ne_zero_of_analyticOnNhd
        (analyticOnNhd_finset_sum Finset.univ fun l _ ↦ analyticOnNhd_proj (l, r₀))
        ⟨fun _ ↦ 1, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.mpr (by omega)
    filter_upwards [hae_coord, hae_sum] with cVec hcoord hsum
    refine ⟨fun j ↦ (hasFullLaurentDegree_iff_exists _).mpr
      ⟨⟨r₀, by simp [r₀], hcoord j⟩, ⟨r₀, by simp [r₀], hcoord j⟩,
        ⟨r₀, by simp [r₀], hcoord j⟩, ⟨r₀, by simp [r₀], hcoord j⟩⟩,
      finrank_ker_moccaMatrix_one_eq_one (fun _ ↦ rfl) (fun _ ↦ rfl) (by simpa using hrank) hsum⟩
  · have hL2 : 2 ≤ L := hLgt
    have hL3 : 3 ≤ L := by rcases hL with ⟨k, rfl⟩; omega
    let j₀ : Fin Nc := ⟨0, by omega⟩
    let aPos : Fin L := ⟨L - 1, by omega⟩
    let aNeg : Fin L := ⟨0, by omega⟩
    let rPos : Grid2D L := (finEquivGrid1D L aPos, finEquivGrid1D L aPos)
    let rNeg : Grid2D L := (finEquivGrid1D L aNeg, finEquivGrid1D L aNeg)
    let cStar := witnessCoilVec hNc hL3
    have hae_pos : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        ∀ j : Fin Nc, cVec (j, rPos) ≠ 0 :=
      Filter.eventually_all.mpr fun j ↦ ae_ne_zero_of_analyticOnNhd (analyticOnNhd_proj (j, rPos))
        ⟨cStar, witnessCoilVec_pos_ne_zero hNc hL3 j⟩
    have hae_neg : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        ∀ j : Fin Nc, cVec (j, rNeg) ≠ 0 :=
      Filter.eventually_all.mpr fun j ↦ ae_ne_zero_of_analyticOnNhd (analyticOnNhd_proj (j, rNeg))
        ⟨cStar, witnessCoilVec_neg_ne_zero hNc hL3 j⟩
    have hae_cX1 : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        ∀ i : Fin L, ∀ j : Fin Nc,
          (slicePolyX1 (Function.curry cVec j) ((i.1 : ℂ) + 1)).coeff (L - 1) ≠ 0 := by
      simp_rw [Filter.eventually_all]; intro i j
      exact ae_ne_zero_of_analyticOnNhd
        (analyticOnNhd_coeff_slicePolyX1 j ((i.1 : ℂ) + 1) (L - 1))
        ⟨cStar, witnessCoilVec_coeff_X1_ne_zero hNc hL3 i j⟩
    have hae_rX1 : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        ∀ i : Fin L, ∀ j : Fin Nc,
          Polynomial.resultant (slicePolyX1 (Function.curry cVec j) ((i.1 : ℂ) + 1))
            (∑ l ∈ Finset.univ.erase j,
              slicePolyX1 (Function.curry cVec l) ((i.1 : ℂ) + 1)) (L - 1) (L - 1) ≠ 0 := by
      simp_rw [Filter.eventually_all]; intro i j
      refine ae_ne_zero_of_analyticOnNhd (analyticOnNhd_resultant (L - 1) (L - 1)
        (fun d ↦ analyticOnNhd_coeff_slicePolyX1 j _ d) fun d ↦ ?_)
        ⟨cStar, resultant_witnessCoilVec_ne_zero hNc hL3 j (Nat.cast_add_one_ne_zero i.1)⟩
      have hsc : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
          (∑ l ∈ Finset.univ.erase j,
            slicePolyX1 (Function.curry cVec l) ((i.1 : ℂ) + 1)).coeff d) =
          fun cVec ↦ ∑ l ∈ Finset.univ.erase j,
            (slicePolyX1 (Function.curry cVec l) ((i.1 : ℂ) + 1)).coeff d :=
        funext fun _ ↦ Polynomial.finsetSum_coeff _ _ _
      rw [hsc]; exact analyticOnNhd_finset_sum _ fun l _ ↦ analyticOnNhd_coeff_slicePolyX1 l _ d
    have hae_eval1 : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        ∀ i : Fin L, (slicePolyX1 (Function.curry cVec j₀) ((i.1 : ℂ) + 1)).eval 1 ≠ 0 := by
      rw [Filter.eventually_all]; intro i
      have han : AnalyticOnNhd ℝ (fun cVec : Fin Nc × Grid2D L → ℂ ↦
          (slicePolyX1 (Function.curry cVec j₀) ((i.1 : ℂ) + 1)).eval 1) Set.univ := by
        have hev : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
            (slicePolyX1 (Function.curry cVec j₀) ((i.1 : ℂ) + 1)).eval 1) =
            fun cVec ↦ ∑ a : Fin L, ∑ b : Fin L,
              cVec (j₀, (finEquivGrid1D L a, finEquivGrid1D L b)) * ((i.1 : ℂ) + 1) ^ b.1 :=
          funext fun _ ↦ by simp [slicePolyX1_def, Polynomial.eval_finsetSum]
        rw [hev]
        exact analyticOnNhd_finset_sum Finset.univ fun a _ ↦
          analyticOnNhd_finset_sum Finset.univ fun b _ ↦
            (analyticOnNhd_proj _).mul analyticOnNhd_const
      exact ae_ne_zero_of_analyticOnNhd han
        ⟨cStar, witnessCoilVec_eval_one_ne_zero hNc hL3 i⟩
    have hae_cX2 : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        (slicePolyX2 (Function.curry cVec j₀) 1).coeff (L - 1) ≠ 0 :=
      ae_ne_zero_of_analyticOnNhd (analyticOnNhd_coeff_slicePolyX2 j₀ 1 (L - 1))
        ⟨cStar, witnessCoilVec_coeff_X2_ne_zero hNc hL3⟩
    have hae_rX2 : ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
        Polynomial.resultant (slicePolyX2 (Function.curry cVec j₀) 1)
          (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (Function.curry cVec l) 1)
          (L - 1) (L - 1) ≠ 0 := by
      refine ae_ne_zero_of_analyticOnNhd (analyticOnNhd_resultant (L - 1) (L - 1)
        (fun d ↦ analyticOnNhd_coeff_slicePolyX2 j₀ 1 d) fun d ↦ ?_)
        ⟨cStar, witnessCoilVec_resultant_X2_ne_zero hNc hL3⟩
      have hsc : (fun cVec : Fin Nc × Grid2D L → ℂ ↦
            (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (Function.curry cVec l) 1).coeff d) =
            fun cVec ↦ ∑ l ∈ Finset.univ.erase j₀,
              (slicePolyX2 (Function.curry cVec l) 1).coeff d :=
        funext fun _ ↦ Polynomial.finsetSum_coeff _ _ _
      rw [hsc]; exact analyticOnNhd_finset_sum _ fun l _ ↦ analyticOnNhd_coeff_slicePolyX2 l 1 d
    filter_upwards [hae_pos, hae_neg, hae_cX1, hae_rX1, hae_eval1, hae_cX2, hae_rX2] with
      cVec hpos hneg hcX1 hrX1 heval1 hcX2 hrX2
    refine ⟨fun j ↦ ?_, finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero hL hL2
      (fun _ ↦ rfl) (fun _ ↦ rfl) hrank hcX1 hrX1 ⟨j₀, heval1, hcX2, hrX2⟩⟩
    rw [hasFullLaurentDegree_iff_exists]
    have hpos_val : ((finEquivGrid1D L aPos : Grid1D L) : ℤ) = (L : ℤ) / 2 :=
      coe_finEquivGrid1D_last hL (by omega)
    have hneg_val : ((finEquivGrid1D L aNeg : Grid1D L) : ℤ) = -((L : ℤ) / 2) := by simp [aNeg]
    exact ⟨⟨rPos, hpos_val, hpos j⟩, ⟨rNeg, hneg_val, hneg j⟩,
      ⟨rPos, hpos_val, hpos j⟩, ⟨rNeg, hneg_val, hneg j⟩⟩

/-- Conditional formulation of almost-sure nullspace uniqueness: for $N_c \ge 2$ coils, odd $L$,
and $\mathrm{rank}(\mathbf{V}_{\mathbf{m}}) = (2L - 1)^2$, Lebesgue-almost every coil parameter
vector satisfying `hasFullLaurentDegree` on each coil yields a one-dimensional nullspace for
`moccaMatrix N N L`. -/
theorem ae_imp_finrank_ker_moccaMatrix_eq_one {N Nc L : ℕ} [NeZero N]
    (hNc : 2 ≤ Nc) (hL : Odd L)
    {m : Grid2D N → ℂ} (hrank : Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2) :
    ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
      (∀ j : Fin Nc, hasFullLaurentDegree (Function.curry cVec j)) →
        Module.finrank ℂ (LinearMap.ker (moccaMatrix N N L
          (fun j ↦ kSpaceData m
            (coilSensitivity (N := N) (Function.curry cVec j)))).mulVecLin) = 1 :=
  (ae_finrank_ker_moccaMatrix_eq_one hNc hL hrank).mono fun _ h _ ↦ h.2

/-- Almost-sure nullspace uniqueness under the centered subgrid support condition: if $N_c \ge 2$,
$L$ is odd, $2L < N$, and $m_n \ne 0$ for every $n \in \Lambda_{2L-1}$, then Lebesgue-almost every
coil parameter vector satisfies `hasFullLaurentDegree` on each coil and yields a one-dimensional
nullspace for `moccaMatrix N N L`. -/
theorem ae_finrank_ker_moccaMatrix_eq_one_of_acsSubgrid {N Nc L : ℕ} [NeZero N]
    (hNc : 2 ≤ Nc) (hL : Odd L) (hLN : 2 * L < N)
    {m : Grid2D N → ℂ} (hm : ∀ n ∈ acsSubgrid N (2 * L - 1), m n ≠ 0) :
    ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
      (∀ j : Fin Nc, hasFullLaurentDegree (Function.curry cVec j)) ∧
        Module.finrank ℂ (LinearMap.ker (moccaMatrix N N L
          (fun j ↦ kSpaceData m
            (coilSensitivity (N := N) (Function.curry cVec j)))).mulVecLin) = 1 :=
  ae_finrank_ker_moccaMatrix_eq_one hNc hL (rank_supportFourierMatrix_of_acsSubgrid hL hLN hm)

/-- Almost-sure nullspace uniqueness under the single-zero-coset support condition: if
$N_c \ge 2$, $L$ is odd, $2L < N$, $m_n \ne 0$ for every $n \in \Lambda_{2L-1} \setminus \{n_0\}$,
and some coset-shifted pixel $n_0' = n_0 + (2L - 1)\nu \in \Lambda_N$ satisfies $m_{n_0'} \ne 0$,
then Lebesgue-almost every coil parameter vector satisfies `hasFullLaurentDegree` on each coil and
yields a one-dimensional nullspace for `moccaMatrix N N L`. -/
theorem ae_finrank_ker_moccaMatrix_eq_one_of_single_zero_coset {N Nc L : ℕ} [NeZero N]
    (hNc : 2 ≤ Nc) (hL : Odd L) (hLN : 2 * L < N)
    {m : Grid2D N → ℂ} {n₀ n₀' : Grid2D N} (hn₀ : n₀ ∈ acsSubgrid N (2 * L - 1))
    {ν : ℤ × ℤ}
    (hn₀'₁ : (n₀'.1 : ℤ) = (n₀.1 : ℤ) + ((2 * L - 1 : ℕ) : ℤ) * ν.1)
    (hn₀'₂ : (n₀'.2 : ℤ) = (n₀.2 : ℤ) + ((2 * L - 1 : ℕ) : ℤ) * ν.2)
    (hm_sub : ∀ n ∈ acsSubgrid N (2 * L - 1), n ≠ n₀ → m n ≠ 0)
    (hm' : m n₀' ≠ 0) :
    ∀ᵐ cVec : Fin Nc × Grid2D L → ℂ ∂MeasureTheory.volume,
      (∀ j : Fin Nc, hasFullLaurentDegree (Function.curry cVec j)) ∧
        Module.finrank ℂ (LinearMap.ker (moccaMatrix N N L
          (fun j ↦ kSpaceData m
            (coilSensitivity (N := N) (Function.curry cVec j)))).mulVecLin) = 1 :=
  ae_finrank_ker_moccaMatrix_eq_one hNc hL
    (rank_supportFourierMatrix_of_single_zero_coset hL hLN hn₀ hn₀'₁ hn₀'₂ hm_sub hm')

/-- Explicit deterministic non-vacuity witness on $N = 8$, $N_c = 2$, $L = 3$ showing that all
hypotheses of `finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero` together with
`hasFullLaurentDegree` on every coil hold jointly, yielding a one-dimensional nullspace. -/
theorem exists_finrank_ker_moccaMatrix_eq_one_witness :
    ∃ (m : Grid2D 8 → ℂ) (c : Fin 2 → Grid2D 3 → ℂ) (s y : Fin 2 → Grid2D 8 → ℂ),
      (∀ j, s j = coilSensitivity (N := 8) (c j)) ∧
      (∀ j, y j = kSpaceData m (s j)) ∧
      Matrix.rank (supportFourierMatrix m 3) = (2 * 3 - 1) ^ 2 ∧
      (∀ i : Fin 3, ∀ j : Fin 2,
        (slicePolyX1 (c j) ((i.1 : ℂ) + 1)).coeff (3 - 1) ≠ 0) ∧
      (∀ i : Fin 3, ∀ j : Fin 2,
        Polynomial.resultant (slicePolyX1 (c j) ((i.1 : ℂ) + 1))
          (∑ l ∈ Finset.univ.erase j, slicePolyX1 (c l) ((i.1 : ℂ) + 1)) (3 - 1) (3 - 1) ≠ 0) ∧
      (∃ j₀ : Fin 2,
        (∀ i : Fin 3, (slicePolyX1 (c j₀) ((i.1 : ℂ) + 1)).eval 1 ≠ 0) ∧
          (slicePolyX2 (c j₀) 1).coeff (3 - 1) ≠ 0 ∧
          Polynomial.resultant (slicePolyX2 (c j₀) 1)
            (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (c l) 1) (3 - 1) (3 - 1) ≠ 0) ∧
      (∀ j : Fin 2, hasFullLaurentDegree (c j)) ∧
      Module.finrank ℂ (LinearMap.ker (moccaMatrix 8 8 3 y).mulVecLin) = 1 := by
  let m : Grid2D 8 → ℂ := fun _ ↦ 1
  let c : Fin 2 → Grid2D 3 → ℂ := Function.curry (witnessCoilVec (by decide) (by decide))
  let s : Fin 2 → Grid2D 8 → ℂ := fun j ↦ coilSensitivity (N := 8) (c j)
  let y : Fin 2 → Grid2D 8 → ℂ := fun j ↦ kSpaceData m (s j)
  have hrank : Matrix.rank (supportFourierMatrix m 3) = (2 * 3 - 1) ^ 2 :=
    rank_supportFourierMatrix_of_acsSubgrid ⟨1, rfl⟩ (by decide) fun _ _ ↦ one_ne_zero
  have hcX1 : ∀ i : Fin 3, ∀ j : Fin 2,
      (slicePolyX1 (c j) ((i.1 : ℂ) + 1)).coeff (3 - 1) ≠ 0 :=
    fun i j ↦ witnessCoilVec_coeff_X1_ne_zero (by decide) (by decide) i j
  have hrX1 : ∀ i : Fin 3, ∀ j : Fin 2,
      Polynomial.resultant (slicePolyX1 (c j) ((i.1 : ℂ) + 1))
        (∑ l ∈ Finset.univ.erase j, slicePolyX1 (c l) ((i.1 : ℂ) + 1)) (3 - 1) (3 - 1) ≠ 0 :=
    fun i j ↦ resultant_witnessCoilVec_ne_zero (by decide) (by decide) j
      (Nat.cast_add_one_ne_zero i.1)
  have hX2 : ∃ j₀ : Fin 2,
      (∀ i : Fin 3, (slicePolyX1 (c j₀) ((i.1 : ℂ) + 1)).eval 1 ≠ 0) ∧
        (slicePolyX2 (c j₀) 1).coeff (3 - 1) ≠ 0 ∧
        Polynomial.resultant (slicePolyX2 (c j₀) 1)
          (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (c l) 1) (3 - 1) (3 - 1) ≠ 0 :=
    ⟨⟨0, by decide⟩,
      fun i ↦ witnessCoilVec_eval_one_ne_zero (by decide) (by decide) i,
      witnessCoilVec_coeff_X2_ne_zero (by decide) (by decide),
      witnessCoilVec_resultant_X2_ne_zero (by decide) (by decide)⟩
  exact ⟨m, c, s, y, fun _ ↦ rfl, fun _ ↦ rfl, hrank, hcX1, hrX1, hX2,
    fun j ↦ witnessCoilVec_hasFullLaurentDegree (by decide) ⟨1, rfl⟩ (by decide) j,
    finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero ⟨1, rfl⟩ (by decide)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hrank hcX1 hrX1 hX2⟩

end AlmostSureUniqueness

end Papers.arxiv_2403_12611
