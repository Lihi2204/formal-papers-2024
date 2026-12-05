module

/-
Source paper attribution (adapted work):
  Title: Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices
  Authors: Yuka Hashimoto, Tomoharu Iwata
  Source: https://arxiv.org/abs/2410.02199 (arXiv:2410.02199v1)
  Copyright: Copyright (c) 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
  Disclaimer: Provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode)
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs. No
    endorsement by the original authors is implied. See Papers/arxiv-2410.02199/README.md.
-/

public import Papers.arxiv_2410_02199.RKHS
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Rademacher Complexity and PAC Generalization Bound for Deep Koopman-Layered Models

This module formalizes Section 5 and the Rademacher generalization derivation of Appendix E.2
(`ap:generalization_details`) of Hashimoto–Iwata (`arXiv:2410.02199v1`), building on the weighted
Fourier RKHS in `Papers.«arxiv-2410.02199».RKHS`, strictly inside
`namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».realDeepKoopmanClass`, `lossClass`,
  `absEmpiricalRademacherComplexity_subset_le_sqrt`, `lem_rademacher_sqrt`, `lem_rademacher`:
  empirical Rademacher complexity bounds (`lem:rademacher`).
- `Papers.«arxiv-2410.02199».prop_generalization_sharp`, `prop_generalization`,
  `prop_generalization_forall_mem`, `prop_generalization_witness`, `rmk_regularization`,
  `rmk_regularization_mem_class`: repaired PAC generalization bounds (`prop:generalization`),
  non-vacuity witness, and layerwise norm-regularization control (`rmk:regularization`).
- `Papers.«arxiv-2410.02199».prop_generalization_log_neg_counterexample`,
  `prop_generalization_log_sign_counterexample`,
  `prop_generalization_unbounded_sup_counterexample`,
  `prop_generalization_nonlipschitz_counterexample`: counterexamples on genuine deep Koopman
  loss classes to the literal discrepancies in `prop:generalization` (`arXiv:2410.02199v1`
  L488–499).

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 5 (L485–512) & Appendix E.2 (L965–987): `realDeepKoopmanClass`, `lossClass`,
  `lem_rademacher_sqrt`, `lem_rademacher` (`lem:rademacher`), `prop_generalization_sharp`,
  `prop_generalization`, `prop_generalization_forall_mem` (`prop:generalization`),
  `rmk_regularization` (`rmk:regularization`), and the `prop_generalization_*_counterexample`
  theorems.

## Formalization notes

In `arXiv:2410.02199v1` L488–499 (`prop:generalization`), the displayed generalization bound omits
`+` before the Rademacher term, writes `log(δ / 2) < 0` inside the square root for `δ ∈ (0, 1]`
instead of `log(2 / δ)`, takes an unconstrained supremum over `L_1, ..., L_J ∈ T(N, ℂ)` (which is
infinite whenever `N` contains a nonzero frequency), and omits the real-output projection, factor
`2`, and Lipschitz constant `L_ℓ` of `ℓ`. Repaired in `prop_generalization` with counterexamples
`prop_generalization_log_neg_counterexample`, `prop_generalization_log_sign_counterexample`,
`prop_generalization_unbounded_sup_counterexample`, and
`prop_generalization_nonlipschitz_counterexample`. See `## Formalization Notes` in
`Papers/arxiv-2410.02199/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_02199

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix ProbabilityTheory
  Topology
open Complex Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Empirical Rademacher Complexity Bound (`lem:rademacher`) -/

section RademacherBound

open scoped Matrix.Norms.L2Operator

/-- Norm-bounded real-output deep Koopman hypothesis class `𝒢_{N, B}` consisting of functions
`x ↦ Re(G(x))` with `G = Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v`, `L_j ∈ T(N, ℂ)`, and
`∏_j ‖e^{L_j}‖ ≤ B`. -/
@[expose] def realDeepKoopmanClass {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d) (B : ℝ) :
    Set (Torus d → ℝ) :=
  {g : Torus d → ℝ | ∃ L : List (Matrix N N ℂ),
    (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
    (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod ≤ B ∧
    g = fun x ↦ (deepKoopmanEval N L v x).re}

lemma realDeepKoopmanClass_def {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d) (B : ℝ) :
    realDeepKoopmanClass N v B =
      {g : Torus d → ℝ | ∃ L : List (Matrix N N ℂ),
        (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
        (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod ≤ B ∧
        g = fun x ↦ (deepKoopmanEval N L v x).re} := rfl

/-- Composition loss class `ℓ(ℱ) = {(x, y) ↦ ℓ(g(x), y) | g ∈ ℱ}`. -/
@[expose] def lossClass {X Y₀ : Type*} (ℓ : ℝ → Y₀ → ℝ) (ℱ : Set (X → ℝ)) : Set (X × Y₀ → ℝ) :=
  (fun (g : X → ℝ) (p : X × Y₀) ↦ ℓ (g p.1) p.2) '' ℱ

lemma lossClass_def {X Y₀ : Type*} (ℓ : ℝ → Y₀ → ℝ) (ℱ : Set (X → ℝ)) :
    lossClass ℓ ℱ = (fun (g : X → ℝ) (p : X × Y₀) ↦ ℓ (g p.1) p.2) '' ℱ := rfl

private lemma norm_matrix_list_prod_le {d : ℕ} {N : Finset (Fin d → ℤ)}
    (A : List (Matrix N N ℂ)) :
    ‖A.prod‖ ≤ (A.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M‖).prod := by
  induction A with
  | nil =>
    simp only [List.prod_nil, List.map_nil, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | cons M Ms ih =>
    simp only [List.prod_cons, List.map_cons]
    calc ‖M * Ms.prod‖ ≤ ‖M‖ * ‖Ms.prod‖ := Matrix.l2_opNorm_mul M Ms.prod
      _ = ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M‖ * ‖Ms.prod‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (norm_nonneg _)

/-- Euclidean norm bound on `deepKoopmanCoeffs N L v` via submultiplicativity of layer operator
norms and `‖Q_N^*‖ ≤ 1`. -/
lemma norm_deepKoopmanCoeffs_le {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) :
    ‖deepKoopmanCoeffs N L v‖ ≤
      (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod *
        ‖v‖ := by
  rw [deepKoopmanCoeffs_def]
  have h1 := Matrix.l2_opNorm_mulVec (L.map NormedSpace.exp).prod (analysisMap d N v)
  have h2 : ‖(L.map NormedSpace.exp).prod‖ ≤
      (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod := by
    simpa only [List.map_map, Function.comp_def] using
      norm_matrix_list_prod_le (L.map NormedSpace.exp)
  have h3 : ‖analysisMap d N v‖ ≤ ‖v‖ :=
    (ContinuousLinearMap.le_opNorm (analysisMap d N) v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (opNorm_analysisMap_le N))
  have hnn : 0 ≤
      (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod :=
    List.prod_nonneg fun _ hr ↦ let ⟨_, _, h⟩ := List.mem_map.mp hr; h ▸ norm_nonneg _
  exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) hnn)

private lemma expect_norm_sum_rademacher_kerFun_sq {d S : ℕ} (τ : PosTau) (x : Fin S → Torus d) :
    let _ := Classical.decEq (Fin S)
    (𝔼 ε : Fin S → ℤˣ,
      ‖∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) •
        RKHS.kerFun (WeightedFourierRKHS d τ) (x s) 1‖ ^ 2) =
      (S : ℝ) * alphaConst d τ.val := by
  let _ := Classical.decEq (Fin S)
  let H := WeightedFourierRKHS d τ
  let φ : Fin S → H := fun s ↦ RKHS.kerFun H (x s) 1
  change (𝔼 ε : Fin S → ℤˣ, ‖∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) • φ s‖ ^ 2) = _
  have hdiag : ∀ s : Fin S, RCLike.re ⟪φ s, φ s⟫_ℂ = alphaConst d τ.val := fun s ↦ by
    rw [← RKHS.kernel_inner H (x s) (x s) 1 1, RKHS.OfKernel.kernel_ofKernel,
      weightedFourierKernel_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, weightedFourierKernelVal_diag, RCLike.inner_apply, one_mul, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hexpand : ∀ ε : Fin S → ℤˣ,
      ‖∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) • φ s‖ ^ 2 =
        ∑ s : Fin S, ∑ t : Fin S,
          ((ε s : ℤ) : ℝ) * ((ε t : ℤ) : ℝ) * RCLike.re ⟪φ s, φ t⟫_ℂ := fun ε ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]; ring
  simp_rw [hexpand]; rw [Finset.expect_sum_comm]
  have hterm : ∀ s : Fin S,
      (𝔼 ε : Fin S → ℤˣ, ∑ t : Fin S,
          ((ε s : ℤ) : ℝ) * ((ε t : ℤ) : ℝ) * RCLike.re ⟪φ s, φ t⟫_ℂ) =
        alphaConst d τ.val := fun s ↦ by
    rw [Finset.expect_sum_comm, Finset.sum_eq_single s]
    · have hsq : ∀ ε : Fin S → ℤˣ, ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := fun ε ↦ by
        rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
      simp_rw [hsq, one_mul, hdiag s]; exact Finset.expect_const Finset.univ_nonempty _
    · intro t _ hts
      let swap : (Fin S → ℤˣ) ≃ (Fin S → ℤˣ) :=
        { toFun := fun ε i ↦ if i = t then -ε i else ε i
          invFun := fun ε i ↦ if i = t then -ε i else ε i
          left_inv := fun ε ↦ by ext i; by_cases h : i = t <;> simp [h]
          right_inv := fun ε ↦ by ext i; by_cases h : i = t <;> simp [h] }
      have hanti : (𝔼 ε : Fin S → ℤˣ,
            ((ε s : ℤ) : ℝ) * ((ε t : ℤ) : ℝ) * RCLike.re ⟪φ s, φ t⟫_ℂ) =
          -(𝔼 ε : Fin S → ℤˣ,
            ((ε s : ℤ) : ℝ) * ((ε t : ℤ) : ℝ) * RCLike.re ⟪φ s, φ t⟫_ℂ) := by
        rw [← Finset.expect_neg_distrib]
        exact Fintype.expect_equiv swap _ _ fun ε ↦ by simp [swap, hts.symm]
      linarith
    · simp
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma expect_norm_sum_rademacher_kerFun_le {d S : ℕ} (τ : PosTau) (x : Fin S → Torus d) :
    let _ := Classical.decEq (Fin S)
    (𝔼 ε : Fin S → ℤˣ,
      ‖∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) •
        RKHS.kerFun (WeightedFourierRKHS d τ) (x s) 1‖) ≤
      √((S : ℝ) * alphaConst d τ.val) := by
  let _ := Classical.decEq (Fin S)
  let g : (Fin S → ℤˣ) → ℝ := fun ε ↦
    ‖∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) • RKHS.kerFun (WeightedFourierRKHS d τ) (x s) 1‖
  refine (Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg S) (zero_le_one.trans (one_le_alphaConst τ.pos)))).mpr ?_
  rw [← expect_norm_sum_rademacher_kerFun_sq τ x, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, div_pow]
  have hcs : (∑ ε : Fin S → ℤˣ, g ε) ^ 2 ≤
      (Fintype.card (Fin S → ℤˣ) : ℝ) * ∑ ε : Fin S → ℤˣ, (g ε) ^ 2 := by
    simpa [Finset.card_univ] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin S → ℤˣ)) (fun _ ↦ (1 : ℝ)) g
  refine (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq ?_
  have hne : (Fintype.card (Fin S → ℤˣ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  field_simp; rfl

/-- Sharp RKHS empirical Rademacher bound with `√α / √S` for any real-part subclass induced by
coefficient vectors of norm at most `R` in `EuclideanSpace ℂ N`. -/
theorem absEmpiricalRademacherComplexity_subset_le_sqrt {d S : ℕ} (hS : 0 < S)
    {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) {τ : ℝ} (hτ : 0 < τ) {R : ℝ} (hR : 0 ≤ R)
    {ℱ : Set (Torus d → ℝ)}
    (hℱ : ∀ g ∈ ℱ, ∃ c : EuclideanSpace ℂ N, ‖c‖ ≤ R ∧
      g = fun x ↦ (∑ n : N, c n * fourierMode n.1 x).re)
    (x : Fin S → Torus d) :
    absEmpiricalRademacherComplexity ℱ x ≤
      (√(alphaConst d τ) / √(S : ℝ)) *
        (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * R := by
  let τp : PosTau := ⟨τ, hτ⟩
  let H := WeightedFourierRKHS d τp
  let M : ℝ := N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))
  have hM_nn : 0 ≤ M := exp_sup'_nonneg hN τ
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp only [absEmpiricalRademacherComplexity_empty]; positivity
  let _ := Classical.decEq (Fin S)
  rw [absEmpiricalRademacherComplexity_def, Fintype.card_fin]
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let ksum : (Fin S → ℤˣ) → H := fun ε ↦
    ∑ s : Fin S, (((ε s : ℤ) : ℝ) : ℂ) • RKHS.kerFun H (x s) 1
  have hpt : ∀ ε : Fin S → ℤˣ,
      sSup ((fun g : Torus d → ℝ ↦ |(S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * g (x s)|) '' ℱ) ≤
        (S : ℝ)⁻¹ * (M * R) * ‖ksum ε‖ := fun ε ↦ by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hℱ g hg
    let fH : H := inclusionMap N τp c
    have hfH : ‖fH‖ ≤ M * R :=
      (norm_inclusionMap_apply_le hN τp c).trans (mul_le_mul_of_nonneg_left hc hM_nn)
    have hsum_eq : (∑ s : Fin S, ((ε s : ℤ) : ℝ) * (∑ n : N, c n * fourierMode n.1 (x s)).re) =
        RCLike.re ⟪ksum ε, fH⟫_ℂ := by
      dsimp only [ksum]; rw [sum_inner, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_smul_left, RKHS.kerFun_inner, inclusionMap_apply_eval, Complex.conj_ofReal,
        RCLike.inner_apply, map_one, mul_one]
      simp [Complex.mul_re]
    dsimp only; rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos), hsum_eq]
    have hcs : |RCLike.re ⟪ksum ε, fH⟫_ℂ| ≤ ‖ksum ε‖ * (M * R) :=
      (RCLike.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfH (norm_nonneg _)))
    calc (S : ℝ)⁻¹ * |RCLike.re ⟪ksum ε, fH⟫_ℂ|
        ≤ (S : ℝ)⁻¹ * (‖ksum ε‖ * (M * R)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hS_pos.le)
      _ = (S : ℝ)⁻¹ * (M * R) * ‖ksum ε‖ := by ring
  calc (𝔼 ε : Fin S → ℤˣ,
        sSup ((fun g : Torus d → ℝ ↦ |(S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * g (x s)|) '' ℱ))
      ≤ 𝔼 ε : Fin S → ℤˣ, (S : ℝ)⁻¹ * (M * R) * ‖ksum ε‖ :=
        Finset.expect_le_expect fun ε _ ↦ hpt ε
    _ = (S : ℝ)⁻¹ * (M * R) * 𝔼 ε : Fin S → ℤˣ, ‖ksum ε‖ := by rw [← Finset.mul_expect]
    _ ≤ (S : ℝ)⁻¹ * (M * R) * √((S : ℝ) * alphaConst d τ) :=
        mul_le_mul_of_nonneg_left (expect_norm_sum_rademacher_kerFun_le τp x) (by positivity)
    _ = (√(alphaConst d τ) / √(S : ℝ)) * M * R := by
        rw [Real.sqrt_mul hS_pos.le]
        have hsqS : √(S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
        have hSne : (S : ℝ) ≠ 0 := hS_pos.ne'
        have hS_eq : (S : ℝ)⁻¹ * √(S : ℝ) = (√(S : ℝ))⁻¹ := by
          field_simp; exact Real.sq_sqrt hS_pos.le
        calc (S : ℝ)⁻¹ * (M * R) * (√(S : ℝ) * √(alphaConst d τ))
            = ((S : ℝ)⁻¹ * √(S : ℝ)) * √(alphaConst d τ) * M * R := by ring
          _ = (√(alphaConst d τ) / √(S : ℝ)) * M * R := by rw [hS_eq, div_eq_inv_mul]

/-- Sharp `√α / √S` empirical Rademacher complexity bound on `realDeepKoopmanClass N v B`. -/
theorem lem_rademacher_sqrt {d S : ℕ} (hS : 0 < S) {N : Finset (Fin d → ℤ)} (hN : N.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d) (x : Fin S → Torus d) :
    absEmpiricalRademacherComplexity (realDeepKoopmanClass N v B) x ≤
      (√(alphaConst d τ) / √(S : ℝ)) *
        (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ := by
  rw [mul_assoc _ B ‖v‖]
  refine absEmpiricalRademacherComplexity_subset_le_sqrt hS hN hτ
    (mul_nonneg hB (norm_nonneg v)) ?_ x
  rintro g ⟨L, _, hprod, rfl⟩
  exact ⟨deepKoopmanCoeffs N L v,
    (norm_deepKoopmanCoeffs_le N L v).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg v)),
    funext fun y ↦ by rw [deepKoopmanEval_apply]⟩

/-- Empirical Rademacher complexity bound with factor `α / √S` for the norm-bounded deep
Koopman-layered class `realDeepKoopmanClass N v B`. -/
theorem lem_rademacher {d S : ℕ} (hS : 0 < S) {N : Finset (Fin d → ℤ)} (hN : N.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d) (x : Fin S → Torus d) :
    absEmpiricalRademacherComplexity (realDeepKoopmanClass N v B) x ≤
      (alphaConst d τ / √(S : ℝ)) *
        (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ :=
  (lem_rademacher_sqrt hS hN hτ hB v x).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sqrt_alphaConst_le hτ) (Real.sqrt_nonneg _))
      (exp_sup'_nonneg hN τ)) hB) (norm_nonneg v)

end RademacherBound

/-! ### 4. Repaired Generalization Bound (`prop:generalization`) & Regularization Remark -/

section GeneralizationBound

open scoped Matrix.Norms.L2Operator

private lemma hasCountablePointwiseDense_lossClass {d : ℕ} {Y₀ : Type*}
    (N : Finset (Fin d → ℤ)) (v : L2Torus d) (B : ℝ) (ℓ : ℝ → Y₀ → ℝ)
    (hcont : ∀ y, Continuous (fun a ↦ ℓ a y)) :
    HasCountablePointwiseDense (lossClass ℓ (realDeepKoopmanClass N v B)) := by
  let S_coeff : Set (EuclideanSpace ℂ N) :=
    {c | ∃ L : List (Matrix N N ℂ),
      (∀ M ∈ L, M ∈ KoopmanGenSet d N) ∧
      (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod ≤ B ∧
      c = deepKoopmanCoeffs N L v}
  let Φ : EuclideanSpace ℂ N → Torus d × Y₀ → ℝ :=
    fun c p ↦ ℓ (∑ n : N, (c n * fourierMode n.1 p.1).re) p.2
  have himg : lossClass ℓ (realDeepKoopmanClass N v B) = Φ '' S_coeff := by
    ext h
    simp only [lossClass_def, realDeepKoopmanClass_def, mem_image, Set.mem_ofPred_eq, S_coeff, Φ]
    constructor
    · rintro ⟨_, ⟨L, hgen, hprod, rfl⟩, rfl⟩
      exact ⟨deepKoopmanCoeffs N L v, ⟨L, hgen, hprod, rfl⟩,
        funext fun p ↦ by dsimp only; rw [deepKoopmanEval_apply, Complex.re_sum]⟩
    · rintro ⟨_, ⟨L, hgen, hprod, rfl⟩, rfl⟩
      exact ⟨fun x ↦ (deepKoopmanEval N L v x).re, ⟨L, hgen, hprod, rfl⟩,
        funext fun p ↦ by dsimp only; rw [deepKoopmanEval_apply, Complex.re_sum]⟩
  rw [himg]
  exact hasCountablePointwiseDense_image_of_continuous S_coeff Φ fun p ↦
    (hcont p.2).comp (continuous_finsetSum Finset.univ fun n _ ↦
      Complex.continuous_re.comp ((EuclideanSpace.proj n).continuous.mul continuous_const))

private lemma empiricalRademacherComplexity_lossClass_le {d S : ℕ} (hS : 0 < S)
    {Y₀ : Type*} {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d) {ℓ : ℝ → Y₀ → ℝ} {L_ℓ : ℝ} (hL : 0 ≤ L_ℓ)
    (hlip : ∀ a b y, |ℓ a y - ℓ b y| ≤ L_ℓ * |a - b|)
    (z : Fin S → Torus d × Y₀) :
    empiricalRademacherComplexity (lossClass ℓ (realDeepKoopmanClass N v B)) z ≤
      L_ℓ * ((alphaConst d τ / √(S : ℝ)) *
        (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖) := by
  let ℱ := realDeepKoopmanClass N v B
  let φ : Fin S → ℝ → ℝ := fun s a ↦ ℓ a (z s).2
  rcases ℱ.eq_empty_or_nonempty with h_emp | hne
  · simp only [ℱ] at h_emp
    rw [lossClass_def, h_emp, image_empty, empiricalRademacherComplexity_empty]
    have hM := exp_sup'_nonneg hN τ
    have hα : 0 ≤ alphaConst d τ := zero_le_one.trans (one_le_alphaConst hτ)
    positivity
  have hbdd_ℱ : ∀ g ∈ ℱ, ∀ s : Fin S, |g (z s).1| ≤ (Fintype.card N : ℝ) * (B * ‖v‖) := by
    rintro _ ⟨L, _, hprod, rfl⟩ s; dsimp only; rw [deepKoopmanEval_apply]
    calc |(∑ n : N, deepKoopmanCoeffs N L v n * fourierMode n.1 (z s).1).re|
        ≤ ∑ n : N, ‖deepKoopmanCoeffs N L v n * fourierMode n.1 (z s).1‖ :=
          (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      _ ≤ ∑ _n : N, (B * ‖v‖) := Finset.sum_le_sum fun n _ ↦ by
          rw [norm_mul, norm_fourierMode_apply, mul_one]
          exact (PiLp.norm_apply_le (deepKoopmanCoeffs N L v) n).trans
            ((norm_deepKoopmanCoeffs_le N L v).trans
              (mul_le_mul_of_nonneg_right hprod (norm_nonneg v)))
      _ = (Fintype.card N : ℝ) * (B * ‖v‖) := by simp
  have hbdd_rad : ∀ ε : Fin S → ℤˣ, BddAbove
      ((fun g : Torus d → ℝ ↦ (S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * g (z s).1) '' ℱ) := fun ε ↦ by
    refine ⟨(S : ℝ)⁻¹ * ((S : ℝ) * ((Fintype.card N : ℝ) * (B * ‖v‖))), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc (∑ s : Fin S, |((ε s : ℤ) : ℝ) * g (z s).1|)
        ≤ ∑ _s : Fin S, (Fintype.card N : ℝ) * (B * ‖v‖) := Finset.sum_le_sum fun s _ ↦ by
          rcases Int.units_eq_one_or (ε s) with h | h <;> rw [h] <;> simpa using hbdd_ℱ g hg s
      _ = (S : ℝ) * ((Fintype.card N : ℝ) * (B * ‖v‖)) := by simp
  have hcontr : empiricalRademacherComplexity (lossClass ℓ ℱ) z ≤
      L_ℓ * empiricalRademacherComplexity ℱ (fun s ↦ (z s).1) := by
    let _ := Classical.decEq (Fin S)
    let _ := Classical.decEq (Fin S → ℝ)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def, Fintype.card_fin]
    have hnn : 0 ≤ (S : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg S)
    have hex : ∀ ε : Fin S → ℤˣ, ∃ g ∈ ℱ,
        sSup ((fun h : Torus d × Y₀ → ℝ ↦ (S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * h (z s)) ''
          lossClass ℓ ℱ) - η <
          (S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * φ s (g (z s).1) := fun ε ↦ by
      obtain ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup ((hne.image _).image _) (sub_lt_self _ hη)
      exact ⟨g, hg, hlt⟩
    choose g hg_mem hg_lt using hex
    let T₀ : Finset (Fin S → ℝ) := Finset.univ.image fun δ s ↦ g δ (z s).1
    have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
    have hlhs : (𝔼 ε : Fin S → ℤˣ,
          sSup ((fun h : Torus d × Y₀ → ℝ ↦ (S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * h (z s)) ''
            lossClass ℓ ℱ)) - η ≤
        (S : ℝ)⁻¹ * 𝔼 ε : Fin S → ℤˣ, T₀.sup' hT₀ fun t ↦
          ∑ s, ((ε s : ℤ) : ℝ) * φ s (t s) := by
      rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin S → ℤˣ))) Finset.univ_nonempty η,
        ← Finset.expect_sub_distrib, Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ (hg_lt ε).le.trans
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun t : Fin S → ℝ ↦ ∑ s, ((ε s : ℤ) : ℝ) * φ s (t s))
            (Finset.mem_image_of_mem (fun δ s ↦ g δ (z s).1) (Finset.mem_univ ε))) hnn)
    have htal := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL φ fun s a b ↦ hlip a b (z s).2
    have hrhs : (S : ℝ)⁻¹ * (𝔼 ε : Fin S → ℤˣ, T₀.sup' hT₀ fun t ↦
          ∑ s, ((ε s : ℤ) : ℝ) * t s) ≤
        𝔼 ε : Fin S → ℤˣ,
          sSup ((fun u : Torus d → ℝ ↦ (S : ℝ)⁻¹ * ∑ s, ((ε s : ℤ) : ℝ) * u (z s).1) '' ℱ) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
      refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
      obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
      exact le_csSup (hbdd_rad ε) (mem_image_of_mem _ (hg_mem δ))
    have hmid : (S : ℝ)⁻¹ * (𝔼 ε : Fin S → ℤˣ, T₀.sup' hT₀ fun t ↦
          ∑ s, ((ε s : ℤ) : ℝ) * φ s (t s)) ≤
        L_ℓ * ((S : ℝ)⁻¹ * 𝔼 ε : Fin S → ℤˣ, T₀.sup' hT₀ fun t ↦
          ∑ s, ((ε s : ℤ) : ℝ) * t s) :=
      (mul_le_mul_of_nonneg_left htal hnn).trans_eq (by ring)
    linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))]
  exact hcontr.trans (mul_le_mul_of_nonneg_left
    ((empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity ⟨_, hbdd_ℱ⟩).trans
      (lem_rademacher hS hN hτ hB v fun s ↦ (z s).1)) hL)

private lemma empiricalSupDiscrepancy_le_max_excess {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty) (x : κ → α)
    (hbdd : BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' 𝒢)) :
    empiricalSupDiscrepancy P 𝒢 x ≤
      max (empiricalSupExcess P 𝒢 x) (empiricalSupExcess P ((-·) '' 𝒢) x) := by
  have hdev : ∀ f : α → ℝ, empiricalExpectation x (-f) - ∫ a, (-f) a ∂P =
      -(empiricalExpectation x f - ∫ a, f a ∂P) := fun f ↦ by
    rw [Pi.neg_def, empiricalExpectation_neg, integral_neg]; ring
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_pos : BddAbove ((fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P) '' 𝒢) :=
    ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hM ⟨f, hf, rfl⟩)⟩
  have hbdd_neg : BddAbove ((fun f ↦ empiricalExpectation x f - ∫ a, f a ∂P) '' ((-·) '' 𝒢)) :=
    ⟨M, by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      dsimp only; rw [hdev]; exact (neg_le_abs _).trans (hM ⟨f, hf, rfl⟩)⟩
  rw [empiricalSupDiscrepancy_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  refine abs_le'.mpr ⟨(le_csSup hbdd_pos ⟨f, hf, rfl⟩).trans (le_max_left _ _), ?_⟩
  rw [← hdev]; exact (le_csSup hbdd_neg ⟨-f, mem_image_of_mem _ hf, rfl⟩).trans (le_max_right _ _)

private lemma measureReal_empiricalSupExcess_tail_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {S : ℕ} (hS : 0 < S) {𝒢 𝒢₀ : Set (α → ℝ)}
    (hsub : 𝒢₀ ⊆ 𝒢) (hcnt : 𝒢₀.Countable) (hmeas : ∀ h ∈ 𝒢, Measurable h)
    {C : ℝ} (hC : 0 < C) (hbdd : ∀ h ∈ 𝒢, ∀ p, |h p| ≤ C)
    (hlim : ∀ h ∈ 𝒢, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ 𝒢₀) ∧
      ∀ p, Tendsto (fun k ↦ u k p) atTop (𝓝 (h p)))
    {R t : ℝ} (hrad : populationRademacherComplexity (Fin S) P 𝒢₀ ≤ R) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin S ↦ P).real
        {z : Fin S → α | 2 * R + t ≤ empiricalSupExcess P 𝒢 z} ≤
      Real.exp (-2 * (S : ℝ) * t ^ 2 / (2 * C) ^ 2) := by
  have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  have hint : ∀ h ∈ 𝒢₀, Integrable h P := fun h hh ↦
    Integrable.of_bound (hmeas h (hsub hh)).aestronglyMeasurable C
      (ae_of_all P fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd h (hsub hh) p))
  have hosc : ∀ h ∈ 𝒢₀, ∀ p q, |h p - h q| ≤ 2 * C := fun h hh p q ↦ by
    linarith [abs_sub (h p) (h q), hbdd h (hsub hh) p, hbdd h (hsub hh) q]
  have hsym := (integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin S) P hcnt
    (fun h hh ↦ hmeas h (hsub hh)) hC.le (fun h hh ↦ hbdd h (hsub hh))).trans
    (mul_le_mul_of_nonneg_left hrad zero_le_two)
  have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin S) P hcnt
    (fun h hh ↦ hmeas h (hsub hh)) hint (mul_pos zero_lt_two hC) hosc ht
  have hsub_ev : {z : Fin S → α | 2 * R + t ≤ empiricalSupExcess P 𝒢 z} ⊆
      {z : Fin S → α | t ≤ empiricalSupExcess P 𝒢₀ z -
        ∫ y, empiricalSupExcess P 𝒢₀ y ∂Measure.pi (fun _ : Fin S ↦ P)} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim z] at hz
    linarith
  exact (measureReal_mono hsub_ev).trans (hmc.trans_eq (by rw [Fintype.card_fin]))

/-- Sharp high-probability two-sided uniform generalization bound over
`lossClass ℓ (realDeepKoopmanClass N v B)` with contraction factor `2 L_ℓ` and confidence term
`C √(2 log(2 / δ) / S)`. -/
theorem prop_generalization_sharp {d S : ℕ} (hS : 0 < S) {Y₀ : Type*} [MeasurableSpace Y₀]
    (P : Measure (Torus d × Y₀)) [IsProbabilityMeasure P]
    {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d)
    {ℓ : ℝ → Y₀ → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ a y, |ℓ a y| ≤ C)
    {L_ℓ : ℝ} (hL : 0 ≤ L_ℓ) (hlip : ∀ a b y, |ℓ a y - ℓ b y| ≤ L_ℓ * |a - b|)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin S ↦ P).real
      {z : Fin S → Torus d × Y₀ |
        empiricalSupDiscrepancy P (lossClass ℓ (realDeepKoopmanClass N v B)) z ≤
          2 * L_ℓ * (alphaConst d τ / √(S : ℝ)) *
            (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ +
          C * √(2 * Real.log (2 / δ) / (S : ℝ))} := by
  have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  let Pn : Measure (Fin S → Torus d × Y₀) := Measure.pi fun _ : Fin S ↦ P
  let ℱ := realDeepKoopmanClass N v B
  let 𝒢 := lossClass ℓ ℱ
  let R_term : ℝ := L_ℓ * ((alphaConst d τ / √(S : ℝ)) *
    (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖)
  let t_conf : ℝ := C * √(2 * Real.log (2 / δ) / (S : ℝ))
  have hR_eq : 2 * L_ℓ * (alphaConst d τ / √(S : ℝ)) *
      (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ = 2 * R_term := by
    dsimp [R_term]; ring
  have hR_nn : 0 ≤ R_term := by
    have hM := exp_sup'_nonneg hN τ
    have hα : 0 ≤ alphaConst d τ := zero_le_one.trans (one_le_alphaConst hτ)
    dsimp [R_term]; positivity
  rw [hR_eq]
  change 1 - δ ≤ Pn.real {z | empiricalSupDiscrepancy P 𝒢 z ≤ 2 * R_term + t_conf}
  rcases 𝒢.eq_empty_or_nonempty with h_emp | hne
  · have huniv : {z : Fin S → Torus d × Y₀ |
        empiricalSupDiscrepancy P 𝒢 z ≤ 2 * R_term + t_conf} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, h_emp, empiricalSupDiscrepancy_empty]
      have ht_nn : 0 ≤ t_conf := mul_nonneg hC (Real.sqrt_nonneg _)
      linarith
    rw [huniv, probReal_univ]; linarith
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have h_zero : ∀ z : Fin S → Torus d × Y₀, empiricalSupDiscrepancy P 𝒢 z = 0 := fun z ↦
      le_antisymm (by
        rw [empiricalSupDiscrepancy_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
        have hh0 : (fun p : Torus d × Y₀ ↦ ℓ (g p.1) p.2) = 0 :=
          funext fun p ↦ abs_nonpos_iff.mp (hbdd (g p.1) p.2)
        simp [hh0]) (empiricalSupDiscrepancy_nonneg _ _ _)
    have huniv : {z : Fin S → Torus d × Y₀ |
        empiricalSupDiscrepancy P 𝒢 z ≤ 2 * R_term + t_conf} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, h_zero z, t_conf, zero_mul, add_zero]
      linarith
    rw [huniv, probReal_univ]; linarith
  have hℓ_cont : ∀ y, Continuous (fun a ↦ ℓ a y) := fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_ℓ) fun a b ↦ by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact hlip a b y).continuous
  obtain ⟨𝒢₀, hsub₀, hcnt₀, hlim₀⟩ := hasCountablePointwiseDense_lossClass N v B ℓ hℓ_cont
  have hmeas_𝒢 : ∀ h ∈ 𝒢, Measurable h := by
    rintro _ ⟨_, ⟨L, _, _, rfl⟩, rfl⟩
    exact hℓ_meas.comp
      (((Complex.continuous_re.comp (deepKoopmanEval N L v).continuous).measurable.comp
        measurable_fst).prodMk measurable_snd)
  have hbdd_𝒢 : ∀ h ∈ 𝒢, ∀ p : Torus d × Y₀, |h p| ≤ C := by
    rintro _ ⟨g, _, rfl⟩ p; exact hbdd (g p.1) p.2
  have hrad_𝒢₀ : populationRademacherComplexity (Fin S) P 𝒢₀ ≤ R_term := by
    rw [populationRademacherComplexity_def]
    calc ∫ z, empiricalRademacherComplexity 𝒢₀ z ∂Pn
        ≤ ∫ _z, R_term ∂Pn := integral_mono
          (integrable_empiricalRademacherComplexity_of_bdd P hcnt₀
            (fun h hh ↦ hmeas_𝒢 h (hsub₀ hh)) hC_pos.le (fun h hh ↦ hbdd_𝒢 h (hsub₀ hh)))
          (integrable_const R_term) fun z ↦ by
            rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub₀ hbdd_𝒢 hlim₀ z]
            exact empiricalRademacherComplexity_lossClass_le hS hN hτ hB v hL hlip z
      _ = R_term := by simp [Pn]
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have ht_nn : 0 ≤ t_conf := mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-2 * (S : ℝ) * t_conf ^ 2 / (2 * C) ^ 2) = δ / 2 := by
    have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
    have hCne : C ≠ 0 := hC_pos.ne'
    have harg : -2 * (S : ℝ) * t_conf ^ 2 / (2 * C) ^ 2 = -Real.log (2 / δ) := by
      dsimp [t_conf]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog_nn) (Nat.cast_nonneg S))]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
  have htail_pos : Pn.real {z | 2 * R_term + t_conf ≤ empiricalSupExcess P 𝒢 z} ≤ δ / 2 :=
    (measureReal_empiricalSupExcess_tail_le P hS hsub₀ hcnt₀ hmeas_𝒢 hC_pos hbdd_𝒢 hlim₀
      hrad_𝒢₀ ht_nn).trans_eq hexp_eq
  have htail_neg : Pn.real {z | 2 * R_term + t_conf ≤ empiricalSupExcess P ((-·) '' 𝒢) z} ≤
      δ / 2 := by
    have hrad_neg : populationRademacherComplexity (Fin S) P ((-·) '' 𝒢₀) ≤ R_term := by
      simpa only [populationRademacherComplexity_def, empiricalRademacherComplexity_neg] using
        hrad_𝒢₀
    refine (measureReal_empiricalSupExcess_tail_le P hS (image_mono hsub₀) (hcnt₀.image _)
      (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas_𝒢 f hf).neg) hC_pos
      (by rintro _ ⟨f, hf, rfl⟩ p; exact (abs_neg _).trans_le (hbdd_𝒢 f hf p))
      (by
        rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := hlim₀ f hf
        exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu k), fun p ↦ (hlim p).neg⟩)
      hrad_neg ht_nn).trans_eq hexp_eq
  let A : Set (Fin S → Torus d × Y₀) := {z | empiricalSupDiscrepancy P 𝒢 z ≤ 2 * R_term + t_conf}
  let B₁ : Set (Fin S → Torus d × Y₀) := {z | 2 * R_term + t_conf ≤ empiricalSupExcess P 𝒢 z}
  let B₂ : Set (Fin S → Torus d × Y₀) :=
    {z | 2 * R_term + t_conf ≤ empiricalSupExcess P ((-·) '' 𝒢) z}
  have huniv_sub : Set.univ ⊆ A ∪ (B₁ ∪ B₂) := fun z _ ↦ by
    by_cases hA : z ∈ A
    · exact Or.inl hA
    · right
      have hgt : 2 * R_term + t_conf < empiricalSupDiscrepancy P 𝒢 z :=
        lt_of_not_ge (by simpa [A] using hA)
      have hint_𝒢 : ∀ h ∈ 𝒢, Integrable h P := fun h hh ↦
        Integrable.of_bound (hmeas_𝒢 h hh).aestronglyMeasurable C
          (ae_of_all P fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd_𝒢 h hh p))
      have hosc_𝒢 : ∀ h ∈ 𝒢, ∀ p q, |h p - h q| ≤ 2 * C := fun h hh p q ↦ by
        linarith [abs_sub (h p) (h q), hbdd_𝒢 h hh p, hbdd_𝒢 h hh q]
      have hmax := empiricalSupDiscrepancy_le_max_excess P hne z
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint_𝒢 hosc_𝒢 z)
      exact le_max_iff.mp (hgt.le.trans hmax)
  have hbad : Pn.real (B₁ ∪ B₂) ≤ δ :=
    (measureReal_union_le B₁ B₂).trans (by linarith [htail_pos, htail_neg])
  have hun : 1 ≤ Pn.real A + Pn.real (B₁ ∪ B₂) :=
    (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv_sub).trans (measureReal_union_le A (B₁ ∪ B₂)))
  linarith

/-- High-probability two-sided uniform generalization bound over
`lossClass ℓ (realDeepKoopmanClass N v B)` with confidence penalty `3 C √(2 log(2 / δ) / S)`,
derived as a monotonicity corollary of `prop_generalization_sharp`. -/
theorem prop_generalization {d S : ℕ} (hS : 0 < S) {Y₀ : Type*} [MeasurableSpace Y₀]
    (P : Measure (Torus d × Y₀)) [IsProbabilityMeasure P]
    {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d)
    {ℓ : ℝ → Y₀ → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ a y, |ℓ a y| ≤ C)
    {L_ℓ : ℝ} (hL : 0 ≤ L_ℓ) (hlip : ∀ a b y, |ℓ a y - ℓ b y| ≤ L_ℓ * |a - b|)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin S ↦ P).real
      {z : Fin S → Torus d × Y₀ |
        empiricalSupDiscrepancy P (lossClass ℓ (realDeepKoopmanClass N v B)) z ≤
          2 * L_ℓ * (alphaConst d τ / √(S : ℝ)) *
            (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ +
          3 * C * √(2 * Real.log (2 / δ) / (S : ℝ))} := by
  refine (prop_generalization_sharp hS P hN hτ hB v hℓ_meas hC hbdd hL hlip hδ hδ1).trans ?_
  refine measureReal_mono fun z hz ↦ ?_
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hsqrt_nn : 0 ≤ √(2 * Real.log (2 / δ) / (S : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- Explicit simultaneous generalization inequality matching the displayed form in Proposition 14
(`prop:generalization`, L493–497): with probability at least `1 - δ`, every
`h ∈ lossClass ℓ (realDeepKoopmanClass N v B)` satisfies `𝔼[h] ≤ (1 / S) ∑ h(z_s) + …`. -/
theorem prop_generalization_forall_mem {d S : ℕ} (hS : 0 < S) {Y₀ : Type*} [MeasurableSpace Y₀]
    (P : Measure (Torus d × Y₀)) [IsProbabilityMeasure P]
    {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    {B : ℝ} (hB : 0 ≤ B) (v : L2Torus d)
    {ℓ : ℝ → Y₀ → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ a y, |ℓ a y| ≤ C)
    {L_ℓ : ℝ} (hL : 0 ≤ L_ℓ) (hlip : ∀ a b y, |ℓ a y - ℓ b y| ≤ L_ℓ * |a - b|)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin S ↦ P).real
      {z : Fin S → Torus d × Y₀ |
        ∀ h ∈ lossClass ℓ (realDeepKoopmanClass N v B),
          ∫ p, h p ∂P ≤ empiricalExpectation z h +
            2 * L_ℓ * (alphaConst d τ / √(S : ℝ)) *
              (N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) * B * ‖v‖ +
            3 * C * √(2 * Real.log (2 / δ) / (S : ℝ))} := by
  have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  refine (prop_generalization hS P hN hτ hB v hℓ_meas hC hbdd hL hlip hδ hδ1).trans ?_
  refine measureReal_mono fun z hz h hh ↦ ?_
  simp only [Set.mem_ofPred_eq] at hz
  let 𝒢 := lossClass ℓ (realDeepKoopmanClass N v B)
  have hmeas_𝒢 : ∀ f ∈ 𝒢, Measurable f := by
    rintro _ ⟨_, ⟨L, _, _, rfl⟩, rfl⟩
    exact hℓ_meas.comp
      (((Complex.continuous_re.comp (deepKoopmanEval N L v).continuous).measurable.comp
        measurable_fst).prodMk measurable_snd)
  have hint_𝒢 : ∀ f ∈ 𝒢, Integrable f P := fun f hf ↦
    Integrable.of_bound (hmeas_𝒢 f hf).aestronglyMeasurable C
      (ae_of_all P fun p ↦ by
        rcases hf with ⟨g, _, rfl⟩
        exact (Real.norm_eq_abs _).trans_le (hbdd (g p.1) p.2))
  have hosc_𝒢 : ∀ f ∈ 𝒢, ∀ p q, |f p - f q| ≤ 2 * C := by
    rintro _ ⟨g, _, rfl⟩ p q
    linarith [abs_sub (ℓ (g p.1) p.2) (ℓ (g q.1) q.2), hbdd (g p.1) p.2, hbdd (g q.1) q.2]
  have hle_sup : |empiricalExpectation z h - ∫ p, h p ∂P| ≤ empiricalSupDiscrepancy P 𝒢 z := by
    rw [empiricalSupDiscrepancy_def]
    exact le_csSup (bddAbove_empiricalSupDiscrepancy_of_osc P hint_𝒢 hosc_𝒢 z) ⟨h, hh, rfl⟩
  have hdiff : ∫ p, h p ∂P - empiricalExpectation z h ≤ empiricalSupDiscrepancy P 𝒢 z := by
    rw [abs_sub_comm] at hle_sup
    exact (le_abs_self _).trans hle_sup
  linarith

/-- Joint-hypothesis non-vacuity witness for `prop_generalization` with nontrivial `1`-Lipschitz
bounded loss `ℓ(a, y) = min 1 |a - y|` on `Torus 1 × ℝ`. -/
theorem prop_generalization_witness :
    let N : Finset (Fin 1 → ℤ) := {![1]}
    let hN : N.Nonempty := Finset.singleton_nonempty _
    let v : L2Torus 1 := fourierModeLp ![1]
    let P : Measure (Torus 1 × ℝ) :=
      (torusMeasure 1).prod TauCeti.Probability.rademacherMeasure
    let ℓ : ℝ → ℝ → ℝ := fun a y ↦ min 1 |a - y|
    Measurable (Function.uncurry ℓ) ∧
      (∀ a y, |ℓ a y| ≤ 1) ∧
      (∀ a b y, |ℓ a y - ℓ b y| ≤ 1 * |a - b|) ∧
      (1 - (1 / 10 : ℝ)) ≤ (Measure.pi fun _ : Fin 4 ↦ P).real
        {z : Fin 4 → Torus 1 × ℝ |
          empiricalSupDiscrepancy P (lossClass ℓ (realDeepKoopmanClass N v 2)) z ≤
            2 * 1 * (alphaConst 1 1 / √((4 : ℕ) : ℝ)) *
              (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) * 2 * ‖v‖ +
            3 * 1 * √(2 * Real.log (2 / (1 / 10 : ℝ)) / ((4 : ℕ) : ℝ))} := by
  intro N hN v P ℓ
  have hℓ_cont : Continuous (Function.uncurry ℓ) :=
    continuous_const.min (continuous_abs.comp (continuous_fst.sub continuous_snd))
  have hbdd : ∀ a y, |ℓ a y| ≤ 1 := fun a y ↦
    abs_le.mpr ⟨by linarith [le_min (zero_le_one : (0 : ℝ) ≤ 1) (abs_nonneg (a - y))],
      min_le_left _ _⟩
  have hlip : ∀ a b y, |ℓ a y - ℓ b y| ≤ 1 * |a - b| := fun a b y ↦ by
    rw [one_mul]
    have hstep : ∀ u w : ℝ, min 1 |u - y| - min 1 |w - y| ≤ |u - w| := fun u w ↦ by
      have htri : |u - y| - |w - y| ≤ |u - w| :=
        (abs_sub_abs_le_abs_sub (u - y) (w - y)).trans_eq (congrArg abs (by ring))
      by_cases hu : 1 ≤ |u - y| <;> by_cases hw : 1 ≤ |w - y|
      · simp [min_eq_left hu, min_eq_left hw]
      · rw [min_eq_left hu, min_eq_right (le_of_not_ge hw)]
        linarith
      · rw [min_eq_right (le_of_not_ge hu), min_eq_left hw]
        linarith [abs_nonneg (u - w)]
      · rw [min_eq_right (le_of_not_ge hu), min_eq_right (le_of_not_ge hw)]
        exact htri
    exact abs_sub_le_iff.mpr ⟨hstep a b, (hstep b a).trans_eq (abs_sub_comm b a)⟩
  exact ⟨hℓ_cont.measurable, hbdd, hlip,
    prop_generalization (by decide) P hN zero_lt_one (by norm_num) v hℓ_cont.measurable
      zero_le_one hbdd zero_le_one hlip (by norm_num) (by norm_num)⟩

/-- Controlling layerwise generator norms `‖L_j‖ ≤ b_j` yields `∏ ‖e^{L_j}‖ ≤ ∏ exp(b_j)`,
bounding the capacity parameter `B` of `realDeepKoopmanClass N v B`. -/
theorem rmk_regularization {d : ℕ} {N : Finset (Fin d → ℤ)} (L : List (Matrix N N ℂ))
    (b : Matrix N N ℂ → ℝ)
    (hb : ∀ M ∈ L, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M‖ ≤ b M) :
    (L.map fun M ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖).prod ≤
      (L.map fun M ↦ Real.exp (b M)).prod := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons]
    have hone : ‖(1 : Matrix N N ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hM_exp : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖ ≤
        Real.exp (b M) := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      have hexp : ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
        simpa using TauCeti.norm_exp_smul_le (𝕜 := ℂ) hone M (1 : ℂ)
      exact hexp.trans (Real.exp_le_exp.mpr <|
        (Matrix.l2_opNorm_toEuclideanCLM M).symm.trans_le (hb M (List.mem_cons_self ..)))
    have hnn : 0 ≤
        (Ms.map fun K ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp K)‖).prod :=
      List.prod_nonneg fun _ hr ↦ let ⟨_, _, h⟩ := List.mem_map.mp hr; h ▸ norm_nonneg _
    exact mul_le_mul hM_exp (ih fun K hK ↦ hb K (List.mem_cons_of_mem M hK)) hnn
      (Real.exp_pos _).le

/-- Any deep Koopman-layered function whose layers satisfy `‖e^{L_j}‖ ≤ r_j` belongs to
`realDeepKoopmanClass N v (∏ r_j)`. -/
theorem rmk_regularization_mem_class {d : ℕ} {N : Finset (Fin d → ℤ)} (v : L2Torus d)
    (L : List (Matrix N N ℂ)) (hgen : ∀ M ∈ L, M ∈ KoopmanGenSet d N)
    (r : Matrix N N ℂ → ℝ)
    (hr : ∀ M ∈ L, ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖ ≤ r M) :
    (fun x ↦ (deepKoopmanEval N L v x).re) ∈
      realDeepKoopmanClass N v (L.map r).prod := by
  refine ⟨L, hgen, ?_, rfl⟩
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons]
    have hM := hr M (List.mem_cons_self ..)
    have hnn : 0 ≤
        (Ms.map fun K ↦ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp K)‖).prod :=
      List.prod_nonneg fun _ hu ↦ let ⟨_, _, h⟩ := List.mem_map.mp hu; h ▸ norm_nonneg _
    exact mul_le_mul hM
      (ih (fun K hK ↦ hgen K (List.mem_cons_of_mem M hK))
        (fun K hK ↦ hr K (List.mem_cons_of_mem M hK))) hnn ((norm_nonneg _).trans hM)

end GeneralizationBound

/-! ### 5. Counterexamples to Literal Statement Discrepancies in `prop:generalization` -/

section DiscrepancyCounterexamples

open scoped Matrix.Norms.L2Operator

/-- For every confidence parameter `δ ∈ (0, 1]`, `log(δ / 2)` is strictly negative (whereas the
McDiarmid confidence term requires `log(2 / δ) ≥ 0`). -/
theorem prop_generalization_log_neg_counterexample {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (δ / 2) < 0 :=
  Real.log_neg (by linarith) (by linarith)

/-- On the product probability measure `P = torusMeasure 1 × rademacherMeasure`, nonzero observable
`v ∈ L2ZeroTorus 1` (`0 ∉ N = {![1]}`), and `0`-Lipschitz `1`-bounded loss
`ℓ(a, y) = max (-1) (min 1 y)`, there exists `h₀ ∈ lossClass ℓ (realDeepKoopmanClass N v 1)` such
that at `δ = 1 / 4` (`log(δ / 2) < 0`) and `S = 1`, for every nonpositive confidence term `t ≤ 0`,
the event `∫ h₀ ∂P ≤ (1 / S) ∑ h₀(z_s) + (α / √S) max_{j ∈ N} e^{τ ‖j‖₁} B ‖v‖ + t` holds with
probability at most `1 / 2 < 3 / 4 = 1 - δ`. -/
theorem prop_generalization_log_sign_counterexample :
    let N : Finset (Fin 1 → ℤ) := {![1]}
    let hN : N.Nonempty := Finset.singleton_nonempty _
    let η : ℝ := (4 * alphaConst 1 1 * Real.exp 1)⁻¹
    let v : L2Torus 1 := (η : ℂ) • fourierModeLp ![1]
    let P : Measure (Torus 1 × ℝ) :=
      (torusMeasure 1).prod TauCeti.Probability.rademacherMeasure
    let ℓ : ℝ → ℝ → ℝ := fun _ y ↦ max (-1) (min 1 y)
    (∀ n ∈ N, n ≠ 0) ∧ v ∈ L2ZeroTorus 1 ∧ v ≠ 0 ∧
    Measurable (Function.uncurry ℓ) ∧ (∀ a y, |ℓ a y| ≤ 1) ∧
    (∀ a b y, |ℓ a y - ℓ b y| ≤ 0 * |a - b|) ∧
    ∃ h₀ ∈ lossClass ℓ (realDeepKoopmanClass N v 1),
      ∀ t : ℝ, t ≤ 0 →
        (Measure.pi fun _ : Fin 1 ↦ P).real
          {z : Fin 1 → Torus 1 × ℝ |
            ∫ p, h₀ p ∂P ≤ empiricalExpectation z h₀ +
              (alphaConst 1 1 / √((1 : ℕ) : ℝ)) *
                (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) * 1 * ‖v‖ + t} <
          1 - (1 / 4 : ℝ) := by
  intro N hN η v P ℓ
  have h1_ne : (![1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hα_pos : 0 < alphaConst 1 1 := zero_lt_one.trans_le (one_le_alphaConst zero_lt_one)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hv_norm : ‖v‖ = η := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le,
      (orthonormal_fourierModeLp (d := 1)).1 ![1], mul_one]
  refine ⟨fun n hn ↦ (Finset.mem_singleton.mp hn) ▸ h1_ne,
    Submodule.smul_mem _ _ (fourierModeLp_mem_L2ZeroTorus h1_ne),
    fun hv0 ↦ hη_pos.ne' (by simpa [hv0] using hv_norm.symm),
    (continuous_const.max (continuous_const.min continuous_snd)).measurable,
    fun _ y ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun _ _ _ ↦ by simp [ℓ], ?_⟩
  let g₀ : Torus 1 → ℝ := fun x ↦ (deepKoopmanEval N [0] v x).re
  have hg₀ : g₀ ∈ realDeepKoopmanClass N v 1 :=
    ⟨[0], fun K hK ↦ List.mem_singleton.mp hK ▸ zero_mem_koopmanGenSet N, by simp, rfl⟩
  let h₀ : Torus 1 × ℝ → ℝ := fun p ↦ ℓ (g₀ p.1) p.2
  refine ⟨h₀, ⟨g₀, hg₀, rfl⟩, fun t ht ↦ ?_⟩
  have hh₀_eq : ∀ p : Torus 1 × ℝ, h₀ p = max (-1) (min 1 p.2) := fun _ ↦ rfl
  have hint_h₀ : ∫ p, h₀ p ∂P = 0 := by
    simp_rw [hh₀_eq]
    rw [MeasureTheory.integral_prod _ (Integrable.of_bound
      (continuous_const.max (continuous_const.min continuous_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le
        (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)))]
    have hy : ∫ y : ℝ, max (-1) (min 1 y) ∂TauCeti.Probability.rademacherMeasure = 0 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
    simp [hy]
  have hrad_val : (alphaConst 1 1 / √((1 : ℕ) : ℝ)) *
      (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) * 1 * ‖v‖ = 1 / 4 := by
    have hsup : (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) = Real.exp 1 := by
      simp [N, l1FreqNorm_def]
    rw [hsup, hv_norm, Nat.cast_one, Real.sqrt_one, div_one]
    dsimp [η]
    have h1 : alphaConst 1 1 ≠ 0 := hα_pos.ne'
    have h2 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
  let Pn : Measure (Fin 1 → Torus 1 × ℝ) := Measure.pi fun _ : Fin 1 ↦ P
  let E : Set (Fin 1 → Torus 1 × ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.univ ×ˢ {(-1 : ℝ)}
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦
    MeasurableSet.univ.prod (measurableSet_singleton _)
  have hE_prob : Pn.real E = 1 / 2 := by
    rw [measureReal_def, Measure.pi_pi]
    simp only [Fin.prod_univ_one, P, Measure.prod_prod, measure_univ, one_mul,
      TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  have hsub : {z : Fin 1 → Torus 1 × ℝ |
      ∫ p, h₀ p ∂P ≤ empiricalExpectation z h₀ +
        (alphaConst 1 1 / √((1 : ℕ) : ℝ)) *
          (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) * 1 * ‖v‖ + t} ⊆ Eᶜ := by
    intro z hz hzE
    simp only [Set.mem_ofPred_eq, hint_h₀, hrad_val] at hz
    have hz0 : (z 0).2 = -1 := by
      have := hzE 0 (Set.mem_univ 0)
      simpa using this
    have hemp : empiricalExpectation z h₀ = -1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, Fin.sum_univ_one, hh₀_eq, hz0]
      norm_num
    linarith
  have hsum_compl : Pn.real Eᶜ + Pn.real E = 1 := by
    rw [← measureReal_union (disjoint_compl_left_iff_subset.mpr subset_rfl) hE_meas,
      compl_union_self, probReal_univ]
  have hle : Pn.real {z : Fin 1 → Torus 1 × ℝ |
      ∫ p, h₀ p ∂P ≤ empiricalExpectation z h₀ +
        (alphaConst 1 1 / √((1 : ℕ) : ℝ)) *
          (N.sup' hN fun j ↦ Real.exp (1 * (l1FreqNorm j : ℝ))) * 1 * ‖v‖ + t} ≤ Pn.real Eᶜ :=
    measureReal_mono hsub
  linarith [hle, hsum_compl, hE_prob]

/-- Whenever `N ⊂ ℤ^d` contains at least one nonzero multi-index `n₀ ≠ 0`, the unconstrained
supremum `sup_{L ∈ T(N, ℂ)} ‖e^L‖` is infinite: for every real threshold `M`, there exists
`L ∈ T(N, ℂ)` with `M < ‖e^L‖`. -/
theorem prop_generalization_unbounded_sup_counterexample {d : ℕ} {N : Finset (Fin d → ℤ)}
    {n₀ : Fin d → ℤ} (hn₀ : n₀ ∈ N) (hne : n₀ ≠ 0) (M : ℝ) :
    ∃ L ∈ KoopmanGenSet d N,
      M < ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L)‖ := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin d, n₀ k ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  let s : ℝ := if (0 : ℤ) < n₀ k₀ then 1 else -1
  have hsn : 0 < s * (n₀ k₀ : ℝ) := by
    dsimp [s]; split_ifs with hpos
    · have : (0 : ℝ) < (n₀ k₀ : ℝ) := Int.cast_pos.mpr hpos; linarith
    · have : (n₀ k₀ : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hk₀)
      linarith
  let t : ℝ := max 0 (Real.log (max M 0 + 1) / (s * (n₀ k₀ : ℝ)) + 1)
  let c : ℂ := ((-t * s : ℝ) : ℂ) * Complex.I
  let A : Fin d → List (Matrix N N ℂ) := fun k ↦ if k = k₀ then [c • (1 : Matrix N N ℂ)] else [0]
  let L : Matrix N N ℂ := ∑ k : Fin d, (A k).prod * diagFreqMat d N k
  refine ⟨L, ⟨A, fun k K hK ↦ ?_, rfl⟩, ?_⟩
  · dsimp [A] at hK; split_ifs at hK
    · exact List.mem_singleton.mp hK ▸ isMultiToeplitz_one.smul c
    · exact List.mem_singleton.mp hK ▸ isMultiToeplitz_zero
  · have hL_eq : L = Matrix.diagonal (fun l : N ↦ (((t * s * (l.1 k₀ : ℝ) : ℝ) : ℂ))) := by
      dsimp [L]; rw [Finset.sum_eq_single k₀]
      · dsimp [A]
        rw [ite_eq_left rfl, List.prod_singleton, Matrix.smul_mul, Matrix.one_mul, diagFreqMat_def]
        ext l m; by_cases hlm : l = m
        · subst hlm
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, c,
            Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast]
          calc -(t : ℂ) * (s : ℂ) * Complex.I * (Complex.I * (l.1 k₀ : ℂ))
              = -(t : ℂ) * (s : ℂ) * (Complex.I * Complex.I) * (l.1 k₀ : ℂ) := by ring
            _ = (t : ℂ) * (s : ℂ) * (l.1 k₀ : ℂ) := by rw [Complex.I_mul_I]; ring
        · simp [Matrix.diagonal_apply_ne _ hlm]
      · intro k _ hkk₀; simp [A, hkk₀]
      · simp
    have hexp_eq : NormedSpace.exp L =
        Matrix.diagonal (fun l : N ↦ NormedSpace.exp (((t * s * (l.1 k₀ : ℝ) : ℝ) : ℂ))) := by
      rw [hL_eq, Matrix.exp_diagonal]; congr 1; ext l
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : N ↦ ℂ) l) (continuous_apply l) _
    let e₀ : EuclideanSpace ℂ N := EuclideanSpace.single ⟨n₀, hn₀⟩ (1 : ℂ)
    have hvec : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L) e₀‖ =
        Real.exp (t * (s * (n₀ k₀ : ℝ))) := by
      have hcoord : Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L) e₀ =
          EuclideanSpace.single ⟨n₀, hn₀⟩
            (NormedSpace.exp (((t * s * (n₀ k₀ : ℝ) : ℝ) : ℂ))) := by
        ext l; change ((NormedSpace.exp L) *ᵥ e₀.ofLp) l = _
        rw [hexp_eq, Matrix.mulVec_diagonal]
        by_cases h : l = ⟨n₀, hn₀⟩
        · subst h; simp [e₀]
        · simp [e₀, h]
      rw [hcoord]
      simp only [PiLp.norm_single, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      ring_nf
    have hM_lt : M < Real.exp (t * (s * (n₀ k₀ : ℝ))) := by
      have hmul := (div_lt_iff₀ hsn).mp
        (lt_of_lt_of_le (lt_add_one _) (le_max_right 0 _ : _ ≤ t))
      have hexp_lt := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by positivity : (0 : ℝ) < max M 0 + 1)] at hexp_lt
      exact lt_of_le_of_lt (le_trans (le_max_left M 0) (by linarith)) hexp_lt
    calc M < Real.exp (t * (s * (n₀ k₀ : ℝ))) := hM_lt
      _ = ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L) e₀‖ := hvec.symm
      _ ≤ ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L)‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp L)‖ := by simp [e₀]

/-- Without a Lipschitz hypothesis on the `1`-bounded loss `ℓ`, Talagrand contraction fails on the
deep Koopman loss class `lossClass ℓ (realDeepKoopmanClass {![1]} ((ε : ℂ) • fourierModeLp ![1])
1)`: for every `ε > 0`, `0 ∉ N`, `v ∈ L2ZeroTorus 1`, `v ≠ 0`, and `‖v‖ = ε`, yet composing with
the measurable `1`-bounded step loss `ℓ(a, _) = if 0 < a then 1 else -1` yields
`empiricalRademacherComplexity (lossClass ℓ (realDeepKoopmanClass N v 1)) (fun _ ↦ (0, ())) = 1`
even as `‖v‖ = ε → 0`. -/
theorem prop_generalization_nonlipschitz_counterexample {ε : ℝ} (hε : 0 < ε) :
    let N : Finset (Fin 1 → ℤ) := {![1]}
    let v : L2Torus 1 := (ε : ℂ) • fourierModeLp ![1]
    let ℓ : ℝ → Unit → ℝ := fun a _ ↦ if 0 < a then 1 else -1
    let z : Fin 1 → Torus 1 × Unit := fun _ ↦ (0, ())
    (∀ n ∈ N, n ≠ 0) ∧ v ∈ L2ZeroTorus 1 ∧ v ≠ 0 ∧ ‖v‖ = ε ∧
    Measurable (Function.uncurry ℓ) ∧ (∀ a y, |ℓ a y| ≤ 1) ∧
    empiricalRademacherComplexity (lossClass ℓ (realDeepKoopmanClass N v 1)) z = 1 := by
  intro N v ℓ z
  have h1_ne : (![1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hv_norm : ‖v‖ = ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      (orthonormal_fourierModeLp (d := 1)).1 ![1], mul_one]
  have hℓ_meas : Measurable (Function.uncurry ℓ) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_const measurable_const
  refine ⟨fun n hn ↦ (Finset.mem_singleton.mp hn) ▸ h1_ne,
    Submodule.smul_mem _ _ (fourierModeLp_mem_L2ZeroTorus h1_ne),
    fun hv0 ↦ hε.ne' (by simpa [hv0] using hv_norm.symm),
    hv_norm, hℓ_meas, fun a _ ↦ by dsimp [ℓ]; split_ifs <;> norm_num, ?_⟩
  let i₀ : N := ⟨![1], Finset.mem_singleton_self _⟩
  have huniv_N : (Finset.univ : Finset N) = {i₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp j.2)
  have hq0 : fourierMode (![1] : Fin 1 → ℤ) (0 : Torus 1) = 1 := by
    have hsingle : (![1] : Fin 1 → ℤ) = Pi.single 0 1 := by ext k; fin_cases k; rfl
    rw [fourierMode_apply, hsingle, UnitAddTorus.mFourier_single]
    exact fourier_eval_zero 1
  have han : analysisMap 1 N v i₀ = (ε : ℂ) := by
    rw [analysisMap_apply_coord, inner_smul_right, inner_fourierModeLp]
    simp [i₀]
  let g₁ : Torus 1 → ℝ := fun x ↦ (deepKoopmanEval N [0] v x).re
  have hg₁_mem : g₁ ∈ realDeepKoopmanClass N v 1 :=
    ⟨[0], fun K hK ↦ List.mem_singleton.mp hK ▸ zero_mem_koopmanGenSet N, by simp, rfl⟩
  have hg₁_zero : g₁ 0 = ε := by
    dsimp only [g₁]
    rw [deepKoopmanEval_apply, huniv_N, Finset.sum_singleton, hq0, mul_one,
      deepKoopmanCoeffs_def]
    simp only [List.map_singleton, NormedSpace.exp_zero, List.prod_singleton]
    change (((1 : Matrix N N ℂ) *ᵥ (analysisMap 1 N v).ofLp) i₀).re = ε
    rw [Matrix.one_mulVec, han, Complex.ofReal_re]
  let M : Matrix N N ℂ := (Real.pi : ℂ) • diagFreqMat 1 N 0
  have hM_gen : M ∈ KoopmanGenSet 1 N := by
    refine ⟨fun _ ↦ [(Real.pi : ℂ) • (1 : Matrix N N ℂ)], fun _ K hK ↦ ?_, ?_⟩
    · exact List.mem_singleton.mp hK ▸ isMultiToeplitz_one.smul (Real.pi : ℂ)
    · simp [M]
  have hM_eq : M = Matrix.diagonal (fun _ : N ↦ (Real.pi : ℂ) * Complex.I) := by
    ext l m
    have hl : l = i₀ := Subtype.ext (Finset.mem_singleton.mp l.2)
    have hm : m = i₀ := Subtype.ext (Finset.mem_singleton.mp m.2)
    subst hl hm
    simp [M, diagFreqMat_def, i₀]
  have hexp_M : NormedSpace.exp M = (-1 : Matrix N N ℂ) := by
    rw [hM_eq, Matrix.exp_diagonal]
    ext l m
    have hl : l = i₀ := Subtype.ext (Finset.mem_singleton.mp l.2)
    have hm : m = i₀ := Subtype.ext (Finset.mem_singleton.mp m.2)
    subst hl hm
    simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq]
    exact (NormedSpace.map_exp (Pi.evalRingHom (fun _ : N ↦ ℂ) i₀) (continuous_apply i₀)
      (fun _ : N ↦ (Real.pi : ℂ) * Complex.I)).trans (by simp [← Complex.exp_eq_exp_ℂ])
  have hexp_norm : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M)‖ ≤ 1 := by
    rw [hexp_M, map_neg, map_one, norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  let g₂ : Torus 1 → ℝ := fun x ↦ (deepKoopmanEval N [M] v x).re
  have hg₂_mem : g₂ ∈ realDeepKoopmanClass N v 1 :=
    ⟨[M], fun K hK ↦ List.mem_singleton.mp hK ▸ hM_gen, by simpa using hexp_norm, rfl⟩
  have hg₂_zero : g₂ 0 = -ε := by
    dsimp only [g₂]
    rw [deepKoopmanEval_apply, huniv_N, Finset.sum_singleton, hq0, mul_one,
      deepKoopmanCoeffs_def]
    change (((NormedSpace.exp M * 1) *ᵥ (analysisMap 1 N v).ofLp) i₀).re = -ε
    rw [hexp_M, mul_one, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
    change (-(analysisMap 1 N v i₀)).re = -ε
    rw [han, Complex.neg_re, Complex.ofReal_re]
  let _ := Classical.decEq (Fin 1)
  rw [empiricalRademacherComplexity_def, Fintype.card_fin]
  have hvals : ∀ σ : Fin 1 → ℤˣ,
      sSup ((fun h : Torus 1 × Unit → ℝ ↦ ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ((σ i : ℤ) : ℝ) * h (z i))
        '' lossClass ℓ (realDeepKoopmanClass N v 1)) = 1 := fun σ ↦ by
    apply le_antisymm
    · refine csSup_le (⟨g₁, hg₁_mem⟩ |> Nonempty.image _ |> Nonempty.image _) ?_
      rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
      simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      rcases Int.units_eq_one_or (σ 0) with h | h <;> rw [h] <;>
        (dsimp [ℓ]; split_ifs <;> norm_num)
    · have hbdd_s : BddAbove ((fun h : Torus 1 × Unit → ℝ ↦
          ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ((σ i : ℤ) : ℝ) * h (z i)) ''
          lossClass ℓ (realDeepKoopmanClass N v 1)) := ⟨1, by
        rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
        simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
        rcases Int.units_eq_one_or (σ 0) with h | h <;> rw [h] <;>
          (dsimp [ℓ]; split_ifs <;> norm_num)⟩
      rcases Int.units_eq_one_or (σ 0) with h | h
      · refine le_csSup_of_le hbdd_s ⟨fun p ↦ ℓ (g₁ p.1) p.2, ⟨g₁, hg₁_mem, rfl⟩, rfl⟩ ?_
        simp [h, z, ℓ, hg₁_zero, hε]
      · refine le_csSup_of_le hbdd_s ⟨fun p ↦ ℓ (g₂ p.1) p.2, ⟨g₂, hg₂_mem, rfl⟩, rfl⟩ ?_
        have hnot : ¬ (0 : ℝ) < -ε := by linarith
        simp [h, z, ℓ, hg₂_zero, hnot]
  simp_rw [hvals]
  exact Finset.expect_const Finset.univ_nonempty _

end DiscrepancyCounterexamples

end Papers.arxiv_2410_02199
