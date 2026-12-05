module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08607.Perturbation
import PaperLib.Probability.Concentration.MatrixBernstein.Complex
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tangent-Space Restricted Isometry Property (Lemma VI.1)

This module proves **Lemma VI.1 (`\label{lemma: T-RIP}`, `iccFIHT.tex`, lines 686–692)** of
`arXiv:2410.08607v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using the complex Hermitian matrix Bernstein inequality
`Matrix.complex_hermitian_matrix_bernstein_norm`:

- `tangentRIPConst`: explicit constant $C_\gamma = 7(\max(\gamma, 0) + 5)$.
- `lemma_6_1_tangent_RIP`: under Assumptions IV.1 (`IsIIDMu0Codebook`) and IV.2
  (`HasMu1Incoherence`), if $n \ge C_\gamma \varepsilon^{-2} K^2 \mu_0 s \mu_1 r \log(sn)$ with
  $0 < \varepsilon \le 1$ and $sn \ge 2$, then both `HasMu0IncoherentColumns` and
  `HasTangentRIP` hold with probability at least $1 - (sn)^{-\gamma + 1}$.
- `lemma_6_1_tangent_RIP_prob`: projection of `lemma_6_1_tangent_RIP` to `HasTangentRIP`.
- `tangentRIPHalfConst` and `lemma_6_1_tangent_RIP_half_tail`: half-tail variant with failure
  probability at most $\frac{1}{2}(sn)^{-\gamma}$ for downstream union bounds.
-/

public section

namespace Papers.arxiv_2410_08607

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Product-Space Flattening Isomorphism -/

section ProductFlattening

private abbrev Idx (K n₁ s n₂ : ℕ) := Fin K × (Fin n₁ × Fin s) × Fin n₂

private def flatProd {K n₁ s n₂ : ℕ}
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) : Idx K n₁ s n₂ → ℂ :=
  fun x ↦ Y x.1 x.2.1 x.2.2

private def unflatProd {K n₁ s n₂ : ℕ} (z : Idx K n₁ s n₂ → ℂ) :
    Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  fun k jp j₂ ↦ z (k, jp, j₂)

private lemma unflatProd_flatProd {K n₁ s n₂ : ℕ}
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    unflatProd (flatProd Y) = Y := rfl

private lemma flatProd_unflatProd {K n₁ s n₂ : ℕ} (z : Idx K n₁ s n₂ → ℂ) :
    flatProd (unflatProd z) = z := rfl

private lemma flatProd_neg {K n₁ s n₂ : ℕ}
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    flatProd (fun k ↦ -Y k) = -flatProd Y := rfl

private lemma sum_norm_sq_flatProd {K n₁ s n₂ : ℕ}
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ∑ x : Idx K n₁ s n₂, ‖flatProd Y x‖ ^ 2 = prodFrobNormSq Y := by
  open scoped Matrix.Norms.Frobenius in
  rw [prodFrobNormSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  rfl

private lemma dotProduct_star_flatProd {K n₁ s n₂ : ℕ}
    (X Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    star (flatProd X) ⬝ᵥ flatProd Y = ∑ k : Fin K, frobInner (X k) (Y k) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobInner_eq_sum, Fintype.sum_prod_type]
  rfl

private lemma norm_toLp_flatProd {K n₁ s n₂ : ℕ}
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ‖WithLp.toLp 2 (flatProd Y)‖ = prodFrobNorm Y := by
  rw [EuclideanSpace.norm_eq, prodFrobNorm_def, ← sum_norm_sq_flatProd Y]

private lemma norm_toLp_eq_prodFrobNorm {K n₁ s n₂ : ℕ} (z : Idx K n₁ s n₂ → ℂ) :
    ‖WithLp.toLp 2 z‖ = prodFrobNorm (unflatProd z) := by
  simpa only [flatProd_unflatProd] using norm_toLp_flatProd (unflatProd z)

end ProductFlattening

/-! ### 2. Sample Vectors and Deterministic Incoherence Bound -/

section SampleVectorIncoherence

open Matrix
open scoped Matrix.Norms.Frobenius

private noncomputable def ripSampleVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    Idx K n₁ s n₂ → ℂ :=
  flatProd (fun k ↦ tangentProj (Z_nat k) (normHankelLift hn (measAtom (B k) j)))

private lemma frobenius_norm_sq_isometry_mul {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    {U : Matrix m (Fin r) ℂ} (hU : Uᴴ * U = 1) (A : Matrix (Fin r) n ℂ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← frobInner_self_re, ← frobInner_self_re]
  congr 1
  rw [frobInner_def, frobInner_def, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

private lemma frobenius_norm_sq_mul_conjTranspose_isometry {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m (Fin r) ℂ) {V : Matrix n (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    ‖A * Vᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← Matrix.frobenius_norm_conjTranspose (A * Vᴴ), conjTranspose_mul,
    conjTranspose_conjTranspose, frobenius_norm_sq_isometry_mul hV Aᴴ,
    Matrix.frobenius_norm_conjTranspose]

private lemma frobenius_norm_sq_svdTangentProj_le {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {U : Matrix m (Fin r) ℂ} {V : Matrix n (Fin r) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (M : Matrix m n ℂ) :
    ‖svdTangentProj U V M‖ ^ 2 ≤ ‖Uᴴ * M‖ ^ 2 + ‖M * V‖ ^ 2 := by
  classical
  let P : Matrix m m ℂ := U * Uᴴ
  have hP_idem : P * P = P := by
    calc P * P = U * (Uᴴ * U) * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hU, Matrix.mul_one]
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hsplit : svdTangentProj U V M = P * M + (1 - P) * (M * (V * Vᴴ)) := by
    rw [svdTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc P M (V * Vᴴ)]
    abel
  have hP0 : Pᴴ * (1 - P) = 0 := by
    rw [hP_herm.eq, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have horth : (frobInner (P * M) ((1 - P) * (M * (V * Vᴴ)))).re = 0 := by
    have hf : frobInner (P * M) ((1 - P) * (M * (V * Vᴴ))) = 0 := by
      rw [frobInner_def, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pᴴ (1 - P), hP0, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    rw [hf, Complex.zero_re]
  have hnorm1 : ‖P * M‖ ^ 2 = ‖Uᴴ * M‖ ^ 2 := by
    rw [show P * M = U * (Uᴴ * M) by simp only [P, Matrix.mul_assoc],
      frobenius_norm_sq_isometry_mul hU]
  have hnorm2 : ‖(1 - P) * (M * (V * Vᴴ))‖ ^ 2 ≤ ‖M * V‖ ^ 2 := by
    have h1 : ‖M * (V * Vᴴ)‖ ^ 2 =
        ‖P * (M * (V * Vᴴ))‖ ^ 2 + ‖(1 - P) * (M * (V * Vᴴ))‖ ^ 2 := by
      have hdecomp : M * (V * Vᴴ) = P * (M * (V * Vᴴ)) + (1 - P) * (M * (V * Vᴴ)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
      have ho : (frobInner (P * (M * (V * Vᴴ))) ((1 - P) * (M * (V * Vᴴ)))).re = 0 := by
        have hf : frobInner (P * (M * (V * Vᴴ))) ((1 - P) * (M * (V * Vᴴ))) = 0 := by
          rw [frobInner_def, conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pᴴ (1 - P), hP0, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
        rw [hf, Complex.zero_re]
      conv_lhs => rw [hdecomp]
      exact frobenius_norm_add_sq_of_re_frobInner_eq_zero ho
    have h2 : ‖(1 - P) * (M * (V * Vᴴ))‖ ^ 2 ≤ ‖M * (V * Vᴴ)‖ ^ 2 := by
      linarith [sq_nonneg ‖P * (M * (V * Vᴴ))‖]
    have h3 : ‖M * (V * Vᴴ)‖ ^ 2 = ‖M * V‖ ^ 2 := by
      rw [← Matrix.mul_assoc, frobenius_norm_sq_mul_conjTranspose_isometry (M * V) hV]
    exact h2.trans_eq h3
  rw [hsplit, frobenius_norm_add_sq_of_re_frobInner_eq_zero horth, hnorm1]
  linarith

private lemma normHankelLift_measAtom_apply {n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) (j₁ : Fin n₁) (p : Fin s) (j₂ : Fin n₂) :
    normHankelLift hn (measAtom B j) (j₁, p) j₂ =
      if j₁.1 + j₂.1 = j.1 then
        ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) * star (B j p)
      else 0 := by
  rw [normHankelLift_apply, measAtom_apply]
  by_cases hsum : j₁.1 + j₂.1 = j.1
  · have hfin : (⟨j₁.1 + j₂.1, by omega⟩ : Fin n) = j := Fin.ext hsum
    rw [hfin]
    simp [hsum]
  · have hfin : (⟨j₁.1 + j₂.1, by omega⟩ : Fin n) ≠ j := fun h ↦ hsum (congrArg Fin.val h)
    simp [hsum, Pi.single_eq_of_ne hfin]

private lemma frobenius_norm_sq_conjTranspose_mul_normHankelLift_measAtom_le
    {K n s n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (k : Fin K) (j : Fin n) :
    ‖(U k)ᴴ * normHankelLift hn (measAtom (B k) j)‖ ^ 2 ≤ μ₀ * s * μ₁ * r / n := by
  let M := normHankelLift hn (measAtom (B k) j)
  let w : ℝ := (hankelWeight n₁ n₂ j : ℝ)
  have hw_pos : 0 < w := Nat.cast_pos.mpr (hankelWeight_pos hn₁ hn₂ hn j)
  have hcol : ∀ j₂ : Fin n₂,
      ∑ q : Fin r, ‖((U k)ᴴ * M) q j₂‖ ^ 2 ≤
        if ∃ j₁ : Fin n₁, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j then
          w⁻¹ * (μ₀ * s * μ₁ * r / n)
        else 0 := by
    intro j₂
    split_ifs with hex
    · obtain ⟨j₁₀, hj₁₀⟩ := hex
      have hj₁₀_eq : j₁₀.1 + j₂.1 = j.1 := mem_hankelAntiDiag_iff.mp hj₁₀
      have hentry : ∀ q : Fin r, ((U k)ᴴ * M) q j₂ =
          ((Real.sqrt w)⁻¹ : ℂ) *
            ∑ p : Fin s, star (svdLeftBlock (U k) j₁₀ p q) * star (B k j p) := by
        intro q
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j₁₀]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Matrix.conjTranspose_apply, M, normHankelLift_measAtom_apply, hj₁₀_eq,
            ↓reduceIte, svdLeftBlock_apply, w]
          ring
        · intro j₁ _ hne
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hne_sum : j₁.1 + j₂.1 ≠ j.1 := by
            intro hsum
            apply hne
            exact Fin.ext (by omega)
          simp only [M, normHankelLift_measAtom_apply, hne_sum, ↓reduceIte, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ j₁₀) hmem
      have hsum_q : ∑ q : Fin r, ‖((U k)ᴴ * M) q j₂‖ ^ 2 ≤
          w⁻¹ * (‖svdLeftBlock (U k) j₁₀‖ ^ 2 * ∑ p : Fin s, ‖B k j p‖ ^ 2) := by
        calc ∑ q : Fin r, ‖((U k)ᴴ * M) q j₂‖ ^ 2
            = ∑ q : Fin r, w⁻¹ *
                ‖∑ p : Fin s, star (svdLeftBlock (U k) j₁₀ p q) * star (B k j p)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [hentry q, norm_mul, mul_pow, norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg w), inv_pow, Real.sq_sqrt hw_pos.le]
          _ ≤ ∑ q : Fin r, w⁻¹ *
                ((∑ p : Fin s, ‖svdLeftBlock (U k) j₁₀ p q‖ ^ 2) *
                  ∑ p : Fin s, ‖B k j p‖ ^ 2) := by
              refine Finset.sum_le_sum fun q _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw_pos.le)
              have h1 : ‖∑ p : Fin s, star (svdLeftBlock (U k) j₁₀ p q) * star (B k j p)‖ ≤
                  ∑ p : Fin s, ‖svdLeftBlock (U k) j₁₀ p q‖ * ‖B k j p‖ := by
                refine (norm_sum_le _ _).trans ?_
                refine Finset.sum_le_sum fun p _ ↦ by rw [norm_mul, norm_star, norm_star]
              have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun p : Fin s ↦ ‖svdLeftBlock (U k) j₁₀ p q‖) (fun p : Fin s ↦ ‖B k j p‖)
              exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
          _ = w⁻¹ * (‖svdLeftBlock (U k) j₁₀‖ ^ 2 * ∑ p : Fin s, ‖B k j p‖ ^ 2) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, frobenius_norm_sq_eq_sum, Finset.sum_comm]
      refine hsum_q.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw_pos.le)
      calc ‖svdLeftBlock (U k) j₁₀‖ ^ 2 * ∑ p : Fin s, ‖B k j p‖ ^ 2
          ≤ (μ₁ * r / n) * (μ₀ * s) :=
            mul_le_mul (hAssump1.left_block_le k j₁₀) (hB.sum_norm_sq_le k j)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity [hAssump1.mu1_pos])
        _ = μ₀ * s * μ₁ * r / n := by ring
    · refine le_of_eq (Finset.sum_eq_zero fun q _ ↦ ?_)
      have hzero : ((U k)ᴴ * M) q j₂ = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
        have hne_sum : j₁.1 + j₂.1 ≠ j.1 := by
          intro hsum
          exact hex ⟨j₁, mem_hankelAntiDiag_iff.mpr hsum⟩
        simp only [M, normHankelLift_measAtom_apply, hne_sum, ↓reduceIte, mul_zero]
      simp [hzero]
  have hcard : (Finset.univ.filter
      (fun j₂ : Fin n₂ ↦ ∃ j₁ : Fin n₁, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j)).card =
      hankelWeight n₁ n₂ j := by
    rw [hankelWeight_def]
    have himg : (hankelAntiDiag n₁ n₂ j).image Prod.snd =
        Finset.univ.filter
          (fun j₂ : Fin n₂ ↦ ∃ j₁ : Fin n₁, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j) := by
      ext j₂
      simp
    rw [← himg]
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have ha' : a.1.1 + a.2.1 = j.1 := mem_hankelAntiDiag_iff.mp ha
    have hb' : b.1.1 + b.2.1 = j.1 := mem_hankelAntiDiag_iff.mp hb
    have h2 : a.2 = b.2 := hab
    have h1 : a.1 = b.1 := Fin.ext (by rw [h2] at ha'; omega)
    exact Prod.ext h1 h2
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  calc ∑ j₂ : Fin n₂, ∑ q : Fin r, ‖((U k)ᴴ * M) q j₂‖ ^ 2
      ≤ ∑ j₂ : Fin n₂,
          if ∃ j₁ : Fin n₁, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j then
            w⁻¹ * (μ₀ * s * μ₁ * r / n)
          else 0 := Finset.sum_le_sum fun j₂ _ ↦ hcol j₂
    _ = ((Finset.univ.filter
          (fun j₂ : Fin n₂ ↦ ∃ j₁ : Fin n₁, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j)).card : ℝ) *
          (w⁻¹ * (μ₀ * s * μ₁ * r / n)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    _ = w * (w⁻¹ * (μ₀ * s * μ₁ * r / n)) := by rw [hcard]
    _ = μ₀ * s * μ₁ * r / n := by rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]

private lemma frobenius_norm_sq_normHankelLift_measAtom_mul_le
    {K n s n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (k : Fin K) (j : Fin n) :
    ‖normHankelLift hn (measAtom (B k) j) * V k‖ ^ 2 ≤ μ₀ * s * μ₁ * r / n := by
  let M := normHankelLift hn (measAtom (B k) j)
  let w : ℝ := (hankelWeight n₁ n₂ j : ℝ)
  have hw_pos : 0 < w := Nat.cast_pos.mpr (hankelWeight_pos hn₁ hn₂ hn j)
  have hrow : ∀ j₁ : Fin n₁,
      ∑ p : Fin s, ∑ q : Fin r, ‖(M * V k) (j₁, p) q‖ ^ 2 ≤
        if ∃ j₂ : Fin n₂, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j then
          w⁻¹ * (μ₀ * s * μ₁ * r / n)
        else 0 := by
    intro j₁
    split_ifs with hex
    · obtain ⟨j₂₀, hj₂₀⟩ := hex
      have hj₂₀_eq : j₁.1 + j₂₀.1 = j.1 := mem_hankelAntiDiag_iff.mp hj₂₀
      have hentry : ∀ (p : Fin s) (q : Fin r), (M * V k) (j₁, p) q =
          ((Real.sqrt w)⁻¹ : ℂ) * star (B k j p) * V k j₂₀ q := by
        intro p q
        rw [Matrix.mul_apply, Finset.sum_eq_single j₂₀]
        · simp only [M, normHankelLift_measAtom_apply, hj₂₀_eq, ↓reduceIte, w]
        · intro j₂ _ hne
          have hne_sum : j₁.1 + j₂.1 ≠ j.1 := by
            intro hsum
            apply hne
            exact Fin.ext (by omega)
          simp only [M, normHankelLift_measAtom_apply, hne_sum, ↓reduceIte, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ j₂₀) hmem
      have hsum_pq : ∑ p : Fin s, ∑ q : Fin r, ‖(M * V k) (j₁, p) q‖ ^ 2 =
          w⁻¹ * ((∑ p : Fin s, ‖B k j p‖ ^ 2) * vecL2NormSq (fun q : Fin r ↦ V k j₂₀ q)) := by
        rw [vecL2NormSq_def]
        calc ∑ p : Fin s, ∑ q : Fin r, ‖(M * V k) (j₁, p) q‖ ^ 2
            = ∑ p : Fin s, ∑ q : Fin r, w⁻¹ * (‖B k j p‖ ^ 2 * ‖V k j₂₀ q‖ ^ 2) := by
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              rw [hentry p q, norm_mul, norm_mul, norm_star, mul_pow, mul_pow, norm_inv,
                Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg w), inv_pow,
                Real.sq_sqrt hw_pos.le, mul_assoc]
          _ = w⁻¹ * ((∑ p : Fin s, ‖B k j p‖ ^ 2) * ∑ q : Fin r, ‖V k j₂₀ q‖ ^ 2) := by
              rw [Finset.sum_mul]
              simp only [Finset.mul_sum]
      rw [hsum_pq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hw_pos.le)
      calc (∑ p : Fin s, ‖B k j p‖ ^ 2) * vecL2NormSq (fun q : Fin r ↦ V k j₂₀ q)
          ≤ (μ₀ * s) * (μ₁ * r / n) :=
            mul_le_mul (hB.sum_norm_sq_le k j) (hAssump1.right_row_le k j₂₀)
              (vecL2NormSq_nonneg _) (by positivity [hB.mu0_nonneg])
        _ = μ₀ * s * μ₁ * r / n := by ring
    · refine le_of_eq (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_)
      have hzero : (M * V k) (j₁, p) q = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
        have hne_sum : j₁.1 + j₂.1 ≠ j.1 := by
          intro hsum
          exact hex ⟨j₂, mem_hankelAntiDiag_iff.mpr hsum⟩
        simp only [M, normHankelLift_measAtom_apply, hne_sum, ↓reduceIte, zero_mul]
      simp [hzero]
  have hcard : (Finset.univ.filter
      (fun j₁ : Fin n₁ ↦ ∃ j₂ : Fin n₂, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j)).card =
      hankelWeight n₁ n₂ j := by
    rw [hankelWeight_def]
    have himg : (hankelAntiDiag n₁ n₂ j).image Prod.fst =
        Finset.univ.filter
          (fun j₁ : Fin n₁ ↦ ∃ j₂ : Fin n₂, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j) := by
      ext j₁
      simp
    rw [← himg]
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have ha' : a.1.1 + a.2.1 = j.1 := mem_hankelAntiDiag_iff.mp ha
    have hb' : b.1.1 + b.2.1 = j.1 := mem_hankelAntiDiag_iff.mp hb
    have h1 : a.1 = b.1 := hab
    have h2 : a.2 = b.2 := Fin.ext (by rw [h1] at ha'; omega)
    exact Prod.ext h1 h2
  rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  calc ∑ j₁ : Fin n₁, ∑ p : Fin s, ∑ q : Fin r, ‖(M * V k) (j₁, p) q‖ ^ 2
      ≤ ∑ j₁ : Fin n₁,
          if ∃ j₂ : Fin n₂, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j then
            w⁻¹ * (μ₀ * s * μ₁ * r / n)
          else 0 := Finset.sum_le_sum fun j₁ _ ↦ hrow j₁
    _ = ((Finset.univ.filter
          (fun j₁ : Fin n₁ ↦ ∃ j₂ : Fin n₂, (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j)).card : ℝ) *
          (w⁻¹ * (μ₀ * s * μ₁ * r / n)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    _ = w * (w⁻¹ * (μ₀ * s * μ₁ * r / n)) := by rw [hcard]
    _ = μ₀ * s * μ₁ * r / n := by rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]

private lemma sum_norm_sq_ripSampleVec_le {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁) (j : Fin n) :
    ∑ x : Idx K n₁ s n₂, ‖ripSampleVec hn B Z_nat j x‖ ^ 2 ≤
      2 * (K : ℝ) * μ₀ * s * μ₁ * r / n := by
  rw [ripSampleVec, sum_norm_sq_flatProd, prodFrobNormSq_def]
  calc ∑ k : Fin K, ‖tangentProj (Z_nat k) (normHankelLift hn (measAtom (B k) j))‖ ^ 2
      ≤ ∑ _k : Fin K, (2 * (μ₀ * s * μ₁ * r / n)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hSVD := hAssump1.isSVD k
        rw [← IsPosCompactSVD.svdTangentProj_eq_tangentProj hSVD]
        have h1 := frobenius_norm_sq_svdTangentProj_le hSVD.1 hSVD.2.1
          (normHankelLift hn (measAtom (B k) j))
        have h2 := frobenius_norm_sq_conjTranspose_mul_normHankelLift_measAtom_le
          hn₁ hn₂ hn hB hAssump1 k j
        have h3 := frobenius_norm_sq_normHankelLift_measAtom_mul_le
          hn₁ hn₂ hn hB hAssump1 k j
        linarith
    _ = 2 * (K : ℝ) * μ₀ * s * μ₁ * r / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end SampleVectorIncoherence

/-! ### 3. Rank-One Sample Matrices, Expectation, Variance Proxy, and Matrix Bernstein -/

section MatrixBernsteinBridge

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private noncomputable def ripSampleMat {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
  Matrix.vecMulVec (ripSampleVec hn B Z_nat j) (star (ripSampleVec hn B Z_nat j))

private noncomputable def ripBasisAtom {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) (j : Fin n) (p : Fin s) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  tangentProj (Z_nat k)
    (normHankelLift hn (Matrix.of fun (q : Fin s) (l : Fin n) ↦ if q = p ∧ l = j then 1 else 0))

private noncomputable def ripBasisVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (k : Fin K) (j : Fin n) (p : Fin s) : Idx K n₁ s n₂ → ℂ :=
  fun x ↦ if x.1 = k then ripBasisAtom hn Z_nat k j p x.2.1 x.2.2 else 0

private noncomputable def ripExpectedMat {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
  ∑ k : Fin K, ∑ p : Fin s,
    Matrix.vecMulVec (ripBasisVec hn Z_nat k j p) (star (ripBasisVec hn Z_nat k j p))

private lemma vecMulVec_star_isHermitian {d : Type*} (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  ext x y
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_star_posSemidef {d : Type*} [Finite d] (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  have := Fintype.ofFinite d
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecMulVec_star_isHermitian v, fun z ↦ ?_⟩
  have hq : star z ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ z) =
      star (dotProduct (star v) z) * dotProduct (star v) z := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hq, Complex.star_def, Complex.conj_mul']
  exact_mod_cast sq_nonneg ‖dotProduct (star v) z‖

private lemma posSemidef_finset_sum {d ι : Type*} (t : Finset ι) (f : ι → Matrix d d ℂ)
    (hf : ∀ i ∈ t, (f i).PosSemidef) :
    (∑ i ∈ t, f i).PosSemidef := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a t' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma vecMulVec_star_sq {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)) ^ 2 =
      ((∑ x : d, ‖v x‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
  ext x y
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz : ((‖v z‖ ^ 2 : ℝ) : ℂ) = star (v z) * v z := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [← Complex.ofReal_pow, hz]
  ring

private lemma l2_opNorm_vecMulVec_star_le {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    ‖Matrix.vecMulVec v (star v)‖ ≤ ∑ x : d, ‖v x‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun z ↦ ?_
  have hmul : Matrix.toEuclideanLin (Matrix.vecMulVec v (star v)) z =
      (dotProduct (star v) z.ofLp) • WithLp.toLp 2 v := by
    ext x
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  change ‖Matrix.toEuclideanLin (Matrix.vecMulVec v (star v)) z‖ ≤ _
  rw [hmul, norm_smul]
  have hcs : ‖dotProduct (star v) z.ofLp‖ ≤ ‖WithLp.toLp 2 v‖ * ‖z‖ := by
    have h1 : ‖dotProduct (star v) z.ofLp‖ ≤ ∑ x : d, ‖v x‖ * ‖z.ofLp x‖ := by
      rw [dotProduct]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun x _ ↦ by rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : d ↦ ‖v x‖)
      (fun x : d ↦ ‖z.ofLp x‖)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc ‖dotProduct (star v) z.ofLp‖ * ‖WithLp.toLp 2 v‖
      ≤ (‖WithLp.toLp 2 v‖ * ‖z‖) * ‖WithLp.toLp 2 v‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = ‖WithLp.toLp 2 v‖ ^ 2 * ‖z‖ := by ring
    _ = (∑ x : d, ‖v x‖ ^ 2) * ‖z‖ := by rw [EuclideanSpace.norm_sq_eq]

private lemma measAtom_eq_sum_single {n s : ℕ} (B : Matrix (Fin n) (Fin s) ℂ) (j : Fin n) :
    measAtom B j = ∑ p : Fin s, codebookVec B j p •
      Matrix.of (fun (q : Fin s) (l : Fin n) ↦ if q = p ∧ l = j then (1 : ℂ) else 0) := by
  ext q l
  rw [Matrix.sum_apply, Finset.sum_eq_single q]
  · by_cases hlj : l = j
    · subst hlj; simp [measAtom_apply, codebookVec_apply]
    · simp [measAtom_apply, hlj]
  · intro p _ hpq
    simp [Ne.symm hpq]
  · intro hmem
    exact absurd (Finset.mem_univ q) hmem

private lemma normHankelLift_sum {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    {ι : Type*} (t : Finset ι) (f : ι → Matrix (Fin s) (Fin n) ℂ) :
    normHankelLift hn (∑ i ∈ t, f i) = ∑ i ∈ t, normHankelLift hn (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t' ha ih => rw [Finset.sum_insert ha, normHankelLift_add, ih, Finset.sum_insert ha]

private lemma tangentProj_sum {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℂ) {ι : Type*} (t : Finset ι) (f : ι → Matrix m n ℂ) :
    tangentProj Z (∑ i ∈ t, f i) = ∑ i ∈ t, tangentProj Z (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [tangentProj_zero]
  | insert a t' ha ih => rw [Finset.sum_insert ha, tangentProj_add, ih, Finset.sum_insert ha]

private lemma ripSampleVec_eq_sum {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n)
    (x : Idx K n₁ s n₂) :
    ripSampleVec hn B Z_nat j x =
      ∑ p : Fin s, codebookVec (B x.1) j p * ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2 := by
  rw [ripSampleVec, flatProd, measAtom_eq_sum_single, normHankelLift_sum, tangentProj_sum]
  simp only [Matrix.sum_apply, normHankelLift_smul, tangentProj_smul, Matrix.smul_apply,
    smul_eq_mul, ripBasisAtom]

private lemma ripExpectedMat_isHermitian {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    (ripExpectedMat hn Z_nat j).IsHermitian := by
  rw [ripExpectedMat, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ (vecMulVec_star_isHermitian _).eq

private lemma ripExpectedMat_posSemidef {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    (ripExpectedMat hn Z_nat j).PosSemidef := by
  rw [ripExpectedMat]
  refine posSemidef_finset_sum Finset.univ _ fun k _ ↦ ?_
  exact posSemidef_finset_sum Finset.univ _ fun p _ ↦ vecMulVec_star_posSemidef _

private lemma dotProduct_star_ripSampleVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    star (ripSampleVec hn B Z_nat j) ⬝ᵥ flatProd Y =
      jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentProj (Z_nat l) (Y l))) j := by
  rw [ripSampleVec, dotProduct_star_flatProd, jointMeasOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frobInner_tangentProj_selfAdj, frobInner_normHankelLift_left hn, measOp_def]

private lemma sum_ripSampleMat_mulVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    (∑ j : Fin n, ripSampleMat hn B Z_nat j) *ᵥ flatProd Y =
      flatProd (fun k ↦ tangentProj (Z_nat k) (normHankelLift hn
        (jointMeasAdjoint B
          (jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentProj (Z_nat l) (Y l)))) k))) := by
  ext x
  have h1 : ((∑ j : Fin n, ripSampleMat hn B Z_nat j) *ᵥ flatProd Y) x =
      ∑ j : Fin n, (ripSampleMat hn B Z_nat j *ᵥ flatProd Y) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1]
  have h2 : ∀ j : Fin n, (ripSampleMat hn B Z_nat j *ᵥ flatProd Y) x =
      jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentProj (Z_nat l) (Y l))) j *
        ripSampleVec hn B Z_nat j x := by
    intro j
    rw [← dotProduct_star_ripSampleVec hn B Z_nat j Y]
    simp only [ripSampleMat, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [h2, ripSampleVec, flatProd]
  rw [jointMeasAdjoint_apply, measAdjoint_def, normHankelLift_sum, tangentProj_sum]
  simp only [Matrix.sum_apply, normHankelLift_smul, tangentProj_smul, Matrix.smul_apply,
    smul_eq_mul]

private lemma sum_ripExpectedMat_mulVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    (∑ j : Fin n, ripExpectedMat hn Z_nat j) *ᵥ flatProd Y =
      flatProd (fun k ↦ tangentProj (Z_nat k)
        (normHankelLift hn (normHankelAdjoint n (tangentProj (Z_nat k) (Y k))))) := by
  ext x
  rcases x with ⟨k, jp, j₂⟩
  have hterm : ∀ (j : Fin n) (p : Fin s),
      star (ripBasisVec hn Z_nat k j p) ⬝ᵥ flatProd Y =
        normHankelAdjoint n (tangentProj (Z_nat k) (Y k)) p j := by
    intro j p
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · have hinner : ∑ y : (Fin n₁ × Fin s) × Fin n₂,
          star (ripBasisVec hn Z_nat k j p) (k, y) * flatProd Y (k, y) =
          frobInner (ripBasisAtom hn Z_nat k j p) (Y k) := by
        rw [frobInner_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun jp' _ ↦ Finset.sum_congr rfl fun j₂' _ ↦ ?_
        simp [ripBasisVec, flatProd]
      rw [hinner, ripBasisAtom, frobInner_tangentProj_selfAdj, frobInner_normHankelLift_left hn,
        frobInner_eq_sum, Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      · intro q _ hqp
        refine Finset.sum_eq_zero fun l _ ↦ by simp [hqp]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    · intro l _ hlk
      refine Finset.sum_eq_zero fun y _ ↦ by simp [ripBasisVec, hlk]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have h1 : ((∑ j : Fin n, ripExpectedMat hn Z_nat j) *ᵥ flatProd Y) (k, jp, j₂) =
      ∑ j : Fin n, ∑ p : Fin s,
        normHankelAdjoint n (tangentProj (Z_nat k) (Y k)) p j *
          ripBasisAtom hn Z_nat k j p jp j₂ := by
    simp only [Matrix.mulVec, dotProduct, ripExpectedMat, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hterm j p, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, ripBasisVec, ↓reduceIte]
      ring
    · intro l _ hlk
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      simp [Matrix.vecMulVec_apply, ripBasisVec, Ne.symm hlk]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [h1]
  let X := normHankelAdjoint n (tangentProj (Z_nat k) (Y k))
  have hX : X = ∑ j : Fin n, ∑ p : Fin s, X p j •
      Matrix.of (fun (q : Fin s) (l : Fin n) ↦ if q = p ∧ l = j then (1 : ℂ) else 0) := by
    ext q l
    rw [Matrix.sum_apply, Finset.sum_eq_single l]
    · rw [Matrix.sum_apply, Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Ne.symm hpq]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    · intro j _ hjl
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ by simp [Ne.symm hjl]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  have hrhs : flatProd (fun l ↦ tangentProj (Z_nat l)
      (normHankelLift hn (normHankelAdjoint n (tangentProj (Z_nat l) (Y l))))) (k, jp, j₂) =
      tangentProj (Z_nat k) (normHankelLift hn X) jp j₂ := rfl
  rw [hrhs, hX]
  simp only [normHankelLift_sum, tangentProj_sum, Matrix.sum_apply, normHankelLift_smul,
    tangentProj_smul, Matrix.smul_apply, smul_eq_mul, ripBasisAtom, X]

private lemma sum_ripExpectedMat_le_one {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    ∑ j : Fin n, ripExpectedMat hn Z_nat j ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsum_herm : (∑ j : Fin n, ripExpectedMat hn Z_nat j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (ripExpectedMat_isHermitian hn Z_nat j).eq
  refine ⟨Matrix.isHermitian_one.sub hsum_herm, fun z ↦ ?_⟩
  let Y := unflatProd z
  have hz : z = flatProd Y := rfl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hq1 : star z ⬝ᵥ z = ((prodFrobNorm Y ^ 2 : ℝ) : ℂ) := by
    rw [hz, dotProduct_star_flatProd, prodFrobNorm_sq, prodFrobNormSq_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ frobInner_self_eq_frobenius_norm_sq (Y k)
  have hq2 : star z ⬝ᵥ ((∑ j : Fin n, ripExpectedMat hn Z_nat j) *ᵥ z) =
      ((prodFrobNorm (fun k ↦ normHankelAdjoint n (tangentProj (Z_nat k) (Y k))) ^ 2 : ℝ) : ℂ) := by
    rw [hz, sum_ripExpectedMat_mulVec hn Z_nat Y, dotProduct_star_flatProd, prodFrobNorm_sq,
      prodFrobNormSq_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← frobInner_tangentProj_selfAdj, ← frobInner_normHankelAdjoint_left hn,
      frobInner_self_eq_frobenius_norm_sq]
  rw [hq1, hq2, ← Complex.ofReal_sub]
  have hle : prodFrobNorm (fun k ↦ normHankelAdjoint n (tangentProj (Z_nat k) (Y k))) ^ 2 ≤
      prodFrobNorm Y ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [prodFrobNorm_sq, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : ‖normHankelAdjoint n (tangentProj (Z_nat k) (Y k))‖ ≤ ‖Y k‖ :=
      (frobenius_norm_normHankelAdjoint_le hn₁ hn₂ hn _).trans
        (frobenius_norm_tangentProj_le (Z_nat k) (Y k))
    exact pow_le_pow_left₀ (norm_nonneg _) hk 2
  exact_mod_cast sub_nonneg.mpr hle

private lemma sum_ripSampleMat_sub_expected_mulVec {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    (∑ j : Fin n, (ripSampleMat hn B Z_nat j - ripExpectedMat hn Z_nat j)) *ᵥ flatProd Y =
      -flatProd (riemannianMeasOp hn B Z_nat Y) := by
  rw [Finset.sum_sub_distrib, Matrix.sub_mulVec, sum_ripSampleMat_mulVec, sum_ripExpectedMat_mulVec]
  ext x
  rcases x with ⟨k, jp, j₂⟩
  simp only [Pi.sub_apply, Pi.neg_apply, flatProd, riemannianMeasOp_def, normHankelLift_sub,
    tangentProj_sub, Matrix.sub_apply]
  ring

private lemma hasTangentRIP_of_l2_opNorm_le {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hnorm : ‖∑ j : Fin n, (ripSampleMat hn B Z_nat j - ripExpectedMat hn Z_nat j)‖ ≤ ε) :
    HasTangentRIP hn B Z_nat ε := by
  refine ⟨hε, fun Y ↦ ?_⟩
  let S := ∑ j : Fin n, (ripSampleMat hn B Z_nat j - ripExpectedMat hn Z_nat j)
  let y : EuclideanSpace ℂ (Idx K n₁ s n₂) := WithLp.toLp 2 (flatProd Y)
  have hact : Matrix.toEuclideanLin S y =
      -WithLp.toLp 2 (flatProd (riemannianMeasOp hn B Z_nat Y)) := by
    ext x
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmul := congrFun (sum_ripSampleMat_sub_expected_mulVec hn B Z_nat Y) x
    simpa only [S, y, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply] using hmul
  have hle := ContinuousLinearMap.le_opNorm
    (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Idx K n₁ s n₂) (n := Idx K n₁ s n₂)).trans
      LinearMap.toContinuousLinearMap) S) y
  rw [← Matrix.l2_opNorm_def] at hle
  change ‖Matrix.toEuclideanLin S y‖ ≤ ‖S‖ * ‖y‖ at hle
  rw [hact, norm_neg, norm_toLp_flatProd, norm_toLp_flatProd] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hnorm (prodFrobNorm_nonneg Y))

private noncomputable def ripSampleMatOfSlice {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n)
    (u : Fin K → Fin s → ℂ) : Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
  let v : Idx K n₁ s n₂ → ℂ :=
    fun x ↦ ∑ p : Fin s, u x.1 p * ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2
  Matrix.vecMulVec v (star v)

private lemma ripSampleMat_eq_ofSlice {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    ripSampleMat hn B Z_nat j =
      ripSampleMatOfSlice hn Z_nat j (fun k ↦ codebookVec (B k) j) := by
  ext x y
  simp only [ripSampleMat, ripSampleMatOfSlice, Matrix.vecMulVec_apply, Pi.star_apply,
    ripSampleVec_eq_sum]

private lemma continuous_sum_finset {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (t : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun u ↦ ∑ i ∈ t, f i u) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t' ha ih =>
    have hfun : (fun u ↦ ∑ i ∈ insert a t', f i u) = fun u ↦ f a u + ∑ i ∈ t', f i u := by
      funext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (t : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t' ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a t', f i ω) = fun ω ↦ f a ω + ∑ i ∈ t', f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ t, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ t, f i ω) ∂μ = ∑ i ∈ t, ∫ ω, f i ω ∂μ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t' ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a t', f i ω) = fun ω ↦ f a ω + ∑ i ∈ t', f i ω := by
      funext ω; exact Finset.sum_insert ha
    have hint_t' : Integrable (fun ω ↦ ∑ i ∈ t', f i ω) μ :=
      integrable_sum_finset t' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t')) hint_t',
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma continuous_ripSampleMatOfSlice {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    Continuous (ripSampleMatOfSlice hn Z_nat j) := by
  let E : Idx K n₁ s n₂ → Idx K n₁ s n₂ →
      Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
    fun x y ↦ Matrix.of fun a b ↦ if a = x ∧ b = y then (1 : ℂ) else 0
  let v : (Fin K → Fin s → ℂ) → Idx K n₁ s n₂ → ℂ :=
    fun u x ↦ ∑ p : Fin s, u x.1 p * ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2
  have hv : ∀ z : Idx K n₁ s n₂, Continuous (fun u : Fin K → Fin s → ℂ ↦ v u z) := fun z ↦
    continuous_sum_finset Finset.univ
      (fun p (u : Fin K → Fin s → ℂ) ↦ u z.1 p * ripBasisAtom hn Z_nat z.1 j p z.2.1 z.2.2)
      fun p _ ↦
        Continuous.mul (f := fun u : Fin K → Fin s → ℂ ↦ u z.1 p)
          ((continuous_apply p).comp (continuous_apply z.1)) continuous_const
  have hdecomp : ripSampleMatOfSlice hn Z_nat j =
      fun u ↦ ∑ x : Idx K n₁ s n₂, ∑ y : Idx K n₁ s n₂, (v u x * star (v u y)) • E x y := by
    funext u
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp [ripSampleMatOfSlice, E, v, Matrix.vecMulVec_apply]
      · intro y _ hyb; simp [E, Ne.symm hyb]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    · intro x _ hxa
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun y _ ↦ by simp [E, Ne.symm hxa]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [hdecomp]
  refine continuous_sum_finset Finset.univ _ fun x _ ↦
    continuous_sum_finset Finset.univ _ fun y _ ↦ ?_
  exact ((hv x).mul (continuous_star.comp (hv y))).smul continuous_const

private noncomputable def entryCLM {d : Type*} [Fintype d] (x y : d) :
    Matrix d d ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A x y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integral_matrix_apply {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Matrix d d ℂ}
    (hF : Integrable F μ) (x y : d) :
    (∫ ω, F ω ∂μ) x y = ∫ ω, F ω x y ∂μ := by
  exact (ContinuousLinearMap.integral_comp_comm (entryCLM x y) hF).symm

private noncomputable def quadFormCLM {d : Type*} [Fintype d] (z : d → ℂ) :
    Matrix d d ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star z ⬝ᵥ (A *ᵥ z)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by
        change star z ⬝ᵥ ((c • A) *ᵥ z) = c • (star z ⬝ᵥ (A *ᵥ z))
        rw [Matrix.smul_mulVec, dotProduct_smul] }

private lemma posSemidef_integral_of_ae {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Matrix d d ℂ}
    (hF : Integrable F μ) (hpos : ∀ᵐ ω ∂μ, (F ω).PosSemidef) :
    (∫ ω, F ω ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, integral_matrix_apply hF, integral_matrix_apply hF,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with ω hω
    have hh := congrFun (congrFun hω.isHermitian.eq x) y
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using hh
  · have hq : star z ⬝ᵥ ((∫ ω, F ω ∂μ) *ᵥ z) = ∫ ω, star z ⬝ᵥ (F ω *ᵥ z) ∂μ :=
      (ContinuousLinearMap.integral_comp_comm (quadFormCLM z) hF).symm
    have hq_int : Integrable (fun ω ↦ star z ⬝ᵥ (F ω *ᵥ z)) μ :=
      (quadFormCLM z).integrable_comp hF
    rw [hq, Complex.le_def]
    have hre : (∫ ω, star z ⬝ᵥ (F ω *ᵥ z) ∂μ).re = ∫ ω, (star z ⬝ᵥ (F ω *ᵥ z)).re ∂μ :=
      (ContinuousLinearMap.integral_comp_comm Complex.reCLM hq_int).symm
    have him : (∫ ω, star z ⬝ᵥ (F ω *ᵥ z) ∂μ).im = ∫ ω, (star z ⬝ᵥ (F ω *ᵥ z)).im ∂μ :=
      (ContinuousLinearMap.integral_comp_comm Complex.imCLM hq_int).symm
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, hre]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos] with ω hω
      exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 z)).1
    · rw [Complex.zero_im, him]
      have hzero : (fun ω ↦ (star z ⬝ᵥ (F ω *ᵥ z)).im) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hpos] with ω hω
        exact ((Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 z)).2).symm
      rw [integral_congr_ae hzero, integral_zero]

private lemma integral_ripSampleMat_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    {F : Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook μ B F μ₀)
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} (j : Fin n)
    (hA_int : Integrable (fun ω ↦ ripSampleMat hn (B ω) Z_nat j) μ) :
    ∫ ω, ripSampleMat hn (B ω) Z_nat j ∂μ = ripExpectedMat hn Z_nat j := by
  have : IsProbabilityMeasure μ := hCode.isProb
  ext x y
  rw [integral_matrix_apply hA_int x y]
  have hprod_int : ∀ (k l : Fin K) (p q : Fin s),
      Integrable (fun ω ↦ codebookVec (B ω k) j p * star (codebookVec (B ω l) j q)) μ := by
    intro k l p q
    have hm : Measurable (fun ω ↦ codebookVec (B ω k) j p * star (codebookVec (B ω l) j q)) :=
      ((measurable_pi_apply p).comp (hCode.measurable k j)).mul
        (continuous_star.measurable.comp ((measurable_pi_apply q).comp (hCode.measurable l j)))
    refine Integrable.of_bound hm.aestronglyMeasurable μ₀ ?_
    filter_upwards [hCode.ae_entry_le k j, hCode.ae_entry_le l j] with ω hk hl
    rw [norm_mul, norm_star, ← Real.mul_self_sqrt hCode.dist.mu0_nonneg]
    exact mul_le_mul (hk p) (hl q) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hexpand : (fun ω ↦ ripSampleMat hn (B ω) Z_nat j x y) =
      fun ω ↦ ∑ p : Fin s, ∑ q : Fin s,
        (ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2 *
          star (ripBasisAtom hn Z_nat y.1 j q y.2.1 y.2.2)) *
        (codebookVec (B ω x.1) j p * star (codebookVec (B ω y.1) j q)) := by
    funext ω
    simp only [ripSampleMat, Matrix.vecMulVec_apply, Pi.star_apply, ripSampleVec_eq_sum,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hexpand, integral_sum_finset Finset.univ _ fun p _ ↦
    integrable_sum_finset Finset.univ _ fun q _ ↦ (hprod_int x.1 y.1 p q).const_mul _]
  have hstep : ∑ p : Fin s, ∫ ω, ∑ q : Fin s,
        (ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2 *
          star (ripBasisAtom hn Z_nat y.1 j q y.2.1 y.2.2)) *
        (codebookVec (B ω x.1) j p * star (codebookVec (B ω y.1) j q)) ∂μ =
      ∑ p : Fin s, ∑ q : Fin s,
        (ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2 *
          star (ripBasisAtom hn Z_nat y.1 j q y.2.1 y.2.2)) *
        (if x.1 = y.1 ∧ p = q then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_sum_finset Finset.univ _ fun q _ ↦ (hprod_int x.1 y.1 p q).const_mul _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, hCode.integral_codebookVec_mul_star x.1 y.1 j p q]
  rw [hstep]
  simp only [ripExpectedMat, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, ripBasisVec]
  by_cases hxy : x.1 = y.1
  · rw [Finset.sum_eq_single x.1]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · simp [hxy]
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    · intro k _ hkx
      refine Finset.sum_eq_zero fun p _ ↦ by simp [Ne.symm hkx]
    · intro hmem; exact absurd (Finset.mem_univ x.1) hmem
  · have hlhs : ∑ p : Fin s, ∑ q : Fin s,
        (ripBasisAtom hn Z_nat x.1 j p x.2.1 x.2.2 *
          star (ripBasisAtom hn Z_nat y.1 j q y.2.1 y.2.2)) *
        (if x.1 = y.1 ∧ p = q then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hxy]
    have hrhs : ∑ k : Fin K, ∑ p : Fin s,
        (if x.1 = k then ripBasisAtom hn Z_nat k j p x.2.1 x.2.2 else 0) *
          star (if y.1 = k then ripBasisAtom hn Z_nat k j p y.2.1 y.2.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hxk : x.1 = k
      · have hyk : y.1 ≠ k := fun h ↦ hxy (hxk.trans h.symm)
        simp [hyk]
      · simp [hxk]
    rw [hlhs, hrhs]

private lemma l2_opNorm_real_smul_one_le {d : Type*} [Fintype d] [DecidableEq d]
    {L : ℝ} (hL : 0 ≤ L) :
    ‖((L : ℂ) • (1 : Matrix d d ℂ))‖ ≤ L := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hL]
  calc L * ‖(1 : Matrix d d ℂ)‖ ≤ L * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hL
    _ = L := mul_one L

private lemma real_cast_smul_matrix {d : Type*} (c : ℝ) (M : Matrix d d ℂ) :
    (c : ℂ) • M = c • M := by
  ext x y
  simp [Complex.real_smul]

private lemma bernstein_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {F : Measure (Fin s → ℂ)} {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook μ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    {ε : ℝ} (hε_pos : 0 < ε) :
    let L : ℝ := 2 * (K : ℝ) * μ₀ * s * μ₁ * r / n
    μ.real {ω : Ω | ε ≤ ‖∑ j : Fin n,
        (ripSampleMat hn (B ω) Z_nat j - ripExpectedMat hn Z_nat j)‖} ≤
      4 * (Fintype.card (Idx K n₁ s n₂) : ℝ) *
        Real.exp (-(ε ^ 2 / 2) / (L + 2 * L * ε / 3)) := by
  have : IsProbabilityMeasure μ := hCode.isProb
  have : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have : Nonempty (Idx K n₁ s n₂) := inferInstance
  intro L
  have hK_pos : (0 : ℝ) < K := by
    exact_mod_cast (show 0 < K by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin K)›)
  have hs_pos : (0 : ℝ) < s := by
    exact_mod_cast (show 0 < s by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin s)›)
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < r by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin r)›)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le zero_lt_one hCode.dist.one_le_mu0
  have hL_pos : 0 < L := by
    dsimp only [L]
    positivity [hAssump1.mu1_pos]
  let A : Fin n → Ω → Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
    fun j ω ↦ ripSampleMat hn (B ω) Z_nat j
  let E : Fin n → Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
    fun j ↦ ripExpectedMat hn Z_nat j
  let Z : Fin n → Ω → Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
    fun j ω ↦ A j ω - E j
  have hA_meas : ∀ j : Fin n, Measurable (A j) := fun j ↦ by
    have hcomp : A j = (ripSampleMatOfSlice hn Z_nat j) ∘
        (fun ω k ↦ codebookVec (B ω k) j) := by
      funext ω
      exact ripSampleMat_eq_ofSlice hn (B ω) Z_nat j
    rw [hcomp]
    exact (continuous_ripSampleMatOfSlice hn Z_nat j).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ hCode.measurable k j)
  have hZ_meas : ∀ j : Fin n, AEMeasurable (Z j) μ := fun j ↦
    ((hA_meas j).sub measurable_const).aemeasurable
  have hZ_ind : iIndepFun Z μ := by
    have hZ_eq : Z = fun j ↦
        (fun u : Fin K → Fin s → ℂ ↦ ripSampleMatOfSlice hn Z_nat j u - E j) ∘
          (fun ω k ↦ codebookVec (B ω k) j) := by
      funext j ω
      simp only [Z, A, Function.comp_apply, ripSampleMat_eq_ofSlice]
    rw [hZ_eq]
    exact hCode.indep_slice.comp
      (fun j u ↦ ripSampleMatOfSlice hn Z_nat j u - E j)
      (fun j ↦ ((continuous_ripSampleMatOfSlice hn Z_nat j).sub continuous_const).measurable)
  have hA_bdd : ∀ j : Fin n, ∀ᵐ ω ∂μ, ‖A j ω‖ ≤ L := fun j ↦ by
    filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
    exact (l2_opNorm_vecMulVec_star_le _).trans
      (sum_norm_sq_ripSampleVec_le hn₁ hn₂ hn hω hAssump1 j)
  have hA_int : ∀ j : Fin n, Integrable (A j) μ := fun j ↦
    Integrable.of_bound (hA_meas j).aestronglyMeasurable L (hA_bdd j)
  have hA_mean : ∀ j : Fin n, ∫ ω, A j ω ∂μ = E j := fun j ↦
    integral_ripSampleMat_eq hn hCode j (hA_int j)
  have hE_norm : ∀ j : Fin n, ‖E j‖ ≤ L := fun j ↦ by
    rw [← hA_mean j]
    simpa using norm_integral_le_of_norm_le_const (hA_bdd j)
  have hZ_herm : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (Z j ω).IsHermitian :=
    fun j _ ↦ Filter.Eventually.of_forall fun ω ↦
      (vecMulVec_star_isHermitian _).sub (ripExpectedMat_isHermitian hn Z_nat j)
  have hZ_mean : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Z j ω ∂μ = 0 := fun j _ ↦ by
    simp only [Z]
    rw [integral_sub (hA_int j) (integrable_const _), hA_mean j, integral_const]
    simp
  have hZ_bdd : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ 2 * L := fun j _ ↦ by
    filter_upwards [hA_bdd j] with ω hω
    calc ‖A j ω - E j‖ ≤ ‖A j ω‖ + ‖E j‖ := norm_sub_le _ _
      _ ≤ L + L := add_le_add hω (hE_norm j)
      _ = 2 * L := by ring
  let Vmat : Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ := ((L : ℂ) • (1 : Matrix _ _ ℂ))
  have hV_le : ∑ j ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (Z j ω) ^ 2 ∂μ ≤ Vmat := by
    have hterm_le : ∀ j : Fin n, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ (L : ℂ) • E j := by
      intro j
      have hAsq_int : Integrable (fun ω ↦ (A j ω) ^ 2) μ := by
        have hcont : Continuous (fun M : Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ ↦ M ^ 2) := by
          simpa only [sq, id_eq] using
            (continuous_id (X := Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ)).matrix_mul
              continuous_id
        refine Integrable.of_bound (hcont.measurable.comp (hA_meas j)).aestronglyMeasurable
          (L ^ 2) ?_
        filter_upwards [hA_bdd j] with ω hω
        rw [sq]
        exact (Matrix.l2_opNorm_mul (A j ω) (A j ω)).trans
          (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hZsq_eq : ∫ ω, (Z j ω) ^ 2 ∂μ = (∫ ω, (A j ω) ^ 2 ∂μ) - (E j) ^ 2 := by
        have hpt : (fun ω ↦ (Z j ω) ^ 2) =
            fun ω ↦ ((A j ω) ^ 2 - A j ω * E j) - E j * A j ω + (E j) ^ 2 := by
          funext ω
          simp only [Z, sq, Matrix.sub_mul, Matrix.mul_sub]
          abel
        have hAE : Integrable (fun ω ↦ A j ω * E j) μ := (hA_int j).mul_const (E j)
        have hEA : Integrable (fun ω ↦ E j * A j ω) μ := (hA_int j).const_mul (E j)
        have h1 : ∫ ω, (((A j ω) ^ 2 - A j ω * E j) - E j * A j ω + (E j) ^ 2) ∂μ =
            (∫ ω, (((A j ω) ^ 2 - A j ω * E j) - E j * A j ω) ∂μ) +
              ∫ _ω, (E j) ^ 2 ∂μ :=
          integral_add ((hAsq_int.sub hAE).sub hEA) (integrable_const _)
        have h2 : ∫ ω, (((A j ω) ^ 2 - A j ω * E j) - E j * A j ω) ∂μ =
            (∫ ω, ((A j ω) ^ 2 - A j ω * E j) ∂μ) - ∫ ω, E j * A j ω ∂μ :=
          integral_sub (hAsq_int.sub hAE) hEA
        have h3 : ∫ ω, ((A j ω) ^ 2 - A j ω * E j) ∂μ =
            (∫ ω, (A j ω) ^ 2 ∂μ) - ∫ ω, A j ω * E j ∂μ :=
          integral_sub hAsq_int hAE
        let mulR : Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ →L[ℝ]
            Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
          ({ toFun := fun M ↦ M * E j
             map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ (E j)
             map_smul' := fun c M ↦ by
               ext a b
               simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc] } :
            Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ →ₗ[ℝ]
              Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ).toContinuousLinearMap
        let mulL : Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ →L[ℝ]
            Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ :=
          ({ toFun := fun M ↦ E j * M
             map_add' := fun M₁ M₂ ↦ Matrix.mul_add (E j) M₁ M₂
             map_smul' := fun c M ↦ by
               ext a b
               simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] } :
            Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ →ₗ[ℝ]
              Matrix (Idx K n₁ s n₂) (Idx K n₁ s n₂) ℂ).toContinuousLinearMap
        have hAE_int : ∫ ω, A j ω * E j ∂μ = (∫ ω, A j ω ∂μ) * E j :=
          ContinuousLinearMap.integral_comp_comm mulR (hA_int j)
        have hEA_int : ∫ ω, E j * A j ω ∂μ = E j * (∫ ω, A j ω ∂μ) :=
          ContinuousLinearMap.integral_comp_comm mulL (hA_int j)
        rw [hpt, h1, h2, h3, hAE_int, hEA_int, hA_mean j, integral_const]
        simp only [probReal_univ, one_smul, sq]
        abel
      rw [hZsq_eq, Matrix.le_iff]
      have hLA_int : Integrable (fun ω ↦ (L : ℂ) • A j ω) μ := (hA_int j).smul (L : ℂ)
      have hdiff : (L : ℂ) • E j - ((∫ ω, (A j ω) ^ 2 ∂μ) - (E j) ^ 2) =
          (∫ ω, ((L : ℂ) • A j ω - (A j ω) ^ 2) ∂μ) + (E j) ^ 2 := by
        rw [integral_sub hLA_int hAsq_int, integral_smul, hA_mean j]
        abel
      rw [hdiff]
      refine Matrix.PosSemidef.add ?_ ?_
      · refine posSemidef_integral_of_ae (hLA_int.sub hAsq_int) ?_
        filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
        have hvec := sum_norm_sq_ripSampleVec_le hn₁ hn₂ hn hω hAssump1 j
        have hsq : (A j ω) ^ 2 =
            ((∑ x : Idx K n₁ s n₂, ‖ripSampleVec hn (B ω) Z_nat j x‖ ^ 2 : ℝ) : ℂ) • A j ω :=
          vecMulVec_star_sq _
        rw [hsq, ← sub_smul, ← Complex.ofReal_sub, real_cast_smul_matrix]
        have hnn : 0 ≤ L - ∑ x : Idx K n₁ s n₂, ‖ripSampleVec hn (B ω) Z_nat j x‖ ^ 2 :=
          sub_nonneg.mpr hvec
        exact (vecMulVec_star_posSemidef (ripSampleVec hn (B ω) Z_nat j)).smul hnn
      · have hE2 : (E j) ^ 2 = (E j)ᴴ * E j := by
          rw [sq, (ripExpectedMat_isHermitian hn Z_nat j).eq]
        rw [hE2]
        exact Matrix.posSemidef_conjTranspose_mul_self (E j)
    have hsum_le : ∑ j : Fin n, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ (L : ℂ) • ∑ j : Fin n, E j := by
      rw [Finset.smul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm_le j
    refine hsum_le.trans ?_
    rw [Matrix.le_iff, ← smul_sub, real_cast_smul_matrix]
    exact (Matrix.le_iff.mp (sum_ripExpectedMat_le_one hn₁ hn₂ hn Z_nat)).smul hL_pos.le
  have hbern := Matrix.complex_hermitian_matrix_bernstein_norm hZ_ind hZ_meas
    (by positivity : (0 : ℝ) ≤ 2 * L) hZ_herm hZ_mean hZ_bdd hV_le hε_pos.le
  refine hbern.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.exp_le_exp.mpr ?_
  have hVnorm : ‖Vmat‖ ≤ L := l2_opNorm_real_smul_one_le hL_pos.le
  have hden1 : 0 < ‖Vmat‖ + 2 * L * ε / 3 := by
    have : 0 ≤ ‖Vmat‖ := norm_nonneg Vmat
    have : 0 < 2 * L * ε / 3 := by positivity
    linarith
  have hden2 : ‖Vmat‖ + 2 * L * ε / 3 ≤ L + 2 * L * ε / 3 := by linarith
  have hdiv : (ε ^ 2 / 2) / (L + 2 * L * ε / 3) ≤ (ε ^ 2 / 2) / (‖Vmat‖ + 2 * L * ε / 3) :=
    div_le_div_of_nonneg_left (by positivity) hden1 hden2
  rw [neg_div, neg_div]
  exact neg_le_neg hdiv

private lemma measurableSet_bad_event {Ω : Type*} [MeasurableSpace Ω]
    {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    (hmeas : ∀ (k : Fin K) (j : Fin n), Measurable (fun ω ↦ codebookVec (B ω k) j))
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (ε : ℝ) :
    MeasurableSet {ω : Ω | ε ≤ ‖∑ j : Fin n,
      (ripSampleMat hn (B ω) Z_nat j - ripExpectedMat hn Z_nat j)‖} := by
  have hterm : ∀ j : Fin n, Measurable (fun ω ↦
      ripSampleMat hn (B ω) Z_nat j - ripExpectedMat hn Z_nat j) := fun j ↦ by
    have hA : Measurable (fun ω ↦ ripSampleMat hn (B ω) Z_nat j) := by
      have hcomp : (fun ω ↦ ripSampleMat hn (B ω) Z_nat j) =
          (ripSampleMatOfSlice hn Z_nat j) ∘ (fun ω k ↦ codebookVec (B ω k) j) := by
        funext ω
        exact ripSampleMat_eq_ofSlice hn (B ω) Z_nat j
      rw [hcomp]
      exact (continuous_ripSampleMatOfSlice hn Z_nat j).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ hmeas k j)
    exact hA.sub measurable_const
  have hsum : Measurable (fun ω ↦ ∑ j : Fin n,
      (ripSampleMat hn (B ω) Z_nat j - ripExpectedMat hn Z_nat j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hterm j
  exact measurableSet_le measurable_const (continuous_norm.measurable.comp hsum)

end MatrixBernsteinBridge

/-! ### 4. Public Main Declarations (Lemma VI.1) -/

section MainTheorems

/-- Explicit sample-complexity constant $C_\gamma = 7(\max(\gamma, 0) + 5)$ for Lemma VI.1. -/
def tangentRIPConst (γ : ℝ) : ℝ :=
  7 * (max γ 0 + 5)

theorem tangentRIPConst_def (γ : ℝ) :
    tangentRIPConst γ = 7 * (max γ 0 + 5) := by rfl

theorem tangentRIPConst_pos (γ : ℝ) : 0 < tangentRIPConst γ := by
  rw [tangentRIPConst_def]
  have : 0 ≤ max γ 0 := le_max_right γ 0
  linarith

/-- **Lemma VI.1 (Tangent-Space Restricted Isometry Property):**
Under Assumptions IV.1 (`IsIIDMu0Codebook`) and IV.2 (`HasMu1Incoherence`), if
$$n \ge C_\gamma \varepsilon^{-2} K^2 \mu_0 s \mu_1 r \log(s n)$$
with $0 < \varepsilon \le 1$, $sn \ge 2$, and $C_\gamma = 7(\max(\gamma, 0) + 5)$, then with
probability at least $1 - (s n)^{-\gamma + 1}$, the codebook realization satisfies both
$\mu_0$-incoherence (`HasMu0IncoherentColumns`) and the tangent-space restricted isometry property
$$\left\|\mathcal{P}_{\mathcal{S}}\widetilde{\mathcal{G}}(\mathcal{A}^*\mathcal{A} - \mathcal{I})
\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}}\right\| \le \varepsilon.$$ -/
theorem lemma_6_1_tangent_RIP {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ tangentRIPConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      μ₀ * s * μ₁ * r * Real.log (s * n)) :
    ℙ.real {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧ HasTangentRIP hn (B ω) Z_nat ε} ≥
      1 - ((s * n : ℝ)) ^ (-γ + 1) := by
  open scoped Matrix.Norms.L2Operator in
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hK_ge1 : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 0 < K by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin K)›)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    exact_mod_cast (show 0 < s by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin s)›)
  have hr_ge1 : (1 : ℝ) ≤ r := by
    exact_mod_cast (show 0 < r by simpa using Fintype.card_pos_iff.mpr ‹Nonempty (Fin r)›)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ₀_ge1 : 1 ≤ μ₀ := hCode.dist.one_le_mu0
  have hμ₁_ge1 : 1 ≤ μ₁ := hAssump1.one_le_mu1 hn₁ hn₂ hn
  have hsn_ge2 : (2 : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hsn
  have hsn_pos : (0 : ℝ) < (s : ℝ) * n := by linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log ((s : ℝ) * n) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hsn_ge2)
  have hlog_pos : 0 < Real.log ((s : ℝ) * n) := by linarith
  let L : ℝ := 2 * (K : ℝ) * μ₀ * s * μ₁ * r / n
  have hL_pos : 0 < L := by
    dsimp only [L]
    positivity
  have hε_inv : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε_pos.le, Real.rpow_natCast]
  have hε_inv_ge1 : 1 ≤ ε ^ (-2 : ℝ) := by
    rw [hε_inv]
    exact (one_le_inv₀ (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
  -- Step 1: Bound `4 * K ≤ n` and hence `4 * card (Idx K n₁ s n₂) ≤ (s * n) ^ 3`.
  have h4K_le_n : 4 * (K : ℝ) ≤ n := by
    have hC_ge : (35 : ℝ) ≤ tangentRIPConst γ := by
      rw [tangentRIPConst_def]
      linarith [le_max_right γ 0]
    have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hprod_ge : 4 * (K : ℝ) ≤
        tangentRIPConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
          μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n) := by
      have h1 : (1 : ℝ) ≤ ε ^ (-2 : ℝ) * μ₀ * s * μ₁ * r := by
        have h12 : 1 ≤ ε ^ (-2 : ℝ) * μ₀ := one_le_mul_of_one_le_of_one_le hε_inv_ge1 hμ₀_ge1
        have h123 : 1 ≤ ε ^ (-2 : ℝ) * μ₀ * s := one_le_mul_of_one_le_of_one_le h12 hs_ge1
        have h1234 : 1 ≤ ε ^ (-2 : ℝ) * μ₀ * s * μ₁ :=
          one_le_mul_of_one_le_of_one_le h123 hμ₁_ge1
        exact one_le_mul_of_one_le_of_one_le h1234 hr_ge1
      have h2 : (17 : ℝ) ≤ tangentRIPConst γ * Real.log ((s : ℝ) * n) := by nlinarith
      have h3 : (17 : ℝ) * (K : ℝ) ^ 2 ≤
          (tangentRIPConst γ * Real.log ((s : ℝ) * n)) *
            ((K : ℝ) ^ 2 * (ε ^ (-2 : ℝ) * μ₀ * s * μ₁ * r)) := by
        have hK2_le : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (ε ^ (-2 : ℝ) * μ₀ * s * μ₁ * r) :=
          le_mul_of_one_le_right (sq_nonneg _) h1
        exact mul_le_mul h2 hK2_le (sq_nonneg _) (by positivity)
      linarith
    exact hprod_ge.trans hSamples
  have hcard_le : 4 * (Fintype.card (Idx K n₁ s n₂) : ℝ) ≤ ((s : ℝ) * n) ^ 3 := by
    have hcard_eq : (Fintype.card (Idx K n₁ s n₂) : ℝ) =
        (K : ℝ) * (n₁ : ℝ) * (s : ℝ) * (n₂ : ℝ) := by
      simp only [Idx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      ring
    have hn₁_le : (n₁ : ℝ) ≤ n := by exact_mod_cast (show n₁ ≤ n by omega)
    have hn₂_le : (n₂ : ℝ) ≤ n := by exact_mod_cast (show n₂ ≤ n by omega)
    rw [hcard_eq]
    have hs_le_s3 : (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc 4 * ((K : ℝ) * n₁ * s * n₂)
        = (4 * (K : ℝ)) * n₁ * n₂ * s := by ring
      _ ≤ (n : ℝ) * n * n * s := by
          have h1 : (4 * (K : ℝ)) * n₁ ≤ (n : ℝ) * n :=
            mul_le_mul h4K_le_n hn₁_le (Nat.cast_nonneg _) hn_pos.le
          have h2 : (4 * (K : ℝ)) * n₁ * n₂ ≤ (n : ℝ) * n * n :=
            mul_le_mul h1 hn₂_le (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * n * n * (s : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hs_le_s3 (by positivity)
      _ = ((s : ℝ) * n) ^ 3 := by ring
  -- Step 2: Lower bound the Matrix Bernstein exponent by `(max γ 0 + 5) * log (s * n)`.
  have hexp_ge : (max γ 0 + 5) * Real.log ((s : ℝ) * n) ≤
      (ε ^ 2 / 2) / (L + 2 * L * ε / 3) := by
    have hden_le : L + 2 * L * ε / 3 ≤ (5 / 3 : ℝ) * L := by nlinarith
    have hden_pos : 0 < L + 2 * L * ε / 3 := by positivity
    have hstep1 : (3 / 10 : ℝ) * (ε ^ 2 / L) ≤ (ε ^ 2 / 2) / (L + 2 * L * ε / 3) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ε ^ 2 / 2) hden_pos hden_le
      have h2 : (ε ^ 2 / 2) / ((5 / 3 : ℝ) * L) = (3 / 10 : ℝ) * (ε ^ 2 / L) := by
        field_simp [hL_pos.ne']
        ring
      linarith
    have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hSamples_K : tangentRIPConst γ * (K : ℝ) * μ₀ * s * μ₁ * r *
        Real.log ((s : ℝ) * n) ≤ ε ^ 2 * n := by
      have hmul := mul_le_mul_of_nonneg_left hSamples (sq_nonneg ε)
      have hsimp : ε ^ 2 * (tangentRIPConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
          μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n)) =
          tangentRIPConst γ * (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n) := by
        rw [hε_inv]
        field_simp [(sq_pos_of_pos hε_pos).ne']
      rw [hsimp] at hmul
      have hmono : tangentRIPConst γ * (K : ℝ) * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n) ≤
          tangentRIPConst γ * (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n) := by
        have hfac_nn : 0 ≤ tangentRIPConst γ * (μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n)) := by
          positivity [tangentRIPConst_pos γ]
        have := mul_le_mul_of_nonneg_right hK_le_K2 hfac_nn
        linarith
      exact hmono.trans hmul
    have hstep2 : (max γ 0 + 5) * Real.log ((s : ℝ) * n) ≤ (3 / 10 : ℝ) * (ε ^ 2 / L) := by
      have hdenom_pos : 0 < 2 * (K : ℝ) * μ₀ * s * μ₁ * r := by positivity
      have heq : (3 / 10 : ℝ) * (ε ^ 2 / L) =
          (3 / 20 : ℝ) * ((ε ^ 2 * n) / ((K : ℝ) * μ₀ * s * μ₁ * r)) := by
        dsimp only [L]
        field_simp [hn_pos.ne', hdenom_pos.ne']
        ring
      rw [heq]
      have hdiv_ge : tangentRIPConst γ * Real.log ((s : ℝ) * n) ≤
          (ε ^ 2 * n) / ((K : ℝ) * μ₀ * s * μ₁ * r) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) * μ₀ * s * μ₁ * r)]
        linarith [hSamples_K]
      have h7 : (max γ 0 + 5) * Real.log ((s : ℝ) * n) ≤
          (3 / 20 : ℝ) * (tangentRIPConst γ * Real.log ((s : ℝ) * n)) := by
        rw [tangentRIPConst_def]
        have hpos_m : 0 ≤ (max γ 0 + 5) * Real.log ((s : ℝ) * n) := by
          have : 0 ≤ max γ 0 := le_max_right γ 0
          positivity
        linarith
      exact h7.trans (mul_le_mul_of_nonneg_left hdiv_ge (by norm_num))
    exact hstep2.trans hstep1
  -- Step 3: Bound the Bernstein tail probability by `(s * n) ^ (-γ + 1)`.
  let Bad : Set Ω := {ω : Ω | ε ≤ ‖∑ j : Fin n,
    (ripSampleMat hn (B ω) Z_nat j - ripExpectedMat hn Z_nat j)‖}
  have hBad_le : ℙ.real Bad ≤ ((s : ℝ) * n) ^ (-γ + 1) := by
    have hbern := bernstein_tail_bound ℙ hn₁ hn₂ hn hCode hAssump1 hε_pos
    have hexp_le : Real.exp (-(ε ^ 2 / 2) / (L + 2 * L * ε / 3)) ≤
        ((s : ℝ) * n) ^ (-(max γ 0 + 5)) := by
      rw [Real.rpow_def_of_pos hsn_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      linarith [hexp_ge]
    have hprod_le : 4 * (Fintype.card (Idx K n₁ s n₂) : ℝ) *
        Real.exp (-(ε ^ 2 / 2) / (L + 2 * L * ε / 3)) ≤
        ((s : ℝ) * n) ^ (-γ + 1) := by
      calc 4 * (Fintype.card (Idx K n₁ s n₂) : ℝ) *
            Real.exp (-(ε ^ 2 / 2) / (L + 2 * L * ε / 3))
          ≤ ((s : ℝ) * n) ^ 3 * ((s : ℝ) * n) ^ (-(max γ 0 + 5)) :=
            mul_le_mul hcard_le hexp_le (Real.exp_nonneg _) (by positivity)
        _ = ((s : ℝ) * n) ^ (3 : ℝ) * ((s : ℝ) * n) ^ (-(max γ 0 + 5)) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = ((s : ℝ) * n) ^ ((3 : ℝ) + -(max γ 0 + 5)) :=
            (Real.rpow_add hsn_pos _ _).symm
        _ ≤ ((s : ℝ) * n) ^ (-γ + 1) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            linarith [le_max_left γ 0]
    exact hbern.trans hprod_le
  -- Step 4: Convert tail bound on `Bad` into lower bound on the good event.
  let Good : Set Ω := {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧ HasTangentRIP hn (B ω) Z_nat ε}
  let Incoh : Set Ω := {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_bad_event hn hCode.measurable Z_nat ε
  have hsub : Badᶜ ⊆ Good ∪ Incohᶜ := by
    intro ω hω
    by_cases hin : ω ∈ Incoh
    · left
      refine ⟨hin, hasTangentRIP_of_l2_opNorm_le hn (B ω) Z_nat hε_pos.le ?_⟩
      exact le_of_lt (not_le.mp hω)
    · right
      exact hin
  have hIncoh_zero : ℙ Incohᶜ = 0 :=
    MeasureTheory.ae_iff.mp hCode.ae_hasMu0IncoherentColumns
  have hle_enn : ℙ Badᶜ ≤ ℙ Good := by
    calc ℙ Badᶜ ≤ ℙ (Good ∪ Incohᶜ) := MeasureTheory.measure_mono hsub
      _ ≤ ℙ Good + ℙ Incohᶜ := MeasureTheory.measure_union_le Good Incohᶜ
      _ = ℙ Good := by rw [hIncoh_zero, add_zero]
  have hle_real : ℙ.real Badᶜ ≤ ℙ.real Good :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top ℙ Good) hle_enn
  rw [MeasureTheory.probReal_compl_eq_one_sub hBad_meas] at hle_real
  linarith

/-- Projection of Lemma VI.1 to the tangent-space restricted isometry event `HasTangentRIP`. -/
theorem lemma_6_1_tangent_RIP_prob {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ tangentRIPConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      μ₀ * s * μ₁ * r * Real.log (s * n)) :
    ℙ.real {ω : Ω | HasTangentRIP hn (B ω) Z_nat ε} ≥ 1 - ((s * n : ℝ)) ^ (-γ + 1) := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hmain := lemma_6_1_tangent_RIP ℙ hn₁ hn₂ hn hsn hCode hAssump1 hε_pos hε_le γ hSamples
  have hmono : ℙ.real {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧
      HasTangentRIP hn (B ω) Z_nat ε} ≤
      ℙ.real {ω : Ω | HasTangentRIP hn (B ω) Z_nat ε} :=
    MeasureTheory.measureReal_mono (fun _ h ↦ h.2)
  linarith

/-- Explicit sample-complexity constant $C_\gamma' = 7(\max(\gamma, 0) + 7)$ for the half-tail
variant of Lemma VI.1. -/
def tangentRIPHalfConst (γ : ℝ) : ℝ :=
  7 * (max γ 0 + 7)

theorem tangentRIPHalfConst_def (γ : ℝ) :
    tangentRIPHalfConst γ = 7 * (max γ 0 + 7) := by rfl

theorem tangentRIPHalfConst_pos (γ : ℝ) : 0 < tangentRIPHalfConst γ := by
  rw [tangentRIPHalfConst_def]
  have : 0 ≤ max γ 0 := le_max_right γ 0
  linarith

/-- Half-tail corollary of Lemma VI.1 for downstream union bounds: under the slightly larger
constant `tangentRIPHalfConst γ = 7 * (max γ 0 + 7)`, both `HasMu0IncoherentColumns` and
`HasTangentRIP` hold with probability at least $1 - \frac{1}{2}(s n)^{-\gamma}$. -/
theorem lemma_6_1_tangent_RIP_half_tail {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω)
    {K n s n₁ n₂ r : ℕ} [Nonempty (Fin K)] [Nonempty (Fin s)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (hsn : 2 ≤ s * n)
    {F : MeasureTheory.Measure (Fin s → ℂ)}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (γ : ℝ)
    (hSamples : (n : ℝ) ≥ tangentRIPHalfConst γ * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      μ₀ * s * μ₁ * r * Real.log (s * n)) :
    ℙ.real {ω : Ω | HasMu0IncoherentColumns (B ω) μ₀ ∧ HasTangentRIP hn (B ω) Z_nat ε} ≥
      1 - (1 / 2 : ℝ) * ((s * n : ℝ)) ^ (-γ) := by
  have hsn_ge2 : (2 : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hsn
  have hsn_pos : (0 : ℝ) < (s : ℝ) * n := by linarith
  have hlog_nn : 0 ≤ Real.log ((s : ℝ) * n) := Real.log_nonneg (by linarith)
  have hC_le : tangentRIPConst (γ + 2) ≤ tangentRIPHalfConst γ := by
    rw [tangentRIPConst_def, tangentRIPHalfConst_def]
    have hmax : max (γ + 2) 0 ≤ max γ 0 + 2 := max_le (by linarith [le_max_left γ 0])
      (by linarith [le_max_right γ 0])
    linarith
  have hSamples' : (n : ℝ) ≥ tangentRIPConst (γ + 2) * ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 *
      μ₀ * s * μ₁ * r * Real.log (s * n) := by
    have hfac_nn : 0 ≤ ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n) := by
      have hε_nn : 0 ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε_pos.le _
      positivity [hCode.dist.mu0_nonneg, hAssump1.mu1_pos]
    have hle : tangentRIPConst (γ + 2) *
        (ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n)) ≤
        tangentRIPHalfConst γ *
        (ε ^ (-2 : ℝ) * (K : ℝ) ^ 2 * μ₀ * s * μ₁ * r * Real.log ((s : ℝ) * n)) :=
      mul_le_mul_of_nonneg_right hC_le hfac_nn
    linarith
  have hmain := lemma_6_1_tangent_RIP ℙ hn₁ hn₂ hn hsn hCode hAssump1 hε_pos hε_le (γ + 2) hSamples'
  have htail : ((s : ℝ) * n) ^ (-(γ + 2) + 1) ≤ (1 / 2 : ℝ) * ((s : ℝ) * n) ^ (-γ) := by
    have hexp : -(γ + 2) + 1 = (-1 : ℝ) + -γ := by ring
    rw [hexp, Real.rpow_add hsn_pos, Real.rpow_neg_one]
    have hinv : ((s : ℝ) * n)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hsn_ge2
    exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hsn_pos.le _)
  linarith

end MainTheorems

end Papers.arxiv_2410_08607
