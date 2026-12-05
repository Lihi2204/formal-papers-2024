module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.HigherRankConvexity
public import Papers.arxiv_2410_03744.LiSzeBase

import Papers.arxiv_2410_03744.LiSzeCompression
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Full Li–Sze Characterization of the Higher-Rank Numerical Range

Proves the full Li–Sze characterization (`mem_higherRankNumericalRange_iff_liSze` and
`higherRankNumericalRange_eq_liSze`) for every `1 ≤ k`, `k - 1 < Fintype.card n`, and
`A : Matrix n n ℂ` by combining the rank-1 Hahn–Banach base case
(`mem_higherRankNumericalRange_one_of_mem_liSzeSet`), the inductive boundary compression step
(`mem_higherRankNumericalRange_succ_of_realPart_eig_eq_zero`), Woerdeman convexity
(`convex_higherRankNumericalRange`), and a compact horizontal-slice argument.

## Main declarations

- `Papers.arxiv_2410_03744.mem_higherRankNumericalRange_iff_liSze`: membership equivalence
  $\alpha \in \Lambda_k(A) \iff \forall \theta \in \mathbb{R},\;
  \mathrm{Re}(e^{i\theta}\alpha + e^{-i\theta}\bar{\alpha}) \le
  \lambda_k(e^{i\theta} A + e^{-i\theta} A^*)$.
- `Papers.arxiv_2410_03744.higherRankNumericalRange_eq_liSze`: set equality
  $\Lambda_k(A) = \mathrm{LiSze}_k(A)$.

## Source correspondence

- `covalnumrange3rev.tex` §5 (`arXiv:2410.03744v1`, L2105–2108): Li–Sze equivalence for
  $\Lambda_k(A)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix

/-! ### Li–Sze Gap Function and Compactness on `[0, 2π]` -/

private def liSzeGap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N)
    (θ : ℝ) (α : ℂ) : ℝ :=
  (Complex.exp (Complex.I * (θ : ℂ)) * α +
    Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re -
    (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, by simpa using hk⟩

private lemma exp_I_add_int_mul_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  have h : Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_I_add_int_mul_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (-(Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
  have h : -(Complex.I * ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      -(Complex.I * (θ : ℂ)) + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma liSzeGap_add_int_mul_two_pi {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (hk : k - 1 < N) (θ : ℝ) (m : ℤ) (α : ℂ) :
    liSzeGap A k hk (θ + (m : ℝ) * (2 * Real.pi)) α = liSzeGap A k hk θ α := by
  simp only [liSzeGap, exp_I_add_int_mul_two_pi, exp_neg_I_add_int_mul_two_pi]

private lemma entry_norm_le_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ + 1 := by
  have h1 : ‖A i j‖ ≤ ∑ c : Fin N, ‖A i c‖ :=
    Finset.single_le_sum (f := fun c ↦ ‖A i c‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ c : Fin N, ‖A i c‖ ≤ ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ :=
    Finset.single_le_sum (f := fun r ↦ ∑ c : Fin N, ‖A r c‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  linarith

private lemma continuous_liSzeGap_fst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (hk : k - 1 < N) (α : ℂ) :
    Continuous (fun θ : ℝ ↦ liSzeGap A k hk θ α) := by
  let f1 : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  let f2 : ℝ → ℂ := fun θ ↦ Complex.exp (-(Complex.I * (θ : ℂ)))
  have hf1 : Continuous f1 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hf2 : Continuous f2 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg
  have hre : Continuous fun θ : ℝ ↦
      (Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re :=
    Complex.continuous_re.comp ((hf1.mul continuous_const).add (hf2.mul continuous_const))
  have heig : Continuous fun θ : ℝ ↦
      (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ := by
    let M_A : ℝ := ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ + 1
    have hM_pos : 0 < M_A := by
      have hnn : 0 ≤ ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    rw [Metric.continuous_iff]
    intro θ₀ ε hε
    let g_err : ℝ → ℝ := fun θ ↦ (N : ℝ) * ((‖f1 θ - f1 θ₀‖ + ‖f2 θ - f2 θ₀‖) * M_A)
    have hg_cont : ContinuousAt g_err θ₀ := Continuous.continuousAt (continuous_const.mul
      (((hf1.sub continuous_const).norm.add (hf2.sub continuous_const).norm).mul continuous_const))
    have hg0 : g_err θ₀ = 0 := by simp [g_err]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
    refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
    have hdiff := (isHermitian_exp_smul_add_conjTranspose A θ).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_exp_smul_add_conjTranspose A θ₀) (ε := (‖f1 θ - f1 θ₀‖ + ‖f2 θ - f2 θ₀‖) * M_A)
      (fun i j ↦ by
        have hent : (Complex.exp (Complex.I * (θ : ℂ)) • A +
              Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ) i j -
            (Complex.exp (Complex.I * (θ₀ : ℂ)) • A +
              Complex.exp (-(Complex.I * (θ₀ : ℂ))) • Aᴴ) i j =
            (f1 θ - f1 θ₀) * A i j + (f2 θ - f2 θ₀) * star (A j i) := by
          simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, f1, f2]
          ring
        change ‖(Complex.exp (Complex.I * (θ : ℂ)) • A +
            Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ) i j -
          (Complex.exp (Complex.I * (θ₀ : ℂ)) • A +
            Complex.exp (-(Complex.I * (θ₀ : ℂ))) • Aᴴ) i j‖ ≤ _
        rw [hent]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_star]
        have h1 := mul_le_mul_of_nonneg_left (entry_norm_le_sum A i j) (norm_nonneg (f1 θ - f1 θ₀))
        have h2 := mul_le_mul_of_nonneg_left (entry_norm_le_sum A j i) (norm_nonneg (f2 θ - f2 θ₀))
        dsimp only [M_A]
        linarith) ⟨k - 1, by simpa using hk⟩
    have hgd := hδ hθ
    rw [hg0, Real.dist_eq, sub_zero, abs_of_nonneg] at hgd
    · rw [Real.dist_eq]
      exact lt_of_le_of_lt (by simpa [g_err] using hdiff) hgd
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hM_pos.le)
  exact hre.sub heig

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_ofReal (θ : ℝ) : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma abs_liSzeGap_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N)
    (θ : ℝ) (α₁ α₂ : ℂ) :
    |liSzeGap A k hk θ α₁ - liSzeGap A k hk θ α₂| ≤ 2 * ‖α₁ - α₂‖ := by
  have hsub : liSzeGap A k hk θ α₁ - liSzeGap A k hk θ α₂ =
      (Complex.exp (Complex.I * (θ : ℂ)) * (α₁ - α₂) +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star (α₁ - α₂)).re := by
    simp only [liSzeGap, star_sub]
    have hlin : Complex.exp (Complex.I * (θ : ℂ)) * (α₁ - α₂) +
        Complex.exp (-(Complex.I * (θ : ℂ))) * (star α₁ - star α₂) =
        (Complex.exp (Complex.I * (θ : ℂ)) * α₁ +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α₁) -
        (Complex.exp (Complex.I * (θ : ℂ)) * α₂ +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α₂) := by ring
    rw [hlin, Complex.sub_re]
    ring
  rw [hsub]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, norm_exp_I_ofReal, norm_exp_neg_I_ofReal, one_mul, one_mul, norm_star]
  linarith

private def liSzeSup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N)
    (α : ℂ) : ℝ :=
  sSup ((fun θ ↦ liSzeGap A k hk θ α) '' Set.Icc (0 : ℝ) (2 * Real.pi))

private lemma exists_liSzeGap_eq_liSzeSup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (hk : k - 1 < N) (α : ℂ) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), liSzeGap A k hk θ₀ α = liSzeSup A k hk α := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ₀, hθ₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_liSzeGap_fst A k hk α).continuousOn
  refine ⟨θ₀, hθ₀_mem, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨θ₀, hθ₀_mem, rfl⟩
    exact (isCompact_Icc.image (continuous_liSzeGap_fst A k hk α)).bddAbove
  · refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax hθ

private lemma le_liSzeSup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N)
    (α : ℂ) (θ : ℝ) :
    liSzeGap A k hk θ α ≤ liSzeSup A k hk α := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h0_le : 0 ≤ θ₀ := by
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right hfl h2pi_pos.le
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hmul
    dsimp [θ₀, m]
    linarith
  have h_lt : θ₀ ≤ 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right hfl h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hmul
    dsimp [θ₀, m]
    linarith
  have hper : liSzeGap A k hk θ α = liSzeGap A k hk θ₀ α := by
    have heq : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    rw [heq, liSzeGap_add_int_mul_two_pi]
  rw [hper]
  exact le_csSup (isCompact_Icc.image (continuous_liSzeGap_fst A k hk α)).bddAbove
    ⟨θ₀, ⟨h0_le, h_lt⟩, rfl⟩

private lemma mem_liSzeSet_iff_liSzeSup_nonpos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ)
    (hk : k - 1 < N) (α : ℂ) :
    α ∈ liSzeSet k (by simpa using hk) A ↔ liSzeSup A k hk α ≤ 0 := by
  simp only [mem_liSzeSet_iff]
  constructor
  · intro h
    obtain ⟨θ₀, -, hθ₀⟩ := exists_liSzeGap_eq_liSzeSup A k hk α
    rw [← hθ₀]
    exact sub_nonpos.mpr (h θ₀)
  · intro h θ
    exact sub_nonpos.mp ((le_liSzeSup A k hk α θ).trans h)

private lemma abs_liSzeSup_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N)
    (α₁ α₂ : ℂ) :
    |liSzeSup A k hk α₁ - liSzeSup A k hk α₂| ≤ 2 * ‖α₁ - α₂‖ := by
  have h1 : liSzeSup A k hk α₁ ≤ liSzeSup A k hk α₂ + 2 * ‖α₁ - α₂‖ := by
    obtain ⟨θ₁, -, hθ₁⟩ := exists_liSzeGap_eq_liSzeSup A k hk α₁
    rw [← hθ₁]
    have hgap := (abs_le.mp (abs_liSzeGap_sub_le A k hk θ₁ α₁ α₂)).2
    linarith [le_liSzeSup A k hk α₂ θ₁]
  have h2 : liSzeSup A k hk α₂ ≤ liSzeSup A k hk α₁ + 2 * ‖α₁ - α₂‖ := by
    obtain ⟨θ₂, -, hθ₂⟩ := exists_liSzeGap_eq_liSzeSup A k hk α₂
    rw [← hθ₂]
    have hgap := (abs_le.mp (abs_liSzeGap_sub_le A k hk θ₂ α₁ α₂)).1
    linarith [le_liSzeSup A k hk α₁ θ₂]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuous_liSzeSup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N) :
    Continuous (liSzeSup A k hk) := by
  rw [Metric.continuous_iff]
  intro α ε hε
  refine ⟨ε / 2, by linarith, fun α' hα' ↦ ?_⟩
  rw [Real.dist_eq]
  rw [Complex.dist_eq] at hα'
  exact lt_of_le_of_lt (abs_liSzeSup_sub_le A k hk α' α) (by linarith)

private lemma liSzeSet_bounded {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (hk : k - 1 < N) :
    ∃ R : ℝ, ∀ α ∈ liSzeSet k (by simpa using hk) A, ‖α‖ ≤ R := by
  let M_A : ℝ := ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ + 1
  let B : ℝ := 2 * (N : ℝ) * M_A
  refine ⟨B, fun α hα ↦ ?_⟩
  have hbound : ∀ θ : ℝ,
      (Complex.exp (Complex.I * (θ : ℂ)) * α +
        Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤ B := fun θ ↦ by
    have hle := (mem_liSzeSet_iff).mp hα θ
    have heig := (isHermitian_exp_smul_add_conjTranspose A θ).abs_eigenvalues₀_le_of_entry_le
      (β := 2 * M_A) (fun i j ↦ by
        simp only [Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_exp_I_ofReal, norm_exp_neg_I_ofReal, one_mul, one_mul,
          norm_star]
        linarith [entry_norm_le_sum A i j, entry_norm_le_sum A j i]) ⟨k - 1, by simpa using hk⟩
    have hle2 := (abs_le.mp heig).2
    have hB : (Fintype.card (Fin N) : ℝ) * (2 * M_A) = B := by
      rw [Fintype.card_fin]
      ring
    linarith
  have h0 : 2 * α.re ≤ B := by
    have hb := hbound 0
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, Complex.add_re,
      Complex.star_def, Complex.conj_re] at hb
    linarith
  have hpi : -2 * α.re ≤ B := by
    have hb := hbound Real.pi
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hexpn : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      have h1 : -(Complex.I * (Real.pi : ℂ)) = (-Real.pi : ℝ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I]
      simp
    rw [hexp, hexpn] at hb
    simp only [neg_mul, one_mul, Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
      at hb
    linarith
  have hpi2 : -2 * α.im ≤ B := by
    have hb := hbound (Real.pi / 2)
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp
    have hexpn : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
      have h1 : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
          (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I]
      simp
    rw [hexp, hexpn] at hb
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_mul, Complex.neg_re, Complex.star_def, Complex.conj_im] at hb
    linarith
  have hnpi2 : 2 * α.im ≤ B := by
    have hb := hbound (-(Real.pi / 2))
    have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp
    have hexpn : Complex.exp (-(Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))) = Complex.I := by
      have h1 : -(Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I]
      simp
    rw [hexp, hexpn] at hb
    simp only [neg_mul, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.star_def, Complex.conj_im] at hb
    linarith
  have hre_abs : |α.re| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have him_abs : |α.im| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im α
  linarith

/-! ### Horizontal Slice Reduction and Induction on `k` -/

private lemma realPartMatrix_exp_smul_sub_eigenvalue {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (k : ℕ) (hk : k - 1 < N) (θ₀ : ℝ) (z : ℂ) :
    (isHermitian_realPartMatrix (Complex.exp (Complex.I * (θ₀ : ℂ)) •
        (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)))).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ =
      -(liSzeGap A k hk θ₀ z) / 2 := by
  let u := Complex.exp (Complex.I * (θ₀ : ℂ))
  let v := Complex.exp (-(Complex.I * (θ₀ : ℂ)))
  have hstar_u : star u = v := by
    dsimp [u, v]
    change starRingEnd ℂ (Complex.exp (Complex.I * (θ₀ : ℂ))) = _
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  let B := u • (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))
  let Hθ := u • A + v • Aᴴ
  have hHθ : Hθ.IsHermitian := isHermitian_exp_smul_add_conjTranspose A θ₀
  let r : ℝ := (u * z + v * star z).re
  have hr_eq : u * z + v * star z = (r : ℂ) := by
    have hv_re : v.re = u.re := by rw [← hstar_u, Complex.star_def, Complex.conj_re]
    have hv_im : v.im = -u.im := by rw [← hstar_u, Complex.star_def, Complex.conj_im]
    apply Complex.ext <;> simp [r, hv_re, hv_im]
    ring
  have h2B : ((2 : ℝ) : ℂ) • realPartMatrix B =
      Hθ - (r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have htwo : ((2 : ℝ) : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [realPartMatrix_def, smul_smul, htwo, one_smul, ← hr_eq]
    dsimp [B, Hθ]
    rw [conjTranspose_smul, hstar_u, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def]
    ring
  have hS : (Hθ - (r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
    rw [← h2B, IsHermitian, conjTranspose_smul, (isHermitian_realPartMatrix B).eq,
      Complex.star_def, Complex.conj_ofReal]
  have h2B' : ((2 : ℝ) : ℂ) • realPartMatrix B = Hθ - (r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    h2B
  have hcongr1 : (((2 : ℝ) : ℂ) • realPartMatrix B).IsHermitian := by
    rw [h2B']; exact hS
  have heig1 : hcongr1.eigenvalues₀ ⟨k - 1, by simpa using hk⟩ =
      2 * (isHermitian_realPartMatrix B).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ :=
    eigenvalues₀_smul_nonneg (isHermitian_realPartMatrix B) zero_le_two hcongr1
      ⟨k - 1, by simpa using hk⟩
  have heig2 : hcongr1.eigenvalues₀ ⟨k - 1, by simpa using hk⟩ =
      hS.eigenvalues₀ ⟨k - 1, by simpa using hk⟩ := by
    congr 1
  rw [heig2, eigenvalues₀_sub_real_smul_one hHθ r hS] at heig1
  have hgap : liSzeGap A k hk θ₀ z = r - hHθ.eigenvalues₀ ⟨k - 1, by simpa using hk⟩ := rfl
  linarith

private lemma mem_higherRankNumericalRange_of_liSzeSup_eq_zero {N k : ℕ} (hk : k - 1 < N)
    (hbdry : ∀ B : Matrix (Fin N) (Fin N) ℂ,
      (0 : ℂ) ∈ liSzeSet k (by simpa using hk) B →
      (isHermitian_realPartMatrix B).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ = 0 →
      (0 : ℂ) ∈ higherRankNumericalRange k B)
    {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : z ∈ liSzeSet k (by simpa using hk) A) (hsup : liSzeSup A k hk z = 0) :
    z ∈ higherRankNumericalRange k A := by
  obtain ⟨θ₀, -, hθ₀⟩ := exists_liSzeGap_eq_liSzeSup A k hk z
  rw [hsup] at hθ₀
  let u := Complex.exp (Complex.I * (θ₀ : ℂ))
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  let B : Matrix (Fin N) (Fin N) ℂ := u • (A - z • (1 : Matrix (Fin N) (Fin N) ℂ))
  have h0B : (0 : ℂ) ∈ liSzeSet k (by simpa using hk) B :=
    (zero_mem_liSzeSet_smul_exp_iff (A - z • 1) θ₀).mpr ((mem_liSzeSet_iff_zero_mem_sub A z).mp hz)
  have hlam : (isHermitian_realPartMatrix B).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ = 0 := by
    rw [realPartMatrix_exp_smul_sub_eigenvalue A k hk θ₀ z, hθ₀, neg_zero, zero_div]
  have h0_range : (0 : ℂ) ∈ higherRankNumericalRange k B := hbdry B h0B hlam
  have hB_eq : B = u • A + (-(u * z)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [B, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  have h0_eq : u * z + (-(u * z)) = 0 := by ring
  rw [hB_eq] at h0_range
  rw [← h0_eq] at h0_range
  exact (higherRankNumericalRange_smul_add_smul_one k A hu_ne (-(u * z)) z).mpr h0_range

private lemma mem_higherRankNumericalRange_of_boundary_lemma {N k : ℕ} (hk : k - 1 < N)
    (hbdry : ∀ B : Matrix (Fin N) (Fin N) ℂ,
      (0 : ℂ) ∈ liSzeSet k (by simpa using hk) B →
      (isHermitian_realPartMatrix B).eigenvalues₀ ⟨k - 1, by simpa using hk⟩ = 0 →
      (0 : ℂ) ∈ higherRankNumericalRange k B)
    {A : Matrix (Fin N) (Fin N) ℂ} {α : ℂ}
    (hα : α ∈ liSzeSet k (by simpa using hk) A) :
    α ∈ higherRankNumericalRange k A := by
  let S : Set ℝ := {t : ℝ | α + (t : ℂ) ∈ liSzeSet k (by simpa using hk) A}
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using hα
  have hS_closed : IsClosed S := by
    have hli_closed : IsClosed (liSzeSet k (by simpa using hk) A) := by
      have heq : liSzeSet k (by simpa using hk) A = {z : ℂ | liSzeSup A k hk z ≤ 0} := by
        ext z; exact mem_liSzeSet_iff_liSzeSup_nonpos A k hk z
      rw [heq]
      exact isClosed_le (continuous_liSzeSup A k hk) continuous_const
    exact hli_closed.preimage (continuous_const.add Complex.continuous_ofReal)
  obtain ⟨R, hR⟩ := liSzeSet_bounded A k hk
  have hS_sub : S ⊆ Set.Icc (-(R + ‖α‖)) (R + ‖α‖) := by
    intro t ht
    have h1 : ‖α + (t : ℂ)‖ ≤ R := hR _ ht
    have h2 : |t| ≤ R + ‖α‖ := by
      have ht_norm : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖(t : ℂ)‖ ≤ ‖α + (t : ℂ)‖ + ‖α‖ := by
        calc
          ‖(t : ℂ)‖ = ‖(α + (t : ℂ)) - α‖ := by ring_nf
          _ ≤ ‖α + (t : ℂ)‖ + ‖α‖ := norm_sub_le _ _
      linarith
    exact abs_le.mp h2
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  let t_max : ℝ := sSup S
  let t_min : ℝ := sInf S
  have ht_max_mem : t_max ∈ S := hS_compact.sSup_mem ⟨0, h0S⟩
  have ht_min_mem : t_min ∈ S := hS_compact.sInf_mem ⟨0, h0S⟩
  have ht_min_le : t_min ≤ 0 := csInf_le hS_compact.bddBelow h0S
  have h0_le_tmax : 0 ≤ t_max := le_csSup hS_compact.bddAbove h0S
  have hsup_max : liSzeSup A k hk (α + (t_max : ℂ)) = 0 := by
    have hle : liSzeSup A k hk (α + (t_max : ℂ)) ≤ 0 :=
      (mem_liSzeSet_iff_liSzeSup_nonpos A k hk _).mp ht_max_mem
    by_contra hne
    have hlt : liSzeSup A k hk (α + (t_max : ℂ)) < 0 := lt_of_le_of_ne hle hne
    let δ : ℝ := -(liSzeSup A k hk (α + (t_max : ℂ))) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hpert : liSzeSup A k hk (α + ((t_max + δ : ℝ) : ℂ)) ≤ 0 := by
      have hdiff := (abs_le.mp (abs_liSzeSup_sub_le A k hk (α + ((t_max + δ : ℝ) : ℂ))
        (α + (t_max : ℂ)))).2
      have hnorm : ‖(α + ((t_max + δ : ℝ) : ℂ)) - (α + (t_max : ℂ))‖ = δ := by
        have h1 : (α + ((t_max + δ : ℝ) : ℂ)) - (α + (t_max : ℂ)) = (δ : ℂ) := by
          push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      rw [hnorm] at hdiff
      dsimp only [δ] at hdiff ⊢
      linarith
    have ht_mem : t_max + δ ∈ S := (mem_liSzeSet_iff_liSzeSup_nonpos A k hk _).mpr hpert
    linarith [le_csSup hS_compact.bddAbove ht_mem]
  have hsup_min : liSzeSup A k hk (α + (t_min : ℂ)) = 0 := by
    have hle : liSzeSup A k hk (α + (t_min : ℂ)) ≤ 0 :=
      (mem_liSzeSet_iff_liSzeSup_nonpos A k hk _).mp ht_min_mem
    by_contra hne
    have hlt : liSzeSup A k hk (α + (t_min : ℂ)) < 0 := lt_of_le_of_ne hle hne
    let δ : ℝ := -(liSzeSup A k hk (α + (t_min : ℂ))) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hpert : liSzeSup A k hk (α + ((t_min - δ : ℝ) : ℂ)) ≤ 0 := by
      have hdiff := (abs_le.mp (abs_liSzeSup_sub_le A k hk (α + ((t_min - δ : ℝ) : ℂ))
        (α + (t_min : ℂ)))).2
      have hnorm : ‖(α + ((t_min - δ : ℝ) : ℂ)) - (α + (t_min : ℂ))‖ = δ := by
        have h1 : (α + ((t_min - δ : ℝ) : ℂ)) - (α + (t_min : ℂ)) = ((-δ : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      rw [hnorm] at hdiff
      dsimp only [δ] at hdiff ⊢
      linarith
    have ht_mem : t_min - δ ∈ S := (mem_liSzeSet_iff_liSzeSup_nonpos A k hk _).mpr hpert
    linarith [csInf_le hS_compact.bddBelow ht_mem]
  have hmax_range : α + (t_max : ℂ) ∈ higherRankNumericalRange k A :=
    mem_higherRankNumericalRange_of_liSzeSup_eq_zero hk hbdry ht_max_mem hsup_max
  have hmin_range : α + (t_min : ℂ) ∈ higherRankNumericalRange k A :=
    mem_higherRankNumericalRange_of_liSzeSup_eq_zero hk hbdry ht_min_mem hsup_min
  rcases eq_or_lt_of_le (ht_min_le.trans h0_le_tmax) with heq | hlt
  · have ht_max_zero : t_max = 0 := by linarith
    simpa [ht_max_zero] using hmax_range
  · let a : ℝ := t_max / (t_max - t_min)
    let b : ℝ := -t_min / (t_max - t_min)
    have hden : 0 < t_max - t_min := sub_pos.mpr hlt
    have ha : 0 ≤ a := div_nonneg h0_le_tmax hden.le
    have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr ht_min_le) hden.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    have hcomb : a • (α + (t_min : ℂ)) + b • (α + (t_max : ℂ)) = α := by
      have hdenC : (t_max : ℂ) - (t_min : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
      simp only [Complex.real_smul, a, b]
      push_cast
      field_simp [hdenC]
      ring
    rw [← hcomb]
    exact convex_higherRankNumericalRange k A hmin_range hmax_range ha hb hab

private lemma mem_higherRankNumericalRange_of_mem_liSzeSet_fin :
    ∀ k : ℕ, 1 ≤ k → ∀ {N : ℕ} (hk : k - 1 < N) (A : Matrix (Fin N) (Fin N) ℂ) {α : ℂ},
      α ∈ liSzeSet k (by simpa using hk) A → α ∈ higherRankNumericalRange k A := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro N hk A α hα
    exact mem_higherRankNumericalRange_one_of_mem_liSzeSet (by simpa using hk) hα
  | succ k hk1 ih =>
    intro N hk A α hα
    have hbdry : ∀ B : Matrix (Fin N) (Fin N) ℂ,
        (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) B →
        (isHermitian_realPartMatrix B).eigenvalues₀ ⟨(k + 1) - 1, by simpa using hk⟩ = 0 →
        (0 : ℂ) ∈ higherRankNumericalRange (k + 1) B := by
      intro B h0B hlam
      have hkN : k < N := by simpa using hk
      have hlam' : (isHermitian_realPartMatrix B).eigenvalues₀
          (Fin.cast (Fintype.card_fin N).symm ⟨k, hkN⟩) = 0 := by
        simpa [Fin.cast] using hlam
      exact mem_higherRankNumericalRange_succ_of_realPart_eig_eq_zero hk1
        (fun hm C h0C ↦ ih hm C h0C) hkN h0B hlam'
    exact mem_higherRankNumericalRange_of_boundary_lemma hk hbdry hα

/-! ### Transfer to Arbitrary Finite Index Types and Main Theorems -/

private lemma isHermitian_submatrix_equiv {n : Type*} [Fintype n]
    (e : n ≃ Fin (Fintype.card n)) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (H.submatrix e.symm e.symm).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, submatrix_apply, hH.apply]

private lemma eigenvalues₀_submatrix_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ Fin (Fintype.card n)) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (i : Fin (Fintype.card n)) :
    (isHermitian_submatrix_equiv e hH).eigenvalues₀
      (Fin.cast (Fintype.card_fin (Fintype.card n)).symm i) = hH.eigenvalues₀ i := by
  let N := Fintype.card n
  let H' := H.submatrix e.symm e.symm
  have hH' := isHermitian_submatrix_equiv e hH
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let hT' := isSymmetric_toEuclideanLin_iff.mpr hH'
  let L : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))
  let b' : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := b.map L
  have hL_eq : ∀ x : EuclideanSpace ℂ n, H'.toEuclideanLin (L x) = L (H.toEuclideanLin x) := by
    intro x
    apply WithLp.ofLp_injective 2
    ext r
    change (H' *ᵥ (L x).ofLp) r = (L (H.toEuclideanLin x)).ofLp r
    have hL_ofLp : ∀ (v : EuclideanSpace ℂ n) (q : Fin N), (L v).ofLp q = v.ofLp (e.symm q) :=
      fun v q ↦ by
        simp [L, LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [hL_ofLp]
    change ∑ q : Fin N, H' r q * (L x).ofLp q = (H *ᵥ x.ofLp) (e.symm r)
    simp only [H', submatrix_apply, hL_ofLp, mulVec, dotProduct]
    exact Fintype.sum_equiv e.symm _ _ fun q ↦ rfl
  have heq : hT'.eigenvalues finrank_euclideanSpace_fin = fun j ↦ hH.eigenvalues₀ j := by
    apply hT'.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b'
    · intro a b' hab
      exact hT.eigenvalues_antitone finrank_euclideanSpace hab
    · intro j
      have hj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
      change H'.toEuclideanLin (b' j) = (hH.eigenvalues₀ j : ℂ) • b' j
      rw [OrthonormalBasis.map_apply, hL_eq, hj, map_smul]; rfl
  rw [← eigenvalues₀_fin_eq hH' i]
  exact congrFun heq i

private lemma higherRankNumericalRange_submatrix_equiv {n : Type*} [Fintype n]
    (e : n ≃ Fin (Fintype.card n)) (k : ℕ) (A : Matrix n n ℂ) :
    higherRankNumericalRange k (A.submatrix e.symm e.symm) = higherRankNumericalRange k A := by
  ext α
  simp only [mem_higherRankNumericalRange_iff]
  constructor
  · rintro ⟨V, hV1, hVA⟩
    refine ⟨V.submatrix e id, ?_, ?_⟩
    · ext a b
      rw [← hV1]
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    · ext a b
      rw [← hVA]
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Finset.sum_mul]
      refine Fintype.sum_equiv e _ _ fun r ↦ Fintype.sum_equiv e _ _ fun c ↦ ?_
      simp
  · rintro ⟨V, hV1, hVA⟩
    refine ⟨V.submatrix e.symm id, ?_, ?_⟩
    · ext a b
      rw [← hV1]
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    · ext a b
      rw [← hVA]
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Finset.sum_mul]
      refine Fintype.sum_equiv e.symm _ _ fun r ↦ Fintype.sum_equiv e.symm _ _ fun c ↦ ?_
      simp

/-- Full Li–Sze characterization of `higherRankNumericalRange`: for `1 ≤ k` and
`k - 1 < Fintype.card n`, $\alpha \in \Lambda_k(A)$ if and only if
$\mathrm{Re}(e^{i\theta}\alpha + e^{-i\theta}\bar{\alpha}) \le
\lambda_k(e^{i\theta} A + e^{-i\theta} A^*)$ for all $\theta \in \mathbb{R}$. -/
theorem mem_higherRankNumericalRange_iff_liSze {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k - 1 < Fintype.card n) (A : Matrix n n ℂ) (α : ℂ) :
    α ∈ higherRankNumericalRange k A ↔
      ∀ θ : ℝ,
        (Complex.exp (Complex.I * (θ : ℂ)) * α +
          Complex.exp (-(Complex.I * (θ : ℂ))) * star α).re ≤
          (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩ := by
  constructor
  · intro hα θ
    exact higherRankNumericalRange_subset_liSze_halfspace hk1 hk hα θ
  · intro hα
    let e := Fintype.equivFin n
    let A' := A.submatrix e.symm e.symm
    have hα' : α ∈ liSzeSet k (by simpa using hk) A' := by
      simp only [mem_liSzeSet_iff]
      intro θ
      have heig_eq : (isHermitian_exp_smul_add_conjTranspose A' θ).eigenvalues₀
          ⟨k - 1, by simpa using hk⟩ =
          (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨k - 1, hk⟩ := by
        have hsub := eigenvalues₀_submatrix_equiv e (isHermitian_exp_smul_add_conjTranspose A θ)
          ⟨k - 1, hk⟩
        have hcongr : (isHermitian_exp_smul_add_conjTranspose A' θ).eigenvalues₀
            ⟨k - 1, by simpa using hk⟩ =
            (isHermitian_submatrix_equiv e
              (isHermitian_exp_smul_add_conjTranspose A θ)).eigenvalues₀
              (Fin.cast (Fintype.card_fin (Fintype.card n)).symm ⟨k - 1, hk⟩) := by
          congr 2
        rw [hcongr, hsub]
      rw [heig_eq]
      exact hα θ
    have hrange' := mem_higherRankNumericalRange_of_mem_liSzeSet_fin k hk1 hk A' hα'
    rwa [higherRankNumericalRange_submatrix_equiv e k A] at hrange'

/-- Set equality between `higherRankNumericalRange k A` and `liSzeSet k hk A` for `1 ≤ k` and
`k - 1 < Fintype.card n`. -/
theorem higherRankNumericalRange_eq_liSze {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k - 1 < Fintype.card n) (A : Matrix n n ℂ) :
    higherRankNumericalRange k A = liSzeSet k hk A := by
  ext α
  rw [mem_higherRankNumericalRange_iff_liSze hk1 hk A α, mem_liSzeSet_iff]

end Papers.arxiv_2410_03744
