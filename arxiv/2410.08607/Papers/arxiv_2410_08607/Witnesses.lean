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

public import Papers.arxiv_2410_08607.Convergence
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Concrete Non-Vacuity Witnesses and Case-1 Inductive-Invariant Counterexamples

This module establishes unconditional non-vacuity of all standing assumptions and main results of
`arXiv:2410.08607v1` (`iccFIHT.tex`), together with the two Case-1
inductive-invariant counterexamples explaining why Theorem IV.3 requires the explicit componentwise
initialization basin in addition to `\eqref{main result}`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Parametric i.i.d. Rademacher codebook ensemble and multi-user joint witness**:
   - `rademacherDist`, `rademacherCodebookProb`, `rademacherCodebook`,
     `rademacherDist_isMu0IncoherentDist`, `rademacherCodebook_isIIDMu0Codebook`.
   - `witness_joint_assumptions_consistent`: concrete multi-user ($K = 2, s = 2, n = 3,
     n_1 = n_2 = 2, r = 1$) Hankel system jointly satisfying Assumptions IV.1–IV.2.
2. **End-to-end unconditional non-vacuity of deterministic and high-probability main theorems**:
   - `witness_probabilistic_main_theorems_nonvacuous`: parametric multi-user, multi-subspace
     ($K = 2, s = 2, r = 1$) Rademacher / Hankel family with genuine non-trivial cross-talk
     ($\mathcal{A}^*\mathcal{A} \ne \mathcal{I}$) jointly satisfying all hypotheses of
     `lemma_6_1_tangent_RIP` ($\gamma = 2, \varepsilon = 1/200$),
     `spectralInit_componentwise_high_prob` ($K^2$, $\gamma = 1, \varepsilon = 1/200$),
     `theorem_4_3_high_prob_spectralInit`, `theorem_4_3_high_prob_from_obs`, and
     `theorem_4_3_high_prob_spectralInit_fixed_eps` ($K^3$, $\gamma = 1, \alpha_t = 15/16$) with
     strictly positive probability bounds.
   - `witness_theorem_4_3_unconditional_nonvacuity`: multi-user ($K = 2, s = 2, r = 1$)
     deterministic witness extracting a concrete codebook realization satisfying both
     `HasMu0IncoherentColumns` and `HasTangentRIP` from the positive-probability event of
     `witness_probabilistic_main_theorems_nonvacuous`, and exercising `rgdIter_rank_eq` and
     `theorem_4_3_deterministic_linear_convergence` for all $t \in \mathbb{N}$ with non-trivial
     rank-$1$ initialization $\bm{Z}_0 \ne \bm{Z}_\natural$.
3. **Case-1 inductive-invariant counterexamples (`iccFIHT.tex`, lines 509, 603, 653)**:
   - `counterexample_main_result_not_implies_basin_single_user`: single-user rank-$1$ Hankel
     instance satisfying `\eqref{main result}` at $t = 0$ while strictly violating the
     $\varepsilon / (2\sqrt{K\mu_0 s(1+\varepsilon)})$ relative-error basin.
   - `counterexample_sigma0_sq_not_implies_componentwise_basin_multi_user`: two-user rank-$1$
     Hankel instance with heterogeneous singular values ($\sigma_0 = 2, \sigma_1 = 20$) satisfying
     even the $(\varepsilon^2/4)$-rescaled `\eqref{main result}` bound while strictly violating the
     user-$0$ componentwise basin bound.
-/

public section

namespace Papers.arxiv_2410_08607

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Parametric i.i.d. Rademacher Codebook Ensemble & Multi-User Joint Witness -/

section RademacherEnsemble

/-- Uniform complex Rademacher law on $\{-1, +1\} \subset \mathbb{C}$. -/
private noncomputable def rademacherScalar : MeasureTheory.Measure ℂ :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℂ) +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℂ)

private lemma rademacherScalar_isProb :
    MeasureTheory.IsProbabilityMeasure rademacherScalar := by
  constructor
  simp [rademacherScalar, ENNReal.inv_two_add_inv_two]

private lemma rademacherScalar_integral_id : ∫ z : ℂ, z ∂rademacherScalar = 0 := by
  have h1 : MeasureTheory.Integrable (fun z : ℂ ↦ z)
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℂ)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : MeasureTheory.Integrable (fun z : ℂ ↦ z)
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℂ)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
  rw [rademacherScalar, MeasureTheory.integral_add_measure h1 h2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

private lemma rademacherScalar_integral_mul_star :
    ∫ z : ℂ, z * star z ∂rademacherScalar = 1 := by
  have h1 : MeasureTheory.Integrable (fun z : ℂ ↦ z * star z)
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℂ)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : MeasureTheory.Integrable (fun z : ℂ ↦ z * star z)
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℂ)) :=
    (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
  rw [rademacherScalar, MeasureTheory.integral_add_measure h1 h2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

private lemma rademacherScalar_ae_norm_le_one :
    ∀ᵐ z : ℂ ∂rademacherScalar, ‖z‖ ≤ 1 := by
  rw [MeasureTheory.ae_iff, rademacherScalar]
  simp

/-- Product Rademacher distribution on $\mathbb{C}^s$ with independent uniform $\pm 1$
coordinates. -/
noncomputable def rademacherDist (s : ℕ) : MeasureTheory.Measure (Fin s → ℂ) :=
  MeasureTheory.Measure.pi fun _ : Fin s ↦
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℂ) +
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℂ)

theorem rademacherDist_def (s : ℕ) :
    rademacherDist s = MeasureTheory.Measure.pi fun _ : Fin s ↦
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (1 : ℂ) +
        (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-1 : ℂ) := by rfl

/-- Product probability measure on $(K \times n)$-tuples of independent Rademacher vectors in
$\mathbb{C}^s$. -/
noncomputable def rademacherCodebookProb (K n s : ℕ) :
    MeasureTheory.Measure (Fin K × Fin n → (Fin s → ℂ)) :=
  MeasureTheory.Measure.pi fun _ : Fin K × Fin n ↦ rademacherDist s

theorem rademacherCodebookProb_def (K n s : ℕ) :
    rademacherCodebookProb K n s =
      MeasureTheory.Measure.pi fun _ : Fin K × Fin n ↦ rademacherDist s := by rfl

/-- Random codebook realization mapping $\omega : (\mathrm{Fin}\ K \times \mathrm{Fin}\ n) \to
(\mathrm{Fin}\ s \to \mathbb{C})$ to the $K$-tuple of matrices with entries
$B_k[j, p] = \overline{\omega(k, j)(p)}$, so that `codebookVec (B k) j = ω (k, j)`. -/
def rademacherCodebook (K n s : ℕ) (ω : Fin K × Fin n → (Fin s → ℂ)) :
    Fin K → Matrix (Fin n) (Fin s) ℂ :=
  fun k ↦ Matrix.of fun j p ↦ star (ω (k, j) p)

theorem rademacherCodebook_def (K n s : ℕ) (ω : Fin K × Fin n → (Fin s → ℂ)) :
    rademacherCodebook K n s ω = fun k ↦ Matrix.of fun j p ↦ star (ω (k, j) p) := by rfl

@[simp, grind =]
theorem rademacherCodebook_apply (K n s : ℕ) (ω : Fin K × Fin n → (Fin s → ℂ))
    (k : Fin K) (j : Fin n) (p : Fin s) :
    rademacherCodebook K n s ω k j p = star (ω (k, j) p) := by rfl

/-- The $s$-dimensional product Rademacher law satisfies Assumption IV.1 with $\mu_0 = 1$. -/
theorem rademacherDist_isMu0IncoherentDist (s : ℕ) :
    IsMu0IncoherentDist (rademacherDist s) 1 := by
  have : MeasureTheory.IsProbabilityMeasure rademacherScalar := rademacherScalar_isProb
  have hdist : rademacherDist s = MeasureTheory.Measure.pi (fun _ : Fin s ↦ rademacherScalar) := rfl
  have hprob : MeasureTheory.IsProbabilityMeasure (rademacherDist s) := by
    rw [hdist]; infer_instance
  have hmp : ∀ p : Fin s, MeasureTheory.MeasurePreserving (fun b : Fin s → ℂ ↦ b p)
      (rademacherDist s) rademacherScalar := fun p ↦ by
    rw [hdist]; exact MeasureTheory.measurePreserving_eval (fun _ : Fin s ↦ rademacherScalar) p
  have hmean : ∀ p : Fin s, ∫ b, b p ∂(rademacherDist s) = 0 := fun p ↦ by
    have hmap := MeasureTheory.integral_map (μ := rademacherDist s)
      (measurable_pi_apply p).aemeasurable (f := fun z : ℂ ↦ z) measurable_id.aestronglyMeasurable
    rw [(hmp p).map_eq, rademacherScalar_integral_id] at hmap
    exact hmap.symm
  refine ⟨hprob, zero_le_one, hmean, ?_, ?_⟩
  · intro p q
    by_cases hpq : p = q
    · subst hpq
      have hcont : Continuous (fun z : ℂ ↦ z * star z) := continuous_id.mul continuous_star
      have hmap := MeasureTheory.integral_map (μ := rademacherDist s)
        (measurable_pi_apply p).aemeasurable hcont.aestronglyMeasurable
      rw [(hmp p).map_eq, rademacherScalar_integral_mul_star] at hmap
      simpa using hmap.symm
    · have hind_all : ProbabilityTheory.iIndepFun (fun (i : Fin s) (b : Fin s → ℂ) ↦ b i)
          (rademacherDist s) := by
        rw [hdist]
        exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
      have hind : ProbabilityTheory.IndepFun (fun b : Fin s → ℂ ↦ b p)
          (fun b : Fin s → ℂ ↦ star (b q)) (rademacherDist s) :=
        (hind_all.indepFun hpq).comp measurable_id continuous_star.measurable
      have hX : MeasureTheory.AEStronglyMeasurable (fun b : Fin s → ℂ ↦ b p)
          (rademacherDist s) := (measurable_pi_apply p).aestronglyMeasurable
      have hY : MeasureTheory.AEStronglyMeasurable (fun b : Fin s → ℂ ↦ star (b q))
          (rademacherDist s) :=
        (continuous_star.measurable.comp (measurable_pi_apply q)).aestronglyMeasurable
      rw [hind.integral_fun_mul_eq_mul_integral hX hY, hmean p, zero_mul]
      simp [hpq]
  · rw [Real.sqrt_one, Filter.eventually_all]
    intro p
    have hae : ∀ᵐ z ∂(MeasureTheory.Measure.map (fun b : Fin s → ℂ ↦ b p) (rademacherDist s)),
        ‖z‖ ≤ 1 := by
      rw [(hmp p).map_eq]; exact rademacherScalar_ae_norm_le_one
    exact MeasureTheory.ae_of_ae_map (measurable_pi_apply p).aemeasurable hae

/-- The parametric i.i.d. Rademacher codebook ensemble satisfies `IsIIDMu0Codebook` with
$\mu_0 = 1$ for every choice of $(K, n, s)$. -/
theorem rademacherCodebook_isIIDMu0Codebook (K n s : ℕ) :
    IsIIDMu0Codebook (rademacherCodebookProb K n s) (rademacherCodebook K n s)
      (rademacherDist s) 1 := by
  have hdist := rademacherDist_isMu0IncoherentDist s
  have : MeasureTheory.IsProbabilityMeasure (rademacherDist s) := hdist.isProb
  have hvec : ∀ (k : Fin K) (j : Fin n),
      (fun ω : Fin K × Fin n → (Fin s → ℂ) ↦
        codebookVec (rademacherCodebook K n s ω k) j) = fun ω ↦ ω (k, j) := fun k j ↦ by
    funext ω p
    simp [codebookVec_apply, rademacherCodebook_apply]
  refine ⟨?_, hdist, ?_, ?_, ?_⟩
  · rw [rademacherCodebookProb_def]; infer_instance
  · intro k j
    rw [hvec k j]
    exact measurable_pi_apply (k, j)
  · have hfun : (fun (kj : Fin K × Fin n) (ω : Fin K × Fin n → (Fin s → ℂ)) ↦
        codebookVec (rademacherCodebook K n s ω kj.1) kj.2) = fun kj ω ↦ ω kj := by
      funext kj ω p
      simp [codebookVec_apply, rademacherCodebook_apply]
    rw [hfun, rademacherCodebookProb_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  · intro k j
    rw [hvec k j, rademacherCodebookProb_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin K × Fin n ↦ rademacherDist s)
      (k, j)).map_eq

private lemma rank_le_one_of_isPosCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    {U : Matrix m (Fin 1) ℂ} {σ : Fin 1 → ℝ} {V : Matrix n (Fin 1) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) : Z.rank ≤ 1 := by
  rcases h with ⟨_, _, _, rfl⟩
  calc (U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ).rank
      ≤ (U * Matrix.diagonal (fun i ↦ (σ i : ℂ))).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width _
    _ = 1 := Fintype.card_fin 1

private lemma rank_smul_le_one_of_isPosCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    {U : Matrix m (Fin 1) ℂ} {σ : Fin 1 → ℝ} {V : Matrix n (Fin 1) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) (c : ℂ) : (c • Z).rank ≤ 1 := by
  rcases h with ⟨_, _, _, rfl⟩
  rw [← Matrix.smul_mul]
  calc (c • (U * Matrix.diagonal (fun i ↦ (σ i : ℂ))) * Vᴴ).rank
      ≤ (c • (U * Matrix.diagonal (fun i ↦ (σ i : ℂ)))).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width _
    _ = 1 := Fintype.card_fin 1

private lemma rank_eq_one_of_isPosCompactSVD {m n : Type*} [Fintype m] [Fintype n]
    {U : Matrix m (Fin 1) ℂ} {σ : Fin 1 → ℝ} {V : Matrix n (Fin 1) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) : Z.rank = 1 := by
  open scoped Matrix.Norms.Frobenius in
  have hσ_pos : 0 < minSV σ := minSV_pos h.2.2.1
  exact h.rank_eq_of_frobenius_norm_sub_lt (rank_le_one_of_isPosCompactSVD h)
    (by simpa [sub_self] using hσ_pos)

/-- Concrete multi-user ($K = 2, s = 2, n = 3, n_1 = 2, n_2 = 2, r = 1$) joint non-vacuity witness
showing that the i.i.d. Rademacher codebook ensemble, realization-level $\mu_0$-incoherence on a
non-zero codebook, $1 \le K \mu_0 s$, $\mu_1$-incoherence ($\mu_1 = 3/2$), the vectorized Hankel
subspace constraint, exact rank-$1$ structure, and positivity of $\sigma_0^2$ are jointly
consistent. -/
theorem witness_joint_assumptions_consistent :
    ∃ (B : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ)
      (U : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 1) ℂ)
      (σ : Fin 2 → Fin 1 → ℝ)
      (V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ)
      (Z_nat : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ),
      B ≠ 0 ∧
      IsIIDMu0Codebook (rademacherCodebookProb 2 3 2) (rademacherCodebook 2 3 2)
        (rademacherDist 2) 1 ∧
      HasMu0IncoherentColumns B 1 ∧
      (1 : ℝ) ≤ (2 : ℝ) * 1 * 2 ∧
      HasMu1Incoherence 3 U σ V Z_nat (3 / 2) ∧
      (∀ k : Fin 2, normHankelComplProj (by decide : 2 + 2 = 3 + 1) (Z_nat k) = 0) ∧
      (∀ k : Fin 2, (Z_nat k).rank = 1) ∧
      0 < targetSigma0Sq (fun k ↦ minSV (σ k)) := by
  open scoped Matrix.Norms.Frobenius in
  let hn : 2 + 2 = 3 + 1 := by decide
  let B : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let U : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 1) ℂ :=
    fun k ↦ Matrix.of fun jp _ ↦ if jp.2 = k then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  let σ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 2
  let V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let X_nat : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ :=
    fun k ↦ Matrix.of fun p _ ↦ if p = k then 1 else 0
  let Z_nat : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun k ↦ vecHankelLift hn (X_nat k)
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hSVD : ∀ k : Fin 2, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k) := by
    intro k
    refine ⟨?_, ?_, fun _ ↦ by norm_num, ?_⟩
    · ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type]
      have hinner : ∀ j₁ : Fin 2,
          ∑ p : Fin 2, (U k)ᴴ 0 (j₁, p) * U k (j₁, p) 0 = (2 : ℂ)⁻¹ := fun j₁ ↦ by
        rw [Finset.sum_eq_single k]
        · simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, ite_true,
            Complex.star_def, Complex.conj_ofReal, hinv2]
        · intro p _ hpk
          simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, hpk, ite_false, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [Finset.sum_congr rfl fun j₁ _ ↦ hinner j₁, Fin.sum_univ_two]
      norm_num
    · ext i j
      fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, Fin.sum_univ_two,
        Complex.star_def, Complex.conj_ofReal, hinv2]
      norm_num
    · ext ⟨j₁, p⟩ j₂
      rw [show Z_nat k (j₁, p) j₂ = X_nat k p ⟨j₁.1 + j₂.1, by omega⟩ from
        vecHankelLift_apply hn (X_nat k) (j₁, p) j₂]
      rw [Matrix.mul_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mul_diagonal, Matrix.conjTranspose_apply, X_nat, U, σ, V, Matrix.of_apply,
        Complex.star_def, Complex.conj_ofReal]
      split_ifs with hpk
      · calc (1 : ℂ) = (2 : ℂ) * (2 : ℂ)⁻¹ := by norm_num
          _ = (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
              rw [hinv2]
          _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
      · ring
  have hBne : B ≠ 0 := fun h ↦ by
    have h0 : B 0 0 0 = 0 := by rw [h]; rfl
    simp [B] at h0
  have hMu1 : HasMu1Incoherence 3 U σ V Z_nat (3 / 2) := by
    refine ⟨by norm_num, hSVD, ?_, ?_⟩
    · intro k j
      rw [frobenius_norm_sq_eq_sum]
      have hsum : ∑ p : Fin 2, ∑ q : Fin 1, ‖svdLeftBlock (U k) j p q‖ ^ 2 = (1 / 2 : ℝ) := by
        rw [Finset.sum_eq_single k]
        · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            svdLeftBlock_apply, U, Matrix.of_apply, ite_true, Complex.norm_real, Real.norm_eq_abs,
            abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · intro p _ hpk
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            svdLeftBlock_apply, U, Matrix.of_apply, hpk, ite_false, norm_zero, sq]
          ring
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [hsum]; norm_num
    · intro k ℓ
      simp only [vecL2NormSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V,
        Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  refine ⟨B, U, σ, V, Z_nat, hBne, rademacherCodebook_isIIDMu0Codebook 2 3 2, ?_, by norm_num,
    hMu1, fun k ↦ normHankelComplProj_vecHankelLift (by decide) (by decide) hn (X_nat k),
    fun k ↦ rank_eq_one_of_isPosCompactSVD (hSVD k), ?_⟩
  · refine hasMu0IncoherentColumns_iff.mpr ⟨zero_le_one, fun k j p ↦ ?_⟩
    rw [codebookVec_apply]
    simp [B]
  · simp [targetSigma0Sq_def, minSV_def, σ]

end RademacherEnsemble

/-! ### 2. End-to-End Unconditional Non-Vacuity of Deterministic & High-Probability Main Theorems -/

section MainTheoremWitnesses

open scoped Matrix.Norms.Frobenius

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 4 * x ^ ((1 / 4 : ℝ)) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hsq : (Real.log x) ^ 2 ≤ (4 * x ^ ((1 / 4 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hlog_nn h1 2
  have hpow : (x ^ ((1 / 4 : ℝ))) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
    norm_num
  calc (Real.log x) ^ 2 ≤ 16 * (x ^ ((1 / 4 : ℝ))) ^ 2 := by linarith
    _ = 16 * Real.sqrt x := by rw [hpow]

private lemma log_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 16 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : Real.log x ≤ 4 * x ^ ((1 / 4 : ℝ)) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have h2 : x ^ ((1 / 4 : ℝ)) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  linarith [Real.sqrt_nonneg x]

private lemma twoUser_hankel_hasMu1Incoherence (m : ℕ) (hm : 0 < m) :
    let hn : m + (m + 1) = 2 * m + 1 := by omega
    let X_nat : Fin 2 → Matrix (Fin 2) (Fin (2 * m)) ℂ :=
      fun k ↦ Matrix.of fun p _ ↦ if p = k then 1 else 0
    let Z_nat : Fin 2 → Matrix (Fin m × Fin 2) (Fin (m + 1)) ℂ :=
      fun k ↦ vecHankelLift hn (X_nat k)
    let U : Fin 2 → Matrix (Fin m × Fin 2) (Fin 1) ℂ :=
      fun k ↦ Matrix.of fun jp _ ↦ if jp.2 = k then (((Real.sqrt m)⁻¹ : ℝ) : ℂ) else 0
    let σ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ Real.sqrt ((m : ℝ) * (m + 1))
    let V : Fin 2 → Matrix (Fin (m + 1)) (Fin 1) ℂ :=
      fun _ ↦ Matrix.of fun _ _ ↦ (((Real.sqrt (m + 1))⁻¹ : ℝ) : ℂ)
    HasMu1Incoherence (2 * m) U σ V Z_nat 2 := by
  intro hn X_nat Z_nat U σ V
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hsq_m : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hsq_m1 : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt hm1_pos.le
  have hinv_m : (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, hsq_m]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, fun _ ↦ Real.sqrt_pos.mpr (mul_pos hm_pos hm1_pos), ?_⟩
    · ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type]
      have hinner : ∀ j₁ : Fin m,
          ∑ p : Fin 2, (U k)ᴴ 0 (j₁, p) * U k (j₁, p) 0 = (((m : ℝ)⁻¹ : ℝ) : ℂ) := fun j₁ ↦ by
        rw [Finset.sum_eq_single k]
        · simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, ite_true,
            Complex.star_def, Complex.conj_ofReal, hinv_m]
        · intro p _ hpk
          simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, hpk, ite_false, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [Finset.sum_congr rfl fun j₁ _ ↦ hinner j₁, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hm_pos.ne', Complex.ofReal_one]
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply, Complex.star_def,
        Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Complex.ofReal_mul, ← mul_inv, hsq_m1, ← Complex.ofReal_natCast, Nat.cast_add,
        Nat.cast_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hm1_pos.ne', Complex.ofReal_one]
    · ext ⟨j₁, p⟩ j₂
      rw [show Z_nat k (j₁, p) j₂ = X_nat k p ⟨j₁.1 + j₂.1, by omega⟩ from
        vecHankelLift_apply hn (X_nat k) (j₁, p) j₂]
      rw [Matrix.mul_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mul_diagonal, Matrix.conjTranspose_apply, X_nat, U, σ, V, Matrix.of_apply,
        Complex.star_def, Complex.conj_ofReal]
      split_ifs with hpk
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_mul hm_pos.le]
        have hne1 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hne2 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
        have hreal : (Real.sqrt m)⁻¹ * (Real.sqrt m * Real.sqrt ((m : ℝ) + 1)) *
            (Real.sqrt ((m : ℝ) + 1))⁻¹ = 1 := by
          field_simp [hne1, hne2]
        rw [hreal, Complex.ofReal_one]
      · ring
  · intro k j
    rw [frobenius_norm_sq_eq_sum]
    have hsum : ∑ p : Fin 2, ∑ q : Fin 1, ‖svdLeftBlock (U k) j p q‖ ^ 2 = (m : ℝ)⁻¹ := by
      rw [Finset.sum_eq_single k]
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          svdLeftBlock_apply, U, Matrix.of_apply, ite_true, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hm_pos.le]
      · intro p _ hpk
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          svdLeftBlock_apply, U, Matrix.of_apply, hpk, ite_false, norm_zero, sq]
        ring
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hsum]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hm_pos.ne']
    linarith
  · intro k ℓ
    simp only [vecL2NormSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V,
      Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hm1_pos.le, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos (by linarith)
    have hrhs : (2 : ℝ) * 1 / (2 * (m : ℝ)) = (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
    rwa [hrhs]

private lemma twoUser_hankel_crosstalk (m : ℕ) (hm : 0 < m) :
    let X_nat : Fin 2 → Matrix (Fin 2) (Fin (2 * m)) ℂ :=
      fun k ↦ Matrix.of fun p _ ↦ if p = k then 1 else 0
    ∃ ω : Fin 2 × Fin (2 * m) → (Fin 2 → ℂ),
      jointMeasAdjoint (rademacherCodebook 2 (2 * m) 2 ω)
        (jointMeasOp (rademacherCodebook 2 (2 * m) 2 ω) X_nat) ≠ X_nat := by
  intro X_nat
  refine ⟨fun _ _ ↦ (1 : ℂ), fun heq ↦ ?_⟩
  have h0 := congrFun (congrFun (congrFun heq 0) 1) ⟨0, by omega⟩
  simp [jointMeasAdjoint_apply, measAdjoint_apply, jointMeasOp_apply, measOp_apply, X_nat] at h0

private lemma frobenius_norm_eq_minSV_of_isPosCompactSVD_rank1 {m n : Type*}
    [Fintype m] [Fintype n]
    {U : Matrix m (Fin 1) ℂ} {σ : Fin 1 → ℝ} {V : Matrix n (Fin 1) ℂ} {Z : Matrix m n ℂ}
    (h : IsPosCompactSVD U σ V Z) :
    ‖Z‖ = minSV σ := by
  have hσ_pos : 0 < σ 0 := h.2.2.1 0
  have hmin : minSV σ = σ 0 := by simp [minSV_def]
  rw [hmin]
  refine (sq_eq_sq₀ (norm_nonneg Z) hσ_pos.le).mp ?_
  have hC : ((‖Z‖ ^ 2 : ℝ) : ℂ) = ((σ 0 ^ 2 : ℝ) : ℂ) := by
    rw [← frobInner_self_eq_frobenius_norm_sq, frobInner_def, h.2.2.2]
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
    have h1 : (U * D * Vᴴ)ᴴ * (U * D * Vᴴ) = V * (Dᴴ * D) * Vᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, h.1, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_cycle, h.2.1, Matrix.one_mul, Matrix.trace]
    simp [D, sq]
  exact Complex.ofReal_injective hC

/-- **End-to-end unconditional non-vacuity of the probabilistic main theorems (`K = 2, s = 2,
r = 1`)**: there exist explicit dimensions $n_1, n_2, n$ and a multi-user, multi-subspace rank-$1$
Hankel ground truth $\bm{Z}_\natural = (\mathcal{H}(\bm{X}_{0,\natural}),
\mathcal{H}(\bm{X}_{1,\natural}))$ under the i.i.d. Rademacher codebook ensemble with genuine
non-trivial cross-talk ($\mathcal{A}^*\mathcal{A} \ne \mathcal{I}$) and condition number
$\kappa = 1$, such that all hypotheses of `lemma_6_1_tangent_RIP` ($\gamma = 2, \varepsilon =
1/200$), `spectralInit_componentwise_high_prob` ($K^2$, $\gamma = 1, \varepsilon = 1/200$),
`theorem_4_3_high_prob_spectralInit`, `theorem_4_3_high_prob_from_obs`, and
`theorem_4_3_high_prob_spectralInit_fixed_eps` ($K^3$, $\gamma = 1, \alpha_t = 15/16$) are jointly
satisfied and yield strictly positive probability bounds. -/
theorem witness_probabilistic_main_theorems_nonvacuous :
    ∃ (n₁ n₂ n : ℕ) (hn : n₁ + n₂ = n + 1),
      0 < n₁ ∧ 0 < n₂ ∧ 2 ≤ 2 * n ∧
      ∃ (X_nat : Fin 2 → Matrix (Fin 2) (Fin n) ℂ)
        (U : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin 1) ℂ)
        (σ : Fin 2 → Fin 1 → ℝ)
        (V : Fin 2 → Matrix (Fin n₂) (Fin 1) ℂ)
        (Z_nat : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin n₂) ℂ),
        (Z_nat = fun k ↦ vecHankelLift hn (X_nat k)) ∧
        IsIIDMu0Codebook (rademacherCodebookProb 2 n 2) (rademacherCodebook 2 n 2)
          (rademacherDist 2) 1 ∧
        HasMu1Incoherence n U σ V Z_nat 2 ∧
        targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k)) = 1 ∧
        (∀ k : Fin 2, normHankelComplProj hn (Z_nat k) = 0) ∧
        (∃ ω : Fin 2 × Fin n → (Fin 2 → ℂ),
          jointMeasAdjoint (rademacherCodebook 2 n 2 ω)
            (jointMeasOp (rademacherCodebook 2 n 2 ω) X_nat) ≠ X_nat) ∧
        0 < 1 - ((2 * n : ℝ)) ^ (-(2 : ℝ) + 1) ∧
        (rademacherCodebookProb 2 n 2).real
          {ω | HasMu0IncoherentColumns (rademacherCodebook 2 n 2 ω) 1 ∧
            HasTangentRIP hn (rademacherCodebook 2 n 2 ω) Z_nat (1 / 200)} ≥
          1 - ((2 * n : ℝ)) ^ (-(2 : ℝ) + 1) ∧
        0 < 1 - ((2 * n : ℝ)) ^ (-(1 : ℝ)) ∧
        (rademacherCodebookProb 2 n 2).real
          {ω | (∀ k : Fin 2, (spectralInit hn (rademacherCodebook 2 n 2 ω) Z_nat 1 k).rank ≤ 1) ∧
            (∀ k : Fin 2, ‖spectralInit hn (rademacherCodebook 2 n 2 ω) Z_nat 1 k - Z_nat k‖ /
              minSV (σ k) ≤
                (1 / 200 : ℝ) / (2 * Real.sqrt ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)))) ∧
            (∑ k : Fin 2, ‖spectralInit hn (rademacherCodebook 2 n 2 ω) Z_nat 1 k - Z_nat k‖ ^ 2) ≤
              (∑ k : Fin 2, minSV (σ k) ^ 2) / ((2 : ℝ) * 1 * 2 * (1 + 1 / 200))} ≥
          1 - ((2 * n : ℝ)) ^ (-(1 : ℝ)) ∧
        (rademacherCodebookProb 2 n 2).real
          {ω | ∀ t : ℕ, (∑ k : Fin 2,
            ‖rgdIter hn (rademacherCodebook 2 n 2 ω) Z_nat 1 (fun _ ↦ (15 / 16 : ℝ))
              (fun k ↦ spectralInit hn (rademacherCodebook 2 n 2 ω) Z_nat 1 k) t k -
              Z_nat k‖ ^ 2) ≤
            (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) /
              ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)))} ≥
          1 - ((2 * n : ℝ)) ^ (-(1 : ℝ)) ∧
        (rademacherCodebookProb 2 n 2).real
          {ω | ∀ t : ℕ, (∑ k : Fin 2,
            ‖rgdIter hn (rademacherCodebook 2 n 2 ω) (fun k ↦ vecHankelLift hn (X_nat k)) 1
              (fun _ ↦ (15 / 16 : ℝ))
              (spectralInitFromObs hn (rademacherCodebook 2 n 2 ω) 1
                (jointMeasOp (rademacherCodebook 2 n 2 ω) X_nat)) t k -
              vecHankelLift hn (X_nat k)‖ ^ 2) ≤
            (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) /
              ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)))} ≥
          1 - ((2 * n : ℝ)) ^ (-(1 : ℝ)) := by
  have heps : ((1 / 200 : ℝ)) ^ (-2 : ℝ) = 40000 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  let C₁ : ℝ := tangentRIPConst 2 * 40000 * 2 ^ 2 * 1 * 2 * 2 * 1
  let C₂ : ℝ := spectralInitConst 1 * 40000 * 2 ^ 2 * 2 ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * 2
  let C₃ : ℝ := theorem43UncondConst 1 * 40000 * 2 ^ 3 * 2 ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * 2
  let C : ℝ := max C₁ (max C₂ C₃)
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    have := tangentRIPConst_pos 2
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ (max C₂ C₃))
  let m : ℕ := max 1 (Nat.ceil ((32 * C) ^ 2))
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let n₁ : ℕ := m
  let n₂ : ℕ := m + 1
  let n : ℕ := 2 * m
  have hn : n₁ + n₂ = n + 1 := by omega
  have hn₁ : 0 < n₁ := hm
  have hn₂ : 0 < n₂ := Nat.succ_pos m
  have hsn : 2 ≤ 2 * n := by omega
  let X_nat : Fin 2 → Matrix (Fin 2) (Fin n) ℂ :=
    fun k ↦ Matrix.of fun p _ ↦ if p = k then 1 else 0
  let Z_nat : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin n₂) ℂ := fun k ↦ vecHankelLift hn (X_nat k)
  let U : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin 1) ℂ :=
    fun k ↦ Matrix.of fun jp _ ↦ if jp.2 = k then (((Real.sqrt m)⁻¹ : ℝ) : ℂ) else 0
  let σ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ Real.sqrt ((m : ℝ) * (m + 1))
  let V : Fin 2 → Matrix (Fin n₂) (Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (((Real.sqrt (m + 1))⁻¹ : ℝ) : ℂ)
  have hCode := rademacherCodebook_isIIDMu0Codebook 2 n 2
  have hMu1 : HasMu1Incoherence n U σ V Z_nat 2 := twoUser_hankel_hasMu1Incoherence m hm
  have hZnat : ∀ k : Fin 2, normHankelComplProj hn (Z_nat k) = 0 :=
    fun k ↦ normHankelComplProj_vecHankelLift hn₁ hn₂ hn (X_nat k)
  have hCross := twoUser_hankel_crosstalk m hm
  have hκ : targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k)) = 1 := by
    have hpos : 0 < Real.sqrt ((m : ℝ) * (m + 1)) :=
      Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (by positivity))
    rw [targetConditionNumber_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ maxSV (σ k)) =
        Real.sqrt ((m : ℝ) * (m + 1)) := by
      simp [maxSV_def, σ]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ minSV (σ k)) =
        Real.sqrt ((m : ℝ) * (m + 1)) := by
      simp [minSV_def, σ]
    rw [hsup, hinf, div_self hpos.ne']
  have hn_ge_sq : (32 * C) ^ 2 ≤ (n : ℝ) := by
    have h1 : (32 * C) ^ 2 ≤ (Nat.ceil ((32 * C) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((32 * C) ^ 2) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((32 * C) ^ 2)))
    have h3 : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hsqrt_ge : 32 * C ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 32 * C)]
    exact Real.sqrt_le_sqrt hn_ge_sq
  have hn_ge_C_sqrt : 32 * C * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    calc 32 * C * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hC_sqrt2n : C * (16 * Real.sqrt (2 * (n : ℝ))) ≤ (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h1 : Real.sqrt 2 * Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
    nlinarith
  have hSamples_RIP : (n : ℝ) ≥ tangentRIPConst 2 * (1 / 200 : ℝ) ^ (-2 : ℝ) * (2 : ℕ) ^ 2 *
      1 * (2 : ℕ) * 2 * (1 : ℕ) * Real.log ((2 : ℕ) * n) := by
    rw [heps]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    calc C₁ * Real.log (2 * (n : ℝ))
        ≤ C * Real.log (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ (max C₂ C₃)) (Real.log_nonneg (by linarith))
      _ ≤ C * (16 * Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_le_sixteen_sqrt (by linarith)) hC_pos.le
      _ ≤ (n : ℝ) := hC_sqrt2n
  have hSamples_init : (n : ℝ) ≥ spectralInitConst 1 * (1 / 200 : ℝ) ^ (-2 : ℝ) * (2 : ℕ) ^ 2 *
      (2 : ℕ) ^ 2 * (1 : ℕ) ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ maxSV (σ k)) /
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ minSV (σ k))) ^ 2 *
      1 ^ 2 * 2 * Real.log ((2 : ℕ) * n) := by
    rw [heps, ← targetConditionNumber_def, hκ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    calc C₂ * Real.log (2 * (n : ℝ))
        ≤ C * Real.log (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right C₁ (max C₂ C₃)))
            (Real.log_nonneg (by linarith))
      _ ≤ C * (16 * Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_le_sixteen_sqrt (by linarith)) hC_pos.le
      _ ≤ (n : ℝ) := hC_sqrt2n
  have hSamples_43 : (n : ℝ) ≥ theorem43UncondConst 1 * (1 / 200 : ℝ) ^ (-2 : ℝ) * (2 : ℕ) ^ 3 *
      (2 : ℕ) ^ 2 * (1 : ℕ) ^ 2 *
      (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      1 ^ 2 * 2 * (Real.log ((2 : ℕ) * n)) ^ 2 := by
    rw [heps, hκ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    calc C₃ * (Real.log (2 * (n : ℝ))) ^ 2
        ≤ C * (Real.log (2 * (n : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right C₁ (max C₂ C₃)))
            (sq_nonneg _)
      _ ≤ C * (16 * Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_sq_le_sixteen_sqrt (by linarith)) hC_pos.le
      _ ≤ (n : ℝ) := hC_sqrt2n
  have hSamples_43_fixed : (n : ℝ) ≥ 40000 * theorem43UncondConst 1 * (2 : ℕ) ^ 3 *
      (2 : ℕ) ^ 2 * (1 : ℕ) ^ 2 *
      (targetConditionNumber (fun k ↦ maxSV (σ k)) (fun k ↦ minSV (σ k))) ^ 2 *
      1 ^ 2 * 2 * (Real.log ((2 : ℕ) * n)) ^ 2 := by
    rw [heps] at hSamples_43
    linarith
  have hinv_lt : ((2 * n : ℝ)) ^ (-(1 : ℝ)) < 1 := by
    rw [Real.rpow_neg_one]
    exact inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hprob1 : 0 < 1 - ((2 * n : ℝ)) ^ (-(2 : ℝ) + 1) := by
    rw [show -(2 : ℝ) + 1 = -(1 : ℝ) by norm_num]; linarith
  have hprob2 : 0 < 1 - ((2 * n : ℝ)) ^ (-(1 : ℝ)) := by linarith
  have hRIP := lemma_6_1_tangent_RIP (rademacherCodebookProb 2 n 2) hn₁ hn₂ hn hsn hCode hMu1
    (by norm_num) (by norm_num) 2 hSamples_RIP
  have hInit := spectralInit_componentwise_high_prob (rademacherCodebookProb 2 n 2) hn₁ hn₂ hn hsn
    hCode hMu1 hZnat (by norm_num) (by norm_num) 1 hSamples_init
  have h43_fixed := theorem_4_3_high_prob_spectralInit_fixed_eps (rademacherCodebookProb 2 n 2)
    hn₁ hn₂ hn hsn hCode hMu1 hZnat (fun _ ↦ 15 / 16) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    1 hSamples_43_fixed
  have h43_obs := theorem_4_3_high_prob_from_obs (rademacherCodebookProb 2 n 2) hn₁ hn₂ hn hsn
    hCode hMu1 (fun _ ↦ 15 / 16) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by norm_num) (le_refl _) 1 hSamples_43
  refine ⟨n₁, n₂, n, hn, hn₁, hn₂, hsn, X_nat, U, σ, V, Z_nat, rfl, hCode, hMu1, hκ, hZnat,
    hCross, hprob1, ?_, hprob2, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hRIP
  · simpa only [Nat.cast_ofNat] using hInit
  · simpa only [Nat.cast_ofNat] using h43_fixed
  · simpa only [Nat.cast_ofNat] using h43_obs

/-- **Unconditional end-to-end non-vacuity of deterministic Theorem IV.3 and exact rank
preservation (`K = 2, s = 2, r = 1`)**: extracting a concrete codebook realization $\bm{B}$
satisfying both `HasMu0IncoherentColumns` and `HasTangentRIP` from the positive-probability event
of `witness_probabilistic_main_theorems_nonvacuous`, together with the non-trivial rank-$1$
initialization $\bm{Z}_0 = (1 + 10^{-4}) \bm{Z}_\natural \ne \bm{Z}_\natural$, every RGD iterate
maintains exact rank $1$ for both users and satisfies the linear contraction bound
`\eqref{main result}` for all $t \in \mathbb{N}$. -/
theorem witness_theorem_4_3_unconditional_nonvacuity :
    ∃ (n₁ n₂ n : ℕ) (hn : n₁ + n₂ = n + 1)
      (B : Fin 2 → Matrix (Fin n) (Fin 2) ℂ)
      (U : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin 1) ℂ)
      (σ : Fin 2 → Fin 1 → ℝ)
      (V : Fin 2 → Matrix (Fin n₂) (Fin 1) ℂ)
      (Z_nat Z₀ : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin n₂) ℂ),
      HasMu0IncoherentColumns B 1 ∧
      HasTangentRIP hn B Z_nat (1 / 200) ∧
      HasMu1Incoherence n U σ V Z_nat 2 ∧
      (∀ k : Fin 2, normHankelComplProj hn (Z_nat k) = 0) ∧
      Z₀ ≠ Z_nat ∧
      (∀ t : ℕ, ∀ k : Fin 2,
        (rgdIter hn B Z_nat 1 (fun _ ↦ (15 / 16 : ℝ)) Z₀ t k).rank = 1) ∧
      (∀ t : ℕ,
        (∑ k : Fin 2,
          ‖rgdIter hn B Z_nat 1 (fun _ ↦ (15 / 16 : ℝ)) Z₀ t k - Z_nat k‖ ^ 2) ≤
          (1 / (2 : ℝ) ^ t) * (targetSigma0Sq (fun k ↦ minSV (σ k)) /
            ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)))) := by
  obtain ⟨n₁, n₂, n, hn, hn₁, hn₂, _, _, U, σ, V, Z_nat, _, _, hMu1, hκ, hZnat, _, hprob1,
    hRIP_prob, _, _, _, _⟩ := witness_probabilistic_main_theorems_nonvacuous
  have hS_pos : 0 < (rademacherCodebookProb 2 n 2).real
      {ω | HasMu0IncoherentColumns (rademacherCodebook 2 n 2 ω) 1 ∧
        HasTangentRIP hn (rademacherCodebook 2 n 2 ω) Z_nat (1 / 200)} :=
    lt_of_lt_of_le hprob1 hRIP_prob
  have hS_ne : {ω | HasMu0IncoherentColumns (rademacherCodebook 2 n 2 ω) 1 ∧
      HasTangentRIP hn (rademacherCodebook 2 n 2 ω) Z_nat (1 / 200)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, MeasureTheory.measureReal_empty] at hS_pos
    exact lt_irrefl 0 hS_pos
  obtain ⟨ω₀, hB₀, hRIP₀⟩ := hS_ne
  let B : Fin 2 → Matrix (Fin n) (Fin 2) ℂ := rademacherCodebook 2 n 2 ω₀
  let Z₀ : Fin 2 → Matrix (Fin n₁ × Fin 2) (Fin n₂) ℂ :=
    fun k ↦ ((10001 / 10000 : ℝ) : ℂ) • Z_nat k
  have hmin_pos : ∀ k : Fin 2, 0 < minSV (σ k) := fun k ↦ minSV_pos (hMu1.isSVD k).2.2.1
  have hmin_eq : ∀ k : Fin 2, minSV (σ k) = minSV (σ 0) := by
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ minSV (σ k)) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hmin_pos k
    have hsup_eq_inf : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ maxSV (σ k)) =
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 2 ↦ minSV (σ k)) := by
      rw [targetConditionNumber_def, div_eq_one_iff_eq hinf_pos.ne'] at hκ
      exact hκ
    have hmax_eq_min : ∀ k : Fin 2, maxSV (σ k) = minSV (σ k) := fun k ↦ by
      simp [maxSV_def, minSV_def]
    have hall : ∀ k : Fin 2,
        minSV (σ k) = Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 2 ↦ minSV (σ l)) := by
      intro k
      have h1 : Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 2 ↦ minSV (σ l)) ≤
          minSV (σ k) := Finset.inf'_le _ (Finset.mem_univ k)
      have h2 : minSV (σ k) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 2 ↦ maxSV (σ l)) := by
        rw [← hmax_eq_min k]
        exact Finset.le_sup' (f := fun l : Fin 2 ↦ maxSV (σ l)) (Finset.mem_univ k)
      linarith
    intro k
    rw [hall k, hall 0]
  have hnorm_Znat : ∀ k : Fin 2, ‖Z_nat k‖ = minSV (σ 0) := fun k ↦ by
    rw [frobenius_norm_eq_minSV_of_isPosCompactSVD_rank1 (hMu1.isSVD k), hmin_eq k]
  have hdiff : ∀ k : Fin 2, ‖Z₀ k - Z_nat k‖ = (1 / 10000 : ℝ) * minSV (σ 0) := fun k ↦ by
    have hsub : Z₀ k - Z_nat k = ((1 / 10000 : ℝ) : ℂ) • Z_nat k := by
      ext jp j₂
      simp only [Matrix.sub_apply, Matrix.smul_apply, Z₀, smul_eq_mul]
      push_cast
      ring
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hnorm_Znat k]
  have hne : Z₀ ≠ Z_nat := fun h ↦ by
    have h0 : ‖Z₀ 0 - Z_nat 0‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hdiff 0] at h0
    have hpos : 0 < (1 / 10000 : ℝ) * minSV (σ 0) := mul_pos (by norm_num) (hmin_pos 0)
    linarith
  have hrank₀ : ∀ k : Fin 2, (Z₀ k).rank ≤ 1 := fun k ↦
    rank_smul_le_one_of_isPosCompactSVD (hMu1.isSVD k) _
  have hprodSq : prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) =
      2 * ((1 / 10000 : ℝ) * minSV (σ 0)) ^ 2 := by
    simp only [prodFrobNormSq_def, Fin.sum_univ_two, hdiff]
    ring
  have hprod : prodFrobNorm (fun k ↦ Z₀ k - Z_nat k) =
      Real.sqrt 2 * ((1 / 10000 : ℝ) * minSV (σ 0)) := by
    rw [prodFrobNorm_def, hprodSq, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_nonneg (by norm_num) (hmin_pos 0).le)]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_den : Real.sqrt ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinit_basin : ∀ k : Fin 2, prodFrobNorm (fun l ↦ Z₀ l - Z_nat l) / minSV (σ k) ≤
      (1 / 200 : ℝ) / (2 * Real.sqrt ((2 : ℕ) * 1 * (2 : ℕ) * (1 + 1 / 200))) := fun k ↦ by
    simp only [Nat.cast_ofNat]
    rw [hprod, hmin_eq k,
      show Real.sqrt 2 * ((1 / 10000 : ℝ) * minSV (σ 0)) / minSV (σ 0) =
        Real.sqrt 2 / 10000 by field_simp [(hmin_pos 0).ne']]
    have hden_pos : 0 < 2 * Real.sqrt ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  have hinit_main : prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) ≤
      targetSigma0Sq (fun k ↦ minSV (σ k)) / ((2 : ℕ) * 1 * (2 : ℕ) * (1 + 1 / 200)) := by
    simp only [Nat.cast_ofNat]
    rw [hprodSq, targetSigma0Sq_def, Fin.sum_univ_two, hmin_eq 0, hmin_eq 1, mul_pow,
      le_div_iff₀ (by norm_num)]
    have hsq_pos : 0 ≤ (minSV (σ 0)) ^ 2 := sq_nonneg _
    have hnum : 2 * (1 / 10000 : ℝ) ^ 2 * ((2 : ℝ) * 1 * 2 * (1 + 1 / 200)) ≤ 2 := by norm_num
    nlinarith
  refine ⟨n₁, n₂, n, hn, B, U, σ, V, Z_nat, Z₀, hB₀, hRIP₀, hMu1, hZnat, hne, ?_, ?_⟩
  · intro t k
    exact rgdIter_rank_eq hn₁ hn₂ hn hB₀ (by norm_num) hMu1.isSVD hZnat
      (fun _ ↦ 15 / 16) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hRIP₀ (le_refl _)
      hrank₀ hinit_basin t k
  · intro t
    simpa only [Nat.cast_ofNat] using
      theorem_4_3_deterministic_linear_convergence hn₁ hn₂ hn hB₀ (by norm_num) hMu1.isSVD hZnat
        (fun _ ↦ 15 / 16) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hRIP₀ (le_refl _)
        hrank₀ hinit_basin hinit_main t

end MainTheoremWitnesses

/-! ### 3. Case-1 Inductive-Invariant Counterexamples (`iccFIHT.tex`, lines 509, 603, 653) -/

section Counterexamples

open scoped Matrix.Norms.Frobenius

private def witnessUnitZnat : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

private lemma witnessUnitZnat_isPosCompactSVD (k : Fin 1) :
    IsPosCompactSVD
      (Matrix.of fun (_ : Fin 2 × Fin 1) (_ : Fin 1) ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      (fun _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      (witnessUnitZnat k) := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, ?_, fun _ ↦ by norm_num, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Complex.star_def, Complex.conj_ofReal, hinv2]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, Complex.star_def,
      Complex.conj_ofReal, hinv2]
    norm_num
  · ext ⟨j₁, p⟩ j₂
    rw [Matrix.mul_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mul_diagonal, witnessUnitZnat, Matrix.of_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal]
    calc (1 : ℂ) = (2 : ℂ) * (2 : ℂ)⁻¹ := by norm_num
      _ = (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by rw [hinv2]
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring

private lemma witnessUnitZnat_frobenius_norm (k : Fin 1) :
    ‖witnessUnitZnat k‖ = 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [frobenius_norm_sq_eq_sum]
  simp only [witnessUnitZnat, Matrix.of_apply, norm_one, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **Case-1 single-user counterexample (`iccFIHT.tex`, lines 509, 603, 653)**: for $K = 1, s = 1,
r = 1, n = 3, n_1 = n_2 = 2, \mu_0 = 1, \varepsilon = 1/200$, there exists an explicit rank-$1$
Hankel ground truth $\bm{Z}_\natural$ ($\sigma_{\min} = 2$) and rank-$1$ initialization $\bm{Z}_0$
satisfying `\eqref{main result}` at $t = 0$ yet strictly violating the relative-error basin
$\|\bm{Z}_0 - \bm{Z}_\natural\|_{\mathsf{F}} / \sigma_{\min} \le
\varepsilon / (2\sqrt{K \mu_0 s (1 + \varepsilon)})$. -/
theorem counterexample_main_result_not_implies_basin_single_user :
    ∃ (U : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 1) ℂ)
      (σ : Fin 1 → Fin 1 → ℝ)
      (V : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ)
      (Z_nat Z₀ : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ),
      (∀ k : Fin 1, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k)) ∧
      (∀ k : Fin 1, normHankelComplProj (by decide : 2 + 2 = 3 + 1) (Z_nat k) = 0) ∧
      (∀ k : Fin 1, (Z₀ k).rank ≤ 1) ∧
      prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) ≤
        targetSigma0Sq (fun k ↦ minSV (σ k)) / ((1 : ℝ) * 1 * 1 * (1 + 1 / 200)) ∧
      ¬ (‖Z₀ 0 - Z_nat 0‖ / minSV (σ 0) ≤
        (1 / 200 : ℝ) / (2 * Real.sqrt ((1 : ℝ) * 1 * 1 * (1 + 1 / 200)))) := by
  let hn : 2 + 2 = 3 + 1 := by decide
  let U : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let σ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
  let V : Fin 1 → Matrix (Fin 2) (Fin 1) ℂ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let Z_nat : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ := witnessUnitZnat
  let Z₀ : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun k ↦ ((1 / 2 : ℝ) : ℂ) • Z_nat k
  have hSVD : ∀ k : Fin 1, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k) :=
    witnessUnitZnat_isPosCompactSVD
  have hZnat : ∀ k : Fin 1, normHankelComplProj hn (Z_nat k) = 0 := fun k ↦ by
    have hlift : Z_nat k = vecHankelLift hn (Matrix.of fun _ _ ↦ 1) := by
      ext ⟨j₁, p⟩ j₂; rw [vecHankelLift_apply]; rfl
    rw [hlift]
    exact normHankelComplProj_vecHankelLift (by decide) (by decide) hn _
  have hrank₀ : ∀ k : Fin 1, (Z₀ k).rank ≤ 1 := fun k ↦
    rank_smul_le_one_of_isPosCompactSVD (hSVD k) _
  have hdiff : ∀ k : Fin 1, ‖Z₀ k - Z_nat k‖ = 1 := fun k ↦ by
    have hsub : Z₀ k - Z_nat k = ((-1 / 2 : ℝ) : ℂ) • witnessUnitZnat k := by
      ext ⟨j₁, p⟩ j₂
      simp only [Matrix.sub_apply, Matrix.smul_apply, Z₀, Z_nat, witnessUnitZnat,
        Matrix.of_apply, smul_eq_mul]
      norm_num
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), witnessUnitZnat_frobenius_norm k]
    norm_num
  refine ⟨U, σ, V, Z_nat, Z₀, hSVD, hZnat, hrank₀, ?_, ?_⟩
  · rw [show prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) = 1 by simp [prodFrobNormSq_def, hdiff],
      show targetSigma0Sq (fun k ↦ minSV (σ k)) = 4 by
        simp [targetSigma0Sq_def, minSV_def, σ]; norm_num]
    norm_num
  · rw [hdiff 0, show minSV (σ 0) = 2 by simp [minSV_def, σ]]
    intro hle
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((1 : ℝ) * 1 * 1 * (1 + 1 / 200)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrhs_le : (1 / 200 : ℝ) / (2 * Real.sqrt ((1 : ℝ) * 1 * 1 * (1 + 1 / 200))) ≤ 1 / 400 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- **Case-1 multi-user counterexample (`iccFIHT.tex`, lines 509, 603, 653)**: on a two-user
($K = 2, s = 1, r = 1, n = 3, n_1 = n_2 = 2, \mu_0 = 1, \varepsilon = 1/200$) rank-$1$ Hankel
system with heterogeneous singular values ($\sigma_0 = 2, \sigma_1 = 20$), there exists an explicit
rank-$1$ tuple $\bm{Z}_0$ satisfying even the $(\varepsilon^2 / 4)$-rescaled `\eqref{main result}`
global bound while strictly violating the componentwise basin bound for user $0$. -/
theorem counterexample_sigma0_sq_not_implies_componentwise_basin_multi_user :
    ∃ (U : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 1) ℂ)
      (σ : Fin 2 → Fin 1 → ℝ)
      (V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ)
      (Z_nat Z₀ : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ),
      (∀ k : Fin 2, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k)) ∧
      (∀ k : Fin 2, normHankelComplProj (by decide : 2 + 2 = 3 + 1) (Z_nat k) = 0) ∧
      (∀ k : Fin 2, (Z₀ k).rank ≤ 1) ∧
      σ 0 0 = 2 ∧ σ 1 0 = 20 ∧
      prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) ≤
        ((1 / 200 : ℝ) ^ 2 / 4) *
          (targetSigma0Sq (fun k ↦ minSV (σ k)) / ((2 : ℝ) * 1 * 1 * (1 + 1 / 200))) ∧
      ¬ (‖Z₀ 0 - Z_nat 0‖ / minSV (σ 0) ≤
        (1 / 200 : ℝ) / (2 * Real.sqrt ((2 : ℝ) * 1 * 1 * (1 + 1 / 200)))) := by
  let hn : 2 + 2 = 3 + 1 := by decide
  let U0 : Matrix (Fin 2 × Fin 1) (Fin 1) ℂ :=
    Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let V0 : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun _ _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let U : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 1) ℂ := fun _ ↦ U0
  let σ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 2 else 20
  let V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ V0
  let Z_nat : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun k ↦ if k = 0 then witnessUnitZnat 0 else (10 : ℂ) • witnessUnitZnat 0
  let Z₀ : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
    fun k ↦ if k = 0 then ((101 / 100 : ℝ) : ℂ) • witnessUnitZnat 0 else Z_nat 1
  have hSVD0 : IsPosCompactSVD U0 (fun _ ↦ 2) V0 (witnessUnitZnat 0) :=
    witnessUnitZnat_isPosCompactSVD 0
  have hSVD : ∀ k : Fin 2, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k) := by
    intro k
    fin_cases k
    · simpa [U, σ, V, Z_nat] using hSVD0
    · refine ⟨hSVD0.1, hSVD0.2.1, fun _ ↦ by simp [σ], ?_⟩
      change (10 : ℂ) • witnessUnitZnat 0 =
        U0 * Matrix.diagonal (fun _ : Fin 1 ↦ ((20 : ℝ) : ℂ)) * V0ᴴ
      have hdiag : Matrix.diagonal (fun _ : Fin 1 ↦ ((20 : ℝ) : ℂ)) =
          (10 : ℂ) • Matrix.diagonal (fun _ : Fin 1 ↦ ((2 : ℝ) : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp; norm_num
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← hSVD0.2.2.2]
  have hZnat : ∀ k : Fin 2, normHankelComplProj hn (Z_nat k) = 0 := fun k ↦ by
    have hlift : Z_nat k = vecHankelLift hn (Matrix.of fun _ _ ↦ if k = 0 then 1 else 10) := by
      ext ⟨j₁, p⟩ j₂
      rw [vecHankelLift_apply]
      fin_cases k <;> simp [Z_nat, witnessUnitZnat]
    rw [hlift]
    exact normHankelComplProj_vecHankelLift (by decide) (by decide) hn _
  have hrank₀ : ∀ k : Fin 2, (Z₀ k).rank ≤ 1 := fun k ↦ by
    fin_cases k
    · exact rank_smul_le_one_of_isPosCompactSVD hSVD0 _
    · simpa [Z₀] using rank_le_one_of_isPosCompactSVD (hSVD 1)
  have hdiff0 : ‖Z₀ 0 - Z_nat 0‖ = 1 / 50 := by
    have hsub : Z₀ 0 - Z_nat 0 = ((1 / 100 : ℝ) : ℂ) • witnessUnitZnat 0 := by
      ext ⟨j₁, p⟩ j₂
      simp only [Matrix.sub_apply, Matrix.smul_apply, Z₀, Z_nat, witnessUnitZnat,
        Matrix.of_apply, ite_true, smul_eq_mul]
      norm_num
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      witnessUnitZnat_frobenius_norm 0]
    norm_num
  have hdiff1 : ‖Z₀ 1 - Z_nat 1‖ = 0 := by simp [Z₀]
  refine ⟨U, σ, V, Z_nat, Z₀, hSVD, hZnat, hrank₀, by simp [σ], by simp [σ], ?_, ?_⟩
  · have hsq : prodFrobNormSq (fun k ↦ Z₀ k - Z_nat k) = (1 / 50 : ℝ) ^ 2 := by
      simp [prodFrobNormSq_def, Fin.sum_univ_two, hdiff0, hdiff1]
    have hsig : targetSigma0Sq (fun k ↦ minSV (σ k)) = 404 := by
      simp [targetSigma0Sq_def, Fin.sum_univ_two, minSV_def, σ]
      norm_num
    rw [hsq, hsig]
    norm_num
  · rw [hdiff0, show minSV (σ 0) = 2 by simp [minSV_def, σ]]
    intro hle
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) * 1 * 1 * (1 + 1 / 200)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrhs_le : (1 / 200 : ℝ) / (2 * Real.sqrt ((2 : ℝ) * 1 * 1 * (1 + 1 / 200))) ≤ 1 / 400 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

end Counterexamples

end Papers.arxiv_2410_08607
