module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Deren Han, Cuixia Li, "A class
   of maximum-based iteration methods for the generalized absolute value equation",
   arXiv:2404.11822, https://arxiv.org/abs/2404.11822v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2404_11822.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convergence Theory of the Maximum-Based Iteration Method

Modulus matrices $f_\Omega = |(A + B + \Omega)^{-1}\Omega|$ and
$g_\Omega = 2|(A + B + \Omega)^{-1}B|$, exact error recurrence, componentwise modulus contraction,
spectral-radius convergence criterion $\rho(f_\Omega + g_\Omega) < 1$, Euclidean $2$-norm
contraction criterion $\|(A + B + \Omega)^{-1}\|_2(\|\Omega\|_2 + 2\|B\|_2) < 1$, Banach
perturbation criterion $\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$, symmetric positive
definite $A + B$ criterion $2\|B\|_2 < \mu_{\min}(A + B)$ for $\Omega = \omega I$, and
$H_+$-matrix criterion when $\langle A + B \rangle - 2|B|$ is a nonsingular $M$-matrix.

## Main declarations

* `Papers.arxiv_2404_11822.fOmega`, `Papers.arxiv_2404_11822.gOmega`: the entrywise nonnegative
  modulus matrices $f_\Omega = |(A + B + \Omega)^{-1}\Omega|$ and
  $g_\Omega = 2|(A + B + \Omega)^{-1}B|$.
* `Papers.arxiv_2404_11822.method3Step_sub_method3Step_eq`,
  `Papers.arxiv_2404_11822.method3Step_sub_eq_of_isGAVESolution`,
  `Papers.arxiv_2404_11822.abs_method3Step_sub_method3Step_le`,
  `Papers.arxiv_2404_11822.abs_method3Seq_sub_le_pow_mulVec`: exact error recurrence and
  componentwise modulus contraction inequality $|x^{k+1} - x^*| \leq (f_\Omega + g_\Omega)|x^k -
  x^*|$.
* `Papers.arxiv_2404_11822.tendsto_method3Seq_of_perronRoot_lt_one`,
  `Papers.arxiv_2404_11822.theorem_2_1`: convergence of Method 3 whenever $A + B + \Omega$ is
  invertible and $\rho(f_\Omega + g_\Omega) < 1$.
* `Papers.arxiv_2404_11822.l2_norm_method3Step_sub_method3Step_le`,
  `Papers.arxiv_2404_11822.method3Convergent_of_l2_opNorm_inv_mul_lt_one`: Euclidean $2$-norm
  contraction and convergence under $\|(A + B + \Omega)^{-1}\|_2(\|\Omega\|_2 + 2\|B\|_2) < 1$.
* `Papers.arxiv_2404_11822.banach_perturbation_bound_of_opNorm_inv_lt`,
  `Papers.arxiv_2404_11822.theorem_2_2`: convergence of Method 3 via the Banach perturbation
  lemma under $\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$.
* `Papers.arxiv_2404_11822.l2_opNorm_inv_mul_add_eq_div`,
  `Papers.arxiv_2404_11822.theorem_2_3`: convergence of Method 3 when $A + B$ is symmetric
  positive definite, $\Omega = \omega I$ ($\omega > 0$), and $\tau = 2\|B\|_2 < \mu_{\min}(A + B)$.
* `Papers.arxiv_2404_11822.entrywiseAbs_inv_add_diagonal_le`,
  `Papers.arxiv_2404_11822.fOmega_add_gOmega_le_comparisonMatrix_inv_mul`,
  `Papers.arxiv_2404_11822.theorem_2_4`: convergence of Method 3 when $A + B$ is an
  $H_+$-matrix, $\Omega$ is a positive diagonal matrix, and $\langle A + B \rangle - 2|B|$ is a
  nonsingular $M$-matrix.
* `Papers.arxiv_2404_11822.reducedMethod3Step`, `Papers.arxiv_2404_11822.reducedMethod3Seq`,
  `Papers.arxiv_2404_11822.tendsto_reducedMethod3Seq_of_isHPlusMatrix`: convergence of the
  reduced linear iteration $y^{k+1} = (A + B + \Omega)^{-1}(\Omega y^k + b)$ for any positive
  diagonal matrix $\Omega$ when $A + B$ is an $H_+$-matrix.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11822v1`):
* Section 2, Theorem `\label{th1}` and Equations `\label{eq:23}`, `\label{eq34}`
  (`main.tex:225-253`): `fOmega`, `gOmega`, `method3Step_sub_eq_of_isGAVESolution`,
  `abs_method3Step_sub_le_of_isGAVESolution`, `tendsto_method3Seq_of_perronRoot_lt_one`,
  `theorem_2_1`.
* Section 2, 2-norm sufficient condition (`main.tex:255-259`):
  `l2_norm_method3Step_sub_method3Step_le`, `method3Convergent_of_l2_opNorm_inv_mul_lt_one`.
* Section 2, Theorem `\label{th2}` and Equation `\label{eq:25}` (`main.tex:263-278`):
  `banach_perturbation_bound_of_opNorm_inv_lt`, `theorem_2_2`.
* Section 2, Theorem `\label{th3}` and Equation `\label{eq:26}` (`main.tex:287-304`):
  `l2_opNorm_inv_mul_add_eq_div`, `theorem_2_3`.
* Section 2, Theorem `\label{th4}` (`main.tex:312-329`):
  `entrywiseAbs_inv_add_diagonal_le`, `fOmega_add_gOmega_le_comparisonMatrix_inv_mul`,
  `theorem_2_4`.
* Section 2 (`main.tex:332-335`) and Section 3 (`main.tex:444-455`), nonpositive-solution linear
  reduction under $H_+$-matrix assumption: `reducedMethod3Step`, `reducedMethod3Seq`,
  `perronRoot_fOmega_lt_one_of_isHPlusMatrix`, `tendsto_reducedMethod3Seq_of_isHPlusMatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Topology
open Filter Matrix

namespace Papers.arxiv_2404_11822

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### 1. Modulus Matrices $f_\Omega$ and $g_\Omega$ and Error Recurrence -/

/-- The first modulus matrix $f_\Omega = |(A + B + \Omega)^{-1}\Omega|$ associated with the
maximum-based iteration method. -/
noncomputable def fOmega (A B Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  ((A + B + Ω)⁻¹ * Ω).entrywiseAbs

theorem fOmega_def (A B Ω : Matrix n n ℝ) :
    fOmega A B Ω = ((A + B + Ω)⁻¹ * Ω).entrywiseAbs := by rfl

@[simp, grind =]
theorem fOmega_apply (A B Ω : Matrix n n ℝ) (i j : n) :
    fOmega A B Ω i j = |((A + B + Ω)⁻¹ * Ω) i j| := by rfl

theorem fOmega_nonneg (A B Ω : Matrix n n ℝ) (i j : n) :
    0 ≤ fOmega A B Ω i j := abs_nonneg _

theorem fOmega_isEntrywiseNonneg (A B Ω : Matrix n n ℝ) :
    (fOmega A B Ω).IsEntrywiseNonneg :=
  isEntrywiseNonneg_iff.mpr (fOmega_nonneg A B Ω)

/-- The second modulus matrix $g_\Omega = 2|(A + B + \Omega)^{-1}B|$ associated with the
maximum-based iteration method. -/
noncomputable def gOmega (A B Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 : ℝ) • ((A + B + Ω)⁻¹ * B).entrywiseAbs

theorem gOmega_def (A B Ω : Matrix n n ℝ) :
    gOmega A B Ω = (2 : ℝ) • ((A + B + Ω)⁻¹ * B).entrywiseAbs := by rfl

@[simp, grind =]
theorem gOmega_apply (A B Ω : Matrix n n ℝ) (i j : n) :
    gOmega A B Ω i j = 2 * |((A + B + Ω)⁻¹ * B) i j| := by rfl

theorem gOmega_nonneg (A B Ω : Matrix n n ℝ) (i j : n) :
    0 ≤ gOmega A B Ω i j := mul_nonneg zero_le_two (abs_nonneg _)

theorem gOmega_isEntrywiseNonneg (A B Ω : Matrix n n ℝ) :
    (gOmega A B Ω).IsEntrywiseNonneg :=
  isEntrywiseNonneg_iff.mpr (gOmega_nonneg A B Ω)

theorem fOmega_add_gOmega_isEntrywiseNonneg (A B Ω : Matrix n n ℝ) :
    (fOmega A B Ω + gOmega A B Ω).IsEntrywiseNonneg :=
  (fOmega_isEntrywiseNonneg A B Ω).add (gOmega_isEntrywiseNonneg A B Ω)

/-- Exact difference identity between two steps of the maximum-based iteration operator:
$T(x) - T(y) = (A + B + \Omega)^{-1}(\Omega(x - y) + 2B(\max\{0, x\} - \max\{0, y\}))$. -/
theorem method3Step_sub_method3Step_eq (A B Ω : Matrix n n ℝ) (b x y : n → ℝ) :
    method3Step A B Ω b x - method3Step A B Ω b y =
      (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ (x - y) + (2 : ℝ) • (B *ᵥ (vecPosPart x - vecPosPart y))) := by
  rw [method3Step_def, method3Step_def, ← mulVec_sub]
  congr 1
  ext i
  simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact one-step error identity for the maximum-based iteration operator relative to a solution
$x^*$ of the GAVE $Ax - B|x| = b$ when $A + B + \Omega$ is invertible. -/
theorem method3Step_sub_eq_of_isGAVESolution {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    {b xStar : n → ℝ} (hxStar : IsGAVESolution A B b xStar) (x : n → ℝ) :
    method3Step A B Ω b x - xStar =
      (A + B + Ω)⁻¹ *ᵥ
        (Ω *ᵥ (x - xStar) + (2 : ℝ) • (B *ᵥ (vecPosPart x - vecPosPart xStar))) := by
  conv_lhs => rw [← method3Step_eq_self_of_isGAVESolution hABΩ hxStar]
  exact method3Step_sub_method3Step_eq A B Ω b x xStar

/-- Componentwise modulus contraction inequality for the maximum-based iteration operator:
$|T(x) - T(y)| \leq (f_\Omega + g_\Omega)|x - y|$ entrywise. -/
theorem abs_method3Step_sub_method3Step_le (A B Ω : Matrix n n ℝ) (b x y : n → ℝ) (i : n) :
    |(method3Step A B Ω b x - method3Step A B Ω b y) i| ≤
      ((fOmega A B Ω + gOmega A B Ω) *ᵥ |x - y|) i := by
  rw [method3Step_sub_method3Step_eq, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    add_mulVec, fOmega_def, gOmega_def, smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have htri :
      |(((A + B + Ω)⁻¹ * Ω) *ᵥ (x - y)) i +
          2 * (((A + B + Ω)⁻¹ * B) *ᵥ (vecPosPart x - vecPosPart y)) i| ≤
        |(((A + B + Ω)⁻¹ * Ω) *ᵥ (x - y)) i| +
          2 * |(((A + B + Ω)⁻¹ * B) *ᵥ (vecPosPart x - vecPosPart y)) i| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have h1 : |(((A + B + Ω)⁻¹ * Ω) *ᵥ (x - y)) i| ≤
      (((A + B + Ω)⁻¹ * Ω).entrywiseAbs *ᵥ |x - y|) i :=
    abs_mulVec_le_entrywiseAbs ((A + B + Ω)⁻¹ * Ω) (x - y) i
  have h2_raw : |(((A + B + Ω)⁻¹ * B) *ᵥ (vecPosPart x - vecPosPart y)) i| ≤
      (((A + B + Ω)⁻¹ * B).entrywiseAbs *ᵥ |vecPosPart x - vecPosPart y|) i :=
    abs_mulVec_le_entrywiseAbs ((A + B + Ω)⁻¹ * B) (vecPosPart x - vecPosPart y) i
  have h2_mono :
      (((A + B + Ω)⁻¹ * B).entrywiseAbs *ᵥ |vecPosPart x - vecPosPart y|) i ≤
        (((A + B + Ω)⁻¹ * B).entrywiseAbs *ᵥ |x - y|) i := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (abs_vecPosPart_sub_vecPosPart_le x y j) (entrywiseAbs_nonneg _ i j)
  linarith [h2_raw.trans h2_mono]

/-- Componentwise one-step error bound relative to a GAVE solution $x^*$:
$|x^{k+1} - x^*| \leq (f_\Omega + g_\Omega)|x^k - x^*|$ entrywise. -/
theorem abs_method3Step_sub_le_of_isGAVESolution {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    {b xStar : n → ℝ} (hxStar : IsGAVESolution A B b xStar) (x : n → ℝ) (i : n) :
    |(method3Step A B Ω b x - xStar) i| ≤
      ((fOmega A B Ω + gOmega A B Ω) *ᵥ |x - xStar|) i := by
  conv_lhs => rw [← method3Step_eq_self_of_isGAVESolution hABΩ hxStar]
  exact abs_method3Step_sub_method3Step_le A B Ω b x xStar i

/-- Multi-step componentwise error bound for the Method 3 iteration sequence relative to a GAVE
solution $x^*$: $|x^k - x^*| \leq (f_\Omega + g_\Omega)^k |x^0 - x^*|$ entrywise for all
$k \in \mathbb{N}$. -/
theorem abs_method3Seq_sub_le_pow_mulVec {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    {b xStar : n → ℝ} (hxStar : IsGAVESolution A B b xStar) (x₀ : n → ℝ) (k : ℕ) (i : n) :
    |(method3Seq A B Ω b x₀ k - xStar) i| ≤
      (((fOmega A B Ω + gOmega A B Ω) ^ k) *ᵥ |x₀ - xStar|) i := by
  set L := fOmega A B Ω + gOmega A B Ω
  have hL : L.IsEntrywiseNonneg := fOmega_add_gOmega_isEntrywiseNonneg A B Ω
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [method3Seq_succ, pow_succ', ← mulVec_mulVec]
    refine (abs_method3Step_sub_le_of_isGAVESolution hABΩ hxStar
      (method3Seq A B Ω b x₀ k) i).trans ?_
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hL.apply i j)

/-! ### 2. Spectral-Radius Convergence Theorem -/

/-- If $A + B + \Omega$ is invertible and $\rho(f_\Omega + g_\Omega) < 1$, then for any GAVE
solution $x^*$ and any initial vector $x^0 \in \mathbb{R}^n$, the Method 3 iteration sequence
converges to $x^*$. -/
theorem tendsto_method3Seq_of_perronRoot_lt_one {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    (hρ : perronRoot (fOmega A B Ω + gOmega A B Ω) < 1) {b xStar : n → ℝ}
    (hxStar : IsGAVESolution A B b xStar) (x₀ : n → ℝ) :
    Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar) := by
  set L := fOmega A B Ω + gOmega A B Ω
  obtain ⟨C, hC_pos, ρ, hρ_mem, hpow_le⟩ := exists_norm_pow_le_of_perronRoot_lt hρ
  rw [tendsto_pi_nhds]
  intro i
  rw [← tendsto_sub_nhds_zero_iff]
  have hupper : ∀ k : ℕ, |method3Seq A B Ω b x₀ k i - xStar i| ≤
      (C * ∑ j : n, |x₀ j - xStar j|) * ρ ^ k := fun k ↦ by
    refine (abs_method3Seq_sub_le_pow_mulVec hABΩ hxStar x₀ k i).trans ?_
    calc
      ((L ^ k) *ᵥ |x₀ - xStar|) i = ∑ j : n, (L ^ k) i j * |x₀ j - xStar j| := rfl
      _ ≤ ∑ j : n, (C * ρ ^ k) * |x₀ j - xStar j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hpow_le k i j)) (abs_nonneg _)
      _ = (C * ∑ j : n, |x₀ j - xStar j|) * ρ ^ k := by
        rw [← Finset.mul_sum]; ring
  have hzero_rhs : Tendsto (fun k : ℕ ↦ (C * ∑ j : n, |x₀ j - xStar j|) * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul
      (C * ∑ j : n, |x₀ j - xStar j|)
  exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hupper k) hzero_rhs

/-- **Spectral-radius convergence theorem for the maximum-based iteration method**: if
$A + B + \Omega$ is invertible and $\rho(f_\Omega + g_\Omega) < 1$, then Method 3 is globally
convergent for every right-hand side $b \in \mathbb{R}^n$. -/
theorem theorem_2_1 {A B Ω : Matrix n n ℝ} (hABΩ : IsUnit (A + B + Ω))
    (hρ : perronRoot (fOmega A B Ω + gOmega A B Ω) < 1) (b : n → ℝ) :
    Method3Convergent A B Ω b := by
  rw [method3Convergent_iff]
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨0, ⟨?_, fun x₀ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y 0⟩
    · rw [isGAVESolution_iff]; exact Subsingleton.elim _ _
    · have hconst : method3Seq A B Ω b x₀ = fun _ ↦ (0 : n → ℝ) :=
        funext fun k ↦ Subsingleton.elim _ _
      rw [hconst]; exact tendsto_const_nhds
  · set L := fOmega A B Ω + gOmega A B Ω
    have hL : L.IsEntrywiseNonneg := fOmega_add_gOmega_isEntrywiseNonneg A B Ω
    set γ : ℝ := (perronRoot L + 1) / 2
    have hρ_lt_γ : perronRoot L < γ := by dsimp [γ]; linarith
    have hγ_lt_one : γ < 1 := by dsimp [γ]; linarith
    have hgain : ∀ z ∈ (Set.univ : Set (n → ℝ)), ∀ z' ∈ (Set.univ : Set (n → ℝ)), ∀ i : n,
        ‖method3Step A B Ω b z i - method3Step A B Ω b z' i‖ ≤
          (L *ᵥ blockNormVec (z - z')) i := fun z _ z' _ i ↦ by
      have hvec : blockNormVec (z - z') = |z - z'| := by
        ext j; simp [blockNormVec_apply, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, hvec]
      exact abs_method3Step_sub_method3Step_le A B Ω b z z' i
    obtain ⟨xStar, ⟨-, hfix, hconv⟩, huniq⟩ := existsUnique_fixedPt_of_blockGain hL hρ_lt_γ
      hγ_lt_one Set.univ_nonempty isClosed_univ (Set.mapsTo_univ _ _) hgain
    refine ⟨xStar, ⟨(method3Step_fixed_iff_isGAVESolution hABΩ b xStar).mp hfix, fun x₀ ↦ ?_⟩,
      fun y ⟨hy_sol, hy_conv⟩ ↦ huniq y ⟨Set.mem_univ y,
        (method3Step_fixed_iff_isGAVESolution hABΩ b y).mpr hy_sol, fun x₀ _ ↦ ⟨?_, fun k ↦ ?_⟩⟩⟩
    · simpa [funext (method3Seq_eq_iterate A B Ω b x₀)] using (hconv x₀ (Set.mem_univ x₀)).1
    · simpa [← funext (method3Seq_eq_iterate A B Ω b x₀)] using hy_conv x₀
    · have hyeq : y = xStar := tendsto_nhds_unique (hy_conv xStar)
        (by simpa [funext (method3Seq_eq_iterate A B Ω b xStar)] using
          (hconv xStar (Set.mem_univ xStar)).1)
      subst hyeq
      exact (hconv x₀ (Set.mem_univ x₀)).2 k

/-! ### 3. Euclidean $2$-Norm Contraction and Banach Perturbation Convergence Theorem -/

section L2NormCriteria

open scoped Matrix.Norms.L2Operator

omit [DecidableEq n] in
private lemma l2_norm_le_of_forall_abs_le {u v : n → ℝ} (h : ∀ i : n, |u i| ≤ |v i|) :
    ‖(EuclideanSpace.equiv n ℝ).symm u‖ ≤ ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
  let uE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm u
  let vE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm v
  change ‖uE‖ ≤ ‖vE‖
  have hsq : ‖uE‖ ^ 2 ≤ ‖vE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  nlinarith [norm_nonneg uE, norm_nonneg vE]

omit [DecidableEq n] in
/-- The componentwise positive-part map $\max\{0, \cdot\}$ is nonexpansive in the Euclidean
$2$-norm. -/
theorem l2_norm_vecPosPart_sub_le (x y : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm (vecPosPart x - vecPosPart y)‖ ≤
      ‖(EuclideanSpace.equiv n ℝ).symm (x - y)‖ :=
  l2_norm_le_of_forall_abs_le (abs_vecPosPart_sub_vecPosPart_le x y)

/-- Euclidean $2$-norm Lipschitz bound for the maximum-based iteration operator:
$\|T(x) - T(y)\|_2 \leq \|(A + B + \Omega)^{-1}\|_2(\|\Omega\|_2 + 2\|B\|_2)\|x - y\|_2$. -/
theorem l2_norm_method3Step_sub_method3Step_le (A B Ω : Matrix n n ℝ) (b x y : n → ℝ) :
    ‖(EuclideanSpace.equiv n ℝ).symm (method3Step A B Ω b x - method3Step A B Ω b y)‖ ≤
      ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) * ‖(EuclideanSpace.equiv n ℝ).symm (x - y)‖ := by
  let e := (EuclideanSpace.equiv n ℝ).symm
  rw [method3Step_sub_method3Step_eq]
  set w : n → ℝ := Ω *ᵥ (x - y) + (2 : ℝ) • (B *ᵥ (vecPosPart x - vecPosPart y))
  have h1 : ‖e ((A + B + Ω)⁻¹ *ᵥ w)‖ ≤ ‖(A + B + Ω)⁻¹‖ * ‖e w‖ :=
    (A + B + Ω)⁻¹.l2_opNorm_mulVec (e w)
  have h2 : ‖e w‖ ≤ (‖Ω‖ + 2 * ‖B‖) * ‖e (x - y)‖ := by
    have hmap : e w = e (Ω *ᵥ (x - y)) + (2 : ℝ) • e (B *ᵥ (vecPosPart x - vecPosPart y)) := by
      simp [w, map_add, map_smul]
    rw [hmap]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    have hΩ : ‖e (Ω *ᵥ (x - y))‖ ≤ ‖Ω‖ * ‖e (x - y)‖ := Ω.l2_opNorm_mulVec (e (x - y))
    have hB : ‖e (B *ᵥ (vecPosPart x - vecPosPart y))‖ ≤ ‖B‖ * ‖e (x - y)‖ :=
      (B.l2_opNorm_mulVec (e (vecPosPart x - vecPosPart y))).trans
        (mul_le_mul_of_nonneg_left (l2_norm_vecPosPart_sub_le x y) (norm_nonneg B))
    linarith
  calc
    ‖e ((A + B + Ω)⁻¹ *ᵥ w)‖ ≤ ‖(A + B + Ω)⁻¹‖ * ‖e w‖ := h1
    _ ≤ ‖(A + B + Ω)⁻¹‖ * ((‖Ω‖ + 2 * ‖B‖) * ‖e (x - y)‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) * ‖e (x - y)‖ := by ring

/-- **Euclidean $2$-norm convergence criterion for Method 3**: if $A + B + \Omega$ is invertible and
$\|(A + B + \Omega)^{-1}\|_2(\|\Omega\|_2 + 2\|B\|_2) < 1$, then Method 3 is globally convergent. -/
theorem method3Convergent_of_l2_opNorm_inv_mul_lt_one {A B Ω : Matrix n n ℝ}
    (hABΩ : IsUnit (A + B + Ω)) (hnorm : ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1) (b : n → ℝ) :
    Method3Convergent A B Ω b := by
  rw [method3Convergent_iff]
  let e := (EuclideanSpace.equiv n ℝ).symm
  set q : ℝ := ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖)
  have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg _) (by positivity)
  set T : (n → ℝ) → (n → ℝ) := method3Step A B Ω b
  have hiter_le : ∀ (x y : n → ℝ) (k : ℕ),
      ‖e (T^[k] x - T^[k] y)‖ ≤ q ^ k * ‖e (x - y)‖ := fun x y k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc
        ‖e (T (T^[k] x) - T (T^[k] y))‖ ≤ q * ‖e (T^[k] x - T^[k] y)‖ :=
          l2_norm_method3Step_sub_method3Step_le A B Ω b (T^[k] x) (T^[k] y)
        _ ≤ q * (q ^ k * ‖e (x - y)‖) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q * q ^ k * ‖e (x - y)‖ := by ring
  have hcauchy : CauchySeq (fun k : ℕ ↦ e (T^[k] 0)) := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric hnorm
      (C := ‖e (0 - T 0)‖) fun k ↦ ?_
    have hstep : T^[k + 1] 0 = T^[k] (T 0) := Function.iterate_succ_apply T k 0
    rw [hstep, ← map_sub]
    simpa [mul_comm] using hiter_le 0 (T 0) k
  obtain ⟨yStarE, hyStarE⟩ := cauchySeq_tendsto_of_complete hcauchy
  let xStar : n → ℝ := (EuclideanSpace.equiv n ℝ) yStarE
  have hlim0 : Tendsto (fun k : ℕ ↦ T^[k] 0) atTop (𝓝 xStar) := by
    have hcomp := ((EuclideanSpace.equiv n ℝ).continuous.tendsto yStarE).comp hyStarE
    exact hcomp.congr fun k ↦ (EuclideanSpace.equiv n ℝ).apply_symm_apply (T^[k] 0)
  have hcontT : Continuous T := continuous_method3Step A B Ω b
  have hfix : T xStar = xStar := by
    have h1 : Tendsto (fun k : ℕ ↦ T (T^[k] 0)) atTop (𝓝 (T xStar)) :=
      (hcontT.tendsto xStar).comp hlim0
    have h2 : Tendsto (fun k : ℕ ↦ T (T^[k] 0)) atTop (𝓝 xStar) := by
      simpa only [← Function.iterate_succ_apply' T] using (tendsto_add_atTop_iff_nat 1).mpr hlim0
    exact tendsto_nhds_unique h1 h2
  have hsol : IsGAVESolution A B b xStar :=
    (method3Step_fixed_iff_isGAVESolution hABΩ b xStar).mp hfix
  have hfix_iter : ∀ k : ℕ, T^[k] xStar = xStar := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hlim_all : ∀ x₀ : n → ℝ, Tendsto (method3Seq A B Ω b x₀) atTop (𝓝 xStar) := fun x₀ ↦ by
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖e (T^[k] x₀) - e xStar‖) atTop (𝓝 0) := by
      have hupper : ∀ k : ℕ, ‖e (T^[k] x₀) - e xStar‖ ≤ q ^ k * ‖e (x₀ - xStar)‖ := fun k ↦ by
        rw [← map_sub]
        simpa [hfix_iter k] using hiter_le x₀ xStar k
      have hrhs : Tendsto (fun k : ℕ ↦ q ^ k * ‖e (x₀ - xStar)‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hnorm).mul_const ‖e (x₀ - xStar)‖
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hupper hrhs
    have hlimE : Tendsto (fun k : ℕ ↦ e (T^[k] x₀)) atTop (𝓝 (e xStar)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
    have hcomp := ((EuclideanSpace.equiv n ℝ).continuous.tendsto (e xStar)).comp hlimE
    rw [(EuclideanSpace.equiv n ℝ).apply_symm_apply xStar] at hcomp
    exact hcomp.congr fun k ↦ by
      rw [Function.comp_apply, (EuclideanSpace.equiv n ℝ).apply_symm_apply, ← method3Seq_eq_iterate]
  refine ⟨xStar, ⟨hsol, hlim_all⟩, fun y ⟨hy_sol, _⟩ ↦ ?_⟩
  have hy_fix : T y = y := (method3Step_fixed_iff_isGAVESolution hABΩ b y).mpr hy_sol
  have hy_iter : ∀ k : ℕ, method3Seq A B Ω b y k = y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [method3Seq_succ, ih]; exact hy_fix
  have hy_const : Tendsto (method3Seq A B Ω b y) atTop (𝓝 y) := by
    rw [show method3Seq A B Ω b y = fun _ ↦ y from funext hy_iter]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hy_const (hlim_all y)

/-- Under the hypothesis $\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$, the denominator
$2\|\Omega\|_2 + 2\|B\|_2$ and $\|\Omega\|_2 + 2\|B\|_2$ are strictly positive and
$\|(A + B)^{-1}\|_2 \|\Omega\|_2 < 1$. -/
theorem two_mul_opNorm_add_two_mul_opNorm_pos_of_inv_lt {A B Ω : Matrix n n ℝ}
    (hbound : ‖(A + B)⁻¹‖ < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹) :
    0 < 2 * ‖Ω‖ + 2 * ‖B‖ ∧ 0 < ‖Ω‖ + 2 * ‖B‖ ∧
      ‖(A + B)⁻¹‖ * (2 * ‖Ω‖ + 2 * ‖B‖) < 1 ∧ ‖(A + B)⁻¹‖ * ‖Ω‖ < 1 := by
  have hinv_pos : 0 < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹ := lt_of_le_of_lt (norm_nonneg _) hbound
  have hden_pos : 0 < 2 * ‖Ω‖ + 2 * ‖B‖ := inv_pos.mp hinv_pos
  have hhalf_pos : 0 < ‖Ω‖ + 2 * ‖B‖ := by
    have hΩ : 0 ≤ ‖Ω‖ := norm_nonneg Ω
    have hB : 0 ≤ ‖B‖ := norm_nonneg B
    linarith
  have hprod_lt : ‖(A + B)⁻¹‖ * (2 * ‖Ω‖ + 2 * ‖B‖) < 1 :=
    (mul_lt_mul_of_pos_right hbound hden_pos).trans_eq (inv_mul_cancel₀ hden_pos.ne')
  have hΩ_lt : ‖(A + B)⁻¹‖ * ‖Ω‖ < 1 := by
    have hle : ‖(A + B)⁻¹‖ * ‖Ω‖ ≤ ‖(A + B)⁻¹‖ * (2 * ‖Ω‖ + 2 * ‖B‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Ω, norm_nonneg B]) (norm_nonneg _)
    exact hle.trans_lt hprod_lt
  exact ⟨hden_pos, hhalf_pos, hprod_lt, hΩ_lt⟩

/-- **Banach perturbation inequality chain**: if $A + B$ is invertible and
$\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$, then $A + B + \Omega$ is invertible and
\[
\|(A + B + \Omega)^{-1}\|_2 \leq \frac{\|(A + B)^{-1}\|_2}{1 - \|(A + B)^{-1}\|_2\|\Omega\|_2}
< \frac{1}{\|\Omega\|_2 + 2\|B\|_2}.
\] -/
theorem banach_perturbation_bound_of_opNorm_inv_lt {A B Ω : Matrix n n ℝ} (hAB : IsUnit (A + B))
    (hbound : ‖(A + B)⁻¹‖ < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹) :
    IsUnit (A + B + Ω) ∧
      ‖(A + B + Ω)⁻¹‖ ≤ ‖(A + B)⁻¹‖ / (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) ∧
      ‖(A + B)⁻¹‖ / (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) < (‖Ω‖ + 2 * ‖B‖)⁻¹ ∧
      ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1 := by
  obtain ⟨_, hhalf_pos, hprod_lt, hΩ_lt⟩ := two_mul_opNorm_add_two_mul_opNorm_pos_of_inv_lt hbound
  obtain ⟨hunit, hbanach⟩ := isUnit_add_and_l2_opNorm_inv_le hAB hΩ_lt
  have h1sub_pos : 0 < 1 - ‖(A + B)⁻¹‖ * ‖Ω‖ := sub_pos.mpr hΩ_lt
  have hdiv_lt : ‖(A + B)⁻¹‖ / (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) < (‖Ω‖ + 2 * ‖B‖)⁻¹ := by
    rw [div_lt_iff₀ h1sub_pos]
    have h1 : (‖Ω‖ + 2 * ‖B‖) * ‖(A + B)⁻¹‖ < 1 - ‖(A + B)⁻¹‖ * ‖Ω‖ := by linarith
    calc
      ‖(A + B)⁻¹‖ = (‖Ω‖ + 2 * ‖B‖)⁻¹ * ((‖Ω‖ + 2 * ‖B‖) * ‖(A + B)⁻¹‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hhalf_pos.ne', one_mul]
      _ < (‖Ω‖ + 2 * ‖B‖)⁻¹ * (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) :=
        mul_lt_mul_of_pos_left h1 (inv_pos.mpr hhalf_pos)
  have hmul_lt : ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1 := by
    have hlt : ‖(A + B + Ω)⁻¹‖ < (‖Ω‖ + 2 * ‖B‖)⁻¹ := hbanach.trans_lt hdiv_lt
    exact (mul_lt_mul_of_pos_right hlt hhalf_pos).trans_eq (inv_mul_cancel₀ hhalf_pos.ne')
  exact ⟨hunit, hbanach, hdiv_lt, hmul_lt⟩

/-- **Banach perturbation convergence theorem for Method 3**: if $A + B$ and $A + B + \Omega$ are
invertible and $\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$, then Method 3 is globally
convergent. -/
theorem theorem_2_2 {A B Ω : Matrix n n ℝ} (hAB : IsUnit (A + B))
    (hABΩ : IsUnit (A + B + Ω)) (hbound : ‖(A + B)⁻¹‖ < (2 * ‖Ω‖ + 2 * ‖B‖)⁻¹) (b : n → ℝ) :
    Method3Convergent A B Ω b :=
  method3Convergent_of_l2_opNorm_inv_mul_lt_one hABΩ
    (banach_perturbation_bound_of_opNorm_inv_lt hAB hbound).2.2.2 b

/-- Multiplicative form of the Banach perturbation convergence criterion for Method 3, requiring
only invertibility of $A + B$ and $\|(A + B)^{-1}\|_2(2\|\Omega\|_2 + 2\|B\|_2) < 1$. -/
theorem method3Convergent_of_l2_opNorm_inv_mul_two_add_lt_one {A B Ω : Matrix n n ℝ}
    (hAB : IsUnit (A + B)) (hbound : ‖(A + B)⁻¹‖ * (2 * ‖Ω‖ + 2 * ‖B‖) < 1) (b : n → ℝ) :
    Method3Convergent A B Ω b := by
  have hΩ_lt : ‖(A + B)⁻¹‖ * ‖Ω‖ < 1 := by
    have hle : ‖(A + B)⁻¹‖ * ‖Ω‖ ≤ ‖(A + B)⁻¹‖ * (2 * ‖Ω‖ + 2 * ‖B‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Ω, norm_nonneg B]) (norm_nonneg _)
    exact hle.trans_lt hbound
  obtain ⟨hunit, hbanach⟩ := isUnit_add_and_l2_opNorm_inv_le hAB hΩ_lt
  have h1sub_pos : 0 < 1 - ‖(A + B)⁻¹‖ * ‖Ω‖ := sub_pos.mpr hΩ_lt
  have hmul_le : ‖(A + B + Ω)⁻¹‖ * (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) ≤ ‖(A + B)⁻¹‖ :=
    (le_div_iff₀ h1sub_pos).mp hbanach
  have hnorm_lt : ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1 := by
    have h1 : ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) * (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) ≤
        ‖(A + B)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) := by
      calc
        ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) * (1 - ‖(A + B)⁻¹‖ * ‖Ω‖) =
            (‖(A + B + Ω)⁻¹‖ * (1 - ‖(A + B)⁻¹‖ * ‖Ω‖)) * (‖Ω‖ + 2 * ‖B‖) := by ring
        _ ≤ ‖(A + B)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) :=
          mul_le_mul_of_nonneg_right hmul_le (by positivity)
    have h2 : ‖(A + B)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1 - ‖(A + B)⁻¹‖ * ‖Ω‖ := by linarith
    exact lt_of_mul_lt_mul_right (h1.trans_lt (by simpa using h2)) h1sub_pos.le
  exact method3Convergent_of_l2_opNorm_inv_mul_lt_one hunit hnorm_lt b

/-! ### 4. Symmetric Positive Definite $A + B$ Convergence Theorem -/

/-- If $M \in \mathbb{R}^{n\times n}$ is symmetric positive definite with smallest eigenvalue
$\mu_{\min}$ and $\omega > 0$, then $M + \omega I$ is invertible and
$\|(M + \omega I)^{-1}\|_2 = (\mu_{\min} + \omega)^{-1}$. -/
theorem PosDef.isUnit_add_smul_one_and_l2_opNorm_inv_eq {M : Matrix n n ℝ}
    (hM : M.PosDef) {μMin : ℝ} (hmin : IsLeast (spectrum ℝ M) μMin) {ω : ℝ} (hω : 0 < ω) :
    IsUnit (M + ω • (1 : Matrix n n ℝ)) ∧
      ‖(M + ω • (1 : Matrix n n ℝ))⁻¹‖ = (μMin + ω)⁻¹ := by
  have hrange := hM.isHermitian.spectrum_real_eq_range_eigenvalues
  obtain ⟨iMin, hiMin⟩ := hrange ▸ hmin.1
  have hμ_pos : 0 < μMin := hiMin ▸ hM.eigenvalues_pos iMin
  have hmin_all : ∀ i : n, μMin ≤ hM.isHermitian.eigenvalues i := fun i ↦
    hmin.2 (hM.isHermitian.eigenvalues_mem_spectrum_real i)
  have hsum_pos : ∀ i : n, 0 < hM.isHermitian.eigenvalues i + ω := fun i ↦ by
    linarith [hmin_all i]
  let U := hM.isHermitian.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ hM.isHermitian.eigenvalues i + ω
  let dinv : n → ℝ := fun i ↦ (hM.isHermitian.eigenvalues i + ω)⁻¹
  have hU_mul_star : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.prop
  have hstar_mul_U : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 :=
    Unitary.star_mul_self_of_mem U.prop
  have hMω_eq : M + ω • (1 : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) := by
    have hM_spec := hM.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      at hM_spec
    have hω1 : ω • (1 : Matrix n n ℝ) =
        (U : Matrix n n ℝ) * diagonal (fun _ : n ↦ ω) * star (U : Matrix n n ℝ) := by
      have hdiag : diagonal (fun _ : n ↦ ω) = ω • (1 : Matrix n n ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul_star]
    have hd_add : diagonal hM.isHermitian.eigenvalues + diagonal (fun _ : n ↦ ω) = diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [d, hij]
    calc
      M + ω • (1 : Matrix n n ℝ) =
          (U : Matrix n n ℝ) * diagonal hM.isHermitian.eigenvalues * star (U : Matrix n n ℝ) +
            (U : Matrix n n ℝ) * diagonal (fun _ : n ↦ ω) * star (U : Matrix n n ℝ) := by
        rw [← hM_spec, ← hω1]
      _ = (U : Matrix n n ℝ) * (diagonal hM.isHermitian.eigenvalues + diagonal (fun _ : n ↦ ω)) *
            star (U : Matrix n n ℝ) := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) := by rw [hd_add]
  have hd_mul : diagonal d * diagonal dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq, d, dinv]
      exact mul_inv_cancel₀ (hsum_pos i).ne'
    · simp [hij]
  have hright_inv :
      (M + ω • (1 : Matrix n n ℝ)) *
        ((U : Matrix n n ℝ) * diagonal dinv * star (U : Matrix n n ℝ)) = 1 := by
    rw [hMω_eq]
    calc
      (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) *
          ((U : Matrix n n ℝ) * diagonal dinv * star (U : Matrix n n ℝ)) =
        (U : Matrix n n ℝ) * diagonal d * (star (U : Matrix n n ℝ) * (U : Matrix n n ℝ)) *
          diagonal dinv * star (U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℝ) * (diagonal d * diagonal dinv) * star (U : Matrix n n ℝ) := by
        rw [hstar_mul_U, Matrix.mul_one, Matrix.mul_assoc (U : Matrix n n ℝ)]
      _ = 1 := by rw [hd_mul, Matrix.mul_one, hU_mul_star]
  have hunit : IsUnit (M + ω • (1 : Matrix n n ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨_, hright_inv⟩
  have hinv_eq : (M + ω • (1 : Matrix n n ℝ))⁻¹ =
      (U : Matrix n n ℝ) * diagonal dinv * star (U : Matrix n n ℝ) :=
    Matrix.inv_eq_right_inv hright_inv
  refine ⟨hunit, ?_⟩
  rw [hinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have hμω_pos : 0 < μMin + ω := by linarith
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμω_pos.le)).mpr fun i ↦ ?_) ?_
  · simp only [dinv, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hsum_pos i).le)]
    exact inv_anti₀ hμω_pos (by linarith [hmin_all i])
  · have hle := norm_le_pi_norm dinv iMin
    simpa only [dinv, hiMin, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hμω_pos.le)] using hle

/-- Exact spectral-norm ratio identity for symmetric positive definite $A + B$ with
$\Omega = \omega I$ ($\omega > 0$) and $2\|B\|_2 = \tau$:
$\|(A + B + \Omega)^{-1}\|_2(\|\Omega\|_2 + 2\|B\|_2) = (\omega + \tau) / (\mu_{\min} + \omega)$. -/
theorem l2_opNorm_inv_mul_add_eq_div [Nonempty n] {A B Ω : Matrix n n ℝ} (hAB : (A + B).PosDef)
    {μMin : ℝ} (hmin : IsLeast (spectrum ℝ (A + B)) μMin) {τ : ℝ} (hτ : 2 * ‖B‖ = τ) {ω : ℝ}
    (hΩ : Ω = ω • (1 : Matrix n n ℝ)) (hω : 0 < ω) :
    ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) = (ω + τ) / (μMin + ω) := by
  subst hΩ
  obtain ⟨_, hinv_norm⟩ := PosDef.isUnit_add_smul_one_and_l2_opNorm_inv_eq hAB hmin hω
  have h1_norm : ‖(1 : Matrix n n ℝ)‖ = 1 := norm_one
  have hω_norm : ‖ω • (1 : Matrix n n ℝ)‖ = ω := by
    rw [norm_smul, Real.norm_of_nonneg hω.le, h1_norm, mul_one]
  rw [hinv_norm, hω_norm, hτ, div_eq_inv_mul]

/-- **Symmetric positive definite convergence theorem for Method 3**: if $A + B$ is symmetric
positive definite with smallest eigenvalue $\mu_{\min}$, $2\|B\|_2 = \tau$, and $\Omega = \omega I$
with $\omega > 0$, then $\tau < \mu_{\min}$ implies that Method 3 is globally convergent. -/
theorem theorem_2_3 [Nonempty n] {A B Ω : Matrix n n ℝ} (hAB : (A + B).PosDef) {μMin : ℝ}
    (hmin : IsLeast (spectrum ℝ (A + B)) μMin) {τ : ℝ} (hτ : 2 * ‖B‖ = τ) {ω : ℝ}
    (hΩ : Ω = ω • (1 : Matrix n n ℝ)) (hω : 0 < ω) (hτ_lt : τ < μMin) (b : n → ℝ) :
    Method3Convergent A B Ω b := by
  obtain ⟨hunit, _⟩ := PosDef.isUnit_add_smul_one_and_l2_opNorm_inv_eq hAB hmin hω
  have hABΩ : IsUnit (A + B + Ω) := hΩ ▸ hunit
  have hratio := l2_opNorm_inv_mul_add_eq_div hAB hmin hτ hΩ hω
  have hμMin_pos : 0 < μMin := by
    have hτ_nn : 0 ≤ τ := hτ ▸ mul_nonneg zero_le_two (norm_nonneg B)
    linarith
  have hlt_one : ‖(A + B + Ω)⁻¹‖ * (‖Ω‖ + 2 * ‖B‖) < 1 := by
    rw [hratio, div_lt_one (by linarith)]
    linarith
  exact method3Convergent_of_l2_opNorm_inv_mul_lt_one hABΩ hlt_one b

end L2NormCriteria

/-! ### 5. $H_+$-Matrix Convergence Theorem and Nonpositive-Solution Linear Reduction -/

section HPlusMatrixCriteria

/-- If $A + B$ is an $H_+$-matrix and $\Omega = \mathrm{diag}(d)$ is a positive diagonal matrix,
then $A + B + \Omega$ is an $H_+$-matrix (hence invertible),
$\langle A + B + \Omega \rangle = \langle A + B \rangle + \Omega$ is a nonsingular $M$-matrix, and
$|(A + B + \Omega)^{-1}| \leq (\langle A + B \rangle + \Omega)^{-1}$ entrywise. -/
theorem entrywiseAbs_inv_add_diagonal_le {A B Ω : Matrix n n ℝ} (hAB : (A + B).IsHPlusMatrix)
    {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i) :
    (A + B + Ω).IsHPlusMatrix ∧ IsUnit (A + B + Ω) ∧
      (A + B + Ω).comparisonMatrix = (A + B).comparisonMatrix + Ω ∧
      ((A + B).comparisonMatrix + Ω).IsNonsingularMMatrix ∧
      ∀ i j : n, (A + B + Ω)⁻¹.entrywiseAbs i j ≤ ((A + B).comparisonMatrix + Ω)⁻¹ i j := by
  subst hΩ
  have hHPlus : (A + B + diagonal d).IsHPlusMatrix := hAB.add_diagonal hd
  have hcomp : (A + B + diagonal d).comparisonMatrix =
      (A + B).comparisonMatrix + diagonal d :=
    comparisonMatrix_add_diagonal_of_diag_nonneg (fun i ↦ (hAB.diag_pos i).le) hd
  have hM : ((A + B).comparisonMatrix + diagonal d).IsNonsingularMMatrix :=
    hcomp ▸ hHPlus.isHMatrix.isNonsingularMMatrix
  have hinv_le : ∀ i j : n,
      (A + B + diagonal d)⁻¹.entrywiseAbs i j ≤
        ((A + B).comparisonMatrix + diagonal d)⁻¹ i j := fun i j ↦ by
    simpa [hcomp] using hHPlus.isHMatrix.entrywiseAbs_inv_le i j
  exact ⟨hHPlus, hHPlus.isHMatrix.isUnit, hcomp, hM, hinv_le⟩

/-- When $A + B$ is an $H_+$-matrix and $\Omega = \mathrm{diag}(d)$ has nonnegative diagonal
entries, the modulus matrix $f_\Omega + g_\Omega$ is bounded entrywise by
$(\langle A + B \rangle + \Omega)^{-1}(\Omega + 2|B|)$. -/
theorem fOmega_add_gOmega_le_comparisonMatrix_inv_mul {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i)
    (i j : n) :
    (fOmega A B Ω + gOmega A B Ω) i j ≤
      (((A + B).comparisonMatrix + Ω)⁻¹ * (Ω + (2 : ℝ) • B.entrywiseAbs)) i j := by
  obtain ⟨-, -, -, -, hinv_le⟩ := entrywiseAbs_inv_add_diagonal_le hAB hΩ hd
  have hΩ_nn : Ω.IsEntrywiseNonneg := by
    subst hΩ; exact IsEntrywiseNonneg.diagonal hd
  have hf_le : fOmega A B Ω i j ≤ ((A + B + Ω)⁻¹.entrywiseAbs * Ω) i j := by
    rw [fOmega_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul, entrywiseAbs_apply, Real.norm_eq_abs, abs_of_nonneg (hΩ_nn k j)]
  have hg_le : gOmega A B Ω i j ≤ (2 : ℝ) * ((A + B + Ω)⁻¹.entrywiseAbs * B.entrywiseAbs) i j := by
    rw [gOmega_apply]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul, entrywiseAbs_apply, entrywiseAbs_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum_le : (fOmega A B Ω + gOmega A B Ω) i j ≤
      ((A + B + Ω)⁻¹.entrywiseAbs * (Ω + (2 : ℝ) • B.entrywiseAbs)) i j := by
    have hdistrib :
        ((A + B + Ω)⁻¹.entrywiseAbs * (Ω + (2 : ℝ) • B.entrywiseAbs)) i j =
          ((A + B + Ω)⁻¹.entrywiseAbs * Ω) i j +
            2 * ((A + B + Ω)⁻¹.entrywiseAbs * B.entrywiseAbs) i j := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.add_apply, hdistrib]
    exact add_le_add hf_le hg_le
  refine hsum_le.trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hinv_le i k) ?_
  exact (hΩ_nn.add (( isEntrywiseNonneg_iff.mpr (entrywiseAbs_nonneg B) ).smul zero_le_two)).apply
    k j

/-- Under the hypotheses of `fOmega_add_gOmega_le_comparisonMatrix_inv_mul`, the one-step Method 3
error relative to any GAVE solution $x^*$ satisfies
$|x^{k+1} - x^*| \leq (\langle A + B \rangle + \Omega)^{-1}(\Omega + 2|B|)|x^k - x^*|$. -/
theorem abs_method3Step_sub_le_comparisonMatrix_inv_mul {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i)
    {b xStar : n → ℝ} (hxStar : IsGAVESolution A B b xStar) (x : n → ℝ) (i : n) :
    |(method3Step A B Ω b x - xStar) i| ≤
      ((((A + B).comparisonMatrix + Ω)⁻¹ * (Ω + (2 : ℝ) • B.entrywiseAbs)) *ᵥ |x - xStar|) i := by
  obtain ⟨-, hunit, -, -, -⟩ := entrywiseAbs_inv_add_diagonal_le hAB hΩ hd
  refine (abs_method3Step_sub_le_of_isGAVESolution hunit hxStar x i).trans ?_
  simp only [mulVec, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (fOmega_add_gOmega_le_comparisonMatrix_inv_mul hAB hΩ hd i j) (abs_nonneg _)

/-- When $A + B$ is an $H_+$-matrix and $\Omega = \mathrm{diag}(d)$ has nonnegative diagonal
entries, the decomposition
$\langle A + B \rangle - 2|B| = (\langle A + B \rangle + \Omega) - (\Omega + 2|B|)$ is an
$M$-splitting. -/
theorem isMSplitting_comparisonMatrix_sub_two_abs {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i) :
    ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsMSplitting
      ((A + B).comparisonMatrix + Ω) (Ω + (2 : ℝ) • B.entrywiseAbs) := by
  obtain ⟨-, -, -, hM, -⟩ := entrywiseAbs_inv_add_diagonal_le hAB hΩ hd
  have hΩ_nn : Ω.IsEntrywiseNonneg := by
    subst hΩ; exact IsEntrywiseNonneg.diagonal hd
  have hN_nn : (Ω + (2 : ℝ) • B.entrywiseAbs).IsEntrywiseNonneg :=
    hΩ_nn.add ((isEntrywiseNonneg_iff.mpr (entrywiseAbs_nonneg B)).smul zero_le_two)
  rw [isMSplitting_iff]
  refine ⟨?_, hM, hN_nn⟩
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- When $A + B$ is an $H_+$-matrix, $\Omega = \mathrm{diag}(d)$ has nonnegative diagonal entries,
and $\langle A + B \rangle - 2|B|$ is a nonsingular $M$-matrix, the spectral radius
$\rho(f_\Omega + g_\Omega)$ is strictly less than $1$. -/
theorem perronRoot_fOmega_add_gOmega_lt_one_of_isHPlusMatrix {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i)
    (hM : ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsNonsingularMMatrix) :
    perronRoot (fOmega A B Ω + gOmega A B Ω) < 1 := by
  have hsplit := isMSplitting_comparisonMatrix_sub_two_abs hAB hΩ hd
  have hρ_split :
      perronRoot (((A + B).comparisonMatrix + Ω)⁻¹ * (Ω + (2 : ℝ) • B.entrywiseAbs)) < 1 :=
    hM.perronRoot_inv_mul_lt_one_of_isMSplitting hsplit
  have hle :
      perronRoot (fOmega A B Ω + gOmega A B Ω) ≤
        perronRoot (((A + B).comparisonMatrix + Ω)⁻¹ * (Ω + (2 : ℝ) • B.entrywiseAbs)) :=
    perronRoot_le_of_entrywise_le (fOmega_add_gOmega_isEntrywiseNonneg A B Ω)
      (fOmega_add_gOmega_le_comparisonMatrix_inv_mul hAB hΩ hd)
  exact hle.trans_lt hρ_split

/-- **$H_+$-matrix convergence theorem for Method 3**: if $A + B$ is an $H_+$-matrix,
$\Omega = \mathrm{diag}(d)$ is a positive diagonal matrix ($d_i > 0$), and
$\langle A + B \rangle - 2|B|$ is a nonsingular $M$-matrix, then Method 3 is globally
convergent. -/
theorem theorem_2_4 {A B Ω : Matrix n n ℝ} (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ}
    (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 < d i)
    (hM : ((A + B).comparisonMatrix - (2 : ℝ) • B.entrywiseAbs).IsNonsingularMMatrix)
    (b : n → ℝ) : Method3Convergent A B Ω b := by
  have hd_nn : ∀ i : n, 0 ≤ d i := fun i ↦ (hd i).le
  obtain ⟨-, hunit, -, -, -⟩ := entrywiseAbs_inv_add_diagonal_le hAB hΩ hd_nn
  exact theorem_2_1 hunit (perronRoot_fOmega_add_gOmega_lt_one_of_isHPlusMatrix hAB hΩ hd_nn hM) b

/-- One step of the reduced linear iteration $y^{k+1} = (A + B + \Omega)^{-1}(\Omega y^k + b)$
obtained when the nonlinear term $2B\max\{0, x^k\}$ in Method 3 vanishes in the nonpositive regime
$x^* \leq 0$. -/
noncomputable def reducedMethod3Step (A B Ω : Matrix n n ℝ) (b y : n → ℝ) : n → ℝ :=
  (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ y + b)

theorem reducedMethod3Step_def (A B Ω : Matrix n n ℝ) (b y : n → ℝ) :
    reducedMethod3Step A B Ω b y = (A + B + Ω)⁻¹ *ᵥ (Ω *ᵥ y + b) := by rfl

@[simp]
theorem reducedMethod3Step_eq_method3Step_zero_B (A B Ω : Matrix n n ℝ) (b y : n → ℝ) :
    reducedMethod3Step A B Ω b y = method3Step (A + B) 0 Ω b y := by
  simp [reducedMethod3Step_def, method3Step_def]

/-- The iteration sequence $\{y^k\}_{k=0}^\infty$ generated by the reduced linear iteration
$y^{k+1} = (A + B + \Omega)^{-1}(\Omega y^k + b)$. -/
noncomputable def reducedMethod3Seq (A B Ω : Matrix n n ℝ) (b y₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => y₀
  | k + 1 => reducedMethod3Step A B Ω b (reducedMethod3Seq A B Ω b y₀ k)

@[simp, grind =]
theorem reducedMethod3Seq_zero (A B Ω : Matrix n n ℝ) (b y₀ : n → ℝ) :
    reducedMethod3Seq A B Ω b y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem reducedMethod3Seq_succ (A B Ω : Matrix n n ℝ) (b y₀ : n → ℝ) (k : ℕ) :
    reducedMethod3Seq A B Ω b y₀ (k + 1) =
      reducedMethod3Step A B Ω b (reducedMethod3Seq A B Ω b y₀ k) := by rfl

theorem reducedMethod3Seq_eq_method3Seq_zero_B (A B Ω : Matrix n n ℝ) (b y₀ : n → ℝ) (k : ℕ) :
    reducedMethod3Seq A B Ω b y₀ k = method3Seq (A + B) 0 Ω b y₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- When $A + B$ is an $H_+$-matrix and $\Omega = \mathrm{diag}(d)$ has nonnegative diagonal
entries, the reduced modulus matrix $f_\Omega = |(A + B + \Omega)^{-1}\Omega|$ has spectral radius
$\rho(f_\Omega) < 1$. -/
theorem perronRoot_fOmega_lt_one_of_isHPlusMatrix {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 ≤ d i) :
    perronRoot (fOmega A B Ω) < 1 := by
  have h0 : perronRoot (fOmega (A + B) 0 Ω + gOmega (A + B) 0 Ω) < 1 := by
    refine perronRoot_fOmega_add_gOmega_lt_one_of_isHPlusMatrix (A := A + B) (B := 0) (Ω := Ω)
      (by simpa using hAB) hΩ hd ?_
    have hzero : (0 : Matrix n n ℝ).entrywiseAbs = 0 := by ext i j; simp [entrywiseAbs_apply]
    simpa [hzero] using hAB.isHMatrix.isNonsingularMMatrix
  have hfg : fOmega (A + B) 0 Ω + gOmega (A + B) 0 Ω = fOmega A B Ω := by
    ext i j
    simp [fOmega_apply, gOmega_apply]
  rwa [hfg] at h0

/-- When $A + B$ is an $H_+$-matrix and $\Omega = \mathrm{diag}(d)$ is a positive diagonal matrix,
the reduced linear iteration $y^{k+1} = (A + B + \Omega)^{-1}(\Omega y^k + b)$ converges from
every initial vector $y^0 \in \mathbb{R}^n$ to $(A + B)^{-1}b$, and if $(A + B)^{-1}b \leq 0$, its
limit is a solution of the GAVE $Ax - B|x| = b$. -/
theorem tendsto_reducedMethod3Seq_of_isHPlusMatrix {A B Ω : Matrix n n ℝ}
    (hAB : (A + B).IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 < d i)
    (b : n → ℝ) :
    (∀ y₀ : n → ℝ, Tendsto (reducedMethod3Seq A B Ω b y₀) atTop (𝓝 ((A + B)⁻¹ *ᵥ b))) ∧
      ((A + B)⁻¹ *ᵥ b ≤ 0 → IsGAVESolution A B b ((A + B)⁻¹ *ᵥ b)) := by
  have hconv : Method3Convergent (A + B) 0 Ω b := by
    refine theorem_2_4 (A := A + B) (B := 0) (Ω := Ω) (by simpa using hAB) hΩ hd ?_ b
    have hzero : (0 : Matrix n n ℝ).entrywiseAbs = 0 := by ext i j; simp [entrywiseAbs_apply]
    simpa [hzero] using hAB.isHMatrix.isNonsingularMMatrix
  have hdetAB : IsUnit (A + B).det := (A + B).isUnit_iff_isUnit_det.mp hAB.isHMatrix.isUnit
  have hsol_lin : IsGAVESolution (A + B) 0 b ((A + B)⁻¹ *ᵥ b) := by
    rw [isGAVESolution_iff, zero_mulVec, sub_zero, mulVec_mulVec,
      mul_nonsing_inv (A + B) hdetAB, one_mulVec]
  obtain ⟨-, hunit_ABΩ, -, -, -⟩ :=
    entrywiseAbs_inv_add_diagonal_le (A := A + B) (B := 0) (Ω := Ω) (by simpa using hAB) hΩ
      (fun i ↦ (hd i).le)
  refine ⟨fun y₀ ↦ ?_, fun hnonpos ↦ ?_⟩
  · simpa [funext (reducedMethod3Seq_eq_method3Seq_zero_B A B Ω b y₀)] using
      hconv.tendsto_of_isGAVESolution hunit_ABΩ hsol_lin y₀
  · rw [isGAVESolution_iff_add_mulVec_eq_of_nonpos hnonpos, mulVec_mulVec,
      mul_nonsing_inv (A + B) hdetAB, one_mulVec]

end HPlusMatrixCriteria

end Papers.arxiv_2404_11822
