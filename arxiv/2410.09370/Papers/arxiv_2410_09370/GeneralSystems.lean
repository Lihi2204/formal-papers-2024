module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2410_09370.CaputoQuadratic
public import Papers.arxiv_2410_09370.Halanay

/-!
# Linear Matrix Inequality Mittag-Leffler Stability for General Fractional Delay Systems

Formalizes the $2d \times 2d$ linear matrix inequality (LMI) block criterion, the Caputo Lyapunov
differential inequality for $W(t) = x^{\mathrm{T}}(t) x(t)$, subsolution-rate and uniform-rate
Mittag-Leffler stability bounds in both the Euclidean norm and the standing $\ell^1$ norm,
asymptotic convergence of trajectories to the origin, and a two-dimensional sharpness witness for
the $\sqrt{d}$ norm-comparison factor from Section 3.2 of La Van Thinh and Hoang The Tuan,
*A Generalized Fractional Halanay Inequality and Its Applications* (`arXiv:2410.09370`,
`arXiv:2410.09370v1`), proved unconditionally in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2410_09370.lmiBlockMatrix`,
  `Papers.arxiv_2410_09370.lmiBlockMatrix_isSymm`,
  `Papers.arxiv_2410_09370.dotProduct_lmiBlockMatrix_sumElim`,
  `Papers.arxiv_2410_09370.isNegSemidef_lmiBlockMatrix_iff`,
  `Papers.arxiv_2410_09370.isNegDef_lmiBlockMatrix_fin_one`,
  `Papers.arxiv_2410_09370.isNegDef_lmiBlockMatrix_fin_one_scalar`: the $2d \times 2d$ LMI block
  matrix, symmetry, quadratic-form identity, negative semi-definiteness criterion, and $d = 1$
  Sylvester determinant characterizations.
- `Papers.arxiv_2410_09370.sSup_abs_dotProduct_self_eq_euclidNormSq`,
  `Papers.arxiv_2410_09370.bddAbove_and_sSup_lmi_ratio_le_iff`,
  `Papers.arxiv_2410_09370.caputoDeriv_euclidNormSq_delaySystemSol_le_of_lmi`: supremum
  identities and the Caputo Halanay differential inequality
  ${}^C D_{0^+}^\alpha W(t) \le -\gamma(t) W(t) + \sigma(t) \sup_{s \in [t - q(t), t]} W(s)$ for
  $W(t) = x^{\mathrm{T}}(t) x(t)$ on $t > 0$.
- `Papers.arxiv_2410_09370.general_delay_system_bound_of_charFun_nonpos`: Mittag-Leffler decay
  bounds in `euclidNormSq`, `euclidNorm`, and `l1Norm`, together with convergence to $0$, at any
  explicit Halanay subsolution rate $\lambda > 0$.
- `Papers.arxiv_2410_09370.general_delay_system_lmi_euclid_explicit`,
  `Papers.arxiv_2410_09370.general_delay_system_lmi_euclid`,
  `Papers.arxiv_2410_09370.general_delay_system_lmi_l1_explicit`,
  `Papers.arxiv_2410_09370.general_delay_system_lmi_l1`,
  `Papers.arxiv_2410_09370.general_delay_system_lmi_tendsto_zero`: Mittag-Leffler stability and
  asymptotic convergence under proportional LMI damping $\gamma(t) \ge a_0 > 0$ and
  $\sigma(t) / \gamma(t) \le p < 1$.
- `Papers.arxiv_2410_09370.not_general_delay_system_lmi_l1_without_sqrt_dim`: concrete $d = 2$
  system satisfying all hypotheses of `\label{Theorem-LMI}` for which the unscaled $\ell^1$ bound
  without $\sqrt{d}$ fails strictly at $t = 0$ for every $\lambda > 0$.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 3.2:
  - LMI block matrix `\label{LMI}` and quadratic identity (lines 506–510, 522–530):
    `lmiBlockMatrix`, `lmiBlockMatrix_isSymm`, `dotProduct_lmiBlockMatrix_sumElim`,
    `isNegSemidef_lmiBlockMatrix_iff`, `isNegDef_lmiBlockMatrix_fin_one`.
  - Proportional damping ratio `\label{con-theorem2}` (line 513):
    `bddAbove_and_sSup_lmi_ratio_le_iff`.
  - Lyapunov Caputo differential inequality (lines 518–532):
    `caputoDeriv_euclidNormSq_delaySystemSol_le_of_lmi`.
  - LMI Mittag-Leffler stability `\label{Theorem-LMI}` (lines 503–538):
    `general_delay_system_bound_of_charFun_nonpos`, `general_delay_system_lmi_euclid_explicit`,
    `general_delay_system_lmi_euclid`, `general_delay_system_lmi_l1_explicit`,
    `general_delay_system_lmi_l1`.
  - Norm-equivalence asymptotic stability remark (lines 545–547):
    `general_delay_system_lmi_tendsto_zero`.

## Formalization Notes

- In `arXiv:2410.09370v1`, Section 1 (line 154) defines the standing vector norm on $\mathbb{R}^d$
  as the $\ell^1$ norm $\|x\| := \sum_{i=1}^d |x_i|$, whereas the proof of `\label{Theorem-LMI}`
  (lines 518–536) derives the Halanay estimate
  $W(t) \le \sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|\,
  E_\alpha(-\lambda t^\alpha)$ for the squared Euclidean norm $W(t) = x^{\mathrm{T}}(t) x(t)$ and
  takes square roots directly to write
  $\|\Phi(t, \varphi)\| \le \sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}
  \sqrt{E_\alpha(-\lambda t^\alpha)}$ without the Cauchy–Schwarz norm-comparison factor $\sqrt{d}$
  from $\|x\|_1 \le \sqrt{d}\,\|x\|_2$. For $d = 2$ with $\varphi(s) = (1, 1)^{\mathrm{T}}$,
  $\|\Phi(0, \varphi)\|_1 = 2 > \sqrt{2}$ violates the unscaled $\ell^1$ inequality at $t = 0$ for
  every $\lambda > 0$ (`not_general_delay_system_lmi_l1_without_sqrt_dim`). Both the exact
  constant-$1$ Euclidean-norm bound (`general_delay_system_lmi_euclid`) and the sharp $\sqrt{d}$
  standing-$\ell^1$ bound (`general_delay_system_lmi_l1`) are formalized here.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### 1. LMI Block Matrix, Quadratic Form Identity, and `Fin 1` Criterion -/

/-- The $2d \times 2d$ linear matrix inequality block matrix
$\begin{pmatrix} A^{\mathrm{T}} + A + \gamma I_d & B \\ B^{\mathrm{T}} & -\sigma I_d \end{pmatrix}$
indexed by $\mathrm{Fin}\,d \oplus \mathrm{Fin}\,d$. -/
def lmiBlockMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (γ σ : ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (Aᵀ + A + γ • 1) B Bᵀ (-(σ • 1))

lemma lmiBlockMatrix_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (γ σ : ℝ) :
    lmiBlockMatrix A B γ σ = Matrix.fromBlocks (Aᵀ + A + γ • 1) B Bᵀ (-(σ • 1)) := rfl

@[simp, grind =] theorem lmiBlockMatrix_apply₁₁ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (i j : Fin d) :
    lmiBlockMatrix A B γ σ (Sum.inl i) (Sum.inl j) =
      A j i + A i j + γ * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [lmiBlockMatrix_def]

@[simp, grind =] theorem lmiBlockMatrix_apply₁₂ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (i j : Fin d) :
    lmiBlockMatrix A B γ σ (Sum.inl i) (Sum.inr j) = B i j := by
  simp [lmiBlockMatrix_def]

@[simp, grind =] theorem lmiBlockMatrix_apply₂₁ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (i j : Fin d) :
    lmiBlockMatrix A B γ σ (Sum.inr i) (Sum.inl j) = B j i := by
  simp [lmiBlockMatrix_def]

@[simp, grind =] theorem lmiBlockMatrix_apply₂₂ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (i j : Fin d) :
    lmiBlockMatrix A B γ σ (Sum.inr i) (Sum.inr j) =
      -(σ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  simp [lmiBlockMatrix_def]

@[simp, grind =] theorem lmiBlockMatrix_mulVec_sumElim {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (u v : Fin d → ℝ) :
    lmiBlockMatrix A B γ σ *ᵥ Sum.elim u v =
      Sum.elim ((Aᵀ + A + γ • 1) *ᵥ u + B *ᵥ v) (Bᵀ *ᵥ u - σ • v) := by
  rw [lmiBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]

/-- Symmetry $(M)^{\mathrm{T}} = M$ of `lmiBlockMatrix A B γ σ`. -/
theorem lmiBlockMatrix_isSymm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (γ σ : ℝ) :
    (lmiBlockMatrix A B γ σ).IsSymm := by
  rw [Matrix.IsSymm, lmiBlockMatrix_def, Matrix.fromBlocks_transpose]
  simp [add_comm (Aᵀ) A]

@[simp] theorem lmiBlockMatrix_transpose {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (γ σ : ℝ) :
    (lmiBlockMatrix A B γ σ)ᵀ = lmiBlockMatrix A B γ σ :=
  lmiBlockMatrix_isSymm A B γ σ

/-- Exact block quadratic-form identity:
$(u^{\mathrm{T}}, v^{\mathrm{T}})\, \mathrm{lmiBlockMatrix}(A, B, \gamma, \sigma)\,
\binom{u}{v} = 2 u^{\mathrm{T}}(A u + B v) + \gamma u^{\mathrm{T}} u - \sigma v^{\mathrm{T}} v$. -/
theorem dotProduct_lmiBlockMatrix_sumElim {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (γ σ : ℝ) (u v : Fin d → ℝ) :
    dotProduct (Sum.elim u v) (lmiBlockMatrix A B γ σ *ᵥ Sum.elim u v) =
      2 * dotProduct u (A *ᵥ u + B *ᵥ v) + γ * dotProduct u u - σ * dotProduct v v := by
  have hsum : ∀ x₁ y₁ x₂ y₂ : Fin d → ℝ,
      dotProduct (Sum.elim x₁ y₁) (Sum.elim x₂ y₂) = dotProduct x₁ x₂ + dotProduct y₁ y₂ :=
    fun _ _ _ _ ↦ Fintype.sum_sum_type _
  have hAt : dotProduct u (Aᵀ *ᵥ u) = dotProduct u (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hBt : dotProduct v (Bᵀ *ᵥ u) = dotProduct u (B *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [lmiBlockMatrix_mulVec_sumElim, hsum]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hAt, hBt]
  ring

/-- Characterization of negative semi-definiteness of `lmiBlockMatrix A B γ σ` via the coupled
quadratic inequality $2 u^{\mathrm{T}}(A u + B v) + \gamma u^{\mathrm{T}} u -
\sigma v^{\mathrm{T}} v \le 0$ for all $u, v \in \mathbb{R}^d$. -/
theorem isNegSemidef_lmiBlockMatrix_iff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {γ σ : ℝ} :
    IsNegSemidef (lmiBlockMatrix A B γ σ) ↔
      ∀ u v : Fin d → ℝ,
        2 * dotProduct u (A *ᵥ u + B *ᵥ v) + γ * dotProduct u u - σ * dotProduct v v ≤ 0 := by
  rw [isNegSemidef_iff_forall]
  refine ⟨fun h u v ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [dotProduct_lmiBlockMatrix_sumElim] using h (Sum.elim u v)
  · rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm,
      dotProduct_lmiBlockMatrix_sumElim]
    exact h _ _

/-- Characterization of strict negative definiteness of `lmiBlockMatrix A B γ σ` on nonzero pairs
$(u, v) \ne (0, 0)$ in $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem isNegDef_lmiBlockMatrix_iff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {γ σ : ℝ} :
    IsNegDef (lmiBlockMatrix A B γ σ) ↔
      ∀ u v : Fin d → ℝ, (u ≠ 0 ∨ v ≠ 0) →
        2 * dotProduct u (A *ᵥ u + B *ᵥ v) + γ * dotProduct u u - σ * dotProduct v v < 0 := by
  rw [isNegDef_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h z hz ↦ ?_⟩
  · have hne : Sum.elim u v ≠ 0 := by
      rcases huv with hu | hv
      · exact fun h0 ↦ hu (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i))
      · exact fun h0 ↦ hv (funext fun i ↦ by simpa using congrFun h0 (Sum.inr i))
    simpa only [dotProduct_lmiBlockMatrix_sumElim] using h (Sum.elim u v) hne
  · have huv : (z ∘ Sum.inl) ≠ 0 ∨ (z ∘ Sum.inr) ≠ 0 := by
      by_contra hnot; push Not at hnot
      apply hz; ext k; cases k with
      | inl i => exact congrFun hnot.1 i
      | inr i => exact congrFun hnot.2 i
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from (Sum.elim_comp_inl_inr z).symm,
      dotProduct_lmiBlockMatrix_sumElim]
    exact h _ _ huv

/-- One-dimensional ($d = 1$) Sylvester determinant characterization of strict negative
definiteness of the $2 \times 2$ block matrix `lmiBlockMatrix A B γ σ`: negative diagonal entries
$2 A_{00} + \gamma < 0$ and $-\sigma < 0$ together with positive determinant
$(2 A_{00} + \gamma)(-\sigma) - B_{00}^2 > 0$. -/
theorem isNegDef_lmiBlockMatrix_fin_one {A B : Matrix (Fin 1) (Fin 1) ℝ} {γ σ : ℝ} :
    IsNegDef (lmiBlockMatrix A B γ σ) ↔
      2 * A 0 0 + γ < 0 ∧ -σ < 0 ∧ 0 < (2 * A 0 0 + γ) * (-σ) - B 0 0 ^ 2 := by
  have hquad : ∀ u v : Fin 1 → ℝ,
      2 * dotProduct u (A *ᵥ u + B *ᵥ v) + γ * dotProduct u u - σ * dotProduct v v =
        (2 * A 0 0 + γ) * (u 0) ^ 2 + 2 * B 0 0 * (u 0) * (v 0) - σ * (v 0) ^ 2 := fun u v ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.add_apply]
    ring
  rw [isNegDef_lmiBlockMatrix_iff]
  refine ⟨fun h ↦ ?_, fun ⟨_, hneg_σ, hdet⟩ u v huv ↦ ?_⟩
  · have h1 := h (fun _ ↦ 1) 0 (Or.inl fun h0 ↦ one_ne_zero (congrFun h0 0))
    rw [hquad] at h1; simp only [Pi.zero_apply] at h1
    have h2 := h 0 (fun _ ↦ 1) (Or.inr fun h0 ↦ one_ne_zero (congrFun h0 0))
    rw [hquad] at h2; simp only [Pi.zero_apply] at h2
    have hσ : 0 < σ := by linarith
    have h3 := h (fun _ ↦ σ) (fun _ ↦ B 0 0) (Or.inl fun h0 ↦ hσ.ne' (congrFun h0 0))
    rw [hquad] at h3
    have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
    refine ⟨by linarith, by linarith, ?_⟩
    have hident : σ * ((2 * A 0 0 + γ) * σ ^ 2 + 2 * B 0 0 * σ * B 0 0 - σ * B 0 0 ^ 2) =
        -((2 * A 0 0 + γ) * (-σ) - B 0 0 ^ 2) * σ ^ 2 := by ring
    have hmul : σ * ((2 * A 0 0 + γ) * σ ^ 2 + 2 * B 0 0 * σ * B 0 0 - σ * B 0 0 ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hσ h3
    rw [hident] at hmul
    nlinarith
  · have hσ : 0 < σ := neg_neg_iff_pos.mp hneg_σ
    rw [hquad]
    have hsq_id : σ * ((2 * A 0 0 + γ) * (u 0) ^ 2 + 2 * B 0 0 * (u 0) * (v 0) - σ * (v 0) ^ 2) =
        -(((2 * A 0 0 + γ) * (-σ) - B 0 0 ^ 2) * (u 0) ^ 2 + (B 0 0 * u 0 - σ * v 0) ^ 2) := by
      ring
    have hpos_sum : 0 < ((2 * A 0 0 + γ) * (-σ) - B 0 0 ^ 2) * (u 0) ^ 2 +
        (B 0 0 * u 0 - σ * v 0) ^ 2 := by
      by_cases hu0 : u 0 = 0
      · have hv0 : v 0 ≠ 0 := by
          rcases huv with hu | hv
          · exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hu0) hu
          · exact fun hv0 ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hv0)
        rw [hu0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_sub, zero_add, neg_sq]
        exact sq_pos_of_ne_zero (mul_ne_zero hσ.ne' hv0)
      · exact add_pos_of_pos_of_nonneg (mul_pos hdet (sq_pos_of_ne_zero hu0)) (sq_nonneg _)
    nlinarith

/-- Scalar specialization of `isNegDef_lmiBlockMatrix_fin_one` to $1 \times 1$ matrices
$A = (-a)$ and $B = (b)$, characterizing strict negative definiteness of
$\begin{pmatrix} -2a + \gamma & b \\ b & -\sigma \end{pmatrix}$. -/
theorem isNegDef_lmiBlockMatrix_fin_one_scalar {a b γ σ : ℝ} :
    IsNegDef (lmiBlockMatrix (Matrix.of fun _ _ : Fin 1 ↦ -a)
      (Matrix.of fun _ _ : Fin 1 ↦ b) γ σ) ↔
      -2 * a + γ < 0 ∧ -σ < 0 ∧ 0 < (-2 * a + γ) * (-σ) - b ^ 2 := by
  rw [isNegDef_lmiBlockMatrix_fin_one]
  simp only [Matrix.of_apply, mul_neg]
  ring_nf

/-! ### 2. Supremum Identities and Lyapunov Differential Inequality for $W(t) = x^{\mathrm{T}} x$ -/

@[simp, grind =] theorem abs_dotProduct_self_eq_euclidNormSq {d : ℕ} (u : Fin d → ℝ) :
    |dotProduct u u| = euclidNormSq u := by
  rw [← euclidNormSq_def, abs_of_nonneg (euclidNormSq_nonneg u)]

/-- Identity equating $\sup_{s \in S} |\varphi^{\mathrm{T}}(s) \varphi(s)|$ and
$\sup_{s \in S} \mathrm{euclidNormSq}(\varphi(s))$ for any $S \subseteq \mathbb{R}$. -/
theorem sSup_abs_dotProduct_self_eq_euclidNormSq {d : ℕ} (φ : ℝ → Fin d → ℝ) (S : Set ℝ) :
    sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' S) =
      sSup ((fun s ↦ euclidNormSq (φ s)) '' S) := by
  simp only [abs_dotProduct_self_eq_euclidNormSq]

/-- Equivalence between the guarded supremum bound $\sup_{t \ge 0} \sigma(t) / \gamma(t) \le p$
(with `BddAbove` ensuring no totalized `sSup = 0` artifact) and the pointwise ratio bound
$\forall t \ge 0,\; \sigma(t) / \gamma(t) \le p$. -/
theorem bddAbove_and_sSup_lmi_ratio_le_iff {γ σ : ℝ → ℝ} {p : ℝ} :
    (BddAbove ((fun t ↦ σ t / γ t) '' Ici 0) ∧
      sSup ((fun t ↦ σ t / γ t) '' Ici 0) ≤ p) ↔
      ∀ t ≥ 0, σ t / γ t ≤ p := by
  refine ⟨fun ⟨hbdd, hsup⟩ t ht ↦ (le_csSup hbdd ⟨t, ht, rfl⟩).trans hsup, fun h ↦ ?_⟩
  refine ⟨⟨p, ?_⟩, csSup_le ⟨σ 0 / γ 0, 0, le_rfl, rfl⟩ ?_⟩ <;>
  · rintro _ ⟨t, ht, rfl⟩; exact h t ht

private lemma sSup_abs_dotProduct_Icc_nonneg {d : ℕ} {τ : ℝ} {φ : ℝ → Fin d → ℝ}
    (hτ : 0 ≤ τ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    0 ≤ sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0) := by
  rw [sSup_abs_dotProduct_self_eq_euclidNormSq]
  have hbdd : BddAbove ((fun s ↦ euclidNormSq (φ s)) '' Icc (-τ) 0) :=
    (isCompact_Icc.image_of_continuousOn (continuous_euclidNormSq.comp_continuousOn hφ)).bddAbove
  exact (euclidNormSq_nonneg (φ 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, le_rfl⟩, rfl⟩)

/-- **Lyapunov Caputo differential inequality under the LMI criterion**: for the canonical
trajectory $x = \Phi(\cdot, \varphi)$ of ${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t))$
with continuous coefficients, bounded continuous delay $q(t) \in [0, \tau]$, continuous initial
history $\varphi$, $\sigma(t) \ge 0$, and negative semi-definite `lmiBlockMatrix (A t) (B t) (γ t)
(σ t)` on $[0, \infty)$, the quadratic functional $W(t) = x^{\mathrm{T}}(t) x(t)$ is continuous on
$[-\tau, \infty)$, Caputo-differentiable on $(0, \infty)$, and satisfies
${}^C D_{0^+}^\alpha W(t) \le -\gamma(t) W(t) + \sigma(t) \sup_{s \in [t - q(t), t]} W(s)$ for all
$t > 0$. -/
theorem caputoDeriv_euclidNormSq_delaySystemSol_le_of_lmi {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t))) :
    ContinuousOn (fun t ↦ euclidNormSq (delaySystemSol α τ A B q φ t)) (Ici (-τ)) ∧
      (∀ t > 0, CaputoDifferentiableAt α
        (fun s ↦ euclidNormSq (delaySystemSol α τ A B q φ s)) t) ∧
      ∀ t > 0, caputoDeriv α (fun s ↦ euclidNormSq (delaySystemSol α τ A B q φ s)) t ≤
        -γ t * euclidNormSq (delaySystemSol α τ A B q φ t) +
          σ t * sSup ((fun s ↦ euclidNormSq (delaySystemSol α τ A B q φ s)) ''
            Icc (t - q t) t) := by
  let x := delaySystemSol α τ A B q φ
  let W : ℝ → ℝ := fun s ↦ euclidNormSq (x s)
  have hW_cont : ContinuousOn W (Ici (-τ)) :=
    continuous_euclidNormSq.comp_continuousOn
      (continuousOn_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ)
  refine ⟨hW_cont, fun t ht ↦
    (caputoDeriv_euclidNormSq_delaySystemSol_le hα0 hα1 hτ hA hB hq hq_mem hφ ht).1,
    fun t ht ↦ ?_⟩
  have hcap := (caputoDeriv_euclidNormSq_delaySystemSol_le hα0 hα1 hτ hA hB hq hq_mem hφ ht).2
  have hquad := isNegSemidef_lmiBlockMatrix_iff.mp (hlmi t ht.le) (x t) (x (t - q t))
  rw [← euclidNormSq_def (x t), ← euclidNormSq_def (x (t - q t))] at hquad
  have hqt := hq_mem t ht.le
  have hW_bdd : BddAbove (W '' Icc (t - q t) t) :=
    (isCompact_Icc.image_of_continuousOn (hW_cont.mono fun s hs ↦ by
      change -τ ≤ s; linarith [hs.1, hqt.2, ht])).bddAbove
  have hW_lag_le : W (t - q t) ≤ sSup (W '' Icc (t - q t) t) :=
    le_csSup hW_bdd ⟨t - q t, ⟨le_rfl, sub_le_self t hqt.1⟩, rfl⟩
  have hσ_mul : σ t * W (t - q t) ≤ σ t * sSup (W '' Icc (t - q t) t) :=
    mul_le_mul_of_nonneg_left hW_lag_le (hσ_nn t ht.le)
  dsimp only [W, x] at hW_cont hquad hσ_mul ⊢
  linarith

/-! ### 3. Subsolution-Rate LMI Mittag-Leffler Stability and Convergence -/

/-- **Subsolution-rate LMI Mittag-Leffler stability**: if `lmiBlockMatrix (A t) (B t) (γ t) (σ t)`
is negative semi-definite and `halanayCharFun α (γ t) (σ t) (q t) lam ≤ 0` for all $t \ge 0$ at
some $\lambda > 0$, then every trajectory $\Phi(\cdot, \varphi)$ satisfies the squared Euclidean
bound, the constant-$1$ Euclidean-norm bound, the sharp $\sqrt{d}$ standing-$\ell^1$ bound, and
converges to $0$ as $t \to +\infty$. -/
theorem general_delay_system_bound_of_charFun_nonpos {d : ℕ} {α τ lam : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (hlam : 0 < lam) (hchar : ∀ t ≥ 0, halanayCharFun α (γ t) (σ t) (q t) lam ≤ 0)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    (∀ t ≥ 0, euclidNormSq (delaySystemSol α τ A B q φ t) ≤
      sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-lam * t ^ α)) ∧
    (∀ t ≥ 0, euclidNorm (delaySystemSol α τ A B q φ t) ≤
      Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
        Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α))) ∧
    (∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      Real.sqrt (d : ℝ) *
        Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
        Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α))) ∧
    Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) := by
  obtain ⟨hW_cont, hW_diff, hW_fde⟩ :=
    caputoDeriv_euclidNormSq_delaySystemSol_le_of_lmi hα0 hα1 hτ.le hA hB hq hq_mem hφ hσ_nn hlmi
  have hW_init : ∀ s ∈ Icc (-τ) 0,
      euclidNormSq (delaySystemSol α τ A B q φ s) = dotProduct (φ s) (φ s) := fun s hs ↦ by
    rw [delaySystemSol_of_mem_Icc α τ A B q φ hs, euclidNormSq_def]
  have hsq : ∀ t ≥ 0, euclidNormSq (delaySystemSol α τ A B q φ t) ≤
      sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-lam * t ^ α) :=
    halanay_fractional_homog_of_charFun_nonpos hα0 hα1 hτ hW_cont hW_diff hσ_nn hq_mem hW_fde
      hW_init hlam hchar
  have hM_nn : 0 ≤ sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0) :=
    sSup_abs_dotProduct_Icc_nonneg hτ.le hφ
  have heucl : ∀ t ≥ 0, euclidNorm (delaySystemSol α τ A B q φ t) ≤
      Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
        Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)) := fun t ht ↦ by
    rw [euclidNorm_eq_sqrt_euclidNormSq, ← Real.sqrt_mul hM_nn]
    exact Real.sqrt_le_sqrt (hsq t ht)
  have hl1 : ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      Real.sqrt (d : ℝ) *
        Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
        Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)) := fun t ht ↦ by
    rw [mul_assoc]
    exact (l1Norm_le_sqrt_mul_euclidNorm _).trans
      (mul_le_mul_of_nonneg_left (heucl t ht) (Real.sqrt_nonneg _))
  have htend : Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_l1Norm_tendsto_zero]
    let C : ℝ := Real.sqrt (d : ℝ) *
      Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0))
    have hmaj : Tendsto (fun t : ℝ ↦ C * Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)))
        atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.continuous_sqrt.tendsto 0).comp (tendsto_mittagLefflerOne_neg_mul_rpow hα0 hα1 hlam)
      simpa using hsqrt.const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ l1Norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hl1 t ht) hmaj
  exact ⟨hsq, heucl, hl1, htend⟩

/-! ### 4. Proportional-Damping LMI Mittag-Leffler Stability and Asymptotic Convergence -/

private lemma uniformRate_pos_and_charFun_nonpos_c2 {α τ a₀ p : ℝ} {γ σ q : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₀ : 0 < a₀) (hp1 : p < 1)
    (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t) (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ) (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) :
    0 < halanayUniformRate α γ σ q ∧
      ∀ t ≥ 0, halanayCharFun α (γ t) (σ t) (q t) (halanayUniformRate α γ σ q) ≤ 0 := by
  have hlam_pos : 0 < halanayUniformRate α γ σ q :=
    halanayUniformRate_pos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn hq_mem hσγ
  have hhab : ∀ t ≥ 0, σ t < γ t := fun t ht ↦ by
    have hγ_pos : 0 < γ t := ha₀.trans_le (hγ_lb t ht)
    nlinarith [(div_le_iff₀ hγ_pos).mp (hσγ t ht)]
  refine ⟨hlam_pos, fun t ht ↦ ?_⟩
  exact (halanayCharFun_le_zero_iff hα0 hα1 (hσ_nn t ht) (hq_mem t ht).1 (hhab t ht)
    hlam_pos.le).mpr (halanayUniformRate_le_pointwiseRoot hα0 hα1 hσ_nn
      (fun s hs ↦ (hq_mem s hs).1) hhab ht)

/-- **Explicit-rate LMI Mittag-Leffler stability in the Euclidean norm**: under the negative
semi-definite LMI criterion together with $\gamma(t) \ge a_0 > 0$ and $\sigma(t) / \gamma(t) \le
p < 1$ on $[0, \infty)$, the uniform rate $\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,\gamma
\,\sigma\,q$ is strictly positive and
$\|\Phi(t, \varphi)\|_2 \le \sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}
\sqrt{E_\alpha(-\lambda^* t^\alpha)}$ for all $t \ge 0$. -/
theorem general_delay_system_lmi_euclid_explicit {d : ℕ} {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (ha₀ : 0 < a₀) (hp1 : p < 1) (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t)
    (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    0 < halanayUniformRate α γ σ q ∧
      ∀ t ≥ 0, euclidNorm (delaySystemSol α τ A B q φ t) ≤
        Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
          Real.sqrt (Real.mittagLefflerOne α (-halanayUniformRate α γ σ q * t ^ α)) := by
  obtain ⟨hlam, hchar⟩ := uniformRate_pos_and_charFun_nonpos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn
    hq_mem hσγ
  exact ⟨hlam, (general_delay_system_bound_of_charFun_nonpos hα0 hα1 hτ hA hB hq hq_mem hσ_nn
    hlmi hlam hchar hφ).2.1⟩

/-- **Existential-rate LMI Mittag-Leffler stability in the Euclidean norm**: under the negative
semi-definite LMI criterion with $\gamma(t) \ge a_0 > 0$ and $\sigma(t) / \gamma(t) \le p < 1$ on
$[0, \infty)$, there exists $\lambda > 0$ (uniform in $\varphi$) such that
$\|\Phi(t, \varphi)\|_2 \le \sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}
\sqrt{E_\alpha(-\lambda t^\alpha)}$ for all $t \ge 0$. -/
theorem general_delay_system_lmi_euclid {d : ℕ} {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (ha₀ : 0 < a₀) (hp1 : p < 1) (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t)
    (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) :
    ∃ lam > 0, ∀ φ : ℝ → Fin d → ℝ, ContinuousOn φ (Icc (-τ) 0) →
      ∀ t ≥ 0, euclidNorm (delaySystemSol α τ A B q φ t) ≤
        Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
          Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)) := by
  obtain ⟨hlam, hchar⟩ := uniformRate_pos_and_charFun_nonpos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn
    hq_mem hσγ
  exact ⟨halanayUniformRate α γ σ q, hlam, fun φ hφ ↦
    (general_delay_system_bound_of_charFun_nonpos hα0 hα1 hτ hA hB hq hq_mem hσ_nn hlmi hlam
      hchar hφ).2.1⟩

/-- **Explicit-rate LMI Mittag-Leffler stability in the standing $\ell^1$ norm**: under the
negative semi-definite LMI criterion with $\gamma(t) \ge a_0 > 0$ and $\sigma(t) / \gamma(t) \le
p < 1$ on $[0, \infty)$, $\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,\gamma\,\sigma\,q > 0$
and $\|\Phi(t, \varphi)\|_1 \le \sqrt{d}\,
\sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}
\sqrt{E_\alpha(-\lambda^* t^\alpha)}$ for all $t \ge 0$. -/
theorem general_delay_system_lmi_l1_explicit {d : ℕ} {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (ha₀ : 0 < a₀) (hp1 : p < 1) (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t)
    (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    0 < halanayUniformRate α γ σ q ∧
      ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
        Real.sqrt (d : ℝ) *
          Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
          Real.sqrt (Real.mittagLefflerOne α (-halanayUniformRate α γ σ q * t ^ α)) := by
  obtain ⟨hlam, hchar⟩ := uniformRate_pos_and_charFun_nonpos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn
    hq_mem hσγ
  exact ⟨hlam, (general_delay_system_bound_of_charFun_nonpos hα0 hα1 hτ hA hB hq hq_mem hσ_nn
    hlmi hlam hchar hφ).2.2.1⟩

/-- **Existential-rate LMI Mittag-Leffler stability in the standing $\ell^1$ norm**: under the
negative semi-definite LMI criterion with $\gamma(t) \ge a_0 > 0$ and $\sigma(t) / \gamma(t) \le
p < 1$ on $[0, \infty)$, there exists $\lambda > 0$ (uniform in $\varphi$) such that
$\|\Phi(t, \varphi)\|_1 \le \sqrt{d}\,
\sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}
\sqrt{E_\alpha(-\lambda t^\alpha)}$ for all $t \ge 0$. -/
theorem general_delay_system_lmi_l1 {d : ℕ} {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (ha₀ : 0 < a₀) (hp1 : p < 1) (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t)
    (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) :
    ∃ lam > 0, ∀ φ : ℝ → Fin d → ℝ, ContinuousOn φ (Icc (-τ) 0) →
      ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
        Real.sqrt (d : ℝ) *
          Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
          Real.sqrt (Real.mittagLefflerOne α (-lam * t ^ α)) := by
  obtain ⟨hlam, hchar⟩ := uniformRate_pos_and_charFun_nonpos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn
    hq_mem hσγ
  exact ⟨halanayUniformRate α γ σ q, hlam, fun φ hφ ↦
    (general_delay_system_bound_of_charFun_nonpos hα0 hα1 hτ hA hB hq hq_mem hσ_nn hlmi hlam
      hchar hφ).2.2.1⟩

/-- **Norm-independent asymptotic convergence to the origin**: under the LMI stability criterion
with $\gamma(t) \ge a_0 > 0$ and $\sigma(t) / \gamma(t) \le p < 1$, every trajectory
$\Phi(\cdot, \varphi)$ with continuous initial history converges to $0 \in \mathbb{R}^d$ as
$t \to +\infty$. -/
theorem general_delay_system_lmi_tendsto_zero {d : ℕ} {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q γ σ : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hσ_nn : ∀ t ≥ 0, 0 ≤ σ t)
    (hlmi : ∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t)))
    (ha₀ : 0 < a₀) (hp1 : p < 1) (hγ_lb : ∀ t ≥ 0, a₀ ≤ γ t)
    (hσγ : ∀ t ≥ 0, σ t / γ t ≤ p) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) := by
  obtain ⟨hlam, hchar⟩ := uniformRate_pos_and_charFun_nonpos_c2 hα0 hα1 ha₀ hp1 hγ_lb hσ_nn
    hq_mem hσγ
  exact (general_delay_system_bound_of_charFun_nonpos hα0 hα1 hτ hA hB hq hq_mem hσ_nn hlmi hlam
    hchar hφ).2.2.2

/-! ### 5. Two-Dimensional Sharpness Counterexample for the Standing $\ell^1$ Norm -/

/-- **Sharpness of the $\sqrt{d}$ factor in the standing $\ell^1$ norm ($d = 2$)**: the concrete
two-dimensional system with $\alpha = 1$, $\tau = 1$, $A(t) = -I_2$, $B(t) = 0$, $q(t) = 1$,
$\gamma(t) = 1$, $\sigma(t) = 0$, $a_0 = 1$, $p = 0$, and constant history
$\varphi(s) = (1, 1)^{\mathrm{T}}$ satisfies every standing and local hypothesis of the LMI
stability theorem, yet at $t = 0$ for every $\lambda > 0$ we have
$\sqrt{\sup_{s \in [-\tau, 0]} |\varphi^{\mathrm{T}}(s)\varphi(s)|}\,
\sqrt{E_\alpha(-\lambda \cdot 0^\alpha)} = \sqrt{2} < 2 = \|\Phi(0, \varphi)\|_1$. -/
theorem not_general_delay_system_lmi_l1_without_sqrt_dim :
    ∃ (α τ : ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (q γ σ : ℝ → ℝ) (a₀ p : ℝ)
      (φ : ℝ → Fin 2 → ℝ),
      0 < α ∧ α ≤ 1 ∧ 0 < τ ∧
      ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
      ContinuousOn q (Ici 0) ∧ (∀ t ≥ 0, q t ∈ Icc 0 τ) ∧
      ContinuousOn γ (Ici 0) ∧ ContinuousOn σ (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ γ t) ∧ (∀ t ≥ 0, 0 ≤ σ t) ∧
      (∀ t ≥ 0, IsNegSemidef (lmiBlockMatrix (A t) (B t) (γ t) (σ t))) ∧
      0 < a₀ ∧ p < 1 ∧ (∀ t ≥ 0, a₀ ≤ γ t) ∧
      BddAbove ((fun t ↦ σ t / γ t) '' Ici 0) ∧
      sSup ((fun t ↦ σ t / γ t) '' Ici 0) ≤ p ∧
      (∀ t ≥ 0, σ t / γ t ≤ p) ∧
      ContinuousOn φ (Icc (-τ) 0) ∧
      ∀ lam > 0,
        Real.sqrt (sSup ((fun s ↦ |dotProduct (φ s) (φ s)|) '' Icc (-τ) 0)) *
          Real.sqrt (Real.mittagLefflerOne α (-lam * (0 : ℝ) ^ α)) <
            l1Norm (delaySystemSol α τ A B q φ 0) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let φ : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  refine ⟨1, 1, A, B, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, 1, 0, φ,
    zero_lt_one, le_rfl, zero_lt_one,
    continuousOn_const, continuousOn_const,
    continuousOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    continuousOn_const, continuousOn_const,
    fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl,
    fun _ _ ↦ ?_,
    zero_lt_one, zero_lt_one, fun _ _ ↦ le_rfl,
    ?_, ?_, fun _ _ ↦ by norm_num,
    continuousOn_const, fun lam _ ↦ ?_⟩
  · rw [isNegSemidef_lmiBlockMatrix_iff]
    intro u v
    simp only [A, B, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      dotProduct_neg, one_mul, zero_mul, sub_zero]
    have hu : 0 ≤ dotProduct u u := by rw [← euclidNormSq_def]; exact euclidNormSq_nonneg u
    linarith
  · exact (bddAbove_and_sSup_lmi_ratio_le_iff (γ := fun _ ↦ 1) (σ := fun _ ↦ 0) (p := 0)).mpr
      (fun _ _ ↦ by norm_num) |>.1
  · exact (bddAbove_and_sSup_lmi_ratio_le_iff (γ := fun _ ↦ 1) (σ := fun _ ↦ 0) (p := 0)).mpr
      (fun _ _ ↦ by norm_num) |>.2
  · have hφ_dot : ∀ s : ℝ, |dotProduct (φ s) (φ s)| = 2 := fun s ↦ by
      simp only [φ, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have himg : ((fun s : ℝ ↦ |dotProduct (φ s) (φ s)|) '' Icc (-1 : ℝ) 0) = {(2 : ℝ)} := by
      simp_rw [hφ_dot]
      exact Set.Nonempty.image_const (nonempty_Icc.mpr (by norm_num)) (2 : ℝ)
    have hl1_val : l1Norm (delaySystemSol 1 1 A B (fun _ ↦ 1) φ 0) = 2 := by
      rw [delaySystemSol_of_mem_Icc 1 1 A B (fun _ ↦ 1) φ ⟨by norm_num, le_rfl⟩, l1Norm_def,
        Fin.sum_univ_two]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [himg, csSup_singleton, Real.rpow_one, mul_zero, Real.mittagLefflerOne_zero, Real.sqrt_one,
      mul_one, hl1_val]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2410_09370
