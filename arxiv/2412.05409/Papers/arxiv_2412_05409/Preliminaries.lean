module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Xavier Luciani, Sebastian
   Miron, Yassine Zniyed, "Multilinear Analysis of Quaternion Arrays: Theory and Computation",
   arXiv:2412.05409, https://arxiv.org/abs/2412.05409, DOI: https://doi.org/10.1137/24m1715532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalRank
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Preliminaries on Quaternions and Quaternion Linear Algebra

Formalization of Section 2 ("Preliminaries") of J. Flamant, X. Luciani, S. Miron, and Y. Zniyed,
*"Multilinear Analysis of Quaternion Arrays: Theory and Computation"* (`arXiv:2412.05409`), using
canonical carriers (`ℍ[ℝ]`, `Matrix`, `Quaternion.cFst`, `Quaternion.cSnd`, `Matrix.quatToComplex`,
`Module.kruskalRank`).

## Main declarations

* **Polar form**: `quatExp`, `quatArg`, `polar_eq_norm_smul_quatExp_quatArg`, `polar_unique`.
* **Quaternion matrix & array products**: `directMul`, `reverseMul`, `directKron`, `reverseKron`,
  `khatriRao`, `reverseKhatriRao`, `hadamardProd`, and their transposition, conjugation,
  conjugate-transposition, and real-factor identities.
* **Complex adjoints**: `directAdj`, `reverseAdj`, `colAdjEquiv`, `directAdjCol`, `reverseAdjCol`,
  `directAdjColBlock`, `reverseAdjColBlock`, `colAdjPermMatrix`, and their algebraic and rank
  properties.
* **Left/right spans, ranks, Kruskal ranks, and `k'`-rank**: `leftColSpan`, `rightColSpan`,
  `leftRank`, `rightRank`, `rank_directAdj_eq_two_mul_rightRank`,
  `rank_reverseAdj_eq_two_mul_leftRank`, `leftKruskalRank`, `rightKruskalRank`,
  `matrixKruskalRank`, `kpRank`, `kpRankUniform`,
  `rightKruskalRank_eq_kpRankUniform_directAdjCol`,
  `leftKruskalRank_eq_kpRankUniform_reverseAdjCol`, and separation witness
  `exists_matrix_rightRank_ne_leftRank`.

## Source correspondence

* `main.tex` (`\label{sec:preliminary}`):
  - Polar form & `\label{eq:CD_decomposition}`: `quatExp`, `quatArg`,
    `polar_eq_norm_smul_quatExp_quatArg`, `polar_unique` (with `Quaternion.cFst`,
    `Quaternion.cSnd`, `Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j`).
  - `\label{eq:left_matrix_mul}`, `\label{eq:right_matrix_mul}`, Kronecker/Khatri–Rao/Hadamard:
    `directMul`, `reverseMul`, `transpose_directMul`, `transpose_reverseMul`, `conj_directMul`,
    `conj_reverseMul`, `conjTranspose_directMul`, `conjTranspose_reverseMul`, `directKron`,
    `reverseKron`, `khatriRao`, `reverseKhatriRao`, `hadamardProd`.
  - `\label{subsub:complex_adjoints}`, `\label{eq:left_complexAdjointMatrix}`,
    `\label{eq:right_complexAdjointMatrix}`, `\label{prop:complexAdjointProperties}`,
    `\label{remark:permuted_adjc}`, `\label{eq:definition_adjC_permuted}`: `directAdj`,
    `reverseAdj`, `directAdj_one`, `reverseAdj_one`, `directAdj_add`, `reverseAdj_add`,
    `directAdj_directMul`, `reverseAdj_reverseMul`, `directAdj_conjTranspose`,
    `reverseAdj_conjTranspose`, `directAdj_eq_reverseAdj_transpose`,
    `reverseAdj_eq_directAdj_transpose`, `directAdjCol`, `reverseAdjCol`,
    `directAdj_eq_directAdjCol_mul_perm`, `reverseAdj_eq_reverseAdjCol_mul_perm`.
  - `\label{subsub:rank_krank_quat_mat}`, `\label{eq:def:lspan}`, `\label{eq:def:rspan}`,
    `\label{prop:left_right_ranks_complex_adj}`, `\label{prop:rankA}`,
    `\label{def:krank_quaternion}`, `\label{def:kp}`, `\label{lemma:kprank_krank_quat}`:
    `leftColSpan`, `rightColSpan`, `leftRank`, `rightRank`, `leftRank_le_min`, `rightRank_le_min`,
    `rank_directAdj_eq_two_mul_rightRank`, `rank_reverseAdj_eq_two_mul_leftRank`,
    `rightRank_eq_iff_rank_directAdj_eq`, `leftRank_eq_iff_rank_reverseAdj_eq`,
    `leftKruskalRank`, `rightKruskalRank`, `matrixKruskalRank`, `kpRank`, `kpRankUniform`,
    `kpRankUniform_eq_kpRank`, `rightKruskalRank_eq_kpRankUniform_directAdjCol`,
    `leftKruskalRank_eq_kpRankUniform_reverseAdjCol`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2412_05409

/-! ### 1. Quaternion exponential and polar form -/

section PolarForm

private lemma norm_sq_eq_re_sq_add_norm_im_sq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := by
  rw [sq ‖q‖, sq ‖q.im‖, ← Quaternion.normSq_eq_norm_mul_self,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def']
  change q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 =
    q.re ^ 2 + (0 ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
  ring

private lemma normSq_coe_add_smul_of_re_eq_zero (a b : ℝ) {q : ℍ[ℝ]} (hq : q.re = 0) :
    Quaternion.normSq ((a : ℍ[ℝ]) + b • q) = a ^ 2 + b ^ 2 * ‖q‖ ^ 2 := by
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.normSq_def']
  simp [hq]
  ring

private lemma im_eq_self_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) : q.im = q := by
  ext <;> simp [hq]

private lemma star_smul_real (b : ℝ) (q : ℍ[ℝ]) : star (b • q) = b • star q := by
  ext <;> simp

private lemma star_eq_neg_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) : star q = -q := by
  ext <;> simp [hq]

private lemma norm_basisI : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
  have hsq : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ * ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num
  nlinarith [norm_nonneg (⟨0, 1, 0, 0⟩ : ℍ[ℝ])]

/-- The quaternion exponential map
$\exp(q) = e^{\mathrm{Re}(q)} \left(\cos \|\mathrm{Im}(q)\| +
\frac{\sin \|\mathrm{Im}(q)\|}{\|\mathrm{Im}(q)\|} \mathrm{Im}(q)\right)$ on `ℍ[ℝ]`,
with continuous extension `1` for the sinc factor when `‖q.im‖ = 0`. -/
noncomputable def quatExp (q : ℍ[ℝ]) : ℍ[ℝ] :=
  Real.exp q.re •
    ((Real.cos ‖q.im‖ : ℍ[ℝ]) +
      (if ‖q.im‖ = 0 then (1 : ℝ) else Real.sin ‖q.im‖ / ‖q.im‖) • q.im)

theorem quatExp_def (q : ℍ[ℝ]) :
    quatExp q = Real.exp q.re •
      ((Real.cos ‖q.im‖ : ℍ[ℝ]) +
        (if ‖q.im‖ = 0 then (1 : ℝ) else Real.sin ‖q.im‖ / ‖q.im‖) • q.im) := rfl

@[simp] theorem quatExp_zero : quatExp 0 = 1 := by simp [quatExp]

/-- Closed form of `quatExp` on a pure quaternion (`q.re = 0`). -/
theorem quatExp_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) :
    quatExp q =
      (Real.cos ‖q‖ : ℍ[ℝ]) + (if ‖q‖ = 0 then (0 : ℝ) else Real.sin ‖q‖ / ‖q‖) • q := by
  rw [quatExp, hq, Real.exp_zero, one_smul, im_eq_self_of_re_eq_zero hq]
  split_ifs with h
  · simp [norm_eq_zero.mp h]
  · rfl

private lemma quatExp_re_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) :
    (quatExp q).re = Real.cos ‖q‖ := by
  rw [quatExp_of_re_eq_zero hq]; split_ifs <;> simp [hq]

private lemma quatExp_im_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) :
    (quatExp q).im = (if ‖q‖ = 0 then (0 : ℝ) else Real.sin ‖q‖ / ‖q‖) • q := by
  rw [quatExp_of_re_eq_zero hq]; split_ifs <;> ext <;> simp [hq]

/-- Every pure quaternion exponentiates to a unit quaternion (`‖quatExp q‖ = 1`). -/
theorem norm_quatExp_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) : ‖quatExp q‖ = 1 := by
  have hnsq : Quaternion.normSq (quatExp q) = 1 := by
    rw [quatExp_of_re_eq_zero hq, normSq_coe_add_smul_of_re_eq_zero _ _ hq]
    split_ifs with h
    · simp [h]
    · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h), Real.cos_sq_add_sin_sq]
  rw [Quaternion.normSq_eq_norm_mul_self] at hnsq
  nlinarith [norm_nonneg (quatExp q)]

/-- On pure quaternions, negating the argument conjugates `quatExp`. -/
theorem quatExp_neg_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) :
    quatExp (-q) = star (quatExp q) := by
  have hneg : (-q).re = 0 := by simp [hq]
  rw [quatExp_of_re_eq_zero hneg, quatExp_of_re_eq_zero hq, norm_neg, star_add,
    Quaternion.star_coe, star_smul_real, star_eq_neg_of_re_eq_zero hq]

/-- Right inverse identity `quatExp q * quatExp (-q) = 1` for pure quaternions. -/
theorem quatExp_mul_quatExp_neg_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) :
    quatExp q * quatExp (-q) = 1 := by
  rw [quatExp_neg_of_pure hq, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    norm_quatExp_of_pure hq]
  simp

/-- Left inverse identity `quatExp (-q) * quatExp q = 1` for pure quaternions. -/
theorem quatExp_neg_mul_quatExp_of_pure {q : ℍ[ℝ]} (hq : q.re = 0) :
    quatExp (-q) * quatExp q = 1 := by
  rw [quatExp_neg_of_pure hq, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    norm_quatExp_of_pure hq]
  simp

/-- A pure quaternion of norm at most `π` exponentiates to `1` if and only if it is `0`. -/
theorem quatExp_eq_one_iff_of_norm_lt_pi {q : ℍ[ℝ]} (hq : q.re = 0) (hnorm : ‖q‖ ≤ Real.pi) :
    quatExp q = 1 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quatExp_zero]⟩
  have hcos : Real.cos ‖q‖ = Real.cos 0 := by
    rw [← quatExp_re_of_pure hq, h, QuaternionAlgebra.re_one, Real.cos_zero]
  exact norm_eq_zero.mp (Real.injOn_cos ⟨norm_nonneg q, hnorm⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos)

/-- A pure quaternion of norm at most `π` exponentiates to `-1` if and only if its norm is `π`. -/
theorem quatExp_eq_neg_one_iff_of_norm_le_pi {q : ℍ[ℝ]} (hq : q.re = 0) (hnorm : ‖q‖ ≤ Real.pi) :
    quatExp q = -1 ↔ ‖q‖ = Real.pi := by
  constructor
  · intro h
    have hcos : Real.cos ‖q‖ = Real.cos Real.pi := by
      rw [← quatExp_re_of_pure hq, h, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one,
        Real.cos_pi]
    exact Real.injOn_cos ⟨norm_nonneg q, hnorm⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos
  · intro h; rw [quatExp_of_re_eq_zero hq, h]; simp [Real.pi_ne_zero]

/-- Injectivity of `quatExp` on the open ball of radius `π` in the pure quaternions. -/
theorem quatExp_eq_quatExp_iff_of_norm_lt_pi {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (hpn : ‖p‖ < Real.pi) (hqn : ‖q‖ < Real.pi) :
    quatExp p = quatExp q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hcos : Real.cos ‖p‖ = Real.cos ‖q‖ := by
    rw [← quatExp_re_of_pure hp, ← quatExp_re_of_pure hq, h]
  have hnorm : ‖p‖ = ‖q‖ :=
    Real.injOn_cos ⟨norm_nonneg p, hpn.le⟩ ⟨norm_nonneg q, hqn.le⟩ hcos
  by_cases hp0 : ‖p‖ = 0
  · rw [norm_eq_zero.mp hp0, norm_eq_zero.mp (hnorm.symm.trans hp0)]
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    have hc : Real.sin ‖p‖ / ‖p‖ ≠ 0 :=
      div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hp_pos hpn).ne' hp0
    have him : (quatExp p).im = (quatExp q).im := congrArg Quaternion.im h
    rw [quatExp_im_of_pure hp, quatExp_im_of_pure hq, ← hnorm] at him
    simp only [hp0, ↓reduceIte] at him
    exact (smul_right_inj hc).mp him

/-- Principal pure argument $\arg(q) \in \mathrm{Im}(\mathbb{H})$ of a quaternion `q : ℍ[ℝ]`,
so that $q = |q| \exp(\arg q)$ and `‖quatArg q‖ ≤ π`. On negative real scalars, the canonical
axis `i = ⟨0, 1, 0, 0⟩` is chosen; on nonnegative real scalars, `quatArg q = 0`. -/
noncomputable def quatArg (q : ℍ[ℝ]) : ℍ[ℝ] :=
  if ‖q.im‖ ≠ 0 then Real.arccos (q.re / ‖q‖) • (‖q.im‖⁻¹ • q.im)
  else if q.re < 0 then Real.pi • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) else 0

theorem quatArg_def (q : ℍ[ℝ]) :
    quatArg q =
      if ‖q.im‖ ≠ 0 then Real.arccos (q.re / ‖q‖) • (‖q.im‖⁻¹ • q.im)
      else if q.re < 0 then Real.pi • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) else 0 := rfl

/-- The principal quaternion argument `quatArg q` is always purely imaginary. -/
@[simp] theorem quatArg_re (q : ℍ[ℝ]) : (quatArg q).re = 0 := by
  rw [quatArg]; split_ifs <;> simp

private lemma abs_re_div_norm_lt_one {q : ℍ[ℝ]} (him : q.im ≠ 0) :
    -1 < q.re / ‖q‖ ∧ q.re / ‖q‖ < 1 := by
  have him_pos : 0 < ‖q.im‖ := norm_pos_iff.mpr him
  have hsq : ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := norm_sq_eq_re_sq_add_norm_im_sq q
  have hq_pos : 0 < ‖q‖ := by
    have : 0 < ‖q‖ ^ 2 := by nlinarith [sq_nonneg q.re, sq_pos_of_pos him_pos]
    nlinarith [norm_nonneg q]
  have hlt : |q.re| < ‖q‖ := by
    have : |q.re| ^ 2 < ‖q‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_pos_of_pos him_pos]
    nlinarith [abs_nonneg q.re, norm_nonneg q]
  rw [abs_lt] at hlt
  exact ⟨(lt_div_iff₀ hq_pos).mpr (by linarith), (div_lt_iff₀ hq_pos).mpr (by linarith)⟩

private lemma norm_quatArg_of_im_ne_zero {q : ℍ[ℝ]} (him : q.im ≠ 0) :
    ‖quatArg q‖ = Real.arccos (q.re / ‖q‖) := by
  have hnim : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr him
  rw [quatArg]
  simp only [hnim, ne_eq, not_false_eq_true, ↓reduceIte, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.arccos_nonneg _), abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnim, mul_one]

/-- The norm of `quatArg q` is always at most `π`. -/
theorem norm_quatArg_le_pi (q : ℍ[ℝ]) : ‖quatArg q‖ ≤ Real.pi := by
  by_cases him : q.im ≠ 0
  · rw [norm_quatArg_of_im_ne_zero him]; exact Real.arccos_le_pi _
  · have hnim : ‖q.im‖ = 0 := by rw [not_not.mp him, norm_zero]
    rw [quatArg]; simp only [hnim, ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_basisI, mul_one]
    · simp [Real.pi_pos.le]

/-- Outside the negative real axis (`q.im ≠ 0 ∨ 0 ≤ q.re`), `‖quatArg q‖ < π`. -/
theorem norm_quatArg_lt_pi_of_not_neg_real {q : ℍ[ℝ]} (hq : q.im ≠ 0 ∨ 0 ≤ q.re) :
    ‖quatArg q‖ < Real.pi := by
  by_cases him : q.im ≠ 0
  · rw [norm_quatArg_of_im_ne_zero him, Real.arccos_lt_pi]; exact (abs_re_div_norm_lt_one him).1
  · have hnim : ‖q.im‖ = 0 := by rw [not_not.mp him, norm_zero]
    rw [quatArg]; simp [hnim, not_lt.mpr (hq.resolve_left him), Real.pi_pos]

/-- Polar decomposition of any real quaternion: $q = |q| \exp(\arg q)$. -/
theorem polar_eq_norm_smul_quatExp_quatArg (q : ℍ[ℝ]) :
    q = ‖q‖ • quatExp (quatArg q) := by
  by_cases him : q.im ≠ 0
  · have hbounds := abs_re_div_norm_lt_one him
    have him_pos : 0 < ‖q.im‖ := norm_pos_iff.mpr him
    have hsq : ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := norm_sq_eq_re_sq_add_norm_im_sq q
    have hq_pos : 0 < ‖q‖ := by
      have : 0 < ‖q‖ ^ 2 := by nlinarith [sq_nonneg q.re, sq_pos_of_pos him_pos]
      nlinarith [norm_nonneg q]
    set θ : ℝ := Real.arccos (q.re / ‖q‖)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hbounds.2
    have hcos : Real.cos θ = q.re / ‖q‖ := Real.cos_arccos hbounds.1.le hbounds.2.le
    have hsin : Real.sin θ = ‖q.im‖ / ‖q‖ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (q.re / ‖q‖) ^ 2 = (‖q.im‖ / ‖q‖) ^ 2 := by field_simp [hq_pos.ne']; linarith
      rw [h1, Real.sqrt_sq (div_nonneg him_pos.le hq_pos.le)]
    rw [quatExp_of_re_eq_zero (quatArg_re q), norm_quatArg_of_im_ne_zero him]
    change q = ‖q‖ • ((Real.cos θ : ℍ[ℝ]) + (if θ = 0 then (0 : ℝ) else Real.sin θ / θ) • quatArg q)
    simp only [hθ_pos.ne', ↓reduceIte, hcos, hsin]
    rw [quatArg]
    simp only [him_pos.ne', ne_eq, not_false_eq_true, ↓reduceIte, smul_add, smul_smul]
    have hre_coeff : ‖q‖ • ((q.re / ‖q‖ : ℝ) : ℍ[ℝ]) = (q.re : ℍ[ℝ]) := by
      rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, mul_div_cancel₀ _ hq_pos.ne']
    have him_coeff : ‖q‖ * (‖q.im‖ / ‖q‖ / θ * (θ * ‖q.im‖⁻¹)) = 1 := by
      field_simp [hq_pos.ne', hθ_pos.ne', him_pos.ne']
    rw [hre_coeff, him_coeff, one_smul, Quaternion.re_add_im]
  · push Not at him
    have hnim : ‖q.im‖ = 0 := by rw [him, norm_zero]
    have hq_coe : q = (q.re : ℍ[ℝ]) := by conv_lhs => rw [← Quaternion.re_add_im q, him, add_zero]
    by_cases hneg : q.re < 0
    · have hnorm_arg : ‖quatArg q‖ = Real.pi := by
        rw [quatArg]; simp only [hnim, ne_eq, not_true_eq_false, ↓reduceIte, hneg, norm_smul,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_basisI, mul_one]
      have hexp : quatExp (quatArg q) = -1 :=
        (quatExp_eq_neg_one_iff_of_norm_le_pi (quatArg_re q) hnorm_arg.le).mpr hnorm_arg
      have hnorm_q : ‖q‖ = -q.re := by
        conv_lhs => rw [hq_coe]
        rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_of_neg hneg]
      rw [hexp, hnorm_q, smul_neg, neg_smul, neg_neg]
      conv_lhs => rw [hq_coe]
      ext <;> simp
    · have harg0 : quatArg q = 0 := by rw [quatArg]; simp [hnim, hneg]
      have hnorm_q : ‖q‖ = q.re := by
        conv_lhs => rw [hq_coe]
        rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (not_lt.mp hneg)]
      rw [harg0, quatExp_zero, hnorm_q]
      conv_lhs => rw [hq_coe]
      ext <;> simp

/-- For every nonzero quaternion `q`, `quatExp (quatArg q)` is the unit direction `‖q‖⁻¹ • q`. -/
theorem quatExp_quatArg_eq_inv_norm_smul {q : ℍ[ℝ]} (hq : q ≠ 0) :
    quatExp (quatArg q) = ‖q‖⁻¹ • q := by
  have h := congrArg (‖q‖⁻¹ • ·) (polar_eq_norm_smul_quatExp_quatArg q)
  rw [inv_smul_smul₀ (norm_ne_zero_iff.mpr hq)] at h
  exact h.symm

/-- On negative real scalars, `quatArg` evaluates to `π • i`. -/
theorem quatArg_neg_real {r : ℝ} (hr : r < 0) :
    quatArg (r : ℍ[ℝ]) = Real.pi • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
  rw [quatArg]; simp [Quaternion.im_coe, hr]

/-- On nonnegative real scalars, `quatArg` evaluates to `0`. -/
theorem quatArg_pos_real {r : ℝ} (hr : 0 ≤ r) : quatArg (r : ℍ[ℝ]) = 0 := by
  rw [quatArg]; simp [Quaternion.im_coe, not_lt.mpr hr]

/-- Scaling by a strictly positive real number preserves `quatArg`. -/
theorem quatArg_mul_pos_real {r : ℝ} (hr : 0 < r) (q : ℍ[ℝ]) :
    quatArg (r • q) = quatArg q := by
  have hne : r ≠ 0 := hr.ne'
  have him_smul : (r • q).im = r • q.im := by ext <;> simp
  by_cases him : q.im ≠ 0
  · have hnim : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr him
    have hmul : r * ‖q.im‖ ≠ 0 := mul_ne_zero hne hnim
    rw [quatArg, quatArg]
    simp only [him_smul, QuaternionAlgebra.re_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      smul_eq_mul, hmul, hnim, ne_eq, not_false_eq_true, ↓reduceIte, mul_div_mul_left _ _ hne,
      mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · push Not at him
    have hnim : ‖q.im‖ = 0 := by rw [him, norm_zero]
    have hiff : r * q.re < 0 ↔ q.re < 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hr h⟩
    rw [quatArg, quatArg]
    simp only [him_smul, him, smul_zero, norm_zero, ne_eq, not_true_eq_false, ↓reduceIte,
      QuaternionAlgebra.re_smul, smul_eq_mul, hiff]

/-- Outside the negative real axis, quaternion conjugation negates `quatArg`. -/
theorem quatArg_star_eq_neg {q : ℍ[ℝ]} (hq : q.im ≠ 0 ∨ 0 ≤ q.re) :
    quatArg (star q) = -quatArg q := by
  have hstar_im : (star q).im = -q.im := by ext <;> simp
  by_cases him : q.im ≠ 0
  · have hnim : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr him
    rw [quatArg, quatArg]
    simp only [hstar_im, norm_neg, hnim, ne_eq, not_false_eq_true, ↓reduceIte,
      Quaternion.re_star, Quaternion.norm_star, smul_neg]
  · have hre : 0 ≤ q.re := hq.resolve_left him
    push Not at him
    rw [quatArg, quatArg]
    simp [hstar_im, him, not_lt.mpr hre]

/-- Outside the negative real axis, quaternion inversion negates `quatArg`. -/
theorem quatArg_inv_of_not_neg_real {q : ℍ[ℝ]} (hq : q.im ≠ 0 ∨ 0 ≤ q.re) :
    quatArg q⁻¹ = -quatArg q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [inv_zero, quatArg]; simp
  · have hpos : 0 < (Quaternion.normSq q)⁻¹ := by
      rw [Quaternion.normSq_eq_norm_mul_self]
      exact inv_pos.mpr (mul_pos (norm_pos_iff.mpr hq0) (norm_pos_iff.mpr hq0))
    rw [Quaternion.inv_def, quatArg_mul_pos_real hpos, quatArg_star_eq_neg hq]

/-- Uniqueness of the polar form $q = r \exp(p)$ on the open principal branch `‖p‖ < π`. -/
theorem polar_unique {q p : ℍ[ℝ]} {r : ℝ} (hq : q ≠ 0) (hr : 0 < r)
    (hp : p.re = 0) (hpn : ‖p‖ < Real.pi) (heq : q = r • quatExp p) :
    r = ‖q‖ ∧ p = quatArg q := by
  have hr_eq : r = ‖q‖ := by
    have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_quatExp_of_pure hp, mul_one] at hnorm
    exact hnorm.symm
  refine ⟨hr_eq, ?_⟩
  have hexp_eq : quatExp p = quatExp (quatArg q) := by
    rw [quatExp_quatArg_eq_inv_norm_smul hq, ← hr_eq, heq, inv_smul_smul₀ hr.ne']
  have harg_lt : ‖quatArg q‖ < Real.pi := by
    refine lt_of_le_of_ne (norm_quatArg_le_pi q) fun hpi ↦ ?_
    have hneg1 : quatExp (quatArg q) = -1 :=
      (quatExp_eq_neg_one_iff_of_norm_le_pi (quatArg_re q) hpi.le).mpr hpi
    rw [hneg1] at hexp_eq
    linarith [(quatExp_eq_neg_one_iff_of_norm_le_pi hp hpn.le).mp hexp_eq]
  exact (quatExp_eq_quatExp_iff_of_norm_lt_pi hp (quatArg_re q) hpn harg_lt).mp hexp_eq

end PolarForm

/-! ### 2. Direct and reverse quaternion matrix products -/

section MatrixProducts

variable {m n p q : Type*}

/-- Direct (left-to-right) quaternion matrix product `(A * B) i k = ∑ j, A i j * B j k`. -/
def directMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) : Matrix m p ℍ[ℝ] := A * B

theorem directMul_def [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    directMul A B = A * B := rfl

@[simp] theorem directMul_apply [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ])
    (i : m) (k : p) : directMul A B i k = ∑ j, A i j * B j k := rfl

/-- Reverse (right-to-left) quaternion matrix product
`(reverseMul A B) i k = ∑ j, B j k * A i j`. -/
def reverseMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) : Matrix m p ℍ[ℝ] :=
  Matrix.of fun i k ↦ ∑ j, B j k * A i j

theorem reverseMul_def [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    reverseMul A B = Matrix.of fun i k ↦ ∑ j, B j k * A i j := rfl

@[simp] theorem reverseMul_apply [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ])
    (i : m) (k : p) : reverseMul A B i k = ∑ j, B j k * A i j := rfl

/-- Associativity of the reverse quaternion matrix product. -/
theorem reverseMul_assoc [Fintype n] [Fintype p]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) (C : Matrix p q ℍ[ℝ]) :
    reverseMul (reverseMul A B) C = reverseMul A (reverseMul B C) := by
  refine Matrix.ext fun i l ↦ ?_
  simp only [reverseMul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem reverseMul_one [Fintype n] [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    reverseMul A 1 = A := Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]

@[simp] theorem one_reverseMul [Fintype m] [DecidableEq m] (A : Matrix m n ℍ[ℝ]) :
    reverseMul 1 A = A := Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]

@[simp] theorem reverseMul_zero [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    reverseMul A (0 : Matrix n p ℍ[ℝ]) = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp] theorem zero_reverseMul [Fintype n] (B : Matrix n p ℍ[ℝ]) :
    reverseMul (0 : Matrix m n ℍ[ℝ]) B = 0 := Matrix.ext fun _ _ ↦ by simp

theorem reverseMul_add [Fintype n] (A : Matrix m n ℍ[ℝ]) (B C : Matrix n p ℍ[ℝ]) :
    reverseMul A (B + C) = reverseMul A B + reverseMul A C :=
  Matrix.ext fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]

theorem add_reverseMul [Fintype n] (A B : Matrix m n ℍ[ℝ]) (C : Matrix n p ℍ[ℝ]) :
    reverseMul (A + B) C = reverseMul A C + reverseMul B C :=
  Matrix.ext fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]

theorem smul_reverseMul [Fintype n] (r : ℝ) (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    reverseMul (r • A) B = r • reverseMul A B :=
  Matrix.ext fun _ _ ↦ by simp [Finset.smul_sum]

theorem reverseMul_smul [Fintype n] (r : ℝ) (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    reverseMul A (r • B) = r • reverseMul A B :=
  Matrix.ext fun _ _ ↦ by simp [Finset.smul_sum]

/-- Direct and reverse matrix products coincide when the right factor is real-valued. -/
theorem directMul_eq_reverseMul_of_real_right [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℝ) :
    A * (B.map Quaternion.coe) = reverseMul A (B.map Quaternion.coe) :=
  Matrix.ext fun i k ↦ Finset.sum_congr rfl fun j _ ↦ (Algebra.commutes (B j k) (A i j)).symm

/-- Direct and reverse matrix products coincide when the left factor is real-valued. -/
theorem directMul_eq_reverseMul_of_real_left [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℍ[ℝ]) :
    (A.map Quaternion.coe) * B = reverseMul (A.map Quaternion.coe) B :=
  Matrix.ext fun i k ↦ Finset.sum_congr rfl fun j _ ↦ Algebra.commutes (A i j) (B j k)

/-- Transposition reverses order and switches direct product to reverse product. -/
theorem transpose_directMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B)ᵀ = reverseMul Bᵀ Aᵀ := Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Transposition reverses order and switches reverse product to direct product. -/
theorem transpose_reverseMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (reverseMul A B)ᵀ = Bᵀ * Aᵀ := Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Entrywise conjugation switches direct product to reverse product. -/
theorem conj_directMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B).map star = reverseMul (A.map star) (B.map star) :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, star_sum, star_mul]

/-- Entrywise conjugation switches reverse product to direct product. -/
theorem conj_reverseMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (reverseMul A B).map star = (A.map star) * (B.map star) :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, star_sum, star_mul]

/-- Conjugate transposition reverses order and preserves the direct matrix product. -/
theorem conjTranspose_directMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (A * B)ᴴ = Bᴴ * Aᴴ := Matrix.conjTranspose_mul A B

/-- Conjugate transposition reverses order and preserves the reverse matrix product. -/
theorem conjTranspose_reverseMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    (reverseMul A B)ᴴ = reverseMul Bᴴ Aᴴ :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply, star_sum, star_mul]

end MatrixProducts

/-! ### 3. Kronecker, Khatri–Rao, and Hadamard products -/

section TensorProducts

variable {m n p q : Type*}

/-- Direct Kronecker product: `(directKron A B) (i, r) (j, s) = A i j * B r s`. -/
def directKron (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ]) : Matrix (m × p) (n × q) ℍ[ℝ] :=
  Matrix.of fun i j ↦ A i.1 j.1 * B i.2 j.2

theorem directKron_def (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ]) :
    directKron A B = Matrix.of fun i j ↦ A i.1 j.1 * B i.2 j.2 := rfl

@[simp] theorem directKron_apply (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ])
    (i : m × p) (j : n × q) : directKron A B i j = A i.1 j.1 * B i.2 j.2 := rfl

/-- Reverse Kronecker product: `(reverseKron A B) (i, r) (j, s) = B r s * A i j`. -/
def reverseKron (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ]) : Matrix (m × p) (n × q) ℍ[ℝ] :=
  Matrix.of fun i j ↦ B i.2 j.2 * A i.1 j.1

theorem reverseKron_def (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ]) :
    reverseKron A B = Matrix.of fun i j ↦ B i.2 j.2 * A i.1 j.1 := rfl

@[simp] theorem reverseKron_apply (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℍ[ℝ])
    (i : m × p) (j : n × q) : reverseKron A B i j = B i.2 j.2 * A i.1 j.1 := rfl

/-- Column-wise (direct) Khatri–Rao product: `(khatriRao A B) (i, j) k = A i k * B j k`. -/
def khatriRao {R : Type*} [Mul R] (A : Matrix m p R) (B : Matrix n p R) : Matrix (m × n) p R :=
  Matrix.of fun i k ↦ A i.1 k * B i.2 k

theorem khatriRao_def {R : Type*} [Mul R] (A : Matrix m p R) (B : Matrix n p R) :
    khatriRao A B = Matrix.of fun i k ↦ A i.1 k * B i.2 k := rfl

@[simp] theorem khatriRao_apply {R : Type*} [Mul R] (A : Matrix m p R) (B : Matrix n p R)
    (i : m × n) (k : p) : khatriRao A B i k = A i.1 k * B i.2 k := rfl

/-- Reverse Khatri–Rao product: `(reverseKhatriRao A B) (i, j) k = B j k * A i k`. -/
def reverseKhatriRao (A : Matrix m p ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) : Matrix (m × n) p ℍ[ℝ] :=
  Matrix.of fun i k ↦ B i.2 k * A i.1 k

theorem reverseKhatriRao_def (A : Matrix m p ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    reverseKhatriRao A B = Matrix.of fun i k ↦ B i.2 k * A i.1 k := rfl

@[simp] theorem reverseKhatriRao_apply (A : Matrix m p ℍ[ℝ]) (B : Matrix n p ℍ[ℝ])
    (i : m × n) (k : p) : reverseKhatriRao A B i k = B i.2 k * A i.1 k := rfl

/-- Entrywise Hadamard product: `(hadamardProd A B) i j = A i j * B i j`. -/
def hadamardProd {R : Type*} [Mul R] (A B : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j ↦ A i j * B i j

theorem hadamardProd_def {R : Type*} [Mul R] (A B : Matrix m n R) :
    hadamardProd A B = Matrix.of fun i j ↦ A i j * B i j := rfl

@[simp] theorem hadamardProd_apply {R : Type*} [Mul R] (A B : Matrix m n R) (i : m) (j : n) :
    hadamardProd A B i j = A i j * B i j := rfl

/-- Direct and reverse Kronecker products coincide when the left factor is real-valued. -/
theorem directKron_eq_reverseKron_of_real_left (A : Matrix m n ℝ) (B : Matrix p q ℍ[ℝ]) :
    directKron (A.map Quaternion.coe) B = reverseKron (A.map Quaternion.coe) B :=
  Matrix.ext fun i j ↦ Algebra.commutes (A i.1 j.1) (B i.2 j.2)

/-- Direct and reverse Kronecker products coincide when the right factor is real-valued. -/
theorem directKron_eq_reverseKron_of_real_right (A : Matrix m n ℍ[ℝ]) (B : Matrix p q ℝ) :
    directKron A (B.map Quaternion.coe) = reverseKron A (B.map Quaternion.coe) :=
  Matrix.ext fun i j ↦ (Algebra.commutes (B i.2 j.2) (A i.1 j.1)).symm

/-- Direct and reverse Khatri–Rao products coincide when the left factor is real-valued. -/
theorem khatriRao_eq_reverseKhatriRao_of_real_left (A : Matrix m p ℝ) (B : Matrix n p ℍ[ℝ]) :
    khatriRao (A.map Quaternion.coe) B = reverseKhatriRao (A.map Quaternion.coe) B :=
  Matrix.ext fun i k ↦ Algebra.commutes (A i.1 k) (B i.2 k)

/-- Direct and reverse Khatri–Rao products coincide when the right factor is real-valued. -/
theorem khatriRao_eq_reverseKhatriRao_of_real_right (A : Matrix m p ℍ[ℝ]) (B : Matrix n p ℝ) :
    khatriRao A (B.map Quaternion.coe) = reverseKhatriRao A (B.map Quaternion.coe) :=
  Matrix.ext fun i k ↦ (Algebra.commutes (B i.2 k) (A i.1 k)).symm

end TensorProducts

/-! ### 4. Direct, reverse, and column-wise complex adjoints -/

section ComplexAdjoints

variable {m n p : Type*}

/-- Direct complex adjoint $\chi_D(A)$ of `A : Matrix m n ℍ[ℝ]`, matching `Matrix.quatToComplex`. -/
def directAdj (A : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n ⊕ n) ℂ := Matrix.quatToComplex A

theorem directAdj_def (A : Matrix m n ℍ[ℝ]) : directAdj A = Matrix.quatToComplex A := rfl

@[simp] theorem directAdj_inl_inl (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    directAdj A (Sum.inl i) (Sum.inl j) = Quaternion.cFst (A i j) :=
  Matrix.quatToComplex_inl_inl A i j
@[simp] theorem directAdj_inl_inr (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    directAdj A (Sum.inl i) (Sum.inr j) = Quaternion.cSnd (A i j) :=
  Matrix.quatToComplex_inl_inr A i j
@[simp] theorem directAdj_inr_inl (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    directAdj A (Sum.inr i) (Sum.inl j) = -star (Quaternion.cSnd (A i j)) :=
  Matrix.quatToComplex_inr_inl A i j
@[simp] theorem directAdj_inr_inr (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    directAdj A (Sum.inr i) (Sum.inr j) = star (Quaternion.cFst (A i j)) :=
  Matrix.quatToComplex_inr_inr A i j

/-- Reverse complex adjoint $\chi_R(A)$ of `A : Matrix m n ℍ[ℝ]`, with blocks `A₁`, `-conj A₂`
on the first block row and `A₂`, `conj A₁` on the second. -/
def reverseAdj (A : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (A.map Quaternion.cFst) (-(A.map (star ∘ Quaternion.cSnd)))
    (A.map Quaternion.cSnd) (A.map (star ∘ Quaternion.cFst))

theorem reverseAdj_def (A : Matrix m n ℍ[ℝ]) :
    reverseAdj A = Matrix.fromBlocks (A.map Quaternion.cFst) (-(A.map (star ∘ Quaternion.cSnd)))
      (A.map Quaternion.cSnd) (A.map (star ∘ Quaternion.cFst)) := rfl

@[simp] theorem reverseAdj_inl_inl (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    reverseAdj A (Sum.inl i) (Sum.inl j) = Quaternion.cFst (A i j) := rfl
@[simp] theorem reverseAdj_inl_inr (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    reverseAdj A (Sum.inl i) (Sum.inr j) = -star (Quaternion.cSnd (A i j)) := rfl
@[simp] theorem reverseAdj_inr_inl (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    reverseAdj A (Sum.inr i) (Sum.inl j) = Quaternion.cSnd (A i j) := rfl
@[simp] theorem reverseAdj_inr_inr (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    reverseAdj A (Sum.inr i) (Sum.inr j) = star (Quaternion.cFst (A i j)) := rfl

/-- Transposition duality: `directAdj A = (reverseAdj Aᵀ)ᵀ`. -/
theorem directAdj_eq_reverseAdj_transpose (A : Matrix m n ℍ[ℝ]) :
    directAdj A = (reverseAdj Aᵀ)ᵀ := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

/-- Transposition duality: `reverseAdj A = (directAdj Aᵀ)ᵀ`. -/
theorem reverseAdj_eq_directAdj_transpose (A : Matrix m n ℍ[ℝ]) :
    reverseAdj A = (directAdj Aᵀ)ᵀ := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp

/-- The direct complex adjoint sends the identity matrix to the identity matrix. -/
@[simp] theorem directAdj_one [DecidableEq m] : directAdj (1 : Matrix m m ℍ[ℝ]) = 1 :=
  Matrix.quatToComplex_one

/-- The reverse complex adjoint sends the identity matrix to the identity matrix. -/
@[simp] theorem reverseAdj_one [DecidableEq m] : reverseAdj (1 : Matrix m m ℍ[ℝ]) = 1 := by
  rw [reverseAdj_eq_directAdj_transpose, Matrix.transpose_one, directAdj_one, Matrix.transpose_one]

/-- The direct complex adjoint preserves matrix addition. -/
@[simp] theorem directAdj_add (A B : Matrix m n ℍ[ℝ]) :
    directAdj (A + B) = directAdj A + directAdj B := Matrix.quatToComplex_add A B

/-- The reverse complex adjoint preserves matrix addition. -/
@[simp] theorem reverseAdj_add (A B : Matrix m n ℍ[ℝ]) :
    reverseAdj (A + B) = reverseAdj A + reverseAdj B := by
  rw [reverseAdj_eq_directAdj_transpose, Matrix.transpose_add, directAdj_add,
    Matrix.transpose_add, ← reverseAdj_eq_directAdj_transpose, ← reverseAdj_eq_directAdj_transpose]

/-- The direct complex adjoint maps direct quaternion matrix multiplication to complex product. -/
@[simp] theorem directAdj_directMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    directAdj (A * B) = directAdj A * directAdj B := Matrix.quatToComplex_mul A B

/-- The reverse complex adjoint maps reverse quaternion matrix multiplication to complex product. -/
@[simp] theorem reverseAdj_reverseMul [Fintype n] (A : Matrix m n ℍ[ℝ]) (B : Matrix n p ℍ[ℝ]) :
    reverseAdj (reverseMul A B) = reverseAdj A * reverseAdj B := by
  rw [reverseAdj_eq_directAdj_transpose, transpose_reverseMul, directAdj_directMul,
    Matrix.transpose_mul, ← reverseAdj_eq_directAdj_transpose, ← reverseAdj_eq_directAdj_transpose]

/-- The direct complex adjoint commutes with conjugate transposition. -/
@[simp] theorem directAdj_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    directAdj Aᴴ = (directAdj A)ᴴ := Matrix.quatToComplex_conjTranspose A

/-- The reverse complex adjoint commutes with conjugate transposition. -/
@[simp] theorem reverseAdj_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    reverseAdj Aᴴ = (reverseAdj A)ᴴ := by
  ext r s; rcases r with j | j <;> rcases s with i | i <;> simp [Matrix.conjTranspose_apply]

/-- Injectivity of `directAdj`. -/
theorem directAdj_injective : Function.Injective (directAdj (m := m) (n := n)) :=
  Matrix.quatToComplex_injective

@[simp] theorem directAdj_inj {A B : Matrix m n ℍ[ℝ]} : directAdj A = directAdj B ↔ A = B :=
  directAdj_injective.eq_iff
@[simp] theorem directAdj_zero : directAdj (0 : Matrix m n ℍ[ℝ]) = 0 := Matrix.quatToComplex_zero
@[simp] theorem directAdj_submatrix {k l : Type*} (A : Matrix m n ℍ[ℝ]) (r : k → m) (c : l → n) :
    directAdj (A.submatrix r c) = (directAdj A).submatrix (Sum.map r r) (Sum.map c c) :=
  Matrix.quatToComplex_submatrix A r c

/-- Injectivity of `reverseAdj`. -/
theorem reverseAdj_injective : Function.Injective (reverseAdj (m := m) (n := n)) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ Quaternion.ext_cFst_cSnd
    (congr_fun₂ h (Sum.inl i) (Sum.inl j)) (congr_fun₂ h (Sum.inr i) (Sum.inl j))

@[simp] theorem reverseAdj_inj {A B : Matrix m n ℍ[ℝ]} : reverseAdj A = reverseAdj B ↔ A = B :=
  reverseAdj_injective.eq_iff
@[simp] theorem reverseAdj_zero : reverseAdj (0 : Matrix m n ℍ[ℝ]) = 0 := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp
@[simp] theorem reverseAdj_sub (A B : Matrix m n ℍ[ℝ]) :
    reverseAdj (A - B) = reverseAdj A - reverseAdj B := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp [sub_eq_add_neg, add_comm]
@[simp] theorem reverseAdj_neg (A : Matrix m n ℍ[ℝ]) : reverseAdj (-A) = -reverseAdj A := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp
@[simp] theorem reverseAdj_smul (c : ℝ) (A : Matrix m n ℍ[ℝ]) :
    reverseAdj (c • A) = c • reverseAdj A := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp
@[simp] theorem reverseAdj_submatrix {k l : Type*} (A : Matrix m n ℍ[ℝ]) (r : k → m) (c : l → n) :
    reverseAdj (A.submatrix r c) = (reverseAdj A).submatrix (Sum.map r r) (Sum.map c c) := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> simp
@[simp] theorem reverseAdj_map_coe (M : Matrix m n ℝ) :
    reverseAdj (M.map Quaternion.coe) =
      Matrix.fromBlocks (M.map Complex.ofReal) 0 0 (M.map Complex.ofReal) := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> simp
@[simp] theorem reverseAdj_diagonal [DecidableEq n] (d : n → ℍ[ℝ]) :
    reverseAdj (Matrix.diagonal d) =
      Matrix.fromBlocks (Matrix.diagonal fun r ↦ Quaternion.cFst (d r))
        (-(Matrix.diagonal fun r ↦ star (Quaternion.cSnd (d r))))
        (Matrix.diagonal fun r ↦ Quaternion.cSnd (d r))
        (Matrix.diagonal fun r ↦ star (Quaternion.cFst (d r))) := by
  ext r s; rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;> simp [h]

/-- Column reindexing equivalence `(n ⊕ n) ≃ (n × Fin 2)` pairing `inl j ↦ (j, 0)` and
`inr j ↦ (j, 1)`. -/
def colAdjEquiv (n : Type*) : (n ⊕ n) ≃ (n × Fin 2) where
  toFun := Sum.elim (fun j ↦ (j, 0)) (fun j ↦ (j, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by rintro (j | j) <;> simp
  right_inv := by rintro ⟨j, t⟩; fin_cases t <;> simp

@[simp] theorem colAdjEquiv_inl (j : n) : colAdjEquiv n (Sum.inl j) = (j, 0) := rfl
@[simp] theorem colAdjEquiv_inr (j : n) : colAdjEquiv n (Sum.inr j) = (j, 1) := rfl
@[simp] theorem colAdjEquiv_symm_zero (j : n) : (colAdjEquiv n).symm (j, 0) = Sum.inl j := rfl
@[simp] theorem colAdjEquiv_symm_one (j : n) : (colAdjEquiv n).symm (j, 1) = Sum.inr j := rfl

/-- Column-wise direct complex adjoint $\chi_D^\pi(A) \in \mathbb{C}^{(m \sqcup m) \times
(n \times \mathrm{Fin}\,2)}$. -/
def directAdjCol (A : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n × Fin 2) ℂ :=
  (directAdj A).submatrix id (colAdjEquiv n).symm

theorem directAdjCol_def (A : Matrix m n ℍ[ℝ]) :
    directAdjCol A = (directAdj A).submatrix id (colAdjEquiv n).symm := rfl
@[simp] theorem directAdjCol_apply (A : Matrix m n ℍ[ℝ]) (r : m ⊕ m) (c : n × Fin 2) :
    directAdjCol A r c = directAdj A r ((colAdjEquiv n).symm c) := rfl

/-- Column-wise reverse complex adjoint $\chi_R^\pi(A) \in \mathbb{C}^{(m \sqcup m) \times
(n \times \mathrm{Fin}\,2)}$. -/
def reverseAdjCol (A : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n × Fin 2) ℂ :=
  (reverseAdj A).submatrix id (colAdjEquiv n).symm

theorem reverseAdjCol_def (A : Matrix m n ℍ[ℝ]) :
    reverseAdjCol A = (reverseAdj A).submatrix id (colAdjEquiv n).symm := rfl
@[simp] theorem reverseAdjCol_apply (A : Matrix m n ℍ[ℝ]) (r : m ⊕ m) (c : n × Fin 2) :
    reverseAdjCol A r c = reverseAdj A r ((colAdjEquiv n).symm c) := rfl

/-- The `j`-th `2M × 2` block of `directAdjCol A`. -/
def directAdjColBlock (A : Matrix m n ℍ[ℝ]) (j : n) : Matrix (m ⊕ m) (Fin 2) ℂ :=
  Matrix.of fun r t ↦ directAdjCol A r (j, t)

theorem directAdjColBlock_def (A : Matrix m n ℍ[ℝ]) (j : n) :
    directAdjColBlock A j = Matrix.of fun r t ↦ directAdjCol A r (j, t) := rfl
@[simp] theorem directAdjColBlock_apply (A : Matrix m n ℍ[ℝ]) (j : n) (r : m ⊕ m) (t : Fin 2) :
    directAdjColBlock A j r t = directAdjCol A r (j, t) := rfl

/-- `directAdjColBlock A j` agrees with `directAdj` of the `j`-th column of `A`. -/
theorem directAdjColBlock_eq_directAdj_col (A : Matrix m n ℍ[ℝ]) (j : n) :
    directAdjColBlock A j =
      (directAdj (Matrix.of fun i (_ : Fin 1) ↦ A i j)).submatrix id
        (finSumFinEquiv (m := 1) (n := 1)).symm := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  ext r t; fin_cases t <;> rcases r with i | i <;> simp [h0, h1]

/-- The `j`-th `2M × 2` block of `reverseAdjCol A`. -/
def reverseAdjColBlock (A : Matrix m n ℍ[ℝ]) (j : n) : Matrix (m ⊕ m) (Fin 2) ℂ :=
  Matrix.of fun r t ↦ reverseAdjCol A r (j, t)

theorem reverseAdjColBlock_def (A : Matrix m n ℍ[ℝ]) (j : n) :
    reverseAdjColBlock A j = Matrix.of fun r t ↦ reverseAdjCol A r (j, t) := rfl
@[simp] theorem reverseAdjColBlock_apply (A : Matrix m n ℍ[ℝ]) (j : n) (r : m ⊕ m) (t : Fin 2) :
    reverseAdjColBlock A j r t = reverseAdjCol A r (j, t) := rfl

/-- `reverseAdjColBlock A j` agrees with `reverseAdj` of the `j`-th column of `A`. -/
theorem reverseAdjColBlock_eq_reverseAdj_col (A : Matrix m n ℍ[ℝ]) (j : n) :
    reverseAdjColBlock A j =
      (reverseAdj (Matrix.of fun i (_ : Fin 1) ↦ A i j)).submatrix id
        (finSumFinEquiv (m := 1) (n := 1)).symm := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  ext r t; fin_cases t <;> rcases r with i | i <;> simp [h0, h1]

/-- Explicit `0`-`1` permutation matrix converting column-wise adjoints to block adjoints. -/
def colAdjPermMatrix (n : Type*) [DecidableEq n] : Matrix (n × Fin 2) (n ⊕ n) ℂ :=
  Matrix.of fun p s ↦ if (colAdjEquiv n).symm p = s then 1 else 0

theorem colAdjPermMatrix_def [DecidableEq n] :
    colAdjPermMatrix n = Matrix.of fun p s ↦ if (colAdjEquiv n).symm p = s then 1 else 0 := rfl
@[simp] theorem colAdjPermMatrix_apply [DecidableEq n] (p : n × Fin 2) (s : n ⊕ n) :
    colAdjPermMatrix n p s = if (colAdjEquiv n).symm p = s then 1 else 0 := rfl

/-- Every entry of `colAdjPermMatrix n` is `0` or `1`. -/
theorem colAdjPermMatrix_mem_zero_one [DecidableEq n] (p : n × Fin 2) (s : n ⊕ n) :
    colAdjPermMatrix n p s = 0 ∨ colAdjPermMatrix n p s = 1 := by
  by_cases h : (colAdjEquiv n).symm p = s <;> simp [h]

private lemma submatrix_id_mul_colAdjPermMatrix [Fintype n] [DecidableEq n]
    (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
    M = M.submatrix id (colAdjEquiv n).symm * colAdjPermMatrix n := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, colAdjPermMatrix_apply, mul_ite, mul_one, mul_zero]
  have hiff : ∀ p : n × Fin 2, ((colAdjEquiv n).symm p = s) ↔ (p = colAdjEquiv n s) :=
    fun p ↦ (colAdjEquiv n).symm_apply_eq
  simp_rw [hiff]; simp

/-- Right multiplication by `colAdjPermMatrix n` recovers `directAdj A` from `directAdjCol A`. -/
theorem directAdj_eq_directAdjCol_mul_perm [Fintype n] [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    directAdj A = directAdjCol A * colAdjPermMatrix n :=
  submatrix_id_mul_colAdjPermMatrix (directAdj A)

/-- Right multiplication by `colAdjPermMatrix n` recovers `reverseAdj A` from `reverseAdjCol A`. -/
theorem reverseAdj_eq_reverseAdjCol_mul_perm [Fintype n] [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    reverseAdj A = reverseAdjCol A * colAdjPermMatrix n :=
  submatrix_id_mul_colAdjPermMatrix (reverseAdj A)

private lemma rank_submatrix_id_equiv {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β ℂ) (e : β ≃ γ) : (M.submatrix id e.symm).rank = M.rank := by
  have hrange :
      LinearMap.range (M.submatrix id e.symm).mulVecLin = LinearMap.range M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e, funext fun r ↦ ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← e.sum_comp fun c ↦ M r (e.symm c) * w c]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [e.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨u ∘ e.symm, funext fun r ↦ ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact e.symm.sum_comp fun b ↦ M r b * u b
  rw [Matrix.rank, Matrix.rank, hrange]

/-- The column-wise direct complex adjoint has the same rank as `directAdj A`. -/
theorem rank_directAdjCol [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (directAdjCol A).rank = (directAdj A).rank :=
  rank_submatrix_id_equiv (directAdj A) (colAdjEquiv n)

/-- The column-wise reverse complex adjoint has the same rank as `reverseAdj A`. -/
theorem rank_reverseAdjCol [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (reverseAdjCol A).rank = (reverseAdj A).rank :=
  rank_submatrix_id_equiv (reverseAdj A) (colAdjEquiv n)

end ComplexAdjoints

/-! ### 5. Left and right column spans, ranks, and complex-adjoint rank identities -/

section Ranks

variable {m n : Type*}

/-- Left quaternion column span $\mathrm{span}_L(A)$ of a quaternion matrix `A`. -/
def leftColSpan (A : Matrix m n ℍ[ℝ]) : Submodule ℍ[ℝ] (m → ℍ[ℝ]) :=
  Submodule.span ℍ[ℝ] (Set.range fun j i ↦ A i j)

theorem leftColSpan_def (A : Matrix m n ℍ[ℝ]) :
    leftColSpan A = Submodule.span ℍ[ℝ] (Set.range fun j i ↦ A i j) := rfl

/-- Right quaternion column span $\mathrm{span}_R(A)$ of a quaternion matrix `A`. -/
def rightColSpan (A : Matrix m n ℍ[ℝ]) : Submodule ℍ[ℝ]ᵐᵒᵖ (m → ℍ[ℝ]) :=
  Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range fun j i ↦ A i j)

theorem rightColSpan_def (A : Matrix m n ℍ[ℝ]) :
    rightColSpan A = Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range fun j i ↦ A i j) := rfl

private def leftColLin [Fintype n] (A : Matrix m n ℍ[ℝ]) : (n → ℍ[ℝ]) →ₗ[ℍ[ℝ]] (m → ℍ[ℝ]) where
  toFun x i := ∑ j, x j * A i j
  map_add' x y := by funext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' q x := by funext i; simp [Finset.mul_sum, mul_assoc]

private def rightColLin [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (n → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (m → ℍ[ℝ]) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' q x := by
    funext i
    simp [Matrix.mulVec, dotProduct, MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

private lemma range_leftColLin [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    LinearMap.range (leftColLin A) = leftColSpan A := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hdecomp : leftColLin A x = ∑ j : n, x j • (fun i ↦ A i j) := by
      funext i; simp [leftColLin, Finset.sum_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [leftColSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; classical
    exact ⟨Pi.single j 1, funext fun i ↦ by simp [leftColLin, Pi.single_apply]⟩

private lemma range_rightColLin [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    LinearMap.range (rightColLin A) = rightColSpan A := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hdecomp : rightColLin A x = ∑ j : n, MulOpposite.op (x j) • (fun i ↦ A i j) := by
      funext i
      simp [rightColLin, Matrix.mulVec, dotProduct, Finset.sum_apply, MulOpposite.smul_eq_mul_unop]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [rightColSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; classical
    exact ⟨Pi.single j 1, funext fun i ↦ by simp [rightColLin, Matrix.mulVec_single]⟩

/-- Membership in `leftColSpan A` holds iff `v` is a left `ℍ[ℝ]`-linear combination of columns. -/
theorem mem_leftColSpan_iff [Fintype n] (A : Matrix m n ℍ[ℝ]) (v : m → ℍ[ℝ]) :
    v ∈ leftColSpan A ↔ ∃ x : n → ℍ[ℝ], v = fun i ↦ ∑ j, x j * A i j := by
  rw [← range_leftColLin A, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- Membership in `rightColSpan A` holds iff `v` is a right `ℍ[ℝ]`-linear combination of columns. -/
theorem mem_rightColSpan_iff [Fintype n] (A : Matrix m n ℍ[ℝ]) (v : m → ℍ[ℝ]) :
    v ∈ rightColSpan A ↔ ∃ x : n → ℍ[ℝ], v = fun i ↦ ∑ j, A i j * x j := by
  rw [← range_rightColLin A, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- Left rank $\mathrm{rank}_L(A) = \dim_{\mathbb{H}} \mathrm{span}_L(A)$. -/
noncomputable def leftRank (A : Matrix m n ℍ[ℝ]) : ℕ := Module.finrank ℍ[ℝ] (leftColSpan A)

theorem leftRank_def (A : Matrix m n ℍ[ℝ]) : leftRank A = Module.finrank ℍ[ℝ] (leftColSpan A) := rfl

/-- Right rank $\mathrm{rank}_R(A) = \dim_{\mathbb{H}^{\mathrm{op}}} \mathrm{span}_R(A)$. -/
noncomputable def rightRank (A : Matrix m n ℍ[ℝ]) : ℕ := Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightColSpan A)

theorem rightRank_def (A : Matrix m n ℍ[ℝ]) :
    rightRank A = Module.finrank ℍ[ℝ]ᵐᵒᵖ (rightColSpan A) := rfl

private def piQuatOpEquiv (k : Type*) : (k → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (k → ℍ[ℝ]ᵐᵒᵖ) where
  toFun v i := MulOpposite.op (v i)
  invFun w i := MulOpposite.unop (w i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q v := by funext i; simp [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul]

/-- The left rank of an `m × n` quaternion matrix is at most `min (card m) (card n)`. -/
theorem leftRank_le_min [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    leftRank A ≤ min (Fintype.card m) (Fintype.card n) := by
  refine le_min ?_ ?_
  · rw [leftRank, ← Module.finrank_fintype_fun_eq_card ℍ[ℝ]]
    exact Submodule.finrank_le (leftColSpan A)
  · rw [leftRank, ← range_leftColLin A, ← Module.finrank_fintype_fun_eq_card ℍ[ℝ]]
    exact (leftColLin A).finrank_range_le

/-- The right rank of an `m × n` quaternion matrix is at most `min (card m) (card n)`. -/
theorem rightRank_le_min [Fintype m] [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightRank A ≤ min (Fintype.card m) (Fintype.card n) := by
  have _ : Module.Finite ℍ[ℝ]ᵐᵒᵖ (m → ℍ[ℝ]) := Module.Finite.equiv (piQuatOpEquiv m).symm
  have _ : Module.Finite ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) := Module.Finite.equiv (piQuatOpEquiv n).symm
  have hm : Module.finrank ℍ[ℝ]ᵐᵒᵖ (m → ℍ[ℝ]) = Fintype.card m :=
    (piQuatOpEquiv m).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℍ[ℝ]ᵐᵒᵖ)
  have hn : Module.finrank ℍ[ℝ]ᵐᵒᵖ (n → ℍ[ℝ]) = Fintype.card n :=
    (piQuatOpEquiv n).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℍ[ℝ]ᵐᵒᵖ)
  refine le_min ?_ ?_
  · rw [rightRank, ← hm]; exact Submodule.finrank_le (rightColSpan A)
  · rw [rightRank, ← range_rightColLin A, ← hn]; exact (rightColLin A).finrank_range_le

private lemma finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 :=
  QuaternionAlgebra.finrank_eq_four (-1 : ℝ) 0 (-1)

private lemma finrank_real_quaternion_op : Module.finrank ℝ ℍ[ℝ]ᵐᵒᵖ = 4 := by
  rw [← (MulOpposite.opLinearEquiv ℝ : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ]ᵐᵒᵖ).finrank_eq]
  exact finrank_real_quaternion

private def vecToComplexRev (k : Type*) : (k → ℍ[ℝ]) ≃ₗ[ℝ] (k ⊕ k → ℂ) where
  toFun x := Sum.elim (fun r ↦ Quaternion.cFst (x r)) (fun r ↦ Quaternion.cSnd (x r))
  map_add' _ _ := by ext s; rcases s with r | r <;> simp
  map_smul' _ _ := by ext s; rcases s with r | r <;> simp
  invFun w r :=
    Quaternion.ofComplex (w (Sum.inl r)) + Quaternion.ofComplex (w (Sum.inr r)) * ⟨0, 0, 1, 0⟩
  left_inv x := funext fun r ↦ Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (x r)
  right_inv w := by ext s; rcases s with r | r <;> apply Complex.ext <;> simp

private lemma vecToComplexRev_leftColLin [Fintype n] (A : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    vecToComplexRev m (leftColLin A x) = reverseAdj A *ᵥ vecToComplexRev n x := by
  ext s
  rcases s with i | i
  · change Quaternion.cFst (∑ j, x j * A i j) = (reverseAdj A *ᵥ vecToComplexRev n x) (Sum.inl i)
    rw [Quaternion.cFst_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Quaternion.cFst (x j * A i j) = Quaternion.cFst (A i j) * Quaternion.cFst (x j) +
      -star (Quaternion.cSnd (A i j)) * Quaternion.cSnd (x j)
    rw [Quaternion.cFst_mul]; ring
  · change Quaternion.cSnd (∑ j, x j * A i j) = (reverseAdj A *ᵥ vecToComplexRev n x) (Sum.inr i)
    rw [Quaternion.cSnd_sum, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Quaternion.cSnd (x j * A i j) = Quaternion.cSnd (A i j) * Quaternion.cFst (x j) +
      star (Quaternion.cFst (A i j)) * Quaternion.cSnd (x j)
    rw [Quaternion.cSnd_mul]; ring

private lemma rank_eq_two_mul_finrank_of_realEquiv {K : Type*} [DivisionRing K]
    [Module ℝ K] [Module K (m → ℍ[ℝ])] [IsScalarTower ℝ K (m → ℍ[ℝ])] [Fintype n]
    (hK : Module.finrank ℝ K = 4) (S : Submodule K (m → ℍ[ℝ]))
    (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) (e : (m → ℍ[ℝ]) ≃ₗ[ℝ] (m ⊕ m → ℂ))
    (hmap : Submodule.map e.toLinearMap (S.restrictScalars ℝ) =
      (LinearMap.range M.mulVecLin).restrictScalars ℝ) :
    M.rank = 2 * Module.finrank K S := by
  have htowerQ := Module.finrank_mul_finrank ℝ K S
  have htowerC := Module.finrank_mul_finrank ℝ ℂ (LinearMap.range M.mulVecLin)
  have hreal : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ S := by
    change Module.finrank ℝ ((LinearMap.range M.mulVecLin).restrictScalars ℝ) =
      Module.finrank ℝ (S.restrictScalars ℝ)
    rw [← hmap, e.finrank_map_eq]
  rw [hK] at htowerQ
  rw [Complex.finrank_real_complex] at htowerC
  rw [Matrix.rank]; omega

/-- The complex matrix rank of `directAdj A` equals twice the right rank of `A`. -/
theorem rank_directAdj_eq_two_mul_rightRank [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (directAdj A).rank = 2 * rightRank A := by
  rw [rightRank, ← range_rightColLin A]
  refine rank_eq_two_mul_finrank_of_realEquiv finrank_real_quaternion_op
    (LinearMap.range (rightColLin A)) (directAdj A) (Quaternion.vecToComplex m) ?_
  ext v
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearMap.mem_range,
    LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨Quaternion.vecToComplex n x,
      by simpa [rightColLin, directAdj] using (Matrix.vecToComplex_mulVec A x).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨A *ᵥ (Quaternion.vecToComplex n).symm u, ⟨(Quaternion.vecToComplex n).symm u, rfl⟩, ?_⟩
    simp [directAdj, Matrix.vecToComplex_mulVec]

/-- The complex matrix rank of `reverseAdj A` equals twice the left rank of `A`. -/
theorem rank_reverseAdj_eq_two_mul_leftRank [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    (reverseAdj A).rank = 2 * leftRank A := by
  rw [leftRank, ← range_leftColLin A]
  refine rank_eq_two_mul_finrank_of_realEquiv finrank_real_quaternion
    (LinearMap.range (leftColLin A)) (reverseAdj A) (vecToComplexRev m) ?_
  ext v
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearMap.mem_range,
    LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨vecToComplexRev n x, (vecToComplexRev_leftColLin A x).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨leftColLin A ((vecToComplexRev n).symm u), ⟨(vecToComplexRev n).symm u, rfl⟩, ?_⟩
    simp [vecToComplexRev_leftColLin]

/-- The right rank of `A` equals `r` if and only if `(directAdj A).rank = 2 * r`. -/
theorem rightRank_eq_iff_rank_directAdj_eq [Fintype n] (A : Matrix m n ℍ[ℝ]) (r : ℕ) :
    rightRank A = r ↔ (directAdj A).rank = 2 * r := by
  rw [rank_directAdj_eq_two_mul_rightRank A]; omega

/-- The left rank of `A` equals `r` if and only if `(reverseAdj A).rank = 2 * r`. -/
theorem leftRank_eq_iff_rank_reverseAdj_eq [Fintype n] (A : Matrix m n ℍ[ℝ]) (r : ℕ) :
    leftRank A = r ↔ (reverseAdj A).rank = 2 * r := by
  rw [rank_reverseAdj_eq_two_mul_leftRank A]; omega

end Ranks

/-! ### 6. Left/right Kruskal ranks and partitioned `k'`-rank -/

section KruskalAndKpRank

variable {m n : Type*}

/-- Left Kruskal rank $k_L(A)$ of a quaternion matrix `A`. -/
noncomputable def leftKruskalRank [Fintype n] (A : Matrix m n ℍ[ℝ]) : ℕ :=
  Module.kruskalRank ℍ[ℝ] (fun j i ↦ A i j)

theorem leftKruskalRank_def [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    leftKruskalRank A = Module.kruskalRank ℍ[ℝ] (fun j i ↦ A i j) := rfl

/-- Right Kruskal rank $k_R(A)$ of a quaternion matrix `A`. -/
noncomputable def rightKruskalRank [Fintype n] (A : Matrix m n ℍ[ℝ]) : ℕ :=
  Module.kruskalRank ℍ[ℝ]ᵐᵒᵖ (fun j i ↦ A i j)

theorem rightKruskalRank_def [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightKruskalRank A = Module.kruskalRank ℍ[ℝ]ᵐᵒᵖ (fun j i ↦ A i j) := rfl

/-- Kruskal rank $k(A)$ of a matrix `A` over a division ring `K`. -/
noncomputable def matrixKruskalRank {K : Type*} [DivisionRing K] [Fintype n]
    (A : Matrix m n K) : ℕ := Module.kruskalRank K (fun j i ↦ A i j)

theorem matrixKruskalRank_def {K : Type*} [DivisionRing K] [Fintype n] (A : Matrix m n K) :
    matrixKruskalRank A = Module.kruskalRank K (fun j i ↦ A i j) := rfl

/-- General (possibly non-uniform) partitioned `k'`-rank of a block-partitioned matrix `X`
whose blocks are indexed by `k : p` with block column type `b k`. -/
noncomputable def kpRank {K m p : Type*} [DivisionRing K] [Fintype p] {b : p → Type*}
    (X : Matrix m (Σ k : p, b k) K) : ℕ :=
  sSup {r : ℕ | r ≤ Fintype.card p ∧
    ∀ S : Finset p, S.card = r →
      LinearIndependent K (fun t : (Σ k : S, b k.1) ↦ fun i : m ↦ X i ⟨t.1.1, t.2⟩)}

theorem kpRank_def {K m p : Type*} [DivisionRing K] [Fintype p] {b : p → Type*}
    (X : Matrix m (Σ k : p, b k) K) :
    kpRank X = sSup {r : ℕ | r ≤ Fintype.card p ∧
      ∀ S : Finset p, S.card = r →
        LinearIndependent K (fun t : (Σ k : S, b k.1) ↦ fun i : m ↦ X i ⟨t.1.1, t.2⟩)} := rfl

private lemma kpRank_mem_set {K m p : Type*} [DivisionRing K] [Fintype p] {b : p → Type*}
    (X : Matrix m (Σ k : p, b k) K) :
    kpRank X ≤ Fintype.card p ∧
      ∀ S : Finset p, S.card = kpRank X →
        LinearIndependent K (fun t : (Σ k : S, b k.1) ↦ fun i : m ↦ X i ⟨t.1.1, t.2⟩) := by
  refine Nat.sSup_mem
    (s := {r : ℕ | r ≤ Fintype.card p ∧
      ∀ S : Finset p, S.card = r →
        LinearIndependent K (fun t : (Σ k : S, b k.1) ↦ fun i : m ↦ X i ⟨t.1.1, t.2⟩)})
    ⟨0, Nat.zero_le _, fun S hS ↦ ?_⟩ ⟨Fintype.card p, fun _ hr ↦ hr.1⟩
  have : IsEmpty (Σ k : S, b k.1) :=
    ⟨fun t ↦ Finset.notMem_empty t.1.1 (Finset.card_eq_zero.mp hS ▸ t.1.2)⟩
  exact linearIndependent_empty_type

/-- The partitioned `k'`-rank is at most `Fintype.card p`. -/
theorem kpRank_le_card {K m p : Type*} [DivisionRing K] [Fintype p] {b : p → Type*}
    (X : Matrix m (Σ k : p, b k) K) : kpRank X ≤ Fintype.card p := (kpRank_mem_set X).1

/-- Lower-bound characterization of `kpRank X`. -/
theorem le_kpRank_iff {K m p : Type*} [DivisionRing K] [Fintype p] {b : p → Type*}
    (X : Matrix m (Σ k : p, b k) K) (r : ℕ) :
    r ≤ kpRank X ↔
      r ≤ Fintype.card p ∧
        ∀ S : Finset p, S.card = r →
          LinearIndependent K (fun t : (Σ k : S, b k.1) ↦ fun i : m ↦ X i ⟨t.1.1, t.2⟩) := by
  constructor
  · intro hr
    have hmem := kpRank_mem_set X
    refine ⟨hr.trans hmem.1, fun S hS ↦ ?_⟩
    classical
    obtain ⟨T, hST, -, hTcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ S) (hS ▸ hr) (by simpa using hmem.1)
    let incl : (Σ k : S, b k.1) → (Σ k : T, b k.1) := fun t ↦ ⟨⟨t.1.1, hST t.1.2⟩, t.2⟩
    have hinj : Function.Injective incl := by
      rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨a', ha'⟩, y⟩ h; cases h; rfl
    exact (hmem.2 T hTcard).comp incl hinj
  · exact fun hr ↦ le_csSup ⟨Fintype.card p, fun _ hk ↦ hk.1⟩ hr

/-- Uniform-partition `k'`-rank of `X : Matrix m (p × l) K` partitioned into `card p` blocks
each of width `l`. -/
noncomputable def kpRankUniform {K m p l : Type*} [DivisionRing K] [Fintype p]
    (X : Matrix m (p × l) K) : ℕ :=
  sSup {r : ℕ | r ≤ Fintype.card p ∧
    ∀ S : Finset p, S.card = r →
      LinearIndependent K (fun t : S × l ↦ fun i : m ↦ X i (t.1.1, t.2))}

theorem kpRankUniform_def {K m p l : Type*} [DivisionRing K] [Fintype p]
    (X : Matrix m (p × l) K) :
    kpRankUniform X = sSup {r : ℕ | r ≤ Fintype.card p ∧
      ∀ S : Finset p, S.card = r →
        LinearIndependent K (fun t : S × l ↦ fun i : m ↦ X i (t.1.1, t.2))} := rfl

/-- Bridge identifying `kpRankUniform X` with `kpRank` on the sigma-reindexed matrix. -/
theorem kpRankUniform_eq_kpRank {K m p l : Type*} [DivisionRing K] [Fintype p]
    (X : Matrix m (p × l) K) :
    kpRankUniform X = kpRank (X.submatrix id (Equiv.sigmaEquivProd p l)) := by
  rw [kpRankUniform_def, kpRank_def]
  congr 1; ext r
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  exact (linearIndependent_equiv (R := K)
    (f := fun t : S × l ↦ fun i : m ↦ X i (t.1.1, t.2)) (Equiv.sigmaEquivProd S l)).symm

/-- The uniform-partition `k'`-rank is at most `Fintype.card p`. -/
theorem kpRankUniform_le_card {K m p l : Type*} [DivisionRing K] [Fintype p]
    (X : Matrix m (p × l) K) : kpRankUniform X ≤ Fintype.card p := by
  rw [kpRankUniform_eq_kpRank]; exact kpRank_le_card _

/-- Lower-bound characterization of `kpRankUniform X`. -/
theorem le_kpRankUniform_iff {K m p l : Type*} [DivisionRing K] [Fintype p]
    (X : Matrix m (p × l) K) (r : ℕ) :
    r ≤ kpRankUniform X ↔
      r ≤ Fintype.card p ∧
        ∀ S : Finset p, S.card = r →
          LinearIndependent K (fun t : S × l ↦ fun i : m ↦ X i (t.1.1, t.2)) := by
  rw [kpRankUniform_eq_kpRank, le_kpRank_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  exact linearIndependent_equiv (R := K)
    (f := fun t : S × l ↦ fun i : m ↦ X i (t.1.1, t.2)) (Equiv.sigmaEquivProd S l)

private lemma complex_rank_eq_finrank_span_cols {α β : Type*} [Fintype β]
    (M : Matrix α β ℂ) :
    M.rank = Module.finrank ℂ (Submodule.span ℂ (Set.range fun j i ↦ M i j)) := by
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℂ (Set.range fun j i ↦ M i j) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hdecomp : M.mulVecLin x = ∑ j : β, x j • (fun i ↦ M i j) := by
        funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩; classical
      exact ⟨Pi.single j 1, funext fun i ↦ by simp [Matrix.mulVec_single]⟩
  rw [Matrix.rank, hrange]

private lemma linearIndependent_complex_cols_iff_rank {α β : Type*} [Fintype β]
    (M : Matrix α β ℂ) : LinearIndependent ℂ (fun j i ↦ M i j) ↔ Fintype.card β = M.rank := by
  rw [complex_rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span]; rfl

private lemma directAdjCol_submatrix_cols (A : Matrix m n ℍ[ℝ]) (S : Finset n)
    (r : m ⊕ m) (t : S × Fin 2) :
    directAdjCol (A.submatrix id (Subtype.val : S → n)) r t = directAdjCol A r (t.1.1, t.2) := by
  rcases t with ⟨⟨j, hj⟩, u⟩; fin_cases u <;> rcases r with i | i <;> simp

private lemma reverseAdjCol_submatrix_cols (A : Matrix m n ℍ[ℝ]) (S : Finset n)
    (r : m ⊕ m) (t : S × Fin 2) :
    reverseAdjCol (A.submatrix id (Subtype.val : S → n)) r t = reverseAdjCol A r (t.1.1, t.2) := by
  rcases t with ⟨⟨j, hj⟩, u⟩; fin_cases u <;> rcases r with i | i <;> simp

private lemma eq_of_le_iff {a b : ℕ} (h : ∀ r : ℕ, r ≤ a ↔ r ≤ b) : a = b :=
  le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

/-- The right Kruskal rank of `A` equals the uniform-partition `k'`-rank of `directAdjCol A`. -/
theorem rightKruskalRank_eq_kpRankUniform_directAdjCol [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    rightKruskalRank A = kpRankUniform (directAdjCol A) := by
  refine eq_of_le_iff fun r ↦ ?_
  rw [rightKruskalRank, Module.le_kruskalRank_iff, le_kpRankUniform_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  let A_S : Matrix m S ℍ[ℝ] := A.submatrix id Subtype.val
  have hq : LinearIndepOn ℍ[ℝ]ᵐᵒᵖ (fun j i ↦ A i j) (S : Set n) ↔ Fintype.card S = rightRank A_S :=
    by rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, rightRank, rightColSpan]; rfl
  have hcol : (fun t : S × Fin 2 ↦ fun i : m ⊕ m ↦ directAdjCol A i (t.1.1, t.2)) =
      (fun t : S × Fin 2 ↦ fun i : m ⊕ m ↦ directAdjCol A_S i t) :=
    funext fun t ↦ funext fun i ↦ (directAdjCol_submatrix_cols A S i t).symm
  rw [hq, hcol, linearIndependent_complex_cols_iff_rank, rank_directAdjCol,
    rank_directAdj_eq_two_mul_rightRank, Fintype.card_prod, Fintype.card_fin, mul_comm]
  omega

/-- The left Kruskal rank of `A` equals the uniform-partition `k'`-rank of `reverseAdjCol A`. -/
theorem leftKruskalRank_eq_kpRankUniform_reverseAdjCol [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    leftKruskalRank A = kpRankUniform (reverseAdjCol A) := by
  refine eq_of_le_iff fun r ↦ ?_
  rw [leftKruskalRank, Module.le_kruskalRank_iff, le_kpRankUniform_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  let A_S : Matrix m S ℍ[ℝ] := A.submatrix id Subtype.val
  have hq : LinearIndepOn ℍ[ℝ] (fun j i ↦ A i j) (S : Set n) ↔ Fintype.card S = leftRank A_S := by
    rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, leftRank, leftColSpan]; rfl
  have hcol : (fun t : S × Fin 2 ↦ fun i : m ⊕ m ↦ reverseAdjCol A i (t.1.1, t.2)) =
      (fun t : S × Fin 2 ↦ fun i : m ⊕ m ↦ reverseAdjCol A_S i t) :=
    funext fun t ↦ funext fun i ↦ (reverseAdjCol_submatrix_cols A S i t).symm
  rw [hq, hcol, linearIndependent_complex_cols_iff_rank, rank_reverseAdjCol,
    rank_reverseAdj_eq_two_mul_leftRank, Fintype.card_prod, Fintype.card_fin, mul_comm]
  omega

end KruskalAndKpRank

/-! ### 7. Concrete separation witness for left and right ranks -/

section Witness

/-- Explicit `2 × 2` quaternion matrix `[[i, j], [k, 1]]` separating right rank (`1`) from
left rank (`2`). -/
def rankWitnessMatrix : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => ⟨0, 1, 0, 0⟩
    | 0, 1 => ⟨0, 0, 1, 0⟩
    | 1, 0 => ⟨0, 0, 0, 1⟩
    | 1, 1 => 1

/-- `rankWitnessMatrix` has right rank `1` (its second column equals its first times `-k`). -/
theorem rightRank_rankWitnessMatrix : rightRank rankWitnessMatrix = 1 := by
  let c0 : Fin 2 → ℍ[ℝ] := fun i ↦ rankWitnessMatrix i 0
  have hc0_ne : c0 ≠ 0 := by
    intro h
    have h0 := congrArg QuaternionAlgebra.imI (congrFun h 0)
    simp [c0, rankWitnessMatrix] at h0
  have hspan : rightColSpan rankWitnessMatrix = Submodule.span ℍ[ℝ]ᵐᵒᵖ {c0} := by
    apply le_antisymm
    · rw [rightColSpan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span (Set.mem_singleton c0)
      · change (fun i ↦ rankWitnessMatrix i 1) ∈ Submodule.span ℍ[ℝ]ᵐᵒᵖ {c0}
        rw [Submodule.mem_span_singleton]
        refine ⟨MulOpposite.op (⟨0, 0, 0, -1⟩ : ℍ[ℝ]), funext fun i ↦ ?_⟩
        fin_cases i <;> ext <;> simp [c0, rankWitnessMatrix, MulOpposite.smul_eq_mul_unop]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, rfl⟩
  rw [rightRank, hspan, finrank_span_singleton hc0_ne]

/-- `rankWitnessMatrix` has left rank `2` (its columns are left `ℍ[ℝ]`-linearly independent). -/
theorem leftRank_rankWitnessMatrix : leftRank rankWitnessMatrix = 2 := by
  have hli : LinearIndependent ℍ[ℝ] (fun j i ↦ rankWitnessMatrix i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      rankWitnessMatrix, Matrix.of_apply, mul_one] at h0 h1
    have hg1 : g 1 = -(g 0 * ⟨0, 0, 0, 1⟩) := eq_neg_of_add_eq_zero_right h1
    rw [hg1, neg_mul, mul_assoc] at h0
    have hmul : g 0 * (⟨0, 1, 0, 0⟩ - (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩) = 0 := by
      rw [mul_sub, sub_eq_add_neg]; exact h0
    have hne : (⟨0, 1, 0, 0⟩ - (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := by
      intro h; have him := congrArg QuaternionAlgebra.imI h; simp at him
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hmul).resolve_right hne
    intro j; fin_cases j
    · exact hg0
    · change g 1 = 0; rw [hg1, hg0, zero_mul, neg_zero]
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [leftRank, leftColSpan]
  simpa [Set.finrank, Fintype.card_fin] using hcard.symm

/-- Non-vacuity and separation witness: there exists a `2 × 2` quaternion matrix whose right rank
is `1` and whose left rank is `2`. -/
theorem exists_matrix_rightRank_ne_leftRank :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ], rightRank A = 1 ∧ leftRank A = 2 :=
  ⟨rankWitnessMatrix, rightRank_rankWitnessMatrix, leftRank_rankWitnessMatrix⟩

end Witness

end Papers.arxiv_2412_05409

end
