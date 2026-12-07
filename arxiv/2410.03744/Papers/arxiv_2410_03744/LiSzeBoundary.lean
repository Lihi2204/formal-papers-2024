module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.LiSzeBase

import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Boundary Kernel Vector for the Li–Sze Inductive Step

Establishes the key spectral boundary helper `exists_unit_ker_realPart_imagPart_zero`: if
$0 \in \mathrm{LiSze}_{k+1}(A)$ and $\lambda_{k+1}(\mathrm{Re}(A)) = 0$, there exists a unit
vector $v_1 \in \ker(\mathrm{Re}(A))$ with $\langle v_1, \mathrm{Im}(A) v_1 \rangle = 0$.

## Main declarations

- `Papers.arxiv_2410_03744.eigenvalues₀_fin_eq`: compatibility between symmetric operator
  eigenvalues on `Fin N` and `Matrix.IsHermitian.eigenvalues₀`.
- `Papers.arxiv_2410_03744.exists_unit_ker_realPart_imagPart_zero`: existence of a unit
  vector $v_1 \in \ker(\mathrm{Re}(A))$ satisfying $\langle v_1, \mathrm{Im}(A) v_1 \rangle = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped InnerProductSpace

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
  simp

private lemma isHermitian_real_sub_eps_imag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    (realPartMatrix A - (ε : ℂ) • imagPartMatrix A).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, (isHermitian_realPartMatrix A).eq,
    (isHermitian_imagPartMatrix A).eq, Complex.star_def, Complex.conj_ofReal]

/-- Compatibility between operator eigenvalues on `EuclideanSpace ℂ (Fin N)` and
`Matrix.IsHermitian.eigenvalues₀`. -/
theorem eigenvalues₀_fin_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (i : Fin N) :
    (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace_fin i =
      hM.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) :=
  (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues_cast
    finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin N).symm i

private lemma eigenvalues₀_real_sub_eps_imag_nonneg {N k : ℕ} (hk : k < N)
    {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) A) (ε : ℝ) :
    0 ≤ (isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_real_sub_eps_imag A ε)).eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ := by
  have hne : (1 : ℝ) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  obtain ⟨θ, hθ⟩ := exists_exp_I_eq_unit 1 ε hne
  let r : ℝ := Real.sqrt (1 ^ 2 + ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = 1 / r := by
    have hre := congrArg Complex.re hθ
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre
    simpa [r] using hre
  have hsin : Real.sin θ = ε / r := by
    have him := congrArg Complex.im hθ
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero] at him
    simpa [r] using him
  have hrot := (mem_liSzeSet_iff).mp h0 θ
  simp only [mul_zero, star_zero, add_zero, Complex.zero_re] at hrot
  have hmat : Complex.exp (Complex.I * (θ : ℂ)) • A +
      Complex.exp (-(Complex.I * (θ : ℂ))) • Aᴴ =
      ((2 / r : ℝ) : ℂ) • (realPartMatrix A - (ε : ℂ) • imagPartMatrix A) := by
    rw [exp_smul_add_conjTranspose_eq_two_smul, hcos, hsin]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  let Mε := realPartMatrix A - (ε : ℂ) • imagPartMatrix A
  have hMε := isHermitian_real_sub_eps_imag A ε
  have hS : (((2 / r : ℝ) : ℂ) • Mε).IsHermitian := by
    rw [← hmat]
    exact isHermitian_exp_smul_add_conjTranspose A θ
  have hk' : (k + 1) - 1 < Fintype.card (Fin N) := by simpa using hk
  have hcongr : (isHermitian_exp_smul_add_conjTranspose A θ).eigenvalues₀ ⟨(k + 1) - 1, hk'⟩ =
      hS.eigenvalues₀ ⟨(k + 1) - 1, hk'⟩ := by
    congr 1
  rw [hcongr, eigenvalues₀_smul_nonneg hMε (by positivity)] at hrot
  have hnn : 0 ≤ hMε.eigenvalues₀ ⟨(k + 1) - 1, hk'⟩ :=
    nonneg_of_mul_nonneg_right hrot (by positivity)
  rw [eigenvalues₀_fin_eq hMε ⟨k, hk⟩]
  simpa using hnn

private lemma realPartMatrix_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    realPartMatrix Aᴴ = realPartMatrix A := by
  rw [realPartMatrix_def, realPartMatrix_def, conjTranspose_conjTranspose, add_comm]

private lemma imagPartMatrix_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    imagPartMatrix Aᴴ = -imagPartMatrix A := by
  rw [imagPartMatrix_def, imagPartMatrix_def, conjTranspose_conjTranspose, ← smul_neg, neg_sub]

private lemma norm_sq_eq_sum_repr {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]

private lemma repr_sum_subset {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (s : Finset (Fin N)) (y : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    b.repr (∑ i ∈ s, b.repr y i • b i) j = if j ∈ s then b.repr y j else 0 := by
  rw [b.repr_apply_apply, inner_sum]
  by_cases hj : j ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
    · rw [inner_smul_right, b.inner_eq_one, mul_one, b.repr_apply_apply]
    · intro i _ hij
      rw [inner_smul_right, b.inner_eq_zero hij.symm, mul_zero]
    · intro hnot; exact absurd hj hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), Finset.sum_eq_zero]
    intro i hi
    have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
    rw [inner_smul_right, b.inner_eq_zero hij, mul_zero]

private lemma mem_spanIndices_zero_iff_ker {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
        finrank_euclideanSpace_fin).spanIndices
      {i : Fin N | (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues
        finrank_euclideanSpace_fin i = 0} ↔ H.toEuclideanLin x = 0 := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N))
  let μ := hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N))
  constructor
  · intro hx
    rw [b.spanIndices_eq_span] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
    rintro _ ⟨i, hi, rfl⟩
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i]
    change (μ i : ℂ) • b i = 0
    rw [show μ i = 0 from hi, Complex.ofReal_zero, zero_smul]
  · intro hx
    have hsq := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis H.toEuclideanLin b
      (fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i) x
    rw [hx, norm_zero, zero_pow two_ne_zero] at hsq
    have hzero : ∀ i ∈ Finset.univ, ‖(μ i : ℂ)‖ ^ 2 * ‖b.repr x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp hsq.symm
    rw [b.mem_spanIndices_iff]
    intro i hi
    have hterm := hzero i (Finset.mem_univ i)
    have hμi : ‖(μ i : ℂ)‖ ^ 2 ≠ 0 := by
      have hne : μ i ≠ 0 := hi
      simpa using hne
    rcases mul_eq_zero.mp hterm with h1 | h2
    · exact absurd h1 hμi
    · exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

private lemma not_forall_pos_on_E0 {N k : ℕ} (hk : k < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) A)
    (hlam : (isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_realPartMatrix A)).eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = 0) :
    ¬ ∀ x : EuclideanSpace ℂ (Fin N), (realPartMatrix A).toEuclideanLin x = 0 →
      x ≠ 0 → 0 < RCLike.re ⟪x, (imagPartMatrix A).toEuclideanLin x⟫_ℂ := by
  intro hpos_ker
  let H := realPartMatrix A
  let G := imagPartMatrix A
  have hH := isHermitian_realPartMatrix A
  have hG := isHermitian_imagPartMatrix A
  let hT_H := isSymmetric_toEuclideanLin_iff.mpr hH
  let hT_G := isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT_H.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N))
  let μ := hT_H.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N))
  let s_pos : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 < μ i
  let s_zero : Finset (Fin N) := Finset.univ.filter fun i ↦ μ i = 0
  let s_neg : Finset (Fin N) := Finset.univ.filter fun i ↦ μ i < 0
  let s_nonpos : Finset (Fin N) := Finset.univ.filter fun i ↦ μ i ≤ 0
  let E₀ : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := b.spanIndices {i : Fin N | μ i = 0}
  let E_nonpos : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := b.spanIndices {i : Fin N | μ i ≤ 0}
  have hpos : ∀ x ∈ E₀, x ≠ 0 → 0 < RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ := fun x hx hne ↦
    hpos_ker x ((mem_spanIndices_zero_iff_ker hH x).mp hx) hne
  have hs_pos_sub : s_pos ⊆ Finset.univ.image (Fin.castLE hk.le) := by
    intro i hi
    simp only [s_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hik : (i : ℕ) < k := by
      by_contra hge
      have hle : (⟨k, hk⟩ : Fin N) ≤ i := Fin.mk_le_mk.mpr (le_of_not_gt hge)
      have hanti := hT_H.eigenvalues_antitone finrank_euclideanSpace_fin hle
      have hμk : μ ⟨k, hk⟩ = 0 := hlam
      change μ i ≤ μ ⟨k, hk⟩ at hanti
      rw [hμk] at hanti
      exact absurd hanti (not_le_of_gt hi)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨i, hik⟩, Fin.ext rfl⟩
  have hs_pos_card : s_pos.card ≤ k :=
    (Finset.card_le_card hs_pos_sub).trans (Finset.card_image_le.trans (by simp))
  have hs_part : s_pos.card + s_nonpos.card = N := by
    have hns : s_pos ∪ s_nonpos = Finset.univ := by
      ext i
      simp only [s_pos, s_nonpos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge 0 (μ i))
    have hdisj : Disjoint s_pos s_nonpos :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        absurd (Finset.mem_filter.mp h1).2 (not_lt_of_ge (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_union_of_disjoint hdisj, hns, Finset.card_fin]
  have hs_nonpos_ge : N - k ≤ s_nonpos.card := by omega
  have hE_nonpos_eq : E_nonpos = b.spanIndices (s_nonpos : Set (Fin N)) := by
    dsimp only [E_nonpos]
    congr 1
    ext i
    simp [s_nonpos]
  have hE_nonpos_dim : N - k ≤ Module.finrank ℂ E_nonpos := by
    rw [hE_nonpos_eq, b.finrank_spanIndices s_nonpos]
    exact hs_nonpos_ge
  have hk_mem : b ⟨k, hk⟩ ∈ E₀ := b.mem_spanIndices_of_mem (by simpa [μ] using hlam)
  let φ : ↥E₀ → ℝ := fun x ↦ RCLike.re ⟪(x : EuclideanSpace ℂ (Fin N)),
    G.toEuclideanLin (x : EuclideanSpace ℂ (Fin N))⟫_ℂ
  have hφ_cont : Continuous φ := by
    refine Complex.continuous_re.comp ?_
    exact Continuous.inner continuous_subtype_val
      (G.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_subtype_val)
  have hsphere_ne : (Metric.sphere (0 : ↥E₀) 1).Nonempty :=
    ⟨⟨b ⟨k, hk⟩, hk_mem⟩, by rw [Metric.mem_sphere, dist_zero_right]; exact b.norm_eq_one ⟨k, hk⟩⟩
  obtain ⟨x_min, hx_sphere, hxmin⟩ := (isCompact_sphere (0 : ↥E₀) 1).exists_isMinOn
    hsphere_ne hφ_cont.continuousOn
  let m_G : ℝ := φ x_min
  have hm_G_pos : 0 < m_G := by
    have hx_ne : (x_min : EuclideanSpace ℂ (Fin N)) ≠ 0 := by
      intro h0v
      have h1 : ‖x_min‖ = 1 := by simpa [Metric.mem_sphere] using hx_sphere
      have h2 : ‖(x_min : EuclideanSpace ℂ (Fin N))‖ = 1 := h1
      rw [h0v, norm_zero] at h2
      exact zero_ne_one h2
    exact hpos x_min.1 x_min.2 hx_ne
  have hm_G_bound : ∀ x₀ ∈ E₀, m_G * ‖x₀‖ ^ 2 ≤ RCLike.re ⟪x₀, G.toEuclideanLin x₀⟫_ℂ := by
    intro x₀ hx₀
    by_cases h0x : x₀ = 0
    · subst h0x; simp
    · have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr h0x
      let u : ↥E₀ := ((‖x₀‖⁻¹ : ℝ) : ℂ) • ⟨x₀, hx₀⟩
      have hu_sphere : u ∈ Metric.sphere (0 : ↥E₀) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle : φ x_min ≤ φ u := hxmin hu_sphere
      have hφu : φ u = (‖x₀‖ ^ 2)⁻¹ * RCLike.re ⟪x₀, G.toEuclideanLin x₀⟫_ℂ := by
        change RCLike.re ⟪((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀,
          G.toEuclideanLin (((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀)⟫_ℂ = _
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, re_ofReal_mul, ← mul_inv, ← sq]
      rw [hφu, mul_comm (‖x₀‖ ^ 2)⁻¹ _] at hle
      have hsq_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos hnorm_pos
      exact (le_mul_inv_iff₀ hsq_pos).mp hle
  have hm_H_ex : ∃ m_H : ℝ, 0 < m_H ∧ ∀ i ∈ s_neg, m_H ≤ -μ i := by
    by_cases hne : s_neg.Nonempty
    · obtain ⟨i_min, hi_min, hmin⟩ := Finset.exists_min_image s_neg (fun i ↦ -μ i) hne
      have hi_lt : μ i_min < 0 := (Finset.mem_filter.mp hi_min).2
      exact ⟨-μ i_min, neg_pos.mpr hi_lt, hmin⟩
    · refine ⟨1, zero_lt_one, fun i hi ↦ ?_⟩
      exact absurd ⟨i, hi⟩ hne
  obtain ⟨m_H, hm_H_pos, hm_H_bound⟩ := hm_H_ex
  let C_G : ℝ := ‖G.toEuclideanLin.toContinuousLinearMap‖
  have hC_G_nn : 0 ≤ C_G := norm_nonneg _
  let ε : ℝ := m_H / (2 * (C_G + 2 * C_G ^ 2 / m_G + 1))
  have hden_pos : 0 < 2 * (C_G + 2 * C_G ^ 2 / m_G + 1) := by positivity
  have hε_pos : 0 < ε := div_pos hm_H_pos hden_pos
  have hE_neg_strict : ∀ x ∈ E_nonpos, x ≠ 0 →
      RCLike.re ⟪x, (H - (ε : ℂ) • G).toEuclideanLin x⟫_ℂ < 0 := by
    intro x hx hx_ne
    let x₀ : EuclideanSpace ℂ (Fin N) := ∑ i ∈ s_zero, b.repr x i • b i
    let x₁ : EuclideanSpace ℂ (Fin N) := ∑ i ∈ s_neg, b.repr x i • b i
    have hx_pos_zero : ∀ i ∈ s_pos, b.repr x i = 0 := by
      intro i hi
      exact b.repr_eq_zero_of_mem_spanIndices hx (by
        simp only [s_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa [not_le] using hi)
    have hsplit : x = x₀ + x₁ := by
      apply b.repr.injective
      ext j
      dsimp only [x₀, x₁]
      rw [map_add, PiLp.add_apply, repr_sum_subset b s_zero x j, repr_sum_subset b s_neg x j]
      rcases lt_trichotomy (μ j) 0 with hlt | heq | hgt
      · have h0 : j ∉ s_zero := by simp [s_zero, hlt.ne]
        have h1 : j ∈ s_neg := by simp [s_neg, hlt]
        simp [h0, h1]
      · have h0 : j ∈ s_zero := by simp [s_zero, heq]
        have h1 : j ∉ s_neg := by simp [s_neg, heq]
        simp [h0, h1]
      · have h0 : j ∉ s_zero := by simp [s_zero, hgt.ne']
        have h1 : j ∉ s_neg := by simp [s_neg, not_lt_of_gt hgt]
        have hrx := hx_pos_zero j (by simp [s_pos, hgt])
        simp [h0, h1, hrx]
    have hx₀_mem : x₀ ∈ E₀ :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (b.mem_spanIndices_of_mem (Finset.mem_filter.mp hi).2)
    have hHx₀ : H.toEuclideanLin x₀ = 0 := by
      simp only [x₀, map_sum, map_smul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : μ i = 0 := (Finset.mem_filter.mp hi).2
      rw [hT_H.apply_eigenvectorBasis finrank_euclideanSpace_fin i]
      change b.repr x i • ((μ i : ℂ) • b i) = 0
      rw [hi0, Complex.ofReal_zero, zero_smul, smul_zero]
    have hnorm_split : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 := by
      rw [norm_sq_eq_sum_repr b x, norm_sq_eq_sum_repr b x₀, norm_sq_eq_sum_repr b x₁,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [x₀, x₁]
      rw [repr_sum_subset b s_zero x i, repr_sum_subset b s_neg x i]
      rcases lt_trichotomy (μ i) 0 with hlt | heq | hgt
      · have hnot0 : i ∉ s_zero := by simp [s_zero, hlt.ne]
        have hin : i ∈ s_neg := by simp [s_neg, hlt]
        simp [hnot0, hin]
      · have hin0 : i ∈ s_zero := by simp [s_zero, heq]
        have hnot1 : i ∉ s_neg := by simp [s_neg, heq]
        simp [hin0, hnot1]
      · have hnot0 : i ∉ s_zero := by simp [s_zero, hgt.ne']
        have hnot1 : i ∉ s_neg := by simp [s_neg, not_lt_of_gt hgt]
        have hrx : b.repr x i = 0 := hx_pos_zero i (by simp [s_pos, hgt])
        simp [hnot0, hnot1, hrx]
    have hHx_le : RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ ≤ -m_H * ‖x₁‖ ^ 2 := by
      have hHxx : ⟪x, H.toEuclideanLin x⟫_ℂ = ⟪x₁, H.toEuclideanLin x₁⟫_ℂ := by
        conv_lhs => rw [hsplit]
        rw [map_add, hHx₀, zero_add, inner_add_left]
        have h01 : ⟪x₀, H.toEuclideanLin x₁⟫_ℂ = 0 := by
          rw [← hT_H x₀ x₁, hHx₀, inner_zero_left]
        rw [h01, zero_add]
      rw [hHxx, ← hT_H x₁ x₁, hT_H.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
        finrank_euclideanSpace_fin x₁, norm_sq_eq_sum_repr b x₁, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [x₁]
      rw [repr_sum_subset b s_neg x i]
      by_cases hi : i ∈ s_neg
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        exact mul_le_mul_of_nonneg_right (by linarith [hm_H_bound i hi]) (sq_nonneg _)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; simp
    have hGx_ge : m_G * ‖x₀‖ ^ 2 - 2 * C_G * ‖x₀‖ * ‖x₁‖ - C_G * ‖x₁‖ ^ 2 ≤
        RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ := by
      have hGxx : RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ =
          RCLike.re ⟪x₀, G.toEuclideanLin x₀⟫_ℂ + 2 * RCLike.re ⟪x₀, G.toEuclideanLin x₁⟫_ℂ +
            RCLike.re ⟪x₁, G.toEuclideanLin x₁⟫_ℂ := by
        conv_lhs => rw [hsplit]
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add]
        have h10 : RCLike.re ⟪x₁, G.toEuclideanLin x₀⟫_ℂ =
            RCLike.re ⟪x₀, G.toEuclideanLin x₁⟫_ℂ := by
          rw [← inner_conj_symm x₁ (G.toEuclideanLin x₀), RCLike.conj_re, hT_G x₀ x₁]
        linarith
      have h00 := hm_G_bound x₀ hx₀_mem
      have h01_abs : |RCLike.re ⟪x₀, G.toEuclideanLin x₁⟫_ℂ| ≤ C_G * ‖x₀‖ * ‖x₁‖ := by
        have h1 : |RCLike.re ⟪x₀, G.toEuclideanLin x₁⟫_ℂ| ≤ ‖⟪x₀, G.toEuclideanLin x₁⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
        have h2 : ‖⟪x₀, G.toEuclideanLin x₁⟫_ℂ‖ ≤ ‖x₀‖ * ‖G.toEuclideanLin x₁‖ :=
          norm_inner_le_norm _ _
        have h3 : ‖G.toEuclideanLin x₁‖ ≤ C_G * ‖x₁‖ :=
          G.toEuclideanLin.toContinuousLinearMap.le_opNorm x₁
        have h4 : ‖x₀‖ * ‖G.toEuclideanLin x₁‖ ≤ ‖x₀‖ * (C_G * ‖x₁‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        linarith
      have h11_abs : |RCLike.re ⟪x₁, G.toEuclideanLin x₁⟫_ℂ| ≤ C_G * ‖x₁‖ ^ 2 := by
        have h1 : |RCLike.re ⟪x₁, G.toEuclideanLin x₁⟫_ℂ| ≤ ‖⟪x₁, G.toEuclideanLin x₁⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
        have h2 : ‖⟪x₁, G.toEuclideanLin x₁⟫_ℂ‖ ≤ ‖x₁‖ * ‖G.toEuclideanLin x₁‖ :=
          norm_inner_le_norm _ _
        have h3 : ‖G.toEuclideanLin x₁‖ ≤ C_G * ‖x₁‖ :=
          G.toEuclideanLin.toContinuousLinearMap.le_opNorm x₁
        have h4 : ‖x₁‖ * ‖G.toEuclideanLin x₁‖ ≤ ‖x₁‖ * (C_G * ‖x₁‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        nlinarith
      have h01_low := (abs_le.mp h01_abs).1
      have h11_low := (abs_le.mp h11_abs).1
      linarith
    have hcomb : RCLike.re ⟪x, (H - (ε : ℂ) • G).toEuclideanLin x⟫_ℂ =
        RCLike.re ⟪x, H.toEuclideanLin x⟫_ℂ - ε * RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
        inner_smul_right, map_sub, re_ofReal_mul]
    have hx_sq_pos : 0 < ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 := by
      rw [← hnorm_split]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    have hcs_alg :
        2 * C_G * ‖x₀‖ * ‖x₁‖ ≤ (m_G / 2) * ‖x₀‖ ^ 2 + (2 * C_G ^ 2 / m_G) * ‖x₁‖ ^ 2 := by
      have hsq0 : 0 ≤ (m_G * ‖x₀‖ - 2 * C_G * ‖x₁‖) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq0 (by linarith : 0 ≤ 2 * m_G)
      have hid : (m_G * ‖x₀‖ - 2 * C_G * ‖x₁‖) ^ 2 / (2 * m_G) =
          (m_G / 2) * ‖x₀‖ ^ 2 + (2 * C_G ^ 2 / m_G) * ‖x₁‖ ^ 2 - 2 * C_G * ‖x₀‖ * ‖x₁‖ := by
        field_simp [hm_G_pos.ne']
        ring
      linarith
    have hε_eq : ε * (2 * (C_G + 2 * C_G ^ 2 / m_G + 1)) = m_H :=
      div_mul_cancel₀ m_H hden_pos.ne'
    have hcoeff1 : ε * (C_G + 2 * C_G ^ 2 / m_G) < m_H := by
      have h1 : ε * (C_G + 2 * C_G ^ 2 / m_G) < ε * (2 * (C_G + 2 * C_G ^ 2 / m_G + 1)) := by
        exact mul_lt_mul_of_pos_left
          (by nlinarith [hC_G_nn, div_nonneg (sq_nonneg C_G) hm_G_pos.le]) hε_pos
      linarith
    have hquad :
        -m_H * ‖x₁‖ ^ 2 - ε * (m_G * ‖x₀‖ ^ 2 - 2 * C_G * ‖x₀‖ * ‖x₁‖ - C_G * ‖x₁‖ ^ 2) < 0 := by
      have hmul : ε * (2 * C_G * ‖x₀‖ * ‖x₁‖) ≤
          ε * ((m_G / 2) * ‖x₀‖ ^ 2 + (2 * C_G ^ 2 / m_G) * ‖x₁‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_alg hε_pos.le
      have hstep : -m_H * ‖x₁‖ ^ 2 - ε * (m_G * ‖x₀‖ ^ 2 - 2 * C_G * ‖x₀‖ * ‖x₁‖ - C_G * ‖x₁‖ ^ 2)
          ≤ -(ε * m_G / 2) * ‖x₀‖ ^ 2 - (m_H - ε * (C_G + 2 * C_G ^ 2 / m_G)) * ‖x₁‖ ^ 2 := by
        linarith
      have hc1 : 0 < ε * m_G / 2 := by positivity
      have hc2 : 0 < m_H - ε * (C_G + 2 * C_G ^ 2 / m_G) := sub_pos.mpr hcoeff1
      have h1 : 0 ≤ (ε * m_G / 2) * ‖x₀‖ ^ 2 := by positivity
      have h2 : 0 ≤ (m_H - ε * (C_G + 2 * C_G ^ 2 / m_G)) * ‖x₁‖ ^ 2 := by positivity
      have hpos_sum : 0 < (ε * m_G / 2) * ‖x₀‖ ^ 2 +
          (m_H - ε * (C_G + 2 * C_G ^ 2 / m_G)) * ‖x₁‖ ^ 2 := by
        rcases lt_or_eq_of_le (sq_nonneg ‖x₀‖) with h0p | h0z
        · exact add_pos_of_pos_of_nonneg (mul_pos hc1 h0p) h2
        · have h1p : 0 < ‖x₁‖ ^ 2 := by linarith
          exact add_pos_of_nonneg_of_pos h1 (mul_pos hc2 h1p)
      linarith
    have hεGx := mul_le_mul_of_nonneg_left hGx_ge hε_pos.le
    rw [hcomb]
    linarith
  have heig_nn := eigenvalues₀_real_sub_eps_imag_nonneg hk h0 ε
  let hT_eps := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_real_sub_eps_imag A ε)
  obtain ⟨V_top, hV_dim, hV_low⟩ :=
    hT_eps.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace_fin ⟨k, hk⟩
  have hlt_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) <
      Module.finrank ℂ V_top + Module.finrank ℂ E_nonpos := by
    rw [finrank_euclideanSpace_fin, hV_dim, Fin.val_mk]
    omega
  have hinf_ne : V_top ⊓ E_nonpos ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt hlt_dim
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨hyV, hyE⟩ := Submodule.mem_inf.mp hy_mem
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let u : EuclideanSpace ℂ (Fin N) := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have huV : u ∈ V_top := Submodule.smul_mem _ _ hyV
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le),
      inv_mul_cancel₀ hy_norm_pos.ne']
  have hge := heig_nn.trans (hV_low u huV hu1)
  have hu_eq : RCLike.re ⟪u, (H - (ε : ℂ) • G).toEuclideanLin u⟫_ℂ =
      (‖y‖ ^ 2)⁻¹ * RCLike.re ⟪y, (H - (ε : ℂ) • G).toEuclideanLin y⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, re_ofReal_mul, ← mul_inv, ← sq]
  dsimp only [H, G] at hu_eq
  rw [hT_eps u u] at hge
  have hy_neg := hE_neg_strict y hyE hy_ne
  have hy_nonneg : 0 ≤ RCLike.re ⟪y, (H - (ε : ℂ) • G).toEuclideanLin y⟫_ℂ := by
    have hsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hy_norm_pos
    rw [hu_eq] at hge
    exact nonneg_of_mul_nonneg_right hge (inv_pos.mpr hsq_pos)
  exact absurd hy_neg (not_lt_of_ge hy_nonneg)

/-- If $0 \in \mathrm{LiSze}_{k+1}(A)$ and $\lambda_{k+1}(\mathrm{Re}(A)) = 0$, there is a unit
vector $v_1 \in \ker(\mathrm{Re}(A))$ with $\langle v_1, \mathrm{Im}(A) v_1 \rangle = 0$. -/
theorem exists_unit_ker_realPart_imagPart_zero {N k : ℕ} (hk : k < N)
    {A : Matrix (Fin N) (Fin N) ℂ}
    (h0 : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) A)
    (hlam : (isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_realPartMatrix A)).eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = 0) :
    ∃ v₁ : EuclideanSpace ℂ (Fin N), ‖v₁‖ = 1 ∧
      (realPartMatrix A).toEuclideanLin v₁ = 0 ∧
      ⟪v₁, (imagPartMatrix A).toEuclideanLin v₁⟫_ℂ = 0 := by
  let H := realPartMatrix A
  let G := imagPartMatrix A
  have hH := isHermitian_realPartMatrix A
  have hG := isHermitian_imagPartMatrix A
  let hT_G := isSymmetric_toEuclideanLin_iff.mpr hG
  have hnot_pos := not_forall_pos_on_E0 hk h0 hlam
  have h0_star : (0 : ℂ) ∈ liSzeSet (k + 1) (by simpa using hk) Aᴴ :=
    zero_mem_liSzeSet_conjTranspose h0
  have hlam_star : (isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_realPartMatrix Aᴴ)).eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = 0 := by
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
      (congrArg Matrix.toEuclideanLin (realPartMatrix_conjTranspose A))
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_realPartMatrix Aᴴ))
      (isSymmetric_toEuclideanLin_iff.mpr hH) finrank_euclideanSpace_fin
    rw [hcongr]
    exact hlam
  have hnot_neg : ¬ ∀ x : EuclideanSpace ℂ (Fin N), H.toEuclideanLin x = 0 →
      x ≠ 0 → RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ < 0 := by
    intro hneg
    have hpos_star := not_forall_pos_on_E0 hk h0_star hlam_star
    apply hpos_star
    intro x hx hx_ne
    have hx' : H.toEuclideanLin x = 0 := by
      rwa [realPartMatrix_conjTranspose] at hx
    have hre_neg : RCLike.re ⟪x, (imagPartMatrix Aᴴ).toEuclideanLin x⟫_ℂ =
        -RCLike.re ⟪x, G.toEuclideanLin x⟫_ℂ := by
      rw [imagPartMatrix_conjTranspose, map_neg, LinearMap.neg_apply, inner_neg_right, map_neg]
    rw [hre_neg]
    linarith [hneg x hx' hx_ne]
  have h_ex : ∃ v : EuclideanSpace ℂ (Fin N), H.toEuclideanLin v = 0 ∧
      v ≠ 0 ∧ RCLike.re ⟪v, G.toEuclideanLin v⟫_ℂ = 0 := by
    by_cases hzero : ∃ v : EuclideanSpace ℂ (Fin N), H.toEuclideanLin v = 0 ∧
        v ≠ 0 ∧ RCLike.re ⟪v, G.toEuclideanLin v⟫_ℂ = 0
    · exact hzero
    · push Not at hnot_pos hnot_neg
      obtain ⟨x₁, hx₁_ker, hx₁_ne, hx₁_le⟩ := hnot_pos
      obtain ⟨x₂, hx₂_ker, hx₂_ne, hx₂_ge⟩ := hnot_neg
      have hx₁_lt : RCLike.re ⟪x₁, G.toEuclideanLin x₁⟫_ℂ < 0 :=
        lt_of_le_of_ne hx₁_le fun heq ↦ hzero ⟨x₁, hx₁_ker, hx₁_ne, heq⟩
      have hx₂_gt : 0 < RCLike.re ⟪x₂, G.toEuclideanLin x₂⟫_ℂ :=
        lt_of_le_of_ne hx₂_ge fun heq ↦ hzero ⟨x₂, hx₂_ker, hx₂_ne, heq.symm⟩
      let γ : ℝ → EuclideanSpace ℂ (Fin N) := fun t ↦ ((1 - t : ℝ) : ℂ) • x₁ + (t : ℂ) • x₂
      let φ : ℝ → ℝ := fun t ↦ RCLike.re ⟪γ t, G.toEuclideanLin (γ t)⟫_ℂ
      have hγ_cont : Continuous γ :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).smul
            continuous_const)
      have hφ_cont : Continuous φ :=
        Complex.continuous_re.comp (Continuous.inner hγ_cont
          (G.toEuclideanLin.toContinuousLinearMap.continuous.comp hγ_cont))
      have hφ0 : φ 0 < 0 := by simpa [φ, γ] using hx₁_lt
      have hφ1 : 0 < φ 1 := by simpa [φ, γ] using hx₂_gt
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (zero_le_one' ℝ) hφ_cont.continuousOn
        ⟨hφ0.le, hφ1.le⟩
      have hγt₀_ker : H.toEuclideanLin (γ t₀) = 0 := by
        change H.toEuclideanLin x₁ = 0 at hx₁_ker
        simp only [γ, map_add, map_smul, hx₁_ker, hx₂_ker, smul_zero, add_zero]
      have hγt₀_ne : γ t₀ ≠ 0 := by
        intro hγ0
        have ht₀_ne0 : t₀ ≠ 0 := by
          rintro rfl
          have h00 : x₁ = 0 := by simpa [γ] using hγ0
          exact hx₁_ne h00
        have hx₂_eq : x₂ = ((-((1 - t₀) / t₀) : ℝ) : ℂ) • x₁ := by
          have h1 : (t₀ : ℂ) • x₂ = -(((1 - t₀ : ℝ) : ℂ) • x₁) := eq_neg_of_add_eq_zero_right hγ0
          have ht₀_c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_ne0
          have h2 := congrArg ((t₀ : ℂ)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ ht₀_c, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
          have hc : -((t₀ : ℂ)⁻¹ * ((1 - t₀ : ℝ) : ℂ)) = ((-((1 - t₀) / t₀) : ℝ) : ℂ) := by
            push_cast; ring
          rwa [hc] at h2
        have hpos_x2 : RCLike.re ⟪x₂, G.toEuclideanLin x₂⟫_ℂ ≤ 0 := by
          rw [hx₂_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            ← mul_assoc, ← Complex.ofReal_mul, re_ofReal_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hx₁_lt.le
        linarith
      exact ⟨γ t₀, hγt₀_ker, hγt₀_ne, ht₀_eq⟩
  obtain ⟨v, hv_ker, hv_ne, hv_re⟩ := h_ex
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v₁ : EuclideanSpace ℂ (Fin N) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  refine ⟨v₁, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  · rw [map_smul, hv_ker, smul_zero]
  · have hv₁_re : (⟪v₁, G.toEuclideanLin v₁⟫_ℂ).re = 0 := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul]
      change RCLike.re (((‖v‖⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) * ⟪v, G.toEuclideanLin v⟫_ℂ) = 0
      rw [re_ofReal_mul, hv_re, mul_zero]
    have hv₁_im : (⟪v₁, G.toEuclideanLin v₁⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪v₁, G.toEuclideanLin v₁⟫_ℂ = ⟪v₁, G.toEuclideanLin v₁⟫_ℂ :=
        (inner_conj_symm (G.toEuclideanLin v₁) v₁).trans (hT_G v₁ v₁)
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    exact Complex.ext hv₁_re hv₁_im

end Papers.arxiv_2410_03744
