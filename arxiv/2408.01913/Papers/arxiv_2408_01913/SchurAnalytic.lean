module

public import Papers.arxiv_2408_01913.MatrixTools
public import Papers.arxiv_2408_01913.OperatorBridge
public import Papers.arxiv_2408_01913.Potential
public import Papers.arxiv_2408_01913.SobolevNorm

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Analyticity, Factorization, and Diagonal-Shift Stability of Block Matrices

Establishes the complex-analytic, symmetry, zero-factorization, and diagonal-shift perturbation
foundations for Step 1 of the multi-scale Green's function induction in `arXiv:2408.01913v2`:
periodicity, center-symmetry, and analyticity of `blockOpMat` and its Schur complement; analytic
zero-extraction factorization for linear and quadratic factors on closed disks; diagonal-shift
stability and diagonal Neumann-series bounds for `shiftedOp`; and `0`-Sobolev norm estimates for
diagonal and block-diagonal matrices.

## Main declarations

- **Analyticity and symmetry**: `blockOpMat_add_int`, `det_blockOpMat_even_on_strip`,
  `det_blockOpMat_two_mul_center_sub`, `analyticOnNhd_blockOpMat_entry`,
  `analyticOnNhd_schurComplement_det`.
- **Analytic factorization**: `analyticOnNhd_eq_sub_mul_of_norm_ge`,
  `analyticOnNhd_eq_quad_mul_of_norm_ge`.
- **Diagonal-shift perturbation**: `greenOp_shiftedOp_complex_perturb`,
  `greenOp_shiftedOp_diag_neumann`.
- **Diagonal and direct-sum matrix bounds**: `diagBlockMat`, `stripSupNorm_pos`,
  `matZeroNorm_diagBlockMat_le`, `rectMatDiagSup_unionFromBlocks_directSum_le`.

## Source correspondence

Formalizes the analytic factorization, diagonal-shift Neumann stability (`\eqref{m1z01}`,
`\eqref{M-12}`, `\eqref{375}`, `\eqref{369}`–`\eqref{370}`, `\eqref{ms+1-1}`,
`\eqref{392}`–`\eqref{393}`), and center-symmetry lemmas of Section 4 in Yunfeng Shi and Li Wen,
*Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law long-range
hopping* (`arXiv:2408.01913v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Analyticity, Periodicity, and Translation/Symmetry of `blockOpMat` -/

section BlockOpAnalytic

private lemma periodic_add_int_fn {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z)
    (z : ℂ) (n : ℤ) : v (z + (n : ℂ)) = v z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simp only [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
  | pred k ih =>
    have h1 := hper (z + (-(k : ℤ) - 1 : ℤ))
    rw [show z + (-(k : ℤ) - 1 : ℤ) + 1 = z + (-(k : ℤ) : ℤ) by push_cast; ring] at h1
    exact h1.symm.trans ih

/-- Integer `1`-periodicity of `blockOpMat` in the spectral phase `z` when `v` is `1`-periodic. -/
theorem blockOpMat_add_int {d : ℕ} (Λ : Finset (Fin d → ℝ)) {v : ℂ → ℂ}
    (hper : ∀ z, v (z + 1) = v z) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ)
    (z : ℂ) (n : ℤ) :
    blockOpMat Λ v ω E ε φ (z + (n : ℂ)) = blockOpMat Λ v ω E ε φ z := by
  classical
  ext i j
  rw [blockOpMat_apply, blockOpMat_apply]
  by_cases hij : i = j
  · subst hij
    have harg : z + (n : ℂ) + ((∑ k, i.1 k * ω k : ℝ) : ℂ) =
        z + ((∑ k, i.1 k * ω k : ℝ) : ℂ) + (n : ℂ) := by ring
    simp only [↓reduceIte, harg, periodic_add_int_fn hper]
  · simp [hij]

/-- Evenness of `det (blockOpMat Λ v ω E ε φ z)` on `complexStrip R` when `Λ` is symmetric about
`0` and `v` is even on `complexStrip R`. -/
theorem det_blockOpMat_even_on_strip {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Λ : Finset (Fin d → ℝ)} (hΛ : ∀ n, n ∈ Λ ↔ -n ∈ Λ) {R : ℝ} {v : ℂ → ℂ}
    (hv : ∀ z ∈ complexStrip R, v (-z) = v z) (ω : Fin d → ℝ) (E ε : ℂ)
    (φ : (Fin d → ℝ) → ℂ) {z : ℂ} (hz : z ∈ complexStrip R) :
    (blockOpMat Λ v ω E ε φ (-z)).det = (blockOpMat Λ v ω E ε φ z).det := by
  let σ : ↥Λ ≃ ↥Λ :=
    { toFun := fun m ↦ ⟨-m.1, (hΛ m.1).mp m.2⟩, invFun := fun m ↦ ⟨-m.1, (hΛ m.1).mp m.2⟩
      left_inv := fun m ↦ Subtype.ext (neg_neg m.1)
      right_inv := fun m ↦ Subtype.ext (neg_neg m.1) }
  have hmat : (blockOpMat Λ v ω E ε φ (-z)).transpose.submatrix σ σ =
      blockOpMat Λ v ω E ε φ z := by
    ext m n
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, blockOpMat_apply, blockOpMat_apply,
      show (σ n).1 - (σ m).1 = m.1 - n.1 by change -n.1 - -m.1 = m.1 - n.1; abel]
    by_cases hmn : m = n
    · subst hmn
      have hsum : (∑ i, (σ m).1 i * ω i : ℝ) = -(∑ i, m.1 i * ω i : ℝ) := by
        change ∑ i, (-m.1 i) * ω i = -(∑ i, m.1 i * ω i); simp [neg_mul, Finset.sum_neg_distrib]
      have harg : -z + ((∑ i, (σ m).1 i * ω i : ℝ) : ℂ) =
          -(z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) := by rw [hsum, Complex.ofReal_neg]; ring
      have hz_mem : z + ((∑ i, m.1 i * ω i : ℝ) : ℂ) ∈ complexStrip R := by
        simpa [mem_complexStrip] using mem_complexStrip.mp hz
      simp only [↓reduceIte, harg, hv _ hz_mem]
    · simp [hmn, show σ n ≠ σ m from fun h ↦ hmn (σ.injective h).symm]
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self σ, hmat]

/-- Center-symmetry `det (M (2 * c - z)) = det (M z)` on `complexStrip R` for centers
`c ∈ {0, 1 / 2}` when `Λ` is symmetric about `0` and `v` is `1`-periodic and even on
`complexStrip R`. -/
theorem det_blockOpMat_two_mul_center_sub {d : ℕ} [DecidableEq (Fin d → ℝ)]
    {Λ : Finset (Fin d → ℝ)} (hΛ : ∀ n, n ∈ Λ ↔ -n ∈ Λ) {R : ℝ} {v : ℂ → ℂ}
    (hper : ∀ z, v (z + 1) = v z) (heven : ∀ z ∈ complexStrip R, v (-z) = v z)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) {c z : ℂ}
    (hc : c = 0 ∨ c = 1 / 2) (hz : z ∈ complexStrip R) :
    (blockOpMat Λ v ω E ε φ (2 * c - z)).det = (blockOpMat Λ v ω E ε φ z).det := by
  rcases hc with rfl | rfl
  · simpa using det_blockOpMat_even_on_strip hΛ heven ω E ε φ hz
  · have h2c : (2 * (1 / 2 : ℂ) - z) = -(z + ((-1 : ℤ) : ℂ)) := by push_cast; ring
    have hz1 : z + ((-1 : ℤ) : ℂ) ∈ complexStrip R := add_int_mem_complexStrip hz (-1)
    rw [h2c, det_blockOpMat_even_on_strip hΛ heven ω E ε φ hz1, blockOpMat_add_int Λ hper]

/-- Analyticity of each entry of `blockOpMat Λ v ω E ε φ z` on any set `U ⊆ complexStrip R` when
`v` is a cosine-type potential on `𝔻_R`. -/
theorem analyticOnNhd_blockOpMat_entry {d : ℕ} (Λ : Finset (Fin d → ℝ)) {R κ₁ κ₂ : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (E ε : ℂ)
    (φ : (Fin d → ℝ) → ℂ) {U : Set ℂ} (hU : U ⊆ complexStrip R) (m n : Λ) :
    AnalyticOnNhd ℂ (fun z ↦ blockOpMat Λ v ω E ε φ z m n) U := by
  classical
  have hv_anal : AnalyticOnNhd ℂ v (complexStrip R) :=
    ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.2.1
  intro z hz
  simp_rw [blockOpMat_apply]
  refine AnalyticAt.add ?_ analyticAt_const
  by_cases hmn : m = n
  · simp only [hmn, ↓reduceIte]
    have hshift : z + ((∑ i, n.1 i * ω i : ℝ) : ℂ) ∈ complexStrip R := by
      simpa [mem_complexStrip] using mem_complexStrip.mp (hU hz)
    exact ((hv_anal _ hshift).comp_of_eq (analyticAt_id.add analyticAt_const) rfl).sub
      analyticAt_const
  · simp only [hmn, ↓reduceIte]
    exact analyticAt_const

/-- Determinant of a finite matrix with analytic entries is analytic on `U`. -/
theorem analyticOnNhd_det_of_entries {n : Type*} [Fintype n] [DecidableEq n] {U : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ A z i j) U) :
    AnalyticOnNhd ℂ (fun z ↦ (A z).det) U := by
  have hfun : (fun z ↦ (A z).det) =
      fun z ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, A z (σ i) i := by
    funext z; simp [Matrix.det_apply']
  have hterm (σ : Equiv.Perm n) :
      AnalyticOnNhd ℂ (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, A z (σ i) i) U := by
    have hprod : AnalyticOnNhd ℂ (fun z ↦ ∏ i : n, A z (σ i) i) U := by
      convert Finset.analyticOnNhd_prod (Finset.univ : Finset n) fun i _ ↦ hA (σ i) i using 1
      ext z; simp
    exact analyticOnNhd_const.mul hprod
  rw [hfun]
  convert Finset.analyticOnNhd_sum (Finset.univ : Finset (Equiv.Perm n)) fun σ _ ↦ hterm σ using 1
  ext z; simp

/-- Every entry of `(A z).adjugate` is analytic on `U` when `A z` has analytic entries. -/
theorem analyticOnNhd_adjugate_entry {n : Type*} [Fintype n] [DecidableEq n] {U : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ A z i j) U) (i j : n) :
    AnalyticOnNhd ℂ (fun z ↦ (A z).adjugate i j) U := by
  have hfun : (fun z ↦ (A z).adjugate i j) =
      fun z ↦ ((A z).updateRow j (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (A z) i j
  rw [hfun]
  refine analyticOnNhd_det_of_entries fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using analyticOnNhd_const
  · simpa [Matrix.updateRow_ne hr] using hA r c

/-- Every entry of `(A z)⁻¹` is analytic on `U` when `A z` has analytic entries and
`(A z).det ≠ 0` on `U`. -/
theorem analyticOnNhd_inv_entry {n : Type*} [Fintype n] [DecidableEq n] {U : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ A z i j) U)
    (hdet : ∀ z ∈ U, IsUnit (A z).det) (i j : n) :
    AnalyticOnNhd ℂ (fun z ↦ (A z)⁻¹ i j) U := by
  have hfun : (fun z ↦ (A z)⁻¹ i j) = fun z ↦ ((A z).det)⁻¹ * (A z).adjugate i j := by
    funext z; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hfun]
  exact ((analyticOnNhd_det_of_entries hA).inv fun z hz ↦ (hdet z hz).ne_zero).mul
    (analyticOnNhd_adjugate_entry hA i j)

/-- Entrywise analyticity of `schurComplement (M z)` on `U` when `M z` has analytic entries and
`block11 (M z)` is invertible on `U`. -/
theorem analyticOnNhd_schurComplement_entry {ι : Type*} [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}
    {U : Set ℂ} {M : ℂ → Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ}
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ M z i j) U)
    (hA : ∀ z ∈ U, IsUnit (block11 (M z)).det) (i j : Λ₂) :
    AnalyticOnNhd ℂ (fun z ↦ schurComplement (M z) i j) U := by
  have h11 : ∀ a b : Λ₁, AnalyticOnNhd ℂ (fun z ↦ block11 (M z) a b) U := fun a b ↦ by
    simpa only [block11_apply] using
      hM ⟨a.1, Finset.mem_union_left Λ₂ a.2⟩ ⟨b.1, Finset.mem_union_left Λ₂ b.2⟩
  have h12 : ∀ a : Λ₁, ∀ b : Λ₂, AnalyticOnNhd ℂ (fun z ↦ block12 (M z) a b) U := fun a b ↦ by
    simpa only [block12_apply] using
      hM ⟨a.1, Finset.mem_union_left Λ₂ a.2⟩ ⟨b.1, Finset.mem_union_right Λ₁ b.2⟩
  have h21 : ∀ a : Λ₂, ∀ b : Λ₁, AnalyticOnNhd ℂ (fun z ↦ block21 (M z) a b) U := fun a b ↦ by
    simpa only [block21_apply] using
      hM ⟨a.1, Finset.mem_union_right Λ₁ a.2⟩ ⟨b.1, Finset.mem_union_left Λ₂ b.2⟩
  have h22 : ∀ a b : Λ₂, AnalyticOnNhd ℂ (fun z ↦ block22 (M z) a b) U := fun a b ↦ by
    simpa only [block22_apply] using
      hM ⟨a.1, Finset.mem_union_right Λ₁ a.2⟩ ⟨b.1, Finset.mem_union_right Λ₁ b.2⟩
  have hinv : ∀ a b : Λ₁, AnalyticOnNhd ℂ (fun z ↦ (block11 (M z))⁻¹ a b) U :=
    analyticOnNhd_inv_entry h11 hA
  have hmul1 : ∀ a : Λ₂, ∀ b : Λ₁,
      AnalyticOnNhd ℂ (fun z ↦ (block21 (M z) * (block11 (M z))⁻¹) a b) U := by
    intro a b
    have hfun : (fun z ↦ (block21 (M z) * (block11 (M z))⁻¹) a b) =
        fun z ↦ ∑ k : Λ₁, block21 (M z) a k * (block11 (M z))⁻¹ k b := by
      funext z; simp [Matrix.mul_apply]
    rw [hfun]
    convert Finset.analyticOnNhd_sum (Finset.univ : Finset Λ₁) fun k _ ↦
      (h21 a k).mul (hinv k b) using 1
    ext z; simp
  have hmul2 : AnalyticOnNhd ℂ
      (fun z ↦ (block21 (M z) * (block11 (M z))⁻¹ * block12 (M z)) i j) U := by
    have hfun : (fun z ↦ (block21 (M z) * (block11 (M z))⁻¹ * block12 (M z)) i j) =
        fun z ↦ ∑ k : Λ₁, (block21 (M z) * (block11 (M z))⁻¹) i k * block12 (M z) k j := by
      funext z; simp [Matrix.mul_apply]
    rw [hfun]
    convert Finset.analyticOnNhd_sum (Finset.univ : Finset Λ₁) fun k _ ↦
      (hmul1 i k).mul (h12 k j) using 1
    ext z; simp
  have hsub : (fun z ↦ schurComplement (M z) i j) = fun z ↦
      block22 (M z) i j - (block21 (M z) * (block11 (M z))⁻¹ * block12 (M z)) i j := by
    funext z; simp [schurComplement_def]
  rw [hsub]
  exact (h22 i j).sub hmul2

/-- Analyticity of `z ↦ (schurComplement (M z)).det` on `U` when `M z` has analytic entries and
`block11 (M z)` is invertible on `U`. -/
theorem analyticOnNhd_schurComplement_det {ι : Type*} [DecidableEq ι] {Λ₁ Λ₂ : Finset ι}
    {U : Set ℂ} {M : ℂ → Matrix ↥(Λ₁ ∪ Λ₂) ↥(Λ₁ ∪ Λ₂) ℂ}
    (hM : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ M z i j) U)
    (hA : ∀ z ∈ U, IsUnit (block11 (M z)).det) :
    AnalyticOnNhd ℂ (fun z ↦ (schurComplement (M z)).det) U :=
  analyticOnNhd_det_of_entries (analyticOnNhd_schurComplement_entry hM hA)

/-- `block11` of `blockOpMat (Y ∪ A) ... z` equals `blockOpMat Y ... z`. -/
theorem block11_blockOpMat_union {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (Y A : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ)
    (φ : (Fin d → ℝ) → ℂ) (z : ℂ) :
    block11 (blockOpMat (Y ∪ A) v ω E ε φ z) = blockOpMat Y v ω E ε φ z := by
  ext m n
  rw [block11_apply, blockOpMat_apply, blockOpMat_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hne : (⟨m.1, Finset.mem_union_left A m.2⟩ : ↥(Y ∪ A)) ≠
        ⟨n.1, Finset.mem_union_left A n.2⟩ := fun h ↦
      hmn (Subtype.ext (congrArg (Subtype.val : ↥(Y ∪ A) → Fin d → ℝ) h))
    simp [hmn, hne]

/-- `block22` of `blockOpMat (Y ∪ A) ... z` equals `blockOpMat A ... z`. -/
theorem block22_blockOpMat_union {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (Y A : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ)
    (φ : (Fin d → ℝ) → ℂ) (z : ℂ) :
    block22 (blockOpMat (Y ∪ A) v ω E ε φ z) = blockOpMat A v ω E ε φ z := by
  ext m n
  rw [block22_apply, blockOpMat_apply, blockOpMat_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hne : (⟨m.1, Finset.mem_union_right Y m.2⟩ : ↥(Y ∪ A)) ≠
        ⟨n.1, Finset.mem_union_right Y n.2⟩ := fun h ↦
      hmn (Subtype.ext (congrArg (Subtype.val : ↥(Y ∪ A) → Fin d → ℝ) h))
    simp [hmn, hne]

end BlockOpAnalytic

/-! ### 2. Analytic Zero-Factorization Helpers on Closed Disks -/

section AnalyticFactorization

private lemma tendsto_punctured_in_closedBall {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {z : ℂ} (hz : z ∈ closedBall c ρ) (S : Finset ℂ) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 z) ∧ ∀ᶠ n in atTop, u n ∈ closedBall c ρ ∧ u n ∉ S := by
  have hz_norm : ‖z - c‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
  let u : ℕ → ℂ := fun n ↦
    if z = c then c + ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)
    else z + ((1 / (n + 2 : ℝ) : ℝ) : ℂ) * (c - z)
  have hu_tend : Tendsto u atTop (𝓝 z) := by
    have ht1 : Tendsto (fun n : ℕ ↦ ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have ht2 : Tendsto (fun n : ℕ ↦ ((1 / (n + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    by_cases hzc : z = c
    · subst hzc; simpa [u] using tendsto_const_nhds.add ht1
    · simpa [u, hzc] using tendsto_const_nhds.add (ht2.mul tendsto_const_nhds)
  have hu_ball : ∀ n : ℕ, u n ∈ closedBall c ρ := fun n ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    by_cases hzc : z = c
    · subst hzc
      simp only [u, ↓reduceIte, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hρ hn2)]
      exact div_le_self hρ.le (by linarith)
    · have hsub : u n - c = ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) * (z - c) := by
        simp only [u, hzc, ↓reduceIte]; push_cast; ring
      have h1_nn : 0 ≤ 1 - 1 / (n + 2 : ℝ) :=
        sub_nonneg.mpr ((div_le_one hn2).mpr (by linarith))
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1_nn]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by linarith [div_pos one_pos hn2])).trans hz_norm
  have hu_inj : Function.Injective u := fun m n hmn ↦ by
    by_cases hzc : z = c
    · simp only [u, hzc, ↓reduceIte, add_right_inj, Complex.ofReal_inj] at hmn
      have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hm0 hn0] at hmn
      exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hρ.ne' hmn)).symm
    · simp only [u, hzc, ↓reduceIte, add_right_inj] at hmn
      have hcz : c - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzc)
      have hcoef : (1 / ((m : ℝ) + 2) : ℝ) = 1 / ((n : ℝ) + 2) :=
        Complex.ofReal_inj.mp (mul_right_cancel₀ hcz hmn)
      have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hm0 hn0] at hcoef
      exact Nat.cast_injective (add_right_cancel (by linarith : (n : ℝ) + 2 = m + 2)).symm
  let P : ℕ → Prop := fun n ↦ u n ∈ closedBall c ρ ∧ u n ∉ S
  have hfin : {n : ℕ | ¬ P n}.Finite :=
    (S.finite_toSet.preimage hu_inj.injOn).subset fun n hn ↦ by
      simp only [P, Set.mem_ofPred_eq, hu_ball n, true_and, not_not] at hn; exact hn
  refine ⟨u, hu_tend, ?_⟩
  have hcof : ∀ᶠ n in (cofinite : Filter ℕ), P n := Filter.eventually_cofinite.mpr hfin
  rwa [Nat.cofinite_eq_atTop] at hcof

/-- **Single-root analytic factorization**: if `f` is analytic on `closedBall c ρ`, vanishes at
`c`, and satisfies `m₀ * ‖z - c‖ ≤ ‖f z‖` on `closedBall c ρ`, then `f z = (z - c) * g z` with
`g` analytic on `closedBall c ρ` and `m₀ ≤ ‖g z‖` everywhere on `closedBall c ρ`. -/
theorem analyticOnNhd_eq_sub_mul_of_norm_ge {c : ℂ} {ρ m₀ : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c ρ)) (hfc : f c = 0)
    (hlb : ∀ z ∈ closedBall c ρ, m₀ * ‖z - c‖ ≤ ‖f z‖) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c ρ) ∧
      (∀ z, f z = (z - c) * g z) ∧ ∀ z ∈ closedBall c ρ, m₀ ≤ ‖g z‖ := by
  have hc_mem : c ∈ closedBall c ρ := mem_closedBall_self hρ.le
  have hord : ∀ x ∈ ({c} : Finset ℂ), (1 : ℕ∞) ≤ analyticOrderAt f x := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    exact Order.one_le_iff_pos.mpr
      (pos_iff_ne_zero.mpr ((hf _ hc_mem).analyticOrderAt_ne_zero.mpr hfc))
  obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {c} (fun _ ↦ 1) hord
  have hfg' : ∀ z, f z = (z - c) * g z := fun z ↦ by
    simpa [Finset.prod_singleton, pow_one, smul_eq_mul] using hfg z
  have hne : ∀ z ∈ closedBall c ρ, z ≠ c → m₀ ≤ ‖g z‖ := fun z hz hzc ↦ by
    have h1 := hlb z hz
    rw [hfg' z, norm_mul, mul_comm ‖z - c‖ ‖g z‖] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr (sub_ne_zero.mpr hzc))
  refine ⟨g, hg, hfg', fun z hz ↦ ?_⟩
  by_cases hzc : z = c
  · subst hzc
    obtain ⟨u, hu_tend, hu_ev⟩ := tendsto_punctured_in_closedBall hρ hz {z}
    have hcont : Tendsto (fun n ↦ ‖g (u n)‖) atTop (𝓝 ‖g z‖) :=
      ((hg z hz).continuousAt.norm).tendsto.comp hu_tend
    exact ge_of_tendsto hcont (hu_ev.mono fun n ⟨hn_ball, hn_ne⟩ ↦
      hne (u n) hn_ball (by simpa using hn_ne))
  · exact hne z hz hzc

/-- **Symmetric two-root analytic factorization**: if `f` is analytic on `closedBall c ρ`,
vanishes at `c ± z₁` with `‖z₁‖ ≤ ρ / 2` (and satisfies `f (2 * c - z) = f z` on `ball c ρ` when
`z₁ = 0`), and obeys `m₀ * ‖(z - c - z₁) * (z - c + z₁)‖ ≤ ‖f z‖` on `closedBall c ρ`, then
`f z = (z - c - z₁) * (z - c + z₁) * g z` with `g` analytic on `closedBall c ρ` and
`m₀ ≤ ‖g z‖` everywhere on `closedBall c ρ`. -/
theorem analyticOnNhd_eq_quad_mul_of_norm_ge {c z₁ : ℂ} {ρ m₀ : ℝ} (hρ : 0 < ρ)
    (hz₁ : ‖z₁‖ ≤ ρ / 2) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c ρ))
    (hf1 : f (c + z₁) = 0) (hf2 : f (c - z₁) = 0)
    (hsym : z₁ = 0 → ∀ z ∈ ball c ρ, f (2 * c - z) = f z)
    (hlb : ∀ z ∈ closedBall c ρ, m₀ * ‖(z - c - z₁) * (z - c + z₁)‖ ≤ ‖f z‖) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c ρ) ∧
      (∀ z, f z = (z - c - z₁) * (z - c + z₁) * g z) ∧
      ∀ z ∈ closedBall c ρ, m₀ ≤ ‖g z‖ := by
  classical
  have hfac : ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c ρ) ∧
      ∀ z, f z = (z - c - z₁) * (z - c + z₁) * g z := by
    by_cases hz0 : z₁ = 0
    · subst hz0
      have hc_mem : c ∈ closedBall c ρ := mem_closedBall_self hρ.le
      have hf_c : AnalyticAt ℂ f c := hf c hc_mem
      have hderiv0 : deriv f c = 0 := by
        have hsub : HasDerivAt (fun z : ℂ ↦ 2 * c - z) (-1) c := by
          simpa using (hasDerivAt_const c (2 * c)).fun_sub (hasDerivAt_id c)
        have hf_at : HasDerivAt f (deriv f c) (2 * c - c) := by
          simpa [two_mul] using hf_c.differentiableAt.hasDerivAt
        have hcomp : HasDerivAt (fun z ↦ f (2 * c - z)) (deriv f c * (-1)) c :=
          HasDerivAt.comp c hf_at hsub
        have heq_nhd : (fun z ↦ f (2 * c - z)) =ᶠ[𝓝 c] f :=
          Filter.eventually_of_mem (ball_mem_nhds c hρ) fun z hz ↦ hsym rfl z hz
        have hd_eq : deriv f c * (-1) = deriv f c :=
          hcomp.unique (hf_c.differentiableAt.hasDerivAt.congr_of_eventuallyEq heq_nhd)
        linear_combination -hd_eq / 2
      have hord2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt f c := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_c]
        intro k hk
        interval_cases k
        · simpa using hf1
        · simpa [iteratedDeriv_one] using hderiv0
      obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {c} (fun _ ↦ 2) (by simpa using hord2)
      refine ⟨g, hg, fun z ↦ ?_⟩
      simpa [Finset.prod_singleton, smul_eq_mul, sq, mul_assoc] using hfg z
    · have hne : c + z₁ ≠ c - z₁ := fun h ↦
        hz0 (mul_left_cancel₀ two_ne_zero (by linear_combination h : (2 : ℂ) * z₁ = 2 * 0))
      have hm1 : c + z₁ ∈ closedBall c ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
      have hm2 : c - z₁ ∈ closedBall c ρ := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
      have hord : ∀ x ∈ ({c + z₁, c - z₁} : Finset ℂ), (1 : ℕ∞) ≤ analyticOrderAt f x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · have hne0 : analyticOrderAt f (c + z₁) ≠ 0 :=
            (hf _ hm1).analyticOrderAt_ne_zero.mpr hf1
          exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
        · rw [Finset.mem_singleton] at hx2; subst hx2
          have hne0 : analyticOrderAt f (c - z₁) ≠ 0 :=
            (hf _ hm2).analyticOrderAt_ne_zero.mpr hf2
          exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
      obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {c + z₁, c - z₁} (fun _ ↦ 1) hord
      refine ⟨g, hg, fun z ↦ ?_⟩
      have h := hfg z
      rw [Finset.prod_pair hne, pow_one, pow_one, smul_eq_mul] at h
      rw [h]; ring
  obtain ⟨g, hg, hfg⟩ := hfac
  have hne : ∀ z ∈ closedBall c ρ, z ≠ c + z₁ → z ≠ c - z₁ → m₀ ≤ ‖g z‖ := fun z hz h1 h2 ↦ by
    have hq_nz : (z - c - z₁) * (z - c + z₁) ≠ 0 :=
      mul_ne_zero (fun h ↦ h1 (by linear_combination h)) (fun h ↦ h2 (by linear_combination h))
    have hlbz : m₀ * ‖(z - c - z₁) * (z - c + z₁)‖ ≤ ‖(z - c - z₁) * (z - c + z₁)‖ * ‖g z‖ := by
      simpa only [hfg z, norm_mul] using hlb z hz
    rw [mul_comm _ ‖g z‖] at hlbz
    exact le_of_mul_le_mul_right hlbz (norm_pos_iff.mpr hq_nz)
  refine ⟨g, hg, hfg, fun z hz ↦ ?_⟩
  by_cases h12 : z = c + z₁ ∨ z = c - z₁
  · obtain ⟨u, hu_tend, hu_ev⟩ := tendsto_punctured_in_closedBall hρ hz {c + z₁, c - z₁}
    have hcont : Tendsto (fun n ↦ ‖g (u n)‖) atTop (𝓝 ‖g z‖) :=
      ((hg z hz).continuousAt.norm).tendsto.comp hu_tend
    exact ge_of_tendsto hcont (hu_ev.mono fun n ⟨hn_ball, hn_not⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn_not
      exact hne (u n) hn_ball hn_not.1 hn_not.2)
  · push Not at h12
    exact hne z hz h12.1 h12.2

end AnalyticFactorization

/-! ### 3. Diagonal-Shift Perturbation and Neumann Diagonal Estimate -/

section DiagonalShiftPerturb

/-- Stability of finite-subset Green's functions under complex diagonal perturbations of the phase
`w₀ ↦ z` for `shiftedOp`: if `shiftedOp v ω φ ε w₀ E` is invertible on `Λ_sub` with `0`-norm
`≤ B₀` and `α`-norm `≤ B_α`, and `C_lip * torusComplexNorm (z - w₀) * B₀ ≤ 1 / 2`, then
`shiftedOp v ω φ ε z E` is invertible on `Λ_sub` with `0`-norm `≤ 2 * B₀` and `α`-norm
`≤ (3 / 2) * (pertConst α).toReal * B_α`. -/
theorem greenOp_shiftedOp_complex_perturb {d : ℕ} {R κ₁ κ₂ α B₀ Bα : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hα : 0 ≤ α) (hB₀ : 0 ≤ B₀)
    (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε E w₀ z : ℂ)
    (hw₀ : w₀ ∈ complexStrip R) (hz : z ∈ complexStrip R)
    (Λ_sub : Finset (Fin d → ℤ))
    (hinv : IsInvertibleOn (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w₀ E))
    (hle0 : sobolevNorm 0 (greenOp (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w₀ E)) ≤
      ENNReal.ofReal B₀)
    (hleα : sobolevNorm α (greenOp (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w₀ E)) ≤
      ENNReal.ofReal Bα)
    (hsmall : κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (z - w₀) * B₀ ≤ 1 / 2) :
    IsInvertibleOn (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε z E) ∧
      sobolevNorm 0 (greenOp (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε z E)) ≤
        ENNReal.ofReal (2 * B₀) ∧
      sobolevNorm α (greenOp (Λ_sub : Set (Fin d → ℤ)) (shiftedOp v ω φ ε z E)) ≤
        ENNReal.ofReal ((3 / 2) * (pertConst α).toReal * Bα) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with
    ⟨hR, _, hκ₂, hper, hanal, hbound⟩
  have hmem_z : ∀ n : Fin d → ℤ, z + (dotOmega n ω : ℂ) ∈ complexStrip R := fun n ↦ by
    simpa [mem_complexStrip] using mem_complexStrip.mp hz
  have hmem_w : ∀ n : Fin d → ℤ, w₀ + (dotOmega n ω : ℂ) ∈ complexStrip R := fun n ↦ by
    simpa [mem_complexStrip] using mem_complexStrip.mp hw₀
  have hvb_z : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (z + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hv.continuousOn (hmem_z n)⟩
  have hvb_w : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (w₀ + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hv.continuousOn (hmem_w n)⟩
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v (z + (dotOmega n ω : ℂ)) - v (w₀ + (dotOmega n ω : ℂ))
  have hf_lip (n : Fin d → ℤ) : ‖f n‖ ≤ κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (z - w₀) := by
    have hz1 := hmem_z n; have hw1 := hmem_w n
    have hupper := (hbound _ hz1 _ hw1).2
    have hdiff : (z + (dotOmega n ω : ℂ)) - (w₀ + (dotOmega n ω : ℂ)) = z - w₀ := by ring
    have him : |((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).im| ≤ 2 * R := by
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      linarith [abs_add_le z.im w₀.im, mem_complexStrip.mp hz, mem_complexStrip.mp hw₀]
    have hsum_le : torusComplexNorm ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))) ≤
        1 / 2 + 2 * R := by
      rw [torusComplexNorm_def]
      have hre := torusRealNorm_le_half ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).re
      have hre0 := torusRealNorm_nonneg ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).re
      have him2 : ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).im ^ 2 ≤ (2 * R) ^ 2 := by
        nlinarith [sq_abs ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).im,
          abs_nonneg ((z + (dotOmega n ω : ℂ)) + (w₀ + (dotOmega n ω : ℂ))).im]
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    rw [hdiff] at hupper
    exact hupper.trans <| (mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg hκ₂.le (torusComplexNorm_nonneg _))).trans_eq (by ring)
  have hC_nn : 0 ≤ κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (z - w₀) :=
    mul_nonneg (mul_nonneg hκ₂.le (by linarith)) (torusComplexNorm_nonneg _)
  let ΛS : Set (Fin d → ℤ) := (Λ_sub : Set (Fin d → ℤ))
  let g : (Fin d → ℤ) → ℂ := Set.indicator ΛS f
  have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) :=
    ⟨κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (z - w₀), by
      rintro _ ⟨n, rfl⟩; by_cases hn : n ∈ ΛS
      · simp only [g, Set.indicator_of_mem hn]; exact hf_lip n
      · simp only [g, Set.indicator_of_notMem hn, norm_zero]; exact hC_nn⟩
  let T₁ := shiftedOp v ω φ ε w₀ E
  let T₂ := shiftedOp v ω φ ε z E
  let M : L2Op d := restrictSub T₁ ΛS
  let N : L2Op d := greenOp ΛS T₁
  let P : L2Op d := diagOp g
  have hP_blk : InBlockOp ΛS ΛS P := inBlockOp_iff_opEntry.mpr fun m n hmn ↦ by
    rw [opEntry_diagOp hgbdd]
    by_cases h : m = n
    · subst h; rcases hmn with hm | hm <;> simp [g, hm]
    · simp [h]
  have hM_add_P : M + P = restrictSub T₂ ΛS := ext_opEntry fun m n ↦ by
    rw [opEntry_add, opEntry_restrictSub, opEntry_restrictSub, opEntry_diagOp hgbdd]
    by_cases hm : m ∈ ΛS <;> by_cases hn : n ∈ ΛS
    · simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      rw [show T₁ = shiftedOp v ω φ ε w₀ E from rfl, show T₂ = shiftedOp v ω φ ε z E from rfl,
        shiftedOp_def, shiftedOp_def, qpHamiltonian_def, qpHamiltonian_def]
      simp only [opEntry_sub, opEntry_add, opEntry_smul, opEntry_diagOp hvb_w,
        opEntry_diagOp hvb_z, g, Set.indicator_of_mem hm]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, f]; ring
      · simp only [hmn, ↓reduceIte]; ring
    · simp [hm, hn, g, show m ≠ n from fun h ↦ hn (h ▸ hm)]
    · simp [hm, hn, g, show m ≠ n from fun h ↦ hm (h ▸ hn)]
    · simp [hm, hn, g]
  have hMN : IsLeftInverse ΛS ΛS M N :=
    isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub _ _, greenOp_inBlockOp _ _,
      greenOp_comp_restrictSub hinv⟩
  have hP_norm (β : ℝ) :
      sobolevNorm β P ≤ ENNReal.ofReal (κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (z - w₀)) := by
    rw [sobolevNorm_diagOp β hgbdd]
    refine iSup_le fun n ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hn : n ∈ ΛS
    · simp only [g, Set.indicator_of_mem hn]; exact hf_lip n
    · simp only [g, Set.indicator_of_notMem hn, norm_zero]; exact hC_nn
  have hNP0 : sobolevNorm 0 N * sobolevNorm 0 P ≤ ENNReal.ofReal (1 / 2) :=
    (mul_le_mul' hle0 (hP_norm 0)).trans <| by
      rw [← ENNReal.ofReal_mul hB₀, mul_comm B₀]
      exact ENNReal.ofReal_le_ofReal hsmall
  obtain ⟨N_P, hNP_left, hNP_0, hNP_α⟩ := perturbation_leftInverse hMN hP_blk hNP0
  rw [hM_add_P] at hNP_left
  obtain ⟨hinv₂, hG₂⟩ := isInvertibleOn_of_leftInverse_finite hNP_left
  have hN0_le_α : sobolevNorm 0 N ≤ sobolevNorm α N := sobolevNorm_mono hα N
  have hNP_0' : sobolevNorm 0 N_P ≤ ENNReal.ofReal (2 * B₀) := by
    calc sobolevNorm 0 N_P ≤ 2 * sobolevNorm 0 N := hNP_0
      _ ≤ 2 * ENNReal.ofReal B₀ := by gcongr
      _ = ENNReal.ofReal (2 * B₀) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hNP_α' : sobolevNorm α N_P ≤ ENNReal.ofReal ((3 / 2) * (pertConst α).toReal * Bα) := by
    have hprod_le :
        (sobolevNorm 0 N) ^ 2 * sobolevNorm α P ≤ ENNReal.ofReal (1 / 2) * sobolevNorm α N := by
      have h0P : sobolevNorm 0 N * sobolevNorm α P ≤ ENNReal.ofReal (1 / 2) :=
        (mul_le_mul' hle0 (hP_norm α)).trans <| by
          rw [← ENNReal.ofReal_mul hB₀, mul_comm B₀]; exact ENNReal.ofReal_le_ofReal hsmall
      rw [sq, mul_assoc]
      calc sobolevNorm 0 N * (sobolevNorm 0 N * sobolevNorm α P)
          ≤ sobolevNorm 0 N * ENNReal.ofReal (1 / 2) := by gcongr
        _ = ENNReal.ofReal (1 / 2) * sobolevNorm 0 N := mul_comm _ _
        _ ≤ ENNReal.ofReal (1 / 2) * sobolevNorm α N := by gcongr
    have hsum_le : sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P ≤
        ENNReal.ofReal ((3 / 2) * Bα) := by
      calc sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P
          ≤ sobolevNorm α N + ENNReal.ofReal (1 / 2) * sobolevNorm α N := by gcongr
        _ = ENNReal.ofReal (3 / 2) * sobolevNorm α N := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
              ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, add_mul, one_mul]
        _ ≤ ENNReal.ofReal (3 / 2) * ENNReal.ofReal Bα := by gcongr
        _ = ENNReal.ofReal ((3 / 2) * Bα) := (ENNReal.ofReal_mul (by norm_num)).symm
    calc sobolevNorm α N_P
        ≤ pertConst α * (sobolevNorm α N + (sobolevNorm 0 N) ^ 2 * sobolevNorm α P) := hNP_α α hα
      _ ≤ pertConst α * ENNReal.ofReal ((3 / 2) * Bα) := by gcongr
      _ = ENNReal.ofReal ((pertConst α).toReal * ((3 / 2) * Bα)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (pertConst_lt_top α).ne]
      _ = ENNReal.ofReal ((3 / 2) * (pertConst α).toReal * Bα) := by ring_nf
  exact ⟨hinv₂, hG₂.symm ▸ hNP_0', hG₂.symm ▸ hNP_α'⟩

/-- Neumann-series invertibility and `0`-Sobolev norm bound for `shiftedOp v ω φ ε w E` on a
finite integer subset `Λ_int`, when every diagonal entry satisfies `m_d ≤ ‖v (w + n · ω) - E‖`
and `‖ε‖ * W_norm ≤ (1 / 2) * m_d`. -/
theorem greenOp_shiftedOp_diag_neumann {d : ℕ} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d → ℤ) → ℂ}
    (ε E w : ℂ) (hw : w ∈ complexStrip R) {m_d W_norm : ℝ} (hm : 0 < m_d)
    (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hsmall : ‖ε‖ * W_norm ≤ (1 / 2) * m_d) (Λ_int : Finset (Fin d → ℤ))
    (hdiag : ∀ n ∈ Λ_int, m_d ≤ ‖v (w + (dotOmega n ω : ℂ)) - E‖) :
    IsInvertibleOn (Λ_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E) ∧
      sobolevNorm 0 (greenOp (Λ_int : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w E)) ≤
        ENNReal.ofReal (2 / m_d) := by
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hmem : ∀ n : Fin d → ℤ, w + (dotOmega n ω : ℂ) ∈ complexStrip R := fun n ↦ by
    simpa [mem_complexStrip] using mem_complexStrip.mp hw
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (w + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hv.continuousOn (hmem n)⟩
  let ΛS : Set (Fin d → ℤ) := (Λ_int : Set (Fin d → ℤ))
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v (w + (dotOmega n ω : ℂ)) - E
  let g : (Fin d → ℤ) → ℂ := Set.indicator ΛS fun n ↦ (f n)⁻¹
  have hg_norm (n : Fin d → ℤ) : ‖g n‖ ≤ m_d⁻¹ := by
    by_cases hn : n ∈ ΛS
    · simp only [g, Set.indicator_of_mem hn, norm_inv]
      exact inv_anti₀ hm (hdiag n hn)
    · simp only [g, Set.indicator_of_notMem hn, norm_zero]; positivity
  have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) := ⟨m_d⁻¹, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩
  let D : L2Op d := restrictSub (diagOp f) ΛS
  let Dinv : L2Op d := diagOp g
  let W : L2Op d := restrictSub (ε • hoppingOp φ) ΛS
  have hT_split : restrictSub (shiftedOp v ω φ ε w E) ΛS = D + W := by
    rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε w E hvb]
    simp only [D, W, restrictSub_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      add_comm]; rfl
  have hDinv_blk : InBlockOp ΛS ΛS Dinv := inBlockOp_iff_opEntry.mpr fun m n hmn ↦ by
    rw [opEntry_diagOp hgbdd]
    by_cases h : m = n
    · subst h; rcases hmn with hm' | hm' <;> simp [g, hm']
    · simp [h]
  have hDinv_norm : sobolevNorm 0 Dinv ≤ ENNReal.ofReal m_d⁻¹ := by
    rw [sobolevNorm_diagOp 0 hgbdd]
    refine iSup_le fun n ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hK_norm : sobolevNorm 0 (Dinv ∘L W) ≤ ENNReal.ofReal (1 / 2) := by
    have hW0' : sobolevNorm 0 W ≤ ENNReal.ofReal (‖ε‖ * W_norm) :=
      (sobolevNorm_restrictSub_le 0 _ ΛS).trans <| by
        rw [sobolevNorm_smul]
        calc (‖ε‖₊ : ℝ≥0∞) * sobolevNorm 0 (hoppingOp φ)
            ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal W_norm := by gcongr
          _ = ENNReal.ofReal (‖ε‖ * W_norm) := by
              rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    calc sobolevNorm 0 (Dinv ∘L W) ≤ sobolevNorm 0 Dinv * sobolevNorm 0 W :=
          sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal m_d⁻¹ * ENNReal.ofReal (‖ε‖ * W_norm) := mul_le_mul' hDinv_norm hW0'
      _ = ENNReal.ofReal (m_d⁻¹ * (‖ε‖ * W_norm)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal <| by
          calc m_d⁻¹ * (‖ε‖ * W_norm) ≤ m_d⁻¹ * ((1 / 2) * m_d) := by gcongr
            _ = 1 / 2 := by field_simp [hm.ne']
  obtain ⟨S, hS_blk, hS_L, _, hS0, _⟩ :=
    one_add_inv_sobolevNorm_le (inBlockOp_comp hDinv_blk (inBlockOp_restrictSub _ _)) hK_norm
  have hDinv_D : Dinv ∘L D = restrictOp ΛS := ext_opEntry fun m n ↦ by
    rw [opEntry_comp, tsum_eq_single m (fun k hk ↦ by rw [opEntry_diagOp hgbdd]; simp [Ne.symm hk]),
      opEntry_diagOp hgbdd, opEntry_restrictSub, opEntry_restrictOp]
    have hfb : BddAbove (Set.range fun n ↦ ‖f n‖) := bddAbove_potential_sub_const E hvb
    by_cases hm' : m ∈ ΛS
    · by_cases hmn : m = n
      · subst hmn
        have hfne : f m ≠ 0 := norm_pos_iff.mp (hm.trans_le (hdiag m hm'))
        simp [g, hm', opEntry_diagOp hfb, inv_mul_cancel₀ hfne]
      · simp [g, hm', hmn, opEntry_diagOp hfb]
    · simp [g, hm']
  have hleft : IsLeftInverse ΛS ΛS (restrictSub (shiftedOp v ω φ ε w E) ΛS) (S ∘L Dinv) :=
    isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub _ _, inBlockOp_comp hS_blk hDinv_blk, by
      rw [hT_split, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hDinv_D, hS_L]⟩
  obtain ⟨hinv, hG⟩ := isInvertibleOn_of_leftInverse_finite hleft
  refine ⟨hinv, hG.symm ▸ (sobolevNorm_zero_comp_le S Dinv).trans ?_⟩
  calc sobolevNorm 0 S * sobolevNorm 0 Dinv ≤ 2 * ENNReal.ofReal m_d⁻¹ :=
        mul_le_mul' hS0 hDinv_norm
    _ = ENNReal.ofReal (2 / m_d) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv]

end DiagonalShiftPerturb

/-! ### 4. Schur Complement Helpers and Resolvent Comparison -/

section SchurHelpers

/-- Diagonal matrix `diag(v (z + m · ω) - E)` on a finite subset `Λ ⊂ ℝ^d`. -/
noncomputable def diagBlockMat {d : ℕ} (Λ : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (E z : ℂ) : Matrix Λ Λ ℂ :=
  let _ : DecidableEq (Fin d → ℝ) := Classical.decEq _
  Matrix.diagonal fun m : Λ ↦ v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E

theorem diagBlockMat_def {d : ℕ} (Λ : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (E z : ℂ) :
    diagBlockMat Λ v ω E z =
      let _ : DecidableEq (Fin d → ℝ) := Classical.decEq _
      Matrix.diagonal fun m : Λ ↦ v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E := by rfl

@[simp] theorem diagBlockMat_apply_self {d : ℕ} (Λ : Finset (Fin d → ℝ)) (v : ℂ → ℂ)
    (ω : Fin d → ℝ) (E z : ℂ) (m : Λ) :
    diagBlockMat Λ v ω E z m m = v (z + ((∑ i, m.1 i * ω i : ℝ) : ℂ)) - E := by
  simp [diagBlockMat_def]

theorem diagBlockMat_apply_ne {d : ℕ} (Λ : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (E z : ℂ) {m n : Λ} (h : m ≠ n) : diagBlockMat Λ v ω E z m n = 0 := by
  simp [diagBlockMat_def, h]

/-- Any analytic cosine-type potential on `𝔻_R` has strictly positive strip supremum norm
`0 < stripSupNorm R v`. -/
theorem stripSupNorm_pos {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    0 < stripSupNorm R v := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, _, hbound⟩
  have h0 : (0 : ℂ) ∈ complexStrip R := ofReal_mem_complexStrip hR.le 0
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ complexStrip R := ofReal_mem_complexStrip hR.le (1 / 2)
  have hlow := (hbound _ hhalf _ h0).1
  rw [sub_zero, add_zero, torusComplexNorm_ofReal,
    torusRealNorm_eq_abs_of_abs_le_half (by norm_num), abs_of_pos (by norm_num)] at hlow
  have hle1 := norm_le_stripSupNorm hper hv.continuousOn hhalf
  have hle2 := norm_le_stripSupNorm hper hv.continuousOn h0
  have htri : ‖v ((1 / 2 : ℝ) : ℂ) - v 0‖ ≤ ‖v ((1 / 2 : ℝ) : ℂ)‖ + ‖v 0‖ := norm_sub_le _ _
  linarith

/-- `0`-Sobolev norm bound `matZeroNorm (diagBlockMat Λ v ω E z) ≤ 2 * stripSupNorm R v`. -/
theorem matZeroNorm_diagBlockMat_le {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (Λ : Finset (Fin d → ℝ)) {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v)
    (ω : Fin d → ℝ) {θ₀ z : ℂ} (hθ₀ : θ₀ ∈ complexStrip R) (hz : z ∈ complexStrip R) :
    matZeroNorm (diagBlockMat Λ v ω (v θ₀) z) ≤ 2 * stripSupNorm R v := by
  change rectMatZeroNorm (diagBlockMat Λ v ω (v θ₀) z) ≤ 2 * stripSupNorm R v
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hv_sup := stripSupNorm_pos hv
  by_cases hΛ : Λ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΛ
    have h0mem : (0 : Fin d → ℝ) ∈ diffFinset Λ Λ :=
      mem_diffFinset.mpr ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩
    have hother : ∀ k ∈ diffFinset Λ Λ, k ≠ 0 →
        (rectMatDiagSup (diagBlockMat Λ v ω (v θ₀) z) k : ℝ) = 0 := by
      intro k _ hk
      suffices rectMatDiagSup (diagBlockMat Λ v ω (v θ₀) z) k = 0 by simp [this]
      rw [rectMatDiagSup_def, show (0 : NNReal) = ⊥ from rfl, Finset.sup_eq_bot_iff]
      intro p _; split_ifs with hp
      · have hne : p.1 ≠ p.2 := fun h ↦ hk (by simpa [h] using hp.symm)
        rw [diagBlockMat_apply_ne _ _ _ _ _ hne]; simp
      · rfl
    rw [rectMatZeroNorm_def, Finset.sum_eq_single 0 hother (fun h ↦ absurd h0mem h)]
    have hnn : rectMatDiagSup (diagBlockMat Λ v ω (v θ₀) z) 0 ≤
        Real.toNNReal (2 * stripSupNorm R v) := by
      rw [rectMatDiagSup_def]; refine Finset.sup_le fun p _ ↦ ?_
      split_ifs with hp
      · have hp12 : p.1 = p.2 := Subtype.ext (sub_eq_zero.mp hp)
        rw [hp12, diagBlockMat_apply_self]
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by linarith)]
        have hz_mem : z + ((∑ i, p.2.1 i * ω i : ℝ) : ℂ) ∈ complexStrip R := by
          simpa [mem_complexStrip] using mem_complexStrip.mp hz
        exact (norm_sub_le _ _).trans
          ((add_le_add (norm_le_stripSupNorm hper hv.continuousOn hz_mem)
            (norm_le_stripSupNorm hper hv.continuousOn hθ₀)).trans_eq (two_mul _).symm)
      · exact bot_le
    calc (rectMatDiagSup (diagBlockMat Λ v ω (v θ₀) z) 0 : ℝ)
        ≤ (Real.toNNReal (2 * stripSupNorm R v) : ℝ) := by exact_mod_cast hnn
      _ = 2 * stripSupNorm R v := Real.coe_toNNReal _ (by linarith)
  · obtain rfl : Λ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΛ
    rw [rectMatZeroNorm_def, diffFinset_def]
    simp only [Finset.empty_product, Finset.image_empty, Finset.sum_empty]
    linarith

/-- Diagonal-supremum bound for a block-diagonal direct sum `unionFromBlocks hdisj A 0 0 D`:
every `k`-diagonal supremum is at most `max (rectMatDiagSup A k) (rectMatDiagSup D k)`. -/
theorem rectMatDiagSup_unionFromBlocks_directSum_le {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    {Λ₁ Λ₂ : Finset ι} (hdisj : Disjoint Λ₁ Λ₂) (A : Matrix Λ₁ Λ₁ ℂ) (D : Matrix Λ₂ Λ₂ ℂ)
    (k : ι) :
    (rectMatDiagSup (unionFromBlocks hdisj A 0 0 D) k : ℝ) ≤
      max (rectMatDiagSup A k : ℝ) (rectMatDiagSup D k : ℝ) := by
  suffices rectMatDiagSup (unionFromBlocks hdisj A 0 0 D) k ≤
      max (rectMatDiagSup A k) (rectMatDiagSup D k) by
    exact_mod_cast this
  rw [rectMatDiagSup_def]
  refine Finset.sup_le fun p _ ↦ ?_
  split_ifs with hp
  · rcases Finset.mem_union.mp p.1.2 with h1 | h1 <;> rcases Finset.mem_union.mp p.2.2 with h2 | h2
    · have hp1 : p.1 = (unionEquivSum hdisj).symm (Sum.inl ⟨p.1.1, h1⟩) := by ext; simp
      have hp2 : p.2 = (unionEquivSum hdisj).symm (Sum.inl ⟨p.2.1, h2⟩) := by ext; simp
      rw [hp1, hp2, unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj).apply_symm_apply, (unionEquivSum hdisj).apply_symm_apply,
        Matrix.fromBlocks_apply₁₁]
      exact (hp ▸ nnnorm_entry_le_rectMatDiagSup A ⟨p.1.1, h1⟩ ⟨p.2.1, h2⟩).trans
        (le_max_left _ _)
    · have hp1 : p.1 = (unionEquivSum hdisj).symm (Sum.inl ⟨p.1.1, h1⟩) := by ext; simp
      have hp2 : p.2 = (unionEquivSum hdisj).symm (Sum.inr ⟨p.2.1, h2⟩) := by ext; simp
      rw [hp1, hp2, unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj).apply_symm_apply, (unionEquivSum hdisj).apply_symm_apply,
        Matrix.fromBlocks_apply₁₂]
      simp
    · have hp1 : p.1 = (unionEquivSum hdisj).symm (Sum.inr ⟨p.1.1, h1⟩) := by ext; simp
      have hp2 : p.2 = (unionEquivSum hdisj).symm (Sum.inl ⟨p.2.1, h2⟩) := by ext; simp
      rw [hp1, hp2, unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj).apply_symm_apply, (unionEquivSum hdisj).apply_symm_apply,
        Matrix.fromBlocks_apply₂₁]
      simp
    · have hp1 : p.1 = (unionEquivSum hdisj).symm (Sum.inr ⟨p.1.1, h1⟩) := by ext; simp
      have hp2 : p.2 = (unionEquivSum hdisj).symm (Sum.inr ⟨p.2.1, h2⟩) := by ext; simp
      rw [hp1, hp2, unionFromBlocks_def, Matrix.submatrix_apply,
        (unionEquivSum hdisj).apply_symm_apply, (unionEquivSum hdisj).apply_symm_apply,
        Matrix.fromBlocks_apply₂₂]
      exact (hp ▸ nnnorm_entry_le_rectMatDiagSup D ⟨p.1.1, h1⟩ ⟨p.2.1, h2⟩).trans
        (le_max_right _ _)
  · exact bot_le

end SchurHelpers

end Papers.arxiv_2408_01913
