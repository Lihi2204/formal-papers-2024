module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13974.ResidualBound
public import Papers.arxiv_2404_13974.TemporalGrid

/-!
# Spatial Spectral Enclosure and Loewner Sandwiches

This module formalizes Lemma 4 (spectral enclosure of $\tau(\mathbf{W}_m^{(\beta)})^{-1}
\mathbf{W}_m^{(\beta)}$), Lemma 5 (Loewner antitonicity of inverses of positive definite matrices),
and Proposition 2 (spatial Loewner sandwiches relating $\mathbf{B}$ and $\mathbf{B}_\tau$) for
Xuelei Lin, Jiamei Dong, and Sean Hon, *A single-sided all-at-once preconditioning for linear
system from a non-local evolutionary equation with weakly singular kernels*, `arXiv:2404.13974v1`,
under standard Lean axioms.

## Main declarations

- **Spectral enclosure (Lemma 4)**: `Papers.arxiv_2404_13974.posDef_tauMatrix`,
  `Papers.arxiv_2404_13974.tauHankel_nonpos`,
  `Papers.arxiv_2404_13974.tauMatrix_diag_ge_w_zero`,
  `Papers.arxiv_2404_13974.tauMatrix_offDiag_nonpos`,
  `Papers.arxiv_2404_13974.tauMatrix_row_dominance_margin`,
  `Papers.arxiv_2404_13974.spectrum_tauMatrix_inv_mul_tauHankel_subset`,
  `Papers.arxiv_2404_13974.spectrum_tauMatrix_inv_mul_spatialToeplitz_subset`,
  `Papers.arxiv_2404_13974.spectrum_complex_tauMatrix_inv_mul_spatialToeplitz_subset`.
- **Spatial Loewner inequalities (Proposition 2 and Lemma 5)**:
  `Papers.arxiv_2404_13974.posDef_inv_loewner_antitone`,
  `Papers.arxiv_2404_13974.spatialMatrix_loewner_sandwich_tauSpatialMatrix`,
  `Papers.arxiv_2404_13974.sqrt_spatialMatrix_mul_tauSpatialMatrix_inv_sandwich`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`), Section 3.1:
  Lemma 4 (`\label{taumatprecspectralm}`, lines 419–476), Proposition 2 (`\label{taumatneqs}`,
  lines 483–489), and Lemma 5 (`\label{spdneqs}`, lines 506–508).
- Formalization notes: None.
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### 1. Spectral Enclosure of $\tau(\mathbf{W}_m^{(\beta)})^{-1} \mathbf{W}_m^{(\beta)}$ -/

section TauSpectralEnclosure

/-- Positive definiteness $\tau(\mathbf{W}_m^{(\beta)}) \succ \mathbf{O}$ for every $m \ge 0$
under `IsSpatialSchemeWeights β w`. -/
theorem posDef_tauMatrix {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) (m : ℕ) :
    (Matrix.tauMatrix m w).PosDef := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Matrix.isHermitian_tauMatrix 0 w, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · exact Matrix.posDef_tauMatrix_of_diag_dom
      (fun k hk ↦ hw.w_nonpos k (Finset.mem_Ico.mp hk).1) (hw.partialSum_pos m hm)

/-- Nonpositivity of all entries of the Hankel correction $\mathbf{H}_m^{(\beta)}$ under
`IsSpatialSchemeWeights β w`. -/
theorem tauHankel_nonpos {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) (m : ℕ)
    (i j : Fin m) : Matrix.tauHankel m w i j ≤ 0 := by
  rw [Matrix.tauHankel_apply]
  split_ifs with h1 h2
  · exact hw.w_nonpos _ (by omega)
  · exact hw.w_nonpos _ (by omega)
  · exact le_rfl

/-- Diagonal entries of $\tau(\mathbf{W}_m^{(\beta)})$ satisfy $p_{ii} \ge w_0 > 0$. -/
theorem tauMatrix_diag_ge_w_zero {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) (m : ℕ)
    (i : Fin m) : w 0 ≤ Matrix.tauMatrix m w i i ∧ 0 < Matrix.tauMatrix m w i i := by
  have hh := tauHankel_nonpos hw m i i
  rw [Matrix.tauMatrix_def, Matrix.sub_apply, Matrix.symmToeplitz_apply, sub_self, Int.natAbs_zero]
  exact ⟨by linarith, by linarith [hw.w_zero_pos]⟩

/-- Off-diagonal entries of $\tau(\mathbf{W}_m^{(\beta)})$ are nonpositive ($p_{ij} \le 0$ for
$i \ne j$). -/
theorem tauMatrix_offDiag_nonpos {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) (m : ℕ)
    {i j : Fin m} (hij : i ≠ j) : Matrix.tauMatrix m w i j ≤ 0 := by
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  rw [Matrix.tauMatrix_apply]
  split_ifs with h1 h2
  · exact sub_nonpos.mpr (hw.mono_of_le (by omega) (by omega))
  · exact sub_nonpos.mpr (hw.mono_of_le (by omega) (by omega))
  · rw [sub_zero]; exact hw.w_nonpos _ (by omega)

private lemma sum_ge_sum_Ico_of_inj {α : Type*} (s : Finset α) (g : α → ℕ) (a b : ℕ)
    (ha : 1 ≤ a) (hinj : Set.InjOn g s) (himg : ∀ x ∈ s, g x ∈ Finset.Ico a b)
    (β : ℝ) (w : ℕ → ℝ) (hw : IsSpatialSchemeWeights β w) :
    ∑ r ∈ Finset.Ico a b, w r ≤ ∑ x ∈ s, w (g x) := by
  have hsub : s.image g ⊆ Finset.Ico a b := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩; exact himg x hx
  have hle : ∑ x ∈ s, (-w (g x)) ≤ ∑ r ∈ Finset.Ico a b, (-w r) := by
    rw [← Finset.sum_image (f := fun r ↦ -w r) (fun x hx y hy hxy ↦ hinj hx hy hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦
      neg_nonneg.mpr (hw.w_nonpos r (ha.trans (Finset.mem_Ico.mp hr).1))
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hle; linarith

/-- Strict $\ell^1$ row-dominance margin $|p_{kk}| - \sum_{j \ne k} |p_{kj}| - 2 \sum_j |h_{kj}|
\ge w_0 + 2 \sum_{r=1}^{m-1} w_r > 0$ for every row $k$ of $\tau(\mathbf{W}_m^{(\beta)})$. -/
theorem tauMatrix_row_dominance_margin {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w)
    (m : ℕ) (k : Fin m) :
    w 0 + 2 * ∑ r ∈ Finset.Ico 1 m, w r ≤
        |Matrix.tauMatrix m w k k| - ∑ j ∈ Finset.univ.erase k, |Matrix.tauMatrix m w k j| -
          2 * ∑ j : Fin m, |Matrix.tauHankel m w k j| ∧
      0 < w 0 + 2 * ∑ r ∈ Finset.Ico 1 m, w r := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos k).ne'
  refine ⟨?_, hw.partialSum_pos m hm⟩
  have hdiag : |Matrix.tauMatrix m w k k| = w 0 - Matrix.tauHankel m w k k := by
    rw [abs_of_pos (tauMatrix_diag_ge_w_zero hw m k).2, Matrix.tauMatrix_def,
      Matrix.sub_apply, Matrix.symmToeplitz_apply, sub_self, Int.natAbs_zero]
  have hoff : ∑ j ∈ Finset.univ.erase k, |Matrix.tauMatrix m w k j| =
      ∑ j ∈ Finset.univ.erase k, Matrix.tauHankel m w k j -
        ∑ j ∈ Finset.univ.erase k, w (Int.natAbs ((k.1 : ℤ) - j.1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_of_nonpos (tauMatrix_offDiag_nonpos hw m (Finset.ne_of_mem_erase hj).symm),
      Matrix.tauMatrix_def, Matrix.sub_apply, Matrix.symmToeplitz_apply]
    exact neg_sub _ _
  have hhank :
      ∑ j : Fin m, |Matrix.tauHankel m w k j| = -∑ j : Fin m, Matrix.tauHankel m w k j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonpos (tauHankel_nonpos hw m k j)
  have hsum_hank := Finset.add_sum_erase Finset.univ (fun j ↦ Matrix.tauHankel m w k j)
    (Finset.mem_univ k)
  rw [show |Matrix.tauMatrix m w k k| - ∑ j ∈ Finset.univ.erase k, |Matrix.tauMatrix m w k j| -
      2 * ∑ j : Fin m, |Matrix.tauHankel m w k j| =
      w 0 + ∑ j ∈ Finset.univ.erase k, w (Int.natAbs ((k.1 : ℤ) - j.1)) +
        ∑ j : Fin m, Matrix.tauHankel m w k j by rw [hdiag, hoff, hhank]; linarith]
  have herase_split : (Finset.univ.erase k : Finset (Fin m)) =
      Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_iff_lt_or_gt]
  have htoeplitz_split : ∑ j ∈ Finset.univ.erase k, w (Int.natAbs ((k.1 : ℤ) - j.1)) =
      ∑ j ∈ Finset.univ.filter (· < k), w (k.1 - j.1) +
        ∑ j ∈ Finset.univ.filter (k < ·), w (j.1 - k.1) := by
    rw [herase_split,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj <;>
      exact congrArg w (by omega)
  have hT1 := sum_ge_sum_Ico_of_inj (Finset.univ.filter (· < k)) (fun j : Fin m ↦ k.1 - j.1)
    1 (k.1 + 1) le_rfl (fun a ha b hb h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
      dsimp only at h; exact Fin.ext (by omega))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) β w hw
  have hT2 := sum_ge_sum_Ico_of_inj (Finset.univ.filter (k < ·)) (fun j : Fin m ↦ j.1 - k.1)
    1 (m - k.1) le_rfl (fun a ha b hb h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
      dsimp only at h; exact Fin.ext (by omega))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) β w hw
  let S₁ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ k.1 + j.1 + 3 ≤ m
  let S₂ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ m + 1 ≤ k.1 + j.1
  have hhank_eq : ∑ j : Fin m, Matrix.tauHankel m w k j =
      ∑ j ∈ S₁, w (k.1 + j.1 + 2) + ∑ j ∈ S₂, w (2 * m - (k.1 + j.1)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.tauHankel_apply]; split_ifs <;> first | omega | simp
  have hH1 := sum_ge_sum_Ico_of_inj S₁ (fun j : Fin m ↦ k.1 + j.1 + 2) (k.1 + 1) m (by omega)
    (fun a _ b _ h ↦ by dsimp only at h; exact Fin.ext (by omega)) (fun j hj ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) β w hw
  have hH2 := sum_ge_sum_Ico_of_inj S₂ (fun j : Fin m ↦ 2 * m - (k.1 + j.1)) (m - k.1) m
    (by omega) (fun a _ b _ h ↦ by dsimp only at h; exact Fin.ext (by omega)) (fun j hj ↦ by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) β w hw
  have hcat1 := Finset.sum_Ico_consecutive w (by omega : 1 ≤ k.1 + 1) (by omega : k.1 + 1 ≤ m)
  have hcat2 := Finset.sum_Ico_consecutive w (by omega : 1 ≤ m - k.1) (by omega : m - k.1 ≤ m)
  rw [htoeplitz_split, hhank_eq]; linarith

/-- Real spectrum enclosure $\sigma_{\mathbb{R}}(\tau(\mathbf{W}_m^{(\beta)})^{-1}
\mathbf{H}_m^{(\beta)}) \subseteq (-1/2, 1/2)$ proved via an $\ell^\infty$-normalized eigenvector.
-/
theorem spectrum_tauMatrix_inv_mul_tauHankel_subset {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ) :
    spectrum ℝ ((Matrix.tauMatrix m w)⁻¹ * Matrix.tauHankel m w) ⊆ Set.Ioo (-1 / 2) (1 / 2) := by
  intro μ hμ
  let P := Matrix.tauMatrix m w; let H := Matrix.tauHankel m w
  have hP : P.PosDef := posDef_tauMatrix hw m
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have : Nonempty (Fin m) := by
    by_contra hempty; have := not_nonempty_iff.mp hempty; exact hz_ne (Subsingleton.elim z 0)
  have heig : H *ᵥ z = μ • (P *ᵥ z) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz_ker
    calc H *ᵥ z = (P * P⁻¹) *ᵥ (H *ᵥ z) := by
          rw [Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
      _ = P *ᵥ ((P⁻¹ * H) *ᵥ z) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (P *ᵥ z) := by rw [← hz_ker, Matrix.mulVec_smul]
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin m ↦ |z i|) Finset.univ_nonempty
  have hzk_pos : 0 < |z k| := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
    exact (abs_pos.mpr hi₀).trans_le (hk_max i₀ (Finset.mem_univ i₀))
  have hrow : μ * P k k * z k =
      ∑ j : Fin m, H k j * z j - μ * ∑ j ∈ Finset.univ.erase k, P k j * z j := by
    have hk_eq := congrFun heig k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk_eq
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P k j * z j) (Finset.mem_univ k)] at hk_eq
    linarith
  have habs_H : |∑ j : Fin m, H k j * z j| ≤ (∑ j : Fin m, |H k j|) * |z k| := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk_max j (Finset.mem_univ j)) (abs_nonneg _)
  have habs_P : |∑ j ∈ Finset.univ.erase k, P k j * z j| ≤
      (∑ j ∈ Finset.univ.erase k, |P k j|) * |z k| := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk_max j (Finset.mem_univ j)) (abs_nonneg _)
  have hprod_le : |μ| * |P k k| * |z k| ≤
      (∑ j : Fin m, |H k j| + |μ| * ∑ j ∈ Finset.univ.erase k, |P k j|) * |z k| := by
    calc |μ| * |P k k| * |z k| = |μ * P k k * z k| := by rw [abs_mul, abs_mul]
      _ ≤ |∑ j : Fin m, H k j * z j| + |μ| * |∑ j ∈ Finset.univ.erase k, P k j * z j| := by
          rw [hrow]; simpa only [abs_mul] using
            abs_sub (∑ j : Fin m, H k j * z j) (μ * ∑ j ∈ Finset.univ.erase k, P k j * z j)
      _ ≤ (∑ j : Fin m, |H k j| + |μ| * ∑ j ∈ Finset.univ.erase k, |P k j|) * |z k| := by
          linarith [mul_le_mul_of_nonneg_left habs_P (abs_nonneg μ)]
  have hk_bd := le_of_mul_le_mul_right hprod_le hzk_pos
  obtain ⟨hmargin_le, hmargin_pos⟩ := tauMatrix_row_dominance_margin hw m k
  have hSH_nonneg : 0 ≤ ∑ j : Fin m, |H k j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have habs_lt : |μ| < 1 / 2 := by nlinarith [abs_nonneg μ]
  exact ⟨by linarith [(abs_lt.mp habs_lt).1], (abs_lt.mp habs_lt).2⟩

/-- Real spectrum enclosure $\sigma_{\mathbb{R}}(\tau(\mathbf{W}_m^{(\beta)})^{-1}
\mathbf{W}_m^{(\beta)}) \subseteq (1/2, 3/2)$ under `IsSpatialSchemeWeights β w`. -/
theorem spectrum_tauMatrix_inv_mul_spatialToeplitz_subset {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ) :
    spectrum ℝ ((Matrix.tauMatrix m w)⁻¹ * spatialToeplitz m w) ⊆ Set.Ioo (1 / 2) (3 / 2) := by
  intro μ hμ
  let P := Matrix.tauMatrix m w; let H := Matrix.tauHankel m w
  have hP : P.PosDef := posDef_tauMatrix hw m
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hsplit : P⁻¹ * spatialToeplitz m w = 1 + P⁻¹ * H := by
    rw [show spatialToeplitz m w = P + H by
      rw [spatialToeplitz_def, show P = Matrix.symmToeplitz m w - H from Matrix.tauMatrix_def m w,
        sub_add_cancel], Matrix.mul_add, Matrix.nonsing_inv_mul P hP_det]
  have hmem : μ - 1 ∈ spectrum ℝ (P⁻¹ * H) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
    convert hμ using 1; rw [hsplit, sub_smul, one_smul]; abel_nf
  have hIoo := spectrum_tauMatrix_inv_mul_tauHankel_subset hw m hmem
  exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩

/-- Complexified spectrum enclosure $\sigma_{\mathbb{C}}(\tau(\mathbf{W}_m^{(\beta)})^{-1}
\mathbf{W}_m^{(\beta)}) \subseteq \mathrm{ofReal} '' (1/2, 3/2)$ under
`IsSpatialSchemeWeights β w`. -/
theorem spectrum_complex_tauMatrix_inv_mul_spatialToeplitz_subset {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ) :
    spectrum ℂ (((Matrix.tauMatrix m w)⁻¹ * spatialToeplitz m w).map Complex.ofReal) ⊆
      Complex.ofReal '' Set.Ioo (1 / 2) (3 / 2) := by
  rw [(posDef_tauMatrix hw m).spectrum_inv_mul_complex_eq_ofReal_image (isSymm_spatialToeplitz m w)]
  exact Set.image_mono (spectrum_tauMatrix_inv_mul_spatialToeplitz_subset hw m)

end TauSpectralEnclosure

/-! ### 2. Spatial Loewner Inequalities and SPD Inverse Antitonicity -/

section SpatialLoewnerSandwich

/-- If $\mathbf{O} \prec \mathbf{B}_1 \preceq \mathbf{B}_2$ for real matrices, then
$\mathbf{O} \prec \mathbf{B}_2^{-1} \preceq \mathbf{B}_1^{-1}$. -/
theorem posDef_inv_loewner_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₁ B₂ : Matrix ι ι ℝ} (hB₁ : B₁.PosDef) (hle : B₁ ≤ B₂) :
    B₂⁻¹.PosDef ∧ B₂⁻¹ ≤ B₁⁻¹ := by
  have hB₂ : B₂.PosDef := by
    simpa only [add_sub_cancel] using hB₁.add_posSemidef (Matrix.le_iff.mp hle)
  exact ⟨hB₂.inv, hB₁.inv_le_inv hle⟩

private lemma loewner_smul_mono {ι : Type*} {A B : Matrix ι ι ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hAB : A ≤ B) : r • A ≤ r • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hAB).smul hr

private lemma mul_le_mul_transpose_same {ι κ : Type*} [Fintype ι] [Finite κ]
    {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (C : Matrix κ ι ℝ) :
    C * A * Cᵀ ≤ C * B * Cᵀ := by
  rw [Matrix.le_iff]
  have hsub : C * B * Cᵀ - C * A * Cᵀ = (Cᵀ)ᴴ * (B - A) * Cᵀ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]; exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same Cᵀ

private lemma cfcSqrt_transpose {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    (P : Matrix ι ι ℝ) : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq

private lemma cfcSqrt_mul_self {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : CFC.sqrt P * CFC.sqrt P = P :=
  CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg

private lemma cfcSqrt_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma inv_cfcSqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hP.isStrictlyPositive.isUnit_cfcSqrt P))

private lemma cfcSqrt_inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  rw [← Matrix.mul_inv_rev, cfcSqrt_mul_self hP]

private lemma cfcSqrt_mul_inv_mul_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : CFC.sqrt P * P⁻¹ * CFC.sqrt P = 1 := by
  rw [← cfcSqrt_inv_mul_self hP]
  calc CFC.sqrt P * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) * CFC.sqrt P
      = (CFC.sqrt P * (CFC.sqrt P)⁻¹) * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfcSqrt_mul_inv hP, inv_cfcSqrt_mul hP, Matrix.mul_one]

private lemma smul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsUnit P) {r : ℝ} (hr : r ≠ 0) : (r • P)⁻¹ = r⁻¹ • P⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hr,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), one_smul]

/-- Spatial Loewner enclosure $\mathbf{O} \prec \frac{\sqrt{3}}{3} \mathbf{B}_\tau \preceq
\mathbf{B} \preceq \sqrt{3} \mathbf{B}_\tau$ together with strict positive definiteness of both
differences. -/
theorem spatialMatrix_loewner_sandwich_tauSpatialMatrix {d : ℕ} [NeZero d]
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    ((Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m).PosDef ∧
      (Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m ≤
        spatialMatrix c a_lo a_hi β w m ∧
      spatialMatrix c a_lo a_hi β w m ≤
        Real.sqrt 3 • tauSpatialMatrix c a_lo a_hi β w m ∧
      (spatialMatrix c a_lo a_hi β w m -
        (Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m).PosDef ∧
      (Real.sqrt 3 • tauSpatialMatrix c a_lo a_hi β w m -
        spatialMatrix c a_lo a_hi β w m).PosDef := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have htau_pd := posDef_tauSpatialMatrix β w m hc ha hw
  have hlo_eq : (Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m =
      ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
        kroneckerInsert i ((1 / 2 : ℝ) • Matrix.tauMatrix (m i) (w i)) := by
    rw [tauSpatialMatrix_def, tauSpatialMatrixEta_def, smul_smul,
      show (Real.sqrt 3 / 3) * (Real.sqrt 3 / 2) = 1 / 2 by nlinarith, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [kroneckerInsert_smul, smul_comm]
  have hhi_eq : Real.sqrt 3 • tauSpatialMatrix c a_lo a_hi β w m =
      ∑ i : Fin d, spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
        kroneckerInsert i ((3 / 2 : ℝ) • Matrix.tauMatrix (m i) (w i)) := by
    rw [tauSpatialMatrix_def, tauSpatialMatrixEta_def, smul_smul,
      show Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 by nlinarith, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [kroneckerInsert_smul, smul_comm]
  have hdiff_pd : ∀ i : Fin d,
      (spatialToeplitz (m i) (w i) - (1 / 2 : ℝ) • Matrix.tauMatrix (m i) (w i)).PosDef ∧
        ((3 / 2 : ℝ) • Matrix.tauMatrix (m i) (w i) - spatialToeplitz (m i) (w i)).PosDef :=
    fun i ↦ (posDef_tauMatrix (hw i)
      (m i)).posDef_sub_smul_and_smul_sub_of_spectrum_inv_mul_subset_Ioo
      (isSymm_spatialToeplitz (m i) (w i))
      (spectrum_tauMatrix_inv_mul_spatialToeplitz_subset (hw i) (m i))
  have hsub_lo_pd : (spatialMatrix c a_lo a_hi β w m -
      (Real.sqrt 3 / 3) • tauSpatialMatrix c a_lo a_hi β w m).PosDef := by
    rw [spatialMatrix_def, hlo_eq, ← Finset.sum_sub_distrib]
    refine Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦ ?_
    rw [← smul_sub, ← kroneckerInsert_sub]
    exact (kroneckerInsert_posDef i (hdiff_pd i).1).smul (spatialScale_pos (hc i) (ha i) (m i))
  have hsub_hi_pd : (Real.sqrt 3 • tauSpatialMatrix c a_lo a_hi β w m -
      spatialMatrix c a_lo a_hi β w m).PosDef := by
    rw [spatialMatrix_def, hhi_eq, ← Finset.sum_sub_distrib]
    refine Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦ ?_
    rw [← smul_sub, ← kroneckerInsert_sub]
    exact (kroneckerInsert_posDef i (hdiff_pd i).2).smul (spatialScale_pos (hc i) (ha i) (m i))
  exact ⟨htau_pd.smul (by positivity), Matrix.le_iff.mpr hsub_lo_pd.posSemidef,
    Matrix.le_iff.mpr hsub_hi_pd.posSemidef, hsub_lo_pd, hsub_hi_pd⟩

/-- Symmetrized spatial inverse enclosure $\frac{\sqrt{3}}{3} \mathbf{I}_J \preceq
\mathbf{B}^{1/2} \mathbf{B}_\tau^{-1} \mathbf{B}^{1/2} \preceq \sqrt{3} \mathbf{I}_J$. -/
theorem sqrt_spatialMatrix_mul_tauSpatialMatrix_inv_sandwich {d : ℕ} [NeZero d]
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (Real.sqrt 3 / 3) • (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ≤
        CFC.sqrt (spatialMatrix c a_lo a_hi β w m) *
          (tauSpatialMatrix c a_lo a_hi β w m)⁻¹ *
          CFC.sqrt (spatialMatrix c a_lo a_hi β w m) ∧
      CFC.sqrt (spatialMatrix c a_lo a_hi β w m) *
          (tauSpatialMatrix c a_lo a_hi β w m)⁻¹ *
          CFC.sqrt (spatialMatrix c a_lo a_hi β w m) ≤
        Real.sqrt 3 • (1 : Matrix (GridIndex m) (GridIndex m) ℝ) := by
  let B := spatialMatrix c a_lo a_hi β w m
  let Btau := tauSpatialMatrix c a_lo a_hi β w m
  have hB : B.PosDef := posDef_spatialMatrix β w m hc ha hw
  have hBtau : Btau.PosDef := posDef_tauSpatialMatrix β w m hc ha hw
  obtain ⟨hlo_pd, hlo, hhi, _, _⟩ :=
    spatialMatrix_loewner_sandwich_tauSpatialMatrix hw hc ha m
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinv_lo : (Real.sqrt 3 / 3) • B⁻¹ ≤ Btau⁻¹ := by
    have h1 := loewner_smul_mono (r := Real.sqrt 3 / 3) (by positivity) (hlo_pd.inv_le_inv hlo)
    rwa [smul_inv_of_isUnit hBtau.isUnit (by positivity), smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul] at h1
  have hinv_hi : Btau⁻¹ ≤ Real.sqrt 3 • B⁻¹ := by
    have h1 := loewner_smul_mono (r := Real.sqrt 3) (by positivity) (hB.inv_le_inv hhi)
    rwa [smul_inv_of_isUnit hBtau.isUnit (by positivity), smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul] at h1
  let S := CFC.sqrt B
  have hconj_lo := mul_le_mul_transpose_same hinv_lo S
  have hconj_hi := mul_le_mul_transpose_same hinv_hi S
  rw [cfcSqrt_transpose B, Matrix.mul_smul, Matrix.smul_mul,
    cfcSqrt_mul_inv_mul_cfcSqrt hB] at hconj_lo hconj_hi
  exact ⟨hconj_lo, hconj_hi⟩

end SpatialLoewnerSandwich

end Papers.arxiv_2404_13974
