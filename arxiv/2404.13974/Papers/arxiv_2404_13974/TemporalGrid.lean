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

public import Papers.arxiv_2404_13974.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Spatial Toeplitz Positivity, Temporal L1 Accretivity, and Multidimensional Kronecker Algebra

This module proves the foundational discretization lemmas, weighted-sum ratio bounds, and
multidimensional Kronecker/sine-transform identities for Xuelei Lin, Jiamei Dong, and Sean Hon,
*A single-sided all-at-once preconditioning for linear system from a non-local evolutionary
equation with weakly singular kernels*, `arXiv:2404.13974v1`, under standard Lean axioms:

1. **Spatial discretization weights and $\mathbf{W}_m^{(\beta)} \succ \mathbf{O}$**: boundedness
   below, partial-sum positivity, strict row diagonal dominance, and positive definiteness of
   `spatialToeplitz m w` for all $m \ge 1$.
2. **Temporal L1 discretization**: strict negativity of off-diagonal weights $l_k^{(\alpha)} < 0$
   via strict concavity of $x \mapsto x^{1-\alpha}$, telescoping row-sum bounds, positive
   definiteness of $\mathbf{T} + \mathbf{T}^{\mathrm{T}}$, invertibility of $\mathbf{T}$, and
   positive definiteness of $\mathbf{T} \mathbf{T}^{\mathrm{T}}$.
3. **Weighted-sum ratio sandwich**: general finite-index and explicit three-term enclosures for
   $(\sum_i \zeta_i)^{-1} (\sum_i \xi_i)$.
4. **Multidimensional Kronecker and DST-I operators**: algebraic laws, explicit reindexing
   equivalence to $(\mathbf{I}_{m_i^-} \otimes \mathbf{W}) \otimes \mathbf{I}_{m_i^+}$, Loewner
   monotonicity of `kroneckerInsert`, mixed-product laws for `multiKronecker`, and symmetry,
   orthogonality, and involutivity of `multiSineTransform`.

## Main declarations

- `Papers.arxiv_2404_13974.IsSpatialSchemeWeights.bddBelow`,
  `Papers.arxiv_2404_13974.IsSpatialSchemeWeights.propertyOneInf_le`,
  `Papers.arxiv_2404_13974.IsSpatialSchemeWeights.mono_of_le`,
  `Papers.arxiv_2404_13974.IsSpatialSchemeWeights.partialSum_pos`,
  `Papers.arxiv_2404_13974.IsSpatialSchemeWeights.row_abs_sum_lt_w_zero`,
  `Papers.arxiv_2404_13974.isSymm_spatialToeplitz`,
  `Papers.arxiv_2404_13974.posDef_spatialToeplitz`.
- `Papers.arxiv_2404_13974.temporalToeplitz_isLowerTriangular`,
  `Papers.arxiv_2404_13974.l1Weight_zero_pos`,
  `Papers.arxiv_2404_13974.l1Weight_neg_of_pos`,
  `Papers.arxiv_2404_13974.sum_neg_l1Weight_lt_zero`,
  `Papers.arxiv_2404_13974.temporalToeplitz_posDef_add_transpose`,
  `Papers.arxiv_2404_13974.isUnit_temporalToeplitz`,
  `Papers.arxiv_2404_13974.posDef_temporalToeplitz_mul_transpose`.
- `Papers.arxiv_2404_13974.weighted_sum_ratio_sandwich`,
  `Papers.arxiv_2404_13974.weighted_sum_three_ratio_sandwich`.
- `Papers.arxiv_2404_13974.exists_equiv_kroneckerInsert`,
  `Papers.arxiv_2404_13974.kroneckerInsert_posDef`,
  `Papers.arxiv_2404_13974.kroneckerInsert_posSemidef`,
  `Papers.arxiv_2404_13974.kroneckerInsert_mono`,
  `Papers.arxiv_2404_13974.multiKronecker_mul_kroneckerInsert_mul`,
  `Papers.arxiv_2404_13974.isSymm_multiSineTransform`,
  `Papers.arxiv_2404_13974.multiSineTransform_mul_self`,
  `Papers.arxiv_2404_13974.isUnit_multiSineTransform`,
  `Papers.arxiv_2404_13974.multiSineTransform_inv`.

## Source correspondence

- `main.tex` (`arXiv:2404.13974v1`):
  - Section 2.2 (`\label{wkprop}`, lines 192–199) and Section 2.3 (`\label{wpo}`, lines 232–239):
    `IsSpatialSchemeWeights.partialSum_pos`, `IsSpatialSchemeWeights.row_abs_sum_lt_w_zero`,
    `posDef_spatialToeplitz`.
  - Section 3 (`\label{btaudiag}`, lines 275–276) and Section 4 (line 699):
    `isSymm_multiSineTransform`, `multiSineTransform_mul_self`, `isUnit_multiSineTransform`,
    `multiSineTransform_inv`.
  - Section 3.1 (`\label{timematspd}`, lines 511–513; `\label{wghtsumbdlem}`, lines 519–525):
    `temporalToeplitz_posDef_add_transpose`, `isUnit_temporalToeplitz`,
    `posDef_temporalToeplitz_mul_transpose`, `weighted_sum_ratio_sandwich`,
    `weighted_sum_three_ratio_sandwich`.

## Formalization notes

None.
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### 1. Spatial Discretization Weights and Positive Definiteness of $\mathbf{W}_m^{(\beta)}$ -/

section SpatialWeights

/-- Boundedness below of `Set.range (propertyOneTerm β w)`, deduced from
`0 < propertyOneInf β w`. -/
theorem IsSpatialSchemeWeights.bddBelow {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) :
    BddBelow (Set.range (propertyOneTerm β w)) := by
  by_contra hnb
  have h0 : propertyOneInf β w = 0 := by
    rw [propertyOneInf_def, Real.sInf_of_not_bddBelow hnb]
  exact hw.inf_pos.ne' h0

/-- Every term `propertyOneTerm β w m` is bounded below by `propertyOneInf β w`. -/
theorem IsSpatialSchemeWeights.propertyOneInf_le {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ+) :
    propertyOneInf β w ≤ propertyOneTerm β w m := by
  rw [propertyOneInf_def]
  exact csInf_le hw.bddBelow ⟨m, rfl⟩

/-- Monotonicity of off-center weights $w_j \le w_k$ for $1 \le j \le k$. -/
theorem IsSpatialSchemeWeights.mono_of_le {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : w j ≤ w k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (hw.mono_from_one (j + d) (by omega))

private lemma sum_erase_eq_sum_lt_add_sum_gt {m : ℕ} (i : Fin m) (g : Fin m → ℝ) :
    ∑ j ∈ Finset.univ.erase i, g j =
      ∑ j ∈ Finset.univ.filter (· < i), g j + ∑ j ∈ Finset.univ.filter (i < ·), g j := by
  have hsplit : (Finset.univ.erase i : Finset (Fin m)) =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_iff_lt_or_gt]
  rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]

private lemma sum_filter_lt_le_Ico {m : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, 1 ≤ k → 0 ≤ f k) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (· < i), f (i.1 - j.1) ≤ ∑ k ∈ Finset.Ico 1 m, f k := by
  have hinj : ∀ a ∈ Finset.univ.filter (· < i), ∀ b ∈ Finset.univ.filter (· < i),
      i.1 - a.1 = i.1 - b.1 → a = b := fun a ha b hb _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
    exact Fin.ext (by omega)
  have himg : (Finset.univ.filter (· < i)).image (fun j : Fin m ↦ i.1 - j.1) ⊆ Finset.Ico 1 m := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_image (f := f) (g := fun j : Fin m ↦ i.1 - j.1) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun k hk _ ↦ hf k (Finset.mem_Ico.mp hk).1

private lemma sum_filter_gt_le_Ico {m : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, 1 ≤ k → 0 ≤ f k) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (i < ·), f (j.1 - i.1) ≤ ∑ k ∈ Finset.Ico 1 m, f k := by
  have hinj : ∀ a ∈ Finset.univ.filter (i < ·), ∀ b ∈ Finset.univ.filter (i < ·),
      a.1 - i.1 = b.1 - i.1 → a = b := fun a ha b hb _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha hb
    exact Fin.ext (by omega)
  have himg : (Finset.univ.filter (i < ·)).image (fun j : Fin m ↦ j.1 - i.1) ⊆ Finset.Ico 1 m := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_image (f := f) (g := fun j : Fin m ↦ j.1 - i.1) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun k hk _ ↦ hf k (Finset.mem_Ico.mp hk).1

/-- Strict positivity of $w_0 + 2 \sum_{k=1}^{m-1} w_k$ for every $m \ge 1$. -/
theorem IsSpatialSchemeWeights.partialSum_pos {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ) (hm : 1 ≤ m) :
    0 < w 0 + 2 * ∑ k ∈ Finset.Ico 1 m, w k := by
  let mp : ℕ+ := ⟨m, hm⟩
  have hpow_pos : 0 < ((mp : ℝ) + 1) ^ β :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos m) β
  have hle := hw.propertyOneInf_le mp
  rw [propertyOneTerm_def] at hle
  exact pos_of_mul_pos_right (hw.inf_pos.trans_le hle) hpow_pos.le

/-- Strict row diagonal dominance bound for the symmetric Toeplitz stencil of size $m \ge 1$:
for every row $i \in \mathrm{Fin}\, m$, the off-diagonal absolute weight sum is strictly less than
$w_0$. -/
theorem IsSpatialSchemeWeights.row_abs_sum_lt_w_zero {β : ℝ} {w : ℕ → ℝ}
    (hw : IsSpatialSchemeWeights β w) (m : ℕ) (hm : 1 ≤ m) (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, |w (Int.natAbs ((i.1 : ℤ) - j.1))| < w 0 := by
  have hpart := hw.partialSum_pos m hm
  rw [sum_erase_eq_sum_lt_add_sum_gt]
  have hleft_eq : ∑ j ∈ Finset.univ.filter (· < i), |w (Int.natAbs ((i.1 : ℤ) - j.1))| =
      ∑ j ∈ Finset.univ.filter (· < i), (-w (i.1 - j.1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      rw [show Int.natAbs ((i.1 : ℤ) - j.1) = i.1 - j.1 by omega,
        abs_of_nonpos (hw.w_nonpos _ (by omega))]
  have hright_eq : ∑ j ∈ Finset.univ.filter (i < ·), |w (Int.natAbs ((i.1 : ℤ) - j.1))| =
      ∑ j ∈ Finset.univ.filter (i < ·), (-w (j.1 - i.1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      rw [show Int.natAbs ((i.1 : ℤ) - j.1) = j.1 - i.1 by omega,
        abs_of_nonpos (hw.w_nonpos _ (by omega))]
  have hleft := sum_filter_lt_le_Ico (f := fun k ↦ -w k)
    (fun k hk ↦ neg_nonneg.mpr (hw.w_nonpos k hk)) i
  have hright := sum_filter_gt_le_Ico (f := fun k ↦ -w k)
    (fun k hk ↦ neg_nonneg.mpr (hw.w_nonpos k hk)) i
  rw [hleft_eq, hright_eq]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hleft hright
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; linarith

/-- Symmetry of the spatial Toeplitz matrix $\mathbf{W}_m^{(\beta)}$. -/
theorem isSymm_spatialToeplitz (m : ℕ) (w : ℕ → ℝ) : (spatialToeplitz m w).IsSymm := by
  rw [spatialToeplitz_def]; exact Matrix.isSymm_symmToeplitz m w

/-- Positive definiteness of the spatial Toeplitz matrix $\mathbf{W}_m^{(\beta)}$ for any
$m \in \mathbb{N}$ and any stencil sequence $w$ satisfying `IsSpatialSchemeWeights β w`, proved by
strict row diagonal dominance. -/
theorem posDef_spatialToeplitz {β : ℝ} {w : ℕ → ℝ} (hw : IsSpatialSchemeWeights β w) (m : ℕ) :
    (spatialToeplitz m w).PosDef :=
  (isSymm_spatialToeplitz m w).posDef_of_diag_gt_sum_abs fun i ↦ by
    simpa only [spatialToeplitz_apply, sub_self, Int.natAbs_zero] using
      hw.row_abs_sum_lt_w_zero m (Nat.pos_of_ne_zero (Fin.pos i).ne') i

end SpatialWeights

/-! ### 2. Temporal L1 Discretization and Positive Symmetric Part -/

section TemporalDiscretization

@[simp, grind =]
theorem temporalStep_pos_iff {T : ℝ} {N : ℕ} (hN : 0 < N) :
    0 < temporalStep T N ↔ 0 < T := by
  rw [temporalStep_def]
  exact div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)

/-- Strict positivity of `l1Scale α T N` for $\alpha < 2$, $0 < T$, and $0 < N$. -/
theorem l1Scale_pos {α T : ℝ} {N : ℕ} (hα : α < 2) (hT : 0 < T) (hN : 0 < N) :
    0 < l1Scale α T N := by
  rw [l1Scale_def]
  exact inv_pos.mpr <| mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.rpow_pos_of_pos ((temporalStep_pos_iff hN).mpr hT) α)

/-- `temporalToeplitz α T N` is lower triangular (`IsLowerTriangular`): entries strictly above the
diagonal vanish. -/
theorem temporalToeplitz_isLowerTriangular (α T : ℝ) (N : ℕ) :
    (temporalToeplitz α T N).IsLowerTriangular := fun i j hij ↦ by
  rw [temporalToeplitz_apply]
  have hlt : i.1 < j.1 := Fin.lt_def.mp hij
  split_ifs with hle
  · omega
  · rfl

/-- Positivity of the diagonal L1 weight $l_0^{(\alpha)} > 0$ for $\alpha \in (0, 1)$, $T > 0$,
and $N > 0$. -/
theorem l1Weight_zero_pos {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N) :
    0 < l1Weight α T N 0 := by
  rw [l1Weight_zero]
  exact l1Scale_pos (by linarith [hα.2]) hT hN

/-- Strict negativity of off-diagonal temporal L1 weights $l_k^{(\alpha)} < 0$ for $k \ge 1$,
$\alpha \in (0, 1)$, $T > 0$, and $N > 0$, proved via strict concavity of $x \mapsto x^{1 - \alpha}$
on $[0, \infty)$. -/
theorem l1Weight_neg_of_pos {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {k : ℕ} (hk : 1 ≤ k) : l1Weight α T N k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, l1Weight_succ]
  have hsc : StrictConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (1 - α)) :=
    Real.strictConcaveOn_rpow (by linarith [hα.2]) (by linarith [hα.1])
  have hx : ((m : ℝ)) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg m
  have hy : ((m : ℝ) + 2) ∈ Set.Ici (0 : ℝ) := by change 0 ≤ (m : ℝ) + 2; positivity
  have hmid := hsc.2 hx hy (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (m : ℝ) + 1 / 2 * ((m : ℝ) + 2) = (m : ℝ) + 1 by ring] at hmid
  exact mul_neg_of_pos_of_neg (l1Scale_pos (by linarith [hα.2]) hT hN) (by linarith)

private lemma sum_neg_l1Weight_eq (α T : ℝ) (N : ℕ) (hα : α ≠ 1) (r : ℕ) :
    ∑ k ∈ Finset.Ico 1 (r + 1), (-l1Weight α T N k) =
      l1Scale α T N * (1 - (((r + 1 : ℝ) ^ (1 - α)) - ((r : ℝ) ^ (1 - α)))) := by
  induction r with
  | zero => simp [Real.zero_rpow (sub_ne_zero.mpr hα.symm)]
  | succ r ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, l1Weight_succ,
      show ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 by push_cast; ring,
      show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; ring]
    ring

/-- Telescoping partial-sum bound $\sum_{k=1}^r (-l_k^{(\alpha)}) < l_0^{(\alpha)}$ for
$\alpha \in (0, 1)$, $T > 0$, and $N > 0$. -/
theorem sum_neg_l1Weight_lt_zero {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) (r : ℕ) :
    ∑ k ∈ Finset.Ico 1 (r + 1), (-l1Weight α T N k) < l1Weight α T N 0 := by
  rw [sum_neg_l1Weight_eq α T N hα.2.ne r, l1Weight_zero]
  have hscale : 0 < l1Scale α T N := l1Scale_pos (by linarith [hα.2]) hT hN
  have hinc : (r : ℝ) ^ (1 - α) < (r + 1 : ℝ) ^ (1 - α) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg r) (by linarith) (by linarith [hα.2])
  nlinarith

/-- For $\alpha \in (0, 1)$, $0 < T$, and $0 < N$, the diagonal weight $l_0^{(\alpha)}$ is positive
and the symmetric part $\mathbf{T} + \mathbf{T}^{\mathrm{T}}$ is positive definite. -/
theorem temporalToeplitz_posDef_add_transpose {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hN : 0 < N) :
    0 < l1Weight α T N 0 ∧
      (temporalToeplitz α T N + (temporalToeplitz α T N)ᵀ).PosDef := by
  refine ⟨l1Weight_zero_pos hα hT hN, ?_⟩
  let M := temporalToeplitz α T N + (temporalToeplitz α T N)ᵀ
  have hsymm : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [M, add_comm]
  refine hsymm.posDef_of_diag_gt_sum_abs fun i ↦ ?_
  have hdiag : M i i = 2 * l1Weight α T N 0 := by simp [M, two_mul]
  rw [hdiag, sum_erase_eq_sum_lt_add_sum_gt]
  have hleft_eq : ∑ j ∈ Finset.univ.filter (· < i), |M i j| =
      ∑ j ∈ Finset.univ.filter (· < i), (-l1Weight α T N (i.1 - j.1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      rw [show M i j = l1Weight α T N (i.1 - j.1) by simp [M, hj.le, not_le.mpr hj],
        abs_of_neg (l1Weight_neg_of_pos hα hT hN (by omega))]
  have hright_eq : ∑ j ∈ Finset.univ.filter (i < ·), |M i j| =
      ∑ j ∈ Finset.univ.filter (i < ·), (-l1Weight α T N (j.1 - i.1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      rw [show M i j = l1Weight α T N (j.1 - i.1) by simp [M, hj.le, not_le.mpr hj],
        abs_of_neg (l1Weight_neg_of_pos hα hT hN (by omega))]
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ -l1Weight α T N k :=
    fun k hk ↦ neg_nonneg.mpr (l1Weight_neg_of_pos hα hT hN hk).le
  have hIco_lt : ∑ k ∈ Finset.Ico 1 N, (-l1Weight α T N k) < l1Weight α T N 0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ N))
      fun k hk _ ↦ hnonneg k (Finset.mem_Ico.mp hk).1).trans_lt
      (sum_neg_l1Weight_lt_zero hα hT hN N)
  have hleft := sum_filter_lt_le_Ico hnonneg i
  have hright := sum_filter_gt_le_Ico hnonneg i
  rw [hleft_eq, hright_eq]; linarith

/-- Nonsingularity of `temporalToeplitz α T N` for $\alpha \in (0, 1)$, $0 < T$, and $0 < N$. -/
theorem isUnit_temporalToeplitz {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T)
    (hN : 0 < N) : IsUnit (temporalToeplitz α T N) :=
  Matrix.posDef_add_transpose_isUnit (temporalToeplitz_posDef_add_transpose hα hT hN).2

/-- Positive definiteness of $\mathbf{T} \mathbf{T}^{\mathrm{T}}$ for $\alpha \in (0, 1)$, $0 < T$,
and $0 < N$. -/
theorem posDef_temporalToeplitz_mul_transpose {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hN : 0 < N) :
    (temporalToeplitz α T N * (temporalToeplitz α T N)ᵀ).PosDef :=
  Matrix.posDef_mul_transpose_self (isUnit_temporalToeplitz hα hT hN)

end TemporalDiscretization

/-! ### 3. Weighted-Sum Ratio Sandwich -/

section WeightedSumSandwich

/-- For positive real families $\xi, \zeta : \iota \to \mathbb{R}$ over a nonempty finite index
type $\iota$, the ratio $(\sum_i \zeta_i)^{-1} (\sum_i \xi_i)$ lies between the minimum and maximum
of $\xi_i / \zeta_i$. -/
theorem weighted_sum_ratio_sandwich {ι : Type*} [Fintype ι] [Nonempty ι] {ξ ζ : ι → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hζ : ∀ i, 0 < ζ i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ξ i / ζ i) ≤
        (∑ i, ζ i)⁻¹ * (∑ i, ξ i) ∧
      (∑ i, ζ i)⁻¹ * (∑ i, ξ i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ξ i / ζ i) := by
  let lo := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ξ i / ζ i)
  let hi := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ξ i / ζ i)
  have hlo_pos : 0 < lo := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    div_pos (hξ i) (hζ i)
  have hlo_sum : lo * ∑ i, ζ i ≤ ∑ i, ξ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi_mem ↦
      (le_div_iff₀ (hζ i)).mp (Finset.inf'_le (fun j ↦ ξ j / ζ j) hi_mem)
  have hhi_sum : ∑ i, ξ i ≤ hi * ∑ i, ζ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi_mem ↦
      (div_le_iff₀ (hζ i)).mp (Finset.le_sup' (fun j ↦ ξ j / ζ j) hi_mem)
  have hsum_pos : 0 < ∑ i, ζ i := Finset.sum_pos (fun i _ ↦ hζ i) Finset.univ_nonempty
  have hsum_xi : 0 < ∑ i, ξ i := (mul_pos hlo_pos hsum_pos).trans_le hlo_sum
  have hhi_pos : 0 < hi := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (div_pos (hξ i₀) (hζ i₀)).trans_le
      (Finset.le_sup' (fun j ↦ ξ j / ζ j) (Finset.mem_univ i₀))
  rw [inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hsum_pos).mpr hlo_sum,
    (div_le_iff₀ (pos_of_mul_pos_right (hsum_xi.trans_le hhi_sum) hhi_pos.le)).mpr hhi_sum⟩

/-- Explicit three-term specialization of `weighted_sum_ratio_sandwich` for positive reals
$\xi_1, \xi_2, \xi_3$ and $\zeta_1, \zeta_2, \zeta_3$. -/
theorem weighted_sum_three_ratio_sandwich {ξ₁ ξ₂ ξ₃ ζ₁ ζ₂ ζ₃ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hξ₃ : 0 < ξ₃)
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hζ₃ : 0 < ζ₃) :
    min (min (ξ₁ / ζ₁) (ξ₂ / ζ₂)) (ξ₃ / ζ₃) ≤
        (ζ₁ + ζ₂ + ζ₃)⁻¹ * (ξ₁ + ξ₂ + ξ₃) ∧
      (ζ₁ + ζ₂ + ζ₃)⁻¹ * (ξ₁ + ξ₂ + ξ₃) ≤
        max (max (ξ₁ / ζ₁) (ξ₂ / ζ₂)) (ξ₃ / ζ₃) := by
  let fξ : Fin 3 → ℝ := ![ξ₁, ξ₂, ξ₃]
  let fζ : Fin 3 → ℝ := ![ζ₁, ζ₂, ζ₃]
  have hfξ : ∀ i, 0 < fξ i := fun i ↦ by fin_cases i <;> simp [fξ, hξ₁, hξ₂, hξ₃]
  have hfζ : ∀ i, 0 < fζ i := fun i ↦ by fin_cases i <;> simp [fζ, hζ₁, hζ₂, hζ₃]
  obtain ⟨hlo, hhi⟩ := weighted_sum_ratio_sandwich hfξ hfζ
  rw [show ∑ i : Fin 3, fξ i = ξ₁ + ξ₂ + ξ₃ by simp [fξ, Fin.sum_univ_three, add_assoc],
    show ∑ i : Fin 3, fζ i = ζ₁ + ζ₂ + ζ₃ by simp [fζ, Fin.sum_univ_three, add_assoc]] at hlo hhi
  refine ⟨(Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_).trans hlo,
    hhi.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)⟩
  · fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  · fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _

end WeightedSumSandwich

/-! ### 4. Multidimensional Spatial Grid, Kronecker Insertion, and Sine Transform -/

section GridAndKronecker

@[simp, grind =]
theorem spatialStep_pos_iff {a_lo a_hi : ℝ} (m : ℕ) :
    0 < spatialStep a_lo a_hi m ↔ a_lo < a_hi := by
  rw [spatialStep_def, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- Strict positivity of `spatialScale c a_lo a_hi β m` when $0 < c$ and $a_{\mathrm{lo}} <
a_{\mathrm{hi}}$. -/
theorem spatialScale_pos {c a_lo a_hi β : ℝ} (hc : 0 < c) (ha : a_lo < a_hi) (m : ℕ) :
    0 < spatialScale c a_lo a_hi β m := by
  rw [spatialScale_def]
  exact div_pos hc (Real.rpow_pos_of_pos ((spatialStep_pos_iff m).mpr ha) β)

@[simp, grind =]
theorem kroneckerInsert_zero {d : ℕ} {m : Fin d → ℕ} (i : Fin d) :
    kroneckerInsert i (0 : Matrix (Fin (m i)) (Fin (m i)) ℝ) = 0 := by ext; simp

@[simp, grind =]
theorem kroneckerInsert_transpose {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    (kroneckerInsert i W)ᵀ = kroneckerInsert i Wᵀ := by
  ext x y
  simp [show (∀ j : Fin d, j ≠ i → y j = x j) ↔ (∀ j : Fin d, j ≠ i → x j = y j) from
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm]

/-- `kroneckerInsert i W` is symmetric whenever `W` is symmetric. -/
theorem kroneckerInsert_isSymm {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    {W : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hW : W.IsSymm) :
    (kroneckerInsert i W).IsSymm := by
  rw [Matrix.IsSymm, kroneckerInsert_transpose, hW.eq]

@[simp, grind =]
theorem kroneckerInsert_add {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (A B : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i (A + B) = kroneckerInsert i A + kroneckerInsert i B := by
  ext; simp only [kroneckerInsert_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp, grind =]
theorem kroneckerInsert_sub {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (A B : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i (A - B) = kroneckerInsert i A - kroneckerInsert i B := by
  ext; simp only [kroneckerInsert_apply, Matrix.sub_apply]; split_ifs <;> simp

@[simp, grind =]
theorem kroneckerInsert_smul {d : ℕ} {m : Fin d → ℕ} (i : Fin d) (c : ℝ)
    (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i (c • W) = c • kroneckerInsert i W := by
  ext; simp only [kroneckerInsert_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp, grind =]
theorem kroneckerInsert_diagonal {d : ℕ} {m : Fin d → ℕ} (i : Fin d) (v : Fin (m i) → ℝ) :
    kroneckerInsert i (Matrix.diagonal v) = Matrix.diagonal fun x ↦ v (x i) := by
  ext x y; by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h1 : ∀ j : Fin d, j ≠ i → x j = y j
    · simp [hxy, show x i ≠ y i from fun h2 ↦ hxy <| funext fun j ↦
        if hji : j = i then hji ▸ h2 else h1 j hji]
    · simp [h1, hxy]

@[simp, grind =]
theorem kroneckerInsert_one {d : ℕ} {m : Fin d → ℕ} (i : Fin d) :
    kroneckerInsert i (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ) = 1 := by
  simpa only [Matrix.diagonal_one] using kroneckerInsert_diagonal i (fun _ ↦ (1 : ℝ))

private lemma kroneckerInsert_eq_multiKronecker_update {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (W : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i W =
      multiKronecker (Function.update (fun j ↦ (1 : Matrix (Fin (m j)) (Fin (m j)) ℝ)) i W) := by
  ext x y; rw [kroneckerInsert_apply, multiKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  · push Not at hxy; obtain ⟨j, hji, hnej⟩ := hxy
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [Function.update_of_ne hji, Matrix.one_apply_ne hnej])).symm

@[simp, grind =]
theorem multiKronecker_transpose {d : ℕ} {m : Fin d → ℕ}
    (M : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    (multiKronecker M)ᵀ = multiKronecker fun i ↦ (M i)ᵀ := by ext; simp

/-- `multiKronecker M` is symmetric whenever every directional factor `M i` is symmetric. -/
theorem multiKronecker_isSymm {d : ℕ} {m : Fin d → ℕ}
    {M : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ} (hM : ∀ i, (M i).IsSymm) :
    (multiKronecker M).IsSymm := by
  rw [Matrix.IsSymm, multiKronecker_transpose]; congr 1; ext i x y; exact (hM i).apply x y

@[simp, grind =]
theorem multiKronecker_one {d : ℕ} {m : Fin d → ℕ} :
    multiKronecker (fun i : Fin d ↦ (1 : Matrix (Fin (m i)) (Fin (m i)) ℝ)) = 1 := by
  ext x y; rw [multiKronecker_apply, Matrix.one_apply]
  split_ifs with hxy
  · subst hxy; simp
  · have ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Mixed-product property for `multiKronecker`:
`multiKronecker A * multiKronecker B = multiKronecker (fun i ↦ A i * B i)`. -/
@[simp, grind =]
theorem multiKronecker_mul {d : ℕ} {m : Fin d → ℕ}
    (A B : ∀ i : Fin d, Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    multiKronecker A * multiKronecker B = multiKronecker fun i ↦ A i * B i := by
  ext x y; simp only [Matrix.mul_apply, multiKronecker_apply, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm

@[simp, grind =]
theorem kroneckerInsert_mul_same {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (A B : Matrix (Fin (m i)) (Fin (m i)) ℝ) :
    kroneckerInsert i A * kroneckerInsert i B = kroneckerInsert i (A * B) := by
  rw [kroneckerInsert_eq_multiKronecker_update i A, kroneckerInsert_eq_multiKronecker_update i B,
    kroneckerInsert_eq_multiKronecker_update i (A * B), multiKronecker_mul]
  congr 1; ext j p q; by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

/-- Conjugating `kroneckerInsert i A` on the left by `multiKronecker S` and on the right by
`multiKronecker T` collapses to `kroneckerInsert i (S i * A * T i)` whenever `S j * T j = 1` for
all `j ≠ i`. -/
theorem multiKronecker_mul_kroneckerInsert_mul {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    (S T : ∀ j : Fin d, Matrix (Fin (m j)) (Fin (m j)) ℝ)
    (A : Matrix (Fin (m i)) (Fin (m i)) ℝ) (hST : ∀ j : Fin d, j ≠ i → S j * T j = 1) :
    multiKronecker S * kroneckerInsert i A * multiKronecker T =
      kroneckerInsert i (S i * A * T i) := by
  rw [kroneckerInsert_eq_multiKronecker_update i A,
    kroneckerInsert_eq_multiKronecker_update i (S i * A * T i),
    multiKronecker_mul, multiKronecker_mul]
  congr 1; ext j p q; by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji, Function.update_of_ne hji, Matrix.mul_one, hST j hji]

/-- Symmetry of the multidimensional Type-I discrete sine transform $\mathbf{S}$. -/
theorem isSymm_multiSineTransform {d : ℕ} (m : Fin d → ℕ) : (multiSineTransform m).IsSymm := by
  rw [multiSineTransform_def]
  exact multiKronecker_isSymm fun i ↦ Matrix.isSymm_sineTransform (m i)

/-- Orthogonal involutivity $\mathbf{S}^2 = \mathbf{I}_J$ of `multiSineTransform m`. -/
@[simp, grind =]
theorem multiSineTransform_mul_self {d : ℕ} (m : Fin d → ℕ) :
    multiSineTransform m * multiSineTransform m = 1 := by
  rw [multiSineTransform_def, multiKronecker_mul]
  simpa only [Matrix.sineTransform_mul_self] using multiKronecker_one (m := m)

/-- Invertibility of `multiSineTransform m`. -/
theorem isUnit_multiSineTransform {d : ℕ} (m : Fin d → ℕ) : IsUnit (multiSineTransform m) :=
  ⟨⟨multiSineTransform m, multiSineTransform m,
    multiSineTransform_mul_self m, multiSineTransform_mul_self m⟩, rfl⟩

/-- Self-inverse identity $\mathbf{S}^{-1} = \mathbf{S}$ for `multiSineTransform m`. -/
@[simp, grind =]
theorem multiSineTransform_inv {d : ℕ} (m : Fin d → ℕ) :
    (multiSineTransform m)⁻¹ = multiSineTransform m :=
  Matrix.inv_eq_right_inv (multiSineTransform_mul_self m)

private def gridSplitThreeEquiv {d : ℕ} (m : Fin d → ℕ) (i : Fin d) :
    GridIndex m ≃ (((j : {j : Fin d // j < i}) → Fin (m j)) × Fin (m i)) ×
      ((j : {j : Fin d // i < j}) → Fin (m j)) where
  toFun x := (((fun j ↦ x j.1), x i), (fun j ↦ x j.1))
  invFun p j :=
    if hlt : j < i then p.1.1 ⟨j, hlt⟩
    else if hgt : i < j then p.2 ⟨j, hgt⟩
    else (lt_trichotomy j i |>.resolve_left hlt |>.resolve_right hgt) ▸ p.1.2
  left_inv x := funext fun j ↦ by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · simp [not_lt.mpr hgt.le, hgt]
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext
    (Prod.ext (funext fun ⟨_, hj⟩ ↦ by simp [hj]) (by simp))
    (funext fun ⟨_, hj⟩ ↦ by simp [not_lt.mpr hj.le, hj])

/-- Existence of an explicit index equivalence identifying `kroneckerInsert i W` with the genuine
iterated Kronecker product $(\mathbf{I}_{m_i^-} \otimes \mathbf{W}) \otimes \mathbf{I}_{m_i^+}$. -/
theorem exists_equiv_kroneckerInsert {d : ℕ} (m : Fin d → ℕ) (i : Fin d) :
    ∃ e : GridIndex m ≃ (Fin (mPrefix m i) × Fin (m i)) × Fin (mSuffix m i),
      ∀ W : Matrix (Fin (m i)) (Fin (m i)) ℝ,
        Matrix.reindex e e (kroneckerInsert i W) =
          ((1 : Matrix (Fin (mPrefix m i)) (Fin (mPrefix m i)) ℝ) ⊗ₖ W) ⊗ₖ
            (1 : Matrix (Fin (mSuffix m i)) (Fin (mSuffix m i)) ℝ) := by
  have hcard_pre : Fintype.card ((j : {j : Fin d // j < i}) → Fin (m j)) = mPrefix m i := by
    rw [Fintype.card_pi, mPrefix_def, ← Finset.prod_coe_sort (Finset.univ.filter (· < i))]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _
      fun _ ↦ Fintype.card_fin _
  have hcard_suf : Fintype.card ((j : {j : Fin d // i < j}) → Fin (m j)) = mSuffix m i := by
    rw [Fintype.card_pi, mSuffix_def, ← Finset.prod_coe_sort (Finset.univ.filter (i < ·))]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _
      fun _ ↦ Fintype.card_fin _
  let ePre := Fintype.equivFinOfCardEq hcard_pre
  let eSuf := Fintype.equivFinOfCardEq hcard_suf
  let e := (gridSplitThreeEquiv m i).trans ((ePre.prodCongr (Equiv.refl _)).prodCongr eSuf)
  refine ⟨e, fun W ↦ Matrix.ext fun ⟨⟨ap, ai⟩, as⟩ ⟨⟨bp, bi⟩, bs⟩ ↦ ?_⟩
  let x := e.symm ((ap, ai), as); let y := e.symm ((bp, bi), bs)
  have hx := e.apply_symm_apply ((ap, ai), as); have hy := e.apply_symm_apply ((bp, bi), bs)
  have hcond_iff : (∀ j : Fin d, j ≠ i → x j = y j) ↔ (ap = bp ∧ as = bs) := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ j hji ↦ ?_⟩
    · have hap : ePre (gridSplitThreeEquiv m i x).1.1 = ap :=
        (Prod.ext_iff.mp (Prod.ext_iff.mp hx).1).1
      have hbp : ePre (gridSplitThreeEquiv m i y).1.1 = bp :=
        (Prod.ext_iff.mp (Prod.ext_iff.mp hy).1).1
      have has : eSuf (gridSplitThreeEquiv m i x).2 = as := (Prod.ext_iff.mp hx).2
      have hbs : eSuf (gridSplitThreeEquiv m i y).2 = bs := (Prod.ext_iff.mp hy).2
      exact ⟨hap ▸ hbp ▸ congrArg ePre (funext fun ⟨j, hj⟩ ↦ h j hj.ne),
        has ▸ hbs ▸ congrArg eSuf (funext fun ⟨j, hj⟩ ↦ h j hj.ne')⟩
    · subst h1; subst h2
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [x, y, e, gridSplitThreeEquiv, hlt]
      · exact (hji rfl).elim
      · simp [x, y, e, gridSplitThreeEquiv, not_lt.mpr hgt.le, hgt]
  change kroneckerInsert i W x y =
    (((1 : Matrix (Fin (mPrefix m i)) (Fin (mPrefix m i)) ℝ) ap bp * W ai bi) *
      (1 : Matrix (Fin (mSuffix m i)) (Fin (mSuffix m i)) ℝ) as bs)
  rw [kroneckerInsert_apply, show x i = ai from (Prod.ext_iff.mp (Prod.ext_iff.mp hx).1).2,
    show y i = bi from (Prod.ext_iff.mp (Prod.ext_iff.mp hy).1).2]
  split_ifs with hxy
  · obtain ⟨rfl, rfl⟩ := hcond_iff.mp hxy; simp
  · have hps : ¬ (ap = bp ∧ as = bs) := mt hcond_iff.mpr hxy
    by_cases hap : ap = bp
    · subst hap; simp [show as ≠ bs from fun h ↦ hps ⟨rfl, h⟩]
    · simp [hap]

/-- `kroneckerInsert i W` is positive definite whenever `W` is positive definite. -/
theorem kroneckerInsert_posDef {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    {W : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hW : W.PosDef) :
    (kroneckerInsert i W).PosDef := by
  obtain ⟨e, he⟩ := exists_equiv_kroneckerInsert m i
  have hkron : (((1 : Matrix (Fin (mPrefix m i)) (Fin (mPrefix m i)) ℝ) ⊗ₖ W) ⊗ₖ
      (1 : Matrix (Fin (mSuffix m i)) (Fin (mSuffix m i)) ℝ)).PosDef :=
    (Matrix.PosDef.one.kronecker hW).kronecker Matrix.PosDef.one
  rw [← he W] at hkron
  simpa [show (Matrix.reindex e e (kroneckerInsert i W)).submatrix e e = kroneckerInsert i W by
    ext; simp] using hkron.submatrix e.injective

/-- `kroneckerInsert i W` is positive semidefinite whenever `W` is positive semidefinite. -/
theorem kroneckerInsert_posSemidef {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    {W : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hW : W.PosSemidef) :
    (kroneckerInsert i W).PosSemidef := by
  obtain ⟨e, he⟩ := exists_equiv_kroneckerInsert m i
  have hkron : (((1 : Matrix (Fin (mPrefix m i)) (Fin (mPrefix m i)) ℝ) ⊗ₖ W) ⊗ₖ
      (1 : Matrix (Fin (mSuffix m i)) (Fin (mSuffix m i)) ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one.kronecker hW).kronecker Matrix.PosSemidef.one
  rw [← he W] at hkron
  simpa [show (Matrix.reindex e e (kroneckerInsert i W)).submatrix e e = kroneckerInsert i W by
    ext; simp] using hkron.submatrix e

/-- Loewner order monotonicity of `kroneckerInsert`: `A ≤ B` implies
`kroneckerInsert i A ≤ kroneckerInsert i B`. -/
theorem kroneckerInsert_mono {d : ℕ} {m : Fin d → ℕ} (i : Fin d)
    {A B : Matrix (Fin (m i)) (Fin (m i)) ℝ} (hAB : A ≤ B) :
    kroneckerInsert i A ≤ kroneckerInsert i B := by
  rw [Matrix.le_iff, ← kroneckerInsert_sub]
  exact kroneckerInsert_posSemidef i (Matrix.le_iff.mp hAB)

end GridAndKronecker

end Papers.arxiv_2404_13974
