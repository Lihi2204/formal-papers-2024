module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04146.PathEquiv
public import Papers.arxiv_2409_04146.ViableSystem

import Papers.arxiv_2409_04146.IrreducibleMax

/-!
# Analysis for Paths of Length `≤ 6` and Examples

Formalizes Section 4 ("Analysis for Paths of Length `≤ 6` and Outlook") and the `n = 6`
non-refinement remark (Section 3, Remark following Proposition `\ref{prop:refine}`) from
Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`):

1. **Length `n = 2, 3`**: `cor_2path`, `cor_3path`.
2. **Length `n = 4`** (`\label{cor:4path}` & `(3, 2, 1)` example):
   `norm_pathMu_lt_norm_pathNu_4path_iff`, `cor_4path_case_a`, `cor_4path_case_b`, `cor_4path`,
   `example_4path_321`.
3. **Length `n = 5`**: `cor_5path_case_a`, `cor_5path_case_b`,
   `cor_5path_case_c`, `cor_5path`.
4. **Length `n = 6`** (Remark L578--586 & Example `\ref{ex:6}` (a)--(e)):
   `remark_refine_nonrefinement_n6`, `example_6path_a`, `example_6path_b`, `example_6path_c`,
   `example_6path_d`, `example_6path_e`.

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Remark L578--586 and Section `\label{sect:analysis}` (L817--961).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

/-! ### 1. Viability Norm-One Criterion, Two-Block Dual Certificate, and Helpers -/

section Helpers

private lemma l2_opNorm_pathTMatrix_eq_one_of_viable_local {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : IsViable (n := n) d z) :
    ‖pathTMatrix n d z‖ = 1 := by
  have hz' := (isViable_iff d z).mp hz
  have hblk : ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
      ‖blockTMatrix d z a b hab hbn‖ = 1 := fun a b hab hbn hr ↦ by
    have hr' := (isNonzeroRun_iff z a b).mp hr
    have hsys := hz'.2.2 a b hab hbn hr; rw [blockTMatrix_def] at hsys ⊢
    refine l2_opNorm_pathTMatrix_eq_one_of_pos_singular_pair (n := b - a + 2) (by omega)
      (fun i ↦ by rw [blockWeights_apply]; exact hd _)
      (fun i ↦ by
        rw [blockSubvec_apply]
        have hne := hr'.2.2.1 ⟨a + i.1, by omega⟩ (by dsimp; omega) (by have := i.2; dsimp; omega)
        exact lt_of_le_of_ne (hz'.1 _) (Ne.symm hne))
      (pathUnitX_pos (by omega) (fun i ↦ by rw [blockWeights_apply]; exact hd _))
      (pathUnitY_pos (by omega) (fun i ↦ by rw [blockWeights_apply]; exact hd _)) hsys.1 hsys.2
  refine le_antisymm (l2_opNorm_pathTMatrix_le_of_forall_blocks d z zero_le_one fun a b hab hbn hr ↦
    (hblk a b hab hbn hr).le) ?_
  obtain ⟨a, b, hr, _, _⟩ :=
    exists_isNonzeroRun_of_ne_zero (((hasNoIsolatedZero_iff z).mp hz'.2.1).1 (by omega))
  have hr' := (isNonzeroRun_iff z a b).mp hr
  exact (hblk a b hr'.1 hr'.2.1 hr).symm.trans_le (l2_opNorm_blockTMatrix_le d z hr'.1 hr'.2.1 hr)

private lemma ncDistanceReal_eq_of_isViable_of_bound {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : IsViable (n := n) d z) {val : ℝ}
    (hsum : ∑ i, z i = val)
    (hub : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ ≤ 1 → ∑ i, w i ≤ val) :
    ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = val := by
  have hG := lemma_equiv_norm_T_le hn hd
  refine le_antisymm (by obtain ⟨w, hw0, hwT, hweq⟩ := hG.1; exact hweq.trans_le (hub w hw0 hwT)) ?_
  rw [← hsum]; exact hG.2 ⟨z, ((isViable_iff d z).mp hz).1,
    (l2_opNorm_pathTMatrix_eq_one_of_viable_local hn hd hz).le, rfl⟩

private lemma ncDistanceReal_eq_of_isViable_canonical {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (hz : IsViable (n := n) d (canonicalPathZ (n := n) d)) :
    ∑ i, canonicalPathZ (n := n) d i =
        ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ ∧
      ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  have hsum := sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec hn (fun i ↦ (hd i).ne')
    (canonicalPathZ (n := n) d) (canonicalPathZ_solves_system hn hd).1
  exact ⟨hsum, ncDistanceReal_eq_of_isViable_of_bound hn hd hz hsum
    (fun _ _ hwT ↦ sum_le_norm_pathMu_mul_norm_pathNu_div_of_l2_opNorm_le_one hn hd hwT)⟩

private lemma dotProduct_mulVec_le_of_l2_opNorm_le_one {R C : ℕ}
    {T : Matrix (Fin R) (Fin C) ℝ} (hT : ‖T‖ ≤ 1) (u : Fin R → ℝ) (v : Fin C → ℝ) :
    u ⬝ᵥ (T *ᵥ v) ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let x : EuclideanSpace ℝ (Fin R) := WithLp.toLp 2 u
  let y : EuclideanSpace ℝ (Fin C) := WithLp.toLp 2 v
  have hinner : ⟪x, T.toEuclideanLin y⟫_ℝ = u ⬝ᵥ (T *ᵥ v) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hop : ‖T.toEuclideanLin y‖ ≤ ‖T‖ * ‖y‖ := by
    rw [Matrix.l2_opNorm_def]; exact (LinearMap.toContinuousLinearMap T.toEuclideanLin).le_opNorm y
  calc u ⬝ᵥ (T *ᵥ v) = ⟪x, T.toEuclideanLin y⟫_ℝ := hinner.symm
    _ ≤ ‖x‖ * ‖T.toEuclideanLin y‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ ≤ ‖x‖ * (1 * ‖y‖) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [one_mul]

private lemma norm_toLp_sq_eq_dotProduct {m : ℕ} (u : Fin m → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma dotProduct_mulVec_le_one_of_unit {R C : ℕ} {T : Matrix (Fin R) (Fin C) ℝ}
    (hT : ‖T‖ ≤ 1) {u : Fin R → ℝ} {v : Fin C → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    u ⬝ᵥ (T *ᵥ v) ≤ 1 := by
  have h1 : ‖WithLp.toLp 2 u‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_sq_eq_dotProduct, hu, one_pow])
  have h2 : ‖WithLp.toLp 2 v‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_sq_eq_dotProduct, hv, one_pow])
  simpa [h1, h2] using dotProduct_mulVec_le_of_l2_opNorm_le_one hT u v

private lemma two_block_dual_bound {R C : ℕ} {T : Matrix (Fin R) (Fin C) ℝ} (hT : ‖T‖ ≤ 1)
    {u₁ u₂ : Fin R → ℝ} {v₁ v₂ : Fin C → ℝ}
    (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hu₁₂ : u₁ ⬝ᵥ u₂ = 0)
    (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hv₂ : v₂ ⬝ᵥ v₂ = 1) (hv₁₂ : v₁ ⬝ᵥ v₂ = 0)
    {α₁ α₂ c : ℝ} (hα₁ : 0 < α₁) (hc : c ^ 2 ≤ α₁ * α₂) :
    α₁ * (u₁ ⬝ᵥ (T *ᵥ v₁)) + α₂ * (u₂ ⬝ᵥ (T *ᵥ v₂)) +
      c * (u₁ ⬝ᵥ (T *ᵥ v₂)) + c * (u₂ ⬝ᵥ (T *ᵥ v₁)) ≤ α₁ + α₂ := by
  let t : ℝ := c / α₁; let w₁ : Fin R → ℝ := u₁ + t • u₂; let z₁ : Fin C → ℝ := v₁ + t • v₂
  have hw₁ : ‖WithLp.toLp 2 w₁‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct]; simp only [w₁, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu₁, hu₂, hu₁₂, dotProduct_comm u₂ u₁]; ring
  have hz₁ : ‖WithLp.toLp 2 z₁‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct]; simp only [z₁, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hv₁, hv₂, hv₁₂, dotProduct_comm v₂ v₁]; ring
  have h1 : w₁ ⬝ᵥ (T *ᵥ z₁) ≤ 1 + t ^ 2 := by
    have heq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hw₁.trans hz₁.symm)
    have hb := dotProduct_mulVec_le_of_l2_opNorm_le_one hT w₁ z₁
    rw [← heq, ← sq, hw₁] at hb; exact hb
  have h2 := dotProduct_mulVec_le_one_of_unit hT hu₂ hv₂
  have hrem : 0 ≤ α₂ - c ^ 2 / α₁ := by rw [sub_nonneg, div_le_iff₀ hα₁]; linarith
  have hexp : α₁ * (w₁ ⬝ᵥ (T *ᵥ z₁)) + (α₂ - c ^ 2 / α₁) * (u₂ ⬝ᵥ (T *ᵥ v₂)) =
      α₁ * (u₁ ⬝ᵥ (T *ᵥ v₁)) + α₂ * (u₂ ⬝ᵥ (T *ᵥ v₂)) +
        c * (u₁ ⬝ᵥ (T *ᵥ v₂)) + c * (u₂ ⬝ᵥ (T *ᵥ v₁)) := by
    simp only [w₁, z₁, t, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]; field_simp [hα₁.ne']; ring
  have hrhs : α₁ * (1 + t ^ 2) + (α₂ - c ^ 2 / α₁) * 1 = α₁ + α₂ := by
    dsimp only [t]; field_simp [hα₁.ne']; ring
  linarith [add_le_add (mul_le_mul_of_nonneg_left h1 hα₁.le) (mul_le_mul_of_nonneg_left h2 hrem)]

private lemma isViable_of_single_zero {n k m₁ m₂ : ℕ} (hk0 : 0 < k) (hkn : k + 1 < n - 1)
    (hm₁ : k + 1 = m₁) (hm₂ : n - k - 1 = m₂) {d z : Fin (n - 1) → ℝ}
    {f₁ u₁ : Fin (m₁ - 1) → ℝ} {f₂ u₂ : Fin (m₂ - 1) → ℝ}
    (hzk : z ⟨k, by omega⟩ = 0) (hpos : ∀ i : Fin (n - 1), i.1 ≠ k → 0 < z i)
    (hf₁ : ∀ i : Fin (m₁ - 1), d ⟨i.1, by omega⟩ = f₁ i)
    (hu₁ : ∀ i : Fin (m₁ - 1), z ⟨i.1, by omega⟩ = u₁ i)
    (hsys₁ : pathTMatrix m₁ f₁ u₁ *ᵥ pathUnitY m₁ f₁ = pathUnitX m₁ f₁ ∧
      (pathTMatrix m₁ f₁ u₁)ᵀ *ᵥ pathUnitX m₁ f₁ = pathUnitY m₁ f₁)
    (hf₂ : ∀ i : Fin (m₂ - 1), d ⟨k + 1 + i.1, by omega⟩ = f₂ i)
    (hu₂ : ∀ i : Fin (m₂ - 1), z ⟨k + 1 + i.1, by omega⟩ = u₂ i)
    (hsys₂ : pathTMatrix m₂ f₂ u₂ *ᵥ pathUnitY m₂ f₂ = pathUnitX m₂ f₂ ∧
      (pathTMatrix m₂ f₂ u₂)ᵀ *ᵥ pathUnitX m₂ f₂ = pathUnitY m₂ f₂) :
    IsViable (n := n) d z := by
  have hblk : ∀ {m a b : ℕ} (hab : a ≤ b) (hbn : b < n - 1) (hm : b - a + 2 = m)
      {f u : Fin (m - 1) → ℝ}, (∀ i : Fin (m - 1), d ⟨a + i.1, by omega⟩ = f i) →
      (∀ i : Fin (m - 1), z ⟨a + i.1, by omega⟩ = u i) →
      (pathTMatrix m f u *ᵥ pathUnitY m f = pathUnitX m f ∧
        (pathTMatrix m f u)ᵀ *ᵥ pathUnitX m f = pathUnitY m f) →
      blockTMatrix d z a b hab hbn *ᵥ pathUnitY (b - a + 2) (blockWeights d a b hab hbn) =
        pathUnitX (b - a + 2) (blockWeights d a b hab hbn) ∧
      (blockTMatrix d z a b hab hbn)ᵀ *ᵥ pathUnitX (b - a + 2) (blockWeights d a b hab hbn) =
        pathUnitY (b - a + 2) (blockWeights d a b hab hbn) := by
    intro m a b hab hbn hm f u hf hu hsys; subst hm
    have hfeq : blockWeights d a b hab hbn = f :=
      funext fun i ↦ (blockWeights_apply ..).trans (hf i)
    have hueq : blockSubvec z a b hab hbn = u :=
      funext fun i ↦ (blockSubvec_apply ..).trans (hu i)
    rw [blockTMatrix_def, hfeq, hueq]; exact hsys
  rw [isViable_iff]; refine ⟨fun i ↦ ?_, (hasNoIsolatedZero_iff z).mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_,
    fun i hi ↦ ?_⟩, fun a b hab hbn hr ↦ ?_⟩
  · by_cases hi : i.1 = k
    · rw [show i = ⟨k, by omega⟩ from Fin.ext hi, hzk]
    · exact (hpos i hi).le
  · exact (hpos ⟨0, by omega⟩ (by dsimp; omega)).ne'
  · exact (hpos ⟨n - 2, by omega⟩ (by dsimp; omega)).ne'
  · by_cases hi' : i = k
    · exact Or.inr (hpos ⟨i + 1, hi⟩ (by dsimp; omega)).ne'
    · exact Or.inl (hpos ⟨i, by omega⟩ hi').ne'
  · have hr' := (isNonzeroRun_iff z a b).mp hr
    have hnotk : ¬ (a ≤ k ∧ k ≤ b) := fun ⟨h1, h2⟩ ↦ hr'.2.2.1 ⟨k, by omega⟩ h1 h2 hzk
    rcases lt_or_gt_of_ne (show a ≠ k by omega) with _ | _
    · have hb : b = k - 1 := by
        by_contra hne; exact (hpos ⟨b + 1, by omega⟩ (by dsimp; omega)).ne' (hr'.2.2.2.2 (by omega))
      have ha : a = 0 := by
        by_contra hne
        exact (hpos ⟨a - 1, by omega⟩ (by dsimp; omega)).ne' (hr'.2.2.2.1 (by omega) (by omega))
      subst ha; subst hb
      exact hblk (by omega) (by omega) (by omega : k - 1 - 0 + 2 = m₁)
        (fun i ↦ by simpa using hf₁ i) (fun i ↦ by simpa using hu₁ i) hsys₁
    · have ha : a = k + 1 := by
        by_contra hne
        exact (hpos ⟨a - 1, by omega⟩ (by dsimp; omega)).ne' (hr'.2.2.2.1 (by omega) (by omega))
      have hb : b = n - 2 := by
        by_contra hne; exact (hpos ⟨b + 1, by omega⟩ (by dsimp; omega)).ne' (hr'.2.2.2.2 (by omega))
      subst ha; subst hb
      exact hblk (by omega) (by omega) (by omega : n - 2 - (k + 1) + 2 = m₂) hf₂ hu₂ hsys₂

private lemma dot3_eq (a b c d e f : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ ![d, e, f] = a * d + b * e + c * f := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma dot_pathTMatrix_4 (d w : Fin 3 → ℝ) (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (pathTMatrix 4 d w *ᵥ v) =
      d 0 * w 0 * u 0 * v 0 + d 1 * w 1 * u 1 * v 0 + d 2 * w 2 * u 1 * v 1 := by
  change ∑ r : Fin 2, u r * ∑ c : Fin 2, pathTMatrix 4 d w r c * v c = _
  simp only [Fin.sum_univ_two, pathTMatrix_def, Matrix.of_apply]; norm_num; ring

private lemma dot_pathTMatrix_5 (d w : Fin 4 → ℝ) (u : Fin 3 → ℝ) (v : Fin 2 → ℝ) :
    u ⬝ᵥ (pathTMatrix 5 d w *ᵥ v) = d 0 * w 0 * u 0 * v 0 + d 1 * w 1 * u 1 * v 0 +
      d 2 * w 2 * u 1 * v 1 + d 3 * w 3 * u 2 * v 1 := by
  change ∑ r : Fin 3, u r * ∑ c : Fin 2, pathTMatrix 5 d w r c * v c = _
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, pathTMatrix_def, Matrix.of_apply]; norm_num; ring

private lemma dot_pathTMatrix_6 (d w : Fin 5 → ℝ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (pathTMatrix 6 d w *ᵥ v) = d 0 * w 0 * u 0 * v 0 + d 1 * w 1 * u 1 * v 0 +
      d 2 * w 2 * u 1 * v 1 + d 3 * w 3 * u 2 * v 1 + d 4 * w 4 * u 2 * v 2 := by
  change ∑ r : Fin 3, u r * ∑ c : Fin 3, pathTMatrix 6 d w r c * v c = _
  simp only [Fin.sum_univ_three, pathTMatrix_def, Matrix.of_apply]; norm_num; ring

private lemma pathMu_1 {n : ℕ} (hn : 3 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathMu n d ⟨1, by omega⟩ = d ⟨0, by omega⟩ / d ⟨1, by omega⟩ := by
  simpa [pathMu_zero (n := n) (by omega) d] using pathMu_succ (n := n) d (k := 0) (by omega)

private lemma pathNu_1 {n : ℕ} (hn : 4 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathNu n d ⟨1, by omega⟩ = d ⟨1, by omega⟩ / d ⟨2, by omega⟩ := by
  simpa [pathNu_zero (n := n) (by omega) d] using pathNu_succ (n := n) d (k := 0) (by omega)

private lemma pathMu_2 {n : ℕ} (hn : 5 ≤ n) (d : Fin (n - 1) → ℝ) :
    pathMu n d ⟨2, by omega⟩ =
      d ⟨0, by omega⟩ * d ⟨2, by omega⟩ / (d ⟨1, by omega⟩ * d ⟨3, by omega⟩) := by
  have h := pathMu_succ (n := n) d (k := 1) (by omega)
  rw [pathMu_1 (by omega) d] at h; rw [h]; ring

private lemma norm_pathMu_2 (d : Fin 1 → ℝ) : ‖WithLp.toLp 2 (pathMu 2 d)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, one_pow]
    change (pathMu 2 d ⟨0, by omega⟩) ^ 2 = 1; rw [pathMu_zero (by omega), one_pow]

private lemma norm_pathNu_le3 {n : ℕ} (hn : n = 2 ∨ n = 3) (d : Fin (n - 1) → ℝ) :
    ‖WithLp.toLp 2 (pathNu n d)‖ = 1 := by
  rcases hn with rfl | rfl <;> refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_ <;>
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, one_pow]
  · change (pathNu 2 d ⟨0, by omega⟩) ^ 2 = 1; rw [pathNu_zero (by omega), one_pow]
  · change (pathNu 3 d ⟨0, by omega⟩) ^ 2 = 1; rw [pathNu_zero (by omega), one_pow]

private lemma norm_pathMu_3 (d : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (pathMu 3 d)‖ = Real.sqrt (1 + (d 0 / d 1) ^ 2) :=
  (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    change pathMu 3 d ⟨0, by omega⟩ ^ 2 + pathMu 3 d ⟨1, by omega⟩ ^ 2 = _
    rw [pathMu_zero (by omega), pathMu_1 (by omega), one_pow]; rfl

private lemma norm_pathMu_4_sq (d : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (pathMu 4 d)‖ ^ 2 = 1 + (d 0 / d 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change pathMu 4 d ⟨0, by omega⟩ ^ 2 + pathMu 4 d ⟨1, by omega⟩ ^ 2 = _
  rw [pathMu_zero (by omega), pathMu_1 (by omega), one_pow]; rfl

private lemma norm_pathNu_4_sq (d : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (pathNu 4 d)‖ ^ 2 = 1 + (d 1 / d 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change pathNu 4 d ⟨0, by omega⟩ ^ 2 + pathNu 4 d ⟨1, by omega⟩ ^ 2 = _
  rw [pathNu_zero (by omega), pathNu_1 (by omega), one_pow]; rfl

private lemma norm_pathMu_5_sq (d : Fin 4 → ℝ) :
    ‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2 = 1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change pathMu 5 d ⟨0, by omega⟩ ^ 2 + pathMu 5 d ⟨1, by omega⟩ ^ 2 +
    pathMu 5 d ⟨2, by omega⟩ ^ 2 = _
  rw [pathMu_zero (by omega), pathMu_1 (by omega), pathMu_2 (by omega), one_pow]; rfl

private lemma norm_pathNu_5_sq (d : Fin 4 → ℝ) :
    ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 = 1 + (d 1 / d 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change pathNu 5 d ⟨0, by omega⟩ ^ 2 + pathNu 5 d ⟨1, by omega⟩ ^ 2 = _
  rw [pathNu_zero (by omega), pathNu_1 (by omega), one_pow]; rfl

private lemma canonicalPathZ_2_eq (d : Fin 1 → ℝ) : canonicalPathZ (n := 2) d = ![1 / d 0] := by
  ext i; fin_cases i; change canonicalPathZ (n := 2) d ⟨0, by omega⟩ = 1 / d 0
  rw [canonicalPathZ_zero (n := 2) (by omega), norm_pathMu_2, norm_pathNu_le3 (.inl rfl),
    mul_one]; rfl

private lemma canonicalPathZ_3_eq {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) :
    canonicalPathZ (n := 3) d = ![d 1 / (d 0 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2)),
      d 0 / (d 1 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2))] := by
  have hd0 := hd 0; have hd1 := hd 1
  have hR : 0 < Real.sqrt (d 0 ^ 2 + d 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hM : ‖WithLp.toLp 2 (pathMu 3 d)‖ = Real.sqrt (d 0 ^ 2 + d 1 ^ 2) / d 1 := by
    rw [norm_pathMu_3]; refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hR hd1).le).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hd1.ne']; ring
  ext i; fin_cases i
  · dsimp; change canonicalPathZ (n := 3) d ⟨0, by omega⟩ = _
    rw [canonicalPathZ_zero (n := 3) (by omega), hM, norm_pathNu_le3 (.inr rfl)]
    change _ / (d 0 * _) = _; field_simp [hd0.ne', hd1.ne', hR.ne']
  · dsimp; change canonicalPathZ (n := 3) d ⟨2 * 0 + 1, by omega⟩ = _
    rw [canonicalPathZ_odd (n := 3) (k := 0) (by omega), sum_sq_prefixPathNu, sum_sq_prefixPathMu,
      Finset.sum_range_one, Finset.sum_range_one, pathNuAux_zero, pathMuAux_zero, one_pow, one_mul,
      one_mul, hM, norm_pathNu_le3 (.inr rfl), one_pow, mul_one, div_pow,
      Real.sq_sqrt (by positivity)]
    change _ / (d 0 * _) = _; field_simp [hd0.ne', hd1.ne', hR.ne']; ring

private lemma pathTMatrix_2_sys_of_pos {f : Fin 1 → ℝ} (hf : ∀ i, 0 < f i) :
    pathTMatrix 2 f ![1 / f 0] *ᵥ pathUnitY 2 f = pathUnitX 2 f ∧
      (pathTMatrix 2 f ![1 / f 0])ᵀ *ᵥ pathUnitX 2 f = pathUnitY 2 f := by
  rw [← canonicalPathZ_2_eq f]; exact canonicalPathZ_solves_system (n := 2) (by omega) hf

private lemma pathTMatrix_3_sys_of_pos {f : Fin 2 → ℝ} (hf : ∀ i, 0 < f i) :
    let u : Fin 2 → ℝ := ![f 1 / (f 0 * Real.sqrt (f 0 ^ 2 + f 1 ^ 2)),
      f 0 / (f 1 * Real.sqrt (f 0 ^ 2 + f 1 ^ 2))]
    pathTMatrix 3 f u *ᵥ pathUnitY 3 f = pathUnitX 3 f ∧
      (pathTMatrix 3 f u)ᵀ *ᵥ pathUnitX 3 f = pathUnitY 3 f := by
  dsimp only; rw [← canonicalPathZ_3_eq hf]
  exact canonicalPathZ_solves_system (n := 3) (by omega) hf

end Helpers

/-! ### 2. Unlabelled Corollary for `n = 2` and `n = 3` -/

section LengthTwoThree

/-- **Endpoint distance on a 2-vertex path** (Section 4, Corollary (i)): for `d_0 > 0`, the unique
viable maximizer is `z = (1 / d_0)` and `ncDistanceReal (pathDiracMatrix 2 d) 0 1 = 1 / d 0`. -/
theorem cor_2path {d : Fin 1 → ℝ} (hd : ∀ i, 0 < d i) :
    let z : Fin 1 → ℝ := ![1 / d 0]
    IsViable (n := 2) d z ∧ z = canonicalPathZ (n := 2) d ∧ ∑ i, z i = 1 / d 0 ∧
      ncDistanceReal (pathDiracMatrix 2 d) 0 1 = 1 / d 0 := by
  dsimp only; have hcz := (canonicalPathZ_2_eq d).symm
  have hv : IsViable (n := 2) d (canonicalPathZ (n := 2) d) :=
    (isViable_canonicalPathZ_iff_nonneg (n := 2) (by omega) hd).mpr fun i ↦ by
      rw [← hcz]; fin_cases i; exact div_nonneg zero_le_one (hd 0).le
  have hdist := ncDistanceReal_eq_of_isViable_canonical (n := 2) (by omega) hd hv
  rw [norm_pathMu_2, norm_pathNu_le3 (.inl rfl), one_mul] at hdist
  exact ⟨hcz ▸ hv, hcz, by rw [Fin.sum_univ_one]; rfl, hdist.2⟩

/-- **Endpoint distance on a 3-vertex path** (Section 4, Corollary (ii)): for `d_0, d_1 > 0`, the
maximum `(1 / d 0) * √(1 + (d 0 / d 1) ^ 2)` is attained at `canonicalPathZ d`. -/
theorem cor_3path {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) :
    let M := ‖WithLp.toLp 2 (pathMu 3 d)‖
    let N := ‖WithLp.toLp 2 (pathNu 3 d)‖
    let z : Fin 2 → ℝ := ![d 1 / (d 0 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2)),
      d 0 / (d 1 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2))]
    IsViable (n := 3) d z ∧ z = canonicalPathZ (n := 3) d ∧
      z = ![N ^ 2 / (d 0 * M * N), (M ^ 2 - N ^ 2) / (d 0 * M * N)] ∧
      z = ![1 / (d 0 * Real.sqrt (1 + (d 0 / d 1) ^ 2)),
            (d 0 / d 1) ^ 2 / (d 0 * Real.sqrt (1 + (d 0 / d 1) ^ 2))] ∧
      ∑ i, z i = (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) ∧
      ncDistanceReal (pathDiracMatrix 3 d) 0 2 = (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) := by
  dsimp only; have hd0 := hd 0; have hd1 := hd 1
  have hR : 0 < Real.sqrt (d 0 ^ 2 + d 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hM := norm_pathMu_3 d; have hN := norm_pathNu_le3 (.inr rfl) d
  have hcz := (canonicalPathZ_3_eq hd).symm
  have hv : IsViable (n := 3) d (canonicalPathZ (n := 3) d) :=
    (isViable_canonicalPathZ_iff_nonneg (n := 3) (by omega) hd).mpr fun i ↦ by
      rw [← hcz]; fin_cases i <;> dsimp <;> positivity
  have hdist := ncDistanceReal_eq_of_isViable_canonical (n := 3) (by omega) hd hv
  have hval : ‖WithLp.toLp 2 (pathMu 3 d)‖ * ‖WithLp.toLp 2 (pathNu 3 d)‖ / d 0 =
      (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) := by rw [hM, hN]; ring
  have hMpos : 0 < Real.sqrt (1 + (d 0 / d 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR_eq : Real.sqrt (d 0 ^ 2 + d 1 ^ 2) = d 1 * Real.sqrt (1 + (d 0 / d 1) ^ 2) :=
    (sq_eq_sq₀ hR.le (mul_pos hd1 hMpos).le).mp <| by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hd1.ne']; ring
  refine ⟨hcz ▸ hv, hcz, ?_, ?_, by rw [hcz, hdist.1]; exact hval, hdist.2.trans hval⟩
  · ext i; rw [hcz]; fin_cases i
    · dsimp; change canonicalPathZ (n := 3) d ⟨0, by omega⟩ = _
      rw [canonicalPathZ_zero (n := 3) (by omega), hN]
      change _ / (d 0 * _) = _; field_simp [hd0.ne', (hM ▸ hMpos).ne']
    · dsimp; change canonicalPathZ (n := 3) d ⟨2 * 0 + 1, by omega⟩ = _
      rw [canonicalPathZ_odd (n := 3) (k := 0) (by omega), sum_sq_prefixPathNu, sum_sq_prefixPathMu,
        Finset.sum_range_one, Finset.sum_range_one, pathNuAux_zero, pathMuAux_zero, one_pow,
        one_mul, one_mul]; rfl
  · ext i; fin_cases i <;> dsimp <;> rw [hR_eq] <;> field_simp [hd0.ne', hd1.ne', hMpos.ne']

end LengthTwoThree

/-! ### 3. Corollary `\ref{cor:4path}` and the `(3, 2, 1)` Example -/

section LengthFour

/-- Norm-comparison equivalence on a 4-vertex path: `‖μ‖ < ‖ν‖ ↔ d 0 * d 2 < d 1 ^ 2`. -/
theorem norm_pathMu_lt_norm_pathNu_4path_iff {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    ‖WithLp.toLp 2 (pathMu 4 d)‖ < ‖WithLp.toLp 2 (pathNu 4 d)‖ ↔ d 0 * d 2 < d 1 ^ 2 := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pathMu_4_sq, norm_pathNu_4_sq,
    add_lt_add_iff_left, sq_lt_sq₀ (div_nonneg hd0.le hd1.le) (div_nonneg hd1.le hd2.le),
    div_lt_div_iff₀ hd1 hd2, sq]

/-- **Corollary `\ref{cor:4path}` (a)**: when `‖μ‖ < ‖ν‖` (equivalently `d_0 d_2 < d_1 ^ 2`), the
endpoint distance on a 4-vertex path is `1 / d_0 + 1 / d_2`, attained at `(1 / d_0, 0, 1 / d_2)`. -/
theorem cor_4path_case_a {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    (hlt : ‖WithLp.toLp 2 (pathMu 4 d)‖ < ‖WithLp.toLp 2 (pathNu 4 d)‖) :
    let z : Fin 3 → ℝ := ![1 / d 0, 0, 1 / d 2]
    IsViable (n := 4) d z ∧ ∑ i, z i = 1 / d 0 + 1 / d 2 ∧
      ncDistanceReal (pathDiracMatrix 4 d) 0 3 = 1 / d 0 + 1 / d 2 := by
  dsimp only; have hprod := (norm_pathMu_lt_norm_pathNu_4path_iff hd).mp hlt
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hv : IsViable (n := 4) d ![1 / d 0, 0, 1 / d 2] := by
    rw [show (![1 / d 0, 0, 1 / d 2] : Fin 3 → ℝ) = evenViableWitness (n := 4) d by
      ext i; fin_cases i <;> simp [evenViableWitness_def]]
    exact isViable_evenWitness (n := 4) ⟨2, rfl⟩ hd
  have hsum : ∑ i : Fin 3, (![1 / d 0, 0, 1 / d 2] : Fin 3 → ℝ) i = 1 / d 0 + 1 / d 2 := by
    simp [Fin.sum_univ_three]
  refine ⟨hv, hsum, ncDistanceReal_eq_of_isViable_of_bound (n := 4) (by omega) hd hv hsum ?_⟩
  intro w _ hwT
  have hdual := two_block_dual_bound hwT
    (u₁ := ![1, 0]) (u₂ := ![0, 1]) (v₁ := ![1, 0]) (v₂ := ![0, 1])
    (by simp [dotProduct]) (by simp [dotProduct]) (by simp [dotProduct])
    (by simp [dotProduct]) (by simp [dotProduct]) (by simp [dotProduct])
    (α₁ := 1 / d 0) (α₂ := 1 / d 2) (c := 1 / d 1) (div_pos one_pos hd0) (by
      rw [div_pow, one_pow, mul_comm (1 / d 0), div_mul_div_comm, one_mul,
        div_le_div_iff₀ (sq_pos_of_pos hd1) (mul_pos hd2 hd0)]; linarith)
  have heval : (1 / d 0) * ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ (pathTMatrix 4 d w *ᵥ ![1, 0])) +
      (1 / d 2) * ((![0, 1] : Fin 2 → ℝ) ⬝ᵥ (pathTMatrix 4 d w *ᵥ ![0, 1])) +
      (1 / d 1) * ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ (pathTMatrix 4 d w *ᵥ ![0, 1])) +
      (1 / d 1) * ((![0, 1] : Fin 2 → ℝ) ⬝ᵥ (pathTMatrix 4 d w *ᵥ ![1, 0])) = ∑ i : Fin 3, w i := by
    rw [dot_pathTMatrix_4, dot_pathTMatrix_4, dot_pathTMatrix_4, dot_pathTMatrix_4,
      Fin.sum_univ_three]; dsimp; field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
  linarith

/-- **Corollary `\ref{cor:4path}` (b)**: when `‖ν‖ ≤ ‖μ‖` (equivalently `d_1 ^ 2 ≤ d_0 d_2`), the
endpoint distance on a 4-vertex path is `‖μ‖ * ‖ν‖ / d_0`, attained at `canonicalPathZ d`. -/
theorem cor_4path_case_b {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    (hle : ‖WithLp.toLp 2 (pathNu 4 d)‖ ≤ ‖WithLp.toLp 2 (pathMu 4 d)‖) :
    let M := ‖WithLp.toLp 2 (pathMu 4 d)‖
    let N := ‖WithLp.toLp 2 (pathNu 4 d)‖
    let z : Fin 3 → ℝ := ![N ^ 2 / (d 0 * M * N), (M ^ 2 - N ^ 2) / (d 0 * M * N),
      (M ^ 2 * N ^ 2 - M ^ 2) / (d 0 * M * N)]
    z = canonicalPathZ (n := 4) d ∧ IsViable (n := 4) d z ∧ ∑ i, z i = M * N / d 0 ∧
      M * N / d 0 =
        (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) * Real.sqrt (1 + (d 1 / d 2) ^ 2) ∧
      ncDistanceReal (pathDiracMatrix 4 d) 0 3 = M * N / d 0 := by
  dsimp only; have hd0 := hd 0
  have hMpos := pathMu_norm_pos (n := 4) (by omega) d
  have hNpos := pathNu_norm_pos (n := 4) (by omega) d
  have hMsq := norm_pathMu_4_sq d; have hNsq := norm_pathNu_4_sq d
  have hcz : ![‖WithLp.toLp 2 (pathNu 4 d)‖ ^ 2 /
      (d 0 * ‖WithLp.toLp 2 (pathMu 4 d)‖ * ‖WithLp.toLp 2 (pathNu 4 d)‖),
      (‖WithLp.toLp 2 (pathMu 4 d)‖ ^ 2 - ‖WithLp.toLp 2 (pathNu 4 d)‖ ^ 2) /
        (d 0 * ‖WithLp.toLp 2 (pathMu 4 d)‖ * ‖WithLp.toLp 2 (pathNu 4 d)‖),
      (‖WithLp.toLp 2 (pathMu 4 d)‖ ^ 2 * ‖WithLp.toLp 2 (pathNu 4 d)‖ ^ 2 -
        ‖WithLp.toLp 2 (pathMu 4 d)‖ ^ 2) /
        (d 0 * ‖WithLp.toLp 2 (pathMu 4 d)‖ * ‖WithLp.toLp 2 (pathNu 4 d)‖)] =
      canonicalPathZ (n := 4) d := by
    ext i; fin_cases i
    · dsimp; change _ = canonicalPathZ (n := 4) d ⟨0, by omega⟩
      rw [canonicalPathZ_zero (n := 4) (by omega)]
      change _ = _ / (d 0 * _); field_simp [hd0.ne', hMpos.ne', hNpos.ne']
    · dsimp; change _ = canonicalPathZ (n := 4) d ⟨2 * 0 + 1, by omega⟩
      rw [canonicalPathZ_odd (n := 4) (k := 0) (by omega), sum_sq_prefixPathNu, sum_sq_prefixPathMu,
        Finset.sum_range_one, Finset.sum_range_one, pathNuAux_zero, pathMuAux_zero, one_pow,
        one_mul, one_mul]; rfl
    · dsimp; change _ = canonicalPathZ (n := 4) d ⟨2 * 0 + 2, by omega⟩
      rw [canonicalPathZ_even_succ (n := 4) (k := 0) (by omega), sum_sq_prefixPathNu,
        Finset.sum_range_one, pathNuAux_zero, one_pow, one_mul,
        show (‖WithLp.toLp 2 (prefixPathMu 4 d 2 (by omega))‖ : ℝ) ^ 2 =
          ‖WithLp.toLp 2 (pathMu 4 d)‖ ^ 2 from sum_sq_prefixPathMu_full 4 d]; rfl
  have hv : IsViable (n := 4) d (canonicalPathZ (n := 4) d) :=
    (isViable_canonicalPathZ_iff_nonneg (n := 4) (by omega) hd).mpr fun i ↦ by
      rw [← hcz]; fin_cases i <;> dsimp
      · positivity
      · refine div_nonneg ?_ (by positivity); nlinarith [sq_le_sq₀ hNpos.le hMpos.le]
      · refine div_nonneg ?_ (by positivity)
        have hN1 : 1 ≤ ‖WithLp.toLp 2 (pathNu 4 d)‖ ^ 2 := by
          rw [hNsq]; linarith [sq_nonneg (d 1 / d 2)]
        nlinarith [sq_nonneg ‖WithLp.toLp 2 (pathMu 4 d)‖]
  have hdist := ncDistanceReal_eq_of_isViable_canonical (n := 4) (by omega) hd hv
  have hsqrt : ‖WithLp.toLp 2 (pathMu 4 d)‖ * ‖WithLp.toLp 2 (pathNu 4 d)‖ / d 0 =
      (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) * Real.sqrt (1 + (d 1 / d 2) ^ 2) := by
    rw [← hMsq, ← hNsq, Real.sqrt_sq hMpos.le, Real.sqrt_sq hNpos.le]; ring
  exact ⟨hcz, hcz ▸ hv, hcz ▸ hdist.1, hsqrt, hdist.2⟩

/-- **Corollary `\ref{cor:4path}`**: complete dichotomy for the endpoint noncommutative distance
on a 4-vertex path graph. -/
theorem cor_4path {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    (‖WithLp.toLp 2 (pathMu 4 d)‖ < ‖WithLp.toLp 2 (pathNu 4 d)‖ ∧
      d 0 * d 2 < d 1 ^ 2 ∧ IsViable (n := 4) d ![1 / d 0, 0, 1 / d 2] ∧
      ncDistanceReal (pathDiracMatrix 4 d) 0 3 = 1 / d 0 + 1 / d 2) ∨
    (‖WithLp.toLp 2 (pathNu 4 d)‖ ≤ ‖WithLp.toLp 2 (pathMu 4 d)‖ ∧
      d 1 ^ 2 ≤ d 0 * d 2 ∧ IsViable (n := 4) d (canonicalPathZ (n := 4) d) ∧
      ncDistanceReal (pathDiracMatrix 4 d) 0 3 =
        (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) * Real.sqrt (1 + (d 1 / d 2) ^ 2)) := by
  rcases lt_or_ge ‖WithLp.toLp 2 (pathMu 4 d)‖ ‖WithLp.toLp 2 (pathNu 4 d)‖ with hlt | hle
  · have ha := cor_4path_case_a hd hlt
    exact Or.inl ⟨hlt, (norm_pathMu_lt_norm_pathNu_4path_iff hd).mp hlt, ha.1, ha.2.2⟩
  · have hb := cor_4path_case_b hd hle
    exact Or.inr ⟨hle, le_of_not_gt fun h ↦
      not_lt_of_ge hle ((norm_pathMu_lt_norm_pathNu_4path_iff hd).mpr h),
      hb.1 ▸ hb.2.1, hb.2.2.2.2.trans hb.2.2.2.1⟩

/-- **Concrete `n = 4` example** (L857--859): for `d = (3, 2, 1)`, the endpoint distance is
`1/3 + 1 = 4/3`, strictly smaller than the unattainable canonical bound. -/
theorem example_4path_321 :
    let d : Fin 3 → ℝ := ![3, 2, 1]
    let z : Fin 3 → ℝ := ![1 / 3, 0, 1]
    IsViable (n := 4) d z ∧ ∑ i, z i = 4 / 3 ∧ ncDistanceReal (pathDiracMatrix 4 d) 0 3 = 4 / 3 ∧
      (4 : ℝ) / 3 < (1 / 3) * Real.sqrt (1 + (3 / 2) ^ 2) * Real.sqrt (1 + 2 ^ 2) ∧
      ¬ IsViable (n := 4) d (canonicalPathZ (n := 4) d) := by
  dsimp only; let d : Fin 3 → ℝ := ![3, 2, 1]
  have hd : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hlt := (norm_pathMu_lt_norm_pathNu_4path_iff hd).mpr (by norm_num [d])
  have ha := cor_4path_case_a hd hlt
  have hzeq : (![1 / 3, 0, 1] : Fin 3 → ℝ) = ![1 / d 0, 0, 1 / d 2] := by
    ext i; fin_cases i <;> norm_num [d]
  have hval : 1 / d 0 + 1 / d 2 = (4 : ℝ) / 3 := by norm_num [d]
  have hstrict : (4 : ℝ) / 3 < (1 / 3) * Real.sqrt (1 + (3 / 2) ^ 2) * Real.sqrt (1 + 2 ^ 2) :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hneg := canonicalPathZ_one_neg_of_norm_pathNu_gt (n := 4) (by omega) hd hlt
  exact ⟨hzeq ▸ ha.1, by rw [hzeq, ha.2.1, hval], ha.2.2.trans hval, hstrict,
    fun hv ↦ not_lt_of_ge (((isViable_iff d _).mp hv).1 1) hneg⟩

end LengthFour

/-! ### 4. Corollary `\ref{cor:5path}` -/

section LengthFive

/-- **Corollary `\ref{cor:5path}` (a)**: when `‖μ‖ < ‖ν‖`, the endpoint distance on a 5-vertex path
is `1 / d_0 + (1 / d_2) * √(1 + (d_2 / d_3) ^ 2)`. -/
theorem cor_5path_case_a {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i)
    (hlt : ‖WithLp.toLp 2 (pathMu 5 d)‖ < ‖WithLp.toLp 2 (pathNu 5 d)‖) :
    let z : Fin 4 → ℝ := ![1 / d 0, 0,
      d 3 / (d 2 * Real.sqrt (d 2 ^ 2 + d 3 ^ 2)), d 2 / (d 3 * Real.sqrt (d 2 ^ 2 + d 3 ^ 2))]
    IsViable (n := 5) d z ∧ ∑ i, z i = 1 / d 0 + (1 / d 2) * Real.sqrt (1 + (d 2 / d 3) ^ 2) ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 =
        1 / d 0 + (1 / d 2) * Real.sqrt (1 + (d 2 / d 3) ^ 2) := by
  dsimp only; have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  set R : ℝ := Real.sqrt (d 2 ^ 2 + d 3 ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = d 2 ^ 2 + d 3 ^ 2 := Real.sq_sqrt (by positivity)
  let z : Fin 4 → ℝ := ![1 / d 0, 0, d 3 / (d 2 * R), d 2 / (d 3 * R)]
  have hv : IsViable (n := 5) d z := isViable_of_single_zero (n := 5) (k := 1) (m₁ := 2) (m₂ := 3)
    (by omega) (by omega) rfl rfl (f₁ := ![d 0]) (u₁ := ![1 / d 0]) (f₂ := ![d 2, d 3])
    (u₂ := ![d 3 / (d 2 * R), d 2 / (d 3 * R)]) rfl
    (fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | (dsimp [z]; positivity))
    (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
    (pathTMatrix_2_sys_of_pos fun i ↦ by fin_cases i; exact hd0)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (pathTMatrix_3_sys_of_pos fun i ↦ by fin_cases i <;> assumption)
  have hReq : R / (d 2 * d 3) = (1 / d 2) * Real.sqrt (1 + (d 2 / d 3) ^ 2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, mul_pow, mul_pow, hRsq, Real.sq_sqrt (by positivity)]
      field_simp [hd2.ne', hd3.ne']; ring
  have hsum : ∑ i : Fin 4, z i = 1 / d 0 + (1 / d 2) * Real.sqrt (1 + (d 2 / d 3) ^ 2) := by
    rw [← hReq, Fin.sum_univ_four]; dsimp [z]
    field_simp [hd0.ne', hd2.ne', hd3.ne', hR.ne']; linear_combination -d 0 * hRsq
  refine ⟨hv, hsum, ncDistanceReal_eq_of_isViable_of_bound (n := 5) (by omega) hd hv hsum ?_⟩
  intro w _ hwT; have hsq_lt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt
  rw [norm_pathMu_5_sq, norm_pathNu_5_sq] at hsq_lt
  have hcond : (R / (d 1 * d 3)) ^ 2 ≤ (1 / d 0) * (R / (d 2 * d 3)) := by
    have hclear : d 0 ^ 2 * d 2 ^ 2 * (d 2 ^ 2 + d 3 ^ 2) < d 1 ^ 4 * d 3 ^ 2 := by
      have hmul' := mul_lt_mul_of_pos_right hsq_lt
        (show 0 < d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2 by positivity)
      have hL : (1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2) *
          (d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2) =
          d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2 + d 0 ^ 2 * d 2 ^ 2 * (d 2 ^ 2 + d 3 ^ 2) := by
        field_simp [hd1.ne', hd3.ne']; ring
      have hR' : (1 + (d 1 / d 2) ^ 2) * (d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2) =
          d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2 + d 1 ^ 4 * d 3 ^ 2 := by field_simp [hd2.ne']
      linarith
    have hlin : d 0 * d 2 * R ≤ d 1 ^ 2 * d 3 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
        rw [show (d 0 * d 2 * R) ^ 2 = d 0 ^ 2 * d 2 ^ 2 * R ^ 2 by ring, hRsq]; linarith
    rw [div_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlin (show 0 ≤ R * d 3 by positivity)]
  have hdual := two_block_dual_bound hwT
    (u₁ := ![1, 0, 0]) (u₂ := ![0, d 3 / R, d 2 / R]) (v₁ := ![1, 0]) (v₂ := ![0, 1])
    (by rw [dot3_eq]; norm_num) (by rw [dot3_eq]; field_simp [hR.ne']; linarith [hRsq])
    (by rw [dot3_eq]; ring) (by simp [dotProduct]) (by simp [dotProduct]) (by simp [dotProduct])
    (α₁ := 1 / d 0) (α₂ := R / (d 2 * d 3)) (c := R / (d 1 * d 3)) (div_pos one_pos hd0) hcond
  have heval : (1 / d 0) * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 5 d w *ᵥ ![1, 0])) +
      (R / (d 2 * d 3)) * ((![0, d 3 / R, d 2 / R] : Fin 3 → ℝ) ⬝ᵥ
        (pathTMatrix 5 d w *ᵥ ![0, 1])) +
      (R / (d 1 * d 3)) * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 5 d w *ᵥ ![0, 1])) +
      (R / (d 1 * d 3)) * ((![0, d 3 / R, d 2 / R] : Fin 3 → ℝ) ⬝ᵥ
        (pathTMatrix 5 d w *ᵥ ![1, 0])) = ∑ i : Fin 4, w i := by
    rw [dot_pathTMatrix_5, dot_pathTMatrix_5, dot_pathTMatrix_5, dot_pathTMatrix_5,
      Fin.sum_univ_four]; dsimp; field_simp [hd0.ne', hd1.ne', hd2.ne', hd3.ne', hR.ne']; ring
  linarith [hReq]

/-- **Corollary `\ref{cor:5path}` (b)**: when `√(1 + (d_0 / d_1) ^ 2) * ‖ν‖ < ‖μ‖`, the endpoint
distance on a 5-vertex path is `1 / d_3 + (1 / d_0) * √(1 + (d_0 / d_1) ^ 2)`. -/
theorem cor_5path_case_b {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i)
    (hlt : Real.sqrt (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ <
      ‖WithLp.toLp 2 (pathMu 5 d)‖) :
    let z : Fin 4 → ℝ := ![d 1 / (d 0 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2)),
      d 0 / (d 1 * Real.sqrt (d 0 ^ 2 + d 1 ^ 2)), 0, 1 / d 3]
    IsViable (n := 5) d z ∧ ∑ i, z i = 1 / d 3 + (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 =
        1 / d 3 + (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) := by
  dsimp only; have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  set R : ℝ := Real.sqrt (d 0 ^ 2 + d 1 ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = d 0 ^ 2 + d 1 ^ 2 := Real.sq_sqrt (by positivity)
  let z : Fin 4 → ℝ := ![d 1 / (d 0 * R), d 0 / (d 1 * R), 0, 1 / d 3]
  have hv : IsViable (n := 5) d z := by
    rw [show z = oddViableWitness (n := 5) d by
      ext i; fin_cases i <;> simp [z, oddViableWitness_def, R]]
    exact isViable_oddWitness (n := 5) (by omega) ⟨2, rfl⟩ hd
  have hReq : R / (d 0 * d 1) = (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, mul_pow, mul_pow, hRsq, Real.sq_sqrt (by positivity)]
      field_simp [hd0.ne', hd1.ne']; ring
  have hsum : ∑ i : Fin 4, z i = 1 / d 3 + (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2) := by
    rw [← hReq, Fin.sum_univ_four]; dsimp [z]
    field_simp [hd0.ne', hd1.ne', hd3.ne', hR.ne']; linear_combination -d 3 * hRsq
  refine ⟨hv, hsum, ncDistanceReal_eq_of_isViable_of_bound (n := 5) (by omega) hd hv hsum ?_⟩
  intro w _ hwT
  have hsq_lt : (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 <
      ‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2 := by
    have h := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hlt
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
  rw [norm_pathMu_5_sq, norm_pathNu_5_sq] at hsq_lt
  have hcond : (R / (d 0 * d 2)) ^ 2 ≤ (R / (d 0 * d 1)) * (1 / d 3) := by
    have hclear : (d 0 ^ 2 + d 1 ^ 2) * d 1 ^ 2 * d 3 ^ 2 < d 0 ^ 2 * d 2 ^ 4 := by
      have hmul' := mul_lt_mul_of_pos_right hsq_lt
        (show 0 < d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2 by positivity)
      have hL : (1 + (d 0 / d 1) ^ 2) * (1 + (d 1 / d 2) ^ 2) *
          (d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2) =
          (d 1 ^ 2 + d 0 ^ 2) * d 2 ^ 2 * d 3 ^ 2 + (d 0 ^ 2 + d 1 ^ 2) * d 1 ^ 2 * d 3 ^ 2 := by
        field_simp [hd1.ne', hd2.ne']; ring
      have hR' : (1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2) *
          (d 1 ^ 2 * d 2 ^ 2 * d 3 ^ 2) =
          (d 1 ^ 2 + d 0 ^ 2) * d 2 ^ 2 * d 3 ^ 2 + d 0 ^ 2 * d 2 ^ 4 := by
        field_simp [hd1.ne', hd3.ne']
      linarith
    have hlin : R * d 1 * d 3 ≤ d 0 * d 2 ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
        rw [show (R * d 1 * d 3) ^ 2 = R ^ 2 * d 1 ^ 2 * d 3 ^ 2 by ring, hRsq]; linarith
    rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlin (show 0 ≤ R * d 0 by positivity)]
  have hdual := two_block_dual_bound hwT
    (u₁ := ![d 1 / R, d 0 / R, 0]) (u₂ := ![0, 0, 1]) (v₁ := ![1, 0]) (v₂ := ![0, 1])
    (by rw [dot3_eq]; field_simp [hR.ne']; linarith [hRsq]) (by rw [dot3_eq]; norm_num)
    (by rw [dot3_eq]; ring) (by simp [dotProduct]) (by simp [dotProduct]) (by simp [dotProduct])
    (α₁ := R / (d 0 * d 1)) (α₂ := 1 / d 3) (c := R / (d 0 * d 2)) (by positivity) hcond
  have heval : (R / (d 0 * d 1)) * ((![d 1 / R, d 0 / R, 0] : Fin 3 → ℝ) ⬝ᵥ
        (pathTMatrix 5 d w *ᵥ ![1, 0])) +
      (1 / d 3) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 5 d w *ᵥ ![0, 1])) +
      (R / (d 0 * d 2)) * ((![d 1 / R, d 0 / R, 0] : Fin 3 → ℝ) ⬝ᵥ
        (pathTMatrix 5 d w *ᵥ ![0, 1])) +
      (R / (d 0 * d 2)) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 5 d w *ᵥ ![1, 0])) =
      ∑ i : Fin 4, w i := by
    rw [dot_pathTMatrix_5, dot_pathTMatrix_5, dot_pathTMatrix_5, dot_pathTMatrix_5,
      Fin.sum_univ_four]; dsimp; field_simp [hd0.ne', hd1.ne', hd2.ne', hd3.ne', hR.ne']; ring
  linarith [hReq]

/-- **Corollary `\ref{cor:5path}` (c)**: when `‖ν‖ ≤ ‖μ‖ ≤ √(1 + (d_0 / d_1) ^ 2) * ‖ν‖`, the
endpoint distance on a 5-vertex path is `‖μ‖ * ‖ν‖ / d_0`, attained at `canonicalPathZ d`. -/
theorem cor_5path_case_c {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i)
    (hle₁ : ‖WithLp.toLp 2 (pathNu 5 d)‖ ≤ ‖WithLp.toLp 2 (pathMu 5 d)‖)
    (hle₂ : ‖WithLp.toLp 2 (pathMu 5 d)‖ ≤
      Real.sqrt (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖) :
    let M := ‖WithLp.toLp 2 (pathMu 5 d)‖
    let N := ‖WithLp.toLp 2 (pathNu 5 d)‖
    let z : Fin 4 → ℝ := ![N ^ 2 / (d 0 * M * N), (M ^ 2 - N ^ 2) / (d 0 * M * N),
      ((1 + (d 0 / d 1) ^ 2) * N ^ 2 - M ^ 2) / (d 0 * M * N),
      (N ^ 2 * M ^ 2 - (1 + (d 0 / d 1) ^ 2) * N ^ 2) / (d 0 * M * N)]
    z = canonicalPathZ (n := 5) d ∧ IsViable (n := 5) d z ∧ ∑ i, z i = M * N / d 0 ∧
      M * N / d 0 = (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2) *
        Real.sqrt (1 + (d 1 / d 2) ^ 2) ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 = M * N / d 0 := by
  dsimp only; have hd0 := hd 0
  have hMpos := pathMu_norm_pos (n := 5) (by omega) d
  have hNpos := pathNu_norm_pos (n := 5) (by omega) d
  have hMsq := norm_pathMu_5_sq d; have hNsq := norm_pathNu_5_sq d
  have hprefMu2 : ‖WithLp.toLp 2 (prefixPathMu 5 d 2 (by omega))‖ ^ 2 = 1 + (d 0 / d 1) ^ 2 := by
    rw [sum_sq_prefixPathMu, Finset.sum_range_succ, Finset.sum_range_one, pathMuAux_zero, one_pow]
    have h1 := pathMuAux_succ (n := 5) d (k := 0) (by omega)
    rw [pathMuAux_zero, one_mul] at h1; rw [show (1 : ℕ) = 0 + 1 from rfl, h1]; rfl
  have hcz : ![‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 /
      (d 0 * ‖WithLp.toLp 2 (pathMu 5 d)‖ * ‖WithLp.toLp 2 (pathNu 5 d)‖),
      (‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2 - ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2) /
        (d 0 * ‖WithLp.toLp 2 (pathMu 5 d)‖ * ‖WithLp.toLp 2 (pathNu 5 d)‖),
      ((1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 -
        ‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2) /
        (d 0 * ‖WithLp.toLp 2 (pathMu 5 d)‖ * ‖WithLp.toLp 2 (pathNu 5 d)‖),
      (‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 * ‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2 -
        (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2) /
        (d 0 * ‖WithLp.toLp 2 (pathMu 5 d)‖ * ‖WithLp.toLp 2 (pathNu 5 d)‖)] =
      canonicalPathZ (n := 5) d := by
    ext i; fin_cases i
    · dsimp; change _ = canonicalPathZ (n := 5) d ⟨0, by omega⟩
      rw [canonicalPathZ_zero (n := 5) (by omega)]
      change _ = _ / (d 0 * _); field_simp [hd0.ne', hMpos.ne', hNpos.ne']
    · dsimp; change _ = canonicalPathZ (n := 5) d ⟨2 * 0 + 1, by omega⟩
      rw [canonicalPathZ_odd (n := 5) (k := 0) (by omega), sum_sq_prefixPathNu, sum_sq_prefixPathMu,
        Finset.sum_range_one, Finset.sum_range_one, pathNuAux_zero, pathMuAux_zero, one_pow,
        one_mul, one_mul]; rfl
    · dsimp; change _ = canonicalPathZ (n := 5) d ⟨2 * 0 + 2, by omega⟩
      rw [canonicalPathZ_even_succ (n := 5) (k := 0) (by omega), hprefMu2, sum_sq_prefixPathNu,
        Finset.sum_range_one, pathNuAux_zero, one_pow, one_mul]; rfl
    · dsimp; change _ = canonicalPathZ (n := 5) d ⟨2 * 1 + 1, by omega⟩
      rw [canonicalPathZ_odd (n := 5) (k := 1) (by omega), hprefMu2,
        show (‖WithLp.toLp 2 (prefixPathNu 5 d 2 (by omega))‖ : ℝ) ^ 2 =
          ‖WithLp.toLp 2 (pathNu 5 d)‖ ^ 2 from sum_sq_prefixPathNu_full 5 d]; rfl
  have hv : IsViable (n := 5) d (canonicalPathZ (n := 5) d) :=
    (isViable_canonicalPathZ_iff_nonneg (n := 5) (by omega) hd).mpr fun i ↦ by
      rw [← hcz]; fin_cases i <;> dsimp
      · positivity
      · refine div_nonneg ?_ (by positivity); nlinarith [sq_le_sq₀ hNpos.le hMpos.le]
      · refine div_nonneg ?_ (by positivity)
        have hsq := (sq_le_sq₀ hMpos.le (by positivity)).mpr hle₂
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
      · refine div_nonneg ?_ (by positivity)
        have hMge : 1 + (d 0 / d 1) ^ 2 ≤ ‖WithLp.toLp 2 (pathMu 5 d)‖ ^ 2 := by
          rw [hMsq]; linarith [sq_nonneg (d 0 * d 2 / (d 1 * d 3))]
        nlinarith [sq_nonneg ‖WithLp.toLp 2 (pathNu 5 d)‖]
  have hdist := ncDistanceReal_eq_of_isViable_canonical (n := 5) (by omega) hd hv
  have hsqrt : ‖WithLp.toLp 2 (pathMu 5 d)‖ * ‖WithLp.toLp 2 (pathNu 5 d)‖ / d 0 =
      (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2) *
        Real.sqrt (1 + (d 1 / d 2) ^ 2) := by
    rw [← hMsq, ← hNsq, Real.sqrt_sq hMpos.le, Real.sqrt_sq hNpos.le]; ring
  exact ⟨hcz, hcz ▸ hv, hcz ▸ hdist.1, hsqrt, hdist.2⟩

/-- **Corollary `\ref{cor:5path}`**: complete three-way trichotomy for the endpoint noncommutative
distance on a 5-vertex path graph. -/
theorem cor_5path {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) :
    (‖WithLp.toLp 2 (pathMu 5 d)‖ < ‖WithLp.toLp 2 (pathNu 5 d)‖ ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 =
        1 / d 0 + (1 / d 2) * Real.sqrt (1 + (d 2 / d 3) ^ 2)) ∨
    (Real.sqrt (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ <
      ‖WithLp.toLp 2 (pathMu 5 d)‖ ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 =
        1 / d 3 + (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2)) ∨
    (‖WithLp.toLp 2 (pathNu 5 d)‖ ≤ ‖WithLp.toLp 2 (pathMu 5 d)‖ ∧
      ‖WithLp.toLp 2 (pathMu 5 d)‖ ≤
        Real.sqrt (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖ ∧
      ncDistanceReal (pathDiracMatrix 5 d) 0 4 =
        (1 / d 0) * Real.sqrt (1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2) *
          Real.sqrt (1 + (d 1 / d 2) ^ 2)) := by
  rcases lt_or_ge ‖WithLp.toLp 2 (pathMu 5 d)‖ ‖WithLp.toLp 2 (pathNu 5 d)‖ with hlt | hle₁
  · exact Or.inl ⟨hlt, (cor_5path_case_a hd hlt).2.2⟩
  · rcases lt_or_ge (Real.sqrt (1 + (d 0 / d 1) ^ 2) * ‖WithLp.toLp 2 (pathNu 5 d)‖)
        ‖WithLp.toLp 2 (pathMu 5 d)‖ with hlt₂ | hle₂
    · exact Or.inr (Or.inl ⟨hlt₂, (cor_5path_case_b hd hlt₂).2.2⟩)
    · have hc := cor_5path_case_c hd hle₁ hle₂
      exact Or.inr (Or.inr ⟨hle₁, hle₂, hc.2.2.2.2.trans hc.2.2.2.1⟩)

end LengthFive

/-! ### 5. Remark on Non-Refinement and Example `\ref{ex:6}` (a)--(e) -/

section LengthSix

private lemma canonicalPathZ_6_of_eval {d z : Fin 5 → ℝ} (hd : ∀ i, 0 < d i)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hMeq : M ^ 2 = 1 + (d 0 / d 1) ^ 2 + (d 0 * d 2 / (d 1 * d 3)) ^ 2)
    (hNeq : N ^ 2 = 1 + (d 1 / d 2) ^ 2 + (d 1 * d 3 / (d 2 * d 4)) ^ 2)
    (h0 : d 0 * z 0 = N / M) (h1 : d 1 * z 1 + d 2 * z 2 * (d 1 / d 2) = d 0 / d 1 * (N / M))
    (h2 : d 3 * z 3 * (d 1 / d 2) + d 4 * z 4 * (d 1 * d 3 / (d 2 * d 4)) =
      d 0 * d 2 / (d 1 * d 3) * (N / M))
    (h3 : d 0 * z 0 + d 1 * z 1 * (d 0 / d 1) = M / N)
    (h4 : d 2 * z 2 * (d 0 / d 1) + d 3 * z 3 * (d 0 * d 2 / (d 1 * d 3)) = d 1 / d 2 * (M / N))
    (h5 : d 4 * z 4 * (d 0 * d 2 / (d 1 * d 3)) = d 1 * d 3 / (d 2 * d 4) * (M / N)) :
    z = canonicalPathZ (n := 6) d := by
  have hμ0 : pathMu 6 d 0 = 1 := pathMu_zero (n := 6) (by omega) d
  have hν0 : pathNu 6 d 0 = 1 := pathNu_zero (n := 6) (by omega) d
  have hμ1 : pathMu 6 d 1 = d 0 / d 1 := pathMu_1 (n := 6) (by omega) d
  have hμ2 : pathMu 6 d 2 = d 0 * d 2 / (d 1 * d 3) := pathMu_2 (n := 6) (by omega) d
  have hν1 : pathNu 6 d 1 = d 1 / d 2 := pathNu_1 (n := 6) (by omega) d
  have hν2 : pathNu 6 d 2 = d 1 * d 3 / (d 2 * d 4) := by
    have h := pathNu_succ (n := 6) d (k := 1) (by omega)
    change pathNu 6 d 2 = pathNu 6 d 1 * (d 3 / d 4) at h; rw [h, hν1]; ring
  have hMnorm : ‖WithLp.toLp 2 (pathMu 6 d)‖ = M := (sq_eq_sq₀ (norm_nonneg _) hM.le).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hMeq]
    change pathMu 6 d 0 ^ 2 + pathMu 6 d 1 ^ 2 + pathMu 6 d 2 ^ 2 = _
    rw [hμ0, hμ1, hμ2, one_pow]
  have hNnorm : ‖WithLp.toLp 2 (pathNu 6 d)‖ = N := (sq_eq_sq₀ (norm_nonneg _) hN.le).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hNeq]
    change pathNu 6 d 0 ^ 2 + pathNu 6 d 1 ^ 2 + pathNu 6 d 2 ^ 2 = _
    rw [hν0, hν1, hν2, one_pow]
  have hM' := hM.ne'; have hN' := hN.ne'
  refine eq_canonicalPathZ_of_solves_system (n := 6) (by omega) hd ?_ ?_
  · ext r; fin_cases r <;>
      change ∑ c : Fin 3, pathTMatrix 6 d z _ c * pathUnitY 6 d c = pathUnitX 6 d _ <;>
      simp only [Fin.sum_univ_three, pathTMatrix_def, Matrix.of_apply, pathUnitX_apply,
        pathUnitY_apply, hMnorm, hNnorm] <;> norm_num
    · rw [hμ0, hν0, show d 0 * z 0 * (1 / N) = (d 0 * z 0) / N by ring, h0]; field_simp [hM', hN']
    · rw [hμ1, hν0, hν1, show d 1 * z 1 * (1 / N) + d 2 * z 2 * (d 1 / d 2 / N) =
        (d 1 * z 1 + d 2 * z 2 * (d 1 / d 2)) / N by ring, h1]; field_simp [hM', hN']
    · rw [hμ2, hν1, hν2, show d 3 * z 3 * (d 1 / d 2 / N) + d 4 * z 4 * (d 1 * d 3 / (d 2 * d 4) /
        N) = (d 3 * z 3 * (d 1 / d 2) + d 4 * z 4 * (d 1 * d 3 / (d 2 * d 4))) / N by ring, h2]
      field_simp [hM', hN']
  · ext c; fin_cases c <;>
      change ∑ r : Fin 3, pathTMatrix 6 d z r _ * pathUnitX 6 d r = pathUnitY 6 d _ <;>
      simp only [Fin.sum_univ_three, pathTMatrix_def, Matrix.of_apply, pathUnitX_apply,
        pathUnitY_apply, hMnorm, hNnorm] <;> norm_num
    · rw [hμ0, hμ1, hν0, show d 0 * z 0 * (1 / M) + d 1 * z 1 * (d 0 / d 1 / M) =
        (d 0 * z 0 + d 1 * z 1 * (d 0 / d 1)) / M by ring, h3]; field_simp [hM', hN']
    · rw [hμ1, hμ2, hν1, show d 2 * z 2 * (d 0 / d 1 / M) + d 3 * z 3 * (d 0 * d 2 / (d 1 * d 3) /
        M) = (d 2 * z 2 * (d 0 / d 1) + d 3 * z 3 * (d 0 * d 2 / (d 1 * d 3))) / M by ring, h4]
      field_simp [hM', hN']
    · rw [hμ2, hν2, show d 4 * z 4 * (d 0 * d 2 / (d 1 * d 3) / M) =
        (d 4 * z 4 * (d 0 * d 2 / (d 1 * d 3))) / M by ring, h5]; field_simp [hM', hN']

private lemma canonicalPathZ_6_b :
    canonicalPathZ (n := 6) (![1, 2, 1, 2, 1] : Fin 5 → ℝ) = ![4, -15 / 4, 19 / 4, -15 / 4, 4] := by
  have hq : Real.sqrt 21 / Real.sqrt (21 / 16) = 4 := (sq_eq_sq₀ (by positivity) (by norm_num)).mp
    (by rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  have hqi : Real.sqrt (21 / 16) / Real.sqrt 21 = 1 / 4 := (sq_eq_sq₀ (by positivity)
    (by norm_num)).mp <| by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  exact (canonicalPathZ_6_of_eval (d := ![1, 2, 1, 2, 1]) (z := ![4, -15 / 4, 19 / 4, -15 / 4, 4])
    (fun i ↦ by fin_cases i <;> norm_num) (M := Real.sqrt (21 / 16)) (N := Real.sqrt 21)
    (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by dsimp; rw [hq]; norm_num) (by dsimp; rw [hq]; norm_num) (by dsimp; rw [hq]; norm_num)
    (by dsimp; rw [hqi]; norm_num) (by dsimp; rw [hqi]; norm_num)
    (by dsimp; rw [hqi]; norm_num)).symm

private lemma canonicalPathZ_6_d_aux :
    canonicalPathZ (n := 6) (![1, 3, 2, 1, 1] : Fin 5 → ℝ) =
      ![3 * Real.sqrt (11 / 7) / 2, -71 / (6 * Real.sqrt 77), 41 / (3 * Real.sqrt 77),
        -19 / (6 * Real.sqrt 77), 3 * Real.sqrt (7 / 11) / 2] := by
  have h77 : (0 : ℝ) < Real.sqrt 77 := Real.sqrt_pos.mpr (by norm_num)
  have h77sq : Real.sqrt 77 ^ 2 = 77 := Real.sq_sqrt (by norm_num)
  have hMN : Real.sqrt (11 / 2) / Real.sqrt (14 / 9) = 3 * Real.sqrt (11 / 7) / 2 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
  have hNM : Real.sqrt (14 / 9) / Real.sqrt (11 / 2) = 2 * Real.sqrt (7 / 11) / 3 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
  have hq1 : Real.sqrt (11 / 7) = 11 / Real.sqrt 77 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h77sq]; norm_num)
  have hq2 : Real.sqrt (7 / 11) = 7 / Real.sqrt 77 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h77sq]; norm_num)
  exact (canonicalPathZ_6_of_eval (d := ![1, 3, 2, 1, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (M := Real.sqrt (14 / 9)) (N := Real.sqrt (11 / 2)) (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by dsimp; rw [hMN]; ring)
    (by dsimp; rw [hMN, hq1]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hMN, hq1, hq2]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hNM, hq1, hq2]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hNM, hq2]; field_simp [h77.ne']; norm_num) (by dsimp; rw [hNM]; ring)).symm

private lemma canonicalPathZ_6_e_aux :
    canonicalPathZ (n := 6) (![1, 1, 2, 3, 1] : Fin 5 → ℝ) =
      ![3 * Real.sqrt (7 / 11) / 2, -19 / (6 * Real.sqrt 77), 41 / (3 * Real.sqrt 77),
        -71 / (6 * Real.sqrt 77), 3 * Real.sqrt (11 / 7) / 2] := by
  have h77 : (0 : ℝ) < Real.sqrt 77 := Real.sqrt_pos.mpr (by norm_num)
  have h77sq : Real.sqrt 77 ^ 2 = 77 := Real.sq_sqrt (by norm_num)
  have hMN : Real.sqrt (7 / 2) / Real.sqrt (22 / 9) = 3 * Real.sqrt (7 / 11) / 2 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
  have hNM : Real.sqrt (22 / 9) / Real.sqrt (7 / 2) = 2 * Real.sqrt (11 / 7) / 3 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
  have hq1 : Real.sqrt (11 / 7) = 11 / Real.sqrt 77 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h77sq]; norm_num)
  have hq2 : Real.sqrt (7 / 11) = 7 / Real.sqrt 77 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h77sq]; norm_num)
  exact (canonicalPathZ_6_of_eval (d := ![1, 1, 2, 3, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (M := Real.sqrt (22 / 9)) (N := Real.sqrt (7 / 2)) (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (by dsimp; rw [hMN]; ring)
    (by dsimp; rw [hMN, hq2]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hMN, hq1, hq2]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hNM, hq1, hq2]; field_simp [h77.ne']; norm_num)
    (by dsimp; rw [hNM, hq1]; field_simp [h77.ne']; norm_num) (by dsimp; rw [hNM]; ring)).symm

/-- **Remark following Proposition `\ref{prop:refine}`** (L578--586): for `n = 6` and
`d = (1, 2, 1, 2, 1)`, no strictly positive vector is viable, yet both
`z = (2/√5, 1/(2√5), 0, 1/(2√5), 2/√5)` and `z' = (1, 0, 1, 0, 1)` are viable with `z'` having
strictly more zero entries (`2 > 1`) and strictly larger sum (`√5 < 3`). -/
theorem remark_refine_nonrefinement_n6 :
    let d : Fin 5 → ℝ := ![1, 2, 1, 2, 1]
    let z : Fin 5 → ℝ := ![2 / Real.sqrt 5, 1 / (2 * Real.sqrt 5), 0,
      1 / (2 * Real.sqrt 5), 2 / Real.sqrt 5]
    let z' : Fin 5 → ℝ := ![1, 0, 1, 0, 1]
    IsViable (n := 6) d z ∧ IsViable (n := 6) d z' ∧
      (Finset.univ.filter fun i : Fin 5 ↦ z i = 0).card <
        (Finset.univ.filter fun i : Fin 5 ↦ z' i = 0).card ∧
      ∑ i, z i = Real.sqrt 5 ∧ ∑ i, z' i = 3 ∧ Real.sqrt 5 < 3 ∧
      ∀ w : Fin 5 → ℝ, (∀ i, 0 < w i) → ¬ IsViable (n := 6) d w := by
  dsimp only; let d : Fin 5 → ℝ := ![1, 2, 1, 2, 1]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let z : Fin 5 → ℝ := ![2 / Real.sqrt 5, 1 / (2 * Real.sqrt 5), 0,
    1 / (2 * Real.sqrt 5), 2 / Real.sqrt 5]
  let z' : Fin 5 → ℝ := ![1, 0, 1, 0, 1]
  have hvz : IsViable (n := 6) d z := isViable_of_single_zero (n := 6) (k := 2) (m₁ := 3) (m₂ := 3)
    (by omega) (by omega) rfl rfl (f₁ := ![1, 2]) (u₁ := ![2 / Real.sqrt 5, 1 / (2 * Real.sqrt 5)])
    (f₂ := ![2, 1]) (u₂ := ![1 / (2 * Real.sqrt 5), 2 / Real.sqrt 5]) rfl
    (fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | (dsimp [z]; positivity))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have h := pathTMatrix_3_sys_of_pos (f := ![1, 2]) (fun i ↦ by fin_cases i <;> norm_num)
        convert h using 3 <;> ext i <;> fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have h := pathTMatrix_3_sys_of_pos (f := ![2, 1]) (fun i ↦ by fin_cases i <;> norm_num)
        convert h using 3 <;> ext i <;> fin_cases i <;> norm_num)
  have hvz' : IsViable (n := 6) d z' := by
    rw [show z' = evenViableWitness (n := 6) d by
      ext i; fin_cases i <;> simp [z', d, evenViableWitness_def]]
    exact isViable_evenWitness (n := 6) ⟨3, rfl⟩ hd
  have hcards : (Finset.univ.filter fun i : Fin 5 ↦ z i = 0).card <
      (Finset.univ.filter fun i : Fin 5 ↦ z' i = 0).card := by
    have hc1 : (Finset.univ.filter fun i : Fin 5 ↦ z i = 0) = {2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> simp [z, h5.ne']
    have hc2 : (Finset.univ.filter fun i : Fin 5 ↦ z' i = 0) = {1, 3} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases i <;> simp [z']
    rw [hc1, hc2]; decide
  have hsumz : ∑ i : Fin 5, z i = Real.sqrt 5 := by
    rw [Fin.sum_univ_five]; dsimp [z]; field_simp [h5.ne']; linarith [h5sq]
  have hsumz' : ∑ i : Fin 5, z' i = 3 := by rw [Fin.sum_univ_five]; norm_num [z']
  have hlt : Real.sqrt 5 < 3 := (sq_lt_sq₀ h5.le (by norm_num)).mp (by rw [h5sq]; norm_num)
  refine ⟨hvz, hvz', hcards, hsumz, hsumz', hlt, fun w hw hvw ↦ ?_⟩
  have hrun : IsNonzeroRun (n := 6) w 0 4 := (isNonzeroRun_iff (n := 6) w 0 4).mpr
    ⟨by omega, by omega, fun i _ _ ↦ (hw i).ne', fun h ↦ by omega, fun h ↦ by omega⟩
  have hsys := ((isViable_iff (n := 6) d w).mp hvw).2.2 0 4 (by omega) (by omega) hrun
  rw [blockTMatrix_def,
    show blockWeights (n := 6) d 0 4 (by omega) (by omega) = d from funext fun i ↦
      (blockWeights_apply ..).trans (congrArg d (Fin.ext (by simp))),
    show blockSubvec (n := 6) w 0 4 (by omega) (by omega) = w from funext fun i ↦
      (blockSubvec_apply ..).trans (congrArg w (Fin.ext (by simp)))] at hsys
  have hw1 : w 1 = -15 / 4 := by
    rw [eq_canonicalPathZ_of_solves_system (n := 6) (by omega) hd hsys.1 hsys.2,
      canonicalPathZ_6_b]; rfl
  linarith [hw 1]

/-- **Example `\ref{ex:6}` (a)**: for `d = (2, 1, 1, 1, 1)`, the canonical solution is positive
and viable, attaining `ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 3 * √3 / 2`. -/
theorem example_6path_a :
    let d : Fin 5 → ℝ := ![2, 1, 1, 1, 1]
    let z : Fin 5 → ℝ := ![1 / (2 * Real.sqrt 3), 1 / Real.sqrt 3, 1 / Real.sqrt 3,
      1 / (2 * Real.sqrt 3), Real.sqrt 3 / 2]
    z = canonicalPathZ (n := 6) d ∧ IsViable (n := 6) d z ∧ ∑ i, z i = 3 * Real.sqrt 3 / 2 ∧
      ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 3 * Real.sqrt 3 / 2 := by
  dsimp only; let d : Fin 5 → ℝ := ![2, 1, 1, 1, 1]
  let z : Fin 5 → ℝ := ![1 / (2 * Real.sqrt 3), 1 / Real.sqrt 3, 1 / Real.sqrt 3,
    1 / (2 * Real.sqrt 3), Real.sqrt 3 / 2]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcz : z = canonicalPathZ (n := 6) d :=
    canonicalPathZ_6_of_eval hd (M := 3) (N := Real.sqrt 3) (by norm_num) h3
      (by norm_num [d]) (by rw [h3sq]; norm_num [d])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
      (by dsimp [d, z]; field_simp [h3.ne']; linarith [h3sq])
  have hv : IsViable (n := 6) d (canonicalPathZ (n := 6) d) :=
    (isViable_canonicalPathZ_iff_nonneg (n := 6) (by omega) hd).mpr fun i ↦ by
      rw [← hcz]; fin_cases i <;> dsimp [z] <;> positivity
  have hvz : IsViable (n := 6) d z := by rwa [hcz]
  have hsum : ∑ i : Fin 5, z i = 3 * Real.sqrt 3 / 2 := by
    rw [Fin.sum_univ_five]; dsimp [z]; field_simp [h3.ne']; linarith [h3sq]
  have hdist := ncDistanceReal_eq_of_isViable_canonical (n := 6) (by omega) hd hv
  exact ⟨hcz, hvz, hsum, hdist.2.trans (hdist.1.symm.trans (by rw [← hcz, hsum]))⟩

/-- **Example `\ref{ex:6}` (b)**: for `d = (1, 2, 1, 2, 1)`, the canonical solution is
`(4, -15/4, 19/4, -15/4, 4)` (negative at indices 1 and 3), while the maximum `3` is attained at
`(1, 0, 1, 0, 1)`. -/
theorem example_6path_b :
    let d : Fin 5 → ℝ := ![1, 2, 1, 2, 1]
    let z : Fin 5 → ℝ := ![1, 0, 1, 0, 1]
    IsViable (n := 6) d z ∧ ∑ i, z i = 3 ∧ ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 3 ∧
      canonicalPathZ (n := 6) d = ![4, -15 / 4, 19 / 4, -15 / 4, 4] ∧
      canonicalPathZ (n := 6) d 1 < 0 ∧ canonicalPathZ (n := 6) d 3 < 0 := by
  dsimp only; let d : Fin 5 → ℝ := ![1, 2, 1, 2, 1]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hrem := remark_refine_nonrefinement_n6
  have hv : IsViable (n := 6) d ![1, 0, 1, 0, 1] := hrem.2.1
  have hsum : ∑ i : Fin 5, (![1, 0, 1, 0, 1] : Fin 5 → ℝ) i = 3 := hrem.2.2.2.2.1
  have hdist : ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 3 :=
    ncDistanceReal_eq_of_isViable_of_bound (n := 6) (by omega) hd hv hsum fun w _ hwT ↦ by
      have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hua : (![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) ⬝ᵥ
          ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] = 1 := by
        rw [dot3_eq]; field_simp [h2.ne']; linarith [h2sq]
      have hub : (![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 3 → ℝ) ⬝ᵥ
          ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] = 1 := by
        rw [dot3_eq]; field_simp [h2.ne']; linarith [h2sq]
      have huc : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by rw [dot3_eq]; norm_num
      have hud : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by rw [dot3_eq]; norm_num
      have hb1 := dotProduct_mulVec_le_one_of_unit hwT hua hua
      have hb2 := dotProduct_mulVec_le_one_of_unit hwT hub hub
      have hb3 := dotProduct_mulVec_le_one_of_unit hwT huc huc
      have hb4 := dotProduct_mulVec_le_one_of_unit hwT hud hud
      have heval : (![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]) +
          (![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]) +
          (1 / 2) * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 6 d w *ᵥ ![1, 0, 0])) +
          (1 / 2) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 6 d w *ᵥ ![0, 0, 1])) =
          ∑ i : Fin 5, w i := by
        rw [dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6,
          Fin.sum_univ_five]; dsimp [d]; field_simp [h2.ne']
        linear_combination (w 0 + 2 * w 1 + 2 * w 2 + 2 * w 3 + w 4) * (-h2sq)
      linarith
  refine ⟨hv, hsum, hdist, canonicalPathZ_6_b, ?_, ?_⟩ <;>
    · rw [canonicalPathZ_6_b]; norm_num

/-- **Example `\ref{ex:6}` (c)**: for `d = (3, 20, 100, 10, 1000)`, the maximum
`√409 / 60 + √10001 / 1000` is attained at `(20/(3√409), 3/(20√409), 0, 10/√10001, 1/(1000√10001))`,
while `canonicalPathZ d` is negative at index 2. -/
theorem example_6path_c :
    let d : Fin 5 → ℝ := ![3, 20, 100, 10, 1000]
    let z : Fin 5 → ℝ := ![20 / (3 * Real.sqrt 409), 3 / (20 * Real.sqrt 409), 0,
      10 / Real.sqrt 10001, 1 / (1000 * Real.sqrt 10001)]
    IsViable (n := 6) d z ∧ ∑ i, z i = Real.sqrt 409 / 60 + Real.sqrt 10001 / 1000 ∧
      ncDistanceReal (pathDiracMatrix 6 d) 0 5 = Real.sqrt 409 / 60 + Real.sqrt 10001 / 1000 ∧
      canonicalPathZ (n := 6) d =
        ![Real.sqrt (4127 / 187) / 25, 79732 / (225 * Real.sqrt 771749),
          -31558513 / (90000 * Real.sqrt 771749), 33428513 / (90000 * Real.sqrt 771749),
          Real.sqrt (187 / 4127) / 90000] ∧
      canonicalPathZ (n := 6) d 2 < 0 := by
  dsimp only; let d : Fin 5 → ℝ := ![3, 20, 100, 10, 1000]
  let z : Fin 5 → ℝ := ![20 / (3 * Real.sqrt 409), 3 / (20 * Real.sqrt 409), 0,
    10 / Real.sqrt 10001, 1 / (1000 * Real.sqrt 10001)]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hA : (0 : ℝ) < Real.sqrt 409 := Real.sqrt_pos.mpr (by norm_num)
  have hB : (0 : ℝ) < Real.sqrt 10001 := Real.sqrt_pos.mpr (by norm_num)
  have hAsq : Real.sqrt 409 ^ 2 = 409 := Real.sq_sqrt (by norm_num)
  have hBsq : Real.sqrt 10001 ^ 2 = 10001 := Real.sq_sqrt (by norm_num)
  have hv : IsViable (n := 6) d z := isViable_of_single_zero (n := 6) (k := 2) (m₁ := 3) (m₂ := 3)
    (by omega) (by omega) rfl rfl (f₁ := ![3, 20])
    (u₁ := ![20 / (3 * Real.sqrt 409), 3 / (20 * Real.sqrt 409)]) (f₂ := ![10, 1000])
    (u₂ := ![10 / Real.sqrt 10001, 1 / (1000 * Real.sqrt 10001)]) rfl
    (fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | (dsimp [z]; positivity))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have h := pathTMatrix_3_sys_of_pos (f := ![3, 20]) (fun i ↦ by fin_cases i <;> norm_num)
        convert h using 3 <;> ext i <;> fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have h := pathTMatrix_3_sys_of_pos (f := ![10, 1000]) (fun i ↦ by fin_cases i <;> norm_num)
        have hr1 : Real.sqrt (10 ^ 2 + 1000 ^ 2) = 10 * Real.sqrt 10001 :=
          (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
            rw [mul_pow, Real.sq_sqrt (by norm_num), hBsq]; norm_num
        have hu : (![10 / Real.sqrt 10001, 1 / (1000 * Real.sqrt 10001)] : Fin 2 → ℝ) =
            ![(1000 : ℝ) / (10 * Real.sqrt (10 ^ 2 + 1000 ^ 2)),
              10 / (1000 * Real.sqrt (10 ^ 2 + 1000 ^ 2))] := by
          ext i; fin_cases i <;> dsimp <;> rw [hr1] <;> field_simp [hB.ne']; norm_num
        rwa [hu])
  have hsum : ∑ i : Fin 5, z i = Real.sqrt 409 / 60 + Real.sqrt 10001 / 1000 := by
    have h1 : 20 / (3 * Real.sqrt 409) + 3 / (20 * Real.sqrt 409) = Real.sqrt 409 / 60 := by
      field_simp [hA.ne']; linarith [hAsq]
    have h2 : 10 / Real.sqrt 10001 + 1 / (1000 * Real.sqrt 10001) = Real.sqrt 10001 / 1000 := by
      field_simp [hB.ne']; linarith [hBsq]
    rw [Fin.sum_univ_five]; dsimp [z]; linarith
  have hdist : ncDistanceReal (pathDiracMatrix 6 d) 0 5 =
      Real.sqrt 409 / 60 + Real.sqrt 10001 / 1000 :=
    ncDistanceReal_eq_of_isViable_of_bound (n := 6) (by omega) hd hv hsum fun w _ hwT ↦ by
      have hcond : (Real.sqrt 409 * Real.sqrt 10001 / 30000) ^ 2 ≤
          (Real.sqrt 409 / 60) * (Real.sqrt 10001 / 1000) := by
        rw [div_pow, mul_pow, hAsq, hBsq]
        have hle : Real.sqrt 409 * Real.sqrt 10001 ≤ 15000 :=
          (sq_le_sq₀ (by positivity) (by norm_num)).mp <| by rw [mul_pow, hAsq, hBsq]; norm_num
        have := mul_le_mul_of_nonneg_left hle
          (show (0 : ℝ) ≤ Real.sqrt 409 * Real.sqrt 10001 by positivity)
        have hsq : (Real.sqrt 409 * Real.sqrt 10001) ^ 2 = 409 * 10001 := by
          rw [mul_pow, hAsq, hBsq]
        linarith
      have hdual := two_block_dual_bound hwT
        (u₁ := ![20 / Real.sqrt 409, 3 / Real.sqrt 409, 0]) (u₂ := ![0, 0, 1])
        (v₁ := ![1, 0, 0]) (v₂ := ![0, 100 / Real.sqrt 10001, 1 / Real.sqrt 10001])
        (by rw [dot3_eq]; field_simp [hA.ne']; linarith [hAsq]) (by rw [dot3_eq]; norm_num)
        (by rw [dot3_eq]; ring) (by rw [dot3_eq]; norm_num)
        (by rw [dot3_eq]; field_simp [hB.ne']; linarith [hBsq]) (by rw [dot3_eq]; ring)
        (α₁ := Real.sqrt 409 / 60) (α₂ := Real.sqrt 10001 / 1000)
        (c := Real.sqrt 409 * Real.sqrt 10001 / 30000) (by positivity) hcond
      have heval : (Real.sqrt 409 / 60) * ((![20 / Real.sqrt 409, 3 / Real.sqrt 409, 0] :
              Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 6 d w *ᵥ ![1, 0, 0])) +
          (Real.sqrt 10001 / 1000) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![0, 100 / Real.sqrt 10001, 1 / Real.sqrt 10001])) +
          (Real.sqrt 409 * Real.sqrt 10001 / 30000) *
            ((![20 / Real.sqrt 409, 3 / Real.sqrt 409, 0] : Fin 3 → ℝ) ⬝ᵥ
              (pathTMatrix 6 d w *ᵥ ![0, 100 / Real.sqrt 10001, 1 / Real.sqrt 10001])) +
          (Real.sqrt 409 * Real.sqrt 10001 / 30000) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![1, 0, 0])) = ∑ i : Fin 5, w i := by
        rw [dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6,
          Fin.sum_univ_five]; dsimp [d]; field_simp [hA.ne', hB.ne']; ring
      linarith
  have hcz : canonicalPathZ (n := 6) d =
      ![Real.sqrt (4127 / 187) / 25, 79732 / (225 * Real.sqrt 771749),
        -31558513 / (90000 * Real.sqrt 771749), 33428513 / (90000 * Real.sqrt 771749),
        Real.sqrt (187 / 4127) / 90000] := by
    have hP : (0 : ℝ) < Real.sqrt 771749 := Real.sqrt_pos.mpr (by norm_num)
    have hPsq : Real.sqrt 771749 ^ 2 = 771749 := Real.sq_sqrt (by norm_num)
    have hMN : Real.sqrt (260001 / 250000) / Real.sqrt (1309 / 400) =
        3 * Real.sqrt (4127 / 187) / 25 := (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
    have hNM : Real.sqrt (1309 / 400) / Real.sqrt (260001 / 250000) =
        25 * Real.sqrt (187 / 4127) / 3 := (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; norm_num
    have hq1 : Real.sqrt (4127 / 187) = 4127 / Real.sqrt 771749 := (sq_eq_sq₀ (by positivity)
      (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), hPsq]; norm_num)
    have hq2 : Real.sqrt (187 / 4127) = 187 / Real.sqrt 771749 := (sq_eq_sq₀ (by positivity)
      (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), hPsq]; norm_num)
    exact (canonicalPathZ_6_of_eval hd (M := Real.sqrt (1309 / 400))
      (N := Real.sqrt (260001 / 250000)) (by positivity) (by positivity)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num [d])
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num [d])
      (by dsimp [d]; rw [hMN]; ring)
      (by dsimp [d]; rw [hMN, hq1]; field_simp [hP.ne']; norm_num)
      (by dsimp [d]; rw [hMN, hq1, hq2]; field_simp [hP.ne']; norm_num)
      (by dsimp [d]; rw [hNM, hq1, hq2]; field_simp [hP.ne']; norm_num)
      (by dsimp [d]; rw [hNM, hq2]; field_simp [hP.ne']; norm_num)
      (by dsimp [d]; rw [hNM]; ring)).symm
  exact ⟨hv, hsum, hdist, hcz, by
    rw [hcz]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩

/-- **Example `\ref{ex:6}` (d)**: for `d = (1, 3, 2, 1, 1)`, the maximum `1 + √(5 / 2)` is
attained at `(1, 0, 1/√10, 3/(2√10), √(5/2)/2)`, while `canonicalPathZ d` is negative at indices
1 and 3. -/
theorem example_6path_d :
    let d : Fin 5 → ℝ := ![1, 3, 2, 1, 1]
    let z : Fin 5 → ℝ := ![1, 0, 1 / Real.sqrt 10, 3 / (2 * Real.sqrt 10), Real.sqrt (5 / 2) / 2]
    IsViable (n := 6) d z ∧ ∑ i, z i = 1 + Real.sqrt (5 / 2) ∧
      ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 1 + Real.sqrt (5 / 2) ∧
      canonicalPathZ (n := 6) d =
        ![3 * Real.sqrt (11 / 7) / 2, -71 / (6 * Real.sqrt 77), 41 / (3 * Real.sqrt 77),
          -19 / (6 * Real.sqrt 77), 3 * Real.sqrt (7 / 11) / 2] ∧
      canonicalPathZ (n := 6) d 1 < 0 ∧ canonicalPathZ (n := 6) d 3 < 0 := by
  dsimp only; let d : Fin 5 → ℝ := ![1, 3, 2, 1, 1]
  let z : Fin 5 → ℝ := ![1, 0, 1 / Real.sqrt 10, 3 / (2 * Real.sqrt 10), Real.sqrt (5 / 2) / 2]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have h10 : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h52 : Real.sqrt (5 / 2) = Real.sqrt 10 / 2 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h10sq]; norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10eq : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hv : IsViable (n := 6) d z := isViable_of_single_zero (n := 6) (k := 1) (m₁ := 2) (m₂ := 4)
    (by omega) (by omega) rfl rfl (f₁ := ![1]) (u₁ := ![1]) (f₂ := ![2, 1, 1])
    (u₂ := ![1 / Real.sqrt 10, 3 / (2 * Real.sqrt 10), Real.sqrt (5 / 2) / 2]) rfl
    (fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | (dsimp [z]; positivity))
    (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
    (by simpa using pathTMatrix_2_sys_of_pos (f := ![1]) (fun i ↦ by fin_cases i; norm_num))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have hf : ∀ i : Fin 3, 0 < (![2, 1, 1] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
        have hM4 : ‖WithLp.toLp 2 (pathMu 4 ![2, 1, 1])‖ = Real.sqrt 5 :=
          (sq_eq_sq₀ (norm_nonneg _) h5.le).mp <| by rw [norm_pathMu_4_sq, h5sq]; norm_num
        have hN4 : ‖WithLp.toLp 2 (pathNu 4 ![2, 1, 1])‖ = Real.sqrt 2 :=
          (sq_eq_sq₀ (norm_nonneg _) h2.le).mp <| by rw [norm_pathNu_4_sq, h2sq]; norm_num
        have h4 := cor_4path_case_b hf (by rw [hM4, hN4]; exact Real.sqrt_le_sqrt (by norm_num))
        have hu : (![1 / Real.sqrt 10, 3 / (2 * Real.sqrt 10), Real.sqrt (5 / 2) / 2] :
            Fin 3 → ℝ) = canonicalPathZ (n := 4) ![2, 1, 1] := by
          rw [← h4.1]; ext i; fin_cases i <;> dsimp <;> rw [hM4, hN4]
          · rw [← h10eq]; field_simp [h5.ne', h2.ne']; rw [h2sq]
          · rw [← h10eq]; field_simp [h5.ne', h2.ne']; rw [h5sq, h2sq]; norm_num
          · rw [h52, ← h10eq]; field_simp [h5.ne', h2.ne']; rw [h2sq]; norm_num
        rw [hu]; exact canonicalPathZ_solves_system (n := 4) (by omega) hf)
  have hsum : ∑ i : Fin 5, z i = 1 + Real.sqrt (5 / 2) := by
    rw [Fin.sum_univ_five]; dsimp [z]; rw [h52]; field_simp [h10.ne']; linarith [h10sq]
  have hdist : ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 1 + Real.sqrt (5 / 2) :=
    ncDistanceReal_eq_of_isViable_of_bound (n := 6) (by omega) hd hv hsum fun w _ hwT ↦ by
      have hcond : (Real.sqrt 5 / 3) ^ 2 ≤ 1 * Real.sqrt (5 / 2) := by
        rw [div_pow, h5sq, one_mul]
        exact (sq_le_sq₀ (by norm_num) (by positivity)).mp <| by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hdual := two_block_dual_bound hwT
        (u₁ := ![1, 0, 0]) (u₂ := ![0, 1 / Real.sqrt 5, 2 / Real.sqrt 5])
        (v₁ := ![1, 0, 0]) (v₂ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2])
        (by rw [dot3_eq]; norm_num) (by rw [dot3_eq]; field_simp [h5.ne']; linarith [h5sq])
        (by rw [dot3_eq]; ring) (by rw [dot3_eq]; norm_num)
        (by rw [dot3_eq]; field_simp [h2.ne']; linarith [h2sq]) (by rw [dot3_eq]; ring)
        (α₁ := 1) (α₂ := Real.sqrt (5 / 2)) (c := Real.sqrt 5 / 3) one_pos hcond
      have h52' : Real.sqrt (5 / 2) = Real.sqrt 5 / Real.sqrt 2 := Real.sqrt_div (by norm_num) 2
      have heval : 1 * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 6 d w *ᵥ ![1, 0, 0])) +
          Real.sqrt (5 / 2) * ((![0, 1 / Real.sqrt 5, 2 / Real.sqrt 5] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2])) +
          (Real.sqrt 5 / 3) * ((![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2])) +
          (Real.sqrt 5 / 3) * ((![0, 1 / Real.sqrt 5, 2 / Real.sqrt 5] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![1, 0, 0])) = ∑ i : Fin 5, w i := by
        rw [dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6,
          Fin.sum_univ_five, h52']; dsimp [d]; field_simp [h5.ne', h2.ne']; rw [h2sq]; ring
      linarith
  refine ⟨hv, hsum, hdist, canonicalPathZ_6_d_aux, ?_, ?_⟩ <;>
    · rw [canonicalPathZ_6_d_aux]; dsimp; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- **Example `\ref{ex:6}` (e)**: for `d = (1, 1, 2, 3, 1)`, the maximum `1 + √(5 / 2)` is
attained at `(√(5/2)/2, 3/(2√10), 1/√10, 0, 1)`, while `canonicalPathZ d` is negative at indices
1 and 3. -/
theorem example_6path_e :
    let d : Fin 5 → ℝ := ![1, 1, 2, 3, 1]
    let z : Fin 5 → ℝ := ![Real.sqrt (5 / 2) / 2, 3 / (2 * Real.sqrt 10), 1 / Real.sqrt 10, 0, 1]
    IsViable (n := 6) d z ∧ ∑ i, z i = 1 + Real.sqrt (5 / 2) ∧
      ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 1 + Real.sqrt (5 / 2) ∧
      canonicalPathZ (n := 6) d =
        ![3 * Real.sqrt (7 / 11) / 2, -19 / (6 * Real.sqrt 77), 41 / (3 * Real.sqrt 77),
          -71 / (6 * Real.sqrt 77), 3 * Real.sqrt (11 / 7) / 2] ∧
      canonicalPathZ (n := 6) d 1 < 0 ∧ canonicalPathZ (n := 6) d 3 < 0 := by
  dsimp only; let d : Fin 5 → ℝ := ![1, 1, 2, 3, 1]
  let z : Fin 5 → ℝ := ![Real.sqrt (5 / 2) / 2, 3 / (2 * Real.sqrt 10), 1 / Real.sqrt 10, 0, 1]
  have hd : ∀ i : Fin 5, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have h10 : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h52 : Real.sqrt (5 / 2) = Real.sqrt 10 / 2 := (sq_eq_sq₀ (by positivity)
    (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h10sq]; norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10eq : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hv : IsViable (n := 6) d z := isViable_of_single_zero (n := 6) (k := 3) (m₁ := 4) (m₂ := 2)
    (by omega) (by omega) rfl rfl (f₁ := ![1, 1, 2])
    (u₁ := ![Real.sqrt (5 / 2) / 2, 3 / (2 * Real.sqrt 10), 1 / Real.sqrt 10])
    (f₂ := ![1]) (u₂ := ![1]) rfl
    (fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | (dsimp [z]; positivity))
    (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (by have hf : ∀ i : Fin 3, 0 < (![1, 1, 2] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
        have hM4 : ‖WithLp.toLp 2 (pathMu 4 ![1, 1, 2])‖ = Real.sqrt 2 :=
          (sq_eq_sq₀ (norm_nonneg _) h2.le).mp <| by rw [norm_pathMu_4_sq, h2sq]; norm_num
        have hN4 : ‖WithLp.toLp 2 (pathNu 4 ![1, 1, 2])‖ = Real.sqrt (5 / 4) :=
          (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
            rw [norm_pathNu_4_sq, Real.sq_sqrt (by norm_num)]; norm_num
        have h54 : Real.sqrt (5 / 4) = Real.sqrt 5 / 2 := (sq_eq_sq₀ (by positivity)
          (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by norm_num), h5sq]; norm_num)
        have h4 := cor_4path_case_b hf (by rw [hM4, hN4]; exact Real.sqrt_le_sqrt (by norm_num))
        have hu : (![Real.sqrt (5 / 2) / 2, 3 / (2 * Real.sqrt 10), 1 / Real.sqrt 10] :
            Fin 3 → ℝ) = canonicalPathZ (n := 4) ![1, 1, 2] := by
          rw [← h4.1]; ext i; fin_cases i <;> dsimp <;> rw [hM4, hN4, h54]
          · rw [h52, ← h10eq]; field_simp [h5.ne', h2.ne']; rw [h2sq]
          · rw [← h10eq]; field_simp [h5.ne', h2.ne']; rw [h5sq, h2sq]; norm_num
          · rw [← h10eq]; field_simp [h5.ne', h2.ne']; rw [h5sq, h2sq]; norm_num
        rw [hu]; exact canonicalPathZ_solves_system (n := 4) (by omega) hf)
    (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
    (by simpa using pathTMatrix_2_sys_of_pos (f := ![1]) (fun i ↦ by fin_cases i; norm_num))
  have hsum : ∑ i : Fin 5, z i = 1 + Real.sqrt (5 / 2) := by
    rw [Fin.sum_univ_five]; dsimp [z]; rw [h52]; field_simp [h10.ne']; linarith [h10sq]
  have hdist : ncDistanceReal (pathDiracMatrix 6 d) 0 5 = 1 + Real.sqrt (5 / 2) :=
    ncDistanceReal_eq_of_isViable_of_bound (n := 6) (by omega) hd hv hsum fun w _ hwT ↦ by
      have hcond : (Real.sqrt 5 / 3) ^ 2 ≤ Real.sqrt (5 / 2) * 1 := by
        rw [div_pow, h5sq, mul_one]
        exact (sq_le_sq₀ (by norm_num) (by positivity)).mp <| by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hdual := two_block_dual_bound hwT
        (u₁ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]) (u₂ := ![0, 0, 1])
        (v₁ := ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0]) (v₂ := ![0, 0, 1])
        (by rw [dot3_eq]; field_simp [h2.ne']; linarith [h2sq]) (by rw [dot3_eq]; norm_num)
        (by rw [dot3_eq]; ring) (by rw [dot3_eq]; field_simp [h5.ne']; linarith [h5sq])
        (by rw [dot3_eq]; norm_num) (by rw [dot3_eq]; ring)
        (α₁ := Real.sqrt (5 / 2)) (α₂ := 1) (c := Real.sqrt 5 / 3) (by positivity) hcond
      have h52' : Real.sqrt (5 / 2) = Real.sqrt 5 / Real.sqrt 2 := Real.sqrt_div (by norm_num) 2
      have heval : Real.sqrt (5 / 2) * ((![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0])) +
          1 * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (pathTMatrix 6 d w *ᵥ ![0, 0, 1])) +
          (Real.sqrt 5 / 3) * ((![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![0, 0, 1])) +
          (Real.sqrt 5 / 3) * ((![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
            (pathTMatrix 6 d w *ᵥ ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0])) =
          ∑ i : Fin 5, w i := by
        rw [dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6, dot_pathTMatrix_6,
          Fin.sum_univ_five, h52']; dsimp [d]; field_simp [h5.ne', h2.ne']; rw [h2sq]; ring
      linarith
  refine ⟨hv, hsum, hdist, canonicalPathZ_6_e_aux, ?_, ?_⟩ <;>
    · rw [canonicalPathZ_6_e_aux]; dsimp; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

end LengthSix

end Papers.arxiv_2409_04146
