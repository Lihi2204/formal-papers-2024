module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Emelianenko, Guy B. Oldaker IV, "On the
   Optimality of CVOD-based Column Selection", arXiv:2403.00121v2,
   https://arxiv.org/abs/2403.00121v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2403_00121.Algorithms

import Papers.arxiv_2403_00121.FrobeniusSVD
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Preliminaries for Partitioned CSSP Error Analysis

Formalization of Section 4 (partition-agnostic ID and CUR bounds) and Section 4.1 (subspace
distance, projector perturbation, and full-column-rank analysis of `\mathsf{PartitionedCSSP}`) of
`arXiv:2403.00121`:

- `golub_subspace_distance_of_compl`, `golub_subspace_distance`, and `golub_paper_counterexample`:
  orthogonal projector distance identity `‖W₁ W₁ᵀ - Z₁ Z₁ᵀ‖_F = √2 ‖W₁ᵀ Z₂‖_F` and
  `‖W₁ᵀ Z₂‖_F = ‖Z₁ᵀ W₂‖_F`, together with a concrete `2 × 2` counterexample refuting the missing
  `√2` factor in Theorem 2.
- `proj_sub_pinv_frobenius_norm_le`, `frobenius_norm_one_sub_mul_pinv_le_of_isTopLeftSingularBasis`,
  and `bound_paper_counterexample`: Frobenius subspace distance bound between top-`r` left singular
  vectors and selected columns `‖U_r U_rᵀ - C C⁺‖_F ≤ √2 ‖A - A_r‖_F ‖C⁺‖_2`, plus the sharp
  factor-`1` local projector bound used in Theorem 3 and a `2 × 2` counterexample
  refuting the missing `√2` in Lemma 2.
- `partitionedCSSP_rank_eq` and `independent_paper_counterexample`: full column rank of
  `\mathsf{PartitionedCSSP}` under projected block rank sufficiency `d_{σ(s)} ≤ rank(\tilde{V}_s)`,
  together with a `5 × 9` counterexample showing failure when `rank(\tilde{V}_s) < d_{σ(s)}`.
- `lemma2` and `cur_error_bound`: partition-agnostic ID and CUR reconstruction error bounds
  (Lemma 1 and Theorem 1 of Section 4).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_00121

/-! ### Orthogonal Subspace Distance (Theorem 2) -/

section GolubSubspaceDistance

open scoped Matrix.Norms.Frobenius

/-- Cross-block Frobenius norm identity for complementary orthonormal bases:
`‖W₁ᵀ * Z₂‖ ^ 2 = k - ‖W₁ᵀ * Z₁‖ ^ 2` and `‖W₁ᵀ * Z₂‖ = ‖Z₁ᵀ * W₂‖`. -/
theorem golub_compl_transpose_mul_norm_sq {n k : ℕ}
    {W₁ Z₁ : Matrix (Fin n) (Fin k) ℝ}
    {W₂ Z₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hW₁ : W₁.IsOrthonormalCols) (hW_sum : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1)
    (hZ₁ : Z₁.IsOrthonormalCols) (hZ_sum : Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ = 1) :
    ‖W₁ᵀ * Z₂‖ ^ 2 = (k : ℝ) - ‖W₁ᵀ * Z₁‖ ^ 2 ∧
    ‖W₁ᵀ * Z₂‖ = ‖Z₁ᵀ * W₂‖ := by
  have haux : ∀ {A₁ B₁ : Matrix (Fin n) (Fin k) ℝ}
      {B₂ : Matrix (Fin n) (Fin (n - k)) ℝ},
      A₁.IsOrthonormalCols → B₁ * B₁ᵀ + B₂ * B₂ᵀ = 1 →
      ‖A₁ᵀ * B₂‖ ^ 2 = (k : ℝ) - ‖A₁ᵀ * B₁‖ ^ 2 := by
    intro A₁ B₁ B₂ hA₁ hB_sum
    have hA₁_mul : A₁ᵀ * A₁ = 1 := Matrix.isOrthonormalCols_iff.mp hA₁
    have hB₂_eq : B₂ * B₂ᵀ = 1 - B₁ * B₁ᵀ := eq_sub_of_add_eq' hB_sum
    calc ‖A₁ᵀ * B₂‖ ^ 2
        = ((A₁ᵀ * B₂)ᵀ * (A₁ᵀ * B₂)).trace := frobenius_norm_sq_eq_trace _
      _ = (B₂ᵀ * A₁ * (A₁ᵀ * B₂)).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = ((A₁ᵀ * B₂) * (B₂ᵀ * A₁)).trace := Matrix.trace_mul_comm _ _
      _ = (A₁ᵀ * (B₂ * B₂ᵀ) * A₁).trace := by simp only [Matrix.mul_assoc]
      _ = (A₁ᵀ * (1 - B₁ * B₁ᵀ) * A₁).trace := by rw [hB₂_eq]
      _ = (A₁ᵀ * A₁ - (A₁ᵀ * B₁) * (A₁ᵀ * B₁)ᵀ).trace := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
          rfl
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).trace - ((A₁ᵀ * B₁) * (A₁ᵀ * B₁)ᵀ).trace := by
          rw [hA₁_mul, Matrix.trace_sub]
      _ = (k : ℝ) - ‖A₁ᵀ * B₁‖ ^ 2 := by
          rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm,
            ← frobenius_norm_sq_eq_trace]
  have h1 := haux hW₁ hZ_sum
  have h2 := haux hZ₁ hW_sum
  have hsym : ‖Z₁ᵀ * W₁‖ = ‖W₁ᵀ * Z₁‖ := by
    rw [← Matrix.frobenius_norm_transpose (W₁ᵀ * Z₁), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine ⟨h1, ?_⟩
  have hsq_eq : ‖W₁ᵀ * Z₂‖ ^ 2 = ‖Z₁ᵀ * W₂‖ ^ 2 := by rw [h1, h2, hsym]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

/-- Repaired Theorem 2 (complementary-block form): for complementary orthonormal
bases `W = [W₁ | W₂]` and `Z = [Z₁ | Z₂]`,
`‖W₁ W₁ᵀ - Z₁ Z₁ᵀ‖_F = √2 ‖W₁ᵀ Z₂‖_F` and `‖W₁ᵀ Z₂‖_F = ‖Z₁ᵀ W₂‖_F`. -/
theorem golub_subspace_distance_of_compl {n k : ℕ}
    {W₁ Z₁ : Matrix (Fin n) (Fin k) ℝ}
    {W₂ Z₂ : Matrix (Fin n) (Fin (n - k)) ℝ}
    (hW₁ : W₁.IsOrthonormalCols) (hW_sum : W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1)
    (hZ₁ : Z₁.IsOrthonormalCols) (hZ_sum : Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ = 1) :
    ‖W₁ * W₁ᵀ - Z₁ * Z₁ᵀ‖ = Real.sqrt 2 * ‖W₁ᵀ * Z₂‖ ∧
    ‖W₁ᵀ * Z₂‖ = ‖Z₁ᵀ * W₂‖ := by
  obtain ⟨h1, hcross⟩ := golub_compl_transpose_mul_norm_sq hW₁ hW_sum hZ₁ hZ_sum
  have hW₁_mul : W₁ᵀ * W₁ = 1 := Matrix.isOrthonormalCols_iff.mp hW₁
  have hZ₁_mul : Z₁ᵀ * Z₁ = 1 := Matrix.isOrthonormalCols_iff.mp hZ₁
  set P : Matrix (Fin n) (Fin n) ℝ := W₁ * W₁ᵀ
  set Q : Matrix (Fin n) (Fin n) ℝ := Z₁ * Z₁ᵀ
  have hPT : Pᵀ = P := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQT : Qᵀ = Q := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPP : P * P = P := by
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc W₁ᵀ W₁ W₁ᵀ, hW₁_mul, Matrix.one_mul]
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc Z₁ᵀ Z₁ Z₁ᵀ, hZ₁_mul, Matrix.one_mul]
  have hPtr : P.trace = k := by
    rw [Matrix.trace_mul_comm, hW₁_mul, Matrix.trace_one, Fintype.card_fin]
  have hQtr : Q.trace = k := by
    rw [Matrix.trace_mul_comm, hZ₁_mul, Matrix.trace_one, Fintype.card_fin]
  have hPQtr : (P * Q).trace = ‖W₁ᵀ * Z₁‖ ^ 2 := by
    calc (P * Q).trace
        = (W₁ * ((W₁ᵀ * Z₁) * Z₁ᵀ)).trace := by simp only [P, Q, Matrix.mul_assoc]
      _ = (((W₁ᵀ * Z₁) * Z₁ᵀ) * W₁).trace := Matrix.trace_mul_comm _ _
      _ = ((W₁ᵀ * Z₁) * (W₁ᵀ * Z₁)ᵀ).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ‖W₁ᵀ * Z₁‖ ^ 2 := by
          rw [Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace]
  have hQPtr : (Q * P).trace = ‖W₁ᵀ * Z₁‖ ^ 2 := by
    rw [Matrix.trace_mul_comm, hPQtr]
  have hsq : ‖P - Q‖ ^ 2 = 2 * ‖W₁ᵀ * Z₂‖ ^ 2 := by
    have hexp : (P - Q) * (P - Q) = P - P * Q - Q * P + Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hQQ]
      abel
    calc ‖P - Q‖ ^ 2
        = ((P - Q)ᵀ * (P - Q)).trace := frobenius_norm_sq_eq_trace _
      _ = ((P - Q) * (P - Q)).trace := by rw [Matrix.transpose_sub, hPT, hQT]
      _ = (P - P * Q - Q * P + Q).trace := by rw [hexp]
      _ = P.trace - (P * Q).trace - (Q * P).trace + Q.trace := by
          rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
      _ = (k : ℝ) - ‖W₁ᵀ * Z₁‖ ^ 2 - ‖W₁ᵀ * Z₁‖ ^ 2 + (k : ℝ) := by
          rw [hPtr, hQtr, hPQtr, hQPtr]
      _ = 2 * ((k : ℝ) - ‖W₁ᵀ * Z₁‖ ^ 2) := by ring
      _ = 2 * ‖W₁ᵀ * Z₂‖ ^ 2 := by rw [h1]
  have hsqrt : ‖P - Q‖ = Real.sqrt 2 * ‖W₁ᵀ * Z₂‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (P - Q)), hsq, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq (norm_nonneg (W₁ᵀ * Z₂))]
  exact ⟨hsqrt, hcross⟩

private lemma orthogonalGroup_split_compl {n k : ℕ} (hk : k ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let W₁ := W.submatrix id (Fin.castLE hk)
    let W₂ := W.submatrix id (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd k)
    W₁.IsOrthonormalCols ∧ W₂.IsOrthonormalCols ∧ W₁ * W₁ᵀ + W₂ * W₂ᵀ = 1 := by
  intro W₁ W₂
  have hWWt : W * Wᵀ = 1 := by
    ext i j
    simpa [Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hW.right i) j
  have hWtW : Wᵀ * W = 1 := by
    ext i j
    simpa [Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hW.left i) j
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hij := congrFun (congrFun hWtW (Fin.castLE hk i)) (Fin.castLE hk j)
    simpa [W₁, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij
  · rw [Matrix.isOrthonormalCols_iff]
    ext i j
    let idx₁ : Fin n := (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd k) i
    let idx₂ : Fin n := (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd k) j
    have hij := congrFun (congrFun hWtW idx₁) idx₂
    have hinj : idx₁ = idx₂ ↔ i = j := by
      simp only [idx₁, idx₂, Function.comp_apply, Equiv.apply_eq_iff_eq]
      exact ⟨fun h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)), fun h ↦ by subst h; rfl⟩
    simpa [W₂, idx₁, idx₂, Matrix.mul_apply, Matrix.one_apply, hinj] using hij
  · ext a b
    have hab := congrFun (congrFun hWWt a) b
    have hsplit := Fin.sum_univ_add
      (fun c : Fin (k + (n - k)) ↦
        W a (finCongr (Nat.add_sub_cancel' hk) c) * W b (finCongr (Nat.add_sub_cancel' hk) c))
    have hsum_n : ∑ c : Fin n, W a c * W b c =
        ∑ c : Fin (k + (n - k)),
          W a (finCongr (Nat.add_sub_cancel' hk) c) *
            W b (finCongr (Nat.add_sub_cancel' hk) c) := by
      symm
      exact Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hk))
        (fun c : Fin n ↦ W a c * W b c)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hab
    rw [hsum_n, hsplit] at hab
    simp only [Matrix.add_apply, Matrix.mul_apply, W₁, W₂, Matrix.submatrix_apply, id_eq,
      Matrix.transpose_apply, Function.comp_apply]
    convert hab using 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl

/-- Repaired Theorem 2 for orthogonal matrices `W = [W₁ | W₂]` and `Z = [Z₁ | Z₂]`
in `Matrix.orthogonalGroup (Fin n) ℝ`:
`‖W₁ W₁ᵀ - Z₁ Z₁ᵀ‖_F = √2 ‖W₁ᵀ Z₂‖_F` and `‖W₁ᵀ Z₂‖_F = ‖Z₁ᵀ W₂‖_F`. -/
theorem golub_subspace_distance {n k : ℕ} (hk : k ≤ n)
    {W Z : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let W₁ := W.submatrix id (Fin.castLE hk)
    let W₂ := W.submatrix id (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd k)
    let Z₁ := Z.submatrix id (Fin.castLE hk)
    let Z₂ := Z.submatrix id (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd k)
    ‖W₁ * W₁ᵀ - Z₁ * Z₁ᵀ‖ = Real.sqrt 2 * ‖W₁ᵀ * Z₂‖ ∧
    ‖W₁ᵀ * Z₂‖ = ‖Z₁ᵀ * W₂‖ := by
  obtain ⟨hW₁, _, hWsum⟩ := orthogonalGroup_split_compl hk hW
  obtain ⟨hZ₁, _, hZsum⟩ := orthogonalGroup_split_compl hk hZ
  exact golub_subspace_distance_of_compl hW₁ hWsum hZ₁ hZsum

/-- Counterexample refuting the literal statement of Theorem 2 (`main.tex` lines
444–449): for `W = I₂` and the swap permutation matrix `Z` in `Matrix.orthogonalGroup (Fin 2) ℝ`
with `k = 1`, `‖W₁ W₁ᵀ - Z₁ Z₁ᵀ‖_F = √2 ≠ 1 = ‖W₁ᵀ Z₂‖_F`. -/
theorem golub_paper_counterexample :
    ∃ (W Z : Matrix (Fin 2) (Fin 2) ℝ),
      W ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Z ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      let hk : 1 ≤ 2 := by decide
      let W₁ := W.submatrix id (Fin.castLE hk)
      let Z₁ := Z.submatrix id (Fin.castLE hk)
      let Z₂ := Z.submatrix id (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd 1)
      ‖W₁ * W₁ᵀ - Z₁ * Z₁ᵀ‖ ≠ ‖W₁ᵀ * Z₂‖ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hW_eq : W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hZ : Z ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    refine ⟨?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Z, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨W, Z, hW_eq ▸ Submonoid.one_mem _, hZ, ?_⟩
  · intro hk W₁ Z₁ Z₂
    have h1 : ‖W₁ * W₁ᵀ - Z₁ * Z₁ᵀ‖ = Real.sqrt 2 := by
      have hsq : ‖W₁ * W₁ᵀ - Z₁ * Z₁ᵀ‖ ^ 2 = 2 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        dsimp only [W, Z, W₁, Z₁]
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.mul_apply,
          Matrix.sub_apply, Matrix.of_apply, Fin.sum_univ_two, id_eq]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have h2 : ‖W₁ᵀ * Z₂‖ = 1 := by
      have hsq : ‖W₁ᵀ * Z₂‖ ^ 2 = 1 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        let j₀ : Fin (2 - 1) := ⟨0, by decide⟩
        have hj0 : (Finset.univ : Finset (Fin (2 - 1))) = {j₀} := by
          ext x; fin_cases x; simp [j₀]
        have hc1 : (finCongr (Nat.add_sub_cancel' hk) ∘ Fin.natAdd 1) j₀ = (1 : Fin 2) := by
          decide
        dsimp only [W, Z, W₁, Z₂]
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.mul_apply,
          Matrix.of_apply, id_eq, hj0, Finset.sum_singleton, Fin.sum_univ_two, hc1]
        norm_num
        decide
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    rw [h1, h2]
    intro hsqrt2
    have hsq := congrArg (· ^ 2) hsqrt2
    norm_num at hsq

end GolubSubspaceDistance

/-! ### Projector Perturbation Bound (Lemma 2) -/

section SubspaceApproximationBound

open scoped Matrix.Norms.Frobenius

private lemma injective_of_submatrix_rank_eq {m d : ℕ} {p : Type*}
    (V : Matrix (Fin m) p ℝ) {sel : Fin d → p}
    (hCrank : (V.submatrix id sel).rank = d) :
    Function.Injective sel := by
  classical
  by_contra hinj
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
  have himg_eq : Finset.univ.image sel = (Finset.univ.erase b).image sel := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      rcases eq_or_ne x b with rfl | hxb
      · exact ⟨a, Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩, hab_eq⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩, rfl⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  let S := Finset.univ.image sel
  have hS_lt : S.card < d := by
    dsimp only [S]
    rw [himg_eq]
    have hle : ((Finset.univ.erase b).image sel).card ≤ (Finset.univ.erase b).card :=
      Finset.card_image_le
    have herase : (Finset.univ.erase b).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    have hb_pos : 0 < d := b.pos
    omega
  let V_S : Matrix (Fin m) S ℝ := V.submatrix id Subtype.val
  let M : Matrix S (Fin d) ℝ := Matrix.of fun s j ↦ if sel j = s.1 then 1 else 0
  have hfac : V.submatrix id sel = V_S * M := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, V_S, M]
    rw [Finset.sum_eq_single ⟨sel j, Finset.mem_image_of_mem sel (Finset.mem_univ j)⟩]
    · simp
    · intro s _ hs
      have hne : sel j ≠ s.1 := fun h ↦ hs (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrank_le : (V.submatrix id sel).rank ≤ S.card := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right V_S M).trans
      ((M.rank_le_card_height).trans_eq (Fintype.card_coe S))
  omega

private lemma frobenius_norm_compl_mul_pinv_le {m d : ℕ} {p : Type*} [Fintype p]
    (V : Matrix (Fin m) p ℝ)
    {Uhat : Matrix (Fin m) (Fin d) ℝ}
    {Uhat_perp : Matrix (Fin m) (Fin (m - d)) ℝ}
    (hUp_orth : Uhat_perp.IsOrthonormalCols)
    (hU_sum : Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ = 1)
    {C Q : Matrix (Fin m) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hCcols : ∃ sel : Fin d → p, C = V.submatrix id sel)
    (hCrank : C.rank = d)
    (hQ : Q.IsOrthonormalCols) (hR : IsUnit R.det) (hC_QR : C = Q * R) :
    ‖Uhat_perpᵀ * Q‖ ≤ ‖(1 - Uhat * Uhatᵀ) * V‖ * Matrix.spectralNorm C.pinv := by
  obtain ⟨sel, rfl⟩ := hCcols
  have hsel_inj : Function.Injective sel := injective_of_submatrix_rank_eq V hCrank
  obtain ⟨_, _, hRspec⟩ := pinv_eq_inv_mul_transpose_of_thin_qr hQ hR hC_QR
  have hQ_eq : Q = (V.submatrix id sel) * R⁻¹ := by
    rw [hC_QR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
  have hUp_sub : Uhat_perp * Uhat_perpᵀ = 1 - Uhat * Uhatᵀ := eq_sub_of_add_eq' hU_sum
  calc ‖Uhat_perpᵀ * Q‖
      = ‖(Uhat_perpᵀ * V.submatrix id sel) * R⁻¹‖ := by rw [hQ_eq, Matrix.mul_assoc]
    _ ≤ ‖Uhat_perpᵀ * V.submatrix id sel‖ * Matrix.spectralNorm R⁻¹ :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    _ = ‖Uhat_perp * (Uhat_perpᵀ * V.submatrix id sel)‖ *
          Matrix.spectralNorm (V.submatrix id sel).pinv := by
        rw [hUp_orth.frobenius_norm_mul_left_eq, hRspec]
    _ = ‖((1 - Uhat * Uhatᵀ) * V).submatrix id sel‖ *
          Matrix.spectralNorm (V.submatrix id sel).pinv := by
        rw [← Matrix.mul_assoc, hUp_sub]
        congr 1
    _ ≤ ‖(1 - Uhat * Uhatᵀ) * V‖ * Matrix.spectralNorm (V.submatrix id sel).pinv := by
        exact mul_le_mul_of_nonneg_right
          (frobenius_norm_submatrix_col_le ((1 - Uhat * Uhatᵀ) * V) hsel_inj)
          (Matrix.spectralNorm_nonneg _)

/-- Repaired Lemma 2: for `A : Matrix (Fin m) (Fin n) ℝ` of rank `ρ`, `r < ρ`,
top-`r` left singular basis `U_r`, and full-column-rank `C : Matrix (Fin m) (Fin r) ℝ` built from
columns of `A`,
`‖U_r * U_rᵀ - C * C.pinv‖ ≤ √2 * ‖A - A.truncatedSVD r‖ * Matrix.spectralNorm C.pinv`. -/
theorem proj_sub_pinv_frobenius_norm_le {m n ρ r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr : r < ρ)
    {U_r : Matrix (Fin m) (Fin r) ℝ} (hU : Matrix.IsTopLeftSingularBasis A r U_r)
    {C : Matrix (Fin m) (Fin r) ℝ}
    (hCcols : ∃ sel : Fin r → Fin n, C = A.submatrix id sel)
    (hCrank : C.rank = r) :
    ‖U_r * U_rᵀ - C * C.pinv‖ ≤
      Real.sqrt 2 * ‖A - A.truncatedSVD r‖ * Matrix.spectralNorm C.pinv := by
  have hrm : r ≤ m := by
    have hAm : A.rank ≤ m := by simpa using A.rank_le_card_height
    omega
  obtain ⟨Q, R, hQ_unit, hR_tri, _, hC_QR, hR_pos⟩ :=
    Matrix.exists_thin_qr_factorization hrm C
  have hQ : Q.IsOrthonormalCols := (isOrthonormalCols_iff_isUnitaryCols Q).mpr hQ_unit
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos hCrank j).ne'
  obtain ⟨_, hCCpinv, _⟩ := pinv_eq_inv_mul_transpose_of_thin_qr hQ hR_det hC_QR
  obtain ⟨U_perp, hUp_orth, _, hU_sum⟩ := Matrix.exists_isOrthonormalCols_compl hU.1
  obtain ⟨Q_perp, _, _, hQ_sum⟩ := Matrix.exists_isOrthonormalCols_compl hQ
  obtain ⟨hgolub, hcross_eq⟩ := golub_subspace_distance_of_compl hU.1 hU_sum hQ hQ_sum
  have hcross := frobenius_norm_compl_mul_pinv_le A hUp_orth hU_sum hCcols hCrank hQ hR_det hC_QR
  have hres : ‖(1 - U_r * U_rᵀ) * A‖ = ‖A - A.truncatedSVD r‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (frobenius_norm_one_sub_isTopLeftSingularBasis_sq A (by simpa using hrm) hU)
  have hcross' : ‖U_rᵀ * Q_perp‖ ≤ ‖A - A.truncatedSVD r‖ * Matrix.spectralNorm C.pinv := by
    have hsym : ‖U_rᵀ * Q_perp‖ = ‖U_perpᵀ * Q‖ := by
      rw [hcross_eq, ← Matrix.frobenius_norm_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hsym]
    simpa only [hres] using hcross
  rw [hCCpinv, hgolub, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcross' (Real.sqrt_nonneg 2)

/-- Sharp local projector residual bound (without `√2`) used in Theorem 3:
if `Uhat` is a top-`d` left singular basis of `V` and `C : Matrix (Fin m) (Fin d) ℝ` is a full-rank
submatrix of columns of `V`, then
`‖(1 - C * C.pinv) * V‖ ≤`
`(1 + Matrix.spectralNorm C.pinv * Matrix.spectralNorm V) * ‖(1 - Uhat * Uhatᵀ) * V‖`. -/
theorem frobenius_norm_one_sub_mul_pinv_le_of_isTopLeftSingularBasis {m d : ℕ}
    {p : Type*} [Fintype p] [DecidableEq p]
    (V : Matrix (Fin m) p ℝ) (hdm : d ≤ m)
    {Uhat : Matrix (Fin m) (Fin d) ℝ} (hUhat : Matrix.IsTopLeftSingularBasis V d Uhat)
    {C : Matrix (Fin m) (Fin d) ℝ}
    (hCcols : ∃ sel : Fin d → p, C = V.submatrix id sel)
    (hCrank : C.rank = d) :
    ‖(1 - C * C.pinv) * V‖ ≤
      (1 + Matrix.spectralNorm C.pinv * Matrix.spectralNorm V) *
        ‖(1 - Uhat * Uhatᵀ) * V‖ := by
  obtain ⟨Q, R, hQ_unit, hR_tri, _, hC_QR, hR_pos⟩ :=
    Matrix.exists_thin_qr_factorization hdm C
  have hQ : Q.IsOrthonormalCols := (isOrthonormalCols_iff_isUnitaryCols Q).mpr hQ_unit
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos hCrank j).ne'
  obtain ⟨_, hCCpinv, _⟩ := pinv_eq_inv_mul_transpose_of_thin_qr hQ hR_det hC_QR
  obtain ⟨Uhat_perp, hUp_orth, _, hU_sum⟩ := Matrix.exists_isOrthonormalCols_compl hUhat.1
  obtain ⟨Q_perp, hQp_orth, _, hQ_sum⟩ := Matrix.exists_isOrthonormalCols_compl hQ
  obtain ⟨_, hcross_eq⟩ := golub_subspace_distance_of_compl hUhat.1 hU_sum hQ hQ_sum
  have hcross := frobenius_norm_compl_mul_pinv_le V hUp_orth hU_sum hCcols hCrank hQ hR_det hC_QR
  have hsplit : (1 - C * C.pinv) * V =
      (1 - Q * Qᵀ) * Uhat * (Uhatᵀ * V) +
        (1 - C * C.pinv) * ((1 - Uhat * Uhatᵀ) * V) := by
    rw [hCCpinv]
    calc (1 - Q * Qᵀ) * V
        = (1 - Q * Qᵀ) * ((Uhat * Uhatᵀ + (1 - Uhat * Uhatᵀ)) * V) := by
            rw [add_sub_cancel, Matrix.one_mul]
      _ = (1 - Q * Qᵀ) * (Uhat * Uhatᵀ * V + (1 - Uhat * Uhatᵀ) * V) := by
            rw [Matrix.add_mul]
      _ = (1 - Q * Qᵀ) * Uhat * (Uhatᵀ * V) +
            (1 - Q * Qᵀ) * ((1 - Uhat * Uhatᵀ) * V) := by
            rw [Matrix.mul_add]
            simp only [Matrix.mul_assoc]
  have hterm2 : ‖(1 - C * C.pinv) * ((1 - Uhat * Uhatᵀ) * V)‖ ≤
      ‖(1 - Uhat * Uhatᵀ) * V‖ :=
    frobenius_norm_one_sub_mul_pinv_le C ((1 - Uhat * Uhatᵀ) * V)
  have hQp_sub : 1 - Q * Qᵀ = Q_perp * Q_perpᵀ := (eq_sub_of_add_eq' hQ_sum).symm
  have hU_proj : ‖(1 - Q * Qᵀ) * Uhat‖ = ‖Uhat_perpᵀ * Q‖ := by
    rw [hQp_sub, Matrix.mul_assoc, hQp_orth.frobenius_norm_mul_left_eq,
      ← Matrix.frobenius_norm_transpose (Q_perpᵀ * Uhat), Matrix.transpose_mul,
      Matrix.transpose_transpose, hcross_eq,
      ← Matrix.frobenius_norm_transpose (Qᵀ * Uhat_perp), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hUhat_spec : Matrix.spectralNorm (Uhatᵀ * V) ≤ Matrix.spectralNorm V := by
    calc Matrix.spectralNorm (Uhatᵀ * V)
        ≤ Matrix.spectralNorm Uhatᵀ * Matrix.spectralNorm V := Matrix.spectralNorm_mul_le _ _
      _ = Matrix.spectralNorm Uhat * Matrix.spectralNorm V := by rw [Matrix.spectralNorm_transpose]
      _ ≤ 1 * Matrix.spectralNorm V :=
          mul_le_mul_of_nonneg_right hUhat.1.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm V := one_mul _
  have hterm1 : ‖(1 - Q * Qᵀ) * Uhat * (Uhatᵀ * V)‖ ≤
      Matrix.spectralNorm C.pinv * Matrix.spectralNorm V * ‖(1 - Uhat * Uhatᵀ) * V‖ := by
    calc ‖(1 - Q * Qᵀ) * Uhat * (Uhatᵀ * V)‖
        ≤ ‖(1 - Q * Qᵀ) * Uhat‖ * Matrix.spectralNorm (Uhatᵀ * V) :=
            Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ ≤ ‖Uhat_perpᵀ * Q‖ * Matrix.spectralNorm V := by
            rw [hU_proj]
            exact mul_le_mul_of_nonneg_left hUhat_spec (norm_nonneg _)
      _ ≤ (‖(1 - Uhat * Uhatᵀ) * V‖ * Matrix.spectralNorm C.pinv) * Matrix.spectralNorm V :=
            mul_le_mul_of_nonneg_right hcross (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm C.pinv * Matrix.spectralNorm V * ‖(1 - Uhat * Uhatᵀ) * V‖ := by
            ring
  calc ‖(1 - C * C.pinv) * V‖
      ≤ ‖(1 - Q * Qᵀ) * Uhat * (Uhatᵀ * V)‖ +
          ‖(1 - C * C.pinv) * ((1 - Uhat * Uhatᵀ) * V)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
    _ ≤ Matrix.spectralNorm C.pinv * Matrix.spectralNorm V * ‖(1 - Uhat * Uhatᵀ) * V‖ +
          ‖(1 - Uhat * Uhatᵀ) * V‖ := add_le_add hterm1 hterm2
    _ = (1 + Matrix.spectralNorm C.pinv * Matrix.spectralNorm V) *
          ‖(1 - Uhat * Uhatᵀ) * V‖ := by ring

/-- Counterexample refuting the literal statement of Lemma 2 (`main.tex` lines
489–492): for `A = diag(2, 1)` (`rank = 2`), `r = 1`, `U₁ = e₀`, and `C = e₁` (column 1 of `A`),
`‖U₁ U₁ᵀ - C C⁺‖_F = √2 > 1 = ‖A - A₁‖_F ‖C⁺‖_2`. -/
theorem bound_paper_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (U₁ C : Matrix (Fin 2) (Fin 1) ℝ),
      A.rank = 2 ∧
      Matrix.IsTopLeftSingularBasis A 1 U₁ ∧
      (∃ sel : Fin 1 → Fin 2, C = A.submatrix id sel) ∧
      C.rank = 1 ∧
      ‖A - A.truncatedSVD 1‖ * Matrix.spectralNorm C.pinv < ‖U₁ * U₁ᵀ - C * C.pinv‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (![2, 1] : Fin 2 → ℝ) i else 0
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![1, 0] : Fin 2 → ℝ) i
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ (![0, 1] : Fin 2 → ℝ) i
  have hArank : A.rank = 2 := by
    have hdet : A.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [A]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hCorth : C.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [C, Matrix.mul_apply, Function.swap]
  have hCrank : C.rank = 1 := by
    simpa using hCorth.rank_eq_card
  have hU₁_orth : U₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [U₁, Matrix.mul_apply, Function.swap]
  have hSV0 : A.singularValue 0 = 2 := by
    have h0 : A.singularValue 0 = Matrix.spectralNorm A :=
      Matrix.singularValue_zero_eq_spectralNorm A
    have hle : Matrix.spectralNorm A ≤ 2 := by
      refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hge : 2 ≤ Matrix.spectralNorm A := by
      have hv := Matrix.norm_toEuclideanLin_le_spectralNorm A (EuclideanSpace.single 0 (1 : ℝ))
      have hnorm1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      have hsq2 : ‖A.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = (2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hnorm2 : ‖A.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ = 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq2, Real.sqrt_sq (by norm_num)]
      rw [hnorm1, hnorm2, mul_one] at hv
      exact hv
    exact h0.trans (le_antisymm hle hge)
  have hSV1 : A.singularValue 1 = 1 := by
    have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq A 0
    rw [Matrix.truncatedSVD_zero, sub_zero, Finset.sum_filter] at h0
    change ‖A‖ ^ 2 = ∑ j : Fin 2,
      (if 0 ≤ (j : ℕ) then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0) at h0
    rw [Fin.sum_univ_two] at h0
    have hsum : ‖A‖ ^ 2 = A.singularValue 0 ^ 2 + A.singularValue 1 ^ 2 := by
      simpa [Matrix.singularValue_def] using h0
    have hAnorm : ‖A‖ ^ 2 = 5 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp [A, Fin.sum_univ_two]
      norm_num
    rw [hAnorm, hSV0] at hsum
    have hsq : A.singularValue 1 ^ 2 = 1 := by linarith
    rw [← Real.sqrt_sq (A.singularValue_nonneg 1), hsq, Real.sqrt_one]
  have hU₁ : Matrix.IsTopLeftSingularBasis A 1 U₁ := by
    refine ⟨hU₁_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨4 • y, ?_⟩
      ext i
      fin_cases i <;>
      · dsimp only [A, U₁]
        simp only [LinearMap.map_smul_of_tower, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          PiLp.smul_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, nsmul_eq_mul,
          Nat.cast_ofNat, Matrix.toLpLin_mul_same, LinearMap.coe_comp, Function.comp_apply,
          Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.of_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq]
        ring
    · rintro _ ⟨y, rfl⟩
      simp only [Nat.add_one_sub_one, one_ne_zero, ↓reduceIte, hSV0]
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [A, U₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
        dotProduct]
      ring_nf
      exact le_rfl
    · intro z hz
      have hz0 : z.ofLp 0 = 0 := by
        have hmem : U₁.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ)) ∈
            LinearMap.range U₁.toEuclideanLin := ⟨EuclideanSpace.single 0 1, rfl⟩
        have hinner := Submodule.inner_right_of_mem_orthogonal hmem hz
        simpa [U₁, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap] using hinner
      rw [hSV1, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hz0]
  have hCpinv : C.pinv = Cᵀ := by
    have hCtC : Cᵀ * C = 1 := Matrix.isOrthonormalCols_iff.mp hCorth
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hCtC, Matrix.mul_one]
    · rw [hCtC, Matrix.one_mul]
    · rw [Matrix.IsHermitian]
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    · rw [hCtC]
      exact Matrix.isHermitian_one
  have hCpinv_norm : Matrix.spectralNorm C.pinv = 1 := by
    rw [hCpinv, Matrix.spectralNorm_transpose]
    have hle : Matrix.spectralNorm C ≤ 1 := hCorth.spectralNorm_le_one
    have hge : 1 ≤ Matrix.spectralNorm C := by
      have hv := Matrix.norm_toEuclideanLin_le_spectralNorm C (EuclideanSpace.single 0 (1 : ℝ))
      have h1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      have hsq : ‖C.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        simp [C, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two, Function.swap]
      have h2 : ‖C.toEuclideanLin (EuclideanSpace.single 0 (1 : ℝ))‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
      simpa [h1, h2] using hv
    exact le_antisymm hle hge
  have hAtrunc : ‖A - A.truncatedSVD 1‖ = 1 := by
    have hsq : ‖A - A.truncatedSVD 1‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_sub_truncatedSVD_sq, Finset.sum_filter]
      change (∑ j : Fin 2,
        if 1 ≤ (j : ℕ) then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0) = 1
      rw [Fin.sum_univ_two]
      simp [← Matrix.singularValue_def, hSV1]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hdiff : ‖U₁ * U₁ᵀ - C * C.pinv‖ = Real.sqrt 2 := by
    rw [hCpinv]
    have hsq : ‖U₁ * U₁ᵀ - C * Cᵀ‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp [U₁, C, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨A, U₁, C, hArank, hU₁, ⟨fun _ ↦ 1, ?_⟩, hCrank, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, C]
  · rw [hAtrunc, hCpinv_norm, mul_one, hdiff]
    have h12 : (1 : ℝ) < 2 := by norm_num
    simpa using Real.sqrt_lt_sqrt zero_le_one h12

end SubspaceApproximationBound

/-! ### Full Column Rank of `\mathsf{PartitionedCSSP}` (Lemma 3) -/

section PartitionedCSSPRank

open scoped Matrix.Norms.Frobenius

private lemma mulVec_injective_of_rank_eq_card {m ι : Type*}
    [Finite m] [Fintype ι]
    {M : Matrix m ι ℝ} (hM : M.rank = Fintype.card ι) :
    Function.Injective M.mulVec := by
  classical
  let _instM : Fintype m := Fintype.ofFinite m
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
    Module.finrank ℝ (ι → ℝ) at hrk
  rw [hM, Module.finrank_fintype_fun_eq_card] at hrk
  have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

private lemma rank_eq_card_of_mulVec_injective {m ι : Type*}
    [Finite m] [Fintype ι]
    {M : Matrix m ι ℝ} (hinj : Function.Injective M.mulVec) :
    M.rank = Fintype.card ι := by
  classical
  let _instM : Fintype m := Fintype.ofFinite m
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card]

/-- Repaired Lemma 3: when `cssp` satisfies `IsValidCSSPSelector` and every
projected block `\tilde{V}_s` satisfies `d_{σ(s)} ≤ rank(\tilde{V}_s)`, both the full output of
`\mathsf{PartitionedCSSP}` and every local selected block `C_{σ(s)}` have full column rank. -/
theorem partitionedCSSP_rank_eq {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (part : Fin n → Fin k)
    (d : Fin k → ℕ) (hd_card : ∀ i : Fin k, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (hcssp : IsValidCSSPSelector cssp)
    (hrank_cond : ∀ s : Fin k,
      d (sortClusterPerm U s) ≤
        (partitionedCSSPProjectedBlock A part d (sortClusterPerm U) cssp hd_card s.1 s.2).rank) :
    (partitionedCSSP A part d hd_card U cssp).rank =
      Fintype.card (Σ s : Fin k, Fin (d (sortClusterPerm U s))) ∧
    (∀ s : Fin k,
      (partitionedCSSPLocalMatrix A part d (sortClusterPerm U) cssp hd_card s.1 s.2).rank =
        d (sortClusterPerm U s)) := by
  classical
  set σ := sortClusterPerm U
  have hprefix_inj : ∀ (s : ℕ) (hs : s ≤ k),
      Function.Injective (partitionedCSSPPrevMatrix A part d σ cssp hd_card s hs).mulVec := by
    intro s
    induction s with
    | zero =>
      intro hs w₁ w₂ _
      ext ⟨t, _⟩
      exact Fin.elim0 t
    | @succ s ih =>
      intro hs w₁ w₂ hw_eq
      set C_prev := partitionedCSSPPrevMatrix A part d σ cssp hd_card s (Nat.le_of_succ_le hs)
      set C_next := partitionedCSSPPrevMatrix A part d σ cssp hd_card (s + 1) hs
      set V_tilde := partitionedCSSPProjectedBlock A part d σ cssp hd_card s hs
      set J_s := partitionedCSSPLocalIdx A part d σ cssp hd_card s hs
      set C_loc := partitionedCSSPLocalMatrix A part d σ cssp hd_card s hs
      set P_perp : Matrix (Fin m) (Fin m) ℝ := 1 - C_prev * C_prev.pinv
      have hw0_mul : C_next *ᵥ (w₁ - w₂) = 0 := by
        rw [Matrix.mulVec_sub, hw_eq, sub_self]
      let w_prev : (Σ t' : Fin s, Fin (d (σ ⟨t'.1, Nat.lt_of_lt_of_le t'.2
          (Nat.le_of_succ_le hs)⟩))) → ℝ :=
        fun ⟨t', c⟩ ↦ (w₁ - w₂) ⟨t'.castSucc, c⟩
      let w_last : Fin (d (σ ⟨s, hs⟩)) → ℝ := fun c ↦ (w₁ - w₂) ⟨Fin.last s, c⟩
      have hsplit : C_next *ᵥ (w₁ - w₂) = C_prev *ᵥ w_prev + C_loc *ᵥ w_last := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sigma]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          congr 1
          exact partitionedCSSPPrevMatrix_succ_castSucc A part d σ cssp hd_card s hs i t' c
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          congr 1
          exact partitionedCSSPPrevMatrix_succ_last A part d σ cssp hd_card s hs i c
      have hP_prev : P_perp * C_prev = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
      have hP_loc : P_perp * C_loc = V_tilde.submatrix id J_s := by
        ext i c
        dsimp only [P_perp, C_loc, V_tilde, J_s, C_prev]
        rw [partitionedCSSPLocalMatrix_def, partitionedCSSPProjectedBlock_def,
          partitionedCSSPLocalIdx_def]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      have hproj0 : (V_tilde.submatrix id J_s) *ᵥ w_last = 0 := by
        have hprev0 : P_perp *ᵥ (C_prev *ᵥ w_prev) = 0 := by
          rw [Matrix.mulVec_mulVec, hP_prev, Matrix.zero_mulVec]
        calc (V_tilde.submatrix id J_s) *ᵥ w_last
            = (P_perp * C_loc) *ᵥ w_last := by rw [hP_loc]
          _ = P_perp *ᵥ (C_loc *ᵥ w_last) := (Matrix.mulVec_mulVec w_last P_perp C_loc).symm
          _ = P_perp *ᵥ (C_prev *ᵥ w_prev + C_loc *ᵥ w_last) := by
              rw [Matrix.mulVec_add, hprev0, zero_add]
          _ = P_perp *ᵥ (C_next *ᵥ (w₁ - w₂)) := by rw [← hsplit]
          _ = 0 := by rw [hw0_mul, Matrix.mulVec_zero]
      have hV_rank : (V_tilde.submatrix id J_s).rank = Fintype.card (Fin (d (σ ⟨s, hs⟩))) := by
        rw [Fintype.card_fin]
        dsimp only [J_s]
        rw [partitionedCSSPLocalIdx_def]
        exact (isValidCSSPSelector_def _).mp hcssp V_tilde
          (hd_card (σ ⟨s, hs⟩)) (hrank_cond ⟨s, hs⟩)
      have hw_last_zero : w_last = 0 :=
        mulVec_injective_of_rank_eq_card hV_rank (hproj0.trans (Matrix.mulVec_zero _).symm)
      have hprev_mul : C_prev *ᵥ w_prev = 0 := by
        have h1 : C_prev *ᵥ w_prev + C_loc *ᵥ w_last = 0 := hsplit.symm.trans hw0_mul
        rwa [hw_last_zero, Matrix.mulVec_zero, add_zero] at h1
      have hw_prev_zero : w_prev = 0 :=
        ih (Nat.le_of_succ_le hs) (hprev_mul.trans (Matrix.mulVec_zero _).symm)
      ext ⟨t, c⟩
      refine sub_eq_zero.mp ?_
      cases t using Fin.lastCases with
      | cast t' => exact congrFun hw_prev_zero ⟨t', c⟩
      | last => exact congrFun hw_last_zero c
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [partitionedCSSP_eq_prevMatrix]
    exact rank_eq_card_of_mulVec_injective (hprefix_inj k le_rfl)
  · set C_prev := partitionedCSSPPrevMatrix A part d σ cssp hd_card s.1 (Nat.le_of_succ_le s.2)
    set V_tilde := partitionedCSSPProjectedBlock A part d σ cssp hd_card s.1 s.2
    set J_s := partitionedCSSPLocalIdx A part d σ cssp hd_card s.1 s.2
    set C_loc := partitionedCSSPLocalMatrix A part d σ cssp hd_card s.1 s.2
    set P_perp : Matrix (Fin m) (Fin m) ℝ := 1 - C_prev * C_prev.pinv
    have hP_loc : P_perp * C_loc = V_tilde.submatrix id J_s := by
      ext i c
      dsimp only [P_perp, C_loc, V_tilde, J_s, C_prev]
      rw [partitionedCSSPLocalMatrix_def, partitionedCSSPProjectedBlock_def,
        partitionedCSSPLocalIdx_def]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have hV_rank : (V_tilde.submatrix id J_s).rank = Fintype.card (Fin (d (σ s))) := by
      rw [Fintype.card_fin]
      dsimp only [J_s]
      rw [partitionedCSSPLocalIdx_def]
      exact (isValidCSSPSelector_def _).mp hcssp V_tilde (hd_card (σ s)) (hrank_cond s)
    have hloc_inj : Function.Injective C_loc.mulVec := by
      intro x y hxy
      have hxy' : (V_tilde.submatrix id J_s) *ᵥ x = (V_tilde.submatrix id J_s) *ᵥ y := by
        rw [← hP_loc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      exact mulVec_injective_of_rank_eq_card hV_rank hxy'
    simpa only [Fintype.card_fin] using rank_eq_card_of_mulVec_injective hloc_inj

private lemma adaptClusterDims_eq_of_sep {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (part : Fin n → Fin k) {r : ℕ} (hr : r ≤ totalBlockSVSlots m part)
    (S : Finset (BlockSVIdx m part)) (hS_card : S.card = r) (τ : ℝ)
    (hS_above : ∀ p ∈ S, τ < (blockMatrix A part p.1).singularValue p.2)
    (hS_below : ∀ p ∉ S, (blockMatrix A part p.1).singularValue p.2 < τ) :
    ∀ i : Fin k, adaptClusterDims A part hr i = (S.filter fun p ↦ p.1 = i).card := by
  classical
  intro i; rw [adaptClusterDims_def]; dsimp only
  set N := totalBlockSVSlots m part
  set e : Fin N ≃ BlockSVIdx m part := (Fintype.equivFin (BlockSVIdx m part)).symm
  set sv : Fin N → ℝ := fun p ↦ (blockMatrix A part (e p).1).singularValue (e p).2
  set perm : Equiv.Perm (Fin N) := Tuple.sortDesc sv
  let S' : Finset (Fin N) := S.map e.symm.toEmbedding
  have hS'_card : S'.card = r := by rw [Finset.card_map, hS_card]
  have hinj_top : Function.Injective (fun t : Fin r ↦ perm (Fin.castLE hr t)) :=
    perm.injective.comp (Fin.castLE_injective hr)
  let T : Finset (Fin N) := Finset.univ.image (fun t : Fin r ↦ perm (Fin.castLE hr t))
  have hT_card : T.card = r := by rw [Finset.card_image_of_injective _ hinj_top, Finset.card_fin]
  have hT_sub : T ⊆ S' := by
    intro q hq; by_contra hqS'
    have hnot : ¬ S' ⊆ T := fun hsub ↦
      hqS' (Finset.eq_of_subset_of_card_le hsub (by rw [hT_card, hS'_card]) ▸ hq)
    obtain ⟨p, hpS', hpT⟩ := Finset.not_subset.mp hnot
    have hiq : (perm.symm q).1 < r := by
      rcases Finset.mem_image.mp hq with ⟨t, _, rfl⟩; simp [t.isLt]
    have hip : r ≤ (perm.symm p).1 := by
      by_contra hlt; have hlt' : (perm.symm p).1 < r := Nat.lt_of_not_le hlt
      apply hpT; refine Finset.mem_image.mpr ⟨⟨(perm.symm p).1, hlt'⟩, Finset.mem_univ _, ?_⟩
      rw [show Fin.castLE hr ⟨(perm.symm p).1, hlt'⟩ = perm.symm p from Fin.ext rfl,
        Equiv.apply_symm_apply]
    have hanti : sv p ≤ sv q := by
      have h := Tuple.antitone_sortDesc sv
        (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (hiq.trans_le hip)))
      change sv (perm (perm.symm p)) ≤ sv (perm (perm.symm q)) at h
      simpa only [Equiv.apply_symm_apply] using h
    have hpS : e p ∈ S := by
      rcases Finset.mem_map.mp hpS' with ⟨p₀, hp₀, hp₀eq⟩
      exact (by simpa using congrArg e hp₀eq : p₀ = e p) ▸ hp₀
    have h1 : τ < sv p := hS_above (e p) hpS
    have h2 : sv q < τ := hS_below (e q) fun hqS ↦ hqS' (Finset.mem_map.mpr ⟨e q, hqS, by simp⟩)
    linarith
  have hT_eq : T = S' := Finset.eq_of_subset_of_card_le hT_sub (by rw [hT_card, hS'_card])
  have hcard1 : (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card =
      (T.filter fun p : Fin N ↦ (e p).1 = i).card := by
    have hmap : T.filter (fun p : Fin N ↦ (e p).1 = i) =
        (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).image
          (fun t : Fin r ↦ perm (Fin.castLE hr t)) := by
      ext p; simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨t, hp⟩, ht⟩ ↦ ⟨t, hp ▸ ht, hp⟩, fun ⟨t, ht, hp⟩ ↦ ⟨⟨t, hp⟩, hp ▸ ht⟩⟩
    rw [hmap, Finset.card_image_of_injective _ hinj_top]
  change (Finset.univ.filter fun t : Fin r ↦ (e (perm (Fin.castLE hr t))).1 = i).card = _
  rw [hcard1, hT_eq]
  have hmap2 : S'.filter (fun p : Fin N ↦ (e p).1 = i) =
      (S.filter fun p : BlockSVIdx m part ↦ p.1 = i).map e.symm.toEmbedding := by
    ext p; simp only [S', Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨⟨q, hq, hqp⟩, hqi⟩ ↦ ⟨q, ⟨hq, by subst hqp; simpa using hqi⟩, hqp⟩,
      fun ⟨q, ⟨hq, hqi⟩, hqp⟩ ↦ ⟨⟨q, hq, hqp⟩, by subst hqp; simpa using hqi⟩⟩
  rw [hmap2, Finset.card_map]

private def blockColsEquiv {n k : ℕ} (part : Fin n → Fin k) (i : Fin k) (off len : ℕ)
    (hlen : off + len ≤ n) (h : ∀ j : Fin n, part j = i ↔ off ≤ j.1 ∧ j.1 < off + len) :
    BlockCols part i ≃ Fin len where
  toFun c := ⟨c.1.1 - off, by have := (h c.1).mp c.2; omega⟩
  invFun j := ⟨⟨j.1 + off, by omega⟩, (h ⟨j.1 + off, by omega⟩).mpr (by dsimp; omega)⟩
  left_inv c := Subtype.ext (Fin.ext (by dsimp; have := (h c.1).mp c.2; omega))
  right_inv j := Fin.ext (by simp)

private def counterexMatIndep : Matrix (Fin 5) (Fin 9) ℝ :=
  Matrix.of ![
    ![25, 25,  2, -2, 30, 40, 0, 0, 0],
    ![ 2, -2, 25, 25,  0,  0, 0, 0, 0],
    ![ 0,  0,  0,  0,  0,  0, 5, 0, 0],
    ![ 0,  0,  0,  0,  0,  0, 0, 1, 0],
    ![ 0,  0,  0,  0,  0,  0, 0, 0, 1]]

private lemma counterexMatIndep_eq_zero_of_ge2 (r : Fin 5) (hr : 2 ≤ (r : ℕ)) (j : Fin 9)
    (hj : (![0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 9 → Fin 4) j ≠ 3) :
    counterexMatIndep r j = 0 := by
  have hjlt : (j : ℕ) < 6 := by fin_cases j <;> first | exact absurd rfl hj | decide
  fin_cases r <;> try (dsimp only at hr; omega)
  all_goals fin_cases j <;> try (dsimp only at hjlt; omega)
  all_goals simp [counterexMatIndep]

/-- Counterexample refuting the literal statement of Lemma 3 (`main.tex` lines
509–511) when projected block rank sufficiency fails: on `A : Matrix (Fin 5) (Fin 9) ℝ` of rank
`5` partitioned into `k = 4` clusters with `d = ![1, 1, 1, 1]` (`∀ i, 0 < d i`, `∑ d = 4 < 5`),
`adaptClusterDims` recovers `d` and each `U i` is a top-`d i` left singular basis of its cluster
block, yet for every `IsValidCSSPSelector` `cssp` (including `greedyCSSP`),
`(partitionedCSSP A part d hd_card U cssp).rank ≤ 3 < 4`. -/
theorem independent_paper_counterexample :
    ∃ (A : Matrix (Fin 5) (Fin 9) ℝ) (part : Fin 9 → Fin 4) (d : Fin 4 → ℕ)
      (hd_card : ∀ i : Fin 4, d i ≤ Fintype.card (BlockCols part i))
      (U : (i : Fin 4) → Matrix (Fin 5) (Fin (d i)) ℝ),
      A.rank = 5 ∧
      (∀ i : Fin 4, 0 < d i) ∧
      (∑ i : Fin 4, d i = 4) ∧
      (∃ hr : 4 ≤ totalBlockSVSlots 5 part, d = adaptClusterDims A part hr) ∧
      (∀ i : Fin 4, Matrix.IsTopLeftSingularBasis (blockMatrix A part i) (d i) (U i)) ∧
      (∀ cssp, IsValidCSSPSelector cssp →
        (partitionedCSSP A part d hd_card U cssp).rank ≤ 3) := by
  let part : Fin 9 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3, 3]
  let d : Fin 4 → ℕ := fun _ ↦ 1
  have hd_card : ∀ i : Fin 4, d i ≤ Fintype.card (BlockCols part i) := fun i ↦ by
    fin_cases i <;> decide
  let U : (i : Fin 4) → Matrix (Fin 5) (Fin (d i)) ℝ := fun i ↦
    match i with
    | 0 => Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    | 1 => Matrix.of fun r _ ↦ if r = 1 then 1 else 0
    | 2 => Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    | 3 => Matrix.of fun r _ ↦ if r = 2 then 1 else 0
  have hArank : counterexMatIndep.rank = 5 := by
    have hle : counterexMatIndep.rank ≤ 5 := by simpa using counterexMatIndep.rank_le_card_height
    have hge : 5 ≤ counterexMatIndep.rank := by
      let cols : Fin 5 → Fin 9 := ![0, 2, 6, 7, 8]
      have hinj : Function.Injective (counterexMatIndep.submatrix id cols).mulVec := by
        intro x y hxy
        have hsub : (counterexMatIndep.submatrix id cols) *ᵥ (x - y) = 0 := by
          rw [Matrix.mulVec_sub, hxy, sub_self]
        have h0 := congrFun hsub 0; have h1 := congrFun hsub 1; have h2 := congrFun hsub 2
        have h3 := congrFun hsub 3; have h4 := congrFun hsub 4
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.submatrix_apply, id_eq,
          Fin.isValue, Pi.zero_apply, cols] at h0 h1 h2 h3 h4
        norm_num [counterexMatIndep] at h0 h1 h2 h3 h4
        ext i; fin_cases i <;> dsimp <;> exact sub_eq_zero.mp (by linarith)
      have hr5 : (counterexMatIndep.submatrix id cols).rank = 5 := by
        simpa only [Fintype.card_fin] using rank_eq_card_of_mulVec_injective hinj
      have hsub_le := counterexMatIndep.rank_submatrix_le id cols; omega
    exact le_antisymm hle hge
  let e₀ := blockColsEquiv part 0 0 2 (by decide) (by decide)
  let e₁ := blockColsEquiv part 1 2 2 (by decide) (by decide)
  let e₂ := blockColsEquiv part 2 4 2 (by decide) (by decide)
  let e₃ := blockColsEquiv part 3 6 3 (by decide) (by decide)
  have hsum2 : ∀ {i} (e : BlockCols part i ≃ Fin 2) (f : BlockCols part i → ℝ),
      (∑ c, f c) = f (e.symm 0) + f (e.symm 1) := fun e f ↦
    (Fintype.sum_equiv e f (fun j ↦ f (e.symm j)) (fun _ ↦ by simp)).trans (Fin.sum_univ_two _)
  have hsum_e₃ : ∀ f : BlockCols part 3 → ℝ,
      (∑ c : BlockCols part 3, f c) = f (e₃.symm 0) + f (e₃.symm 1) + f (e₃.symm 2) := fun f ↦
    (Fintype.sum_equiv e₃ f (fun j ↦ f (e₃.symm j)) (fun _ ↦ by simp)).trans
      (Fin.sum_univ_three _)
  have hcard₀ : Fintype.card (BlockCols part 0) = 2 := by simpa using Fintype.card_congr e₀
  have hcard₁ : Fintype.card (BlockCols part 1) = 2 := by simpa using Fintype.card_congr e₁
  have hcard₂ : Fintype.card (BlockCols part 2) = 2 := by simpa using Fintype.card_congr e₂
  have hcard₃ : Fintype.card (BlockCols part 3) = 3 := by simpa using Fintype.card_congr e₃
  have hVVt₀ : blockMatrix counterexMatIndep part 0 *
      (blockMatrix counterexMatIndep part 0)ᵀ = Matrix.diagonal ![1250, 8, 0, 0, 0] := by
    ext r c; rw [Matrix.mul_apply]
    simp only [blockMatrix_apply, Matrix.transpose_apply, hsum2 e₀, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases c <;> simp [e₀, blockColsEquiv, counterexMatIndep] <;> norm_num
  have hVVt₁ : blockMatrix counterexMatIndep part 1 *
      (blockMatrix counterexMatIndep part 1)ᵀ = Matrix.diagonal ![8, 1250, 0, 0, 0] := by
    ext r c; rw [Matrix.mul_apply]
    simp only [blockMatrix_apply, Matrix.transpose_apply, hsum2 e₁, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases c <;> simp [e₁, blockColsEquiv, counterexMatIndep] <;> norm_num
  have hVVt₂ : blockMatrix counterexMatIndep part 2 *
      (blockMatrix counterexMatIndep part 2)ᵀ = Matrix.diagonal ![2500, 0, 0, 0, 0] := by
    ext r c; rw [Matrix.mul_apply]
    simp only [blockMatrix_apply, Matrix.transpose_apply, hsum2 e₂, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases c <;> simp [e₂, blockColsEquiv, counterexMatIndep]; norm_num
  have hVVt₃ : blockMatrix counterexMatIndep part 3 *
      (blockMatrix counterexMatIndep part 3)ᵀ = Matrix.diagonal ![0, 0, 25, 1, 1] := by
    ext r c; rw [Matrix.mul_apply]
    simp only [blockMatrix_apply, Matrix.transpose_apply, hsum_e₃, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases c <;> simp [e₃, blockColsEquiv, counterexMatIndep]; norm_num
  have hdiag₀ := diagGram_singularValue_zero_and_basis (blockMatrix counterexMatIndep part 0)
    ![1250, 8, 0, 0, 0] (fun r ↦ by fin_cases r <;> norm_num) hVVt₀ 0
    (fun r ↦ by fin_cases r <;> norm_num)
  have hdiag₁ := diagGram_singularValue_zero_and_basis (blockMatrix counterexMatIndep part 1)
    ![8, 1250, 0, 0, 0] (fun r ↦ by fin_cases r <;> norm_num) hVVt₁ 1
    (fun r ↦ by fin_cases r <;> norm_num)
  have hdiag₂ := diagGram_singularValue_zero_and_basis (blockMatrix counterexMatIndep part 2)
    ![2500, 0, 0, 0, 0] (fun r ↦ by fin_cases r <;> norm_num) hVVt₂ 0
    (fun r ↦ by fin_cases r <;> norm_num)
  have hdiag₃ := diagGram_singularValue_zero_and_basis (blockMatrix counterexMatIndep part 3)
    ![0, 0, 25, 1, 1] (fun r ↦ by fin_cases r <;> norm_num) hVVt₃ 2
    (fun r ↦ by fin_cases r <;> norm_num)
  have hV0_sv0 : (blockMatrix counterexMatIndep part 0).singularValue 0 = Real.sqrt 1250 := by
    simpa using hdiag₀.1
  have hV1_sv0 : (blockMatrix counterexMatIndep part 1).singularValue 0 = Real.sqrt 1250 := by
    simpa using hdiag₁.1
  have hV2_sv0 : (blockMatrix counterexMatIndep part 2).singularValue 0 = 50 := by
    simpa [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
      using hdiag₂.1
  have hV3_sv0 : (blockMatrix counterexMatIndep part 3).singularValue 0 = 5 := by
    simpa [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      using hdiag₃.1
  have hsv1_of_gram : ∀ (i : Fin 4) (v : Fin 5 → ℝ),
      blockMatrix counterexMatIndep part i * (blockMatrix counterexMatIndep part i)ᵀ =
        Matrix.diagonal v → Fintype.card (BlockCols part i) = 2 →
      (blockMatrix counterexMatIndep part i).singularValue 1 ^ 2 =
        (∑ r : Fin 5, v r) - (blockMatrix counterexMatIndep part i).singularValue 0 ^ 2 := by
    intro i v hVVt hcard
    have hnorm : ‖blockMatrix counterexMatIndep part i‖ ^ 2 = ∑ r : Fin 5, v r := by
      rw [← Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
        hVVt, Matrix.trace_diagonal]
    have hsum := frobenius_norm_sq_eq_sum_singularValue_of_card
      (blockMatrix counterexMatIndep part i) (by decide) hcard
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hsum; linarith
  have hV0_sv1_sq : (blockMatrix counterexMatIndep part 0).singularValue 1 ^ 2 = 8 := by
    rw [hsv1_of_gram 0 _ hVVt₀ hcard₀, Fin.sum_univ_five, hV0_sv0, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV1_sv1_sq : (blockMatrix counterexMatIndep part 1).singularValue 1 ^ 2 = 8 := by
    rw [hsv1_of_gram 1 _ hVVt₁ hcard₁, Fin.sum_univ_five, hV1_sv0, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV2_sv1_sq : (blockMatrix counterexMatIndep part 2).singularValue 1 ^ 2 = 0 := by
    rw [hsv1_of_gram 2 _ hVVt₂ hcard₂, Fin.sum_univ_five, hV2_sv0]
    norm_num
  have hV2_sv1 : (blockMatrix counterexMatIndep part 2).singularValue 1 = 0 :=
    sq_eq_zero_iff.mp hV2_sv1_sq
  have hV3_sv_tail : (blockMatrix counterexMatIndep part 3).singularValue 1 ^ 2 +
      (blockMatrix counterexMatIndep part 3).singularValue 2 ^ 2 = 2 := by
    have hnorm : ‖blockMatrix counterexMatIndep part 3‖ ^ 2 = 27 := by
      rw [← Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
        hVVt₃, Matrix.trace_diagonal, Fin.sum_univ_five]; norm_num
    have hsum := frobenius_norm_sq_eq_sum_singularValue_of_card
      (blockMatrix counterexMatIndep part 3) (by decide) hcard₃
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at hsum
    rw [hnorm, hV3_sv0] at hsum; linarith
  have hV3_sv2_le_sv1 : (blockMatrix counterexMatIndep part 3).singularValue 2 ≤
      (blockMatrix counterexMatIndep part 3).singularValue 1 := by
    rw [Matrix.singularValue_def, Matrix.singularValue_def]
    exact (blockMatrix counterexMatIndep part 3).toEuclideanLin.singularValues_antitone (by decide)
  have hV3_sv1_sq_ge : 1 ≤ (blockMatrix counterexMatIndep part 3).singularValue 1 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _) hV3_sv2_le_sv1 2; linarith
  have hV3_sv1_lt : (blockMatrix counterexMatIndep part 3).singularValue 1 < 4 := by
    have hsq_lt : (blockMatrix counterexMatIndep part 3).singularValue 1 ^ 2 < 4 ^ 2 := by
      linarith [sq_nonneg ((blockMatrix counterexMatIndep part 3).singularValue 2)]
    exact (sq_lt_sq₀ (Matrix.singularValue_nonneg _ _) (by norm_num)).mp hsq_lt
  have hV3_sv2_lt : (blockMatrix counterexMatIndep part 3).singularValue 2 < 4 :=
    hV3_sv2_le_sv1.trans_lt hV3_sv1_lt
  have h_adapt : ∃ hr : 4 ≤ totalBlockSVSlots 5 part,
      d = adaptClusterDims counterexMatIndep part hr := by
    have hr : 4 ≤ totalBlockSVSlots 5 part :=
      le_trans (by omega : 4 ≤ counterexMatIndep.rank)
        (rank_le_totalBlockSVSlots counterexMatIndep part)
    refine ⟨hr, ?_⟩
    let p₀ : BlockSVIdx 5 part := ⟨0, ⟨0, by rw [hcard₀]; decide⟩⟩
    let p₁ : BlockSVIdx 5 part := ⟨1, ⟨0, by rw [hcard₁]; decide⟩⟩
    let p₂ : BlockSVIdx 5 part := ⟨2, ⟨0, by rw [hcard₂]; decide⟩⟩
    let p₃ : BlockSVIdx 5 part := ⟨3, ⟨0, by rw [hcard₃]; decide⟩⟩
    let S : Finset (BlockSVIdx 5 part) := {p₀, p₁, p₂, p₃}
    have hS_card : S.card = 4 := by
      have hne : ∀ {a b : BlockSVIdx 5 part}, a.1 ≠ b.1 → a ≠ b :=
        fun h hab ↦ h (congrArg Sigma.fst hab)
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [p₂, p₃, hne]
      · simp [p₁, p₂, p₃, hne]
      · simp [p₀, p₁, p₂, p₃, hne]
    have hS_above : ∀ p ∈ S, 4 < (blockMatrix counterexMatIndep part p.1).singularValue p.2 := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · change 4 < (blockMatrix counterexMatIndep part 0).singularValue 0
        rw [hV0_sv0]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
      · change 4 < (blockMatrix counterexMatIndep part 1).singularValue 0
        rw [hV1_sv0]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
      · change 4 < (blockMatrix counterexMatIndep part 2).singularValue 0
        rw [hV2_sv0]; norm_num
      · change 4 < (blockMatrix counterexMatIndep part 3).singularValue 0
        rw [hV3_sv0]; norm_num
    have hj0_ne : ∀ {i : Fin 4} {q : BlockSVIdx 5 part} {j} (hq : q ∈ S) (hqi : q.1 = i)
        (hq0 : q.2.1 = 0) (hp : (⟨i, j⟩ : BlockSVIdx 5 part) ∉ S), j.1 ≠ 0 := by
      rintro i ⟨qi, qj⟩ j hq hqi hq0 hp hj0; subst hqi
      exact hp ((congrArg (Sigma.mk qi) (Fin.ext (hq0.trans hj0.symm)) :
        (⟨qi, qj⟩ : BlockSVIdx 5 part) = ⟨qi, j⟩) ▸ hq)
    have hS_below : ∀ p ∉ S, (blockMatrix counterexMatIndep part p.1).singularValue p.2 < 4 := by
      rintro ⟨i, j⟩ hp
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · have hj0 := hj0_ne (Finset.mem_insert_self p₀ _) rfl rfl hp
        have hlt := (j.isLt.trans_le (Nat.min_le_right _ _)).trans_eq hcard₀
        change (blockMatrix counterexMatIndep part 0).singularValue j.1 < 4
        rw [show j.1 = 1 by omega]; exact (sq_lt_sq₀ (Matrix.singularValue_nonneg _ _)
          (by norm_num)).mp (by rw [hV0_sv1_sq]; norm_num)
      · have hj0 := hj0_ne (Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ _)) rfl rfl hp
        have hlt := (j.isLt.trans_le (Nat.min_le_right _ _)).trans_eq hcard₁
        change (blockMatrix counterexMatIndep part 1).singularValue j.1 < 4
        rw [show j.1 = 1 by omega]; exact (sq_lt_sq₀ (Matrix.singularValue_nonneg _ _)
          (by norm_num)).mp (by rw [hV1_sv1_sq]; norm_num)
      · have hj0 := hj0_ne (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ _))) rfl rfl hp
        have hlt := (j.isLt.trans_le (Nat.min_le_right _ _)).trans_eq hcard₂
        change (blockMatrix counterexMatIndep part 2).singularValue j.1 < 4
        rw [show j.1 = 1 by omega, hV2_sv1]; norm_num
      · have hj0 := hj0_ne (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃)))) rfl rfl hp
        have hlt := (j.isLt.trans_le (Nat.min_le_right _ _)).trans_eq hcard₃
        rcases (by omega : j.1 = 1 ∨ j.1 = 2) with hj1 | hj2 <;>
          change (blockMatrix counterexMatIndep part 3).singularValue j.1 < 4
        · rwa [hj1]
        · rwa [hj2]
    have hadapt :=
      adaptClusterDims_eq_of_sep counterexMatIndep part hr S hS_card 4 hS_above hS_below
    have hfilt : ∀ i : Fin 4, ∀ q ∈ S, q.1 = i → S.filter (fun p ↦ p.1 = i) = {q} := by
      intro i q hq hqi; ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hp, hpi⟩ ↦ by
          have hpq : p.1 = q.1 := hpi.trans hqi.symm
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
            first | rfl | (simp only [p₀, p₁, p₂, p₃] at hpq; exact absurd hpq (by decide)),
        fun h ↦ ⟨h ▸ hq, h ▸ hqi⟩⟩
    ext i; rw [hadapt i]
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [hfilt 0 p₀ (Finset.mem_insert_self _ _) rfl]; rfl
    · rw [hfilt 1 p₁ (by simp [S]) rfl]; rfl
    · rw [hfilt 2 p₂ (by simp [S]) rfl]; rfl
    · rw [hfilt 3 p₃ (by simp [S]) rfl]; rfl
  have hU_basis : ∀ i : Fin 4,
      Matrix.IsTopLeftSingularBasis (blockMatrix counterexMatIndep part i) (d i) (U i) := by
    intro i
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hdiag₀.2 8 (fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | norm_num)
        hV0_sv1_sq.symm.le
    · exact hdiag₁.2 8 (fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | norm_num)
        hV1_sv1_sq.symm.le
    · exact hdiag₂.2 0 (fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | norm_num)
        hV2_sv1_sq.symm.le
    · exact hdiag₃.2 1 (fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | norm_num)
        hV3_sv1_sq_ge
  refine ⟨counterexMatIndep, part, d, hd_card, U, hArank, fun i ↦ by fin_cases i <;> decide,
    by decide, h_adapt, hU_basis, fun cssp _ ↦ ?_⟩
  set C := partitionedCSSP counterexMatIndep part d hd_card U cssp
  let σ := sortClusterPerm U
  let s₃ : Fin 4 := σ.symm 3
  have hs₃ : σ s₃ = 3 := σ.apply_symm_apply 3
  let c₃ : Fin (d (σ s₃)) := ⟨0, by simp [d]⟩
  let j₃ : Fin 9 := partitionedCSSPIdx counterexMatIndep part d hd_card U cssp ⟨s₃, c₃⟩
  let M₃ : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun r j ↦ match j with
    | 0 => if r = 0 then 1 else 0 | 1 => if r = 1 then 1 else 0
    | 2 => if 2 ≤ (r : ℕ) then counterexMatIndep r j₃ else 0
  let C_sub : Matrix (Fin 3) (Σ s : Fin 4, Fin (d (σ s))) ℝ := Matrix.of fun j p ↦
    match j with | 0 => C 0 p | 1 => C 1 p | 2 => if σ p.1 = 3 then 1 else 0
  have hrow_ge2 : ∀ (r : Fin 5), 2 ≤ (r : ℕ) → ∀ s c,
      C r ⟨s, c⟩ = if σ s = 3 then counterexMatIndep r j₃ else 0 := by
    intro r hr s c
    by_cases hs : σ s = 3
    · have hs_eq : s = s₃ := σ.injective (hs.trans hs₃.symm)
      subst hs_eq; obtain rfl := Subsingleton.elim c c₃
      simp only [hs, ↓reduceIte]
      rw [show C = counterexMatIndep.submatrix id
          (partitionedCSSPIdx counterexMatIndep part d hd_card U cssp) from
        partitionedCSSP_def counterexMatIndep part d hd_card U cssp]; rfl
    · simp only [hs, ↓reduceIte]
      have hpart_eq : part (partitionedCSSPIdx counterexMatIndep part d hd_card U cssp ⟨s, c⟩) =
          σ s := by
        rw [partitionedCSSPIdx_eq_localIdx]
        exact (partitionedCSSPLocalIdx counterexMatIndep part d σ cssp hd_card s.1 s.2 c).2
      rw [show C r ⟨s, c⟩ = counterexMatIndep r
          (partitionedCSSPIdx counterexMatIndep part d hd_card U cssp ⟨s, c⟩) from
        congrFun (congrFun (partitionedCSSP_def counterexMatIndep part d hd_card U cssp) r) ⟨s, c⟩]
      exact counterexMatIndep_eq_zero_of_ge2 r hr _ (fun h3 ↦ hs (hpart_eq.symm.trans h3))
  have hfac : C = M₃ * C_sub := by
    ext r ⟨s, c⟩; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases r
    · simp [M₃, C_sub]
    · simp [M₃, C_sub]
    · simpa [M₃, C_sub] using hrow_ge2 2 (by decide) s c
    · simpa [M₃, C_sub] using hrow_ge2 3 (by decide) s c
    · simpa [M₃, C_sub] using hrow_ge2 4 (by decide) s c
  rw [hfac]
  exact (Matrix.rank_mul_le_left M₃ C_sub).trans (by simpa using M₃.rank_le_card_width)

end PartitionedCSSPRank

/-! ### Partition-Agnostic ID and CUR Bounds (Lemma 1 and Theorem 1) -/

section PartitionAgnosticIDAndCUR

open scoped Matrix.Norms.Frobenius

private lemma matrix_transpose_pinv {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    Mᵀ.pinv = M.pinvᵀ := by
  classical
  have hconj : Mᵀ = Mᴴ := by ext x y; simp [Matrix.conjTranspose_apply]
  have hconj2 : M.pinvᵀ = M.pinvᴴ := by ext x y; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.pinv_conjTranspose, ← hconj2]

private lemma frobenius_norm_mul_pinv_mul_le {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n]
    (C : Matrix m k ℝ) (X : Matrix m n ℝ) :
    ‖(C * C.pinv) * X‖ ≤ ‖X‖ := by
  classical
  have hC : Cᵀ.pinvᵀ = C.pinv := by rw [matrix_transpose_pinv, Matrix.transpose_transpose]
  have hT := Matrix.frobenius_norm_sq_eq_add_nullSpaceProj Xᵀ Cᵀ
  have hproj : (Xᵀ * Cᵀ.pinv * Cᵀ)ᵀ = (C * C.pinv) * X := by
    rw [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul, hC,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.frobenius_norm_transpose X, ← Matrix.frobenius_norm_transpose (Xᵀ * Cᵀ.pinv * Cᵀ),
    hproj] at hT
  have hsq : ‖(C * C.pinv) * X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    linarith [sq_nonneg ‖Xᵀ * Cᵀ.nullSpaceProj‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- General submatrix form of Lemma 1: for any `C : Matrix (Fin m) ι ℝ` and
submatrices `C_i` from each block `V_i = blockMatrix A part i`,
`‖(1 - C * C.pinv) * A‖ ≤ √(k_tilde * γ_C) * ‖A - A.truncatedSVD r‖`. -/
theorem lemma2_of_submatrices {m n ρ r k_tilde : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (part : Fin n → Fin k_tilde) {d_tilde : Fin k_tilde → ℕ}
    (C : Matrix (Fin m) ι ℝ)
    (C_i : (i : Fin k_tilde) → Matrix (Fin m) (Fin (d_tilde i)) ℝ)
    (hC_sub : ∀ i : Fin k_tilde, ∃ f : Fin (d_tilde i) → ι, C_i i = C.submatrix id f) :
    have hk_pos : 0 < k_tilde := by
      have hn : 0 < n := by
        have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
        omega
      exact Fin.pos (part ⟨0, hn⟩)
    let γ_C : ℝ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin k_tilde ↦
        ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A part i‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2)
    ‖(1 - C * C.pinv) * A‖ ≤ Real.sqrt ((k_tilde : ℝ) * γ_C) * ‖A - A.truncatedSVD r‖ := by
  intro hk_pos γ_C
  obtain ⟨hσ_pos, hσ_sq⟩ := sq_singularValue_last_le_frobenius_norm_sub_truncatedSVD_sq A hArank hr
  have hγ_nonneg : 0 ≤ γ_C := by
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ⟨0, hk_pos⟩))
    positivity
  have hblock_le : ∀ i : Fin k_tilde,
      ‖(1 - C * C.pinv) * blockMatrix A part i‖ ^ 2 ≤
        γ_C * A.singularValue (ρ - 1) ^ 2 := by
    intro i
    obtain ⟨f, hf⟩ := hC_sub i
    have hsub := frobenius_norm_one_sub_mul_pinv_submatrix_le C f (blockMatrix A part i)
    rw [← hf] at hsub
    have hsub_sq : ‖(1 - C * C.pinv) * blockMatrix A part i‖ ^ 2 ≤
        ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A part i‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hsub
    have hsup : ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A part i‖ ^ 2 *
        (A.singularValue (ρ - 1))⁻¹ ^ 2 ≤ γ_C :=
      Finset.le_sup' (fun j : Fin k_tilde ↦
        ‖(1 - C_i j * (C_i j).pinv) * blockMatrix A part j‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2) (Finset.mem_univ i)
    have hmul := mul_le_mul_of_nonneg_right hsup (sq_nonneg (A.singularValue (ρ - 1)))
    have hσ_ne : A.singularValue (ρ - 1) ≠ 0 := hσ_pos.ne'
    have hcancel : ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A part i‖ ^ 2 *
        (A.singularValue (ρ - 1))⁻¹ ^ 2 * A.singularValue (ρ - 1) ^ 2 =
        ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A part i‖ ^ 2 := by
      field_simp [hσ_ne]
    rw [hcancel] at hmul
    exact hsub_sq.trans hmul
  have hsq : ‖(1 - C * C.pinv) * A‖ ^ 2 ≤
      (Real.sqrt ((k_tilde : ℝ) * γ_C) * ‖A - A.truncatedSVD r‖) ^ 2 := by
    calc ‖(1 - C * C.pinv) * A‖ ^ 2
        = ∑ i : Fin k_tilde, ‖(1 - C * C.pinv) * blockMatrix A part i‖ ^ 2 :=
            frobenius_norm_mul_sq_partition (1 - C * C.pinv) A part
      _ ≤ ∑ _i : Fin k_tilde, γ_C * A.singularValue (ρ - 1) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hblock_le i
      _ = (k_tilde : ℝ) * (γ_C * A.singularValue (ρ - 1) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (k_tilde : ℝ) * γ_C * A.singularValue (ρ - 1) ^ 2 := by ring
      _ ≤ (k_tilde : ℝ) * γ_C * ‖A - A.truncatedSVD r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hσ_sq (mul_nonneg (Nat.cast_nonneg _) hγ_nonneg)
      _ = (Real.sqrt ((k_tilde : ℝ) * γ_C) * ‖A - A.truncatedSVD r‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hγ_nonneg)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Lemma 1 (`main.tex` lines 418–423) applied to `\mathsf{PartitionedCSSP}`:
`‖(1 - C * C.pinv) * A‖ ≤ √(k_tilde * γ_C) * ‖A - A.truncatedSVD r‖`. -/
theorem lemma2 {m n ρ r k_tilde : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (part : Fin n → Fin k_tilde)
    (d : Fin k_tilde → ℕ) (hd_card : ∀ i : Fin k_tilde, d i ≤ Fintype.card (BlockCols part i))
    (U : (i : Fin k_tilde) → Matrix (Fin m) (Fin (d i)) ℝ)
    (cssp : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    have hk_pos : 0 < k_tilde := by
      have hn : 0 < n := by
        have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
        omega
      exact Fin.pos (part ⟨0, hn⟩)
    let σ := sortClusterPerm U
    let C := partitionedCSSP A part d hd_card U cssp
    let C_i := fun s : Fin k_tilde ↦ partitionedCSSPLocalMatrix A part d σ cssp hd_card s.1 s.2
    let V_i := fun s : Fin k_tilde ↦ blockMatrix A part (σ s)
    let γ_C : ℝ := Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin k_tilde ↦
        ‖(1 - C_i s * (C_i s).pinv) * V_i s‖ ^ 2 * (A.singularValue (ρ - 1))⁻¹ ^ 2)
    ‖(1 - C * C.pinv) * A‖ ≤ Real.sqrt ((k_tilde : ℝ) * γ_C) * ‖A - A.truncatedSVD r‖ := by
  intro hk_pos σ C C_i V_i γ_C
  let part' : Fin n → Fin k_tilde := fun j ↦ σ.symm (part j)
  have hsub' : ∀ s : Fin k_tilde,
      ∃ f : Fin (d (σ s)) → (Σ t : Fin k_tilde, Fin (d (σ t))),
        C_i s = C.submatrix id f := fun s ↦
    partitionedCSSPLocalMatrix_eq_submatrix A part d hd_card U cssp s
  have hV_eq : ∀ s : Fin k_tilde,
      ‖(1 - C_i s * (C_i s).pinv) * blockMatrix A part' s‖ =
        ‖(1 - C_i s * (C_i s).pinv) * V_i s‖ := by
    intro s
    let e : BlockCols part' s ≃ BlockCols part (σ s) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j, by simpa [part'] using congrArg σ hj⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨j, by simp [part', hj]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
    refine Fintype.sum_equiv e _ _ fun ⟨j, hj⟩ ↦ ?_
    refine Finset.sum_congr rfl fun r' _ ↦ congrArg (· ^ 2) ?_
    simp [Matrix.mul_apply, blockMatrix_apply, V_i, e]
  have hγ_eq : Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      (fun s : Fin k_tilde ↦
        ‖(1 - C_i s * (C_i s).pinv) * blockMatrix A part' s‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2) = γ_C := by
    refine Finset.sup'_congr ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ rfl fun s _ ↦ ?_
    rw [hV_eq s]
  have hmain := lemma2_of_submatrices A hArank hr_pos hr part' C C_i hsub'
  dsimp only at hmain
  simpa only [hγ_eq] using hmain

/-- General submatrix CUR reconstruction error bound (`main.tex` lines 426–433):
for `A` with `A.rank = ρ`, `0 < r < ρ`, column selection `C`, and row selection `R` with middle
factor `M = C.pinv * A * R.pinv`,
`‖A - C * M * R‖ ≤ (√(k₁ * γ_C) + √(k₂ * γ_R)) * ‖A - A.truncatedSVD r‖`. -/
theorem cur_error_bound_of_submatrices {m n ρ r k₁ k₂ : ℕ}
    {ιC ιR : Type*} [Fintype ιC] [Fintype ιR]
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (partC : Fin n → Fin k₁) {dC : Fin k₁ → ℕ}
    (C : Matrix (Fin m) ιC ℝ) (C_i : (i : Fin k₁) → Matrix (Fin m) (Fin (dC i)) ℝ)
    (hC_sub : ∀ i : Fin k₁, ∃ f : Fin (dC i) → ιC, C_i i = C.submatrix id f)
    (partR : Fin m → Fin k₂) {dR : Fin k₂ → ℕ}
    (R : Matrix ιR (Fin n) ℝ) (R_j : (j : Fin k₂) → Matrix (Fin (dR j)) (Fin n) ℝ)
    (hR_sub : ∀ j : Fin k₂, ∃ g : Fin (dR j) → ιR, R_j j = R.submatrix g id) :
    have hk₁ : 0 < k₁ := by
      have hn : 0 < n := by
        have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
        omega
      exact Fin.pos (partC ⟨0, hn⟩)
    have hk₂ : 0 < k₂ := by
      have hm : 0 < m := by
        have hle : A.rank ≤ m := by simpa using A.rank_le_card_height
        omega
      exact Fin.pos (partR ⟨0, hm⟩)
    let γ_C : ℝ := Finset.univ.sup' ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
      (fun i : Fin k₁ ↦
        ‖(1 - C_i i * (C_i i).pinv) * blockMatrix A partC i‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2)
    let γ_R : ℝ := Finset.univ.sup' ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩
      (fun j : Fin k₂ ↦
        ‖(blockMatrix Aᵀ partR j)ᵀ * (1 - (R_j j).pinv * R_j j)‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2)
    ‖A - C * (C.pinv * A * R.pinv) * R‖ ≤
      (Real.sqrt ((k₁ : ℝ) * γ_C) + Real.sqrt ((k₂ : ℝ) * γ_R)) *
        ‖A - A.truncatedSVD r‖ := by
  classical
  intro hk₁ hk₂ γ_C γ_R
  have hcol := lemma2_of_submatrices A hArank hr_pos hr partC C C_i hC_sub
  dsimp only at hcol
  have hAtrank : Aᵀ.rank = ρ := by simpa using hArank
  have hR_subT : ∀ j : Fin k₂,
      ∃ g : Fin (dR j) → ιR, (R_j j)ᵀ = Rᵀ.submatrix id g := by
    intro j
    obtain ⟨g, hg⟩ := hR_sub j
    exact ⟨g, by ext a b; simp [hg]⟩
  have hrow := lemma2_of_submatrices Aᵀ hAtrank hr_pos hr partR Rᵀ (fun j ↦ (R_j j)ᵀ) hR_subT
  dsimp only at hrow
  have hrow_norm : ‖(1 - Rᵀ * Rᵀ.pinv) * Aᵀ‖ = ‖A * (1 - R.pinv * R)‖ := by
    rw [← Matrix.frobenius_norm_transpose (A * (1 - R.pinv * R)), Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, matrix_transpose_pinv R]
  have hj_norm : ∀ j : Fin k₂,
      ‖(1 - (R_j j)ᵀ * (R_j j)ᵀ.pinv) * blockMatrix Aᵀ partR j‖ =
        ‖(blockMatrix Aᵀ partR j)ᵀ * (1 - (R_j j).pinv * R_j j)‖ := by
    intro j
    rw [← Matrix.frobenius_norm_transpose
        ((blockMatrix Aᵀ partR j)ᵀ * (1 - (R_j j).pinv * R_j j)),
      Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, matrix_transpose_pinv (R_j j)]
  have hsv_eq : Aᵀ.singularValue (ρ - 1) = A.singularValue (ρ - 1) :=
    Matrix.singularValue_transpose A (ρ - 1)
  have hγR_eq : Finset.univ.sup' ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩
      (fun j : Fin k₂ ↦
        ‖(1 - (R_j j)ᵀ * (R_j j)ᵀ.pinv) * blockMatrix Aᵀ partR j‖ ^ 2 *
          (Aᵀ.singularValue (ρ - 1))⁻¹ ^ 2) = γ_R := by
    refine Finset.sup'_congr ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩ rfl fun j _ ↦ ?_
    rw [hj_norm j, hsv_eq]
  have htrunc_eq : ‖Aᵀ - Aᵀ.truncatedSVD r‖ = ‖A - A.truncatedSVD r‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (frobenius_norm_transpose_sub_truncatedSVD_sq A r)
  have hrow' : ‖A * (1 - R.pinv * R)‖ ≤ Real.sqrt ((k₂ : ℝ) * γ_R) * ‖A - A.truncatedSVD r‖ := by
    simpa only [hrow_norm, hγR_eq, htrunc_eq] using hrow
  have hsplit : A - C * (C.pinv * A * R.pinv) * R =
      (1 - C * C.pinv) * A + (C * C.pinv) * (A * (1 - R.pinv * R)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have hterm2 : ‖(C * C.pinv) * (A * (1 - R.pinv * R))‖ ≤
      Real.sqrt ((k₂ : ℝ) * γ_R) * ‖A - A.truncatedSVD r‖ :=
    (frobenius_norm_mul_pinv_mul_le C (A * (1 - R.pinv * R))).trans hrow'
  calc ‖A - C * (C.pinv * A * R.pinv) * R‖
      ≤ ‖(1 - C * C.pinv) * A‖ + ‖(C * C.pinv) * (A * (1 - R.pinv * R))‖ := by
          rw [hsplit]
          exact norm_add_le _ _
    _ ≤ Real.sqrt ((k₁ : ℝ) * γ_C) * ‖A - A.truncatedSVD r‖ +
          Real.sqrt ((k₂ : ℝ) * γ_R) * ‖A - A.truncatedSVD r‖ := add_le_add hcol hterm2
    _ = (Real.sqrt ((k₁ : ℝ) * γ_C) + Real.sqrt ((k₂ : ℝ) * γ_R)) *
          ‖A - A.truncatedSVD r‖ := by ring

/-- Partition-agnostic CUR reconstruction error bound (`main.tex` lines 426–433) applied to
`\mathsf{PartitionedCSSP}` on `A` (`A.rank = ρ`, `0 < r < ρ`) and `Aᵀ`. -/
theorem cur_error_bound {m n ρ r k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hArank : A.rank = ρ) (hr_pos : 0 < r) (hr : r < ρ)
    (partC : Fin n → Fin k₁)
    (dC : Fin k₁ → ℕ) (hdC_card : ∀ i : Fin k₁, dC i ≤ Fintype.card (BlockCols partC i))
    (UC : (i : Fin k₁) → Matrix (Fin m) (Fin (dC i)) ℝ)
    (csspC : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p'))
    (partR : Fin m → Fin k₂)
    (dR : Fin k₂ → ℕ) (hdR_card : ∀ j : Fin k₂, dR j ≤ Fintype.card (BlockCols partR j))
    (UR : (j : Fin k₂) → Matrix (Fin n) (Fin (dR j)) ℝ)
    (csspR : ∀ {m' p' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p'],
      Matrix m' p' ℝ → (d' : ℕ) → d' ≤ Fintype.card p' → (Fin d' → p')) :
    have hk₁ : 0 < k₁ := by
      have hn : 0 < n := by
        have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
        omega
      exact Fin.pos (partC ⟨0, hn⟩)
    have hk₂ : 0 < k₂ := by
      have hm : 0 < m := by
        have hle : A.rank ≤ m := by simpa using A.rank_le_card_height
        omega
      exact Fin.pos (partR ⟨0, hm⟩)
    let σC := sortClusterPerm UC
    let C := partitionedCSSP A partC dC hdC_card UC csspC
    let C_i := fun s : Fin k₁ ↦ partitionedCSSPLocalMatrix A partC dC σC csspC hdC_card s.1 s.2
    let V_i := fun s : Fin k₁ ↦ blockMatrix A partC (σC s)
    let σR := sortClusterPerm UR
    let R := (partitionedCSSP Aᵀ partR dR hdR_card UR csspR)ᵀ
    let R_j := fun t : Fin k₂ ↦
      (partitionedCSSPLocalMatrix Aᵀ partR dR σR csspR hdR_card t.1 t.2)ᵀ
    let W_j := fun t : Fin k₂ ↦ (blockMatrix Aᵀ partR (σR t))ᵀ
    let γ_C : ℝ := Finset.univ.sup' ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
      (fun s : Fin k₁ ↦
        ‖(1 - C_i s * (C_i s).pinv) * V_i s‖ ^ 2 * (A.singularValue (ρ - 1))⁻¹ ^ 2)
    let γ_R : ℝ := Finset.univ.sup' ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩
      (fun t : Fin k₂ ↦
        ‖W_j t * (1 - (R_j t).pinv * R_j t)‖ ^ 2 * (A.singularValue (ρ - 1))⁻¹ ^ 2)
    ‖A - C * (C.pinv * A * R.pinv) * R‖ ≤
      (Real.sqrt ((k₁ : ℝ) * γ_C) + Real.sqrt ((k₂ : ℝ) * γ_R)) *
        ‖A - A.truncatedSVD r‖ := by
  intro hk₁ hk₂ σC C C_i V_i σR R R_j W_j γ_C γ_R
  let partC' : Fin n → Fin k₁ := fun j ↦ σC.symm (partC j)
  let partR' : Fin m → Fin k₂ := fun i ↦ σR.symm (partR i)
  have hC_sub : ∀ s : Fin k₁,
      ∃ f : Fin (dC (σC s)) → (Σ t : Fin k₁, Fin (dC (σC t))),
        C_i s = C.submatrix id f := fun s ↦
    partitionedCSSPLocalMatrix_eq_submatrix A partC dC hdC_card UC csspC s
  have hR_sub : ∀ t : Fin k₂,
      ∃ g : Fin (dR (σR t)) → (Σ u : Fin k₂, Fin (dR (σR u))),
        R_j t = R.submatrix g id := by
    intro t
    obtain ⟨g, hg⟩ := partitionedCSSPLocalMatrix_eq_submatrix Aᵀ partR dR hdR_card UR csspR t
    exact ⟨g, by ext a b; exact congrFun (congrFun hg b) a⟩
  have hmain := cur_error_bound_of_submatrices A hArank hr_pos hr partC' C C_i hC_sub
    partR' R R_j hR_sub
  have hVC_eq : ∀ s : Fin k₁,
      ‖(1 - C_i s * (C_i s).pinv) * blockMatrix A partC' s‖ =
        ‖(1 - C_i s * (C_i s).pinv) * V_i s‖ := by
    intro s
    let e : BlockCols partC' s ≃ BlockCols partC (σC s) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j, by simpa [partC'] using congrArg σC hj⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨j, by simp [partC', hj]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
    refine Fintype.sum_equiv e _ _ fun ⟨j, hj⟩ ↦ ?_
    refine Finset.sum_congr rfl fun r' _ ↦ congrArg (· ^ 2) ?_
    simp [Matrix.mul_apply, blockMatrix_apply, V_i, e]
  have hWR_eq : ∀ t : Fin k₂,
      ‖(blockMatrix Aᵀ partR' t)ᵀ * (1 - (R_j t).pinv * R_j t)‖ =
        ‖W_j t * (1 - (R_j t).pinv * R_j t)‖ := by
    intro t
    let e : BlockCols partR' t ≃ BlockCols partR (σR t) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by simpa [partR'] using congrArg σR hi⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, by simp [partR', hi]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Fintype.sum_equiv e _ _ fun ⟨i, hi⟩ ↦ ?_
    refine Finset.sum_congr rfl fun c' _ ↦ congrArg (· ^ 2) ?_
    simp [Matrix.mul_apply, blockMatrix_apply, W_j, e]
  have hγC_eq : Finset.univ.sup' ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
      (fun s : Fin k₁ ↦
        ‖(1 - C_i s * (C_i s).pinv) * blockMatrix A partC' s‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2) = γ_C := by
    refine Finset.sup'_congr ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩ rfl fun s _ ↦ ?_
    rw [hVC_eq s]
  have hγR_eq : Finset.univ.sup' ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩
      (fun t : Fin k₂ ↦
        ‖(blockMatrix Aᵀ partR' t)ᵀ * (1 - (R_j t).pinv * R_j t)‖ ^ 2 *
          (A.singularValue (ρ - 1))⁻¹ ^ 2) = γ_R := by
    refine Finset.sup'_congr ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩ rfl fun t _ ↦ ?_
    rw [hWR_eq t]
  simpa only [hγC_eq, hγR_eq] using hmain

end PartitionAgnosticIDAndCUR

end Papers.arxiv_2403_00121

