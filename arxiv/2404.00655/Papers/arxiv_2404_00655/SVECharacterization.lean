module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.GSVDCharacterization

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Singular Value Expansion Characterization of the GSVD (Theorems 3.1–3.3)

This module formalizes Section 3.2 of `arXiv:2404.00655v1`, establishing under standard Lean
axioms:

1. Fundamental subspace identities for any SVE (`IsSVE.subspace_identities`, Eq. (3.11)) and
   existence of the singular value expansion of the induced operator
   $\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
   (\mathbb{R}^m, \langle \cdot, \cdot \rangle_2)$ (`exists_sve`, Theorem 3.1).
2. $M$-orthonormality of $D.X_1$ under the standing convention $x_i \in \mathcal{R}(M)$ of Eq. (2.4)
   (`PaperGSVD.X₁_isMOrthonormalCols`) and the complete SVE characterizations of $\mathcal{A}$
   and $\mathcal{L}$ along with all four fundamental subspace identities
   (`PaperGSVD.isSVE_A`, `PaperGSVD.isSVE_L`, Theorems 3.2–3.3).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 3.2 (`\label{thm:sve}`, `\label{thm:sve_gsvd1}`, `\label{thm:sve_gsvd2}`,
Eqs. (3.8)–(3.17)).
-/

public section

namespace Papers.arxiv_2404_00655

open scoped Matrix

private lemma mulVec_injective_of_left_mul_eq_one {r n : ℕ}
    {L : Matrix (Fin r) (Fin n) ℝ} {B : Matrix (Fin n) (Fin r) ℝ} (hLB : L * B = 1) :
    Function.Injective B.mulVec := fun c₁ c₂ hc ↦ by
  have hmul := congrArg (L *ᵥ ·) hc
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLB,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul

private lemma rank_eq_card_of_mulVec_injective {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : Function.Injective B.mulVec) : B.rank = n := by
  have hsum := B.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot_of_injective hB, finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_fin] at hsum
  exact hsum

private lemma range_eq_range_of_isMOrthonormalCols {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {W : Matrix (Fin n) (Fin r) ℝ}
    (hMr : M.rank = r) (hW : IsMOrthonormalCols M W) :
    LinearMap.range W.mulVecLin = LinearMap.range M.mulVecLin := by
  have hle : LinearMap.range W.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨c, rfl⟩; have hcomb : W *ᵥ c = ∑ j : Fin r, c j • (fun i ↦ W i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hcomb]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (hW.1 j)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_; rw [← Matrix.rank, ← Matrix.rank, hMr,
    rank_eq_card_of_mulVec_injective (mulVec_injective_of_left_mul_eq_one hW.2)]

private lemma mulVec_submatrix_inj {m r k : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    {f : Fin k → Fin r} (hf : Function.Injective f) (w : Fin k → ℝ)
    (u : Fin r → ℝ) (hu_range : ∀ a : Fin k, u (f a) = w a)
    (hu_zero : ∀ j : Fin r, (∀ a : Fin k, f a ≠ j) → u j = 0) :
    (M.submatrix id f) *ᵥ w = M *ᵥ u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  symm
  calc ∑ j : Fin r, M i j * u j
      = ∑ j ∈ Finset.univ.image f, M i j * u j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        simp [hu_zero j (fun a ha ↦ hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩))]
    _ = ∑ a : Fin k, M i (f a) * u (f a) := Finset.sum_image (fun _ _ _ _ h ↦ hf h)
    _ = ∑ a : Fin k, M i (f a) * w a := Finset.sum_congr rfl fun a _ ↦ by rw [hu_range a]

private lemma mulVec_submatrix_castLE {m r d : ℕ} (hdr : d ≤ r)
    (M : Matrix (Fin m) (Fin r) ℝ) (w : Fin d → ℝ) :
    (M.submatrix id (Fin.castLE hdr)) *ᵥ w =
      M *ᵥ (fun j : Fin r ↦ if hj : j.1 < d then w ⟨j.1, hj⟩ else 0) :=
  mulVec_submatrix_inj M (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)) w _
    (fun a ↦ by simp [a.2]) (fun j hj ↦ by
      simp [show ¬ j.1 < d from fun h ↦ hj ⟨j.1, h⟩ rfl])

private lemma mulVec_submatrix_tail {m r d : ℕ} (hdr : d ≤ r)
    (M : Matrix (Fin m) (Fin r) ℝ) (w : Fin (r - d) → ℝ) :
    (M.submatrix id (fun j : Fin (r - d) ↦ ⟨d + j.1, by omega⟩)) *ᵥ w =
      M *ᵥ (fun j : Fin r ↦ if hj : d ≤ j.1 then w ⟨j.1 - d, by omega⟩ else 0) :=
  mulVec_submatrix_inj M (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)) w _
    (fun a ↦ by
      simp only [Nat.le_add_right, dite_eq_left]; congr 1; exact Fin.ext (by dsimp; omega))
    (fun j hj ↦ by
      simp [show ¬ d ≤ j.1 from fun h ↦ hj ⟨j.1 - d, by omega⟩ (Fin.ext (by dsimp; omega))])

private lemma mul_pinv_mul_gram_mul_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (A * M.pinv * M) * M = A * M := by
  have h1 : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv M).eq
  have h2 : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hpinvT : M.pinvᵀ = M.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, h2] using
      (Matrix.pinv_conjTranspose M).symm
  have hcomm : M.pinv * M = M * M.pinv := by rw [← h1, Matrix.transpose_mul, h2, hpinvT]
  rw [Matrix.mul_assoc A M.pinv M, hcomm, Matrix.mul_assoc A (M * M.pinv) M,
    Matrix.mul_pinv_mul_self]

private lemma sigmaA_eq_diagCos (m r q₁ q₂ : ℕ) (cMid : Fin q₂ → ℝ) (i : Fin m) (j : Fin r) :
    sigmaA m r q₁ q₂ cMid i j = if i.1 = j.1 then gsvdCos r q₁ q₂ cMid j else 0 := by
  rw [sigmaA_apply, gsvdCos_def]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp; omega))

private lemma sigmaL_eq_diagSin (p r q₁ q₂ : ℕ) (sMid : Fin q₂ → ℝ) (i : Fin p) (j : Fin r) :
    sigmaL p r q₁ q₂ sMid i j = if i.1 + r = j.1 + p then gsvdSin r q₁ q₂ sMid j else 0 := by
  rw [sigmaL_apply, gsvdSin_def]
  have hj : j.1 < r := j.2
  split_ifs <;> first | rfl | omega

private lemma antitone_pos_iff_lt_card {r : ℕ} {σ : Fin r → ℝ} (hσ_anti : Antitone σ) :
    let d := (Finset.univ.filter fun i : Fin r ↦ 0 < σ i).card
    ∀ i : Fin r, 0 < σ i ↔ i.1 < d := by
  intro d i; let S := Finset.univ.filter fun j : Fin r ↦ 0 < σ j
  have hdown : ∀ a b : Fin r, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_lt_of_le hb (hσ_anti hab)
  by_cases hne : S.Nonempty
  · let M := S.max' hne; have hS_eq : S = Finset.univ.filter fun x : Fin r ↦ x.1 ≤ M.1 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ S.le_max' x hx, fun hx ↦ hdown x M hx (S.max'_mem hne)⟩
    have hcard : d = M.1 + 1 := by
      change S.card = M.1 + 1; rw [hS_eq]; simpa only [Nat.lt_succ_iff] using
        (Fin.card_filter_val_lt (n := r) (m := M.1 + 1)).trans (min_eq_right M.2)
    rw [hcard, Nat.lt_succ_iff]
    exact ⟨fun hi ↦ S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hi ↦ (Finset.mem_filter.mp (hdown i M hi (S.max'_mem hne))).2⟩
  · have hd0 : d = 0 := by
      change S.card = 0; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    rw [hd0]; exact ⟨fun hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hne,
      fun hi ↦ absurd hi (Nat.not_lt_zero _)⟩

private lemma sigmaMat_mulVec_apply {m r : ℕ} (σ : Fin r → ℝ) (c : Fin r → ℝ) (i : Fin m) :
    ((Matrix.of fun (a : Fin m) (j : Fin r) ↦ if a.1 = j.1 then σ j else 0) *ᵥ c) i =
      if hi : i.1 < r then σ ⟨i.1, hi⟩ * c ⟨i.1, hi⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]; by_cases hi : i.1 < r
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hi⟩
      (fun j _ hj ↦ by simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 by omega]

private lemma sigmaMat_transpose_mulVec_apply {m r : ℕ} (σ : Fin r → ℝ) (b : Fin m → ℝ)
    (j : Fin r) :
    ((Matrix.of fun (a : Fin m) (k : Fin r) ↦ if a.1 = k.1 then σ k else 0)ᵀ *ᵥ b) j =
      if hj : j.1 < m then σ j * b ⟨j.1, hj⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hj : j.1 < m
  · simp only [hj, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨j.1, hj⟩
      (fun a _ ha ↦ by simp [show a.1 ≠ j.1 from fun h ↦ ha (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [show a.1 ≠ j.1 by omega]

private lemma isSVE_of_mul_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin m) (Fin m) ℝ} {σ : Fin r → ℝ}
    (hM : M.PosSemidef) (hMr : M.rank = r)
    (hF : IsMOrthonormalCols M F) (hH : H ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hσ_nonneg : ∀ i : Fin r, 0 ≤ σ i) (hσ_anti : Antitone σ)
    (hAF : A * F = H * Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0) :
    IsSVE A M F H σ := by
  let sigmaMat : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0
  have hMpinv : M.pinv = F * Fᵀ := pinv_eq_mul_transpose_of_isMOrthonormalCols hM hMr hF
  refine ⟨hF, hH, hσ_nonneg, hσ_anti, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩; rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ w) (by
      rw [← mul_pinv_mul_gram_mul_gram A hM.isHermitian, hMpinv, ← Matrix.mul_assoc A F Fᵀ, hAF])
  · intro u; rw [inducedOpAdjointVec_def, Matrix.one_mulVec, hMpinv, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ u) (by
      calc F * Fᵀ * Aᵀ = F * (A * F)ᵀ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = F * sigmaMatᵀ * Hᵀ := by rw [hAF, Matrix.transpose_mul, Matrix.mul_assoc])

private lemma subspace_identities_of_pos_iff_lt {m n r d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {F : Matrix (Fin n) (Fin r) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {σ : Fin r → ℝ}
    (hMr : M.rank = r) (hSVE : IsSVE A M F H σ)
    (hpos_iff : ∀ i : Fin r, 0 < σ i ↔ i.1 < d) (hd_r : d ≤ r) (hd_m : d ≤ m) :
    let F_pos : Matrix (Fin n) (Fin d) ℝ := F.submatrix id (Fin.castLE hd_r)
    let F_zero : Matrix (Fin n) (Fin (r - d)) ℝ :=
      F.submatrix id fun j ↦ ⟨d + j.1, by omega⟩
    let H_pos : Matrix (Fin m) (Fin d) ℝ := H.submatrix id (Fin.castLE hd_m)
    let H_zero : Matrix (Fin m) (Fin (m - d)) ℝ :=
      H.submatrix id fun j ↦ ⟨d + j.1, by omega⟩
    {v ∈ LinearMap.range M.mulVecLin | A *ᵥ v = 0} =
        (LinearMap.range F_zero.mulVecLin : Set (Fin n → ℝ)) ∧
      LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin)) =
        LinearMap.range H_pos.mulVecLin ∧
      {u : Fin m → ℝ | inducedOpAdjointVec M 1 A u = 0} =
        (LinearMap.range H_zero.mulVecLin : Set (Fin m → ℝ)) ∧
      Set.range (inducedOpAdjointVec M 1 A) =
        (LinearMap.range F_pos.mulVecLin : Set (Fin n → ℝ)) := by
  obtain ⟨hF, hH, hσ_nonneg, _, hAv, hAu⟩ := hSVE; dsimp only
  let sigmaMat : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then σ j else 0
  have hFinj : Function.Injective F.mulVec := mulVec_injective_of_left_mul_eq_one hF.2
  have hF_eq_M : LinearMap.range F.mulVecLin = LinearMap.range M.mulVecLin :=
    range_eq_range_of_isMOrthonormalCols hMr hF
  have hH_orth : Hᵀ * H = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hH
  have hH_mul_t : H * Hᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hH
  have hHinj : Function.Injective H.mulVec := mulVec_injective_of_left_mul_eq_one hH_orth
  have hσ_zero : ∀ j : Fin r, ¬ j.1 < d → σ j = 0 := fun j hj ↦
    le_antisymm (not_lt.mp ((hpos_iff j).not.mpr hj)) (hσ_nonneg j)
  have hAFc : ∀ c : Fin r → ℝ, A *ᵥ (F *ᵥ c) = H *ᵥ (sigmaMat *ᵥ c) := fun c ↦ by
    have hmem : F *ᵥ c ∈ LinearMap.range M.mulVecLin := by rw [← hF_eq_M]; exact ⟨c, rfl⟩
    calc A *ᵥ (F *ᵥ c) = ((H * sigmaMat * Fᵀ * M)) *ᵥ (F *ᵥ c) := hAv (F *ᵥ c) hmem
      _ = (H * sigmaMat * (Fᵀ * M * F)) *ᵥ c := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = H *ᵥ (sigmaMat *ᵥ c) := by rw [hF.2, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hAu' : ∀ u : Fin m → ℝ, inducedOpAdjointVec M 1 A u = F *ᵥ (sigmaMatᵀ *ᵥ (Hᵀ *ᵥ u)) :=
    fun u ↦ by rw [hAu u]; simp only [← Matrix.mulVec_mulVec]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨hvM, hvA⟩
      rcases (show v ∈ LinearMap.range F.mulVecLin by rw [hF_eq_M]; exact hvM) with ⟨c, rfl⟩
      rw [Matrix.mulVecLin_apply, hAFc] at hvA
      have hsc : sigmaMat *ᵥ c = 0 := hHinj (hvA.trans (Matrix.mulVec_zero H).symm)
      have hc_zero : ∀ j : Fin r, j.1 < d → c j = 0 := fun j hj ↦ by
        have hi := congrFun hsc ⟨j.1, lt_of_lt_of_le hj hd_m⟩; dsimp [sigmaMat] at hi
        rw [sigmaMat_mulVec_apply, dite_eq_left (lt_of_lt_of_le hj hd_r)] at hi
        exact (mul_eq_zero.mp hi).resolve_left ((hpos_iff j).mpr hj).ne'
      refine ⟨fun k : Fin (r - d) ↦ c ⟨d + k.1, by omega⟩, ?_⟩
      rw [mulVec_submatrix_tail hd_r F]; congr 1; ext j
      by_cases hjd : d ≤ j.1 <;> [simp [hjd]; simp [hjd, hc_zero j (Nat.not_le.mp hjd)]]
    · rintro ⟨c₀, rfl⟩
      let c : Fin r → ℝ := fun j ↦ if hj : d ≤ j.1 then c₀ ⟨j.1 - d, by omega⟩ else 0
      have hsc : sigmaMat *ᵥ c = 0 := by
        ext i; dsimp [sigmaMat, c]; rw [sigmaMat_mulVec_apply]; split_ifs with hi hjd
        · rw [hσ_zero ⟨i.1, hi⟩ (Nat.not_lt.mpr hjd), zero_mul]
        · exact mul_zero _
        · rfl
      refine ⟨?_, by rw [mulVec_submatrix_tail hd_r F c₀, hAFc, hsc, Matrix.mulVec_zero]⟩
      rw [mulVec_submatrix_tail hd_r F c₀]
      change F *ᵥ c ∈ LinearMap.range M.mulVecLin; rw [← hF_eq_M]; exact ⟨c, rfl⟩
  · ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Matrix.mulVecLin_apply]; constructor
    · rintro ⟨v, hvM, rfl⟩
      rw [← hF_eq_M, LinearMap.mem_range] at hvM; rcases hvM with ⟨c, rfl⟩
      rw [Matrix.mulVecLin_apply, hAFc]
      refine ⟨fun k : Fin d ↦ σ (Fin.castLE hd_r k) * c (Fin.castLE hd_r k), ?_⟩
      rw [mulVec_submatrix_castLE hd_m H]; congr 1; ext a
      dsimp [sigmaMat]; rw [sigmaMat_mulVec_apply]; by_cases had : a.1 < d
      · simp only [dite_eq_left had, dite_eq_left (lt_of_lt_of_le had hd_r)]
      · by_cases har : a.1 < r
        · simp [had, har, hσ_zero ⟨a.1, har⟩ had]
        · simp [had, har]
    · rintro ⟨w, rfl⟩
      let c : Fin r → ℝ := fun j ↦ if hj : j.1 < d then (σ j)⁻¹ * w ⟨j.1, hj⟩ else 0
      refine ⟨F *ᵥ c, by rw [← hF_eq_M]; exact ⟨c, rfl⟩, ?_⟩
      rw [hAFc, mulVec_submatrix_castLE hd_m H]; congr 1; ext a
      dsimp [sigmaMat]; rw [sigmaMat_mulVec_apply]; by_cases had : a.1 < d
      · have har : a.1 < r := lt_of_lt_of_le had hd_r
        simp only [dite_eq_left had, dite_eq_left har, c]
        field_simp [((hpos_iff ⟨a.1, har⟩).mpr had).ne']
      · simp [c, had]
  · ext u
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hu; rw [hAu'] at hu; let b : Fin m → ℝ := Hᵀ *ᵥ u
      have hsb : sigmaMatᵀ *ᵥ b = 0 := hFinj (hu.trans (Matrix.mulVec_zero F).symm)
      have hb_zero : ∀ k : Fin d, b (Fin.castLE hd_m k) = 0 := fun k ↦ by
        have hj := congrFun hsb (Fin.castLE hd_r k)
        dsimp only [sigmaMat] at hj; rw [sigmaMat_transpose_mulVec_apply] at hj
        simp only [Fin.val_castLE, dite_eq_left (lt_of_lt_of_le k.2 hd_m)] at hj
        exact (mul_eq_zero.mp hj).resolve_left ((hpos_iff _).mpr k.2).ne'
      refine ⟨fun k : Fin (m - d) ↦ b ⟨d + k.1, by omega⟩, ?_⟩
      rw [mulVec_submatrix_tail hd_m H, show u = H *ᵥ b by simp [b, Matrix.mulVec_mulVec, hH_mul_t]]
      congr 1; ext a; by_cases had : d ≤ a.1
      · simp [had]
      · simp [had, show b a = 0 by simpa using hb_zero ⟨a.1, Nat.not_le.mp had⟩]
    · rintro ⟨b₀, rfl⟩
      let b : Fin m → ℝ := fun a ↦ if ha : d ≤ a.1 then b₀ ⟨a.1 - d, by omega⟩ else 0
      have hsb : sigmaMatᵀ *ᵥ b = 0 := by
        ext j; dsimp only [sigmaMat, b]; rw [sigmaMat_transpose_mulVec_apply]; split_ifs with hj hjd
        · rw [hσ_zero j (Nat.not_lt.mpr hjd), zero_mul]; rfl
        · exact mul_zero _
        · rfl
      rw [hAu', mulVec_submatrix_tail hd_m H b₀, Matrix.mulVec_mulVec b Hᵀ H,
        hH_orth, Matrix.one_mulVec, hsb, Matrix.mulVec_zero]
  · ext v; simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨u, rfl⟩; rw [hAu']; let b : Fin m → ℝ := Hᵀ *ᵥ u
      refine ⟨fun k : Fin d ↦ σ (Fin.castLE hd_r k) * b (Fin.castLE hd_m k), ?_⟩
      rw [mulVec_submatrix_castLE hd_r F]; congr 1; ext j
      dsimp only [sigmaMat]; rw [sigmaMat_transpose_mulVec_apply]; by_cases hjd : j.1 < d
      · simp only [dite_eq_left hjd, dite_eq_left (lt_of_lt_of_le hjd hd_m)]; rfl
      · simp [hjd, hσ_zero j hjd]
    · rintro ⟨w, rfl⟩
      let b : Fin m → ℝ := fun a ↦
        if ha : a.1 < d then (σ ⟨a.1, lt_of_lt_of_le ha hd_r⟩)⁻¹ * w ⟨a.1, ha⟩ else 0
      refine ⟨H *ᵥ b, ?_⟩; rw [hAu', Matrix.mulVec_mulVec b Hᵀ H, hH_orth, Matrix.one_mulVec,
        mulVec_submatrix_castLE hd_r F]
      congr 1; ext j; dsimp only [sigmaMat]; rw [sigmaMat_transpose_mulVec_apply]
      by_cases hjd : j.1 < d
      · have hσ_eq : (⟨j.1, lt_of_lt_of_le hjd hd_r⟩ : Fin r) = j := Fin.ext rfl
        simp only [dite_eq_left hjd, dite_eq_left (lt_of_lt_of_le hjd hd_m), b, hσ_eq]
        field_simp [((hpos_iff j).mpr hjd).ne']
      · simp [b, hjd]

/-- **Four fundamental subspace identities (eq. (3.11))** for any singular value expansion
$\mathcal{A} \sim H \Sigma F^\top$ of rank $d = \#\{i : \sigma_i > 0\}$. -/
theorem IsSVE.subspace_identities {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {F : Matrix (Fin n) (Fin r) ℝ} {H : Matrix (Fin m) (Fin m) ℝ} {σ : Fin r → ℝ}
    (hMr : M.rank = r) (hSVE : IsSVE A M F H σ)
    (hσ_bound : ∀ i : Fin r, 0 < σ i → i.1 < m) :
    let d := (Finset.univ.filter fun i : Fin r ↦ 0 < σ i).card
    ∃ (hd_r : d ≤ r) (hd_m : d ≤ m),
      let F_pos : Matrix (Fin n) (Fin d) ℝ := F.submatrix id (Fin.castLE hd_r)
      let F_zero : Matrix (Fin n) (Fin (r - d)) ℝ := F.submatrix id fun j ↦ ⟨d + j.1, by omega⟩
      let H_pos : Matrix (Fin m) (Fin d) ℝ := H.submatrix id (Fin.castLE hd_m)
      let H_zero : Matrix (Fin m) (Fin (m - d)) ℝ := H.submatrix id fun j ↦ ⟨d + j.1, by omega⟩
      {v ∈ LinearMap.range M.mulVecLin | A *ᵥ v = 0} =
          (LinearMap.range F_zero.mulVecLin : Set (Fin n → ℝ)) ∧
        LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin)) =
          LinearMap.range H_pos.mulVecLin ∧
        {u : Fin m → ℝ | inducedOpAdjointVec M 1 A u = 0} =
          (LinearMap.range H_zero.mulVecLin : Set (Fin m → ℝ)) ∧
        Set.range (inducedOpAdjointVec M 1 A) =
          (LinearMap.range F_pos.mulVecLin : Set (Fin n → ℝ)) := by
  intro d; have hpos_iff : ∀ i : Fin r, 0 < σ i ↔ i.1 < d := antitone_pos_iff_lt_card hSVE.2.2.2.1
  have hd_r : d ≤ r := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin r ↦ 0 < σ i)
  have hd_m : d ≤ m := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have := hσ_bound ⟨d - 1, by omega⟩ ((hpos_iff ⟨d - 1, by omega⟩).mpr (by dsimp; omega))
      dsimp at this; omega
  exact ⟨hd_r, hd_m, subspace_identities_of_pos_iff_lt hMr hSVE hpos_iff hd_r hd_m⟩

/-- **Theorem 3.1 (`\label{thm:sve}`)**: For any $A \in \mathbb{R}^{m \times n}$ and symmetric
positive semidefinite $M \in \mathbb{R}^{n \times n}$ of rank $r$, the induced operator
$\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^m, \langle \cdot, \cdot \rangle_2)$ admits a singular value expansion
$\mathcal{A} \sim H \Sigma F^\top$ together with the four fundamental subspace identities
(`IsSVE.subspace_identities`). -/
theorem exists_sve {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hMr : M.rank = r) :
    ∃ (F : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) (σ : Fin r → ℝ),
      IsSVE A M F H σ ∧ (∀ i : Fin r, 0 < σ i → i.1 < m) := by
  let hH : M.IsHermitian := hM.isHermitian; let ev : Fin n → ℝ := hH.eigenvalues
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hM_spec : M = Q * Matrix.diagonal ev * Qᵀ := by
    have hst := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hst
    have hcomp : (RCLike.ofReal ∘ ev : Fin n → ℝ) = ev := funext fun _ ↦ rfl
    simpa only [Q, ev, hcomp, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hst
  have hcard_eq : Fintype.card {i : Fin n // ev i ≠ 0} = r :=
    hH.rank_eq_card_non_zero_eigs.symm.trans hMr
  let e : Fin r ≃ {i : Fin n // ev i ≠ 0} := (Fintype.equivFinOfCardEq hcard_eq).symm
  have hev_pos : ∀ j : Fin r, 0 < ev (e j).1 :=
    fun j ↦ lt_of_le_of_ne (hM.eigenvalues_nonneg _) (Ne.symm (e j).2)
  have hsqrt_pos : ∀ j : Fin r, 0 < Real.sqrt (ev (e j).1) := fun j ↦ Real.sqrt_pos.mpr (hev_pos j)
  have hsqrt_sq : ∀ j : Fin r, Real.sqrt (ev (e j).1) * Real.sqrt (ev (e j).1) = ev (e j).1 :=
    fun j ↦ Real.mul_self_sqrt (hev_pos j).le
  let W_r : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ Q i (e j).1 * (Real.sqrt (ev (e j).1))⁻¹
  have hMWr : ∀ (row : Fin n) (j : Fin r),
      (M * W_r) row j = Q row (e j).1 * Real.sqrt (ev (e j).1) := fun row j ↦ by
    have hQWr : ∀ k : Fin n,
        (Qᵀ * W_r) k j = if k = (e j).1 then (Real.sqrt (ev (e j).1))⁻¹ else 0 := fun k ↦ by
      have hk := congrFun (congrFun hQ_orth k) (e j).1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, W_r, Matrix.of_apply,
        Matrix.one_apply] at hk ⊢
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hk]
      by_cases hkj : k = (e j).1 <;> simp [hkj]
    rw [show M * W_r = Q * (Matrix.diagonal ev * (Qᵀ * W_r)) by
      rw [hM_spec]; simp only [Matrix.mul_assoc], Matrix.mul_apply, Finset.sum_eq_single (e j).1]
    · simp only [Matrix.mul_apply, Matrix.diagonal_apply, hQWr]
      rw [Finset.sum_eq_single (e j).1 (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; nth_rw 1 [← hsqrt_sq j]; field_simp [(hsqrt_pos j).ne']
    · intro k _ hk; simp [Matrix.mul_apply, Matrix.diagonal_apply, hQWr, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWr_orth : IsMOrthonormalCols M W_r := by
    refine ⟨fun j ↦ ⟨W_r *ᵥ Pi.single j (ev (e j).1)⁻¹, funext fun row ↦ ?_⟩, ?_⟩
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hMWr, W_r, Matrix.of_apply]
      nth_rw 2 [← hsqrt_sq j]; field_simp [(hsqrt_pos j).ne']
    · ext a b; rw [Matrix.mul_assoc]; have hab := congrFun (congrFun hQ_orth (e a).1) (e b).1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hMWr, W_r,
        Matrix.of_apply, Matrix.one_apply] at hab ⊢
      rw [show (∑ row : Fin n, Q row (e a).1 * (Real.sqrt (ev (e a).1))⁻¹ *
            (Q row (e b).1 * Real.sqrt (ev (e b).1))) = (Real.sqrt (ev (e a).1))⁻¹ *
              Real.sqrt (ev (e b).1) * ∑ row : Fin n, Q row (e a).1 * Q row (e b).1 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun row _ ↦ by ring, hab]
      by_cases h : a = b
      · subst h; simp [(hsqrt_pos a).ne']
      · simp [h, show (e a).1 ≠ (e b).1 from fun h' ↦ h (e.injective (Subtype.ext h'))]
  obtain ⟨D, hH_orth, hVr_orth, hs_nonneg, hs_anti, hAWr⟩ := Matrix.exists_fullSVD (A * W_r)
  have hVr_t : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hVr_orth
  let F : Matrix (Fin n) (Fin r) ℝ := W_r * D.V; let H : Matrix (Fin m) (Fin m) ℝ := D.U
  let σ : Fin r → ℝ := fun j ↦ if hj : j.1 < min m r then D.s ⟨j.1, hj⟩ else 0
  have hF_orth : IsMOrthonormalCols M F := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hcol : (fun i ↦ F i j) = ∑ k : Fin r, D.V k j • (fun i ↦ W_r i k) := by
        ext i; simp [F, Matrix.mul_apply, mul_comm]
      rw [hcol]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (D.V k j) (hWr_orth.1 k)
    · rw [show Fᵀ * M * F = D.Vᵀ * (W_rᵀ * M * W_r) * D.V by
        simp only [F, Matrix.transpose_mul, Matrix.mul_assoc], hWr_orth.2, Matrix.mul_one, hVr_t]
  have hsigma_eq : Matrix.of (fun (i : Fin m) (j : Fin r) ↦ if i.1 = j.1 then σ j else 0) =
      D.sigmaMatrix := by
    ext i j; simp only [Matrix.of_apply, Matrix.FullSVD.sigmaMatrix_apply, σ]
    by_cases hij : i.1 = j.1
    · simp [hij, show j.1 < m from hij ▸ i.2]
    · simp [hij]
  have hAF : A * F = H * D.sigmaMatrix := by
    rw [show A * F = (A * W_r) * D.V by simp only [F, Matrix.mul_assoc], hAWr]
    change (H * D.sigmaMatrix * D.Vᵀ) * D.V = H * D.sigmaMatrix
    simp only [Matrix.mul_assoc, hVr_t, Matrix.mul_one]
  refine ⟨F, H, σ, isSVE_of_mul_eq hM hMr hF_orth hH_orth (fun j ↦ ?_) (fun i j hij ↦ ?_)
    (hAF.trans (congrArg (H * ·) hsigma_eq.symm)), fun j hj ↦ ?_⟩
  · dsimp [σ]; split_ifs <;> [exact hs_nonneg _; exact le_rfl]
  · dsimp [σ]; by_cases hj : j.1 < min m r
    · have hi : i.1 < min m r := lt_of_le_of_lt (Fin.le_def.mp hij) hj
      simp only [dite_eq_left hi, dite_eq_left hj]
      exact hs_anti (Fin.mk_le_mk.mpr (Fin.le_def.mp hij))
    · simp only [hj, ↓reduceDIte]; split_ifs <;> [exact hs_nonneg _; exact le_rfl]
  · dsimp [σ] at hj; split_ifs at hj with hmin
    · exact lt_of_lt_of_le hmin (min_le_left m r)
    · simp at hj

private lemma range_submatrix_cols_eq {m r k₁ k₂ : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (f : Fin k₁ → Fin r) (g : Fin k₂ → Fin r)
    (hfg : ∀ a : Fin k₁, ∃ b : Fin k₂, f a = g b)
    (hgf : ∀ b : Fin k₂, ∃ a : Fin k₁, g b = f a) :
    LinearMap.range (B.submatrix id f).mulVecLin =
      LinearMap.range (B.submatrix id g).mulVecLin := by
  have hle : ∀ {p q : ℕ} (u : Fin p → Fin r) (v : Fin q → Fin r), (∀ a, ∃ b, u a = v b) →
      LinearMap.range (B.submatrix id u).mulVecLin ≤
        LinearMap.range (B.submatrix id v).mulVecLin := by
    intro p q u v huv y ⟨c, hc⟩; have hcomb : (B.submatrix id u) *ᵥ c =
        ∑ a : Fin p, c a • fun i ↦ (B.submatrix id u) i a :=
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [← hc, Matrix.mulVecLin_apply, hcomb]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (c a) ?_
    rcases huv a with ⟨b, hb⟩
    exact ⟨Pi.single b 1, funext fun i ↦ by simp [Matrix.mulVec_single, hb]⟩
  exact le_antisymm (hle f g hfg) (hle g f hgf)

/-- Under the standing range condition `x_i ∈ range M` for `1 ≤ i ≤ r` (Eq. (2.4)), the leading
block `D.X₁` of any `D : PaperGSVD A L` has $M$-orthonormal columns in $\mathcal{R}(M)$ for
$M = A^\top A + L^\top L$. -/
theorem PaperGSVD.X₁_isMOrthonormalCols {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L)
    (hx : ∀ j : Fin D.rank, (fun i ↦ D.X₁ i j) ∈ LinearMap.range (Aᵀ * A + Lᵀ * L).mulVecLin) :
    IsMOrthonormalCols (Aᵀ * A + Lᵀ * L) D.X₁ := by
  refine ⟨hx, ?_⟩
  obtain ⟨hAX₁, hLX₁⟩ := D.mul_X₁_eq
  calc D.X₁ᵀ * (Aᵀ * A + Lᵀ * L) * D.X₁
      = (A * D.X₁)ᵀ * (A * D.X₁) + (L * D.X₁)ᵀ * (L * D.X₁) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
          rw [hAX₁, hLX₁, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc D.P_Aᵀ D.P_A,
            (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth, Matrix.one_mul,
            ← Matrix.mul_assoc D.P_Lᵀ D.P_L,
            (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth, Matrix.one_mul]
          exact D.sigmaA_transpose_mul_self_add_sigmaL

/-- **Theorem 3.2 (`\label{thm:sve_gsvd1}`)**: Given a GSVD `D : PaperGSVD A L` satisfying the
standing range convention $x_i \in \mathcal{R}(M)$ (`1 ≤ i ≤ r`, Eq. (2.4)) for
$M = A^\top A + L^\top L$, the induced operator
$\mathcal{A} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^m, \langle \cdot, \cdot \rangle_2)$ has the singular value expansion
$\mathcal{A} \sim P_A \Sigma_A X_1^\top$, and the four subspace identities `\label{q11}`
hold: $\mathrm{ker}(\mathcal{A}) = \mathcal{R}(X_3)$,
$\mathrm{im}(\mathcal{A}) = \mathcal{R}((P_{A1}\ P_{A2}))$,
$\mathrm{ker}(\mathcal{A}^*) = \mathcal{R}(P_{A3})$, and
$\mathrm{im}(\mathcal{A}^*) = \mathcal{R}((X_1\ X_2))$. -/
theorem PaperGSVD.isSVE_A {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L)
    (hx : ∀ j : Fin D.rank, (fun i ↦ D.X₁ i j) ∈ LinearMap.range (Aᵀ * A + Lᵀ * L).mulVecLin) :
    let M := Aᵀ * A + Lᵀ * L
    IsSVE A M D.X₁ D.P_A (gsvdCos D.rank D.q₁ D.q₂ D.cMid) ∧
      let X₃ : Matrix (Fin n) (Fin D.q₃) ℝ :=
        D.X₁.submatrix id fun j ↦ ⟨D.q₁ + D.q₂ + j.1, by rw [PaperGSVD.rank_def]; omega⟩
      let X₁₂ : Matrix (Fin n) (Fin (D.q₁ + D.q₂)) ℝ :=
        D.X₁.submatrix id (Fin.castLE (by rw [PaperGSVD.rank_def]; omega))
      let P_A12 : Matrix (Fin m) (Fin (D.q₁ + D.q₂)) ℝ :=
        D.P_A.submatrix id (Fin.castLE D.le_m)
      let P_A3 : Matrix (Fin m) (Fin (m - (D.q₁ + D.q₂))) ℝ :=
        D.P_A.submatrix id fun j ↦ ⟨D.q₁ + D.q₂ + j.1, by have := D.le_m; omega⟩
      {v ∈ LinearMap.range M.mulVecLin | A *ᵥ v = 0} =
          (LinearMap.range X₃.mulVecLin : Set (Fin n → ℝ)) ∧
        LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range M.mulVecLin)) =
          LinearMap.range P_A12.mulVecLin ∧
        {u : Fin m → ℝ | inducedOpAdjointVec M 1 A u = 0} =
          (LinearMap.range P_A3.mulVecLin : Set (Fin m → ℝ)) ∧
        Set.range (inducedOpAdjointVec M 1 A) =
          (LinearMap.range X₁₂.mulVecLin : Set (Fin n → ℝ)) := by
  intro M
  have hX₁_orth : IsMOrthonormalCols M D.X₁ := D.X₁_isMOrthonormalCols hx
  have hAX₁ : A * D.X₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid := D.mul_X₁_eq.1
  obtain ⟨_, hM_psd, hM_rank, _⟩ := gram_stack_posSemidef_and_rank A L
  have hMr : M.rank = D.rank := by rw [hM_rank, D.rank_eq, PaperGSVD.rank_def]
  have hsigma_eq : Matrix.of (fun (i : Fin m) (j : Fin D.rank) ↦
      if i.1 = j.1 then gsvdCos D.rank D.q₁ D.q₂ D.cMid j else 0) =
      sigmaA m D.rank D.q₁ D.q₂ D.cMid :=
    Matrix.ext fun i j ↦ (sigmaA_eq_diagCos m D.rank D.q₁ D.q₂ D.cMid i j).symm
  have hSVE : IsSVE A M D.X₁ D.P_A (gsvdCos D.rank D.q₁ D.q₂ D.cMid) :=
    isSVE_of_mul_eq hM_psd hMr hX₁_orth D.P_A_mem_orth D.gsvdCos_nonneg D.gsvdCos_anti
      (hAX₁.trans (congrArg (D.P_A * ·) hsigma_eq.symm))
  have hcos_pos_iff : ∀ j : Fin D.rank,
      0 < gsvdCos D.rank D.q₁ D.q₂ D.cMid j ↔ j.1 < D.q₁ + D.q₂ := by
    intro j; by_cases h₁ : j.1 < D.q₁
    · simp [h₁, show j.1 < D.q₁ + D.q₂ by omega]
    · by_cases h₂ : j.1 < D.q₁ + D.q₂
      · rw [gsvdCos_of_mid D.cMid (Nat.not_lt.mp h₁) h₂]
        exact iff_of_true (D.mid_spec ⟨j.1 - D.q₁, by omega⟩).1 h₂
      · rw [gsvdCos_of_ge D.cMid (Nat.not_lt.mp h₂)]; exact iff_of_false (lt_irrefl 0) h₂
  have hr_def : D.rank = D.q₁ + D.q₂ + D.q₃ := PaperGSVD.rank_def D
  obtain ⟨h1, h2, h3, h4⟩ := subspace_identities_of_pos_iff_lt hMr hSVE hcos_pos_iff
    (by rw [hr_def]; omega) D.le_m
  have hX₃_eq := range_submatrix_cols_eq D.X₁
    (fun j : Fin (D.rank - (D.q₁ + D.q₂)) ↦ ⟨D.q₁ + D.q₂ + j.1, by omega⟩)
    (fun j : Fin D.q₃ ↦ ⟨D.q₁ + D.q₂ + j.1, by omega⟩)
    (fun a ↦ ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩) (fun b ↦ ⟨⟨b.1, by omega⟩, Fin.ext rfl⟩)
  exact ⟨hSVE, h1.trans (congrArg SetLike.coe hX₃_eq), h2, h3, h4⟩

/-- Column permutation on `Fin p` bringing the last `q₂ + q₃` columns of $P_L$ to the front in
reverse order so that the singular values of $\mathcal{L}$ appear in nonincreasing order. -/
@[expose] def permL_equiv {p q₂ q₃ : ℕ} (hlep : q₂ + q₃ ≤ p) : Fin p ≃ Fin p where
  toFun j :=
    if hj : j.1 < q₂ + q₃ then ⟨p - 1 - j.1, by omega⟩ else ⟨j.1 - (q₂ + q₃), by omega⟩
  invFun j :=
    if hj : p - (q₂ + q₃) ≤ j.1 then ⟨p - 1 - j.1, by omega⟩ else ⟨j.1 + (q₂ + q₃), by omega⟩
  left_inv j := by
    ext; by_cases hj : j.1 < q₂ + q₃
    · simp [hj, show p - (q₂ + q₃) ≤ p - 1 - j.1 by omega]; omega
    · simp [hj, show ¬ p - (q₂ + q₃) ≤ j.1 - (q₂ + q₃) by omega]; omega
  right_inv j := by
    ext; by_cases hj : p - (q₂ + q₃) ≤ j.1
    · simp [hj, show p - 1 - j.1 < q₂ + q₃ by omega]; omega
    · simp [hj, show ¬ j.1 + (q₂ + q₃) < q₂ + q₃ by omega]

@[simp, grind =]
theorem permL_equiv_apply {p q₂ q₃ : ℕ} (hlep : q₂ + q₃ ≤ p) (j : Fin p) :
    permL_equiv hlep j =
      if hj : j.1 < q₂ + q₃ then ⟨p - 1 - j.1, by omega⟩ else ⟨j.1 - (q₂ + q₃), by omega⟩ :=
  rfl

/-- **Theorem 3.3 (`\label{thm:sve_gsvd2}`)**: Given a GSVD `D : PaperGSVD A L` satisfying the
standing range convention $x_i \in \mathcal{R}(M)$ (`1 ≤ i ≤ r`, Eq. (2.4)) for
$M = A^\top A + L^\top L$, the induced operator
$\mathcal{L} : (\mathcal{R}(M), \langle \cdot, \cdot \rangle_M) \to
(\mathbb{R}^p, \langle \cdot, \cdot \rangle_2)$ has the singular value expansion
$\mathcal{L} \sim P_L \Sigma_L X_1^\top$ (equivalently
`IsSVE L M X₁_rev P_L_rev (fun j ↦ gsvdSin D.rank D.q₁ D.q₂ D.sMid j.rev)` in nonincreasing
singular-value order), and the four subspace identities `\label{q22}` hold:
$\mathrm{ker}(\mathcal{L}) = \mathcal{R}(X_1)$,
$\mathrm{im}(\mathcal{L}) = \mathcal{R}((P_{L2}\ P_{L3}))$,
$\mathrm{ker}(\mathcal{L}^*) = \mathcal{R}(P_{L1})$, and
$\mathrm{im}(\mathcal{L}^*) = \mathcal{R}((X_2\ X_3))$. -/
theorem PaperGSVD.isSVE_L {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L)
    (hx : ∀ j : Fin D.rank, (fun i ↦ D.X₁ i j) ∈ LinearMap.range (Aᵀ * A + Lᵀ * L).mulVecLin) :
    let M := Aᵀ * A + Lᵀ * L
    (∀ v ∈ LinearMap.range M.mulVecLin,
      L *ᵥ v = (D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid * D.X₁ᵀ * M) *ᵥ v) ∧
      (∀ u : Fin p → ℝ,
        inducedOpAdjointVec M 1 L u =
          (D.X₁ * (sigmaL p D.rank D.q₁ D.q₂ D.sMid)ᵀ * D.P_Lᵀ) *ᵥ u) ∧
      (let permL : Fin p ≃ Fin p := permL_equiv D.le_p
      IsSVE L M (D.X₁.submatrix id Fin.rev) (D.P_L.submatrix id permL)
        (fun j ↦ gsvdSin D.rank D.q₁ D.q₂ D.sMid j.rev)) ∧
      let X₁_blk : Matrix (Fin n) (Fin D.q₁) ℝ :=
        D.X₁.submatrix id (Fin.castLE (by rw [PaperGSVD.rank_def]; omega))
      let X₂₃ : Matrix (Fin n) (Fin (D.q₂ + D.q₃)) ℝ :=
        D.X₁.submatrix id fun j ↦ ⟨D.q₁ + j.1, by rw [PaperGSVD.rank_def]; omega⟩
      let P_L1 : Matrix (Fin p) (Fin (p - (D.q₂ + D.q₃))) ℝ :=
        D.P_L.submatrix id (Fin.castLE (by omega))
      let P_L23 : Matrix (Fin p) (Fin (D.q₂ + D.q₃)) ℝ :=
        D.P_L.submatrix id fun j ↦ ⟨p - (D.q₂ + D.q₃) + j.1, by have := D.le_p; omega⟩
      {v ∈ LinearMap.range M.mulVecLin | L *ᵥ v = 0} =
          (LinearMap.range X₁_blk.mulVecLin : Set (Fin n → ℝ)) ∧
        LinearMap.range (L.mulVecLin.domRestrict (LinearMap.range M.mulVecLin)) =
          LinearMap.range P_L23.mulVecLin ∧
        {u : Fin p → ℝ | inducedOpAdjointVec M 1 L u = 0} =
          (LinearMap.range P_L1.mulVecLin : Set (Fin p → ℝ)) ∧
        Set.range (inducedOpAdjointVec M 1 L) =
          (LinearMap.range X₂₃.mulVecLin : Set (Fin n → ℝ)) := by
  intro M
  have hX₁_orth : IsMOrthonormalCols M D.X₁ := D.X₁_isMOrthonormalCols hx
  have hLX₁ : L * D.X₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid := D.mul_X₁_eq.2
  obtain ⟨_, hM_psd, hM_rank, _⟩ := gram_stack_posSemidef_and_rank A L
  have hMr : M.rank = D.rank := by rw [hM_rank, D.rank_eq, PaperGSVD.rank_def]
  have hr_def : D.rank = D.q₁ + D.q₂ + D.q₃ := PaperGSVD.rank_def D
  have hlep : D.q₂ + D.q₃ ≤ p := D.le_p; let permL : Fin p ≃ Fin p := permL_equiv D.le_p
  let Xrev : Matrix (Fin n) (Fin D.rank) ℝ := D.X₁.submatrix id Fin.rev
  let PLrev : Matrix (Fin p) (Fin p) ℝ := D.P_L.submatrix id permL
  let σrev : Fin D.rank → ℝ := fun j ↦ gsvdSin D.rank D.q₁ D.q₂ D.sMid j.rev
  let sigmaMatRev : Matrix (Fin p) (Fin D.rank) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then σrev j else 0
  have hXrev_orth : IsMOrthonormalCols M Xrev := by
    refine ⟨fun j ↦ hX₁_orth.1 j.rev, Matrix.ext fun a b ↦ ?_⟩
    simpa only [Xrev, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.rev_inj] using congrFun (congrFun hX₁_orth.2 a.rev) b.rev
  have hPLrev_orth : PLrev ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    have hPL : D.P_Lᵀ * D.P_L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth
    rw [Matrix.mem_orthogonalGroup_iff']; ext a b
    simpa only [PLrev, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, permL.injective.eq_iff] using congrFun (congrFun hPL (permL a)) (permL b)
  have hmid : PLrev * sigmaMatRev =
      (D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid).submatrix id Fin.rev := by
    ext i j; rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    have hrev_val : j.rev.1 = D.rank - 1 - j.1 := by rw [Fin.val_rev]; omega
    by_cases hj : j.1 < D.q₂ + D.q₃
    · have hjp : j.1 < p := lt_of_lt_of_le hj hlep
      have hperm : permL ⟨j.1, hjp⟩ = ⟨p - 1 - j.1, by omega⟩ := by
        simp [permL, permL_equiv_apply, hj]
      rw [Finset.sum_eq_single ⟨j.1, hjp⟩]
      · rw [Finset.sum_eq_single ⟨p - 1 - j.1, by omega⟩]
        · simp only [PLrev, Matrix.submatrix_apply, id_eq, hperm, sigmaMatRev, Matrix.of_apply,
            ↓reduceIte, σrev, sigmaL_eq_diagSin]
          simp [show (⟨p - 1 - j.1, by omega⟩ : Fin p).1 + D.rank = j.rev.1 + p by dsimp; omega]
        · intro k _ hk; have hne : k.1 + D.rank ≠ j.rev.1 + p :=
            fun h ↦ hk (Fin.ext (by dsimp; omega))
          rw [sigmaL_eq_diagSin]; simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [sigmaMatRev, show k.1 ≠ j.1 from fun h ↦ hk (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hσ0 : σrev j = 0 := gsvdSin_of_lt D.sMid (by omega)
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro k _; rw [sigmaL_eq_diagSin]
        simp [show gsvdSin D.rank D.q₁ D.q₂ D.sMid j.rev = 0 from hσ0]
      · intro k _; simp [sigmaMatRev, hσ0]
  have hLXrev : L * Xrev = PLrev * sigmaMatRev := by
    rw [hmid]; ext i j; simpa [Xrev, Matrix.mul_apply] using congrFun (congrFun hLX₁ i) j.rev
  have hProd_eq :
      PLrev * sigmaMatRev * Xrevᵀ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid * D.X₁ᵀ := by
    rw [hmid]; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Xrev]
  have hSVE_rev : IsSVE L M Xrev PLrev σrev :=
    isSVE_of_mul_eq hM_psd hMr hXrev_orth hPLrev_orth (fun j ↦ D.gsvdSin_nonneg j.rev)
      (fun i j hij ↦ D.gsvdSin_mono (Fin.rev_le_rev.mpr hij)) hLXrev
  have hLv : ∀ v ∈ LinearMap.range M.mulVecLin,
      L *ᵥ v = (D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid * D.X₁ᵀ * M) *ᵥ v := fun v hv ↦ by
    have h := hSVE_rev.2.2.2.2.1 v hv
    change L *ᵥ v = (PLrev * sigmaMatRev * Xrevᵀ * M) *ᵥ v at h; rwa [hProd_eq] at h
  have hLu : ∀ u : Fin p → ℝ, inducedOpAdjointVec M 1 L u =
      (D.X₁ * (sigmaL p D.rank D.q₁ D.q₂ D.sMid)ᵀ * D.P_Lᵀ) *ᵥ u := fun u ↦ by
    have h := hSVE_rev.2.2.2.2.2 u; change inducedOpAdjointVec M 1 L u =
      (Xrev * sigmaMatRevᵀ * PLrevᵀ) *ᵥ u at h
    rwa [show Xrev * sigmaMatRevᵀ * PLrevᵀ = D.X₁ * (sigmaL p D.rank D.q₁ D.q₂ D.sMid)ᵀ *
      D.P_Lᵀ by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        using congrArg Matrix.transpose hProd_eq] at h
  have hsin_pos_iff : ∀ j : Fin D.rank, 0 < σrev j ↔ j.1 < D.q₂ + D.q₃ := fun j ↦ by
    have hrev_val : j.rev.1 = D.rank - 1 - j.1 := by rw [Fin.val_rev]; omega
    by_cases hj : j.1 < D.q₂ + D.q₃
    · dsimp [σrev]; by_cases hmid : j.rev.1 < D.q₁ + D.q₂
      · rw [gsvdSin_of_mid D.sMid (by omega) hmid]
        exact iff_of_true (D.mid_spec ⟨j.rev.1 - D.q₁, by omega⟩).2.2.1 hj
      · rw [gsvdSin_of_ge D.sMid (Nat.not_lt.mp hmid)]; exact iff_of_true zero_lt_one hj
    · dsimp [σrev]; rw [gsvdSin_of_lt D.sMid (by omega)]; exact iff_of_false (lt_irrefl 0) hj
  have hd_r : D.q₂ + D.q₃ ≤ D.rank := by rw [hr_def]; omega
  obtain ⟨h1, h2, h3, h4⟩ :=
    subspace_identities_of_pos_iff_lt hMr hSVE_rev hsin_pos_iff hd_r D.le_p
  dsimp only [Xrev, PLrev] at h1 h2 h3 h4
  rw [Matrix.submatrix_submatrix] at h1 h2 h3 h4; simp only [Function.id_comp] at h1 h2 h3 h4
  have hX1_eq := range_submatrix_cols_eq D.X₁
    (Fin.rev ∘ fun j : Fin (D.rank - (D.q₂ + D.q₃)) ↦ ⟨D.q₂ + D.q₃ + j.1, by omega⟩)
    (Fin.castLE (n := D.q₁) (by rw [hr_def]; omega))
    (fun a ↦ ⟨⟨D.rank - 1 - (D.q₂ + D.q₃ + a.1), by omega⟩, Fin.ext (by simp; omega)⟩)
    (fun b ↦ ⟨⟨D.rank - 1 - b.1 - (D.q₂ + D.q₃), by omega⟩, Fin.ext (by simp; omega)⟩)
  have hPL23_eq := range_submatrix_cols_eq D.P_L (permL ∘ Fin.castLE D.le_p)
    (fun j : Fin (D.q₂ + D.q₃) ↦ ⟨p - (D.q₂ + D.q₃) + j.1, by omega⟩)
    (fun a ↦ ⟨⟨D.q₂ + D.q₃ - 1 - a.1, by omega⟩, Fin.ext (by simp [permL, a.2]; omega)⟩)
    (fun b ↦ ⟨⟨D.q₂ + D.q₃ - 1 - b.1, by omega⟩, Fin.ext (by
      simp [permL, show D.q₂ + D.q₃ - 1 - b.1 < D.q₂ + D.q₃ by omega]; omega)⟩)
  have hPL1_eq := range_submatrix_cols_eq D.P_L
    (permL ∘ fun j : Fin (p - (D.q₂ + D.q₃)) ↦ ⟨D.q₂ + D.q₃ + j.1, by omega⟩)
    (Fin.castLE (n := p - (D.q₂ + D.q₃)) (by omega))
    (fun a ↦ ⟨⟨a.1, by omega⟩, Fin.ext (by simp [permL])⟩)
    (fun b ↦ ⟨⟨b.1, by omega⟩, Fin.ext (by simp [permL])⟩)
  have hX23_eq := range_submatrix_cols_eq D.X₁ (Fin.rev ∘ Fin.castLE hd_r)
    (fun j : Fin (D.q₂ + D.q₃) ↦ ⟨D.q₁ + j.1, by rw [hr_def]; omega⟩)
    (fun a ↦ ⟨⟨D.q₂ + D.q₃ - 1 - a.1, by omega⟩, Fin.ext (by simp; omega)⟩)
    (fun b ↦ ⟨⟨D.q₂ + D.q₃ - 1 - b.1, by omega⟩, Fin.ext (by simp; omega)⟩)
  exact ⟨hLv, hLu, hSVE_rev, h1.trans (congrArg SetLike.coe hX1_eq), h2.trans hPL23_eq,
    h3.trans (congrArg SetLike.coe hPL1_eq), h4.trans (congrArg SetLike.coe hX23_eq)⟩

end Papers.arxiv_2404_00655
