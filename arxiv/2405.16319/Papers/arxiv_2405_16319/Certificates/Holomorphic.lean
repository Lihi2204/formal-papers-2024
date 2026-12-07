module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import Papers.arxiv_2405_16319.Certificates.Basic
import Papers.arxiv_2405_16319.HolomorphicDomains

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Shimorin versus Strong Shimorin Certificates, Zero-Set Partitions, and Holomorphic Equivalence

This module formalizes Section 3.2 and Appendix B of McCullough and Tsikalas, *"The complete Pick
property for pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319`):

1. **Canonical block splitting for strong Shimorin certificates**:
   `partition_of_isStrongShimorinCertificate` and `ne_zero_on_block_of_isStrongShimorinCertificate`.
2. **Comparison between strong Shimorin and Shimorin certificates**:
   `hasShimorinCertificate_of_hasStrongShimorinCertificate` and
   `hasShimorinCertificate_tfae_of_ne_zero`.
3. **Certificate zero/one decomposition and Appendix B zero-set identities**:
   `certZeroSet`, `certOneSet`, `certZeroSet_certOneSet_partition`,
   `eq_zero_of_mem_certZeroSet_of_mem_certOneSet`, `eq_zero_or_eq_one_of_mem_certOneSet`, and
   `sub_one_mul_eq_zero_of_mem_certOneSet_of_eq_zero`.
4. **Equivalence of Shimorin and strong Shimorin certificates for holomorphic kernels**:
`ne_zero_of_hasShimorinCertificate_of_holomorphic` and
   `hasShimorinCertificate_iff_hasStrongShimorinCertificate_of_holomorphic`.

## Main declarations

* `Papers.arxiv_2405_16319.partition_of_isStrongShimorinCertificate`,
  `Papers.arxiv_2405_16319.ne_zero_on_block_of_isStrongShimorinCertificate`.
* `Papers.arxiv_2405_16319.hasShimorinCertificate_of_hasStrongShimorinCertificate`,
  `Papers.arxiv_2405_16319.hasShimorinCertificate_tfae_of_ne_zero`.
* `Papers.arxiv_2405_16319.certZeroSet`, `Papers.arxiv_2405_16319.certOneSet`,
  `Papers.arxiv_2405_16319.certZeroSet_certOneSet_partition`,
  `Papers.arxiv_2405_16319.eq_zero_of_mem_certZeroSet_of_mem_certOneSet`,
  `Papers.arxiv_2405_16319.eq_zero_or_eq_one_of_mem_certOneSet`,
  `Papers.arxiv_2405_16319.sub_one_mul_eq_zero_of_mem_certOneSet_of_eq_zero`.
* `Papers.arxiv_2405_16319.ne_zero_of_hasShimorinCertificate_of_holomorphic`,
  `hasShimorinCertificate_iff_hasStrongShimorinCertificate_of_holomorphic`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 3.7 (CPPsplits): `partition_of_isStrongShimorinCertificate`,
  `ne_zero_on_block_of_isStrongShimorinCertificate`.
* Proposition 3.6 (betweencerts): `hasShimorinCertificate_of_hasStrongShimorinCertificate`,
  `hasShimorinCertificate_tfae_of_ne_zero`.
* Eq. (3.4) (certdecomp), Lemma 3.11 (ellsplit): `certZeroSet`, `certZeroSet_def`,
  `mem_certZeroSet_iff`, `certOneSet`, `certOneSet_def`, `mem_certOneSet_iff`,
  `certZeroSet_certOneSet_partition`, `eq_zero_of_mem_certZeroSet_of_mem_certOneSet`.
* Proposition 3.13 (Scertforhol): `ne_zero_of_hasShimorinCertificate_of_holomorphic`,
  `hasShimorinCertificate_iff_hasStrongShimorinCertificate_of_holomorphic`.
* Lemma B.2 (noname:1): `eq_zero_or_eq_one_of_mem_certOneSet`.
* Lemma B.3 (noname:2): `sub_one_mul_eq_zero_of_mem_certOneSet_of_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Private Positivity and Block-Partition Helpers -/

section PrivateHelpers

variable {X : Type*}

private lemma psd_re_diag_nonneg' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma psd_im_diag_zero' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma psd_diag_eq_ofReal_re' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    k x x = ((k x x).re : ℂ) := Complex.ext (by simp) (psd_im_diag_zero' hk x)

private lemma psd_re_diag_pos' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (psd_re_diag_nonneg' hk x) fun h0 ↦
    hx (Complex.ext h0.symm (psd_im_diag_zero' hk x))

private lemma psd_conj_apply' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma psd_norm_sq_le' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    ‖k z w‖ ^ 2 ≤ (k z z).re * (k w w).re := by
  simpa [RCLike.normSq_eq_def'] using hk.normSq_le z w

private lemma psd_rankOne_schur' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {z₀ : X}
    (hz₀ : k z₀ z₀ ≠ 0) :
    Matrix.PosSemidef fun w v ↦ k w z₀ * k z₀ v / k z₀ z₀ := by
  have hpos : 0 < (k z₀ z₀).re := psd_re_diag_pos' hk hz₀
  let r : ℂ := ((√(k z₀ z₀).re : ℝ) : ℂ)
  have hr_sq : r * r = k z₀ z₀ := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, ← psd_diag_eq_ofReal_re' hk z₀]
  have heq : (fun w v ↦ star (star (k w z₀ / r)) * star (k v z₀ / r)) =
      fun w v ↦ k w z₀ * k z₀ v / k z₀ z₀ := by
    ext w v
    rw [star_star]
    simp only [RCLike.star_def, map_div₀, psd_conj_apply' hk v z₀,
      show conj r = r from Complex.conj_ofReal _, div_mul_div_comm, hr_sq]
  exact heq ▸ TauCeti.posSemidef_rankOne (fun w ↦ star (k w z₀ / r))

private lemma psd_of_block_partition {P : Set (Set X)} (hP_cov : ⋃₀ P = Set.univ) {K : X → X → ℂ}
    (hK_out : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ z ∈ B₁, ∀ w ∈ B₂, K z w = 0)
    (hK_in : ∀ B ∈ P, Matrix.PosSemidef fun z w : B ↦ K z.1 w.1) : Matrix.PosSemidef K := by
  classical
  have hmem (x : X) : ∃ B ∈ P, x ∈ B := Set.mem_sUnion.mp (hP_cov.symm ▸ Set.mem_univ x)
  choose blk hblk_mem hblk_in using hmem
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun z w ↦ ?_, fun {ι} _ v c ↦ ?_⟩
  · by_cases hsame : blk z = blk w
    · simpa using (hK_in (blk z) (hblk_mem z)).isHermitian.apply
        ⟨w, hsame ▸ hblk_in w⟩ ⟨z, hblk_in z⟩
    · rw [hK_out (blk z) (hblk_mem z) (blk w) (hblk_mem w) hsame z (hblk_in z) w (hblk_in w),
        hK_out (blk w) (hblk_mem w) (blk z) (hblk_mem z) (Ne.symm hsame) w (hblk_in w) z
          (hblk_in z), star_zero]
  · let Bs : Finset (Set X) := Finset.univ.image fun i : ι ↦ blk (v i)
    have hfib (f : ι → ℂ) : ∑ i : ι, f i =
        ∑ B ∈ Bs, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ blk (v i) = B), f i :=
      (Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) f).symm
    have hsplit : (∑ i : ι, ∑ j : ι, star (c i) * K (v i) (v j) * c j) =
        ∑ B ∈ Bs, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ blk (v i) = B),
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ blk (v j) = B),
            star (c i) * K (v i) (v j) * c j := by
      rw [hfib]; refine Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hBi : blk (v i) = B := (Finset.mem_filter.mp hi).2
      rw [hfib, Finset.sum_eq_single B]
      · intro B' _ hB'B; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hK0 : K (v i) (v j) = 0 := hK_out (blk (v i)) (hblk_mem _) (blk (v j)) (hblk_mem _)
          (by rw [hBi, (Finset.mem_filter.mp hj).2]; exact hB'B.symm) _ (hblk_in _) _ (hblk_in _)
        simp [hK0]
      · intro hnot; exact absurd hB hnot
    rw [hsplit]; refine Finset.sum_nonneg fun B hB ↦ ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hB
    let SB : Finset ι := Finset.univ.filter (fun i : ι ↦ blk (v i) = blk (v i₀))
    have hsub :=
      (TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp (hK_in (blk (v i₀)) (hblk_mem (v i₀)))).2
        (ι := SB) (fun i ↦ ⟨v i.1, (Finset.mem_filter.mp i.2).2 ▸ hblk_in (v i.1)⟩)
        (fun i ↦ c i.1)
    have hcoe : (∑ i : SB, ∑ j : SB, star (c i.1) * K (v i.1) (v j.1) * c j.1) =
        ∑ i ∈ SB, ∑ j ∈ SB, star (c i) * K (v i) (v j) * c j := by
      rw [Finset.sum_coe_sort SB (f := fun i ↦ ∑ j : SB, star (c i) * K (v i) (v j.1) * c j.1)]
      exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_coe_sort SB (f := fun j ↦ star (c i) * K (v i) (v j) * c j)
    exact hcoe ▸ hsub

private lemma isCompletePickKernel_submatrix_block {s : X → X → ℂ} (hs : IsCompletePickKernel s)
    (B : Set X) : IsCompletePickKernel fun z w : B ↦ s z.1 w.1 := by
  rcases isCompletePickPair_iff.mp (isCompletePickKernel_iff.mp hs) with ⟨hs_psd, _, hcp⟩
  refine isCompletePickKernel_iff.mpr (isCompletePickPair_iff.mpr
    ⟨hs_psd.submatrix Subtype.val, hs_psd.submatrix Subtype.val, fun n N z W hP ↦ ?_⟩)
  have hP' : (pickMatrix s s (fun i ↦ (z i).1) W).PosSemidef := by
    have heq : pickMatrix s s (fun i ↦ (z i).1) W =
        pickMatrix (fun a b : B ↦ s a.1 b.1) (fun a b : B ↦ s a.1 b.1) z W := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [pickMatrix_apply]
    exact heq ▸ hP
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp n N (fun i ↦ (z i).1) W hP'
  refine ⟨fun x ↦ Φ x.1, ?_, hΦ_int⟩
  have heq : matrixMultiplierDefect (fun a b : B ↦ s a.1 b.1) (fun a b : B ↦ s a.1 b.1)
      (fun x ↦ Φ x.1) = (matrixMultiplierDefect s s Φ).submatrix (Prod.map Subtype.val id)
        (Prod.map Subtype.val id) := by ext ⟨x, a⟩ ⟨y, b⟩; simp [matrixMultiplierDefect_apply]
  exact heq ▸ hΦ_psd.submatrix _

end PrivateHelpers

/-! ### 2. Block Splitting for Strong Shimorin Certificates -/

section StrongSplitting

variable {X : Type*}

/-- If `s` is a strong Shimorin certificate for positive-semidefinite kernels `(k, ℓ)` with
`∀ x, s x x ≠ 0`, then with respect to the unique canonical partition `P` of `X` for `s`:
1. `k`, `ℓ`, and `s` vanish across distinct blocks of `P`,
2. `s` is everywhere nonvanishing on each block `B ∈ P`,
3. on each block `B ∈ P`, `k` is either everywhere nonvanishing or identically zero. -/
theorem partition_of_isStrongShimorinCertificate {k ℓ s : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hs : IsStrongShimorinCertificate k ℓ s)
    (hs_diag : ∀ x, s x x ≠ 0) :
    ∃! P : Set (Set X), (∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
      (∀ B ∈ P, ∀ z ∈ B, ∀ w ∈ B, s z w ≠ 0) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ z ∈ B₁, ∀ w ∈ B₂,
        k z w = 0 ∧ ℓ z w = 0 ∧ s z w = 0) ∧
      (∀ B ∈ P, (∀ z ∈ B, ∀ w ∈ B, k z w ≠ 0) ∨ (∀ z ∈ B, ∀ w ∈ B, k z w = 0)) := by
  rcases isStrongShimorinCertificate_iff.mp hs with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨g, _, hℓ_fac⟩⟩
  obtain ⟨P, ⟨hP_ne, hP_disj, hP_cov, hP_in, hP_out⟩, hP_uniq⟩ :=
    existsUnique_partition_of_isCompletePickKernel hs_cp hs_diag
  refine ⟨P, ⟨hP_ne, hP_disj, hP_cov, hP_in, ?_, ?_⟩, ?_⟩
  · intro B₁ hB₁ B₂ hB₂ hne z hz w hw
    have hs0 : s z w = 0 := hP_out B₁ hB₁ B₂ hB₂ hne z hz w hw
    exact ⟨by rw [hk_fac z w, hs0, mul_zero], by rw [hℓ_fac z w, hs0, zero_mul], hs0⟩
  · intro B hB
    let sB : B → B → ℂ := fun z w ↦ s z.1 w.1
    let hB_ker : B → B → ℂ := fun z w ↦ h z.1 w.1
    have hhB_psd : Matrix.PosSemidef hB_ker := hh_psd.submatrix Subtype.val
    have h1hB_psd : Matrix.PosSemidef fun z w : B ↦ (1 - hB_ker z w) * sB z w :=
      (show (fun z w : B ↦ (1 - hB_ker z w) * sB z w) = fun z w : B ↦ k z.1 w.1 from
        funext₂ fun z w ↦ (hk_fac z.1 w.1).symm) ▸ hk.submatrix Subtype.val
    rcases norm_lt_one_or_eq_one_of_posSemidef_one_sub_mul
        (hs_cp.posSemidef.submatrix Subtype.val) (fun z w ↦ hP_in B hB z.1 z.2 w.1 w.2)
        hhB_psd h1hB_psd with hlt | heq1
    · left; intro z hz w hw; rw [hk_fac z w]
      refine mul_ne_zero (fun hsub ↦ ?_) (hP_in B hB z hz w hw)
      have hlt' := hlt ⟨z, hz⟩ ⟨w, hw⟩
      rw [show hB_ker ⟨z, hz⟩ ⟨w, hw⟩ = 1 from (sub_eq_zero.mp hsub).symm, norm_one] at hlt'
      exact lt_irrefl _ hlt'
    · right; intro z hz w hw
      rw [hk_fac z w, show h z w = 1 from heq1 ⟨z, hz⟩ ⟨w, hw⟩, sub_self, zero_mul]
  · rintro Q ⟨hQ_ne, hQ_disj, hQ_cov, hQ_in, hQ_out, -⟩
    exact hP_uniq Q ⟨hQ_ne, hQ_disj, hQ_cov, hQ_in,
      fun B₁ hB₁ B₂ hB₂ hne z hz w hw ↦ (hQ_out B₁ hB₁ B₂ hB₂ hne z hz w hw).2.2⟩

/-- When `∀ x, k x x ≠ 0`, any strong Shimorin certificate `s` for `(k, ℓ)` has nonvanishing
diagonal and `k` is nonvanishing on every block of the canonical partition of `X` for `s`. -/
theorem ne_zero_on_block_of_isStrongShimorinCertificate {k ℓ s : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hs : IsStrongShimorinCertificate k ℓ s) :
    ∃! P : Set (Set X), (∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
      (∀ B ∈ P, ∀ z ∈ B, ∀ w ∈ B, s z w ≠ 0 ∧ k z w ≠ 0) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ z ∈ B₁, ∀ w ∈ B₂,
        k z w = 0 ∧ ℓ z w = 0 ∧ s z w = 0) := by
  have hs_diag : ∀ x, s x x ≠ 0 := by
    rcases isStrongShimorinCertificate_iff.mp hs with ⟨_, ⟨h, _, hk_fac⟩, _⟩
    exact fun x hx ↦ hk_diag x (by rw [hk_fac x x, hx, mul_zero])
  obtain ⟨P, ⟨hP_ne, hP_disj, hP_cov, hP_in, hP_out, hP_k⟩, hP_uniq⟩ :=
    partition_of_isStrongShimorinCertificate hk hs hs_diag
  refine ⟨P, ⟨hP_ne, hP_disj, hP_cov, fun B hB z hz w hw ↦ ⟨hP_in B hB z hz w hw,
    (hP_k B hB).elim (fun hne ↦ hne z hz w hw) (fun h0 ↦ absurd (h0 z hz z hz) (hk_diag z))⟩,
    hP_out⟩, fun Q ⟨hQ_ne, hQ_disj, hQ_cov, hQ_in, hQ_out⟩ ↦
      hP_uniq Q ⟨hQ_ne, hQ_disj, hQ_cov, fun B hB z hz w hw ↦ (hQ_in B hB z hz w hw).1, hQ_out,
        fun B hB ↦ Or.inl fun z hz w hw ↦ (hQ_in B hB z hz w hw).2⟩⟩

end StrongSplitting

/-! ### 3. Comparison Between Strong Shimorin and Shimorin Certificates -/

section BetweenCertificates

variable {X : Type*}

/-- Every pair `(k, ℓ)` with `k` positive semidefinite and nonvanishing diagonals admitting a
strong Shimorin certificate also admits a Shimorin certificate. -/
theorem hasShimorinCertificate_of_hasStrongShimorinCertificate {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hstr : HasStrongShimorinCertificate k ℓ) : HasShimorinCertificate k ℓ := by
  classical
  rcases hasStrongShimorinCertificate_iff.mp hstr with ⟨s, hs⟩
  rcases isStrongShimorinCertificate_iff.mp hs with
    ⟨hs_cp, ⟨h, hh_psd, hk_fac⟩, ⟨g, hg_psd, hℓ_fac⟩⟩
  have hs_diag : ∀ x, s x x ≠ 0 := fun x hx ↦ hk_diag x (by rw [hk_fac x x, hx, mul_zero])
  obtain ⟨P, ⟨_, hP_disj, hP_cov, hP_in, hP_out⟩, -⟩ :=
    ne_zero_on_block_of_isStrongShimorinCertificate hk hk_diag hs
  have hmem (x : X) : ∃ B ∈ P, x ∈ B := Set.mem_sUnion.mp (hP_cov.symm ▸ Set.mem_univ x)
  choose blk hblk_mem hblk_in using hmem
  have hblk_eq {B : Set X} (hB : B ∈ P) {x : X} (hx : x ∈ B) : blk x = B :=
    by_contra fun hne ↦ Set.disjoint_left.mp (hP_disj (hblk_mem x) hB hne) (hblk_in x) hx
  let p : X → X → X → ℂ := fun z w v ↦
    if blk w = blk v then if blk w = blk z then schurKernel s z w v / s w v else 1 else 0
  refine hasShimorinCertificate_iff.mpr ⟨p, isShimorinCertificate_iff.mpr fun z ↦ ?_⟩
  have hblock_ratio_psd (B : Set X) (hB : B ∈ P) (hzB : z ∈ B) :
      Matrix.PosSemidef fun w v : B ↦ schurKernel s z w.1 v.1 / s w.1 v.1 := by
    let sB : B → B → ℂ := fun w v ↦ s w.1 v.1
    have hsB_cp : IsCompletePickKernel sB := isCompletePickKernel_submatrix_block hs_cp B
    have hsB_ne : ∀ w v : B, sB w v ≠ 0 := fun w v ↦ (hP_in B hB w.1 w.2 v.1 v.2).1
    obtain ⟨gB, hgB_psd, hgB_eq⟩ := exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel
      hsB_cp (fun x ↦ hsB_ne x x) (Set.finite_singleton ⟨z, hzB⟩)
    have hdiv_eq : (fun w v : B ↦ schurKernel s z w.1 v.1 / s w.1 v.1) = gB := funext₂ fun w v ↦ by
      have h1 := hgB_eq w v
      rw [zeroKernel_singleton hsB_cp.posSemidef (hsB_ne ⟨z, hzB⟩ ⟨z, hzB⟩)] at h1
      rw [show schurKernel s z w.1 v.1 = schurKernel sB ⟨z, hzB⟩ w v by
        simp [schurKernel_apply, sB], h1, mul_div_cancel_left₀ _ (hsB_ne w v)]
    exact hdiv_eq ▸ hgB_psd
  have hblock_ℓ_psd (B : Set X) (hB : B ∈ P) (_ : z ∈ B) :
      Matrix.PosSemidef fun w v : B ↦
        schurKernel ℓ z w.1 v.1 - (schurKernel s z w.1 v.1 / s w.1 v.1) * ℓ w.1 v.1 := by
    have hgz_ne : g z z ≠ 0 := fun hg0 ↦ hℓ_diag z (by rw [hℓ_fac z z, hg0, mul_zero])
    have heq : (fun w v : B ↦
        schurKernel ℓ z w.1 v.1 - (schurKernel s z w.1 v.1 / s w.1 v.1) * ℓ w.1 v.1) =
        fun w v : B ↦ (s w.1 z * s z v.1 / s z z) * schurKernel g z w.1 v.1 := funext₂ fun w v ↦ by
      have hswv : s w.1 v.1 ≠ 0 := (hP_in B hB w.1 w.2 v.1 v.2).1
      have hsz : s z z ≠ 0 := hs_diag z
      simp only [schurKernel_apply, hℓ_fac]; field_simp [hswv, hsz, hgz_ne]; ring
    exact heq ▸ posSemidef_mul' ((psd_rankOne_schur' hs_cp.posSemidef (hs_diag z)).submatrix
      Subtype.val) ((posSemidef_schurKernel hg_psd hgz_ne).submatrix Subtype.val)
  have hblock_k_psd (B : Set X) (hB : B ∈ P) (hzB : z ∈ B) :
      Matrix.PosSemidef fun w v : B ↦
        (schurKernel s z w.1 v.1 / s w.1 v.1) * k w.1 v.1 - schurKernel k z w.1 v.1 := by
    let hB_ker : B → B → ℂ := fun w v ↦ h w.1 v.1
    have hsB_psd : Matrix.PosSemidef fun w v : B ↦ s w.1 v.1 :=
      hs_cp.posSemidef.submatrix Subtype.val
    have hsB_ne : ∀ w v : B, s w.1 v.1 ≠ 0 := fun w v ↦ (hP_in B hB w.1 w.2 v.1 v.2).1
    have hhB_psd : Matrix.PosSemidef hB_ker := hh_psd.submatrix Subtype.val
    have h1hB_psd : Matrix.PosSemidef fun w v : B ↦ (1 - hB_ker w v) * s w.1 v.1 :=
      (show (fun w v : B ↦ (1 - hB_ker w v) * s w.1 v.1) = fun w v : B ↦ k w.1 v.1 from
        funext₂ fun w v ↦ (hk_fac w.1 v.1).symm) ▸ hk.submatrix Subtype.val
    have hh_lt : ∀ w : B, (hB_ker w w).re < 1 := by
      rcases norm_lt_one_or_eq_one_of_posSemidef_one_sub_mul hsB_psd hsB_ne hhB_psd h1hB_psd with
        hlt | heq1
      · intro w; have h1 : ‖hB_ker w w‖ < 1 := hlt w w
        have hnorm : ‖hB_ker w w‖ = (hB_ker w w).re := by
          conv_lhs => rw [psd_diag_eq_ofReal_re' hhB_psd w]
          rw [Complex.norm_real, Real.norm_of_nonneg (psd_re_diag_nonneg' hhB_psd w)]
        linarith
      · exact (hk_diag z (by rw [hk_fac z z, show h z z = 1 from heq1 ⟨z, hzB⟩ ⟨z, hzB⟩,
          sub_self, zero_mul])).elim
    have h1h_ne := one_sub_ne_zero_of_posSemidef_of_re_lt_one hhB_psd hh_lt
    have hinv_psd := posSemidef_inv_one_sub hhB_psd hh_lt
    let t : B → B → ℂ := fun w v ↦ (1 - hB_ker w v)⁻¹
    have ht_ne (w v : B) : t w v ≠ 0 := inv_ne_zero (h1h_ne w v)
    obtain ⟨q, hq_psd, hq_eq⟩ := exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel
      (isCompletePickKernel_inv_one_sub hhB_psd hh_lt) (fun w ↦ ht_ne w w)
      (Set.finite_singleton ⟨z, hzB⟩)
    have ht_ratio_psd : Matrix.PosSemidef fun w v : B ↦ schurKernel t ⟨z, hzB⟩ w v / t w v :=
      (show (fun w v : B ↦ schurKernel t ⟨z, hzB⟩ w v / t w v) = q from funext₂ fun w v ↦ by
        have h1 := hq_eq w v; rw [zeroKernel_singleton hinv_psd (ht_ne ⟨z, hzB⟩ ⟨z, hzB⟩)] at h1
        rw [h1, mul_div_cancel_left₀ _ (ht_ne w v)]) ▸ hq_psd
    have hfactor : (fun w v : B ↦
        (schurKernel s z w.1 v.1 / s w.1 v.1) * k w.1 v.1 - schurKernel k z w.1 v.1) =
        fun w v : B ↦ (k w.1 z * k z v.1 / k z z) * (schurKernel t ⟨z, hzB⟩ w v / t w v) :=
      funext₂ fun w v ↦ by
        have hswv := hsB_ne w v; have hsz := hs_diag z; have hkz := hk_diag z
        have h1h_wv : 1 - h w.1 v.1 ≠ 0 := h1h_ne w v
        have h1h_wz : 1 - h w.1 z ≠ 0 := h1h_ne w ⟨z, hzB⟩
        have h1h_zv : 1 - h z v.1 ≠ 0 := h1h_ne ⟨z, hzB⟩ v
        have h1h_zz : 1 - h z z ≠ 0 := h1h_ne ⟨z, hzB⟩ ⟨z, hzB⟩
        simp only [schurKernel_apply, hk_fac, t, hB_ker]
        field_simp [hswv, hsz, hkz, h1h_wv, h1h_wz, h1h_zv, h1h_zz]; ring
    exact hfactor ▸ posSemidef_mul' ((psd_rankOne_schur' hk (hk_diag z)).submatrix Subtype.val)
      ht_ratio_psd
  refine ⟨psd_of_block_partition hP_cov
      (fun B₁ hB₁ B₂ hB₂ hne w hw v hv ↦ by simp [p, hblk_eq hB₁ hw, hblk_eq hB₂ hv, hne])
      (fun B hB ↦ ?_),
    psd_of_block_partition hP_cov (fun B₁ hB₁ B₂ hB₂ hne w hw v hv ↦ ?_) (fun B hB ↦ ?_),
    psd_of_block_partition hP_cov (fun B₁ hB₁ B₂ hB₂ hne w hw v hv ↦ ?_) (fun B hB ↦ ?_)⟩
  · by_cases hBz : B = blk z
    · subst hBz
      exact (show (fun w v : blk z ↦ p z w.1 v.1) =
        fun w v : blk z ↦ schurKernel s z w.1 v.1 / s w.1 v.1 by
          ext w v; simp [p, hblk_eq (hblk_mem z) w.2, hblk_eq (hblk_mem z) v.2]) ▸
        hblock_ratio_psd (blk z) (hblk_mem z) (hblk_in z)
    · exact (show (fun w v : B ↦ p z w.1 v.1) = fun _ _ : B ↦ (1 : ℂ) by
        ext w v; simp [p, hblk_eq hB w.2, hblk_eq hB v.2, hBz]) ▸ TauCeti.posSemidef_const_one
  · have hℓwv : ℓ w v = 0 := (hP_out B₁ hB₁ B₂ hB₂ hne w hw v hv).2.1
    have hp0 : p z w v = 0 := by simp [p, hblk_eq hB₁ hw, hblk_eq hB₂ hv, hne]
    have hschur0 : ℓ w z * ℓ z v = 0 := by
      by_cases h1 : B₁ = blk z
      · subst h1
        rw [(hP_out (blk z) (hblk_mem z) B₂ hB₂ hne z (hblk_in z) v hv).2.1, mul_zero]
      · rw [(hP_out B₁ hB₁ (blk z) (hblk_mem z) h1 w hw z (hblk_in z)).2.1, zero_mul]
    simp [schurKernel_apply, hℓwv, hp0, hschur0]
  · by_cases hBz : B = blk z
    · subst hBz
      exact (show (fun w v : blk z ↦ schurKernel ℓ z w.1 v.1 - p z w.1 v.1 * ℓ w.1 v.1) =
        fun w v : blk z ↦
          schurKernel ℓ z w.1 v.1 - (schurKernel s z w.1 v.1 / s w.1 v.1) * ℓ w.1 v.1 by
            ext w v; simp [p, hblk_eq (hblk_mem z) w.2, hblk_eq (hblk_mem z) v.2]) ▸
        hblock_ℓ_psd (blk z) (hblk_mem z) (hblk_in z)
    · exact (show (fun w v : B ↦ schurKernel ℓ z w.1 v.1 - p z w.1 v.1 * ℓ w.1 v.1) = 0 by
        ext w v
        have hℓwz := (hP_out B hB (blk z) (hblk_mem z) hBz w.1 w.2 z (hblk_in z)).2.1
        simp [p, hblk_eq hB w.2, hblk_eq hB v.2, hBz, schurKernel_apply, hℓwz]) ▸
        Matrix.PosSemidef.zero
  · have hkwv : k w v = 0 := (hP_out B₁ hB₁ B₂ hB₂ hne w hw v hv).1
    have hp0 : p z w v = 0 := by simp [p, hblk_eq hB₁ hw, hblk_eq hB₂ hv, hne]
    have hschur0 : k w z * k z v = 0 := by
      by_cases h1 : B₁ = blk z
      · subst h1
        rw [(hP_out (blk z) (hblk_mem z) B₂ hB₂ hne z (hblk_in z) v hv).1, mul_zero]
      · rw [(hP_out B₁ hB₁ (blk z) (hblk_mem z) h1 w hw z (hblk_in z)).1, zero_mul]
    simp [schurKernel_apply, hkwv, hp0, hschur0]
  · by_cases hBz : B = blk z
    · subst hBz
      exact (show (fun w v : blk z ↦ p z w.1 v.1 * k w.1 v.1 - schurKernel k z w.1 v.1) =
        fun w v : blk z ↦
          (schurKernel s z w.1 v.1 / s w.1 v.1) * k w.1 v.1 - schurKernel k z w.1 v.1 by
            ext w v; simp [p, hblk_eq (hblk_mem z) w.2, hblk_eq (hblk_mem z) v.2]) ▸
        hblock_k_psd (blk z) (hblk_mem z) (hblk_in z)
    · exact (show (fun w v : B ↦ p z w.1 v.1 * k w.1 v.1 - schurKernel k z w.1 v.1) = 0 by
        ext w v
        have hkwz := (hP_out B hB (blk z) (hblk_mem z) hBz w.1 w.2 z (hblk_in z)).1
        simp [p, hblk_eq hB w.2, hblk_eq hB v.2, hBz, schurKernel_apply, hkwz]) ▸
        Matrix.PosSemidef.zero

/-- When `ℓ` is everywhere nonvanishing on a nonempty type `X` (and `k, ℓ` are positive semidefinite
with `∀ x, k x x ≠ 0`), the following are equivalent:
1. `(k, ℓ)` has a Shimorin certificate,
2. `(k, ℓ)` has a strong Shimorin certificate,
3. there exist a point `z₀ : X` and a positive-semidefinite kernel `p` on `X` satisfying
   `schurKernel ℓ z₀ - p * ℓ ⪰ 0` and `p * k - schurKernel k z₀ ⪰ 0`. -/
theorem hasShimorinCertificate_tfae_of_ne_zero [Nonempty X] {k ℓ : X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_ne : ∀ z w, ℓ z w ≠ 0) :
    List.TFAE [
      HasShimorinCertificate k ℓ,
      HasStrongShimorinCertificate k ℓ,
      ∃ (z₀ : X) (p : X → X → ℂ), Matrix.PosSemidef p ∧
        Matrix.PosSemidef (fun w v ↦ schurKernel ℓ z₀ w v - p w v * ℓ w v) ∧
        Matrix.PosSemidef (fun w v ↦ p w v * k w v - schurKernel k z₀ w v)] := by
  have hℓ_diag : ∀ x, ℓ x x ≠ 0 := fun x ↦ hℓ_ne x x
  tfae_have 2 → 1 := hasShimorinCertificate_of_hasStrongShimorinCertificate hk hk_diag hℓ_diag
  tfae_have 1 → 3 := fun hshim ↦ by
    obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hshim
    obtain ⟨z₀⟩ := ‹Nonempty X›
    rcases isShimorinCertificate_iff.mp hp z₀ with ⟨hp_psd, hℓ_ineq, hk_ineq⟩
    exact ⟨z₀, p z₀, hp_psd, hℓ_ineq, hk_ineq⟩
  tfae_have 3 → 2 := fun ⟨z₀, p, hp_psd, hℓ_ineq, hk_ineq⟩ ↦ by
    have hp_lt (x : X) : (p x x).re < 1 :=
      lt_of_le_of_ne ((posSemidef_schur_sub_mul_diag_le_one hℓ hℓ_diag hp_psd hℓ_ineq).1 x)
        fun h1 ↦ hℓ_ne z₀ x (eq_zero_of_posSemidef_schur_sub_mul_of_diag_eq_one hℓ hℓ_diag
          hℓ_ineq (Complex.ext h1 (psd_im_diag_zero' hp_psd x)))
    exact hasStrongShimorinCertificate_iff.mpr
      ⟨_, isStrongShimorinCertificate_of_single_point_lt_one hk hk_diag hℓ hℓ_diag hp_psd z₀
        hℓ_ineq hk_ineq hp_lt⟩
  tfae_finish

end BetweenCertificates

/-! ### 4. Certificate Zero/One Decomposition and Appendix B Zero-Set Properties -/

section CertDecomp

variable {X : Type*}

/-- The strict-contraction locus `{z : X | (p w z z).re < 1}` associated with a Shimorin
certificate family `p` at basepoint `w : X`. -/
def certZeroSet (p : X → X → X → ℂ) (w : X) : Set X := {z : X | (p w z z).re < 1}

/-- Unfolding formula for `certZeroSet`. -/
theorem certZeroSet_def (p : X → X → X → ℂ) (w : X) :
    certZeroSet p w = {z : X | (p w z z).re < 1} := by rfl

/-- Membership characterization for `certZeroSet`. -/
@[simp, grind =]
theorem mem_certZeroSet_iff {p : X → X → X → ℂ} {w z : X} :
    z ∈ certZeroSet p w ↔ (p w z z).re < 1 := Iff.rfl

/-- The unit-diagonal locus `{z : X | p w z z = 1}` associated with a Shimorin certificate family
`p` at basepoint `w : X`. -/
def certOneSet (p : X → X → X → ℂ) (w : X) : Set X := {z : X | p w z z = 1}

/-- Unfolding formula for `certOneSet`. -/
theorem certOneSet_def (p : X → X → X → ℂ) (w : X) :
    certOneSet p w = {z : X | p w z z = 1} := by rfl

/-- Membership characterization for `certOneSet`. -/
@[simp, grind =]
theorem mem_certOneSet_iff {p : X → X → X → ℂ} {w z : X} :
    z ∈ certOneSet p w ↔ p w z z = 1 := Iff.rfl

/-- For every basepoint `w : X` of a Shimorin certificate `p` for `(k, ℓ)` (with `ℓ` positive
semidefinite and nonvanishing on the diagonal), `certZeroSet p w` and `certOneSet p w` partition
`X`, and `w ∈ certZeroSet p w`. -/
theorem certZeroSet_certOneSet_partition {k ℓ : X → X → ℂ} {p : X → X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hp : IsShimorinCertificate k ℓ p) (w : X) :
    Disjoint (certZeroSet p w) (certOneSet p w) ∧
      certZeroSet p w ∪ certOneSet p w = Set.univ ∧ w ∈ certZeroSet p w := by
  rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, hpw_ℓ, _⟩
  have hle := (posSemidef_schur_sub_mul_diag_le_one hℓ hℓ_diag hpw_psd hpw_ℓ).1
  refine ⟨Set.disjoint_left.mpr fun z hz0 hz1 ↦ ?_, ?_, ?_⟩
  · rw [mem_certZeroSet_iff] at hz0; rw [mem_certOneSet_iff] at hz1
    rw [hz1, Complex.one_re] at hz0; exact lt_irrefl _ hz0
  · ext z; simp only [Set.mem_union, mem_certZeroSet_iff, mem_certOneSet_iff, Set.mem_univ,
      iff_true]
    exact (lt_or_eq_of_le (hle z)).imp id fun heq ↦ Complex.ext heq (psd_im_diag_zero' hpw_psd z)
  · rw [mem_certZeroSet_iff]
    have hdiag : 0 ≤ (schurKernel ℓ w w w - p w w w * ℓ w w).re := psd_re_diag_nonneg' hpw_ℓ w
    have hℓw_pos : 0 < (ℓ w w).re := psd_re_diag_pos' hℓ (hℓ_diag w)
    rw [show schurKernel ℓ w w w = 0 by simp [schurKernel_apply], zero_sub, Complex.neg_re,
      Complex.mul_re, psd_im_diag_zero' hpw_psd w, psd_im_diag_zero' hℓ w, mul_zero,
      sub_zero] at hdiag
    have hpww_nonpos : (p w w w).re ≤ 0 := by nlinarith
    linarith

/-- If `z ∈ certZeroSet p w` and `v ∈ certOneSet p w` for a Shimorin certificate `p` of `(k, ℓ)`,
then `ℓ z v = 0`. -/
theorem eq_zero_of_mem_certZeroSet_of_mem_certOneSet {k ℓ : X → X → ℂ} {p : X → X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hp : IsShimorinCertificate k ℓ p) {w z v : X}
    (hz : z ∈ certZeroSet p w) (hv : v ∈ certOneSet p w) : ℓ z v = 0 := by
  rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, hpw_ℓ, _⟩
  rw [mem_certZeroSet_iff] at hz; rw [mem_certOneSet_iff] at hv
  rcases eq_zero_or_eq_one_of_posSemidef_schur_sub_mul hℓ hℓ_diag hpw_psd hpw_ℓ hv z with
    hℓvz | ⟨hpz1, _⟩
  · rw [← psd_conj_apply' hℓ v z, hℓvz, map_zero]
  · exfalso; rw [hpz1, Complex.one_re] at hz; exact lt_irrefl _ hz

/-- For any `z, v ∈ certOneSet p w` of a Shimorin certificate `p` for `(k, ℓ)` (with `ℓ` positive
semidefinite and nonvanishing on the diagonal), either `ℓ z v = 0` or `p w z v = 1`. -/
theorem eq_zero_or_eq_one_of_mem_certOneSet {k ℓ : X → X → ℂ} {p : X → X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    (hp : IsShimorinCertificate k ℓ p) {w z v : X}
    (hz : z ∈ certOneSet p w) (hv : v ∈ certOneSet p w) :
    ℓ z v = 0 ∨ p w z v = 1 := by
  rcases isShimorinCertificate_iff.mp hp w with ⟨_, hpw_ℓ, _⟩
  have hw0 : w ∈ certZeroSet p w := (certZeroSet_certOneSet_partition hℓ hℓ_diag hp w).2.2
  have hℓwz : ℓ w z = 0 := eq_zero_of_mem_certZeroSet_of_mem_certOneSet hℓ hℓ_diag hp hw0 hz
  have hℓzw : ℓ z w = 0 := by rw [← psd_conj_apply' hℓ w z, hℓwz, map_zero]
  have hℓwv : ℓ w v = 0 := eq_zero_of_mem_certZeroSet_of_mem_certOneSet hℓ hℓ_diag hp hw0 hv
  have hdiag0 : schurKernel ℓ w z z - p w z z * ℓ z z = 0 := by
    rw [schurKernel_apply, hℓzw, zero_mul, zero_div, sub_zero, mem_certOneSet_iff.mp hz, one_mul,
      sub_self]
  have hoff0 : schurKernel ℓ w z v - p w z v * ℓ z v = 0 :=
    (posSemidef_eq_zero_of_diag_eq_zero hpw_ℓ hdiag0 v).1
  rw [schurKernel_apply, hℓzw, hℓwv, zero_mul, zero_div, sub_zero] at hoff0
  have hfac : (1 - p w z v) * ℓ z v = 0 := by linear_combination hoff0
  exact (mul_eq_zero.mp hfac).symm.imp id fun h1p ↦ (sub_eq_zero.mp h1p).symm

private lemma certOneSet_quad_ineq {k ℓ : X → X → ℂ} {p : X → X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hp : IsShimorinCertificate k ℓ p) {w v : X} (hv : v ∈ certOneSet p w) (u : X) :
    ‖(p w u v - 1) * k u v‖ ^ 2 +
      2 * ((p w u v - 1) * (k u v * k w u * k v w / k w w)).re ≤
      ‖k v w‖ ^ 2 / (k w w).re * ((p w u u).re - 1) * (k u u).re := by
  rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, _, hpw_k⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.of fun x y ↦ p w x y * k x y - schurKernel k w x y).submatrix ![u, v] ![u, v]
  have hM_psd : M.PosSemidef := hpw_k.submatrix ![u, v]
  have hdet : ‖M 0 1‖ ^ 2 ≤ (M 0 0).re * (M 1 1).re := by
    simpa [RCLike.normSq_eq_def'] using hM_psd.normSq_le 0 1
  have hkw_pos : 0 < (k w w).re := psd_re_diag_pos' hk (hk_diag w)
  have hkw_real : k w w = ((k w w).re : ℂ) := psd_diag_eq_ofReal_re' hk w
  have hM11_re : (M 1 1).re = ‖k v w‖ ^ 2 / (k w w).re := by
    have hnum : k v w * k w v = ((‖k v w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← psd_conj_apply' hk v w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hM11_eq : M 1 1 = k v w * k w v / k w w := by
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, schurKernel_apply, mem_certOneSet_iff.mp hv, one_mul]; ring
    rw [hM11_eq]; conv_lhs => rw [hnum, hkw_real]
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  have hM00_re : (M 0 0).re = ((p w u u).re - 1) * (k u u).re + ‖k u w‖ ^ 2 / (k w w).re := by
    have hnum : k u w * k w u = ((‖k u w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← psd_conj_apply' hk u w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, schurKernel_apply]
    have hre1 : (p w u u * k u u).re = (p w u u).re * (k u u).re := by
      rw [Complex.mul_re, psd_im_diag_zero' hpw_psd u, psd_im_diag_zero' hk u, mul_zero, sub_zero]
    have hre2 : (k u w * k w u / k w w).re = ‖k u w‖ ^ 2 / (k w w).re := by
      conv_lhs => rw [hnum, hkw_real]; rw [← Complex.ofReal_div, Complex.ofReal_re]
    rw [sub_sub_eq_add_sub, Complex.sub_re, Complex.add_re, hre1, hre2]; ring
  set a : ℂ := (p w u v - 1) * k u v
  set b : ℂ := k u w * k w v / k w w
  have hM01_eq : M 0 1 = a + b := by
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, schurKernel_apply, a, b]; ring
  have hnorm_ab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * conj b).re + ‖b‖ ^ 2 := by
    have h1 : ((‖a + b‖ ^ 2 : ℝ) : ℂ) = (a + b) * conj (a + b) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (a + b) * conj (a + b) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) + (a * conj b + conj (a * conj b)) + ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      have haa : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hbb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hba : b * conj a = conj (a * conj b) := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      rw [map_add]; linear_combination haa + hbb + hba
    have hre := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.add_re, Complex.conj_re] at hre
    linarith
  have hnorm_b : ‖b‖ ^ 2 = (‖k u w‖ ^ 2 / (k w w).re) * (‖k v w‖ ^ 2 / (k w w).re) := by
    have hkw_norm : ‖k w w‖ = (k w w).re := by
      conv_lhs => rw [hkw_real]; rw [Complex.norm_real, Real.norm_of_nonneg hkw_pos.le]
    have hkv_norm : ‖k w v‖ = ‖k v w‖ := by rw [← psd_conj_apply' hk v w, RCLike.norm_conj]
    simp only [b, norm_div, norm_mul, hkw_norm, hkv_norm]; field_simp [hkw_pos.ne']
  have hconj_b : conj b = k w u * k v w / k w w := by
    simp only [b, map_div₀, map_mul, psd_conj_apply' hk u w, psd_conj_apply' hk w v,
      psd_conj_apply' hk w w]
  rw [hM01_eq, hnorm_ab, hnorm_b, hconj_b, hM00_re, hM11_re] at hdet
  have hab_mul :
      a * (k w u * k v w / k w w) = (p w u v - 1) * (k u v * k w u * k v w / k w w) := by
    dsimp only [a]; ring
  rw [hab_mul] at hdet; linarith

/-- Let `w : X`, `v ∈ certOneSet p w`, and `z ∈ certZeroSet p w` for a Shimorin certificate `p` of
`(k, ℓ)` (with `k` positive semidefinite and nonvanishing on the diagonal). If `k v z = 0`, then
`(p w v u - 1) * k v u = 0` for all `u : X`, and in particular `k v u = 0` for all
`u ∈ certZeroSet p w`. -/
theorem sub_one_mul_eq_zero_of_mem_certOneSet_of_eq_zero {k ℓ : X → X → ℂ} {p : X → X → X → ℂ}
    (hk : Matrix.PosSemidef k) (hk_diag : ∀ x, k x x ≠ 0)
    (hp : IsShimorinCertificate k ℓ p) {w v z : X}
    (hv : v ∈ certOneSet p w) (hz : z ∈ certZeroSet p w) (hkvz : k v z = 0) :
    (∀ u : X, (p w v u - 1) * k v u = 0) ∧ (∀ u ∈ certZeroSet p w, k v u = 0) := by
  rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, _, _⟩
  have hkzv : k z v = 0 := by rw [← psd_conj_apply' hk v z, hkvz, map_zero]
  have hkwv0 : k v w = 0 := by
    have hineq := certOneSet_quad_ineq hk hk_diag hp hv z
    simp only [hkzv, mul_zero, zero_mul, zero_div, Complex.zero_re, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hineq
    have hkz_pos : 0 < (k z z).re := psd_re_diag_pos' hk (hk_diag z)
    have hkw_pos : 0 < (k w w).re := psd_re_diag_pos' hk (hk_diag w)
    have hneg : ((p w z z).re - 1) * (k z z).re < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (mem_certZeroSet_iff.mp hz)) hkz_pos
    have hnonneg : 0 ≤ ‖k v w‖ ^ 2 / (k w w).re := div_nonneg (sq_nonneg _) hkw_pos.le
    have hdiv0 : ‖k v w‖ ^ 2 / (k w w).re = 0 := by
      have hmul_assoc : 0 ≤ (‖k v w‖ ^ 2 / (k w w).re) * (((p w z z).re - 1) * (k z z).re) := by
        linarith
      nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hkw_pos.ne'))
  have hmain (u : X) : (p w v u - 1) * k v u = 0 := by
    have hineq := certOneSet_quad_ineq hk hk_diag hp hv u
    simp only [hkwv0, mul_zero, zero_div, Complex.zero_re, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at hineq
    have huv0 : (p w u v - 1) * k u v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hineq (sq_nonneg _)))
    have hconj := congrArg conj huv0
    rwa [map_mul, map_sub, map_one, map_zero, psd_conj_apply' hpw_psd u v,
      psd_conj_apply' hk u v] at hconj
  refine ⟨hmain, fun u hu ↦ (mul_eq_zero.mp (hmain u)).resolve_left fun hp1 ↦ ?_⟩
  have hcs : ‖p w v u‖ ^ 2 ≤ (p w v v).re * (p w u u).re := psd_norm_sq_le' hpw_psd v u
  rw [sub_eq_zero.mp hp1, norm_one, one_pow, mem_certOneSet_iff.mp hv, Complex.one_re,
    one_mul] at hcs
  linarith [mem_certZeroSet_iff.mp hu]

end CertDecomp

/-! ### 5. Equivalence of Shimorin and Strong Shimorin Certificates for Holomorphic Kernels -/

section HolomorphicCertificates

/-- If `k, ℓ` are holomorphic kernels on an open preconnected nonempty domain `Ω ⊆ Fin g → ℂ`
with nonvanishing diagonals and `(k, ℓ)` has a Shimorin certificate on `Ω`, then `k` never vanishes
on `Ω × Ω`. -/
theorem ne_zero_of_hasShimorinCertificate_of_holomorphic {g : ℕ} {Ω : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (hΩ_ne : Ω.Nonempty)
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hk : Complex.IsHolomorphicKernelOn Ω k) (hk_diag : ∀ z ∈ Ω, k z z ≠ 0)
    (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ) (hℓ_diag : ∀ z ∈ Ω, ℓ z z ≠ 0)
    (hshim : HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    ∀ z ∈ Ω, ∀ w ∈ Ω, k z w ≠ 0 := by
  intro z hz w hw hkzw
  let f : Fin 3 → (Fin g → ℂ) → ℂ := ![fun v ↦ k v z, fun v ↦ k v w, fun v ↦ ℓ v z]
  have hf_diff : ∀ i : Fin 3, DifferentiableOn ℂ (f i) Ω := fun i ↦ by
    fin_cases i; exacts [hk.differentiableOn_left hz, hk.differentiableOn_left hw,
      hℓ.differentiableOn_left hz]
  have hf_nz : ∀ i : Fin 3, ∃ v ∈ Ω, f i v ≠ 0 := fun i ↦ by
    fin_cases i; exacts [⟨z, hz, hk_diag z hz⟩, ⟨w, hw, hk_diag w hw⟩, ⟨z, hz, hℓ_diag z hz⟩]
  obtain ⟨v, hvΩ, hv_ne⟩ := Complex.exists_mem_forall_ne_zero_of_differentiableOn
    hΩ_open hΩ_conn hΩ_ne hf_diff hf_nz
  have hkzv : k z v ≠ 0 := fun h0 ↦ hv_ne 0 (by
    have h := psd_conj_apply' hk.posSemidef ⟨z, hz⟩ ⟨v, hvΩ⟩; rw [h0, map_zero] at h; exact h.symm)
  have hkwv : k w v ≠ 0 := fun h0 ↦ hv_ne 1 (by
    have h := psd_conj_apply' hk.posSemidef ⟨w, hw⟩ ⟨v, hvΩ⟩; rw [h0, map_zero] at h; exact h.symm)
  have hℓzv : ℓ z v ≠ 0 := fun h0 ↦ hv_ne 2 (by
    have h := psd_conj_apply' hℓ.posSemidef ⟨z, hz⟩ ⟨v, hvΩ⟩; rw [h0, map_zero] at h; exact h.symm)
  rcases zero_dichotomy_of_hasShimorinCertificate hk.posSemidef (fun x ↦ hk_diag x.1 x.2)
      hℓ.posSemidef (fun x ↦ hℓ_diag x.1 x.2) hshim (z := ⟨z, hz⟩) (w := ⟨w, hw⟩) hkzw ⟨v, hvΩ⟩
    with ⟨hℓ0, _⟩ | (hk1 | hk2)
  · exact hℓzv hℓ0
  · exact hkzv hk1
  · exact hkwv hk2

/-- For holomorphic kernels `k, ℓ` on an open preconnected nonempty domain `Ω ⊆ Fin g → ℂ` with
nonvanishing diagonals, `(k, ℓ)` has a Shimorin certificate on `Ω` if and only if `(k, ℓ)` has a
strong Shimorin certificate on `Ω`. -/
theorem hasShimorinCertificate_iff_hasStrongShimorinCertificate_of_holomorphic
    {g : ℕ} {Ω : Set (Fin g → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (hΩ_ne : Ω.Nonempty)
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hk : Complex.IsHolomorphicKernelOn Ω k) (hk_diag : ∀ z ∈ Ω, k z z ≠ 0)
    (hℓ : Complex.IsHolomorphicKernelOn Ω ℓ) (hℓ_diag : ∀ z ∈ Ω, ℓ z z ≠ 0) :
    HasShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) ↔
      HasStrongShimorinCertificate (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) := by
  have hk_d : ∀ x : Ω, k x.1 x.1 ≠ 0 := fun x ↦ hk_diag x.1 x.2
  have hℓ_d : ∀ x : Ω, ℓ x.1 x.1 ≠ 0 := fun x ↦ hℓ_diag x.1 x.2
  refine ⟨fun hshim ↦ ?_,
    hasShimorinCertificate_of_hasStrongShimorinCertificate hk.posSemidef hk_d hℓ_d⟩
  obtain ⟨p, hp⟩ := hasShimorinCertificate_iff.mp hshim
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  let w : Ω := ⟨w₀, hw₀⟩
  have hpart := certZeroSet_certOneSet_partition hℓ.posSemidef hℓ_d hp w
  have hone_empty : certOneSet p w = ∅ := by
    by_contra hne
    obtain ⟨v, hv1⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let f : Fin 2 → (Fin g → ℂ) → ℂ := ![fun z ↦ ℓ z v.1, fun z ↦ ℓ z w.1]
    have hf_diff : ∀ i : Fin 2, DifferentiableOn ℂ (f i) Ω := fun i ↦ by
      fin_cases i; exacts [hℓ.differentiableOn_left v.2, hℓ.differentiableOn_left w.2]
    have hf_nz : ∀ i : Fin 2, ∃ z ∈ Ω, f i z ≠ 0 := fun i ↦ by
      fin_cases i; exacts [⟨v.1, v.2, hℓ_diag v.1 v.2⟩, ⟨w.1, w.2, hℓ_diag w.1 w.2⟩]
    obtain ⟨z₀, hz₀, hz_ne⟩ := Complex.exists_mem_forall_ne_zero_of_differentiableOn
      hΩ_open hΩ_conn ⟨w₀, hw₀⟩ hf_diff hf_nz
    have hz_mem : (⟨z₀, hz₀⟩ : Ω) ∈ certZeroSet p w ∪ certOneSet p w := by
      rw [hpart.2.1]; trivial
    rcases hz_mem with hz0 | hz1
    · exact hz_ne 0 (eq_zero_of_mem_certZeroSet_of_mem_certOneSet hℓ.posSemidef hℓ_d hp hz0 hv1)
    · have h0 := eq_zero_of_mem_certZeroSet_of_mem_certOneSet hℓ.posSemidef hℓ_d hp hpart.2.2 hz1
      have h := psd_conj_apply' hℓ.posSemidef w ⟨z₀, hz₀⟩
      rw [h0, map_zero] at h
      exact hz_ne 1 h.symm
  have hlt : ∀ x : Ω, (p w x x).re < 1 := fun x ↦ by
    have hx : x ∈ certZeroSet p w ∪ certOneSet p w := by rw [hpart.2.1]; trivial
    rwa [hone_empty, Set.union_empty] at hx
  rcases isShimorinCertificate_iff.mp hp w with ⟨hpw_psd, hpw_ℓ, hpw_k⟩
  exact hasStrongShimorinCertificate_iff.mpr
    ⟨_, isStrongShimorinCertificate_of_single_point_lt_one hk.posSemidef hk_d
      hℓ.posSemidef hℓ_d hpw_psd w hpw_ℓ hpw_k hlt⟩

end HolomorphicCertificates

end Papers.arxiv_2405_16319
