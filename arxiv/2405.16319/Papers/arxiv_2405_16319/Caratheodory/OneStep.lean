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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2405_16319.Defs

import Papers.arxiv_2405_16319.Caratheodory.Equivalence
import Papers.arxiv_2405_16319.Caratheodory.Fourier

import PaperLib.Analysis.OperatorDilation.Parrott
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# One-Step Carathéodory Extensions and Sufficiency of Formal Shimorin Certificates

Characterization of the complete Carathéodory interpolation property via one-step matrix
contraction extensions (proved by finite-dimensional Parrott completion and stabilization over
multi-index length balls) together with sufficiency of formal Shimorin certificates for diagonal
holomorphic kernel pairs, for McCullough and Tsikalas, *"The complete Pick property for pairs of
kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean axioms.

## Main declarations
* `sub_mem_of_isCoinvariant_insert`, `isCoinvariant_insert_of_lt_multiLen`,
  `isCoinvariant_insert_zero_insert_erase_zero`, `sub_mem_of_mem_insert_erase_zero`.
* `HasOneStepCaratheodoryExtension`, `hasOneStepCaratheodoryExtension_def`,
  `hasOneStepCaratheodoryExtension_iff`, `oneStep_contractive_of_hasMatrixCompleteCaratheodory`,
  `hasOneStepCaratheodoryExtension_iff_hasMatrixCompleteCaratheodory`,
  `isCompleteCaratheodoryPair_iff_oneStep`.
* `conjTranspose_mul_caratheodoryBlockMatrix_apply`, `posSemidef_shiftedBlockMatrix`,
  `hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate`,
  `isCompleteCaratheodoryPair_of_hasFormalShimorinCertificate`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 5.1 (compatib): `isCoinvariant_insert_of_lt_multiLen`,
  `isCoinvariant_insert_zero_insert_erase_zero`, `sub_mem_of_mem_insert_erase_zero`,
  `sub_mem_of_isCoinvariant_insert`.
* Proposition 5.2 (convenient), Eq. (5.1) (e:Cab), Eq. (5.2) (onepoint), Eq. (5.3) (anothonepoint):
  `HasOneStepCaratheodoryExtension`, `oneStep_contractive_of_hasMatrixCompleteCaratheodory`,
  `hasOneStepCaratheodoryExtension_iff_hasMatrixCompleteCaratheodory`,
  `isCompleteCaratheodoryPair_iff_oneStep`.
* Lemma 5.7 (shifted): `posSemidef_shiftedBlockMatrix`.
* Theorem 5.6 (ShimtoCCP), Eq. (5.6) (X), Eq. (5.7) (Xplus), Eq. (5.8) (decomp):
  `hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate`,
  `isCompleteCaratheodoryPair_of_hasFormalShimorinCertificate`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

section OneStepExtension
variable {g : ℕ}

/-- If both `F` and `insert d F` are co-invariant finite sets of multi-indices, then for all
`a, b ∈ (insert d F).erase 0` with `a ≤ b`, the difference `b - a` belongs to `F`. -/
theorem sub_mem_of_isCoinvariant_insert {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hFd : IsCoinvariant ((insert d F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)))
    {a b : Fin g → ℕ} (ha : a ∈ (insert d F).erase 0) (hb : b ∈ (insert d F).erase 0)
    (hab : a ≤ b) : b - a ∈ F := by
  obtain ⟨ha0, _⟩ := Finset.mem_erase.mp ha
  rcases Finset.mem_insert.mp (Finset.mem_erase.mp hb).2 with rfl | hbF
  · rcases Finset.mem_insert.mp (hFd.sub_mem (Finset.mem_insert_self b F) a) with hba | hbaF
    · exfalso
      have hapos : 0 < multiLen a := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp ha0)
      have hale := multiLen_mono hab; have hlen := multiLen_sub hab
      rw [hba] at hlen; omega
    · exact hbaF
  · exact hF.sub_mem hbF a

/-- Adjoining a multi-index `d` whose strictly shorter multi-indices all lie in a co-invariant
finite set `F` produces a co-invariant finite set `insert d F`. -/
theorem isCoinvariant_insert_of_lt_multiLen {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hlt : ∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) :
    IsCoinvariant ((insert d F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)) := by
  rw [isCoinvariant_iff]
  refine ⟨⟨0, Finset.mem_insert_of_mem (zero_mem_of_isCoinvariant hF)⟩, fun b hb a hab ↦ ?_⟩
  rcases Finset.mem_insert.mp hb with rfl | hbF
  · by_cases had : a = b
    · exact Finset.mem_insert.mpr (Or.inl had)
    · exact Finset.mem_insert_of_mem (hlt a (multiLen_lt_of_lt (lt_of_le_of_ne hab had)))
  · exact Finset.mem_insert_of_mem ((isCoinvariant_iff.mp hF).2 b hbF a hab)

/-- If `F` is co-invariant and contains every multi-index strictly shorter than `d`, then
`insert 0 ((insert d F).erase 0)` is co-invariant. -/
theorem isCoinvariant_insert_zero_insert_erase_zero {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hlt : ∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) :
    IsCoinvariant ((insert (0 : Fin g → ℕ) ((insert d F).erase 0) : Finset (Fin g → ℕ)) :
      Set (Fin g → ℕ)) := by
  rw [Finset.insert_erase (Finset.mem_insert_of_mem (zero_mem_of_isCoinvariant hF))]
  exact isCoinvariant_insert_of_lt_multiLen hF hlt

/-- If `F` is co-invariant and contains every multi-index strictly shorter than `d`, then for all
`a, b ∈ (insert d F).erase 0` with `a ≤ b`, the difference `b - a` lies in `F`. -/
theorem sub_mem_of_mem_insert_erase_zero {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hlt : ∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F)
    {a b : Fin g → ℕ} (ha : a ∈ (insert d F).erase 0) (hb : b ∈ (insert d F).erase 0)
    (hab : a ≤ b) : b - a ∈ F :=
  sub_mem_of_isCoinvariant_insert hF (isCoinvariant_insert_of_lt_multiLen hF hlt) ha hb hab

/-- Coefficient sequences `(kc, ℓc)` satisfy the *one-step Carathéodory extension property* if for
every `J ≥ 1`, every finite co-invariant set `F`, every matrix family `c` whose Carathéodory block
matrix on `F` is a contraction, and every multi-index `d ∉ F` whose strictly shorter multi-indices
all belong to `F`, the Carathéodory block matrix of `c` on `(insert d F).erase 0` is also a
contraction. -/
def HasOneStepCaratheodoryExtension (kc ℓc : (Fin g → ℕ) → ℝ) : Prop :=
  ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
    ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
      ∀ d : Fin g → ℕ, d ∉ F → (∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) →
        ‖(caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0)
          c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1

/-- Definitional unfolding of `HasOneStepCaratheodoryExtension`. -/
theorem hasOneStepCaratheodoryExtension_def (kc ℓc : (Fin g → ℕ) → ℝ) :
    HasOneStepCaratheodoryExtension kc ℓc =
      (∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
          ∀ d : Fin g → ℕ, d ∉ F → (∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) →
            ‖(caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0)
              c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) := by rfl

/-- Logical equivalence unfolding `HasOneStepCaratheodoryExtension`. -/
@[grind =]
theorem hasOneStepCaratheodoryExtension_iff {kc ℓc : (Fin g → ℕ) → ℝ} :
    HasOneStepCaratheodoryExtension kc ℓc ↔
      ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
          ∀ d : Fin g → ℕ, d ∉ F → (∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) →
            ‖(caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0)
              c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by rfl

/-- Under `HasMatrixCompleteCaratheodory kc ℓc`, if both `F` and `insert d F` are co-invariant and
the Carathéodory block matrix of `c` on `F` is a contraction, then the Carathéodory block matrix of
`c` on `(insert d F).erase 0` is also a contraction. -/
theorem oneStep_contractive_of_hasMatrixCompleteCaratheodory {kc ℓc : (Fin g → ℕ) → ℝ}
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) {J : ℕ} (hJ : 1 ≤ J)
    {F : Finset (Fin g → ℕ)} (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hFd : IsCoinvariant ((insert d F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)))
    {c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hC : ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ‖(caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0)
      c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [hasMatrixCompleteCaratheodory_def] at hCC
  obtain ⟨cExt, hagree, hG⟩ := hCC J hJ F hF c hC
  have heq : caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0) cExt =
      caratheodoryBlockMatrix kc ℓc (F := (insert d F).erase 0) c := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp only [caratheodoryBlockMatrix_apply]
    split_ifs with hab
    · rw [hagree _ (sub_mem_of_isCoinvariant_insert hF hFd a.2 b.2 hab)]
    · rfl
  simpa only [heq] using hG ((insert d F).erase 0)

private lemma exists_insert_contractive_of_oneStep {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk0 : 0 < kc 0) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hOne : HasOneStepCaratheodoryExtension kc ℓc) {J : ℕ} (hJ : 1 ≤ J)
    {F : Finset (Fin g → ℕ)} (hF : IsCoinvariant (F : Set (Fin g → ℕ)))
    {c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hC : ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    {d : Fin g → ℕ} (hd : d ∉ F) (hlt : ∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F) :
    ∃ c' : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ, (∀ a ∈ F, c' a = c a) ∧
      ‖(caratheodoryBlockMatrix kc ℓc (F := insert d F)
        c').toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  classical
  let Fd : Finset (Fin g → ℕ) := insert d F
  let Fp : Finset (Fin g → ℕ) := Fd.erase 0
  have hF_down := (isCoinvariant_iff.mp hF).2
  have h0F : (0 : Fin g → ℕ) ∈ F := zero_mem_of_isCoinvariant hF
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ h0F)
  have h0_ins : (0 : Fin g → ℕ) ∈ Fd := Finset.mem_insert_of_mem h0F
  have hd_ins : d ∈ Fd := Finset.mem_insert_self d F
  have hd_Fp : d ∈ Fp := Finset.mem_erase.mpr ⟨hd0, hd_ins⟩
  have hFp_erase : Fp.erase d = F.erase 0 := by
    ext a; simp only [Fp, Fd, Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨had, ha0, h⟩ ↦ ⟨ha0, h.resolve_left had⟩,
      fun ⟨ha0, haF⟩ ↦ ⟨by rintro rfl; exact hd haF, ha0, Or.inr haF⟩⟩
  have hCFp := hOne J hJ F hF c hC d hd hlt
  let A : Matrix (Fin J) (F × Fin J) ℂ :=
    Matrix.of fun i bj ↦ caratheodoryBlockMatrix kc ℓc (F := F) c (⟨0, h0F⟩, i) bj
  let C : Matrix (Fp × Fin J) (F × Fin J) ℂ := Matrix.of fun ai bj ↦
    if ai.1.1 ≤ bj.1.1 then
      ((Real.sqrt (kc ai.1.1 / ℓc bj.1.1) : ℝ) : ℂ) * c (bj.1.1 - ai.1.1) ai.2 bj.2 else 0
  let D : Matrix (Fp × Fin J) (Fin J) ℂ :=
    Matrix.of fun ai j ↦ caratheodoryBlockMatrix kc ℓc (F := Fp) c ai (⟨d, hd_Fp⟩, j)
  have hcol : ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    let rowTerm (a : Fin g → ℕ) (i : Fin J) : ℝ := ‖∑ bj : F × Fin J,
      (if a ≤ bj.1.1 then ((Real.sqrt (kc a / ℓc bj.1.1) : ℝ) : ℂ) * c (bj.1.1 - a) i bj.2
        else 0) * x.ofLp bj‖ ^ 2
    have hA (i : Fin J) : ‖((Matrix.fromRows A C).mulVec x.ofLp) (Sum.inl i)‖ ^ 2 = rowTerm 0 i :=
      by
        simp only [A, rowTerm, Matrix.fromRows_apply_inl, Matrix.of_apply, Matrix.mulVec,
          dotProduct]
        congr 2; refine Finset.sum_congr rfl fun ⟨b, j⟩ _ ↦ ?_
        simp [caratheodoryBlockMatrix_apply, show (0 : Fin g → ℕ) ≤ b.1 from fun _ ↦ Nat.zero_le _]
    have hC_eq (ai : Fp × Fin J) :
        ‖((Matrix.fromRows A C).mulVec x.ofLp) (Sum.inr ai)‖ ^ 2 = rowTerm ai.1.1 ai.2 := by
      simp [C, rowTerm, Matrix.mulVec, dotProduct]
    have hCF : ∀ ai : F × Fin J,
        ‖((caratheodoryBlockMatrix kc ℓc (F := F) c).mulVec x.ofLp) ai‖ ^ 2 =
          rowTerm ai.1.1 ai.2 := fun ⟨a, i⟩ ↦ by
      simp only [rowTerm, Matrix.mulVec, dotProduct]
      congr 2; exact Finset.sum_congr rfl fun ⟨b, j⟩ _ ↦ by simp [caratheodoryBlockMatrix_apply]
    have hrow_d : ∑ i : Fin J, rowTerm d i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have h0sum : (∑ bj : F × Fin J, (if d ≤ bj.1.1 then
          ((Real.sqrt (kc d / ℓc bj.1.1) : ℝ) : ℂ) * c (bj.1.1 - d) i bj.2 else 0) *
          x.ofLp bj) = 0 := Finset.sum_eq_zero fun bj _ ↦ by
        rw [ite_eq_right (fun hle ↦ hd (hF_down bj.1.1 bj.1.2 d hle)), zero_mul]
      dsimp only [rowTerm]; rw [h0sum]; simp
    have hsplit : (∑ r : Fin J ⊕ (Fp × Fin J), ‖((Matrix.fromRows A C).mulVec x.ofLp) r‖ ^ 2) =
        ∑ p : F × Fin J, ‖((caratheodoryBlockMatrix kc ℓc (F := F) c).mulVec x.ofLp) p‖ ^ 2 := by
      rw [Fintype.sum_sum_type]; simp_rw [hA, Fintype.sum_prod_type, hC_eq, hCF]
      rw [Finset.sum_coe_sort Fp (fun a ↦ ∑ i : Fin J, rowTerm a i),
        Finset.sum_coe_sort F (fun a ↦ ∑ i : Fin J, rowTerm a i),
        ← Finset.add_sum_erase Fp (fun a ↦ ∑ i : Fin J, rowTerm a i) hd_Fp, hrow_d, zero_add,
        hFp_erase, Finset.add_sum_erase F (fun a ↦ ∑ i : Fin J, rowTerm a i) h0F]
    change (∑ r : Fin J ⊕ (Fp × Fin J), ‖((Matrix.fromRows A C).mulVec x.ofLp) r‖ ^ 2) ≤ ‖x‖ ^ 2
    rw [hsplit]
    have hx := ContinuousLinearMap.le_of_opNorm_le _ hC x; rw [one_mul] at hx
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  have hrow : ‖(Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    let yVec (b : Fin g → ℕ) (j : Fin J) : ℂ :=
      if b = d then y.ofLp (Sum.inr j)
      else if hb : b ∈ F then y.ofLp (Sum.inl (⟨b, hb⟩, j)) else 0
    let z : EuclideanSpace ℂ (Fp × Fin J) := WithLp.toLp 2 fun bj ↦ yVec bj.1.1 bj.2
    have hyVec_F (b : Fin g → ℕ) (hb : b ∈ F) (j : Fin J) :
        yVec b j = y.ofLp (Sum.inl (⟨b, hb⟩, j)) := by
      simp [yVec, hb, show b ≠ d from by rintro rfl; exact hd hb]
    have hmul : ∀ ai : Fp × Fin J, ((Matrix.fromCols C D).mulVec y.ofLp) ai =
        ((caratheodoryBlockMatrix kc ℓc (F := Fp) c).mulVec z.ofLp) ai := fun ⟨a, i⟩ ↦ by
      rw [Matrix.fromCols_mulVec, Pi.add_apply]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      let colTerm (b : Fin g → ℕ) : ℂ := ∑ j : Fin J,
        (if a.1 ≤ b then ((Real.sqrt (kc a.1 / ℓc b) : ℝ) : ℂ) * c (b - a.1) i j else 0) *
          yVec b j
      have hcol_F : (∑ bj : F × Fin J, C (a, i) bj * y.ofLp (Sum.inl bj)) =
          ∑ b ∈ F, colTerm b := by
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (Finset.sum_coe_sort F colTerm)
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← hyVec_F b.1 b.2 j]; rfl
      have hcol_d : (∑ j : Fin J, D (a, i) j * y.ofLp (Sum.inr j)) = colTerm d :=
        Finset.sum_congr rfl fun j _ ↦ by simp [D, yVec, caratheodoryBlockMatrix_apply]
      have hcol_Fp : (∑ bj : Fp × Fin J,
            caratheodoryBlockMatrix kc ℓc (F := Fp) c (a, i) bj * z.ofLp bj) =
          ∑ b ∈ Fp, colTerm b := by
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (Finset.sum_coe_sort Fp colTerm)
        exact Finset.sum_congr rfl fun j _ ↦ by simp [caratheodoryBlockMatrix_apply, z]
      have hcol_0 : colTerm 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
        simp [show ¬ a.1 ≤ 0 from fun hle ↦
          (Finset.mem_erase.mp a.2).1 (le_antisymm hle fun _ ↦ Nat.zero_le _)]
      rw [hcol_F, hcol_d, hcol_Fp, ← Finset.add_sum_erase F colTerm h0F, hcol_0, zero_add,
        ← hFp_erase, add_comm, Finset.add_sum_erase Fp colTerm hd_Fp]
    have hz_le : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_prod_type]
      have hzp := Finset.sum_coe_sort Fp (fun b ↦ ∑ j : Fin J, ‖yVec b j‖ ^ 2)
      have hyp : (∑ b : F, ∑ j : Fin J, ‖y.ofLp (Sum.inl (b, j))‖ ^ 2) =
          ∑ b ∈ F, ∑ j : Fin J, ‖yVec b j‖ ^ 2 :=
        (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [← hyVec_F b.1 b.2 j]).trans
          (Finset.sum_coe_sort F (fun b ↦ ∑ j : Fin J, ‖yVec b j‖ ^ 2))
      have hd_eq : (∑ j : Fin J, ‖yVec d j‖ ^ 2) = ∑ j : Fin J, ‖y.ofLp (Sum.inr j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [yVec]
      change (∑ b : Fp, ∑ j : Fin J, ‖yVec b.1 j‖ ^ 2) ≤ _
      rw [hzp, hyp, ← Finset.add_sum_erase Fp _ hd_Fp, hFp_erase, hd_eq,
        ← Finset.add_sum_erase F _ h0F]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖yVec 0 j‖]
    change (∑ ai : Fp × Fin J, ‖((Matrix.fromCols C D).mulVec y.ofLp) ai‖ ^ 2) ≤ ‖y‖ ^ 2
    simp_rw [hmul]
    have hz := ContinuousLinearMap.le_of_opNorm_le _ hCFp z; rw [one_mul] at hz
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [EuclideanSpace.norm_sq_eq] at hsq; exact hsq.trans hz_le
  obtain ⟨B, hB⟩ := Matrix.exists_fromBlocks_toEuclideanLin_opNorm_le_one A C D hcol hrow
  let s : ℝ := Real.sqrt (kc 0 / ℓc d)
  have hs_ne : (s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hk0 (hℓ_pos d))).ne'
  let c' : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ := Function.update c d ((s : ℂ)⁻¹ • B)
  have hagree : ∀ a ∈ F, c' a = c a := fun a ha ↦
    Function.update_of_ne (by rintro rfl; exact hd ha) _ _
  let eRow : Fin J ⊕ (Fp × Fin J) ≃ Fd × Fin J :=
    { toFun := Sum.elim (fun i ↦ (⟨0, h0_ins⟩, i))
        (fun ai ↦ (⟨ai.1.1, Finset.mem_of_mem_erase ai.1.2⟩, ai.2))
      invFun := fun ai ↦ if ha0 : ai.1.1 = 0 then Sum.inl ai.2
        else Sum.inr (⟨ai.1.1, Finset.mem_erase.mpr ⟨ha0, ai.1.2⟩⟩, ai.2)
      left_inv := fun x ↦ by
        rcases x with i | ⟨⟨a, ha⟩, i⟩
        · simp
        · dsimp only [Sum.elim_inr]; rw [dite_eq_right (Finset.mem_erase.mp ha).1]
      right_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by by_cases ha0 : a = 0 <;> simp [ha0] }
  let eCol : (F × Fin J) ⊕ Fin J ≃ Fd × Fin J :=
    { toFun := Sum.elim (fun bj ↦ (⟨bj.1.1, Finset.mem_insert_of_mem bj.1.2⟩, bj.2))
        (fun j ↦ (⟨d, hd_ins⟩, j))
      invFun := fun bj ↦ if hbd : bj.1.1 = d then Sum.inr bj.2
        else Sum.inl (⟨bj.1.1, (Finset.mem_insert.mp bj.1.2).resolve_left hbd⟩, bj.2)
      left_inv := fun x ↦ by
        rcases x with ⟨⟨b, hb⟩, j⟩ | j
        · dsimp only [Sum.elim_inl]; rw [dite_eq_right (by rintro rfl; exact hd hb)]
        · simp
      right_inv := fun ⟨⟨b, _⟩, _⟩ ↦ by by_cases hbd : b = d <;> simp [hbd] }
  have hmat : Matrix.reindex eRow eCol (Matrix.fromBlocks A B C D) =
      caratheodoryBlockMatrix kc ℓc (F := Fd) c' := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eRow, eCol, Equiv.coe_fn_symm_mk,
      caratheodoryBlockMatrix_apply]
    by_cases ha0 : a.1 = 0
    · by_cases hbd : b.1 = d
      · have h0le : (0 : Fin g → ℕ) ≤ d := fun _ ↦ Nat.zero_le _
        have hsub : d - (0 : Fin g → ℕ) = d := by ext; simp
        simp only [ha0, hbd, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, h0le, ↓reduceIte, hsub,
          c', Function.update_self, Matrix.smul_apply, smul_eq_mul]
        change B i j = (s : ℂ) * ((s : ℂ)⁻¹ * B i j)
        rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
      · have hbF : b.1 ∈ F := (Finset.mem_insert.mp b.2).resolve_left hbd
        have h0le : (0 : Fin g → ℕ) ≤ b.1 := fun _ ↦ Nat.zero_le _
        have hsub : b.1 - (0 : Fin g → ℕ) = b.1 := by ext; simp
        simp only [ha0, hbd, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply,
          caratheodoryBlockMatrix_apply, h0le, ↓reduceIte, hsub, hagree b.1 hbF]
    · have haFp : a.1 ∈ Fp := Finset.mem_erase.mpr ⟨ha0, a.2⟩
      by_cases hbd : b.1 = d
      · simp only [ha0, hbd, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, D, Matrix.of_apply,
          caratheodoryBlockMatrix_apply]
        split_ifs with hab
        · rw [hagree _ (sub_mem_of_mem_insert_erase_zero hF hlt haFp hd_Fp hab)]
        · rfl
      · have hbF : b.1 ∈ F := (Finset.mem_insert.mp b.2).resolve_left hbd
        simp only [ha0, hbd, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, C, Matrix.of_apply]
        split_ifs with hab
        · rw [hagree _ (hF.sub_mem hbF a.1)]
        · rfl
  exact ⟨c', hagree, by rw [← hmat, opNorm_reindex_eq]; exact hB⟩

private def multiLenBall (M : ℕ) : Finset (Fin g → ℕ) :=
  (multiBox fun _ : Fin g ↦ M).filter fun a ↦ multiLen a ≤ M

private lemma mem_multiLenBall {M : ℕ} {a : Fin g → ℕ} :
    a ∈ multiLenBall (g := g) M ↔ multiLen a ≤ M := by
  simp only [multiLenBall, Finset.mem_filter, mem_multiBox_iff, Pi.le_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (apply_le_multiLen a j).trans h, h⟩⟩

private lemma isCoinvariant_union_multiLenBall {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) (M : ℕ) :
    IsCoinvariant (((F ∪ multiLenBall M : Finset (Fin g → ℕ)) : Set (Fin g → ℕ))) := by
  rw [isCoinvariant_iff]
  refine ⟨⟨0, Finset.mem_union_left _ (zero_mem_of_isCoinvariant hF)⟩, fun b hb a hab ↦ ?_⟩
  rcases Finset.mem_union.mp hb with hbF | hbM
  · exact Finset.mem_union_left _ ((isCoinvariant_iff.mp hF).2 b hbF a hab)
  · exact Finset.mem_union_right _
      (mem_multiLenBall.mpr ((multiLen_mono hab).trans (mem_multiLenBall.mp hbM)))

private lemma exists_union_multiLenBall_contractive {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk0 : 0 < kc 0) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hOne : HasOneStepCaratheodoryExtension kc ℓc) {J : ℕ} (hJ : 1 ≤ J) (M : ℕ) :
    ∀ (n : ℕ) (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
      (multiLenBall M \ F).card = n →
      ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
        ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
        ∃ c' : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ, (∀ a ∈ F, c' a = c a) ∧
          ‖(caratheodoryBlockMatrix kc ℓc (F := F ∪ multiLenBall M)
            c').toEuclideanLin.toContinuousLinearMap‖ ≤ 1
  | 0, F, _, hcard, c, hC => by
    rw [Finset.union_eq_left.mpr
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))]
    exact ⟨c, fun _ _ ↦ rfl, hC⟩
  | n + 1, F, hF, hcard, c, hC => by
    obtain ⟨d, hd_mem, hd_min⟩ := Finset.exists_min_image (multiLenBall M \ F) multiLen
      (Finset.card_pos.mp (hcard ▸ Nat.succ_pos n))
    obtain ⟨hd_ball, hdF⟩ := Finset.mem_sdiff.mp hd_mem
    have hlt : ∀ a : Fin g → ℕ, multiLen a < multiLen d → a ∈ F := fun a ha ↦ by
      by_contra haF
      have ha_ball := mem_multiLenBall.mpr (ha.le.trans (mem_multiLenBall.mp hd_ball))
      have := hd_min a (Finset.mem_sdiff.mpr ⟨ha_ball, haF⟩); omega
    obtain ⟨c₁, hc₁_agree, hc₁_norm⟩ :=
      exists_insert_contractive_of_oneStep hk0 hℓ_pos hOne hJ hF hC hdF hlt
    have hsdiff_eq : multiLenBall M \ insert d F = (multiLenBall M \ F).erase d := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hcard' : (multiLenBall M \ insert d F).card = n := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hd_mem, hcard]; rfl
    obtain ⟨c', hc'_agree, hc'_norm⟩ :=
      exists_union_multiLenBall_contractive hk0 hℓ_pos hOne hJ M n (insert d F)
        (isCoinvariant_insert_of_lt_multiLen hF hlt) hcard' c₁ hc₁_norm
    have hunion : insert d F ∪ multiLenBall M = F ∪ multiLenBall M := by
      ext a; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ Or.inr (h2 ▸ hd_ball)) Or.inl) Or.inr,
        fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr⟩
    rw [hunion] at hc'_norm
    exact ⟨c', fun a ha ↦ (hc'_agree a (Finset.mem_insert_of_mem ha)).trans (hc₁_agree a ha),
      hc'_norm⟩

/-- Equivalence between the one-step Carathéodory extension property and the matrix complete
Carathéodory extension property for coefficient sequences with `0 < kc 0` and positive `ℓc`. -/
theorem hasOneStepCaratheodoryExtension_iff_hasMatrixCompleteCaratheodory
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk0 : 0 < kc 0) (hℓ_pos : ∀ a, 0 < ℓc a) :
    HasOneStepCaratheodoryExtension kc ℓc ↔ HasMatrixCompleteCaratheodory kc ℓc := by
  classical
  constructor
  · rw [hasMatrixCompleteCaratheodory_def]
    intro hOne J hJ F hF c hC
    have hball0 : F ∪ multiLenBall 0 = F := Finset.union_eq_left.mpr fun a ha ↦ by
      have ha0 : a = 0 := multiLen_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (mem_multiLenBall.mp ha))
      exact ha0 ▸ zero_mem_of_isCoinvariant hF
    let chain : ∀ M : ℕ, { cM : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ //
        ‖(caratheodoryBlockMatrix kc ℓc (F := F ∪ multiLenBall M)
          cM).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 } :=
      Nat.rec ⟨c, by rwa [hball0]⟩ fun M prev ↦
        let hex := exists_union_multiLenBall_contractive hk0 hℓ_pos hOne hJ M.succ _
          (F ∪ multiLenBall M) (isCoinvariant_union_multiLenBall hF M) rfl prev.1 prev.2
        ⟨hex.choose, by
          have hunion : F ∪ multiLenBall M ∪ multiLenBall M.succ = F ∪ multiLenBall M.succ := by
            rw [Finset.union_assoc, Finset.union_eq_right.mpr fun a ha ↦
              mem_multiLenBall.mpr ((mem_multiLenBall.mp ha).trans (Nat.le_succ M))]
          exact hunion ▸ hex.choose_spec.2⟩
    have hstab : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ∀ a ∈ F ∪ multiLenBall M₁,
        (chain M₂).1 a = (chain M₁).1 a := by
      intro M₁ M₂ hle; induction hle with
      | refl => intro _ _; rfl
      | @step k hMk ih =>
        intro a ha
        have hak : a ∈ F ∪ multiLenBall k := (Finset.mem_union.mp ha).elim
          (Finset.mem_union_left _) fun haM ↦
            Finset.mem_union_right _ (mem_multiLenBall.mpr ((mem_multiLenBall.mp haM).trans hMk))
        exact ((exists_union_multiLenBall_contractive hk0 hℓ_pos hOne hJ (k + 1) _
          (F ∪ multiLenBall k) (isCoinvariant_union_multiLenBall hF k) rfl
          (chain k).1 (chain k).2).choose_spec.1 a hak).trans (ih a ha)
    let cExt (a : Fin g → ℕ) : Matrix (Fin J) (Fin J) ℂ := (chain (multiLen a)).1 a
    refine ⟨cExt, fun a ha ↦ hstab (Nat.zero_le _) a (Finset.mem_union_left _ ha), fun G ↦ ?_⟩
    let M : ℕ := G.sup multiLen
    have hG_sub : ∀ a ∈ G, a ∈ F ∪ multiLenBall M := fun a ha ↦
      Finset.mem_union_right _ (mem_multiLenBall.mpr (Finset.le_sup (f := multiLen) ha))
    let emb : G × Fin J → (F ∪ multiLenBall M : Finset (Fin g → ℕ)) × Fin J :=
      fun ai ↦ (⟨ai.1.1, hG_sub ai.1.1 ai.1.2⟩, ai.2)
    have hemb_inj : Function.Injective emb := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl
    have hsub_eq : caratheodoryBlockMatrix kc ℓc (F := G) cExt =
        (caratheodoryBlockMatrix kc ℓc (F := F ∪ multiLenBall M)
          (chain M).1).submatrix emb emb := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp only [caratheodoryBlockMatrix_apply, Matrix.submatrix_apply, emb]
      split_ifs with hab
      · have hlen : multiLen (b.1 - a.1) ≤ M :=
          (multiLen_mono (fun r ↦ Nat.sub_le (b.1 r) (a.1 r))).trans
            (Finset.le_sup (f := multiLen) b.2)
        exact congrArg (fun M' : Matrix (Fin J) (Fin J) ℂ ↦
          ((Real.sqrt (kc a.1 / ℓc b.1) : ℝ) : ℂ) * M' i j)
          (hstab hlen (b.1 - a.1) (Finset.mem_union_right _ (mem_multiLenBall.mpr le_rfl))).symm
      · rfl
    rw [hsub_eq]; exact opNorm_le_one_of_submatrix (chain M).2 hemb_inj hemb_inj
  · intro hCC J hJ F hF c hC d _ hlt
    exact oneStep_contractive_of_hasMatrixCompleteCaratheodory hCC hJ hF
      (isCoinvariant_insert_of_lt_multiLen hF hlt) hC

/-- A pair `(k, ℓ)` of diagonal holomorphic kernels on `Ω` with coefficient sequences `(kc, ℓc)`
is a complete Carathéodory pair if and only if `(kc, ℓc)` satisfies the one-step Carathéodory
extension property. -/
theorem isCompleteCaratheodoryPair_iff_oneStep {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔ HasOneStepCaratheodoryExtension kc ℓc :=
  (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk hℓ).trans
    (hasOneStepCaratheodoryExtension_iff_hasMatrixCompleteCaratheodory
      (hk.coeff_pos 0) hℓ.coeff_pos).symm

end OneStepExtension

section FormalShimorinSufficiency
variable {g : ℕ}

/-- Entrywise formula for the Gram product `Cᴴ * C` of a Carathéodory block matrix associated with
a nonnegative numerator sequence `fc` and an arbitrary denominator sequence `ℓc`. -/
theorem conjTranspose_mul_caratheodoryBlockMatrix_apply {fc ℓc : (Fin g → ℕ) → ℝ}
    (hfc : ∀ a, 0 ≤ fc a) {S : Finset (Fin g → ℕ)} {J : ℕ}
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) (ai bj : S × Fin J) :
    ((caratheodoryBlockMatrix fc ℓc (F := S) c)ᴴ *
        caratheodoryBlockMatrix fc ℓc (F := S) c) ai bj =
      (((Real.sqrt (ℓc ai.1.1) * Real.sqrt (ℓc bj.1.1))⁻¹ : ℝ) : ℂ) * ∑ u ∈ S,
        if u ≤ ai.1.1 ∧ u ≤ bj.1.1 then
          (fc u : ℂ) * ((c (ai.1.1 - u))ᴴ * c (bj.1.1 - u)) ai.2 bj.2 else 0 := by
  rcases ai with ⟨a, i⟩; rcases bj with ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let term (u : Fin g → ℕ) : ℂ :=
    if u ≤ a.1 ∧ u ≤ b.1 then (fc u : ℂ) * ((c (a.1 - u))ᴴ * c (b.1 - u)) i j else 0
  have hterm (u : S) : (∑ k : Fin J,
        ((caratheodoryBlockMatrix fc ℓc (F := S) c)ᴴ (a, i) (u, k)) *
          caratheodoryBlockMatrix fc ℓc (F := S) c (u, k) (b, j)) =
      (((Real.sqrt (ℓc a.1) * Real.sqrt (ℓc b.1))⁻¹ : ℝ) : ℂ) * term u.1 := by
    dsimp only [term]
    by_cases hu : u.1 ≤ a.1 ∧ u.1 ≤ b.1
    · simp only [hu.1, hu.2, and_self, ↓reduceIte, Matrix.conjTranspose_apply,
        caratheodoryBlockMatrix_apply, Matrix.mul_apply]
      have hsq : Real.sqrt (fc u.1 / ℓc a.1) * Real.sqrt (fc u.1 / ℓc b.1) =
          (Real.sqrt (ℓc a.1) * Real.sqrt (ℓc b.1))⁻¹ * fc u.1 := by
        rw [Real.sqrt_div (hfc u.1), Real.sqrt_div (hfc u.1), div_mul_div_comm,
          Real.mul_self_sqrt (hfc u.1), div_eq_inv_mul]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hcast : (((Real.sqrt (fc u.1 / ℓc a.1) : ℝ) : ℂ) *
          ((Real.sqrt (fc u.1 / ℓc b.1) : ℝ) : ℂ)) =
          (((Real.sqrt (ℓc a.1) * Real.sqrt (ℓc b.1))⁻¹ : ℝ) : ℂ) * (fc u.1 : ℂ) := by
        rw [← Complex.ofReal_mul, hsq, Complex.ofReal_mul]
      linear_combination (starRingEnd ℂ (c (a.1 - u.1) k i) * c (b.1 - u.1) k j) * hcast
    · simp only [hu, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, caratheodoryBlockMatrix_apply]
      by_cases h1 : u.1 ≤ a.1
      · rw [ite_eq_right (fun h2 ↦ hu ⟨h1, h2⟩), mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]
  simp_rw [hterm, ← Finset.mul_sum]; exact congrArg _ (Finset.sum_coe_sort S term)

private lemma posSemidef_shiftedBlockMatrix_of_sub_mem {F G : Finset (Fin g → ℕ)} {J : ℕ}
    {C : Matrix (F × Fin J) (F × Fin J) ℂ} (hC : C.PosSemidef) {v : Fin g → ℕ}
    (hsub : ∀ a ∈ G, v ≤ a → a - v ∈ F) :
    (Matrix.of fun ai bj : G × Fin J ↦
      if h : v ≤ ai.1.1 ∧ v ≤ bj.1.1 then
        C (⟨ai.1.1 - v, hsub ai.1.1 ai.1.2 h.1⟩, ai.2)
          (⟨bj.1.1 - v, hsub bj.1.1 bj.1.2 h.2⟩, bj.2) else 0).PosSemidef := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hC
  let A' : Matrix (F × Fin J) (G × Fin J) ℂ := Matrix.of fun p bj ↦
    if hb : v ≤ bj.1.1 then A p (⟨bj.1.1 - v, hsub bj.1.1 bj.1.2 hb⟩, bj.2) else 0
  have heq : (Matrix.of fun ai bj : G × Fin J ↦
      if h : v ≤ ai.1.1 ∧ v ≤ bj.1.1 then
        (Aᴴ * A) (⟨ai.1.1 - v, hsub ai.1.1 ai.1.2 h.1⟩, ai.2)
          (⟨bj.1.1 - v, hsub bj.1.1 bj.1.2 h.2⟩, bj.2) else 0) = A'ᴴ * A' := by
    ext ai bj; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A']
    by_cases h : v ≤ ai.1.1 ∧ v ≤ bj.1.1
    · simp [h.1, h.2]
    · rw [dite_eq_right h]; symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases h1 : v ≤ ai.1.1
      · simp [h1, show ¬ v ≤ bj.1.1 from fun h2 ↦ h ⟨h1, h2⟩]
      · simp [h1]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self A'

/-- If `F` is a co-invariant finite set of multi-indices and `C : Matrix (F × Fin J) (F × Fin J) ℂ`
is positive semidefinite, then for every shift `v : Fin g → ℕ`, the shifted block matrix on `F`
supported on `v ≤ a` and `v ≤ b` is positive semidefinite. -/
theorem posSemidef_shiftedBlockMatrix {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {J : ℕ}
    {C : Matrix (F × Fin J) (F × Fin J) ℂ} (hC : C.PosSemidef) (v : Fin g → ℕ) :
    (Matrix.of fun ai bj : F × Fin J ↦
      if v ≤ ai.1.1 ∧ v ≤ bj.1.1 then
        C (⟨ai.1.1 - v, hF.sub_mem ai.1.2 v⟩, ai.2)
          (⟨bj.1.1 - v, hF.sub_mem bj.1.2 v⟩, bj.2) else 0).PosSemidef := by
  convert posSemidef_shiftedBlockMatrix_of_sub_mem hC (G := F)
    (fun a ha _ ↦ hF.sub_mem ha v) using 1
  ext ai bj; simp only [Matrix.of_apply]; split_ifs <;> rfl

private lemma posSemidef_conj_diag_real {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (w : ι → ℝ) :
    (Matrix.of fun p q ↦ (w p : ℂ) * (w q : ℂ) * M p q).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  let A' : Matrix ι ι ℂ := Matrix.of fun r q ↦ (w q : ℂ) * A r q
  have heq : (Matrix.of fun p q ↦ (w p : ℂ) * (w q : ℂ) * (Aᴴ * A) p q) = A'ᴴ * A' := by
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A',
      Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self A'

private lemma scaledDefect_apply {kc ℓc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_pos : ∀ a, 0 < ℓc a) {S : Finset (Fin g → ℕ)} {J : ℕ}
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) (B : (Fin g → ℕ) → Finset (Fin g → ℕ))
    (hB : ∀ (a : S) (b u : Fin g → ℕ), (u ∈ S ∧ u ≤ a.1 ∧ u ≤ b) ↔ (u ∈ B a.1 ∧ u ≤ b))
    (ai bj : S × Fin J) :
    ((Real.sqrt (ℓc ai.1.1) : ℝ) : ℂ) * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) *
        (1 - (caratheodoryBlockMatrix kc ℓc (F := S) c)ᴴ *
          caratheodoryBlockMatrix kc ℓc (F := S) c) ai bj =
      (if ai = bj then (ℓc ai.1.1 : ℂ) else 0) -
      ∑ u ∈ B ai.1.1,
        if u ≤ bj.1.1 then (kc u : ℂ) * ((c (ai.1.1 - u))ᴴ * c (bj.1.1 - u)) ai.2 bj.2 else 0 := by
  classical
  rcases ai with ⟨a, i⟩; rcases bj with ⟨b, j⟩
  rw [Matrix.sub_apply, mul_sub, conjTranspose_mul_caratheodoryBlockMatrix_apply hk_nn]
  have hs_ne : (((Real.sqrt (ℓc a.1) * Real.sqrt (ℓc b.1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_pos (Real.sqrt_pos.mpr (hℓ_pos a.1)) (Real.sqrt_pos.mpr (hℓ_pos b.1))).ne'
  rw [← Complex.ofReal_mul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  congr 1
  · by_cases hab : (a, i) = (b, j)
    · cases hab; simp [Real.mul_self_sqrt (hℓ_pos a.1).le]
    · simp [Matrix.one_apply_ne hab, hab]
  · rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp only [Finset.mem_filter]; exact hB a b.1 u

/-- If `(kc, ℓc)` are strictly positive multi-sequences admitting a formal Shimorin certificate,
then `(kc, ℓc)` satisfies the matrix complete Carathéodory extension property. -/
theorem hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hcert : HasFormalShimorinCertificate kc ℓc) :
    HasMatrixCompleteCaratheodory kc ℓc := by
  classical
  rw [← hasOneStepCaratheodoryExtension_iff_hasMatrixCompleteCaratheodory (hk_pos 0) hℓ_pos]
  obtain ⟨tc, htc⟩ := hasFormalShimorinCertificate_iff.mp hcert
  obtain ⟨_, htc_nn, gc, hc, hgc_nn, hhc_nn, _, _, hℓ_eq, hk_eq⟩ :=
    isFormalShimorinCertificate_iff.mp htc
  intro J _ F hF c hC d _ hlt
  let Fp : Finset (Fin g → ℕ) := (insert d F).erase 0
  have hFd : IsCoinvariant ((insert d F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)) :=
    isCoinvariant_insert_of_lt_multiLen hF hlt
  have hF_down := (isCoinvariant_iff.mp hF).2
  have hFd_down := (isCoinvariant_iff.mp hFd).2
  have hsub_Fp : ∀ a ∈ Fp, ∀ b ∈ Fp, a ≤ b → b - a ∈ F :=
    fun _ ha _ hb hab ↦ sub_mem_of_isCoinvariant_insert hF hFd ha hb hab
  rw [matrix_opNorm_le_one_iff_posSemidef] at hC ⊢
  let X : Matrix (F × Fin J) (F × Fin J) ℂ :=
    1 - (caratheodoryBlockMatrix kc ℓc (F := F) c)ᴴ * caratheodoryBlockMatrix kc ℓc (F := F) c
  let Xtilde : Matrix (F × Fin J) (F × Fin J) ℂ := Matrix.of fun ai bj ↦
    ((Real.sqrt (ℓc ai.1.1) : ℝ) : ℂ) * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) * X ai bj
  have hXtilde_psd : Xtilde.PosSemidef :=
    posSemidef_conj_diag_real hC fun ai ↦ Real.sqrt (ℓc ai.1.1)
  have hXtilde_apply := scaledDefect_apply (fun a ↦ (hk_pos a).le) hℓ_pos (S := F) c multiBox
    fun a b u ↦ by
      simp only [mem_multiBox_iff]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hF_down a.1 a.2 u h1, h1, h2⟩⟩
  let Xp : Matrix (Fp × Fin J) (Fp × Fin J) ℂ :=
    1 - (caratheodoryBlockMatrix kc ℓc (F := Fp) c)ᴴ * caratheodoryBlockMatrix kc ℓc (F := Fp) c
  let Xptilde : Matrix (Fp × Fin J) (Fp × Fin J) ℂ := Matrix.of fun ai bj ↦
    ((Real.sqrt (ℓc ai.1.1) : ℝ) : ℂ) * ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) * Xp ai bj
  have hFp_box (a : Fp) (b u : Fin g → ℕ) :
      (u ∈ Fp ∧ u ≤ a.1 ∧ u ≤ b) ↔ (u ∈ multiBoxPos a.1 ∧ u ≤ b) := by
    simp only [Fp, Finset.mem_erase, mem_multiBoxPos_iff]
    exact ⟨fun ⟨⟨hu0, _⟩, h1, h2⟩ ↦ ⟨⟨h1, hu0⟩, h2⟩,
      fun ⟨⟨h1, hu0⟩, h2⟩ ↦ ⟨⟨hu0, hFd_down a.1 (Finset.mem_of_mem_erase a.2) u h1⟩, h1, h2⟩⟩
  have hXptilde_apply :=
    scaledDefect_apply (fun a ↦ (hk_pos a).le) hℓ_pos (S := Fp) c multiBoxPos hFp_box
  let Gtilde : Matrix (Fp × Fin J) (Fp × Fin J) ℂ := Matrix.diagonal fun ai ↦ (gc ai.1.1 : ℂ)
  let Ch : Matrix (Fp × Fin J) (Fp × Fin J) ℂ := caratheodoryBlockMatrix hc (fun _ ↦ 1) (F := Fp) c
  let Htilde : Matrix (Fp × Fin J) (Fp × Fin J) ℂ := Chᴴ * Ch
  let Xv (v : Fp) : Matrix (Fp × Fin J) (Fp × Fin J) ℂ := Matrix.of fun ai bj ↦
    if h : v.1 ≤ ai.1.1 ∧ v.1 ≤ bj.1.1 then
      Xtilde (⟨ai.1.1 - v.1, hsub_Fp v.1 v.2 ai.1.1 ai.1.2 h.1⟩, ai.2)
        (⟨bj.1.1 - v.1, hsub_Fp v.1 v.2 bj.1.1 bj.1.2 h.2⟩, bj.2) else 0
  have hHtilde_apply (ai bj : Fp × Fin J) : Htilde ai bj = ∑ u ∈ multiBoxPos ai.1.1,
      if u ≤ bj.1.1 then (hc u : ℂ) * ((c (ai.1.1 - u))ᴴ * c (bj.1.1 - u)) ai.2 bj.2 else 0 := by
    dsimp only [Htilde, Ch]
    rw [conjTranspose_mul_caratheodoryBlockMatrix_apply hhc_nn]
    simp only [Real.sqrt_one, mul_one, inv_one, Complex.ofReal_one, one_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp only [Finset.mem_filter]; exact hFp_box ai.1 bj.1.1 u
  have hdecomp : Xptilde = Gtilde + Htilde + ∑ v : Fp, tc v.1 • Xv v := by
    ext ⟨a, i⟩ ⟨b, j⟩
    dsimp only [Xptilde, Xp]
    rw [Matrix.of_apply, hXptilde_apply (a, i) (b, j), Matrix.add_apply, Matrix.add_apply,
      hHtilde_apply, Matrix.sum_apply]
    have ha0 : a.1 ≠ 0 := (Finset.mem_erase.mp a.2).1
    let M (p q : Fin g → ℕ) : ℂ := ((c p)ᴴ * c q) i j
    have hsum_k : (∑ u ∈ multiBoxPos a.1,
          if u ≤ b.1 then (kc u : ℂ) * M (a.1 - u) (b.1 - u) else 0) =
        (∑ v ∈ multiBoxPos a.1, if v ≤ b.1 then
          (tc v : ℂ) * ∑ w ∈ multiBox (a.1 - v),
            if w ≤ b.1 - v then (kc w : ℂ) * M (a.1 - v - w) (b.1 - v - w) else 0 else 0) -
        ∑ u ∈ multiBoxPos a.1, if u ≤ b.1 then (hc u : ℂ) * M (a.1 - u) (b.1 - u) else 0 := by
      have hk_sub : ∀ u ∈ multiBoxPos a.1,
          (if u ≤ b.1 then (kc u : ℂ) * M (a.1 - u) (b.1 - u) else 0) =
          (if u ≤ b.1 then (∑ v ∈ multiBoxPos u, (tc v : ℂ) * (kc (u - v) : ℂ)) *
            M (a.1 - u) (b.1 - u) else 0) -
          (if u ≤ b.1 then (hc u : ℂ) * M (a.1 - u) (b.1 - u) else 0) := fun u hu ↦ by
        have hku : (kc u : ℂ) =
            (∑ v ∈ multiBoxPos u, (tc v : ℂ) * (kc (u - v) : ℂ)) - (hc u : ℂ) := by
          have := congrArg Complex.ofReal (hk_eq u (mem_multiBoxPos_iff.mp hu).2)
          push_cast at this; linear_combination this
        by_cases hub : u ≤ b.1
        · rw [ite_eq_left hub, ite_eq_left hub, ite_eq_left hub, hku, sub_mul]
        · rw [ite_eq_right hub, ite_eq_right hub, ite_eq_right hub, sub_zero]
      rw [Finset.sum_congr rfl hk_sub, Finset.sum_sub_distrib]; congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        obtain ⟨⟨⟨hua, _⟩, hub⟩, hvu, hv0⟩ := by
          simpa [Finset.mem_sigma, Finset.mem_filter, mem_multiBoxPos_iff] using hp
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiBoxPos_iff, mem_multiBox_iff]
        exact ⟨⟨⟨hvu.trans hua, hv0⟩, hvu.trans hub⟩, fun r ↦ Nat.sub_le_sub_right (hua r) _,
          fun r ↦ Nat.sub_le_sub_right (hub r) _⟩
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
        dsimp only at heq ⊢
        obtain ⟨hvv, hsub_eq⟩ := Sigma.mk.inj_iff.mp heq; subst hvv
        have hsub' : u₁ - v₁ = u₂ - v₁ := eq_of_heq hsub_eq
        have hv1 : v₁ ≤ u₁ := (mem_multiBoxPos_iff.mp (Finset.mem_sigma.mp hp₁).2).1
        have hv2 : v₁ ≤ u₂ := (mem_multiBoxPos_iff.mp (Finset.mem_sigma.mp hp₂).2).1
        exact Sigma.ext (funext fun r ↦ by
          have hr := congrFun hsub' r; have h1 : v₁ r ≤ u₁ r := hv1 r
          have h2 : v₁ r ≤ u₂ r := hv2 r; simp only [Pi.sub_apply] at hr
          change u₁ r = u₂ r; omega) HEq.rfl
      · rintro ⟨v, w⟩ hq
        obtain ⟨⟨⟨hva, hv0⟩, hvb⟩, hwa, hwb⟩ := by
          simpa [Finset.mem_sigma, Finset.mem_filter, mem_multiBoxPos_iff, mem_multiBox_iff]
            using hq
        refine ⟨⟨v + w, v⟩, ?_, Sigma.ext rfl (heq_of_eq (funext fun r ↦
          Nat.add_sub_cancel_left (v r) (w r)))⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiBoxPos_iff]
        refine ⟨⟨⟨fun r ↦ ?_, fun h0 ↦ hv0 (funext fun r ↦ ?_)⟩, fun r ↦ ?_⟩,
          fun _ ↦ Nat.le_add_right _ _, hv0⟩
        · have h1 : w r ≤ a.1 r - v r := hwa r; have h2 : v r ≤ a.1 r := hva r
          change v r + w r ≤ a.1 r; omega
        · have h0r : v r + w r = 0 := congrFun h0 r; change v r = 0; omega
        · have h1 : w r ≤ b.1 r - v r := hwb r; have h2 : v r ≤ b.1 r := hvb r
          change v r + w r ≤ b.1 r; omega
      · rintro ⟨u, v⟩ hp
        have hvu : v ≤ u := (mem_multiBoxPos_iff.mp (Finset.mem_sigma.mp hp).2).1
        have h1 : a.1 - v - (u - v) = a.1 - u := funext fun r ↦ by
          have : v r ≤ u r := hvu r; simp only [Pi.sub_apply]; omega
        have h2 : b.1 - v - (u - v) = b.1 - u := funext fun r ↦ by
          have : v r ≤ u r := hvu r; simp only [Pi.sub_apply]; omega
        rw [h1, h2, mul_assoc]
    have hXv_sum : (∑ v : Fp, (tc v.1 • Xv v) (a, i) (b, j)) =
        (∑ v ∈ multiBoxPos a.1, if v ≤ b.1 then
          (tc v : ℂ) * (if (a, i) = (b, j) then (ℓc (a.1 - v) : ℂ) else 0) else 0) -
        ∑ v ∈ multiBoxPos a.1, if v ≤ b.1 then
          (tc v : ℂ) * ∑ w ∈ multiBox (a.1 - v),
            if w ≤ b.1 - v then (kc w : ℂ) * M (a.1 - v - w) (b.1 - v - w) else 0 else 0 := by
      let f₁ (v : Fin g → ℕ) : ℂ := if v ≤ a.1 ∧ v ≤ b.1 then
        (tc v : ℂ) * (if (a, i) = (b, j) then (ℓc (a.1 - v) : ℂ) else 0) else 0
      let f₂ (v : Fin g → ℕ) : ℂ := if v ≤ a.1 ∧ v ≤ b.1 then
        (tc v : ℂ) * ∑ w ∈ multiBox (a.1 - v),
          if w ≤ b.1 - v then (kc w : ℂ) * M (a.1 - v - w) (b.1 - v - w) else 0 else 0
      have hterm_v (v : Fp) : (tc v.1 • Xv v) (a, i) (b, j) = f₁ v.1 - f₂ v.1 := by
        dsimp only [f₁, f₂]
        simp only [Matrix.smul_apply, Complex.real_smul, Xv, Matrix.of_apply]
        by_cases hv : v.1 ≤ a.1 ∧ v.1 ≤ b.1
        · rw [dite_eq_left hv, ite_eq_left hv, ite_eq_left hv]; dsimp only [Xtilde, X]
          rw [Matrix.of_apply, hXtilde_apply]
          have heq_sub : ((⟨a.1 - v.1, hsub_Fp v.1 v.2 a.1 a.2 hv.1⟩, i) : F × Fin J) =
              (⟨b.1 - v.1, hsub_Fp v.1 v.2 b.1 b.2 hv.2⟩, j) ↔ (a, i) = (b, j) := by
            simp only [Prod.mk.injEq, Subtype.mk.injEq]
            refine and_congr_left fun _ ↦ ⟨fun h ↦ Subtype.ext (funext fun r ↦ ?_),
              fun h ↦ by rw [h]⟩
            have hr := congrFun h r; have h1 : v.1 r ≤ a.1 r := hv.1 r
            have h2 : v.1 r ≤ b.1 r := hv.2 r
            simp only [Pi.sub_apply] at hr; omega
          simp only [heq_sub, M, mul_sub]
        · rw [dite_eq_right hv, ite_eq_right hv, ite_eq_right hv, mul_zero, sub_zero]
      simp_rw [hterm_v, Finset.sum_sub_distrib, Finset.sum_coe_sort Fp f₁,
        Finset.sum_coe_sort Fp f₂]
      dsimp only [f₁, f₂]
      simp only [← Finset.sum_filter]
      congr 1 <;>
        (refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext v
         simp only [Finset.mem_filter]; exact hFp_box a b.1 v)
    have hdiag_split : (if (a, i) = (b, j) then (ℓc a.1 : ℂ) else 0) =
        Gtilde (a, i) (b, j) + ∑ v ∈ multiBoxPos a.1, if v ≤ b.1 then
          (tc v : ℂ) * (if (a, i) = (b, j) then (ℓc (a.1 - v) : ℂ) else 0) else 0 := by
      dsimp only [Gtilde]
      by_cases hab : (a, i) = (b, j)
      · cases hab
        have hℓa := congrArg Complex.ofReal (hℓ_eq a.1 ha0); push_cast at hℓa
        rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, hℓa]
        congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [ite_eq_left (mem_multiBoxPos_iff.mp hv).1, ite_eq_left rfl]
      · rw [Matrix.diagonal_apply_ne _ hab, ite_eq_right hab, zero_add, eq_comm]
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hab]
    change (if (a, i) = (b, j) then (ℓc a.1 : ℂ) else 0) -
        (∑ u ∈ multiBoxPos a.1, if u ≤ b.1 then (kc u : ℂ) * M (a.1 - u) (b.1 - u) else 0) =
      Gtilde (a, i) (b, j) +
        (∑ u ∈ multiBoxPos a.1, if u ≤ b.1 then (hc u : ℂ) * M (a.1 - u) (b.1 - u) else 0) +
        ∑ v : Fp, (tc v.1 • Xv v) (a, i) (b, j)
    rw [hdiag_split, hsum_k, hXv_sum]; ring
  have hG_psd : Gtilde.PosSemidef :=
    Matrix.PosSemidef.diagonal fun ai ↦ by change (0 : ℂ) ≤ _; exact_mod_cast hgc_nn ai.1.1
  have hH_psd : Htilde.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Ch
  have hsum_psd : (∑ v : Fp, tc v.1 • Xv v).PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
      fun v _ ↦ (posSemidef_shiftedBlockMatrix_of_sub_mem hXtilde_psd
        (hsub_Fp v.1 v.2)).smul (htc_nn v.1)
  have hXptilde_psd : Xptilde.PosSemidef := hdecomp ▸ (hG_psd.add hH_psd).add hsum_psd
  have hXp_back : Xp = Matrix.of fun ai bj ↦
      (((Real.sqrt (ℓc ai.1.1))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (ℓc bj.1.1))⁻¹ : ℝ) : ℂ) * Xptilde ai bj := by
    ext ai bj; dsimp only [Xptilde]; simp only [Matrix.of_apply, Complex.ofReal_inv]
    have h1 : ((Real.sqrt (ℓc ai.1.1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓ_pos ai.1.1)).ne'
    have h2 : ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓ_pos bj.1.1)).ne'
    field_simp [h1, h2]
  change Xp.PosSemidef; rw [hXp_back]
  exact posSemidef_conj_diag_real hXptilde_psd fun ai ↦ (Real.sqrt (ℓc ai.1.1))⁻¹

/-- If `(k, ℓ)` are diagonal holomorphic kernels on `Ω` whose coefficient sequences `(kc, ℓc)`
admit a formal Shimorin certificate, then `(k, ℓ)` is a complete Carathéodory pair on `Ω`. -/
theorem isCompleteCaratheodoryPair_of_hasFormalShimorinCertificate {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcert : HasFormalShimorinCertificate kc ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc :=
  (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk hℓ).mpr
    (hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate hk.coeff_pos hℓ.coeff_pos hcert)

end FormalShimorinSufficiency
end Papers.arxiv_2405_16319
