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

import Papers.arxiv_2405_16319.Caratheodory.Equivalence
import Papers.arxiv_2405_16319.Caratheodory.Fourier
import Papers.arxiv_2405_16319.Caratheodory.OneStep

/-!
# Existence of a Master Certificate and Characterization of Complete Carathéodory Pairs

Existence and formal certificate properties of the master certificate `ϑ` associated with a
normalized diagonal holomorphic kernel `k`, establishing that a pair `(k, ℓ)` of normalized
diagonal holomorphic kernels has the complete Carathéodory property if and only if the master
certificate of `k` is a formal Shimorin certificate for `(k, ℓ)`, for McCullough and Tsikalas,
*"The complete Pick property for pairs of kernels and Shimorin's factorization"*
(`arXiv:2405.16319v3`), proved under standard Lean axioms.

## Main declarations
* `masterCertCoeff_nonneg'`, `masterCertCoeff_le`, `le_sum_masterCertCoeff_mul`.
* `sum_multiBox_sub_eq`, `sum_erase_self_multiBox_eq_sum_multiBoxPos`,
  `sum_mul_le_of_hasMatrixCompleteCaratheodory`.
* `auxSeq`, `auxSeq_of_mem`, `auxSeq_zero_of_notMem`, `auxSeq_ne_zero_of_notMem`,
  `auxSeq_nonneg_and_sum_le`, `auxSeq_nonneg`, `sum_auxSeq_mul_le`.
* `sum_auxSeq_mul_eq_sum_cert_mul`, `sum_auxSeq_zeroSet_mul_eq_sum_cert_mul`.
* `sum_masterCertCoeff_mul_le_of_hasMatrixCompleteCaratheodory`,
  `sum_masterCertCoeff_mul_le_of_isCompleteCaratheodoryPair`,
  `isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory`,
  `hasMatrixCompleteCaratheodory_iff_hasFormalShimorinCertificate`,
  `isCompleteCaratheodoryPair_iff_isFormalShimorinCertificate_masterCertCoeff`,
  `isCompleteCaratheodoryPair_iff_hasFormalShimorinCertificate`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Theorem 5.9 (1-k(1-mt)), Eq. (5.9) (def:mtb), Eq. (5.10) (e:why-t-works):
  `masterCertCoeff_nonneg'`, `masterCertCoeff_le`, `le_sum_masterCertCoeff_mul`.
* Lemma 5.12 (p:multi:need-), Eq. (5.11) (e:multi:necu-), Eq. (5.12) (e:multi:necu+):
  `sum_erase_self_multiBox_eq_sum_multiBoxPos`, `sum_mul_le_of_hasMatrixCompleteCaratheodory`.
* Lemma 5.13 (l:someare0): `auxSeq`, `auxSeq_nonneg_and_sum_le`, `auxSeq_nonneg`,
  `sum_auxSeq_mul_le`.
* Eq. (5.14) (interr): `sum_auxSeq_mul_eq_sum_cert_mul`, `sum_auxSeq_zeroSet_mul_eq_sum_cert_mul`.
* Theorem 5.10 (almostCCPtoShim), Eq. (5.13) (dasgoal):
  `sum_masterCertCoeff_mul_le_of_hasMatrixCompleteCaratheodory`,
  `sum_masterCertCoeff_mul_le_of_isCompleteCaratheodoryPair`.
* Theorem 5.11 (main:formal:CCP):
  `isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory`,
  `hasMatrixCompleteCaratheodory_iff_hasFormalShimorinCertificate`,
  `isCompleteCaratheodoryPair_iff_isFormalShimorinCertificate_masterCertCoeff`,
  `isCompleteCaratheodoryPair_iff_hasFormalShimorinCertificate`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

section MasterCertificateBounds
variable {g : ℕ}

/-- Every master certificate coefficient `masterCertCoeff kc b` of a nonnegative multi-sequence `kc`
is nonnegative. -/
theorem masterCertCoeff_nonneg' {kc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (b : Fin g → ℕ) : 0 ≤ masterCertCoeff kc b := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [masterCertCoeff_ne_zero_of_nonneg kc (hk_nn b) hb]; exact le_max_left _ _

/-- Every master certificate coefficient `masterCertCoeff kc b` of a nonnegative multi-sequence `kc`
is bounded above by `kc b`. -/
theorem masterCertCoeff_le {kc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (b : Fin g → ℕ) : masterCertCoeff kc b ≤ kc b := by
  by_cases hb : b = 0
  · subst hb; simpa using hk_nn 0
  · rw [masterCertCoeff_ne_zero_of_nonneg kc (hk_nn b) hb, max_le_iff]
    exact ⟨hk_nn b, sub_le_self _
      (Finset.sum_nonneg fun w _ ↦ mul_nonneg (masterCertCoeff_nonneg' hk_nn w) (hk_nn _))⟩

/-- For any normalized nonnegative multi-sequence `kc` (`kc 0 = 1`) and every nonzero multi-index
`b ≠ 0`, `kc b ≤ ∑_{0 < w ≤ b} masterCertCoeff kc w * kc (b - w)`, so the formal series
`1 - k(1 - ϑ)` has nonnegative coefficients. -/
theorem le_sum_masterCertCoeff_mul {kc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (hk0 : kc 0 = 1) {b : Fin g → ℕ} (hb : b ≠ 0) :
    kc b ≤ ∑ w ∈ multiBoxPos b, masterCertCoeff kc w * kc (b - w) := by
  classical
  have hb_mem : b ∈ multiBoxPos b := mem_multiBoxPos_iff.mpr ⟨le_rfl, hb⟩
  have herase : (multiBoxPos b).erase b = multiBoxProper b := by
    ext w; simp only [Finset.mem_erase, mem_multiBoxPos_iff, mem_multiBoxProper_iff]; tauto
  have hmax : kc b - ∑ w ∈ multiBoxProper b, masterCertCoeff kc w * kc (b - w) ≤
      masterCertCoeff kc b := by
    rw [masterCertCoeff_ne_zero_of_nonneg kc (hk_nn b) hb]; exact le_max_right _ _
  have hbb : b - b = 0 := funext fun _ ↦ Nat.sub_self _
  rw [← Finset.add_sum_erase _ _ hb_mem, herase, hbb, hk0, mul_one]
  linarith

end MasterCertificateBounds

section DiagonalConvolutionStep
variable {g : ℕ}

/-- Reflection symmetry `u ↦ a - u` for convolution sums over `multiBox a`. -/
theorem sum_multiBox_sub_eq (v kc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) :
    ∑ u ∈ multiBox a, v (a - u) * kc u = ∑ u ∈ multiBox a, v u * kc (a - u) := by
  refine Finset.sum_bij (fun u _ ↦ a - u) ?_ ?_ ?_ ?_
  · intro u hu; rw [mem_multiBox_iff] at hu ⊢; exact fun r ↦ Nat.sub_le (a r) (u r)
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_multiBox_iff] at hu₁ hu₂; ext r
    have hr := congrFun heq r; have h1 : u₁ r ≤ a r := hu₁ r; have h2 : u₂ r ≤ a r := hu₂ r
    simp only [Pi.sub_apply] at hr; omega
  · intro u hu; rw [mem_multiBox_iff] at hu
    refine ⟨a - u, mem_multiBox_iff.mpr fun r ↦ Nat.sub_le (a r) (u r), funext fun r ↦ ?_⟩
    have h1 : u r ≤ a r := hu r; simp only [Pi.sub_apply]; omega
  · intro u hu; rw [mem_multiBox_iff] at hu
    have hsub : a - (a - u) = u := funext fun r ↦ by
      have h1 : u r ≤ a r := hu r; simp only [Pi.sub_apply]; omega
    rw [hsub]

/-- Reflection identity `∑_{u < a} v_u * kc (a - u) = ∑_{0 < u ≤ a} v (a - u) * kc u`. -/
theorem sum_erase_self_multiBox_eq_sum_multiBoxPos (v kc : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) :
    ∑ u ∈ (multiBox a).erase a, v u * kc (a - u) = ∑ u ∈ multiBoxPos a, v (a - u) * kc u := by
  classical
  refine Finset.sum_bij (fun u _ ↦ a - u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hua_ne, hua⟩ := Finset.mem_erase.mp hu
    rw [mem_multiBox_iff] at hua; rw [mem_multiBoxPos_iff]
    refine ⟨fun r ↦ Nat.sub_le (a r) (u r), fun h0 ↦ hua_ne (funext fun r ↦ ?_)⟩
    have hr : a r - u r = 0 := congrFun h0 r; have h1 : u r ≤ a r := hua r; omega
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := mem_multiBox_iff.mp (Finset.mem_of_mem_erase hu₁)
    have h2 := mem_multiBox_iff.mp (Finset.mem_of_mem_erase hu₂)
    ext r; have hr := congrFun heq r; have h1r : u₁ r ≤ a r := h1 r; have h2r : u₂ r ≤ a r := h2 r
    simp only [Pi.sub_apply] at hr; omega
  · intro u hu
    obtain ⟨hua, hu0⟩ := mem_multiBoxPos_iff.mp hu
    have hsub : a - (a - u) = u := funext fun r ↦ by
      have h1 : u r ≤ a r := hua r; simp only [Pi.sub_apply]; omega
    refine ⟨a - u, Finset.mem_erase.mpr ⟨fun heq ↦ hu0 ?_,
      mem_multiBox_iff.mpr fun r ↦ Nat.sub_le (a r) (u r)⟩, hsub⟩
    rw [← hsub, heq]; exact funext fun _ ↦ Nat.sub_self _
  · intro u hu
    have hua := mem_multiBox_iff.mp (Finset.mem_of_mem_erase hu)
    have hsub : a - (a - u) = u := funext fun r ↦ by
      have h1 : u r ≤ a r := hua r; simp only [Pi.sub_apply]; omega
    rw [hsub]

/-- If `(kc, ℓc)` satisfies `HasMatrixCompleteCaratheodory`, both `F` and `insert d F` are
co-invariant finite multi-index sets, and `{v_a : a ∈ F}` are nonnegative real numbers satisfying
`∑_{u ≤ a} v (a - u) * kc u ≤ ℓc a` for every `a ∈ F`, then
`∑_{u < a} v u * kc (a - u) ≤ ℓc a` for every `a ∈ insert d F`. -/
theorem sum_mul_le_of_hasMatrixCompleteCaratheodory {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) {F : Finset (Fin g → ℕ)}
    (hF : IsCoinvariant (F : Set (Fin g → ℕ))) {d : Fin g → ℕ}
    (hFd : IsCoinvariant ((insert d F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)))
    {v : (Fin g → ℕ) → ℝ} (hv_nn : ∀ a ∈ F, 0 ≤ v a)
    (hv_le : ∀ a ∈ F, ∑ u ∈ multiBox a, v (a - u) * kc u ≤ ℓc a) :
    ∀ a ∈ insert d F, ∑ u ∈ (multiBox a).erase a, v u * kc (a - u) ≤ ℓc a := by
  classical
  intro a ha_ins
  by_cases ha0 : a = 0
  · subst ha0
    have hemp : (multiBox (0 : Fin g → ℕ)).erase 0 = ∅ := by
      ext u; simp only [Finset.mem_erase, mem_multiBox_iff, Finset.notMem_empty, iff_false, not_and]
      exact fun hne hle ↦ hne (le_antisymm hle fun _ ↦ Nat.zero_le _)
    rw [hemp, Finset.sum_empty]; exact (hℓ_pos 0).le
  · rw [sum_erase_self_multiBox_eq_sum_multiBoxPos]
    have haFp : a ∈ (insert d F).erase 0 := Finset.mem_erase.mpr ⟨ha0, ha_ins⟩
    have h0F : (0 : Fin g → ℕ) ∈ F := zero_mem_of_isCoinvariant hF
    let J : ℕ := F.card
    have hJ : 1 ≤ J := Finset.card_pos.mpr ⟨0, h0F⟩
    let eF : F ≃ Fin J := F.equivFin
    let i₀ : Fin J := eF ⟨0, h0F⟩
    let c (u : Fin g → ℕ) : Matrix (Fin J) (Fin J) ℂ :=
      if hu : u ∈ F then
        Matrix.of fun i j ↦ if i = eF ⟨u, hu⟩ ∧ j = i₀ then ((Real.sqrt (v u) : ℝ) : ℂ) else 0
      else 0
    have hcc (p q : Fin g → ℕ) (i j : Fin J) :
        ((c p)ᴴ * c q) i j = if p = q ∧ p ∈ F ∧ i = i₀ ∧ j = i₀ then (v p : ℂ) else 0 := by
      rw [Matrix.mul_apply]
      by_cases hp : p ∈ F
      · by_cases hq : q ∈ F
        · simp only [c, hp, hq, ↓reduceDIte, Matrix.conjTranspose_apply, Matrix.of_apply]
          by_cases hpq : p = q ∧ i = i₀ ∧ j = i₀
          · rcases hpq with ⟨rfl, rfl, rfl⟩
            rw [ite_eq_left ⟨rfl, trivial, rfl, rfl⟩, Finset.sum_eq_single (eF ⟨p, hp⟩)]
            · simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hv_nn p hp)]
            · intro k _ hk; simp [hk]
            · simp
          · rw [ite_eq_right (fun h ↦ hpq ⟨h.1, h.2.2⟩)]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases h1 : k = eF ⟨p, hp⟩ ∧ i = i₀
            · have h2 : ¬ (k = eF ⟨q, hq⟩ ∧ j = i₀) := by
                rintro ⟨hkq, rfl⟩
                have heq : (⟨p, hp⟩ : F) = ⟨q, hq⟩ := eF.injective (h1.1.symm.trans hkq)
                exact hpq ⟨congrArg Subtype.val heq, h1.2, rfl⟩
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, star_zero, zero_mul]
        · simp only [c, hq, ↓reduceDIte, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
          rw [ite_eq_right]; rintro ⟨rfl, hp', _⟩; exact hq hp'
      · simp only [c, hp, ↓reduceDIte, Matrix.conjTranspose_zero, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, false_and, and_false, ↓reduceIte]
    have hdefect_diag (S : Finset (Fin g → ℕ)) :
        1 - (caratheodoryBlockMatrix kc ℓc (F := S) c)ᴴ *
          caratheodoryBlockMatrix kc ℓc (F := S) c =
        Matrix.diagonal fun ai : S × Fin J ↦
          if ai.2 = i₀ then
            ((1 - (ℓc ai.1.1)⁻¹ * ∑ u ∈ S,
              if u ≤ ai.1.1 ∧ ai.1.1 - u ∈ F then v (ai.1.1 - u) * kc u else 0 : ℝ) : ℂ)
          else 1 := by
      ext ⟨a_s, i⟩ ⟨b_s, j⟩
      rw [Matrix.sub_apply, conjTranspose_mul_caratheodoryBlockMatrix_apply hk_nn,
        Matrix.diagonal_apply]
      dsimp only
      by_cases heq : (a_s, i) = (b_s, j)
      · cases heq
        rw [Matrix.one_apply_eq, ite_eq_left rfl, Real.mul_self_sqrt (hℓ_pos a_s.1).le]
        by_cases hi : i = i₀
        · subst hi; rw [ite_eq_left rfl]; push_cast; congr 1; congr 1
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hcc]; by_cases hu : u ≤ a_s.1 ∧ a_s.1 - u ∈ F
          · simp [hu.1, hu.2, mul_comm]
          · by_cases h1 : u ≤ a_s.1
            · simp [h1, show a_s.1 - u ∉ F from fun h2 ↦ hu ⟨h1, h2⟩]
            · simp [h1]
        · rw [ite_eq_right hi]
          have h0sum : (∑ u ∈ S, if u ≤ a_s.1 ∧ u ≤ a_s.1 then
              (kc u : ℂ) * ((c (a_s.1 - u))ᴴ * c (a_s.1 - u)) i i else 0) = 0 :=
            Finset.sum_eq_zero fun u _ ↦ by rw [hcc]; simp [hi]
          rw [h0sum, mul_zero, sub_zero]
      · rw [Matrix.one_apply_ne heq, ite_eq_right heq]
        have h0sum : (∑ u ∈ S, if u ≤ a_s.1 ∧ u ≤ b_s.1 then
            (kc u : ℂ) * ((c (a_s.1 - u))ᴴ * c (b_s.1 - u)) i j else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            by_cases hu : u ≤ a_s.1 ∧ u ≤ b_s.1
            · rw [ite_eq_left hu, hcc, ite_eq_right, mul_zero]
              rintro ⟨hsub_eq, _, rfl, rfl⟩
              refine heq (Prod.ext (Subtype.ext (funext fun r ↦ ?_)) rfl)
              have hr := congrFun hsub_eq r; have h1 : u r ≤ a_s.1 r := hu.1 r
              have h2 : u r ≤ b_s.1 r := hu.2 r; simp only [Pi.sub_apply] at hr
              change a_s.1 r = b_s.1 r; omega
            · rw [ite_eq_right hu]
        rw [h0sum, mul_zero, sub_zero]
    have hF_down := (isCoinvariant_iff.mp hF).2
    have hCF :
        ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      rw [matrix_opNorm_le_one_iff_posSemidef, hdefect_diag F, Matrix.posSemidef_diagonal_iff]
      rintro ⟨a_s, i⟩; split_ifs with hi
      · have hsum_F : (∑ u ∈ F,
            if u ≤ a_s.1 ∧ a_s.1 - u ∈ F then v (a_s.1 - u) * kc u else 0) =
            ∑ u ∈ multiBox a_s.1, v (a_s.1 - u) * kc u := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext u; simp only [Finset.mem_filter, mem_multiBox_iff]
          exact ⟨fun h ↦ h.2.1,
            fun h ↦ ⟨hF_down a_s.1 a_s.2 u h, h, hF.sub_mem a_s.2 u⟩⟩
        rw [hsum_F]
        have hle1 : (ℓc a_s.1)⁻¹ * ∑ u ∈ multiBox a_s.1, v (a_s.1 - u) * kc u ≤ 1 := by
          rw [inv_mul_le_iff₀ (hℓ_pos a_s.1), mul_one]; exact hv_le a_s.1 a_s.2
        exact_mod_cast sub_nonneg.mpr hle1
      · exact zero_le_one
    have hCFp := oneStep_contractive_of_hasMatrixCompleteCaratheodory hCC hJ hF hFd hCF
    rw [matrix_opNorm_le_one_iff_posSemidef, hdefect_diag ((insert d F).erase 0),
      Matrix.posSemidef_diagonal_iff] at hCFp
    have hdiag := hCFp (⟨a, haFp⟩, i₀)
    dsimp only at hdiag; rw [ite_eq_left rfl] at hdiag
    have hreal : (0 : ℝ) ≤ 1 - (ℓc a)⁻¹ * ∑ u ∈ (insert d F).erase 0,
        if u ≤ a ∧ a - u ∈ F then v (a - u) * kc u else 0 := by exact_mod_cast hdiag
    have hFd_down := (isCoinvariant_iff.mp hFd).2
    have hsum_Fp : (∑ u ∈ (insert d F).erase 0,
        if u ≤ a ∧ a - u ∈ F then v (a - u) * kc u else 0) =
        ∑ u ∈ multiBoxPos a, v (a - u) * kc u := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, mem_multiBoxPos_iff]
      exact ⟨fun ⟨⟨hu0, _⟩, hua, _⟩ ↦ ⟨hua, hu0⟩, fun ⟨hua, hu0⟩ ↦
        have huFp : u ∈ (insert d F).erase 0 :=
          Finset.mem_erase.mpr ⟨hu0, hFd_down a ha_ins u hua⟩
        ⟨⟨hu0, hFd_down a ha_ins u hua⟩, hua,
          sub_mem_of_isCoinvariant_insert hF hFd huFp haFp hua⟩⟩
    rw [hsum_Fp, sub_nonneg, inv_mul_le_iff₀ (hℓ_pos a), mul_one] at hreal
    exact hreal

end DiagonalConvolutionStep

section AuxiliaryRecursiveSequence
variable {g : ℕ}

/-- Auxiliary recursive sequence `v_a` associated with `(kc, ℓc)` and a zero-set `S`, defined by
`v_0 = 0` if `0 ∈ S` and `1` otherwise, and for `a ≠ 0` by `0` if `a ∈ S` and
`ℓc a - ∑_{u < a} v_u * kc (a - u)` otherwise. -/
def auxSeq (kc ℓc : (Fin g → ℕ) → ℝ) (S : Set (Fin g → ℕ)) (a : Fin g → ℕ) : ℝ :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  if a = 0 then
    if (0 : Fin g → ℕ) ∈ S then 0 else 1
  else if a ∈ S then 0
  else ℓc a - ∑ u ∈ (multiBox a).attach,
    if hu : u.1 ≠ a then
      have : multiLen u.1 < multiLen a :=
        multiLen_lt_of_lt (lt_of_le_of_ne (mem_multiBox_iff.mp u.2) hu)
      auxSeq kc ℓc S u.1 * kc (a - u.1)
    else 0
termination_by multiLen a

/-- For every `a ∈ S`, `auxSeq kc ℓc S a = 0`. -/
theorem auxSeq_of_mem (kc ℓc : (Fin g → ℕ) → ℝ) {S : Set (Fin g → ℕ)} {a : Fin g → ℕ}
    (ha : a ∈ S) : auxSeq kc ℓc S a = 0 := by
  classical
  rw [auxSeq]; by_cases ha0 : a = 0
  · subst ha0; simp [ha]
  · simp [ha0, ha]

/-- When `0 ∉ S`, `auxSeq kc ℓc S 0 = 1`. -/
theorem auxSeq_zero_of_notMem (kc ℓc : (Fin g → ℕ) → ℝ) {S : Set (Fin g → ℕ)}
    (h0 : (0 : Fin g → ℕ) ∉ S) : auxSeq kc ℓc S 0 = 1 := by
  classical
  rw [auxSeq]; simp [h0]

/-- Recursive formula for `auxSeq kc ℓc S a` when `a ≠ 0` and `a ∉ S`. -/
theorem auxSeq_ne_zero_of_notMem (kc ℓc : (Fin g → ℕ) → ℝ) {S : Set (Fin g → ℕ)}
    {a : Fin g → ℕ} (ha0 : a ≠ 0) (ha : a ∉ S) :
    auxSeq kc ℓc S a = ℓc a - ∑ u ∈ (multiBox a).erase a, auxSeq kc ℓc S u * kc (a - u) := by
  classical
  rw [auxSeq]; simp only [ha0, ha, ↓reduceIte]; congr 1
  have hdite : (∑ u ∈ (multiBox a).attach,
      if hu : u.1 ≠ a then auxSeq kc ℓc S u.1 * kc (a - u.1) else 0) =
      ∑ u ∈ (multiBox a).attach, if u.1 ≠ a then auxSeq kc ℓc S u.1 * kc (a - u.1) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hdite, Finset.sum_attach (s := multiBox a)
    (f := fun u ↦ if u ≠ a then auxSeq kc ℓc S u * kc (a - u) else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u; simp [Finset.mem_erase, and_comm]

/-- For normalized sequences `(kc, ℓc)` (`kc 0 = 1`, `ℓc 0 = 1`) with `0 ≤ kc` and `0 < ℓc`
satisfying `HasMatrixCompleteCaratheodory kc ℓc`, the recursive sequence `auxSeq kc ℓc S` satisfies
`0 ≤ auxSeq kc ℓc S a` and `∑_{u ≤ a} auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a` for every multi-index
`a` and every subset `S`. -/
theorem auxSeq_nonneg_and_sum_le {kc ℓc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_pos : ∀ a, 0 < ℓc a) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) (S : Set (Fin g → ℕ)) :
    ∀ a : Fin g → ℕ,
      0 ≤ auxSeq kc ℓc S a ∧ ∑ u ∈ multiBox a, auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a := by
  classical
  have hmain : ∀ n : ℕ, ∀ a : Fin g → ℕ, multiLen a = n →
      0 ≤ auxSeq kc ℓc S a ∧ ∑ u ∈ multiBox a, auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a hna
      by_cases ha0 : a = 0
      · subst ha0
        have hbox0 : multiBox (0 : Fin g → ℕ) = {0} := by
          ext u; simp only [mem_multiBox_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ le_antisymm h fun _ ↦ Nat.zero_le _, fun h ↦ h ▸ le_rfl⟩
        rw [hbox0, Finset.sum_singleton, show (0 : Fin g → ℕ) - 0 = 0 from rfl, hk0, mul_one, hℓ0]
        by_cases h0S : (0 : Fin g → ℕ) ∈ S
        · rw [auxSeq_of_mem kc ℓc h0S]; exact ⟨le_rfl, zero_le_one⟩
        · rw [auxSeq_zero_of_notMem kc ℓc h0S]; exact ⟨zero_le_one, le_rfl⟩
      · let F : Finset (Fin g → ℕ) := (multiBox a).erase a
        have ha_mem : a ∈ multiBox a := mem_multiBox_iff.mpr le_rfl
        have hins : insert a F = multiBox a := Finset.insert_erase ha_mem
        have hF : IsCoinvariant (F : Set (Fin g → ℕ)) := by
          rw [isCoinvariant_iff]
          refine ⟨⟨0, Finset.mem_erase.mpr ⟨Ne.symm ha0,
            mem_multiBox_iff.mpr fun _ ↦ Nat.zero_le _⟩⟩, fun b hb u hub ↦ ?_⟩
          obtain ⟨hba, hb_le⟩ := Finset.mem_erase.mp hb
          rw [mem_multiBox_iff] at hb_le
          refine Finset.mem_erase.mpr ⟨fun hua ↦ hba ?_, mem_multiBox_iff.mpr (hub.trans hb_le)⟩
          exact le_antisymm hb_le (hua ▸ hub)
        have hFd : IsCoinvariant ((insert a F : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)) := by
          rw [hins, isCoinvariant_iff]
          exact ⟨⟨0, mem_multiBox_iff.mpr fun _ ↦ Nat.zero_le _⟩,
            fun b hb u hub ↦ mem_multiBox_iff.mpr (hub.trans (mem_multiBox_iff.mp hb))⟩
        have hF_ih : ∀ b ∈ F, 0 ≤ auxSeq kc ℓc S b ∧
            ∑ u ∈ multiBox b, auxSeq kc ℓc S u * kc (b - u) ≤ ℓc b := fun b hb ↦ by
          obtain ⟨hba, hb_le⟩ := Finset.mem_erase.mp hb
          exact ih (multiLen b)
            (hna ▸ multiLen_lt_of_lt (lt_of_le_of_ne (mem_multiBox_iff.mp hb_le) hba)) b rfl
        have hbound := sum_mul_le_of_hasMatrixCompleteCaratheodory hk_nn hℓ_pos hCC hF hFd
          (fun b hb ↦ (hF_ih b hb).1)
          (fun b hb ↦ (sum_multiBox_sub_eq (auxSeq kc ℓc S) kc b).trans_le (hF_ih b hb).2)
          a (Finset.mem_insert_self a F)
        have haa : a - a = 0 := funext fun _ ↦ Nat.sub_self _
        rw [← Finset.add_sum_erase _ _ ha_mem, haa, hk0, mul_one]
        by_cases haS : a ∈ S
        · rw [auxSeq_of_mem kc ℓc haS, zero_add]; exact ⟨le_rfl, hbound⟩
        · rw [auxSeq_ne_zero_of_notMem kc ℓc ha0 haS]; exact ⟨sub_nonneg.mpr hbound, by linarith⟩
  exact fun a ↦ hmain (multiLen a) a rfl

/-- Nonnegativity component of `auxSeq_nonneg_and_sum_le`. -/
theorem auxSeq_nonneg {kc ℓc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_pos : ∀ a, 0 < ℓc a) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) (S : Set (Fin g → ℕ)) (a : Fin g → ℕ) :
    0 ≤ auxSeq kc ℓc S a :=
  (auxSeq_nonneg_and_sum_le hk_nn hℓ_pos hk0 hℓ0 hCC S a).1

/-- Convolution upper-bound component of `auxSeq_nonneg_and_sum_le`. -/
theorem sum_auxSeq_mul_le {kc ℓc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a)
    (hℓ_pos : ∀ a, 0 < ℓc a) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) (S : Set (Fin g → ℕ)) (a : Fin g → ℕ) :
    ∑ u ∈ multiBox a, auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a :=
  (auxSeq_nonneg_and_sum_le hk_nn hℓ_pos hk0 hℓ0 hCC S a).2

end AuxiliaryRecursiveSequence

section ConvolutionIdentity
variable {g : ℕ}

/-- General convolution reciprocity `∑_{b < d} v_b * kc (d - b) = ∑_{0 < w ≤ d} tc_w * ℓc (d - w)`
for any sequences `kc, ℓc, tc, v : (Fin g → ℕ) → ℝ` and any `d ≠ 0` with `ℓc 0 = 1` satisfying the
three complementarity relations on `{b < d}`. -/
theorem sum_auxSeq_mul_eq_sum_cert_mul {kc ℓc tc v : (Fin g → ℕ) → ℝ} {d : Fin g → ℕ}
    (hℓ0 : ℓc 0 = 1) (hd : d ≠ 0) (hv0 : v 0 * tc d = tc d)
    (hv_rec : ∀ b, b ≤ d → b ≠ 0 → b ≠ d →
      v b * tc (d - b) = tc (d - b) * (ℓc b - ∑ u ∈ (multiBox b).erase b, v u * kc (b - u)))
    (htc_rec : ∀ b, b ≤ d → b ≠ d →
      v b * tc (d - b) = v b * (kc (d - b) - ∑ w ∈ multiBoxProper (d - b), tc w * kc (d - b - w))) :
    ∑ b ∈ (multiBox d).erase d, v b * kc (d - b) = ∑ w ∈ multiBoxPos d, tc w * ℓc (d - w) := by
  classical
  let Dset : Finset ((Fin g → ℕ) × (Fin g → ℕ)) :=
    (multiBox d ×ˢ multiBox d).filter fun p ↦ p.1 + p.2 ≤ d ∧ p.1 + p.2 ≠ d ∧ p.2 ≠ 0
  let D : ℝ := ∑ p ∈ Dset, v p.1 * tc p.2 * kc (d - p.1 - p.2)
  have hway2 : (∑ b ∈ (multiBox d).erase d, v b * tc (d - b)) =
      (∑ b ∈ (multiBox d).erase d, v b * kc (d - b)) - D := by
    have hcongr : ∀ b ∈ (multiBox d).erase d,
        v b * tc (d - b) = v b * kc (d - b) -
          ∑ w ∈ multiBoxProper (d - b), v b * tc w * kc (d - b - w) := fun b hb ↦ by
      obtain ⟨hbd_ne, hbd⟩ := Finset.mem_erase.mp hb
      rw [htc_rec b (mem_multiBox_iff.mp hbd) hbd_ne, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨u, w⟩ hp
      obtain ⟨⟨hud_ne, hud⟩, hwd, hw0, hwd_ne⟩ := by
        simpa [Finset.mem_sigma, Finset.mem_erase, mem_multiBox_iff, mem_multiBoxProper_iff]
          using hp
      simp only [Dset, Finset.mem_filter, Finset.mem_product, mem_multiBox_iff]
      refine ⟨⟨hud, fun r ↦ (hwd r).trans (Nat.sub_le (d r) (u r))⟩, fun r ↦ ?_,
        fun heq ↦ hwd_ne (funext fun r ↦ ?_), hw0⟩
      · have h1 : w r ≤ d r - u r := hwd r; have h2 : u r ≤ d r := hud r
        change u r + w r ≤ d r; omega
      · have hr : u r + w r = d r := congrFun heq r; simp only [Pi.sub_apply]
        change w r = d r - u r; omega
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · rintro ⟨u, w⟩ hp
      obtain ⟨⟨hud, hwd⟩, huw_le, huw_ne, hw0⟩ := by
        simpa [Dset, Finset.mem_filter, Finset.mem_product, mem_multiBox_iff] using hp
      refine ⟨⟨u, w⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_erase, mem_multiBox_iff, mem_multiBoxProper_iff]
      refine ⟨⟨fun hud_eq ↦ hw0 (funext fun r ↦ ?_), hud⟩,
        fun r ↦ ?_, hw0, fun hw_eq ↦ huw_ne (funext fun r ↦ ?_)⟩
      · have h1 : (u + w) r ≤ d r := huw_le r; rw [hud_eq] at h1
        simp only [Pi.add_apply] at h1; change w r = 0; omega
      · have h1 : u r + w r ≤ d r := huw_le r; simp only [Pi.sub_apply]; omega
      · have hr : w r = d r - u r := congrFun hw_eq r; have h1 : u r ≤ d r := hud r
        change u r + w r = d r; omega
  have hway1 : (∑ b ∈ (multiBox d).erase d, v b * tc (d - b)) =
      (∑ w ∈ multiBoxPos d, tc w * ℓc (d - w)) - D := by
    have h0_mem : (0 : Fin g → ℕ) ∈ (multiBox d).erase d :=
      Finset.mem_erase.mpr ⟨Ne.symm hd, mem_multiBox_iff.mpr fun _ ↦ Nat.zero_le _⟩
    have herase0 : ((multiBox d).erase d).erase 0 = multiBoxProper d := by
      ext b; simp only [Finset.mem_erase, mem_multiBox_iff, mem_multiBoxProper_iff]; tauto
    rw [← Finset.add_sum_erase _ _ h0_mem, herase0,
      show d - (0 : Fin g → ℕ) = d from funext fun _ ↦ Nat.sub_zero _, hv0]
    have hcongr : ∀ b ∈ multiBoxProper d,
        v b * tc (d - b) = tc (d - b) * ℓc b -
          ∑ u ∈ (multiBox b).erase b, v u * tc (d - b) * kc (b - u) := fun b hb ↦ by
      obtain ⟨hbd, hb0, hbd_ne⟩ := mem_multiBoxProper_iff.mp hb
      rw [hv_rec b hbd hb0 hbd_ne, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib]
    have hfirst : tc d + (∑ b ∈ multiBoxProper d, tc (d - b) * ℓc b) =
        ∑ w ∈ multiBoxPos d, tc w * ℓc (d - w) := by
      have hd_pos : d ∈ multiBoxPos d := mem_multiBoxPos_iff.mpr ⟨le_rfl, hd⟩
      have herase_d : (multiBoxPos d).erase d = multiBoxProper d := by
        ext w; simp only [Finset.mem_erase, mem_multiBoxPos_iff, mem_multiBoxProper_iff]; tauto
      rw [← Finset.add_sum_erase _ _ hd_pos, herase_d,
        show d - d = 0 from funext fun _ ↦ Nat.sub_self _, hℓ0, mul_one]
      congr 1
      refine Finset.sum_bij (fun b _ ↦ d - b) ?_ ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbd, hb0, hbd_ne⟩ := mem_multiBoxProper_iff.mp hb
        rw [mem_multiBoxProper_iff]
        refine ⟨fun r ↦ Nat.sub_le (d r) (b r), fun h0 ↦ hbd_ne (funext fun r ↦ ?_),
          fun hdd ↦ hb0 (funext fun r ↦ ?_)⟩
        · have hr : d r - b r = 0 := congrFun h0 r; have h1 : b r ≤ d r := hbd r; omega
        · have hr : d r - b r = d r := congrFun hdd r; have h1 : b r ≤ d r := hbd r
          change b r = 0; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := (mem_multiBoxProper_iff.mp hb₁).1
        have h2 := (mem_multiBoxProper_iff.mp hb₂).1
        ext r; have hr := congrFun heq r; have h1r : b₁ r ≤ d r := h1 r
        have h2r : b₂ r ≤ d r := h2 r; simp only [Pi.sub_apply] at hr; omega
      · intro w hw
        obtain ⟨hwd, hw0, hwd_ne⟩ := mem_multiBoxProper_iff.mp hw
        have hsub : d - (d - w) = w := funext fun r ↦ by
          have h1 : w r ≤ d r := hwd r; simp only [Pi.sub_apply]; omega
        refine ⟨d - w, mem_multiBoxProper_iff.mpr ⟨fun r ↦ Nat.sub_le (d r) (w r),
          fun h0 ↦ hwd_ne (funext fun r ↦ ?_), fun hdd ↦ hw0 (funext fun r ↦ ?_)⟩, hsub⟩
        · have hr : d r - w r = 0 := congrFun h0 r; have h1 : w r ≤ d r := hwd r; omega
        · have hr : d r - w r = d r := congrFun hdd r; have h1 : w r ≤ d r := hwd r
          change w r = 0; omega
      · intro b hb
        have hbd := (mem_multiBoxProper_iff.mp hb).1
        have hsub : d - (d - b) = b := funext fun r ↦ by
          have h1 : b r ≤ d r := hbd r; simp only [Pi.sub_apply]; omega
        rw [hsub]
    have hsecond : (∑ b ∈ multiBoxProper d, ∑ u ∈ (multiBox b).erase b,
        v u * tc (d - b) * kc (b - u)) = D := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (p.2, d - p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨b, u⟩ hp
        obtain ⟨⟨hbd, hb0, hbd_ne⟩, hub_ne, hub⟩ := by
          simpa [Finset.mem_sigma, Finset.mem_erase, mem_multiBox_iff, mem_multiBoxProper_iff]
            using hp
        simp only [Dset, Finset.mem_filter, Finset.mem_product, mem_multiBox_iff]
        refine ⟨⟨hub.trans hbd, fun r ↦ Nat.sub_le (d r) (b r)⟩, fun r ↦ ?_,
          fun heq ↦ hub_ne (funext fun r ↦ ?_), fun h0 ↦ hbd_ne (funext fun r ↦ ?_)⟩
        · have h1 : u r ≤ b r := hub r; have h2 : b r ≤ d r := hbd r
          change u r + (d r - b r) ≤ d r; omega
        · have hr : u r + (d r - b r) = d r := congrFun heq r; have h1 : b r ≤ d r := hbd r; omega
        · have hr : d r - b r = 0 := congrFun h0 r; have h1 : b r ≤ d r := hbd r; omega
      · rintro ⟨b₁, u₁⟩ hp₁ ⟨b₂, u₂⟩ hp₂ heq
        dsimp only at heq ⊢
        have hu_eq : u₁ = u₂ := congrArg Prod.fst heq; subst hu_eq
        have hsub_eq : d - b₁ = d - b₂ := congrArg Prod.snd heq
        have hb1 := (mem_multiBoxProper_iff.mp (Finset.mem_sigma.mp hp₁).1).1
        have hb2 := (mem_multiBoxProper_iff.mp (Finset.mem_sigma.mp hp₂).1).1
        exact Sigma.ext (funext fun r ↦ by
          have hr := congrFun hsub_eq r; have h1 : b₁ r ≤ d r := hb1 r
          have h2 : b₂ r ≤ d r := hb2 r; simp only [Pi.sub_apply] at hr
          change b₁ r = b₂ r; omega) HEq.rfl
      · rintro ⟨u, w⟩ hp
        obtain ⟨⟨hud, hwd⟩, huw_le, huw_ne, hw0⟩ := by
          simpa [Dset, Finset.mem_filter, Finset.mem_product, mem_multiBox_iff] using hp
        have hsub : d - (d - w) = w := funext fun r ↦ by
          have h1 : w r ≤ d r := hwd r; simp only [Pi.sub_apply]; omega
        refine ⟨⟨d - w, u⟩, ?_, Prod.ext rfl hsub⟩
        simp only [Finset.mem_sigma, Finset.mem_erase, mem_multiBox_iff, mem_multiBoxProper_iff]
        refine ⟨⟨fun r ↦ Nat.sub_le (d r) (w r), fun h0 ↦ huw_ne (funext fun r ↦ ?_),
          fun hdd ↦ hw0 (funext fun r ↦ ?_)⟩, fun hub ↦ huw_ne (funext fun r ↦ ?_), fun r ↦ ?_⟩
        · have hr : d r - w r = 0 := congrFun h0 r; have h1 : w r ≤ d r := hwd r
          have h2 : u r + w r ≤ d r := huw_le r; change u r + w r = d r; omega
        · have hr : d r - w r = d r := congrFun hdd r; have h1 : w r ≤ d r := hwd r
          change w r = 0; omega
        · subst hub; have h1 : w r ≤ d r := hwd r; change d r - w r + w r = d r; omega
        · have h1 : u r + w r ≤ d r := huw_le r; simp only [Pi.sub_apply]; omega
      · rintro ⟨b, u⟩ hp
        have hbd := (mem_multiBoxProper_iff.mp (Finset.mem_sigma.mp hp).1).1
        have hsub : b - u = d - u - (d - b) := funext fun r ↦ by
          have h1 : b r ≤ d r := hbd r; simp only [Pi.sub_apply]; omega
        rw [hsub]
    rw [hsecond]; linarith [hfirst]
  linarith [hway1, hway2]

/-- Specialization of `sum_auxSeq_mul_eq_sum_cert_mul` to `v = auxSeq kc ℓc S` whenever `S` agrees
on `{b < d}` with `{b | tc (d - b) = 0}` and every nonzero `w ≤ d` satisfies either `tc w = 0` or
`tc w = kc w - ∑_{0 < r < w} tc r * kc (w - r)`. -/
theorem sum_auxSeq_zeroSet_mul_eq_sum_cert_mul {kc ℓc tc : (Fin g → ℕ) → ℝ}
    {S : Set (Fin g → ℕ)} {d : Fin g → ℕ} (hℓ0 : ℓc 0 = 1) (hd : d ≠ 0)
    (hS : ∀ b, b ≤ d → b ≠ d → (b ∈ S ↔ tc (d - b) = 0))
    (htc : ∀ w, w ≤ d → w ≠ 0 →
      tc w = 0 ∨ tc w = kc w - ∑ r ∈ multiBoxProper w, tc r * kc (w - r)) :
    ∑ b ∈ (multiBox d).erase d, auxSeq kc ℓc S b * kc (d - b) =
      ∑ w ∈ multiBoxPos d, tc w * ℓc (d - w) := by
  refine sum_auxSeq_mul_eq_sum_cert_mul hℓ0 hd ?_ ?_ ?_
  · by_cases ht : tc d = 0
    · simp [ht]
    · have h0_not : (0 : Fin g → ℕ) ∉ S := by
        rw [hS 0 (fun _ ↦ Nat.zero_le _) (Ne.symm hd),
          show d - (0 : Fin g → ℕ) = d from funext fun _ ↦ Nat.sub_zero _]
        exact ht
      rw [auxSeq_zero_of_notMem kc ℓc h0_not, one_mul]
  · intro b hbd hb0 hbd_ne
    by_cases ht : tc (d - b) = 0
    · simp [ht]
    · have hb_not : b ∉ S := mt (hS b hbd hbd_ne).mp ht
      rw [auxSeq_ne_zero_of_notMem kc ℓc hb0 hb_not, mul_comm]
  · intro b hbd hbd_ne
    have hdb_ne : d - b ≠ 0 := fun h0 ↦ hbd_ne (funext fun r ↦ by
      have hr : d r - b r = 0 := congrFun h0 r; have h1 : b r ≤ d r := hbd r; omega)
    rcases htc (d - b) (fun r ↦ Nat.sub_le (d r) (b r)) hdb_ne with ht0 | hteq
    · rw [auxSeq_of_mem kc ℓc ((hS b hbd hbd_ne).mpr ht0), zero_mul, zero_mul]
    · rw [hteq]

end ConvolutionIdentity

section MasterCertificateCharacterization
variable {g : ℕ}

/-- If `(kc, ℓc)` are normalized (`kc 0 = 1`, `ℓc 0 = 1`) with `0 ≤ kc` and `0 < ℓc` satisfying
`HasMatrixCompleteCaratheodory kc ℓc`, then the formal series `ℓ(1 - ϑ)` has nonnegative
coefficients: `∑_{0 < u ≤ a} masterCertCoeff kc u * ℓc (a - u) ≤ ℓc a` for every `a ≠ 0`. -/
theorem sum_masterCertCoeff_mul_le_of_hasMatrixCompleteCaratheodory {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) {a : Fin g → ℕ} (ha : a ≠ 0) :
    ∑ u ∈ multiBoxPos a, masterCertCoeff kc u * ℓc (a - u) ≤ ℓc a := by
  classical
  let S : Set (Fin g → ℕ) := {b | masterCertCoeff kc (a - b) = 0}
  have hconv := sum_auxSeq_zeroSet_mul_eq_sum_cert_mul (kc := kc) (ℓc := ℓc)
    (tc := masterCertCoeff kc) (S := S) hℓ0 ha (fun _ _ _ ↦ Iff.rfl) fun w _ hw0 ↦ by
      rw [masterCertCoeff_ne_zero_of_nonneg kc (hk_nn w) hw0]; exact max_choice 0 _
  rw [← hconv]
  obtain ⟨hv_nn, hsum_le⟩ := auxSeq_nonneg_and_sum_le hk_nn hℓ_pos hk0 hℓ0 hCC S a
  have ha_mem : a ∈ multiBox a := mem_multiBox_iff.mpr le_rfl
  rw [← Finset.add_sum_erase _ _ ha_mem] at hsum_le
  linarith [mul_nonneg hv_nn (hk_nn (a - a))]

/-- If `(k, ℓ)` is a complete Carathéodory pair of normalized diagonal holomorphic kernels on `Ω`,
then `∑_{0 < u ≤ a} masterCertCoeff kc u * ℓc (a - u) ≤ ℓc a` for every nonzero multi-index
`a ≠ 0`. -/
theorem sum_masterCertCoeff_mul_le_of_isCompleteCaratheodoryPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hCC : IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc) {a : Fin g → ℕ} (ha : a ≠ 0) :
    ∑ u ∈ multiBoxPos a, masterCertCoeff kc u * ℓc (a - u) ≤ ℓc a :=
  sum_masterCertCoeff_mul_le_of_hasMatrixCompleteCaratheodory
    (fun b ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos b).le) hℓ.isDiagHolomorphicKernelOn.coeff_pos
    hk.coeff_zero hℓ.coeff_zero
    ((isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk.isDiagHolomorphicKernelOn
      hℓ.isDiagHolomorphicKernelOn).mp hCC) ha

/-- For normalized strictly positive multi-sequences `(kc, ℓc)`, the master certificate
`masterCertCoeff kc` is a formal Shimorin certificate for `(kc, ℓc)` if and only if `(kc, ℓc)`
satisfies the matrix complete Carathéodory extension property. -/
theorem isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) :
    IsFormalShimorinCertificate kc ℓc (masterCertCoeff kc) ↔
      HasMatrixCompleteCaratheodory kc ℓc := by
  constructor
  · exact fun hcert ↦ hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate hk_pos hℓ_pos
      (hasFormalShimorinCertificate_iff.mpr ⟨masterCertCoeff kc, hcert⟩)
  · intro hCC
    have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk_pos a).le
    rw [isFormalShimorinCertificate_iff_le]
    exact ⟨masterCertCoeff_zero kc, masterCertCoeff_nonneg' hk_nn, (hℓ_pos 0).le, hk0.le,
      fun _ ha ↦
        sum_masterCertCoeff_mul_le_of_hasMatrixCompleteCaratheodory hk_nn hℓ_pos hk0 hℓ0 hCC ha,
      fun _ ha ↦ le_sum_masterCertCoeff_mul hk_nn hk0 ha⟩

/-- For normalized strictly positive multi-sequences `(kc, ℓc)`, the matrix complete Carathéodory
extension property holds if and only if `(kc, ℓc)` admits a formal Shimorin certificate. -/
theorem hasMatrixCompleteCaratheodory_iff_hasFormalShimorinCertificate
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) :
    HasMatrixCompleteCaratheodory kc ℓc ↔ HasFormalShimorinCertificate kc ℓc :=
  ⟨fun hCC ↦ hasFormalShimorinCertificate_iff.mpr ⟨masterCertCoeff kc,
    (isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory hk_pos hℓ_pos
      hk0 hℓ0).mpr hCC⟩,
    hasMatrixCompleteCaratheodory_of_hasFormalShimorinCertificate hk_pos hℓ_pos⟩

/-- A pair `(k, ℓ)` of normalized diagonal holomorphic kernels on `Ω` is a complete Carathéodory
pair if and only if the master certificate `masterCertCoeff kc` associated with `k` is a formal
Shimorin certificate for `(kc, ℓc)`. -/
theorem isCompleteCaratheodoryPair_iff_isFormalShimorinCertificate_masterCertCoeff
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔
      IsFormalShimorinCertificate kc ℓc (masterCertCoeff kc) :=
  (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk.isDiagHolomorphicKernelOn
    hℓ.isDiagHolomorphicKernelOn).trans
    (isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory
      hk.isDiagHolomorphicKernelOn.coeff_pos hℓ.isDiagHolomorphicKernelOn.coeff_pos
      hk.coeff_zero hℓ.coeff_zero).symm

/-- A pair `(k, ℓ)` of normalized diagonal holomorphic kernels on `Ω` is a complete Carathéodory
pair if and only if `(kc, ℓc)` admits a formal Shimorin certificate. -/
theorem isCompleteCaratheodoryPair_iff_hasFormalShimorinCertificate
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔ HasFormalShimorinCertificate kc ℓc :=
  (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk.isDiagHolomorphicKernelOn
    hℓ.isDiagHolomorphicKernelOn).trans
    (hasMatrixCompleteCaratheodory_iff_hasFormalShimorinCertificate
      hk.isDiagHolomorphicKernelOn.coeff_pos hℓ.isDiagHolomorphicKernelOn.coeff_pos
      hk.coeff_zero hℓ.coeff_zero)

end MasterCertificateCharacterization
end Papers.arxiv_2405_16319
