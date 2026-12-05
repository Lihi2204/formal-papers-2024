module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2406_16340.ContractionIdentities
public import Papers.arxiv_2406_16340.NonDegenerateSpectrum

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Eigenvectors for Degenerate Eigenvalues (Sections 4.1 & 4.3, Theorems 2 & 3)

Formalization of Sections 4.1 (`\label{r ge 2}`, `\label{4.4.1}`–`\label{4.4.3}`, Theorem 2,
L582–646) and 4.3 (`\label{4.8}`, Theorem 3, L834–945) of M. I. Krivoruchenko,
*Eigenvectors in terms of reduced complements of minor determinants* (`arXiv:2406.16340v1`) under
standard Lean axioms, including sharp statements and counterexamples for Formalization notes 2, 3,
and 5.
-/

namespace Papers.arxiv_2406_16340

open Matrix Finset

/-! ### Private spectral, enumeration, and inner-product helpers -/

private lemma prod_real_sub_star' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    star (∏ c ∈ s, ((x : ℂ) - (f c : ℂ))) = ∏ c ∈ s, ((x : ℂ) - (f c : ℂ)) := by
  rw [star_prod]; exact Finset.prod_congr rfl fun c _ ↦ by simp

private lemma algMult_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℝ) : algMult H (lam : ℂ) ≤ Fintype.card ι :=
  (algMult_eq_card_eigenvalues hH lam).symm ▸ Finset.card_filter_le _ _

private lemma algMult_pos_of_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) :
    0 < algMult H (hH.eigenvalues d : ℂ) :=
  (algMult_eq_card_eigenvalues hH (hH.eigenvalues d)).symm ▸
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

private lemma prod_ne_eig_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℝ) :
    ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ lam),
      ((lam : ℂ) - (hH.eigenvalues c : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hc ↦
    sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_filter.mp hc).2.symm)

private lemma filter_ne_card_eq_card_sub_algMult {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c ≠ lam).card =
      Fintype.card ι - algMult H (lam : ℂ) := by
  rw [algMult_eq_card_eigenvalues hH lam]
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun c : ι ↦ hH.eigenvalues c = lam)
  simp only [Finset.card_univ, ne_eq] at hp ⊢; omega

private lemma eigenspace_range_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    {b : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι}
    (hinj : Function.Injective b) (hall : ∀ k, hH.eigenvalues (b k) = hH.eigenvalues d) :
    Set.range b = {c : ι | hH.eigenvalues c = hH.eigenvalues d} := by
  set E := Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d)
  have hsub : Finset.univ.image b ⊆ E := fun c hc ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hall k⟩
  have hcard : E.card ≤ (Finset.univ.image b).card := by
    rw [← algMult_eq_card_eigenvalues hH (hH.eigenvalues d),
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  ext c; simpa [E] using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hcard) c

private lemma exists_eigenspace_enum {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) :
    ∃ b : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι,
      Function.Injective b ∧ Set.range b = {c : ι | hH.eigenvalues c = hH.eigenvalues d} := by
  let e : Fin (algMult H (hH.eigenvalues d : ℂ)) ≃
      (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, algMult_eq_card_eigenvalues hH (hH.eigenvalues d)])).symm
  exact ⟨fun k ↦ (e k).1, fun _ _ h ↦ e.injective (Subtype.ext h),
    eigenspace_range_of_forall hH d (fun _ _ h ↦ e.injective (Subtype.ext h))
      fun k ↦ (Finset.mem_filter.mp (e k).2).2⟩

private lemma sum_eigenspace_perm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {s : ℕ} (E : Set ι) (b : Fin s → ι) (hb_inj : Function.Injective b)
    (hb_range : Set.range b = E) (j i : Fin s → ι) :
    ∑ b' ∈ Finset.univ.filter (fun b' : Fin s → ι ↦ Function.Injective b' ∧ Set.range b' = E),
        minorDet U j b' * ∏ k : Fin s, (star U) (b' k) (i k) =
      minorDet U j b * minorDet (star U) b i := by
  have hbij :
      ∑ b' ∈ Finset.univ.filter (fun b' : Fin s → ι ↦ Function.Injective b' ∧ Set.range b' = E),
          minorDet U j b' * ∏ k : Fin s, (star U) (b' k) (i k) =
        ∑ σ : Equiv.Perm (Fin s),
          minorDet U j (b ∘ σ) * ∏ k : Fin s, (star U) (b (σ k)) (i k) := by
    symm; refine Finset.sum_bij (fun σ _ ↦ b ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_inj.comp σ.injective, by
        rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, hb_range]⟩
    · exact fun _ _ _ _ h ↦ Equiv.ext fun k ↦ hb_inj (congrFun h k)
    · intro b' hb'; obtain ⟨hb'_inj, hb'_range⟩ := (Finset.mem_filter.mp hb').2
      choose f hf using fun k : Fin s ↦ show ∃ a, b a = b' k by
        change b' k ∈ Set.range b; rw [hb_range, ← hb'_range]; exact Set.mem_range_self k
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ hfk ↦
        hb'_inj (by rw [← hf _, ← hf _, hfk])), Finset.mem_univ _, funext hf⟩
  rw [hbij]; simp_rw [show ∀ σ : Equiv.Perm (Fin s),
      minorDet U j (b ∘ σ) * ∏ k : Fin s, (star U) (b (σ k)) (i k) = minorDet U j b *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin s, ((star U).submatrix b i) (σ k) k) from
    fun σ ↦ by rw [minorDet_comp_perm_right]; simp only [Matrix.submatrix_apply]; ring,
    ← Finset.mul_sum]; congr 1; rw [minorDet_def, Matrix.det_apply']

private lemma card_filter_eq_fin {n : ℕ} (v : Fin n → ℝ) (x : ℝ) (s : Finset (Fin n))
    (hs : ∀ c, v c = x ↔ c ∈ s) :
    algMult (Matrix.diagonal (fun c ↦ (v c : ℂ))) (x : ℂ) = s.card := by
  rw [algMult_eq_card_of_unitary_diag (1 : Matrix.unitaryGroup (Fin n) ℂ) v (by simp) x,
    show (Finset.univ.filter fun c ↦ v c = x) = s from Finset.ext fun c ↦ by simp [hs c]]

private lemma hermitian_eigenvectors_orthogonal' {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ ν : ℝ} (hμν : μ ≠ ν) {v w : ι → ℂ}
    (hv : H *ᵥ v = (μ : ℂ) • v) (hw : H *ᵥ w = (ν : ℂ) • w) :
    ∑ j : ι, star (v j) * w j = 0 := by
  have h1 : ∑ j : ι, star ((H *ᵥ v) j) * w j = (μ : ℂ) * ∑ j : ι, star (v j) * w j := by
    simp only [hv, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : ι, star (v j) * (H *ᵥ w) j = (ν : ℂ) * ∑ j : ι, star (v j) * w j := by
    simp only [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
  have heq : ∑ j : ι, star ((H *ᵥ v) j) * w j = ∑ j : ι, star (v j) * (H *ᵥ w) j := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : star (H k j) = H j k := congrFun (congrFun hH j) k; rw [hkj]; ring
  exact (mul_eq_zero.mp (show ((μ : ℂ) - (ν : ℂ)) * ∑ j : ι, star (v j) * w j = 0 by
    linear_combination h1.symm.trans (heq.trans h2))).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast hμν))

private lemma toUnits_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    ((Unitary.toUnits hH.eigenvectorUnitary : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) ∧
    (((Unitary.toUnits hH.eigenvectorUnitary)⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := ⟨rfl, rfl⟩

private lemma psiTensor_eigenvectorUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ Fintype.card ι)
    (lam : ℂ) (j i : Fin r → ι) :
    psiTensor H s lam j i =
      ∑ a : Fin r → ι, ∑ b : Fin r → ι,
        (∏ k : Fin r, (hH.eigenvectorUnitary : Matrix ι ι ℂ) (j k) (a k)) *
          psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) s lam a b *
          (∏ k : Fin r, star (hH.eigenvectorUnitary : Matrix ι ι ℂ) (b k) (i k)) := by
  obtain ⟨hU1, hU2⟩ := toUnits_spectral hH
  have hc := psiTensor_conj_unit_eq (Unitary.toUnits hH.eigenvectorUnitary)
    (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) hrs hs lam j i
  rwa [hU1, hU2, ← isHermitian_spectral_eq hH] at hc

private lemma psiMat_eigenvectorUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card ι)
    (lam : ℂ) :
    psiMat H s lam = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) s lam *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  obtain ⟨hU1, hU2⟩ := toUnits_spectral hH
  have hc := psiMat_conj_unit_eq (Unitary.toUnits hH.eigenvectorUnitary)
    (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) hs1 hs lam
  rwa [hU1, hU2, ← isHermitian_spectral_eq hH] at hc

public section

/-! ### Section 4.1: Diagonal-frame properties, vanishing, and initial-frame formula -/

/-- **Section 4.1, Eq. `\label{r ge 2}`**: Exact diagonal-frame `psiTensor` at `r = s`. -/
theorem psiTensor_diagonal_self_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (eigs : ι → R) (s : ℕ) (lam : R) (j i : Fin s → ι) :
    psiTensor (Matrix.diagonal eigs) s lam j i =
      (genKronecker j i : R) * ∏ c ∈ Finset.univ \ Finset.univ.image i, (lam - eigs c) := by
  rw [psiTensor_def, charMat_diagonal, reducedComplement_diagonal_self]

/-- **Section 4.1, Eq. `\label{r ge 2}`**: Diagonal-frame `psiTensor` on Hermitian eigenvalues. -/
theorem psiTensor_diagonal_eigenvalues_self_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℕ) (d : ι) (j i : Fin s → ι) :
    psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) s
        (hH.eigenvalues d : ℂ) j i =
      (genKronecker j i : ℂ) * ∏ c ∈ Finset.univ \ Finset.univ.image i,
        ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) :=
  psiTensor_diagonal_self_apply (fun c ↦ (hH.eigenvalues c : ℂ)) s (hH.eigenvalues d : ℂ) j i

/-- **Section 4.1, Eq. `\label{r ge 2}`**: Unitary conjugation identity for `psiTensor`. -/
theorem psiTensor_conj_eigenvectorUnitary_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ Fintype.card ι) (lam : ℂ) (a b : Fin r → ι) :
    ∑ j : Fin r → ι, ∑ i : Fin r → ι,
      (∏ k : Fin r, star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) (j k) (a k))) *
        psiTensor H s lam j i *
        (∏ k : Fin r, (hH.eigenvectorUnitary : Matrix ι ι ℂ) (i k) (b k)) =
      psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) s lam a b := by
  obtain ⟨hU1, hU2⟩ := toUnits_spectral hH
  have hc := psiTensor_conj_unit (Unitary.toUnits hH.eigenvectorUnitary)
    (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))) hrs hs lam a b
  rw [hU1, hU2, ← isHermitian_spectral_eq hH] at hc
  simpa only [Matrix.star_apply] using hc

/-- **Section 4.1, Theorem 2 (part 1, sharp)**: Non-vanishing iff both tuples are injective
with common range `{c | hH.eigenvalues c = hH.eigenvalues d}`. -/
theorem psiTensor_diagonal_eigenvalues_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (j i : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) :
    psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j i ≠ 0 ↔
      Function.Injective j ∧ Function.Injective i ∧ Set.range j = Set.range i ∧
        Set.range i = {c : ι | hH.eigenvalues c = hH.eigenvalues d} := by
  rw [psiTensor_diagonal_eigenvalues_self_apply, mul_ne_zero_iff, Int.cast_ne_zero,
    genKronecker_ne_zero_iff, Finset.prod_ne_zero_iff]
  set E := Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d)
  refine ⟨?_, fun ⟨hj, hi, hr, hE⟩ ↦ ⟨⟨hj, hi, hr⟩, fun c hc ↦ ?_⟩⟩
  · rintro ⟨⟨hj, hi, hrange⟩, hprod⟩; refine ⟨hj, hi, hrange, ?_⟩
    have hsub : E ⊆ Finset.univ.image i := fun c hc ↦ by
      by_contra hni; exact hprod c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hni⟩)
        (by simp [(Finset.mem_filter.mp hc).2])
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin,
        ← algMult_eq_card_eigenvalues hH (hH.eigenvalues d)])
    ext c; simpa [E] using Finset.ext_iff.mp heq.symm c
  · rw [Finset.mem_sdiff, Finset.mem_image] at hc
    have hnr : c ∉ Set.range i := fun ⟨k, hk⟩ ↦ hc.2 ⟨k, Finset.mem_univ k, hk⟩
    rw [hE] at hnr; exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hnr)

/-- Pointwise eigenvalue variant of `psiTensor_diagonal_eigenvalues_ne_zero_iff`. -/
theorem psiTensor_diagonal_eigenvalues_ne_zero_iff_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (j i : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) :
    psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j i ≠ 0 ↔
      Function.Injective j ∧ Function.Injective i ∧ Set.range j = Set.range i ∧
        ∀ k, hH.eigenvalues (i k) = hH.eigenvalues d := by
  rw [psiTensor_diagonal_eigenvalues_ne_zero_iff]
  exact ⟨fun ⟨hj, hi, hr, hE⟩ ↦ ⟨hj, hi, hr, fun k ↦ by
      have hk : i k ∈ Set.range i := ⟨k, rfl⟩; rwa [hE] at hk⟩,
    fun ⟨hj, hi, hr, hall⟩ ↦ ⟨hj, hi, hr, eigenspace_range_of_forall hH d hi hall⟩⟩

/-- **Section 4.1, Theorem 2 (part 2, arbitrary real `lam`)**: Vanishing for `r < algMult`. -/
theorem psiTensor_lt_algMult_eq_zero_of_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (lam : ℝ) {r q : ℕ}
    (hr : r < algMult H (lam : ℂ)) (j i : Fin q → ι) :
    psiTensor H r (lam : ℂ) j i = 0 :=
  psiTensor_def H r (lam : ℂ) j i ▸
    reducedComplement_eq_zero_of_lt_of_rank_le (algMult_le_card hH lam) hr
      (rank_charMat_eq_card_sub_algMult hH lam).le j i

/-- **Section 4.1, Theorem 2 (part 2, eigenvalue form)**: Vanishing for `r < algMult`. -/
theorem psiTensor_lt_algMult_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) {r q : ℕ}
    (hr : r < algMult H (hH.eigenvalues d : ℂ)) (j i : Fin q → ι) :
    psiTensor H r (hH.eigenvalues d : ℂ) j i = 0 :=
  psiTensor_lt_algMult_eq_zero_of_real hH (hH.eigenvalues d) hr j i

private lemma det_eq_zero_of_pos_algMult {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hpos : 0 < algMult H (hH.eigenvalues d : ℂ)) :
    (charMat H (hH.eigenvalues d : ℂ)).det = 0 := by
  simpa [psiTensor_def] using
    psiTensor_lt_algMult_eq_zero hH d (r := 0) (q := 0) hpos Fin.elim0 Fin.elim0

private lemma psiMat_one_eq_zero_of_one_lt_algMult {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hlt : 1 < algMult H (hH.eigenvalues d : ℂ)) :
    psiMat H 1 (hH.eigenvalues d : ℂ) = 0 := by
  ext j i; rw [psiMat_eq_psiTensor]
  exact psiTensor_lt_algMult_eq_zero hH d (r := 1) (q := 1) hlt ![j] ![i]

/-- **Section 4.1, Eq. `\label{4.4.1}`**: At $s = 1$, $\det \mathbf{C}(\lambda_{\mathfrak{d}})
= 0$. -/
theorem charMat_det_eq_zero_of_algMult_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hs : algMult H (hH.eigenvalues d : ℂ) = 1) :
    (charMat H (hH.eigenvalues d : ℂ)).det = 0 := det_eq_zero_of_pos_algMult hH d (by omega)

/-- **Section 4.1, Eq. `\label{4.4.2}`**: At $s = 2$,
$\det \mathbf{C}(\lambda_{\mathfrak{d}}) = 0$ and $\psi_i^j(1, \lambda_{\mathfrak{d}}) = 0$. -/
theorem psiMat_one_eq_zero_of_algMult_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hs : algMult H (hH.eigenvalues d : ℂ) = 2) :
    (charMat H (hH.eigenvalues d : ℂ)).det = 0 ∧ psiMat H 1 (hH.eigenvalues d : ℂ) = 0 :=
  ⟨det_eq_zero_of_pos_algMult hH d (by omega),
    psiMat_one_eq_zero_of_one_lt_algMult hH d (by omega)⟩

/-- **Section 4.1, Eq. `\label{4.4.3}`**: At $s = 3$, $\det \mathbf{C} = 0$,
$\psi(1, \lambda_{\mathfrak{d}}) = 0$, and $\psi(2, \lambda_{\mathfrak{d}}) = 0$. -/
theorem psiTensor_two_eq_zero_of_algMult_eq_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hs : algMult H (hH.eigenvalues d : ℂ) = 3) :
    (charMat H (hH.eigenvalues d : ℂ)).det = 0 ∧ psiMat H 1 (hH.eigenvalues d : ℂ) = 0 ∧
      ∀ j i : Fin 2 → ι, psiTensor H 2 (hH.eigenvalues d : ℂ) j i = 0 :=
  ⟨det_eq_zero_of_pos_algMult hH d (by omega),
    psiMat_one_eq_zero_of_one_lt_algMult hH d (by omega),
    fun j i ↦ psiTensor_lt_algMult_eq_zero hH d (by omega) j i⟩

private lemma psiTensor_diagonal_eigenvalues_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (a b' : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) :
    psiTensor (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) a b' =
      if Function.Injective b' ∧ Set.range b' = {c : ι | hH.eigenvalues c = hH.eigenvalues d}
      then (genKronecker a b' : ℂ) *
        ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
      else 0 := by
  by_cases hc : Function.Injective b' ∧
      Set.range b' = {c : ι | hH.eigenvalues c = hH.eigenvalues d}
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, psiTensor_diagonal_eigenvalues_self_apply]
    congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext c; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    change ¬(c ∈ Set.range b') ↔ hH.eigenvalues c ≠ hH.eigenvalues d; rw [hc.2]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    by_contra hne
    exact hc (let ⟨_, hi, _, hr⟩ := (psiTensor_diagonal_eigenvalues_ne_zero_iff hH d a b').mp hne
      ⟨hi, hr⟩)

/-- **Section 4.1, L613–620**: Initial-frame minor-determinant factorization of `psiTensor`. -/
theorem psiTensor_initial_frame_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (b : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) (hb_inj : Function.Injective b)
    (hb_range : Set.range b = {c : ι | hH.eigenvalues c = hH.eigenvalues d})
    (j i : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) :
    psiTensor H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j i =
      minorDet (hH.eigenvectorUnitary : Matrix ι ι ℂ) j b *
        minorDet (star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) b i *
        ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) := by
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [psiTensor_eigenvectorUnitary_eq hH le_rfl (algMult_le_card hH (hH.eigenvalues d))
      (hH.eigenvalues d : ℂ) j i, Finset.sum_comm,
    ← sum_eigenspace_perm_eq U _ b hb_inj hb_range j i, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hb' : Function.Injective b' ∧
      Set.range b' = {c : ι | hH.eigenvalues c = hH.eigenvalues d}
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb' h,
      show minorDet U j b' = ∑ a, (genKronecker a b' : ℂ) * ∏ k, U (j k) (a k) by
        rw [minorDet_eq_antisymmetrize, antisymmetrize_def], Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [psiTensor_diagonal_eigenvalues_eq_ite hH d a b', ite_eq_left_iff.mpr fun h ↦ absurd hb' h]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb']
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [psiTensor_diagonal_eigenvalues_eq_ite hH d a b',
        ite_eq_right_iff.mpr fun h ↦ absurd h hb', mul_zero, zero_mul]

/-- **Section 4.1, L613–620**: Antisymmetrized Einstein-sum formula for `psiTensor`. -/
theorem psiTensor_initial_frame_eq_sum_antisymmetrize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (j i : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι) :
    psiTensor H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j i =
      (∑ b' ∈ Finset.univ.filter
          (fun b' : Fin (algMult H (hH.eigenvalues d : ℂ)) → ι ↦
            ∀ k, hH.eigenvalues (b' k) = hH.eigenvalues d),
          antisymmetrize
              (fun l ↦ ∏ k, (hH.eigenvectorUnitary : Matrix ι ι ℂ) (j k) (l k)) b' *
            ∏ k, (star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) (b' k) (i k)) *
        ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) := by
  obtain ⟨b, hb_inj, hb_range⟩ := exists_eigenspace_enum hH d
  rw [psiTensor_initial_frame_eq hH d b hb_inj hb_range j i]; congr 1
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [← sum_eigenspace_perm_eq U _ b hb_inj hb_range j i, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases h1 : ∀ k, hH.eigenvalues (b' k) = hH.eigenvalues d <;>
    by_cases hinj : Function.Injective b'
  · simp [h1, hinj, eigenspace_range_of_forall hH d hinj h1, ← minorDet_eq_antisymmetrize]
  · simp [h1, hinj, ← minorDet_eq_antisymmetrize,
      minorDet_eq_zero_of_not_injective_right U j hinj]
  · have hnot : ¬ (Function.Injective b' ∧
        Set.range b' = {c : ι | hH.eigenvalues c = hH.eigenvalues d}) :=
      fun ⟨_, hr⟩ ↦ h1 fun k ↦ by have hk : b' k ∈ Set.range b' := ⟨k, rfl⟩; rwa [hr] at hk
    simp [h1, hnot]
  · simp [h1, hinj]

/-- **Section 4.1, Theorem 2 (bundled sharp form, `main.tex:641–645`)**. -/
theorem theorem2_degenerate_complements {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : 1 < algMult H (hH.eigenvalues d : ℂ)) :
    let s : ℕ := algMult H (hH.eigenvalues d : ℂ)
    let H' : Matrix ι ι ℂ := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
    let lam : ℂ := (hH.eigenvalues d : ℂ)
    ((∀ j i : Fin s → ι, psiTensor H' s lam j i ≠ 0 ↔
        Function.Injective j ∧ Function.Injective i ∧ Set.range j = Set.range i ∧
          Set.range i = {c : ι | hH.eigenvalues c = hH.eigenvalues d}) ∧
      ∃ j : Fin s → ι, psiTensor H' s lam j j ≠ 0) ∧
    ((charMat H lam).det = 0 ∧ psiMat H 1 lam = 0 ∧
      ∀ r q : ℕ, r < s → ∀ j i : Fin q → ι, psiTensor H r lam j i = 0) := by
  intro s H' lam; obtain ⟨b, hb_inj, hb_range⟩ := exists_eigenspace_enum hH d
  exact ⟨⟨fun j i ↦ psiTensor_diagonal_eigenvalues_ne_zero_iff hH d j i,
      ⟨b, (psiTensor_diagonal_eigenvalues_ne_zero_iff hH d b b).mpr
        ⟨hb_inj, hb_inj, rfl, hb_range⟩⟩⟩,
    det_eq_zero_of_pos_algMult hH d (by omega), psiMat_one_eq_zero_of_one_lt_algMult hH d hmult,
    fun r q hr j i ↦ psiTensor_lt_algMult_eq_zero hH d hr j i⟩

/-- **Formalization note 2 counterexample (`main.tex:641–645`)**: On $\mathrm{diag}(1, 1, 2)$,
`![0, 2]` is injective and contains `0`, yet `psiTensor H 2 1 ![0, 2] ![0, 2] = 0`. -/
theorem theorem2_partial_index_set_counterexample :
    let H : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 1, 2]
    let j : Fin 2 → Fin 3 := ![0, 2]
    let i : Fin 2 → Fin 3 := ![0, 2]
    H.IsHermitian ∧ algMult H (1 : ℂ) = 2 ∧ 1 < algMult H (1 : ℂ) ∧
    Function.Injective j ∧ Function.Injective i ∧ Set.range j = Set.range i ∧
    (0 : Fin 3) ∈ Set.range i ∧ psiTensor H 2 (1 : ℂ) j i = 0 := by
  intro H j i
  have hH : H.IsHermitian := by ext a b; fin_cases a <;> fin_cases b <;> simp [H]
  have hmult : algMult H (1 : ℂ) = 2 := by
    rw [show H = Matrix.diagonal (fun c ↦ ((![(1 : ℝ), 1, 2] c : ℝ) : ℂ)) by
        ext a b; fin_cases a <;> fin_cases b <;> simp [H],
      show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
      card_filter_eq_fin ![(1 : ℝ), 1, 2] 1 {0, 1} fun c ↦ by fin_cases c <;> norm_num]; rfl
  have hj_inj : Function.Injective j := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [j] at hab ⊢
  have hpsi : psiTensor H 2 (1 : ℂ) j i = 0 := by
    rw [show H = Matrix.diagonal ![(1 : ℂ), 1, 2] from rfl, psiTensor_diagonal_self_apply]
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (by simp [i] : (1 : Fin 3) ∈ _) (by norm_num))
  exact ⟨hH, hmult, by omega, hj_inj, hj_inj, rfl, ⟨0, rfl⟩, hpsi⟩

/-! ### Section 4.3: Basic properties of $\psi_i^j(s, \lambda)$ and Theorem 3 -/

/-- **Section 4.3, Eq. `\label{4.8}`**: $\mathbf{C}(\lambda) \psi(s, \lambda) = 0$. -/
theorem charMat_mul_psiMat_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℝ) :
    charMat H (lam : ℂ) * psiMat H (algMult H (lam : ℂ)) (lam : ℂ) = 0 := by
  ext j i; simp only [Matrix.mul_apply, psiMat_apply, Matrix.zero_apply]
  exact sum_mul_reducedComplement_one_eq_zero_of_rank_le
    (rank_charMat_eq_card_sub_algMult hH lam).le j i

/-- **Section 4.3, Eq. `\label{4.8}`**: Every column of `psiMat H s lam` is an eigenvector. -/
theorem mulVec_psiMat_col {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (lam : ℝ) (i : ι) :
    H *ᵥ (fun j ↦ psiMat H (algMult H (lam : ℂ)) (lam : ℂ) j i) =
      (lam : ℂ) • (fun j ↦ psiMat H (algMult H (lam : ℂ)) (lam : ℂ) j i) := by
  rw [← charMat_mulVec_eq_zero_iff]; ext j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrFun (congrFun (charMat_mul_psiMat_eq_zero hH lam) j) i

private lemma prod_sub_eig_eq_zero_of_not_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) {t : Finset ι}
    (hnsub : ¬ t ⊆ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d)) :
    ∏ c ∈ t, ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) = 0 := by
  obtain ⟨c, hct, hcF⟩ := Finset.not_subset.mp hnsub
  exact Finset.prod_eq_zero hct
    (by simp [not_not.mp fun h ↦ hcF (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)])

/-- **Section 4.3, L848–854**: Sharp diagonal-frame formula without spurious `(s - 1)!`. -/
theorem psiMat_diagonal_eigenvalues_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d a b : ι) :
    psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) a b =
      if a = b ∧ hH.eigenvalues b = hH.eigenvalues d then
        ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
      else 0 := by
  rw [psiMat_apply, charMat_diagonal, reducedComplement_diagonal,
    show genKronecker ![a] ![b] = if a = b then 1 else 0 by simp,
    show (Finset.univ : Finset (Fin 1)).image ![b] = {b} by ext x; simp,
    Finset.sdiff_singleton_eq_erase, ← filter_ne_card_eq_card_sub_algMult hH (hH.eigenvalues d)]
  set F := Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d)
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, Int.cast_one, one_mul, true_and]
    by_cases hbd : hH.eigenvalues a = hH.eigenvalues d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbd h, Finset.sum_eq_single F]
      · exact fun t ht hne ↦ prod_sub_eig_eq_zero_of_not_subset hH d fun hsub ↦
          hne (Finset.eq_of_subset_of_card_le hsub (Finset.mem_powersetCard.mp ht).2.ge)
      · exact fun habs ↦ False.elim (habs (Finset.mem_powersetCard.mpr ⟨fun c hc ↦
          Finset.mem_erase.mpr ⟨fun hca ↦ (Finset.mem_filter.mp hc).2 (hca ▸ hbd),
            Finset.mem_univ c⟩, rfl⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbd]
      exact Finset.sum_eq_zero fun t ht ↦ prod_sub_eig_eq_zero_of_not_subset hH d fun hsub ↦
        Finset.notMem_erase a _ ((Finset.mem_powersetCard.mp ht).1
          ((Finset.eq_of_subset_of_card_le hsub (Finset.mem_powersetCard.mp ht).2.symm.le) ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbd⟩))
  · simp [hab]

/-- **Section 4.3, L853**: Diagonal-frame non-vanishing characterization for `psiMat`. -/
theorem psiMat_diagonal_eigenvalues_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d a b : ι) :
    psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) a b ≠ 0 ↔
      a = b ∧ hH.eigenvalues b = hH.eigenvalues d := by
  rw [psiMat_diagonal_eigenvalues_apply hH d a b]; split_ifs with h
  · exact iff_of_true (prod_ne_eig_ne_zero hH (hH.eigenvalues d)) h
  · simp [h]

/-- **Section 4.3, L854**: Exactly `algMult` entries of diagonal-frame `psiMat` are nonzero. -/
theorem card_psiMat_diagonal_eigenvalues_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) :
    (Finset.univ.filter fun p : ι × ι ↦
      psiMat (Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)))
        (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) p.1 p.2 ≠ 0).card =
      algMult H (hH.eigenvalues d : ℂ) := by
  conv_rhs => rw [algMult_eq_card_eigenvalues hH (hH.eigenvalues d)]
  refine Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((psiMat_diagonal_eigenvalues_ne_zero_iff hH d p.1 p.2).mp
        (Finset.mem_filter.mp hp).2).2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
      (((psiMat_diagonal_eigenvalues_ne_zero_iff hH d p₁.1 p₁.2).mp
          (Finset.mem_filter.mp hp₁).2).1.trans (heq.trans
        ((psiMat_diagonal_eigenvalues_ne_zero_iff hH d p₂.1 p₂.2).mp
          (Finset.mem_filter.mp hp₂).2).1.symm)) heq)
    fun b hb ↦ ⟨(b, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (psiMat_diagonal_eigenvalues_ne_zero_iff hH d b b).mpr
        ⟨rfl, (Finset.mem_filter.mp hb).2⟩⟩, rfl⟩

/-- **Section 4.3, Eq. `\label{psi 3}`**: Sharp initial-frame formula without `(s - 1)!`. -/
theorem psiMat_eq_sum_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d j i : ι) :
    psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j i =
      (∑ a ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d),
          (hH.eigenvectorUnitary : Matrix ι ι ℂ) j a *
            star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i a)) *
        ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) := by
  rw [psiMat_eigenvectorUnitary_eq hH (algMult_pos_of_eigenvalue hH d)
    (algMult_le_card hH (hH.eigenvalues d)) (hH.eigenvalues d : ℂ)]
  simp only [Matrix.mul_apply, Matrix.star_apply, psiMat_diagonal_eigenvalues_apply hH d]
  rw [Finset.sum_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : hH.eigenvalues x = hH.eigenvalues d
  · simp only [hx, and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  · simp [hx]

private lemma psiMat_eq_unitary_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) :
    psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues d then
          ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
            ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)) else 0) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  ext j i; rw [psiMat_eq_sum_eigenspace hH d j i]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> [ring; simp]

/-- **Section 4.3, L864–872**: Sharp diagonal-frame Hermitian inner product. -/
theorem psiMat_diagonal_sum_star_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (b d g h : ι) :
    let H' : Matrix ι ι ℂ := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
    ∑ a : ι, star (psiMat H' (algMult H (hH.eigenvalues b : ℂ)) (hH.eigenvalues b : ℂ) a g) *
        psiMat H' (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) a h =
      (if g = h ∧ hH.eigenvalues g = hH.eigenvalues b ∧ hH.eigenvalues h = hH.eigenvalues d then
        (∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues b),
          ((hH.eigenvalues b : ℂ) - (hH.eigenvalues c : ℂ))) *
        (∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ)))
      else 0) := by
  intro H'
  have hPb := prod_real_sub_star'
    (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues b)
    hH.eigenvalues (hH.eigenvalues b)
  by_cases hc : g = h ∧ hH.eigenvalues g = hH.eigenvalues b ∧ hH.eigenvalues h = hH.eigenvalues d
  · rcases hc with ⟨rfl, hgb, hhd⟩
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨rfl, hgb, hhd⟩ h0, Finset.sum_eq_single g]
    · rw [psiMat_diagonal_eigenvalues_apply hH b, psiMat_diagonal_eigenvalues_apply hH d,
        ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨rfl, hgb⟩ h0,
        ite_eq_left_iff.mpr fun h0 ↦ absurd ⟨rfl, hhd⟩ h0, hPb]
    · exact fun a _ ha ↦ by simp [H', psiMat_diagonal_eigenvalues_apply, ha]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ g))
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [H', psiMat_diagonal_eigenvalues_apply]; split_ifs with h1 h2
    · exact False.elim (hc ⟨h1.1.symm.trans h2.1, h1.2, h2.2⟩)
    all_goals simp

/-- **Section 4.3, L900–918**: Sharp initial-frame Hermitian inner product. -/
theorem sum_star_psiMat_mul_psiMat {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (b d i k : ι) :
    let Eb : Finset ι := Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues b)
    let Ed : Finset ι := Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d)
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    ∑ j : ι,
        star (psiMat H (algMult H (hH.eigenvalues b : ℂ)) (hH.eigenvalues b : ℂ) j i) *
          psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j k =
      (∑ a ∈ Eb ∩ Ed, U i a * star (U k a)) *
        (∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues b),
          ((hH.eigenvalues b : ℂ) - (hH.eigenvalues c : ℂ))) *
        (∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
          ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))) := by
  intro Eb Ed U
  set Pb := ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues b),
    ((hH.eigenvalues b : ℂ) - (hH.eigenvalues c : ℂ))
  set Pd := ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
    ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
  set Db := Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues b then Pb else 0)
  set Dd := Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues d then Pd else 0)
  have hPb : star Pb = Pb := prod_real_sub_star' _ hH.eigenvalues (hH.eigenvalues b)
  have hDb : star Db = Db := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp only [Db, Matrix.star_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp [hPb]
    · simp [Db, hxy, Ne.symm hxy]
  have hmul : star (psiMat H (algMult H (hH.eigenvalues b : ℂ)) (hH.eigenvalues b : ℂ)) *
        psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) =
      U * (Db * Dd) * star U := by
    rw [psiMat_eq_unitary_mul_diagonal hH b, psiMat_eq_unitary_mul_diagonal hH d,
      star_mul, star_mul, star_star, hDb]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, Unitary.coe_star_mul_self hH.eigenvectorUnitary,
      Matrix.one_mul, ← Matrix.mul_assoc Db]
  have hentry := congrFun (congrFun hmul i) k
  rw [Matrix.mul_apply] at hentry; simp only [Matrix.star_apply] at hentry
  rw [hentry, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Db, Dd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply]
  rw [show (∑ x : ι, U i x * (((if hH.eigenvalues x = hH.eigenvalues b then Pb else 0) *
        (if hH.eigenvalues x = hH.eigenvalues d then Pd else 0)) * star (U k x))) =
      ∑ a ∈ Eb ∩ Ed, U i a * star (U k a) * (Pb * Pd) by
    rw [show Eb ∩ Ed = Finset.univ.filter (fun x : ι ↦ x ∈ Eb ∧ x ∈ Ed) from
      by ext x; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Eb, Ed, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : hH.eigenvalues a = hH.eigenvalues b <;>
      by_cases h2 : hH.eigenvalues a = hH.eigenvalues d
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; ring
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h ↦ h2 h.2]; simp
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h ↦ h1 h.1]; simp
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right fun h ↦ h1 h.1]; simp,
    ← Finset.sum_mul]; ring

/-- **Section 4.3, L914–918**: Orthogonality across distinct eigenvalues. -/
theorem psiMat_cols_orthogonal_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {b d : ι}
    (hbd : hH.eigenvalues b ≠ hH.eigenvalues d) (i k : ι) :
    ∑ j : ι,
      star (psiMat H (algMult H (hH.eigenvalues b : ℂ)) (hH.eigenvalues b : ℂ) j i) *
        psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) j k = 0 := by
  rw [sum_star_psiMat_mul_psiMat hH b d i k, show Finset.univ.filter
    (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues b) ∩ Finset.univ.filter
    (fun c : ι ↦ hH.eigenvalues c = hH.eigenvalues d) = ∅ from
    Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
      simp only [Finset.mem_inter, Finset.mem_filter] at hc; exact hbd (hc.1.2.symm.trans hc.2.2),
    Finset.sum_empty, zero_mul, zero_mul]

/-- **Section 4.3, L922–925 & L934–936**: Column span of `psiMat` equals the eigenspace. -/
theorem psiMat_col_span_eq_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) :
    let s : ℕ := algMult H (hH.eigenvalues d : ℂ)
    let lam : ℂ := (hH.eigenvalues d : ℂ)
    Submodule.span ℂ (Set.range fun i : ι ↦ (fun j : ι ↦ psiMat H s lam j i)) =
      LinearMap.ker (Matrix.toLin' (charMat H lam)) := by
  intro s lam; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro v ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, charMat_mulVec_eq_zero_iff]
    exact mulVec_psiMat_col hH (hH.eigenvalues d) i
  · intro v hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    set P := ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
      ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
    have hdiag : Matrix.diagonal (fun c : ι ↦ lam - (hH.eigenvalues c : ℂ)) *ᵥ (star U *ᵥ v) =
        0 := by
      have hc := isHermitian_charMat_eq hH lam
      change charMat H lam = U * Matrix.diagonal _ * star U at hc
      have hv' : charMat H lam *ᵥ v = 0 := hv
      rw [hc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv'
      have hl := congrArg (star U *ᵥ ·) hv'
      rwa [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hH.eigenvectorUnitary,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hl
    have hcomp : ∀ a : ι, hH.eigenvalues a ≠ hH.eigenvalues d → (star U *ᵥ v) a = 0 := fun a ha ↦
      (mul_eq_zero.mp (by simpa [Matrix.mulVec_diagonal] using congrFun hdiag a)).resolve_left
        (sub_ne_zero.mpr (by dsimp only [lam]; exact_mod_cast ha.symm))
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hproj : psiMat H s lam *ᵥ v = P • v := by
      have hm := psiMat_eq_unitary_mul_diagonal hH d
      change psiMat H s lam =
          U * Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues d then P else 0) *
            star U at hm
      rw [hm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show
        Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues d then P else 0) *ᵥ
          (star U *ᵥ v) = P • (star U *ᵥ v) by
            ext a; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
            by_cases ha : hH.eigenvalues a = hH.eigenvalues d <;> simp [ha, hcomp a],
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hv_eq : v = ∑ i : ι, (P⁻¹ * v i) • (fun j : ι ↦ psiMat H s lam j i) := by
      have h1 : v = P⁻¹ • (psiMat H s lam *ᵥ v) := by
        rw [hproj, smul_smul, inv_mul_cancel₀ (prod_ne_eig_ne_zero hH (hH.eigenvalues d)),
          one_smul]
      ext j; conv_lhs => rw [h1]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Section 4.3, L935**: `(psiMat H s (hH.eigenvalues d)).rank = s`. -/
theorem psiMat_rank_eq_algMult {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) :
    (psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ)).rank =
      algMult H (hH.eigenvalues d : ℂ) := by
  have hmat := psiMat_eq_unitary_mul_diagonal hH d
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set P := ∏ c ∈ Finset.univ.filter (fun c : ι ↦ hH.eigenvalues c ≠ hH.eigenvalues d),
    ((hH.eigenvalues d : ℂ) - (hH.eigenvalues c : ℂ))
  have hPne : P ≠ 0 := prod_ne_eig_ne_zero hH (hH.eigenvalues d)
  change psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ) =
      U * Matrix.diagonal (fun a ↦ if hH.eigenvalues a = hH.eigenvalues d then P else 0) * star U
    at hmat
  have huL : IsUnit (star U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.toUnits hH.eigenvectorUnitary)⁻¹.isUnit
  have huR : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  rw [hmat, Matrix.rank_mul_eq_left_of_isUnit_det _ _ huL,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ huR,
    Matrix.rank_diagonal, algMult_eq_card_eigenvalues hH (hH.eigenvalues d), Fintype.card_subtype]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  split_ifs with ha <;> simp [ha, hPne]

/-- `finrank` of the $\lambda_{\mathfrak{d}}$-eigenspace equals `algMult`. -/
theorem finrank_eigenspace_eq_algMult {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (charMat H (hH.eigenvalues d : ℂ)))) =
      algMult H (hH.eigenvalues d : ℂ) := by
  rw [← psiMat_col_span_eq_eigenspace hH d]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (psiMat H _ _).col)) = _
  rw [← Matrix.rank_eq_finrank_span_cols]; exact psiMat_rank_eq_algMult hH d

/-- **Section 4.3, L935–936**: Existence of `s` linearly independent spanning columns. -/
theorem exists_linearIndependent_psiMat_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι) :
    let s : ℕ := algMult H (hH.eigenvalues d : ℂ)
    let lam : ℂ := (hH.eigenvalues d : ℂ)
    ∃ K : Fin s ↪ ι,
      LinearIndependent ℂ (fun k : Fin s ↦ (fun j : ι ↦ psiMat H s lam j (K k))) ∧
      Submodule.span ℂ (Set.range fun k : Fin s ↦ (fun j : ι ↦ psiMat H s lam j (K k))) =
        LinearMap.ker (Matrix.toLin' (charMat H lam)) := by
  classical
  intro s lam
  let E := LinearMap.ker (Matrix.toLin' (charMat H lam))
  have hspan : Submodule.span ℂ (Set.range fun i j ↦ psiMat H s lam j i) = E :=
    psiMat_col_span_eq_eigenspace hH d
  let cols : ι → E := fun i ↦ ⟨fun j ↦ psiMat H s lam j i,
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hcols_span : Submodule.span ℂ (Set.range cols) = ⊤ :=
    Submodule.map_injective_of_injective (Submodule.subtype_injective E)
      (by rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]; exact hspan)
  obtain ⟨b, -, -, hsub_span, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℂ cols) (Set.empty_subset (Set.univ : Set ι))
  have hb_top : Submodule.span ℂ (Set.range fun x : b ↦ cols x.1) = ⊤ := by
    rw [show Set.range (fun x : b ↦ cols x.1) = cols '' b by ext v; simp, ← hcols_span]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    rw [Submodule.span_le]; rintro v ⟨i, rfl⟩
    exact hsub_span (Set.mem_image_of_mem cols (Set.mem_univ i))
  let B : Module.Basis b ℂ E := Module.Basis.mk hli.linearIndependent hb_top.ge
  let e : Fin s ≃ b := (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis B]; exact finrank_eigenspace_eq_algMult hH d)).symm
  let K : Fin s ↪ ι := ⟨fun k ↦ (e k).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hcoe : (fun k : Fin s ↦ (fun j : ι ↦ psiMat H s lam j (K k))) =
      E.subtype ∘ (fun k : Fin s ↦ B (e k)) := by
    ext k j; dsimp only [Function.comp_apply, Submodule.coe_subtype, B, K, cols]
    rw [Module.Basis.coe_mk]; rfl
  refine ⟨K, hcoe ▸ (B.linearIndependent.comp e e.injective).map' E.subtype
    (Submodule.ker_subtype E), ?_⟩
  rw [hcoe, Set.range_comp, ← Submodule.map_span,
    show Set.range (fun k : Fin s ↦ B (e k)) = Set.range B by ext v; simp [e.surjective.exists],
    B.span_eq, Submodule.map_subtype_top]

/-! ### Unitary diagonalization from orthonormalized $\psi$ columns and phase freedom -/

/-- **Section 4.3, L936–941**: Unitary diagonalization from orthonormalized `psiMat` columns. -/
theorem exists_unitary_diag_from_psiMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ V : Matrix.unitaryGroup ι ℂ,
      (∀ c : ι, (fun j ↦ (V : Matrix ι ι ℂ) j c) ∈
        Submodule.span ℂ (Set.range fun i : ι ↦
          (fun j : ι ↦ psiMat H (algMult H (hH.eigenvalues c : ℂ))
            (hH.eigenvalues c : ℂ) j i))) ∧
      H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
        star (V : Matrix ι ι ℂ) := by
  classical
  let S := (Finset.univ : Finset ι).image hH.eigenvalues
  let dOf (μ : S) := (Finset.mem_image.mp μ.2).choose
  have hdOf : ∀ μ : S, hH.eigenvalues (dOf μ) = μ.1 :=
    fun μ ↦ (Finset.mem_image.mp μ.2).choose_spec.2
  let KOf (μ : S) := (exists_linearIndependent_psiMat_cols hH (dOf μ)).choose
  let toEuc := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let fOf (μ : S) k := toEuc (fun j ↦ psiMat H (algMult H (hH.eigenvalues (dOf μ) : ℂ))
    (hH.eigenvalues (dOf μ) : ℂ) j (KOf μ k))
  let gOf (μ : S) := InnerProductSpace.gramSchmidtNormed ℂ (fOf μ)
  have hgOf_orth : ∀ μ : S, Orthonormal ℂ (gOf μ) := fun μ ↦
    InnerProductSpace.gramSchmidtNormed_orthonormal
      ((exists_linearIndependent_psiMat_cols hH (dOf μ)).choose_spec.1.map'
        toEuc.toLinearMap toEuc.ker)
  have hgOf_span : ∀ (μ : S) k, (fun j ↦ gOf μ k j) ∈ Submodule.span ℂ (Set.range fun i : ι ↦
      (fun j : ι ↦ psiMat H (algMult H (hH.eigenvalues (dOf μ) : ℂ))
        (hH.eigenvalues (dOf μ) : ℂ) j i)) := fun μ k ↦ by
    have hmem : gOf μ k ∈ Submodule.span ℂ (Set.range (fOf μ)) := by
      rw [← InnerProductSpace.span_gramSchmidt ℂ (fOf μ),
        ← InnerProductSpace.span_gramSchmidtNormed_range (fOf μ)]
      exact Submodule.subset_span ⟨k, rfl⟩
    have hmap := Submodule.mem_map_of_mem (f := toEuc.symm.toLinearMap) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact Submodule.span_mono (by rintro v ⟨a, rfl⟩; exact ⟨KOf μ a, rfl⟩) hmap
  let eF (μ : S) : Fin (algMult H (hH.eigenvalues (dOf μ) : ℂ)) ≃
      (Finset.univ.filter fun c : ι ↦ hH.eigenvalues c = μ.1) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,
      algMult_eq_card_eigenvalues hH (hH.eigenvalues (dOf μ)), hdOf μ])).symm
  let toIdx (p : Σ μ : S, Fin (algMult H (hH.eigenvalues (dOf μ) : ℂ))) := (eF p.1 p.2).1
  have htoIdx : ∀ p, hH.eigenvalues (toIdx p) = p.1.1 :=
    fun ⟨μ, k⟩ ↦ (Finset.mem_filter.mp (eF μ k).2).2
  let e : (Σ μ : S, Fin (algMult H (hH.eigenvalues (dOf μ) : ℂ))) ≃ ι :=
    Equiv.ofBijective toIdx ⟨by
      rintro ⟨μ₁, k₁⟩ ⟨μ₂, k₂⟩ h
      have hμ : μ₁ = μ₂ := Subtype.ext ((htoIdx ⟨μ₁, k₁⟩).symm.trans
        ((congrArg hH.eigenvalues h).trans (htoIdx ⟨μ₂, k₂⟩)))
      subst hμ; exact congrArg (Sigma.mk μ₁) ((eF μ₁).injective (Subtype.ext h)),
      fun c ↦ let μ : S := ⟨hH.eigenvalues c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
        ⟨⟨μ, (eF μ).symm ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩⟩, by
          dsimp only [toIdx]; simp⟩⟩
  have he_eig : ∀ c : ι, (e.symm c).1.1 = hH.eigenvalues c := fun c ↦ by
    rw [← htoIdx (e.symm c)]; exact congrArg hH.eigenvalues (e.apply_symm_apply c)
  let w : ι → EuclideanSpace ℂ ι := fun c ↦ gOf (e.symm c).1 (e.symm c).2
  have hw_span : ∀ c : ι, (fun j ↦ w c j) ∈ Submodule.span ℂ (Set.range fun i : ι ↦
      (fun j : ι ↦ psiMat H (algMult H (hH.eigenvalues c : ℂ))
        (hH.eigenvalues c : ℂ) j i)) := fun c ↦ by
    simpa [w, (hdOf (e.symm c).1).trans (he_eig c)] using hgOf_span (e.symm c).1 (e.symm c).2
  have hw_eig : ∀ c : ι, H *ᵥ (fun j ↦ w c j) = (hH.eigenvalues c : ℂ) • (fun j ↦ w c j) :=
    fun c ↦ by
      have hm := hw_span c
      rwa [psiMat_col_span_eq_eigenspace hH c, LinearMap.mem_ker, Matrix.toLin'_apply,
        charMat_mulVec_eq_zero_iff] at hm
  have hw_orth : Orthonormal ℂ w := by
    refine ⟨fun c ↦ (hgOf_orth (e.symm c).1).1 (e.symm c).2, fun c₁ c₂ hne ↦ ?_⟩
    have hsymm : e.symm c₁ ≠ e.symm c₂ := fun h ↦ hne (e.symm.injective h)
    by_cases hμ : (e.symm c₁).1 = (e.symm c₂).1
    · rcases hp₁ : e.symm c₁ with ⟨μ₁, k₁⟩; rcases hp₂ : e.symm c₂ with ⟨μ₂, k₂⟩
      rw [hp₁, hp₂] at hμ hsymm; dsimp only at hμ; subst hμ
      change inner ℂ (gOf (e.symm c₁).1 (e.symm c₁).2) (gOf (e.symm c₂).1 (e.symm c₂).2) = 0
      rw [hp₁, hp₂]; exact (hgOf_orth μ₁).2 fun h ↦ hsymm (by subst h; rfl)
    · dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct, mul_comm] using hermitian_eigenvectors_orthogonal' hH
        (fun h ↦ hμ (Subtype.ext ((he_eig c₁).trans (h.trans (he_eig c₂).symm))))
        (hw_eig c₁) (hw_eig c₂)
  let Vmat : Matrix ι ι ℂ := fun j c ↦ w c j
  have hVunit : Vmat ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b
    rw [Matrix.mul_apply]; simp only [Matrix.star_apply, Matrix.one_apply]
    have hi : inner ℂ (w a) (w b) = ∑ j : ι, star (w a j) * w b j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    dsimp only [Vmat]; rw [← hi, orthonormal_iff_ite.mp hw_orth a b]
  refine ⟨⟨Vmat, hVunit⟩, hw_span, ?_⟩
  have hHV : H * Vmat = Vmat * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) := by
    ext j c; rw [Matrix.mul_apply, Matrix.mul_diagonal]; dsimp only [Vmat]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (hw_eig c) j
  calc H = H * (Vmat * star Vmat) := by rw [Matrix.mem_unitaryGroup_iff.mp hVunit, Matrix.mul_one]
    _ = (H * Vmat) * star Vmat := (Matrix.mul_assoc _ _ _).symm
    _ = Vmat * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) * star Vmat := by rw [hHV]

/-- Unitary matrices diagonalizing `H` with pairwise distinct eigenvalues differ by a phase
matrix `Matrix.diagonal φ`. -/
theorem unitary_diag_eq_mul_diagonal_of_pairwise_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hinj : Function.Injective hH.eigenvalues)
    (V : Matrix.unitaryGroup ι ℂ)
    (hV : H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
      star (V : Matrix ι ι ℂ)) :
    ∃ φ : ι → ℂ, (∀ d : ι, ‖φ d‖ = 1) ∧
      (V : Matrix ι ι ℂ) = (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal φ := by
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
  set W := star U * (V : Matrix ι ι ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hcomm : D * W = W * D := by
    have h1 : D * star U * (V : Matrix ι ι ℂ) = star U * H * (V : Matrix ι ι ℂ) := by
      rw [isHermitian_spectral_eq hH]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U), Unitary.coe_star_mul_self hH.eigenvectorUnitary,
        Matrix.one_mul]
    have h2 : star U * H * (V : Matrix ι ι ℂ) = star U * (V : Matrix ι ι ℂ) * D := by
      rw [hV]; simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self V, Matrix.mul_one]
    simpa only [W, Matrix.mul_assoc] using h1.trans h2
  have hdiagW : W = Matrix.diagonal (fun d ↦ W d d) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp only [Matrix.diagonal_apply, hab, ↓reduceIte]
      have he := congrFun (congrFun hcomm a) b
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      exact (mul_eq_zero.mp (show ((hH.eigenvalues a : ℂ) - (hH.eigenvalues b : ℂ)) * W a b = 0 by
        linear_combination he)).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast fun heq ↦ hab (hinj heq)))
  refine ⟨fun d ↦ W d d, fun d ↦ ?_, ?_⟩
  · have hW : star W * W = 1 := by
      calc star W * W = star (V : Matrix ι ι ℂ) * (U * star U) * (V : Matrix ι ι ℂ) := by
            simp only [W, star_mul, star_star, Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, Unitary.coe_star_mul_self V]
    have hdd := congrFun (congrFun hW d) d
    rw [hdiagW, Matrix.mul_apply] at hdd
    simp only [Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply_eq] at hdd
    have hsq : ‖W d d‖ ^ 2 = 1 := Complex.ofReal_injective (by
      simpa only [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow,
        Complex.ofReal_one] using (show star (W d d) * W d d = 1 by simpa using hdd))
    nlinarith [norm_nonneg (W d d)]
  · calc (V : Matrix ι ι ℂ) = (U * star U) * (V : Matrix ι ι ℂ) := by rw [hUU, Matrix.one_mul]
      _ = U * W := by simp only [W, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun d ↦ W d d) := by rw [← hdiagW]

/-- **Section 4.3, L940–944**: Phase relation $\mathbf{V} = \mathbf{U}\Phi$ for pairwise
distinct eigenvalues. -/
theorem exists_unitary_diag_eq_mul_diagonal_of_pairwise_distinct {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hinj : Function.Injective hH.eigenvalues) :
    ∃ (V : Matrix.unitaryGroup ι ℂ) (φ : ι → ℂ),
      (∀ d : ι, ‖φ d‖ = 1) ∧
      (∀ d : ι, (fun j ↦ (V : Matrix ι ι ℂ) j d) ∈
        Submodule.span ℂ (Set.range fun i : ι ↦
          (fun j : ι ↦ psiMat H 1 (hH.eigenvalues d : ℂ) j i))) ∧
      (V : Matrix ι ι ℂ) =
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal φ ∧
      H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
        star (V : Matrix ι ι ℂ) := by
  obtain ⟨V, hspan, hdiag⟩ := exists_unitary_diag_from_psiMat hH
  obtain ⟨φ, hφ, hVeq⟩ := unitary_diag_eq_mul_diagonal_of_pairwise_distinct hH hinj V hdiag
  refine ⟨V, φ, hφ, fun d ↦ ?_, hVeq, hdiag⟩
  simpa [(algMult_eigenvalue_eq_one_iff hH d).mpr fun c hc ↦ hinj hc] using hspan d

/-- **Section 4.3, L940–944 (sharp degenerate version)**: Any two unitary matrices diagonalizing a
Hermitian matrix `H` into `Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))` differ by right
multiplication by an eigenspace-block-diagonal unitary matrix `W` (vanishing whenever
`hH.eigenvalues a ≠ hH.eigenvalues b`). -/
theorem unitary_diag_eq_mul_block_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (V : Matrix.unitaryGroup ι ℂ)
    (hV : H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
      star (V : Matrix ι ι ℂ)) :
    ∃ W : Matrix.unitaryGroup ι ℂ,
      (∀ a b : ι, hH.eigenvalues a ≠ hH.eigenvalues b → (W : Matrix ι ι ℂ) a b = 0) ∧
      (V : Matrix ι ι ℂ) = (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ) := by
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
  set Wmat := star U * (V : Matrix ι ι ℂ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hWunit : Wmat ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc Wmat * star Wmat = star U * ((V : Matrix ι ι ℂ) * star (V : Matrix ι ι ℂ)) * U := by
          simp only [Wmat, star_mul, star_star, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mem_unitaryGroup_iff.mp V.2, Matrix.mul_one,
            Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2]
  have hcomm : D * Wmat = Wmat * D := by
    have h1 : D * star U * (V : Matrix ι ι ℂ) = star U * H * (V : Matrix ι ι ℂ) := by
      rw [isHermitian_spectral_eq hH]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U), Unitary.coe_star_mul_self hH.eigenvectorUnitary,
        Matrix.one_mul]
    have h2 : star U * H * (V : Matrix ι ι ℂ) = star U * (V : Matrix ι ι ℂ) * D := by
      rw [hV]; simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self V, Matrix.mul_one]
    simpa only [Wmat, Matrix.mul_assoc] using h1.trans h2
  refine ⟨⟨Wmat, hWunit⟩, fun a b hab ↦ ?_, ?_⟩
  · have he := congrFun (congrFun hcomm a) b
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    exact (mul_eq_zero.mp (show ((hH.eigenvalues a : ℂ) - (hH.eigenvalues b : ℂ)) * Wmat a b = 0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hab))
  · calc (V : Matrix ι ι ℂ) = (U * star U) * (V : Matrix ι ι ℂ) := by rw [hUU, Matrix.one_mul]
      _ = U * Wmat := by simp only [Wmat, Matrix.mul_assoc]

/-- **Section 4.3, L940–944 (sharp general existence)**: For any Hermitian matrix `H`, the
unitary matrix `V` constructed from orthonormalized reduced-complement columns satisfies
`V = U * W` for an eigenspace-block-diagonal unitary `W` (reducing to a diagonal phase matrix
when eigenvalues are pairwise distinct). -/
theorem exists_unitary_diag_eq_mul_block_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ (V W : Matrix.unitaryGroup ι ℂ),
      (∀ a b : ι, hH.eigenvalues a ≠ hH.eigenvalues b → (W : Matrix ι ι ℂ) a b = 0) ∧
      (∀ c : ι, (fun j ↦ (V : Matrix ι ι ℂ) j c) ∈
        Submodule.span ℂ (Set.range fun i : ι ↦
          (fun j : ι ↦ psiMat H (algMult H (hH.eigenvalues c : ℂ))
            (hH.eigenvalues c : ℂ) j i))) ∧
      (V : Matrix ι ι ℂ) =
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ) ∧
      H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
        star (V : Matrix ι ι ℂ) := by
  obtain ⟨V, hspan, hdiag⟩ := exists_unitary_diag_from_psiMat hH
  obtain ⟨W, hblock, hVeq⟩ := unitary_diag_eq_mul_block_diagonal hH V hdiag
  exact ⟨V, W, hblock, hspan, hVeq, hdiag⟩

/-- **Formalization note 5 counterexample (`main.tex:940–944`)**: For the $2 \times 2$ Hermitian
identity matrix $\mathbf{H} = \mathbf{I}_2$ ($\mu_{\mathbf{H}}(1) = 2 > 1$), both
$\mathbf{U} = \mathbf{I}_2$ and the swap unitary
$\mathbf{V} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ diagonalize
$\mathbf{H}$, yet $\mathbf{V} \ne \mathbf{U}\Phi$ for every diagonal matrix $\Phi$. -/
theorem unitary_diag_phase_matrix_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    ∃ (hH : H.IsHermitian) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      algMult H (1 : ℂ) = 2 ∧
      1 < algMult H (1 : ℂ) ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∧
      (V : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), 1; 1, 0] ∧
      H = (U : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
        star (U : Matrix (Fin 2) (Fin 2) ℂ) ∧
      H = (V : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
        star (V : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ ∃ φ : Fin 2 → ℂ,
        (V : Matrix (Fin 2) (Fin 2) ℂ) =
          (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal φ := by
  intro H
  have hH : H.IsHermitian := Matrix.isHermitian_one
  have heig : ∀ c : Fin 2, hH.eigenvalues c = 1 := by
    set U₀ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    have hdiag1 : Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) = 1 := by
      have h1 : star U₀ * H * U₀ = Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) := by
        conv_lhs => rw [isHermitian_spectral_eq hH]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U₀), Unitary.coe_star_mul_self hH.eigenvectorUnitary,
          Matrix.one_mul, Matrix.mul_one]
      have h2 : star U₀ * H * U₀ = 1 := by
        rw [show H = 1 from rfl, Matrix.mul_one, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
      exact h1.symm.trans h2
    intro c
    exact Complex.ofReal_injective (by simpa using congrFun (congrFun hdiag1 c) c)
  have hmult : algMult H (1 : ℂ) = 2 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, algMult_eq_card_eigenvalues hH 1]
    simp [heig]
  have hD : Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [heig]
  let Vmat : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  have hVunit : Vmat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Vmat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hH, 1, ⟨Vmat, hVunit⟩, hmult, by omega, rfl, rfl, ?_, ?_, ?_⟩
  · simp [H, hD]
  · simp only [H, hD, Matrix.mul_one]
    exact (Matrix.mem_unitaryGroup_iff.mp hVunit).symm
  · rintro ⟨φ, hφ⟩
    have h01 := congrFun (congrFun hφ 0) 1
    simp [Vmat] at h01

/-! ### Section 4.3, Theorem 3 (sharp version) and Formalization note 3 counterexample -/

/-- **Section 4.3, Theorem 3 (`main.tex:928–937`, sharp version)**. -/
theorem theorem3_degenerate_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : ι)
    (hmult : 1 < algMult H (hH.eigenvalues d : ℂ)) :
    let s : ℕ := algMult H (hH.eigenvalues d : ℂ)
    let H' : Matrix ι ι ℂ := Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ))
    let lam : ℂ := (hH.eigenvalues d : ℂ)
    ((∀ a b : ι, psiMat H' s lam a b ≠ 0 ↔ a = b ∧ hH.eigenvalues b = hH.eigenvalues d) ∧
      (Finset.univ.filter fun p : ι × ι ↦ psiMat H' s lam p.1 p.2 ≠ 0).card = s ∧
      (∀ b : ι, H' *ᵥ (fun a ↦ psiMat H' s lam a b) = lam • (fun a ↦ psiMat H' s lam a b))) ∧
    (psiMat H 1 lam = 0 ∧
      (∀ i : ι, H *ᵥ (fun j ↦ psiMat H s lam j i) = lam • (fun j ↦ psiMat H s lam j i)) ∧
      (psiMat H s lam).rank = s ∧
      Submodule.span ℂ (Set.range fun i : ι ↦ (fun j : ι ↦ psiMat H s lam j i)) =
        LinearMap.ker (Matrix.toLin' (charMat H lam)) ∧
      (∃ K : Fin s ↪ ι,
        LinearIndependent ℂ (fun k : Fin s ↦ (fun j : ι ↦ psiMat H s lam j (K k))) ∧
        Submodule.span ℂ (Set.range fun k : Fin s ↦ (fun j : ι ↦ psiMat H s lam j (K k))) =
          LinearMap.ker (Matrix.toLin' (charMat H lam)))) ∧
    ((∀ b : ι, hH.eigenvalues b ≠ hH.eigenvalues d → ∀ i k : ι,
        ∑ j : ι,
          star (psiMat H (algMult H (hH.eigenvalues b : ℂ)) (hH.eigenvalues b : ℂ) j i) *
            psiMat H s lam j k = 0) ∧
      ∃ V : Matrix.unitaryGroup ι ℂ,
        (∀ c : ι, (fun j ↦ (V : Matrix ι ι ℂ) j c) ∈
          Submodule.span ℂ (Set.range fun i : ι ↦
            (fun j : ι ↦ psiMat H (algMult H (hH.eigenvalues c : ℂ))
              (hH.eigenvalues c : ℂ) j i))) ∧
        H = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun c ↦ (hH.eigenvalues c : ℂ)) *
          star (V : Matrix ι ι ℂ)) := by
  intro s H' lam
  refine ⟨⟨fun a b ↦ psiMat_diagonal_eigenvalues_ne_zero_iff hH d a b,
      card_psiMat_diagonal_eigenvalues_ne_zero hH d, fun b ↦ ?_⟩,
    ⟨psiMat_one_eq_zero_of_one_lt_algMult hH d hmult,
      fun i ↦ mulVec_psiMat_col hH (hH.eigenvalues d) i, psiMat_rank_eq_algMult hH d,
      psiMat_col_span_eq_eigenspace hH d, exists_linearIndependent_psiMat_cols hH d⟩,
    ⟨fun b hbd i k ↦ psiMat_cols_orthogonal_of_ne hH hbd i k, exists_unitary_diag_from_psiMat hH⟩⟩
  ext a; simp only [H', Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  change (hH.eigenvalues a : ℂ) * psiMat H' s lam a b = lam * psiMat H' s lam a b
  rw [psiMat_diagonal_eigenvalues_apply hH d a b]; split_ifs with h <;> [rw [h.1, h.2]; simp]

/-- **Formalization note 3 counterexample (`main.tex:848, 867, 890` Eq. `\label{psi 3}`)**:
On $\mathrm{diag}(1, 1, 1, -1)$ ($\mu(1) = 3$), $\psi_0^0(3, 1) = 2 \ne 4$ and squared norm is
$4 \ne 16$. -/
theorem theorem3_spurious_factorial_counterexample :
    let H : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![(1 : ℂ), 1, 1, -1]
    H.IsHermitian ∧ algMult H (1 : ℂ) = 3 ∧ psiMat H 3 (1 : ℂ) 0 0 = 2 ∧
    psiMat H 3 (1 : ℂ) 0 0 ≠ (((3 - 1).factorial : ℂ) * 2) ∧
    ∑ j : Fin 4, star (psiMat H 3 (1 : ℂ) j 0) * psiMat H 3 (1 : ℂ) j 0 = 4 ∧
    ∑ j : Fin 4, star (psiMat H 3 (1 : ℂ) j 0) * psiMat H 3 (1 : ℂ) j 0 ≠ 16 := by
  intro H
  have hH : H.IsHermitian := by ext a b; fin_cases a <;> fin_cases b <;> simp [H]
  have hmult : algMult H (1 : ℂ) = 3 := by
    rw [show H = Matrix.diagonal (fun c ↦ ((![(1 : ℝ), 1, 1, -1] c : ℝ) : ℂ)) by
        ext a b; fin_cases a <;> fin_cases b <;> simp [H],
      show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl,
      card_filter_eq_fin ![(1 : ℝ), 1, 1, -1] 1 {0, 1, 2} fun c ↦ by fin_cases c <;> norm_num]
    rfl
  have hpsi : ∀ j : Fin 4, psiMat H 3 (1 : ℂ) j 0 = if j = 0 then 2 else 0 := fun j ↦ by
    rw [psiMat_apply, show H = Matrix.diagonal ![(1 : ℂ), 1, 1, -1] from rfl, charMat_diagonal,
      reducedComplement_diagonal, show (Finset.univ : Finset (Fin 4)) \
        (Finset.univ : Finset (Fin 1)).image ![0] = {1, 2, 3} by decide,
      show genKronecker ![j] ![0] = if j = 0 then 1 else 0 by simp,
      show Fintype.card (Fin 4) - 3 = 1 by decide,
      show ({1, 2, 3} : Finset (Fin 4)).powersetCard 1 = {{1}, {2}, {3}} by decide]
    fin_cases j <;> simp; norm_num
  have h00 : psiMat H 3 (1 : ℂ) 0 0 = 2 := by simp [hpsi 0]
  have hnorm : ∑ j : Fin 4, star (psiMat H 3 (1 : ℂ) j 0) * psiMat H 3 (1 : ℂ) j 0 = 4 := by
    simp [hpsi, map_ofNat]; norm_num
  exact ⟨hH, hmult, h00, by rw [h00]; norm_num, hnorm, by rw [hnorm]; norm_num⟩

end

end Papers.arxiv_2406_16340
