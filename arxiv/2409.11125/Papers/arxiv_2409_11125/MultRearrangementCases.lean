module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.ComplexLimits

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Multiplicity Rearrangement Special Cases (`arXiv:2409.11125`, Section 3.2)

Formalization of Corollary 3.6, Proposition 3.8, Proposition 3.9, and Remark 3.10 from Section 3
of Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`),
inside `namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `cor_simple_eigenvalues_simultaneously_diagonalizable` (Corollary `\label{cor:A,L simple eigs}`)
* `prop_multRearrangement_real` (Proposition `\label{prop:M(A,L)real}`)
* `prop_multRearrangement_stochastic` (Proposition `\label{prop:(A,L)stoc}`)
* `thm_leftMultRearrangement_complex`, `prop_leftMultRearrangement_stochastic`
  (Remark `\label{rem:left eigenspaces}`)

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2409_11125

/-! ### 1. Simple Eigenvalues and Simultaneous Diagonalizability -/

section SimpleEigenvalues

private lemma eq_zero_of_iSupIndep_sum_eq_zero {ι : Type*} [Fintype ι]
    {M : Type*} [AddCommGroup M] [Module ℂ M] {S : ι → Submodule ℂ M}
    (hind : iSupIndep S) {f : ι → M} (hf_mem : ∀ i, f i ∈ S i)
    (hsum : ∑ i : ι, f i = 0) (i₀ : ι) : f i₀ = 0 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  rw [hsum] at hsplit
  have heq_neg : f i₀ = - ∑ i ∈ Finset.univ.erase i₀, f i := eq_neg_of_add_eq_zero_left hsplit
  have hsum_mem : (∑ i ∈ Finset.univ.erase i₀, f i) ∈ ⨆ (i : ι) (_ : i ≠ i₀), S i := by
    have hgen : ∀ s : Finset ι, (∀ i ∈ s, i ≠ i₀) →
        (∑ i ∈ s, f i) ∈ ⨆ (i : ι) (_ : i ≠ i₀), S i := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact Submodule.add_mem _
          (le_iSup₂ (f := fun (i : ι) (_ : i ≠ i₀) ↦ S i) a (hs a (Finset.mem_insert_self a s))
            (hf_mem a))
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    exact hgen (Finset.univ.erase i₀) fun i hi ↦ (Finset.mem_erase.mp hi).1
  have hmem_sup : f i₀ ∈ ⨆ (i : ι) (_ : i ≠ i₀), S i := heq_neg ▸ Submodule.neg_mem _ hsum_mem
  exact Submodule.disjoint_def.mp (hind i₀) (f i₀) (hf_mem i₀) hmem_sup

/-- Corollary `\label{cor:A,L simple eigs}`: if `A : Matrix (Fin n) (Fin n) ℂ` is nonsingular
(`IsUnit A`) and `L ∈ complexRootLimits A`:
1. If `L` has only simple eigenvalues, then `rightGenEigenspace λ A` equals
   `⨆ (ν : nonzeroSpectrum L) (_ : M ⟨λ, hλ⟩ ν ≠ 0), rightGenEigenspace ν.1 L`
   for every `λ ∈ nonzeroSpectrum A`.
2. If `A` has only simple eigenvalues, then `rightGenEigenspace ν L` equals
   `⨆ (λ : nonzeroSpectrum A) (_ : M λ ⟨ν, hν⟩ ≠ 0), rightGenEigenspace λ.1 A`
   for every `ν ∈ nonzeroSpectrum L`.
If either (1) or (2) holds, there exists an invertible matrix `Z` such that `Z⁻¹ * A * Z` and
`Z⁻¹ * L * Z` are both diagonal (`IsDiag`), i.e., `A` and `L` are simultaneously diagonalizable. -/
theorem cor_simple_eigenvalues_simultaneously_diagonalizable {n : ℕ}
    {A L : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (hL : L ∈ complexRootLimits A) :
    let M := multRearrangement A L
    ((∀ nu ∈ nonzeroSpectrum L, algMult nu L = 1) →
      ∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A),
        rightGenEigenspace lam A =
          ⨆ (ν : nonzeroSpectrum L) (_ : M ⟨lam, hlam⟩ ν ≠ 0), rightGenEigenspace ν.1 L) ∧
    ((∀ lam ∈ nonzeroSpectrum A, algMult lam A = 1) →
      ∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L),
        rightGenEigenspace nu L =
          ⨆ (lam : nonzeroSpectrum A) (_ : M lam ⟨nu, hnu⟩ ≠ 0), rightGenEigenspace lam.1 A) ∧
    (((∀ nu ∈ nonzeroSpectrum L, algMult nu L = 1) ∨
        (∀ lam ∈ nonzeroSpectrum A, algMult lam A = 1)) →
      ∃ Z : Matrix (Fin n) (Fin n) ℂ,
        IsUnit Z ∧ Matrix.IsDiag (Z⁻¹ * A * Z) ∧ Matrix.IsDiag (Z⁻¹ * L * Z)) := by
  classical
  intro M
  obtain ⟨h1, h2, h3, h4⟩ := thm_multRearrangement_complex hL
  refine ⟨fun hL_simp lam hlam ↦ (h3 lam hlam).2 fun ν hM0 ↦ ?_,
    fun hA_simp nu hnu ↦ (h4 nu hnu).2 fun lam hM0 ↦ ?_, fun hor ↦ ?_⟩
  · have hle := genEigenspaceInterDim_le_algMult_right A L lam ν.1
    have hsimp := hL_simp ν.1 ν.2
    have hpos : 0 < M ⟨lam, hlam⟩ ν := Nat.pos_of_ne_zero hM0
    dsimp only [M, multRearrangement_apply] at hpos ⊢; omega
  · have hle := genEigenspaceInterDim_le_algMult_left A L lam.1 nu
    have hsimp := hA_simp lam.1 lam.2
    have hpos : 0 < M lam ⟨nu, hnu⟩ := Nat.pos_of_ne_zero hM0
    dsimp only [M, multRearrangement_apply] at hpos ⊢; omega
  · have hM_le1 : ∀ (lam : nonzeroSpectrum A) (nu : nonzeroSpectrum L), M lam nu ≤ 1 := by
      intro lam nu
      rcases hor with hL_simp | hA_simp
      · exact (genEigenspaceInterDim_le_algMult_right A L lam.1 nu.1).trans_eq (hL_simp nu.1 nu.2)
      · exact (genEigenspaceInterDim_le_algMult_left A L lam.1 nu.1).trans_eq (hA_simp lam.1 lam.2)
    have hnot0 : (0 : ℂ) ∉ A.charpoly.roots.toFinset := by
      intro h0
      have hisr := (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp
        (Multiset.mem_toFinset.mp h0)
      rw [Polynomial.IsRoot, charpoly_eval_zero_eq_det_neg, Matrix.det_neg] at hisr
      have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet.ne_zero hisr
    have hsumA : ∑ lam : nonzeroSpectrum A, algMult lam.1 A = n := by
      have herase : nonzeroSpectrum A = A.charpoly.roots.toFinset.erase 0 := rfl
      rw [Finset.sum_coe_sort (nonzeroSpectrum A) (fun lam ↦ algMult lam A), herase,
        Finset.erase_eq_of_notMem hnot0, sum_algMult_eq_card, Fintype.card_fin]
    have hsumM : ∑ p : nonzeroSpectrum A × nonzeroSpectrum L, M p.1 p.2 = n := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ lam : nonzeroSpectrum A,
          (∑ nu : nonzeroSpectrum L, M lam nu) = algMult lam.1 A :=
        fun lam ↦ (h1 lam.1 lam.2).2
      simp_rw [hrow]; exact hsumA
    let P := {p : nonzeroSpectrum A × nonzeroSpectrum L // multRearrangement A L p.1 p.2 = 1}
    have hcardP : Fintype.card P = n := by
      rw [Fintype.card_subtype]
      have hsum_ite : ∑ p : nonzeroSpectrum A × nonzeroSpectrum L, multRearrangement A L p.1 p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : nonzeroSpectrum A × nonzeroSpectrum L ↦
            multRearrangement A L p.1 p.2 = 1), 1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hle : multRearrangement A L p.1 p.2 ≤ 1 := hM_le1 p.1 p.2
        interval_cases hval : multRearrangement A L p.1 p.2 <;> simp
      calc (Finset.univ.filter fun p : nonzeroSpectrum A × nonzeroSpectrum L ↦
              multRearrangement A L p.1 p.2 = 1).card =
            ∑ p ∈ Finset.univ.filter (fun p : nonzeroSpectrum A × nonzeroSpectrum L ↦
              multRearrangement A L p.1 p.2 = 1), 1 := by simp
        _ = ∑ p : nonzeroSpectrum A × nonzeroSpectrum L, multRearrangement A L p.1 p.2 :=
            hsum_ite.symm
        _ = n := hsumM
    let eP : Fin n ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
    have hW_prop : ∀ p : P,
        ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = p.1.1.1 • v ∧ L *ᵥ v = p.1.2.1 • v := by
      intro p
      let Wp := rightGenEigenspace p.1.1.1 A ⊓ rightGenEigenspace p.1.2.1 L
      have hdim1 : Module.finrank ℂ Wp = 1 := p.2
      have hnt : Nontrivial Wp := Module.nontrivial_of_finrank_eq_succ hdim1
      obtain ⟨⟨v, hv⟩, hv_ne_sub⟩ := exists_ne (0 : Wp)
      have hv_ne : v ≠ 0 := fun h0 ↦ hv_ne_sub (Subtype.ext h0)
      have hcommL := commute_of_mem_complexRootLimits hL
      have hAv_mem : A *ᵥ v ∈ Wp :=
        ⟨mapsTo_rightGenEigenspace_of_commute (Commute.refl A) p.1.1.1 v hv.1,
         mapsTo_rightGenEigenspace_of_commute hcommL.symm p.1.2.1 v hv.2⟩
      have hLv_mem : L *ᵥ v ∈ Wp :=
        ⟨mapsTo_rightGenEigenspace_of_commute hcommL p.1.1.1 v hv.1,
         mapsTo_rightGenEigenspace_of_commute (Commute.refl L) p.1.2.1 v hv.2⟩
      have hex_c : ∀ w ∈ Wp, ∃ c : ℂ, w = c • v := fun w hw ↦ by
        rw [finrank_eq_one_iff_of_ne_zero' (⟨v, hv⟩ : Wp) hv_ne_sub] at hdim1
        obtain ⟨c, hc⟩ := hdim1 ⟨w, hw⟩
        exact ⟨c, congrArg Subtype.val hc.symm⟩
      obtain ⟨cA, hcA⟩ := hex_c (A *ᵥ v) hAv_mem
      obtain ⟨cL, hcL⟩ := hex_c (L *ᵥ v) hLv_mem
      have hcA_eq : cA = p.1.1.1 := by
        have hmemA : v ∈ rightGenEigenspace cA A := mem_rightGenEigenspace_of_mulVec_eq_smul hcA
        by_contra hne
        exact hv_ne ((Submodule.disjoint_def.mp
          (Module.End.disjoint_genEigenspace A.mulVecLin hne ⊤ ⊤)) v hmemA hv.1)
      have hcL_eq : cL = p.1.2.1 := by
        have hmemL : v ∈ rightGenEigenspace cL L := mem_rightGenEigenspace_of_mulVec_eq_smul hcL
        by_contra hne
        exact hv_ne ((Submodule.disjoint_def.mp
          (Module.End.disjoint_genEigenspace L.mulVecLin hne ⊤ ⊤)) v hmemL hv.2)
      exact ⟨v, hv_ne, hcA_eq ▸ hcA, hcL_eq ▸ hcL⟩
    choose vec hvec_ne hvec_A hvec_L using hW_prop
    let Z : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ vec (eP j) i
    have hZ_linind : LinearIndependent ℂ (fun j : Fin n ↦ vec (eP j)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hindA := (Module.End.independent_maxGenEigenspace A.mulVecLin).comp
        (Subtype.val_injective (p := (· ∈ nonzeroSpectrum A)))
      have hindL := (Module.End.independent_maxGenEigenspace L.mulVecLin).comp
        (Subtype.val_injective (p := (· ∈ nonzeroSpectrum L)))
      have hvec_mem : ∀ p : P,
          vec p ∈ rightGenEigenspace p.1.1.1 A ⊓ rightGenEigenspace p.1.2.1 L :=
        fun p ↦ ⟨mem_rightGenEigenspace_of_mulVec_eq_smul (hvec_A p),
          mem_rightGenEigenspace_of_mulVec_eq_smul (hvec_L p)⟩
      have hsum_lam : ∀ lam : nonzeroSpectrum A,
          (∑ q ∈ Finset.univ.filter (fun q : P ↦ q.1.1 = lam), c (eP.symm q) • vec q) = 0 := by
        let f : nonzeroSpectrum A → Fin n → ℂ := fun lam ↦
          ∑ q ∈ Finset.univ.filter (fun q : P ↦ q.1.1 = lam), c (eP.symm q) • vec q
        have hf_mem : ∀ lam : nonzeroSpectrum A, f lam ∈ rightGenEigenspace lam.1 A := fun lam ↦
          sum_mem fun q hq ↦ (Finset.mem_filter.mp hq).2 ▸ Submodule.smul_mem _ _ (hvec_mem q).1
        have hf_sum : ∑ lam : nonzeroSpectrum A, f lam = 0 := by
          dsimp only [f]
          rw [Finset.sum_fiberwise Finset.univ (fun q : P ↦ q.1.1) (fun q ↦ c (eP.symm q) • vec q),
            ← eP.sum_comp]
          simpa only [Equiv.symm_apply_apply] using hc
        exact eq_zero_of_iSupIndep_sum_eq_zero hindA hf_mem hf_sum
      intro j
      let p := eP j
      let g : nonzeroSpectrum L → Fin n → ℂ := fun nu ↦
        ∑ q ∈ Finset.univ.filter (fun q : P ↦ q.1.1 = p.1.1 ∧ q.1.2 = nu), c (eP.symm q) • vec q
      have hg_mem : ∀ nu : nonzeroSpectrum L, g nu ∈ rightGenEigenspace nu.1 L := fun nu ↦
        sum_mem fun q hq ↦ (Finset.mem_filter.mp hq).2.2 ▸ Submodule.smul_mem _ _ (hvec_mem q).2
      have hg_sum : ∑ nu : nonzeroSpectrum L, g nu = 0 := by
        dsimp only [g]
        have hpart : ∑ nu : nonzeroSpectrum L,
            ∑ q ∈ Finset.univ.filter (fun q : P ↦ q.1.1 = p.1.1 ∧ q.1.2 = nu),
              c (eP.symm q) • vec q =
            ∑ q ∈ Finset.univ.filter (fun q : P ↦ q.1.1 = p.1.1), c (eP.symm q) • vec q := by
          have hfib := Finset.sum_fiberwise (Finset.univ.filter (fun q : P ↦ q.1.1 = p.1.1))
            (fun q : P ↦ q.1.2) (fun q ↦ c (eP.symm q) • vec q)
          rw [← hfib]; refine Finset.sum_congr rfl fun nu _ ↦ ?_; congr 1; ext q; simp [and_comm]
        rw [hpart, hsum_lam p.1.1]
      have hnu0 : g p.1.2 = 0 := eq_zero_of_iSupIndep_sum_eq_zero hindL hg_mem hg_sum p.1.2
      dsimp only [g] at hnu0
      have huniq_p : Finset.univ.filter (fun q : P ↦ q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2), fun h ↦ ⟨congrArg (fun x : P ↦ x.1.1) h,
          congrArg (fun x : P ↦ x.1.2) h⟩⟩
      rw [huniq_p, Finset.sum_singleton] at hnu0
      have hcj := smul_eq_zero.mp hnu0 |>.resolve_right (hvec_ne p)
      simpa only [p, Equiv.symm_apply_apply] using hcj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, isUnit_one, fun i _ _ ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let bZ : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank hZ_linind (by simp)
    have hZ_eq : Z = (Pi.basisFun ℂ (Fin n)).toMatrix bZ := by
      ext i j; simp [Z, Module.Basis.toMatrix_apply, bZ]
    have hZ : IsUnit Z := hZ_eq ▸ isUnit_iff_exists_inv.mpr
      ⟨bZ.toMatrix (Pi.basisFun ℂ (Fin n)), Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
    have hAZ : Z⁻¹ * A * Z = Matrix.diagonal (fun j : Fin n ↦ (eP j).1.1.1) := by
      have hmul : A * Z = Z * Matrix.diagonal (fun j : Fin n ↦ (eP j).1.1.1) := by
        ext i j; simp only [Matrix.mul_apply, Z, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hAi := congrFun (hvec_A (eP j)) i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hAi
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet,
        Matrix.one_mul]
    have hLZ : Z⁻¹ * L * Z = Matrix.diagonal (fun j : Fin n ↦ (eP j).1.2.1) := by
      have hmul : L * Z = Z * Matrix.diagonal (fun j : Fin n ↦ (eP j).1.2.1) := by
        ext i j; simp only [Matrix.mul_apply, Z, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hLi := congrFun (hvec_L (eP j)) i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hLi
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet,
        Matrix.one_mul]
    exact ⟨Z, hZ, hAZ ▸ Matrix.isDiag_diagonal _, hLZ ▸ Matrix.isDiag_diagonal _⟩

end SimpleEigenvalues

/-! ### 2. Real Matrices and Parity Constraints -/

section RealMatrices

private lemma star_mem_nonzeroSpectrum_ofReal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    (hz : z ∈ nonzeroSpectrum (R.map Complex.ofReal)) :
    star z ∈ nonzeroSpectrum (R.map Complex.ofReal) := by
  obtain ⟨hne0, hisr⟩ := mem_nonzeroSpectrum.mp hz
  refine mem_nonzeroSpectrum.mpr ⟨star_ne_zero.mpr hne0, ?_⟩
  rw [← algMult_pos_iff] at hisr ⊢
  have hdiag : genEigenspaceInterDim (R.map Complex.ofReal) (R.map Complex.ofReal) z z =
      algMult z (R.map Complex.ofReal) := by
    rw [genEigenspaceInterDim_def, inf_idem, finrank_rightGenEigenspace_eq_algMult]
  have hle := genEigenspaceInterDim_le_algMult_left
    (R.map Complex.ofReal) (R.map Complex.ofReal) (star z) (star z)
  rw [← genEigenspaceInterDim_conj_ofReal R R z z, hdiag] at hle
  exact lt_of_lt_of_le hisr hle

private lemma even_card_of_count_star_eq (S : Multiset ℂ)
    (hconj : ∀ z : ℂ, S.count (star z) = S.count z)
    (hno_fixed : ∀ z ∈ S, star z ≠ z) : Even S.card := by
  generalize hk : S.card = k
  induction k using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hS0 : S = 0
    · subst hS0; exact ⟨0, hk.symm⟩
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS0
      have hne : star z ≠ z := hno_fixed z hz
      have hstar_mem : star z ∈ S := Multiset.count_pos.mp
        (by rw [hconj z]; exact Multiset.count_pos.mpr hz)
      let S₁ := S.erase z
      have hstar_mem₁ : star z ∈ S₁ := (Multiset.mem_erase_of_ne hne).mpr hstar_mem
      let S₂ := S₁.erase (star z)
      have hcard₁ : S.card = S₁.card + 1 :=
        (Multiset.card_erase_add_one hz : S₁.card + 1 = S.card).symm
      have hcard₂ : S₁.card = S₂.card + 1 :=
        (Multiset.card_erase_add_one hstar_mem₁ : S₂.card + 1 = S₁.card).symm
      have hconj₂ : ∀ w : ℂ, S₂.count (star w) = S₂.count w := fun w ↦ by
        dsimp only [S₂, S₁]
        by_cases hw1 : star w = star z
        · have hw1' : w = z := star_injective hw1
          have hw2 : star w ≠ z := by rw [hw1]; exact hne
          have hw2' : w ≠ star z := by rw [hw1']; exact hne.symm
          rw [hw1, Multiset.count_erase_self, Multiset.count_erase_of_ne hne,
            hw1', Multiset.count_erase_of_ne hne.symm, Multiset.count_erase_self, hconj z]
        · by_cases hw2 : star w = z
          · have hw2' : w = star z := by rw [← hw2, star_star]
            have hw1' : w ≠ z := by rw [hw2']; exact hne
            rw [Multiset.count_erase_of_ne hw1, hw2, Multiset.count_erase_self,
              hw2', Multiset.count_erase_self, Multiset.count_erase_of_ne hne, hconj z]
          · have hw1' : w ≠ z := fun h ↦ hw1 (congrArg star h)
            have hw2' : w ≠ star z := fun h ↦ hw2 (by rw [h, star_star])
            rw [Multiset.count_erase_of_ne hw1, Multiset.count_erase_of_ne hw2,
              Multiset.count_erase_of_ne hw2', Multiset.count_erase_of_ne hw1', hconj w]
      have hev₂ : Even S₂.card := ih S₂.card (by omega) S₂ hconj₂
        (fun w hw ↦ hno_fixed w (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw))) rfl
      rw [← hk, hcard₁, hcard₂]; exact hev₂.add even_two

private lemma even_countP_of_count_star_eq (R : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P]
    (hconj : ∀ z : ℂ, R.count (star z) = R.count z)
    (hP_star : ∀ z : ℂ, P (star z) ↔ P z)
    (hno_fixed : ∀ z ∈ R, P z → star z ≠ z) : Even (R.countP P) := by
  rw [Multiset.countP_eq_card_filter]
  refine even_card_of_count_star_eq (R.filter P) (fun z ↦ ?_) (fun z hz ↦ ?_)
  · simp only [Multiset.count_filter, hconj z, hP_star z]
  · obtain ⟨hzR, hPz⟩ := Multiset.mem_filter.mp hz; exact hno_fixed z hzR hPz

private lemma real_root_parity_at_pm_one {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    {c : ℕ → ℕ} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (_hc : Tendsto c atTop atTop) (_hc1 : ∀ i, 1 ≤ c i)
    (hpow : ∀ i, (B i) ^ (c i) = A) (hlim : Tendsto B atTop (𝓝 L))
    {lam₀ : ℝ} (hlam₀ : (lam₀ : ℂ) ∈ nonzeroSpectrum (A.map Complex.ofReal))
    {nu₀ : ℂ} (hnu₀_pm : nu₀ = 1 ∨ nu₀ = -1)
    (hnu₀ : nu₀ ∈ nonzeroSpectrum (L.map Complex.ofReal))
    (hparity : ∃ᶠ i in atTop, ∀ z : ℂ, z ^ (c i) = (lam₀ : ℂ) →
      z ∈ Metric.ball nu₀ (1 / 4) → star z ≠ z) :
    Even (multRearrangement (A.map Complex.ofReal) (L.map Complex.ofReal)
      ⟨(lam₀ : ℂ), hlam₀⟩ ⟨nu₀, hnu₀⟩) := by
  classical
  let A_ℂ := A.map Complex.ofReal
  let L_ℂ := L.map Complex.ofReal
  let B_ℂ : ℕ → Matrix (Fin n) (Fin n) ℂ := fun i ↦ (B i).map Complex.ofReal
  have hpow_ℂ : ∀ i, (B_ℂ i) ^ (c i) = A_ℂ := fun i ↦ by
    dsimp only [B_ℂ, A_ℂ]
    exact (map_pow (RingHom.mapMatrix (m := Fin n) Complex.ofRealHom) (B i) (c i)).symm.trans
      (congrArg (·.map Complex.ofReal) (hpow i))
  have hlim_ℂ : Tendsto B_ℂ atTop (𝓝 L_ℂ) :=
    (continuous_id.matrix_map Complex.continuous_ofReal).continuousAt.tendsto.comp hlim
  let W := rightGenEigenspace (lam₀ : ℂ) A_ℂ
  let d := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  have hAW : ∀ w ∈ W, A_ℂ.mulVecLin w ∈ W :=
    mapsTo_rightGenEigenspace_of_commute (Commute.refl A_ℂ) (lam₀ : ℂ)
  have hBW : ∀ i, ∀ w ∈ W, (B_ℂ i).mulVecLin w ∈ W := fun i ↦
    mapsTo_rightGenEigenspace_of_commute (hpow_ℂ i ▸ Commute.self_pow (B_ℂ i) (c i)) (lam₀ : ℂ)
  obtain ⟨hLW, hcoeff⟩ := Module.End.tendsto_restrict_charpoly_coeff hlim_ℂ hBW
  let A_W : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (A_ℂ.mulVecLin.restrict hAW)
  let B_W : ℕ → Matrix (Fin d) (Fin d) ℂ := fun i ↦
    LinearMap.toMatrix b b ((B_ℂ i).mulVecLin.restrict (hBW i))
  let L_W : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (L_ℂ.mulVecLin.restrict hLW)
  have hBW_pow : ∀ i, (B_W i) ^ (c i) = A_W := fun i ↦
    toMatrix_restrict_pow_eq b (hBW i) hAW (c i) (hpow_ℂ i)
  have hAW_root : ∀ z ∈ A_W.charpoly.roots, z = (lam₀ : ℂ) := fun z hz ↦ by
    have hpos : 0 < A_W.charpoly.roots.count z := Multiset.count_pos.mpr hz
    rw [toMatrix_restrict_roots_count b hAW z, genEigenspaceInterDim_def] at hpos
    by_contra hne
    have hbot : rightGenEigenspace (lam₀ : ℂ) A_ℂ ⊓ rightGenEigenspace z A_ℂ = ⊥ :=
      eq_bot_iff.mpr fun v hv ↦
        (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace A_ℂ.mulVecLin hne ⊤ ⊤))
          v hv.2 hv.1
    rw [hbot, finrank_bot] at hpos; omega
  have hBW_pow_root : ∀ (i : ℕ) (z : ℂ), z ∈ (B_W i).charpoly.roots → z ^ (c i) = (lam₀ : ℂ) := by
    intro i z hz
    obtain ⟨v, hv_ne, hv_pow⟩ := mulVec_pow_of_isRoot_charpoly (B_W i)
      ((Polynomial.mem_roots (Matrix.charpoly_monic (B_W i)).ne_zero).mp hz)
    have hpow_c := hv_pow (c i); rw [hBW_pow i] at hpow_c
    have heigA : A_W.charpoly.IsRoot (z ^ (c i)) := by
      rw [← Matrix.charpoly_mulVecLin]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly A_W.mulVecLin (z ^ (c i))).mp
        (Module.End.hasEigenvalue_of_hasEigenvector (x := v)
          ⟨Module.End.mem_eigenspace_iff.mpr hpow_c, hv_ne⟩)
    exact hAW_root (z ^ (c i))
      ((Polynomial.mem_roots (Matrix.charpoly_monic A_W).ne_zero).mpr heigA)
  have hBW_coeff : ∀ k : ℕ,
      Tendsto (fun i ↦ (B_W i).charpoly.coeff k) atTop (𝓝 (L_W.charpoly.coeff k)) := by
    intro k
    have h1 : ∀ i, (B_W i).charpoly = ((B_ℂ i).mulVecLin.restrict (hBW i)).charpoly :=
      fun i ↦ LinearMap.charpoly_toMatrix _ b
    have h2 : L_W.charpoly = (L_ℂ.mulVecLin.restrict hLW).charpoly :=
      LinearMap.charpoly_toMatrix _ b
    simp_rw [h1, h2]
    exact hcoeff k
  obtain ⟨r_ball, hr_ball, hr_le, _, _, hev_all_cnt⟩ :=
    eventually_ball_roots_count_eq hlam₀ hBW_coeff
      (toMatrix_restrict_roots_count b hLW) (by norm_num : (0 : ℝ) < 1 / 4)
  have hev_nu₀ : ∀ᶠ i in atTop,
      Multiset.countP (· ∈ Metric.ball nu₀ r_ball) (B_W i).charpoly.roots =
        multRearrangement A_ℂ L_ℂ ⟨(lam₀ : ℂ), hlam₀⟩ ⟨nu₀, hnu₀⟩ := by
    filter_upwards [hev_all_cnt] with i hi; exact hi ⟨nu₀, hnu₀⟩ (Classical.decPred _)
  obtain ⟨i₀, hi₀_cnt, hi₀_par⟩ := (hev_nu₀.and_frequently hparity).exists
  rw [← hi₀_cnt]
  refine even_countP_of_count_star_eq (B_W i₀).charpoly.roots (· ∈ Metric.ball nu₀ r_ball)
    (fun z ↦ ?_) (fun z ↦ ?_) (fun z hz hball ↦ ?_)
  · rw [toMatrix_restrict_roots_count b (hBW i₀) (star z),
      toMatrix_restrict_roots_count b (hBW i₀) z]
    have hconj := genEigenspaceInterDim_conj_ofReal A (B i₀) (lam₀ : ℂ) z
    have hstar_lam : star (lam₀ : ℂ) = (lam₀ : ℂ) := Complex.conj_ofReal lam₀
    rw [hstar_lam] at hconj; exact hconj.symm
  · have hstar_nu : star nu₀ = nu₀ := by rcases hnu₀_pm with rfl | rfl <;> simp
    simp only [Metric.mem_ball, dist_eq_norm]
    have hnorm_eq : ‖star z - nu₀‖ = ‖z - nu₀‖ := by
      calc ‖star z - nu₀‖ = ‖star z - star nu₀‖ := by rw [hstar_nu]
        _ = ‖star (z - nu₀)‖ := by rw [← star_sub]
        _ = ‖z - nu₀‖ := norm_star _
    rw [hnorm_eq]
  · exact hi₀_par z (hBW_pow_root i₀ z hz) (Metric.ball_subset_ball hr_le hball)

/-- Proposition `\label{prop:M(A,L)real}`: conjugate symmetry and parity properties of
`M = multRearrangement (A.map Complex.ofReal) (L.map Complex.ofReal)`
for real matrices `A, L : Matrix (Fin n) (Fin n) ℝ` with `(B i) ^ (c i) = A`, `1 ≤ c i`,
`Tendsto c atTop atTop`, and `Tendsto B atTop (𝓝 L)`. -/
theorem prop_multRearrangement_real {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    {c : ℕ → ℕ} {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hc : Tendsto c atTop atTop) (hc1 : ∀ i, 1 ≤ c i)
    (hpow : ∀ i, (B i) ^ (c i) = A) (hlim : Tendsto B atTop (𝓝 L)) :
    let A_ℂ := A.map Complex.ofReal
    let L_ℂ := L.map Complex.ofReal
    let M := multRearrangement A_ℂ L_ℂ
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A_ℂ) (_ : lam.im ≠ 0),
      ∃ hlam' : star lam ∈ nonzeroSpectrum A_ℂ,
        (∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L_ℂ), nu = 1 ∨ nu = -1 →
          M ⟨lam, hlam⟩ ⟨nu, hnu⟩ = M ⟨star lam, hlam'⟩ ⟨nu, hnu⟩) ∧
        (∀ nu : nonzeroSpectrum L_ℂ,
          ∃ hnu' : star nu.1 ∈ nonzeroSpectrum L_ℂ,
            M ⟨lam, hlam⟩ nu = M ⟨star lam, hlam'⟩ ⟨star nu.1, hnu'⟩)) ∧
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A_ℂ), lam.im = 0 →
      ∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L_ℂ), nu.im ≠ 0 →
        ∃ hnu' : star nu ∈ nonzeroSpectrum L_ℂ,
          M ⟨lam, hlam⟩ ⟨nu, hnu⟩ = M ⟨lam, hlam⟩ ⟨star nu, hnu'⟩) ∧
    (({i : ℕ | Even (c i)}.Infinite ∧
        ∀ (mu₀ : ℝ), mu₀ < 0 → ∀ (hmu₀ : (mu₀ : ℂ) ∈ nonzeroSpectrum A_ℂ),
          (∀ h1 : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ,
            Even (M ⟨(mu₀ : ℂ), hmu₀⟩ ⟨1, h1⟩)) ∧
          (∀ hm1 : (-1 : ℂ) ∈ nonzeroSpectrum L_ℂ,
            Even (M ⟨(mu₀ : ℂ), hmu₀⟩ ⟨-1, hm1⟩))) ∨
      ({i : ℕ | Odd (c i)}.Infinite ∧
        (∀ (lam₀ : ℝ), 0 < lam₀ → ∀ (hlam₀ : (lam₀ : ℂ) ∈ nonzeroSpectrum A_ℂ)
          (hm1 : (-1 : ℂ) ∈ nonzeroSpectrum L_ℂ),
            Even (M ⟨(lam₀ : ℂ), hlam₀⟩ ⟨-1, hm1⟩)) ∧
        (∀ (mu₀ : ℝ), mu₀ < 0 → ∀ (hmu₀ : (mu₀ : ℂ) ∈ nonzeroSpectrum A_ℂ)
          (h1 : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ),
            Even (M ⟨(mu₀ : ℂ), hmu₀⟩ ⟨1, h1⟩)))) := by
  intro A_ℂ L_ℂ M
  refine ⟨fun lam hlam _ ↦ ?_, fun lam hlam hlam_im nu hnu _ ↦ ?_, ?_⟩
  · refine ⟨star_mem_nonzeroSpectrum_ofReal hlam, fun nu hnu hpm ↦ ?_, fun nu ↦ ?_⟩
    · have hstar_nu : star nu = nu := by rcases hpm with rfl | rfl <;> simp
      calc M ⟨lam, hlam⟩ ⟨nu, hnu⟩ = genEigenspaceInterDim A_ℂ L_ℂ lam nu := rfl
        _ = genEigenspaceInterDim A_ℂ L_ℂ (star lam) (star nu) :=
            genEigenspaceInterDim_conj_ofReal A L lam nu
        _ = M ⟨star lam, star_mem_nonzeroSpectrum_ofReal hlam⟩ ⟨nu, hnu⟩ := by
            rw [hstar_nu]; rfl
    · refine ⟨star_mem_nonzeroSpectrum_ofReal nu.2, ?_⟩
      exact genEigenspaceInterDim_conj_ofReal A L lam nu.1
  · refine ⟨star_mem_nonzeroSpectrum_ofReal hnu, ?_⟩
    have hstar_lam : star lam = lam := Complex.conj_eq_iff_im.mpr hlam_im
    calc M ⟨lam, hlam⟩ ⟨nu, hnu⟩ = genEigenspaceInterDim A_ℂ L_ℂ lam nu := rfl
      _ = genEigenspaceInterDim A_ℂ L_ℂ (star lam) (star nu) :=
          genEigenspaceInterDim_conj_ofReal A L lam nu
      _ = M ⟨lam, hlam⟩ ⟨star nu, star_mem_nonzeroSpectrum_ofReal hnu⟩ := by
          rw [hstar_lam]; rfl
  · have hunion : {i : ℕ | Even (c i)} ∪ {i : ℕ | Odd (c i)} = Set.univ := by
      ext i; simp [Nat.even_or_odd]
    have hinf_or : {i : ℕ | Even (c i)}.Infinite ∨ {i : ℕ | Odd (c i)}.Infinite := by
      rw [← Set.infinite_union, hunion]; exact Set.infinite_univ
    rcases hinf_or with hev_inf | hodd_inf
    · left
      have hev_freq : ∃ᶠ i in atTop, Even (c i) := Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨k, hk_ev, hk_gt⟩ := hev_inf.exists_gt N
        exact ⟨k, hk_gt.le, hk_ev⟩
      have hneg_no_real : ∀ (mu₀ : ℝ), mu₀ < 0 → ∀ (nu₀ : ℂ),
          ∃ᶠ i in atTop, ∀ z : ℂ, z ^ (c i) = (mu₀ : ℂ) →
            z ∈ Metric.ball nu₀ (1 / 4) → star z ≠ z := fun mu₀ hmu₀ nu₀ ↦
        hev_freq.mono fun i ⟨k, hk⟩ z hz_pow _ hstar ↦ by
          have him : z.im = 0 := Complex.conj_eq_iff_im.mp hstar
          have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
          rw [hz_real, ← Complex.ofReal_pow, Complex.ofReal_inj] at hz_pow
          have hsq : 0 ≤ (z.re ^ k) ^ 2 := sq_nonneg _
          rw [← pow_mul, Nat.mul_comm, two_mul, ← hk] at hsq
          linarith
      refine ⟨hev_inf, fun mu₀ hmu₀_neg hmu₀ ↦ ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩⟩
      · exact real_root_parity_at_pm_one hc hc1 hpow hlim hmu₀ (Or.inl rfl) h1
          (hneg_no_real mu₀ hmu₀_neg 1)
      · exact real_root_parity_at_pm_one hc hc1 hpow hlim hmu₀ (Or.inr rfl) hm1
          (hneg_no_real mu₀ hmu₀_neg (-1))
    · right
      have hodd_freq : ∃ᶠ i in atTop, Odd (c i) := Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨k, hk_odd, hk_gt⟩ := hodd_inf.exists_gt N
        exact ⟨k, hk_gt.le, hk_odd⟩
      refine ⟨hodd_inf, fun lam₀ hlam₀_pos hlam₀ hm1 ↦ ?_, fun mu₀ hmu₀_neg hmu₀ h1 ↦ ?_⟩
      · refine real_root_parity_at_pm_one hc hc1 hpow hlim hlam₀ (Or.inr rfl) hm1 ?_
        refine hodd_freq.mono fun i ⟨k, hk⟩ z hz_pow hball hstar ↦ ?_
        have him : z.im = 0 := Complex.conj_eq_iff_im.mp hstar
        have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
        rw [hz_real, ← Complex.ofReal_pow, Complex.ofReal_inj] at hz_pow
        rw [hz_real, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_neg,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hball
        have hz_neg : z.re < 0 := by linarith
        rw [hk, pow_succ] at hz_pow
        have hev_nonneg : 0 ≤ z.re ^ (2 * k) := by
          rw [Nat.mul_comm, pow_mul]; exact sq_nonneg _
        rcases eq_or_lt_of_le hev_nonneg with h0 | hpos
        · rw [← h0, zero_mul] at hz_pow; linarith
        · have hneg := mul_neg_of_pos_of_neg hpos hz_neg; linarith
      · refine real_root_parity_at_pm_one hc hc1 hpow hlim hmu₀ (Or.inl rfl) h1 ?_
        refine hodd_freq.mono fun i ⟨k, hk⟩ z hz_pow hball hstar ↦ ?_
        have him : z.im = 0 := Complex.conj_eq_iff_im.mp hstar
        have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
        rw [hz_real, ← Complex.ofReal_pow, Complex.ofReal_inj] at hz_pow
        rw [hz_real, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hball
        have hz_pos : 0 < z.re := by linarith
        have hpow_pos : 0 < z.re ^ (c i) := pow_pos hz_pos _
        linarith

end RealMatrices

/-! ### 3. Irreducible Stochastic Matrices -/

section StochasticMatrices

private lemma one_mem_nonzeroSpectrum_of_mem_rowStochastic {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n)) :
    (1 : ℂ) ∈ nonzeroSpectrum (A.map Complex.ofReal) := by
  refine mem_nonzeroSpectrum.mpr ⟨one_ne_zero, ?_⟩
  rw [← Matrix.charpoly_mulVecLin]
  refine (Module.End.hasEigenvalue_iff_isRoot_charpoly _ 1).mp ?_
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : Fin n → ℂ))
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · ext i
    have hrow := congrFun ((mem_rowStochastic.mp hA).2) i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hrow
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    simpa using congrArg Complex.ofReal hrow
  · intro h0
    have h1 := congrFun h0 (Classical.arbitrary (Fin n))
    simp at h1

private lemma norm_le_one_of_isRoot_charpoly_rowStochastic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n))
    {μ : ℂ} (hμ : (A.map Complex.ofReal).charpoly.IsRoot μ) :
    ‖μ‖ ≤ 1 := by
  rw [← Matrix.charpoly_mulVecLin] at hμ
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hμ).exists_hasEigenvector
  have hv_ne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv.2 (funext hall)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨i, _⟩ := hv_ne; exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) hne_univ
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    obtain ⟨i, hi⟩ := hv_ne
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi) (hi₀ i (Finset.mem_univ i))
  have hrow_i₀ := congrFun (hv.apply_eq_smul) i₀
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul] at hrow_i₀
  have hmul_norm : ‖μ‖ * ‖v i₀‖ ≤ 1 * ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j : Fin n, (A i₀ j : ℂ) * v j‖ := by rw [← hrow_i₀]
      _ ≤ ∑ j : Fin n, ‖(A i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, A i₀ j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hA)]
      _ ≤ ∑ j : Fin n, A i₀ j * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (nonneg_of_mem_rowStochastic hA)
      _ = (∑ j : Fin n, A i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ = 1 * ‖v i₀‖ := by
          have hsum1 := congrFun ((mem_rowStochastic.mp hA).2) i₀
          simpa [Matrix.mulVec, dotProduct] using congrArg (· * ‖v i₀‖) hsum1
  exact le_of_mul_le_mul_right hmul_norm hvi₀_pos

private lemma eq_zero_of_sum_eq_one_and_entry_eq_one {ι : Type*} [Fintype ι]
    (f : ι → ℕ) (i₀ : ι) (hsum : ∑ x : ι, f x = 1) (hi₀ : f i₀ = 1)
    {i : ι} (hne : i ≠ i₀) : f i = 0 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  rw [hsum, hi₀] at hsplit
  have herase0 : ∑ x ∈ Finset.univ.erase i₀, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp herase0) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)

private lemma algMult_one_ofReal_eq_one_of_isIrreducible {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n))
    (hirr : A.IsIrreducible) :
    algMult 1 (A.map Complex.ofReal) = 1 := by
  rw [algMult_def]
  have hmap : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℝ ℂ)
  rw [hmap, ← Complex.ofReal_one]
  change Polynomial.rootMultiplicity (algebraMap ℝ ℂ 1) (A.charpoly.map (algebraMap ℝ ℂ)) = 1
  rw [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective (1 : ℝ)]
  exact hirr.rootMultiplicity_charpoly_eq_one (r := 1) (v := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (by rw [one_smul]; exact (mem_rowStochastic.mp hA).2)

/-- Proposition `\label{prop:(A,L)stoc}`: for an irreducible row-stochastic matrix
`A ∈ rowStochastic ℝ (Fin n)` (`[Nonempty (Fin n)]`) and `L ∈ stochasticRootLimits A`, `1` is
the largest real eigenvalue of both `A` and `L`, `1 ∈ nonzeroSpectrum (A.map Complex.ofReal)`,
`1 ∈ nonzeroSpectrum (L.map Complex.ofReal)`, `M ⟨1, h1A⟩ ⟨1, h1L⟩ = 1`, and
`M ⟨1, h1A⟩ ν = 0` for all `ν ∈ nonzeroSpectrum (L.map Complex.ofReal)` with `ν.1 ≠ 1`. -/
theorem prop_multRearrangement_stochastic {n : ℕ} [Nonempty (Fin n)]
    {A L : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n))
    (hirr : A.IsIrreducible) (hL : L ∈ stochasticRootLimits A) :
    let A_ℂ := A.map Complex.ofReal
    let L_ℂ := L.map Complex.ofReal
    let M := multRearrangement A_ℂ L_ℂ
    (∃ (h1A : (1 : ℂ) ∈ nonzeroSpectrum A_ℂ) (h1L : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ),
      M ⟨1, h1A⟩ ⟨1, h1L⟩ = 1 ∧
      ∀ nu : nonzeroSpectrum L_ℂ, nu.1 ≠ 1 → M ⟨1, h1A⟩ nu = 0) ∧
    (∀ r : ℝ, A_ℂ.charpoly.IsRoot (r : ℂ) → r ≤ 1) ∧
    (∀ r : ℝ, L_ℂ.charpoly.IsRoot (r : ℂ) → r ≤ 1) := by
  intro A_ℂ L_ℂ M
  have hL_stoc : L ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  have h1A : (1 : ℂ) ∈ nonzeroSpectrum A_ℂ := one_mem_nonzeroSpectrum_of_mem_rowStochastic hA
  have h1L : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ := one_mem_nonzeroSpectrum_of_mem_rowStochastic hL_stoc
  have halg1 : algMult 1 A_ℂ = 1 := algMult_one_ofReal_eq_one_of_isIrreducible hA hirr
  have hM11_le : M ⟨1, h1A⟩ ⟨1, h1L⟩ ≤ 1 :=
    (genEigenspaceInterDim_le_algMult_left A_ℂ L_ℂ 1 1).trans_eq halg1
  have hM11_ge : 1 ≤ M ⟨1, h1A⟩ ⟨1, h1L⟩ := by
    have h1_mem : ∀ {R : Matrix (Fin n) (Fin n) ℝ}, R ∈ rowStochastic ℝ (Fin n) →
        (1 : Fin n → ℂ) ∈ rightGenEigenspace 1 (R.map Complex.ofReal) := fun {R} hR ↦ by
      refine mem_rightGenEigenspace_of_mulVec_eq_smul ?_
      ext i; have hrow := congrFun ((mem_rowStochastic.mp hR).2) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply, mul_one,
        Pi.smul_apply, smul_eq_mul]
      simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hrow
    have hsub : Submodule.span ℂ {(1 : Fin n → ℂ)} ≤
        rightGenEigenspace 1 A_ℂ ⊓ rightGenEigenspace 1 L_ℂ :=
      (Submodule.span_singleton_le_iff_mem (1 : Fin n → ℂ) _).mpr ⟨h1_mem hA, h1_mem hL_stoc⟩
    have h1_ne : (1 : Fin n → ℂ) ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 (Classical.arbitrary (Fin n)); simp at h
    calc 1 = Module.finrank ℂ (Submodule.span ℂ {(1 : Fin n → ℂ)}) :=
          (finrank_span_singleton h1_ne).symm
      _ ≤ Module.finrank ℂ ↥(rightGenEigenspace 1 A_ℂ ⊓ rightGenEigenspace 1 L_ℂ) :=
          Submodule.finrank_mono hsub
      _ = M ⟨1, h1A⟩ ⟨1, h1L⟩ := rfl
  have hM11 : M ⟨1, h1A⟩ ⟨1, h1L⟩ = 1 := Nat.le_antisymm hM11_le hM11_ge
  have hL_cpx : L_ℂ ∈ complexRootLimits A_ℂ :=
    mem_complexRootLimits_map_of_mem_stochasticRootLimits hL
  obtain ⟨h1_row, _, _, _⟩ := thm_multRearrangement_complex hL_cpx
  have hrow_sum : (∑ nu : nonzeroSpectrum L_ℂ, M ⟨1, h1A⟩ nu) = 1 :=
    (h1_row 1 h1A).2.trans halg1
  refine ⟨⟨h1A, h1L, hM11, fun nu hnu_ne ↦
      eq_zero_of_sum_eq_one_and_entry_eq_one (M ⟨1, h1A⟩) ⟨1, h1L⟩ hrow_sum hM11
        (fun h ↦ hnu_ne (congrArg Subtype.val h))⟩,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hnorm := norm_le_one_of_isRoot_charpoly_rowStochastic hA hr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm; exact hnorm.2
  · have hnorm := norm_le_one_of_isRoot_charpoly_rowStochastic hL_stoc hr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm; exact hnorm.2

end StochasticMatrices

/-! ### 4. Left Generalized Eigenspaces -/

section LeftEigenspaces

private lemma mem_complexRootLimits_transpose {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) : Lᵀ ∈ complexRootLimits Aᵀ := by
  obtain ⟨c, B, hc_mono, hc1, hpow, hlim⟩ := mem_complexRootLimits.mp hL
  refine mem_complexRootLimits.mpr ⟨c, fun i ↦ (B i)ᵀ, hc_mono, hc1, fun i ↦ ?_, ?_⟩
  · rw [← Matrix.transpose_pow, hpow i]
  · exact (continuous_id.matrix_transpose).continuousAt.tendsto.comp hlim

private lemma leftMultRearrangement_row_sum {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A) :
    (∑ nu : nonzeroSpectrum L, leftMultRearrangement A L ⟨lam, hlam⟩ nu) = algMult lam A := by
  obtain ⟨h1, _, _, _⟩ := thm_multRearrangement_complex (mem_complexRootLimits_transpose hL)
  have hlamT : lam ∈ nonzeroSpectrum Aᵀ := (nonzeroSpectrum_transpose A).symm ▸ hlam
  calc (∑ nu : nonzeroSpectrum L, leftMultRearrangement A L ⟨lam, hlam⟩ nu) =
        ∑ nu : nonzeroSpectrum L, genEigenspaceInterDim Aᵀ Lᵀ lam nu.1 :=
          Finset.sum_congr rfl fun nu _ ↦
            leftMultRearrangement_eq_genEigenspaceInterDim_transpose A L ⟨lam, hlam⟩ nu
    _ = ∑ nu ∈ nonzeroSpectrum L, genEigenspaceInterDim Aᵀ Lᵀ lam nu :=
          Finset.sum_coe_sort (nonzeroSpectrum L) _
    _ = ∑ nu ∈ nonzeroSpectrum Lᵀ, genEigenspaceInterDim Aᵀ Lᵀ lam nu := by
          rw [nonzeroSpectrum_transpose]
    _ = ∑ nu : nonzeroSpectrum Lᵀ, multRearrangement Aᵀ Lᵀ ⟨lam, hlamT⟩ nu :=
          (Finset.sum_coe_sort (nonzeroSpectrum Lᵀ) _).symm
    _ = algMult lam A := by rw [← algMult_transpose lam A]; exact (h1 lam hlamT).2

private lemma leftMultRearrangement_col_sum {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L) :
    (∑ lam : nonzeroSpectrum A, leftMultRearrangement A L lam ⟨nu, hnu⟩) = algMult nu L := by
  obtain ⟨_, h2, _, _⟩ := thm_multRearrangement_complex (mem_complexRootLimits_transpose hL)
  have hnuT : nu ∈ nonzeroSpectrum Lᵀ := (nonzeroSpectrum_transpose L).symm ▸ hnu
  calc (∑ lam : nonzeroSpectrum A, leftMultRearrangement A L lam ⟨nu, hnu⟩) =
        ∑ lam : nonzeroSpectrum A, genEigenspaceInterDim Aᵀ Lᵀ lam.1 nu :=
          Finset.sum_congr rfl fun lam _ ↦
            leftMultRearrangement_eq_genEigenspaceInterDim_transpose A L lam ⟨nu, hnu⟩
    _ = ∑ lam ∈ nonzeroSpectrum A, genEigenspaceInterDim Aᵀ Lᵀ lam nu :=
          Finset.sum_coe_sort (nonzeroSpectrum A) (fun lam ↦ genEigenspaceInterDim Aᵀ Lᵀ lam nu)
    _ = ∑ lam ∈ nonzeroSpectrum Aᵀ, genEigenspaceInterDim Aᵀ Lᵀ lam nu := by
          rw [nonzeroSpectrum_transpose]
    _ = ∑ lam : nonzeroSpectrum Aᵀ, multRearrangement Aᵀ Lᵀ lam ⟨nu, hnuT⟩ :=
          (Finset.sum_coe_sort (nonzeroSpectrum Aᵀ)
            (fun lam ↦ genEigenspaceInterDim Aᵀ Lᵀ lam nu)).symm
    _ = algMult nu L := by rw [← algMult_transpose nu L]; exact h2 nu hnuT

private lemma leftMultRearrangement_left_span {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A) :
    leftGenEigenspace lam A ≤
      (⨆ (nu : nonzeroSpectrum L) (_ : leftMultRearrangement A L ⟨lam, hlam⟩ nu ≠ 0),
        leftGenEigenspace nu.1 L) ∧
    ((∀ nu : nonzeroSpectrum L, leftMultRearrangement A L ⟨lam, hlam⟩ nu ≠ 0 →
        algMult nu.1 L = leftMultRearrangement A L ⟨lam, hlam⟩ nu) →
      leftGenEigenspace lam A =
        ⨆ (nu : nonzeroSpectrum L) (_ : leftMultRearrangement A L ⟨lam, hlam⟩ nu ≠ 0),
          leftGenEigenspace nu.1 L) := by
  obtain ⟨_, _, h3, _⟩ := thm_multRearrangement_complex (mem_complexRootLimits_transpose hL)
  have hlamT : lam ∈ nonzeroSpectrum Aᵀ := (nonzeroSpectrum_transpose A).symm ▸ hlam
  have hsup_eq :
      (⨆ (nu : nonzeroSpectrum L) (_ : leftMultRearrangement A L ⟨lam, hlam⟩ nu ≠ 0),
          leftGenEigenspace nu.1 L) =
        ⨆ (nu : nonzeroSpectrum Lᵀ) (_ : multRearrangement Aᵀ Lᵀ ⟨lam, hlamT⟩ nu ≠ 0),
          rightGenEigenspace nu.1 Lᵀ := by
    refine le_antisymm
      (iSup₂_le fun nu hne ↦ ?_)
      (iSup₂_le fun nu hne ↦ ?_)
    · have hnuT : nu.1 ∈ nonzeroSpectrum Lᵀ := (nonzeroSpectrum_transpose L).symm ▸ nu.2
      rw [leftGenEigenspace_eq_rightGenEigenspace_transpose nu.1 L]
      refine le_iSup₂ (f := fun (x : nonzeroSpectrum Lᵀ)
        (_ : multRearrangement Aᵀ Lᵀ ⟨lam, hlamT⟩ x ≠ 0) ↦ rightGenEigenspace x.1 Lᵀ)
        ⟨nu.1, hnuT⟩ ?_
      rw [multRearrangement_apply]
      dsimp only
      rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose] at hne
      exact hne
    · have hnu' : nu.1 ∈ nonzeroSpectrum L := (nonzeroSpectrum_transpose L) ▸ nu.2
      rw [← leftGenEigenspace_eq_rightGenEigenspace_transpose nu.1 L]
      refine le_iSup₂ (f := fun (x : nonzeroSpectrum L)
        (_ : leftMultRearrangement A L ⟨lam, hlam⟩ x ≠ 0) ↦ leftGenEigenspace x.1 L)
        ⟨nu.1, hnu'⟩ ?_
      rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose]
      exact hne
  rw [leftGenEigenspace_eq_rightGenEigenspace_transpose lam A, hsup_eq]
  refine ⟨(h3 lam hlamT).1, fun hall ↦ (h3 lam hlamT).2 fun nu hne ↦ ?_⟩
  have hnu' : nu.1 ∈ nonzeroSpectrum L := (nonzeroSpectrum_transpose L) ▸ nu.2
  have hne' : leftMultRearrangement A L ⟨lam, hlam⟩ ⟨nu.1, hnu'⟩ ≠ 0 := by
    rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose]; exact hne
  calc algMult nu.1 Lᵀ = algMult nu.1 L := algMult_transpose nu.1 L
    _ = leftMultRearrangement A L ⟨lam, hlam⟩ ⟨nu.1, hnu'⟩ := hall ⟨nu.1, hnu'⟩ hne'
    _ = genEigenspaceInterDim Aᵀ Lᵀ lam nu.1 :=
        leftMultRearrangement_eq_genEigenspaceInterDim_transpose A L ⟨lam, hlam⟩ ⟨nu.1, hnu'⟩

private lemma leftMultRearrangement_right_span {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L) :
    leftGenEigenspace nu L ≤
      (⨆ (lam : nonzeroSpectrum A) (_ : leftMultRearrangement A L lam ⟨nu, hnu⟩ ≠ 0),
        leftGenEigenspace lam.1 A) ∧
    ((∀ lam : nonzeroSpectrum A, leftMultRearrangement A L lam ⟨nu, hnu⟩ ≠ 0 →
        algMult lam.1 A = leftMultRearrangement A L lam ⟨nu, hnu⟩) →
      leftGenEigenspace nu L =
        ⨆ (lam : nonzeroSpectrum A) (_ : leftMultRearrangement A L lam ⟨nu, hnu⟩ ≠ 0),
          leftGenEigenspace lam.1 A) := by
  obtain ⟨_, _, _, h4⟩ := thm_multRearrangement_complex (mem_complexRootLimits_transpose hL)
  have hnuT : nu ∈ nonzeroSpectrum Lᵀ := (nonzeroSpectrum_transpose L).symm ▸ hnu
  have hsup_eq :
      (⨆ (lam : nonzeroSpectrum A) (_ : leftMultRearrangement A L lam ⟨nu, hnu⟩ ≠ 0),
          leftGenEigenspace lam.1 A) =
        ⨆ (lam : nonzeroSpectrum Aᵀ) (_ : multRearrangement Aᵀ Lᵀ lam ⟨nu, hnuT⟩ ≠ 0),
          rightGenEigenspace lam.1 Aᵀ := by
    refine le_antisymm
      (iSup₂_le fun lam hne ↦ ?_)
      (iSup₂_le fun lam hne ↦ ?_)
    · have hlamT : lam.1 ∈ nonzeroSpectrum Aᵀ := (nonzeroSpectrum_transpose A).symm ▸ lam.2
      rw [leftGenEigenspace_eq_rightGenEigenspace_transpose lam.1 A]
      refine le_iSup₂ (f := fun (x : nonzeroSpectrum Aᵀ)
        (_ : multRearrangement Aᵀ Lᵀ x ⟨nu, hnuT⟩ ≠ 0) ↦ rightGenEigenspace x.1 Aᵀ)
        ⟨lam.1, hlamT⟩ ?_
      rw [multRearrangement_apply]
      dsimp only
      rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose] at hne
      exact hne
    · have hlam' : lam.1 ∈ nonzeroSpectrum A := (nonzeroSpectrum_transpose A) ▸ lam.2
      rw [← leftGenEigenspace_eq_rightGenEigenspace_transpose lam.1 A]
      refine le_iSup₂ (f := fun (x : nonzeroSpectrum A)
        (_ : leftMultRearrangement A L x ⟨nu, hnu⟩ ≠ 0) ↦ leftGenEigenspace x.1 A)
        ⟨lam.1, hlam'⟩ ?_
      rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose]
      exact hne
  rw [leftGenEigenspace_eq_rightGenEigenspace_transpose nu L, hsup_eq]
  refine ⟨(h4 nu hnuT).1, fun hall ↦ (h4 nu hnuT).2 fun lam hne ↦ ?_⟩
  have hlam' : lam.1 ∈ nonzeroSpectrum A := (nonzeroSpectrum_transpose A) ▸ lam.2
  have hne' : leftMultRearrangement A L ⟨lam.1, hlam'⟩ ⟨nu, hnu⟩ ≠ 0 := by
    rw [leftMultRearrangement_eq_genEigenspaceInterDim_transpose]; exact hne
  calc algMult lam.1 Aᵀ = algMult lam.1 A := algMult_transpose lam.1 A
    _ = leftMultRearrangement A L ⟨lam.1, hlam'⟩ ⟨nu, hnu⟩ := hall ⟨lam.1, hlam'⟩ hne'
    _ = genEigenspaceInterDim Aᵀ Lᵀ lam.1 nu :=
        leftMultRearrangement_eq_genEigenspaceInterDim_transpose A L ⟨lam.1, hlam'⟩ ⟨nu, hnu⟩

/-- Remark `\label{rem:left eigenspaces}` (Theorem `\label{prop:M(A,L)complex}` for left
generalized eigenspaces): the row/column sums and generalized eigenspace spans of
`leftMultRearrangement A L` satisfy the exact left-eigenspace counterparts of Theorem 3.5. -/
theorem thm_leftMultRearrangement_complex {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) :
    let M_l := leftMultRearrangement A L
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A),
      (∑ nu : nonzeroSpectrum L, M_l ⟨lam, hlam⟩ nu) = algMult lam A) ∧
    (∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L),
      (∑ lam : nonzeroSpectrum A, M_l lam ⟨nu, hnu⟩) = algMult nu L) ∧
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A),
      leftGenEigenspace lam A ≤
        (⨆ (nu : nonzeroSpectrum L) (_ : M_l ⟨lam, hlam⟩ nu ≠ 0), leftGenEigenspace nu.1 L) ∧
      ((∀ nu : nonzeroSpectrum L, M_l ⟨lam, hlam⟩ nu ≠ 0 → algMult nu.1 L = M_l ⟨lam, hlam⟩ nu) →
        leftGenEigenspace lam A =
          ⨆ (nu : nonzeroSpectrum L) (_ : M_l ⟨lam, hlam⟩ nu ≠ 0), leftGenEigenspace nu.1 L)) ∧
    (∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L),
      leftGenEigenspace nu L ≤
        (⨆ (lam : nonzeroSpectrum A) (_ : M_l lam ⟨nu, hnu⟩ ≠ 0), leftGenEigenspace lam.1 A) ∧
      ((∀ lam : nonzeroSpectrum A, M_l lam ⟨nu, hnu⟩ ≠ 0 → algMult lam.1 A = M_l lam ⟨nu, hnu⟩) →
        leftGenEigenspace nu L =
          ⨆ (lam : nonzeroSpectrum A) (_ : M_l lam ⟨nu, hnu⟩ ≠ 0), leftGenEigenspace lam.1 A)) :=
  ⟨leftMultRearrangement_row_sum hL, leftMultRearrangement_col_sum hL,
    leftMultRearrangement_left_span hL, leftMultRearrangement_right_span hL⟩

/-- Remark `\label{rem:left eigenspaces}` (Proposition `\label{prop:(A,L)stoc}` for left
generalized eigenspaces): for irreducible `A ∈ rowStochastic ℝ (Fin n)` and
`L ∈ stochasticRootLimits A`, `leftMultRearrangement A_ℂ L_ℂ ⟨1, h1A⟩ ⟨1, h1L⟩ = 1` and
`leftMultRearrangement A_ℂ L_ℂ ⟨1, h1A⟩ ν = 0` for all `ν ≠ 1`. -/
theorem prop_leftMultRearrangement_stochastic {n : ℕ} [Nonempty (Fin n)]
    {A L : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n))
    (hirr : A.IsIrreducible) (hL : L ∈ stochasticRootLimits A) :
    let A_ℂ := A.map Complex.ofReal
    let L_ℂ := L.map Complex.ofReal
    let M_l := leftMultRearrangement A_ℂ L_ℂ
    ∃ (h1A : (1 : ℂ) ∈ nonzeroSpectrum A_ℂ) (h1L : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ),
      M_l ⟨1, h1A⟩ ⟨1, h1L⟩ = 1 ∧
      ∀ nu : nonzeroSpectrum L_ℂ, nu.1 ≠ 1 → M_l ⟨1, h1A⟩ nu = 0 := by
  intro A_ℂ L_ℂ M_l
  have hL_stoc : L ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  have h1A : (1 : ℂ) ∈ nonzeroSpectrum A_ℂ := one_mem_nonzeroSpectrum_of_mem_rowStochastic hA
  have h1L : (1 : ℂ) ∈ nonzeroSpectrum L_ℂ := one_mem_nonzeroSpectrum_of_mem_rowStochastic hL_stoc
  have halg1 : algMult 1 A_ℂ = 1 := algMult_one_ofReal_eq_one_of_isIrreducible hA hirr
  obtain ⟨w, hw_stat, hu_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hA hirr
  let wℂ : Fin n → ℂ := fun i ↦ (w i : ℂ)
  have hwℂ_ne : wℂ ≠ 0 := fun h0 ↦
    (hw_stat.1 (Classical.arbitrary (Fin n))).ne' (by
      simpa [wℂ] using congrFun h0 (Classical.arbitrary (Fin n)))
  have hwℂ_mem : ∀ {R : Matrix (Fin n) (Fin n) ℝ}, w ᵥ* R = w →
      wℂ ∈ leftGenEigenspace 1 (R.map Complex.ofReal) := fun {R} hwR ↦ by
    refine mem_leftGenEigenspace_of_vecMul_eq_smul ?_
    ext j; have hcol := congrFun hwR j
    simp only [Matrix.vecMul, dotProduct, wℂ, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    exact_mod_cast hcol
  have hwℂ_memL : wℂ ∈ leftGenEigenspace 1 L_ℂ := by
    obtain ⟨c, B, _, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
    have hw_inv : ∀ i, w ᵥ* (B i) = w := by
      intro i
      refine hu_uniq (w ᵥ* (B i)) ⟨fun j ↦ ?_, ?_, ?_⟩
      · have hrow_pos : ∃ k : Fin n, 0 < B i k j := by
          by_contra hall; push Not at hall
          have hcol0 : ∀ k : Fin n, B i k j = 0 := fun k ↦
            le_antisymm (hall k) (nonneg_of_mem_rowStochastic (hBS i))
          have hpow0 : ∀ t : ℕ, 1 ≤ t → ∀ k : Fin n, (B i ^ t) k j = 0 := fun t ↦ by
            induction t with
            | zero => intro ht; omega
            | succ t _ =>
              intro _ k; rw [pow_succ, Matrix.mul_apply]
              exact Finset.sum_eq_zero fun r _ ↦ by rw [hcol0 r, mul_zero]
          have hwAj : (w ᵥ* A) j = 0 := by
            simp only [Matrix.vecMul, dotProduct]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [← hpow i, hpow0 (c i) (hc1 i) k, mul_zero]
          have hwj_eq : (w ᵥ* A) j = w j := congrFun hw_stat.2.2 j
          linarith [hw_stat.1 j]
        obtain ⟨k, hk⟩ := hrow_pos
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (hw_stat.1 r).le
          (nonneg_of_mem_rowStochastic (hBS i))) ⟨k, Finset.mem_univ k, mul_pos (hw_stat.1 k) hk⟩
      · simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
        calc ∑ r : Fin n, ∑ j : Fin n, w r * B i r j =
              ∑ r : Fin n, w r * (∑ j : Fin n, B i r j) :=
                Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ r : Fin n, w r * 1 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hr := congrFun ((mem_rowStochastic.mp (hBS i)).2) r
                simpa [Matrix.mulVec, dotProduct] using congrArg (w r * ·) hr
          _ = 1 := by simpa using hw_stat.2.1
      · calc (w ᵥ* B i) ᵥ* A = (w ᵥ* B i) ᵥ* (B i ^ c i) := by rw [hpow i]
          _ = w ᵥ* (B i * B i ^ c i) := by rw [Matrix.vecMul_vecMul]
          _ = w ᵥ* (B i ^ c i * B i) := by rw [← pow_succ', ← pow_succ]
          _ = (w ᵥ* A) ᵥ* B i := by rw [← Matrix.vecMul_vecMul, hpow i]
          _ = w ᵥ* B i := by rw [hw_stat.2.2]
    have htend : Filter.Tendsto (fun i ↦ w ᵥ* B i) atTop (nhds (w ᵥ* L)) := by
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun k s hk ih ↦ ?_
      simp only [Finset.sum_insert hk]
      exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim k)) j)).add ih
    have hconst_fn : (fun i ↦ w ᵥ* B i) = fun _ ↦ w := funext hw_inv
    rw [hconst_fn] at htend
    exact hwℂ_mem (tendsto_nhds_unique htend tendsto_const_nhds)
  have hsub : Submodule.span ℂ {wℂ} ≤ leftGenEigenspace 1 A_ℂ ⊓ leftGenEigenspace 1 L_ℂ :=
    (Submodule.span_singleton_le_iff_mem wℂ _).mpr ⟨hwℂ_mem hw_stat.2.2, hwℂ_memL⟩
  have hM11_ge : 1 ≤ M_l ⟨1, h1A⟩ ⟨1, h1L⟩ :=
    (finrank_span_singleton hwℂ_ne).symm.trans_le (Submodule.finrank_mono hsub)
  have hM11_le : M_l ⟨1, h1A⟩ ⟨1, h1L⟩ ≤ 1 := by
    calc M_l ⟨1, h1A⟩ ⟨1, h1L⟩ = genEigenspaceInterDim A_ℂᵀ L_ℂᵀ 1 1 := rfl
      _ ≤ algMult 1 A_ℂᵀ := genEigenspaceInterDim_le_algMult_left A_ℂᵀ L_ℂᵀ 1 1
      _ = 1 := by rw [algMult_transpose]; exact halg1
  have hM11 : M_l ⟨1, h1A⟩ ⟨1, h1L⟩ = 1 := Nat.le_antisymm hM11_le hM11_ge
  have hL_cpx : L_ℂ ∈ complexRootLimits A_ℂ :=
    mem_complexRootLimits_map_of_mem_stochasticRootLimits hL
  obtain ⟨h1_row, _, _, _⟩ := thm_leftMultRearrangement_complex hL_cpx
  have hrow_sum : (∑ nu : nonzeroSpectrum L_ℂ, M_l ⟨1, h1A⟩ nu) = 1 :=
    (h1_row 1 h1A).trans halg1
  exact ⟨h1A, h1L, hM11, fun nu hnu_ne ↦
    eq_zero_of_sum_eq_one_and_entry_eq_one (M_l ⟨1, h1A⟩) ⟨1, h1L⟩ hrow_sum hM11
      (fun h ↦ hnu_ne (congrArg Subtype.val h))⟩

end LeftEigenspaces

end Papers.arxiv_2409_11125
