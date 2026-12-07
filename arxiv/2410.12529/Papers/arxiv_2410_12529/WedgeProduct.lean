module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.Defs

/-!
# Wedge Product $\wedge$ on Entanglement Forms and Differential Graded Algebra Structure

This module formalizes the wedge product on entanglement forms and the differential graded algebra
identities of Section 3.2 of *Hodge Theory for Entanglement Cohomology* (`arXiv:2410.12529v4`)
under standard Lean axioms:

1. **Factorization of $\wotimes$ and support-projection absorption**:
   commutativity and matrix-entry factorization of lifted subsystem operators `liftSubsysOp` on
   disjoint partitions $I \sqcup J = K$, compatibility of `wedgeTensor` with left- and
   right-multiplication on each factor, finite-sum distributivity `wedgeTensor_sum_left` and
   `wedgeTensor_sum_right`, and support-projection absorption
   `restrictOp_wedgeTensor_restrictOp_left` and `restrictOp_wedgeTensor_restrictOp_right`.
2. **Wedge product `entanglementWedge` and bilinearity**:
   the wedge product $\omega \wedge \eta \in \Omega^{p+q}(\rho)$ of an entanglement $p$-form and
   an entanglement $q$-form, componentwise and bundled $\mathbb{C}$-bilinearity
   `entanglementWedgeLinear`, degree-cast equivalences `entanglementFormCast`, and degree-$0$
   scalar-action evaluations `entanglementWedge_zero_deg_left` and
   `entanglementWedge_zero_deg_right`.
3. **Differential graded algebra identities and coboundary-wedge shift**:
   the explicit $2$-subsystem $1$-form wedge formulas `entanglementWedge_one_one_pair` and
   `entanglementWedge_one_one_pair_liftSubsysOp`, graded commutativity `entanglementWedge_comm_coe`
   and `entanglementWedge_comm`, associativity `entanglementWedge_assoc_coe` and
   `entanglementWedge_assoc`, the graded Leibniz rule `entanglementDiff_entanglementWedge`, and
   the coboundary-wedge shift identities `entanglementWedge_entanglementDiff_shift_coe`,
   `entanglementWedge_entanglementDiff_left_coe`, and
   `entanglementWedge_entanglementDiff_left_univ` underlying the Hodge-star formula for the
   codifferential $\delta$.

## Main declarations

- `Papers.arxiv-2410.12529.liftSubsysOp_mul_liftSubsysOp_apply_of_union_eq_of_disjoint`,
  `Papers.arxiv-2410.12529.liftSubsysOp_mul_liftSubsysOp_comm_of_union_eq_of_disjoint`
- `Papers.arxiv-2410.12529.wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint`,
  `Papers.arxiv-2410.12529.wedgeTensor_mul_left_of_union_eq_of_disjoint`,
  `Papers.arxiv-2410.12529.wedgeTensor_mul_right_of_union_eq_of_disjoint`
- `Papers.arxiv-2410.12529.restrictOp_wedgeTensor_restrictOp_left`,
  `Papers.arxiv-2410.12529.restrictOp_wedgeTensor_restrictOp_right`,
  `Papers.arxiv-2410.12529.wedgeTensor_sum_left`,
  `Papers.arxiv-2410.12529.wedgeTensor_sum_right`
- `Papers.arxiv-2410.12529.entanglementWedge`,
  `Papers.arxiv-2410.12529.entanglementWedgeLinear`,
  `Papers.arxiv-2410.12529.entanglementFormCast`
- `Papers.arxiv-2410.12529.entanglementWedge_zero_deg_left`,
  `Papers.arxiv-2410.12529.entanglementWedge_zero_deg_right`,
  `Papers.arxiv-2410.12529.entanglementWedge_one_one_pair`,
  `Papers.arxiv-2410.12529.entanglementWedge_one_one_pair_liftSubsysOp`
- `Papers.arxiv-2410.12529.entanglementWedge_comm_coe`,
  `Papers.arxiv-2410.12529.entanglementWedge_comm`,
  `Papers.arxiv-2410.12529.entanglementWedge_assoc_coe`,
  `Papers.arxiv-2410.12529.entanglementWedge_assoc`
- `Papers.arxiv-2410.12529.entanglementDiff_entanglementWedge`,
  `Papers.arxiv-2410.12529.entanglementWedge_entanglementDiff_shift_coe`,
  `Papers.arxiv-2410.12529.entanglementWedge_entanglementDiff_left_coe`,
  `Papers.arxiv-2410.12529.entanglementWedge_entanglementDiff_left_univ`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 3.2 (Inner Product for Entanglement $k$-forms):
  - Equation (79) (wedge product on entanglement forms and vanishing on overlapping multi-indices):
    `entanglementWedge`, `entanglementWedgeLinear`, `entanglementWedge_zero_deg_left`,
    `entanglementWedge_zero_deg_right`, `entanglementWedge_comm_coe`, `entanglementWedge_comm`.
  - Equation (80) (bipartite $1$-form wedge formula):
    `entanglementWedge_one_one_pair`, `entanglementWedge_one_one_pair_liftSubsysOp`.
  - Equation (81) (associativity of $\wedge$):
    `entanglementWedge_assoc_coe`, `entanglementWedge_assoc`.
  - Equation (82) (graded Leibniz rule and differential graded algebra structure):
    `entanglementDiff_entanglementWedge`, `entanglementDiff_entanglementWedge_cast`.
  - Equations (94)–(95) (`\label{delta_to_stardstar}`, coboundary-wedge shift
    with degree prefactors $\max(k - 1, 1)$ and $\max(n - k, 1)$):
    `entanglementWedge_entanglementDiff_shift_coe`,
    `entanglementWedge_entanglementDiff_left_coe`,
    `entanglementWedge_entanglementDiff_left_univ`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2410_12529

/-! ### 1. Finite-Sum Distributivity and Partition-Sum Reductions for `wedgeTensor` -/
section WedgeTensorSums
variable {n : ℕ} {α : Fin n → Type*}

/-- Distributivity of `wedgeTensor` over a finite sum in its first operator argument. -/
theorem wedgeTensor_sum_left {ι : Type*} (I J K : Finset (Fin n)) (s : Finset ι)
    (f : ι → SubsysOp α I) (B : SubsysOp α J) :
    wedgeTensor I J K (∑ a ∈ s, f a) B = ∑ a ∈ s, wedgeTensor I J K (f a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, wedgeTensor_add_left, ih, Finset.sum_insert ha]

/-- Distributivity of `wedgeTensor` over a finite sum in its second operator argument. -/
theorem wedgeTensor_sum_right {ι : Type*} (I J K : Finset (Fin n)) (A : SubsysOp α I)
    (s : Finset ι) (f : ι → SubsysOp α J) :
    wedgeTensor I J K A (∑ a ∈ s, f a) = ∑ a ∈ s, wedgeTensor I J K A (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, wedgeTensor_add_right, ih, Finset.sum_insert ha]

private lemma sum_card_wedgeTensor_right (I L : Finset (Fin n)) {q r : ℕ}
    (J : {J : Finset (Fin n) // J.card = q}) (K : {K : Finset (Fin n) // K.card = r})
    (A : SubsysOp α I) (B : SubsysOp α J.1) (C : SubsysOp α K.1) :
    (∑ M : {M : Finset (Fin n) // M.card = q + r},
      wedgeTensor I M.1 L A (wedgeTensor J.1 K.1 M.1 B C)) =
    wedgeTensor I (J.1 ∪ K.1) L A (wedgeTensor J.1 K.1 (J.1 ∪ K.1) B C) := by
  by_cases hD : Disjoint J.1 K.1
  · have hcard : (J.1 ∪ K.1).card = q + r := by
      rw [Finset.card_union_of_disjoint hD, J.2, K.2]
    rw [Finset.sum_eq_single ⟨J.1 ∪ K.1, hcard⟩]
    · intro M _ hM
      have hne : J.1 ∪ K.1 ≠ M.1 := fun h ↦ hM (Subtype.ext h.symm)
      rw [wedgeTensor_of_union_ne hne, wedgeTensor_zero_right]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_zero_right]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_zero_right]

private lemma sum_card_wedgeTensor_left (K L : Finset (Fin n)) {p q : ℕ}
    (I : {I : Finset (Fin n) // I.card = p}) (J : {J : Finset (Fin n) // J.card = q})
    (A : SubsysOp α I.1) (B : SubsysOp α J.1) (C : SubsysOp α K) :
    (∑ M : {M : Finset (Fin n) // M.card = p + q},
      wedgeTensor M.1 K L (wedgeTensor I.1 J.1 M.1 A B) C) =
    wedgeTensor (I.1 ∪ J.1) K L (wedgeTensor I.1 J.1 (I.1 ∪ J.1) A B) C := by
  by_cases hD : Disjoint I.1 J.1
  · have hcard : (I.1 ∪ J.1).card = p + q := by
      rw [Finset.card_union_of_disjoint hD, I.2, J.2]
    rw [Finset.sum_eq_single ⟨I.1 ∪ J.1, hcard⟩]
    · intro M _ hM
      have hne : I.1 ∪ J.1 ≠ M.1 := fun h ↦ hM (Subtype.ext h.symm)
      rw [wedgeTensor_of_union_ne hne, wedgeTensor_zero_left]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_zero_left]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_zero_left]

section WedgeTensorSuccSums
variable [∀ i, DecidableEq (α i)]

private lemma sum_card_succ_wedgeTensor_left (K L : Finset (Fin n)) (j : Fin n) {p : ℕ}
    (I : {I : Finset (Fin n) // I.card = p}) (B : SubsysOp α I.1) (C : SubsysOp α K) :
    (∑ I' : {I' : Finset (Fin n) // I'.card = p + 1},
      wedgeTensor I'.1 K L (wedgeTensor {j} I.1 I'.1 1 B) C) =
    wedgeTensor ({j} ∪ I.1) K L (wedgeTensor {j} I.1 ({j} ∪ I.1) 1 B) C := by
  have hrew : p + 1 = 1 + p := Nat.add_comm p 1
  let jSub : {S : Finset (Fin n) // S.card = 1} := ⟨{j}, Finset.card_singleton j⟩
  rw [← sum_card_wedgeTensor_left K L jSub I (1 : SubsysOp α {j}) B C]
  exact Finset.sum_equiv
    { toFun := fun I' ↦ ⟨I'.1, hrew ▸ I'.2⟩
      invFun := fun I' ↦ ⟨I'.1, hrew.symm ▸ I'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma sum_card_succ_wedgeTensor_right (I L : Finset (Fin n)) (j : Fin n) {q : ℕ}
    (J : {J : Finset (Fin n) // J.card = q}) (A : SubsysOp α I) (C : SubsysOp α J.1) :
    (∑ J' : {J' : Finset (Fin n) // J'.card = q + 1},
      wedgeTensor I J'.1 L A (wedgeTensor {j} J.1 J'.1 1 C)) =
    wedgeTensor I ({j} ∪ J.1) L A (wedgeTensor {j} J.1 ({j} ∪ J.1) 1 C) := by
  have hrew : q + 1 = 1 + q := Nat.add_comm q 1
  let jSub : {S : Finset (Fin n) // S.card = 1} := ⟨{j}, Finset.card_singleton j⟩
  rw [← sum_card_wedgeTensor_right I L jSub J A (1 : SubsysOp α {j}) C]
  exact Finset.sum_equiv
    { toFun := fun J' ↦ ⟨J'.1, hrew ▸ J'.2⟩
      invFun := fun J' ↦ ⟨J'.1, hrew.symm ▸ J'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

end WedgeTensorSuccSums
end WedgeTensorSums

/-! ### 2. Factorization of `wedgeTensor`, Support Absorption, and the Wedge Product $\wedge$ -/
section EntanglementWedgeProduct
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

private lemma restrictOp_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (s : Finset ι) (f : ι → Matrix m m ℂ) :
    restrictOp ρ (∑ a ∈ s, f a) = ∑ a ∈ s, restrictOp ρ (f a) := by
  simpa only [restrictOpLinearMap_apply] using map_sum (restrictOpLinearMap ρ) f s

/-- When $I \cup J = K$ and $I \cap J = \emptyset$, the product of the lifted subsystem operators
$(A \otimes \mathbb{I}_{K \setminus I})$ and $(B \otimes \mathbb{I}_{K \setminus J})$ has matrix
entries $A_{x|_I, y|_I} B_{x|_J, y|_J}$. -/
theorem liftSubsysOp_mul_liftSubsysOp_apply_of_union_eq_of_disjoint {I J K : Finset (Fin n)}
    (hU : I ∪ J = K) (hD : Disjoint I J) (hIK : I ⊆ K) (hJK : J ⊆ K)
    (A : SubsysOp α I) (B : SubsysOp α J) (x y : SubsysIdx α K) :
    (liftSubsysOp hIK A * liftSubsysOp hJK B) x y =
      A (restrictSubsys hIK x) (restrictSubsys hIK y) *
        B (restrictSubsys hJK x) (restrictSubsys hJK y) := by
  rw [Matrix.mul_apply]
  let z₀ : SubsysIdx α K :=
    (subsysSplitOfSubset hIK).symm
      (restrictSubsys hIK y, restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x)
  have hz₀_I : restrictSubsys hIK z₀ = restrictSubsys hIK y :=
    restrictSubsys_subsysSplitOfSubset_symm_left hIK _ _
  have hz₀_KI : restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) z₀ =
      restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x :=
    restrictSubsys_subsysSplitOfSubset_symm_right hIK _ _
  have hKI_eq : K \ I = J := by rw [← hU, Finset.union_sdiff_cancel_left hD]
  have hKJ_eq : K \ J = I := by rw [← hU, Finset.union_sdiff_cancel_right hD]
  have hz₀_J : restrictSubsys hJK z₀ = restrictSubsys hJK x := by
    ext ⟨j, hj⟩; exact congrFun hz₀_KI ⟨j, hKI_eq.symm ▸ hj⟩
  have hz₀_KJ : restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) z₀ =
      restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) y := by
    ext ⟨i, hi⟩; exact congrFun hz₀_I ⟨i, hKJ_eq ▸ hi⟩
  rw [Finset.sum_eq_single z₀]
  · simp only [liftSubsysOp_apply, hz₀_KI, hz₀_I, hz₀_KJ, hz₀_J, ↓reduceIte]
  · intro z _ hne; simp only [liftSubsysOp_apply]
    by_cases h1 : restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x =
        restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) z
    · by_cases h2 : restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) z =
          restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) y
      · exfalso; apply hne; apply (subsysSplitOfSubset hIK).injective
        ext i
        · have hzi : z ⟨i.1, hIK i.2⟩ = y ⟨i.1, hIK i.2⟩ := congrFun h2 ⟨i.1, hKJ_eq.symm ▸ i.2⟩
          simpa [z₀, hz₀_I] using hzi
        · have hzi : z ⟨i.1, Finset.sdiff_subset i.2⟩ = x ⟨i.1, Finset.sdiff_subset i.2⟩ :=
            (congrFun h1 i).symm
          simpa [z₀, hz₀_KI] using hzi
      · simp [h1, h2]
    · simp [h1]
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

/-- When $I \cup J = K$ and $I \cap J = \emptyset$, the lifted subsystem operators
$A \otimes \mathbb{I}_{K \setminus I}$ and $B \otimes \mathbb{I}_{K \setminus J}$ commute. -/
theorem liftSubsysOp_mul_liftSubsysOp_comm_of_union_eq_of_disjoint {I J K : Finset (Fin n)}
    (hU : I ∪ J = K) (hD : Disjoint I J) (hIK : I ⊆ K) (hJK : J ⊆ K)
    (A : SubsysOp α I) (B : SubsysOp α J) :
    liftSubsysOp hIK A * liftSubsysOp hJK B = liftSubsysOp hJK B * liftSubsysOp hIK A := by
  ext x y
  rw [liftSubsysOp_mul_liftSubsysOp_apply_of_union_eq_of_disjoint hU hD hIK hJK A B x y,
    liftSubsysOp_mul_liftSubsysOp_apply_of_union_eq_of_disjoint
      (Finset.union_comm I J ▸ hU) hD.symm hJK hIK B A x y, mul_comm]

/-- When $I \cup J = K$ and $I \cap J = \emptyset$, the shuffled wedge-tensor product $A \wotimes B$
equals $\mathrm{shuffleSign}\,I\,J$ times the product of the lifted subsystem operators
$(A \otimes \mathbb{I}_{K \setminus I})(B \otimes \mathbb{I}_{K \setminus J})$. -/
theorem wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint {I J K : Finset (Fin n)}
    (hU : I ∪ J = K) (hD : Disjoint I J) (hIK : I ⊆ K) (hJK : J ⊆ K)
    (A : SubsysOp α I) (B : SubsysOp α J) :
    wedgeTensor I J K A B =
      (shuffleSign I J : ℂ) • (liftSubsysOp hIK A * liftSubsysOp hJK B) := by
  ext x y
  rw [wedgeTensor_apply_of_union_eq_of_disjoint hU hD hIK hJK A B x y, Matrix.smul_apply,
    liftSubsysOp_mul_liftSubsysOp_apply_of_union_eq_of_disjoint hU hD hIK hJK A B x y,
    smul_eq_mul, mul_assoc]

/-- Left- and right-multiplication in the first factor of `wedgeTensor`: when $I \cup J = K$ and
$I \cap J = \emptyset$, $(P A Q) \wotimes B = (P \otimes \mathbb{I}_{K \setminus I})(A \wotimes B)
(Q \otimes \mathbb{I}_{K \setminus I})$. -/
theorem wedgeTensor_mul_left_of_union_eq_of_disjoint {I J K : Finset (Fin n)}
    (hU : I ∪ J = K) (hD : Disjoint I J) (hIK : I ⊆ K) (P A Q : SubsysOp α I) (B : SubsysOp α J) :
    wedgeTensor I J K (P * A * Q) B =
      liftSubsysOp hIK P * wedgeTensor I J K A B * liftSubsysOp hIK Q := by
  have hJK : J ⊆ K := hU ▸ Finset.subset_union_right
  rw [wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD hIK hJK (P * A * Q) B,
    wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD hIK hJK A B,
    liftSubsysOp_mul, liftSubsysOp_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  calc liftSubsysOp hIK P * liftSubsysOp hIK A * liftSubsysOp hIK Q * liftSubsysOp hJK B
      = liftSubsysOp hIK P * liftSubsysOp hIK A *
          (liftSubsysOp hIK Q * liftSubsysOp hJK B) := by simp only [Matrix.mul_assoc]
    _ = liftSubsysOp hIK P * liftSubsysOp hIK A *
          (liftSubsysOp hJK B * liftSubsysOp hIK Q) := by
          rw [liftSubsysOp_mul_liftSubsysOp_comm_of_union_eq_of_disjoint hU hD hIK hJK Q B]
    _ = liftSubsysOp hIK P * (liftSubsysOp hIK A * liftSubsysOp hJK B) *
          liftSubsysOp hIK Q := by simp only [Matrix.mul_assoc]

/-- Left- and right-multiplication in the second factor of `wedgeTensor`: when $I \cup J = K$ and
$I \cap J = \emptyset$, $A \wotimes (P B Q) = (P \otimes \mathbb{I}_{K \setminus J})(A \wotimes B)
(Q \otimes \mathbb{I}_{K \setminus J})$. -/
theorem wedgeTensor_mul_right_of_union_eq_of_disjoint {I J K : Finset (Fin n)}
    (hU : I ∪ J = K) (hD : Disjoint I J) (hJK : J ⊆ K) (A : SubsysOp α I) (P B Q : SubsysOp α J) :
    wedgeTensor I J K A (P * B * Q) =
      liftSubsysOp hJK P * wedgeTensor I J K A B * liftSubsysOp hJK Q := by
  have hIK : I ⊆ K := hU ▸ Finset.subset_union_left
  rw [wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD hIK hJK A (P * B * Q),
    wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD hIK hJK A B,
    liftSubsysOp_mul, liftSubsysOp_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  calc liftSubsysOp hIK A * (liftSubsysOp hJK P * liftSubsysOp hJK B * liftSubsysOp hJK Q)
      = (liftSubsysOp hIK A * liftSubsysOp hJK P) *
          liftSubsysOp hJK B * liftSubsysOp hJK Q := by simp only [Matrix.mul_assoc]
    _ = (liftSubsysOp hJK P * liftSubsysOp hIK A) *
          liftSubsysOp hJK B * liftSubsysOp hJK Q := by
          rw [liftSubsysOp_mul_liftSubsysOp_comm_of_union_eq_of_disjoint hU hD hIK hJK A P]
    _ = liftSubsysOp hJK P * (liftSubsysOp hIK A * liftSubsysOp hJK B) *
          liftSubsysOp hJK Q := by simp only [Matrix.mul_assoc]

/-- Support-projection absorption on the left factor of `wedgeTensor`: for any positive semidefinite
state $\rho$, $(A|_{\rho_I} \wotimes B)|_{\rho_K} = (A \wotimes B)|_{\rho_K}$. -/
theorem restrictOp_wedgeTensor_restrictOp_left {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (I J K : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α J) :
    restrictOp (reducedDensity ρ K) (wedgeTensor I J K (restrictOp (reducedDensity ρ I) A) B) =
      restrictOp (reducedDensity ρ K) (wedgeTensor I J K A B) := by
  by_cases h : I ∪ J = K ∧ Disjoint I J
  · have hIK : I ⊆ K := h.1 ▸ Finset.subset_union_left
    simp only [restrictOp_def, ← reducedSupportProj_def]
    rw [wedgeTensor_mul_left_of_union_eq_of_disjoint h.1 h.2 hIK,
      ← Matrix.mul_assoc (reducedSupportProj ρ K), ← Matrix.mul_assoc (reducedSupportProj ρ K),
      mul_liftSubsysOp_reducedSupportProj hρ hIK, Matrix.mul_assoc,
      liftSubsysOp_reducedSupportProj_mul hρ hIK]
  · by_cases hU : I ∪ J = K
    · have hD : ¬ Disjoint I J := fun hc ↦ h ⟨hU, hc⟩
      rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_of_not_disjoint hD]
    · rw [wedgeTensor_of_union_ne hU, wedgeTensor_of_union_ne hU]

/-- Support-projection absorption on the right factor of `wedgeTensor`: for any positive
semidefinite state $\rho$, $(A \wotimes B|_{\rho_J})|_{\rho_K} = (A \wotimes B)|_{\rho_K}$. -/
theorem restrictOp_wedgeTensor_restrictOp_right {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (I J K : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α J) :
    restrictOp (reducedDensity ρ K) (wedgeTensor I J K A (restrictOp (reducedDensity ρ J) B)) =
      restrictOp (reducedDensity ρ K) (wedgeTensor I J K A B) := by
  by_cases h : I ∪ J = K ∧ Disjoint I J
  · have hJK : J ⊆ K := h.1 ▸ Finset.subset_union_right
    simp only [restrictOp_def, ← reducedSupportProj_def]
    rw [wedgeTensor_mul_right_of_union_eq_of_disjoint h.1 h.2 hJK,
      ← Matrix.mul_assoc (reducedSupportProj ρ K), ← Matrix.mul_assoc (reducedSupportProj ρ K),
      mul_liftSubsysOp_reducedSupportProj hρ hJK, Matrix.mul_assoc,
      liftSubsysOp_reducedSupportProj_mul hρ hJK]
  · by_cases hU : I ∪ J = K
    · have hD : ¬ Disjoint I J := fun hc ↦ h ⟨hU, hc⟩
      rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_of_not_disjoint hD]
    · rw [wedgeTensor_of_union_ne hU, wedgeTensor_of_union_ne hU]

private lemma restrictOp_sum₂_wedgeTensor_restrictOp_left {ι₁ ι₂ : Type*}
    {ρ : FullOp α} (hρ : ρ.PosSemidef) (K : Finset (Fin n)) (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂)
    (I : ι₁ → Finset (Fin n)) (J : ι₁ → ι₂ → Finset (Fin n))
    (A : ∀ a, SubsysOp α (I a)) (B : ∀ a b, SubsysOp α (J a b)) :
    restrictOp (reducedDensity ρ K)
      (∑ a ∈ s₁, ∑ b ∈ s₂ a,
        wedgeTensor (I a) (J a b) K (restrictOp (reducedDensity ρ (I a)) (A a)) (B a b)) =
    restrictOp (reducedDensity ρ K)
      (∑ a ∈ s₁, ∑ b ∈ s₂ a, wedgeTensor (I a) (J a b) K (A a) (B a b)) := by
  rw [restrictOp_sum, restrictOp_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [restrictOp_sum, restrictOp_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    restrictOp_wedgeTensor_restrictOp_left hρ (I a) (J a b) K (A a) (B a b)

private lemma restrictOp_sum₂_wedgeTensor_restrictOp_right {ι₁ ι₂ : Type*}
    {ρ : FullOp α} (hρ : ρ.PosSemidef) (K : Finset (Fin n)) (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂)
    (I : ι₁ → Finset (Fin n)) (J : ι₁ → ι₂ → Finset (Fin n))
    (A : ∀ a, SubsysOp α (I a)) (B : ∀ a b, SubsysOp α (J a b)) :
    restrictOp (reducedDensity ρ K)
      (∑ a ∈ s₁, ∑ b ∈ s₂ a,
        wedgeTensor (I a) (J a b) K (A a) (restrictOp (reducedDensity ρ (J a b)) (B a b))) =
    restrictOp (reducedDensity ρ K)
      (∑ a ∈ s₁, ∑ b ∈ s₂ a, wedgeTensor (I a) (J a b) K (A a) (B a b)) := by
  rw [restrictOp_sum, restrictOp_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [restrictOp_sum, restrictOp_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    restrictOp_wedgeTensor_restrictOp_right hρ (I a) (J a b) K (A a) (B a b)

/-- The wedge product $\omega \wedge \eta \in \Omega^{p+q}(\rho)$ of an entanglement $p$-form
$\omega \in \Omega^p(\rho)$ and an entanglement $q$-form $\eta \in \Omega^q(\rho)$, defined on each
size-$(p+q)$ subsystem $K$ by $\sum_{|I|=p, |J|=q} (\omega_I \wotimes \eta_J)\big|_{\rho_K}$. -/
def entanglementWedge (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) : EntanglementForm ρ (p + q) :=
  ⟨fun K ↦ restrictOp (reducedDensity ρ K.1)
    (∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
      wedgeTensor I.1 J.1 K.1 (ω.1 I) (η.1 J)),
   fun _ ↦ restrictOp_idem _ _⟩

theorem entanglementWedge_def (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementWedge ρ p q ω η =
      ⟨fun K ↦ restrictOp (reducedDensity ρ K.1)
        (∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
          wedgeTensor I.1 J.1 K.1 (ω.1 I) (η.1 J)),
       fun _ ↦ restrictOp_idem _ _⟩ := by rfl

@[simp, grind =] theorem entanglementWedge_coe (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : {K : Finset (Fin n) // K.card = p + q}) :
    (entanglementWedge ρ p q ω η).1 K =
      restrictOp (reducedDensity ρ K.1)
        (∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
          wedgeTensor I.1 J.1 K.1 (ω.1 I) (η.1 J)) := by rfl

@[simp] theorem entanglementWedge_zero_left (ρ : FullOp α) (p q : ℕ) (η : EntanglementForm ρ q) :
    entanglementWedge ρ p q 0 η = 0 := by
  apply EntanglementForm.ext; intro K; simp [entanglementWedge_coe]

@[simp] theorem entanglementWedge_zero_right (ρ : FullOp α) (p q : ℕ) (ω : EntanglementForm ρ p) :
    entanglementWedge ρ p q ω 0 = 0 := by
  apply EntanglementForm.ext; intro K; simp [entanglementWedge_coe]

/-- Additivity of `entanglementWedge` in its first argument. -/
theorem entanglementWedge_add_left (ρ : FullOp α) (p q : ℕ)
    (ω₁ ω₂ : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementWedge ρ p q (ω₁ + ω₂) η =
      entanglementWedge ρ p q ω₁ η + entanglementWedge ρ p q ω₂ η := by
  apply EntanglementForm.ext; intro K
  simp only [entanglementWedge_coe, Submodule.coe_add, Pi.add_apply, wedgeTensor_add_left,
    Finset.sum_add_distrib, restrictOp_add]

/-- Additivity of `entanglementWedge` in its second argument. -/
theorem entanglementWedge_add_right (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η₁ η₂ : EntanglementForm ρ q) :
    entanglementWedge ρ p q ω (η₁ + η₂) =
      entanglementWedge ρ p q ω η₁ + entanglementWedge ρ p q ω η₂ := by
  apply EntanglementForm.ext; intro K
  simp only [entanglementWedge_coe, Submodule.coe_add, Pi.add_apply, wedgeTensor_add_right,
    Finset.sum_add_distrib, restrictOp_add]

/-- Scalar homogeneity of `entanglementWedge` in its first argument. -/
theorem entanglementWedge_smul_left (ρ : FullOp α) (p q : ℕ) (c : ℂ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementWedge ρ p q (c • ω) η = c • entanglementWedge ρ p q ω η := by
  apply EntanglementForm.ext; intro K
  simp only [entanglementWedge_coe, SetLike.val_smul, Pi.smul_apply, wedgeTensor_smul_left,
    ← Finset.smul_sum, restrictOp_smul]

/-- Scalar homogeneity of `entanglementWedge` in its second argument. -/
theorem entanglementWedge_smul_right (ρ : FullOp α) (p q : ℕ) (c : ℂ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementWedge ρ p q ω (c • η) = c • entanglementWedge ρ p q ω η := by
  apply EntanglementForm.ext; intro K
  simp only [entanglementWedge_coe, SetLike.val_smul, Pi.smul_apply, wedgeTensor_smul_right,
    ← Finset.smul_sum, restrictOp_smul]

/-- The wedge product on entanglement forms bundled as a $\mathbb{C}$-bilinear map
$\Omega^p(\rho) \to_{\mathbb{C}} \Omega^q(\rho) \to_{\mathbb{C}} \Omega^{p+q}(\rho)$. -/
def entanglementWedgeLinear (ρ : FullOp α) (p q : ℕ) :
    EntanglementForm ρ p →ₗ[ℂ] EntanglementForm ρ q →ₗ[ℂ] EntanglementForm ρ (p + q) where
  toFun ω :=
    { toFun := fun η ↦ entanglementWedge ρ p q ω η
      map_add' := entanglementWedge_add_right ρ p q ω
      map_smul' := fun c η ↦ entanglementWedge_smul_right ρ p q c ω η }
  map_add' ω₁ ω₂ := LinearMap.ext fun η ↦ entanglementWedge_add_left ρ p q ω₁ ω₂ η
  map_smul' c ω := LinearMap.ext fun η ↦ entanglementWedge_smul_left ρ p q c ω η

@[simp, grind =] theorem entanglementWedgeLinear_apply (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementWedgeLinear ρ p q ω η = entanglementWedge ρ p q ω η := by rfl

/-- Canonical degree-cast $\mathbb{C}$-linear equivalence $\Omega^{k_1}(\rho) \simeq_{\mathbb{C}}
\Omega^{k_2}(\rho)$ induced by an equality of degrees $k_1 = k_2$. -/
def entanglementFormCast (ρ : FullOp α) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    EntanglementForm ρ k₁ ≃ₗ[ℂ] EntanglementForm ρ k₂ where
  toFun ω := ⟨fun I ↦ ω.1 ⟨I.1, I.2.trans h.symm⟩, fun I ↦ ω.2 ⟨I.1, I.2.trans h.symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ω := ⟨fun I ↦ ω.1 ⟨I.1, I.2.trans h⟩, fun I ↦ ω.2 ⟨I.1, I.2.trans h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem entanglementFormCast_coe (ρ : FullOp α) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (ω : EntanglementForm ρ k₁) (I : {I : Finset (Fin n) // I.card = k₂}) :
    (entanglementFormCast ρ h ω).1 I = ω.1 ⟨I.1, I.2.trans h.symm⟩ := by rfl
@[simp] theorem entanglementFormCast_rfl (ρ : FullOp α) (k : ℕ) (ω : EntanglementForm ρ k) :
    entanglementFormCast ρ rfl ω = ω := by rfl
@[simp] theorem entanglementFormCast_symm (ρ : FullOp α) {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (entanglementFormCast ρ h).symm = entanglementFormCast ρ h.symm := by rfl
@[simp] theorem entanglementFormCast_trans (ρ : FullOp α) {k₁ k₂ k₃ : ℕ}
    (h₁₂ : k₁ = k₂) (h₂₃ : k₂ = k₃) (ω : EntanglementForm ρ k₁) :
    entanglementFormCast ρ h₂₃ (entanglementFormCast ρ h₁₂ ω) =
      entanglementFormCast ρ (h₁₂.trans h₂₃) ω := by rfl

/-- Componentwise compatibility of `entanglementWedge` with `entanglementFormCast` on the left. -/
theorem entanglementWedge_cast_left (ρ : FullOp α) {p₁ p₂ : ℕ} (hp : p₁ = p₂) (q : ℕ)
    (ω : EntanglementForm ρ p₁) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK₂ : K.card = p₂ + q) (hK₁ : K.card = p₁ + q) :
    (entanglementWedge ρ p₂ q (entanglementFormCast ρ hp ω) η).1 ⟨K, hK₂⟩ =
      (entanglementWedge ρ p₁ q ω η).1 ⟨K, hK₁⟩ := by subst hp; rfl

/-- Componentwise compatibility of `entanglementWedge` with `entanglementFormCast` on the right. -/
theorem entanglementWedge_cast_right (ρ : FullOp α) (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q₁)
    (K : Finset (Fin n)) (hK₂ : K.card = p + q₂) (hK₁ : K.card = p + q₁) :
    (entanglementWedge ρ p q₂ ω (entanglementFormCast ρ hq η)).1 ⟨K, hK₂⟩ =
      (entanglementWedge ρ p q₁ ω η).1 ⟨K, hK₁⟩ := by subst hq; rfl

/-- Graded commutativity of the wedge product on entanglement forms (componentwise):
$\eta \wedge \omega = (-1)^{pq} (\omega \wedge \eta)$. -/
theorem entanglementWedge_comm_coe (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK₁ : K.card = q + p) (hK₂ : K.card = p + q) :
    (entanglementWedge ρ q p η ω).1 ⟨K, hK₁⟩ =
      ((-1 : ℂ) ^ (p * q)) • (entanglementWedge ρ p q ω η).1 ⟨K, hK₂⟩ := by
  rw [entanglementWedge_coe, entanglementWedge_coe, ← restrictOp_smul]
  congr 1
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [wedgeTensor_comm I.1 J.1 K (ω.1 I) (η.1 J), I.2, J.2]

/-- Graded commutativity of the wedge product on entanglement forms (bundled via
`entanglementFormCast`): $\eta \wedge \omega = (-1)^{pq} (\omega \wedge \eta)$. -/
theorem entanglementWedge_comm (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementFormCast ρ (Nat.add_comm q p) (entanglementWedge ρ q p η ω) =
      ((-1 : ℂ) ^ (p * q)) • entanglementWedge ρ p q ω η := by
  apply EntanglementForm.ext; intro ⟨K, hK⟩
  rw [entanglementFormCast_coe, SetLike.val_smul, Pi.smul_apply]
  exact entanglementWedge_comm_coe ρ p q ω η K (hK.trans (Nat.add_comm p q)) hK

/-- Left wedge product with an entanglement $0$-form $\omega \in \Omega^0(\rho)$ acts by scalar
multiplication by the unique matrix entry of $\omega_\emptyset$. -/
theorem entanglementWedge_zero_deg_left (ρ : FullOp α) (q : ℕ)
    (ω : EntanglementForm ρ 0) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK₀ : K.card = 0 + q) (hK : K.card = q) :
    (entanglementWedge ρ 0 q ω η).1 ⟨K, hK₀⟩ =
      (ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx) • η.1 ⟨K, hK⟩ := by
  let I₀ : {I : Finset (Fin n) // I.card = 0} := ⟨∅, Finset.card_empty⟩
  rw [entanglementWedge_coe]
  have hout :
      (∑ I : {I : Finset (Fin n) // I.card = 0}, ∑ J : {J : Finset (Fin n) // J.card = q},
        wedgeTensor I.1 J.1 K (ω.1 I) (η.1 J)) =
      wedgeTensor ∅ K K (ω.1 I₀) (η.1 ⟨K, hK⟩) := by
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single ⟨K, hK⟩]
      · intro J _ hJ
        refine wedgeTensor_of_union_ne (fun hU ↦ hJ (Subtype.ext ?_)) _ _
        dsimp only [I₀] at hU; simpa using hU
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro I _ hI
      exfalso; apply hI; exact Subtype.ext (Finset.card_eq_zero.mp I.2)
    · intro hmem; exact (hmem (Finset.mem_univ I₀)).elim
  have hwt :
      wedgeTensor ∅ K K (ω.1 I₀) (η.1 ⟨K, hK⟩) =
        (ω.1 I₀ emptySubsysIdx emptySubsysIdx) • η.1 ⟨K, hK⟩ := by
    ext x y
    rw [wedgeTensor_apply_of_union_eq_of_disjoint (Finset.empty_union K)
      (Finset.disjoint_empty_left K) (Finset.empty_subset K) (Finset.Subset.refl K)
      (ω.1 I₀) (η.1 ⟨K, hK⟩) x y, Matrix.smul_apply, smul_eq_mul, shuffleSign_empty_left,
      Int.cast_one, one_mul, restrictSubsys_refl, restrictSubsys_refl,
      Subsingleton.elim (restrictSubsys (Finset.empty_subset K) x) emptySubsysIdx,
      Subsingleton.elim (restrictSubsys (Finset.empty_subset K) y) emptySubsysIdx]
  rw [hout, hwt, restrictOp_smul, η.restrictOp_eq ⟨K, hK⟩]

/-- Right wedge product with an entanglement $0$-form $\eta \in \Omega^0(\rho)$ acts by scalar
multiplication by the unique matrix entry of $\eta_\emptyset$. -/
theorem entanglementWedge_zero_deg_right (ρ : FullOp α) (p : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ 0)
    (K : Finset (Fin n)) (hK₀ : K.card = p + 0) (hK : K.card = p) :
    (entanglementWedge ρ p 0 ω η).1 ⟨K, hK₀⟩ =
      (η.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx) • ω.1 ⟨K, hK⟩ := by
  have hK' : K.card = 0 + p := by omega
  rw [entanglementWedge_comm_coe ρ 0 p η ω K hK₀ hK',
    entanglementWedge_zero_deg_left ρ p η ω K hK' hK, zero_mul, pow_zero, one_smul]

/-- Explicit $2$-subsystem component formula for the wedge product of two entanglement $1$-forms
$\omega, \eta \in \Omega^1(\rho)$: for $a < b$ in `Fin n` and $K = \{a, b\}$,
$(\omega \wedge \eta)_{\{a, b\}} = (\omega_{\{a\}} \wotimes \eta_{\{b\}} - \eta_{\{a\}} \wotimes
\omega_{\{b\}})\big|_{\rho_{\{a, b\}}}$. -/
theorem entanglementWedge_one_one_pair (ρ : FullOp α) (ω η : EntanglementForm ρ 1)
    {a b : Fin n} (hab : a < b) (K : {K : Finset (Fin n) // K.card = 2}) (hK : K.1 = {a, b}) :
    (entanglementWedge ρ 1 1 ω η).1 K =
      restrictOp (reducedDensity ρ K.1)
        (wedgeTensor {a} {b} K.1
          (ω.1 ⟨{a}, Finset.card_singleton a⟩) (η.1 ⟨{b}, Finset.card_singleton b⟩) -
         wedgeTensor {a} {b} K.1
          (η.1 ⟨{a}, Finset.card_singleton a⟩) (ω.1 ⟨{b}, Finset.card_singleton b⟩)) := by
  have hne : a ≠ b := ne_of_lt hab
  let Ia : {I : Finset (Fin n) // I.card = 1} := ⟨{a}, Finset.card_singleton a⟩
  let Ib : {I : Finset (Fin n) // I.card = 1} := ⟨{b}, Finset.card_singleton b⟩
  have hne_sub : Ia ≠ Ib := fun h ↦ hne (Finset.singleton_injective (Subtype.mk.inj h))
  rw [entanglementWedge_coe]; congr 1
  have hinner (I : {I : Finset (Fin n) // I.card = 1}) :
      (∑ J : {J : Finset (Fin n) // J.card = 1}, wedgeTensor I.1 J.1 K.1 (ω.1 I) (η.1 J)) =
      (if I = Ia then wedgeTensor {a} {b} K.1 (ω.1 Ia) (η.1 Ib) else 0) +
        (if I = Ib then wedgeTensor {b} {a} K.1 (ω.1 Ib) (η.1 Ia) else 0) := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp I.2
    by_cases hxa : x = a
    · have hI : I = Ia := Subtype.ext (hx.trans (by rw [hxa]))
      subst hI; simp only [↓reduceIte, hne_sub, add_zero]
      rw [Finset.sum_eq_single Ib]
      · intro J _ hJ
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp J.2
        have hyb : y ≠ b := fun h ↦ hJ (Subtype.ext (hy.trans (by rw [h])))
        refine wedgeTensor_of_union_ne (fun hU ↦ ?_) _ _
        have hyK : y ∈ K.1 := by
          rw [← hU, hy]; exact Finset.mem_union_right _ (Finset.mem_singleton_self y)
        rw [hK, Finset.mem_insert, Finset.mem_singleton] at hyK
        rcases hyK with hya | hy_eq
        · have hcard : (Ia.1 ∪ J.1).card = 1 := by
            dsimp only [Ia]; rw [hy, hya, Finset.union_idempotent, Finset.card_singleton]
          have hcard2 : (Ia.1 ∪ J.1).card = 2 := by rw [hU, K.2]
          omega
        · exact hyb hy_eq
      · intro hmem; exact (hmem (Finset.mem_univ Ib)).elim
    · by_cases hxb : x = b
      · have hI : I = Ib := Subtype.ext (hx.trans (by rw [hxb]))
        subst hI; simp only [hne_sub.symm, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single Ia]
        · intro J _ hJ
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp J.2
          have hya : y ≠ a := fun h ↦ hJ (Subtype.ext (hy.trans (by rw [h])))
          refine wedgeTensor_of_union_ne (fun hU ↦ ?_) _ _
          have hyK : y ∈ K.1 := by
            rw [← hU, hy]; exact Finset.mem_union_right _ (Finset.mem_singleton_self y)
          rw [hK, Finset.mem_insert, Finset.mem_singleton] at hyK
          rcases hyK with hy_eq | hyb
          · exact hya hy_eq
          · have hcard : (Ib.1 ∪ J.1).card = 1 := by
              dsimp only [Ib]; rw [hy, hyb, Finset.union_idempotent, Finset.card_singleton]
            have hcard2 : (Ib.1 ∪ J.1).card = 2 := by rw [hU, K.2]
            omega
        · intro hmem; exact (hmem (Finset.mem_univ Ia)).elim
      · have hIa : I ≠ Ia :=
          fun h ↦ hxa (Finset.singleton_injective (hx.symm.trans (Subtype.mk.inj h)))
        have hIb : I ≠ Ib :=
          fun h ↦ hxb (Finset.singleton_injective (hx.symm.trans (Subtype.mk.inj h)))
        simp only [hIa, hIb, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun J _ ↦ wedgeTensor_of_union_ne (fun hU ↦ ?_) _ _
        have hxK : x ∈ K.1 := by
          rw [← hU, hx]; exact Finset.mem_union_left _ (Finset.mem_singleton_self x)
        rw [hK, Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with hxa' | hxb'
        · exact hxa hxa'
        · exact hxb hxb'
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, wedgeTensor_comm {a} {b} K.1 (η.1 Ia) (ω.1 Ib),
    Finset.card_singleton, mul_one, pow_one, neg_smul, one_smul, sub_eq_add_neg]; rfl

/-- Ordered $2$-subsystem $1$-form wedge formula in terms of ordinary lifted subsystem products:
for $a < b$ in `Fin n` and $K = \{a, b\}$, since $\mathrm{shuffleSign}\,\{a\}\,\{b\} = +1$,
$(\omega \wedge \eta)_{\{a, b\}} = ((\omega_{\{a\}} \otimes \mathbb{I}_{\{b\}})(\mathbb{I}_{\{a\}}
\otimes \eta_{\{b\}}) - (\eta_{\{a\}} \otimes \mathbb{I}_{\{b\}})(\mathbb{I}_{\{a\}} \otimes
\omega_{\{b\}}))\big|_{\rho_{\{a, b\}}}$. -/
theorem entanglementWedge_one_one_pair_liftSubsysOp (ρ : FullOp α) (ω η : EntanglementForm ρ 1)
    {a b : Fin n} (hab : a < b) (K : {K : Finset (Fin n) // K.card = 2}) (hK : K.1 = {a, b})
    (ha : {a} ⊆ K.1) (hb : {b} ⊆ K.1) :
    (entanglementWedge ρ 1 1 ω η).1 K =
      restrictOp (reducedDensity ρ K.1)
        (liftSubsysOp ha (ω.1 ⟨{a}, Finset.card_singleton a⟩) *
            liftSubsysOp hb (η.1 ⟨{b}, Finset.card_singleton b⟩) -
         liftSubsysOp ha (η.1 ⟨{a}, Finset.card_singleton a⟩) *
            liftSubsysOp hb (ω.1 ⟨{b}, Finset.card_singleton b⟩)) := by
  have hU : ({a} : Finset (Fin n)) ∪ {b} = K.1 := by rw [hK, Finset.singleton_union]
  have hD : Disjoint ({a} : Finset (Fin n)) {b} := Finset.disjoint_singleton.mpr (ne_of_lt hab)
  have hsign : shuffleSign {a} {b} = 1 := (shuffleSign_singleton_pair_of_lt hab).1
  rw [entanglementWedge_one_one_pair ρ ω η hab K hK,
    wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD ha hb,
    wedgeTensor_eq_smul_liftSubsysOp_mul_of_union_eq_of_disjoint hU hD ha hb,
    hsign, Int.cast_one, one_smul, one_smul]

/-- **Associativity of the wedge product on entanglement forms (componentwise)**:
$\omega \wedge (\eta \wedge \xi) = (\omega \wedge \eta) \wedge \xi$. -/
theorem entanglementWedge_assoc_coe {ρ : FullOp α} (hρ : ρ.PosSemidef) (p q r : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) (ξ : EntanglementForm ρ r)
    (L : Finset (Fin n)) (hL₁ : L.card = p + (q + r)) (hL₂ : L.card = p + q + r) :
    (entanglementWedge ρ p (q + r) ω (entanglementWedge ρ q r η ξ)).1 ⟨L, hL₁⟩ =
      (entanglementWedge ρ (p + q) r (entanglementWedge ρ p q ω η) ξ).1 ⟨L, hL₂⟩ := by
  rw [entanglementWedge_coe, entanglementWedge_coe]; simp_rw [entanglementWedge_coe]
  rw [restrictOp_sum₂_wedgeTensor_restrictOp_right hρ,
    restrictOp_sum₂_wedgeTensor_restrictOp_left hρ]
  refine congrArg (restrictOp (reducedDensity ρ L)) ?_
  simp_rw [wedgeTensor_sum_right, wedgeTensor_sum_left]
  calc (∑ I : {I : Finset (Fin n) // I.card = p}, ∑ M : {M : Finset (Fin n) // M.card = q + r},
          ∑ J : {J : Finset (Fin n) // J.card = q}, ∑ K : {K : Finset (Fin n) // K.card = r},
            wedgeTensor I.1 M.1 L (ω.1 I) (wedgeTensor J.1 K.1 M.1 (η.1 J) (ξ.1 K)))
      = ∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
          ∑ K : {K : Finset (Fin n) // K.card = r}, ∑ M : {M : Finset (Fin n) // M.card = q + r},
            wedgeTensor I.1 M.1 L (ω.1 I) (wedgeTensor J.1 K.1 M.1 (η.1 J) (ξ.1 K)) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm
    _ = ∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
          ∑ K : {K : Finset (Fin n) // K.card = r},
            wedgeTensor (I.1 ∪ J.1) K.1 L
              (wedgeTensor I.1 J.1 (I.1 ∪ J.1) (ω.1 I) (η.1 J)) (ξ.1 K) := by
        refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
          Finset.sum_congr rfl fun K _ ↦ ?_
        rw [sum_card_wedgeTensor_right, wedgeTensor_assoc]
    _ = ∑ M : {M : Finset (Fin n) // M.card = p + q}, ∑ K : {K : Finset (Fin n) // K.card = r},
          ∑ I : {I : Finset (Fin n) // I.card = p}, ∑ J : {J : Finset (Fin n) // J.card = q},
            wedgeTensor M.1 K.1 L (wedgeTensor I.1 J.1 M.1 (ω.1 I) (η.1 J)) (ξ.1 K) := by
        simp_rw [← sum_card_wedgeTensor_left]
        conv_lhs =>
          arg 2; ext I; arg 2; ext J; rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext I; rw [Finset.sum_comm]; arg 2; ext M; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext M; rw [Finset.sum_comm]

/-- **Associativity of the wedge product on entanglement forms (bundled via
`entanglementFormCast`)**: $\omega \wedge (\eta \wedge \xi) = (\omega \wedge \eta) \wedge \xi$. -/
theorem entanglementWedge_assoc {ρ : FullOp α} (hρ : ρ.PosSemidef) (p q r : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) (ξ : EntanglementForm ρ r) :
    entanglementFormCast ρ (Nat.add_assoc p q r).symm
        (entanglementWedge ρ p (q + r) ω (entanglementWedge ρ q r η ξ)) =
      entanglementWedge ρ (p + q) r (entanglementWedge ρ p q ω η) ξ := by
  apply EntanglementForm.ext; intro ⟨L, hL⟩
  rw [entanglementFormCast_coe]
  exact entanglementWedge_assoc_coe hρ p q r ω η ξ L (hL.trans (Nat.add_assoc p q r)) hL

private lemma sum_attach_wedgeTensor_erase_eq (ρ : FullOp α) {k : ℕ}
    (ω : EntanglementForm ρ k) (I' : {I' : Finset (Fin n) // I'.card = k + 1}) :
    (∑ j ∈ I'.1.attach,
      wedgeTensor {j.1} (I'.1.erase j.1) I'.1 1
        (ω.1 ⟨I'.1.erase j.1, card_erase_of_mem_of_card_eq I'.2 j.2⟩)) =
    ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = k}, wedgeTensor {j} I.1 I'.1 1 (ω.1 I) := by
  have hsub : (∑ j ∈ I'.1, ∑ I : {I : Finset (Fin n) // I.card = k},
      wedgeTensor {j} I.1 I'.1 1 (ω.1 I)) =
    ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = k}, wedgeTensor {j} I.1 I'.1 1 (ω.1 I) := by
    refine Finset.sum_subset (Finset.subset_univ I'.1) fun j _ hj ↦ ?_
    refine Finset.sum_eq_zero fun I _ ↦ wedgeTensor_of_union_ne (fun hU ↦ ?_) _ _
    have hj_mem : j ∈ {j} ∪ I.1 := Finset.mem_union_left I.1 (Finset.mem_singleton_self j)
    rw [hU] at hj_mem; exact hj hj_mem
  rw [← hsub, ← Finset.sum_attach I'.1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm; rw [Finset.sum_eq_single ⟨I'.1.erase j.1, card_erase_of_mem_of_card_eq I'.2 j.2⟩]
  · intro I _ hI
    by_cases hD : Disjoint ({j.1} : Finset (Fin n)) I.1
    · refine wedgeTensor_of_union_ne (fun hU ↦ hI (Subtype.ext ?_)) _ _
      let j₀ : Fin n := j.1
      have hjI : j₀ ∉ I.1 := Finset.disjoint_singleton_left.mp hD
      have hU₀ : {j₀} ∪ I.1 = I'.1 := hU
      change I.1 = I'.1.erase j₀
      rw [← hU₀, Finset.singleton_union, Finset.erase_insert hjI]
    · exact wedgeTensor_of_not_disjoint hD _ _
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private def coboundaryWedgeSum (ρ : FullOp α) (p q : ℕ)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) (K : Finset (Fin n)) : SubsysOp α K :=
  restrictOp (reducedDensity ρ K)
    (∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
      ∑ J : {J : Finset (Fin n) // J.card = q},
        wedgeTensor {j} (I.1 ∪ J.1) K 1 (wedgeTensor I.1 J.1 (I.1 ∪ J.1) (ω.1 I) (η.1 J)))

private lemma entanglementDiff_entanglementWedge_eq_smul {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (p q : ℕ) (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK : K.card = p + q + 1) :
    (entanglementDiff ρ (p + q) (entanglementWedge ρ p q ω η)).1 ⟨K, hK⟩ =
      ((max (p + q) 1 : ℕ) : ℂ) • coboundaryWedgeSum ρ p q ω η K := by
  rw [entanglementDiff_coe, sum_attach_wedgeTensor_erase_eq ρ (entanglementWedge ρ p q ω η) ⟨K, hK⟩,
    restrictOp_smul]
  refine congrArg (((max (p + q) 1 : ℕ) : ℂ) • ·) ?_
  simp_rw [entanglementWedge_coe]
  rw [restrictOp_sum₂_wedgeTensor_restrictOp_right hρ]
  dsimp only [coboundaryWedgeSum]; refine congrArg (restrictOp (reducedDensity ρ K)) ?_
  simp_rw [wedgeTensor_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  calc (∑ I : {I : Finset (Fin n) // I.card = p},
        ∑ M : {M : Finset (Fin n) // M.card = p + q},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            wedgeTensor {j} M.1 K 1 (wedgeTensor I.1 J.1 M.1 (ω.1 I) (η.1 J)))
      = ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            ∑ M : {M : Finset (Fin n) // M.card = p + q},
              wedgeTensor {j} M.1 K 1 (wedgeTensor I.1 J.1 M.1 (ω.1 I) (η.1 J)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            wedgeTensor {j} (I.1 ∪ J.1) K 1
              (wedgeTensor I.1 J.1 (I.1 ∪ J.1) (ω.1 I) (η.1 J)) :=
        Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
          sum_card_wedgeTensor_right {j} K I J 1 (ω.1 I) (η.1 J)

private lemma entanglementWedge_entanglementDiff_left_eq_smul {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (p q : ℕ) (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK : K.card = (p + 1) + q) :
    (entanglementWedge ρ (p + 1) q (entanglementDiff ρ p ω) η).1 ⟨K, hK⟩ =
      ((max p 1 : ℕ) : ℂ) • coboundaryWedgeSum ρ p q ω η K := by
  rw [entanglementWedge_coe]
  simp_rw [entanglementDiff_coe]
  rw [restrictOp_sum₂_wedgeTensor_restrictOp_left hρ]
  simp_rw [wedgeTensor_smul_left, ← Finset.smul_sum]
  rw [restrictOp_smul]; refine congrArg (((max p 1 : ℕ) : ℂ) • ·) ?_
  dsimp only [coboundaryWedgeSum]; refine congrArg (restrictOp (reducedDensity ρ K)) ?_
  simp_rw [sum_attach_wedgeTensor_erase_eq ρ ω, wedgeTensor_sum_left]
  calc (∑ I' : {I' : Finset (Fin n) // I'.card = p + 1},
        ∑ J : {J : Finset (Fin n) // J.card = q},
          ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
            wedgeTensor I'.1 J.1 K (wedgeTensor {j} I.1 I'.1 1 (ω.1 I)) (η.1 J))
      = ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            ∑ I' : {I' : Finset (Fin n) // I'.card = p + 1},
              wedgeTensor I'.1 J.1 K (wedgeTensor {j} I.1 I'.1 1 (ω.1 I)) (η.1 J) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext J; rw [Finset.sum_comm]
          arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j; rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            wedgeTensor {j} (I.1 ∪ J.1) K 1
              (wedgeTensor I.1 J.1 (I.1 ∪ J.1) (ω.1 I) (η.1 J)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦
          Finset.sum_congr rfl fun J _ ↦ ?_
        rw [sum_card_succ_wedgeTensor_left, wedgeTensor_assoc]

private lemma entanglementWedge_entanglementDiff_right_eq_smul {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (p q : ℕ) (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK : K.card = p + (q + 1)) :
    ((-1 : ℂ) ^ p) • (entanglementWedge ρ p (q + 1) ω (entanglementDiff ρ q η)).1 ⟨K, hK⟩ =
      ((max q 1 : ℕ) : ℂ) • coboundaryWedgeSum ρ p q ω η K := by
  rw [entanglementWedge_coe]
  simp_rw [entanglementDiff_coe]
  rw [restrictOp_sum₂_wedgeTensor_restrictOp_right hρ]
  simp_rw [wedgeTensor_smul_right, ← Finset.smul_sum]
  rw [restrictOp_smul, smul_comm ((-1 : ℂ) ^ p) ((max q 1 : ℕ) : ℂ)]
  refine congrArg (((max q 1 : ℕ) : ℂ) • ·) ?_
  rw [← restrictOp_smul]; dsimp only [coboundaryWedgeSum]
  refine congrArg (restrictOp (reducedDensity ρ K)) ?_
  simp_rw [sum_attach_wedgeTensor_erase_eq ρ η, wedgeTensor_sum_right, Finset.smul_sum]
  calc (∑ I : {I : Finset (Fin n) // I.card = p},
        ∑ J' : {J' : Finset (Fin n) // J'.card = q + 1},
          ∑ j : Fin n, ∑ J : {J : Finset (Fin n) // J.card = q},
            ((-1 : ℂ) ^ p) •
              wedgeTensor I.1 J'.1 K (ω.1 I) (wedgeTensor {j} J.1 J'.1 1 (η.1 J)))
      = ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            ((-1 : ℂ) ^ p) • ∑ J' : {J' : Finset (Fin n) // J'.card = q + 1},
              wedgeTensor I.1 J'.1 K (ω.1 I) (wedgeTensor {j} J.1 J'.1 1 (η.1 J)) := by
        simp_rw [Finset.smul_sum]
        conv_lhs =>
          arg 2; ext I; rw [Finset.sum_comm]
          arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ I : {I : Finset (Fin n) // I.card = p},
          ∑ J : {J : Finset (Fin n) // J.card = q},
            wedgeTensor {j} (I.1 ∪ J.1) K 1
              (wedgeTensor I.1 J.1 (I.1 ∪ J.1) (ω.1 I) (η.1 J)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦
          Finset.sum_congr rfl fun J _ ↦ ?_
        rw [sum_card_succ_wedgeTensor_right, ← wedgeTensor_assoc I.1 {j} J.1 K (ω.1 I) 1 (η.1 J),
          wedgeTensor_comm {j} I.1 (I.1 ∪ {j}) 1 (ω.1 I), Finset.card_singleton, one_mul, I.2,
          wedgeTensor_smul_left, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul, Finset.union_comm I.1 {j}, wedgeTensor_assoc]

/-- **Graded Leibniz Rule for the entanglement coboundary differential and wedge product**:
for any positive semidefinite state $\rho$, degrees $p, q \ge 1$, $\omega \in \Omega^p(\rho)$, and
$\eta \in \Omega^q(\rho)$,
$d^{p+q}(\omega \wedge \eta) = (d^p \omega) \wedge \eta + (-1)^p\,\omega \wedge (d^q \eta)$. -/
theorem entanglementDiff_entanglementWedge {ρ : FullOp α} (hρ : ρ.PosSemidef)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK : K.card = p + q + 1) (hK' : K.card = (p + 1) + q) :
    (entanglementDiff ρ (p + q) (entanglementWedge ρ p q ω η)).1 ⟨K, hK⟩ =
      (entanglementWedge ρ (p + 1) q (entanglementDiff ρ p ω) η).1 ⟨K, hK'⟩ +
        ((-1 : ℂ) ^ p) • (entanglementWedge ρ p (q + 1) ω (entanglementDiff ρ q η)).1 ⟨K, hK⟩ := by
  have hpq : 1 ≤ p + q := le_trans hp (Nat.le_add_right p q)
  rw [entanglementDiff_entanglementWedge_eq_smul hρ p q ω η K hK,
    entanglementWedge_entanglementDiff_left_eq_smul hρ p q ω η K hK',
    entanglementWedge_entanglementDiff_right_eq_smul hρ p q ω η K hK,
    Nat.max_eq_left hpq, Nat.max_eq_left hp, Nat.max_eq_left hq, Nat.cast_add, add_smul]

/-- Bundled form of the graded Leibniz rule via `entanglementFormCast`: for any positive
semidefinite state $\rho$ and degrees $p, q \ge 1$,
$d^{p+q}(\omega \wedge \eta) = (d^p \omega) \wedge \eta + (-1)^p\,\omega \wedge (d^q \eta)$. -/
theorem entanglementDiff_entanglementWedge_cast {ρ : FullOp α} (hρ : ρ.PosSemidef)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ω : EntanglementForm ρ p) (η : EntanglementForm ρ q) :
    entanglementDiff ρ (p + q) (entanglementWedge ρ p q ω η) =
      entanglementFormCast ρ (Nat.add_right_comm p 1 q)
          (entanglementWedge ρ (p + 1) q (entanglementDiff ρ p ω) η) +
        ((-1 : ℂ) ^ p) • entanglementWedge ρ p (q + 1) ω (entanglementDiff ρ q η) := by
  apply EntanglementForm.ext; intro ⟨K, hK⟩
  rw [Submodule.coe_add, Pi.add_apply, SetLike.val_smul, Pi.smul_apply, entanglementFormCast_coe]
  exact entanglementDiff_entanglementWedge hρ hp hq ω η K hK
    (hK.trans (Nat.add_right_comm p 1 q).symm)

/-- **General Coboundary-Wedge Shift Identity**: for any positive semidefinite state $\rho$,
degrees $p, q \in \mathbb{N}$ (including $p = 0$ or $q = 0$), $\eta \in \Omega^p(\rho)$, and
$\xi \in \Omega^q(\rho)$,
$\max(q, 1)\,((d^p \eta) \wedge \xi)_K = \max(p, 1)\,(-1)^p\,(\eta \wedge (d^q \xi))_K$. -/
theorem entanglementWedge_entanglementDiff_shift_coe {ρ : FullOp α} (hρ : ρ.PosSemidef)
    (p q : ℕ) (η : EntanglementForm ρ p) (ξ : EntanglementForm ρ q)
    (K : Finset (Fin n)) (hK₁ : K.card = (p + 1) + q) (hK₂ : K.card = p + (q + 1)) :
    ((max q 1 : ℕ) : ℂ) •
        (entanglementWedge ρ (p + 1) q (entanglementDiff ρ p η) ξ).1 ⟨K, hK₁⟩ =
      (((max p 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ p)) •
        (entanglementWedge ρ p (q + 1) η (entanglementDiff ρ q ξ)).1 ⟨K, hK₂⟩ := by
  rw [entanglementWedge_entanglementDiff_left_eq_smul hρ p q η ξ K hK₁,
    mul_smul, entanglementWedge_entanglementDiff_right_eq_smul hρ p q η ξ K hK₂,
    smul_smul, smul_smul, mul_comm ((max q 1 : ℕ) : ℂ)]

/-- **Coboundary-Wedge Shift Identity at Complementary Degrees $(k - 1, n - k)$**: for any positive
semidefinite state $\rho$, degree $1 \le k \le n$, $\eta \in \Omega^{k-1}(\rho)$, and
$\xi \in \Omega^{n-k}(\rho)$,
$\max(n - k, 1)\,((d^{k-1} \eta) \wedge \xi)_K =
\max(k - 1, 1)\,(-1)^{k-1}\,(\eta \wedge (d^{n-k} \xi))_K$ on $K = \mathrm{Finset.univ}$. -/
theorem entanglementWedge_entanglementDiff_left_coe {ρ : FullOp α} (hρ : ρ.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (η : EntanglementForm ρ (k - 1)) (ξ : EntanglementForm ρ (n - k))
    (K : Finset (Fin n)) (hK₁ : K.card = k + (n - k)) (hK₂ : K.card = (k - 1) + (n - k + 1)) :
    ((max (n - k) 1 : ℕ) : ℂ) •
        (entanglementWedge ρ k (n - k)
          (entanglementFormCast ρ (Nat.sub_add_cancel hk) (entanglementDiff ρ (k - 1) η))
          ξ).1 ⟨K, hK₁⟩ =
      (((max (k - 1) 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k - 1))) •
        (entanglementWedge ρ (k - 1) (n - k + 1) η (entanglementDiff ρ (n - k) ξ)).1 ⟨K, hK₂⟩ := by
  have hKuniv : K = Finset.univ :=
    Finset.eq_univ_of_card K (by rw [hK₁, Nat.add_sub_of_le hkn, Fintype.card_fin])
  subst hKuniv
  have hK₁' : (Finset.univ : Finset (Fin n)).card = (k - 1 + 1) + (n - k) := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rw [entanglementWedge_cast_left ρ (Nat.sub_add_cancel hk) (n - k)
    (entanglementDiff ρ (k - 1) η) ξ Finset.univ hK₁ hK₁']
  exact entanglementWedge_entanglementDiff_shift_coe hρ (k - 1) (n - k) η ξ Finset.univ hK₁' hK₂

/-- Specialization of `entanglementWedge_entanglementDiff_left_coe` directly to `Finset.univ` for
$1 \le k \le n$. -/
theorem entanglementWedge_entanglementDiff_left_univ {ρ : FullOp α} (hρ : ρ.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (η : EntanglementForm ρ (k - 1)) (ξ : EntanglementForm ρ (n - k)) :
    ((max (n - k) 1 : ℕ) : ℂ) •
        (entanglementWedge ρ k (n - k)
          (entanglementFormCast ρ (Nat.sub_add_cancel hk) (entanglementDiff ρ (k - 1) η))
          ξ).1 ⟨Finset.univ, by simp [Nat.add_sub_of_le hkn]⟩ =
      (((max (k - 1) 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k - 1))) •
        (entanglementWedge ρ (k - 1) (n - k + 1) η (entanglementDiff ρ (n - k) ξ)).1
          ⟨Finset.univ, by simp; omega⟩ :=
  entanglementWedge_entanglementDiff_left_coe hρ hk hkn η ξ Finset.univ
    (by simp [Nat.add_sub_of_le hkn]) (by simp; omega)

end EntanglementWedgeProduct
end Papers.arxiv_2410_12529
