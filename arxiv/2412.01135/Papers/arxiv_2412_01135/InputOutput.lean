module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.SinkForests

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Incoming-Forest Expansion of Input-Output Equations

Proof of the graphical incoming-forest formula for the left-hand and right-hand coefficients of the
input-output equation of a single-input, single-output linear compartmental model (`ioCoeffC` and
`ioCoeffDAt`), connecting `LinearCompartmentalModel` via `SinkForests.lean` to the Directed
Matrix-Tree and adjugate theorems in `PaperLib.Probability.WentzellGraph.Basic` under standard
Lean axioms, for Cashous Bortner, John Gilliana, Dev Patel, and Zaia Tamras, *Graph-Based Proofs
of Indistinguishability of Linear Compartmental Models* (`arXiv:2412.01135`, submitted
2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffC_eq_sum_incomingForests`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.ioCoeffDAt_eq_sum_incomingForestsPath`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.satisfiesInputOutputODE_of_incomingForests`

## Source correspondence

- `indist-ug.tex`:
  - Theorem 2.2 / Theorem 3.1 from `\cite{aim}`:
    `ioCoeffC_eq_sum_incomingForests`, `ioCoeffDAt_eq_sum_incomingForestsPath`, and
    `satisfiesInputOutputODE_of_incomingForests`. Notice that `ioCoeffC_eq_sum_incomingForests`
    holds for all `i ≤ Fintype.card V` (including `i = Fintype.card V`), and
    `ioCoeffDAt_eq_sum_incomingForestsPath` holds for all `i < Fintype.card V` (including
    `i = Fintype.card V - 1`, giving `1` when `vIn = vOut` and `0` when `vIn ≠ vOut`).

## Formalization Notes

- None.
-/

public section

open scoped BigOperators Graph Matrix
open PaperLib

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

section CharpolyExpansion

private lemma det_submatrix_sinkSet {V : Type*} [Fintype V] [DecidableEq V]
    (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] (S : Finset V) :
    ((-((M.universalMatrix R)ᵀ)).submatrix (Subtype.val : S → V) Subtype.val).det =
      ∑ g ∈ ProbabilityTheory.wGraphFinset (sinkSet S),
        ProbabilityTheory.wGraphWeight (M.assocWeightMatrix R) (sinkSet S) g := by
  rw [← ProbabilityTheory.det_directedLaplacian_submatrix (M.assocWeightMatrix R) (sinkSet S),
    ← Matrix.det_submatrix_equiv_self (notMemSinkSetEquiv S).symm]
  congr 1; refine Matrix.ext fun u v ↦ ?_
  have h1 := congrArg (fun Q : Matrix V V (MvPolynomial M.Param R) ↦ Q u.1 v.1)
    (neg_universalMatrix_transpose_eq M R)
  simpa [Matrix.submatrix_apply] using h1

/-- Left-hand input-output coefficient `M.ioCoeffC R i` (`i ≤ Fintype.card V`) equals the sum of
productivities over `(Fintype.card V - i)`-edge incoming forests of `M.associatedGraph`. -/
theorem ioCoeffC_eq_sum_incomingForests {V : Type*} [Fintype V] (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {i : ℕ} (hi : i ≤ Fintype.card V) :
    M.ioCoeffC R i =
      ∑ F ∈ incomingForests M.associatedGraph (Fintype.card V - i),
        productivity (M.associatedEdgeWeight R) F := by
  classical
  let k := Fintype.card V - i
  have hi_eq : Fintype.card V - k = i := by omega
  rw [ioCoeffC_def]
  conv_lhs => rw [← hi_eq]
  rw [Matrix.charpoly_coeff_eq_sum_minors (M.universalMatrix R) k (by omega), Finset.mul_sum]
  have hdet_eq : ∀ S ∈ Finset.univ.powersetCard k,
      (-1 : MvPolynomial M.Param R) ^ k *
          ((M.universalMatrix R).submatrix (Subtype.val : S → V) Subtype.val).det =
        ∑ g ∈ ProbabilityTheory.wGraphFinset (sinkSet S),
          ProbabilityTheory.wGraphWeight (M.assocWeightMatrix R) (sinkSet S) g := by
    intro S hS
    have hcard : Fintype.card S = k := by simpa using (Finset.mem_powersetCard.mp hS).2
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, ← det_submatrix_sinkSet M R S,
      show (-((M.universalMatrix R)ᵀ)).submatrix (Subtype.val : S → V) Subtype.val =
        -(((M.universalMatrix R)ᵀ).submatrix (Subtype.val : S → V) Subtype.val) from rfl,
      Matrix.det_neg, hcard]
  rw [Finset.sum_congr rfl hdet_eq]
  refine sum_sigma_wGraph_eq_sum_incomingForests M.associatedGraph
    (fun y ↦ by simp) (M.associatedEdgeWeight R) (M.assocWeightMatrix R)
    (fun x y hne ↦ ⟨fun _ ↦ assocWeightMatrix_ne hne, fun hadj ↦ by
      rw [assocWeightMatrix_ne hne]
      rcases x with _ | u <;> rcases y with _ | v
      · simp
      · simp
      · simp at hadj; simp [hadj]
      · simp at hadj; simp [hadj]⟩)
    k (Finset.univ.powersetCard k)
    (fun S ↦ ProbabilityTheory.wGraphFinset (sinkSet S)) (fun _ ↦ Finset.Subset.rfl)
    (incomingForests M.associatedGraph k) (fun _ hF ↦ hF) ?_ ?_
  · intro S hS g hgW hadj
    have hcard_S : S.card = k := (Finset.mem_powersetCard.mp hS).2
    exact iff_of_true hgW (image_isIncomingForest_of_isWGraph M.associatedGraph hcard_S
      (ProbabilityTheory.mem_wGraphFinset.mp hgW) hadj)
  · intro F hF
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    simpa using card_filter_fst_eq_card_of_isIncomingForest (fun y ↦ by simp) hF

end CharpolyExpansion

section AdjugateExpansion

private noncomputable def rowChoiceMatrix {V R' : Type*} [DecidableEq V] (s : Finset V)
    (A₀ : Matrix V V R') (u₁ u₂ : V → V → R') (T : Finset V) : Matrix V V R' :=
  Matrix.of fun i ↦ if i ∈ s then (if i ∈ T then u₁ i else u₂ i) else A₀ i

private lemma det_eq_sum_powerset_rowChoiceMatrix {V R' : Type*} [Fintype V] [DecidableEq V]
    [CommRing R'] (s : Finset V) (A₀ : Matrix V V R') (u₁ u₂ : V → V → R')
    (hA : ∀ i ∈ s, A₀ i = u₁ i + u₂ i) :
    A₀.det = ∑ T ∈ s.powerset, (rowChoiceMatrix s A₀ u₁ u₂ T).det := by
  induction s using Finset.induction_on generalizing A₀ with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    congr 1
  | @insert a s ha ih =>
    have hAs : A₀ = A₀.updateRow a (u₁ a + u₂ a) := by
      ext r c; by_cases hr : r = a <;> simp [hr, hA a (Finset.mem_insert_self a s)]
    have hsplit : A₀.det =
        (A₀.updateRow a (u₁ a)).det + (A₀.updateRow a (u₂ a)).det := by
      conv_lhs => rw [hAs]
      exact Matrix.det_updateRow_add A₀ a (u₁ a) (u₂ a)
    have ih₁ := ih (A₀.updateRow a (u₁ a)) fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hne, hA i (Finset.mem_insert_of_mem hi)]
    have ih₂ := ih (A₀.updateRow a (u₂ a)) fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hne, hA i (Finset.mem_insert_of_mem hi)]
    have hrc₁ : ∀ T ∈ s.powerset, rowChoiceMatrix s (A₀.updateRow a (u₁ a)) u₁ u₂ T =
        rowChoiceMatrix (insert a s) A₀ u₁ u₂ (insert a T) := fun T _ ↦ by
      ext r c; by_cases hr : r = a
      · subst hr; simp [rowChoiceMatrix, ha]
      · simp [rowChoiceMatrix, hr]
    have hrc₂ : ∀ T ∈ s.powerset, rowChoiceMatrix s (A₀.updateRow a (u₂ a)) u₁ u₂ T =
        rowChoiceMatrix (insert a s) A₀ u₁ u₂ T := fun T hT ↦ by
      ext r c; by_cases hr : r = a
      · subst hr; have hna : r ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        simp [rowChoiceMatrix, ha, hna]
      · simp [rowChoiceMatrix, hr]
    have himg : ∑ T ∈ s.powerset, (rowChoiceMatrix (insert a s) A₀ u₁ u₂ (insert a T)).det =
        ∑ T ∈ s.powerset.image (insert a), (rowChoiceMatrix (insert a s) A₀ u₁ u₂ T).det := by
      symm
      refine Finset.sum_image fun T₁ h₁ T₂ h₂ (heq : insert a T₁ = insert a T₂) ↦ ?_
      have h1a : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
      have h2a : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
      simpa [Finset.erase_insert h1a, Finset.erase_insert h2a] using
        congrArg (fun U ↦ U.erase a) heq
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT him
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp him
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
    rw [hsplit, ih₁, ih₂, Finset.sum_congr rfl fun T hT ↦ congrArg Matrix.det (hrc₁ T hT),
      Finset.sum_congr rfl fun T hT ↦ congrArg Matrix.det (hrc₂ T hT),
      Finset.powerset_insert, Finset.sum_union hdisj, add_comm, himg]

private noncomputable def scalarChoiceMatrix {V R' : Type*} [DecidableEq V] [CommRing R']
    (N : Matrix V V R') (vIn vOut : V) (T : Finset V) : Matrix V V R' :=
  Matrix.of fun i ↦ if i = vOut then Pi.single vIn 1 else
    if i ∈ T then (-N) i else Pi.single i 1

private lemma coeff_adjugate_charmatrix_eq_sum {V R' : Type*} [Fintype V] [DecidableEq V]
    [CommRing R'] (N : Matrix V V R') (vIn vOut : V) {k : ℕ} (hk : k < Fintype.card V) :
    (N.charmatrix.adjugate vOut vIn).coeff k =
      ∑ T ∈ (Finset.univ.erase vOut).powersetCard (Fintype.card V - k - 1),
        (scalarChoiceMatrix (Nᵀ) vIn vOut T).det := by
  let s := Finset.univ.erase vOut
  let M := Nᵀ
  have htr : N.charmatrix.adjugate vOut vIn = (M.charmatrix.adjugate vIn vOut) := by
    have h := congrArg (fun Q : Matrix V V (Polynomial R') ↦ Q vIn vOut)
      (Matrix.adjugate_transpose N.charmatrix)
    have hcm : (N.charmatrix)ᵀ = M.charmatrix := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [M, Matrix.charmatrix, hij, eq_comm]
    rw [Matrix.transpose_apply] at h; rw [h, hcm]
  rw [htr, Matrix.adjugate_apply]
  let u₁ : V → V → Polynomial R' := fun i ↦ (-M).map Polynomial.C i
  let u₂ : V → V → Polynomial R' := fun i ↦ (Polynomial.X : Polynomial R') • Pi.single i 1
  have hrow : ∀ i ∈ s, (M.charmatrix.updateRow vOut (Pi.single vIn 1)) i = u₁ i + u₂ i := by
    intro i hi
    have hne : i ≠ vOut := (Finset.mem_erase.mp hi).1
    ext j
    rw [Matrix.updateRow_ne hne]
    by_cases hij : i = j
    · subst hij; simp [u₁, u₂, M, Matrix.charmatrix]; ring
    · simp [u₁, u₂, M, Matrix.charmatrix, hij, Ne.symm hij]
  rw [det_eq_sum_powerset_rowChoiceMatrix s _ u₁ u₂ hrow, Polynomial.finsetSum_coeff]
  have hterm : ∀ T ∈ s.powerset,
      ((rowChoiceMatrix s (M.charmatrix.updateRow vOut (Pi.single vIn 1)) u₁ u₂ T).det).coeff k =
        if T.card = Fintype.card V - k - 1 then (scalarChoiceMatrix M vIn vOut T).det else 0 := by
    intro T hT
    have hTs : T ⊆ s := Finset.mem_powerset.mp hT
    let d : V → Polynomial R' := fun i ↦ if i ∈ s \ T then Polynomial.X else 1
    have hmat : rowChoiceMatrix s (M.charmatrix.updateRow vOut (Pi.single vIn 1)) u₁ u₂ T =
        Matrix.diagonal d * (scalarChoiceMatrix M vIn vOut T).map Polynomial.C := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.diagonal_mul]
      by_cases hi_v : i = vOut
      · subst hi_v
        have hns : i ∉ s := Finset.notMem_erase i Finset.univ
        have hiT : i ∉ T := fun h ↦ hns (hTs h)
        have hsd : i ∉ s \ T := fun h ↦ hns (Finset.mem_sdiff.mp h).1
        simp only [rowChoiceMatrix, scalarChoiceMatrix, d, hns, ↓reduceIte, hsd,
          Matrix.updateRow_self, Matrix.map_apply, one_mul, Matrix.of_apply]
        by_cases hj : j = vIn <;> simp [hj]
      · have his : i ∈ s := Finset.mem_erase.mpr ⟨hi_v, Finset.mem_univ _⟩
        by_cases hiT : i ∈ T
        · have hsd : i ∉ s \ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hiT
          simp [rowChoiceMatrix, scalarChoiceMatrix, d, his, hiT, hi_v, u₁]
        · have hsd : i ∈ s \ T := Finset.mem_sdiff.mpr ⟨his, hiT⟩
          simp only [rowChoiceMatrix, scalarChoiceMatrix, d, his, hiT, hsd, hi_v,
            ↓reduceIte, Matrix.of_apply, Matrix.map_apply, u₂, Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j <;> simp [hij]
    have hprod_d : ∏ i : V, d i = (Polynomial.X : Polynomial R') ^ (s \ T).card := by
      calc ∏ i : V, d i = ∏ i ∈ Finset.univ, if i ∈ s \ T then (Polynomial.X : Polynomial R') else 1
          := rfl
        _ = (Polynomial.X : Polynomial R') ^ (s \ T).card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have hdet_poly :
        (rowChoiceMatrix s (M.charmatrix.updateRow vOut (Pi.single vIn 1)) u₁ u₂ T).det =
          Polynomial.C (scalarChoiceMatrix M vIn vOut T).det *
            (Polynomial.X : Polynomial R') ^ (s \ T).card := by
      have hmap_det : ((scalarChoiceMatrix M vIn vOut T).map Polynomial.C).det =
          Polynomial.C (scalarChoiceMatrix M vIn vOut T).det := by
        simpa [RingHom.mapMatrix_apply] using
          (RingHom.map_det Polynomial.C (scalarChoiceMatrix M vIn vOut T)).symm
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, hprod_d, hmap_det, mul_comm]
    have hcard_sdiff : (s \ T).card = Fintype.card V - 1 - T.card := by
      rw [Finset.card_sdiff_of_subset hTs, Finset.card_erase_of_mem (Finset.mem_univ vOut),
        Finset.card_univ]
    rw [hdet_poly, hcard_sdiff, Polynomial.coeff_C_mul_X_pow]
    have hcard_le : T.card ≤ Fintype.card V - 1 := by
      have := Finset.card_le_card hTs
      rwa [Finset.card_erase_of_mem (Finset.mem_univ vOut), Finset.card_univ] at this
    by_cases hck : Fintype.card V - 1 - T.card = k
    · have hc : T.card = Fintype.card V - k - 1 := by omega
      rw [ite_eq_left hck.symm, ite_eq_left hc]
    · have hc : T.card ≠ Fintype.card V - k - 1 := by omega
      rw [ite_eq_right (Ne.symm hck), ite_eq_right hc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1; ext T; simp [Finset.mem_powersetCard]; tauto

private lemma det_scalarChoiceMatrix_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] {vOut : V}
    (hOut : M.outputs = {vOut}) {T : Finset V} (hT : T ⊆ Finset.univ.erase vOut) :
    (scalarChoiceMatrix ((M.universalMatrix R)ᵀ) vOut vOut T).det =
      ∑ g ∈ ProbabilityTheory.wGraphPathFinset (sinkSet T) (some vOut) (some vOut),
        ProbabilityTheory.wGraphWeight (M.assocWeightStarMatrix R) (sinkSet T) g := by
  let B := scalarChoiceMatrix ((M.universalMatrix R)ᵀ) vOut vOut T
  have hvOut_notT : vOut ∉ T := fun h ↦ (Finset.mem_erase.mp (hT h)).1 rfl
  have hsome_mem : some vOut ∈ sinkSet T := (mem_sinkSet_some T vOut).mpr hvOut_notT
  rw [ProbabilityTheory.wGraphPathFinset_self_of_mem hsome_mem,
    ← ProbabilityTheory.det_directedLaplacian_submatrix (M.assocWeightStarMatrix R) (sinkSet T)]
  have htri : B.det =
      (B.toSquareBlockProp (· ∈ T)).det * (B.toSquareBlockProp (fun i ↦ ¬ i ∈ T)).det := by
    convert Matrix.twoBlockTriangular_det B (· ∈ T) fun i hi j hj ↦ by
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      by_cases hiv : i = vOut
      · subst hiv
        have hjv : j ≠ i := fun h ↦ hvOut_notT (h ▸ hj)
        simp [B, scalarChoiceMatrix, hjv]
      · simp [B, scalarChoiceMatrix, hiv, hi, hij.symm]
  have hblock1 : (B.toSquareBlockProp (· ∈ T)).det =
      ((ProbabilityTheory.directedLaplacian (M.assocWeightStarMatrix R)).submatrix
        (Subtype.val : {x : Option V // x ∉ sinkSet T} → Option V) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self (notMemSinkSetEquiv T).symm]
    congr 1; refine Matrix.ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    have huv_out : u ≠ vOut := fun h ↦ hvOut_notT (h ▸ hu)
    change B u v = ProbabilityTheory.directedLaplacian (M.assocWeightStarMatrix R)
      ((notMemSinkSetEquiv T).symm ⟨u, hu⟩).1 ((notMemSinkSetEquiv T).symm ⟨v, hv⟩).1
    rw [notMemSinkSetEquiv_symm_val, notMemSinkSetEquiv_symm_val]
    have hB : B u v = (-((M.universalMatrix R)ᵀ)) u v := by
      simp [B, scalarChoiceMatrix, huv_out, hu]
    rw [hB]
    exact neg_universalMatrix_transpose_apply_of_notMem M R fun w hw ↦ by
      have hwe : w = vOut := by simpa [hOut] using hw
      exact hwe ▸ huv_out
  have hblock2 : (B.toSquareBlockProp (fun i ↦ ¬ i ∈ T)).det = 1 := by
    have h_eq : B.toSquareBlockProp (fun i ↦ ¬ i ∈ T) = 1 := by
      refine Matrix.ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
      change B u v = (1 : Matrix {i : V // ¬ i ∈ T} {i : V // ¬ i ∈ T} _) ⟨u, hu⟩ ⟨v, hv⟩
      by_cases huv : u = v
      · subst huv
        by_cases hu_out : u = vOut <;> simp [B, scalarChoiceMatrix, hu_out, hu]
      · have hne_sub : (⟨u, hu⟩ : {i : V // ¬ i ∈ T}) ≠ ⟨v, hv⟩ :=
          fun h ↦ huv (congrArg Subtype.val h)
        rw [Matrix.one_apply_ne hne_sub]
        by_cases hu_out : u = vOut
        · subst hu_out; simp [B, scalarChoiceMatrix, Pi.single_eq_of_ne (Ne.symm huv)]
        · simp [B, scalarChoiceMatrix, hu_out, hu, Pi.single_eq_of_ne (Ne.symm huv)]
    rw [h_eq, Matrix.det_one]
  rw [htri, hblock1, hblock2, mul_one]

private lemma det_scalarChoiceMatrix_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] {vIn vOut : V} (hne : vIn ≠ vOut)
    (hOut : M.outputs = {vOut}) {T : Finset V} (hT : T ⊆ Finset.univ.erase vOut) :
    (scalarChoiceMatrix ((M.universalMatrix R)ᵀ) vIn vOut T).det =
      if vIn ∈ T then
        ∑ g ∈ ProbabilityTheory.wGraphPathFinset (sinkSet T) (some vIn) (some vOut),
          ProbabilityTheory.wGraphWeight (M.assocWeightStarMatrix R) (sinkSet T) g
      else 0 := by
  let B := scalarChoiceMatrix ((M.universalMatrix R)ᵀ) vIn vOut T
  by_cases hvIn : vIn ∈ T
  · simp only [hvIn, ↓reduceIte]
    let S := insert vOut T
    have hvOut_notT : vOut ∉ T := fun h ↦ (Finset.mem_erase.mp (hT h)).1 rfl
    have htri : B.det =
        (B.toSquareBlockProp (· ∈ S)).det * (B.toSquareBlockProp (fun i ↦ ¬ i ∈ S)).det := by
      convert Matrix.twoBlockTriangular_det B (· ∈ S) fun i hi j hj ↦ by
        have hi_out : i ≠ vOut := fun h ↦ hi (h ▸ Finset.mem_insert_self vOut T)
        have hi_T : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [B, scalarChoiceMatrix, hi_out, hi_T, hij.symm]
    have hblock2 : (B.toSquareBlockProp (fun i ↦ ¬ i ∈ S)).det = 1 := by
      have h_eq : B.toSquareBlockProp (fun i ↦ ¬ i ∈ S) = 1 := by
        refine Matrix.ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
        have hu_out : u ≠ vOut := fun h ↦ hu (h ▸ Finset.mem_insert_self vOut T)
        have hu_T : u ∉ T := fun h ↦ hu (Finset.mem_insert_of_mem h)
        change B u v = (1 : Matrix {i : V // ¬ i ∈ S} {i : V // ¬ i ∈ S} _) ⟨u, hu⟩ ⟨v, hv⟩
        by_cases huv : u = v
        · subst huv; simp [B, scalarChoiceMatrix, hu_out, hu_T]
        · have hne_sub : (⟨u, hu⟩ : {i : V // ¬ i ∈ S}) ≠ ⟨v, hv⟩ :=
            fun h ↦ huv (congrArg Subtype.val h)
          rw [Matrix.one_apply_ne hne_sub]
          simp [B, scalarChoiceMatrix, hu_out, hu_T, Pi.single_eq_of_ne (Ne.symm huv)]
      rw [h_eq, Matrix.det_one]
    let e := notMemSinkSetEquiv S
    let L := (ProbabilityTheory.directedLaplacian (M.assocWeightStarMatrix R)).submatrix
      (Subtype.val : {x : Option V // x ∉ sinkSet S} → Option V)
      (Subtype.val : {x : Option V // x ∉ sinkSet S} → Option V)
    let u₀ : {x : Option V // x ∉ sinkSet S} := e.symm ⟨vIn, Finset.mem_insert_of_mem hvIn⟩
    let v₀ : {x : Option V // x ∉ sinkSet S} := e.symm ⟨vOut, Finset.mem_insert_self vOut T⟩
    have hu₀_val : u₀.1 = some vIn := notMemSinkSetEquiv_symm_val S _
    have hv₀_val : v₀.1 = some vOut := notMemSinkSetEquiv_symm_val S _
    have he_u₀ : (e u₀).1 = vIn :=
      congrArg Subtype.val (e.apply_symm_apply ⟨vIn, Finset.mem_insert_of_mem hvIn⟩)
    have he_v₀ : (e v₀).1 = vOut :=
      congrArg Subtype.val (e.apply_symm_apply ⟨vOut, Finset.mem_insert_self vOut T⟩)
    have hblock1 : (B.toSquareBlockProp (· ∈ S)).det = L.adjugate u₀ v₀ := by
      rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e]
      congr 1; refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.submatrix_apply]
      change B (e a).1 (e b).1 = (L.updateRow v₀ (Pi.single u₀ 1)) a b
      by_cases hav : a = v₀
      · subst hav
        rw [Matrix.updateRow_self, he_v₀]
        simp only [B, scalarChoiceMatrix, ↓reduceIte, Matrix.of_apply]
        by_cases hbu : b = u₀
        · subst hbu; simp [he_u₀]
        · have hne_b : (e b).1 ≠ vIn := fun h ↦
            hbu (e.injective (Subtype.ext (h.trans he_u₀.symm)))
          simp [Pi.single_eq_of_ne hbu, Pi.single_eq_of_ne hne_b]
      · have ha_out : (e a).1 ≠ vOut := fun h ↦
          hav (e.injective (Subtype.ext (h.trans he_v₀.symm)))
        have ha_T : (e a).1 ∈ T := (Finset.mem_insert.mp (e a).2).resolve_left ha_out
        rw [Matrix.updateRow_ne hav]
        change B (e a).1 (e b).1 = L a b
        have hB : B (e a).1 (e b).1 = (-((M.universalMatrix R)ᵀ)) (e a).1 (e b).1 := by
          simp [B, scalarChoiceMatrix, ha_out, ha_T]
        have he_a : a.1 = some (e a).1 := (some_notMemSinkSetEquiv_val S a).symm
        have he_b : b.1 = some (e b).1 := (some_notMemSinkSetEquiv_val S b).symm
        rw [hB, neg_universalMatrix_transpose_apply_of_notMem M R fun w hw ↦ by
          have hwe : w = vOut := by simpa [hOut] using hw
          exact hwe ▸ ha_out]
        simp only [L, Matrix.submatrix_apply, he_a, he_b]
    rw [htri, hblock2, mul_one, hblock1,
      ProbabilityTheory.adjugate_directedLaplacian_submatrix (M.assocWeightStarMatrix R) (sinkSet S)
        u₀ v₀, hu₀_val, hv₀_val, insert_some_sinkSet_insert hvOut_notT]
  · simp only [hvIn, ↓reduceIte]
    exact Matrix.det_zero_of_row_eq hne (by
      ext j; simp [scalarChoiceMatrix, hne, hvIn])

/-- Right-hand input-output coefficient `M.ioCoeffDAt R vIn vOut i` (`i < Fintype.card V`) for a
model with single output `M.outputs = {vOut}` equals the sum of productivities over
`(Fintype.card V - i - 1)`-edge incoming forests of `M.associatedGraphStar` containing a directed
path from `some vIn` to `some vOut`. -/
theorem ioCoeffDAt_eq_sum_incomingForestsPath {V : Type*} [Fintype V]
    (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] {vIn vOut : V}
    (hOut : M.outputs = {vOut}) {i : ℕ} (hi : i < Fintype.card V) :
    M.ioCoeffDAt R vIn vOut i =
      ∑ F ∈ incomingForestsPath M.associatedGraphStar (Fintype.card V - i - 1)
        (some vIn) (some vOut), productivity (M.associatedEdgeWeight R) F := by
  classical
  let k := Fintype.card V - i - 1
  rw [ioCoeffDAt_def]
  rw [coeff_adjugate_charmatrix_eq_sum (M.universalMatrix R) vIn vOut hi]
  have hP_star : ∀ x y : Option V, x ≠ y →
      (M.associatedGraphStar.Adj x y →
        M.assocWeightStarMatrix R x y = M.associatedEdgeWeight R (x, y)) ∧
      (¬ M.associatedGraphStar.Adj x y → M.assocWeightStarMatrix R x y = 0) := by
    intro x y hne
    refine ⟨fun hadj ↦ assocWeightStarMatrix_ne hne (associatedGraphStar_adj M x y |>.mp hadj).2,
      fun hnot ↦ ?_⟩
    by_cases hx : ∀ v ∈ M.outputs, x ≠ some v
    · rw [assocWeightStarMatrix_ne hne hx]
      have hnot_g : ¬ M.associatedGraph.Adj x y := fun h ↦
        hnot ((associatedGraphStar_adj M x y).mpr ⟨h, hx⟩)
      rcases x with _ | u <;> rcases y with _ | w
      · simp
      · simp
      · simp at hnot_g; simp [hnot_g]
      · simp at hnot_g; simp [hnot_g]
    · push Not at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact assocWeightStarMatrix_apply_of_mem R hv y
  have hD_none : ∀ y, ¬ M.associatedGraphStar.Adj none y := fun y h ↦ by simp at h
  by_cases hiv : vIn = vOut
  · subst hiv
    rw [Finset.sum_congr rfl fun T hT ↦
      det_scalarChoiceMatrix_eq_of_eq M R hOut (Finset.mem_powersetCard.mp hT).1]
    refine sum_sigma_wGraph_eq_sum_incomingForests M.associatedGraphStar hD_none
      (M.associatedEdgeWeight R) (M.assocWeightStarMatrix R) hP_star k
      ((Finset.univ.erase vIn).powersetCard k)
      (fun S ↦ ProbabilityTheory.wGraphPathFinset (sinkSet S) (some vIn) (some vIn))
      (fun _ ↦ ProbabilityTheory.wGraphPathFinset_subset _ _ _)
      (incomingForestsPath M.associatedGraphStar k (some vIn) (some vIn))
      (fun F hF ↦ (mem_incomingForestsPath.mp hF).1) ?_ ?_
    · intro S hS g hgW hadj
      have hSn : S ⊆ Finset.univ.erase vIn := (Finset.mem_powersetCard.mp hS).1
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hv_notS : vIn ∉ S := fun h ↦ (Finset.mem_erase.mp (hSn h)).1 rfl
      have hsome_mem : some vIn ∈ sinkSet S := (mem_sinkSet_some S vIn).mpr hv_notS
      rw [ProbabilityTheory.wGraphPathFinset_self_of_mem hsome_mem]
      refine iff_of_true hgW (mem_incomingForestsPath.mpr
        ⟨image_isIncomingForest_of_isWGraph M.associatedGraphStar hcard
          (ProbabilityTheory.mem_wGraphFinset.mp hgW) hadj,
          DirectedMultigraph.ReachesIn.refl _ _ _⟩)
    · intro F hF
      have hF_in := (mem_incomingForestsPath.mp hF).1
      obtain ⟨hFsub, _, _⟩ := mem_incomingForests.mp hF_in
      refine Finset.mem_powersetCard.mpr
        ⟨fun u hu ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h_eq
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hu).2
        have hnot := ((associatedGraphStar_adj M (some u) y).mp (mem_arcFinset.mp (hFsub hy))).2
          vIn (hOut ▸ Finset.mem_singleton_self vIn)
        exact hnot (congrArg some h_eq)
      · simpa using card_filter_fst_eq_card_of_isIncomingForest hD_none hF_in
  · rw [Finset.sum_congr rfl fun T hT ↦
      det_scalarChoiceMatrix_eq_of_ne M R hiv hOut (Finset.mem_powersetCard.mp hT).1,
      ← Finset.sum_filter]
    refine sum_sigma_wGraph_eq_sum_incomingForests M.associatedGraphStar hD_none
      (M.associatedEdgeWeight R) (M.assocWeightStarMatrix R) hP_star k
      (((Finset.univ.erase vOut).powersetCard k).filter (fun S ↦ vIn ∈ S))
      (fun S ↦ ProbabilityTheory.wGraphPathFinset (sinkSet S) (some vIn) (some vOut))
      (fun _ ↦ ProbabilityTheory.wGraphPathFinset_subset _ _ _)
      (incomingForestsPath M.associatedGraphStar k (some vIn) (some vOut))
      (fun F hF ↦ (mem_incomingForestsPath.mp hF).1) ?_ ?_
    · intro S hS g hgW hadj
      obtain ⟨hS_pow, _⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSn, hcard⟩ := Finset.mem_powersetCard.mp hS_pow
      have hv_notS : vOut ∉ S := fun h ↦ (Finset.mem_erase.mp (hSn h)).1 rfl
      have hsome_mem : some vOut ∈ sinkSet S := (mem_sinkSet_some S vOut).mpr hv_notS
      have hg_is := ProbabilityTheory.mem_wGraphFinset.mp hgW
      rw [ProbabilityTheory.mem_wGraphPathFinset, mem_incomingForestsPath]
      refine ⟨fun ⟨_, hsink⟩ ↦ ⟨image_isIncomingForest_of_isWGraph M.associatedGraphStar hcard
          hg_is hadj, reachesIn_of_wGraphSink_eq hg_is (fun x hx ↦
            Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx)) hsome_mem hsink⟩,
        fun ⟨_, hreach⟩ ↦ ⟨hg_is, wGraphSink_eq_of_reachesIn hg_is (fun e he ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; rfl) hsome_mem hreach⟩⟩
    · intro F hF
      obtain ⟨hF_in, hreach⟩ := mem_incomingForestsPath.mp hF
      obtain ⟨hFsub, _, _⟩ := mem_incomingForests.mp hF_in
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun u hu ↦
        Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
      · intro h_eq
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hu).2
        have hnot := ((associatedGraphStar_adj M (some u) y).mp (mem_arcFinset.mp (hFsub hy))).2
          vOut (hOut ▸ Finset.mem_singleton_self vOut)
        exact hnot (congrArg some h_eq)
      · simpa using card_filter_fst_eq_card_of_isIncomingForest hD_none hF_in
      · have hhead := Relation.ReflTransGen.cases_head
          ((DirectedMultigraph.reachesIn_def _ _ _ _).mp hreach)
        rcases hhead with heq | ⟨w, ⟨e, heF, hs, _⟩, _⟩
        · exact (hiv (Option.some.inj heq)).elim
        · simp only [pairMultigraph_src] at hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, ?_⟩
          rw [← hs]; exact heF

end AdjugateExpansion

section InputOutputODETheorem

variable {V : Type*} [Fintype V]

/-- **Graphical Input-Output Equation**: for any single-input, single-output linear compartmental
model (`M.inputs = {vIn}`, `M.outputs = {vOut}`), every $C^n$ trajectory `(x, u, y)`
(`n = Fintype.card V`) satisfies `SatisfiesInputOutputODE` whose coefficients `c_i` and `d_i` are
the incoming-forest productivity sums over `M.associatedGraph` and `M.associatedGraphStar`. -/
theorem satisfiesInputOutputODE_of_incomingForests {M : LinearCompartmentalModel V} {vIn vOut : V}
    {a : M.Param → ℝ} {x u y : ℝ → V → ℝ} (hIn : M.inputs = {vIn}) (hOut : M.outputs = {vOut})
    (htraj : M.IsCompartmentalTrajectory a x u y)
    (hx : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ x t i))
    (hu : ∀ i, ContDiff ℝ (Fintype.card V) (fun t ↦ u t i)) :
    SatisfiesInputOutputODE (Fintype.card V)
      (fun i ↦ MvPolynomial.eval a (∑ F ∈ incomingForests M.associatedGraph
        (Fintype.card V - i), productivity (M.associatedEdgeWeight ℝ) F))
      (fun i ↦ MvPolynomial.eval a (∑ F ∈ incomingForestsPath M.associatedGraphStar
        (Fintype.card V - i - 1) (some vIn) (some vOut),
        productivity (M.associatedEdgeWeight ℝ) F))
      (fun t ↦ u t vIn) (fun t ↦ y t vOut) := by
  have h := satisfiesInputOutputODE_of_isCompartmentalTrajectory hIn
    (hOut ▸ Finset.mem_singleton_self vOut) htraj hx hu
  rw [satisfiesInputOutputODE_iff] at h ⊢
  intro t
  have ht := h t
  have hL : ∑ i ∈ Finset.range (Fintype.card V),
      MvPolynomial.eval a (M.ioCoeffC ℝ i) * iteratedDeriv i (fun t ↦ y t vOut) t =
      ∑ i ∈ Finset.range (Fintype.card V), MvPolynomial.eval a
        (∑ F ∈ incomingForests M.associatedGraph (Fintype.card V - i),
          productivity (M.associatedEdgeWeight ℝ) F) * iteratedDeriv i (fun t ↦ y t vOut) t :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [ioCoeffC_eq_sum_incomingForests M ℝ (Finset.mem_range.mp hi).le]
  have hR : ∑ i ∈ Finset.range (Fintype.card V),
      MvPolynomial.eval a (M.ioCoeffDAt ℝ vIn vOut i) * iteratedDeriv i (fun t ↦ u t vIn) t =
      ∑ i ∈ Finset.range (Fintype.card V), MvPolynomial.eval a
        (∑ F ∈ incomingForestsPath M.associatedGraphStar (Fintype.card V - i - 1)
          (some vIn) (some vOut), productivity (M.associatedEdgeWeight ℝ) F) *
        iteratedDeriv i (fun t ↦ u t vIn) t :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [ioCoeffDAt_eq_sum_incomingForestsPath M ℝ hOut (Finset.mem_range.mp hi)]
  rw [hL, hR] at ht
  exact ht

end InputOutputODETheorem

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
