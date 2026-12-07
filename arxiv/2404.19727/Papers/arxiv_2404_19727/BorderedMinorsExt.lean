module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19727.BorderedMinors

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Extended Bordered Hadamard Minor Constructions for Lemma 1 (`lem_minor`): Codimension `≤ 3`

Extends `Papers.arxiv_2404_19727.BorderedMinors` by resolving Lemma 1 (`lem_minor`,
`main.tex:615-631`) with exact equality `V_U = |det(Ω'')|` and `ℤ`-generation of `lat(W/2)` for
all Pauli-`Z` circuits of codimension `N - P.rowSpaceRank ≤ 3`
(`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_codim_le_three`), yielding unconditional
exact equality for all `N ≤ 6` rotations
(`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_le_six`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

namespace PauliZCircuit

variable {n N : ℕ}

/-! ### 1. Shared Row-Space / Information-Set Helpers and Codimension `≤ 3` Equality -/

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma exists_qubitBasis_subBinary_row (P : PauliZCircuit n N) {v : Fin N → ZMod 2}
    (hv : v ∈ P.rowSpace) :
    ∃ x : QubitBasis n,
      (fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) =
        zmod2Lift v := by
  obtain ⟨u, hu⟩ := (P.mem_rowSpace_iff v).mp hv
  let x : QubitBasis n := fun m ↦ decide (u m = 1)
  refine ⟨x, ?_⟩
  funext j
  rw [← hu, zmod2Lift_apply]
  congr 2
  simp only [Matrix.mul_apply, binaryTupleMatrix_apply, Matrix.vecMul, dotProduct, x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
  rw [hdec (u m)]

private lemma exists_rows_of_rowSpace (P : PauliZCircuit n N) {w : Fin N → Fin N → ZMod 2}
    (hw : ∀ i, w i ∈ P.rowSpace) :
    ∃ rows : Fin N → QubitBasis n, ∀ i, P.subBinary rows i = zmod2Lift (w i) := by
  choose f hf using fun i ↦ P.exists_qubitBasis_subBinary_row (hw i)
  refine ⟨f, fun i ↦ ?_⟩
  funext j
  rw [subBinary_apply]
  exact congrFun (hf i) j

private lemma exists_col_encoding (P : PauliZCircuit n N) :
    ∃ (eV : (Fin P.rowSpaceRank → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace)
      (col : Fin N → (Fin P.rowSpaceRank → ZMod 2)),
      (∀ j : Fin N, col j ≠ 0) ∧
      Function.Injective col ∧
      (∀ x : Fin P.rowSpaceRank → ZMod 2, ∀ j : Fin N, (eV x).1 j = dotProduct x (col j)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r := P.rowSpaceRank
  have hfin : Module.finrank (ZMod 2) P.rowSpace = r := P.rowSpaceRank_eq_finrank.symm
  let b0 := Module.finBasis (ZMod 2) P.rowSpace
  let er : Fin r ≃ Fin (Module.finrank (ZMod 2) P.rowSpace) := (Fin.castOrderIso hfin.symm).toEquiv
  let b : Module.Basis (Fin r) (ZMod 2) P.rowSpace := b0.reindex er.symm
  let eV : (Fin r → ZMod 2) ≃ₗ[ZMod 2] P.rowSpace :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin r)).symm.trans b.repr.symm
  let col : Fin N → (Fin r → ZMod 2) := fun j i ↦ (b i).1 j
  have heV_eval : ∀ x j, (eV x).1 j = dotProduct x (col j) := by
    intro x j
    have hx : eV x = ∑ i : Fin r, x i • b i := by
      simp [eV, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype, Finsupp.linearEquivFunOnFinite]
    rw [hx]
    simp [col, dotProduct]
  have hrow_in_span : ∀ m : Fin n, ∃ x : Fin r → ZMod 2, (eV x).1 = P.archMatrix.row m := by
    intro m
    have hm : P.archMatrix.row m ∈ P.rowSpace := by
      rw [P.rowSpace_eq_span_rows]
      exact Submodule.subset_span ⟨m, rfl⟩
    refine ⟨eV.symm ⟨P.archMatrix.row m, hm⟩, ?_⟩
    simp
  have hcol_ne : ∀ j : Fin N, col j ≠ 0 := by
    intro j h0
    obtain ⟨m, hm⟩ := P.nonempty j
    obtain ⟨x, hx⟩ := hrow_in_span m
    have hj := congrFun hx j
    rw [heV_eval, h0, dotProduct_zero] at hj
    simp [Matrix.row_apply, P.archMatrix_apply, hm] at hj
  have hcol_inj : Function.Injective col := by
    intro j₁ j₂ h12
    have hq : P.qubits j₁ = P.qubits j₂ := by
      ext m
      obtain ⟨x, hx⟩ := hrow_in_span m
      have h1 := congrFun hx j₁
      have h2 := congrFun hx j₂
      rw [heV_eval, h12] at h1
      rw [heV_eval] at h2
      have heq : P.archMatrix.row m j₁ = P.archMatrix.row m j₂ := h1.symm.trans h2
      simp only [Matrix.row_apply, P.archMatrix_apply] at heq
      by_cases hm1 : m ∈ P.qubits j₁ <;> by_cases hm2 : m ∈ P.qubits j₂
      · exact iff_of_true hm1 hm2
      · simp [hm1, hm2] at heq
      · simp [hm1, hm2] at heq
      · exact iff_of_false hm1 hm2
    exact P.injective hq
  exact ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩

private lemma exists_informationSet (P : PauliZCircuit n N) :
    ∃ (ι : Fin P.rowSpaceRank → Fin N) (e : Fin P.rowSpaceRank → P.rowSpace),
      Function.Injective ι ∧
      (∀ i j : Fin P.rowSpaceRank, (e i).1 (ι j) = if i = j then 1 else 0) ∧
      (∀ v : P.rowSpace, v.1 = ∑ i : Fin P.rowSpaceRank, v.1 (ι i) • (e i).1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r := P.rowSpaceRank
  obtain ⟨eV, col, _, _, heV_eval⟩ := P.exists_col_encoding
  let b : Fin r → P.rowSpace := fun i ↦ eV (Pi.single i 1)
  have hli_b : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (b i).1) := by
    have hli0 : LinearIndependent (ZMod 2) b := by
      have hstd : LinearIndependent (ZMod 2) (fun i : Fin r ↦ Pi.single i (1 : ZMod 2)) :=
        Pi.linearIndependent_single_one (Fin r) (ZMod 2)
      exact hstd.map' eV.toLinearMap eV.ker
    exact hli0.map' P.rowSpace.subtype (Submodule.ker_subtype P.rowSpace)
  let M : Matrix (Fin r) (Fin N) (ZMod 2) := Matrix.of fun i j ↦ (b i).1 j
  have hM_rank : M.rank = r := by
    have hrow : LinearIndependent (ZMod 2) M.row := by
      have hm : M.row = fun i : Fin r ↦ (b i).1 := by ext i j; rfl
      exact hm ▸ hli_b
    simpa [Fintype.card_fin] using LinearIndependent.rank_matrix hrow
  have hcol_b : ∀ j i, (b i).1 j = col j i := fun j i ↦ by
    simp [b, heV_eval, dotProduct, Pi.single_apply]
  have hspan_col : Submodule.span (ZMod 2) (Set.range col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    have hcol_eq : Set.range M.col = Set.range col := by
      ext v
      simp only [Set.mem_range]
      constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, funext fun i ↦ ?_⟩
      · exact (hcol_b j i).symm
      · exact hcol_b j i
    rw [← hcol_eq, ← M.rank_eq_finrank_span_cols, hM_rank]
  obtain ⟨κ, a, _, hsp_a, hli_a⟩ := exists_linearIndependent' (K := ZMod 2) col
  rw [hspan_col] at hsp_a
  let b2 : Module.Basis κ (ZMod 2) (Fin r → ZMod 2) := Module.Basis.mk hli_a hsp_a.ge
  have : Finite κ := b2.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 _ _)
  have : Fintype κ := Fintype.ofFinite κ
  have hcard_k : Fintype.card κ = r := by
    have h := Module.finrank_eq_card_basis b2
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  let eκ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard_k).symm
  let ι : Fin r → Fin N := fun j ↦ a (eκ j)
  have hli_colι : LinearIndependent (ZMod 2) (col ∘ ι) := hli_a.comp eκ eκ.injective
  let A : Matrix (Fin r) (Fin r) (ZMod 2) := Matrix.of fun i j ↦ (b i).1 (ι j)
  have hA_det : A.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc_ne
    have hcomb : ∑ j : Fin r, c j • (col ∘ ι) j = 0 := by
      funext i
      have hi := congr_fun hc_mul i
      simpa only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Function.comp_apply,
        hcol_b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (c _),
        Pi.zero_apply] using hi
    exact funext (Fintype.linearIndependent_iff.mp hli_colι c hcomb)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det
  let e : Fin r → P.rowSpace := fun i ↦ ∑ k : Fin r, A⁻¹ i k • b k
  have he_eval : ∀ i j : Fin r, (e i).1 (ι j) = if i = j then 1 else 0 := by
    intro i j
    have hmul : (A⁻¹ * A) i j = if i = j then 1 else 0 := by
      rw [Matrix.nonsing_inv_mul A hA_unit]
      simp [Matrix.one_apply]
    rw [← hmul]
    simp only [e, A, Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, SetLike.val_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hι_inj : Function.Injective ι := by
    intro j₁ j₂ hj
    have h1 := he_eval j₁ j₁
    have h2 := he_eval j₁ j₂
    rw [← hj, h1] at h2
    simp only [↓reduceIte] at h2
    by_contra hne
    simp [hne] at h2
  have hrepr : ∀ v : P.rowSpace, v.1 = ∑ i : Fin r, v.1 (ι i) • (e i).1 := by
    intro v
    let d : P.rowSpace := v - ∑ i : Fin r, v.1 (ι i) • e i
    have hd_zero_eval : ∀ j : Fin r, d.1 (ι j) = 0 := by
      intro j
      simp only [d, AddSubgroupClass.coe_sub, Submodule.coe_sum, SetLike.val_smul,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ i : Fin r, v.1 (ι i) * (e i).1 (ι j) = v.1 (ι j) := by
        simp_rw [he_eval]
        simp
      rw [hsum, sub_self]
    have hd_zero : d = 0 := by
      let c : Fin r → ZMod 2 := eV.symm d
      have hc_eq : d = ∑ k : Fin r, c k • b k := by
        have h1 : d = eV c := by simp [c]
        rw [h1]
        have hdecomp : c = ∑ k : Fin r, c k • Pi.single k (1 : ZMod 2) := by
          funext i; simp [Finset.sum_apply, Pi.single_apply]
        nth_rw 1 [hdecomp]
        simp [b, map_sum, map_smul]
      have hmul : Matrix.mulVec Aᵀ c = 0 := by
        ext j
        have hj := congrFun (congrArg Subtype.val hc_eq) (ι j)
        rw [hd_zero_eval j] at hj
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
          Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm (c _), Pi.zero_apply] using hj.symm
      have hAt_unit : IsUnit Aᵀ.det := by simpa using hA_unit
      have hc0 : c = 0 := by
        have h := congrArg (Matrix.mulVec (Aᵀ)⁻¹) hmul
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAt_unit] using h
      rw [hc_eq, hc0]
      simp
    have hv_eq : v = ∑ i : Fin r, v.1 (ι i) • e i := sub_eq_zero.mp hd_zero
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hv_eq
  exact ⟨ι, e, hι_inj, he_eval, hrepr⟩

private lemma infoSet_col_two_le_and_ne (P : PauliZCircuit n N)
    (ι : Fin P.rowSpaceRank → Fin N) (e : Fin P.rowSpaceRank → P.rowSpace)
    (he : ∀ i j : Fin P.rowSpaceRank, (e i).1 (ι j) = if i = j then 1 else 0)
    (hrepr : ∀ v : P.rowSpace, v.1 = ∑ i : Fin P.rowSpaceRank, v.1 (ι i) • (e i).1) :
    let I : Finset (Fin N) := Finset.univ.image ι
    let T : Fin N → Finset (Fin P.rowSpaceRank) := fun k ↦ Finset.univ.filter fun i ↦ (e i).1 k = 1
    (∀ k ∉ I, 2 ≤ (T k).card) ∧ (∀ k₁ ∉ I, ∀ k₂ ∉ I, k₁ ≠ k₂ → T k₁ ≠ T k₂) := by
  intro I T
  have hcol_ne : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → ∃ v ∈ P.rowSpace, v k₁ ≠ v k₂ := by
    intro k₁ k₂ hne
    have hq : P.qubits k₁ ≠ P.qubits k₂ := fun h ↦ hne (P.injective h)
    have hex : ∃ m : Fin n, (m ∈ P.qubits k₁) ≠ (m ∈ P.qubits k₂) := by
      by_contra h
      push Not at h
      exact hq (Finset.ext fun m ↦ eq_iff_iff.mp (h m))
    obtain ⟨m, hm⟩ := hex
    refine ⟨P.archMatrix.row m, ?_, ?_⟩
    · rw [P.rowSpace_eq_span_rows]
      exact Submodule.subset_span ⟨m, rfl⟩
    · simp only [Matrix.row_apply, P.archMatrix_apply]
      by_cases h1 : m ∈ P.qubits k₁ <;> by_cases h2 : m ∈ P.qubits k₂
      · exact absurd (propext (iff_of_true h1 h2)) hm
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (propext (iff_of_false h1 h2)) hm
  constructor
  · intro k hkI
    by_contra hlt
    have hle1 : (T k).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0 | hc1
    · obtain ⟨m, hm⟩ := P.nonempty k
      have hrow_mem : P.archMatrix.row m ∈ P.rowSpace := by
        rw [P.rowSpace_eq_span_rows]
        exact Submodule.subset_span ⟨m, rfl⟩
      have he0 : ∀ i : Fin P.rowSpaceRank, (e i).1 k = 0 := by
        intro i
        have hnot : i ∉ T k := by rw [Finset.card_eq_zero.mp hc0]; simp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact (zmod2_cases ((e i).1 k)).resolve_right hnot
      have hvk0 : P.archMatrix.row m k = 0 := by
        have hv := congrFun (hrepr ⟨P.archMatrix.row m, hrow_mem⟩) k
        simp only [Finset.sum_apply, Pi.smul_apply, he0, smul_zero, Finset.sum_const_zero] at hv
        exact hv
      simp [Matrix.row_apply, P.archMatrix_apply, hm] at hvk0
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
      have hne_k : k ≠ ι i₀ :=
        fun h ↦ hkI (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, h.symm⟩)
      obtain ⟨v, hv_mem, hvk⟩ := hcol_ne k (ι i₀) hne_k
      apply hvk
      have hv_eq := hrepr ⟨v, hv_mem⟩
      have hvk1 : v k = (∑ i : Fin P.rowSpaceRank, v (ι i) • (e i).1) k := congrFun hv_eq k
      have hvk2 : v (ι i₀) = (∑ i : Fin P.rowSpaceRank, v (ι i) • (e i).1) (ι i₀) :=
        congrFun hv_eq (ι i₀)
      have he_eq : ∀ i : Fin P.rowSpaceRank, (e i).1 k = (e i).1 (ι i₀) := by
        intro i
        rw [he i i₀]
        by_cases hii : i = i₀
        · subst hii
          have hiT : i ∈ T k := by rw [hi₀]; simp
          simpa [T] using hiT
        · have hnot : i ∉ T k := by rw [hi₀]; simp [hii]
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp only [hii, ↓reduceIte]
          exact (zmod2_cases ((e i).1 k)).resolve_right hnot
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvk1 hvk2
      rw [hvk1, hvk2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he_eq i]
  · intro k₁ _ k₂ _ hne hTeq
    obtain ⟨v, hv_mem, hvk⟩ := hcol_ne k₁ k₂ hne
    apply hvk
    have hv_eq := hrepr ⟨v, hv_mem⟩
    have hvk1 : v k₁ = (∑ i : Fin P.rowSpaceRank, v (ι i) • (e i).1) k₁ := congrFun hv_eq k₁
    have hvk2 : v k₂ = (∑ i : Fin P.rowSpaceRank, v (ι i) • (e i).1) k₂ := congrFun hv_eq k₂
    have he_eq : ∀ i : Fin P.rowSpaceRank, (e i).1 k₁ = (e i).1 k₂ := by
      intro i
      have hiff : (e i).1 k₁ = 1 ↔ (e i).1 k₂ = 1 := by
        simpa [T] using Finset.ext_iff.mp hTeq i
      rcases zmod2_cases ((e i).1 k₁) with hk1 | hk1 <;>
        rcases zmod2_cases ((e i).1 k₂) with hk2 | hk2
      · rw [hk1, hk2]
      · exact absurd (hiff.mpr hk2) (by rw [hk1]; decide)
      · exact absurd (hiff.mp hk1) (by rw [hk2]; decide)
      · rw [hk1, hk2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvk1 hvk2
    rw [hvk1, hvk2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_eq i]

private lemma zmod2Lift_sum_infoSet_sub (r N : ℕ) (e : Fin r → (Fin N → ZMod 2))
    (ι : Fin r → Fin N) (he : ∀ i j : Fin r, e i (ι j) = if i = j then 1 else 0)
    (u : Finset (Fin r)) :
    let T : Fin N → Finset (Fin r) := fun k ↦ Finset.univ.filter fun i ↦ e i k = 1
    let I : Finset (Fin N) := Finset.univ.image ι
    (∑ i ∈ u, zmod2Lift (e i)) - zmod2Lift (∑ i ∈ u, e i) =
      ∑ k ∈ Iᶜ, ((2 : ℤ) * ((((u ∩ T k).card / 2 : ℕ) : ℤ))) • Pi.single k (1 : ℤ) := by
  intro T I
  funext j
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, zmod2Lift_apply]
  by_cases hj : j ∈ I
  · simp only [hj, not_true_eq_false, ↓reduceIte]
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hj
    have hsum_zmod : (∑ i ∈ u, e i (ι j₀)) = if j₀ ∈ u then 1 else 0 := by
      have hstep : ∀ i ∈ u, e i (ι j₀) = if i = j₀ then 1 else 0 := fun i _ ↦ he i j₀
      rw [Finset.sum_congr rfl hstep]
      simp [Finset.sum_ite_eq']
    have hsum_int : (∑ i ∈ u, ((e i (ι j₀)).val : ℤ)) = if j₀ ∈ u then 1 else 0 := by
      have hstep : ∀ i ∈ u, ((e i (ι j₀)).val : ℤ) = if i = j₀ then 1 else 0 := fun i _ ↦ by
        rw [he i j₀]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl hstep]
      simp [Finset.sum_ite_eq']
    rw [hsum_zmod, hsum_int]
    split_ifs <;> decide
  · simp only [hj, not_false_eq_true, ↓reduceIte]
    have he_val : ∀ i : Fin r, e i j = if i ∈ T j then 1 else 0 := fun i ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact (zmod2_cases (e i j)).resolve_right h
    have hsum_zmod : (∑ i ∈ u, e i j) = (((u ∩ T j).card : ℕ) : ZMod 2) := by
      rw [Finset.sum_congr rfl (fun i _ ↦ he_val i)]
      simp [Finset.sum_ite_mem]
    have hsum_int : (∑ i ∈ u, ((e i j).val : ℤ)) = (((u ∩ T j).card : ℕ) : ℤ) := by
      have hstep : ∀ i ∈ u, ((e i j).val : ℤ) = if i ∈ T j then 1 else 0 := fun i _ ↦ by
        rw [he_val i]
        split_ifs <;> decide
      rw [Finset.sum_congr rfl hstep]
      simp
    rw [hsum_zmod, hsum_int, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod (u ∩ T j).card 2
    omega

/-- Given three pairwise distinct finite sets `T₀, T₁, T₂` each of cardinality at least `2`,
some `T_i` contains a two-element subset disjoint from the two-element subsets of the others. -/
private lemma exists_unique_pair_of_three_sets {α : Type*} [DecidableEq α]
    (T₀ T₁ T₂ : Finset α)
    (h0 : 2 ≤ T₀.card) (h1 : 2 ≤ T₁.card) (h2 : 2 ≤ T₂.card)
    (h01 : T₀ ≠ T₁) (h02 : T₀ ≠ T₂) (h12 : T₁ ≠ T₂) :
    (∃ a b : α, a ≠ b ∧ {a, b} ⊆ T₀ ∧ ¬({a, b} ⊆ T₁) ∧ ¬({a, b} ⊆ T₂)) ∨
    (∃ a b : α, a ≠ b ∧ {a, b} ⊆ T₁ ∧ ¬({a, b} ⊆ T₀) ∧ ¬({a, b} ⊆ T₂)) ∨
    (∃ a b : α, a ≠ b ∧ {a, b} ⊆ T₂ ∧ ¬({a, b} ⊆ T₀) ∧ ¬({a, b} ⊆ T₁)) := by
  have hsub_or : ∀ (A B C : Finset α), 2 ≤ A.card →
      (∃ a b : α, a ≠ b ∧ {a, b} ⊆ A ∧ ¬({a, b} ⊆ B) ∧ ¬({a, b} ⊆ C)) ∨ (A ⊆ B ∨ A ⊆ C) := by
    intro A B C hA
    by_cases hAB : A ⊆ B
    · exact Or.inr (Or.inl hAB)
    · by_cases hAC : A ⊆ C
      · exact Or.inr (Or.inr hAC)
      · obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hAB
        obtain ⟨y, hyA, hyC⟩ := Finset.not_subset.mp hAC
        by_cases hxy : x = y
        · subst hxy
          obtain ⟨u, huA, v, hvA, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
          refine Or.inl ?_
          by_cases hxu : x = u
          · refine ⟨x, v, fun h ↦ huv (hxu ▸ h), ?_, ?_, ?_⟩
            · rw [hxu]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · intro hs; exact hxB (hs (by simp))
            · intro hs; exact hyC (hs (by simp))
          · refine ⟨x, u, hxu, ?_, ?_, ?_⟩
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · intro hs; exact hxB (hs (by simp))
            · intro hs; exact hyC (hs (by simp))
        · refine Or.inl ⟨x, y, hxy, ?_, ?_, ?_⟩
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · intro hs; exact hxB (hs (by simp))
          · intro hs; exact hyC (hs (by simp))
  rcases hsub_or T₀ T₁ T₂ h0 with hex | hs0
  · exact Or.inl hex
  · rcases hsub_or T₁ T₀ T₂ h1 with hex | hs1
    · exact Or.inr (Or.inl hex)
    · rcases hsub_or T₂ T₀ T₁ h2 with hex | hs2
      · exact Or.inr (Or.inr hex)
      · exfalso
        rcases hs0 with s01 | s02 <;> rcases hs1 with s10 | s12 <;> rcases hs2 with s20 | s21
        · exact h01 (Finset.Subset.antisymm s01 s10)
        · exact h01 (Finset.Subset.antisymm s01 s10)
        · exact h02 (Finset.Subset.antisymm (s01.trans s12) s20)
        · exact h12 (Finset.Subset.antisymm s12 s21)
        · exact h02 (Finset.Subset.antisymm s02 s20)
        · exact h01 (Finset.Subset.antisymm (s02.trans s21) s10)
        · exact h02 (Finset.Subset.antisymm s02 s20)
        · exact h12 (Finset.Subset.antisymm s12 s21)

private lemma two_set_elimination {r N : ℕ} (T : Fin N → Finset (Fin r))
    (k₁ k₂ : Fin N) (hT1 : 2 ≤ (T k₁).card) (hT2 : 2 ≤ (T k₂).card) (hT_neq : T k₁ ≠ T k₂) :
    ∃ (u₁ u₂ : Finset (Fin r)),
      ((u₁ ∩ T k₁).card / 2 = 1 ∧ (u₁ ∩ T k₂).card / 2 = 0 ∧
        u₁.card = 2 ∧
        (u₂ ∩ T k₂).card / 2 = 1 ∧ (u₂ ∩ T k₁).card / 2 = 0 ∧
        u₂.card = 2) ∨
      ((u₁ ∩ T k₁).card / 2 = 1 ∧ (u₁ ∩ T k₂).card / 2 = 1 ∧
        u₁.card = 2 ∧
        (u₂ ∩ T k₂).card / 2 = 1 ∧ (u₂ ∩ T k₁).card / 2 = 0 ∧
        u₂.card = 2) ∨
      ((u₁ ∩ T k₁).card / 2 = 1 ∧ (u₁ ∩ T k₂).card / 2 = 0 ∧
        u₁.card = 2 ∧
        (u₂ ∩ T k₂).card / 2 = 1 ∧ (u₂ ∩ T k₁).card / 2 = 1 ∧
        u₂.card = 2) := by
  by_cases hsub12 : T k₁ ⊆ T k₂
  · obtain ⟨b, hb2, hb1⟩ :=
      Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub12, hT_neq⟩)
    obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T k₁).card)
    have hba1 : b ≠ a₁ := fun h ↦ hb1 (h ▸ ha₁)
    have h11 : ({a₁, a₂} ∩ T k₁).card / 2 = 1 := by
      have hsub : {a₁, a₂} ⊆ T k₁ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair ha_ne]
    have h22 : ({a₁, b} ∩ T k₂).card / 2 = 1 := by
      have hsub : {a₁, b} ⊆ T k₂ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hsub12 ha₁
        · exact hb2
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hba1.symm]
    have h21 : ({a₁, b} ∩ T k₁).card / 2 = 0 := by
      have hinter : {a₁, b} ∩ T k₁ = {a₁} := by ext x; simp [ha₁, hb1]
      rw [hinter, Finset.card_singleton]
    have h12le : ({a₁, a₂} ∩ T k₂).card / 2 = 1 := by
      have hsub : {a₁, a₂} ⊆ T k₂ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hsub12 (by assumption)
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair ha_ne]
    exact ⟨{a₁, a₂}, {a₁, b}, Or.inr (Or.inl ⟨h11, h12le, Finset.card_pair ha_ne,
      h22, h21, Finset.card_pair hba1.symm⟩)⟩
  · obtain ⟨a₁, ha₁_1, ha₁_2⟩ := Finset.not_subset.mp hsub12
    have hT1_sub : ∃ a₂ ∈ T k₁, a₂ ≠ a₁ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T k₁).card)
      by_cases hxa : x = a₁
      · subst hxa; exact ⟨y, hy, hxy.symm⟩
      · exact ⟨x, hx, hxa⟩
    obtain ⟨a₂, ha₂_1, ha_ne⟩ := hT1_sub
    have h11 : ({a₁, a₂} ∩ T k₁).card / 2 = 1 := by
      have hsub : {a₁, a₂} ⊆ T k₁ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair ha_ne.symm]
    have h12 : ({a₁, a₂} ∩ T k₂).card / 2 = 0 := by
      have hsub : {a₁, a₂} ∩ T k₂ ⊆ {a₂} := fun x hx ↦ by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨rfl | rfl, hx2⟩
        · exact absurd hx2 ha₁_2
        · simp
      have hcard : ({a₁, a₂} ∩ T k₂).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T k₂).card)
    have h22 : ({b₁, b₂} ∩ T k₂).card / 2 = 1 := by
      have hsub : {b₁, b₂} ⊆ T k₂ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hb_ne]
    have h21_cases : ({b₁, b₂} ∩ T k₁).card / 2 = 0 ∨ ({b₁, b₂} ∩ T k₁).card / 2 = 1 := by
      have hle : ({b₁, b₂} ∩ T k₁).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_pair hb_ne).le
      omega
    rcases h21_cases with h21 | h21
    · exact ⟨{a₁, a₂}, {b₁, b₂}, Or.inl ⟨h11, h12, Finset.card_pair ha_ne.symm,
        h22, h21, Finset.card_pair hb_ne⟩⟩
    · exact ⟨{a₁, a₂}, {b₁, b₂}, Or.inr (Or.inr ⟨h11, h12, Finset.card_pair ha_ne.symm,
        h22, h21, Finset.card_pair hb_ne⟩)⟩

/-- **Lemma 1 (`lem_minor`, exact equality for codimension `N - r ≤ 3`)**:
for every Pauli-`Z` circuit with `N - P.rowSpaceRank ≤ 3`, there exist `N` rows of `(U A)_{mod 2}`
whose `{0, 1}`-lifts generate `P.halfLattice` over `ℤ`, giving
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_codim_le_three (P : PauliZCircuit n N)
    (hcodim : N - P.rowSpaceRank ≤ 3) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  by_cases h2 : N - P.rowSpaceRank ≤ 2
  · exact P.exists_bordered_hadamard_minor_eq_of_codim_le_two h2
  · have hc3 : N - P.rowSpaceRank = 3 := by omega
    let r := P.rowSpaceRank
    have hr_le : r ≤ N := P.rowSpaceRank_le_rotations
    obtain ⟨ι, e, hι_inj, he_eval, hrepr⟩ := P.exists_informationSet
    let I : Finset (Fin N) := Finset.univ.image ι
    have hI_card : I.card = r := by
      rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_fin]
    have hIc_card : Iᶜ.card = 3 := by
      rw [Finset.card_compl, Fintype.card_fin, hI_card]
      exact hc3
    let T : Fin N → Finset (Fin r) := fun k ↦ Finset.univ.filter fun i ↦ (e i).1 k = 1
    obtain ⟨hT_card, hT_ne⟩ := P.infoSet_col_two_le_and_ne ι e he_eval hrepr
    let genOfSubset : Finset (Fin r) → (Fin N → ZMod 2) := fun u ↦ ∑ i ∈ u, (e i).1
    have hgen_mem : ∀ u, genOfSubset u ∈ P.rowSpace := fun u ↦
      Submodule.sum_mem _ fun i _ ↦ (e i).2
    have hsub_eq_diff : ∀ u, (∑ i ∈ u, zmod2Lift (e i).1) - zmod2Lift (genOfSubset u) =
        ∑ k ∈ Iᶜ, ((2 : ℤ) * ((((u ∩ T k).card / 2 : ℕ) : ℤ))) • Pi.single k (1 : ℤ) :=
      fun u ↦ zmod2Lift_sum_infoSet_sub r N (fun i ↦ (e i).1) ι he_eval u
    have hfinish : ∀ extra : Fin 3 → Finset (Fin r),
        (∀ k ∈ Iᶜ, ((2 : ℤ) • Pi.single k (1 : ℤ)) ∈
          AddSubgroup.closure (Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
            (fun j ↦ zmod2Lift (genOfSubset (extra j)))))) →
        ∃ w : Fin N → (Fin N → ZMod 2),
          (∀ i, w i ∈ P.rowSpace) ∧
          AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
      intro extra hextra
      have hrN : r + 3 = N := by omega
      let eN : Fin r ⊕ Fin 3 ≃ Fin N := finSumFinEquiv.trans (finCongr hrN)
      let w : Fin N → (Fin N → ZMod 2) :=
        fun a ↦ Sum.elim (fun i ↦ (e i).1) (fun j ↦ genOfSubset (extra j)) (eN.symm a)
      refine ⟨w, fun a ↦ ?_, ?_⟩
      · cases h : eN.symm a with
        | inl i => simp [w, h, (e i).2]
        | inr j => simp [w, h, hgen_mem]
      · have hrange : Set.range (fun a ↦ zmod2Lift (w a)) =
            Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
              (fun j ↦ zmod2Lift (genOfSubset (extra j)))) := by
          ext y
          simp only [Set.mem_range, w]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨eN.symm a, ?_⟩
            cases eN.symm a <;> rfl
          · rintro ⟨s, rfl⟩
            refine ⟨eN s, ?_⟩
            simp only [Equiv.symm_apply_apply]
            cases s <;> rfl
        rw [hrange]
        apply le_antisymm
        · rw [P.halfLattice_eq_closure, AddSubgroup.closure_le]
          rintro _ ⟨s, rfl⟩
          cases s with
          | inl i => exact AddSubgroup.subset_closure ⟨(e i).1, (e i).2, rfl⟩
          | inr j => exact AddSubgroup.subset_closure ⟨genOfSubset (extra j), hgen_mem _, rfl⟩
        · rw [P.halfLattice_eq_closure, AddSubgroup.closure_le]
          rintro _ ⟨v, hv, rfl⟩
          let u : Finset (Fin r) := Finset.univ.filter fun i ↦ v (ι i) = 1
          have hv_eq : v = genOfSubset u := by
            have hrp : v = ∑ i : Fin r, v (ι i) • (e i).1 := hrepr ⟨v, hv⟩
            rw [hrp]
            have hterm : ∀ i : Fin r, v (ι i) • (e i).1 = if i ∈ u then (e i).1 else 0 := fun i ↦ by
              simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases zmod2_cases (v (ι i)) with hvi | hvi <;> simp [hvi]
            simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
            rfl
          have hdecomp : zmod2Lift v =
              (∑ i ∈ u, zmod2Lift (e i).1) -
                ∑ k ∈ Iᶜ, (((u ∩ T k).card / 2 : ℕ) : ℤ) • ((2 : ℤ) • Pi.single k (1 : ℤ)) := by
            have hdiff := hsub_eq_diff u
            have hrhs : (∑ k ∈ Iᶜ, ((2 : ℤ) * (((u ∩ T k).card / 2 : ℕ) : ℤ)) • Pi.single k 1) =
                ∑ k ∈ Iᶜ, (((u ∩ T k).card / 2 : ℕ) : ℤ) • ((2 : ℤ) • Pi.single k (1 : ℤ)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm (2 : ℤ)]
            rw [hv_eq, ← hrhs, ← hdiff, sub_sub_cancel]
          rw [hdecomp]
          refine AddSubgroup.sub_mem _ ?_ ?_
          · refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.subset_closure ⟨Sum.inl i, rfl⟩
          · refine AddSubgroup.sum_mem _ fun k hk ↦ AddSubgroup.zsmul_mem _ (hextra k hk) _
    -- Unpack the three columns in Iᶜ.
    have hIc_nonempty : Iᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k₀, hk₀_mem⟩ := hIc_nonempty
    have hI0_card : (Iᶜ.erase k₀).card = 2 := by
      rw [Finset.card_erase_of_mem hk₀_mem, hIc_card]
    obtain ⟨k₁, k₂, hk₁₂, hk_erase⟩ := Finset.card_eq_two.mp hI0_card
    have hk₁_mem : k₁ ∈ Iᶜ := Finset.mem_of_mem_erase (by rw [hk_erase]; simp)
    have hk₂_mem : k₂ ∈ Iᶜ := Finset.mem_of_mem_erase (by rw [hk_erase]; simp)
    have hk₀₁ : k₀ ≠ k₁ := by
      intro h; subst h
      have : k₀ ∈ Iᶜ.erase k₀ := by rw [hk_erase]; simp
      exact Finset.notMem_erase k₀ Iᶜ this
    have hk₀₂ : k₀ ≠ k₂ := by
      intro h; subst h
      have : k₀ ∈ Iᶜ.erase k₀ := by rw [hk_erase]; simp
      exact Finset.notMem_erase k₀ Iᶜ this
    have hIc_eq : Iᶜ = {k₀, k₁, k₂} := by
      rw [← Finset.insert_erase hk₀_mem, hk_erase]
    have hT0 : 2 ≤ (T k₀).card := hT_card k₀ (Finset.mem_compl.mp hk₀_mem)
    have hT1 : 2 ≤ (T k₁).card := hT_card k₁ (Finset.mem_compl.mp hk₁_mem)
    have hT2 : 2 ≤ (T k₂).card := hT_card k₂ (Finset.mem_compl.mp hk₂_mem)
    have hT01 : T k₀ ≠ T k₁ :=
      hT_ne k₀ (Finset.mem_compl.mp hk₀_mem) k₁ (Finset.mem_compl.mp hk₁_mem) hk₀₁
    have hT02 : T k₀ ≠ T k₂ :=
      hT_ne k₀ (Finset.mem_compl.mp hk₀_mem) k₂ (Finset.mem_compl.mp hk₂_mem) hk₀₂
    have hT12 : T k₁ ≠ T k₂ :=
      hT_ne k₁ (Finset.mem_compl.mp hk₁_mem) k₂ (Finset.mem_compl.mp hk₂_mem) hk₁₂
    have hstep_from : ∀ (c₀ c₁ c₂ : Fin N)
        (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
        (hI_eq : Iᶜ = {c₀, c₁, c₂})
        (hTc1 : 2 ≤ (T c₁).card) (hTc2 : 2 ≤ (T c₂).card) (hTc12 : T c₁ ≠ T c₂)
        (a b : Fin r) (hab : a ≠ b)
        (hsub0 : {a, b} ⊆ T c₀) (hnot1 : ¬({a, b} ⊆ T c₁)) (hnot2 : ¬({a, b} ⊆ T c₂)),
        ∃ w : Fin N → (Fin N → ZMod 2), (∀ i, w i ∈ P.rowSpace) ∧
          AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
      intro c₀ c₁ c₂ hc01 hc02 hc12 hI_eq hTc1 hTc2 hTc12 a b hab hsub0 hnot1 hnot2
      have h00 : ({a, b} ∩ T c₀).card / 2 = 1 := by
        rw [Finset.inter_eq_left.mpr hsub0, Finset.card_pair hab]
      have h01_d : ({a, b} ∩ T c₁).card / 2 = 0 := by
        have hlt : ({a, b} ∩ T c₁).card < 2 := by
          have hle : ({a, b} ∩ T c₁).card ≤ ({a, b} : Finset (Fin r)).card :=
            Finset.card_le_card Finset.inter_subset_left
          rw [Finset.card_pair hab] at hle
          by_contra hge
          have heq : ({a, b} ∩ T c₁).card = ({a, b} : Finset (Fin r)).card := by
            rw [Finset.card_pair hab]; omega
          exact hnot1 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            heq.symm.le) ▸ Finset.inter_subset_right)
        omega
      have h02_d : ({a, b} ∩ T c₂).card / 2 = 0 := by
        have hlt : ({a, b} ∩ T c₂).card < 2 := by
          have hle : ({a, b} ∩ T c₂).card ≤ ({a, b} : Finset (Fin r)).card :=
            Finset.card_le_card Finset.inter_subset_left
          rw [Finset.card_pair hab] at hle
          by_contra hge
          have heq : ({a, b} ∩ T c₂).card = ({a, b} : Finset (Fin r)).card := by
            rw [Finset.card_pair hab]; omega
          exact hnot2 ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            heq.symm.le) ▸ Finset.inter_subset_right)
        omega
      obtain ⟨u₁, u₂, hu⟩ := two_set_elimination T c₁ c₂ hTc1 hTc2 hTc12
      refine hfinish ![{a, b}, u₁, u₂] fun k hk ↦ ?_
      let G := AddSubgroup.closure (Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
        (fun j : Fin 3 ↦ zmod2Lift (genOfSubset (![{a, b}, u₁, u₂] j)))))
      have hsum_mem : ∀ u : Finset (Fin r), zmod2Lift (genOfSubset u) ∈ G →
          ∑ c ∈ Iᶜ, ((2 : ℤ) * ((((u ∩ T c).card / 2 : ℕ) : ℤ))) • Pi.single c (1 : ℤ) ∈ G := by
        intro u huG
        rw [← hsub_eq_diff u]
        exact AddSubgroup.sub_mem _
          (AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.subset_closure ⟨Sum.inl i, rfl⟩) huG
      have hev0 : (2 : ℤ) • Pi.single c₀ (1 : ℤ) ∈ G := by
        have hS := hsum_mem {a, b} (AddSubgroup.subset_closure ⟨Sum.inr 0, rfl⟩)
        rw [hI_eq, Finset.sum_insert (by simp [hc01, hc02]), Finset.sum_pair hc12,
          h00, h01_d, h02_d] at hS
        simpa using hS
      have hsum_pair : ∀ u : Finset (Fin r), zmod2Lift (genOfSubset u) ∈ G →
          ((2 : ℤ) * ((((u ∩ T c₁).card / 2 : ℕ) : ℤ))) • Pi.single c₁ (1 : ℤ) +
          ((2 : ℤ) * ((((u ∩ T c₂).card / 2 : ℕ) : ℤ))) • Pi.single c₂ (1 : ℤ) ∈ G := by
        intro u huG
        have hS := hsum_mem u huG
        rw [hI_eq, Finset.sum_insert (by simp [hc01, hc02]), Finset.sum_pair hc12] at hS
        have hdrop := AddSubgroup.sub_mem G hS
          (AddSubgroup.zsmul_mem G hev0 (((u ∩ T c₀).card / 2 : ℕ) : ℤ))
        simpa only [smul_smul, mul_comm (2 : ℤ), add_sub_cancel_left] using hdrop
      have h12_mem : (2 : ℤ) • Pi.single c₁ (1 : ℤ) ∈ G ∧
          (2 : ℤ) • Pi.single c₂ (1 : ℤ) ∈ G := by
        have hs1 := hsum_pair u₁ (AddSubgroup.subset_closure ⟨Sum.inr 1, rfl⟩)
        have hs2 := hsum_pair u₂ (AddSubgroup.subset_closure ⟨Sum.inr 2, rfl⟩)
        rcases hu with ⟨h11, h12, _, h22, h21, _⟩ | ⟨h11, h12, _, h22, h21, _⟩ |
            ⟨h11, h12, _, h22, h21, _⟩
        · rw [h11, h12] at hs1; rw [h21, h22] at hs2
          simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_smul,
            add_zero, zero_add] at hs1 hs2
          exact ⟨hs1, hs2⟩
        · rw [h21, h22] at hs2
          simp only [Nat.cast_zero, mul_zero, zero_smul, zero_add, Nat.cast_one, mul_one] at hs2
          rw [h11, h12] at hs1
          simp only [Nat.cast_one, mul_one] at hs1
          have hv1 : (2 : ℤ) • Pi.single c₁ (1 : ℤ) ∈ G := by
            have hd := AddSubgroup.sub_mem G hs1 hs2
            simpa only [add_sub_cancel_right] using hd
          exact ⟨hv1, hs2⟩
        · rw [h11, h12] at hs1
          simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_smul, add_zero] at hs1
          rw [h21, h22] at hs2
          simp only [Nat.cast_one, mul_one] at hs2
          have hv2 : (2 : ℤ) • Pi.single c₂ (1 : ℤ) ∈ G := by
            have hd := AddSubgroup.sub_mem G hs2 hs1
            simpa only [add_sub_cancel_left] using hd
          exact ⟨hs1, hv2⟩
      rw [hI_eq] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact hev0
      · exact h12_mem.1
      · exact h12_mem.2
    have hex_gens : ∃ w : Fin N → (Fin N → ZMod 2),
        (∀ i, w i ∈ P.rowSpace) ∧
        AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
      rcases exists_unique_pair_of_three_sets (T k₀) (T k₁) (T k₂)
          hT0 hT1 hT2 hT01 hT02 hT12 with
          ⟨a, b, hab, hs0, hn1, hn2⟩ | ⟨a, b, hab, hs1, hn0, hn2⟩ |
          ⟨a, b, hab, hs2, hn0, hn1⟩
      · exact hstep_from k₀ k₁ k₂ hk₀₁ hk₀₂ hk₁₂ hIc_eq hT1 hT2 hT12 a b hab hs0 hn1 hn2
      · have hIc' : Iᶜ = {k₁, k₀, k₂} := by
          ext x; rw [hIc_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hstep_from k₁ k₀ k₂ hk₀₁.symm hk₁₂ hk₀₂ hIc' hT0 hT2 hT02 a b hab hs1 hn0 hn2
      · have hIc' : Iᶜ = {k₂, k₀, k₁} := by
          ext x; rw [hIc_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hstep_from k₂ k₀ k₁ hk₀₂.symm hk₁₂.symm hk₀₁ hIc' hT0 hT1 hT01 a b hab hs2 hn0 hn1
    obtain ⟨w, hw_mem, hw_span⟩ := hex_gens
    obtain ⟨rows, hrows⟩ := P.exists_rows_of_rowSpace hw_mem
    have hspan : AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) =
        P.halfLattice := by
      convert hw_span using 2
      ext y
      simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
      · exact (hrows i).symm
      · exact hrows i
    obtain ⟨hV1, hV2⟩ := P.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan
    exact ⟨rows, hspan, hV1, hV2⟩

/-- **Lemma 1 (`lem_minor`, exact equality for `N ≤ 6`)**:
every Pauli-`Z` circuit with at most `6` rotations unconditionally admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice`, giving `V_U = 2^N * |det(M*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_le_six (P : PauliZCircuit n N) (hN : N ≤ 6) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  by_cases h5 : N ≤ 5
  · exact P.exists_bordered_hadamard_minor_eq_of_le_five h5
  · have hN6 : N = 6 := by omega
    by_cases hr2 : P.rowSpaceRank ≤ 2
    · exfalso
      obtain ⟨_, col, hcol_ne, hcol_inj, _⟩ := P.exists_col_encoding
      let colSub : Fin N → {y : Fin P.rowSpaceRank → ZMod 2 // y ≠ 0} :=
        fun j ↦ ⟨col j, hcol_ne j⟩
      have hinj : Function.Injective colSub := fun _ _ h ↦ hcol_inj (congrArg Subtype.val h)
      have hcard := Fintype.card_le_of_injective colSub hinj
      have hcard_sub : Fintype.card {y : Fin P.rowSpaceRank → ZMod 2 // y ≠ 0} =
          2 ^ P.rowSpaceRank - 1 := by
        have hcompl := Fintype.card_subtype_compl (fun y : Fin P.rowSpaceRank → ZMod 2 ↦ y = 0)
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcompl
        have hzero : Fintype.card {y : Fin P.rowSpaceRank → ZMod 2 // y = 0} = 1 :=
          Fintype.card_unique
        rw [hzero] at hcompl
        exact hcompl
      rw [Fintype.card_fin, hcard_sub] at hcard
      have hpow : 2 ^ P.rowSpaceRank - 1 ≤ 2 ^ 2 - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hr2) 1
      omega
    · exact P.exists_bordered_hadamard_minor_eq_of_codim_le_three (by omega)

end PauliZCircuit

end Papers.arxiv_2404_19727
