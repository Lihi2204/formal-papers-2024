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

public import Papers.arxiv_2404_19727.LatticeVolume

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Bordered Hadamard Minor Constructions for Lemma 1 (`lem_minor`)

Unconditional refinements of Lemma 1 (`lem_minor`, `main.tex:615-631`) for commutative Pauli-`Z`
quantum circuits (`PauliZCircuit n N`), complementing `Papers.arxiv_2404_19727.LatticeVolume`:

- **Odd-quotient sublattice theorem** (`PauliZCircuit.exists_bordered_hadamard_minor_dvd_odd_quot`):
  every `PauliZCircuit n N` admits `N` rows of `(U A)_{mod 2}` whose bordered `(N+1)×(N+1)`
  Hadamard submatrix `Ω''` satisfies `|det(Ω'')| = V_U * q` with `Odd q` (so `V_U` is always the
  exact `2`-power part of `|det(Ω'')|`).
- **Low-codimension exact equality**
  (`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_codim_le_two`):
  when `N - P.rowSpaceRank ≤ 2`, `N` rows generate `lat(W/2)` over `ℤ` and `V_U = |det(Ω'')|`.
  This yields unconditional exact equality for `N ≤ 5` and `n ≤ 2`.
- **High-density exact equality**
  (`PauliZCircuit.exists_bordered_hadamard_minor_eq_of_high_density`):
  when `2 ^ P.rowSpaceRank - 4 ≤ N`, `N` rows generate `lat(W/2)` over `ℤ` and `V_U = |det(Ω'')|`.
  Combined with `N ≤ 5`, this yields unconditional exact equality for all circuits with
  `P.rowSpaceRank ≤ 3` and all circuits on `n ≤ 3` qubits.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

namespace PauliZCircuit

variable {n N : ℕ}

/-! ### 1. Row-Space Lifting Helpers and Odd-Quotient Theorem -/

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma exists_qubitBasis_subBinary_row (P : PauliZCircuit n N) {v : Fin N → ZMod 2}
    (hv : v ∈ P.rowSpace) :
    ∃ x : QubitBasis n,
      (fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) =
        zmod2Lift v := by
  obtain ⟨u, rfl⟩ := (P.mem_rowSpace_iff v).mp hv
  let x : QubitBasis n := fun m ↦ decide (u m = 1)
  refine ⟨x, ?_⟩
  funext j
  simp only [zmod2Lift_apply]
  congr 2
  simp only [Matrix.mul_apply, binaryTupleMatrix_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
  exact congrArg (· * P.archMatrix m j) (hdec (u m))

private lemma exists_rows_of_rowSpace (P : PauliZCircuit n N) {w : Fin N → Fin N → ZMod 2}
    (hw : ∀ i, w i ∈ P.rowSpace) :
    ∃ rows : Fin N → QubitBasis n, ∀ i, P.subBinary rows i = zmod2Lift (w i) := by
  have hex : ∀ i : Fin N, ∃ x : QubitBasis n,
      (fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) =
        zmod2Lift (w i) :=
    fun i ↦ P.exists_qubitBasis_subBinary_row (hw i)
  choose rows hrows using hex
  refine ⟨rows, fun i ↦ ?_⟩
  funext j
  rw [P.subBinary_apply]
  exact congrFun (hrows i) j

/-- **Lemma 1 (`lem_minor`, unconditional odd-quotient sublattice theorem)**:
for every `n`-qubit Pauli-`Z` circuit, there exist `N` rows `rows : Fin N → QubitBasis n`
of `(U A)_{mod 2}` such that `|det(Ω'')| = V_U * q` with `Odd q` (equivalently, the generated
sublattice inside `P.halfLattice` has odd relative index, so `V_U` is always the exact `2`-power
part of `|det(Ω'')|`). -/
theorem exists_bordered_hadamard_minor_dvd_odd_quot (P : PauliZCircuit n N) :
    ∃ rows : Fin N → QubitBasis n,
      (P.borderedHadamardSubmatrix rows).det ≠ 0 ∧
      ∃ q : ℕ, Odd q ∧
        (P.subBinary rows).det.natAbs = P.halfLatticeVolume * q ∧
        (P.borderedHadamardSubmatrix rows).det.natAbs = P.toCommCircuit.latticeVolume * q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨bH, hv_pos, hv_det, hv_rel⟩ := P.exists_halfLattice_basis
  by_cases hN0 : N = 0
  · subst hN0
    let rows : Fin 0 → QubitBasis n := Fin.elim0
    have hsub_det : (P.subBinary rows).det = 1 := Matrix.det_isEmpty
    have hbord_det : (P.borderedHadamardSubmatrix rows).det = 1 := by
      rw [P.borderedHadamardSubmatrix_det, hsub_det, pow_zero, mul_one]
    have hv1 : P.halfLatticeVolume = 1 := by
      rw [hv_det, Matrix.det_isEmpty]
      norm_num
    refine ⟨rows, ?_, 1, by decide, ?_, ?_⟩
    · rw [hbord_det]; norm_num
    · rw [hsub_det, hv1]; norm_num
    · rw [hbord_det, hv_rel, hv1]; norm_num
  have : NeZero N := ⟨hN0⟩
  let B_H : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j : Fin N ↦ (bH i : Fin N → ℤ) j
  have hBH_ne : B_H.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hv_det
    omega
  let rowVec : QubitBasis n → (Fin N → ℤ) := fun x j ↦
    ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)
  have hrow_mem : ∀ x : QubitBasis n, rowVec x ∈ P.halfLattice := fun x ↦ by
    have heq : rowVec x = P.subBinary (fun _ ↦ x) 0 :=
      funext fun j ↦ (P.subBinary_apply (fun _ ↦ x) 0 j).symm
    exact heq ▸ P.subBinary_row_mem_halfLattice (fun _ ↦ x) 0
  let f : QubitBasis n → (Fin N → ZMod 2) := fun x j ↦
    ((bH.repr ⟨rowVec x, hrow_mem x⟩ j : ℤ) : ZMod 2)
  have hspan_top : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let z : P.halfLattice := ∑ j : Fin N, ((v j).val : ℤ) • bH j
    have hz_mod : (fun j : Fin N ↦ ((bH.repr z j : ℤ) : ZMod 2)) = v := by
      funext j
      have hrepr_z : bH.repr z j = ((v j).val : ℤ) := by
        rw [← bH.coord_apply]
        dsimp only [z]
        rw [map_sum]
        simp_rw [map_zsmul, bH.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hrepr_z, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmem_span :
        ∀ y ∈ AddSubgroup.closure (zmod2Lift '' (P.rowSpace : Set (Fin N → ZMod 2))),
          ∀ hy : y ∈ P.halfLattice,
            (fun j : Fin N ↦ ((bH.repr ⟨y, hy⟩ j : ℤ) : ZMod 2)) ∈
              Submodule.span (ZMod 2) (Set.range f) := by
      intro y hy'
      induction hy' using AddSubgroup.closure_induction with
      | mem u hu =>
        intro hyH
        obtain ⟨w, hw, rfl⟩ := hu
        obtain ⟨x, hx⟩ := P.exists_qubitBasis_subBinary_row hw
        have hsub_eq : (⟨rowVec x, hrow_mem x⟩ : P.halfLattice) = ⟨zmod2Lift w, hyH⟩ :=
          Subtype.ext hx
        have hfx : f x = fun j : Fin N ↦ ((bH.repr ⟨zmod2Lift w, hyH⟩ j : ℤ) : ZMod 2) := by
          funext j
          simp only [f, hsub_eq]
        rw [← hfx]
        exact Submodule.subset_span ⟨x, rfl⟩
      | zero =>
        intro h0
        have h0eq : (fun j : Fin N ↦ ((bH.repr ⟨0, h0⟩ j : ℤ) : ZMod 2)) = 0 := by
          funext j
          have hz0 : (⟨0, h0⟩ : P.halfLattice) = 0 := rfl
          rw [hz0, map_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero]
          rfl
        rw [h0eq]
        exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro hab
        have haH : a ∈ P.halfLattice := P.halfLattice_eq_closure ▸ ha
        have hbH : b ∈ P.halfLattice := P.halfLattice_eq_closure ▸ hb
        have hadd : (fun j : Fin N ↦ ((bH.repr ⟨a + b, hab⟩ j : ℤ) : ZMod 2)) =
            (fun j ↦ ((bH.repr ⟨a, haH⟩ j : ℤ) : ZMod 2)) +
              (fun j ↦ ((bH.repr ⟨b, hbH⟩ j : ℤ) : ZMod 2)) := by
          funext j
          have hsub : (⟨a + b, hab⟩ : P.halfLattice) = ⟨a, haH⟩ + ⟨b, hbH⟩ := rfl
          rw [hsub, map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]; rfl
        rw [hadd]
        exact Submodule.add_mem _ (iha haH) (ihb hbH)
      | neg a ha iha =>
        intro hna
        have haH : a ∈ P.halfLattice := P.halfLattice_eq_closure ▸ ha
        have hneg : (fun j : Fin N ↦ ((bH.repr ⟨-a, hna⟩ j : ℤ) : ZMod 2)) =
            -(fun j ↦ ((bH.repr ⟨a, haH⟩ j : ℤ) : ZMod 2)) := by
          funext j
          have hsub : (⟨-a, hna⟩ : P.halfLattice) = -⟨a, haH⟩ := rfl
          rw [hsub, map_neg, Finsupp.coe_neg, Pi.neg_apply, Int.cast_neg]; rfl
        rw [hneg]
        exact Submodule.neg_mem _ (iha haH)
    rw [← hz_mod]
    exact hmem_span z.1 (P.halfLattice_eq_closure ▸ z.2) z.2
  obtain ⟨κ, a, _, hsp_a, hli_a⟩ := exists_linearIndependent' (K := ZMod 2) f
  rw [hspan_top] at hsp_a
  let b2 : Module.Basis κ (ZMod 2) (Fin N → ZMod 2) := Module.Basis.mk hli_a hsp_a.ge
  have : Finite κ := b2.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 _ _)
  have : Fintype κ := Fintype.ofFinite κ
  have hcard_k : Fintype.card κ = N := by
    have h := Module.finrank_eq_card_basis b2
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  let eκ : Fin N ≃ κ := (Fintype.equivFinOfCardEq hcard_k).symm
  let rows : Fin N → QubitBasis n := fun i ↦ a (eκ i)
  let C : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j : Fin N ↦ bH.repr ⟨rowVec (rows i), hrow_mem (rows i)⟩ j
  have hsub_eq : P.subBinary rows = C * B_H := by
    ext i j
    have hrep := bH.sum_repr ⟨rowVec (rows i), hrow_mem (rows i)⟩
    have hval := congrFun (congrArg (AddSubgroup.subtype P.halfLattice) hrep) j
    simp only [map_sum, map_zsmul, AddSubgroup.coe_subtype, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [P.subBinary_apply, Matrix.mul_apply]
    exact hval.symm
  have hCmod_ne : (C.map (Int.castRingHom (ZMod 2))).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hc_ne
    have hli_rows : LinearIndependent (ZMod 2) (f ∘ rows) := hli_a.comp eκ eκ.injective
    have hcomb : ∑ i : Fin N, c i • (f ∘ rows) i = 0 := by
      funext j
      have hj := congr_fun hc_mul j
      simpa only [Matrix.vecMul, dotProduct, Matrix.map_apply, C, Matrix.of_apply, eq_intCast,
        Function.comp_apply, f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] using hj
    exact funext (Fintype.linearIndependent_iff.mp hli_rows c hcomb)
  have hCdet_zmod : (C.det : ZMod 2) ≠ 0 := by
    have hm : (C.map (Int.castRingHom (ZMod 2))).det = (C.det : ZMod 2) :=
      ((Int.castRingHom (ZMod 2)).map_det C).symm
    rw [← hm]
    exact hCmod_ne
  have hCdet_odd : Odd C.det.natAbs := by
    by_contra heven
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
    have h2 : (2 : ℤ) ∣ C.det := Int.ofNat_dvd_left.mpr heven
    obtain ⟨k, hk⟩ := h2
    apply hCdet_zmod
    rw [hk]
    simp [show (2 : ZMod 2) = 0 from rfl]
  have hCdet_ne : C.det ≠ 0 := by
    intro h0
    rw [h0] at hCdet_zmod
    simp at hCdet_zmod
  have hsub_ne : (P.subBinary rows).det ≠ 0 := by
    rw [hsub_eq, Matrix.det_mul]
    exact mul_ne_zero hCdet_ne hBH_ne
  have hbord_ne : (P.borderedHadamardSubmatrix rows).det ≠ 0 := by
    rw [P.borderedHadamardSubmatrix_det]
    exact mul_ne_zero (pow_ne_zero N (by norm_num)) hsub_ne
  refine ⟨rows, hbord_ne, C.det.natAbs, hCdet_odd, ?_, ?_⟩
  · rw [hsub_eq, Matrix.det_mul, Int.natAbs_mul, ← hv_det, mul_comm]
  · rw [P.borderedHadamardSubmatrix_abs_det, hsub_eq, Matrix.det_mul, Int.natAbs_mul,
      ← hv_det, mul_comm C.det.natAbs, ← mul_assoc, ← hv_rel]

/-! ### 2. `ℤ₂` Column Encoding, Information Sets, and Codimension `≤ 2` Equality -/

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

private lemma rotations_le_two_pow_rowSpaceRank_sub_one (P : PauliZCircuit n N) :
    N ≤ 2 ^ P.rowSpaceRank - 1 := by
  obtain ⟨_, col, hcol_ne, hcol_inj, _⟩ := P.exists_col_encoding
  let colSub : Fin N → {y : Fin P.rowSpaceRank → ZMod 2 // y ≠ 0} := fun j ↦ ⟨col j, hcol_ne j⟩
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
  simpa only [Fintype.card_fin, hcard_sub] using hcard

private lemma zmod2_exists_dotProduct_eq {r k : ℕ} (v : Fin k → (Fin r → ZMod 2))
    (hv : LinearIndependent (ZMod 2) v) (c : Fin k → ZMod 2) :
    ∃ w : Fin r → ZMod 2, ∀ i : Fin k, dotProduct w (v i) = c i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M : Matrix (Fin k) (Fin r) (ZMod 2) := Matrix.of v
  have hrow : LinearIndependent (ZMod 2) M.row := by
    have hm : M.row = v := by ext i j; rfl
    exact hm ▸ hv
  have hsurj : M.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (LinearIndependent.rank_matrix hrow)
  obtain ⟨w, hw⟩ := hsurj c
  refine ⟨w, fun i ↦ ?_⟩
  have hi := congr_fun hw i
  simpa only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, mul_comm] using hi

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

/-- **Lemma 1 (`lem_minor`, exact equality for codimension `N - r ≤ 2`)**:
for every Pauli-`Z` circuit with `N - P.rowSpaceRank ≤ 2`, there exist `N` rows of `(U A)_{mod 2}`
whose `{0, 1}`-lifts generate `P.halfLattice` over `ℤ`, giving
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_codim_le_two (P : PauliZCircuit n N)
    (hcodim : N - P.rowSpaceRank ≤ 2) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  let r := P.rowSpaceRank
  have hr_le : r ≤ N := P.rowSpaceRank_le_rotations
  obtain ⟨ι, e, hι_inj, he_eval, hrepr⟩ := P.exists_informationSet
  let I : Finset (Fin N) := Finset.univ.image ι
  have hI_card : I.card = r := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, Fintype.card_fin]
  have hIc_card : Iᶜ.card = N - r := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  let T : Fin N → Finset (Fin r) := fun k ↦ Finset.univ.filter fun i ↦ (e i).1 k = 1
  obtain ⟨hT_card, hT_ne⟩ := P.infoSet_col_two_le_and_ne ι e he_eval hrepr
  have hex_gens : ∃ w : Fin N → (Fin N → ZMod 2),
      (∀ i, w i ∈ P.rowSpace) ∧
      AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
    let genOfSubset : Finset (Fin r) → (Fin N → ZMod 2) := fun u ↦ ∑ i ∈ u, (e i).1
    have hgen_mem : ∀ u, genOfSubset u ∈ P.rowSpace := fun u ↦
      Submodule.sum_mem _ fun i _ ↦ (e i).2
    have hsub_eq_diff : ∀ u, (∑ i ∈ u, zmod2Lift (e i).1) - zmod2Lift (genOfSubset u) =
        ∑ k ∈ Iᶜ, ((2 : ℤ) * ((((u ∩ T k).card / 2 : ℕ) : ℤ))) • Pi.single k (1 : ℤ) :=
      fun u ↦ zmod2Lift_sum_infoSet_sub r N (fun i ↦ (e i).1) ι he_eval u
    have hfinish : ∀ extra : Fin (N - r) → Finset (Fin r),
        (∀ k ∈ Iᶜ, ((2 : ℤ) • Pi.single k (1 : ℤ)) ∈
          AddSubgroup.closure (Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
            (fun j ↦ zmod2Lift (genOfSubset (extra j)))))) →
        ∃ w : Fin N → (Fin N → ZMod 2),
          (∀ i, w i ∈ P.rowSpace) ∧
          AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
      intro extra hextra
      have hrN : r + (N - r) = N := Nat.add_sub_of_le hr_le
      let eN : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr hrN)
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
    have hc_cases : N - r = 0 ∨ N - r = 1 ∨ N - r = 2 := by omega
    rcases hc_cases with hc0 | hc1 | hc2
    · rw [hc0] at hfinish
      refine hfinish (fun j ↦ Fin.elim0 j) fun k hk ↦ ?_
      have hIc0 : Iᶜ = ∅ := Finset.card_eq_zero.mp (by rw [hIc_card, hc0])
      rw [hIc0] at hk
      simp at hk
    · rw [hc1] at hfinish
      have hk1 : Iᶜ.card = 1 := by rw [hIc_card, hc1]
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hk1
      have hk₀_mem : k₀ ∈ Iᶜ := by rw [hk₀]; simp
      have h2le : 2 ≤ (T k₀).card := hT_card k₀ (Finset.mem_compl.mp hk₀_mem)
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T k₀).card)
      let extra : Fin 1 → Finset (Fin r) := fun _ ↦ {a, b}
      refine hfinish extra fun k hk ↦ ?_
      have hk_eq : k = k₀ := by rw [hk₀] at hk; simpa using hk
      subst hk_eq
      let G := AddSubgroup.closure (Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
        (fun j ↦ zmod2Lift (genOfSubset (extra j)))))
      have hdiff := hsub_eq_diff {a, b}
      have hIc_eq : Iᶜ = {k} := hk₀
      have hcard_ab : ({a, b} ∩ T k).card = 2 := by
        have hsub : {a, b} ⊆ T k := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]
      rw [hIc_eq, Finset.sum_singleton, hcard_ab] at hdiff
      norm_num only [Nat.div_self, Nat.cast_one, mul_one] at hdiff
      change (2 : ℤ) • Pi.single k (1 : ℤ) ∈ G
      have h2eq : (2 : ℤ) • Pi.single k (1 : ℤ) =
          (zmod2Lift (e a).1 + zmod2Lift (e b).1) - zmod2Lift (genOfSubset (extra 0)) := by
        rw [← hdiff, Finset.sum_pair hab]
      rw [h2eq]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨Sum.inl a, rfl⟩)
          (AddSubgroup.subset_closure ⟨Sum.inl b, rfl⟩))
        (AddSubgroup.subset_closure ⟨Sum.inr 0, rfl⟩)
    · rw [hc2] at hfinish
      have hk2 : Iᶜ.card = 2 := by rw [hIc_card, hc2]
      obtain ⟨k₁, k₂, hk_ne, hk₁₂⟩ := Finset.card_eq_two.mp hk2
      have hk1_mem : k₁ ∈ Iᶜ := by rw [hk₁₂]; simp
      have hk2_mem : k₂ ∈ Iᶜ := by rw [hk₁₂]; simp
      have hT1 : 2 ≤ (T k₁).card := hT_card k₁ (Finset.mem_compl.mp hk1_mem)
      have hT2 : 2 ≤ (T k₂).card := hT_card k₂ (Finset.mem_compl.mp hk2_mem)
      have hT_neq : T k₁ ≠ T k₂ :=
        hT_ne k₁ (Finset.mem_compl.mp hk1_mem) k₂ (Finset.mem_compl.mp hk2_mem) hk_ne
      have hpair_mem : ∀ (G : AddSubgroup (Fin N → ℤ)) (u : Finset (Fin r)),
          (∀ i, zmod2Lift (e i).1 ∈ G) → zmod2Lift (genOfSubset u) ∈ G →
          ∑ k ∈ Iᶜ, ((2 : ℤ) * ((((u ∩ T k).card / 2 : ℕ) : ℤ))) • Pi.single k (1 : ℤ) ∈ G := by
        intro G u heG huG
        rw [← hsub_eq_diff u]
        exact AddSubgroup.sub_mem _ (AddSubgroup.sum_mem _ fun i _ ↦ heG i) huG
      have hfrom_sub : ∀ (u₁ u₂ : Finset (Fin r))
          (h11 : (u₁ ∩ T k₁).card / 2 = 1) (h22 : (u₂ ∩ T k₂).card / 2 = 1)
          (hzero : (u₁ ∩ T k₂).card / 2 = 0 ∨ (u₂ ∩ T k₁).card / 2 = 0),
          ∃ w : Fin N → (Fin N → ZMod 2), (∀ i, w i ∈ P.rowSpace) ∧
            AddSubgroup.closure (Set.range (fun i ↦ zmod2Lift (w i))) = P.halfLattice := by
        intro u₁ u₂ h11 h22 hzero
        refine hfinish ![u₁, u₂] fun k hk ↦ ?_
        let G := AddSubgroup.closure (Set.range (Sum.elim (fun i ↦ zmod2Lift (e i).1)
          (fun j : Fin 2 ↦ zmod2Lift (genOfSubset (![u₁, u₂] j)))))
        have heG : ∀ i, zmod2Lift (e i).1 ∈ G := fun i ↦ AddSubgroup.subset_closure ⟨Sum.inl i, rfl⟩
        have hu1G : zmod2Lift (genOfSubset u₁) ∈ G := AddSubgroup.subset_closure ⟨Sum.inr 0, rfl⟩
        have hu2G : zmod2Lift (genOfSubset u₂) ∈ G := AddSubgroup.subset_closure ⟨Sum.inr 1, rfl⟩
        have hS1 := hpair_mem G u₁ heG hu1G
        have hS2 := hpair_mem G u₂ heG hu2G
        rw [hk₁₂, Finset.sum_pair hk_ne] at hS1 hS2
        have hk_cases : k = k₁ ∨ k = k₂ := by rw [hk₁₂] at hk; simpa using hk
        rcases hzero with h12 | h21
        · rw [h11, h12] at hS1
          simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_smul, add_zero] at hS1
          have hv1 : (2 : ℤ) • Pi.single k₁ (1 : ℤ) ∈ G := hS1
          rw [h22] at hS2
          simp only [Nat.cast_one, mul_one] at hS2
          have hv2 : (2 : ℤ) • Pi.single k₂ (1 : ℤ) ∈ G := by
            have hsub := AddSubgroup.sub_mem G hS2
              (AddSubgroup.zsmul_mem G hv1 (((u₂ ∩ T k₁).card / 2 : ℕ) : ℤ))
            simpa only [smul_smul, mul_comm (2 : ℤ), add_sub_cancel_left] using hsub
          rcases hk_cases with rfl | rfl <;> assumption
        · rw [h21, h22] at hS2
          simp only [Nat.cast_zero, mul_zero, zero_smul, zero_add, Nat.cast_one, mul_one] at hS2
          have hv2 : (2 : ℤ) • Pi.single k₂ (1 : ℤ) ∈ G := hS2
          rw [h11] at hS1
          simp only [Nat.cast_one, mul_one] at hS1
          have hv1 : (2 : ℤ) • Pi.single k₁ (1 : ℤ) ∈ G := by
            have hsub := AddSubgroup.sub_mem G hS1
              (AddSubgroup.zsmul_mem G hv2 (((u₁ ∩ T k₂).card / 2 : ℕ) : ℤ))
            simpa only [smul_smul, mul_comm (2 : ℤ), add_sub_cancel_right] using hsub
          rcases hk_cases with rfl | rfl <;> assumption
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
        exact hfrom_sub {a₁, a₂} {a₁, b} h11 h22 (Or.inr h21)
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
          have hle : ({a₁, a₂} ∩ T k₂).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          omega
        obtain ⟨b₁, hb₁, b₂, hb₂, hb_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (T k₂).card)
        have h22 : ({b₁, b₂} ∩ T k₂).card / 2 = 1 := by
          have hsub : {b₁, b₂} ⊆ T k₂ := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hb_ne]
        exact hfrom_sub {a₁, a₂} {b₁, b₂} h11 h22 (Or.inl h12)
  obtain ⟨w, hw_mem, hw_span⟩ := hex_gens
  obtain ⟨rows, hrows⟩ := P.exists_rows_of_rowSpace hw_mem
  have hspan : AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) =
      P.halfLattice := by
    rw [← hw_span]
    congr 1
    ext y
    simp [hrows]
  obtain ⟨h1, h2⟩ := P.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan
  exact ⟨rows, hspan, h1, h2⟩

/-- **Lemma 1 (`lem_minor`, exact equality for `N ≤ 5`)**:
every Pauli-`Z` circuit with at most `5` rotations unconditionally admits `N` rows of
`(U A)_{mod 2}` generating `P.halfLattice`, giving `V_U = 2^N * |det(M*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_le_five (P : PauliZCircuit n N) (hN : N ≤ 5) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  have hbound := P.rotations_le_two_pow_rowSpaceRank_sub_one
  have hcodim : N - P.rowSpaceRank ≤ 2 := by
    generalize P.rowSpaceRank = r at hbound ⊢
    rcases Nat.lt_or_ge r 3 with hr | hr
    · interval_cases r <;> (norm_num at hbound; omega)
    · omega
  exact P.exists_bordered_hadamard_minor_eq_of_codim_le_two hcodim

/-- **Lemma 1 (`lem_minor`, exact equality for `n ≤ 2` qubits)**:
every Pauli-`Z` circuit on at most `2` qubits unconditionally satisfies Lemma 1 with exact
equality. -/
theorem exists_bordered_hadamard_minor_eq_of_qubits_le_two (P : PauliZCircuit n N)
    (hn : n ≤ 2) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  have hN : N ≤ 5 := by
    have hcard := P.card_le
    have h2 : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hn
    omega
  exact P.exists_bordered_hadamard_minor_eq_of_le_five hN

/-! ### 3. High-Density Exact Equality (`2^r - 4 ≤ N`, `r ≤ 3`, and `n ≤ 3`) -/

private lemma zmod2_linearIndependent_two {r : ℕ} {a b : Fin r → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    LinearIndependent (ZMod 2) ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
  intro i
  rcases zmod2_cases (c 0) with hc0 | hc0 <;> rcases zmod2_cases (c 1) with hc1 | hc1
  · fin_cases i <;> assumption
  · rw [hc0, hc1, zero_smul, one_smul, zero_add] at hc'; exact absurd hc' hb
  · rw [hc0, hc1, zero_smul, one_smul, add_zero] at hc'; exact absurd hc' ha
  · rw [hc0, hc1, one_smul, one_smul] at hc'
    have hneg : -b = b := funext fun k ↦ by rcases zmod2_cases (b k) with hk | hk <;> simp [hk]
    have heq : a = b := by rw [← hneg]; exact add_eq_zero_iff_eq_neg.mp hc'
    exact absurd heq hab

private lemma zmod2_linearIndependent_three {r : ℕ} {a b c : Fin r → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![a, b])
    (h0 : c ≠ 0) (ha : c ≠ a) (hb : c ≠ b) (hab : c ≠ a + b) :
    LinearIndependent (ZMod 2) ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hf' : f 0 • a + f 1 • b + f 2 • c = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hf
  have hf2 : f 2 = 0 := by
    by_contra hnz
    have h1 : f 2 = 1 := (zmod2_cases (f 2)).resolve_left hnz
    rw [h1, one_smul, add_eq_zero_iff_eq_neg] at hf'
    have hneg : ∀ z : Fin r → ZMod 2, -z = z := fun z ↦
      funext fun i ↦ by rcases zmod2_cases (z i) with hz | hz <;> simp [hz]
    have hceq : c = f 0 • a + f 1 • b := by rw [← hneg c, ← hf']
    rcases zmod2_cases (f 0) with h0f | h0f <;>
      rcases zmod2_cases (f 1) with h1f | h1f <;> simp_all
  rw [hf2, zero_smul, add_zero] at hf'
  have hf01 : ∀ j : Fin 2, (![f 0, f 1] j) = 0 :=
    Fintype.linearIndependent_iff.mp hli ![f 0, f 1] (by simpa [Fin.sum_univ_two] using hf')
  intro i
  fin_cases i
  · exact hf01 0
  · exact hf01 1
  · exact hf2

private lemma zmod2_linearIndependent_four {r : ℕ} {a b c d : Fin r → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![a, b, c])
    (hnot : ∀ α β γ : ZMod 2, d ≠ α • a + β • b + γ • c) :
    LinearIndependent (ZMod 2) ![a, b, c, d] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hf' : f 0 • a + f 1 • b + f 2 • c + f 3 • d = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hf
  have hf3 : f 3 = 0 := by
    by_contra hnz
    have h1 : f 3 = 1 := (zmod2_cases (f 3)).resolve_left hnz
    rw [h1, one_smul, add_eq_zero_iff_eq_neg] at hf'
    have hneg : ∀ z : Fin r → ZMod 2, -z = z := fun z ↦
      funext fun i ↦ by rcases zmod2_cases (z i) with hz | hz <;> simp [hz]
    have hdeq : d = f 0 • a + f 1 • b + f 2 • c := by rw [← hneg d, ← hf']
    exact hnot (f 0) (f 1) (f 2) hdeq
  rw [hf3, zero_smul, add_zero] at hf'
  have hf012 : ∀ j : Fin 3, (![f 0, f 1, f 2] j) = 0 :=
    Fintype.linearIndependent_iff.mp hli ![f 0, f 1, f 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hf')
  intro i
  fin_cases i
  · exact hf012 0
  · exact hf012 1
  · exact hf012 2
  · exact hf3

private lemma sum_filter_eq_of_forall_coord {r N : ℕ}
    (P Q : (Fin r → ZMod 2) → Prop) [DecidablePred P] [DecidablePred Q]
    (col : Fin N → (Fin r → ZMod 2))
    (hw : ∀ j : Fin N, ∃ w : Fin r → ZMod 2,
      dotProduct w (col j) = 0 ∧ ∀ x, (P x ↔ Q (x + w))) :
    ∑ x ∈ Finset.univ.filter P, (fun j ↦ (((dotProduct x (col j)).val : ℕ) : ℤ)) =
      ∑ x ∈ Finset.univ.filter Q, (fun j ↦ (((dotProduct x (col j)).val : ℕ) : ℤ)) := by
  funext j
  simp only [Finset.sum_apply]
  obtain ⟨w, hw0, hw_iff⟩ := hw j
  refine Finset.sum_bij (fun x _ ↦ x + w) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (hw_iff x).mp hx
  · intro x₁ _ x₂ _ h
    exact add_right_cancel h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y - w, ?_, sub_add_cancel y w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hw_iff (y - w)).mpr (by simpa [sub_add_cancel] using hy)
  · intro x _
    rw [add_dotProduct, hw0, add_zero]

private lemma zmod2_three_dep_sum_eq {r : ℕ} {d₁ d₂ d₃ : Fin r → ZMod 2}
    (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) (h3 : d₃ ≠ 0)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (hdep : ¬ LinearIndependent (ZMod 2) ![d₁, d₂, d₃]) :
    d₃ = d₁ + d₂ := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc, hne⟩ := hdep
  have hc' : c 0 • d₁ + c 1 • d₂ + c 2 • d₃ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hneg : ∀ z : Fin r → ZMod 2, -z = z := fun z ↦
    funext fun i ↦ by rcases zmod2_cases (z i) with hz | hz <;> simp [hz]
  rcases zmod2_cases (c 0) with c0 | c0 <;>
    rcases zmod2_cases (c 1) with c1 | c1 <;>
    rcases zmod2_cases (c 2) with c2 | c2
  · obtain ⟨i, hi⟩ := hne; fin_cases i <;> simp [c0, c1, c2] at hi
  · simp only [c0, c1, c2, zero_smul, one_smul, zero_add] at hc'; exact absurd hc' h3
  · simp only [c0, c1, c2, zero_smul, one_smul, zero_add, add_zero] at hc'; exact absurd hc' h2
  · simp only [c0, c1, c2, zero_smul, one_smul, zero_add] at hc'
    rw [add_eq_zero_iff_eq_neg, hneg] at hc'; exact absurd hc' h23
  · simp only [c0, c1, c2, zero_smul, one_smul, add_zero] at hc'; exact absurd hc' h1
  · simp only [c0, c1, c2, zero_smul, one_smul, add_zero] at hc'
    rw [add_eq_zero_iff_eq_neg, hneg] at hc'; exact absurd hc' h13
  · simp only [c0, c1, c2, zero_smul, one_smul, add_zero] at hc'
    rw [add_eq_zero_iff_eq_neg, hneg] at hc'; exact absurd hc' h12
  · simp only [c0, c1, c2, one_smul] at hc'
    have heq : d₃ = -(d₁ + d₂) := eq_neg_of_add_eq_zero_right hc'
    rw [hneg] at heq; exact heq

private lemma coset_four_sum_identity {r N : ℕ} (col : Fin N → (Fin r → ZMod 2))
    {p₁ p₂ p₃ : Fin r → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![p₁, p₂, p₃])
    (hcol_ne : ∀ j, col j ≠ 0 ∧ col j ≠ p₁ ∧ col j ≠ p₂ ∧ col j ≠ p₃) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ dotProduct x p₂ = 0 ∧ dotProduct x p₃ = 0),
        (fun j ↦ (((dotProduct x (col j)).val : ℕ) : ℤ)) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ dotProduct x p₂ = 1 ∧ dotProduct x p₃ = 1),
        (fun j ↦ (((dotProduct x (col j)).val : ℕ) : ℤ)) := by
  obtain ⟨w₁, hw₁⟩ := zmod2_exists_dotProduct_eq ![p₁, p₂, p₃] hli ![1, 1, 1]
  have hw1 : dotProduct w₁ p₁ = 1 := by simpa using hw₁ 0
  have hw2 : dotProduct w₁ p₂ = 1 := by simpa using hw₁ 1
  have hw3 : dotProduct w₁ p₃ = 1 := by simpa using hw₁ 2
  refine sum_filter_eq_of_forall_coord _ _ col fun j ↦ ?_
  rcases hcol_ne j with ⟨hc0, hc1, hc2, hc3⟩
  have hz2 : ∀ a : ZMod 2, a + 1 = 1 ↔ a = 0 := by decide
  by_cases h12 : col j = p₁ + p₂
  · refine ⟨w₁, by rw [h12, dotProduct_add, hw1, hw2]; decide,
      fun x ↦ by simp [add_dotProduct, hw2, hw3, hz2]⟩
  · by_cases h13 : col j = p₁ + p₃
    · refine ⟨w₁, by rw [h13, dotProduct_add, hw1, hw3]; decide,
        fun x ↦ by simp [add_dotProduct, hw2, hw3, hz2]⟩
    · by_cases h23 : col j = p₂ + p₃
      · refine ⟨w₁, by rw [h23, dotProduct_add, hw2, hw3]; decide,
          fun x ↦ by simp [add_dotProduct, hw2, hw3, hz2]⟩
      · by_cases h123 : col j = p₁ + p₂ + p₃
        · obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![p₁, p₂, p₃] hli ![0, 1, 1]
          have hwa : dotProduct w p₁ = 0 := by simpa using hw 0
          have hwb : dotProduct w p₂ = 1 := by simpa using hw 1
          have hwc : dotProduct w p₃ = 1 := by simpa using hw 2
          refine ⟨w, by rw [h123, dotProduct_add, dotProduct_add, hwa, hwb, hwc]; decide,
            fun x ↦ by simp [add_dotProduct, hwb, hwc, hz2]⟩
        · have hli4 : LinearIndependent (ZMod 2) ![p₁, p₂, p₃, col j] := by
            refine zmod2_linearIndependent_four hli fun α β γ ↦ ?_
            rcases zmod2_cases α with rfl | rfl <;>
              rcases zmod2_cases β with rfl | rfl <;>
              rcases zmod2_cases γ with rfl | rfl
            · simp only [zero_smul, zero_add]; exact hc0
            · simp only [zero_smul, one_smul, zero_add]; exact hc3
            · simp only [zero_smul, one_smul, zero_add, add_zero]; exact hc2
            · simp only [zero_smul, one_smul, zero_add]; exact h23
            · simp only [zero_smul, one_smul, add_zero]; exact hc1
            · simp only [zero_smul, one_smul, add_zero]; exact h13
            · simp only [zero_smul, one_smul, add_zero]; exact h12
            · simp only [one_smul]; exact h123
          obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![p₁, p₂, p₃, col j] hli4 ![0, 1, 1, 0]
          have hwb : dotProduct w p₂ = 1 := by simpa using hw 1
          have hwc : dotProduct w p₃ = 1 := by simpa using hw 2
          have hwj : dotProduct w (col j) = 0 := by simpa using hw 3
          refine ⟨w, hwj, fun x ↦ by simp [add_dotProduct, hwb, hwc, hz2]⟩

/-- **Lemma 1 (`lem_minor`, exact equality for high-density circuits `2^r - 4 ≤ N`)**:
whenever `2 ^ P.rowSpaceRank - 4 ≤ N`, there exist `N` rows of `(U A)_{mod 2}` generating
`P.halfLattice` over `ℤ`, giving `V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_high_density (P : PauliZCircuit n N)
    (hN : 2 ^ P.rowSpaceRank - 4 ≤ N) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  by_cases hN5 : N ≤ 5
  · exact P.exists_bordered_hadamard_minor_eq_of_le_five hN5
  let r := P.rowSpaceRank
  obtain ⟨eV, col, hcol_ne, hcol_inj, heV_eval⟩ := P.exists_col_encoding
  let S : Finset (Fin r → ZMod 2) := Finset.univ.image col
  let D : Finset (Fin r → ZMod 2) := (Finset.univ \ S).erase 0
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Fintype.card_fin]
  have h0_not_S : (0 : Fin r → ZMod 2) ∉ S := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact hcol_ne j hj
  have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
  have h0_mem : (0 : Fin r → ZMod 2) ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_not_S⟩
  have hD_card : D.card = 2 ^ r - 1 - N := by
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_sdiff_of_subset hS_sub, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, hS_card]
    omega
  have hN' : 2 ^ r - 4 ≤ N := hN
  have hN_le : N ≤ 2 ^ r - 1 := P.rotations_le_two_pow_rowSpaceRank_sub_one
  have hD_le : D.card ≤ 3 := by omega
  let φ : (Fin r → ZMod 2) → (Fin N → ℤ) := fun x j ↦ (((dotProduct x (col j)).val : ℕ) : ℤ)
  have hφ_zero : φ 0 = 0 := by funext j; simp [φ]
  have hφ_eq_lift : ∀ x, φ x = zmod2Lift (eV x).1 := fun x ↦ by
    funext j; simp [φ, zmod2Lift_apply, heV_eval]
  have hD_prop : ∀ d ∈ D, d ≠ 0 := fun d hd ↦ (Finset.mem_erase.mp hd).1
  have hcol_not_D : ∀ j : Fin N, col j ≠ 0 ∧ col j ∉ D := fun j ↦ by
    refine ⟨hcol_ne j, fun hj ↦ ?_⟩
    have hj' := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
    exact hj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  -- Helper: given `J ⊆ Finset.univ.erase 0` of size `D.card` such that `φ x` lies in
  -- `closure (φ '' ((Finset.univ.erase 0) \ J))` for all `x ∈ J`, finish Lemma 1.
  have hfinish_J : ∀ J : Finset (Fin r → ZMod 2),
      (0 : Fin r → ZMod 2) ∉ J → J.card = D.card →
      (∀ x ∈ J, φ x ∈ AddSubgroup.closure (φ '' (((Finset.univ.erase 0) \ J : Finset _) : Set _))) →
      ∃ rows : Fin N → QubitBasis n,
        AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
        P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
        P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
    intro J h0J hJ_card hJ_mem
    let U : Finset (Fin r → ZMod 2) := Finset.univ.erase 0 \ J
    have hJ_sub : J ⊆ Finset.univ.erase 0 := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h0 ↦ h0J (h0 ▸ hx), Finset.mem_univ _⟩
    have hU_card : U.card = N := by
      rw [Finset.card_sdiff_of_subset hJ_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hJ_card, hD_card]
      omega
    let eU : Fin N ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
    let w : Fin N → (Fin N → ZMod 2) := fun i ↦ (eV (eU i).1).1
    have hw_mem : ∀ i, w i ∈ P.rowSpace := fun i ↦ (eV (eU i).1).2
    obtain ⟨rows, hrows⟩ := P.exists_rows_of_rowSpace hw_mem
    have hrange_eq : Set.range (fun i : Fin N ↦ P.subBinary rows i) = φ '' (U : Set _) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(eU i).1, (eU i).2, by rw [hrows i, ← hφ_eq_lift]⟩
      · rintro ⟨x, hxU, rfl⟩
        refine ⟨eU.symm ⟨x, hxU⟩, ?_⟩
        rw [hrows, ← hφ_eq_lift]
        simp
    have hspan : AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) =
        P.halfLattice := by
      rw [hrange_eq]
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨x, _, rfl⟩
        rw [hφ_eq_lift, P.halfLattice_eq_closure]
        exact AddSubgroup.subset_closure ⟨(eV x).1, (eV x).2, rfl⟩
      · rw [P.halfLattice_eq_closure, AddSubgroup.closure_le]
        rintro _ ⟨v, hv, rfl⟩
        let x : Fin r → ZMod 2 := eV.symm ⟨v, hv⟩
        have hv_eq : zmod2Lift v = φ x := by rw [hφ_eq_lift]; simp [x]
        rw [hv_eq]
        by_cases hx0 : x = 0
        · rw [hx0, hφ_zero]; exact AddSubgroup.zero_mem _
        · by_cases hxJ : x ∈ J
          · exact hJ_mem x hxJ
          · refine AddSubgroup.subset_closure ⟨x, ?_, rfl⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hxJ⟩
    obtain ⟨h1, h2⟩ := P.latticeVolume_eq_bordered_hadamard_minor_of_span rows hspan
    exact ⟨rows, hspan, h1, h2⟩
  -- Helper: a finite sum over a Finset `s ⊆ U` of `φ` belongs to `closure (φ '' U)`.
  have hsum_mem : ∀ (U : Finset (Fin r → ZMod 2)) (s : Finset (Fin r → ZMod 2)),
      (∀ x ∈ s, x = 0 ∨ x ∈ U) →
      ∑ x ∈ s, φ x ∈ AddSubgroup.closure (φ '' (U : Set _)) := by
    intro U s hs
    refine AddSubgroup.sum_mem _ fun x hx ↦ ?_
    rcases hs x hx with rfl | hxU
    · rw [hφ_zero]; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨x, hxU, rfl⟩
  have hD_cases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 := by omega
  rcases hD_cases with hDc | hDc | hDc | hDc
  · exact hfinish_J ∅ (by simp) (by simp [hDc]) (fun x hx ↦ by simp at hx)
  · obtain ⟨d₁, hd₁⟩ := Finset.card_eq_one.mp hDc
    have hd1_ne : d₁ ≠ 0 := hD_prop d₁ (by rw [hd₁]; simp)
    have hli1 : LinearIndependent (ZMod 2) ![d₁] :=
      Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i
        have hc0 : c 0 • d₁ = 0 := by simpa using hc
        exact (zmod2_cases (c 0)).resolve_right fun h ↦ hd1_ne (by simpa [h] using hc0)
    obtain ⟨x₁, hx₁⟩ := zmod2_exists_dotProduct_eq ![d₁] hli1 ![1]
    have hx1_dot : dotProduct x₁ d₁ = 1 := by simpa using hx₁ 0
    have hx1_ne0 : x₁ ≠ 0 := fun h ↦ by simp [h] at hx1_dot
    refine hfinish_J {x₁} (by simp [hx1_ne0.symm]) (by simp [hDc]) fun x hx ↦ ?_
    have hxeq : x = x₁ := by simpa using hx
    rw [hxeq]
    let U := Finset.univ.erase 0 \ {x₁}
    have hsum_id : ∑ y ∈ Finset.univ.filter (fun y ↦ dotProduct y d₁ = 1), φ y =
        ∑ y ∈ Finset.univ.filter (fun y ↦ dotProduct y d₁ = 0), φ y := by
      refine sum_filter_eq_of_forall_coord _ _ col fun j ↦ ?_
      obtain ⟨hc0, hcnD⟩ := hcol_not_D j
      have hne_d1 : col j ≠ d₁ := fun h ↦ hcnD (by rw [hd₁, h]; simp)
      have hli2 : LinearIndependent (ZMod 2) ![d₁, col j] :=
        zmod2_linearIndependent_two hd1_ne hc0 hne_d1.symm
      obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![d₁, col j] hli2 ![1, 0]
      have hwd1 : dotProduct w d₁ = 1 := by simpa using hw 0
      have hwj : dotProduct w (col j) = 0 := by simpa using hw 1
      refine ⟨w, hwj, fun y ↦ by
        simpa only [add_dotProduct, hwd1] using (by decide : ∀ a : ZMod 2, a = 1 ↔ a + 1 = 0) _⟩
    let S₁ := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 1)
    let S₀ := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 0)
    have hx1_mem : x₁ ∈ S₁ := by simp [S₁, hx1_dot]
    have hsplit : φ x₁ + ∑ y ∈ S₁.erase x₁, φ y = ∑ y ∈ S₀, φ y := by
      rw [Finset.add_sum_erase S₁ φ hx1_mem]; exact hsum_id
    rw [eq_sub_of_add_eq hsplit]
    refine AddSubgroup.sub_mem _ (hsum_mem U S₀ fun y hy ↦ ?_)
        (hsum_mem U (S₁.erase x₁) fun y hy ↦ ?_)
    · by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩
        intro hy1
        have hyx : y = x₁ := by simpa using hy1
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, hyx, hx1_dot] at hy
        exact absurd hy (by decide)
    · right
      have hne_y : y ≠ x₁ := (Finset.mem_erase.mp hy).1
      have hyS1 : y ∈ S₁ := (Finset.mem_erase.mp hy).2
      have hyd : dotProduct y d₁ = 1 := (Finset.mem_filter.mp hyS1).2
      have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hyd
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, by simp [hne_y]⟩
  · obtain ⟨d₁, d₂, hd_ne, hd₁₂⟩ := Finset.card_eq_two.mp hDc
    have hd1_ne : d₁ ≠ 0 := hD_prop d₁ (by rw [hd₁₂]; simp)
    have hd2_ne : d₂ ≠ 0 := hD_prop d₂ (by rw [hd₁₂]; simp)
    have hli2 : LinearIndependent (ZMod 2) ![d₁, d₂] :=
      zmod2_linearIndependent_two hd1_ne hd2_ne hd_ne
    obtain ⟨x₁, hx₁⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli2 ![1, 0]
    obtain ⟨x₂, hx₂⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli2 ![1, 1]
    have hx1_d1 : dotProduct x₁ d₁ = 1 := by simpa using hx₁ 0
    have hx1_d2 : dotProduct x₁ d₂ = 0 := by simpa using hx₁ 1
    have hx2_d1 : dotProduct x₂ d₁ = 1 := by simpa using hx₂ 0
    have hx2_d2 : dotProduct x₂ d₂ = 1 := by simpa using hx₂ 1
    have hx12_ne : x₁ ≠ x₂ := fun h ↦ by rw [h, hx2_d2] at hx1_d2; exact absurd hx1_d2 (by decide)
    have hx1_ne0 : x₁ ≠ 0 := fun h ↦ by simp [h] at hx1_d1
    have hx2_ne0 : x₂ ≠ 0 := fun h ↦ by simp [h] at hx2_d1
    refine hfinish_J {x₁, x₂} (by simp [hx1_ne0.symm, hx2_ne0.symm])
        (by rw [Finset.card_pair hx12_ne, hDc]) fun x hx ↦ ?_
    let U := Finset.univ.erase 0 \ {x₁, x₂}
    have hw_11 : ∀ j : Fin N, ∃ w : Fin r → ZMod 2,
        dotProduct w (col j) = 0 ∧ dotProduct w d₁ = 1 ∧ dotProduct w d₂ = 1 := by
      intro j
      obtain ⟨hc0, hcnD⟩ := hcol_not_D j
      have hne1 : col j ≠ d₁ := fun h ↦ hcnD (by rw [hd₁₂, h]; simp)
      have hne2 : col j ≠ d₂ := fun h ↦ hcnD (by rw [hd₁₂, h]; simp)
      by_cases h12 : col j = d₁ + d₂
      · obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli2 ![1, 1]
        have hw1 : dotProduct w d₁ = 1 := by simpa using hw 0
        have hw2 : dotProduct w d₂ = 1 := by simpa using hw 1
        refine ⟨w, ?_, hw1, hw2⟩; rw [h12, dotProduct_add, hw1, hw2]; decide
      · have hli3 : LinearIndependent (ZMod 2) ![d₁, d₂, col j] :=
          zmod2_linearIndependent_three hli2 hc0 hne1 hne2 h12
        obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂, col j] hli3 ![1, 1, 0]
        exact ⟨w, by simpa using hw 2, by simpa using hw 0, by simpa using hw 1⟩
    let C10 := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 1 ∧ dotProduct y d₂ = 0)
    let C01 := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 0 ∧ dotProduct y d₂ = 1)
    let C11 := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 1 ∧ dotProduct y d₂ = 1)
    let C00 := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 0 ∧ dotProduct y d₂ = 0)
    have hsum_10 : ∑ y ∈ C10, φ y = ∑ y ∈ C01, φ y := by
      refine sum_filter_eq_of_forall_coord _ _ col fun j ↦ ?_
      obtain ⟨w, hwj, hw1, hw2⟩ := hw_11 j
      refine ⟨w, hwj, fun y ↦ by
        simpa only [add_dotProduct, hw1, hw2] using
          (by decide : ∀ a b : ZMod 2, (a = 1 ∧ b = 0) ↔ (a + 1 = 0 ∧ b + 1 = 1)) _ _⟩
    have hsum_11 : ∑ y ∈ C11, φ y = ∑ y ∈ C00, φ y := by
      refine sum_filter_eq_of_forall_coord _ _ col fun j ↦ ?_
      obtain ⟨w, hwj, hw1, hw2⟩ := hw_11 j
      refine ⟨w, hwj, fun y ↦ by
        simpa only [add_dotProduct, hw1, hw2] using
          (by decide : ∀ a b : ZMod 2, (a = 1 ∧ b = 1) ↔ (a + 1 = 0 ∧ b + 1 = 0)) _ _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> rw [hx]
    · have hmem : x₁ ∈ C10 := by simp [C10, hx1_d1, hx1_d2]
      have hsolve : φ x₁ = (∑ y ∈ C01, φ y) - ∑ y ∈ C10.erase x₁, φ y :=
        eq_sub_of_add_eq (by rw [Finset.add_sum_erase C10 φ hmem]; exact hsum_10)
      rw [hsolve]
      refine AddSubgroup.sub_mem _ (hsum_mem U C01 fun y hy ↦ ?_)
          (hsum_mem U (C10.erase x₁) fun y hy ↦ ?_)
      · have hy' := (Finset.mem_filter.mp hy).2
        have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy'
        have hyx1 : y ≠ x₁ := fun h ↦ by rw [h, hx1_d1] at hy'; exact absurd hy'.1 (by decide)
        have hyx2 : y ≠ x₂ := fun h ↦ by rw [h, hx2_d1] at hy'; exact absurd hy'.1 (by decide)
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩,
          by simp [hyx1, hyx2]⟩)
      · have hyx1 : y ≠ x₁ := (Finset.mem_erase.mp hy).1
        have hy' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
        have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy'
        have hyx2 : y ≠ x₂ := fun h ↦ by rw [h, hx2_d2] at hy'; exact absurd hy'.2 (by decide)
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩,
          by simp [hyx1, hyx2]⟩)
    · have hmem : x₂ ∈ C11 := by simp [C11, hx2_d1, hx2_d2]
      have hsolve : φ x₂ = (∑ y ∈ C00, φ y) - ∑ y ∈ C11.erase x₂, φ y :=
        eq_sub_of_add_eq (by rw [Finset.add_sum_erase C11 φ hmem]; exact hsum_11)
      rw [hsolve]
      refine AddSubgroup.sub_mem _ (hsum_mem U C00 fun y hy ↦ ?_)
          (hsum_mem U (C11.erase x₂) fun y hy ↦ ?_)
      · by_cases hy0 : y = 0
        · exact Or.inl hy0
        · have hy' := (Finset.mem_filter.mp hy).2
          have hyx1 : y ≠ x₁ := fun h ↦ by rw [h, hx1_d1] at hy'; exact absurd hy'.1 (by decide)
          have hyx2 : y ≠ x₂ := fun h ↦ by rw [h, hx2_d1] at hy'; exact absurd hy'.1 (by decide)
          exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩,
            by simp [hyx1, hyx2]⟩)
      · have hyx2 : y ≠ x₂ := (Finset.mem_erase.mp hy).1
        have hy' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
        have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy'
        have hyx1 : y ≠ x₁ := fun h ↦ by rw [h, hx1_d2] at hy'; exact absurd hy'.2 (by decide)
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩,
          by simp [hyx1, hyx2]⟩)
  · obtain ⟨d₁, S2, hd1_not, hD_ins, hS2_card⟩ := Finset.card_eq_succ.mp hDc
    obtain ⟨d₂, d₃, hd23, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
    have hD_eq : D = {d₁, d₂, d₃} := by rw [← hD_ins, hS2_eq]
    have hd12 : d₁ ≠ d₂ := fun h ↦ hd1_not (by rw [hS2_eq, h]; simp)
    have hd13 : d₁ ≠ d₃ := fun h ↦ hd1_not (by rw [hS2_eq, h]; simp)
    have hd1_ne : d₁ ≠ 0 := hD_prop d₁ (by rw [hD_eq]; simp)
    have hd2_ne : d₂ ≠ 0 := hD_prop d₂ (by rw [hD_eq]; simp)
    have hd3_ne : d₃ ≠ 0 := hD_prop d₃ (by rw [hD_eq]; simp)
    have hcol_avoid : ∀ j : Fin N, col j ≠ 0 ∧ col j ≠ d₁ ∧ col j ≠ d₂ ∧ col j ≠ d₃ := fun j ↦ by
      obtain ⟨hc0, hcnD⟩ := hcol_not_D j
      refine ⟨hc0, fun h ↦ hcnD (by rw [hD_eq, h]; simp),
        fun h ↦ hcnD (by rw [hD_eq, h]; simp), fun h ↦ hcnD (by rw [hD_eq, h]; simp)⟩
    by_cases hli3 : LinearIndependent (ZMod 2) ![d₁, d₂, d₃]
    · obtain ⟨x₁, hx₁⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂, d₃] hli3 ![1, 0, 0]
      obtain ⟨x₂, hx₂⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂, d₃] hli3 ![0, 1, 0]
      obtain ⟨x₃, hx₃⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂, d₃] hli3 ![0, 0, 1]
      have hx1_1 : dotProduct x₁ d₁ = 1 := by simpa using hx₁ 0
      have hx1_2 : dotProduct x₁ d₂ = 0 := by simpa using hx₁ 1
      have hx1_3 : dotProduct x₁ d₃ = 0 := by simpa using hx₁ 2
      have hx2_1 : dotProduct x₂ d₁ = 0 := by simpa using hx₂ 0
      have hx2_2 : dotProduct x₂ d₂ = 1 := by simpa using hx₂ 1
      have hx2_3 : dotProduct x₂ d₃ = 0 := by simpa using hx₂ 2
      have hx3_1 : dotProduct x₃ d₁ = 0 := by simpa using hx₃ 0
      have hx3_2 : dotProduct x₃ d₂ = 0 := by simpa using hx₃ 1
      have hx3_3 : dotProduct x₃ d₃ = 1 := by simpa using hx₃ 2
      have hx12 : x₁ ≠ x₂ := fun h ↦ by rw [h, hx2_1] at hx1_1; exact absurd hx1_1 (by decide)
      have hx13 : x₁ ≠ x₃ := fun h ↦ by rw [h, hx3_1] at hx1_1; exact absurd hx1_1 (by decide)
      have hx23 : x₂ ≠ x₃ := fun h ↦ by rw [h, hx3_2] at hx2_2; exact absurd hx2_2 (by decide)
      have hx1_0 : x₁ ≠ 0 := fun h ↦ by simp [h] at hx1_1
      have hx2_0 : x₂ ≠ 0 := fun h ↦ by simp [h] at hx2_2
      have hx3_0 : x₃ ≠ 0 := fun h ↦ by simp [h] at hx3_3
      have hJ_card : ({x₁, x₂, x₃} : Finset (Fin r → ZMod 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
      refine hfinish_J {x₁, x₂, x₃} (by simp [hx1_0.symm, hx2_0.symm, hx3_0.symm])
          (by rw [hJ_card, hDc]) fun x hx ↦ ?_
      let U := Finset.univ.erase 0 \ {x₁, x₂, x₃}
      have hsolve_symm : ∀ (p₁ p₂ p₃ : Fin r → ZMod 2) (xi : Fin r → ZMod 2),
          LinearIndependent (ZMod 2) ![p₁, p₂, p₃] →
          (∀ j, col j ≠ 0 ∧ col j ≠ p₁ ∧ col j ≠ p₂ ∧ col j ≠ p₃) →
          dotProduct xi p₂ = 0 → dotProduct xi p₃ = 0 →
          (∀ y ∈ ({x₁, x₂, x₃} : Finset _), y ≠ xi →
            ¬ (dotProduct y p₂ = 0 ∧ dotProduct y p₃ = 0) ∧
            ¬ (dotProduct y p₂ = 1 ∧ dotProduct y p₃ = 1)) →
          φ xi ∈ AddSubgroup.closure (φ '' (U : Set (Fin r → ZMod 2))) := by
        intro p₁ p₂ p₃ xi hli_p hcol_p hxi2 hxi3 havoid
        let A0 := Finset.univ.filter (fun y ↦ dotProduct y p₂ = 0 ∧ dotProduct y p₃ = 0)
        let A1 := Finset.univ.filter (fun y ↦ dotProduct y p₂ = 1 ∧ dotProduct y p₃ = 1)
        have hsum_eq := coset_four_sum_identity col hli_p hcol_p
        have hxi_mem : xi ∈ A0 := by simp [A0, hxi2, hxi3]
        have hsolve : φ xi = (∑ y ∈ A1, φ y) - ∑ y ∈ A0.erase xi, φ y :=
          eq_sub_of_add_eq (by rw [Finset.add_sum_erase A0 φ hxi_mem]; exact hsum_eq)
        rw [hsolve]
        refine AddSubgroup.sub_mem _ (hsum_mem U A1 fun y hy ↦ ?_)
            (hsum_mem U (A0.erase xi) fun y hy ↦ ?_)
        · have hy' := (Finset.mem_filter.mp hy).2
          have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy'
          right
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩
          intro hyJ
          by_cases hyx : y = xi
          · rw [hyx, hxi2] at hy'; exact absurd hy'.1 (by decide)
          · exact (havoid y hyJ hyx).2 hy'
        · have hyxi : y ≠ xi := (Finset.mem_erase.mp hy).1
          have hy' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
          by_cases hy0 : y = 0
          · exact Or.inl hy0
          · right
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩
            intro hyJ; exact (havoid y hyJ hyxi).1 hy'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · refine hsolve_symm d₁ d₂ d₃ x₁ hli3 hcol_avoid hx1_2 hx1_3 fun y hy hy1 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact absurd rfl hy1
        · exact ⟨by simp [hx2_2], by simp [hx2_3]⟩
        · exact ⟨by simp [hx3_3], by simp [hx3_2]⟩
      · have hli_213 : LinearIndependent (ZMod 2) ![d₂, d₁, d₃] := by
          convert hli3.comp (Equiv.swap 0 1) (Equiv.swap 0 1).injective using 1
          ext i j; fin_cases i <;> rfl
        have hcol_213 : ∀ j, col j ≠ 0 ∧ col j ≠ d₂ ∧ col j ≠ d₁ ∧ col j ≠ d₃ := fun j ↦ by
          rcases hcol_avoid j with ⟨a, b, c, d⟩; exact ⟨a, c, b, d⟩
        refine hsolve_symm d₂ d₁ d₃ x₂ hli_213 hcol_213 hx2_1 hx2_3 fun y hy hy2 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨by simp [hx1_1], by simp [hx1_3]⟩
        · exact absurd rfl hy2
        · exact ⟨by simp [hx3_3], by simp [hx3_1]⟩
      · have hli_312 : LinearIndependent (ZMod 2) ![d₃, d₁, d₂] := by
          let σ : Fin 3 ≃ Fin 3 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
          convert hli3.comp σ σ.injective using 1
          ext i j; fin_cases i <;> rfl
        have hcol_312 : ∀ j, col j ≠ 0 ∧ col j ≠ d₃ ∧ col j ≠ d₁ ∧ col j ≠ d₂ := fun j ↦ by
          rcases hcol_avoid j with ⟨a, b, c, d⟩; exact ⟨a, d, b, c⟩
        refine hsolve_symm d₃ d₁ d₂ x₃ hli_312 hcol_312 hx3_1 hx3_2 fun y hy hy3 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨by simp [hx1_1], by simp [hx1_2]⟩
        · exact ⟨by simp [hx2_2], by simp [hx2_1]⟩
        · exact absurd rfl hy3
    · have hd3_eq : d₃ = d₁ + d₂ := zmod2_three_dep_sum_eq hd1_ne hd2_ne hd3_ne hd12 hd13 hd23 hli3
      have hli12 : LinearIndependent (ZMod 2) ![d₁, d₂] :=
        zmod2_linearIndependent_two hd1_ne hd2_ne hd12
      obtain ⟨x₁, hx₁⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli12 ![1, 0]
      obtain ⟨x₂, hx₂⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli12 ![0, 1]
      obtain ⟨x₃, hx₃⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂] hli12 ![1, 1]
      have hx1_1 : dotProduct x₁ d₁ = 1 := by simpa using hx₁ 0
      have hx1_2 : dotProduct x₁ d₂ = 0 := by simpa using hx₁ 1
      have hx2_1 : dotProduct x₂ d₁ = 0 := by simpa using hx₂ 0
      have hx2_2 : dotProduct x₂ d₂ = 1 := by simpa using hx₂ 1
      have hx3_1 : dotProduct x₃ d₁ = 1 := by simpa using hx₃ 0
      have hx3_2 : dotProduct x₃ d₂ = 1 := by simpa using hx₃ 1
      have hx12 : x₁ ≠ x₂ := fun h ↦ by rw [h, hx2_1] at hx1_1; exact absurd hx1_1 (by decide)
      have hx13 : x₁ ≠ x₃ := fun h ↦ by rw [h, hx3_2] at hx1_2; exact absurd hx1_2 (by decide)
      have hx23 : x₂ ≠ x₃ := fun h ↦ by rw [h, hx3_1] at hx2_1; exact absurd hx2_1 (by decide)
      have hx1_0 : x₁ ≠ 0 := fun h ↦ by simp [h] at hx1_1
      have hx2_0 : x₂ ≠ 0 := fun h ↦ by simp [h] at hx2_2
      have hx3_0 : x₃ ≠ 0 := fun h ↦ by simp [h] at hx3_1
      have hJ_card : ({x₁, x₂, x₃} : Finset (Fin r → ZMod 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
      refine hfinish_J {x₁, x₂, x₃} (by simp [hx1_0.symm, hx2_0.symm, hx3_0.symm])
          (by rw [hJ_card, hDc]) fun x hx ↦ ?_
      let U := Finset.univ.erase 0 \ {x₁, x₂, x₃}
      let C00 := Finset.univ.filter (fun y ↦ dotProduct y d₁ = 0 ∧ dotProduct y d₂ = 0)
      have hsolve_ab : ∀ (a b : ZMod 2) (xi : Fin r → ZMod 2),
          (a = 1 ∨ b = 1) → dotProduct xi d₁ = a → dotProduct xi d₂ = b →
          (∀ y ∈ ({x₁, x₂, x₃} : Finset _), y ≠ xi →
            ¬ (dotProduct y d₁ = a ∧ dotProduct y d₂ = b)) →
          φ xi ∈ AddSubgroup.closure (φ '' (U : Set (Fin r → ZMod 2))) := by
        intro a b xi hab hxi1 hxi2 havoid
        let Cab := Finset.univ.filter (fun y ↦ dotProduct y d₁ = a ∧ dotProduct y d₂ = b)
        have hsum_eq : ∑ y ∈ Cab, φ y = ∑ y ∈ C00, φ y := by
          refine sum_filter_eq_of_forall_coord _ _ col fun j ↦ ?_
          rcases hcol_avoid j with ⟨hc0, hc1, hc2, hc3⟩
          have hc12 : col j ≠ d₁ + d₂ := hd3_eq ▸ hc3
          have hli3' : LinearIndependent (ZMod 2) ![d₁, d₂, col j] :=
            zmod2_linearIndependent_three hli12 hc0 hc1 hc2 hc12
          obtain ⟨w, hw⟩ := zmod2_exists_dotProduct_eq ![d₁, d₂, col j] hli3' ![a, b, 0]
          have hw1 : dotProduct w d₁ = a := by simpa using hw 0
          have hw2 : dotProduct w d₂ = b := by simpa using hw 1
          have hwj : dotProduct w (col j) = 0 := by simpa using hw 2
          refine ⟨w, hwj, fun y ↦ ?_⟩
          simp only [add_dotProduct, hw1, hw2]
          have hiff : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
          rw [hiff, hiff]
        have hxi_mem : xi ∈ Cab := by simp [Cab, hxi1, hxi2]
        have hsolve : φ xi = (∑ y ∈ C00, φ y) - ∑ y ∈ Cab.erase xi, φ y :=
          eq_sub_of_add_eq (by rw [Finset.add_sum_erase Cab φ hxi_mem]; exact hsum_eq)
        rw [hsolve]
        refine AddSubgroup.sub_mem _ (hsum_mem U C00 fun y hy ↦ ?_)
            (hsum_mem U (Cab.erase xi) fun y hy ↦ ?_)
        · by_cases hy0 : y = 0
          · exact Or.inl hy0
          · have hy' := (Finset.mem_filter.mp hy).2
            right
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩
            intro hyJ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyJ
            rcases hyJ with rfl | rfl | rfl
            · rw [hx1_1] at hy'; exact absurd hy'.1 (by decide)
            · rw [hx2_2] at hy'; exact absurd hy'.2 (by decide)
            · rw [hx3_1] at hy'; exact absurd hy'.1 (by decide)
        · have hyxi : y ≠ xi := (Finset.mem_erase.mp hy).1
          have hy' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
          have hy0 : y ≠ 0 := fun h ↦ by
            simp only [h, zero_dotProduct] at hy'
            rcases hab with rfl | rfl
            · exact absurd hy'.1 (by decide)
            · exact absurd hy'.2 (by decide)
          right
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩
          intro hyJ; exact havoid y hyJ hyxi hy'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · refine hsolve_ab 1 0 x₁ (Or.inl rfl) hx1_1 hx1_2 fun y hy hy1 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact absurd rfl hy1
        · simp [hx2_1]
        · simp [hx3_2]
      · refine hsolve_ab 0 1 x₂ (Or.inr rfl) hx2_1 hx2_2 fun y hy hy2 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · simp [hx1_1]
        · exact absurd rfl hy2
        · simp [hx3_1]
      · refine hsolve_ab 1 1 x₃ (Or.inl rfl) hx3_1 hx3_2 fun y hy hy3 ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · simp [hx1_2]
        · simp [hx2_1]
        · exact absurd rfl hy3

/-- **Lemma 1 (`lem_minor`, exact equality for `rowSpaceRank ≤ 3`)**:
every Pauli-`Z` circuit whose binary architecture matrix has `ℤ₂`-rank at most `3` unconditionally
admits `N` rows of `(U A)_{mod 2}` generating `P.halfLattice`, giving
`V_U = 2^N * |det(M*)| = |det(Ω'')|`. -/
theorem exists_bordered_hadamard_minor_eq_of_rank_le_three (P : PauliZCircuit n N)
    (hr : P.rowSpaceRank ≤ 3) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  by_cases hN5 : N ≤ 5
  · exact P.exists_bordered_hadamard_minor_eq_of_le_five hN5
  have hhd : 2 ^ P.rowSpaceRank - 4 ≤ N := by
    have hpow : 2 ^ P.rowSpaceRank ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact P.exists_bordered_hadamard_minor_eq_of_high_density hhd

/-- **Lemma 1 (`lem_minor`, exact equality for `n ≤ 3` qubits)**:
every Pauli-`Z` circuit on at most `3` qubits unconditionally satisfies Lemma 1 with exact
equality. -/
theorem exists_bordered_hadamard_minor_eq_of_qubits_le_three (P : PauliZCircuit n N)
    (hn : n ≤ 3) :
    ∃ rows : Fin N → QubitBasis n,
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs :=
  P.exists_bordered_hadamard_minor_eq_of_rank_le_three (P.rowSpaceRank_le_qubits.trans hn)

end PauliZCircuit

end Papers.arxiv_2404_19727
