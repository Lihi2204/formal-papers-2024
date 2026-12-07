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

public import Papers.arxiv_2404_19727.PauliCircuits

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.Divisors
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Lattice Volume, Hadamard Minors, and Extremal Volume Bounds (Section 3.2)

Formalization of Section 3.2 (`sec:characterization`) and Equation `def_vU` of
*Expressiveness of Commutative Quantum Circuits: A Probabilistic Approach* (`arXiv:2404.19727v2`):

- Hadamard determinant bound for `±1` matrices (`pmOne_det_sq_le_pow`, `pmOne_abs_det_le_rpow`),
  derived directly from `TauCeti.Analysis.Matrix.PosSemidef.Determinant`.
- Half-lattice `lat(W/2) = span_ℤ(row_{ℤ₂}(A))` (`PauliZCircuit.halfLattice`), half-lattice volume
  `v_U` (`PauliZCircuit.halfLatticeVolume`), and `V_U = 2^N v_U`
  (`PauliZCircuit.latticeVolume_eq_two_pow_mul_halfLatticeVolume`).
- Unconditional proof that `v_U` is always a power of `2`
  (`PauliZCircuit.halfLatticeVolume_is_pow_two`), proving the Section 5 observation at
  `main.tex:856`.
- **Lemma 1** (`lem_minor`): bordered `(N + 1) × (N + 1)` Hadamard submatrix determinant identity
  `|det(Ω'')| = 2^N |det(M*)|` (`PauliZCircuit.borderedHadamardSubmatrix_abs_det`), unconditional
  divisibility `V_U ∣ |det(Ω'')|` (`PauliZCircuit.exists_bordered_hadamard_minor_dvd`), exact
  equality when rows span `lat(W/2)`
  (`PauliZCircuit.latticeVolume_eq_bordered_hadamard_minor_of_span`), and **Formalization Note 3**
  (`lem_minor_nxn_false`) disproving the literal `N × N` minor claim at `n = 2, N = 3`.
- **Theorem 4** (`thm:maxminvol`): full chain `V_min ≤ 2^N ≤ V_U ≤ (N + 1)^{(N + 1)/2} ≤ V_max`
  (`PauliZCircuit.latticeVolume_bounds`), plus exact attainment characterizations for `V_max`
  (`PauliZCircuit.latticeVolume_eq_volMax_iff`) and `V_min`
  (`PauliZCircuit.latticeVolume_eq_volMin_iff`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix

/-! ### 1. Hadamard Bound for `±1` Matrices and Sublattice Index Identity -/

/-- Hadamard's determinant inequality for any `±1` integer matrix `M`:
`|det(M)|^2 ≤ |ι|^{|ι|}`, proved via `Matrix.PosSemidef.det_le_trace_div_card_pow`. -/
theorem pmOne_det_sq_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    ((M.det.natAbs : ℝ)) ^ 2 ≤ ((Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let MR : Matrix ι ι ℝ := M.map (Int.castRingHom ℝ)
  let G : Matrix ι ι ℝ := MR * MRᵀ
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.mul_apply,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [star_trivial]
      have hsq : dotProduct v (G.mulVec v) = ∑ j : ι, (MRᵀ.mulVec v j) ^ 2 := by
        dsimp only [G]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, sq]
      rw [hsq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdet_G : G.det = (M.det.natAbs : ℝ) ^ 2 := by
    have hMRdet : MR.det = (M.det : ℝ) := by
      simpa [MR] using ((Int.castRingHom ℝ).map_det M).symm
    rw [show G.det = MR.det * MRᵀ.det from Matrix.det_mul MR MRᵀ, Matrix.det_transpose, hMRdet,
      ← sq, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have htrace_G : G.trace = (Fintype.card ι : ℝ) ^ 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : ι, G i i = (Fintype.card ι : ℝ) := fun i ↦ by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, MR, Matrix.map_apply, eq_intCast]
      have hterm : ∀ j : ι, (M i j : ℝ) * (M i j : ℝ) = 1 := fun j ↦ by
        rcases hpm i j with h | h <;> simp [h]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  have hbound := Matrix.PosSemidef.det_le_trace_div_card_pow hG_psd
  rw [hdet_G, htrace_G] at hbound
  by_cases hcard : Fintype.card ι = 0
  · simpa only [hcard, Nat.cast_zero, pow_zero] using hbound
  · have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    have hdiv : (Fintype.card ι : ℝ) ^ 2 / (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) := by
      field_simp [hpos]
    rw [hdiv] at hbound
    exact hbound

/-- Real-power Hadamard bound: `|det(M)| ≤ |ι|^{|ι|/2}` for any `±1` integer matrix `M`. -/
theorem pmOne_abs_det_le_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (M.det.natAbs : ℝ) ≤ ((Fintype.card ι : ℝ)) ^ (((Fintype.card ι : ℝ)) / 2) := by
  have hsq := pmOne_det_sq_le_pow M hpm
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hsqrt
  simpa only [mul_one_div] using hsqrt

/-- The index of the `ℤ`-sublattice generated by the `N` rows of a nonsingular `N × N` integer
matrix `M` equals `|det(M)|`. -/
theorem rowClosure_index_eq_natAbs_det {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (hdet : M.det ≠ 0) :
    (AddSubgroup.closure (Set.range fun i : Fin N ↦ M i)).index = M.det.natAbs := by
  let G : AddSubgroup (Fin N → ℤ) := AddSubgroup.closure (Set.range fun i : Fin N ↦ M i)
  let v : Fin N → G := fun i ↦ ⟨M i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ i : Fin N, c i • M i = 0 := by
      have hm := congr_arg (AddSubgroup.subtype G) hc
      simpa only [map_sum, map_zsmul, map_zero, AddSubgroup.coe_subtype] using hm
    have hvec : Matrix.vecMul c M = 0 := by
      ext j
      have hj := congr_fun hsum j
      simpa only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] using hj
    have hadj : Matrix.vecMul c (M * M.adjugate) = 0 := by
      rw [← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]
    rw [Matrix.mul_adjugate] at hadj
    intro i
    have hi := congr_fun hadj i
    simp only [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro g _
    have hg : (g : Fin N → ℤ) ∈ AddSubgroup.closure (Set.range fun i : Fin N ↦ M i) := g.2
    have hind : ∀ x ∈ AddSubgroup.closure (Set.range fun i : Fin N ↦ M i),
        ∀ hx : x ∈ G, (⟨x, hx⟩ : G) ∈ Submodule.span ℤ (Set.range v) := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        intro hyG
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero =>
        intro _
        exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro habG
        exact Submodule.add_mem _ (iha ha) (ihb hb)
      | neg a ha iha =>
        intro hnaG
        exact Submodule.neg_mem _ (iha ha)
    exact hind g.1 hg g.2
  let bG : Module.Basis (Fin N) ℤ G := Module.Basis.mk hli hsp
  have hindex := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin N)) G bG
  have hdet_eq : (Pi.basisFun ℤ (Fin N)).det (fun i : Fin N ↦ (bG i : Fin N → ℤ)) = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [bG, v, Module.Basis.toMatrix_apply]
  rw [hdet_eq] at hindex
  exact hindex

/-! ### 2. Half-Lattice `lat(W/2)` and Proof That `v_U` Is Always a Power of Two -/

namespace PauliZCircuit

variable {n N : ℕ}

/-- The half-lattice `lat(W/2) = span_ℤ(row_{ℤ₂}(A)) ⊆ ℤ^N` for a Pauli-`Z` circuit
(Equation `def_vU` of `arXiv:2404.19727`). -/
def halfLattice (P : PauliZCircuit n N) : AddSubgroup (Fin N → ℤ) :=
  AddSubgroup.closure (zmod2Lift '' (P.rowSpace : Set (Fin N → ZMod 2)))

/-- Generator characterization of `P.halfLattice`. -/
theorem halfLattice_eq_closure (P : PauliZCircuit n N) :
    P.halfLattice = AddSubgroup.closure (zmod2Lift '' (P.rowSpace : Set (Fin N → ZMod 2))) := by rfl

/-- Half-lattice volume `v_U = [ℤ^N : lat(W/2)]` (Equation `def_vU` of `arXiv:2404.19727`). -/
noncomputable def halfLatticeVolume (P : PauliZCircuit n N) : ℕ :=
  P.halfLattice.index

/-- Index characterization of `P.halfLatticeVolume`. -/
theorem halfLatticeVolume_eq_index (P : PauliZCircuit n N) :
    P.halfLatticeVolume = P.halfLattice.index := by rfl

/-- Scaling map `v ↦ 2 • v` as an additive group homomorphism on `ℤ^N`. -/
private def twoSmulHom (N : ℕ) : (Fin N → ℤ) →+ (Fin N → ℤ) where
  toFun := fun v ↦ (2 : ℤ) • v
  map_zero' := smul_zero _
  map_add' := fun a b ↦ smul_add _ a b

private lemma twoSmulHom_injective (N : ℕ) : Function.Injective (twoSmulHom N) := by
  intro a b hab
  funext j
  have hj := congr_fun hab j
  simp only [twoSmulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul] at hj
  omega

/-- Exact scaling relation `lat(W) = 2 • lat(W/2)`. -/
private lemma walkLattice_eq_map_twoSmul_halfLattice (P : PauliZCircuit n N) :
    P.toCommCircuit.walkLattice = P.halfLattice.map (twoSmulHom N) := by
  rw [P.walkLattice_eq_two_smul_rowSpace, halfLattice, AddMonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨zmod2Lift v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- Every Pauli-`Z` circuit admits a `ℤ`-basis of `halfLattice`, and satisfies
`V_U = 2^N * v_U`, `0 < v_U`, and `v_U = |det(B_H)|` for any `ℤ`-basis `B_H` of `halfLattice`. -/
theorem exists_halfLattice_basis (P : PauliZCircuit n N) :
    ∃ bH : Module.Basis (Fin N) ℤ P.halfLattice,
      0 < P.halfLatticeVolume ∧
      P.halfLatticeVolume = (Matrix.of fun i j : Fin N ↦ (bH i : Fin N → ℤ) j).det.natAbs ∧
      P.toCommCircuit.latticeVolume = 2 ^ N * P.halfLatticeVolume := by
  obtain ⟨bL, hvol_pos, hvol_det⟩ := P.toCommCircuit.exists_walkLattice_basis P.covMatrixK_posDef
  -- Pull back the `ℤ`-basis `bL` of `walkLattice = 2 • halfLattice` to `halfLattice`.
  have hmem_map : ∀ i : Fin N, ∃ y ∈ P.halfLattice, twoSmulHom N y = (bL i : Fin N → ℤ) := by
    intro i
    have hi : (bL i : Fin N → ℤ) ∈ P.halfLattice.map (twoSmulHom N) := by
      rw [← P.walkLattice_eq_map_twoSmul_halfLattice]
      exact (bL i).2
    exact AddSubgroup.mem_map.mp hi
  choose y hy_mem hy_eq using hmem_map
  let v : Fin N → P.halfLattice := fun i ↦ ⟨y i, hy_mem i⟩
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ i : Fin N, c i • y i = 0 := by
      have hm := congr_arg (AddSubgroup.subtype P.halfLattice) hc
      simpa only [map_sum, map_zsmul, map_zero, AddSubgroup.coe_subtype] using hm
    have h2 : ∑ i : Fin N, c i • (bL i : Fin N → ℤ) = 0 := by
      have hmap := congr_arg (twoSmulHom N) hsum
      simp only [map_sum, map_zsmul, map_zero, hy_eq] at hmap
      exact hmap
    have hbL0 : ∑ i : Fin N, c i • bL i = 0 := by
      apply Subtype.ext
      change AddSubgroup.subtype P.toCommCircuit.walkLattice (∑ i : Fin N, c i • bL i) = 0
      rw [map_sum]
      simpa only [map_zsmul, AddSubgroup.coe_subtype] using h2
    exact Fintype.linearIndependent_iff.mp bL.linearIndependent c hbL0
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro g _
    have hg2 : twoSmulHom N g.1 ∈ P.toCommCircuit.walkLattice := by
      rw [P.walkLattice_eq_map_twoSmul_halfLattice]
      exact AddSubgroup.mem_map_of_mem _ g.2
    let w : P.toCommCircuit.walkLattice := ⟨twoSmulHom N g.1, hg2⟩
    have hw := (bL.sum_repr w).symm
    have hw_val : twoSmulHom N g.1 = ∑ i : Fin N, bL.repr w i • (bL i : Fin N → ℤ) := by
      have hm := congr_arg (AddSubgroup.subtype P.toCommCircuit.walkLattice) hw
      simpa only [map_sum, map_zsmul, AddSubgroup.coe_subtype] using hm
    have hg_eq : g = ∑ i : Fin N, bL.repr w i • v i := by
      apply Subtype.ext
      apply twoSmulHom_injective N
      rw [hw_val]
      change ∑ i : Fin N, bL.repr w i • (bL i : Fin N → ℤ) =
        twoSmulHom N (AddSubgroup.subtype P.halfLattice (∑ i : Fin N, bL.repr w i • v i))
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, map_zsmul, AddSubgroup.coe_subtype]
      exact congr_arg ((bL.repr w) i • ·) (hy_eq i).symm
    rw [hg_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bH : Module.Basis (Fin N) ℤ P.halfLattice := Module.Basis.mk hli hsp
  have hindexH := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin N)) P.halfLattice bH
  have hdetH : (Pi.basisFun ℤ (Fin N)).det (fun i : Fin N ↦ (bH i : Fin N → ℤ)) =
      (Matrix.of fun i j : Fin N ↦ (bH i : Fin N → ℤ) j).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  rw [hdetH] at hindexH
  have hmat_eq : (Matrix.of fun i j : Fin N ↦ (bL i : Fin N → ℤ) j) =
      (2 : ℤ) • (Matrix.of fun i j : Fin N ↦ (bH i : Fin N → ℤ) j) := by
    ext i j
    have hbHi : (bH i : Fin N → ℤ) = y i := by simp [bH, v]
    have h2y := congr_fun (hy_eq i) j
    simpa [hbHi, twoSmulHom, smul_eq_mul] using h2y.symm
  have hdet_rel : (Matrix.of fun i j : Fin N ↦ (bL i : Fin N → ℤ) j).det.natAbs =
      2 ^ N * (Matrix.of fun i j : Fin N ↦ (bH i : Fin N → ℤ) j).det.natAbs := by
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  have hvol_rel : P.toCommCircuit.latticeVolume = 2 ^ N * P.halfLatticeVolume := by
    rw [hvol_det, hdet_rel, halfLatticeVolume, hindexH]
  have hv_pos : 0 < P.halfLatticeVolume := by
    by_contra h0
    have hz : P.halfLatticeVolume = 0 := by omega
    rw [hz, mul_zero] at hvol_rel
    omega
  exact ⟨bH, hv_pos, by rw [halfLatticeVolume, hindexH], hvol_rel⟩

/-- Equation `def_vU` (`eq_vol2NUA`): `V_U = 2^N * v_U`. -/
theorem latticeVolume_eq_two_pow_mul_halfLatticeVolume (P : PauliZCircuit n N) :
    P.toCommCircuit.latticeVolume = 2 ^ N * P.halfLatticeVolume :=
  (P.exists_halfLattice_basis).choose_spec.2.2

/-- Strict positivity `0 < v_U` of the half-lattice volume. -/
theorem halfLatticeVolume_pos (P : PauliZCircuit n N) : 0 < P.halfLatticeVolume :=
  (P.exists_halfLattice_basis).choose_spec.1

/-- Möbius/Fourier identity on `{0, 1}^s`: for any nonempty finite set `s` and `f : ι → ZMod 2`,
`2^(|s| - 1) * ∏_{i ∈ s} (f i).val = ∑_{t ⊆ s} (-1)^(|t| + 1) * (∑_{i ∈ t} f i).val`. -/
private lemma two_pow_mul_prod_zmod2Lift {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ZMod 2) :
    (2 : ℤ) ^ (s.card - 1) * (∏ i ∈ s, ((f i).val : ℤ)) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ (t.card + 1) * (((∑ i ∈ t, f i).val : ℕ) : ℤ) := by
  classical
  -- Expand `∏_{i ∈ s} (1 - (-1)^{f i})` via `Finset.prod_sub` / `Finset.prod_add`!
  have hterm : ∀ i : ι, (2 : ℤ) * ((f i).val : ℤ) = 1 - (if f i = 1 then (-1 : ℤ) else 1) := by
    intro i
    generalize f i = z
    fin_cases z <;> decide
  have hprod_lhs : (2 : ℤ) ^ s.card * (∏ i ∈ s, ((f i).val : ℤ)) =
      ∏ i ∈ s, (1 + (-(if f i = 1 then (-1 : ℤ) else 1))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hterm i]
    ring
  have hexpand : ∏ i ∈ s, (1 + (-(if f i = 1 then (-1 : ℤ) else 1))) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (∏ i ∈ t, if f i = 1 then (-1 : ℤ) else 1) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.prod_neg]
  have hsum_alt : ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = 0 := by
    have h0 : ∏ _i ∈ s, ((1 : ℤ) + (-1 : ℤ)) = 0 := by
      obtain ⟨a, ha⟩ := hs
      exact Finset.prod_eq_zero ha (by norm_num)
    rw [Finset.prod_one_add] at h0
    simpa only [Finset.prod_const] using h0
  have hprod_sign : ∀ t : Finset ι,
      (∏ i ∈ t, if f i = 1 then (-1 : ℤ) else 1) =
        1 - 2 * (((∑ i ∈ t, f i).val : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      generalize f a = fa
      generalize ∑ i ∈ t, f i = ft
      fin_cases fa <;> fin_cases ft <;> decide
  have h2eq : (2 : ℤ) * ((2 : ℤ) ^ (s.card - 1) * (∏ i ∈ s, ((f i).val : ℤ))) =
      (2 : ℤ) * (∑ t ∈ s.powerset, (-1 : ℤ) ^ (t.card + 1) * (((∑ i ∈ t, f i).val : ℕ) : ℤ)) := by
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (s.card - 1) = (2 : ℤ) ^ s.card := by
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    calc
      (2 : ℤ) * ((2 : ℤ) ^ (s.card - 1) * (∏ i ∈ s, ((f i).val : ℤ)))
        = (2 : ℤ) ^ s.card * (∏ i ∈ s, ((f i).val : ℤ)) := by rw [← mul_assoc, hpow]
      _ = ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (1 - 2 * (((∑ i ∈ t, f i).val : ℕ) : ℤ)) := by
          rw [hprod_lhs, hexpand]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [hprod_sign t]
      _ = (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card) -
            (2 : ℤ) * ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (((∑ i ∈ t, f i).val : ℕ) : ℤ) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (2 : ℤ) * ∑ t ∈ s.powerset, (-1 : ℤ) ^ (t.card + 1) * (((∑ i ∈ t, f i).val : ℕ) : ℤ) := by
          rw [hsum_alt, zero_sub, ← mul_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [pow_succ]
          ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2eq

/-- **Power-of-two theorem for `v_U`** (resolving the authors' Section 5 conjecture at
`main.tex:856`): for every Pauli-`Z` commutative quantum circuit, the half-lattice volume `v_U` is
a power of `2` (and hence `V_U = 2^N v_U` is also a power of `2`). -/
theorem halfLatticeVolume_is_pow_two (P : PauliZCircuit n N) :
    ∃ k : ℕ, P.halfLatticeVolume = 2 ^ k := by
  -- Show every scaled basis vector `2^(N - 1) • e_{j₀}` lies in `P.halfLattice`.
  have hsingle_mem : ∀ j₀ : Fin N, ((2 : ℤ) ^ (N - 1)) • Pi.single j₀ (1 : ℤ) ∈ P.halfLattice := by
    intro j₀
    -- For each `j ≠ j₀`, pick `w j ∈ P.rowSpace` with `w j j₀ = 1` and `w j j = 0`;
    -- for `j = j₀`, pick `w j₀ ∈ P.rowSpace` with `w j₀ j₀ = 1`.
    have hex_w : ∀ j : Fin N, ∃ w ∈ P.rowSpace, w j₀ = 1 ∧ (j ≠ j₀ → w j = 0) := by
      intro j
      obtain ⟨m₀, hm₀⟩ := P.nonempty j₀
      have hrow_mem : ∀ m : Fin n, P.archMatrix.row m ∈ P.rowSpace := fun m ↦ by
        rw [P.rowSpace_eq_span_rows]
        exact Submodule.subset_span ⟨m, rfl⟩
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        refine ⟨P.archMatrix.row m₀, hrow_mem m₀, ?_, fun h ↦ absurd rfl h⟩
        simp [Matrix.row_apply, P.archMatrix_apply, hm₀]
      · have hne_Q : P.qubits j₀ ≠ P.qubits j := fun h ↦ hjj₀ (P.injective h).symm
        have hex_diff : ∃ m : Fin n, (m ∈ P.qubits j₀) ≠ (m ∈ P.qubits j) := by
          by_contra hall
          push Not at hall
          apply hne_Q
          ext m
          exact eq_iff_iff.mp (hall m)
        obtain ⟨m₁, hm₁⟩ := hex_diff
        by_cases h1 : m₁ ∈ P.qubits j₀
        · have h2 : m₁ ∉ P.qubits j := fun hm ↦ hm₁ (by simp [h1, hm])
          refine ⟨P.archMatrix.row m₁, hrow_mem m₁, ?_, fun _ ↦ ?_⟩
          · simp [Matrix.row_apply, P.archMatrix_apply, h1]
          · simp [Matrix.row_apply, P.archMatrix_apply, h2]
        · have h2 : m₁ ∈ P.qubits j := by
            by_contra hn
            exact hm₁ (by simp [h1, hn])
          by_cases h3 : m₀ ∈ P.qubits j
          · refine ⟨P.archMatrix.row m₀ + P.archMatrix.row m₁,
              Submodule.add_mem _ (hrow_mem m₀) (hrow_mem m₁), ?_, fun _ ↦ ?_⟩
            · simp [Matrix.row_apply, P.archMatrix_apply, hm₀, h1]
            · simp only [Pi.add_apply, Matrix.row_apply, P.archMatrix_apply, h3, h2, ↓reduceIte]
              decide
          · refine ⟨P.archMatrix.row m₀, hrow_mem m₀, ?_, fun _ ↦ ?_⟩
            · simp [Matrix.row_apply, P.archMatrix_apply, hm₀]
            · simp [Matrix.row_apply, P.archMatrix_apply, h3]
    choose w hw_mem hw_j0 hw_off using hex_w
    have hprod_eq : ((2 : ℤ) ^ (N - 1)) • Pi.single j₀ (1 : ℤ) =
        ∑ t ∈ (Finset.univ : Finset (Fin N)).powerset,
          ((-1 : ℤ) ^ (t.card + 1)) • zmod2Lift (∑ i ∈ t, w i) := by
      funext j
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      have hmob := two_pow_mul_prod_zmod2Lift (Finset.univ : Finset (Fin N)) hne (fun i ↦ w i j)
      simp only [Finset.card_univ, Fintype.card_fin] at hmob
      have hcoord : (∏ i : Fin N, ((w i j).val : ℤ)) = if j = j₀ then 1 else 0 := by
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceIte]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [hw_j0 i]; rfl
        · simp only [hj, ↓reduceIte]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [hw_off j hj]; rfl
      rw [hcoord] at hmob
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_apply, zmod2Lift_apply]
      rw [← hmob]
    rw [hprod_eq]
    refine AddSubgroup.sum_mem _ fun t _ ↦ ?_
    refine AddSubgroup.zsmul_mem _ ?_ _
    refine AddSubgroup.subset_closure ⟨∑ i ∈ t, w i, ?_, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ hw_mem i
  -- The diagonal sublattice generated by `2^(N-1) • e_j` sits inside `P.halfLattice` and has
  -- index `2^(N * (N - 1))`.
  let Dmat : Matrix (Fin N) (Fin N) ℤ := Matrix.diagonal fun _ : Fin N ↦ (2 : ℤ) ^ (N - 1)
  have hDdet : Dmat.det = ((2 : ℤ) ^ (N - 1)) ^ N := by
    simp [Dmat, Matrix.det_diagonal]
  have hDdet_ne : Dmat.det ≠ 0 := by
    rw [hDdet]; positivity
  let G : AddSubgroup (Fin N → ℤ) := AddSubgroup.closure (Set.range fun i : Fin N ↦ Dmat i)
  have hG_le : G ≤ P.halfLattice := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j₀, rfl⟩
    have hrow : Dmat j₀ = ((2 : ℤ) ^ (N - 1)) • Pi.single j₀ (1 : ℤ) := by
      funext j
      simp [Dmat, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
    dsimp only
    rw [hrow]
    exact hsingle_mem j₀
  have hdvd : P.halfLatticeVolume ∣ G.index := by
    rw [halfLatticeVolume]
    exact AddSubgroup.index_dvd_of_le hG_le
  have hG_idx : G.index = 2 ^ ((N - 1) * N) := by
    rw [rowClosure_index_eq_natAbs_det Dmat hDdet_ne, hDdet, ← pow_mul, Int.natAbs_pow]
    rfl
  rw [hG_idx] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

/-! ### 3. Lemma 1 (`lem_minor`): Bordered Hadamard Minors and Formalization Note 3 -/

/-- The `N × N` binary submatrix `(U A)_{mod 2}^*` obtained by selecting `N` rows `rows` of
`(U A)_{mod 2}` and lifting entries to `{0, 1} ⊆ ℤ` (Lemma 1, `eq_vol2NUA` of
`arXiv:2404.19727`). -/
def subBinary (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ ((((binaryTupleMatrix n * P.archMatrix) (rows i) j).val : ℕ) : ℤ)

/-- Entrywise evaluation of `P.subBinary rows`. -/
theorem subBinary_apply (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n) (i j : Fin N) :
    P.subBinary rows i j =
      ((((binaryTupleMatrix n * P.archMatrix) (rows i) j).val : ℕ) : ℤ) := by rfl

/-- The `(N + 1) × (N + 1)` bordered submatrix `Ω''` of the Sylvester Hadamard matrix `H_{2^n}`
constructed in the proof of Lemma 1 (`main.tex:626-630`), with top-left entry `(false, false)`
and body rows `rows`, columns `P.colIndex`. -/
def borderedHadamardSubmatrix (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n) :
    Matrix (Option (Fin N)) (Option (Fin N)) ℤ :=
  (sylvesterHadamard n).submatrix
    (Option.elim' (fun _ ↦ false) rows) (Option.elim' (fun _ ↦ false) P.colIndex)

/-- Submatrix characterization of `P.borderedHadamardSubmatrix rows` in `sylvesterHadamard n`. -/
theorem borderedHadamardSubmatrix_eq_submatrix (P : PauliZCircuit n N)
    (rows : Fin N → QubitBasis n) :
    P.borderedHadamardSubmatrix rows =
      (sylvesterHadamard n).submatrix
        (Option.elim' (fun _ ↦ false) rows)
        (Option.elim' (fun _ ↦ false) P.colIndex) := by rfl

/-- Entrywise evaluation of `P.borderedHadamardSubmatrix rows`. -/
theorem borderedHadamardSubmatrix_apply (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n)
    (a b : Option (Fin N)) :
    P.borderedHadamardSubmatrix rows a b =
      sylvesterHadamard n (Option.elim' (fun _ ↦ false) rows a)
        (Option.elim' (fun _ ↦ false) P.colIndex b) := by rfl

/-- **Lemma 1 (`lem_minor`, bordered determinant identity)**:
`det(Ω'') = (-2)^N * det((U A)_{mod 2}^*)` for any choice of `N` rows. -/
theorem borderedHadamardSubmatrix_det (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n) :
    (P.borderedHadamardSubmatrix rows).det = (-2 : ℤ) ^ N * (P.subBinary rows).det := by
  let e : Option (Fin N) ≃ Unit ⊕ Fin N :=
    { toFun := fun o ↦ match o with | none => Sum.inl () | some i => Sum.inr i
      invFun := fun s ↦ match s with | Sum.inl () => none | Sum.inr i => some i
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨⟩ | i <;> rfl }
  have hre : Matrix.reindex e e (P.borderedHadamardSubmatrix rows) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℤ)
        (Matrix.of fun _ _ ↦ (1 : ℤ))
        (Matrix.of fun _ _ ↦ (1 : ℤ))
        (Matrix.of fun i j ↦ 1 - 2 * P.subBinary rows i j) := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp [e, borderedHadamardSubmatrix, sylvesterHadamard_first_row]
    · simp [e, borderedHadamardSubmatrix, sylvesterHadamard_first_row]
    · simp [e, borderedHadamardSubmatrix, sylvesterHadamard_first_col]
    · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
        borderedHadamardSubmatrix, Option.elim'_some, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        subBinary]
      rw [← P.eigvalMatrix_col_eq_sylvesterHadamard, P.eigvalMatrix_eq_one_sub_two_mul_arch]
  have hdet_eq : (P.borderedHadamardSubmatrix rows).det =
      (Matrix.reindex e e (P.borderedHadamardSubmatrix rows)).det :=
    (Matrix.det_reindex_self e _).symm
  rw [hdet_eq, hre, Matrix.det_fromBlocks_one₁₁]
  have hdiff : (Matrix.of fun i j : Fin N ↦ 1 - 2 * P.subBinary rows i j) -
      (Matrix.of fun (_ : Fin N) (_ : Unit) ↦ (1 : ℤ)) *
        (Matrix.of fun (_ : Unit) (_ : Fin N) ↦ (1 : ℤ)) =
      (-2 : ℤ) • P.subBinary rows := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.univ_punit,
      Finset.sum_singleton, mul_one, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, Matrix.det_smul, Fintype.card_fin]

/-- Magnitude version of the bordered Hadamard minor identity:
`|det(Ω'')| = 2^N * |det((U A)_{mod 2}^*)|`. -/
theorem borderedHadamardSubmatrix_abs_det (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n) :
    (P.borderedHadamardSubmatrix rows).det.natAbs = 2 ^ N * (P.subBinary rows).det.natAbs := by
  rw [P.borderedHadamardSubmatrix_det, Int.natAbs_mul, Int.natAbs_pow]
  rfl

/-- Every row of `P.subBinary rows` belongs to `P.halfLattice`. -/
theorem subBinary_row_mem_halfLattice (P : PauliZCircuit n N) (rows : Fin N → QubitBasis n)
    (i : Fin N) : P.subBinary rows i ∈ P.halfLattice := by
  refine AddSubgroup.subset_closure ?_
  let u : Fin n → ZMod 2 := fun m ↦ if rows i m then 1 else 0
  refine ⟨Matrix.vecMul u P.archMatrix, (P.mem_rowSpace_iff _).mpr ⟨u, rfl⟩, ?_⟩
  funext j
  simp only [zmod2Lift_apply, subBinary, Matrix.of_apply, Matrix.vecMul,
    dotProduct, Matrix.mul_apply, binaryTupleMatrix_apply, u]

/-- **Lemma 1 (`lem_minor`, unconditional existence of a nonzero `(N + 1) × (N + 1)` bordered
Hadamard minor divisible by `V_U`)**: there always exist `N` rows `rows : Fin N → QubitBasis n`
such that the `(N + 1) × (N + 1)` bordered submatrix `Ω''` of `H_{2^n}` is nonsingular and
`V_U ∣ |det(Ω'')|` (hence `V_U ≤ |det(Ω'')|`). -/
theorem exists_bordered_hadamard_minor_dvd (P : PauliZCircuit n N) :
    ∃ rows : Fin N → QubitBasis n,
      (P.borderedHadamardSubmatrix rows).det ≠ 0 ∧
      P.toCommCircuit.latticeVolume ∣ (P.borderedHadamardSubmatrix rows).det.natAbs ∧
      P.toCommCircuit.latticeVolume ≤ (P.borderedHadamardSubmatrix rows).det.natAbs := by
  -- Extract `N` `ℝ`-linearly independent rows of `(U A)_{mod 2}`.
  let f : QubitBasis n → (Fin N → ℝ) := fun x j ↦
    ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℝ)
  have hspan_top : Submodule.span ℝ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨bH, _, hdetH, _⟩ := P.exists_halfLattice_basis
    let B : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦ (bH i : Fin N → ℤ) j
    let BR : Matrix (Fin N) (Fin N) ℝ := B.map (Int.castRingHom ℝ)
    have hBdet_ne : B.det ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero] at hdetH
      have := P.halfLatticeVolume_pos
      omega
    have hBR_unit : IsUnit BR.det := by
      rw [isUnit_iff_ne_zero]
      have hm : BR.det = (B.det : ℝ) := by
        simpa [BR] using ((Int.castRingHom ℝ).map_det B).symm
      rw [hm]
      exact_mod_cast hBdet_ne
    -- Every `bH i` lies in `P.halfLattice`, so its real cast lies in `span ℝ (range f)`.
    have hcast_mem : ∀ z ∈ P.halfLattice,
        (fun j : Fin N ↦ (z j : ℝ)) ∈ Submodule.span ℝ (Set.range f) := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        obtain ⟨u, rfl⟩ := (P.mem_rowSpace_iff w).mp hw
        let x : QubitBasis n := fun m ↦ decide (u m = 1)
        have hfx : f x = fun j : Fin N ↦ (zmod2Lift (Matrix.vecMul u P.archMatrix) j : ℝ) := by
          funext j
          simp only [f, zmod2Lift_apply, Int.cast_natCast]
          congr 2
          simp only [Matrix.mul_apply, binaryTupleMatrix_apply, Matrix.vecMul, dotProduct]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have h1 : (if x m = true then (1 : ZMod 2) else 0) = u m := by
            dsimp only [x]
            have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
              decide
            exact hdec (u m)
          rw [h1]
        rw [← hfx]
        exact Submodule.subset_span ⟨x, rfl⟩
      | zero =>
        have h0 : (fun j : Fin N ↦ ((0 : Fin N → ℤ) j : ℝ)) = 0 := by funext j; simp
        rw [h0]; exact Submodule.zero_mem _
      | add a b _ _ iha ihb =>
        have hadd : (fun j : Fin N ↦ ((a + b) j : ℝ)) =
            (fun j ↦ (a j : ℝ)) + (fun j ↦ (b j : ℝ)) := by funext j; simp
        rw [hadd]; exact Submodule.add_mem _ iha ihb
      | neg a _ iha =>
        have hneg : (fun j : Fin N ↦ ((-a) j : ℝ)) = -(fun j ↦ (a j : ℝ)) := by funext j; simp
        rw [hneg]; exact Submodule.neg_mem _ iha
    -- Write `v = c ᵥ* BR` using `c := v ᵥ* BR⁻¹`.
    let c : Fin N → ℝ := Matrix.vecMul v BR⁻¹
    have hv_eq : v = ∑ i : Fin N, c i • (fun j : Fin N ↦ ((bH i : Fin N → ℤ) j : ℝ)) := by
      have hvc : Matrix.vecMul c BR = v := by
        simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul BR hBR_unit, Matrix.vecMul_one]
      funext j
      have hj := congr_fun hvc j
      simpa only [Matrix.vecMul, dotProduct, BR, Matrix.map_apply, B, Matrix.of_apply, eq_intCast,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj.symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hcast_mem (bH i).1 (bH i).2)
  obtain ⟨κ, a, _, hsp_a, hli_a⟩ := exists_linearIndependent' (K := ℝ) f
  rw [hspan_top] at hsp_a
  let bR : Module.Basis κ ℝ (Fin N → ℝ) := Module.Basis.mk hli_a hsp_a.ge
  have : Finite κ := bR.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ (Fin N → ℝ))
  have : Fintype κ := Fintype.ofFinite κ
  have hcard_k : Fintype.card κ = N := by
    have h := Module.finrank_eq_card_basis bR
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  let eκ : Fin N ≃ κ := (Fintype.equivFinOfCardEq hcard_k).symm
  let rows : Fin N → QubitBasis n := fun i ↦ a (eκ i)
  have hdet_ne : (P.subBinary rows).det ≠ 0 := by
    intro h0
    let MR : Matrix (Fin N) (Fin N) ℝ := (P.subBinary rows).map (Int.castRingHom ℝ)
    have hMRdet : MR.det = 0 := by
      have hm := ((Int.castRingHom ℝ).map_det (P.subBinary rows)).symm
      simpa [MR, h0] using hm
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hMRdet
    apply hc_ne
    have hli_rows : LinearIndependent ℝ (f ∘ rows) := hli_a.comp eκ eκ.injective
    have hcomb : ∑ i : Fin N, c i • (f ∘ rows) i = 0 := by
      funext j
      have hj := congr_fun hc_mul j
      simpa only [Matrix.vecMul, dotProduct, MR, Matrix.map_apply, subBinary, Matrix.of_apply,
        eq_intCast, Int.cast_natCast, Function.comp_apply, f, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using hj
    exact funext (Fintype.linearIndependent_iff.mp hli_rows c hcomb)
  have hG_le :
      AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) ≤ P.halfLattice := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact P.subBinary_row_mem_halfLattice rows i
  have hv_dvd : P.halfLatticeVolume ∣ (P.subBinary rows).det.natAbs := by
    rw [halfLatticeVolume, ← rowClosure_index_eq_natAbs_det (P.subBinary rows) hdet_ne]
    exact AddSubgroup.index_dvd_of_le hG_le
  have hV_dvd : P.toCommCircuit.latticeVolume ∣ (P.borderedHadamardSubmatrix rows).det.natAbs := by
    rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, P.borderedHadamardSubmatrix_abs_det]
    exact mul_dvd_mul_left (2 ^ N) hv_dvd
  have hbord_ne : (P.borderedHadamardSubmatrix rows).det ≠ 0 := by
    rw [P.borderedHadamardSubmatrix_det]
    exact mul_ne_zero (pow_ne_zero N (by norm_num)) hdet_ne
  have hV_le : P.toCommCircuit.latticeVolume ≤ (P.borderedHadamardSubmatrix rows).det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hbord_ne) hV_dvd
  exact ⟨rows, hbord_ne, hV_dvd, hV_le⟩

/-- **Lemma 1 (`lem_minor`, exact equality when `N` rows generate `lat(W/2)`)**:
if the `N` rows `rows` of `(U A)_{mod 2}` generate `P.halfLattice`, then
`V_U = 2^N * |det((U A)_{mod 2}^*)| = |det(Ω'')|`. -/
theorem latticeVolume_eq_bordered_hadamard_minor_of_span (P : PauliZCircuit n N)
    (rows : Fin N → QubitBasis n)
    (hspan : AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i) = P.halfLattice) :
    P.toCommCircuit.latticeVolume = 2 ^ N * (P.subBinary rows).det.natAbs ∧
    P.toCommCircuit.latticeVolume = (P.borderedHadamardSubmatrix rows).det.natAbs := by
  have hdet_ne : (P.subBinary rows).det ≠ 0 := by
    intro h0
    -- If `det = 0`, the rows are linearly dependent over `ℝ`, contradicting `P.covMatrixK_posDef`.
    let MR : Matrix (Fin N) (Fin N) ℝ := (P.subBinary rows).map (Int.castRingHom ℝ)
    have hMRdet : MR.det = 0 := by
      have hm := ((Int.castRingHom ℝ).map_det (P.subBinary rows)).symm
      simpa [MR, h0] using hm
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMRdet
    apply hv_ne
    have hpos := P.covMatrixK_posDef
    rw [P.toCommCircuit.covMatrixK_posDef_iff_supportDiff_span] at hpos
    apply hpos
    intro d hd
    have hd_lat : d ∈ P.toCommCircuit.walkLattice :=
      P.toCommCircuit.mem_walkLattice_of_mem_supportDiff hd
    rw [P.walkLattice_eq_map_twoSmul_halfLattice, AddSubgroup.mem_map] at hd_lat
    obtain ⟨y, hy, rfl⟩ := hd_lat
    rw [← hspan] at hy
    have horth : ∀ z ∈ AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary rows i),
        ∑ j : Fin N, v j * (z j : ℝ) = 0 := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        have hi := congr_fun hv_mul i
        simp only [Matrix.mulVec, dotProduct, MR, Matrix.map_apply, eq_intCast,
          Pi.zero_apply] at hi
        simpa only [mul_comm] using hi
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, iha, ihb, add_zero]
      | neg a _ iha =>
        simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, iha, neg_zero]
    have hy0 := horth y hy
    simp only [twoSmulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_ofNat]
    calc
      ∑ j : Fin N, v j * (2 * (y j : ℝ)) = 2 * ∑ j : Fin N, v j * (y j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hy0, mul_zero]
  have hv_eq : P.halfLatticeVolume = (P.subBinary rows).det.natAbs := by
    rw [halfLatticeVolume, ← hspan, rowClosure_index_eq_natAbs_det (P.subBinary rows) hdet_ne]
  constructor
  · rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, hv_eq]
  · rw [P.borderedHadamardSubmatrix_abs_det, P.latticeVolume_eq_two_pow_mul_halfLatticeVolume,
      hv_eq]

/-! ### 4. Theorem 4 (`thm:maxminvol`): Extremal Lattice Volume Bounds and Attainment -/

/-- Minimum possible lattice volume `V_min = 2^n` for `n`-qubit Pauli-`Z` circuits with `N ≥ n`
(Theorem 4, `thm:maxminvol` of `arXiv:2404.19727`). -/
@[expose]
def volMin (n : ℕ) : ℕ := 2 ^ n

/-- Evaluates `volMin n = 2 ^ n`. -/
theorem volMin_eq (n : ℕ) : volMin n = 2 ^ n := by rfl

/-- Maximum possible lattice volume `V_max = (2^n)^(2^(n - 1)) = |det(H_{2^n})|`
(Theorem 4, `thm:maxminvol` of `arXiv:2404.19727`). -/
@[expose]
def volMax (n : ℕ) : ℕ := (2 ^ n) ^ (2 ^ (n - 1))

/-- Evaluates `volMax n = (2 ^ n) ^ (2 ^ (n - 1))`. -/
theorem volMax_eq (n : ℕ) : volMax n = (2 ^ n) ^ (2 ^ (n - 1)) := by rfl

private lemma rpow_half_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ ((a : ℝ) / 2) ≤ (b : ℝ) ^ ((b : ℝ) / 2) := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  calc
    (a : ℝ) ^ ((a : ℝ) / 2) ≤ (b : ℝ) ^ ((a : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) habR (by positivity)
    _ ≤ (b : ℝ) ^ ((b : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hbR (by linarith)

private lemma rpow_half_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (a : ℝ) ^ ((a : ℝ) / 2) < (b : ℝ) ^ ((b : ℝ) / 2) := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_le_of_lt ha hab)
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  calc
    (a : ℝ) ^ ((a : ℝ) / 2) ≤ (b : ℝ) ^ ((a : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) habR.le (by positivity)
    _ < (b : ℝ) ^ ((b : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hbR (by linarith)

private lemma two_pow_rpow_half_eq_volMax (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) ^ (((2 ^ n : ℕ) : ℝ) / 2) = (volMax n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp [volMax]
  · have h2 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => exact absurd rfl hn
      | succ m => simp [pow_succ, mul_comm]
    have hdiv : ((2 ^ n : ℕ) : ℝ) / 2 = ((2 ^ (n - 1) : ℕ) : ℝ) := by
      rw [h2]
      push_cast
      ring
    rw [hdiv, Real.rpow_natCast]
    simp [volMax]

private lemma latticeVolume_le_hadamard_rpow (P : PauliZCircuit n N) :
    (P.toCommCircuit.latticeVolume : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨rows, _, _, hle⟩ := P.exists_bordered_hadamard_minor_dvd
  have hpm : ∀ a b : Option (Fin N),
      P.borderedHadamardSubmatrix rows a b = 1 ∨ P.borderedHadamardSubmatrix rows a b = -1 :=
    fun a b ↦ sylvesterHadamard_entry_eq_one_or_neg_one n _ _
  have hhad := pmOne_abs_det_le_rpow (P.borderedHadamardSubmatrix rows) hpm
  simp only [Fintype.card_option, Fintype.card_fin] at hhad
  exact le_trans (by exact_mod_cast hle) hhad

/-- **Theorem 4 (`thm:maxminvol`, Equation `eqn_boundvU`)**:
for any `n`-qubit Pauli-`Z` circuit with `n ≤ N`,
`V_min ≤ 2^N ≤ V_U ≤ (N + 1)^{(N + 1)/2} ≤ V_max`. -/
theorem latticeVolume_bounds (P : PauliZCircuit n N) (hnN : n ≤ N) :
    (volMin n : ℝ) ≤ (2 ^ N : ℝ) ∧
    (2 ^ N : ℝ) ≤ (P.toCommCircuit.latticeVolume : ℝ) ∧
    (P.toCommCircuit.latticeVolume : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2) ∧
    ((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2) ≤ (volMax n : ℝ) := by
  refine ⟨?_, ?_, P.latticeVolume_le_hadamard_rpow, ?_⟩
  · rw [volMin]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hnN
  · rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume]
    have hv1 : 1 ≤ P.halfLatticeVolume := P.halfLatticeVolume_pos
    have hnat : 2 ^ N ≤ 2 ^ N * P.halfLatticeVolume := Nat.le_mul_of_pos_right _ hv1
    exact_mod_cast hnat
  · have hle : N + 1 ≤ 2 ^ n := by
      have hcard := P.card_le
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    rw [← two_pow_rpow_half_eq_volMax n]
    exact rpow_half_mono (by omega) hle

/-- Equation `def_vU` half-lattice volume bounds (`main.tex:810`):
`1 ≤ v_U ≤ 2^{-N} (N + 1)^{(N + 1)/2}`. -/
theorem halfLatticeVolume_bounds (P : PauliZCircuit n N) :
    (1 : ℝ) ≤ (P.halfLatticeVolume : ℝ) ∧
    (P.halfLatticeVolume : ℝ) ≤
      ((2 : ℝ) ^ N)⁻¹ * ((N + 1 : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2) := by
  constructor
  · exact_mod_cast P.halfLatticeVolume_pos
  · have hV := P.latticeVolume_le_hadamard_rpow
    rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hV
    rw [le_inv_mul_iff₀ (by positivity)]
    exact hV

/-- **Theorem 4 (`thm:maxminvol`, maximum volume attainment)**:
`V_U = V_max` if and only if the circuit contains all `N = 2^n - 1` possible Pauli-`Z` rotations. -/
theorem latticeVolume_eq_volMax_iff (P : PauliZCircuit n N) :
    P.toCommCircuit.latticeVolume = volMax n ↔ N = 2 ^ n - 1 := by
  constructor
  · intro hVmax
    have hcard := P.card_le
    by_contra hne
    have hlt : N + 1 < 2 ^ n := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hstrict := rpow_half_strictMono (by omega : 1 ≤ N + 1) hlt
    rw [two_pow_rpow_half_eq_volMax n] at hstrict
    have hV_lt : (P.toCommCircuit.latticeVolume : ℝ) < (volMax n : ℝ) :=
      lt_of_le_of_lt P.latticeVolume_le_hadamard_rpow hstrict
    rw [hVmax] at hV_lt
    exact lt_irrefl _ hV_lt
  · intro hN
    -- When `N = 2^n - 1`, `Option.elim' (fun _ ↦ false) P.colIndex` is a bijection
    -- `Option (Fin N) ≃ QubitBasis n`, so `P.borderedHadamardSubmatrix P.colIndex` is a
    -- permutation of `H_{2^n}` and `P.colIndex` generates all nonzero rows of `(U A)_{mod 2}`.
    let eCol : Option (Fin N) → QubitBasis n := Option.elim' (fun _ ↦ false) P.colIndex
    have heCol_inj : Function.Injective eCol := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact absurd hab.symm (P.colIndex_ne_false j)
      | some i =>
        cases b with
        | none => exact absurd hab (P.colIndex_ne_false i)
        | some j => exact congr_arg some (P.colIndex_injective hab)
    have hcard_eq : Fintype.card (Option (Fin N)) = Fintype.card (QubitBasis n) := by
      simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hN]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    let eqv : Option (Fin N) ≃ QubitBasis n := Equiv.ofBijective eCol
      ((Fintype.bijective_iff_injective_and_card eCol).mpr ⟨heCol_inj, hcard_eq⟩)
    -- Show every row of `(U A)_{mod 2}` is `0` (at `false`) or in `range (P.subBinary P.colIndex)`.
    have hspan : AddSubgroup.closure (Set.range fun i : Fin N ↦ P.subBinary P.colIndex i) =
        P.halfLattice := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact P.subBinary_row_mem_halfLattice P.colIndex i
      · rw [halfLattice, AddSubgroup.closure_le]
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨u, rfl⟩ := (P.mem_rowSpace_iff v).mp hv
        let x : QubitBasis n := fun m ↦ decide (u m = 1)
        have hx_lift : zmod2Lift (Matrix.vecMul u P.archMatrix) =
            fun j : Fin N ↦ ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ) := by
          funext j
          simp only [zmod2Lift_apply]
          congr 2
          simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply,
            binaryTupleMatrix_apply, x]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hdec : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
            decide
          rw [hdec (u m)]
        rw [hx_lift]
        rcases eqv.surjective x with ⟨a, ha⟩
        cases a with
        | none =>
          have hx0 : x = fun _ ↦ false := ha.symm
          have hzero : (fun j : Fin N ↦
              ((((binaryTupleMatrix n * P.archMatrix) x j).val : ℕ) : ℤ)) = 0 := by
            funext j
            rw [hx0]
            simp [Matrix.mul_apply, binaryTupleMatrix_apply]
          rw [hzero]
          exact AddSubgroup.zero_mem _
        | some i =>
          have hxi : x = P.colIndex i := ha.symm
          refine AddSubgroup.subset_closure ⟨i, ?_⟩
          funext j
          rw [hxi]
          rfl
    have hV_eq := (P.latticeVolume_eq_bordered_hadamard_minor_of_span P.colIndex hspan).2
    have hmat_re : P.borderedHadamardSubmatrix P.colIndex =
        Matrix.reindex eqv.symm eqv.symm (sylvesterHadamard n) := by
      ext a b
      simp [borderedHadamardSubmatrix, Matrix.reindex_apply, eqv, eCol]
    rw [hV_eq, hmat_re, Matrix.det_reindex_self, sylvesterHadamard_abs_det, volMax]

/-- **Theorem 4 (`thm:maxminvol`, minimum volume attainment)**:
for `n ≤ N`, `V_U = V_min` if and only if `N = n` and `A` has full rank `n` over `ℤ₂`. -/
theorem latticeVolume_eq_volMin_iff (P : PauliZCircuit n N) (hnN : n ≤ N) :
    P.toCommCircuit.latticeVolume = volMin n ↔ N = n ∧ P.rowSpaceRank = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hVmin
    rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, volMin] at hVmin
    have hv_pos : 1 ≤ P.halfLatticeVolume := P.halfLatticeVolume_pos
    have h2n_le : 2 ^ n ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hnN
    have h2N_le : 2 ^ N ≤ 2 ^ N * P.halfLatticeVolume := Nat.le_mul_of_pos_right _ hv_pos
    have h2N_eq : 2 ^ N = 2 ^ n := le_antisymm (hVmin ▸ h2N_le) h2n_le
    have hNn : N = n := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2N_eq
    have hv1 : P.halfLatticeVolume = 1 := by
      rw [h2N_eq] at hVmin
      have hpos2 : 0 < 2 ^ n := by positivity
      exact Nat.eq_of_mul_eq_mul_left hpos2 (by simpa using hVmin)
    have htop : P.halfLattice = ⊤ := AddSubgroup.index_eq_one.mp hv1
    -- Reduce `P.halfLattice = ⊤` modulo 2 to conclude `P.rowSpace = ⊤`.
    have hrow_top : P.rowSpace = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hmem : zmod2Lift v ∈ P.halfLattice := by rw [htop]; trivial
      have hmod : ∀ z ∈ P.halfLattice, (fun j : Fin N ↦ (z j : ZMod 2)) ∈ P.rowSpace := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem y hy =>
          obtain ⟨w, hw, rfl⟩ := hy
          have hw_eq : (fun j : Fin N ↦ (zmod2Lift w j : ZMod 2)) = w := by
            funext j
            simp [zmod2Lift_apply]
          rw [hw_eq]
          exact hw
        | zero =>
          have h0 : (fun j : Fin N ↦ ((0 : Fin N → ℤ) j : ZMod 2)) = 0 := by funext j; simp
          rw [h0]; exact Submodule.zero_mem _
        | add a b _ _ iha ihb =>
          have hadd : (fun j : Fin N ↦ ((a + b) j : ZMod 2)) =
              (fun j ↦ (a j : ZMod 2)) + (fun j ↦ (b j : ZMod 2)) := by funext j; simp
          rw [hadd]; exact Submodule.add_mem _ iha ihb
        | neg a _ iha =>
          have hneg : (fun j : Fin N ↦ ((-a) j : ZMod 2)) = -(fun j ↦ (a j : ZMod 2)) := by
            funext j; simp
          rw [hneg]; exact Submodule.neg_mem _ iha
      have hv_eq : (fun j : Fin N ↦ (zmod2Lift v j : ZMod 2)) = v := by
        funext j; simp [zmod2Lift_apply]
      rw [← hv_eq]
      exact hmod (zmod2Lift v) hmem
    have hrank : P.rowSpaceRank = n := by
      have hN := P.rowSpace_eq_top_iff.mp hrow_top
      omega
    exact ⟨hNn, hrank⟩
  · rintro ⟨hNn, hrank⟩
    have hrow_top : P.rowSpace = ⊤ :=
      P.rowSpace_eq_top_iff.mpr (by omega)
    have htop : P.halfLattice = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hdecomp : z = ∑ j : Fin N, z j • Pi.single j (1 : ℤ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      refine AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.zsmul_mem _ ?_ _
      have he_eq : Pi.single j (1 : ℤ) = zmod2Lift (Pi.single j (1 : ZMod 2)) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [zmod2Lift_apply]; rfl
        · simp [zmod2Lift_apply, Pi.single_eq_of_ne hij]
      rw [he_eq]
      exact AddSubgroup.subset_closure ⟨Pi.single j 1, by rw [hrow_top]; trivial, rfl⟩
    have hv1 : P.halfLatticeVolume = 1 := by
      rw [halfLatticeVolume, htop, AddSubgroup.index_top]
    rw [P.latticeVolume_eq_two_pow_mul_halfLatticeVolume, hv1, mul_one, hNn, volMin]

end PauliZCircuit

/-! ### 5. Formalization Note 3: Disproof of Literal `N × N` Minor Claim in Lemma 1 -/

/-- Counterexample witness for the literal `N × N` minor statement in Lemma 1 (`lem_minor`,
`main.tex:620-623`): for the complete `n = 2, N = 3` Pauli-`Z` circuit (`Q₀ = {0}`, `Q₁ = {1}`,
`Q₂ = {0, 1}`), the lattice volume is `V_U = 16`, whereas by Hadamard's inequality every
`3 × 3` submatrix of `H_4` satisfies `|det| ≤ √27 < 6`, so no `3 × 3` minor of `H_4` equals
`V_U = 16`. (The bordered `(N + 1) × (N + 1)` minor `Ω''` constructed in the paper's proof has
size `4 × 4` and achieves `|det(H_4)| = 16`.) -/
theorem lem_minor_nxn_false :
    ∃ P : PauliZCircuit 2 3,
      P.toCommCircuit.latticeVolume = 16 ∧
      ∀ r c : Fin 3 → QubitBasis 2,
        ((sylvesterHadamard 2).submatrix r c).det.natAbs ≠ P.toCommCircuit.latticeVolume := by
  let qubits : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {0, 1}]
  have hne : ∀ j : Fin 3, (qubits j).Nonempty := by
    intro j; fin_cases j <;> decide
  have hinj : Function.Injective qubits := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  let P : PauliZCircuit 2 3 := ⟨qubits, hne, hinj⟩
  have hV : P.toCommCircuit.latticeVolume = 16 := by
    have hmax := (P.latticeVolume_eq_volMax_iff).mpr (by decide : (3 : ℕ) = 2 ^ 2 - 1)
    simpa [PauliZCircuit.volMax] using hmax
  refine ⟨P, hV, fun r c hEq ↦ ?_⟩
  rw [hV] at hEq
  have hpm : ∀ i j : Fin 3,
      ((sylvesterHadamard 2).submatrix r c) i j = 1 ∨
      ((sylvesterHadamard 2).submatrix r c) i j = -1 :=
    fun i j ↦ sylvesterHadamard_entry_eq_one_or_neg_one 2 (r i) (c j)
  have hsq := pmOne_det_sq_le_pow ((sylvesterHadamard 2).submatrix r c) hpm
  simp only [Fintype.card_fin, hEq] at hsq
  norm_num at hsq

end Papers.arxiv_2404_19727
