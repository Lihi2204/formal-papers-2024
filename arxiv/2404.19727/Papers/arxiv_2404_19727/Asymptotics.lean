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

public import Papers.arxiv_2404_19727.LocalLimitTheorem

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Asymptotic Frame Potential and Expressiveness (Theorem 2 and Corollary 2)

Formalization of Section 2.3 (`sec:clt`) of *Expressiveness of Commutative Quantum Circuits:
A Probabilistic Approach* (`arXiv:2404.19727`):

- Lattice reduction and `ℤ`-basis construction for `C.walkLattice` under `C.covMatrixK.PosDef`
  (`CommCircuit.exists_walkLattice_basis`, `CommCircuit.latticeVolume_pos`).
- **Theorem 2** (`thm_CLTBound`, `CommCircuit.framePotential_approx_bound`):
  under `C.covMatrixK.PosDef`, `∃ c > 0, ∀ t ≥ 1, |ℱ_U(t) - ℱ̃_U(t)| < c t^{-(N/2 + 1)}`.
- **Corollary 2** (`cor_exp`, `CommCircuit.expressiveness_approx_bound`):
  under `C.covMatrixK.PosDef`, `∃ c > 0, ∀ t ≥ 1, |ℰ̃_U(t) - ℰ_U(t)| < c t^{N/2 - 2^n}`.
- **Formalization Note 2** (`thm_CLTBound_without_posDef_false`): concrete `n = 2, N = 2`
  counterexample with linearly independent Hamiltonians `H₁ = I₄`, `H₂ = Z ⊗ I₂` and full-support
  state `|+⟩^{⊗ 2}` showing that the non-degeneracy hypothesis `Var(K).PosDef` (equivalently
  `det(Var(K)) ≠ 0`) is necessary for Theorem 2.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix
open MeasureTheory

namespace CommCircuit

variable {n N : ℕ}

/-- Every step of the random walk `W_t` lies in `C.walkLattice`. -/
theorem walkPMF_support_subset_walkLattice (C : CommCircuit n N) (t : ℕ) :
    (C.walkPMF t).support ⊆ (C.walkLattice : Set (Fin N → ℤ)) := by
  induction t with
  | zero =>
    intro w hw
    rw [C.walkPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact AddSubgroup.zero_mem _
  | succ t ih =>
    intro w hw
    rw [C.walkPMF_succ, PMF.support_bind] at hw
    obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp hw
    rw [PMF.support_map] at hb
    obtain ⟨d, hd, rfl⟩ := hb
    rw [← C.supportDiff_eq] at hd
    exact AddSubgroup.add_mem _ (ih ha) (C.mem_walkLattice_of_mem_supportDiff hd)

/-- Under `C.covMatrixK.PosDef`, `C.walkLattice` has a `ℤ`-basis of cardinality `N`, and its
lattice volume `V_U = [ℤ^N : lat(W)]` is strictly positive and equals `|det(B)|`. -/
theorem exists_walkLattice_basis (C : CommCircuit n N) (hpos : C.covMatrixK.PosDef) :
    ∃ bL : Module.Basis (Fin N) ℤ C.walkLattice,
      0 < C.latticeVolume ∧
      C.latticeVolume = (Matrix.of fun i j : Fin N ↦ (bL i : Fin N → ℤ) j).det.natAbs := by
  let Lmod : Submodule ℤ (Fin N → ℤ) := C.walkLattice.toIntSubmodule
  obtain ⟨k, bk⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) Lmod
  have hk_eq : k = N := by
    have hk_le : k ≤ N := by
      have h1 : Module.finrank ℤ Lmod ≤ Module.finrank ℤ (Fin N → ℤ) :=
        Submodule.finrank_le Lmod
      simp only [Module.finrank_eq_card_basis bk, Module.finrank_pi, Fintype.card_fin] at h1
      exact h1
    by_contra hne
    have hk_lt : k < N := lt_of_le_of_ne hk_le hne
    let T : (Fin N → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      LinearMap.pi fun i : Fin k ↦
        { toFun := fun v ↦ ∑ j : Fin N, v j * (((bk i : Fin N → ℤ) j) : ℝ)
          map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
    have hker : 0 < Module.finrank ℝ (LinearMap.ker T) := by
      have hrt := LinearMap.finrank_range_add_finrank_ker T
      have hdom : Module.finrank ℝ (Fin N → ℝ) = N := by
        rw [Module.finrank_pi, Fintype.card_fin]
      have hrng : Module.finrank ℝ (LinearMap.range T) ≤ k := by
        have h := Submodule.finrank_le (LinearMap.range T)
        rw [Module.finrank_pi, Fintype.card_fin] at h
        exact h
      omega
    have : Nontrivial (LinearMap.ker T) := Module.nontrivial_of_finrank_pos hker
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker T)
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    apply hv0
    rw [C.covMatrixK_posDef_iff_supportDiff_span] at hpos
    apply hpos
    intro d hd
    have hd_mem : d ∈ Lmod := C.mem_walkLattice_of_mem_supportDiff hd
    have hrepr := (bk.sum_repr ⟨d, hd_mem⟩).symm
    have hd_eq : ∀ j : Fin N,
        d j = ∑ i : Fin k, bk.repr ⟨d, hd_mem⟩ i * (bk i : Fin N → ℤ) j := by
      intro j
      have h1 : d = ∑ i : Fin k, bk.repr ⟨d, hd_mem⟩ i • (bk i : Fin N → ℤ) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val hrepr
      have h2 := congr_fun h1 j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
    calc
      ∑ j : Fin N, v j * (d j : ℝ)
        = ∑ j : Fin N, v j *
            ∑ i : Fin k, (bk.repr ⟨d, hd_mem⟩ i : ℝ) * ((bk i : Fin N → ℤ) j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hd_eq j]
          push_cast
          rfl
      _ = ∑ j : Fin N, ∑ i : Fin k,
            v j * ((bk.repr ⟨d, hd_mem⟩ i : ℝ) * ((bk i : Fin N → ℤ) j : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin k, ∑ j : Fin N,
            v j * ((bk.repr ⟨d, hd_mem⟩ i : ℝ) * ((bk i : Fin N → ℤ) j : ℝ)) := Finset.sum_comm
      _ = ∑ i : Fin k, (bk.repr ⟨d, hd_mem⟩ i : ℝ) *
            ∑ j : Fin N, v j * ((bk i : Fin N → ℤ) j : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin k, (bk.repr ⟨d, hd_mem⟩ i : ℝ) * 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : T v i = 0 := congr_fun (LinearMap.mem_ker.mp hv_ker) i
          simpa [T] using congr_arg (fun z ↦ (bk.repr ⟨d, hd_mem⟩ i : ℝ) * z) hi
      _ = 0 := by simp
  rcases hk_eq with rfl
  let bL : Module.Basis (Fin k) ℤ C.walkLattice := bk
  have hindex := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin k)) C.walkLattice bL
  have hdet_eq : (Pi.basisFun ℤ (Fin k)).det (fun i : Fin k ↦ (bL i : Fin k → ℤ)) =
      (Matrix.of fun i j : Fin k ↦ (bL i : Fin k → ℤ) j).det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  rw [hdet_eq] at hindex
  have hdet_ne : (Matrix.of fun i j : Fin k ↦ (bL i : Fin k → ℤ) j).det ≠ 0 := by
    intro h0
    have hreal :
        ((Matrix.of fun i j : Fin k ↦ (bL i : Fin k → ℤ) j).map (Int.castRingHom ℝ)).det = 0 := by
      have hm := ((Int.castRingHom ℝ).map_det
        (Matrix.of fun i j : Fin k ↦ (bL i : Fin k → ℤ) j)).symm
      simpa [h0] using hm
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hreal
    apply hv_ne
    rw [C.covMatrixK_posDef_iff_supportDiff_span] at hpos
    apply hpos
    intro d hd
    have hd_mem : d ∈ C.walkLattice := C.mem_walkLattice_of_mem_supportDiff hd
    have hrepr := (bL.sum_repr ⟨d, hd_mem⟩).symm
    have hd_eq : ∀ j : Fin k,
        d j = ∑ i : Fin k, bL.repr ⟨d, hd_mem⟩ i * (bL i : Fin k → ℤ) j := by
      intro j
      have h1 : d = ∑ i : Fin k, bL.repr ⟨d, hd_mem⟩ i • (bL i : Fin k → ℤ) := by
        have hm := congr_arg (AddSubgroup.subtype C.walkLattice) hrepr
        simpa only [map_sum, map_zsmul, AddSubgroup.coe_subtype] using hm
      have h2 := congr_fun h1 j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
    calc
      ∑ j : Fin k, v j * (d j : ℝ)
        = ∑ j : Fin k, ∑ i : Fin k,
            v j * ((bL.repr ⟨d, hd_mem⟩ i : ℝ) * ((bL i : Fin k → ℤ) j : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hd_eq j, Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
      _ = ∑ i : Fin k, ∑ j : Fin k,
            v j * ((bL.repr ⟨d, hd_mem⟩ i : ℝ) * ((bL i : Fin k → ℤ) j : ℝ)) := Finset.sum_comm
      _ = ∑ i : Fin k, (bL.repr ⟨d, hd_mem⟩ i : ℝ) *
            ∑ j : Fin k, ((bL i : Fin k → ℤ) j : ℝ) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi := congr_fun hv_mul i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            eq_intCast, Pi.zero_apply] at hi
          rw [hi, mul_zero]
  refine ⟨bL, ?_, ?_⟩
  · rw [C.latticeVolume_eq_index, hindex]
    exact Int.natAbs_pos.mpr hdet_ne
  · rw [C.latticeVolume_eq_index, hindex]

/-- Lattice volume `V_U` is strictly positive whenever `Var(K)` is positive definite. -/
theorem latticeVolume_pos (C : CommCircuit n N) (hpos : C.covMatrixK.PosDef) :
    0 < C.latticeVolume :=
  (C.exists_walkLattice_basis hpos).choose_spec.1

/-- **Theorem 2** (`thm_CLTBound` of `arXiv:2404.19727`):
for any commutative quantum circuit `C` whose wave-vector covariance matrix `Var(K)` is positive
definite (equivalently `det(Var(K)) ≠ 0`), there exists `c > 0` such that
`|ℱ_U(t) - ℱ̃_U(t)| < c t^{-(N/2 + 1)}` for all `t ≥ 1`. -/
theorem framePotential_approx_bound (C : CommCircuit n N) (hpos : C.covMatrixK.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
      |framePotential C.unitary C.psi0 t - C.approxFramePotential t| <
        c * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
  classical
  obtain ⟨bL, hvol_pos, hvol_det⟩ := C.exists_walkLattice_basis hpos
  let B : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦ (bL i : Fin N → ℤ) j
  let BR : Matrix (Fin N) (Fin N) ℝ := B.map (Int.castRingHom ℝ)
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hvol_det
    omega
  have hBRdet : BR.det = (B.det : ℝ) := by
    simpa [BR] using ((Int.castRingHom ℝ).map_det B).symm
  have hBRdet_abs : |BR.det| = (C.latticeVolume : ℝ) := by
    rw [hBRdet, hvol_det, Nat.cast_natAbs, Int.cast_abs]
  let φ : (Fin N → ℤ) → (Fin N → ℤ) := fun d ↦
    if h : d ∈ C.walkLattice then fun i ↦ bL.repr ⟨d, h⟩ i else 0
  have hφ_add : ∀ a b, a ∈ C.walkLattice → b ∈ C.walkLattice → φ (a + b) = φ a + φ b := by
    intro a b ha hb
    have hab : a + b ∈ C.walkLattice := AddSubgroup.add_mem _ ha hb
    funext i
    simp only [φ, ha, hb, hab, ↓reduceDIte, Pi.add_apply]
    change bL.repr (⟨a, ha⟩ + ⟨b, hb⟩) i = bL.repr ⟨a, ha⟩ i + bL.repr ⟨b, hb⟩ i
    rw [map_add, Finsupp.add_apply]
  have hφ_zero : φ 0 = 0 := by
    funext i
    simp only [φ, AddSubgroup.zero_mem, ↓reduceDIte, Pi.zero_apply]
    change bL.repr 0 i = 0
    simp
  have hφ_eq_zero : ∀ d ∈ C.walkLattice, φ d = 0 → d = 0 := by
    intro d hd h0
    have hrepr : bL.repr ⟨d, hd⟩ = 0 := by
      ext i
      have hi := congr_fun h0 i
      simpa [φ, hd] using hi
    have hsub : (⟨d, hd⟩ : C.walkLattice) = 0 := bL.repr.injective (by simpa using hrepr)
    exact congr_arg Subtype.val hsub
  have hφ_reconstruct : ∀ d ∈ C.walkLattice, ∀ j : Fin N,
      d j = ∑ i : Fin N, φ d i * B i j := by
    intro d hd j
    have h1 : d = ∑ i : Fin N, bL.repr ⟨d, hd⟩ i • (bL i : Fin N → ℤ) := by
      have hm := congr_arg (AddSubgroup.subtype C.walkLattice) (bL.sum_repr ⟨d, hd⟩).symm
      simpa only [map_sum, map_zsmul, AddSubgroup.coe_subtype] using hm
    have h2 := congr_fun h1 j
    have hφd : ∀ i : Fin N, φ d i = bL.repr ⟨d, hd⟩ i := fun i ↦ by simp [φ, hd]
    simp_rw [hφd]
    simpa only [B, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
  let q : PMF (Fin N → ℤ) := C.diffPMF.map φ
  have hq_fin : q.support.Finite := by
    rw [PMF.support_map]
    exact C.diffPMF_support_finite.image φ
  have hq0_pos : 0 < (q 0).toReal := by
    have hge : C.diffPMF 0 ≤ q 0 := by
      rw [PMF.map_apply]
      calc
        C.diffPMF 0 = (if (0 : Fin N → ℤ) = φ 0 then C.diffPMF 0 else 0) := by
          simp [hφ_zero]
        _ ≤ ∑' d : Fin N → ℤ, (if (0 : Fin N → ℤ) = φ d then C.diffPMF d else 0) :=
          le_tsum (f := fun d : Fin N → ℤ ↦ if (0 : Fin N → ℤ) = φ d then C.diffPMF d else 0) 0
        _ = _ := by
          refine tsum_congr fun d ↦ ?_
          split_ifs <;> rfl
    exact lt_of_lt_of_le C.diffPMF_zero_pos (ENNReal.toReal_mono (q.apply_ne_top 0) hge)
  have hq_gen : AddSubgroup.closure q.support = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let d : Fin N → ℤ := (∑ i : Fin N, z i • bL i : C.walkLattice)
    have hd_mem : d ∈ C.walkLattice := (∑ i : Fin N, z i • bL i).2
    have hφd : φ d = z := by
      funext i
      simp only [φ, hd_mem, ↓reduceDIte]
      change bL.repr (∑ k : Fin N, z k • bL k) i = z i
      simp [map_sum, Finsupp.single_apply]
    have hcl : ∀ g ∈ AddSubgroup.closure C.supportDiff, φ g ∈ AddSubgroup.closure q.support := by
      intro g hg
      induction hg using AddSubgroup.closure_induction with
      | mem x hx =>
        refine AddSubgroup.subset_closure ?_
        rw [PMF.support_map]
        rw [C.supportDiff_eq] at hx
        exact ⟨x, hx, rfl⟩
      | zero =>
        rw [hφ_zero]
        exact AddSubgroup.zero_mem _
      | add a b ha hb iha ihb =>
        rw [← C.walkLattice_eq_closure] at ha hb
        rw [hφ_add a b ha hb]
        exact AddSubgroup.add_mem _ iha ihb
      | neg a ha iha =>
        rw [← C.walkLattice_eq_closure] at ha
        have hneg : φ (-a) = -φ a := by
          have hsum := hφ_add a (-a) ha (AddSubgroup.neg_mem _ ha)
          rw [add_neg_cancel, hφ_zero] at hsum
          exact eq_neg_of_add_eq_zero_right hsum.symm
        rw [hneg]
        exact AddSubgroup.neg_mem _ iha
    rw [← hφd]
    rw [C.walkLattice_eq_closure] at hd_mem
    exact hcl d hd_mem
  let Smat : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ ∑ z ∈ hq_fin.toFinset, (q z).toReal * (z i : ℝ) * (z j : ℝ)
  have hS_quad : ∀ θ : Fin N → ℝ,
      dotProduct θ (Smat.mulVec θ) =
        ∑ z ∈ hq_fin.toFinset, (q z).toReal * (∑ j : Fin N, θ j * (z j : ℝ)) ^ 2 := by
    intro θ
    simp only [dotProduct, Matrix.mulVec, Smat, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ i : Fin N, ∑ j : Fin N, ∑ z ∈ hq_fin.toFinset,
          θ i * ((q z).toReal * (z i : ℝ) * (z j : ℝ) * θ j)
        = ∑ i : Fin N, ∑ z ∈ hq_fin.toFinset, ∑ j : Fin N,
          θ i * ((q z).toReal * (z i : ℝ) * (z j : ℝ) * θ j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z ∈ hq_fin.toFinset, ∑ i : Fin N, ∑ j : Fin N,
          θ i * ((q z).toReal * (z i : ℝ) * (z j : ℝ) * θ j) := Finset.sum_comm
      _ = ∑ z ∈ hq_fin.toFinset, (q z).toReal * (∑ j : Fin N, θ j * (z j : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_exp_real : ∀ g : (Fin N → ℤ) → ℝ,
      ∑ z ∈ hq_fin.toFinset, (q z).toReal * g z =
      ∑ d ∈ C.diffPMF_support_finite.toFinset, (C.diffPMF d).toReal * g (φ d) := by
    intro g
    have hq_apply : ∀ z ∈ hq_fin.toFinset,
        (q z).toReal =
          ∑ d ∈ C.diffPMF_support_finite.toFinset,
            if z = φ d then (C.diffPMF d).toReal else 0 := by
      intro z _
      have hts : q z =
          ∑ d ∈ C.diffPMF_support_finite.toFinset, if z = φ d then C.diffPMF d else 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun d ↦ by split_ifs <;> rfl).trans (tsum_eq_sum fun d hd ↦ ?_)
        have h0 : C.diffPMF d = 0 := by
          by_contra hne
          exact hd (C.diffPMF_support_finite.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
        simp [h0]
      rw [hts, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> simp
      · intro d _
        split_ifs
        · exact C.diffPMF.apply_ne_top d
        · exact ENNReal.zero_ne_top
    have h1 : ∑ z ∈ hq_fin.toFinset, (q z).toReal * g z =
        ∑ z ∈ hq_fin.toFinset, ∑ d ∈ C.diffPMF_support_finite.toFinset,
          if z = φ d then (C.diffPMF d).toReal * g z else 0 := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hq_apply z hz, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmem : φ d ∈ hq_fin.toFinset := by
      rw [Set.Finite.mem_toFinset, PMF.support_map]
      exact ⟨d, C.diffPMF_support_finite.mem_toFinset.mp hd, rfl⟩
    rw [Finset.sum_ite_eq' hq_fin.toFinset (φ d), ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
  have hBR_mul : BRᵀ * Smat * BR = C.covMatrixD := by
    ext r s
    have h1 : (BRᵀ * Smat * BR) r s =
        ∑ z ∈ hq_fin.toFinset, (q z).toReal *
          ((∑ i : Fin N, (z i : ℝ) * BR i r) * (∑ j : Fin N, (z j : ℝ) * BR j s)) := by
      have hexp : (BRᵀ * Smat * BR) r s =
          ∑ j : Fin N, ∑ i : Fin N, ∑ z ∈ hq_fin.toFinset,
            BR i r * ((q z).toReal * (z i : ℝ) * (z j : ℝ)) * BR j s := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Smat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hexp]
      calc
        ∑ j : Fin N, ∑ i : Fin N, ∑ z ∈ hq_fin.toFinset,
            BR i r * ((q z).toReal * (z i : ℝ) * (z j : ℝ)) * BR j s
          = ∑ j : Fin N, ∑ z ∈ hq_fin.toFinset, ∑ i : Fin N,
            BR i r * ((q z).toReal * (z i : ℝ) * (z j : ℝ)) * BR j s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ z ∈ hq_fin.toFinset, ∑ j : Fin N, ∑ i : Fin N,
            BR i r * ((q z).toReal * (z i : ℝ) * (z j : ℝ)) * BR j s := Finset.sum_comm
        _ = ∑ z ∈ hq_fin.toFinset, (q z).toReal *
              ((∑ i : Fin N, (z i : ℝ) * BR i r) * (∑ j : Fin N, (z j : ℝ) * BR j s)) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hq_exp_real]
    have hmatch : ∀ d ∈ C.diffPMF_support_finite.toFinset,
        (C.diffPMF d).toReal *
          ((∑ i : Fin N, (φ d i : ℝ) * BR i r) * (∑ j : Fin N, (φ d j : ℝ) * BR j s)) =
        (C.diffPMF d).toReal * (d r : ℝ) * (d s : ℝ) := by
      intro d hd
      have hd_supp : d ∈ C.supportDiff := by
        rw [C.supportDiff_eq]
        exact C.diffPMF_support_finite.mem_toFinset.mp hd
      have hd_lat : d ∈ C.walkLattice := C.mem_walkLattice_of_mem_supportDiff hd_supp
      have hr : ∑ i : Fin N, (φ d i : ℝ) * BR i r = (d r : ℝ) := by
        have := congr_arg (Int.cast (R := ℝ)) (hφ_reconstruct d hd_lat r)
        simpa [BR] using this.symm
      have hs : ∑ j : Fin N, (φ d j : ℝ) * BR j s = (d s : ℝ) := by
        have := congr_arg (Int.cast (R := ℝ)) (hφ_reconstruct d hd_lat s)
        simpa [BR] using this.symm
      rw [hr, hs]
      ring
    rw [Finset.sum_congr rfl hmatch, C.covMatrixD_apply]
    symm
    refine tsum_eq_sum fun d hd ↦ ?_
    have h0 : C.diffPMF d = 0 := by
      by_contra hne
      exact hd (C.diffPMF_support_finite.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]
  have hS_posDef : Smat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Smat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun z _ ↦ by ring, fun {v} hne ↦ ?_⟩
    simp only [star_trivial]
    have hBR_inv : IsUnit BR.det := isUnit_iff_ne_zero.mpr (by rw [hBRdet]; exact_mod_cast hBdet_ne)
    let w : Fin N → ℝ := BR⁻¹.mulVec v
    have hBRw : BR.mulVec w = v := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv BR hBR_inv, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hne
      rw [← hBRw, hw0, Matrix.mulVec_zero]
    have hquad_eq : dotProduct v (Smat.mulVec v) = dotProduct w (C.covMatrixD.mulVec w) := by
      symm
      rw [← hBR_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, hBRw]
    rw [hquad_eq, C.covMatrixD_eq_two_smul_covMatrixK, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hKpos : 0 < dotProduct w (C.covMatrixK.mulVec w) := by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hw_ne
    linarith
  have hS_det :
      Real.sqrt Smat.det =
        (2 : ℝ) ^ ((N : ℝ) / 2) * Real.sqrt C.covMatrixK.det / (C.latticeVolume : ℝ) := by
    have hdet := congr_arg Matrix.det hBR_mul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, C.covMatrixD_eq_two_smul_covMatrixK,
      Matrix.det_smul, Fintype.card_fin] at hdet
    have hsq : Smat.det * (C.latticeVolume : ℝ) ^ 2 = (2 : ℝ) ^ N * C.covMatrixK.det := by
      have hBsq : BR.det * BR.det = (C.latticeVolume : ℝ) ^ 2 := by
        rw [← sq, ← sq_abs, hBRdet_abs]
      linear_combination hdet - Smat.det * hBsq
    have hvol_posR : (0 : ℝ) < (C.latticeVolume : ℝ) := Nat.cast_pos.mpr hvol_pos
    have h1 : Real.sqrt (Smat.det * (C.latticeVolume : ℝ) ^ 2) =
        Real.sqrt ((2 : ℝ) ^ N * C.covMatrixK.det) := congr_arg Real.sqrt hsq
    rw [Real.sqrt_mul hS_posDef.det_pos.le, Real.sqrt_sq hvol_posR.le,
      Real.sqrt_mul (by positivity)] at h1
    have h2pow : Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h2pow] at h1
    rw [eq_div_iff hvol_posR.ne']
    exact h1
  obtain ⟨c, hc_pos, hllt⟩ := lattice_llt_error_bound q hq_fin hq0_pos hq_gen Smat hS_posDef hS_quad
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have hFP_eq : framePotential C.unitary C.psi0 t =
      ((2 * Real.pi) ^ N)⁻¹ * ∫ θ in paramBox N,
        (∑ z ∈ hq_fin.toFinset, (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t := by
    rw [C.framePotential_eq_walkPMF_zero]
    let qt : PMF (Fin N → ℤ) := (C.walkPMF t).map φ
    have hqt_fin : qt.support.Finite := by
      rw [PMF.support_map]
      exact (C.walkPMF_support_finite t).image φ
    have hqt0 : qt 0 = C.walkPMF t 0 := by
      rw [PMF.map_apply]
      rw [tsum_eq_single (0 : Fin N → ℤ)]
      · simp [hφ_zero]
      · intro w hw
        by_cases hmem : w ∈ (C.walkPMF t).support
        · have hlat := C.walkPMF_support_subset_walkLattice t hmem
          have hne : (0 : Fin N → ℤ) ≠ φ w := fun h0 ↦ hw (hφ_eq_zero w hlat h0.symm)
          simp [hne]
        · have h0 : C.walkPMF t w = 0 := by
            by_contra hne
            exact hmem ((PMF.mem_support_iff _ _).mpr hne)
          simp [h0]
    have hchar_qt : ∀ θ : Fin N → ℝ,
        (∑' z : Fin N → ℤ, ((qt z).toReal : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) =
        (((∑ z ∈ hq_fin.toFinset,
          (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t : ℝ) : ℂ) := by
      intro θ
      have hqt_iter : ∀ s : ℕ, (C.walkPMF s).map φ =
          Nat.rec (PMF.pure 0) (fun _ prev ↦ prev.bind fun w ↦ q.map fun d ↦ w + d) s := by
        intro s
        induction s with
        | zero =>
          ext z
          change ((C.walkPMF 0).map φ) z = (PMF.pure 0) z
          rw [C.walkPMF_zero, PMF.map_apply, PMF.pure_apply, tsum_eq_single (0 : Fin N → ℤ)]
          · simp [hφ_zero]
          · intro a ha; simp [ha]
        | succ s ih =>
          rw [C.walkPMF_succ, PMF.map_bind]
          dsimp only
          rw [← ih, PMF.bind_map]
          have hcongr : ∀ w ∈ (C.walkPMF s).support,
              (C.diffPMF.map fun d ↦ w + d).map φ = q.map fun d ↦ φ w + d := by
            intro w hw
            have hw_lat := C.walkPMF_support_subset_walkLattice s hw
            ext z
            simp only [PMF.map_comp, PMF.map_apply, q, Function.comp_apply]
            refine tsum_congr fun d ↦ ?_
            by_cases hd : d ∈ C.diffPMF.support
            · rw [← C.supportDiff_eq] at hd
              simp only [hφ_add w d hw_lat (C.mem_walkLattice_of_mem_supportDiff hd)]
              split_ifs <;> rfl
            · have h0 : C.diffPMF d = 0 := by
                by_contra hne
                exact hd ((PMF.mem_support_iff _ _).mpr hne)
              simp [h0]
          ext z
          simp only [PMF.bind_apply, Function.comp_apply]
          refine tsum_congr fun w ↦ ?_
          by_cases hw : w ∈ (C.walkPMF s).support
          · rw [hcongr w hw]
          · have h0 : C.walkPMF s w = 0 := by
              by_contra hne
              exact hw ((PMF.mem_support_iff _ _).mpr hne)
            simp [h0]
      have hq_symm : ∀ z : Fin N → ℤ, q (-z) = q z := by
        intro z
        simp only [q, PMF.map_apply]
        have hneg_bij : ∀ d : Fin N → ℤ,
            (if -z = φ d then C.diffPMF d else 0) =
            (if z = φ (-d) then C.diffPMF (-d) else 0) := by
          intro d
          by_cases hd : d ∈ C.diffPMF.support
          · rw [← C.supportDiff_eq] at hd
            have hd_lat := C.mem_walkLattice_of_mem_supportDiff hd
            have hφ_neg : φ (-d) = -φ d := by
              have hsum := hφ_add d (-d) hd_lat (AddSubgroup.neg_mem _ hd_lat)
              rw [add_neg_cancel, hφ_zero] at hsum
              exact eq_neg_of_add_eq_zero_right hsum.symm
            rw [hφ_neg, C.diffPMF_symm]
            have heq : (-z = φ d) ↔ (z = -φ d) := ⟨fun h ↦ by rw [← neg_neg z, h],
              fun h ↦ by rw [h, neg_neg]⟩
            simp only [heq]
          · have h0 : C.diffPMF d = 0 := by
              by_contra hne
              exact hd ((PMF.mem_support_iff _ _).mpr hne)
            have h0' : C.diffPMF (-d) = 0 := by rw [C.diffPMF_symm]; exact h0
            rw [h0, h0']
            split_ifs <;> rfl
        refine ((tsum_congr fun d ↦ ?_).trans
          ((Equiv.neg (Fin N → ℤ)).tsum_eq
            (fun d ↦ if z = φ d then C.diffPMF d else 0))).trans
          (tsum_congr fun d ↦ by split_ifs <;> rfl)
        simpa only [Equiv.neg_apply] using (by convert hneg_bij d : _)
      have hchar_q :
          (∑' z : Fin N → ℤ, ((q z).toReal : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) =
          ((∑ z ∈ hq_fin.toFinset,
            (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ)) : ℝ) : ℂ) := by
        have hts1 : ∑' z : Fin N → ℤ, ((q z).toReal : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) =
            ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) :=
          tsum_eq_sum fun z hz ↦ by
            have h0 : q z = 0 := by
              by_contra hne
              exact hz (hq_fin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
            simp [h0]
        rw [hts1]
        have hsym_fin : ∀ z : Fin N → ℤ, (-z ∈ hq_fin.toFinset) ↔ (z ∈ hq_fin.toFinset) :=
          fun z ↦ by simp [Set.Finite.mem_toFinset, PMF.mem_support_iff, hq_symm]
        have hconj :
            ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) =
            ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
              Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) := by
          refine Finset.sum_bij (fun z _ ↦ -z) (fun z hz ↦ (hsym_fin z).mpr hz)
            (fun _ _ _ _ h ↦ neg_inj.mp h)
            (fun z hz ↦ ⟨-z, (hsym_fin z).mpr hz, neg_neg z⟩) fun z _ ↦ ?_
          rw [hq_symm]
          congr 2
          simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
          ring
        have h2 : (2 : ℂ) * ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) =
            (2 : ℂ) * ((∑ z ∈ hq_fin.toFinset,
              (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ)) : ℝ) : ℂ) := by
          calc
            (2 : ℂ) * ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))
              = (∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
                  Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) +
                (∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
                  Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)))) := by
                conv_rhs => rw [← hconj]
                ring
            _ = ∑ z ∈ hq_fin.toFinset, ((q z).toReal : ℂ) *
                  (Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) +
                    Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)))) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
            _ = (2 : ℂ) * ((∑ z ∈ hq_fin.toFinset,
                  (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ)) : ℝ) : ℂ) := by
                rw [Complex.ofReal_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                have hcos : Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) +
                    Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) =
                    2 * (Real.cos (∑ j : Fin N, θ j * (z j : ℝ)) : ℂ) := by
                  rw [Complex.ofReal_cos, Complex.cos]
                  have ha : ((∑ j : Fin N, θ j * (z j : ℝ) : ℝ) : ℂ) * Complex.I =
                      Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ) := by
                    push_cast; ring
                  have hc : -((∑ j : Fin N, θ j * (z j : ℝ) : ℝ) : ℂ) * Complex.I =
                      -(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) := by
                    push_cast; ring
                  rw [ha, hc]
                  field_simp
                rw [hcos, Complex.ofReal_mul]
                ring
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have hchar_s : ∀ s : ℕ,
          (∑' z : Fin N → ℤ, ((((C.walkPMF s).map φ) z).toReal : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) =
          ((∑ z ∈ hq_fin.toFinset,
            (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ)) : ℝ) : ℂ) ^ s := by
        intro s
        induction s with
        | zero =>
          rw [hqt_iter 0, pow_zero]
          change (∑' z : Fin N → ℤ, (((PMF.pure 0) z).toReal : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ))) = 1
          rw [tsum_eq_single (0 : Fin N → ℤ)]
          · simp
          · intro z hz; simp [PMF.pure_apply_of_ne _ _ hz]
        | succ s ih =>
          rw [pow_succ, ← ih, ← hchar_q]
          have hfin_s : ((C.walkPMF s).map φ).support.Finite := by
            rw [PMF.support_map]; exact (C.walkPMF_support_finite s).image φ
          have hfin_succ : ((C.walkPMF (s + 1)).map φ).support.Finite := by
            rw [PMF.support_map]; exact (C.walkPMF_support_finite (s + 1)).image φ
          have hstep : (C.walkPMF (s + 1)).map φ =
              ((C.walkPMF s).map φ).bind fun w ↦ q.map fun d ↦ w + d := by
            rw [hqt_iter (s + 1)]
            dsimp only
            rw [← hqt_iter s]
          rw [hstep]
          let ps := (C.walkPMF s).map φ
          have hfin_b : (ps.bind fun w ↦ q.map fun d ↦ w + d).support.Finite := by
            simpa [ps, ← hstep] using hfin_succ
          rw [tsum_eq_sum (s := hfin_b.toFinset) (fun z hz ↦ by
            have h0 : (ps.bind fun w ↦ q.map fun d ↦ w + d) z = 0 := by
              by_contra hne
              exact hz (hfin_b.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
            change (((ps.bind fun w ↦ q.map fun d ↦ w + d) z).toReal : ℂ) * _ = 0
            rw [h0]
            simp)]
          have hterm : ∀ z ∈ hfin_b.toFinset,
              (((ps.bind fun w ↦ q.map fun d ↦ w + d) z).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) =
              ∑ w ∈ hfin_s.toFinset, ∑ d ∈ hq_fin.toFinset,
                if z = w + d then
                  (((ps w).toReal : ℂ) *
                    Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ))) *
                  (((q d).toReal : ℂ) *
                    Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)))
                else 0 := by
            intro z _
            have hbind : (ps.bind fun w ↦ q.map fun d ↦ w + d) z =
                ∑ w ∈ hfin_s.toFinset, ∑ d ∈ hq_fin.toFinset,
                  if z = w + d then ps w * q d else 0 := by
              rw [PMF.bind_apply, tsum_eq_sum (s := hfin_s.toFinset) (fun w hw ↦ by
                have h0 : ps w = 0 := by
                  by_contra hne
                  exact hw (hfin_s.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
                simp [h0])]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hqmap : (q.map fun d ↦ w + d) z =
                  ∑ d ∈ hq_fin.toFinset, if z = w + d then q d else 0 := by
                rw [PMF.map_apply]
                refine (tsum_congr fun d ↦ by split_ifs <;> rfl).trans (tsum_eq_sum fun d hd ↦ ?_)
                have h0 : q d = 0 := by
                  by_contra hne
                  exact hd (hq_fin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
                simp [h0]
              rw [hqmap, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              split_ifs <;> simp
            rw [hbind, ENNReal.toReal_sum]
            · push_cast
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [ENNReal.toReal_sum]
              · push_cast
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                split_ifs with hzd
                · rw [ENNReal.toReal_mul]
                  push_cast
                  have hexp : Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (z j : ℂ)) =
                      Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) *
                      Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) := by
                    rw [← Complex.exp_add, hzd]
                    congr 1
                    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
                  rw [hexp]; ring
                · simp
              · intro d _
                split_ifs
                · exact ENNReal.mul_ne_top (ps.apply_ne_top w) (q.apply_ne_top d)
                · exact ENNReal.zero_ne_top
            · intro w _
              exact ENNReal.sum_ne_top.mpr fun d _ ↦ by
                split_ifs
                · exact ENNReal.mul_ne_top (ps.apply_ne_top w) (q.apply_ne_top d)
                · exact ENNReal.zero_ne_top
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          have hts_ps : ∑' w : Fin N → ℤ, ((ps w).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) =
              ∑ w ∈ hfin_s.toFinset, ((ps w).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) :=
            tsum_eq_sum fun w hw ↦ by
              have h0 : ps w = 0 := by
                by_contra hne
                exact hw (hfin_s.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
              simp [h0]
          have hts_q : ∑' d : Fin N → ℤ, ((q d).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) =
              ∑ d ∈ hq_fin.toFinset, ((q d).toReal : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (d j : ℂ)) :=
            tsum_eq_sum fun d hd ↦ by
              have h0 : q d = 0 := by
                by_contra hne
                exact hd (hq_fin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
              simp [h0]
          rw [hts_ps, hts_q, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hmem : w + d ∈ hfin_b.toFinset := by
            rw [Set.Finite.mem_toFinset, PMF.support_bind]
            refine Set.mem_iUnion₂.mpr ⟨w, hfin_s.mem_toFinset.mp hw, ?_⟩
            rw [PMF.support_map]
            exact ⟨d, hq_fin.mem_toFinset.mp hd, rfl⟩
          rw [Finset.sum_ite_eq' hfin_b.toFinset (w + d),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]
      simpa only [qt, Complex.ofReal_pow] using hchar_s t
    rw [← hqt0]
    apply Complex.ofReal_injective
    rw [pmf_zero_eq_box_integral qt hqt_fin]
    push_cast
    congr 1
    have hof : ((∫ θ in paramBox N,
        (∑ z ∈ hq_fin.toFinset,
          (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t : ℝ) : ℂ) =
      ∫ θ in paramBox N,
        (((∑ z ∈ hq_fin.toFinset,
          (q z).toReal * Real.cos (∑ j : Fin N, θ j * (z j : ℝ))) ^ t : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_paramBox N) fun θ _ ↦ hchar_qt θ
  have happrox_eq : C.approxFramePotential t =
      ((2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) * Real.sqrt Smat.det)⁻¹ := by
    rw [C.approxFramePotential_eq, hS_det]
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hvol_posR : (0 : ℝ) < (C.latticeVolume : ℝ) := Nat.cast_pos.mpr hvol_pos
    have hdetK_pos : 0 < Real.sqrt C.covMatrixK.det := Real.sqrt_pos.mpr hpos.det_pos
    have h4pi : (4 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) =
        (2 : ℝ) ^ ((N : ℝ) / 2) * (2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; ring
    rw [h4pi]
    have hne1 : (2 : ℝ) ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hne2 : (2 * Real.pi * (t : ℝ)) ^ ((N : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hne1, hne2, hvol_posR.ne', hdetK_pos.ne']
  rw [hFP_eq, happrox_eq]
  exact hllt t ht

/-- **Corollary 2** (`cor_exp` of `arXiv:2404.19727`):
under the hypotheses of Theorem 2 (`C.covMatrixK.PosDef`), there exists `c > 0` such that
`|ℰ̃_U(t) - ℰ_U(t)| < c t^{N/2 - 2^n}` for all `t ≥ 1`. -/
theorem expressiveness_approx_bound (C : CommCircuit n N) (hpos : C.covMatrixK.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
      |C.approxExpressiveness t - expressiveness C.unitary C.psi0 t| <
        c * (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hclt⟩ := C.framePotential_approx_bound hpos
  have hvol_pos : (0 : ℝ) < (C.latticeVolume : ℝ) := Nat.cast_pos.mpr (C.latticeVolume_pos hpos)
  have hdet_pos : 0 < Real.sqrt C.covMatrixK.det := Real.sqrt_pos.mpr hpos.det_pos
  let A : ℝ :=
    (C.latticeVolume : ℝ) / ((4 * Real.pi) ^ ((N : ℝ) / 2) * Real.sqrt C.covMatrixK.det)
  have hA_pos : 0 < A := by positivity
  have hFtilde : ∀ t : ℕ, 1 ≤ t →
      C.approxFramePotential t = A * (t : ℝ) ^ (-((N : ℝ) / 2)) := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [C.approxFramePotential_eq, Real.mul_rpow (by positivity) htpos.le,
      Real.rpow_neg htpos.le]
    dsimp only [A]
    field_simp
  let t₀ : ℕ := max 1 (Nat.ceil (2 * c₀ / A))
  have ht₀_ge : 2 * c₀ / A ≤ (t₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  let Casym : ℝ := 2 * (Nat.factorial (2 ^ n - 1) : ℝ) * c₀ / A ^ 2
  have hCasym_pos : 0 < Casym := by positivity
  let prefTerm : ℕ → ℝ := fun s ↦
    |C.approxExpressiveness s - expressiveness C.unitary C.psi0 s| *
      (s : ℝ) ^ (-((N : ℝ) / 2 - (2 ^ n : ℝ)))
  let Cpref : ℝ := ∑ s ∈ Finset.range t₀, prefTerm s
  have hCpref_nn : 0 ≤ Cpref :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  refine ⟨Casym + Cpref + 1, by positivity, fun t ht ↦ ?_⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hrpow_pos : 0 < (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := Real.rpow_pos_of_pos htpos _
  by_cases hbig : t₀ ≤ t
  · have hFt_pos : 0 < framePotential C.unitary C.psi0 t := C.framePotential_pos t
    have hFtilde_pos : 0 < C.approxFramePotential t := by
      rw [hFtilde t ht]; positivity
    have hclt_t := hclt t ht
    have hlow : (A / 2) * (t : ℝ) ^ (-((N : ℝ) / 2)) ≤ framePotential C.unitary C.psi0 t := by
      have h1 : C.approxFramePotential t - framePotential C.unitary C.psi0 t <
          c₀ * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) := by
        linarith [(abs_lt.mp hclt_t).1]
      have h2 : c₀ * (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) ≤
          (A / 2) * (t : ℝ) ^ (-((N : ℝ) / 2)) := by
        have hsplit : (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) =
            (t : ℝ)⁻¹ * (t : ℝ) ^ (-((N : ℝ) / 2)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add htpos]
          congr 1; ring
        rw [hsplit, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos htpos _).le
        have ht_ge : 2 * c₀ / A ≤ (t : ℝ) :=
          le_trans ht₀_ge (by exact_mod_cast hbig)
        rw [div_le_iff₀ hA_pos] at ht_ge
        rw [mul_inv_le_iff₀ htpos]
        linarith
      rw [hFtilde t ht] at h1
      linarith
    have hdiff :
        C.approxExpressiveness t - expressiveness C.unitary C.psi0 t =
          haarFramePotential n t *
            ((framePotential C.unitary C.psi0 t - C.approxFramePotential t) /
              (framePotential C.unitary C.psi0 t * C.approxFramePotential t)) := by
      rw [C.approxExpressiveness_eq_haar_div_approxFramePotential, expressiveness_eq]
      field_simp [hFt_pos.ne', hFtilde_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (haarFramePotential_pos n t), abs_div,
      abs_of_pos (mul_pos hFt_pos hFtilde_pos)]
    have hhaar := haarFramePotential_le_inv_pow n t ht
    have hdenom : (A ^ 2 / 2) * (t : ℝ) ^ (-(N : ℝ)) ≤
        framePotential C.unitary C.psi0 t * C.approxFramePotential t := by
      rw [hFtilde t ht]
      have hmul := mul_le_mul_of_nonneg_right hlow
        (by positivity : 0 ≤ A * (t : ℝ) ^ (-((N : ℝ) / 2)))
      have hexp :
          (t : ℝ) ^ (-((N : ℝ) / 2)) * (t : ℝ) ^ (-((N : ℝ) / 2)) = (t : ℝ) ^ (-(N : ℝ)) := by
        rw [← Real.rpow_add htpos]; congr 1; ring
      calc
        (A ^ 2 / 2) * (t : ℝ) ^ (-(N : ℝ))
          = (A / 2 * (t : ℝ) ^ (-((N : ℝ) / 2))) * (A * (t : ℝ) ^ (-((N : ℝ) / 2))) := by
            rw [← hexp]; ring
        _ ≤ framePotential C.unitary C.psi0 t * (A * (t : ℝ) ^ (-((N : ℝ) / 2))) := hmul
    have hnum_le :
        |framePotential C.unitary C.psi0 t - C.approxFramePotential t| /
          (framePotential C.unitary C.psi0 t * C.approxFramePotential t) ≤
        (2 * c₀ / A ^ 2) * (t : ℝ) ^ ((N : ℝ) / 2 - 1) := by
      calc
        |framePotential C.unitary C.psi0 t - C.approxFramePotential t| /
            (framePotential C.unitary C.psi0 t * C.approxFramePotential t)
          ≤ (c₀ * (t : ℝ) ^ (-((N : ℝ) / 2 + 1))) /
              ((A ^ 2 / 2) * (t : ℝ) ^ (-(N : ℝ))) :=
            div_le_div₀ (by positivity) hclt_t.le (by positivity) hdenom
        _ = (2 * c₀ / A ^ 2) * (t : ℝ) ^ ((N : ℝ) / 2 - 1) := by
            have hexp : (t : ℝ) ^ (-((N : ℝ) / 2 + 1)) / (t : ℝ) ^ (-(N : ℝ)) =
                (t : ℝ) ^ ((N : ℝ) / 2 - 1) := by
              rw [← Real.rpow_sub htpos]; congr 1; ring
            rw [mul_div_mul_comm, hexp]
            field_simp [hA_pos.ne']
    have hpow_comb :
        ((t : ℝ) ^ (2 ^ n - 1))⁻¹ * (t : ℝ) ^ ((N : ℝ) / 2 - 1) =
          (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [← Real.rpow_natCast, ← Real.rpow_neg htpos.le, ← Real.rpow_add htpos]
      congr 1
      have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
        rw [Nat.cast_sub h2n, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      ring
    calc
      haarFramePotential n t *
          (|framePotential C.unitary C.psi0 t - C.approxFramePotential t| /
            (framePotential C.unitary C.psi0 t * C.approxFramePotential t))
        ≤ ((Nat.factorial (2 ^ n - 1) : ℝ) / (t : ℝ) ^ (2 ^ n - 1)) *
            ((2 * c₀ / A ^ 2) * (t : ℝ) ^ ((N : ℝ) / 2 - 1)) :=
          mul_le_mul hhaar hnum_le (by positivity) (by positivity)
      _ = Casym * (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by
          dsimp only [Casym]
          rw [div_eq_mul_inv]
          calc
            (Nat.factorial (2 ^ n - 1) : ℝ) * ((t : ℝ) ^ (2 ^ n - 1))⁻¹ *
                (2 * c₀ / A ^ 2 * (t : ℝ) ^ ((N : ℝ) / 2 - 1))
              = (2 * (Nat.factorial (2 ^ n - 1) : ℝ) * c₀ / A ^ 2) *
                  (((t : ℝ) ^ (2 ^ n - 1))⁻¹ * (t : ℝ) ^ ((N : ℝ) / 2 - 1)) := by ring
            _ = (2 * (Nat.factorial (2 ^ n - 1) : ℝ) * c₀ / A ^ 2) *
                  (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by rw [hpow_comb]
      _ < (Casym + Cpref + 1) * (t : ℝ) ^ ((N : ℝ) / 2 - (2 ^ n : ℝ)) := by
          nlinarith
  · have hlt : t < t₀ := Nat.lt_of_not_ge hbig
    have hmem : t ∈ Finset.range t₀ := Finset.mem_range.mpr hlt
    have hsingle : prefTerm t ≤ Cpref :=
      Finset.single_le_sum (f := prefTerm)
        (fun s _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg s) _)) hmem
    have hmul := mul_le_mul_of_nonneg_right hsingle hrpow_pos.le
    dsimp only [prefTerm] at hmul
    rw [mul_assoc, ← Real.rpow_add htpos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    nlinarith

end CommCircuit

/-! ### Formalization Note 2: Necessity of `Var(K).PosDef` in Theorem 2 -/

/-- Counterexample witness for Theorem 2 (`thm_CLTBound`, `main.tex:383-392`):
on `n = 2` qubits with `N = 2` linearly independent commuting diagonal integer-eigenvalue
Hamiltonians `H₁ = I₄` and `H₂ = Z ⊗ I₂` in the full-support state `|+⟩^{⊗ 2}`, `Var(K)` is
singular (`det(Var(K)) = 0`), `ℱ̃_U(t) = 0`, and `ℱ_U(t) ≥ (2t).choose t / 4^t ≥ (4t + 1)^{-1/2}`,
so for every constant `A : ℝ` no `c > 0` satisfies `|ℱ_U(t) - A / t| < c t^{-(N/2 + 1)}` for all
`t ≥ 1`. -/
theorem thm_CLTBound_without_posDef_false :
    ∃ C : CommCircuit 2 2,
      LinearIndependent ℂ C.hamiltonian ∧
      (∀ x : QubitBasis 2, 0 < C.basisWeight x) ∧
      C.covMatrixK.det = 0 ∧
      (∀ t : ℕ, C.approxFramePotential t = 0) ∧
      ∀ A : ℝ, ¬ ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t →
        |framePotential C.unitary C.psi0 t - A / (t : ℝ)| <
          c * (t : ℝ) ^ (-((2 : ℝ) / 2 + 1)) := by
  let eig : QubitBasis 2 → Fin 2 → ℤ := fun x j ↦
    match j with
    | 0 => 1
    | 1 => if x 0 then -1 else 1
  let psi : EuclideanSpace ℂ (QubitBasis 2) := WithLp.toLp 2 (fun _ ↦ ((1 / 2 : ℝ) : ℂ))
  have hnorm : ‖psi‖ = 1 := by
    have hsq : ‖psi‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [psi, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    nlinarith [norm_nonneg psi]
  let C : CommCircuit 2 2 := ⟨eig, psi, hnorm⟩
  have hw_pos : ∀ x : QubitBasis 2, 0 < C.basisWeight x := fun x ↦ by
    rw [C.basisWeight_eq]
    change 0 < ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2
    norm_num
  have hw_eq : ∀ x : QubitBasis 2, C.basisWeight x = 1 / 4 := fun x ↦ by
    rw [C.basisWeight_eq]
    change ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 4
    norm_num
  have hlin : LinearIndependent ℂ C.hamiltonian := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x0 : QubitBasis 2 := fun _ ↦ false
    let x1 : QubitBasis 2 := fun _ ↦ true
    have h0 := congr_fun (congr_fun hg x0) x0
    have h1 := congr_fun (congr_fun hg x1) x1
    simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, C.hamiltonian_apply, ↓reduceIte] at h0 h1
    have he00 : C.eigval x0 0 = 1 := rfl
    have he01 : C.eigval x0 1 = 1 := rfl
    have he10 : C.eigval x1 0 = 1 := rfl
    have he11 : C.eigval x1 1 = -1 := rfl
    rw [he00, he01] at h0
    rw [he10, he11] at h1
    simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg] at h0 h1
    intro j
    fin_cases j
    · change g 0 = 0; linear_combination (h0 + h1) / 2
    · change g 1 = 0; linear_combination (h0 - h1) / 2
  have hcov0 : ∀ j : Fin 2, C.covMatrixK 0 j = 0 := by
    intro j
    have he0 : ∀ x : QubitBasis 2, C.eigval x 0 = 1 := fun _ ↦ rfl
    have hm0 : C.meanK 0 = 1 := by
      rw [C.meanK_eq]
      simp only [he0, Int.cast_one, mul_one, C.sum_basisWeight]
    rw [C.covMatrixK_apply, hm0, one_mul]
    simp only [he0, Int.cast_one, mul_one, ← C.meanK_eq, sub_self]
  have hdet0 : C.covMatrixK.det = 0 := by
    rw [Matrix.det_fin_two, hcov0 0, hcov0 1]
    ring
  have happrox0 : ∀ t : ℕ, C.approxFramePotential t = 0 := fun t ↦ by
    rw [C.approxFramePotential_eq, hdet0, Real.sqrt_zero, mul_zero, div_zero]
  have hbounds : ∀ (t : ℕ) (s : Fin 2 → ℤ), s ∈ (C.sumPMF t).support →
      s 0 = (t : ℤ) ∧ -(t : ℤ) ≤ s 1 ∧ s 1 ≤ (t : ℤ) := by
    intro t
    induction t with
    | zero =>
      intro s hs
      rw [C.sumPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs
      subst hs
      simp
    | succ k ih =>
      intro s hs
      rw [C.sumPMF_succ, PMF.support_bind] at hs
      obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp hs
      rw [PMF.support_map] at hb
      obtain ⟨b, hb', rfl⟩ := hb
      have ⟨ha0, hal, hau⟩ := ih a ha
      have hb_range : b ∈ Set.range C.eigval := by
        rw [C.wavePMF_eq_map, PMF.support_map] at hb'
        obtain ⟨x, _, rfl⟩ := hb'
        exact ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := hb_range
      have hb0 : C.eigval x 0 = 1 := rfl
      have hb1 : C.eigval x 1 = -1 ∨ C.eigval x 1 = 1 := by
        change (if x 0 then (-1 : ℤ) else 1) = -1 ∨ (if x 0 then (-1 : ℤ) else 1) = 1
        cases x 0 <;> simp
      simp only [Pi.add_apply, hb0, Nat.cast_succ]
      refine ⟨by omega, ?_, ?_⟩ <;> rcases hb1 with h1 | h1 <;> rw [h1] <;> omega
  let vp : Fin 2 → ℤ := fun _ ↦ 1
  let vm : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else -1
  have hvpm_ne : vp ≠ vm := by
    intro h
    have h1 := congr_fun h 1
    simp [vp, vm] at h1
  have hsum_q2 : ∀ f : QubitBasis 2 → ℝ,
      (∑ x : QubitBasis 2, f x) =
        f (fun _ ↦ false) + f (fun i ↦ if i = 0 then false else true) +
        f (fun i ↦ if i = 0 then true else false) + f (fun _ ↦ true) := by
    intro f
    let q0 : QubitBasis 2 := fun _ ↦ false
    let q1 : QubitBasis 2 := fun i ↦ if i = 0 then false else true
    let q2 : QubitBasis 2 := fun i ↦ if i = 0 then true else false
    let q3 : QubitBasis 2 := fun _ ↦ true
    have h01 : q0 ≠ q1 := by decide
    have h02 : q0 ≠ q2 := by decide
    have h03 : q0 ≠ q3 := by decide
    have h12 : q1 ≠ q2 := by decide
    have h13 : q1 ≠ q3 := by decide
    have h23 : q2 ≠ q3 := by decide
    have huniv : ({q0, q1, q2, q3} : Finset (QubitBasis 2)) = Finset.univ := by decide
    rw [← huniv, Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    ring
  have hwave_vp : (C.wavePMF vp).toReal = 1 / 2 := by
    rw [C.wavePMF_toReal_eq_sum, hsum_q2]
    have he0 : vp = C.eigval (fun _ ↦ false) := by funext j; fin_cases j <;> rfl
    have he1 : vp = C.eigval (fun i ↦ if i = 0 then false else true) := by
      funext j; fin_cases j <;> rfl
    have he2 : vp ≠ C.eigval (fun i ↦ if i = 0 then true else false) := by
      intro h; have h1 := congr_fun h 1; simp [vp, C, eig] at h1
    have he3 : vp ≠ C.eigval (fun _ ↦ true) := by
      intro h; have h1 := congr_fun h 1; simp [vp, C, eig] at h1
    simp only [← he0, ← he1, ↓reduceIte, he2, he3, hw_eq]
    norm_num
  have hwave_vm : (C.wavePMF vm).toReal = 1 / 2 := by
    rw [C.wavePMF_toReal_eq_sum, hsum_q2]
    have he0 : vm ≠ C.eigval (fun _ ↦ false) := by
      intro h; have h1 := congr_fun h 1; simp [vm, C, eig] at h1
    have he1 : vm ≠ C.eigval (fun i ↦ if i = 0 then false else true) := by
      intro h; have h1 := congr_fun h 1; simp [vm, C, eig] at h1
    have he2 : vm = C.eigval (fun i ↦ if i = 0 then true else false) := by
      funext j; fin_cases j <;> rfl
    have he3 : vm = C.eigval (fun _ ↦ true) := by funext j; fin_cases j <;> rfl
    simp only [he0, he1, ← he2, ← he3, ↓reduceIte, hw_eq]
    norm_num
  have hwave_zero : ∀ y : Fin 2 → ℤ, y ≠ vp → y ≠ vm → C.wavePMF y = 0 := by
    intro y hyp hym
    have htr : (C.wavePMF y).toReal = 0 := by
      rw [C.wavePMF_toReal_eq_sum, hsum_q2]
      have hcase : ∀ x : QubitBasis 2, y ≠ C.eigval x := fun x h ↦ by
        have hx : C.eigval x = vp ∨ C.eigval x = vm := by
          cases h0 : x 0
          · left; funext j; fin_cases j <;> simp [C, eig, vp, h0]
          · right; funext j; fin_cases j <;> simp [C, eig, vm, h0]
        rcases hx with hxp | hxm
        · exact hyp (h.trans hxp)
        · exact hym (h.trans hxm)
      simp only [hcase, ↓reduceIte, add_zero]
    exact (ENNReal.ofReal_toReal (C.wavePMF.apply_ne_top y)).symm.trans
      (by rw [htr, ENNReal.ofReal_zero])
  have hsum_step : ∀ (k : ℕ) (s : Fin 2 → ℤ),
      (C.sumPMF (k + 1) s).toReal =
        (C.sumPMF k (s - vp)).toReal * (1 / 2) + (C.sumPMF k (s - vm)).toReal * (1 / 2) := by
    intro k s
    have hbind : C.sumPMF (k + 1) s =
        ∑' a : Fin 2 → ℤ, C.sumPMF k a * C.wavePMF (s - a) := by
      rw [C.sumPMF_succ, PMF.bind_apply]
      refine tsum_congr fun a ↦ ?_
      congr 1
      rw [PMF.map_apply]
      refine (tsum_eq_single (s - a) fun b hb ↦ ?_).trans (by simp)
      split_ifs with heq
      · exact absurd (eq_sub_of_add_eq' heq.symm) hb
      · rfl
    have hpair_ne : s - vp ≠ s - vm := fun h ↦ hvpm_ne (sub_right_inj.mp h)
    have hfin_supp : ∀ a : Fin 2 → ℤ, a ∉ ({s - vp, s - vm} : Finset (Fin 2 → ℤ)) →
        C.sumPMF k a * C.wavePMF (s - a) = 0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have h1 : s - a ≠ vp := fun h ↦ ha.1 (by
        funext j; have hj := congr_fun h j; dsimp at hj ⊢; omega)
      have h2 : s - a ≠ vm := fun h ↦ ha.2 (by
        funext j; have hj := congr_fun h j; dsimp at hj ⊢; omega)
      rw [hwave_zero (s - a) h1 h2, mul_zero]
    rw [hbind, tsum_eq_sum hfin_supp, Finset.sum_pair hpair_ne, ENNReal.toReal_add
      (ENNReal.mul_ne_top ((C.sumPMF k).apply_ne_top _) (C.wavePMF.apply_ne_top _))
      (ENNReal.mul_ne_top ((C.sumPMF k).apply_ne_top _) (C.wavePMF.apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hsubp : s - (s - vp) = vp := sub_sub_cancel s vp
    have hsubm : s - (s - vm) = vm := sub_sub_cancel s vm
    rw [hsubp, hsubm, hwave_vp, hwave_vm]
  let pt : ℕ → ℕ → (Fin 2 → ℤ) := fun t m j ↦
    if j = 0 then (t : ℤ) else (t : ℤ) - 2 * (m : ℤ)
  have hpt_prob : ∀ t m : ℕ,
      (C.sumPMF t (pt t m)).toReal = (Nat.choose t m : ℝ) / (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro m
      cases m with
      | zero =>
        have h0 : pt 0 0 = 0 := by funext j; fin_cases j <;> simp [pt]
        rw [h0, C.sumPMF_zero, PMF.pure_apply]
        simp
      | succ m' =>
        have hne : pt 0 (m' + 1) ≠ 0 := by
          intro h
          have h1 := congr_fun h 1
          simp only [pt, one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_sub,
            Pi.zero_apply] at h1
          omega
        rw [C.sumPMF_zero, PMF.pure_apply]
        simp [hne]
    | succ k ih =>
      intro m
      rw [hsum_step k (pt (k + 1) m)]
      have hsvp : pt (k + 1) m - vp = pt k m := by
        funext j
        fin_cases j
        · simp [pt, vp]
        · simp [pt, vp]; ring
      cases m with
      | zero =>
        have hgt : C.sumPMF k (pt (k + 1) 0 - vm) = 0 := by
          by_contra hne
          have hmem : pt (k + 1) 0 - vm ∈ (C.sumPMF k).support :=
            (PMF.mem_support_iff _ _).mpr hne
          have ⟨_, _, hu⟩ := hbounds k (pt (k + 1) 0 - vm) hmem
          simp only [Pi.sub_apply, pt, vm, one_ne_zero, ↓reduceIte, Nat.cast_succ,
            Nat.cast_zero, mul_zero, sub_zero] at hu
          omega
        rw [hsvp, hgt, ENNReal.toReal_zero, zero_mul, add_zero, ih 0]
        simp [pow_succ]
        ring
      | succ m' =>
        have hsvm : pt (k + 1) (m' + 1) - vm = pt k m' := by
          funext j
          fin_cases j
          · simp [pt, vm]
          · simp [pt, vm]; ring
        rw [hsvp, hsvm, ih (m' + 1), ih m']
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
  have hlower_choose : ∀ t : ℕ,
      ((Nat.choose (2 * t) t : ℝ)) / (4 : ℝ) ^ t ≤ framePotential C.unitary C.psi0 t := by
    intro t
    rw [C.framePotential_eq_tsum_sumPMF_sq]
    let vals : Finset (Fin 2 → ℤ) :=
      (Finset.Icc (-(t : ℤ)) (t : ℤ)).image
        (fun m : ℤ ↦ fun j : Fin 2 ↦ if j = 0 then (t : ℤ) else m)
    have hsupp : ∀ s ∈ (C.sumPMF t).support, s ∈ vals := by
      intro s hs
      have ⟨hs0, hsl, hsu⟩ := hbounds t s hs
      rw [Finset.mem_image]
      refine ⟨s 1, Finset.mem_Icc.mpr ⟨hsl, hsu⟩, ?_⟩
      funext j
      fin_cases j
      · exact hs0.symm
      · rfl
    have hs_summable : Summable (fun s : Fin 2 → ℤ ↦ ((C.sumPMF t s).toReal) ^ 2) := by
      refine summable_of_ne_finset_zero (s := vals) fun s hs ↦ ?_
      have h0 : C.sumPMF t s = 0 := by
        by_contra hne
        exact hs (hsupp s ((PMF.mem_support_iff _ _).mpr hne))
      simp [h0]
    let img : Finset (Fin 2 → ℤ) := (Finset.range (t + 1)).image (pt t)
    have hpt_inj : Function.Injective (pt t) := by
      intro m₁ m₂ hm
      have h1 := congr_fun hm 1
      simp only [pt, one_ne_zero, ↓reduceIte] at h1
      omega
    have hsum_img : ∑ s ∈ img, ((C.sumPMF t s).toReal) ^ 2 =
        ((Nat.choose (2 * t) t : ℝ)) / (4 : ℝ) ^ t := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hpt_inj hab)]
      have hsq : ∑ m ∈ Finset.range (t + 1), ((C.sumPMF t (pt t m)).toReal) ^ 2 =
          (∑ m ∈ Finset.range (t + 1), ((Nat.choose t m : ℝ)) ^ 2) / (4 : ℝ) ^ t := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hpt_prob t m, div_pow, ← pow_mul, mul_comm t 2, pow_mul]
        norm_num
      rw [hsq]
      congr 1
      exact_mod_cast Nat.sum_range_choose_sq t
    rw [← hsum_img]
    exact hs_summable.sum_le_tsum img (fun s _ ↦ sq_nonneg _)
  have hchoose_lb : ∀ t : ℕ, 16 ^ t ≤ (Nat.choose (2 * t) t) ^ 2 * (4 * t + 1) := by
    intro t
    induction t with
    | zero => norm_num
    | succ k ih =>
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have h := Nat.choose_succ_right_eq (2 * k + 1) k
        rw [show 2 * k + 1 - k = k + 1 by omega] at h
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h
      have hdouble : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
        ring
      have hstep_choose : (k + 1) * Nat.choose (2 * k + 1) (k + 1) =
          (2 * k + 1) * Nat.choose (2 * k) k := by
        have h := Nat.choose_succ_right_eq (2 * k) k
        rw [show 2 * k - k = k by omega] at h
        rw [Nat.choose_succ_succ]
        nlinarith
      have hmul_step : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        rw [hdouble]
        linear_combination 2 * hstep_choose
      have hstep : (k + 1) ^ 2 * 16 ^ (k + 1) ≤
          (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (4 * (k + 1) + 1)) := by
        calc
          (k + 1) ^ 2 * 16 ^ (k + 1)
            = 16 * (k + 1) ^ 2 * 16 ^ k := by rw [pow_succ]; ring
          _ ≤ 16 * (k + 1) ^ 2 * ((Nat.choose (2 * k) k) ^ 2 * (4 * k + 1)) := by
              exact Nat.mul_le_mul_left _ ih
          _ = 4 * (Nat.choose (2 * k) k) ^ 2 * ((2 * k + 2) ^ 2 * (4 * k + 1)) := by ring
          _ ≤ 4 * (Nat.choose (2 * k) k) ^ 2 * ((2 * k + 1) ^ 2 * (4 * (k + 1) + 1)) := by
              refine Nat.mul_le_mul_left _ ?_
              have hdiff : (2 * k + 2) ^ 2 * (4 * k + 1) + 1 =
                  (2 * k + 1) ^ 2 * (4 * (k + 1) + 1) := by ring
              omega
          _ = ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (4 * (k + 1) + 1) := by
              rw [hmul_step]; ring
          _ = (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (4 * (k + 1) + 1)) := by
              ring
      exact Nat.le_of_mul_le_mul_left hstep (by positivity)
  refine ⟨C, hlin, hw_pos, hdet0, happrox0, fun A ⟨c, hc_pos, hbound⟩ ↦ ?_⟩
  let t : ℕ := max 1 (Nat.ceil (5 * (|A| + c) ^ 2 + 2))
  have ht1 : 1 ≤ t := le_max_left 1 _
  have ht_ge : 5 * (|A| + c) ^ 2 + 2 ≤ (t : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hbt := hbound t ht1
  have hexp : (t : ℝ) ^ (-((2 : ℝ) / 2 + 1)) = ((t : ℝ) ^ 2)⁻¹ := by
    rw [show -((2 : ℝ) / 2 + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      Real.rpow_natCast]
  rw [hexp] at hbt
  have hfp_lt : framePotential C.unitary C.psi0 t < (|A| + c) / (t : ℝ) := by
    have htri : framePotential C.unitary C.psi0 t - |A| / (t : ℝ) ≤
        |framePotential C.unitary C.psi0 t - A / (t : ℝ)| := by
      have h1 : framePotential C.unitary C.psi0 t - A / (t : ℝ) ≤
          |framePotential C.unitary C.psi0 t - A / (t : ℝ)| := le_abs_self _
      have h2 : A / (t : ℝ) ≤ |A| / (t : ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self A) ht_pos.le
      linarith
    have hc_div : c * ((t : ℝ) ^ 2)⁻¹ ≤ c / (t : ℝ) := by
      rw [mul_comm, ← div_eq_inv_mul]
      have hsq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left hc_pos.le ht_pos hsq
    have hsum : (|A| + c) / (t : ℝ) = |A| / (t : ℝ) + c / (t : ℝ) := add_div _ _ _
    linarith
  have hfp_pos : 0 < framePotential C.unitary C.psi0 t := C.framePotential_pos t
  have hsq_lt : (framePotential C.unitary C.psi0 t) ^ 2 < ((|A| + c) / (t : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (framePotential C.unitary C.psi0 t), sq_nonneg ((|A| + c) / (t : ℝ))]
  have hsq_lb : (1 : ℝ) ≤ (framePotential C.unitary C.psi0 t) ^ 2 * (4 * (t : ℝ) + 1) := by
    have hch_real : (16 : ℝ) ^ t ≤ ((Nat.choose (2 * t) t : ℝ)) ^ 2 * (4 * (t : ℝ) + 1) := by
      exact_mod_cast hchoose_lb t
    have h16_eq : (16 : ℝ) ^ t = ((4 : ℝ) ^ t) ^ 2 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm 2 t, pow_mul]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
    have hch_div :
        (1 : ℝ) ≤ (((Nat.choose (2 * t) t : ℝ)) / (4 : ℝ) ^ t) ^ 2 * (4 * (t : ℝ) + 1) := by
      rw [div_pow, ← h16_eq]
      have hdiv :=
        (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (16 : ℝ) ^ t)).mpr hch_real
      rw [div_self (by positivity)] at hdiv
      calc
        (1 : ℝ) ≤ ((Nat.choose (2 * t) t : ℝ)) ^ 2 * (4 * (t : ℝ) + 1) / (16 : ℝ) ^ t := hdiv
        _ = ((Nat.choose (2 * t) t : ℝ)) ^ 2 / (16 : ℝ) ^ t * (4 * (t : ℝ) + 1) := by ring
    have hl := hlower_choose t
    have hmul_sq : (((Nat.choose (2 * t) t : ℝ)) / (4 : ℝ) ^ t) ^ 2 ≤
        (framePotential C.unitary C.psi0 t) ^ 2 := by
      have hnn : 0 ≤ (Nat.choose (2 * t) t : ℝ) / (4 : ℝ) ^ t := by positivity
      nlinarith
    have h4t_nn : (0 : ℝ) ≤ 4 * (t : ℝ) + 1 := by positivity
    exact hch_div.trans (mul_le_mul_of_nonneg_right hmul_sq h4t_nn)
  have h4t_pos : (0 : ℝ) < 4 * (t : ℝ) + 1 := by positivity
  have hcomb : (1 : ℝ) < ((|A| + c) / (t : ℝ)) ^ 2 * (4 * (t : ℝ) + 1) :=
    lt_of_le_of_lt hsq_lb (mul_lt_mul_of_pos_right hsq_lt h4t_pos)
  have ht2_lt : (t : ℝ) ^ 2 < (|A| + c) ^ 2 * (4 * (t : ℝ) + 1) := by
    have hmul := (mul_lt_mul_iff_of_pos_left (by positivity : (0 : ℝ) < (t : ℝ) ^ 2)).mpr hcomb
    have hr : (t : ℝ) ^ 2 * (((|A| + c) / (t : ℝ)) ^ 2 * (4 * (t : ℝ) + 1)) =
        (|A| + c) ^ 2 * (4 * (t : ℝ) + 1) := by
      field_simp [ht_pos.ne']
    linarith
  have h4t_le : 4 * (t : ℝ) + 1 ≤ 5 * (t : ℝ) := by linarith
  have hnn_ac : 0 ≤ (|A| + c) ^ 2 := sq_nonneg _
  have hbound2 : (|A| + c) ^ 2 * (4 * (t : ℝ) + 1) ≤ (|A| + c) ^ 2 * (5 * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left h4t_le hnn_ac
  have ht2_lt2 : (t : ℝ) ^ 2 < 5 * (|A| + c) ^ 2 * (t : ℝ) := by linarith
  nlinarith

end Papers.arxiv_2404_19727
