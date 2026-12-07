module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.ToricCode
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.NoncommProd

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projectors, Logical Operators, and Topological Basis of the 2D Toric Code

This module formalizes the commuting projector ground-state construction (Equations (2)–(4)), the
spectral equivalence between $H$ and the stabilizer conditions, the logical operator algebra
$(X_v, X_h, Z_v, Z_h)$, and the action and orthogonality of the four logical basis states
$|00\rangle, |01\rangle, |10\rangle, |11\rangle$ of Section 2 and Appendix D (Figures 1 & 20)
of Penghua Chen, Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric
code by a restricted Boltzmann machine* (`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `toricGroundProjector`, `toricGroundProjector_isToricGroundState`,
  `toricGroundProjector_eq_self_of_isToricGroundState`: commuting stabilizer projector product
  $\prod_v \frac{1 + A_v}{2} \prod_f \frac{1 + B_f}{2}$ (Equation (4)).
- `toricHamiltonian_eq_iff_isToricGroundState`: exact spectral equivalence between minimal
  Hamiltonian energy $-2 L_x L_y$ and the simultaneous stabilizer conditions.
- `logicalZh_comp_logicalXv_anticomm`, `logicalZv_logicalXh_anticomm`, and commutation theorems:
  logical Pauli algebra for $(Z_h, X_v)$ and $(Z_v, X_h)$ and commutation with $A_v, B_f$.
- `logicalXv_groundBasis00`, `logicalXh_groundBasis00`, `logicalXh_groundBasis01`,
  `logicalXv_groundBasis10`, `logicalZ_groundBasis_eigenvalues`, `groundBasis_pairwise_orthogonal`:
  action of logical operators and orthogonality of $|00\rangle, |01\rangle, |10\rangle, |11\rangle$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma one_ne_zero_of_two_le' {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congr_arg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private lemma bitSpin_not_bool (b : Bool) : bitSpin (!b) = -bitSpin b := by
  cases b <;> simp

/-! ### Section 1: Commuting Projectors and Spectral Equivalence (Equations (2)–(4)) -/

/-- Vertex projectors $\frac{1 + A_v}{2}$ mutually commute. -/
theorem vertexProjector_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (v₁ v₂ : Fin Lx × Fin Ly) :
    Commute (vertexProjector Lx Ly v₁) (vertexProjector Lx Ly v₂) := by
  change vertexProjector Lx Ly v₁ ∘ₗ vertexProjector Lx Ly v₂ =
    vertexProjector Lx Ly v₂ ∘ₗ vertexProjector Lx Ly v₁
  ext ψ S
  have hc := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp S)
    (LinearMap.congr_fun (vertexOp_comm v₁ v₂) ψ)
  simp only [vertexProjector_def, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, vertexOp_apply] at hc ⊢
  rw [hc]
  ring

/-- Face projectors $\frac{1 + B_f}{2}$ mutually commute. -/
theorem faceProjector_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (f₁ f₂ : Fin Lx × Fin Ly) :
    Commute (faceProjector Lx Ly f₁) (faceProjector Lx Ly f₂) := by
  change faceProjector Lx Ly f₁ ∘ₗ faceProjector Lx Ly f₂ =
    faceProjector Lx Ly f₂ ∘ₗ faceProjector Lx Ly f₁
  ext ψ S
  simp only [faceProjector_def, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, faceOp_apply]
  ring

/-- Vertex and face projectors commute when $L_x, L_y \ge 2$. -/
theorem vertexProjector_faceProjector_comm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v f : Fin Lx × Fin Ly) :
    Commute (vertexProjector Lx Ly v) (faceProjector Lx Ly f) := by
  change vertexProjector Lx Ly v ∘ₗ faceProjector Lx Ly f =
    faceProjector Lx Ly f ∘ₗ vertexProjector Lx Ly v
  ext ψ S
  have hc := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦ ϕ.ofLp S)
    (LinearMap.congr_fun (vertexOp_faceOp_comm hLx hLy v f) ψ)
  simp only [vertexProjector_def, faceProjector_def, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hc ⊢
  rw [hc]
  ring

private lemma vertexProjector_pairwiseComm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    ((Finset.univ : Finset (Fin Lx × Fin Ly)) : Set (Fin Lx × Fin Ly)).Pairwise
      (Function.onFun Commute (vertexProjector Lx Ly)) :=
  fun v₁ _ v₂ _ _ ↦ vertexProjector_comm Lx Ly v₁ v₂

private lemma faceProjector_pairwiseComm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    ((Finset.univ : Finset (Fin Lx × Fin Ly)) : Set (Fin Lx × Fin Ly)).Pairwise
      (Function.onFun Commute (faceProjector Lx Ly)) :=
  fun f₁ _ f₂ _ _ ↦ faceProjector_comm Lx Ly f₁ f₂

/-- Global ground-state projector
$\prod_{v \in V} \frac{1 + A_v}{2} \prod_{f \in F} \frac{1 + B_f}{2}$ (Equation (4)). -/
noncomputable def toricGroundProjector (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.End ℂ (QubitSpace (numQubits Lx Ly)) :=
  (Finset.univ.noncommProd (vertexProjector Lx Ly) (vertexProjector_pairwiseComm Lx Ly)) ∘ₗ
    (Finset.univ.noncommProd (faceProjector Lx Ly) (faceProjector_pairwiseComm Lx Ly))

/-- Applying `toricGroundProjector` to any state yields an exact toric code ground state
(Equation (4)). -/
theorem toricGroundProjector_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (ϕ : QubitSpace (numQubits Lx Ly)) :
    IsToricGroundState Lx Ly (toricGroundProjector Lx Ly ϕ) := by
  let PV := Finset.univ.noncommProd (vertexProjector Lx Ly) (vertexProjector_pairwiseComm Lx Ly)
  let PF := Finset.univ.noncommProd (faceProjector Lx Ly) (faceProjector_pairwiseComm Lx Ly)
  have hv_all : ∀ v : Fin Lx × Fin Ly, vertexOp v ∘ₗ PV = PV := by
    intro v
    have hsplit : PV = vertexProjector Lx Ly v *
        (Finset.univ.erase v).noncommProd (vertexProjector Lx Ly)
          ((vertexProjector_pairwiseComm Lx Ly).mono
            (Finset.coe_subset.mpr (Finset.erase_subset v _))) := by
      have h1 := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ v)
        (vertexProjector Lx Ly) (vertexProjector_pairwiseComm Lx Ly)
      have hc : Commute (vertexProjector Lx Ly v)
          ((Finset.univ.erase v).noncommProd (vertexProjector Lx Ly)
            ((vertexProjector_pairwiseComm Lx Ly).mono
              (Finset.coe_subset.mpr (Finset.erase_subset v _)))) :=
        Finset.noncommProd_commute _ _ _ _ fun u _ ↦ vertexProjector_comm Lx Ly v u
      exact h1.symm.trans hc.eq.symm
    change vertexOp v * PV = PV
    rw [hsplit, ← mul_assoc, show vertexOp v * vertexProjector Lx Ly v =
      vertexProjector Lx Ly v from vertexOp_vertexProjector Lx Ly v]
  have hf_all : ∀ f : Fin Lx × Fin Ly, faceOp f ∘ₗ PF = PF := by
    intro f
    have hsplit : PF = faceProjector Lx Ly f *
        (Finset.univ.erase f).noncommProd (faceProjector Lx Ly)
          ((faceProjector_pairwiseComm Lx Ly).mono
            (Finset.coe_subset.mpr (Finset.erase_subset f _))) := by
      have h1 := Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ f)
        (faceProjector Lx Ly) (faceProjector_pairwiseComm Lx Ly)
      have hc : Commute (faceProjector Lx Ly f)
          ((Finset.univ.erase f).noncommProd (faceProjector Lx Ly)
            ((faceProjector_pairwiseComm Lx Ly).mono
              (Finset.coe_subset.mpr (Finset.erase_subset f _)))) :=
        Finset.noncommProd_commute _ _ _ _ fun g _ ↦ faceProjector_comm Lx Ly f g
      exact h1.symm.trans hc.eq.symm
    change faceOp f * PF = PF
    rw [hsplit, ← mul_assoc, show faceOp f * faceProjector Lx Ly f =
      faceProjector Lx Ly f from faceOp_faceProjector Lx Ly f]
  rw [isToricGroundState_iff]
  refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
  · change (vertexOp v ∘ₗ (PV ∘ₗ PF)) ϕ = (PV ∘ₗ PF) ϕ
    have hcomp : vertexOp v ∘ₗ (PV ∘ₗ PF) = (vertexOp v ∘ₗ PV) ∘ₗ PF := by ext x S; rfl
    rw [hcomp, hv_all v]
  · change (faceOp f ∘ₗ (PV ∘ₗ PF)) ϕ = (PV ∘ₗ PF) ϕ
    have hcomm_v : ∀ v ∈ (Finset.univ : Finset (Fin Lx × Fin Ly)),
        Commute (faceOp f) (vertexProjector Lx Ly v) := by
      intro v _
      change faceOp f ∘ₗ vertexProjector Lx Ly v = vertexProjector Lx Ly v ∘ₗ faceOp f
      ext ψ S
      have hc := congr_arg (fun x : QubitSpace (numQubits Lx Ly) ↦ x.ofLp S)
        (LinearMap.congr_fun (vertexOp_faceOp_comm hLx hLy v f) ψ)
      simp only [vertexProjector_def, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq, map_add, map_smul,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, faceOp_apply] at hc ⊢
      rw [← hc]
    have hcomm_PV : Commute (faceOp f) PV :=
      Finset.noncommProd_commute Finset.univ (vertexProjector Lx Ly) _ (faceOp f) hcomm_v
    have hcomp : faceOp f ∘ₗ (PV ∘ₗ PF) = PV ∘ₗ (faceOp f ∘ₗ PF) := by
      change faceOp f * (PV * PF) = PV * (faceOp f * PF)
      rw [← mul_assoc, hcomm_PV.eq, mul_assoc]
    rw [hcomp, hf_all f]

/-- Every toric code ground state is fixed by `toricGroundProjector`. -/
theorem toricGroundProjector_eq_self_of_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    {ψ : QubitSpace (numQubits Lx Ly)} (hψ : IsToricGroundState Lx Ly ψ) :
    toricGroundProjector Lx Ly ψ = ψ := by
  rcases (isToricGroundState_iff Lx Ly).mp hψ with ⟨hv, hf⟩
  have hvp : ∀ v, vertexProjector Lx Ly v ψ = ψ := fun v ↦ by
    ext S
    simp only [vertexProjector_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe,
      id_eq, hv v, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hfp : ∀ f, faceProjector Lx Ly f ψ = ψ := fun f ↦ by
    ext S
    simp only [faceProjector_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_coe,
      id_eq, hf f, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hfix : ∀ (P : Fin Lx × Fin Ly → Module.End ℂ (QubitSpace (numQubits Lx Ly)))
      (s : Finset (Fin Lx × Fin Ly))
      (comm : (s : Set (Fin Lx × Fin Ly)).Pairwise (Function.onFun Commute P)),
      (∀ a ∈ s, P a ψ = ψ) → s.noncommProd P comm ψ = ψ := by
    intro P s comm hP
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      change P a (t.noncommProd P
        (comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))) ψ) = ψ
      rw [ih _ (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)), hP a (Finset.mem_insert_self a t)]
  change Finset.univ.noncommProd (vertexProjector Lx Ly) (vertexProjector_pairwiseComm Lx Ly)
      (Finset.univ.noncommProd (faceProjector Lx Ly) (faceProjector_pairwiseComm Lx Ly) ψ) = ψ
  rw [hfix (faceProjector Lx Ly) Finset.univ _ (fun f _ ↦ hfp f)]
  exact hfix (vertexProjector Lx Ly) Finset.univ _ (fun v _ ↦ hvp v)

private lemma norm_vertexOp_sq {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly)
    (ψ : QubitSpace (numQubits Lx Ly)) :
    ‖vertexOp v ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [vertexOp_apply]
  let ev : SpinConfig Lx Ly ≃ SpinConfig Lx Ly :=
    { toFun := vertexFlip v
      invFun := vertexFlip v
      left_inv := vertexFlip_vertexFlip v
      right_inv := vertexFlip_vertexFlip v }
  exact ev.sum_comp (fun S ↦ ‖ψ.ofLp S‖ ^ 2)

private lemma norm_faceOp_sq {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly)
    (ψ : QubitSpace (numQubits Lx Ly)) :
    ‖faceOp f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [faceOp_apply, faceFluxC_def, norm_mul, Complex.norm_real]
  have h1 : |faceFlux f S| = 1 := by
    have hsq : faceFlux f S * faceFlux f S = 1 := faceFlux_mul_self f S
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]
  rw [Real.norm_eq_abs, h1, one_mul]

/-- **Spectral Equivalence (Section 2)**: a state $\psi$ has minimal toric code energy
$H \psi = -2 L_x L_y \psi$ if and only if $A_v \psi = \psi$ for all $v$ and $B_f \psi = \psi$ for
all $f$. -/
theorem toricHamiltonian_eq_iff_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (ψ : QubitSpace (numQubits Lx Ly)) :
    toricHamiltonian Lx Ly ψ = -((numQubits Lx Ly : ℂ)) • ψ ↔ IsToricGroundState Lx Ly ψ := by
  refine ⟨fun hH ↦ ?_, toricHamiltonian_eq_of_isToricGroundState Lx Ly⟩
  have hsum :
      (∑ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2) +
        (∑ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2) = 0 := by
    have hv_id : (∑ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2) =
        2 * (Lx * Ly : ℝ) * ‖ψ‖ ^ 2 -
          2 * ∑ v : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (vertexOp v ψ) ψ) := by
      simp_rw [@norm_sub_sq ℂ, norm_vertexOp_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_mul]
      ring
    have hf_id : (∑ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2) =
        2 * (Lx * Ly : ℝ) * ‖ψ‖ ^ 2 -
          2 * ∑ f : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (faceOp f ψ) ψ) := by
      simp_rw [@norm_sub_sq ℂ, norm_faceOp_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_mul]
      ring
    have hinner :
        -(∑ v : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (vertexOp v ψ) ψ)) -
          (∑ f : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (faceOp f ψ) ψ)) =
        -((numQubits Lx Ly : ℝ) * ‖ψ‖ ^ 2) := by
      have hH_inn := congr_arg (fun ϕ : QubitSpace (numQubits Lx Ly) ↦
        RCLike.re (@inner ℂ _ _ ϕ ψ)) hH
      have hH_expand :
          RCLike.re (@inner ℂ _ _ (toricHamiltonian Lx Ly ψ) ψ) =
            -(∑ v : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (vertexOp v ψ) ψ)) -
              (∑ f : Fin Lx × Fin Ly, RCLike.re (@inner ℂ _ _ (faceOp f ψ) ψ)) := by
        simp only [toricHamiltonian_def, LinearMap.sub_apply, LinearMap.neg_apply,
          LinearMap.coe_sum, Finset.sum_apply, inner_sub_left, inner_neg_left, sum_inner, map_sub,
          map_neg, map_sum]
      have hR : RCLike.re (@inner ℂ _ _ (-((numQubits Lx Ly : ℂ)) • ψ) ψ) =
          -((numQubits Lx Ly : ℝ) * ‖ψ‖ ^ 2) := by
        rw [inner_smul_left]
        simp only [map_neg, Complex.conj_natCast, neg_mul, inner_self_eq_norm_sq_to_K,
          Complex.coe_algebraMap, RCLike.re_eq_complex_re]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [← hH_expand, hH_inn, hR]
    rw [hv_id, hf_id]
    have hq : (numQubits Lx Ly : ℝ) = (Lx * Ly : ℝ) + (Lx * Ly : ℝ) := by
      rw [numQubits_def]
      push_cast
      rfl
    rw [hq] at hinner
    linear_combination 2 * hinner
  have hv_zero : ∀ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2 = 0 := by
    have h1 : (∑ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2) = 0 := by
      have hnv : 0 ≤ ∑ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnf : 0 ≤ ∑ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    intro v
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h1 v (Finset.mem_univ v)
  have hf_zero : ∀ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2 = 0 := by
    have h1 : (∑ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2) = 0 := by
      have hnv : 0 ≤ ∑ v : Fin Lx × Fin Ly, ‖vertexOp v ψ - ψ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnf : 0 ≤ ∑ f : Fin Lx × Fin Ly, ‖faceOp f ψ - ψ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    intro f
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h1 f (Finset.mem_univ f)
  rw [isToricGroundState_iff]
  refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hv_zero v)))
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hf_zero f)))

/-! ### Section 2: Logical Operator Algebra and Stabilizer Commutation -/

/-- Logical bit-flip loops $X_v$ and $X_h$ commute: $X_v X_h = X_h X_v$. -/
theorem logicalXv_comp_logicalXh (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalXv Lx Ly ∘ₗ logicalXh Lx Ly = logicalXh Lx Ly ∘ₗ logicalXv Lx Ly := by
  ext ψ S
  simp [flipEdges_comm]

/-- Logical phase loops $Z_h$ and $Z_v$ commute: $Z_h Z_v = Z_v Z_h$. -/
theorem logicalZh_comp_logicalZv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalZh Lx Ly ∘ₗ logicalZv Lx Ly = logicalZv Lx Ly ∘ₗ logicalZh Lx Ly := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, logicalZh_apply, logicalZv_apply]
  ring

/-- Logical $Z_h$ and $X_h$ act on disjoint edge sets and therefore commute: $Z_h X_h = X_h Z_h$.
-/
theorem logicalZh_comp_logicalXh (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalZh Lx Ly ∘ₗ logicalXh Lx Ly = logicalXh Lx Ly ∘ₗ logicalZh Lx Ly := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, logicalZh_apply, logicalXh_apply]
  have hprod : (∏ e ∈ loopEh Lx Ly, spinAt (flipEdges (dualLoopXh Lx Ly) S) e) =
      ∏ e ∈ loopEh Lx Ly, spinAt S e := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [loopEh_def, Finset.mem_image] at he
    rcases he with ⟨x, _, rfl⟩
    rw [spinAt_def, spinAt_def, flipEdges_apply, dualLoopXh_def]
    simp [horizEdge_def, vertEdge_def]
  rw [hprod]

/-- Logical $Z_v$ and $X_v$ act on disjoint edge sets and therefore commute: $Z_v X_v = X_v Z_v$.
-/
theorem logicalZv_comp_logicalXv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalZv Lx Ly ∘ₗ logicalXv Lx Ly = logicalXv Lx Ly ∘ₗ logicalZv Lx Ly := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, logicalZv_apply, logicalXv_apply]
  have hprod : (∏ e ∈ loopEv Lx Ly, spinAt (flipEdges (dualLoopXv Lx Ly) S) e) =
      ∏ e ∈ loopEv Lx Ly, spinAt S e := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [loopEv_def, Finset.mem_image] at he
    rcases he with ⟨y, _, rfl⟩
    rw [spinAt_def, spinAt_def, flipEdges_apply, dualLoopXv_def]
    simp [horizEdge_def, vertEdge_def]
  rw [hprod]

/-- **Logical Anticommutation $Z_h X_v = -X_v Z_h$ (Section 2)**: $E_h$ and $\tilde{E}_v$ intersect
at the single horizontal edge $(0, 0)$. -/
theorem logicalZh_comp_logicalXv_anticomm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalZh Lx Ly ∘ₗ logicalXv Lx Ly = -(logicalXv Lx Ly ∘ₗ logicalZh Lx Ly) := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, PiLp.neg_apply,
    logicalZh_apply, logicalXv_apply]
  rw [loopEh_def, Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h),
    Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h)]
  have hterm (x : Fin Lx) : spinAt (flipEdges (dualLoopXv Lx Ly) S) (horizEdge x 0) =
      (if x = 0 then (-1 : ℝ) else 1) * spinAt S (horizEdge x 0) := by
    rw [spinAt_def, spinAt_def, flipEdges_apply, dualLoopXv_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, horizEdge_def, Sum.inl.injEq,
      Prod.mk.injEq, exists_eq_right]
    by_cases hx : x = 0
    · subst hx; simp [bitSpin_not_bool]
    · split_ifs with h0
      · exact absurd h0.symm hx
      · ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have h0 : (∏ x : Fin Lx, if x = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite_eq']
    simp
  rw [h0]
  simp only [neg_one_mul, Complex.ofReal_neg]
  ring

/-- **Logical Anticommutation $Z_v X_h = -X_h Z_v$ (Section 2)**: $E_v$ and $\tilde{E}_h$ intersect
at the single vertical edge $(-1, 0)$. -/
theorem logicalZv_comp_logicalXh_anticomm (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalZv Lx Ly ∘ₗ logicalXh Lx Ly = -(logicalXh Lx Ly ∘ₗ logicalZv Lx Ly) := by
  ext ψ S
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, PiLp.neg_apply,
    logicalZv_apply, logicalXh_apply]
  rw [loopEv_def, Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h),
    Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h)]
  have hterm (y : Fin Ly) : spinAt (flipEdges (dualLoopXh Lx Ly) S) (vertEdge (-1) y) =
      (if y = 0 then (-1 : ℝ) else 1) * spinAt S (vertEdge (-1) y) := by
    rw [spinAt_def, spinAt_def, flipEdges_apply, dualLoopXh_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, vertEdge_def, Sum.inr.injEq,
      Prod.mk.injEq, true_and, exists_eq_left]
    by_cases hy : y = 0
    · subst hy; simp [bitSpin_not_bool]
    · split_ifs with h0
      · exact absurd h0.symm hy
      · ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have h0 : (∏ y : Fin Ly, if y = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite_eq']
    simp
  rw [h0]
  simp only [neg_one_mul, Complex.ofReal_neg]
  ring

private lemma prod_loopEh_vertexFlip {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    (∏ e ∈ loopEh Lx Ly, spinAt (vertexFlip v S) e) =
      ∏ e ∈ loopEh Lx Ly, spinAt S e := by
  rw [loopEh_def, Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h),
    Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h)]
  have hterm (x : Fin Lx) : spinAt (vertexFlip v S) (horizEdge x 0) =
      (if v.2 = 0 ∧ (x = v.1 ∨ x = v.1 - 1) then (-1 : ℝ) else 1) *
        spinAt S (horizEdge x 0) := by
    rw [vertexFlip_def, spinAt_flipEdges]
    by_cases hmem : horizEdge x 0 ∈ vertexEdges v
    · have hmem' := hmem
      rw [mem_vertexEdges_iff] at hmem'
      simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
        horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, false_or,
        or_false] at hmem'
      have hc : v.2 = 0 ∧ (x = v.1 ∨ x = v.1 - 1) := by
        rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h2.symm, by simp [h1]⟩
      simp only [hmem, hc, and_self, ↓reduceIte]
      ring
    · have hc : ¬(v.2 = 0 ∧ (x = v.1 ∨ x = v.1 - 1)) := by
        rintro ⟨hy, rfl | rfl⟩ <;> apply hmem <;> rw [mem_vertexEdges_iff]
        · exact Or.inl (by simp [hy])
        · exact Or.inr (Or.inr (Or.inl (by simp [hy])))
      simp only [hmem, hc, ↓reduceIte, one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  suffices hsign :
      (∏ x : Fin Lx, if v.2 = 0 ∧ (x = v.1 ∨ x = v.1 - 1) then (-1 : ℝ) else 1) = 1 by
    rw [hsign, one_mul]
  by_cases hy : v.2 = 0
  · simp only [hy, true_and, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun x : Fin Lx ↦ x = v.1 ∨ x = v.1 - 1) = {v.1, v.1 - 1} := by
      ext x; simp
    have hne : v.1 ≠ v.1 - 1 := fun h ↦ one_ne_zero_of_two_le' hLx (sub_eq_self.mp h.symm)
    rw [hfilt, Finset.card_pair hne]
    norm_num
  · simp [hy]

private lemma prod_loopEv_vertexFlip {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    (∏ e ∈ loopEv Lx Ly, spinAt (vertexFlip v S) e) =
      ∏ e ∈ loopEv Lx Ly, spinAt S e := by
  rw [loopEv_def, Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h),
    Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h)]
  have hterm (y : Fin Ly) : spinAt (vertexFlip v S) (vertEdge (-1) y) =
      (if v.1 = -1 ∧ (y = v.2 ∨ y = v.2 - 1) then (-1 : ℝ) else 1) *
        spinAt S (vertEdge (-1) y) := by
    rw [vertexFlip_def, spinAt_flipEdges]
    by_cases hmem : vertEdge (-1) y ∈ vertexEdges v
    · have hmem' := hmem
      rw [mem_vertexEdges_iff] at hmem'
      simp only [vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
        horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or] at hmem'
      have hc : v.1 = -1 ∧ (y = v.2 ∨ y = v.2 - 1) := by
        rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1.symm, by simp [h2]⟩
      simp only [hmem, hc, and_self, ↓reduceIte]
      ring
    · have hc : ¬(v.1 = -1 ∧ (y = v.2 ∨ y = v.2 - 1)) := by
        rintro ⟨hx, rfl | rfl⟩ <;> apply hmem <;> rw [mem_vertexEdges_iff]
        · exact Or.inr (Or.inr (Or.inr (by simp [hx])))
        · exact Or.inr (Or.inl (by simp [hx]))
      simp only [hmem, hc, ↓reduceIte, one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]
  suffices hsign :
      (∏ y : Fin Ly, if v.1 = -1 ∧ (y = v.2 ∨ y = v.2 - 1) then (-1 : ℝ) else 1) = 1 by
    rw [hsign, one_mul]
  by_cases hx : v.1 = -1
  · simp only [hx, true_and, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun y : Fin Ly ↦ y = v.2 ∨ y = v.2 - 1) = {v.2, v.2 - 1} := by
      ext y; simp
    have hne : v.2 ≠ v.2 - 1 := fun h ↦ one_ne_zero_of_two_le' hLy (sub_eq_self.mp h.symm)
    rw [hfilt, Finset.card_pair hne]
    norm_num
  · simp [hx]

/-- Every logical operator ($X_v, X_h, Z_v, Z_h$) commutes with every vertex stabilizer $A_v$ and
face stabilizer $B_f$ on any $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem logical_comm_stabilizers (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v f : Fin Lx × Fin Ly) :
    (vertexOp v ∘ₗ logicalXv Lx Ly = logicalXv Lx Ly ∘ₗ vertexOp v) ∧
    (vertexOp v ∘ₗ logicalXh Lx Ly = logicalXh Lx Ly ∘ₗ vertexOp v) ∧
    (faceOp f ∘ₗ logicalXv Lx Ly = logicalXv Lx Ly ∘ₗ faceOp f) ∧
    (faceOp f ∘ₗ logicalXh Lx Ly = logicalXh Lx Ly ∘ₗ faceOp f) ∧
    (vertexOp v ∘ₗ logicalZh Lx Ly = logicalZh Lx Ly ∘ₗ vertexOp v) ∧
    (vertexOp v ∘ₗ logicalZv Lx Ly = logicalZv Lx Ly ∘ₗ vertexOp v) ∧
    (faceOp f ∘ₗ logicalZh Lx Ly = logicalZh Lx Ly ∘ₗ faceOp f) ∧
    (faceOp f ∘ₗ logicalZv Lx Ly = logicalZv Lx Ly ∘ₗ faceOp f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ψ S; simp [vertexFlip_def, flipEdges_comm]
  · ext ψ S; simp [vertexFlip_def, flipEdges_comm]
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply, logicalXv_apply,
      faceFluxC_def, faceFlux_def, spinAt_def, flipEdges_apply, dualLoopXv_def,
      Finset.mem_image, Finset.mem_univ, true_and, faceEdge1_def, faceEdge2_def, faceEdge3_def,
      faceEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, exists_false, ↓reduceIte,
      Sum.inl.injEq, Prod.mk.injEq, exists_eq_right]
    by_cases hx : (0 : Fin Lx) = f.1 <;> simp [hx, bitSpin_not_bool]
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply, logicalXh_apply,
      faceFluxC_def, faceFlux_def, spinAt_def, flipEdges_apply, dualLoopXh_def,
      Finset.mem_image, Finset.mem_univ, true_and, faceEdge1_def, faceEdge2_def, faceEdge3_def,
      faceEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, exists_false, ↓reduceIte,
      Sum.inr.injEq, Prod.mk.injEq, exists_eq_left]
    by_cases hy : (0 : Fin Ly) = f.2 <;> simp [hy, bitSpin_not_bool]
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, vertexOp_apply, logicalZh_apply]
    rw [prod_loopEh_vertexFlip hLx]
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, vertexOp_apply, logicalZv_apply]
    rw [prod_loopEv_vertexFlip hLy]
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply, logicalZh_apply]
    ring
  · ext ψ S
    simp only [LinearMap.coe_comp, Function.comp_apply, faceOp_apply, logicalZv_apply]
    ring

/-! ### Section 3: Action on Logical Basis States and Mutual Orthogonality -/

private lemma flipEdges_flipVertices {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (E₀ : Finset (TorusEdge Lx Ly)) (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    flipEdges E₀ (flipVertices Lx Ly U S) = flipVertices Lx Ly U (flipEdges E₀ S) := by
  ext i
  rw [flipEdges_apply_idx, flipVertices_apply, flipVertices_apply, flipEdges_apply_idx]
  split_ifs <;> rfl

private lemma logicalX_orbitGroundState {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (E₀ : Finset (TorusEdge Lx Ly)) (S₀ : SpinConfig Lx Ly)
    (hstep : ∀ S, (∃ U, flipVertices Lx Ly U S₀ = flipEdges E₀ S) ↔
      (∃ U, flipVertices Lx Ly U (flipEdges E₀ S₀) = S)) :
    WithLp.toLp 2 (fun S ↦ (orbitGroundState Lx Ly S₀).ofLp (flipEdges E₀ S)) =
      orbitGroundState Lx Ly (flipEdges E₀ S₀) := by
  ext S
  rw [WithLp.ofLp_toLp, orbitGroundState_apply, orbitGroundState_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hstep S |>.mp h1))
  · exact False.elim (h1 (hstep S |>.mpr h2))
  · rfl

private lemma flipEdges_orbit_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (E₀ : Finset (TorusEdge Lx Ly)) (S₀ S : SpinConfig Lx Ly) :
    (∃ U, flipVertices Lx Ly U S₀ = flipEdges E₀ S) ↔
      (∃ U, flipVertices Lx Ly U (flipEdges E₀ S₀) = S) := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rw [← flipEdges_flipVertices, hU, flipEdges_flipEdges]
  · rintro ⟨U, hU⟩
    refine ⟨U, ?_⟩
    rw [← flipEdges_flipVertices] at hU
    rw [← hU, flipEdges_flipEdges]

/-- Logical operator $X_v$ maps $|00\rangle$ to $|01\rangle$ (Section 2 and Figure 20). -/
theorem logicalXv_groundBasis00 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalXv Lx Ly (groundBasis00 Lx Ly) = groundBasis01 Lx Ly := by
  ext S
  rw [logicalXv_apply, groundBasis00_def, groundBasis01_def, configS2_def]
  have h := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S)
    (logicalX_orbitGroundState (dualLoopXv Lx Ly) (configS1 Lx Ly)
      (flipEdges_orbit_iff (dualLoopXv Lx Ly) (configS1 Lx Ly)))
  simpa using h

/-- Logical operator $X_h$ maps $|00\rangle$ to $|10\rangle$ (Section 2 and Figure 20). -/
theorem logicalXh_groundBasis00 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalXh Lx Ly (groundBasis00 Lx Ly) = groundBasis10 Lx Ly := by
  ext S
  rw [logicalXh_apply, groundBasis00_def, groundBasis10_def, configS3_def]
  have h := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S)
    (logicalX_orbitGroundState (dualLoopXh Lx Ly) (configS1 Lx Ly)
      (flipEdges_orbit_iff (dualLoopXh Lx Ly) (configS1 Lx Ly)))
  simpa using h

/-- Logical operator $X_h$ maps $|01\rangle$ to $|11\rangle$ (Section 2 and Figure 20). -/
theorem logicalXh_groundBasis01 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalXh Lx Ly (groundBasis01 Lx Ly) = groundBasis11 Lx Ly := by
  ext S
  rw [logicalXh_apply, groundBasis01_def, groundBasis11_def, configS4_def]
  have h := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S)
    (logicalX_orbitGroundState (dualLoopXh Lx Ly) (configS2 Lx Ly)
      (flipEdges_orbit_iff (dualLoopXh Lx Ly) (configS2 Lx Ly)))
  simpa using h

/-- Logical operator $X_v$ maps $|10\rangle$ to $|11\rangle$ (Section 2 and Figure 20). -/
theorem logicalXv_groundBasis10 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    logicalXv Lx Ly (groundBasis10 Lx Ly) = groundBasis11 Lx Ly := by
  ext S
  rw [logicalXv_apply, groundBasis10_def, groundBasis11_def, configS4_def, configS3_def,
    configS2_def]
  have hcomm : flipEdges (dualLoopXv Lx Ly) (flipEdges (dualLoopXh Lx Ly) (configS1 Lx Ly)) =
      flipEdges (dualLoopXh Lx Ly) (flipEdges (dualLoopXv Lx Ly) (configS1 Lx Ly)) :=
    flipEdges_comm (dualLoopXv Lx Ly) (dualLoopXh Lx Ly) (configS1 Lx Ly)
  have h := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S)
    (logicalX_orbitGroundState (dualLoopXv Lx Ly) (flipEdges (dualLoopXh Lx Ly) (configS1 Lx Ly))
      (flipEdges_orbit_iff (dualLoopXv Lx Ly) _))
  simpa [hcomm] using h

lemma prod_loopEh_flipVertices {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    (∏ e ∈ loopEh Lx Ly, spinAt (flipVertices Lx Ly U S) e) =
      ∏ e ∈ loopEh Lx Ly, spinAt S e := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U' hv ih => rw [flipVertices_insert Lx Ly hv, prod_loopEh_vertexFlip hLx, ih]

lemma prod_loopEv_flipVertices {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    (∏ e ∈ loopEv Lx Ly, spinAt (flipVertices Lx Ly U S) e) =
      ∏ e ∈ loopEv Lx Ly, spinAt S e := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U' hv ih => rw [flipVertices_insert Lx Ly hv, prod_loopEv_vertexFlip hLy, ih]

/-- Every vertex-flip orbit state `orbitGroundState Lx Ly S₀` is an eigenstate of `logicalZh` with
eigenvalue $\prod_{e \in E_h} \sigma_e^z(S_0) \in \{\pm 1\}$. -/
theorem logicalZh_orbitGroundState {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx)
    (S₀ : SpinConfig Lx Ly) :
    logicalZh Lx Ly (orbitGroundState Lx Ly S₀) =
      ((∏ e ∈ loopEh Lx Ly, spinAt S₀ e : ℝ) : ℂ) • orbitGroundState Lx Ly S₀ := by
  ext S
  rw [logicalZh_apply, PiLp.smul_apply, smul_eq_mul, orbitGroundState_apply]
  split_ifs with h
  · rcases h with ⟨U, rfl⟩
    rw [prod_loopEh_flipVertices hLx]
  · simp

/-- Every vertex-flip orbit state `orbitGroundState Lx Ly S₀` is an eigenstate of `logicalZv` with
eigenvalue $\prod_{e \in E_v} \sigma_e^z(S_0) \in \{\pm 1\}$. -/
theorem logicalZv_orbitGroundState {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly)
    (S₀ : SpinConfig Lx Ly) :
    logicalZv Lx Ly (orbitGroundState Lx Ly S₀) =
      ((∏ e ∈ loopEv Lx Ly, spinAt S₀ e : ℝ) : ℂ) • orbitGroundState Lx Ly S₀ := by
  ext S
  rw [logicalZv_apply, PiLp.smul_apply, smul_eq_mul, orbitGroundState_apply]
  split_ifs with h
  · rcases h with ⟨U, rfl⟩
    rw [prod_loopEv_flipVertices hLy]
  · simp

lemma prod_loopEh_configS1 (Lx Ly : ℕ) [NeZero Ly] :
    (∏ e ∈ loopEh Lx Ly, spinAt (configS1 Lx Ly) e) = (-1 : ℝ) ^ Lx := by
  rw [loopEh_def, Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h)]
  simp [spinAt_def, configS1_apply]

lemma prod_loopEh_configS2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEh Lx Ly, spinAt (configS2 Lx Ly) e) = -((-1 : ℝ) ^ Lx) := by
  rw [loopEh_def, Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h)]
  have hterm (x : Fin Lx) : spinAt (configS2 Lx Ly) (horizEdge x 0) =
      (if x = 0 then (-1 : ℝ) else 1) * (-1) := by
    rw [spinAt_def, configS2_def, flipEdges_apply, dualLoopXv_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, horizEdge_def, Sum.inl.injEq,
      Prod.mk.injEq, exists_eq_right, configS1_apply, Bool.not_true]
    by_cases hx : x = 0 <;> simp [hx, eq_comm]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : (∏ x : Fin Lx, if x = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite_eq']
    simp
  rw [h0]
  ring

lemma prod_loopEh_configS3 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEh Lx Ly, spinAt (configS3 Lx Ly) e) = (-1 : ℝ) ^ Lx := by
  rw [loopEh_def, Finset.prod_image (fun x₁ _ x₂ _ h ↦ by simpa [horizEdge_def] using h)]
  simp [spinAt_def, configS3_def, flipEdges_apply, dualLoopXh_def, horizEdge_def, vertEdge_def,
    configS1_apply]

lemma prod_loopEh_configS4 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEh Lx Ly, spinAt (configS4 Lx Ly) e) = -((-1 : ℝ) ^ Lx) := by
  have h4 : ∀ e ∈ loopEh Lx Ly, spinAt (configS4 Lx Ly) e = spinAt (configS2 Lx Ly) e := by
    intro e he
    rw [loopEh_def, Finset.mem_image] at he
    rcases he with ⟨x, _, rfl⟩
    rw [spinAt_def, spinAt_def, configS4_def, flipEdges_apply, dualLoopXh_def]
    simp [horizEdge_def, vertEdge_def]
  rw [Finset.prod_congr rfl h4]
  exact prod_loopEh_configS2 Lx Ly

lemma prod_loopEv_configS1 (Lx Ly : ℕ) [NeZero Lx] :
    (∏ e ∈ loopEv Lx Ly, spinAt (configS1 Lx Ly) e) = (-1 : ℝ) ^ Ly := by
  rw [loopEv_def, Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h)]
  simp [spinAt_def, configS1_apply]

lemma prod_loopEv_configS2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEv Lx Ly, spinAt (configS2 Lx Ly) e) = (-1 : ℝ) ^ Ly := by
  rw [loopEv_def, Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h)]
  simp [spinAt_def, configS2_def, flipEdges_apply, dualLoopXv_def, horizEdge_def, vertEdge_def,
    configS1_apply]

lemma prod_loopEv_configS3 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEv Lx Ly, spinAt (configS3 Lx Ly) e) = -((-1 : ℝ) ^ Ly) := by
  rw [loopEv_def, Finset.prod_image (fun y₁ _ y₂ _ h ↦ by simpa [vertEdge_def] using h)]
  have hterm (y : Fin Ly) : spinAt (configS3 Lx Ly) (vertEdge (-1) y) =
      (if y = 0 then (-1 : ℝ) else 1) * (-1) := by
    rw [spinAt_def, configS3_def, flipEdges_apply, dualLoopXh_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, vertEdge_def, Sum.inr.injEq,
      Prod.mk.injEq, true_and, exists_eq_left, configS1_apply, Bool.not_true]
    by_cases hy : y = 0 <;> simp [hy, eq_comm]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : (∏ y : Fin Ly, if y = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite_eq']
    simp
  rw [h0]
  ring

lemma prod_loopEv_configS4 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∏ e ∈ loopEv Lx Ly, spinAt (configS4 Lx Ly) e) = -((-1 : ℝ) ^ Ly) := by
  have h4 : ∀ e ∈ loopEv Lx Ly, spinAt (configS4 Lx Ly) e = spinAt (configS3 Lx Ly) e := by
    intro e he
    rw [loopEv_def, Finset.mem_image] at he
    rcases he with ⟨y, _, rfl⟩
    rw [spinAt_def, spinAt_def, configS4_def, configS3_def, configS2_def,
      flipEdges_apply, flipEdges_apply, flipEdges_apply, dualLoopXv_def]
    simp [horizEdge_def, vertEdge_def]
  rw [Finset.prod_congr rfl h4]
  exact prod_loopEv_configS3 Lx Ly

/-- Eigenvalues of `logicalZh` and `logicalZv` on $|00\rangle, |01\rangle, |10\rangle, |11\rangle$,
distinguishing all four logical sectors (Section 2). -/
theorem logicalZ_groundBasis_eigenvalues (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    logicalZh Lx Ly (groundBasis00 Lx Ly) = ((-1 : ℂ) ^ Lx) • groundBasis00 Lx Ly ∧
    logicalZv Lx Ly (groundBasis00 Lx Ly) = ((-1 : ℂ) ^ Ly) • groundBasis00 Lx Ly ∧
    logicalZh Lx Ly (groundBasis01 Lx Ly) = (-((-1 : ℂ) ^ Lx)) • groundBasis01 Lx Ly ∧
    logicalZv Lx Ly (groundBasis01 Lx Ly) = ((-1 : ℂ) ^ Ly) • groundBasis01 Lx Ly ∧
    logicalZh Lx Ly (groundBasis10 Lx Ly) = ((-1 : ℂ) ^ Lx) • groundBasis10 Lx Ly ∧
    logicalZv Lx Ly (groundBasis10 Lx Ly) = (-((-1 : ℂ) ^ Ly)) • groundBasis10 Lx Ly ∧
    logicalZh Lx Ly (groundBasis11 Lx Ly) = (-((-1 : ℂ) ^ Lx)) • groundBasis11 Lx Ly ∧
    logicalZv Lx Ly (groundBasis11 Lx Ly) = (-((-1 : ℂ) ^ Ly)) • groundBasis11 Lx Ly := by
  rw [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prod_loopEh_configS1] using logicalZh_orbitGroundState hLx (configS1 Lx Ly)
  · simpa [prod_loopEv_configS1] using logicalZv_orbitGroundState hLy (configS1 Lx Ly)
  · simpa [prod_loopEh_configS2] using logicalZh_orbitGroundState hLx (configS2 Lx Ly)
  · simpa [prod_loopEv_configS2] using logicalZv_orbitGroundState hLy (configS2 Lx Ly)
  · simpa [prod_loopEh_configS3] using logicalZh_orbitGroundState hLx (configS3 Lx Ly)
  · simpa [prod_loopEv_configS3] using logicalZv_orbitGroundState hLy (configS3 Lx Ly)
  · simpa [prod_loopEh_configS4] using logicalZh_orbitGroundState hLx (configS4 Lx Ly)
  · simpa [prod_loopEv_configS4] using logicalZv_orbitGroundState hLy (configS4 Lx Ly)

lemma orbit_disjoint_of_loopZ {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (S₀ S₁ : SpinConfig Lx Ly)
    (hne : (∏ e ∈ loopEh Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEh Lx Ly, spinAt S₁ e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEv Lx Ly, spinAt S₁ e)) :
    ∀ S : SpinConfig Lx Ly,
      (orbitGroundState Lx Ly S₀).ofLp S * (orbitGroundState Lx Ly S₁).ofLp S = 0 := by
  intro S
  rw [orbitGroundState_apply, orbitGroundState_apply]
  split_ifs with h0 h1
  · exfalso
    rcases h0 with ⟨U₀, rfl⟩
    rcases h1 with ⟨U₁, h1⟩
    rcases hne with hEh | hEv
    · apply hEh
      calc
        ∏ e ∈ loopEh Lx Ly, spinAt S₀ e
          = ∏ e ∈ loopEh Lx Ly, spinAt (flipVertices Lx Ly U₀ S₀) e :=
              (prod_loopEh_flipVertices hLx U₀ S₀).symm
        _ = ∏ e ∈ loopEh Lx Ly, spinAt (flipVertices Lx Ly U₁ S₁) e := by rw [h1]
        _ = ∏ e ∈ loopEh Lx Ly, spinAt S₁ e := prod_loopEh_flipVertices hLx U₁ S₁
    · apply hEv
      calc
        ∏ e ∈ loopEv Lx Ly, spinAt S₀ e
          = ∏ e ∈ loopEv Lx Ly, spinAt (flipVertices Lx Ly U₀ S₀) e :=
              (prod_loopEv_flipVertices hLy U₀ S₀).symm
        _ = ∏ e ∈ loopEv Lx Ly, spinAt (flipVertices Lx Ly U₁ S₁) e := by rw [h1]
        _ = ∏ e ∈ loopEv Lx Ly, spinAt S₁ e := prod_loopEv_flipVertices hLy U₁ S₁
  · ring
  · ring
  · ring

private lemma inner_orbitGroundState_eq_zero_of_disjoint {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (S₀ S₁ : SpinConfig Lx Ly)
    (hne : (∏ e ∈ loopEh Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEh Lx Ly, spinAt S₁ e) ∨
      (∏ e ∈ loopEv Lx Ly, spinAt S₀ e) ≠ (∏ e ∈ loopEv Lx Ly, spinAt S₁ e)) :
    @inner ℂ _ _ (orbitGroundState Lx Ly S₀) (orbitGroundState Lx Ly S₁) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hzero := orbit_disjoint_of_loopZ hLx hLy S₀ S₁ hne S
  simp only [RCLike.inner_apply, starRingEnd_apply]
  rw [orbitGroundState_apply, orbitGroundState_apply] at hzero ⊢
  split_ifs at hzero ⊢ <;> simp_all

/-- The four logical ground-state basis vectors $|00\rangle, |01\rangle, |10\rangle, |11\rangle$
are mutually orthogonal in `QubitSpace (numQubits Lx Ly)`. -/
theorem groundBasis_pairwise_orthogonal (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    @inner ℂ _ _ (groundBasis00 Lx Ly) (groundBasis01 Lx Ly) = 0 ∧
    @inner ℂ _ _ (groundBasis00 Lx Ly) (groundBasis10 Lx Ly) = 0 ∧
    @inner ℂ _ _ (groundBasis00 Lx Ly) (groundBasis11 Lx Ly) = 0 ∧
    @inner ℂ _ _ (groundBasis01 Lx Ly) (groundBasis10 Lx Ly) = 0 ∧
    @inner ℂ _ _ (groundBasis01 Lx Ly) (groundBasis11 Lx Ly) = 0 ∧
    @inner ℂ _ _ (groundBasis10 Lx Ly) (groundBasis11 Lx Ly) = 0 := by
  have hpowX : (-1 : ℝ) ^ Lx ≠ -((-1 : ℝ) ^ Lx) := by
    rcases neg_one_pow_eq_or ℝ Lx with h | h <;> rw [h] <;> norm_num
  have hpowY : (-1 : ℝ) ^ Ly ≠ -((-1 : ℝ) ^ Ly) := by
    rcases neg_one_pow_eq_or ℝ Ly with h | h <;> rw [h] <;> norm_num
  rw [groundBasis00_def, groundBasis01_def, groundBasis10_def, groundBasis11_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS2]; exact hpowX))
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inr (by rw [prod_loopEv_configS1, prod_loopEv_configS3]; exact hpowY))
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inl (by rw [prod_loopEh_configS1, prod_loopEh_configS4]; exact hpowX))
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inl (by rw [prod_loopEh_configS2, prod_loopEh_configS3]; exact hpowX.symm))
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inr (by rw [prod_loopEv_configS2, prod_loopEv_configS4]; exact hpowY))
  · exact inner_orbitGroundState_eq_zero_of_disjoint hLx hLy _ _
      (Or.inl (by rw [prod_loopEh_configS3, prod_loopEh_configS4]; exact hpowX))

end

end Papers.arxiv_2407_01451
