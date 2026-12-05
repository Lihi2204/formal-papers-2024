module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2405_06190.Defs
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Diagonal Special Unitary Torus and Symplectic Moment Map

This module formalizes the geometric and Hamiltonian framework in the introduction of §4 of
Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`, `main.tex:674-695`), under standard Lean axioms.

## Main declarations

* Diagonal special unitary torus: `diagSpecialUnitary`, `dsuContinuousMulEquivPiCircle`,
  `isTorus_diagSpecialUnitary`, `isMaximalTorus_diagSpecialUnitary`,
  `isEmbeddedLieSubgroup_diagSpecialUnitary`.
* Lie algebra identification: `dsuLieSubalgebra`, `dsuEmbeddedLieSubgroupData`,
  `dsuGroupLieAlgebraToMatrix`, `dsuGroupLieAlgebraToMatrix_mem_dsu`,
  `dsuGroupLieAlgebraToMatrix_bijective`.
* Symplectic form and Hamiltonian conjugation action: `matrixSymplecticForm`,
  `dsuConjDistribMulAction`, `dsu_conjugation_isEquivariantMomentMap`,
  `dsu_conjugation_fundamentalLinearMap_apply`, `dsu_linearActionMomentMap_apply`,
  `unbalancedEnergy_eq_norm_sq_diag_commutator`.

## Source correspondence

* §4 (`sec:graphs`, `main.tex:689-694`): $\mathrm{DSU}(d) \approx U(1)^{d-1}$ as the standard
  maximal torus of $\mathrm{SU}(d)$, Hamiltonian conjugation action of $\mathrm{DSU}(d)$ on
  $\mathbb{C}^{d \times d}$, moment map $\mu_\Delta(A) = \mathrm{diag}([A, A^\ast])$ via trace
  pairing with $\mathfrak{dsu}(d)$, and $B(A) = \|\mu_\Delta(A)\|_{\mathrm{F}}^2$.

## Formalization Notes

None in the §4 introduction.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped Topology

private lemma real_smul_conjTranspose {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

/-! ### Diagonal Special Unitary Torus $\mathrm{DSU}(d)$ -/

section DiagSpecialUnitary

/-- The diagonal special unitary subgroup $\mathrm{DSU}(d) = \mathrm{SU}(d) \cap \mathcal{D}_d$
inside $\mathrm{GL}_d(\mathbb{C})$. -/
def diagSpecialUnitary (d : ℕ) : Subgroup (GL (Fin d) ℂ) :=
  TauCeti.GLSpecialUnitary (Fin d) ℂ ⊓ TauCeti.diagonalTorus ℂ d

/-- Definitional expansion of `diagSpecialUnitary`. -/
theorem diagSpecialUnitary_def (d : ℕ) :
    diagSpecialUnitary d = TauCeti.GLSpecialUnitary (Fin d) ℂ ⊓ TauCeti.diagonalTorus ℂ d := by
  rfl

/-- Membership characterization for `diagSpecialUnitary`. -/
theorem mem_diagSpecialUnitary_iff {d : ℕ} {g : GL (Fin d) ℂ} :
    g ∈ diagSpecialUnitary d ↔
      (g : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.specialUnitaryGroup (Fin d) ℂ ∧
        (g : Matrix (Fin d) (Fin d) ℂ).IsDiag := by
  rw [diagSpecialUnitary_def, Subgroup.mem_inf,
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, TauCeti.mem_diagonalTorus_iff]

/-- `diagSpecialUnitary d` is contained in `TauCeti.GLSpecialUnitary (Fin d) ℂ`. -/
theorem diagSpecialUnitary_le_GLSpecialUnitary (d : ℕ) :
    diagSpecialUnitary d ≤ TauCeti.GLSpecialUnitary (Fin d) ℂ :=
  inf_le_left

/-- `diagSpecialUnitary d` is contained in `TauCeti.diagonalTorus ℂ d`. -/
theorem diagSpecialUnitary_le_diagonalTorus (d : ℕ) :
    diagSpecialUnitary d ≤ TauCeti.diagonalTorus ℂ d :=
  inf_le_right

private lemma isClosed_diagonalTorus (d : ℕ) :
    IsClosed (TauCeti.diagonalTorus ℂ d : Set (GL (Fin d) ℂ)) := by
  have hset : (TauCeti.diagonalTorus ℂ d : Set (GL (Fin d) ℂ)) =
      ⋂ (i : Fin d) (j : Fin d) (_ : i ≠ j),
        (fun g : GL (Fin d) ℂ ↦ (g : Matrix (Fin d) (Fin d) ℂ) i j) ⁻¹' {0} := by
    ext g
    simp [TauCeti.mem_diagonalTorus_iff, Matrix.IsDiag, Pairwise]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (Units.continuous_val.matrix_elem i j)

/-- `diagSpecialUnitary d` is a closed subgroup of `GL (Fin d) ℂ`. -/
theorem isClosed_diagSpecialUnitary (d : ℕ) :
    IsClosed ((diagSpecialUnitary d : Subgroup (GL (Fin d) ℂ)) : Set (GL (Fin d) ℂ)) :=
  (TauCeti.isClosed_GLSpecialUnitary (Fin d) ℂ).inter (isClosed_diagonalTorus d)

/-- Every diagonal entry of a matrix in `diagSpecialUnitary d` has norm `1`. -/
theorem norm_diag_eq_one_of_mem_dsu {d : ℕ} {g : diagSpecialUnitary d} (i : Fin d) :
    ‖((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i i‖ = 1 := by
  have hg := mem_diagSpecialUnitary_iff.mp g.2
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hg.1).1
  have hrow := congrFun (congrFun hu i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hrow
  have hsum : ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i i *
      star (((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i i) = 1 := by
    rw [← hrow, Finset.sum_eq_single i]
    · simp [star_apply]
    · intro k _ hki
      rw [hg.2 hki.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hns : Complex.normSq (((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i i) = 1 := by
    simpa [Complex.mul_conj] using congrArg Complex.re hsum
  rw [Complex.normSq_eq_norm_sq, sq_eq_one_iff] at hns
  exact hns.resolve_right (ne_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (norm_nonneg _)))

private def circleUnitsHom : Circle →* ℂˣ where
  toFun w := Units.mk0 (w : ℂ) (Circle.coe_ne_zero w)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

@[simp]
private lemma coe_circleUnitsHom (w : Circle) : (circleUnitsHom w : ℂ) = (w : ℂ) := rfl

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ j ∈ s, f j : Circle) : ℂ) = ∏ j ∈ s, (f j : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

/-- Diagonal coordinate map sending `z : Fin (d - 1) → Circle` to `Fin d → Circle` with unit
product. -/
def dsuDiagEntry (d : ℕ) (z : Fin (d - 1) → Circle) (i : Fin d) : Circle :=
  if h : (i : ℕ) < d - 1 then z ⟨i, h⟩ else (∏ j : Fin (d - 1), z j)⁻¹

private lemma dsuDiagEntry_of_lt {d : ℕ} (z : Fin (d - 1) → Circle) {i : Fin d}
    (h : (i : ℕ) < d - 1) : dsuDiagEntry d z i = z ⟨i, h⟩ := by
  dsimp only [dsuDiagEntry]
  split_ifs
  rfl

private lemma dsuDiagEntry_of_not_lt {d : ℕ} (z : Fin (d - 1) → Circle) {i : Fin d}
    (h : ¬ (i : ℕ) < d - 1) : dsuDiagEntry d z i = (∏ j : Fin (d - 1), z j)⁻¹ := by
  dsimp only [dsuDiagEntry]
  split_ifs
  rfl

private lemma dsuDiagEntry_prod_eq_one {d : ℕ} (z : Fin (d - 1) → Circle) :
    ∏ i : Fin d, (dsuDiagEntry d z i : ℂ) = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · let e := finCongr (Nat.sub_add_cancel hd)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
    have hhead : ∏ i : Fin (d - 1), (dsuDiagEntry d z (e i.castSucc) : ℂ) =
        ∏ i : Fin (d - 1), (z i : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [dsuDiagEntry_of_lt z (by simp [e, finCongr_apply, i.isLt])]
        rfl
    have hlast : (dsuDiagEntry d z (e (Fin.last (d - 1))) : ℂ) =
        (∏ j : Fin (d - 1), (z j : ℂ))⁻¹ := by
      rw [dsuDiagEntry_of_not_lt z (by simp [e, finCongr_apply]), Circle.coe_inv, circle_coe_prod]
    have hne : (∏ j : Fin (d - 1), (z j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Circle.coe_ne_zero _
    rw [hhead, hlast, mul_inv_cancel₀ hne]

private def dsuToPiCircle (d : ℕ) (g : diagSpecialUnitary d) (j : Fin (d - 1)) : Circle :=
  ⟨((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
      (Fin.castLE (Nat.sub_le d 1) j) (Fin.castLE (Nat.sub_le d 1) j),
    mem_sphere_zero_iff_norm.mpr (norm_diag_eq_one_of_mem_dsu _)⟩

@[simp]
private lemma coe_dsuToPiCircle {d : ℕ} (g : diagSpecialUnitary d) (j : Fin (d - 1)) :
    (dsuToPiCircle d g j : ℂ) =
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
        (Fin.castLE (Nat.sub_le d 1) j) (Fin.castLE (Nat.sub_le d 1) j) := rfl

/-- Explicit isomorphism of topological groups between `Fin (d - 1) → Circle` and
`diagSpecialUnitary d` ($\mathrm{DSU}(d) \simeq U(1)^{d-1}$). -/
def dsuContinuousMulEquivPiCircle (d : ℕ) :
    (Fin (d - 1) → Circle) ≃ₜ* diagSpecialUnitary d where
  toFun z :=
    ⟨TauCeti.diagGL fun i ↦ circleUnitsHom (dsuDiagEntry d z i), by
      rw [mem_diagSpecialUnitary_iff, TauCeti.diagGL_coe, Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨⟨?_, ?_⟩, Matrix.isDiag_diagonal _⟩
      · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
            coe_circleUnitsHom, RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
            mul_inv_cancel, Circle.coe_one]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      · rw [Matrix.det_diagonal]
        simpa only [coe_circleUnitsHom] using dsuDiagEntry_prod_eq_one z⟩
  invFun := dsuToPiCircle d
  left_inv z := by
    ext j : 1
    apply Subtype.ext
    rw [coe_dsuToPiCircle]
    change (((TauCeti.diagGL fun i ↦ circleUnitsHom (dsuDiagEntry d z i) : GL (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ)
        (Fin.castLE (Nat.sub_le d 1) j) (Fin.castLE (Nat.sub_le d 1) j)) = (z j : ℂ)
    rw [TauCeti.diagGL_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coe_circleUnitsHom,
      dsuDiagEntry_of_lt z j.isLt]
    rfl
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    have hg := mem_diagSpecialUnitary_iff.mp g.2
    let M : Matrix (Fin d) (Fin d) ℂ := (g : GL (Fin d) ℂ)
    change ((TauCeti.diagGL fun k ↦ circleUnitsHom (dsuDiagEntry d (dsuToPiCircle d g) k) :
        GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j = M i j
    by_cases hij : i = j
    · subst hij
      rw [TauCeti.diagGL_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coe_circleUnitsHom]
      by_cases hi : (i : ℕ) < d - 1
      · rw [dsuDiagEntry_of_lt _ hi, coe_dsuToPiCircle]
        rfl
      · let e := finCongr (Nat.sub_add_cancel (Fin.pos i))
        have hdet : ∏ m : Fin d, M m m = 1 := by
          have hdiag_eq : M = Matrix.diagonal M.diag := hg.2.diagonal_diag.symm
          have hdetM : M.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hg.1).2
          rw [hdiag_eq, Matrix.det_diagonal] at hdetM
          exact hdetM
        rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc] at hdet
        have hei : e (Fin.last (d - 1)) = i := Fin.ext (by
          simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last]; omega)
        rw [hei] at hdet
        rw [dsuDiagEntry_of_not_lt _ hi, Circle.coe_inv, circle_coe_prod]
        have hprod_eq : (∏ j : Fin (d - 1), (dsuToPiCircle d g j : ℂ)) =
            ∏ j : Fin (d - 1), M (e j.castSucc) (e j.castSucc) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [coe_dsuToPiCircle]
            have hj : Fin.castLE (Nat.sub_le d 1) j = e j.castSucc :=
              Fin.ext (by simp [e, finCongr_apply])
            rw [hj]
        rw [hprod_eq]
        exact (eq_inv_of_mul_eq_one_right hdet).symm
    · rw [TauCeti.diagGL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact (hg.2 hij).symm
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal,
      coe_circleUnitsHom]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hi : (i : ℕ) < d - 1
      · rw [dsuDiagEntry_of_lt _ hi, dsuDiagEntry_of_lt _ hi, dsuDiagEntry_of_lt _ hi,
          Pi.mul_apply, Circle.coe_mul]
      · rw [dsuDiagEntry_of_not_lt _ hi, dsuDiagEntry_of_not_lt _ hi,
          dsuDiagEntry_of_not_lt _ hi]
        have hprod : (∏ j : Fin (d - 1), (z₁ * z₂) j) =
            (∏ j : Fin (d - 1), z₁ j) * (∏ j : Fin (d - 1), z₂ j) := by
          simp only [Pi.mul_apply, Finset.prod_mul_distrib]
        rw [hprod, mul_inv, Circle.coe_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  continuous_toFun := by
    have hcont_entry (i : Fin d) :
        Continuous (fun z : Fin (d - 1) → Circle ↦ (dsuDiagEntry d z i : ℂ)) := by
      by_cases hi : (i : ℕ) < d - 1
      · have heq : (fun z : Fin (d - 1) → Circle ↦ (dsuDiagEntry d z i : ℂ)) =
            fun z ↦ (z ⟨i, hi⟩ : ℂ) := funext fun z ↦ by rw [dsuDiagEntry_of_lt z hi]
        rw [heq]
        exact continuous_subtype_val.comp (continuous_apply _)
      · have heq : (fun z : Fin (d - 1) → Circle ↦ (dsuDiagEntry d z i : ℂ)) =
            fun z ↦ (∏ j : Fin (d - 1), (z j : ℂ))⁻¹ := funext fun z ↦ by
          rw [dsuDiagEntry_of_not_lt z hi, Circle.coe_inv, circle_coe_prod]
        rw [heq]
        exact (continuous_finsetProd Finset.univ fun j _ ↦
          continuous_subtype_val.comp (continuous_apply j)).inv₀
          fun _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Circle.coe_ne_zero _
    have hcont_mat : Continuous (fun z : Fin (d - 1) → Circle ↦
        (TauCeti.diagGL (fun i ↦ circleUnitsHom (dsuDiagEntry d z i)) :
          Matrix (Fin d) (Fin d) ℂ)) := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [TauCeti.diagGL_apply, coe_circleUnitsHom]
      by_cases hij : i = j
      · subst hij
        simpa only [ite_true] using hcont_entry i
      · simpa only [hij, ite_false] using continuous_const
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hcont_mat, ?_⟩) _
    have hinv : Continuous (fun z : Fin (d - 1) → Circle ↦
        Matrix.diagonal fun i : Fin d ↦ ((dsuDiagEntry d z i : ℂ))⁻¹) := by
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        have heq_diag : (fun z : Fin (d - 1) → Circle ↦
            (Matrix.diagonal fun k : Fin d ↦ ((dsuDiagEntry d z k : ℂ))⁻¹) i i) =
            fun z ↦ ((dsuDiagEntry d z i : ℂ))⁻¹ := funext fun _ ↦ Matrix.diagonal_apply_eq _ _
        rw [heq_diag]
        exact Continuous.inv₀ (hcont_entry i) fun _ ↦ Circle.coe_ne_zero _
      · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const
    refine hinv.congr fun z ↦ ?_
    let uGL : GL (Fin d) ℂ := TauCeti.diagGL fun i ↦ circleUnitsHom (dsuDiagEntry d z i)
    let D : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun i : Fin d ↦ ((dsuDiagEntry d z i : ℂ))⁻¹
    have hmul : (uGL : Matrix (Fin d) (Fin d) ℂ) * D = 1 := by
      rw [TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, coe_circleUnitsHom,
          mul_inv_cancel₀ (Circle.coe_ne_zero _)]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    calc D = ((uGL⁻¹ * uGL : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * D := by simp
      _ = ((uGL⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
            ((uGL : Matrix (Fin d) (Fin d) ℂ) * D) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = ((uGL⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by rw [hmul, Matrix.mul_one]
  continuous_invFun := continuous_pi fun _ ↦ Continuous.subtype_mk
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _) _

/-- Diagonal evaluation of `dsuContinuousMulEquivPiCircle`. -/
@[simp]
theorem dsuContinuousMulEquivPiCircle_apply_diag {d : ℕ} (z : Fin (d - 1) → Circle)
    (i : Fin d) :
    (((dsuContinuousMulEquivPiCircle d z : diagSpecialUnitary d) : GL (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) i i =
      if h : (i : ℕ) < d - 1 then (z ⟨i, h⟩ : ℂ)
      else (∏ j : Fin (d - 1), (z j : ℂ))⁻¹ := by
  change (((TauCeti.diagGL fun k ↦ circleUnitsHom (dsuDiagEntry d z k) : GL (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) i i) = _
  rw [TauCeti.diagGL_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coe_circleUnitsHom]
  by_cases hi : (i : ℕ) < d - 1
  · rw [dsuDiagEntry_of_lt _ hi]
    split_ifs
    rfl
  · rw [dsuDiagEntry_of_not_lt _ hi, Circle.coe_inv, circle_coe_prod]
    split_ifs
    rfl

/-- `diagSpecialUnitary d` is a torus in `GL (Fin d) ℂ`. -/
theorem isTorus_diagSpecialUnitary (d : ℕ) : TauCeti.Lie.IsTorus (diagSpecialUnitary d) := by
  have h := (TauCeti.Lie.isTorus_top (G := Fin (d - 1) → Circle)).map
    ((diagSpecialUnitary d).subtype.comp (dsuContinuousMulEquivPiCircle d).toMonoidHom)
    (continuous_subtype_val.comp (dsuContinuousMulEquivPiCircle d).continuous)
  have hrange : (⊤ : Subgroup (Fin (d - 1) → Circle)).map
      ((diagSpecialUnitary d).subtype.comp (dsuContinuousMulEquivPiCircle d).toMonoidHom) =
      diagSpecialUnitary d := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_top, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Function.comp_apply, true_and]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (dsuContinuousMulEquivPiCircle d z).2, fun hg ↦
      ⟨(dsuContinuousMulEquivPiCircle d).symm ⟨g, hg⟩,
        congrArg Subtype.val ((dsuContinuousMulEquivPiCircle d).apply_symm_apply ⟨g, hg⟩)⟩⟩
  rwa [hrange] at h

/-- $\mathrm{DSU}(d)$ is a maximal torus of $\mathrm{SU}(d)$
(`TauCeti.GLSpecialUnitary (Fin d) ℂ`). -/
theorem isMaximalTorus_diagSpecialUnitary (d : ℕ) :
    TauCeti.Lie.IsMaximalTorus
      ((diagSpecialUnitary d).subgroupOf (TauCeti.GLSpecialUnitary (Fin d) ℂ)) := by
  rw [TauCeti.Lie.isMaximalTorus_iff]
  refine ⟨(isTorus_diagSpecialUnitary d).subgroupOf (diagSpecialUnitary_le_GLSpecialUnitary d),
    fun S hS hle g hg ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf, mem_diagSpecialUnitary_iff]
  refine ⟨TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.2, fun i j hij ↦ ?_⟩
  let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
  have huI_val : (uI : ℂ) = Complex.I := rfl
  have huI_inv : ((uI⁻¹ : ℂˣ) : ℂ) = -Complex.I := rfl
  let u : Fin d → ℂˣ := fun k ↦ if k = i then uI else if k = j then uI⁻¹ else 1
  have ht_mem : TauCeti.diagGL u ∈ diagSpecialUnitary d := by
    rw [mem_diagSpecialUnitary_iff, TauCeti.diagGL_coe, Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨⟨?_, ?_⟩, Matrix.isDiag_diagonal _⟩
    · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def]
        by_cases ha : a = i
        · simp [u, ha, huI_val]
        · by_cases hb : a = j
          · simp [u, hb, hij.symm, huI_inv]
          · simp [u, ha, hb]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    · rw [Matrix.det_diagonal]
      have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun k ↦ (u k : ℂ)) (Finset.mem_univ i)
      have h2 := Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k ↦ (u k : ℂ)) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (u k : ℂ) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [u, hki, hkj]
      rw [← h1, ← h2, hrest]
      simp [u, hij.symm, huI_val, huI_inv]
  let tSU : TauCeti.GLSpecialUnitary (Fin d) ℂ :=
    ⟨TauCeti.diagGL u, diagSpecialUnitary_le_GLSpecialUnitary d ht_mem⟩
  have hcomm : Commute ((TauCeti.diagGL u : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) :=
    congrArg (fun x : S ↦ ((x : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ).1)
      (hS.isMulCommutative.is_comm.comm ⟨tSU, hle (Subgroup.mem_subgroupOf.mpr ht_mem)⟩ ⟨g, hg⟩)
  have hij_eq := congrFun (congrFun hcomm.eq i) j
  rw [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij_eq
  simp only [u, ite_true, hij.symm, ite_false, huI_val, huI_inv] at hij_eq
  have hzero : (2 * Complex.I) * ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
    linear_combination hij_eq
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

end DiagSpecialUnitary

/-! ### Symplectic Form on $\mathbb{C}^{d \times d}$ and Conjugation Action -/

section SymplecticAndAction

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius RealInnerProductSpace

private lemma trace_conjTranspose_mul_self_im {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    (Uᴴ * U).trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

/-- Standard real symplectic form $\omega(U, W) = \mathrm{Re}\,\mathrm{tr}(W^{\mathrm{H}} (i U))$
on $\mathbb{C}^{d \times d}$. -/
def matrixSymplecticForm (d : ℕ) : TauCeti.SymplecticForm (Matrix (Fin d) (Fin d) ℂ) where
  toBilinForm :=
    LinearMap.mk₂ ℝ (fun U W ↦ (Wᴴ * (Complex.I • U)).trace.re)
      (fun _ _ _ ↦ by simp only [smul_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re])
      (fun r U W ↦ by
        simp only [Complex.real_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.mul_im]
        ring)
      (fun _ _ _ ↦ by
        simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re])
      (fun r U W ↦ by
        simp only [real_smul_conjTranspose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero])
  isAlt U := by
    change (Uᴴ * (Complex.I • U)).trace.re = 0
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, trace_conjTranspose_mul_self_im, sub_zero]
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := _) fun U ↦ by
      change (Uᴴ * (Complex.I • U)).trace.re = 0
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, trace_conjTranspose_mul_self_im,
        sub_zero]).nondegenerate_iff_separatingLeft.mpr ?_
    intro U hU
    have hself := hU (Complex.I • U)
    change ((Complex.I • U)ᴴ * (Complex.I • U)).trace.re = 0 at hself
    have hct : (Complex.I • U)ᴴ = (-Complex.I) • Uᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, smul_eq_mul]
    rw [hct, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at hself
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hself
    have hzero : ∀ i j : Fin d, ‖U j i‖ ^ 2 = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hself i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    ext i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero j i))

/-- Evaluation formula $\omega(U, W) = \mathrm{Re}\,\mathrm{tr}(W^{\mathrm{H}} (i U))$ for
`matrixSymplecticForm`. -/
@[simp]
theorem matrixSymplecticForm_apply {d : ℕ} (U W : Matrix (Fin d) (Fin d) ℂ) :
    matrixSymplecticForm d U W = (Wᴴ * (Complex.I • U)).trace.re := by
  rfl

/-- Frobenius inner-product expression $\omega(U, W) = \langle i U, W \rangle_{\mathbb{R}}$. -/
theorem matrixSymplecticForm_apply_eq_inner {d : ℕ} (U W : Matrix (Fin d) (Fin d) ℂ) :
    matrixSymplecticForm d U W = ⟪Complex.I • U, W⟫_ℝ := by
  rw [frobInner_eq_re_trace_conjTranspose_mul, matrixSymplecticForm_apply]

/-- Identification of `matrixSymplecticForm` with `TauCeti.stdSymplecticForm` on real and
imaginary parts. -/
theorem matrixSymplecticForm_eq_stdSymplecticForm {d : ℕ} (U W : Matrix (Fin d) (Fin d) ℂ) :
    matrixSymplecticForm d U W =
      TauCeti.stdSymplecticForm (U.map Complex.re, U.map Complex.im)
        (W.map Complex.re, W.map Complex.im) := by
  rw [matrixSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  dsimp only
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← Finset.sum_sub_distrib]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Conjugation action of `diagSpecialUnitary d` on `Matrix (Fin d) (Fin d) ℂ`, given by
$g \cdot A = g A g^{-1}$. -/
@[instance_reducible]
def dsuConjDistribMulAction (d : ℕ) :
    DistribMulAction (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) where
  smul g A := ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
    (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  one_smul A := by
    change ((1 : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((1⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = A
    simp
  mul_smul g₁ g₂ A := by
    change (((g₁ * g₂ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        ((((g₁ * g₂)⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      ((g₁ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        (((g₂ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
          (((g₂⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) *
        (((g₁⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc]
  smul_zero g := by
    change ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * 0 *
        (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 0
    simp
  smul_add g A B := by
    change ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (A + B) *
        (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) +
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * B *
        (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
    simp [Matrix.mul_add, Matrix.add_mul]

/-- Identity $B(A) = \|\mathrm{diag}([A, A^{\mathrm{H}}])\|_{\mathrm{F}}^2$ expressing
`unbalancedEnergy` as the squared Frobenius norm of $\mu_\Delta(A)$. -/
theorem unbalancedEnergy_eq_norm_sq_diag_commutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    unbalancedEnergy A = ‖Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag‖ ^ 2 :=
  unbalancedEnergy_def A

end SymplecticAndAction

/-! ### Embedded Lie Subgroup Structure and Hamiltonian Moment Map $\mu_\Delta$ -/

section MomentMap

open Manifold
open scoped ComplexConjugate ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance instT2SpaceGL (d : ℕ) : T2Space (Matrix (Fin d) (Fin d) ℂ)ˣ :=
  (𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)).t2Space_of_lieGroup ∞

private lemma isClosed_GLSpecialUnitary_linfty (d : ℕ) :
    IsClosed ((TauCeti.GLSpecialUnitary (Fin d) ℂ : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :
      Set (Matrix (Fin d) (Fin d) ℂ)ˣ) :=
  TauCeti.isClosed_GLSpecialUnitary (Fin d) ℂ

private lemma isClosed_diagonalTorus_linfty (d : ℕ) :
    IsClosed ((TauCeti.diagonalTorus ℂ d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :
      Set (Matrix (Fin d) (Fin d) ℂ)ˣ) := by
  have hset : ((TauCeti.diagonalTorus ℂ d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :
      Set (Matrix (Fin d) (Fin d) ℂ)ˣ) =
      ⋂ (i : Fin d) (j : Fin d) (_ : i ≠ j),
        (fun g : (Matrix (Fin d) (Fin d) ℂ)ˣ ↦ (g : Matrix (Fin d) (Fin d) ℂ) i j) ⁻¹' {0} := by
    ext g
    exact TauCeti.mem_diagonalTorus_iff.trans (by simp [Matrix.IsDiag, Pairwise])
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (Units.continuous_val.matrix_elem i j)

private lemma isClosed_diagSpecialUnitary_linfty (d : ℕ) :
    IsClosed ((diagSpecialUnitary d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :
      Set (Matrix (Fin d) (Fin d) ℂ)ˣ) := by
  rw [diagSpecialUnitary_def]
  exact (isClosed_GLSpecialUnitary_linfty d).inter (isClosed_diagonalTorus_linfty d)

/-- The Lie subalgebra of $\mathrm{GL}_d(\mathbb{C})$ corresponding to $\mathrm{DSU}(d)$. -/
def dsuLieSubalgebra (d : ℕ) :
    LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ)ˣ) :=
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
    (diagSpecialUnitary d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ)

local instance instFinDimDSULie (d : ℕ) : FiniteDimensional ℝ (dsuLieSubalgebra d).toSubmodule :=
  TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup _

local instance instCompleteDSULie (d : ℕ) : CompleteSpace (dsuLieSubalgebra d).toSubmodule :=
  FiniteDimensional.completeSpace ℝ _

/-- `diagSpecialUnitary d` is an embedded Lie subgroup of `GL (Fin d) ℂ`. -/
theorem isEmbeddedLieSubgroup_diagSpecialUnitary (d : ℕ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
      (diagSpecialUnitary d) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (isClosed_diagSpecialUnitary_linfty d)

/-- Canonical embedded-Lie-subgroup data for `diagSpecialUnitary d` inside `GL (Fin d) ℂ`. -/
def dsuEmbeddedLieSubgroupData (d : ℕ) :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
      (diagSpecialUnitary d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ)
      (dsuLieSubalgebra d).toSubmodule :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (isClosed_diagSpecialUnitary_linfty d)

/-- Local charted-space structure on `diagSpecialUnitary d` induced by its embedded Lie subgroup
atlas. -/
local instance instDSUChartedSpace (d : ℕ) :
    ChartedSpace (dsuLieSubalgebra d).toSubmodule (diagSpecialUnitary d) :=
  (dsuEmbeddedLieSubgroupData d).chartedSpace

local instance instDSULieGroup (d : ℕ) :
    LieGroup 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) ∞ (diagSpecialUnitary d) :=
  (dsuEmbeddedLieSubgroupData d).lieGroup

local instance instDSULieGroupMinSmooth (d : ℕ) :
    LieGroup 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (minSmoothness ℝ 3)
      (diagSpecialUnitary d) :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞)
    (by simp [minSmoothness_of_isRCLikeNormedField])

/-- Local distributive conjugation action of `diagSpecialUnitary d` on $M_d(\mathbb{C})$. -/
local instance (priority := 2000) instDSUConjDistribMulAction (d : ℕ) :
    DistribMulAction (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  dsuConjDistribMulAction d

/-- Local multiplicative conjugation action of `diagSpecialUnitary d` on $M_d(\mathbb{C})$. -/
local instance (priority := 2000) instDSUConjMulAction (d : ℕ) :
    MulAction (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  (dsuConjDistribMulAction d).toMulAction

/-- Local scalar-multiplication conjugation action of `diagSpecialUnitary d` on
$M_d(\mathbb{C})$. -/
local instance (priority := 2000) instDSUConjSMul (d : ℕ) :
    SMul (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  (dsuConjDistribMulAction d).toSMul

/-- Evaluation formula for the `diagSpecialUnitary` conjugation action. -/
theorem dsuConjDistribMulAction_smul (d : ℕ) (g : diagSpecialUnitary d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    g • A = ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
      (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
  rfl

/-- Real scalar multiplication commutes with conjugation by `diagSpecialUnitary d`. -/
theorem dsuConjSMulCommClass (d : ℕ) :
    SMulCommClass (diagSpecialUnitary d) ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  ⟨fun g r A ↦ by simp only [dsuConjDistribMulAction_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

local instance (priority := 2000) instDSUConjSMulCommClass (d : ℕ) :
    SMulCommClass (diagSpecialUnitary d) ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  dsuConjSMulCommClass d

private lemma matrixSymplecticForm_conj_dsu {d : ℕ} (g : diagSpecialUnitary d)
    (U W : Matrix (Fin d) (Fin d) ℂ) :
    matrixSymplecticForm d (g • U) (g • W) = matrixSymplecticForm d U W := by
  rw [matrixSymplecticForm_apply, matrixSymplecticForm_apply, dsuConjDistribMulAction_smul,
    dsuConjDistribMulAction_smul]
  let M : Matrix (Fin d) (Fin d) ℂ := (g : GL (Fin d) ℂ)
  have hg := (Matrix.mem_specialUnitaryGroup_iff.mp (mem_diagSpecialUnitary_iff.mp g.2).1).1
  have hu : M * Mᴴ = 1 := by
    simpa [M, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hg
  have hu' : Mᴴ * M = 1 := by
    simpa [M, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hg
  have hginv :
      (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = Mᴴ := by
    have hmul :
        (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * M = 1 := by
      change (((g⁻¹ * g : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1
      simp
    calc (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
        = _ * (M * Mᴴ) := by rw [hu, Matrix.mul_one]
      _ = (_ * M) * Mᴴ := by rw [Matrix.mul_assoc]
      _ = Mᴴ := by rw [hmul, Matrix.one_mul]
  rw [hginv]
  have hprod : (M * W * Mᴴ)ᴴ * (Complex.I • (M * U * Mᴴ)) =
      M * (Wᴴ * (Complex.I • U)) * Mᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Mᴴ M, hu', Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hu', Matrix.one_mul]

/-- Matrix coordinates of an element of the Lie algebra of $\mathrm{DSU}(d)$ in
$M_d(\mathbb{C})$. -/
def dsuGroupLieAlgebraToMatrix (d : ℕ) :
    GroupLieAlgebra 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d) →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℂ :=
  (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).toLinearMap.comp
    ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal.toLinearMap.comp
      (leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
        BoundarylessManifold.isInteriorPoint).symm.toLinearMap)

private lemma dsuGroupLieAlgebraToMatrix_apply (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d)) :
    dsuGroupLieAlgebraToMatrix d ξ =
      TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal
          ((leftInvariantDerivationLieEquivGroupLieAlgebra
            (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
            BoundarylessManifold.isInteriorPoint).symm ξ)) := rfl

private def entryCLMLinfty {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem coe_lieExp_smul_val {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [FiniteDimensional ℝ R] {K : Subgroup Rˣ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData (modelWithCornersSelf ℝ R) K E') :
    let _ := d.chartedSpace
    let _ := d.lieGroup
    ∀ (X : LeftInvariantDerivation (modelWithCornersSelf ℝ E') K) (t : ℝ),
      (((lieExp (t • X) : K) : Rˣ) : R) =
        NormedSpace.exp (t • unitsLieAlgebraEquiv (d.lieMapSubtypeVal X)) := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  dsimp only
  intro X t
  have h := d.coe_lieExp_smul X t
  dsimp only at h
  have hsub := d.subtypeVal_apply (lieExp (t • X))
  dsimp only at hsub
  rwa [hsub] at h

private theorem dsu_coe_lieExp_smul (d : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d))
    (t : ℝ) :
    (((lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (t • X) :
        diagSpecialUnitary d) : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp (t • unitsLieAlgebraEquiv
        ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X)) :=
  coe_lieExp_smul_val (dsuEmbeddedLieSubgroupData d) X t

/-- Every element in the Lie algebra of $\mathrm{DSU}(d)$ is diagonal, skew-Hermitian, and
traceless. -/
theorem dsuGroupLieAlgebraToMatrix_mem_dsu (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d)) :
    (dsuGroupLieAlgebraToMatrix d ξ).IsDiag ∧
      (dsuGroupLieAlgebraToMatrix d ξ)ᴴ = -dsuGroupLieAlgebraToMatrix d ξ ∧
      (dsuGroupLieAlgebraToMatrix d ξ).trace = 0 := by
  let X_deriv := (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
    BoundarylessManifold.isInteriorPoint).symm ξ
  let X : Matrix (Fin d) (Fin d) ℂ := dsuGroupLieAlgebraToMatrix d ξ
  have hmem : (dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv ∈
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
        (diagSpecialUnitary d : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :=
    (dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup X_deriv
  have h1 := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
    (G := (Matrix (Fin d) (Fin d) ℂ)ˣ) (diagSpecialUnitary_le_GLSpecialUnitary d) hmem
  have h2 := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
    (G := (Matrix (Fin d) (Fin d) ℂ)ˣ) (diagSpecialUnitary_le_diagonalTorus d) hmem
  have hsu : Xᴴ = -X ∧ X.trace = 0 := by
    rw [← (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).symm_apply_apply
      ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv)] at h1
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff X).mp h1
  have hX_eq : X = unitsLieAlgebraEquiv
      ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv) := by
    rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
    rfl
  have hdiag : X.IsDiag := fun i j hij ↦ by
    have hexp_diag : ∀ t : ℝ, (NormedSpace.exp (t • X)) i j = 0 := fun t ↦ by
      let gt : diagSpecialUnitary d :=
        lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (t • X_deriv)
      have hgt_diag := (mem_diagSpecialUnitary_iff.mp gt.2).2
      have hcoe : (((gt : diagSpecialUnitary d) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • X) := by
        rw [hX_eq]
        exact dsu_coe_lieExp_smul d X_deriv t
      rw [← hcoe]
      exact hgt_diag hij
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) (X i j) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
        simpa [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] using
          TauCeti.hasDerivAt_expUnitHom_val_zero X
      exact (entryCLMLinfty i j).hasFDerivAt.comp_hasDerivAt 0 h0
    have hd0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) 0 0 :=
      (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hexp_diag)
    exact hd1.unique hd0
  exact ⟨hdiag, hsu.1, hsu.2⟩

/-- `dsuGroupLieAlgebraToMatrix` is injective and surjects onto the diagonal, traceless,
skew-Hermitian matrices $\mathfrak{dsu}(d)$. -/
theorem dsuGroupLieAlgebraToMatrix_bijective (d : ℕ) :
    Function.Injective (dsuGroupLieAlgebraToMatrix d) ∧
      ∀ X : Matrix (Fin d) (Fin d) ℂ, X.IsDiag → Xᴴ = -X → X.trace = 0 →
        ∃ ξ, dsuGroupLieAlgebraToMatrix d ξ = X := by
  constructor
  · exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).injective.comp
      ((dsuEmbeddedLieSubgroupData d).injective_lieMapSubtypeVal.comp
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
          BoundarylessManifold.isInteriorPoint).symm.injective)
  · intro X hdiag hXh hXtr
    let Y := (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).symm X
    have hY_su : Y ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
        (TauCeti.GLSpecialUnitary (Fin d) ℂ : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ) :=
      (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff X).mpr
        ⟨hXh, hXtr⟩
    have hY_dsu : Y ∈ dsuLieSubalgebra d := by
      rw [dsuLieSubalgebra,
        TauCeti.Lie.mem_lieSubalgebraOfSubgroup (isClosed_diagSpecialUnitary_linfty d)]
      intro t
      have hsu_t := (TauCeti.Lie.mem_lieSubalgebraOfSubgroup
        (isClosed_GLSpecialUnitary_linfty d)).mp hY_su t
      change lieExp (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)) (t • Y) ∈ diagSpecialUnitary d
      rw [diagSpecialUnitary_def, Subgroup.mem_inf]
      refine ⟨hsu_t, ?_⟩
      rw [TauCeti.mem_diagonalTorus_iff, lieExp_eq_expUnit,
        @TauCeti.expUnit_coe (Matrix (Fin d) (Fin d) ℂ) _ TauCeti.normedAlgebraRatOfReal _,
        map_smul]
      have hYX : unitsLieAlgebraEquiv Y = X := by
        rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
        exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).apply_symm_apply
          X
      rw [hYX]
      let u : Fin d → ℂ := fun k ↦ (k : ℂ)
      have hu_inj : Function.Injective u := fun a b hab ↦
        Fin.ext (Nat.cast_injective (R := ℂ) hab)
      have hcomm : Commute (Matrix.diagonal u) (t • X) := by
        rw [commute_iff_eq, ← (hdiag.smul t).diagonal_diag, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b <;> simp [hab, mul_comm]
      exact TauCeti.isDiag_of_commute_diagonal hu_inj hcomm.exp_right
    rw [dsuLieSubalgebra, ← (dsuEmbeddedLieSubgroupData d).range_lieMapSubtypeVal_eq] at hY_dsu
    obtain ⟨X_deriv, hX_deriv⟩ := hY_dsu
    refine ⟨leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
      BoundarylessManifold.isInteriorPoint X_deriv, ?_⟩
    have hX_deriv' : (dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv = Y := hX_deriv
    rw [dsuGroupLieAlgebraToMatrix_apply, LieEquiv.symm_apply_apply, hX_deriv',
      LieEquiv.apply_symm_apply]

/-- Smoothness of the conjugation action of `diagSpecialUnitary d` on
`Matrix (Fin d) (Fin d) ℂ`. -/
theorem dsuConjContMDiffSMul (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) where
  contMDiff_smul := by
    let mulCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ →L[ℝ]
        Matrix (Fin d) (Fin d) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ LinearMap.toContinuousLinearMap
            { toFun := fun B ↦ A * B
              map_add' := Matrix.mul_add A
              map_smul' := fun r B ↦ by simp }
          map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
          map_smul' := fun r A ↦ by ext B i j; simp }
    have hval : ContMDiff 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun g : diagSpecialUnitary d ↦ ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) :=
      Units.contMDiff_val.comp (dsuEmbeddedLieSubgroupData d).contMDiff_subtypeVal
    have hinv : ContMDiff 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun g : diagSpecialUnitary d ↦
          (((g⁻¹ : diagSpecialUnitary d) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) :=
      hval.comp contMDiff_id.inv
    have hleft : ContMDiff (𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule).prod
        𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun p : diagSpecialUnitary d × Matrix (Fin d) (Fin d) ℂ ↦
          ((p.1 : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * p.2) :=
      (mulCLM.contDiff.contMDiff.comp (hval.comp contMDiff_fst)).clm_apply contMDiff_snd
    exact (mulCLM.contDiff.contMDiff.comp hleft).clm_apply (hinv.comp contMDiff_fst)

local instance instDSUContMDiffSMulInfty (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  dsuConjContMDiffSMul d

/-- Smoothness of the `diagSpecialUnitary d` conjugation action with the normed-group topology. -/
theorem dsuConjContMDiffSMul_normedTop (d : ℕ) :
    @ContMDiffSMul ℝ _ (dsuLieSubalgebra d).toSubmodule _ _ _ _
      𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (Matrix (Fin d) (Fin d) ℂ) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (diagSpecialUnitary d) _ (dsuEmbeddedLieSubgroupData d).chartedSpace
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@chartedSpaceSelf _
        Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      (dsuConjDistribMulAction d).toSMul :=
  dsuConjContMDiffSMul d

local instance instDSUContMDiffSMulNormedTop (d : ℕ) :
    @ContMDiffSMul ℝ _ (dsuLieSubalgebra d).toSubmodule _ _ _ _
      𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (Matrix (Fin d) (Fin d) ℂ) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (diagSpecialUnitary d) _ (dsuEmbeddedLieSubgroupData d).chartedSpace
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@chartedSpaceSelf _
        Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      (dsuConjDistribMulAction d).toSMul :=
  dsuConjContMDiffSMul_normedTop d

/-- $C^1$-smoothness of the conjugation action of `diagSpecialUnitary d`. -/
theorem dsuConjContMDiffSMulOne (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) 1
      (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  ContMDiffSMul.of_le (M := Matrix (Fin d) (Fin d) ℂ) ENat.LEInfty.out

local instance instDSUContMDiffSMulOne (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) 1
      (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) :=
  dsuConjContMDiffSMulOne d

/-- The conjugation action of $\mathrm{DSU}(d)$ on $\mathbb{C}^{d \times d}$ is Hamiltonian with
coadjoint-equivariant linear-action moment map. -/
theorem dsu_conjugation_isEquivariantMomentMap (d : ℕ) :
    (matrixSymplecticForm d).constSmooth.IsEquivariantMomentMap
      (TauCeti.SymplecticForm.linearActionMomentMap
        𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
        (diagSpecialUnitary d) (matrixSymplecticForm d)) :=
  (matrixSymplecticForm d).isEquivariantMomentMap_linearActionMomentMap
    (matrixSymplecticForm_conj_dsu (d := d))

private lemma dsuConj_smul_eq (d : ℕ) (g : diagSpecialUnitary d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    g • A =
      ((g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((g⁻¹ : diagSpecialUnitary d) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) :=
  rfl

/-- The infinitesimal generator of the $\mathrm{DSU}(d)$ conjugation action at $\xi$ is the
commutator $A \mapsto [X, A]$. -/
theorem dsu_conjugation_fundamentalLinearMap_apply (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    TauCeti.fundamentalLinearMap 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
        (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) ξ A =
      dsuGroupLieAlgebraToMatrix d ξ * A - A * dsuGroupLieAlgebraToMatrix d ξ := by
  let horbit : HasMFDerivAt 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
      (fun g : diagSpecialUnitary d ↦ g • A) 1
      (mfderiv 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
        (fun g : diagSpecialUnitary d ↦ g • A) 1) :=
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule))
      (I' := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)) (n := 1) A).mdifferentiableAt
      one_ne_zero).hasMFDerivAt
  have hd1 := horbit.hasDerivAt_comp_mulInvariantExp_smul_zero ξ
  have hderiv1 : HasDerivAt
      (fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule))
        (G := diagSpecialUnitary d) (t • ξ)) • A)
      (TauCeti.fundamentalLinearMap 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
        (diagSpecialUnitary d) (Matrix (Fin d) (Fin d) ℂ) ξ A) 0 := by
    refine hd1.congr_deriv ?_
    rw [TauCeti.fundamentalLinearMap_apply, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
    BoundarylessManifold.isInteriorPoint
  let X_deriv := e.symm ξ
  let X : Matrix (Fin d) (Fin d) ℂ := dsuGroupLieAlgebraToMatrix d ξ
  have hX_eq : X = unitsLieAlgebraEquiv
      ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv) := by
    rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
    rfl
  have hcurve : (fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule))
      (G := diagSpecialUnitary d) (t • ξ)) • A) =
      fun t : ℝ ↦ NormedSpace.exp (t • X) * A * NormedSpace.exp (t • (-X)) := by
    funext t
    have hexp_pos : mulInvariantExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule))
        (G := diagSpecialUnitary d) (t • ξ) =
        lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (t • X_deriv) := by
      have hback : leftInvariantDerivationEquivGroupLieAlgebra
          (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (G := diagSpecialUnitary d)
          BoundarylessManifold.isInteriorPoint X_deriv = ξ := by
        rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
        exact e.apply_symm_apply ξ
      rw [lieExp_eq_mulInvariantExp, map_smul, hback]
    have hinv_exp :
        (lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (t • X_deriv))⁻¹ =
        lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) ((-t) • X_deriv) := by
      rw [neg_smul, lieExp_neg]
    have hcoe_pos : (((lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)) (t • X_deriv) :
          diagSpecialUnitary d) : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) =
        NormedSpace.exp (t • X) := by
      rw [hX_eq]
      exact dsu_coe_lieExp_smul d X_deriv t
    have hcoe_neg : ((((lieExp (I := 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule))
          (t • X_deriv))⁻¹ : diagSpecialUnitary d) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • (-X)) := by
      have hsc : (-t) • unitsLieAlgebraEquiv
          ((dsuEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv) = t • (-X) := by
        rw [← hX_eq, neg_smul, smul_neg]
      exact (congrArg (fun g : diagSpecialUnitary d ↦
        ((g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) hinv_exp).trans
        ((dsu_coe_lieExp_smul d X_deriv (-t)).trans (congrArg NormedSpace.exp hsc))
    exact (congrArg (· • A) hexp_pos).trans
      ((dsuConj_smul_eq d _ A).trans (congrArg₂ (fun U V ↦ U * A * V) hcoe_pos hcoe_neg))
  have hd2 := (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg X A).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun hcurve))
  exact hderiv1.unique hd2

/-- Moment-map formula $\mu_\Delta(A)(\xi) = \mathrm{Re}\!\left(\frac{i}{2}\,\mathrm{tr}\!\big(X \,
\mathrm{diag}(A A^{\mathrm{H}} - A^{\mathrm{H}} A)\big)\right)$ where $X \in \mathfrak{dsu}(d)$ is
the diagonal, traceless, skew-Hermitian matrix corresponding to $\xi$, together with the diagonal,
real, traceless properties of $\mathrm{diag}(A A^{\mathrm{H}} - A^{\mathrm{H}} A)$ and the identity
$B(A) = \|\mathrm{diag}(A A^{\mathrm{H}} - A^{\mathrm{H}} A)\|_{\mathrm{F}}^2$. -/
theorem dsu_linearActionMomentMap_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag).IsDiag ∧
    IsRealMatrix (Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag) ∧
    (Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag).trace = 0 ∧
    (let _ : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.frobeniusNormedRing;
      unbalancedEnergy A = ‖Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag‖ ^ 2) ∧
    ∀ ξ : GroupLieAlgebra 𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule) (diagSpecialUnitary d),
      let X : Matrix (Fin d) (Fin d) ℂ := dsuGroupLieAlgebraToMatrix d ξ
      X.IsDiag ∧ Xᴴ = -X ∧ X.trace = 0 ∧
        TauCeti.SymplecticForm.linearActionMomentMap
          𝓘(ℝ, (dsuLieSubalgebra d).toSubmodule)
          (diagSpecialUnitary d) (matrixSymplecticForm d) A ξ =
          ((Complex.I / 2) * (X * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag).trace).re := by
  refine ⟨Matrix.isDiag_diagonal _, ?_, ?_, unbalancedEnergy_def A, fun ξ ↦ ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, RCLike.star_def, Complex.sub_im, Complex.im_sum]
      have h1 : ∑ x : Fin d, (A i x * conj (A i x)).im = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
      have h2 : ∑ x : Fin d, (conj (A x i) * A x i).im = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [h1, h2, sub_self]
    · simp [Matrix.diagonal_apply_ne _ hij]
  · rw [Matrix.trace_diagonal]
    change (A * Aᴴ - Aᴴ * A).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A Aᴴ, sub_self]
  · obtain ⟨hdiag, hherm, htr0⟩ := dsuGroupLieAlgebraToMatrix_mem_dsu d ξ
    refine ⟨hdiag, hherm, htr0, ?_⟩
    rw [TauCeti.SymplecticForm.linearActionMomentMap_apply,
      dsu_conjugation_fundamentalLinearMap_apply, matrixSymplecticForm_apply]
    let X := dsuGroupLieAlgebraToMatrix d ξ
    have htr : (Aᴴ * (Complex.I • (X * A - A * X))).trace =
        Complex.I * (X * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm Aᴴ (X * A),
        Matrix.mul_assoc X A Aᴴ, ← Matrix.mul_assoc Aᴴ A X, Matrix.trace_mul_comm (Aᴴ * A) X,
        ← Matrix.trace_sub, ← Matrix.mul_sub]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
      · intro k _ hki
        dsimp only [X]
        rw [hdiag hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [htr, Complex.mul_re]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.mul_re]
    ring

end MomentMap

end Papers.arxiv_2405_06190

end
