module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v2),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Virasoro.MinimalModelExt
public import PaperLib.Algebra.Virasoro.N2Superconformal
public import PaperLib.LinearAlgebra.IntegralLattice.Gluing.TypeE6
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Carriers for Gepner Heterotic String Models (`arXiv:2406.15144v2`)

Defines the shared rational-lattice, minimal-model, central-charge, and left/right vertex-label
carriers for Alexander Belavin and Sergej Parkhomenko,
*"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v2`), built directly on
`Superconformal.N2MinimalModelLabel`, `LieSuperalgebra.N2Superconformal`, and
`TauCeti.IntegralLattice` (`checkerboardLattice 2`, `checkerboardLattice 5`,
`checkerboardPlusLattice 8`, `typeE₆GluedLattice`).

In accordance with what `version_14.tex:122–124, 226–286, 506–535` calculates, the 2D CFT vertex
operators, ghost/matter OPEs, oscillator polynomials, contour-integral BRST charges
(`Q_{BRST}`, `\bar{Q}_{BRST}`), and modular-invariance framing are represented via their exact
charge, conformal-weight, lattice, and monodromy-vector invariants (`LeftVec`, `RightVec`,
`ghostPictureWeight`, `leftWeight`, `rightWeight`, `MutuallyLocalFull`).
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

/-! ### 1. Critical Compact Factors and Central Charges -/

section CentralCharge

/-- Quintic minimal-model level tuple `k = (3, 3, 3, 3, 3)`. -/
def quinticLevels : Fin 5 → ℕ := fun _ ↦ 3

@[simp]
theorem quinticLevels_apply (i : Fin 5) : quinticLevels i = 3 := by rfl

/-- Critical compact central charge condition `∑_{i=1}^5 3 k_i / (k_i + 2) = 9`. -/
def IsCriticalModel (k : Fin 5 → ℕ) : Prop :=
  totalN2CentralCharge k = 9

theorem isCriticalModel_def (k : Fin 5 → ℕ) :
    IsCriticalModel k = (totalN2CentralCharge k = 9) := by rfl

theorem isCriticalModel_iff_sum_inv (k : Fin 5 → ℕ) :
    IsCriticalModel k ↔ ∑ i : Fin 5, (1 : ℚ) / ((k i : ℚ) + 2) = 1 :=
  totalN2CentralCharge_eq_nine_iff_sum_inv k (Fintype.card_fin 5)

theorem isCriticalModel_iff_sum_div (k : Fin 5 → ℕ) :
    IsCriticalModel k ↔ ∑ i : Fin 5, (k i : ℚ) / ((k i : ℚ) + 2) = 3 :=
  totalN2CentralCharge_eq_nine_iff_sum_div k

theorem quinticLevels_isCriticalModel : IsCriticalModel quinticLevels := by
  rw [isCriticalModel_def]
  exact totalN2CentralCharge_quintic

/-- Left-moving spacetime `N = 1` CFT central charge (`4` bosons + `4` Majorana fermions). -/
def leftSpacetimeCentralCharge : ℚ := 6

theorem leftSpacetimeCentralCharge_def : leftSpacetimeCentralCharge = 6 := by rfl

/-- Total left-moving matter central charge `6 + c_int`. -/
def leftTotalMatterCentralCharge (k : Fin 5 → ℕ) : ℚ :=
  leftSpacetimeCentralCharge + totalN2CentralCharge k

theorem leftTotalMatterCentralCharge_def (k : Fin 5 → ℕ) :
    leftTotalMatterCentralCharge k = leftSpacetimeCentralCharge + totalN2CentralCharge k := by
  rfl

theorem leftTotalMatterCentralCharge_eq_fifteen_iff (k : Fin 5 → ℕ) :
    leftTotalMatterCentralCharge k = 15 ↔ IsCriticalModel k := by
  rw [leftTotalMatterCentralCharge_def, leftSpacetimeCentralCharge_def, isCriticalModel_def]
  constructor <;> intro h <;> linarith

/-- Fixed central charge contribution `4 + 8 + 5 = 17` from right spacetime, `E_8`, and `SO(10)`
bosons. -/
def rightFixedCentralCharge : ℚ := 17

theorem rightFixedCentralCharge_def : rightFixedCentralCharge = 17 := by rfl

/-- Total right-moving matter central charge `17 + c_int`. -/
def rightTotalMatterCentralCharge (k : Fin 5 → ℕ) : ℚ :=
  rightFixedCentralCharge + totalN2CentralCharge k

theorem rightTotalMatterCentralCharge_def (k : Fin 5 → ℕ) :
    rightTotalMatterCentralCharge k = rightFixedCentralCharge + totalN2CentralCharge k := by
  rfl

theorem rightTotalMatterCentralCharge_eq_twentySix_iff (k : Fin 5 → ℕ) :
    rightTotalMatterCentralCharge k = 26 ↔ IsCriticalModel k := by
  rw [rightTotalMatterCentralCharge_def, rightFixedCentralCharge_def, isCriticalModel_def]
  constructor <;> intro h <;> linarith

end CentralCharge

/-! ### 2. Conformal Weights and Lattice Conjugacy Classes (`D_2`, `D_5`, `E_8`) -/

section WeightsAndLattices

/-- Bosonized `βγ` ghost picture conformal weight `-q(q + 2) / 2`. -/
def ghostPictureWeight (q : ℚ) : ℚ := -q * (q + 2) / 2

theorem ghostPictureWeight_def (q : ℚ) : ghostPictureWeight q = -q * (q + 2) / 2 := by rfl

@[simp]
theorem ghostPictureWeight_neg_one : ghostPictureWeight (-1) = 1 / 2 := by
  rw [ghostPictureWeight_def]; norm_num

@[simp]
theorem ghostPictureWeight_neg_half : ghostPictureWeight (-2⁻¹) = 3 / 8 := by
  rw [ghostPictureWeight_def]; norm_num

/-- Left spacetime fermion bosonization weight `vec(λ)^2 / 2`. -/
def leftSpacetimeWeight (lam : Fin 2 → ℚ) : ℚ := (∑ a : Fin 2, lam a * lam a) / 2

theorem leftSpacetimeWeight_def (lam : Fin 2 → ℚ) :
    leftSpacetimeWeight lam = (∑ a : Fin 2, lam a * lam a) / 2 := by rfl

/-- Total left conformal weight `-q(q + 2) / 2 + vec(λ)^2 / 2 + Δ_{L,int}`. -/
def leftWeight (q : ℚ) (lam : Fin 2 → ℚ) (Δint : ℚ) : ℚ :=
  ghostPictureWeight q + leftSpacetimeWeight lam + Δint

theorem leftWeight_def (q : ℚ) (lam : Fin 2 → ℚ) (Δint : ℚ) :
    leftWeight q lam Δint = ghostPictureWeight q + leftSpacetimeWeight lam + Δint := by rfl

/-- Right gauge-torus weight `(vec(η)^2 + vec(Λ)^2) / 2`. -/
def rightGaugeWeight (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ) : ℚ :=
  ((∑ I : Fin 8, eta I * eta I) + ∑ α : Fin 5, lamR α * lamR α) / 2

theorem rightGaugeWeight_def (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ) :
    rightGaugeWeight eta lamR =
      ((∑ I : Fin 8, eta I * eta I) + ∑ α : Fin 5, lamR α * lamR α) / 2 := by rfl

/-- Total right conformal weight `(vec(η)^2 + vec(Λ)^2) / 2 + Δ_{R,int}`. -/
def rightWeight (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ) (Δint : ℚ) : ℚ :=
  rightGaugeWeight eta lamR + Δint

theorem rightWeight_def (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ) (Δint : ℚ) :
    rightWeight eta lamR Δint = rightGaugeWeight eta lamR + Δint := by rfl

/-- Membership in the `[0]` root conjugacy class of the `D_2 = SO(1,3)` weight lattice. -/
def IsD2Zero (lam : Fin 2 → ℚ) : Prop :=
  lam ∈ (checkerboardLattice 2).carrier

/-- Membership in the `[V]` vector conjugacy class of the `D_2 = SO(1,3)` weight lattice. -/
def IsD2Vector (lam : Fin 2 → ℚ) : Prop :=
  lam - checkerboardVector 2 ∈ (checkerboardLattice 2).carrier

/-- Membership in the `[S]` spinor conjugacy class of the `D_2 = SO(1,3)` weight lattice. -/
def IsD2Spinor (lam : Fin 2 → ℚ) : Prop :=
  lam - checkerboardSpinor 2 ∈ (checkerboardLattice 2).carrier

/-- Membership in the `[C]` cospinor conjugacy class of the `D_2 = SO(1,3)` weight lattice. -/
def IsD2Cospinor (lam : Fin 2 → ℚ) : Prop :=
  lam - checkerboardCospinor 2 ∈ (checkerboardLattice 2).carrier

theorem isD2Zero_def (lam : Fin 2 → ℚ) :
    IsD2Zero lam = (lam ∈ (checkerboardLattice 2).carrier) := by rfl

theorem isD2Vector_def (lam : Fin 2 → ℚ) :
    IsD2Vector lam = (lam - checkerboardVector 2 ∈ (checkerboardLattice 2).carrier) := by rfl

theorem isD2Spinor_def (lam : Fin 2 → ℚ) :
    IsD2Spinor lam = (lam - checkerboardSpinor 2 ∈ (checkerboardLattice 2).carrier) := by rfl

theorem isD2Cospinor_def (lam : Fin 2 → ℚ) :
    IsD2Cospinor lam = (lam - checkerboardCospinor 2 ∈ (checkerboardLattice 2).carrier) := by rfl

theorem isD2Zero_mem_dual {lam : Fin 2 → ℚ} (h : IsD2Zero lam) :
    lam ∈ (checkerboardLattice 2).dualCarrier :=
  (checkerboardLattice 2).le_dual h

theorem isD2Vector_mem_dual {lam : Fin 2 → ℚ} (h : IsD2Vector lam) :
    lam ∈ (checkerboardLattice 2).dualCarrier := by
  have h1 : lam - checkerboardVector 2 ∈ (checkerboardLattice 2).dualCarrier :=
    (checkerboardLattice 2).le_dual h
  simpa using (checkerboardLattice 2).dualCarrier.add_mem h1 checkerboardVector_mem_dualCarrier

theorem isD2Spinor_mem_dual {lam : Fin 2 → ℚ} (h : IsD2Spinor lam) :
    lam ∈ (checkerboardLattice 2).dualCarrier := by
  have h1 : lam - checkerboardSpinor 2 ∈ (checkerboardLattice 2).dualCarrier :=
    (checkerboardLattice 2).le_dual h
  simpa using (checkerboardLattice 2).dualCarrier.add_mem h1 checkerboardSpinor_mem_dualCarrier

theorem isD2Cospinor_mem_dual {lam : Fin 2 → ℚ} (h : IsD2Cospinor lam) :
    lam ∈ (checkerboardLattice 2).dualCarrier := by
  have h1 : lam - checkerboardCospinor 2 ∈ (checkerboardLattice 2).dualCarrier :=
    (checkerboardLattice 2).le_dual h
  simpa using (checkerboardLattice 2).dualCarrier.add_mem h1 checkerboardCospinor_mem_dualCarrier

theorem d2_dual_partition {lam : Fin 2 → ℚ} (h : lam ∈ (checkerboardLattice 2).dualCarrier) :
    IsD2Zero lam ∨ IsD2Vector lam ∨ IsD2Spinor lam ∨ IsD2Cospinor lam := by
  rcases checkerboardDiscriminantGroup_eq_zero_or_vectorClass_or_spinorClass_or_cospinorClass
      (Submodule.Quotient.mk ⟨lam, h⟩ : (checkerboardLattice 2).DiscriminantGroup) with
      hc | hc | hc | hc
  · exact Or.inl (((checkerboardLattice 2).discriminantGroup_mk_eq_zero_iff ⟨lam, h⟩).mp hc)
  · exact Or.inr (Or.inl (by
      rw [isD2Vector_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardVectorClass_iff ⟨lam, h⟩).mp hc))
  · exact Or.inr (Or.inr (Or.inl (by
      rw [isD2Spinor_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardSpinorClass_iff ⟨lam, h⟩).mp hc)))
  · exact Or.inr (Or.inr (Or.inr (by
      rw [isD2Cospinor_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardCospinorClass_iff ⟨lam, h⟩).mp hc)))

/-- Membership in the `[0]` root conjugacy class of the `D_5 = SO(10)` weight lattice. -/
def IsD5Zero (lamR : Fin 5 → ℚ) : Prop :=
  lamR ∈ (checkerboardLattice 5).carrier

/-- Membership in the `[V]` vector conjugacy class of the `D_5 = SO(10)` weight lattice. -/
def IsD5Vector (lamR : Fin 5 → ℚ) : Prop :=
  lamR - checkerboardVector 5 ∈ (checkerboardLattice 5).carrier

/-- Membership in the `[S]` spinor conjugacy class of the `D_5 = SO(10)` weight lattice. -/
def IsD5Spinor (lamR : Fin 5 → ℚ) : Prop :=
  lamR - checkerboardSpinor 5 ∈ (checkerboardLattice 5).carrier

/-- Membership in the `[C]` cospinor conjugacy class of the `D_5 = SO(10)` weight lattice. -/
def IsD5Cospinor (lamR : Fin 5 → ℚ) : Prop :=
  lamR - checkerboardCospinor 5 ∈ (checkerboardLattice 5).carrier

theorem isD5Zero_def (lamR : Fin 5 → ℚ) :
    IsD5Zero lamR = (lamR ∈ (checkerboardLattice 5).carrier) := by rfl

theorem isD5Vector_def (lamR : Fin 5 → ℚ) :
    IsD5Vector lamR = (lamR - checkerboardVector 5 ∈ (checkerboardLattice 5).carrier) := by rfl

theorem isD5Spinor_def (lamR : Fin 5 → ℚ) :
    IsD5Spinor lamR = (lamR - checkerboardSpinor 5 ∈ (checkerboardLattice 5).carrier) := by rfl

theorem isD5Cospinor_def (lamR : Fin 5 → ℚ) :
    IsD5Cospinor lamR = (lamR - checkerboardCospinor 5 ∈ (checkerboardLattice 5).carrier) := by rfl

theorem isD5Zero_mem_dual {lamR : Fin 5 → ℚ} (h : IsD5Zero lamR) :
    lamR ∈ (checkerboardLattice 5).dualCarrier :=
  (checkerboardLattice 5).le_dual h

theorem isD5Vector_mem_dual {lamR : Fin 5 → ℚ} (h : IsD5Vector lamR) :
    lamR ∈ (checkerboardLattice 5).dualCarrier := by
  have h1 : lamR - checkerboardVector 5 ∈ (checkerboardLattice 5).dualCarrier :=
    (checkerboardLattice 5).le_dual h
  simpa using (checkerboardLattice 5).dualCarrier.add_mem h1 checkerboardVector_mem_dualCarrier

theorem isD5Spinor_mem_dual {lamR : Fin 5 → ℚ} (h : IsD5Spinor lamR) :
    lamR ∈ (checkerboardLattice 5).dualCarrier := by
  have h1 : lamR - checkerboardSpinor 5 ∈ (checkerboardLattice 5).dualCarrier :=
    (checkerboardLattice 5).le_dual h
  simpa using (checkerboardLattice 5).dualCarrier.add_mem h1 checkerboardSpinor_mem_dualCarrier

theorem isD5Cospinor_mem_dual {lamR : Fin 5 → ℚ} (h : IsD5Cospinor lamR) :
    lamR ∈ (checkerboardLattice 5).dualCarrier := by
  have h1 : lamR - checkerboardCospinor 5 ∈ (checkerboardLattice 5).dualCarrier :=
    (checkerboardLattice 5).le_dual h
  simpa using (checkerboardLattice 5).dualCarrier.add_mem h1 checkerboardCospinor_mem_dualCarrier

theorem d5_dual_partition {lamR : Fin 5 → ℚ} (h : lamR ∈ (checkerboardLattice 5).dualCarrier) :
    IsD5Zero lamR ∨ IsD5Vector lamR ∨ IsD5Spinor lamR ∨ IsD5Cospinor lamR := by
  rcases checkerboardDiscriminantGroup_eq_zero_or_vectorClass_or_spinorClass_or_cospinorClass
      (Submodule.Quotient.mk ⟨lamR, h⟩ : (checkerboardLattice 5).DiscriminantGroup) with
      hc | hc | hc | hc
  · exact Or.inl (((checkerboardLattice 5).discriminantGroup_mk_eq_zero_iff ⟨lamR, h⟩).mp hc)
  · exact Or.inr (Or.inl (by
      rw [isD5Vector_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardVectorClass_iff ⟨lamR, h⟩).mp hc))
  · exact Or.inr (Or.inr (Or.inl (by
      rw [isD5Spinor_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardSpinorClass_iff ⟨lamR, h⟩).mp hc)))
  · exact Or.inr (Or.inr (Or.inr (by
      rw [isD5Cospinor_def, checkerboardLattice_carrier]
      exact (mk_eq_checkerboardCospinorClass_iff ⟨lamR, h⟩).mp hc)))

/-- The even unimodular `E_8` root lattice realized on `Fin 8 → ℚ` via `checkerboardPlusLattice 8`.
-/
noncomputable def e8Lattice : TauCeti.IntegralLattice (Fin 8 → ℚ) :=
  checkerboardPlusLattice 8 (by decide)

theorem e8Lattice_def : e8Lattice = checkerboardPlusLattice 8 (by decide) := by rfl

theorem e8Lattice_form_apply (x y : Fin 8 → ℚ) :
    e8Lattice.form x y = ∑ I : Fin 8, x I * y I := by
  rw [e8Lattice_def, checkerboardPlusLattice_form, checkerboardLattice_form_apply]

theorem e8Lattice_pair_int {x y : Fin 8 → ℚ}
    (hx : x ∈ e8Lattice.carrier) (hy : y ∈ e8Lattice.carrier) :
    ∃ z : ℤ, (∑ I : Fin 8, x I * y I) = z := by
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (e8Lattice.form_mem_one ⟨x, hx⟩ ⟨y, hy⟩)
  rw [eq_intCast] at hz
  refine ⟨z, ?_⟩
  rw [← e8Lattice_form_apply]
  exact hz.symm

end WeightsAndLattices

/-! ### 3. Left Vertex Vectors `μ_L = (q, vec(λ), vec(q_L), vec(s_L))` -/

section LeftVecSection

/-- Left-moving vertex charge/weight label `μ_L = (q, vec(λ), vec(q_L), vec(s_L))` representing
the 2D CFT vertex operator `V^{\vec{l}}_{\vec{\mu}_L}(z)` (`version_14.tex:257–274`) through the
exact ghost-picture, `SO(1,3)`, and internal `N = 2` charge/sector invariants governing conformal
weights, `N = 1` consistency, `LeftGSO`, and monodromy pairings (see `LeftVec.ofLabels` for full
minimal-model `(l, q, s)` labels). -/
@[ext]
structure LeftVec where
  /-- Ghost picture charge `q`. -/
  q : ℚ
  /-- `SO(1,3)` weight vector `vec(λ) ∈ D_2^∨`. -/
  lam : Fin 2 → ℚ
  /-- Internal `U(1)` charge integers `vec(q_L)`. -/
  qL : Fin 5 → ℤ
  /-- Internal fermion-sector integers `vec(s_L)`. -/
  sL : Fin 5 → ℤ

namespace LeftVec

instance instAddCommGroup : AddCommGroup LeftVec where
  zero := ⟨0, 0, 0, 0⟩
  neg μ := ⟨-μ.q, -μ.lam, -μ.qL, -μ.sL⟩
  add μ₁ μ₂ := ⟨μ₁.q + μ₂.q, μ₁.lam + μ₂.lam, μ₁.qL + μ₂.qL, μ₁.sL + μ₂.sL⟩
  sub μ₁ μ₂ := ⟨μ₁.q - μ₂.q, μ₁.lam - μ₂.lam, μ₁.qL - μ₂.qL, μ₁.sL - μ₂.sL⟩
  nsmul n μ := ⟨n • μ.q, n • μ.lam, n • μ.qL, n • μ.sL⟩
  zsmul z μ := ⟨z • μ.q, z • μ.lam, z • μ.qL, z • μ.sL⟩
  add_assoc _ _ _ := by ext : 1 <;> exact add_assoc _ _ _
  zero_add _ := by ext : 1 <;> exact zero_add _
  add_zero _ := by ext : 1 <;> exact add_zero _
  nsmul_zero _ := by ext : 1 <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext : 1 <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext : 1 <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext : 1 <;> exact neg_add_cancel _
  add_comm _ _ := by ext : 1 <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext : 1 <;> exact sub_eq_add_neg _ _

instance instInhabited : Inhabited LeftVec := ⟨0⟩

instance instModuleInt : Module ℤ LeftVec where
  one_smul _ := by ext : 1 <;> exact one_smul _ _
  mul_smul _ _ _ := by ext : 1 <;> exact mul_smul _ _ _
  smul_zero _ := by ext : 1 <;> exact smul_zero _
  smul_add _ _ _ := by ext : 1 <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext : 1 <;> exact add_smul _ _ _
  zero_smul _ := by ext : 1 <;> exact zero_smul ℤ _

@[simp] theorem zero_q : (0 : LeftVec).q = 0 := by rfl
@[simp] theorem zero_lam : (0 : LeftVec).lam = 0 := by rfl
@[simp] theorem zero_qL : (0 : LeftVec).qL = 0 := by rfl
@[simp] theorem zero_sL : (0 : LeftVec).sL = 0 := by rfl
@[simp] theorem add_q (μ₁ μ₂ : LeftVec) : (μ₁ + μ₂).q = μ₁.q + μ₂.q := by rfl
@[simp] theorem add_lam (μ₁ μ₂ : LeftVec) : (μ₁ + μ₂).lam = μ₁.lam + μ₂.lam := by rfl
@[simp] theorem add_qL (μ₁ μ₂ : LeftVec) : (μ₁ + μ₂).qL = μ₁.qL + μ₂.qL := by rfl
@[simp] theorem add_sL (μ₁ μ₂ : LeftVec) : (μ₁ + μ₂).sL = μ₁.sL + μ₂.sL := by rfl
@[simp] theorem neg_q (μ : LeftVec) : (-μ).q = -μ.q := by rfl
@[simp] theorem neg_lam (μ : LeftVec) : (-μ).lam = -μ.lam := by rfl
@[simp] theorem neg_qL (μ : LeftVec) : (-μ).qL = -μ.qL := by rfl
@[simp] theorem neg_sL (μ : LeftVec) : (-μ).sL = -μ.sL := by rfl
@[simp] theorem sub_q (μ₁ μ₂ : LeftVec) : (μ₁ - μ₂).q = μ₁.q - μ₂.q := by rfl
@[simp] theorem sub_lam (μ₁ μ₂ : LeftVec) : (μ₁ - μ₂).lam = μ₁.lam - μ₂.lam := by rfl
@[simp] theorem sub_qL (μ₁ μ₂ : LeftVec) : (μ₁ - μ₂).qL = μ₁.qL - μ₂.qL := by rfl
@[simp] theorem sub_sL (μ₁ μ₂ : LeftVec) : (μ₁ - μ₂).sL = μ₁.sL - μ₂.sL := by rfl
@[simp] theorem zsmul_q (z : ℤ) (μ : LeftVec) : (z • μ).q = z • μ.q := by rfl
@[simp] theorem zsmul_lam (z : ℤ) (μ : LeftVec) : (z • μ).lam = z • μ.lam := by rfl
@[simp] theorem zsmul_qL (z : ℤ) (μ : LeftVec) : (z • μ).qL = z • μ.qL := by rfl
@[simp] theorem zsmul_sL (z : ℤ) (μ : LeftVec) : (z • μ).sL = z • μ.sL := by rfl

/-- Total internal left `U(1)` charge `Q_L = ∑_{i=1}^5 (q_L^i / (k_i + 2) - s_L^i / 2)`. -/
def leftQ (k : Fin 5 → ℕ) (μ : LeftVec) : ℚ :=
  ∑ i : Fin 5, ((μ.qL i : ℚ) / ((k i : ℚ) + 2) - (μ.sL i : ℚ) / 2)

theorem leftQ_def (k : Fin 5 → ℕ) (μ : LeftVec) :
    μ.leftQ k = ∑ i : Fin 5, ((μ.qL i : ℚ) / ((k i : ℚ) + 2) - (μ.sL i : ℚ) / 2) := by rfl

/-- Left mutual-locality bilinear pairing `(291)-(292)`:
`μ₁ · μ₂ = -q₁ q₂ + vec(λ₁) · vec(λ₂) - (1/2) ∑_i (q₁^i q₂^i / (k_i + 2) - s₁^i s₂^i / 2)`. -/
def leftInner (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) : ℚ :=
  -μ₁.q * μ₂.q + (∑ a : Fin 2, μ₁.lam a * μ₂.lam a) -
    (1 / 2 : ℚ) * ∑ i : Fin 5,
      (((μ₁.qL i : ℚ) * (μ₂.qL i : ℚ)) / ((k i : ℚ) + 2) -
        ((μ₁.sL i : ℚ) * (μ₂.sL i : ℚ)) / 2)

theorem leftInner_def (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) :
    leftInner k μ₁ μ₂ =
      -μ₁.q * μ₂.q + (∑ a : Fin 2, μ₁.lam a * μ₂.lam a) -
        (1 / 2 : ℚ) * ∑ i : Fin 5,
          (((μ₁.qL i : ℚ) * (μ₂.qL i : ℚ)) / ((k i : ℚ) + 2) -
            ((μ₁.sL i : ℚ) * (μ₂.sL i : ℚ)) / 2) := by rfl

theorem leftInner_symm (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) :
    leftInner k μ₁ μ₂ = leftInner k μ₂ μ₁ := by
  simp only [leftInner_def]
  congr 1
  · congr 1
    · ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem leftInner_zero_left (k : Fin 5 → ℕ) (μ : LeftVec) : leftInner k 0 μ = 0 := by
  simp [leftInner_def]

@[simp]
theorem leftInner_zero_right (k : Fin 5 → ℕ) (μ : LeftVec) : leftInner k μ 0 = 0 := by
  simp [leftInner_def]

theorem leftInner_add_left (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : LeftVec) :
    leftInner k (μ₁ + μ₂) μ₃ = leftInner k μ₁ μ₃ + leftInner k μ₂ μ₃ := by
  simp only [leftInner_def, add_q, add_lam, add_qL, add_sL, Pi.add_apply, Int.cast_add]
  have h1 : ∑ a : Fin 2, (μ₁.lam a + μ₂.lam a) * μ₃.lam a =
      (∑ a : Fin 2, μ₁.lam a * μ₃.lam a) + ∑ a : Fin 2, μ₂.lam a * μ₃.lam a := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin 5,
        (((μ₁.qL i : ℚ) + (μ₂.qL i : ℚ)) * (μ₃.qL i : ℚ) / ((k i : ℚ) + 2) -
          ((μ₁.sL i : ℚ) + (μ₂.sL i : ℚ)) * (μ₃.sL i : ℚ) / 2) =
      (∑ i : Fin 5,
        ((μ₁.qL i : ℚ) * (μ₃.qL i : ℚ) / ((k i : ℚ) + 2) -
          (μ₁.sL i : ℚ) * (μ₃.sL i : ℚ) / 2)) +
      (∑ i : Fin 5,
        ((μ₂.qL i : ℚ) * (μ₃.qL i : ℚ) / ((k i : ℚ) + 2) -
          (μ₂.sL i : ℚ) * (μ₃.sL i : ℚ) / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  ring

theorem leftInner_add_right (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : LeftVec) :
    leftInner k μ₁ (μ₂ + μ₃) = leftInner k μ₁ μ₂ + leftInner k μ₁ μ₃ := by
  rw [leftInner_symm k μ₁ (μ₂ + μ₃), leftInner_add_left, leftInner_symm k μ₂ μ₁,
    leftInner_symm k μ₃ μ₁]

theorem leftInner_neg_left (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) :
    leftInner k (-μ₁) μ₂ = -leftInner k μ₁ μ₂ := by
  simp only [leftInner_def, neg_q, neg_lam, neg_qL, neg_sL, Pi.neg_apply, Int.cast_neg]
  have h1 : ∑ a : Fin 2, -μ₁.lam a * μ₂.lam a = -∑ a : Fin 2, μ₁.lam a * μ₂.lam a := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ i : Fin 5,
        ((-(μ₁.qL i : ℚ) * (μ₂.qL i : ℚ)) / ((k i : ℚ) + 2) -
          (-(μ₁.sL i : ℚ) * (μ₂.sL i : ℚ)) / 2) =
      -∑ i : Fin 5,
        (((μ₁.qL i : ℚ) * (μ₂.qL i : ℚ)) / ((k i : ℚ) + 2) -
          ((μ₁.sL i : ℚ) * (μ₂.sL i : ℚ)) / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  ring

theorem leftInner_neg_right (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) :
    leftInner k μ₁ (-μ₂) = -leftInner k μ₁ μ₂ := by
  rw [leftInner_symm k μ₁ (-μ₂), leftInner_neg_left, leftInner_symm k μ₂ μ₁]

theorem leftInner_sub_left (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : LeftVec) :
    leftInner k (μ₁ - μ₂) μ₃ = leftInner k μ₁ μ₃ - leftInner k μ₂ μ₃ := by
  rw [sub_eq_add_neg, leftInner_add_left, leftInner_neg_left, sub_eq_add_neg]

theorem leftInner_sub_right (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : LeftVec) :
    leftInner k μ₁ (μ₂ - μ₃) = leftInner k μ₁ μ₂ - leftInner k μ₁ μ₃ := by
  rw [sub_eq_add_neg, leftInner_add_right, leftInner_neg_right, sub_eq_add_neg]

theorem leftInner_zsmul_left (k : Fin 5 → ℕ) (z : ℤ) (μ₁ μ₂ : LeftVec) :
    leftInner k (z • μ₁) μ₂ = (z : ℚ) * leftInner k μ₁ μ₂ := by
  simp only [leftInner_def, zsmul_q, zsmul_lam, zsmul_qL, zsmul_sL, Pi.smul_apply, zsmul_eq_mul,
    Int.cast_mul, Int.cast_id]
  have h1 : ∑ a : Fin 2, ((z : ℚ) * μ₁.lam a) * μ₂.lam a =
      (z : ℚ) * ∑ a : Fin 2, μ₁.lam a * μ₂.lam a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : Fin 5,
        (((z : ℚ) * (μ₁.qL i : ℚ)) * (μ₂.qL i : ℚ) / ((k i : ℚ) + 2) -
          ((z : ℚ) * (μ₁.sL i : ℚ)) * (μ₂.sL i : ℚ) / 2) =
      (z : ℚ) * ∑ i : Fin 5,
        (((μ₁.qL i : ℚ) * (μ₂.qL i : ℚ)) / ((k i : ℚ) + 2) -
          ((μ₁.sL i : ℚ) * (μ₂.sL i : ℚ)) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  ring

theorem leftInner_zsmul_right (k : Fin 5 → ℕ) (z : ℤ) (μ₁ μ₂ : LeftVec) :
    leftInner k μ₁ (z • μ₂) = (z : ℚ) * leftInner k μ₁ μ₂ := by
  rw [leftInner_symm k μ₁ (z • μ₂), leftInner_zsmul_left, leftInner_symm k μ₂ μ₁]

/-- Construct a `LeftVec` from ghost picture `q`, `D_2` weight `lam`, and five minimal-model
labels `x i`. -/
def ofLabels (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) : LeftVec where
  q := q
  lam := lam
  qL i := (x i).q
  sL i := (x i).s

@[simp]
theorem ofLabels_q (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k q lam x).q = q := by rfl

@[simp]
theorem ofLabels_lam (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k q lam x).lam = lam := by rfl

@[simp]
theorem ofLabels_qL (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (i : Fin 5) :
    (ofLabels k q lam x).qL i = (x i).q := by rfl

@[simp]
theorem ofLabels_sL (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (i : Fin 5) :
    (ofLabels k q lam x).sL i = (x i).s := by rfl

@[simp]
theorem leftQ_ofLabels (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k q lam x).leftQ k = ∑ i : Fin 5, (x i).charge := by
  rw [leftQ_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [N2MinimalModelLabel.charge_def, ofLabels_qL, ofLabels_sL]

/-- Mutual locality of two left-moving vectors (`μ₁ · μ₂ ∈ ℤ`). -/
def MutuallyLocal (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) : Prop :=
  ∃ z : ℤ, leftInner k μ₁ μ₂ = z

theorem mutuallyLocal_def (k : Fin 5 → ℕ) (μ₁ μ₂ : LeftVec) :
    MutuallyLocal k μ₁ μ₂ = (∃ z : ℤ, leftInner k μ₁ μ₂ = z) := by rfl

theorem mutuallyLocal_symm {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k μ₂ μ₁ := by
  rwa [mutuallyLocal_def, leftInner_symm]

theorem mutuallyLocal_add_left {k : Fin 5 → ℕ} {μ₁ μ₂ μ₃ : LeftVec}
    (h₁ : MutuallyLocal k μ₁ μ₃) (h₂ : MutuallyLocal k μ₂ μ₃) :
    MutuallyLocal k (μ₁ + μ₂) μ₃ := by
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  refine ⟨z₁ + z₂, ?_⟩
  rw [leftInner_add_left, hz₁, hz₂, Int.cast_add]

theorem mutuallyLocal_neg_left {k : Fin 5 → ℕ} {μ₁ μ₂ : LeftVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k (-μ₁) μ₂ := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [leftInner_neg_left, hz, Int.cast_neg]⟩

theorem mutuallyLocal_zsmul_left {k : Fin 5 → ℕ} (c : ℤ) {μ₁ μ₂ : LeftVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k (c • μ₁) μ₂ := by
  obtain ⟨z, hz⟩ := h
  exact ⟨c * z, by rw [leftInner_zsmul_left, hz, Int.cast_mul]⟩

end LeftVec

end LeftVecSection

/-! ### 4. Right Vertex Vectors `μ_R = (vec(η), vec(Λ), vec(q_R), vec(s_R))` -/

section RightVecSection

/-- Right-moving vertex charge/weight label `μ_R = (vec(η), vec(Λ), vec(q_R), vec(s_R))`
representing the 2D CFT vertex operator `\bar{V}^{\vec{l}}_{\vec{\mu}_R}(\bar{z})`
(`version_14.tex:523–536`) through the exact `E_8`, `SO(10)`, and internal `N = 2` charge/sector
invariants governing conformal weights, gauge consistency, `RightGSO`, and monodromy pairings (see
`RightVec.ofLabels` for full minimal-model `(l, q, s)` labels). -/
@[ext]
structure RightVec where
  /-- `E_8` root lattice vector `vec(η)`. -/
  eta : Fin 8 → ℚ
  /-- `SO(10)` weight vector `vec(Λ) ∈ D_5^∨`. -/
  lamR : Fin 5 → ℚ
  /-- Internal `U(1)` charge integers `vec(q_R)`. -/
  qR : Fin 5 → ℤ
  /-- Internal fermion-sector integers `vec(s_R)`. -/
  sR : Fin 5 → ℤ

namespace RightVec

instance instAddCommGroup : AddCommGroup RightVec where
  zero := ⟨0, 0, 0, 0⟩
  neg μ := ⟨-μ.eta, -μ.lamR, -μ.qR, -μ.sR⟩
  add μ₁ μ₂ := ⟨μ₁.eta + μ₂.eta, μ₁.lamR + μ₂.lamR, μ₁.qR + μ₂.qR, μ₁.sR + μ₂.sR⟩
  sub μ₁ μ₂ := ⟨μ₁.eta - μ₂.eta, μ₁.lamR - μ₂.lamR, μ₁.qR - μ₂.qR, μ₁.sR - μ₂.sR⟩
  nsmul n μ := ⟨n • μ.eta, n • μ.lamR, n • μ.qR, n • μ.sR⟩
  zsmul z μ := ⟨z • μ.eta, z • μ.lamR, z • μ.qR, z • μ.sR⟩
  add_assoc _ _ _ := by ext : 1 <;> exact add_assoc _ _ _
  zero_add _ := by ext : 1 <;> exact zero_add _
  add_zero _ := by ext : 1 <;> exact add_zero _
  nsmul_zero _ := by ext : 1 <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext : 1 <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext : 1 <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext : 1 <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext : 1 <;> exact neg_add_cancel _
  add_comm _ _ := by ext : 1 <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext : 1 <;> exact sub_eq_add_neg _ _

instance instInhabited : Inhabited RightVec := ⟨0⟩

instance instModuleInt : Module ℤ RightVec where
  one_smul _ := by ext : 1 <;> exact one_smul _ _
  mul_smul _ _ _ := by ext : 1 <;> exact mul_smul _ _ _
  smul_zero _ := by ext : 1 <;> exact smul_zero _
  smul_add _ _ _ := by ext : 1 <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext : 1 <;> exact add_smul _ _ _
  zero_smul _ := by ext : 1 <;> exact zero_smul ℤ _

@[simp] theorem zero_eta : (0 : RightVec).eta = 0 := by rfl
@[simp] theorem zero_lamR : (0 : RightVec).lamR = 0 := by rfl
@[simp] theorem zero_qR : (0 : RightVec).qR = 0 := by rfl
@[simp] theorem zero_sR : (0 : RightVec).sR = 0 := by rfl
@[simp] theorem add_eta (μ₁ μ₂ : RightVec) : (μ₁ + μ₂).eta = μ₁.eta + μ₂.eta := by rfl
@[simp] theorem add_lamR (μ₁ μ₂ : RightVec) : (μ₁ + μ₂).lamR = μ₁.lamR + μ₂.lamR := by rfl
@[simp] theorem add_qR (μ₁ μ₂ : RightVec) : (μ₁ + μ₂).qR = μ₁.qR + μ₂.qR := by rfl
@[simp] theorem add_sR (μ₁ μ₂ : RightVec) : (μ₁ + μ₂).sR = μ₁.sR + μ₂.sR := by rfl
@[simp] theorem neg_eta (μ : RightVec) : (-μ).eta = -μ.eta := by rfl
@[simp] theorem neg_lamR (μ : RightVec) : (-μ).lamR = -μ.lamR := by rfl
@[simp] theorem neg_qR (μ : RightVec) : (-μ).qR = -μ.qR := by rfl
@[simp] theorem neg_sR (μ : RightVec) : (-μ).sR = -μ.sR := by rfl
@[simp] theorem sub_eta (μ₁ μ₂ : RightVec) : (μ₁ - μ₂).eta = μ₁.eta - μ₂.eta := by rfl
@[simp] theorem sub_lamR (μ₁ μ₂ : RightVec) : (μ₁ - μ₂).lamR = μ₁.lamR - μ₂.lamR := by rfl
@[simp] theorem sub_qR (μ₁ μ₂ : RightVec) : (μ₁ - μ₂).qR = μ₁.qR - μ₂.qR := by rfl
@[simp] theorem sub_sR (μ₁ μ₂ : RightVec) : (μ₁ - μ₂).sR = μ₁.sR - μ₂.sR := by rfl
@[simp] theorem zsmul_eta (z : ℤ) (μ : RightVec) : (z • μ).eta = z • μ.eta := by rfl
@[simp] theorem zsmul_lamR (z : ℤ) (μ : RightVec) : (z • μ).lamR = z • μ.lamR := by rfl
@[simp] theorem zsmul_qR (z : ℤ) (μ : RightVec) : (z • μ).qR = z • μ.qR := by rfl
@[simp] theorem zsmul_sR (z : ℤ) (μ : RightVec) : (z • μ).sR = z • μ.sR := by rfl

/-- Total internal right `U(1)` charge `Q_R = ∑_{i=1}^5 (q_R^i / (k_i + 2) - s_R^i / 2)`. -/
def rightQ (k : Fin 5 → ℕ) (μ : RightVec) : ℚ :=
  ∑ i : Fin 5, ((μ.qR i : ℚ) / ((k i : ℚ) + 2) - (μ.sR i : ℚ) / 2)

theorem rightQ_def (k : Fin 5 → ℕ) (μ : RightVec) :
    μ.rightQ k = ∑ i : Fin 5, ((μ.qR i : ℚ) / ((k i : ℚ) + 2) - (μ.sR i : ℚ) / 2) := by rfl

/-- Right mutual-locality bilinear pairing:
`μ₁ · μ₂ = vec(η₁) · vec(η₂) + vec(Λ₁) · vec(Λ₂) - (1/2) ∑_i (q₁^i q₂^i/(k_i+2) - s₁^i s₂^i/2)`.
-/
def rightInner (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) : ℚ :=
  (∑ I : Fin 8, μ₁.eta I * μ₂.eta I) + (∑ α : Fin 5, μ₁.lamR α * μ₂.lamR α) -
    (1 / 2 : ℚ) * ∑ i : Fin 5,
      (((μ₁.qR i : ℚ) * (μ₂.qR i : ℚ)) / ((k i : ℚ) + 2) -
        ((μ₁.sR i : ℚ) * (μ₂.sR i : ℚ)) / 2)

theorem rightInner_def (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) :
    rightInner k μ₁ μ₂ =
      (∑ I : Fin 8, μ₁.eta I * μ₂.eta I) + (∑ α : Fin 5, μ₁.lamR α * μ₂.lamR α) -
        (1 / 2 : ℚ) * ∑ i : Fin 5,
          (((μ₁.qR i : ℚ) * (μ₂.qR i : ℚ)) / ((k i : ℚ) + 2) -
            ((μ₁.sR i : ℚ) * (μ₂.sR i : ℚ)) / 2) := by rfl

theorem rightInner_symm (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) :
    rightInner k μ₁ μ₂ = rightInner k μ₂ μ₁ := by
  simp only [rightInner_def]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem rightInner_zero_left (k : Fin 5 → ℕ) (μ : RightVec) : rightInner k 0 μ = 0 := by
  simp [rightInner_def]

@[simp]
theorem rightInner_zero_right (k : Fin 5 → ℕ) (μ : RightVec) : rightInner k μ 0 = 0 := by
  simp [rightInner_def]

theorem rightInner_add_left (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : RightVec) :
    rightInner k (μ₁ + μ₂) μ₃ = rightInner k μ₁ μ₃ + rightInner k μ₂ μ₃ := by
  simp only [rightInner_def, add_eta, add_lamR, add_qR, add_sR, Pi.add_apply, Int.cast_add]
  have h1 : ∑ I : Fin 8, (μ₁.eta I + μ₂.eta I) * μ₃.eta I =
      (∑ I : Fin 8, μ₁.eta I * μ₃.eta I) + ∑ I : Fin 8, μ₂.eta I * μ₃.eta I := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : ∑ α : Fin 5, (μ₁.lamR α + μ₂.lamR α) * μ₃.lamR α =
      (∑ α : Fin 5, μ₁.lamR α * μ₃.lamR α) + ∑ α : Fin 5, μ₂.lamR α * μ₃.lamR α := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h3 : ∑ i : Fin 5,
        (((μ₁.qR i : ℚ) + (μ₂.qR i : ℚ)) * (μ₃.qR i : ℚ) / ((k i : ℚ) + 2) -
          ((μ₁.sR i : ℚ) + (μ₂.sR i : ℚ)) * (μ₃.sR i : ℚ) / 2) =
      (∑ i : Fin 5,
        ((μ₁.qR i : ℚ) * (μ₃.qR i : ℚ) / ((k i : ℚ) + 2) -
          (μ₁.sR i : ℚ) * (μ₃.sR i : ℚ) / 2)) +
      (∑ i : Fin 5,
        ((μ₂.qR i : ℚ) * (μ₃.qR i : ℚ) / ((k i : ℚ) + 2) -
          (μ₂.sR i : ℚ) * (μ₃.sR i : ℚ) / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]
  ring

theorem rightInner_add_right (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : RightVec) :
    rightInner k μ₁ (μ₂ + μ₃) = rightInner k μ₁ μ₂ + rightInner k μ₁ μ₃ := by
  rw [rightInner_symm k μ₁ (μ₂ + μ₃), rightInner_add_left, rightInner_symm k μ₂ μ₁,
    rightInner_symm k μ₃ μ₁]

theorem rightInner_neg_left (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) :
    rightInner k (-μ₁) μ₂ = -rightInner k μ₁ μ₂ := by
  simp only [rightInner_def, neg_eta, neg_lamR, neg_qR, neg_sR, Pi.neg_apply, Int.cast_neg]
  have h1 : ∑ I : Fin 8, -μ₁.eta I * μ₂.eta I = -∑ I : Fin 8, μ₁.eta I * μ₂.eta I := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ α : Fin 5, -μ₁.lamR α * μ₂.lamR α = -∑ α : Fin 5, μ₁.lamR α * μ₂.lamR α := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have h3 : ∑ i : Fin 5,
        ((-(μ₁.qR i : ℚ) * (μ₂.qR i : ℚ)) / ((k i : ℚ) + 2) -
          (-(μ₁.sR i : ℚ) * (μ₂.sR i : ℚ)) / 2) =
      -∑ i : Fin 5,
        (((μ₁.qR i : ℚ) * (μ₂.qR i : ℚ)) / ((k i : ℚ) + 2) -
          ((μ₁.sR i : ℚ) * (μ₂.sR i : ℚ)) / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]
  ring

theorem rightInner_neg_right (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) :
    rightInner k μ₁ (-μ₂) = -rightInner k μ₁ μ₂ := by
  rw [rightInner_symm k μ₁ (-μ₂), rightInner_neg_left, rightInner_symm k μ₂ μ₁]

theorem rightInner_sub_left (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : RightVec) :
    rightInner k (μ₁ - μ₂) μ₃ = rightInner k μ₁ μ₃ - rightInner k μ₂ μ₃ := by
  rw [sub_eq_add_neg, rightInner_add_left, rightInner_neg_left, sub_eq_add_neg]

theorem rightInner_sub_right (k : Fin 5 → ℕ) (μ₁ μ₂ μ₃ : RightVec) :
    rightInner k μ₁ (μ₂ - μ₃) = rightInner k μ₁ μ₂ - rightInner k μ₁ μ₃ := by
  rw [sub_eq_add_neg, rightInner_add_right, rightInner_neg_right, sub_eq_add_neg]

theorem rightInner_zsmul_left (k : Fin 5 → ℕ) (z : ℤ) (μ₁ μ₂ : RightVec) :
    rightInner k (z • μ₁) μ₂ = (z : ℚ) * rightInner k μ₁ μ₂ := by
  simp only [rightInner_def, zsmul_eta, zsmul_lamR, zsmul_qR, zsmul_sR, Pi.smul_apply,
    zsmul_eq_mul, Int.cast_mul, Int.cast_id]
  have h1 : ∑ I : Fin 8, ((z : ℚ) * μ₁.eta I) * μ₂.eta I =
      (z : ℚ) * ∑ I : Fin 8, μ₁.eta I * μ₂.eta I := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ α : Fin 5, ((z : ℚ) * μ₁.lamR α) * μ₂.lamR α =
      (z : ℚ) * ∑ α : Fin 5, μ₁.lamR α * μ₂.lamR α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ i : Fin 5,
        (((z : ℚ) * (μ₁.qR i : ℚ)) * (μ₂.qR i : ℚ) / ((k i : ℚ) + 2) -
          ((z : ℚ) * (μ₁.sR i : ℚ)) * (μ₂.sR i : ℚ) / 2) =
      (z : ℚ) * ∑ i : Fin 5,
        (((μ₁.qR i : ℚ) * (μ₂.qR i : ℚ)) / ((k i : ℚ) + 2) -
          ((μ₁.sR i : ℚ) * (μ₂.sR i : ℚ)) / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

theorem rightInner_zsmul_right (k : Fin 5 → ℕ) (z : ℤ) (μ₁ μ₂ : RightVec) :
    rightInner k μ₁ (z • μ₂) = (z : ℚ) * rightInner k μ₁ μ₂ := by
  rw [rightInner_symm k μ₁ (z • μ₂), rightInner_zsmul_left, rightInner_symm k μ₂ μ₁]

/-- Construct a `RightVec` from `E_8` vector `eta`, `D_5` weight `lamR`, and five minimal-model
labels `x i`. -/
def ofLabels (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) : RightVec where
  eta := eta
  lamR := lamR
  qR i := (x i).q
  sR i := (x i).s

@[simp]
theorem ofLabels_eta (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k eta lamR x).eta = eta := by rfl

@[simp]
theorem ofLabels_lamR (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k eta lamR x).lamR = lamR := by rfl

@[simp]
theorem ofLabels_qR (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (i : Fin 5) :
    (ofLabels k eta lamR x).qR i = (x i).q := by rfl

@[simp]
theorem ofLabels_sR (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (i : Fin 5) :
    (ofLabels k eta lamR x).sR i = (x i).s := by rfl

@[simp]
theorem rightQ_ofLabels (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) :
    (ofLabels k eta lamR x).rightQ k = ∑ i : Fin 5, (x i).charge := by
  rw [rightQ_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [N2MinimalModelLabel.charge_def, ofLabels_qR, ofLabels_sR]

/-- Mutual locality of two right-moving vectors (`μ₁ · μ₂ ∈ ℤ`). -/
def MutuallyLocal (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) : Prop :=
  ∃ z : ℤ, rightInner k μ₁ μ₂ = z

theorem mutuallyLocal_def (k : Fin 5 → ℕ) (μ₁ μ₂ : RightVec) :
    MutuallyLocal k μ₁ μ₂ = (∃ z : ℤ, rightInner k μ₁ μ₂ = z) := by rfl

theorem mutuallyLocal_symm {k : Fin 5 → ℕ} {μ₁ μ₂ : RightVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k μ₂ μ₁ := by
  rwa [mutuallyLocal_def, rightInner_symm]

theorem mutuallyLocal_add_left {k : Fin 5 → ℕ} {μ₁ μ₂ μ₃ : RightVec}
    (h₁ : MutuallyLocal k μ₁ μ₃) (h₂ : MutuallyLocal k μ₂ μ₃) :
    MutuallyLocal k (μ₁ + μ₂) μ₃ := by
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  exact ⟨z₁ + z₂, by rw [rightInner_add_left, hz₁, hz₂, Int.cast_add]⟩

theorem mutuallyLocal_neg_left {k : Fin 5 → ℕ} {μ₁ μ₂ : RightVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k (-μ₁) μ₂ := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [rightInner_neg_left, hz, Int.cast_neg]⟩

theorem mutuallyLocal_zsmul_left {k : Fin 5 → ℕ} (c : ℤ) {μ₁ μ₂ : RightVec}
    (h : MutuallyLocal k μ₁ μ₂) : MutuallyLocal k (c • μ₁) μ₂ := by
  obtain ⟨z, hz⟩ := h
  exact ⟨c * z, by rw [rightInner_zsmul_left, hz, Int.cast_mul]⟩

end RightVec

end RightVecSection

/-! ### 5. Full Physical Vertex Pairing -/

section FullVertex

/-- Full-vertex monodromy pairing `μ_{L1} · μ_{L2} - μ_{R1} · μ_{R2}`. -/
def fullInner (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec) (μR₁ μR₂ : RightVec) : ℚ :=
  LeftVec.leftInner k μL₁ μL₂ - RightVec.rightInner k μR₁ μR₂

theorem fullInner_def (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec) (μR₁ μR₂ : RightVec) :
    fullInner k μL₁ μL₂ μR₁ μR₂ =
      LeftVec.leftInner k μL₁ μL₂ - RightVec.rightInner k μR₁ μR₂ := by rfl

theorem fullInner_symm (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec) (μR₁ μR₂ : RightVec) :
    fullInner k μL₁ μL₂ μR₁ μR₂ = fullInner k μL₂ μL₁ μR₂ μR₁ := by
  rw [fullInner_def, fullInner_def, LeftVec.leftInner_symm, RightVec.rightInner_symm]

/-- Full mutual locality `(μ_{L1} · μ_{L2} - μ_{R1} · μ_{R2}) ∈ ℤ`. -/
def MutuallyLocalFull (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec) (μR₁ μR₂ : RightVec) : Prop :=
  ∃ z : ℤ, fullInner k μL₁ μL₂ μR₁ μR₂ = z

theorem mutuallyLocalFull_def (k : Fin 5 → ℕ) (μL₁ μL₂ : LeftVec) (μR₁ μR₂ : RightVec) :
    MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂ = (∃ z : ℤ, fullInner k μL₁ μL₂ μR₁ μR₂ = z) := by rfl

theorem mutuallyLocalFull_symm {k : Fin 5 → ℕ} {μL₁ μL₂ : LeftVec} {μR₁ μR₂ : RightVec}
    (h : MutuallyLocalFull k μL₁ μL₂ μR₁ μR₂) :
    MutuallyLocalFull k μL₂ μL₁ μR₂ μR₁ := by
  rwa [mutuallyLocalFull_def, fullInner_symm]

end FullVertex

end Papers.arxiv_2406_15144
