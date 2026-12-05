module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruddarraju Amrutha, Pratyusha
   Chattopadhyay, "Equality of elementary symplectic group and symplectic group",
   arXiv:2412.10696, https://arxiv.org/abs/2412.10696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.GeneralLinearGroup.EuclideanRowReduction
public import PaperLib.LinearAlgebra.GeneralLinearGroup.SuslinElementary
public import PaperLib.LinearAlgebra.SymplecticGroup.FormPreserving
public import PaperLib.LinearAlgebra.SymplecticGroup.ElementaryTransvection
public import PaperLib.LinearAlgebra.SymplecticGroup.RelativeElementary
public import Mathlib.Data.ZMod.Basic

/-!
# Preliminaries: Elementary, Symplectic, and Vaserstein Groups

Section 2 definitions and preliminary lemmas for Amrutha–Chattopadhyay (`arXiv:2412.10696`):
unimodular rows, elementary linear and symplectic groups, `1 ⊥ ε` stabilization, alternating
block decomposition, Vaserstein generators, and a `ZMod 2` skew-non-alternating counterexample.
Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10696

open Matrix Matrix.GeneralLinearGroup

/-! ## 1. Unimodular rows and elementary linear groups -/

section UnimodularAndElementary

/-- The set of unimodular vectors of length `n` over a commutative ring `R`. -/
def Um (n : ℕ) (R : Type*) [CommRing R] : Set (Fin n → R) := {v | Module.IsUnimodular R v}
theorem Um_def (n : ℕ) (R : Type*) [CommRing R] : Um n R = {v | Module.IsUnimodular R v} := by rfl
@[simp] theorem mem_Um_iff {n : ℕ} {R : Type*} [CommRing R] {v : Fin n → R} :
    v ∈ Um n R ↔ ∃ w : Fin n → R, v ⬝ᵥ w = 1 := by
  rw [Um_def, Set.mem_ofPred_eq, ← isRightUnimodularRow_iff_isUnimodular, isRightUnimodularRow_iff]
/-- The elementary linear group `E_n(R) ≤ GL_n(R)`. -/
def E (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) :=
  TauCeti.elementarySubgroup (Fin n) R
theorem E_def (n : ℕ) (R : Type*) [CommRing R] : E n R = TauCeti.elementarySubgroup (Fin n) R := by
  rfl
@[simp] theorem mem_E_iff {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin n) R} :
    g ∈ E n R ↔ g ∈ TauCeti.elementarySubgroup (Fin n) R := Iff.rfl
/-- The ideal elementary linear subgroup `E_n(I) ≤ GL_n(R)`. -/
def EIdeal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) : Subgroup (GL (Fin n) R) :=
  elementaryIdealSubgroup (Fin n) I
theorem EIdeal_def (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    EIdeal n I = elementaryIdealSubgroup (Fin n) I := by rfl
@[simp] theorem mem_EIdeal_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : GL (Fin n) R} : g ∈ EIdeal n I ↔ g ∈ elementaryIdealSubgroup (Fin n) I := Iff.rfl
/-- The relative elementary linear group `E_n(R, I) ≤ GL_n(R)`. -/
def ERel (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) : Subgroup (GL (Fin n) R) :=
  relElementarySubgroup (Fin n) R I
theorem ERel_def (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) :
    ERel n R I = relElementarySubgroup (Fin n) R I := by rfl
@[simp] theorem mem_ERel_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R} {g : GL (Fin n) R} :
    g ∈ ERel n R I ↔ g ∈ relElementarySubgroup (Fin n) R I := Iff.rfl

end UnimodularAndElementary

/-! ## 2. Symplectic groups, congruence subgroups, and elementary symplectic groups -/

section SymplecticGroups

/-- The standard `2n × 2n` block-diagonal skew-symmetric symplectic matrix `ψ_n`. -/
def psiMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  symplecticBlockDiag n R
theorem psiMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    psiMatrix n R = symplecticBlockDiag n R := by rfl
@[simp] theorem psiMatrix_apply {n : ℕ} {R : Type*} [CommRing R] (i j : Fin (2 * n)) :
    psiMatrix n R i j = symplecticBlockDiag n R i j := by rfl
/-- The standard symplectic group `Sp_{2n}(R) ≤ GL_{2n}(R)`. -/
def SpStd (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin (2 * n)) R) :=
  stdSymplecticSubgroup n R
theorem SpStd_def (n : ℕ) (R : Type*) [CommRing R] : SpStd n R = stdSymplecticSubgroup n R := by rfl
/-- The form-preserving symplectic group `Sp_φ(R) ≤ GL_{2n}(R)`. -/
def SpPhi (n : ℕ) (R : Type*) [CommRing R] (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    Subgroup (GL (Fin (2 * n)) R) := formPreservingSubgroup φ
theorem SpPhi_def (n : ℕ) (R : Type*) [CommRing R] (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    SpPhi n R φ = formPreservingSubgroup φ := by rfl
@[simp] theorem mem_SpPhi_iff {n : ℕ} {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} {g : GL (Fin (2 * n)) R} :
    g ∈ SpPhi n R φ ↔ (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)ᵀ * φ *
      (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = φ := mem_formPreservingSubgroup_iff
@[simp] theorem mem_SpStd_iff {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin (2 * n)) R} :
    g ∈ SpStd n R ↔ (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)ᵀ * psiMatrix n R *
      (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = psiMatrix n R := by
  rw [SpStd_def, psiMatrix_def]; exact mem_stdSymplecticSubgroup_iff
/-- The principal congruence subgroup `Sp_φ(R, I) ≤ Sp_φ(R)`. -/
def SpPhiRel (n : ℕ) (R : Type*) [CommRing R] (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) := formCongruenceSubgroup φ I
theorem SpPhiRel_def (n : ℕ) (R : Type*) [CommRing R] (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (I : Ideal R) : SpPhiRel n R φ I = formCongruenceSubgroup φ I := by rfl
@[simp] theorem mem_SpPhiRel_iff {n : ℕ} {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} {I : Ideal R} {g : GL (Fin (2 * n)) R} :
    g ∈ SpPhiRel n R φ I ↔
      g ∈ SpPhi n R φ ∧ GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 :=
  mem_formCongruenceSubgroup_iff
/-- The principal congruence subgroup `Sp_{2n}(R, I) ≤ Sp_{2n}(R)`. -/
def SpStdRel (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) :=
  SpPhiRel n R (psiMatrix n R) I
theorem SpStdRel_def (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) :
    SpStdRel n R I = SpPhiRel n R (psiMatrix n R) I := by rfl
@[simp] theorem mem_SpStdRel_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : GL (Fin (2 * n)) R} : g ∈ SpStdRel n R I ↔
    g ∈ SpStd n R ∧ GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  rw [SpStdRel_def, mem_SpPhiRel_iff, SpPhi_def, psiMatrix_def, SpStd_def,
    stdSymplecticSubgroup_def]
/-- An elementary symplectic transvection unit `se_{ij}(a)` in `GL_{2n}(R)`. -/
def seUnit {n : ℕ} {R : Type*} [CommRing R] {i j : Fin (2 * n)} (hij : i ≠ j) (a : R) :
    GL (Fin (2 * n)) R := symplecticElemUnit hij a
theorem seUnit_def {n : ℕ} {R : Type*} [CommRing R] {i j : Fin (2 * n)} (hij : i ≠ j) (a : R) :
    seUnit hij a = symplecticElemUnit hij a := by rfl
@[simp] theorem coe_seUnit {n : ℕ} {R : Type*} [CommRing R] {i j : Fin (2 * n)} (hij : i ≠ j)
    (a : R) : ((seUnit hij a : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R) =
      symplecticElemMatrix hij a := coe_symplecticElemUnit hij a
/-- The standard elementary symplectic group `ESp_{2n}(R) ≤ GL_{2n}(R)`. -/
def ESpStd (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin (2 * n)) R) :=
  symplecticElemSubgroup n R
theorem ESpStd_def (n : ℕ) (R : Type*) [CommRing R] :
    ESpStd n R = symplecticElemSubgroup n R := by rfl
@[simp] theorem mem_ESpStd_iff {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin (2 * n)) R} :
    g ∈ ESpStd n R ↔ g ∈ symplecticElemSubgroup n R := Iff.rfl
/-- The ideal elementary symplectic subgroup `ESp_{2n}(I) ≤ GL_{2n}(R)`. -/
def ESpStdIdeal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) :=
  symplecticElemIdealSubgroup n I
theorem ESpStdIdeal_def (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    ESpStdIdeal n I = symplecticElemIdealSubgroup n I := by rfl
@[simp] theorem mem_ESpStdIdeal_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : GL (Fin (2 * n)) R} :
    g ∈ ESpStdIdeal n I ↔ g ∈ symplecticElemIdealSubgroup n I := Iff.rfl
/-- The relative elementary symplectic group `ESp_{2n}(R, I) ≤ GL_{2n}(R)`. -/
def ESpStdRel (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) :=
  relSymplecticElemSubgroup n R I
theorem ESpStdRel_def (n : ℕ) (R : Type*) [CommRing R] (I : Ideal R) :
    ESpStdRel n R I = relSymplecticElemSubgroup n R I := by rfl
@[simp] theorem mem_ESpStdRel_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : GL (Fin (2 * n)) R} :
    g ∈ ESpStdRel n R I ↔ g ∈ relSymplecticElemSubgroup n R I := Iff.rfl
/-- Condition `R = 2R` that multiplication by `2` is surjective on `R`. -/
def TwoMulSurjective (R : Type*) [CommRing R] : Prop := ∀ a : R, ∃ b : R, 2 * b = a
theorem twoMulSurjective_def (R : Type*) [CommRing R] :
    TwoMulSurjective R = ∀ a : R, ∃ b : R, 2 * b = a := by rfl
/-- Surjectivity of `2 * ·` on a commutative ring `R` is equivalent to `IsUnit (2 : R)`. -/
@[simp] theorem twoMulSurjective_iff_isUnit {R : Type*} [CommRing R] :
    TwoMulSurjective R ↔ IsUnit (2 : R) := by
  refine ⟨fun h ↦ let ⟨b, hb⟩ := h 1; isUnit_iff_exists_inv.mpr ⟨b, hb⟩, fun ⟨u, hu⟩ a ↦ ?_⟩
  exact ⟨(u⁻¹ : Rˣ) * a, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
/-- For every commutative ring `R` and `n ≥ 1`, `ESpStdRel n R I` is the normal closure in
`ESpStd n R` of `{se_{1,0}(x) | x ∈ I}` unconditionally (with or without `TwoMulSurjective R`). -/
theorem remark_2_1_relSymplecticElemSubgroup_single {n : ℕ} (hn : 1 ≤ n) (R : Type*)
    [CommRing R] (I : Ideal R) : ESpStdRel n R I = Subgroup.normalClosureIn
      (Subgroup.closure {g | ∃ x ∈ I, seUnit
        (show (⟨1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]) x = g})
      (ESpStd n R) := relSymplecticElemSubgroup_eq_normalClosureIn_single hn R I

end SymplecticGroups

/-! ## 3. Head-tail stabilization `1 ⊥ ε` -/

section OnePerp
variable {n : ℕ} {R : Type*} [CommRing R]

/-- Head-tail block stabilization `1 ⊥ M` from `(2n - 1) × (2n - 1)` to `2n × 2n` matrices. -/
def onePerp (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (blockOneLeft M).reindex (finCongr (by omega)) (finCongr (by omega))
theorem onePerp_def (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    onePerp hn M = (blockOneLeft M).reindex (finCongr (by omega)) (finCongr (by omega)) := by rfl
/-- Group homomorphism `ε ↦ 1 ⊥ ε` from `GL (Fin (2n - 1)) R` to `GL (Fin (2n)) R`. -/
def onePerpGL (hn : 1 ≤ n) : GL (Fin (2 * n - 1)) R →* GL (Fin (2 * n)) R :=
  (Equiv.reindexGL (finCongr (by omega)) R).toMonoidHom.comp (blockOneLeftGL (2 * n - 1))
theorem onePerpGL_def (hn : 1 ≤ n) : onePerpGL (R := R) hn =
    (Equiv.reindexGL (finCongr (by omega)) R).toMonoidHom.comp (blockOneLeftGL (2 * n - 1)) := by
  rfl
@[simp] theorem coe_onePerpGL (hn : 1 ≤ n) (ε : GL (Fin (2 * n - 1)) R) :
    ((onePerpGL hn ε : GL (Fin (2 * n)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R) =
      onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) := by
  rw [onePerpGL_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.coe_reindexGL,
    coe_blockOneLeftGL, onePerp_def]; rfl
@[simp] theorem onePerp_zero_zero (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    onePerp hn M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  rw [onePerp_def, reindex_apply, submatrix_apply]; exact blockOneLeft_zero_zero M
@[simp] theorem onePerp_zero_succ (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
    (j : Fin (2 * n - 1)) : onePerp hn M ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
  rw [onePerp_def, reindex_apply, submatrix_apply]; exact blockOneLeft_zero_succ M j
@[simp] theorem onePerp_succ_zero (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
    (i : Fin (2 * n - 1)) : onePerp hn M ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rw [onePerp_def, reindex_apply, submatrix_apply]; exact blockOneLeft_succ_zero M i
@[simp] theorem onePerp_succ_succ (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R)
    (i j : Fin (2 * n - 1)) : onePerp hn M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = M i j := by
  rw [onePerp_def, reindex_apply, submatrix_apply]; exact blockOneLeft_succ_succ M i j
@[simp] theorem onePerp_one (hn : 1 ≤ n) :
    onePerp hn (1 : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) = 1 := by
  rw [onePerp_def, blockOneLeft_one]; ext i j; simp [reindex_apply, Matrix.one_apply]
/-- `onePerp` preserves matrix multiplication. -/
theorem onePerp_mul (hn : 1 ≤ n) (M N : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    onePerp hn (M * N) = onePerp hn M * onePerp hn N := by
  rw [onePerp_def, blockOneLeft_mul]; exact (reindexRingEquiv R _).map_mul _ _
@[simp] theorem onePerp_transpose (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (onePerp hn M)ᵀ = onePerp hn Mᵀ := by simp [onePerp_def]
@[simp] theorem det_onePerp (hn : 1 ≤ n) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (onePerp hn M).det = M.det := by rw [onePerp_def, det_reindex_self, det_blockOneLeft]
@[simp] theorem det_onePerpGL (hn : 1 ≤ n) (ε : GL (Fin (2 * n - 1)) R) :
    GeneralLinearGroup.det (onePerpGL hn ε) = GeneralLinearGroup.det ε :=
  Units.ext (by simp [val_det_apply])
/-- `onePerpGL` is injective. -/
theorem onePerpGL_injective (hn : 1 ≤ n) : Function.Injective (onePerpGL (R := R) hn) :=
  (Equiv.reindexGL (finCongr (by omega)) R).injective.comp (blockOneLeftGL_injective (2 * n - 1))
/-- `onePerpGL` maps `E (2 * n - 1) R` into `E (2 * n) R`. -/
theorem onePerpGL_mem_E (hn : 1 ≤ n) {ε : GL (Fin (2 * n - 1)) R} (hε : ε ∈ E (2 * n - 1) R) :
    onePerpGL hn ε ∈ E (2 * n) R := by
  rw [mem_E_iff, onePerpGL_def, MonoidHom.comp_apply, ← Equiv.map_reindexGL_elementarySubgroup
    (A := R) (finCongr (by omega) : Fin (2 * n - 1 + 1) ≃ Fin (2 * n))]
  exact Subgroup.mem_map_of_mem _ (blockOneLeftGL_mem_elementarySubgroup (mem_E_iff.mp hε))
private theorem reindexGL_mem_relElementarySubgroup {m k : ℕ} (e : Fin m ≃ Fin k) {I : Ideal R}
    {g : GL (Fin m) R} (hg : g ∈ relElementarySubgroup (Fin m) R I) :
    Equiv.reindexGL e R g ∈ relElementarySubgroup (Fin k) R I := by
  have hI : (elementaryIdealSubgroup (Fin m) I).map (Equiv.reindexGL e R).toMonoidHom ≤
      elementaryIdealSubgroup (Fin k) I := by
    rw [Subgroup.map_le_iff_le_comap, elementaryIdealSubgroup_le_iff]; intro i j hij x hx
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Equiv.reindexGL_transvectionUnit]
    exact transvectionUnit_mem_elementaryIdealSubgroup (e.injective.ne hij) hx
  rw [relElementarySubgroup_def] at hg ⊢
  exact (Eq.trans_le (Subgroup.map_normalClosureIn _ _ _) (Subgroup.normalClosureIn_mono hI
    (Equiv.map_reindexGL_elementarySubgroup e).le)) (Subgroup.mem_map_of_mem _ hg)
/-- `onePerpGL` maps `ERel (2 * n - 1) R I` into `ERel (2 * n) R I`. -/
theorem onePerpGL_mem_ERel (hn : 1 ≤ n) {I : Ideal R} {ε : GL (Fin (2 * n - 1)) R}
    (hε : ε ∈ ERel (2 * n - 1) R I) : onePerpGL hn ε ∈ ERel (2 * n) R I := by
  rw [mem_ERel_iff] at hε ⊢; rw [onePerpGL_def, MonoidHom.comp_apply]
  exact reindexGL_mem_relElementarySubgroup (finCongr (by omega))
    (blockOneLeftGL_mem_relElementarySubgroup hε)
@[simp] theorem onePerp_map {S : Type*} [CommRing S] (hn : 1 ≤ n) (f : R →+* S)
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (onePerp hn M).map f = onePerp hn (M.map f) := by
  rw [onePerp_def, onePerp_def, ← blockOneLeft_map f M]; rfl
@[simp] theorem map_onePerpGL {S : Type*} [CommRing S] (hn : 1 ≤ n) (f : R →+* S)
    (ε : GL (Fin (2 * n - 1)) R) : GeneralLinearGroup.map f (onePerpGL hn ε) =
      onePerpGL hn (GeneralLinearGroup.map f ε) := by
  ext i j; simp [GeneralLinearGroup.map_apply, onePerp_def, ← blockOneLeft_map]

end OnePerp

/-! ## 4. Alternating inverse and block decomposition of `φ` -/

section AlternatingDecomposition

private theorem sum_fin_two_mul {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n)
    (f : Fin (2 * n) → M) : ∑ k : Fin (2 * n), f k =
      f ⟨0, by omega⟩ + ∑ k : Fin (2 * n - 1), f ⟨k.val + 1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega) : Fin (2 * n - 1 + 1) ≃ Fin (2 * n)) f,
    Fin.sum_univ_succ]; congr 1

private theorem fin_two_mul_cases {n : ℕ} (hn : 1 ≤ n) (P : Fin (2 * n) → Prop)
    (h0 : P ⟨0, by omega⟩) (hsucc : ∀ i : Fin (2 * n - 1), P ⟨i.val + 1, by omega⟩)
    (i : Fin (2 * n)) : P i := by
  by_cases hi : i.val = 0
  · convert h0 using 1; exact Fin.ext hi
  · convert hsucc ⟨i.val - 1, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)

section PhiRawBlocks
variable {n : ℕ} {R : Type*} (hn : 1 ≤ n) (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
/-- The lower-left column vector `c : Fin (2n - 1) → R` of `φ`. -/
def phiCol : Fin (2 * n - 1) → R := fun i ↦ φ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
theorem phiCol_def :
    phiCol hn φ = fun i : Fin (2 * n - 1) ↦ φ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ := by rfl
@[simp] theorem phiCol_apply (i : Fin (2 * n - 1)) :
    phiCol hn φ i = φ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ := by rfl
/-- The trailing `(2n - 1) × (2n - 1)` principal submatrix `ν` of `φ`. -/
def phiSub : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  φ.submatrix (fun i : Fin (2 * n - 1) ↦ ⟨i.val + 1, by omega⟩)
    (fun j : Fin (2 * n - 1) ↦ ⟨j.val + 1, by omega⟩)
theorem phiSub_def : phiSub hn φ = φ.submatrix (fun i : Fin (2 * n - 1) ↦ ⟨i.val + 1, by omega⟩)
    (fun j : Fin (2 * n - 1) ↦ ⟨j.val + 1, by omega⟩) := by rfl
@[simp] theorem phiSub_apply (i j : Fin (2 * n - 1)) :
    phiSub hn φ i j = φ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl
end PhiRawBlocks

section PhiRingBlocks
variable {n : ℕ} {R : Type*} [CommRing R]

/-- The inverse of an invertible `2n × 2n` alternating matrix over `R` is alternating. -/
theorem isAlternating_inv {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : (φ⁻¹).IsAlternating := by
  rw [isAlternating_iff]; refine ⟨?_, fun i ↦ ?_⟩
  · have hmul : (-(φ⁻¹)ᵀ) * φ = 1 := by
      have hT : (φ⁻¹)ᵀ * φᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv φ hdet, transpose_one]
      rw [hφ.transpose_eq_neg] at hT; simpa [neg_mul, mul_neg, neg_neg] using hT
    rw [← neg_neg (φ⁻¹)ᵀ, ← mul_one (-(φ⁻¹)ᵀ), ← mul_nonsing_inv φ hdet, ← Matrix.mul_assoc, hmul,
      Matrix.one_mul]
  · have hn : 1 ≤ n := by have hi := i.isLt; omega
    let e : Fin (2 * n) ≃ Fin ((2 * n - 1).succ) := finCongr (by omega)
    have hadj : φ.adjugate i i = 0 := by
      rw [show φ.adjugate i i = (reindex e e φ).adjugate (e i) (e i) by
          rw [adjugate_reindex, reindex_apply, submatrix_apply, Equiv.symm_apply_apply],
        adjugate_fin_succ_eq_det_submatrix,
        ((hφ.reindex e).submatrix (e i).succAbove).det_eq_zero_of_odd ⟨n - 1, by
          rw [Fintype.card_fin]; omega⟩, mul_zero]
    rw [nonsing_inv_apply φ hdet, Matrix.smul_apply, hadj, smul_zero]

section InvBlocks
variable (hn : 1 ≤ n) (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
/-- The top-right row vector `d : Fin (2n - 1) → R` of `φ⁻¹`. -/
noncomputable def invPhiCol : Fin (2 * n - 1) → R :=
  fun i ↦ (φ⁻¹) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩
theorem invPhiCol_def : invPhiCol hn φ = fun i ↦ (φ⁻¹) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ := by rfl
@[simp] theorem invPhiCol_apply (i : Fin (2 * n - 1)) :
    invPhiCol hn φ i = (φ⁻¹) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ := by rfl
/-- The trailing `(2n - 1) × (2n - 1)` principal submatrix `μ` of `φ⁻¹`. -/
noncomputable def invPhiSub : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  (φ⁻¹).submatrix (fun i : Fin (2 * n - 1) ↦ ⟨i.val + 1, by omega⟩)
    (fun j : Fin (2 * n - 1) ↦ ⟨j.val + 1, by omega⟩)
theorem invPhiSub_def : invPhiSub hn φ = (φ⁻¹).submatrix
    (fun i : Fin (2 * n - 1) ↦ ⟨i.val + 1, by omega⟩)
    (fun j : Fin (2 * n - 1) ↦ ⟨j.val + 1, by omega⟩) := by rfl
@[simp] theorem invPhiSub_apply (i j : Fin (2 * n - 1)) :
    invPhiSub hn φ i j = (φ⁻¹) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl
end InvBlocks

/-- The trailing principal submatrix `phiSub hn φ` of an alternating matrix `φ` is alternating. -/
theorem isAlternating_phiSub (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) : (phiSub hn φ).IsAlternating := by rw [phiSub_def]; exact hφ.submatrix _
/-- The trailing principal submatrix `invPhiSub hn φ` of `(φ⁻¹)` is alternating. -/
theorem isAlternating_invPhiSub (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : (invPhiSub hn φ).IsAlternating := by
  rw [invPhiSub_def]; exact (isAlternating_inv hφ hdet).submatrix _
/-- Unimodularity pairing `c ⬝ᵥ d = 1` for an invertible alternating matrix `φ`. -/
theorem phiCol_dotProduct_invPhiCol (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : phiCol hn φ ⬝ᵥ invPhiCol hn φ = 1 := by
  have hφInv := isAlternating_inv hφ hdet
  have h00 := congrArg (· ⟨0, by omega⟩ ⟨0, by omega⟩) (mul_nonsing_inv φ hdet)
  rw [Matrix.mul_apply, sum_fin_two_mul hn, Matrix.one_apply_eq, hφ.diag_eq_zero, zero_mul,
    zero_add] at h00
  rw [← h00]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phiCol_apply, invPhiCol_apply, hφ.apply_symm ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩,
    hφInv.apply_symm ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩, neg_mul_neg]
private theorem vecMul_invPhiCol_phiSub (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : vecMul (invPhiCol hn φ) (phiSub hn φ) = 0 := by
  have hφInv := isAlternating_inv hφ hdet; funext j
  have h0j := congrArg (· ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) (nonsing_inv_mul φ hdet)
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨j.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [Matrix.mul_apply, sum_fin_two_mul hn, Matrix.one_apply_ne hne, hφInv.diag_eq_zero, zero_mul,
    zero_add] at h0j; exact h0j
private theorem phiSub_mulVec_invPhiCol (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : phiSub hn φ *ᵥ invPhiCol hn φ = 0 := by
  rw [← neg_neg (phiSub hn φ), ← (isAlternating_phiSub hn hφ).transpose_eq_neg, neg_mulVec,
    mulVec_transpose, vecMul_invPhiCol_phiSub hn hφ hdet, neg_zero]
/-- Orthogonality `(vᵀ ν) ⬝ᵥ d = 0` for any `v : Fin (2n - 1) → R`. -/
theorem vecMul_phiSub_dotProduct_invPhiCol (hn : 1 ≤ n)
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det)
    (v : Fin (2 * n - 1) → R) : vecMul v (phiSub hn φ) ⬝ᵥ invPhiCol hn φ = 0 := by
  rw [← dotProduct_mulVec, phiSub_mulVec_invPhiCol hn hφ hdet, dotProduct_zero]
private theorem invPhiSub_mulVec_phiCol (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) : invPhiSub hn φ *ᵥ phiCol hn φ = 0 := by
  funext i
  have hi0 := congrArg (· ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) (nonsing_inv_mul φ hdet)
  have hne : (⟨i.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  rw [Matrix.mul_apply, sum_fin_two_mul hn, Matrix.one_apply_ne hne, hφ.diag_eq_zero, mul_zero,
    zero_add] at hi0; exact hi0
/-- Orthogonality `c ⬝ᵥ (μ v) = 0` for any `v : Fin (2n - 1) → R`. -/
theorem phiCol_dotProduct_invPhiSub_mulVec (hn : 1 ≤ n)
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) (hdet : IsUnit φ.det)
    (v : Fin (2 * n - 1) → R) : phiCol hn φ ⬝ᵥ (invPhiSub hn φ *ᵥ v) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (isAlternating_invPhiSub hn hφ hdet).transpose_eq_neg,
    neg_mulVec, invPhiSub_mulVec_phiCol hn hφ hdet, neg_zero, zero_dotProduct]
/-- Alternating quadratic vanishing `v ⬝ᵥ (ν v) = 0`. -/
theorem dotProduct_phiSub_mulVec (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (v : Fin (2 * n - 1) → R) : v ⬝ᵥ (phiSub hn φ *ᵥ v) = 0 := by
  simpa [toBilin'_apply'] using (isAlternating_phiSub hn hφ).isAlt_toBilin' v
/-- Alternating quadratic vanishing `v ⬝ᵥ (μ v) = 0`. -/
theorem dotProduct_invPhiSub_mulVec (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hdet : IsUnit φ.det) (v : Fin (2 * n - 1) → R) :
    v ⬝ᵥ (invPhiSub hn φ *ᵥ v) = 0 := by
  simpa [toBilin'_apply'] using (isAlternating_invPhiSub hn hφ hdet).isAlt_toBilin' v

end PhiRingBlocks
end AlternatingDecomposition

/-! ## 5. Vaserstein matrices, units, and elementary symplectic subgroups wrt `φ` -/

section Vaserstein
variable {n : ℕ} {R : Type*}

private def block2x2 (hn : 1 ≤ n) (a : R) (r c : Fin (2 * n - 1) → R)
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (of (Fin.cases (Fin.cases a r) fun i ↦ Fin.cases (c i) (M i))).reindex
    (finCongr (by omega)) (finCongr (by omega))
private theorem block2x2_transpose (hn : 1 ≤ n) (a : R) (r c : Fin (2 * n - 1) → R)
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (block2x2 hn a r c M)ᵀ = block2x2 hn a c r Mᵀ := by
  ext p q; induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]

variable [CommRing R]

private theorem block2x2_mul (hn : 1 ≤ n) (a₁ : R) (r₁ c₁ : Fin (2 * n - 1) → R)
    (M₁ : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) (a₂ : R) (r₂ c₂ : Fin (2 * n - 1) → R)
    (M₂ : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    block2x2 hn a₁ r₁ c₁ M₁ * block2x2 hn a₂ r₂ c₂ M₂ =
      block2x2 hn (a₁ * a₂ + r₁ ⬝ᵥ c₂) (fun j ↦ a₁ * r₂ j + vecMul r₁ M₂ j)
        (fun i ↦ c₁ i * a₂ + (M₁ *ᵥ c₂) i) (vecMulVec c₁ r₂ + M₁ * M₂) := by
  ext p q; rw [Matrix.mul_apply, sum_fin_two_mul hn]
  induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2, mulVec, vecMul, dotProduct, Matrix.mul_apply, vecMulVec_apply]
private theorem block2x2_one (hn : 1 ≤ n) : block2x2 hn (1 : R) 0 0 1 = 1 := by
  ext p q; induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2, Matrix.one_apply, Fin.ext_iff]
private theorem block2x2_map {S : Type*} [CommRing S] (hn : 1 ≤ n) (f : R →+* S) (a : R)
    (r c : Fin (2 * n - 1) → R) (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) :
    (block2x2 hn a r c M).map f = block2x2 hn (f a) (f ∘ r) (f ∘ c) (M.map f) := by
  ext p q; induction p using fin_two_mul_cases hn <;> induction q using fin_two_mul_cases hn <;>
    simp [block2x2]
private theorem map_block2x2_eq_one (hn : 1 ≤ n) {I : Ideal R} {r c : Fin (2 * n - 1) → R}
    {M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R} (hr : ∀ i, r i ∈ I)
    (hc : ∀ i, c i ∈ I) (hM : M.map (Ideal.Quotient.mk I) = 1) :
    (block2x2 hn 1 r c M).map (Ideal.Quotient.mk I) = 1 := by
  have hz (w : Fin (2 * n - 1) → R) (hw : ∀ i, w i ∈ I) :
      Ideal.Quotient.mk I ∘ w = 0 := funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hw i)
  rw [block2x2_map, map_one, hz r hr, hz c hc, hM]; exact block2x2_one hn
private theorem map_unit_block2x2_eq_one (hn : 1 ≤ n) {I : Ideal R} (g : GL (Fin (2 * n)) R)
    {r c : Fin (2 * n - 1) → R} {M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R}
    (hg : (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = block2x2 hn 1 r c M)
    (hr : ∀ i, r i ∈ I) (hc : ∀ i, c i ∈ I) (hM : M.map (Ideal.Quotient.mk I) = 1) :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  apply Units.ext; ext i j
  rw [Units.val_one, GeneralLinearGroup.map_apply, hg]
  exact congrArg (· i j) (map_block2x2_eq_one hn hr hc hM)
private theorem eq_block2x2_of_isAlternating (hn : 1 ≤ n)
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating) :
    φ = block2x2 hn 0 (-phiCol hn φ) (phiCol hn φ) (phiSub hn φ) := by
  ext p q; induction p using fin_two_mul_cases hn with
  | h0 => induction q using fin_two_mul_cases hn with
    | h0 => simp [block2x2, hφ.diag_eq_zero]
    | hsucc j => simp [block2x2, hφ.apply_symm ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩]
  | hsucc i => induction q using fin_two_mul_cases hn <;> simp [block2x2]

section RawMatrices
variable (hn : 1 ≤ n) (φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (v : Fin (2 * n - 1) → R)

/-- The `(2n - 1) × (2n - 1)` matrix `α_φ(v) = I + d vᵀ ν`. -/
noncomputable def vasersteinAlphaMatrix : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  1 + vecMulVec (invPhiCol hn φ) (vecMul v (phiSub hn φ))
theorem vasersteinAlphaMatrix_def : vasersteinAlphaMatrix hn φ v =
    1 + vecMulVec (invPhiCol hn φ) (vecMul v (phiSub hn φ)) := by rfl
@[simp] theorem vasersteinAlphaMatrix_apply (i j : Fin (2 * n - 1)) :
    vasersteinAlphaMatrix hn φ v i j =
      (if i = j then 1 else 0) + invPhiCol hn φ i * vecMul v (phiSub hn φ) j := by
  simp [vasersteinAlphaMatrix_def, Matrix.one_apply, vecMulVec_apply]
/-- The `(2n - 1) × (2n - 1)` matrix `β_φ(v) = I + μ v cᵀ`. -/
noncomputable def vasersteinBetaMatrix : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  1 + vecMulVec (invPhiSub hn φ *ᵥ v) (phiCol hn φ)
theorem vasersteinBetaMatrix_def : vasersteinBetaMatrix hn φ v =
    1 + vecMulVec (invPhiSub hn φ *ᵥ v) (phiCol hn φ) := by rfl
@[simp] theorem vasersteinBetaMatrix_apply (i j : Fin (2 * n - 1)) :
    vasersteinBetaMatrix hn φ v i j =
      (if i = j then 1 else 0) + (invPhiSub hn φ *ᵥ v) i * phiCol hn φ j := by
  simp [vasersteinBetaMatrix_def, Matrix.one_apply, vecMulVec_apply]
/-- Vaserstein's lower-block matrix `C_φ(v) = [[1, 0], [v, α_φ(v)]]`. -/
noncomputable def vasersteinCMatrix : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (of (Fin.cases (Fin.cases 1 0) fun i ↦ Fin.cases (v i)
    (vasersteinAlphaMatrix hn φ v i))).reindex (finCongr (by omega)) (finCongr (by omega))
theorem vasersteinCMatrix_def : vasersteinCMatrix hn φ v = (of (Fin.cases (Fin.cases 1 0) fun i ↦
    Fin.cases (v i) (vasersteinAlphaMatrix hn φ v i))).reindex (finCongr (by omega))
      (finCongr (by omega)) := by rfl
@[simp] theorem vasersteinCMatrix_zero_zero :
    vasersteinCMatrix hn φ v ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [vasersteinCMatrix_def]
@[simp] theorem vasersteinCMatrix_zero_succ (j : Fin (2 * n - 1)) :
    vasersteinCMatrix hn φ v ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
  simp [vasersteinCMatrix_def]
@[simp] theorem vasersteinCMatrix_succ_zero (i : Fin (2 * n - 1)) :
    vasersteinCMatrix hn φ v ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = v i := by
  simp [vasersteinCMatrix_def]
@[simp] theorem vasersteinCMatrix_succ_succ (i j : Fin (2 * n - 1)) :
    vasersteinCMatrix hn φ v ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      vasersteinAlphaMatrix hn φ v i j := by simp [vasersteinCMatrix_def]
/-- Vaserstein's upper-block matrix `R_φ(v) = [[1, vᵀ], [0, β_φ(v)]]`. -/
noncomputable def vasersteinRMatrix : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (of (Fin.cases (Fin.cases 1 v) fun i ↦ Fin.cases 0
    (vasersteinBetaMatrix hn φ v i))).reindex (finCongr (by omega)) (finCongr (by omega))
theorem vasersteinRMatrix_def : vasersteinRMatrix hn φ v = (of (Fin.cases (Fin.cases 1 v) fun i ↦
    Fin.cases 0 (vasersteinBetaMatrix hn φ v i))).reindex (finCongr (by omega))
      (finCongr (by omega)) := by rfl
@[simp] theorem vasersteinRMatrix_zero_zero :
    vasersteinRMatrix hn φ v ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [vasersteinRMatrix_def]
@[simp] theorem vasersteinRMatrix_zero_succ (j : Fin (2 * n - 1)) :
    vasersteinRMatrix hn φ v ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ = v j := by
  simp [vasersteinRMatrix_def]
@[simp] theorem vasersteinRMatrix_succ_zero (i : Fin (2 * n - 1)) :
    vasersteinRMatrix hn φ v ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  simp [vasersteinRMatrix_def]
@[simp] theorem vasersteinRMatrix_succ_succ (i j : Fin (2 * n - 1)) :
    vasersteinRMatrix hn φ v ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      vasersteinBetaMatrix hn φ v i j := by simp [vasersteinRMatrix_def]

end RawMatrices

private theorem vasersteinAlphaMatrix_mulVec_neg (hn : 1 ≤ n)
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (v : Fin (2 * n - 1) → R) : vasersteinAlphaMatrix hn φ v *ᵥ (-v) = -v := by
  rw [vasersteinAlphaMatrix_def, add_mulVec, one_mulVec, vecMulVec_mulVec, show vecMul v
    (phiSub hn φ) ⬝ᵥ (-v) = 0 by rw [dotProduct_neg, ← dotProduct_mulVec,
      dotProduct_phiSub_mulVec hn hφ v, neg_zero], MulOpposite.op_zero, zero_smul, add_zero]

section AltUnits
variable (hn : 1 ≤ n) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
  (hφ : φ.IsAlternating) (hdet : IsUnit φ.det)
include hn hφ hdet

/-- The Vaserstein matrix `α_φ(v)` as an element of `GL (Fin (2n - 1)) R`. -/
noncomputable def vasersteinAlpha (v : Fin (2 * n - 1) → R) : GL (Fin (2 * n - 1)) R :=
  unimodularOrthUnit (invPhiCol hn φ) (vecMul v (phiSub hn φ))
    (vecMul_phiSub_dotProduct_invPhiCol hn hφ hdet v)
theorem vasersteinAlpha_def (v : Fin (2 * n - 1) → R) : vasersteinAlpha hn hφ hdet v =
    unimodularOrthUnit (invPhiCol hn φ) (vecMul v (phiSub hn φ))
      (vecMul_phiSub_dotProduct_invPhiCol hn hφ hdet v) := by rfl
@[simp] theorem coe_vasersteinAlpha (v : Fin (2 * n - 1) → R) :
    (vasersteinAlpha hn hφ hdet v : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) =
      vasersteinAlphaMatrix hn φ v := by
  rw [vasersteinAlpha_def, coe_unimodularOrthUnit, vasersteinAlphaMatrix_def]
/-- The Vaserstein matrix `β_φ(v)` as an element of `GL (Fin (2n - 1)) R`. -/
noncomputable def vasersteinBeta (v : Fin (2 * n - 1) → R) : GL (Fin (2 * n - 1)) R :=
  unimodularOrthUnit (invPhiSub hn φ *ᵥ v) (phiCol hn φ)
    (dotProduct_comm (phiCol hn φ) (invPhiSub hn φ *ᵥ v) ▸
      phiCol_dotProduct_invPhiSub_mulVec hn hφ hdet v)
theorem vasersteinBeta_def (v : Fin (2 * n - 1) → R) : vasersteinBeta hn hφ hdet v =
    unimodularOrthUnit (invPhiSub hn φ *ᵥ v) (phiCol hn φ)
      (dotProduct_comm (phiCol hn φ) (invPhiSub hn φ *ᵥ v) ▸
        phiCol_dotProduct_invPhiSub_mulVec hn hφ hdet v) := by rfl
@[simp] theorem coe_vasersteinBeta (v : Fin (2 * n - 1) → R) :
    (vasersteinBeta hn hφ hdet v : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) =
      vasersteinBetaMatrix hn φ v := by
  rw [vasersteinBeta_def, coe_unimodularOrthUnit, vasersteinBetaMatrix_def]
/-- `vasersteinAlpha hn hφ hdet v` belongs to `E (2 * n - 1) R`. -/
theorem vasersteinAlpha_mem_E (v : Fin (2 * n - 1) → R) :
    vasersteinAlpha hn hφ hdet v ∈ E (2 * n - 1) R := by
  rw [mem_E_iff, vasersteinAlpha_def]; by_cases hn1 : n = 1
  · exact unimodularOrthUnit_mem_elementarySubgroup_of_card_eq_one (by simp; omega)
      (phiCol_dotProduct_invPhiCol hn hφ hdet) (vecMul_phiSub_dotProduct_invPhiCol hn hφ hdet v)
  · exact unimodularOrthUnit_mem_elementarySubgroup (by simp; omega)
      (phiCol_dotProduct_invPhiCol hn hφ hdet) (vecMul_phiSub_dotProduct_invPhiCol hn hφ hdet v)
/-- `vasersteinBeta hn hφ hdet v` belongs to `E (2 * n - 1) R`. -/
theorem vasersteinBeta_mem_E (v : Fin (2 * n - 1) → R) :
    vasersteinBeta hn hφ hdet v ∈ E (2 * n - 1) R := by
  by_cases hn1 : n = 1
  · suffices vasersteinBeta hn hφ hdet v = 1 by rw [this]; exact Subgroup.one_mem _
    ext a b; have hμ0 : invPhiSub hn φ = 0 := by
      ext i j; obtain rfl : j = i := Fin.ext (by omega)
      exact (isAlternating_invPhiSub hn hφ hdet).diag_eq_zero _
    simp [coe_vasersteinBeta, vasersteinBetaMatrix_apply, hμ0, Matrix.one_apply]
  · rw [mem_E_iff, vasersteinBeta_def]
    exact unimodularOrthUnit_right_mem_elementarySubgroup (by simp; omega)
      (phiCol_dotProduct_invPhiCol hn hφ hdet) (phiCol_dotProduct_invPhiSub_mulVec hn hφ hdet v)
private theorem vasersteinAlphaMatrix_mul_neg (v : Fin (2 * n - 1) → R) :
    vasersteinAlphaMatrix hn φ v * vasersteinAlphaMatrix hn φ (-v) = 1 := by
  have hmul := Units.mul_inv (vasersteinAlpha hn hφ hdet v)
  rw [coe_vasersteinAlpha, vasersteinAlpha_def, coe_inv_unimodularOrthUnit] at hmul
  simpa [vasersteinAlphaMatrix_def, neg_vecMul, vecMulVec_neg, sub_eq_add_neg] using hmul
/-- Right inverse identity for `vasersteinCMatrix hn φ v`. -/
theorem vasersteinCMatrix_mul_neg (v : Fin (2 * n - 1) → R) :
    vasersteinCMatrix hn φ v * vasersteinCMatrix hn φ (-v) = 1 := by
  change block2x2 hn 1 0 v (vasersteinAlphaMatrix hn φ v) *
      block2x2 hn 1 0 (-v) (vasersteinAlphaMatrix hn φ (-v)) = 1
  rw [block2x2_mul]
  simp only [mul_one, one_mul, zero_dotProduct, Matrix.zero_vecMul, Pi.zero_apply, add_zero,
    zero_add, vecMulVec_zero, vasersteinAlphaMatrix_mulVec_neg hn hφ v, Pi.neg_apply,
    add_neg_cancel, vasersteinAlphaMatrix_mul_neg hn hφ hdet v]
  exact block2x2_one hn
/-- Vaserstein's lower-block matrix `C_φ(v)` as an element of `GL (Fin (2n)) R`. -/
noncomputable def vasersteinC (v : Fin (2 * n - 1) → R) : GL (Fin (2 * n)) R where
  val := vasersteinCMatrix hn φ v; inv := vasersteinCMatrix hn φ (-v)
  val_inv := vasersteinCMatrix_mul_neg hn hφ hdet v
  inv_val := by simpa only [neg_neg] using vasersteinCMatrix_mul_neg hn hφ hdet (-v)
theorem vasersteinC_def (v : Fin (2 * n - 1) → R) : vasersteinC hn hφ hdet v =
    ⟨vasersteinCMatrix hn φ v, vasersteinCMatrix hn φ (-v),
      vasersteinCMatrix_mul_neg hn hφ hdet v,
      by simpa only [neg_neg] using vasersteinCMatrix_mul_neg hn hφ hdet (-v)⟩ := by rfl
@[simp] theorem coe_vasersteinC (v : Fin (2 * n - 1) → R) :
    (vasersteinC hn hφ hdet v : Matrix (Fin (2 * n)) (Fin (2 * n)) R) =
      vasersteinCMatrix hn φ v := by rfl
@[simp] theorem vasersteinC_inv (v : Fin (2 * n - 1) → R) :
    (vasersteinC hn hφ hdet v)⁻¹ = vasersteinC hn hφ hdet (-v) := by ext : 1; rfl
private theorem vasersteinRMatrix_transpose (v : Fin (2 * n - 1) → R) :
    (vasersteinRMatrix hn φ v)ᵀ = vasersteinCMatrix hn (φ⁻¹) v := by
  have hcol : invPhiCol hn (φ⁻¹) = -phiCol hn φ := by
    funext i; rw [invPhiCol_apply, nonsing_inv_nonsing_inv φ hdet,
      hφ.apply_symm ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩]; rfl
  have hvec : vecMul v (phiSub hn (φ⁻¹)) = -(invPhiSub hn φ *ᵥ v) := by
    rw [← mulVec_transpose, show (phiSub hn (φ⁻¹))ᵀ = -invPhiSub hn φ from
      (isAlternating_invPhiSub hn hφ hdet).transpose_eq_neg, neg_mulVec]
  change (block2x2 hn 1 v 0 (vasersteinBetaMatrix hn φ v))ᵀ =
    block2x2 hn 1 0 v (vasersteinAlphaMatrix hn (φ⁻¹) v)
  rw [block2x2_transpose]; congr 1
  rw [vasersteinBetaMatrix_def, transpose_add, transpose_one, transpose_vecMulVec,
    vasersteinAlphaMatrix_def, hcol, hvec, vecMulVec_neg, neg_vecMulVec, neg_neg]
/-- Right inverse identity for `vasersteinRMatrix hn φ v`. -/
theorem vasersteinRMatrix_mul_neg (v : Fin (2 * n - 1) → R) :
    vasersteinRMatrix hn φ v * vasersteinRMatrix hn φ (-v) = 1 := by
  have hT := vasersteinCMatrix_mul_neg hn (isAlternating_inv hφ hdet)
    (isUnit_nonsing_inv_det φ hdet) (-v)
  rw [neg_neg] at hT
  simpa using congrArg transpose (show (vasersteinRMatrix hn φ v *
    vasersteinRMatrix hn φ (-v))ᵀ = 1 by rw [transpose_mul,
    vasersteinRMatrix_transpose hn hφ hdet v, vasersteinRMatrix_transpose hn hφ hdet (-v), hT])
/-- Vaserstein's upper-block matrix `R_φ(v)` as an element of `GL (Fin (2n)) R`. -/
noncomputable def vasersteinR (v : Fin (2 * n - 1) → R) : GL (Fin (2 * n)) R where
  val := vasersteinRMatrix hn φ v; inv := vasersteinRMatrix hn φ (-v)
  val_inv := vasersteinRMatrix_mul_neg hn hφ hdet v
  inv_val := by simpa only [neg_neg] using vasersteinRMatrix_mul_neg hn hφ hdet (-v)
theorem vasersteinR_def (v : Fin (2 * n - 1) → R) : vasersteinR hn hφ hdet v =
    ⟨vasersteinRMatrix hn φ v, vasersteinRMatrix hn φ (-v),
      vasersteinRMatrix_mul_neg hn hφ hdet v,
      by simpa only [neg_neg] using vasersteinRMatrix_mul_neg hn hφ hdet (-v)⟩ := by rfl
@[simp] theorem coe_vasersteinR (v : Fin (2 * n - 1) → R) :
    (vasersteinR hn hφ hdet v : Matrix (Fin (2 * n)) (Fin (2 * n)) R) =
      vasersteinRMatrix hn φ v := by rfl
@[simp] theorem vasersteinR_inv (v : Fin (2 * n - 1) → R) :
    (vasersteinR hn hφ hdet v)⁻¹ = vasersteinR hn hφ hdet (-v) := by ext : 1; rfl

/-- `vasersteinC hn hφ hdet v` belongs to `SpPhi n R φ`. -/
theorem vasersteinC_mem_SpPhi (v : Fin (2 * n - 1) → R) :
    vasersteinC hn hφ hdet v ∈ SpPhi n R φ := by
  rw [mem_SpPhi_iff, coe_vasersteinC]
  change (block2x2 hn 1 0 v (vasersteinAlphaMatrix hn φ v))ᵀ * φ *
      block2x2 hn 1 0 v (vasersteinAlphaMatrix hn φ v) = φ
  have hc_d := phiCol_dotProduct_invPhiCol hn hφ hdet
  have hd_ν := vecMul_invPhiCol_phiSub hn hφ hdet
  have h1 : vecMul (phiCol hn φ) (vasersteinAlphaMatrix hn φ v) =
      phiCol hn φ + vecMul v (phiSub hn φ) := by
    rw [vasersteinAlphaMatrix_def, vecMul_add, vecMul_one, vecMul_vecMulVec, hc_d, one_smul]
  have h2 : phiSub hn φ * vasersteinAlphaMatrix hn φ v = phiSub hn φ := by
    rw [vasersteinAlphaMatrix_def, mul_add, mul_one, mul_vecMulVec,
      phiSub_mulVec_invPhiCol hn hφ hdet, zero_vecMulVec, add_zero]
  have h3 : (vasersteinAlphaMatrix hn φ v)ᵀ *ᵥ (phiCol hn φ + phiSub hn φ *ᵥ v) =
      phiCol hn φ := by
    have hdsum : invPhiCol hn φ ⬝ᵥ (phiCol hn φ + phiSub hn φ *ᵥ v) = 1 := by
      rw [dotProduct_add, dotProduct_comm, hc_d, dotProduct_mulVec, hd_ν, zero_dotProduct, add_zero]
    have hopp : phiSub hn φ *ᵥ v + vecMul v (phiSub hn φ) = 0 := by
      rw [← mulVec_transpose, (isAlternating_phiSub hn hφ).transpose_eq_neg, neg_mulVec,
        add_neg_cancel]
    rw [vasersteinAlphaMatrix_def, transpose_add, transpose_one, transpose_vecMulVec, add_mulVec,
      one_mulVec, vecMulVec_mulVec, hdsum, MulOpposite.op_one, one_smul, add_assoc, hopp, add_zero]
  have h4 : (vasersteinAlphaMatrix hn φ v)ᵀ * phiSub hn φ = phiSub hn φ := by
    rw [vasersteinAlphaMatrix_def, transpose_add, transpose_one, transpose_vecMulVec, add_mul,
      one_mul, vecMulVec_mul, hd_ν, vecMulVec_zero, add_zero]
  have hφC : φ * block2x2 hn 1 0 v (vasersteinAlphaMatrix hn φ v) =
      block2x2 hn (-(phiCol hn φ ⬝ᵥ v)) (-(phiCol hn φ + vecMul v (phiSub hn φ)))
        (phiCol hn φ + phiSub hn φ *ᵥ v) (phiSub hn φ) := by
    conv_lhs => arg 1; rw [eq_block2x2_of_isAlternating hn hφ]
    rw [block2x2_mul]; simp only [zero_mul, zero_add, neg_dotProduct, Matrix.neg_vecMul, h1,
      mul_one, vecMulVec_zero, h2]; rfl
  rw [block2x2_transpose, Matrix.mul_assoc, hφC, block2x2_mul]
  conv_rhs => rw [eq_block2x2_of_isAlternating hn hφ]
  congr 1
  · simp [dotProduct_add, dotProduct_phiSub_mulVec hn hφ v, dotProduct_comm]
  · funext j; simp only [one_mul, Pi.neg_apply, Pi.add_apply]; ring
  · funext i; simp only [Pi.zero_apply, zero_mul, zero_add, h3]
  · simp only [zero_vecMulVec, zero_add, h4]

/-- `vasersteinR hn hφ hdet v` belongs to `SpPhi n R φ`. -/
theorem vasersteinR_mem_SpPhi (v : Fin (2 * n - 1) → R) :
    vasersteinR hn hφ hdet v ∈ SpPhi n R φ := by
  have hφ_inv := isAlternating_inv hφ hdet; have hdet_inv := isUnit_nonsing_inv_det φ hdet
  have hRt : (transposeMulEquiv (Fin (2 * n)) (vasersteinR hn hφ hdet v)).unop =
      vasersteinC hn hφ_inv hdet_inv v := by
    ext : 1; simp [coe_unop_transposeMulEquiv, vasersteinRMatrix_transpose hn hφ hdet v]
  have hmem := formPreservingSubgroup_mul_transpose hdet_inv
    (hRt ▸ vasersteinC_mem_SpPhi hn hφ_inv hdet_inv v)
  rw [nonsing_inv_nonsing_inv φ hdet, coe_unop_transposeMulEquiv, coe_vasersteinR,
    transpose_transpose] at hmem; rw [mem_SpPhi_iff, coe_vasersteinR]; exact hmem

/-- The elementary symplectic group `ESp_φ(R)` generated by `C_φ(v)` and `R_φ(v)`. -/
def ESpPhi : Subgroup (GL (Fin (2 * n)) R) := Subgroup.closure
  {g | ∃ v : Fin (2 * n - 1) → R, g = vasersteinC hn hφ hdet v ∨ g = vasersteinR hn hφ hdet v}
theorem ESpPhi_def : ESpPhi hn hφ hdet = Subgroup.closure {g | ∃ v : Fin (2 * n - 1) → R,
    g = vasersteinC hn hφ hdet v ∨ g = vasersteinR hn hφ hdet v} := by rfl
@[simp] theorem vasersteinC_mem_ESpPhi (v : Fin (2 * n - 1) → R) :
    vasersteinC hn hφ hdet v ∈ ESpPhi hn hφ hdet := Subgroup.subset_closure ⟨v, Or.inl rfl⟩
@[simp] theorem vasersteinR_mem_ESpPhi (v : Fin (2 * n - 1) → R) :
    vasersteinR hn hφ hdet v ∈ ESpPhi hn hφ hdet := Subgroup.subset_closure ⟨v, Or.inr rfl⟩
theorem ESpPhi_le_iff {H : Subgroup (GL (Fin (2 * n)) R)} : ESpPhi hn hφ hdet ≤ H ↔
    ∀ v : Fin (2 * n - 1) → R, vasersteinC hn hφ hdet v ∈ H ∧ vasersteinR hn hφ hdet v ∈ H := by
  rw [ESpPhi_def, Subgroup.closure_le]
  refine ⟨fun h v ↦ ⟨h ⟨v, Or.inl rfl⟩, h ⟨v, Or.inr rfl⟩⟩, fun h _ ⟨v, hv⟩ ↦ ?_⟩
  rcases hv with rfl | rfl; exacts [(h v).1, (h v).2]
/-- The principal ideal elementary symplectic subgroup `ESp_φ(I) ≤ ESp_φ(R)`. -/
def ESpPhiIdeal (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) := Subgroup.closure
  {g | ∃ v : Fin (2 * n - 1) → R, (∀ i, v i ∈ I) ∧
    (g = vasersteinC hn hφ hdet v ∨ g = vasersteinR hn hφ hdet v)}
theorem ESpPhiIdeal_def (I : Ideal R) : ESpPhiIdeal hn hφ hdet I = Subgroup.closure
    {g | ∃ v : Fin (2 * n - 1) → R, (∀ i, v i ∈ I) ∧
      (g = vasersteinC hn hφ hdet v ∨ g = vasersteinR hn hφ hdet v)} := by rfl
theorem vasersteinC_mem_ESpPhiIdeal {I : Ideal R} {v : Fin (2 * n - 1) → R} (hv : ∀ i, v i ∈ I) :
    vasersteinC hn hφ hdet v ∈ ESpPhiIdeal hn hφ hdet I :=
  Subgroup.subset_closure ⟨v, hv, Or.inl rfl⟩
theorem vasersteinR_mem_ESpPhiIdeal {I : Ideal R} {v : Fin (2 * n - 1) → R} (hv : ∀ i, v i ∈ I) :
    vasersteinR hn hφ hdet v ∈ ESpPhiIdeal hn hφ hdet I :=
  Subgroup.subset_closure ⟨v, hv, Or.inr rfl⟩
theorem ESpPhiIdeal_le_iff {I : Ideal R} {H : Subgroup (GL (Fin (2 * n)) R)} :
    ESpPhiIdeal hn hφ hdet I ≤ H ↔ ∀ v : Fin (2 * n - 1) → R, (∀ i, v i ∈ I) →
      vasersteinC hn hφ hdet v ∈ H ∧ vasersteinR hn hφ hdet v ∈ H := by
  rw [ESpPhiIdeal_def, Subgroup.closure_le]
  refine ⟨fun h v hv ↦ ⟨h ⟨v, hv, Or.inl rfl⟩, h ⟨v, hv, Or.inr rfl⟩⟩, fun h _ ⟨v, hv, hcv⟩ ↦ ?_⟩
  rcases hcv with rfl | rfl; exacts [(h v hv).1, (h v hv).2]
/-- The relative elementary symplectic subgroup `ESp_φ(R, I) ≤ GL_{2n}(R)`. -/
def ESpPhiRel (I : Ideal R) : Subgroup (GL (Fin (2 * n)) R) :=
  Subgroup.normalClosureIn (ESpPhiIdeal hn hφ hdet I) (ESpPhi hn hφ hdet)
theorem ESpPhiRel_def (I : Ideal R) : ESpPhiRel hn hφ hdet I =
    Subgroup.normalClosureIn (ESpPhiIdeal hn hφ hdet I) (ESpPhi hn hφ hdet) := by rfl
/-- `ESpPhi hn hφ hdet` is contained in `SpPhi n R φ`. -/
theorem ESpPhi_le_SpPhi : ESpPhi hn hφ hdet ≤ SpPhi n R φ := (ESpPhi_le_iff hn hφ hdet).mpr
  fun v ↦ ⟨vasersteinC_mem_SpPhi hn hφ hdet v, vasersteinR_mem_SpPhi hn hφ hdet v⟩
/-- `ESpPhiIdeal hn hφ hdet I` is contained in `ESpPhi hn hφ hdet`. -/
theorem ESpPhiIdeal_le_ESpPhi (I : Ideal R) : ESpPhiIdeal hn hφ hdet I ≤ ESpPhi hn hφ hdet :=
  (ESpPhiIdeal_le_iff hn hφ hdet).mpr fun v _ ↦ ⟨by simp, by simp⟩
/-- `ESpPhiRel hn hφ hdet I` is contained in `ESpPhi hn hφ hdet`. -/
theorem ESpPhiRel_le_ESpPhi (I : Ideal R) : ESpPhiRel hn hφ hdet I ≤ ESpPhi hn hφ hdet :=
  Subgroup.normalClosureIn_le (ESpPhiIdeal_le_ESpPhi hn hφ hdet I)
/-- `ESpPhiRel hn hφ hdet I` is contained in `SpPhiRel n R φ I`. -/
theorem ESpPhiRel_le_SpPhiRel (I : Ideal R) : ESpPhiRel hn hφ hdet I ≤ SpPhiRel n R φ I := by
  have hideal : ESpPhiIdeal hn hφ hdet I ≤ SpPhiRel n R φ I := by
    rw [ESpPhiIdeal_le_iff]; intro v hv; rw [mem_SpPhiRel_iff, mem_SpPhiRel_iff]
    refine ⟨⟨vasersteinC_mem_SpPhi hn hφ hdet v, map_unit_block2x2_eq_one hn _ rfl
      (fun _ ↦ I.zero_mem) hv ?_⟩, ⟨vasersteinR_mem_SpPhi hn hφ hdet v,
      map_unit_block2x2_eq_one hn _ rfl hv (fun _ ↦ I.zero_mem) ?_⟩⟩
    · ext i j; simp [vasersteinAlphaMatrix_apply, vecMul, dotProduct,
        fun k ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hv k), Matrix.one_apply]
    · ext i j; simp [vasersteinBetaMatrix_apply, mulVec, dotProduct,
        fun k ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hv k), Matrix.one_apply]
  rw [ESpPhiRel_def, Subgroup.normalClosureIn_le_iff]; intro g hg h hh
  exact (formCongruenceSubgroup_normal φ I).conj_mem
    ⟨h, formCongruenceSubgroup_le_formPreservingSubgroup φ I (hideal hh)⟩
    (hideal hh) ⟨g, ESpPhi_le_SpPhi hn hφ hdet hg⟩
/-- `ESpPhiRel hn hφ hdet I` is normal inside `ESpPhi hn hφ hdet`. -/
instance ESpPhiRel_normal (I : Ideal R) :
    ((ESpPhiRel hn hφ hdet I).subgroupOf (ESpPhi hn hφ hdet)).Normal :=
  Subgroup.normal_subgroupOf_normalClosureIn

end AltUnits
end Vaserstein

/-! ## 6. Characteristic-2 counterexample for skew-symmetric non-alternating `φ` -/

section CounterexampleCharTwo

/-- Skew-symmetric invertible `4 × 4` matrix over `ZMod 2` with `φ 0 0 = 0` and `φ⁻¹ 0 0 = 0`
which fails to be alternating (`φ 2 2 = 1`). -/
def counterexampleSkewCharTwo : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0]]
theorem counterexampleSkewCharTwo_def : counterexampleSkewCharTwo =
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0]] := by rfl
@[simp] theorem counterexampleSkewCharTwo_apply (i j : Fin (2 * 2)) :
    counterexampleSkewCharTwo i j = (Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1],
      ![0, 0, 1, 0]] : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2)) i j := by rfl

/-- Over `ZMod 2`, Vaserstein's matrix `C_φ(v)` need not preserve `φ` when `φ` is merely
skew-symmetric (`φᵀ = -φ`) rather than alternating (`φ.IsAlternating`), even when `φ 0 0 = 0`,
`φ⁻¹ 0 0 = 0`, and `C_φ(v)` is invertible. -/
theorem def_2_6_skew_not_alternating_counterexample :
    let φ := counterexampleSkewCharTwo
    let v : Fin (2 * 2 - 1) → ZMod 2 := ![0, 1, 0]
    φᵀ = -φ ∧ IsUnit φ.det ∧ ¬ φ.IsAlternating ∧ φ 0 0 = 0 ∧ φ⁻¹ 0 0 = 0 ∧
      ∃ C : GL (Fin (2 * 2)) (ZMod 2),
        (C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2)) =
          vasersteinCMatrix (by decide : 1 ≤ 2) φ v ∧ C ∉ SpPhi 2 (ZMod 2) φ := by
  dsimp only; set φ := counterexampleSkewCharTwo; let v : Fin (2 * 2 - 1) → ZMod 2 := ![0, 1, 0]
  have hφ_eq : φ = Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0]] := rfl
  have hinv : φ⁻¹ = Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]] :=
    inv_eq_right_inv (by rw [hφ_eq]; decide)
  have hα : vasersteinAlphaMatrix (by decide : 1 ≤ 2) φ v =
      Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j; simp only [vasersteinAlphaMatrix_apply, invPhiCol_apply, phiSub_apply, vecMul,
      dotProduct]; rw [hinv, hφ_eq]; fin_cases i <;> fin_cases j <;> decide
  let Cmat : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 1], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  let Cinv : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
    Matrix.of ![![1, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  have hCmat : vasersteinCMatrix (by decide : 1 ≤ 2) φ v = Cmat := by
    rw [vasersteinCMatrix_def, hα]; decide
  refine ⟨by rw [hφ_eq]; decide, by rw [show φ.det = 1 by rw [hφ_eq]; decide]; exact isUnit_one,
    fun halt ↦ by have h22 := halt.diag_eq_zero 2; rw [hφ_eq] at h22; revert h22; decide,
    by rw [hφ_eq]; decide, by rw [hinv]; decide, ⟨Cmat, Cinv, by decide, by decide⟩, hCmat.symm,
    fun hm ↦ by have h00 := congrArg (· 0 0) (mem_SpPhi_iff.mp hm); rw [hφ_eq] at h00
                revert h00; decide⟩

end CounterexampleCharTwo

end Papers.arxiv_2412_10696
