module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.FODC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Existence, Uniqueness, and Calculus Independence of First-Order Differential Calculi

Constructs the canonical finite-dimensional Hilbert $C^*$-bimodule first-order differential
calculus $(F, (V_t), \mathcal{J}, \partial)$ for any GNS-symmetric quantum Markov semigroup
generator $\mathcal{L}$ on $M_n(\mathbb{C})$ and proves uniqueness up to unitary bimodule
isomorphism (`prop:fodc`). Also deduces calculus-independence of `analyticExtension`, `twistedV`,
`weightedInner`, and `weightedNormSq` (`rmk` after `prop:fodc` and after `lem:Alicki_fodc`).

## Main declarations

- `QuantumMarkovSemigroup.canonicalFODC`, `QuantumMarkovSemigroup.exists_firstOrderDiffCalc`:
  existence of a `FirstOrderDiffCalc hσ L` for every GNS-symmetric QMS generator `L`.
- `QuantumMarkovSemigroup.fodcIso`, `QuantumMarkovSemigroup.existsUnique_fodc_iso`:
  existence and uniqueness of the unitary bimodule isomorphism $\Phi : F \to F'$ preserving
  $(V_t)$, $\mathcal{J}$, and $\partial$.
- `QuantumMarkovSemigroup.fodcIso_weightedInner`,
  `QuantumMarkovSemigroup.weightedNormSq_partialMap_eq`: calculus independence of
  $\langle \xi, \eta \rangle_{\Lambda, \rho}$ and $\Vert \partial A \Vert_{\Lambda, \rho}^2$.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 (lines 963–990 and
lines 1054–1056): `prop:fodc` and the FODC-uniqueness remarks.

## Formalization notes

None.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace TensorProduct

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section FODCExistence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private structure ConjWrap (M : Type*) where
  toVal : M

private local instance instAddCommGroupConjWrap (M : Type*) [AddCommGroup M] :
    AddCommGroup (ConjWrap M) where
  zero := ⟨0⟩
  add x y := ⟨x.toVal + y.toVal⟩
  neg x := ⟨-x.toVal⟩
  sub x y := ⟨x.toVal - y.toVal⟩
  nsmul n x := ⟨n • x.toVal⟩
  zsmul n x := ⟨n • x.toVal⟩
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg ConjWrap.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg ConjWrap.mk (zero_add _)
  add_zero x := by cases x; exact congrArg ConjWrap.mk (add_zero _)
  nsmul_zero x := by cases x; exact congrArg ConjWrap.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg ConjWrap.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg ConjWrap.mk (zero_zsmul _)
  zsmul_succ' n x := by
    cases x; refine congrArg ConjWrap.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    cases x; refine congrArg ConjWrap.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm x y := by cases x; cases y; exact congrArg ConjWrap.mk (add_comm _ _)
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg ConjWrap.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg ConjWrap.mk (neg_add_cancel _)

private local instance instModuleConjWrap (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Module ℂ (ConjWrap M) where
  smul c x := ⟨star c • x.toVal⟩
  one_smul x := by cases x; exact congrArg ConjWrap.mk (by simp)
  mul_smul a b x := by
    cases x; refine congrArg ConjWrap.mk ?_
    change star (a * b) • _ = star a • (star b • _)
    rw [star_mul, mul_comm (star b) (star a), mul_smul]
  smul_zero a := congrArg ConjWrap.mk (smul_zero _)
  smul_add a x y := by cases x; cases y; exact congrArg ConjWrap.mk (smul_add _ _ _)
  add_smul a b x := by
    cases x; refine congrArg ConjWrap.mk ?_
    change star (a + b) • _ = star a • _ + star b • _
    rw [star_add, add_smul]
  zero_smul x := by
    cases x; refine congrArg ConjWrap.mk ?_
    change star (0 : ℂ) • _ = 0
    simp

private abbrev MatPair (ι : Type*) := TensorProduct ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_sum_tmul (x : MatPair ι) :
    ∃ (m : ℕ) (A B : Fin m → Matrix ι ι ℂ), x = ∑ k : Fin m, A k ⊗ₜ[ℂ] B k := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
  | add x y ihx ihy =>
    obtain ⟨mx, Ax, Bx, hx⟩ := ihx
    obtain ⟨my, Ay, By, hy⟩ := ihy
    refine ⟨mx + my, Fin.append Ax Ay, Fin.append Bx By, ?_⟩
    rw [Fin.sum_univ_add, hx, hy]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Fin.append_right]

private noncomputable def gramRight (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A₁ B₁ : Matrix ι ι ℂ) : MatPair ι →ₗ[ℂ] Matrix ι ι ℂ :=
  TensorProduct.lift
    { toFun := fun A₂ ↦
        { toFun := fun B₂ ↦ B₁ᴴ * carreDuChamp L A₁ A₂ * B₂
          map_add' := fun B₂ B₂' ↦ by rw [mul_add]
          map_smul' := fun c B₂ ↦ by simp }
      map_add' := fun A₂ A₂' ↦ LinearMap.ext fun B₂ ↦ by
        simp only [carreDuChamp_add_right, mul_add, add_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]
      map_smul' := fun c A₂ ↦ LinearMap.ext fun B₂ ↦ by
        simp only [carreDuChamp_smul_right, Matrix.mul_smul, Matrix.smul_mul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }

private noncomputable def gramConj (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    MatPair ι →ₗ[ℂ] ConjWrap (MatPair ι →ₗ[ℂ] Matrix ι ι ℂ) :=
  TensorProduct.lift
    { toFun := fun A₁ ↦
        { toFun := fun B₁ ↦ ⟨gramRight L A₁ B₁⟩
          map_add' := fun B₁ B₁' ↦ congrArg ConjWrap.mk <| LinearMap.ext fun y ↦ by
            induction y using TensorProduct.inductionOn with
            | tmul A₂ B₂ =>
              simp only [gramRight, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                Matrix.conjTranspose_add, add_mul, LinearMap.add_apply]
            | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]
          map_smul' := fun c B₁ ↦ congrArg ConjWrap.mk <| LinearMap.ext fun y ↦ by
            induction y using TensorProduct.inductionOn with
            | tmul A₂ B₂ =>
              change (gramRight L A₁ (c • B₁)) (A₂ ⊗ₜ[ℂ] B₂) =
                star c • (gramRight L A₁ B₁) (A₂ ⊗ₜ[ℂ] B₂)
              simp only [gramRight, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                Matrix.conjTranspose_smul, Matrix.smul_mul]
            | add u v ihu ihv =>
              change (gramRight L A₁ (c • B₁)) (u + v) =
                star c • (gramRight L A₁ B₁) (u + v)
              rw [map_add, map_add, smul_add]
              exact congrArg₂ (· + ·) ihu ihv }
      map_add' := fun A₁ A₁' ↦ LinearMap.ext fun B₁ ↦ congrArg ConjWrap.mk <|
        LinearMap.ext fun y ↦ by
          induction y using TensorProduct.inductionOn with
          | tmul A₂ B₂ =>
            simp only [gramRight, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              carreDuChamp_add_left, mul_add, add_mul, LinearMap.add_apply]
          | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]
      map_smul' := fun c A₁ ↦ LinearMap.ext fun B₁ ↦ congrArg ConjWrap.mk <|
        LinearMap.ext fun y ↦ by
          induction y using TensorProduct.inductionOn with
          | tmul A₂ B₂ =>
            change (gramRight L (c • A₁) B₁) (A₂ ⊗ₜ[ℂ] B₂) =
              star c • (gramRight L A₁ B₁) (A₂ ⊗ₜ[ℂ] B₂)
            simp only [gramRight, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              carreDuChamp_smul_left, Matrix.mul_smul, Matrix.smul_mul]
          | add u v ihu ihv =>
            change (gramRight L (c • A₁) B₁) (u + v) =
              star c • (gramRight L A₁ B₁) (u + v)
            rw [map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) ihu ihv }

private noncomputable def gram (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x y : MatPair ι) :
    Matrix ι ι ℂ :=
  (gramConj L x).toVal y

@[simp] private lemma gram_tmul (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    gram L (A₁ ⊗ₜ[ℂ] B₁) (A₂ ⊗ₜ[ℂ] B₂) = B₁ᴴ * carreDuChamp L A₁ A₂ * B₂ := rfl

private lemma gram_add_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x₁ x₂ y : MatPair ι) :
    gram L (x₁ + x₂) y = gram L x₁ y + gram L x₂ y := by
  simp only [gram, map_add]; rfl

private lemma gram_add_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x y₁ y₂ : MatPair ι) :
    gram L x (y₁ + y₂) = gram L x y₁ + gram L x y₂ := by
  simp only [gram, map_add]

private lemma gram_smul_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (c : ℂ) (x y : MatPair ι) :
    gram L (c • x) y = star c • gram L x y := by
  simp only [gram, map_smul]; rfl

private lemma gram_smul_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (c : ℂ) (x y : MatPair ι) :
    gram L x (c • y) = c • gram L x y := by
  simp only [gram, map_smul]

@[simp] private lemma gram_zero_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (y : MatPair ι) :
    gram L 0 y = 0 := by simp only [gram, map_zero]; rfl

@[simp] private lemma gram_zero_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : MatPair ι) :
    gram L x 0 = 0 := by simp [gram]

private lemma gram_neg_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x y : MatPair ι) :
    gram L (-x) y = -gram L x y := by
  have h := gram_smul_left L (-1) x y; simpa using h

private lemma gram_neg_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x y : MatPair ι) :
    gram L x (-y) = -gram L x y := by
  have h := gram_smul_right L (-1) x y; simpa using h

private lemma gram_sub_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x₁ x₂ y : MatPair ι) :
    gram L (x₁ - x₂) y = gram L x₁ y - gram L x₂ y := by
  rw [sub_eq_add_neg, gram_add_left, gram_neg_left, ← sub_eq_add_neg]

private lemma gram_sub_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x y₁ y₂ : MatPair ι) :
    gram L x (y₁ - y₂) = gram L x y₁ - gram L x y₂ := by
  rw [sub_eq_add_neg, gram_add_right, gram_neg_right, ← sub_eq_add_neg]

private lemma gram_sum_left {κ : Type*} (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (s : Finset κ) (f : κ → MatPair ι) (y : MatPair ι) :
    gram L (∑ k ∈ s, f k) y = ∑ k ∈ s, gram L (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, gram_add_left, ih]

private lemma gram_sum_right {κ : Type*} (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (s : Finset κ) (x : MatPair ι) (g : κ → MatPair ι) :
    gram L x (∑ k ∈ s, g k) = ∑ k ∈ s, gram L x (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, gram_add_right, ih]

private lemma gram_conjTranspose {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hL : IsStarPreserving L) (x y : MatPair ι) :
    (gram L x y)ᴴ = gram L y x := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      simp only [gram_tmul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_carreDuChamp hL, Matrix.mul_assoc]
    | add u v ihu ihv =>
      simp only [gram_add_right, gram_add_left, Matrix.conjTranspose_add, ihu, ihv]
  | add u v ihu ihv => simp only [gram_add_left, gram_add_right, Matrix.conjTranspose_add, ihu, ihv]

private lemma gram_self_posSemidef {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hL : IsQMSGenerator L) (x : MatPair ι) : (gram L x x).PosSemidef := by
  obtain ⟨m, A, B, rfl⟩ := exists_sum_tmul x
  simp_rw [gram_sum_left, gram_sum_right, gram_tmul]
  exact carreDuChamp_completePos hL m A B

private noncomputable def tLeft (X : Matrix ι ι ℂ) : MatPair ι →ₗ[ℂ] MatPair ι :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦ (X * A) ⊗ₜ[ℂ] B - X ⊗ₜ[ℂ] (A * B)
          map_add' := fun B₁ B₂ ↦ by
            simp only [mul_add, TensorProduct.tmul_add]; abel
          map_smul' := fun c B ↦ by
            simp only [Matrix.mul_smul, TensorProduct.tmul_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp only [mul_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; abel
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, smul_sub] }

@[simp] private lemma tLeft_tmul (X A B : Matrix ι ι ℂ) :
    tLeft X (A ⊗ₜ[ℂ] B) = (X * A) ⊗ₜ[ℂ] B - X ⊗ₜ[ℂ] (A * B) := rfl

private lemma tLeft_mul (X Y : Matrix ι ι ℂ) (x : MatPair ι) :
    tLeft (X * Y) x = tLeft X (tLeft Y x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tLeft_tmul, map_sub, Matrix.mul_assoc]; abel
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

private noncomputable def tRight (Y : Matrix ι ι ℂ) : MatPair ι →ₗ[ℂ] MatPair ι :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦ A ⊗ₜ[ℂ] (B * Y)
          map_add' := fun B₁ B₂ ↦ by simp only [add_mul, TensorProduct.tmul_add]
          map_smul' := fun c B ↦ by
            simp only [Matrix.smul_mul, TensorProduct.tmul_smul, RingHom.id_apply] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp only [TensorProduct.add_tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp only [TensorProduct.smul_tmul', LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply] }

@[simp] private lemma tRight_tmul (Y A B : Matrix ι ι ℂ) :
    tRight Y (A ⊗ₜ[ℂ] B) = A ⊗ₜ[ℂ] (B * Y) := rfl

private lemma tRight_one (x : MatPair ι) : tRight 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp
  | add u v ihu ihv => simp [ihu, ihv]

private lemma tRight_mul (Y₁ Y₂ : Matrix ι ι ℂ) (x : MatPair ι) :
    tRight (Y₁ * Y₂) x = tRight Y₂ (tRight Y₁ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp [Matrix.mul_assoc]
  | add u v ihu ihv => simp [ihu, ihv]

private lemma tRight_tLeft_comm (X Y : Matrix ι ι ℂ) (x : MatPair ι) :
    tRight Y (tLeft X x) = tLeft X (tRight Y x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp [Matrix.mul_assoc]
  | add u v ihu ihv => simp [ihu, ihv]

private lemma gram_tRight_right (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (Y : Matrix ι ι ℂ) (x y : MatPair ι) :
    gram L x (tRight Y y) = gram L x y * Y := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ => simp [Matrix.mul_assoc]
    | add u v ihu ihv => simp [gram_add_right, add_mul, ihu, ihv]
  | add u v ihu ihv => simp [gram_add_left, add_mul, ihu, ihv]

private lemma gram_tRight_left (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) (x y : MatPair ι) :
    gram L (tRight X x) y = Xᴴ * gram L x y := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ => simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    | add u v ihu ihv => rw [gram_add_right, gram_add_right, ihu, ihv, ← mul_add]
  | add u v ihu ihv => simp [gram_add_left, mul_add, ihu, ihv]

private lemma gram_tLeft_right {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hstar : IsStarPreserving L) (X : Matrix ι ι ℂ) (x y : MatPair ι) :
    gram L x (tLeft X y) = gram L (tLeft Xᴴ x) y := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      simp only [tLeft_tmul, gram_sub_right, gram_sub_left, gram_tmul, Matrix.conjTranspose_mul]
      rw [← Matrix.mul_assoc (B₁ᴴ * carreDuChamp L A₁ X) A₂ B₂,
        Matrix.mul_assoc B₁ᴴ (carreDuChamp L A₁ X) A₂,
        Matrix.mul_assoc B₁ᴴ A₁ᴴ (carreDuChamp L Xᴴ A₂),
        ← sub_mul, ← sub_mul, ← mul_sub, ← mul_sub]
      congr 2
      have h2G : ∀ U V : Matrix ι ι ℂ,
          (2 : ℂ) • carreDuChamp L U V = (L U)ᴴ * V + Uᴴ * L V - L (Uᴴ * V) := fun U V ↦ by
        rw [carreDuChamp_def, smul_smul]; norm_num
      apply smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      dsimp only
      rw [smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, h2G, h2G, h2G, h2G]
      rw [← hstar (Xᴴ * A₁), ← hstar Xᴴ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, mul_sub, sub_mul, mul_add, add_mul]
      abel
    | add u v ihu ihv => simp [map_add, gram_add_right, ihu, ihv]
  | add u v ihu ihv => simp [map_add, gram_add_left, ihu, ihv]

private noncomputable def tV (σ : Matrix ι ι ℂ) (t : ℝ) : MatPair ι →ₗ[ℂ] MatPair ι :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦
            modularPowerLin σ (Complex.I * t) A ⊗ₜ[ℂ] modularPowerLin σ (Complex.I * t) B
          map_add' := fun B₁ B₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun c B ↦ by rw [map_smul, TensorProduct.tmul_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp only [map_add, TensorProduct.add_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp only [map_smul, TensorProduct.smul_tmul', LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }

@[simp] private lemma tV_tmul (σ : Matrix ι ι ℂ) (t : ℝ) (A B : Matrix ι ι ℂ) :
    tV σ t (A ⊗ₜ[ℂ] B) =
      modularPower σ (Complex.I * t) A ⊗ₜ[ℂ] modularPower σ (Complex.I * t) B := rfl

private lemma tV_zero {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (x : MatPair ι) : tV σ 0 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp [modularPower_zero hσ]
  | add u v ihu ihv => simp [ihu, ihv]

private lemma tV_add {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (s t : ℝ) (x : MatPair ι) :
    tV σ (s + t) x = tV σ s (tV σ t x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tV_tmul, Complex.ofReal_add, mul_add, modularPower_add hσ]
  | add u v ihu ihv => simp [ihu, ihv]

private lemma gram_tV [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L) (t : ℝ) (x y : MatPair ι) :
    gram L (tV σ t x) (tV σ t y) = modularPower σ (Complex.I * t) (gram L x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      simp only [tV_tmul, gram_tmul, modularPower_conjTranspose_it hσ,
        carreDuChamp_modularPower_it hσ hL hsym, modularPower_mul hσ]
    | add u v ihu ihv =>
      simp only [map_add, gram_add_right, ihu, ihv, ← modularPowerLin_apply]
  | add u v ihu ihv =>
    simp only [map_add, gram_add_left, ihu, ihv, ← modularPowerLin_apply]

private lemma tV_bimod {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (t : ℝ)
    (X : Matrix ι ι ℂ) (x : MatPair ι) (Y : Matrix ι ι ℂ) :
    tV σ t (tRight Y (tLeft X x)) =
      tRight (modularPower σ (Complex.I * t) Y)
        (tLeft (modularPower σ (Complex.I * t) X) (tV σ t x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp [modularPower_mul hσ]
  | add u v ihu ihv => simp [ihu, ihv]

private noncomputable def tJCore (σ : Matrix ι ι ℂ) : MatPair ι →ₗ[ℂ] ConjWrap (MatPair ι) :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦
            ⟨modularPower σ (1 / 2) (A * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
              modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) Aᴴ⟩
          map_add' := fun B₁ B₂ ↦ congrArg ConjWrap.mk <| by
            simp only [mul_add, Matrix.conjTranspose_add, ← modularPowerLin_apply, map_add,
              TensorProduct.add_tmul]; abel
          map_smul' := fun c B ↦ congrArg ConjWrap.mk <| by
            change _ = star c • _
            simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, ← modularPowerLin_apply,
              map_smul, TensorProduct.smul_tmul', smul_sub] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ congrArg ConjWrap.mk <| by
        change modularPower σ (1 / 2) ((A₁ + A₂) * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
            modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) (A₁ + A₂)ᴴ =
          (modularPower σ (1 / 2) (A₁ * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
            modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) A₁ᴴ) +
          (modularPower σ (1 / 2) (A₂ * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
            modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) A₂ᴴ)
        simp only [add_mul, Matrix.conjTranspose_add, ← modularPowerLin_apply, map_add,
          TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ congrArg ConjWrap.mk <| by
        change modularPower σ (1 / 2) ((c • A) * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
            modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) (c • A)ᴴ =
          star c • (modularPower σ (1 / 2) (A * B)ᴴ ⊗ₜ[ℂ] (1 : Matrix ι ι ℂ) -
            modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) Aᴴ)
        simp only [Matrix.smul_mul, Matrix.conjTranspose_smul, ← modularPowerLin_apply,
          map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub] }

private noncomputable def tJ (σ : Matrix ι ι ℂ) : MatPair ι →ₛₗ[starRingEnd ℂ] MatPair ι where
  toFun x := (tJCore σ x).toVal
  map_add' x y := by simp only [map_add]; rfl
  map_smul' c x := by simp only [map_smul]; rfl

@[simp] private lemma tJ_tmul (σ A B : Matrix ι ι ℂ) :
    tJ σ (A ⊗ₜ[ℂ] B) = modularPower σ (1 / 2) (A * B)ᴴ ⊗ₜ[ℂ] 1 -
      modularPower σ (1 / 2) Bᴴ ⊗ₜ[ℂ] modularPower σ (1 / 2) Aᴴ := rfl

private lemma tJ_bimod {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (X : Matrix ι ι ℂ) (x : MatPair ι)
    (Y : Matrix ι ι ℂ) :
    tJ σ (tRight Y (tLeft X x)) =
      tRight (modularPower σ (1 / 2) Xᴴ) (tLeft (modularPower σ (1 / 2) Yᴴ) (tJ σ x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tLeft_tmul, tRight_tmul, map_sub, tJ_tmul, Matrix.conjTranspose_mul,
      modularPower_mul hσ, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

private lemma tJ_comm_tV {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) (t : ℝ) (x : MatPair ι) :
    tJ σ (tV σ t x) = tV σ t (tJ σ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tV_tmul, tJ_tmul, map_sub, ← modularPower_mul hσ, modularPower_conjTranspose_it hσ,
      modularPower_one_mat hσ, ← modularPower_add hσ, add_comm (1 / 2 : ℂ) (Complex.I * t)]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

private lemma normTrace_gram_tJ [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (x y : MatPair ι) :
    normTrace (gram L (tJ σ x) (tJ σ y) * σ) = normTrace (gram L y x * σ) := by
  have hgns : gnsAdjoint σ L = L := (isGNSSymmetric_iff_gnsAdjoint_eq hσ L).mp hsym
  have hstar := hL.isStarPreserving
  have hL1 := hL.map_one_eq_zero
  let S : Matrix ι ι ℂ := matrixCpow σ (1 / 2 : ℂ)
  let S' : Matrix ι ι ℂ := matrixCpow σ (-1 / 2 : ℂ)
  have hSS : S * S = σ := matrixCpow_half_sq hσ
  have hS'S : S' * S = 1 := by
    rw [← matrixCpow_add hσ, show (-1 / 2 : ℂ) + 1 / 2 = 0 by norm_num, matrixCpow_zero hσ]
  have hSS' : S * S' = 1 := by
    rw [← matrixCpow_add hσ, show (1 / 2 : ℂ) + (-1 / 2) = 0 by norm_num, matrixCpow_zero hσ]
  have hS'σ : S' * σ = S := by rw [← hSS, ← Matrix.mul_assoc, hS'S, Matrix.one_mul]
  have hσS' : σ * S' = S := by rw [← hSS, Matrix.mul_assoc, hSS', Matrix.mul_one]
  have hS'σS' : S' * σ * S' = 1 := by rw [hS'σ, hSS']
  have hmod_half : ∀ M : Matrix ι ι ℂ, modularPower σ (1 / 2) M = S * M * S' := fun M ↦ by
    rw [modularPower_def, show -(1 / 2 : ℂ) = -1 / 2 by norm_num]
  have hmod_half_adj : ∀ M : Matrix ι ι ℂ, (modularPower σ (1 / 2) Mᴴ)ᴴ = S' * M * S := fun M ↦ by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, modularPower_conjTranspose_real hσ (1 / 2 : ℝ) Mᴴ, Matrix.conjTranspose_conjTranspose,
      modularPower_def]
    simp only [S, S', show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring,
      show -(1 / 2 : ℂ) = -1 / 2 by norm_num, show -(-1 / 2 : ℂ) = 1 / 2 by norm_num]
  have hcomm_L : ∀ M : Matrix ι ι ℂ, L (S * M * S') = S * L M * S' := fun M ↦ by
    rw [← hmod_half, hL.isGNSSymmetric_commute_modularPower hσ hsym (1 / 2) M, hmod_half]
  have hLadj : ∀ P Q : Matrix ι ι ℂ, normTrace (L P * Q * σ) = normTrace (P * L Q * σ) :=
    fun P Q ↦ by
      have hg := normTrace_mul_gnsAdjoint_mul hσ L P Q
      rw [hgns] at hg; exact hg.symm
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      let U₁ := modularPower σ (1 / 2) B₁ᴴ
      let V₁ := modularPower σ (1 / 2) A₁ᴴ
      let U₂ := modularPower σ (1 / 2) B₂ᴴ
      let V₂ := modularPower σ (1 / 2) A₂ᴴ
      have hU₁ : U₁ = modularPower σ (1 / 2) B₁ᴴ := rfl
      have hV₁ : V₁ = modularPower σ (1 / 2) A₁ᴴ := rfl
      have hU₂ : U₂ = modularPower σ (1 / 2) B₂ᴴ := rfl
      have hV₂ : V₂ = modularPower σ (1 / 2) A₂ᴴ := rfl
      have hLHS_eq : (2 : ℂ) • gram L (tJ σ (A₁ ⊗ₜ[ℂ] B₁)) (tJ σ (A₂ ⊗ₜ[ℂ] B₂)) =
          -(L (V₁ᴴ * U₁ᴴ * U₂ * V₂)) + L (V₁ᴴ * U₁ᴴ * U₂) * V₂ +
            V₁ᴴ * L (U₁ᴴ * U₂ * V₂) - V₁ᴴ * L (U₁ᴴ * U₂) * V₂ := by
        have h2G : ∀ U V : Matrix ι ι ℂ,
            (2 : ℂ) • carreDuChamp L U V = (L U)ᴴ * V + Uᴴ * L V - L (Uᴴ * V) := fun U V ↦ by
          rw [carreDuChamp_def, smul_smul]; norm_num
        have hAB₁ : modularPower σ (1 / 2) (A₁ * B₁)ᴴ = U₁ * V₁ := by
          rw [Matrix.conjTranspose_mul, modularPower_mul hσ]
        have hAB₂ : modularPower σ (1 / 2) (A₂ * B₂)ᴴ = U₂ * V₂ := by
          rw [Matrix.conjTranspose_mul, modularPower_mul hσ]
        rw [tJ_tmul, tJ_tmul, hAB₁, hAB₂, ← hU₁, ← hV₁, ← hU₂, ← hV₂]
        rw [gram_sub_left, gram_sub_right, gram_sub_right, gram_tmul, gram_tmul, gram_tmul,
          gram_tmul]
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_sub]
        rw [← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm,
          h2G, h2G, h2G, h2G]
        simp only [Matrix.conjTranspose_mul, mul_add, add_mul, Matrix.mul_assoc,
          sub_eq_add_neg, neg_add_rev, mul_neg, neg_mul, neg_neg]
        abel
      have hT0 : normTrace (L (V₁ᴴ * U₁ᴴ * U₂ * V₂) * σ) = 0 := by
        rw [← Matrix.mul_one (L _), hLadj _ 1, hL1, Matrix.mul_zero, Matrix.zero_mul,
          normTrace_zero]
      have hTA : normTrace (L (V₁ᴴ * U₁ᴴ * U₂) * V₂ * σ) =
          normTrace (B₂ᴴ * (L A₂)ᴴ * A₁ * B₁ * σ) := by
        have hLV₂ : L V₂ = S * (L A₂)ᴴ * S' := by
          rw [hV₂, hmod_half, hcomm_L, ← hstar A₂]
        rw [hLadj, hLV₂, hV₁, hU₁, hU₂, hmod_half_adj A₁, hmod_half_adj B₁, hmod_half]
        have hprod : (S' * A₁ * S) * (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * (L A₂)ᴴ * S') * σ =
            S' * (A₁ * B₁ * σ * B₂ᴴ * (L A₂)ᴴ * S) := by
          calc (S' * A₁ * S) * (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * (L A₂)ᴴ * S') * σ
              = S' * A₁ * (S * S') * B₁ * (S * S) * B₂ᴴ * (S' * S) * (L A₂)ᴴ * (S' * σ) := by
                simp only [Matrix.mul_assoc]
            _ = S' * A₁ * 1 * B₁ * σ * B₂ᴴ * 1 * (L A₂)ᴴ * S := by
                rw [hSS', hSS, hS'S, hS'σ]
            _ = S' * (A₁ * B₁ * σ * B₂ᴴ * (L A₂)ᴴ * S) := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hprod, normTrace_mul_comm S', Matrix.mul_assoc _ S S', hSS', Matrix.mul_one]
        calc normTrace (A₁ * B₁ * σ * B₂ᴴ * (L A₂)ᴴ)
            = normTrace ((A₁ * B₁ * σ) * (B₂ᴴ * (L A₂)ᴴ)) := by simp only [Matrix.mul_assoc]
          _ = normTrace ((B₂ᴴ * (L A₂)ᴴ) * (A₁ * B₁ * σ)) := normTrace_mul_comm _ _
          _ = normTrace (B₂ᴴ * (L A₂)ᴴ * A₁ * B₁ * σ) := by simp only [Matrix.mul_assoc]
      have hTB : normTrace (V₁ᴴ * L (U₁ᴴ * U₂ * V₂) * σ) =
          normTrace (B₂ᴴ * A₂ᴴ * L A₁ * B₁ * σ) := by
        have hshift : normTrace (V₁ᴴ * L (U₁ᴴ * U₂ * V₂) * σ) =
            normTrace (L (U₁ᴴ * U₂ * V₂) * (S * A₁ * S') * σ) := by
          rw [Matrix.mul_assoc V₁ᴴ, normTrace_mul_comm V₁ᴴ]
          congr 1
          rw [hV₁, hmod_half_adj A₁]
          calc L (U₁ᴴ * U₂ * V₂) * σ * (S' * A₁ * S)
              = L (U₁ᴴ * U₂ * V₂) * (σ * S') * A₁ * S := by simp only [Matrix.mul_assoc]
            _ = L (U₁ᴴ * U₂ * V₂) * S * A₁ * (S' * σ) := by rw [hσS', ← hS'σ]
            _ = L (U₁ᴴ * U₂ * V₂) * (S * A₁ * S') * σ := by simp only [Matrix.mul_assoc]
        rw [hshift, hLadj, hcomm_L, hU₁, hU₂, hV₂, hmod_half_adj B₁, hmod_half, hmod_half]
        have hprod : (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * A₂ᴴ * S') * (S * L A₁ * S') * σ =
            S' * (B₁ * σ * B₂ᴴ * A₂ᴴ * L A₁ * S) := by
          calc (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * A₂ᴴ * S') * (S * L A₁ * S') * σ
              = S' * B₁ * (S * S) * B₂ᴴ * (S' * S) * A₂ᴴ * (S' * S) * L A₁ * (S' * σ) := by
                simp only [Matrix.mul_assoc]
            _ = S' * B₁ * σ * B₂ᴴ * 1 * A₂ᴴ * 1 * L A₁ * S := by
                rw [hSS, hS'S, hS'σ]
            _ = S' * (B₁ * σ * B₂ᴴ * A₂ᴴ * L A₁ * S) := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hprod, normTrace_mul_comm S', Matrix.mul_assoc _ S S', hSS', Matrix.mul_one]
        calc normTrace (B₁ * σ * B₂ᴴ * A₂ᴴ * L A₁)
            = normTrace ((B₁ * σ) * (B₂ᴴ * A₂ᴴ * L A₁)) := by simp only [Matrix.mul_assoc]
          _ = normTrace ((B₂ᴴ * A₂ᴴ * L A₁) * (B₁ * σ)) := normTrace_mul_comm _ _
          _ = normTrace (B₂ᴴ * A₂ᴴ * L A₁ * B₁ * σ) := by simp only [Matrix.mul_assoc]
      have hTC : normTrace (V₁ᴴ * L (U₁ᴴ * U₂) * V₂ * σ) =
          normTrace (B₂ᴴ * L (A₂ᴴ * A₁) * B₁ * σ) := by
        have hshift : normTrace (V₁ᴴ * L (U₁ᴴ * U₂) * V₂ * σ) =
            normTrace (L (U₁ᴴ * U₂) * (S * (A₂ᴴ * A₁) * S') * σ) := by
          rw [Matrix.mul_assoc V₁ᴴ, Matrix.mul_assoc V₁ᴴ, normTrace_mul_comm V₁ᴴ]
          congr 1
          rw [hV₂, hV₁, hmod_half A₂ᴴ, hmod_half_adj A₁]
          calc L (U₁ᴴ * U₂) * (S * A₂ᴴ * S') * σ * (S' * A₁ * S)
              = L (U₁ᴴ * U₂) * S * A₂ᴴ * (S' * σ * S') * A₁ * S := by simp only [Matrix.mul_assoc]
            _ = L (U₁ᴴ * U₂) * S * A₂ᴴ * 1 * A₁ * (S' * σ) := by rw [hS'σS', ← hS'σ]
            _ = L (U₁ᴴ * U₂) * (S * (A₂ᴴ * A₁) * S') * σ := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hshift, hLadj, hcomm_L, hU₁, hU₂, hmod_half_adj B₁, hmod_half]
        have hprod : (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * L (A₂ᴴ * A₁) * S') * σ =
            S' * (B₁ * σ * B₂ᴴ * L (A₂ᴴ * A₁) * S) := by
          calc (S' * B₁ * S) * (S * B₂ᴴ * S') * (S * L (A₂ᴴ * A₁) * S') * σ
              = S' * B₁ * (S * S) * B₂ᴴ * (S' * S) * L (A₂ᴴ * A₁) * (S' * σ) := by
                simp only [Matrix.mul_assoc]
            _ = S' * B₁ * σ * B₂ᴴ * 1 * L (A₂ᴴ * A₁) * S := by
                rw [hSS, hS'S, hS'σ]
            _ = S' * (B₁ * σ * B₂ᴴ * L (A₂ᴴ * A₁) * S) := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [hprod, normTrace_mul_comm S', Matrix.mul_assoc _ S S', hSS', Matrix.mul_one]
        calc normTrace (B₁ * σ * B₂ᴴ * L (A₂ᴴ * A₁))
            = normTrace ((B₁ * σ) * (B₂ᴴ * L (A₂ᴴ * A₁))) := by simp only [Matrix.mul_assoc]
          _ = normTrace ((B₂ᴴ * L (A₂ᴴ * A₁)) * (B₁ * σ)) := normTrace_mul_comm _ _
          _ = normTrace (B₂ᴴ * L (A₂ᴴ * A₁) * B₁ * σ) := by simp only [Matrix.mul_assoc]
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      calc (2 : ℂ) * normTrace (gram L (tJ σ (A₁ ⊗ₜ[ℂ] B₁)) (tJ σ (A₂ ⊗ₜ[ℂ] B₂)) * σ)
          = normTrace ((2 : ℂ) • gram L (tJ σ (A₁ ⊗ₜ[ℂ] B₁)) (tJ σ (A₂ ⊗ₜ[ℂ] B₂)) * σ) := by
            rw [Matrix.smul_mul, normTrace_smul]
        _ = normTrace (-(L (V₁ᴴ * U₁ᴴ * U₂ * V₂) * σ) + L (V₁ᴴ * U₁ᴴ * U₂) * V₂ * σ +
              V₁ᴴ * L (U₁ᴴ * U₂ * V₂) * σ - V₁ᴴ * L (U₁ᴴ * U₂) * V₂ * σ) := by
            rw [hLHS_eq, sub_mul, add_mul, add_mul, Matrix.neg_mul]
        _ = 0 + normTrace (B₂ᴴ * (L A₂)ᴴ * A₁ * B₁ * σ) +
              normTrace (B₂ᴴ * A₂ᴴ * L A₁ * B₁ * σ) -
              normTrace (B₂ᴴ * L (A₂ᴴ * A₁) * B₁ * σ) := by
            rw [normTrace_sub, normTrace_add, normTrace_add, normTrace_neg, hT0, neg_zero,
              hTA, hTB, hTC]
        _ = normTrace (B₂ᴴ * ((L A₂)ᴴ * A₁ + A₂ᴴ * L A₁ - L (A₂ᴴ * A₁)) * B₁ * σ) := by
            simp only [add_mul, mul_add, sub_mul, mul_sub, normTrace_add, normTrace_sub, zero_add,
              Matrix.mul_assoc]
        _ = (2 : ℂ) * normTrace (gram L (A₂ ⊗ₜ[ℂ] B₂) (A₁ ⊗ₜ[ℂ] B₁) * σ) := by
            rw [gram_tmul, carreDuChamp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              normTrace_smul, ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul]
    | add u v ihu ihv =>
      simp only [map_add, gram_add_right, gram_add_left, add_mul, normTrace_add, ihu, ihv]
  | add u v ihu ihv =>
    simp only [map_add, gram_add_left, gram_add_right, add_mul, normTrace_add, ihu, ihv]

private lemma gInner_eq_zero_of_self {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) {x : MatPair ι}
    (hx : gram L x x = 0) (y : MatPair ι) : normTrace (gram L y x * σ) = 0 := by
  let g : MatPair ι → MatPair ι → ℂ := fun u v ↦ normTrace (gram L u v * σ)
  have hpos : ∀ z : MatPair ι, 0 ≤ g z z := fun z ↦ by
    change 0 ≤ normTrace (gram L z z * σ)
    rw [normTrace_mul_comm]
    exact normTrace_posSemidef_mul_posSemidef_nonneg hσ.posSemidef (gram_self_posSemidef hL z)
  have hre_nn : ∀ z : MatPair ι, 0 ≤ (g z z).re := fun z ↦ (Complex.nonneg_iff.mp (hpos z)).1
  have hsymm : ∀ u v : MatPair ι, star (g u v) = g v u := fun u v ↦ by
    change star (normTrace (gram L u v * σ)) = normTrace (gram L v u * σ)
    rw [← normTrace_conjTranspose, Matrix.conjTranspose_mul, gram_conjTranspose hL.isStarPreserving,
      hσ.isHermitian.eq, normTrace_mul_comm σ]
  have hre_zero : ∀ w : MatPair ι, (g w x).re = 0 := fun w ↦ by
    let a : ℝ := (g w x).re
    let b : ℝ := (g w w).re
    have hb : 0 ≤ b := hre_nn w
    let r : ℝ := -a / (b + 1)
    have hexp : g (x + (r : ℂ) • w) (x + (r : ℂ) • w) =
        (r : ℂ) * g w x + (r : ℂ) * g x w + ((r ^ 2 : ℝ) : ℂ) * g w w := by
      simp only [g, gram_add_left, gram_add_right, gram_smul_left, gram_smul_right,
        add_mul, mul_add, normTrace_add, Matrix.smul_mul, normTrace_smul, hx,
        zero_add, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hre : 0 ≤ 2 * r * a + r ^ 2 * b := by
      have hnn := hre_nn (x + (r : ℂ) • w)
      rw [hexp] at hnn
      have hgxw : (g x w).re = a := by
        have h := congrArg Complex.re (hsymm w x)
        simpa [Complex.star_def, Complex.conj_re] using h.symm
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hgxw] at hnn
      linarith
    have hquad : 2 * r * a + r ^ 2 * b = -a ^ 2 * (b + 2) / (b + 1) ^ 2 := by
      dsimp only [r]; field_simp [show b + 1 ≠ 0 by linarith]; ring
    rw [hquad] at hre
    have hden : 0 < (b + 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hnum : 0 ≤ -a ^ 2 * (b + 2) := by
      have hmul := mul_nonneg hre hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    have ha2 : a ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
  have him_zero : (g y x).im = 0 := by
    have h := hre_zero (Complex.I • y)
    have hmul : g (Complex.I • y) x = -Complex.I * g y x := by
      simp [g, gram_smul_left]
    rw [hmul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h
    simpa using h
  exact Complex.ext (hre_zero y) him_zero

private lemma gram_eq_zero_of_self [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) {x : MatPair ι}
    (hx : gram L x x = 0) (y : MatPair ι) : gram L y x = 0 := by
  refine eq_zero_of_forall_normTrace_mul_right_eq_zero hσ fun M ↦ ?_
  rw [← Matrix.conjTranspose_conjTranspose M, ← gram_tRight_left L Mᴴ y x]
  exact gInner_eq_zero_of_self hσ hL hx (tRight Mᴴ y)

private lemma gram_left_eq_zero_of_self [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) {x : MatPair ι}
    (hx : gram L x x = 0) (y : MatPair ι) : gram L x y = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (gram L x y), gram_conjTranspose hL.isStarPreserving,
    gram_eq_zero_of_self hσ hL hx y, Matrix.conjTranspose_zero]

private noncomputable def fodcNullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hL : IsQMSGenerator L) : Submodule ℂ (MatPair ι) where
  carrier := {x : MatPair ι | gram L x x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change gram L (x + y) (x + y) = 0
    rw [gram_add_left, gram_add_right, gram_add_right, hx, hy,
      gram_eq_zero_of_self hσ hL hx y, gram_eq_zero_of_self hσ hL hy x]
    simp
  smul_mem' c {x} hx := by
    change gram L (c • x) (c • x) = 0
    rw [gram_smul_left, gram_smul_right, hx, smul_zero, smul_zero]

private structure FODCQuot {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) [Nonempty ι] where
  toQuot : MatPair ι ⧸ fodcNullspace hσ L hL

private lemma fodcQuot_ext [Nonempty ι] {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {hL : IsQMSGenerator L}
    {ξ η : FODCQuot hσ hL} (h : ξ.toQuot = η.toQuot) : ξ = η := by
  cases ξ; cases η; simp_all

private noncomputable local instance instAddCommGroupFODCQuot [Nonempty ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    AddCommGroup (FODCQuot hσ hL) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuot + y.toQuot⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul n x := ⟨n • x.toQuot⟩
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg FODCQuot.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg FODCQuot.mk (zero_add _)
  add_zero x := by cases x; exact congrArg FODCQuot.mk (add_zero _)
  nsmul_zero x := by cases x; exact congrArg FODCQuot.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg FODCQuot.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg FODCQuot.mk (zero_zsmul _)
  zsmul_succ' n x := by
    cases x; refine congrArg FODCQuot.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    cases x; refine congrArg FODCQuot.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm x y := by cases x; cases y; exact congrArg FODCQuot.mk (add_comm _ _)
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg FODCQuot.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg FODCQuot.mk (neg_add_cancel _)

private noncomputable local instance instModuleFODCQuot [Nonempty ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    Module ℂ (FODCQuot hσ hL) where
  smul c x := ⟨c • x.toQuot⟩
  one_smul x := by cases x; exact congrArg FODCQuot.mk (one_smul _ _)
  mul_smul a b x := by cases x; exact congrArg FODCQuot.mk (mul_smul _ _ _)
  smul_zero a := congrArg FODCQuot.mk (smul_zero _)
  smul_add a x y := by cases x; cases y; exact congrArg FODCQuot.mk (smul_add _ _ _)
  add_smul a b x := by cases x; exact congrArg FODCQuot.mk (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg FODCQuot.mk (zero_smul ℂ _)

private noncomputable local instance instFiniteDimensionalFODCQuot [Nonempty ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    FiniteDimensional ℂ (FODCQuot hσ hL) := by
  let _ : FiniteDimensional ℂ (MatPair ι) :=
    Module.Finite.tensorProduct ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
  let _ : FiniteDimensional ℂ (MatPair ι ⧸ fodcNullspace hσ L hL) :=
    Module.Finite.of_surjective (fodcNullspace hσ L hL).mkQ (Submodule.mkQ_surjective _)
  let e : (MatPair ι ⧸ fodcNullspace hσ L hL) ≃ₗ[ℂ] FODCQuot hσ hL :=
    { toFun := FODCQuot.mk
      invFun := FODCQuot.toQuot
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finiteDimensional

private noncomputable def qMk [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    MatPair ι →ₗ[ℂ] FODCQuot hσ hL where
  toFun x := ⟨Submodule.Quotient.mk x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma qMk_surjective [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    Function.Surjective (qMk hσ hL) := fun ⟨q⟩ ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨x, rfl⟩

private lemma qMk_eq_iff [Nonempty ι] {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {hL : IsQMSGenerator L} {x y : MatPair ι} :
    qMk hσ hL x = qMk hσ hL y ↔ x - y ∈ fodcNullspace hσ L hL := by
  constructor
  · intro h
    have hq := congrArg FODCQuot.toQuot h
    exact (Submodule.Quotient.eq _).mp hq
  · intro h
    exact congrArg FODCQuot.mk ((Submodule.Quotient.eq _).mpr h)

private lemma tLeft_mem_nullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (X : Matrix ι ι ℂ)
    {x : MatPair ι} (hx : x ∈ fodcNullspace hσ L hL) :
    tLeft X x ∈ fodcNullspace hσ L hL := by
  change gram L (tLeft X x) (tLeft X x) = 0
  rw [gram_tLeft_right hL.isStarPreserving]
  exact gram_eq_zero_of_self hσ hL hx _

private lemma tRight_mem_nullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (Y : Matrix ι ι ℂ)
    {x : MatPair ι} (hx : x ∈ fodcNullspace hσ L hL) :
    tRight Y x ∈ fodcNullspace hσ L hL := by
  change gram L (tRight Y x) (tRight Y x) = 0
  rw [gram_tRight_right]
  rw [gram_eq_zero_of_self hσ hL hx (tRight Y x), Matrix.zero_mul]

private lemma tV_mem_nullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    (t : ℝ) {x : MatPair ι} (hx : x ∈ fodcNullspace hσ L hL) :
    tV σ t x ∈ fodcNullspace hσ L hL := by
  change gram L (tV σ t x) (tV σ t x) = 0
  rw [gram_tV hσ hL hsym t x x, show gram L x x = 0 from hx, ← modularPowerLin_apply, map_zero]

private lemma tJ_mem_nullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L)
    {x : MatPair ι} (hx : x ∈ fodcNullspace hσ L hL) :
    tJ σ x ∈ fodcNullspace hσ L hL := by
  change gram L (tJ σ x) (tJ σ x) = 0
  rw [← normTrace_posSemidef_mul_posDef_eq_zero_iff (gram_self_posSemidef hL _) hσ,
    normTrace_gram_tJ hσ hL hsym x x, show gram L x x = 0 from hx, Matrix.zero_mul,
    normTrace_zero]

private lemma one_tmul_mem_nullspace [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (M : Matrix ι ι ℂ) :
    (1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] M ∈ fodcNullspace hσ L hL := by
  change gram L ((1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] M) ((1 : Matrix ι ι ℂ) ⊗ₜ[ℂ] M) = 0
  rw [gram_tmul, carreDuChamp_one_left hL.map_one_eq_zero, Matrix.mul_zero, Matrix.zero_mul]

private noncomputable def liftQuotLinear [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L)
    (f : MatPair ι →ₗ[ℂ] MatPair ι)
    (hf : ∀ x ∈ fodcNullspace hσ L hL, f x ∈ fodcNullspace hσ L hL) :
    FODCQuot hσ hL →ₗ[ℂ] FODCQuot hσ hL where
  toFun ξ := ⟨(fodcNullspace hσ L hL).liftQ ((fodcNullspace hσ L hL).mkQ.comp f)
    (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hf _ hx)) ξ.toQuot⟩
  map_add' x y := fodcQuot_ext (map_add _ x.toQuot y.toQuot)
  map_smul' c x := fodcQuot_ext (map_smul _ c x.toQuot)

private noncomputable def qGram [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L)
    (ξ η : FODCQuot hσ hL) : Matrix ι ι ℂ :=
  Quotient.liftOn₂ ξ.toQuot η.toQuot (gram L) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have hx' : x₁ - x₂ ∈ fodcNullspace hσ L hL :=
      (Submodule.Quotient.eq (fodcNullspace hσ L hL)).mp (Quotient.sound hx)
    have hy' : y₁ - y₂ ∈ fodcNullspace hσ L hL :=
      (Submodule.Quotient.eq (fodcNullspace hσ L hL)).mp (Quotient.sound hy)
    have h1 : gram L x₁ y₁ - gram L x₁ y₂ = 0 := by
      rw [← gram_sub_right]
      exact gram_eq_zero_of_self hσ hL hy' x₁
    have h2 : gram L x₁ y₂ - gram L x₂ y₂ = 0 := by
      rw [← gram_sub_left]
      exact gram_left_eq_zero_of_self hσ hL hx' y₂
    exact eq_of_sub_eq_zero <| by
      calc gram L x₁ y₁ - gram L x₂ y₂
          = (gram L x₁ y₁ - gram L x₁ y₂) + (gram L x₁ y₂ - gram L x₂ y₂) := by abel
        _ = 0 := by rw [h1, h2, add_zero]

private noncomputable local instance instBimoduleFODCQuot [Nonempty ι] {σ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) :
    HilbertCStarBimodule ι (FODCQuot hσ hL) where
  leftAct A ξ := liftQuotLinear hσ hL (tLeft A) (fun _ hx ↦ tLeft_mem_nullspace hσ hL A hx) ξ
  rightAct ξ B := liftQuotLinear hσ hL (tRight B) (fun _ hx ↦ tRight_mem_nullspace hσ hL B hx) ξ
  leftAct_add_left A₁ A₂ ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    refine congrArg (qMk hσ hL) ?_
    induction x using TensorProduct.inductionOn with
    | tmul A B => simp only [tLeft_tmul, add_mul, TensorProduct.add_tmul]; abel
    | add u v ihu ihv =>
      dsimp only at ihu ihv
      rw [map_add, map_add, map_add, ihu, ihv]; abel
  leftAct_add_right A ξ η := map_add _ ξ η
  leftAct_one ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    change qMk hσ hL (tLeft 1 x) = qMk hσ hL x
    rw [qMk_eq_iff]
    induction x using TensorProduct.inductionOn with
    | tmul A B =>
      simp only [tLeft_tmul, Matrix.one_mul, sub_sub_cancel_left]
      exact (fodcNullspace hσ L hL).neg_mem (one_tmul_mem_nullspace hσ hL (A * B))
    | add u v ihu ihv =>
      rw [map_add, show tLeft 1 u + tLeft 1 v - (u + v) = (tLeft 1 u - u) + (tLeft 1 v - v) by abel]
      exact (fodcNullspace hσ L hL).add_mem ihu ihv
  leftAct_mul A₁ A₂ ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tLeft_mul A₁ A₂ x)
  leftAct_smul_left c A ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    change qMk hσ hL (tLeft (c • A) x) = c • qMk hσ hL (tLeft A x)
    rw [← map_smul]; refine congrArg (qMk hσ hL) ?_
    induction x using TensorProduct.inductionOn with
    | tmul X Y => simp [TensorProduct.smul_tmul', smul_sub]
    | add u v ihu ihv => simp [ihu, ihv]
  leftAct_smul_right A c ξ := map_smul _ c ξ
  rightAct_add_left ξ η B := map_add _ ξ η
  rightAct_add_right ξ B₁ B₂ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    refine congrArg (qMk hσ hL) ?_
    induction x using TensorProduct.inductionOn with
    | tmul A B => simp [mul_add, TensorProduct.tmul_add]
    | add u v ihu ihv =>
      dsimp only at ihu ihv
      rw [map_add, map_add, map_add, ihu, ihv]; abel
  rightAct_one ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tRight_one x)
  rightAct_mul ξ B₁ B₂ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tRight_mul B₁ B₂ x)
  rightAct_smul_left c ξ B := map_smul _ c ξ
  rightAct_smul_right ξ c B := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    change qMk hσ hL (tRight (c • B) x) = c • qMk hσ hL (tRight B x)
    rw [← map_smul]; refine congrArg (qMk hσ hL) ?_
    induction x using TensorProduct.inductionOn with
    | tmul A Y => simp [TensorProduct.tmul_smul]
    | add u v ihu ihv => simp [ihu, ihv]
  bimod_assoc A ξ B := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tRight_tLeft_comm A B x)
  modInner := qGram hσ hL
  modInner_add_left ξ₁ ξ₂ η := by
    obtain ⟨x₁, rfl⟩ := qMk_surjective hσ hL ξ₁
    obtain ⟨x₂, rfl⟩ := qMk_surjective hσ hL ξ₂
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    exact gram_add_left L x₁ x₂ y
  modInner_add_right ξ η₁ η₂ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y₁, rfl⟩ := qMk_surjective hσ hL η₁
    obtain ⟨y₂, rfl⟩ := qMk_surjective hσ hL η₂
    exact gram_add_right L x y₁ y₂
  modInner_smul_left c ξ η := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    exact gram_smul_left L c x y
  modInner_smul_right c ξ η := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    exact gram_smul_right L c x y
  modInner_bimod ξ A η B := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    change gram L x (tRight B (tLeft A y)) = gram L (tLeft Aᴴ x) y * B
    rw [gram_tRight_right, gram_tLeft_right hL.isStarPreserving]
  modInner_self_posSemidef ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact gram_self_posSemidef hL x
  modInner_self_eq_zero_iff ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    change gram L x x = 0 ↔ qMk hσ hL x = 0
    constructor
    · intro h; exact fodcQuot_ext ((Submodule.Quotient.mk_eq_zero _).mpr h)
    · intro h
      have hq : Submodule.Quotient.mk (p := fodcNullspace hσ L hL) x = 0 :=
        congrArg FODCQuot.toQuot h
      exact (Submodule.Quotient.mk_eq_zero _).mp hq

/-- Canonical first-order differential calculus $(F, (V_t), \mathcal{J}, \partial)$ for a
GNS-symmetric QMS generator $\mathcal{L}$ (`prop:fodc`, existence part). -/
noncomputable def canonicalFODC [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L) :
    FirstOrderDiffCalc hσ L where
  F := FODCQuot hσ hL
  addCommGroup := instAddCommGroupFODCQuot hσ hL
  moduleC := instModuleFODCQuot hσ hL
  finiteDim := instFiniteDimensionalFODCQuot hσ hL
  bimodule := instBimoduleFODCQuot hσ hL
  V t := liftQuotLinear hσ hL (tV σ t) (fun _ hx ↦ tV_mem_nullspace hσ hL hsym t hx)
  V_zero := LinearMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tV_zero hσ x)
  V_add s t := LinearMap.ext fun ξ ↦ by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tV_add hσ s t x)
  V_continuous ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨m, A, B, rfl⟩ := exists_sum_tmul x
    have hsplit : (fun t : ℝ ↦
        toGNSBimodule (FODCQuot hσ hL) hσ
          (qMk hσ hL (tV σ t (∑ k : Fin m, A k ⊗ₜ[ℂ] B k)))) =
        fun t : ℝ ↦ ∑ k : Fin m, ∑ p : ι, ∑ q : ι, ∑ i : ι, ∑ j : ι,
          (modularPower σ (Complex.I * t) (B k) p q *
            modularPower σ (Complex.I * t) (A k) i j) •
            toGNSBimodule (FODCQuot hσ hL) hσ
              (qMk hσ hL ((Matrix.single i j 1) ⊗ₜ[ℂ] (Matrix.single p q 1))) := by
      funext t
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tV_tmul]
      conv_lhs =>
        rw [matrix_eq_sum_single (modularPower σ (Complex.I * t) (A k)),
          matrix_eq_sum_single (modularPower σ (Complex.I * t) (B k))]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
    change Continuous fun t : ℝ ↦
      toGNSBimodule (FODCQuot hσ hL) hσ (qMk hσ hL (tV σ t (∑ k : Fin m, A k ⊗ₜ[ℂ] B k)))
    rw [hsplit]
    have hsum0 : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ → GNSBimodule (FODCQuot hσ hL) hσ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t :=
          funext fun t ↦ Finset.sum_insert ha
        rw [hfun]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hsumι : ∀ (s : Finset ι) (f : ι → ℝ → GNSBimodule (FODCQuot hσ hL) hσ),
        (∀ a ∈ s, Continuous (f a)) → Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t :=
          funext fun t ↦ Finset.sum_insert ha
        rw [hfun]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    refine hsum0 _ _ fun k _ ↦ hsumι _ _ fun p _ ↦ hsumι _ _ fun q _ ↦
      hsumι _ _ fun i _ ↦ hsumι _ _ fun j _ ↦ ?_
    have hcA : Continuous (fun t : ℝ ↦ modularPower σ (Complex.I * t) (A k) i j) :=
      ((continuous_apply j : Continuous fun r : ι → ℂ ↦ r j).comp
        (continuous_apply i : Continuous fun M : Matrix ι ι ℂ ↦ M i)).comp
        ((continuous_modularPower hσ (A k)).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ Complex.I).mul Complex.continuous_ofReal))
    have hcB : Continuous (fun t : ℝ ↦ modularPower σ (Complex.I * t) (B k) p q) :=
      ((continuous_apply q : Continuous fun r : ι → ℂ ↦ r q).comp
        (continuous_apply p : Continuous fun M : Matrix ι ι ℂ ↦ M p)).comp
        ((continuous_modularPower hσ (B k)).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ Complex.I).mul Complex.continuous_ofReal))
    exact (hcB.mul hcA).smul continuous_const
  V_isometry t ξ η := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    change normTrace (gram L (tV σ t x) (tV σ t y) * σ) = normTrace (gram L x y * σ)
    have hcomm : matrixCpow σ (-(Complex.I * t)) * σ = σ * matrixCpow σ (-(Complex.I * t)) := by
      simpa only [matrixCpow_one hσ] using (matrixCpow_commute hσ (-(Complex.I * t)) 1).eq
    rw [gram_tV hσ hL hsym t x y, modularPower_def,
      Matrix.mul_assoc (matrixCpow σ (Complex.I * t)),
      Matrix.mul_assoc (matrixCpow σ (Complex.I * t)),
      Matrix.mul_assoc (gram L x y), hcomm, ← Matrix.mul_assoc (gram L x y) σ _,
      normTrace_mul_comm (matrixCpow σ _), Matrix.mul_assoc _ _ (matrixCpow σ _),
      ← matrixCpow_add hσ, neg_add_cancel, matrixCpow_zero hσ, Matrix.mul_one]
  V_bimod t A ξ B := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tV_bimod hσ t A x B)
  J :=
    { toFun := fun ξ ↦ Quotient.liftOn ξ.toQuot (fun x ↦ qMk hσ hL (tJ σ x)) fun x y h ↦ by
        have hxy : x - y ∈ fodcNullspace hσ L hL :=
          (Submodule.Quotient.eq (fodcNullspace hσ L hL)).mp (Quotient.sound h)
        have hJ := tJ_mem_nullspace hσ hL hsym hxy
        rw [map_sub] at hJ
        exact qMk_eq_iff.mpr hJ
      map_add' := fun ξ η ↦ by
        obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
        obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
        exact congrArg (qMk hσ hL) (map_add (tJ σ) x y)
      map_smul' := fun c ξ ↦ by
        obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
        exact congrArg (qMk hσ hL) (map_smulₛₗ (tJ σ) c x) }
  J_bimod A ξ B := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tJ_bimod hσ A x B)
  J_inner ξ η := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨y, rfl⟩ := qMk_surjective hσ hL η
    exact normTrace_gram_tJ hσ hL hsym x y
  J_comm_V t ξ := by
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    exact congrArg (qMk hσ hL) (tJ_comm_tV hσ t x)
  partialMap :=
    { toFun := fun A ↦ qMk hσ hL (A ⊗ₜ[ℂ] 1)
      map_add' := fun A B ↦ by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c A ↦ by rw [← TensorProduct.smul_tmul', map_smul]; rfl }
  partialMap_mul A B := by
    refine congrArg (qMk hσ hL) ?_
    change (A * B) ⊗ₜ[ℂ] 1 = tLeft A (B ⊗ₜ[ℂ] 1) + tRight B (A ⊗ₜ[ℂ] 1)
    simp [tLeft_tmul, tRight_tmul]
  partialMap_modular t A := by
    refine congrArg (qMk hσ hL) ?_
    simp [tV_tmul, modularPower_one_mat hσ]
  partialMap_J A := by
    change qMk hσ hL (modularPower σ (1 / 2) Aᴴ ⊗ₜ[ℂ] 1) = qMk hσ hL (tJ σ (A ⊗ₜ[ℂ] 1))
    rw [qMk_eq_iff, tJ_tmul, Matrix.mul_one, Matrix.conjTranspose_one, modularPower_one_mat hσ,
      sub_sub_cancel]
    exact one_tmul_mem_nullspace hσ hL (modularPower σ (1 / 2) Aᴴ)
  span_eq_top := by
    rw [eq_top_iff]; intro ξ _
    obtain ⟨x, rfl⟩ := qMk_surjective hσ hL ξ
    obtain ⟨m, A, B, rfl⟩ := exists_sum_tmul x
    rw [map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ?_
    refine ⟨A k, B k, ?_⟩
    change qMk hσ hL (A k ⊗ₜ[ℂ] B k) = qMk hσ hL (tRight (B k) (A k ⊗ₜ[ℂ] 1))
    simp [tRight_tmul]
  modInner_partialMap A B := by
    change gram L (A ⊗ₜ[ℂ] 1) (B ⊗ₜ[ℂ] 1) = carreDuChamp L A B
    simp [gram_tmul]

end FODCExistence

/-- Every GNS-symmetric quantum Markov semigroup generator admits a first-order differential
calculus (`prop:fodc`, existence). -/
theorem exists_firstOrderDiffCalc.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hL : IsQMSGenerator L) (hsym : IsGNSSymmetric σ L) :
    Nonempty (FirstOrderDiffCalc.{u, u} hσ L) :=
  ⟨canonicalFODC hσ hL hsym⟩

section FODCUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {σ : Matrix ι ι ℂ} {hσ : σ.PosDef} {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

private noncomputable def liftPartialRight (C : FirstOrderDiffCalc hσ L) :
    MatPair ι →ₗ[ℂ] C.F :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun B ↦ HilbertCStarBimodule.rightAct (C.partialMap A) B
          map_add' := fun B₁ B₂ ↦ HilbertCStarBimodule.rightAct_add_right _ B₁ B₂
          map_smul' := fun c B ↦ HilbertCStarBimodule.rightAct_smul_right _ c B }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ by
        simp only [map_add, HilbertCStarBimodule.rightAct_add_left, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c A ↦ LinearMap.ext fun B ↦ by
        simp only [map_smul, HilbertCStarBimodule.rightAct_smul_left, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }

@[simp] private lemma liftPartialRight_tmul (C : FirstOrderDiffCalc hσ L) (A B : Matrix ι ι ℂ) :
    liftPartialRight C (A ⊗ₜ[ℂ] B) = HilbertCStarBimodule.rightAct (C.partialMap A) B := rfl

private lemma liftPartialRight_surjective (C : FirstOrderDiffCalc hσ L) :
    Function.Surjective (liftPartialRight C) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← C.span_eq_top, Submodule.span_le]
  rintro _ ⟨A, B, rfl⟩
  exact ⟨A ⊗ₜ[ℂ] B, rfl⟩

private lemma modInner_liftPartialRight (C : FirstOrderDiffCalc hσ L) (x y : MatPair ι) :
    HilbertCStarBimodule.modInner (liftPartialRight C x) (liftPartialRight C y) = gram L x y := by
  induction x using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      simp only [liftPartialRight_tmul, modInner_rightAct_left, modInner_rightAct_right,
        C.modInner_partialMap, gram_tmul]
    | add u v ihu ihv =>
      simp only [map_add, HilbertCStarBimodule.modInner_add_right, gram_add_right, ihu, ihv]
  | add u v ihu ihv =>
    simp only [map_add, HilbertCStarBimodule.modInner_add_left, gram_add_left, ihu, ihv]

private lemma ker_liftPartialRight_eq (C C' : FirstOrderDiffCalc hσ L) :
    LinearMap.ker (liftPartialRight C) = LinearMap.ker (liftPartialRight C') := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← HilbertCStarBimodule.modInner_self_eq_zero_iff,
    ← HilbertCStarBimodule.modInner_self_eq_zero_iff (F := C'.F),
    modInner_liftPartialRight C x x, modInner_liftPartialRight C' x x]

private lemma liftPartialRight_leftAct (C : FirstOrderDiffCalc hσ L) (X : Matrix ι ι ℂ)
    (x : MatPair ι) :
    liftPartialRight C (tLeft X x) = HilbertCStarBimodule.leftAct X (liftPartialRight C x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [tLeft_tmul, map_sub, liftPartialRight_tmul, C.partialMap_mul,
      HilbertCStarBimodule.rightAct_add_left, HilbertCStarBimodule.bimod_assoc,
      HilbertCStarBimodule.rightAct_mul, add_sub_cancel_right]
  | add u v ihu ihv =>
    simp only [map_add, HilbertCStarBimodule.leftAct_add_right, ihu, ihv]

private lemma liftPartialRight_rightAct (C : FirstOrderDiffCalc hσ L) (Y : Matrix ι ι ℂ)
    (x : MatPair ι) :
    liftPartialRight C (tRight Y x) = HilbertCStarBimodule.rightAct (liftPartialRight C x) Y := by
  induction x using TensorProduct.inductionOn with
  | tmul A B => simp [HilbertCStarBimodule.rightAct_mul]
  | add u v ihu ihv =>
    simp only [map_add, HilbertCStarBimodule.rightAct_add_left, ihu, ihv]

private lemma liftPartialRight_V (C : FirstOrderDiffCalc hσ L) (t : ℝ) (x : MatPair ι) :
    liftPartialRight C (tV σ t x) = C.V t (liftPartialRight C x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    rw [tV_tmul, liftPartialRight_tmul, liftPartialRight_tmul, C.partialMap_modular]
    have hVb := C.V_bimod t 1 (C.partialMap A) B
    rw [HilbertCStarBimodule.leftAct_one, modularPower_one_mat hσ,
      HilbertCStarBimodule.leftAct_one] at hVb
    exact hVb.symm
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

private lemma liftPartialRight_J (C : FirstOrderDiffCalc hσ L) (x : MatPair ι) :
    liftPartialRight C (tJ σ x) = C.J (liftPartialRight C x) := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    rw [tJ_tmul, map_sub, liftPartialRight_tmul, liftPartialRight_tmul, liftPartialRight_tmul,
      HilbertCStarBimodule.rightAct_one, Matrix.conjTranspose_mul, modularPower_mul hσ,
      C.partialMap_mul, add_sub_cancel_right, C.partialMap_J A]
    have hJb := C.J_bimod 1 (C.partialMap A) B
    rw [HilbertCStarBimodule.leftAct_one, Matrix.conjTranspose_one, modularPower_one_mat hσ,
      HilbertCStarBimodule.rightAct_one] at hJb
    exact hJb.symm
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

/-- Canonical unitary bimodule isomorphism $\Phi : C.F \to C'.F$ between any two first-order
differential calculi for the same generator (`prop:fodc`, uniqueness). -/
noncomputable def fodcIso (C C' : FirstOrderDiffCalc hσ L) : C.F →ₗ[ℂ] C'.F :=
  ((LinearMap.ker (liftPartialRight C)).liftQ (liftPartialRight C') (by
    rw [ker_liftPartialRight_eq C C'])).comp
      ((liftPartialRight C).quotKerEquivOfSurjective
        (liftPartialRight_surjective C)).symm.toLinearMap

private lemma fodcIso_liftPartialRight (C C' : FirstOrderDiffCalc hσ L) (x : MatPair ι) :
    fodcIso C C' (liftPartialRight C x) = liftPartialRight C' x := by
  dsimp only [fodcIso, LinearMap.comp_apply]
  have hsymm : ((liftPartialRight C).quotKerEquivOfSurjective
      (liftPartialRight_surjective C)).symm (liftPartialRight C x) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [LinearEquiv.coe_coe, hsymm]; rfl

lemma fodcIso_partialMap (C C' : FirstOrderDiffCalc hσ L) (A : Matrix ι ι ℂ) :
    fodcIso C C' (C.partialMap A) = C'.partialMap A := by
  have h1 : C.partialMap A = liftPartialRight C (A ⊗ₜ[ℂ] 1) := by
    simp [liftPartialRight_tmul, HilbertCStarBimodule.rightAct_one]
  have h2 : C'.partialMap A = liftPartialRight C' (A ⊗ₜ[ℂ] 1) := by
    simp [liftPartialRight_tmul, HilbertCStarBimodule.rightAct_one]
  rw [h1, h2, fodcIso_liftPartialRight]

lemma fodcIso_leftAct (C C' : FirstOrderDiffCalc hσ L) (A : Matrix ι ι ℂ) (ξ : C.F) :
    fodcIso C C' (HilbertCStarBimodule.leftAct A ξ) =
      HilbertCStarBimodule.leftAct A (fodcIso C C' ξ) := by
  obtain ⟨x, rfl⟩ := liftPartialRight_surjective C ξ
  rw [← liftPartialRight_leftAct, fodcIso_liftPartialRight, fodcIso_liftPartialRight,
    liftPartialRight_leftAct]

lemma fodcIso_rightAct (C C' : FirstOrderDiffCalc hσ L) (ξ : C.F) (B : Matrix ι ι ℂ) :
    fodcIso C C' (HilbertCStarBimodule.rightAct ξ B) =
      HilbertCStarBimodule.rightAct (fodcIso C C' ξ) B := by
  obtain ⟨x, rfl⟩ := liftPartialRight_surjective C ξ
  rw [← liftPartialRight_rightAct, fodcIso_liftPartialRight, fodcIso_liftPartialRight,
    liftPartialRight_rightAct]

lemma fodcIso_modInner (C C' : FirstOrderDiffCalc hσ L) (ξ η : C.F) :
    HilbertCStarBimodule.modInner (fodcIso C C' ξ) (fodcIso C C' η) =
      HilbertCStarBimodule.modInner ξ η := by
  obtain ⟨x, rfl⟩ := liftPartialRight_surjective C ξ
  obtain ⟨y, rfl⟩ := liftPartialRight_surjective C η
  rw [fodcIso_liftPartialRight, fodcIso_liftPartialRight,
    modInner_liftPartialRight C, modInner_liftPartialRight C']

lemma fodcIso_V (C C' : FirstOrderDiffCalc hσ L) (t : ℝ) (ξ : C.F) :
    fodcIso C C' (C.V t ξ) = C'.V t (fodcIso C C' ξ) := by
  obtain ⟨x, rfl⟩ := liftPartialRight_surjective C ξ
  rw [← liftPartialRight_V, fodcIso_liftPartialRight, fodcIso_liftPartialRight, liftPartialRight_V]

lemma fodcIso_J (C C' : FirstOrderDiffCalc hσ L) (ξ : C.F) :
    fodcIso C C' (C.J ξ) = C'.J (fodcIso C C' ξ) := by
  obtain ⟨x, rfl⟩ := liftPartialRight_surjective C ξ
  rw [← liftPartialRight_J, fodcIso_liftPartialRight, fodcIso_liftPartialRight, liftPartialRight_J]

lemma fodcIso_bijective (C C' : FirstOrderDiffCalc hσ L) :
    Function.Bijective (fodcIso C C') := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun ξ h ↦ ?_, fun η ↦ ?_⟩
  · rw [← HilbertCStarBimodule.modInner_self_eq_zero_iff (F := C.F), ← fodcIso_modInner C C' ξ ξ,
      h, modInner_zero_left]
  · obtain ⟨x, rfl⟩ := liftPartialRight_surjective C' η
    exact ⟨liftPartialRight C x, fodcIso_liftPartialRight C C' x⟩

lemma fodcIso_eq_of_rightAct_partialMap (C C' : FirstOrderDiffCalc hσ L)
    (Ψ : C.F →ₗ[ℂ] C'.F)
    (hright : ∀ ξ B,
      Ψ (HilbertCStarBimodule.rightAct ξ B) = HilbertCStarBimodule.rightAct (Ψ ξ) B)
    (hpart : ∀ A, Ψ (C.partialMap A) = C'.partialMap A) :
    Ψ = fodcIso C C' := by
  refine LinearMap.ext fun ξ ↦ ?_
  have hmem : ξ ∈ Submodule.span ℂ {ζ : C.F | ∃ A B : Matrix ι ι ℂ,
      ζ = HilbertCStarBimodule.rightAct (C.partialMap A) B} := by
    rw [C.span_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨A, B, rfl⟩
    rw [hright, hpart, fodcIso_rightAct, fodcIso_partialMap]
  · simp
  · intro u v _ _ ihu ihv; simp [ihu, ihv]
  · intro c u _ ihu; simp [ihu]

/-- Existence and uniqueness of the unitary bimodule isomorphism $\Phi : F \to F'$ between any
two first-order differential calculi (`prop:fodc`, uniqueness). -/
theorem existsUnique_fodc_iso (C C' : FirstOrderDiffCalc hσ L) :
    ∃! Φ : C.F →ₗ[ℂ] C'.F,
      (∀ A ξ, Φ (HilbertCStarBimodule.leftAct A ξ) = HilbertCStarBimodule.leftAct A (Φ ξ)) ∧
      (∀ ξ B, Φ (HilbertCStarBimodule.rightAct ξ B) = HilbertCStarBimodule.rightAct (Φ ξ) B) ∧
      (∀ ξ η, HilbertCStarBimodule.modInner (Φ ξ) (Φ η) = HilbertCStarBimodule.modInner ξ η) ∧
      (∀ t ξ, Φ (C.V t ξ) = C'.V t (Φ ξ)) ∧
      (∀ ξ, Φ (C.J ξ) = C'.J (Φ ξ)) ∧
      (∀ A, Φ (C.partialMap A) = C'.partialMap A) := by
  refine ⟨fodcIso C C', ⟨fodcIso_leftAct C C', fodcIso_rightAct C C', fodcIso_modInner C C',
    fodcIso_V C C', fodcIso_J C C', fodcIso_partialMap C C'⟩, ?_⟩
  rintro Ψ ⟨-, hright, -, -, -, hpart⟩
  exact fodcIso_eq_of_rightAct_partialMap C C' Ψ hright hpart

section CalculusIndependence

private lemma hasDerivAt_exp_fodcGenerator (D : FirstOrderDiffCalc hσ L)
    (ζ : GNSBimodule D.F hσ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator D) ζ)
      (fodcGenerator D ζ) 0 := by
  have : CompleteSpace (GNSBimodule D.F hσ) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℝ (GNSBimodule D.F hσ →L[ℂ] GNSBimodule D.F hσ) :=
    NormedAlgebra.restrictScalars ℝ ℂ _
  have hof : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator D))
      (fodcGenerator D) 0 := by
    simpa [Complex.coe_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (fodcGenerator D) 0
  have hclm := ((ContinuousLinearMap.apply ℂ (GNSBimodule D.F hσ) ζ).restrictScalars
    ℝ).hasFDerivAt (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator D)) |>.comp_hasDerivAt 0 hof
  simpa [Function.comp_def] using hclm

lemma fodcIso_analyticExtension (C C' : FirstOrderDiffCalc hσ L) (z : ℂ) (ξ : C.F) :
    fodcIso C C' (analyticExtension C z ξ) = analyticExtension C' z (fodcIso C C' ξ) := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  have : CompleteSpace (GNSBimodule C'.F hσ) := FiniteDimensional.completeSpace ℂ _
  let Φg : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C'.F hσ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ toGNSBimodule C'.F hσ (fodcIso C C' η.toVal)
        map_add' := fun x y ↦ by apply GNSBimodule.ext; simp
        map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp }
  have hreal : ∀ (t : ℝ) (η : GNSBimodule C.F hσ),
      Φg (NormedSpace.exp ((t : ℂ) • fodcGenerator C) η) =
        NormedSpace.exp ((t : ℂ) • fodcGenerator C') (Φg η) := fun t η ↦ by
    apply GNSBimodule.ext
    have hv1 := exp_fodcGenerator_real C t η.toVal
    have hv2 := exp_fodcGenerator_real C' t (fodcIso C C' η.toVal)
    change fodcIso C C' (NormedSpace.exp ((t : ℂ) • fodcGenerator C)
        (toGNSBimodule C.F hσ η.toVal)).toVal =
      (NormedSpace.exp ((t : ℂ) • fodcGenerator C')
        (toGNSBimodule C'.F hσ (fodcIso C C' η.toVal))).toVal
    rw [hv1, hv2]; exact fodcIso_V C C' t η.toVal
  have hG : ∀ η : GNSBimodule C.F hσ,
      Φg (fodcGenerator C η) = fodcGenerator C' (Φg η) := fun η ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C') (Φg η))
        (Φg (fodcGenerator C η)) 0 := by
      have hclm := ((Φg.restrictScalars ℝ).hasFDerivAt
        (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C) η)).comp_hasDerivAt 0
        (hasDerivAt_exp_fodcGenerator C η)
      exact hclm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hreal t η).symm)
    exact hd1.unique (hasDerivAt_exp_fodcGenerator C' (Φg η))
  have hpow : ∀ (n : ℕ) (η : GNSBimodule C.F hσ),
      Φg (((z • fodcGenerator C) ^ n) η) = ((z • fodcGenerator C') ^ n) (Φg η) := by
    intro n; induction n with
    | zero => intro η; simp
    | succ n ih =>
      intro η
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, smul_apply, Φg.map_smul, hG, ih]
  let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (GNSBimodule C'.F hσ →L[ℂ] GNSBimodule C'.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • fodcGenerator C)).mapL
    (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ))).mapL Φg
  have hsum2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • fodcGenerator C')).mapL
    (ContinuousLinearMap.apply ℂ (GNSBimodule C'.F hσ) (Φg (toGNSBimodule C.F hσ ξ)))
  have hseq : ∀ n : ℕ,
      Φg ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ))
        ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) =
      (ContinuousLinearMap.apply ℂ (GNSBimodule C'.F hσ) (Φg (toGNSBimodule C.F hσ ξ)))
        ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C') ^ n) := fun n ↦ by
    simp only [ContinuousLinearMap.apply_apply, smul_apply, Φg.map_smul, hpow n]
  have h1' : HasSum (fun n : ℕ ↦
      (ContinuousLinearMap.apply ℂ (GNSBimodule C'.F hσ) (Φg (toGNSBimodule C.F hσ ξ)))
        ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C') ^ n))
      (Φg (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ))) := by
    rw [show (fun n : ℕ ↦
        (ContinuousLinearMap.apply ℂ (GNSBimodule C'.F hσ) (Φg (toGNSBimodule C.F hσ ξ)))
          ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C') ^ n)) =
        fun n : ℕ ↦ Φg ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
          (toGNSBimodule C.F hσ ξ)) ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) from
      funext fun n ↦ (hseq n).symm]
    exact hsum1
  exact congrArg GNSBimodule.toVal (h1'.unique hsum2)

lemma fodcIso_twistedV (C C' : FirstOrderDiffCalc hσ L) (ρ : Matrix ι ι ℂ) (z : ℂ) (ξ : C.F) :
    fodcIso C C' (twistedV C ρ z ξ) = twistedV C' ρ z (fodcIso C C' ξ) := by
  simp only [twistedV_def, fodcIso_rightAct, fodcIso_leftAct, fodcIso_analyticExtension]

lemma fodcIso_weightedInner (C C' : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ η : C.F) :
    weightedInner C' Λ hρ (fodcIso C C' ξ) (fodcIso C C' η) =
      weightedInner C Λ hρ ξ η := by
  let S : GNSBimodule C.F hρ →ₗ[ℂ] GNSBimodule C'.F hρ :=
    { toFun := fun ζ ↦ toGNSBimodule C'.F hρ (fodcIso C C' ζ.toVal)
      map_add' := fun x y ↦ by apply GNSBimodule.ext; simp
      map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp }
  have hS_comm : S.comp (twistedVNegI C hρ) = (twistedVNegI C' hρ).comp S :=
    LinearMap.ext fun ζ ↦ GNSBimodule.ext (fodcIso_twistedV C C' ρ (-Complex.I) ζ.toVal)
  have hcfc := (twistedVNegI_isPositive C hρ).isSymmetric.comp_cfc_eq_cfc_comp
    (twistedVNegI_isPositive C' hρ).isSymmetric hS_comm (fun t ↦ Λ 1 t)
  have hS_inn : ∀ u v : GNSBimodule C.F hρ, ⟪S u, S v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
    change normTrace (HilbertCStarBimodule.modInner (fodcIso C C' u.toVal)
        (fodcIso C C' v.toVal) * ρ) =
      normTrace (HilbertCStarBimodule.modInner u.toVal v.toVal * ρ)
    rw [fodcIso_modInner C C']
  rw [weightedInner_def, weightedInner_def]
  have hcfc_η := LinearMap.congr_fun hcfc (toGNSBimodule C.F hρ η)
  change ⟪S (toGNSBimodule C.F hρ ξ),
    (((twistedVNegI_isPositive C' hρ).isSymmetric.cfc (fun t ↦ Λ 1 t)).comp S)
      (toGNSBimodule C.F hρ η)⟫_ℂ = _
  rw [← hcfc_η, LinearMap.comp_apply, hS_inn]

lemma weightedNormSq_partialMap_eq (C C' : FirstOrderDiffCalc hσ L) (Λ : ℝ → ℝ → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ) :
    weightedNormSq C' Λ hρ (C'.partialMap A) = weightedNormSq C Λ hρ (C.partialMap A) := by
  rw [weightedNormSq_def, weightedNormSq_def, ← fodcIso_partialMap C C' A, fodcIso_weightedInner]

end CalculusIndependence

end FODCUniqueness

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
