module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Papers.arxiv_2404_19305.ScalarQuantities
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Integer Tensor Powers and Basis-Independent Cancellation

This module formalizes integer tensor powers `W^ℓ` (`ℓ ∈ ℤ`) of one-dimensional real quantity
spaces, their induced positive rays, singleton bases associated with nonzero units, and the
canonical basis-independent cancellation linear equivalence `W^ℓ ⊗[ℝ] W^m ≃ₗ[ℝ] W^(ℓ + m)`
constructed via factorwise `cancelSingle` contraction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.intTensorPow`: integer tensor powers `W^ℓ` (`ℓ ≥ 0` via `W` and
  `ℓ < 0` via `Module.Dual ℝ W`).
* `Papers.arxiv_2404_19305.intPowZeroEquiv`, `Papers.arxiv_2404_19305.intPowOneEquiv`,
  `Papers.arxiv_2404_19305.intPowNegOneEquiv`, and `Papers.arxiv_2404_19305.intPowCast`:
  canonical linear equivalences at exponents `0`, `1`, `-1`, and along exponent equalities.
* `Papers.arxiv_2404_19305.zpowQuantity`: integer tensor power `w^ℓ` of a nonzero quantity `w`.
* `Papers.arxiv_2404_19305.intPowPos`: induced positive ray on `intTensorPow W ℓ`.
* `Papers.arxiv_2404_19305.cancelPowHom` and `Papers.arxiv_2404_19305.cancelPow`:
  canonical basis-independent multi-contraction linear map and equivalence
  `intTensorPow W ℓ ⊗[ℝ] intTensorPow W m ≃ₗ[ℝ] intTensorPow W (ℓ + m)`, together with its
  associativity, commutativity, unit, inverse-cancellation, and single-step contraction laws.

## Source correspondence

* `SSPDRevision.tex`, Section `sec:SQ` (lines 527–554 and 578–586): equations `Riell1`, `Riell2`,
  `Rik1`, `Rik2`, `defisoc`, and `definvprod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module TensorProduct PiTensorProduct FiniteDimensional

private def piUnitEquiv (ι : Type*) : (ι → Unit) ≃ Unit where
  toFun _ := ()
  invFun _ _ := ()
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := rfl

private noncomputable def chooseNonzero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) : {w : W // w ≠ 0} :=
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  ⟨Classical.choose (exists_ne (0 : W)), Classical.choose_spec (exists_ne (0 : W))⟩

/-- Integer tensor power `W^ℓ` of a real vector space `W`: `⨂[ℝ] (_ : Fin k), W` for `ℓ = k ≥ 0`,
and `⨂[ℝ] (_ : Fin (k + 1)), Module.Dual ℝ W` for `ℓ = -(k + 1) < 0`. -/
def intTensorPow (W : Type u) [AddCommGroup W] [Module ℝ W] : ℤ → Type u
  | Int.ofNat k => ⨂[ℝ] (_ : Fin k), W
  | Int.negSucc k => ⨂[ℝ] (_ : Fin (k + 1)), Module.Dual ℝ W

/-- Additive commutative group structure on `intTensorPow W ℓ`. -/
instance instAddCommGroupIntTensorPow (W : Type u) [AddCommGroup W] [Module ℝ W] (ℓ : ℤ) :
    AddCommGroup (intTensorPow W ℓ) :=
  match ℓ with
  | Int.ofNat k => inferInstanceAs (AddCommGroup (⨂[ℝ] (_ : Fin k), W))
  | Int.negSucc k => inferInstanceAs (AddCommGroup (⨂[ℝ] (_ : Fin (k + 1)), Module.Dual ℝ W))

/-- Real vector space structure on `intTensorPow W ℓ`. -/
instance instModuleIntTensorPow (W : Type u) [AddCommGroup W] [Module ℝ W] (ℓ : ℤ) :
    Module ℝ (intTensorPow W ℓ) :=
  match ℓ with
  | Int.ofNat k => inferInstanceAs (Module ℝ (⨂[ℝ] (_ : Fin k), W))
  | Int.negSucc k => inferInstanceAs (Module ℝ (⨂[ℝ] (_ : Fin (k + 1)), Module.Dual ℝ W))

/-- Canonical isomorphism `intTensorPow W 0 ≃ₗ[ℝ] ℝ` identifying a zeroth tensor power with
dimensionless scalars. -/
noncomputable def intPowZeroEquiv (W : Type u) [AddCommGroup W] [Module ℝ W] :
    intTensorPow W 0 ≃ₗ[ℝ] ℝ :=
  PiTensorProduct.isEmptyEquiv (Fin 0)

/-- Canonical isomorphism `intTensorPow W 1 ≃ₗ[ℝ] W`. -/
noncomputable def intPowOneEquiv (W : Type u) [AddCommGroup W] [Module ℝ W] :
    intTensorPow W 1 ≃ₗ[ℝ] W :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

/-- Canonical isomorphism `intTensorPow W (-1) ≃ₗ[ℝ] Module.Dual ℝ W`. -/
noncomputable def intPowNegOneEquiv (W : Type u) [AddCommGroup W] [Module ℝ W] :
    intTensorPow W (-1) ≃ₗ[ℝ] Module.Dual ℝ W :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

/-- Integer tensor power `w^ℓ ∈ intTensorPow W ℓ` of a nonzero element `w ∈ W` in a
one-dimensional real vector space. -/
noncomputable def zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) : (ℓ : ℤ) → intTensorPow W ℓ
  | Int.ofNat k => ⨂ₜ[ℝ] (_ : Fin k), w
  | Int.negSucc k => ⨂ₜ[ℝ] (_ : Fin (k + 1)), dualInv hdim w hw

@[simp]
theorem intPowZeroEquiv_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    intPowZeroEquiv W (zpowQuantity hdim w hw 0) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) (fun _ ↦ w)

@[simp]
theorem intPowOneEquiv_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    intPowOneEquiv W (zpowQuantity hdim w hw 1) = w :=
  PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ ↦ w)

@[simp]
theorem intPowNegOneEquiv_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    intPowNegOneEquiv W (zpowQuantity hdim w hw (-1)) = dualInv hdim w hw :=
  PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ ↦ dualInv hdim w hw)

private theorem tprod_const_smul {ι : Type*} [Fintype ι] {M : Type u} [AddCommGroup M]
    [Module ℝ M] (c : ℝ) (m : M) :
    (⨂ₜ[ℝ] (_ : ι), (c • m)) = (c ^ Fintype.card ι) • (⨂ₜ[ℝ] (_ : ι), m) := by
  classical
  simpa using MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℝ (s := fun _ : ι ↦ M))
    (fun _ : ι ↦ c) (fun _ : ι ↦ m)

/-- Scaling law `(c • w)^ℓ = c^ℓ • w^ℓ` for integer tensor powers of nonzero quantities. -/
theorem zpowQuantity_smul {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0) (ℓ : ℤ) :
    zpowQuantity hdim (c • w) (smul_ne_zero hc hw) ℓ =
      (c ^ ℓ) • zpowQuantity hdim w hw ℓ := by
  cases ℓ with
  | ofNat k =>
    change (⨂ₜ[ℝ] (_ : Fin k), (c • w)) = (c ^ (k : ℤ)) • (⨂ₜ[ℝ] (_ : Fin k), w)
    rw [tprod_const_smul, Fintype.card_fin, zpow_natCast]
  | negSucc k =>
    change (⨂ₜ[ℝ] (_ : Fin (k + 1)), dualInv hdim (c • w) (smul_ne_zero hc hw)) =
      (c ^ Int.negSucc k) • (⨂ₜ[ℝ] (_ : Fin (k + 1)), dualInv hdim w hw)
    simp only [dualInv_smul hdim hw hc]
    rw [tprod_const_smul, Fintype.card_fin, zpow_negSucc, inv_pow]

/-- Singleton basis on `intTensorPow W ℓ` induced by `w^ℓ` for `w ≠ 0`. -/
noncomputable def basisIntTensorPow {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) :
    (ℓ : ℤ) → Basis Unit ℝ (intTensorPow W ℓ)
  | Int.ofNat k =>
    have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
    (Basis.piTensorProduct
      (fun _ : Fin k ↦ FiniteDimensional.basisSingleton Unit hdim w hw)).reindex
      (piUnitEquiv (Fin k))
  | Int.negSucc k =>
    have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
    have hdim_dual : Module.finrank ℝ (Module.Dual ℝ W) = 1 := by
      rw [Subspace.dual_finrank_eq, hdim]
    have hdw : dualInv hdim w hw ≠ 0 := dualInv_ne_zero hdim w hw
    (Basis.piTensorProduct (fun _ : Fin (k + 1) ↦
      FiniteDimensional.basisSingleton Unit hdim_dual (dualInv hdim w hw) hdw)).reindex
      (piUnitEquiv (Fin (k + 1)))

@[simp]
theorem basisIntTensorPow_apply {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ : ℤ) :
    basisIntTensorPow hdim hw ℓ () = zpowQuantity hdim w hw ℓ := by
  cases ℓ with
  | ofNat k =>
    change ((Basis.piTensorProduct _).reindex (piUnitEquiv (Fin k))) () = ⨂ₜ[ℝ] (_ : Fin k), w
    rw [Basis.reindex_apply, Basis.piTensorProduct_apply]
    simp [FiniteDimensional.basisSingleton_apply]
  | negSucc k =>
    change ((Basis.piTensorProduct _).reindex (piUnitEquiv (Fin (k + 1)))) () =
      ⨂ₜ[ℝ] (_ : Fin (k + 1)), dualInv hdim w hw
    rw [Basis.reindex_apply, Basis.piTensorProduct_apply]
    simp [FiniteDimensional.basisSingleton_apply]

@[simp]
theorem basisIntTensorPow_repr_self {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ : ℤ) :
    (basisIntTensorPow hdim hw ℓ).repr (zpowQuantity hdim w hw ℓ) () = 1 := by
  rw [← basisIntTensorPow_apply hdim hw ℓ, Basis.repr_self, Finsupp.single_eq_same]

theorem finrank_intTensorPow {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (ℓ : ℤ) :
    Module.finrank ℝ (intTensorPow W ℓ) = 1 := by
  obtain ⟨w, hw⟩ := chooseNonzero hdim
  simpa using finrank_eq_card_basis (basisIntTensorPow hdim hw ℓ)

theorem zpowQuantity_ne_zero {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ : ℤ) :
    zpowQuantity hdim w hw ℓ ≠ 0 := by
  rw [← basisIntTensorPow_apply hdim hw ℓ]
  exact (basisIntTensorPow hdim hw ℓ).ne_zero ()

/-- Positive ray on `intTensorPow W ℓ` induced by a positive ray `P` on `W`. -/
def intPowPos {W : Type u} [AddCommGroup W] [Module ℝ W] (P : Set W) :
    (ℓ : ℤ) → Set (intTensorPow W ℓ)
  | Int.ofNat k =>
    {z | ∃ c : ℝ, 0 < c ∧ ∃ f : Fin k → W, (∀ j, f j ∈ P) ∧ z = c • ⨂ₜ[ℝ] j, f j}
  | Int.negSucc k =>
    {z | ∃ c : ℝ, 0 < c ∧ ∃ f : Fin (k + 1) → Module.Dual ℝ W,
      (∀ j, f j ∈ dualPos P) ∧ z = c • ⨂ₜ[ℝ] j, f j}

theorem zpowQuantity_mem_intPowPos {W : Type u} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} (hw : w ∈ P) (ℓ : ℤ) :
    zpowQuantity hP.finrank_eq_one w (hP.ne_zero_of_mem hw) ℓ ∈ intPowPos P ℓ := by
  cases ℓ with
  | ofNat k =>
    exact ⟨1, one_pos, fun _ ↦ w, fun _ ↦ hw, (one_smul ℝ _).symm⟩
  | negSucc k =>
    exact ⟨1, one_pos, fun _ ↦ dualInv hP.finrank_eq_one w (hP.ne_zero_of_mem hw),
      fun _ ↦ dualInv_mem_dualPos hP hw, (one_smul ℝ _).symm⟩

/-- Every integer tensor power of a one-dimensional positive ray is a one-dimensional positive
ray. -/
theorem isOneDimPosRay_intPowPos {W : Type u} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) (ℓ : ℤ) : IsOneDimPosRay (intPowPos P ℓ) := by
  obtain ⟨e, heP, he0, _⟩ := hP.exists_generator
  let ePow := zpowQuantity hP.finrank_eq_one e he0 ℓ
  have hePowP : ePow ∈ intPowPos P ℓ := zpowQuantity_mem_intPowPos hP heP ℓ
  have hePow0 : ePow ≠ 0 := zpowQuantity_ne_zero hP.finrank_eq_one he0 ℓ
  refine ⟨finrank_intTensorPow hP.finrank_eq_one ℓ, ePow, hePowP, hePow0, fun z ↦ ?_⟩
  constructor
  · cases ℓ with
    | ofNat k =>
      rintro ⟨c, hc, f, hf, rfl⟩
      have hcoord : ∀ j : Fin k, ∃ a : ℝ, 0 < a ∧ f j = a • e :=
        fun j ↦ (hP.mem_iff_exists_pos_smul heP (f j)).mp (hf j)
      choose a ha hfa using hcoord
      refine ⟨c * ∏ j : Fin k, a j, mul_pos hc (Finset.prod_pos fun j _ ↦ ha j), ?_⟩
      have hfeq : f = fun j ↦ a j • e := funext hfa
      rw [hfeq, MultilinearMap.map_smul_univ, smul_smul]
      rfl
    | negSucc k =>
      rintro ⟨c, hc, f, hf, rfl⟩
      have hdual := isOneDimPosRay_dualPos hP
      have hedP := dualInv_mem_dualPos hP heP
      have hcoord : ∀ j : Fin (k + 1),
          ∃ a : ℝ, 0 < a ∧ f j = a • dualInv hP.finrank_eq_one e he0 :=
        fun j ↦ (hdual.mem_iff_exists_pos_smul hedP (f j)).mp (hf j)
      choose a ha hfa using hcoord
      refine ⟨c * ∏ j : Fin (k + 1), a j, mul_pos hc (Finset.prod_pos fun j _ ↦ ha j), ?_⟩
      have hfeq : f = fun j ↦ a j • dualInv hP.finrank_eq_one e he0 := funext hfa
      rw [hfeq, MultilinearMap.map_smul_univ, smul_smul]
      rfl
  · rintro ⟨c, hc, rfl⟩
    cases ℓ with
    | ofNat k =>
      exact ⟨c, hc, fun _ ↦ e, fun _ ↦ heP, rfl⟩
    | negSucc k =>
      exact ⟨c, hc, fun _ ↦ dualInv hP.finrank_eq_one e he0,
        fun _ ↦ dualInv_mem_dualPos hP heP, rfl⟩

/-- Canonical linear equivalence `(⨂[ℝ] (_ : Fin k), W) ≃ₗ[ℝ] intTensorPow W k`. -/
noncomputable def intPowNatEquiv (W : Type u) [AddCommGroup W] [Module ℝ W] (k : ℕ) :
    (⨂[ℝ] (_ : Fin k), W) ≃ₗ[ℝ] intTensorPow W k :=
  LinearEquiv.refl ℝ _

/-- Canonical linear equivalence `(⨂[ℝ] (_ : Fin (k + 1)), Dual ℝ W) ≃ₗ[ℝ] W^(-(k + 1))`. -/
noncomputable def intPowNegSuccEquiv (W : Type u) [AddCommGroup W] [Module ℝ W] (k : ℕ) :
    (⨂[ℝ] (_ : Fin (k + 1)), Module.Dual ℝ W) ≃ₗ[ℝ] intTensorPow W (Int.negSucc k) :=
  LinearEquiv.refl ℝ _

/-- Canonical linear equivalence `W^ℓ₁ ≃ₗ[ℝ] W^ℓ₂` along an exponent equality `ℓ₁ = ℓ₂`. -/
noncomputable def intPowCast (W : Type u) [AddCommGroup W] [Module ℝ W] {ℓ₁ ℓ₂ : ℤ}
    (h : ℓ₁ = ℓ₂) : intTensorPow W ℓ₁ ≃ₗ[ℝ] intTensorPow W ℓ₂ := by
  subst h
  exact LinearEquiv.refl ℝ _

@[simp]
theorem intPowCast_rfl (W : Type u) [AddCommGroup W] [Module ℝ W] (ℓ : ℤ) (x : intTensorPow W ℓ) :
    intPowCast W rfl x = x := by
  unfold intPowCast
  rfl

@[simp]
theorem intPowCast_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) {ℓ₁ ℓ₂ : ℤ} (h : ℓ₁ = ℓ₂) :
    intPowCast W h (zpowQuantity hdim w hw ℓ₁) = zpowQuantity hdim w hw ℓ₂ := by
  subst h
  exact intPowCast_rfl W _ _

theorem intPowCast_trans (W : Type u) [AddCommGroup W] [Module ℝ W] {ℓ₁ ℓ₂ ℓ₃ : ℤ}
    (h₁ : ℓ₁ = ℓ₂) (h₂ : ℓ₂ = ℓ₃) (x : intTensorPow W ℓ₁) :
    intPowCast W h₂ (intPowCast W h₁ x) = intPowCast W (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  simp

theorem intPowCast_symm (W : Type u) [AddCommGroup W] [Module ℝ W] {ℓ₁ ℓ₂ : ℤ} (h : ℓ₁ = ℓ₂) :
    (intPowCast W h).symm = intPowCast W h.symm := by
  subst h
  rfl

theorem intPowCast_eq_cast (W : Type u) [AddCommGroup W] [Module ℝ W] {ℓ₁ ℓ₂ : ℤ} (h : ℓ₁ = ℓ₂)
    (x : intTensorPow W ℓ₁) :
    intPowCast W h x = cast (congrArg (intTensorPow W) h) x := by
  subst h
  exact intPowCast_rfl W _ _

private theorem intPowNatEquiv_tprod_const {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (k : ℕ) :
    intPowNatEquiv W k (⨂ₜ[ℝ] (_ : Fin k), w) = zpowQuantity hdim w hw (Int.ofNat k) :=
  rfl

private theorem intPowNegSuccEquiv_tprod_const {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (k : ℕ) :
    intPowNegSuccEquiv W k (⨂ₜ[ℝ] (_ : Fin (k + 1)), dualInv hdim w hw) =
      zpowQuantity hdim w hw (Int.negSucc k) :=
  rfl

private noncomputable def piPowAddEquiv (M : Type u) [AddCommGroup M] [Module ℝ M] (a b : ℕ) :
    ((⨂[ℝ] (_ : Fin a), M) ⊗[ℝ] (⨂[ℝ] (_ : Fin b), M)) ≃ₗ[ℝ] (⨂[ℝ] (_ : Fin (a + b)), M) :=
  (PiTensorProduct.tmulEquiv ℝ M).trans
    (PiTensorProduct.reindex ℝ (fun _ ↦ M) finSumFinEquiv)

private theorem piPowAddEquiv_tprod_const {M : Type u} [AddCommGroup M] [Module ℝ M] (a b : ℕ)
    (m : M) :
    piPowAddEquiv M a b ((⨂ₜ[ℝ] (_ : Fin a), m) ⊗ₜ[ℝ] (⨂ₜ[ℝ] (_ : Fin b), m)) =
      ⨂ₜ[ℝ] (_ : Fin (a + b)), m := by
  unfold piPowAddEquiv
  rw [LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply]
  have hfun : Sum.elim (fun _ : Fin a ↦ m) (fun _ : Fin b ↦ m) = fun _ ↦ m := by
    ext x
    cases x <;> rfl
  rw [hfun, PiTensorProduct.reindex_tprod]

private noncomputable def piPowSuccRight (M : Type u) [AddCommGroup M] [Module ℝ M] (a : ℕ) :
    (⨂[ℝ] (_ : Fin (a + 1)), M) ≃ₗ[ℝ] ((⨂[ℝ] (_ : Fin a), M) ⊗[ℝ] M) :=
  (piPowAddEquiv M a 1).symm.trans
    (TensorProduct.congr (LinearEquiv.refl ℝ _) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)))

private theorem piPowSuccRight_tprod_snoc {M : Type u} [AddCommGroup M] [Module ℝ M] (a : ℕ)
    (f : Fin a → M) (m : M) :
    piPowSuccRight M a (⨂ₜ[ℝ] i : Fin (a + 1), Fin.snoc (α := fun _ ↦ M) f m i) =
      (⨂ₜ[ℝ] i : Fin a, f i) ⊗ₜ[ℝ] m := by
  unfold piPowSuccRight
  rw [LinearEquiv.trans_apply]
  have h : (piPowAddEquiv M a 1).symm
      (⨂ₜ[ℝ] i : Fin (a + 1), Fin.snoc (α := fun _ ↦ M) f m i) =
      (⨂ₜ[ℝ] i : Fin a, f i) ⊗ₜ[ℝ] (⨂ₜ[ℝ] (_ : Fin 1), m) := by
    rw [LinearEquiv.symm_apply_eq]
    unfold piPowAddEquiv
    rw [LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
    congr 1
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [h, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

private theorem piPowSuccRight_tprod_const {M : Type u} [AddCommGroup M] [Module ℝ M] (a : ℕ)
    (m : M) :
    piPowSuccRight M a (⨂ₜ[ℝ] (_ : Fin (a + 1)), m) =
      (⨂ₜ[ℝ] (_ : Fin a), m) ⊗ₜ[ℝ] m := by
  have hsnoc : (fun _ : Fin (a + 1) ↦ m) = Fin.snoc (α := fun _ ↦ M) (fun _ : Fin a ↦ m) m := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hsnoc]
  exact piPowSuccRight_tprod_snoc a (fun _ ↦ m) m

private noncomputable def piPowSuccLeft (M : Type u) [AddCommGroup M] [Module ℝ M] (b : ℕ) :
    (⨂[ℝ] (_ : Fin (b + 1)), M) ≃ₗ[ℝ] (M ⊗[ℝ] (⨂[ℝ] (_ : Fin b), M)) :=
  (PiTensorProduct.reindex ℝ (fun _ ↦ M) (finCongr (Nat.add_comm b 1))).trans
    ((piPowAddEquiv M 1 b).symm.trans
      (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) (LinearEquiv.refl ℝ _)))

private theorem piPowSuccLeft_tprod_const {M : Type u} [AddCommGroup M] [Module ℝ M] (b : ℕ)
    (m : M) :
    piPowSuccLeft M b (⨂ₜ[ℝ] (_ : Fin (b + 1)), m) =
      m ⊗ₜ[ℝ] (⨂ₜ[ℝ] (_ : Fin b), m) := by
  unfold piPowSuccLeft
  rw [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod, LinearEquiv.trans_apply]
  have h : (piPowAddEquiv M 1 b).symm (⨂ₜ[ℝ] (_ : Fin (1 + b)), m) =
      (⨂ₜ[ℝ] (_ : Fin 1), m) ⊗ₜ[ℝ] (⨂ₜ[ℝ] (_ : Fin b), m) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (piPowAddEquiv_tprod_const 1 b m).symm
  rw [h, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

private noncomputable def cancelNatHom (W : Type u) [AddCommGroup W] [Module ℝ W] :
    (a b : ℕ) →
      ((⨂[ℝ] (_ : Fin a), W) ⊗[ℝ] (⨂[ℝ] (_ : Fin b), Module.Dual ℝ W)) →ₗ[ℝ]
        intTensorPow W ((a : ℤ) - (b : ℤ))
  | 0, 0 =>
    (intPowCast W (by omega : (0 : ℤ) = (0 : ℕ) - (0 : ℕ))).toLinearMap ∘ₗ
      (intPowZeroEquiv W).symm.toLinearMap ∘ₗ
      (TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ
      (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
        (PiTensorProduct.isEmptyEquiv (Fin 0))).toLinearMap
  | 0, b + 1 =>
    (intPowCast W
        (by rw [Int.negSucc_eq]; omega :
          Int.negSucc b = ((0 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ))).toLinearMap ∘ₗ
      (TensorProduct.lid ℝ (intTensorPow W (Int.negSucc b))).toLinearMap ∘ₗ
      (TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
        (intPowNegSuccEquiv W b)).toLinearMap
  | a + 1, 0 =>
    (intPowCast W
        (by omega : ((a + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))).toLinearMap ∘ₗ
      (TensorProduct.rid ℝ (intTensorPow W (a + 1 : ℕ))).toLinearMap ∘ₗ
      (TensorProduct.congr (intPowNatEquiv W (a + 1))
        (PiTensorProduct.isEmptyEquiv (Fin 0))).toLinearMap
  | a + 1, b + 1 =>
    (intPowCast W
        (by omega : (a : ℤ) - (b : ℤ) = ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ))).toLinearMap ∘ₗ
      (TensorProduct.rid ℝ (intTensorPow W ((a : ℤ) - (b : ℤ)))).toLinearMap ∘ₗ
      TensorProduct.map (cancelNatHom W a b) (cancelSingle W) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℝ (⨂[ℝ] (_ : Fin a), W) W
        (⨂[ℝ] (_ : Fin b), Module.Dual ℝ W) (Module.Dual ℝ W)).toLinearMap ∘ₗ
      (TensorProduct.congr (LinearEquiv.refl ℝ ((⨂[ℝ] (_ : Fin a), W) ⊗[ℝ] W))
        (TensorProduct.comm ℝ (Module.Dual ℝ W) (⨂[ℝ] (_ : Fin b), Module.Dual ℝ W))).toLinearMap ∘ₗ
      (TensorProduct.congr (piPowSuccRight W a) (piPowSuccLeft (Module.Dual ℝ W) b)).toLinearMap

private theorem cancelNatHom_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) :
    ∀ a b : ℕ,
      cancelNatHom W a b
          ((⨂ₜ[ℝ] (_ : Fin a), w) ⊗ₜ[ℝ] (⨂ₜ[ℝ] (_ : Fin b), dualInv hdim w hw)) =
        zpowQuantity hdim w hw ((a : ℤ) - (b : ℤ))
  | 0, 0 => by
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_tmul, one_smul]
    have hz : (intPowZeroEquiv W).symm (1 : ℝ) = zpowQuantity hdim w hw 0 := by
      apply (intPowZeroEquiv W).injective
      simp
    rw [hz, intPowCast_zpowQuantity]
  | 0, b + 1 => by
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_tmul, one_smul]
    rw [intPowNegSuccEquiv_tprod_const hdim hw b, intPowCast_zpowQuantity]
  | a + 1, 0 => by
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul, one_smul]
    rw [intPowNatEquiv_tprod_const hdim hw (a + 1)]
    exact intPowCast_zpowQuantity hdim hw _
  | a + 1, b + 1 => by
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      piPowSuccRight_tprod_const, piPowSuccLeft_tprod_const, LinearEquiv.refl_apply,
      TensorProduct.comm_tmul, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      cancelSingle_tmul, dualInv_apply_self, TensorProduct.rid_tmul, one_smul]
    rw [cancelNatHom_zpowQuantity hdim hw a b, intPowCast_zpowQuantity]

private theorem cancelNatHom_succ_one_tprod_snoc {W : Type u} [AddCommGroup W] [Module ℝ W]
    (a : ℕ) (f : Fin a → W) (w : W) (ρ : Module.Dual ℝ W) :
    cancelNatHom W (a + 1) 1
        ((⨂ₜ[ℝ] i : Fin (a + 1), Fin.snoc (α := fun _ ↦ W) f w i) ⊗ₜ[ℝ]
          (⨂ₜ[ℝ] (_ : Fin 1), ρ)) =
      intPowCast W (show (a : ℤ) = ((a + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by omega)
        (intPowNatEquiv W a (cancelSingle W (w ⊗ₜ[ℝ] ρ) • (⨂ₜ[ℝ] i : Fin a, f i))) := by
  change cancelNatHom W (a + 1) (0 + 1) _ = _
  unfold cancelNatHom
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    piPowSuccRight_tprod_snoc, piPowSuccLeft_tprod_const, LinearEquiv.refl_apply,
    TensorProduct.comm_tmul, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
  cases a with
  | zero =>
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_tmul, one_smul,
      TensorProduct.rid_tmul, map_smul]
    have h0 : intPowNatEquiv W 0 (⨂ₜ[ℝ] i : Fin 0, f i) = (intPowZeroEquiv W).symm 1 := by
      apply (intPowZeroEquiv W).injective
      rw [LinearEquiv.apply_symm_apply]
      unfold intPowNatEquiv intPowZeroEquiv intTensorPow
      exact PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) f
    rw [h0, intPowCast_trans]
  | succ k =>
    unfold cancelNatHom
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul, one_smul, map_smul]
    rw [intPowCast_trans]

/-- Canonical basis-independent cancellation linear map `W^ℓ ⊗[ℝ] W^m →ₗ[ℝ] W^(ℓ + m)`
built purely from `cancelSingle`, tensor associators/commutativity, and multi-tensor contractions,
without choosing any basis vector in `W`. -/
noncomputable def cancelPowHom (W : Type u) [AddCommGroup W] [Module ℝ W] (ℓ m : ℤ) :
    (intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) →ₗ[ℝ] intTensorPow W (ℓ + m) :=
  match ℓ, m with
  | Int.ofNat a, Int.ofNat b =>
    (intPowCast W
        (by simp [Nat.cast_add] :
          Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b)).toLinearMap ∘ₗ
      (intPowNatEquiv W (a + b)).toLinearMap ∘ₗ
      (piPowAddEquiv W a b).toLinearMap ∘ₗ
      (TensorProduct.congr (intPowNatEquiv W a).symm (intPowNatEquiv W b).symm).toLinearMap
  | Int.ofNat a, Int.negSucc b =>
    (intPowCast W
        (by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega :
          (a : ℤ) - ((b + 1 : ℕ) : ℤ) = Int.ofNat a + Int.negSucc b)).toLinearMap ∘ₗ
      cancelNatHom W a (b + 1) ∘ₗ
      (TensorProduct.congr (intPowNatEquiv W a).symm (intPowNegSuccEquiv W b).symm).toLinearMap
  | Int.negSucc a, Int.ofNat b =>
    (intPowCast W
        (by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega :
          (b : ℤ) - ((a + 1 : ℕ) : ℤ) = Int.negSucc a + Int.ofNat b)).toLinearMap ∘ₗ
      cancelNatHom W b (a + 1) ∘ₗ
      (TensorProduct.congr (intPowNatEquiv W b).symm (intPowNegSuccEquiv W a).symm).toLinearMap ∘ₗ
      (TensorProduct.comm ℝ (intTensorPow W (Int.negSucc a))
        (intTensorPow W (Int.ofNat b))).toLinearMap
  | Int.negSucc a, Int.negSucc b =>
    (intPowCast W
        (by rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega :
          Int.negSucc (a + b + 1) = Int.negSucc a + Int.negSucc b)).toLinearMap ∘ₗ
      (intPowNegSuccEquiv W (a + b + 1)).toLinearMap ∘ₗ
      (PiTensorProduct.reindex ℝ (fun _ ↦ Module.Dual ℝ W)
        (finCongr (by omega : (a + 1) + (b + 1) = (a + b + 1) + 1))).toLinearMap ∘ₗ
      (piPowAddEquiv (Module.Dual ℝ W) (a + 1) (b + 1)).toLinearMap ∘ₗ
      (TensorProduct.congr (intPowNegSuccEquiv W a).symm
        (intPowNegSuccEquiv W b).symm).toLinearMap

theorem cancelPowHom_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ m : ℤ) :
    cancelPowHom W ℓ m (zpowQuantity hdim w hw ℓ ⊗ₜ[ℝ] zpowQuantity hdim w hw m) =
      zpowQuantity hdim w hw (ℓ + m) := by
  cases ℓ with
  | ofNat a =>
    cases m with
    | ofNat b =>
      unfold cancelPowHom
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
      rw [← intPowNatEquiv_tprod_const hdim hw a, ← intPowNatEquiv_tprod_const hdim hw b,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, piPowAddEquiv_tprod_const,
        intPowNatEquiv_tprod_const hdim hw (a + b), intPowCast_zpowQuantity]
    | negSucc b =>
      unfold cancelPowHom
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
      rw [← intPowNatEquiv_tprod_const hdim hw a, ← intPowNegSuccEquiv_tprod_const hdim hw b,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        cancelNatHom_zpowQuantity hdim hw a (b + 1), intPowCast_zpowQuantity]
  | negSucc a =>
    cases m with
    | ofNat b =>
      unfold cancelPowHom
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TensorProduct.congr_tmul]
      rw [← intPowNatEquiv_tprod_const hdim hw b, ← intPowNegSuccEquiv_tprod_const hdim hw a,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        cancelNatHom_zpowQuantity hdim hw b (a + 1), intPowCast_zpowQuantity]
    | negSucc b =>
      unfold cancelPowHom
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
      rw [← intPowNegSuccEquiv_tprod_const hdim hw a, ← intPowNegSuccEquiv_tprod_const hdim hw b,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, piPowAddEquiv_tprod_const,
        PiTensorProduct.reindex_tprod, intPowNegSuccEquiv_tprod_const hdim hw (a + b + 1),
        intPowCast_zpowQuantity]

private theorem cancelPowHom_bijective {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (ℓ m : ℤ) :
    Function.Bijective (cancelPowHom W ℓ m) := by
  obtain ⟨w, hw⟩ := chooseNonzero hdim
  let bdom := (basisIntTensorPow hdim hw ℓ).tensorProduct (basisIntTensorPow hdim hw m)
  have : FiniteDimensional ℝ (intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) :=
    Module.Finite.of_basis bdom
  have : FiniteDimensional ℝ (intTensorPow W (ℓ + m)) :=
    FiniteDimensional.of_finrank_eq_succ (finrank_intTensorPow hdim (ℓ + m))
  have hfin : Module.finrank ℝ (intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) =
      Module.finrank ℝ (intTensorPow W (ℓ + m)) := by
    rw [Module.finrank_eq_card_basis bdom, finrank_intTensorPow hdim (ℓ + m)]
    simp
  have hy_ne : zpowQuantity hdim w hw (ℓ + m) ≠ 0 := zpowQuantity_ne_zero hdim hw (ℓ + m)
  have hy_mem : zpowQuantity hdim w hw (ℓ + m) ∈ LinearMap.range (cancelPowHom W ℓ m) :=
    ⟨zpowQuantity hdim w hw ℓ ⊗ₜ[ℝ] zpowQuantity hdim w hw m, cancelPowHom_zpowQuantity hdim hw ℓ m⟩
  have hnt : Nontrivial (LinearMap.range (cancelPowHom W ℓ m)) :=
    ⟨⟨⟨_, hy_mem⟩, 0, fun h0 ↦ hy_ne (congrArg Subtype.val h0)⟩⟩
  have hpos : 0 < Module.finrank ℝ (LinearMap.range (cancelPowHom W ℓ m)) :=
    Module.finrank_pos
  have hle : Module.finrank ℝ (LinearMap.range (cancelPowHom W ℓ m)) ≤ 1 := by
    simpa [finrank_intTensorPow hdim (ℓ + m)] using
      Submodule.finrank_le (LinearMap.range (cancelPowHom W ℓ m))
  have hrange_eq : Module.finrank ℝ (LinearMap.range (cancelPowHom W ℓ m)) =
      Module.finrank ℝ (intTensorPow W (ℓ + m)) := by
    rw [finrank_intTensorPow hdim (ℓ + m)]
    omega
  have hsurj : Function.Surjective (cancelPowHom W ℓ m) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hrange_eq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Canonical cancellation isomorphism `W^ℓ ⊗[ℝ] W^m ≃ₗ[ℝ] W^(ℓ + m)` for integer tensor powers of
a one-dimensional real vector space `W`, whose underlying linear map is `cancelPowHom W ℓ m`
(independent of any basis or nonzero generator). -/
noncomputable def cancelPow {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (ℓ m : ℤ) :
    (intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) ≃ₗ[ℝ] intTensorPow W (ℓ + m) :=
  LinearEquiv.ofBijective (cancelPowHom W ℓ m) (cancelPowHom_bijective hdim ℓ m)

theorem cancelPow_toLinearMap {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (ℓ m : ℤ) :
    (cancelPow hdim ℓ m).toLinearMap = cancelPowHom W ℓ m := by
  unfold cancelPow
  rfl

@[simp]
theorem cancelPow_apply_eq {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (ℓ m : ℤ) (z : intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) :
    cancelPow hdim ℓ m z = cancelPowHom W ℓ m z := by
  unfold cancelPow
  rfl

/-- Basis-independence of `cancelPow`: for every nonzero `w ∈ W`, `cancelPow` maps
`w^ℓ ⊗ₜ w^m` to `w^(ℓ + m)`. -/
theorem cancelPow_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ m : ℤ) :
    cancelPow hdim ℓ m (zpowQuantity hdim w hw ℓ ⊗ₜ[ℝ] zpowQuantity hdim w hw m) =
      zpowQuantity hdim w hw (ℓ + m) :=
  cancelPowHom_zpowQuantity hdim hw ℓ m

/-- Basis-independence characterization: any linear map `(W^ℓ ⊗[ℝ] W^m) →ₗ[ℝ] W^(ℓ + m)` sending
`w^ℓ ⊗ₜ w^m` to `w^(ℓ + m)` for a single nonzero `w` agrees with `cancelPow hdim ℓ m`. -/
theorem cancelPow_eq_of_tmul {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ m : ℤ)
    (f : (intTensorPow W ℓ ⊗[ℝ] intTensorPow W m) →ₗ[ℝ] intTensorPow W (ℓ + m))
    (hf : f (zpowQuantity hdim w hw ℓ ⊗ₜ[ℝ] zpowQuantity hdim w hw m) =
      zpowQuantity hdim w hw (ℓ + m)) :
    f = (cancelPow hdim ℓ m).toLinearMap := by
  let b := (basisIntTensorPow hdim hw ℓ).tensorProduct (basisIntTensorPow hdim hw m)
  apply b.ext
  intro ij
  rw [Subsingleton.elim ij ((), ())]
  simp only [b, Basis.tensorProduct_apply, basisIntTensorPow_apply, LinearEquiv.coe_coe,
    cancelPow_zpowQuantity, hf]

/-- Compatibility of `cancelPow` at exponents `(1, -1)` with `cancelSingle`. -/
theorem intPowZeroEquiv_cancelPow_one_neg_one {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (ρ : Module.Dual ℝ W) :
    intPowZeroEquiv W
        (cancelPow hdim 1 (-1)
          ((intPowOneEquiv W).symm w ⊗ₜ[ℝ] (intPowNegOneEquiv W).symm ρ)) =
      cancelSingle W (w ⊗ₜ[ℝ] ρ) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim he w
  have hρ : ρ = (ρ e) • dualInv hdim e he := by
    ext x
    have hx := (coordOfNonzero_smul_gen hdim he x).symm
    calc
      ρ x = ρ (coordOfNonzero hdim he x • e) := congrArg ρ hx
      _ = ρ e * coordOfNonzero hdim he x := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ((ρ e) • dualInv hdim e he) x := by simp [dualInv_apply]
  rw [hρ]
  have he1 : (intPowOneEquiv W).symm e = zpowQuantity hdim e he 1 := by
    apply (intPowOneEquiv W).injective
    simp
  have hed : (intPowNegOneEquiv W).symm (dualInv hdim e he) = zpowQuantity hdim e he (-1) := by
    apply (intPowNegOneEquiv W).injective
    simp
  rw [map_smul, map_smul, smul_tmul_smul, map_smul, map_smul, he1, hed,
    cancelPow_zpowQuantity hdim he 1 (-1)]
  change (a * ρ e) * intPowZeroEquiv W (zpowQuantity hdim e he 0) = _
  rw [intPowZeroEquiv_zpowQuantity, mul_one, cancelSingle_tmul]
  simp

/-- Left-unit law for `cancelPow` at exponent `0`. -/
theorem cancelPow_zero_left {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {m : ℤ} (x : intTensorPow W 0) (y : intTensorPow W m) :
    cancelPow hdim 0 m (x ⊗ₜ[ℝ] y) =
      intPowCast W (zero_add m).symm ((intPowZeroEquiv W x) • y) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let b0 := basisIntTensorPow hdim he 0
  let bm := basisIntTensorPow hdim he m
  have hx : x = b0.repr x () • zpowQuantity hdim e he 0 := by
    simpa [b0] using (b0.sum_repr x).symm
  have hy : y = bm.repr y () • zpowQuantity hdim e he m := by
    simpa [bm] using (bm.sum_repr y).symm
  rw [hx, hy, smul_tmul_smul, map_smul, cancelPow_zpowQuantity]
  simp only [map_smul, intPowZeroEquiv_zpowQuantity, smul_eq_mul, mul_one,
    intPowCast_zpowQuantity, smul_smul]

/-- Right-unit law for `cancelPow` at exponent `0`. -/
theorem cancelPow_zero_right {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {ℓ : ℤ} (x : intTensorPow W ℓ) (y : intTensorPow W 0) :
    cancelPow hdim ℓ 0 (x ⊗ₜ[ℝ] y) =
      intPowCast W (add_zero ℓ).symm ((intPowZeroEquiv W y) • x) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let bℓ := basisIntTensorPow hdim he ℓ
  let b0 := basisIntTensorPow hdim he 0
  set cx := bℓ.repr x ()
  set cy := b0.repr y ()
  have hx : x = cx • zpowQuantity hdim e he ℓ := by
    simpa [bℓ, cx] using (bℓ.sum_repr x).symm
  have hy : y = cy • zpowQuantity hdim e he 0 := by
    simpa [b0, cy] using (b0.sum_repr y).symm
  rw [hx, hy, smul_tmul_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity]
  simp only [LinearEquiv.map_smul, intPowZeroEquiv_zpowQuantity, smul_eq_mul, one_mul,
    intPowCast_zpowQuantity, smul_smul, mul_comm]

/-- Commutativity of `cancelPow` up to exponent equality `ℓ + m = m + ℓ`. -/
theorem cancelPow_comm {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {ℓ m : ℤ} (x : intTensorPow W ℓ) (y : intTensorPow W m) :
    cancelPow hdim ℓ m (x ⊗ₜ[ℝ] y) =
      intPowCast W (add_comm m ℓ) (cancelPow hdim m ℓ (y ⊗ₜ[ℝ] x)) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let bℓ := basisIntTensorPow hdim he ℓ
  let bm := basisIntTensorPow hdim he m
  set cx := bℓ.repr x ()
  set cy := bm.repr y ()
  have hx : x = cx • zpowQuantity hdim e he ℓ := by
    simpa [bℓ, cx] using (bℓ.sum_repr x).symm
  have hy : y = cy • zpowQuantity hdim e he m := by
    simpa [bm, cy] using (bm.sum_repr y).symm
  rw [hx, hy, smul_tmul_smul, smul_tmul_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity,
    LinearEquiv.map_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity, intPowCast_zpowQuantity,
    mul_comm]

/-- Associativity of `cancelPow` across three integer tensor powers. -/
theorem cancelPow_add_assoc {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {ℓ m k : ℤ}
    (x : intTensorPow W ℓ) (y : intTensorPow W m) (z : intTensorPow W k) :
    cancelPow hdim (ℓ + m) k (cancelPow hdim ℓ m (x ⊗ₜ[ℝ] y) ⊗ₜ[ℝ] z) =
      intPowCast W (add_assoc ℓ m k).symm
        (cancelPow hdim ℓ (m + k) (x ⊗ₜ[ℝ] cancelPow hdim m k (y ⊗ₜ[ℝ] z))) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let bℓ := basisIntTensorPow hdim he ℓ
  let bm := basisIntTensorPow hdim he m
  let bk := basisIntTensorPow hdim he k
  set cx := bℓ.repr x ()
  set cy := bm.repr y ()
  set cz := bk.repr z ()
  have hx : x = cx • zpowQuantity hdim e he ℓ := by
    simpa [bℓ, cx] using (bℓ.sum_repr x).symm
  have hy : y = cy • zpowQuantity hdim e he m := by
    simpa [bm, cy] using (bm.sum_repr y).symm
  have hz : z = cz • zpowQuantity hdim e he k := by
    simpa [bk, cz] using (bk.sum_repr z).symm
  rw [hx, hy, hz, smul_tmul_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity, smul_tmul_smul,
    LinearEquiv.map_smul, cancelPow_zpowQuantity, smul_tmul_smul, LinearEquiv.map_smul,
    cancelPow_zpowQuantity, smul_tmul_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity,
    LinearEquiv.map_smul, intPowCast_zpowQuantity, mul_assoc]

/-- Inverse-power cancellation: `w^ℓ ⊗ w^(-ℓ)` cancels to `1` in `intTensorPow W 0 ≃ ℝ`. -/
theorem cancelPow_neg_cancel {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) (ℓ : ℤ) :
    intPowZeroEquiv W
        (intPowCast W (add_neg_cancel ℓ)
          (cancelPow hdim ℓ (-ℓ)
            (zpowQuantity hdim w hw ℓ ⊗ₜ[ℝ] zpowQuantity hdim w hw (-ℓ)))) = 1 := by
  rw [cancelPow_zpowQuantity, intPowCast_zpowQuantity, intPowZeroEquiv_zpowQuantity]

/-- Stepwise cancellation of `(k + 1)` positive factors against `(-1)` contracts the last factor
against the dual functional via `cancelSingle`. -/
theorem cancelPow_succ_neg_one_snoc {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (k : ℕ) (f : Fin k → W) (w : W) (ρ : Module.Dual ℝ W) :
    intPowCast W (show ((k + 1 : ℕ) : ℤ) + (-1 : ℤ) = k by omega)
        (cancelPow hdim (k + 1 : ℕ) (-1)
          (intPowNatEquiv W (k + 1) (⨂ₜ[ℝ] i : Fin (k + 1), Fin.snoc (α := fun _ ↦ W) f w i) ⊗ₜ[ℝ]
            (intPowNegOneEquiv W).symm ρ)) =
      intPowNatEquiv W k (cancelSingle W (w ⊗ₜ[ℝ] ρ) • (⨂ₜ[ℝ] i : Fin k, f i)) := by
  have hρ : (intPowNegOneEquiv W).symm ρ = intPowNegSuccEquiv W 0 (⨂ₜ[ℝ] (_ : Fin 1), ρ) := by
    apply (intPowNegOneEquiv W).injective
    rw [LinearEquiv.apply_symm_apply]
    unfold intPowNegSuccEquiv intPowNegOneEquiv intTensorPow
    exact (PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ ↦ ρ)).symm
  rw [hρ, cancelPow_apply_eq]
  change intPowCast W _ (cancelPowHom W (Int.ofNat (k + 1)) (Int.negSucc 0) _) = _
  unfold cancelPowHom
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply]
  rw [cancelNatHom_succ_one_tprod_snoc, intPowCast_trans, intPowCast_trans, intPowCast_rfl]

/-- Inductive cancellation compatibility: for `k : ℕ`, multiplying `x : W^k` by `w : W` and
canceling with `ρ : Module.Dual ℝ W` contracts `w` and `ρ` via `cancelSingle`. -/
theorem cancelPow_succ_neg_one {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (k : ℕ) (x : intTensorPow W k) (w : W)
    (ρ : Module.Dual ℝ W) :
    intPowCast W (show ((k + 1 : ℕ) : ℤ) + (-1 : ℤ) = k by omega)
        (cancelPow hdim (k + 1 : ℕ) (-1)
          (intPowCast W (by omega : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ))
              (cancelPow hdim k 1 (x ⊗ₜ[ℝ] (intPowOneEquiv W).symm w)) ⊗ₜ[ℝ]
            (intPowNegOneEquiv W).symm ρ)) =
      cancelSingle W (w ⊗ₜ[ℝ] ρ) • x := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let bk := basisIntTensorPow hdim he k
  set cx := bk.repr x ()
  have hx : x = cx • zpowQuantity hdim e he k := by
    simpa [bk, cx] using (bk.sum_repr x).symm
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim he w
  have hρ : ρ = (ρ e) • dualInv hdim e he := by
    ext y
    have hy := (coordOfNonzero_smul_gen hdim he y).symm
    calc
      ρ y = ρ (coordOfNonzero hdim he y • e) := congrArg ρ hy
      _ = ρ e * coordOfNonzero hdim he y := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ((ρ e) • dualInv hdim e he) y := by simp [dualInv_apply]
  have he1 : (intPowOneEquiv W).symm e = zpowQuantity hdim e he 1 := by
    apply (intPowOneEquiv W).injective; simp
  have hed : (intPowNegOneEquiv W).symm (dualInv hdim e he) = zpowQuantity hdim e he (-1) := by
    apply (intPowNegOneEquiv W).injective; simp
  rw [hx, hρ, LinearEquiv.map_smul, map_smul, smul_tmul_smul, LinearEquiv.map_smul, he1,
    cancelPow_zpowQuantity, LinearEquiv.map_smul, intPowCast_zpowQuantity, smul_tmul_smul,
    LinearEquiv.map_smul, hed, cancelPow_zpowQuantity, LinearEquiv.map_smul,
    intPowCast_zpowQuantity, cancelSingle_tmul, LinearMap.smul_apply, map_smul,
    dualInv_apply_self, smul_eq_mul, smul_eq_mul, mul_one, smul_smul]
  congr 1
  ring

/-- General natural-number inductive cancellation step for `(a + 1, -(b + 1))`. -/
theorem cancelPow_succ_neg_succ {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (a b : ℕ) (x : intTensorPow W a) (w : W)
    (ρ : Module.Dual ℝ W) (y : intTensorPow W (-(b : ℤ))) :
    intPowCast W
        (show ((a + 1 : ℕ) : ℤ) + (-((b + 1 : ℕ) : ℤ)) = (a : ℤ) + (-(b : ℤ)) by omega)
        (cancelPow hdim (a + 1 : ℕ) (-((b + 1 : ℕ) : ℤ))
          (intPowCast W (by omega : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ))
              (cancelPow hdim a 1 (x ⊗ₜ[ℝ] (intPowOneEquiv W).symm w)) ⊗ₜ[ℝ]
            intPowCast W (by omega : (-1 : ℤ) + (-(b : ℤ)) = -((b + 1 : ℕ) : ℤ))
              (cancelPow hdim (-1) (-(b : ℤ)) ((intPowNegOneEquiv W).symm ρ ⊗ₜ[ℝ] y)))) =
      cancelSingle W (w ⊗ₜ[ℝ] ρ) • cancelPow hdim a (-(b : ℤ)) (x ⊗ₜ[ℝ] y) := by
  obtain ⟨e, he⟩ := chooseNonzero hdim
  let ba := basisIntTensorPow hdim he a
  let bb := basisIntTensorPow hdim he (-(b : ℤ))
  set ca := ba.repr x ()
  set cb := bb.repr y ()
  have hx : x = ca • zpowQuantity hdim e he a := by
    simpa [ba, ca] using (ba.sum_repr x).symm
  have hy : y = cb • zpowQuantity hdim e he (-(b : ℤ)) := by
    simpa [bb, cb] using (bb.sum_repr y).symm
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim he w
  have hρ : ρ = (ρ e) • dualInv hdim e he := by
    ext z
    have hz := (coordOfNonzero_smul_gen hdim he z).symm
    calc
      ρ z = ρ (coordOfNonzero hdim he z • e) := congrArg ρ hz
      _ = ρ e * coordOfNonzero hdim he z := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ((ρ e) • dualInv hdim e he) z := by simp [dualInv_apply]
  have he1 : (intPowOneEquiv W).symm e = zpowQuantity hdim e he 1 := by
    apply (intPowOneEquiv W).injective; simp
  have hed : (intPowNegOneEquiv W).symm (dualInv hdim e he) = zpowQuantity hdim e he (-1) := by
    apply (intPowNegOneEquiv W).injective; simp
  have hcs : cancelSingle W ((c • e) ⊗ₜ[ℝ] (ρ e • dualInv hdim e he)) = c * ρ e := by
    simp [cancelSingle_tmul, mul_comm]
  rw [hx, hy, hρ, hcs, LinearEquiv.map_smul, map_smul, smul_tmul_smul, LinearEquiv.map_smul, he1,
    cancelPow_zpowQuantity, LinearEquiv.map_smul, intPowCast_zpowQuantity, smul_tmul_smul,
    LinearEquiv.map_smul, hed, cancelPow_zpowQuantity, LinearEquiv.map_smul,
    intPowCast_zpowQuantity, smul_tmul_smul, LinearEquiv.map_smul, cancelPow_zpowQuantity,
    LinearEquiv.map_smul, intPowCast_zpowQuantity, smul_tmul_smul, LinearEquiv.map_smul,
    cancelPow_zpowQuantity, smul_smul]
  congr 1
  ring

theorem cancelPow_mem_intPowPos {W : Type u} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {ℓ m : ℤ} {x : intTensorPow W ℓ} {y : intTensorPow W m}
    (hx : x ∈ intPowPos P ℓ) (hy : y ∈ intPowPos P m) :
    cancelPow hP.finrank_eq_one ℓ m (x ⊗ₜ[ℝ] y) ∈ intPowPos P (ℓ + m) := by
  obtain ⟨e, heP, he0, _⟩ := hP.exists_generator
  have hPℓ := isOneDimPosRay_intPowPos hP ℓ
  have hPm := isOneDimPosRay_intPowPos hP m
  have heℓ := zpowQuantity_mem_intPowPos hP heP ℓ
  have hem := zpowQuantity_mem_intPowPos hP heP m
  obtain ⟨c₁, hc₁, rfl⟩ := (hPℓ.mem_iff_exists_pos_smul heℓ x).mp hx
  obtain ⟨c₂, hc₂, rfl⟩ := (hPm.mem_iff_exists_pos_smul hem y).mp hy
  rw [smul_tmul_smul, map_smul, cancelPow_zpowQuantity]
  exact (isOneDimPosRay_intPowPos hP (ℓ + m)).smul_mem (mul_pos hc₁ hc₂)
    (zpowQuantity_mem_intPowPos hP heP (ℓ + m))

end Papers.arxiv_2404_19305
