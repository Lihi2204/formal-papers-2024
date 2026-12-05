module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_09315.BraceEquivalences
public import Papers.arxiv_2404_09315.DefiningMatrix

open scoped NonUnitalAlgEquiv

/-!
# Binary Bi-Brace Equivalences, Transport, Automorphisms, and Field Generalizations

This module formalizes the mutual equivalences among binary bi-braces (`BinaryBiBraceStr`), binary
alternating algebras (`BinaryAltAlgStr`), and dual-normalized elementary abelian regular subgroups
of $\mathrm{AGL}(R)$ (`DualNormEARS`), together with $\mathrm{GL}(R)$-transport and isomorphism
characterizations, automorphism-group coincidences, general equivalences over arbitrary fields
between bi-skew $F$-braces, algebras of nilpotency class at most two, and normalized regular
subgroups of $\mathrm{AGL}(R)$, and the $\lambda$-homomorphism with the coincidence of
$\ker(\lambda)$, the socle, and the annihilator.

## Main declarations

- **Binary equivalences (`BBB ≃ BAA ≃ EARS`)**: `binaryBiBraceEquivBinaryAltAlg`,
  `DualNormEARS.toBinaryBiBraceStr`, `binaryBiBraceEquivDualNormEARS`,
  `binaryAltAlgEquivDualNormEARS`.
- **$\mathrm{GL}(R)$-transport & isomorphism classes**: `BinaryBiBraceStr.conjBy`,
  `BinaryAltAlgStr.conjBy`, `DualNormEARS.conjBy`, `binaryBiBraceEquivBinaryAltAlg_conjBy`,
  `binaryBiBraceEquivDualNormEARS_conjBy`, `conjBy_circ_eq_add_mul_eq_tau`,
  `binaryBiBrace_iso_iff_altAlg_iso`, `binaryBiBrace_iso_iff_ears_gl_conj`.
- **Automorphism group coincidences**: `autBinaryBiBrace`, `autCirc`, `autBinaryAltAlg`,
  `autBinaryBiBrace_eq_autBinaryAltAlg`, `autBinaryBiBrace_eq_glSubgroup_inf_autCirc`,
  `algAutMulEquivAutBinaryAltAlg`, `algAutMulEquivAutBinaryBiBrace`.
- **General equivalences over arbitrary fields**: `BiSkewFieldBraceOn`, `NormRegularAGLSubgroup`,
  `biSkewFieldBraceEquivNormRegularAGL`, `f3BiSkewCirc`, `f3BiSkewNotTwoSided`,
  `f3BiSkewNotTwoSided_not_right`, `NilpotentClassAtMostTwoAlgOn`, `TwoSidedBiSkewFieldBraceOn`,
  `nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace`, `CommNilpotentClassAtMostTwoAlgOn`,
  `NormAbelianRegularAGLSubgroup`, `commNilpOfNormAbelianRegularAGL`,
  `commNilpotentClassAtMostTwoAlgEquivNormAbelianRegularAGL`.
- **Lambda homomorphism & socle/annihilator equalities**: `BinaryBiBraceStr.WithCirc`,
  `BinaryBiBraceStr.WithDualBrace`, `BinaryBiBraceStr.lambdaHom`,
  `BinaryBiBraceStr.socle_eq_annihilatorSubmodule`,
  `BinaryBiBraceStr.setOf_tauPerm_mem_inf_eq_socle`,
  `BinaryBiBraceStr.setOf_lambdaMap_eq_refl_eq_annihilator`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`: `eq:auts`,
  `rmk:equiv`, and Section 3.3--3.4.
-/

@[expose] public section

namespace Papers.arxiv_2404_09315

/-! ### 1. Helpers, binary equivalences (`BBB ≃ BAA ≃ EARS`), `GL`-transport, and `eq:auts` -/

private lemma add_self_zero {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    change (0 : ZMod 2) • x = 0; exact zero_smul (ZMod 2) x
  simpa [add_smul, one_smul] using h

private lemma neg_eq_self' {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zero x)

private lemma perm_apply_inv {X : Type*} (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma map_zmod_smul_of_add {p : ℕ} [NeZero p] {R : Type*} [AddCommGroup R]
    [Module (ZMod p) R] {f : R → R} (hadd : ∀ x y : R, f (x + y) = f x + f y)
    (δ : ZMod p) (x : R) : f (δ • x) = δ • f x := by
  let g : R →+ R := AddMonoidHom.mk' f hadd
  have hcast : (δ.val : ZMod p) = δ := ZMod.natCast_zmod_val δ
  calc f (δ • x) = g ((δ.val : ZMod p) • x) := by rw [hcast]; rfl
    _ = g (δ.val • x) := by rw [Nat.cast_smul_eq_nsmul (ZMod p)]
    _ = δ.val • g x := map_nsmul g δ.val x
    _ = (δ.val : ZMod p) • f x := (Nat.cast_smul_eq_nsmul (ZMod p) δ.val (f x)).symm
    _ = δ • f x := by rw [hcast]

private lemma add_sub_cancel_circ {G : Type*} [AddCommGroup G] (x y u : G) :
    x + y + (u - x - y) = u := by abel

private lemma add_sub_cancel_mul {G : Type*} [AddCommGroup G] (x y u : G) :
    x + y + u - x - y = u := by abel

section BinaryEquivalences

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Elementwise bijection between binary bi-braces and binary alternating algebras on `R`. -/
def binaryBiBraceEquivBinaryAltAlg : BinaryBiBraceStr R ≃ BinaryAltAlgStr R where
  toFun s :=
    { mul := s.mul, add_mul := s.add_mul, mul_add := s.mul_add, smul_mul := s.smul_mul,
      mul_smul := s.mul_smul, mul_mul_left := s.mul_mul_left, mul_mul_right := s.mul_mul_right,
      mul_self := s.mul_self }
  invFun A := A.toBinaryBiBraceStr
  left_inv s := by ext x y; exact (s.circ_eq_add_add_mul x y).symm
  right_inv A := by
    ext x y; change x + y + (x + y + A.mul x y) = A.mul x y
    calc x + y + (x + y + A.mul x y) = (x + x) + (y + y) + A.mul x y := by abel
      _ = A.mul x y := by rw [add_self_zero, add_self_zero, add_zero, zero_add]

/-- Multiplication formula for `binaryBiBraceEquivBinaryAltAlg`. -/
@[simp, grind =] theorem binaryBiBraceEquivBinaryAltAlg_apply_mul (s : BinaryBiBraceStr R)
    (x y : R) : (binaryBiBraceEquivBinaryAltAlg s).mul x y = x + y + s.circ x y := rfl

/-- Circle formula for `binaryBiBraceEquivBinaryAltAlg.symm`. -/
@[simp, grind =] theorem binaryBiBraceEquivBinaryAltAlg_symm_apply_circ (A : BinaryAltAlgStr R)
    (x y : R) : (binaryBiBraceEquivBinaryAltAlg.symm A).circ x y = x + y + A.mul x y := rfl

/-- Any `T : DualNormEARS R` induces a binary bi-brace via $x \circ y = \tau_y(x)$. -/
noncomputable def DualNormEARS.toBinaryBiBraceStr (T : DualNormEARS R) : BinaryBiBraceStr R where
  circ x y := T.tau y x
  circ_assoc x y z := by
    have hmul : T.tau z * T.tau y = T.tau (T.tau z y) :=
      T.tau_eq_of_mem_of_apply_zero (T.subgroup.mul_mem (T.tau_mem z) (T.tau_mem y))
        (by simp [Equiv.Perm.mul_apply])
    exact congrArg (fun f : Equiv.Perm R ↦ f x) hmul
  circ_self x := by
    have hsq : T.tau x * T.tau x = 1 :=
      congrArg Subtype.val (T.isElemAbelian.2 ⟨T.tau x, T.tau_mem x⟩)
    simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm R ↦ f 0) hsq
  add_circ x y z := by
    obtain ⟨L, b, hL⟩ := T.le_agl (T.tau_mem z)
    have hb : b = z := by simpa [hL] using T.tau_zero_apply z
    simp only [hL, hb, map_add]
    calc L x + L y + z = L x + L y + (z + z + z) := by rw [add_assoc z z z, add_self_zero, add_zero]
      _ = L x + z + z + (L y + z) := by abel
  circ_add_right x y z := by
    have hnorm := (Subgroup.mem_normalizer_iff.mp (T.norm_by_add ⟨z, rfl⟩) (T.tau y)).mp
      (T.tau_mem y)
    let σ := addTranslation z * T.tau y * (addTranslation z)⁻¹
    have hinv_z : ∀ u, (addTranslation z)⁻¹ u = u + z := fun u ↦ by
      rw [addTranslation_inv, addTranslation_apply, neg_eq_self']
    have hσ_app : ∀ u, σ (u + z) = T.tau y u + z := fun u ↦ by
      change T.tau y ((addTranslation z)⁻¹ (u + z)) + z = T.tau y u + z
      rw [hinv_z, add_assoc, add_self_zero, add_zero]
    have hσ_tau : σ * T.tau z = T.tau (y + z) :=
      T.tau_eq_of_mem_of_apply_zero (T.subgroup.mul_mem hnorm (T.tau_mem z))
        (by simpa [Equiv.Perm.mul_apply, zero_add] using hσ_app 0)
    have hsq : T.tau z * T.tau z = 1 :=
      congrArg Subtype.val (T.isElemAbelian.2 ⟨T.tau z, T.tau_mem z⟩)
    have hσ_eq : σ = T.tau (y + z) * T.tau z := by
      calc σ = σ * (T.tau z * T.tau z) := by rw [hsq, mul_one]
        _ = (σ * T.tau z) * T.tau z := (mul_assoc _ _ _).symm
        _ = T.tau (y + z) * T.tau z := by rw [hσ_tau]
    calc T.tau y x + z = σ (x + z) := (hσ_app x).symm
      _ = (T.tau (y + z) * T.tau z) (x + z) := by rw [hσ_eq]
      _ = T.tau (y + z) (T.tau z (x + z)) := rfl
  smul_circ δ x y := by
    fin_cases δ
    · change (0 : ZMod 2) • T.tau y x = T.tau ((0 : ZMod 2) • y) x + (0 + 1 : ZMod 2) • x
      rw [zero_smul, zero_smul, T.tau_zero, Equiv.Perm.one_apply, zero_add, one_smul, add_self_zero]
    · change (1 : ZMod 2) • T.tau y x = T.tau ((1 : ZMod 2) • y) x + (1 + 1 : ZMod 2) • x
      rw [one_smul, one_smul, show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul, add_zero]

/-- Circle operation of `DualNormEARS.toBinaryBiBraceStr`. -/
@[simp, grind =] theorem DualNormEARS.toBinaryBiBraceStr_circ (T : DualNormEARS R) (x y : R) :
    T.toBinaryBiBraceStr.circ x y = T.tau y x := rfl

/-- Elementwise bijection between `BinaryBiBraceStr R` and `DualNormEARS R`. -/
noncomputable def binaryBiBraceEquivDualNormEARS : BinaryBiBraceStr R ≃ DualNormEARS R where
  toFun s := s.toDualNormEARS; invFun T := T.toBinaryBiBraceStr
  left_inv s := by
    ext x y; have htau : s.tauPerm y = s.toDualNormEARS.tau y :=
      s.toDualNormEARS.tau_eq_of_mem_of_apply_zero ⟨y, rfl⟩ (by simp)
    exact congrArg (fun f : Equiv.Perm R ↦ f x) htau.symm
  right_inv T := by
    apply DualNormEARS.ext; ext σ; constructor
    · rintro ⟨y, rfl⟩
      have heq : T.toBinaryBiBraceStr.tauPerm y = T.tau y := by ext x; rfl
      rw [heq]; exact T.tau_mem y
    · intro hσ; refine ⟨σ 0, ?_⟩; ext x
      change σ x = T.tau (σ 0) x
      exact congrArg (fun f : Equiv.Perm R ↦ f x) (T.eq_tau_apply_zero hσ)

/-- Forward evaluation of `binaryBiBraceEquivDualNormEARS`. -/
@[simp, grind =] theorem binaryBiBraceEquivDualNormEARS_apply (s : BinaryBiBraceStr R) :
    binaryBiBraceEquivDualNormEARS s = s.toDualNormEARS := rfl

/-- Circle formula for `binaryBiBraceEquivDualNormEARS.symm`. -/
@[simp, grind =] theorem binaryBiBraceEquivDualNormEARS_symm_apply_circ (T : DualNormEARS R)
    (x y : R) : (binaryBiBraceEquivDualNormEARS.symm T).circ x y = T.tau y x := rfl

/-- Elementwise bijection between `BinaryAltAlgStr R` and `DualNormEARS R`. -/
noncomputable def binaryAltAlgEquivDualNormEARS : BinaryAltAlgStr R ≃ DualNormEARS R :=
  binaryBiBraceEquivBinaryAltAlg.symm.trans binaryBiBraceEquivDualNormEARS

/-- Evaluation of `(binaryAltAlgEquivDualNormEARS A).tau y x`. -/
@[simp, grind =] theorem binaryAltAlgEquivDualNormEARS_apply_tau (A : BinaryAltAlgStr R) (y x : R) :
    (binaryAltAlgEquivDualNormEARS A).tau y x = x + y + A.mul x y := by
  have h : A.toBinaryBiBraceStr.tauPerm y = A.toBinaryBiBraceStr.toDualNormEARS.tau y :=
    A.toBinaryBiBraceStr.toDualNormEARS.tau_eq_of_mem_of_apply_zero ⟨y, rfl⟩ (by simp)
  exact congrArg (fun f : Equiv.Perm R ↦ f x) h.symm

/-- Multiplication formula for `binaryAltAlgEquivDualNormEARS.symm`. -/
@[simp, grind =] theorem binaryAltAlgEquivDualNormEARS_symm_apply_mul (T : DualNormEARS R)
    (x y : R) : (binaryAltAlgEquivDualNormEARS.symm T).mul x y = x + y + T.tau y x := rfl

/-! #### $\mathrm{GL}(R)$-transport and isomorphism/conjugacy classes -/

/-- Transport of a binary bi-brace `s` by $\beta \in \mathrm{GL}(R)$. -/
def BinaryBiBraceStr.conjBy (β : R ≃ₗ[ZMod 2] R) (s : BinaryBiBraceStr R) : BinaryBiBraceStr R where
  circ x y := β.symm (s.circ (β x) (β y))
  circ_assoc x y z := by simp only [β.apply_symm_apply, s.circ_assoc]
  circ_self x := by simp only [s.circ_self, map_zero]
  add_circ x y z := by simp only [map_add, s.add_circ, β.symm_apply_apply]
  circ_add_right x y z := by
    apply β.injective; simp only [map_add, β.apply_symm_apply, s.circ_add_right]
  smul_circ δ x y := by
    apply β.injective; simp only [map_add, map_smul, β.apply_symm_apply, s.smul_circ]

/-- Circle operation of `BinaryBiBraceStr.conjBy`. -/
@[simp, grind =] theorem BinaryBiBraceStr.conjBy_circ (β : R ≃ₗ[ZMod 2] R)
    (s : BinaryBiBraceStr R) (x y : R) : (s.conjBy β).circ x y = β.symm (s.circ (β x) (β y)) := rfl

/-- Transport of a binary alternating algebra `A` by $\beta \in \mathrm{GL}(R)$. -/
def BinaryAltAlgStr.conjBy (β : R ≃ₗ[ZMod 2] R) (A : BinaryAltAlgStr R) : BinaryAltAlgStr R where
  mul x y := β.symm (A.mul (β x) (β y))
  add_mul x y z := by simp only [map_add, A.add_mul]
  mul_add x y z := by simp only [map_add, A.mul_add]
  smul_mul δ x y := by simp only [map_smul, A.smul_mul]
  mul_smul δ x y := by simp only [map_smul, A.mul_smul]
  mul_mul_left x y z := by simp only [β.apply_symm_apply, A.mul_mul_left, map_zero]
  mul_mul_right x y z := by simp only [β.apply_symm_apply, A.mul_mul_right, map_zero]
  mul_self x := by simp only [A.mul_self, map_zero]

/-- Multiplication operation of `BinaryAltAlgStr.conjBy`. -/
@[simp, grind =] theorem BinaryAltAlgStr.conjBy_mul (β : R ≃ₗ[ZMod 2] R)
    (A : BinaryAltAlgStr R) (x y : R) : (A.conjBy β).mul x y = β.symm (A.mul (β x) (β y)) := rfl

/-- Transport of `T : DualNormEARS R` by $\beta \in \mathrm{GL}(R)$ via conjugation by
$\beta^{-1}$. -/
def DualNormEARS.conjBy (β : R ≃ₗ[ZMod 2] R) (T : DualNormEARS R) : DualNormEARS R where
  subgroup := T.subgroup.map (MulAut.conj β.toEquiv.symm).toMonoidHom
  le_agl := by
    rintro _ ⟨σ, hσ, rfl⟩; obtain ⟨L, b, hL⟩ := T.le_agl hσ
    refine ⟨β.trans (L.trans β.symm), β.symm b, fun x ↦ ?_⟩
    change β.symm (σ (β x)) = β.symm (L (β x)) + β.symm b; rw [hL, map_add]
  isElemAbelian := by
    constructor
    · rintro ⟨_, ⟨σ₁, h₁, rfl⟩⟩ ⟨_, ⟨σ₂, h₂, rfl⟩⟩; apply Subtype.ext
      have hc : σ₁ * σ₂ = σ₂ * σ₁ := congrArg Subtype.val (T.isElemAbelian.1 ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩)
      change (MulAut.conj β.toEquiv.symm) σ₁ * (MulAut.conj β.toEquiv.symm) σ₂ =
        (MulAut.conj β.toEquiv.symm) σ₂ * (MulAut.conj β.toEquiv.symm) σ₁
      rw [← map_mul, ← map_mul, hc]
    · rintro ⟨_, ⟨σ, hσ, rfl⟩⟩; apply Subtype.ext
      have hs : σ * σ = 1 := congrArg Subtype.val (T.isElemAbelian.2 ⟨σ, hσ⟩)
      change (MulAut.conj β.toEquiv.symm) σ * (MulAut.conj β.toEquiv.symm) σ = 1
      rw [← map_mul, hs, map_one]
  isRegular := by
    intro x y; obtain ⟨⟨σ, hσ⟩, hxy, huniq⟩ := T.isRegular (β x) (β y)
    refine ⟨⟨MulAut.conj β.toEquiv.symm σ, ⟨σ, hσ, rfl⟩⟩, ?_, ?_⟩
    · change β.symm (σ (β x)) = y; rw [hxy, β.symm_apply_apply]
    · rintro ⟨_, ⟨τ, hτ, rfl⟩⟩ hτxy; apply Subtype.ext
      have hτ' : τ (β x) = β y := β.symm.injective (by
        change β.symm (τ (β x)) = β.symm (β y); rwa [β.symm_apply_apply])
      exact congrArg (fun p ↦ (MulAut.conj β.toEquiv.symm) p)
        (congrArg Subtype.val (huniq ⟨τ, hτ⟩ hτ'))
  norm_by_add := by
    rintro _ ⟨k, rfl⟩
    have hconj_add : MulAut.conj β.toEquiv (addTranslation k) = addTranslation (β k) := by
      ext x; change β (β.symm x + k) = x + β k; rw [map_add, β.apply_symm_apply]
    have hnorm := T.norm_by_add ⟨β k, rfl⟩
    rw [Subgroup.mem_normalizer_iff] at hnorm ⊢
    intro ρ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hkey : ∀ τ : Equiv.Perm R,
        addTranslation k * (β.toEquiv.symm * τ * β.toEquiv) * (addTranslation k)⁻¹ =
          β.toEquiv.symm * (addTranslation (β k) * τ * (addTranslation (β k))⁻¹) * β.toEquiv := by
      intro τ; rw [← hconj_add]; simp only [MulAut.conj_apply]
      have hsymm : β.toEquiv.symm = (β.toEquiv)⁻¹ := rfl; rw [hsymm]; group
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨addTranslation (β k) * τ * (addTranslation (β k))⁻¹, (hnorm τ).mp hτ, (hkey τ).symm⟩
    · rintro ⟨τ', hτ', hEq⟩
      let σ := β.toEquiv * ρ * β.toEquiv.symm
      have hρ : β.toEquiv.symm * σ * β.toEquiv = ρ := by
        have hsymm : β.toEquiv.symm = (β.toEquiv)⁻¹ := rfl; dsimp [σ]; rw [hsymm]; group
      have hconj_σ : addTranslation (β k) * σ * (addTranslation (β k))⁻¹ = τ' := by
        have h1 := hkey σ; rw [hρ, ← hEq] at h1
        have hsymm : β.toEquiv.symm = (β.toEquiv)⁻¹ := rfl
        rw [hsymm] at h1; exact mul_left_cancel (mul_right_cancel h1.symm)
      exact ⟨σ, (hnorm σ).mpr (by rw [hconj_σ]; exact hτ'), hρ⟩

/-- Equivariance of `binaryBiBraceEquivBinaryAltAlg` under $\mathrm{GL}(R)$-transport. -/
theorem binaryBiBraceEquivBinaryAltAlg_conjBy (β : R ≃ₗ[ZMod 2] R) (s : BinaryBiBraceStr R) :
    binaryBiBraceEquivBinaryAltAlg (s.conjBy β) = (binaryBiBraceEquivBinaryAltAlg s).conjBy β := by
  ext x y; change x + y + β.symm (s.circ (β x) (β y)) = β.symm (β x + β y + s.circ (β x) (β y))
  simp only [map_add, β.symm_apply_apply]

/-- Equivariance of `binaryBiBraceEquivDualNormEARS` under $\mathrm{GL}(R)$-transport. -/
theorem binaryBiBraceEquivDualNormEARS_conjBy (β : R ≃ₗ[ZMod 2] R) (s : BinaryBiBraceStr R) :
    binaryBiBraceEquivDualNormEARS (s.conjBy β) = (binaryBiBraceEquivDualNormEARS s).conjBy β := by
  apply DualNormEARS.ext; ext σ
  simp only [binaryBiBraceEquivDualNormEARS_apply, DualNormEARS.conjBy, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; constructor
  · rintro ⟨y, rfl⟩; refine ⟨s.tauPerm (β y), ⟨β y, rfl⟩, ?_⟩; ext x; rfl
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; refine ⟨β.symm z, ?_⟩; ext x
    change β.symm (s.circ (β x) z) = β.symm (s.circ (β x) (β (β.symm z))); rw [β.apply_symm_apply]

/-- Pointwise $\mathrm{GL}(R)$-transport identity linking `BBB`, `BAA`, and `EARS`. -/
theorem conjBy_circ_eq_add_mul_eq_tau (β : R ≃ₗ[ZMod 2] R) (s : BinaryBiBraceStr R) (x y : R) :
    β.symm (s.circ (β x) (β y)) =
        x + y + β.symm ((binaryBiBraceEquivBinaryAltAlg s).mul (β x) (β y)) ∧
      β.symm (s.circ (β x) (β y)) =
        (β.toEquiv.symm * (binaryBiBraceEquivDualNormEARS s).tau (β y) * β.toEquiv) x := by
  constructor
  · have h := congrArg (fun A : BinaryAltAlgStr R ↦ x + y + A.mul x y)
      (binaryBiBraceEquivBinaryAltAlg_conjBy β s)
    change x + y + (s.conjBy β).mul x y =
      x + y + β.symm ((binaryBiBraceEquivBinaryAltAlg s).mul (β x) (β y)) at h
    rw [← (s.conjBy β).circ_eq_add_add_mul x y] at h; exact h
  · have htau : s.tauPerm (β y) = (binaryBiBraceEquivDualNormEARS s).tau (β y) :=
      s.toDualNormEARS.tau_eq_of_mem_of_apply_zero ⟨β y, rfl⟩ (by simp)
    rw [← htau]; rfl

/-- Two binary bi-braces on `R` are $\mathrm{GL}(R)$-isomorphic iff their binary alternating
algebras are isomorphic as non-unital $\mathbb{F}_2$-algebras. -/
theorem binaryBiBrace_iso_iff_altAlg_iso (s₁ s₂ : BinaryBiBraceStr R) :
    (∃ β : R ≃ₗ[ZMod 2] R, s₁.conjBy β = s₂) ↔
      Nonempty ((binaryBiBraceEquivBinaryAltAlg s₁).WithAlg ≃ₙₐ[ZMod 2]
        (binaryBiBraceEquivBinaryAltAlg s₂).WithAlg) := by
  constructor
  · rintro ⟨β, hβ⟩
    have hA : (binaryBiBraceEquivBinaryAltAlg s₁).conjBy β =
        binaryBiBraceEquivBinaryAltAlg s₂ := by rw [← binaryBiBraceEquivBinaryAltAlg_conjBy, hβ]
    refine ⟨{ toFun := fun x ↦ .ofR (β.symm x.toR), invFun := fun y ↦ .ofR (β y.toR),
              left_inv := fun x ↦ BinaryAltAlgStr.WithAlg.ext (β.apply_symm_apply x.toR),
              right_inv := fun y ↦ BinaryAltAlgStr.WithAlg.ext (β.symm_apply_apply y.toR),
              map_add' := fun x y ↦ BinaryAltAlgStr.WithAlg.ext (map_add β.symm x.toR y.toR),
              map_smul' := fun δ x ↦ BinaryAltAlgStr.WithAlg.ext (map_smul β.symm δ x.toR),
              map_mul' := fun x y ↦ BinaryAltAlgStr.WithAlg.ext ?_ }⟩
    have hmul := congrArg (fun A : BinaryAltAlgStr R ↦ A.mul (β.symm x.toR) (β.symm y.toR)) hA
    simpa [BinaryAltAlgStr.conjBy_mul, β.apply_symm_apply] using hmul
  · rintro ⟨e⟩
    let β : R ≃ₗ[ZMod 2] R :=
      { toFun := fun x ↦ (e.symm (.ofR x)).toR, invFun := fun y ↦ (e (.ofR y)).toR,
        left_inv := fun _ ↦ congrArg BinaryAltAlgStr.WithAlg.toR (e.apply_symm_apply _),
        right_inv := fun _ ↦ congrArg BinaryAltAlgStr.WithAlg.toR (e.symm_apply_apply _),
        map_add' := fun x y ↦
          congrArg BinaryAltAlgStr.WithAlg.toR (map_add e.symm (.ofR x) (.ofR y)),
        map_smul' := fun δ x ↦ by
          simp only [RingHom.id_apply]
          exact congrArg BinaryAltAlgStr.WithAlg.toR (map_smul e.symm δ (.ofR x)) }
    refine ⟨β, binaryBiBraceEquivBinaryAltAlg.injective ?_⟩
    rw [binaryBiBraceEquivBinaryAltAlg_conjBy]; ext x y
    have hmul := congrArg BinaryAltAlgStr.WithAlg.toR (map_mul e (.ofR (β x)) (.ofR (β y)))
    change (e (.ofR ((binaryBiBraceEquivBinaryAltAlg s₁).mul (β x) (β y)))).toR =
      (binaryBiBraceEquivBinaryAltAlg s₂).mul (e (.ofR (β x))).toR (e (.ofR (β y))).toR at hmul
    have hx : (e (.ofR (β x))).toR = x :=
      congrArg BinaryAltAlgStr.WithAlg.toR (e.apply_symm_apply _)
    have hy : (e (.ofR (β y))).toR = y :=
      congrArg BinaryAltAlgStr.WithAlg.toR (e.apply_symm_apply _)
    rw [hx, hy] at hmul; exact hmul

/-- Two binary bi-braces on `R` are $\mathrm{GL}(R)$-isomorphic iff their dual-normalized
elementary abelian regular subgroups are $\mathrm{GL}(R)$-conjugate. -/
theorem binaryBiBrace_iso_iff_ears_gl_conj (s₁ s₂ : BinaryBiBraceStr R) :
    (∃ β : R ≃ₗ[ZMod 2] R, s₁.conjBy β = s₂) ↔
      ∃ g ∈ glSubgroup (ZMod 2) R,
        (binaryBiBraceEquivDualNormEARS s₁).subgroup.map (MulAut.conj g).toMonoidHom =
          (binaryBiBraceEquivDualNormEARS s₂).subgroup := by
  constructor
  · rintro ⟨β, hβ⟩; refine ⟨β.toEquiv.symm, ⟨β.symm, fun _ ↦ rfl⟩, ?_⟩
    exact congrArg DualNormEARS.subgroup
      ((binaryBiBraceEquivDualNormEARS_conjBy β s₁).symm.trans
        (congrArg binaryBiBraceEquivDualNormEARS hβ))
  · rintro ⟨g, ⟨γ, hg⟩, hmap⟩
    have hg_eq : g = γ.toEquiv := by ext x; exact hg x
    subst hg_eq; refine ⟨γ.symm, binaryBiBraceEquivDualNormEARS.injective ?_⟩
    rw [binaryBiBraceEquivDualNormEARS_conjBy]; apply DualNormEARS.ext; exact hmap

/-! #### Automorphism group coincidence -/

/-- Automorphism group $\mathrm{Aut}(R, +, \circ) \le \mathrm{Sym}(R)$ of a binary bi-brace. -/
def autBinaryBiBrace (s : BinaryBiBraceStr R) : Subgroup (Equiv.Perm R) where
  carrier := {f | (∀ x y : R, f (x + y) = f x + f y) ∧
    (∀ x y : R, f (s.circ x y) = s.circ (f x) (f y))}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩
    exact ⟨fun x y ↦ by simp [Equiv.Perm.mul_apply, hg₁, hf₁],
      fun x y ↦ by simp [Equiv.Perm.mul_apply, hg₂, hf₂]⟩
  inv_mem' := by
    rintro f ⟨hf₁, hf₂⟩; refine ⟨fun x y ↦ f.injective ?_, fun x y ↦ f.injective ?_⟩
    · rw [perm_apply_inv, hf₁, perm_apply_inv, perm_apply_inv]
    · rw [perm_apply_inv, hf₂, perm_apply_inv, perm_apply_inv]

/-- Automorphism group $\mathrm{Aut}(R, \circ) \le \mathrm{Sym}(R)$ of a binary bi-brace. -/
def autCirc (s : BinaryBiBraceStr R) : Subgroup (Equiv.Perm R) where
  carrier := {f | ∀ x y : R, f (s.circ x y) = s.circ (f x) (f y)}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg x y := by change f (g (s.circ x y)) = s.circ (f (g x)) (f (g y)); rw [hg, hf]
  inv_mem' {f} hf x y := f.injective (by rw [perm_apply_inv, hf, perm_apply_inv, perm_apply_inv])

/-- Automorphism group $\mathrm{Aut}(R, +, \cdot) \le \mathrm{Sym}(R)$ of a binary alternating
algebra. -/
def autBinaryAltAlg (A : BinaryAltAlgStr R) : Subgroup (Equiv.Perm R) where
  carrier := {f | (∀ x y : R, f (x + y) = f x + f y) ∧
    (∀ (δ : ZMod 2) (x : R), f (δ • x) = δ • f x) ∧
    (∀ x y : R, f (A.mul x y) = A.mul (f x) (f y))}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨hf₁, hf₂, hf₃⟩ ⟨hg₁, hg₂, hg₃⟩
    exact ⟨fun x y ↦ by simp [Equiv.Perm.mul_apply, hg₁, hf₁],
      fun δ x ↦ by simp [Equiv.Perm.mul_apply, hg₂, hf₂],
      fun x y ↦ by simp [Equiv.Perm.mul_apply, hg₃, hf₃]⟩
  inv_mem' := by
    rintro f ⟨hf₁, hf₂, hf₃⟩
    refine ⟨fun x y ↦ f.injective ?_, fun δ x ↦ f.injective ?_, fun x y ↦ f.injective ?_⟩
    · rw [perm_apply_inv, hf₁, perm_apply_inv, perm_apply_inv]
    · rw [perm_apply_inv, hf₂, perm_apply_inv]
    · rw [perm_apply_inv, hf₃, perm_apply_inv, perm_apply_inv]

/-- Membership characterization for `autBinaryBiBrace`. -/
@[simp, grind =] theorem mem_autBinaryBiBrace_iff (s : BinaryBiBraceStr R) {f : Equiv.Perm R} :
    f ∈ autBinaryBiBrace s ↔ (∀ x y : R, f (x + y) = f x + f y) ∧
      (∀ x y : R, f (s.circ x y) = s.circ (f x) (f y)) := Iff.rfl

/-- Membership characterization for `autCirc`. -/
@[simp, grind =] theorem mem_autCirc_iff (s : BinaryBiBraceStr R) {f : Equiv.Perm R} :
    f ∈ autCirc s ↔ ∀ x y : R, f (s.circ x y) = s.circ (f x) (f y) := Iff.rfl

/-- Membership characterization for `autBinaryAltAlg`. -/
@[simp, grind =] theorem mem_autBinaryAltAlg_iff (A : BinaryAltAlgStr R) {f : Equiv.Perm R} :
    f ∈ autBinaryAltAlg A ↔ (∀ x y : R, f (x + y) = f x + f y) ∧
      (∀ (δ : ZMod 2) (x : R), f (δ • x) = δ • f x) ∧
      (∀ x y : R, f (A.mul x y) = A.mul (f x) (f y)) := Iff.rfl

/-- Coincidence $\mathrm{Aut}(R, +, \circ) = \mathrm{Aut}(R, +, \cdot)$. -/
theorem autBinaryBiBrace_eq_autBinaryAltAlg (s : BinaryBiBraceStr R) :
    autBinaryBiBrace s = autBinaryAltAlg (binaryBiBraceEquivBinaryAltAlg s) := by
  ext f; simp only [mem_autBinaryBiBrace_iff, mem_autBinaryAltAlg_iff,
    binaryBiBraceEquivBinaryAltAlg_apply_mul]; constructor
  · rintro ⟨hadd, hcirc⟩
    exact ⟨hadd, map_zmod_smul_of_add hadd, fun x y ↦ by rw [hadd, hadd, hcirc]⟩
  · rintro ⟨hadd, -, hmul⟩; refine ⟨hadd, fun x y ↦ ?_⟩
    have h := hmul x y; rw [hadd, hadd] at h; exact add_left_cancel h

/-- Coincidence $\mathrm{Aut}(R, +, \circ) = \mathrm{GL}(R) \cap \mathrm{Aut}(R, \circ)$. -/
theorem autBinaryBiBrace_eq_glSubgroup_inf_autCirc (s : BinaryBiBraceStr R) :
    autBinaryBiBrace s = glSubgroup (ZMod 2) R ⊓ autCirc s := by
  ext f; simp only [mem_autBinaryBiBrace_iff, Subgroup.mem_inf, mem_glSubgroup_iff,
    mem_autCirc_iff]; constructor
  · rintro ⟨hadd, hcirc⟩
    exact ⟨⟨{ toFun := f, invFun := f.symm, left_inv := f.symm_apply_apply,
              right_inv := f.apply_symm_apply, map_add' := hadd,
              map_smul' := map_zmod_smul_of_add hadd }, fun _ ↦ rfl⟩, hcirc⟩
  · rintro ⟨⟨L, hL⟩, hcirc⟩; exact ⟨fun x y ↦ by simp only [hL, map_add], hcirc⟩

/-- Bundled group isomorphism `(A.WithAlg ≃ₙₐ[ZMod 2] A.WithAlg) ≃* autBinaryAltAlg A`. -/
def algAutMulEquivAutBinaryAltAlg (A : BinaryAltAlgStr R) :
    (A.WithAlg ≃ₙₐ[ZMod 2] A.WithAlg) ≃* autBinaryAltAlg A where
  toFun e :=
    ⟨{ toFun := fun x ↦ (e (.ofR x)).toR, invFun := fun y ↦ (e.symm (.ofR y)).toR,
       left_inv := fun _ ↦ congrArg BinaryAltAlgStr.WithAlg.toR (e.symm_apply_apply _),
       right_inv := fun _ ↦ congrArg BinaryAltAlgStr.WithAlg.toR (e.apply_symm_apply _) },
     ⟨fun x y ↦ congrArg BinaryAltAlgStr.WithAlg.toR (map_add e (.ofR x) (.ofR y)),
      fun δ x ↦ congrArg BinaryAltAlgStr.WithAlg.toR (map_smul e δ (.ofR x)),
      fun x y ↦ congrArg BinaryAltAlgStr.WithAlg.toR (map_mul e (.ofR x) (.ofR y))⟩⟩
  invFun f :=
    { toFun := fun x ↦ .ofR (f.1 x.toR), invFun := fun y ↦ .ofR (f.1.symm y.toR),
      left_inv := fun x ↦ BinaryAltAlgStr.WithAlg.ext (f.1.symm_apply_apply x.toR),
      right_inv := fun y ↦ BinaryAltAlgStr.WithAlg.ext (f.1.apply_symm_apply y.toR),
      map_add' := fun x y ↦ BinaryAltAlgStr.WithAlg.ext (f.2.1 x.toR y.toR),
      map_smul' := fun δ x ↦ BinaryAltAlgStr.WithAlg.ext (f.2.2.1 δ x.toR),
      map_mul' := fun x y ↦ BinaryAltAlgStr.WithAlg.ext (f.2.2.2 x.toR y.toR) }
  left_inv _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

/-- Bundled group isomorphism between the non-unital algebra automorphism group of
`binaryBiBraceEquivBinaryAltAlg s` and `autBinaryBiBrace s`. -/
def algAutMulEquivAutBinaryBiBrace (s : BinaryBiBraceStr R) :
    ((binaryBiBraceEquivBinaryAltAlg s).WithAlg ≃ₙₐ[ZMod 2]
      (binaryBiBraceEquivBinaryAltAlg s).WithAlg) ≃* autBinaryBiBrace s :=
  (algAutMulEquivAutBinaryAltAlg (binaryBiBraceEquivBinaryAltAlg s)).trans
    (MulEquiv.subgroupCongr (autBinaryBiBrace_eq_autBinaryAltAlg s).symm)

end BinaryEquivalences

/-! ### 2. General equivalences over arbitrary fields (`BiSkewFieldBraceOn`, class-two algebras) -/

section GeneralFieldEquivalences

/-- A **left bi-skew `F`-brace** structure on an `F`-vector space `R`. -/
@[ext]
structure BiSkewFieldBraceOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    FieldBraceOn F R where
  /-- Dual skew distributivity. -/
  add_circ_dual : ∀ a b c a_inv : R, circ a a_inv = 0 →
    a + circ b c = circ (circ (a + b) a_inv) (a + c)

/-- Regular subgroups of $\mathrm{AGL}_F(R)$ normalized by $T_+(R)$. -/
abbrev NormRegularAGLSubgroup (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :=
  {T : Subgroup (Equiv.Perm R) //
    T ≤ aglSubgroup F R ∧ IsRegularSubgroup T ∧ addTranslationGroup R ≤ Subgroup.normalizer T}

/-- Bijection between left bi-skew `F`-braces on `R` and regular subgroups of $\mathrm{AGL}_F(R)$
normalized by $T_+(R)$. -/
noncomputable def biSkewFieldBraceEquivNormRegularAGL (F R : Type*) [Field F] [AddCommGroup R]
    [Module F R] : BiSkewFieldBraceOn F R ≃ NormRegularAGLSubgroup F R where
  toFun s :=
    let bs : BiSkewBraceOn R :=
      { toCircGroupOn := s.toCircGroupOn,
        circ_add := fun a b c ↦ by rw [eq_sub_of_add_eq (s.circ_add_add_self a b c)]; abel,
        add_circ_dual := s.add_circ_dual }
    ⟨s.toRegularAGL.1, s.toRegularAGL.2.1, s.toRegularAGL.2.2, by
      rw [← leftAddTranslationGroup_eq_addTranslationGroup]; exact bs.toNormRegularHol.2.2.2⟩
  invFun T :=
    have hhol : T.1 ≤ holSubgroup R := fun f hf ↦ by
      obtain ⟨L, b, hL⟩ := T.2.1 hf; exact ⟨b, L.toAddEquiv, fun x ↦ by rw [hL, add_comm]; rfl⟩
    let N : NormRegularHolSubgroup R :=
      ⟨T.1, hhol, T.2.2.1, by rw [leftAddTranslationGroup_eq_addTranslationGroup]; exact T.2.2.2⟩
    { toFieldBraceOn := (fieldBraceEquivRegularAGL F R).symm ⟨T.1, T.2.1, T.2.2.1⟩
      add_circ_dual := fun a b c a_inv ha_inv ↦
        ((biSkewBraceEquivNormRegularHol R).symm N).add_circ_dual a b c a_inv ha_inv }
  left_inv s := by
    apply BiSkewFieldBraceOn.ext
    exact congrArg CircGroupOn.circ ((circGroupEquivRegularSubgroup R).left_inv s.toCircGroupOn)
  right_inv T := Subtype.ext (leftTransSubgroup_circGroupOfRegularSubgroup T.2.2.1)

/-- Circle operation of `(biSkewFieldBraceEquivNormRegularAGL F R).symm`. -/
@[simp, grind =] theorem biSkewFieldBraceEquivNormRegularAGL_symm_circ {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (T : NormRegularAGLSubgroup F R) (a b : R) :
    ((biSkewFieldBraceEquivNormRegularAGL F R).symm T).circ a b = regPerm T.2.2.1 a b := rfl

private lemma zmod3_three : (3 : ZMod 3) = 0 := rfl

/-- Explicit non-two-sided left bi-skew $\mathbb{F}_3$-brace operation on $\mathbb{F}_3^3$. -/
def f3BiSkewCirc (a b : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  ![a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2, a 1 + b 1 + a 2 * b 2, a 2 + b 2]

/-- Concrete left bi-skew $\mathbb{F}_3$-brace on $\mathbb{F}_3^3$ whose left translations form a
regular subgroup of $\mathrm{AGL}(\mathbb{F}_3^3)$ normalized by $T_+(\mathbb{F}_3^3)$, yet which
is not a two-sided brace. -/
def f3BiSkewNotTwoSided : BiSkewFieldBraceOn (ZMod 3) (Fin 3 → ZMod 3) where
  circ := f3BiSkewCirc
  circ_assoc a b c := by
    ext i; fin_cases i
    · change (a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2) + c 0 + (a 2 + b 2) * c 1 +
          2 * (a 2 + b 2) * (a 2 + b 2 - 1) * c 2 =
        a 0 + (b 0 + c 0 + b 2 * c 1 + 2 * b 2 * (b 2 - 1) * c 2) +
          a 2 * (b 1 + c 1 + b 2 * c 2) + 2 * a 2 * (a 2 - 1) * (b 2 + c 2)
      have hdiff : (a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2 + c 0 + (a 2 + b 2) * c 1 +
            2 * (a 2 + b 2) * (a 2 + b 2 - 1) * c 2) -
          (a 0 + (b 0 + c 0 + b 2 * c 1 + 2 * b 2 * (b 2 - 1) * c 2) +
            a 2 * (b 1 + c 1 + b 2 * c 2) + 2 * a 2 * (a 2 - 1) * (b 2 + c 2)) =
          3 * (a 2 * b 2 * c 2) := by ring
      rw [zmod3_three, zero_mul, sub_eq_zero] at hdiff; exact hdiff
    · change (a 1 + b 1 + a 2 * b 2) + c 1 + (a 2 + b 2) * c 2 =
        a 1 + (b 1 + c 1 + b 2 * c 2) + a 2 * (b 2 + c 2); ring
    · change (a 2 + b 2) + c 2 = a 2 + (b 2 + c 2); ring
  zero_circ a := by ext i; fin_cases i <;> simp [f3BiSkewCirc]
  circ_zero a := by ext i; fin_cases i <;> simp [f3BiSkewCirc]
  exists_circ_inv a := by
    let b : Fin 3 → ZMod 3 :=
      ![-a 0 + a 2 * a 1 - 2 * a 2 * (a 2 + 1) * a 2, -a 1 + a 2 * a 2, -a 2]
    refine ⟨b, ?_, ?_⟩
    · ext i; fin_cases i
      · change a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2 = 0
        dsimp [b]; ring_nf; simp [zmod3_three]
      · change a 1 + b 1 + a 2 * b 2 = 0; dsimp [b]; ring
      · change a 2 + b 2 = 0; dsimp [b]; ring
    · ext i; fin_cases i
      · change b 0 + a 0 + b 2 * a 1 + 2 * b 2 * (b 2 - 1) * a 2 = 0; dsimp [b]; ring
      · change b 1 + a 1 + b 2 * a 2 = 0; dsimp [b]; ring
      · change b 2 + a 2 = 0; dsimp [b]; ring
  circ_add_add_self a b c := by
    ext i; fin_cases i
    · change (a 0 + (b 0 + c 0) + a 2 * (b 1 + c 1) + 2 * a 2 * (a 2 - 1) * (b 2 + c 2)) + a 0 =
        (a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2) +
          (a 0 + c 0 + a 2 * c 1 + 2 * a 2 * (a 2 - 1) * c 2); ring
    · change (a 1 + (b 1 + c 1) + a 2 * (b 2 + c 2)) + a 1 =
        (a 1 + b 1 + a 2 * b 2) + (a 1 + c 1 + a 2 * c 2); ring
    · change (a 2 + (b 2 + c 2)) + a 2 = (a 2 + b 2) + (a 2 + c 2); ring
  smul_circ δ a b := by
    ext i; fin_cases i
    · change δ * (a 0 + b 0 + a 2 * b 1 + 2 * a 2 * (a 2 - 1) * b 2) =
        (a 0 + δ * b 0 + a 2 * (δ * b 1) + 2 * a 2 * (a 2 - 1) * (δ * b 2)) + (δ - 1) * a 0; ring
    · change δ * (a 1 + b 1 + a 2 * b 2) = (a 1 + δ * b 1 + a 2 * (δ * b 2)) + (δ - 1) * a 1; ring
    · change δ * (a 2 + b 2) = (a 2 + δ * b 2) + (δ - 1) * a 2; ring
  add_circ_dual a b c a_inv ha_inv := by
    have h2 : a_inv 2 = -a 2 :=
      eq_neg_of_add_eq_zero_right (show a 2 + a_inv 2 = 0 from congrFun ha_inv 2)
    have h1 : a_inv 1 = -a 1 + a 2 * a 2 := by
      have hi := show a 1 + a_inv 1 + a 2 * a_inv 2 = 0 from congrFun ha_inv 1; rw [h2] at hi
      calc a_inv 1 = (a 1 + a_inv 1 + a 2 * -a 2) + (-a 1 + a 2 * a 2) := by ring
        _ = -a 1 + a 2 * a 2 := by rw [hi, zero_add]
    have h0 : a_inv 0 = -a 0 + a 2 * a 1 - 2 * a 2 * (a 2 + 1) * a 2 := by
      have hi := show a 0 + a_inv 0 + a 2 * a_inv 1 + 2 * a 2 * (a 2 - 1) * a_inv 2 = 0 from
        congrFun ha_inv 0; rw [h1, h2] at hi
      calc a_inv 0 = (a 0 + a_inv 0 + a 2 * (-a 1 + a 2 * a 2) + 2 * a 2 * (a 2 - 1) * -a 2) +
            (-a 0 + a 2 * a 1 - 2 * a 2 * (a 2 + 1) * a 2) := by ring_nf; simp [zmod3_three]
        _ = -a 0 + a 2 * a 1 - 2 * a 2 * (a 2 + 1) * a 2 := by rw [hi, zero_add]
    ext i; fin_cases i
    · change a 0 + (b 0 + c 0 + b 2 * c 1 + 2 * b 2 * (b 2 - 1) * c 2) =
        ((a 0 + b 0) + a_inv 0 + (a 2 + b 2) * a_inv 1 +
            2 * (a 2 + b 2) * (a 2 + b 2 - 1) * a_inv 2) + (a 0 + c 0) +
          ((a 2 + b 2) + a_inv 2) * (a 1 + c 1) +
          2 * ((a 2 + b 2) + a_inv 2) * ((a 2 + b 2) + a_inv 2 - 1) * (a 2 + c 2)
      rw [h0, h1, h2]; ring_nf; simp [zmod3_three]
    · change a 1 + (b 1 + c 1 + b 2 * c 2) =
        ((a 1 + b 1) + a_inv 1 + (a 2 + b 2) * a_inv 2) + (a 1 + c 1) +
          ((a 2 + b 2) + a_inv 2) * (a 2 + c 2); rw [h1, h2]; ring
    · change a 2 + (b 2 + c 2) = ((a 2 + b 2) + a_inv 2) + (a 2 + c 2); rw [h2]; ring

/-- Right brace distributivity fails for `f3BiSkewNotTwoSided`. -/
theorem f3BiSkewNotTwoSided_not_right :
    ∃ a b c : Fin 3 → ZMod 3, f3BiSkewNotTwoSided.circ (a + b) c ≠
      f3BiSkewNotTwoSided.circ a c - c + f3BiSkewNotTwoSided.circ b c := by
  refine ⟨![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ?_⟩
  intro h; have h0 := congrFun h 0; change (1 : ZMod 3) = 0 at h0; exact one_ne_zero h0

/-- An associative `F`-algebra structure on `R` of nilpotency class at most two ($R^3 = 0$). -/
@[ext]
structure NilpotentClassAtMostTwoAlgOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] where
  /-- Multiplication $\cdot$. -/ mul : R → R → R
  /-- Left distributivity. -/ mul_add : ∀ a b c : R, mul a (b + c) = mul a b + mul a c
  /-- Right distributivity. -/ add_mul : ∀ a b c : R, mul (a + b) c = mul a c + mul b c
  /-- Left $F$-linearity. -/ smul_mul : ∀ (δ : F) (a b : R), mul (δ • a) b = δ • mul a b
  /-- Right $F$-linearity. -/ mul_smul : ∀ (δ : F) (a b : R), mul a (δ • b) = δ • mul a b
  /-- Left triple products vanish. -/ mul_mul_left : ∀ a b c : R, mul (mul a b) c = 0
  /-- Right triple products vanish. -/ mul_mul_right : ∀ a b c : R, mul a (mul b c) = 0

/-- A **two-sided bi-skew `F`-brace** structure on `R`. -/
@[ext]
structure TwoSidedBiSkewFieldBraceOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    TwoSidedFieldBraceOn F R where
  /-- Dual skew distributivity. -/
  add_circ_dual : ∀ a b c a_inv : R, circ a a_inv = 0 →
    a + circ b c = circ (circ (a + b) a_inv) (a + c)

/-- Radical `F`-algebra induced by an `F`-algebra of nilpotency class at most two. -/
def NilpotentClassAtMostTwoAlgOn.toRadicalAlgebraOn {F R : Type*} [Field F] [AddCommGroup R]
    [Module F R] (A : NilpotentClassAtMostTwoAlgOn F R) : RadicalAlgebraOn F R where
  mul := A.mul; mul_add := A.mul_add; add_mul := A.add_mul
  mul_assoc a b c := by rw [A.mul_mul_left, A.mul_mul_right]
  exists_circleInv x := ⟨-x + A.mul x x, by
    have hneg : ∀ u v, A.mul u (-v) = -A.mul u v := fun u v ↦ by simpa using A.mul_smul (-1 : F) u v
    rw [A.mul_add, hneg, A.mul_mul_right]; abel, by
    have hneg : ∀ u v, A.mul (-u) v = -A.mul u v := fun u v ↦ by simpa using A.smul_mul (-1 : F) u v
    rw [A.add_mul, hneg, A.mul_mul_left]; abel⟩
  smul_mul := A.smul_mul; mul_smul := A.mul_smul

/-- Bijection between `F`-algebras on `R` of nilpotency class at most two ($R^3 = 0$) and
two-sided bi-skew `F`-braces on `R`. -/
def nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace (F R : Type*) [Field F]
    [AddCommGroup R] [Module F R] :
    NilpotentClassAtMostTwoAlgOn F R ≃ TwoSidedBiSkewFieldBraceOn F R where
  toFun A :=
    { toTwoSidedFieldBraceOn :=
        (twoSidedFieldBraceEquivRadicalAlgebra F R).symm A.toRadicalAlgebraOn
      add_circ_dual := fun a b c a_inv ha_inv ↦ by
        have hbi : IsBiSkewBrace (CircleBrace A.toRadicalAlgebraOn.toRadicalRingOn.WithRing) :=
          isBiSkewBrace_circleBrace_iff.mpr fun x y z ↦
            RadicalRingOn.WithRing.ext (A.mul_mul_left x.toB y.toB z.toB)
        have ha_eq : circleInv (RadicalRingOn.WithRing.ofB
              (A := A.toRadicalAlgebraOn.toRadicalRingOn) a) =
            RadicalRingOn.WithRing.ofB a_inv :=
          circleInv_eq_of_circleMul_eq_zero (RadicalRingOn.WithRing.ext (by
            change a + a_inv + A.mul a a_inv = 0; exact ha_inv))
        have h := congrArg (fun u : CircleBrace A.toRadicalAlgebraOn.toRadicalRingOn.WithRing ↦
            u.toRing.toB)
          (hbi.add_mul (.ofRing (.ofB a)) (.ofRing (.ofB b)) (.ofRing (.ofB c)))
        change a + (b + c + A.mul b c) =
          (a + b + (circleInv (RadicalRingOn.WithRing.ofB
                (A := A.toRadicalAlgebraOn.toRadicalRingOn) a)).toB +
              A.mul (a + b) (circleInv (RadicalRingOn.WithRing.ofB
                (A := A.toRadicalAlgebraOn.toRadicalRingOn) a)).toB) + (a + c) +
            A.mul (a + b + (circleInv (RadicalRingOn.WithRing.ofB
                (A := A.toRadicalAlgebraOn.toRadicalRingOn) a)).toB +
              A.mul (a + b) (circleInv (RadicalRingOn.WithRing.ofB
                (A := A.toRadicalAlgebraOn.toRadicalRingOn) a)).toB) (a + c) at h
        rw [ha_eq] at h; exact h }
  invFun s :=
    let rad := twoSidedFieldBraceEquivRadicalAlgebra F R s.toTwoSidedFieldBraceOn
    have hbi : IsBiSkewBrace (CircleBrace rad.toRadicalRingOn.WithRing) := ⟨fun a b c ↦ by
      apply CircleBrace.ext; apply RadicalRingOn.WithRing.ext
      have hinv : s.circ a.toRing.toB (circleInv a.toRing).toB = 0 := by
        have hc := congrArg RadicalRingOn.WithRing.toB (circleMul_circleInv a.toRing)
        change a.toRing.toB + (circleInv a.toRing).toB +
          (s.circ a.toRing.toB (circleInv a.toRing).toB - a.toRing.toB -
            (circleInv a.toRing).toB) = 0 at hc
        exact (add_sub_cancel_circ a.toRing.toB (circleInv a.toRing).toB
          (s.circ a.toRing.toB (circleInv a.toRing).toB)).symm.trans hc
      have h := s.add_circ_dual a.toRing.toB b.toRing.toB c.toRing.toB
        (circleInv a.toRing).toB hinv
      have hrec : ∀ x y : R, x + y + rad.mul x y = s.circ x y := fun x y ↦
        add_sub_cancel_circ x y (s.circ x y)
      change a.toRing.toB + (b.toRing.toB + c.toRing.toB + rad.mul b.toRing.toB c.toRing.toB) =
        ((a.toRing.toB + b.toRing.toB) + (circleInv a.toRing).toB +
          rad.mul (a.toRing.toB + b.toRing.toB) (circleInv a.toRing).toB) +
          (a.toRing.toB + c.toRing.toB) +
          rad.mul ((a.toRing.toB + b.toRing.toB) + (circleInv a.toRing).toB +
            rad.mul (a.toRing.toB + b.toRing.toB) (circleInv a.toRing).toB)
            (a.toRing.toB + c.toRing.toB)
      rw [hrec, hrec, hrec]; exact h⟩
    have h3 : ∀ x y z : R, rad.mul (rad.mul x y) z = 0 := fun x y z ↦
      congrArg RadicalRingOn.WithRing.toB
        (isBiSkewBrace_circleBrace_iff.mp hbi (.ofB x) (.ofB y) (.ofB z))
    { mul := rad.mul, mul_add := rad.mul_add, add_mul := rad.add_mul,
      smul_mul := rad.smul_mul, mul_smul := rad.mul_smul,
      mul_mul_left := h3, mul_mul_right := fun x y z ↦ by rw [← rad.mul_assoc, h3] }
  left_inv A := by ext x y; exact add_sub_cancel_mul x y (A.mul x y)
  right_inv s := by
    apply TwoSidedBiSkewFieldBraceOn.ext; funext x y
    exact add_sub_cancel_circ x y (s.circ x y)

/-- Multiplication formula for the inverse of
`nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace`. -/
@[simp, grind =]
theorem nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace_symm_mul {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (s : TwoSidedBiSkewFieldBraceOn F R) (a b : R) :
    ((nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace F R).symm s).mul a b =
      s.circ a b - a - b := rfl

/-- A commutative `F`-algebra structure on `R` of nilpotency class at most two ($R^3 = 0$). -/
@[ext]
structure CommNilpotentClassAtMostTwoAlgOn (F R : Type*) [Field F] [AddCommGroup R]
    [Module F R] extends NilpotentClassAtMostTwoAlgOn F R where
  /-- Commutativity of multiplication. -/ mul_comm : ∀ a b : R, mul a b = mul b a

/-- Abelian regular subgroups of $\mathrm{AGL}_F(R)$ normalized by $T_+(R)$. -/
abbrev NormAbelianRegularAGLSubgroup (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :=
  {T : Subgroup (Equiv.Perm R) //
    T ≤ aglSubgroup F R ∧ IsRegularSubgroup T ∧ (∀ g h : T, g * h = h * g) ∧
      addTranslationGroup R ≤ Subgroup.normalizer T}

/-- Underlying commutative radical `F`-algebra of a `CommNilpotentClassAtMostTwoAlgOn`. -/
def CommNilpotentClassAtMostTwoAlgOn.toCommRadicalAlgebraOn {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (A : CommNilpotentClassAtMostTwoAlgOn F R) :
    CommRadicalAlgebraOn F R :=
  { toRadicalAlgebraOn := A.toNilpotentClassAtMostTwoAlgOn.toRadicalAlgebraOn
    mul_comm := A.mul_comm }

/-- Commutative class-two algebra reconstructed from a normalized abelian regular subgroup. -/
noncomputable def commNilpOfNormAbelianRegularAGL {F R : Type*} [Field F] [AddCommGroup R]
    [Module F R] (T : NormAbelianRegularAGLSubgroup F R) :
    CommNilpotentClassAtMostTwoAlgOn F R :=
  let rad := commAlgOfAbelianRegularAGL ⟨T.1, T.2.1, T.2.2.1, T.2.2.2.1⟩
  let bs := (biSkewFieldBraceEquivNormRegularAGL F R).symm ⟨T.1, T.2.1, T.2.2.1, T.2.2.2.2⟩
  let s : TwoSidedBiSkewFieldBraceOn F R :=
    { toTwoSidedFieldBraceOn := (twoSidedFieldBraceEquivRadicalAlgebra F R).symm
        rad.toRadicalAlgebraOn
      add_circ_dual := fun a b c a_inv ha_inv ↦ by
        have hcirc : ∀ x y,
            ((twoSidedFieldBraceEquivRadicalAlgebra F R).symm rad.toRadicalAlgebraOn).circ x y =
              bs.circ x y := fun x y ↦ by
          rw [twoSidedFieldBraceEquivRadicalAlgebra_symm_apply_circ,
            commAlgOfAbelianRegularAGL_mul, biSkewFieldBraceEquivNormRegularAGL_symm_circ]
          exact add_sub_cancel_circ x y (regPerm T.2.2.1 x y)
        simp only [hcirc] at ha_inv ⊢; exact bs.add_circ_dual a b c a_inv ha_inv }
  { toNilpotentClassAtMostTwoAlgOn :=
      (nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace F R).symm s
    mul_comm := fun a b ↦ by
      rw [nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace_symm_mul,
        nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace_symm_mul]
      change (a + b + rad.mul a b) - a - b = (b + a + rad.mul b a) - b - a
      rw [add_sub_cancel_mul, add_sub_cancel_mul, rad.mul_comm] }

/-- Multiplication formula for `commNilpOfNormAbelianRegularAGL`. -/
@[simp, grind =] theorem commNilpOfNormAbelianRegularAGL_mul {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (T : NormAbelianRegularAGLSubgroup F R) (a b : R) :
    (commNilpOfNormAbelianRegularAGL T).mul a b = regPerm T.2.2.1 a b - a - b := by
  change a + b + (commAlgOfAbelianRegularAGL ⟨T.1, T.2.1, T.2.2.1, T.2.2.2.1⟩).mul a b - a - b =
    regPerm T.2.2.1 a b - a - b
  rw [add_sub_cancel_mul, commAlgOfAbelianRegularAGL_mul]

/-- Bijection between commutative `F`-algebras on `R` with $R^3 = 0$ and abelian regular subgroups
of $\mathrm{AGL}_F(R)$ normalized by $T_+(R)$. -/
noncomputable def commNilpotentClassAtMostTwoAlgEquivNormAbelianRegularAGL (F R : Type*) [Field F]
    [AddCommGroup R] [Module F R] :
    CommNilpotentClassAtMostTwoAlgOn F R ≃ NormAbelianRegularAGLSubgroup F R where
  toFun A :=
    let s := nilpotentClassAtMostTwoAlgEquivTwoSidedBiSkewFieldBrace F R
      A.toNilpotentClassAtMostTwoAlgOn
    let T := commRadicalAlgebraEquivAbelianRegularAGL F R A.toCommRadicalAlgebraOn
    let bs : BiSkewFieldBraceOn F R :=
      { toFieldBraceOn := A.toCommRadicalAlgebraOn.toFieldBraceOn
        add_circ_dual := fun a b c a_inv ha_inv ↦ s.add_circ_dual a b c a_inv ha_inv }
    ⟨T.1, T.2.1, T.2.2.1, T.2.2.2, (biSkewFieldBraceEquivNormRegularAGL F R bs).2.2.2⟩
  invFun := commNilpOfNormAbelianRegularAGL
  left_inv A := by
    apply CommNilpotentClassAtMostTwoAlgOn.ext; funext x y
    rw [commNilpOfNormAbelianRegularAGL_mul]
    have h := Equiv.symm_apply_apply (fieldBraceEquivRegularAGL F R)
      A.toCommRadicalAlgebraOn.toFieldBraceOn
    have hcirc :
        regPerm (commRadicalAlgebraEquivAbelianRegularAGL F R A.toCommRadicalAlgebraOn).2.2.1 x y =
          x + y + A.mul x y :=
      congrArg (fun s ↦ s.circ x y) h
    rw [hcirc]; exact add_sub_cancel_mul x y (A.mul x y)
  right_inv T := by
    apply Subtype.ext
    have heq : (commNilpOfNormAbelianRegularAGL T).toCommRadicalAlgebraOn.toFieldBraceOn =
        (fieldBraceEquivRegularAGL F R).symm ⟨T.1, T.2.1, T.2.2.1⟩ := by
      apply FieldBraceOn.ext; funext x y
      rw [CommRadicalAlgebraOn.toFieldBraceOn_circ]
      change x + y + (commNilpOfNormAbelianRegularAGL T).mul x y = _
      rw [commNilpOfNormAbelianRegularAGL_mul, fieldBraceEquivRegularAGL_symm_circ]
      exact add_sub_cancel_circ x y (regPerm T.2.2.1 x y)
    have hr := congrArg Subtype.val ((fieldBraceEquivRegularAGL F R).apply_symm_apply
      ⟨T.1, T.2.1, T.2.2.1⟩)
    exact (congrArg (fun s ↦ (fieldBraceEquivRegularAGL F R s).1) heq).trans hr

end GeneralFieldEquivalences

/-! ### 3. The $\lambda$-homomorphism and coincidence of $\ker(\lambda)$, socle, and annihilator -/

section LambdaKernelSocleAnnihilator

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Type wrapper equipping `R` with the commutative group `(R, ∘)` of `s`. -/
structure BinaryBiBraceStr.WithCirc (s : BinaryBiBraceStr R) where
  /-- Wrap an element of `R` into `WithCirc s`. -/ ofR ::
  /-- Unwrap an element of `WithCirc s` to `R`. -/ toR : R

namespace BinaryBiBraceStr.WithCirc
variable {s : BinaryBiBraceStr R}

/-- Extensionality for `BinaryBiBraceStr.WithCirc`. -/
@[ext] theorem ext {x y : s.WithCirc} (h : x.toR = y.toR) : x = y := by
  cases x; cases y; cases h; rfl

/-- Additive commutative group structure `(R, +)` on `BinaryBiBraceStr.WithCirc s`. -/
instance instAddCommGroup : AddCommGroup s.WithCirc where
  zero := ofR 0; add x y := ofR (x.toR + y.toR); neg x := ofR (-x.toR)
  sub x y := ofR (x.toR - y.toR); nsmul n x := ofR (n • x.toR); zsmul n x := ofR (n • x.toR)
  add_assoc x y z := ext (add_assoc x.toR y.toR z.toR); zero_add x := ext (zero_add x.toR)
  add_zero x := ext (add_zero x.toR); neg_add_cancel x := ext (neg_add_cancel x.toR)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toR y.toR); nsmul_zero x := ext (zero_nsmul x.toR)
  nsmul_succ n x := ext (succ_nsmul x.toR n); zsmul_zero' x := ext (zero_zsmul x.toR)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toR)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toR)
  add_comm x y := ext (add_comm x.toR y.toR)

/-- $\mathbb{F}_2$-module structure on `BinaryBiBraceStr.WithCirc s`. -/
instance instModule : Module (ZMod 2) s.WithCirc where
  smul δ x := ofR (δ • x.toR); one_smul x := ext (one_smul (ZMod 2) x.toR)
  mul_smul δ₁ δ₂ x := ext (smul_smul δ₁ δ₂ x.toR).symm; smul_zero δ := ext (smul_zero δ)
  smul_add δ x y := ext (smul_add δ x.toR y.toR); add_smul δ₁ δ₂ x := ext (add_smul δ₁ δ₂ x.toR)
  zero_smul x := ext (zero_smul (ZMod 2) x.toR)

/-- Commutative group structure `(R, ∘)` on `BinaryBiBraceStr.WithCirc s`. -/
instance instCommGroup : CommGroup s.WithCirc where
  one := ofR 0; mul x y := ofR (s.circ x.toR y.toR); inv x := x
  mul_assoc x y z := ext (s.circ_assoc x.toR y.toR z.toR)
  one_mul x := ext (s.zero_circ x.toR); mul_one x := ext (s.circ_zero x.toR)
  inv_mul_cancel x := ext (s.circ_self x.toR); mul_comm x y := ext (s.circ_comm x.toR y.toR)

@[simp, grind =] theorem toR_zero : (0 : s.WithCirc).toR = 0 := rfl
@[grind =] theorem toR_one : (1 : s.WithCirc).toR = 0 := rfl
@[simp, grind =] theorem toR_add (x y : s.WithCirc) : (x + y).toR = x.toR + y.toR := rfl
@[simp, grind =] theorem toR_sub (x y : s.WithCirc) : (x - y).toR = x.toR - y.toR := rfl
@[simp, grind =] theorem toR_smul (δ : ZMod 2) (x : s.WithCirc) : (δ • x).toR = δ • x.toR := rfl
@[simp, grind =] theorem toR_mul (x y : s.WithCirc) : (x * y).toR = s.circ x.toR y.toR := rfl
@[simp, grind =] theorem toR_inv (x : s.WithCirc) : x⁻¹.toR = x.toR := rfl

/-- Canonical `LeftBrace` instance on `BinaryBiBraceStr.WithCirc s`. -/
instance instLeftBrace : LeftBrace s.WithCirc where
  mul_add_add_self a b c := ext (by
    change s.circ a.toR (b.toR + c.toR) + a.toR = s.circ a.toR b.toR + s.circ a.toR c.toR
    rw [s.circ_add_left]
    calc s.circ a.toR b.toR + a.toR + s.circ a.toR c.toR + a.toR
        = s.circ a.toR b.toR + s.circ a.toR c.toR + (a.toR + a.toR) := by abel
      _ = s.circ a.toR b.toR + s.circ a.toR c.toR := by rw [add_self_zero, add_zero])

/-- Canonical `IsTwoSidedBrace` instance on `BinaryBiBraceStr.WithCirc s`. -/
instance instIsTwoSidedBrace : IsTwoSidedBrace s.WithCirc :=
  isTwoSidedBrace_of_mul_comm _root_.mul_comm

/-- Canonical `IsBiSkewBrace` instance on `BinaryBiBraceStr.WithCirc s`. -/
instance instIsBiSkewBrace : IsBiSkewBrace s.WithCirc where
  add_mul a b c := ext (by
    change a.toR + s.circ b.toR c.toR = s.circ (s.circ (a.toR + b.toR) a.toR) (a.toR + c.toR)
    rw [add_comm a.toR (s.circ b.toR c.toR), add_comm a.toR b.toR, add_comm a.toR c.toR]
    exact s.circ_add_right b.toR c.toR a.toR)

/-- Canonical `IsFieldBrace (ZMod 2)` instance on `BinaryBiBraceStr.WithCirc s`. -/
instance instIsFieldBrace : IsFieldBrace (ZMod 2) s.WithCirc where
  smul_mul δ a b := ext (by
    change δ • s.circ a.toR b.toR = s.circ a.toR (δ • b.toR) + (δ - 1) • a.toR
    have hsub : δ - 1 = δ + 1 := by fin_cases δ <;> decide
    rw [hsub, s.smul_circ])
end BinaryBiBraceStr.WithCirc

/-- Type wrapper equipping $(R, \circ, +)$ with its dual $\mathbb{F}_2$-brace structure, where
addition is `s.circ` and the circle group operation is vector addition `+`. -/
structure BinaryBiBraceStr.WithDualBrace (s : BinaryBiBraceStr R) where
  /-- Wrap an element of `R` into `WithDualBrace s`. -/ ofR ::
  /-- Unwrap an element of `WithDualBrace s` to `R`. -/ toR : R

namespace BinaryBiBraceStr.WithDualBrace
variable {s : BinaryBiBraceStr R}

/-- Extensionality for `BinaryBiBraceStr.WithDualBrace`. -/
@[ext] theorem ext {x y : s.WithDualBrace} (h : x.toR = y.toR) : x = y := by
  cases x; cases y; cases h; rfl

/-- Zero element of `(R, ∘)` on `BinaryBiBraceStr.WithDualBrace s`. -/
instance instZero : Zero s.WithDualBrace := ⟨ofR 0⟩
/-- Addition `∘` on `BinaryBiBraceStr.WithDualBrace s`. -/
instance instAdd : Add s.WithDualBrace := ⟨fun x y ↦ ofR (s.circ x.toR y.toR)⟩
/-- Negation (identity) on `(R, ∘)` via `BinaryBiBraceStr.WithDualBrace s`. -/
instance instNeg : Neg s.WithDualBrace := ⟨id⟩
/-- Subtraction `∘` on `(R, ∘)` via `BinaryBiBraceStr.WithDualBrace s`. -/
instance instSub : Sub s.WithDualBrace := ⟨fun x y ↦ ofR (s.circ x.toR y.toR)⟩

/-- Additive commutative group `(R, ∘)` on `BinaryBiBraceStr.WithDualBrace s`. -/
instance instAddCommGroup : AddCommGroup s.WithDualBrace where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc x y z := ext (s.circ_assoc x.toR y.toR z.toR)
  zero_add x := ext (s.zero_circ x.toR); add_zero x := ext (s.circ_zero x.toR)
  neg_add_cancel x := ext (s.circ_self x.toR); sub_eq_add_neg _ _ := rfl
  add_comm x y := ext (s.circ_comm x.toR y.toR)

@[simp, grind =] theorem toR_zero : (0 : s.WithDualBrace).toR = 0 := rfl
@[simp, grind =] theorem toR_add (x y : s.WithDualBrace) :
    (x + y).toR = s.circ x.toR y.toR := rfl

/-- $\mathbb{F}_2$-vector space structure on `(R, ∘)` via `BinaryBiBraceStr.WithDualBrace s`. -/
instance instModule : Module (ZMod 2) s.WithDualBrace where
  smul δ x := ofR (δ • x.toR); one_smul x := ext (one_smul (ZMod 2) x.toR)
  mul_smul δ₁ δ₂ x := ext (smul_smul δ₁ δ₂ x.toR).symm
  smul_zero δ := ext (smul_zero δ)
  smul_add δ x y := ext (by
    fin_cases δ
    · change (0 : ZMod 2) • s.circ x.toR y.toR =
        s.circ ((0 : ZMod 2) • x.toR) ((0 : ZMod 2) • y.toR); simp
    · change (1 : ZMod 2) • s.circ x.toR y.toR =
        s.circ ((1 : ZMod 2) • x.toR) ((1 : ZMod 2) • y.toR); simp)
  add_smul δ₁ δ₂ x := ext (by
    fin_cases δ₁ <;> fin_cases δ₂
    · change ((0 : ZMod 2) + 0) • x.toR = s.circ ((0 : ZMod 2) • x.toR) ((0 : ZMod 2) • x.toR)
      simp
    · change ((0 : ZMod 2) + 1) • x.toR = s.circ ((0 : ZMod 2) • x.toR) ((1 : ZMod 2) • x.toR)
      simp
    · change ((1 : ZMod 2) + 0) • x.toR = s.circ ((1 : ZMod 2) • x.toR) ((0 : ZMod 2) • x.toR)
      simp
    · change ((1 : ZMod 2) + 1) • x.toR = s.circ ((1 : ZMod 2) • x.toR) ((1 : ZMod 2) • x.toR)
      rw [show ((1 : ZMod 2) + 1) = 0 from rfl, zero_smul, one_smul, s.circ_self])
  zero_smul x := ext (zero_smul (ZMod 2) x.toR)

/-- Multiplicative commutative group `(R, +)` on `BinaryBiBraceStr.WithDualBrace s`. -/
instance instCommGroup : CommGroup s.WithDualBrace where
  one := ofR 0; mul x y := ofR (x.toR + y.toR); inv x := ofR (-x.toR)
  mul_assoc x y z := ext (add_assoc x.toR y.toR z.toR)
  one_mul x := ext (zero_add x.toR); mul_one x := ext (add_zero x.toR)
  inv_mul_cancel x := ext (neg_add_cancel x.toR); mul_comm x y := ext (add_comm x.toR y.toR)

/-- Dual `LeftBrace` instance on `(R, ∘, +)`. -/
instance instLeftBrace : LeftBrace s.WithDualBrace where
  mul_add_add_self a b c := ext (by
    change s.circ (a.toR + s.circ b.toR c.toR) a.toR = s.circ (a.toR + b.toR) (a.toR + c.toR)
    have h := s.circ_add_right b.toR c.toR a.toR
    rw [add_comm b.toR a.toR, add_comm c.toR a.toR, add_comm (s.circ b.toR c.toR) a.toR] at h
    calc s.circ (a.toR + s.circ b.toR c.toR) a.toR
        = s.circ (s.circ (s.circ (a.toR + b.toR) a.toR) (a.toR + c.toR)) a.toR := by rw [h]
      _ = s.circ (s.circ (a.toR + b.toR) a.toR) (s.circ (a.toR + c.toR) a.toR) :=
          s.circ_assoc _ _ _
      _ = s.circ (s.circ (a.toR + b.toR) a.toR) (s.circ a.toR (a.toR + c.toR)) := by
          rw [s.circ_comm (a.toR + c.toR) a.toR]
      _ = s.circ (s.circ (s.circ (a.toR + b.toR) a.toR) a.toR) (a.toR + c.toR) :=
          (s.circ_assoc _ _ _).symm
      _ = s.circ (a.toR + b.toR) (a.toR + c.toR) := by
          rw [s.circ_assoc (a.toR + b.toR), s.circ_self, s.circ_zero])

/-- Dual `IsTwoSidedBrace` instance on `(R, ∘, +)`. -/
instance instIsTwoSidedBrace : IsTwoSidedBrace s.WithDualBrace :=
  isTwoSidedBrace_of_mul_comm _root_.mul_comm

/-- Dual `IsFieldBrace (ZMod 2)` instance on `(R, ∘, +)`, showing that swapping addition and the
circle operation yields a two-sided $\mathbb{F}_2$-brace. -/
instance instIsFieldBrace : IsFieldBrace (ZMod 2) s.WithDualBrace where
  smul_mul δ a b := ext (by
    change δ • (a.toR + b.toR) = s.circ (a.toR + δ • b.toR) ((δ - 1) • a.toR)
    have hsub : δ - 1 = δ + 1 := by fin_cases δ <;> decide
    rw [hsub]; exact s.smul_add_dual δ a.toR b.toR)
end BinaryBiBraceStr.WithDualBrace

namespace BinaryBiBraceStr

/-- The group homomorphism $\lambda : (R, \circ) \to \mathrm{GL}(R)$, $y \mapsto \lambda_y$. -/
def lambdaHom (s : BinaryBiBraceStr R) : s.WithCirc →* (R ≃ₗ[ZMod 2] R) where
  toFun y := s.lambdaMap y.toR
  map_one' := by ext x; simp
  map_mul' y z := by
    change s.lambdaMap (s.circ y.toR z.toR) = s.lambdaMap y.toR * s.lambdaMap z.toR
    rw [s.circ_comm y.toR z.toR, lambdaMap_circ s z.toR y.toR]
    ext x; rfl

/-- Evaluation of `BinaryBiBraceStr.lambdaHom`. -/
@[simp, grind =] theorem lambdaHom_apply (s : BinaryBiBraceStr R) (y : s.WithCirc) :
    s.lambdaHom y = s.lambdaMap y.toR := rfl

/-- The socle of a binary bi-brace coincides with the annihilator of its binary alternating
algebra. -/
theorem socle_eq_annihilatorSubmodule (s : BinaryBiBraceStr R) :
    s.socle = (binaryBiBraceEquivBinaryAltAlg s).annihilatorSubmodule := by
  ext y; rw [s.mem_socle_iff_mul_eq_zero, BinaryAltAlgStr.mem_annihilatorSubmodule_iff]
  constructor
  · intro hy x; change s.mul y x = 0; rw [s.mul_comm]; exact hy x
  · intro hy x; rw [s.mul_comm]; exact hy x

/-- The set $\{y \in R \mid \tau_y \in T_+(R) \cap T_\circ(R)\}$ coincides with `s.socle`. -/
theorem setOf_tauPerm_mem_inf_eq_socle (s : BinaryBiBraceStr R) :
    {y : R | s.tauPerm y ∈ addTranslationGroup R ⊓ s.toDualNormEARS.subgroup} =
      (s.socle : Set R) := by
  ext y
  simp only [Set.mem_ofPred_eq, Subgroup.mem_inf, mem_addTranslationGroup_iff, SetLike.mem_coe,
    s.mem_socle_iff]; constructor
  · rintro ⟨⟨z, hz⟩, -⟩
    have hz_eq : z = y := by
      have h0 := congrArg (fun f : Equiv.Perm R ↦ f 0) hz; simpa using h0.symm
    subst hz_eq; intro x; exact congrArg (fun f : Equiv.Perm R ↦ f x) hz
  · intro hy; exact ⟨⟨y, by ext x; exact hy x⟩, ⟨y, rfl⟩⟩

/-- The kernel $\{y \in R \mid \lambda_y = \mathrm{id}\}$ coincides with the annihilator
$\mathrm{Ann}(R)$ of the associated binary alternating algebra. -/
theorem setOf_lambdaMap_eq_refl_eq_annihilator (s : BinaryBiBraceStr R) :
    {y : R | s.lambdaMap y = LinearEquiv.refl (ZMod 2) R} =
      ((binaryBiBraceEquivBinaryAltAlg s).annihilatorSubmodule : Set R) := by
  rw [setOf_lambdaMap_eq_refl_eq_socle s, s.socle_eq_annihilatorSubmodule]

end BinaryBiBraceStr
end LambdaKernelSocleAnnihilator
end Papers.arxiv_2404_09315
