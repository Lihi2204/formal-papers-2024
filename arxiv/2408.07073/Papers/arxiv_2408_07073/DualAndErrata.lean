module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_07073.CouniformProperties
public import Papers.arxiv_2408_07073.DualNumCounterexample
public import Papers.arxiv_2408_07073.Examples
public import Papers.arxiv_2408_07073.UniformDimension

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses and Errata Counterexamples

This module provides non-degenerate joint non-vacuity witnesses for the main theorems of
Sebastián Higuera and Armando Reyes, *Uniform and couniform dimensions of inverse polynomial
modules over skew Ore polynomials*, `arXiv:2408.07073` (`math.RA`), together with compiling Lean
counterexamples for the three source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2408.07073».jointWitness_quantumPlane_polyResidue`: joint non-vacuity witness on
  $K[X] \⧸ (X)$ over the quantum plane ($\sigma_q \neq \mathrm{id}$).
- `Papers.«arxiv-2408.07073».TruncPoly3Rat`, `truncPoly3Aut`, `truncPoly3Derivation`,
  `Papers.«arxiv-2408.07073».isRightPerfectRing_truncPoly3Rat`,
  `Papers.«arxiv-2408.07073».jointWitness_truncPoly3Rat_nonDegenerate`: joint non-vacuity witness
  over the right perfect truncated polynomial ring $\mathbb{Q}[\varepsilon]/(\varepsilon^3)$ with
  both $\sigma \neq \mathrm{id}$ and $\delta \neq 0$ ($\delta(R) \subseteq J(R)$).
- `Papers.«arxiv-2408.07073».erratum_associativity_counterexample`: counterexample to Definition 2.1
  (`\label{importantdefinition}`) without skew-derivation compatibility.
- `Papers.«arxiv-2408.07073».erratum_relacion3_exponent_counterexample`: counterexample to the
  exponent $-(k + k')$ in `\eqref{relacion3}`.
- `Papers.«arxiv-2408.07073».DualNumF2`, `isRightPerfectRing_dualNumF2`,
  `isBassModule_dualNumF2_inversePolyModule`, `dualNumF2_couniformDim_eq_two`,
  `erratum_lemma4_3_counterexample`, `erratum_remark4_4_counterexample`,
  `erratum_lemma4_6_counterexample`, `erratum_theorem4_7_counterexample`,
  `erratum_corollary4_8_counterexample`: finite counterexample over
  $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ refuting Lemma 4.3, Remark 4.4, Lemma 4.6,
  Theorem 4.7, and Corollary 4.8 when $\delta(R) \nsubseteq J(R)$, together with
  `erratum_lemma4_3_proof_step_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite Polynomial

universe u v

/-! ### 1. Joint Non-Vacuity Witnesses -/

private lemma skewOre_C_zero_aux {R : Type u} [Ring R] {σ : R ≃+* R}
    {δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom} :
    (SkewOrePoly.C (0 : R) : SkewOrePoly R σ δ) = 0 := by
  change (SkewOrePoly.monomial 0 (0 : R) : SkewOrePoly R σ δ) = 0
  exact SkewOrePoly.monomial_zero_right 0

private theorem isSimpleModule_of_nontrivial_le {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M]
    (h : ∀ N : Submodule Rᵐᵒᵖ M, N = ⊥ ∨ N = ⊤) :
    IsSimpleModule Rᵐᵒᵖ M where
  exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
  eq_bot_or_eq_top := h

private theorem rightUniformDim_eq_one_of_isSimpleModule {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M] [IsSimpleModule Rᵐᵒᵖ M] :
    rightUniformDim R M = 1 := by
  rw [← isUniformModule_iff_rightUniformDim_eq_one, isUniformModule_iff_inf_ne_bot]
  refine ⟨inferInstance, fun N₁ N₂ h₁ h₂ ↦ ?_⟩
  rcases eq_bot_or_eq_top N₁ with rfl | rfl
  · exact absurd rfl h₁
  · rcases eq_bot_or_eq_top N₂ with rfl | rfl
    · exact absurd rfl h₂
    · simp

private theorem couniformDim_eq_one_of_isSimpleModule {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Nontrivial M] [IsSimpleModule Rᵐᵒᵖ M] :
    couniformDim R M = 1 := by
  rw [← isHollowModule_iff_couniformDim_eq_one, isHollowModule_iff_sup_ne_top]
  refine ⟨inferInstance, fun N₁ N₂ h₁ h₂ ↦ ?_⟩
  rcases eq_bot_or_eq_top N₁ with rfl | rfl
  · rcases eq_bot_or_eq_top N₂ with rfl | rfl
    · simp
    · exact absurd rfl h₂
  · exact absurd rfl h₁

/-- Joint non-vacuity witness on `K[X]`: for any field `K` and `q : Kˣ` (`q ≠ 1`), the simple
residue module `M = K[X] ⧸ (X)` is nontrivial, completely `(quantumPlaneAut q, 0)`-compatible
with `quantumPlaneAut q ≠ id`, and satisfies `rudim(M[x^{-1}]_A) = rudim(M_{K[X]}) = 1`. -/
theorem jointWitness_quantumPlane_polyResidue {K : Type u} [Field K] (q : Kˣ) (hq : q ≠ 1) :
    let m := Ideal.span ({Polynomial.X} : Set K[X])
    let _ := SkewOrePoly.ringInstance (σ := quantumPlaneAut q)
      (δ := (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom))
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    let _ := InversePolyModule.moduleOpSkewOre (M := K[X] ⧸ m) (quantumPlaneAut q)
      (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom)
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    quantumPlaneAut q ≠ RingEquiv.refl K[X] ∧
      Nontrivial (K[X] ⧸ m) ∧
      IsCompletelyCompatible (quantumPlaneAut q)
        (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom) (K[X] ⧸ m) ∧
      rightUniformDim (SkewOrePoly K[X] (quantumPlaneAut q) 0)
        (InversePolyModule K[X] (K[X] ⧸ m)) = 1 := by
  let m := Ideal.span ({Polynomial.X} : Set K[X])
  let _ := SkewOrePoly.ringInstance (σ := quantumPlaneAut q)
    (δ := (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom))
    (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
  let _ := InversePolyModule.moduleOpSkewOre (M := K[X] ⧸ m) (quantumPlaneAut q)
    (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom)
    (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
  have hmem_iff : ∀ p : K[X], p ∈ m ↔ p.coeff 0 = 0 := by
    intro p
    rw [Ideal.mem_span_singleton]
    refine ⟨fun ⟨q, hq⟩ ↦ by simp [hq], fun h0 ↦ ?_⟩
    rw [p.as_sum_support]
    refine Finset.dvd_sum fun i hi ↦ ?_
    cases i with
    | zero => exact absurd h0 (Polynomial.mem_support_iff.mp hi)
    | succ j =>
      refine ⟨Polynomial.monomial j (p.coeff (j + 1)), ?_⟩
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
        Nat.add_comm 1 j]
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    have h1 : (1 : K[X]) ∈ m := by rw [htop]; trivial
    have h0 := (hmem_iff 1).mp h1
    simp at h0
  have hnt : Nontrivial (K[X] ⧸ m) := Submodule.Quotient.nontrivial_iff.mpr hm_ne_top
  have hsimple : IsSimpleModule K[X]ᵐᵒᵖ (K[X] ⧸ m) := by
    refine isSimpleModule_of_nontrivial_le fun L ↦ ?_
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective m x
      have hp_notMem : p ∉ m := fun hmem ↦ hx0 ((Submodule.Quotient.mk_eq_zero m).mpr hmem)
      have hp0 : p.coeff 0 ≠ 0 := mt (hmem_iff p).mpr hp_notMem
      have h1_mem : Submodule.Quotient.mk (p := m) (1 : K[X]) ∈ L := by
        have hsmul := L.smul_mem (op (Polynomial.C (p.coeff 0)⁻¹)) hxL
        have heq : op (Polynomial.C (p.coeff 0)⁻¹) • Submodule.Quotient.mk (p := m) p =
            Submodule.Quotient.mk (p := m) (1 : K[X]) := by
          change Submodule.Quotient.mk (p := m) (p * Polynomial.C (p.coeff 0)⁻¹) = _
          rw [Submodule.Quotient.eq, hmem_iff]
          simp [hp0]
        rwa [heq] at hsmul
      rw [eq_top_iff]
      intro y _
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective m y
      have hy := L.smul_mem (op r) h1_mem
      have heq2 : op r • Submodule.Quotient.mk (p := m) (1 : K[X]) =
          Submodule.Quotient.mk (p := m) r := by
        change Submodule.Quotient.mk (p := m) ((1 : K[X]) * r) = _
        simp
      rwa [heq2] at hy
  have hcompat_M : IsCompletelyCompatible (quantumPlaneAut q)
      (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom) (K[X] ⧸ m) := by
    refine IsCompletelyCompatible.of_isSimpleModule ⟨fun z p ↦ ?_, fun z _ _ ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective m z
      change Submodule.Quotient.mk (p := m) (s * p) = 0 ↔
        Submodule.Quotient.mk (p := m) (s * quantumPlaneAut q p) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, hmem_iff, hmem_iff]
      have hcoeff0 : (quantumPlaneAut q p).coeff 0 = p.coeff 0 := by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | monomial n a =>
          rw [quantumPlaneAut_monomial, coeff_monomial, coeff_monomial]
          cases n with
          | zero => simp
          | succ n => simp
      simp [Polynomial.mul_coeff_zero, hcoeff0]
    · change op ((0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom) _) • z = 0
      rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, op_zero, zero_smul]
  have hσ_ne : quantumPlaneAut q ≠ RingEquiv.refl K[X] := by
    intro heq
    have hX := congrArg (fun f : K[X] ≃+* K[X] ↦ (f Polynomial.X).coeff 1) heq
    simp only [quantumPlaneAut_X, coeff_C_mul, coeff_X_one, mul_one, RingEquiv.refl_apply] at hX
    exact hq (Units.ext hX)
  refine ⟨hσ_ne, hnt, hcompat_M, ?_⟩
  rw [rightUniformDim_inversePolyModule (quantumPlaneAut q) 0
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _) hcompat_M,
    rightUniformDim_eq_one_of_isSimpleModule]

/-- Truncated polynomial ring `ℚ[ε]/(ε³)` with elements `c0 + c1 ε + c2 ε²` (`ε³ = 0`). -/
@[ext]
structure TruncPoly3Rat where
  /-- Constant (`1`) coefficient. -/
  c0 : ℚ
  /-- Linear (`ε`) coefficient. -/
  c1 : ℚ
  /-- Quadratic (`ε²`) coefficient. -/
  c2 : ℚ

instance : CommRing TruncPoly3Rat where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
  neg x := ⟨-x.c0, -x.c1, -x.c2⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
  mul x y :=
    ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  zsmul z x := ⟨z • x.c0, z • x.c1, z • x.c2⟩
  natCast n := ⟨n, 0, 0⟩
  intCast z := ⟨z, 0, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change (Int.ofNat n.succ) • a.c0 = ((n : ℤ) • a.c0) + a.c0; simp [Nat.cast_succ, add_smul]
    · change (Int.ofNat n.succ) • a.c1 = ((n : ℤ) • a.c1) + a.c1; simp [Nat.cast_succ, add_smul]
    · change (Int.ofNat n.succ) • a.c2 = ((n : ℤ) • a.c2) + a.c2; simp [Nat.cast_succ, add_smul]
  zsmul_neg' n a := by
    ext
    · change Int.negSucc n • a.c0 = -(((n + 1 : ℕ) : ℤ) • a.c0); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.c1 = -(((n + 1 : ℕ) : ℤ) • a.c1); rw [negSucc_zsmul, natCast_zsmul]
    · change Int.negSucc n • a.c2 = -(((n + 1 : ℕ) : ℤ) • a.c2); rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext
    · change a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
    · change a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) +
          (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0); ring
  right_distrib a b c := by
    ext
    · change (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
    · change (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c1 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) +
          (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0); ring
  zero_mul a := by
    ext
    · change (0 : ℚ) * a.c0 = 0; ring
    · change (0 : ℚ) * a.c1 + (0 : ℚ) * a.c0 = 0; ring
    · change (0 : ℚ) * a.c2 + (0 : ℚ) * a.c1 + (0 : ℚ) * a.c0 = 0; ring
  mul_zero a := by
    ext
    · change a.c0 * (0 : ℚ) = 0; ring
    · change a.c0 * (0 : ℚ) + a.c1 * (0 : ℚ) = 0; ring
    · change a.c0 * (0 : ℚ) + a.c1 * (0 : ℚ) + a.c2 * (0 : ℚ) = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 +
          (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
          a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c2 * (b.c0 * c.c0); ring
  one_mul a := by
    ext
    · change (1 : ℚ) * a.c0 = a.c0; ring
    · change (1 : ℚ) * a.c1 + (0 : ℚ) * a.c0 = a.c1; ring
    · change (1 : ℚ) * a.c2 + (0 : ℚ) * a.c1 + (0 : ℚ) * a.c0 = a.c2; ring
  mul_one a := by
    ext
    · change a.c0 * (1 : ℚ) = a.c0; ring
    · change a.c0 * (0 : ℚ) + a.c1 * (1 : ℚ) = a.c1; ring
    · change a.c0 * (0 : ℚ) + a.c1 * (0 : ℚ) + a.c2 * (1 : ℚ) = a.c2; ring
  mul_comm a b := by
    ext
    · change a.c0 * b.c0 = b.c0 * a.c0; ring
    · change a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
    · change a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 =
        b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0; ring
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1; simp
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : ℚ) = -((n + 1 : ℕ) : ℚ); simp [Int.negSucc_eq]
    · change (0 : ℚ) = -(0 : ℚ); ring
    · change (0 : ℚ) = -(0 : ℚ); ring

instance : Nontrivial TruncPoly3Rat :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg TruncPoly3Rat.c0 h)⟩⟩

private lemma truncPoly3Rat_isUnit_iff (x : TruncPoly3Rat) : IsUnit x ↔ x.c0 ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ hc0 ↦ ?_, fun hc0 ↦ ?_⟩
  · have h1 : (u.1 * u.2).c0 = (1 : TruncPoly3Rat).c0 := congrArg TruncPoly3Rat.c0 u.val_inv
    change (u : TruncPoly3Rat).c0 * u.2.c0 = 1 at h1
    rw [hu, hc0, zero_mul] at h1
    exact zero_ne_one h1
  · refine ⟨⟨x, ⟨x.c0⁻¹, -x.c1 * (x.c0⁻¹) ^ 2,
        (x.c1 ^ 2 * x.c0⁻¹ - x.c2) * (x.c0⁻¹) ^ 2⟩, ?_, ?_⟩, rfl⟩
    · ext
      · change x.c0 * x.c0⁻¹ = 1; field_simp
      · change x.c0 * (-x.c1 * (x.c0⁻¹) ^ 2) + x.c1 * x.c0⁻¹ = 0; field_simp; ring
      · change x.c0 * ((x.c1 ^ 2 * x.c0⁻¹ - x.c2) * (x.c0⁻¹) ^ 2) +
            x.c1 * (-x.c1 * (x.c0⁻¹) ^ 2) + x.c2 * x.c0⁻¹ = 0
        field_simp; ring
    · ext
      · change x.c0⁻¹ * x.c0 = 1; field_simp
      · change x.c0⁻¹ * x.c1 + (-x.c1 * (x.c0⁻¹) ^ 2) * x.c0 = 0; field_simp; ring
      · change x.c0⁻¹ * x.c2 + (-x.c1 * (x.c0⁻¹) ^ 2) * x.c1 +
            ((x.c1 ^ 2 * x.c0⁻¹ - x.c2) * (x.c0⁻¹) ^ 2) * x.c0 = 0
        field_simp; ring

instance : IsLocalRing TruncPoly3Rat :=
  IsLocalRing.of_nonunits_add (by
    intro x y hx hy hxy
    rw [mem_nonunits_iff, truncPoly3Rat_isUnit_iff, not_not] at hx hy
    rw [truncPoly3Rat_isUnit_iff] at hxy
    apply hxy
    change x.c0 + y.c0 = 0
    rw [hx, hy, add_zero])

/-- Automorphism `σ(c0, c1, c2) = (c0, 2 c1, 4 c2)` on `TruncPoly3Rat`. -/
def truncPoly3Aut : TruncPoly3Rat ≃+* TruncPoly3Rat where
  toFun x := ⟨x.c0, 2 * x.c1, 4 * x.c2⟩
  invFun x := ⟨x.c0, (1 / 2 : ℚ) * x.c1, (1 / 4 : ℚ) * x.c2⟩
  left_inv x := by
    ext
    · rfl
    · change (1 / 2 : ℚ) * (2 * x.c1) = x.c1; ring
    · change (1 / 4 : ℚ) * (4 * x.c2) = x.c2; ring
  right_inv x := by
    ext
    · rfl
    · change 2 * ((1 / 2 : ℚ) * x.c1) = x.c1; ring
    · change 4 * ((1 / 4 : ℚ) * x.c2) = x.c2; ring
  map_mul' x y := by
    ext
    · change x.c0 * y.c0 = x.c0 * y.c0; rfl
    · change 2 * (x.c0 * y.c1 + x.c1 * y.c0) = x.c0 * (2 * y.c1) + (2 * x.c1) * y.c0; ring
    · change 4 * (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) =
        x.c0 * (4 * y.c2) + (2 * x.c1) * (2 * y.c1) + (4 * x.c2) * y.c0; ring
  map_add' x y := by
    ext
    · rfl
    · change 2 * (x.c1 + y.c1) = 2 * x.c1 + 2 * y.c1; ring
    · change 4 * (x.c2 + y.c2) = 4 * x.c2 + 4 * y.c2; ring

/-- Locally nilpotent `truncPoly3Aut`-derivation `δ(c0, c1, c2) = (0, 0, c1)` on `TruncPoly3Rat`
(`δ^[2] = 0`). -/
def truncPoly3Derivation :
    TauCeti.SigmaDerivation truncPoly3Aut.toRingHom.toIntAlgHom where
  toLinearMap :=
    { toFun := fun x ↦ ⟨0, 0, x.c1⟩
      map_add' := fun x y ↦ by
        ext
        · change (0 : ℚ) = 0 + 0; ring
        · change (0 : ℚ) = 0 + 0; ring
        · change x.c1 + y.c1 = x.c1 + y.c1; rfl
      map_smul' := fun z x ↦ by
        ext
        · change (0 : ℚ) = (z • (0 : ℚ)); simp
        · change (0 : ℚ) = (z • (0 : ℚ)); simp
        · change z • x.c1 = z • x.c1; rfl }
  leibniz' x y := by
    ext
    · change (0 : ℚ) = x.c0 * 0 + 0 * y.c0; ring
    · change (0 : ℚ) = (x.c0 * 0 + (2 * x.c1) * 0) + (0 * y.c1 + 0 * y.c0); ring
    · change x.c0 * y.c1 + x.c1 * y.c0 =
        (x.c0 * y.c1 + (2 * x.c1) * 0 + (4 * x.c2) * 0) +
          (0 * y.c2 + 0 * y.c1 + x.c1 * y.c0); ring
  map_one' := rfl

private lemma truncPoly3Derivation_apply (x : TruncPoly3Rat) :
    truncPoly3Derivation x = ⟨0, 0, x.c1⟩ := rfl

private lemma truncPoly3Rat_mem_jacobson_iff (x : TruncPoly3Rat) :
    x ∈ Ring.jacobson TruncPoly3Rat ↔ x.c0 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hc0
    have hu : IsUnit x := (truncPoly3Rat_isUnit_iff x).mpr hc0
    have h1 : (1 : TruncPoly3Rat) ∈ Ring.jacobson TruncPoly3Rat := by
      have hmem := (Ring.jacobson TruncPoly3Rat).mul_mem_left (↑hu.unit⁻¹ : TruncPoly3Rat) hx
      have heq1 : (↑hu.unit⁻¹ : TruncPoly3Rat) * x = 1 := by
        calc (↑hu.unit⁻¹ : TruncPoly3Rat) * x = ↑hu.unit⁻¹ * ↑hu.unit := by rw [hu.unit_spec]
          _ = 1 := Units.inv_mul hu.unit
      rwa [heq1] at hmem
    have hu0 := (Ring.mem_jacobson_iff.mp h1) (-1)
    rw [mul_neg_one, neg_add_cancel, truncPoly3Rat_isUnit_iff] at hu0
    exact hu0 rfl
  · rw [Ring.mem_jacobson_iff]
    intro y
    rw [truncPoly3Rat_isUnit_iff]
    change x.c0 * y.c0 + 1 ≠ 0
    rw [hx]
    norm_num

/-- The truncated polynomial ring `TruncPoly3Rat = ℚ[ε]/(ε³)` is right perfect. -/
theorem isRightPerfectRing_truncPoly3Rat : IsRightPerfectRing TruncPoly3Rat := by
  refine ⟨?_, ?_⟩
  · rw [IsSemisimpleRing, isSemisimpleModule_iff]
    refine ⟨fun I ↦ ?_⟩
    by_cases hI : I = ⊥
    · subst hI
      exact ⟨⊤, isCompl_bot_top⟩
    · have hItop : I = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hr_notMem : r ∉ Ring.jacobson TruncPoly3Rat :=
          fun hm_mem ↦ hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem)
        obtain ⟨u, rfl⟩ := (truncPoly3Rat_isUnit_iff r).mpr
          (mt (truncPoly3Rat_mem_jacobson_iff r).mpr hr_notMem)
        have h1 : Ideal.Quotient.mk (Ring.jacobson TruncPoly3Rat) (1 : TruncPoly3Rat) ∈ I := by
          have hsmul := I.smul_mem (↑u⁻¹ : TruncPoly3Rat) hxI
          change Ideal.Quotient.mk (Ring.jacobson TruncPoly3Rat)
            ((↑u⁻¹ : TruncPoly3Rat) * (↑u : TruncPoly3Rat)) ∈ I at hsmul
          rwa [Units.inv_mul] at hsmul
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hw := I.smul_mem w h1
        change Ideal.Quotient.mk (Ring.jacobson TruncPoly3Rat) (w * 1) ∈ I at hw
        rwa [mul_one] at hw
      subst hItop
      exact ⟨⊥, isCompl_top_bot⟩
  · intro a
    refine ⟨2, ?_⟩
    have ha0 : (a 0 : TruncPoly3Rat).c0 = 0 := (truncPoly3Rat_mem_jacobson_iff _).mp (a 0).2
    have ha1 : (a 1 : TruncPoly3Rat).c0 = 0 := (truncPoly3Rat_mem_jacobson_iff _).mp (a 1).2
    have ha2 : (a 2 : TruncPoly3Rat).c0 = 0 := (truncPoly3Rat_mem_jacobson_iff _).mp (a 2).2
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.sub_zero,
      Nat.reduceSub, Nat.sub_self, mul_one]
    ext
    · change (a 2 : TruncPoly3Rat).c0 * ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c0) = 0
      rw [ha2, zero_mul]
    · change (a 2 : TruncPoly3Rat).c0 *
          ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c1 +
            (a 1 : TruncPoly3Rat).c1 * (a 0 : TruncPoly3Rat).c0) +
        (a 2 : TruncPoly3Rat).c1 * ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c0) = 0
      rw [ha2, ha1, ha0]; ring
    · change (a 2 : TruncPoly3Rat).c0 *
          ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c2 +
            (a 1 : TruncPoly3Rat).c1 * (a 0 : TruncPoly3Rat).c1 +
            (a 1 : TruncPoly3Rat).c2 * (a 0 : TruncPoly3Rat).c0) +
        (a 2 : TruncPoly3Rat).c1 *
          ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c1 +
            (a 1 : TruncPoly3Rat).c1 * (a 0 : TruncPoly3Rat).c0) +
        (a 2 : TruncPoly3Rat).c2 * ((a 1 : TruncPoly3Rat).c0 * (a 0 : TruncPoly3Rat).c0) = 0
      rw [ha2, ha1, ha0]; ring

/-- Joint non-vacuity witness with BOTH `σ ≠ id` and `δ ≠ 0`: over `TruncPoly3Rat = ℚ[ε]/(ε³)`,
`truncPoly3Aut ≠ id`, `truncPoly3Derivation ≠ 0`, `IsLocallyNilpotent truncPoly3Derivation`,
`IsSkewOreCompatible truncPoly3Aut truncPoly3Derivation`, `TruncPoly3Rat` is right perfect with
`δ(R) ⊆ J(R)`, the non-simple module `R_R` satisfies `corank(R[x^{-1}]_A) = corank(R_R) = 1`, and
the residue field `M = TruncPoly3Rat ⧸ 𝔪` is a nontrivial completely `(σ, δ)`-compatible module
with `rudim(M[x^{-1}]_A) = rudim(M_R) = 1` and `corank(M[x^{-1}]_A) = corank(M_R) = 1`. -/
theorem jointWitness_truncPoly3Rat_nonDegenerate :
    let hδ : IsLocallyNilpotent truncPoly3Derivation :=
      fun x ↦ ⟨2, by decide, by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        change truncPoly3Derivation (truncPoly3Derivation x) = 0
        rw [truncPoly3Derivation_apply, truncPoly3Derivation_apply]
        rfl⟩
    let hcomp : IsSkewOreCompatible truncPoly3Aut truncPoly3Derivation :=
      isSkewOreCompatible_of_comm_skew truncPoly3Aut truncPoly3Derivation fun x y ↦ by
        ext
        · change (x.c0 - x.c0) * 0 = 0 * (y.c0 - y.c0); ring
        · change (x.c0 - x.c0) * 0 + (2 * x.c1 - x.c1) * 0 =
            0 * (2 * y.c1 - y.c1) + 0 * (y.c0 - y.c0); ring
        · change (x.c0 - x.c0) * y.c1 + (2 * x.c1 - x.c1) * 0 + (4 * x.c2 - x.c2) * 0 =
            0 * (4 * y.c2 - y.c2) + 0 * (2 * y.c1 - y.c1) + x.c1 * (y.c0 - y.c0); ring
    let M := TruncPoly3Rat ⧸ IsLocalRing.maximalIdeal TruncPoly3Rat
    let _ := SkewOrePoly.ringInstance hδ hcomp
    let _ := InversePolyModule.moduleOpSkewOre (M := M) truncPoly3Aut truncPoly3Derivation hδ hcomp
    let _ := InversePolyModule.moduleOpSkewOre (M := TruncPoly3Rat) truncPoly3Aut
      truncPoly3Derivation hδ hcomp
    truncPoly3Aut ≠ RingEquiv.refl TruncPoly3Rat ∧
      truncPoly3Derivation ≠ 0 ∧
      IsRightPerfectRing TruncPoly3Rat ∧
      (∀ r : TruncPoly3Rat, truncPoly3Derivation r ∈ Ring.jacobson TruncPoly3Rat) ∧
      Nontrivial M ∧
      IsCompletelyCompatible truncPoly3Aut truncPoly3Derivation M ∧
      rightUniformDim (SkewOrePoly TruncPoly3Rat truncPoly3Aut truncPoly3Derivation)
        (InversePolyModule TruncPoly3Rat M) = 1 ∧
      couniformDim (SkewOrePoly TruncPoly3Rat truncPoly3Aut truncPoly3Derivation)
        (InversePolyModule TruncPoly3Rat TruncPoly3Rat) = 1 ∧
      couniformDim TruncPoly3Rat M = 1 := by
  let hδ : IsLocallyNilpotent truncPoly3Derivation :=
    fun x ↦ ⟨2, by decide, by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      change truncPoly3Derivation (truncPoly3Derivation x) = 0
      rw [truncPoly3Derivation_apply, truncPoly3Derivation_apply]
      rfl⟩
  let hcomp : IsSkewOreCompatible truncPoly3Aut truncPoly3Derivation :=
    isSkewOreCompatible_of_comm_skew truncPoly3Aut truncPoly3Derivation fun x y ↦ by
      ext
      · change (x.c0 - x.c0) * 0 = 0 * (y.c0 - y.c0); ring
      · change (x.c0 - x.c0) * 0 + (2 * x.c1 - x.c1) * 0 =
          0 * (2 * y.c1 - y.c1) + 0 * (y.c0 - y.c0); ring
      · change (x.c0 - x.c0) * y.c1 + (2 * x.c1 - x.c1) * 0 + (4 * x.c2 - x.c2) * 0 =
          0 * (4 * y.c2 - y.c2) + 0 * (2 * y.c1 - y.c1) + x.c1 * (y.c0 - y.c0); ring
  let m := IsLocalRing.maximalIdeal TruncPoly3Rat
  let M := TruncPoly3Rat ⧸ m
  let _ := SkewOrePoly.ringInstance hδ hcomp
  let _ := InversePolyModule.moduleOpSkewOre (M := M) truncPoly3Aut truncPoly3Derivation hδ hcomp
  let _ := InversePolyModule.moduleOpSkewOre (M := TruncPoly3Rat) truncPoly3Aut
    truncPoly3Derivation hδ hcomp
  have hm_iff : ∀ x : TruncPoly3Rat, x ∈ m ↔ x.c0 = 0 := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, truncPoly3Rat_isUnit_iff, not_not]
  have hδm : ∀ x ∈ m, truncPoly3Derivation x ∈ m := by
    intro x _
    rw [hm_iff]
    rfl
  have hδJ : ∀ r : TruncPoly3Rat, truncPoly3Derivation r ∈ Ring.jacobson TruncPoly3Rat := fun r ↦
    (truncPoly3Rat_mem_jacobson_iff _).mpr rfl
  have hcompat_M : IsCompletelyCompatible truncPoly3Aut truncPoly3Derivation M :=
    isCompletelyCompatible_residueField truncPoly3Aut truncPoly3Derivation hδm
  have hnt : Nontrivial M :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top (inferInstance : m.IsMaximal))
  have hsimple : IsSimpleModule TruncPoly3Ratᵐᵒᵖ M := by
    refine isSimpleModule_of_nontrivial_le fun L ↦ ?_
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨z, hzL, hz0⟩ := (Submodule.ne_bot_iff L).mp hL
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective m z
      have hx_notMem : x ∉ m := fun hmem ↦ hz0 ((Submodule.Quotient.mk_eq_zero m).mpr hmem)
      obtain ⟨u, rfl⟩ := (truncPoly3Rat_isUnit_iff x).mpr (mt (hm_iff x).mpr hx_notMem)
      have h1 : Submodule.Quotient.mk (p := m) (1 : TruncPoly3Rat) ∈ L := by
        have hsmul := L.smul_mem (op (↑u⁻¹ : TruncPoly3Rat)) hzL
        have hmul :
            op (↑u⁻¹ : TruncPoly3Rat) • Submodule.Quotient.mk (p := m) (↑u : TruncPoly3Rat) =
              Submodule.Quotient.mk (p := m) (1 : TruncPoly3Rat) := by
          change
            Submodule.Quotient.mk (p := m) ((↑u : TruncPoly3Rat) * (↑u⁻¹ : TruncPoly3Rat)) = _
          simp
        rwa [hmul] at hsmul
      rw [eq_top_iff]
      intro y _
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective m y
      have hy := L.smul_mem (op w) h1
      have hmul2 : op w • Submodule.Quotient.mk (p := m) (1 : TruncPoly3Rat) =
          Submodule.Quotient.mk (p := m) w := by
        change Submodule.Quotient.mk (p := m) ((1 : TruncPoly3Rat) * w) = _
        simp
      rwa [hmul2] at hy
  have hhollow_R : IsHollowModule TruncPoly3Rat TruncPoly3Rat := by
    rw [isHollowModule_iff_sup_ne_top]
    refine ⟨inferInstance, fun N₁ N₂ hN₁ hN₂ hsup ↦ ?_⟩
    have hc0_zero : ∀ (L : Submodule TruncPoly3Ratᵐᵒᵖ TruncPoly3Rat), L ≠ ⊤ →
        ∀ x ∈ L, x.c0 = 0 := by
      intro L hL x hxL
      by_contra hc0
      obtain ⟨u, rfl⟩ := (truncPoly3Rat_isUnit_iff x).mpr hc0
      apply hL
      rw [eq_top_iff]
      intro y _
      have h1 : (1 : TruncPoly3Rat) ∈ L := by
        have hsmul := L.smul_mem (op (↑u⁻¹ : TruncPoly3Rat)) hxL
        simpa using hsmul
      simpa using L.smul_mem (op y) h1
    have h1_mem : (1 : TruncPoly3Rat) ∈ N₁ ⊔ N₂ := by rw [hsup]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Submodule.mem_sup.mp h1_mem
    have hc1 := congrArg TruncPoly3Rat.c0 hx12
    change x₁.c0 + x₂.c0 = 1 at hc1
    rw [hc0_zero N₁ hN₁ x₁ hx₁, hc0_zero N₂ hN₂ x₂ hx₂, add_zero] at hc1
    exact zero_ne_one hc1
  have hσ_ne : truncPoly3Aut ≠ RingEquiv.refl TruncPoly3Rat := by
    intro heq
    have hc1 := congrArg (fun f : TruncPoly3Rat ≃+* TruncPoly3Rat ↦ (f ⟨0, 1, 0⟩).c1) heq
    norm_num [truncPoly3Aut] at hc1
  have hδ_ne : truncPoly3Derivation ≠ 0 := by
    intro heq
    have hc2 := congrArg
      (fun f : TauCeti.SigmaDerivation truncPoly3Aut.toRingHom.toIntAlgHom ↦
        (f ⟨0, 1, 0⟩).c2) heq
    change (1 : ℚ) = 0 at hc2
    exact one_ne_zero hc2
  refine ⟨hσ_ne, hδ_ne, isRightPerfectRing_truncPoly3Rat, hδJ, hnt, hcompat_M, ?_, ?_, ?_⟩
  · rw [rightUniformDim_inversePolyModule truncPoly3Aut truncPoly3Derivation hδ hcomp hcompat_M,
      rightUniformDim_eq_one_of_isSimpleModule]
  · rw [couniformDim_inversePolyModule_of_isRightPerfect_delta_mem_jacobson truncPoly3Aut
      truncPoly3Derivation hδ hcomp hδJ isRightPerfectRing_truncPoly3Rat]
    exact isHollowModule_iff_couniformDim_eq_one.mp hhollow_R
  · exact couniformDim_eq_one_of_isSimpleModule

/-! ### 2. Compiling `README.md#formalization-notes` Counterexamples -/

/-- Subring of `2 × 2` upper-triangular matrices over `ℚ`. -/
def upperTri2Subring : Subring (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := { A | A 1 0 = 0 }
  mul_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    simp
  add_mem' {A B} hA hB := by
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    change (A + B) 1 0 = 0
    simp [hA, hB]
  zero_mem' := by
    change (0 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    simp
  neg_mem' {A} hA := by
    change A 1 0 = 0 at hA
    change (-A) 1 0 = 0
    simp [hA]

/-- Upper-triangular `2 × 2` matrix `[[a, b], [0, d]]` in `upperTri2Subring`. -/
def mkUT2 (a b d : ℚ) : upperTri2Subring :=
  ⟨Matrix.of ![![a, b], ![0, d]], rfl⟩

/-- Coordinate-swap ring automorphism `(A, B) ↦ (B, A)` on
`upperTri2Subring × upperTri2Subring`. -/
def ut2SwapAut :
    (upperTri2Subring × upperTri2Subring) ≃+* (upperTri2Subring × upperTri2Subring) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Inner `ut2SwapAut`-derivation `p ↦ ut2SwapAut p * u - u * p` with `u = (e₁₂, 0)`. -/
def ut2InnerSkewDeriv :
    TauCeti.SigmaDerivation ut2SwapAut.toRingHom.toIntAlgHom where
  toLinearMap :=
    { toFun := fun p ↦ ut2SwapAut p * (mkUT2 0 1 0, 0) - (mkUT2 0 1 0, 0) * p
      map_add' := fun p q ↦ by
        rw [map_add, add_mul, mul_add]
        abel
      map_smul' := fun z p ↦ by
        rw [RingHom.id_apply, map_zsmul, smul_mul_assoc, mul_smul_comm, smul_sub] }
  leibniz' p q := by
    change ut2SwapAut (p * q) * (mkUT2 0 1 0, 0) - (mkUT2 0 1 0, 0) * (p * q) =
      ut2SwapAut p * (ut2SwapAut q * (mkUT2 0 1 0, 0) - (mkUT2 0 1 0, 0) * q) +
        (ut2SwapAut p * (mkUT2 0 1 0, 0) - (mkUT2 0 1 0, 0) * p) * q
    rw [map_mul, mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
    abel
  map_one' := by
    dsimp [ut2SwapAut]
    simp

private lemma ut2InnerSkewDeriv_apply (p : upperTri2Subring × upperTri2Subring) :
    ut2InnerSkewDeriv p = ut2SwapAut p * (mkUT2 0 1 0, 0) - (mkUT2 0 1 0, 0) * p :=
  rfl

/-- Erratum 1 counterexample (`\label{importantdefinition}`): over the noncommutative ring
`upperTri2Subring × upperTri2Subring` of pairs of `2 × 2` upper-triangular matrices over `ℚ`, the
swap automorphism `σ(A, B) = (B, A)` and inner `σ`-derivation `δ(p) = σ(p) u - u p`
(`u = (e₁₂, 0)`) satisfy `IsLocallyNilpotent δ` (`δ^[2] = 0`), whereas `IsSkewOreCompatible σ δ`
fails and associativity `X * (C r * C s) = (X * C r) * C s` breaks in
`SkewOrePoly (upperTri2Subring × upperTri2Subring) σ δ`. -/
theorem erratum_associativity_counterexample :
    ∃ (hδ : IsLocallyNilpotent ut2InnerSkewDeriv),
      ¬ IsSkewOreCompatible ut2SwapAut ut2InnerSkewDeriv ∧
      ∃ r s : upperTri2Subring × upperTri2Subring,
        SkewOrePoly.mul hδ SkewOrePoly.X (SkewOrePoly.mul hδ (SkewOrePoly.C r) (SkewOrePoly.C s)) ≠
          SkewOrePoly.mul hδ
            (SkewOrePoly.mul hδ SkewOrePoly.X (SkewOrePoly.C r)) (SkewOrePoly.C s) := by
  have hδ2 : ∀ p : upperTri2Subring × upperTri2Subring, (ut2InnerSkewDeriv^[2]) p = 0 := by
    intro p
    rw [Function.iterate_succ_apply', Function.iterate_one, ut2InnerSkewDeriv_apply,
      ut2InnerSkewDeriv_apply]
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
    · suffices p.2.1 1 0 = 0 by
        simpa [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
      exact p.2.2
    · simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [ut2SwapAut, mkUT2]
    · simp [ut2SwapAut, mkUT2]
    · simp [ut2SwapAut, mkUT2]
    · simp [ut2SwapAut, mkUT2]
  let hδ : IsLocallyNilpotent ut2InnerSkewDeriv := fun p ↦ ⟨2, by decide, hδ2 p⟩
  refine ⟨hδ, ?_, ?_⟩
  · intro hcompat
    let r : upperTri2Subring × upperTri2Subring := (0, mkUT2 1 0 0)
    let s : upperTri2Subring × upperTri2Subring := (mkUT2 1 0 0, 0)
    have h := hcompat.delta_inv_leibniz r s
    have h00 := congrArg (fun p : upperTri2Subring × upperTri2Subring ↦ p.1.1 0 1) h
    simp only [invDelta_apply, ut2InnerSkewDeriv_apply] at h00
    simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two, r, s] at h00
  · refine ⟨(mkUT2 1 0 0, 0), (0, mkUT2 1 0 0), ?_⟩
    intro heq
    have hcoeff2 := congrArg
      (fun p : SkewOrePoly (upperTri2Subring × upperTri2Subring) ut2SwapAut ut2InnerSkewDeriv ↦
        (p.coeff 2).2.1 0 1) heq
    have hL :
        ((SkewOrePoly.mul hδ SkewOrePoly.X
          (SkewOrePoly.mul hδ (SkewOrePoly.C (mkUT2 1 0 0, 0))
            (SkewOrePoly.C (0, mkUT2 1 0 0)))).coeff 2).2.1 0 1 = 0 := by
      have hmulC :
          SkewOrePoly.mul hδ (SkewOrePoly.C (mkUT2 1 0 0, 0))
            (SkewOrePoly.C (0, mkUT2 1 0 0)) = 0 := by
        change SkewOrePoly.mul hδ
          (SkewOrePoly.monomial 0 (mkUT2 1 0 0, (0 : upperTri2Subring)))
          (SkewOrePoly.monomial 0 (0, mkUT2 1 0 0)) = 0
        rw [SkewOrePoly.monomial_mul, SkewOrePoly.mulXPow_zero, SkewOrePoly.lsmul_monomial]
        have hzero : ((mkUT2 1 0 0, (0 : upperTri2Subring)) * (0, mkUT2 1 0 0)) = 0 := by
          ext i j <;> fin_cases i <;> fin_cases j <;> simp [mkUT2]
        rw [hzero, SkewOrePoly.monomial_zero_right]
      rw [hmulC, SkewOrePoly.mul_zero_right]
      rfl
    have hR :
        ((SkewOrePoly.mul hδ
          (SkewOrePoly.mul hδ SkewOrePoly.X (SkewOrePoly.C (mkUT2 1 0 0, 0)))
          (SkewOrePoly.C (0, mkUT2 1 0 0))).coeff 2).2.1 0 1 = 1 := by
      have hd1 : ut2InnerSkewDeriv (mkUT2 1 0 0, (0 : upperTri2Subring)) = 0 := by
        rw [ut2InnerSkewDeriv_apply]
        ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
      have hd2 : ut2InnerSkewDeriv ((0 : upperTri2Subring), mkUT2 1 0 0) = (mkUT2 0 1 0, 0) := by
        rw [ut2InnerSkewDeriv_apply]
        ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
      have hd3 : ut2InnerSkewDeriv (mkUT2 0 1 0, (0 : upperTri2Subring)) = 0 := by
        rw [ut2InnerSkewDeriv_apply]
        ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [ut2SwapAut, mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
      have hXC1 :
          SkewOrePoly.mul hδ SkewOrePoly.X (SkewOrePoly.C (mkUT2 1 0 0, 0)) =
            SkewOrePoly.monomial 1 (0, mkUT2 1 0 0) := by
        change SkewOrePoly.mul hδ (SkewOrePoly.monomial 1 1) (SkewOrePoly.C (mkUT2 1 0 0, 0)) = _
        rw [SkewOrePoly.monomial_mul, SkewOrePoly.lsmul_one_left, SkewOrePoly.mulXPow_succ,
          SkewOrePoly.mulXPow_zero, SkewOrePoly.mulX_C_decomp, hd1, skewOre_C_zero_aux,
          SkewOrePoly.mulX_zero, SkewOrePoly.shiftX_zero, add_zero]
        rfl
      have hXC2 :
          SkewOrePoly.mulXPow hδ 1 (SkewOrePoly.C (0, mkUT2 1 0 0)) =
            SkewOrePoly.monomial 1 (mkUT2 1 0 0, 0) +
              SkewOrePoly.shiftX (SkewOrePoly.monomial 1 (0, mkUT2 0 1 0)) := by
        rw [SkewOrePoly.mulXPow_succ, SkewOrePoly.mulXPow_zero, SkewOrePoly.mulX_C_decomp, hd2,
          SkewOrePoly.mulX_C_decomp, hd3, skewOre_C_zero_aux, SkewOrePoly.mulX_zero,
          SkewOrePoly.shiftX_zero, add_zero]
        rfl
      rw [hXC1, SkewOrePoly.monomial_mul hδ 1 (0, mkUT2 1 0 0) (SkewOrePoly.C (0, mkUT2 1 0 0)),
        hXC2, SkewOrePoly.lsmul_add_right,
        SkewOrePoly.lsmul_monomial, SkewOrePoly.lsmul_shiftX, SkewOrePoly.lsmul_monomial,
        SkewOrePoly.coeff_add,
        SkewOrePoly.coeff_monomial_of_ne 1 ((0, mkUT2 1 0 0) * (mkUT2 1 0 0, 0))
          (by decide : 1 ≠ 2),
        SkewOrePoly.coeff_shiftX_succ, SkewOrePoly.coeff_monomial_self, zero_add]
      simp [mkUT2, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hL, hR] at hcoeff2
    exact zero_ne_one hcoeff2

/-- Erratum 2 counterexample (`\eqref{relacion3}`): in `ℚ[X][x^{-1}]` with `σ = id` and
`δ = d/dx`, at `k = 1`, `k' = 1`, `r = 1`, and `s = X`, the true product
`∑_{i=0}^1 r f_1^i(s) x^{-(i + k')} = -x^{-1} + X x^{-2}` differs from the source's formula
`∑_{i=0}^1 r f_1^i(s) x^{-(k + k')} = (X - 1) x^{-2}`. -/
theorem erratum_relacion3_exponent_counterexample :
    (∑ i ∈ Finset.range (1 + 1),
      (InversePolyModule.monomial (i + 1)
        (1 * wordSum (RingEquiv.refl ℚ[X]) (jordanPlaneDerivation ℚ) 1 i Polynomial.X) :
        InversePolyModule ℚ[X] ℚ[X])) ≠
    (∑ i ∈ Finset.range (1 + 1),
      (InversePolyModule.monomial (1 + 1)
        (1 * wordSum (RingEquiv.refl ℚ[X]) (jordanPlaneDerivation ℚ) 1 i Polynomial.X) :
        InversePolyModule ℚ[X] ℚ[X])) := by
  intro heq
  have h1 := congrArg (fun f : InversePolyModule ℚ[X] ℚ[X] ↦ (f.coeff 1).coeff 0) heq
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one, InversePolyModule.coeff_add, InversePolyModule.coeff_add,
    InversePolyModule.coeff_monomial_self,
    InversePolyModule.coeff_monomial_of_ne 2 _ (by decide : 2 ≠ 1),
    InversePolyModule.coeff_monomial_of_ne 2 _ (by decide : 2 ≠ 1)] at h1
  simp only [add_zero, one_mul, wordSum_zero_col, Function.iterate_one, invDelta_apply,
    jordanPlaneDerivation_apply, coeff_neg, coeff_zero] at h1
  simp at h1

/-- Erratum 3 counterexample (Lemma 4.3, `\label{AnninLemma2.8}`): over `R = ZMod 2` (`σ = id`,
`δ = 0`), `M = ZMod 2 × ZMod 2`, `N = span {(0, 1)}`, and
`P_R = { f : M[x^{-1}]_R | (f.coeff 0).1 + (f.coeff 1).2 = 0 }`, `P_R` is a maximal `R`-submodule
of `M[x^{-1}]_R` with `P_R ⊔ N[x^{-1}]_R = ⊤`, yet for `k = 0`, `⟨P_0⟩ = N` satisfies
`⟨P_0⟩ ⊔ N = N ≠ ⊤`. -/
theorem erratum_lemma4_3_proof_step_counterexample :
    let σ := RingEquiv.refl (ZMod 2)
    let δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom := 0
    let hcomp := isSkewOreCompatible_of_delta_eq_zero σ
    let _ := InversePolyModule.moduleOpR (M := ZMod 2 × ZMod 2) σ δ hcomp
    let N : Submodule (ZMod 2)ᵐᵒᵖ (ZMod 2 × ZMod 2) :=
      Submodule.span (ZMod 2)ᵐᵒᵖ {((0 : ZMod 2), (1 : ZMod 2))}
    ∃ P : Submodule (ZMod 2)ᵐᵒᵖ (InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)),
      N ≠ ⊤ ∧
      IsCoatom P ∧
      P ⊔ InversePolyModule.inversePolySubmoduleR σ δ hcomp N = ⊤ ∧
      let P₀ : Set (ZMod 2 × ZMod 2) :=
        { m | (InversePolyModule.monomial 0 m : InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) ∈ P }
      Submodule.span (ZMod 2)ᵐᵒᵖ P₀ ⊔ N ≠ ⊤ := by
  let σ := RingEquiv.refl (ZMod 2)
  let δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom := 0
  let hcomp := isSkewOreCompatible_of_delta_eq_zero σ
  let _ := InversePolyModule.moduleOpR (M := ZMod 2 × ZMod 2) σ δ hcomp
  let N : Submodule (ZMod 2)ᵐᵒᵖ (ZMod 2 × ZMod 2) :=
    Submodule.span (ZMod 2)ᵐᵒᵖ {((0 : ZMod 2), (1 : ZMod 2))}
  have hN_iff : ∀ m : ZMod 2 × ZMod 2, m ∈ N ↔ m.1 = 0 := by
    intro m
    rw [Submodule.mem_span_singleton]
    refine ⟨?_, fun hm1 ↦ ⟨op m.2, Prod.ext (by simp [hm1]) (by simp)⟩⟩
    rintro ⟨r, rfl⟩
    simp
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ N := by rw [htop]; trivial
    exact one_ne_zero ((hN_iff (1, 0)).mp hmem)
  let φ : InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2) →+ ZMod 2 :=
    { toFun := fun f ↦ (f.coeff 0).1 + (f.coeff 1).2
      map_zero' := by simp
      map_add' := fun f g ↦ by
        simp only [InversePolyModule.coeff_add, Prod.fst_add, Prod.snd_add]
        ring }
  have hw0 : ∀ (a b : ℕ) (r : ZMod 2), b < a → wordSum σ δ a b r = 0 := by
    intro a
    induction a with
    | zero => intro b _ hb; omega
    | succ a iha =>
      intro b r hb
      cases b with
      | zero =>
        simp only [wordSum_succ_zero]
        change -(0 : ZMod 2 → ZMod 2) (σ.symm (wordSum σ δ a 0 r)) = 0
        simp
      | succ b =>
        rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.comp_apply, iha b r (by omega), map_zero, zero_add]
        simp only [invDelta_apply]
        change -(0 : ZMod 2 → ZMod 2) (σ.symm (wordSum σ δ a (b + 1) r)) = 0
        simp
  have hφ_smul : ∀ (r : (ZMod 2)ᵐᵒᵖ) (f : InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)),
      φ (r • f) = unop r * φ f := by
    intro r f
    change φ (InversePolyModule.rsmulR σ δ f (unop r)) = unop r * φ f
    rw [← InversePolyModule.sum_monomial_eq f]
    induction f.toFinsupp.support using Finset.induction_on with
    | empty => simp [φ, InversePolyModule.rsmulR_zero_left]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, InversePolyModule.add_rsmulR, φ.map_add, φ.map_add, mul_add, ih]
      congr 1
      have hmon_smul :
          InversePolyModule.rsmulR σ δ
              (InversePolyModule.monomial (R := ZMod 2) k (f.coeff k)) (unop r) =
            InversePolyModule.monomial (R := ZMod 2) k (rsmul (f.coeff k) (unop r)) := by
        rw [InversePolyModule.monomial_rsmulR, Finset.sum_range_succ,
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hw0 k i (unop r) (Finset.mem_range.mp hi), rsmul_zero,
              InversePolyModule.monomial_zero_right],
          zero_add, wordSum_diag]
        simp [σ]
      rw [hmon_smul]
      rcases k with _ | _ | k
      · simp [φ, InversePolyModule.coeff_monomial_of_ne 0 _ (by decide : 0 ≠ 1)]
      · simp [φ, InversePolyModule.coeff_monomial_of_ne 1 _ (by decide : 1 ≠ 0)]
      · simp [φ, InversePolyModule.coeff_monomial_of_ne (k + 2) _ (by omega : k + 2 ≠ 0),
          InversePolyModule.coeff_monomial_of_ne (k + 2) _ (by omega : k + 2 ≠ 1)]
  let P : Submodule (ZMod 2)ᵐᵒᵖ (InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) :=
    { carrier := { f | φ f = 0 }
      zero_mem' := φ.map_zero
      add_mem' := fun {f g} hf hg ↦ by
        change φ (f + g) = 0
        rw [φ.map_add, hf, hg, add_zero]
      smul_mem' := fun r {f} hf ↦ by
        change φ (r • f) = 0
        rw [hφ_smul, hf, mul_zero] }
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hP_coat : IsCoatom P := by
    refine ⟨fun htop ↦ ?_, fun K hlt ↦ ?_⟩
    · have hmem : (InversePolyModule.monomial 0 ((1 : ZMod 2), (0 : ZMod 2)) :
          InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) ∈ P := by
        rw [htop]; trivial
      change φ (InversePolyModule.monomial 0 ((1 : ZMod 2), (0 : ZMod 2))) = 0 at hmem
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, InversePolyModule.coeff_monomial_self,
        InversePolyModule.coeff_monomial_of_ne _ _ (by decide : 0 ≠ 1)] at hmem
      exact one_ne_zero hmem
    · obtain ⟨g, hgK, hgP⟩ := IsConcreteLE.exists_of_lt hlt
      have hφg : φ g = 1 := (hZ2 (φ g)).resolve_left hgP
      rw [eq_top_iff]
      intro f _
      rcases hZ2 (φ f) with hφf0 | hφf1
      · exact hlt.le hφf0
      · have hdiff : f - g ∈ P := by
          change φ (f - g) = 0
          rw [map_sub, hφf1, hφg, sub_self]
        rw [← sub_add_cancel f g]
        exact K.add_mem (hlt.le hdiff) hgK
  have hsup_top : P ⊔ InversePolyModule.inversePolySubmoduleR σ δ hcomp N = ⊤ := by
    refine hP_coat.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ ?_)
    have hmon : (InversePolyModule.monomial 1 ((0 : ZMod 2), (1 : ZMod 2)) :
        InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) ∈
        InversePolyModule.inversePolySubmoduleR σ δ hcomp N := by
      intro i
      by_cases hi : 1 = i
      · subst hi
        rw [InversePolyModule.coeff_monomial_self]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [InversePolyModule.coeff_monomial_of_ne 1 _ hi]
        exact N.zero_mem
    have hmemP : (InversePolyModule.monomial 1 ((0 : ZMod 2), (1 : ZMod 2)) :
        InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) ∈ P := by
      rw [heq]
      exact Submodule.mem_sup_right hmon
    change φ (InversePolyModule.monomial 1 ((0 : ZMod 2), (1 : ZMod 2))) = 0 at hmemP
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, InversePolyModule.coeff_monomial_self,
      InversePolyModule.coeff_monomial_of_ne _ _ (by decide : 1 ≠ 0)] at hmemP
    exact one_ne_zero hmemP
  refine ⟨P, hN_ne_top, hP_coat, hsup_top, ?_⟩
  dsimp only
  let P₀ : Set (ZMod 2 × ZMod 2) :=
    { m | (InversePolyModule.monomial 0 m : InversePolyModule (ZMod 2) (ZMod 2 × ZMod 2)) ∈ P }
  have hP₀_eq : Submodule.span (ZMod 2)ᵐᵒᵖ P₀ = N := by
    refine le_antisymm (Submodule.span_le.mpr fun m hm ↦ ?_) (Submodule.span_le.mpr ?_)
    · change φ (InversePolyModule.monomial 0 m) = 0 at hm
      change m ∈ N
      rw [hN_iff]
      simpa [φ, InversePolyModule.coeff_monomial_self,
        InversePolyModule.coeff_monomial_of_ne] using hm
    · intro m hm
      rw [Set.mem_singleton_iff] at hm
      subst hm
      refine Submodule.subset_span ?_
      change φ (InversePolyModule.monomial 0 ((0 : ZMod 2), (1 : ZMod 2))) = 0
      simp [φ]
  rw [hP₀_eq, sup_idem]
  exact hN_ne_top

/-! ### 3. Erratum 3 Counterexamples Refuting Section 4 for `δ ≠ 0` (`𝔽₂[ε]/(ε²)`) -/

/-- Counterexample refuting Lemma 4.3 (`\label{AnninLemma2.8}`, `main.tex:288-290`) as stated for
$\delta \neq 0$: on $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$, $M = R_R$, and
$N = \varepsilon R$, $M[x^{-1}]_R$ is right Bass and $N_R \subseteq_s M_R$, yet
$N[x^{-1}]_A \nsubseteq_s M[x^{-1}]_A$. -/
theorem erratum_lemma4_3_counterexample :
    ¬ ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
        (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
        (N : Submodule Rᵐᵒᵖ M),
        (let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
         IsBassModule R (InversePolyModule R M)) →
        (let _ := SkewOrePoly.ringInstance hδ hcompat
         let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
         TauCeti.IsSuperfluous N ↔
           TauCeti.IsSuperfluous
             (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N)) := by
  intro hall
  have hiff := hall DualNumF2 DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv
    isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv dualNumF2MaxIdeal
    isBassModule_dualNumF2_inversePolyModule
  exact not_isSuperfluous_dualNumF2MaxIdeal_lift (hiff.mp isSuperfluous_dualNumF2MaxIdeal)

/-- Counterexample refuting Remark 4.4 (`\label{Remarkguapo}`, `main.tex:297-299`) as stated for
$\delta \neq 0$: $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ is right perfect and
$N = \varepsilon R \subseteq_s R_R$, yet $N[x^{-1}]_A \nsubseteq_s R[x^{-1}]_A$. -/
theorem erratum_remark4_4_counterexample :
    ¬ ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
        (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
        (N : Submodule Rᵐᵒᵖ M),
        IsRightPerfectRing R →
        (let _ := SkewOrePoly.ringInstance hδ hcompat
         let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
         TauCeti.IsSuperfluous N ↔
           TauCeti.IsSuperfluous
             (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N)) := by
  intro hall
  have hiff := hall DualNumF2 DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv
    isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv dualNumF2MaxIdeal
    isRightPerfectRing_dualNumF2
  exact not_isSuperfluous_dualNumF2MaxIdeal_lift (hiff.mp isSuperfluous_dualNumF2MaxIdeal)

/-- Counterexample refuting Lemma 4.6 (`\label{AnninLemma2.9}`, `main.tex:311-313`) as stated for
$\delta \neq 0$: on $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ and $M = R_R$, $M[x^{-1}]_R$
is right Bass and $M_R$ is hollow, yet $M[x^{-1}]_A$ is not hollow. -/
theorem erratum_lemma4_6_counterexample :
    ¬ ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
        (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ),
        (let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
         IsBassModule R (InversePolyModule R M)) →
        (let _ := SkewOrePoly.ringInstance hδ hcompat
         let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
         IsHollowModule R M ↔
           IsHollowModule (SkewOrePoly R σ δ) (InversePolyModule R M)) := by
  intro hall
  have hiff := hall DualNumF2 DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv
    isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    isBassModule_dualNumF2_inversePolyModule
  let _ := SkewOrePoly.ringInstance isLocallyNilpotent_dualNumF2Deriv
    isSkewOreCompatible_dualNumF2Deriv
  let _ := InversePolyModule.moduleOpSkewOre (M := DualNumF2) (RingEquiv.refl DualNumF2)
    dualNumF2Deriv isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
  have hc1 : couniformDim (SkewOrePoly DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv)
      (InversePolyModule DualNumF2 DualNumF2) = 1 :=
    isHollowModule_iff_couniformDim_eq_one.mp (hiff.mp isHollowModule_dualNumF2)
  rw [dualNumF2_couniformDim_eq_two.2] at hc1
  exact absurd hc1 (by decide)

/-- Counterexample refuting Theorem 4.7 (`\label{Annintheorem2.10}`, `main.tex:322-327`) as stated
for $\delta \neq 0$: on $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ and $M = R_R$,
$M[x^{-1}]_R$ is right Bass, yet ${\rm corank}(M[x^{-1}]_A) = 2 \neq 1 = {\rm corank}(M_R)$. -/
theorem erratum_theorem4_7_counterexample :
    ¬ ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
        (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ),
        (let _ := InversePolyModule.moduleOpR (M := M) σ δ hcompat
         IsBassModule R (InversePolyModule R M)) →
        (let _ := SkewOrePoly.ringInstance hδ hcompat
         let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
         couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M) := by
  intro hall
  have heq := hall DualNumF2 DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv
    isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    isBassModule_dualNumF2_inversePolyModule
  dsimp only at heq
  rw [dualNumF2_couniformDim_eq_two.1, dualNumF2_couniformDim_eq_two.2] at heq
  exact absurd heq (by decide)

/-- Counterexample refuting Corollary 4.8 (`\label{SkewOreTheorem2.10}`, `main.tex:344-348`) as
stated for $\delta \neq 0$: $R = \mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ is right perfect, yet
${\rm corank}(R[x^{-1}]_A) = 2 \neq 1 = {\rm corank}(R_R)$. -/
theorem erratum_corollary4_8_counterexample :
    ¬ ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M]
        (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
        (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ),
        IsRightPerfectRing R →
        (let _ := SkewOrePoly.ringInstance hδ hcompat
         let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
         couniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = couniformDim R M) := by
  intro hall
  have heq := hall DualNumF2 DualNumF2 (RingEquiv.refl DualNumF2) dualNumF2Deriv
    isLocallyNilpotent_dualNumF2Deriv isSkewOreCompatible_dualNumF2Deriv
    isRightPerfectRing_dualNumF2
  dsimp only at heq
  rw [dualNumF2_couniformDim_eq_two.1, dualNumF2_couniformDim_eq_two.2] at heq
  exact absurd heq (by decide)

end Papers.arxiv_2408_07073
