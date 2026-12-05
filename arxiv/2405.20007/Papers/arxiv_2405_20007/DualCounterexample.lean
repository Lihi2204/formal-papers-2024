module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.SymmetricReps

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining

/-!
# Erratum Counterexample: Non-Self-Duality of $V_r(k)$ for $r \ge p$ (Section 3.2, line 445)

In Section 3.2 (proof of Proposition at line 420, line 445) of Shubhanshi Gupta, *"On the
restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`), the author states
without restriction on $r$ that $V_r(k)^* \cong V_r(-r-k)$. While true for $0 \le r < p$ (and
for the dual of symmetric powers when binomial coefficients $\binom{r}{i}$ are invertible), it
fails whenever $r \ge p$ in characteristic $p$ (as $V_r$ has a proper submodule isomorphic to the
Frobenius twist $V_1^{(1)}$ while $V_r^*$ has a corresponding quotient instead).

This module formalizes an explicit counterexample at $p = 3$, $r = 3$, $k = 0$:

* `not_nonempty_equiv_dual_symDetRep_three_zero_resGL`:
  $V_3(0)^* \not\cong V_3(-3)$ as representations of $G_3 = \mathrm{GL}_2(\mathbb{F}_3)$ over
  every field $k$ of characteristic $3$.
* `not_nonempty_equiv_dual_symDetRep_three_zero_GL`:
  $V_3(0)^* \not\cong V_3(-3)$ as representations of $\mathrm{GL}_2(k)$ over every field $k$ of
  characteristic $3$.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section DualCounterexample

private def diagGLThree (a d : (ZMod 3)ˣ) : GL (Fin 2) (ZMod 3) := TauCeti.diagGL ![a, d]

private def upperUniGLThree : GL (Fin 2) (ZMod 3) :=
  Matrix.GeneralLinearGroup.mk' (Matrix.of ![![1, 1], ![0, 1]])
    (by
      have hd : (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
        rw [Matrix.det_fin_two]; decide
      rw [hd]; exact invertibleOne)

private theorem polySymDetRep_three_sub_apply (k : Type) [Field k] [CharP k 3]
    [Algebra (ZMod 3) k] (g : GL (Fin 2) (ZMod 3)) (j : Fin 2) :
    polySymDetRep k 3 (-3) (resGLHom 3 k g)
        (polyMonomial k 3 (if j = 0 then 0 else ⟨3, by decide⟩)) =
      ((detPowChar k (-3) (resGLHom 3 k g) : kˣ) : k) •
        ((resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) 0 j • polyMonomial k 3 0 +
          (resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) 1 j • polyMonomial k 3 ⟨3, by decide⟩) := by
  have hz3 : ∀ x : ZMod 3, x ^ 3 = x := by decide
  have hm : ∀ (i j : Fin 2),
      ((resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) i j) ^ 3 =
        (resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) i j := fun i j ↦ by
    rw [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply]
    change (algebraMap (ZMod 3) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j)) ^ 3 =
      algebraMap (ZMod 3) k ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j)
    rw [← map_pow, hz3]
  apply Subtype.ext
  rw [coe_polySymDetRep_apply, Submodule.coe_smul]
  congr 1
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, coe_polyMonomial, coe_polyMonomial]
  have hp0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (3 - (0 : Fin 4).1) *
      MvPolynomial.X 1 ^ (0 : Fin 4).1 = MvPolynomial.X 0 ^ 3 := by
    simp
  have hp3 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (3 - (⟨3, by decide⟩ : Fin 4).1) *
      MvPolynomial.X 1 ^ (⟨3, by decide⟩ : Fin 4).1 = MvPolynomial.X 1 ^ 3 := by
    simp
  rw [coe_polyMonomial, hp0, hp3]
  split_ifs with hj
  · rw [hj, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, map_pow, polyActionAlgHom_X,
      Fin.sum_univ_two, add_pow_char]
    simp only [smul_pow, hm 0 0, hm 1 0]
  · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
    have h3val : ((⟨3, by decide⟩ : Fin 4) : ℕ) = 3 := rfl
    rw [hj1, h3val, Nat.sub_self, pow_zero, one_mul, map_pow, polyActionAlgHom_X,
      Fin.sum_univ_two, add_pow_char]
    simp only [smul_pow, hm 0 1, hm 1 1]

/-- **Erratum Counterexample ($G_3$-form, Section 3.2 line 445).**
For $p = 3$, $r = 3$, $k = 0$, the isomorphism $V_r(k)^* \cong V_r(-r-k)$ claimed in Section 3.2
(line 445) fails: $V_3(0)^* \not\cong V_3(-3)$ as representations of
$G_3 = \mathrm{GL}_2(\mathbb{F}_3)$ over any field of characteristic $3$. -/
theorem not_nonempty_equiv_dual_symDetRep_three_zero_resGL (k : Type) [Field k] [CharP k 3]
    [Algebra (ZMod 3) k] :
    IsEmpty
      (Representation.Equiv
        (Representation.dual ((symDetRep k 3 0).comp (resGLHom 3 k)))
        ((symDetRep k 3 (-3)).comp (resGLHom 3 k))) := by
  refine ⟨fun e ↦ ?_⟩
  let ρ0 : Representation k (GL (Fin 2) (ZMod 3)) (Sym[k]^3 (Fin 2 → k)) :=
    (symDetRep k 3 0).comp (resGLHom 3 k)
  let ρ3 : Representation k (GL (Fin 2) (ZMod 3)) (Sym[k]^3 (Fin 2 → k)) :=
    (symDetRep k 3 (-3)).comp (resGLHom 3 k)
  let π0 : Representation k (GL (Fin 2) (ZMod 3))
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 3) :=
    (polySymDetRep k 3 0).comp (resGLHom 3 k)
  let π1 : Representation k (GL (Fin 2) (ZMod 3))
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) :=
    (polySymDetRep k 1 (-3)).comp (resGLHom 3 k)
  let π3 : Representation k (GL (Fin 2) (ZMod 3))
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 3) :=
    (polySymDetRep k 3 (-3)).comp (resGLHom 3 k)
  let ePoly3 : Representation.Equiv ρ3 π3 := ((symDetEquivPoly k 3 (-3)).res (resGLHom 3 k))
  let eDual0 : Representation.Equiv ρ0.dual π0.dual :=
    ((symDetEquivPoly k 3 0).res (resGLHom 3 k)).dual
  let E : Representation.Equiv π0.dual π3 := eDual0.symm.trans (e.trans ePoly3)
  let ιMap : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) →ₗ[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 3) :=
    (polyMonomialBasis k 1).constr k fun j ↦
      polyMonomial k 3 (if j = 0 then 0 else ⟨3, by decide⟩)
  let ι : Representation.IntertwiningMap π1 π3 :=
    { toLinearMap := ιMap
      isIntertwining' := fun g ↦ (polyMonomialBasis k 1).ext fun j ↦ by
        have hg_act : polySymDetRep k 1 (-3) (resGLHom 3 k g) (polyMonomial k 1 j) =
            ((detPowChar k (-3) (resGLHom 3 k g) : kˣ) : k) •
              ((resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) 0 j • polyMonomial k 1 0 +
                (resGLHom 3 k g : Matrix (Fin 2) (Fin 2) k) 1 j • polyMonomial k 1 1) := by
          apply Subtype.ext
          rw [coe_polySymDetRep_apply, Submodule.coe_smul]
          congr 1
          rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, coe_polyMonomial,
            coe_polyMonomial]
          fin_cases j <;>
            simp [coe_polyMonomial, polyActionAlgHom_X, Fin.sum_univ_two, Algebra.smul_def]
        have hι_j : ιMap (polyMonomial k 1 j) =
            polyMonomial k 3 (if j = 0 then 0 else ⟨3, by decide⟩) := by
          dsimp only [ιMap]
          rw [← polyMonomialBasis_apply k 1 j, Module.Basis.constr_basis]
        have hι0 : ιMap (polyMonomial k 1 0) = polyMonomial k 3 0 := by
          dsimp only [ιMap]
          rw [← polyMonomialBasis_apply k 1 0, Module.Basis.constr_basis]; rfl
        have hι1 : ιMap (polyMonomial k 1 1) = polyMonomial k 3 ⟨3, by decide⟩ := by
          dsimp only [ιMap]
          rw [← polyMonomialBasis_apply k 1 1, Module.Basis.constr_basis]
          have h10 : ((1 : Fin 2) = 0) = False := by decide
          simp [h10]
        change ιMap (polySymDetRep k 1 (-3) (resGLHom 3 k g) (polyMonomialBasis k 1 j)) =
          polySymDetRep k 3 (-3) (resGLHom 3 k g) (ιMap (polyMonomialBasis k 1 j))
        rw [polyMonomialBasis_apply, hg_act, map_smul, map_add, map_smul, map_smul, hι0, hι1,
          hι_j, polySymDetRep_three_sub_apply] }
  let J : Representation.IntertwiningMap π1 π0.dual :=
    E.symm.toIntertwiningMap.comp ι
  let B : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1) →ₗ[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 3) →ₗ[k] k :=
    { toFun := fun u ↦ J u
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun c u ↦ by ext v; simp [map_smul] }
  have hB_inv : ∀ (g : GL (Fin 2) (ZMod 3)) u v,
      B (polySymDetRep k 1 (-3) (resGLHom 3 k g) u)
          (polySymDetRep k 3 0 (resGLHom 3 k g) v) = B u v := fun g u v ↦ by
    have h1 : J (polySymDetRep k 1 (-3) (resGLHom 3 k g) u) = π0.dual g (J u) :=
      Representation.IntertwiningMap.isIntertwining _ _ J g u
    have h2 := LinearMap.congr_fun h1 (polySymDetRep k 3 0 (resGLHom 3 k g) v)
    dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h2]
    change (J u) ((polySymDetRep k 3 0 (resGLHom 3 k g⁻¹))
      (polySymDetRep k 3 0 (resGLHom 3 k g) v)) = (J u) v
    have hmul : polySymDetRep k 3 0 (resGLHom 3 k g⁻¹)
        (polySymDetRep k 3 0 (resGLHom 3 k g) v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        one_apply_eq_self]
    rw [hmul]
  let X1 := polyMonomial k 1 0
  let Y1 := polyMonomial k 1 1
  let e0 := polyMonomial k 3 0
  let e1 := polyMonomial k 3 1
  let e2 := polyMonomial k 3 2
  let e3 := polyMonomial k 3 3
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  have hu2_val : ((u2 : ZMod 3)) ^ (-3 : ℤ) = (2 : ZMod 3) := by
    have hinv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_left (by decide)
    have hpow : (2 : ZMod 3) ^ (3 : ℕ) = 2 := by decide
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast]
    change ((2 : ZMod 3) ^ 3)⁻¹ = (2 : ZMod 3)
    rw [hpow, hinv]
  have hu2_cast : (algebraMap (ZMod 3) k) (2 : ZMod 3) = (2 : k) := by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by decide, map_natCast]
    norm_num
  have hdet_diag : ((detPowChar k (-3) (resGLHom 3 k (diagGLThree u2 1)) : kˣ) : k) = 2 := by
    simp only [diagGLThree, detPowChar_apply, resGLHom_apply, Matrix.GeneralLinearGroup.map_det,
      TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val, ← map_zpow]
    rw [hu2_val, hu2_cast]
  have hm00 : (resGLHom 3 k (diagGLThree u2 1) : Matrix (Fin 2) (Fin 2) k) 0 0 = 2 := by
    simp [diagGLThree, resGLHom_apply, show (u2 : ZMod 3) = 2 from rfl, hu2_cast]
  have hm01 : (resGLHom 3 k (diagGLThree u2 1) : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
    simp [diagGLThree, resGLHom_apply]
  have hm10 : (resGLHom 3 k (diagGLThree u2 1) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
    simp [diagGLThree, resGLHom_apply]
  have hm11 : (resGLHom 3 k (diagGLThree u2 1) : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
    simp [diagGLThree, resGLHom_apply]
  have hX1_diag : polySymDetRep k 1 (-3) (resGLHom 3 k (diagGLThree u2 1)) X1 =
      ((2 : k) * (2 : k)) • X1 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, hdet_diag, SetLike.val_smul]
    simp only [X1, coe_polyMonomial, Fin.val_zero, Nat.sub_zero, pow_one, pow_zero, mul_one,
      polyActionAlgHom_X, Fin.sum_univ_two, hm00, hm10, zero_smul, add_zero, smul_smul]
  have hY1_diag : polySymDetRep k 1 (-3) (resGLHom 3 k (diagGLThree u2 1)) Y1 = (2 : k) • Y1 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, hdet_diag, SetLike.val_smul]
    simp only [Y1, coe_polyMonomial, Fin.val_one, Nat.sub_self, pow_zero, one_mul, pow_one,
      polyActionAlgHom_X, Fin.sum_univ_two, hm01, hm11, zero_smul, zero_add, one_smul]
  have he_diag : ∀ j : Fin 4,
      polySymDetRep k 3 0 (resGLHom 3 k (diagGLThree u2 1)) (polyMonomial k 3 j) =
        ((2 : k) ^ (3 - j.1)) • polyMonomial k 3 j := fun j ↦ by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul,
      SetLike.val_smul, coe_polyMonomial, map_mul, map_pow, map_pow, polyActionAlgHom_X,
      polyActionAlgHom_X, Fin.sum_univ_two, Fin.sum_univ_two,
      hm00, hm01, hm10, hm11, zero_smul, zero_smul, one_smul, add_zero, zero_add,
      Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, mul_assoc]
  have h2_ne0 : (2 : k) ≠ 0 := fun h ↦ by
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp (by simpa using h)
    omega
  have h2_pow2 : (2 : k) ^ 2 = 1 := by
    have hc : ((4 : ℕ) : k) = ((1 : ℕ) : k) := by
      have h3 : ((3 : ℕ) : k) = 0 := CharP.cast_eq_zero k 3
      calc ((4 : ℕ) : k) = ((3 : ℕ) : k) + ((1 : ℕ) : k) := by norm_num
        _ = ((1 : ℕ) : k) := by rw [h3, zero_add]
    calc (2 : k) ^ 2 = ((4 : ℕ) : k) := by norm_num
      _ = ((1 : ℕ) : k) := hc
      _ = 1 := Nat.cast_one
  have h2_pow3 : (2 : k) ^ 3 = 2 := by rw [pow_succ, h2_pow2, one_mul]
  have hB_diag_kill : ∀ (u : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k 1))
      (c : k) (j : Fin 4),
      polySymDetRep k 1 (-3) (resGLHom 3 k (diagGLThree u2 1)) u = c • u →
      c * (2 : k) ^ (3 - j.1) = 2 →
      B u (polyMonomial k 3 j) = 0 := fun u c j hu hc ↦ by
    have h := hB_inv (diagGLThree u2 1) u (polyMonomial k 3 j)
    rw [hu, he_diag j, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have hmul : (c * (2 : k) ^ (3 - j.1)) * B u (polyMonomial k 3 j) =
        B u (polyMonomial k 3 j) := by
      calc (c * (2 : k) ^ (3 - j.1)) * B u (polyMonomial k 3 j)
          = (2 : k) ^ (3 - j.1) * (c * B u (polyMonomial k 3 j)) := by ring
        _ = B u (polyMonomial k 3 j) := h
    rw [hc] at hmul
    have hsub : ((2 : k) - 1) * B u (polyMonomial k 3 j) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hX1_diag1 : polySymDetRep k 1 (-3) (resGLHom 3 k (diagGLThree u2 1)) X1 = (1 : k) • X1 := by
    rw [hX1_diag, ← pow_two, h2_pow2]
  have hBX0 : B X1 e0 = 0 := hB_diag_kill X1 1 0 hX1_diag1
    (by rw [Fin.val_zero, Nat.sub_zero, one_mul, h2_pow3])
  have hBX2 : B X1 e2 = 0 :=
    hB_diag_kill X1 1 2 hX1_diag1 (by norm_num)
  have hBY1 : B Y1 e1 = 0 := by
    refine hB_diag_kill Y1 2 1 hY1_diag ?_
    change 2 * (2 : k) ^ (3 - 1) = 2
    rw [show 3 - 1 = 2 by decide, h2_pow2, mul_one]
  have hBY3 : B Y1 e3 = 0 := hB_diag_kill Y1 2 3 hY1_diag (by norm_num)
  have hdet_upper :
      ((Matrix.GeneralLinearGroup.det (resGLHom 3 k upperUniGLThree) : kˣ) : k) = 1 := by
    simp [upperUniGLThree, resGLHom_apply, Matrix.GeneralLinearGroup.map_det]
  have hX1_upper : polySymDetRep k 1 (-3) (resGLHom 3 k upperUniGLThree) X1 = X1 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_apply, Units.val_zpow_eq_zpow_val, hdet_upper,
      _root_.one_zpow, one_smul]
    simp [X1, coe_polyMonomial, polyActionAlgHom_X, upperUniGLThree, Fin.sum_univ_two]
  have hY1_upper : polySymDetRep k 1 (-3) (resGLHom 3 k upperUniGLThree) Y1 = X1 + Y1 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_apply, Units.val_zpow_eq_zpow_val, hdet_upper,
      _root_.one_zpow, one_smul]
    simp [X1, Y1, coe_polyMonomial, polyActionAlgHom_X, upperUniGLThree, Fin.sum_univ_two]
  have he_upper0 : polySymDetRep k 3 0 (resGLHom 3 k upperUniGLThree) e0 = e0 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    simp [e0, coe_polyMonomial, polyActionAlgHom_X, upperUniGLThree, Fin.sum_univ_two]
  have he_upper1 : polySymDetRep k 3 0 (resGLHom 3 k upperUniGLThree) e1 = e0 + e1 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    simp [e0, e1, coe_polyMonomial, polyActionAlgHom_X, upperUniGLThree, Fin.sum_univ_two]
    ring
  have he_upper2 :
      polySymDetRep k 3 0 (resGLHom 3 k upperUniGLThree) e2 = e0 + (2 : k) • e1 + e2 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    simp [e0, e1, e2, coe_polyMonomial, polyActionAlgHom_X, upperUniGLThree, Fin.sum_univ_two,
      Algebra.smul_def, map_ofNat]
    ring
  have he_upper3 : polySymDetRep k 3 0 (resGLHom 3 k upperUniGLThree) e3 = e0 + e3 := by
    apply Subtype.ext
    rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
    have hm01' : ((resGLHom 3 k upperUniGLThree : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k) 0 1 = 1 := by
      rw [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply]
      change algebraMap (ZMod 3) k ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) = 1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
    have hm11' : ((resGLHom 3 k upperUniGLThree : GL (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
      rw [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply]
      change algebraMap (ZMod 3) k ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1) = 1
      simp only [Matrix.of_apply, Matrix.cons_val_one]
      exact map_one _
    rw [Submodule.coe_add, coe_polyMonomial, coe_polyMonomial]
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
    have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h3val, Nat.sub_self, pow_zero, one_mul, map_pow, polyActionAlgHom_X, Fin.sum_univ_two,
      hm01', hm11', one_smul, one_smul]
    exact add_pow_char (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) 3
  have hBX1 : B X1 e1 = 0 := by
    have h := hB_inv upperUniGLThree X1 e2
    rw [hX1_upper, he_upper2, map_add, map_add, map_smul, smul_eq_mul, hBX0, zero_add, hBX2,
      add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2_ne0
  have hBY0 : B Y1 e0 = 0 := by
    have h := hB_inv upperUniGLThree Y1 e1
    rw [hY1_upper, map_add, he_upper1, LinearMap.add_apply, map_add, map_add, hBX0, hBX1,
      zero_add, zero_add, hBY1, add_zero] at h
    exact h
  have hBX3 : B X1 e3 = 0 := by
    have h := hB_inv upperUniGLThree Y1 e3
    rw [hY1_upper, map_add, he_upper3, LinearMap.add_apply, map_add, map_add, hBX0, zero_add,
      hBY0, zero_add, hBY3, add_zero] at h
    exact h
  have hJX : J X1 = 0 := (polyMonomialBasis k 3).ext fun j ↦ by
    rw [polyMonomialBasis_apply, LinearMap.zero_apply]
    fin_cases j
    · exact hBX0
    · exact hBX1
    · exact hBX2
    · exact hBX3
  have hιX_ne0 : ι X1 ≠ 0 := fun h0 ↦ by
    have hιX : ι X1 = polyMonomialBasis k 3 0 := by
      change ((polyMonomialBasis k 1).constr k _) (polyMonomial k 1 0) = polyMonomialBasis k 3 0
      rw [← polyMonomialBasis_apply k 1 0, Module.Basis.constr_basis, polyMonomialBasis_apply]
      rfl
    have hc := congr_fun (congr_arg DFunLike.coe
      ((polyMonomialBasis k 3).repr.map_eq_zero_iff.mpr (hιX ▸ h0))) 0
    rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, Finsupp.coe_zero,
      Pi.zero_apply] at hc
    exact one_ne_zero hc
  have hJ_zero : E.symm (ι X1) = 0 := hJX
  exact hιX_ne0 (E.symm.injective (hJ_zero.trans (map_zero E.symm).symm))

/-- **Erratum Counterexample ($\mathrm{GL}_2(k)$-form, Section 3.2 line 445).**
For $p = 3$, $r = 3$, $k = 0$, $V_3(0)^* \not\cong V_3(-3)$ as representations of
$\mathrm{GL}_2(k)$ over any field of characteristic $3$. -/
theorem not_nonempty_equiv_dual_symDetRep_three_zero_GL (k : Type) [Field k] [CharP k 3]
    [Algebra (ZMod 3) k] :
    IsEmpty (Representation.Equiv (Representation.dual (symDetRep k 3 0)) (symDetRep k 3 (-3))) :=
  ⟨fun e ↦ (not_nonempty_equiv_dual_symDetRep_three_zero_resGL k).false
    (by
      have hdual : Representation.dual ((symDetRep k 3 0).comp (resGLHom 3 k)) =
          (Representation.dual (symDetRep k 3 0)).comp (resGLHom 3 k) :=
        Representation.dual_comp (symDetRep k 3 0) (resGLHom 3 k)
      rw [hdual]
      exact e.res (resGLHom 3 k))⟩

end DualCounterexample

end Papers.arxiv_2405_20007

end
