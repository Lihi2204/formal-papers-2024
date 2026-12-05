module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Shestakov, Zerui Zhang, "An Anick type
   wild automorphism of free Poisson algebras", arXiv:2407.04919,
   https://arxiv.org/abs/2407.04919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04919.TameJacobian

/-!
# An Anick-Type Wild Automorphism of `P_3` and Stable Tameness in `P_4`

This module formalizes the main results of Shestakov and Zhang (`arXiv:2407.04919`), namely
Equation `(1.1)` (`\eqref{Anick-auto}`), Theorem 4.4, and the four-variable
stable-tameness decomposition (`Section 4`, lines 847–877):

- **Anick-type automorphism `δ ∈ Aut(P_3)` (`anickAut`, `inducedPolyAut_anickAut`,
  `inducedPolyAut_anickAut_mem_tame`)**: constructs
  `δ = (x_1 + [x_3, x_1 x_3 - [x_3, x_2]], x_2 + (x_1 x_3 - [x_3, x_2]) x_3, x_3)` with explicit
  inverse `anickInvEnd k` and proves that its induced polynomial automorphism
  `overline δ = (x_1, x_2 + x_1 x_3^2, x_3)` belongs to `TA(C_3)`.
- **Non-tameness (`Theorem 4.4`, `anickAut_not_mem_tamePoissonSubgroup`,
  `isWildPoissonAut_anickAut`)**: composes `δ` with the elementary tame corrector
  `ψ = σ(2, 1, -x_1 x_3^2) ∈ TA(P_3)` so that `overline(δ ψ) = id`, computes `η^e(J_2(δ ψ))`, and
  deduces `δ ∉ TA(P_3)` from Corollary 4.3 (`isElemMatrix2_etaEnv_jacobianMatrix2`) and Cohn's
  theorem (`Lemma 4.1`, `not_isElemMatrix2_cohnMatrix`).
- **Stable tameness in 4 variables (`anickAutExt4_eq_prod`,
  `anickAutExt4_mem_tamePoissonSubgroup`)**: proves that the four-variable extension
  `widetilde δ = (δ(x_1), δ(x_2), x_3, x_4) ∈ Aut(P_4)` factors as a product of 8 elementary
  automorphisms and therefore lies in `TA(P_4)`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_04919

open Poisson EnvelopingAlgebra

section AnickWildAutomorphism

/-- The auxiliary element `w = x_1 x_3 - [x_3, x_2] ∈ P_3` (`w = x_0 x_2 - [x_2, x_1]`). -/
noncomputable def anickElement (k : Type*) [Field k] : FreePoissonN k 3 :=
  freePoissonVar k 0 * freePoissonVar k 2 -
    freePoissonBracketN k 3 (freePoissonVar k 2) (freePoissonVar k 1)

private noncomputable def anickEndAux (k : Type*) [Field k] (s : k) : PoissonEnd k 3 :=
  PoissonEnd.ofTuple ![
    freePoissonVar k 0 + s • freePoissonBracketN k 3 (freePoissonVar k 2) (anickElement k),
    freePoissonVar k 1 + s • (anickElement k * freePoissonVar k 2),
    freePoissonVar k 2
  ]

/-- The Anick-type Poisson endomorphism `δ` of `P_3` (`Equation (1.1)`). -/
noncomputable def anickEnd (k : Type*) [Field k] : PoissonEnd k 3 := anickEndAux k 1

/-- The inverse Poisson endomorphism of `anickEnd k`. -/
noncomputable def anickInvEnd (k : Type*) [Field k] : PoissonEnd k 3 := anickEndAux k (-1)

private lemma anickEndAux_var0 (k : Type*) [Field k] (s : k) :
    anickEndAux k s (freePoissonVar k 0) =
      freePoissonVar k 0 + s • freePoissonBracketN k 3 (freePoissonVar k 2) (anickElement k) :=
  PoissonEnd.ofTuple_apply_var _ 0

private lemma anickEndAux_var1 (k : Type*) [Field k] (s : k) :
    anickEndAux k s (freePoissonVar k 1) =
      freePoissonVar k 1 + s • (anickElement k * freePoissonVar k 2) :=
  PoissonEnd.ofTuple_apply_var _ 1

private lemma anickEndAux_var2 (k : Type*) [Field k] (s : k) :
    anickEndAux k s (freePoissonVar k 2) = freePoissonVar k 2 :=
  PoissonEnd.ofTuple_apply_var _ 2

private lemma anickEndAux_anickElement (k : Type*) [Field k] (s : k) :
    anickEndAux k s (anickElement k) = anickElement k := by
  have hbr (a b : FreePoissonN k 3) :
      anickEndAux k s (freePoissonBracketN k 3 a b) =
        freePoissonBracketN k 3 (anickEndAux k s a) (anickEndAux k s b) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mp (anickEndAux k s).isPoissonAlgHom a b
  have hb := isPoissonBracket_freePoissonBracketN (k := k) (n := 3)
  have hleib : freePoissonBracketN k 3 (freePoissonVar k 2)
      (s • (anickElement k * freePoissonVar k 2)) =
      s • (freePoissonBracketN k 3 (freePoissonVar k 2) (anickElement k) *
        freePoissonVar k 2) := by
    rw [map_smul, hb.leibniz_right, hb.apply_self, mul_zero, add_zero]
  conv_lhs =>
    rw [anickElement, map_sub, map_mul, hbr, anickEndAux_var0, anickEndAux_var1,
      anickEndAux_var2, map_add, hleib]
  rw [anickElement, add_mul, smul_mul_assoc]
  module

private lemma anickEndAux_anickEndAux_neg (k : Type*) [Field k] (s : k) :
    anickEndAux k s * anickEndAux k (-s) = 1 := by
  have hbr (a b : FreePoissonN k 3) :
      anickEndAux k s (freePoissonBracketN k 3 a b) =
        freePoissonBracketN k 3 (anickEndAux k s a) (anickEndAux k s b) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mp (anickEndAux k s).isPoissonAlgHom a b
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEndAux_var0, map_add, map_smul, hbr, anickEndAux_var2, anickEndAux_anickElement]
    module
  · simp only [Fin.mk_one, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEndAux_var1, map_add, map_smul, map_mul, anickEndAux_anickElement, anickEndAux_var2]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEndAux_var2]

/-- The Anick-type automorphism `δ ∈ Aut(P_3)` (`Equation (1.1)`). -/
noncomputable def anickAut (k : Type*) [Field k] : PoissonAut k 3 :=
  PoissonAut.ofInv (anickEnd k) (anickInvEnd k)
    (by simpa [anickEnd, anickInvEnd] using anickEndAux_anickEndAux_neg k 1)
    (by simpa [anickEnd, anickInvEnd] using anickEndAux_anickEndAux_neg k (-1))

theorem inducedPolyAut_anickAut (k : Type*) [Field k] :
    inducedPolyAut (anickAut k) =
      elemPolyAut 1 1 (polyVar k 0 * polyVar k 2 ^ 2)
        (Subalgebra.mul_mem _ (polyVar_mem_polySubalgebraWithout (by decide))
          (Subalgebra.pow_mem _ (polyVar_mem_polySubalgebraWithout (by decide)) 2)) := by
  have hab_br (a b : FreePoissonN k 3) :
      abelianizeN k 3 (FreePoissonAlgebra.bracket k (Fin 3) a b) = 0 := by
    have h := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (isPoissonAlgHom_abelianizeN (k := k) (n := 3)) a b
    simpa only [freePoissonBracketN_apply, LinearMap.zero_apply] using h
  have hab_w : abelianizeN k 3 (anickElement k) = polyVar k 0 * polyVar k 2 := by
    simp [anickElement, hab_br]
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext; intro i
  rw [← polyVar_def]
  fin_cases i <;> dsimp only <;>
    simp [anickAut, anickEnd, anickEndAux_var0, anickEndAux_var1, anickEndAux_var2,
      elemPolyAut_apply_self, elemPolyAut_apply_ne, hab_br, hab_w, pow_two, mul_assoc]

theorem inducedPolyAut_anickAut_mem_tame (k : Type*) [Field k] :
    inducedPolyAut (anickAut k) ∈ tamePolySubgroup k 3 := by
  rw [inducedPolyAut_anickAut]
  exact elemPolyAut_mem_tamePolySubgroup 1 1 _ _

/-- The elementary tame corrector `ψ = σ(2, 1, -x_1 x_3^2) ∈ TA(P_3)` satisfying
`overline(δ ψ) = id`. -/
noncomputable def anickCorrector (k : Type*) [Field k] : PoissonAut k 3 :=
  elemPoissonAut 1 1 (-(freePoissonVar k 0 * freePoissonVar k 2 ^ 2))
    (neg_mem (Subalgebra.mul_mem _ (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
      (Subalgebra.pow_mem _ (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)) 2)))

theorem anickCorrector_mem_tamePoissonSubgroup (k : Type*) [Field k] :
    anickCorrector k ∈ tamePoissonSubgroup k 3 :=
  elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _

theorem inducedPolyAut_anickAut_mul_corrector (k : Type*) [Field k] :
    inducedPolyAut (anickAut k * anickCorrector k) = 1 := by
  rw [map_mul, inducedPolyAut_anickAut, anickCorrector, inducedPolyAut_elemPoissonAut]
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext; intro i
  rw [← polyVar_def]
  fin_cases i <;> dsimp only <;> simp [elemPolyAut_apply_self, elemPolyAut_apply_ne]

/-- **Theorem 4.4**: the Anick-type automorphism `δ ∈ Aut(P_3)` does not
belong to `tamePoissonSubgroup k 3`. -/
theorem anickAut_not_mem_tamePoissonSubgroup (k : Type*) [Field k] :
    anickAut k ∉ tamePoissonSubgroup k 3 := by
  intro hδ
  have hprod : anickAut k * anickCorrector k ∈ tamePoissonSubgroup k 3 :=
    (tamePoissonSubgroup k 3).mul_mem hδ (anickCorrector_mem_tamePoissonSubgroup k)
  have helem : IsElemMatrix2
      ((jacobianMatrix2 (anickAut k * anickCorrector k).toAlgEquiv.toAlgHom).map (etaEnv k)) :=
    isElemMatrix2_etaEnv_jacobianMatrix2 hprod (inducedPolyAut_anickAut_mul_corrector k)
  let M : FreePoissonOneEnv k :=
    mulMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ())
  let H : FreePoissonOneEnv k :=
    hamMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ())
  have hab_br (a b : FreePoissonN k 3) :
      abelianizeN k 3 (FreePoissonAlgebra.bracket k (Fin 3) a b) = 0 := by
    have h := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (isPoissonAlgHom_abelianizeN (k := k) (n := 3)) a b
    simpa only [freePoissonBracketN_apply, LinearMap.zero_apply] using h
  have hη_w : etaHom k (abelianizeN k 3 (anickElement k)) = 0 := by
    rw [anickElement, map_sub, map_mul, freePoissonBracketN_apply, hab_br, sub_zero,
      abelianizeN_var, abelianizeN_var, polyVar_def, polyVar_def, map_mul, etaHom_X_zero,
      etaHom_X_two, zero_mul]
  have hfox_w (q : Fin 3) :
      foxDeriv k q (anickElement k) =
        mulMap k (FreePoissonAlgebra.bracket k (Fin 3)) (FreePoissonAlgebra.of k 0) *
            foxDeriv k q (FreePoissonAlgebra.of k 2) +
          mulMap k (FreePoissonAlgebra.bracket k (Fin 3)) (FreePoissonAlgebra.of k 2) *
            foxDeriv k q (FreePoissonAlgebra.of k 0) -
          (hamMap k (FreePoissonAlgebra.bracket k (Fin 3)) (FreePoissonAlgebra.of k 2) *
              foxDeriv k q (FreePoissonAlgebra.of k 1) -
            hamMap k (FreePoissonAlgebra.bracket k (Fin 3)) (FreePoissonAlgebra.of k 1) *
              foxDeriv k q (FreePoissonAlgebra.of k 2)) := by
    rw [anickElement, freePoissonVar_def, freePoissonVar_def, freePoissonVar_def, map_sub,
      foxDeriv_mul, freePoissonBracketN_apply, foxDeriv_bracket]
  have hd0 : etaEnv k (abelianizeEnv k 3 (foxDeriv k 0 (anickElement k))) = M := by
    rw [hfox_w 0]
    simp only [foxDeriv_of, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, sub_zero, Fin.isValue,
      abelianizeEnv_mulMap, FreePoissonAlgebra.abelianize_of, etaEnv_mulMap, etaHom_X_two,
      mul_one, M]
  have hd1 : etaEnv k (abelianizeEnv k 3 (foxDeriv k 1 (anickElement k))) = -H := by
    rw [hfox_w 1]
    simp only [foxDeriv_of, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, sub_zero, zero_sub,
      map_neg, abelianizeEnv_hamMap, FreePoissonAlgebra.abelianize_of, etaEnv_hamMap,
      etaHom_X_two, mul_one, H]
  have hd2 : etaEnv k (abelianizeEnv k 3 (foxDeriv k 2 (anickElement k))) = 0 := by
    rw [hfox_w 2]
    simp only [map_sub, foxDeriv_of, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
      abelianizeEnv_mulMap, abelianizeEnv_hamMap, FreePoissonAlgebra.abelianize_of,
      etaEnv_mulMap, etaEnv_hamMap, etaHom_X_zero, etaHom_X_one, map_zero, map_neg, neg_zero,
      zero_sub]
  have hmul_w : etaEnv k (abelianizeEnv k 3
      (mulMap k (FreePoissonAlgebra.bracket k (Fin 3)) (anickElement k))) = 0 := by
    simp only [← abelianizeN_def, abelianizeEnv_mulMap, etaEnv_mulMap, hη_w, map_zero]
  have hham_w : etaEnv k (abelianizeEnv k 3
      (hamMap k (FreePoissonAlgebra.bracket k (Fin 3)) (anickElement k))) = 0 := by
    simp only [← abelianizeN_def, abelianizeEnv_hamMap, etaEnv_hamMap, hη_w, map_zero]
  have hδ0 : (anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 0) =
      freePoissonVar k 0 + freePoissonBracketN k 3 (freePoissonVar k 2) (anickElement k) := by
    rw [PoissonAut.coe_toAlgEquiv_toAlgHom, ← freePoissonVar_def]
    simpa [anickAut, anickEnd] using anickEndAux_var0 k 1
  have hδ1 : (anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 1) =
      freePoissonVar k 1 + anickElement k * freePoissonVar k 2 := by
    rw [PoissonAut.coe_toAlgEquiv_toAlgHom, ← freePoissonVar_def]
    simpa [anickAut, anickEnd] using anickEndAux_var1 k 1
  have hδ2 : (anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 2) =
      freePoissonVar k 2 := by
    rw [PoissonAut.coe_toAlgEquiv_toAlgHom, ← freePoissonVar_def]
    simpa [anickAut, anickEnd] using anickEndAux_var2 k 1
  have hδ0_eta (q : Fin 3) :
      etaEnv k (abelianizeEnv k 3
          (foxDeriv k q ((anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 0)))) =
        if q = 0 then 1 + M * H else if q = 1 then -H ^ 2 else 0 := by
    rw [hδ0, map_add, freePoissonVar_def, foxDeriv_of, freePoissonBracketN_apply,
      foxDeriv_bracket, freePoissonVar_def, foxDeriv_of]
    fin_cases q
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, sub_zero, map_add,
        map_mul, map_one, abelianizeEnv_hamMap, FreePoissonAlgebra.abelianize_of, etaEnv_hamMap,
        etaHom_X_two, hd0]
      rw [mul_comm H]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, map_mul,
        zero_add, abelianizeEnv_hamMap, FreePoissonAlgebra.abelianize_of, etaEnv_hamMap,
        etaHom_X_two, hd1, H]
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_sub, map_mul,
        mul_one, zero_add, hd2, mul_zero, hham_w, sub_self]
  have hδ1_eta (q : Fin 3) :
      etaEnv k (abelianizeEnv k 3
          (foxDeriv k q ((anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 1)))) =
        if q = 0 then M ^ 2 else if q = 1 then 1 - M * H else 0 := by
    rw [hδ1, map_add, freePoissonVar_def, foxDeriv_of, foxDeriv_mul, freePoissonVar_def,
      foxDeriv_of]
    fin_cases q
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, map_mul,
        abelianizeEnv_mulMap, FreePoissonAlgebra.abelianize_of, etaEnv_mulMap, etaHom_X_two, hd0,
        M]
      ring
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, map_add,
        map_mul, map_one, abelianizeEnv_mulMap, FreePoissonAlgebra.abelianize_of, etaEnv_mulMap,
        etaHom_X_two, hd1, H, M, sub_eq_add_neg, mul_neg]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_add, map_mul,
        mul_one, zero_add, hd2, mul_zero, add_zero, hmul_w]
  have hδ2_eta (q : Fin 3) :
      etaEnv k (abelianizeEnv k 3
          (foxDeriv k q ((anickAut k).toAlgEquiv.toAlgHom (FreePoissonAlgebra.of k 2)))) =
        if q = 2 then 1 else 0 := by
    rw [hδ2, freePoissonVar_def, foxDeriv_of]
    fin_cases q <;> simp
  have hJ_δ : (jacobianMatrix (anickAut k).toAlgEquiv.toAlgHom).map (etaEnv k) =
      mat3 (1 + M * H) (-H ^ 2) 0 (M ^ 2) (1 - M * H) 0 0 0 1 := by
    ext p q
    fin_cases p
    · simp only [Matrix.map_apply, jacobianMatrix_apply, Fin.zero_eta, Fin.isValue, hδ0_eta q]
      fin_cases q <;> simp
    · simp only [Matrix.map_apply, jacobianMatrix_apply, Fin.mk_one, Fin.isValue, hδ1_eta q]
      fin_cases q <;> simp
    · simp only [Matrix.map_apply, jacobianMatrix_apply, Fin.reduceFinMk, Fin.isValue, hδ2_eta q]
      fin_cases q <;> simp
  have hσ0 : inducedPolyAlgHom (anickAut k).toAlgEquiv.toAlgHom (MvPolynomial.X 0) =
      MvPolynomial.X 0 := by
    rw [inducedPolyAlgHom_toAlgHom_eq, inducedPolyAut_anickAut]
    simp [← polyVar_def]
  have hσ2 : inducedPolyAlgHom (anickAut k).toAlgEquiv.toAlgHom (MvPolynomial.X 2) =
      MvPolynomial.X 2 := by
    rw [inducedPolyAlgHom_toAlgHom_eq, inducedPolyAut_anickAut]
    simp [← polyVar_def]
  have hfox0 : foxDeriv k 0 (-(freePoissonVar k 0 * freePoissonVar k 2 ^ 2)) =
      -mulMap k (FreePoissonAlgebra.bracket k (Fin 3)) (freePoissonVar k 2 ^ 2) := by
    rw [pow_two]
    simp [freePoissonVar_def, foxDeriv_mul]
  have hfox2 : foxDeriv k 2 (-(freePoissonVar k 0 * freePoissonVar k 2 ^ 2)) =
      -((2 : k) • mulMap k (FreePoissonAlgebra.bracket k (Fin 3))
        (freePoissonVar k 0 * freePoissonVar k 2)) := by
    rw [pow_two, show (2 : k) = 1 + 1 by norm_num, add_smul, one_smul]
    simp only [map_neg, foxDeriv_mul, freePoissonVar_def, foxDeriv_of, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, add_zero]
    rw [mul_add, mulMap_mul, neg_add]
  have hcorr_eta (p q : Fin 3) :
      ((jacobianMatrix (anickCorrector k).toAlgEquiv.toAlgHom).map
        (polyEnvMapOfAlgHom (inducedPolyAlgHom (anickAut k).toAlgEquiv.toAlgHom))).map
        (etaEnv k) p q =
        if p = 1 ∧ q = 0 then -M ^ 2 else if p = q then 1 else 0 := by
    have hp_val0 : (anickCorrector k).toAlgEquiv (FreePoissonAlgebra.of k 0) =
        FreePoissonAlgebra.of k 0 := by
      rw [PoissonAut.coe_toAlgEquiv, ← freePoissonVar_def, anickCorrector,
        elemPoissonAut_apply_ne _ _ _ _ (by decide), freePoissonVar_def]
    have hp_val1 : (anickCorrector k).toAlgEquiv (FreePoissonAlgebra.of k 1) =
        freePoissonVar k 1 - freePoissonVar k 0 * freePoissonVar k 2 ^ 2 := by
      rw [PoissonAut.coe_toAlgEquiv, ← freePoissonVar_def, anickCorrector,
        elemPoissonAut_apply_self, Units.val_one, one_smul, sub_eq_add_neg]
    have hp_val2 : (anickCorrector k).toAlgEquiv (FreePoissonAlgebra.of k 2) =
        FreePoissonAlgebra.of k 2 := by
      rw [PoissonAut.coe_toAlgEquiv, ← freePoissonVar_def, anickCorrector,
        elemPoissonAut_apply_ne _ _ _ _ (by decide), freePoissonVar_def]
    simp only [Matrix.map_apply, jacobianMatrix_apply, AlgEquiv.coe_toAlgHom]
    fin_cases p <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hp_val0, foxDeriv_of]
      fin_cases q <;> simp
    · rw [hp_val1, sub_eq_add_neg, map_add, freePoissonVar_def, foxDeriv_of]
      fin_cases q <;> dsimp only <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [hfox0]
        simp [freePoissonVar_def, abelianizeEnv_mulMap, polyEnvMapOfAlgHom_mulMap, etaEnv_mulMap,
          hσ2, etaHom_X_two, M, pow_two]
      · rw [pow_two]
        simp [freePoissonVar_def, foxDeriv_mul]
      · rw [hfox2]
        simp [freePoissonVar_def, abelianizeEnv_mulMap, polyEnvMapOfAlgHom_mulMap, etaEnv_mulMap,
          hσ0, hσ2, etaHom_X_zero, etaHom_X_two]
    · rw [hp_val2, foxDeriv_of]
      fin_cases q <;> simp
  have hmid :
      ((jacobianMatrix (anickCorrector k).toAlgEquiv.toAlgHom).map
        (polyEnvMapOfAlgHom (inducedPolyAlgHom (anickAut k).toAlgEquiv.toAlgHom))).map
        (etaEnv k) =
      mat3 1 0 0 (-M ^ 2) 1 0 0 0 1 := by
    ext p q
    rw [hcorr_eta p q]
    fin_cases p <;> fin_cases q <;> simp
  have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) (PolyEnv k 3),
      (A * B).map (etaEnv k) = A.map (etaEnv k) * B.map (etaEnv k) := by
    intro A B; ext p q; simp [Matrix.mul_apply, map_sum, map_mul]
  have helem' : IsElemMatrix2
      (((jacobianMatrix2 (anickAut k * anickCorrector k).toAlgEquiv.toAlgHom).map (etaEnv k)).map
        (freePoissonOneEquiv k).toRingHom) :=
    helem.map (freePoissonOneEquiv k).toRingHom
  have hcomp : (anickAut k * anickCorrector k).toAlgEquiv.toAlgHom =
      (anickAut k).toAlgEquiv.toAlgHom.comp (anickCorrector k).toAlgEquiv.toAlgHom := rfl
  change IsElemMatrix2
    (((topLeft2 (jacobianMatrix (anickAut k * anickCorrector k).toAlgEquiv.toAlgHom)).map
      (etaEnv k)).map (freePoissonOneEquiv k).toRingHom) at helem'
  rw [← topLeft2_map, hcomp,
    jacobianMatrix_comp (isPoissonAlgHom_to_free (anickAut k).isPoissonAlgHom),
    hmap_mul, hmid, hJ_δ, mat3_mul, topLeft2_mat3, mat2_map] at helem'
  have hmat_prod :
      mat2
        ((freePoissonOneEquiv k).toRingHom ((1 * (1 + M * H) + 0 * M ^ 2 + 0 * 0)))
        ((freePoissonOneEquiv k).toRingHom ((1 * (-H ^ 2) + 0 * (1 - M * H) + 0 * 0)))
        ((freePoissonOneEquiv k).toRingHom ((-M ^ 2 * (1 + M * H) + 1 * M ^ 2 + 0 * 0)))
        ((freePoissonOneEquiv k).toRingHom ((-M ^ 2 * (-H ^ 2) + 1 * (1 - M * H) + 0 * 0))) =
      mat2 1 0 (-MvPolynomial.X 0 ^ 2) 1 *
        mat2 (1 + MvPolynomial.X 0 * MvPolynomial.X 1) (-MvPolynomial.X 1 ^ 2)
          (MvPolynomial.X 0 ^ 2) (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [M, H, freePoissonOneEquiv_mulMap_of, freePoissonOneEquiv_hamMap_of]
  rw [hmat_prod] at helem'
  have hstep1 : IsElemMatrix2
      (mat2 (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) (-MvPolynomial.X 1 ^ 2)
        (MvPolynomial.X 0 ^ 2) (1 - MvPolynomial.X 0 * MvPolynomial.X 1) :
        Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) := by
    have hmul :=
      isElemMatrix2_mul (isElemMatrix2_transvection_one_zero (MvPolynomial.X (0 : Fin 2) ^ 2))
        helem'
    simpa [← mul_assoc] using hmul
  have hconj := isElemMatrix2_conj_diag_mat2 hstep1 1 (-1 : (MvPolynomial (Fin 2) k)ˣ)
  have hcohn_eq :
      mat2 ((1 : (MvPolynomial (Fin 2) k)ˣ) : MvPolynomial (Fin 2) k) 0 0
          ((-1 : (MvPolynomial (Fin 2) k)ˣ) : MvPolynomial (Fin 2) k) *
        mat2 (1 + MvPolynomial.X 0 * MvPolynomial.X 1) (-MvPolynomial.X 1 ^ 2)
          (MvPolynomial.X 0 ^ 2) (1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
        mat2 (((1 : (MvPolynomial (Fin 2) k)ˣ)⁻¹ : (MvPolynomial (Fin 2) k)ˣ) :
            MvPolynomial (Fin 2) k) 0 0
          (((-1 : (MvPolynomial (Fin 2) k)ˣ)⁻¹ : (MvPolynomial (Fin 2) k)ˣ) :
            MvPolynomial (Fin 2) k) =
      cohnMatrix k := by
    ext p q; fin_cases p <;> fin_cases q <;> simp
  rw [hcohn_eq] at hconj
  exact not_isElemMatrix2_cohnMatrix k hconj

/-- The Anick-type automorphism `anickAut k` is a wild Poisson automorphism of `P_3`. -/
theorem isWildPoissonAut_anickAut (k : Type*) [Field k] :
    IsWildPoissonAut (anickAut k) :=
  (isWildPoissonAut_iff _).mpr (anickAut_not_mem_tamePoissonSubgroup k)

end AnickWildAutomorphism

section StableTameness4

/-- The auxiliary element `w = x_1 x_3 - [x_3, x_2]` embedded in `P_4`. -/
noncomputable def anickElement4 (k : Type*) [Field k] : FreePoissonN k 4 :=
  freePoissonVar k 0 * freePoissonVar k 2 -
    freePoissonBracketN k 4 (freePoissonVar k 2) (freePoissonVar k 1)

private noncomputable def anickEnd4Aux (k : Type*) [Field k] (s : k) : PoissonEnd k 4 :=
  PoissonEnd.ofTuple ![
    freePoissonVar k 0 + s • freePoissonBracketN k 4 (freePoissonVar k 2) (anickElement4 k),
    freePoissonVar k 1 + s • (anickElement4 k * freePoissonVar k 2),
    freePoissonVar k 2,
    freePoissonVar k 3
  ]

private lemma anickEnd4Aux_var0 (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s (freePoissonVar k 0) =
      freePoissonVar k 0 + s • freePoissonBracketN k 4 (freePoissonVar k 2) (anickElement4 k) :=
  PoissonEnd.ofTuple_apply_var _ 0

private lemma anickEnd4Aux_var1 (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s (freePoissonVar k 1) =
      freePoissonVar k 1 + s • (anickElement4 k * freePoissonVar k 2) :=
  PoissonEnd.ofTuple_apply_var _ 1

private lemma anickEnd4Aux_var2 (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s (freePoissonVar k 2) = freePoissonVar k 2 :=
  PoissonEnd.ofTuple_apply_var _ 2

private lemma anickEnd4Aux_var3 (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s (freePoissonVar k 3) = freePoissonVar k 3 :=
  PoissonEnd.ofTuple_apply_var _ 3

private lemma anickEnd4Aux_anickElement4 (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s (anickElement4 k) = anickElement4 k := by
  have hbr (a b : FreePoissonN k 4) :
      anickEnd4Aux k s (freePoissonBracketN k 4 a b) =
        freePoissonBracketN k 4 (anickEnd4Aux k s a) (anickEnd4Aux k s b) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mp (anickEnd4Aux k s).isPoissonAlgHom a b
  have hb := isPoissonBracket_freePoissonBracketN (k := k) (n := 4)
  have hleib : freePoissonBracketN k 4 (freePoissonVar k 2)
      (s • (anickElement4 k * freePoissonVar k 2)) =
      s • (freePoissonBracketN k 4 (freePoissonVar k 2) (anickElement4 k) *
        freePoissonVar k 2) := by
    rw [map_smul, hb.leibniz_right, hb.apply_self, mul_zero, add_zero]
  conv_lhs =>
    rw [anickElement4, map_sub, map_mul, hbr, anickEnd4Aux_var0, anickEnd4Aux_var1,
      anickEnd4Aux_var2, map_add, hleib]
  rw [anickElement4, add_mul, smul_mul_assoc]
  module

private lemma anickEnd4Aux_anickEnd4Aux_neg (k : Type*) [Field k] (s : k) :
    anickEnd4Aux k s * anickEnd4Aux k (-s) = 1 := by
  have hbr (a b : FreePoissonN k 4) :
      anickEnd4Aux k s (freePoissonBracketN k 4 a b) =
        freePoissonBracketN k 4 (anickEnd4Aux k s a) (anickEnd4Aux k s b) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mp (anickEnd4Aux k s).isPoissonAlgHom a b
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEnd4Aux_var0, map_add, map_smul, hbr, anickEnd4Aux_var2, anickEnd4Aux_anickElement4]
    module
  · simp only [Fin.mk_one, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEnd4Aux_var1, map_add, map_smul, map_mul, anickEnd4Aux_anickElement4, anickEnd4Aux_var2]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEnd4Aux_var2]
  · simp only [Fin.reduceFinMk, Fin.isValue, PoissonEnd.mul_apply, PoissonEnd.one_apply,
      anickEnd4Aux_var3]

/-- The four-variable extension `(δ(x_1), δ(x_2), x_3, x_4) ∈ Aut(P_4)` of the Anick-type
automorphism (`Section 4`, lines 848–851). -/
noncomputable def anickAutExt4 (k : Type*) [Field k] : PoissonAut k 4 :=
  PoissonAut.ofInv (anickEnd4Aux k 1) (anickEnd4Aux k (-1))
    (anickEnd4Aux_anickEnd4Aux_neg k 1)
    (by simpa using anickEnd4Aux_anickEnd4Aux_neg k (-1))

/-- Explicit 8-factor elementary decomposition `φ_8 ⋯ φ_1` of `anickAutExt4 k` (`line 851`). -/
theorem anickAutExt4_eq_prod (k : Type*) [Field k] :
    anickAutExt4 k =
      elemPoissonAut 3 1 (-(freePoissonVar k 0 * freePoissonVar k 2))
        (neg_mem (Subalgebra.mul_mem _
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))) *
      elemPoissonAut 3 1 (freePoissonBracketN k 4 (freePoissonVar k 2) (freePoissonVar k 1))
        (bracket_mem_freePoissonSubalgebraWithout
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) *
      elemPoissonAut 0 1 (-freePoissonBracketN k 4 (freePoissonVar k 2) (freePoissonVar k 3))
        (neg_mem (bracket_mem_freePoissonSubalgebraWithout
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))) *
      elemPoissonAut 1 1 (-(freePoissonVar k 2 * freePoissonVar k 3))
        (neg_mem (Subalgebra.mul_mem _
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))) *
      elemPoissonAut 3 1 (freePoissonVar k 0 * freePoissonVar k 2)
        (Subalgebra.mul_mem _
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) *
      elemPoissonAut 3 1 (-freePoissonBracketN k 4 (freePoissonVar k 2) (freePoissonVar k 1))
        (neg_mem (bracket_mem_freePoissonSubalgebraWithout
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))) *
      elemPoissonAut 0 1 (freePoissonBracketN k 4 (freePoissonVar k 2) (freePoissonVar k 3))
        (bracket_mem_freePoissonSubalgebraWithout
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) *
      elemPoissonAut 1 1 (freePoissonVar k 2 * freePoissonVar k 3)
        (Subalgebra.mul_mem _
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))
          (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) := by
  have hb := isPoissonBracket_freePoissonBracketN (k := k) (n := 4)
  have hhom (φ : PoissonAut k 4) (a b : FreePoissonN k 4) :
      φ (freePoissonBracketN k 4 a b) = freePoissonBracketN k 4 (φ a) (φ b) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mp φ.isPoissonAlgHom a b
  apply PoissonAut.ext; intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, anickAutExt4, PoissonAut.ofInv_apply, anickEnd4Aux_var0,
      anickElement4, PoissonAut.mul_apply, elemPoissonAut_apply_self, elemPoissonAut_apply_ne,
      Units.val_one, one_smul, ne_eq, Fin.reduceEq, not_false_eq_true, map_add, map_mul, map_neg,
      hhom]
    simp only [map_add, map_sub, map_neg, hb.leibniz_right, hb.apply_self, mul_zero, zero_mul,
      add_zero, zero_add]
    ring
  · simp only [Fin.mk_one, Fin.isValue, anickAutExt4, PoissonAut.ofInv_apply, anickEnd4Aux_var1,
      anickElement4, PoissonAut.mul_apply, elemPoissonAut_apply_self, elemPoissonAut_apply_ne,
      Units.val_one, one_smul, ne_eq, Fin.reduceEq, not_false_eq_true, map_add, map_mul, map_neg,
      hhom]
    simp only [map_add, map_neg, hb.leibniz_right, hb.apply_self, mul_zero, zero_mul, add_zero,
      zero_add]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, anickAutExt4, PoissonAut.ofInv_apply,
      anickEnd4Aux_var2, PoissonAut.mul_apply, elemPoissonAut_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
  · simp only [Fin.reduceFinMk, Fin.isValue, anickAutExt4, PoissonAut.ofInv_apply,
      anickEnd4Aux_var3, PoissonAut.mul_apply, elemPoissonAut_apply_self, elemPoissonAut_apply_ne,
      Units.val_one, one_smul, ne_eq, Fin.reduceEq, not_false_eq_true, map_add, map_mul, map_neg,
      hhom]
    simp only [map_add, map_neg, hb.leibniz_right, hb.apply_self, mul_zero, zero_mul,
      add_zero, zero_add]
    ring

/-- **Stable tameness of `δ` (`Section 4`, line 847)**: the four-variable extension
`anickAutExt4 k` belongs to `tamePoissonSubgroup k 4`. -/
theorem anickAutExt4_mem_tamePoissonSubgroup (k : Type*) [Field k] :
    anickAutExt4 k ∈ tamePoissonSubgroup k 4 := by
  rw [anickAutExt4_eq_prod]
  repeat' apply (tamePoissonSubgroup k 4).mul_mem
  all_goals exact elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _

end StableTameness4

end Papers.arxiv_2407_04919
