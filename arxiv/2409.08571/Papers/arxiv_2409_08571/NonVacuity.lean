module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_08571.Representatives

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses for Lemma 1 and Theorems 1--3

This module inhabits every hypothesis of the paper's four main results jointly on genuine
non-degenerate finite-field matrix subgroups:

- `nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_red`: Lemma 1 (reducible branch) over
  $\mathbb{F}_7$ ($m = 6$).
- `nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_imp`: Lemma 1 (imprimitive branch) over
  $\mathbb{F}_7$ ($m = 6$, $S_3 \le M(2, 7)$).
- `nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_prim`: Lemma 1 (primitive branch) over
  $\mathbb{F}_5$ ($m = 6$, $S_3 \le N(2, 5)$).
- `nonVacuity_cnjugcy_clss_of_rducble_sbgrps`: Theorem 1 over $\mathbb{F}_7$
  ($H = \langle \mathrm{dia}(3, 1) \rangle$, $\rho(6, H) = 12$, $\delta(6, H) = 2$,
  $N_{\mathrm{red}}(6, H) = 7$).
- `nonVacuity_conjgcy_clases_of_imprmtve_sbgrps`: Theorem 2 over $\mathbb{F}_7$
  ($H \le M(2, 7)$ of order $6$, $N_{\mathrm{imp}}(6, H) = 1$).
- `nonVacuity_conjgcy_clases_of_prmtve_sbgrps`: Theorem 3 over $\mathbb{F}_5$
  ($H \le N(2, 5)$ of order $6$, $N_{\mathrm{pr}}(6, H) = 1$).

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 1, Lemma
  `\label{strctre_of_cbe_fre_sbgrps_of_GL}` and Theorems `\label{cnjugcy_clss_of_rducble_sbgrps}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Private $\mathbb{F}_7$ and order-$6$ helpers -/

section NonVacuityHelpers

private lemma zmod7_u3_ord : orderOf (⟨3, 5, rfl, rfl⟩ : (ZMod 7)ˣ) = 6 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨Units.ext (by decide), fun m hm hm0 hm1 ↦ ?_⟩
  interval_cases m <;> exact absurd (congrArg Units.val hm1) (by decide)

private lemma zmod7_u2_ord : orderOf (⟨2, 4, rfl, rfl⟩ : (ZMod 7)ˣ) = 3 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨Units.ext (by decide), fun m hm hm0 hm1 ↦ ?_⟩
  interval_cases m <;> exact absurd (congrArg Units.val hm1) (by decide)

private lemma zmod7_2_ne_4 : (2 : ZMod 7) ≠ 4 := by decide

private lemma zmod7_3_ne_1 : (3 : ZMod 7) ≠ 1 := by decide

private lemma zmod7_u2_inv_eq : (⟨2, 4, rfl, rfl⟩ : (ZMod 7)ˣ)⁻¹ = ⟨4, 2, rfl, rfl⟩ :=
  Units.ext (by decide)

private lemma primeFactors_six : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  ext q
  simp

private lemma factorization_six_two : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

private lemma factorization_six_three : (6 : ℕ).factorization 3 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    Nat.prime_three.factorization_self]

private lemma cubefree_6 : Nat.Cubefree 6 := by
  rw [Nat.cubefree_iff]
  intro p hp hp3
  have hle := Nat.le_of_dvd (by decide) hp3
  have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  omega

private lemma zmod7_imprimitive_witness :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ H : Subgroup (GL (Fin 2) (ZMod 7)),
      H ≤ monomialSubgroup (ZMod 7) ∧ IsImprimitiveGL2Subgroup H ∧
      Nat.card H = 6 ∧ (ringChar (ZMod 7)).Coprime (Nat.card H) ∧ Group.IsSolvable H := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u₂ : (ZMod 7)ˣ := ⟨2, 4, rfl, rfl⟩
  let L : Subgroup (GL (Fin 2) (ZMod 7)) := Subgroup.zpowers (dia u₂ u₂⁻¹)
  have hLD : L ≤ TauCeti.diagonalTorus (ZMod 7) 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _)
  have hLweyl : MulAut.conj (TauCeti.GL2WeylElement (ZMod 7)) • L = L := by
    change Subgroup.map (MulAut.conj (TauCeti.GL2WeylElement (ZMod 7))).toMonoidHom L = L
    dsimp only [L]
    rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      weyl_mul_dia_mul_weyl_inv, show dia u₂⁻¹ u₂ = (dia u₂ u₂⁻¹)⁻¹ by rw [dia_inv, inv_inv]]
    exact Subgroup.zpowers_inv
  have hL_nc : ¬ L ≤ Subgroup.center (GL (Fin 2) (ZMod 7)) := by
    intro hZ
    have hc := dia_mem_center_iff.mp (hZ (Subgroup.mem_zpowers _))
    exact zmod7_2_ne_4 (congrArg Units.val (hc.trans zmod7_u2_inv_eq))
  obtain ⟨hHM, -, -, hcardH, hcardP, -, himpH, -⟩ :=
    imprimitive_rep_properties hLD hLweyl 1 1 (Or.inl rfl)
  let H := L ⊔ Subgroup.zpowers (dia (1 : (ZMod 7)ˣ) (1 * 1⁻¹) * TauCeti.GL2WeylElement (ZMod 7))
  have hcardL : Nat.card L = 3 := by
    rw [Nat.card_zpowers, orderOf_dia, orderOf_inv, zmod7_u2_ord, Nat.lcm_self]
  have hcardH6 : Nat.card H = 6 := by
    rw [hcardH, hcardL, hcardP rfl]
  have hcopH : (ringChar (ZMod 7)).Coprime (Nat.card H) := by
    rw [hcardH6, ZMod.ringChar_zmod_n]
    decide
  exact ⟨H, hHM, himpH hL_nc, hcardH6, hcopH, isSolvable_of_le_monomialSubgroup hHM⟩

end NonVacuityHelpers

/-! ### Joint non-vacuity witnesses for Lemma 1 and Theorems 1--3 -/

section NonVacuity

/-- Joint non-vacuity witness for Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`, reducible branch)
over $\mathbb{F}_7$: $K = \langle \mathrm{dia}(3, 1) \rangle$ has cube-free $7'$-order $6$ and
exhibits the reducible conclusion. -/
theorem nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_red :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 7) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 7) E)
      (K : Subgroup (GL (Fin 2) (ZMod 7))),
      Group.IsSolvable K ∧ Nat.Cubefree (Nat.card K) ∧
      (ringChar (ZMod 7)).Coprime (Nat.card K) ∧
      Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K ∧ Nat.card K = 6 ∧
      (∃ C : GL (Fin 2) (ZMod 7), MulAut.conj C • K ≤ TauCeti.diagonalTorus (ZMod 7) 2) ∧
      ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ Nat.card (ZMod 7) - 1 ∧ s ∣ Nat.card (ZMod 7) - 1 ∧
        Nonempty (K ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s)) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 7)
  let u₃ : (ZMod 7)ˣ := ⟨3, 5, rfl, rfl⟩
  let K : Subgroup (GL (Fin 2) (ZMod 7)) := Subgroup.zpowers (dia u₃ 1)
  have hKD : K ≤ TauCeti.diagonalTorus (ZMod 7) 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus u₃ 1)
  have hred : Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K :=
    isReducibleGL2Subgroup_of_le_diagonalTorus hKD
  have hcardK : Nat.card K = 6 := by
    rw [Nat.card_zpowers, orderOf_dia, zmod7_u3_ord, orderOf_one, Nat.lcm_one_right]
  have hcubeK : Nat.Cubefree (Nat.card K) := hcardK ▸ cubefree_6
  have hcopK : (ringChar (ZMod 7)).Coprime (Nat.card K) := by
    rw [hcardK, ZMod.ringChar_zmod_n]
    decide
  have hsolvK : Group.IsSolvable K := by
    let _ : CommGroup K := IsCyclic.commGroup
    infer_instance
  obtain ⟨hC, l, s, hl1, hs1, hl, hs, he⟩ :=
    (strctre_of_cbe_fre_sbgrps_of_GL (E := E) hsolvK hcubeK hcopK).1 hred
  exact ⟨E, inferInstance, inferInstance, inferInstance, K, hsolvK, hcubeK, hcopK, hred,
    hcardK, hC, l, s, hl1, hs1, hl, hs, he⟩

/-- Joint non-vacuity witness for Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`, imprimitive branch)
over $\mathbb{F}_7$: $K = \langle \mathrm{dia}(2, 4) \rangle \rtimes \langle a \rangle \cong S_3$
has cube-free $7'$-order $6$ and exhibits the imprimitive conclusion. -/
theorem nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_imp :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 7) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 7) E)
      (K : Subgroup (GL (Fin 2) (ZMod 7))),
      Group.IsSolvable K ∧ Nat.Cubefree (Nat.card K) ∧
      (ringChar (ZMod 7)).Coprime (Nat.card K) ∧
      IsImprimitiveGL2Subgroup K ∧ Nat.card K = 6 ∧
      ∃ (C : GL (Fin 2) (ZMod 7)) (L P : Subgroup (GL (Fin 2) (ZMod 7))) (β : ℕ),
        MulAut.conj C • K ≤ monomialSubgroup (ZMod 7) ∧ (β = 1 ∨ β = 2) ∧
        L ≤ TauCeti.diagonalTorus (ZMod 7) 2 ∧ (L.subgroupOf (MulAut.conj C • K)).Normal ∧
        P ≤ MulAut.conj C • K ∧ ¬ P ≤ TauCeti.diagonalTorus (ZMod 7) 2 ∧ IsCyclic P ∧
        Nat.card P = 2 ^ β ∧ Disjoint L P ∧ L ⊔ P = MulAut.conj C • K := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨E, _, _, _⟩ := exists_isQuadraticExtension (ZMod 7)
  obtain ⟨K, _, himpK, hcardK6, hcopK, hsolvK⟩ := zmod7_imprimitive_witness
  have hcubeK : Nat.Cubefree (Nat.card K) := hcardK6 ▸ cubefree_6
  obtain ⟨C, L', P', β, hCM, hβ, hL'D, hL'norm, hP'H, hP'notD, hP'cyc, hP'card, hdisj', hsup'⟩ :=
    (strctre_of_cbe_fre_sbgrps_of_GL (E := E) hsolvK hcubeK hcopK).2.1 himpK
  exact ⟨E, inferInstance, inferInstance, inferInstance, K, hsolvK, hcubeK, hcopK, himpK,
    hcardK6, C, L', P', β, hCM, hβ, hL'D, hL'norm, hP'H, hP'notD, hP'cyc, hP'card, hdisj', hsup'⟩

/-- Joint non-vacuity witness for Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`, primitive branch)
over $\mathbb{F}_5$: $K = L \rtimes \langle b \rangle \cong S_3 \le N(2, 5)$ has cube-free
$5'$-order $6$ and exhibits the non-cyclic primitive conclusion. -/
theorem nonVacuity_strctre_of_cbe_fre_sbgrps_of_GL_prim :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E)
      (K : Subgroup (GL (Fin 2) (ZMod 5))),
      Group.IsSolvable K ∧ Nat.Cubefree (Nat.card K) ∧
      (ringChar (ZMod 5)).Coprime (Nat.card K) ∧
      IsPrimitiveGL2Subgroup K ∧ Nat.card K = 6 ∧ ¬ IsCyclic K ∧
      ∃ C : GL (Fin 2) (ZMod 5),
        MulAut.conj C • K ≤ nonSplitTorusNormalizer (ZMod 5) E ∧
          ∃ L P : Subgroup (GL (Fin 2) (ZMod 5)),
            L ≤ TauCeti.GL2NonSplitTorus (ZMod 5) E ∧
            (L.subgroupOf (MulAut.conj C • K)).Normal ∧
            P ≤ MulAut.conj C • K ∧ IsPGroup 2 P ∧ Odd (Nat.card L) ∧
            Disjoint L P ∧ L ⊔ P = MulAut.conj C • K := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _, K, hKN, hnotCyc, hprim, hcardK, hcube, hcop, -⟩ :=
    exists_nonCyclic_primitive_cubefree_zmod_five
  have hsolv : Group.IsSolvable K := isSolvable_of_le_nonSplitTorusNormalizer hKN
  obtain ⟨C, hCN, hbr⟩ :=
    (strctre_of_cbe_fre_sbgrps_of_GL (E := E) hsolv (hcardK ▸ hcube) (hcardK ▸ hcop)).2.2 hprim
  rcases hbr with hcyc | ⟨L, P, hLS, hLnorm, hPH, hP2, hLodd, hdisj, hsup⟩
  · exact absurd hcyc hnotCyc
  · exact ⟨E, inferInstance, inferInstance, inferInstance, K, hsolv, hcardK ▸ hcube,
      hcardK ▸ hcop, hprim, hcardK, hnotCyc, C, hCN, L, P, hLS, hLnorm, hPH, hP2, hLodd, hdisj,
      hsup⟩

/-- Joint non-vacuity witness for Theorem 1 (`cnjugcy_clss_of_rducble_sbgrps`) over
$\mathbb{F}_7$: $H = \langle \mathrm{dia}(3, 1) \rangle \le D(2, 7)$ has cube-free $7'$-order
$6$ and satisfies $N_{\mathrm{red}}(6, H) = 7$. -/
theorem nonVacuity_cnjugcy_clss_of_rducble_sbgrps :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ H : Subgroup (GL (Fin 2) (ZMod 7)),
      H ≤ TauCeti.diagonalTorus (ZMod 7) 2 ∧ ¬ H ≤ Subgroup.center (GL (Fin 2) (ZMod 7)) ∧
      Nat.card H = 6 ∧ Nat.Cubefree 6 ∧ (ringChar (ZMod 7)).Coprime 6 ∧
      rhoFormula 6 H = 12 ∧ deltaFormula 6 H = 2 ∧
      numRedClasses (ZMod 7) 6 H = 7 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u₃ : (ZMod 7)ˣ := ⟨3, 5, rfl, rfl⟩
  let H : Subgroup (GL (Fin 2) (ZMod 7)) := Subgroup.zpowers (dia u₃ 1)
  have hHD : H ≤ TauCeti.diagonalTorus (ZMod 7) 2 :=
    Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus u₃ 1)
  have hH_nc : ¬ H ≤ Subgroup.center (GL (Fin 2) (ZMod 7)) := by
    intro hZ
    have hc := dia_mem_center_iff.mp (hZ (Subgroup.mem_zpowers _))
    exact zmod7_3_ne_1 (congrArg Units.val hc)
  have hcardH : Nat.card H = 6 := by
    rw [Nat.card_zpowers, orderOf_dia, zmod7_u3_ord, orderOf_one, Nat.lcm_one_right]
  have hcop6 : (ringChar (ZMod 7)).Coprime 6 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hsy2 : isSylowTwoCyclic H :=
    isSylowTwoCyclic_iff.mpr fun P ↦ Subgroup.isCyclic (P : Subgroup H)
  have hI : oddCyclicPrimes 6 H = {3} := by
    ext q
    simp only [mem_oddCyclicPrimes, primeFactors_six, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hgt2, _⟩
      · omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by decide, fun P ↦ Subgroup.isCyclic (P : Subgroup H)⟩
  have hrho : rhoFormula 6 H = 12 := by
    rw [rhoFormula_def, hI]
    have hcond : 2 ≤ 6 ∧ Even 6 ∧ isSylowTwoCyclic H := ⟨by decide, by decide, hsy2⟩
    rw [ite_eq_left hcond]
    have hprod : ∀ s : Finset ℕ, s = {2, 3} →
        (∏ q ∈ s, (q ^ (6 : ℕ).factorization q + q ^ ((6 : ℕ).factorization q - 1))) = 12 := by
      rintro s rfl
      rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.prod_singleton, factorization_six_two, factorization_six_three]
      norm_num
    exact hprod _ (by ext x; simp)
  have hdelta : deltaFormula 6 H = 2 := by
    rw [deltaFormula_def, hI, Finset.card_singleton]
    have hnot : ¬ ((6 : ℕ).factorization 2 = 2 ∧ isSylowTwoCyclic H) := by
      rw [factorization_six_two]
      exact fun ⟨h, _⟩ ↦ by omega
    rw [ite_eq_right hnot]
    norm_num
  obtain ⟨-, hdiv⟩ := cnjugcy_clss_of_rducble_sbgrps hHD hcardH (by decide) cubefree_6 hcop6
  rw [hrho, hdelta] at hdiv
  exact ⟨H, hHD, hH_nc, hcardH, cubefree_6, hcop6, hrho, hdelta, by simpa using hdiv⟩

/-- Joint non-vacuity witness for Theorem 2 (`conjgcy_clases_of_imprmtve_sbgrps`) over
$\mathbb{F}_7$: $H = \langle \mathrm{dia}(2, 4) \rangle \rtimes \langle a \rangle \le M(2, 7)$
is a non-abelian imprimitive cube-free $7'$-subgroup of order $6$ satisfying
$N_{\mathrm{imp}}(6, H) = 1$. -/
theorem nonVacuity_conjgcy_clases_of_imprmtve_sbgrps :
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ H : Subgroup (GL (Fin 2) (ZMod 7)),
      H ≤ monomialSubgroup (ZMod 7) ∧ IsImprimitiveGL2Subgroup H ∧
      Nat.card H = 6 ∧ Nat.Cubefree 6 ∧ (ringChar (ZMod 7)).Coprime 6 ∧
      numImpClasses (ZMod 7) 6 H = 1 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨H, hHM, himpH, hcardH6, hcopH, -⟩ := zmod7_imprimitive_witness
  have hcop6 : (ringChar (ZMod 7)).Coprime 6 := hcardH6 ▸ hcopH
  exact ⟨H, hHM, himpH, hcardH6, cubefree_6, hcop6,
    conjgcy_clases_of_imprmtve_sbgrps hHM himpH hcardH6 cubefree_6 hcop6⟩

/-- Joint non-vacuity witness for Theorem 3 (`conjgcy_clases_of_prmtve_sbgrps`) over
$\mathbb{F}_5$: $N(2, 5)$ contains a non-cyclic primitive cube-free $5'$-subgroup $H$ of order $6$
satisfying $N_{\mathrm{pr}}(6, H) = 1$. -/
theorem nonVacuity_conjgcy_clases_of_prmtve_sbgrps :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 5) E)
      (_ : Algebra.IsQuadraticExtension (ZMod 5) E) (H : Subgroup (GL (Fin 2) (ZMod 5))),
      H ≤ nonSplitTorusNormalizer (ZMod 5) E ∧ ¬ IsCyclic H ∧ IsPrimitiveGL2Subgroup H ∧
      Nat.card H = 6 ∧ Nat.Cubefree 6 ∧ (ringChar (ZMod 5)).Coprime 6 ∧
      numPrimClasses (ZMod 5) 6 H = 1 :=
  exists_nonCyclic_primitive_cubefree_zmod_five

end NonVacuity

end Papers.arxiv_2409_08571
