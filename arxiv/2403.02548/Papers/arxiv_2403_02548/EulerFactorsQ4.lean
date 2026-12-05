module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02548.EulerFactors

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Papers.arxiv_2403_02548.QuadChar24Bounds

/-!
# Explicit Euler Factors and the Leading Constant $C_4$

Formalization of Section 7 ($q = 4$) of Greg Martin and Chau Nguyen, *The least primary factor of
the multiplicative group*, `arXiv:2403.02548v1`: the Euler product for $A_{\mathcal{B}_4}(s)$,
the real $12$-th root product $A_{\mathcal{B}_4}(1)^{1/12}$, exact repaired formulas for
$G_{\mathcal{B}_4}(1)$ and $C_4$ in both overlapping $(1/2, -1/4, 1/12)$ and disjoint
$(1/3, -1/6, 1/12)$ character-product forms, and the Erratum 3a counterexample disproving the
printed overlapping-exponent formula for $C_4$. All results are proved under standard Lean axioms.

## Main declarations

* `charThreePartFour`, `charSetFourTrivThree`, `charSetFourQuadThree`,
  `charSetFourQuadThreeDisj`, `charSetFourNonprinc`, `charSetFourNonQuadThree`.
* `eulerFactorFour`, `hasProd_residuePrimeCorrection_four`, `residuePrimeCorrection_four_eq`,
  `eulerFactorFourRootReal`, `eulerProdMod36RootOne`, `hasProd_eulerProdMod36RootOne`,
  `eulerProdMod36RootOne_pos`, `eulerProdMod36RootOne_pow_twelve`.
* `residuePrimeCofactorOne_four_disjoint_eq`, `residuePrimeCofactorOne_four_eq`,
  `leadingConst_four_eq`, `leadingConst_four_disjoint_eq`.
* `printedLeadingConstFour`, `printedLeadingConstFour_lt_leadingConst_four`,
  `printedLeadingConstFour_ne_leadingConst_four`.

## Source correspondence

* `\label{AB4 lemma}`, `\eqref{ABs2}` — `eulerFactorFour`, `hasProd_residuePrimeCorrection_four`,
  `residuePrimeCorrection_four_eq`.
* Section 7 remark and $A_{\mathcal{B}_4}(1)^{1/12}$ product — `eulerFactorFourRootReal`,
  `eulerProdMod36RootOne`, `hasProd_eulerProdMod36RootOne`, `eulerProdMod36RootOne_pos`,
  `eulerProdMod36RootOne_pow_twelve`.
* `\label{q=3,4,5 theorem}` ($q = 4$), `\eqref{C4}` — `residuePrimeCofactorOne_four_eq`,
  `residuePrimeCofactorOne_four_disjoint_eq`, `leadingConst_four_eq`,
  `leadingConst_four_disjoint_eq`, `printedLeadingConstFour_lt_leadingConst_four`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_02548

/-! ### 1. Character subgroups and the 3-primary component modulo $Q_4 = 36$ -/

/-- The $3$-primary component $\chi_3 \bmod 9$ of a Dirichlet character $\chi \bmod Q_4$. -/
noncomputable def charThreePartFour (χ : DirichletCharacter ℂ (modulusQ 4)) :
    DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 4 + 1)) :=
  charComponent 4 χ ⟨3, by decide⟩

/-- Definitional unfolding of `charThreePartFour`. -/
theorem charThreePartFour_def (χ : DirichletCharacter ℂ (modulusQ 4)) :
    charThreePartFour χ = charComponent 4 χ ⟨3, by decide⟩ := by rfl

/-- `charThreePartFour` preserves the principal character. -/
@[simp] theorem charThreePartFour_one : charThreePartFour 1 = 1 :=
  charComponent_one 4 ⟨3, by decide⟩

/-- `charThreePartFour` preserves character multiplication. -/
@[simp] theorem charThreePartFour_mul (χ ψ : DirichletCharacter ℂ (modulusQ 4)) :
    charThreePartFour (χ * ψ) = charThreePartFour χ * charThreePartFour ψ :=
  charComponent_mul 4 χ ψ ⟨3, by decide⟩

/-- `charThreePartFour` preserves character inversion. -/
@[simp] theorem charThreePartFour_inv (χ : DirichletCharacter ℂ (modulusQ 4)) :
    charThreePartFour χ⁻¹ = (charThreePartFour χ)⁻¹ :=
  charComponent_inv 4 χ ⟨3, by decide⟩

/-- `charThreePartFour` preserves natural-number powers. -/
@[simp] theorem charThreePartFour_pow (χ : DirichletCharacter ℂ (modulusQ 4)) (n : ℕ) :
    charThreePartFour (χ ^ n) = (charThreePartFour χ) ^ n :=
  charComponent_pow 4 χ ⟨3, by decide⟩ n

/-- The set $S_1 = \{\chi \bmod Q_4 \mid \chi \ne 1,\; \chi_3 = 1\}$ of cardinality $1$. -/
noncomputable def charSetFourTrivThree : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
  let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
    χ ≠ 1 ∧ charThreePartFour χ = 1
  Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreePartFour χ = 1

/-- Definitional unfolding of `charSetFourTrivThree`. -/
theorem charSetFourTrivThree_def :
    charSetFourTrivThree =
      let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
        χ ≠ 1 ∧ charThreePartFour χ = 1
      Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreePartFour χ = 1 := by rfl

/-- Membership characterization for `charSetFourTrivThree`. -/
@[simp] theorem mem_charSetFourTrivThree_iff (χ : DirichletCharacter ℂ (modulusQ 4)) :
    χ ∈ charSetFourTrivThree ↔ χ ≠ 1 ∧ charThreePartFour χ = 1 := by
  classical
  rw [charSetFourTrivThree_def]; simp

/-- The overlapping set $S_2 = \{\chi \bmod Q_4 \mid \chi \ne 1,\; \chi_3^2 = 1\}$ of
cardinality $3$. -/
noncomputable def charSetFourQuadThree : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
  let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
    χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1
  Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1

/-- Definitional unfolding of `charSetFourQuadThree`. -/
theorem charSetFourQuadThree_def :
    charSetFourQuadThree =
      let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
        χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1
      Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1 := by rfl

/-- Membership characterization for `charSetFourQuadThree`. -/
@[simp] theorem mem_charSetFourQuadThree_iff (χ : DirichletCharacter ℂ (modulusQ 4)) :
    χ ∈ charSetFourQuadThree ↔ χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1 := by
  classical
  rw [charSetFourQuadThree_def]; simp

/-- The disjoint set $S_{2,\mathrm{disj}} = \{\chi \bmod Q_4 \mid \chi_3 \ne 1,\; \chi_3^2 = 1\}$
of cardinality $2$. -/
noncomputable def charSetFourQuadThreeDisj : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
  let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
    charThreePartFour χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1
  Finset.univ.filter fun χ ↦ charThreePartFour χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1

/-- Definitional unfolding of `charSetFourQuadThreeDisj`. -/
theorem charSetFourQuadThreeDisj_def :
    charSetFourQuadThreeDisj =
      let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
        charThreePartFour χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1
      Finset.univ.filter fun χ ↦ charThreePartFour χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1 := by rfl

/-- Membership characterization for `charSetFourQuadThreeDisj`. -/
@[simp] theorem mem_charSetFourQuadThreeDisj_iff (χ : DirichletCharacter ℂ (modulusQ 4)) :
    χ ∈ charSetFourQuadThreeDisj ↔ charThreePartFour χ ≠ 1 ∧ charThreePartFour χ ^ 2 = 1 := by
  classical
  rw [charSetFourQuadThreeDisj_def]; simp

/-- The set $S_3 = \{\chi \bmod Q_4 \mid \chi \ne 1\}$ of all $11$ nonprincipal characters modulo
$Q_4 = 36$. -/
noncomputable def charSetFourNonprinc : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
  let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦ χ ≠ 1
  Finset.univ.filter fun χ ↦ χ ≠ 1

/-- Definitional unfolding of `charSetFourNonprinc`. -/
theorem charSetFourNonprinc_def :
    charSetFourNonprinc =
      let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦ χ ≠ 1
      Finset.univ.filter fun χ ↦ χ ≠ 1 := by rfl

/-- Membership characterization for `charSetFourNonprinc`. -/
@[simp] theorem mem_charSetFourNonprinc_iff (χ : DirichletCharacter ℂ (modulusQ 4)) :
    χ ∈ charSetFourNonprinc ↔ χ ≠ 1 := by
  classical
  rw [charSetFourNonprinc_def]; simp

/-- The disjoint set $S_{3,\mathrm{disj}} = \{\chi \bmod Q_4 \mid \chi_3^2 \ne 1\}$ of
cardinality $8$. -/
noncomputable def charSetFourNonQuadThree : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
  let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
    charThreePartFour χ ^ 2 ≠ 1
  Finset.univ.filter fun χ ↦ charThreePartFour χ ^ 2 ≠ 1

/-- Definitional unfolding of `charSetFourNonQuadThree`. -/
theorem charSetFourNonQuadThree_def :
    charSetFourNonQuadThree =
      let _ := Classical.decPred fun χ : DirichletCharacter ℂ (modulusQ 4) ↦
        charThreePartFour χ ^ 2 ≠ 1
      Finset.univ.filter fun χ ↦ charThreePartFour χ ^ 2 ≠ 1 := by rfl

/-- Membership characterization for `charSetFourNonQuadThree`. -/
@[simp] theorem mem_charSetFourNonQuadThree_iff (χ : DirichletCharacter ℂ (modulusQ 4)) :
    χ ∈ charSetFourNonQuadThree ↔ charThreePartFour χ ^ 2 ≠ 1 := by
  classical
  rw [charSetFourNonQuadThree_def]; simp

private lemma two_pow_exp_four : 2 ^ (primePowThresholdExp 2 4 + 1) = 4 := by
  rw [primePowThresholdExp_two_four]; decide

private lemma three_pow_exp_four : 3 ^ (primePowThresholdExp 3 4 + 1) = 9 := by
  rw [primePowThresholdExp_three_four]; decide

private lemma four_dvd_modulusQ_four : 4 ∣ modulusQ 4 := by rw [modulusQ_four]; decide
private lemma twelve_dvd_modulusQ_four : 12 ∣ modulusQ 4 := by rw [modulusQ_four]; decide
private lemma totient_modulusQ_four : (modulusQ 4).totient = 12 := by rw [modulusQ_four]; decide

private lemma primeFactors_modulusQ_four : (modulusQ 4).primeFactors = {2, 3} := by
  rw [modulusQ_four, show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three]; rfl

private lemma univ_primesBelow_four :
    (Finset.univ : Finset (Nat.primesBelow 4)) = {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  ext ⟨ℓ, hℓ⟩
  have hmem : ℓ ∈ ({2, 3} : Finset ℕ) := by
    rwa [show ({2, 3} : Finset ℕ) = Nat.primesBelow 4 by decide]
  simpa using hmem

private lemma card_dirichletChar_eq_totient (N : ℕ) [NeZero N] :
    Fintype.card (DirichletCharacter ℂ N) = N.totient := by
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N]

private lemma changeLevel_apply_unit {d Q : ℕ} (hdQ : d ∣ Q) (ψ : DirichletCharacter ℂ d)
    (u : (ZMod Q)ˣ) :
    DirichletCharacter.changeLevel hdQ ψ (u : ZMod Q) = ψ (ZMod.unitsMap hdQ u : ZMod d) := by
  rw [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
    MulChar.coe_toUnitHom]

private lemma charThreePartFour_eq_one_iff_mem_range_changeLevel
    (χ : DirichletCharacter ℂ (modulusQ 4)) :
    charThreePartFour χ = 1 ↔
      χ ∈ (DirichletCharacter.changeLevel (R := ℂ) four_dvd_modulusQ_four).range := by
  have hdvd2 : 2 ^ (primePowThresholdExp 2 4 + 1) ∣ 4 := by rw [two_pow_exp_four]
  constructor
  · intro h3
    refine ⟨DirichletCharacter.changeLevel hdvd2 (charComponent 4 χ ⟨2, by decide⟩), ?_⟩
    ext u
    rw [changeLevel_apply_unit, changeLevel_apply_unit, ZMod.unitsMap_val, ZMod.unitsMap_val,
      charComponent_apply_prod 4 χ u, univ_primesBelow_four,
      Finset.prod_pair (by decide : (⟨2, by decide⟩ : Nat.primesBelow 4) ≠ ⟨3, by decide⟩)]
    have h3val : charThreePartFour χ
        ((crtUnitsEquiv 4 u ⟨3, by decide⟩ : (ZMod _)ˣ) : ZMod _) = 1 := by
      rw [h3, MulChar.one_apply_coe]
    rw [← charThreePartFour_def, h3val, mul_one, crtUnitsEquiv_apply_val]
    congr 1
    rw [← ZMod.castHom_apply (R := ZMod 4) (h := four_dvd_modulusQ_four),
      ← ZMod.castHom_apply (R := ZMod (2 ^ (primePowThresholdExp 2 4 + 1))) (h := hdvd2)]
    exact RingHom.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom hdvd2 _).comp (ZMod.castHom four_dvd_modulusQ_four (ZMod 4)))
      (ZMod.castHom (primePow_dvd_modulusQ (by decide : 2 ∈ Nat.primesBelow 4)) _))
      (u : ZMod (modulusQ 4))
  · rintro ⟨ψ, rfl⟩
    ext u
    rw [charThreePartFour_def, charComponent_apply_unit, MulChar.one_apply_coe,
      changeLevel_apply_unit, ZMod.unitsMap_val]
    have hval := crtUnitsEquiv_apply_val 4
      ((crtUnitsEquiv 4).symm (Pi.mulSingle ⟨3, by decide⟩ u)) ⟨2, by decide⟩
    rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_of_ne (by decide), Units.val_one] at hval
    have heq := RingHom.congr_fun (RingHom.ext_zmod
      ((ZMod.ringEquivCongr two_pow_exp_four).toRingHom.comp
        (ZMod.castHom (primePow_dvd_modulusQ (by decide : 2 ∈ Nat.primesBelow 4)) _))
      (ZMod.castHom four_dvd_modulusQ_four (ZMod 4)))
      ((crtUnitsEquiv 4).symm (Pi.mulSingle ⟨3, by decide⟩ u) : ZMod (modulusQ 4))
    change ψ (ZMod.castHom four_dvd_modulusQ_four (ZMod 4) _) = 1
    rw [← heq, RingHom.comp_apply, ← hval, map_one, map_one]

private lemma charThreePartFour_sq_eq_one_iff_mem_range_changeLevel
    (χ : DirichletCharacter ℂ (modulusQ 4)) :
    charThreePartFour χ ^ 2 = 1 ↔
      χ ∈ (DirichletCharacter.changeLevel (R := ℂ) twelve_dvd_modulusQ_four).range := by
  classical
  let H : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
    Finset.univ.filter fun η ↦ charThreePartFour η ^ 2 = 1
  let R : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
    Finset.univ.filter (· ∈ (DirichletCharacter.changeLevel (R := ℂ)
      twelve_dvd_modulusQ_four).range)
  have hsub : R ⊆ H := fun η hη ↦ by
    rcases (Finset.mem_filter.mp hη).2 with ⟨ψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext u
    rw [MulChar.pow_apply_coe, charThreePartFour_def, charComponent_apply_unit,
      MulChar.one_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, changeLevel_apply_unit,
      ZMod.unitsMap_val]
    change ψ (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12)
      (((crtUnitsEquiv 4).symm (Pi.mulSingle ⟨3, by decide⟩ u) ^ 2 : (ZMod (modulusQ 4))ˣ) :
        ZMod (modulusQ 4))) = 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    have hdec : ∀ x : ZMod 12, Nat.Coprime x.val 12 → x ^ 2 = 1 := by decide
    have hsq : (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12)
        ((crtUnitsEquiv 4).symm (Pi.mulSingle ⟨3, by decide⟩ u) : ZMod (modulusQ 4))) ^ 2 = 1 :=
      hdec _ (by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact ((crtUnitsEquiv 4).symm _).isUnit.map _)
    rw [hsq, map_one]
  have hcardR : R.card = 4 := by
    have heq : R = Finset.univ.image
        (DirichletCharacter.changeLevel (R := ℂ) twelve_dvd_modulusQ_four) := by
      ext η; simp [R, MonoidHom.mem_range]
    rw [heq, Finset.card_image_of_injective _
      (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four),
      Finset.card_univ, card_dirichletChar_eq_totient 12]; decide
  have hcardH : H.card ≤ 4 := by
    let u₂ : (ZMod (3 ^ (primePowThresholdExp 3 4 + 1)))ˣ :=
      ZMod.unitOfCoprime 2 (by rw [three_pow_exp_four]; decide)
    let f : DirichletCharacter ℂ (modulusQ 4) →
        DirichletCharacter ℂ (2 ^ (primePowThresholdExp 2 4 + 1)) × ℂ :=
      fun η ↦ (charComponent 4 η ⟨2, by decide⟩, charThreePartFour η (u₂ : ZMod _))
    let T : Finset (DirichletCharacter ℂ (2 ^ (primePowThresholdExp 2 4 + 1)) × ℂ) :=
      Finset.univ ×ˢ ({(1 : ℂ), -1} : Finset ℂ)
    have hmaps : ∀ η ∈ H, f η ∈ T := fun η hη ↦ by
      have hval : (charThreePartFour η (u₂ : ZMod _)) ^ 2 = 1 := by
        simpa [MulChar.pow_apply_coe] using
          congrArg (fun ξ : DirichletCharacter ℂ _ ↦ ξ (u₂ : ZMod _)) (Finset.mem_filter.mp hη).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases sq_eq_one_iff.mp hval with h | h <;> simp [f, h]
    have hinj : Set.InjOn f H := fun η₁ _ η₂ _ hfeq ↦ by
      have h3u₂ : charThreePartFour η₁ (u₂ : ZMod _) = charThreePartFour η₂ (u₂ : ZMod _) :=
        congrArg Prod.snd hfeq
      have h3eq : charThreePartFour η₁ = charThreePartFour η₂ := by
        let e9 : (ZMod (3 ^ (primePowThresholdExp 3 4 + 1)))ˣ ≃* (ZMod 9)ˣ :=
          Units.mapEquiv (ZMod.ringEquivCongr three_pow_exp_four).toMulEquiv
        have hgen : ∀ v : (ZMod 9)ˣ, ∃ k ∈ Finset.range 6,
            v = (ZMod.unitOfCoprime 2 (by decide)) ^ k := by decide
        have he9u₂ : e9 u₂ = ZMod.unitOfCoprime 2 (by decide) := Units.ext <| by
          change ZMod.ringEquivCongr three_pow_exp_four (u₂ : ZMod _) = _
          rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
        ext u
        obtain ⟨k, _, hk⟩ := hgen (e9 u)
        rw [e9.injective (by rw [hk, map_pow, he9u₂] : e9 u = e9 (u₂ ^ k)),
          Units.val_pow_eq_pow_val, map_pow, map_pow, h3u₂]
      apply (charComponentEquiv 4).injective
      ext ⟨ℓ, hℓ⟩ u
      have hmem : ℓ ∈ ({2, 3} : Finset ℕ) := by
        rwa [show ({2, 3} : Finset ℕ) = Nat.primesBelow 4 by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> rw [charComponentEquiv_apply, charComponentEquiv_apply]
      · exact congrArg (fun ξ : DirichletCharacter ℂ _ ↦ ξ (u : ZMod _)) (congrArg Prod.fst hfeq)
      · exact congrArg (fun ξ : DirichletCharacter ℂ _ ↦ ξ (u : ZMod _)) h3eq
    have hT : T.card = 4 := by
      have : NeZero (2 ^ (primePowThresholdExp 2 4 + 1)) :=
        neZero_primePow_of_mem_primesBelow (by decide : 2 ∈ Nat.primesBelow 4)
      rw [Finset.card_product, Finset.card_univ, card_dirichletChar_eq_totient,
        two_pow_exp_four, Finset.card_pair (by norm_num : (1 : ℂ) ≠ -1)]; decide
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hT.le
  have hmem : χ ∈ H ↔ χ ∈ R := by rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
  simpa [H, R] using hmem

/-- Cardinality of $S_1 = \{\chi \ne 1 : \chi_3 = 1\}$: $\#S_1 = 1$. -/
theorem card_charSetFourTrivThree : charSetFourTrivThree.card = 1 := by
  classical
  let H₁ := Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) four_dvd_modulusQ_four)
  have hS₁ : charSetFourTrivThree = H₁.erase 1 := by
    ext χ; simp [H₁, charThreePartFour_eq_one_iff_mem_range_changeLevel, MonoidHom.mem_range]
  rw [hS₁, Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, map_one _⟩),
    Finset.card_image_of_injective _
      (DirichletCharacter.changeLevel_injective four_dvd_modulusQ_four),
    Finset.card_univ, card_dirichletChar_eq_totient 4]; decide

/-- Cardinality of $S_2 = \{\chi \ne 1 : \chi_3^2 = 1\}$: $\#S_2 = 3$. -/
theorem card_charSetFourQuadThree : charSetFourQuadThree.card = 3 := by
  classical
  let H₂ := Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) twelve_dvd_modulusQ_four)
  have hS₂ : charSetFourQuadThree = H₂.erase 1 := by
    ext χ; simp [H₂, charThreePartFour_sq_eq_one_iff_mem_range_changeLevel, MonoidHom.mem_range]
  rw [hS₂, Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, map_one _⟩),
    Finset.card_image_of_injective _
      (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four),
    Finset.card_univ, card_dirichletChar_eq_totient 12]; decide

/-- Cardinality of $S_3 = \{\chi \ne 1\}$: $\#S_3 = 11$. -/
theorem card_charSetFourNonprinc : charSetFourNonprinc.card = 11 := by
  classical
  have hS₃ : charSetFourNonprinc =
      (Finset.univ : Finset (DirichletCharacter ℂ (modulusQ 4))).erase 1 := by ext χ; simp
  rw [hS₃, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_dirichletChar_eq_totient (modulusQ 4), totient_modulusQ_four]

private lemma disjoint_charSetFourTrivThree_quadThreeDisj :
    Disjoint charSetFourTrivThree charSetFourQuadThreeDisj :=
  Finset.disjoint_left.mpr fun χ h1 h2 ↦
    ((mem_charSetFourQuadThreeDisj_iff χ).mp h2).1 ((mem_charSetFourTrivThree_iff χ).mp h1).2

private lemma charSetFourQuadThree_eq_disjUnion :
    charSetFourQuadThree =
      charSetFourTrivThree.disjUnion charSetFourQuadThreeDisj
        disjoint_charSetFourTrivThree_quadThreeDisj := by
  ext χ
  simp only [mem_charSetFourQuadThree_iff, Finset.mem_disjUnion, mem_charSetFourTrivThree_iff,
    mem_charSetFourQuadThreeDisj_iff]
  constructor
  · rintro ⟨h1, hsq⟩; by_cases h3 : charThreePartFour χ = 1
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h3, hsq⟩
  · rintro (⟨h1, h3⟩ | ⟨h3, hsq⟩)
    · exact ⟨h1, by rw [h3, one_pow]⟩
    · exact ⟨fun h ↦ h3 (by rw [h, charThreePartFour_one]), hsq⟩

private lemma disjoint_charSetFourQuadThree_nonQuadThree :
    Disjoint charSetFourQuadThree charSetFourNonQuadThree :=
  Finset.disjoint_left.mpr fun χ h1 h2 ↦
    (mem_charSetFourNonQuadThree_iff χ).mp h2 ((mem_charSetFourQuadThree_iff χ).mp h1).2

private lemma charSetFourNonprinc_eq_disjUnion :
    charSetFourNonprinc =
      charSetFourQuadThree.disjUnion charSetFourNonQuadThree
        disjoint_charSetFourQuadThree_nonQuadThree := by
  ext χ
  simp only [mem_charSetFourNonprinc_iff, Finset.mem_disjUnion, mem_charSetFourQuadThree_iff,
    mem_charSetFourNonQuadThree_iff]
  constructor
  · intro h1; by_cases hsq : charThreePartFour χ ^ 2 = 1
    · exact Or.inl ⟨h1, hsq⟩
    · exact Or.inr hsq
  · rintro (⟨h1, _⟩ | hsq)
    · exact h1
    · intro h; exact hsq (by rw [h, charThreePartFour_one, one_pow])

/-- Cardinality of $S_{2,\mathrm{disj}} = \{\chi : \chi_3 \ne 1,\; \chi_3^2 = 1\}$:
$\#S_{2,\mathrm{disj}} = 2$. -/
theorem card_charSetFourQuadThreeDisj : charSetFourQuadThreeDisj.card = 2 := by
  have h := congrArg Finset.card charSetFourQuadThree_eq_disjUnion
  rw [Finset.card_disjUnion, card_charSetFourQuadThree, card_charSetFourTrivThree] at h; omega

/-- Cardinality of $S_{3,\mathrm{disj}} = \{\chi : \chi_3^2 \ne 1\}$:
$\#S_{3,\mathrm{disj}} = 8$. -/
theorem card_charSetFourNonQuadThree : charSetFourNonQuadThree.card = 8 := by
  have h := congrArg Finset.card charSetFourNonprinc_eq_disjUnion
  rw [Finset.card_disjUnion, card_charSetFourNonprinc, card_charSetFourQuadThree] at h; omega

private lemma allowedResiduesCharSumInt_four_eq (χ : DirichletCharacter ℂ (modulusQ 4)) :
    let _ := Classical.propDecidable (charThreePartFour χ = 1)
    let _ := Classical.propDecidable (charThreePartFour χ ^ 2 = 1)
    allowedResiduesCharSumInt 4 χ =
      (if charThreePartFour χ = 1 then (6 : ℤ) else 0) -
        (if charThreePartFour χ ^ 2 = 1 then (3 : ℤ) else 0) + 1 := by
  classical
  rw [allowedResiduesCharSumInt_def, univ_primesBelow_four,
    Finset.prod_pair (by decide : (⟨2, by decide⟩ : Nat.primesBelow 4) ≠ ⟨3, by decide⟩)]
  have h2 : ((if charComponent 4 χ ⟨2, by decide⟩ = 1 then
      ((2 ^ primePowThresholdExp 2 4 * (2 - 1) : ℕ) : ℤ) else 0) -
      (if charComponent 4 χ ⟨2, by decide⟩ ^ (2 - 1) = 1 then
        ((2 ^ primePowThresholdExp 2 4 : ℕ) : ℤ) else 0) + 1) = 1 := by
    simp only [Nat.reduceSub, pow_one, mul_one]; split_ifs <;> norm_num
  rw [h2, one_mul]
  change ((if charThreePartFour χ = 1 then
      ((3 ^ primePowThresholdExp 3 4 * (3 - 1) : ℕ) : ℤ) else 0) -
      (if charThreePartFour χ ^ (3 - 1) = 1 then
        ((3 ^ primePowThresholdExp 3 4 : ℕ) : ℤ) else 0) + 1) = _
  simp only [Nat.reduceSub]; split_ifs <;> simp [primePowThresholdExp_three_four]

/-! ### 2. Local Euler factor, $A_{\mathcal{B}_4}(s)$, and $A_{\mathcal{B}_4}(1)^{1/12}$ -/

/-- The local Euler factor at a prime $p$ in the explicit product formula for
$A_{\mathcal{B}_4}(s)$. -/
noncomputable def eulerFactorFour (p : ℕ) (s : ℂ) : ℂ :=
  if p % 36 ∈ ({5, 29} : Finset ℕ) then
    (1 - (p : ℂ) ^ (-6 * s)) ^ 2 * ((1 - (p : ℂ) ^ (-2 * s)) ^ 6)⁻¹
  else if p % 36 ∈ ({7, 11, 23, 31} : Finset ℕ) then (1 - (p : ℂ) ^ (-6 * s)) ^ 2
  else if p % 36 ∈ ({13, 25} : Finset ℕ) then (1 - (p : ℂ) ^ (-3 * s)) ^ 4
  else if p % 36 ∈ ({19, 35} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 6
  else 1

/-- Definitional unfolding of `eulerFactorFour`. -/
theorem eulerFactorFour_def (p : ℕ) (s : ℂ) :
    eulerFactorFour p s =
      if p % 36 ∈ ({5, 29} : Finset ℕ) then
        (1 - (p : ℂ) ^ (-6 * s)) ^ 2 * ((1 - (p : ℂ) ^ (-2 * s)) ^ 6)⁻¹
      else if p % 36 ∈ ({7, 11, 23, 31} : Finset ℕ) then (1 - (p : ℂ) ^ (-6 * s)) ^ 2
      else if p % 36 ∈ ({13, 25} : Finset ℕ) then (1 - (p : ℂ) ^ (-3 * s)) ^ 4
      else if p % 36 ∈ ({19, 35} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 6
      else 1 := by rfl

private def ordMod4 (r : ℕ) : ℕ := if r % 4 = 1 then 1 else 2
private def ordMod12 (r : ℕ) : ℕ := if r % 12 = 1 then 1 else 2
private def ordMod36 (r : ℕ) : ℕ :=
  if r % 36 = 1 then 1 else if r % 36 ∈ ({17, 19, 35} : Finset ℕ) then 2
  else if r % 36 ∈ ({13, 25} : Finset ℕ) then 3 else 6

private lemma orderOf_unit_zmod {N : ℕ} (f : ℕ → ℕ)
    (h : ∀ v : (ZMod N)ˣ, 0 < f (v : ZMod N).val ∧ v ^ f (v : ZMod N).val = 1 ∧
      ∀ m ∈ Finset.Ioo 0 (f (v : ZMod N).val), v ^ m ≠ 1) (u : (ZMod N)ˣ) :
    orderOf u = f (u : ZMod N).val :=
  (orderOf_eq_iff (h u).1).mpr
    ⟨(h u).2.1, fun m hm hm0 ↦ (h u).2.2 m (Finset.mem_Ioo.mpr ⟨hm0, hm⟩)⟩

private lemma one_sub_cpow_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {s : ℂ}
    (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-(k : ℂ) * s) ≠ 0 := by
  intro h
  have hnorm : ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, show (-(k : ℂ) * s).re = -((k : ℝ) * s.re) by simp]
    at hnorm
  linarith [Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
    (neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr hk) hs))]

private lemma one_sub_char_mul_cpow_ne_zero {Q : ℕ} (χ : DirichletCharacter ℂ Q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ℕ) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hnorm : ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re] at hnorm
  have hχ_le : ‖χ (p : ℕ)‖ ≤ 1 := by
    by_cases hu : IsUnit ((p : ℕ) : ZMod Q)
    · rw [← hu.unit_spec]
      have hnp : ‖χ (hu.unit : ZMod Q)‖ ^ orderOf hu.unit = 1 := by
        rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one,
          map_one, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos hu.unit).ne').mp hnp).le
    · rw [χ.map_nonunit hu, norm_zero]; norm_num
  linarith [(mul_le_of_le_one_left (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).le
    hχ_le).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt : (1 : ℝ) < p) (neg_lt_zero.mpr hs))]

private lemma exp_residuePrimeCorrectionLogTerm_four {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    Complex.exp
        (DirichletCharacter.residuePrimeCorrectionLogTerm (modulusQ 4) (allowedResidues 4) s p) =
      eulerFactorFour p s := by
  classical
  rw [DirichletCharacter.exp_residuePrimeCorrectionLogTerm_of_int _
    (allowedResiduesCharSumInt 4) (residueCharSum_allowedResidues_eq_int 4) hs p]
  by_cases hp36 : (p : ℕ) ∣ modulusQ 4
  · have hp23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
      have hmem : (p : ℕ) ∈ (modulusQ 4).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨p.prop, hp36, by rw [modulusQ_four]; decide⟩
      rw [primeFactors_modulusQ_four] at hmem; simpa using hmem
    have hnotB :
        ¬∃ u ∈ allowedResidues 4, (u : ZMod (modulusQ 4)) = ((p : ℕ) : ZMod (modulusQ 4)) := by
      rintro ⟨u, _, hu⟩
      have hcop : (p : ℕ).Coprime 36 := by
        rw [← modulusQ_four, ← ZMod.isUnit_iff_coprime, ← hu]; exact u.isUnit
      rcases hp23 with hp_eq | hp_eq <;> rw [hp_eq] at hcop <;> exact absurd hcop (by decide)
    have hnu : ¬IsUnit ((p : ℕ) : ZMod (modulusQ 4)) :=
      (ZMod.isUnit_prime_iff_not_dvd p.prop).not.mpr (not_not.mpr hp36)
    have hprod1 : ∏ χ : DirichletCharacter ℂ (modulusQ 4),
        (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) ^ allowedResiduesCharSumInt 4 χ = 1 :=
      Finset.prod_eq_one fun χ _ ↦ by
        rw [MulChar.map_nonunit χ hnu, zero_mul, sub_zero, one_zpow]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotB, hprod1, one_mul, eulerFactorFour_def]
    rcases hp23 with hp_eq | hp_eq <;> rw [hp_eq] <;> norm_num
  · have hp4 : ¬((p : ℕ) ∣ 4) := fun h ↦ hp36 (h.trans four_dvd_modulusQ_four)
    have hp12 : ¬((p : ℕ) ∣ 12) := fun h ↦ hp36 (h.trans twelve_dvd_modulusQ_four)
    let f : DirichletCharacter ℂ (modulusQ 4) → ℂ := fun χ ↦ 1 - χ (p : ℕ) * (p : ℂ) ^ (-s)
    let R₁ : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
      Finset.univ.filter (· ∈ (DirichletCharacter.changeLevel (R := ℂ)
        four_dvd_modulusQ_four).range)
    let R₂ : Finset (DirichletCharacter ℂ (modulusQ 4)) :=
      Finset.univ.filter (· ∈ (DirichletCharacter.changeLevel (R := ℂ)
        twelve_dvd_modulusQ_four).range)
    have hprod_split : ∏ χ : DirichletCharacter ℂ (modulusQ 4),
          f χ ^ allowedResiduesCharSumInt 4 χ =
        (∏ χ ∈ R₁, f χ) ^ (6 : ℕ) * ((∏ χ ∈ R₂, f χ) ^ (3 : ℕ))⁻¹ *
          ∏ χ : DirichletCharacter ℂ (modulusQ 4), f χ := by
      have hterm : ∀ χ : DirichletCharacter ℂ (modulusQ 4),
          f χ ^ allowedResiduesCharSumInt 4 χ =
            (if χ ∈ R₁ then f χ ^ (6 : ℕ) else 1) *
              (if χ ∈ R₂ then (f χ ^ (3 : ℕ))⁻¹ else 1) * f χ := fun χ ↦ by
        rw [allowedResiduesCharSumInt_four_eq χ]
        simp only [show charThreePartFour χ = 1 ↔ χ ∈ R₁ by
            simp [R₁, charThreePartFour_eq_one_iff_mem_range_changeLevel],
          show charThreePartFour χ ^ 2 = 1 ↔ χ ∈ R₂ by
            simp [R₂, charThreePartFour_sq_eq_one_iff_mem_range_changeLevel]]
        have hne := one_sub_char_mul_cpow_ne_zero χ p.prop hs
        split_ifs
        · rw [show (6 : ℤ) - 3 + 1 = 4 by norm_num]; field_simp [hne]
        · rw [show (6 : ℤ) - 0 + 1 = 7 by norm_num]; norm_cast; ring
        · rw [show (0 : ℤ) - 3 + 1 = -2 by norm_num, zpow_neg]; field_simp [hne]
        · norm_num
      simp_rw [hterm, Finset.prod_mul_distrib]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow,
        Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_inv_distrib, Finset.prod_pow]
    have hR₁ : ∏ χ ∈ R₁, f χ =
        (1 - (p : ℂ) ^ (-(ordMod4 ((p : ℕ) % 4) : ℂ) * s)) ^ (2 / ordMod4 ((p : ℕ) % 4)) := by
      rw [prod_range_changeLevel_one_sub_cpow four_dvd_modulusQ_four p.prop hp36 s,
        prod_dirichletChar_one_sub_cpow p.prop hp4 s, show (4 : ℕ).totient = 2 by decide,
        orderOf_unit_zmod ordMod4 (by decide), ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hR₂ : ∏ χ ∈ R₂, f χ =
        (1 - (p : ℂ) ^ (-(ordMod12 ((p : ℕ) % 12) : ℂ) * s)) ^ (4 / ordMod12 ((p : ℕ) % 12)) := by
      rw [prod_range_changeLevel_one_sub_cpow twelve_dvd_modulusQ_four p.prop hp36 s,
        prod_dirichletChar_one_sub_cpow p.prop hp12 s, show (12 : ℕ).totient = 4 by decide,
        orderOf_unit_zmod ordMod12 (by decide), ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    have hR₃ : ∏ χ : DirichletCharacter ℂ (modulusQ 4), f χ =
        (1 - (p : ℂ) ^ (-(ordMod36 ((p : ℕ) % 36) : ℂ) * s)) ^ (12 / ordMod36 ((p : ℕ) % 36)) := by
      rw [prod_dirichletChar_one_sub_cpow p.prop hp36 s, totient_modulusQ_four]
      let e : (ZMod (modulusQ 4))ˣ ≃* (ZMod 36)ˣ :=
        Units.mapEquiv (ZMod.ringEquivCongr modulusQ_four).toMulEquiv
      rw [← e.orderOf_eq, orderOf_unit_zmod ordMod36 (by decide)]
      have hval : ((e (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp36)) :
          ZMod 36)).val = (p : ℕ) % 36 := by
        change (ZMod.ringEquivCongr modulusQ_four
          ((ZMod.unitOfCoprime (p : ℕ) _ : (ZMod (modulusQ 4))ˣ) : ZMod (modulusQ 4))).val = _
        rw [ZMod.coe_unitOfCoprime, map_natCast, ZMod.val_natCast]
      rw [hval]
    have hinB_iff : (∃ u ∈ allowedResidues 4,
        (u : ZMod (modulusQ 4)) = ((p : ℕ) : ZMod (modulusQ 4))) ↔
        (p : ℕ) % 36 ∈ ({1, 5, 17, 29} : Finset ℕ) := by
      let u₀ := ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp36)
      have hu₀ : (u₀ : ZMod (modulusQ 4)) = ((p : ℕ) : ZMod (modulusQ 4)) :=
        ZMod.coe_unitOfCoprime _ _
      have hcast : (((p : ℕ) % 36 : ℕ) : ZMod 36) = ((p : ℕ) : ZMod 36) := ZMod.natCast_mod _ 36
      constructor
      · rintro ⟨u, huB, hu⟩
        rw [Units.ext (hu.trans hu₀.symm), mem_allowedResidues_four_iff, hu₀, map_natCast] at huB
        exact (by decide : ∀ r ∈ Finset.range 36,
          ((r : ZMod 36) ∈ ({1, 5, 17, 29} : Finset (ZMod 36))) →
            r ∈ ({1, 5, 17, 29} : Finset ℕ)) _
          (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (hcast.symm ▸ huB)
      · intro hmem
        refine ⟨u₀, ?_, hu₀⟩
        rw [mem_allowedResidues_four_iff, hu₀, map_natCast]
        exact hcast ▸ (by decide : ∀ r ∈ ({1, 5, 17, 29} : Finset ℕ),
          ((r : ZMod 36) ∈ ({1, 5, 17, 29} : Finset (ZMod 36)))) _ hmem
    change (if ∃ u ∈ allowedResidues 4, (u : ZMod (modulusQ 4)) = ((p : ℕ) : ZMod (modulusQ 4))
        then (1 - (p : ℂ) ^ (-s)) ^ (-(modulusQ 4).totient : ℤ) else 1) *
      (∏ χ : DirichletCharacter ℂ (modulusQ 4), f χ ^ allowedResiduesCharSumInt 4 χ) =
      eulerFactorFour p s
    rw [totient_modulusQ_four, hprod_split, hR₁, hR₂, hR₃, eulerFactorFour_def]
    have hmod_cases : (p : ℕ) % 36 ∈
        ({1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35} : Finset ℕ) := by
      have hcop36 : (p : ℕ).Coprime 36 := by
        rw [← modulusQ_four]; exact p.prop.coprime_iff_not_dvd.mpr hp36
      have hcop : ((p : ℕ) % 36).Coprime 36 := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]; exact hcop36.symm
      exact (by decide : ∀ r ∈ Finset.range 36, r.Coprime 36 →
        r ∈ ({1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35} : Finset ℕ)) _
        (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) hcop
    have hne1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
      simpa using one_sub_cpow_ne_zero p.prop (k := 1) (by decide) hs
    have hne2 : 1 - (p : ℂ) ^ (-2 * s) ≠ 0 := by
      simpa using one_sub_cpow_ne_zero p.prop (k := 2) (by decide) hs
    have hne2a : 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0 := by rwa [← neg_mul]
    have hne2b : 1 - (p : ℂ) ^ (-(s * 2)) ≠ 0 := by rw [mul_comm s 2]; exact hne2a
    rw [show (p : ℕ) % 4 = ((p : ℕ) % 36) % 4 by omega,
      show (p : ℕ) % 12 = ((p : ℕ) % 36) % 12 by omega]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod_cases
    rcases hmod_cases with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
    · have hB := hinB_iff; rw [hr] at hB
      simp only [hr, hB, ordMod4, ordMod12, ordMod36]
      norm_num [zpow_neg, hne1, hne2, hne2a, hne2b]; field_simp [hne1, hne2, hne2a, hne2b]

/-- Convergent Euler product (`HasProd` form) for $A_{\mathcal{B}_4}(s)$ on
$\mathrm{Re}(s) > 1/2$. -/
theorem hasProd_residuePrimeCorrection_four {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFour p s)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) s) :=
  (DirichletCharacter.hasProd_residuePrimeCorrection (allowedResidues 4) hs).congr_fun
    fun p ↦ (exp_residuePrimeCorrectionLogTerm_four (by linarith) p).symm

/-- Explicit Euler product evaluation (`tprod` form) for $A_{\mathcal{B}_4}(s)$ on
$\mathrm{Re}(s) > 1/2$. -/
theorem residuePrimeCorrection_four_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) s =
      ∏' p : Nat.Primes, eulerFactorFour p s :=
  (hasProd_residuePrimeCorrection_four hs).tprod_eq.symm

/-- The local real $12$-th root Euler factor at a prime $p$ in $A_{\mathcal{B}_4}(1)^{1/12}$. -/
noncomputable def eulerFactorFourRootReal (p : ℕ) : ℝ :=
  if p % 36 ∈ ({5, 29} : Finset ℕ) then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))
  else if p % 36 ∈ ({7, 11, 23, 31} : Finset ℕ) then (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
  else if p % 36 ∈ ({13, 25} : Finset ℕ) then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ)
  else if p % 36 ∈ ({19, 35} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
  else 1

/-- Definitional unfolding of `eulerFactorFourRootReal`. -/
theorem eulerFactorFourRootReal_def (p : ℕ) :
    eulerFactorFourRootReal p =
      if p % 36 ∈ ({5, 29} : Finset ℕ) then
        (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))
      else if p % 36 ∈ ({7, 11, 23, 31} : Finset ℕ) then (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
      else if p % 36 ∈ ({13, 25} : Finset ℕ) then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ)
      else if p % 36 ∈ ({19, 35} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
      else 1 := by rfl

/-- The convergent real Euler product $A_{\mathcal{B}_4}(1)^{1/12}$. -/
noncomputable def eulerProdMod36RootOne : ℝ := ∏' p : Nat.Primes, eulerFactorFourRootReal p

/-- Definitional unfolding of `eulerProdMod36RootOne`. -/
theorem eulerProdMod36RootOne_def :
    eulerProdMod36RootOne = ∏' p : Nat.Primes, eulerFactorFourRootReal p := by rfl

private noncomputable def eulerFactorFourReal (p : ℕ) : ℝ :=
  if p % 36 ∈ ({5, 29} : Finset ℕ) then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ 2 * ((1 - ((p : ℝ) ^ 2)⁻¹) ^ 6)⁻¹
  else if p % 36 ∈ ({7, 11, 23, 31} : Finset ℕ) then (1 - ((p : ℝ) ^ 6)⁻¹) ^ 2
  else if p % 36 ∈ ({13, 25} : Finset ℕ) then (1 - ((p : ℝ) ^ 3)⁻¹) ^ 4
  else if p % 36 ∈ ({19, 35} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ 6
  else 1

private lemma one_sub_inv_pow_pos {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    0 < 1 - ((p : ℝ) ^ k)⁻¹ := by
  linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p) hk.ne')]

private lemma re_residuePrimeCorrection_four_one_pos :
    0 < (DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) 1).re := by
  simpa only [Complex.ofReal_one] using
    DirichletCharacter.re_residuePrimeCorrection_ofReal_pos (allowedResidues 4)
      (σ := 1) (by norm_num)

private lemma hasProd_eulerProdMod36RootOne_re :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFourRootReal p)
      ((DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) 1).re ^
        (1 / 12 : ℝ)) := by
  have hreal := DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 4)
    (σ := 1) (by norm_num)
  simp only [Complex.ofReal_one] at hreal
  have hR : HasProd (fun p : Nat.Primes ↦ eulerFactorFourReal p)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) 1).re := by
    refine hasProd_of_ofReal ?_
    rw [← hreal]
    refine (hasProd_residuePrimeCorrection_four (s := 1) (by norm_num)).congr_fun fun p ↦ ?_
    have hcpow : ∀ k : ℕ, ((p : ℕ) : ℂ) ^ (-(k : ℂ) * 1) = (((p : ℝ) ^ k)⁻¹ : ℂ) := fun k ↦ by
      rw [mul_one, show -(k : ℂ) = ((-k : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast,
        zpow_neg, zpow_natCast]; push_cast; rfl
    rw [eulerFactorFourReal, eulerFactorFour_def]
    split_ifs <;>
      simp [show (-6 : ℂ) * 1 = -(6 : ℕ) * 1 by norm_num,
        show (-3 : ℂ) * 1 = -(3 : ℕ) * 1 by norm_num,
        show (-2 : ℂ) * 1 = -(2 : ℕ) * 1 by norm_num, hcpow]
  refine (hasProd_rpow_of_pos hR re_residuePrimeCorrection_four_one_pos (fun p ↦ ?_)
    (1 / 12 : ℝ)).congr_fun fun p ↦ ?_
  · have h2 := one_sub_inv_pow_pos p.prop (k := 2) (by decide)
    have h3 := one_sub_inv_pow_pos p.prop (k := 3) (by decide)
    have h6 := one_sub_inv_pow_pos p.prop (k := 6) (by decide)
    rw [eulerFactorFourReal]; split_ifs <;> positivity
  · have h2 := one_sub_inv_pow_pos p.prop (k := 2) (by decide)
    have h3 := one_sub_inv_pow_pos p.prop (k := 3) (by decide)
    have h6 := one_sub_inv_pow_pos p.prop (k := 6) (by decide)
    rw [eulerFactorFourReal, eulerFactorFourRootReal_def]
    split_ifs
    · rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (1 - ((p : ℝ) ^ 6)⁻¹),
        ← Real.rpow_mul h6.le, ← Real.rpow_natCast (1 - ((p : ℝ) ^ 2)⁻¹),
        ← Real.rpow_mul h2.le]; norm_num
    · rw [← Real.rpow_natCast (1 - ((p : ℝ) ^ 6)⁻¹), ← Real.rpow_mul h6.le]; norm_num
    · rw [← Real.rpow_natCast (1 - ((p : ℝ) ^ 3)⁻¹), ← Real.rpow_mul h3.le]; norm_num
    · rw [← Real.rpow_natCast (1 - ((p : ℝ) ^ 2)⁻¹), ← Real.rpow_mul h2.le]; norm_num
    · exact (Real.one_rpow _).symm

/-- `HasProd` convergence of `eulerProdMod36RootOne`. -/
theorem hasProd_eulerProdMod36RootOne :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFourRootReal p) eulerProdMod36RootOne := by
  have hR := hasProd_eulerProdMod36RootOne_re; rwa [eulerProdMod36RootOne_def, hR.tprod_eq]

/-- `eulerProdMod36RootOne` is strictly positive. -/
theorem eulerProdMod36RootOne_pos : 0 < eulerProdMod36RootOne := by
  rw [eulerProdMod36RootOne_def, hasProd_eulerProdMod36RootOne_re.tprod_eq]
  exact Real.rpow_pos_of_pos re_residuePrimeCorrection_four_one_pos _

/-- The $12$-th power of `eulerProdMod36RootOne` equals $\mathrm{Re}\,A_{\mathcal{B}_4}(1)$. -/
theorem eulerProdMod36RootOne_pow_twelve :
    eulerProdMod36RootOne ^ 12 =
      (DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) 1).re := by
  rw [eulerProdMod36RootOne_def, hasProd_eulerProdMod36RootOne_re.tprod_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul re_residuePrimeCorrection_four_one_pos.le]; norm_num

/-! ### 3. Exact repaired evaluations of $G_{\mathcal{B}_4}(1)$ and $C_4$ -/

private lemma prod_LFunction_charSetFourTrivThree_pos_real :
    0 < (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).im = 0 :=
  prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
    rw [mem_charSetFourTrivThree_iff] at hχ ⊢
    exact ⟨inv_ne_one.mpr hχ.1, by rw [charThreePartFour_inv, hχ.2, inv_one]⟩

private lemma prod_LFunction_charSetFourQuadThree_pos_real :
    0 < (∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).im = 0 :=
  prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
    rw [mem_charSetFourQuadThree_iff] at hχ ⊢
    exact ⟨inv_ne_one.mpr hχ.1, by rw [charThreePartFour_inv, inv_pow, hχ.2, inv_one]⟩

private lemma prod_LFunction_charSetFourQuadThreeDisj_pos_real :
    0 < (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ∧
      (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).im = 0 :=
  prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
    rw [mem_charSetFourQuadThreeDisj_iff] at hχ ⊢
    exact ⟨by rw [charThreePartFour_inv]; exact inv_ne_one.mpr hχ.1,
      by rw [charThreePartFour_inv, inv_pow, hχ.2, inv_one]⟩

private lemma prod_LFunction_charSetFourNonQuadThree_pos_real :
    0 < (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).im = 0 :=
  prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
    rw [mem_charSetFourNonQuadThree_iff] at hχ ⊢
    rw [charThreePartFour_inv, inv_pow]; exact inv_ne_one.mpr hχ

private lemma prod_quadThree_re_eq :
    (∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re =
      (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re *
        (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re := by
  rw [charSetFourQuadThree_eq_disjUnion, Finset.prod_disjUnion, Complex.mul_re,
    prod_LFunction_charSetFourTrivThree_pos_real.2,
    prod_LFunction_charSetFourQuadThreeDisj_pos_real.2, mul_zero, sub_zero]

private lemma prod_nonprinc_re_eq :
    (∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re =
      (∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re *
        (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re := by
  rw [charSetFourNonprinc_eq_disjUnion, Finset.prod_disjUnion, Complex.mul_re,
    prod_LFunction_charSetFourQuadThree_pos_real.2,
    prod_LFunction_charSetFourNonQuadThree_pos_real.2, mul_zero, sub_zero]

private lemma eq_ofReal_re {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz

/-- Exact disjoint-product evaluation of $G_{\mathcal{B}_4}(1)$ with exponents
$(1/3, -1/6, 1/12)$ on the disjoint sets $S_1, S_{2,\mathrm{disj}}, S_{3,\mathrm{disj}}$. -/
theorem residuePrimeCofactorOne_four_disjoint_eq :
    DirichletCharacter.residuePrimeCofactorOne (modulusQ 4) (allowedResidues 4) =
      3 ^ (-(1 / 3 : ℝ)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 3 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re) ^ (-(1 / 6 : ℝ)) *
        ((∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne := by
  classical
  have hpow := residuePrimeCofactorOne_allowedResidues_pow_totient 4
  have hprimeProd :
      ∏ p ∈ (modulusQ 4).primeFactors, (1 - (p : ℂ)⁻¹) ^ residueCountB 4 =
        (((3 : ℝ) ^ (-4 : ℤ)) : ℂ) := by
    rw [primeFactors_modulusQ_four, residueCountB_four, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  have hcharProd :
      ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 4)),
          (χ.LFunction 1) ^ (allowedResiduesCharSumInt 4 χ) =
        (((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ 4 *
          ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ 2)⁻¹ *
          (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re : ℝ) : ℂ) := by
    rw [show Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 4)) = charSetFourNonprinc by
        ext χ; simp,
      charSetFourNonprinc_eq_disjUnion, Finset.prod_disjUnion,
      charSetFourQuadThree_eq_disjUnion, Finset.prod_disjUnion]
    have h1 : ∏ χ ∈ charSetFourTrivThree, (χ.LFunction 1) ^ (allowedResiduesCharSumInt 4 χ) =
        (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1) ^ 4 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun χ hχ ↦ ?_
      rw [allowedResiduesCharSumInt_four_eq χ]; simp [((mem_charSetFourTrivThree_iff χ).mp hχ).2]
    have h2 : ∏ χ ∈ charSetFourQuadThreeDisj,
          (χ.LFunction 1) ^ (allowedResiduesCharSumInt 4 χ) =
        ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1) ^ 2)⁻¹ := by
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun χ hχ ↦ ?_
      obtain ⟨hne, hsq⟩ := (mem_charSetFourQuadThreeDisj_iff χ).mp hχ
      rw [allowedResiduesCharSumInt_four_eq χ]; simp [hne, hsq, zpow_neg]
    have h3 : ∏ χ ∈ charSetFourNonQuadThree,
          (χ.LFunction 1) ^ (allowedResiduesCharSumInt 4 χ) =
        ∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1 := by
      refine Finset.prod_congr rfl fun χ hχ ↦ ?_
      have hnsq := (mem_charSetFourNonQuadThree_iff χ).mp hχ
      rw [allowedResiduesCharSumInt_four_eq χ]
      simp [show charThreePartFour χ ≠ 1 from fun h ↦ hnsq (by rw [h, one_pow]), hnsq]
    rw [h1, h2, h3, eq_ofReal_re prod_LFunction_charSetFourTrivThree_pos_real.2,
      eq_ofReal_re prod_LFunction_charSetFourQuadThreeDisj_pos_real.2,
      eq_ofReal_re prod_LFunction_charSetFourNonQuadThree_pos_real.2]; push_cast; rfl
  have hA : DirichletCharacter.residuePrimeCorrection (modulusQ 4) (allowedResidues 4) 1 =
      ((eulerProdMod36RootOne ^ 12 : ℝ) : ℂ) := by
    rw [eulerProdMod36RootOne_pow_twelve]
    simpa only [Complex.ofReal_one] using
      DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 4) (σ := 1)
        (by norm_num)
  rw [totient_modulusQ_four, hprimeProd, hcharProd, hA] at hpow
  have hP₁ := prod_LFunction_charSetFourTrivThree_pos_real.1
  have hP₂d := prod_LFunction_charSetFourQuadThreeDisj_pos_real.1
  have hP₃d := prod_LFunction_charSetFourNonQuadThree_pos_real.1
  have hA_pos := eulerProdMod36RootOne_pos
  have hre : (DirichletCharacter.residuePrimeCofactorOne (modulusQ 4) (allowedResidues 4)) ^ 12 =
      eulerProdMod36RootOne ^ 12 * (3 : ℝ) ^ (-4 : ℤ) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ 4 *
          ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ 2)⁻¹ *
          (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re) := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
      Complex.ofReal_re] using congrArg Complex.re hpow
  refine (pow_left_inj₀
    (DirichletCharacter.residuePrimeCofactorOne_pos (modulusQ 4) (allowedResidues 4)).le
    (by positivity) (by decide : 12 ≠ 0)).mp (hre.trans ?_)
  have h3p : ((3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (12 : ℕ) = (3 : ℝ) ^ (-4 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]; norm_num
  have h1p : ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ (1 / 3 : ℝ)) ^ (12 : ℕ) =
      (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP₁.le]; norm_num
  have h2p : ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ (-(1 / 6 : ℝ))) ^ (12 : ℕ) =
      ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP₂d.le,
      show -(1 / 6 : ℝ) * (12 : ℕ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, zpow_two]; ring
  have h3dp : ((∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re ^ (1 / 12 : ℝ)) ^ (12 : ℕ) =
      (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP₃d.le]; norm_num
  simp only [mul_pow, h3p, h1p, h2p, h3dp]; ring

private lemma overlapping_rpow_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ (1 / 2 : ℝ) * (a * b) ^ (-(1 / 4 : ℝ)) * (a * b * c) ^ (1 / 12 : ℝ) =
      a ^ (1 / 3 : ℝ) * b ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ) := by
  rw [Real.mul_rpow ha.le hb.le, Real.mul_rpow (mul_pos ha hb).le hc.le, Real.mul_rpow ha.le hb.le]
  have h1 : a ^ (1 / 2 : ℝ) * a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 12 : ℝ) = a ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num
  have h2 : b ^ (-(1 / 4 : ℝ)) * b ^ (1 / 12 : ℝ) = b ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hb]; norm_num
  rw [← h1, ← h2]; ring

/-- Exact overlapping-product evaluation of $G_{\mathcal{B}_4}(1)$ with repaired exponents
$(1/2, -1/4, 1/12)$ on the overlapping sets $S_1, S_2, S_3$. -/
theorem residuePrimeCofactorOne_four_eq :
    DirichletCharacter.residuePrimeCofactorOne (modulusQ 4) (allowedResidues 4) =
      3 ^ (-(1 / 3 : ℝ)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 2 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re) ^ (-(1 / 4 : ℝ)) *
        ((∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne := by
  rw [residuePrimeCofactorOne_four_disjoint_eq, prod_nonprinc_re_eq, prod_quadThree_re_eq]
  have h := overlapping_rpow_eq prod_LFunction_charSetFourTrivThree_pos_real.1
    prod_LFunction_charSetFourQuadThreeDisj_pos_real.1
    prod_LFunction_charSetFourNonQuadThree_pos_real.1
  linear_combination -(3 ^ (-(1 / 3 : ℝ)) * eulerProdMod36RootOne) * h

private lemma three_mul_rpow_neg_one_third :
    (3 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) = (3 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [show (3 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) by
    rw [Real.rpow_one], ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num

/-- Exact overlapping-product evaluation of $C_4$ with repaired exponents $(1/2, -1/4, 1/12)$
on the overlapping sets $S_1, S_2, S_3$. -/
theorem leadingConst_four_eq :
    leadingConst 4 =
      3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 2 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re) ^ (-(1 / 4 : ℝ)) *
        ((∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne := by
  rw [leadingConst_def, exponentBeta_four, residuePrimeCofactorOne_four_eq,
    ← three_mul_rpow_neg_one_third]; ring

/-- Exact disjoint-product evaluation of $C_4$ with exponents $(1/3, -1/6, 1/12)$ on the
disjoint sets $S_1, S_{2,\mathrm{disj}}, S_{3,\mathrm{disj}}$. -/
theorem leadingConst_four_disjoint_eq :
    leadingConst 4 =
      3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 3 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re) ^ (-(1 / 6 : ℝ)) *
        ((∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne := by
  rw [leadingConst_def, exponentBeta_four, residuePrimeCofactorOne_four_disjoint_eq,
    ← three_mul_rpow_neg_one_third]; ring

/-! ### 4. Erratum counterexample for the printed overlapping-exponent formula for $C_4$ -/

/-- The printed overlapping-exponent expression for $C_4$ with exponents $(1/3, -1/6, 1/12)$
applied to the overlapping character sets $S_1, S_2, S_3$. -/
noncomputable def printedLeadingConstFour : ℝ :=
  3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) *
    ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 3 : ℝ) *
    ((∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re) ^ (-(1 / 6 : ℝ)) *
    ((∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
    eulerProdMod36RootOne

/-- Definitional unfolding of `printedLeadingConstFour`. -/
theorem printedLeadingConstFour_def :
    printedLeadingConstFour =
      3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) *
        ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re) ^ (1 / 3 : ℝ) *
        ((∏ χ ∈ charSetFourQuadThree, χ.LFunction 1).re) ^ (-(1 / 6 : ℝ)) *
        ((∏ χ ∈ charSetFourNonprinc, χ.LFunction 1).re) ^ (1 / 12 : ℝ) *
        eulerProdMod36RootOne := by rfl

private def quadChar12Sign (a c : Bool) (n : ℕ) : ℤ :=
  match n % 12 with
  | 1  => 1
  | 5  => if c then -1 else 1
  | 7  => if a then -1 else 1
  | 11 => if xor a c then -1 else 1
  | _  => 0

private lemma quadChar12Sign_eq_quadChar24Sign (a c : Bool) (n : ℕ) :
    quadChar12Sign a c n = quadChar24Sign a false c n := by
  rw [quadChar24Sign_def, quadChar12Sign, show n % 12 = (n % 24) % 12 by omega]
  have hlt : n % 24 < 24 := Nat.mod_lt n (by decide)
  revert a c; generalize n % 24 = r at hlt; interval_cases r <;> decide

private noncomputable def quadChar12 (a c : Bool) : DirichletCharacter ℂ 12 where
  toFun x := (quadChar12Sign a c x.val : ℂ)
  map_one' := by
    change (quadChar12Sign a c (1 : ZMod 12).val : ℂ) = 1
    rw [show (1 : ZMod 12).val = 1 by decide]; simp [quadChar12Sign]
  map_mul' x y := by
    change (quadChar12Sign a c (x * y).val : ℂ) = _
    rw [ZMod.val_mul, show quadChar12Sign a c ((x.val * y.val) % 12) =
      quadChar12Sign a c (x.val * y.val) by simp [quadChar12Sign],
      (by decide : ∀ (a c : Bool) (r s : Fin 12), quadChar12Sign a c (r.1 * s.1) =
        quadChar12Sign a c r.1 * quadChar12Sign a c s.1) a c ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩,
      Int.cast_mul]
  map_nonunit' x hx := by
    have hncop : ¬Nat.Coprime x.val 12 := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    change (quadChar12Sign a c x.val : ℂ) = 0
    exact_mod_cast (by decide : ∀ (a c : Bool) (r : Fin 12),
      ¬Nat.Coprime r.1 12 → quadChar12Sign a c r.1 = 0) a c ⟨x.val, x.val_lt⟩ hncop

private lemma quadChar12_apply_nat (a c : Bool) (n : ℕ) :
    quadChar12 a c (n : ℕ) = (quadChar12Sign a c n : ℂ) := by
  change (quadChar12Sign a c ((n : ZMod 12).val) : ℂ) = _
  rw [ZMod.val_natCast]; simp [quadChar12Sign]

private lemma changeLevel_quadChar12_eq_quadChar24 (a c : Bool) :
    DirichletCharacter.changeLevel (by decide : 12 ∣ 24) (quadChar12 a c) =
      quadChar24 a false c := by
  ext u
  rw [changeLevel_apply_unit, ZMod.unitsMap_val, ← ZMod.natCast_zmod_val (u : ZMod 24),
    ZMod.cast_natCast (by decide : 12 ∣ 24), quadChar12_apply_nat, quadChar24_apply_nat,
    quadChar12Sign_eq_quadChar24Sign]

private lemma quadChar12_injective {a₁ c₁ a₂ c₂ : Bool}
    (h : quadChar12 a₁ c₁ = quadChar12 a₂ c₂) : a₁ = a₂ ∧ c₁ = c₂ := by
  have h24 : quadChar24 a₁ false c₁ = quadChar24 a₂ false c₂ := by
    rw [← changeLevel_quadChar12_eq_quadChar24, ← changeLevel_quadChar12_eq_quadChar24, h]
  simpa using quadChar24_injective (a₁ := (a₁, false, c₁)) (a₂ := (a₂, false, c₂)) h24

private lemma quadChar12_eq_one_iff (a c : Bool) :
    quadChar12 a c = 1 ↔ a = false ∧ c = false := by
  rw [← (DirichletCharacter.changeLevel_injective (R := ℂ) (by decide : 12 ∣ 24)).eq_iff,
    map_one, changeLevel_quadChar12_eq_quadChar24, quadChar24_eq_one_iff]; simp

private lemma LFunction_one_changeLevel_quadChar12 (a c : Bool) (hne : a ≠ false ∨ c ≠ false) :
    (DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 a c)).LFunction 1 =
      (quadChar24 a false c).LFunction 1 := by
  have h12ne : quadChar12 a c ≠ 1 := fun h ↦ by
    obtain ⟨ha, hc⟩ := (quadChar12_eq_one_iff a c).mp h
    rcases hne with h' | h' <;> exact h' (by assumption)
  have h2 : quadChar12 a c (2 : ℕ) = 0 := by rw [quadChar12_apply_nat]; norm_num [quadChar12Sign]
  have h3 : quadChar12 a c (3 : ℕ) = 0 := by rw [quadChar12_apply_nat]; norm_num [quadChar12Sign]
  have hpf24 : (24 : ℕ).primeFactors = {2, 3} := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three]; rfl
  have hcl36 := DirichletCharacter.LFunction_changeLevel twelve_dvd_modulusQ_four
    (quadChar12 a c) (s := 1) (Or.inl h12ne)
  have hcl24 := DirichletCharacter.LFunction_changeLevel (by decide : 12 ∣ 24)
    (quadChar12 a c) (s := 1) (Or.inl h12ne)
  rw [primeFactors_modulusQ_four, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), h2, h3] at hcl36
  rw [changeLevel_quadChar12_eq_quadChar24, hpf24, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3),
    h2, h3] at hcl24
  simp only [zero_mul, sub_zero, mul_one] at hcl36 hcl24
  exact hcl36.trans hcl24.symm

private def quadChar4Sign (n : ℕ) : ℤ := match n % 4 with | 1 => 1 | 3 => -1 | _ => 0

private lemma charSetFourTrivThree_eq_singleton :
    charSetFourTrivThree =
      {DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true false)} := by
  let χ₄ : DirichletCharacter ℂ 4 :=
    { toFun x := (quadChar4Sign x.val : ℂ)
      map_one' := by
        change (quadChar4Sign (1 : ZMod 4).val : ℂ) = 1
        rw [show (1 : ZMod 4).val = 1 by decide]; simp [quadChar4Sign]
      map_mul' x y := by
        change (quadChar4Sign (x * y).val : ℂ) = _
        rw [ZMod.val_mul, show quadChar4Sign ((x.val * y.val) % 4) = quadChar4Sign (x.val * y.val)
            by simp [quadChar4Sign],
          (by decide : ∀ r s : Fin 4, quadChar4Sign (r.1 * s.1) =
            quadChar4Sign r.1 * quadChar4Sign s.1) ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩,
          Int.cast_mul]
      map_nonunit' x hx := by
        have hncop : ¬Nat.Coprime x.val 4 := by
          rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        change (quadChar4Sign x.val : ℂ) = 0
        exact_mod_cast (by decide : ∀ r : Fin 4, ¬Nat.Coprime r.1 4 → quadChar4Sign r.1 = 0)
          ⟨x.val, x.val_lt⟩ hncop }
  have hχ₁_triv : charThreePartFour
      (DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true false)) = 1 := by
    rw [charThreePartFour_eq_one_iff_mem_range_changeLevel]
    refine ⟨χ₄, ?_⟩
    ext u
    rw [changeLevel_apply_unit, changeLevel_apply_unit, ZMod.unitsMap_val, ZMod.unitsMap_val]
    have h4 : ZMod.castHom four_dvd_modulusQ_four (ZMod 4) (u : ZMod (modulusQ 4)) =
        ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)
          (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12) (u : ZMod (modulusQ 4))) :=
      (RingHom.congr_fun (RingHom.ext_zmod
        ((ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)).comp
          (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12)))
        (ZMod.castHom four_dvd_modulusQ_four (ZMod 4))) (u : ZMod (modulusQ 4))).symm
    change (quadChar4Sign (ZMod.castHom four_dvd_modulusQ_four (ZMod 4)
        (u : ZMod (modulusQ 4))).val : ℂ) =
      (quadChar12Sign true false (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12)
        (u : ZMod (modulusQ 4))).val : ℂ)
    rw [h4]
    have hcop : Nat.Coprime (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12)
        (u : ZMod (modulusQ 4))).val 12 := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit.map (ZMod.castHom twelve_dvd_modulusQ_four (ZMod 12))
    exact_mod_cast (by decide : ∀ x : ZMod 12, Nat.Coprime x.val 12 →
      quadChar4Sign (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) x).val =
        quadChar12Sign true false x.val) _ hcop
  have hχ₁_ne :
      DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true false) ≠ 1 := by
    intro h
    have := (quadChar12_eq_one_iff true false).mp
      (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four (h.trans (map_one _).symm))
    simp at this
  exact (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr ((mem_charSetFourTrivThree_iff _).mpr ⟨hχ₁_ne, hχ₁_triv⟩))
    (by rw [card_charSetFourTrivThree, Finset.card_singleton])).symm

private lemma charSetFourQuadThreeDisj_eq_pair
    [DecidableEq (DirichletCharacter ℂ (modulusQ 4))] :
    charSetFourQuadThreeDisj =
      {DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 false true),
       DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true true)} := by
  have hmem_of : ∀ a : Bool,
      DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 a true) ∈
        charSetFourQuadThreeDisj := fun a ↦ by
    have hinS₂ : DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 a true) ∈
        charSetFourQuadThree := by
      rw [mem_charSetFourQuadThree_iff, charThreePartFour_sq_eq_one_iff_mem_range_changeLevel]
      refine ⟨fun h ↦ ?_, ⟨quadChar12 a true, rfl⟩⟩
      have := (quadChar12_eq_one_iff a true).mp
        (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four
          (h.trans (map_one _).symm))
      simp at this
    rw [charSetFourQuadThree_eq_disjUnion, Finset.mem_disjUnion,
      charSetFourTrivThree_eq_singleton, Finset.mem_singleton] at hinS₂
    refine hinS₂.resolve_left fun h ↦ ?_
    have := quadChar12_injective
      (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four h)
    simp at this
  have hne :
      DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 false true) ≠
      DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true true) := fun h ↦ by
    have := quadChar12_injective
      (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four h)
    simp at this
  refine (Finset.eq_of_subset_of_card_le ?_
    (by rw [card_charSetFourQuadThreeDisj, Finset.card_pair hne])).symm
  intro χ hχ
  rcases Finset.mem_insert.mp hχ with rfl | hχ'
  · exact hmem_of false
  · rw [Finset.mem_singleton.mp hχ']; exact hmem_of true

private lemma quadChar24_LFunction_one_im_zero (a c : Bool) (hne : a ≠ false ∨ c ≠ false) :
    ((quadChar24 a false c).LFunction 1).im = 0 := by
  have hχ : quadChar24 a false c ≠ 1 := fun h ↦ by
    have ⟨ha, _, hc⟩ := (quadChar24_eq_one_iff a false c).mp h
    rcases hne with h' | h' <;> exact h' (by assumption)
  have hinv12 : (quadChar12 a c)⁻¹ = quadChar12 a c := by
    ext u
    rw [MulChar.inv_apply_eq_inv]
    have hcop : Nat.Coprime (u : ZMod 12).val 12 := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
    rcases (by decide : ∀ (a c : Bool) (r : Fin 12), Nat.Coprime r.1 12 →
      quadChar12Sign a c r.1 = 1 ∨ quadChar12Sign a c r.1 = -1) a c ⟨_, (u : ZMod 12).val_lt⟩
      hcop with h | h <;>
    · change Ring.inverse (quadChar12Sign a c (u : ZMod 12).val : ℂ) =
        (quadChar12Sign a c (u : ZMod 12).val : ℂ)
      simp [h]
  have hinv : (quadChar24 a false c)⁻¹ = quadChar24 a false c := by
    rw [← changeLevel_quadChar12_eq_quadChar24, ← map_inv, hinv12]
  simpa using (prod_LFunction_one_pos_real
    ({quadChar24 a false c} : Finset (DirichletCharacter ℂ 24)) (by simp [hχ.symm])
    fun χ hmem ↦ by simp only [Finset.mem_singleton] at hmem ⊢; rw [hmem, hinv]).2

/-- **Erratum witness**: the printed overlapping-exponent formula for $C_4$ is strictly smaller
than the true leading constant $C_4$. -/
theorem printedLeadingConstFour_lt_leadingConst_four :
    printedLeadingConstFour < leadingConst 4 := by
  classical
  rw [printedLeadingConstFour_def, leadingConst_four_disjoint_eq, prod_nonprinc_re_eq,
    prod_quadThree_re_eq]
  have hP₁_pos := prod_LFunction_charSetFourTrivThree_pos_real.1
  have hP₂d_pos := prod_LFunction_charSetFourQuadThreeDisj_pos_real.1
  have hP₃d_pos := prod_LFunction_charSetFourNonQuadThree_pos_real.1
  have hP₁_eq : (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re =
      ((quadChar24 true false false).LFunction 1).re := by
    simp only [charSetFourTrivThree_eq_singleton, Finset.prod_singleton,
      LFunction_one_changeLevel_quadChar12 true false (Or.inl (by decide))]
  have hP₂d_eq : (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re =
      ((quadChar24 false false true).LFunction 1).re *
        ((quadChar24 true false true).LFunction 1).re := by
    have hne :
        DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 false true) ≠
        DirichletCharacter.changeLevel twelve_dvd_modulusQ_four (quadChar12 true true) := fun h ↦ by
      have := quadChar12_injective
        (DirichletCharacter.changeLevel_injective twelve_dvd_modulusQ_four h)
      simp at this
    simp only [charSetFourQuadThreeDisj_eq_pair, Finset.prod_pair hne,
      LFunction_one_changeLevel_quadChar12 false true (Or.inr (by decide)),
      LFunction_one_changeLevel_quadChar12 true true (Or.inl (by decide)), Complex.mul_re,
      quadChar24_LFunction_one_im_zero false true (Or.inr (by decide)),
      quadChar24_LFunction_one_im_zero true true (Or.inl (by decide)), mul_zero, sub_zero]
  have hlt : (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ (1 / 12 : ℝ) <
      (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ (1 / 12 : ℝ) :=
    Real.rpow_lt_rpow hP₂d_pos.le (by rw [hP₁_eq, hP₂d_eq]; exact quadChar24_mod12_ratio_lt_one)
      (by norm_num)
  have hpref_pos : 0 < 3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)))
  have hfac : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      a ^ (1 / 3 : ℝ) * (a * b) ^ (-(1 / 6 : ℝ)) * (a * b * c) ^ (1 / 12 : ℝ) =
        (a ^ (1 / 4 : ℝ) * b ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ)) * b ^ (1 / 12 : ℝ) ∧
      a ^ (1 / 3 : ℝ) * b ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ) =
        (a ^ (1 / 4 : ℝ) * b ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ)) * a ^ (1 / 12 : ℝ) := by
    intro a b c ha hb hc
    rw [Real.mul_rpow ha.le hb.le, Real.mul_rpow (mul_pos ha hb).le hc.le,
      Real.mul_rpow ha.le hb.le]
    have h1 : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 12 : ℝ) = a ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num
    have h2 : a ^ (1 / 4 : ℝ) * a ^ (1 / 12 : ℝ) = a ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add ha]; norm_num
    exact ⟨by rw [← h1]; ring, by rw [← h2]; ring⟩
  obtain ⟨hL, hR⟩ := hfac hP₁_pos hP₂d_pos hP₃d_pos
  set c : ℝ := 3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) * eulerProdMod36RootOne *
    ((∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ (1 / 4 : ℝ) *
      (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ (-(1 / 6 : ℝ)) *
      (∏ χ ∈ charSetFourNonQuadThree, χ.LFunction 1).re ^ (1 / 12 : ℝ))
  have hc_pos : 0 < c := by have hA := eulerProdMod36RootOne_pos; positivity
  calc
    _ = c * (∏ χ ∈ charSetFourQuadThreeDisj, χ.LFunction 1).re ^ (1 / 12 : ℝ) := by
      dsimp only [c]
      linear_combination
        (3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) * eulerProdMod36RootOne) * hL
    _ < c * (∏ χ ∈ charSetFourTrivThree, χ.LFunction 1).re ^ (1 / 12 : ℝ) :=
      mul_lt_mul_of_pos_left hlt hc_pos
    _ = _ := by
      dsimp only [c]
      linear_combination
        -(3 ^ (2 / 3 : ℝ) / (2 * Real.Gamma (1 / 3)) * eulerProdMod36RootOne) * hR

/-- **Erratum witness** (inequality form): the printed overlapping-exponent formula for $C_4$
does not equal `leadingConst 4`. -/
theorem printedLeadingConstFour_ne_leadingConst_four :
    printedLeadingConstFour ≠ leadingConst 4 :=
  printedLeadingConstFour_lt_leadingConst_four.ne

end Papers.arxiv_2403_02548

end
