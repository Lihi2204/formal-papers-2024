module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10467.ConjugacyClasses
import Mathlib.Tactic
import TauCeti.Algebra.Group.Conj
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ClassSize
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Classification of Conjugacy Classes of $\mathrm{PSL}_2(q)$

Completes elliptic class sizes, pairwise non-conjugacy, and the char-$2$ conjugacy-class
bijection of $\mathrm{PSL}_2(F)$, proved under standard Lean axioms.

## Main declarations
* `ncard_carrier_pslRepT_of_char_two`, `ncard_carrier_pslRepT_of_trace_ne_zero`,
  `ncard_carrier_pslRepT_of_trace_eq_zero`: elliptic conjugacy class sizes.
* Pairwise non-conjugacy of `pslRepI`, `pslRepN`, `pslRepNPrime`, `pslRepS`, `pslRepT`.
* `PSL2EvenParam`, `sum_ncard_even`, `pslConjClassEquivEven`: complete char-$2$ bijection.

## Source correspondence
* `arXiv:2402.10467`, `prelim.tex` (`\label{table-psl(2)}`, Table 2-1, lines 17–53) and odd-$q$
  class-size bounds for Tables 2-2 and 2-3 (lines 54–96).
-/
public section
open scoped MatrixGroups
namespace Papers.arxiv_2402_10467
/-! ### Elliptic centralizers and class sizes -/

section EllipticClassSizes

private theorem slCompanion_notMem_range_scalar {F : Type*} [Field F] (t : F) :
    (slCompanion t : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨c, hc⟩
  have h10 := congrFun₂ hc 1 0
  rw [coe_slCompanion_eq_of] at h10
  simp at h10

private theorem det_add_smul_slCompanion {F : Type*} [CommRing F] (t x y : F) :
    (x • (1 : Matrix (Fin 2) (Fin 2) F) +
        y • (slCompanion t : Matrix (Fin 2) (Fin 2) F)).det =
      x ^ 2 + t * x * y + y ^ 2 := by
  rw [coe_slCompanion_eq_of]
  have hlit : x • (1 : Matrix (Fin 2) (Fin 2) F) + y • Matrix.of ![![0, -1], ![1, t]] =
      Matrix.of ![![x, -y], ![y, x + t * y]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  rw [hlit, Matrix.det_fin_two_of]
  ring

private theorem sl_commute_slCompanion_iff {F : Type*} [Field F] (t : F) (A : SL(2, F)) :
    A * slCompanion t = slCompanion t * A ↔
      ∃ x y : F, (A : Matrix (Fin 2) (Fin 2) F) =
        x • (1 : Matrix (Fin 2) (Fin 2) F) + y • (slCompanion t : Matrix (Fin 2) (Fin 2) F) := by
  have hmem : (Matrix.SpecialLinearGroup.toGL (slCompanion t) : Matrix (Fin 2) (Fin 2) F) ∉
      Set.range (Matrix.scalar (Fin 2)) := slCompanion_notMem_range_scalar t
  constructor
  · intro hA
    have hcomm : Commute (Matrix.SpecialLinearGroup.toGL (slCompanion t) :
        Matrix (Fin 2) (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) F) := by
      simpa [Commute, SemiconjBy, Matrix.SpecialLinearGroup.coe_mul] using
        (congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hA).symm
    obtain ⟨x, y, hxy⟩ := (TauCeti.commute_fin_two_iff hmem).mp hcomm
    refine ⟨x, y, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_slCompanion, Matrix.scalar_apply] at hxy
    have hsmul : Matrix.diagonal (fun _ : Fin 2 => x) = x • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsmul, ← coe_slCompanion] at hxy
    exact hxy
  · rintro ⟨x, y, hxy⟩
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hxy]
    simp [Matrix.add_mul, Matrix.mul_add]

private theorem sl_anticommute_slCompanion_trace_eq_zero {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) (t : F) (A : SL(2, F)) :
    A * slCompanion t = -(slCompanion t * A) → t = 0 := by
  intro hA
  have htr : ((A : Matrix (Fin 2) (Fin 2) F) * (slCompanion t : Matrix (Fin 2) (Fin 2) F) *
      ((A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)).trace =
      (slCompanion t : Matrix (Fin 2) (Fin 2) F).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hconj : A * slCompanion t * A⁻¹ = -slCompanion t := by
    calc
      A * slCompanion t * A⁻¹ = -(slCompanion t * A) * A⁻¹ := by rw [hA]
      _ = -(slCompanion t * A * A⁻¹) := by simp
      _ = -slCompanion t := by rw [mul_assoc, mul_inv_cancel, mul_one]
  have htr2 : ((A * slCompanion t * A⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace =
      -((slCompanion t : Matrix (Fin 2) (Fin 2) F).trace) := by
    rw [hconj, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, htr,
    coe_slCompanion, TauCeti.trace_companionFinTwo] at htr2
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  exact mul_left_cancel₀ h2 (by linear_combination htr2)

private theorem sl_anticommute_zmod {p : ℕ} (hp : p.Prime) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.sq_add_sq p (-1)

private theorem sl_anticommute_slCompanion_zero_exists {F : Type*} [Field F] [Finite F] :
    ∃ B : SL(2, F), B * slCompanion (0 : F) = -(slCompanion (0 : F) * B) := by
  let p := ringChar F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨a, b, hab⟩ := sl_anticommute_zmod hp_prime
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hsq : f a ^ 2 + f b ^ 2 = -1 := by
    simpa [← map_pow, ← map_add, map_neg, map_one] using congrArg f hab
  have hdet : (Matrix.of ![![f a, f b], ![f b, -(f a)]]).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination -hsq
  let B : SL(2, F) := ⟨Matrix.of ![![f a, f b], ![f b, -(f a)]], hdet⟩
  refine ⟨B, ?_⟩
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_mul, coe_slCompanion_eq_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]

private theorem norm_algebraMap_add_smul_elliptic (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) (x y : F) :
    Algebra.norm F (algebraMap F E x + y • (((pslEllipticGen F E) ^ b : Eˣ) : E)) =
      x ^ 2 + pslEllipticTrace F E b * x * y + y ^ 2 := by
  let _ := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  set u : Eˣ := (pslEllipticGen F E) ^ b
  have htr : algebraMap F E (pslEllipticTrace F E b) = (u : E) + (u : E) ^ Fintype.card F := by
    rw [algebraMap_pslEllipticTrace, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul,
      mul_comm b]
  have hnm : (1 : E) = (u : E) * (u : E) ^ Fintype.card F := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, mul_comm b, zpow_mul,
      zpow_natCast, ← Units.val_pow_eq_pow_val, pslEllipticGen_pow_card, Units.val_inv_eq_inv_val,
      inv_zpow, ← Units.val_zpow_eq_zpow_val]
    simpa [Units.val_inv_eq_inv_val] using (Units.mul_inv (pslEllipticGen F E ^ b)).symm
  have hcard := Algebra.IsQuadraticExtension.finrank_eq_two F E
  apply (algebraMap F E).injective
  rw [FiniteField.algebraMap_norm_eq_pow_sum F E, hcard, Nat.card_eq_fintype_card,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    show (1 : ℕ) + Fintype.card F = Fintype.card F + 1 by ring, pow_succ,
    map_add, map_add, map_pow, map_mul, map_mul, map_pow, Algebra.smul_def]
  have hpow : (algebraMap F E x + algebraMap F E y * (u : E)) ^ Fintype.card F =
      algebraMap F E x + algebraMap F E y * (u : E) ^ Fintype.card F := by
    have h1 := map_add (FiniteField.frobeniusAlgHom F E) (algebraMap F E x)
      (algebraMap F E y * (u : E))
    simp only [FiniteField.frobeniusAlgHom_apply, map_mul] at h1
    have hx : (algebraMap F E x) ^ Fintype.card F = algebraMap F E x := by
      rw [← map_pow, FiniteField.pow_card]
    have hy : (algebraMap F E y) ^ Fintype.card F = algebraMap F E y := by
      rw [← map_pow, FiniteField.pow_card]
    rw [hx, hy] at h1
    exact h1
  rw [hpow, htr]
  linear_combination -(algebraMap F E y) ^ 2 * hnm

private theorem elliptic_linear_indep_norm_one (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    ∀ x y : F, algebraMap F E x + y • (((pslEllipticGen F E) ^ b : Eˣ) : E) = 0 →
      x = 0 ∧ y = 0 := by
  intro x y hxy
  by_cases hy : y = 0
  · subst hy
    simp only [zero_smul, add_zero] at hxy
    exact ⟨(algebraMap F E).injective (by simpa using hxy), rfl⟩
  · exfalso
    refine hb ⟨-x / y, ?_⟩
    have h : algebraMap F E y * (((pslEllipticGen F E) ^ b : Eˣ) : E) = -algebraMap F E x := by
      rw [Algebra.smul_def] at hxy
      exact eq_neg_of_add_eq_zero_right hxy
    have hyE : algebraMap F E y ≠ 0 := by
      intro hy0
      exact hy ((algebraMap F E).injective (by simpa using hy0))
    rw [map_div₀, map_neg]
    exact (eq_div_of_mul_eq hyE (by linear_combination h)).symm

private theorem elliptic_sl_equiv_normOne (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    Nat.card {A : SL(2, F) // A * slCompanion (pslEllipticTrace F E b) =
        slCompanion (pslEllipticTrace F E b) * A} = Fintype.card F + 1 := by
  classical
  have : Finite E := Module.finite_of_finite F
  set u : Eˣ := (pslEllipticGen F E) ^ b
  set t : F := pslEllipticTrace F E b
  have hindep : ∀ x y : F, algebraMap F E x + y • (u : E) = 0 → x = 0 ∧ y = 0 :=
    elliptic_linear_indep_norm_one F E hb
  have hmat_indep : ∀ x y : F,
      x • (1 : Matrix (Fin 2) (Fin 2) F) + y • (slCompanion t : Matrix (Fin 2) (Fin 2) F) = 0 →
        x = 0 ∧ y = 0 := by
    intro x y hxy
    have h10 := congrFun₂ hxy 1 0
    have h00 := congrFun₂ hxy 0 0
    have hrep10 : (slCompanion t : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      rw [coe_slCompanion_eq_of]; simp
    have hrep00 : (slCompanion t : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
      rw [coe_slCompanion_eq_of]; simp
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq, smul_eq_mul,
      mul_zero, mul_one, zero_add, hrep10, hrep00, Matrix.zero_apply] at h10 h00
    exact ⟨by simpa [h10] using h00, h10⟩
  have hnorm_ker :
      Nat.card (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ).ker = Fintype.card F + 1 := by
    have hsurj := normUnits_surjective F E
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    have hmul := Subgroup.card_mul_index (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ).ker
    rw [Subgroup.index_eq_card, hq, Nat.card_units, Nat.card_units, natCard_quad_ext F E,
      Nat.card_eq_fintype_card (α := F)] at hmul
    have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    have hfac : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
      have hq2 : 1 ≤ Fintype.card F := Fintype.card_pos
      have hqsq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hq2
      zify [hq2, hqsq]; ring
    have hmul' : Nat.card (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ).ker *
        (Fintype.card F - 1) = (Fintype.card F + 1) * (Fintype.card F - 1) := by
      rw [hfac]
      exact hmul
    exact Nat.eq_of_mul_eq_mul_right hpos hmul'
  have hbasis : ∀ z : Eˣ, TauCeti.Algebra.normUnits F z = 1 →
      ∃ x y : F, (z : E) = algebraMap F E x + y • (u : E) := by
    intro z _
    let b2 : Fin 2 → E := ![1, (u : E)]
    have hli : LinearIndependent F b2 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : algebraMap F E (c 0) + (c 1) • (u : E) = 0 := by
        simpa [b2, Fin.sum_univ_two, Algebra.smul_def] using hc
      have h00 := hindep (c 0) (c 1) hc'
      fin_cases i <;> [exact h00.1; exact h00.2]
    have htop : Submodule.span F (Set.range b2) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin,
          Algebra.IsQuadraticExtension.finrank_eq_two F E])
    have hzmem : (z : E) ∈ Submodule.span F (Set.range b2) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hzmem
    obtain ⟨c, hc⟩ := hzmem
    exact ⟨c 0, c 1, by simpa [b2, Fin.sum_univ_two, Algebra.smul_def] using hc.symm⟩
  let S := {A : SL(2, F) // A * slCompanion t = slCompanion t * A}
  let K := (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ).ker
  let hinj_fun : S → K := fun A =>
    let hcomm := (sl_commute_slCompanion_iff t A.1).mp A.2
    let x : F := hcomm.choose
    let y : F := hcomm.choose_spec.choose
    have hxy : (A.1 : Matrix (Fin 2) (Fin 2) F) =
        x • (1 : Matrix (Fin 2) (Fin 2) F) +
          y • (slCompanion t : Matrix (Fin 2) (Fin 2) F) :=
      hcomm.choose_spec.choose_spec
    have hdet1 : x ^ 2 + t * x * y + y ^ 2 = 1 := by
      rw [← det_add_smul_slCompanion t x y, ← hxy, A.1.det_coe]
    have hnorm : Algebra.norm F (algebraMap F E x + y • (u : E)) = 1 := by
      rw [norm_algebraMap_add_smul_elliptic F E b x y]
      exact hdet1
    have hz0 : algebraMap F E x + y • (u : E) ≠ 0 := by
      intro h0
      rw [h0, Algebra.norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    ⟨Units.mk0 _ hz0, by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      rw [TauCeti.Algebra.coe_normUnits, Units.val_mk0, Units.val_one]
      exact hnorm⟩
  have hbij : Function.Bijective hinj_fun := by
    constructor
    · rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ heq
      have hval : (hinj_fun ⟨A₁, hA₁⟩ : Eˣ).val = (hinj_fun ⟨A₂, hA₂⟩ : Eˣ).val :=
        congrArg (fun z : K => (z.1 : E)) heq
      change algebraMap F E _ + _ • (u : E) = algebraMap F E _ + _ • (u : E) at hval
      have hc₁ := (sl_commute_slCompanion_iff t A₁).mp hA₁
      have hc₂ := (sl_commute_slCompanion_iff t A₂).mp hA₂
      have hdiff : algebraMap F E (hc₁.choose - hc₂.choose) +
          (hc₁.choose_spec.choose - hc₂.choose_spec.choose) • (u : E) = 0 := by
        rw [map_sub, sub_smul]
        linear_combination hval
      have h00 := hindep _ _ hdiff
      have hx : hc₁.choose = hc₂.choose := sub_eq_zero.mp h00.1
      have hy : hc₁.choose_spec.choose = hc₂.choose_spec.choose := sub_eq_zero.mp h00.2
      have hM : (A₁ : Matrix (Fin 2) (Fin 2) F) = (A₂ : Matrix (Fin 2) (Fin 2) F) := by
        rw [hc₁.choose_spec.choose_spec, hc₂.choose_spec.choose_spec]
        exact congrArg₂ (fun p q : F => p • (1 : Matrix (Fin 2) (Fin 2) F) +
          q • (slCompanion t : Matrix (Fin 2) (Fin 2) F)) hx hy
      exact Subtype.ext (Subtype.ext hM)
    · rintro ⟨z, hz⟩
      rw [MonoidHom.mem_ker] at hz
      obtain ⟨x, y, hxy⟩ := hbasis z hz
      have hnorm : Algebra.norm F (algebraMap F E x + y • (u : E)) = 1 := by
        rw [← hxy, ← TauCeti.Algebra.coe_normUnits, hz, Units.val_one]
      rw [norm_algebraMap_add_smul_elliptic] at hnorm
      have hdet : (x • (1 : Matrix (Fin 2) (Fin 2) F) +
          y • (slCompanion t : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
        rw [det_add_smul_slCompanion]
        exact hnorm
      let A : SL(2, F) := ⟨_, hdet⟩
      have hcomm : A * slCompanion t = slCompanion t * A :=
        (sl_commute_slCompanion_iff t A).mpr ⟨x, y, rfl⟩
      refine ⟨⟨A, hcomm⟩, Subtype.ext (Units.ext ?_)⟩
      change algebraMap F E _ + _ • (u : E) = (z : E)
      have hcA := (sl_commute_slCompanion_iff t A).mp hcomm
      have hdiffM : (hcA.choose - x) • (1 : Matrix (Fin 2) (Fin 2) F) +
          (hcA.choose_spec.choose - y) • (slCompanion t : Matrix (Fin 2) (Fin 2) F) = 0 := by
        have h1 : (A : Matrix (Fin 2) (Fin 2) F) =
            hcA.choose • (1 : Matrix (Fin 2) (Fin 2) F) +
              hcA.choose_spec.choose • (slCompanion t : Matrix (Fin 2) (Fin 2) F) :=
          hcA.choose_spec.choose_spec
        have h2 : (A : Matrix (Fin 2) (Fin 2) F) =
            x • (1 : Matrix (Fin 2) (Fin 2) F) +
              y • (slCompanion t : Matrix (Fin 2) (Fin 2) F) := rfl
        have h3 : (hcA.choose • (1 : Matrix (Fin 2) (Fin 2) F) +
              hcA.choose_spec.choose • (slCompanion t : Matrix (Fin 2) (Fin 2) F)) -
            (x • (1 : Matrix (Fin 2) (Fin 2) F) +
              y • (slCompanion t : Matrix (Fin 2) (Fin 2) F)) = 0 := by
          rw [← h1, ← h2, sub_self]
        rw [sub_smul, sub_smul]
        ext i j
        have hij := congrFun₂ h3 i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at hij ⊢
        linear_combination hij
      have h00 := hmat_indep _ _ hdiffM
      have hx : hcA.choose = x := sub_eq_zero.mp h00.1
      have hy : hcA.choose_spec.choose = y := sub_eq_zero.mp h00.2
      rw [hxy]
      exact congrArg₂ (fun p q : F => algebraMap F E p + q • (u : E)) hx hy
  rw [Nat.card_congr (Equiv.ofBijective hinj_fun hbij), hnorm_ker]

private theorem natCard_centralizer_pslRepT_of_char_two (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F = 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    Nat.card (Subgroup.centralizer {pslRepT F E b}) = Fintype.card F + 1 := by
  set t : F := pslEllipticTrace F E b
  let S_psl := Subgroup.centralizer {pslRepT F E b}
  let S_sl := {A : SL(2, F) // A * slCompanion t = slCompanion t * A}
  have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
  have hneg (M : SL(2, F)) : -M = M := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    linear_combination -(M i j) * htwo
  let φ : S_sl → S_psl := fun A => ⟨(A.1 : PSL(2, F)), by
    rw [Subgroup.mem_centralizer_singleton_iff]
    dsimp only [Commute, SemiconjBy]
    rw [pslRepT_def, slRepT_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, A.2]⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro A₁ A₂ h
      have hmk : (A₁.1 : PSL(2, F)) = (A₂.1 : PSL(2, F)) := congrArg Subtype.val h
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with h' | h'
      · exact Subtype.ext h'.symm
      · rw [hneg] at h'
        exact Subtype.ext h'.symm
    · rintro ⟨g, hg⟩
      induction g using QuotientGroup.induction_on with | H A => ?_
      rw [Subgroup.mem_centralizer_singleton_iff] at hg
      dsimp only [Commute, SemiconjBy] at hg
      rw [pslRepT_def, slRepT_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hg
      have hA : A * slCompanion t = slCompanion t * A := by
        rcases hg with h | h
        · exact h.symm
        · rw [hneg] at h
          exact h.symm
      exact ⟨⟨A, hA⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
  exact elliptic_sl_equiv_normOne F E hb

private theorem sl_zpowers_neg_one_mem_iff {F : Type*} [Field F] {S_sl : Subgroup SL(2, F)}
    (hneg_mem : (-1 : SL(2, F)) ∈ S_sl) (A : SL(2, F)) (hA : A ∈ S_sl) :
    (⟨A, hA⟩ : S_sl) ∈ Subgroup.zpowers (⟨(-1 : SL(2, F)), hneg_mem⟩ : S_sl) ↔
      A = 1 ∨ A = -1 := by
  rw [Subgroup.mem_zpowers_iff]
  have hsq : (⟨(-1 : SL(2, F)), hneg_mem⟩ : S_sl) ^ (2 : ℤ) = 1 := by
    ext; simp
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (⟨(-1 : SL(2, F)), hneg_mem⟩ : S_sl) ^ n = ⟨A, hA⟩ := hn
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow] at hn'
      exact (congrArg Subtype.val hn').symm
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, zpow_one, one_mul] at hn'
      exact (congrArg Subtype.val hn').symm
  · rintro (rfl | rfl)
    · exact ⟨0, by ext; simp⟩
    · exact ⟨1, by ext; simp⟩

private theorem natCard_centralizer_pslRepT_of_trace_ne_zero (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F ≠ 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E))
    (htr : pslEllipticTrace F E b ≠ 0) :
    Nat.card (Subgroup.centralizer {pslRepT F E b}) = (Fintype.card F + 1) / 2 := by
  set t : F := pslEllipticTrace F E b
  let S_psl := Subgroup.centralizer {pslRepT F E b}
  let S_sl := Subgroup.centralizer {slCompanion t}
  let π : S_sl →* S_psl := {
    toFun := fun A => ⟨(A.1 : PSL(2, F)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      dsimp only [Commute, SemiconjBy]
      rw [pslRepT_def, slRepT_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        (Subgroup.mem_centralizer_singleton_iff.mp A.2).eq]⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun A B => by
      apply Subtype.ext
      change ((A.1 * B.1 : SL(2, F)) : PSL(2, F)) = (A.1 : PSL(2, F)) * (B.1 : PSL(2, F))
      rw [QuotientGroup.mk_mul] }
  have hsurj : Function.Surjective π := by
    rintro ⟨g, hg⟩
    induction g using QuotientGroup.induction_on with | H A => ?_
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    dsimp only [Commute, SemiconjBy] at hg
    rw [pslRepT_def, slRepT_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hg
    rcases hg with h | h
    · exact ⟨⟨A, Subgroup.mem_centralizer_singleton_iff.mpr h.symm⟩, rfl⟩
    · exfalso
      have h' : A * slCompanion t = -(slCompanion t * A) := by
        have h'' : slCompanion t * A = -(A * slCompanion t) := h
        rw [h'', neg_neg]
      exact htr (sl_anticommute_slCompanion_trace_eq_zero hchar t A h')
  have hneg_mem : (-1 : SL(2, F)) ∈ S_sl := Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  have hker : π.ker = Subgroup.zpowers (⟨(-1 : SL(2, F)), hneg_mem⟩ : S_sl) := by
    ext ⟨A, hA⟩
    rw [sl_zpowers_neg_one_mem_iff hneg_mem A hA, MonoidHom.mem_ker, Subtype.ext_iff,
      OneMemClass.coe_one]
    change (A : PSL(2, F)) = 1 ↔ A = 1 ∨ A = -1
    rw [← QuotientGroup.mk_one, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (neg_neg 1).symm
  have hcardK : Nat.card π.ker = 2 := by
    rw [hker, Nat.card_zpowers, orderOf_eq_prime_iff]
    refine ⟨by ext; simp, ?_⟩
    intro h1
    have h00 := congrArg (fun M : S_sl => (M.1 : Matrix (Fin 2) (Fin 2) F) 0 0) h1
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq, OneMemClass.coe_one] at h00
    exact Ring.neg_one_ne_one_of_char_ne_two hchar h00
  have hq : Nat.card (S_sl ⧸ π.ker) = Nat.card S_psl :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
  have hmul := Subgroup.card_mul_index π.ker
  rw [Subgroup.index_eq_card, hq, hcardK] at hmul
  have hSsl : Nat.card S_sl = Fintype.card F + 1 := by
    have heq : S_sl ≃ {A : SL(2, F) // A * slCompanion t = slCompanion t * A} :=
      { toFun := fun ⟨A, hA⟩ => ⟨A, Subgroup.mem_centralizer_singleton_iff.mp hA⟩
        invFun := fun ⟨A, hA⟩ => ⟨A, Subgroup.mem_centralizer_singleton_iff.mpr hA⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq]
    exact elliptic_sl_equiv_normOne F E hb
  rw [hSsl] at hmul
  rw [← hmul, Nat.mul_div_right _ two_pos]

private theorem natCard_centralizer_pslRepT_of_trace_eq_zero (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F ≠ 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E))
    (htr : pslEllipticTrace F E b = 0) :
    Nat.card (Subgroup.centralizer {pslRepT F E b}) = Fintype.card F + 1 := by
  let S_psl := Subgroup.centralizer {pslRepT F E b}
  let S_sl := Subgroup.centralizer {slCompanion (0 : F)}
  let π : S_sl →* S_psl := {
    toFun := fun A => ⟨(A.1 : PSL(2, F)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      dsimp only [Commute, SemiconjBy]
      rw [pslRepT_def, slRepT_def, htr, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        (Subgroup.mem_centralizer_singleton_iff.mp A.2).eq]⟩
    map_one' := Subtype.ext rfl
    map_mul' := fun A B => by
      apply Subtype.ext
      change ((A.1 * B.1 : SL(2, F)) : PSL(2, F)) = (A.1 : PSL(2, F)) * (B.1 : PSL(2, F))
      rw [QuotientGroup.mk_mul] }
  have hBex := sl_anticommute_slCompanion_zero_exists (F := F)
  obtain ⟨B, hB⟩ := hBex
  have hB_mem : (B : PSL(2, F)) ∈ S_psl := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    dsimp only [Commute, SemiconjBy]
    rw [pslRepT_def, slRepT_def, htr, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    right
    exact neg_eq_iff_eq_neg.mp hB.symm
  have hind : π.range.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨⟨(B : PSL(2, F)), hB_mem⟩, fun y => ?_⟩
    by_cases hy : y ∈ π.range
    · refine (xor_iff_or_and_not_and _ _).mpr ⟨Or.inr hy, fun ⟨h1, _⟩ => ?_⟩
      obtain ⟨A₁, hA₁⟩ := hy
      obtain ⟨A₂, hA₂⟩ := h1
      have hmk : (A₁.1 : PSL(2, F)) * (B : PSL(2, F)) = (A₂.1 : PSL(2, F)) := by
        have h' := congrArg Subtype.val (hA₁ ▸ hA₂.symm)
        simpa [π] using h'
      rw [← QuotientGroup.mk_mul, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hmk
      have hcommA₁ : A₁.1 * slCompanion (0 : F) = slCompanion (0 : F) * A₁.1 :=
        Subgroup.mem_centralizer_singleton_iff.mp A₁.2
      have hcommA₂ : A₂.1 * slCompanion (0 : F) = slCompanion (0 : F) * A₂.1 :=
        Subgroup.mem_centralizer_singleton_iff.mp A₂.2
      have hAB_anti : (A₁.1 * B) * slCompanion (0 : F) = -(slCompanion (0 : F) * (A₁.1 * B)) := by
        calc
          (A₁.1 * B) * slCompanion 0 = A₁.1 * (B * slCompanion 0) := mul_assoc _ _ _
          _ = A₁.1 * -(slCompanion 0 * B) := by rw [hB]
          _ = -(A₁.1 * slCompanion 0 * B) := by simp [mul_assoc]
          _ = -(slCompanion 0 * A₁.1 * B) := by rw [hcommA₁]
          _ = -(slCompanion 0 * (A₁.1 * B)) := by simp [mul_assoc]
      have hAB_comm : (A₁.1 * B) * slCompanion (0 : F) = slCompanion (0 : F) * (A₁.1 * B) := by
        rcases hmk with h | h
        · rw [← h]; exact hcommA₂
        · have hneg' : A₁.1 * B = -A₂.1 := neg_eq_iff_eq_neg.mp h.symm
          rw [hneg', neg_mul, mul_neg, hcommA₂]
      have hneg_eq : -(slCompanion (0 : F) * (A₁.1 * B)) = slCompanion (0 : F) * (A₁.1 * B) :=
        hAB_anti.symm.trans hAB_comm
      have h0 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F)) hneg_eq
      have h00 := congrFun₂ h0 0 0
      have h10 := congrFun₂ h0 1 0
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at h00 h10
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
      have c00 : (slCompanion (0 : F) * (A₁.1 * B)) 0 0 = 0 :=
        mul_left_cancel₀ h2 (by linear_combination -h00)
      have c10 : (slCompanion (0 : F) * (A₁.1 * B)) 1 0 = 0 :=
        mul_left_cancel₀ h2 (by linear_combination -h10)
      have hdet := (slCompanion (0 : F) * (A₁.1 * B)).fin_two_mul_sub_mul_eq_one
      rw [c00, c10] at hdet
      exact one_ne_zero (by linear_combination -hdet)
    · refine (xor_iff_or_and_not_and _ _).mpr ⟨Or.inl ?_, fun ⟨_, h2⟩ => hy h2⟩
      rcases y with ⟨g, hg⟩
      induction g using QuotientGroup.induction_on with | H A => ?_
      rw [Subgroup.mem_centralizer_singleton_iff] at hg
      dsimp only [Commute, SemiconjBy] at hg
      rw [pslRepT_def, slRepT_def, htr, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hg
      rcases hg with h | h
      · exfalso
        exact hy ⟨⟨A, Subgroup.mem_centralizer_singleton_iff.mpr h.symm⟩, rfl⟩
      · have hAB_comm : (A * B) * slCompanion (0 : F) = slCompanion (0 : F) * (A * B) := by
          have hA_anti : A * slCompanion (0 : F) = -(slCompanion (0 : F) * A) := by
            have h'' : slCompanion (0 : F) * A = -(A * slCompanion (0 : F)) := h
            rw [h'', neg_neg]
          calc
            (A * B) * slCompanion 0 = A * (B * slCompanion 0) := mul_assoc _ _ _
            _ = A * -(slCompanion 0 * B) := by rw [hB]
            _ = -(A * slCompanion 0 * B) := by simp [mul_assoc]
            _ = -(-(slCompanion 0 * A) * B) := by rw [hA_anti]
            _ = slCompanion 0 * (A * B) := by simp [mul_assoc]
        refine ⟨⟨A * B, Subgroup.mem_centralizer_singleton_iff.mpr hAB_comm⟩, ?_⟩
        apply Subtype.ext
        change ((A * B : SL(2, F)) : PSL(2, F)) = (A : PSL(2, F)) * (B : PSL(2, F))
        rw [QuotientGroup.mk_mul]
  have hneg_mem : (-1 : SL(2, F)) ∈ S_sl := Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  have hker : π.ker = Subgroup.zpowers (⟨(-1 : SL(2, F)), hneg_mem⟩ : S_sl) := by
    ext ⟨A, hA⟩
    rw [sl_zpowers_neg_one_mem_iff hneg_mem A hA, MonoidHom.mem_ker, Subtype.ext_iff,
      OneMemClass.coe_one]
    change (A : PSL(2, F)) = 1 ↔ A = 1 ∨ A = -1
    rw [← QuotientGroup.mk_one, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (neg_neg 1).symm
  have hcardK : Nat.card π.ker = 2 := by
    rw [hker, Nat.card_zpowers, orderOf_eq_prime_iff]
    refine ⟨by ext; simp, ?_⟩
    intro h1
    have h00 := congrArg (fun M : S_sl => (M.1 : Matrix (Fin 2) (Fin 2) F) 0 0) h1
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq, OneMemClass.coe_one] at h00
    exact Ring.neg_one_ne_one_of_char_ne_two hchar h00
  have hcardR : Nat.card π.range = (Fintype.card F + 1) / 2 := by
    have hq : Nat.card (S_sl ⧸ π.ker) = Nat.card π.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
    have hmul := Subgroup.card_mul_index π.ker
    rw [Subgroup.index_eq_card, hq, hcardK] at hmul
    have hSsl : Nat.card S_sl = Fintype.card F + 1 := by
      have heq : S_sl ≃ {A : SL(2, F) // A * slCompanion (pslEllipticTrace F E b) =
            slCompanion (pslEllipticTrace F E b) * A} :=
        { toFun := fun ⟨A, hA⟩ => ⟨A, by
            rw [htr]; exact Subgroup.mem_centralizer_singleton_iff.mp hA⟩
          invFun := fun ⟨A, hA⟩ => ⟨A, Subgroup.mem_centralizer_singleton_iff.mpr (by
            rw [← htr]; exact hA)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq]
      exact elliptic_sl_equiv_normOne F E hb
    rw [hSsl] at hmul
    rw [← hmul, Nat.mul_div_right _ two_pos]
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  have hdvd : 2 ∣ Fintype.card F + 1 := by
    obtain ⟨k, hk⟩ := hodd; rw [hk]; exact ⟨k + 1, by omega⟩
  rw [← Subgroup.card_mul_index π.range, hind, hcardR, mul_comm, Nat.mul_div_cancel' hdvd]

/-- Class size of `pslRepT F E b` in `PSL(2, F)` when `ringChar F = 2` and `τ₀ ^ b ∉ F` is
`q * (q - 1)`. -/
theorem ncard_carrier_pslRepT_of_char_two (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (ConjClasses.mk (pslRepT F E b)).carrier.ncard =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega); nlinarith
  refine TauCeti.index_eq_of_natCard_eq_mul (Nat.succ_pos _)
    (natCard_centralizer_pslRepT_of_char_two F E hchar hb) ?_
  rw [natCard_psl_of_char_two F hchar]; zify [hq, hq3]; ring

/-- Class size of `pslRepT F E b` in `PSL(2, F)` when `ringChar F ≠ 2`, `τ₀ ^ b ∉ F`, and
`pslEllipticTrace F E b ≠ 0` is `q * (q - 1)`. -/
theorem ncard_carrier_pslRepT_of_trace_ne_zero (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E))
    (htr : pslEllipticTrace F E b ≠ 0) :
    (ConjClasses.mk (pslRepT F E b)).carrier.ncard =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [ConjClasses.ncard_carrier_mk]
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega); nlinarith
  refine TauCeti.index_eq_of_natCard_eq_mul (by omega)
    (natCard_centralizer_pslRepT_of_trace_ne_zero F E hchar hb htr) ?_
  rw [natCard_psl_of_char_ne_two F hchar]
  have h1 : (Fintype.card F + 1) / 2 = k + 1 := by omega
  have hmul : 2 * ((k + 1) * (Fintype.card F * (Fintype.card F - 1))) =
      Fintype.card F ^ 3 - Fintype.card F := by
    zify [hq, hq3]
    have hk2 : 2 * ((k : ℤ) + 1) = (Fintype.card F : ℤ) + 1 := by omega
    calc 2 * (((k : ℤ) + 1) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1)))
        = (2 * ((k : ℤ) + 1)) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1)) := by ring
      _ = ((Fintype.card F : ℤ) + 1) * ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1)) := by
          rw [hk2]
      _ = (Fintype.card F : ℤ) ^ 3 - (Fintype.card F : ℤ) := by ring
  rw [h1, ← hmul, Nat.mul_div_right _ two_pos]

/-- Class size of `pslRepT F E b` in `PSL(2, F)` when `ringChar F ≠ 2`, `τ₀ ^ b ∉ F`, and
`pslEllipticTrace F E b = 0` is `q * (q - 1) / 2`. -/
theorem ncard_carrier_pslRepT_of_trace_eq_zero (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E))
    (htr : pslEllipticTrace F E b = 0) :
    (ConjClasses.mk (pslRepT F E b)).carrier.ncard =
      Fintype.card F * (Fintype.card F - 1) / 2 := by
  rw [ConjClasses.ncard_carrier_mk]
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega); nlinarith
  have hdvd : 2 ∣ Fintype.card F * (Fintype.card F - 1) := by
    rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  refine TauCeti.index_eq_of_natCard_eq_mul (Nat.succ_pos _)
    (natCard_centralizer_pslRepT_of_trace_eq_zero F E hchar hb htr) ?_
  rw [natCard_psl_of_char_ne_two F hchar]
  have hmul : 2 * ((Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1) / 2)) =
      Fintype.card F ^ 3 - Fintype.card F := by
    calc 2 * ((Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1) / 2))
        = (Fintype.card F + 1) * (2 * (Fintype.card F * (Fintype.card F - 1) / 2)) := by ring
      _ = (Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1)) := by
          rw [Nat.mul_div_cancel' hdvd]
      _ = Fintype.card F ^ 3 - Fintype.card F := by zify [hq, hq3]; ring
  rw [← hmul, Nat.mul_div_right _ two_pos]

end EllipticClassSizes

/-! ### Pairwise non-conjugacy and classification theorems -/

section Classification

private theorem isConj_toGL_of_isConj_psl {F : Type*} [Field F] {A B : SL(2, F)}
    (hconj : IsConj (A : PSL(2, F)) (B : PSL(2, F))) :
    IsConj (Matrix.SpecialLinearGroup.toGL A) (Matrix.SpecialLinearGroup.toGL B) ∨
      IsConj (Matrix.SpecialLinearGroup.toGL A) (-Matrix.SpecialLinearGroup.toGL B) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  induction c using QuotientGroup.induction_on with | H C => ?_
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hc
  rcases hc with h | h
  · left; refine isConj_iff.mpr ⟨Matrix.SpecialLinearGroup.toGL C, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, h]
  · right; refine isConj_iff.mpr ⟨Matrix.SpecialLinearGroup.toGL C, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    have h' : C * A * C⁻¹ = -B := neg_eq_iff_eq_neg.mp h.symm
    rw [h']; ext i j; simp

private theorem neg_diagGL_pair {F : Type*} [Field F] (u v : Fˣ) :
    -TauCeti.diagGL ![u, v] = TauCeti.diagGL ![-u, -v] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem neg_gl2NonSplitTorusHom {F : Type*} [Field F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (x : Eˣ) :
    -TauCeti.GL2NonSplitTorusHom F E x = TauCeti.GL2NonSplitTorusHom F E (-x) := by
  ext i j; simp [TauCeti.GL2NonSplitTorus.coe_gl2NonSplitTorusHom]

private theorem add_inv_sq_eq_iff {F : Type*} [Field F] (x y : Fˣ) :
    ((x : F) + ((x⁻¹ : Fˣ) : F)) ^ 2 = ((y : F) + ((y⁻¹ : Fˣ) : F)) ^ 2 ↔
      x = y ∨ x = y⁻¹ ∨ x = -y ∨ x = -y⁻¹ := by
  constructor
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
    · have hmul : ((x : F) - (y : F)) * ((x : F) - ((y⁻¹ : Fˣ) : F)) = 0 := by
        have hx : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := x.mul_inv
        have hy : (y : F) * ((y⁻¹ : Fˣ) : F) = 1 := y.mul_inv
        linear_combination (x : F) * hpos - hx + hy
      rcases mul_eq_zero.mp hmul with hxy | hxy
      · exact Or.inl (Units.ext (sub_eq_zero.mp hxy))
      · exact Or.inr (Or.inl (Units.ext (sub_eq_zero.mp hxy)))
    · have hmul : ((x : F) + (y : F)) * ((x : F) + ((y⁻¹ : Fˣ) : F)) = 0 := by
        have hx : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := x.mul_inv
        have hy : (y : F) * ((y⁻¹ : Fˣ) : F) = 1 := y.mul_inv
        linear_combination (x : F) * hneg - hx + hy
      rcases mul_eq_zero.mp hmul with hxy | hxy
      · exact Or.inr (Or.inr (Or.inl (Units.ext (eq_neg_of_add_eq_zero_left hxy))))
      · exact Or.inr (Or.inr (Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hxy))))
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]
    · have he1 : ((-y : Fˣ) : F) = -(y : F) := Units.val_neg y
      have he2 : (((-y : Fˣ)⁻¹ : Fˣ) : F) = -((y⁻¹ : Fˣ) : F) := by rw [inv_neg, Units.val_neg]
      rw [he1, he2]; ring
    · have he1 : ((-y⁻¹ : Fˣ) : F) = -((y⁻¹ : Fˣ) : F) := Units.val_neg y⁻¹
      have he2 : (((-y⁻¹ : Fˣ)⁻¹ : Fˣ) : F) = -(y : F) := by rw [inv_neg, inv_inv, Units.val_neg]
      rw [he1, he2]; ring

/-- `pslRepI` is not conjugate to `pslRepN`. -/
theorem not_isConj_pslRepI_pslRepN {F : Type*} [Field F] :
    ¬ IsConj (pslRepI : PSL(2, F)) pslRepN := by
  rw [pslRepI_def, pslRepN_def]; exact not_isConj_one_upperRightHom one_ne_zero

/-- `pslRepI` is not conjugate to `pslRepNPrime F E`. -/
theorem not_isConj_pslRepI_pslRepNPrime (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    ¬ IsConj (pslRepI : PSL(2, F)) (pslRepNPrime F E) := by
  rw [pslRepI_def, pslRepNPrime_def]; exact not_isConj_one_upperRightHom (pslSplitGen F E).ne_zero

/-- `pslRepI` is not conjugate to `pslRepS F E a` when `σ ^ a ≠ σ ^ (-a)`. -/
theorem not_isConj_pslRepI_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {a : ℤ}
    (ha1 : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    ¬ IsConj (pslRepI : PSL(2, F)) (pslRepS F E a) := by
  intro h
  rw [pslRepI_def, pslRepS_def, isConj_one_iff_eq_one, ← QuotientGroup.mk_one, eq_comm,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
  rcases h with h1 | h1
  · have h00 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 0 0) h1
    have h11 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 1 1) h1
    simp only [coe_slDiag, Matrix.diagonal_apply_eq, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq] at h00 h11
    exact ha1 (Units.ext (by rw [zpow_neg]; exact h00.trans h11.symm))
  · have h00 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 0 0) h1
    have h11 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 1 1) h1
    simp only [coe_slDiag, Matrix.diagonal_apply_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00 h11
    exact ha1 (Units.ext (by rw [zpow_neg]; exact h00.trans h11.symm))

/-- `pslRepI` is not conjugate to `pslRepT F E b`. -/
theorem not_isConj_pslRepI_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ} :
    ¬ IsConj (pslRepI : PSL(2, F)) (pslRepT F E b) := by
  intro h
  rw [pslRepI_def, pslRepT_def, slRepT_def, isConj_one_iff_eq_one, ← QuotientGroup.mk_one, eq_comm,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
  rcases h with h1 | h1
  · have h10 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 1 0) h1
    rw [coe_slCompanion_eq_of] at h10; simp at h10
  · have h10 := congrArg (fun M : SL(2, F) => (M : Matrix (Fin 2) (Fin 2) F) 1 0) h1
    rw [Matrix.SpecialLinearGroup.coe_neg, coe_slCompanion_eq_of] at h10; simp at h10

private theorem transvection_isConj_jordanGL {F : Type*} [Field F] {η : F} (hη : η ≠ 0) :
    IsConj (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η))
      (TauCeti.jordanGL (1 : Fˣ) (1 : F)) := by
  have hnot_scal : (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η) :
      Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨c, hc⟩
    have h01 := congrFun₂ hc 0 1
    simp [Matrix.SpecialLinearGroup.transvection_coe] at h01
    exact hη h01.symm
  refine TauCeti.isConj_jordanGL_one_of_trace_of_det hnot_scal ?_ ?_
  · rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.trace_fin_two]
    norm_num
  · rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
    simp

private theorem not_isConj_upperRightHom_pslRepS (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {η : F} (hη : η ≠ 0) {a : ℤ} :
    ¬ IsConj (Matrix.ProjectiveSpecialLinearGroup.upperRightHom η) (pslRepS F E a) := by
  intro h
  have heq : (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η : PSL(2, F)) =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom η :=
    (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply η).symm
  rw [← heq, pslRepS_def] at h
  have hgl := isConj_toGL_of_isConj_psl h; rw [toGL_slDiag] at hgl
  have hjord := transvection_isConj_jordanGL hη
  rcases hgl with h1 | h1
  · exact TauCeti.not_isConj_diagGL_jordanGL_one _ _ (1 : Fˣ) (hjord.symm.trans h1).symm
  · rw [neg_diagGL_pair] at h1
    exact TauCeti.not_isConj_diagGL_jordanGL_one _ _ (1 : Fˣ) (hjord.symm.trans h1).symm

/-- `pslRepN` is not conjugate to `pslRepS F E a`. -/
theorem not_isConj_pslRepN_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {a : ℤ} :
    ¬ IsConj (pslRepN : PSL(2, F)) (pslRepS F E a) := by
  rw [pslRepN_def]; exact not_isConj_upperRightHom_pslRepS F E one_ne_zero

/-- `pslRepNPrime F E` is not conjugate to `pslRepS F E a`. -/
theorem not_isConj_pslRepNPrime_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {a : ℤ} :
    ¬ IsConj (pslRepNPrime F E) (pslRepS F E a) := by
  rw [pslRepNPrime_def]; exact not_isConj_upperRightHom_pslRepS F E (pslSplitGen F E).ne_zero

private theorem isConj_neg_gl {F : Type*} [Field F] {X Y : GL (Fin 2) F}
    (h : IsConj X Y) : IsConj (-X) (-Y) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨c, ?_⟩
  apply Units.ext; ext i j
  have hcM : ((c * X * c⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      ((Y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j :=
    congrFun₂ (congrArg (fun M : GL (Fin 2) F => (M : Matrix (Fin 2) (Fin 2) F)) hc) i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Units.val_neg] at hcM ⊢
  rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg Neg.neg hcM

private theorem not_isConj_upperRightHom_pslRepT (F : Type) [Field F] [Finite F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {η : F} (hη : η ≠ 0) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    ¬ IsConj (Matrix.ProjectiveSpecialLinearGroup.upperRightHom η) (pslRepT F E b) := by
  intro h
  have heq : (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η : PSL(2, F)) =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom η :=
    (Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply η).symm
  rw [← heq, pslRepT_def, slRepT_def] at h
  have hgl := isConj_toGL_of_isConj_psl h; have hjord := transvection_isConj_jordanGL hη
  have hell : IsConj (Matrix.SpecialLinearGroup.toGL (slCompanion (pslEllipticTrace F E b)))
      (TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b)) := by
    rw [← slRepT_def]; exact isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb
  rcases hgl with h1 | h1
  · exact TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom (1 : Fˣ)
      ((pslEllipticGen F E) ^ b) (hjord.symm.trans (h1.trans hell))
  · have h1' : IsConj (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) η))
        (-(TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b))) :=
      h1.trans (isConj_neg_gl hell)
    rw [neg_gl2NonSplitTorusHom] at h1'
    exact TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom (1 : Fˣ)
      (-((pslEllipticGen F E) ^ b)) (hjord.symm.trans h1')

/-- `pslRepN` is not conjugate to `pslRepT F E b` when `τ₀ ^ b ∉ F`. -/
theorem not_isConj_pslRepN_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    ¬ IsConj (pslRepN : PSL(2, F)) (pslRepT F E b) := by
  rw [pslRepN_def]; exact not_isConj_upperRightHom_pslRepT F E one_ne_zero hb

/-- `pslRepNPrime F E` is not conjugate to `pslRepT F E b` when `τ₀ ^ b ∉ F`. -/
theorem not_isConj_pslRepNPrime_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    ¬ IsConj (pslRepNPrime F E) (pslRepT F E b) := by
  rw [pslRepNPrime_def]; exact not_isConj_upperRightHom_pslRepT F E (pslSplitGen F E).ne_zero hb

/-- Split semisimple `pslRepS F E a` and elliptic `pslRepT F E b` (`τ₀^b ∉ F`) are never
conjugate in `PSL(2, F)`. -/
theorem not_isConj_pslRepS_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {a b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    ¬ IsConj (pslRepS F E a) (pslRepT F E b) := by
  intro h; rw [pslRepS_def, pslRepT_def, slRepT_def] at h
  have hgl := isConj_toGL_of_isConj_psl h; rw [toGL_slDiag] at hgl
  have hell : IsConj (Matrix.SpecialLinearGroup.toGL (slCompanion (pslEllipticTrace F E b)))
      (TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b)) := by
    rw [← slRepT_def]; exact isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb
  rcases hgl with h1 | h1
  · exact TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom _ _ hb (h1.trans hell)
  · have h1' : IsConj (TauCeti.diagGL ![(pslSplitGen F E) ^ a, ((pslSplitGen F E) ^ a)⁻¹])
        (-(TauCeti.GL2NonSplitTorusHom F E ((pslEllipticGen F E) ^ b))) :=
      h1.trans (isConj_neg_gl hell)
    rw [neg_gl2NonSplitTorusHom] at h1'
    have hnb : ((-((pslEllipticGen F E) ^ b : Eˣ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
      rintro ⟨c, hc⟩; refine hb ⟨-c, ?_⟩
      rw [map_neg]; rw [Units.val_neg] at hc; exact neg_inj.mp (by linear_combination hc)
    exact TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom _ _ hnb h1'

private theorem isConj_slDiag_inv {F : Type*} [Field F] (u : Fˣ) :
    IsConj (slDiag u⁻¹) (slDiag u) := by
  let W : SL(2, F) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two_of]⟩
  refine isConj_iff.mpr ⟨W, ?_⟩
  have hWmul : W * slDiag u⁻¹ = slDiag u * W := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hsl1 : (slDiag u⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![((u⁻¹ : Fˣ) : F), 0], ![0, (u : F)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slDiag]
    have hsl2 : (slDiag u : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![(u : F), 0], ![0, ((u⁻¹ : Fˣ) : F)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slDiag]
    rw [hsl1, hsl2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    W * slDiag u⁻¹ * W⁻¹ = (slDiag u * W) * W⁻¹ := by rw [hWmul]
    _ = slDiag u := by rw [mul_assoc, mul_inv_cancel, mul_one]

private theorem psl_mk_neg_eq {F : Type*} [CommRing F] (A : SL(2, F)) :
    ((-A : SL(2, F)) : PSL(2, F)) = (A : PSL(2, F)) := by
  rw [QuotientGroup.eq_iff_div_mem]
  have hdiv : (-A) / A = (-1 : SL(2, F)) := by
    rw [← neg_one_mul A]
    exact mul_div_cancel_right _ _
  rw [hdiv]
  exact Subgroup.mem_center_iff.mpr fun g => by rw [neg_one_mul, mul_neg_one]

private theorem isConj_pslRepS_iff_zpow (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (a₁ a₂ : ℤ) :
    IsConj (pslRepS F E a₁) (pslRepS F E a₂) ↔
      (pslSplitGen F E) ^ a₁ = (pslSplitGen F E) ^ a₂ ∨
        (pslSplitGen F E) ^ a₁ = (pslSplitGen F E) ^ (-a₂) ∨
        (pslSplitGen F E) ^ a₁ = -((pslSplitGen F E) ^ a₂) ∨
        (pslSplitGen F E) ^ a₁ = -((pslSplitGen F E) ^ (-a₂)) := by
  constructor
  · intro h
    rw [pslRepS_def, pslRepS_def] at h
    have hgl := isConj_toGL_of_isConj_psl h
    rw [toGL_slDiag, toGL_slDiag] at hgl
    rcases hgl with h1 | h1
    · rw [TauCeti.isConj_diagGL_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by simpa [zpow_neg] using h1))
    · rw [neg_diagGL_pair, TauCeti.isConj_diagGL_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (by simpa [zpow_neg] using h1)))
  · rintro (h | h | h | h)
    · rw [pslRepS_def, pslRepS_def, h]
    · rw [pslRepS_def, pslRepS_def, h, zpow_neg]
      exact (QuotientGroup.mk' _).map_isConj (isConj_slDiag_inv _)
    · rw [pslRepS_def, pslRepS_def, h, ← neg_slDiag, psl_mk_neg_eq]
    · rw [pslRepS_def, pslRepS_def, h, ← neg_slDiag, zpow_neg, psl_mk_neg_eq]
      exact (QuotientGroup.mk' _).map_isConj (isConj_slDiag_inv _)

private theorem isConj_pslRepT_iff_zpow (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {b₁ b₂ : ℤ}
    (_hb₁ : (((pslEllipticGen F E) ^ b₁ : Eˣ) : E) ∉ Set.range (algebraMap F E))
    (hb₂ : (((pslEllipticGen F E) ^ b₂ : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    IsConj (pslRepT F E b₁) (pslRepT F E b₂) ↔
      (pslEllipticGen F E) ^ b₁ = (pslEllipticGen F E) ^ b₂ ∨
        (pslEllipticGen F E) ^ b₁ = (pslEllipticGen F E) ^ (-b₂) ∨
        (pslEllipticGen F E) ^ b₁ = -((pslEllipticGen F E) ^ b₂) ∨
        (pslEllipticGen F E) ^ b₁ = -((pslEllipticGen F E) ^ (-b₂)) := by
  let _ := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  set u₁ : Eˣ := (pslEllipticGen F E) ^ b₁
  set u₂ : Eˣ := (pslEllipticGen F E) ^ b₂
  have htr1 : algebraMap F E (pslEllipticTrace F E b₁) = (u₁ : E) + ((u₁⁻¹ : Eˣ) : E) := by
    rw [algebraMap_pslEllipticTrace_eq_add_neg]; simp [u₁, Units.val_zpow_eq_zpow_val, zpow_neg]
  have htr2 : algebraMap F E (pslEllipticTrace F E b₂) = (u₂ : E) + ((u₂⁻¹ : Eˣ) : E) := by
    rw [algebraMap_pslEllipticTrace_eq_add_neg]; simp [u₂, Units.val_zpow_eq_zpow_val, zpow_neg]
  have hconj_neg : IsConj (-slCompanion (-pslEllipticTrace F E b₂))
      (slCompanion (pslEllipticTrace F E b₂)) := by
    obtain ⟨z, hz⟩ := normUnits_surjective F E (-1 : Fˣ)
    let b_fin : Fin 2 → E := ![1, (u₂ : E)]
    have hindep := elliptic_linear_indep_norm_one F E hb₂
    have hli : LinearIndependent F b_fin := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : algebraMap F E (c 0) + (c 1) • (((pslEllipticGen F E) ^ b₂ : Eˣ) : E) = 0 := by
        simpa [b_fin, Fin.sum_univ_two, Algebra.smul_def, u₂] using hc
      have h00 := hindep (c 0) (c 1) hc'
      fin_cases i <;> [exact h00.1; exact h00.2]
    have htop : Submodule.span F (Set.range b_fin) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin,
          Algebra.IsQuadraticExtension.finrank_eq_two F E])
    have hzmem : (z : E) ∈ Submodule.span F (Set.range b_fin) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hzmem
    obtain ⟨c, hc⟩ := hzmem
    set x : F := c 0; set y : F := c 1
    have hxy : (z : E) = algebraMap F E x + y • (u₂ : E) := by
      simpa [b_fin, Fin.sum_univ_two, Algebra.smul_def] using hc.symm
    have hnorm : x ^ 2 + pslEllipticTrace F E b₂ * x * y + y ^ 2 = -1 := by
      rw [← norm_algebraMap_add_smul_elliptic F E b₂ x y, ← hxy, ← TauCeti.Algebra.coe_normUnits,
        hz, Units.val_neg, Units.val_one]
    let Kmat : Matrix (Fin 2) (Fin 2) F :=
      x • (1 : Matrix (Fin 2) (Fin 2) F) +
        y • (slCompanion (pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F)
    have hKdet : Kmat.det = -1 := by rw [det_add_smul_slCompanion]; exact hnorm
    let Dmat : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![(1 : F), -1]
    have hDdet : Dmat.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    let M : SL(2, F) := ⟨Dmat * Kmat, by rw [Matrix.det_mul, hDdet, hKdet]; norm_num⟩
    refine isConj_iff.mpr ⟨M⁻¹, ?_⟩
    have hconj' : M * slCompanion (pslEllipticTrace F E b₂) =
        (-slCompanion (-pslEllipticTrace F E b₂)) * M := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_neg]
      have hKcomm : Kmat * (slCompanion (pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F) =
          (slCompanion (pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F) * Kmat := by
        simp only [Kmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
      have hDconj : Dmat * (slCompanion (pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F) =
          -(slCompanion (-pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F) * Dmat := by
        rw [coe_slCompanion_eq_of, coe_slCompanion_eq_of]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
      calc (Dmat * Kmat) * (slCompanion (pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F)
          = Dmat * (Kmat * (slCompanion (pslEllipticTrace F E b₂) :
              Matrix (Fin 2) (Fin 2) F)) := Matrix.mul_assoc _ _ _
        _ = Dmat * ((slCompanion (pslEllipticTrace F E b₂) :
              Matrix (Fin 2) (Fin 2) F) * Kmat) := by rw [hKcomm]
        _ = (Dmat * (slCompanion (pslEllipticTrace F E b₂) :
              Matrix (Fin 2) (Fin 2) F)) * Kmat := by rw [← Matrix.mul_assoc]
        _ = -(slCompanion (-pslEllipticTrace F E b₂) : Matrix (Fin 2) (Fin 2) F) *
              (Dmat * Kmat) := by rw [hDconj, Matrix.mul_assoc]
    calc M⁻¹ * (-slCompanion (-pslEllipticTrace F E b₂)) * (M⁻¹)⁻¹
        = M⁻¹ * ((-slCompanion (-pslEllipticTrace F E b₂)) * M) := by rw [inv_inv, mul_assoc]
      _ = M⁻¹ * (M * slCompanion (pslEllipticTrace F E b₂)) := by rw [← hconj']
      _ = slCompanion (pslEllipticTrace F E b₂) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  constructor
  · intro h
    have htr := traceSq_eq_of_isConj h
    simp only [traceSq_pslRepT] at htr
    have htrE : (algebraMap F E (pslEllipticTrace F E b₁)) ^ 2 =
        (algebraMap F E (pslEllipticTrace F E b₂)) ^ 2 := by
      rw [← map_pow, ← map_pow, htr]
    rw [htr1, htr2] at htrE
    have hres := (add_inv_sq_eq_iff u₁ u₂).mp htrE
    simpa [u₁, u₂, zpow_neg] using hres
  · rintro (h | h | h | h)
    · have htr : pslEllipticTrace F E b₁ = pslEllipticTrace F E b₂ := by
        apply (algebraMap F E).injective
        rw [htr1, htr2, h]
      rw [pslRepT_def, slRepT_def, pslRepT_def, slRepT_def, htr]
    · have htr : pslEllipticTrace F E b₁ = pslEllipticTrace F E b₂ := by
        apply (algebraMap F E).injective
        have hu : u₁ = u₂⁻¹ := by simpa [u₁, u₂, zpow_neg] using h
        rw [htr1, htr2, hu, inv_inv, add_comm]
      rw [pslRepT_def, slRepT_def, pslRepT_def, slRepT_def, htr]
    · have htr : pslEllipticTrace F E b₁ = -pslEllipticTrace F E b₂ := by
        apply (algebraMap F E).injective
        rw [map_neg, htr1, htr2, h]
        have he1 : ((-u₂ : Eˣ) : E) = -(u₂ : E) := Units.val_neg u₂
        have he2 : (((-u₂ : Eˣ)⁻¹ : Eˣ) : E) = -((u₂⁻¹ : Eˣ) : E) := by
          rw [inv_neg, Units.val_neg]
        rw [he1, he2]
        ring
      rw [pslRepT_def, slRepT_def, pslRepT_def, slRepT_def, htr, ← psl_mk_neg_eq]
      exact (QuotientGroup.mk' _).map_isConj hconj_neg
    · have htr : pslEllipticTrace F E b₁ = -pslEllipticTrace F E b₂ := by
        apply (algebraMap F E).injective
        have hu : u₁ = -u₂⁻¹ := by simpa [u₁, u₂, zpow_neg] using h
        rw [map_neg, htr1, htr2, hu]
        have he1 : ((-u₂⁻¹ : Eˣ) : E) = -((u₂⁻¹ : Eˣ) : E) := Units.val_neg u₂⁻¹
        have he2 : (((-u₂⁻¹ : Eˣ)⁻¹ : Eˣ) : E) = -(u₂ : E) := by
          rw [inv_neg, inv_inv, Units.val_neg]
        rw [he1, he2]
        ring
      rw [pslRepT_def, slRepT_def, pslRepT_def, slRepT_def, htr, ← psl_mk_neg_eq]
      exact (QuotientGroup.mk' _).map_isConj hconj_neg

private theorem pslSplitGen_pow_neg_one_of_odd {F : Type} [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    (pslSplitGen F E) ^ ((Fintype.card F - 1) / 2) = -1 := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hkpos : 0 < k := by have := Fintype.one_lt_card (α := F); omega
  rw [show (Fintype.card F - 1) / 2 = k by omega]; set σ : Fˣ := pslSplitGen F E
  have hsq : ((σ ^ k : Fˣ) : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show k * 2 = Fintype.card F - 1 by omega,
      ← orderOf_pslSplitGen F E, pow_orderOf_eq_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exfalso; have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1)
    rw [orderOf_pslSplitGen F E] at hdvd; have := Nat.le_of_dvd hkpos hdvd; omega
  · exact Units.ext h1

private theorem pslEllipticGen_pow_neg_one_of_odd {F : Type} [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    (pslEllipticGen F E) ^ ((Fintype.card F + 1) / 2) = -1 := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  rw [show (Fintype.card F + 1) / 2 = k + 1 by omega]; set τ₀ : Eˣ := pslEllipticGen F E
  have hsq : ((τ₀ ^ (k + 1) : Eˣ) : E) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show (k + 1) * 2 = Fintype.card F + 1 by omega,
      ← orderOf_pslEllipticGen F E, pow_orderOf_eq_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exfalso; have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1)
    rw [orderOf_pslEllipticGen F E] at hdvd; have := Nat.le_of_dvd (Nat.succ_pos k) hdvd; omega
  · exact Units.ext h1

private theorem eq_of_dvd_sub_of_lt {N a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁' : a₁ < N)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ < N) (hd : (N : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ)) : a₁ = a₂ := by
  rcases hd with ⟨t, ht⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have : (N : ℤ) * t ≤ -(N : ℤ) := by nlinarith
    omega
  · omega
  · have : (N : ℤ) ≤ (N : ℤ) * t := by nlinarith
    omega

private theorem false_of_dvd_add_of_lt {N a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hsum : a₁ + a₂ < N) (hd : (N : ℤ) ∣ (a₁ : ℤ) - (-(a₂ : ℤ))) : False := by
  have hd' : (N : ℤ) ∣ (a₁ : ℤ) + (a₂ : ℤ) := by rwa [sub_neg_eq_add] at hd
  have := Int.le_of_dvd (by omega) hd'; omega

private theorem false_of_dvd_sub_half {k a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ k / 2)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ k / 2) (hd : ((2 * k : ℕ) : ℤ) ∣ (a₁ : ℤ) - ((a₂ : ℤ) + k)) :
    False := by
  rcases hd with ⟨t, ht⟩; have hk2 : 2 * (k / 2) ≤ k := by omega
  rcases le_or_gt 0 t with hge | hlt
  · have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
    have hmul : 0 ≤ (2 * (k : ℤ)) * t := by nlinarith
    have hmul' : 0 ≤ ((2 * k : ℕ) : ℤ) * t := by simpa using hmul
    omega
  · have hle : t ≤ -1 := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (2 * (k : ℤ)) * t ≤ -(2 * (k : ℤ)) := by nlinarith
    have hmul' : ((2 * k : ℕ) : ℤ) * t ≤ -(2 * (k : ℤ)) := by simpa using hmul
    omega

private theorem eq_of_zpow_rel_of_half {G : Type*} [CommGroup G] (g : G) (N : ℕ)
    (hord : orderOf g = 2 * N)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ N / 2) (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ N / 2)
    (hrel : g ^ (a₁ : ℤ) = g ^ (a₂ : ℤ) ∨ g ^ (a₁ : ℤ) = g ^ (-(a₂ : ℤ)) ∨
      g ^ (a₁ : ℤ) = g ^ ((a₂ : ℤ) + N) ∨ g ^ (a₁ : ℤ) = g ^ (-(a₂ : ℤ) + N)) : a₁ = a₂ := by
  have hdiv : ∀ m : ℤ, g ^ m = g ^ (a₁ : ℤ) ↔ ((2 * N : ℕ) : ℤ) ∣ (a₁ : ℤ) - m := fun m => by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one, eq_comm]
  rcases hrel with h | h | h | h
  · exact eq_of_dvd_sub_of_lt ha₁ (by omega) ha₂ (by omega) ((hdiv a₂).mp h.symm)
  · exact False.elim (false_of_dvd_add_of_lt ha₁ ha₂ (by omega) ((hdiv (-a₂)).mp h.symm))
  · exact False.elim (false_of_dvd_sub_half ha₁ ha₁' ha₂ ha₂' ((hdiv (a₂ + N)).mp h.symm))
  · rcases (hdiv (-a₂ + N)).mp h.symm with ⟨t, ht⟩
    have hN : 2 * (N / 2) ≤ N := by omega
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hle : t ≤ -1 := by omega
      have hmul : (2 * (N : ℤ)) * t ≤ -(2 * (N : ℤ)) := by nlinarith
      have hmul' : ((2 * N : ℕ) : ℤ) * t ≤ -(2 * (N : ℤ)) := by simpa using hmul
      omega
    · omega
    · have hge : 1 ≤ t := by omega
      have hmul : 2 * (N : ℤ) ≤ (2 * (N : ℤ)) * t := by nlinarith
      have hmul' : 2 * (N : ℤ) ≤ ((2 * N : ℕ) : ℤ) * t := by simpa using hmul
      omega

/-- In even characteristic, `pslRepS F E a₁` and `pslRepS F E a₂` with
`1 ≤ a₁, a₂ ≤ (q - 2) / 2` are conjugate iff `a₁ = a₂`. -/
theorem isConj_pslRepS_iff_of_even {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ (Fintype.card F - 2) / 2)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ (Fintype.card F - 2) / 2) :
    IsConj (pslRepS F E a₁) (pslRepS F E a₂) ↔ a₁ = a₂ := by
  have hcharP : CharP F 2 := ringChar.eq_iff.mp hchar
  have hneg : (-1 : Fˣ) = 1 := Units.ext (CharTwo.neg_eq 1)
  have hneg' (u : Fˣ) : -u = u := by rw [← neg_one_mul, hneg, one_mul]
  rw [isConj_pslRepS_iff_zpow]; simp only [hneg']
  have hord : orderOf (pslSplitGen F E) = Fintype.card F - 1 := orderOf_pslSplitGen F E
  have hdiv : ∀ m : ℤ, (pslSplitGen F E) ^ m = (pslSplitGen F E) ^ (a₁ : ℤ) ↔
      ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (a₁ : ℤ) - m := fun m => by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one, eq_comm]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  constructor
  · rintro (h | h | h | h)
    · exact eq_of_dvd_sub_of_lt ha₁ (by omega) ha₂ (by omega) ((hdiv a₂).mp h.symm)
    · exact False.elim (false_of_dvd_add_of_lt ha₁ ha₂ (by omega) ((hdiv (-a₂)).mp h.symm))
    · exact eq_of_dvd_sub_of_lt ha₁ (by omega) ha₂ (by omega) ((hdiv a₂).mp h.symm)
    · exact False.elim (false_of_dvd_add_of_lt ha₁ ha₂ (by omega) ((hdiv (-a₂)).mp h.symm))
  · rintro rfl; exact Or.inl rfl

/-- In odd characteristic, `pslRepS F E a₁` and `pslRepS F E a₂` with
`1 ≤ a₁, a₂ ≤ (q - 1) / 4` are conjugate iff `a₁ = a₂`. -/
theorem isConj_pslRepS_iff_of_odd {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁' : a₁ ≤ (Fintype.card F - 1) / 4)
    (ha₂ : 1 ≤ a₂) (ha₂' : a₂ ≤ (Fintype.card F - 1) / 4) :
    IsConj (pslRepS F E a₁) (pslRepS F E a₂) ↔ a₁ = a₂ := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hord : orderOf (pslSplitGen F E) = 2 * k := by rw [orderOf_pslSplitGen F E, hk]; omega
  have hneg (m : ℤ) : -((pslSplitGen F E) ^ m) = (pslSplitGen F E) ^ (m + k) := by
    rw [← neg_one_mul, ← show (pslSplitGen F E) ^ (k : ℤ) = -1 by
      simpa [zpow_natCast, show (Fintype.card F - 1) / 2 = k by omega] using
        pslSplitGen_pow_neg_one_of_odd E hchar, zpow_add, mul_comm]
  rw [isConj_pslRepS_iff_zpow]
  constructor
  · intro hrel
    simp only [hneg] at hrel
    exact eq_of_zpow_rel_of_half (pslSplitGen F E) k hord ha₁ (by omega) ha₂ (by omega) hrel
  · rintro rfl; exact Or.inl rfl

/-- Distinctness of `pslRepT F E b` on `1 ≤ b ≤ q / 2` in even characteristic. -/
theorem isConj_pslRepT_iff_of_even {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2)
    {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ Fintype.card F / 2)
    (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ Fintype.card F / 2) :
    IsConj (pslRepT F E b₁) (pslRepT F E b₂) ↔ b₁ = b₂ := by
  have heven : Even (Fintype.card F) := ringChar_eq_two_iff_even_card.mp hchar
  have h1 : (((pslEllipticGen F E) ^ (b₁ : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    refine pslEllipticGen_zpow_notMem_range_of_even F E heven fun hdvd => ?_
    have := Int.le_of_dvd (by omega) hdvd; omega
  have h2 : (((pslEllipticGen F E) ^ (b₂ : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    refine pslEllipticGen_zpow_notMem_range_of_even F E heven fun hdvd => ?_
    have := Int.le_of_dvd (by omega) hdvd; omega
  have : Finite E := Module.finite_of_finite F
  have hcharPF : CharP F 2 := ringChar.eq_iff.mp hchar
  have hcharPE : CharP E 2 := (Algebra.charP_iff F E 2).mp hcharPF
  have hneg : (-1 : Eˣ) = 1 := Units.ext (CharTwo.neg_eq 1)
  have hneg' (u : Eˣ) : -u = u := by rw [← neg_one_mul, hneg, one_mul]
  rw [isConj_pslRepT_iff_zpow F E h1 h2]; simp only [hneg']
  have hord : orderOf (pslEllipticGen F E) = Fintype.card F + 1 := orderOf_pslEllipticGen F E
  have hdiv : ∀ m : ℤ, (pslEllipticGen F E) ^ m = (pslEllipticGen F E) ^ (b₁ : ℤ) ↔
      ((Fintype.card F + 1 : ℕ) : ℤ) ∣ (b₁ : ℤ) - m := fun m => by
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one, eq_comm]
  constructor
  · rintro (h | h | h | h)
    · exact eq_of_dvd_sub_of_lt hb₁ (by omega) hb₂ (by omega) ((hdiv b₂).mp h.symm)
    · exact False.elim (false_of_dvd_add_of_lt hb₁ hb₂ (by omega) ((hdiv (-b₂)).mp h.symm))
    · exact eq_of_dvd_sub_of_lt hb₁ (by omega) hb₂ (by omega) ((hdiv b₂).mp h.symm)
    · exact False.elim (false_of_dvd_add_of_lt hb₁ hb₂ (by omega) ((hdiv (-b₂)).mp h.symm))
  · rintro rfl; exact Or.inl rfl

/-- Distinctness of `pslRepT F E b` on `1 ≤ b ≤ (q + 1) / 4` in odd characteristic. -/
theorem isConj_pslRepT_iff_of_odd {F : Type} [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2)
    {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ (Fintype.card F + 1) / 4)
    (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ (Fintype.card F + 1) / 4) :
    IsConj (pslRepT F E b₁) (pslRepT F E b₂) ↔ b₁ = b₂ := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have h1 : (((pslEllipticGen F E) ^ (b₁ : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
    have := Int.le_of_dvd (by omega) hdvd; omega
  have h2 : (((pslEllipticGen F E) ^ (b₂ : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
    have := Int.le_of_dvd (by omega) hdvd; omega
  have hord : orderOf (pslEllipticGen F E) = 2 * (k + 1) := by
    rw [orderOf_pslEllipticGen F E, hk]; omega
  have hneg (m : ℤ) : -((pslEllipticGen F E) ^ m) = (pslEllipticGen F E) ^ (m + (k + 1 : ℕ)) := by
    rw [← neg_one_mul]
    have hpow : (pslEllipticGen F E) ^ ((k + 1 : ℕ) : ℤ) = -1 := by
      rw [zpow_natCast, ← show (Fintype.card F + 1) / 2 = k + 1 by omega]
      exact pslEllipticGen_pow_neg_one_of_odd E hchar
    rw [← hpow, zpow_add, mul_comm]
  rw [isConj_pslRepT_iff_zpow F E h1 h2]
  constructor
  · intro hrel; simp only [hneg] at hrel
    exact eq_of_zpow_rel_of_half (pslEllipticGen F E) (k + 1) hord
      hb₁ (by omega) hb₂ (by omega) hrel
  · rintro rfl; exact Or.inl rfl

private theorem slDiag_pslSplitGen_zpow_ne_inv_of_even {F : Type} [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 2) / 2) :
    (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) := by
  intro h
  have h1 : (pslSplitGen F E) ^ (2 * a) = 1 := by
    have : (pslSplitGen F E) ^ ((2 * a : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
      conv_lhs => rhs; rw [h, zpow_neg]
      exact mul_inv_cancel ((pslSplitGen F E) ^ (a : ℤ))
    exact_mod_cast this
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  rw [orderOf_pslSplitGen F E] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd; omega

/-- Parameter space for conjugacy classes of `PSL(2, F)` in even characteristic `q`. -/
abbrev PSL2EvenParam (q : ℕ) :=
  Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 ((q - 2) / 2)) ⊕ ↥(Finset.Icc 1 (q / 2))

/-- Representative map from `PSL2EvenParam (Fintype.card F)` into `ConjClasses PSL(2, F)`. -/
noncomputable def pslConjClassOfEvenParam (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    PSL2EvenParam (Fintype.card F) → ConjClasses PSL(2, F)
  | .inl _ => ConjClasses.mk pslRepI
  | .inr (.inl _) => ConjClasses.mk pslRepN
  | .inr (.inr (.inl a)) => ConjClasses.mk (pslRepS F E a.1)
  | .inr (.inr (.inr b)) => ConjClasses.mk (pslRepT F E b.1)

/-- Injectivity of `pslConjClassOfEvenParam` in even characteristic. -/
theorem pslConjClassOfEvenParam_injective (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) :
    Function.Injective (pslConjClassOfEvenParam F E) := by
  have heven : Even (Fintype.card F) := ringChar_eq_two_iff_even_card.mp hchar
  have hell : ∀ b : Finset.Icc 1 (Fintype.card F / 2),
      (((pslEllipticGen F E) ^ (b.1 : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
    intro b
    refine pslEllipticGen_zpow_notMem_range_of_even F E heven fun hdvd => ?_
    have hb := Finset.mem_Icc.mp b.2
    have hle : (Fintype.card F + 1 : ℤ) ≤ b.1 := Int.le_of_dvd (by omega) hdvd
    omega
  rintro (u₁ | u₁ | a₁ | b₁) (u₂ | u₂ | a₂ | b₂) h
  · rfl
  · exact False.elim (not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepI_pslRepS F E (slDiag_pslSplitGen_zpow_ne_inv_of_even E
      a₂.1 (Finset.mem_Icc.mp a₂.2).1 (Finset.mem_Icc.mp a₂.2).2)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · rfl
  · exact False.elim (not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepN_pslRepT F E (hell b₂)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepI_pslRepS F E (slDiag_pslSplitGen_zpow_ne_inv_of_even E
      a₁.1 (Finset.mem_Icc.mp a₁.2).1 (Finset.mem_Icc.mp a₁.2).2)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · exact False.elim (not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · congr 3; exact Subtype.ext ((isConj_pslRepS_iff_of_even E hchar (Finset.mem_Icc.mp a₁.2).1
      (Finset.mem_Icc.mp a₁.2).2 (Finset.mem_Icc.mp a₂.2).1 (Finset.mem_Icc.mp a₂.2).2).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepS_pslRepT F E (hell b₂)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exact False.elim (not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · exact False.elim (not_isConj_pslRepN_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · exact False.elim (not_isConj_pslRepS_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
  · congr 3; exact Subtype.ext ((isConj_pslRepT_iff_of_even E hchar (Finset.mem_Icc.mp b₁.2).1
      (Finset.mem_Icc.mp b₁.2).2 (Finset.mem_Icc.mp b₂.2).1 (Finset.mem_Icc.mp b₂.2).2).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))

/-- Sum of class sizes over `PSL2EvenParam (Fintype.card F)` equals `|PSL(2, F)| = q^3 - q`,
proving bijectivity of `pslConjClassOfEvenParam` onto `ConjClasses PSL(2, F)` and hence
exhaustiveness of the representatives `I`, `N`, `S(a)`, `T(b)` in even characteristic. -/
theorem sum_ncard_even (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) :
    ∑ p ∈ (Finset.univ : Finset (PSL2EvenParam (Fintype.card F))),
        (pslConjClassOfEvenParam F E p).carrier.ncard =
      Nat.card PSL(2, F) := by
  classical
  have heven : Even (Fintype.card F) := ringChar_eq_two_iff_even_card.mp hchar
  obtain ⟨m, hm⟩ := heven
  have hmpos : 1 ≤ m := by have := Fintype.one_lt_card (α := F); omega
  have hq : Fintype.card F = 2 * m := by omega
  have ha_card : Fintype.card (Finset.Icc 1 ((Fintype.card F - 2) / 2)) = m - 1 := by
    rw [Fintype.card_coe, Nat.card_Icc, hq]; omega
  have hb_card : Fintype.card (Finset.Icc 1 (Fintype.card F / 2)) = m := by
    rw [Fintype.card_coe, Nat.card_Icc, hq]; omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique]
  change (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard +
      ((ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard +
        ((∑ a : Finset.Icc 1 ((Fintype.card F - 2) / 2),
            (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) +
          (∑ b : Finset.Icc 1 (Fintype.card F / 2),
            (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard))) =
    Nat.card PSL(2, F)
  have hI : (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard = 1 := by
    rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by
      ext x; rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_iff_eq_one, eq_comm],
      Set.ncard_singleton]
  have hN : (ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard = Fintype.card F ^ 2 - 1 :=
    ncard_carrier_pslRepN_of_char_two hchar
  have hs_sum : (∑ a : Finset.Icc 1 ((Fintype.card F - 2) / 2),
      (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) =
      (m - 1) * (Fintype.card F * (Fintype.card F + 1)) := by
    have hconst : ∀ a : Finset.Icc 1 ((Fintype.card F - 2) / 2),
        (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F + 1) := by
      intro a; rw [pslRepS_def]; refine ncard_carrier_slDiag_of_char_two hchar ?_
      have hne := slDiag_pslSplitGen_zpow_ne_inv_of_even E a.1 (Finset.mem_Icc.mp a.2).1
        (Finset.mem_Icc.mp a.2).2
      rwa [ne_eq, zpow_neg] at hne
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ha_card, smul_eq_mul]
  have ht_sum : (∑ b : Finset.Icc 1 (Fintype.card F / 2),
      (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard) =
      m * (Fintype.card F * (Fintype.card F - 1)) := by
    have hconst : ∀ b : Finset.Icc 1 (Fintype.card F / 2),
        (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F - 1) := by
      intro b
      refine ncard_carrier_pslRepT_of_char_two F E hchar ?_
      refine pslEllipticGen_zpow_notMem_range_of_even F E (ringChar_eq_two_iff_even_card.mp hchar)
        fun hdvd => ?_
      have hb := Finset.mem_Icc.mp b.2
      have hle : (Fintype.card F + 1 : ℤ) ≤ b.1 := Int.le_of_dvd (by omega) hdvd
      omega
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hb_card, smul_eq_mul]
  rw [hI, hN, hs_sum, ht_sum, natCard_psl_of_char_two F hchar, hq]
  have hm2 : 1 ≤ (2 * m) ^ 2 := by nlinarith
  have hm3 : 2 * m ≤ (2 * m) ^ 3 := by nlinarith
  have h1m : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have h2m : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  have hsq : (((2 * m) ^ 2 - 1 : ℕ) : ℤ) = (2 * (m : ℤ)) ^ 2 - 1 := by
    rw [Nat.cast_sub hm2]; push_cast; ring
  have hcub : (((2 * m) ^ 3 - 2 * m : ℕ) : ℤ) = (2 * (m : ℤ)) ^ 3 - 2 * (m : ℤ) := by
    rw [Nat.cast_sub hm3]; push_cast; ring
  rw [← Int.ofNat_inj]
  push_cast
  rw [h1m, h2m, hsq, hcub]
  ring

/-- Helper: an injection from a finite type into `ConjClasses PSL(2, F)` whose class sizes sum
to `|PSL(2, F)|` is a bijection. -/
theorem equiv_of_inj_sum_eq_aux {α : Type*} [Fintype α] {F : Type} [Field F] [Finite F]
    (f : α → ConjClasses PSL(2, F)) (hinj : Function.Injective f)
    (hsum : ∑ p ∈ (Finset.univ : Finset α), (f p).carrier.ncard = Nat.card PSL(2, F)) :
    Function.Bijective f := by
  classical
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Fintype PSL(2, F) := Fintype.ofFinite _
  let _ : Fintype (ConjClasses PSL(2, F)) := Fintype.ofFinite _
  refine ⟨hinj, fun c => ?_⟩
  have hsum_img : (∑ c ∈ Finset.image f Finset.univ, c.carrier.ncard) = Nat.card PSL(2, F) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]; exact hsum
  by_contra hc
  have hcnot : c ∉ Finset.image f Finset.univ := by simpa using hc
  have hpos : 0 < c.carrier.ncard := by
    rw [Set.ncard_pos]; obtain ⟨g, rfl⟩ := Quotient.exists_rep c
    exact ⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩
  have hle : ∑ d ∈ insert c (Finset.image f Finset.univ),
      d.carrier.ncard ≤ Fintype.card PSL(2, F) := by
    have htot : ∑ d : ConjClasses PSL(2, F), d.carrier.ncard = Fintype.card PSL(2, F) := by
      have hp : ∑ d : ConjClasses PSL(2, F), Fintype.card d.carrier =
          Fintype.card PSL(2, F) := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun ⟨_, x, _⟩ => x
            invFun := fun x => ⟨ConjClasses.mk x, x, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩
            left_inv := fun ⟨d, x, hx⟩ => by
              change x ∈ d.carrier at hx; rw [ConjClasses.mem_carrier_iff_mk_eq] at hx
              subst hx; rfl
            right_inv := fun _ => rfl }
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hp
    calc ∑ d ∈ insert c (Finset.image f Finset.univ), d.carrier.ncard
          ≤ ∑ d : ConjClasses PSL(2, F), d.carrier.ncard :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = Fintype.card PSL(2, F) := htot
  rw [Finset.sum_insert hcnot, hsum_img, Nat.card_eq_fintype_card] at hle; omega

/-- Bijective classification of `ConjClasses PSL(2, F)` in even characteristic (`ringChar F = 2`).
Total number of conjugacy classes: `1 + 1 + (q - 2) / 2 + q / 2 = q + 1`. -/
noncomputable def pslConjClassEquivEven (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) :
    PSL2EvenParam (Fintype.card F) ≃ ConjClasses PSL(2, F) :=
  Equiv.ofBijective (pslConjClassOfEvenParam F E)
    (equiv_of_inj_sum_eq_aux (pslConjClassOfEvenParam F E)
      (pslConjClassOfEvenParam_injective F E hchar) (sum_ncard_even F E hchar))

/-- Applying `pslConjClassEquivEven` agrees with `pslConjClassOfEvenParam`. -/
@[simp, grind =]
theorem pslConjClassEquivEven_apply (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2)
    (p : PSL2EvenParam (Fintype.card F)) :
    pslConjClassEquivEven F E hchar p = pslConjClassOfEvenParam F E p := by
  rw [pslConjClassEquivEven]; rfl

/-- `pslConjClassOfEvenParam` maps `.inl _` to the class of `pslRepI`. -/
@[simp, grind =]
theorem pslConjClassOfEvenParam_inl (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfEvenParam F E (.inl u) = ConjClasses.mk pslRepI := by
  rw [pslConjClassOfEvenParam]

/-- `pslConjClassOfEvenParam` maps `.inr (.inl _)` to the class of `pslRepN`. -/
@[simp, grind =]
theorem pslConjClassOfEvenParam_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfEvenParam F E (.inr (.inl u)) = ConjClasses.mk pslRepN := by
  rw [pslConjClassOfEvenParam]

/-- `pslConjClassOfEvenParam` maps `.inr (.inr (.inl a))` to the class of `pslRepS F E a`. -/
@[simp, grind =]
theorem pslConjClassOfEvenParam_inr_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (a : Finset.Icc 1 ((Fintype.card F - 2) / 2)) :
    pslConjClassOfEvenParam F E (.inr (.inr (.inl a))) = ConjClasses.mk (pslRepS F E a.1) := by
  rw [pslConjClassOfEvenParam]

/-- `pslConjClassOfEvenParam` maps `.inr (.inr (.inr b))` to the class of `pslRepT F E b`. -/
@[simp, grind =]
theorem pslConjClassOfEvenParam_inr_inr_inr (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (b : Finset.Icc 1 (Fintype.card F / 2)) :
    pslConjClassOfEvenParam F E (.inr (.inr (.inr b))) = ConjClasses.mk (pslRepT F E b.1) := by
  rw [pslConjClassOfEvenParam]

end Classification

end Papers.arxiv_2402_10467
