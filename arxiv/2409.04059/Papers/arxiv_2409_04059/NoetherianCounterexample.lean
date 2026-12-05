module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafail Alizade, Engin Büyükaşık,
   Yılmaz Durğun, "Co-Kasch Modules", arXiv:2409.04059, https://arxiv.org/abs/2409.04059.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_04059/README.md.
-/

public import PaperLib.Algebra.OreExtension.Division
public import Mathlib.RingTheory.Derivation.Basic
public import Papers.arxiv_2409_04059.MaxAndDiamondRings

import PaperLib.Algebra.OreExtension.Opposite
import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.OreExtension.Degree

/-!
# Cozzens's Simple Noetherian $V$-Domain Counterexample to Corollary 3.5

Constructs Cozzens's universal differential field `(CozzensField, cozzensDeriv)` over `ℚ` by
iterating multivariable rational-function adjunctions solving every linear ordinary differential
equation, forms the differential operator Ore extension `CozzensRing := CozzensField[X; id, δ]`,
and proves that `CozzensRing` is a two-sided principal ideal domain (hence left and right
Noetherian) and a two-sided $V$-ring that is neither left nor right Artinian.

In particular, over `R = CozzensRing`, every right `R`-module in every universe is co-Kasch
(Corollary 3.4), `R` is a right Noetherian right $H$-ring and right max-ring, yet `R` is not
right Artinian (nor left Artinian), refuting Corollary 3.5 `(1) ⇒ (2)` (`main.tex:478-484`) when
semilocality or commutativity is omitted.

## Main declarations

* `Papers.arxiv_2409_04059.CozzensField`: universal differential field extending `ℚ`.
* `Papers.arxiv_2409_04059.cozzensDeriv`: `ℚ`-derivation on `CozzensField`.
* `Papers.arxiv_2409_04059.exists_diffSol_cozzensField`: universal solvability of linear ODEs
  in `CozzensField` (with nonzero solutions to homogeneous equations).
* `Papers.arxiv_2409_04059.cozzensSigmaDeriv`, `Papers.arxiv_2409_04059.CozzensRing`:
  Cozzens's differential operator ring `CozzensField[X; id, cozzensDeriv]`.
* `Papers.arxiv_2409_04059.isLeftVRing_oreExtension_of_exists_diffSol`: Cozzens's theorem that
  `K[X; id, δ]` is a left $V$-ring for any universally solvable differential field `(K, δ)`.
* `Papers.arxiv_2409_04059.isLeftVRing_cozzensRing`,
  `Papers.arxiv_2409_04059.isLeftVRing_cozzensRing_op`: `CozzensRing` is both a left and a
  right $V$-ring.
* `Papers.arxiv_2409_04059.exists_counterexample_cor_3_5`: counterexample to Corollary 3.5
  `(1) ⇒ (2)`.

## Source correspondence

* Corollary 3.4 (`main.tex:469-470`): applied via `forall_isCoKasch_of_isRightVRing`,
  `IsRightVRing.isRightMaxRing`, `IsRightVRing.isRightHRing`.
* Corollary 3.5 (`main.tex:478-484`): refuted in `exists_counterexample_cor_3_5`.

## Formalization Notes

* Corollary 3.5 (`main.tex:478-484`) falsely claims that every right Noetherian ring whose right
  modules are all co-Kasch is right Artinian (`exists_counterexample_cor_3_5`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_04059

/-! ### 1. One-step Differential Field Extension -/

section DiffStep

private structure Eqn (F : Type) : Type where
  deg : ℕ
  deg_pos : 0 < deg
  coeff : Fin deg → F
  rhs : F

private abbrev Var (F : Type) : Type :=
  Σ e : Eqn F, Fin e.deg

private abbrev Poly (F : Type) [Field F] : Type :=
  MvPolynomial (Var F) F

private abbrev NextField (F : Type) [Field F] : Type :=
  FractionRing (Poly F)

private noncomputable def coeffDerivₗ {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) : Poly F →ₗ[ℚ] Poly F :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv F).restrictScalars ℚ
  e.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap δ.toLinearMap ∘ₗ e.toLinearMap

private lemma coeffDerivₗ_monomial {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (s : Var F →₀ ℕ) (a : F) :
    coeffDerivₗ δ (MvPolynomial.monomial s a) = MvPolynomial.monomial s (δ a) := by
  classical
  apply (AddMonoidAlgebra.coeffLinearEquiv F).injective
  ext t
  change (Finsupp.mapRange δ.toLinearMap δ.map_zero
    (AddMonoidAlgebra.coeffLinearEquiv F (MvPolynomial.monomial s a))) t =
    (AddMonoidAlgebra.coeffLinearEquiv F (MvPolynomial.monomial s (δ a))) t
  rw [Finsupp.mapRange_apply, AddMonoidAlgebra.coeffLinearEquiv_apply,
    AddMonoidAlgebra.coeffLinearEquiv_apply]
  change δ ((MvPolynomial.monomial s a).coeff t) = (MvPolynomial.monomial s (δ a)).coeff t
  simp only [MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact δ.map_zero

private noncomputable def coeffDeriv {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) : Derivation ℚ (Poly F) (Poly F) where
  toLinearMap := coeffDerivₗ δ
  map_one_eq_zero' := by
    change coeffDerivₗ δ (MvPolynomial.monomial 0 (1 : F)) = 0
    rw [coeffDerivₗ_monomial, δ.map_one_eq_zero, MvPolynomial.monomial_zero]
  leibniz' p q := by
    induction p using MvPolynomial.induction_on' with
    | monomial s₁ a₁ =>
      induction q using MvPolynomial.induction_on' with
      | monomial s₂ a₂ =>
        rw [MvPolynomial.monomial_mul_monomial, coeffDerivₗ_monomial, coeffDerivₗ_monomial,
          coeffDerivₗ_monomial, δ.leibniz, smul_eq_mul, smul_eq_mul, map_add,
          smul_eq_mul, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, add_comm s₁ s₂, mul_comm a₂ (δ a₁)]
      | add q₁ q₂ hq₁ hq₂ =>
        simp only [mul_add, map_add, hq₁, hq₂, smul_add, add_smul]
        abel
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [add_mul, map_add, hp₁, hp₂, add_smul, smul_add]
      abel

private lemma coeffDeriv_C {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (a : F) :
    coeffDeriv δ (MvPolynomial.C a) = MvPolynomial.C (δ a) :=
  coeffDerivₗ_monomial δ 0 a

private lemma coeffDeriv_X {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (v : Var F) :
    coeffDeriv δ (MvPolynomial.X v) = 0 := by
  change coeffDerivₗ δ (MvPolynomial.monomial (Finsupp.single v 1) (1 : F)) = 0
  rw [coeffDerivₗ_monomial, δ.map_one_eq_zero, MvPolynomial.monomial_zero]

private noncomputable def varDerivSpec (F : Type) [Field F] (v : Var F) : Poly F :=
  if h : v.2.1 + 1 < v.1.deg then
    MvPolynomial.X ⟨v.1, ⟨v.2.1 + 1, h⟩⟩
  else
    MvPolynomial.C v.1.rhs -
      ∑ j : Fin v.1.deg, MvPolynomial.C (v.1.coeff j) * MvPolynomial.X ⟨v.1, j⟩

private noncomputable def varDerivQ (F : Type) [Field F] [Algebra ℚ F] :
    Derivation ℚ (Poly F) (Poly F) :=
  let D := MvPolynomial.mkDerivation F (varDerivSpec F)
  { toLinearMap := D.toLinearMap.restrictScalars ℚ
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }

private lemma varDerivQ_C {F : Type} [Field F] [Algebra ℚ F] (a : F) :
    varDerivQ F (MvPolynomial.C a) = 0 :=
  MvPolynomial.derivation_C (MvPolynomial.mkDerivation F (varDerivSpec F)) a

private lemma varDerivQ_X {F : Type} [Field F] [Algebra ℚ F] (v : Var F) :
    varDerivQ F (MvPolynomial.X v) = varDerivSpec F v :=
  MvPolynomial.mkDerivation_X F (varDerivSpec F) v

private noncomputable def nextPolyDeriv {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) : Derivation ℚ (Poly F) (Poly F) :=
  coeffDeriv δ + varDerivQ F

private lemma nextPolyDeriv_C {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (a : F) :
    nextPolyDeriv δ (MvPolynomial.C a) = MvPolynomial.C (δ a) := by
  simp [nextPolyDeriv, coeffDeriv_C, varDerivQ_C]

private lemma nextPolyDeriv_X {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (v : Var F) :
    nextPolyDeriv δ (MvPolynomial.X v) = varDerivSpec F v := by
  simp [nextPolyDeriv, coeffDeriv_X, varDerivQ_X]

private lemma iterate_nextPolyDeriv_X_zero {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (e : Eqn F) (k : ℕ) (hk : k < e.deg) :
    (⇑(nextPolyDeriv δ))^[k] (MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩) =
      MvPolynomial.X ⟨e, ⟨k, hk⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < e.deg := Nat.lt_of_succ_lt hk
    rw [Function.iterate_succ_apply', ih hk', nextPolyDeriv_X, varDerivSpec]
    dsimp only
    split_ifs
    rfl

private lemma iterate_nextPolyDeriv_eqn {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (e : Eqn F) :
    (⇑(nextPolyDeriv δ))^[e.deg] (MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩) +
      ∑ j : Fin e.deg, MvPolynomial.C (e.coeff j) *
        (⇑(nextPolyDeriv δ))^[j.1] (MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩) =
      MvPolynomial.C e.rhs := by
  have hlt : e.deg - 1 < e.deg := Nat.sub_lt e.deg_pos Nat.one_pos
  have hiter : (⇑(nextPolyDeriv δ))^[e.deg] = (⇑(nextPolyDeriv δ))^[e.deg - 1 + 1] := by
    rw [Nat.sub_add_cancel e.deg_pos]
  have htop : (⇑(nextPolyDeriv δ))^[e.deg] (MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩) =
      MvPolynomial.C e.rhs -
        ∑ j : Fin e.deg, MvPolynomial.C (e.coeff j) * MvPolynomial.X ⟨e, j⟩ := by
    rw [hiter, Function.iterate_succ_apply',
      iterate_nextPolyDeriv_X_zero δ e (e.deg - 1) hlt, nextPolyDeriv_X, varDerivSpec]
    dsimp only
    split_ifs with h
    · omega
    · rfl
  have hsum : ∑ j : Fin e.deg, MvPolynomial.C (e.coeff j) *
        (⇑(nextPolyDeriv δ))^[j.1] (MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩) =
      ∑ j : Fin e.deg, MvPolynomial.C (e.coeff j) * MvPolynomial.X ⟨e, j⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterate_nextPolyDeriv_X_zero δ e j.1 j.2]
  rw [htop, hsum, sub_add_cancel]

private noncomputable def nextDeriv {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) : Derivation ℚ (NextField F) (NextField F) :=
  (nextPolyDeriv δ).localization (nonZeroDivisors (Poly F)) (NextField F)

private noncomputable def nextMap (F : Type) [Field F] [Algebra ℚ F] :
    F →ₐ[ℚ] NextField F :=
  IsScalarTower.toAlgHom ℚ F (NextField F)

private lemma nextMap_apply {F : Type} [Field F] [Algebra ℚ F] (a : F) :
    nextMap F a = algebraMap (Poly F) (NextField F) (MvPolynomial.C a) := by
  rw [nextMap, IsScalarTower.coe_toAlgHom',
    IsScalarTower.algebraMap_apply F (Poly F) (NextField F), MvPolynomial.algebraMap_eq]

private lemma nextDeriv_nextMap {F : Type} [Field F] [Algebra ℚ F]
    (δ : Derivation ℚ F F) (a : F) :
    nextDeriv δ (nextMap F a) = nextMap F (δ a) := by
  rw [nextMap_apply, nextDeriv, Derivation.localization_algebraMap, nextPolyDeriv_C, nextMap_apply]

private lemma exists_nextSol {F : Type} [Field F] [Algebra ℚ F] (δ : Derivation ℚ F F)
    (n : ℕ) (hn : 0 < n) (c : Fin n → F) (b : F) :
    ∃ y : NextField F, y ≠ 0 ∧
      (⇑(nextDeriv δ))^[n] y + ∑ j : Fin n, nextMap F (c j) * (⇑(nextDeriv δ))^[j.1] y =
        nextMap F b := by
  let e : Eqn F := ⟨n, hn, c, b⟩
  let x₀ : Poly F := MvPolynomial.X ⟨e, ⟨0, e.deg_pos⟩⟩
  refine ⟨algebraMap (Poly F) (NextField F) x₀, ?_, ?_⟩
  · have hx₀ : x₀ ≠ 0 := MvPolynomial.X_ne_zero _
    exact (IsFractionRing.to_map_eq_zero_iff (R := Poly F) (K := NextField F)).not.mpr hx₀
  · have hpoly := congrArg (algebraMap (Poly F) (NextField F)) (iterate_nextPolyDeriv_eqn δ e)
    simp only [map_add, map_sum, map_mul] at hpoly
    simpa only [nextDeriv, Derivation.iterate_localization_algebraMap, nextMap_apply] using hpoly

end DiffStep

/-! ### 2. Direct Limit Differential Field `(CozzensField, cozzensDeriv)` -/

section DirectLimit

private structure DiffFieldStage : Type 1 where
  carrier : Type
  [field : Field carrier]
  [alg : Algebra ℚ carrier]
  deriv : Derivation ℚ carrier carrier

private noncomputable def nextStage (S : DiffFieldStage) : DiffFieldStage :=
  let := S.field
  let := S.alg
  { carrier := NextField S.carrier
    field := inferInstance
    alg := inferInstance
    deriv := nextDeriv S.deriv }

private noncomputable def stage : ℕ → DiffFieldStage
  | 0 => { carrier := ℚ, field := inferInstance, alg := inferInstance, deriv := 0 }
  | m + 1 => nextStage (stage m)

private abbrev KStage (m : ℕ) : Type :=
  (stage m).carrier

private instance instFieldKStage (m : ℕ) : Field (KStage m) :=
  (stage m).field

private instance instAlgebraKStage (m : ℕ) : Algebra ℚ (KStage m) :=
  (stage m).alg

private noncomputable def δStage (m : ℕ) : Derivation ℚ (KStage m) (KStage m) :=
  (stage m).deriv

private noncomputable def stepMap (m : ℕ) : KStage m →ₐ[ℚ] KStage (m + 1) :=
  nextMap (KStage m)

private lemma stepMap_injective (m : ℕ) : Function.Injective (stepMap m) :=
  (stepMap m).toRingHom.injective

private lemma stepMap_deriv (m : ℕ) (x : KStage m) :
    δStage (m + 1) (stepMap m x) = stepMap m (δStage m x) :=
  nextDeriv_nextMap (δStage m) x

private noncomputable def castAlgEquiv {m n : ℕ} (h : m = n) : KStage m ≃ₐ[ℚ] KStage n :=
  h ▸ AlgEquiv.refl

private noncomputable def transMap : ∀ {m n : ℕ}, m ≤ n → KStage m →ₐ[ℚ] KStage n
  | m, 0, h => (castAlgEquiv (Nat.eq_zero_of_le_zero h)).toAlgHom
  | m, n + 1, h =>
    if hmn : m ≤ n then
      (stepMap n).comp (transMap hmn)
    else
      (castAlgEquiv (by omega : m = n + 1)).toAlgHom

private lemma transMap_refl (m : ℕ) (x : KStage m) : transMap (le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ n =>
    unfold transMap
    split_ifs with h
    · omega
    · rfl

private lemma transMap_step {m n : ℕ} (h : m ≤ n) (x : KStage m) :
    transMap (Nat.le_succ_of_le h) x = stepMap n (transMap h x) := by
  conv_lhs => unfold transMap
  split_ifs
  rfl

private lemma transMap_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (transMap h) :=
  (transMap h).toRingHom.injective

private lemma transMap_comp {m n p : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (x : KStage m) :
    transMap hnp (transMap hmn x) = transMap (hmn.trans hnp) x := by
  induction p with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnp
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    simp [transMap_refl]
  | succ p ih =>
    by_cases hnp' : n ≤ p
    · rw [transMap_step hnp', transMap_step (hmn.trans hnp'), ih hnp']
    · obtain rfl : n = p + 1 := by omega
      rw [transMap_refl]

private lemma transMap_deriv {m n : ℕ} (h : m ≤ n) (x : KStage m) :
    δStage n (transMap h x) = transMap h (δStage m x) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    simp [transMap_refl]
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [transMap_step hmn, stepMap_deriv, ih hmn, ← transMap_step hmn]
    · obtain rfl : m = n + 1 := by omega
      simp [transMap_refl]

private lemma transMap_iterate_deriv {m n : ℕ} (h : m ≤ n) (k : ℕ) (x : KStage m) :
    (⇑(δStage n))^[k] (transMap h x) = transMap h ((⇑(δStage m))^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, transMap_deriv,
      ← Function.iterate_succ_apply' (⇑(δStage m)) k x]

private def stageRel (a b : Σ m : ℕ, KStage m) : Prop :=
  transMap (le_max_left a.1 b.1) a.2 = transMap (le_max_right a.1 b.1) b.2

private lemma stageRel_iff_exists {a b : Σ m : ℕ, KStage m} :
    stageRel a b ↔ ∃ (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N), transMap ha a.2 = transMap hb b.2 := by
  constructor
  · intro h
    exact ⟨max a.1 b.1, le_max_left a.1 b.1, le_max_right a.1 b.1, h⟩
  · rintro ⟨N, ha, hb, h⟩
    have hM : max a.1 b.1 ≤ N := max_le ha hb
    apply transMap_injective hM
    rw [transMap_comp, transMap_comp, h]

private lemma stageRel_equiv : Equivalence stageRel where
  refl a := by simp [stageRel]
  symm {a b} h := stageRel_iff_exists.mpr ⟨max a.1 b.1, le_max_right _ _, le_max_left _ _, h.symm⟩
  trans {a b c} hab hbc := by
    rw [stageRel_iff_exists] at hab hbc ⊢
    obtain ⟨N₁, ha₁, hb₁, h₁⟩ := hab
    obtain ⟨N₂, hb₂, hc₂, h₂⟩ := hbc
    let N := max N₁ N₂
    have haN : a.1 ≤ N := ha₁.trans (le_max_left N₁ N₂)
    have hcN : c.1 ≤ N := hc₂.trans (le_max_right N₁ N₂)
    refine ⟨N, haN, hcN, ?_⟩
    have h₁' := congrArg (transMap (le_max_left N₁ N₂)) h₁
    have h₂' := congrArg (transMap (le_max_right N₁ N₂)) h₂
    rw [transMap_comp, transMap_comp] at h₁' h₂'
    exact h₁'.trans h₂'

private def stageSetoid : Setoid (Σ m : ℕ, KStage m) where
  r := stageRel
  iseqv := stageRel_equiv

/-- Cozzens's universal differential field extending `ℚ`, constructed as the direct limit of the
tower `KStage m`. -/
def CozzensField : Type :=
  Quotient stageSetoid

private noncomputable def ofStage (m : ℕ) (x : KStage m) : CozzensField :=
  Quotient.mk stageSetoid ⟨m, x⟩

private lemma ofStage_eq_iff {m n : ℕ} (x : KStage m) (y : KStage n) :
    ofStage m x = ofStage n y ↔
      transMap (le_max_left m n) x = transMap (le_max_right m n) y :=
  Quotient.eq (r := stageSetoid)

private lemma ofStage_trans {m n : ℕ} (h : m ≤ n) (x : KStage m) :
    ofStage n (transMap h x) = ofStage m x := by
  rw [ofStage_eq_iff]
  have hmax : max n m ≤ n := max_le le_rfl h
  apply transMap_injective hmax
  rw [transMap_comp, transMap_comp, transMap_comp]

private lemma exists_common_stage₂ (x y : CozzensField) :
    ∃ (m : ℕ) (a b : KStage m), x = ofStage m a ∧ y = ofStage m b := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  refine ⟨max x.1 y.1, transMap (le_max_left x.1 y.1) x.2, transMap (le_max_right x.1 y.1) y.2,
    ?_, ?_⟩
  · exact (ofStage_trans (le_max_left x.1 y.1) x.2).symm
  · exact (ofStage_trans (le_max_right x.1 y.1) y.2).symm

private lemma exists_common_stage₃ (x y z : CozzensField) :
    ∃ (m : ℕ) (a b c : KStage m), x = ofStage m a ∧ y = ofStage m b ∧ z = ofStage m c := by
  obtain ⟨m₁, a₁, b₁, hx, hy⟩ := exists_common_stage₂ x y
  induction z using Quotient.inductionOn with | _ z =>
  let m := max m₁ z.1
  refine ⟨m, transMap (le_max_left m₁ z.1) a₁, transMap (le_max_left m₁ z.1) b₁,
    transMap (le_max_right m₁ z.1) z.2, ?_, ?_, ?_⟩
  · rw [hx, ofStage_trans]
  · rw [hy, ofStage_trans]
  · exact (ofStage_trans (le_max_right m₁ z.1) z.2).symm

/-- Addition on `CozzensField` induced from the direct system `KStage`. -/
def cfAdd : CozzensField → CozzensField → CozzensField :=
  Quotient.lift₂
    (fun a b ↦ ofStage (max a.1 b.1)
      (transMap (le_max_left a.1 b.1) a.2 + transMap (le_max_right a.1 b.1) b.2))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      change stageRel a₁ a₂ at ha
      change stageRel b₁ b₂ at hb
      rw [stageRel_iff_exists] at ha hb
      obtain ⟨N₁, ha₁, ha₂, h₁⟩ := ha
      obtain ⟨N₂, hb₁, hb₂, h₂⟩ := hb
      let N := max N₁ N₂
      have hm₁ : max a₁.1 b₁.1 ≤ N := max_le (ha₁.trans (le_max_left _ _))
        (hb₁.trans (le_max_right _ _))
      have hm₂ : max a₂.1 b₂.1 ≤ N := max_le (ha₂.trans (le_max_left _ _))
        (hb₂.trans (le_max_right _ _))
      rw [← ofStage_trans hm₁, ← ofStage_trans hm₂]
      congr 1
      simp only [map_add, transMap_comp]
      have ha' := congrArg (transMap (le_max_left N₁ N₂)) h₁
      have hb' := congrArg (transMap (le_max_right N₁ N₂)) h₂
      simp only [transMap_comp] at ha' hb'
      rw [ha', hb'])

/-- Multiplication on `CozzensField` induced from the direct system `KStage`. -/
def cfMul : CozzensField → CozzensField → CozzensField :=
  Quotient.lift₂
    (fun a b ↦ ofStage (max a.1 b.1)
      (transMap (le_max_left a.1 b.1) a.2 * transMap (le_max_right a.1 b.1) b.2))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      change stageRel a₁ a₂ at ha
      change stageRel b₁ b₂ at hb
      rw [stageRel_iff_exists] at ha hb
      obtain ⟨N₁, ha₁, ha₂, h₁⟩ := ha
      obtain ⟨N₂, hb₁, hb₂, h₂⟩ := hb
      let N := max N₁ N₂
      have hm₁ : max a₁.1 b₁.1 ≤ N := max_le (ha₁.trans (le_max_left _ _))
        (hb₁.trans (le_max_right _ _))
      have hm₂ : max a₂.1 b₂.1 ≤ N := max_le (ha₂.trans (le_max_left _ _))
        (hb₂.trans (le_max_right _ _))
      rw [← ofStage_trans hm₁, ← ofStage_trans hm₂]
      congr 1
      simp only [map_mul, transMap_comp]
      have ha' := congrArg (transMap (le_max_left N₁ N₂)) h₁
      have hb' := congrArg (transMap (le_max_right N₁ N₂)) h₂
      simp only [transMap_comp] at ha' hb'
      rw [ha', hb'])

/-- Negation on `CozzensField` induced from the direct system `KStage`. -/
def cfNeg : CozzensField → CozzensField :=
  Quotient.lift (fun a ↦ ofStage a.1 (-a.2)) fun a b hab ↦ by
    rw [ofStage_eq_iff, map_neg, map_neg, hab]

/-- Multiplicative inverse on `CozzensField` induced from the direct system `KStage`. -/
def cfInv : CozzensField → CozzensField :=
  Quotient.lift (fun a ↦ ofStage a.1 a.2⁻¹) fun a b hab ↦ by
    rw [ofStage_eq_iff, map_inv₀, map_inv₀, hab]

/-- Zero element of `CozzensField`. -/
def cfZero : CozzensField :=
  ofStage 0 (0 : KStage 0)

/-- Multiplicative identity of `CozzensField`. -/
def cfOne : CozzensField :=
  ofStage 0 (1 : KStage 0)

private lemma cfAdd_ofStage (m : ℕ) (a b : KStage m) :
    cfAdd (ofStage m a) (ofStage m b) = ofStage m (a + b) := by
  change Quotient.mk stageSetoid
    ⟨max m m, transMap (le_max_left m m) a + transMap (le_max_right m m) b⟩ =
    Quotient.mk stageSetoid ⟨m, a + b⟩
  apply Quotient.sound
  change stageRel _ _
  rw [stageRel_iff_exists]
  exact ⟨max m m, le_rfl, le_max_left m m, by rw [transMap_refl, map_add]⟩

private lemma cfMul_ofStage (m : ℕ) (a b : KStage m) :
    cfMul (ofStage m a) (ofStage m b) = ofStage m (a * b) := by
  change Quotient.mk stageSetoid
    ⟨max m m, transMap (le_max_left m m) a * transMap (le_max_right m m) b⟩ =
    Quotient.mk stageSetoid ⟨m, a * b⟩
  apply Quotient.sound
  change stageRel _ _
  rw [stageRel_iff_exists]
  exact ⟨max m m, le_rfl, le_max_left m m, by rw [transMap_refl, map_mul]⟩

private lemma cfNeg_ofStage (m : ℕ) (a : KStage m) :
    cfNeg (ofStage m a) = ofStage m (-a) :=
  rfl

private lemma cfInv_ofStage (m : ℕ) (a : KStage m) :
    cfInv (ofStage m a) = ofStage m a⁻¹ :=
  rfl

private lemma ofStage_zero_eq (m : ℕ) : ofStage m (0 : KStage m) = cfZero := by
  change ofStage m 0 = ofStage 0 0
  rw [ofStage_eq_iff, map_zero, map_zero]

private lemma ofStage_one_eq (m : ℕ) : ofStage m (1 : KStage m) = cfOne := by
  change ofStage m 1 = ofStage 0 1
  rw [ofStage_eq_iff, map_one, map_one]

/-- Field structure on `CozzensField`. -/
instance instFieldCozzensField : Field CozzensField where
  add := cfAdd
  add_assoc x y z := by
    obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage₃ x y z
    change cfAdd (cfAdd (ofStage m a) (ofStage m b)) (ofStage m c) =
      cfAdd (ofStage m a) (cfAdd (ofStage m b) (ofStage m c))
    rw [cfAdd_ofStage, cfAdd_ofStage, cfAdd_ofStage, cfAdd_ofStage, add_assoc]
  zero := cfZero
  zero_add x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfAdd cfZero (ofStage x.1 x.2) = ofStage x.1 x.2
    rw [← ofStage_zero_eq x.1, cfAdd_ofStage, zero_add]
  add_zero x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfAdd (ofStage x.1 x.2) cfZero = ofStage x.1 x.2
    rw [← ofStage_zero_eq x.1, cfAdd_ofStage, add_zero]
  nsmul := @nsmulRec CozzensField ⟨cfZero⟩ ⟨cfAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := cfNeg
  zsmul := @zsmulRec CozzensField ⟨cfZero⟩ ⟨cfAdd⟩ ⟨cfNeg⟩
    (@nsmulRec CozzensField ⟨cfZero⟩ ⟨cfAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfAdd (cfNeg (ofStage x.1 x.2)) (ofStage x.1 x.2) = cfZero
    rw [cfNeg_ofStage, cfAdd_ofStage, neg_add_cancel, ofStage_zero_eq x.1]
  add_comm x y := by
    obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage₂ x y
    change cfAdd (ofStage m a) (ofStage m b) = cfAdd (ofStage m b) (ofStage m a)
    rw [cfAdd_ofStage, cfAdd_ofStage, add_comm]
  mul := cfMul
  left_distrib x y z := by
    obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage₃ x y z
    change cfMul (ofStage m a) (cfAdd (ofStage m b) (ofStage m c)) =
      cfAdd (cfMul (ofStage m a) (ofStage m b)) (cfMul (ofStage m a) (ofStage m c))
    rw [cfAdd_ofStage, cfMul_ofStage, cfMul_ofStage, cfMul_ofStage, cfAdd_ofStage, left_distrib]
  right_distrib x y z := by
    obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage₃ x y z
    change cfMul (cfAdd (ofStage m a) (ofStage m b)) (ofStage m c) =
      cfAdd (cfMul (ofStage m a) (ofStage m c)) (cfMul (ofStage m b) (ofStage m c))
    rw [cfAdd_ofStage, cfMul_ofStage, cfMul_ofStage, cfMul_ofStage, cfAdd_ofStage, right_distrib]
  zero_mul x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfMul cfZero (ofStage x.1 x.2) = cfZero
    rw [← ofStage_zero_eq x.1, cfMul_ofStage, zero_mul, ofStage_zero_eq x.1]
  mul_zero x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfMul (ofStage x.1 x.2) cfZero = cfZero
    rw [← ofStage_zero_eq x.1, cfMul_ofStage, mul_zero, ofStage_zero_eq x.1]
  mul_assoc x y z := by
    obtain ⟨m, a, b, c, rfl, rfl, rfl⟩ := exists_common_stage₃ x y z
    change cfMul (cfMul (ofStage m a) (ofStage m b)) (ofStage m c) =
      cfMul (ofStage m a) (cfMul (ofStage m b) (ofStage m c))
    rw [cfMul_ofStage, cfMul_ofStage, cfMul_ofStage, cfMul_ofStage, mul_assoc]
  one := cfOne
  one_mul x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfMul cfOne (ofStage x.1 x.2) = ofStage x.1 x.2
    rw [← ofStage_one_eq x.1, cfMul_ofStage, one_mul]
  mul_one x := by
    induction x using Quotient.inductionOn with | _ x =>
    change cfMul (ofStage x.1 x.2) cfOne = ofStage x.1 x.2
    rw [← ofStage_one_eq x.1, cfMul_ofStage, mul_one]
  mul_comm x y := by
    obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage₂ x y
    change cfMul (ofStage m a) (ofStage m b) = cfMul (ofStage m b) (ofStage m a)
    rw [cfMul_ofStage, cfMul_ofStage, mul_comm]
  inv := cfInv
  nnqsmul := _
  qsmul := _
  exists_pair_ne := by
    refine ⟨cfZero, cfOne, fun h ↦ ?_⟩
    change ofStage 0 (0 : KStage 0) = ofStage 0 (1 : KStage 0) at h
    rw [ofStage_eq_iff, transMap_refl, transMap_refl] at h
    exact zero_ne_one h
  mul_inv_cancel x hx := by
    induction x using Quotient.inductionOn with | _ x =>
    have hx' : x.2 ≠ 0 := fun h0 ↦ hx (by
      change ofStage x.1 x.2 = cfZero
      rw [h0, ofStage_zero_eq x.1])
    change cfMul (ofStage x.1 x.2) (cfInv (ofStage x.1 x.2)) = cfOne
    rw [cfInv_ofStage, cfMul_ofStage, mul_inv_cancel₀ hx', ofStage_one_eq x.1]
  inv_zero := by
    change cfInv cfZero = cfZero
    change cfInv (ofStage 0 (0 : KStage 0)) = ofStage 0 (0 : KStage 0)
    rw [cfInv_ofStage, inv_zero]

private noncomputable def ofStageRingHom (m : ℕ) : KStage m →+* CozzensField where
  toFun := ofStage m
  map_one' := ofStage_one_eq m
  map_mul' a b := (cfMul_ofStage m a b).symm
  map_zero' := ofStage_zero_eq m
  map_add' a b := (cfAdd_ofStage m a b).symm

/-- `CozzensField` has characteristic zero. -/
instance instCharZeroCozzensField : CharZero CozzensField :=
  charZero_of_inj_zero fun n hn ↦ by
    have h0 : ofStageRingHom 0 (n : KStage 0) = ofStageRingHom 0 (0 : KStage 0) := by
      simpa only [map_natCast, map_zero] using hn
    exact Nat.cast_eq_zero.mp (show (n : ℚ) = 0 from (ofStageRingHom 0).injective h0)

private lemma ofStage_smul_rat (q : ℚ) (m : ℕ) (x : KStage m) :
    q • ofStage m x = ofStage m (q • x) := by
  change q • (ofStageRingHom m x) = ofStageRingHom m (q • x)
  rw [Rat.smul_def, Algebra.smul_def, map_mul, ← Rat.cast_id q,
    map_ratCast (algebraMap ℚ (KStage m)), Rat.cast_id, map_ratCast]

private noncomputable def cozzensDerivFun : CozzensField → CozzensField :=
  Quotient.lift (fun a ↦ ofStage a.1 (δStage a.1 a.2)) fun a b hab ↦ by
    rw [ofStage_eq_iff, ← transMap_deriv, ← transMap_deriv, hab]

private lemma cozzensDerivFun_ofStage (m : ℕ) (a : KStage m) :
    cozzensDerivFun (ofStage m a) = ofStage m (δStage m a) :=
  rfl

/-- Canonical `ℚ`-derivation `cozzensDeriv : Derivation ℚ CozzensField CozzensField`. -/
noncomputable def cozzensDeriv : Derivation ℚ CozzensField CozzensField where
  toFun := cozzensDerivFun
  map_add' x y := by
    obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage₂ x y
    change cozzensDerivFun (ofStageRingHom m a + ofStageRingHom m b) =
      cozzensDerivFun (ofStage m a) + cozzensDerivFun (ofStage m b)
    rw [← map_add (ofStageRingHom m)]
    change ofStageRingHom m (δStage m (a + b)) =
      ofStageRingHom m (δStage m a) + ofStageRingHom m (δStage m b)
    rw [map_add, map_add]
  map_smul' q x := by
    induction x using Quotient.inductionOn with | _ x =>
    dsimp only [RingHom.id_apply]
    change cozzensDerivFun (q • ofStage x.1 x.2) = q • cozzensDerivFun (ofStage x.1 x.2)
    rw [ofStage_smul_rat, cozzensDerivFun_ofStage, cozzensDerivFun_ofStage,
      Derivation.map_smul, ofStage_smul_rat]
  map_one_eq_zero' := by
    change cozzensDerivFun (ofStage 0 1) = ofStage 0 0
    rw [cozzensDerivFun_ofStage, (δStage 0).map_one_eq_zero]
  leibniz' x y := by
    obtain ⟨m, a, b, rfl, rfl⟩ := exists_common_stage₂ x y
    change cozzensDerivFun (ofStageRingHom m a * ofStageRingHom m b) =
      ofStageRingHom m a • cozzensDerivFun (ofStage m b) +
        ofStageRingHom m b • cozzensDerivFun (ofStage m a)
    rw [← map_mul (ofStageRingHom m)]
    simp only [smul_eq_mul, cozzensDerivFun_ofStage]
    change ofStageRingHom m (δStage m (a * b)) =
      ofStageRingHom m a * ofStageRingHom m (δStage m b) +
        ofStageRingHom m b * ofStageRingHom m (δStage m a)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

private lemma cozzensDeriv_ofStage (m : ℕ) (a : KStage m) :
    cozzensDeriv (ofStage m a) = ofStage m (δStage m a) :=
  rfl

private lemma cozzensDeriv_iterate_ofStage (m k : ℕ) (a : KStage m) :
    (⇑cozzensDeriv)^[k] (ofStage m a) = ofStage m ((⇑(δStage m))^[k] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cozzensDeriv_ofStage,
      ← Function.iterate_succ_apply' (⇑(δStage m)) k a]

private lemma exists_common_stage_fin {n : ℕ} (c : Fin n → CozzensField) (b : CozzensField) :
    ∃ (m : ℕ) (c' : Fin n → KStage m) (b' : KStage m),
      (∀ j, c j = ofStage m (c' j)) ∧ b = ofStage m b' := by
  classical
  have hrep : ∀ j : Fin n, ∃ (mj : ℕ) (cj : KStage mj), c j = ofStage mj cj := fun j ↦ by
    induction hc : c j using Quotient.inductionOn with | _ x => exact ⟨x.1, x.2, rfl⟩
  choose mj cj hcj using hrep
  induction hb : b using Quotient.inductionOn with | _ bz =>
  let M : ℕ := max bz.1 (Finset.univ.sup mj)
  have hbm : bz.1 ≤ M := le_max_left _ _
  have hcm : ∀ j : Fin n, mj j ≤ M := fun j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  refine ⟨M, fun j ↦ transMap (hcm j) (cj j), transMap hbm bz.2, fun j ↦ ?_, ?_⟩
  · rw [ofStage_trans, hcj j]
  · rw [ofStage_trans]; rfl

private lemma exists_nextStage_sol (m n : ℕ) (hn : 0 < n) (c' : Fin n → KStage m)
    (b' : KStage m) :
    ∃ y : KStage (m + 1), y ≠ 0 ∧
      (⇑(δStage (m + 1)))^[n] y +
        ∑ j : Fin n, stepMap m (c' j) * (⇑(δStage (m + 1)))^[j.1] y =
        stepMap m b' :=
  exists_nextSol (δStage m) n hn c' b'

/-- **Universal differential solvability of `CozzensField`**: every linear ordinary differential
equation `(⇑cozzensDeriv)^[n] y + ∑ j, c j * (⇑cozzensDeriv)^[j] y = b` of order `n > 0` over
`CozzensField` has a solution `y : CozzensField`, which may be chosen nonzero when `b = 0`. -/
theorem exists_diffSol_cozzensField (n : ℕ) (hn : 0 < n) (c : Fin n → CozzensField)
    (b : CozzensField) :
    ∃ y : CozzensField,
      (⇑cozzensDeriv)^[n] y + ∑ j : Fin n, c j * (⇑cozzensDeriv)^[j.1] y = b ∧
        (b = 0 → y ≠ 0) := by
  obtain ⟨m, c', b', hc', hb'⟩ := exists_common_stage_fin c b
  obtain ⟨y, hy_ne, hy_eq⟩ := exists_nextStage_sol m n hn c' b'
  refine ⟨ofStage (m + 1) y, ?_, fun _ h0 ↦ ?_⟩
  · have hstep_eq : ∀ a : KStage m, ofStage m a = ofStage (m + 1) (stepMap m a) := fun a ↦ by
      rw [← ofStage_trans (Nat.le_succ m) a, transMap_step le_rfl, transMap_refl]
    have hc'' : ∀ j : Fin n, c j = ofStage (m + 1) (stepMap m (c' j)) := fun j ↦
      (hc' j).trans (hstep_eq (c' j))
    have hb'' : b = ofStage (m + 1) (stepMap m b') := hb'.trans (hstep_eq b')
    change (⇑cozzensDeriv)^[n] (ofStage (m + 1) y) +
        ∑ j : Fin n, c j * (⇑cozzensDeriv)^[j.1] (ofStage (m + 1) y) = b
    rw [cozzensDeriv_iterate_ofStage]
    simp_rw [hc'', cozzensDeriv_iterate_ofStage]
    calc
      ofStageRingHom (m + 1) ((⇑(δStage (m + 1)))^[n] y) +
          ∑ j : Fin n, ofStageRingHom (m + 1) (stepMap m (c' j)) *
            ofStageRingHom (m + 1) ((⇑(δStage (m + 1)))^[j.1] y)
        = ofStageRingHom (m + 1) ((⇑(δStage (m + 1)))^[n] y +
            ∑ j : Fin n, stepMap m (c' j) * (⇑(δStage (m + 1)))^[j.1] y) := by
          simp only [map_add, map_sum, map_mul]
      _ = ofStageRingHom (m + 1) (stepMap m b') := by rw [hy_eq]
      _ = b := hb''.symm
  · have heq : ofStage (m + 1) y = ofStage (m + 1) (0 : KStage (m + 1)) := by
      rw [h0]
      exact (ofStage_zero_eq (m + 1)).symm
    rw [ofStage_eq_iff] at heq
    exact hy_ne (transMap_injective (le_max_left (m + 1) (m + 1)) heq)

end DirectLimit

/-! ### 3. Cozzens Differential Operator Ring and Left $V$-Ring Theorem -/

section CozzensVDomain

/-- Package a `ℚ`-derivation on a field `K` as a `SigmaDerivation` for `AlgHom.id ℚ K`. -/
@[expose] def toSigmaDerivation {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K) :
    TauCeti.SigmaDerivation (AlgHom.id ℚ K) where
  toLinearMap := δ.toLinearMap
  leibniz' a b := by
    simp only [Derivation.coeFn_coe, AlgHom.id_apply, Derivation.leibniz, smul_eq_mul,
      mul_comm b (δ a)]
  map_one' := δ.map_one_eq_zero

@[simp]
theorem toSigmaDerivation_apply {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) : toSigmaDerivation δ a = δ a :=
  rfl

private def ExistsDiffSol {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (c : Fin n → K) (b : K),
    ∃ y : K, (⇑δ)^[n] y + ∑ j : Fin n, c j * (⇑δ)^[j.1] y = b ∧ (b = 0 → y ≠ 0)

private noncomputable def diffActionHom {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K) :
    TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ) →ₐ[ℚ] Module.End ℚ K :=
  TauCeti.OreExtension.liftAlgHom (Algebra.lmul ℚ K) δ.toLinearMap fun a ↦ by
    ext y
    change δ (a * y) = a * δ y + δ a * y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y (δ a)]

private lemma diffActionHom_C {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a y : K) :
    diffActionHom δ (TauCeti.OreExtension.C a) y = a * y := by
  simp [diffActionHom]

private lemma diffActionHom_X {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K) (y : K) :
    diffActionHom δ TauCeti.OreExtension.X y = δ y := by
  simp [diffActionHom]

private lemma diffActionHom_X_pow {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (k : ℕ) (y : K) :
    diffActionHom δ (TauCeti.OreExtension.X ^ k) y = (⇑δ)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, diffActionHom_X, ih, Function.iterate_succ_apply']

private lemma diffActionHom_apply_of_monic {K : Type} [Field K] [Algebra ℚ K]
    (δ : Derivation ℚ K K) {f : TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)}
    (hf : f.Monic) (y : K) :
    diffActionHom δ f y =
      (⇑δ)^[f.natDegree] y + ∑ j : Fin f.natDegree, f.coeff j.1 * (⇑δ)^[j.1] y := by
  let n := f.natDegree
  have hsum : f = TauCeti.OreExtension.X ^ n +
      ∑ j : Fin n, TauCeti.OreExtension.C (f.coeff j.1) * TauCeti.OreExtension.X ^ j.1 := by
    ext k
    rw [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.finsetSum_coeff]
    have hterm : ∀ j : Fin n,
        (TauCeti.OreExtension.C (σ := AlgHom.id ℚ K) (δ := toSigmaDerivation δ) (f.coeff j.1) *
          TauCeti.OreExtension.X ^ j.1).coeff k = if j.1 = k then f.coeff j.1 else 0 := fun j ↦ by
      rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    simp_rw [hterm]
    rw [TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    by_cases hkn : k = n
    · subst k
      have hlc : f.coeff n = 1 := by
        rw [← TauCeti.OreExtension.leadingCoeff_def, hf]
      have h0 : ∑ x : Fin n, (if x.1 = n then f.coeff x.1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hlc, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0, add_zero]
    · have hne : (if n = k then (1 : K) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hkn h.symm).elim
      rw [hne, zero_add]
      by_cases hk_lt : k < n
      · rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
        · simp
        · intro j _ hj
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
        · intro hk_mem; exact absurd (Finset.mem_univ _) hk_mem
      · have h0 : ∑ x : Fin n, (if x.1 = k then f.coeff x.1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        rw [h0, TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)]
  conv_lhs => rw [hsum]
  simp only [map_add, map_sum, map_mul, LinearMap.add_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, diffActionHom_X_pow, diffActionHom_C]
  rfl

private lemma not_isUnit_X {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K) :
    ¬ IsUnit (TauCeti.OreExtension.X :
      TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) := by
  intro hu
  have hdeg := TauCeti.OreExtension.natDegree_eq_zero_of_isUnit
    (σ := AlgHom.id ℚ K) (δ := toSigmaDerivation δ) Function.injective_id hu
  rw [TauCeti.OreExtension.natDegree_X] at hdeg
  omega

private lemma span_X_sub_C_ne_top {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) :
    Ideal.span ({TauCeti.OreExtension.X - TauCeti.OreExtension.C a} :
      Set (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ))) ≠ ⊤ := by
  intro htop
  have h1 : (1 : TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) ∈
      Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a} :=
    htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h1
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    rw [hs0, zero_mul] at hs
    exact one_ne_zero hs.symm
  have hdeg := congrArg TauCeti.OreExtension.natDegree hs
  rw [TauCeti.OreExtension.natDegree_mul Function.injective_id hs_ne
    (TauCeti.OreExtension.monic_X_sub_C a).ne_zero,
    TauCeti.OreExtension.natDegree_one, TauCeti.OreExtension.natDegree_X_sub_C] at hdeg
  omega

private lemma exists_iso_quot_X_sub_C {K : Type} [Field K] [Algebra ℚ K] {δ : Derivation ℚ K K}
    (hδ : ExistsDiffSol δ) (S : Type) [AddCommGroup S]
    [Module (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) S]
    [IsSimpleModule (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) S] :
    ∃ a : K, Nonempty (S ≃ₗ[TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)]
      (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ) ⧸
        Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a})) := by
  let R := TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
  have hbot_not_max : ¬ (⊥ : Ideal R).IsMaximal := by
    intro hmax
    have hX_ne : (Ideal.span {(TauCeti.OreExtension.X : R)} : Ideal R) ≠ ⊥ := by
      intro hbot
      have hX0 : (TauCeti.OreExtension.X : R) = 0 :=
        (Submodule.mem_bot R).mp (hbot ▸ Ideal.subset_span rfl)
      exact TauCeti.OreExtension.monic_X.ne_zero hX0
    have hbot : (Ideal.span {(TauCeti.OreExtension.X : R)} : Ideal R) = ⊥ :=
      (hmax.eq_of_le (by simpa using span_X_sub_C_ne_top δ (0 : K)) bot_le).symm
    exact hX_ne hbot
  have h𝔪_ne : 𝔪 ≠ ⊥ := fun h ↦ hbot_not_max (h ▸ h𝔪)
  obtain ⟨f, hf_monic, hf_span⟩ := TauCeti.OreExtension.exists_monic_span_singleton_of_ne_bot h𝔪_ne
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := by
      have hfC := TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hdeg0
      have hcoeff : f.coeff 0 = 1 := by
        rw [← hdeg0, ← TauCeti.OreExtension.leadingCoeff_def, hf_monic]
      rw [hfC, hcoeff, TauCeti.OreExtension.C_one]
    have htop : 𝔪 = ⊤ := by rw [hf_span, hf1, Ideal.span_singleton_one]
    exact h𝔪.ne_top htop
  obtain ⟨u, hu_eq, hu_nz⟩ := hδ f.natDegree hf_deg_pos (fun j ↦ f.coeff j.1) 0
  have hu_ne : u ≠ 0 := hu_nz rfl
  have hfu : diffActionHom δ f u = 0 := by
    rw [diffActionHom_apply_of_monic δ hf_monic u]
    exact hu_eq
  let a : K := δ u * u⁻¹
  have hXa_u : diffActionHom δ (TauCeti.OreExtension.X - TauCeti.OreExtension.C a) u = 0 := by
    dsimp only [a]
    rw [map_sub, LinearMap.sub_apply, diffActionHom_X, diffActionHom_C,
      inv_mul_cancel_right₀ hu_ne, sub_self]
  have hrem : TauCeti.OreExtension.skewEval a f = 0 := by
    have hdiv := TauCeti.OreExtension.divByXSubC_mul_X_sub_C_add a f
    have hsm := congrArg (fun p : R ↦ diffActionHom δ p u) hdiv
    rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hXa_u, map_zero,
      zero_add, diffActionHom_C, hfu] at hsm
    exact (mul_eq_zero.mp hsm).resolve_right hu_ne
  have hf_mem : f ∈ Ideal.span ({TauCeti.OreExtension.X - TauCeti.OreExtension.C a} : Set R) :=
    (TauCeti.OreExtension.skewEval_eq_zero_iff_mem_span a f).mp hrem
  have hle : 𝔪 ≤ Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a} := by
    rw [hf_span]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hf_mem
  have heq : 𝔪 = Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a} :=
    h𝔪.eq_of_le (span_X_sub_C_ne_top δ a) hle
  exact ⟨a, ⟨e.trans (Submodule.quotEquivOfEq (𝔪 : Submodule R R) _
    (congrArg (fun I : Ideal R ↦ (I : Submodule R R)) heq))⟩⟩

private noncomputable def skewCoeff {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) : ℕ → ℕ → K
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => (if j = 0 then 0 else skewCoeff δ a k (j - 1)) +
      δ (skewCoeff δ a k j) + a * skewCoeff δ a k j

private lemma skewCoeff_eq_zero_of_lt {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) (k j : ℕ) (hkj : k < j) : skewCoeff δ a k j = 0 := by
  induction k generalizing j with
  | zero => simp [skewCoeff, show j ≠ 0 by omega]
  | succ k ih =>
    have h1 : skewCoeff δ a k (j - 1) = 0 := ih (j - 1) (by omega)
    have h2 : skewCoeff δ a k j = 0 := ih j (by omega)
    simp [skewCoeff, show j ≠ 0 by omega, h1, h2]

private lemma skewCoeff_self {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) (k : ℕ) : skewCoeff δ a k k = 1 := by
  induction k with
  | zero => simp [skewCoeff]
  | succ k ih =>
    have hgt : skewCoeff δ a k (k + 1) = 0 := skewCoeff_eq_zero_of_lt δ a k (k + 1) (by omega)
    simp [skewCoeff, ih, hgt]

private lemma skewEval_X_pow_mul_C {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) (k : ℕ) (z : K) :
    TauCeti.OreExtension.skewEval (σ := AlgHom.id ℚ K) (δ := toSigmaDerivation δ) a
        (TauCeti.OreExtension.X ^ k * TauCeti.OreExtension.C z) =
      ∑ j ∈ Finset.range (k + 1), skewCoeff δ a k j * (⇑δ)^[j] z := by
  induction k with
  | zero =>
    simp [skewCoeff]
  | succ k ih =>
    rw [pow_succ', mul_assoc, TauCeti.OreExtension.skewEval_X_mul, AlgHom.id_apply,
      toSigmaDerivation_apply, ih, Finset.sum_mul]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, mul_comm ((⇑δ)^[_] z) (δ _)]
    have hshift :
        ∑ j ∈ Finset.range (k + 1), skewCoeff δ a k j * δ ((⇑δ)^[j] z) =
          ∑ j ∈ Finset.range (k + 2),
            (if j = 0 then 0 else skewCoeff δ a k (j - 1)) * (⇑δ)^[j] z := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul, add_zero,
        Nat.add_sub_cancel, Function.iterate_succ_apply']
    have hsame :
        (∑ j ∈ Finset.range (k + 1), δ (skewCoeff δ a k j) * (⇑δ)^[j] z) +
          ∑ j ∈ Finset.range (k + 1), skewCoeff δ a k j * (⇑δ)^[j] z * a =
        ∑ j ∈ Finset.range (k + 2),
          (δ (skewCoeff δ a k j) + a * skewCoeff δ a k j) * (⇑δ)^[j] z := by
      symm
      rw [Finset.sum_range_succ, skewCoeff_eq_zero_of_lt δ a k (k + 1) (by omega),
        δ.map_zero, mul_zero, add_zero, zero_mul, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      (∑ i ∈ Finset.range (k + 1), skewCoeff δ a k i * (⇑δ)^[i] z * a) +
          ∑ x ∈ Finset.range (k + 1),
            (skewCoeff δ a k x * δ ((⇑δ)^[x] z) + δ (skewCoeff δ a k x) * (⇑δ)^[x] z)
        = (∑ x ∈ Finset.range (k + 1), skewCoeff δ a k x * δ ((⇑δ)^[x] z)) +
            ((∑ x ∈ Finset.range (k + 1), δ (skewCoeff δ a k x) * (⇑δ)^[x] z) +
              ∑ x ∈ Finset.range (k + 1), skewCoeff δ a k x * (⇑δ)^[x] z * a) := by
          rw [Finset.sum_add_distrib]; ring
      _ = (∑ j ∈ Finset.range (k + 2),
            (if j = 0 then 0 else skewCoeff δ a k (j - 1)) * (⇑δ)^[j] z) +
          ∑ j ∈ Finset.range (k + 2),
            (δ (skewCoeff δ a k j) + a * skewCoeff δ a k j) * (⇑δ)^[j] z := by
          rw [hshift, hsame]
      _ = ∑ j ∈ Finset.range (k + 2), skewCoeff δ a (k + 1) j * (⇑δ)^[j] z := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [skewCoeff]; ring

private lemma skewEval_mul_C_expand {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (a : K) (g : TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) (z : K) :
    TauCeti.OreExtension.skewEval a (g * TauCeti.OreExtension.C z) =
      ∑ j ∈ Finset.range (g.natDegree + 1),
        (∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * skewCoeff δ a k j) * (⇑δ)^[j] z := by
  let n := g.natDegree
  have hg_sum : g = ∑ k ∈ Finset.range (n + 1),
      TauCeti.OreExtension.C (g.coeff k) * TauCeti.OreExtension.X ^ k := by
    ext m
    rw [TauCeti.OreExtension.finsetSum_coeff]
    have hterm : ∀ k : ℕ,
        (TauCeti.OreExtension.C (σ := AlgHom.id ℚ K) (δ := toSigmaDerivation δ) (g.coeff k) *
          TauCeti.OreExtension.X ^ k).coeff m = if k = m then g.coeff k else 0 := fun k ↦ by
      rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    simp_rw [hterm]
    by_cases hm : m < n + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
      · intro hm_mem; exact absurd (Finset.mem_range.mpr hm) hm_mem
    · rw [Finset.sum_eq_zero (fun k hk ↦ ite_eq_right_iff.mpr (by
        have := Finset.mem_range.mp hk; omega)),
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)]
  conv_lhs => rw [hg_sum, Finset.sum_mul]
  rw [map_sum]
  calc
    ∑ k ∈ Finset.range (n + 1),
        TauCeti.OreExtension.skewEval a
          (TauCeti.OreExtension.C (g.coeff k) * TauCeti.OreExtension.X ^ k *
            TauCeti.OreExtension.C z)
      = ∑ k ∈ Finset.range (n + 1), g.coeff k *
          ∑ j ∈ Finset.range (k + 1), skewCoeff δ a k j * (⇑δ)^[j] z := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, TauCeti.OreExtension.skewEval_C_mul, skewEval_X_pow_mul_C]
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1), g.coeff k * skewCoeff δ a k j * (⇑δ)^[j] z := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono hkn) (fun j _ hj ↦ by
          have hj_gt : k < j := by
            have := Finset.mem_range.not.mp hj
            omega
          rw [skewCoeff_eq_zero_of_lt δ a k j hj_gt, mul_zero, zero_mul])]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1), g.coeff k * skewCoeff δ a k j) * (⇑δ)^[j] z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]

private lemma injective_quot_X_sub_C {K : Type} [Field K] [Algebra ℚ K] {δ : Derivation ℚ K K}
    (hδ : ExistsDiffSol δ) (a : K) :
    Module.Injective (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ))
      (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ) ⧸
        Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a}) := by
  let R := TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)
  let I : Ideal R := Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a}
  refine Module.Baer.injective fun J φ ↦ ?_
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  by_cases hg0 : g = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := by
      rw [hg, hg0, Submodule.span_zero_singleton] at hx
      exact (Submodule.mem_bot R).mp hx
    subst hx0
    exact (map_zero φ).symm
  · have hdiv : ∃ y : R ⧸ I, g • y = φ ⟨g, hg ▸ Ideal.subset_span rfl⟩ := by
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective I (φ ⟨g, hg ▸ Ideal.subset_span rfl⟩)
      suffices h : ∃ z : K, TauCeti.OreExtension.skewEval (σ := AlgHom.id ℚ K)
          (δ := toSigmaDerivation δ) a (g * TauCeti.OreExtension.C z) =
          TauCeti.OreExtension.skewEval a p by
        obtain ⟨z, hz⟩ := h
        refine ⟨I.mkQ (TauCeti.OreExtension.C z), ?_⟩
        rw [← hp]
        change I.mkQ (g * TauCeti.OreExtension.C z) = I.mkQ p
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have hsub : TauCeti.OreExtension.skewEval (σ := AlgHom.id ℚ K)
            (δ := toSigmaDerivation δ) a (g * TauCeti.OreExtension.C z - p) = 0 := by
          rw [map_sub, hz, sub_self]
        exact (TauCeti.OreExtension.skewEval_eq_zero_iff_mem_span a _).mp hsub
      by_cases hgn : g.natDegree = 0
      · let c0 := g.coeff 0
        have hgC : g = TauCeti.OreExtension.C c0 :=
          TauCeti.OreExtension.eq_C_coeff_zero_of_natDegree_eq_zero hgn
        have hc0_ne : c0 ≠ 0 := fun h0 ↦ hg0 (by rw [hgC, h0, map_zero])
        refine ⟨c0⁻¹ * TauCeti.OreExtension.skewEval a p, ?_⟩
        conv_lhs => rw [hgC]
        rw [← TauCeti.OreExtension.C_mul, TauCeti.OreExtension.skewEval_C, ← mul_assoc,
          mul_inv_cancel₀ hc0_ne, one_mul]
      · have hgn_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hgn
        have hlc_ne : g.leadingCoeff ≠ 0 :=
          TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hg0
        let D : ℕ → K := fun j ↦
          ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * skewCoeff δ a k j
        have hDn : D g.natDegree = g.leadingCoeff := by
          simp only [D]
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
            have hk_lt : k < g.natDegree := Finset.mem_range.mp hk
            rw [skewCoeff_eq_zero_of_lt δ a k g.natDegree hk_lt, mul_zero]),
            zero_add, skewCoeff_self, mul_one, TauCeti.OreExtension.leadingCoeff_def]
        let c : Fin g.natDegree → K := fun j ↦ g.leadingCoeff⁻¹ * D j.1
        obtain ⟨z, hz, _⟩ := hδ g.natDegree hgn_pos c
          (g.leadingCoeff⁻¹ * TauCeti.OreExtension.skewEval a p)
        refine ⟨z, ?_⟩
        rw [skewEval_mul_C_expand, Finset.sum_range_succ]
        change (∑ j ∈ Finset.range g.natDegree, D j * (⇑δ)^[j] z) +
            D g.natDegree * (⇑δ)^[g.natDegree] z =
          TauCeti.OreExtension.skewEval a p
        rw [hDn, ← Fin.sum_univ_eq_sum_range]
        calc
          (∑ j : Fin g.natDegree, D j.1 * (⇑δ)^[j.1] z) + g.leadingCoeff * (⇑δ)^[g.natDegree] z
            = g.leadingCoeff *
                ((⇑δ)^[g.natDegree] z + ∑ j : Fin g.natDegree, c j * (⇑δ)^[j.1] z) := by
              rw [mul_add, Finset.mul_sum, add_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [c, ← mul_assoc, mul_inv_cancel₀ hlc_ne, one_mul]
          _ = g.leadingCoeff * (g.leadingCoeff⁻¹ * TauCeti.OreExtension.skewEval a p) := by
              rw [hz]
          _ = TauCeti.OreExtension.skewEval a p := by
              rw [← mul_assoc, mul_inv_cancel₀ hlc_ne, one_mul]
    obtain ⟨y, hy⟩ := hdiv
    refine ⟨LinearMap.toSpanSingleton R (R ⧸ I) y, fun x hx ↦ ?_⟩
    rw [hg, Ideal.mem_span_singleton'] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [LinearMap.toSpanSingleton_apply, mul_smul, hy]
    change r • φ ⟨g, hg ▸ Ideal.subset_span rfl⟩ = φ ⟨r * g, _⟩
    rw [← φ.map_smul]
    rfl

/-- **Cozzens's Theorem**: if a differential field `(K, δ)` over `ℚ` admits solutions to all linear
ordinary differential equations (with nonzero solutions in the homogeneous case), then the
differential operator ring `K[X; id, δ]` is a left $V$-ring. -/
theorem isLeftVRing_oreExtension_of_exists_diffSol {K : Type} [Field K] [Algebra ℚ K]
    {δ : Derivation ℚ K K}
    (hδ : ∀ (n : ℕ), 0 < n → ∀ (c : Fin n → K) (b : K),
      ∃ y : K, (⇑δ)^[n] y + ∑ j : Fin n, c j * (⇑δ)^[j.1] y = b ∧ (b = 0 → y ≠ 0)) :
    Ring.IsLeftVRing (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ)) := by
  refine ⟨fun S _ _ _ ↦ ?_⟩
  obtain ⟨a, ⟨e⟩⟩ := exists_iso_quot_X_sub_C hδ S
  have : Module.Injective (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ))
      (TauCeti.OreExtension (AlgHom.id ℚ K) (toSigmaDerivation δ) ⧸
        Ideal.span {TauCeti.OreExtension.X - TauCeti.OreExtension.C a}) :=
    injective_quot_X_sub_C hδ a
  exact Module.Injective.of_ringEquiv (RingEquiv.refl _) e.symm

/-- The `ℚ`-derivation on `CozzensField` viewed as a `SigmaDerivation` for `AlgHom.id`. -/
@[expose] noncomputable def cozzensSigmaDeriv :
    TauCeti.SigmaDerivation (AlgHom.id ℚ CozzensField) :=
  toSigmaDerivation cozzensDeriv

@[simp]
theorem cozzensSigmaDeriv_apply (a : CozzensField) : cozzensSigmaDeriv a = cozzensDeriv a :=
  rfl

/-- Cozzens's simple Noetherian differential operator ring `CozzensField[X; id, cozzensDeriv]`. -/
abbrev CozzensRing : Type :=
  TauCeti.OreExtension (AlgHom.id ℚ CozzensField) cozzensSigmaDeriv

theorem cozzensRing_def :
    CozzensRing = TauCeti.OreExtension (AlgHom.id ℚ CozzensField) cozzensSigmaDeriv :=
  rfl

/-- `CozzensRing` is a right principal ideal domain (`IsPrincipalIdealRing CozzensRingᵐᵒᵖ`). -/
instance instIsPrincipalIdealRingCozzensRingOp : IsPrincipalIdealRing CozzensRingᵐᵒᵖ :=
  TauCeti.OreExtension.isPrincipalIdealRing_mulOpposite_iff.mpr Function.surjective_id

theorem isDomain_cozzensRing : IsDomain CozzensRing :=
  inferInstance

theorem isPrincipalIdealRing_cozzensRing : IsPrincipalIdealRing CozzensRing :=
  inferInstance

theorem isPrincipalIdealRing_cozzensRing_op : IsPrincipalIdealRing CozzensRingᵐᵒᵖ :=
  inferInstance

private noncomputable def negCozzensSigmaDeriv :
    TauCeti.SigmaDerivation (AlgHom.id ℚ CozzensField) :=
  toSigmaDerivation (-cozzensDeriv)

private lemma deriv_neg_one_pow {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (k : ℕ) : δ ((-1 : K) ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_zero, add_zero, Derivation.map_neg,
      Derivation.map_one_eq_zero, neg_zero, smul_zero]

private lemma iterate_neg_deriv {K : Type} [Field K] [Algebra ℚ K] (δ : Derivation ℚ K K)
    (k : ℕ) (y : K) :
    (⇑(-δ))^[k] y = (-1 : K) ^ k * (⇑δ)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, neg_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      deriv_neg_one_pow, mul_zero, add_zero, ← Function.iterate_succ_apply' (⇑δ) k y, pow_succ']
    ring

private lemma exists_diffSol_neg_cozzensDeriv : ExistsDiffSol (-cozzensDeriv) := by
  intro n hn c b
  obtain ⟨y, hy_eq, hy_nz⟩ := exists_diffSol_cozzensField n hn
    (fun j ↦ (-1 : CozzensField) ^ n * (-1 : CozzensField) ^ j.1 * c j)
    ((-1 : CozzensField) ^ n * b)
  refine ⟨y, ?_, fun hb ↦ hy_nz (by simp [hb])⟩
  have hmul := congrArg ((-1 : CozzensField) ^ n * ·) hy_eq
  have hsq : (-1 : CozzensField) ^ n * (-1 : CozzensField) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [mul_add, ← mul_assoc, hsq, one_mul, Finset.mul_sum] at hmul
  rw [← hmul]
  simp only [iterate_neg_deriv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    c j * ((-1 : CozzensField) ^ j.1 * (⇑cozzensDeriv)^[j.1] y)
      = 1 * ((-1 : CozzensField) ^ j.1 * c j * (⇑cozzensDeriv)^[j.1] y) := by ring
    _ = ((-1 : CozzensField) ^ n * (-1 : CozzensField) ^ n) *
          ((-1 : CozzensField) ^ j.1 * c j * (⇑cozzensDeriv)^[j.1] y) := by rw [hsq]
    _ = (-1 : CozzensField) ^ n *
          ((-1 : CozzensField) ^ n * (-1 : CozzensField) ^ j.1 * c j *
            (⇑cozzensDeriv)^[j.1] y) := by ring

private noncomputable def opCoeffAlgEquiv : CozzensFieldᵐᵒᵖ ≃ₐ[ℚ] CozzensField where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := mul_comm y.unop x.unop
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def cozzensRingOpEquiv :
    CozzensRingᵐᵒᵖ ≃ₐ[ℚ]
      TauCeti.OreExtension (AlgHom.id ℚ CozzensField) negCozzensSigmaDeriv :=
  let eσ : CozzensField ≃ₐ[ℚ] CozzensField :=
    AlgEquiv.ofBijective (AlgHom.id ℚ CozzensField) Function.bijective_id
  let e₁ := TauCeti.OreExtension.mulOppositeAlgEquivOfBijective
    (σ := AlgHom.id ℚ CozzensField) Function.bijective_id cozzensSigmaDeriv
  let e₂ := TauCeti.OreExtension.mapAlgEquiv (σ' := AlgHom.id ℚ CozzensField)
    (δ' := negCozzensSigmaDeriv) opCoeffAlgEquiv
    (fun x ↦ by
      have htw := TauCeti.OreExtension.oppositeTwist_def eσ x
      have hsymm : eσ.symm x.unop = x.unop := eσ.symm_apply_eq.mpr rfl
      change opCoeffAlgEquiv (TauCeti.OreExtension.oppositeTwist eσ x) =
        AlgHom.id ℚ CozzensField (opCoeffAlgEquiv x)
      rw [htw, hsymm]
      rfl)
    (fun x ↦ by
      have hop := TauCeti.OreExtension.oppositeSigmaDerivation_def eσ
        (cozzensSigmaDeriv : TauCeti.SigmaDerivation eσ.toAlgHom) x
      have hsymm : eσ.symm x.unop = x.unop := eσ.symm_apply_eq.mpr rfl
      change opCoeffAlgEquiv (TauCeti.OreExtension.oppositeSigmaDerivation eσ
        (cozzensSigmaDeriv : TauCeti.SigmaDerivation eσ.toAlgHom) x) =
        negCozzensSigmaDeriv (opCoeffAlgEquiv x)
      rw [hop, hsymm]
      rfl)
  e₁.trans e₂

/-- `CozzensRing` is a left $V$-ring. -/
instance instIsLeftVRingCozzensRing : Ring.IsLeftVRing CozzensRing :=
  isLeftVRing_oreExtension_of_exists_diffSol exists_diffSol_cozzensField

theorem isLeftVRing_cozzensRing : Ring.IsLeftVRing CozzensRing :=
  inferInstance

/-- `CozzensRing` is a right $V$-ring (`Ring.IsLeftVRing CozzensRingᵐᵒᵖ`). -/
instance instIsLeftVRingCozzensRingOp : Ring.IsLeftVRing CozzensRingᵐᵒᵖ :=
  cozzensRingOpEquiv.symm.toRingEquiv.isLeftVRing
    (isLeftVRing_oreExtension_of_exists_diffSol exists_diffSol_neg_cozzensDeriv)

theorem isLeftVRing_cozzensRing_op : Ring.IsLeftVRing CozzensRingᵐᵒᵖ :=
  inferInstance

end CozzensVDomain

/-! ### 4. Noetherianity, $V$-Ring Property, Non-Artinianity, and Cor. 3.5 Counterexample -/

section Counterexample

theorem isNoetherianRing_cozzensRing : IsNoetherianRing CozzensRing :=
  inferInstance

theorem isNoetherianRing_cozzensRing_op : IsNoetherianRing CozzensRingᵐᵒᵖ :=
  inferInstance

/-- `CozzensRing` is a right max-ring. -/
theorem isRightMaxRing_cozzensRing : IsRightMaxRing CozzensRing :=
  IsRightVRing.isRightMaxRing isLeftVRing_cozzensRing_op

/-- `CozzensRing` is a right $H$-ring. -/
theorem isRightHRing_cozzensRing : IsRightHRing CozzensRing :=
  IsRightVRing.isRightHRing isLeftVRing_cozzensRing_op

/-- Every right `CozzensRing`-module in any universe is co-Kasch. -/
theorem forall_isCoKasch_cozzensRing_op.{v} :
    ∀ (M : Type v) [AddCommGroup M] [Module CozzensRingᵐᵒᵖ M], IsCoKasch CozzensRingᵐᵒᵖ M :=
  fun M _ _ ↦ forall_isCoKasch_of_isRightVRing M

/-- The indeterminate `X : CozzensRing` is nonzero and not a unit. -/
theorem exists_ne_zero_not_isUnit_cozzensRing :
    ∃ x : CozzensRing, x ≠ 0 ∧ ¬ IsUnit x :=
  ⟨TauCeti.OreExtension.X, TauCeti.OreExtension.monic_X.ne_zero, not_isUnit_X cozzensDeriv⟩

/-- `CozzensRing` is noncommutative (`∃ p q : CozzensRing, p * q ≠ q * p`). -/
theorem not_commutative_cozzensRing :
    ∃ p q : CozzensRing, p * q ≠ q * p := by
  obtain ⟨y, hy, _⟩ := exists_diffSol_cozzensField 1 Nat.one_pos (fun _ ↦ 0) 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, zero_mul,
    Finset.sum_const, Finset.card_singleton, one_nsmul, add_zero, Function.iterate_one] at hy
  refine ⟨TauCeti.OreExtension.X, TauCeti.OreExtension.C y, fun hcomm ↦ ?_⟩
  have h0 := congrArg (fun p : CozzensRing ↦ TauCeti.OreExtension.coeff p 0) hcomm
  have hCX0 : ∀ a : CozzensField,
      (TauCeti.OreExtension.C (σ := AlgHom.id ℚ CozzensField) (δ := cozzensSigmaDeriv) a *
        TauCeti.OreExtension.X).coeff 0 = 0 := fun a ↦ by
    rw [← pow_one (TauCeti.OreExtension.X : CozzensRing),
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    simp
  rw [TauCeti.OreExtension.X_mul_C, TauCeti.OreExtension.coeff_add, AlgHom.id_apply,
    cozzensSigmaDeriv_apply, hy, hCX0 y, zero_add, TauCeti.OreExtension.coeff_C,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
  exact one_ne_zero h0

/-- `CozzensRing` is not a field. -/
theorem not_isField_cozzensRing : ¬ IsField CozzensRing := by
  intro hf
  obtain ⟨p, q, hpq⟩ := not_commutative_cozzensRing
  exact hpq (hf.mul_comm p q)

/-- `CozzensRing` is not left Artinian (`¬ IsArtinianRing CozzensRing`). -/
theorem not_isArtinianRing_cozzensRing : ¬ IsArtinianRing CozzensRing := by
  intro hart
  obtain ⟨x, hx0, hxu⟩ := exists_ne_zero_not_isUnit_cozzensRing
  exact hxu (IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx0))

/-- `CozzensRing` is not right Artinian (`¬ IsArtinianRing CozzensRingᵐᵒᵖ`). -/
theorem not_isArtinianRing_cozzensRing_op : ¬ IsArtinianRing CozzensRingᵐᵒᵖ := by
  intro hart
  obtain ⟨x, hx0, hxu⟩ := exists_ne_zero_not_isUnit_cozzensRing
  exact hxu (IsArtinianRing.isUnit_of_mem_nonZeroDivisors_of_mulOpposite
    (mem_nonZeroDivisors_of_ne_zero hx0))

/-- **Counterexample to Corollary 3.5 `(1) ⇒ (2)` (`main.tex:478-484`)**: there exists a right
(and left) Noetherian domain `R = CozzensRing` such that every right `R`-module in any universe `v`
is co-Kasch, `R` is a right max-ring and right $H$-ring, yet `R` is neither right Artinian nor
left Artinian. -/
theorem exists_counterexample_cor_3_5.{v} :
    ∃ (R : Type) (_ : Ring R),
      IsDomain R ∧
      IsNoetherianRing Rᵐᵒᵖ ∧
      (∀ (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsCoKasch Rᵐᵒᵖ M) ∧
      IsRightMaxRing R ∧
      IsRightHRing R ∧
      ¬ IsArtinianRing Rᵐᵒᵖ ∧
      ¬ IsArtinianRing R :=
  ⟨CozzensRing, inferInstance, inferInstance, inferInstance,
    forall_isCoKasch_cozzensRing_op.{v}, isRightMaxRing_cozzensRing,
    isRightHRing_cozzensRing, not_isArtinianRing_cozzensRing_op, not_isArtinianRing_cozzensRing⟩

end Counterexample

end Papers.arxiv_2409_04059
