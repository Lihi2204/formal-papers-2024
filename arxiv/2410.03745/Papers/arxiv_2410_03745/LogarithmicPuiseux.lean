module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Polynomial
public import Mathlib.RingTheory.HahnSeries.HEval
public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2410_03745.Residues
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Residue
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation
import PaperLib.FieldTheory.Transcendence.RationalFunctionField
import PaperLib.RingTheory.HahnSeries.ExpLog
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie

/-! # Logarithmic Differential Extensions and Formal Logarithms on Puiseux Series

Commuting logarithmic differential field extensions, coefficientwise derivations on
`TauCeti.puiseuxField`, Puiseux monomial-tail factorizations, affine-linear leading coefficients,
and truncated formal logarithms for David A. Cox, *Notes on Three Formulas of Abel*
(`arXiv:2410.03745v1`), covering Section 4.2 and Section 4.3. Proved under standard Lean axioms. -/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped LaurentSeries nonZeroDivisors

/-! ### Section 1: Commuting Logarithmic Differential Extensions -/

section LogarithmicExtension
/-- Polynomial ring adjoining formal logarithm indeterminates indexed by `τ` over `E`. -/
abbrev logExtRing (E : Type*) [Field E] (τ : Type*) : Type _ := MvPolynomial τ E
/-- Purely transcendental extension field adjoining formal logarithms indexed by `τ` over `E`. -/
abbrev logExtField (E : Type*) [Field E] (τ : Type*) : Type _ := FractionRing (MvPolynomial τ E)
/-- The `t`-th formal logarithm generator in `logExtField E τ`. -/
def logGen (E : Type*) [Field E] (τ : Type*) (t : τ) : logExtField E τ :=
  algebraMap (MvPolynomial τ E) (logExtField E τ) (MvPolynomial.X t)
/-- Unapplied unfolding of `logGen`. -/
theorem logGen_def (E : Type*) [Field E] (τ : Type*) :
    logGen E τ = fun t ↦ algebraMap (MvPolynomial τ E) (logExtField E τ) (MvPolynomial.X t) :=
  (rfl)
/-- Pointwise unfolding of `logGen`. -/
theorem logGen_apply (E : Type*) [Field E] (τ : Type*) (t : τ) :
    logGen E τ t = algebraMap (MvPolynomial τ E) (logExtField E τ) (MvPolynomial.X t) := (rfl)
/-- The formal logarithm generators `logGen E τ` are algebraically independent over `E`. -/
theorem algebraicIndependent_logGen (E : Type*) [Field E] (τ : Type*) :
    AlgebraicIndependent E (logGen E τ) := by
  rw [show logGen E τ = PaperLib.MvPolynomial.fractionRingX E τ from
    funext fun t ↦ (PaperLib.MvPolynomial.fractionRingX_apply E τ t).symm]
  exact PaperLib.MvPolynomial.algebraicIndependent_fractionRingX E τ
/-- The formal logarithm generators `logGen E τ` are `E`-linearly independent. -/
theorem linearIndependent_logGen (E : Type*) [Field E] (τ : Type*) :
    LinearIndependent E (logGen E τ) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hsum t ht ↦ ?_
  let P : MvPolynomial τ E := ∑ i ∈ s, MvPolynomial.C (g i) * MvPolynomial.X i
  have haeval : MvPolynomial.aeval (logGen E τ) P = 0 := by
    simpa [P, logGen_apply, map_sum, MvPolynomial.algebraMap_eq, Algebra.smul_def] using hsum
  have hP0 := (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_logGen E τ))
    (haeval.trans (map_zero _).symm)
  simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), ht] using
      congrArg (fun Q : MvPolynomial τ E ↦ Q.coeff (Finsupp.single t 1)) hP0
/-- Distinct formal logarithm generators differ by an element outside the base field `E`. -/
theorem logGen_sub_notMem_range_algebraMap {E : Type*} [Field E] {τ : Type*} {t₁ t₂ : τ}
    (hne : t₁ ≠ t₂) : logGen E τ t₁ - logGen E τ t₂ ∉ Set.range (algebraMap E (logExtField E τ)) :=
  fun ⟨e, he⟩ ↦ by
    let P : MvPolynomial τ E := MvPolynomial.X t₁ - MvPolynomial.X t₂ - MvPolynomial.C e
    have haeval : MvPolynomial.aeval (logGen E τ) P = 0 := by
      simp only [P, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]; rw [he, sub_self]
    have hP0 := (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_logGen E τ))
      (haeval.trans (map_zero _).symm)
    have he0 : e = 0 := by simpa [P] using congrArg MvPolynomial.constantCoeff hP0
    classical
    have he1 := congrArg (MvPolynomial.eval (Pi.single t₁ (1 : E))) hP0
    simp [P, he0, Pi.single_eq_of_ne hne.symm] at he1

section ExtendDerivation
variable {K E τ : Type*} [Field K] [Field E] [Algebra K E]
private def mvCoeffDeriv (D : Derivation K E E) :
    Derivation K (MvPolynomial τ E) (MvPolynomial τ E) where
  toLinearMap := PaperLib.Derivation.mvMapCoeffsAlg D
  map_one_eq_zero' := by
    rw [← MvPolynomial.C_1, PaperLib.Derivation.mvMapCoeffsAlg_C, D.map_one_eq_zero,
      MvPolynomial.C_0]
  leibniz' P Q := by
    change PaperLib.Derivation.mvMapCoeffsAlg D (P * Q) =
      P • PaperLib.Derivation.mvMapCoeffsAlg D Q + Q • PaperLib.Derivation.mvMapCoeffsAlg D P
    rw [PaperLib.Derivation.mvMapCoeffsAlg_mul D P Q, Algebra.algebraMap_self, MvPolynomial.map_id,
      MvPolynomial.map_id]; simp [smul_eq_mul]
/-- Extended `K`-derivation on `MvPolynomial τ E` sending `X t` to `C (D_i (c t) / c t)`. -/
def logExtPolyDeriv (D_i : Derivation K E E) (c : τ → Eˣ) :
    Derivation K (MvPolynomial τ E) (MvPolynomial τ E) :=
  mvCoeffDeriv D_i + (MvPolynomial.mkDerivation E (fun t : τ ↦
    (MvPolynomial.C (D_i (c t : E) / (c t : E)) : MvPolynomial τ E))).restrictScalars K
/-- Explicit additive decomposition of `logExtPolyDeriv`. -/
theorem logExtPolyDeriv_def (D_i : Derivation K E E) (c : τ → Eˣ) (P : MvPolynomial τ E) :
    logExtPolyDeriv D_i c P = PaperLib.Derivation.mvMapCoeffsAlg D_i P + MvPolynomial.mkDerivation E
      (fun t : τ ↦ (MvPolynomial.C (D_i (c t : E) / (c t : E)) : MvPolynomial τ E)) P := (rfl)
@[simp] theorem logExtPolyDeriv_C (D_i : Derivation K E E) (c : τ → Eˣ) (e : E) :
    logExtPolyDeriv D_i c (MvPolynomial.C e) = MvPolynomial.C (D_i e) := by
  rw [logExtPolyDeriv_def, PaperLib.Derivation.mvMapCoeffsAlg_C, ← MvPolynomial.algebraMap_eq,
    Derivation.map_algebraMap, add_zero]
@[simp] theorem logExtPolyDeriv_X (D_i : Derivation K E E) (c : τ → Eˣ) (t : τ) :
    logExtPolyDeriv D_i c (MvPolynomial.X t) = MvPolynomial.C (D_i (c t : E) / (c t : E)) := by
  rw [logExtPolyDeriv_def, PaperLib.Derivation.mvMapCoeffsAlg_X, zero_add,
    MvPolynomial.mkDerivation_X]
private theorem sq_mul_deriv_div_self (D_i D_j : Derivation K E E) (u : Eˣ) :
    (u : E) ^ 2 * D_i (D_j (u : E) / (u : E)) =
      (u : E) * D_i (D_j (u : E)) - D_j (u : E) * D_i (u : E) := by
  have hqj : D_j (u : E) / (u : E) * (u : E) = D_j (u : E) := div_mul_cancel₀ _ u.ne_zero
  have h1 := congrArg D_i hqj; rw [D_i.leibniz] at h1; simp only [smul_eq_mul] at h1
  have hm := congrArg ((u : E) * ·) h1
  rw [mul_add, show (u : E) * (D_j (u : E) / (u : E) * D_i (u : E)) = D_j (u : E) * D_i (u : E) by
    rw [← mul_assoc, mul_comm (u : E), hqj], ← mul_assoc, ← sq] at hm
  exact eq_sub_of_add_eq' hm
private theorem div_logDeriv_comm {D_i D_j : Derivation K E E}
    (hcomm : ∀ e : E, D_i (D_j e) = D_j (D_i e)) (u : Eˣ) :
    D_i (D_j (u : E) / (u : E)) = D_j (D_i (u : E) / (u : E)) :=
  mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero) <| by
    rw [sq_mul_deriv_div_self D_i D_j u, sq_mul_deriv_div_self D_j D_i u, hcomm (u : E),
      mul_comm (D_j (u : E)) (D_i (u : E))]
/-- Commuting `K`-derivations on `E` induce commuting `K`-derivations on `MvPolynomial τ E`. -/
theorem logExtPolyDeriv_comm {D_i D_j : Derivation K E E}
    (hcomm : ∀ e : E, D_i (D_j e) = D_j (D_i e)) (c : τ → Eˣ) (P : MvPolynomial τ E) :
    logExtPolyDeriv D_i c (logExtPolyDeriv D_j c P) =
      logExtPolyDeriv D_j c (logExtPolyDeriv D_i c P) := by
  let δ : Derivation K (MvPolynomial τ E) (MvPolynomial τ E) :=
    ⁅logExtPolyDeriv D_i c, logExtPolyDeriv D_j c⁆
  suffices hδ : δ P = 0 by simpa [δ, Derivation.commutator_apply, sub_eq_zero] using hδ
  induction P using MvPolynomial.induction_on with
  | C e => simp [δ, Derivation.commutator_apply, hcomm e]
  | add P Q hP hQ => rw [map_add, hP, hQ, add_zero]
  | mul_X P t hP =>
    have hX : δ (MvPolynomial.X t) = 0 := by
      simp [δ, Derivation.commutator_apply, div_logDeriv_comm hcomm (c t)]
    rw [δ.leibniz, hP, hX, smul_zero, smul_zero, add_zero]
/-- Extended `K`-derivation on `logExtField E τ` obtained by localizing `logExtPolyDeriv`. -/
def logExtDeriv (D_i : Derivation K E E) (c : τ → Eˣ) :
    Derivation K (logExtField E τ) (logExtField E τ) :=
  (((Algebra.linearMap (MvPolynomial τ E) (logExtField E τ)).compDer
    (logExtPolyDeriv D_i c)).extendOfIsLocalization (MvPolynomial τ E)⁰)
/-- Unapplied characterization of `logExtDeriv` as the localization of `logExtPolyDeriv`. -/
theorem logExtDeriv_def (D_i : Derivation K E E) (c : τ → Eˣ) :
    logExtDeriv D_i c = (((Algebra.linearMap (MvPolynomial τ E) (logExtField E τ)).compDer
      (logExtPolyDeriv D_i c)).extendOfIsLocalization (MvPolynomial τ E)⁰) := (rfl)
@[simp] theorem logExtDeriv_algebraMap_mvPolynomial (D_i : Derivation K E E) (c : τ → Eˣ)
    (P : MvPolynomial τ E) :
    logExtDeriv D_i c (algebraMap (MvPolynomial τ E) (logExtField E τ) P) =
      algebraMap (MvPolynomial τ E) (logExtField E τ) (logExtPolyDeriv D_i c P) := by
  rw [logExtDeriv_def, Derivation.extendOfIsLocalization_algebraMap]; rfl
@[simp] theorem logExtDeriv_algebraMap (D_i : Derivation K E E) (c : τ → Eˣ) (e : E) :
    logExtDeriv D_i c (algebraMap E (logExtField E τ) e) =
      algebraMap E (logExtField E τ) (D_i e) := by
  rw [IsScalarTower.algebraMap_apply E (MvPolynomial τ E) (logExtField E τ) e,
    MvPolynomial.algebraMap_eq, logExtDeriv_algebraMap_mvPolynomial, logExtPolyDeriv_C,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E (MvPolynomial τ E)]
/-- Logarithmic derivative law `logExtDeriv D_i c (logGen E τ t) = D_i (c t) / c t`. -/
@[simp] theorem logExtDeriv_logGen (D_i : Derivation K E E) (c : τ → Eˣ) (t : τ) :
    logExtDeriv D_i c (logGen E τ t) =
      algebraMap E (logExtField E τ) (D_i (c t : E) / (c t : E)) := by
  rw [logGen_apply, logExtDeriv_algebraMap_mvPolynomial, logExtPolyDeriv_X,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E (MvPolynomial τ E)]
/-- Pairwise commuting `K`-derivations on `E` extend to commuting derivations on `logExtField`. -/
theorem logExtDeriv_comm {D_i D_j : Derivation K E E}
    (hcomm : ∀ e : E, D_i (D_j e) = D_j (D_i e)) (c : τ → Eˣ) (z : logExtField E τ) :
    logExtDeriv D_i c (logExtDeriv D_j c z) = logExtDeriv D_j c (logExtDeriv D_i c z) := by
  let δ : Derivation K (logExtField E τ) (logExtField E τ) :=
    ⁅logExtDeriv D_i c, logExtDeriv D_j c⁆
  have hzero : (δ : logExtField E τ → logExtField E τ) =
      (0 : Derivation K (logExtField E τ) (logExtField E τ)) :=
    IsLocalization.eq_of_leibniz (MvPolynomial τ E)⁰ δ.leibniz
      (0 : Derivation K (logExtField E τ) (logExtField E τ)).leibniz fun P ↦ by
        simp [δ, Derivation.commutator_apply, logExtPolyDeriv_comm hcomm c P]
  simpa [δ, Derivation.commutator_apply, sub_eq_zero] using congrFun hzero z
end ExtendDerivation
end LogarithmicExtension

/-! ### Section 2: Coefficientwise Derivations on `TauCeti.puiseuxField` -/

section CoefficientwiseDerivations
/-- Canonical `K`-algebra structure on `TauCeti.puiseuxField F` for a field extension `F / K`. -/
scoped instance instAlgebraPuiseuxField {K F : Type*} [Field K] [Field F] [Algebra K F] :
    Algebra K (TauCeti.puiseuxField F) :=
  ((algebraMap F (TauCeti.puiseuxField F)).comp (algebraMap K F)).toAlgebra
/-- Scalar tower compatibility `K → F → TauCeti.puiseuxField F`. -/
scoped instance instIsScalarTowerPuiseuxField {K F : Type*} [Field K] [Field F] [Algebra K F] :
    IsScalarTower K F (TauCeti.puiseuxField F) := IsScalarTower.of_algebraMap_eq' rfl
private theorem algebraMap_puiseux_eq_single {L : Type*} [Field L] (c : L) :
    algebraMap L (TauCeti.puiseuxField L) c = TauCeti.puiseuxField.single L 0 c := by
  have h1 : TauCeti.puiseuxField.single L 0 1 = 1 := Subtype.ext (by simp)
  rw [← mul_one (algebraMap _ _ c), ← h1, TauCeti.puiseuxField.algebraMap_mul_single, mul_one]

section PiInfty
variable {F : Type*} [Field F]
/-- Operator extracting the degree-`1` Puiseux coefficient (`1/x` coefficient in `t = 1/x`). -/
def puiseuxPiInfty (z : TauCeti.puiseuxField F) : F := (z : HahnSeries ℚ F).coeff 1
/-- Explicit coefficient unfolding of `puiseuxPiInfty`. -/
theorem puiseuxPiInfty_def (z : TauCeti.puiseuxField F) :
    puiseuxPiInfty z = (z : HahnSeries ℚ F).coeff 1 := (rfl)
@[simp] theorem puiseuxPiInfty_zero : puiseuxPiInfty (0 : TauCeti.puiseuxField F) = 0 := by
  simp [puiseuxPiInfty_def]
@[simp] theorem puiseuxPiInfty_add (x y : TauCeti.puiseuxField F) :
    puiseuxPiInfty (x + y) = puiseuxPiInfty x + puiseuxPiInfty y := by simp [puiseuxPiInfty_def]
@[simp] theorem puiseuxPiInfty_neg (x : TauCeti.puiseuxField F) :
    puiseuxPiInfty (-x) = -puiseuxPiInfty x := by simp [puiseuxPiInfty_def]
@[simp] theorem puiseuxPiInfty_sub (x y : TauCeti.puiseuxField F) :
    puiseuxPiInfty (x - y) = puiseuxPiInfty x - puiseuxPiInfty y := by simp [puiseuxPiInfty_def]
@[simp] theorem puiseuxPiInfty_algebraMap_mul (c : F) (x : TauCeti.puiseuxField F) :
    puiseuxPiInfty (algebraMap F (TauCeti.puiseuxField F) c * x) = c * puiseuxPiInfty x := by
  rw [puiseuxPiInfty_def, puiseuxPiInfty_def, algebraMap_puiseux_eq_single,
    IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, mul_comm (HahnSeries.single 0 c),
    HahnSeries.coeff_mul_single_zero, mul_comm]
/-- `puiseuxPiInfty` commutes with finite sums. -/
theorem puiseuxPiInfty_sum {ι : Type*} (s : Finset ι) (f : ι → TauCeti.puiseuxField F) :
    puiseuxPiInfty (∑ i ∈ s, f i) = ∑ i ∈ s, puiseuxPiInfty (f i) := by
  rw [puiseuxPiInfty_def]; change ((TauCeti.puiseuxField F).val _).coeff 1 = _
  rw [map_sum, HahnSeries.coeff_sum]; rfl
@[simp] theorem puiseuxPiInfty_single (q : ℚ) (a : F) :
    puiseuxPiInfty (TauCeti.puiseuxField.single F q a) = if q = 1 then a else 0 := by
  rw [puiseuxPiInfty_def, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single]
  by_cases h : q = 1 <;> simp [h, eq_comm]
end PiInfty

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
/-- Coefficientwise `K`-derivation on `HahnSeries ℚ F` induced by `D : Derivation K F F`. -/
def hahnMapCoeffs (D : Derivation K F F) : Derivation K (HahnSeries ℚ F) (HahnSeries ℚ F) where
  toFun f := f.map D.toLinearMap
  map_add' f g := by ext q; simp
  map_smul' k f := by
    ext q; simp only [RingHom.id_apply, HahnSeries.coeff_smul, HahnSeries.map_coeff]
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply' ℚ k, PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul,
      HahnSeries.coeff_smul, algebraMap_smul]; exact D.map_smul k (f.coeff q)
  map_one_eq_zero' := by ext q; by_cases h : q = 0 <;> simp [h]
  leibniz' f g := by
    ext q
    have hsf : (f.map D.toLinearMap).support ⊆ f.support := fun r hr ↦ by
      rw [HahnSeries.mem_support] at hr ⊢; exact fun h0 ↦ hr (by simp [h0])
    have hsg : (g.map D.toLinearMap).support ⊆ g.support := fun r hr ↦ by
      rw [HahnSeries.mem_support] at hr ⊢; exact fun h0 ↦ hr (by simp [h0])
    change D ((f * g).coeff q) =
      (f * g.map D.toLinearMap).coeff q + (g * f.map D.toLinearMap).coeff q
    rw [mul_comm g _, HahnSeries.coeff_mul, map_sum,
      HahnSeries.coeff_mul_right' g.isPWO_support hsg,
      HahnSeries.coeff_mul_left' f.isPWO_support hsf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ by simp [D.leibniz, smul_eq_mul, mul_comm]
/-- Unfolding of `hahnMapCoeffs` via `HahnSeries.map`. -/
theorem hahnMapCoeffs_def (D : Derivation K F F) (f : HahnSeries ℚ F) :
    hahnMapCoeffs D f = f.map D.toLinearMap := (rfl)
@[simp] theorem coeff_hahnMapCoeffs (D : Derivation K F F) (f : HahnSeries ℚ F) (q : ℚ) :
    (hahnMapCoeffs D f).coeff q = D (f.coeff q) := by rw [hahnMapCoeffs_def]; simp
/-- The support of `hahnMapCoeffs D f` is contained in `f.support`. -/
theorem support_hahnMapCoeffs_subset (D : Derivation K F F) (f : HahnSeries ℚ F) :
    (hahnMapCoeffs D f).support ⊆ f.support := fun q hq ↦ by
  simp only [HahnSeries.mem_support, coeff_hahnMapCoeffs, ne_eq] at hq ⊢
  exact fun h0 ↦ hq (by simp [h0])
private theorem isStronglyAdditive_hahnMapCoeffs (D : Derivation K F F) :
    HahnSeries.IsStronglyAdditive (hahnMapCoeffs D).toAddMonoidHom := fun s ↦ by
  let t : HahnSeries.SummableFamily ℚ F _ :=
    { toFun i := hahnMapCoeffs D (s i)
      isPWO_iUnion_support' := s.isPWO_iUnion_support.mono
        (Set.iUnion_mono fun i ↦ support_hahnMapCoeffs_subset D (s i))
      finite_co_support' q := (s.finite_co_support q).subset fun i hi ↦ by
        simp only [Set.mem_ofPred_eq, coeff_hahnMapCoeffs] at hi ⊢
        exact fun h0 ↦ hi (by simp [h0]) }
  refine ⟨t, fun _ ↦ rfl, ?_⟩; ext q; change (hahnMapCoeffs D s.hsum).coeff q = t.hsum.coeff q
  rw [coeff_hahnMapCoeffs, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum]
  exact map_finsum D.toAddMonoidHom (s.finite_co_support q)
/-- `hahnMapCoeffs D` preserves membership in `TauCeti.puiseuxField F`. -/
theorem hahnMapCoeffs_mem_puiseuxField (D : Derivation K F F) {x : HahnSeries ℚ F}
    (hx : x ∈ TauCeti.puiseuxField F) : hahnMapCoeffs D x ∈ TauCeti.puiseuxField F := by
  obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp hx
  exact TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr
    ⟨n, fun q hq ↦ hn q (support_hahnMapCoeffs_subset D x hq)⟩
/-- Coefficientwise `K`-derivation on `TauCeti.puiseuxField F` induced by `D`. -/
def puiseuxMapCoeffs (D : Derivation K F F) :
    Derivation K (TauCeti.puiseuxField F) (TauCeti.puiseuxField F) where
  toFun z := ⟨hahnMapCoeffs D z.1, hahnMapCoeffs_mem_puiseuxField D z.2⟩
  map_add' z₁ z₂ := Subtype.ext (map_add (hahnMapCoeffs D) z₁.1 z₂.1)
  map_smul' k z := by
    apply Subtype.ext; ext q
    let w : TauCeti.puiseuxField F := ⟨hahnMapCoeffs D z.1, hahnMapCoeffs_mem_puiseuxField D z.2⟩
    change (hahnMapCoeffs D ((k • z : TauCeti.puiseuxField F) : HahnSeries ℚ F)).coeff q =
      ((k • w : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K F,
      algebraMap_puiseux_eq_single, IntermediateField.coe_mul, IntermediateField.coe_mul,
      TauCeti.puiseuxField.coe_single, coeff_hahnMapCoeffs,
      mul_comm (HahnSeries.single 0 (algebraMap K F k)), HahnSeries.coeff_mul_single_zero,
      mul_comm (HahnSeries.single 0 (algebraMap K F k)), HahnSeries.coeff_mul_single_zero,
      mul_comm _ (algebraMap K F k), ← Algebra.smul_def, D.map_smul]
    change k • D ((z : HahnSeries ℚ F).coeff q) = (hahnMapCoeffs D z.1).coeff q * algebraMap K F k
    rw [coeff_hahnMapCoeffs, Algebra.smul_def, mul_comm]
  map_one_eq_zero' := Subtype.ext (hahnMapCoeffs D).map_one_eq_zero
  leibniz' z₁ z₂ := Subtype.ext ((hahnMapCoeffs D).leibniz z₁.1 z₂.1)
@[simp] theorem coe_puiseuxMapCoeffs (D : Derivation K F F) (z : TauCeti.puiseuxField F) :
    ((puiseuxMapCoeffs D z : TauCeti.puiseuxField F) : HahnSeries ℚ F) =
      hahnMapCoeffs D (z : HahnSeries ℚ F) := (rfl)
/-- Subtype unfolding of `puiseuxMapCoeffs D`. -/
theorem puiseuxMapCoeffs_def (D : Derivation K F F) (z : TauCeti.puiseuxField F) :
    (puiseuxMapCoeffs D z : TauCeti.puiseuxField F) =
      (⟨hahnMapCoeffs D z.1, hahnMapCoeffs_mem_puiseuxField D z.2⟩ : TauCeti.puiseuxField F) :=
  (rfl)
theorem coeff_puiseuxMapCoeffs (D : Derivation K F F) (z : TauCeti.puiseuxField F)
    (q : ℚ) : ((puiseuxMapCoeffs D z : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q =
      D ((z : HahnSeries ℚ F).coeff q) := coeff_hahnMapCoeffs D z.1 q
@[simp] theorem puiseuxMapCoeffs_single (D : Derivation K F F) (q : ℚ) (a : F) :
    puiseuxMapCoeffs D (TauCeti.puiseuxField.single F q a) =
      TauCeti.puiseuxField.single F q (D a) := by
  apply Subtype.ext; ext r; by_cases h : r = q <;> simp [h]
@[simp] theorem puiseuxMapCoeffs_algebraMap (D : Derivation K F F) (a : F) :
    puiseuxMapCoeffs D (algebraMap F (TauCeti.puiseuxField F) a) =
      algebraMap F (TauCeti.puiseuxField F) (D a) := by
  rw [algebraMap_puiseux_eq_single, algebraMap_puiseux_eq_single, puiseuxMapCoeffs_single]
theorem puiseuxMapCoeffs_single_one (D : Derivation K F F) (q : ℚ) :
    puiseuxMapCoeffs D (TauCeti.puiseuxField.single F q 1) = 0 := by
  rw [puiseuxMapCoeffs_single, D.map_one_eq_zero, TauCeti.puiseuxField.single_eq_zero_iff.mpr rfl]
variable (F) in
/-- Coefficient-field extension `TauCeti.puiseuxField K →ₐ[K] TauCeti.puiseuxField F`. -/
def puiseuxBaseChange : TauCeti.puiseuxField K →ₐ[K] TauCeti.puiseuxField F where
  toRingHom := ((HahnSeries.mapRingHom (algebraMap K F)).comp
      (TauCeti.puiseuxField K).val.toRingHom).codRestrict
      (TauCeti.puiseuxField F).toSubring fun z ↦ by
        obtain ⟨n, hn⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp z.2
        refine TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q ?_⟩
        rw [RingHom.comp_apply, HahnSeries.mapRingHom_apply] at hq
        rwa [HahnSeries.support_map_of_injective _ (algebraMap K F).injective] at hq
  commutes' c := by
    apply Subtype.ext; ext q
    change (HahnSeries.mapRingHom (algebraMap K F)
      ((algebraMap K (TauCeti.puiseuxField K) c : TauCeti.puiseuxField K) :
        HahnSeries ℚ K)).coeff q =
      ((algebraMap K (TauCeti.puiseuxField F) c : TauCeti.puiseuxField F) :
        HahnSeries ℚ F).coeff q
    rw [IsScalarTower.algebraMap_apply K F (TauCeti.puiseuxField F) c,
      algebraMap_puiseux_eq_single, algebraMap_puiseux_eq_single, HahnSeries.coeff_mapRingHom]
    by_cases h : q = 0 <;> simp [h]
@[simp] theorem coe_puiseuxBaseChange (z : TauCeti.puiseuxField K) :
    ((puiseuxBaseChange F z : TauCeti.puiseuxField F) : HahnSeries ℚ F) =
      HahnSeries.mapRingHom (algebraMap K F) (z : HahnSeries ℚ K) := (rfl)
theorem coeff_puiseuxBaseChange (z : TauCeti.puiseuxField K) (q : ℚ) :
    ((puiseuxBaseChange F z : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q =
      algebraMap K F ((z : HahnSeries ℚ K).coeff q) :=
  HahnSeries.coeff_mapRingHom (algebraMap K F) z.1 q
@[simp] theorem puiseuxBaseChange_single (q : ℚ) (c : K) :
    puiseuxBaseChange F (TauCeti.puiseuxField.single K q c) =
      TauCeti.puiseuxField.single F q (algebraMap K F c) := by
  apply Subtype.ext; ext r; by_cases h : r = q <;> simp [h]
theorem orderTop_puiseuxBaseChange (z : TauCeti.puiseuxField K) :
    ((puiseuxBaseChange F z : TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop =
      (z : HahnSeries ℚ K).orderTop := by
  rw [coe_puiseuxBaseChange, HahnSeries.mapRingHom_apply]
  exact HahnSeries.orderTop_map_of_injective z.1 (algebraMap K F).injective
@[simp] theorem puiseuxMapCoeffs_puiseuxBaseChange (D : Derivation K F F)
    (z : TauCeti.puiseuxField K) : puiseuxMapCoeffs D (puiseuxBaseChange F z) = 0 := by
  apply Subtype.ext; ext q; simp
/-- Multiplying by a `K`-constant Puiseux series commutes with `puiseuxMapCoeffs D`. -/
theorem puiseuxMapCoeffs_puiseuxBaseChange_mul (D : Derivation K F F)
    (z : TauCeti.puiseuxField K) (w : TauCeti.puiseuxField F) :
    puiseuxMapCoeffs D (puiseuxBaseChange F z * w) = puiseuxBaseChange F z * puiseuxMapCoeffs D w :=
  by rw [(puiseuxMapCoeffs D).leibniz, puiseuxMapCoeffs_puiseuxBaseChange, smul_zero, add_zero,
       smul_eq_mul]
/-- Finite Puiseux residue commutes with coefficientwise `K`-derivations. -/
@[simp] theorem residue_puiseuxMapCoeffs (D : Derivation K F F) (z : TauCeti.puiseuxField F) :
    TauCeti.puiseuxField.residue F (puiseuxMapCoeffs D z) =
      D (TauCeti.puiseuxField.residue F z) := by
  rw [TauCeti.puiseuxField.residue_apply, TauCeti.puiseuxField.residue_apply,
    coeff_puiseuxMapCoeffs]
/-- `puiseuxPiInfty` commutes with coefficientwise `K`-derivations. -/
@[simp] theorem puiseuxPiInfty_puiseuxMapCoeffs (D : Derivation K F F)
    (z : TauCeti.puiseuxField F) :
    puiseuxPiInfty (puiseuxMapCoeffs D z) = D (puiseuxPiInfty z) := coeff_puiseuxMapCoeffs D z 1
end CoefficientwiseDerivations

/-! ### Section 3: Puiseux Factorization, Affine-Linear Leading Terms, and Formal Logarithms -/

section PuiseuxFactorization
variable {F : Type*} [Field F]
/-- Lowest rational exponent of a Puiseux series `z` (`0` when `z = 0`). -/
def puiseuxOrder (z : TauCeti.puiseuxField F) : ℚ := (z : HahnSeries ℚ F).order
/-- Explicit unfolding of `puiseuxOrder`. -/
theorem puiseuxOrder_def (z : TauCeti.puiseuxField F) :
    puiseuxOrder z = (z : HahnSeries ℚ F).order := (rfl)
/-- Leading coefficient of `z` at exponent `puiseuxOrder z` (`0` when `z = 0`). -/
def puiseuxLeadCoeff (z : TauCeti.puiseuxField F) : F :=
  (z : HahnSeries ℚ F).coeff (z : HahnSeries ℚ F).order
/-- Explicit unfolding of `puiseuxLeadCoeff`. -/
theorem puiseuxLeadCoeff_def (z : TauCeti.puiseuxField F) :
    puiseuxLeadCoeff z = (z : HahnSeries ℚ F).coeff (z : HahnSeries ℚ F).order := (rfl)
/-- Positive-order tail `W` in the factorization `z = c * t^e * (1 + W)` (`0` when `z = 0`). -/
def puiseuxTail (z : TauCeti.puiseuxField F) : TauCeti.puiseuxField F := by
  classical exact if z = 0 then 0 else z *
    (algebraMap F (TauCeti.puiseuxField F) (puiseuxLeadCoeff z) *
      TauCeti.puiseuxField.single F (puiseuxOrder z) 1)⁻¹ - 1
/-- Explicit unfolding of `puiseuxTail` for nonzero `z`. -/
theorem puiseuxTail_of_ne_zero {z : TauCeti.puiseuxField F} (hz : z ≠ 0) :
    puiseuxTail z = z * (algebraMap F (TauCeti.puiseuxField F) (puiseuxLeadCoeff z) *
      TauCeti.puiseuxField.single F (puiseuxOrder z) 1)⁻¹ - 1 := by unfold puiseuxTail; simp [hz]
@[simp] theorem puiseuxTail_zero : puiseuxTail (0 : TauCeti.puiseuxField F) = 0 := by
  unfold puiseuxTail; simp
private theorem orderTop_eq_coe_order {x : HahnSeries ℚ F} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℚ) := by simp [HahnSeries.orderTop, HahnSeries.order, hx]
/-- A nonzero Puiseux series has nonzero leading coefficient. -/
theorem puiseuxLeadCoeff_ne_zero {z : TauCeti.puiseuxField F} (hz : z ≠ 0) :
    puiseuxLeadCoeff z ≠ 0 :=
  HahnSeries.coeff_orderTop_ne (orderTop_eq_coe_order (Subtype.coe_ne_coe.mpr hz))
/-- A Puiseux series `W` with `0 < W.orderTop` satisfies `1 + W ≠ 0`. -/
theorem one_add_ne_zero_of_orderTop_pos {W : TauCeti.puiseuxField F}
    (hW : 0 < (W : HahnSeries ℚ F).orderTop) : 1 + W ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun x : HahnSeries ℚ F ↦ x.coeff 0) (congrArg Subtype.val h0)
  rw [IntermediateField.coe_add, IntermediateField.coe_one, HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_orderTop hW] at hc; simp [HahnSeries.coeff_one] at hc
/-- For `z ≠ 0`, `puiseuxTail z` has strictly positive `orderTop`. -/
theorem orderTop_puiseuxTail_pos {z : TauCeti.puiseuxField F} (hz : z ≠ 0) :
    0 < ((puiseuxTail z : TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop := by
  rw [puiseuxTail_of_ne_zero hz, TauCeti.puiseuxField.algebraMap_mul_single, mul_one,
    TauCeti.puiseuxField.inv_single]
  let u : TauCeti.puiseuxField F :=
    z * TauCeti.puiseuxField.single F (-puiseuxOrder z) (puiseuxLeadCoeff z)⁻¹ - 1
  change 0 < (u : HahnSeries ℚ F).orderTop
  have hu_val : (u : HahnSeries ℚ F) =
      (z : HahnSeries ℚ F) * HahnSeries.single (-puiseuxOrder z) (puiseuxLeadCoeff z)⁻¹ - 1 := by
    change (TauCeti.puiseuxField F).val u = _; simp [u]
  have hw_nonpos : ∀ q : ℚ, q ≤ 0 → (u : HahnSeries ℚ F).coeff q = 0 := fun q hq ↦ by
    rw [hu_val, HahnSeries.coeff_sub, HahnSeries.coeff_mul_single, sub_neg_eq_add]
    rcases lt_or_eq_of_le hq with hlt | rfl
    · have hlt_ord : ((q + puiseuxOrder z : ℚ) : WithTop ℚ) < (z : HahnSeries ℚ F).orderTop := by
        rw [orderTop_eq_coe_order (Subtype.coe_ne_coe.mpr hz), ← puiseuxOrder_def,
          WithTop.coe_lt_coe]; linarith
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt_ord, zero_mul]
      simp [HahnSeries.coeff_one, ne_of_lt hlt]
    · rw [zero_add, puiseuxOrder_def, ← puiseuxLeadCoeff_def,
        mul_inv_cancel₀ (puiseuxLeadCoeff_ne_zero hz)]; simp [HahnSeries.coeff_one]
  by_cases hw0 : (u : HahnSeries ℚ F) = 0
  · rw [hw0]; simp
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hw0)
    rw [← hq, WithTop.coe_pos]; by_contra! hle
    exact HahnSeries.coeff_orderTop_ne hq.symm (hw_nonpos q hle)
/-- Multiplicative Puiseux factorization `z = c * t^e * (1 + W)` for any `z ≠ 0`. -/
theorem puiseux_factorization {z : TauCeti.puiseuxField F} (hz : z ≠ 0) :
    z = algebraMap F (TauCeti.puiseuxField F) (puiseuxLeadCoeff z) *
      TauCeti.puiseuxField.single F (puiseuxOrder z) 1 * (1 + puiseuxTail z) := by
  have hm : algebraMap F (TauCeti.puiseuxField F) (puiseuxLeadCoeff z) *
      TauCeti.puiseuxField.single F (puiseuxOrder z) 1 ≠ 0 := by
    rw [TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
    exact TauCeti.puiseuxField.single_eq_zero_iff.not.mpr (puiseuxLeadCoeff_ne_zero hz)
  rw [puiseuxTail_of_ne_zero hz, add_sub_cancel, mul_comm z _, mul_inv_cancel_left₀ hm]
end PuiseuxFactorization

section AffineLinearCoefficients
/-- `K`-submodule of affine-linear polynomials `K[a]_{≤ 1}` in `MvPolynomial σ K`. -/
def mvAffineLinearSubmodule (K σ : Type*) [CommSemiring K] : Submodule K (MvPolynomial σ K) where
  carrier := {P | P.totalDegree ≤ 1}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)
  smul_mem' c {P} hP := by
    rw [MvPolynomial.smul_eq_C_mul]; exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa [MvPolynomial.totalDegree_C] using hP)
@[simp] theorem mem_mvAffineLinearSubmodule_iff {K σ : Type*} [CommSemiring K]
    {P : MvPolynomial σ K} : P ∈ mvAffineLinearSubmodule K σ ↔ P.totalDegree ≤ 1 := Iff.rfl
theorem C_mem_mvAffineLinearSubmodule {K σ : Type*} [CommSemiring K] (c : K) :
    MvPolynomial.C c ∈ mvAffineLinearSubmodule K σ := by simp [MvPolynomial.totalDegree_C]
theorem X_mem_mvAffineLinearSubmodule {K σ : Type*} [CommSemiring K] (i : σ) :
    MvPolynomial.X i ∈ mvAffineLinearSubmodule K σ := by
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ K) 0]; simp
  · simp [MvPolynomial.totalDegree_X]
/-- Bivariate evaluation of `θ ∈ A[X][Y]` (`(Polynomial A)[X]`) at `(x, y)` in `R`. -/
def bivarEval {A R : Type*} [CommSemiring A] [CommSemiring R] (φ : A →+* R) (x y : R)
    (θ : A[X][X]) : R := θ.eval₂ (Polynomial.eval₂RingHom φ x) y
/-- Explicit unfolding of `bivarEval`. -/
theorem bivarEval_def {A R : Type*} [CommSemiring A] [CommSemiring R] (φ : A →+* R) (x y : R)
    (θ : A[X][X]) : bivarEval φ x y θ = θ.eval₂ (Polynomial.eval₂RingHom φ x) y := (rfl)
/-- Evaluating `θ ∈ A[X][Y]` with coefficients in a `K`-submodule `V ⊆ A` at constant-field
Puiseux series `x_K, y_K` yields coefficients in `algebraMap A F '' V` and `0 ≤ puiseuxOrder` when
`x_K, y_K` have non-negative `orderTop`. -/
theorem coeff_and_order_bivarEval_mem_submodule {K A F : Type*} [Field K] [CommRing A]
    [Algebra K A] [Field F] [Algebra K F] [Algebra A F] [IsScalarTower K A F]
    (V : Submodule K A) (x_K y_K : TauCeti.puiseuxField K) (θ : A[X][X])
    (hθ : ∀ j i, (θ.coeff j).coeff i ∈ V) :
    let z := bivarEval ((algebraMap F (TauCeti.puiseuxField F)).comp (algebraMap A F))
      (puiseuxBaseChange F x_K) (puiseuxBaseChange F y_K) θ
    (∀ q : ℚ, (z : HahnSeries ℚ F).coeff q ∈ algebraMap A F '' (V : Set A)) ∧
      puiseuxLeadCoeff z ∈ algebraMap A F '' (V : Set A) ∧
      (0 ≤ (x_K : HahnSeries ℚ K).orderTop → 0 ≤ (y_K : HahnSeries ℚ K).orderTop →
        0 ≤ puiseuxOrder z) := by
  intro z; let W : Submodule K F := V.map (IsScalarTower.toAlgHom K A F).toLinearMap
  have hexpand : z = ∑ j ∈ θ.support, ∑ i ∈ (θ.coeff j).support,
      algebraMap F (TauCeti.puiseuxField F) (algebraMap A F ((θ.coeff j).coeff i)) *
        puiseuxBaseChange F (x_K ^ i * y_K ^ j) := by
    simp only [z, bivarEval_def, Polynomial.eval₂_eq_sum, Polynomial.coe_eval₂RingHom,
      Polynomial.sum_def, RingHom.comp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow, map_pow]; ring
  have hsum_coeff : ∀ q : ℚ, (z : HahnSeries ℚ F).coeff q =
      ∑ j ∈ θ.support, ∑ i ∈ (θ.coeff j).support, algebraMap A F ((θ.coeff j).coeff i) *
        algebraMap K F (((x_K ^ i * y_K ^ j : TauCeti.puiseuxField K) :
          HahnSeries ℚ K).coeff q) := fun q ↦ by
    rw [hexpand]; change ((TauCeti.puiseuxField F).val _).coeff q = _
    rw [map_sum, HahnSeries.coeff_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, HahnSeries.coeff_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algebraMap_puiseux_eq_single, map_mul]
    change ((TauCeti.puiseuxField.single F 0 _ : HahnSeries ℚ F) *
      (puiseuxBaseChange F (x_K ^ i * y_K ^ j) : HahnSeries ℚ F)).coeff q = _
    rw [TauCeti.puiseuxField.coe_single, mul_comm (HahnSeries.single 0 _),
      HahnSeries.coeff_mul_single_zero, coeff_puiseuxBaseChange, mul_comm]
  have hcoeff : ∀ q : ℚ, (z : HahnSeries ℚ F).coeff q ∈ algebraMap A F '' (V : Set A) := fun q ↦ by
    change (z : HahnSeries ℚ F).coeff q ∈ W; rw [hsum_coeff q]
    refine W.sum_mem fun j _ ↦ W.sum_mem fun i _ ↦ ⟨(((x_K ^ i * y_K ^ j :
      TauCeti.puiseuxField K) : HahnSeries ℚ K).coeff q) • (θ.coeff j).coeff i,
      V.smul_mem _ (hθ j i), ?_⟩
    change algebraMap A F _ = _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A F, mul_comm]
  refine ⟨hcoeff, hcoeff (z : HahnSeries ℚ F).order, fun hx hy ↦ ?_⟩
  have hneg_zero : ∀ q : ℚ, q < 0 → (z : HahnSeries ℚ F).coeff q = 0 := fun q hq ↦ by
    rw [hsum_coeff q]; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hxy : 0 ≤ ((x_K ^ i * y_K ^ j : TauCeti.puiseuxField K) : HahnSeries ℚ K).orderTop := by
      rw [IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_pow]
      exact (add_nonneg ((nsmul_nonneg hx i).trans HahnSeries.orderTop_nsmul_le_orderTop_pow)
        ((nsmul_nonneg hy j).trans HahnSeries.orderTop_nsmul_le_orderTop_pow)).trans
        HahnSeries.orderTop_add_le_mul
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hxy),
      map_zero, mul_zero]
  by_cases hz0 : (z : HahnSeries ℚ F) = 0
  · simp [puiseuxOrder_def, hz0]
  · by_contra! hlt
    exact HahnSeries.coeff_orderTop_ne (orderTop_eq_coe_order hz0) (hneg_zero (puiseuxOrder z) hlt)
/-- Specialization to affine-linear polynomials `K[a]_{≤ 1} ⊆ MvPolynomial σ K`. -/
theorem puiseuxLeadCoeff_mem_affineLinear {K F σ : Type*} [Field K] [Field F] [Algebra K F]
    [Algebra (MvPolynomial σ K) F] [IsScalarTower K (MvPolynomial σ K) F]
    (x_K y_K : TauCeti.puiseuxField K) (θ : (MvPolynomial σ K)[X][X])
    (hθ : ∀ j i, ((θ.coeff j).coeff i).totalDegree ≤ 1) :
    let z := bivarEval
      ((algebraMap F (TauCeti.puiseuxField F)).comp (algebraMap (MvPolynomial σ K) F))
      (puiseuxBaseChange F x_K) (puiseuxBaseChange F y_K) θ
    puiseuxLeadCoeff z ∈
      algebraMap (MvPolynomial σ K) F '' (mvAffineLinearSubmodule K σ : Set (MvPolynomial σ K)) ∧
      (0 ≤ (x_K : HahnSeries ℚ K).orderTop → 0 ≤ (y_K : HahnSeries ℚ K).orderTop →
        0 ≤ puiseuxOrder z) :=
  let h := coeff_and_order_bivarEval_mem_submodule (F := F) (mvAffineLinearSubmodule K σ) x_K y_K
    θ hθ
  ⟨h.2.1, h.2.2⟩
end AffineLinearCoefficients

section FormalLogarithm
/-- Evaluating any formal power series `f : PowerSeries F` via `PowerSeries.heval` on a Puiseux
series `W : TauCeti.puiseuxField F` stays inside `TauCeti.puiseuxField F`. -/
theorem heval_mem_puiseuxField {F : Type*} [Field F] (f : PowerSeries F)
    (W : TauCeti.puiseuxField F) :
    PowerSeries.heval (W : HahnSeries ℚ F) f ∈ TauCeti.puiseuxField F := by
  by_cases hW : 0 < (W : HahnSeries ℚ F).orderTop
  · obtain ⟨n, w, hw⟩ := TauCeti.mem_puiseuxField_iff.mp W.2
    refine TauCeti.mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ ?_⟩
    rw [HahnSeries.mem_support, PowerSeries.coeff_heval] at hq
    obtain ⟨k, hk⟩ : ∃ k : ℕ,
        ((HahnSeries.SummableFamily.powerSeriesFamily (W : HahnSeries ℚ F) f).coeff q) k ≠ 0 := by
      by_contra! hall; exact hq (finsum_eq_zero_of_forall_eq_zero hall)
    rw [HahnSeries.SummableFamily.coeff_def,
      HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hW, HahnSeries.coeff_smul,
      ← hw, ← map_pow] at hk
    exact (LaurentSeries.mem_range_ramifiedEmbedding_iff n).mp ⟨w ^ k, rfl⟩ q
      (right_ne_zero_of_mul hk)
  · rw [HahnSeries.heval_of_not_orderTop_pos hW]
    have hsmul : PowerSeries.constantCoeff f • (1 : HahnSeries ℚ F) =
        HahnSeries.single 0 (PowerSeries.constantCoeff f) := by
      ext q; by_cases h : q = 0 <;> simp [h]
    rw [hsmul]; exact TauCeti.single_mem_puiseuxField 0 _

variable {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]
/-- Formal logarithm `log(1 + W) = ∑_{k ≥ 1} (-1)^{k-1} W^k / k` via `PowerSeries.log F`. -/
def puiseuxLogOneAdd (W : TauCeti.puiseuxField F) : TauCeti.puiseuxField F :=
  ⟨PowerSeries.heval (W : HahnSeries ℚ F) (PowerSeries.log F),
    heval_mem_puiseuxField (PowerSeries.log F) W⟩
/-- Explicit subtype unfolding of `puiseuxLogOneAdd`. -/
theorem puiseuxLogOneAdd_def (W : TauCeti.puiseuxField F) :
    puiseuxLogOneAdd W = ⟨PowerSeries.heval (W : HahnSeries ℚ F) (PowerSeries.log F),
      heval_mem_puiseuxField (PowerSeries.log F) W⟩ := (rfl)
@[simp] theorem coe_puiseuxLogOneAdd (W : TauCeti.puiseuxField F) :
    ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F) =
      PowerSeries.heval (W : HahnSeries ℚ F) (PowerSeries.log F) := (rfl)
@[simp] theorem puiseuxLogOneAdd_zero : puiseuxLogOneAdd (0 : TauCeti.puiseuxField F) = 0 := by
  apply Subtype.ext; change PowerSeries.heval (0 : HahnSeries ℚ F) (PowerSeries.log F) = 0
  rw [PowerSeries.heval_apply, HahnSeries.SummableFamily.powerSeriesFamily_hsum_zero,
    PowerSeries.constantCoeff_log, zero_smul]
/-- `puiseuxLogOneAdd W` always has strictly positive `orderTop`. -/
theorem orderTop_puiseuxLogOneAdd_pos (W : TauCeti.puiseuxField F) :
    0 < ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop := by
  by_cases hW : 0 < (W : HahnSeries ℚ F).orderTop
  · have hu : 0 < ((1 + (W : HahnSeries ℚ F)) - 1).orderTop := by simpa using hW
    have h := HahnSeries.orderTop_hlog_pos hu; rwa [HahnSeries.hlog_def, add_sub_cancel_left] at h
  · have h0 : ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F) = 0 := by
      rw [coe_puiseuxLogOneAdd, HahnSeries.heval_of_not_orderTop_pos hW,
        PowerSeries.constantCoeff_log, zero_smul]
    rw [h0]; simp
/-- Every coefficient of `puiseuxLogOneAdd W` at exponent `q ≤ 0` vanishes. -/
theorem coeff_puiseuxLogOneAdd_eq_zero_of_nonpos (W : TauCeti.puiseuxField F) {q : ℚ}
    (hq : q ≤ 0) : ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop
    (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hq) (orderTop_puiseuxLogOneAdd_pos W))
theorem coeff_zero_puiseuxLogOneAdd (W : TauCeti.puiseuxField F) :
    ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff 0 = 0 :=
  coeff_puiseuxLogOneAdd_eq_zero_of_nonpos W le_rfl
private theorem coeff_log_eq_div {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k (PowerSeries.log F) = (-1 : F) ^ (k - 1) / (k : F) := by
  rw [PowerSeries.coeff_log, ite_eq_right_iff.mpr (by omega), show k + 1 = (k - 1) + 2 by omega,
    pow_add, neg_one_sq, mul_one, map_div₀, map_pow, map_neg, map_one, map_natCast]
/-- Finite partial-sum formula for `(puiseuxLogOneAdd W).coeff q` whenever
`(q : WithTop ℚ) < (N + 1) • W.orderTop`. -/
theorem coeff_puiseuxLogOneAdd_eq_sum_Icc {W : TauCeti.puiseuxField F}
    (hW : 0 < (W : HahnSeries ℚ F).orderTop) (q : ℚ) (N : ℕ)
    (hq : (q : WithTop ℚ) < (N + 1) • (W : HahnSeries ℚ F).orderTop) :
    ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q =
      ((∑ k ∈ Finset.Icc 1 N, ((-1 : F) ^ (k - 1) / (k : F)) • W ^ k :
        TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q := by
  rw [coe_puiseuxLogOneAdd, PowerSeries.coeff_heval]
  let g := (HahnSeries.SummableFamily.powerSeriesFamily (W : HahnSeries ℚ F)
    (PowerSeries.log F)).coeff q
  have hsupp : Function.support g ⊆ (Finset.Icc 1 N : Set ℕ) := fun k hk ↦ by
    rw [Function.mem_support] at hk
    have hk_eq : g k =
        (PowerSeries.coeff k (PowerSeries.log F) • (W : HahnSeries ℚ F) ^ k).coeff q := by
      simp [g, HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hW]
    rw [hk_eq] at hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hk)
    have hkN : k ≤ N := by
      by_contra! hgt; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : N + 1 ≤ k)
      have h1 : (N + 1) • (W : HahnSeries ℚ F).orderTop ≤ k • (W : HahnSeries ℚ F).orderTop := by
        rw [hd, add_nsmul _ (N + 1) d]; exact le_add_of_nonneg_right (nsmul_nonneg (le_of_lt hW) d)
      have hord_le := h1.trans HahnSeries.orderTop_nsmul_le_orderTop_pow
      exact hk (by rw [HahnSeries.coeff_smul,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le hq hord_le), smul_zero])
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)
  rw [finsum_eq_sum_of_support_subset g hsupp]
  change ∑ k ∈ Finset.Icc 1 N, g k = ((TauCeti.puiseuxField F).val _).coeff q
  rw [map_sum, HahnSeries.coeff_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; simp only [g, HahnSeries.SummableFamily.coeff_def,
    HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hW, coeff_log_eq_div hk1,
    HahnSeries.coeff_smul, smul_eq_mul]
  change _ = ((((-1 : F) ^ (k - 1) / (k : F)) • W ^ k : TauCeti.puiseuxField F) :
    HahnSeries ℚ F).coeff q
  rw [Algebra.smul_def, algebraMap_puiseux_eq_single, IntermediateField.coe_mul,
    IntermediateField.coe_pow, TauCeti.puiseuxField.coe_single,
    mul_comm (HahnSeries.single 0 _), HahnSeries.coeff_mul_single_zero, mul_comm]
/-- Finite partial-sum formula for `(puiseuxLogOneAdd W).coeff q` when `q < N * W.order`. -/
theorem coeff_puiseuxLogOneAdd_of_lt_mul_order {W : TauCeti.puiseuxField F}
    (hW : 0 < (W : HahnSeries ℚ F).orderTop) (hW0 : W ≠ 0) (q : ℚ) (N : ℕ)
    (hq : q < (N : ℚ) * (W : HahnSeries ℚ F).order) :
    ((puiseuxLogOneAdd W : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q =
      ((∑ k ∈ Finset.Icc 1 N, ((-1 : F) ^ (k - 1) / (k : F)) • W ^ k :
        TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q := by
  have htop := orderTop_eq_coe_order (Subtype.coe_ne_coe.mpr hW0)
  have hord_pos : 0 < (W : HahnSeries ℚ F).order := WithTop.coe_pos.mp (htop ▸ hW)
  refine coeff_puiseuxLogOneAdd_eq_sum_Icc hW q N ?_
  rw [htop, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linarith
private theorem deriv_algebraMap_rat_eq_zero (D : Derivation K F F) (q : ℚ) :
    D (algebraMap ℚ F q) = 0 := by
  have hden : (q.den : F) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnat : ∀ m : ℕ, D (m : F) = 0 := fun m ↦ by
    rw [← nsmul_one m, map_nsmul, D.map_one_eq_zero, nsmul_zero]
  have hint : ∀ m : ℤ, D (m : F) = 0 := fun m ↦ by
    rw [← zsmul_one m, map_zsmul, D.map_one_eq_zero, zsmul_zero]
  have hd := congrArg D (show algebraMap ℚ F q * (q.den : F) = (q.num : F) by
    rw [eq_ratCast, Rat.cast_def, div_mul_cancel₀ _ hden])
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, hnat q.den, hint q.num, mul_zero, zero_add] at hd
  exact mul_left_cancel₀ hden (hd.trans (mul_zero _).symm)
omit [CharZero F] in
private theorem hahnMapCoeffs_heval_of_coeff_const (D : Derivation K F F) {x : HahnSeries ℚ F}
    (hx : 0 < x.orderTop) (f : PowerSeries F) (hf : ∀ n : ℕ, D (PowerSeries.coeff n f) = 0) :
    hahnMapCoeffs D (f.heval x) = (PowerSeries.derivative f).heval x * hahnMapCoeffs D x := by
  obtain ⟨t, ht, hsum⟩ := HahnSeries.IsStronglyAdditive.map_summableFamily_nat
    (isStronglyAdditive_hahnMapCoeffs D) (HahnSeries.SummableFamily.powerSeriesFamily x f)
  have hsmul_const : ∀ (c : F) (y : HahnSeries ℚ F), D c = 0 →
      hahnMapCoeffs D (c • y) = c • hahnMapCoeffs D y := fun c y hc ↦ by
    ext q; simp [D.leibniz, smul_eq_mul, hc]
  have ht0 : t 0 = 0 := by
    rw [ht 0, HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    change hahnMapCoeffs D (PowerSeries.coeff 0 f • x ^ 0) = 0
    rw [pow_zero, hsmul_const _ _ (hf 0), (hahnMapCoeffs D).map_one_eq_zero, smul_zero]
  have htsucc : ∀ n : ℕ, t (n + 1) = hahnMapCoeffs D x *
      HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.derivative f) n := fun n ↦ by
    rw [ht (n + 1), HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
      HahnSeries.SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    change hahnMapCoeffs D (PowerSeries.coeff (n + 1) f • x ^ (n + 1)) =
      hahnMapCoeffs D x * (PowerSeries.coeff n (PowerSeries.derivative f) • x ^ n)
    rw [hsmul_const _ _ (hf (n + 1)), (hahnMapCoeffs D).leibniz_pow, Nat.add_sub_cancel,
      PowerSeries.coeff_derivative, smul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul,
      Nat.cast_add, Nat.cast_one, ← HahnSeries.single_zero_mul_eq_smul,
      ← HahnSeries.single_zero_mul_eq_smul]; ring
  let tShift : HahnSeries.SummableFamily ℚ F ℕ :=
    hahnMapCoeffs D x • HahnSeries.SummableFamily.powerSeriesFamily x (PowerSeries.derivative f)
  have hemb : tShift.embDomain ⟨Nat.succ, Nat.succ_injective⟩ = t := by
    apply HahnSeries.SummableFamily.ext; rintro (_ | m)
    · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range, ht0]
      rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j hj
    · exact (HahnSeries.SummableFamily.embDomain_image tShift
        ⟨Nat.succ, Nat.succ_injective⟩).trans
        (by rw [htsucc m]; simp [tShift, HahnSeries.of_symm_smul_of_eq_mul])
  exact hsum.trans <| by
    rw [← hemb, HahnSeries.SummableFamily.hsum_embDomain, HahnSeries.SummableFamily.hsum_smul,
      ← PowerSeries.heval_apply, mul_comm]
/-- Logarithmic chain rule `puiseuxMapCoeffs D (puiseuxLogOneAdd W) = puiseuxMapCoeffs D W / (1+W)`
whenever `0 < W.orderTop`. -/
theorem puiseuxMapCoeffs_puiseuxLogOneAdd (D : Derivation K F F) {W : TauCeti.puiseuxField F}
    (hW : 0 < (W : HahnSeries ℚ F).orderTop) :
    puiseuxMapCoeffs D (puiseuxLogOneAdd W) = puiseuxMapCoeffs D W / (1 + W) := by
  rw [eq_div_iff (one_add_ne_zero_of_orderTop_pos hW)]; apply Subtype.ext
  have hlog_const : ∀ n : ℕ, D (PowerSeries.coeff n (PowerSeries.log F)) = 0 := fun n ↦ by
    rw [PowerSeries.coeff_log]; split_ifs; · exact map_zero D
    · exact deriv_algebraMap_rat_eq_zero D _
  have h1X : ((1 + W : TauCeti.puiseuxField F) : HahnSeries ℚ F) =
      PowerSeries.heval (W : HahnSeries ℚ F) (1 + PowerSeries.X) := by
    rw [map_add, map_one, PowerSeries.heval_X (W : HahnSeries ℚ F) hW]; rfl
  rw [IntermediateField.coe_mul, coe_puiseuxMapCoeffs, coe_puiseuxMapCoeffs, coe_puiseuxLogOneAdd,
    hahnMapCoeffs_heval_of_coeff_const D hW (PowerSeries.log F) hlog_const, h1X,
    mul_right_comm, ← map_mul, PowerSeries.derivative_log_mul_one_add_X, map_one, one_mul]
/-- Truncated Puiseux formal logarithm `L_c + log(1 + W)` for `W = puiseuxTail z`. -/
def puiseuxFormalLog (L_c : F) (z : TauCeti.puiseuxField F) : TauCeti.puiseuxField F :=
  algebraMap F (TauCeti.puiseuxField F) L_c + puiseuxLogOneAdd (puiseuxTail z)
/-- Explicit unfolding of `puiseuxFormalLog`. -/
theorem puiseuxFormalLog_def (L_c : F) (z : TauCeti.puiseuxField F) : puiseuxFormalLog L_c z =
    algebraMap F (TauCeti.puiseuxField F) L_c + puiseuxLogOneAdd (puiseuxTail z) := (rfl)
/-- Constant coefficient of `puiseuxFormalLog L_c z` equals `L_c`. -/
@[simp] theorem coeff_zero_puiseuxFormalLog (L_c : F) (z : TauCeti.puiseuxField F) :
    ((puiseuxFormalLog L_c z : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff 0 = L_c := by
  rw [puiseuxFormalLog_def, algebraMap_puiseux_eq_single, IntermediateField.coe_add,
    TauCeti.puiseuxField.coe_single, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
    coeff_zero_puiseuxLogOneAdd, add_zero]
/-- Every negative-exponent coefficient of `puiseuxFormalLog L_c z` vanishes. -/
theorem coeff_puiseuxFormalLog_eq_zero_of_neg (L_c : F) (z : TauCeti.puiseuxField F) {q : ℚ}
    (hq : q < 0) :
    ((puiseuxFormalLog L_c z : TauCeti.puiseuxField F) : HahnSeries ℚ F).coeff q = 0 := by
  rw [puiseuxFormalLog_def, algebraMap_puiseux_eq_single, IntermediateField.coe_add,
    TauCeti.puiseuxField.coe_single, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne
    (ne_of_lt hq), coeff_puiseuxLogOneAdd_eq_zero_of_nonpos _ (le_of_lt hq), add_zero]
/-- Logarithmic differentiation law `puiseuxMapCoeffs D (puiseuxFormalLog L_c z) = D z / z`
whenever `z ≠ 0` and `D L_c = D (puiseuxLeadCoeff z) / puiseuxLeadCoeff z`. -/
theorem puiseuxMapCoeffs_puiseuxFormalLog (D : Derivation K F F) {L_c : F}
    {z : TauCeti.puiseuxField F} (hz : z ≠ 0)
    (hL : D L_c = D (puiseuxLeadCoeff z) / puiseuxLeadCoeff z) :
    puiseuxMapCoeffs D (puiseuxFormalLog L_c z) = puiseuxMapCoeffs D z / z := by
  set c := puiseuxLeadCoeff z; set t_e := TauCeti.puiseuxField.single F (puiseuxOrder z) 1
  set W := puiseuxTail z; have hc : c ≠ 0 := puiseuxLeadCoeff_ne_zero hz
  have hcF : algebraMap F (TauCeti.puiseuxField F) c ≠ 0 :=
    (map_ne_zero (algebraMap F (TauCeti.puiseuxField F))).mpr hc
  have hte : t_e ≠ 0 := TauCeti.puiseuxField.single_eq_zero_iff.not.mpr one_ne_zero
  have hW : 0 < (W : HahnSeries ℚ F).orderTop := orderTop_puiseuxTail_pos hz
  have h1W : 1 + W ≠ 0 := one_add_ne_zero_of_orderTop_pos hW
  have hfac : z = algebraMap F (TauCeti.puiseuxField F) c * t_e * (1 + W) :=
    puiseux_factorization hz
  have hdz : puiseuxMapCoeffs D z =
      algebraMap F (TauCeti.puiseuxField F) (D c) * t_e * (1 + W) +
        algebraMap F (TauCeti.puiseuxField F) c * t_e * puiseuxMapCoeffs D W := by
    conv_lhs => rw [hfac]
    rw [(puiseuxMapCoeffs D).leibniz, (puiseuxMapCoeffs D).leibniz]
    simp only [smul_eq_mul, t_e, puiseuxMapCoeffs_algebraMap, puiseuxMapCoeffs_single_one,
      map_add, (puiseuxMapCoeffs D).map_one_eq_zero, zero_add, mul_zero]; ring
  rw [puiseuxFormalLog_def, map_add, puiseuxMapCoeffs_algebraMap,
    puiseuxMapCoeffs_puiseuxLogOneAdd D hW, hL, map_div₀, hdz]
  conv_rhs => rw [hfac]
  field_simp
/-- Differentiating a branch sum `∑ l ∈ s, f_l * puiseuxFormalLog (L l) (θ l)` with `K`-constant
branch factors `f_l` yields `∑ l ∈ s, f_l * (puiseuxMapCoeffs D (θ l) / θ l)`, commuting with
both finite Puiseux residues and `puiseuxPiInfty`. -/
theorem residue_and_piInfty_puiseuxFormalLog_sum (D : Derivation K F F) {ι : Type*}
    (s : Finset ι) (f : ι → TauCeti.puiseuxField K) (L : ι → F) (θ : ι → TauCeti.puiseuxField F)
    (hθ : ∀ l ∈ s, θ l ≠ 0)
    (hL : ∀ l ∈ s, D (L l) = D (puiseuxLeadCoeff (θ l)) / puiseuxLeadCoeff (θ l)) :
    let S_hat := ∑ l ∈ s, puiseuxBaseChange F (f l) * puiseuxFormalLog (L l) (θ l)
    let S := ∑ l ∈ s, puiseuxBaseChange F (f l) * (puiseuxMapCoeffs D (θ l) / θ l)
    puiseuxMapCoeffs D S_hat = S ∧
      D (TauCeti.puiseuxField.residue F S_hat) = TauCeti.puiseuxField.residue F S ∧
      D (puiseuxPiInfty S_hat) = puiseuxPiInfty S := by
  intro S_hat S
  have hd : puiseuxMapCoeffs D S_hat = S := by
    dsimp only [S_hat, S]; rw [map_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [puiseuxMapCoeffs_puiseuxBaseChange_mul, puiseuxMapCoeffs_puiseuxFormalLog D (hθ l hl)
      (hL l hl)]
  exact ⟨hd, by rw [← residue_puiseuxMapCoeffs, hd], by rw [← puiseuxPiInfty_puiseuxMapCoeffs, hd]⟩
end FormalLogarithm
end Papers.arxiv_2410_03745
