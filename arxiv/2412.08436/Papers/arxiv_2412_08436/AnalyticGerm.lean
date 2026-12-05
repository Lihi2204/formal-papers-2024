/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.Analysis.Analytic.GermRing
public import TauCeti.RingTheory.MvPolynomial.Ideal

import PaperLib.AlgebraicGeometry.ArtinModuli.StandardBasisFlatness
import PaperLib.Analysis.SeveralComplexVariablesDbar.RegularLocus
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.Length

/-!
# Convergent Complex Analytic Germs of Plane Curve Singularities

Convergent complex analytic germ theory on $\mathbb{C}\{x, y\} =
\mathrm{TauCeti.analyticGerms}\,\mathbb{C}\,(0 : \mathrm{Fin}\,2 \to \mathbb{C})$ for plane
curve singularities: coordinate partial derivations, polynomial embedding, convergent analytic
Milnor/Tjurina algebras and local intersection multiplicities with unit invariance, formal Taylor
series expansion, and exact comparison isomorphisms across $\mathbb{C}[x, y]_{(x, y)}$,
$\mathbb{C}\{x, y\}$, and $\mathbb{C}\llbracket x, y \rrbracket$.

## Main declarations

* `analyticGermPDeriv`, `analyticGermPDeriv_comm`, `ofMvPolynomial`,
  `analyticGermPDeriv_ofMvPolynomial`: partial derivations and polynomial embedding.
* `analyticMilnorNumber`, `analyticTjurinaNumber`, `analyticInterMult`,
  `milnorNumber_eq_length_quotient`, `tjurinaNumber_eq_length_quotient`, `tjurinaIdeal_unit_mul`,
  `analyticTjurinaNumber_unit_mul`, `analyticInterMult_unit_mul_left`,
  `analyticInterMult_unit_mul_right`: convergent analytic singularity invariants.
* `taylorMvPowerSeries`, `taylorMvPowerSeries_ofMvPolynomial`,
  `taylorMvPowerSeries_pderiv`, `analyticGermModMaxPowEquivPoly`,
  `analyticGermModMaxPowEquivPowerSeries`, `localizationModMaxPowEquivPoly`,
  `analyticGermQuotientEquivPowerSeries`, `analyticMilnorNumber_eq_mvPowerSeries`,
  `analyticTjurinaNumber_eq_mvPowerSeries`, `analyticInterMult_eq_mvPowerSeries`,
  `localizationToAnalyticGerm`, `localizationQuotientEquivAnalyticGerm`,
  `length_localization_quotient_eq_analyticGerm`,
  `length_localization_tjurinaIdeal_eq_analyticTjurinaNumber`,
  `length_localization_span_pair_eq_analyticInterMult`: Taylor series and comparison.

## Source correspondence
Corresponds to Section 2 local analytic invariants $\mu_p, \tau_p$ in `\mathbb{C}\{x, y\}` and
Milnor/Tjurina length identities of `arXiv:2412.08436` (`source.tex`, lines 151--172).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_08436

open Filter Finset Function Topology
open TauCeti (analyticGerms coe_mem_analyticGerms mem_analyticGerms_iff)
open TauCeti.analyticGerms
open scoped MvPowerSeries

local notation "𝒪₂" => analyticGerms ℂ (0 : Fin 2 → ℂ)
local notation "𝔪₂" => IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))
local notation "𝔪_p" => MvPolynomial.idealOfVars (Fin 2) ℂ
local notation "𝒪_alg" => Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℂ)
local notation "𝔪_alg" =>
  IsLocalRing.maximalIdeal (Localization.AtPrime (MvPolynomial.idealOfVars (Fin 2) ℂ))
local notation "𝔪_ps" => IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℂ)

/-! ### 1. Partial derivations, polynomial embedding, and convergent singularity invariants -/

section PartialDerivations

/-- Directional Fréchet derivative along `Pi.single i 1` preserves analyticity. -/
theorem analyticAt_fderiv_single (i : Fin 2) {f : (Fin 2 → ℂ) → ℂ} {a : Fin 2 → ℂ}
    (hf : AnalyticAt ℂ f a) : AnalyticAt ℂ (fun z ↦ fderiv ℂ f z (Pi.single i 1)) a := by
  let ev : ((Fin 2 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))
  exact (ev.analyticAt _).comp hf.fderiv

/-- Eventually equal functions at `0` have eventually equal directional derivatives. -/
theorem eventuallyEq_fderiv_single (i : Fin 2) {f g : (Fin 2 → ℂ) → ℂ}
    (h : f =ᶠ[𝓝 (0 : Fin 2 → ℂ)] g) :
    ((fun z ↦ fderiv ℂ f z (Pi.single i 1) : (Fin 2 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) =
      ((fun z ↦ fderiv ℂ g z (Pi.single i 1) : (Fin 2 → ℂ) → ℂ) : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) :=
  Germ.coe_eq.2 <| by
    filter_upwards [h.eventually_nhds] with z hz
    exact congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1))
      (Filter.EventuallyEq.fderiv_eq hz)

private noncomputable def pderivFun (i : Fin 2) (φ : 𝒪₂) : 𝒪₂ :=
  ⟨(φ : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ).liftOn
      (fun f ↦ ((fun z ↦ fderiv ℂ f z (Pi.single i 1) : (Fin 2 → ℂ) → ℂ) :
        Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ))
      (fun _ _ h ↦ eventuallyEq_fderiv_single i h), by
    obtain ⟨f, hf, hφ⟩ := mem_analyticGerms_iff.1 φ.2
    rw [← hφ]; exact coe_mem_analyticGerms.2 (analyticAt_fderiv_single i hf)⟩

private lemma pderivFun_ofAnalyticAt (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    pderivFun i (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv ℂ f z (Pi.single i 1)) (analyticAt_fderiv_single i hf) :=
  Subtype.ext (by dsimp only [pderivFun]; rw [coe_ofAnalyticAt, coe_ofAnalyticAt]; rfl)

/-- The `i`-th partial derivation $\partial / \partial z_i$ on $\mathbb{C}\{z_0, z_1\}$. -/
noncomputable def analyticGermPDeriv (i : Fin 2) : Derivation ℂ 𝒪₂ 𝒪₂ where
  toFun := pderivFun i
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, pderivFun_ofAnalyticAt, pderivFun_ofAnalyticAt, pderivFun_ofAnalyticAt,
      ← ofAnalyticAt_add]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    simp [fderiv_add hfz.differentiableAt hgz.differentiableAt]
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
    rw [← ofAnalyticAt_smul, pderivFun_ofAnalyticAt, pderivFun_ofAnalyticAt, ← ofAnalyticAt_smul]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt] with z hfz
    simp [fderiv_const_smul hfz.differentiableAt c]
  map_one_eq_zero' := by
    change pderivFun i (1 : 𝒪₂) = 0
    rw [← ofAnalyticAt_one, pderivFun_ofAnalyticAt, ← ofAnalyticAt_zero]
    refine ofAnalyticAt_congr (.of_forall fun z ↦ ?_)
    change fderiv ℂ (fun _ : Fin 2 → ℂ ↦ (1 : ℂ)) z (Pi.single i 1) = 0
    rw [fderiv_const_apply]; rfl
  leibniz' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    change pderivFun i (ofAnalyticAt f hf * ofAnalyticAt g hg) =
      ofAnalyticAt f hf • pderivFun i (ofAnalyticAt g hg) +
        ofAnalyticAt g hg • pderivFun i (ofAnalyticAt f hf)
    rw [← ofAnalyticAt_mul, pderivFun_ofAnalyticAt, pderivFun_ofAnalyticAt, pderivFun_ofAnalyticAt,
      smul_eq_mul, smul_eq_mul, ← ofAnalyticAt_mul, ← ofAnalyticAt_mul, ← ofAnalyticAt_add]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    simp [fderiv_mul hfz.differentiableAt hgz.differentiableAt]

/-- Definitional unfolding of `analyticGermPDeriv i φ` via `Filter.Germ.liftOn`. -/
theorem analyticGermPDeriv_apply (i : Fin 2) (φ : 𝒪₂) :
    ((analyticGermPDeriv i φ : 𝒪₂) : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ) =
      (φ : Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ).liftOn
        (fun f ↦ ((fun z ↦ fderiv ℂ f z (Pi.single i 1) : (Fin 2 → ℂ) → ℂ) :
          Germ (𝓝 (0 : Fin 2 → ℂ)) ℂ))
        (fun _ _ h ↦ eventuallyEq_fderiv_single i h) := by rfl

@[simp, grind =] theorem analyticGermPDeriv_ofAnalyticAt (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    analyticGermPDeriv i (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv ℂ f z (Pi.single i 1)) (analyticAt_fderiv_single i hf) :=
  pderivFun_ofAnalyticAt i f hf

@[simp, grind =] theorem eval_analyticGermPDeriv (i : Fin 2) (φ : 𝒪₂) :
    eval 0 (analyticGermPDeriv i φ) = germFDeriv 0 φ (Pi.single i 1) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [analyticGermPDeriv_ofAnalyticAt, eval_ofAnalyticAt, germFDeriv_ofAnalyticAt]

@[simp, grind =] theorem analyticGermPDeriv_coordGerm (i : Fin 2)
    (ℓ : StrongDual ℂ (Fin 2 → ℂ)) :
    analyticGermPDeriv i (coordGerm (0 : Fin 2 → ℂ) ℓ) =
      algebraMap ℂ 𝒪₂ (ℓ (Pi.single i 1)) := by
  rw [coordGerm_def, analyticGermPDeriv_ofAnalyticAt, analyticGerms.algebraMap_apply]
  refine ofAnalyticAt_congr (.of_forall fun z ↦ ?_)
  have hd : HasFDerivAt (fun w : Fin 2 → ℂ ↦ ℓ (w - 0)) ℓ z := by
    simpa [Function.comp_def] using ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const 0)
  change fderiv ℂ (fun w : Fin 2 → ℂ ↦ ℓ (w - 0)) z (Pi.single i 1) = ℓ (Pi.single i 1)
  rw [hd.fderiv]

/-- **Schwarz symmetry**: partial derivations on $\mathbb{C}\{x, y\}$ commute. -/
theorem analyticGermPDeriv_comm (i j : Fin 2) (φ : 𝒪₂) :
    analyticGermPDeriv i (analyticGermPDeriv j φ) =
      analyticGermPDeriv j (analyticGermPDeriv i φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [analyticGermPDeriv_ofAnalyticAt, analyticGermPDeriv_ofAnalyticAt,
    analyticGermPDeriv_ofAnalyticAt, analyticGermPDeriv_ofAnalyticAt]
  refine ofAnalyticAt_congr ?_
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have hdiff : ∀ᶠ y in 𝓝 z, HasFDerivAt f (fderiv ℂ f y) y := by
    filter_upwards [hfz.eventually_analyticAt] with y hfy using hfy.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) z) z :=
    hfz.fderiv.differentiableAt.hasFDerivAt
  have hcomp (k : Fin 2) : fderiv ℂ (fun w ↦ fderiv ℂ f w (Pi.single k 1)) z =
      (ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).comp (fderiv ℂ (fderiv ℂ f) z) := by
    let ev : ((Fin 2 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))
    exact (ev.hasFDerivAt.comp z h2).fderiv
  rw [hcomp j, hcomp i]
  exact second_derivative_symmetric_of_eventually hdiff h2 (Pi.single i 1) (Pi.single j 1)

/-- Canonical `ℂ`-algebra embedding `ℂ[X₀, X₁] →ₐ[ℂ] analyticGerms ℂ (0 : Fin 2 → ℂ)`. -/
noncomputable def ofMvPolynomial : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] 𝒪₂ :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    coordGerm (0 : Fin 2 → ℂ) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)

/-- Definitional unfolding of `ofMvPolynomial`. -/
theorem ofMvPolynomial_def :
    ofMvPolynomial = MvPolynomial.aeval (fun i : Fin 2 ↦
      coordGerm (0 : Fin 2 → ℂ) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)) :=
  by rfl

@[simp, grind =] theorem ofMvPolynomial_X (i : Fin 2) :
    ofMvPolynomial (MvPolynomial.X i) =
      coordGerm (0 : Fin 2 → ℂ) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i) :=
  by rw [ofMvPolynomial_def, MvPolynomial.aeval_X]

@[grind =] theorem ofMvPolynomial_C (c : ℂ) :
    ofMvPolynomial (MvPolynomial.C c) = algebraMap ℂ 𝒪₂ c := by
  rw [ofMvPolynomial_def, MvPolynomial.aeval_C]

/-- Polynomial evaluation `z ↦ MvPolynomial.eval z P` is complex-analytic at every point `z₀`. -/
theorem analyticAt_mvPolynomial_eval (P : MvPolynomial (Fin 2) ℂ) (z₀ : Fin 2 → ℂ) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.eval z P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    exact (hp.add hq).congr (.of_forall fun z ↦ (map_add (MvPolynomial.eval z) p q).symm)
  | mul_X p i hp =>
    have hxi : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z i) z₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt z₀
    exact (hp.mul hxi).congr (.of_forall fun z ↦ by simp [map_mul, MvPolynomial.eval_X])

/-- `ofMvPolynomial P` is represented by `z ↦ MvPolynomial.eval z P`. -/
theorem ofMvPolynomial_eq_ofAnalyticAt (P : MvPolynomial (Fin 2) ℂ) :
    ofMvPolynomial P =
      ofAnalyticAt (fun z ↦ MvPolynomial.eval z P) (analyticAt_mvPolynomial_eval P 0) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [ofMvPolynomial_C, analyticGerms.algebraMap_apply]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ (MvPolynomial.eval_C (a := c)).symm)
  | add p q hp hq =>
    rw [map_add, hp, hq, ← ofAnalyticAt_add]
    exact ofAnalyticAt_congr (.of_forall fun z ↦ (map_add (MvPolynomial.eval z) p q).symm)
  | mul_X p i hp =>
    rw [map_mul, hp, ofMvPolynomial_X, coordGerm_def, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp [map_mul, MvPolynomial.eval_X])

@[simp, grind =] theorem eval_ofMvPolynomial (P : MvPolynomial (Fin 2) ℂ) :
    eval 0 (ofMvPolynomial P) = MvPolynomial.eval 0 P := by
  rw [ofMvPolynomial_eq_ofAnalyticAt, eval_ofAnalyticAt]

/-- **Intertwining of partial derivations**: `analyticGermPDeriv i` intertwines `ofMvPolynomial`
with `MvPolynomial.pderiv i`. -/
@[simp, grind =] theorem analyticGermPDeriv_ofMvPolynomial (i : Fin 2)
    (P : MvPolynomial (Fin 2) ℂ) :
    analyticGermPDeriv i (ofMvPolynomial P) = ofMvPolynomial (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, ofMvPolynomial_X, analyticGermPDeriv_coordGerm,
      Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, ofMvPolynomial_X]
    have hproj :
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j) (Pi.single i (1 : ℂ)) =
          if i = j then 1 else 0 := by
      change (Pi.single i (1 : ℂ) : Fin 2 → ℂ) j = if i = j then 1 else 0
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hproj, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]

/-- The convergent analytic Milnor number $\mu(\varphi) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def analyticMilnorNumber (φ : 𝒪₂) : ℕ∞ :=
  RingTheory.milnorNumber analyticGermPDeriv φ

/-- Definitional unfolding of `analyticMilnorNumber`. -/
theorem analyticMilnorNumber_def (φ : 𝒪₂) :
    analyticMilnorNumber φ = RingTheory.milnorNumber analyticGermPDeriv φ := by rfl

/-- The convergent analytic Tjurina number $\tau(\varphi) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def analyticTjurinaNumber (φ : 𝒪₂) : ℕ∞ :=
  RingTheory.tjurinaNumber analyticGermPDeriv φ

/-- Definitional unfolding of `analyticTjurinaNumber`. -/
theorem analyticTjurinaNumber_def (φ : 𝒪₂) :
    analyticTjurinaNumber φ = RingTheory.tjurinaNumber analyticGermPDeriv φ := by rfl

/-- Convergent analytic local intersection multiplicity
$I_0(\varphi, \psi) = \mathrm{length}_{\mathbb{C}}(\mathbb{C}\{x, y\} / (\varphi, \psi))$. -/
noncomputable def analyticInterMult (φ ψ : 𝒪₂) : ℕ∞ :=
  Module.length ℂ (𝒪₂ ⧸ Ideal.span {φ, ψ})

/-- Definitional unfolding of `analyticInterMult`. -/
theorem analyticInterMult_def (φ ψ : 𝒪₂) :
    analyticInterMult φ ψ = Module.length ℂ (𝒪₂ ⧸ Ideal.span {φ, ψ}) := by rfl

/-- The analytic Tjurina number never exceeds the analytic Milnor number. -/
theorem analyticTjurinaNumber_le_analyticMilnorNumber (φ : 𝒪₂) :
    analyticTjurinaNumber φ ≤ analyticMilnorNumber φ :=
  RingTheory.tjurinaNumber_le_milnorNumber analyticGermPDeriv φ

/-- The Milnor number `RingTheory.milnorNumber D f` equals the `k`-module length of the quotient
`A ⧸ RingTheory.jacobianIdeal D f`. -/
theorem milnorNumber_eq_length_quotient {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : σ → Derivation k A A) (f : A) :
    RingTheory.milnorNumber D f = Module.length k (A ⧸ RingTheory.jacobianIdeal D f) := by
  rw [RingTheory.milnorNumber_def]
  exact ((Ideal.quotientEquivAlgOfEq k (RingTheory.ker_mkMilnor D f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (RingTheory.mkMilnor_surjective D f))).toLinearEquiv
      |>.length_eq.symm

/-- The Tjurina number `RingTheory.tjurinaNumber D f` equals the `k`-module length of the quotient
`A ⧸ RingTheory.tjurinaIdeal D f`. -/
theorem tjurinaNumber_eq_length_quotient {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : σ → Derivation k A A) (f : A) :
    RingTheory.tjurinaNumber D f = Module.length k (A ⧸ RingTheory.tjurinaIdeal D f) := by
  rw [RingTheory.tjurinaNumber_def]
  exact ((Ideal.quotientEquivAlgOfEq k (RingTheory.ker_mkTjurina D f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (RingTheory.mkTjurina_surjective D f))).toLinearEquiv
      |>.length_eq.symm

/-- **Unit invariance of the Tjurina ideal**: multiplying a germ by a unit preserves
$(\varphi) + J(\varphi)$. -/
theorem tjurinaIdeal_unit_mul {u φ : 𝒪₂} (hu : IsUnit u) :
    RingTheory.tjurinaIdeal analyticGermPDeriv (u * φ) =
      RingTheory.tjurinaIdeal analyticGermPDeriv φ := by
  obtain ⟨u₀, rfl⟩ := hu
  have hφ_mem : φ ∈ RingTheory.tjurinaIdeal analyticGermPDeriv (↑u₀ * φ) := by
    have hmul := Ideal.mul_mem_left (RingTheory.tjurinaIdeal analyticGermPDeriv (↑u₀ * φ))
      (↑u₀⁻¹ : 𝒪₂) (RingTheory.self_mem_tjurinaIdeal analyticGermPDeriv (↑u₀ * φ))
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul
  refine le_antisymm (RingTheory.tjurinaIdeal_le_iff.mpr ⟨?_, fun i ↦ ?_⟩)
    (RingTheory.tjurinaIdeal_le_iff.mpr ⟨hφ_mem, fun i ↦ ?_⟩)
  · exact Ideal.mul_mem_left _ _ (RingTheory.self_mem_tjurinaIdeal _ _)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ _ i))
      (Ideal.mul_mem_right _ _ (RingTheory.self_mem_tjurinaIdeal _ _))
  · have hmem : analyticGermPDeriv i (↑u₀ * φ) - analyticGermPDeriv i ↑u₀ * φ ∈
        RingTheory.tjurinaIdeal analyticGermPDeriv (↑u₀ * φ) :=
      sub_mem (RingTheory.derivation_mem_tjurinaIdeal _ _ i) (Ideal.mul_mem_left _ _ hφ_mem)
    have hmul := Ideal.mul_mem_left _ (↑u₀⁻¹ : 𝒪₂) hmem
    have heq : (↑u₀⁻¹ : 𝒪₂) * (analyticGermPDeriv i (↑u₀ * φ) - analyticGermPDeriv i ↑u₀ * φ) =
        analyticGermPDeriv i φ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm φ, add_sub_cancel_right,
        ← mul_assoc, Units.inv_mul, one_mul]
    rwa [heq] at hmul

/-- **Unit invariance of the Tjurina number**: $\tau(u \varphi) = \tau(\varphi)$ for a unit $u$. -/
theorem analyticTjurinaNumber_unit_mul {u φ : 𝒪₂} (hu : IsUnit u) :
    analyticTjurinaNumber (u * φ) = analyticTjurinaNumber φ := by
  rw [analyticTjurinaNumber_def, analyticTjurinaNumber_def, tjurinaNumber_eq_length_quotient,
    tjurinaNumber_eq_length_quotient]
  exact (Ideal.quotientEquivAlgOfEq ℂ (tjurinaIdeal_unit_mul hu)).toLinearEquiv.length_eq

private lemma span_pair_unit_mul_left {R : Type*} [CommRing R] {u x y : R} (hu : IsUnit u) :
    Ideal.span ({u * x, y} : Set R) = Ideal.span ({x, y} : Set R) := by
  obtain ⟨u₀, rfl⟩ := hu
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
  · rintro z (hz | hz)
    · rw [hz]
      have h : x = ↑u₀⁻¹ * (↑u₀ * x) := by simp [← mul_assoc]
      rw [h]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hz]; exact Ideal.subset_span (by simp)

/-- Symmetry of convergent analytic local intersection multiplicity. -/
theorem analyticInterMult_comm (φ ψ : 𝒪₂) : analyticInterMult φ ψ = analyticInterMult ψ φ := by
  rw [analyticInterMult_def, analyticInterMult_def, Set.pair_comm]

/-- Left unit invariance: $I_0(u \varphi, \psi) = I_0(\varphi, \psi)$ for a unit $u$. -/
theorem analyticInterMult_unit_mul_left {u φ ψ : 𝒪₂} (hu : IsUnit u) :
    analyticInterMult (u * φ) ψ = analyticInterMult φ ψ := by
  rw [analyticInterMult_def, analyticInterMult_def]
  exact (Ideal.quotientEquivAlgOfEq ℂ (span_pair_unit_mul_left hu)).toLinearEquiv.length_eq

/-- Right unit invariance: $I_0(\varphi, u \psi) = I_0(\varphi, \psi)$ for a unit $u$. -/
theorem analyticInterMult_unit_mul_right {u φ ψ : 𝒪₂} (hu : IsUnit u) :
    analyticInterMult φ (u * ψ) = analyticInterMult φ ψ := by
  rw [analyticInterMult_comm, analyticInterMult_unit_mul_left hu, analyticInterMult_comm]

end PartialDerivations

/-! ### 2. Formal Taylor series homomorphism and algebraic--analytic--formal comparison -/

section TaylorAndComparison

private lemma iterate_derivation_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (x y : A) : D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply, map_add, ih]

private lemma iterate_derivation_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (r : R) (x : A) : D^[n] (r • x) = r • D^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, D.map_smul, ih]

private lemma iterate_derivation_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) : D^[n] (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, map_zero]

private lemma iterate_derivation_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (s : Finset ι) (f : ι → A) :
    D^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, D^[n] (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_derivation_add, ih]

private lemma iterate_derivation_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (n : ℕ) (x y : A) :
    D^[n] (x * y) = ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : R) • (D^[p.1] x * D^[p.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, map_sum]
    have hstep :
        ∑ p ∈ Finset.antidiagonal n, D ((n.choose p.1 : R) • (D^[p.1] x * D^[p.2] y)) =
          (∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : R) • (D^[p.1 + 1] x * D^[p.2] y)) +
            (∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : R) • (D^[p.1] x * D^[p.2 + 1] y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [D.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add,
        ← iterate_succ_apply' D p.1 x, ← iterate_succ_apply' D p.2 y, mul_comm (D^[p.1] x),
        mul_comm (D^[p.2] y), add_comm]
    rw [hstep,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (n.choose a : R) •
        (D^[a + 1] x * D^[b] y)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (n.choose a : R) •
        (D^[a] x * D^[b + 1] y)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ ((n + 1).choose a : R) •
        (D^[a] x * D^[b] y))]
    have hs1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : R) • (D^[k + 1] x * D^[n - k] y) =
        (∑ k ∈ Finset.range n, (n.choose k : R) • (D^[k + 1] x * D^[n - k] y)) +
          (1 : R) • (D^[n + 1] x * D^[0] y) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one]
    have hs2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : R) • (D^[k] x * D^[n - k + 1] y) =
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : R) • (D^[k + 1] x * D^[n - k] y)) +
          (1 : R) • (D^[0] x * D^[n + 1] y) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one]
      refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk' : k < n := Finset.mem_range.mp hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    have hs3 :
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) • (D^[k] x * D^[n + 1 - k] y) =
          (∑ k ∈ Finset.range n, (n.choose k : R) • (D^[k + 1] x * D^[n - k] y)) +
            (∑ k ∈ Finset.range n, (n.choose (k + 1) : R) • (D^[k + 1] x * D^[n - k] y)) +
            (1 : R) • (D^[0] x * D^[n + 1] y) + (1 : R) • (D^[n + 1] x * D^[0] y) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one,
        ← Finset.sum_add_distrib]
      have hmid :
          ∑ k ∈ Finset.range n,
              ((n + 1).choose (k + 1) : R) • (D^[k + 1] x * D^[n + 1 - (k + 1)] y) =
            ∑ k ∈ Finset.range n, ((n.choose k : R) • (D^[k + 1] x * D^[n - k] y) +
              (n.choose (k + 1) : R) • (D^[k + 1] x * D^[n - k] y)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add, add_smul]
      rw [hmid]
    calc (∑ k ∈ Finset.range (n + 1), (n.choose k : R) • (D^[k + 1] x * D^[n - k] y)) +
          ∑ k ∈ Finset.range (n + 1), (n.choose k : R) • (D^[k] x * D^[n - k + 1] y)
        = (∑ k ∈ Finset.range n, (n.choose k : R) • (D^[k + 1] x * D^[n - k] y)) +
            (1 : R) • (D^[n + 1] x * D^[0] y) +
            ((∑ k ∈ Finset.range n, (n.choose (k + 1) : R) • (D^[k + 1] x * D^[n - k] y)) +
              (1 : R) • (D^[0] x * D^[n + 1] y)) := by rw [hs1, hs2]
      _ = ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) • (D^[k] x * D^[n + 1 - k] y) := by
          rw [hs3]; abel

private lemma iterate_pderiv_comm_single (n : ℕ) (i j : Fin 2) (φ : 𝒪₂) :
    analyticGermPDeriv i ((analyticGermPDeriv j)^[n] φ) =
      (analyticGermPDeriv j)^[n] (analyticGermPDeriv i φ) :=
  Function.Commute.iterate_right (analyticGermPDeriv_comm i j) n φ

private lemma choose_div_factorial_complex {a b n : ℕ} (h : a + b = n) :
    ((n.factorial : ℂ)⁻¹ * (n.choose a : ℂ)) = (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ := by
  have h1 : n.choose a * a.factorial * b.factorial = n.factorial := by
    rw [← h]; simpa [mul_assoc, mul_comm, mul_left_comm, add_comm] using
      Nat.add_choose_mul_factorial_mul_factorial b a
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have ha : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero b)
  have h1c : (n.choose a : ℂ) * (a.factorial : ℂ) * (b.factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast h1
  field_simp [hn, ha, hb]; linear_combination h1c

private noncomputable def taylorCoeff (φ : 𝒪₂) (n : Fin 2 →₀ ℕ) : ℂ :=
  (((n 0).factorial * (n 1).factorial : ℕ) : ℂ)⁻¹ *
    eval 0 ((analyticGermPDeriv 0)^[n 0] ((analyticGermPDeriv 1)^[n 1] φ))

private lemma taylorCoeff_algebraMap (c : ℂ) (n : Fin 2 →₀ ℕ) :
    taylorCoeff (algebraMap ℂ 𝒪₂ c) n = if n = 0 then c else 0 := by
  rw [taylorCoeff]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn]
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hn (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, iterate_succ_apply, iterate_pderiv_comm_single, Derivation.map_algebraMap,
        iterate_derivation_zero, iterate_derivation_zero, map_zero, mul_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
      rw [hk, iterate_succ_apply, Derivation.map_algebraMap, iterate_derivation_zero,
        iterate_derivation_zero]; simp

/-- **Formal Taylor series homomorphism** $\mathbb{C}\{x, y\} \to_{\mathbb{C}}
\mathbb{C}\llbracket x, y \rrbracket$, sending $\varphi$ to the formal power series with
$(a, b)$-coefficient $(a!\,b!)^{-1} (\partial_x^a \partial_y^b \varphi)(0)$. -/
noncomputable def taylorMvPowerSeries : 𝒪₂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ where
  toFun φ := fun n ↦ taylorCoeff φ n
  map_one' := by
    ext n; change taylorCoeff (algebraMap ℂ 𝒪₂ 1) n = MvPowerSeries.coeff n 1
    rw [MvPowerSeries.coeff_one, taylorCoeff_algebraMap]
  map_mul' φ ψ := by
    classical
    ext n
    let fφ : MvPowerSeries (Fin 2) ℂ := fun m ↦ taylorCoeff φ m
    let fψ : MvPowerSeries (Fin 2) ℂ := fun m ↦ taylorCoeff ψ m
    change taylorCoeff (φ * ψ) n = MvPowerSeries.coeff n (fφ * fψ)
    rw [MvPowerSeries.coeff_mul, taylorCoeff,
      iterate_derivation_mul (R := ℂ) (analyticGermPDeriv 1) (n 1) φ ψ, iterate_derivation_sum]
    have hinner :
        ∑ q ∈ Finset.antidiagonal (n 1),
          (analyticGermPDeriv 0)^[n 0] (((n 1).choose q.1 : ℂ) •
            ((analyticGermPDeriv 1)^[q.1] φ * (analyticGermPDeriv 1)^[q.2] ψ)) =
        ∑ q ∈ Finset.antidiagonal (n 1), ∑ p ∈ Finset.antidiagonal (n 0),
          (((n 1).choose q.1 : ℂ) * ((n 0).choose p.1 : ℂ)) •
            ((analyticGermPDeriv 0)^[p.1] ((analyticGermPDeriv 1)^[q.1] φ) *
              (analyticGermPDeriv 0)^[p.2] ((analyticGermPDeriv 1)^[q.2] ψ)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [iterate_derivation_smul, iterate_derivation_mul (R := ℂ) (analyticGermPDeriv 0) (n 0),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul]
    rw [hinner, map_sum, Finset.mul_sum]
    have hterm :
        ∑ q ∈ Finset.antidiagonal (n 1),
          (((n 0).factorial * (n 1).factorial : ℕ) : ℂ)⁻¹ *
            eval 0 (∑ p ∈ Finset.antidiagonal (n 0),
              (((n 1).choose q.1 : ℂ) * ((n 0).choose p.1 : ℂ)) •
                ((analyticGermPDeriv 0)^[p.1] ((analyticGermPDeriv 1)^[q.1] φ) *
                  (analyticGermPDeriv 0)^[p.2] ((analyticGermPDeriv 1)^[q.2] ψ))) =
        ∑ q ∈ Finset.antidiagonal (n 1), ∑ p ∈ Finset.antidiagonal (n 0),
          ((((p.1).factorial * (q.1).factorial : ℕ) : ℂ)⁻¹ *
            eval 0 ((analyticGermPDeriv 0)^[p.1] ((analyticGermPDeriv 1)^[q.1] φ))) *
          ((((p.2).factorial * (q.2).factorial : ℕ) : ℂ)⁻¹ *
            eval 0 ((analyticGermPDeriv 0)^[p.2] ((analyticGermPDeriv 1)^[q.2] ψ))) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [map_smul, map_mul, smul_eq_mul]
      have hcp := choose_div_factorial_complex (Finset.mem_antidiagonal.mp hp)
      have hcq := choose_div_factorial_complex (Finset.mem_antidiagonal.mp hq)
      simp only [Nat.cast_mul, mul_inv]
      linear_combination
        (eval 0 ((analyticGermPDeriv 0)^[p.1] ((analyticGermPDeriv 1)^[q.1] φ)) *
          eval 0 ((analyticGermPDeriv 0)^[p.2] ((analyticGermPDeriv 1)^[q.2] ψ))) *
          (((n 1).factorial : ℂ)⁻¹ * ((n 1).choose q.1 : ℂ) * hcp +
            ((p.1).factorial : ℂ)⁻¹ * ((p.2).factorial : ℂ)⁻¹ * hcq)
    rw [hterm, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun qp : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (Finsupp.equivFunOnFinite.symm ![qp.2.1, qp.1.1],
         Finsupp.equivFunOnFinite.symm ![qp.2.2, qp.1.2]))
      (fun uv : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ ((uv.1 1, uv.2 1), (uv.1 0, uv.2 0)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨q1, q2⟩, ⟨p1, p2⟩⟩ hqp
      rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hqp
      rw [Finset.mem_antidiagonal]; ext i; fin_cases i <;> simp [hqp.1, hqp.2]
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      exact ⟨by simpa using DFunLike.congr_fun huv 1, by simpa using DFunLike.congr_fun huv 0⟩
    · rintro ⟨⟨q1, q2⟩, ⟨p1, p2⟩⟩ _; simp
    · rintro ⟨u, v⟩ _; ext i <;> fin_cases i <;> simp
    · rintro ⟨⟨q1, q2⟩, ⟨p1, p2⟩⟩ _
      change _ = taylorCoeff φ _ * taylorCoeff ψ _; simp [taylorCoeff]
  map_zero' := by
    ext n; change taylorCoeff 0 n = 0
    rw [taylorCoeff, iterate_derivation_zero, iterate_derivation_zero]; simp
  map_add' φ ψ := by
    ext n; change taylorCoeff (φ + ψ) n = taylorCoeff φ n + taylorCoeff ψ n
    rw [taylorCoeff, taylorCoeff, taylorCoeff, iterate_derivation_add, iterate_derivation_add,
      map_add, mul_add]
  commutes' c := by
    ext n; change taylorCoeff (algebraMap ℂ 𝒪₂ c) n = MvPowerSeries.coeff n (MvPowerSeries.C c)
    rw [MvPowerSeries.coeff_C, taylorCoeff_algebraMap]

@[simp, grind =] theorem coeff_taylorMvPowerSeries (φ : 𝒪₂) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (taylorMvPowerSeries φ) =
      (((n 0).factorial * (n 1).factorial : ℕ) : ℂ)⁻¹ *
        eval 0 ((analyticGermPDeriv 0)^[n 0] ((analyticGermPDeriv 1)^[n 1] φ)) := by rfl

@[simp, grind =] theorem constantCoeff_taylorMvPowerSeries (φ : 𝒪₂) :
    MvPowerSeries.constantCoeff (taylorMvPowerSeries φ) = eval 0 φ := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorMvPowerSeries]; simp

/-- Formal Taylor expansion commutes with partial derivations. -/
@[simp, grind =] theorem taylorMvPowerSeries_pderiv (i : Fin 2) (φ : 𝒪₂) :
    MvPowerSeries.pderiv i (taylorMvPowerSeries φ) =
      taylorMvPowerSeries (analyticGermPDeriv i φ) := by
  ext n
  rw [MvPowerSeries.coeff_pderiv, coeff_taylorMvPowerSeries, coeff_taylorMvPowerSeries]
  fin_cases i
  · set m : Fin 2 →₀ ℕ := n + Finsupp.single (0 : Fin 2) 1
    have h0 : m 0 = n 0 + 1 := by simp [m]
    have h1 : m 1 = n 1 := by simp [m]
    change (((m 0).factorial * (m 1).factorial : ℕ) : ℂ)⁻¹ *
        eval 0 ((analyticGermPDeriv 0)^[m 0] ((analyticGermPDeriv 1)^[m 1] φ)) *
        ((n 0 : ℂ) + 1) =
      (((n 0).factorial * (n 1).factorial : ℕ) : ℂ)⁻¹ *
        eval 0 ((analyticGermPDeriv 0)^[n 0]
          ((analyticGermPDeriv 1)^[n 1] (analyticGermPDeriv 0 φ)))
    rw [h0, h1, iterate_succ_apply, iterate_pderiv_comm_single]
    have hfac : ((n 0 + 1).factorial : ℂ) = ((n 0 : ℂ) + 1) * (n 0).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((n 0 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n 0)
    simp only [Nat.cast_mul, mul_inv, hfac]; field_simp [hne]
  · set m : Fin 2 →₀ ℕ := n + Finsupp.single (1 : Fin 2) 1
    have h0 : m 0 = n 0 := by simp [m]
    have h1 : m 1 = n 1 + 1 := by simp [m]
    change (((m 0).factorial * (m 1).factorial : ℕ) : ℂ)⁻¹ *
        eval 0 ((analyticGermPDeriv 0)^[m 0] ((analyticGermPDeriv 1)^[m 1] φ)) *
        ((n 1 : ℂ) + 1) =
      (((n 0).factorial * (n 1).factorial : ℕ) : ℂ)⁻¹ *
        eval 0 ((analyticGermPDeriv 0)^[n 0]
          ((analyticGermPDeriv 1)^[n 1] (analyticGermPDeriv 1 φ)))
    rw [h0, h1, iterate_succ_apply]
    have hfac : ((n 1 + 1).factorial : ℂ) = ((n 1 : ℂ) + 1) * (n 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((n 1 : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n 1)
    simp only [Nat.cast_mul, mul_inv, hfac]; field_simp [hne]

/-- Formal Taylor expansion of a polynomial germ recovers the polynomial in
$\mathbb{C}\llbracket x, y \rrbracket$. -/
@[simp, grind =] theorem taylorMvPowerSeries_ofMvPolynomial (P : MvPolynomial (Fin 2) ℂ) :
    taylorMvPowerSeries (ofMvPolynomial P) = (P : MvPowerSeries (Fin 2) ℂ) := by
  have hcomp : taylorMvPowerSeries.comp ofMvPolynomial =
      (MvPolynomial.coeToMvPowerSeries.algHom ℂ :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    ext n
    rw [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_X,
      MvPowerSeries.map_X, MvPowerSeries.coeff_X, coeff_taylorMvPowerSeries]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · by_cases hn : n = Finsupp.single (0 : Fin 2) 1
      · subst hn; simp
      · rw [ite_eq_right hn]
        rcases eq_or_ne (n 1) 0 with h1 | h1
        · rcases eq_or_ne (n 0) 0 with h0 | h0
          · simp [h0, h1]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
            have hk0 : k ≠ 0 := fun h ↦
              hn (Finsupp.ext fun j ↦ by fin_cases j <;> simp [hk, h, h1])
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp [h1, hk, hm, iterate_succ_apply]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
          simp [hk, iterate_succ_apply]
    · by_cases hn : n = Finsupp.single (1 : Fin 2) 1
      · subst hn; simp
      · rw [ite_eq_right hn]
        rcases eq_or_ne (n 0) 0 with h0 | h0
        · rcases eq_or_ne (n 1) 0 with h1 | h1
          · simp [h0, h1]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
            have hk0 : k ≠ 0 := fun h ↦
              hn (Finsupp.ext fun j ↦ by fin_cases j <;> simp [hk, h, h0])
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            simp [h0, hk, hm, iterate_succ_apply]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
          simp [hk, iterate_succ_apply, iterate_pderiv_comm_single]
  exact DFunLike.congr_fun hcomp P

private lemma maximalIdeal_analyticGerms_eq_span_ofMvPolynomial :
    𝔪₂ = (𝔪_p).map ofMvPolynomial.toRingHom := by
  rw [maximalIdeal_eq_span_coordGerm (Pi.basisFun ℂ (Fin 2)) (0 : Fin 2 → ℂ),
    MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 1; ext φ
  simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ofMvPolynomial_X]
  refine exists_congr fun i ↦ ?_
  have hclm : LinearMap.toContinuousLinearMap ((Pi.basisFun ℂ (Fin 2)).coord i) =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i := by ext v; simp
  rw [hclm]

private lemma map_maximalIdeal_taylorMvPowerSeries :
    (𝔪₂).map taylorMvPowerSeries.toRingHom = 𝔪_ps := by
  rw [maximalIdeal_analyticGerms_eq_span_ofMvPolynomial, Ideal.map_map,
    MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp,
    MvPowerSeries.maximalIdeal_eq_span_range_X ℂ (Fin 2)]
  congr 1; ext φ
  simp only [Set.mem_range, Function.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, taylorMvPowerSeries_ofMvPolynomial, MvPolynomial.coe_X]

private lemma exists_sub_ofMvPolynomial_mem_maximalIdeal_pow (N : ℕ) (φ : 𝒪₂) :
    ∃ P : MvPolynomial (Fin 2) ℂ, φ - ofMvPolynomial P ∈ 𝔪₂ ^ N := by
  induction N generalizing φ with
  | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top (R := 𝒪₂)]; trivial⟩
  | succ N ih =>
    set c := eval 0 φ
    obtain ⟨q, hq, -⟩ := exists_eq_sum_coordGerm_mul (Pi.basisFun ℂ (Fin 2))
      (show eval 0 (φ - algebraMap ℂ 𝒪₂ c) = 0 by simp [c])
    choose P hP using fun i ↦ ih (q i)
    refine ⟨MvPolynomial.C c + ∑ i : Fin 2, MvPolynomial.X i * P i, ?_⟩
    have hcoord (i : Fin 2) :
        coordGerm (0 : Fin 2 → ℂ)
            (LinearMap.toContinuousLinearMap ((Pi.basisFun ℂ (Fin 2)).coord i)) =
          ofMvPolynomial (MvPolynomial.X i) := by
      rw [ofMvPolynomial_X]; congr 1
    have hdiff : φ - ofMvPolynomial (MvPolynomial.C c + ∑ i : Fin 2, MvPolynomial.X i * P i) =
        ∑ i : Fin 2, ofMvPolynomial (MvPolynomial.X i) * (q i - ofMvPolynomial (P i)) := by
      rw [map_add, ofMvPolynomial_C, map_sum, sub_add_eq_sub_sub, hq]
      simp_rw [hcoord, map_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff, pow_succ']
    refine sum_mem fun i _ ↦ Ideal.mul_mem_mul ?_ (hP i)
    rw [mem_maximalIdeal_iff, eval_ofMvPolynomial, MvPolynomial.eval_X]; rfl

private noncomputable def truncTotalAlgHomComplex (N : ℕ) :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N :=
  (MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ N).restrictScalars ℂ

private lemma truncTotalAlgHomComplex_ker (N : ℕ) :
    RingHom.ker (truncTotalAlgHomComplex N).toRingHom = 𝔪_ps ^ N := by
  ext φ; rw [RingHom.mem_ker, TauCeti.Deformation.mem_pow_maximalIdeal_mvPowerSeries_iff]
  change Ideal.Quotient.mk (𝔪_p ^ N) (MvPowerSeries.truncTotal N φ) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall₂_congr fun d hd ↦ by rw [MvPowerSeries.coeff_truncTotal _ hd]

/-- Canonical `ℂ`-algebra isomorphism
$\mathbb{C}\{x, y\} / \mathfrak{m}^N \simeq_{\mathbb{C}} \mathbb{C}[x, y] / (x, y)^N$. -/
noncomputable def analyticGermModMaxPowEquivPoly (N : ℕ) :
    (𝒪₂ ⧸ 𝔪₂ ^ N) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N) := by
  let fwd : (𝒪₂ ⧸ 𝔪₂ ^ N) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N) :=
    Ideal.Quotient.liftₐ _ ((truncTotalAlgHomComplex N).comp taylorMvPowerSeries) fun φ hφ ↦ by
      change taylorMvPowerSeries φ ∈ RingHom.ker (truncTotalAlgHomComplex N).toRingHom
      rw [truncTotalAlgHomComplex_ker, ← map_maximalIdeal_taylorMvPowerSeries, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hφ
  let bwd : (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N) →ₐ[ℂ] (𝒪₂ ⧸ 𝔪₂ ^ N) :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp ofMvPolynomial) fun P hP ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        maximalIdeal_analyticGerms_eq_span_ofMvPolynomial, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hP
  have hcomp_left : fwd.comp bwd = AlgHom.id ℂ _ := AlgHom.ext fun x ↦ by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    change truncTotalAlgHomComplex N (taylorMvPowerSeries (ofMvPolynomial P)) =
      Ideal.Quotient.mk _ P
    rw [taylorMvPowerSeries_ofMvPolynomial]
    exact (MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ N).commutes P
  have hbwd_surj : Surjective bwd := fun y ↦ by
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP⟩ := exists_sub_ofMvPolynomial_mem_maximalIdeal_pow N φ
    refine ⟨Ideal.Quotient.mk _ P, ?_⟩
    change Ideal.Quotient.mk _ (ofMvPolynomial P) = Ideal.Quotient.mk _ φ
    rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]; exact hP
  refine AlgEquiv.ofAlgHom fwd bwd hcomp_left (AlgHom.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hbwd_surj y
  simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
    congrArg bwd (DFunLike.congr_fun hcomp_left x)

@[simp, grind =] theorem analyticGermModMaxPowEquivPoly_symm_mk (N : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) :
    (analyticGermModMaxPowEquivPoly N).symm (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (ofMvPolynomial P) := by rfl

@[simp, grind =] theorem analyticGermModMaxPowEquivPoly_mk_ofMvPolynomial (N : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) :
    analyticGermModMaxPowEquivPoly N (Ideal.Quotient.mk _ (ofMvPolynomial P)) =
      Ideal.Quotient.mk _ P := by
  rw [← analyticGermModMaxPowEquivPoly_symm_mk, AlgEquiv.apply_symm_apply]

private noncomputable def powerSeriesModMaxPowEquivPoly (N : ℕ) :
    (MvPowerSeries (Fin 2) ℂ ⧸ 𝔪_ps ^ N) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N) := by
  have hsurj : Surjective (truncTotalAlgHomComplex N) := fun x ↦ by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨(P : MvPowerSeries (Fin 2) ℂ), (MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ N).commutes P⟩
  exact (Ideal.quotientEquivAlgOfEq ℂ (truncTotalAlgHomComplex_ker N).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Canonical `ℂ`-algebra isomorphism
$\mathbb{C}\{x, y\} / \mathfrak{m}^N \simeq_{\mathbb{C}}
\mathbb{C}\llbracket x, y \rrbracket / \mathfrak{m}^N$. -/
noncomputable def analyticGermModMaxPowEquivPowerSeries (N : ℕ) :
    (𝒪₂ ⧸ 𝔪₂ ^ N) ≃ₐ[ℂ] (MvPowerSeries (Fin 2) ℂ ⧸ 𝔪_ps ^ N) :=
  (analyticGermModMaxPowEquivPoly N).trans (powerSeriesModMaxPowEquivPoly N).symm

@[simp, grind =] theorem analyticGermModMaxPowEquivPowerSeries_mk (N : ℕ) (φ : 𝒪₂) :
    analyticGermModMaxPowEquivPowerSeries N (Ideal.Quotient.mk _ φ) =
      Ideal.Quotient.mk _ (taylorMvPowerSeries φ) := by
  apply (powerSeriesModMaxPowEquivPoly N).injective
  rw [analyticGermModMaxPowEquivPowerSeries, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]; rfl

/-- Canonical `ℂ`-algebra isomorphism
$\mathbb{C}[x, y]_{(x, y)} / \mathfrak{m}^N \simeq_{\mathbb{C}} \mathbb{C}[x, y] / (x, y)^N$. -/
noncomputable def localizationModMaxPowEquivPoly (N : ℕ) :
    (𝒪_alg ⧸ 𝔪_alg ^ N) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p ^ N) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪_p 𝒪_alg N).symm.restrictScalars ℂ

@[simp, grind =] theorem localizationModMaxPowEquivPoly_symm_mk (N : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) :
    (localizationModMaxPowEquivPoly N).symm (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg P) := by rfl

@[grind =] theorem localizationModMaxPowEquivPoly_mk_algebraMap (N : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) :
    localizationModMaxPowEquivPoly N
        (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg P)) =
      Ideal.Quotient.mk _ P := by
  rw [← localizationModMaxPowEquivPoly_symm_mk, AlgEquiv.apply_symm_apply]

/-- Canonical `ℂ`-algebra homomorphism from $\mathbb{C}[x, y]_{(x, y)}$ to $\mathbb{C}\{x, y\}$. -/
noncomputable def localizationToAnalyticGerm : 𝒪_alg →ₐ[ℂ] 𝒪₂ :=
  IsLocalization.liftAlgHom (M := (𝔪_p).primeCompl) (f := ofMvPolynomial) fun u ↦ by
    rw [analyticGerms.isUnit_iff, eval_ofMvPolynomial]
    intro h0
    have hker : (u : MvPolynomial (Fin 2) ℂ) ∈
        RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℂ →+* ℂ) := by
      rw [RingHom.mem_ker]; simpa [MvPolynomial.eval_zero] using h0
    rw [MvPolynomial.ker_constantCoeff] at hker; exact u.2 hker

@[simp, grind =] theorem localizationToAnalyticGerm_algebraMap (P : MvPolynomial (Fin 2) ℂ) :
    localizationToAnalyticGerm (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg P) =
      ofMvPolynomial P := by
  change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg P) = ofMvPolynomial P
  exact IsLocalization.lift_eq _ P

private lemma map_maximalIdeal_localizationToAnalyticGerm :
    (𝔪_alg).map localizationToAnalyticGerm.toRingHom = 𝔪₂ := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_p 𝒪_alg, Ideal.map_map,
    maximalIdeal_analyticGerms_eq_span_ofMvPolynomial]
  congr 1; exact RingHom.ext localizationToAnalyticGerm_algebraMap

private noncomputable def localizationModMaxPowEquivAnalyticGerm (N : ℕ) :
    (𝒪_alg ⧸ 𝔪_alg ^ N) ≃ₐ[ℂ] (𝒪₂ ⧸ 𝔪₂ ^ N) :=
  (localizationModMaxPowEquivPoly N).trans (analyticGermModMaxPowEquivPoly N).symm

private lemma localizationModMaxPowEquivAnalyticGerm_mk (N : ℕ) (x : 𝒪_alg) :
    localizationModMaxPowEquivAnalyticGerm N (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (localizationToAnalyticGerm x) := by
  let g₁ : 𝒪_alg →ₐ[ℂ] (𝒪₂ ⧸ 𝔪₂ ^ N) :=
    (localizationModMaxPowEquivAnalyticGerm N).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ _)
  let g₂ : 𝒪_alg →ₐ[ℂ] (𝒪₂ ⧸ 𝔪₂ ^ N) := (Ideal.Quotient.mkₐ ℂ _).comp localizationToAnalyticGerm
  have hcomp : g₁.toRingHom.comp (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg) =
      g₂.toRingHom.comp (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg) :=
    RingHom.ext fun P ↦ by
      change localizationModMaxPowEquivAnalyticGerm N (Ideal.Quotient.mk _ (algebraMap _ _ P)) =
        Ideal.Quotient.mk _ (localizationToAnalyticGerm (algebraMap _ _ P))
      rw [localizationToAnalyticGerm_algebraMap, localizationModMaxPowEquivAnalyticGerm,
        AlgEquiv.trans_apply, localizationModMaxPowEquivPoly_mk_algebraMap,
        analyticGermModMaxPowEquivPoly_symm_mk]
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (𝔪_p).primeCompl hcomp) x

private noncomputable def quotientEquivOfModMaxPowEquiv
    {A B : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B)
    (hmax : (IsLocalRing.maximalIdeal A).map f.toRingHom = IsLocalRing.maximalIdeal B)
    {N : ℕ}
    (e : (A ⧸ IsLocalRing.maximalIdeal A ^ N) ≃ₐ[ℂ] (B ⧸ IsLocalRing.maximalIdeal B ^ N))
    (he : ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    {I : Ideal A} (hI : IsLocalRing.maximalIdeal A ^ N ≤ I) :
    (A ⧸ I) ≃ₐ[ℂ] (B ⧸ I.map f.toRingHom) := by
  have hIB : IsLocalRing.maximalIdeal B ^ N ≤ I.map f.toRingHom := by
    rw [← hmax, ← Ideal.map_pow]; exact Ideal.map_mono hI
  let fwd : (A ⧸ I) →ₐ[ℂ] (B ⧸ I.map f.toRingHom) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ ℂ (I.map f.toRingHom)).comp f) fun a ha ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha
  let bwd0 : (B ⧸ IsLocalRing.maximalIdeal B ^ N) →ₐ[ℂ] (A ⧸ I) :=
    (Ideal.Quotient.factorₐ ℂ hI).comp e.symm.toAlgHom
  have hbwd0_ker : ∀ b ∈ I.map f.toRingHom, bwd0 (Ideal.Quotient.mk _ b) = 0 := fun b hb ↦ by
    have hmap : (I.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ N))).map
        e.toRingHom = (I.map f.toRingHom).map
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ N)) := by
      rw [Ideal.map_map, Ideal.map_map]; congr 1; exact RingHom.ext he
    have hb' : Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ N) b ∈
        (I.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ N))).map e.toRingHom := by
      rw [hmap]; exact Ideal.mem_map_of_mem _ hb
    have hpre : e.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ N) b) ∈
        I.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ N)) := by
      have hm := Ideal.mem_map_of_mem e.symm.toRingHom hb'
      rw [Ideal.map_map] at hm
      have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun x ↦ e.symm_apply_apply x
      rwa [hid, Ideal.map_id] at hm
    have hle : I.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ N)) ≤
        RingHom.ker (Ideal.Quotient.factor hI) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha; change Ideal.Quotient.mk I a = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    exact hle hpre
  let bwd : (B ⧸ I.map f.toRingHom) →ₐ[ℂ] (A ⧸ I) :=
    Ideal.Quotient.liftₐ (I.map f.toRingHom)
      (bwd0.comp (Ideal.Quotient.mkₐ ℂ (IsLocalRing.maximalIdeal B ^ N)))
      (fun b hb ↦ hbwd0_ker b hb)
  refine AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun y ↦ ?_) (AlgHom.ext fun x ↦ ?_)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ b))
    have hfa : Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ N) (f a) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ N) b := by
      rw [← he a, ha, AlgEquiv.apply_symm_apply]
    change fwd (bwd0 (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ b
    change fwd (Ideal.Quotient.factorₐ ℂ hI (e.symm (Ideal.Quotient.mk _ b))) =
      Ideal.Quotient.mk _ b
    rw [← ha]
    change Ideal.Quotient.mk (I.map f.toRingHom) (f a) = Ideal.Quotient.mk (I.map f.toRingHom) b
    exact Ideal.Quotient.eq.mpr (hIB (Ideal.Quotient.eq.mp hfa))
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change bwd0 (Ideal.Quotient.mk _ (f a)) = Ideal.Quotient.mk I a
    change Ideal.Quotient.factorₐ ℂ hI (e.symm (Ideal.Quotient.mk _ (f a))) = Ideal.Quotient.mk I a
    rw [← he a, AlgEquiv.symm_apply_apply]; rfl

private lemma quotientEquivOfModMaxPowEquiv_mk
    {A B : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    [CommRing B] [IsLocalRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B)
    (hmax : (IsLocalRing.maximalIdeal A).map f.toRingHom = IsLocalRing.maximalIdeal B)
    {N : ℕ}
    (e : (A ⧸ IsLocalRing.maximalIdeal A ^ N) ≃ₐ[ℂ] (B ⧸ IsLocalRing.maximalIdeal B ^ N))
    (he : ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    {I : Ideal A} (hI : IsLocalRing.maximalIdeal A ^ N ≤ I) (a : A) :
    quotientEquivOfModMaxPowEquiv f hmax e he hI (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map f.toRingHom) (f a) := rfl

/-- **Finite-colength Analytic--Formal Comparison**: for any ideal $I \subseteq \mathbb{C}\{x, y\}$
containing $\mathfrak{m}^N$, formal Taylor expansion induces
$\mathbb{C}\{x, y\} / I \simeq_{\mathbb{C}} \mathbb{C}\llbracket x, y \rrbracket /
I\,\mathbb{C}\llbracket x, y \rrbracket$. -/
noncomputable def analyticGermQuotientEquivPowerSeries {I : Ideal 𝒪₂} {N : ℕ} (hI : 𝔪₂ ^ N ≤ I) :
    (𝒪₂ ⧸ I) ≃ₐ[ℂ] (MvPowerSeries (Fin 2) ℂ ⧸ I.map taylorMvPowerSeries.toRingHom) :=
  quotientEquivOfModMaxPowEquiv taylorMvPowerSeries map_maximalIdeal_taylorMvPowerSeries
    (analyticGermModMaxPowEquivPowerSeries N) (analyticGermModMaxPowEquivPowerSeries_mk N) hI

@[grind =] theorem analyticGermQuotientEquivPowerSeries_mk {I : Ideal 𝒪₂} {N : ℕ}
    (hI : 𝔪₂ ^ N ≤ I) (φ : 𝒪₂) :
    analyticGermQuotientEquivPowerSeries hI (Ideal.Quotient.mk I φ) =
      Ideal.Quotient.mk (I.map taylorMvPowerSeries.toRingHom) (taylorMvPowerSeries φ) := by
  exact quotientEquivOfModMaxPowEquiv_mk taylorMvPowerSeries map_maximalIdeal_taylorMvPowerSeries
    (analyticGermModMaxPowEquivPowerSeries N) (analyticGermModMaxPowEquivPowerSeries_mk N) hI φ

private lemma length_quotient_lt_top_iff_exists_maxPow_le
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra ℂ A]
    [Module.Finite ℂ (IsLocalRing.ResidueField A)] (I : Ideal A) :
    Module.length ℂ (A ⧸ I) < ⊤ ↔ ∃ N ≥ 1, IsLocalRing.maximalIdeal A ^ N ≤ I := by
  have : IsLocalHom (algebraMap ℂ A) := ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, map_zero] at ha; exact not_isUnit_zero ha⟩
  have hlen := IsLocalRing.length_restrictScalars ℂ A (A ⧸ I)
  have hres_eq : Module.length (IsLocalRing.ResidueField ℂ) (IsLocalRing.ResidueField A) =
      Module.length ℂ (IsLocalRing.ResidueField A) :=
    (Module.length_eq_of_surjective (IsLocalRing.residue_surjective (R := ℂ))).symm
  have hres_pos : 0 < Module.length ℂ (IsLocalRing.ResidueField A) := Module.length_pos
  have hres_top : Module.length ℂ (IsLocalRing.ResidueField A) < ⊤ := by
    rw [lt_top_iff_ne_top, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
    exact ⟨inferInstance, inferInstance⟩
  have hA_iff : Module.length ℂ (A ⧸ I) < ⊤ ↔ Module.length A (A ⧸ I) < ⊤ := by
    rw [hlen, hres_eq]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_top_iff_ne_top.mpr (WithTop.mul_ne_top hlt.ne hres_top.ne)⟩
    by_contra htop
    rw [not_lt_top_iff] at htop; rw [htop, ENat.top_mul hres_pos.ne'] at hlt
    exact lt_irrefl ⊤ hlt
  rw [hA_iff]
  refine ⟨fun hlt ↦ ?_, fun ⟨N, _, hN⟩ ↦ lt_of_le_of_lt (TauCeti.length_quotient_anti hN)
    (Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow N)).lt_top⟩
  have : IsArtinian A (A ⧸ I) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlt.ne)).2
  let W : ℕ →o (Submodule A (A ⧸ I))ᵒᵈ :=
    ⟨fun r ↦ OrderDual.toDual (Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ (r + 1))),
      fun _ _ hab ↦ Submodule.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_right hab 1))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes W
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
  have heq : Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) ≤
      IsLocalRing.maximalIdeal A • Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) := by
    have hmap : Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ (n + 1)) =
        Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ (n + 2)) := hn (n + 1) (Nat.le_succ n)
    intro y hy; rw [hmap] at hy; obtain ⟨x, hx, rfl⟩ := hy; rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun _ _ hu hv ↦ by
      rw [map_add]; exact add_mem hu hv)
    have hsmul : I.mkQ (a * b) = a • I.mkQ b := by rw [← smul_eq_mul, LinearMap.map_smul]
    rw [hsmul]; exact Submodule.smul_mem_smul ha ⟨b, hb, rfl⟩
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) _
    (IsNoetherian.noetherian _) heq
    (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal A))
  intro x hx
  have hx0 : I.mkQ x = 0 := by rw [← Submodule.mem_bot (R := A), ← hbot]; exact ⟨x, hx, rfl⟩
  exact (Submodule.ker_mkQ I) ▸ LinearMap.mem_ker.mpr hx0

private lemma length_quotient_eq_of_mod_maxPow_equiv
    {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra ℂ A]
    [Module.Finite ℂ (IsLocalRing.ResidueField A)]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℂ B]
    [Module.Finite ℂ (IsLocalRing.ResidueField B)]
    (f : A →ₐ[ℂ] B)
    (hmax : (IsLocalRing.maximalIdeal A).map f.toRingHom = IsLocalRing.maximalIdeal B)
    (hequiv : ∀ N : ℕ, ∃ e : (A ⧸ IsLocalRing.maximalIdeal A ^ N) ≃ₐ[ℂ]
        (B ⧸ IsLocalRing.maximalIdeal B ^ N),
      ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    (I : Ideal A) :
    Module.length ℂ (A ⧸ I) = Module.length ℂ (B ⧸ I.map f.toRingHom) := by
  by_cases hfin : ∃ N, IsLocalRing.maximalIdeal A ^ N ≤ I
  · obtain ⟨N, hN⟩ := hfin; obtain ⟨e, he⟩ := hequiv N
    exact (quotientEquivOfModMaxPowEquiv f hmax e he hN).toLinearEquiv.length_eq
  · have hAtop : Module.length ℂ (A ⧸ I) = ⊤ := by
      rw [← not_lt_top_iff, length_quotient_lt_top_iff_exists_maxPow_le]
      rintro ⟨N, -, hN⟩; exact hfin ⟨N, hN⟩
    have hBtop : Module.length ℂ (B ⧸ I.map f.toRingHom) = ⊤ := by
      rw [← not_lt_top_iff, length_quotient_lt_top_iff_exists_maxPow_le]
      rintro ⟨N, -, hNB⟩; apply hfin; refine ⟨N, ?_⟩
      let K : Ideal A := I ⊔ IsLocalRing.maximalIdeal A ^ (N + 1)
      have hK : IsLocalRing.maximalIdeal A ^ (N + 1) ≤ K := le_sup_right
      obtain ⟨e, he⟩ := hequiv (N + 1)
      let eK := quotientEquivOfModMaxPowEquiv f hmax e he hK
      have hsub : IsLocalRing.maximalIdeal A ^ N ≤ K := fun a ha ↦ by
        have hfa : f a ∈ K.map f.toRingHom := by
          have hmemB : f a ∈ IsLocalRing.maximalIdeal B ^ N := by
            rw [← hmax, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
          exact (Ideal.map_mono le_sup_left) (hNB hmemB)
        have h0 : eK (Ideal.Quotient.mk K a) = 0 := by
          rw [quotientEquivOfModMaxPowEquiv_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hfa
        exact Ideal.Quotient.eq_zero_iff_mem.mp (eK.injective (h0.trans (map_zero eK).symm))
      have hnak : Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ N) ≤
          IsLocalRing.maximalIdeal A • Submodule.map I.mkQ (IsLocalRing.maximalIdeal A ^ N) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsub hx)
        have hu0 : I.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hu
        rw [map_add, hu0, zero_add]; rw [pow_succ'] at hv
        refine Submodule.mul_induction_on hv (fun a ha b hb ↦ ?_) (fun _ _ h1 h2 ↦ by
          rw [map_add]; exact add_mem h1 h2)
        have hsmul : I.mkQ (a * b) = a • I.mkQ b := by rw [← smul_eq_mul, LinearMap.map_smul]
        rw [hsmul]; exact Submodule.smul_mem_smul ha ⟨b, hb, rfl⟩
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) _
        (IsNoetherian.noetherian _) hnak
        (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal A))
      intro x hx
      have hx0 : I.mkQ x = 0 := by rw [← Submodule.mem_bot (R := A), ← hbot]; exact ⟨x, hx, rfl⟩
      exact (Submodule.ker_mkQ I) ▸ LinearMap.mem_ker.mpr hx0
    rw [hAtop, hBtop]

private lemma moduleFinite_residueField_analyticGerms :
    Module.Finite ℂ (IsLocalRing.ResidueField 𝒪₂) :=
  Module.Finite.equiv (residueFieldAlgEquiv (𝕜 := ℂ) (0 : Fin 2 → ℂ)).symm.toLinearEquiv

private lemma moduleFinite_residueField_localization :
    Module.Finite ℂ (IsLocalRing.ResidueField 𝒪_alg) := by
  let e1 := (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪_p 𝒪_alg).restrictScalars ℂ
  let ev0 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (0 : Fin 2 → ℂ)
  have hker : RingHom.ker ev0.toRingHom = 𝔪_p := by
    rw [← MvPolynomial.ker_constantCoeff (σ := Fin 2) (R := ℂ)]
    congr 1; exact RingHom.ext fun P ↦ by simp [ev0, MvPolynomial.eval_zero]
  have hsurj : Surjective ev0 := fun c ↦ ⟨MvPolynomial.C c, by simp [ev0]⟩
  let e2 : (MvPolynomial (Fin 2) ℂ ⧸ 𝔪_p) ≃ₐ[ℂ] ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  exact Module.Finite.equiv (e2.symm.trans e1).toLinearEquiv

/-- For every ideal $I \subseteq \mathbb{C}\{x, y\}$,
$\mathrm{length}_{\mathbb{C}}(\mathbb{C}\{x, y\} / I) =
\mathrm{length}_{\mathbb{C}}(\mathbb{C}\llbracket x, y \rrbracket /
I\,\mathbb{C}\llbracket x, y \rrbracket)$. -/
theorem length_quotient_eq_taylorMvPowerSeries (I : Ideal 𝒪₂) :
    Module.length ℂ (𝒪₂ ⧸ I) =
      Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸ I.map taylorMvPowerSeries.toRingHom) := by
  have : IsNoetherianRing 𝒪₂ := Complex.isNoetherianRing_analyticGerms_complex 2 0
  have : Module.Finite ℂ (IsLocalRing.ResidueField 𝒪₂) := moduleFinite_residueField_analyticGerms
  exact length_quotient_eq_of_mod_maxPow_equiv taylorMvPowerSeries
    map_maximalIdeal_taylorMvPowerSeries
    (fun N ↦ ⟨analyticGermModMaxPowEquivPowerSeries N,
      analyticGermModMaxPowEquivPowerSeries_mk N⟩) I

/-- **Analytic--Formal Milnor Number Comparison**: $\mu_{\mathrm{an}}(\varphi) =
\mu_{\mathrm{formal}}(\widehat{\varphi})$. -/
theorem analyticMilnorNumber_eq_mvPowerSeries (φ : 𝒪₂) :
    analyticMilnorNumber φ = MvPowerSeries.milnorNumber (taylorMvPowerSeries φ) := by
  have hR : MvPowerSeries.milnorNumber (taylorMvPowerSeries φ) =
      Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        MvPowerSeries.jacobianIdeal (taylorMvPowerSeries φ)) :=
    milnorNumber_eq_length_quotient (MvPowerSeries.pderiv (R := ℂ)) (taylorMvPowerSeries φ)
  rw [analyticMilnorNumber_def, milnorNumber_eq_length_quotient, hR,
    length_quotient_eq_taylorMvPowerSeries]
  have hJ_ps : MvPowerSeries.jacobianIdeal (taylorMvPowerSeries φ) =
      Ideal.span (Set.range fun i : Fin 2 ↦ MvPowerSeries.pderiv i (taylorMvPowerSeries φ)) :=
    RingTheory.jacobianIdeal_def (MvPowerSeries.pderiv (R := ℂ)) (taylorMvPowerSeries φ)
  have hJ : (RingTheory.jacobianIdeal analyticGermPDeriv φ).map taylorMvPowerSeries.toRingHom =
      MvPowerSeries.jacobianIdeal (taylorMvPowerSeries φ) := by
    rw [RingTheory.jacobianIdeal_def, hJ_ps, Ideal.map_span, ← Set.range_comp]
    congr 1; ext ψ
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      taylorMvPowerSeries_pderiv]
  rw [hJ]

/-- **Analytic--Formal Tjurina Number Comparison**: $\tau_{\mathrm{an}}(\varphi) =
\tau_{\mathrm{formal}}(\widehat{\varphi})$. -/
theorem analyticTjurinaNumber_eq_mvPowerSeries (φ : 𝒪₂) :
    analyticTjurinaNumber φ = MvPowerSeries.tjurinaNumber (taylorMvPowerSeries φ) := by
  have hR : MvPowerSeries.tjurinaNumber (taylorMvPowerSeries φ) =
      Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        MvPowerSeries.tjurinaIdeal (taylorMvPowerSeries φ)) :=
    tjurinaNumber_eq_length_quotient (MvPowerSeries.pderiv (R := ℂ)) (taylorMvPowerSeries φ)
  rw [analyticTjurinaNumber_def, tjurinaNumber_eq_length_quotient, hR,
    length_quotient_eq_taylorMvPowerSeries]
  have hT_ps : MvPowerSeries.tjurinaIdeal (taylorMvPowerSeries φ) =
      Ideal.span {taylorMvPowerSeries φ} ⊔
        RingTheory.jacobianIdeal (MvPowerSeries.pderiv (R := ℂ)) (taylorMvPowerSeries φ) :=
    RingTheory.tjurinaIdeal_def (MvPowerSeries.pderiv (R := ℂ)) (taylorMvPowerSeries φ)
  have hT : (RingTheory.tjurinaIdeal analyticGermPDeriv φ).map taylorMvPowerSeries.toRingHom =
      MvPowerSeries.tjurinaIdeal (taylorMvPowerSeries φ) := by
    rw [RingTheory.tjurinaIdeal_def, hT_ps, Ideal.map_sup, Ideal.map_span,
      Set.image_singleton, RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def,
      Ideal.map_span, ← Set.range_comp]
    congr 2; ext ψ
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      taylorMvPowerSeries_pderiv]
  rw [hT]

/-- **Analytic--Formal Intersection Multiplicity Comparison**: $I_0(\varphi, \psi) =
\mathrm{length}_{\mathbb{C}}(\mathbb{C}\llbracket x, y \rrbracket /
(\widehat{\varphi}, \widehat{\psi}))$. -/
theorem analyticInterMult_eq_mvPowerSeries (φ ψ : 𝒪₂) :
    analyticInterMult φ ψ =
      Module.length ℂ (MvPowerSeries (Fin 2) ℂ ⧸
        Ideal.span {taylorMvPowerSeries φ, taylorMvPowerSeries ψ}) := by
  rw [analyticInterMult_def, length_quotient_eq_taylorMvPowerSeries]
  have hS : (Ideal.span ({φ, ψ} : Set 𝒪₂)).map taylorMvPowerSeries.toRingHom =
      Ideal.span {taylorMvPowerSeries φ, taylorMvPowerSeries ψ} := by
    rw [Ideal.map_span, Set.image_pair]; rfl
  rw [hS]

/-- **Finite-colength Algebraic--Analytic Comparison**: for any ideal $I \subseteq \mathbb{C}[x, y]$
whose extension to $\mathbb{C}[x, y]_{(x, y)}$ contains $\mathfrak{m}^N$, the canonical map induces
$\mathbb{C}[x, y]_{(x, y)} / I\,\mathbb{C}[x, y]_{(x, y)} \simeq_{\mathbb{C}}
\mathbb{C}\{x, y\} / I\,\mathbb{C}\{x, y\}$. -/
noncomputable def localizationQuotientEquivAnalyticGerm {I : Ideal (MvPolynomial (Fin 2) ℂ)} {N : ℕ}
    (hI : 𝔪_alg ^ N ≤ I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) :
    (𝒪_alg ⧸ I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) ≃ₐ[ℂ]
      (𝒪₂ ⧸ I.map ofMvPolynomial.toRingHom) := by
  have hmap : (I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)).map
      localizationToAnalyticGerm.toRingHom = I.map ofMvPolynomial.toRingHom := by
    rw [Ideal.map_map]; congr 1; exact RingHom.ext localizationToAnalyticGerm_algebraMap
  exact (quotientEquivOfModMaxPowEquiv localizationToAnalyticGerm
    map_maximalIdeal_localizationToAnalyticGerm
    (localizationModMaxPowEquivAnalyticGerm N)
    (localizationModMaxPowEquivAnalyticGerm_mk N) hI).trans
      (Ideal.quotientEquivAlgOfEq ℂ hmap)

/-- Action of `localizationQuotientEquivAnalyticGerm` on quotient classes. -/
@[grind =] theorem localizationQuotientEquivAnalyticGerm_mk
    {I : Ideal (MvPolynomial (Fin 2) ℂ)} {N : ℕ}
    (hI : 𝔪_alg ^ N ≤ I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) (x : 𝒪_alg) :
    localizationQuotientEquivAnalyticGerm hI (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (I.map ofMvPolynomial.toRingHom) (localizationToAnalyticGerm x) := by
  rw [localizationQuotientEquivAnalyticGerm, AlgEquiv.trans_apply,
    quotientEquivOfModMaxPowEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- For every ideal $I \subseteq \mathbb{C}[x, y]$, the algebraic local quotient
$\mathbb{C}[x, y]_{(x, y)} / I\,\mathbb{C}[x, y]_{(x, y)}$ and the convergent analytic quotient
$\mathbb{C}\{x, y\} / I\,\mathbb{C}\{x, y\}$ have equal $\mathbb{C}$-module length. -/
theorem length_localization_quotient_eq_analyticGerm (I : Ideal (MvPolynomial (Fin 2) ℂ)) :
    Module.length ℂ (𝒪_alg ⧸ I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) =
      Module.length ℂ (𝒪₂ ⧸ I.map ofMvPolynomial.toRingHom) := by
  have : IsNoetherianRing 𝒪₂ := Complex.isNoetherianRing_analyticGerms_complex 2 0
  have : Module.Finite ℂ (IsLocalRing.ResidueField 𝒪₂) := moduleFinite_residueField_analyticGerms
  have : Module.Finite ℂ (IsLocalRing.ResidueField 𝒪_alg) := moduleFinite_residueField_localization
  have hmap : (I.map (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)).map
      localizationToAnalyticGerm.toRingHom = I.map ofMvPolynomial.toRingHom := by
    rw [Ideal.map_map]; congr 1; exact RingHom.ext localizationToAnalyticGerm_algebraMap
  rw [← hmap]
  exact length_quotient_eq_of_mod_maxPow_equiv localizationToAnalyticGerm
    map_maximalIdeal_localizationToAnalyticGerm
    (fun N ↦ ⟨localizationModMaxPowEquivAnalyticGerm N,
      localizationModMaxPowEquivAnalyticGerm_mk N⟩) _

/-- **Algebraic--Analytic Local Tjurina Comparison** between $\mathbb{C}[x, y]_{(x, y)}$ and
$\mathbb{C}\{x, y\}$. -/
theorem length_localization_tjurinaIdeal_eq_analyticTjurinaNumber (P : MvPolynomial (Fin 2) ℂ) :
    Module.length ℂ (𝒪_alg ⧸ (MvPolynomial.tjurinaIdeal P).map
        (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) =
      analyticTjurinaNumber (ofMvPolynomial P) := by
  rw [length_localization_quotient_eq_analyticGerm, analyticTjurinaNumber_def,
    tjurinaNumber_eq_length_quotient]
  have hT_poly : MvPolynomial.tjurinaIdeal P =
      Ideal.span {P} ⊔ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ℂ)) P :=
    RingTheory.tjurinaIdeal_def (MvPolynomial.pderiv (R := ℂ)) P
  have hT : (MvPolynomial.tjurinaIdeal P).map ofMvPolynomial.toRingHom =
      RingTheory.tjurinaIdeal analyticGermPDeriv (ofMvPolynomial P) := by
    rw [hT_poly, RingTheory.tjurinaIdeal_def,
      Ideal.map_sup, Ideal.map_span, Set.image_singleton, RingTheory.jacobianIdeal_def,
      RingTheory.jacobianIdeal_def, Ideal.map_span, ← Set.range_comp]
    congr 2; ext φ
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      analyticGermPDeriv_ofMvPolynomial]
  rw [hT]

/-- **Algebraic--Analytic Local Intersection Multiplicity Comparison** between
$\mathbb{C}[x, y]_{(x, y)}$ and $\mathbb{C}\{x, y\}$. -/
theorem length_localization_span_pair_eq_analyticInterMult (P Q : MvPolynomial (Fin 2) ℂ) :
    Module.length ℂ (𝒪_alg ⧸ (Ideal.span {P, Q}).map
        (algebraMap (MvPolynomial (Fin 2) ℂ) 𝒪_alg)) =
      analyticInterMult (ofMvPolynomial P) (ofMvPolynomial Q) := by
  rw [length_localization_quotient_eq_analyticGerm, analyticInterMult_def]
  have hS : (Ideal.span ({P, Q} : Set (MvPolynomial (Fin 2) ℂ))).map ofMvPolynomial.toRingHom =
      Ideal.span {ofMvPolynomial P, ofMvPolynomial Q} := by
    rw [Ideal.map_span, Set.image_pair]; rfl
  rw [hS]

end TaylorAndComparison

end Papers.arxiv_2412_08436
