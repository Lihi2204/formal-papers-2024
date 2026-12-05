module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rational Function Fields and Birational Automorphism Groups

This module provides the rational function field, birational automorphism group, and
point-specialization engine on `FractionRing (MvPolynomial (Fin n) K)` and
`MvPolynomial.fractionRingX` used throughout Andrey Egorov, *"Virtual braids and cluster
algebras"* (`arXiv:2408.12684v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_12684.RatFun`: the rational function field
  `FractionRing (MvPolynomial (Fin n) K)`.
- `Papers.arxiv_2408_12684.rfX`: canonical coordinate generators `MvPolynomial.fractionRingX`.
- `Papers.arxiv_2408_12684.BirationalOp`: the group of $K$-algebra automorphisms of `RatFun K n`
  under tuple-composition multiplication `(Φ * Ψ).coord i = Ψ.toEquiv (Φ.coord i)`.
- `Papers.arxiv_2408_12684.BirationalOp.ofAlgIndepPair` and
  `Papers.arxiv_2408_12684.BirationalOp.ofInverseFractions`: constructors building birational
  automorphisms from explicit mutually inverse rational coordinate formulas.
- `Papers.arxiv_2408_12684.EvalAt` and `Papers.arxiv_2408_12684.MapsPoint`: single-valued
  specialization of rational functions and birational operators to tuples `Fin n → L` off vanishing
  denominators, closed under composition (`MapsPoint.mul`) with prime-denominator non-vanishing
  (`EvalAt.aeval_denom_ne_zero_of_prime`).

## Source correspondence

- Section 2 (`arXiv:2408.12684v1`): rational function field $\mathbb{F}_N = \mathbb{C}(x_1, \dots,
  x_N)$ and coordinate actions.
- Sections 3–6 (`arXiv:2408.12684v1`): birational operator composition in $\Theta_n$, $\Omega_n$,
  and $\Delta_n$, together with specializations to concrete tuples.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12684

open PaperLib

section RatFunField

/-- The field of rational functions $K(x_1, \dots, x_n)$ modeled canonically as
`FractionRing (MvPolynomial (Fin n) K)`. -/
abbrev RatFun (K : Type*) (n : ℕ) [Field K] : Type _ :=
  FractionRing (MvPolynomial (Fin n) K)

/-- The canonical coordinate generators $x_0, \dots, x_{n-1}$ in `RatFun K n`. -/
@[expose] noncomputable def rfX (K : Type*) (n : ℕ) [Field K] : Fin n → RatFun K n :=
  MvPolynomial.fractionRingX K (Fin n)

/-- Definitional unfolding of `rfX K n` as a function. -/
lemma rfX_eq_fractionRingX (K : Type*) (n : ℕ) [Field K] :
    rfX K n = MvPolynomial.fractionRingX K (Fin n) :=
  rfl

/-- Definitional unfolding of `rfX K n i`. -/
lemma rfX_def (K : Type*) (n : ℕ) [Field K] (i : Fin n) :
    rfX K n i = MvPolynomial.fractionRingX K (Fin n) i :=
  rfl

/-- Every canonical coordinate generator `rfX K n i` is nonzero. -/
@[simp]
theorem rfX_ne_zero (K : Type*) (n : ℕ) [Field K] (i : Fin n) :
    rfX K n i ≠ 0 :=
  MvPolynomial.fractionRingX_ne_zero K i

/-- The canonical coordinate family `rfX K n` is algebraically independent over `K`. -/
theorem algebraicIndependent_rfX (K : Type*) (n : ℕ) [Field K] :
    AlgebraicIndependent K (rfX K n) :=
  MvPolynomial.algebraicIndependent_fractionRingX K (Fin n)

/-- Evaluating `MvPolynomial.aeval (rfX K n)` coincides with `algebraMap`. -/
@[simp, grind =]
lemma aeval_rfX (K : Type*) (n : ℕ) [Field K] (P : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (rfX K n) P = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P :=
  MvPolynomial.aeval_fractionRingX K (Fin n) P

end RatFunField

section BirationalOpDef

/-- A birational operator on `RatFun K n`, represented by its induced `K`-algebra automorphism of
`RatFun K n`. Multiplication is tuple-action composition `(Φ * Ψ)(z) = Φ(Ψ(z))`, realized on
automorphisms via `Φ.toEquiv.trans Ψ.toEquiv`. -/
@[ext]
structure BirationalOp (K : Type*) (n : ℕ) [Field K] where
  /-- The underlying `K`-algebra automorphism of `RatFun K n`. -/
  toEquiv : RatFun K n ≃ₐ[K] RatFun K n

namespace BirationalOp

variable {K : Type*} {n : ℕ} [Field K]

/-- Coordinate tuple `(Φ(x_0), …, Φ(x_{n-1}))` of a birational operator `Φ : BirationalOp K n`. -/
noncomputable def coord (Φ : BirationalOp K n) : Fin n → RatFun K n :=
  fun i ↦ Φ.toEquiv (rfX K n i)

/-- Definitional formula for `BirationalOp.coord`. -/
lemma coord_def (Φ : BirationalOp K n) (i : Fin n) :
    Φ.coord i = Φ.toEquiv (rfX K n i) := by
  rfl

/-- No coordinate of a birational operator vanishes identically in `RatFun K n`. -/
@[simp]
theorem coord_ne_zero (Φ : BirationalOp K n) (i : Fin n) : Φ.coord i ≠ 0 :=
  (map_ne_zero_iff Φ.toEquiv Φ.toEquiv.injective).mpr (rfX_ne_zero K n i)

/-- Group instance on `BirationalOp K n` where `(Φ * Ψ).toEquiv = Φ.toEquiv.trans Ψ.toEquiv`,
corresponding to left-acting rational-map composition `(Φ * Ψ)(z) = Φ(Ψ(z))`. -/
noncomputable instance instGroup : Group (BirationalOp K n) where
  one := ⟨AlgEquiv.refl⟩
  mul Φ Ψ := ⟨Φ.toEquiv.trans Ψ.toEquiv⟩
  inv Φ := ⟨Φ.toEquiv.symm⟩
  mul_assoc _ _ _ := BirationalOp.ext (AlgEquiv.ext fun _ ↦ rfl)
  one_mul _ := BirationalOp.ext (AlgEquiv.ext fun _ ↦ rfl)
  mul_one _ := BirationalOp.ext (AlgEquiv.ext fun _ ↦ rfl)
  inv_mul_cancel Φ := BirationalOp.ext (AlgEquiv.ext fun x ↦ Φ.toEquiv.apply_symm_apply x)

/-- Two `K`-algebra automorphisms of `RatFun K n` agree iff they agree on all coordinates `rfX`. -/
private lemma algEquiv_ext_rfX {e₁ e₂ : RatFun K n ≃ₐ[K] RatFun K n}
    (h : ∀ i : Fin n, e₁ (rfX K n i) = e₂ (rfX K n i)) : e₁ = e₂ := by
  ext f
  have hcomp : e₂.symm.toAlgHom.comp e₁.toAlgHom =
      MvPolynomial.fractionRingLiftOfAlgIndep (algebraicIndependent_rfX K n) := by
    rw [MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff]
    intro i
    change e₂.symm (e₁ (rfX K n i)) = rfX K n i
    rw [h i, e₂.symm_apply_apply]
  have hid : e₂.symm.toAlgHom.comp e₁.toAlgHom = AlgHom.id K (RatFun K n) := by
    rw [hcomp]
    exact MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX_eq_id K (Fin n)
  have hfx := DFunLike.congr_fun hid f
  exact (e₂.symm_apply_eq).mp hfx

/-- Two birational operators on `RatFun K n` are equal iff their coordinate tuples agree. -/
@[ext]
theorem ext_coord {Φ Ψ : BirationalOp K n} (h : ∀ i : Fin n, Φ.coord i = Ψ.coord i) :
    Φ = Ψ :=
  BirationalOp.ext (algEquiv_ext_rfX h)

/-- Definitional equality for `1 : BirationalOp K n`. -/
lemma one_toEquiv : (1 : BirationalOp K n).toEquiv = AlgEquiv.refl := by rfl

/-- Definitional equality for `(Φ * Ψ).toEquiv`. -/
lemma mul_toEquiv (Φ Ψ : BirationalOp K n) :
    (Φ * Ψ).toEquiv = Φ.toEquiv.trans Ψ.toEquiv := by rfl

/-- Definitional equality for `Φ⁻¹.toEquiv`. -/
lemma inv_toEquiv (Φ : BirationalOp K n) : Φ⁻¹.toEquiv = Φ.toEquiv.symm := by rfl

/-- Coordinate formula for the identity birational operator `1`. -/
@[simp, grind =]
theorem coord_one (i : Fin n) : (1 : BirationalOp K n).coord i = rfX K n i := by rfl

/-- Coordinate composition law: `(Φ * Ψ).coord i = Ψ.toEquiv (Φ.coord i)`. -/
@[simp, grind =]
theorem coord_mul (Φ Ψ : BirationalOp K n) (i : Fin n) :
    (Φ * Ψ).coord i = Ψ.toEquiv (Φ.coord i) := by rfl

/-- Inverting a coordinate value via `Φ⁻¹` returns the original generator. -/
@[simp, grind =]
theorem inv_apply_coord (Φ : BirationalOp K n) (i : Fin n) :
    Φ⁻¹.toEquiv (Φ.coord i) = rfX K n i :=
  Φ.toEquiv.symm_apply_apply (rfX K n i)

/-- Applying `Φ` to the inverse coordinate returns the original generator. -/
@[simp, grind =]
theorem apply_coord_inv (Φ : BirationalOp K n) (i : Fin n) :
    Φ.toEquiv (Φ⁻¹.coord i) = rfX K n i :=
  Φ.toEquiv.apply_symm_apply (rfX K n i)

/-- Evaluating `Φ.toEquiv` on a polynomial image `algebraMap _ _ P` yields
`MvPolynomial.aeval Φ.coord P`. -/
@[simp, grind =]
theorem apply_algebraMap (Φ : BirationalOp K n) (P : MvPolynomial (Fin n) K) :
    Φ.toEquiv (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P) =
      MvPolynomial.aeval Φ.coord P := by
  have h : (Φ.toEquiv.toAlgHom.comp
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (RatFun K n))) =
      MvPolynomial.aeval Φ.coord := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [coord_def, rfX_def]
  exact DFunLike.congr_fun h P

/-- Evaluating `(Φ * Ψ).toEquiv` on `algebraMap _ _ P` substitutes `Ψ.coord` into `Φ.coord`. -/
theorem mul_apply_algebraMap (Φ Ψ : BirationalOp K n) (P : MvPolynomial (Fin n) K) :
    (Φ * Ψ).toEquiv (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P) =
      Ψ.toEquiv (MvPolynomial.aeval Φ.coord P) := by
  change Ψ.toEquiv (Φ.toEquiv (algebraMap _ _ P)) = _
  rw [apply_algebraMap]

/-- Construct a `BirationalOp K n` from two algebraically independent coordinate families `F` and
`G` that are mutually inverse `K`-algebra endomorphisms on `rfX K n`. -/
noncomputable def ofAlgIndepPair (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i) :
    BirationalOp K n :=
  let φ : RatFun K n →ₐ[K] RatFun K n := MvPolynomial.fractionRingLiftOfAlgIndep hF
  let ψ : RatFun K n →ₐ[K] RatFun K n := MvPolynomial.fractionRingLiftOfAlgIndep hG
  have h1 : ψ.comp φ = AlgHom.id K (RatFun K n) := by
    rw [← MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX_eq_id K (Fin n),
      MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff]
    intro i
    change ψ (φ (rfX K n i)) = rfX K n i
    rw [rfX_def, MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX, ← rfX_def]
    exact hFG i
  have h2 : φ.comp ψ = AlgHom.id K (RatFun K n) := by
    rw [← MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX_eq_id K (Fin n),
      MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff]
    intro i
    change φ (ψ (rfX K n i)) = rfX K n i
    rw [rfX_def, MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX, ← rfX_def]
    exact hGF i
  ⟨AlgEquiv.ofAlgHom φ ψ h2 h1⟩

/-- The underlying algebra homomorphism of `ofAlgIndepPair F G ...` is
`MvPolynomial.fractionRingLiftOfAlgIndep hF`. -/
theorem ofAlgIndepPair_toAlgHom (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i) :
    (ofAlgIndepPair F G hF hG hFG hGF).toEquiv.toAlgHom =
      MvPolynomial.fractionRingLiftOfAlgIndep hF := by
  rfl

/-- The underlying algebra homomorphism of `(ofAlgIndepPair F G ...)⁻¹` is
`MvPolynomial.fractionRingLiftOfAlgIndep hG`. -/
theorem ofAlgIndepPair_inv_toAlgHom (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i) :
    (ofAlgIndepPair F G hF hG hFG hGF)⁻¹.toEquiv.toAlgHom =
      MvPolynomial.fractionRingLiftOfAlgIndep hG := by
  rfl

/-- Applying `(ofAlgIndepPair F G ...).toEquiv` evaluates `fractionRingLiftOfAlgIndep hF`. -/
@[simp, grind =]
theorem ofAlgIndepPair_apply (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i)
    (f : RatFun K n) :
    (ofAlgIndepPair F G hF hG hFG hGF).toEquiv f =
      MvPolynomial.fractionRingLiftOfAlgIndep hF f := by
  rfl

/-- Applying `(ofAlgIndepPair F G ...)⁻¹.toEquiv` evaluates `fractionRingLiftOfAlgIndep hG`. -/
@[simp, grind =]
theorem ofAlgIndepPair_inv_apply (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i)
    (f : RatFun K n) :
    (ofAlgIndepPair F G hF hG hFG hGF)⁻¹.toEquiv f =
      MvPolynomial.fractionRingLiftOfAlgIndep hG f := by
  rfl

/-- Evaluating `ofAlgIndepPair` on `coord i` gives `F i`. -/
@[simp, grind =]
theorem ofAlgIndepPair_coord (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i)
    (i : Fin n) :
    (ofAlgIndepPair F G hF hG hFG hGF).coord i = F i := by
  rw [coord_def, ofAlgIndepPair_apply, rfX_def,
    MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX]

/-- Evaluating `(ofAlgIndepPair ...)⁻¹` on `coord i` gives `G i`. -/
@[simp, grind =]
theorem ofAlgIndepPair_inv_coord (F G : Fin n → RatFun K n)
    (hF : AlgebraicIndependent K F) (hG : AlgebraicIndependent K G)
    (hFG : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hG (F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.fractionRingLiftOfAlgIndep hF (G i) = rfX K n i)
    (i : Fin n) :
    (ofAlgIndepPair F G hF hG hFG hGF)⁻¹.coord i = G i := by
  rw [coord_def, ofAlgIndepPair_inv_apply, rfX_def,
    MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX]

/-- From explicit numerator/denominator presentations `F i = N_i / D_i` (`D_i ≠ 0`) and a
rational family `G` substituting nonzero denominators and recovering `rfX K n i`, `F` is
algebraically independent over `K`. -/
theorem algebraicIndependent_of_rational_left_inv
    (F G : Fin n → RatFun K n)
    (N D : Fin n → MvPolynomial (Fin n) K)
    (hD : ∀ i : Fin n, D i ≠ 0)
    (hF : ∀ i : Fin n,
      F i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D i))
    (hDG : ∀ i : Fin n, MvPolynomial.aeval G (D i) ≠ 0)
    (hFG : ∀ i : Fin n, MvPolynomial.aeval G (N i) / MvPolynomial.aeval G (D i) = rfX K n i) :
    AlgebraicIndependent K F := by
  classical
  rw [algebraicIndependent_iff_injective_aeval]
  let commonD : MvPolynomial (Fin n) K := ∏ i : Fin n, D i
  have hcommonD_ne : commonD ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD i
  let A := Localization.Away commonD
  let invD : A := IsLocalization.Away.invSelf (S := A) commonD
  let prodCompl : Fin n → MvPolynomial (Fin n) K := fun i ↦ ∏ j ∈ Finset.univ.erase i, D j
  have hprod_mul (i : Fin n) : D i * prodCompl i = commonD := by
    simpa [commonD, prodCompl] using Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)
  let F_loc : Fin n → A := fun i ↦
    algebraMap (MvPolynomial (Fin n) K) A (N i) *
      algebraMap (MvPolynomial (Fin n) K) A (prodCompl i) * invD
  let algM : MvPolynomial (Fin n) K →ₐ[K] RatFun K n :=
    IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (RatFun K n)
  have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (RatFun K n)) :=
    IsFractionRing.injective _ _
  have hι_unit : IsUnit (algM commonD) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinjM).mpr hcommonD_ne)
  let ι : A →ₐ[K] RatFun K n :=
    IsLocalization.Away.liftAlgHom commonD (f := algM) hι_unit
  have hι_alg (P : MvPolynomial (Fin n) K) :
      ι (algebraMap (MvPolynomial (Fin n) K) A P) =
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P :=
    IsLocalization.Away.lift_eq commonD hι_unit P
  have hι_inj : Function.Injective ι := by
    have hinv_mem : ∀ y ∈ Submonoid.powers commonD,
        IsUnit (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) y) := by
      rintro y ⟨k, rfl⟩
      rw [map_pow]
      exact hι_unit.pow k
    have hmk (x : MvPolynomial (Fin n) K) (t : Submonoid.powers commonD) :
        ι (IsLocalization.mk' A x t) =
          algebraMap (MvPolynomial (Fin n) K) (RatFun K n) x /
            algebraMap (MvPolynomial (Fin n) K) (RatFun K n) t := by
      have hm := congrArg ι (IsLocalization.mk'_spec' A x t)
      rw [map_mul, hι_alg, hι_alg, mul_comm] at hm
      exact eq_div_of_mul_eq (hinv_mem t.1 t.2).ne_zero hm
    intro a b hab
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers commonD) a
    obtain ⟨⟨m', s'⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers commonD) b
    have hs : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (s : MvPolynomial (Fin n) K) ≠ 0 :=
      (hinv_mem s.1 s.2).ne_zero
    have hs' :
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (s' : MvPolynomial (Fin n) K) ≠ 0 :=
      (hinv_mem s'.1 s'.2).ne_zero
    rw [hmk, hmk, div_eq_div_iff hs hs', ← map_mul, ← map_mul] at hab
    exact IsLocalization.mk'_eq_iff_eq'.mpr (by rw [hinjM hab])
  have hinv_ι : ι invD = (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) commonD)⁻¹ := by
    have hmul := congrArg ι (IsLocalization.Away.mul_invSelf (S := A) commonD)
    rw [map_mul, map_one, hι_alg] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hι_F (i : Fin n) : ι (F_loc i) = F i := by
    have hD_nz : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D i) ≠ 0 :=
      (map_ne_zero_iff _ hinjM).mpr (hD i)
    have hPC_nz : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (prodCompl i) ≠ 0 :=
      (map_ne_zero_iff _ hinjM).mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hD j)
    have hcomm_eq :
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) commonD =
          algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D i) *
            algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (prodCompl i) := by
      rw [← map_mul, hprod_mul i]
    simp only [F_loc, map_mul, hι_alg, hinv_ι, hF i, hcomm_eq]
    field_simp [hD_nz, hPC_nz]
  have hG_unit : IsUnit (MvPolynomial.aeval G commonD) := by
    rw [isUnit_iff_ne_zero, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hDG i
  let ψ : A →ₐ[K] RatFun K n :=
    IsLocalization.Away.liftAlgHom commonD (f := MvPolynomial.aeval G) hG_unit
  have hψ_alg (P : MvPolynomial (Fin n) K) :
      ψ (algebraMap (MvPolynomial (Fin n) K) A P) = MvPolynomial.aeval G P :=
    IsLocalization.Away.lift_eq commonD hG_unit P
  have hinv_ψ : ψ invD = (MvPolynomial.aeval G commonD)⁻¹ := by
    have hmul := congrArg ψ (IsLocalization.Away.mul_invSelf (S := A) commonD)
    rw [map_mul, map_one, hψ_alg] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hψ_F (i : Fin n) : ψ (F_loc i) = rfX K n i := by
    have hcomm_eq : MvPolynomial.aeval G commonD =
        MvPolynomial.aeval G (D i) * MvPolynomial.aeval G (prodCompl i) := by
      rw [← map_mul, hprod_mul i]
    have hPC_nz : MvPolynomial.aeval G (prodCompl i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hDG j
    simp only [F_loc, map_mul, hψ_alg, hinv_ψ, hcomm_eq, ← hFG i]
    field_simp [hDG i, hPC_nz]
  intro P Q hPQ
  apply sub_eq_zero.mp
  set R := P - Q
  have hR : MvPolynomial.aeval F R = 0 := by
    simp only [R, map_sub, hPQ, sub_self]
  have hι_comp : ι.comp (MvPolynomial.aeval F_loc) = MvPolynomial.aeval F :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hι_F i]
  have hψ_comp : ψ.comp (MvPolynomial.aeval F_loc) = MvPolynomial.aeval (rfX K n) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hψ_F i]
  have hR_loc : MvPolynomial.aeval F_loc R = 0 :=
    hι_inj (by rw [map_zero, ← hR]; exact DFunLike.congr_fun hι_comp R)
  have hR_ψ : ψ (MvPolynomial.aeval F_loc R) =
      algebraMap (MvPolynomial (Fin n) K) (RatFun K n) R := by
    rw [← aeval_rfX]
    exact DFunLike.congr_fun hψ_comp R
  rw [hR_loc, map_zero] at hR_ψ
  exact hinjM (by rw [map_zero]; exact hR_ψ.symm)

/-- Construct a `BirationalOp K n` directly from mutually inverse rational presentations
`F i = N_F i / D_F i` and `G i = N_G i / D_G i` satisfying `F(G(x)) = x` and `G(F(x)) = x`. -/
noncomputable def ofInverseFractions
    (N_F D_F N_G D_G : Fin n → MvPolynomial (Fin n) K)
    (hD_F : ∀ i : Fin n, D_F i ≠ 0) (hD_G : ∀ i : Fin n, D_G i ≠ 0)
    (F G : Fin n → RatFun K n)
    (hF : ∀ i : Fin n,
      F i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_F i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_F i))
    (hG : ∀ i : Fin n,
      G i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_G i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_G i))
    (hDF_G : ∀ i : Fin n, MvPolynomial.aeval G (D_F i) ≠ 0)
    (hDG_F : ∀ i : Fin n, MvPolynomial.aeval F (D_G i) ≠ 0)
    (hFG : ∀ i : Fin n, MvPolynomial.aeval G (N_F i) / MvPolynomial.aeval G (D_F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.aeval F (N_G i) / MvPolynomial.aeval F (D_G i) = rfX K n i) :
    BirationalOp K n :=
  let hIndepF : AlgebraicIndependent K F :=
    algebraicIndependent_of_rational_left_inv F G N_F D_F hD_F hF hDF_G hFG
  let hIndepG : AlgebraicIndependent K G :=
    algebraicIndependent_of_rational_left_inv G F N_G D_G hD_G hG hDG_F hGF
  ofAlgIndepPair F G hIndepF hIndepG
    (fun i ↦ by
      rw [hF i, map_div₀, MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
        MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap, hFG i])
    (fun i ↦ by
      rw [hG i, map_div₀, MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
        MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap, hGF i])

/-- Coordinate formula for `BirationalOp.ofInverseFractions`. -/
@[simp]
theorem ofInverseFractions_coord
    (N_F D_F N_G D_G : Fin n → MvPolynomial (Fin n) K)
    (hD_F : ∀ i : Fin n, D_F i ≠ 0) (hD_G : ∀ i : Fin n, D_G i ≠ 0)
    (F G : Fin n → RatFun K n)
    (hF : ∀ i : Fin n,
      F i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_F i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_F i))
    (hG : ∀ i : Fin n,
      G i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_G i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_G i))
    (hDF_G : ∀ i : Fin n, MvPolynomial.aeval G (D_F i) ≠ 0)
    (hDG_F : ∀ i : Fin n, MvPolynomial.aeval F (D_G i) ≠ 0)
    (hFG : ∀ i : Fin n, MvPolynomial.aeval G (N_F i) / MvPolynomial.aeval G (D_F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.aeval F (N_G i) / MvPolynomial.aeval F (D_G i) = rfX K n i)
    (i : Fin n) :
    (ofInverseFractions N_F D_F N_G D_G hD_F hD_G F G hF hG hDF_G hDG_F hFG hGF).coord i = F i := by
  dsimp only [ofInverseFractions]
  exact ofAlgIndepPair_coord F G _ _ _ _ i

/-- Inverse coordinate formula for `BirationalOp.ofInverseFractions`. -/
@[simp]
theorem ofInverseFractions_inv_coord
    (N_F D_F N_G D_G : Fin n → MvPolynomial (Fin n) K)
    (hD_F : ∀ i : Fin n, D_F i ≠ 0) (hD_G : ∀ i : Fin n, D_G i ≠ 0)
    (F G : Fin n → RatFun K n)
    (hF : ∀ i : Fin n,
      F i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_F i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_F i))
    (hG : ∀ i : Fin n,
      G i = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (N_G i) /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (D_G i))
    (hDF_G : ∀ i : Fin n, MvPolynomial.aeval G (D_F i) ≠ 0)
    (hDG_F : ∀ i : Fin n, MvPolynomial.aeval F (D_G i) ≠ 0)
    (hFG : ∀ i : Fin n, MvPolynomial.aeval G (N_F i) / MvPolynomial.aeval G (D_F i) = rfX K n i)
    (hGF : ∀ i : Fin n, MvPolynomial.aeval F (N_G i) / MvPolynomial.aeval F (D_G i) = rfX K n i)
    (i : Fin n) :
    (ofInverseFractions N_F D_F N_G D_G hD_F hD_G F G hF hG hDF_G hDG_F hFG hGF)⁻¹.coord i =
      G i := by
  dsimp only [ofInverseFractions]
  exact ofAlgIndepPair_inv_coord F G _ _ _ _ i

end BirationalOp

end BirationalOpDef

section PointSpecialization

/-- Single-valued specialization predicate on `RatFun K n`: `EvalAt u f v` holds when `f` has a
presentation `P / Q` with `MvPolynomial.aeval u Q ≠ 0` and `MvPolynomial.aeval u P = v * Q(u)`. -/
def EvalAt {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) (f : RatFun K n) (v : L) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) K,
    f = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q ∧
      MvPolynomial.aeval u Q ≠ 0 ∧
      MvPolynomial.aeval u P = v * MvPolynomial.aeval u Q

/-- Definitional unfolding of `EvalAt`. -/
lemma evalAt_def {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) (f : RatFun K n) (v : L) :
    EvalAt u f v ↔
      ∃ P Q : MvPolynomial (Fin n) K,
        f = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P /
            algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q ∧
          MvPolynomial.aeval u Q ≠ 0 ∧
          MvPolynomial.aeval u P = v * MvPolynomial.aeval u Q :=
  Iff.rfl

/-- `EvalAt` is single-valued: a rational function can evaluate to at most one value at `u`. -/
theorem EvalAt.unique {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f : RatFun K n} {v₁ v₂ : L}
    (h₁ : EvalAt u f v₁) (h₂ : EvalAt u f v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨P₁, Q₁, hf₁, hQ₁u, hP₁⟩
  rcases h₂ with ⟨P₂, Q₂, hf₂, hQ₂u, hP₂⟩
  have hQ₁ : Q₁ ≠ 0 := fun h ↦ hQ₁u (by simp [h])
  have hQ₂ : Q₂ ≠ 0 := fun h ↦ hQ₂u (by simp [h])
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (RatFun K n)) :=
    IsFractionRing.injective _ _
  have hQ₁' : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₁ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hQ₁
  have hQ₂' : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₂ ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hQ₂
  have hdiv : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P₁ /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₁ =
      algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P₂ /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₂ :=
    hf₁.symm.trans hf₂
  rw [div_eq_div_iff hQ₁' hQ₂', ← map_mul, ← map_mul] at hdiv
  have hpoly := congrArg (MvPolynomial.aeval u) (hinj hdiv)
  simp only [map_mul, hP₁, hP₂] at hpoly
  have hmul : v₁ * (MvPolynomial.aeval u Q₁ * MvPolynomial.aeval u Q₂) =
      v₂ * (MvPolynomial.aeval u Q₁ * MvPolynomial.aeval u Q₂) := by
    calc v₁ * (MvPolynomial.aeval u Q₁ * MvPolynomial.aeval u Q₂)
        = (v₁ * MvPolynomial.aeval u Q₁) * MvPolynomial.aeval u Q₂ := by ring
      _ = (v₂ * MvPolynomial.aeval u Q₂) * MvPolynomial.aeval u Q₁ := hpoly
      _ = v₂ * (MvPolynomial.aeval u Q₁ * MvPolynomial.aeval u Q₂) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hQ₁u hQ₂u) hmul

/-- Two rational functions specializing to distinct values at the same point `u` are distinct. -/
theorem EvalAt.ne_of_ne {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f g : RatFun K n} {v₁ v₂ : L}
    (hf : EvalAt u f v₁) (hg : EvalAt u g v₂) (hv : v₁ ≠ v₂) : f ≠ g :=
  fun h ↦ hv ((h ▸ hf).unique hg)

/-- Non-vanishing criterion: if `EvalAt u f v` holds with `v ≠ 0`, then `f ≠ 0` in `RatFun K n`. -/
theorem ne_zero_of_evalAt_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f : RatFun K n} {v : L} (hf : EvalAt u f v) (hv : v ≠ 0) : f ≠ 0 := by
  intro hf0
  rcases hf with ⟨P, Q, hPQ, hQu, hPu⟩
  rw [hf0] at hPQ
  have hQ : Q ≠ 0 := fun h ↦ hQu (by simp [h])
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (RatFun K n)) :=
    IsFractionRing.injective _ _
  have hQ' : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hQ
  have hP' : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P = 0 :=
    (div_eq_zero_iff.mp hPQ.symm).resolve_right hQ'
  have hP : P = 0 := hinj (by simpa using hP')
  rw [hP, map_zero] at hPu
  exact hv ((mul_eq_zero.mp hPu.symm).resolve_right hQu)

/-- Every polynomial image `algebraMap _ _ P` evaluates at `u` to `MvPolynomial.aeval u P`. -/
theorem evalAt_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) (P : MvPolynomial (Fin n) K) :
    EvalAt u (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P) (MvPolynomial.aeval u P) :=
  ⟨P, 1, by simp, by simp, by simp⟩

/-- Every scalar `algebraMap K (RatFun K n) c` evaluates at `u` to `algebraMap K L c`. -/
@[simp]
theorem evalAt_scalar {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) (c : K) :
    EvalAt u (algebraMap K (RatFun K n) c) (algebraMap K L c) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) (RatFun K n),
    MvPolynomial.algebraMap_eq]
  simpa using evalAt_algebraMap u (MvPolynomial.C c)

/-- Every coordinate generator `rfX K n i` evaluates at `u` to `u i`. -/
@[simp]
theorem evalAt_rfX {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) (i : Fin n) : EvalAt u (rfX K n i) (u i) := by
  rw [rfX_def, MvPolynomial.fractionRingX_apply]
  simpa using evalAt_algebraMap u (MvPolynomial.X i)

/-- Ratio evaluation: `algebraMap _ _ P / algebraMap _ _ Q` evaluates at `u` to
`MvPolynomial.aeval u P / MvPolynomial.aeval u Q` when `MvPolynomial.aeval u Q ≠ 0`. -/
theorem evalAt_poly_div {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} (P : MvPolynomial (Fin n) K) {Q : MvPolynomial (Fin n) K}
    (hQ : MvPolynomial.aeval u Q ≠ 0) :
    EvalAt u
      (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q)
      (MvPolynomial.aeval u P / MvPolynomial.aeval u Q) :=
  ⟨P, Q, rfl, hQ, by field_simp [hQ]⟩

/-- Addition preserves `EvalAt`. -/
theorem EvalAt.add {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f g : RatFun K n} {a b : L}
    (hf : EvalAt u f a) (hg : EvalAt u g b) : EvalAt u (f + g) (a + b) := by
  rcases hf with ⟨P₁, Q₁, rfl, hQ₁u, hP₁⟩
  rcases hg with ⟨P₂, Q₂, rfl, hQ₂u, hP₂⟩
  have hQ₁ : Q₁ ≠ 0 := fun h ↦ hQ₁u (by simp [h])
  have hQ₂ : Q₂ ≠ 0 := fun h ↦ hQ₂u (by simp [h])
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K) (RatFun K n)
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, by simp [hQ₁u, hQ₂u], ?_⟩
  · have h1 : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₁ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hQ₁
    have h2 : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₂ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hQ₂
    simp only [map_add, map_mul]
    field_simp [h1, h2]
  · simp only [map_add, map_mul, hP₁, hP₂]
    ring

/-- Negation preserves `EvalAt`. -/
theorem EvalAt.neg {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f : RatFun K n} {a : L} (hf : EvalAt u f a) : EvalAt u (-f) (-a) := by
  rcases hf with ⟨P, Q, rfl, hQu, hPu⟩
  exact ⟨-P, Q, by simp [neg_div], hQu, by simp [hPu]⟩

/-- Subtraction preserves `EvalAt`. -/
theorem EvalAt.sub {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f g : RatFun K n} {a b : L}
    (hf : EvalAt u f a) (hg : EvalAt u g b) : EvalAt u (f - g) (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hf.add hg.neg

/-- Multiplication preserves `EvalAt`. -/
theorem EvalAt.mul {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f g : RatFun K n} {a b : L}
    (hf : EvalAt u f a) (hg : EvalAt u g b) : EvalAt u (f * g) (a * b) := by
  rcases hf with ⟨P₁, Q₁, rfl, hQ₁u, hP₁⟩
  rcases hg with ⟨P₂, Q₂, rfl, hQ₂u, hP₂⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, by simp [hQ₁u, hQ₂u], ?_⟩
  · simp only [map_mul]
    ring
  · simp only [map_mul, hP₁, hP₂]
    ring

/-- Division preserves `EvalAt` whenever the divisor evaluates to a nonzero element `b ≠ 0`. -/
theorem EvalAt.div {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f g : RatFun K n} {a b : L}
    (hf : EvalAt u f a) (hg : EvalAt u g b) (hb : b ≠ 0) : EvalAt u (f / g) (a / b) := by
  rcases hf with ⟨P₁, Q₁, rfl, hQ₁u, hP₁⟩
  rcases hg with ⟨P₂, Q₂, rfl, hQ₂u, hP₂⟩
  have hP₂u : MvPolynomial.aeval u P₂ ≠ 0 := by
    rw [hP₂]
    exact mul_ne_zero hb hQ₂u
  have hQ₁ : Q₁ ≠ 0 := fun h ↦ hQ₁u (by simp [h])
  have hQ₂ : Q₂ ≠ 0 := fun h ↦ hQ₂u (by simp [h])
  have hP₂nz : P₂ ≠ 0 := fun h ↦ hP₂u (by simp [h])
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K) (RatFun K n)
  refine ⟨P₁ * Q₂, Q₁ * P₂, ?_, by simp [hQ₁u, hP₂u], ?_⟩
  · have h1 : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₁ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hQ₁
    have h2 : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q₂ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hQ₂
    have h3 : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P₂ ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hP₂nz
    simp only [map_mul]
    field_simp [h1, h2, h3]
  · simp only [map_mul, hP₁, hP₂]
    field_simp [hb]

/-- Inversion preserves `EvalAt` whenever the value `a` is nonzero. -/
theorem EvalAt.inv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {f : RatFun K n} {a : L}
    (hf : EvalAt u f a) (ha : a ≠ 0) : EvalAt u f⁻¹ a⁻¹ := by
  have h1 : EvalAt u (1 : RatFun K n) (1 : L) := by
    simpa using evalAt_scalar (K := K) (L := L) u 1
  simpa [one_div] using h1.div hf ha

/-- Polynomial substitution preserves `EvalAt`: if `∀ j, EvalAt u (F j) (v j)` then
`EvalAt u (MvPolynomial.aeval F P) (MvPolynomial.aeval v P)`. -/
theorem evalAt_aeval {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {F : Fin n → RatFun K n} {v : Fin n → L}
    (hF : ∀ j : Fin n, EvalAt u (F j) (v j)) (P : MvPolynomial (Fin n) K) :
    EvalAt u (MvPolynomial.aeval F P) (MvPolynomial.aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact evalAt_scalar u c
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact ha.mul (hF i)

/-- Prime-denominator non-vanishing: if `algebraMap P / algebraMap Q` (with `Q ≠ 0`) specializes
at `u` and `q` is a prime divisor of `Q` not dividing `P`, then `MvPolynomial.aeval u q ≠ 0`. -/
theorem EvalAt.aeval_denom_ne_zero_of_prime {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {u : Fin n → L} {P Q q : MvPolynomial (Fin n) K} {v : L}
    (h : EvalAt u
      (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P /
        algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q) v)
    (hQ : Q ≠ 0) (hq : Prime q) (hqQ : q ∣ Q) (hqP : ¬ q ∣ P) :
    MvPolynomial.aeval u q ≠ 0 := by
  rcases h with ⟨P', Q', hPQ, hQ'u, _⟩
  have hQ' : Q' ≠ 0 := fun h0 ↦ hQ'u (by simp [h0])
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (RatFun K n)) :=
    IsFractionRing.injective _ _
  have hQ_nz : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hQ
  have hQ'_nz : algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q' ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hQ'
  rw [div_eq_div_iff hQ_nz hQ'_nz, ← map_mul, ← map_mul] at hPQ
  have hmul : P * Q' = P' * Q := hinj hPQ
  have hdvd : q ∣ P * Q' := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hqQ P'
  have hqQ' : q ∣ Q' := (hq.dvd_or_dvd hdvd).resolve_left hqP
  rcases hqQ' with ⟨R, rfl⟩
  intro hqu
  apply hQ'u
  rw [map_mul, hqu, zero_mul]

/-- Tuple-specialization predicate `MapsPoint Φ u v`: operator `Φ : BirationalOp K n` is regular
at `u : Fin n → L` and maps `u` to `v : Fin n → L`. -/
def MapsPoint {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (Φ : BirationalOp K n) (u v : Fin n → L) : Prop :=
  ∀ i : Fin n, EvalAt u (Φ.coord i) (v i)

/-- Definitional unfolding of `MapsPoint`. -/
lemma mapsPoint_def {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (Φ : BirationalOp K n) (u v : Fin n → L) :
    MapsPoint Φ u v ↔ ∀ i : Fin n, EvalAt u (Φ.coord i) (v i) :=
  Iff.rfl

/-- `MapsPoint Φ u` is single-valued: if `MapsPoint Φ u v₁` and `MapsPoint Φ u v₂`,
then `v₁ = v₂`. -/
theorem MapsPoint.unique {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Φ : BirationalOp K n} {u v₁ v₂ : Fin n → L}
    (h₁ : MapsPoint Φ u v₁) (h₂ : MapsPoint Φ u v₂) : v₁ = v₂ :=
  funext fun i ↦ (h₁ i).unique (h₂ i)

/-- Two birational operators sending the same tuple `u` to distinct tuples are distinct. -/
theorem MapsPoint.ne_of_ne {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Φ Ψ : BirationalOp K n} {u v₁ v₂ : Fin n → L}
    (hΦ : MapsPoint Φ u v₁) (hΨ : MapsPoint Ψ u v₂) (hv : v₁ ≠ v₂) : Φ ≠ Ψ :=
  fun h ↦ hv ((h ▸ hΦ).unique hΨ)

/-- Two birational operators sending `u` to tuples differing at some coordinate `i` are distinct. -/
theorem MapsPoint.ne_of_coord_ne {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Φ Ψ : BirationalOp K n} {u v₁ v₂ : Fin n → L} {i : Fin n}
    (hΦ : MapsPoint Φ u v₁) (hΨ : MapsPoint Ψ u v₂) (hi : v₁ i ≠ v₂ i) : Φ ≠ Ψ :=
  hΦ.ne_of_ne hΨ (fun h ↦ hi (congrFun h i))

/-- The identity operator `1 : BirationalOp K n` maps every tuple `u` to `u`. -/
theorem MapsPoint.one {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u : Fin n → L) : MapsPoint (1 : BirationalOp K n) u u :=
  fun i ↦ by rw [BirationalOp.coord_one]; exact evalAt_rfX u i

/-- Pullback of `EvalAt` along a birational operator specializing `u` to `v`. -/
theorem EvalAt.comp_toEquiv {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Ψ : BirationalOp K n} {u v : Fin n → L} {f : RatFun K n} {w : L}
    (hf : EvalAt v f w) (hΨ : MapsPoint Ψ u v) : EvalAt u (Ψ.toEquiv f) w := by
  rcases hf with ⟨P, Q, rfl, hQv, hPv⟩
  rw [map_div₀, BirationalOp.apply_algebraMap, BirationalOp.apply_algebraMap]
  have hevP : EvalAt u (MvPolynomial.aeval Ψ.coord P) (MvPolynomial.aeval v P) :=
    evalAt_aeval hΨ P
  have hevQ : EvalAt u (MvPolynomial.aeval Ψ.coord Q) (MvPolynomial.aeval v Q) :=
    evalAt_aeval hΨ Q
  have hdiv : EvalAt u (MvPolynomial.aeval Ψ.coord P / MvPolynomial.aeval Ψ.coord Q)
      (MvPolynomial.aeval v P / MvPolynomial.aeval v Q) :=
    hevP.div hevQ hQv
  have hval : MvPolynomial.aeval v P / MvPolynomial.aeval v Q = w := by
    rw [hPv]
    field_simp [hQv]
  rwa [hval] at hdiv

/-- Composition theorem for point specialization: if `Ψ` maps `u` to `v` and `Φ` maps `v` to `w`,
then `Φ * Ψ` maps `u` to `w`. -/
theorem MapsPoint.mul {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Φ Ψ : BirationalOp K n} {u v w : Fin n → L}
    (hΦ : MapsPoint Φ v w) (hΨ : MapsPoint Ψ u v) : MapsPoint (Φ * Ψ) u w :=
  fun i ↦ by
    rw [BirationalOp.coord_mul]
    exact (hΦ i).comp_toEquiv hΨ

/-- Fixed-point preservation under products: if both `Φ` and `Ψ` fix `u`, so does `Φ * Ψ`. -/
theorem MapsPoint.mul_self {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {Φ Ψ : BirationalOp K n} {u : Fin n → L}
    (hΦ : MapsPoint Φ u u) (hΨ : MapsPoint Ψ u u) : MapsPoint (Φ * Ψ) u u :=
  hΦ.mul hΨ

end PointSpecialization

end Papers.arxiv_2408_12684
