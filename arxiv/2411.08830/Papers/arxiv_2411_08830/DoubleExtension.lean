module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08830.ParityShift

/-!
# Generalized Double Extension of Homogeneous Quadratic Lie Superalgebras

Formalizes Section 2 of *Homogeneous quadratic Lie super algebras* (`arXiv:2411.08830v1`) under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- The parity-shifted coupling maps `chiDelta` ($\chi_\delta$, equation `chi delta`) and `phiDelta`
  ($\Phi_\delta$, equation `deh4`), their homogeneous evaluation formulas, homogeneity into
  `dualGrading (parityShift δ 𝒜)`, and super skew-symmetry `phiDelta_skew`.
- The $\delta$-context predicate `IsDoubleExtContext` capturing $(\rho, \lambda, \omega_\delta)$
  and equations `deh1`, `deh2`, `deh3`, and `super ciclica`.
- Lemma 2.1 (`doubleExtContext_lema_1`, `doubleExtContext_lema_2`,
  `doubleExtContext_phiDelta_cocycle`, `doubleExtContext_lemma`).
- Theorem 2.2 (`doubleExtGrading`, `doubleExtInnerLieSuperalgebra`, `doubleExtTheta`,
  `doubleExtLambda`, `isLieSuperderivation_doubleExtTheta`, `isGenSemiDirectCompat_doubleExt`,
  `doubleExtLieSuperalgebra`, the four explicit bracket laws `doubleExtBracket_aa`,
  `doubleExtBracket_ah`, `doubleExtBracket_hh`, `doubleExtBracket_adual`, and the parity-`δ`
  invariant metric `doubleExtBilinForm` / `isInvariantMetric_doubleExtBilinForm`), together with
  `erratum_doubleExt_sign_counterexample` disproving super-symmetry of the unshifted sign
  $(-1)^{|x||\beta|}$ in equation `metrica invariante en doble extension` (line 613) when
  $\delta = 1$.

## Main declarations

- `Papers.arxiv_2411_08830.chiDelta`, `Papers.arxiv_2411_08830.phiDelta`,
  `Papers.arxiv_2411_08830.phiDelta_skew`, `Papers.arxiv_2411_08830.IsDoubleExtContext`.
- `Papers.arxiv_2411_08830.doubleExtContext_lema_1`,
  `Papers.arxiv_2411_08830.doubleExtContext_lema_2`,
  `Papers.arxiv_2411_08830.doubleExtContext_phiDelta_cocycle`,
  `Papers.arxiv_2411_08830.doubleExtContext_lemma`.
- `Papers.arxiv_2411_08830.doubleExtGrading`,
  `Papers.arxiv_2411_08830.doubleExtInnerLieSuperalgebra`,
  `Papers.arxiv_2411_08830.doubleExtTheta`, `Papers.arxiv_2411_08830.doubleExtLambda`,
  `Papers.arxiv_2411_08830.isGenSemiDirectCompat_doubleExt`,
  `Papers.arxiv_2411_08830.doubleExtLieSuperalgebra`.
- `Papers.arxiv_2411_08830.doubleExtBilinForm`,
  `Papers.arxiv_2411_08830.isInvariantMetric_doubleExtBilinForm`,
  `Papers.arxiv_2411_08830.erratum_doubleExt_sign_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, §2, lines 475–616).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra LieSuperalgebra TauCeti.LinearMap TauCeti.Graded

private lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### The coupling maps $\chi_\delta$ and $\Phi_\delta$ -/

section ChiAndPhi

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]

/-- The parity-shifted coupling map `chiDelta : A →ₗ[R] H →ₗ[R] Module.Dual R A` ($\chi_\delta$,
equation `chi delta`), defined by
`chiDelta 𝒜 ℋ B_H lam x u y = -(-1)^(|u||y|) B_H (lam x y) u` on homogeneous elements. -/
@[nolint defsWithUnderscore]
def chiDelta (B_H : LinearMap.BilinForm R H) (lam : A →ₗ[R] A →ₗ[R] H) :
    A →ₗ[R] H →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R
    (fun x u ↦
      LinearMap.mk
        ⟨fun y ↦ -(B_H (lam x (proj 𝒜 0 y)) u +
            B_H (lam x (proj 𝒜 1 y)) (parityInvolution ℋ u)),
         fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring⟩
        (fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring))
    (fun _ _ _ ↦ by
      ext _; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
    (fun _ _ _ ↦ by
      ext _
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      ext _; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
    (fun _ _ _ ↦ by
      ext _
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      ring)

theorem chiDelta_def (B_H : LinearMap.BilinForm R H) (lam : A →ₗ[R] A →ₗ[R] H) (x : A) (u : H) :
    chiDelta 𝒜 ℋ B_H lam x u =
      LinearMap.mk
        ⟨fun y ↦ -(B_H (lam x (proj 𝒜 0 y)) u +
            B_H (lam x (proj 𝒜 1 y)) (parityInvolution ℋ u)),
         fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring⟩
        (fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) := by
  rfl

@[simp, grind =] theorem chiDelta_apply (B_H : LinearMap.BilinForm R H)
    (lam : A →ₗ[R] A →ₗ[R] H) (x : A) (u : H) (y : A) :
    chiDelta 𝒜 ℋ B_H lam x u y =
      -(B_H (lam x (proj 𝒜 0 y)) u +
        B_H (lam x (proj 𝒜 1 y)) (parityInvolution ℋ u)) := by rfl

/-- Homogeneous evaluation of `chiDelta`: for `u ∈ ℋ j` and `y ∈ 𝒜 k`,
`chiDelta 𝒜 ℋ B_H lam x u y = -((-1)^(j*k) • B_H (lam x y) u)`. -/
theorem chiDelta_apply_of_mem {B_H : LinearMap.BilinForm R H} {lam : A →ₗ[R] A →ₗ[R] H}
    {j k : ZMod 2} (x : A) {u : H} {y : A} (hu : u ∈ ℋ j) (hy : y ∈ 𝒜 k) :
    chiDelta 𝒜 ℋ B_H lam x u y = -(koszulSign j k • B_H (lam x y) u) := by
  rw [chiDelta_apply]
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hy, proj_of_mem_ne 𝒜 hy (by decide)]
    simp only [map_zero, LinearMap.zero_apply, add_zero, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne 𝒜 hy (by decide), proj_of_mem_same 𝒜 hy]
    simp only [map_zero, LinearMap.zero_apply, zero_add]
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [parityInvolution_of_mem_zero ℋ hu, koszulSign_zero_left, one_smul]
    · rw [parityInvolution_of_mem_one ℋ hu, map_neg, koszulSign_one_one, Units.neg_smul,
        one_smul]

/-- `chiDelta 𝒜 ℋ B_H lam x u` equals `parityShiftHom R (Module.Dual R A) (chiDelta ... x u)`. -/
theorem chiDelta_eq_parityShiftHom (B_H : LinearMap.BilinForm R H)
    (lam : A →ₗ[R] A →ₗ[R] H) (x : A) (u : H) :
    chiDelta 𝒜 ℋ B_H lam x u =
      parityShiftHom R (Module.Dual R A) (chiDelta 𝒜 ℋ B_H lam x u) := by
  rw [parityShiftHom_apply]

/-- When `lam` is even and `B_H` has parity `δ`, `chiDelta 𝒜 ℋ B_H lam` is an even bilinear map
into `dualGrading (parityShift δ 𝒜)`. -/
theorem isHomogeneous_chiDelta {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {lam : A →ₗ[R] A →ₗ[R] H} (hB : IsHomogeneousForm ℋ δ B_H)
    (hlam : ∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → lam x y ∈ ℋ (i + j)) :
    chiDelta 𝒜 ℋ B_H lam ∈ bilinHomGrading 𝒜 ℋ (dualGrading (parityShift δ 𝒜)) 0 := by
  rw [mem_bilinHomGrading_iff]
  intro i j x u hx hu
  rw [add_zero, mem_dualGrading_iff]
  intro y hy
  rw [parityShift_apply] at hy
  rw [chiDelta_apply_of_mem 𝒜 ℋ x hu hy, hB.apply_eq_zero (hlam hx hy) hu (by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide), smul_zero, neg_zero]

/-- The parity-shifted cocycle map `phiDelta : H →ₗ[R] H →ₗ[R] Module.Dual R A` ($\Phi_\delta$,
equation `deh4`), defined by `phiDelta 𝒜 ℋ B_H rho u v x = (-1)^(|x|(|u|+|v|)) B_H (rho x u) v`
on homogeneous elements. -/
@[nolint defsWithUnderscore]
def phiDelta (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) :
    H →ₗ[R] H →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R
    (fun u v ↦
      LinearMap.mk
        ⟨fun x ↦
          B_H (rho (proj 𝒜 0 x) u) v +
            B_H (rho (proj 𝒜 1 x) (parityInvolution ℋ u)) (parityInvolution ℋ v),
         fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring⟩
        (fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring))
    (fun _ _ _ ↦ by
      ext _; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
    (fun _ _ _ ↦ by
      ext _
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      ext _; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring)
    (fun _ _ _ ↦ by
      ext _
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      ring)

theorem phiDelta_def (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) (u v : H) :
    phiDelta 𝒜 ℋ B_H rho u v =
      LinearMap.mk
        ⟨fun x ↦
          B_H (rho (proj 𝒜 0 x) u) v +
            B_H (rho (proj 𝒜 1 x) (parityInvolution ℋ u)) (parityInvolution ℋ v),
         fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring⟩
        (fun _ _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) := by
  rfl

@[simp, grind =] theorem phiDelta_apply (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) (u v : H) (x : A) :
    phiDelta 𝒜 ℋ B_H rho u v x =
      B_H (rho (proj 𝒜 0 x) u) v +
        B_H (rho (proj 𝒜 1 x) (parityInvolution ℋ u)) (parityInvolution ℋ v) := by rfl

/-- Homogeneous evaluation of `phiDelta`: for `x ∈ 𝒜 i`, `u ∈ ℋ j`, and `v ∈ ℋ k`,
`phiDelta 𝒜 ℋ B_H rho u v x = (-1)^(i*(j+k)) • B_H (rho x u) v` (equation `deh4`). -/
theorem phiDelta_apply_of_mem {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H}
    {i j k : ZMod 2} {x : A} {u v : H} (hx : x ∈ 𝒜 i) (hu : u ∈ ℋ j) (hv : v ∈ ℋ k) :
    phiDelta 𝒜 ℋ B_H rho u v x = koszulSign i (j + k) • B_H (rho x u) v := by
  rw [phiDelta_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hx, proj_of_mem_ne 𝒜 hx (by decide)]
    simp only [map_zero, LinearMap.zero_apply, add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne 𝒜 hx (by decide), proj_of_mem_same 𝒜 hx]
    simp only [map_zero, LinearMap.zero_apply, zero_add]
    have hpu : parityInvolution ℋ u = koszulSign 1 j • u := by
      rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [parityInvolution_of_mem_zero ℋ hu, koszulSign_zero_right, one_smul]
      · rw [parityInvolution_of_mem_one ℋ hu, koszulSign_one_one, Units.neg_smul, one_smul]
    have hpv : parityInvolution ℋ v = koszulSign 1 k • v := by
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [parityInvolution_of_mem_zero ℋ hv, koszulSign_zero_right, one_smul]
      · rw [parityInvolution_of_mem_one ℋ hv, koszulSign_one_one, Units.neg_smul, one_smul]
    rw [hpu, hpv, map_units_smul (rho x), map_units_smul B_H, LinearMap.smul_apply,
      map_units_smul (B_H (rho x u)), smul_smul, koszulSign_add_right]

/-- `phiDelta 𝒜 ℋ B_H rho u v` equals `parityShiftHom R (Module.Dual R A) (phiDelta ... u v)`. -/
theorem phiDelta_eq_parityShiftHom (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) (u v : H) :
    phiDelta 𝒜 ℋ B_H rho u v =
      parityShiftHom R (Module.Dual R A) (phiDelta 𝒜 ℋ B_H rho u v) := by
  rw [parityShiftHom_apply]

/-- `phiDelta 𝒜 ℋ B_H rho` is super skew-symmetric whenever `B_H` is super-symmetric and `rho`
maps homogeneous elements to `B_H`-super-skew-symmetric endomorphisms. -/
theorem phiDelta_skew {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H}
    (hBsym : IsSuperSymmForm ℋ B_H)
    (hrho : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → IsBilinSkewSuper ℋ B_H i (rho x))
    {j k : ZMod 2} {u v : H} (hu : u ∈ ℋ j) (hv : v ∈ ℋ k) :
    phiDelta 𝒜 ℋ B_H rho u v = -(koszulSign j k • phiDelta 𝒜 ℋ B_H rho v u) := by
  refine linearMap_ext_of_mem 𝒜 fun i x hx ↦ ?_
  rw [LinearMap.neg_apply, units_smul_linearMap_apply,
    phiDelta_apply_of_mem 𝒜 ℋ hx hu hv, phiDelta_apply_of_mem 𝒜 ℋ hx hv hu,
    (hrho hx).skew_apply hu v, hBsym.swap hu ((hrho hx).map_mem hv)]
  simp only [smul_neg, smul_smul, neg_inj]
  congr 1
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

/-- When `rho` is even and `B_H` has parity `δ`, `phiDelta 𝒜 ℋ B_H rho` is an even bilinear map
into `dualGrading (parityShift δ 𝒜)`. -/
theorem isHomogeneous_phiDelta {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} (hBhom : IsHomogeneousForm ℋ δ B_H)
    (hrho : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → IsHomogeneous (rho x) ℋ ℋ i) :
    phiDelta 𝒜 ℋ B_H rho ∈ bilinHomGrading ℋ ℋ (dualGrading (parityShift δ 𝒜)) 0 := by
  rw [mem_bilinHomGrading_iff]
  intro j k u v hu hv
  rw [add_zero, mem_dualGrading_iff]
  intro x hx
  rw [parityShift_apply] at hx
  rw [phiDelta_apply_of_mem 𝒜 ℋ hx hu hv, hBhom.apply_eq_zero ((hrho hx).map_mem hu) hv (by
    rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl <;>
      rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide), smul_zero]

end ChiAndPhi

/-! ### $\delta$-Context of Generalized Double Extension -/

section DoubleExtContext

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
variable [LieSuperalgebra R 𝒜] [LieSuperalgebra R ℋ]

/-- Compatibility predicate defining a $\delta$-context of generalized double extension of
`(H, ℋ, B_H)` by `(A, 𝒜)` via `(rho, lam, omegaDelta)`: `rho` is an even map into
`Der(ℋ) ∩ o(B_H)`, `lam` and `omegaDelta` are even and super skew-symmetric, and equations
`deh1`, `deh2`, `deh3`, and `super ciclica` hold. -/
@[nolint defsWithUnderscore] def IsDoubleExtContext (δ : ZMod 2) (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) (lam : A →ₗ[R] A →ₗ[R] H)
    (omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A) : Prop :=
  (∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i →
    IsLieSuperderivation ℋ i (rho x) ∧ IsBilinSkewSuper ℋ B_H i (rho x)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → lam x y ∈ ℋ (i + j)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → lam x y = -(koszulSign i j • lam y x)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    supercommutator i j (rho x) (rho y) - rho (bracket 𝒜 x y) = bracket ℋ (lam x y)) ∧
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    koszulSign k i • (rho x (lam y z) + lam x (bracket 𝒜 y z)) +
      koszulSign i j • (rho y (lam z x) + lam y (bracket 𝒜 z x)) +
      koszulSign j k • (rho z (lam x y) + lam z (bracket 𝒜 x y)) = 0) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    omegaDelta x y ∈ dualGrading (parityShift δ 𝒜) (i + j)) ∧
  (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    omegaDelta x y = -(koszulSign i j • omegaDelta y x)) ∧
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    koszulSign k i • (coadjointRepDelta 𝒜 δ x (omegaDelta y z) +
        omegaDelta x (bracket 𝒜 y z) + chiDelta 𝒜 ℋ B_H lam x (lam y z)) +
      koszulSign i j • (coadjointRepDelta 𝒜 δ y (omegaDelta z x) +
        omegaDelta y (bracket 𝒜 z x) + chiDelta 𝒜 ℋ B_H lam y (lam z x)) +
      koszulSign j k • (coadjointRepDelta 𝒜 δ z (omegaDelta x y) +
        omegaDelta z (bracket 𝒜 x y) + chiDelta 𝒜 ℋ B_H lam z (lam x y)) = 0) ∧
  (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    omegaDelta x y z = koszulSign (j + k) i • omegaDelta y z x)

theorem isDoubleExtContext_def (δ : ZMod 2) (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) (lam : A →ₗ[R] A →ₗ[R] H)
    (omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A) :
    IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta =
      ((∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i →
          IsLieSuperderivation ℋ i (rho x) ∧ IsBilinSkewSuper ℋ B_H i (rho x)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → lam x y ∈ ℋ (i + j)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → lam x y = -(koszulSign i j • lam y x)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          supercommutator i j (rho x) (rho y) - rho (bracket 𝒜 x y) = bracket ℋ (lam x y)) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          koszulSign k i • (rho x (lam y z) + lam x (bracket 𝒜 y z)) +
            koszulSign i j • (rho y (lam z x) + lam y (bracket 𝒜 z x)) +
            koszulSign j k • (rho z (lam x y) + lam z (bracket 𝒜 x y)) = 0) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          omegaDelta x y ∈ dualGrading (parityShift δ 𝒜) (i + j)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          omegaDelta x y = -(koszulSign i j • omegaDelta y x)) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          koszulSign k i • (coadjointRepDelta 𝒜 δ x (omegaDelta y z) +
              omegaDelta x (bracket 𝒜 y z) + chiDelta 𝒜 ℋ B_H lam x (lam y z)) +
            koszulSign i j • (coadjointRepDelta 𝒜 δ y (omegaDelta z x) +
              omegaDelta y (bracket 𝒜 z x) + chiDelta 𝒜 ℋ B_H lam y (lam z x)) +
            koszulSign j k • (coadjointRepDelta 𝒜 δ z (omegaDelta x y) +
              omegaDelta z (bracket 𝒜 x y) + chiDelta 𝒜 ℋ B_H lam z (lam x y)) = 0) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
          omegaDelta x y z = koszulSign (j + k) i • omegaDelta y z x)) := by rfl

/-- The trivial maps `(0, 0, 0)` always form a `δ`-context of generalized double extension. -/
theorem isDoubleExtContext_zero (δ : ZMod 2) (B_H : LinearMap.BilinForm R H) :
    IsDoubleExtContext 𝒜 ℋ δ B_H (0 : A →ₗ[R] H →ₗ[R] H) (0 : A →ₗ[R] A →ₗ[R] H)
      (0 : A →ₗ[R] A →ₗ[R] Module.Dual R A) :=
  ⟨fun i _ _ ↦ ⟨isLieSuperderivation_zero ℋ i, isBilinSkewSuper_zero ℋ B_H i⟩,
   fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩

variable {𝒜 ℋ}

theorem IsDoubleExtContext.isLieSuperderivation {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 i) : IsLieSuperderivation ℋ i (rho x) := (hctx.1 hx).1
theorem IsDoubleExtContext.isBilinSkewSuper {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i : ZMod 2} {x : A}
    (hx : x ∈ 𝒜 i) : IsBilinSkewSuper ℋ B_H i (rho x) := (hctx.1 hx).2
theorem IsDoubleExtContext.lam_mem {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : lam x y ∈ ℋ (i + j) := hctx.2.1 hx hy
theorem IsDoubleExtContext.lam_skew {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : lam x y = -(koszulSign i j • lam y x) := hctx.2.2.1 hx hy
theorem IsDoubleExtContext.deh1 {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    supercommutator i j (rho x) (rho y) - rho (bracket 𝒜 x y) = bracket ℋ (lam x y) :=
  hctx.2.2.2.1 hx hy
theorem IsDoubleExtContext.deh2 {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign k i • (rho x (lam y z) + lam x (bracket 𝒜 y z)) +
      koszulSign i j • (rho y (lam z x) + lam y (bracket 𝒜 z x)) +
      koszulSign j k • (rho z (lam x y) + lam z (bracket 𝒜 x y)) = 0 := hctx.2.2.2.2.1 hx hy hz
theorem IsDoubleExtContext.omegaDelta_mem {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : omegaDelta x y ∈ dualGrading (parityShift δ 𝒜) (i + j) :=
  hctx.2.2.2.2.2.1 hx hy
theorem IsDoubleExtContext.omegaDelta_skew {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    omegaDelta x y = -(koszulSign i j • omegaDelta y x) := hctx.2.2.2.2.2.2.1 hx hy
theorem IsDoubleExtContext.deh3 {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    koszulSign k i • (coadjointRepDelta 𝒜 δ x (omegaDelta y z) +
        omegaDelta x (bracket 𝒜 y z) + chiDelta 𝒜 ℋ B_H lam x (lam y z)) +
      koszulSign i j • (coadjointRepDelta 𝒜 δ y (omegaDelta z x) +
        omegaDelta y (bracket 𝒜 z x) + chiDelta 𝒜 ℋ B_H lam y (lam z x)) +
      koszulSign j k • (coadjointRepDelta 𝒜 δ z (omegaDelta x y) +
        omegaDelta z (bracket 𝒜 x y) + chiDelta 𝒜 ℋ B_H lam z (lam x y)) = 0 :=
  hctx.2.2.2.2.2.2.2.1 hx hy hz
theorem IsDoubleExtContext.superCyclic {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) {i j k : ZMod 2} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    omegaDelta x y z = koszulSign (j + k) i • omegaDelta y z x := hctx.2.2.2.2.2.2.2.2 hx hy hz

/-! ### Identities for $\chi_\delta$ and $\Phi_\delta$ in a $\delta$-context -/

private lemma koszulSign_lema1_signs (i j k l : ZMod 2) :
    koszulSign k (j + i + l) = koszulSign k (j + l) * koszulSign i k ∧
    -(koszulSign i j * koszulSign k (j + (l + i)) * koszulSign (j + k) i) =
      -koszulSign k (j + l) ∧
    koszulSign i (j + l) * koszulSign (i + k) (j + l) = koszulSign k (j + l) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
    decide

private lemma koszulSign_lema2_cyc (i j k l : ZMod 2) :
    (koszulSign l k * koszulSign i k) * koszulSign k i = koszulSign l k ∧
    (koszulSign l k * koszulSign i k) * koszulSign i j = koszulSign l k * koszulSign i (j + k) ∧
    (koszulSign l k * koszulSign i k) * koszulSign j k = koszulSign l k * koszulSign k (i + j) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
    decide

private lemma koszulSign_lema2_terms (i j k l : ZMod 2) :
    koszulSign (l + j) k * (koszulSign (i + k) j * koszulSign i k) =
      koszulSign l k * koszulSign i (j + k) ∧
    koszulSign i j * (koszulSign (l + i) k * koszulSign (j + k) i) = koszulSign l k ∧
    koszulSign i (j + l) * (koszulSign l (i + k) * koszulSign i k) =
      koszulSign l k * koszulSign i (j + k) ∧
    koszulSign i j * (koszulSign j (i + l) * koszulSign l (j + k)) = koszulSign l k ∧
    koszulSign k (i + j + l) = koszulSign l k * koszulSign k (i + j) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one l with rfl | rfl <;>
    decide

private lemma koszulSign_cocycle_signs (i j k p : ZMod 2) :
    (koszulSign p (i + j + k) * koszulSign i k) * koszulSign (i + j) k =
      koszulSign j k * koszulSign p (k + (i + j)) ∧
    koszulSign p (i + j + k) * koszulSign i k = koszulSign k i * koszulSign p (i + (j + k)) ∧
    koszulSign p (i + j + k) * koszulSign i k * koszulSign p i *
        (koszulSign i (j + p) * koszulSign i k) =
      koszulSign i j * koszulSign p (j + (k + i)) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl <;>
    decide

private lemma four_term_add_split {M : Type*} [AddCommGroup M] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : M) :
    (a₁ + a₂) + (b₁ + b₂) - (c₁ + c₂) - (d₁ + d₂) = (a₁ + b₁ - c₁ - d₁) + (a₂ + b₂ - c₂ - d₂) := by
  abel

private lemma six_term_add_split {M : Type*} [AddCommGroup M]
    (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : M) :
    (a₁ + a₂) - (b₁ + b₂) + (c₁ + c₂) - (d₁ + d₂) + (e₁ + e₂) + (f₁ + f₂) =
    (a₁ - b₁ + c₁ - d₁ + e₁ + f₁) + (a₂ - b₂ + c₂ - d₂ + e₂ + f₂) := by abel

/-- First compatibility identity (equation `lema 1`) for `chiDelta` and `phiDelta` in a
$\delta$-context of generalized double extension when `B_H` is invariant. -/
theorem doubleExtContext_lema_1 {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBhom : IsHomogeneousForm ℋ δ B_H) {i j : ZMod 2} {x : A} {u : H}
    (hx : x ∈ 𝒜 i) (hu : u ∈ ℋ j) (v : H) :
    phiDelta 𝒜 ℋ B_H rho (rho x u) v + koszulSign i j • phiDelta 𝒜 ℋ B_H rho u (rho x v) -
      coadjointRepDelta 𝒜 δ x (phiDelta 𝒜 ℋ B_H rho u v) -
      chiDelta 𝒜 ℋ B_H lam x (bracket ℋ u v) = 0 := by
  have hhom : ∀ {l : ZMod 2} {w : H}, w ∈ ℋ l →
      phiDelta 𝒜 ℋ B_H rho (rho x u) w + koszulSign i j • phiDelta 𝒜 ℋ B_H rho u (rho x w) -
        coadjointRepDelta 𝒜 δ x (phiDelta 𝒜 ℋ B_H rho u w) -
        chiDelta 𝒜 ℋ B_H lam x (bracket ℋ u w) = 0 := fun {l w} hw ↦ by
    refine linearMap_ext_of_mem (R := R) 𝒜 fun k z hz ↦ ?_
    have hphi_mem : phiDelta 𝒜 ℋ B_H rho u w ∈ dualGrading (parityShift δ 𝒜) (j + l) := by
      simpa only [add_zero] using (mem_bilinHomGrading_iff.mp (isHomogeneous_phiDelta 𝒜 ℋ hBhom
        (fun {p} {a} ha ↦ (hctx.isLieSuperderivation ha).isHomogeneous))) j l u w hu hw
    simp only [LinearMap.sub_apply, LinearMap.add_apply, units_smul_linearMap_apply,
      LinearMap.zero_apply]
    rw [phiDelta_apply_of_mem 𝒜 ℋ hz ((hctx.isLieSuperderivation hx).map_mem hu) hw,
      phiDelta_apply_of_mem 𝒜 ℋ hz hu ((hctx.isLieSuperderivation hx).map_mem hw),
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hx hphi_mem z,
      phiDelta_apply_of_mem 𝒜 ℋ (bracket_mem_grading hx hz) hu hw,
      chiDelta_apply_of_mem 𝒜 ℋ x (bracket_mem_grading hu hw) hz]
    have hskew2 : B_H (rho z u) (rho x w) =
        -(koszulSign (j + k) i • B_H (rho x (rho z u)) w) := by
      rw [(hctx.isBilinSkewSuper hx).skew_apply ((hctx.isLieSuperderivation hz).map_mem hu) w,
        smul_neg, neg_neg, smul_smul, koszulSign_mul_self, one_smul]
    have hdeh1 : B_H (rho x (rho z u) - koszulSign i k • rho z (rho x u) -
        rho (bracket 𝒜 x z) u) w = B_H (bracket ℋ (lam x z) u) w := by
      have h := LinearMap.congr_fun (hctx.deh1 hx hz) u
      rw [LinearMap.sub_apply, supercommutator_linearMap_apply] at h
      exact congrArg (fun a ↦ B_H a w) h
    simp only [map_sub, map_units_smul, LinearMap.sub_apply, units_smul_linearMap_apply] at hdeh1
    rw [hskew2, (isInvariantForm_iff ℋ).mp hBinv (lam x z) u w] at *
    have htarget : B_H (rho x (rho z u)) w =
        koszulSign i k • B_H (rho z (rho x u)) w + B_H (rho (bracket 𝒜 x z) u) w +
          B_H (lam x z) (bracket ℋ u w) := by
      rw [eq_add_of_sub_eq (eq_add_of_sub_eq hdeh1)]; abel
    rw [htarget]
    simp only [smul_add, smul_neg, smul_smul, sub_neg_eq_add, ← mul_assoc]
    obtain ⟨hs1, hs2, hs3⟩ := koszulSign_lema1_signs i j k l
    rw [hs1, neg_inj.mp hs2, hs3, koszulSign_comm (j + l) k]; abel
  rw [← proj_zero_add_proj_one ℋ v]
  simp only [map_add, smul_add]
  rw [four_term_add_split, hhom (proj_mem ℋ 0 v), hhom (proj_mem ℋ 1 v), add_zero]

/-- Second compatibility identity (equation `lema 2`) for `chiDelta` and `phiDelta` in a
$\delta$-context of generalized double extension. -/
theorem doubleExtContext_lema_2 {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta)
    (hBhom : IsHomogeneousForm ℋ δ B_H) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (u : H) :
    chiDelta 𝒜 ℋ B_H lam (bracket 𝒜 x y) u - chiDelta 𝒜 ℋ B_H lam x (rho y u) +
      koszulSign i j • chiDelta 𝒜 ℋ B_H lam y (rho x u) -
      coadjointRepDelta 𝒜 δ x (chiDelta 𝒜 ℋ B_H lam y u) +
      koszulSign i j • coadjointRepDelta 𝒜 δ y (chiDelta 𝒜 ℋ B_H lam x u) +
      phiDelta 𝒜 ℋ B_H rho (lam x y) u = 0 := by
  have hhom : ∀ {l : ZMod 2} {w : H}, w ∈ ℋ l →
      chiDelta 𝒜 ℋ B_H lam (bracket 𝒜 x y) w - chiDelta 𝒜 ℋ B_H lam x (rho y w) +
        koszulSign i j • chiDelta 𝒜 ℋ B_H lam y (rho x w) -
        coadjointRepDelta 𝒜 δ x (chiDelta 𝒜 ℋ B_H lam y w) +
        koszulSign i j • coadjointRepDelta 𝒜 δ y (chiDelta 𝒜 ℋ B_H lam x w) +
        phiDelta 𝒜 ℋ B_H rho (lam x y) w = 0 := fun {l w} hw ↦ by
    refine linearMap_ext_of_mem (R := R) 𝒜 fun k z hz ↦ ?_
    have hchi_even := isHomogeneous_chiDelta 𝒜 ℋ hBhom
      (fun {p} {q} {a} {b} ha hb ↦ hctx.lam_mem ha hb)
    have hchi_yw : chiDelta 𝒜 ℋ B_H lam y w ∈ dualGrading (parityShift δ 𝒜) (j + l) := by
      simpa only [add_zero] using (mem_bilinHomGrading_iff.mp hchi_even) j l y w hy hw
    have hchi_xw : chiDelta 𝒜 ℋ B_H lam x w ∈ dualGrading (parityShift δ 𝒜) (i + l) := by
      simpa only [add_zero] using (mem_bilinHomGrading_iff.mp hchi_even) i l x w hx hw
    simp only [LinearMap.add_apply, LinearMap.sub_apply, units_smul_linearMap_apply,
      LinearMap.zero_apply]
    rw [chiDelta_apply_of_mem 𝒜 ℋ (bracket 𝒜 x y) hw hz,
      chiDelta_apply_of_mem 𝒜 ℋ x ((hctx.isLieSuperderivation hy).map_mem hw) hz,
      chiDelta_apply_of_mem 𝒜 ℋ y ((hctx.isLieSuperderivation hx).map_mem hw) hz,
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hx hchi_yw z,
      chiDelta_apply_of_mem 𝒜 ℋ y hw (bracket_mem_grading hx hz),
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hy hchi_xw z,
      chiDelta_apply_of_mem 𝒜 ℋ x hw (bracket_mem_grading hy hz),
      phiDelta_apply_of_mem 𝒜 ℋ hz (hctx.lam_mem hx hy) hw]
    have hskew_y : B_H (lam x z) (rho y w) =
        -(koszulSign (i + k) j • B_H (rho y (lam x z)) w) := by
      rw [(hctx.isBilinSkewSuper hy).skew_apply (hctx.lam_mem hx hz) w, smul_neg, neg_neg,
        smul_smul, koszulSign_mul_self, one_smul]
    have hskew_x : B_H (lam y z) (rho x w) =
        -(koszulSign (j + k) i • B_H (rho x (lam y z)) w) := by
      rw [(hctx.isBilinSkewSuper hx).skew_apply (hctx.lam_mem hy hz) w, smul_neg, neg_neg,
        smul_smul, koszulSign_mul_self, one_smul]
    rw [hskew_y, hskew_x, hctx.lam_skew hx hz, bracket_skew hx hz, map_neg, map_neg,
      map_units_smul, map_units_smul, map_neg, map_units_smul, map_neg, map_units_smul,
      LinearMap.neg_apply, LinearMap.neg_apply, units_smul_linearMap_apply,
      units_smul_linearMap_apply]
    have hcyc := congrArg (fun a ↦ (koszulSign l k * koszulSign i k) • B_H a w) (hctx.deh2 hx hy hz)
    rw [map_zero, LinearMap.zero_apply, smul_zero] at hcyc
    simp only [map_add, map_units_smul, LinearMap.add_apply, units_smul_linearMap_apply,
      smul_add, smul_smul] at hcyc
    obtain ⟨ha1, ha2, ha3⟩ := koszulSign_lema2_cyc i j k l
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := koszulSign_lema2_terms i j k l
    rw [ha1, ha2, ha3] at hcyc
    simp only [smul_neg, smul_smul, sub_neg_eq_add, neg_neg]
    rw [hc1, hc2, hc3, hc4, hc5, ← hcyc, hctx.lam_skew (bracket_mem_grading hx hy) hz, map_neg,
      map_units_smul, LinearMap.neg_apply, units_smul_linearMap_apply, smul_neg,
      neg_neg, smul_smul, koszulSign_comm (i + j) k, add_comm i j]
    abel
  rw [← proj_zero_add_proj_one ℋ u]
  simp only [map_add, smul_add]
  rw [six_term_add_split, hhom (proj_mem ℋ 0 u), hhom (proj_mem ℋ 1 u), add_zero]

/-- `phiDelta 𝒜 ℋ B_H rho` is a 2-cocycle of `(H, ℋ)` with values in the trivial module
`(P_δ(A))^*` (equation `Phi es cociclo`). -/
theorem doubleExtContext_phiDelta_cocycle {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H)
    {i j k : ZMod 2} {u v w : H} (hu : u ∈ ℋ i) (hv : v ∈ ℋ j) (hw : w ∈ ℋ k) :
    koszulSign k i • phiDelta 𝒜 ℋ B_H rho u (bracket ℋ v w) +
      koszulSign i j • phiDelta 𝒜 ℋ B_H rho v (bracket ℋ w u) +
      koszulSign j k • phiDelta 𝒜 ℋ B_H rho w (bracket ℋ u v) = 0 := by
  refine linearMap_ext_of_mem (R := R) 𝒜 fun p x hx ↦ ?_
  simp only [LinearMap.add_apply, units_smul_linearMap_apply, LinearMap.zero_apply]
  rw [phiDelta_apply_of_mem 𝒜 ℋ hx hu (bracket_mem_grading hv hw),
    phiDelta_apply_of_mem 𝒜 ℋ hx hv (bracket_mem_grading hw hu),
    phiDelta_apply_of_mem 𝒜 ℋ hx hw (bracket_mem_grading hu hv)]
  have hleib := congrArg (fun a ↦ (koszulSign p (i + j + k) * koszulSign i k) • B_H a w)
    ((hctx.isLieSuperderivation hx).leibniz hu v)
  simp only [map_add, map_units_smul, LinearMap.add_apply, units_smul_linearMap_apply,
    smul_add, smul_smul] at hleib
  have h1 : B_H (rho x (bracket ℋ u v)) w =
      -(koszulSign (i + j) k • B_H (rho x w) (bracket ℋ u v)) := by
    rw [(hctx.isBilinSkewSuper hx).skew_apply (bracket_mem_grading hu hv) w,
      hBsym.swap (bracket_mem_grading hu hv) ((hctx.isLieSuperderivation hx).map_mem hw),
      smul_smul, ← koszulSign_add_right, add_comm k p, ← add_assoc p p k, zmod2_add_self,
      zero_add]
  rw [h1, (isInvariantForm_iff ℋ).mp hBinv (rho x u) v w,
    hBinv.bracket_right_neg hu ((hctx.isLieSuperderivation hx).map_mem hv) w,
    bracket_skew hu hw, map_neg, map_units_smul (B_H (rho x v))] at hleib
  simp only [smul_neg, smul_smul, neg_neg] at hleib
  obtain ⟨hs1, hs2, hs3⟩ := koszulSign_cocycle_signs i j k p
  rw [hs1, hs3, hs2] at hleib
  have hleib' :
      koszulSign k i • koszulSign p (i + (j + k)) • B_H (rho x u) (bracket ℋ v w) +
        koszulSign i j • koszulSign p (j + (k + i)) • B_H (rho x v) (bracket ℋ w u) =
      -(koszulSign j k • koszulSign p (k + (i + j)) • B_H (rho x w) (bracket ℋ u v)) := by
    simp only [smul_smul]; exact hleib.symm
  rw [hleib']
  abel

/-- Combined Lemma 2.1 (`lema contexto`): every $\delta$-context of generalized double extension
satisfies equations `lema 1`, `lema 2`, and `Phi es cociclo`. -/
theorem doubleExtContext_lemma {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    (∀ {i j : ZMod 2} {x : A} {u : H}, x ∈ 𝒜 i → u ∈ ℋ j → ∀ v : H,
      phiDelta 𝒜 ℋ B_H rho (rho x u) v + koszulSign i j • phiDelta 𝒜 ℋ B_H rho u (rho x v) -
        coadjointRepDelta 𝒜 δ x (phiDelta 𝒜 ℋ B_H rho u v) -
        chiDelta 𝒜 ℋ B_H lam x (bracket ℋ u v) = 0) ∧
    (∀ {i j : ZMod 2} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → ∀ u : H,
      chiDelta 𝒜 ℋ B_H lam (bracket 𝒜 x y) u - chiDelta 𝒜 ℋ B_H lam x (rho y u) +
        koszulSign i j • chiDelta 𝒜 ℋ B_H lam y (rho x u) -
        coadjointRepDelta 𝒜 δ x (chiDelta 𝒜 ℋ B_H lam y u) +
        koszulSign i j • coadjointRepDelta 𝒜 δ y (chiDelta 𝒜 ℋ B_H lam x u) +
        phiDelta 𝒜 ℋ B_H rho (lam x y) u = 0) ∧
    (∀ {i j k : ZMod 2} {u v w : H}, u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
      koszulSign k i • phiDelta 𝒜 ℋ B_H rho u (bracket ℋ v w) +
        koszulSign i j • phiDelta 𝒜 ℋ B_H rho v (bracket ℋ w u) +
        koszulSign j k • phiDelta 𝒜 ℋ B_H rho w (bracket ℋ u v) = 0) :=
  ⟨fun hx hu v ↦ doubleExtContext_lema_1 hctx hBinv hBhom hx hu v,
   fun hx hy u ↦ doubleExtContext_lema_2 hctx hBhom hx hy u,
   fun hu hv hw ↦ doubleExtContext_phiDelta_cocycle hctx hBinv hBsym hu hv hw⟩

end DoubleExtContext

/-! ### Generalized double extension Lie superalgebra (Theorem 2.2, Part I) -/

section DoubleExtGradingDef

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]

/-- The `ZMod 2`-grading on the generalized double extension
`A × (H × Module.Dual R A)` given by `𝒜 ⊕ (ℋ ⊕ (P_δ(A))^*)`. -/
@[expose, nolint defsWithUnderscore]
def doubleExtGrading (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    (δ : ZMod 2) (i : ZMod 2) : Submodule R (A × (H × Module.Dual R A)) :=
  sumGrading 𝒜 (sumGrading ℋ (dualGrading (parityShift δ 𝒜))) i

theorem doubleExtGrading_def (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    (δ : ZMod 2) (i : ZMod 2) :
    doubleExtGrading 𝒜 ℋ δ i = sumGrading 𝒜 (sumGrading ℋ (dualGrading (parityShift δ 𝒜))) i := by
  rfl

@[simp, grind =] theorem mem_doubleExtGrading_iff {𝒜 : ZMod 2 → Submodule R A}
    {ℋ : ZMod 2 → Submodule R H} {δ i : ZMod 2} {z : A × (H × Module.Dual R A)} :
    z ∈ doubleExtGrading 𝒜 ℋ δ i ↔
      z.1 ∈ 𝒜 i ∧ z.2.1 ∈ ℋ i ∧ z.2.2 ∈ dualGrading (parityShift δ 𝒜) i :=
  Iff.rfl

/-- Canonical direct-sum decomposition of `A × (H × Module.Dual R A)` along
`doubleExtGrading 𝒜 ℋ δ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instDecompositionDoubleExtGrading (𝒜 : ZMod 2 → Submodule R A)
    (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
    (δ : ZMod 2) : DirectSum.Decomposition (doubleExtGrading 𝒜 ℋ δ) :=
  instDecompositionSumGrading 𝒜 (sumGrading ℋ (dualGrading (parityShift δ 𝒜)))

end DoubleExtGradingDef

section DoubleExtMaps

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]

/-- The central-extension bracket `[u + P_δ(α), v + P_δ(β)]' = [u, v]_H + Φ_δ(u, v)` on
`H × Module.Dual R A`. -/
@[nolint defsWithUnderscore]
def doubleExtInnerBracket [LieSuperalgebra R ℋ] (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) :
    (H × Module.Dual R A) →ₗ[R] (H × Module.Dual R A) →ₗ[R] (H × Module.Dual R A) :=
  LinearMap.mk₂ R (fun z₁ z₂ ↦ (bracket ℋ z₁.1 z₂.1, phiDelta 𝒜 ℋ B_H rho z₁.1 z₂.1))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

theorem doubleExtInnerBracket_def [LieSuperalgebra R ℋ] (B_H : LinearMap.BilinForm R H)
    (rho : A →ₗ[R] H →ₗ[R] H) (z₁ z₂ : H × Module.Dual R A) :
    doubleExtInnerBracket 𝒜 ℋ B_H rho z₁ z₂ =
      (bracket ℋ z₁.1 z₂.1, phiDelta 𝒜 ℋ B_H rho z₁.1 z₂.1) := by rfl

@[simp, grind =] theorem doubleExtInnerBracket_apply [LieSuperalgebra R ℋ]
    (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) (z₁ z₂ : H × Module.Dual R A) :
    doubleExtInnerBracket 𝒜 ℋ B_H rho z₁ z₂ =
      (bracket ℋ z₁.1 z₂.1, phiDelta 𝒜 ℋ B_H rho z₁.1 z₂.1) := by rfl

/-- The action `Θ(x)(u, α) = (ρ(x)(u), ad_δ^*(x)(α) + χ_δ(x, u))` of `A` on
`H × Module.Dual R A` (equation `teorema DEX1`). -/
@[nolint defsWithUnderscore] noncomputable def doubleExtTheta [LieSuperalgebra R 𝒜] (δ : ZMod 2)
    (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) (lam : A →ₗ[R] A →ₗ[R] H) :
    A →ₗ[R] (H × Module.Dual R A) →ₗ[R] (H × Module.Dual R A) :=
  LinearMap.mk₂ R
    (fun x z ↦ (rho x z.1, coadjointRepDelta 𝒜 δ x z.2 + chiDelta 𝒜 ℋ B_H lam x z.1))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [map_add, LinearMap.add_apply, Prod.snd_add]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [map_smul, LinearMap.smul_apply, Prod.smul_snd, smul_add]))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]))

theorem doubleExtTheta_def [LieSuperalgebra R 𝒜] (δ : ZMod 2)
    (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) (lam : A →ₗ[R] A →ₗ[R] H)
    (x : A) (z : H × Module.Dual R A) :
    doubleExtTheta 𝒜 ℋ δ B_H rho lam x z =
      (rho x z.1, coadjointRepDelta 𝒜 δ x z.2 + chiDelta 𝒜 ℋ B_H lam x z.1) := by rfl

@[simp, grind =] theorem doubleExtTheta_apply [LieSuperalgebra R 𝒜] (δ : ZMod 2)
    (B_H : LinearMap.BilinForm R H) (rho : A →ₗ[R] H →ₗ[R] H) (lam : A →ₗ[R] A →ₗ[R] H)
    (x : A) (z : H × Module.Dual R A) :
    doubleExtTheta 𝒜 ℋ δ B_H rho lam x z =
      (rho x z.1, coadjointRepDelta 𝒜 δ x z.2 + chiDelta 𝒜 ℋ B_H lam x z.1) := by rfl

end DoubleExtMaps

section DoubleExtAlgebra

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable {𝒜 : ZMod 2 → Submodule R A} {ℋ : ZMod 2 → Submodule R H}
variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
variable [LieSuperalgebra R 𝒜] [LieSuperalgebra R ℋ]

/-- The cocycle `Λ(x, y) = (λ(x, y), ω_δ(x, y))` from `A × A` into `H × Module.Dual R A`. -/
@[nolint defsWithUnderscore] def doubleExtLambda (lam : A →ₗ[R] A →ₗ[R] H)
    (omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A) :
    A →ₗ[R] A →ₗ[R] (H × Module.Dual R A) :=
  LinearMap.mk₂ R (fun x y ↦ (lam x y, omegaDelta x y))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))

theorem doubleExtLambda_def (lam : A →ₗ[R] A →ₗ[R] H)
    (omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A) (x y : A) :
    doubleExtLambda lam omegaDelta x y = (lam x y, omegaDelta x y) := by rfl

@[simp, grind =] theorem doubleExtLambda_apply (lam : A →ₗ[R] A →ₗ[R] H)
    (omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A) (x y : A) :
    doubleExtLambda lam omegaDelta x y = (lam x y, omegaDelta x y) := by rfl

/-- The central extension Lie superalgebra structure on `(H × Module.Dual R A, ℋ ⊕ (P_δ(A))^*)`
induced by the 2-cocycle `phiDelta`. -/
@[instance_reducible, nolint defsWithUnderscore] def doubleExtInnerLieSuperalgebra {δ : ZMod 2}
    {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    LieSuperalgebra R (sumGrading ℋ (dualGrading (parityShift δ 𝒜))) where
  bracket := doubleExtInnerBracket 𝒜 ℋ B_H rho
  bracket_mem_grading := fun {i j z₁ z₂} hz₁ hz₂ ↦ by
    rcases z₁ with ⟨u, α⟩; rcases z₂ with ⟨v, β⟩
    rcases mem_sumGrading_iff.mp hz₁ with ⟨hu, _⟩; rcases mem_sumGrading_iff.mp hz₂ with ⟨hv, _⟩
    have hphi := isHomogeneous_phiDelta 𝒜 ℋ hBhom
      (fun {p} {a} ha ↦ (hctx.isLieSuperderivation ha).isHomogeneous)
    have hmem : phiDelta 𝒜 ℋ B_H rho u v ∈ dualGrading (parityShift δ 𝒜) (i + j) := by
      simpa only [add_zero] using (mem_bilinHomGrading_iff.mp hphi) i j u v hu hv
    exact ⟨bracket_mem_grading hu hv, hmem⟩
  bracket_skew := fun {i j z₁ z₂} hz₁ hz₂ ↦ by
    rcases mem_sumGrading_iff.mp hz₁ with ⟨hu, _⟩; rcases mem_sumGrading_iff.mp hz₂ with ⟨hv, _⟩
    exact Prod.ext (bracket_skew hu hv)
      (phiDelta_skew 𝒜 ℋ hBsym (fun {p} {a} ha ↦ hctx.isBilinSkewSuper ha) hu hv)
  bracket_jacobi := fun {i j z₁ z₂} z₃ hz₁ hz₂ ↦ by
    rcases mem_sumGrading_iff.mp hz₁ with ⟨hu, _⟩; rcases mem_sumGrading_iff.mp hz₂ with ⟨hv, _⟩
    have hhom : ∀ {k : ZMod 2} {w : H}, w ∈ ℋ k →
        phiDelta 𝒜 ℋ B_H rho z₁.1 (bracket ℋ z₂.1 w) =
          phiDelta 𝒜 ℋ B_H rho (bracket ℋ z₁.1 z₂.1) w +
            koszulSign i j • phiDelta 𝒜 ℋ B_H rho z₂.1 (bracket ℋ z₁.1 w) := fun {k w} hw ↦ by
      have hcyc := congrArg (fun a ↦ koszulSign i k • a)
        (doubleExtContext_phiDelta_cocycle hctx hBinv hBsym hu hv hw)
      simp only [smul_add, smul_zero, smul_smul] at hcyc
      have hsk0 : (koszulSign i k * koszulSign k i) •
          phiDelta 𝒜 ℋ B_H rho z₁.1 (bracket ℋ z₂.1 w) =
          phiDelta 𝒜 ℋ B_H rho z₁.1 (bracket ℋ z₂.1 w) := by
        rw [koszulSign_comm k i, koszulSign_mul_self, one_smul]
      have hsk1 : (koszulSign i k * koszulSign i j) •
          phiDelta 𝒜 ℋ B_H rho z₂.1 (bracket ℋ w z₁.1) =
          -(koszulSign i j • phiDelta 𝒜 ℋ B_H rho z₂.1 (bracket ℋ z₁.1 w)) := by
        rw [bracket_skew hw hu, map_neg, map_units_smul, smul_neg, smul_smul,
          mul_right_comm, koszulSign_comm k i, koszulSign_mul_self, one_mul]
      have hsk2 : (koszulSign i k * koszulSign j k) •
          phiDelta 𝒜 ℋ B_H rho w (bracket ℋ z₁.1 z₂.1) =
          -phiDelta 𝒜 ℋ B_H rho (bracket ℋ z₁.1 z₂.1) w := by
        rw [phiDelta_skew 𝒜 ℋ hBsym (fun {p} {a} ha ↦ hctx.isBilinSkewSuper ha) hw
            (bracket_mem_grading hu hv),
          smul_neg, smul_smul, koszulSign_add_right, koszulSign_comm k i, ← mul_assoc,
          mul_right_comm (koszulSign i k), koszulSign_mul_self, one_mul, koszulSign_comm k j,
          koszulSign_mul_self, one_smul]
      rw [hsk0, hsk1, hsk2] at hcyc
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hcyc]; abel)
    refine Prod.ext (bracket_jacobi z₃.1 hu hv) ?_
    change phiDelta 𝒜 ℋ B_H rho z₁.1 (bracket ℋ z₂.1 z₃.1) =
      phiDelta 𝒜 ℋ B_H rho (bracket ℋ z₁.1 z₂.1) z₃.1 +
        koszulSign i j • phiDelta 𝒜 ℋ B_H rho z₂.1 (bracket ℋ z₁.1 z₃.1)
    rw [← proj_zero_add_proj_one ℋ z₃.1]
    simp only [map_add, smul_add, hhom (proj_mem ℋ 0 z₃.1), hhom (proj_mem ℋ 1 z₃.1)]
    abel

/-- For `x ∈ 𝒜 i`, `doubleExtTheta 𝒜 ℋ δ B_H rho lam x` is a parity-`i` Lie superderivation of
`doubleExtInnerLieSuperalgebra`. -/
theorem isLieSuperderivation_doubleExtTheta {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
    let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
    IsLieSuperderivation (sumGrading ℋ (dualGrading (parityShift δ 𝒜))) i
      (doubleExtTheta 𝒜 ℋ δ B_H rho lam x) := by
  let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
  rw [isLieSuperderivation_iff]
  refine ⟨isHomogeneous_def.mpr fun j z hz ↦ ?_, fun j z₁ hz₁ z₂ ↦ ?_⟩
  · rcases mem_sumGrading_iff.mp hz with ⟨hu, hα⟩
    have hchi := isHomogeneous_chiDelta 𝒜 ℋ hBhom
      (fun {p} {q} {a} {b} ha hb ↦ hctx.lam_mem ha hb)
    have hchi_mem : chiDelta 𝒜 ℋ B_H lam x z.1 ∈ dualGrading (parityShift δ 𝒜) (j + i) := by
      rw [add_comm j i]
      simpa only [add_zero] using (mem_bilinHomGrading_iff.mp hchi) i j x z.1 hx hu
    exact ⟨(hctx.isLieSuperderivation hx).map_mem hu,
      add_mem ((isHomogeneous_coadjointRepDelta 𝒜 hx).map_mem hα) hchi_mem⟩
  · rcases mem_sumGrading_iff.mp hz₁ with ⟨hu, _⟩
    refine Prod.ext ((hctx.isLieSuperderivation hx).leibniz hu z₂.1) ?_
    change coadjointRepDelta 𝒜 δ x (phiDelta 𝒜 ℋ B_H rho z₁.1 z₂.1) +
        chiDelta 𝒜 ℋ B_H lam x (bracket ℋ z₁.1 z₂.1) =
      phiDelta 𝒜 ℋ B_H rho (rho x z₁.1) z₂.1 +
        koszulSign i j • phiDelta 𝒜 ℋ B_H rho z₁.1 (rho x z₂.1)
    have h1 := doubleExtContext_lema_1 hctx hBinv hBhom hx hu z₂.1
    rw [sub_sub] at h1
    exact (sub_eq_zero.mp h1).symm

/-- `(doubleExtTheta, doubleExtLambda)` satisfies all compatibility conditions of a generalized
semi-direct product of `H × Module.Dual R A` by `A` (equations `teorema DEX2` and
`teorema DEX3`). -/
theorem isGenSemiDirectCompat_doubleExt {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
    IsGenSemiDirectCompat 𝒜 (sumGrading ℋ (dualGrading (parityShift δ 𝒜)))
      (doubleExtTheta 𝒜 ℋ δ B_H rho lam) (doubleExtLambda lam omegaDelta) := by
  let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
  rw [isGenSemiDirectCompat_iff]
  refine ⟨fun i x hx ↦ isLieSuperderivation_doubleExtTheta hctx hBinv hBsym hBhom hx,
    fun i j x y hx hy ↦ ⟨hctx.lam_mem hx hy, hctx.omegaDelta_mem hx hy⟩,
    fun i j x y hx hy ↦ Prod.ext (hctx.lam_skew hx hy) (hctx.omegaDelta_skew hx hy),
    fun i j x y hx hy ↦ LinearMap.ext fun z ↦ ?_,
    fun i j k x y w hx hy hw ↦ ?_⟩
  · refine Prod.ext (LinearMap.congr_fun (hctx.deh1 hx hy) z.1) ?_
    simp only [LinearMap.sub_apply, supercommutator_linearMap_apply, doubleExtTheta_apply,
      Prod.snd_sub, doubleExtLambda_apply]
    have hcad := LinearMap.congr_fun (coadjointRepDelta_bracket 𝒜 δ hx hy) z.2
    simp only [supercommutator_linearMap_apply] at hcad
    have h2 := doubleExtContext_lema_2 hctx hBhom hx hy z.1
    change coadjointRepDelta 𝒜 δ x (coadjointRepDelta 𝒜 δ y z.2 + chiDelta 𝒜 ℋ B_H lam y z.1) +
        chiDelta 𝒜 ℋ B_H lam x (rho y z.1) -
        koszulSign i j •
          (coadjointRepDelta 𝒜 δ y (coadjointRepDelta 𝒜 δ x z.2 + chiDelta 𝒜 ℋ B_H lam x z.1) +
            chiDelta 𝒜 ℋ B_H lam y (rho x z.1)) -
        (coadjointRepDelta 𝒜 δ (bracket 𝒜 x y) z.2 +
          chiDelta 𝒜 ℋ B_H lam (bracket 𝒜 x y) z.1) =
      phiDelta 𝒜 ℋ B_H rho (lam x y) z.1
    rw [map_add, map_add, smul_add, smul_add, hcad]
    apply eq_of_sub_eq_zero
    rw [← neg_eq_zero, ← h2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    abel
  · have h1 := hctx.deh2 hx hy hw
    have h2 := hctx.deh3 hx hy hw
    simp only [doubleExtTheta_apply, doubleExtLambda_apply, Prod.mk_add_mk, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · rw [koszulSign_comm i k, koszulSign_comm j i, koszulSign_comm k j]; exact h1
    · change _ = (0 : Module.Dual R A)
      rw [koszulSign_comm i k, koszulSign_comm j i, koszulSign_comm k j]
      dsimp only
      rw [add_right_comm ((coadjointRepDelta 𝒜 δ x) _) _ _,
        add_right_comm ((coadjointRepDelta 𝒜 δ y) _) _ _,
        add_right_comm ((coadjointRepDelta 𝒜 δ w) _) _ _]
      exact h2

/-- The generalized double extension Lie superalgebra structure on
`A × (H × Module.Dual R A)` graded by `doubleExtGrading 𝒜 ℋ δ`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def doubleExtLieSuperalgebra {δ : ZMod 2}
    {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    LieSuperalgebra R (doubleExtGrading 𝒜 ℋ δ) :=
  let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
  genSemiDirectLieSuperalgebra (isGenSemiDirectCompat_doubleExt hctx hBinv hBsym hBhom)

private theorem doubleExtInnerLieSuperalgebra_bracket {δ : ZMod 2}
    {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    (z₁ z₂ : H × Module.Dual R A) :
    (doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom).bracket z₁ z₂ =
      (bracket ℋ z₁.1 z₂.1, phiDelta 𝒜 ℋ B_H rho z₁.1 z₂.1) := by rfl

private theorem doubleExtLieSuperalgebra_bracket {δ : ZMod 2}
    {B_H : LinearMap.BilinForm R H} {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    (z₁ z₂ : A × (H × Module.Dual R A)) :
    let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket z₁ z₂ =
      genSemiDirectBracket 𝒜 (sumGrading ℋ (dualGrading (parityShift δ 𝒜)))
        (doubleExtTheta 𝒜 ℋ δ B_H rho lam) (doubleExtLambda lam omegaDelta) z₁ z₂ := by
  let _ := doubleExtInnerLieSuperalgebra hctx hBinv hBsym hBhom
  exact LinearMap.congr_fun (LinearMap.congr_fun (genSemiDirectLieSuperalgebra_bracket
    (isGenSemiDirectCompat_doubleExt hctx hBinv hBsym hBhom)) z₁) z₂

/-- Explicit brackets on the components `A`, `H`, `(P_δ(A))^*` in the generalized double
extension (equation `corchete en doble extension`). -/
theorem doubleExtBracket_aa {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) (x y : A) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (x, (0, 0)) (y, (0, 0)) =
      (bracket 𝒜 x y, (lam x y, omegaDelta x y)) := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]
theorem doubleExtBracket_ah {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) (x : A) (u : H) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (x, (0, 0)) (0, (u, 0)) =
      (0, (rho x u, chiDelta 𝒜 ℋ B_H lam x u)) := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]
theorem doubleExtBracket_hh {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) (u v : H) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (0, (u, 0)) (0, (v, 0)) =
      (0, (bracket ℋ u v, phiDelta 𝒜 ℋ B_H rho u v)) := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]
theorem doubleExtBracket_adual {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    (x : A) (α : Module.Dual R A) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (x, (0, 0)) (0, (0, α)) =
      (0, (0, coadjointRepDelta 𝒜 δ x α)) := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]
theorem doubleExtBracket_hdual {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    (u : H) (α : Module.Dual R A) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (0, (u, 0)) (0, (0, α)) = 0 := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]
theorem doubleExtBracket_dualdual {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H)
    (α β : Module.Dual R A) :
    (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket (0, (0, α)) (0, (0, β)) = 0 := by
  rw [doubleExtLieSuperalgebra_bracket]; simp [doubleExtInnerLieSuperalgebra_bracket]

end DoubleExtAlgebra

/-! ### Invariant metric on the generalized double extension (Theorem 2.2, Part II) -/

section DoubleExtMetric

variable {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H]
variable (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
variable [DirectSum.Decomposition 𝒜]

/-- The parity-`δ` invariant metric on `A × (H × Module.Dual R A)` (repaired equation
`metrica invariante en doble extension`), defined by
`B((x, (u, α)), (y, (v, β))) = (-1)^(|x||P_δ(β)|) β(x) + B_H(u, v) + α(y)` on homogeneous
elements. -/
@[nolint defsWithUnderscore]
noncomputable def doubleExtBilinForm (δ : ZMod 2) (B_H : LinearMap.BilinForm R H) :
    LinearMap.BilinForm R (A × (H × Module.Dual R A)) :=
  have _ := ℋ
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦
      z₂.2.2 (proj 𝒜 0 z₁.1) +
        parityInvolution (dualGrading (parityShift δ 𝒜)) z₂.2.2 (proj 𝒜 1 z₁.1) +
        B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem doubleExtBilinForm_def (δ : ZMod 2) (B_H : LinearMap.BilinForm R H)
    (z₁ z₂ : A × (H × Module.Dual R A)) :
    doubleExtBilinForm 𝒜 ℋ δ B_H z₁ z₂ =
      z₂.2.2 (proj 𝒜 0 z₁.1) +
        parityInvolution (dualGrading (parityShift δ 𝒜)) z₂.2.2 (proj 𝒜 1 z₁.1) +
        B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1 := by rfl

@[simp, grind =] theorem doubleExtBilinForm_apply (δ : ZMod 2)
    (B_H : LinearMap.BilinForm R H) (z₁ z₂ : A × (H × Module.Dual R A)) :
    doubleExtBilinForm 𝒜 ℋ δ B_H z₁ z₂ =
      z₂.2.2 (proj 𝒜 0 z₁.1) +
        parityInvolution (dualGrading (parityShift δ 𝒜)) z₂.2.2 (proj 𝒜 1 z₁.1) +
        B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1 := by rfl

/-- Homogeneous evaluation of `doubleExtBilinForm`: for `z₁ ∈ doubleExtGrading 𝒜 ℋ δ i` and
`z₂ ∈ doubleExtGrading 𝒜 ℋ δ j`,
`doubleExtBilinForm 𝒜 ℋ δ B_H z₁ z₂ = (-1)^(i*j) • z₂.2.2 z₁.1 + B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1`.
-/
theorem doubleExtBilinForm_apply_of_mem {δ i j : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {z₁ z₂ : A × (H × Module.Dual R A)}
    (hz₁ : z₁ ∈ doubleExtGrading 𝒜 ℋ δ i) (hz₂ : z₂ ∈ doubleExtGrading 𝒜 ℋ δ j) :
    doubleExtBilinForm 𝒜 ℋ δ B_H z₁ z₂ =
      koszulSign i j • z₂.2.2 z₁.1 + B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1 := by
  rcases mem_doubleExtGrading_iff.mp hz₁ with ⟨hx, _, _⟩
  rcases mem_doubleExtGrading_iff.mp hz₂ with ⟨_, _, hβ⟩
  rw [doubleExtBilinForm_apply]
  congr 2
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒜 hx, proj_of_mem_ne 𝒜 hx (by decide), map_zero, add_zero,
      koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne 𝒜 hx (by decide), proj_of_mem_same 𝒜 hx, map_zero, zero_add]
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [parityInvolution_of_mem_zero _ hβ, koszulSign_zero_right, one_smul]
    · rw [parityInvolution_of_mem_one _ hβ, LinearMap.neg_apply, koszulSign_one_one,
        Units.neg_smul, one_smul]

/-- `doubleExtBilinForm 𝒜 ℋ δ B_H` is homogeneous of parity `δ` with respect to
`doubleExtGrading 𝒜 ℋ δ`. -/
theorem isHomogeneousForm_doubleExtBilinForm {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    (hBhom : IsHomogeneousForm ℋ δ B_H) :
    IsHomogeneousForm (doubleExtGrading 𝒜 ℋ δ) δ (doubleExtBilinForm 𝒜 ℋ δ B_H) := by
  rw [isHomogeneousForm_iff]
  intro i j z₁ z₂ hz₁ hz₂ hij
  rcases mem_doubleExtGrading_iff.mp hz₁ with ⟨hx, hu, hα⟩
  rcases mem_doubleExtGrading_iff.mp hz₂ with ⟨hy, hv, hβ⟩
  rw [doubleExtBilinForm_apply_of_mem 𝒜 ℋ hz₁ hz₂]
  have h1 : z₂.2.2 z₁.1 = 0 := (mem_dualGrading_iff.mp hβ) z₁.1 (by
    rw [parityShift_apply]
    have hidx : j + 1 + δ = i := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one δ with rfl | rfl <;> revert hij <;> decide
    rwa [hidx])
  have h2 : B_H z₁.2.1 z₂.2.1 = 0 := hBhom.apply_eq_zero hu hv hij
  have h3 : z₁.2.2 z₂.1 = 0 := (mem_dualGrading_iff.mp hα) z₂.1 (by
    rw [parityShift_apply]
    have hidx : i + 1 + δ = j := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one δ with rfl | rfl <;> revert hij <;> decide
    rwa [hidx])
  rw [h1, h2, h3, smul_zero, add_zero, add_zero]

/-- `doubleExtBilinForm 𝒜 ℋ δ B_H` is super-symmetric whenever `B_H` is super-symmetric and
homogeneous of parity `δ`. -/
theorem isSuperSymmForm_doubleExtBilinForm {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    IsSuperSymmForm (doubleExtGrading 𝒜 ℋ δ) (doubleExtBilinForm 𝒜 ℋ δ B_H) := by
  rw [isSuperSymmForm_iff]
  intro i j z₁ z₂ hz₁ hz₂
  by_cases hij : i + j = δ
  · rcases mem_doubleExtGrading_iff.mp hz₁ with ⟨_, hu, _⟩
    rcases mem_doubleExtGrading_iff.mp hz₂ with ⟨_, hv, _⟩
    rw [doubleExtBilinForm_apply_of_mem 𝒜 ℋ hz₁ hz₂, doubleExtBilinForm_apply_of_mem 𝒜 ℋ hz₂ hz₁,
      hBsym.swap hu hv, smul_add, smul_add, smul_smul, koszulSign_comm i j, koszulSign_mul_self,
      one_smul]
    have hδ : koszulSign i j = 1 ∨ δ = 0 := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases eq_zero_or_eq_one δ with rfl | rfl <;> revert hij <;> decide
    rcases hδ with hk | rfl
    · rw [koszulSign_comm j i, hk, one_smul, one_smul]; abel
    · have hij' : i = j := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          revert hij <;> decide
      subst hij'; abel
  · rw [(isHomogeneousForm_iff _).mp (isHomogeneousForm_doubleExtBilinForm 𝒜 ℋ hBhom) i j z₁ z₂
        hz₁ hz₂ hij,
      (isHomogeneousForm_iff _).mp (isHomogeneousForm_doubleExtBilinForm 𝒜 ℋ hBhom) j i z₂ z₁
        hz₂ hz₁ (by rwa [add_comm]), smul_zero]

private lemma koszulSign_inv_signs (i j k : ZMod 2) :
    koszulSign i (j + k) * (koszulSign j k * koszulSign j i) = koszulSign (i + j) k ∧
    koszulSign i (j + k) * (koszulSign j k * (koszulSign k j * koszulSign k i)) = koszulSign i j ∧
    koszulSign k (i + j) * koszulSign i k = koszulSign j k ∧
    koszulSign i (j + k) * (koszulSign k i * koszulSign j i) = 1 ∧
    koszulSign i (j + k) * (koszulSign j k * (koszulSign j i * koszulSign k i)) =
      koszulSign j k := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

variable [DirectSum.Decomposition ℋ] [LieSuperalgebra R 𝒜] [LieSuperalgebra R ℋ]

/-- `doubleExtBilinForm 𝒜 ℋ δ B_H` is invariant for the generalized double extension Lie
superalgebra `doubleExtLieSuperalgebra`. -/
theorem isInvariantForm_doubleExtBilinForm {δ : ZMod 2} {B_H : LinearMap.BilinForm R H}
    {rho : A →ₗ[R] H →ₗ[R] H} {lam : A →ₗ[R] A →ₗ[R] H}
    {omegaDelta : A →ₗ[R] A →ₗ[R] Module.Dual R A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBinv : IsInvariantForm ℋ B_H)
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ δ B_H) :
    let _ := doubleExtLieSuperalgebra hctx hBinv hBsym hBhom
    IsInvariantForm (doubleExtGrading 𝒜 ℋ δ) (doubleExtBilinForm 𝒜 ℋ δ B_H) := by
  let _ := doubleExtLieSuperalgebra hctx hBinv hBsym hBhom
  let B := doubleExtBilinForm 𝒜 ℋ δ B_H
  have hbr_hom : ∀ {p q : ZMod 2} {a b : A × (H × Module.Dual R A)},
      a ∈ doubleExtGrading 𝒜 ℋ δ p → b ∈ doubleExtGrading 𝒜 ℋ δ q →
      bracket (doubleExtGrading 𝒜 ℋ δ) a b =
        (bracket 𝒜 a.1 b.1,
          (rho a.1 b.2.1 - koszulSign p q • rho b.1 a.2.1 +
              lam a.1 b.1 + bracket ℋ a.2.1 b.2.1,
            coadjointRepDelta 𝒜 δ a.1 b.2.2 + chiDelta 𝒜 ℋ B_H lam a.1 b.2.1 -
              koszulSign p q • (coadjointRepDelta 𝒜 δ b.1 a.2.2 +
                chiDelta 𝒜 ℋ B_H lam b.1 a.2.1) +
              omegaDelta a.1 b.1 + phiDelta 𝒜 ℋ B_H rho a.2.1 b.2.1)) := by
    intro p q a b ha hb
    rcases mem_doubleExtGrading_iff.mp ha with ⟨_, haH, haD⟩
    rcases mem_doubleExtGrading_iff.mp hb with ⟨hbA, _, _⟩
    change (doubleExtLieSuperalgebra hctx hBinv hBsym hBhom).bracket a b = _
    rw [doubleExtLieSuperalgebra_bracket]
    simp only [genSemiDirectBracket_apply, doubleExtTheta_apply, doubleExtLambda_apply]
    rw [doubleExtInnerLieSuperalgebra_bracket]
    have ha2 : a.2 ∈ sumGrading ℋ (dualGrading (parityShift δ 𝒜)) p :=
      mem_sumGrading_iff.mpr ⟨haH, haD⟩
    have hinv : parityInvolution (sumGrading ℋ (dualGrading (parityShift δ 𝒜))) a.2 =
        koszulSign p 1 • a.2 := by
      rcases eq_zero_or_eq_one p with rfl | rfl
      · rw [parityInvolution_of_mem_zero _ ha2, koszulSign_zero_left, one_smul]
      · rw [parityInvolution_of_mem_one _ ha2, koszulSign_one_one, Units.neg_smul, one_smul]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rcases eq_zero_or_eq_one q with rfl | rfl
      · rw [proj_of_mem_same 𝒜 hbA, proj_of_mem_ne 𝒜 hbA (by decide)]
        simp only [map_zero, LinearMap.zero_apply, Prod.fst_add, Prod.fst_sub, add_zero,
          koszulSign_zero_right, one_smul]
      · rw [proj_of_mem_ne 𝒜 hbA (by decide), proj_of_mem_same 𝒜 hbA, hinv]
        simp only [map_zero, LinearMap.zero_apply, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
          map_units_smul, zero_add]
    · rcases eq_zero_or_eq_one q with rfl | rfl
      · rw [proj_of_mem_same 𝒜 hbA, proj_of_mem_ne 𝒜 hbA (by decide)]
        simp only [map_zero, LinearMap.zero_apply, Prod.snd_add, Prod.snd_sub, add_zero,
          koszulSign_zero_right, one_smul]
      · rw [proj_of_mem_ne 𝒜 hbA (by decide), proj_of_mem_same 𝒜 hbA, hinv]
        simp only [map_zero, LinearMap.zero_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, map_units_smul, smul_add, zero_add]
  have hhom : ∀ {i j k : ZMod 2} {z₁ z₂ z₃ : A × (H × Module.Dual R A)},
      z₁ ∈ doubleExtGrading 𝒜 ℋ δ i → z₂ ∈ doubleExtGrading 𝒜 ℋ δ j →
      z₃ ∈ doubleExtGrading 𝒜 ℋ δ k →
      B (bracket (doubleExtGrading 𝒜 ℋ δ) z₁ z₂) z₃ =
        B z₁ (bracket (doubleExtGrading 𝒜 ℋ δ) z₂ z₃) := fun {i j k z₁ z₂ z₃} hz₁ hz₂ hz₃ ↦ by
    have hbr12 := bracket_mem_grading (ℒ := doubleExtGrading 𝒜 ℋ δ) hz₁ hz₂
    have hbr23 := bracket_mem_grading (ℒ := doubleExtGrading 𝒜 ℋ δ) hz₂ hz₃
    rcases mem_doubleExtGrading_iff.mp hz₁ with ⟨hx, hu, hα⟩
    rcases mem_doubleExtGrading_iff.mp hz₂ with ⟨hy, hv, hβ⟩
    rcases mem_doubleExtGrading_iff.mp hz₃ with ⟨hz, hw, hγ⟩
    rw [doubleExtBilinForm_apply_of_mem 𝒜 ℋ hbr12 hz₃,
      doubleExtBilinForm_apply_of_mem 𝒜 ℋ hz₁ hbr23,
      hbr_hom hz₁ hz₂, hbr_hom hz₂ hz₃]
    simp only [map_add, map_sub, map_units_smul, LinearMap.add_apply, LinearMap.sub_apply,
      units_smul_linearMap_apply]
    rw [coadjointRepDelta_apply_of_shifted_mem 𝒜 hx hβ z₃.1,
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hy hα z₃.1,
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hy hγ z₁.1,
      coadjointRepDelta_apply_of_shifted_mem 𝒜 hz hβ z₁.1,
      chiDelta_apply_of_mem 𝒜 ℋ z₁.1 hv hz, chiDelta_apply_of_mem 𝒜 ℋ z₂.1 hu hz,
      chiDelta_apply_of_mem 𝒜 ℋ z₂.1 hw hx, chiDelta_apply_of_mem 𝒜 ℋ z₃.1 hv hx,
      phiDelta_apply_of_mem 𝒜 ℋ hz hu hv, phiDelta_apply_of_mem 𝒜 ℋ hx hv hw,
      hctx.superCyclic hx hy hz, (isInvariantForm_iff ℋ).mp hBinv z₁.2.1 z₂.2.1 z₃.2.1]
    have h_yuw : B_H (rho z₂.1 z₁.2.1) z₃.2.1 = -(koszulSign i j • B_H z₁.2.1 (rho z₂.1 z₃.2.1)) :=
      (hctx.isBilinSkewSuper hy).skew_apply hu z₃.2.1
    have h_zuv : B_H (rho z₃.1 z₁.2.1) z₂.2.1 = -(koszulSign i k • B_H z₁.2.1 (rho z₃.1 z₂.2.1)) :=
      (hctx.isBilinSkewSuper hz).skew_apply hu z₂.2.1
    have h_xyw : B_H (lam z₂.1 z₁.1) z₃.2.1 =
        -(koszulSign j i • B_H (lam z₁.1 z₂.1) z₃.2.1) := by
      rw [hctx.lam_skew hy hx, map_neg, map_units_smul, LinearMap.neg_apply,
        units_smul_linearMap_apply]
    have h_xzv : B_H (lam z₃.1 z₁.1) z₂.2.1 =
        -(koszulSign k i • B_H (lam z₁.1 z₃.1) z₂.2.1) := by
      rw [hctx.lam_skew hz hx, map_neg, map_units_smul, LinearMap.neg_apply,
        units_smul_linearMap_apply]
    rw [bracket_skew hy hx, bracket_skew hz hx, h_yuw, h_zuv, h_xyw, h_xzv,
      hBsym.swap hu (hctx.lam_mem hy hz)]
    simp only [map_neg, map_units_smul, smul_add, smul_sub, smul_neg, smul_smul, neg_neg,
      sub_neg_eq_add]
    obtain ⟨hs1, hs2, hs5, hs6, hs7⟩ := koszulSign_inv_signs i j k
    rw [hs1, hs2, koszulSign_mul_self, koszulSign_mul_self, hs5, hs6, hs7,
      koszulSign_comm j i, koszulSign_mul_self, koszulSign_comm (j + k) i]
    simp only [koszulSign_add_right, one_smul]
    abel
  rw [isInvariantForm_iff]; intro z₁ z₂ z₃
  rw [← proj_zero_add_proj_one (doubleExtGrading 𝒜 ℋ δ) z₁,
    ← proj_zero_add_proj_one (doubleExtGrading 𝒜 ℋ δ) z₂,
    ← proj_zero_add_proj_one (doubleExtGrading 𝒜 ℋ δ) z₃]
  simp only [map_add, LinearMap.add_apply]
  repeat rw [hhom (proj_mem _ _ z₁) (proj_mem _ _ z₂) (proj_mem _ _ z₃)]

end DoubleExtMetric

section DoubleExtMetricField

variable {F A H : Type*} [Field F] [AddCommGroup A] [Module F A]
  [AddCommGroup H] [Module F H]
variable (𝒜 : ZMod 2 → Submodule F A) (ℋ : ZMod 2 → Submodule F H)
variable [DirectSum.Decomposition 𝒜]

private lemma exists_dual_ne_zero_of_ne_zero {x : A} (hx : x ≠ 0) :
    ∃ f : Module.Dual F A, f x ≠ 0 := by
  obtain ⟨q, hcompl⟩ := Submodule.exists_isCompl (F ∙ x)
  let e := LinearEquiv.toSpanNonzeroSingleton F A x hx
  refine ⟨e.symm.toLinearMap.comp ((F ∙ x).projectionOnto q hcompl), ?_⟩
  have hproj : (F ∙ x).projectionOnto q hcompl x = ⟨x, Submodule.mem_span_singleton_self x⟩ :=
    Submodule.projectionOnto_apply_left hcompl ⟨x, Submodule.mem_span_singleton_self x⟩
  have he : e 1 = ⟨x, Submodule.mem_span_singleton_self x⟩ := by ext; simp [e]
  change e.symm ((F ∙ x).projectionOnto q hcompl x) ≠ 0
  rw [hproj, ← he, LinearEquiv.symm_apply_apply]; exact one_ne_zero

/-- Over a field `F`, `doubleExtBilinForm 𝒜 ℋ δ B_H` is nondegenerate whenever `B_H` is
nondegenerate. -/
theorem nondegenerate_doubleExtBilinForm {δ : ZMod 2} {B_H : LinearMap.BilinForm F H}
    (hBnd : B_H.Nondegenerate) :
    (doubleExtBilinForm 𝒜 ℋ δ B_H).Nondegenerate := by
  let 𝒟 := dualGrading (parityShift δ 𝒜)
  have hsepL : (doubleExtBilinForm 𝒜 ℋ δ B_H).SeparatingLeft := fun z₁ h0 ↦ by
    rcases z₁ with ⟨x, u, α⟩
    have hu : u = 0 := hBnd.1 u fun v ↦ by simpa using h0 (0, (v, 0))
    have hα : α = 0 := LinearMap.ext fun y ↦ by simpa using h0 (y, (0, 0))
    have hx : x = 0 := by
      by_contra hx0
      obtain ⟨f, hfx⟩ := exists_dual_ne_zero_of_ne_zero (F := F) hx0
      have hg0 : f.comp (proj 𝒜 0) ∈ 𝒟 δ := mem_dualGrading_iff.mpr fun y hy ↦ by
        rw [parityShift_apply, show δ + 1 + δ = 1 by
          rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide] at hy
        rw [LinearMap.comp_apply, proj_of_mem_ne 𝒜 hy (show (1 : ZMod 2) ≠ 0 by decide), map_zero]
      have hg1 : f.comp (proj 𝒜 1) ∈ 𝒟 (1 + δ) := mem_dualGrading_iff.mpr fun y hy ↦ by
        rw [parityShift_apply, show 1 + δ + 1 + δ = 0 by
          rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide] at hy
        rw [LinearMap.comp_apply, proj_of_mem_ne 𝒜 hy (show (0 : ZMod 2) ≠ 1 by decide), map_zero]
      have hterm0 : f (proj 𝒜 0 x) = 0 := by
        have h := h0 (0, (0, f.comp (proj 𝒜 0)))
        simp only [doubleExtBilinForm_apply, map_zero, add_zero] at h
        have hinv : parityInvolution 𝒟 (f.comp (proj 𝒜 0)) =
            koszulSign 1 δ • f.comp (proj 𝒜 0) := by
          rcases eq_zero_or_eq_one δ with rfl | rfl
          · rw [parityInvolution_of_mem_zero 𝒟 hg0, koszulSign_zero_right, one_smul]
          · rw [parityInvolution_of_mem_one 𝒟 hg0, koszulSign_one_one, Units.neg_smul, one_smul]
        rwa [hinv, units_smul_linearMap_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          proj_proj_of_ne 𝒜 (show (0 : ZMod 2) ≠ 1 by decide) x, map_zero, smul_zero, add_zero,
          proj_proj_self] at h
      have hterm1 : f (proj 𝒜 1 x) = 0 := by
        have h := h0 (0, (0, f.comp (proj 𝒜 1)))
        simp only [doubleExtBilinForm_apply, map_zero, add_zero] at h
        have hinv : parityInvolution 𝒟 (f.comp (proj 𝒜 1)) =
            koszulSign 1 (1 + δ) • f.comp (proj 𝒜 1) := by
          rcases eq_zero_or_eq_one δ with rfl | rfl
          · rw [add_zero, parityInvolution_of_mem_one 𝒟 hg1, koszulSign_one_one,
              Units.neg_smul, one_smul]
          · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11] at hg1
            rw [h11, parityInvolution_of_mem_zero 𝒟 hg1, koszulSign_zero_right, one_smul]
        rw [hinv, units_smul_linearMap_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          proj_proj_of_ne 𝒜 (show (1 : ZMod 2) ≠ 0 by decide) x, map_zero, zero_add,
          proj_proj_self] at h
        rcases Int.units_eq_one_or (koszulSign 1 (1 + δ)) with hu1 | hu1 <;> simpa [hu1] using h
      exact hfx (by rw [← proj_zero_add_proj_one 𝒜 x, map_add, hterm0, hterm1, add_zero])
    exact Prod.ext hx (Prod.ext hu hα)
  have hsepR : (doubleExtBilinForm 𝒜 ℋ δ B_H).SeparatingRight := fun z₂ h0 ↦ by
    rcases z₂ with ⟨y, v, β⟩
    have hv : v = 0 := hBnd.2 v fun u ↦ by simpa using h0 (0, (u, 0))
    have hy : y = 0 := by
      by_contra hy0
      obtain ⟨f, hfy⟩ := exists_dual_ne_zero_of_ne_zero (F := F) hy0
      have h := h0 (0, (0, f))
      simp only [doubleExtBilinForm_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
      exact hfy h
    have hβ : β = 0 := LinearMap.ext fun x ↦ by
      have hβ0 : β (proj 𝒜 0 x) = 0 := by
        have h := h0 (proj 𝒜 0 x, (0, 0))
        simp only [doubleExtBilinForm_apply, map_zero, LinearMap.zero_apply, add_zero] at h
        rwa [proj_proj_self, proj_proj_of_ne 𝒜 (show (1 : ZMod 2) ≠ 0 by decide) x,
          map_zero, add_zero] at h
      have hβ1 : β (proj 𝒜 1 x) = 0 := by
        have h := h0 (proj 𝒜 1 x, (0, 0))
        simp only [doubleExtBilinForm_apply, map_zero, LinearMap.zero_apply, add_zero] at h
        rw [proj_proj_self, proj_proj_of_ne 𝒜 (show (0 : ZMod 2) ≠ 1 by decide) x,
          map_zero, zero_add] at h
        have hsum : parityInvolution 𝒟 (proj 𝒟 0 β) (proj 𝒜 1 x) +
            parityInvolution 𝒟 (proj 𝒟 1 β) (proj 𝒜 1 x) = 0 := by
          rwa [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one 𝒟 β]
        rw [parityInvolution_of_mem_zero 𝒟 (proj_mem 𝒟 0 β),
          parityInvolution_of_mem_one 𝒟 (proj_mem 𝒟 1 β), LinearMap.neg_apply] at hsum
        have hβsplit : β (proj 𝒜 1 x) = proj 𝒟 0 β (proj 𝒜 1 x) + proj 𝒟 1 β (proj 𝒜 1 x) := by
          rw [← LinearMap.add_apply, proj_zero_add_proj_one 𝒟 β]
        have hδ0 : proj 𝒟 δ β (proj 𝒜 1 x) = 0 := by
          rw [proj_dualGrading_apply, proj_parityShift_apply, zmod2_add_self,
            proj_proj_of_ne 𝒜 (show (0 : ZMod 2) ≠ 1 by decide) x, map_zero]
        rcases eq_zero_or_eq_one δ with rfl | rfl
        · rw [hδ0, zero_add, neg_eq_zero] at hsum; rw [hβsplit, hδ0, hsum, add_zero]
        · simp only [hδ0, neg_zero, add_zero] at hsum; rw [hβsplit, hsum, hδ0, add_zero]
      rw [← proj_zero_add_proj_one 𝒜 x, map_add, hβ0, hβ1, add_zero]
      exact (LinearMap.zero_apply _).symm
    exact Prod.ext hy (Prod.ext hv hβ)
  exact ⟨hsepL, hsepR⟩

variable [DirectSum.Decomposition ℋ] [LieSuperalgebra F 𝒜] [LieSuperalgebra F ℋ]

/-- Theorem 2.2 (`teorema doble extension super`): over a field `F`, any $\delta$-context of
generalized double extension of a quadratic Lie superalgebra `(H, ℋ, B_H)` of degree `δ` by
`(A, 𝒜)` endows `A × (H × Module.Dual F A)` with the structure of a quadratic Lie superalgebra of
degree `δ`. -/
theorem isInvariantMetric_doubleExtBilinForm {δ : ZMod 2} {B_H : LinearMap.BilinForm F H}
    {rho : A →ₗ[F] H →ₗ[F] H} {lam : A →ₗ[F] A →ₗ[F] H}
    {omegaDelta : A →ₗ[F] A →ₗ[F] Module.Dual F A}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta)
    (hBH : IsInvariantMetric ℋ δ B_H) :
    let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
    IsInvariantMetric (doubleExtGrading 𝒜 ℋ δ) δ (doubleExtBilinForm 𝒜 ℋ δ B_H) := by
  let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
  exact (isInvariantMetric_iff _).mpr ⟨nondegenerate_doubleExtBilinForm 𝒜 ℋ hBH.nondegenerate,
    isInvariantForm_doubleExtBilinForm 𝒜 ℋ hctx hBH.invariant hBH.superSymm hBH.homogeneous,
    isSuperSymmForm_doubleExtBilinForm 𝒜 ℋ hBH.superSymm hBH.homogeneous,
    isHomogeneousForm_doubleExtBilinForm 𝒜 ℋ hBH.homogeneous⟩

end DoubleExtMetricField

/-! ### Counterexample to the unshifted sign in `metrica invariante en doble extension` -/

section SignErratum

/-- The unshifted bilinear form `(-1)^{|x||\beta|} \beta(x) + B_H(u, v) + \alpha(y)` of
`metrica invariante en doble extension` (line 613), using `parityInvolution (dualGrading 𝒜)`
instead of `parityInvolution (dualGrading (parityShift δ 𝒜))`. -/
@[nolint defsWithUnderscore]
def doubleExtBilinFormUnshifted {R A H : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup H] [Module R H] (𝒜 : ZMod 2 → Submodule R A) (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition 𝒜] (B_H : LinearMap.BilinForm R H) :
    LinearMap.BilinForm R (A × (H × Module.Dual R A)) :=
  have _ := ℋ
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦ z₂.2.2 (proj 𝒜 0 z₁.1) +
      parityInvolution (dualGrading 𝒜) z₂.2.2 (proj 𝒜 1 z₁.1) +
      B_H z₁.2.1 z₂.2.1 + z₁.2.2 z₂.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

private def ratProdGrading (i : ZMod 2) : Submodule ℚ (ℚ × ℚ) :=
  if i = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)

@[instance_reducible] private def ratProdDecomposition : DirectSum.Decomposition ratProdGrading :=
  have h10 : ¬((1 : ZMod 2) = 0) := by decide
  let p (i : ZMod 2) : (ℚ × ℚ) →ₗ[ℚ] ↥(ratProdGrading i) :=
    if hi : i = 0 then
      ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)).codRestrict (ratProdGrading i)
        fun x ↦ by simp [ratProdGrading, hi]
    else
      ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)).codRestrict (ratProdGrading i)
        fun x ↦ by simp [ratProdGrading, hi]
  DirectSum.Decomposition.ofLinearMap ratProdGrading
    ((DirectSum.lof ℚ (ZMod 2) (fun i ↦ ↥(ratProdGrading i)) 0).comp (p 0) +
      (DirectSum.lof ℚ (ZMod 2) (fun i ↦ ↥(ratProdGrading i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply, dite_true, h10, dite_false]
      exact Prod.ext (add_zero x.1) (zero_add x.2))
    (DirectSum.linearMap_ext ℚ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : (y : ℚ × ℚ).2 = 0 := by simpa [ratProdGrading] using y.2
        have h0 : p 0 (y : ℚ × ℚ) = y :=
          Subtype.ext <| by simp only [p, dite_true]; exact Prod.ext rfl hy.symm
        have h1 : p 1 (y : ℚ × ℚ) = 0 :=
          Subtype.ext <| by simp only [p, h10, dite_false]; exact Prod.ext rfl hy
        rw [h0, h1, map_zero, add_zero]
      · have hy : (y : ℚ × ℚ).1 = 0 := by simpa [ratProdGrading, h10] using y.2
        have h0 : p 0 (y : ℚ × ℚ) = 0 :=
          Subtype.ext <| by simp only [p, dite_true]; exact Prod.ext hy rfl
        have h1 : p 1 (y : ℚ × ℚ) = y :=
          Subtype.ext <| by simp only [p, h10, dite_false]; exact Prod.ext hy.symm rfl
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def ratProdAbelianLie :
    let _ := ratProdDecomposition; LieSuperalgebra ℚ ratProdGrading :=
  let _ := ratProdDecomposition; {
    bracket := 0, bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _,
    bracket_skew := fun {_ _ _ _} _ _ ↦ by simp, bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp }

private def punitGrading (_ : ZMod 2) : Submodule ℚ Unit := ⊥

@[instance_reducible] private def punitDecomposition : DirectSum.Decomposition punitGrading :=
  DirectSum.Decomposition.ofLinearMap punitGrading 0 (LinearMap.ext fun _ ↦ rfl)
    (DirectSum.linearMap_ext ℚ fun _ ↦ LinearMap.ext fun y ↦ by simp [Subsingleton.elim y 0])

@[instance_reducible] private def punitLie :
    let _ := punitDecomposition; LieSuperalgebra ℚ punitGrading :=
  let _ := punitDecomposition; {
    bracket := 0, bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _,
    bracket_skew := fun {_ _ _ _} _ _ ↦ by simp, bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp }

/-- Joint non-vacuity witness and counterexample to source equation
`metrica invariante en doble extension` (line 613 of `main.tex`): on `A = ℚ × ℚ` with
`𝒜 0 = ℚ × {0}`, `𝒜 1 = {0} × ℚ`, `H = Unit`, `B_H = 0`, and `δ = 1`, the trivial maps
`(0, 0, 0)` form a valid `1`-context of generalized double extension, the repaired bilinear form
`doubleExtBilinForm` is a genuine invariant metric of degree `1`, whereas the unshifted form
`doubleExtBilinFormUnshifted` fails `IsSuperSymmForm`. -/
theorem erratum_doubleExt_sign_counterexample :
    ∃ (𝒜 : ZMod 2 → Submodule ℚ (ℚ × ℚ)) (ℋ : ZMod 2 → Submodule ℚ Unit)
      (_ : DirectSum.Decomposition 𝒜) (_ : DirectSum.Decomposition ℋ)
      (_ : LieSuperalgebra ℚ 𝒜) (_ : LieSuperalgebra ℚ ℋ),
      IsDoubleExtContext 𝒜 ℋ 1 (0 : LinearMap.BilinForm ℚ Unit) 0 0 0 ∧
      (let _ := doubleExtLieSuperalgebra (𝒜 := 𝒜) (ℋ := ℋ)
          (isDoubleExtContext_zero 𝒜 ℋ 1 (0 : LinearMap.BilinForm ℚ Unit))
          ((isInvariantForm_iff ℋ).mpr fun _ _ _ ↦ rfl)
          ((isSuperSymmForm_iff ℋ).mpr fun {_ _ _ _} _ _ ↦ by simp)
          ((isHomogeneousForm_iff ℋ).mpr fun {_ _ _ _} _ _ _ ↦ rfl);
        IsInvariantMetric (doubleExtGrading 𝒜 ℋ 1) 1 (doubleExtBilinForm 𝒜 ℋ 1 0)) ∧
      ¬ IsSuperSymmForm (doubleExtGrading 𝒜 ℋ 1) (doubleExtBilinFormUnshifted 𝒜 ℋ 0) := by
  let _ := ratProdDecomposition; let _ := punitDecomposition; let _ := ratProdAbelianLie
  let _ := punitLie; let B0 : LinearMap.BilinForm ℚ Unit := 0
  refine ⟨ratProdGrading, punitGrading, ratProdDecomposition, punitDecomposition,
    ratProdAbelianLie, punitLie, isDoubleExtContext_zero _ _ 1 B0, ?_, ?_⟩
  · refine isInvariantMetric_doubleExtBilinForm _ _ (isDoubleExtContext_zero _ _ 1 B0)
      ((isInvariantMetric_iff _).mpr ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
        (isInvariantForm_iff _).mpr fun _ _ _ ↦ rfl,
        (isSuperSymmForm_iff _).mpr fun {_ _ _ _} _ _ ↦ by simp [B0],
        (isHomogeneousForm_iff _).mpr fun {_ _ _ _} _ _ _ ↦ rfl⟩)
  · intro hsym
    let z₁ : (ℚ × ℚ) × (Unit × Module.Dual ℚ (ℚ × ℚ)) := ((1, 0), ((), LinearMap.snd ℚ ℚ ℚ))
    let z₂ : (ℚ × ℚ) × (Unit × Module.Dual ℚ (ℚ × ℚ)) := ((0, 1), ((), LinearMap.fst ℚ ℚ ℚ))
    have hx0 : ((1, 0) : ℚ × ℚ) ∈ ratProdGrading 0 := by simp [ratProdGrading]
    have h10 : ¬((1 : ZMod 2) = 0) := by decide;
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hy1 : ((0, 1) : ℚ × ℚ) ∈ ratProdGrading 1 := by simp [ratProdGrading, h10]
    have hα : LinearMap.snd ℚ ℚ ℚ ∈ dualGrading (parityShift 1 ratProdGrading) 0 :=
      mem_dualGrading_iff.mpr fun w hw ↦ by
        rw [parityShift_apply, zero_add, h11] at hw; simpa [ratProdGrading] using hw
    have hβ : LinearMap.fst ℚ ℚ ℚ ∈ dualGrading (parityShift 1 ratProdGrading) 1 :=
      mem_dualGrading_iff.mpr fun w hw ↦ by
        rw [parityShift_apply, show (1 : ZMod 2) + 1 + 1 = 1 by decide] at hw
        simpa [ratProdGrading, h10] using hw
    have hz₁ : z₁ ∈ doubleExtGrading ratProdGrading punitGrading 1 0 := ⟨hx0, zero_mem _, hα⟩
    have hz₂ : z₂ ∈ doubleExtGrading ratProdGrading punitGrading 1 1 := ⟨hy1, zero_mem _, hβ⟩
    have hfst0 : LinearMap.fst ℚ ℚ ℚ ∈ dualGrading ratProdGrading 0 :=
      mem_dualGrading_iff.mpr fun w hw ↦ by
        rw [zero_add] at hw; simpa [ratProdGrading, h10] using hw
    have hsnd1 : LinearMap.snd ℚ ℚ ℚ ∈ dualGrading ratProdGrading 1 :=
      mem_dualGrading_iff.mpr fun w hw ↦ by rw [h11] at hw; simpa [ratProdGrading] using hw
    have heq := (isSuperSymmForm_iff _).mp hsym 0 1 z₁ z₂ hz₁ hz₂
    simp only [doubleExtBilinFormUnshifted, LinearMap.mk₂_apply, z₁, z₂,
      proj_of_mem_same ratProdGrading hx0, proj_of_mem_same ratProdGrading hy1,
      proj_of_mem_ne ratProdGrading hx0 (show (0 : ZMod 2) ≠ 1 by decide),
      proj_of_mem_ne ratProdGrading hy1 h10,
      parityInvolution_of_mem_zero (ℳ := dualGrading ratProdGrading) hfst0,
      parityInvolution_of_mem_one (ℳ := dualGrading ratProdGrading) hsnd1,
      map_zero, LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, koszulSign_zero_left, one_smul] at heq
    norm_num at heq

end SignErratum
end Papers.arxiv_2411_08830
