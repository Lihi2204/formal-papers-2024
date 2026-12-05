module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. El bourkadi, M. W. Mansouri,
   "Cosymplectic Jacobi-Jordan Algebras", arXiv:2405.15785, https://arxiv.org/abs/2405.15785.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15785/README.md.
-/

public import Papers.arxiv_2405_15785.Defs
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Symplectic
public import PaperLib.Algebra.NonAssociative.JacobiJordan.SymplecticClassification
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.Tactic.FinCases

/-!
# Cosymplectic Double Extensions and Section 4 Errata

Formalization of Section 4 ("Cosymplectic JJ-algebras double extensions") of
*Cosymplectic Jacobi-Jordan Algebras* (S. El bourkadi, M. W. Mansouri, `arXiv:2405.15785`),
including repairs and counterexamples to overstated hypotheses and dimensional assumptions:

1. Characterization equations `\eqref{c1}` and `\eqref{c2}` (`DoubleExt.alpha_mul_eq_zero_iff`
   and repaired `DoubleExt.omega_cyclic_iff` without `ω (φ x) a = 0`).
2. Repaired Theorems 4.1 and 4.2 (`DoubleExt.isCosymplectic_case1`,
   `DoubleExt.isCosymplectic_case2`) and 1D counterexamples showing `α a = 0` is necessary
   (`theorem41_counterexample_without_alpha_a`, `theorem42_counterexample_without_alpha_a`).
3. Repaired Theorem 4.3 (`exists_cosymplecticDoubleExt_of_three_le_finrank` for `3 ≤ finrank`),
   1D counterexample (`not_exists_doubleExt_finrank_eq_one`), and 5D counterexample
   (`exists_cosymplectic_omega_phi_reeb_apply_ne_zero`) disproving `ω (φ ξ) a = 0` at `L596`.
4. Odd-dimensional examples `oddDimExample` (`2n + 3 ≥ 5`) and disproof of the literal `n = 1`
   product table (`not_isJacobiJordan_literalOddDimN1`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_15785

open Module

/-! ### 1. Bilinear form `ω_φ`, extended forms, and characterization equations (c1), (c2) -/

section BilinearForms

variable {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]

/-- The symmetric bilinear form `ω_φ(x, y) = ω (φ x) y + ω (φ y) x`. -/
def omegaPhi (ω : LinearMap.BilinForm K J) (φ : J →ₗ[K] J) : LinearMap.BilinForm K J :=
  LinearMap.mk₂ K (fun x y ↦ ω (φ x) y + ω (φ y) x)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

theorem omegaPhi_def (ω : LinearMap.BilinForm K J) (φ : J →ₗ[K] J) (x y : J) :
    omegaPhi ω φ x y = ω (φ x) y + ω (φ y) x := by rfl

@[simp, grind =]
theorem omegaPhi_apply (ω : LinearMap.BilinForm K J) (φ : J →ₗ[K] J) (x y : J) :
    omegaPhi ω φ x y = ω (φ x) y + ω (φ y) x := by rfl

theorem omegaPhi_isSymm (ω : LinearMap.BilinForm K J) (φ : J →ₗ[K] J) :
    (omegaPhi ω φ).IsSymm := ⟨fun _ _ ↦ add_comm _ _⟩

private theorem nondegenerate_of_isAlt_sep {V : Type*} [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsAlt)
    (hsep : ∀ x : V, (∀ y : V, B x y = 0) → x = 0) : B.Nondegenerate :=
  ⟨hsep, fun x hx ↦ hsep x fun y ↦ by rw [← hB.neg_eq, hx y, neg_zero]⟩

end BilinearForms

namespace DoubleExt

section Forms

variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  {θ : LinearMap.BilinForm K J} {φ : J →ₗ[K] J} {lam : Module.Dual K J} {a : J} {hθ : θ.IsSymm}

local notation "DE" => DoubleExt K J θ φ lam a hθ

/-- Extended `2`-form `ω̃ = ω + d^* ∧ e^*` on `DoubleExt K J θ φ lam a hθ`. -/
def extBilin (ω : LinearMap.BilinForm K J) : LinearMap.BilinForm K DE :=
  LinearMap.mk₂ K
    (fun u v ↦ ω u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * v.toProd.2.2 -
      v.toProd.1 * u.toProd.2.2)
    (fun _ _ _ ↦ by simp only [toProd_add, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [toProd_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
      LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [toProd_add, Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [toProd_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
      smul_eq_mul]; ring)

theorem extBilin_def (ω : LinearMap.BilinForm K J) (u v : DE) :
    (extBilin (θ := θ) (φ := φ) (lam := lam) (a := a) ω) u v =
      ω u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * v.toProd.2.2 - v.toProd.1 * u.toProd.2.2 := by
  rfl

@[simp, grind =]
theorem extBilin_apply (ω : LinearMap.BilinForm K J) (u v : DE) :
    (extBilin (θ := θ) (φ := φ) (lam := lam) (a := a) ω) u v =
      ω u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * v.toProd.2.2 - v.toProd.1 * u.toProd.2.2 := by
  rfl

/-- Extended `1`-form `α̃(u) = t * u_d + α(u_J) + s * u_e` on `DoubleExt`. -/
def extOneForm (α : Module.Dual K J) (s t : K) : Module.Dual K DE where
  toFun u := t * u.toProd.1 + α u.toProd.2.1 + s * u.toProd.2.2
  map_add' _ _ := by simp only [toProd_add, Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' _ _ := by
    simp only [toProd_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem extOneForm_def (α : Module.Dual K J) (s t : K) (u : DE) :
    (extOneForm (θ := θ) (φ := φ) (lam := lam) (a := a) α s t) u =
      t * u.toProd.1 + α u.toProd.2.1 + s * u.toProd.2.2 := by rfl

@[simp, grind =]
theorem extOneForm_apply (α : Module.Dual K J) (s t : K) (u : DE) :
    (extOneForm (θ := θ) (φ := φ) (lam := lam) (a := a) α s t) u =
      t * u.toProd.1 + α u.toProd.2.1 + s * u.toProd.2.2 := by rfl

theorem finrank_eq [FiniteDimensional K J] : Module.finrank K DE = Module.finrank K J + 2 := by
  let e : DE ≃ₗ[K] K × J × K :=
    { toFun := toProd, invFun := ofProd K J θ φ lam a hθ,
      left_inv := ofProd_toProd, right_inv := toProd_ofProd,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; ring

/-- Characterization equation `\eqref{c1}` (L475–483): `α̃(u * v) = 0` for all `u, v`. -/
theorem alpha_mul_eq_zero_iff {α : Module.Dual K J} {ω : LinearMap.BilinForm K J}
    (h : IsCosymplectic α ω) {s t : K} :
    (∀ u v : DE, extOneForm α s t (u * v) = 0) ↔
      (∀ x y : J, θ x y * s = 0) ∧ (∀ x : J, α (φ x) + lam x * s = 0) ∧ α a = 0 := by
  refine ⟨fun H ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_, by simpa using H dVec dVec⟩,
    fun ⟨hθs, hφs, ha⟩ u v ↦ ?_⟩
  · simpa [h.alpha_mul x y, mul_comm s (θ x y)] using H (inl x) (inl y)
  · simpa [mul_comm s (lam x)] using H dVec (inl x)
  · simp only [extOneForm_apply, toProd_mul, map_add, map_smul, smul_eq_mul, h.alpha_mul,
      zero_add, mul_zero]
    have h1 := hθs u.toProd.2.1 v.toProd.2.1
    have h2 := hφs u.toProd.2.1; have h3 := hφs v.toProd.2.1
    linear_combination u.toProd.1 * h3 + v.toProd.1 * h2 + (u.toProd.1 * v.toProd.1) * ha + h1

/-- Repaired `\eqref{c2}` (L485–496): cyclic cocycle for `extBilin ω` holds iff
`θ = omegaPhi ω φ` and `∀ x, 2 * lam x = ω a x` (without the superfluous `ω (φ x) a = 0`). -/
theorem omega_cyclic_iff {α : Module.Dual K J} {ω : LinearMap.BilinForm K J}
    (h : IsCosymplectic α ω) :
    (∀ u v w : DE, extBilin ω (u * v) w + extBilin ω (v * w) u + extBilin ω (w * u) v = 0) ↔
      θ = omegaPhi ω φ ∧ ∀ x : J, (2 : K) * lam x = ω a x := by
  constructor
  · intro H
    refine ⟨LinearMap.ext₂ fun x y ↦ ?_, fun x ↦ ?_⟩
    · have h0 := H (inl x) (inl y) dVec
      simp only [extBilin_apply, toProd_mul, toProd_inl, toProd_dVec, mul_zero, zero_mul,
        zero_smul, add_zero, zero_add, one_smul, map_zero, LinearMap.zero_apply, sub_zero,
        one_mul, mul_one, zero_sub] at h0
      rw [omegaPhi_apply]; linear_combination -h0
    · have h0 := H dVec dVec (inl x)
      simp only [extBilin_apply, toProd_mul, toProd_dVec, toProd_inl, mul_zero, zero_mul,
        zero_smul, add_zero, zero_add, one_smul, map_zero, LinearMap.zero_apply, sub_zero,
        one_mul, mul_one] at h0
      linear_combination -h0
  · rintro ⟨rfl, hlam⟩ u v w
    have hcyc := h.omega_cyclic u.toProd.2.1 v.toProd.2.1 w.toProd.2.1
    have h1 := hlam u.toProd.2.1; have h2 := hlam v.toProd.2.1; have h3 := hlam w.toProd.2.1
    simp only [extBilin_apply, toProd_mul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, zero_mul, omegaPhi_apply]
    linear_combination hcyc - (v.toProd.1 * w.toProd.1) * h1 -
      (w.toProd.1 * u.toProd.1) * h2 - (u.toProd.1 * v.toProd.1) * h3

end Forms

/-! ### 2. Repaired Theorems 4.1 and 4.2 -/

section Case1And2

variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]

private theorem extBilin_isAlt {θ : LinearMap.BilinForm K J} {hθ : θ.IsSymm} {φ : J →ₗ[K] J}
    {lam : Module.Dual K J} {a : J} {ω : LinearMap.BilinForm K J} (hω : ω.IsAlt) :
    (extBilin (θ := θ) (hθ := hθ) (φ := φ) (lam := lam) (a := a) ω).IsAlt := fun u ↦ by
  simp [hω.self_eq_zero u.toProd.2.1]

/-- Repaired Theorem 4.1 (`\label{the4.1}`, L503–524): without the superfluous condition
`ω (φ x) a = 0`, the first-case double extension is a cosymplectic Jacobi–Jordan algebra
for every `t : K`. -/
theorem isCosymplectic_case1 [IsScalarTower K J J] [SMulCommClass K J J] [IsJacobiJordan J]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {α : Module.Dual K J}
    {ω : LinearMap.BilinForm K J} (h : IsCosymplectic α ω) {φ : J →ₗ[K] J} {a : J}
    (hadm : JacobiJordan.IsAdmissiblePair φ a) (hαa : α a = 0) (hαφ : ∀ x : J, α (φ x) = 0) :
    IsJacobiJordan
        (DoubleExt K J (omegaPhi ω φ) φ ((2 : K)⁻¹ • ω a) a (omegaPhi_isSymm ω φ)) ∧
      ∀ t : K, IsCosymplectic
        (extOneForm α 0 t : Module.Dual K
          (DoubleExt K J (omegaPhi ω φ) φ ((2 : K)⁻¹ • ω a) a (omegaPhi_isSymm ω φ)))
        (extBilin ω) := by
  let θ := omegaPhi ω φ; let lam : Module.Dual K J := (2 : K)⁻¹ • ω a
  obtain ⟨hφ_ader, hφa, hφ2⟩ := (JacobiJordan.isAdmissiblePair_iff φ a).mp hadm
  have hθ_cyc : IsCentralCocycle θ := by
    rw [isCentralCocycle_iff]
    refine ⟨omegaPhi_isSymm ω φ, fun x y z ↦ ?_⟩
    simp only [θ, omegaPhi_apply, hφ_ader, map_sub, map_neg, LinearMap.sub_apply,
      LinearMap.neg_apply]
    linear_combination -(h.omega_cyclic (φ x) y z) - (h.omega_cyclic (φ y) z x) -
      (h.omega_cyclic (φ z) x y) - h.isAlt.neg_eq (x * y) (φ z) -
      h.isAlt.neg_eq (y * z) (φ x) - h.isAlt.neg_eq (z * x) (φ y)
  have hlam_mul : ∀ x y : J, lam (x * y) = -θ (φ x) y - θ (φ y) x := fun x y ↦ by
    have hcyc := h.omega_cyclic a x y; rw [mul_comm y a] at hcyc
    have h2x : φ (φ x) = -((2 : K)⁻¹ • (a * x)) := by
      simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using congrArg ((2 : K)⁻¹ • ·) (hφ2 x)
    have h2y : φ (φ y) = -((2 : K)⁻¹ • (a * y)) := by
      simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using congrArg ((2 : K)⁻¹ • ·) (hφ2 y)
    simp only [lam, θ, omegaPhi_apply, LinearMap.smul_apply, smul_eq_mul, h2x, h2y, map_neg,
      map_smul, LinearMap.neg_apply]
    have hsum : (2 : K)⁻¹ * ω a (x * y) = (2 : K)⁻¹ * (ω (a * x) y + ω (a * y) x) := by
      linear_combination (2 : K)⁻¹ * (-h.isAlt.neg_eq (x * y) a - hcyc)
    linear_combination hsum - h.isAlt.neg_eq (φ x) (φ y)
  have hθa : ∀ x : J, θ a x = -(2 : K) * lam (φ x) := fun x ↦ by
    simp only [θ, lam, omegaPhi_apply, hφa, map_zero, LinearMap.zero_apply, zero_add,
      LinearMap.smul_apply, smul_eq_mul]
    have hmul : (2 : K) * ((2 : K)⁻¹ * ω a (φ x)) = ω a (φ x) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    linear_combination hmul - h.isAlt.neg_eq (φ x) a
  have hJJ : IsJacobiJordan (DoubleExt K J θ φ lam a (omegaPhi_isSymm ω φ)) := by
    rw [isJacobiJordan_iff h2 h3]
    refine ⟨inferInstance, hθ_cyc, fun x y ↦ ?_, hφa, hφ2,
      by simp [lam, h.isAlt.self_eq_zero a], hlam_mul, hθa⟩
    simp only [JacobiJordan.adjointRep_apply, hφ_ader]; rw [mul_comm (φ x) y]; module
  refine ⟨hJJ, fun t ↦ ?_⟩
  have halt := extBilin_isAlt (θ := θ) (hθ := omegaPhi_isSymm ω φ)
    (φ := φ) (lam := lam) (a := a) h.isAlt
  obtain ⟨w, hw⟩ : ∃ w : J, α w ≠ 0 := by by_contra! h0; exact h.alpha_ne_zero (LinearMap.ext h0)
  let z : J := (α w)⁻¹ • w
  have hαz : α z = 1 := by simp [z, inv_mul_cancel₀ hw]
  refine ⟨⟨halt, fun h0 ↦ hw (by simpa using LinearMap.congr_fun h0 (inl w)), ?_⟩, ?_, ?_⟩
  · refine nondegenerate_of_isAlt_sep (fun u ↦ halt u.1) fun u hu ↦ Subtype.ext ?_
    have hmem : t * u.1.toProd.1 + α u.1.toProd.2.1 = 0 := by
      have hm := LinearMap.mem_ker.mp u.2
      simp only [extOneForm_apply, zero_mul, add_zero] at hm; exact hm
    have hu1 : u.1.toProd.1 = 0 := by
      simpa using hu ⟨eVec, by simp [LinearMap.mem_ker]⟩
    have hx_mem : u.1.toProd.2.1 ∈ LinearMap.ker α := by
      rw [LinearMap.mem_ker]; linear_combination hmem - t * hu1
    have hx0 : u.1.toProd.2.1 = 0 := congrArg Subtype.val <| h.restrict_nondegenerate.1
      ⟨u.1.toProd.2.1, hx_mem⟩ fun y ↦ by
        simpa [hu1] using hu ⟨inl y.1, by simp [LinearMap.mem_ker, LinearMap.mem_ker.mp y.2]⟩
    have hu3 : u.1.toProd.2.2 = 0 := by
      have hv := hu ⟨dVec - t • inl z, by simp [LinearMap.mem_ker, hαz]⟩
      change (extBilin (θ := θ) (φ := φ) (lam := lam) (a := a) ω) u.1 (dVec - t • inl z) = 0 at hv
      simp only [extBilin_apply, toProd_sub, toProd_dVec, toProd_smul, toProd_inl,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero, zero_sub,
        hu1, hx0, map_zero, LinearMap.zero_apply, zero_mul, add_zero, one_mul] at hv
      exact neg_eq_zero.mp hv
    ext <;> simp [hu1, hx0, hu3]
  · rw [alpha_mul_eq_zero_iff h]
    exact ⟨fun _ _ ↦ mul_zero _, fun x ↦ by simp [hαφ x], hαa⟩
  · rw [omega_cyclic_iff h]
    exact ⟨rfl, fun x ↦ by simp [← mul_assoc, mul_inv_cancel₀ h2]⟩

/-- Theorem 4.2 (L527–562, repaired with explicit `α a = 0`): the second-case double
extension `(θ = 0, lam = -(α ∘ₗ φ))` is a cosymplectic JJ-algebra for every `t : K`. -/
theorem isCosymplectic_case2 [IsScalarTower K J J] [SMulCommClass K J J] [IsJacobiJordan J]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {α : Module.Dual K J}
    {ω : LinearMap.BilinForm K J} (h : IsCosymplectic α ω) {φ : J →ₗ[K] J} {a : J}
    (hadm : JacobiJordan.IsAdmissiblePair φ a) (hαa : α a = 0)
    (hωφ : ∀ x y : J, ω (φ x) y = ω x (φ y)) (hlam : ∀ x : J, (2 : K)⁻¹ * ω a x = -α (φ x)) :
    IsJacobiJordan (DoubleExt K J 0 φ (-(α ∘ₗ φ)) a ⟨fun _ _ ↦ rfl⟩) ∧
      ∀ t : K, IsCosymplectic
        (extOneForm α 1 t :
          Module.Dual K (DoubleExt K J 0 φ (-(α ∘ₗ φ)) a ⟨fun _ _ ↦ rfl⟩))
        (extBilin ω) := by
  let lam : Module.Dual K J := -(α ∘ₗ φ)
  obtain ⟨hφ_ader, hφa, hφ2⟩ := (JacobiJordan.isAdmissiblePair_iff φ a).mp hadm
  have hJJ : IsJacobiJordan (DoubleExt K J 0 φ lam a ⟨fun _ _ ↦ rfl⟩) := by
    rw [isJacobiJordan_iff h2 h3, isCentralCocycle_iff]
    refine ⟨inferInstance, ⟨⟨fun _ _ ↦ rfl⟩, fun _ _ _ ↦ by simp⟩, fun x y ↦ ?_, hφa, hφ2,
      by simp [lam, hφa], fun x y ↦ by simp [lam, hφ_ader, h.alpha_mul], fun x ↦ ?_⟩
    · simp only [JacobiJordan.adjointRep_apply, hφ_ader]; rw [mul_comm (φ x) y]; module
    · have h2x := congrArg α (hφ2 x)
      simp only [map_smul, map_neg, h.alpha_mul, neg_zero, smul_eq_mul] at h2x
      simp [lam, h2x]
  refine ⟨hJJ, fun t ↦ ?_⟩
  have halt := extBilin_isAlt (θ := (0 : LinearMap.BilinForm K J)) (hθ := ⟨fun _ _ ↦ rfl⟩)
    (φ := φ) (lam := lam) (a := a) h.isAlt
  obtain ⟨w, hw⟩ : ∃ w : J, α w ≠ 0 := by by_contra! h0; exact h.alpha_ne_zero (LinearMap.ext h0)
  let z : J := (α w)⁻¹ • w
  have hαz : α z = 1 := by simp [z, inv_mul_cancel₀ hw]
  refine ⟨⟨halt, fun h0 ↦ one_ne_zero (α := K) (by simpa using LinearMap.congr_fun h0 eVec),
    ?_⟩, ?_, ?_⟩
  · refine nondegenerate_of_isAlt_sep (fun u ↦ halt u.1) fun u hu ↦ Subtype.ext ?_
    have hmem : t * u.1.toProd.1 + α u.1.toProd.2.1 + u.1.toProd.2.2 = 0 := by
      have hm := LinearMap.mem_ker.mp u.2
      simp only [extOneForm_apply, one_mul] at hm; exact hm
    have h0 := hu ⟨dVec - t • eVec, by simp [LinearMap.mem_ker]⟩
    change (extBilin (θ := (0 : LinearMap.BilinForm K J)) (φ := φ) (lam := lam) (a := a) ω)
      u.1 (dVec - t • eVec) = 0 at h0
    simp only [extBilin_apply, toProd_sub, toProd_dVec, toProd_smul, toProd_eVec,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero, zero_sub,
      smul_eq_mul, mul_one, map_zero, zero_add] at h0
    have hαx : α u.1.toProd.2.1 = 0 := by linear_combination hmem + h0
    have hx0 : u.1.toProd.2.1 = 0 := congrArg Subtype.val <| h.restrict_nondegenerate.1
      ⟨u.1.toProd.2.1, hαx⟩ fun y ↦ by
        simpa using hu ⟨inl y.1, by simp [LinearMap.mem_ker, LinearMap.mem_ker.mp y.2]⟩
    have hu1 : u.1.toProd.1 = 0 := by
      have hv := hu ⟨eVec - inl z, by simp [LinearMap.mem_ker, hαz]⟩
      change (extBilin (θ := (0 : LinearMap.BilinForm K J)) (φ := φ) (lam := lam) (a := a) ω)
        u.1 (eVec - inl z) = 0 at hv
      simp only [extBilin_apply, toProd_sub, toProd_eVec, toProd_inl, Prod.fst_sub, Prod.snd_sub,
        sub_zero, zero_sub, hx0, map_zero, LinearMap.zero_apply, mul_one, zero_mul, zero_add] at hv
      exact hv
    have hu3 : u.1.toProd.2.2 = 0 := by linear_combination hmem - t * hu1 - hαx
    ext <;> simp [hu1, hx0, hu3]
  · rw [alpha_mul_eq_zero_iff h]
    exact ⟨fun _ _ ↦ by simp, fun x ↦ by simp, hαa⟩
  · rw [omega_cyclic_iff h]
    refine ⟨LinearMap.ext₂ fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [LinearMap.zero_apply, omegaPhi_apply, hωφ y x]
      linear_combination h.isAlt.neg_eq (φ x) y
    · have := congrArg ((2 : K) * ·) (hlam x)
      simp only [← mul_assoc, mul_inv_cancel₀ h2, one_mul] at this
      simpa [lam] using this.symm

end Case1And2

end DoubleExt

/-! ### 3. Trivial odd-dimensional cosymplectic JJ-algebras and Section 4 counterexamples -/

section TrivialAndCounterexamples

/-- Trivial `m`-dimensional Jacobi–Jordan algebra `(Fin m → K, 0)`. -/
@[expose] def TrivialCosymp (K : Type*) (m : ℕ) : Type _ := Fin m → K

namespace TrivialCosymp

/-- Canonical equivalence from `Fin m → K` to `TrivialCosymp K m`. -/
def ofVec (K : Type*) (m : ℕ) : (Fin m → K) ≃ TrivialCosymp K m := Equiv.refl (Fin m → K)

section Basic
variable {K : Type*} {m : ℕ}
/-- Coordinate vector of an element of `TrivialCosymp K m`. -/
def toVec (x : TrivialCosymp K m) : Fin m → K := (ofVec K m).symm x
@[simp, grind =] theorem toVec_ofVec (f : Fin m → K) : (ofVec K m f).toVec = f := by rfl
@[simp, grind =] theorem ofVec_toVec (x : TrivialCosymp K m) : ofVec K m x.toVec = x := by rfl
@[ext] theorem ext {x y : TrivialCosymp K m} (h : ∀ i, x.toVec i = y.toVec i) : x = y :=
  (ofVec K m).symm.injective (funext h)
end Basic

variable {K : Type*} [Field K] {m : ℕ}

instance instAddCommGroup : AddCommGroup (TrivialCosymp K m) :=
  inferInstanceAs (AddCommGroup (Fin m → K))
instance instModule : Module K (TrivialCosymp K m) := inferInstanceAs (Module K (Fin m → K))
instance instFiniteDimensional : FiniteDimensional K (TrivialCosymp K m) :=
  inferInstanceAs (FiniteDimensional K (Fin m → K))
instance instMul : Mul (TrivialCosymp K m) where mul _ _ := ofVec K m 0
@[simp, grind =] theorem toVec_zero : (0 : TrivialCosymp K m).toVec = 0 := by rfl
@[simp, grind =] theorem toVec_add (x y : TrivialCosymp K m) :
    (x + y).toVec = x.toVec + y.toVec := by rfl
@[simp, grind =] theorem toVec_smul (r : K) (x : TrivialCosymp K m) :
    (r • x).toVec = r • x.toVec := by rfl
@[simp, grind =] theorem toVec_mul (x y : TrivialCosymp K m) : (x * y).toVec = 0 := by rfl
theorem mul_eq_zero (x y : TrivialCosymp K m) : x * y = 0 := ext (by simp)

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (TrivialCosymp K m) where
  left_distrib _ _ _ := ext (by simp); right_distrib _ _ _ := ext (by simp)
  zero_mul _ := ext (by simp); mul_zero _ := ext (by simp); mul_comm _ _ := ext (by simp)
instance instIsScalarTower : IsScalarTower K (TrivialCosymp K m) (TrivialCosymp K m) :=
  ⟨fun _ _ _ ↦ ext (by simp)⟩
instance instSMulCommClass : SMulCommClass K (TrivialCosymp K m) (TrivialCosymp K m) :=
  ⟨fun _ _ _ ↦ ext (by simp)⟩
instance instIsJacobiJordan : IsJacobiJordan (TrivialCosymp K m) := ⟨fun _ _ _ ↦ ext (by simp)⟩

theorem finrank_eq : Module.finrank K (TrivialCosymp K m) = m := by
  let e : TrivialCosymp K m ≃ₗ[K] (Fin m → K) :=
    { toFun := toVec, invFun := ofVec K m, left_inv := ofVec_toVec, right_inv := toVec_ofVec,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end TrivialCosymp

/-- Left-half index `i ↦ i` in `Fin (2 * n)`. -/
def leftHalfIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  Fin.cast (two_mul n).symm (Fin.castAdd n i)

/-- Right-half index `i ↦ n + i` in `Fin (2 * n)`. -/
def rightHalfIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  Fin.cast (two_mul n).symm (Fin.natAdd n i)

@[simp] theorem val_leftHalfIdx {n : ℕ} (i : Fin n) : (leftHalfIdx i).1 = i.1 := by
  simp [leftHalfIdx]
@[simp] theorem val_rightHalfIdx {n : ℕ} (i : Fin n) : (rightHalfIdx i).1 = n + i.1 := by
  simp [rightHalfIdx, add_comm]

private theorem leftHalfIdx_ne_rightHalfIdx {n : ℕ} (i j : Fin n) :
    leftHalfIdx i ≠ rightHalfIdx j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

/-- Standard cosymplectic `1`-form `α = e^{2n+1}` on `TrivialCosymp K (2 * n + 1)`. -/
def trivialAlpha (K : Type*) [Field K] (n : ℕ) : Module.Dual K (TrivialCosymp K (2 * n + 1)) where
  toFun x := x.toVec (Fin.last (2 * n))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem trivialAlpha_apply {K : Type*} [Field K] (n : ℕ) (x : TrivialCosymp K (2 * n + 1)) :
    trivialAlpha K n x = x.toVec (Fin.last (2 * n)) := by rfl

/-- Standard cosymplectic `2`-form `ω = ∑_{i < n} e^{i, i+n}` on `TrivialCosymp K (2 * n + 1)`. -/
def trivialOmega (K : Type*) [Field K] (n : ℕ) :
    LinearMap.BilinForm K (TrivialCosymp K (2 * n + 1)) :=
  LinearMap.mk₂ K
    (fun x y ↦ ∑ i : Fin n,
      (x.toVec (leftHalfIdx i).castSucc * y.toVec (rightHalfIdx i).castSucc -
       y.toVec (leftHalfIdx i).castSucc * x.toVec (rightHalfIdx i).castSucc))
    (fun _ _ _ ↦ by
      simp only [TrivialCosymp.toVec_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [TrivialCosymp.toVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [TrivialCosymp.toVec_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [TrivialCosymp.toVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp, grind =]
theorem trivialOmega_apply {K : Type*} [Field K] (n : ℕ) (x y : TrivialCosymp K (2 * n + 1)) :
    trivialOmega K n x y = ∑ i : Fin n,
      (x.toVec (leftHalfIdx i).castSucc * y.toVec (rightHalfIdx i).castSucc -
       y.toVec (leftHalfIdx i).castSucc * x.toVec (rightHalfIdx i).castSucc) := by rfl

theorem isCosymplectic_trivialCosymp (K : Type*) [Field K] (n : ℕ) :
    IsCosymplectic (trivialAlpha K n) (trivialOmega K n) := by
  refine ⟨⟨fun x ↦ by simp, fun h0 ↦ one_ne_zero (α := K) (by
      simpa using LinearMap.congr_fun h0
        (TrivialCosymp.ofVec K (2 * n + 1) (Pi.single (Fin.last (2 * n)) 1))),
    ?_⟩, fun x y ↦ by simp [TrivialCosymp.mul_eq_zero], fun x y z ↦ by
      simp [TrivialCosymp.mul_eq_zero]⟩
  refine nondegenerate_of_isAlt_sep (fun x ↦ by simp) fun x hx ↦ Subtype.ext (TrivialCosymp.ext ?_)
  refine Fin.lastCases (LinearMap.mem_ker.mp x.2) fun k ↦ ?_
  by_cases hk : k.1 < n
  · let i : Fin n := ⟨k.1, hk⟩
    have hki : k.castSucc = (leftHalfIdx i).castSucc := Fin.ext (by simp [i])
    let y := TrivialCosymp.ofVec K (2 * n + 1) (Pi.single (rightHalfIdx i).castSucc 1)
    have hxy := hx ⟨y, by simp [y, LinearMap.mem_ker, Pi.single_apply, Fin.ext_iff]; omega⟩
    have hneq : ∀ j' : Fin n, leftHalfIdx j' ≠ rightHalfIdx i :=
      fun j' ↦ leftHalfIdx_ne_rightHalfIdx j' i
    have heq : ∀ j' : Fin n, rightHalfIdx j' = rightHalfIdx i ↔ j' = i :=
      fun j' ↦ by simp [Fin.ext_iff]
    rw [hki]; simpa [y, Pi.single_apply, hneq, heq] using hxy
  · let i : Fin n := ⟨k.1 - n, by omega⟩
    have hki : k.castSucc = (rightHalfIdx i).castSucc := Fin.ext (by simp [i]; omega)
    let y := TrivialCosymp.ofVec K (2 * n + 1) (Pi.single (leftHalfIdx i).castSucc 1)
    have hxy := hx ⟨y, by simp [y, LinearMap.mem_ker, Pi.single_apply, Fin.ext_iff]; omega⟩
    have hneq : ∀ j' : Fin n, rightHalfIdx j' ≠ leftHalfIdx i :=
      fun j' ↦ (leftHalfIdx_ne_rightHalfIdx i j').symm
    have heq : ∀ j' : Fin n, leftHalfIdx j' = leftHalfIdx i ↔ j' = i :=
      fun j' ↦ by simp [Fin.ext_iff]
    rw [hki]; simpa [y, Pi.single_apply, hneq, heq] using hxy

/-- Counterexample showing `α a = 0` is strictly necessary in Theorem 4.1 (L503–512). -/
theorem theorem41_counterexample_without_alpha_a (K : Type*) [Field K] :
    let α := trivialAlpha K 0
    let ω := trivialOmega K 0
    let a : TrivialCosymp K 1 := TrivialCosymp.ofVec K 1 (fun _ ↦ 1)
    let φ : TrivialCosymp K 1 →ₗ[K] TrivialCosymp K 1 := 0
    IsCosymplectic α ω ∧ JacobiJordan.IsAdmissiblePair φ a ∧
      (∀ x : TrivialCosymp K 1, α (φ x) = 0) ∧ (∀ x : TrivialCosymp K 1, ω (φ x) a = 0) ∧
      ∀ t : K, ¬ IsCosymplectic
        (DoubleExt.extOneForm α 0 t : Module.Dual K
          (DoubleExt K (TrivialCosymp K 1) (omegaPhi ω φ) φ ((2 : K)⁻¹ • ω a) a
            (omegaPhi_isSymm ω φ)))
        (DoubleExt.extBilin ω) := by
  refine ⟨isCosymplectic_trivialCosymp K 0, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun t hc ↦ ?_⟩
  · rw [JacobiJordan.isAdmissiblePair_iff]
    exact ⟨fun _ _ ↦ by simp [TrivialCosymp.mul_eq_zero], rfl, fun _ ↦ by
      simp [TrivialCosymp.mul_eq_zero]⟩
  · have hdd := hc.alpha_mul DoubleExt.dVec DoubleExt.dVec; simp at hdd

/-- Counterexample showing `α a = 0` is strictly necessary in Theorem 4.2 (L538–550). -/
theorem theorem42_counterexample_without_alpha_a (K : Type*) [Field K] :
    let α := trivialAlpha K 0
    let ω := trivialOmega K 0
    let a : TrivialCosymp K 1 := TrivialCosymp.ofVec K 1 (fun _ ↦ 1)
    let φ : TrivialCosymp K 1 →ₗ[K] TrivialCosymp K 1 := 0
    IsCosymplectic α ω ∧ JacobiJordan.IsAdmissiblePair φ a ∧
      (∀ x y : TrivialCosymp K 1, ω (φ x) y = ω x (φ y)) ∧
      (∀ x : TrivialCosymp K 1, (2 : K)⁻¹ * ω a x = -α (φ x)) ∧
      ∀ t : K, ¬ IsCosymplectic
        (DoubleExt.extOneForm α 1 t :
          Module.Dual K (DoubleExt K (TrivialCosymp K 1) 0 φ (-(α ∘ₗ φ)) a ⟨fun _ _ ↦ rfl⟩))
        (DoubleExt.extBilin ω) := by
  refine ⟨isCosymplectic_trivialCosymp K 0, ?_, fun _ _ ↦ rfl, fun _ ↦ by simp, fun t hc ↦ ?_⟩
  · rw [JacobiJordan.isAdmissiblePair_iff]
    exact ⟨fun _ _ ↦ by simp [TrivialCosymp.mul_eq_zero], rfl, fun _ ↦ by
      simp [TrivialCosymp.mul_eq_zero]⟩
  · have hdd := hc.alpha_mul DoubleExt.dVec DoubleExt.dVec; simp at hdd

/-- Counterexample to the literal statement of Theorem 4.3 (L566–568): the 1D nontrivial
cosymplectic JJ-algebra `(TrivialCosymp K 1, trivialAlpha K 0, trivialOmega K 0)` is not
isomorphic to any finite-dimensional double extension. -/
theorem not_exists_doubleExt_finrank_eq_one (K : Type*) [Field K] :
    Nontrivial (TrivialCosymp K 1) ∧ IsJacobiJordan (TrivialCosymp K 1) ∧
      IsCosymplectic (trivialAlpha K 0) (trivialOmega K 0) ∧
      Module.finrank K (TrivialCosymp K 1) = 1 ∧
      ∀ (J : Type*) [NonUnitalNonAssocCommRing J] [Module K J] [FiniteDimensional K J]
        (θ : LinearMap.BilinForm K J) (hθ : θ.IsSymm) (φ : J →ₗ[K] J)
        (lam : Module.Dual K J) (a : J)
        (α' : Module.Dual K (DoubleExt K J θ φ lam a hθ))
        (ω' : LinearMap.BilinForm K (DoubleExt K J θ φ lam a hθ)),
        IsEmpty (CosymplecticEquiv (trivialAlpha K 0) (trivialOmega K 0) α' ω') := by
  refine ⟨⟨⟨TrivialCosymp.ofVec K 1 1, 0, fun h ↦ one_ne_zero (congrFun (congrArg
    TrivialCosymp.toVec h) 0)⟩⟩, inferInstance, isCosymplectic_trivialCosymp K 0,
    TrivialCosymp.finrank_eq, fun J _ _ _ θ _ φ lam a α' ω' ↦ ⟨fun eqv ↦ ?_⟩⟩
  have h1 := eqv.toLinearEquiv.finrank_eq
  rw [TrivialCosymp.finrank_eq, DoubleExt.finrank_eq] at h1; omega

end TrivialAndCounterexamples

/-! ### 4. Repaired Theorem 4.3 (`3 ≤ finrank K Jtilde`) and 5D `ω(φ ξ, a) ≠ 0` disproof -/

section Theorem43

universe u

private def KerSubalg {K : Type*} {Jtilde : Type u} [Field K]
    [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde]
    {αtilde : Module.Dual K Jtilde} {ωtilde : LinearMap.BilinForm K Jtilde}
    (_htilde : IsCosymplectic αtilde ωtilde) : Type u := LinearMap.ker αtilde

section KerSubalgInst
variable {K : Type*} {Jtilde : Type u} [Field K] [NonUnitalNonAssocCommRing Jtilde]
  [Module K Jtilde] {αtilde : Module.Dual K Jtilde} {ωtilde : LinearMap.BilinForm K Jtilde}
  (htilde : IsCosymplectic αtilde ωtilde)

private instance : AddCommGroup (KerSubalg htilde) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker αtilde))
private instance : Module K (KerSubalg htilde) :=
  inferInstanceAs (Module K (LinearMap.ker αtilde))
private instance : NonUnitalNonAssocCommRing (KerSubalg htilde) :=
  { (inferInstance : AddCommGroup (KerSubalg htilde)) with
    mul := fun x y ↦ (⟨x.1 * y.1, htilde.alpha_mul x.1 y.1⟩ : LinearMap.ker αtilde),
    left_distrib := fun _ _ _ ↦ Subtype.ext (mul_add _ _ _),
    right_distrib := fun _ _ _ ↦ Subtype.ext (add_mul _ _ _),
    zero_mul := fun _ ↦ Subtype.ext (zero_mul _),
    mul_zero := fun _ ↦ Subtype.ext (mul_zero _),
    mul_comm := fun _ _ ↦ Subtype.ext (mul_comm _ _) }
private instance [IsScalarTower K Jtilde Jtilde] :
    IsScalarTower K (KerSubalg htilde) (KerSubalg htilde) :=
  ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩
private instance [SMulCommClass K Jtilde Jtilde] :
    SMulCommClass K (KerSubalg htilde) (KerSubalg htilde) :=
  ⟨fun r x y ↦ Subtype.ext (by
    change r • (x.1 * y.1) = x.1 * (r • y.1); exact (mul_smul_comm r x.1 y.1).symm)⟩
private instance [IsJacobiJordan Jtilde] : IsJacobiJordan (KerSubalg htilde) :=
  ⟨fun x y z ↦ Subtype.ext (IsJacobiJordan.jacobi x.1 y.1 z.1)⟩
end KerSubalgInst

private lemma mem_orth_pair_iff {K : Type*} {Jtilde : Type u} [Field K] [AddCommGroup Jtilde]
    [Module K Jtilde] (ωtilde : LinearMap.BilinForm K Jtilde) (e d x : Jtilde) :
    x ∈ ωtilde.orthogonal (Submodule.span K {e, d}) ↔ ωtilde e x = 0 ∧ ωtilde d x = 0 := by
  refine ⟨fun hx ↦ by simpa [LinearMap.BilinForm.orthogonal] using hx, fun ⟨he, hd⟩ z hz ↦ ?_⟩
  obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hz
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    he, hd, mul_zero, add_zero]

private structure KerOrthSubalg {K : Type*} {Jtilde : Type u} [Field K]
    [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde] (ωtilde : LinearMap.BilinForm K Jtilde)
    {e d : Jtilde} (_halt : ωtilde.IsAlt) (_hde : ωtilde d e = 1) : Type u where
  toJ : Jtilde
  mem_orth : toJ ∈ ωtilde.orthogonal (Submodule.span K {e, d})

section KerOrthInst
variable {K : Type*} {Jtilde : Type u} [Field K] [NonUnitalNonAssocCommRing Jtilde]
  [Module K Jtilde] {ωtilde : LinearMap.BilinForm K Jtilde} {e d : Jtilde}
  {halt : ωtilde.IsAlt} {hde : ωtilde d e = 1}

local notation "KO" => KerOrthSubalg ωtilde halt hde

private lemma KerOrthSubalg.ext {x y : KO} (h : x.toJ = y.toJ) : x = y := by
  cases x; cases y; congr

private instance : AddCommGroup KO where
  add x y := ⟨x.toJ + y.toJ, Submodule.add_mem _ x.mem_orth y.mem_orth⟩
  zero := ⟨0, Submodule.zero_mem _⟩
  neg x := ⟨-x.toJ, Submodule.neg_mem _ x.mem_orth⟩
  sub x y := ⟨x.toJ - y.toJ, Submodule.sub_mem _ x.mem_orth y.mem_orth⟩
  nsmul n x := ⟨n • x.toJ, Submodule.smul_of_tower_mem _ n x.mem_orth⟩
  zsmul z x := ⟨z • x.toJ, Submodule.smul_of_tower_mem _ z x.mem_orth⟩
  add_assoc _ _ _ := KerOrthSubalg.ext (add_assoc _ _ _)
  zero_add _ := KerOrthSubalg.ext (zero_add _)
  add_zero _ := KerOrthSubalg.ext (add_zero _)
  neg_add_cancel _ := KerOrthSubalg.ext (neg_add_cancel _)
  add_comm _ _ := KerOrthSubalg.ext (add_comm _ _)
  nsmul_zero _ := KerOrthSubalg.ext (zero_nsmul _)
  nsmul_succ _ _ := KerOrthSubalg.ext (succ_nsmul _ _)
  zsmul_zero' x := KerOrthSubalg.ext <| congrArg Subtype.val <|
    (inferInstance : AddCommGroup (ωtilde.orthogonal (Submodule.span K {e, d}))).zsmul_zero'
      ⟨x.toJ, x.mem_orth⟩
  zsmul_succ' n x := KerOrthSubalg.ext <| congrArg Subtype.val <|
    (inferInstance : AddCommGroup (ωtilde.orthogonal (Submodule.span K {e, d}))).zsmul_succ'
      n ⟨x.toJ, x.mem_orth⟩
  zsmul_neg' n x := KerOrthSubalg.ext <| congrArg Subtype.val <|
    (inferInstance : AddCommGroup (ωtilde.orthogonal (Submodule.span K {e, d}))).zsmul_neg'
      n ⟨x.toJ, x.mem_orth⟩
  sub_eq_add_neg _ _ := KerOrthSubalg.ext (sub_eq_add_neg _ _)

private instance : Module K KO where
  smul r x := ⟨r • x.toJ, Submodule.smul_mem _ r x.mem_orth⟩
  one_smul _ := KerOrthSubalg.ext (one_smul K _)
  mul_smul _ _ _ := KerOrthSubalg.ext (mul_smul _ _ _)
  smul_zero _ := KerOrthSubalg.ext (smul_zero _)
  smul_add _ _ _ := KerOrthSubalg.ext (smul_add _ _ _)
  add_smul _ _ _ := KerOrthSubalg.ext (add_smul _ _ _)
  zero_smul _ := KerOrthSubalg.ext (zero_smul K _)

private def projJ (ωtilde : LinearMap.BilinForm K Jtilde) {e d : Jtilde}
    (halt : ωtilde.IsAlt) (hde : ωtilde d e = 1) : Jtilde →ₗ[K] KerOrthSubalg ωtilde halt hde where
  toFun u := ⟨u - ωtilde u e • d - ωtilde d u • e, (mem_orth_pair_iff ωtilde e d _).mpr
    ⟨by
      have hed : ωtilde e d = -1 := by rw [← halt.neg_eq, hde]
      have heu : ωtilde e u = -ωtilde u e := (halt.neg_eq u e).symm
      simp [halt.self_eq_zero, hed, heu],
     by simp [halt.self_eq_zero, hde]⟩⟩
  map_add' _ _ := KerOrthSubalg.ext <| by
    change (_ - _ - _) = (_ - _ - _) + (_ - _ - _)
    simp only [map_add, LinearMap.add_apply, add_smul]; module
  map_smul' _ _ := KerOrthSubalg.ext <| by
    change (_ - _ - _) = _ • (_ - _ - _)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

private lemma projJ_toJ (u : Jtilde) :
    (projJ ωtilde halt hde u).toJ = u - ωtilde u e • d - ωtilde d u • e := rfl

private lemma projJ_mem {u : Jtilde} (hu : u ∈ ωtilde.orthogonal (Submodule.span K {e, d})) :
    (projJ ωtilde halt hde u).toJ = u := by
  obtain ⟨he, hd⟩ := (mem_orth_pair_iff ωtilde e d u).mp hu
  have hue : ωtilde u e = 0 := by rw [← halt.neg_eq, he, neg_zero]
  rw [projJ_toJ, hue, hd, zero_smul, zero_smul, sub_zero, sub_zero]

private instance : NonUnitalNonAssocCommRing KO :=
  { (inferInstance : AddCommGroup KO) with
    mul := fun x y ↦ projJ ωtilde halt hde (x.toJ * y.toJ),
    left_distrib := fun x y z ↦ KerOrthSubalg.ext <| by
      change (projJ ωtilde halt hde (x.toJ * (y.toJ + z.toJ))).toJ = _
      rw [mul_add, map_add]; rfl,
    right_distrib := fun x y z ↦ KerOrthSubalg.ext <| by
      change (projJ ωtilde halt hde ((x.toJ + y.toJ) * z.toJ)).toJ = _
      rw [add_mul, map_add]; rfl,
    zero_mul := fun x ↦ KerOrthSubalg.ext <| by
      change (projJ ωtilde halt hde (0 * x.toJ)).toJ = 0; rw [zero_mul, map_zero]; rfl,
    mul_zero := fun x ↦ KerOrthSubalg.ext <| by
      change (projJ ωtilde halt hde (x.toJ * 0)).toJ = 0; rw [mul_zero, map_zero]; rfl,
    mul_comm := fun x y ↦ KerOrthSubalg.ext <| by
      change (projJ ωtilde halt hde (x.toJ * y.toJ)).toJ =
        (projJ ωtilde halt hde (y.toJ * x.toJ)).toJ
      rw [mul_comm x.toJ y.toJ] }

private instance [IsScalarTower K Jtilde Jtilde] : IsScalarTower K KO KO :=
  ⟨fun r x y ↦ KerOrthSubalg.ext <| by
    change (projJ ωtilde halt hde ((r • x.toJ) * y.toJ)).toJ =
      r • (projJ ωtilde halt hde (x.toJ * y.toJ)).toJ
    rw [smul_mul_assoc, map_smul]; rfl⟩

private instance [SMulCommClass K Jtilde Jtilde] : SMulCommClass K KO KO :=
  ⟨fun r x y ↦ KerOrthSubalg.ext <| by
    change r • (projJ ωtilde halt hde (x.toJ * y.toJ)).toJ =
      (projJ ωtilde halt hde (x.toJ * (r • y.toJ))).toJ
    rw [mul_smul_comm, map_smul]; rfl⟩

end KerOrthInst

private lemma exists_annihilator_ker_reeb {K : Type*} {Jtilde : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde]
    [IsScalarTower K Jtilde Jtilde] [SMulCommClass K Jtilde Jtilde] [IsJacobiJordan Jtilde]
    [FiniteDimensional K Jtilde] {αtilde : Module.Dual K Jtilde}
    {ωtilde : LinearMap.BilinForm K Jtilde} (htilde : IsCosymplectic αtilde ωtilde)
    (hdim : 3 ≤ Module.finrank K Jtilde) :
    ∃ e : Jtilde, αtilde e = 0 ∧ e ≠ 0 ∧ ∀ u : Jtilde, e * u = 0 := by
  let ξ := reebVector htilde.toIsAlmostCosymplectic
  have hξ2 : ξ * ξ = 0 := congrArg Subtype.val <| htilde.restrict_nondegenerate.1
    ⟨ξ * ξ, LinearMap.mem_ker.mpr (htilde.alpha_mul ξ ξ)⟩ fun y ↦ by
      have hcyc := htilde.omega_cyclic y.1 ξ ξ
      simp only [ξ, reebVector_omega_right, zero_add, add_zero] at hcyc; exact hcyc
  have hξ_sq : ∀ u : Jtilde, ξ * (ξ * u) = 0 := fun u ↦ by
    have hjac := IsJacobiJordan.jacobi ξ ξ u
    rw [hξ2, zero_mul, zero_add, mul_comm u ξ, mul_comm (ξ * u) ξ, ← two_smul K] at hjac
    simpa [smul_smul, inv_mul_cancel₀ h2] using congrArg ((2 : K)⁻¹ • ·) hjac
  have hfin_ker : 2 ≤ Module.finrank K (LinearMap.ker αtilde) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker αtilde
    have hle : Module.finrank K (LinearMap.range αtilde) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range αtilde)
    omega
  let eKer : KerSubalg htilde ≃ₗ[K] LinearMap.ker αtilde :=
    LinearEquiv.refl K (LinearMap.ker αtilde)
  have : FiniteDimensional K (KerSubalg htilde) := eKer.symm.finiteDimensional
  have : Nontrivial (KerSubalg htilde) := Module.finrank_pos_iff.mp <| by
    rw [eKer.finrank_eq]; omega
  obtain ⟨e₀, he₀_ne, he₀_ann⟩ := JacobiJordan.exists_ne_zero_mem_annihilator h2 h3
    (K := K) (A := KerSubalg htilde)
  have he₀_mul : ∀ y : Jtilde, αtilde y = 0 → e₀.1 * y = 0 := fun y hy ↦
    congrArg Subtype.val (he₀_ann (⟨y, hy⟩ : LinearMap.ker αtilde))
  by_cases hξe : ξ * e₀.1 = 0
  · refine ⟨e₀.1, LinearMap.mem_ker.mp e₀.2, fun h0 ↦ he₀_ne (Subtype.ext h0), fun u ↦ ?_⟩
    have hu : u - αtilde u • ξ ∈ LinearMap.ker αtilde := by simp [LinearMap.mem_ker, ξ]
    calc e₀.1 * u = e₀.1 * (u - αtilde u • ξ) + αtilde u • (e₀.1 * ξ) := by
            rw [← mul_smul_comm, ← mul_add, sub_add_cancel]
      _ = 0 := by rw [he₀_mul _ hu, mul_comm e₀.1 ξ, hξe, smul_zero, add_zero]
  · refine ⟨ξ * e₀.1, htilde.alpha_mul ξ e₀.1, hξe, fun u ↦ ?_⟩
    have hker : ∀ y : Jtilde, αtilde y = 0 → (ξ * e₀.1) * y = 0 := fun y hy ↦ by
      have hjac := IsJacobiJordan.jacobi ξ e₀.1 y
      rw [he₀_mul y hy, zero_mul, add_zero, mul_comm (y * ξ) e₀.1,
        he₀_mul (y * ξ) (htilde.alpha_mul y ξ), add_zero] at hjac
      exact hjac
    have hu : u - αtilde u • ξ ∈ LinearMap.ker αtilde := by simp [LinearMap.mem_ker, ξ]
    calc (ξ * e₀.1) * u = (ξ * e₀.1) * (u - αtilde u • ξ) + αtilde u • ((ξ * e₀.1) * ξ) := by
            rw [← mul_smul_comm, ← mul_add, sub_add_cancel]
      _ = 0 := by rw [hker _ hu, mul_comm (ξ * e₀.1) ξ, hξ_sq e₀.1, smul_zero, add_zero]

/-- Repaired Theorem 4.3 (L566–597): every cosymplectic Jacobi–Jordan algebra of dimension `≥ 3`
over a field of characteristic not `2` or `3` is cosymplectically isomorphic to a first-case
double extension of a codimension-`2` cosymplectic Jacobi–Jordan algebra (without
`ω (φ ξ) a = 0`). -/
theorem exists_cosymplecticDoubleExt_of_three_le_finrank {K : Type*} {Jtilde : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing Jtilde] [Module K Jtilde]
    [IsScalarTower K Jtilde Jtilde] [SMulCommClass K Jtilde Jtilde] [IsJacobiJordan Jtilde]
    [FiniteDimensional K Jtilde] {αtilde : Module.Dual K Jtilde}
    {ωtilde : LinearMap.BilinForm K Jtilde} (htilde : IsCosymplectic αtilde ωtilde)
    (hdim : 3 ≤ Module.finrank K Jtilde) :
    ∃ (J : Type u) (_ : NonUnitalNonAssocCommRing J) (_ : Module K J)
      (_ : IsScalarTower K J J) (_ : SMulCommClass K J J) (_ : IsJacobiJordan J)
      (_ : FiniteDimensional K J) (α : Module.Dual K J) (ω : LinearMap.BilinForm K J)
      (φ : J →ₗ[K] J) (a : J) (t : K),
      IsCosymplectic α ω ∧ JacobiJordan.IsAdmissiblePair φ a ∧ α a = 0 ∧
        (∀ x : J, α (φ x) = 0) ∧
        Nonempty (CosymplecticEquiv
          (DoubleExt.extOneForm α 0 t : Module.Dual K
            (DoubleExt K J (omegaPhi ω φ) φ ((2 : K)⁻¹ • ω a) a (omegaPhi_isSymm ω φ)))
          (DoubleExt.extBilin ω) αtilde ωtilde) := by
  obtain ⟨e, hαe, he0, he_ann⟩ := exists_annihilator_ker_reeb h2 h3 htilde hdim
  obtain ⟨w, hw_ker, hwe⟩ : ∃ w : Jtilde, αtilde w = 0 ∧ ωtilde w e ≠ 0 := by
    by_contra! h0
    exact he0 (congrArg Subtype.val <| htilde.restrict_nondegenerate.2 ⟨e, hαe⟩ fun w ↦ h0 w.1 w.2)
  let d : Jtilde := (ωtilde w e)⁻¹ • w
  have hαd : αtilde d = 0 := by simp [d, hw_ker]
  have hde : ωtilde d e = 1 := by simp [d, inv_mul_cancel₀ hwe]
  have hed : ωtilde e d = -1 := by rw [← htilde.isAlt.neg_eq, hde]
  let J := KerOrthSubalg ωtilde htilde.isAlt hde
  let π := projJ ωtilde htilde.isAlt hde
  have hmul_e : ∀ u v : Jtilde, ωtilde (u * v) e = 0 := fun u v ↦ by
    have hcyc := htilde.omega_cyclic u v e
    rw [mul_comm v e, he_ann v, he_ann u, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero, add_zero] at hcyc
    exact hcyc
  have hmul_proj : ∀ u v : Jtilde, u * v = (π (u * v)).toJ + ωtilde d (u * v) • e := fun u v ↦ by
    rw [projJ_toJ, hmul_e u v, zero_smul, sub_zero, sub_add_cancel]
  have hJJ_J : IsJacobiJordan J := ⟨fun x y z ↦ KerOrthSubalg.ext <| by
    have step : ∀ p q r : J, ((p * q) * r).toJ = (π ((p.toJ * q.toJ) * r.toJ)).toJ := fun p q r ↦ by
      have hsub : (p * q).toJ = p.toJ * q.toJ - ωtilde d (p.toJ * q.toJ) • e := by
        change (π (p.toJ * q.toJ)).toJ = _; rw [projJ_toJ, hmul_e, zero_smul, sub_zero]
      change (π ((p * q).toJ * r.toJ)).toJ = _
      rw [hsub, sub_mul, smul_mul_assoc, he_ann r.toJ, smul_zero, sub_zero]
    change ((x * y) * z).toJ + ((y * z) * x).toJ + ((z * x) * y).toJ = 0
    rw [step x y z, step y z x, step z x y]
    have hadd : ∀ u v : J, u.toJ + v.toJ = (u + v).toJ := fun _ _ ↦ rfl
    rw [hadd, hadd, ← map_add, ← map_add, IsJacobiJordan.jacobi, map_zero]; rfl⟩
  let eLin : J ≃ₗ[K] ωtilde.orthogonal (Submodule.span K {e, d}) :=
    { toFun := fun x ↦ ⟨x.toJ, x.mem_orth⟩, invFun := fun v ↦ ⟨v.1, v.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hFD_J : FiniteDimensional K J := eLin.symm.finiteDimensional
  let α : Module.Dual K J :=
    { toFun := fun x ↦ αtilde x.toJ, map_add' := fun _ _ ↦ map_add αtilde _ _,
      map_smul' := fun _ _ ↦ map_smul αtilde _ _ }
  let ω : LinearMap.BilinForm K J :=
    LinearMap.mk₂ K (fun x y ↦ ωtilde x.toJ y.toJ)
      (fun _ _ _ ↦ LinearMap.congr_fun (map_add ωtilde _ _) _)
      (fun _ _ _ ↦ LinearMap.congr_fun (map_smul ωtilde _ _) _)
      (fun _ _ _ ↦ map_add (ωtilde _) _ _) (fun _ _ _ ↦ map_smul (ωtilde _) _ _)
  have hα_proj : ∀ u : Jtilde, αtilde (π u).toJ = αtilde u := fun u ↦ by
    rw [projJ_toJ, map_sub, map_sub, map_smul αtilde _ d, map_smul αtilde _ e, hαd, hαe,
      smul_zero, smul_zero, sub_zero, sub_zero]
  let ξ := reebVector htilde.toIsAlmostCosymplectic
  have hξ_orth : ξ ∈ ωtilde.orthogonal (Submodule.span K {e, d}) :=
    (mem_orth_pair_iff ωtilde e d ξ).mpr ⟨reebVector_omega_right _ e, reebVector_omega_right _ d⟩
  have hcos_J : IsCosymplectic α ω := by
    refine ⟨⟨fun x ↦ htilde.isAlt x.toJ, fun h0 ↦ one_ne_zero (α := K) (by
        simpa [α, ξ] using LinearMap.congr_fun h0 ⟨ξ, hξ_orth⟩),
      nondegenerate_of_isAlt_sep (fun x ↦ htilde.isAlt x.1.toJ) fun x hx ↦
        Subtype.ext <| KerOrthSubalg.ext ?_⟩,
      fun x y ↦ by change αtilde (π (x.toJ * y.toJ)).toJ = 0; rw [hα_proj, htilde.alpha_mul],
      fun x y z ↦ ?_⟩
    · refine congrArg Subtype.val <| htilde.restrict_nondegenerate.1
        ⟨x.1.toJ, LinearMap.mem_ker.mp x.2⟩ fun z ↦ ?_
      obtain ⟨hex, hdx⟩ := (mem_orth_pair_iff ωtilde e d x.1.toJ).mp x.1.mem_orth
      have hxe : ωtilde x.1.toJ e = 0 := by rw [← htilde.isAlt.neg_eq, hex, neg_zero]
      have hxd : ωtilde x.1.toJ d = 0 := by rw [← htilde.isAlt.neg_eq, hdx, neg_zero]
      have hz' : π z.1 ∈ LinearMap.ker α := by
        simp only [LinearMap.mem_ker]; change αtilde (π z.1).toJ = 0
        rw [hα_proj]; exact LinearMap.mem_ker.mp z.2
      have hxz := hx ⟨π z.1, hz'⟩
      change ωtilde x.1.toJ (π z.1).toJ = 0 at hxz
      have hxd_mul : ωtilde x.1.toJ (ωtilde z.1 e • d) = 0 := by rw [map_smul, hxd, smul_zero]
      have hxe_mul : ωtilde x.1.toJ (ωtilde d z.1 • e) = 0 := by rw [map_smul, hxe, smul_zero]
      rw [projJ_toJ, map_sub, map_sub, hxd_mul, hxe_mul, sub_zero, sub_zero] at hxz
      exact hxz
    · have hpair : ∀ p q r : J, ω (p * q) r = ωtilde (p.toJ * q.toJ) r.toJ := fun p q r ↦ by
        obtain ⟨her, hdr⟩ := (mem_orth_pair_iff ωtilde e d r.toJ).mp r.mem_orth
        have hed1 : ωtilde (ωtilde (p.toJ * q.toJ) e • d) r.toJ = 0 := by
          rw [map_smul, LinearMap.smul_apply, hdr, smul_zero]
        have hed2 : ωtilde (ωtilde d (p.toJ * q.toJ) • e) r.toJ = 0 := by
          rw [map_smul, LinearMap.smul_apply, her, smul_zero]
        change ωtilde (projJ ωtilde htilde.isAlt hde (p.toJ * q.toJ)).toJ r.toJ = _
        rw [projJ_toJ, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hed1, hed2,
          sub_zero, sub_zero]
      rw [hpair x y z, hpair y z x, hpair z x y]; exact htilde.omega_cyclic x.toJ y.toJ z.toJ
  let a : J := π (d * d)
  have ha_val : a.toJ = d * d := by
    have hdd_d : ωtilde (d * d) d = 0 := by
      have h3dd : (3 : K) • ωtilde (d * d) d = 0 := by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        exact htilde.omega_cyclic d d d
      have h := congrArg ((3 : K)⁻¹ • ·) h3dd
      rw [smul_zero, ← mul_smul, inv_mul_cancel₀ h3, one_smul] at h; exact h
    exact projJ_mem <| (mem_orth_pair_iff ωtilde e d (d * d)).mpr
      ⟨by rw [← htilde.isAlt.neg_eq, hmul_e, neg_zero],
       by rw [← htilde.isAlt.neg_eq, hdd_d, neg_zero]⟩
  let φ : J →ₗ[K] J :=
    { toFun := fun x ↦ π (d * x.toJ),
      map_add' := fun x y ↦ by change π (d * (x.toJ + y.toJ)) = _; rw [mul_add, map_add],
      map_smul' := fun r x ↦ by
        change π (d * (r • x.toJ)) = _; rw [mul_smul_comm, map_smul]; rfl }
  have hd_mul_x : ∀ x : J, d * x.toJ = (φ x).toJ + ((2 : K)⁻¹ * ω a x) • e := fun x ↦ by
    have h0 := hmul_proj d x.toJ
    have hcyc := htilde.omega_cyclic d d x.toJ
    rw [mul_comm x.toJ d, ← htilde.isAlt.neg_eq d (d * x.toJ)] at hcyc
    have h2ω : (2 : K) * ωtilde d (d * x.toJ) = ω a x := by
      change _ = ωtilde a.toJ x.toJ; rw [ha_val]; linear_combination -hcyc
    have hω_eq : ωtilde d (d * x.toJ) = (2 : K)⁻¹ * ω a x := by
      simpa [← mul_assoc, inv_mul_cancel₀ h2] using congrArg ((2 : K)⁻¹ * ·) h2ω
    rwa [hω_eq] at h0
  have hx_mul_y : ∀ x y : J, x.toJ * y.toJ = (x * y).toJ + omegaPhi ω φ x y • e := fun x y ↦ by
    have h0 := hmul_proj x.toJ y.toJ
    have hcyc := htilde.omega_cyclic x.toJ y.toJ d
    obtain ⟨hey, _⟩ := (mem_orth_pair_iff ωtilde e d y.toJ).mp y.mem_orth
    obtain ⟨hex, _⟩ := (mem_orth_pair_iff ωtilde e d x.toJ).mp x.mem_orth
    have h1 : ωtilde (d * x.toJ) y.toJ = ω (φ x) y := by
      rw [hd_mul_x x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hey, mul_zero, add_zero]; rfl
    have h2' : ωtilde (y.toJ * d) x.toJ = ω (φ y) x := by
      rw [mul_comm, hd_mul_x y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hex, mul_zero, add_zero]; rfl
    rw [← htilde.isAlt.neg_eq d (x.toJ * y.toJ), h1, h2'] at hcyc
    have hω_eq : ωtilde d (x.toJ * y.toJ) = omegaPhi ω φ x y := by
      rw [omegaPhi_apply]; linear_combination -hcyc
    rwa [hω_eq] at h0
  let t : K := αtilde d; let θ := omegaPhi ω φ
  have hθ_sym : θ.IsSymm := omegaPhi_isSymm ω φ
  let lam : Module.Dual K J := (2 : K)⁻¹ • ω a
  let ofExt : DoubleExt K J θ φ lam a hθ_sym → Jtilde :=
    fun p ↦ p.toProd.1 • d + p.toProd.2.1.toJ + p.toProd.2.2 • e
  let toExt : Jtilde → DoubleExt K J θ φ lam a hθ_sym :=
    fun u ↦ DoubleExt.ofProd K J θ φ lam a hθ_sym (ωtilde u e, π u, ωtilde d u)
  let eqv : CosymplecticEquiv (DoubleExt.extOneForm α 0 t) (DoubleExt.extBilin ω) αtilde ωtilde :=
    { toFun := ofExt, invFun := toExt,
      left_inv := fun p ↦ DoubleExt.ext <| by
        obtain ⟨hex, hdx⟩ := (mem_orth_pair_iff ωtilde e d p.toProd.2.1.toJ).mp
          p.toProd.2.1.mem_orth
        have hxe : ωtilde p.toProd.2.1.toJ e = 0 := by rw [← htilde.isAlt.neg_eq, hex, neg_zero]
        have hpd : (π d).toJ = 0 := by
          rw [projJ_toJ, hde, htilde.isAlt.self_eq_zero, one_smul, zero_smul, sub_self, sub_zero]
        have hpe : (π e).toJ = 0 := by
          rw [projJ_toJ, htilde.isAlt.self_eq_zero, hde, zero_smul, one_smul, sub_zero, sub_self]
        dsimp only [toExt, ofExt]; rw [DoubleExt.toProd_ofProd]
        refine Prod.ext (by simp [htilde.isAlt.self_eq_zero, hxe, hde]) <| Prod.ext
          (KerOrthSubalg.ext <| by
            change (π (p.toProd.1 • d + p.toProd.2.1.toJ + p.toProd.2.2 • e)).toJ =
              p.toProd.2.1.toJ
            have hs1 : (π (p.toProd.1 • d)).toJ = p.toProd.1 • (π d).toJ :=
              congrArg KerOrthSubalg.toJ (map_smul π p.toProd.1 d)
            have hs2 : (π (p.toProd.2.2 • e)).toJ = p.toProd.2.2 • (π e).toJ :=
              congrArg KerOrthSubalg.toJ (map_smul π p.toProd.2.2 e)
            have hadd : ∀ u v : J, (u + v).toJ = u.toJ + v.toJ := fun _ _ ↦ rfl
            rw [map_add, map_add, hadd, hadd, hs1, hs2, hpd, hpe,
              projJ_mem p.toProd.2.1.mem_orth, smul_zero, smul_zero, zero_add, add_zero])
          (by simp [htilde.isAlt.self_eq_zero, hdx, hde]),
      right_inv := fun u ↦ by
        dsimp only [ofExt, toExt]; rw [DoubleExt.toProd_ofProd, projJ_toJ]; abel,
      map_add' := fun x y ↦ by
        dsimp only [ofExt]; simp only [DoubleExt.toProd_add, Prod.fst_add, Prod.snd_add]
        have hadd : ∀ u v : J, (u + v).toJ = u.toJ + v.toJ := fun _ _ ↦ rfl
        rw [hadd]; module,
      map_smul' := fun r x ↦ by
        dsimp only [ofExt]
        simp only [DoubleExt.toProd_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply]
        have hsmul : ∀ (c : K) (u : J), (c • u).toJ = c • u.toJ := fun _ _ ↦ rfl
        rw [hsmul]; module,
      map_mul' := fun p q ↦ by
        have he_mul_r : ∀ z : Jtilde, z * e = 0 := fun z ↦ by rw [mul_comm, he_ann z]
        have hpq_exp : ofExt p * ofExt q =
            (p.toProd.1 * q.toProd.1) • (d * d) + p.toProd.1 • (d * q.toProd.2.1.toJ) +
            q.toProd.1 • (d * p.toProd.2.1.toJ) + p.toProd.2.1.toJ * q.toProd.2.1.toJ := by
          dsimp only [ofExt]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, he_ann, he_mul_r,
            smul_zero, add_zero]
          rw [mul_comm p.toProd.2.1.toJ d]; module
        rw [hpq_exp, ← ha_val, hd_mul_x q.toProd.2.1, hd_mul_x p.toProd.2.1,
          hx_mul_y p.toProd.2.1 q.toProd.2.1]
        dsimp only [ofExt]
        simp only [DoubleExt.toProd_mul, zero_smul, zero_add, LinearMap.smul_apply, smul_eq_mul,
          θ, lam]
        have hadd : ∀ u v : J, (u + v).toJ = u.toJ + v.toJ := fun _ _ ↦ rfl
        have hsmul : ∀ (c : K) (u : J), (c • u).toJ = c • u.toJ := fun _ _ ↦ rfl
        rw [hadd, hadd, hadd, hsmul, hsmul, hsmul]; module,
      map_alpha' := fun p ↦ by
        simp only [ofExt, map_add, map_smul, smul_eq_mul, hαe, mul_zero, add_zero,
          DoubleExt.extOneForm_apply, zero_mul]
        change p.toProd.1 * t + α p.toProd.2.1 = t * p.toProd.1 + α p.toProd.2.1; ring,
      map_omega' := fun p q ↦ by
        obtain ⟨hex, hdx⟩ := (mem_orth_pair_iff ωtilde e d p.toProd.2.1.toJ).mp
          p.toProd.2.1.mem_orth
        obtain ⟨hey, hdy⟩ := (mem_orth_pair_iff ωtilde e d q.toProd.2.1.toJ).mp
          q.toProd.2.1.mem_orth
        have hxe : ωtilde p.toProd.2.1.toJ e = 0 := by rw [← htilde.isAlt.neg_eq, hex, neg_zero]
        have hxd : ωtilde p.toProd.2.1.toJ d = 0 := by rw [← htilde.isAlt.neg_eq, hdx, neg_zero]
        simp only [ofExt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, htilde.isAlt.self_eq_zero, hde, hed, hxe, hxd, hdy, hey,
          mul_zero, mul_one, add_zero, zero_add, DoubleExt.extBilin_apply]
        change q.toProd.1 * (p.toProd.2.2 * -1) + ω p.toProd.2.1 q.toProd.2.1 +
          q.toProd.2.2 * p.toProd.1 =
          ω p.toProd.2.1 q.toProd.2.1 + p.toProd.1 * q.toProd.2.2 - q.toProd.1 * p.toProd.2.2
        ring }
  have hJJ_ext : IsJacobiJordan (DoubleExt K J θ φ lam a hθ_sym) := by
    rw [isJacobiJordan_iff]
    intro p q r
    exact EquivLike.injective eqv <| by
      simpa only [map_add, map_mul, map_zero] using IsJacobiJordan.jacobi (eqv p) (eqv q) (eqv r)
  have hadm : JacobiJordan.IsAdmissiblePair φ a := by
    rw [JacobiJordan.isAdmissiblePair_iff]
    obtain ⟨_, _, hAd, hφa, hφ2, _, _, _⟩ := (DoubleExt.isJacobiJordan_iff h2 h3).mp hJJ_ext
    exact ⟨fun x y ↦ by
      have hxy := hAd x y; simp only [JacobiJordan.adjointRep_apply] at hxy
      rw [hxy, mul_comm y (φ x)]; abel, hφa, hφ2⟩
  exact ⟨J, inferInstance, inferInstance, inferInstance, inferInstance, hJJ_J, hFD_J,
    α, ω, φ, a, t, hcos_J, hadm,
    by change αtilde a.toJ = 0; rw [ha_val]; exact htilde.alpha_mul d d,
    fun x ↦ hα_proj (d * x.toJ) ▸ htilde.alpha_mul d x.toJ, ⟨eqv⟩⟩

private def J51Counter (K : Type*) : Type _ := Fin 5 → K

namespace J51Counter
private def ofVec {K : Type*} (f : Fin 5 → K) : J51Counter K := f
private def toVec {K : Type*} (x : J51Counter K) : Fin 5 → K := x
@[ext] private lemma ext {K : Type*} {x y : J51Counter K} (h : ∀ i, x.toVec i = y.toVec i) :
    x = y := funext h
@[simp] private lemma toVec_ofVec {K : Type*} (f : Fin 5 → K) : (ofVec f).toVec = f := by rfl
variable {K : Type*} [Field K]
private instance : AddCommGroup (J51Counter K) := inferInstanceAs (AddCommGroup (Fin 5 → K))
private instance : Module K (J51Counter K) := inferInstanceAs (Module K (Fin 5 → K))
private instance : FiniteDimensional K (J51Counter K) :=
  inferInstanceAs (FiniteDimensional K (Fin 5 → K))
private instance : Mul (J51Counter K) where
  mul x y := ofVec ![0, x.toVec 0 * y.toVec 0, x.toVec 0 * y.toVec 4 + x.toVec 4 * y.toVec 0,
    x.toVec 0 * y.toVec 2 + x.toVec 2 * y.toVec 0 -
      2 * (x.toVec 1 * y.toVec 4 + x.toVec 4 * y.toVec 1), 0]
@[simp] private lemma toVec_zero : (0 : J51Counter K).toVec = 0 := by rfl
@[simp] private lemma toVec_add (x y : J51Counter K) : (x + y).toVec = x.toVec + y.toVec := by rfl
@[simp] private lemma toVec_sub (x y : J51Counter K) : (x - y).toVec = x.toVec - y.toVec := by rfl
@[simp] private lemma toVec_smul (r : K) (x : J51Counter K) : (r • x).toVec = r • x.toVec := by rfl
@[simp] private lemma toVec_mul (x y : J51Counter K) : (x * y).toVec = ![0, x.toVec 0 * y.toVec 0,
    x.toVec 0 * y.toVec 4 + x.toVec 4 * y.toVec 0, x.toVec 0 * y.toVec 2 + x.toVec 2 * y.toVec 0 -
      2 * (x.toVec 1 * y.toVec 4 + x.toVec 4 * y.toVec 1), 0] := by rfl
private instance : NonUnitalNonAssocCommRing (J51Counter K) where
  left_distrib _ _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
  zero_mul _ := ext fun i ↦ by fin_cases i <;> simp
  mul_zero _ := ext fun i ↦ by fin_cases i <;> simp
  mul_comm _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
private instance : IsScalarTower K (J51Counter K) (J51Counter K) :=
  ⟨fun _ _ _ ↦ ext fun i ↦ by fin_cases i <;> simp <;> ring⟩
private instance : SMulCommClass K (J51Counter K) (J51Counter K) :=
  ⟨fun r x y ↦ ext fun i ↦ by
    change r * (x * y).toVec i = (x * (r • y)).toVec i
    fin_cases i <;> simp <;> ring⟩
private instance : IsJacobiJordan (J51Counter K) :=
  ⟨fun _ _ _ ↦ ext fun i ↦ by fin_cases i <;> simp; ring⟩
end J51Counter

/-- Disproof of the `L596` claim `ω (φ ξ) a = 0` in the proof of Theorem 4.3: on the 5D
cosymplectic JJ-algebra `J_{5,1}` over any field of characteristic not `2`, every admissible
double-extension decomposition `(e, d)` gives `ω (φ ξ) a = -2 * c⁻³ ≠ 0`. -/
theorem exists_cosymplectic_omega_phi_reeb_apply_ne_zero {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) :
    ∃ (Jtilde : Type u) (_ : NonUnitalNonAssocCommRing Jtilde) (_ : Module K Jtilde)
      (_ : IsScalarTower K Jtilde Jtilde) (_ : SMulCommClass K Jtilde Jtilde)
      (_ : IsJacobiJordan Jtilde) (_ : FiniteDimensional K Jtilde)
      (αtilde : Module.Dual K Jtilde) (ωtilde : LinearMap.BilinForm K Jtilde)
      (htilde : IsCosymplectic αtilde ωtilde),
      Module.finrank K Jtilde = 5 ∧
      ∀ (e d : Jtilde),
        αtilde e = 0 → e ≠ 0 → (∀ y : Jtilde, αtilde y = 0 → e * y = 0) →
        reebVector htilde.toIsAlmostCosymplectic * e = 0 →
        αtilde d = 0 → ωtilde d e = 1 →
        ∀ (φ_ξ a : Jtilde),
          (∃ r : K, d * reebVector htilde.toIsAlmostCosymplectic - φ_ξ = r • e) →
          (∃ s : K, d * d - a = s • e) →
          ωtilde φ_ξ a ≠ 0 := by
  let αtilde : Module.Dual K (J51Counter K) := ⟨⟨fun x ↦ x.toVec 4, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let ωtilde : LinearMap.BilinForm K (J51Counter K) :=
    LinearMap.mk₂ K (fun x y ↦ (x.toVec 0 * y.toVec 3 - y.toVec 0 * x.toVec 3) +
        2 * (x.toVec 1 * y.toVec 2 - y.toVec 1 * x.toVec 2))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hα_apply : ∀ x : J51Counter K, αtilde x = x.toVec 4 := fun _ ↦ rfl
  have hω_apply : ∀ x y : J51Counter K,
      ωtilde x y = (x.toVec 0 * y.toVec 3 - y.toVec 0 * x.toVec 3) +
        2 * (x.toVec 1 * y.toVec 2 - y.toVec 1 * x.toVec 2) := fun _ _ ↦ rfl
  have hcos : IsCosymplectic αtilde ωtilde := by
    refine ⟨⟨fun x ↦ by rw [hω_apply]; ring,
      fun h0 ↦ one_ne_zero (α := K) (by
        simpa [hα_apply] using LinearMap.congr_fun h0 (J51Counter.ofVec ![0, 0, 0, 0, 1])),
      nondegenerate_of_isAlt_sep
        (fun x ↦ by change ωtilde x.1 x.1 = 0; rw [hω_apply]; ring)
        fun x hx ↦ Subtype.ext ?_⟩,
      fun _ _ ↦ rfl, fun u v w ↦ by rw [hω_apply, hω_apply, hω_apply]; simp; ring⟩
    have hx4 : x.1.toVec 4 = 0 := LinearMap.mem_ker.mp x.2
    have hx0 : x.1.toVec 0 = 0 := by
      simpa [hω_apply] using
        hx ⟨J51Counter.ofVec ![0, 0, 0, 1, 0], by rw [LinearMap.mem_ker, hα_apply]; simp⟩
    have hx3 : x.1.toVec 3 = 0 := by
      simpa [hω_apply] using
        hx ⟨J51Counter.ofVec ![1, 0, 0, 0, 0], by rw [LinearMap.mem_ker, hα_apply]; simp⟩
    have hx1 : x.1.toVec 1 = 0 := by
      have h0 := hx ⟨J51Counter.ofVec ![0, 0, 1, 0, 0], by rw [LinearMap.mem_ker, hα_apply]; simp⟩
      have h0' : 2 * x.1.toVec 1 = 0 := by simpa [hω_apply, hx0, hx3, -mul_eq_zero] using h0
      exact (mul_eq_zero.mp h0').resolve_left h2
    have hx2 : x.1.toVec 2 = 0 := by
      have h0 := hx ⟨J51Counter.ofVec ![0, 1, 0, 0, 0], by rw [LinearMap.mem_ker, hα_apply]; simp⟩
      have h0' : -(2 * x.1.toVec 2) = 0 := by
        simpa [hω_apply, hx0, hx3, hx1, -mul_eq_zero] using h0
      exact (mul_eq_zero.mp (neg_eq_zero.mp h0')).resolve_left h2
    exact J51Counter.ext fun i ↦ by fin_cases i <;> assumption
  have hξ_eq : reebVector hcos.toIsAlmostCosymplectic = J51Counter.ofVec ![0, 0, 0, 0, 1] :=
    (eq_reebVector_of_alpha_of_omega hcos.toIsAlmostCosymplectic rfl fun y ↦ by
      rw [hω_apply]; simp).symm
  refine ⟨J51Counter K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, αtilde, ωtilde, hcos, Module.finrank_fin_fun K, ?_⟩
  intro e d heα he0 he_ker hξe hdα hde φ_ξ a ⟨r, hφr⟩ ⟨s, has⟩
  have he4 : e.toVec 4 = 0 := heα
  have hmul_e0 := he_ker (J51Counter.ofVec ![1, 0, 0, 0, 0]) rfl
  have he0_c : e.toVec 0 = 0 := by simpa using congrArg (·.toVec 1) hmul_e0
  have he2_c : e.toVec 2 = 0 := by simpa using congrArg (·.toVec 3) hmul_e0
  have he1_c : e.toVec 1 = 0 := by
    have hξe_3 := congrArg (·.toVec 3) hξe; rw [hξ_eq] at hξe_3
    have h1 : -(2 * e.toVec 1) = 0 := by simpa [he0_c, he2_c, he4, -mul_eq_zero] using hξe_3
    exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left h2
  have hd4 : d.toVec 4 = 0 := hdα
  have hde' : d.toVec 0 * e.toVec 3 = 1 := by
    simpa [hω_apply, he0_c, he1_c, he2_c, he4] using hde
  have hd0_ne : d.toVec 0 ≠ 0 := left_ne_zero_of_mul_eq_one hde'
  have hφ_eq : φ_ξ = d * reebVector hcos.toIsAlmostCosymplectic - r • e := by
    calc φ_ξ = d * reebVector hcos.toIsAlmostCosymplectic -
          (d * reebVector hcos.toIsAlmostCosymplectic - φ_ξ) := (sub_sub_cancel _ _).symm
      _ = d * reebVector hcos.toIsAlmostCosymplectic - r • e := by rw [hφr]
  have ha_eq : a = d * d - s • e := by
    calc a = d * d - (d * d - a) := (sub_sub_cancel _ _).symm
      _ = d * d - s • e := by rw [has]
  rw [hφ_eq, ha_eq, hξ_eq]
  have hval : ωtilde (d * J51Counter.ofVec ![0, 0, 0, 0, 1] - r • e) (d * d - s • e) =
      -(2 * (d.toVec 0 * (d.toVec 0 * d.toVec 0))) := by
    rw [hω_apply]
    simp [he0_c, he1_c, he2_c, hd4, -mul_eq_mul_left_iff]
    ring
  rw [hval]
  exact neg_ne_zero.mpr (mul_ne_zero h2 (mul_ne_zero hd0_ne (mul_ne_zero hd0_ne hd0_ne)))

end Theorem43

/-! ### 5. Odd-dimensional examples (`2n + 3 ≥ 5`, L601–638) and L627–635 disproof -/

section OddDimExamples

/-- Linear map `φ(e_{2n+1}) = ∑_{i < 2n} φv_i e_i`, `φ(e_i) = 0` on `TrivialCosymp K (2n + 1)`. -/
def oddDimPhi (K : Type*) [Field K] (n : ℕ) (φv : Fin (2 * n) → K) :
    TrivialCosymp K (2 * n + 1) →ₗ[K] TrivialCosymp K (2 * n + 1) where
  toFun x := TrivialCosymp.ofVec K (2 * n + 1)
    (Fin.snoc (α := fun _ ↦ K) (fun k : Fin (2 * n) ↦ x.toVec (Fin.last (2 * n)) * φv k) 0)
  map_add' _ _ := TrivialCosymp.ext <| Fin.lastCases (by simp) (fun k ↦ by simp; ring)
  map_smul' _ _ := TrivialCosymp.ext <| Fin.lastCases (by simp) (fun k ↦ by simp; ring)

@[simp, grind =]
theorem oddDimPhi_toVec {K : Type*} [Field K] (n : ℕ) (φv : Fin (2 * n) → K)
    (x : TrivialCosymp K (2 * n + 1)) :
    (oddDimPhi K n φv x).toVec =
      Fin.snoc (α := fun _ ↦ K) (fun k : Fin (2 * n) ↦ x.toVec (Fin.last (2 * n)) * φv k) 0 := by
  rfl

/-- Vector `a = ∑_{i < 2n} av_i e_i` in `TrivialCosymp K (2 * n + 1)`. -/
def oddDimA (K : Type*) [Field K] (n : ℕ) (av : Fin (2 * n) → K) :
    TrivialCosymp K (2 * n + 1) :=
  TrivialCosymp.ofVec K (2 * n + 1) (Fin.snoc (α := fun _ ↦ K) av 0)

@[simp, grind =]
theorem oddDimA_toVec {K : Type*} [Field K] (n : ℕ) (av : Fin (2 * n) → K) :
    (oddDimA K n av).toVec = Fin.snoc (α := fun _ ↦ K) av 0 := by rfl

/-- Odd-dimensional `(2n + 3)` cosymplectic double extension of `TrivialCosymp K (2 * n + 1)`. -/
abbrev oddDimExample (K : Type*) [Field K] (n : ℕ) (φv av : Fin (2 * n) → K) : Type _ :=
  DoubleExt K (TrivialCosymp K (2 * n + 1))
    (omegaPhi (trivialOmega K n) (oddDimPhi K n φv))
    (oddDimPhi K n φv)
    ((2 : K)⁻¹ • trivialOmega K n (oddDimA K n av))
    (oddDimA K n av)
    (omegaPhi_isSymm _ _)

theorem oddDimExample_def (K : Type*) [Field K] (n : ℕ) (φv av : Fin (2 * n) → K) :
    oddDimExample K n φv av = DoubleExt K (TrivialCosymp K (2 * n + 1))
      (omegaPhi (trivialOmega K n) (oddDimPhi K n φv)) (oddDimPhi K n φv)
      ((2 : K)⁻¹ • trivialOmega K n (oddDimA K n av)) (oddDimA K n av)
      (omegaPhi_isSymm _ _) := by rfl

private theorem oddDim_isAdmissiblePair {K : Type*} [Field K] (n : ℕ)
    (φv av : Fin (2 * n) → K) :
    JacobiJordan.IsAdmissiblePair (oddDimPhi K n φv) (oddDimA K n av) := by
  rw [JacobiJordan.isAdmissiblePair_iff]
  have hφ2 (x) : oddDimPhi K n φv (oddDimPhi K n φv x) = 0 :=
    TrivialCosymp.ext <| Fin.lastCases (by simp) (fun _ ↦ by simp)
  exact ⟨fun _ _ ↦ TrivialCosymp.ext fun j ↦ by simp [TrivialCosymp.mul_eq_zero],
    TrivialCosymp.ext <| Fin.lastCases (by simp) (fun _ ↦ by simp),
    fun x ↦ by rw [hφ2 x, smul_zero, TrivialCosymp.mul_eq_zero, neg_zero]⟩

theorem oddDimExample_omega_phi_apply_a_eq_zero {K : Type*} [Field K] (n : ℕ)
    (φv av : Fin (2 * n) → K)
    (hcompat : ∀ i : Fin n, φv (rightHalfIdx i) * av (leftHalfIdx i) =
      φv (leftHalfIdx i) * av (rightHalfIdx i)) (x : TrivialCosymp K (2 * n + 1)) :
    trivialOmega K n (oddDimPhi K n φv x) (oddDimA K n av) = 0 := by
  simp only [trivialOmega_apply, oddDimPhi_toVec, oddDimA_toVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc := hcompat i
  have h1 : (Fin.snoc (α := fun _ ↦ K)
      (fun k : Fin (2 * n) ↦ x.toVec (Fin.last (2 * n)) * φv k) 0) (leftHalfIdx i).castSucc =
      x.toVec (Fin.last (2 * n)) * φv (leftHalfIdx i) := Fin.snoc_castSucc ..
  have h2' : (Fin.snoc (α := fun _ ↦ K)
      (fun k : Fin (2 * n) ↦ x.toVec (Fin.last (2 * n)) * φv k) 0) (rightHalfIdx i).castSucc =
      x.toVec (Fin.last (2 * n)) * φv (rightHalfIdx i) := Fin.snoc_castSucc ..
  rw [h1, h2', Fin.snoc_castSucc, Fin.snoc_castSucc]
  linear_combination -x.toVec (Fin.last (2 * n)) * hc

theorem oddDimExample_isJacobiJordan {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (n : ℕ) (φv av : Fin (2 * n) → K) : IsJacobiJordan (oddDimExample K n φv av) :=
  (DoubleExt.isCosymplectic_case1 h2 h3 (isCosymplectic_trivialCosymp K n)
    (oddDim_isAdmissiblePair n φv av) (by simp) (fun _ ↦ by simp)).1

theorem oddDimExample_isCosymplectic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (n : ℕ) (φv av : Fin (2 * n) → K) :
    IsCosymplectic
      (DoubleExt.extOneForm (trivialAlpha K n) 0 0 : Module.Dual K (oddDimExample K n φv av))
      (DoubleExt.extBilin (trivialOmega K n)) :=
  (DoubleExt.isCosymplectic_case1 h2 h3 (isCosymplectic_trivialCosymp K n)
    (oddDim_isAdmissiblePair n φv av) (by simp) (fun _ ↦ by simp)).2 0

/-- Counterexample to the third equation `ω (φ x) a = 0` of `\eqref{c2}` (`main.tex:484-490`):
for `n = 1`, `φv = ![1, 0]`, `av = ![0, 1]`, the double extension is a 5-dimensional cosymplectic
Jacobi–Jordan algebra (so `ω̃` satisfies `\eqref{omclosed}`) even though `ω (φ ξ) a = 1 ≠ 0`. -/
theorem doubleExt_c2_third_equation_false {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    let φv : Fin 2 → K := ![1, 0]
    let av : Fin 2 → K := ![0, 1]
    IsJacobiJordan (oddDimExample K 1 φv av) ∧
      IsCosymplectic
        (DoubleExt.extOneForm (trivialAlpha K 1) 0 0 :
          Module.Dual K (oddDimExample K 1 φv av))
        (DoubleExt.extBilin (trivialOmega K 1)) ∧
      trivialOmega K 1 (oddDimPhi K 1 φv (TrivialCosymp.ofVec K 3 (Pi.single (Fin.last 2) 1)))
        (oddDimA K 1 av) ≠ 0 := by
  refine ⟨oddDimExample_isJacobiJordan h2 h3 1 ![1, 0] ![0, 1],
    oddDimExample_isCosymplectic h2 h3 1 ![1, 0] ![0, 1], ?_⟩
  simp [trivialOmega_apply, oddDimPhi_toVec, oddDimA_toVec, leftHalfIdx, rightHalfIdx]

theorem oddDimExample_finrank {K : Type*} [Field K] (n : ℕ) (φv av : Fin (2 * n) → K) :
    Module.finrank K (oddDimExample K n φv av) = 2 * n + 3 := by
  rw [DoubleExt.finrank_eq, TrivialCosymp.finrank_eq]

theorem oddDimExample_nontrivial {K : Type*} [Field K] (n : ℕ) (φv av : Fin (2 * n) → K)
    (h : φv ≠ 0 ∨ av ≠ 0) : ∃ u v : oddDimExample K n φv av, u * v ≠ 0 := by
  rcases h with hφ | ha
  · obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n), φv k ≠ 0 := by by_contra! h0; exact hφ (funext h0)
    let ξ : TrivialCosymp K (2 * n + 1) := TrivialCosymp.ofVec K _ (Pi.single (Fin.last _) 1)
    refine ⟨DoubleExt.dVec, DoubleExt.inl ξ, fun h0 ↦ hk ?_⟩
    simpa [ξ] using congrFun (congrArg TrivialCosymp.toVec (congrArg (·.toProd.2.1) h0)) k.castSucc
  · obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n), av k ≠ 0 := by by_contra! h0; exact ha (funext h0)
    refine ⟨DoubleExt.dVec, DoubleExt.dVec, fun h0 ↦ hk ?_⟩
    simpa using congrFun (congrArg TrivialCosymp.toVec (congrArg (·.toProd.2.1) h0)) k.castSucc

/-- Basis vector `e_k` (`k < 2n`) in `TrivialCosymp K (2 * n + 1)`. -/
def oddDimBasis {K : Type*} [Field K] (n : ℕ) (k : Fin (2 * n)) : TrivialCosymp K (2 * n + 1) :=
  TrivialCosymp.ofVec K _ (Pi.single k.castSucc 1)

theorem oddDimBasis_def {K : Type*} [Field K] (n : ℕ) (k : Fin (2 * n)) :
    oddDimBasis (K := K) n k = TrivialCosymp.ofVec K _ (Pi.single k.castSucc 1) := by rfl

@[simp, grind =]
theorem oddDimBasis_toVec {K : Type*} [Field K] (n : ℕ) (k : Fin (2 * n)) :
    (oddDimBasis (K := K) n k).toVec = Pi.single k.castSucc 1 := by rfl

/-- Reeb vector `e_{2n+1}` in `TrivialCosymp K (2 * n + 1)`. -/
def oddDimReeb {K : Type*} [Field K] (n : ℕ) : TrivialCosymp K (2 * n + 1) :=
  TrivialCosymp.ofVec K _ (Pi.single (Fin.last (2 * n)) 1)

theorem oddDimReeb_def {K : Type*} [Field K] (n : ℕ) :
    oddDimReeb (K := K) n = TrivialCosymp.ofVec K _ (Pi.single (Fin.last (2 * n)) 1) := by rfl

@[simp, grind =]
theorem oddDimReeb_toVec {K : Type*} [Field K] (n : ℕ) :
    (oddDimReeb (K := K) n).toVec = Pi.single (Fin.last (2 * n)) 1 := by rfl

private theorem oddDimPhi_reeb {K : Type*} [Field K] (n : ℕ) (φv : Fin (2 * n) → K) :
    oddDimPhi K n φv (oddDimReeb n) = TrivialCosymp.ofVec K _ (Fin.snoc (α := fun _ ↦ K) φv 0) :=
  TrivialCosymp.ext <| Fin.lastCases (by simp) (fun _ ↦ by simp)

private theorem oddDimPhi_basis {K : Type*} [Field K] (n : ℕ) (φv : Fin (2 * n) → K)
    (k : Fin (2 * n)) : oddDimPhi K n φv (oddDimBasis n k) = 0 :=
  TrivialCosymp.ext <| Fin.lastCases (by simp) fun _ ↦ by
    simp [Pi.single_apply, Fin.ext_iff]; omega

private theorem trivialOmega_a_left {K : Type*} [Field K] (n : ℕ) (av : Fin (2 * n) → K)
    (i : Fin n) :
    trivialOmega K n (oddDimA K n av) (oddDimBasis n (leftHalfIdx i)) = -av (rightHalfIdx i) := by
  simp only [trivialOmega_apply, oddDimA_toVec, oddDimBasis_toVec, Pi.single_apply]
  have hneq : ∀ j : Fin n, rightHalfIdx j ≠ leftHalfIdx i :=
    fun j ↦ (leftHalfIdx_ne_rightHalfIdx i j).symm
  have heq : ∀ j : Fin n, leftHalfIdx j = leftHalfIdx i ↔ j = i := fun j ↦ by simp [Fin.ext_iff]
  simp [hneq, heq]

private theorem trivialOmega_a_right {K : Type*} [Field K] (n : ℕ) (av : Fin (2 * n) → K)
    (i : Fin n) :
    trivialOmega K n (oddDimA K n av) (oddDimBasis n (rightHalfIdx i)) = av (leftHalfIdx i) := by
  simp only [trivialOmega_apply, oddDimA_toVec, oddDimBasis_toVec, Pi.single_apply]
  have hneq : ∀ j : Fin n, leftHalfIdx j ≠ rightHalfIdx i := fun j ↦ leftHalfIdx_ne_rightHalfIdx j i
  have heq : ∀ j : Fin n, rightHalfIdx j = rightHalfIdx i ↔ j = i := fun j ↦ by simp [Fin.ext_iff]
  simp [hneq, heq]

/-- Repaired multiplication table for `oddDimExample K n φv av` (fixing the index typos at
`L629–632` and the omitted `d * ξ` product). -/
theorem oddDimExample_mul_table {K : Type*} [Field K] (n : ℕ) (φv av : Fin (2 * n) → K) :
    (DoubleExt.dVec : oddDimExample K n φv av) * DoubleExt.dVec =
        DoubleExt.inl (oddDimA K n av) ∧
      (DoubleExt.dVec : oddDimExample K n φv av) * DoubleExt.inl (oddDimReeb n) =
        DoubleExt.inl (TrivialCosymp.ofVec K _ (Fin.snoc (α := fun _ ↦ K) φv 0)) ∧
      (∀ i : Fin n, (DoubleExt.dVec : oddDimExample K n φv av) *
        DoubleExt.inl (oddDimBasis n (leftHalfIdx i)) =
          (-(2 : K)⁻¹ * av (rightHalfIdx i)) • DoubleExt.eVec) ∧
      (∀ i : Fin n, (DoubleExt.dVec : oddDimExample K n φv av) *
        DoubleExt.inl (oddDimBasis n (rightHalfIdx i)) =
          ((2 : K)⁻¹ * av (leftHalfIdx i)) • DoubleExt.eVec) ∧
      (∀ i : Fin n, (DoubleExt.inl (oddDimReeb n) : oddDimExample K n φv av) *
        DoubleExt.inl (oddDimBasis n (leftHalfIdx i)) =
          (-φv (rightHalfIdx i)) • DoubleExt.eVec) ∧
      (∀ i : Fin n, (DoubleExt.inl (oddDimReeb n) : oddDimExample K n φv av) *
        DoubleExt.inl (oddDimBasis n (rightHalfIdx i)) =
          φv (leftHalfIdx i) • DoubleExt.eVec) := by
  refine ⟨DoubleExt.dVec_mul_dVec, ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [DoubleExt.dVec_mul_inl, oddDimPhi_reeb, LinearMap.smul_apply, smul_eq_mul]
    have h0 : trivialOmega K n (oddDimA K n av) (oddDimReeb n) = 0 := by
      simp only [trivialOmega_apply, oddDimA_toVec, oddDimReeb_toVec, Pi.single_apply]
      have hne1 : ∀ j : Fin n, (rightHalfIdx j).castSucc ≠ Fin.last (2 * n) :=
        fun j ↦ (Fin.castSucc_lt_last _).ne
      have hne2 : ∀ j : Fin n, (leftHalfIdx j).castSucc ≠ Fin.last (2 * n) :=
        fun j ↦ (Fin.castSucc_lt_last _).ne
      simp [hne1, hne2]
    simp [h0]
  · rw [DoubleExt.dVec_mul_inl, oddDimPhi_basis, LinearMap.smul_apply, smul_eq_mul,
      trivialOmega_a_left]; simp [mul_neg]
  · rw [DoubleExt.dVec_mul_inl, oddDimPhi_basis, LinearMap.smul_apply, smul_eq_mul,
      trivialOmega_a_right]; simp
  · rw [DoubleExt.inl_mul_inl, TrivialCosymp.mul_eq_zero, map_zero, zero_add, omegaPhi_apply,
      oddDimPhi_reeb, oddDimPhi_basis, map_zero, LinearMap.zero_apply, add_zero]
    simpa [oddDimA] using congrArg (· • (DoubleExt.eVec : oddDimExample K n φv av))
      (trivialOmega_a_left n φv i)
  · rw [DoubleExt.inl_mul_inl, TrivialCosymp.mul_eq_zero, map_zero, zero_add, omegaPhi_apply,
      oddDimPhi_reeb, oddDimPhi_basis, map_zero, LinearMap.zero_apply, add_zero]
    simpa [oddDimA] using congrArg (· • (DoubleExt.eVec : oddDimExample K n φv av))
      (trivialOmega_a_right n φv i)

/-- Literally printed `n = 1` algebra from `main.tex` L627–635 with `φ = ![1, 1]`,
`a = ![1, 1]`. -/
@[expose] def literalOddDimN1 (K : Type*) : Type _ := Fin 5 → K

namespace literalOddDimN1
/-- Wrap a coordinate vector `Fin 5 → K` as an element of `literalOddDimN1 K`. -/
def ofVec (K : Type*) (f : Fin 5 → K) : literalOddDimN1 K := f
/-- Extract the coordinate vector of an element of `literalOddDimN1 K`. -/
def toVec {K : Type*} (x : literalOddDimN1 K) : Fin 5 → K := x
@[ext] theorem ext {K : Type*} {x y : literalOddDimN1 K} (h : ∀ i, x.toVec i = y.toVec i) :
    x = y := funext h
@[simp] theorem toVec_ofVec {K : Type*} (f : Fin 5 → K) : (ofVec K f).toVec = f := by rfl
variable {K : Type*} [Field K]
instance instAddCommGroup : AddCommGroup (literalOddDimN1 K) :=
  inferInstanceAs (AddCommGroup (Fin 5 → K))
instance instModule : Module K (literalOddDimN1 K) := inferInstanceAs (Module K (Fin 5 → K))
instance instMul : Mul (literalOddDimN1 K) where
  mul x y := ofVec K ![x.toVec 4 * y.toVec 4, x.toVec 4 * y.toVec 4, 0,
    -(x.toVec 2 * y.toVec 0 + x.toVec 0 * y.toVec 2) -
      (x.toVec 2 * y.toVec 1 + x.toVec 1 * y.toVec 2) -
      (2 : K)⁻¹ * (x.toVec 4 * y.toVec 0 + x.toVec 0 * y.toVec 4) +
      (2 : K)⁻¹ * (x.toVec 4 * y.toVec 1 + x.toVec 1 * y.toVec 4), 0]
@[simp] theorem toVec_zero : (0 : literalOddDimN1 K).toVec = 0 := by rfl
@[simp] theorem toVec_add (x y : literalOddDimN1 K) : (x + y).toVec = x.toVec + y.toVec := by rfl
@[simp] theorem toVec_smul (r : K) (x : literalOddDimN1 K) : (r • x).toVec = r • x.toVec := by rfl
@[simp] theorem toVec_mul (x y : literalOddDimN1 K) :
    (x * y).toVec = ![x.toVec 4 * y.toVec 4, x.toVec 4 * y.toVec 4, 0,
      -(x.toVec 2 * y.toVec 0 + x.toVec 0 * y.toVec 2) -
        (x.toVec 2 * y.toVec 1 + x.toVec 1 * y.toVec 2) -
        (2 : K)⁻¹ * (x.toVec 4 * y.toVec 0 + x.toVec 0 * y.toVec 4) +
        (2 : K)⁻¹ * (x.toVec 4 * y.toVec 1 + x.toVec 1 * y.toVec 4), 0] := by rfl
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (literalOddDimN1 K) where
  left_distrib _ _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
  right_distrib _ _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
  zero_mul _ := ext fun i ↦ by fin_cases i <;> simp
  mul_zero _ := ext fun i ↦ by fin_cases i <;> simp
  mul_comm _ _ := ext fun i ↦ by fin_cases i <;> simp <;> ring
end literalOddDimN1

/-- Disproof of the `n = 1` example (L627–637) for `φ = ![1, 1]`, `a = ![1, 1]` over any field of
characteristic not `2`: it fails both the Jacobi–Jordan identity and the cyclic cocycle identity for
`ω̃ = e^{12} + e^{45}` (as well as `e^{12} + e^{54}`). -/
theorem not_isJacobiJordan_literalOddDimN1 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsJacobiJordan (literalOddDimN1 K) ∧
      ∃ (ω₁ ω₂ : LinearMap.BilinForm K (literalOddDimN1 K)),
        (∀ x y, ω₁ x y = (x.toVec 0 * y.toVec 1 - y.toVec 0 * x.toVec 1) +
          (x.toVec 3 * y.toVec 4 - y.toVec 3 * x.toVec 4)) ∧
        (∀ x y, ω₂ x y = (x.toVec 0 * y.toVec 1 - y.toVec 0 * x.toVec 1) +
          (x.toVec 4 * y.toVec 3 - y.toVec 4 * x.toVec 3)) ∧
        (∃ u v w, ω₁ (u * v) w + ω₁ (v * w) u + ω₁ (w * u) v ≠ 0) ∧
        (∃ u v w, ω₂ (u * v) w + ω₂ (v * w) u + ω₂ (w * u) v ≠ 0) := by
  let e : Fin 5 → literalOddDimN1 K := fun k ↦ literalOddDimN1.ofVec K (Pi.single k 1)
  have hnot : ¬ IsJacobiJordan (literalOddDimN1 K) := fun hJJ ↦ by
    have hj := congrFun (congrArg literalOddDimN1.toVec (hJJ.jacobi (e 4) (e 4) (e 2))) 3
    have hcalc : ((e 4 * e 4) * e 2 + (e 4 * e 2) * e 4 + (e 2 * e 4) * e 4).toVec 3 =
        -(2 : K) := by
      simp [e]; ring
    exact neg_ne_zero.mpr h2 (hcalc ▸ hj)
  let ω₁ : LinearMap.BilinForm K (literalOddDimN1 K) :=
    LinearMap.mk₂ K (fun x y ↦ (x.toVec 0 * y.toVec 1 - y.toVec 0 * x.toVec 1) +
        (x.toVec 3 * y.toVec 4 - y.toVec 3 * x.toVec 4))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  let ω₂ : LinearMap.BilinForm K (literalOddDimN1 K) :=
    LinearMap.mk₂ K (fun x y ↦ (x.toVec 0 * y.toVec 1 - y.toVec 0 * x.toVec 1) +
        (x.toVec 4 * y.toVec 3 - y.toVec 4 * x.toVec 3))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  refine ⟨hnot, ω₁, ω₂, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ⟨e 4, e 4, e 0, ?_⟩, ⟨e 4, e 2, e 0, ?_⟩⟩
  · have hsum : ω₁ (e 4 * e 4) (e 0) + ω₁ (e 4 * e 0) (e 4) + ω₁ (e 0 * e 4) (e 4) = -(2 : K) := by
      simp [ω₁, e]; field_simp [h2]; ring
    rw [hsum]; exact neg_ne_zero.mpr h2
  · have hsum : ω₂ (e 4 * e 2) (e 0) + ω₂ (e 2 * e 0) (e 4) + ω₂ (e 0 * e 4) (e 2) = 1 := by
      simp [ω₂, e]
    rw [hsum]; exact one_ne_zero

end OddDimExamples

end Papers.arxiv_2405_15785
