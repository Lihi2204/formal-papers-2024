module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04546.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Double Extensions of Quadratic Hom-Lie Algebras with Centroid Twist Maps

Formalization of the double extension construction on `S × H × Module.Dual K S` from
`main.tex` (`arXiv:2409.04546`, Theorem `\ref{teorema}`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_04546.coadjoint`: the coadjoint action `ad_s*(x)(α)` on `Module.Dual K S`.
- `Papers.arxiv_2409_04546.mu_swap`: skew-symmetry `μ x y = -μ y x` from `∀ x, μ x x = 0`.
- `Papers.arxiv_2409_04546.doubleExtLMap`, `Papers.arxiv_2409_04546.doubleExtLambda`,
  `Papers.arxiv_2409_04546.doubleExtGamma`: the auxiliary maps `L`, `λ`, and `γ`.
- `Papers.arxiv_2409_04546.doubleExtBracket`, `Papers.arxiv_2409_04546.doubleExtTwist`,
  `Papers.arxiv_2409_04546.doubleExtMetric`: the bracket, twist map, and bilinear metric on
  `S × H × Module.Dual K S`.
- `Papers.arxiv_2409_04546.doubleExtAlgebra`,
  `Papers.arxiv_2409_04546.doubleExt_isCentroidTwist`: the quadratic Hom-Lie algebra
  structure on `S × H × Module.Dual K S` with centroid twist map.
- `Papers.arxiv_2409_04546.doubleExt_twist_eq_zero_iff`,
  `Papers.arxiv_2409_04546.doubleExt_isNilpotent_of_isNilpotent`,
  `Papers.arxiv_2409_04546.doubleExt_isNilpotent_iff`: zero-twist and nilpotency
  characterizations of the double extension twist map.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04546`):
- Theorem `\ref{teorema}` (`main.tex:709-779`): double extension `(g, [·, ·], T, B)` on
  `g = s ⊕ h ⊕ s*` under compatibility hypotheses `(A)`–`(G)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

/-! ### 1. Auxiliary Maps and Identities -/

section AuxMaps

/-- Coadjoint representation `ad_s*(x)(α)` on `Module.Dual K S`, defined by
`(coadjoint x α) y = -α ⁅x, y⁆`. -/
def coadjoint {K S : Type*} [CommRing K] [LieRing S] [LieAlgebra K S] :
    S →ₗ[K] Module.Dual K S →ₗ[K] Module.Dual K S where
  toFun x :=
    { toFun := fun α ↦
        { toFun := fun y ↦ -α ⁅x, y⁆
          map_add' := fun y₁ y₂ ↦ by simp only [lie_add, map_add]; ring
          map_smul' := fun c y ↦ by
            simp only [lie_smul, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; ring
      map_smul' := fun c α ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun α ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, add_lie, map_add, LinearMap.add_apply]; ring
  map_smul' c x := LinearMap.ext fun α ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_lie, map_smul, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

@[simp, grind =]
theorem coadjoint_apply {K S : Type*} [CommRing K] [LieRing S] [LieAlgebra K S]
    (x : S) (α : Module.Dual K S) (y : S) :
    coadjoint x α y = -α ⁅x, y⁆ := by
  rfl

/-- An alternating `K`-bilinear map `μ : S →ₗ[K] S →ₗ[K] V` is skew-symmetric. -/
theorem mu_swap {K S V : Type*} [CommRing K] [AddCommGroup S] [Module K S]
    [AddCommGroup V] [Module K V]
    (μ : S →ₗ[K] S →ₗ[K] V) (hμ_alt : ∀ x : S, μ x x = 0) (x y : S) :
    μ x y = -μ y x := by
  have h : μ (x + y) (x + y) = 0 := hμ_alt (x + y)
  simp only [map_add, LinearMap.add_apply, hμ_alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Auxiliary linear map `L : H →ₗ[K] Module.Dual K S` given by `L u x = Qh.metric u (ϕ x)`. -/
def doubleExtLMap {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) :
    H →ₗ[K] Module.Dual K S where
  toFun u :=
    { toFun := fun x ↦ Qh.metric u (ϕ x)
      map_add' := fun x₁ x₂ ↦ by simp only [map_add]
      map_smul' := fun c x ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
  map_add' u₁ u₂ := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]

@[simp, grind =]
theorem doubleExtLMap_apply {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (u : H) (x : S) :
    doubleExtLMap Qh ϕ u x = Qh.metric u (ϕ x) := by
  rfl

/-- Auxiliary bilinear map `λ : S →ₗ[K] S →ₗ[K] H` defined uniquely by
`Qh.metric (doubleExtLambda Qh τ x y) u = -τ x u y`. -/
noncomputable def doubleExtLambda {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S) :
    S →ₗ[K] S →ₗ[K] H where
  toFun x := (-(Qh.metric.toDual Qh.metric_nondegenerate).symm.toLinearMap).comp (τ x).flip
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    have hadd : (τ (x₁ + x₂)).flip y = (τ x₁).flip y + (τ x₂).flip y := by
      ext u
      simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hadd, map_add]
  map_smul' c x := LinearMap.ext fun y ↦ by
    have hsm : (τ (c • x)).flip y = c • (τ x).flip y := by
      ext u
      simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hsm, map_smul]

@[simp, grind =]
theorem metric_doubleExtLambda {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (x y : S) (u : H) :
    Qh.metric (doubleExtLambda Qh τ x y) u = -τ x u y := by
  change Qh.metric (-(Qh.metric.toDual Qh.metric_nondegenerate).symm ((τ x).flip y)) u = -τ x u y
  rw [map_neg, LinearMap.neg_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
    LinearMap.flip_apply]

@[simp, grind =]
theorem doubleExtLambda_metric {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (x y : S) (u : H) :
    Qh.metric u (doubleExtLambda Qh τ x y) = -τ x u y := by
  rw [Qh.metric_symm, metric_doubleExtLambda]

theorem doubleExtLambda_self {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (x : S) :
    doubleExtLambda Qh τ x x = 0 := by
  apply Qh.metric_nondegenerate.1
  intro u
  rw [metric_doubleExtLambda, hF₃ x u, neg_zero]

theorem doubleExtLambda_swap {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (x y : S) :
    doubleExtLambda Qh τ x y = -doubleExtLambda Qh τ y x :=
  mu_swap (doubleExtLambda Qh τ) (doubleExtLambda_self Qh τ hF₃) x y

theorem tau_swap {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (x y : S) (u : H) :
    τ x u y = -τ y u x := by
  have h : τ (x + y) u (x + y) = 0 := hF₃ (x + y) u
  simp only [map_add, LinearMap.add_apply, hF₃, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem twist_doubleExtLambda {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0) (x y : S) :
    Qh.twist (doubleExtLambda Qh τ x y) = 0 := by
  apply Qh.metric_nondegenerate.1
  intro u
  rw [Qh.twist_isSelfAdjoint, metric_doubleExtLambda, hF₁ x u, LinearMap.zero_apply, neg_zero]

theorem doubleExtLMap_doubleExtLambda {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0) (x y : S) :
    doubleExtLMap Qh ϕ (doubleExtLambda Qh τ x y) = 0 := by
  ext z
  rw [doubleExtLMap_apply, metric_doubleExtLambda, hF₂ x z, LinearMap.zero_apply, neg_zero,
    LinearMap.zero_apply]

/-- Auxiliary bilinear map `γ : H →ₗ[K] H →ₗ[K] Module.Dual K S` given by
`γ u v x = Qh.metric (ρ x u) v`. -/
def doubleExtGamma {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ρ : S →ₗ[K] Module.End K H) :
    H →ₗ[K] H →ₗ[K] Module.Dual K S where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun x ↦ Qh.metric (ρ x u) v
          map_add' := fun x₁ x₂ ↦ by simp only [map_add, LinearMap.add_apply]
          map_smul' := fun c x ↦ by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
      map_smul' := fun c v ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]

@[simp, grind =]
theorem doubleExtGamma_apply {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ρ : S →ₗ[K] Module.End K H) (u v : H) (x : S) :
    doubleExtGamma Qh ρ u v x = Qh.metric (ρ x u) v := by
  rfl

theorem doubleExtGamma_self {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ρ : S →ₗ[K] Module.End K H)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric) (u : H) :
    doubleExtGamma Qh ρ u u = 0 := by
  ext x
  rw [doubleExtGamma_apply, LinearMap.zero_apply]
  have hskew : Qh.metric (ρ x u) u = -Qh.metric u (ρ x u) :=
    (mem_skewEndSubmodule.mp (hρ_skew x)) u u
  rw [Qh.metric_symm u (ρ x u)] at hskew
  have h2 : (2 : K) * Qh.metric (ρ x u) u = 0 := by linear_combination hskew
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem doubleExtGamma_swap {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ρ : S →ₗ[K] Module.End K H)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric) (u v : H) :
    doubleExtGamma Qh ρ u v = -doubleExtGamma Qh ρ v u := by
  ext x
  rw [doubleExtGamma_apply, LinearMap.neg_apply, doubleExtGamma_apply,
    (mem_skewEndSubmodule.mp (hρ_skew x)) u v, Qh.metric_symm u (ρ x v)]

end AuxMaps

/-! ### 2. Bracket, Twist Map, Metric, and Hom-Lie Axioms on `S × H × Module.Dual K S` -/

section StructureMaps

/-- The bilinear bracket on `S × H × Module.Dual K S` for the double extension. -/
noncomputable def doubleExtBracket {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S) :
    (S × H × Module.Dual K S) →ₗ[K] (S × H × Module.Dual K S) →ₗ[K]
      (S × H × Module.Dual K S) where
  toFun a :=
    { toFun := fun b ↦
        (⁅a.1, b.1⁆,
          doubleExtLambda Qh τ a.1 b.1 + ρ a.1 b.2.1 - ρ b.1 a.2.1 + Qh.bracket a.2.1 b.2.1,
          μ a.1 b.1 + τ a.1 b.2.1 - τ b.1 a.2.1 + coadjoint a.1 b.2.2 - coadjoint b.1 a.2.2 +
            doubleExtGamma Qh ρ a.2.1 b.2.1)
      map_add' := fun b₁ b₂ ↦ by
        refine Prod.ext (lie_add _ _ _) (Prod.ext ?_ ?_)
        · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
          abel
      map_smul' := fun c b ↦ by
        refine Prod.ext (lie_smul _ _ _) (Prod.ext ?_ ?_)
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
            smul_sub, RingHom.id_apply]
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add,
            smul_sub, RingHom.id_apply] }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    refine Prod.ext (add_lie _ _ _) (Prod.ext ?_ ?_)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, map_add]
      abel
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
        Prod.snd_add, map_add]
      abel
  map_smul' c a := LinearMap.ext fun b ↦ by
    refine Prod.ext (smul_lie _ _ _) (Prod.ext ?_ ?_)
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        Prod.smul_snd, map_smul, smul_add, smul_sub, RingHom.id_apply]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
        Prod.smul_snd, map_smul, smul_add, smul_sub, RingHom.id_apply]

@[simp, grind =]
theorem doubleExtBracket_apply {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (x y : S) (u v : H) (α β : Module.Dual K S) :
    doubleExtBracket Qh ρ τ μ (x, u, α) (y, v, β) =
      (⁅x, y⁆,
        doubleExtLambda Qh τ x y + ρ x v - ρ y u + Qh.bracket u v,
        μ x y + τ x v - τ y u + coadjoint x β - coadjoint y α + doubleExtGamma Qh ρ u v) := by
  rfl

@[simp]
theorem doubleExtBracket_fst {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (a b : S × H × Module.Dual K S) :
    (doubleExtBracket Qh ρ τ μ a b).1 = ⁅a.1, b.1⁆ := by
  rfl

@[simp]
theorem doubleExtBracket_snd_fst {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (a b : S × H × Module.Dual K S) :
    (doubleExtBracket Qh ρ τ μ a b).2.1 =
      doubleExtLambda Qh τ a.1 b.1 + ρ a.1 b.2.1 - ρ b.1 a.2.1 + Qh.bracket a.2.1 b.2.1 := by
  rfl

@[simp]
theorem doubleExtBracket_snd_snd {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (a b : S × H × Module.Dual K S) :
    (doubleExtBracket Qh ρ τ μ a b).2.2 =
      μ a.1 b.1 + τ a.1 b.2.1 - τ b.1 a.2.1 + coadjoint a.1 b.2.2 - coadjoint b.1 a.2.2 +
        doubleExtGamma Qh ρ a.2.1 b.2.1 := by
  rfl

/-- The twist endomorphism `T` on `S × H × Module.Dual K S` for the double extension. -/
def doubleExtTwist {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) :
    (S × H × Module.Dual K S) →ₗ[K] (S × H × Module.Dual K S) where
  toFun a := (0, ϕ a.1 + Qh.twist a.2.1, φ a.1 + doubleExtLMap Qh ϕ a.2.1)
  map_add' a₁ a₂ := Prod.ext (add_zero 0).symm
    (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel))
  map_smul' c a := Prod.ext (smul_zero c).symm
    (Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply])
      (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]))

@[simp, grind =]
theorem doubleExtTwist_apply {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) (x : S) (u : H) (α : Module.Dual K S) :
    doubleExtTwist Qh ϕ φ (x, u, α) =
      (0, ϕ x + Qh.twist u, φ x + doubleExtLMap Qh ϕ u) := by
  rfl

@[simp]
theorem doubleExtTwist_fst {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) (a : S × H × Module.Dual K S) :
    (doubleExtTwist Qh ϕ φ a).1 = 0 := by
  rfl

@[simp]
theorem doubleExtTwist_snd_fst {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) (a : S × H × Module.Dual K S) :
    (doubleExtTwist Qh ϕ φ a).2.1 = ϕ a.1 + Qh.twist a.2.1 := by
  rfl

@[simp]
theorem doubleExtTwist_snd_snd {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) (a : S × H × Module.Dual K S) :
    (doubleExtTwist Qh ϕ φ a).2.2 = φ a.1 + doubleExtLMap Qh ϕ a.2.1 := by
  rfl

/-- The symmetric non-degenerate bilinear form `B` on `S × H × Module.Dual K S` given by
`B((x, u, α), (y, v, β)) = α y + β x + Qh.metric u v`. -/
def doubleExtMetric {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) :
    LinearMap.BilinForm K (S × H × Module.Dual K S) where
  toFun a :=
    { toFun := fun b ↦ a.2.2 b.1 + b.2.2 a.1 + Qh.metric a.2.1 b.2.1
      map_add' := fun b₁ b₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        ring
      map_smul' := fun c b ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      map_add]
    ring
  map_smul' c a := LinearMap.ext fun b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
      Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp, grind =]
theorem doubleExtMetric_apply {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (x y : S) (u v : H) (α β : Module.Dual K S) :
    doubleExtMetric Qh (x, u, α) (y, v, β) = α y + β x + Qh.metric u v := by
  rfl

theorem doubleExtMetric_apply_prod {K H S : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (a b : S × H × Module.Dual K S) :
    doubleExtMetric Qh a b = a.2.2 b.1 + b.2.2 a.1 + Qh.metric a.2.1 b.2.1 := by
  rfl

private lemma doubleExtBracket_self {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hμ_alt : ∀ x : S, μ x x = 0)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0)
    (a : S × H × Module.Dual K S) :
    doubleExtBracket Qh ρ τ μ a a = 0 := by
  rcases a with ⟨x, u, α⟩
  refine Prod.ext (lie_self x) (Prod.ext ?_ ?_)
  · simp only [doubleExtBracket_snd_fst, doubleExtLambda_self Qh τ hF₃ x, sub_self, zero_add,
      add_zero, Qh.bracket_self, Prod.snd_zero, Prod.fst_zero]
  · simp only [doubleExtBracket_snd_snd, hμ_alt x, sub_self, zero_add, add_zero,
      doubleExtGamma_self Qh ρ hρ_skew u, Prod.snd_zero]

private lemma doubleExtMetric_symm {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) :
    (doubleExtMetric (S := S) Qh).IsSymm := by
  refine ⟨fun ⟨x, u, α⟩ ⟨y, v, β⟩ ↦ ?_⟩
  simp only [doubleExtMetric_apply, Qh.metric_symm u v]
  ring

private lemma doubleExtMetric_nondegenerate {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) :
    (doubleExtMetric (S := S) Qh).Nondegenerate := by
  have hsep : (doubleExtMetric (S := S) Qh).SeparatingLeft := by
    rintro ⟨x, u, α⟩ h0
    have hx : x = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff K x]
      intro β
      simpa [doubleExtMetric_apply] using h0 (0, 0, β)
    have hu : u = 0 := by
      apply Qh.metric_nondegenerate.1
      intro v
      simpa [doubleExtMetric_apply] using h0 (0, v, 0)
    have hα : α = 0 := by
      ext y
      simpa [doubleExtMetric_apply] using h0 (y, 0, 0)
    exact Prod.ext hx (Prod.ext hu hα)
  refine ⟨hsep, fun a ha ↦ hsep a fun b ↦ ?_⟩
  rw [(doubleExtMetric_symm (S := S) Qh).eq]
  exact ha b

private lemma doubleExtTwist_isSelfAdjoint {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S)
    (hA : ∀ x y : S, φ x y = φ y x)
    (a b : S × H × Module.Dual K S) :
    doubleExtMetric Qh (doubleExtTwist Qh ϕ φ a) b =
      doubleExtMetric Qh a (doubleExtTwist Qh ϕ φ b) := by
  rcases a with ⟨x, u, α⟩
  rcases b with ⟨y, v, β⟩
  simp only [doubleExtTwist_apply, doubleExtMetric_apply, LinearMap.add_apply,
    doubleExtLMap_apply, map_add, map_zero, Qh.metric_symm (ϕ x) v,
    Qh.twist_isSelfAdjoint u v, hA x y]
  ring

private lemma doubleExtMetric_invariant {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0)
    (hG : ∀ x y z : S, μ x y z = μ y z x)
    (a b c : S × H × Module.Dual K S) :
    doubleExtMetric Qh (doubleExtBracket Qh ρ τ μ a b) c =
      doubleExtMetric Qh a (doubleExtBracket Qh ρ τ μ b c) := by
  rcases a with ⟨x₁, u₁, α₁⟩
  rcases b with ⟨x₂, u₂, α₂⟩
  rcases c with ⟨x₃, u₃, α₃⟩
  simp only [doubleExtBracket_apply, doubleExtMetric_apply, LinearMap.add_apply,
    LinearMap.sub_apply, coadjoint_apply, doubleExtGamma_apply, map_add, map_sub,
    metric_doubleExtLambda, doubleExtLambda_metric]
  have h1 : μ x₁ x₂ x₃ = μ x₂ x₃ x₁ := hG x₁ x₂ x₃
  have h2 : τ x₁ u₂ x₃ = -τ x₃ u₂ x₁ := tau_swap τ hF₃ x₁ x₃ u₂
  have h3 : τ x₁ u₃ x₂ = -τ x₂ u₃ x₁ := tau_swap τ hF₃ x₁ x₂ u₃
  have h4 : α₂ ⁅x₁, x₃⁆ = -α₂ ⁅x₃, x₁⁆ := by rw [← lie_skew x₁ x₃, map_neg]
  have h5 : α₃ ⁅x₁, x₂⁆ = -α₃ ⁅x₂, x₁⁆ := by rw [← lie_skew x₁ x₂, map_neg]
  have h6 : Qh.metric (ρ x₃ u₁) u₂ = -Qh.metric u₁ (ρ x₃ u₂) :=
    (mem_skewEndSubmodule.mp (hρ_skew x₃)) u₁ u₂
  have h7 : Qh.metric (ρ x₂ u₁) u₃ = -Qh.metric u₁ (ρ x₂ u₃) :=
    (mem_skewEndSubmodule.mp (hρ_skew x₂)) u₁ u₃
  have h8 : Qh.metric (Qh.bracket u₁ u₂) u₃ = Qh.metric u₁ (Qh.bracket u₂ u₃) :=
    Qh.metric_invariant u₁ u₂ u₃
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma twist_comp_rho_eq {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)) (x : S) (u : H) :
    Qh.twist (ρ x u) = Qh.bracket (ϕ x) u :=
  DFunLike.congr_fun (hB₁ x) u

private lemma rho_twist_eq {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)) (x : S) (u : H) :
    ρ x (Qh.twist u) = Qh.bracket (ϕ x) u :=
  DFunLike.congr_fun (hB₂ x) u

private lemma doubleExt_twist_bracket {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) [HomLie.IsCentroidTwist Qh.toAlgebra]
    (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0)
    (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (a b : S × H × Module.Dual K S) :
    doubleExtTwist Qh ϕ φ (doubleExtBracket Qh ρ τ μ a b) =
      doubleExtBracket Qh ρ τ μ (doubleExtTwist Qh ϕ φ a) b := by
  rcases a with ⟨x₁, u₁, α₁⟩
  rcases b with ⟨x₂, u₂, α₂⟩
  refine Prod.ext (zero_lie x₂).symm (Prod.ext ?_ ?_)
  · simp only [doubleExtBracket_apply, doubleExtTwist_apply, map_add, map_sub, map_zero,
      LinearMap.add_apply, LinearMap.zero_apply, zero_add,
      twist_doubleExtLambda Qh τ hF₁ x₁ x₂]
    have hc1 : ϕ ⁅x₁, x₂⁆ = -ρ x₂ (ϕ x₁) := by
      rw [← lie_skew x₁ x₂, map_neg, hC x₂ x₁]
    have hc2 : Qh.twist (ρ x₁ u₂) = Qh.bracket (ϕ x₁) u₂ := twist_comp_rho_eq Qh ϕ ρ hB₁ x₁ u₂
    have hc3 : Qh.twist (ρ x₂ u₁) = ρ x₂ (Qh.twist u₁) := by
      rw [twist_comp_rho_eq Qh ϕ ρ hB₁ x₂ u₁, rho_twist_eq Qh ϕ ρ hB₂ x₂ u₁]
    have hc4 : Qh.twist (Qh.bracket u₁ u₂) = Qh.bracket (Qh.twist u₁) u₂ :=
      Qh.toAlgebra.twist_bracket_left u₁ u₂
    rw [hc1, hc2, hc3, hc4]
    abel
  · ext z
    simp only [doubleExtBracket_apply, doubleExtTwist_apply, LinearMap.add_apply,
      LinearMap.sub_apply, doubleExtLMap_apply, map_add, map_sub, map_zero, LinearMap.zero_apply,
      coadjoint_apply, doubleExtGamma_apply, zero_add, sub_zero, hF₂ x₂ x₁, hF₁ x₂ u₁,
      metric_doubleExtLambda, hF₂ x₁ z, neg_zero]
    have hd1 : φ ⁅x₁, x₂⁆ z = φ x₁ ⁅x₂, z⁆ := by
      rw [← lie_skew x₁ x₂, map_neg, LinearMap.neg_apply, hD x₂ x₁ z, neg_neg]
    have hd2 : Qh.metric (ρ x₁ u₂) (ϕ z) = Qh.metric (ρ z (ϕ x₁)) u₂ := by
      rw [(mem_skewEndSubmodule.mp (hρ_skew x₁)) u₂ (ϕ z), ← hC x₁ z, ← lie_skew x₁ z,
        map_neg, map_neg, neg_neg, hC z x₁, Qh.metric_symm u₂ (ρ z (ϕ x₁))]
    have hd3 : Qh.metric (ρ x₂ u₁) (ϕ z) = -Qh.metric u₁ (ϕ ⁅x₂, z⁆) := by
      rw [(mem_skewEndSubmodule.mp (hρ_skew x₂)) u₁ (ϕ z), hC x₂ z]
    have hd4 : Qh.metric (Qh.bracket u₁ u₂) (ϕ z) = Qh.metric (ρ z (Qh.twist u₁)) u₂ := by
      rw [Qh.metric_symm (Qh.bracket u₁ u₂) (ϕ z), ← Qh.metric_invariant (ϕ z) u₁ u₂,
        ← rho_twist_eq Qh ϕ ρ hB₂ z u₁]
    rw [hd1, hd2, hd3, hd4]
    ring

private lemma lie_jacobi_cyclic {S : Type*} [LieRing S] (x₁ x₂ x₃ : S) :
    ⁅⁅x₂, x₃⁆, x₁⁆ + ⁅⁅x₃, x₁⁆, x₂⁆ + ⁅⁅x₁, x₂⁆, x₃⁆ = 0 := by
  have hleib := leibniz_lie x₁ x₂ x₃
  have h1 : ⁅⁅x₂, x₃⁆, x₁⁆ = -⁅x₁, ⁅x₂, x₃⁆⁆ := by rw [← lie_skew ⁅x₂, x₃⁆ x₁]
  have h2 : ⁅⁅x₃, x₁⁆, x₂⁆ = ⁅x₂, ⁅x₁, x₃⁆⁆ := by
    rw [← lie_skew x₃ x₁, neg_lie, ← lie_skew ⁅x₁, x₃⁆ x₂, neg_neg]
  rw [h1, h2, hleib]
  abel

private lemma jacobi_HHH_dual {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (u₁ u₂ u₃ : H) (z : S) :
    doubleExtGamma Qh ρ (Qh.twist u₁) (Qh.bracket u₂ u₃) z +
      doubleExtGamma Qh ρ (Qh.twist u₂) (Qh.bracket u₃ u₁) z +
      doubleExtGamma Qh ρ (Qh.twist u₃) (Qh.bracket u₁ u₂) z = 0 := by
  simp only [doubleExtGamma_apply, rho_twist_eq Qh ϕ ρ hB₂ z]
  have h1 : Qh.metric (Qh.bracket (ϕ z) u₁) (Qh.bracket u₂ u₃) =
      -Qh.metric u₁ (Qh.bracket (Qh.bracket (ϕ z) u₂) u₃) -
        Qh.metric u₁ (Qh.bracket u₂ (Qh.bracket (ϕ z) u₃)) := by
    rw [Qh.metric_bracket_skew, (mem_derSubmodule.mp (hB₃ z)) u₂ u₃, map_add, neg_add,
      sub_eq_add_neg]
  have h2 : Qh.metric (Qh.bracket (ϕ z) u₂) (Qh.bracket u₃ u₁) =
      Qh.metric u₁ (Qh.bracket (Qh.bracket (ϕ z) u₂) u₃) := by
    rw [← Qh.metric_invariant, Qh.metric_symm]
  have h3 : Qh.metric (Qh.bracket (ϕ z) u₃) (Qh.bracket u₁ u₂) =
      Qh.metric u₁ (Qh.bracket u₂ (Qh.bracket (ϕ z) u₃)) := by
    rw [Qh.metric_symm (Qh.bracket (ϕ z) u₃), Qh.metric_invariant]
  rw [h1, h2, h3]
  ring

private lemma jacobi_SHH_H {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) [HomLie.IsCentroidTwist Qh.toAlgebra]
    (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (x : S) (u₂ u₃ : H) :
    Qh.bracket (ϕ x) (Qh.bracket u₂ u₃) - Qh.bracket (Qh.twist u₂) (ρ x u₃) +
      Qh.bracket (Qh.twist u₃) (ρ x u₂) = 0 := by
  have hder : Qh.bracket (ϕ x) (Qh.bracket u₂ u₃) =
      Qh.bracket (Qh.bracket (ϕ x) u₂) u₃ + Qh.bracket u₂ (Qh.bracket (ϕ x) u₃) :=
    (mem_derSubmodule.mp (hB₃ x)) u₂ u₃
  rw [hder, ← twist_comp_rho_eq Qh ϕ ρ hB₁ x u₂, ← twist_comp_rho_eq Qh ϕ ρ hB₁ x u₃,
    Qh.toAlgebra.bracket_twist_left_eq_right (ρ x u₂) u₃,
    ← Qh.toAlgebra.bracket_twist_left_eq_right u₂ (ρ x u₃),
    Qh.bracket_swap (ρ x u₂) (Qh.twist u₃)]
  abel

private lemma jacobi_SHH_dual {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (x : S) (u₂ u₃ : H) (z : S) :
    doubleExtGamma Qh ρ (ϕ x) (Qh.bracket u₂ u₃) z -
      doubleExtGamma Qh ρ (Qh.twist u₂) (ρ x u₃) z +
      doubleExtGamma Qh ρ (Qh.twist u₃) (ρ x u₂) z = 0 := by
  simp only [doubleExtGamma_apply]
  have h1 : Qh.metric (ρ z (ϕ x)) (Qh.bracket u₂ u₃) =
      Qh.metric (ρ z (ρ x (Qh.twist u₂))) u₃ - Qh.metric (ρ x (ρ z (Qh.twist u₂))) u₃ := by
    rw [← hC z x, ← Qh.metric_invariant, ← rho_twist_eq Qh ϕ ρ hB₂ ⁅z, x⁆ u₂, hE z x u₂,
      map_sub, LinearMap.sub_apply]
  have h2 : Qh.metric (ρ z (ρ x (Qh.twist u₂))) u₃ = -Qh.metric (ρ z (Qh.twist u₃)) (ρ x u₂) := by
    have htw : ρ x (Qh.twist u₂) = Qh.twist (ρ x u₂) := by
      rw [rho_twist_eq Qh ϕ ρ hB₂ x u₂, twist_comp_rho_eq Qh ϕ ρ hB₁ x u₂]
    have htwz : Qh.twist (ρ z u₃) = ρ z (Qh.twist u₃) := by
      rw [twist_comp_rho_eq Qh ϕ ρ hB₁ z u₃, rho_twist_eq Qh ϕ ρ hB₂ z u₃]
    rw [htw, (mem_skewEndSubmodule.mp (hρ_skew z)) (Qh.twist (ρ x u₂)) u₃,
      Qh.twist_isSelfAdjoint, htwz, Qh.metric_symm (ρ x u₂)]
  have h3 : Qh.metric (ρ x (ρ z (Qh.twist u₂))) u₃ = -Qh.metric (ρ z (Qh.twist u₂)) (ρ x u₃) :=
    (mem_skewEndSubmodule.mp (hρ_skew x)) (ρ z (Qh.twist u₂)) u₃
  rw [h1, h2, h3]
  ring

private lemma jacobi_SSH_H {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (x₁ x₂ : S) (u : H) :
    Qh.bracket (ϕ x₁) (ρ x₂ u) - Qh.bracket (ϕ x₂) (ρ x₁ u) - ρ ⁅x₁, x₂⁆ (Qh.twist u) = 0 := by
  have h1 : Qh.bracket (ϕ x₁) (ρ x₂ u) = ρ x₁ (ρ x₂ (Qh.twist u)) := by
    rw [← rho_twist_eq Qh ϕ ρ hB₂ x₁ (ρ x₂ u), twist_comp_rho_eq Qh ϕ ρ hB₁ x₂ u,
      rho_twist_eq Qh ϕ ρ hB₂ x₂ u]
  have h2 : Qh.bracket (ϕ x₂) (ρ x₁ u) = ρ x₂ (ρ x₁ (Qh.twist u)) := by
    rw [← rho_twist_eq Qh ϕ ρ hB₂ x₂ (ρ x₁ u), twist_comp_rho_eq Qh ϕ ρ hB₁ x₁ u,
      rho_twist_eq Qh ϕ ρ hB₂ x₁ u]
  rw [h1, h2, hE x₁ x₂ u]
  abel

private lemma jacobi_SSH_dual {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (x₁ x₂ : S) (u : H) (z : S) :
    doubleExtGamma Qh ρ (ϕ x₁) (ρ x₂ u) z - doubleExtGamma Qh ρ (ϕ x₂) (ρ x₁ u) z -
      coadjoint ⁅x₁, x₂⁆ (doubleExtLMap Qh ϕ u) z = 0 := by
  simp only [doubleExtGamma_apply, coadjoint_apply, doubleExtLMap_apply]
  have h1 : Qh.metric (ρ z (ϕ x₁)) (ρ x₂ u) = -Qh.metric u (ϕ ⁅x₂, ⁅z, x₁⁆⁆) := by
    rw [← hC z x₁, Qh.metric_symm, (mem_skewEndSubmodule.mp (hρ_skew x₂)) u (ϕ ⁅z, x₁⁆),
      hC x₂ ⁅z, x₁⁆]
  have h2 : Qh.metric (ρ z (ϕ x₂)) (ρ x₁ u) = -Qh.metric u (ϕ ⁅x₁, ⁅z, x₂⁆⁆) := by
    rw [← hC z x₂, Qh.metric_symm, (mem_skewEndSubmodule.mp (hρ_skew x₁)) u (ϕ ⁅z, x₂⁆),
      hC x₁ ⁅z, x₂⁆]
  have hjac : -⁅x₂, ⁅z, x₁⁆⁆ + ⁅x₁, ⁅z, x₂⁆⁆ + ⁅⁅x₁, x₂⁆, z⁆ = 0 := by
    have hleib := leibniz_lie x₁ x₂ z
    rw [← lie_skew z x₁, ← lie_skew z x₂, lie_neg, lie_neg]
    exact eq_of_sub_eq_zero (by rw [sub_zero, hleib]; abel)
  rw [h1, h2]
  have hsum : -Qh.metric u (ϕ ⁅x₂, ⁅z, x₁⁆⁆) - -Qh.metric u (ϕ ⁅x₁, ⁅z, x₂⁆⁆) -
      -Qh.metric u (ϕ ⁅⁅x₁, x₂⁆, z⁆) =
      Qh.metric u (ϕ (-⁅x₂, ⁅z, x₁⁆⁆ + ⁅x₁, ⁅z, x₂⁆⁆ + ⁅⁅x₁, x₂⁆, z⁆)) := by
    simp only [map_add, map_neg]
    ring
  rw [hsum, hjac, map_zero, map_zero]

private lemma jacobi_SSS_H {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [LieRing S] [LieAlgebra K S]
    (ϕ : S →ₗ[K] H) (ρ : S →ₗ[K] Module.End K H)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (x₁ x₂ x₃ : S) :
    -ρ ⁅x₂, x₃⁆ (ϕ x₁) - ρ ⁅x₃, x₁⁆ (ϕ x₂) - ρ ⁅x₁, x₂⁆ (ϕ x₃) = 0 := by
  rw [← hC ⁅x₂, x₃⁆ x₁, ← hC ⁅x₃, x₁⁆ x₂, ← hC ⁅x₁, x₂⁆ x₃]
  calc
    -ϕ ⁅⁅x₂, x₃⁆, x₁⁆ - ϕ ⁅⁅x₃, x₁⁆, x₂⁆ - ϕ ⁅⁅x₁, x₂⁆, x₃⁆ =
        -ϕ (⁅⁅x₂, x₃⁆, x₁⁆ + ⁅⁅x₃, x₁⁆, x₂⁆ + ⁅⁅x₁, x₂⁆, x₃⁆) := by
      simp only [map_add]
      abel
    _ = 0 := by rw [lie_jacobi_cyclic, map_zero, neg_zero]

private lemma jacobi_SSS_dual {K S : Type*} [CommRing K] [LieRing S] [LieAlgebra K S]
    (φ : S →ₗ[K] Module.Dual K S)
    (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (x₁ x₂ x₃ z : S) :
    -coadjoint ⁅x₂, x₃⁆ (φ x₁) z - coadjoint ⁅x₃, x₁⁆ (φ x₂) z -
      coadjoint ⁅x₁, x₂⁆ (φ x₃) z = 0 := by
  simp only [coadjoint_apply, ← hD ⁅x₂, x₃⁆ x₁ z, ← hD ⁅x₃, x₁⁆ x₂ z, ← hD ⁅x₁, x₂⁆ x₃ z]
  have hsum : φ ⁅⁅x₂, x₃⁆, x₁⁆ z + φ ⁅⁅x₃, x₁⁆, x₂⁆ z + φ ⁅⁅x₁, x₂⁆, x₃⁆ z = 0 := by
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, lie_jacobi_cyclic,
      map_zero, LinearMap.zero_apply]
  calc
    -φ ⁅⁅x₂, x₃⁆, x₁⁆ z - φ ⁅⁅x₃, x₁⁆, x₂⁆ z - φ ⁅⁅x₁, x₂⁆, x₃⁆ z =
        -(φ ⁅⁅x₂, x₃⁆, x₁⁆ z + φ ⁅⁅x₃, x₁⁆, x₂⁆ z + φ ⁅⁅x₁, x₂⁆, x₃⁆ z) := by ring
    _ = 0 := by rw [hsum, neg_zero]

private lemma doubleExt_hom_jacobi {K H S : Type*} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) [HomLie.IsCentroidTwist Qh.toAlgebra]
    (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0)
    (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (a b c : S × H × Module.Dual K S) :
    doubleExtBracket Qh ρ τ μ (doubleExtTwist Qh ϕ φ a) (doubleExtBracket Qh ρ τ μ b c) +
      doubleExtBracket Qh ρ τ μ (doubleExtTwist Qh ϕ φ b) (doubleExtBracket Qh ρ τ μ c a) +
      doubleExtBracket Qh ρ τ μ (doubleExtTwist Qh ϕ φ c) (doubleExtBracket Qh ρ τ μ a b) =
        0 := by
  rcases a with ⟨x₁, u₁, α₁⟩
  rcases b with ⟨x₂, u₂, α₂⟩
  rcases c with ⟨x₃, u₃, α₃⟩
  have hphi_lam : ∀ x y z : S, Qh.bracket (ϕ x) (doubleExtLambda Qh τ y z) = 0 := by
    intro x y z
    rw [← rho_twist_eq Qh ϕ ρ hB₂ x, twist_doubleExtLambda Qh τ hF₁ y z, map_zero]
  have htw_lam : ∀ (u : H) (x y : S), Qh.bracket (Qh.twist u) (doubleExtLambda Qh τ x y) = 0 := by
    intro u x y
    rw [Qh.toAlgebra.bracket_twist_left_eq_right, twist_doubleExtLambda Qh τ hF₁ x y, map_zero]
  have hgam_phi_lam : ∀ x y z : S, doubleExtGamma Qh ρ (ϕ x) (doubleExtLambda Qh τ y z) = 0 := by
    intro x y z
    ext w
    rw [doubleExtGamma_apply, LinearMap.zero_apply, Qh.metric_symm, metric_doubleExtLambda,
      ← hC w x, hF₂ y ⁅w, x⁆, LinearMap.zero_apply, neg_zero]
  have hgam_tw_lam : ∀ (u : H) (x y : S),
      doubleExtGamma Qh ρ (Qh.twist u) (doubleExtLambda Qh τ x y) = 0 := by
    intro u x y
    ext w
    rw [doubleExtGamma_apply, LinearMap.zero_apply, rho_twist_eq Qh ϕ ρ hB₂ w u,
      ← twist_comp_rho_eq Qh ϕ ρ hB₁ w u, Qh.twist_isSelfAdjoint,
      twist_doubleExtLambda Qh τ hF₁ x y, map_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, doubleExtBracket_fst, doubleExtTwist_fst, zero_lie, add_zero,
      Prod.fst_zero]
  · simp only [Prod.snd_add, Prod.fst_add, doubleExtBracket_fst, doubleExtBracket_snd_fst,
      doubleExtTwist_fst, doubleExtTwist_snd_fst, zero_sub, map_zero, LinearMap.zero_apply,
      LinearMap.add_apply, map_add, map_sub, hphi_lam, htw_lam, zero_add, add_zero, sub_zero,
      Prod.snd_zero, Prod.fst_zero]
    have hHHH := Qh.hom_jacobi u₁ u₂ u₃
    have hSHH₁ := jacobi_SHH_H Qh ϕ ρ hB₁ hB₃ x₁ u₂ u₃
    have hSHH₂ := jacobi_SHH_H Qh ϕ ρ hB₁ hB₃ x₂ u₃ u₁
    have hSHH₃ := jacobi_SHH_H Qh ϕ ρ hB₁ hB₃ x₃ u₁ u₂
    have hSSH₁ := jacobi_SSH_H Qh ϕ ρ hB₁ hB₂ hE x₁ x₂ u₃
    have hSSH₂ := jacobi_SSH_H Qh ϕ ρ hB₁ hB₂ hE x₂ x₃ u₁
    have hSSH₃ := jacobi_SSH_H Qh ϕ ρ hB₁ hB₂ hE x₃ x₁ u₂
    have hSSS := jacobi_SSS_H ϕ ρ hC x₁ x₂ x₃
    have hcomb :
        (Qh.bracket (Qh.twist u₁) (Qh.bracket u₂ u₃) +
          Qh.bracket (Qh.twist u₂) (Qh.bracket u₃ u₁) +
          Qh.bracket (Qh.twist u₃) (Qh.bracket u₁ u₂)) +
        (Qh.bracket (ϕ x₁) (Qh.bracket u₂ u₃) - Qh.bracket (Qh.twist u₂) (ρ x₁ u₃) +
          Qh.bracket (Qh.twist u₃) (ρ x₁ u₂)) +
        (Qh.bracket (ϕ x₂) (Qh.bracket u₃ u₁) - Qh.bracket (Qh.twist u₃) (ρ x₂ u₁) +
          Qh.bracket (Qh.twist u₁) (ρ x₂ u₃)) +
        (Qh.bracket (ϕ x₃) (Qh.bracket u₁ u₂) - Qh.bracket (Qh.twist u₁) (ρ x₃ u₂) +
          Qh.bracket (Qh.twist u₂) (ρ x₃ u₁)) +
        (Qh.bracket (ϕ x₁) (ρ x₂ u₃) - Qh.bracket (ϕ x₂) (ρ x₁ u₃) - ρ ⁅x₁, x₂⁆ (Qh.twist u₃)) +
        (Qh.bracket (ϕ x₂) (ρ x₃ u₁) - Qh.bracket (ϕ x₃) (ρ x₂ u₁) - ρ ⁅x₂, x₃⁆ (Qh.twist u₁)) +
        (Qh.bracket (ϕ x₃) (ρ x₁ u₂) - Qh.bracket (ϕ x₁) (ρ x₃ u₂) - ρ ⁅x₃, x₁⁆ (Qh.twist u₂)) +
        (-ρ ⁅x₂, x₃⁆ (ϕ x₁) - ρ ⁅x₃, x₁⁆ (ϕ x₂) - ρ ⁅x₁, x₂⁆ (ϕ x₃)) = 0 := by
      rw [hHHH, hSHH₁, hSHH₂, hSHH₃, hSSH₁, hSSH₂, hSSH₃, hSSS]
      abel
    exact Eq.trans (by abel) hcomb
  · ext z
    simp only [Prod.snd_add, doubleExtBracket_fst, doubleExtBracket_snd_fst,
      doubleExtBracket_snd_snd, doubleExtTwist_fst, doubleExtTwist_snd_fst,
      doubleExtTwist_snd_snd, map_zero, zero_sub, zero_add, map_add, map_sub, hF₂, hF₁,
      hgam_phi_lam, hgam_tw_lam, sub_zero, add_zero, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.zero_apply, Prod.snd_zero]
    have hHHH := jacobi_HHH_dual Qh ϕ ρ hB₂ hB₃ u₁ u₂ u₃ z
    have hSHH₁ := jacobi_SHH_dual Qh ϕ ρ hρ_skew hB₁ hB₂ hC hE x₁ u₂ u₃ z
    have hSHH₂ := jacobi_SHH_dual Qh ϕ ρ hρ_skew hB₁ hB₂ hC hE x₂ u₃ u₁ z
    have hSHH₃ := jacobi_SHH_dual Qh ϕ ρ hρ_skew hB₁ hB₂ hC hE x₃ u₁ u₂ z
    have hSSH₁ := jacobi_SSH_dual Qh ϕ ρ hρ_skew hC x₁ x₂ u₃ z
    have hSSH₂ := jacobi_SSH_dual Qh ϕ ρ hρ_skew hC x₂ x₃ u₁ z
    have hSSH₃ := jacobi_SSH_dual Qh ϕ ρ hρ_skew hC x₃ x₁ u₂ z
    have hSSS := jacobi_SSS_dual φ hD x₁ x₂ x₃ z
    linear_combination hHHH + hSHH₁ + hSHH₂ + hSHH₃ + hSSH₁ + hSSH₂ + hSSH₃ + hSSS

end StructureMaps

/-! ### 3. Main Theorem (`\ref{teorema}`): The Double Extension Quadratic Hom-Lie Algebra -/

section MainTheorem

/-- Given a quadratic Hom-Lie algebra `Qh` with centroid twist map, a Lie algebra `S`, linear
maps `ϕ, φ, ρ, τ`, and a skew-symmetric bilinear map `μ` satisfying the compatibility axioms
`(A)`–`(G)`, `S × H × Module.Dual K S` carries a quadratic Hom-Lie algebra structure
`(doubleExtBracket, doubleExtTwist, doubleExtMetric)`. -/
noncomputable def doubleExtAlgebra {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) [HomLie.IsCentroidTwist Qh.toAlgebra]
    (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S)
    (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hμ_alt : ∀ x : S, μ x x = 0)
    (hA : ∀ x y : S, φ x y = φ y x)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
    (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0)
    (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0)
    (hG : ∀ x y z : S, μ x y z = μ y z x) :
    HomLie.QuadraticAlgebra K (S × H × Module.Dual K S) where
  bracket := doubleExtBracket Qh ρ τ μ
  twist := doubleExtTwist Qh ϕ φ
  bracket_self' := doubleExtBracket_self Qh ρ τ μ hρ_skew hμ_alt hF₃
  hom_jacobi' :=
    doubleExt_hom_jacobi Qh ϕ φ ρ τ μ hρ_skew hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂
  metric := doubleExtMetric Qh
  metric_isSymm' := doubleExtMetric_symm Qh
  metric_nondegenerate' := doubleExtMetric_nondegenerate Qh
  metric_invariant' := doubleExtMetric_invariant Qh ρ τ μ hρ_skew hF₃ hG
  twist_isSelfAdjoint' := doubleExtTwist_isSelfAdjoint Qh ϕ φ hA

@[simp]
theorem doubleExtAlgebra_bracket {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).bracket =
      doubleExtBracket Qh ρ τ μ := by
  rfl

@[simp]
theorem doubleExtAlgebra_twist {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).twist =
      doubleExtTwist Qh ϕ φ := by
  rfl

@[simp]
theorem doubleExtAlgebra_metric {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).metric =
      doubleExtMetric Qh := by
  rfl

/-- The twist map of the double extension quadratic Hom-Lie algebra lies in the centroid. -/
instance doubleExt_isCentroidTwist {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    HomLie.IsCentroidTwist
      (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).toAlgebra where
  twist_bracket a b :=
    doubleExt_twist_bracket Qh ϕ φ ρ τ μ hρ_skew hB₁ hB₂ hC hD hF₁ hF₂ a b

end MainTheorem

/-! ### 4. Zero-Twist and Nilpotency Characterizations -/

section Nilpotency

private lemma doubleExtTwist_pow_succ_zero {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) (n : ℕ) (w : H) (β : Module.Dual K S) :
    (doubleExtTwist Qh ϕ φ ^ (n + 1)) (0, w, β) =
      (0, (Qh.twist ^ (n + 1)) w, doubleExtLMap Qh ϕ ((Qh.twist ^ n) w)) := by
  induction n with
  | zero =>
    simp only [pow_one, pow_zero, one_apply_eq_self, doubleExtTwist_apply, map_zero, zero_add]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, doubleExtTwist_apply]
    simp only [map_zero, zero_add, ← mul_apply_eq_comp, ← pow_succ']

/-- The double extension twist map vanishes if and only if `Qh.twist`, `ϕ`, and `φ` all vanish. -/
theorem doubleExtTwist_eq_zero_iff {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) :
    doubleExtTwist Qh ϕ φ = 0 ↔ Qh.twist = 0 ∧ ϕ = 0 ∧ φ = 0 := by
  constructor
  · intro h
    have h0 : ∀ a, doubleExtTwist Qh ϕ φ a = 0 := fun a ↦ by rw [h, LinearMap.zero_apply]
    refine ⟨LinearMap.ext fun u ↦ ?_, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
    · have hu := congrArg (fun p : S × H × Module.Dual K S ↦ p.2.1) (h0 (0, u, 0))
      simpa using hu
    · have hx := congrArg (fun p : S × H × Module.Dual K S ↦ p.2.1) (h0 (x, 0, 0))
      simpa using hx
    · have hx := congrArg (fun p : S × H × Module.Dual K S ↦ p.2.2) (h0 (x, 0, 0))
      simpa using hx
  · rintro ⟨hT, hϕ, hφ⟩
    refine LinearMap.ext fun ⟨x, u, α⟩ ↦ Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [doubleExtTwist_apply, hT, hϕ, LinearMap.zero_apply, add_zero, Prod.snd_zero,
        Prod.fst_zero]
    · ext y
      simp only [doubleExtTwist_apply, hϕ, hφ, LinearMap.add_apply, LinearMap.zero_apply,
        doubleExtLMap_apply, map_zero, add_zero, Prod.snd_zero]

/-- Characterization of when the twist map of `doubleExtAlgebra` vanishes. -/
theorem doubleExt_twist_eq_zero_iff {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).twist = 0 ↔
      Qh.twist = 0 ∧ ϕ = 0 ∧ φ = 0 :=
  doubleExtTwist_eq_zero_iff Qh ϕ φ

/-- The double extension twist map is nilpotent if and only if `Qh.twist` is nilpotent. -/
theorem doubleExtTwist_isNilpotent_iff {K H S : Type*} [CommRing K]
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S]
    (Qh : HomLie.QuadraticAlgebra K H) (ϕ : S →ₗ[K] H)
    (φ : S →ₗ[K] Module.Dual K S) :
    IsNilpotent (doubleExtTwist Qh ϕ φ) ↔ IsNilpotent Qh.twist := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, LinearMap.ext fun u ↦ ?_⟩
    cases n with
    | zero =>
      have h0 : (0, u, (0 : Module.Dual K S)) = 0 := by
        simpa [pow_zero, one_apply_eq_self] using LinearMap.congr_fun hn (0, u, 0)
      rw [Prod.ext_iff, Prod.ext_iff] at h0
      simpa using h0.2.1
    | succ m =>
      have h0 : (0, (Qh.twist ^ (m + 1)) u, doubleExtLMap Qh ϕ ((Qh.twist ^ m) u)) = 0 := by
        simpa [doubleExtTwist_pow_succ_zero] using LinearMap.congr_fun hn (0, u, 0)
      rw [Prod.ext_iff, Prod.ext_iff] at h0
      simpa using h0.2.1
  · rintro ⟨k, hk⟩
    refine ⟨k + 2, LinearMap.ext fun ⟨x, u, α⟩ ↦ ?_⟩
    cases k with
    | zero =>
      have hw : ∀ w : H, w = 0 := fun w ↦ by
        simpa [pow_zero, one_apply_eq_self] using LinearMap.congr_fun hk w
      have h1 : doubleExtTwist Qh ϕ φ (x, u, α) = (0, 0, φ x + doubleExtLMap Qh ϕ u) := by
        rw [doubleExtTwist_apply, hw (ϕ x + Qh.twist u)]
      rw [pow_two, mul_apply_eq_comp, h1, doubleExtTwist_apply]
      simp
    | succ m =>
      have h0 : (Qh.twist ^ (m + 1)) (ϕ x + Qh.twist u) = 0 := by
        rw [hk, LinearMap.zero_apply]
      have h1 : (doubleExtTwist Qh ϕ φ ^ (m + 1)) (doubleExtTwist Qh ϕ φ (x, u, α)) =
          (0, 0, doubleExtLMap Qh ϕ ((Qh.twist ^ m) (ϕ x + Qh.twist u))) := by
        rw [doubleExtTwist_apply, doubleExtTwist_pow_succ_zero, h0]
      rw [pow_succ', mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, h1, doubleExtTwist_apply]
      simp

/-- The twist map of `doubleExtAlgebra` is nilpotent if and only if `Qh.twist` is nilpotent. -/
theorem doubleExt_isNilpotent_iff {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x} :
    IsNilpotent
        (doubleExtAlgebra Qh ϕ φ ρ τ μ
          hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).twist ↔
      IsNilpotent Qh.twist :=
  doubleExtTwist_isNilpotent_iff Qh ϕ φ

/-- If `Qh.twist` is nilpotent, then the twist map of `doubleExtAlgebra` is nilpotent. -/
theorem doubleExt_isNilpotent_of_isNilpotent {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [LieRing S] [LieAlgebra K S]
    {Qh : HomLie.QuadraticAlgebra K H} [HomLie.IsCentroidTwist Qh.toAlgebra]
    {ϕ : S →ₗ[K] H} {φ : S →ₗ[K] Module.Dual K S} {ρ : S →ₗ[K] Module.End K H}
    {τ : S →ₗ[K] H →ₗ[K] Module.Dual K S} {μ : S →ₗ[K] S →ₗ[K] Module.Dual K S}
    {hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric}
    {hμ_alt : ∀ x : S, μ x x = 0}
    {hA : ∀ x y : S, φ x y = φ y x}
    {hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x)}
    {hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x)}
    {hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra}
    {hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)}
    {hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆}
    {hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u))}
    {hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0}
    {hF₂ : ∀ (x y : S), τ x (ϕ y) = 0}
    {hF₃ : ∀ (x : S) (u : H), τ x u x = 0}
    {hG : ∀ x y z : S, μ x y z = μ y z x}
    (hNil : IsNilpotent Qh.twist) :
    IsNilpotent
      (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).twist :=
  (doubleExt_isNilpotent_iff).mpr hNil

end Nilpotency

end Papers.arxiv_2409_04546
