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

public import Papers.arxiv_2409_04546.DoubleExtension
public import Papers.arxiv_2409_04546.Section1
public import Papers.arxiv_2409_04546.QuotientAndLambda
public import PaperLib.Algebra.Lie.DoubleExtension
public import TauCeti.Algebra.Octonion.Basic

import PaperLib.Algebra.Lie.SemisimpleProduct
import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Case 2 Disproofs and Case 1 Errata Counterexamples

Formalizes all Case 2 disproofs, the standing-hypothesis non-vacuity witness, and Case 1 errata
counterexamples for `main.tex` (`arXiv:2409.04546`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `Q₆ K`: 6-dim indecomposable non-Lie quadratic Hom-Lie algebra (`T² = 0`, `T ≠ 0`) witnessing
  `standing_hypotheses_nonvacuous`, refuting `Prop. \ref{g es perfecta}` &
  `Prop. \ref{ideal maximal}`(ii), with no double-extension model over simple `S`.
- `imagOctonionHomLie K`: 7-dim simple indecomposable non-Lie quadratic Hom-Lie algebra (`T = 0`),
  refuting `Prop. \ref{ideal maximal}`(i) (`T = 0`), with no nontrivial double-extension model.
- `lemma_T_y_Lambda_arbitrary_compl_counterexample`: `sl₂[ε]/(ε³) × Q₆ ℚ` counterexample for an
  arbitrary complement `S₀` in `Lemma \ref{T y Lambda}`.

## Source correspondence
- `Prop. \ref{g es perfecta}` (`main.tex:264-282`): `prop_g_es_perfecta_disproof`.
- `Prop. \ref{ideal maximal}`(i),(ii) (`main.tex:288-301`):
  `prop_ideal_maximal_i_counterexample_twist_zero`, `prop_ideal_maximal_ii_disproof`.
- `Lemma \ref{T y Lambda}` (`main.tex:344-346`): `lemma_T_y_Lambda_arbitrary_compl_counterexample`.
- `Cor. \ref{corolario}` (`main.tex:781-786`): `q6_not_doubleExt_of_isSimple`,
  `imagOctonionHomLie_not_doubleExt_of_nontrivial`.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

universe u

/-! ### Part 1: 6-Dimensional Case-2 Counterexample `Q₆` -/

section Q6Construction

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma dual_k_apply {K : Type*} [CommRing K] (α : Module.Dual K K) (x : K) :
    α x = x * α 1 := by
  calc α x = α (x • 1) := by rw [smul_eq_mul, mul_one]
    _ = x * α 1 := by rw [map_smul, smul_eq_mul]

/-- The 4-dimensional diamond Lie algebra `LieAlgebra.Diamond K` viewed as a quadratic Hom-Lie
algebra with zero twist map. -/
def diamondZeroTwist (K : Type*) [Field K] :
    HomLie.QuadraticAlgebra K (LieAlgebra.Diamond K) where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun _ _ ↦ lie_add _ _ _
          map_smul' := fun c y ↦ lie_smul c x y }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.add_apply, add_lie]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.smul_apply, smul_lie] }
  twist := 0
  bracket_self' := lie_self
  hom_jacobi' _ _ _ := by simp only [LinearMap.zero_apply, map_zero, add_zero]
  metric := LieAlgebra.Diamond.bilinForm K
  metric_isSymm' := LieAlgebra.Diamond.isSymm_bilinForm K
  metric_nondegenerate' := LieAlgebra.Diamond.nondegenerate_bilinForm K
  metric_invariant' x y z := (LinearMap.BilinForm.isQuadraticLie_iff.mpr
    ⟨LieAlgebra.Diamond.isSymm_bilinForm K, LieAlgebra.Diamond.nondegenerate_bilinForm K,
      LieAlgebra.Diamond.lieInvariant_bilinForm K⟩).apply_lie_eq x y z
  twist_isSelfAdjoint' _ _ := by simp

@[simp] theorem diamondZeroTwist_bracket (K : Type*) [Field K] (x y : LieAlgebra.Diamond K) :
    (diamondZeroTwist K).bracket x y = ⁅x, y⁆ := by rfl

@[simp] theorem diamondZeroTwist_twist (K : Type*) [Field K] :
    (diamondZeroTwist K).twist = 0 := by rfl

@[simp] theorem diamondZeroTwist_metric (K : Type*) [Field K] :
    (diamondZeroTwist K).metric = LieAlgebra.Diamond.bilinForm K := by rfl

theorem diamondZeroTwist_isCentroidTwist (K : Type*) [Field K] :
    HomLie.IsCentroidTwist (diamondZeroTwist K).toAlgebra where
  twist_bracket _ _ := by simp

/-- Skew-symmetric endomorphism `D : Diamond K →ₗ[K] Diamond K` sending `⟨α, (u, v), a⟩` to
`⟨0, (-α 1, 0), u⟩`. -/
def diamondSkewMap (K : Type*) [Field K] :
    LieAlgebra.Diamond K →ₗ[K] LieAlgebra.Diamond K where
  toFun x := ⟨0, (-x.dual 1, 0), x.mid.1⟩
  map_add' _ _ := by ext : 1 <;> [simp; ext <;> simp [add_comm]; simp]
  map_smul' _ _ := by ext : 1 <;> [simp; ext <;> simp [smul_eq_mul]; simp]

@[simp] theorem diamondSkewMap_dual {K : Type*} [Field K] (x : LieAlgebra.Diamond K) :
    (diamondSkewMap K x).dual = 0 := by rfl

@[simp] theorem diamondSkewMap_mid {K : Type*} [Field K] (x : LieAlgebra.Diamond K) :
    (diamondSkewMap K x).mid = (-x.dual 1, 0) := by rfl

@[simp] theorem diamondSkewMap_act {K : Type*} [Field K] (x : LieAlgebra.Diamond K) :
    (diamondSkewMap K x).act = x.mid.1 := by rfl

theorem diamondSkewMap_mem_skewEndSubmodule (K : Type*) [Field K] :
    diamondSkewMap K ∈ skewEndSubmodule (LieAlgebra.Diamond.bilinForm K) := by
  rw [mem_skewEndSubmodule]; intro x₁ x₂
  simp only [LieAlgebra.DoubleExtension.bilinForm_apply, diamondSkewMap_dual,
    diamondSkewMap_mid, diamondSkewMap_act, LinearMap.zero_apply,
    LieAlgebra.coe_planeDotInvariantForm, LieDerivation.planeDotForm_apply,
    dual_k_apply x₁.dual x₂.mid.1, dual_k_apply x₂.dual x₁.mid.1]
  ring

private lemma diamond_finiteDimensional (K : Type*) [Field K] :
    FiniteDimensional K (LieAlgebra.Diamond K) :=
  Module.Finite.equiv (LieAlgebra.DoubleExtension.toProdLinearEquiv _ _).symm

/-- The 6-dimensional quadratic Hom-Lie algebra `Q₆ K` over `K × Diamond K × Dual K K`, obtained
by double-extending `diamondZeroTwist K` by the 1-dimensional abelian Lie algebra `K` with
`ϕ = 0`, `φ(x)(y) = x * y`, `ρ(x) = x • diamondSkewMap K`, `τ = 0`, and `μ = 0`. -/
noncomputable def Q₆ (K : Type*) [Field K] [CharZero K] :
    HomLie.QuadraticAlgebra K (K × LieAlgebra.Diamond K × Module.Dual K K) :=
  @doubleExtAlgebra K (LieAlgebra.Diamond K) K _ _ _ _
    (diamond_finiteDimensional K) _ _ (diamondZeroTwist K) (diamondZeroTwist_isCentroidTwist K)
    (0 : K →ₗ[K] LieAlgebra.Diamond K) (LinearMap.mul K K)
    (LinearMap.toSpanSingleton K (Module.End K (LieAlgebra.Diamond K)) (diamondSkewMap K)) 0 0
    (fun x ↦ by
      rw [LinearMap.toSpanSingleton_apply, diamondZeroTwist_metric]
      exact Submodule.smul_mem _ x (diamondSkewMap_mem_skewEndSubmodule K))
    (fun _ ↦ by rfl) (fun _ _ ↦ by simp [mul_comm]) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Ring.lie_def, mul_comm])
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ _ ↦ by rfl)

/-- Centroid twist property for `Q₆ K`. -/
theorem q6_isCentroidTwist (K : Type*) [Field K] [CharZero K] :
    HomLie.IsCentroidTwist (Q₆ K).toAlgebra := by
  let _ := diamond_finiteDimensional K; let _ := diamondZeroTwist_isCentroidTwist K
  unfold Q₆; exact doubleExt_isCentroidTwist

theorem q6_bracket_apply {K : Type*} [Field K] [CharZero K]
    (x₁ x₂ : K) (h₁ h₂ : LieAlgebra.Diamond K) (α₁ α₂ : Module.Dual K K) :
    (Q₆ K).bracket (x₁, h₁, α₁) (x₂, h₂, α₂) =
      (0, x₁ • diamondSkewMap K h₂ - x₂ • diamondSkewMap K h₁ + ⁅h₁, h₂⁆,
        LieAlgebra.Diamond.bilinForm K (diamondSkewMap K h₁) h₂ • LinearMap.id) := by
  let _ := diamond_finiteDimensional K; let _ := diamondZeroTwist_isCentroidTwist K
  unfold Q₆; rw [doubleExtAlgebra_bracket, doubleExtBracket_apply]
  refine Prod.ext (by simp [Ring.lie_def, mul_comm]) (Prod.ext ?_ ?_)
  · have hlam : doubleExtLambda (diamondZeroTwist K) (0 : K →ₗ[K] _ →ₗ[K] _) x₁ x₂ = 0 :=
      (diamondZeroTwist K).metric_nondegenerate.1 _ fun _ ↦ by
        rw [metric_doubleExtLambda, LinearMap.zero_apply, LinearMap.zero_apply,
          LinearMap.zero_apply, neg_zero]
    simp only [hlam, zero_add, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
      diamondZeroTwist_bracket]
  · refine LinearMap.ext fun z ↦ ?_; simp [coadjoint_apply, Ring.lie_def, mul_comm]

theorem q6_twist_apply {K : Type*} [Field K] [CharZero K]
    (x : K) (h : LieAlgebra.Diamond K) (α : Module.Dual K K) :
    (Q₆ K).twist (x, h, α) = (0, 0, x • (LinearMap.id : Module.Dual K K)) := by
  let _ := diamond_finiteDimensional K; let _ := diamondZeroTwist_isCentroidTwist K
  unfold Q₆; rw [doubleExtAlgebra_twist, doubleExtTwist_apply]
  exact Prod.ext rfl (Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp))

theorem q6_metric_apply {K : Type*} [Field K] [CharZero K]
    (x₁ x₂ : K) (h₁ h₂ : LieAlgebra.Diamond K) (α₁ α₂ : Module.Dual K K) :
    (Q₆ K).metric (x₁, h₁, α₁) (x₂, h₂, α₂) =
      α₁ x₂ + α₂ x₁ + LieAlgebra.Diamond.bilinForm K h₁ h₂ := by
  let _ := diamond_finiteDimensional K; let _ := diamondZeroTwist_isCentroidTwist K
  unfold Q₆; rw [doubleExtAlgebra_metric, doubleExtMetric_apply, diamondZeroTwist_metric]

theorem q6_twist_pow_two (K : Type*) [Field K] [CharZero K] : (Q₆ K).twist ^ 2 = 0 := by
  refine LinearMap.ext fun ⟨x, h, α⟩ ↦ ?_
  rw [LinearMap.zero_apply, pow_two, mul_apply_eq_comp, q6_twist_apply, q6_twist_apply, zero_smul]
  simp only [Prod.mk_zero_zero]

/-- The twist map of `Q₆ K` is nilpotent (`T² = 0`). -/
theorem q6_twist_isNilpotent (K : Type*) [Field K] [CharZero K] : IsNilpotent (Q₆ K).twist :=
  ⟨2, q6_twist_pow_two K⟩

/-- The twist map of `Q₆ K` is nonzero. -/
theorem q6_twist_ne_zero (K : Type*) [Field K] [CharZero K] : (Q₆ K).twist ≠ 0 := fun h0 ↦ by
  have hz := congrArg (fun p : K × LieAlgebra.Diamond K × Module.Dual K K ↦ p.2.2 1)
    (LinearMap.congr_fun h0 (1, 0, 0))
  simp [q6_twist_apply] at hz

/-- The bracket of `Q₆ K` does not satisfy the untwisted Jacobi identity. -/
theorem q6_not_isLieJacobi (K : Type*) [Field K] [CharZero K] : ¬ IsLieJacobi (Q₆ K).toAlgebra := by
  intro hJ
  let a : K × LieAlgebra.Diamond K × Module.Dual K K := (1, 0, 0)
  let zb : LieAlgebra.Diamond K := ⟨0, (0, 0), 1⟩
  let e₁D : LieAlgebra.Diamond K := ⟨0, (1, 0), 0⟩
  let e₂D : LieAlgebra.Diamond K := ⟨0, (0, 1), 0⟩
  let b : K × LieAlgebra.Diamond K × Module.Dual K K := (0, zb, 0)
  let c : K × LieAlgebra.Diamond K × Module.Dual K K := (0, e₂D, 0)
  have hbc_diamond : ⁅zb, e₂D⁆ = -e₁D := by
    ext : 1
    · exact LinearMap.ext fun k ↦ by
        simp [zb, e₂D, e₁D, LieAlgebra.coe_planeDotInvariantForm,
          LieDerivation.planeDotForm_apply, LieAlgebra.diamondAction_apply]
    · ext <;> simp [zb, e₂D, e₁D, LieAlgebra.diamondAction_apply, Ring.lie_def]
    · simp [zb, e₂D, e₁D, Ring.lie_def]
  have hca : (Q₆ K).bracket c a = 0 := by
    rw [q6_bracket_apply]; exact Prod.ext rfl (Prod.ext (by ext : 1 <;> simp [e₂D]) (by simp [e₂D]))
  have hab : (Q₆ K).bracket a b = 0 := by
    rw [q6_bracket_apply]; exact Prod.ext rfl (Prod.ext (by ext : 1 <;> simp [zb]) (by simp [zb]))
  have hbc : (Q₆ K).bracket b c = (0, -e₁D, 0) := by
    rw [q6_bracket_apply]
    exact Prod.ext rfl (Prod.ext (by simp [hbc_diamond])
      (by simp [zb, e₂D, LieAlgebra.DoubleExtension.bilinForm_apply,
        LieAlgebra.coe_planeDotInvariantForm]))
  have habc : (Q₆ K).bracket a ((Q₆ K).bracket b c) = (0, -zb, 0) := by
    rw [hbc, q6_bracket_apply]
    exact Prod.ext rfl (Prod.ext (by ext : 1 <;> simp [e₁D, zb]) (by simp))
  have hcyc := (isLieJacobi_iff.mp hJ) a b c
  rw [habc, hca, hab, map_zero, map_zero, add_zero, add_zero] at hcyc
  have hact := congrArg (fun p : K × LieAlgebra.Diamond K × Module.Dual K K ↦ p.2.1.act) hcyc
  simp [zb] at hact

private lemma q6_eq_zero_of_disjoint_of_sStar_mem {K : Type*} [Field K] [CharZero K]
    {I I' : Ideal (Q₆ K).toAlgebra}
    (hsStar : ((0, 0, LinearMap.id) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈ I)
    (horth : ∀ p ∈ I, ∀ q ∈ I', (Q₆ K).metric p q = 0)
    (hdisj : Disjoint I.toSubmodule I'.toSubmodule) : I' = ⊥ := by
  let s : K × LieAlgebra.Diamond K × Module.Dual K K := (1, 0, 0)
  let sStar : K × LieAlgebra.Diamond K × Module.Dual K K := (0, 0, LinearMap.id)
  let e₁D : LieAlgebra.Diamond K := ⟨0, (1, 0), 0⟩
  let zD : LieAlgebra.Diamond K := ⟨LinearMap.id, (0, 0), 0⟩
  have kill_sStar (c : K) (hc : ((0, 0, c • LinearMap.id) :
      K × LieAlgebra.Diamond K × Module.Dual K K) ∈ I') : c = 0 := by
    have hm : c • sStar ∈ I.toSubmodule ⊓ I'.toSubmodule :=
      ⟨Submodule.smul_mem I.toSubmodule c hsStar, by simpa [sStar] using hc⟩
    simpa [sStar] using congrArg (fun p : K × LieAlgebra.Diamond K × Module.Dual K K ↦ p.2.2 1)
      ((Submodule.mem_bot K).mp (hdisj.le_bot hm))
  have bracket_zV_eq (η : Module.Dual K K) (u v a : K) (α : Module.Dual K K) :
      (Q₆ K).bracket (0, ⟨η, (u, v), a⟩, α) (0, zD, 0) = (0, 0, u • LinearMap.id) := by
    rw [q6_bracket_apply]; refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext : 1
      · exact LinearMap.ext fun k ↦ by simp [zD, LieAlgebra.coe_planeDotInvariantForm,
          LieAlgebra.diamondAction_apply, Ring.lie_def, mul_comm]
      · ext <;> simp [zD, LieAlgebra.diamondAction_apply, Ring.lie_def]
      · simp [zD, Ring.lie_def]
    · simp [zD, LieAlgebra.DoubleExtension.bilinForm_apply, LieAlgebra.coe_planeDotInvariantForm]
  have bracket_s_eq (η : Module.Dual K K) (u v a : K) (α : Module.Dual K K) :
      (Q₆ K).bracket s (0, ⟨η, (u, v), a⟩, α) = (0, ⟨0, (-η 1, 0), u⟩, 0) := by
    rw [q6_bracket_apply]; exact Prod.ext rfl (Prod.ext (by ext : 1 <;> simp) (by simp))
  have dual_mid_zero (η : Module.Dual K K) (u v a : K) (α : Module.Dual K K)
      (hw : ((0, ⟨η, (u, v), a⟩, α) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈ I') :
      η 1 = 0 ∧ u = 0 := by
    have h1 : (0, 0, u • LinearMap.id) ∈ I' := bracket_zV_eq η u v a α ▸ I'.bracket_mem_left hw
    have h2 : (0, 0, (-η 1) • LinearMap.id) ∈ I' := bracket_zV_eq 0 (-η 1) 0 u 0 ▸
      I'.bracket_mem_left (bracket_s_eq η u v a α ▸ I'.bracket_mem_right hw)
    exact ⟨neg_eq_zero.mp (kill_sStar (-η 1) h2), kill_sStar u h1⟩
  have bracket_e1_eq (v a : K) (α : Module.Dual K K) :
      (Q₆ K).bracket (0, ⟨0, (0, v), a⟩, α) (0, e₁D, 0) =
        (0, ⟨(-v) • LinearMap.id, (0, a), 0⟩, 0) := by
    rw [q6_bracket_apply]; refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext : 1
      · exact LinearMap.ext fun k ↦ by simp [e₁D, LieAlgebra.coe_planeDotInvariantForm,
          LieDerivation.planeDotForm_apply, LieAlgebra.diamondAction_apply, mul_comm]
      · ext <;> simp [e₁D, LieAlgebra.diamondAction_apply, Ring.lie_def]
      · simp [e₁D, Ring.lie_def]
    · simp [e₁D, LieAlgebra.DoubleExtension.bilinForm_apply, LieAlgebra.coe_planeDotInvariantForm]
  rw [eq_bot_iff]; rintro ⟨x, ⟨η, ⟨u, v⟩, a⟩, α⟩ hw
  have hx0 : x = 0 := by
    have hm := horth sStar hsStar (x, ⟨η, (u, v), a⟩, α) hw; rw [q6_metric_apply] at hm
    simpa [sStar, LieAlgebra.DoubleExtension.bilinForm_apply] using hm
  subst hx0; obtain ⟨hη1, hu0⟩ := dual_mid_zero η u v a α hw
  have hη : η = 0 := LinearMap.ext fun k ↦ by rw [dual_k_apply η k, hη1, mul_zero]; rfl
  subst hη hu0
  have hw1 : (0, ⟨(-v) • LinearMap.id, (0, a), 0⟩, 0) ∈ I' :=
    bracket_e1_eq v a α ▸ I'.bracket_mem_left hw
  have hv0 : v = 0 := by simpa using (dual_mid_zero ((-v) • LinearMap.id) 0 a 0 0 hw1).1
  subst hv0; rw [neg_zero, zero_smul] at hw1
  have hw2 : (0, ⟨(-a) • LinearMap.id, (0, 0), 0⟩, 0) ∈ I' :=
    bracket_e1_eq a 0 0 ▸ I'.bracket_mem_left hw1
  have ha0 : a = 0 := by simpa using (dual_mid_zero ((-a) • LinearMap.id) 0 0 0 0 hw2).1
  subst ha0
  have hα_eq : α = α 1 • LinearMap.id :=
    LinearMap.ext fun k ↦ by rw [dual_k_apply α k]; simp [smul_eq_mul, mul_comm]
  have hd0 : (⟨0, (0, 0), 0⟩ : LieAlgebra.Diamond K) = 0 := by ext : 1 <;> simp
  have hw' : ((0, 0, α 1 • LinearMap.id) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈ I' := by
    simpa [hd0, ← hα_eq] using hw
  have hα : α = 0 := by rw [hα_eq, kill_sStar (α 1) hw', zero_smul]
  rw [hd0, hα]; exact Ideal.mem_bot.mpr rfl

/-- `Q₆ K` is indecomposable. -/
theorem q6_isIndecomposable (K : Type*) [Field K] [CharZero K] : IsIndecomposable (Q₆ K) := by
  rw [isIndecomposable_def, isDecomposable_def]
  rintro ⟨J, hJbot, hJtop, hcomp⟩
  let s : K × LieAlgebra.Diamond K × Module.Dual K K := (1, 0, 0)
  let sStar : K × LieAlgebra.Diamond K × Module.Dual K K := (0, 0, LinearMap.id)
  have hs : s ∈ J.toSubmodule ⊔ (Q₆ K).metric.orthogonal J.toSubmodule := by
    rw [hcomp.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hs
  have hsum1 : a.1 + b.1 = 1 := congrArg Prod.fst hab
  have mem_sStar {I : Ideal (Q₆ K).toAlgebra} {p : K × LieAlgebra.Diamond K × Module.Dual K K}
      (hp : p ∈ I) (hp1 : p.1 ≠ 0) : sStar ∈ I := by
    rcases p with ⟨px, ph, pα⟩
    have htw : px • sStar ∈ I := by simpa [sStar, q6_twist_apply] using I.twist_mem hp
    simpa [smul_smul, inv_mul_cancel₀ hp1] using I.smul_mem px⁻¹ htw
  by_cases ha1 : a.1 = 0
  · have hb1 : b.1 ≠ 0 := by rw [ha1, zero_add] at hsum1; rw [hsum1]; exact one_ne_zero
    have hb' : b ∈ Ideal.orthogonal (Q₆ K) J := by
      rw [← Ideal.mem_toSubmodule, Ideal.orthogonal_toSubmodule]; exact hb
    exact hJbot (q6_eq_zero_of_disjoint_of_sStar_mem (mem_sStar hb' hb1)
      (fun p hp q hq ↦ (Q₆ K).metric_symm q p ▸ (Ideal.mem_orthogonal.mp hp) q hq)
      (Ideal.orthogonal_toSubmodule (Q₆ K) J ▸ hcomp.symm.disjoint))
  · have hbot : Ideal.orthogonal (Q₆ K) J = ⊥ := q6_eq_zero_of_disjoint_of_sStar_mem
      (mem_sStar ha ha1) (fun p hp q hq ↦ (Ideal.mem_orthogonal.mp hq) p hp)
      (Ideal.orthogonal_toSubmodule (Q₆ K) J ▸ hcomp.disjoint)
    exact hJtop (Ideal.toSubmodule_injective (by
      have hsup := hcomp.sup_eq_top
      rw [← Ideal.orthogonal_toSubmodule, hbot, Ideal.bot_toSubmodule, sup_bot_eq] at hsup
      exact hsup))

/-- Non-vacuity witness: all standing hypotheses of §1 and §2 are jointly satisfied by `Q₆ K`. -/
theorem standing_hypotheses_nonvacuous (K : Type u) [Field K] [CharZero K] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : FiniteDimensional K L)
      (Q : HomLie.QuadraticAlgebra K L),
      HomLie.IsCentroidTwist Q.toAlgebra ∧ IsNilpotent Q.twist ∧ Q.twist ≠ 0 ∧
        ¬ IsLieJacobi Q.toAlgebra ∧ IsIndecomposable Q := by
  have : FiniteDimensional K (LieAlgebra.Diamond K) := diamond_finiteDimensional K
  exact ⟨K × LieAlgebra.Diamond K × Module.Dual K K, inferInstance, inferInstance,
    inferInstance, Q₆ K, q6_isCentroidTwist K, q6_twist_isNilpotent K,
    q6_twist_ne_zero K, q6_not_isLieJacobi K, q6_isIndecomposable K⟩

/-- The derived submodule of `Q₆ K` is proper (`[Q₆, Q₆] ≠ Q₆`). -/
theorem q6_derivedSubmodule_ne_top (K : Type*) [Field K] [CharZero K] :
    derivedSubmodule (Q₆ K).toAlgebra ≠ ⊤ := fun htop ↦ by
  have hle : derivedSubmodule (Q₆ K).toAlgebra ≤
      LinearMap.ker (LinearMap.fst K K (LieAlgebra.Diamond K × Module.Dual K K)) :=
    derivedSubmodule_le_iff.mpr fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by simp [q6_bracket_apply]
  exact one_ne_zero (by simpa using hle (htop ▸ (Submodule.mem_top :
    ((1, 0, 0) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈ ⊤)))

/-- The center of `Q₆ K` is nontrivial (`Z(Q₆) ≠ ⊥`). -/
theorem q6_centerSubmodule_ne_bot (K : Type*) [Field K] [CharZero K] :
    centerSubmodule (Q₆ K).toAlgebra ≠ ⊥ := fun hbot ↦ by
  have hmem : ((0, 0, LinearMap.id) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈
      centerSubmodule (Q₆ K).toAlgebra := mem_centerSubmodule.mpr fun ⟨_, _, _⟩ ↦ by
    rw [q6_bracket_apply]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrArg (fun p : K × LieAlgebra.Diamond K × Module.Dual K K ↦ p.2.2 1) hmem

/-- **Case 2 disproof (strengthened)** of `Prop. \ref{g es perfecta}` (`main.tex:264-282`). -/
theorem prop_g_es_perfecta_disproof_strong (K : Type u) [Field K] [CharZero K] :
    ¬ (∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → Q.twist ≠ 0 → IsIndecomposable Q → ¬ IsLieJacobi Q.toAlgebra →
        derivedSubmodule Q.toAlgebra = ⊤) := fun hall ↦ by
  have := diamond_finiteDimensional K; have := q6_isCentroidTwist K
  exact q6_derivedSubmodule_ne_top K (hall _ (Q₆ K) (q6_twist_isNilpotent K)
    (q6_twist_ne_zero K) (q6_isIndecomposable K) (q6_not_isLieJacobi K))

/-- **Case 2 disproof** of `Prop. \ref{g es perfecta}` (`main.tex:264-282`). -/
theorem prop_g_es_perfecta_disproof (K : Type u) [Field K] [CharZero K] :
    ¬ (∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → ¬ IsLieJacobi Q.toAlgebra →
        derivedSubmodule Q.toAlgebra = ⊤) :=
  fun hall ↦ prop_g_es_perfecta_disproof_strong K (fun L _ _ _ Q _ hN _ _ hJ ↦ hall L Q hN hJ)

/-- Every proper ideal `I < ⊤` of `Q₆ K` containing `Ker(T)` equals `Ideal.kerTwist`. -/
theorem q6_ideal_ge_ker_eq_kerTwist {K : Type*} [Field K] [CharZero K]
    (I : Ideal (Q₆ K).toAlgebra) (hI_lt : I < ⊤)
    (hker : LinearMap.ker (Q₆ K).twist ≤ I.toSubmodule) :
    have : HomLie.IsCentroidTwist (Q₆ K).toAlgebra := q6_isCentroidTwist K
    I = Ideal.kerTwist (Q₆ K).toAlgebra := by
  have : HomLie.IsCentroidTwist (Q₆ K).toAlgebra := q6_isCentroidTwist K
  refine le_antisymm (fun p hp ↦ ?_) (fun p hp ↦ hker ((Ideal.mem_kerTwist _).mp hp))
  by_contra hpker
  have hp1 : p.1 ≠ 0 := fun h0 ↦ hpker (by
    rcases p with ⟨x, h, α⟩; change x = 0 at h0; subst h0
    rw [Ideal.mem_kerTwist, q6_twist_apply, zero_smul]; simp only [Prod.mk_zero_zero])
  apply ne_of_lt hI_lt; ext q; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hdiff_ker : q - (q.1 * (p.1)⁻¹) • p ∈ LinearMap.ker (Q₆ K).twist := by
    rw [LinearMap.mem_ker]; rcases p with ⟨px, ph, pα⟩; rcases q with ⟨qx, qh, qα⟩
    change px ≠ 0 at hp1
    change (Q₆ K).twist
      (qx - (qx * px⁻¹) * px, qh - (qx * px⁻¹) • ph, qα - (qx * px⁻¹) • pα) = 0
    rw [q6_twist_apply]; simp [mul_assoc, inv_mul_cancel₀ hp1]
  simpa using I.add_mem (I.smul_mem (q.1 * (p.1)⁻¹) hp) (hker hdiff_ker)

/-- Every proper ideal `I < ⊤` of `Q₆ K` containing `Ker(T)` has 1-dimensional abelian (hence
non-simple) quotient `Ideal.QuotientLie I hker`. -/
theorem q6_quotientLie_finrank_eq_one_and_not_isSimple {K : Type*} [Field K] [CharZero K]
    (I : Ideal (Q₆ K).toAlgebra) (hI_lt : I < ⊤)
    (hker : LinearMap.ker (Q₆ K).twist ≤ I.toSubmodule) :
    have : HomLie.IsCentroidTwist (Q₆ K).toAlgebra := q6_isCentroidTwist K
    Module.finrank K (Ideal.QuotientLie I hker) = 1 ∧
      IsLieAbelian (Ideal.QuotientLie I hker) ∧
      ¬ LieAlgebra.IsSimple K (Ideal.QuotientLie I hker) := by
  have : HomLie.IsCentroidTwist (Q₆ K).toAlgebra := q6_isCentroidTwist K
  have hIeq := q6_ideal_ge_ker_eq_kerTwist I hI_lt hker
  let ψ : Ideal.QuotientLie I hker →ₗ[K] K :=
    (I.toSubmodule.liftQ (LinearMap.fst K K (LieAlgebra.Diamond K × Module.Dual K K)) fun p hp ↦ by
      have htw : (Q₆ K).twist p = 0 := (Ideal.mem_kerTwist _).mp (hIeq ▸ hp)
      rcases p with ⟨x, h, α⟩; rw [q6_twist_apply] at htw
      simpa using congrArg (fun q : K × LieAlgebra.Diamond K × Module.Dual K K ↦ q.2.2 1) htw).comp
      LieOfJacobi.linearEquiv.toLinearMap
  let e : Ideal.QuotientLie I hker ≃ₗ[K] K := LinearEquiv.ofBijective ψ
    ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun q hq ↦ by
      obtain ⟨⟨x, h, α⟩, rfl⟩ := Ideal.quotientLieMk_surjective I hker q
      have hx0 : x = 0 := by simpa [ψ] using LinearMap.mem_ker.mp hq
      subst hx0; rw [Ideal.quotientLieMk_eq_zero]
      exact hker (by rw [LinearMap.mem_ker, q6_twist_apply, zero_smul]; exact Prod.mk_zero_zero)),
     fun x ↦ ⟨Ideal.quotientLieMk I hker (x, 0, 0), by simp [ψ]⟩⟩
  have hfin : Module.finrank K (Ideal.QuotientLie I hker) = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  have hab : IsLieAbelian (Ideal.QuotientLie I hker) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨⟨x₁, h₁, α₁⟩, rfl⟩ := Ideal.quotientLieMk_surjective I hker q₁
    obtain ⟨⟨x₂, h₂, α₂⟩, rfl⟩ := Ideal.quotientLieMk_surjective I hker q₂
    rw [Ideal.quotientLieMk_bracket, Ideal.quotientLieMk_eq_zero]
    exact hker (by
      rw [LinearMap.mem_ker, q6_bracket_apply, q6_twist_apply, zero_smul]; exact Prod.mk_zero_zero)⟩
  exact ⟨hfin, hab, fun hS ↦ hS.non_abelian hab⟩

/-- **Case 2 disproof (strengthened)** of `Prop. \ref{ideal maximal}`(ii) (`main.tex:288-297`)
under both `∀ I` and `∃ I` readings, even assuming `Q.twist ≠ 0` and `IsIndecomposable Q`. -/
theorem prop_ideal_maximal_ii_disproof_strong (K : Type u) [Field K] [CharZero K] :
    (¬ ∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → Q.twist ≠ 0 → IsIndecomposable Q → ¬ IsLieJacobi Q.toAlgebra →
        ∀ (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule),
          LinearMap.range Q.twist ≤ I.toSubmodule →
          (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) →
          LieAlgebra.IsSimple K (Ideal.QuotientLie I hker)) ∧
    (¬ ∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → Q.twist ≠ 0 → IsIndecomposable Q → ¬ IsLieJacobi Q.toAlgebra →
        ∃ (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule),
          LinearMap.range Q.twist ≤ I.toSubmodule ∧
          (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) ∧
          LieAlgebra.IsSimple K (Ideal.QuotientLie I hker)) := by
  have : FiniteDimensional K (LieAlgebra.Diamond K) := diamond_finiteDimensional K
  have : HomLie.IsCentroidTwist (Q₆ K).toAlgebra := q6_isCentroidTwist K
  have hI₀_lt : Ideal.kerTwist (Q₆ K).toAlgebra < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hs : ((1, 0, 0) : K × LieAlgebra.Diamond K × Module.Dual K K) ∈
        Ideal.kerTwist (Q₆ K).toAlgebra := htop ▸ Ideal.mem_top _
    rw [Ideal.mem_kerTwist, q6_twist_apply] at hs
    simpa using congrArg (fun p : K × LieAlgebra.Diamond K × Module.Dual K K ↦ p.2.2 1) hs
  have hker₀ : LinearMap.ker (Q₆ K).twist ≤ (Ideal.kerTwist (Q₆ K).toAlgebra).toSubmodule := by
    rw [Ideal.kerTwist_toSubmodule]
  have hrange : LinearMap.range (Q₆ K).twist ≤ (Ideal.kerTwist (Q₆ K).toAlgebra).toSubmodule := by
    rintro _ ⟨⟨x, h, α⟩, rfl⟩
    rw [Ideal.mem_toSubmodule, Ideal.mem_kerTwist, q6_twist_apply, q6_twist_apply, zero_smul]
    exact Prod.mk_zero_zero
  have hmax : ∀ J : Ideal (Q₆ K).toAlgebra, Ideal.kerTwist (Q₆ K).toAlgebra ≤ J →
      J = Ideal.kerTwist (Q₆ K).toAlgebra ∨ J = ⊤ := fun J hIJ ↦
    by_cases (fun hJtop : J = ⊤ ↦ Or.inr hJtop) fun hJtop ↦ Or.inl (q6_ideal_ge_ker_eq_kerTwist
      J (lt_top_iff_ne_top.mpr hJtop) ((Ideal.kerTwist_toSubmodule (Q₆ K).toAlgebra).symm ▸ hIJ))
  have hnotS0 := (q6_quotientLie_finrank_eq_one_and_not_isSimple
    (Ideal.kerTwist (Q₆ K).toAlgebra) hI₀_lt hker₀).2.2
  refine ⟨fun hall ↦ hnotS0 (hall _ (Q₆ K) (q6_twist_isNilpotent K) (q6_twist_ne_zero K)
    (q6_isIndecomposable K) (q6_not_isLieJacobi K) (Ideal.kerTwist (Q₆ K).toAlgebra) hI₀_lt hker₀
    hrange hmax), fun hex ↦ ?_⟩
  obtain ⟨I, hI_lt, hker, _, _, hS⟩ := hex _ (Q₆ K) (q6_twist_isNilpotent K) (q6_twist_ne_zero K)
    (q6_isIndecomposable K) (q6_not_isLieJacobi K)
  exact (q6_quotientLie_finrank_eq_one_and_not_isSimple I hI_lt hker).2.2 hS

/-- **Case 2 disproof** of `Prop. \ref{ideal maximal}`(ii) (`main.tex:288-297`) under both
`∀ I` and `∃ I` literal readings. -/
theorem prop_ideal_maximal_ii_disproof (K : Type u) [Field K] [CharZero K] :
    (¬ ∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → ¬ IsLieJacobi Q.toAlgebra →
        ∀ (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule),
          LinearMap.range Q.twist ≤ I.toSubmodule →
          (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) →
          LieAlgebra.IsSimple K (Ideal.QuotientLie I hker)) ∧
    (¬ ∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → ¬ IsLieJacobi Q.toAlgebra →
        ∃ (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule),
          LinearMap.range Q.twist ≤ I.toSubmodule ∧
          (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) ∧
          LieAlgebra.IsSimple K (Ideal.QuotientLie I hker)) :=
  have hs := prop_ideal_maximal_ii_disproof_strong K
  ⟨fun h ↦ hs.1 (fun L _ _ _ Q _ hN _ _ hJ ↦ h L Q hN hJ),
   fun h ↦ hs.2 (fun L _ _ _ Q _ hN _ _ hJ ↦ h L Q hN hJ)⟩

/-- Derived sequence `D^(0) = ⊤`, `D^(n+1) = [D^(n), D^(n)]` of a Hom-Lie algebra. -/
def homDerivedSeq {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLie.Algebra R L) : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => Submodule.span R
      {w : L | ∃ x ∈ homDerivedSeq H n, ∃ y ∈ homDerivedSeq H n, H.bracket x y = w}

private lemma homDerivedSeq_le_of_equiv {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLie.Algebra R L₁} {H₂ : HomLie.Algebra R L₂} (e : HomLie.Equiv H₁ H₂) :
    ∀ (n : ℕ) (x : L₂), x ∈ homDerivedSeq H₂ n → e.symm x ∈ homDerivedSeq H₁ n
  | 0, _, _ => Submodule.mem_top
  | n + 1, x, hx => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h; rw [e.symm.map_bracket]
      exact Submodule.subset_span ⟨e.symm a, homDerivedSeq_le_of_equiv e n a ha,
        e.symm b, homDerivedSeq_le_of_equiv e n b hb, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The 4th derived submodule of `Q₆ K` vanishes (`homDerivedSeq (Q₆ K).toAlgebra 4 = ⊥`). -/
theorem homDerivedSeq_q6_four_eq_bot (K : Type*) [Field K] [CharZero K] :
    homDerivedSeq (Q₆ K).toAlgebra 4 = ⊥ := by
  let W₁ := LinearMap.ker (LinearMap.fst K K (LieAlgebra.Diamond K × Module.Dual K K))
  have h1 : homDerivedSeq (Q₆ K).toAlgebra 1 ≤ W₁ := Submodule.span_le.mpr (by
    rintro _ ⟨⟨_, _, _⟩, _, ⟨_, _, _⟩, _, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply, q6_bracket_apply])
  let W₂ : Submodule K (K × LieAlgebra.Diamond K × Module.Dual K K) :=
    { carrier := {p | p.1 = 0 ∧ p.2.1.act = 0}, zero_mem' := ⟨rfl, by simp⟩
      add_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun c {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
  have h2 : homDerivedSeq (Q₆ K).toAlgebra 2 ≤ W₂ := Submodule.span_le.mpr (by
    rintro _ ⟨⟨x₁, h₁, α₁⟩, hx₁, ⟨x₂, h₂, α₂⟩, hx₂, rfl⟩
    have p1 : x₁ = 0 := h1 hx₁; have p2 : x₂ = 0 := h1 hx₂; subst p1 p2
    refine ⟨by rw [q6_bracket_apply], ?_⟩
    change ((Q₆ K).bracket (0, h₁, α₁) (0, h₂, α₂)).2.1.act = 0
    rw [q6_bracket_apply]; simp [Ring.lie_def, mul_comm])
  let W₃ : Submodule K (K × LieAlgebra.Diamond K × Module.Dual K K) :=
    { carrier := {p | p.1 = 0 ∧ p.2.1.mid = 0 ∧ p.2.1.act = 0}, zero_mem' := ⟨rfl, by simp, by simp⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
      smul_mem' := fun c {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ }
  have h3 : homDerivedSeq (Q₆ K).toAlgebra 3 ≤ W₃ := Submodule.span_le.mpr (by
    rintro _ ⟨⟨x₁, h₁, α₁⟩, hx₁, ⟨x₂, h₂, α₂⟩, hx₂, rfl⟩
    obtain ⟨p1, a1⟩ := h2 hx₁; obtain ⟨p2, a2⟩ := h2 hx₂
    change x₁ = 0 at p1; change x₂ = 0 at p2
    change h₁.act = 0 at a1; change h₂.act = 0 at a2; subst p1 p2
    refine ⟨by rw [q6_bracket_apply], ?_, ?_⟩
    · change ((Q₆ K).bracket (0, h₁, α₁) (0, h₂, α₂)).2.1.mid = 0
      rw [q6_bracket_apply]; simp [a1, a2, Ring.lie_def, mul_comm]
    · change ((Q₆ K).bracket (0, h₁, α₁) (0, h₂, α₂)).2.1.act = 0
      rw [q6_bracket_apply]; simp [Ring.lie_def, mul_comm])
  rw [eq_bot_iff]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨x₁, ⟨η₁, m₁, a₁⟩, α₁⟩, hx₁, ⟨x₂, ⟨η₂, m₂, a₂⟩, α₂⟩, hx₂, rfl⟩
  obtain ⟨p1, m10, a10⟩ := h3 hx₁; obtain ⟨p2, m20, a20⟩ := h3 hx₂
  change x₁ = 0 at p1; change x₂ = 0 at p2; change m₁ = 0 at m10; change m₂ = 0 at m20
  change a₁ = 0 at a10; change a₂ = 0 at a20; subst p1 p2 m10 m20 a10 a20
  rw [SetLike.mem_coe, Submodule.mem_bot, q6_bracket_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext : 1
    · exact LinearMap.ext fun k ↦ by simp
    · simp
    · simp
  · simp [LieAlgebra.DoubleExtension.bilinForm_apply, LieAlgebra.coe_planeDotInvariantForm]

private lemma doubleExt_homDerivedSeq_fst_surj {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [LieRing S] [LieAlgebra K S]
    [LieAlgebra.IsSimple K S] (Qh : HomLie.QuadraticAlgebra K H)
    [HomLie.IsCentroidTwist Qh.toAlgebra] (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S)
    (ρ : S →ₗ[K] Module.End K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S) (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hμ_alt : ∀ x : S, μ x x = 0) (hA : ∀ x y : S, φ x y = φ y x)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)) (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0) (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (hG : ∀ x y z : S, μ x y z = μ y z x) :
    ∀ (n : ℕ) (s : S), ∃ p ∈ homDerivedSeq (doubleExtAlgebra Qh ϕ φ ρ τ μ hρ_skew hμ_alt hA
      hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).toAlgebra n, p.1 = s
  | 0, s => ⟨(s, 0, 0), Submodule.mem_top, rfl⟩
  | n + 1, s => by
    let D := doubleExtAlgebra Qh ϕ φ ρ τ μ hρ_skew hμ_alt hA hB₁ hB₂ hB₃
      hC hD hE hF₁ hF₂ hF₃ hG
    let ih := doubleExt_homDerivedSeq_fst_surj Qh ϕ φ ρ τ μ hρ_skew hμ_alt hA hB₁ hB₂ hB₃
      hC hD hE hF₁ hF₂ hF₃ hG n
    let fst := LinearMap.fst K S (H × Module.Dual K S)
    let J : LieIdeal K S :=
      { (homDerivedSeq D.toAlgebra (n + 1)).map fst with
        lie_mem := fun {z w} hw ↦ by
          obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hw; clear hw
          induction hp using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨a, ha, b, hb, rfl⟩ := h
            obtain ⟨pa, hpa, hpa1⟩ := ih ⁅z, a.1⁆; obtain ⟨pb, hpb, hpb1⟩ := ih ⁅z, b.1⁆
            refine Submodule.mem_map.mpr ⟨D.bracket pa b + D.bracket a pb,
              Submodule.add_mem _ (Submodule.subset_span ⟨pa, hpa, b, hb, rfl⟩)
                (Submodule.subset_span ⟨a, ha, pb, hpb, rfl⟩), ?_⟩
            simp only [D, fst, LinearMap.fst_apply, Prod.fst_add,
              doubleExtAlgebra_bracket, doubleExtBracket_fst]
            rw [hpa1, hpb1, ← leibniz_lie z a.1 b.1]
          | zero => rw [map_zero, lie_zero]; exact Submodule.zero_mem _
          | add _ _ _ _ ha hb => rw [map_add, lie_add]; exact Submodule.add_mem _ ha hb
          | smul c _ _ ha => rw [map_smul, lie_smul]; exact Submodule.smul_mem _ c ha }
    obtain ⟨x, y, hxy_ne⟩ : ∃ x y : S, ⁅x, y⁆ ≠ 0 := by
      by_contra! hall; exact (LieAlgebra.IsSimple.non_abelian K (L := S)) ⟨hall⟩
    obtain ⟨px, hpx, hpx1⟩ := ih x; obtain ⟨py, hpy, hpy1⟩ := ih y
    have hJne : J ≠ ⊥ := fun hbot ↦ hxy_ne (by
      have hmem : ⁅x, y⁆ ∈ J := Submodule.mem_map.mpr
        ⟨D.bracket px py, Submodule.subset_span ⟨px, hpx, py, hpy, rfl⟩, by
          dsimp only [D, fst]
          rw [LinearMap.fst_apply, doubleExtAlgebra_bracket, doubleExtBracket_fst, hpx1, hpy1]⟩
      rwa [hbot, LieSubmodule.mem_bot] at hmem)
    exact Submodule.mem_map.mp
      ((LieAlgebra.IsSimple.eq_bot_or_eq_top J).resolve_left hJne ▸ LieSubmodule.mem_top s)

/-- `Q₆ K` is neither Hom-Lie isomorphic nor isometrically equivalent to any `doubleExtAlgebra`
whose quotient Lie algebra `S` is simple. -/
theorem q6_not_doubleExt_of_isSimple {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [LieRing S] [LieAlgebra K S]
    (Qh : HomLie.QuadraticAlgebra K H) [LieAlgebra.IsSimple K S]
    [HomLie.IsCentroidTwist Qh.toAlgebra] (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S)
    (ρ : S →ₗ[K] Module.End K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
    (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S) (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
    (hμ_alt : ∀ x : S, μ x x = 0) (hA : ∀ x y : S, φ x y = φ y x)
    (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)) (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0) (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (hG : ∀ x y z : S, μ x y z = μ y z x) :
    let D := doubleExtAlgebra Qh ϕ φ ρ τ μ hρ_skew hμ_alt hA hB₁ hB₂ hB₃
      hC hD hE hF₁ hF₂ hF₃ hG
    ¬ Nonempty (HomLie.Equiv (Q₆ K).toAlgebra D.toAlgebra) ∧
      ¬ Nonempty (IsometricEquiv (Q₆ K) D) := by
  intro D
  have notEquiv : ¬ Nonempty (HomLie.Equiv (Q₆ K).toAlgebra D.toAlgebra) := by
    rintro ⟨e⟩; have : Nontrivial S := LieAlgebra.IsSimple.nontrivial K S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨p, hp, hp1⟩ := doubleExt_homDerivedSeq_fst_surj Qh ϕ φ ρ τ μ
      hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG 4 s
    have hp0 := homDerivedSeq_le_of_equiv e 4 p hp
    rw [homDerivedSeq_q6_four_eq_bot, Submodule.mem_bot] at hp0
    have hpz : p = 0 := EquivLike.injective e.symm (by rw [hp0, map_zero])
    rw [hpz, Prod.fst_zero] at hp1; exact hs hp1.symm
  exact ⟨notEquiv, fun ⟨e⟩ ↦ notEquiv ⟨e.toEquiv⟩⟩

end Q6Construction

/-! ### Part 2: Case 1 Errata Counterexamples -/

section Case1Errata

/-- When `H.twist = 0`, `Ker(T) ⊔ Im(T) = ⊤`, so no proper ideal contains `Ker(T) ⊔ Im(T)`. -/
theorem ker_sup_range_eq_top_of_twist_eq_zero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (H : HomLie.Algebra R L) (h0 : H.twist = 0) :
    LinearMap.ker H.twist ⊔ LinearMap.range H.twist = ⊤ ∧
      ¬ ∃ I : Ideal H, I < ⊤ ∧
        LinearMap.ker H.twist ≤ I.toSubmodule ∧ LinearMap.range H.twist ≤ I.toSubmodule := by
  have htop : LinearMap.ker H.twist ⊔ LinearMap.range H.twist = ⊤ := by
    rw [h0, LinearMap.ker_zero, top_sup_eq]
  exact ⟨htop, fun ⟨I, hI_lt, hker, hrange⟩ ↦
    ne_of_lt hI_lt (Ideal.toSubmodule_injective (top_unique (htop ▸ sup_le hker hrange)))⟩

private lemma imag_b_eq {K : Type*} [CommRing K] (x : ↥(TauCeti.Octonion.imaginary K)) :
    x.1.b = -x.1.a := by
  have h := TauCeti.Octonion.mem_imaginary.mp x.2
  rw [TauCeti.Octonion.trace_apply] at h; exact eq_neg_of_add_eq_zero_right h

/-- The 7-dimensional quadratic Hom-Lie algebra on the imaginary split octonions
`TauCeti.Octonion.imaginary K`, with commutator bracket `[x, y] = x * y - y * x`, `T = 0`, and
trace metric `B(x, y) = trace (x * y)`. -/
def imagOctonionHomLie (K : Type*) [Field K] [CharZero K] :
    HomLie.QuadraticAlgebra K ↥(TauCeti.Octonion.imaginary K) :=
  let B : LinearMap.BilinForm K ↥(TauCeti.Octonion.imaginary K) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ TauCeti.Octonion.trace (x.1 * y.1)
          map_add' := fun _ _ ↦ by rw [AddMemClass.coe_add, mul_add, map_add]
          map_smul' := fun _ _ ↦ by
            simp [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [AddMemClass.coe_add, add_mul, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul] }
  have hsep : LinearMap.SeparatingLeft B := by
    rintro ⟨x, hx⟩ h0
    have hxba : x.b = -x.a := imag_b_eq ⟨x, hx⟩
    have ha : TauCeti.Octonion.trace (x * ⟨1, -1, 0, 0⟩) = 0 :=
      h0 ⟨⟨1, -1, 0, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    simp only [TauCeti.Octonion.trace_apply, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
      dotProduct_zero, add_zero, mul_one, mul_neg, hxba, neg_neg] at ha
    have ha0 : x.a = 0 :=
      (mul_eq_zero.mp (by linear_combination ha : (2 : K) * x.a = 0)).resolve_left two_ne_zero
    have hv : ∀ i : Fin 3, x.v i = 0 := fun i ↦ by
      simpa [B] using h0 ⟨⟨0, 0, 0, Pi.single i 1⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    have hw : ∀ i : Fin 3, x.w i = 0 := fun i ↦ by
      simpa [B] using h0 ⟨⟨0, 0, Pi.single i 1, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    exact Subtype.ext (TauCeti.Octonion.ext (by simp [ha0]) (by simp [hxba, ha0])
      (funext fun i ↦ by simp [hv i]) (funext fun i ↦ by simp [hw i]))
  { bracket :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ⟨x.1 * y.1 - y.1 * x.1, by
              rw [TauCeti.Octonion.mem_imaginary, map_sub, TauCeti.Octonion.trace_mul_comm,
                sub_self]⟩
            map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add, add_mul]; abel)
            map_smul' := fun _ _ ↦ Subtype.ext (by
              simp [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, smul_sub]) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by
          simp [LinearMap.add_apply, add_mul, mul_add]; abel)
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by
          simp [LinearMap.smul_apply, SetLike.val_smul, smul_mul_assoc, mul_smul_comm, smul_sub]) }
    twist := 0, bracket_self' := fun _ ↦ Subtype.ext (sub_self _)
    hom_jacobi' := fun _ _ _ ↦ by simp only [LinearMap.zero_apply, map_zero, add_zero]
    metric := B, metric_isSymm' := ⟨fun x y ↦ TauCeti.Octonion.trace_mul_comm x.1 y.1⟩
    metric_nondegenerate' := ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
      change TauCeti.Octonion.trace (y.1 * x.1) = 0
      rw [TauCeti.Octonion.trace_mul_comm]; exact hy x⟩
    metric_invariant' := fun x y z ↦ by
      change TauCeti.Octonion.trace ((x.1 * y.1 - y.1 * x.1) * z.1) =
        TauCeti.Octonion.trace (x.1 * (y.1 * z.1 - z.1 * y.1))
      simp only [sub_mul, mul_sub, map_sub]
      rw [TauCeti.Octonion.trace_mul_assoc x.1 y.1 z.1,
        TauCeti.Octonion.trace_mul_cycle y.1 x.1 z.1,
        ← TauCeti.Octonion.trace_mul_comm x.1 (z.1 * y.1)]
    twist_isSelfAdjoint' := fun _ _ ↦ by simp }

@[simp] theorem imagOctonionHomLie_bracket (K : Type*) [Field K] [CharZero K]
    (x y : ↥(TauCeti.Octonion.imaginary K)) :
    ((imagOctonionHomLie K).bracket x y : TauCeti.Octonion K) = x.1 * y.1 - y.1 * x.1 := by rfl

@[simp] theorem imagOctonionHomLie_twist (K : Type*) [Field K] [CharZero K] :
    (imagOctonionHomLie K).twist = 0 := by rfl

theorem imagOctonionHomLie_isCentroidTwist (K : Type*) [Field K] [CharZero K] :
    HomLie.IsCentroidTwist (imagOctonionHomLie K).toAlgebra where
  twist_bracket _ _ := by simp

theorem imagOctonionHomLie_twist_isNilpotent (K : Type*) [Field K] [CharZero K] :
    IsNilpotent (imagOctonionHomLie K).twist := ⟨1, by simp⟩

theorem imagOctonionHomLie_finrank (K : Type*) [Field K] :
    Module.finrank K ↥(TauCeti.Octonion.imaginary K) = 7 :=
  TauCeti.Octonion.finrank_imaginary K

theorem imagOctonionHomLie_not_isLieJacobi (K : Type*) [Field K] [CharZero K] :
    ¬ IsLieJacobi (imagOctonionHomLie K).toAlgebra := fun hJ ↦ by
  let h₀ : ↥(TauCeti.Octonion.imaginary K) :=
    ⟨⟨1, -1, 0, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
  let e₀ : ↥(TauCeti.Octonion.imaginary K) :=
    ⟨⟨0, 0, ![1, 0, 0], 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
  let e₁ : ↥(TauCeti.Octonion.imaginary K) :=
    ⟨⟨0, 0, ![0, 1, 0], 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
  have hcyc := congrArg (fun x : ↥(TauCeti.Octonion.imaginary K) ↦ x.1.w 2)
    ((isLieJacobi_iff.mp hJ) h₀ e₀ e₁)
  simp only [ZeroMemClass.coe_zero, TauCeti.Octonion.zero_w, Pi.zero_apply, Submodule.coe_add,
    TauCeti.Octonion.add_w, imagOctonionHomLie_bracket, TauCeti.Octonion.sub_w,
    TauCeti.Octonion.mul_w, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    mul_zero, sub_zero, zero_sub, h₀, e₀, e₁] at hcyc
  norm_num at hcyc

/-- Every Hom-Lie ideal of `imagOctonionHomLie K` is `⊥` or `⊤`. -/
theorem imagOctonionHomLie_ideal_eq_bot_or_top (K : Type*) [Field K] [CharZero K]
    (I : Ideal (imagOctonionHomLie K).toAlgebra) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have unsmul {c : K} (hc : c ≠ 0) {v w : ↥(TauCeti.Octonion.imaginary K)} (hw : w ∈ I)
        (heq : w = c • v) : v ∈ I := by
      rw [← one_smul K v, ← inv_mul_cancel₀ hc, mul_smul, ← heq]; exact I.smul_mem c⁻¹ hw
    let h₀ : ↥(TauCeti.Octonion.imaginary K) :=
      ⟨⟨1, -1, 0, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    let eV (i : Fin 3) : ↥(TauCeti.Octonion.imaginary K) :=
      ⟨⟨0, 0, Pi.single i 1, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    let eW (i : Fin 3) : ↥(TauCeti.Octonion.imaginary K) :=
      ⟨⟨0, 0, 0, Pi.single i 1⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    have mem_of_h0 (hh0 : h₀ ∈ I) : I = ⊤ := by
      have hv_all (i : Fin 3) : eV i ∈ I := unsmul two_ne_zero (I.bracket_mem_left (y := eV i) hh0)
        (Subtype.ext (TauCeti.Octonion.ext (by simp [h₀, eV]) (by simp [h₀, eV])
          (funext fun j ↦ by simp [h₀, eV]; ring) (by simp [h₀, eV])))
      have hw_all (i : Fin 3) : eW i ∈ I := unsmul (neg_ne_zero.mpr two_ne_zero)
        (I.bracket_mem_left (y := eW i) hh0) (Subtype.ext (TauCeti.Octonion.ext (by simp [h₀, eW])
          (by simp [h₀, eW]) (by simp [h₀, eW])
          (funext fun j ↦ by simp [h₀, eW, neg_smul, two_smul]; ring)))
      rw [eq_top_iff]; intro y _
      have hdecomp : y = y.1.a • h₀ + ∑ i : Fin 3, y.1.v i • eV i +
          ∑ i : Fin 3, y.1.w i • eW i := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        exact Subtype.ext (TauCeti.Octonion.ext (by simp [h₀, eV, eW])
          (by simp [h₀, eV, eW, imag_b_eq y])
          (funext fun j ↦ by fin_cases j <;> simp [h₀, eV, eW])
          (funext fun j ↦ by fin_cases j <;> simp [h₀, eV, eW]))
      rw [hdecomp]
      exact I.add_mem (I.add_mem (I.smul_mem _ hh0)
        (sum_mem fun i _ ↦ I.smul_mem _ (hv_all i))) (sum_mem fun i _ ↦ I.smul_mem _ (hw_all i))
    obtain ⟨x, hxI, hx0⟩ : ∃ x : ↥(TauCeti.Octonion.imaginary K), x ∈ I ∧ x ≠ 0 := by
      by_contra! hall; exact hbot (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
    have hbr1 : (imagOctonionHomLie K).bracket h₀ x =
        ⟨⟨0, 0, (2 : K) • x.1.v, (-2 : K) • x.1.w⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩ :=
      Subtype.ext (TauCeti.Octonion.ext (by simp [h₀]) (by simp [h₀])
        (funext fun j ↦ by simp [h₀, two_mul]) (funext fun j ↦ by simp [h₀, neg_smul]; ring))
    have hbr2 : (imagOctonionHomLie K).bracket h₀ ((imagOctonionHomLie K).bracket h₀ x) =
        ⟨⟨0, 0, (4 : K) • x.1.v, (4 : K) • x.1.w⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩ := by
      rw [hbr1]; exact Subtype.ext (TauCeti.Octonion.ext (by simp [h₀]) (by simp [h₀])
        (funext fun j ↦ by simp [h₀]; ring) (funext fun j ↦ by simp [h₀]; ring))
    let xv : ↥(TauCeti.Octonion.imaginary K) :=
      ⟨⟨0, 0, x.1.v, 0⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    let xw : ↥(TauCeti.Octonion.imaginary K) :=
      ⟨⟨0, 0, 0, x.1.w⟩, by simp [TauCeti.Octonion.mem_imaginary]⟩
    have h8v : (8 : K) • xv = (imagOctonionHomLie K).bracket h₀
        ((imagOctonionHomLie K).bracket h₀ x) + (2 : K) • (imagOctonionHomLie K).bracket h₀ x :=
      Subtype.ext (by
        rw [hbr2, hbr1]; refine TauCeti.Octonion.ext (by simp [xv]) (by simp [xv]) ?_ ?_ <;>
        exact funext fun j ↦ by simp [xv]; ring)
    have h8w : (8 : K) • xw = (imagOctonionHomLie K).bracket h₀
        ((imagOctonionHomLie K).bracket h₀ x) - (2 : K) • (imagOctonionHomLie K).bracket h₀ x :=
      Subtype.ext (by
        rw [hbr2, hbr1]; refine TauCeti.Octonion.ext (by simp [xw]) (by simp [xw]) ?_ ?_ <;>
        exact funext fun j ↦ by simp [xw]; ring)
    have hxvI : xv ∈ I := unsmul (by norm_num) (I.add_mem
      (I.bracket_mem_right (I.bracket_mem_right hxI)) (I.smul_mem _ (I.bracket_mem_right hxI)))
      h8v.symm
    have hxwI : xw ∈ I := unsmul (by norm_num) (I.sub_mem
      (I.bracket_mem_right (I.bracket_mem_right hxI)) (I.smul_mem _ (I.bracket_mem_right hxI)))
      h8w.symm
    have hxaI : x.1.a • h₀ ∈ I := by
      have heq : x - xv - xw = x.1.a • h₀ := Subtype.ext (TauCeti.Octonion.ext
        (by simp [h₀, xv, xw]) (by simp [h₀, xv, xw, imag_b_eq x])
        (by simp [h₀, xv, xw]) (by simp [h₀, xv, xw]))
      rw [← heq]; exact I.sub_mem (I.sub_mem hxI hxvI) hxwI
    apply mem_of_h0
    by_cases ha : x.1.a ≠ 0
    · exact unsmul ha hxaI rfl
    · push Not at ha
      by_cases hv : ∃ i : Fin 3, x.1.v i ≠ 0
      · obtain ⟨i, hvi⟩ := hv
        exact unsmul hvi (I.bracket_mem_left (y := eW i) hxvI) (Subtype.ext (TauCeti.Octonion.ext
          (by simp [xv, eW, h₀]) (by simp [xv, eW, h₀])
          (by simp [xv, eW, h₀]) (by simp [xv, eW, h₀])))
      · push Not at hv
        obtain ⟨i, hwi⟩ : ∃ i : Fin 3, x.1.w i ≠ 0 := by
          by_contra! hw0
          exact hx0 (Subtype.ext (TauCeti.Octonion.ext ha
            (by simp [imag_b_eq x, ha]) (funext hv) (funext hw0)))
        exact unsmul hwi (I.bracket_mem_right (x := eV i) hxwI) (Subtype.ext (TauCeti.Octonion.ext
          (by simp [eV, xw, h₀]) (by simp [eV, xw, h₀])
          (by simp [eV, xw, h₀]) (by simp [eV, xw, h₀])))

theorem imagOctonionHomLie_isIndecomposable (K : Type*) [Field K] [CharZero K] :
    IsIndecomposable (imagOctonionHomLie K) := by
  rw [isIndecomposable_def, isDecomposable_def]
  rintro ⟨I, hbot, htop, _⟩
  rcases imagOctonionHomLie_ideal_eq_bot_or_top K I with rfl | rfl
  · exact hbot rfl
  · exact htop rfl

/-- Case 1 counterexample (`main.tex:288-293, 301`): `Prop. \ref{ideal maximal}`(i) fails when
`T = 0`, even for a 7-dimensional indecomposable non-Lie quadratic Hom-Lie algebra. -/
theorem prop_ideal_maximal_i_counterexample_twist_zero (K : Type u) [Field K] [CharZero K] :
    ¬ (∀ (L : Type u) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
        (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → ¬ IsLieJacobi Q.toAlgebra →
        ∃ I : Ideal Q.toAlgebra, I < ⊤ ∧
          LinearMap.ker Q.twist ≤ I.toSubmodule ∧ LinearMap.range Q.twist ≤ I.toSubmodule) := by
  intro hall
  have : HomLie.IsCentroidTwist (imagOctonionHomLie K).toAlgebra :=
    imagOctonionHomLie_isCentroidTwist K
  exact (ker_sup_range_eq_top_of_twist_eq_zero (imagOctonionHomLie K).toAlgebra rfl).2
    (hall ↥(TauCeti.Octonion.imaginary K) (imagOctonionHomLie K)
      (imagOctonionHomLie_twist_isNilpotent K) (imagOctonionHomLie_not_isLieJacobi K))

/-- `imagOctonionHomLie K` is neither Hom-Lie isomorphic nor isometrically equivalent to any
`doubleExtAlgebra` with `Nontrivial S`. -/
theorem imagOctonionHomLie_not_doubleExt_of_nontrivial {K H S : Type*} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [LieRing S] [LieAlgebra K S]
    [Nontrivial S] (Qh : HomLie.QuadraticAlgebra K H) [HomLie.IsCentroidTwist Qh.toAlgebra]
    (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S) (ρ : S →ₗ[K] Module.End K H)
    (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S) (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
    (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric) (hμ_alt : ∀ x : S, μ x x = 0)
    (hA : ∀ x y : S, φ x y = φ y x) (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
    (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
    (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
    (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y)) (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
    (hE : ∀ (x y : S) (u : H),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
    (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0) (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
    (hF₃ : ∀ (x : S) (u : H), τ x u x = 0) (hG : ∀ x y z : S, μ x y z = μ y z x) :
    let D := doubleExtAlgebra Qh ϕ φ ρ τ μ hρ_skew hμ_alt hA hB₁ hB₂ hB₃
      hC hD hE hF₁ hF₂ hF₃ hG
    ¬ Nonempty (HomLie.Equiv (imagOctonionHomLie K).toAlgebra D.toAlgebra) ∧
      ¬ Nonempty (IsometricEquiv (imagOctonionHomLie K) D) := by
  intro D
  have notEquiv : ¬ Nonempty (HomLie.Equiv (imagOctonionHomLie K).toAlgebra D.toAlgebra) := by
    rintro ⟨e⟩
    let I_dual : Ideal D.toAlgebra :=
      { carrier := {p : S × H × Module.Dual K S | p.1 = 0 ∧ p.2.1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' := fun c {p} hp ↦ ⟨by simp [hp.1], by simp [hp.2]⟩
        twist_mem' := fun {p} hp ↦ by
          dsimp only [D]; rw [Set.mem_ofPred_eq, doubleExtAlgebra_twist, doubleExtTwist_apply]
          simp [hp.1, hp.2]
        bracket_mem_left' := fun {p q} hp ↦ by
          dsimp only [D]; rw [Set.mem_ofPred_eq, doubleExtAlgebra_bracket, doubleExtBracket_apply]
          simp [hp.1, hp.2] }
    let J : Ideal (imagOctonionHomLie K).toAlgebra :=
      { toSubmodule := I_dual.toSubmodule.comap e.toLinearEquiv.toLinearMap
        twist_mem' := fun {x} hx ↦ by
          change e ((imagOctonionHomLie K).twist x) ∈ I_dual; rw [e.map_twist]
          exact I_dual.twist_mem hx
        bracket_mem_left' := fun {x y} hx ↦ by
          change e ((imagOctonionHomLie K).bracket x y) ∈ I_dual; rw [e.map_bracket]
          exact I_dual.bracket_mem_left hx }
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨α, hαs⟩ : ∃ α : Module.Dual K S, α s ≠ 0 := by
      by_contra! h0; exact hs ((Module.forall_dual_apply_eq_zero_iff K s).mp h0)
    have hα0 : ((0, 0, α) : S × H × Module.Dual K S) ≠ 0 := fun heq ↦
      hαs (by simpa using congrArg (fun p : S × H × Module.Dual K S ↦ p.2.2 s) heq)
    rcases imagOctonionHomLie_ideal_eq_bot_or_top K J with hbot | htop
    · have hmem : e.symm (0, 0, α) ∈ J := by
        change e (e.symm (0, 0, α)) ∈ I_dual; rw [e.apply_symm_apply]; exact ⟨rfl, rfl⟩
      rw [hbot, Ideal.mem_bot] at hmem
      exact hα0 (EquivLike.injective e.symm (by rw [hmem, map_zero]))
    · have hmem : e.symm (s, 0, 0) ∈ J := htop ▸ Ideal.mem_top _
      change e (e.symm (s, 0, 0)) ∈ I_dual at hmem; rw [e.apply_symm_apply] at hmem; exact hs hmem.1
  exact ⟨notEquiv, fun ⟨e⟩ ↦ notEquiv ⟨e.toEquiv⟩⟩

private abbrev Sl₂ := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
private noncomputable def sl2Killing : LinearMap.BilinForm ℚ Sl₂ := killingForm ℚ Sl₂

private lemma sl2Killing_isSymm : sl2Killing.IsSymm := by
  unfold sl2Killing killingForm; exact ⟨LieModule.traceForm_comm ℚ Sl₂ Sl₂⟩

private lemma sl2Killing_inv (x y z : Sl₂) : sl2Killing ⁅x, y⁆ z = sl2Killing x ⁅y, z⁆ := by
  unfold sl2Killing killingForm; exact LieModule.traceForm_apply_lie_apply ℚ Sl₂ Sl₂ x y z

private lemma sl2Killing_nondegenerate : sl2Killing.Nondegenerate := by
  unfold sl2Killing
  have : LieAlgebra.IsSimple ℚ Sl₂ := LieAlgebra.isSimple_sl_fin_two
  have : LieAlgebra.IsSemisimple ℚ Sl₂ := inferInstance
  have : LieAlgebra.IsKilling ℚ Sl₂ := LieAlgebra.isKilling_of_isSemisimple ℚ Sl₂
  exact LieAlgebra.IsKilling.killingForm_nondegenerate ℚ Sl₂

private def qEps3Bracket :
    (Sl₂ × Sl₂ × Sl₂) →ₗ[ℚ] (Sl₂ × Sl₂ × Sl₂) →ₗ[ℚ] (Sl₂ × Sl₂ × Sl₂) where
  toFun p :=
    { toFun := fun q ↦ (⁅p.1, q.1⁆, ⁅p.1, q.2.1⁆ + ⁅p.2.1, q.1⁆,
        ⁅p.1, q.2.2⁆ + ⁅p.2.1, q.2.1⁆ + ⁅p.2.2, q.1⁆)
      map_add' := fun _ _ ↦ Prod.ext (lie_add _ _ _) (by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, lie_add] <;> abel)
      map_smul' := fun _ _ ↦ Prod.ext (lie_smul _ _ _) (by
        refine Prod.ext ?_ ?_ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, smul_add, RingHom.id_apply]) }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (add_lie _ _ _) (by
    refine Prod.ext ?_ ?_ <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, add_lie,
        LinearMap.add_apply] <;> abel)
  map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (smul_lie _ _ _) (by
    refine Prod.ext ?_ ?_ <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_lie,
        smul_add, LinearMap.smul_apply, RingHom.id_apply])

private lemma qEps3Bracket_apply (p q : Sl₂ × Sl₂ × Sl₂) :
    qEps3Bracket p q = (⁅p.1, q.1⁆, ⁅p.1, q.2.1⁆ + ⁅p.2.1, q.1⁆,
      ⁅p.1, q.2.2⁆ + ⁅p.2.1, q.2.1⁆ + ⁅p.2.2, q.1⁆) := rfl

private def qEps3Twist : (Sl₂ × Sl₂ × Sl₂) →ₗ[ℚ] (Sl₂ × Sl₂ × Sl₂) where
  toFun p := (0, p.1, p.2.1)
  map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
  map_smul' := fun c _ ↦ Prod.ext (smul_zero c).symm rfl

private lemma qEps3Twist_apply (p : Sl₂ × Sl₂ × Sl₂) : qEps3Twist p = (0, p.1, p.2.1) := rfl

private noncomputable def qEps3Metric : LinearMap.BilinForm ℚ (Sl₂ × Sl₂ × Sl₂) where
  toFun p :=
    { toFun := fun q ↦ sl2Killing p.1 q.2.2 + sl2Killing p.2.1 q.2.1 + sl2Killing p.2.2 q.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; ring
  map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, map_smul,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma qEps3Metric_apply (p q : Sl₂ × Sl₂ × Sl₂) :
    qEps3Metric p q = sl2Killing p.1 q.2.2 + sl2Killing p.2.1 q.2.1 + sl2Killing p.2.2 q.1 := rfl

private noncomputable def qEps3 : HomLie.QuadraticAlgebra ℚ (Sl₂ × Sl₂ × Sl₂) where
  bracket := qEps3Bracket
  twist := qEps3Twist
  bracket_self' := fun p ↦ by
    rw [qEps3Bracket_apply]; refine Prod.ext (lie_self p.1) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [← lie_skew p.1 p.2.1, neg_add_cancel]; rfl
    · rw [lie_self p.2.1, add_zero, ← lie_skew p.1 p.2.2, neg_add_cancel]; rfl
  hom_jacobi' := fun p₁ p₂ p₃ ↦ by
    simp only [qEps3Twist_apply, qEps3Bracket_apply, zero_lie, zero_add, lie_add, Prod.mk_add_mk]
    refine Prod.ext rfl (Prod.ext (lie_jacobi p₁.1 p₂.1 p₃.1) ?_)
    dsimp only
    have j1 := lie_jacobi p₁.2.1 p₂.1 p₃.1
    have j2 := lie_jacobi p₁.1 p₂.2.1 p₃.1
    have j3 := lie_jacobi p₁.1 p₂.1 p₃.2.1
    calc _ = (⁅p₁.2.1, ⁅p₂.1, p₃.1⁆⁆ + ⁅p₂.1, ⁅p₃.1, p₁.2.1⁆⁆ + ⁅p₃.1, ⁅p₁.2.1, p₂.1⁆⁆) +
          (⁅p₁.1, ⁅p₂.2.1, p₃.1⁆⁆ + ⁅p₂.2.1, ⁅p₃.1, p₁.1⁆⁆ + ⁅p₃.1, ⁅p₁.1, p₂.2.1⁆⁆) +
          (⁅p₁.1, ⁅p₂.1, p₃.2.1⁆⁆ + ⁅p₂.1, ⁅p₃.2.1, p₁.1⁆⁆ + ⁅p₃.2.1, ⁅p₁.1, p₂.1⁆⁆) := by abel
      _ = 0 := by rw [j1, j2, j3, add_zero, add_zero]
  metric := qEps3Metric
  metric_isSymm' := ⟨fun p q ↦ by
    rw [qEps3Metric_apply, qEps3Metric_apply, sl2Killing_isSymm.eq p.1 q.2.2,
      sl2Killing_isSymm.eq p.2.1 q.2.1, sl2Killing_isSymm.eq p.2.2 q.1]; ring⟩
  metric_nondegenerate' := by
    have hL : ∀ p : Sl₂ × Sl₂ × Sl₂, (∀ q : Sl₂ × Sl₂ × Sl₂, qEps3Metric p q = 0) → p = 0 := by
      rintro ⟨a, b, c⟩ h0
      refine Prod.ext (sl2Killing_nondegenerate.1 a fun z ↦ ?_) (Prod.ext
        (sl2Killing_nondegenerate.1 b fun z ↦ ?_) (sl2Killing_nondegenerate.1 c fun z ↦ ?_))
      · have hz := h0 (0, 0, z)
        simpa only [qEps3Metric_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] using hz
      · have hz := h0 (0, z, 0)
        simpa only [qEps3Metric_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] using hz
      · have hz := h0 (z, 0, 0)
        simpa only [qEps3Metric_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add] using hz
    refine ⟨hL, fun p hp ↦ hL p fun q ↦ ?_⟩
    have hq := hp q
    rw [qEps3Metric_apply, sl2Killing_isSymm.eq q.1 p.2.2, sl2Killing_isSymm.eq q.2.1 p.2.1,
      sl2Killing_isSymm.eq q.2.2 p.1] at hq
    rw [qEps3Metric_apply, ← hq]; ring
  metric_invariant' := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨a₃, b₃, c₃⟩ ↦ by
    simp only [qEps3Bracket_apply, qEps3Metric_apply, map_add, LinearMap.add_apply]
    rw [sl2Killing_inv a₁ a₂ c₃, sl2Killing_inv a₁ b₂ b₃, sl2Killing_inv b₁ a₂ b₃,
      sl2Killing_inv a₁ c₂ a₃, sl2Killing_inv b₁ b₂ a₃, sl2Killing_inv c₁ a₂ a₃]; ring
  twist_isSelfAdjoint' := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ↦ by
    simp only [qEps3Twist_apply, qEps3Metric_apply, map_zero, LinearMap.zero_apply, zero_add,
      add_zero]

private lemma qEps3_isCentroidTwist : HomLie.IsCentroidTwist qEps3.toAlgebra where
  twist_bracket := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ↦ by
    change qEps3Twist (qEps3Bracket _ _) = qEps3Bracket (qEps3Twist _) _
    simp only [qEps3Twist_apply, qEps3Bracket_apply, zero_lie, zero_add]

private lemma qEps3_twist_pow_three : qEps3Twist ^ 3 = 0 := LinearMap.ext fun p ↦ by
  simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, qEps3Twist_apply]; rfl

private abbrev Eps3Q6 := (Sl₂ × Sl₂ × Sl₂) × (ℚ × LieAlgebra.Diamond ℚ × Module.Dual ℚ ℚ)

private noncomputable def qProd : HomLie.QuadraticAlgebra ℚ Eps3Q6 := qEps3.prod (Q₆ ℚ)

private lemma qProd_twist (x : Eps3Q6) : qProd.twist x = (qEps3Twist x.1, (Q₆ ℚ).twist x.2) :=
  HomLie.QuadraticAlgebra.prod_twist_apply qEps3 (Q₆ ℚ) x.1 x.2

private lemma qProd_bracket (x y : Eps3Q6) :
    qProd.bracket x y = (qEps3Bracket x.1 y.1, (Q₆ ℚ).bracket x.2 y.2) :=
  HomLie.QuadraticAlgebra.prod_bracket_apply qEps3 (Q₆ ℚ) x.1 y.1 x.2 y.2

/-- Case 1 counterexample (`main.tex:344-346`): on `Q = sl₂[ε]/(ε³) × Q₆(ℚ)`, the ideal
`I = {((0, b, c), v)}` is maximal containing `Ker(T) ⊔ Im(T)` with simple quotient `sl₂(ℚ)`, yet
the complement `S₀ = {((a, a, 0), 0)}` fails `T ∘ Λ = 0`. -/
theorem lemma_T_y_Lambda_arbitrary_compl_counterexample :
    (∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (_ : FiniteDimensional ℚ L)
        (Q : HomLie.QuadraticAlgebra ℚ L) (_ : HomLie.IsCentroidTwist Q.toAlgebra)
        (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
        (S₀ : Submodule ℚ L) (hS₀ : IsCompl S₀ I.toSubmodule),
        IsNilpotent Q.twist ∧ Q.twist ≠ 0 ∧ ¬ IsLieJacobi Q.toAlgebra ∧
        LinearMap.range Q.twist ≤ I.toSubmodule ∧
        (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) ∧
        LieAlgebra.IsSimple ℚ (Ideal.QuotientLie I hker) ∧
        ∃ x y : ↥S₀, Q.twist (((S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm
          (Q.bracket x.1 y.1)).2 : L) ≠ 0) ∧
    (¬ ∀ (L : Type) [AddCommGroup L] [Module ℚ L] [FiniteDimensional ℚ L]
        (Q : HomLie.QuadraticAlgebra ℚ L) [HomLie.IsCentroidTwist Q.toAlgebra],
        IsNilpotent Q.twist → ¬ IsLieJacobi Q.toAlgebra →
        ∀ (I : Ideal Q.toAlgebra) (_ : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule),
          LinearMap.range Q.twist ≤ I.toSubmodule →
          (∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) →
          LieAlgebra.IsSimple ℚ (Ideal.QuotientLie I hker) →
          ∀ (S₀ : Submodule ℚ L) (hS₀ : IsCompl S₀ I.toSubmodule) (x y : ↥S₀),
            Q.twist (((S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm
              (Q.bracket x.1 y.1)).2 : L) = 0) := by
  have : FiniteDimensional ℚ Sl₂ :=
    Module.Finite.of_basis (PaperLib.LieAlgebra.SpecialLinear.slBasis (R := ℚ) (0 : Fin 2))
  have : FiniteDimensional ℚ (LieAlgebra.Diamond ℚ) := diamond_finiteDimensional ℚ
  have : FiniteDimensional ℚ Eps3Q6 := inferInstance
  have : HomLie.IsCentroidTwist qEps3.toAlgebra := qEps3_isCentroidTwist
  have : HomLie.IsCentroidTwist (Q₆ ℚ).toAlgebra := q6_isCentroidTwist ℚ
  have hCent : HomLie.IsCentroidTwist qProd.toAlgebra := by unfold qProd; exact inferInstance
  have hNil : IsNilpotent qProd.twist := ⟨3, LinearMap.ext fun ⟨p, q⟩ ↦ by
    have hp := LinearMap.congr_fun qEps3_twist_pow_three p
    have hq := LinearMap.congr_fun (q6_twist_pow_two ℚ) q
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, LinearMap.zero_apply] at hp hq ⊢
    rw [qProd_twist, qProd_twist, qProd_twist, hp, hq, map_zero]; exact Prod.mk_zero_zero⟩
  have hTne : qProd.twist ≠ 0 := fun h0 ↦ q6_twist_ne_zero ℚ (LinearMap.ext fun q ↦ by
    have h0q := congrArg Prod.snd (LinearMap.congr_fun h0 (0, q))
    rw [LinearMap.zero_apply, qProd_twist] at h0q; rwa [Prod.snd_zero] at h0q)
  have hNotJ : ¬ IsLieJacobi qProd.toAlgebra := fun hJ ↦ q6_not_isLieJacobi ℚ (isLieJacobi_iff.mpr
    fun x y z ↦ by
      simpa only [qProd_bracket, Prod.snd_add, Prod.snd_zero] using
        congrArg Prod.snd ((isLieJacobi_iff.mp hJ) (0, x) (0, y) (0, z)))
  let e : Sl₂ := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ)
  let f : Sl₂ := LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ)
  have hef_ne : ⁅e, f⁆ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun x : Sl₂ ↦ x.val 0 0) h0
    rw [LieAlgebra.SpecialLinear.sl_bracket] at hval
    have hcomp : (e.val * f.val - f.val * e.val) 0 0 = 1 := by simp [e, f, Matrix.sub_apply]
    exact one_ne_zero (hcomp ▸ hval)
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun x : Sl₂ ↦ x.val 0 1) h0; simp [e] at hval
  let I : Ideal qProd.toAlgebra :=
    { carrier := {q : Eps3Q6 | q.1.1 = 0}, zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.1.1 + b.1.1 = 0; rw [Set.mem_ofPred_eq] at ha hb; rw [ha, hb, add_zero]
      smul_mem' := fun c {q} hq ↦ by
        change c • q.1.1 = 0; rw [Set.mem_ofPred_eq] at hq; rw [hq, smul_zero]
      twist_mem' := fun {q} _ ↦ by
        change (qProd.twist q).1.1 = 0; rw [qProd_twist, qEps3Twist_apply]
      bracket_mem_left' := fun {q r} hq ↦ by
        change (qProd.bracket q r).1.1 = 0
        rw [qProd_bracket, qEps3Bracket_apply, show q.1.1 = 0 from hq, zero_lie] }
  have hI_lt : I < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    he_ne (by change (((e, 0, 0), 0) : Eps3Q6) ∈ I; rw [htop]; exact Ideal.mem_top _)
  have hker : LinearMap.ker qProd.twist ≤ I.toSubmodule := fun ⟨p, v⟩ hq ↦ by
    rw [LinearMap.mem_ker, qProd_twist, qEps3Twist_apply] at hq
    exact congrArg (fun x : Eps3Q6 ↦ x.1.2.1) hq
  have hrange : LinearMap.range qProd.twist ≤ I.toSubmodule := by
    rintro _ ⟨q, rfl⟩; change (qProd.twist q).1.1 = 0; rw [qProd_twist, qEps3Twist_apply]
  have hI_max : ∀ J : Ideal qProd.toAlgebra, I ≤ J → J = I ∨ J = ⊤ := fun J hIJ ↦ by
    let J_sl : LieIdeal ℚ Sl₂ :=
      { carrier := {a : Sl₂ | ((a, 0, 0), 0) ∈ J}, zero_mem' := J.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          have heq : (((a + b, 0, 0), 0) : Eps3Q6) = ((a, 0, 0), 0) + ((b, 0, 0), 0) := by
            simp only [Prod.mk_add_mk, add_zero]
          change ((a + b, 0, 0), 0) ∈ J.toSubmodule; rw [heq]; exact J.add_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          have heq : (((c • a, 0, 0), 0) : Eps3Q6) = c • ((a, 0, 0), 0) := by
            ext : 4 <;> simp
          change ((c • a, 0, 0), 0) ∈ J.toSubmodule; rw [heq]; exact J.smul_mem c ha
        lie_mem := fun {x a} ha ↦ by
          have hbr : qProd.bracket ((x, 0, 0), 0) ((a, 0, 0), 0) = ((⁅x, a⁆, 0, 0), 0) := by
            rw [qProd_bracket, qEps3Bracket_apply, (Q₆ ℚ).bracket_self 0]
            simp only [lie_zero, zero_lie, add_zero]
          change ((⁅x, a⁆, 0, 0), 0) ∈ J.toSubmodule; rw [← hbr]; exact J.bracket_mem_right ha }
    rcases LieAlgebra.isSimple_sl_fin_two.eq_bot_or_eq_top J_sl with hbot | htop
    · left; refine le_antisymm (fun ⟨⟨q1, q2, q3⟩, q4⟩ hq ↦ ?_) hIJ
      have hhead : (((q1, 0, 0), 0) : Eps3Q6) = ((q1, q2, q3), q4) - ((0, q2, q3), q4) := by
        simp only [Prod.mk_sub_mk, sub_zero, sub_self]; rfl
      have hmem : q1 ∈ J_sl := by
        change ((q1, 0, 0), 0) ∈ J.toSubmodule; rw [hhead]
        exact J.sub_mem hq (hIJ (rfl : ((0, q2, q3), q4) ∈ I))
      rwa [hbot, LieSubmodule.mem_bot] at hmem
    · right; refine eq_top_iff.mpr fun ⟨⟨q1, q2, q3⟩, q4⟩ _ ↦ ?_
      have hsum : ((q1, q2, q3), q4) = (((q1, 0, 0), 0) : Eps3Q6) + ((0, q2, q3), q4) := by
        simp only [Prod.mk_add_mk, add_zero, zero_add]
      have hmem : (((q1, 0, 0), 0) : Eps3Q6) ∈ J := by
        change q1 ∈ J_sl; rw [htop]; exact LieSubmodule.mem_top _
      rw [hsum]; exact J.add_mem hmem (hIJ (rfl : ((0, q2, q3), q4) ∈ I))
  have hSimp : LieAlgebra.IsSimple ℚ (Ideal.QuotientLie I hker) := by
    obtain ⟨_, hmin⟩ := quotient_ideal_dichotomy hI_lt hker hrange hI_max
    rcases isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top hmin with hS | ⟨hAb, _⟩
    · exact hS
    · exfalso
      have h0 : ⁅Ideal.quotientLieMk I hker ((e, 0, 0), 0),
          Ideal.quotientLieMk I hker ((f, 0, 0), 0)⁆ = 0 := hAb.trivial _ _
      rw [Ideal.quotientLieMk_bracket, Ideal.quotientLieMk_eq_zero] at h0
      have hbr : (qProd.bracket ((e, 0, 0), 0) ((f, 0, 0), 0)).1.1 = ⁅e, f⁆ := by
        rw [qProd_bracket, qEps3Bracket_apply]
      exact hef_ne (hbr ▸ h0)
  let ι : Sl₂ →ₗ[ℚ] Eps3Q6 :=
    { toFun := fun a ↦ ((a, a, 0), 0)
      map_add' := fun _ _ ↦ by simp only [Prod.mk_add_mk, add_zero]
      map_smul' := fun _ _ ↦ by ext : 4 <;> simp }
  let S₀ : Submodule ℚ Eps3Q6 := LinearMap.range ι
  have hS₀ : IsCompl S₀ I.toSubmodule :=
    ⟨disjoint_iff_inf_le.mpr (by
      rintro q ⟨⟨a, rfl⟩, hqI⟩; exact (Submodule.mem_bot ℚ).mpr (by rw [show a = 0 from hqI]; rfl)),
     codisjoint_iff_le_sup.mpr (top_le_iff.mpr (eq_top_iff.mpr fun q _ ↦ Submodule.mem_sup.mpr
       ⟨ι q.1.1, ⟨q.1.1, rfl⟩, ((0, q.1.2.1 - q.1.1, q.1.2.2), q.2), rfl,
         Prod.ext (Prod.ext (add_zero _) (Prod.ext (add_sub_cancel _ _) (zero_add _)))
           (zero_add _)⟩))⟩
  let x : ↥S₀ := ⟨((e, e, 0), 0), ⟨e, rfl⟩⟩; let y : ↥S₀ := ⟨((f, f, 0), 0), ⟨f, rfl⟩⟩
  have hbr_xy : qProd.bracket x.1 y.1 = ι ⁅e, f⁆ + ((0, ⁅e, f⁆, ⁅e, f⁆), 0) := by
    dsimp only [x, y]; rw [qProd_bracket, qEps3Bracket_apply, (Q₆ ℚ).bracket_self 0]
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, lie_zero, zero_lie, add_zero, zero_add,
      Prod.mk_add_mk]
  have hlam : (((S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm
      (qProd.bracket x.1 y.1)).2 : Eps3Q6) = ((0, ⁅e, f⁆, ⁅e, f⁆), 0) := by
    have heq : (S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm (qProd.bracket x.1 y.1) =
        (⟨ι ⁅e, f⁆, ⟨⁅e, f⁆, rfl⟩⟩, ⟨((0, ⁅e, f⁆, ⁅e, f⁆), 0), rfl⟩) :=
      (S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm_apply_eq.mpr
        (by rw [Submodule.coe_prodEquivOfIsCompl']; exact hbr_xy)
    exact congrArg (fun p : ↥S₀ × ↥I.toSubmodule ↦ (p.2 : Eps3Q6)) heq
  have hTlam : qProd.twist (((S₀.prodEquivOfIsCompl I.toSubmodule hS₀).symm
      (qProd.bracket x.1 y.1)).2 : Eps3Q6) ≠ 0 := by
    rw [hlam, qProd_twist, qEps3Twist_apply]; exact fun h0 ↦ hef_ne (congrArg (·.1.2.2) h0)
  exact ⟨⟨Eps3Q6, inferInstance, inferInstance, inferInstance, qProd, hCent, I, hI_lt, hker,
    S₀, hS₀, hNil, hTne, hNotJ, hrange, hI_max, hSimp, x, y, hTlam⟩,
    fun hall ↦
      hTlam (hall Eps3Q6 qProd hNil hNotJ I hI_lt hker hrange hI_max hSimp S₀ hS₀ x y)⟩

end Case1Errata

end Papers.arxiv_2409_04546
