module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod A. Afanasev, "On axial algebras
   with $3$ eigenvalues", arXiv:2410.02034, https://arxiv.org/abs/2410.02034, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.06.008.. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02034.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Two-Dimensional Converse Models for Proposition 4 (`arXiv:2410.02034`)

Formalization of the converse models for Proposition 4 from Section 2 of
Vsevolod A. Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`), over
arbitrary fields `K`:
- `TwoDimAlphaAlg K α β` and its basis axes `axisA`, `axisB`, automorphism `swapEquiv`,
  and standard basis `stdBasis`.
- Public decomposition and eigenspace lemmas (`isPrimitiveAxis_of_twoDim_decomp`,
  `TwoDimAlphaAlg.axisA_eigenspaces`, `TwoDimAlphaAlg.isPrimitiveAxis_axisA`,
  `TwoDimAlphaAlg.isPrimitiveAxis_axisB`, `TwoDimAlphaAlg.isPrimitiveAxialAlgebra`,
  `TwoDimAlphaAlg.twoDimAlphaAlg_starCondition_iff`).
- `prop_4_converse_alpha`, `TwoDimBetaAlg`, and `prop_4_converse_beta`.
-/

public section

namespace Papers.arxiv_2410_02034

open AxialAlgebra

section TwoDimModelsSection

private lemma isScalarTower_comm' {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsScalarTower K A A :=
  ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

/-- Any nonzero idempotent `a` in a commutative nonassociative $K$-algebra whose eigenspace
decomposition has $A_1(a) = K a$, $A_\eta(a) = K v$, $A_\theta(a) = \bot$, and
$v^2 \in A_{\eta \star \eta}(a)$ is a primitive `F`-axis. -/
theorem isPrimitiveAxis_of_twoDim_decomp {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] {F : FusionLaw K}
    (hF1 : (1 : K) ∈ F.carrier) {a v : A} (ha0 : a ≠ 0) (haa : a * a = a) {η θ : K}
    (he1 : eigenspace K a 1 = K ∙ a) (heη : eigenspace K a η = K ∙ v)
    (heθ : eigenspace K a θ = ⊥) (hsum : eigenspaceSum K a F.carrier = ⊤)
    (h11 : (1 : K) ∈ F.star 1 1) (h1η : η ∈ F.star 1 η) (hη1 : η ∈ F.star η 1)
    (hvv : v * v ∈ eigenspaceSum K a (F.star η η))
    (hsupp : ∀ μ ∈ F.carrier, μ = 1 ∨ μ = η ∨ μ = θ) : IsPrimitiveAxis F a := by
  let _ : IsScalarTower K A A := isScalarTower_comm'
  have ha1 : a ∈ eigenspace K a 1 := by rw [mem_eigenspace_iff, haa, one_smul]
  refine isPrimitiveAxis_iff.mpr ⟨hF1, ha0, haa, he1, hsum, fun μ hμ ν hν x hx y hy ↦ ?_⟩
  rcases hsupp μ hμ with rfl | rfl | rfl <;> rcases hsupp ν hν with rfl | rfl | rfl
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (he1 ▸ hx)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (he1 ▸ hy)
    rw [smul_mul_assoc, mul_smul_comm, haa, smul_smul]
    exact mem_eigenspaceSum_of_mem K h11 (Submodule.smul_mem _ _ ha1)
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (he1 ▸ hx)
    rw [smul_mul_assoc, (mem_eigenspace_iff K).mp hy, smul_smul]
    exact mem_eigenspaceSum_of_mem K h1η (Submodule.smul_mem _ _ hy)
  · rw [heθ, Submodule.mem_bot] at hy; subst hy; simp
  · obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (he1 ▸ hy)
    rw [mul_comm, smul_mul_assoc, (mem_eigenspace_iff K).mp hx, smul_smul]
    exact mem_eigenspaceSum_of_mem K hη1 (Submodule.smul_mem _ _ hx)
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (heη ▸ hx)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (heη ▸ hy)
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ r (Submodule.smul_mem _ s hvv)
  all_goals first
    | (rw [heθ, Submodule.mem_bot] at hy; subst hy; simp)
    | (rw [heθ, Submodule.mem_bot] at hx; subst hx; simp)

/-- Explicit $2$-dimensional commutative nonassociative $K$-algebra with basis `axisA = (1, 0)`,
`axisB = (0, 1)` satisfying $a^2 = a$, $b^2 = b$, and $ab = \alpha(a + b)$. -/
@[ext]
structure TwoDimAlphaAlg (K : Type*) (α β : K) where
  /-- Coordinate along the first basis axis `axisA = (1, 0)`. -/
  c0 : K
  /-- Coordinate along the second basis axis `axisB = (0, 1)`. -/
  c1 : K

namespace TwoDimAlphaAlg

section Ops
variable {K : Type*} {α β : K}

/-- Coordinate map sending `⟨c0, c1⟩` to `![c0, c1] : Fin 2 → K`. -/
def toFin2 (x : TwoDimAlphaAlg K α β) : Fin 2 → K := ![x.c0, x.c1]

/-- Coordinate map `TwoDimAlphaAlg.toFin2` is injective. -/
theorem toFin2_injective : Function.Injective (toFin2 (K := K) (α := α) (β := β)) :=
  fun _ _ h ↦ TwoDimAlphaAlg.ext (congrFun h 0) (congrFun h 1)

instance instSMul {S : Type*} [SMul S K] : SMul S (TwoDimAlphaAlg K α β) :=
  ⟨fun s x ↦ ⟨s • x.c0, s • x.c1⟩⟩
@[simp] theorem smul_c0 {S : Type*} [SMul S K] (s : S) (x : TwoDimAlphaAlg K α β) :
    (s • x).c0 = s • x.c0 := rfl
@[simp] theorem smul_c1 {S : Type*} [SMul S K] (s : S) (x : TwoDimAlphaAlg K α β) :
    (s • x).c1 = s • x.c1 := rfl

variable [CommRing K]

instance instZero : Zero (TwoDimAlphaAlg K α β) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (TwoDimAlphaAlg K α β) := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance instNeg : Neg (TwoDimAlphaAlg K α β) := ⟨fun x ↦ ⟨-x.c0, -x.c1⟩⟩
instance instSub : Sub (TwoDimAlphaAlg K α β) := ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance instMul : Mul (TwoDimAlphaAlg K α β) :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0 + α * (x.c0 * y.c1 + x.c1 * y.c0),
    x.c1 * y.c1 + α * (x.c0 * y.c1 + x.c1 * y.c0)⟩⟩

@[simp] theorem zero_c0 : (0 : TwoDimAlphaAlg K α β).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : TwoDimAlphaAlg K α β).c1 = 0 := rfl
@[simp] theorem add_c0 (x y : TwoDimAlphaAlg K α β) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : TwoDimAlphaAlg K α β) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem neg_c0 (x : TwoDimAlphaAlg K α β) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : TwoDimAlphaAlg K α β) : (-x).c1 = -x.c1 := rfl
@[simp] theorem sub_c0 (x y : TwoDimAlphaAlg K α β) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : TwoDimAlphaAlg K α β) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem mul_c0 (x y : TwoDimAlphaAlg K α β) :
    (x * y).c0 = x.c0 * y.c0 + α * (x.c0 * y.c1 + x.c1 * y.c0) := rfl
@[simp] theorem mul_c1 (x y : TwoDimAlphaAlg K α β) :
    (x * y).c1 = x.c1 * y.c1 + α * (x.c0 * y.c1 + x.c1 * y.c0) := rfl

instance instAddCommGroup : AddCommGroup (TwoDimAlphaAlg K α β) :=
  toFin2_injective.addCommGroup toFin2 (by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl) (fun _ ↦ by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl) (fun _ _ ↦ by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl)

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (TwoDimAlphaAlg K α β) where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

instance instModule : Module K (TwoDimAlphaAlg K α β) :=
  Function.Injective.module K ⟨⟨toFin2, by ext i; fin_cases i <;> rfl⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩ toFin2_injective
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl)

instance instSMulCommClass : SMulCommClass K (TwoDimAlphaAlg K α β) (TwoDimAlphaAlg K α β) where
  smul_comm _ _ _ := by ext <;> simp <;> ring

instance instIsScalarTower : IsScalarTower K (TwoDimAlphaAlg K α β) (TwoDimAlphaAlg K α β) where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

/-- First generating axis `axisA = ⟨1, 0⟩` of `TwoDimAlphaAlg K α β`. -/
def axisA : TwoDimAlphaAlg K α β := ⟨1, 0⟩
/-- Second generating axis `axisB = ⟨0, 1⟩` of `TwoDimAlphaAlg K α β`. -/
def axisB : TwoDimAlphaAlg K α β := ⟨0, 1⟩

@[simp] theorem axisA_c0 : (axisA : TwoDimAlphaAlg K α β).c0 = 1 := by rw [axisA]
@[simp] theorem axisA_c1 : (axisA : TwoDimAlphaAlg K α β).c1 = 0 := by rw [axisA]
@[simp] theorem axisB_c0 : (axisB : TwoDimAlphaAlg K α β).c0 = 0 := by rw [axisB]
@[simp] theorem axisB_c1 : (axisB : TwoDimAlphaAlg K α β).c1 = 1 := by rw [axisB]
@[simp] theorem axisA_mul_axisA : (axisA : TwoDimAlphaAlg K α β) * axisA = axisA := by
  ext <;> simp
@[simp] theorem axisB_mul_axisB : (axisB : TwoDimAlphaAlg K α β) * axisB = axisB := by
  ext <;> simp
theorem axisA_mul_axisB :
    (axisA : TwoDimAlphaAlg K α β) * axisB = α • (axisA + axisB) := by ext <;> simp

/-- Coordinate swap automorphism `⟨x₀, x₁⟩ ↦ ⟨x₁, x₀⟩` of `TwoDimAlphaAlg K α β`. -/
def swapEquiv : TwoDimAlphaAlg K α β ≃ₗ[K] TwoDimAlphaAlg K α β where
  toFun x := ⟨x.c1, x.c0⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun x := ⟨x.c1, x.c0⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

theorem swapEquiv_mul (x y : TwoDimAlphaAlg K α β) :
    swapEquiv (x * y) = swapEquiv x * swapEquiv y := by ext <;> simp [swapEquiv] <;> ring

@[simp] theorem swapEquiv_axisA : swapEquiv (axisA : TwoDimAlphaAlg K α β) = axisB := by
  ext <;> simp [swapEquiv]

/-- Standard ordered basis `(axisA, axisB)` of `TwoDimAlphaAlg K α β`. -/
noncomputable def stdBasis : Module.Basis (Fin 2) K (TwoDimAlphaAlg K α β) :=
  Module.Basis.ofEquivFun
    { toFun := toFin2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun f ↦ ⟨f 0, f 1⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

end Ops

section AxialTheory
variable {K : Type*} [Field K] {α β : K}

/-- `TwoDimAlphaAlg K α β` has dimension $2$ over `K`. -/
theorem finrank_eq_two : Module.finrank K (TwoDimAlphaAlg K α β) = 2 := by
  simpa using Module.finrank_eq_card_basis (stdBasis (K := K) (α := α) (β := β))

/-- Eigenspace decomposition of `axisA` in `TwoDimAlphaAlg K α β`: $A_1(a) = K a$,
$A_\alpha(a) = K \langle \alpha, \alpha - 1 \rangle$, and $A_\beta(a) = \bot$. -/
theorem axisA_eigenspaces (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    let v : TwoDimAlphaAlg K α β := ⟨α, α - 1⟩
    eigenspace K (axisA : TwoDimAlphaAlg K α β) 1 = K ∙ axisA ∧
      eigenspace K (axisA : TwoDimAlphaAlg K α β) α = K ∙ v ∧
      eigenspace K (axisA : TwoDimAlphaAlg K α β) β = ⊥ ∧
      v ∈ eigenspace K (axisA : TwoDimAlphaAlg K α β) α := by
  set v : TwoDimAlphaAlg K α β := ⟨α, α - 1⟩
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hv_mem : v ∈ eigenspace K (axisA : TwoDimAlphaAlg K α β) α := by
    rw [mem_eigenspace_iff]; ext <;> simp [v]; ring
  have hdecomp : ∀ x : TwoDimAlphaAlg K α β,
      x = (x.c0 - α * (α - 1)⁻¹ * x.c1) • axisA + ((α - 1)⁻¹ * x.c1) • v := fun x ↦ by
    ext <;> simp [v]
    · field_simp; ring
    · field_simp
  have hall : ∀ (μ : K) {x : TwoDimAlphaAlg K α β},
      x ∈ eigenspace K (axisA : TwoDimAlphaAlg K α β) μ →
      (μ = 1 → x ∈ K ∙ axisA) ∧ (μ = α → x ∈ K ∙ v) ∧ (μ = β → x = 0) := fun μ x hx ↦ by
    set r := x.c0 - α * (α - 1)⁻¹ * x.c1; set s := (α - 1)⁻¹ * x.c1
    have hx_eq : x = r • axisA + s • v := hdecomp x
    have hmul := (mem_eigenspace_iff K).mp hx
    have hmul_lhs : (axisA : TwoDimAlphaAlg K α β) * x = r • axisA + (α * s) • v := by
      nth_rw 1 [hx_eq]
      rw [mul_add, mul_smul_comm, axisA_mul_axisA, mul_smul_comm,
        (mem_eigenspace_iff K).mp hv_mem, smul_smul, mul_comm s α]
    have heq : (r - μ * r) • axisA + (α * s - μ * s) • v = 0 := by
      have hmul' : (axisA : TwoDimAlphaAlg K α β) * x = (μ * r) • axisA + (μ * s) • v := by
        rw [hmul]
        conv_lhs => rw [hx_eq]
        rw [smul_add, smul_smul, smul_smul]
      have hdiff : ((axisA : TwoDimAlphaAlg K α β) * x) -
          ((axisA : TwoDimAlphaAlg K α β) * x) = 0 := sub_self _
      conv_lhs at hdiff =>
        arg 1; rw [hmul_lhs]
      conv_lhs at hdiff =>
        arg 2; rw [hmul']
      rw [← hdiff]; module
    have hc1 := congrArg c1 heq; have hc0 := congrArg c0 heq
    simp only [add_c1, add_c0, smul_c1, smul_c0, axisA_c1, axisA_c0, v, smul_eq_mul, mul_zero,
      zero_add, mul_one, zero_c1, zero_c0] at hc1 hc0
    have hs_eq : (α - μ) * s = 0 := by
      have hc1' : (α - μ) * s * (α - 1) = 0 := by linear_combination hc1
      exact (mul_eq_zero.mp hc1').resolve_right hαm1
    have hr_eq : (1 - μ) * r = 0 := by
      have hs' : (α * s - μ * s) * α = 0 := by
        have h : (α * s - μ * s) * α = (α - μ) * s * α := by ring
        rw [h, hs_eq, zero_mul]
      linear_combination hc0 - hs'
    refine ⟨fun h1 ↦ ?_, fun hα ↦ ?_, fun hβ ↦ ?_⟩
    · subst h1; have hs0 := (mul_eq_zero.mp hs_eq).resolve_left (sub_ne_zero.mpr hα1)
      rw [hx_eq, hs0, zero_smul, add_zero]; exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
    · subst hα; have hr0 := (mul_eq_zero.mp hr_eq).resolve_left (sub_ne_zero.mpr hα1.symm)
      rw [hx_eq, hr0, zero_smul, zero_add]; exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
    · subst hβ; have hr0 := (mul_eq_zero.mp hr_eq).resolve_left (sub_ne_zero.mpr hβ1.symm)
      have hs0 := (mul_eq_zero.mp hs_eq).resolve_left (sub_ne_zero.mpr hαβ)
      rw [hx_eq, hr0, hs0, zero_smul, zero_smul, add_zero]
  refine ⟨le_antisymm (fun _ hx ↦ (hall 1 hx).1 rfl) ?_,
    le_antisymm (fun _ hx ↦ (hall α hx).2.1 rfl) ?_,
    eq_bot_iff.mpr (fun _ hx ↦ (hall β hx).2.2 rfl), hv_mem⟩
  · rintro _ hx; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.smul_mem _ r (by rw [mem_eigenspace_iff, axisA_mul_axisA, one_smul])
  · rintro _ hx; obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.smul_mem _ s hv_mem

private lemma eigenspaceSum_one_alpha_eq_top
    {v : TwoDimAlphaAlg K α β} (hv_mem : v ∈ eigenspace K (axisA : TwoDimAlphaAlg K α β) α)
    (hdecomp : ∀ x : TwoDimAlphaAlg K α β, ∃ r s : K, x = r • axisA + s • v) :
    eigenspace K (axisA : TwoDimAlphaAlg K α β) 1 ⊔
      eigenspace K (axisA : TwoDimAlphaAlg K α β) α = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨r, s, rfl⟩ := hdecomp x
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (by rw [mem_eigenspace_iff, axisA_mul_axisA, one_smul]))
    (Submodule.smul_mem _ _ hv_mem)

/-- `axisA` is a primitive $\mathcal{J}(\alpha, \beta)$-axis in `TwoDimAlphaAlg K α β`. -/
theorem isPrimitiveAxis_axisA (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      (axisA : TwoDimAlphaAlg K α β) := by
  obtain ⟨he1, heα, heβ, hv_mem⟩ := axisA_eigenspaces (K := K) hα1 hβ1 hαβ
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h1α := eigenspaceSum_one_alpha_eq_top (K := K) (α := α) (β := β) hv_mem fun x ↦
    ⟨x.c0 - α * (α - 1)⁻¹ * x.c1, (α - 1)⁻¹ * x.c1, by
      ext <;> simp only [add_c0, add_c1, smul_c0, smul_c1, axisA_c0, axisA_c1, smul_eq_mul,
        mul_one, mul_zero]
      · ring
      · rw [zero_add, mul_right_comm, inv_mul_cancel₀ hαm1, one_mul]⟩
  have hsum_top : eigenspaceSum K (axisA : TwoDimAlphaAlg K α β)
      (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.carrier = ⊤ := by
    rw [threeEigenFusionLaw_carrier, eigenspaceSum_insert, eigenspaceSum_insert,
      eigenspaceSum_singleton, heβ, sup_bot_eq, h1α]
  refine isPrimitiveAxis_of_twoDim_decomp (by simp) (fun h ↦ one_ne_zero (congrArg c0 h))
    axisA_mul_axisA he1 heα heβ hsum_top (by simp) (by simp) (by simp) ?_
    (fun μ hμ ↦ by simpa [threeEigenFusionLaw_carrier] using hμ)
  rw [threeEigenFusionLaw_star_alpha_alpha, eigenspaceSum_insert, eigenspaceSum_singleton, h1α]
  exact Submodule.mem_top

/-- `axisB` is a primitive $\mathcal{J}(\alpha, \beta)$-axis in `TwoDimAlphaAlg K α β`. -/
theorem isPrimitiveAxis_axisB (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      (axisB : TwoDimAlphaAlg K α β) :=
  swapEquiv_axisA (K := K) (α := α) (β := β) ▸
    (isPrimitiveAxis_axisA hα1 hβ1 hαβ).map_equiv swapEquiv swapEquiv_mul

private lemma isPrimitiveAxialAlgebra_of_axes {F : FusionLaw K}
    (ha : IsPrimitiveAxis F (axisA : TwoDimAlphaAlg K α β))
    (hb : IsPrimitiveAxis F (axisB : TwoDimAlphaAlg K α β)) :
    IsPrimitiveAxialAlgebra K F ({axisA, axisB} : Set (TwoDimAlphaAlg K α β)) := by
  let _ : IsScalarTower K (TwoDimAlphaAlg K α β) (TwoDimAlphaAlg K α β) := isScalarTower_comm'
  refine isPrimitiveAxialAlgebra_iff.mpr ⟨?_, NonUnitalAlgebra.eq_top_iff.mpr fun x ↦ ?_⟩
  · rintro c (rfl | rfl) <;> assumption
  · have hx : x = x.c0 • axisA + x.c1 • axisB := by ext <;> simp
    rw [hx]; exact add_mem
      (SMulMemClass.smul_mem x.c0 (NonUnitalAlgebra.subset_adjoin K (by simp)))
      (SMulMemClass.smul_mem x.c1 (NonUnitalAlgebra.subset_adjoin K (by simp)))

/-- `TwoDimAlphaAlg K α β` is a primitive $\mathcal{J}(\alpha, \beta)$-axial algebra generated
by `{axisA, axisB}`. -/
theorem isPrimitiveAxialAlgebra (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({axisA, axisB} : Set (TwoDimAlphaAlg K α β)) :=
  isPrimitiveAxialAlgebra_of_axes (isPrimitiveAxis_axisA hα1 hβ1 hαβ)
    (isPrimitiveAxis_axisB hα1 hβ1 hαβ)

private def candForm : LinearMap.BilinForm K (TwoDimAlphaAlg K α β) :=
  let δ := -(α / (α - 1))
  LinearMap.mk₂ K (fun x y ↦ x.c0 * y.c0 + x.c1 * y.c1 + δ * (x.c0 * y.c1 + x.c1 * y.c0))
    (fun _ _ _ ↦ by simp only [add_c0, add_c1]; ring)
    (fun _ _ _ ↦ by simp only [smul_c0, smul_c1, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [add_c0, add_c1]; ring)
    (fun _ _ _ ↦ by simp only [smul_c0, smul_c1, smul_eq_mul]; ring)

private lemma isFrobeniusForm_candForm (hα1 : α ≠ 1) :
    IsFrobeniusForm (candForm (K := K) (α := α) (β := β)) := by
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  refine isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ by simp only [candForm, LinearMap.mk₂_apply]; ring⟩,
    fun x y z ↦ ?_⟩
  simp only [candForm, LinearMap.mk₂_apply, mul_c0, mul_c1]; field_simp; ring

private lemma add_axes_not_prim_of_alpha_zero {F : FusionLaw K} (hα0 : α = 0)
    {c : TwoDimAlphaAlg K α β} (hc : IsPrimitiveAxis F c) (hce : c = axisA + axisB) : False := by
  have h10 : (axisA : TwoDimAlphaAlg K α β) ∈ eigenspace K c 1 := by
    rw [mem_eigenspace_iff, hce, one_smul]; ext <;> simp [hα0]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hc.eigenspace_one ▸ h10)
  have hr1 := congrArg c0 hr; have hr0 := congrArg c1 hr
  simp only [smul_c0, smul_c1, axisA_c0, axisA_c1, hce, add_c0, add_c1, axisB_c0, axisB_c1,
    smul_eq_mul, mul_one, add_zero, zero_add] at hr1 hr0
  exact one_ne_zero (hr1.symm.trans hr0)

private lemma char_two_eigenspace_add_eq_bot (h2 : (2 : K) = 0)
    {μ : K} (hμ1 : μ ≠ 1) : eigenspace K (axisA + axisB : TwoDimAlphaAlg K α β) μ = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [mem_eigenspace_iff] at hx
  have hx0 := congrArg c0 hx; have hx1 := congrArg c1 hx
  simp only [mul_c0, mul_c1, add_c0, add_c1, axisA_c0, axisA_c1, axisB_c0, axisB_c1,
    smul_c0, smul_c1, smul_eq_mul, add_zero, zero_add, one_mul] at hx0 hx1
  have hsum0 : x.c0 + x.c1 = 0 := (mul_eq_zero.mp (by
    linear_combination hx0 + hx1 - h2 * (α * (x.c0 + x.c1)) :
    (1 - μ) * (x.c0 + x.c1) = 0)).resolve_left (sub_ne_zero.mpr hμ1.symm)
  ext <;> simp only [zero_c0, zero_c1]
  · exact (mul_eq_zero.mp (by linear_combination hx0 - α * hsum0 :
      (1 - μ) * x.c0 = 0)).resolve_left (sub_ne_zero.mpr hμ1.symm)
  · exact (mul_eq_zero.mp (by linear_combination hx1 - α * hsum0 :
      (1 - μ) * x.c1 = 0)).resolve_left (sub_ne_zero.mpr hμ1.symm)

private lemma candForm_self_eq_one {F : FusionLaw K}
    (hF : F.carrier = {1, α, β}) (hα1 : α ≠ 1) (hβ1 : β ≠ 1)
    (hcond : (1 + 2 * α) * β ≠ 1) {c : TwoDimAlphaAlg K α β} (hc : IsPrimitiveAxis F c) :
    candForm (K := K) (α := α) (β := β) c c = 1 := by
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hc_sq := hc.mul_self
  have hc0 := congrArg c0 hc_sq; have hc1 := congrArg c1 hc_sq
  simp only [mul_c0, mul_c1] at hc0 hc1
  rcases mul_eq_zero.mp (by linear_combination hc0 - hc1 :
      (c.c0 - c.c1) * (c.c0 + c.c1 - 1) = 0) with heq | hsum1
  · have hcc : c.c0 = c.c1 := sub_eq_zero.mp heq
    have hc0_ne : c.c0 ≠ 0 := fun h0 ↦ hc.ne_zero (by ext <;> simp [h0, ← hcc])
    have h12α : (1 + 2 * α) * c.c0 = 1 := by
      rw [← hcc] at hc0; exact mul_right_cancel₀ hc0_ne (by linear_combination hc0)
    by_cases h2 : (2 : K) = 0
    · rw [h2, zero_mul, add_zero, one_mul] at h12α
      have hce : c = axisA + axisB := by ext <;> simp [← hcc, h12α]
      by_cases hα0 : α = 0
      · exact absurd (add_axes_not_prim_of_alpha_zero hα0 hc hce) id
      · have hsub : eigenspaceSum K c F.carrier ≤ K ∙ c := by
          rw [hF, eigenspaceSum_insert, eigenspaceSum_insert, eigenspaceSum_singleton, hce,
            char_two_eigenspace_add_eq_bot h2 hα1,
            char_two_eigenspace_add_eq_bot h2 hβ1, ← hce, hc.eigenspace_one,
            sup_bot_eq, sup_bot_eq]
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
          (hsub (hc.eigenspaceSum_eq_top ▸ Submodule.mem_top : (axisA : TwoDimAlphaAlg K α β) ∈ _))
        have hr1 := congrArg c0 hr; have hr0 := congrArg c1 hr
        simp only [smul_c0, smul_c1, hce, add_c0, add_c1, axisA_c0, axisA_c1, axisB_c0, axisB_c1,
          smul_eq_mul, mul_one, add_zero, zero_add] at hr1 hr0
        exact False.elim (one_ne_zero (hr1.symm.trans hr0))
    · set u : TwoDimAlphaAlg K α β := axisA - axisB
      have hu_ne : u ≠ 0 := fun hu0 ↦ by have h0 := congrArg c0 hu0; simp [u] at h0
      have hu_mem : u ∈ eigenspace K c c.c0 := by
        rw [mem_eigenspace_iff]; ext <;> simp [u, ← hcc]
      have hc0_mem : c.c0 ∈ F.carrier := by
        by_contra hnot
        have hdisj := disjoint_eigenspaceSum (a := c)
          (Set.disjoint_singleton_left.mpr hnot : Disjoint {c.c0} F.carrier)
        rw [eigenspaceSum_singleton, hc.eigenspaceSum_eq_top, disjoint_top] at hdisj
        exact hu_ne ((Submodule.mem_bot K).mp (hdisj ▸ hu_mem))
      rw [hF] at hc0_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc0_mem
      rcases hc0_mem with h1 | hα | hβ
      · rw [h1, mul_one] at h12α
        have hα0 : α = 0 := mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination h12α)
        exact absurd (add_axes_not_prim_of_alpha_zero hα0 hc (by ext <;> simp [← hcc, h1])) id
      · rw [hα] at h12α
        have h2α : (2 : K) * α ^ 2 + α - 1 = 0 := by linear_combination h12α
        simp only [candForm, LinearMap.mk₂_apply, ← hcc, hα]
        rcases mul_eq_zero.mp (by linear_combination h2α : (2 * α - 1) * (α + 1) = 0)
          with hhalf | hm1
        · have hαhalf : 2 * α = 1 := sub_eq_zero.mp hhalf
          have hdiv : -(α / (α - 1)) = 1 := by field_simp; linear_combination -hαhalf
          rw [hdiv]
          have h12 : 4 * (α * α + α * α + 1 * (α * α + α * α)) = (2 * α) * (2 * α) * 4 := by ring
          have h4 : (4 : K) ≠ 0 := (by norm_num : (4 : K) = 2 * 2) ▸ mul_ne_zero h2 h2
          exact mul_left_cancel₀ h4 (by rw [h12, hαhalf]; ring)
        · have hαm : α = -1 := eq_neg_of_add_eq_zero_left hm1
          rw [hαm]; norm_num; rw [inv_mul_cancel₀ h2]; norm_num
      · rw [hβ] at h12α; exact absurd h12α hcond
  · have hc1_eq : c.c1 = 1 - c.c0 := by linear_combination hsum1
    rw [hc1_eq] at hc0
    rcases mul_eq_zero.mp (by linear_combination hc0 :
        (1 - 2 * α) * c.c0 * (c.c0 - 1) = 0) with h12 | hcm1
    · rcases mul_eq_zero.mp h12 with h2α | hc00
      · have h2α1 : 2 * α = 1 := by linear_combination -h2α
        have hδ1 : -(α / (α - 1)) = 1 := by field_simp; linear_combination -h2α1
        simp only [candForm, LinearMap.mk₂_apply, hc1_eq, hδ1]; ring
      · simp only [candForm, LinearMap.mk₂_apply, hc1_eq, hc00]; ring
    · have hc01 : c.c0 = 1 := sub_eq_zero.mp hcm1
      simp only [candForm, LinearMap.mk₂_apply, hc1_eq, hc01]; ring

/-- Exact characterization of `StarCondition` on `TwoDimAlphaAlg K α β`: it holds if and only
if $(1 + 2\alpha)\beta \ne 1$. -/
theorem twoDimAlphaAlg_starCondition_iff
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) :
    StarCondition (TwoDimAlphaAlg K α β) α β hα1 hβ1 hαβ ↔ (1 + 2 * α) * β ≠ 1 := by
  constructor
  · intro hStar hcond
    have h2 : (2 : K) ≠ 0 := fun h20 ↦ by
      rw [h20, zero_mul, add_zero, one_mul] at hcond; exact hβ1 hcond
    set c : TwoDimAlphaAlg K α β := β • (axisA + axisB)
    set u : TwoDimAlphaAlg K α β := axisA - axisB
    have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcond; exact zero_ne_one hcond
    have hc_sq : c * c = c := by
      ext <;> simp only [c, mul_c0, mul_c1, smul_c0, smul_c1, add_c0, add_c1,
        axisA_c0, axisA_c1, axisB_c0, axisB_c1, smul_eq_mul, add_zero, zero_add, mul_one] <;>
        linear_combination β * hcond
    have hu_mem : u ∈ eigenspace K c β := by
      rw [mem_eigenspace_iff]; ext <;> simp [c, u]
    have hc_mem : c ∈ eigenspace K c 1 := by rw [mem_eigenspace_iff, hc_sq, one_smul]
    have hdecomp : ∀ x : TwoDimAlphaAlg K α β,
        x = ((2 * β)⁻¹ * (x.c0 + x.c1)) • c + (2⁻¹ * (x.c0 - x.c1)) • u := fun x ↦ by
      ext <;> simp [c, u] <;> field_simp <;> ring
    have heig_elim : ∀ {μ : K} {x : TwoDimAlphaAlg K α β}, x ∈ eigenspace K c μ →
        (1 - μ) * ((2 * β)⁻¹ * (x.c0 + x.c1)) = 0 ∧
        (β - μ) * (2⁻¹ * (x.c0 - x.c1)) = 0 := fun {μ x} hx ↦ by
      set r := (2 * β)⁻¹ * (x.c0 + x.c1); set s := 2⁻¹ * (x.c0 - x.c1)
      have hmul := (mem_eigenspace_iff K).mp hx
      have hcx : c * x = r • c + (β * s) • u := by
        have hcx_raw : c * x = ((β * (1 + 2 * α)) * (x.c0 + x.c1)) • (⟨1 / 2, 1 / 2⟩ :
            TwoDimAlphaAlg K α β) + (β * (x.c0 - x.c1)) • (⟨1 / 2, -1 / 2⟩ :
            TwoDimAlphaAlg K α β) := by
          ext <;> simp [c] <;> field_simp <;> ring
        have h12 : β * (1 + 2 * α) = 1 := by linear_combination hcond
        rw [h12, one_mul] at hcx_raw
        rw [hcx_raw]; ext <;> simp [c, u, r, s] <;> field_simp
      have heq : ((1 - μ) * r) • c + ((β - μ) * s) • u = 0 := by
        have hmul' : c * x = (μ * r) • c + (μ * s) • u := by
          rw [hmul]
          conv_lhs => rw [hdecomp x]
          rw [smul_add, smul_smul]
          congr 1
          rw [smul_smul]
        have hdiff : c * x - c * x = 0 := sub_self _
        conv_lhs at hdiff =>
          arg 1; rw [hcx]
        conv_lhs at hdiff =>
          arg 2; rw [hmul']
        rw [← hdiff]; module
      have hc0 := congrArg c0 heq; have hc1 := congrArg c1 heq
      simp only [add_c0, add_c1, smul_c0, smul_c1, c, u, axisA_c0, axisA_c1, axisB_c0, axisB_c1,
        smul_eq_mul, add_zero, zero_add, mul_one, sub_c0, sub_c1, sub_zero, zero_sub,
        zero_c0, zero_c1] at hc0 hc1
      exact ⟨(mul_eq_zero.mp (by linear_combination hc0 + hc1 :
          (1 - μ) * r * (2 * β) = 0)).resolve_right (mul_ne_zero h2 hβ0),
        (mul_eq_zero.mp (by linear_combination hc0 - hc1 :
          (β - μ) * s * 2 = 0)).resolve_right h2⟩
    have h1_eq : eigenspace K c 1 = K ∙ c := le_antisymm (fun x hx ↦ by
      have hs0 := (mul_eq_zero.mp (heig_elim hx).2).resolve_left (sub_ne_zero.mpr hβ1)
      rw [hdecomp x, hs0, zero_smul, add_zero]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      (fun _ hx ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.smul_mem _ r hc_mem)
    have hα_bot : eigenspace K c α = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have hr0 := (mul_eq_zero.mp (heig_elim hx).1).resolve_left (sub_ne_zero.mpr hα1.symm)
      have hs0 := (mul_eq_zero.mp (heig_elim hx).2).resolve_left (sub_ne_zero.mpr hαβ.symm)
      rw [hdecomp x, hr0, hs0, zero_smul, zero_smul, add_zero, Submodule.mem_bot]
    have hβ_eq : eigenspace K c β = K ∙ u := le_antisymm (fun x hx ↦ by
      have hr0 := (mul_eq_zero.mp (heig_elim hx).1).resolve_left (sub_ne_zero.mpr hβ1.symm)
      rw [hdecomp x, hr0, zero_smul, zero_add]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      (fun _ hx ↦ by
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.smul_mem _ s hu_mem)
    have hsum_top : eigenspaceSum K c
        (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.carrier = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [hdecomp x]
      exact Submodule.add_mem _
        (mem_eigenspaceSum_of_mem K (μ := 1) (by simp) (Submodule.smul_mem _ _ hc_mem))
        (mem_eigenspaceSum_of_mem K (μ := β) (by simp) (Submodule.smul_mem _ _ hu_mem))
    have hu_sq : u * u ∈ eigenspaceSum K c
        ((threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.star β β) := by
      rw [threeEigenFusionLaw_star_beta_beta, eigenspaceSum_insert, eigenspaceSum_singleton]
      have hsq : u * u = ((1 - 2 * α) * β⁻¹) • c := by
        ext <;> simp [u, c] <;> field_simp <;> ring
      rw [hsq]; exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hc_mem)
    have hc_prim : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw c :=
      isPrimitiveAxis_of_twoDim_decomp (by simp)
        (fun h0 ↦ hβ0 (by simpa [c] using congrArg c0 h0)) hc_sq h1_eq hβ_eq hα_bot hsum_top
        (by simp) (by simp) (by simp) hu_sq
        (fun μ hμ ↦ by
          simp only [threeEigenFusionLaw_carrier, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hμ
          rcases hμ with rfl | rfl | rfl <;> tauto)
    have ha := isPrimitiveAxis_axisA (K := K) hα1 hβ1 hαβ
    have hproj_eq := ((starCondition_iff _ α β hα1 hβ1 hαβ).mp hStar) ha hc_prim
    have h1 : axisProj ha c = -(β / (α - 1)) := by
      apply axisProj_eq_of_sub_smul_mem ha
      have hsub : c - (-(β / (α - 1))) • axisA =
          (β * (α - 1)⁻¹) • (⟨α, α - 1⟩ : TwoDimAlphaAlg K α β) := by
        ext <;> simp [c]
        · field_simp; ring
        · field_simp
      rw [hsub, threeEigenFusionLaw_carrier]
      exact mem_eigenspaceSum_of_mem K (μ := α) (by simp [hα1])
        (Submodule.smul_mem _ _ (axisA_eigenspaces (K := K) hα1 hβ1 hαβ).2.2.2)
    have h2' : axisProj hc_prim axisA = (2 * β)⁻¹ := by
      apply axisProj_eq_of_sub_smul_mem hc_prim
      have hsub : axisA - (2 * β)⁻¹ • c = (2⁻¹ : K) • u := by
        ext <;> simp [c, u]
        · field_simp; ring
        · field_simp
      rw [hsub, threeEigenFusionLaw_carrier]
      exact mem_eigenspaceSum_of_mem K (μ := β) (by simp [hβ1]) (Submodule.smul_mem _ _ hu_mem)
    rw [h1, h2'] at hproj_eq
    have hquad : (β + 1) * (2 * β - 1) ^ 2 = 0 := by
      have hα_val : α = (1 - β) * (2 * β)⁻¹ := by field_simp at hcond ⊢; linear_combination hcond
      have hcross : -(2 * β * β) = α - 1 := by field_simp at hproj_eq; linear_combination hproj_eq
      rw [hα_val] at hcross; field_simp at hcross
      linear_combination (by linear_combination -hcross : 4 * β ^ 3 - 3 * β + 1 = 0)
    rcases mul_eq_zero.mp hquad with hbm1 | h2b1
    · have hβ_eq' : β = -1 := eq_neg_of_add_eq_zero_left hbm1
      rw [hβ_eq'] at hcond hαβ
      exact hαβ (mul_left_cancel₀ h2 (by linear_combination -hcond))
    · have h2b : 2 * β = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using h2b1))
      exact hαβ (mul_left_cancel₀ h2 (by linear_combination 2 * hcond - (1 + 2 * α) * h2b - h2b))
  · intro hcond; rw [starCondition_iff]; intro c d hc hd
    have hB := isFrobeniusForm_candForm (K := K) (β := β) hα1
    have hcc := candForm_self_eq_one (threeEigenFusionLaw_carrier hα1 hβ1 hαβ) hα1 hβ1 hcond hc
    have hdd := candForm_self_eq_one (threeEigenFusionLaw_carrier hα1 hβ1 hαβ) hα1 hβ1 hcond hd
    have hcd := frobenius_axis_apply hB hc d; have hdc := frobenius_axis_apply hB hd c
    rw [hcc, mul_one] at hcd; rw [hdd, mul_one] at hdc
    rw [← hcd, ← hdc, hB.isSymm.eq]

end AxialTheory

end TwoDimAlphaAlg

/-- **Proposition 4 Converse ($\alpha$ family)**: For any field `K` and pairwise distinct
$1, \alpha, \beta \in K$ satisfying $(1 + 2\alpha)\beta \ne 1$, `TwoDimAlphaAlg K α β` is a
$2$-dimensional primitive $\mathcal{J}(\alpha, \beta)$-axial algebra satisfying `StarCondition`
with `axisA * axisB = α • (axisA + axisB)`. -/
theorem prop_4_converse_alpha {K : Type*} [Field K] {α β : K}
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (hcond : (1 + 2 * α) * β ≠ 1) :
    IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} : Set (TwoDimAlphaAlg K α β)) ∧
    StarCondition (TwoDimAlphaAlg K α β) α β hα1 hβ1 hαβ ∧
    Module.finrank K (TwoDimAlphaAlg K α β) = 2 ∧
    (TwoDimAlphaAlg.axisA : TwoDimAlphaAlg K α β) * TwoDimAlphaAlg.axisB =
      α • (TwoDimAlphaAlg.axisA + TwoDimAlphaAlg.axisB) :=
  ⟨TwoDimAlphaAlg.isPrimitiveAxialAlgebra hα1 hβ1 hαβ,
   (TwoDimAlphaAlg.twoDimAlphaAlg_starCondition_iff hα1 hβ1 hαβ).mpr hcond,
   TwoDimAlphaAlg.finrank_eq_two, TwoDimAlphaAlg.axisA_mul_axisB⟩

/-- Explicit $2$-dimensional commutative nonassociative $K$-algebra with basis `axisA = (1, 0)`,
`axisB = (0, 1)` satisfying $a^2 = a$, $b^2 = b$, and $ab = \beta(a + b)$. -/
public abbrev TwoDimBetaAlg (K : Type*) (α β : K) := TwoDimAlphaAlg K β α

/-- **Proposition 4 Converse ($\beta$ family)**: Whenever $\beta = -1$ or $2\beta = 1$ (with
$1, \alpha, \beta \in K$ distinct), `TwoDimBetaAlg K α β` is a $2$-dimensional primitive
$\mathcal{J}(\alpha, \beta)$-axial algebra satisfying `StarCondition` with
`axisA * axisB = β • (axisA + axisB)`. -/
theorem prop_4_converse_beta {K : Type*} [Field K] {α β : K}
    (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (hβ : β = -1 ∨ (2 : K) * β = 1) :
    IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} : Set (TwoDimBetaAlg K α β)) ∧
    StarCondition (TwoDimBetaAlg K α β) α β hα1 hβ1 hαβ ∧
    Module.finrank K (TwoDimBetaAlg K α β) = 2 ∧
    (TwoDimAlphaAlg.axisA : TwoDimBetaAlg K α β) * TwoDimAlphaAlg.axisB =
      β • (TwoDimAlphaAlg.axisA + TwoDimAlphaAlg.axisB) := by
  let _ : IsScalarTower K (TwoDimBetaAlg K α β) (TwoDimBetaAlg K α β) := isScalarTower_comm'
  obtain ⟨he1, heβ, heα, hv_mem⟩ := TwoDimAlphaAlg.axisA_eigenspaces (K := K) hβ1 hα1 hαβ.symm
  have ha_mem : (TwoDimAlphaAlg.axisA : TwoDimBetaAlg K α β) ∈
      eigenspace K TwoDimAlphaAlg.axisA 1 := by
    rw [mem_eigenspace_iff, TwoDimAlphaAlg.axisA_mul_axisA, one_smul]
  have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  have hsum_top : eigenspaceSum K (TwoDimAlphaAlg.axisA : TwoDimBetaAlg K α β)
      (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.carrier = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (x.c0 - β * (β - 1)⁻¹ * x.c1) • TwoDimAlphaAlg.axisA +
        ((β - 1)⁻¹ * x.c1) • (⟨β, β - 1⟩ : TwoDimBetaAlg K α β) := by
      ext <;> simp only [TwoDimAlphaAlg.add_c0, TwoDimAlphaAlg.add_c1,
        TwoDimAlphaAlg.smul_c0, TwoDimAlphaAlg.smul_c1, TwoDimAlphaAlg.axisA_c0,
        TwoDimAlphaAlg.axisA_c1, smul_eq_mul, mul_one, mul_zero]
      · ring
      · rw [zero_add, mul_right_comm, inv_mul_cancel₀ hβm1, one_mul]
    rw [hx]; exact Submodule.add_mem _
      (mem_eigenspaceSum_of_mem K (μ := 1) (by simp) (Submodule.smul_mem _ _ ha_mem))
      (mem_eigenspaceSum_of_mem K (μ := β) (by simp) (Submodule.smul_mem _ _ hv_mem))
  have hv_sq : (⟨β, β - 1⟩ : TwoDimBetaAlg K α β) * ⟨β, β - 1⟩ ∈
      eigenspaceSum K (TwoDimAlphaAlg.axisA : TwoDimBetaAlg K α β)
        ((threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.star β β) := by
    rw [threeEigenFusionLaw_star_beta_beta, eigenspaceSum_insert, eigenspaceSum_singleton]
    have hquad : (β - 1) ^ 2 + 2 * β ^ 2 * (β - 1) = 0 := by
      have hfac : (β - 1) ^ 2 + 2 * β ^ 2 * (β - 1) = (β - 1) * (β + 1) * (2 * β - 1) := by ring
      rw [hfac]; rcases hβ with hbm1 | h2b <;> [rw [hbm1]; rw [h2b]] <;> ring
    have heq : (⟨β, β - 1⟩ : TwoDimBetaAlg K α β) * ⟨β, β - 1⟩ =
        (β ^ 2 + 2 * β ^ 2 * (β - 1)) • TwoDimAlphaAlg.axisA := by
      ext
      · simp [TwoDimAlphaAlg.mul_c0]; ring
      · simp only [TwoDimAlphaAlg.mul_c1, TwoDimAlphaAlg.smul_c1, TwoDimAlphaAlg.axisA_c1,
          smul_zero]; linear_combination hquad
    rw [heq]; exact Submodule.mem_sup_left (Submodule.smul_mem _ _ ha_mem)
  have ha_prim : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      (TwoDimAlphaAlg.axisA : TwoDimBetaAlg K α β) :=
    isPrimitiveAxis_of_twoDim_decomp (by simp)
      (fun h ↦ one_ne_zero (congrArg TwoDimAlphaAlg.c0 h)) TwoDimAlphaAlg.axisA_mul_axisA
      he1 heβ heα hsum_top (by simp) (by simp) (by simp) hv_sq
      (fun μ hμ ↦ by
        simp only [threeEigenFusionLaw_carrier, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hμ
        rcases hμ with h1 | hα | hβ' <;> tauto)
  have hb_prim : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      (TwoDimAlphaAlg.axisB : TwoDimBetaAlg K α β) :=
    TwoDimAlphaAlg.swapEquiv_axisA (K := K) (α := β) (β := α) ▸
      ha_prim.map_equiv TwoDimAlphaAlg.swapEquiv TwoDimAlphaAlg.swapEquiv_mul
  have hcond : (1 + 2 * β) * α ≠ 1 := by
    rcases hβ with hbm1 | h2b
    · intro h; apply hαβ; rw [hbm1] at h ⊢; linear_combination -h
    · intro h; apply hαβ
      have h2ne : (2 : K) ≠ 0 := fun h20 ↦ by rw [h20, zero_mul] at h2b; exact zero_ne_one h2b
      exact mul_left_cancel₀ h2ne (by linear_combination h - h2b * α - h2b)
  have hStar : StarCondition (TwoDimBetaAlg K α β) α β hα1 hβ1 hαβ := by
    rw [starCondition_iff]; intro c d hc hd
    have hB := TwoDimAlphaAlg.isFrobeniusForm_candForm (K := K) (α := β) (β := α) hβ1
    have hcar : (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.carrier = {1, β, α} := by
      ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hcc := TwoDimAlphaAlg.candForm_self_eq_one hcar hβ1 hα1 hcond hc
    have hdd := TwoDimAlphaAlg.candForm_self_eq_one hcar hβ1 hα1 hcond hd
    have hcd := frobenius_axis_apply hB hc d; have hdc := frobenius_axis_apply hB hd c
    rw [hcc, mul_one] at hcd; rw [hdd, mul_one] at hdc
    rw [← hcd, ← hdc, hB.isSymm.eq]
  exact ⟨TwoDimAlphaAlg.isPrimitiveAxialAlgebra_of_axes ha_prim hb_prim, hStar,
    TwoDimAlphaAlg.finrank_eq_two, TwoDimAlphaAlg.axisA_mul_axisB⟩

end TwoDimModelsSection

end Papers.arxiv_2410_02034
