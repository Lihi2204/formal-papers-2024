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

public import Papers.arxiv_2410_02034.FrobeniusForm
public import Papers.arxiv_2410_02034.TwoDimModels
public import Papers.arxiv_2410_02034.TwoGeneratedSpan
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Baric Characterization, Eigenvalue Dichotomy, and Flat Algebras (`arXiv:2410.02034`)

Formalization of the baric characterization, eigenvalue dichotomy, and flat-algebra results from
Section 2 of Vsevolod A. Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`):
- `prop_5_baric_iff` (Proposition 5): baric characterization via $(a, b) = 1$ on primitive axes.
- `sq_eigenProj_alpha_identity`: displayed square identity for $(\alpha - \beta)^2 b_\alpha^2$
  and the resulting $b_\beta$ identity when $\mathrm{char}\, K \ne 2$.
- `prop_6_literal_false`, `prop_6_repaired`, `prop_6_witness`: $1$-dimensional counterexample to
  literal Proposition 6, sharp repair assuming two distinct primitive axes, and $2$-dimensional
  non-vacuity witness.
- `cor_3_literal_false`, `cor_3_repaired`, `cor_3_witness`: $1$-dimensional counterexample to
  literal Corollary 3, sharp repair assuming two distinct primitive axes, and $2$-dimensional
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2410_02034

open AxialAlgebra

section LinearIndependenceHelpers

private lemma linearIndependent_of_ne_primitive_axes {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] {F : FusionLaw K}
    {a b : A} (ha : IsPrimitiveAxis F a) (hb : IsPrimitiveAxis F b) (hne : a ≠ b) :
    LinearIndependent K ![a, b] := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hrel : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    set r : K := -((c 1)⁻¹ * c 0)
    have hba : b = r • a := by
      have := congrArg ((c 1)⁻¹ • ·) hrel
      rw [smul_add, smul_zero, smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      linear_combination (norm := module) this
    have hsq : (r * r - r) • a = 0 := by
      calc (r * r - r) • a = (r • a) * (r • a) - r • a := by
            rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul, sub_smul]
        _ = b * b - b := by rw [← hba]
        _ = 0 := sub_eq_zero.mpr hb.mul_self
    rcases mul_eq_zero.mp (by
      linear_combination (smul_eq_zero.mp hsq).resolve_right ha.ne_zero : r * (r - 1) = 0)
      with hr0 | hr1
    · rw [hr0, zero_smul] at hba; exact hb.ne_zero hba
    · rw [sub_eq_zero.mp hr1, one_smul] at hba; exact hne hba.symm
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hrel; exact (smul_eq_zero.mp hrel).resolve_right ha.ne_zero
  intro i; fin_cases i <;> assumption

private lemma pair_coeffs_eq {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {a b : A} (hli : LinearIndependent K ![a, b]) {r₁ r₂ s₁ s₂ : K}
    (h : r₁ • a + s₁ • b = r₂ • a + s₂ • b) : r₁ = r₂ ∧ s₁ = s₂ := by
  have h0 : ∑ i : Fin 2, (![r₁ - r₂, s₁ - s₂] i) • ![a, b] i = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
    linear_combination (norm := abel) h
  have hzero := (Fintype.linearIndependent_iff.mp hli) ![r₁ - r₂, s₁ - s₂] h0
  exact ⟨sub_eq_zero.mp (hzero 0), sub_eq_zero.mp (hzero 1)⟩

end LinearIndependenceHelpers

section BaricCharacterization

/-- **Proposition 5**: Let $A$ be a primitive $\mathcal{J}(\alpha, \beta)$-axial algebra
satisfying $(\star)$. Then $A$ is baric if and only if $(a, b) = 1$ for all primitive axes
$a, b \in A$. -/
theorem prop_5_baric_iff {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ) :
    IsBaricAxialAlgebra (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw A ↔
      ∀ ⦃a b : A⦄,
        IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a →
        IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b →
        frobeniusForm hAX hStar a b = 1 := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  set F := (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
  constructor
  · intro hbaric
    obtain ⟨w, hw⟩ := (isBaricAxialAlgebra_iff).mp hbaric
    intro a b ha hb
    let B : LinearMap.BilinForm K A := LinearMap.mk₂ K (fun x y ↦ w x * w y)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    have hB : IsFrobeniusForm B := isFrobeniusForm_iff.mpr
      ⟨⟨fun _ _ ↦ by simp only [B, LinearMap.mk₂_apply, mul_comm]⟩,
        fun _ _ _ ↦ by simp only [B, LinearMap.mk₂_apply, map_mul, mul_assoc]⟩
    rw [← frobeniusForm_unique hAX hStar hB fun c hc ↦ by
      simp only [B, LinearMap.mk₂_apply, hw hc, mul_one]]
    simp only [B, LinearMap.mk₂_apply, hw ha, hw hb, mul_one]
  · intro h1; rw [isBaricAxialAlgebra_iff]
    rcases X.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀X⟩
    · refine ⟨0, fun a ha ↦ ?_⟩
      have ha_mem : a ∈ NonUnitalAlgebra.adjoin K (∅ : Set A) :=
        hAX.adjoin_eq_top.symm ▸ NonUnitalAlgebra.mem_top
      have ha0 : a = 0 := NonUnitalAlgebra.adjoin_induction
        (fun _ h ↦ False.elim h) (fun _ _ _ _ hx hy ↦ by rw [hx, hy, add_zero])
        rfl (fun _ _ _ _ hx hy ↦ by rw [hx, hy, mul_zero])
        (fun r _ _ hx ↦ by rw [hx, smul_zero]) ha_mem
      exact absurd ha0 ha.ne_zero
    · have ha₀ := hAX.isPrimitiveAxis ha₀X
      set B := frobeniusForm hAX hStar; have hB := frobeniusForm_isFrobeniusForm hAX hStar
      have hspan := prop_3_span_primitive_axes hAX
      have hB_const : ∀ ⦃a b : A⦄, IsPrimitiveAxis F a → IsPrimitiveAxis F b →
          ∀ x : A, B a x = B b x := fun a b ha hb x ↦
        Submodule.span_induction (p := fun w _ ↦ B a w = B b w)
          (fun c hc ↦ by rw [h1 ha hc, h1 hb hc]) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
          (fun r _ _ h ↦ by simp only [map_smul, h]) (hspan ▸ Submodule.mem_top)
      have hmul_axes : ∀ ⦃a b : A⦄, IsPrimitiveAxis F a → IsPrimitiveAxis F b →
          B a₀ (a * b) = B a₀ a * B a₀ b := fun a b ha hb ↦ by
        calc B a₀ (a * b) = B a (a * b) := hB_const ha₀ ha (a * b)
          _ = B (a * a) b := (hB.mul_left a a b).symm
          _ = B a b := by rw [ha.mul_self]
          _ = 1 := h1 ha hb
          _ = B a₀ a * B a₀ b := by rw [h1 ha₀ ha, h1 ha₀ hb, mul_one]
      have hmul_all : ∀ x y : A, B a₀ (x * y) = B a₀ x * B a₀ y := fun x y ↦ by
        have hx : x ∈ Submodule.span K {c : A | IsPrimitiveAxis F c} := hspan ▸ Submodule.mem_top
        have hy : y ∈ Submodule.span K {c : A | IsPrimitiveAxis F c} := hspan ▸ Submodule.mem_top
        refine Submodule.span_induction
          (p := fun u _ ↦ B a₀ (u * y) = B a₀ u * B a₀ y) (fun a ha ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂])
          (fun r _ _ h ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul, h]; ring) hx
        refine Submodule.span_induction
          (p := fun v _ ↦ B a₀ (a * v) = B a₀ a * B a₀ v)
          (fun b hb ↦ hmul_axes ha hb) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂])
          (fun r _ _ h ↦ by simp only [mul_smul_comm, map_smul, smul_eq_mul, h]; ring) hy
      refine ⟨{ toFun := fun x ↦ B a₀ x, map_zero' := map_zero _, map_add' := map_add _,
                map_smul' := map_smul _, map_mul' := hmul_all }, fun a ha ↦ h1 ha₀ ha⟩

end BaricCharacterization

section BaricAndFlatResults

/-- **Displayed identity (Section 2, lines 328–337)**: Under $\varphi_b(a) = \varphi_a(b)$ and
$\mathrm{char}\, K \ne 2$, $(\alpha - \beta)^2 b_\alpha^2$ expands explicitly in $\{a, b, ab\}$
and its $b_\beta$-component yields
$\frac{1}{2}(\beta - \frac{1}{2})(\alpha(1 + 2\delta) + \beta - 2\delta) b_\beta = 0$. -/
theorem sq_eigenProj_alpha_identity {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b)
    (hδθ : axisProj hb a = axisProj ha b) :
    let δ := axisProj ha b; let bα := eigenProj ha.isAxis α b; let bβ := eigenProj ha.isAxis β b
    ((α - β) ^ 2) • (bα * bα) = (α - β) • (
      (δ ^ 2 * (-2 * α * β + α + β) - α * β + (1 / 2 : K) * δ * (α - 1)) • a +
      (δ * (3 * α * β - α - β + 1) - (1 / 2 : K) * α - β) • b -
      (α * δ - α - β + δ - (1 / 2 : K)) • (a * b)) ∧
    ((1 / 2 : K) * (β - 1 / 2) * (α * (1 + 2 * δ) + β - 2 * δ)) • bβ = 0 := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := (by norm_num : (4 : K) = 2 * 2) ▸ mul_ne_zero h2 h2
  set δ := axisProj ha b; set bα := eigenProj ha.isAxis α b; set bβ := eigenProj ha.isAxis β b
  have hbα_eq := sub_smul_eigenProj_alpha_threeEigen ha b
  have ha_ab := mul_mul_axis_left (b := b) ha
  have hb_ab : b * (a * b) = ((α - 1) * (β - 1) * δ) • b - (α * β) • a + (α + β) • (a * b) := by
    simpa only [hδθ] using mul_mul_axis_right (a := a) hb
  have h4ab : (4 : K) • ((a * b) * (a * b)) =
      (2 * δ * (α - β) * (α - 1) - 4 * (α - 1) ^ 2 * (2 * β - 1) * δ ^ 2 -
        4 * α * β * (α + β)) • a +
      (-(α + β) * (α - β) - ((α + β) ^ 2 - 8 * δ * (α - 1) * (α * β) -
        4 * (α + β) * (α - 1) * (β - 1) * δ)) • b +
      (2 * (α - β) - 4 * δ * (α - 1) * (α + β) + 4 * (α + β) ^ 2) • (a * b) := by
    simpa only [hδθ] using four_smul_mul_sq ha hb
  have hba : b * a = a * b := mul_comm b a
  have hab_a : (a * b) * a = a * (a * b) := mul_comm (a * b) a
  have hab_b : (a * b) * b = b * (a * b) := mul_comm (a * b) b
  set u₀ : K := (β - 1) * δ; set u₁ : K := -β
  have hbα_u : (α - β) • bα = u₀ • a + u₁ • b + a * b := by
    rw [hbα_eq]; simp only [u₀, u₁, sub_eq_add_neg, neg_smul]
  have hsq1 : ((α - β) ^ 2) • (bα * bα) = (α - β) • (
      (δ ^ 2 * (-2 * α * β + α + β) - α * β + (1 / 2 : K) * δ * (α - 1)) • a +
      (δ * (3 * α * β - α - β + 1) - (1 / 2 : K) * α - β) • b -
      (α * δ - α - β + δ - (1 / 2 : K)) • (a * b)) := by
    have hmul_sq : ((α - β) ^ 2) • (bα * bα) = ((α - β) • bα) * ((α - β) • bα) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    have h4_lhs : (4 : K) • (((α - β) ^ 2) • (bα * bα)) =
        (4 : K) • ((u₀ ^ 2 + 2 * u₀ * ((α - 1) * (β - 1) * δ) + 2 * u₁ * (-(α * β))) • a +
          (u₁ ^ 2 + 2 * u₀ * (-(α * β)) + 2 * u₁ * ((α - 1) * (β - 1) * δ)) • b +
          (2 * u₀ * u₁ + 2 * u₀ * (α + β) + 2 * u₁ * (α + β)) • (a * b)) +
        (4 : K) • ((a * b) * (a * b)) := by
      rw [hmul_sq, hbα_u]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha.mul_self, hb.mul_self,
        hba, hab_a, hab_b, ha_ab, hb_ab, smul_add, smul_sub, smul_smul, sq]
      module
    rw [h4ab] at h4_lhs
    set cA : K := 4 * (u₀ ^ 2 + 2 * u₀ * ((α - 1) * (β - 1) * δ) + 2 * u₁ * (-(α * β))) +
      (2 * δ * (α - β) * (α - 1) - 4 * (α - 1) ^ 2 * (2 * β - 1) * δ ^ 2 - 4 * α * β * (α + β))
    set cB : K := 4 * (u₁ ^ 2 + 2 * u₀ * (-(α * β)) + 2 * u₁ * ((α - 1) * (β - 1) * δ)) +
      (-(α + β) * (α - β) - ((α + β) ^ 2 - 8 * δ * (α - 1) * (α * β) -
        4 * (α + β) * (α - 1) * (β - 1) * δ))
    set cAB : K := 4 * (2 * u₀ * u₁ + 2 * u₀ * (α + β) + 2 * u₁ * (α + β)) +
      (2 * (α - β) - 4 * δ * (α - 1) * (α + β) + 4 * (α + β) ^ 2)
    have h4_simp : (4 : K) • (((α - β) ^ 2) • (bα * bα)) = cA • a + cB • b + cAB • (a * b) := by
      rw [h4_lhs]; simp only [cA, cB, cAB, smul_add, smul_smul]; module
    have hcA : cA = 4 * ((α - β) * (δ ^ 2 * (-2 * α * β + α + β) - α * β +
        (1 / 2 : K) * δ * (α - 1))) := by simp only [cA, u₀, u₁]; field_simp; ring
    have hcB : cB = 4 * ((α - β) * (δ * (3 * α * β - α - β + 1) - (1 / 2 : K) * α - β)) := by
      simp only [cB, u₀, u₁]; field_simp; ring
    have hcAB : cAB = 4 * ((α - β) * (-(α * δ - α - β + δ - (1 / 2 : K)))) := by
      simp only [cAB, u₀, u₁]; field_simp; ring
    have h4_eq : (4 : K) • (((α - β) ^ 2) • (bα * bα)) = (4 : K) • ((α - β) • (
        (δ ^ 2 * (-2 * α * β + α + β) - α * β + (1 / 2 : K) * δ * (α - 1)) • a +
        (δ * (3 * α * β - α - β + 1) - (1 / 2 : K) * α - β) • b -
        (α * δ - α - β + δ - (1 / 2 : K)) • (a * b))) := by
      rw [h4_simp, hcA, hcB, hcAB]; simp only [smul_add, smul_sub, smul_smul]; module
    exact smul_right_injective A h4 h4_eq
  refine ⟨hsq1, ?_⟩
  have hfus : bα * bα ∈ eigenspace K a 1 ⊔ eigenspace K a α := by
    simpa only [threeEigenFusionLaw_star_alpha_alpha, eigenspaceSum_insert,
      eigenspaceSum_singleton] using ha.mul_mem_eigenspaceSum (by simp) (by simp)
        (eigenProj_mem_eigenspace ha.isAxis α b) (eigenProj_mem_eigenspace ha.isAxis α b)
  have hproj0 : eigenProj ha.isAxis β (((α - β) ^ 2) • (bα * bα)) = 0 := by
    rw [map_smul]; obtain ⟨u₁', hu₁', uα, huα, hsum⟩ := Submodule.mem_sup.mp hfus
    rw [← hsum, map_add, eigenProj_eq_zero_of_mem_other ha.isAxis ha.one_mem hβ1 hu₁',
      eigenProj_eq_zero_of_mem_other ha.isAxis (by simp) hαβ.symm huα, add_zero, smul_zero]
  have hβ_a : eigenProj ha.isAxis β a = 0 :=
    eigenProj_eq_zero_of_mem_other ha.isAxis ha.one_mem hβ1 ha.self_mem_eigenspace_one
  have hβ_ab : eigenProj ha.isAxis β (a * b) = β • bβ := by
    rw [mul_eq_axisProj_add_eigenProj_threeEigen ha b, map_add, map_add, map_smul, map_smul,
      map_smul, hβ_a, smul_zero, zero_add, eigenProj_eq_zero_of_mem_other ha.isAxis (by simp)
        hαβ.symm (eigenProj_mem_eigenspace ha.isAxis α b), smul_zero, zero_add,
      eigenProj_eq_self_of_mem ha.isAxis (by simp) (eigenProj_mem_eigenspace ha.isAxis β b)]
  have hmap := congrArg (eigenProj ha.isAxis β) hsq1
  rw [hproj0, map_smul, map_sub, map_add, map_smul, map_smul, map_smul, hβ_a, smul_zero,
    zero_add, hβ_ab, smul_smul] at hmap
  set k₁ : K := δ * (3 * α * β - α - β + 1) - (1 / 2 : K) * α - β
  set k₂ : K := (α * δ - α - β + δ - (1 / 2 : K)) * β
  have hcomb : ((α - β) * (k₁ - k₂)) • bβ = 0 := by
    have hmap' : (0 : A) = (α - β) • (k₁ • bβ - k₂ • bβ) := hmap
    rw [← sub_smul, smul_smul] at hmap'; exact hmap'.symm
  have hscal : (α - β) * (k₁ - k₂) =
      (α - β) * (2 : K) * ((1 / 2 : K) * (β - 1 / 2) * (α * (1 + 2 * δ) + β - 2 * δ)) := by
    simp only [k₁, k₂]; field_simp; ring
  rw [hscal, ← smul_smul, ← smul_smul] at hcomb
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_left
    (sub_ne_zero.mpr hαβ))).resolve_left h2

private lemma mul_coeff_of_eigenProj_beta_eq_zero {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b)
    (hne : a ≠ b) (hδθ : axisProj hb a = axisProj ha b)
    (hbβ0 : eigenProj ha.isAxis β b = 0) : (1 - α) * axisProj ha b = α := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have hli := linearIndependent_of_ne_primitive_axes ha hb hne
  by_cases h2 : (2 : K) = 0
  · have h1 := mul_of_eigenProj_beta_eq_zero ha hbβ0
    have h2' := mul_of_eigenProj_beta_eq_zero hb (char_two_eigenProj_beta_eq_zero_of_axis h2 hb ha)
    rw [mul_comm b a, hδθ, add_comm] at h2'
    exact (pair_coeffs_eq hli (h1.symm.trans h2')).1
  · by_cases hk0 : (1 - α) * axisProj ha b - α = 0
    · exact sub_eq_zero.mp hk0
    · exfalso
      have h1 := mul_of_eigenProj_beta_eq_zero ha hbβ0
      have ha_eq := eq_axisProj_add_eigenProj_threeEigen hb a
      have haα : eigenProj hb.isAxis α a = a - axisProj hb a • b - eigenProj hb.isAxis β a := by
        linear_combination (norm := abel) -ha_eq
      have hba : b * a = α • a + ((1 - α) * axisProj hb a) • b +
          (β - α) • eigenProj hb.isAxis β a := by
        rw [mul_eq_axisProj_add_eigenProj_threeEigen hb a, haα]; module
      rw [mul_comm b a, hδθ] at hba
      set k := (1 - α) * axisProj ha b - α
      have haβ_eq : (β - α) • eigenProj hb.isAxis β a = k • (a - b) := by
        have heq : (β - α) • eigenProj hb.isAxis β a =
            (((1 - α) * axisProj ha b) • a + α • b) -
              (α • a + ((1 - α) * axisProj ha b) • b) := by
          have hdiff := h1.symm.trans hba
          linear_combination (norm := abel) -hdiff
        rw [heq]; dsimp only [k]; module
      have hmul_b : b * ((β - α) • eigenProj hb.isAxis β a) = (β * k) • a + (-(β * k)) • b := by
        rw [mul_smul_comm, (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace hb.isAxis β a),
          smul_comm, haβ_eq]
        module
      have hmul_b' : b * (k • (a - b)) =
          (k * (1 - α) * axisProj ha b) • a + (k * (α - 1)) • b := by
        rw [mul_smul_comm, mul_sub, hb.mul_self, mul_comm b a, h1]; module
      rw [← haβ_eq] at hmul_b'
      have hcoeff := pair_coeffs_eq hli (hmul_b.symm.trans hmul_b')
      have hαβ_sum : α + β = 1 :=
        mul_left_cancel₀ hk0 (by linear_combination -hcoeff.2 : k * (α + β) = k * 1)
      have hk_def : (1 - α) * axisProj ha b = k + α := by ring
      have hk_eq : k = β - α :=
        mul_left_cancel₀ hk0 (by linear_combination -hcoeff.1 - k * hk_def : k * k = k * (β - α))
      have haβ_val : eigenProj hb.isAxis β a = a - b := by
        rw [hk_eq] at haβ_eq; exact smul_right_injective A (sub_ne_zero.mpr hαβ.symm) haβ_eq
      have hmem_β : b - a ∈ eigenspace K b β := by
        have hneg : b - a = -(eigenProj hb.isAxis β a) := by rw [haβ_val, neg_sub]
        rw [hneg]; exact Submodule.neg_mem _ (eigenProj_mem_eigenspace hb.isAxis β a)
      have hfus : (b - a) * (b - a) ∈ eigenspaceSum K b {1, α} := by
        simpa only [threeEigenFusionLaw_star_beta_beta] using
          hb.mul_mem_eigenspaceSum (by simp) (by simp) hmem_β hmem_β
      have hδ1 : axisProj ha b = 1 :=
        mul_left_cancel₀ (sub_ne_zero.mpr hα1.symm) (by linear_combination hk_eq + hαβ_sum)
      have hexp_sq : (b - a) * (b - a) = (1 - 2 * α) • (b - a) := by
        have h1α : 1 - α = β := by linear_combination -hαβ_sum
        have hab_eq : a * b = β • a + α • b := by rw [h1, hδ1, mul_one, h1α]
        calc (b - a) * (b - a) = b * b - (2 : K) • (a * b) + a * a := by
              rw [sub_mul, mul_sub, mul_sub, mul_comm b a, two_smul K]; abel
          _ = b - (2 : K) • (β • a + α • b) + a := by rw [hb.mul_self, ha.mul_self, hab_eq]
          _ = (1 - 2 * β) • a + (1 - 2 * α) • b := by module
          _ = (1 - 2 * α) • (b - a) := by
              have h2β : 1 - 2 * β = -(1 - 2 * α) := by linear_combination -2 * hαβ_sum
              rw [h2β, neg_smul, smul_sub]; abel
      have hdisj : Disjoint (eigenspaceSum K b {1, α}) (eigenspace K b β) := by
        rw [← eigenspaceSum_singleton K b β]
        exact disjoint_eigenspaceSum (by simp [hβ1, hαβ.symm])
      have hmem_both : (1 - 2 * α) • (b - a) ∈ eigenspaceSum K b {1, α} ⊓ eigenspace K b β :=
        ⟨hexp_sq ▸ hfus, Submodule.smul_mem _ _ hmem_β⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hmem_both
      have h2α : (2 : K) * α = 1 := by
        have := (smul_eq_zero.mp hmem_both).resolve_right (sub_ne_zero.mpr hne.symm)
        linear_combination -this
      exact hαβ (mul_left_cancel₀ h2 (by linear_combination 2 * h2α - 2 * hαβ_sum))

private lemma dichotomy_of_two_primitive_axes {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b)
    (hne : a ≠ b) (hStar : StarCondition A α β hα1 hβ1 hαβ) :
    ((1 - α) * axisProj ha b = α) ∨ ((2 : K) * β = 1) ∨
    (α * (1 + 2 * axisProj ha b) + β - 2 * axisProj ha b = 0) := by
  have hδθ : axisProj hb a = axisProj ha b := (starCondition_iff A α β hα1 hβ1 hαβ).mp hStar hb ha
  by_cases h2 : (2 : K) = 0
  · exact Or.inl (mul_coeff_of_eigenProj_beta_eq_zero ha hb hne hδθ
      (char_two_eigenProj_beta_eq_zero_of_axis h2 ha hb))
  · let _ : NeZero (2 : K) := ⟨h2⟩
    by_cases hbβ0 : eigenProj ha.isAxis β b = 0
    · exact Or.inl (mul_coeff_of_eigenProj_beta_eq_zero ha hb hne hδθ hbβ0)
    · have hid := sq_eigenProj_alpha_identity ha hb hδθ
      rcases mul_eq_zero.mp ((smul_eq_zero.mp hid.2).resolve_right hbβ0) with hbm | hlin
      · rcases mul_eq_zero.mp hbm with h0 | hbhalf
        · exact absurd h0 (one_div_ne_zero h2)
        · exact Or.inr (Or.inl (by field_simp at hbhalf; linear_combination hbhalf))
      · exact Or.inr (Or.inr hlin)

private lemma rat_one_dim_isPrimitiveAxialAlgebra :
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({1} : Set ℚ) := by
  have h1 : IsPrimitiveAxis
      (threeEigenFusionLaw (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      (1 : ℚ) := by
    have he1 : eigenspace ℚ (1 : ℚ) 1 = ℚ ∙ (1 : ℚ) := by ext x; simp [mem_eigenspace_iff]
    have he_ne1 : ∀ {μ : ℚ}, μ ≠ 1 → eigenspace ℚ (1 : ℚ) μ = ⊥ := fun {μ} hμ ↦ by
      rw [eq_bot_iff]; intro x hx; rw [mem_eigenspace_iff, one_mul, smul_eq_mul] at hx
      exact (mul_eq_zero.mp (by linear_combination hx : (1 - μ) * x = 0)).resolve_left
        (sub_ne_zero.mpr hμ.symm)
    refine isPrimitiveAxis_iff.mpr ⟨by simp, one_ne_zero, one_mul 1, he1, ?_, ?_⟩
    · rw [eq_top_iff]; intro x _
      exact mem_eigenspaceSum_of_mem ℚ (μ := 1) (by simp)
        (he1 ▸ Submodule.mem_span_singleton.mpr ⟨x, by simp⟩)
    · intro μ hμ ν hν x hx y hy
      have h21 : (2 : ℚ) ≠ 1 := by norm_num
      have h31 : (3 : ℚ) ≠ 1 := by norm_num
      simp only [threeEigenFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
      rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
      · rw [threeEigenFusionLaw_star_one_one, eigenspaceSum_singleton, he1]
        exact Submodule.mem_span_singleton.mpr ⟨x * y, by simp⟩
      all_goals first
        | (rw [he_ne1 h21, Submodule.mem_bot] at hy
           rw [hy, mul_zero]; exact Submodule.zero_mem _)
        | (rw [he_ne1 h31, Submodule.mem_bot] at hy
           rw [hy, mul_zero]; exact Submodule.zero_mem _)
        | (rw [he_ne1 h21, Submodule.mem_bot] at hx
           rw [hx, zero_mul]; exact Submodule.zero_mem _)
        | (rw [he_ne1 h31, Submodule.mem_bot] at hx
           rw [hx, zero_mul]; exact Submodule.zero_mem _)
  refine isPrimitiveAxialAlgebra_iff.mpr ⟨fun a ha ↦ by rcases ha with rfl; exact h1, ?_⟩
  rw [NonUnitalAlgebra.eq_top_iff]; intro x
  simpa using SMulMemClass.smul_mem x (NonUnitalAlgebra.subset_adjoin ℚ (Set.mem_singleton (1 : ℚ)))

private lemma rat_one_dim_axis_eq_one {a : ℚ}
    (ha : IsPrimitiveAxis
      (threeEigenFusionLaw (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw a) :
    a = 1 :=
  sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linear_combination ha.mul_self : a * (a - 1) = 0)).resolve_left ha.ne_zero

private lemma rat_one_dim_starCondition :
    StarCondition ℚ (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num) := by
  rw [starCondition_iff]; intro a b ha hb
  obtain rfl := rat_one_dim_axis_eq_one ha; obtain rfl := rat_one_dim_axis_eq_one hb; rfl

/-- **Literal Disproof of Proposition 6**: Over `K = ℚ`, the $1$-dimensional algebra `A = ℚ` with
`α = 2`, `β = 3`, `X = {1}` is a baric primitive $\mathcal{J}(2, 3)$-axial algebra satisfying
`StarCondition`, yet $2\alpha \ne 1$, $2\beta \ne 1$, and $\beta \ne 2 - 3\alpha$. -/
theorem prop_6_literal_false :
    ¬ (∀ (K A : Type) [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
        (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A),
        IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X →
        StarCondition A α β hα1 hβ1 hαβ →
        IsBaricAxialAlgebra (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw A →
        ((2 : K) * α = 1 ∨ (2 : K) * β = 1 ∨ β = 2 - 3 * α)) := by
  intro H
  have hbaric : IsBaricAxialAlgebra
      (threeEigenFusionLaw (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw ℚ :=
    (isBaricAxialAlgebra_iff).mpr ⟨NonUnitalAlgHom.id ℚ ℚ, fun a ha ↦ rat_one_dim_axis_eq_one ha⟩
  have hres := H ℚ ℚ 2 3 (by norm_num) (by norm_num) (by norm_num) {1}
    rat_one_dim_isPrimitiveAxialAlgebra rat_one_dim_starCondition hbaric
  norm_num at hres

/-- **Sharp Repair of Proposition 6**: If $A$ is a baric primitive
$\mathcal{J}(\alpha, \beta)$-axial algebra satisfying $(\star)$ and possessing at least two
distinct primitive axes, then $2\alpha = 1$, $2\beta = 1$, or $\beta = 2 - 3\alpha$. -/
theorem prop_6_repaired {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X)
    (hStar : StarCondition A α β hα1 hβ1 hαβ)
    (hBaric : IsBaricAxialAlgebra (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw A)
    (htwo : ∃ a b : A,
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a ∧
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b ∧ a ≠ b) :
    (2 : K) * α = 1 ∨ (2 : K) * β = 1 ∨ β = 2 - 3 * α := by
  obtain ⟨a, b, ha, hb, hne⟩ := htwo
  have hB1 : frobeniusForm hAX hStar a b = 1 := (prop_5_baric_iff hAX hStar).mp hBaric ha hb
  have hδ1 : axisProj ha b = 1 := by rwa [frobeniusForm_apply_axis hAX hStar ha b] at hB1
  rcases dichotomy_of_two_primitive_axes ha hb hne hStar with h | h | h
  · left; rw [hδ1, mul_one] at h; linear_combination -h
  · exact Or.inr (Or.inl h)
  · right; right; rw [hδ1] at h; linear_combination h

/-- **Non-Vacuity Witness for Proposition 6**: `TwoDimAlphaAlg ℚ (1 / 2) 3` is a genuine
$2$-dimensional baric primitive $\mathcal{J}(1/2, 3)$-axial algebra satisfying `StarCondition`
with two distinct primitive axes. -/
theorem prop_6_witness :
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} : Set (TwoDimAlphaAlg ℚ (1 / 2) 3)) ∧
    StarCondition (TwoDimAlphaAlg ℚ (1 / 2) 3) (1 / 2 : ℚ) 3
      (by norm_num) (by norm_num) (by norm_num) ∧
    IsBaricAxialAlgebra
      (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      (TwoDimAlphaAlg ℚ (1 / 2) 3) ∧
    (∃ a b : TwoDimAlphaAlg ℚ (1 / 2) 3,
      IsPrimitiveAxis (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num)
        (by norm_num)).toFusionLaw a ∧
      IsPrimitiveAxis (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num)
        (by norm_num)).toFusionLaw b ∧ a ≠ b) := by
  have hconv := prop_4_converse_alpha (K := ℚ) (α := 1 / 2) (β := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hconv.1, hconv.2.1, ?_, TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB,
    TwoDimAlphaAlg.isPrimitiveAxis_axisA _ _ _, TwoDimAlphaAlg.isPrimitiveAxis_axisB _ _ _,
    fun h ↦ one_ne_zero (α := ℚ) (by simpa using congrArg TwoDimAlphaAlg.c0 h)⟩
  rw [isBaricAxialAlgebra_iff]
  refine ⟨{ toFun := fun x ↦ x.c0 + x.c1, map_zero' := by simp,
            map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring,
            map_mul' := fun _ _ ↦ by simp; ring }, fun c hc ↦ ?_⟩
  have hsq := hc.mul_self
  have hc0 := congrArg TwoDimAlphaAlg.c0 hsq; have hc1 := congrArg TwoDimAlphaAlg.c1 hsq
  simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1] at hc0 hc1
  by_contra hne1
  have hsub : c.c0 + c.c1 - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hc00 : c.c0 = 0 := (mul_eq_zero.mp (by linear_combination hc0 :
    c.c0 * (c.c0 + c.c1 - 1) = 0)).resolve_right hsub
  have hc10 : c.c1 = 0 := (mul_eq_zero.mp (by linear_combination hc1 :
    c.c1 * (c.c0 + c.c1 - 1) = 0)).resolve_right hsub
  exact hc.ne_zero (by ext <;> simp [hc00, hc10])

/-- **Literal Disproof of Corollary 3**: Over `K = ℚ`, `A = ℚ` with `α = 2`, `β = 3`, `X = {1}`
is a flat primitive $\mathcal{J}(2, 3)$-axial algebra satisfying `StarCondition`, yet
$2\beta \ne 1$, $\alpha \ne 0$, and $\alpha \ne -\beta$. -/
theorem cor_3_literal_false :
    ¬ (∀ (K A : Type) [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
        (α β : K) (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hαβ : α ≠ β) (X : Set A),
        IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw X →
        StarCondition A α β hα1 hβ1 hαβ →
        IsFlatAxial A α β hα1 hβ1 hαβ →
        ((2 : K) * β = 1 ∨ α = 0 ∨ α = -β)) := by
  intro H
  let B : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
  have hflat : IsFlatAxial ℚ (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num) := by
    refine (isFlatAxial_iff ℚ (2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).mpr
      ⟨B, isFrobeniusForm_iff.mpr
        ⟨⟨fun _ _ ↦ mul_comm _ _⟩, fun _ _ _ ↦ mul_assoc _ _ _⟩, ?_, ?_⟩
    · intro a ha; rw [rat_one_dim_axis_eq_one ha]; simp [B]
    · intro a b ha hb hab; exfalso
      exact hab ((rat_one_dim_axis_eq_one ha).trans (rat_one_dim_axis_eq_one hb).symm)
  have hres := H ℚ ℚ 2 3 (by norm_num) (by norm_num) (by norm_num) {1}
    rat_one_dim_isPrimitiveAxialAlgebra rat_one_dim_starCondition hflat
  norm_num at hres

/-- **Sharp Repair of Corollary 3**: If $A$ is a commutative nonassociative $K$-algebra satisfying
$(\star)$ and admitting a flat normalized Frobenius form on its primitive
$\mathcal{J}(\alpha, \beta)$-axes, with at least two distinct primitive axes, then $2\beta = 1$,
$\alpha = 0$, or $\alpha = -\beta$. -/
theorem cor_3_repaired {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (hFlat : IsFlatAxial A α β hα1 hβ1 hαβ)
    (htwo : ∃ a b : A,
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a ∧
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b ∧ a ≠ b) :
    (2 : K) * β = 1 ∨ α = 0 ∨ α = -β := by
  obtain ⟨a, b, ha, hb, hne⟩ := htwo
  obtain ⟨B, hB, hBself, hBflat⟩ := (isFlatAxial_iff A α β hα1 hβ1 hαβ).mp hFlat
  have hδ0 : axisProj ha b = 0 := by
    have h0 : B a b = 0 := hBflat ha hb hne
    rw [frobenius_axis_apply hB ha b, hBself ha, mul_one] at h0; exact h0
  rcases dichotomy_of_two_primitive_axes ha hb hne hStar with h | h | h
  · right; left; rw [hδ0, mul_zero] at h; exact h.symm
  · exact Or.inl h
  · right; right; rw [hδ0] at h; linear_combination h

/-- **Non-Vacuity Witness for Corollary 3**: `TwoDimAlphaAlg ℚ 0 3` is a genuine $2$-dimensional
flat primitive $\mathcal{J}(0, 3)$-axial algebra satisfying `StarCondition` with two distinct
primitive axes. -/
theorem cor_3_witness :
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (0 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} : Set (TwoDimAlphaAlg ℚ 0 3)) ∧
    StarCondition (TwoDimAlphaAlg ℚ 0 3) (0 : ℚ) 3
      (by norm_num) (by norm_num) (by norm_num) ∧
    IsFlatAxial (TwoDimAlphaAlg ℚ 0 3) (0 : ℚ) 3
      (by norm_num) (by norm_num) (by norm_num) ∧
    (∃ a b : TwoDimAlphaAlg ℚ 0 3,
      IsPrimitiveAxis (threeEigenFusionLaw (0 : ℚ) 3 (by norm_num) (by norm_num)
        (by norm_num)).toFusionLaw a ∧
      IsPrimitiveAxis (threeEigenFusionLaw (0 : ℚ) 3 (by norm_num) (by norm_num)
        (by norm_num)).toFusionLaw b ∧ a ≠ b) := by
  have hconv := prop_4_converse_alpha (K := ℚ) (α := 0) (β := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hconv.1, hconv.2.1, ?_, TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB,
    TwoDimAlphaAlg.isPrimitiveAxis_axisA _ _ _, TwoDimAlphaAlg.isPrimitiveAxis_axisB _ _ _,
    fun h ↦ one_ne_zero (α := ℚ) (by simpa using congrArg TwoDimAlphaAlg.c0 h)⟩
  let B : LinearMap.BilinForm ℚ (TwoDimAlphaAlg ℚ 0 3) :=
    LinearMap.mk₂ ℚ (fun x y ↦ x.c0 * y.c0 + x.c1 * y.c1)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hB : IsFrobeniusForm B := isFrobeniusForm_iff.mpr
    ⟨⟨fun _ _ ↦ by simp [B]; ring⟩, fun _ _ _ ↦ by simp [B]; ring⟩
  have hclass : ∀ ⦃c : TwoDimAlphaAlg ℚ 0 3⦄,
      IsPrimitiveAxis
        (threeEigenFusionLaw (0 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw c →
      c = TwoDimAlphaAlg.axisA ∨ c = TwoDimAlphaAlg.axisB := fun c hc ↦ by
    have hsq := hc.mul_self
    have hc0 := congrArg TwoDimAlphaAlg.c0 hsq; have hc1 := congrArg TwoDimAlphaAlg.c1 hsq
    simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1, zero_mul, add_zero] at hc0 hc1
    have h0 : c.c0 = 0 ∨ c.c0 = 1 :=
      (mul_eq_zero.mp (by linear_combination hc0 : c.c0 * (c.c0 - 1) = 0)).imp id sub_eq_zero.mp
    have h1 : c.c1 = 0 ∨ c.c1 = 1 :=
      (mul_eq_zero.mp (by linear_combination hc1 : c.c1 * (c.c1 - 1) = 0)).imp id sub_eq_zero.mp
    rcases h0 with hc00 | hc01 <;> rcases h1 with hc10 | hc11
    · exact absurd (by ext <;> simp [hc00, hc10]) hc.ne_zero
    · exact Or.inr (by ext <;> simp [hc00, hc11])
    · exact Or.inl (by ext <;> simp [hc01, hc10])
    · exfalso
      have h10 : (TwoDimAlphaAlg.axisA : TwoDimAlphaAlg ℚ 0 3) ∈ eigenspace ℚ c 1 := by
        rw [mem_eigenspace_iff, one_smul]; ext <;> simp [hc01, hc11]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hc.eigenspace_one ▸ h10)
      have hr0 := congrArg TwoDimAlphaAlg.c0 hr; have hr1 := congrArg TwoDimAlphaAlg.c1 hr
      simp only [TwoDimAlphaAlg.smul_c0, TwoDimAlphaAlg.smul_c1, TwoDimAlphaAlg.axisA_c0,
        TwoDimAlphaAlg.axisA_c1, smul_eq_mul, mul_one, hc01, hc11] at hr0 hr1
      exact one_ne_zero (hr0.symm.trans hr1)
  refine (isFlatAxial_iff _ _ _ _ _ _).mpr ⟨B, hB, fun c hc ↦ ?_, fun c d hc hd hcd ↦ ?_⟩
  · rcases hclass hc with rfl | rfl <;> simp [B]
  · rcases hclass hc with rfl | rfl <;> rcases hclass hd with rfl | rfl
    · exact absurd rfl hcd
    · simp only [B, LinearMap.mk₂_apply, TwoDimAlphaAlg.axisA_c0, TwoDimAlphaAlg.axisA_c1,
        TwoDimAlphaAlg.axisB_c0, TwoDimAlphaAlg.axisB_c1]; norm_num
    · simp only [B, LinearMap.mk₂_apply, TwoDimAlphaAlg.axisA_c0, TwoDimAlphaAlg.axisA_c1,
        TwoDimAlphaAlg.axisB_c0, TwoDimAlphaAlg.axisB_c1]; norm_num
    · exact absurd rfl hcd

end BaricAndFlatResults

end Papers.arxiv_2410_02034
