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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Two-Dimensional Three-Eigenvalue Axial Algebras (`arXiv:2410.02034`)

Formalization of Proposition 4 and Corollary 2 from Section 2 of
Vsevolod A. Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`), over
arbitrary fields `K` (including `char K = 2`):
- `prop_4_two_dim_classification`: any $2$-dimensional $2$-generated primitive
  $\mathcal{J}(\alpha, \beta)$-axial algebra satisfying $(\star)$ satisfies either
  $ab = \alpha(a + b)$ with $\varphi_a(b) = -\frac{\alpha}{\alpha - 1}$, or
  $ab = \beta(a + b)$ with $\beta \in \{-1, \frac{1}{2}\}$ and
  $\varphi_a(b) = -\frac{\beta}{\beta - 1}$.
- `cor_2_alpha_square`: if additionally $A_\alpha(c)^2 \subseteq A_1(c)$ for every primitive
  axis $c$ and $ab = \alpha(a + b)$, then $\alpha = -1$ or $2\alpha = 1$.
-/

public section

namespace Papers.arxiv_2410_02034

open AxialAlgebra

section TwoDimClassification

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

private lemma pair_basis_of_finrank_two {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] {F : FusionLaw K}
    {a b : A} (hdim : Module.finrank K A = 2)
    (hAX : IsPrimitiveAxialAlgebra K F ({a, b} : Set A)) :
    a ≠ b ∧ LinearIndependent K ![a, b] ∧ Submodule.span K ({a, b} : Set A) = ⊤ := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have ha : IsPrimitiveAxis F a := hAX.isPrimitiveAxis (by simp)
  have hb : IsPrimitiveAxis F b := hAX.isPrimitiveAxis (by simp)
  have hne : a ≠ b := fun hab ↦ by
    have hspan : ∀ u : A, u ∈ K ∙ a := hAX.induction (motive := fun u ↦ u ∈ K ∙ a)
      (fun x hx ↦ by
        rcases hx with rfl | rfl
        · exact Submodule.subset_span (Set.mem_singleton _)
        · rw [hab]; exact Submodule.subset_span (Set.mem_singleton _))
      (Submodule.zero_mem _) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun x y hx hy ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨s, rfl⟩
        rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (fun r _ hx ↦ Submodule.smul_mem _ r hx)
    have hle : Module.finrank K A ≤ 1 := finrank_le_one a fun w ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan w); exact ⟨c, hc⟩
    omega
  have hli := linearIndependent_of_ne_primitive_axes ha hb hne
  have _ : Module.Finite K A :=
    Module.finite_of_rank_eq_nat ((Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mpr hdim)
  have hspan_top : Submodule.span K ({a, b} : Set A) = ⊤ := by
    have hrange : Set.range ![a, b] = ({a, b} : Set A) := by ext x; simp; tauto
    rw [← hrange]; refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  exact ⟨hne, hli, hspan_top⟩

private lemma eigenspace_bot_of_pair_span {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hspan : Submodule.span K ({a, b} : Set A) = ⊤) {μ : K}
    (hμG : μ ∈ (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw.carrier) (hμ1 : μ ≠ 1)
    (hμb : eigenProj ha.isAxis μ b = 0) : eigenspace K a μ = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  have hpx : eigenProj ha.isAxis μ x = 0 := Submodule.span_induction
    (p := fun w _ ↦ eigenProj ha.isAxis μ w = 0)
    (fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact eigenProj_eq_zero_of_mem_other ha.isAxis ha.one_mem hμ1 ha.self_mem_eigenspace_one
      · exact hμb)
    (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h ↦ by rw [map_smul, h, smul_zero]) (hspan ▸ Submodule.mem_top)
  have hself := eigenProj_eq_self_of_mem ha.isAxis hμG hx
  rw [hpx] at hself; exact hself.symm

private lemma eta_eq_neg_one_or_half_of_sq_mem {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] {F : FusionLaw K}
    {a b : A} (ha : IsPrimitiveAxis F a) (hb : IsPrimitiveAxis F b)
    (hli : LinearIndependent K ![a, b]) {η : K} (hη1 : η ≠ 1)
    (hab : a * b = η • (a + b)) (hδ : axisProj ha b = -(η / (η - 1)))
    (hsq : (b - axisProj ha b • a) * (b - axisProj ha b • a) ∈ eigenspace K a 1) :
    η = -1 ∨ (2 : K) * η = 1 := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  set δ := axisProj ha b
  rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hsq
  obtain ⟨c, hc⟩ := hsq
  have hexp : (b - δ • a) * (b - δ • a) =
      (δ * δ - 2 * δ * η) • a + (1 - 2 * δ * η) • b := by
    calc (b - δ • a) * (b - δ • a)
        = b * b - (2 : K) • (δ • (a * b)) + (δ * δ) • (a * a) := by
          rw [sub_mul, mul_sub, mul_sub, mul_comm b (δ • a)]
          simp only [smul_mul_assoc, mul_smul_comm]; module
      _ = b - (2 : K) • (δ • (η • (a + b))) + (δ * δ) • a := by rw [hb.mul_self, ha.mul_self, hab]
      _ = (δ * δ - 2 * δ * η) • a + (1 - 2 * δ * η) • b := by module
  have hca : c • a + (0 : K) • b = (δ * δ - 2 * δ * η) • a + (1 - 2 * δ * η) • b := by
    simpa [hc] using hexp
  have hbc : 1 - 2 * δ * η = 0 := (pair_coeffs_eq hli hca).2.symm
  have hηm1 : η - 1 ≠ 0 := sub_ne_zero.mpr hη1
  have h2δη : 2 * δ * η = 1 := by linear_combination -hbc
  rw [hδ] at h2δη
  have h2η2 : -(2 * η * η) = η - 1 := by field_simp at h2δη; linear_combination h2δη
  rcases mul_eq_zero.mp (by linear_combination -h2η2 : (η + 1) * (2 * η - 1) = 0) with h1' | h2'
  · exact Or.inl (eq_neg_of_add_eq_zero_left h1')
  · exact Or.inr (sub_eq_zero.mp h2')

private lemma two_dim_mixed_contradiction {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a)
    (hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b)
    (hli : LinearIndependent K ![a, b]) (hspan : Submodule.span K ({a, b} : Set A) = ⊤)
    (hδθ : axisProj hb a = axisProj ha b)
    (hbα : eigenProj ha.isAxis α b = 0) (haβ : eigenProj hb.isAxis β a = 0) : False := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  set δ := axisProj ha b
  have h1 := mul_of_eigenProj_alpha_eq_zero ha hbα
  have h2 := mul_of_eigenProj_beta_eq_zero hb haβ
  rw [mul_comm b a, hδθ, add_comm] at h2
  have hcoeff := pair_coeffs_eq hli (h1.symm.trans h2)
  have hδ1 : δ = 1 := mul_left_cancel₀ (sub_ne_zero.mpr hαβ) (by
    rw [mul_one]; linear_combination hcoeff.1 + hcoeff.2)
  have hαβ_sum : α + β = 1 := by
    have hα_eq : (1 - β) * δ = α := hcoeff.1
    rw [hδ1, mul_one] at hα_eq; linear_combination -hα_eq
  have hα_bot : eigenspace K a α = ⊥ :=
    eigenspace_bot_of_pair_span ha hspan (by simp) hα1 hbα
  have hbβ_mem : b - a ∈ eigenspace K a β := by
    have hb_eq : b = a + eigenProj ha.isAxis β b := by
      calc b = δ • a + eigenProj ha.isAxis α b + eigenProj ha.isAxis β b :=
            eq_axisProj_add_eigenProj_threeEigen ha b
        _ = a + eigenProj ha.isAxis β b := by rw [hδ1, one_smul, hbα, add_zero]
    have hsub : b - a = eigenProj ha.isAxis β b := by linear_combination (norm := abel) hb_eq
    rw [hsub]; exact eigenProj_mem_eigenspace ha.isAxis β b
  have hsq_mem : (b - a) * (b - a) ∈ eigenspace K a 1 := by
    have hfus := ha.mul_mem_eigenspaceSum (by simp) (by simp) hbβ_mem hbβ_mem
    simpa [threeEigenFusionLaw_star_beta_beta, eigenspaceSum_insert, eigenspaceSum_singleton,
      hα_bot] using hfus
  rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hsq_mem
  obtain ⟨c, hc⟩ := hsq_mem
  have hab_eq : a * b = α • a + β • b := by rw [h1, hcoeff.1]
  have hexp : (b - a) * (b - a) = (1 - 2 * α) • a + (1 - 2 * β) • b := by
    calc (b - a) * (b - a) = b * b - (2 : K) • (a * b) + a * a := by
          rw [sub_mul, mul_sub, mul_sub, mul_comm b a, two_smul K]; abel
      _ = b - (2 : K) • (α • a + β • b) + a := by rw [hb.mul_self, ha.mul_self, hab_eq]
      _ = (1 - 2 * α) • a + (1 - 2 * β) • b := by module
  have h2β : (2 : K) * β = 1 := by
    have hca : c • a + (0 : K) • b = (1 - 2 * α) • a + (1 - 2 * β) • b := by
      simpa [hc] using hexp
    linear_combination -(pair_coeffs_eq hli hca).2.symm
  have h2ne : (2 : K) ≠ 0 := fun h20 ↦ by rw [h20, zero_mul] at h2β; exact zero_ne_one h2β
  exact hαβ (mul_left_cancel₀ h2ne (by linear_combination 2 * hαβ_sum - 2 * h2β))

/-- **Proposition 4**: A $2$-dimensional primitive
$\mathcal{J}(\alpha, \beta)$-axial algebra satisfying $(\star)$ and generated by primitive axes
$a, b$ satisfies either $ab = \alpha(a + b)$ with $\varphi_a(b) = -\frac{\alpha}{\alpha - 1}$, or
$ab = \beta(a + b)$ with $\beta \in \{-1, \frac{1}{2}\}$ and
$\varphi_a(b) = -\frac{\beta}{\beta - 1}$. -/
theorem prop_4_two_dim_classification {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (hdim : Module.finrank K A = 2)
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw {a, b})
    (hStar : StarCondition A α β hα1 hβ1 hαβ) :
    (a * b = α • (a + b) ∧ axisProj (hAX.isPrimitiveAxis (a := a) (by simp)) b = -(α / (α - 1))) ∨
    (a * b = β • (a + b) ∧ (β = -1 ∨ (2 : K) * β = 1) ∧
      axisProj (hAX.isPrimitiveAxis (a := a) (by simp)) b = -(β / (β - 1))) := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a :=
    hAX.isPrimitiveAxis (by simp)
  have hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b :=
    hAX.isPrimitiveAxis (by simp)
  obtain ⟨_, hli, hspan_top⟩ := pair_basis_of_finrank_two hdim hAX
  have _ : Module.Finite K A :=
    Module.finite_of_rank_eq_nat ((Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mpr hdim)
  have hproj_zero_or : ∀ ⦃u v : A⦄
      (hu : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw u),
      eigenProj hu.isAxis α v = 0 ∨ eigenProj hu.isAxis β v = 0 := fun u v hu ↦ by
    by_contra hboth; push Not at hboth; obtain ⟨hα0, hβ0⟩ := hboth
    have hli3 : LinearIndependent K ![u, eigenProj hu.isAxis α v, eigenProj hu.isAxis β v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : c 0 • u + c 1 • eigenProj hu.isAxis α v + c 2 • eigenProj hu.isAxis β v = 0 := by
        simpa [Fin.sum_univ_three] using hc
      have huq := threeEigen_decomp_unique hu (r₂ := 0)
        (Submodule.smul_mem _ (c 1) (eigenProj_mem_eigenspace hu.isAxis α v))
        (Submodule.zero_mem _)
        (Submodule.smul_mem _ (c 2) (eigenProj_mem_eigenspace hu.isAxis β v))
        (Submodule.zero_mem _) (by simpa only [zero_smul, add_zero] using hc')
      have hc0 : c 0 = 0 := huq.1
      have hc1 : c 1 = 0 := (smul_eq_zero.mp huq.2.1).resolve_right hα0
      have hc2 : c 2 = 0 := (smul_eq_zero.mp huq.2.2).resolve_right hβ0
      intro i; fin_cases i <;> assumption
    have hle := hli3.fintype_card_le_finrank; rw [Fintype.card_fin, hdim] at hle; omega
  set δ := axisProj ha b
  have hδθ : axisProj hb a = δ := (starCondition_iff A α β hα1 hβ1 hαβ).mp hStar hb ha
  rcases hproj_zero_or ha (v := b) with hbα | hbβ <;>
    rcases hproj_zero_or hb (v := a) with haα | haβ
  · have h1 := mul_of_eigenProj_alpha_eq_zero ha hbα
    have h2 := mul_of_eigenProj_alpha_eq_zero hb haα
    rw [mul_comm b a, hδθ, add_comm] at h2
    have hδ_eq : (1 - β) * δ = β := (pair_coeffs_eq hli (h1.symm.trans h2)).1
    have hδval : δ = -(β / (β - 1)) := by
      have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1; field_simp; linear_combination -hδ_eq
    have hab_eq : a * b = β • (a + b) := by rw [h1, hδ_eq, smul_add]
    have hα_bot : eigenspace K a α = ⊥ :=
      eigenspace_bot_of_pair_span ha hspan_top (by simp) hα1 hbα
    have hbβ_mem : b - δ • a ∈ eigenspace K a β := by
      have hb_eq : b = δ • a + eigenProj ha.isAxis β b := by
        simpa [hbα] using eq_axisProj_add_eigenProj_threeEigen ha b
      have hsub : b - δ • a = eigenProj ha.isAxis β b := by linear_combination (norm := abel) hb_eq
      rw [hsub]; exact eigenProj_mem_eigenspace ha.isAxis β b
    have hsq_mem : (b - δ • a) * (b - δ • a) ∈ eigenspace K a 1 := by
      have hfus := ha.mul_mem_eigenspaceSum (by simp) (by simp) hbβ_mem hbβ_mem
      simpa [threeEigenFusionLaw_star_beta_beta, eigenspaceSum_insert, eigenspaceSum_singleton,
        hα_bot] using hfus
    exact Or.inr ⟨hab_eq, eta_eq_neg_one_or_half_of_sq_mem ha hb hli hβ1 hab_eq hδval hsq_mem,
      hδval⟩
  · exact absurd (two_dim_mixed_contradiction ha hb hli hspan_top hδθ hbα haβ) id
  · have hli' : LinearIndependent K ![b, a] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : ∑ i : Fin 2, (![c 1, c 0] i) • ![a, b] i = 0 := by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        simpa [Fin.sum_univ_two, add_comm] using hc
      have h' := (Fintype.linearIndependent_iff.mp hli) ![c 1, c 0] h0
      intro i; fin_cases i
      · exact h' 1
      · exact h' 0
    have hspan' : Submodule.span K ({b, a} : Set A) = ⊤ := by rwa [Set.pair_comm]
    exact absurd (two_dim_mixed_contradiction hb ha hli' hspan' hδθ.symm haα hbβ) id
  · have h1 := mul_of_eigenProj_beta_eq_zero ha hbβ
    have h2 := mul_of_eigenProj_beta_eq_zero hb haβ
    rw [mul_comm b a, hδθ, add_comm] at h2
    have hδ_eq : (1 - α) * δ = α := (pair_coeffs_eq hli (h1.symm.trans h2)).1
    have hδval : δ = -(α / (α - 1)) := by
      have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1; field_simp; linear_combination -hδ_eq
    exact Or.inl ⟨by rw [h1, hδ_eq, smul_add], hδval⟩

/-- **Corollary 2**: If $A$ is a $2$-dimensional primitive $\mathcal{J}(\alpha, \beta)$-axial
algebra satisfying $(\star)$, generated by primitive axes $a, b$, such that
$A_\alpha(c)^2 \subseteq A_1(c)$ for every primitive axis $c$, and $ab = \alpha(a + b)$, then
$\alpha = -1$ or $2\alpha = 1$. -/
theorem cor_2_alpha_square {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b : A}
    (hdim : Module.finrank K A = 2)
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw {a, b})
    (hStar : StarCondition A α β hα1 hβ1 hαβ)
    (hsq : ∀ ⦃c : A⦄,
      IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw c →
      ∀ ⦃x y : A⦄, x ∈ eigenspace K c α → y ∈ eigenspace K c α → x * y ∈ eigenspace K c 1)
    (hab : a * b = α • (a + b)) : α = -1 ∨ (2 : K) * α = 1 := by
  let _ : IsScalarTower K A A := isScalarTower_comm
  have ha : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw a :=
    hAX.isPrimitiveAxis (by simp)
  have hb : IsPrimitiveAxis (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw b :=
    hAX.isPrimitiveAxis (by simp)
  obtain ⟨_, hli, _⟩ := pair_basis_of_finrank_two hdim hAX
  have hδ : axisProj ha b = -(α / (α - 1)) := by
    rcases prop_4_two_dim_classification hdim hAX hStar with ⟨_, h⟩ | ⟨hab', _, _⟩
    · exact h
    · exfalso
      exact hαβ (pair_coeffs_eq hli (by simpa [smul_add] using hab.symm.trans hab')).1
  set δ := axisProj ha b
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hδα : (α - 1) * δ = -α := by rw [hδ]; field_simp
  have hv_mem : b - δ • a ∈ eigenspace K a α := by
    rw [mem_eigenspace_iff, mul_sub, mul_smul_comm, ha.mul_self, hab, smul_add, smul_sub, smul_smul]
    have hcoeff : α - δ = -(α * δ) := by linear_combination hδα
    calc α • a + α • b - δ • a = (α - δ) • a + α • b := by module
      _ = -(α * δ) • a + α • b := by rw [hcoeff]
      _ = α • b - (α * δ) • a := by module
  exact eta_eq_neg_one_or_half_of_sq_mem ha hb hli hα1 hab hδ (hsq ha hv_mem hv_mem)

/-- **Non-Vacuity Witness for Corollary 2**: `TwoDimAlphaAlg ℚ (1 / 2) 3` satisfies all hypotheses
of `cor_2_alpha_square` with $a = \mathrm{axisA}$, $b = \mathrm{axisB}$, $\alpha = 1/2$, and
$\beta = 3$. -/
theorem cor_2_witness :
    Module.finrank ℚ (TwoDimAlphaAlg ℚ (1 / 2) 3) = 2 ∧
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({TwoDimAlphaAlg.axisA, TwoDimAlphaAlg.axisB} : Set (TwoDimAlphaAlg ℚ (1 / 2) 3)) ∧
    StarCondition (TwoDimAlphaAlg ℚ (1 / 2) 3) (1 / 2 : ℚ) 3
      (by norm_num) (by norm_num) (by norm_num) ∧
    (∀ ⦃c : TwoDimAlphaAlg ℚ (1 / 2) 3⦄,
      IsPrimitiveAxis
        (threeEigenFusionLaw (1 / 2 : ℚ) 3 (by norm_num) (by norm_num)
          (by norm_num)).toFusionLaw c →
      ∀ ⦃x y : TwoDimAlphaAlg ℚ (1 / 2) 3⦄,
        x ∈ eigenspace ℚ c (1 / 2) → y ∈ eigenspace ℚ c (1 / 2) → x * y ∈ eigenspace ℚ c 1) ∧
    (TwoDimAlphaAlg.axisA : TwoDimAlphaAlg ℚ (1 / 2) 3) * TwoDimAlphaAlg.axisB =
      (1 / 2 : ℚ) • (TwoDimAlphaAlg.axisA + TwoDimAlphaAlg.axisB) := by
  have hconv := prop_4_converse_alpha (K := ℚ) (α := (1 / 2 : ℚ)) (β := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hconv.2.2.1, hconv.1, hconv.2.1, fun c hc x y hx hy ↦ ?_, hconv.2.2.2⟩
  have hc_sum : c.c0 + c.c1 = 1 := by
    have hc_sq := hc.mul_self
    have hc0 := congrArg TwoDimAlphaAlg.c0 hc_sq
    have hc1 := congrArg TwoDimAlphaAlg.c1 hc_sq
    simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1] at hc0 hc1
    rcases mul_eq_zero.mp (by linear_combination hc0 - hc1 :
        (c.c0 - c.c1) * (c.c0 + c.c1 - 1) = 0) with heq | hsum1
    · have hcc : c.c0 = c.c1 := sub_eq_zero.mp heq
      rw [← hcc] at hc0
      have hc0_ne : c.c0 ≠ 0 := fun h0 ↦ hc.ne_zero (by ext <;> simp [h0, ← hcc])
      have hc0_half : c.c0 = 1 / 2 :=
        mul_left_cancel₀ hc0_ne (by linear_combination (1 / 2 : ℚ) * hc0)
      linear_combination 2 * hc0_half - hcc
    · exact sub_eq_zero.mp hsum1
  have hsum0 : ∀ z : TwoDimAlphaAlg ℚ (1 / 2) 3,
      z ∈ eigenspace ℚ c (1 / 2) → z.c0 + z.c1 = 0 := fun z hz ↦ by
    have hz' := (mem_eigenspace_iff ℚ).mp hz
    have hz0 := congrArg TwoDimAlphaAlg.c0 hz'
    have hz1 := congrArg TwoDimAlphaAlg.c1 hz'
    simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1, TwoDimAlphaAlg.smul_c0,
      TwoDimAlphaAlg.smul_c1, smul_eq_mul] at hz0 hz1
    have hmul : (c.c0 + c.c1 - 1 / 2) * (z.c0 + z.c1) = 0 := by
      linear_combination hz0 + hz1
    rw [hc_sum] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hx1 : x.c1 = -x.c0 := eq_neg_of_add_eq_zero_right (hsum0 x hx)
  have hy1 : y.c1 = -y.c0 := eq_neg_of_add_eq_zero_right (hsum0 y hy)
  have hxy0 : x * y = 0 := by
    ext <;> simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1,
      TwoDimAlphaAlg.zero_c0, TwoDimAlphaAlg.zero_c1, hx1, hy1] <;> ring
  rw [hxy0]; exact Submodule.zero_mem _

end TwoDimClassification

end Papers.arxiv_2410_02034
