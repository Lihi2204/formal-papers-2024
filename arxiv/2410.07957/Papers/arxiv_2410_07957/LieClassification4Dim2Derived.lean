module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification4LowDerived

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classification of Four-Dimensional Complex Lie Algebras with $\dim [L, L] = 2$

Constructive classification up to Lie algebra isomorphism of four-dimensional complex Lie algebras
$L$ whose derived ideal $[L, L]$ has complex dimension $2$ into the canonical `BurdeSteinhoff4`
model families of Burde and Steinhoff (1999, Lemma 3), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».derivedOne_abelian_of_finrank_two`: every complex Lie algebra whose
  first derived ideal $[L, L]$ has dimension $2$ has an abelian derived ideal.
* `Papers.«arxiv-2410.07957».exists_burdeSteinhoff4_of_finrank_derivedOne_two`: every
  four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 2$ is isomorphic to a
  canonical `BurdeSteinhoff4` model (`.g3`, `.g4`, `.g5 0`, `.g7 α 0` with $\alpha \ne 0$,
  `.abelianNilpExt`, or `.heisDiag 0`).

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

open LowDerived

/-! ### Part A: Abelianness of Two-Dimensional Derived Ideals -/

section AbelianDerivedTwo

private lemma linearIndependent_of_lie_ne_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {a b : L} (hab : ⁅a, b⁆ ≠ 0) : LinearIndependent ℂ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have ha : a = (-(c 0)⁻¹ * c 1) • b := by
      calc a = (c 0)⁻¹ • (c 0 • a) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = (c 0)⁻¹ • (-(c 1 • b)) := by rw [eq_neg_of_add_eq_zero_left hsum]
        _ = (-(c 0)⁻¹ * c 1) • b := by module
    apply hab; rw [ha, smul_lie, lie_self, smul_zero]
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hb : b = 0 := (smul_eq_zero.mp (by simpa [hc0] using hsum)).resolve_left h1
    apply hab; rw [hb, lie_zero]
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- Every complex Lie algebra whose derived ideal $[L, L]$ has complex dimension $2$ has an
abelian derived ideal ($[[L, L], [L, L]] = 0$). -/
theorem derivedOne_abelian_of_finrank_two {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 2) :
    ∀ u ∈ LieAlgebra.derivedSeries ℂ L 1, ∀ v ∈ LieAlgebra.derivedSeries ℂ L 1, ⁅u, v⁆ = 0 := by
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD' : Module.finrank ℂ D = 2 := hD
  by_contra! hnonab
  rcases hnonab with ⟨a, haD, b, hbD, hab_ne⟩
  let u₂ : L := ⁅a, b⁆
  have hu₂D : u₂ ∈ D := bracket_mem_derivedOne a b
  have hli_abD : LinearIndependent ℂ ![(⟨a, haD⟩ : D), ⟨b, hbD⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_of_lie_ne_zero hab_ne)) c
      (by simpa [Fin.sum_univ_two] using congr_arg Subtype.val hc)
  let bab := mkBasis2 hD' hli_abD
  have hpq := congr_arg Subtype.val (eq_repr_of_basis2 bab ⟨u₂, hu₂D⟩)
  simp only [bab, mkBasis2_zero, mkBasis2_one, Submodule.coe_add, Submodule.coe_smul_of_tower]
    at hpq
  set p : ℂ := bab.repr ⟨u₂, hu₂D⟩ 0
  set q : ℂ := bab.repr ⟨u₂, hu₂D⟩ 1
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h0; rcases h0 with ⟨hp0, hq0⟩
    apply hab_ne; rw [show ⁅a, b⁆ = u₂ from rfl, hpq, hp0, hq0, zero_smul, zero_smul, add_zero]
  have hau₂ : ⁅a, u₂⁆ = q • u₂ := by
    conv_lhs => rw [hpq]
    rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add]
  have hbu₂ : ⁅b, u₂⁆ = (-p) • u₂ := by
    conv_lhs => rw [hpq]
    rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, lie_comm_neg b a,
      smul_neg, neg_smul]
  have hex_u₁ : ∃ u₁ ∈ D, ⁅u₁, u₂⁆ = u₂ := by
    rcases hpq_ne with hp0 | hq0
    · refine ⟨(-p⁻¹) • b, D.smul_mem _ hbD, ?_⟩
      rw [smul_lie, hbu₂, smul_smul, neg_mul_neg, inv_mul_cancel₀ hp0, one_smul]
    · refine ⟨q⁻¹ • a, D.smul_mem _ haD, ?_⟩
      rw [smul_lie, hau₂, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  obtain ⟨u₁, hu₁D, hu₁u₂⟩ := hex_u₁
  have hli_uD : LinearIndependent ℂ ![(⟨u₁, hu₁D⟩ : D), ⟨u₂, hu₂D⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hu_ne : ⁅u₁, u₂⁆ ≠ 0 := by rw [hu₁u₂]; exact hab_ne
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_of_lie_ne_zero hu_ne)) c
      (by simpa [Fin.sum_univ_two] using congr_arg Subtype.val hc)
  let bu := mkBasis2 hD' hli_uD
  have hspan_u : ∀ v ∈ D, ∃ α β : ℂ, v = α • u₁ + β • u₂ := fun v hv ↦ by
    have hr := congr_arg Subtype.val (eq_repr_of_basis2 bu ⟨v, hv⟩)
    exact ⟨bu.repr ⟨v, hv⟩ 0, bu.repr ⟨v, hv⟩ 1, by simpa [bu] using hr⟩
  have hD_lie_mem : ∀ v ∈ D, ∀ w ∈ D, ∃ c : ℂ, ⁅v, w⁆ = c • u₂ := by
    intro v hv w hw
    obtain ⟨α₁, β₁, rfl⟩ := hspan_u v hv
    obtain ⟨α₂, β₂, rfl⟩ := hspan_u w hw
    refine ⟨α₁ * β₂ - β₁ * α₂, ?_⟩
    rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self,
      lie_comm_neg u₂ u₁, hu₁u₂]
    module
  have hZ_D : ∀ v ∈ D, ⁅v, u₁⁆ = 0 → ⁅v, u₂⁆ = 0 → v = 0 := by
    intro v hv hv1 hv2
    obtain ⟨α, β, rfl⟩ := hspan_u v hv
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, zero_add, lie_comm_neg u₂ u₁, hu₁u₂,
      smul_neg, neg_eq_zero] at hv1
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, hu₁u₂] at hv2
    have hα : α = 0 := (smul_eq_zero.mp hv2).resolve_right hab_ne
    have hβ : β = 0 := (smul_eq_zero.mp hv1).resolve_right hab_ne
    rw [hα, hβ, zero_smul, zero_smul, add_zero]
  have hdecomp : ∀ x : L, ∃ dx ∈ D, ⁅x - dx, u₁⁆ = 0 ∧ ⁅x - dx, u₂⁆ = 0 := by
    intro x
    obtain ⟨c₁, hc₁⟩ := hD_lie_mem ⁅x, u₁⁆ (bracket_mem_derivedOne x u₁) u₂ hu₂D
    obtain ⟨c₂, hc₂⟩ := hD_lie_mem u₁ hu₁D ⁅x, u₂⁆ (bracket_mem_derivedOne x u₂)
    have hxu₂_eq : ⁅x, u₂⁆ = (c₁ + c₂) • u₂ := by
      calc ⁅x, u₂⁆ = ⁅x, ⁅u₁, u₂⁆⁆ := by rw [hu₁u₂]
        _ = ⁅⁅x, u₁⁆, u₂⁆ + ⁅u₁, ⁅x, u₂⁆⁆ := LieRing.leibniz_lie x u₁ u₂
        _ = c₁ • u₂ + c₂ • u₂ := by rw [hc₁, hc₂]
        _ = (c₁ + c₂) • u₂ := (add_smul c₁ c₂ u₂).symm
    set lam : ℂ := c₁ + c₂
    obtain ⟨μ, ν, hxu₁_eq⟩ := hspan_u ⁅x, u₁⁆ (bracket_mem_derivedOne x u₁)
    have hjac' : lam • u₂ = (μ + lam) • u₂ := by
      calc lam • u₂ = ⁅x, ⁅u₁, u₂⁆⁆ := by rw [hu₁u₂, hxu₂_eq]
        _ = ⁅⁅x, u₁⁆, u₂⁆ + ⁅u₁, ⁅x, u₂⁆⁆ := LieRing.leibniz_lie x u₁ u₂
        _ = ⁅μ • u₁ + ν • u₂, u₂⁆ + ⁅u₁, lam • u₂⁆ := by rw [hxu₁_eq, hxu₂_eq]
        _ = (μ + lam) • u₂ := by
          rw [add_lie, smul_lie, smul_lie, lie_smul, lie_self, smul_zero, add_zero, hu₁u₂]
          dsimp only [lam]; module
    have hμ0 : μ = 0 := by
      have h0 : μ • u₂ = 0 := by
        calc μ • u₂ = (μ + lam) • u₂ - lam • u₂ := by module
          _ = 0 := sub_eq_zero.mpr hjac'.symm
      exact (smul_eq_zero.mp h0).resolve_right hab_ne
    rw [hμ0, zero_smul, zero_add] at hxu₁_eq
    refine ⟨lam • u₁ - ν • u₂, D.sub_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D), ?_, ?_⟩
    · rw [sub_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, zero_sub,
        lie_comm_neg u₂ u₁, hu₁u₂, smul_neg, neg_neg, hxu₁_eq, sub_self]
    · rw [sub_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, sub_zero,
        hu₁u₂, hxu₂_eq, sub_self]
  have hall_in_u₂ : D ≤ ℂ ∙ u₂ := by
    change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ ℂ ∙ u₂
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨dx, hdx, hzx1, hzx2⟩ := hdecomp x
    obtain ⟨dy, hdy, hzy1, hzy2⟩ := hdecomp y
    set zx : L := x - dx
    set zy : L := y - dy
    have hx_eq : x = dx + zx := by simp [zx]
    have hy_eq : y = dy + zy := by simp [zy]
    have hcomm_D : ∀ z : L, ⁅z, u₁⁆ = 0 → ⁅z, u₂⁆ = 0 → ∀ d ∈ D, ⁅z, d⁆ = 0 := by
      intro z hz1 hz2 d hd
      obtain ⟨α, β, rfl⟩ := hspan_u d hd
      rw [lie_add, lie_smul, lie_smul, hz1, hz2, smul_zero, smul_zero, add_zero]
    have hdx_zy : ⁅dx, zy⁆ = 0 := by
      rw [lie_comm_neg dx zy, hcomm_D zy hzy1 hzy2 dx hdx, neg_zero]
    have hzx_dy : ⁅zx, dy⁆ = 0 := hcomm_D zx hzx1 hzx2 dy hdy
    have hzx_zy : ⁅zx, zy⁆ = 0 := by
      apply hZ_D ⁅zx, zy⁆ (bracket_mem_derivedOne zx zy)
      · rw [lie_comm_neg ⁅zx, zy⁆ u₁, LieRing.leibniz_lie u₁ zx zy,
          lie_comm_neg u₁ zx, lie_comm_neg u₁ zy, hzx1, hzy1]
        simp
      · rw [lie_comm_neg ⁅zx, zy⁆ u₂, LieRing.leibniz_lie u₂ zx zy,
          lie_comm_neg u₂ zx, lie_comm_neg u₂ zy, hzx2, hzy2]
        simp
    obtain ⟨c, hc⟩ := hD_lie_mem dx hdx dy hdy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [hx_eq, hy_eq, add_lie, lie_add, lie_add, hdx_zy, hzx_dy, hzx_zy,
      add_zero, add_zero, add_zero, hc]
  have : FiniteDimensional ℂ D := Module.finite_of_finrank_pos (by omega)
  have h1 : Module.finrank ℂ (ℂ ∙ (⟨u₂, hu₂D⟩ : D)) = 1 :=
    finrank_span_singleton (fun h0 ↦ hab_ne (congr_arg Subtype.val h0))
  have hsubD : (⊤ : Submodule ℂ D) ≤ ℂ ∙ (⟨u₂, hu₂D⟩ : D) := by
    rintro ⟨v, hv⟩ _
    have hv' : v ∈ ℂ ∙ u₂ := hall_in_u₂ hv
    rw [Submodule.mem_span_singleton] at hv' ⊢
    obtain ⟨c, rfl⟩ := hv'
    exact ⟨c, rfl⟩
  have hle := Submodule.finrank_mono hsubD
  rw [finrank_top, hD', h1] at hle
  omega

end AbelianDerivedTwo

/-! ### Part B: Two-Dimensional Jordan Form and Commutant Lemmas -/

section JordanDimTwo

private lemma jordan_form_dim2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 2) (T : Module.End ℂ V) :
    (∃ (b : Module.Basis (Fin 2) ℂ V) (lam₁ lam₂ : ℂ),
      T (b 0) = lam₁ • b 0 ∧ T (b 1) = lam₂ • b 1) ∨
    (∃ (b : Module.Basis (Fin 2) ℂ V) (lam₁ : ℂ),
      T (b 0) = lam₁ • b 0 ∧ T (b 1) = b 0 + lam₁ • b 1) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨lam₁, hlam₁⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := hlam₁.exists_hasEigenvector
  have hu₁_eq : T u₁ = lam₁ • u₁ := Module.End.mem_eigenspace_iff.mp hu₁_mem
  obtain ⟨b₀, hb₀0⟩ := exists_basis2_extending hV hu₁_ne
  let v₂ : V := b₀ 1
  have hli₀ : LinearIndependent ℂ ![u₁, v₂] := by
    rw [← hb₀0]; exact basis2_linearIndependent b₀
  set a : ℂ := b₀.repr (T v₂) 0
  set lam₂ : ℂ := b₀.repr (T v₂) 1
  have hv₂_eq : T v₂ = a • u₁ + lam₂ • v₂ := by
    have hr := eq_repr_of_basis2 b₀ (T v₂)
    rwa [hb₀0] at hr
  by_cases hlam : lam₂ = lam₁
  · have hv₂_eq' : T v₂ = a • u₁ + lam₁ • v₂ := hlam ▸ hv₂_eq
    by_cases ha : a = 0
    · left
      refine ⟨b₀, lam₁, lam₁, by rw [hb₀0, hu₁_eq], ?_⟩
      change T v₂ = lam₁ • v₂
      rw [hv₂_eq', ha, zero_smul, zero_add]
    · right
      have hli_raw := linearIndependent_pair_of_det hli₀
        (a := 1) (b := 0) (c := 0) (d := a⁻¹) (by simp [ha])
      have hli' : LinearIndependent ℂ ![u₁, a⁻¹ • v₂] := by simpa using hli_raw
      let b := mkBasis2 hV hli'
      refine ⟨b, lam₁, ?_, ?_⟩
      · simp [b, hu₁_eq]
      · simp only [b, mkBasis2_zero, mkBasis2_one]
        rw [map_smul, hv₂_eq', smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_comm]
  · left
    let c : ℂ := (lam₂ - lam₁)⁻¹ * a
    have hli_raw := linearIndependent_pair_of_det hli₀
      (a := 1) (b := 0) (c := c) (d := 1) (by norm_num)
    have hli' : LinearIndependent ℂ ![u₁, c • u₁ + v₂] := by simpa using hli_raw
    let b := mkBasis2 hV hli'
    refine ⟨b, lam₁, lam₂, ?_, ?_⟩
    · simp [b, hu₁_eq]
    · simp only [b, mkBasis2_one]
      have hrel : c * lam₁ + a = lam₂ * c := by
        have hne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hlam
        have hmul : (lam₂ - lam₁) * c = a := by
          dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        linear_combination -hmul
      calc T (c • u₁ + v₂) = c • (lam₁ • u₁) + (a • u₁ + lam₂ • v₂) := by
            rw [map_add, map_smul, hu₁_eq, hv₂_eq]
        _ = (c * lam₁ + a) • u₁ + lam₂ • v₂ := by module
        _ = (lam₂ * c) • u₁ + lam₂ • v₂ := by rw [hrel]
        _ = lam₂ • (c • u₁ + v₂) := by module

private lemma commutant_of_diag_ne {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) {T S : Module.End ℂ V}
    (hcomm : ∀ u : V, T (S u) = S (T u)) {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (h0 : T (b 0) = lam₁ • b 0) (h1 : T (b 1) = lam₂ • b 1) :
    ∃ μ₁ μ₂ : ℂ, S (b 0) = μ₁ • b 0 ∧ S (b 1) = μ₂ • b 1 := by
  set s₀₀ : ℂ := b.repr (S (b 0)) 0
  set s₁₀ : ℂ := b.repr (S (b 0)) 1
  set s₀₁ : ℂ := b.repr (S (b 1)) 0
  set s₁₁ : ℂ := b.repr (S (b 1)) 1
  have hs0 : S (b 0) = s₀₀ • b 0 + s₁₀ • b 1 := eq_repr_of_basis2 b (S (b 0))
  have hs1 : S (b 1) = s₀₁ • b 0 + s₁₁ • b 1 := eq_repr_of_basis2 b (S (b 1))
  have hc0 : (s₀₀ * lam₁) • b 0 + (s₁₀ * lam₂) • b 1 =
      (lam₁ * s₀₀) • b 0 + (lam₁ * s₁₀) • b 1 := by
    calc (s₀₀ * lam₁) • b 0 + (s₁₀ * lam₂) • b 1
        = T (s₀₀ • b 0 + s₁₀ • b 1) := by
          rw [map_add, map_smul, map_smul, h0, h1, smul_smul, smul_smul]
      _ = S (T (b 0)) := by rw [← hs0, hcomm]
      _ = (lam₁ * s₀₀) • b 0 + (lam₁ * s₁₀) • b 1 := by
        rw [h0, map_smul, hs0, smul_add, smul_smul, smul_smul]
  have hs₁₀ : s₁₀ = 0 := by
    have h := (coeff_eq_of_basis2 b hc0).2
    have h' : (lam₁ - lam₂) * s₁₀ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)
  have hc1 : (s₀₁ * lam₁) • b 0 + (s₁₁ * lam₂) • b 1 =
      (lam₂ * s₀₁) • b 0 + (lam₂ * s₁₁) • b 1 := by
    calc (s₀₁ * lam₁) • b 0 + (s₁₁ * lam₂) • b 1
        = T (s₀₁ • b 0 + s₁₁ • b 1) := by
          rw [map_add, map_smul, map_smul, h0, h1, smul_smul, smul_smul]
      _ = S (T (b 1)) := by rw [← hs1, hcomm]
      _ = (lam₂ * s₀₁) • b 0 + (lam₂ * s₁₁) • b 1 := by
        rw [h1, map_smul, hs1, smul_add, smul_smul, smul_smul]
  have hs₀₁ : s₀₁ = 0 := by
    have h := (coeff_eq_of_basis2 b hc1).1
    have h' : (lam₁ - lam₂) * s₀₁ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)
  exact ⟨s₀₀, s₁₁, by rw [hs0, hs₁₀, zero_smul, add_zero],
    by rw [hs1, hs₀₁, zero_smul, zero_add]⟩

private lemma commutant_of_jordan {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) {T S : Module.End ℂ V}
    (hcomm : ∀ u : V, T (S u) = S (T u)) {lam₁ : ℂ}
    (h0 : T (b 0) = lam₁ • b 0) (h1 : T (b 1) = b 0 + lam₁ • b 1) :
    ∃ μ ν : ℂ, S (b 0) = μ • b 0 ∧ S (b 1) = ν • b 0 + μ • b 1 := by
  set s₀₀ : ℂ := b.repr (S (b 0)) 0
  set s₁₀ : ℂ := b.repr (S (b 0)) 1
  set s₀₁ : ℂ := b.repr (S (b 1)) 0
  set s₁₁ : ℂ := b.repr (S (b 1)) 1
  have hs0 : S (b 0) = s₀₀ • b 0 + s₁₀ • b 1 := eq_repr_of_basis2 b (S (b 0))
  have hs1 : S (b 1) = s₀₁ • b 0 + s₁₁ • b 1 := eq_repr_of_basis2 b (S (b 1))
  have hc0 : (s₀₀ * lam₁ + s₁₀) • b 0 + (s₁₀ * lam₁) • b 1 =
      (lam₁ * s₀₀) • b 0 + (lam₁ * s₁₀) • b 1 := by
    calc (s₀₀ * lam₁ + s₁₀) • b 0 + (s₁₀ * lam₁) • b 1
        = s₀₀ • (lam₁ • b 0) + s₁₀ • (b 0 + lam₁ • b 1) := by module
      _ = T (S (b 0)) := by rw [hs0, map_add, map_smul, map_smul, h0, h1]
      _ = S (T (b 0)) := hcomm (b 0)
      _ = (lam₁ * s₀₀) • b 0 + (lam₁ * s₁₀) • b 1 := by
        rw [h0, map_smul, hs0, smul_add, smul_smul, smul_smul]
  have hs₁₀ : s₁₀ = 0 := by
    have h := (coeff_eq_of_basis2 b hc0).1
    linear_combination h
  have hs0' : S (b 0) = s₀₀ • b 0 := by rw [hs0, hs₁₀, zero_smul, add_zero]
  have hc1 : (s₀₁ * lam₁ + s₁₁) • b 0 + (s₁₁ * lam₁) • b 1 =
      (s₀₀ + lam₁ * s₀₁) • b 0 + (lam₁ * s₁₁) • b 1 := by
    calc (s₀₁ * lam₁ + s₁₁) • b 0 + (s₁₁ * lam₁) • b 1
        = s₀₁ • (lam₁ • b 0) + s₁₁ • (b 0 + lam₁ • b 1) := by module
      _ = T (S (b 1)) := by rw [hs1, map_add, map_smul, map_smul, h0, h1]
      _ = S (T (b 1)) := hcomm (b 1)
      _ = S (b 0) + lam₁ • S (b 1) := by rw [h1, map_add, map_smul]
      _ = (s₀₀ + lam₁ * s₀₁) • b 0 + (lam₁ * s₁₁) • b 1 := by
        rw [hs0', hs1]; module
  have hs₁₁ : s₁₁ = s₀₀ := by
    have h := (coeff_eq_of_basis2 b hc1).1
    linear_combination h
  exact ⟨s₀₀, s₀₁, hs0', by rw [hs1, hs₁₁]⟩

private lemma injective_of_diag_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) {T : Module.End ℂ V} {lam₁ lam₂ : ℂ}
    (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0)
    (hb0 : T (b 0) = lam₁ • b 0) (hb1 : T (b 1) = lam₂ • b 1) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hrep := eq_repr_of_basis2 b u
  have hTu : (b.repr u 0 * lam₁) • b 0 + (b.repr u 1 * lam₂) • b 1 =
      (0 : ℂ) • b 0 + (0 : ℂ) • b 1 := by
    calc (b.repr u 0 * lam₁) • b 0 + (b.repr u 1 * lam₂) • b 1
        = T (b.repr u 0 • b 0 + b.repr u 1 • b 1) := by
          rw [map_add, map_smul, map_smul, hb0, hb1, smul_smul, smul_smul]
      _ = 0 := by rwa [← hrep]
      _ = (0 : ℂ) • b 0 + (0 : ℂ) • b 1 := by simp
  obtain ⟨c0, c1⟩ := coeff_eq_of_basis2 b hTu
  have r0 : b.repr u 0 = 0 := (mul_eq_zero.mp c0).resolve_right h₁
  have r1 : b.repr u 1 = 0 := (mul_eq_zero.mp c1).resolve_right h₂
  rw [Submodule.mem_bot, hrep, r0, r1, zero_smul, zero_smul, add_zero]

private lemma injective_of_jordan_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) {T : Module.End ℂ V} {lam₁ : ℂ} (h₁ : lam₁ ≠ 0)
    (hb0 : T (b 0) = lam₁ • b 0) (hb1 : T (b 1) = b 0 + lam₁ • b 1) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hrep := eq_repr_of_basis2 b u
  have hTu : (b.repr u 0 * lam₁ + b.repr u 1) • b 0 + (b.repr u 1 * lam₁) • b 1 =
      (0 : ℂ) • b 0 + (0 : ℂ) • b 1 := by
    calc (b.repr u 0 * lam₁ + b.repr u 1) • b 0 + (b.repr u 1 * lam₁) • b 1
        = b.repr u 0 • (lam₁ • b 0) + b.repr u 1 • (b 0 + lam₁ • b 1) := by module
      _ = T (b.repr u 0 • b 0 + b.repr u 1 • b 1) := by
          rw [map_add, map_smul, map_smul, hb0, hb1]
      _ = 0 := by rwa [← hrep]
      _ = (0 : ℂ) • b 0 + (0 : ℂ) • b 1 := by simp
  obtain ⟨c0, c1⟩ := coeff_eq_of_basis2 b hTu
  have r1 : b.repr u 1 = 0 := (mul_eq_zero.mp c1).resolve_right h₁
  have r0 : b.repr u 0 = 0 := by
    rw [r1, add_zero] at c0
    exact (mul_eq_zero.mp c0).resolve_right h₁
  rw [Submodule.mem_bot, hrep, r0, r1, zero_smul, zero_smul, add_zero]

end JordanDimTwo

/-! ### Part C: Dimension Two ($\dim_{\mathbb{C}} [L, L] = 2$) -/

section DimTwoDerived

private lemma exists_g3_of_indep_diag {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {D : Submodule ℂ L} (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D)
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) {w y' : L} (hwy' : ⁅w, y'⁆ = 0)
    (hdisj : ∀ p q : ℂ, p • w + q • y' ∈ D → p = 0 ∧ q = 0)
    (b : Module.Basis (Fin 2) ℂ D) {lam₁ lam₂ μ₁ μ₂ : ℂ} (hdet : lam₁ * μ₂ - lam₂ * μ₁ ≠ 0)
    (hw0 : adSubmodule hbr w (b 0) = lam₁ • b 0) (hw1 : adSubmodule hbr w (b 1) = lam₂ • b 1)
    (hy0 : adSubmodule hbr y' (b 0) = μ₁ • b 0) (hy1 : adSubmodule hbr y' (b 1) = μ₂ • b 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  set Δ : ℂ := lam₁ * μ₂ - lam₂ * μ₁
  let e₁ : L := (Δ⁻¹ * μ₂) • w + (-(Δ⁻¹ * lam₂)) • y'
  let e₃ : L := (-(Δ⁻¹ * μ₁)) • w + (Δ⁻¹ * lam₁) • y'
  have hdet_inv : (Δ⁻¹ * μ₂) * (Δ⁻¹ * lam₁) - (-(Δ⁻¹ * lam₂)) * (-(Δ⁻¹ * μ₁)) ≠ 0 := by
    have hcalc : (Δ⁻¹ * μ₂) * (Δ⁻¹ * lam₁) - (-(Δ⁻¹ * lam₂)) * (-(Δ⁻¹ * μ₁)) = Δ⁻¹ := by
      calc (Δ⁻¹ * μ₂) * (Δ⁻¹ * lam₁) - (-(Δ⁻¹ * lam₂)) * (-(Δ⁻¹ * μ₁))
          = Δ⁻¹ * (Δ⁻¹ * Δ) := by dsimp only [Δ]; ring
        _ = Δ⁻¹ := by rw [inv_mul_cancel₀ hdet, mul_one]
    rw [hcalc]
    exact inv_ne_zero hdet
  have hdisj' : ∀ p q : ℂ, p • e₁ + q • e₃ ∈ D → p = 0 ∧ q = 0 :=
    span_disjoint_of_det hdisj hdet_inv
  have hli4 : LinearIndependent ℂ ![e₁, (b 0 : L), e₃, (b 1 : L)] :=
    linearIndependent_four_swap12
      (linearIndependent_four_of_span_disjoint hdisj' (b 0).2 (b 1).2
        (basis2_coe_linearIndependent b))
  have hw_b0 : ⁅w, (b 0 : L)⁆ = lam₁ • (b 0 : L) := by simpa using congr_arg Subtype.val hw0
  have hw_b1 : ⁅w, (b 1 : L)⁆ = lam₂ • (b 1 : L) := by simpa using congr_arg Subtype.val hw1
  have hy_b0 : ⁅y', (b 0 : L)⁆ = μ₁ • (b 0 : L) := by simpa using congr_arg Subtype.val hy0
  have hy_b1 : ⁅y', (b 1 : L)⁆ = μ₂ • (b 1 : L) := by simpa using congr_arg Subtype.val hy1
  have he₁_e₃ : ⁅e₁, e₃⁆ = 0 := by
    dsimp only [e₁, e₃]
    rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self,
      lie_comm_neg y' w, hwy']
    simp
  have he₁_b0 : ⁅e₁, (b 0 : L)⁆ = (b 0 : L) := by
    have h1 : Δ⁻¹ * μ₂ * lam₁ + -(Δ⁻¹ * lam₂) * μ₁ = 1 := by
      calc Δ⁻¹ * μ₂ * lam₁ + -(Δ⁻¹ * lam₂) * μ₁ = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
        _ = 1 := inv_mul_cancel₀ hdet
    calc ⁅e₁, (b 0 : L)⁆ = (Δ⁻¹ * μ₂ * lam₁ + -(Δ⁻¹ * lam₂) * μ₁) • (b 0 : L) := by
          dsimp only [e₁]; rw [add_lie, smul_lie, smul_lie, hw_b0, hy_b0]; module
      _ = (b 0 : L) := by rw [h1, one_smul]
  have he₁_b1 : ⁅e₁, (b 1 : L)⁆ = 0 := by
    calc ⁅e₁, (b 1 : L)⁆ = (Δ⁻¹ * μ₂ * lam₂ + -(Δ⁻¹ * lam₂) * μ₂) • (b 1 : L) := by
          dsimp only [e₁]; rw [add_lie, smul_lie, smul_lie, hw_b1, hy_b1]; module
      _ = 0 := by
        have h0 : Δ⁻¹ * μ₂ * lam₂ + -(Δ⁻¹ * lam₂) * μ₂ = 0 := by ring
        rw [h0, zero_smul]
  have he₃_b0 : ⁅e₃, (b 0 : L)⁆ = 0 := by
    calc ⁅e₃, (b 0 : L)⁆ = (-(Δ⁻¹ * μ₁) * lam₁ + Δ⁻¹ * lam₁ * μ₁) • (b 0 : L) := by
          dsimp only [e₃]; rw [add_lie, smul_lie, smul_lie, hw_b0, hy_b0]; module
      _ = 0 := by
        have h0 : -(Δ⁻¹ * μ₁) * lam₁ + Δ⁻¹ * lam₁ * μ₁ = 0 := by ring
        rw [h0, zero_smul]
  have he₃_b1 : ⁅e₃, (b 1 : L)⁆ = (b 1 : L) := by
    have h1 : -(Δ⁻¹ * μ₁) * lam₂ + Δ⁻¹ * lam₁ * μ₂ = 1 := by
      calc -(Δ⁻¹ * μ₁) * lam₂ + Δ⁻¹ * lam₁ * μ₂ = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
        _ = 1 := inv_mul_cancel₀ hdet
    calc ⁅e₃, (b 1 : L)⁆ = (-(Δ⁻¹ * μ₁) * lam₂ + Δ⁻¹ * lam₁ * μ₂) • (b 1 : L) := by
          dsimp only [e₃]; rw [add_lie, smul_lie, smul_lie, hw_b1, hy_b1]; module
      _ = (b 1 : L) := by rw [h1, one_smul]
  refine ⟨.g3, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [he₁_b0]
  · simp [he₁_e₃]
  · simp [he₁_b1]
  · simp [lie_comm_neg (b 0 : L) e₃, he₃_b0]
  · simp [hab (b 0).1 (b 0).2 (b 1).1 (b 1).2]
  · simp [he₃_b1]

private lemma exists_heisDiag_zero_of_id_and_nilp {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {D : Submodule ℂ L}
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) {f₁ f₂ : L} (hf : ⁅f₁, f₂⁆ = 0)
    (hdisj : ∀ p q : ℂ, p • f₁ + q • f₂ ∈ D → p = 0 ∧ q = 0)
    (b : Module.Basis (Fin 2) ℂ D)
    (hf₁0 : ⁅f₁, (b 0 : L)⁆ = (b 0 : L)) (hf₁1 : ⁅f₁, (b 1 : L)⁆ = (b 1 : L))
    (hf₂0 : ⁅f₂, (b 0 : L)⁆ = 0) (hf₂1 : ⁅f₂, (b 1 : L)⁆ = (b 0 : L)) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have hdisj_neg : ∀ p q : ℂ, p • f₁ + q • (-f₂) ∈ D → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hpq' : p • f₁ + (-q) • f₂ ∈ D := by simpa using hpq
    obtain ⟨hp, hnq⟩ := hdisj p (-q) hpq'
    exact ⟨hp, neg_eq_zero.mp hnq⟩
  have hli4 : LinearIndependent ℂ ![f₁, (b 1 : L), -f₂, (b 0 : L)] :=
    linearIndependent_four_perm_heis
      (linearIndependent_four_of_span_disjoint hdisj_neg (b 0).2 (b 1).2
        (basis2_coe_linearIndependent b))
  refine ⟨.heisDiag 0, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [hf₁1]
  · simp [hf]
  · simp [hf₁0]
  · simp [lie_neg, lie_comm_neg (b 1 : L) f₂, hf₂1]
  · simp [hab (b 1).1 (b 1).2 (b 0).1 (b 0).2]
  · simp [neg_lie, hf₂0]

private lemma classification_of_injective_adDerived {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {D Q : Submodule ℂ L}
    (hD : Module.finrank ℂ D = 2) (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D)
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) (hQ : IsCompl D Q) (hQ_dim : Module.finrank ℂ Q = 2)
    {w : L} (hwQ : w ∈ Q) (hinj : Function.Injective (adSubmodule hbr w)) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ D := Module.finite_of_finrank_pos (by omega)
  have hwQ_ne : (⟨w, hwQ⟩ : Q) ≠ 0 := by
    intro h0
    have hw0 : w = 0 := congr_arg Subtype.val h0
    have hker : adSubmodule hbr w = 0 := by rw [hw0, map_zero]
    let bD := Module.finBasisOfFinrankEq ℂ D hD
    exact bD.ne_zero 0 (hinj (by rw [hker, LinearMap.zero_apply, map_zero]))
  obtain ⟨bQ, hbQ0⟩ := exists_basis2_extending hQ_dim hwQ_ne
  let y₀ : L := (bQ 1 : L)
  have hw_eq : (bQ 0 : L) = w := congr_arg Subtype.val hbQ0
  have hsurj : Function.Surjective (adSubmodule hbr w) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨d₀, hd₀⟩ := hsurj ⟨⁅w, y₀⁆, hbr w y₀⟩
  let y' : L := y₀ - (d₀ : L)
  have hwy' : ⁅w, y'⁆ = 0 := by
    dsimp only [y']
    rw [lie_sub, ← coe_adSubmodule_apply hbr w d₀, hd₀, sub_self]
  have hdisj : ∀ p q : ℂ, p • w + q • y' ∈ D → p = 0 ∧ q = 0 := by
    have hd0 := span_disjoint_of_compl_shift hQ bQ D.zero_mem d₀.2
    simpa [hw_eq, y'] using hd0
  have hcomm : ∀ u : D,
      adSubmodule hbr w (adSubmodule hbr y' u) = adSubmodule hbr y' (adSubmodule hbr w u) :=
    adSubmodule_comm hbr hab w y'
  rcases jordan_form_dim2 hD (adSubmodule hbr w) with
    ⟨b, lam₁, lam₂, hw0, hw1⟩ | ⟨b, lam₁, hw0, hw1⟩
  · have hlam₁ : lam₁ ≠ 0 := fun h0 ↦ b.ne_zero 0 <| hinj <| by
      rw [hw0, h0, zero_smul, map_zero]
    have hlam₂ : lam₂ ≠ 0 := fun h0 ↦ b.ne_zero 1 <| hinj <| by
      rw [hw1, h0, zero_smul, map_zero]
    by_cases hlam_eq : lam₁ = lam₂
    · subst hlam_eq
      have hw_id : ∀ u : D, adSubmodule hbr w u = lam₁ • u := fun u ↦ by
        rw [eq_repr_of_basis2 b u, map_add, map_smul, map_smul, hw0, hw1]; module
      rcases jordan_form_dim2 hD (adSubmodule hbr y') with
        ⟨b', μ₁, μ₂, hy0', hy1'⟩ | ⟨b', μ₁, hy0', hy1'⟩
      · by_cases hμ_eq : μ₁ = μ₂
        · subst hμ_eq
          let c : ℂ := lam₁⁻¹ * μ₁
          let e₁ : L := lam₁⁻¹ • w
          have hdisj' := span_disjoint_of_det hdisj
            (a := lam₁⁻¹) (b := 0) (c := -c) (d := 1) (by simp [hlam₁])
          have hli_raw := linearIndependent_four_of_span_disjoint hdisj'
            (b' 0).2 (b' 1).2 (basis2_coe_linearIndependent b')
          have hli4 : LinearIndependent ℂ ![e₁, (b' 0 : L), (b' 1 : L), y' - c • w] := by
            have hli_shuf : LinearIndependent ℂ ![e₁, y' - c • w, (b' 0 : L), (b' 1 : L)] := by
              convert hli_raw using 1
              ext i; fin_cases i <;> [simp [e₁]; (dsimp; module); rfl; rfl]
            rw [Fintype.linearIndependent_iff]
            intro k hk
            have hsum : k 0 • e₁ + k 3 • (y' - c • w) + k 1 • (b' 0 : L) +
                k 2 • (b' 1 : L) = 0 := by
              calc k 0 • e₁ + k 3 • (y' - c • w) + k 1 • (b' 0 : L) + k 2 • (b' 1 : L)
                  = k 0 • e₁ + k 1 • (b' 0 : L) + k 2 • (b' 1 : L) +
                    k 3 • (y' - c • w) := by abel
                _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hk
            have h0 := (Fintype.linearIndependent_iff.mp hli_shuf) ![k 0, k 3, k 1, k 2]
              (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
            intro i; fin_cases i
            · exact h0 0
            · exact h0 2
            · exact h0 3
            · exact h0 1
          have hw_b0' : ⁅w, (b' 0 : L)⁆ = lam₁ • (b' 0 : L) := by
            simpa using congr_arg Subtype.val (hw_id (b' 0))
          have hw_b1' : ⁅w, (b' 1 : L)⁆ = lam₁ • (b' 1 : L) := by
            simpa using congr_arg Subtype.val (hw_id (b' 1))
          have hy_b0' : ⁅y', (b' 0 : L)⁆ = μ₁ • (b' 0 : L) := by
            simpa using congr_arg Subtype.val hy0'
          have hy_b1' : ⁅y', (b' 1 : L)⁆ = μ₁ • (b' 1 : L) := by
            simpa using congr_arg Subtype.val hy1'
          have hcl : c * lam₁ = μ₁ := by
            dsimp only [c]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hlam₁, one_mul]
          refine ⟨.g7 1 0, Or.inl one_ne_zero, ⟨(lieEquivCoordLie4OfBasis
            (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
            ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
          · simp [e₁, smul_lie, hw_b0', smul_smul, inv_mul_cancel₀ hlam₁]
          · simp [e₁, smul_lie, hw_b1', smul_smul, inv_mul_cancel₀ hlam₁]
          · simp [e₁, smul_lie, lie_sub, lie_smul, lie_self, hwy']
          · simp [hab (b' 0).1 (b' 0).2 (b' 1).1 (b' 1).2]
          · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three]
            rw [lie_comm_neg (b' 0 : L) (y' - c • w), sub_lie, smul_lie, hy_b0', hw_b0',
              smul_smul, hcl, sub_self, neg_zero]; simp
          · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three]
            rw [lie_comm_neg (b' 1 : L) (y' - c • w), sub_lie, smul_lie, hy_b1', hw_b1',
              smul_smul, hcl, sub_self, neg_zero]; simp
        · have hdet : lam₁ * μ₂ - lam₁ * μ₁ ≠ 0 := by
            have hsub : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ_eq)
            rw [← mul_sub]; exact mul_ne_zero hlam₁ hsub
          exact exists_g3_of_indep_diag hdim hbr hab hwy' hdisj b' hdet
            (hw_id (b' 0)) (hw_id (b' 1)) hy0' hy1'
      · let f₁ : L := lam₁⁻¹ • w + (0 : ℂ) • y'
        let f₂ : L := (-(μ₁ * lam₁⁻¹)) • w + (1 : ℂ) • y'
        have hdisj' : ∀ p q : ℂ, p • f₁ + q • f₂ ∈ D → p = 0 ∧ q = 0 :=
          span_disjoint_of_det (a := lam₁⁻¹) (b := 0) (c := -(μ₁ * lam₁⁻¹)) (d := 1) hdisj
            (by simp [hlam₁])
        have hw_b0' : ⁅w, (b' 0 : L)⁆ = lam₁ • (b' 0 : L) := by
          simpa using congr_arg Subtype.val (hw_id (b' 0))
        have hw_b1' : ⁅w, (b' 1 : L)⁆ = lam₁ • (b' 1 : L) := by
          simpa using congr_arg Subtype.val (hw_id (b' 1))
        have hy_b0' : ⁅y', (b' 0 : L)⁆ = μ₁ • (b' 0 : L) := by
          simpa using congr_arg Subtype.val hy0'
        have hy_b1' : ⁅y', (b' 1 : L)⁆ = (b' 0 : L) + μ₁ • (b' 1 : L) := by
          simpa using congr_arg Subtype.val hy1'
        refine exists_heisDiag_zero_of_id_and_nilp hdim hab ?_ hdisj' b' ?_ ?_ ?_ ?_
        · dsimp only [f₁, f₂]
          rw [zero_smul, add_zero, one_smul, smul_lie, lie_add, lie_smul, lie_self,
            hwy', smul_zero, add_zero, smul_zero]
        · dsimp only [f₁]; rw [zero_smul, add_zero, smul_lie, hw_b0', smul_smul,
            inv_mul_cancel₀ hlam₁, one_smul]
        · dsimp only [f₁]; rw [zero_smul, add_zero, smul_lie, hw_b1', smul_smul,
            inv_mul_cancel₀ hlam₁, one_smul]
        · dsimp only [f₂]; rw [one_smul, add_lie, smul_lie, hw_b0', hy_b0', smul_smul,
            neg_mul, mul_assoc, inv_mul_cancel₀ hlam₁, mul_one]; module
        · dsimp only [f₂]; rw [one_smul, add_lie, smul_lie, hw_b1', hy_b1', smul_smul,
            neg_mul, mul_assoc, inv_mul_cancel₀ hlam₁, mul_one]; module
    · obtain ⟨μ₁, μ₂, hy0, hy1⟩ := commutant_of_diag_ne b hcomm hlam_eq hw0 hw1
      by_cases hdet : lam₁ * μ₂ - lam₂ * μ₁ = 0
      · let c : ℂ := lam₁⁻¹ * μ₁
        let α : ℂ := lam₁⁻¹ * lam₂
        have hα_ne : α ≠ 0 := mul_ne_zero (inv_ne_zero hlam₁) hlam₂
        have hcl1 : c * lam₁ = μ₁ := by
          dsimp only [c]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hlam₁, one_mul]
        have hcl2 : c * lam₂ = μ₂ := by
          dsimp only [c]
          have h1 : lam₁ * μ₂ = lam₂ * μ₁ := sub_eq_zero.mp hdet
          calc lam₁⁻¹ * μ₁ * lam₂ = lam₁⁻¹ * (lam₂ * μ₁) := by ring
            _ = lam₁⁻¹ * (lam₁ * μ₂) := by rw [← h1]
            _ = μ₂ := by rw [← mul_assoc, inv_mul_cancel₀ hlam₁, one_mul]
        let e₁ : L := lam₁⁻¹ • w
        have hdisj' := span_disjoint_of_det hdisj
          (a := lam₁⁻¹) (b := 0) (c := -c) (d := 1) (by simp [hlam₁])
        have hli_raw := linearIndependent_four_of_span_disjoint hdisj'
          (b 0).2 (b 1).2 (basis2_coe_linearIndependent b)
        have hli4 : LinearIndependent ℂ ![e₁, (b 0 : L), (b 1 : L), y' - c • w] := by
          have hli_shuf : LinearIndependent ℂ ![e₁, y' - c • w, (b 0 : L), (b 1 : L)] := by
            convert hli_raw using 1
            ext i; fin_cases i <;> [simp [e₁]; (dsimp; module); rfl; rfl]
          rw [Fintype.linearIndependent_iff]
          intro k hk
          have hsum : k 0 • e₁ + k 3 • (y' - c • w) + k 1 • (b 0 : L) +
              k 2 • (b 1 : L) = 0 := by
            calc k 0 • e₁ + k 3 • (y' - c • w) + k 1 • (b 0 : L) + k 2 • (b 1 : L)
                = k 0 • e₁ + k 1 • (b 0 : L) + k 2 • (b 1 : L) +
                  k 3 • (y' - c • w) := by abel
              _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hk
          have h0 := (Fintype.linearIndependent_iff.mp hli_shuf) ![k 0, k 3, k 1, k 2]
            (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
          intro i; fin_cases i
          · exact h0 0
          · exact h0 2
          · exact h0 3
          · exact h0 1
        have hw_b0 : ⁅w, (b 0 : L)⁆ = lam₁ • (b 0 : L) := by
          simpa using congr_arg Subtype.val hw0
        have hw_b1 : ⁅w, (b 1 : L)⁆ = lam₂ • (b 1 : L) := by
          simpa using congr_arg Subtype.val hw1
        have hy_b0 : ⁅y', (b 0 : L)⁆ = μ₁ • (b 0 : L) := by
          simpa using congr_arg Subtype.val hy0
        have hy_b1 : ⁅y', (b 1 : L)⁆ = μ₂ • (b 1 : L) := by
          simpa using congr_arg Subtype.val hy1
        refine ⟨.g7 α 0, Or.inl hα_ne, ⟨(lieEquivCoordLie4OfBasis
          (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
          ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
        · simp [e₁, smul_lie, hw_b0, smul_smul, inv_mul_cancel₀ hlam₁]
        · simp [e₁, α, smul_lie, hw_b1, smul_smul]
        · simp [e₁, smul_lie, lie_sub, lie_smul, lie_self, hwy']
        · simp [hab (b 0).1 (b 0).2 (b 1).1 (b 1).2]
        · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three]
          rw [lie_comm_neg (b 0 : L) (y' - c • w), sub_lie, smul_lie, hy_b0, hw_b0,
            smul_smul, hcl1, sub_self, neg_zero]; simp
        · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three]
          rw [lie_comm_neg (b 1 : L) (y' - c • w), sub_lie, smul_lie, hy_b1, hw_b1,
            smul_smul, hcl2, sub_self, neg_zero]; simp
      · exact exists_g3_of_indep_diag hdim hbr hab hwy' hdisj b hdet hw0 hw1 hy0 hy1
  · have hlam₁ : lam₁ ≠ 0 := fun h0 ↦ b.ne_zero 0 <| hinj <| by
      rw [hw0, h0, zero_smul, map_zero]
    obtain ⟨μ, ν, hy0, hy1⟩ := commutant_of_jordan b hcomm hw0 hw1
    have hw_b0 : ⁅w, (b 0 : L)⁆ = lam₁ • (b 0 : L) := by simpa using congr_arg Subtype.val hw0
    have hw_b1 : ⁅w, (b 1 : L)⁆ = (b 0 : L) + lam₁ • (b 1 : L) := by
      simpa using congr_arg Subtype.val hw1
    have hy_b0 : ⁅y', (b 0 : L)⁆ = μ • (b 0 : L) := by simpa using congr_arg Subtype.val hy0
    have hy_b1 : ⁅y', (b 1 : L)⁆ = ν • (b 0 : L) + μ • (b 1 : L) := by
      simpa using congr_arg Subtype.val hy1
    by_cases hdet : lam₁ * ν - μ = 0
    · have hνl : ν * lam₁ = μ := by linear_combination hdet
      let e₁ : L := lam₁⁻¹ • w
      let e₂ : L := lam₁⁻¹ • (b 0 : L)
      let e₃ : L := (b 1 : L)
      let e₄ : L := y' - ν • w
      have hdisj' := span_disjoint_of_det hdisj
        (a := lam₁⁻¹) (b := 0) (c := -ν) (d := 1) (by simp [hlam₁])
      have hli_D' : LinearIndependent ℂ ![e₂, e₃] := by
        have hraw := linearIndependent_pair_of_det (basis2_coe_linearIndependent b)
          (a := lam₁⁻¹) (b := 0) (c := 0) (d := 1) (by simp [hlam₁])
        simpa [e₂, e₃] using hraw
      have hli_raw := linearIndependent_four_of_span_disjoint hdisj'
        (D.smul_mem lam₁⁻¹ (b 0).2) (b 1).2 hli_D'
      have hli4 : LinearIndependent ℂ ![e₁, e₂, e₃, e₄] := by
        have hli_shuf : LinearIndependent ℂ ![e₁, e₄, e₂, e₃] := by
          convert hli_raw using 1
          ext i; fin_cases i <;> [simp [e₁]; (dsimp [e₄]; module); rfl; rfl]
        rw [Fintype.linearIndependent_iff]
        intro k hk
        have hsum : k 0 • e₁ + k 3 • e₄ + k 1 • e₂ + k 2 • e₃ = 0 := by
          calc k 0 • e₁ + k 3 • e₄ + k 1 • e₂ + k 2 • e₃
              = k 0 • e₁ + k 1 • e₂ + k 2 • e₃ + k 3 • e₄ := by abel
            _ = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hk
        have h0 := (Fintype.linearIndependent_iff.mp hli_shuf) ![k 0, k 3, k 1, k 2]
          (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
        intro i; fin_cases i
        · exact h0 0
        · exact h0 2
        · exact h0 3
        · exact h0 1
      refine ⟨.g5 0, trivial, ⟨(lieEquivCoordLie4OfBasis
        (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
        ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
      · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three,
          zero_smul, one_smul, add_zero, zero_add]
        dsimp only [e₁, e₂]
        rw [smul_lie, lie_smul, hw_b0, smul_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ hlam₁, mul_one]
      · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three,
          zero_smul, one_smul, add_zero, zero_add]
        dsimp only [e₁, e₂, e₃]
        rw [smul_lie, hw_b1, smul_add, smul_smul, inv_mul_cancel₀ hlam₁, one_smul]
      · simp [e₁, e₄, smul_lie, lie_sub, lie_smul, lie_self, hwy']
      · simp [hab e₂ (D.smul_mem lam₁⁻¹ (b 0).2) e₃ (b 1).2]
      · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three,
          zero_smul, add_zero]
        dsimp only [e₂, e₄]
        rw [lie_comm_neg (lam₁⁻¹ • (b 0 : L)) (y' - ν • w), lie_smul, sub_lie, smul_lie,
          hy_b0, hw_b0, smul_smul, hνl, sub_self, smul_zero, neg_zero]
      · simp only [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three,
          zero_smul, add_zero]
        dsimp only [e₃, e₄]
        have he₄_b1 : ⁅y' - ν • w, (b 1 : L)⁆ = 0 := by
          rw [sub_lie, smul_lie, hy_b1, hw_b1, ← hνl]; module
        rw [lie_comm_neg (b 1 : L) (y' - ν • w), he₄_b1, neg_zero]
    · set Δ : ℂ := lam₁ * ν - μ
      let f₁ : L := (Δ⁻¹ * ν) • w + (-Δ⁻¹) • y'
      let f₂ : L := (-(Δ⁻¹ * μ)) • w + (Δ⁻¹ * lam₁) • y'
      have hdet_inv : (Δ⁻¹ * ν) * (Δ⁻¹ * lam₁) - (-Δ⁻¹) * (-(Δ⁻¹ * μ)) ≠ 0 := by
        have hcalc : (Δ⁻¹ * ν) * (Δ⁻¹ * lam₁) - (-Δ⁻¹) * (-(Δ⁻¹ * μ)) = Δ⁻¹ := by
          calc (Δ⁻¹ * ν) * (Δ⁻¹ * lam₁) - (-Δ⁻¹) * (-(Δ⁻¹ * μ))
              = Δ⁻¹ * (Δ⁻¹ * Δ) := by dsimp only [Δ]; ring
            _ = Δ⁻¹ := by rw [inv_mul_cancel₀ hdet, mul_one]
        rw [hcalc]; exact inv_ne_zero hdet
      have hdisj' : ∀ p q : ℂ, p • f₁ + q • f₂ ∈ D → p = 0 ∧ q = 0 :=
        span_disjoint_of_det hdisj hdet_inv
      refine exists_heisDiag_zero_of_id_and_nilp hdim hab ?_ hdisj' b ?_ ?_ ?_ ?_
      · dsimp only [f₁, f₂]
        rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
          lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self,
          lie_comm_neg y' w, hwy']; simp
      · have h1 : Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ = 1 := by
          calc Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
            _ = 1 := inv_mul_cancel₀ hdet
        calc ⁅f₁, (b 0 : L)⁆ = (Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ) • (b 0 : L) := by
              dsimp only [f₁]; rw [add_lie, smul_lie, smul_lie, hw_b0, hy_b0]; module
          _ = (b 0 : L) := by rw [h1, one_smul]
      · have h0 : Δ⁻¹ * ν + -Δ⁻¹ * ν = 0 := by ring
        have h1 : Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ = 1 := by
          calc Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
            _ = 1 := inv_mul_cancel₀ hdet
        calc ⁅f₁, (b 1 : L)⁆ = (Δ⁻¹ * ν + -Δ⁻¹ * ν) • (b 0 : L) +
              (Δ⁻¹ * ν * lam₁ + -Δ⁻¹ * μ) • (b 1 : L) := by
              dsimp only [f₁]; rw [add_lie, smul_lie, smul_lie, hw_b1, hy_b1]; module
          _ = (b 1 : L) := by rw [h0, h1, zero_smul, zero_add, one_smul]
      · have h0 : -(Δ⁻¹ * μ) * lam₁ + Δ⁻¹ * lam₁ * μ = 0 := by ring
        calc ⁅f₂, (b 0 : L)⁆ = (-(Δ⁻¹ * μ) * lam₁ + Δ⁻¹ * lam₁ * μ) • (b 0 : L) := by
              dsimp only [f₂]; rw [add_lie, smul_lie, smul_lie, hw_b0, hy_b0]; module
          _ = 0 := by rw [h0, zero_smul]
      · have h1 : -(Δ⁻¹ * μ) + Δ⁻¹ * lam₁ * ν = 1 := by
          calc -(Δ⁻¹ * μ) + Δ⁻¹ * lam₁ * ν = Δ⁻¹ * Δ := by dsimp only [Δ]; ring
            _ = 1 := inv_mul_cancel₀ hdet
        have h0 : -(Δ⁻¹ * μ) * lam₁ + Δ⁻¹ * lam₁ * μ = 0 := by ring
        calc ⁅f₂, (b 1 : L)⁆ = (-(Δ⁻¹ * μ) + Δ⁻¹ * lam₁ * ν) • (b 0 : L) +
              (-(Δ⁻¹ * μ) * lam₁ + Δ⁻¹ * lam₁ * μ) • (b 1 : L) := by
              dsimp only [f₂]; rw [add_lie, smul_lie, smul_lie, hw_b1, hy_b1]; module
          _ = (b 0 : L) := by rw [h1, h0, one_smul, zero_smul, add_zero]

private lemma classification_of_noninjective_diag {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {D Q : Submodule ℂ L}
    (hD_eq : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = D)
    (hD : Module.finrank ℂ D = 2) (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D)
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) (hQ : IsCompl D Q) (hQ_dim : Module.finrank ℂ Q = 2)
    (hnot_inj : ∀ x ∈ Q, ¬ Function.Injective (adSubmodule hbr x))
    {w : L} (hwQ : w ∈ Q) (b : Module.Basis (Fin 2) ℂ D) {lam : ℂ} (hlam : lam ≠ 0)
    (hw0 : adSubmodule hbr w (b 0) = 0) (hw1 : adSubmodule hbr w (b 1) = lam • b 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  let e₁ : L := lam⁻¹ • w
  have he₁Q : e₁ ∈ Q := Q.smul_mem lam⁻¹ hwQ
  have he₁_0 : adSubmodule hbr e₁ (b 0) = 0 := by
    rw [map_smul, LinearMap.smul_apply, hw0, smul_zero]
  have he₁_1 : adSubmodule hbr e₁ (b 1) = b 1 := by
    rw [map_smul, LinearMap.smul_apply, hw1, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have he₁Q_ne : (⟨e₁, he₁Q⟩ : Q) ≠ 0 := by
    intro h0
    have he0 : e₁ = 0 := congr_arg Subtype.val h0
    have hb1_0 : b 1 = 0 := by rw [← he₁_1, he0, map_zero, LinearMap.zero_apply]
    exact b.ne_zero 1 hb1_0
  obtain ⟨bQ, hbQ0⟩ := exists_basis2_extending hQ_dim he₁Q_ne
  let z₀ : L := (bQ 1 : L)
  have hbQ0_coe : (bQ 0 : L) = e₁ := congr_arg Subtype.val hbQ0
  have he₁_1' : adSubmodule hbr e₁ (b 1) = (1 : ℂ) • b 1 := by rw [one_smul]; exact he₁_1
  have he₁_0' : adSubmodule hbr e₁ (b 0) = (0 : ℂ) • b 0 := by rw [zero_smul]; exact he₁_0
  obtain ⟨μ, ν, hz₀0, hz₀1⟩ := commutant_of_diag_ne b (adSubmodule_comm hbr hab e₁ z₀)
    zero_ne_one he₁_0' he₁_1'
  have hμ0 : μ = 0 := by
    by_contra hμ_ne
    let t : ℂ := if ν = -1 then 2 else 1
    have ht_ne : t ≠ 0 := by dsimp [t]; split_ifs <;> norm_num
    have h1t : 1 + t * ν ≠ 0 := by
      dsimp [t]
      split_ifs with hν
      · rw [hν]; norm_num
      · intro h0
        apply hν; linear_combination h0
    have hw'_Q : e₁ + t • z₀ ∈ Q := Q.add_mem he₁Q (Q.smul_mem t (bQ 1).2)
    have hinj' : Function.Injective (adSubmodule hbr (e₁ + t • z₀)) := by
      refine injective_of_diag_ne_zero b (mul_ne_zero ht_ne hμ_ne) h1t ?_ ?_
      · rw [map_add, LinearMap.add_apply, he₁_0, map_smul, LinearMap.smul_apply, hz₀0,
          zero_add, smul_smul]
      · rw [map_add, LinearMap.add_apply, he₁_1, map_smul, LinearMap.smul_apply, hz₀1,
          smul_smul]; module
    exact hnot_inj (e₁ + t • z₀) hw'_Q hinj'
  rw [hμ0, zero_smul] at hz₀0
  let u₃ : L := (b 0 : L)
  let u₄ : L := (b 1 : L)
  let z₁ : L := z₀ - ν • e₁
  have hz₁_u₃ : ⁅z₁, u₃⁆ = 0 := by
    dsimp only [z₁, u₃]
    rw [sub_lie, smul_lie, ← coe_adSubmodule_apply hbr z₀ (b 0),
      ← coe_adSubmodule_apply hbr e₁ (b 0), hz₀0, he₁_0]; simp
  have hz₁_u₄ : ⁅z₁, u₄⁆ = 0 := by
    dsimp only [z₁, u₄]
    rw [sub_lie, smul_lie, ← coe_adSubmodule_apply hbr z₀ (b 1),
      ← coe_adSubmodule_apply hbr e₁ (b 1), hz₀1, he₁_1]; simp
  have he₁_u₃ : ⁅e₁, u₃⁆ = 0 := by
    dsimp only [u₃]; rw [← coe_adSubmodule_apply hbr e₁ (b 0), he₁_0]; simp
  have he₁_u₄ : ⁅e₁, u₄⁆ = u₄ := by
    dsimp only [u₄]; rw [← coe_adSubmodule_apply hbr e₁ (b 1), he₁_1]
  set c₃ : ℂ := b.repr ⟨⁅e₁, z₁⁆, hbr e₁ z₁⟩ 0
  set c₄ : ℂ := b.repr ⟨⁅e₁, z₁⁆, hbr e₁ z₁⟩ 1
  have he₁_z₁ : ⁅e₁, z₁⁆ = c₃ • u₃ + c₄ • u₄ := coe_eq_repr_of_basis2 b (hbr e₁ z₁)
  let z₂ : L := z₁ - c₄ • u₄
  have he₁_z₂ : ⁅e₁, z₂⁆ = c₃ • u₃ := by
    dsimp only [z₂]; rw [lie_sub, lie_smul, he₁_z₁, he₁_u₄]; module
  have hz₂_u₃ : ⁅z₂, u₃⁆ = 0 := by
    dsimp only [z₂]; rw [sub_lie, smul_lie, hz₁_u₃, hab u₄ (b 1).2 u₃ (b 0).2, smul_zero, sub_zero]
  have hz₂_u₄ : ⁅z₂, u₄⁆ = 0 := by
    dsimp only [z₂]; rw [sub_lie, smul_lie, hz₁_u₄, lie_self, smul_zero, sub_zero]
  have hdisj_ez₀ : ∀ p q : ℂ, p • e₁ + q • (z₀ - c₄ • u₄) ∈ D → p = 0 ∧ q = 0 := by
    have hd := span_disjoint_of_compl_shift hQ bQ D.zero_mem (D.smul_mem c₄ (b 1).2)
    simpa [hbQ0_coe] using hd
  have hdisj_ez₂ : ∀ p q : ℂ, p • e₁ + q • z₂ ∈ D → p = 0 ∧ q = 0 := by
    have hd := span_disjoint_of_det hdisj_ez₀ (a := 1) (b := 0) (c := -ν) (d := 1) (by norm_num)
    intro p q hpq
    refine hd p q ?_
    convert hpq using 1
    dsimp only [z₂, z₁]; module
  have hc₃_ne : c₃ ≠ 0 := by
    intro hc₃0
    have hli_temp := linearIndependent_four_of_span_disjoint hdisj_ez₂ (b 0).2 (b 1).2
      (basis2_coe_linearIndependent b)
    let bt := mkBasis4 hdim hli_temp
    have hspan := hD_eq.symm.trans (derivedOne_eq_span_of_basis4 bt)
    have he₁_z₂0 : ⁅e₁, z₂⁆ = 0 := by rw [he₁_z₂, hc₃0, zero_smul]
    rw [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three] at hspan
    change D = Submodule.span ℂ {⁅e₁, z₂⁆, ⁅e₁, u₃⁆, ⁅e₁, u₄⁆, ⁅z₂, u₃⁆, ⁅z₂, u₄⁆, ⁅u₃, u₄⁆}
      at hspan
    rw [he₁_z₂0, he₁_u₃, he₁_u₄, hz₂_u₃, hz₂_u₄, hab u₃ (b 0).2 u₄ (b 1).2] at hspan
    have hle_u4 : D ≤ ℂ ∙ u₄ := by
      rw [hspan, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [exact Submodule.zero_mem _; exact Submodule.zero_mem _;
         exact Submodule.mem_span_singleton_self u₄; exact Submodule.zero_mem _;
         exact Submodule.zero_mem _; exact Submodule.zero_mem _]
    have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
    have hle := Submodule.finrank_mono hle_u4
    have h1 : Module.finrank ℂ (ℂ ∙ u₄) ≤ 1 := finrank_span_singleton_le_one u₄
    omega
  let e₂ : L := c₃⁻¹ • z₂
  have hdisj_ee₂ : ∀ p q : ℂ, p • e₁ + q • e₂ ∈ D → p = 0 ∧ q = 0 := by
    have hd := span_disjoint_of_det hdisj_ez₂
      (a := 1) (b := 0) (c := 0) (d := c₃⁻¹) (by simp [hc₃_ne])
    intro p q hpq; refine hd p q ?_; simpa [e₂] using hpq
  have hli4 : LinearIndependent ℂ ![e₁, e₂, u₃, u₄] :=
    linearIndependent_four_of_span_disjoint hdisj_ee₂ (b 0).2 (b 1).2
      (basis2_coe_linearIndependent b)
  refine ⟨.abelianNilpExt, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [e₂, lie_smul, he₁_z₂, smul_smul, inv_mul_cancel₀ hc₃_ne]
  · simp [he₁_u₃]
  · simp [he₁_u₄]
  · simp [e₂, smul_lie, hz₂_u₃]
  · simp [e₂, smul_lie, hz₂_u₄]
  · simp [hab u₃ (b 0).2 u₄ (b 1).2]

private lemma classification_of_all_nilpotent {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) {D Q : Submodule ℂ L}
    (hD_eq : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = D)
    (hD : Module.finrank ℂ D = 2) (hbr : ∀ x y : L, ⁅x, y⁆ ∈ D)
    (hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0) (hQ : IsCompl D Q) (hQ_dim : Module.finrank ℂ Q = 2)
    (hnot_inj : ∀ x ∈ Q, ¬ Function.Injective (adSubmodule hbr x))
    (hnot_diag : ¬ ∃ w ∈ Q, ∃ (b : Module.Basis (Fin 2) ℂ D) (lam : ℂ),
        lam ≠ 0 ∧ adSubmodule hbr w (b 0) = 0 ∧ adSubmodule hbr w (b 1) = lam • b 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have hnilp : ∀ w ∈ Q, adSubmodule hbr w = 0 ∨
      ∃ b : Module.Basis (Fin 2) ℂ D,
        adSubmodule hbr w (b 0) = 0 ∧ adSubmodule hbr w (b 1) = b 0 := by
    intro w hwQ
    rcases jordan_form_dim2 hD (adSubmodule hbr w) with
      ⟨b, lam₁, lam₂, hw0, hw1⟩ | ⟨b, lam₁, hw0, hw1⟩
    · have h12_zero : lam₁ = 0 ∨ lam₂ = 0 := by
        by_contra! hboth
        exact hnot_inj w hwQ (injective_of_diag_ne_zero b hboth.1 hboth.2 hw0 hw1)
      rcases h12_zero with rfl | rfl
      · by_cases h2 : lam₂ = 0
        · subst h2; left
          ext u; simp only [LinearMap.zero_apply]
          rw [eq_repr_of_basis2 b u, map_add, map_smul, map_smul, hw0, hw1]; simp
        · exact False.elim (hnot_diag ⟨w, hwQ, b, lam₂, h2, by simpa using hw0, hw1⟩)
      · by_cases h1 : lam₁ = 0
        · subst h1; left
          ext u; simp only [LinearMap.zero_apply]
          rw [eq_repr_of_basis2 b u, map_add, map_smul, map_smul, hw0, hw1]; simp
        · have hli_sw : LinearIndependent ℂ ![b 1, b 0] := by
            have hr := linearIndependent_pair_of_det (basis2_linearIndependent b)
              (a := 0) (b := 1) (c := 1) (d := 0) (by norm_num)
            simpa using hr
          let b_swap := mkBasis2 hD hli_sw
          exact False.elim (hnot_diag ⟨w, hwQ, b_swap, lam₁, h1,
            by rw [show b_swap 0 = b 1 from mkBasis2_zero hD hli_sw, hw1, zero_smul],
            by rw [show b_swap 1 = b 0 from mkBasis2_one hD hli_sw, hw0]⟩)
    · have hlam0 : lam₁ = 0 := by
        by_contra hne
        exact hnot_inj w hwQ (injective_of_jordan_ne_zero b hne hw0 hw1)
      subst hlam0
      right
      exact ⟨b, by simpa using hw0, by simpa using hw1⟩
  have hex_e₁ : ∃ e₁ ∈ Q, adSubmodule hbr e₁ ≠ 0 := by
    by_contra! hall0
    let bQ := Module.finBasisOfFinrankEq ℂ Q hQ_dim
    let bD := Module.finBasisOfFinrankEq ℂ D hD
    have hdisj := span_disjoint_of_compl_shift hQ bQ D.zero_mem D.zero_mem
    have hdisj' : ∀ p q : ℂ, p • (bQ 0 : L) + q • (bQ 1 : L) ∈ D → p = 0 ∧ q = 0 := by
      simpa using hdisj
    have hli4 := linearIndependent_four_of_span_disjoint hdisj' (bD 0).2 (bD 1).2
      (basis2_coe_linearIndependent bD)
    let bt := mkBasis4 hdim hli4
    have hspan := hD_eq.symm.trans (derivedOne_eq_span_of_basis4 bt)
    have h0_d : ∀ (i : Fin 2) (j : Fin 2), ⁅(bQ i : L), (bD j : L)⁆ = 0 := fun i j ↦ by
      rw [← coe_adSubmodule_apply hbr (bQ i : L) (bD j), hall0 (bQ i : L) (bQ i).2,
        LinearMap.zero_apply, Submodule.coe_zero]
    simp only [bt, mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three,
      h0_d, hab (bD 0).1 (bD 0).2 (bD 1).1 (bD 1).2] at hspan
    have hle_xy : D ≤ ℂ ∙ ⁅(bQ 0 : L), (bQ 1 : L)⁆ := by
      rw [hspan, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [exact Submodule.mem_span_singleton_self _; exact Submodule.zero_mem _;
         exact Submodule.zero_mem _; exact Submodule.zero_mem _;
         exact Submodule.zero_mem _; exact Submodule.zero_mem _]
    have hle := Submodule.finrank_mono hle_xy
    have h1 : Module.finrank ℂ (ℂ ∙ ⁅(bQ 0 : L), (bQ 1 : L)⁆) ≤ 1 :=
      finrank_span_singleton_le_one _
    omega
  obtain ⟨e₁, he₁Q, he₁_ne0⟩ := hex_e₁
  obtain ⟨b, hb0, hb1⟩ := (hnilp e₁ he₁Q).resolve_left he₁_ne0
  have he₁Q_ne : (⟨e₁, he₁Q⟩ : Q) ≠ 0 := by
    intro h0
    have he0 : e₁ = 0 := congr_arg Subtype.val h0
    apply he₁_ne0; rw [he0, map_zero]
  obtain ⟨bQ, hbQ0⟩ := exists_basis2_extending hQ_dim he₁Q_ne
  let z₀ : L := (bQ 1 : L)
  have hbQ0_coe : (bQ 0 : L) = e₁ := congr_arg Subtype.val hbQ0
  have hb0' : adSubmodule hbr e₁ (b 0) = (0 : ℂ) • b 0 := by rw [zero_smul]; exact hb0
  have hb1' : adSubmodule hbr e₁ (b 1) = b 0 + (0 : ℂ) • b 1 := by
    rw [zero_smul, add_zero]; exact hb1
  obtain ⟨μ, ν, hz₀0, hz₀1⟩ := commutant_of_jordan b (adSubmodule_comm hbr hab e₁ z₀) hb0' hb1'
  have hz₀_sq : ∀ u : D, adSubmodule hbr z₀ (adSubmodule hbr z₀ u) = 0 := by
    rcases hnilp z₀ (bQ 1).2 with hz0 | ⟨bz, hbz0, hbz1⟩
    · intro u; rw [hz0]; simp
    · intro u
      rw [eq_repr_of_basis2 bz u, map_add, map_smul, map_smul, hbz0, hbz1,
        map_add, map_smul, map_smul, hbz0]; simp
  have hμ0 : μ = 0 := by
    have hsq := hz₀_sq (b 0)
    rw [hz₀0, map_smul, hz₀0, smul_smul] at hsq
    have hμ2 : μ * μ = 0 := (smul_eq_zero.mp hsq).resolve_right (b.ne_zero 0)
    exact mul_self_eq_zero.mp hμ2
  rw [hμ0, zero_smul] at hz₀0
  rw [hμ0, zero_smul, add_zero] at hz₀1
  let e₂ : L := z₀ - ν • e₁
  have he₂_ad : adSubmodule hbr e₂ = 0 := by
    ext u; simp only [LinearMap.zero_apply]
    rw [eq_repr_of_basis2 b u, map_add, map_smul, map_smul]
    dsimp only [e₂]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, hz₀0, hz₀1, hb0, hb1]
    simp
  have he₂_D : ∀ d ∈ D, ⁅e₂, d⁆ = 0 := fun d hd ↦ by
    rw [← coe_adSubmodule_apply hbr e₂ ⟨d, hd⟩, he₂_ad, LinearMap.zero_apply, Submodule.coe_zero]
  let u₄ : L := (b 0 : L)
  let u₃ : L := (b 1 : L)
  have he₁_u₄ : ⁅e₁, u₄⁆ = 0 := by
    dsimp only [u₄]; rw [← coe_adSubmodule_apply hbr e₁ (b 0), hb0, Submodule.coe_zero]
  have he₁_u₃ : ⁅e₁, u₃⁆ = u₄ := by
    dsimp only [u₃, u₄]; rw [← coe_adSubmodule_apply hbr e₁ (b 1), hb1]
  have hdisj_ez₀ : ∀ p q : ℂ, p • e₁ + q • z₀ ∈ D → p = 0 ∧ q = 0 := by
    have hd := span_disjoint_of_compl_shift hQ bQ D.zero_mem D.zero_mem
    simpa [hbQ0_coe, z₀] using hd
  have hdisj_ee₂ : ∀ p q : ℂ, p • e₁ + q • e₂ ∈ D → p = 0 ∧ q = 0 := by
    have hd := span_disjoint_of_det hdisj_ez₀ (a := 1) (b := 0) (c := -ν) (d := 1) (by norm_num)
    intro p q hpq; refine hd p q ?_
    convert hpq using 1; dsimp only [e₂]; module
  let v₃ : L := ⁅e₁, e₂⁆
  have hv₃D : v₃ ∈ D := hbr e₁ e₂
  set p : ℂ := b.repr ⟨v₃, hv₃D⟩ 0
  set q : ℂ := b.repr ⟨v₃, hv₃D⟩ 1
  have hv₃_eq : v₃ = p • u₄ + q • u₃ := coe_eq_repr_of_basis2 b hv₃D
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hli_temp := linearIndependent_four_of_span_disjoint hdisj_ee₂ (b 0).2 (b 1).2
      (basis2_coe_linearIndependent b)
    let bt := mkBasis4 hdim hli_temp
    have hspan := hD_eq.symm.trans (derivedOne_eq_span_of_basis4 bt)
    have hv₃_p : ⁅e₁, e₂⁆ = p • u₄ := by
      change v₃ = p • u₄; rw [hv₃_eq, hq0, zero_smul, add_zero]
    rw [mkBasis4_zero, mkBasis4_one, mkBasis4_two, mkBasis4_three] at hspan
    change D = Submodule.span ℂ {⁅e₁, e₂⁆, ⁅e₁, u₄⁆, ⁅e₁, u₃⁆, ⁅e₂, u₄⁆, ⁅e₂, u₃⁆, ⁅u₄, u₃⁆}
      at hspan
    rw [hv₃_p, he₁_u₄, he₁_u₃, he₂_D u₄ (b 0).2, he₂_D u₃ (b 1).2,
      hab u₄ (b 0).2 u₃ (b 1).2] at hspan
    have hle_u4 : D ≤ ℂ ∙ u₄ := by
      rw [hspan, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [exact Submodule.smul_mem _ p (Submodule.mem_span_singleton_self u₄);
         exact Submodule.zero_mem _;
         exact Submodule.mem_span_singleton_self u₄;
         exact Submodule.zero_mem _;
         exact Submodule.zero_mem _;
         exact Submodule.zero_mem _]
    have hle := Submodule.finrank_mono hle_u4
    have h1 : Module.finrank ℂ (ℂ ∙ u₄) ≤ 1 := finrank_span_singleton_le_one u₄
    omega
  let v₄ : L := ⁅e₁, v₃⁆
  have hv₄D : v₄ ∈ D := hbr e₁ v₃
  have hv₄_eq : v₄ = q • u₄ := by
    dsimp only [v₄]
    rw [hv₃_eq, lie_add, lie_smul, lie_smul, he₁_u₄, he₁_u₃, smul_zero, zero_add]
  have hli_v34 : LinearIndependent ℂ ![v₃, v₄] := by
    have hraw := linearIndependent_pair_of_det (basis2_coe_linearIndependent b)
      (a := p) (b := q) (c := q) (d := 0) (by simp [hq_ne])
    convert hraw using 1
    ext i; fin_cases i <;> [exact hv₃_eq; (dsimp; rw [zero_smul, add_zero]; exact hv₄_eq)]
  have hli4 : LinearIndependent ℂ ![e₁, e₂, v₃, v₄] :=
    linearIndependent_four_of_span_disjoint hdisj_ee₂ hv₃D hv₄D hli_v34
  refine ⟨.g4, trivial, ⟨(lieEquivCoordLie4OfBasis
    (fun x y z ↦ LieRing.leibniz_lie x y z) (mkBasis4 hdim hli4)
    ?_ ?_ ?_ ?_ ?_ ?_).symm⟩⟩
  · simp [v₃]
  · simp [v₄]
  · simp [hv₄_eq, lie_smul, he₁_u₄]
  · simp [he₂_D v₃ hv₃D]
  · simp [he₂_D v₄ hv₄D]
  · simp [hab v₃ hv₃D v₄ hv₄D]

/-- Every four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 2$ is isomorphic
to a canonical `BurdeSteinhoff4` model. -/
theorem exists_burdeSteinhoff4_of_finrank_derivedOne_two {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 2) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD' : Module.finrank ℂ D = 2 := hD
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ D := bracket_mem_derivedOne
  have hab : ∀ u ∈ D, ∀ v ∈ D, ⁅u, v⁆ = 0 := derivedOne_abelian_of_finrank_two hD
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl D
  have hQ_dim : Module.finrank ℂ Q = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq D Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hdim, hD'] at h
    omega
  by_cases hinj : ∃ w ∈ Q, Function.Injective (adSubmodule hbr w)
  · obtain ⟨w, hwQ, hw_inj⟩ := hinj
    exact classification_of_injective_adDerived hdim hD' hbr hab hQ hQ_dim hwQ hw_inj
  · push Not at hinj
    by_cases hdiag : ∃ w ∈ Q, ∃ (b : Module.Basis (Fin 2) ℂ D) (lam : ℂ),
        lam ≠ 0 ∧ adSubmodule hbr w (b 0) = 0 ∧ adSubmodule hbr w (b 1) = lam • b 1
    · obtain ⟨w, hwQ, b, lam, hlam, hw0, hw1⟩ := hdiag
      exact classification_of_noninjective_diag hdim rfl hD' hbr hab hQ hQ_dim hinj hwQ b
        hlam hw0 hw1
    · exact classification_of_all_nilpotent hdim rfl hD' hbr hab hQ hQ_dim hinj hdiag

end DimTwoDerived

end Papers.arxiv_2410_07957
