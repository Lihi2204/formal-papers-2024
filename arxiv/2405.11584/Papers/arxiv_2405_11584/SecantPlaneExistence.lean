module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11584.SecantPlanePair

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Existence of Secant Plane Pairs on the Klein Quadric

This module proves the secant plane-pair structure theorem (`exists_secant_plane_pair_structure`):
any `3`-dimensional subspace `π` inside the orthogonal `3`-space section of a secant line in
$Q^+(5, q)$ containing more than $q + 1$ points of $Q^+(5, q)$ splits both `π` and
`kleinSixPerp F π` into pairs of intersecting isotropic lines meeting at a unique common point `z`.

## Main declarations

- `Papers.«arxiv-2405.11584».exists_secant_plane_pair_structure`

## Source correspondence

- `main.tex` (Section 4):
  - Case 2.2 plane-pair structure in the proof of the treewidth theorem for $K_q(4, 2, 1)$.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2405_11584

section SecantPlaneExistence

variable {F : Type*} [Field F]

private lemma quadric_sup_isotropic
    {z q : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hpol : QuadraticMap.polar (kleinSixForm F) z.1.rep q.1.rep = 0) :
    ∀ x ∈ z.1.submodule ⊔ q.1.submodule, kleinSixForm F x = 0 := by
  rw [submodule_eq_span_rep z.1, submodule_eq_span_rep q.1, ← Submodule.span_insert]
  intro x hx
  rw [Submodule.mem_span_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  rw [QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    (Projectivization.mem_projectiveQuadric_iff_rep).mp z.2,
    (Projectivization.mem_projectiveQuadric_iff_rep).mp q.2, hpol]
  simp

private lemma exists_secantPlanePair_of_hyperplane
    {W : Submodule F (Fin 6 → F)}
    (eL : {e : (Fin 4 → F) ≃ₗ[F] W //
      ∀ a, kleinSixForm F (e a).1 = QuadraticForm.kleinQuadric F a})
    {π : Submodule F (Fin 6 → F)} (hπ_le : π ≤ W) (hdimπ : Module.finrank F π = 3)
    {α : Module.Dual F (Fin 4 → F)} (hα0 : α ≠ 0)
    (hker_eq : π.comap (W.subtype.comp eL.1.toLinearMap) = LinearMap.ker α)
    {a b : Fin 2 → F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ u v : Fin 2 → F,
      α (QuadraticForm.kleinSegreVec u v) =
        (a 0 * u 0 + a 1 * u 1) * (b 0 * v 0 + b 1 * v 1)) :
    ∃ z : Projectivization.projectiveQuadric (kleinSixForm F),
      ∃ L₁ L₂ : Submodule F (Fin 6 → F),
        IsSecantPlanePair F π L₁ L₂ z ∧
        z.1.submodule ≤ kleinSixPerp F π ∧
        π ⊓ kleinSixPerp F π = z.1.submodule := by
  classical
  let ιW : (Fin 4 → F) →ₗ[F] (Fin 6 → F) := W.subtype.comp eL.1.toLinearMap
  have hιW_inj : Function.Injective ιW := W.injective_subtype.comp eL.1.injective
  let H : Submodule F (Fin 4 → F) := π.comap ιW
  have hmapH : H.map ιW = π := by
    rw [Submodule.map_comap_eq, inf_eq_right]
    rintro x hx
    exact ⟨eL.1.symm ⟨x, hπ_le hx⟩, by simp [ιW]⟩
  have hker_eq' : H = LinearMap.ker α := hker_eq
  let u_dir : Fin 2 → F := ![a 1, -a 0]
  let v_dir : Fin 2 → F := ![b 1, -b 0]
  have hu_dir : u_dir ≠ 0 := fun h ↦ ha (by
    ext i; fin_cases i
    · exact neg_eq_zero.mp (by simpa [u_dir] using congrFun h 1)
    · simpa [u_dir] using congrFun h 0)
  have hv_dir : v_dir ≠ 0 := fun h ↦ hb (by
    ext i; fin_cases i
    · exact neg_eq_zero.mp (by simpa [v_dir] using congrFun h 1)
    · simpa [v_dir] using congrFun h 0)
  let u' : Fin 2 → F := if u_dir 0 = 0 then ![1, 0] else ![0, 1]
  let v' : Fin 2 → F := if v_dir 0 = 0 then ![1, 0] else ![0, 1]
  have hu_det : u_dir 0 * u' 1 - u_dir 1 * u' 0 ≠ 0 := by
    by_cases h0 : u_dir 0 = 0
    · have h1 : u_dir 1 ≠ 0 := fun h1 ↦ hu_dir (by ext i; fin_cases i <;> assumption)
      simp [u', h0, h1]
    · simp [u', h0]
  have hv_det : v_dir 0 * v' 1 - v_dir 1 * v' 0 ≠ 0 := by
    by_cases h0 : v_dir 0 = 0
    · have h1 : v_dir 1 ≠ 0 := fun h1 ↦ hv_dir (by ext i; fin_cases i <;> assumption)
      simp [v', h0, h1]
    · simp [v', h0]
  let z₀ := QuadraticForm.kleinSegreVec u_dir v_dir
  let x₁ := QuadraticForm.kleinSegreVec u_dir v'
  let x₂ := QuadraticForm.kleinSegreVec u' v_dir
  let H₁ := Submodule.span F {z₀, x₁}
  let H₂ := Submodule.span F {z₀, x₂}
  have hli3 : LinearIndependent F ![z₀, x₁, x₂] :=
    linearIndependent_segre_triple hu_dir hv_dir hu_det hv_det
  have hH1_mem : ∀ y ∈ H₁, ∃ v : Fin 2 → F, y = QuadraticForm.kleinSegreVec u_dir v := by
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨s, t, rfl⟩ := hy
    refine ⟨s • v_dir + t • v', ?_⟩
    ext i; fin_cases i <;> simp [z₀, x₁] <;> ring
  have hH2_mem : ∀ y ∈ H₂, ∃ u : Fin 2 → F, y = QuadraticForm.kleinSegreVec u v_dir := by
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨s, t, rfl⟩ := hy
    refine ⟨s • u_dir + t • u', ?_⟩
    ext i; fin_cases i <;> simp [z₀, x₂] <;> ring
  have hH1_le : H₁ ≤ H := by
    intro y hy
    obtain ⟨v, rfl⟩ := hH1_mem y hy
    rw [hker_eq', LinearMap.mem_ker, hab]
    have h0 : a 0 * u_dir 0 + a 1 * u_dir 1 = 0 := by simp [u_dir]; ring
    simp [h0]
  have hH2_le : H₂ ≤ H := by
    intro y hy
    obtain ⟨u, rfl⟩ := hH2_mem y hy
    rw [hker_eq', LinearMap.mem_ker, hab]
    have h0 : b 0 * v_dir 0 + b 1 * v_dir 1 = 0 := by simp [v_dir]; ring
    simp [h0]
  have hli12 : LinearIndependent F ![z₀, x₁] := by
    convert hli3.comp ![0, 1] (by decide)
    ext i; fin_cases i <;> rfl
  have hli13 : LinearIndependent F ![z₀, x₂] := by
    convert hli3.comp ![0, 2] (by decide)
    ext i; fin_cases i <;> rfl
  have hdimH1 : Module.finrank F H₁ = 2 := by
    have hsp : H₁ = Submodule.span F (Set.range ![z₀, x₁]) := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hsp, finrank_span_eq_card hli12, Fintype.card_fin]
  have hdimH2 : Module.finrank F H₂ = 2 := by
    have hsp : H₂ = Submodule.span F (Set.range ![z₀, x₂]) := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hsp, finrank_span_eq_card hli13, Fintype.card_fin]
  have hH12_inter : H₁ ⊓ H₂ = F ∙ z₀ := by
    apply le_antisymm
    · intro y ⟨hy1, hy2⟩
      dsimp only [H₁, H₂] at hy1 hy2
      rw [SetLike.mem_coe, Submodule.mem_span_pair] at hy1 hy2
      obtain ⟨s₀, s₁, rfl⟩ := hy1
      obtain ⟨t₀, t₁, heq⟩ := hy2
      have hsum : (s₀ - t₀) • z₀ + s₁ • x₁ + (-t₁) • x₂ = 0 := by
        calc (s₀ - t₀) • z₀ + s₁ • x₁ + (-t₁) • x₂
            = (s₀ • z₀ + s₁ • x₁) - t₀ • z₀ - t₁ • x₂ := by rw [sub_smul, neg_smul]; abel
          _ = (t₀ • z₀ + t₁ • x₂) - t₀ • z₀ - t₁ • x₂ := by rw [heq]
          _ = 0 := by abel
      have hc := (Fintype.linearIndependent_iff.mp hli3) ![s₀ - t₀, s₁, -t₁]
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
      have hs1 : s₁ = 0 := hc 1
      rw [hs1, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z₀)
    · exact le_inf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_insert z₀ _))))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span (Set.mem_insert z₀ _))))
  have hdimH : Module.finrank F H = 3 :=
    (Submodule.equivMapOfInjective ιW hιW_inj H).finrank_eq.trans (hmapH ▸ hdimπ)
  have hz₀_ne : z₀ ≠ 0 := QuadraticForm.kleinSegreVec_ne_zero hu_dir hv_dir
  have hH12_sup : H₁ ⊔ H₂ = H := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hH1_le hH2_le) ?_
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    rw [hdimH1, hdimH2, hH12_inter, finrank_span_singleton hz₀_ne] at hgr
    omega
  have hz₀_Q : kleinSixForm F (ιW z₀) = 0 := by
    change kleinSixForm F (eL.1 z₀).1 = 0
    rw [eL.2, QuadraticForm.kleinQuadric_kleinSegreVec]
  let z : Projectivization.projectiveQuadric (kleinSixForm F) :=
    ⟨Projectivization.mk F (ιW z₀) (fun h ↦ hz₀_ne (hιW_inj (h.trans (map_zero ιW).symm))),
      (Projectivization.mk_mem_projectiveQuadric_iff _).mpr hz₀_Q⟩
  let L₁ := H₁.map ιW
  let L₂ := H₂.map ιW
  have hz_sub : z.1.submodule = (F ∙ z₀).map ιW := by
    rw [Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
  have hL12_inter : L₁ ⊓ L₂ = z.1.submodule := by
    rw [← Submodule.map_inf _ hιW_inj, hH12_inter, hz_sub]
  have hL12_sup : L₁ ⊔ L₂ = π := by
    rw [← Submodule.map_sup, hH12_sup, hmapH]
  have hdimL1 : Module.finrank F L₁ = 2 :=
    (Submodule.equivMapOfInjective ιW hιW_inj H₁).finrank_eq.symm.trans hdimH1
  have hdimL2 : Module.finrank F L₂ = 2 :=
    (Submodule.equivMapOfInjective ιW hιW_inj H₂).finrank_eq.symm.trans hdimH2
  have hisoL1 : ∀ x ∈ L₁, kleinSixForm F x = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, rfl⟩ := hH1_mem y hy
    change kleinSixForm F (eL.1 (QuadraticForm.kleinSegreVec u_dir v)).1 = 0
    rw [eL.2, QuadraticForm.kleinQuadric_kleinSegreVec]
  have hisoL2 : ∀ x ∈ L₂, kleinSixForm F x = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, rfl⟩ := hH2_mem y hy
    change kleinSixForm F (eL.1 (QuadraticForm.kleinSegreVec u v_dir)).1 = 0
    rw [eL.2, QuadraticForm.kleinQuadric_kleinSegreVec]
  have hset_π : {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} =
      {p | p.1.submodule ≤ L₁ ∨ p.1.submodule ≤ L₂} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hpπ ↦ ?_, ?_⟩
    · have hp_rep : p.1.rep ∈ π :=
        (submodule_eq_span_rep p.1 ▸ hpπ) (Submodule.mem_span_singleton_self _)
      rw [← hmapH, Submodule.mem_map] at hp_rep
      obtain ⟨y, hyH, hy_rep⟩ := hp_rep
      have hyQ : QuadraticForm.kleinQuadric F y = 0 := by
        have h1 : kleinSixForm F (ιW y) = 0 := by
          rw [hy_rep]; exact (Projectivization.mem_projectiveQuadric_iff_rep).mp p.2
        change kleinSixForm F (eL.1 y).1 = 0 at h1
        rwa [eL.2] at h1
      have hy_ne : y ≠ 0 := fun h ↦ p.1.rep_ne_zero (by rw [← hy_rep, h, map_zero])
      obtain ⟨⟨u, v⟩, huv⟩ := (QuadraticForm.kleinSegreEquiv F).surjective
        ⟨Projectivization.mk F y hy_ne,
          (Projectivization.mk_mem_projectiveQuadric_iff hy_ne).mpr hyQ⟩
      have huv' : QuadraticForm.kleinSegreEmbedding F (u, v) = Projectivization.mk F y hy_ne :=
        congrArg Subtype.val huv
      induction u using Projectivization.ind with | h u₀ hu₀ =>
      induction v using Projectivization.ind with | h v₀ hv₀ =>
      rw [QuadraticForm.kleinSegreEmbedding_mk, Projectivization.mk_eq_mk_iff'] at huv'
      obtain ⟨k, hk⟩ := huv'
      have hk0 : k ≠ 0 := fun h ↦
        QuadraticForm.kleinSegreVec_ne_zero hu₀ hv₀ (by rw [← hk, h, zero_smul])
      have hαy : α y = 0 := by rw [hker_eq', LinearMap.mem_ker] at hyH; exact hyH
      have hαky : α (k • y) = 0 := by rw [map_smul, hαy, smul_zero]
      rw [hk, hab, mul_eq_zero] at hαky
      have hp_mk : p.1 = Projectivization.mk F (ιW y)
          (fun h ↦ hy_ne (hιW_inj (h.trans (map_zero ιW).symm))) := by
        conv_lhs => rw [← p.1.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, hy_rep]⟩
      simp only [hp_mk, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      have hy_eq_inv : y = k⁻¹ • QuadraticForm.kleinSegreVec u₀ v₀ := by
        rw [← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
      rcases hαky with ha0 | hb0
      · left
        have hu_col : u₀ 0 * u_dir 1 = u₀ 1 * u_dir 0 := by
          simp only [u_dir, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -ha0
        obtain ⟨s, hs⟩ := exists_smul_eq_of_det_eq_zero hu_dir hu_col
        refine ⟨(k⁻¹ * s) • QuadraticForm.kleinSegreVec u_dir v₀, ?_, ?_⟩
        · have hv_span : v₀ ∈ Submodule.span F {v_dir, v'} :=
            (span_fin_two_eq_top hv_det).symm ▸ Submodule.mem_top
          rw [Submodule.mem_span_pair] at hv_span
          obtain ⟨t₀, t₁, hvt⟩ := hv_span
          have hvec : (k⁻¹ * s) • QuadraticForm.kleinSegreVec u_dir v₀ =
              (k⁻¹ * s * t₀) • z₀ + (k⁻¹ * s * t₁) • x₁ := by
            rw [← hvt]
            ext i; fin_cases i <;> simp [z₀, x₁] <;> ring
          rw [hvec]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert z₀ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem z₀ rfl)))
        · rw [hy_eq_inv, hs, QuadraticForm.kleinSegreVec_smul_left, smul_smul]
      · right
        have hv_col : v₀ 0 * v_dir 1 = v₀ 1 * v_dir 0 := by
          simp only [v_dir, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hb0
        obtain ⟨s, hs⟩ := exists_smul_eq_of_det_eq_zero hv_dir hv_col
        refine ⟨(k⁻¹ * s) • QuadraticForm.kleinSegreVec u₀ v_dir, ?_, ?_⟩
        · have hu_span : u₀ ∈ Submodule.span F {u_dir, u'} :=
            (span_fin_two_eq_top hu_det).symm ▸ Submodule.mem_top
          rw [Submodule.mem_span_pair] at hu_span
          obtain ⟨t₀, t₁, hut⟩ := hu_span
          have hvec : (k⁻¹ * s) • QuadraticForm.kleinSegreVec u₀ v_dir =
              (k⁻¹ * s * t₀) • z₀ + (k⁻¹ * s * t₁) • x₂ := by
            rw [← hut]
            ext i; fin_cases i <;> simp [z₀, x₂] <;> ring
          rw [hvec]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert z₀ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem z₀ rfl)))
        · rw [hy_eq_inv, hs, QuadraticForm.kleinSegreVec_smul_right, smul_smul]
    · rintro (hp1 | hp2)
      · exact hp1.trans (hL12_sup ▸ le_sup_left)
      · exact hp2.trans (hL12_sup ▸ le_sup_right)
  have hpol_eq : ∀ u : Fin 4 → F,
      QuadraticMap.polar (QuadraticForm.kleinQuadric F) z₀ u = α u := by
    intro u
    obtain ⟨e0, e1, e2, e3⟩ := dual_kleinSegreVec_basis α
    rw [dual_fin4_apply α u, e0, e1, e2, e3, hab, hab, hab, hab,
      QuadraticForm.polar_kleinQuadric]
    simp only [z₀, u_dir, v_dir, QuadraticForm.kleinSegreVec_zero_apply,
      QuadraticForm.kleinSegreVec_one_apply, QuadraticForm.kleinSegreVec_two_apply,
      QuadraticForm.kleinSegreVec_three_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    ring
  have hz_perp : z.1.submodule ≤ kleinSixPerp F π := by
    rw [hz_sub, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem,
      mem_kleinSixPerp_iff]
    intro y hy
    rw [← hmapH, Submodule.mem_map] at hy
    obtain ⟨x, hxH, rfl⟩ := hy
    have hpol : QuadraticMap.polar (kleinSixForm F) (eL.1 z₀).1 (eL.1 x).1 =
        QuadraticMap.polar (QuadraticForm.kleinQuadric F) z₀ x := by
      rw [QuadraticMap.polar, ← Submodule.coe_add, ← map_add eL.1, eL.2 (z₀ + x), eL.2 z₀, eL.2 x,
        QuadraticMap.polar]
    change QuadraticMap.polar (kleinSixForm F) (eL.1 z₀).1 (eL.1 x).1 = 0
    rw [hpol, hpol_eq x]
    rw [hker_eq', LinearMap.mem_ker] at hxH
    exact hxH
  have hinter_π : π ⊓ kleinSixPerp F π = z.1.submodule := by
    apply le_antisymm
    · intro x ⟨hxπ, hxperp⟩
      rw [SetLike.mem_coe, ← hmapH, Submodule.mem_map] at hxπ
      obtain ⟨y, hyH, rfl⟩ := hxπ
      have hpol : ∀ u ∈ H, QuadraticMap.polar (QuadraticForm.kleinQuadric F) y u = 0 := by
        intro u huH
        have hpol' : QuadraticMap.polar (kleinSixForm F) (eL.1 y).1 (eL.1 u).1 =
            QuadraticMap.polar (QuadraticForm.kleinQuadric F) y u := by
          rw [QuadraticMap.polar, ← Submodule.coe_add, ← map_add eL.1, eL.2 (y + u), eL.2 y,
            eL.2 u, QuadraticMap.polar]
        rw [← hpol']
        exact (mem_kleinSixPerp_iff.mp hxperp) (ιW u) (hmapH ▸ Submodule.mem_map_of_mem huH)
      obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hα0
      let β : (Fin 4 → F) →ₗ[F] F := (QuadraticForm.kleinQuadric F).polarBilin y
      let s : F := β v₀ / α v₀
      have hzero_all : ∀ u : Fin 4 → F,
          QuadraticMap.polar (QuadraticForm.kleinQuadric F) (y - s • z₀) u = 0 := by
        intro u
        have hu_decomp : u - (α u / α v₀) • v₀ ∈ H := by
          rw [hker_eq', LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
            div_mul_cancel₀ _ hv₀, sub_self]
        have hpu : β (u - (α u / α v₀) • v₀) = 0 := hpol _ hu_decomp
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hpu
        have hβu : β u = s * α u := by
          dsimp only [s]
          rw [hpu]
          ring
        rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, smul_eq_mul, hpol_eq u]
        change β u - s * α u = 0
        rw [hβu, sub_self]
      have hy_eq : y = s • z₀ := sub_eq_zero.mp
        (QuadraticForm.eq_zero_of_forall_polarBilin_kleinQuadric_eq_zero fun u ↦
          (QuadraticMap.polarBilin_apply_apply _ _ _).trans (hzero_all u))
      rw [hy_eq, map_smul, hz_sub, Submodule.map_span, Set.image_singleton]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact le_inf ((hL12_inter ▸ inf_le_left : z.1.submodule ≤ L₁).trans
        (hL12_sup ▸ (le_sup_left : L₁ ≤ L₁ ⊔ L₂))) hz_perp
  exact ⟨z, L₁, L₂, ⟨hdimπ, hdimL1, hdimL2, hL12_sup, hL12_inter, hisoL1, hisoL2, hset_π⟩,
    hz_perp, hinter_π⟩

private lemma isSecantPlanePair_kleinSixPerp
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂)
    {π : Submodule F (Fin 6 → F)}
    (hπ_le : π ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule))
    (hdimπ : Module.finrank F π = 3)
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hz_π : z.1.submodule ≤ π)
    (hz_perp : z.1.submodule ≤ kleinSixPerp F π) :
    IsSecantPlanePair F (kleinSixPerp F π)
      (z.1.submodule ⊔ p₁.1.submodule) (z.1.submodule ⊔ p₂.1.submodule) z := by
  let W := kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)
  have hell_perp : p₁.1.submodule ⊔ p₂.1.submodule ≤ kleinSixPerp F π := by
    have h := kleinSixPerp_antitone hπ_le
    rwa [kleinSixPerp_kleinSixPerp] at h
  have hpol12 : QuadraticMap.polar (kleinSixForm F) p₁.1.rep p₂.1.rep ≠ 0 := by
    simpa [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep] using hadj
  have hdisj_ell_W : (p₁.1.submodule ⊔ p₂.1.submodule) ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y ⟨hy_ell, hyW⟩
    have hsp_ell : p₁.1.submodule ⊔ p₂.1.submodule = Submodule.span F {p₁.1.rep, p₂.1.rep} := by
      rw [submodule_eq_span_rep p₁.1, submodule_eq_span_rep p₂.1, ← Submodule.span_insert]
    rw [SetLike.mem_coe, hsp_ell, Submodule.mem_span_pair] at hy_ell
    obtain ⟨s, t, rfl⟩ := hy_ell
    have hQ1 : kleinSixForm F p₁.1.rep = 0 :=
      (Projectivization.mem_projectiveQuadric_iff_rep).mp p₁.2
    have hQ2 : kleinSixForm F p₂.1.rep = 0 :=
      (Projectivization.mem_projectiveQuadric_iff_rep).mp p₂.2
    have hp1_mem : p₁.1.rep ∈ p₁.1.submodule ⊔ p₂.1.submodule :=
      Submodule.mem_sup_left
        (by rw [submodule_eq_span_rep p₁.1]; exact Submodule.mem_span_singleton_self _)
    have hp2_mem : p₂.1.rep ∈ p₁.1.submodule ⊔ p₂.1.submodule :=
      Submodule.mem_sup_right
        (by rw [submodule_eq_span_rep p₂.1]; exact Submodule.mem_span_singleton_self _)
    have hp1_zero : QuadraticMap.polar (kleinSixForm F) (s • p₁.1.rep + t • p₂.1.rep) p₁.1.rep =
        0 := (mem_kleinSixPerp_iff.mp hyW) p₁.1.rep hp1_mem
    have hp2_zero : QuadraticMap.polar (kleinSixForm F) (s • p₁.1.rep + t • p₂.1.rep) p₂.1.rep =
        0 := (mem_kleinSixPerp_iff.mp hyW) p₂.1.rep hp2_mem
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, hQ1, smul_zero, smul_zero, zero_add,
      QuadraticMap.polar_comm (kleinSixForm F) p₂.1.rep p₁.1.rep, smul_eq_mul, mul_eq_zero]
      at hp1_zero
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_self, hQ2, smul_zero, smul_zero, add_zero, smul_eq_mul, mul_eq_zero]
      at hp2_zero
    rw [hp1_zero.resolve_right hpol12, hp2_zero.resolve_right hpol12, zero_smul, zero_smul,
      add_zero]
  have hzW : z.1.submodule ≤ W := hz_π.trans hπ_le
  have hdisj_z_ell : z.1.submodule ⊓ (p₁.1.submodule ⊔ p₂.1.submodule) = ⊥ :=
    eq_bot_iff.mpr (fun y ⟨hyz, hy_ell⟩ ↦
      hdisj_ell_W ▸ Submodule.mem_inf.mpr ⟨hy_ell, hzW hyz⟩)
  let M₁ := z.1.submodule ⊔ p₁.1.submodule
  let M₂ := z.1.submodule ⊔ p₂.1.submodule
  have hdisj_zp1 : z.1.submodule ⊓ p₁.1.submodule = ⊥ :=
    eq_bot_iff.mpr (fun y ⟨hyz, hyp1⟩ ↦
      hdisj_z_ell ▸ Submodule.mem_inf.mpr ⟨hyz, Submodule.mem_sup_left hyp1⟩)
  have hdisj_zp2 : z.1.submodule ⊓ p₂.1.submodule = ⊥ :=
    eq_bot_iff.mpr (fun y ⟨hyz, hyp2⟩ ↦
      hdisj_z_ell ▸ Submodule.mem_inf.mpr ⟨hyz, Submodule.mem_sup_right hyp2⟩)
  have hdimM1 : Module.finrank F M₁ = 2 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq z.1.submodule p₁.1.submodule
    rwa [z.1.finrank_submodule, p₁.1.finrank_submodule, hdisj_zp1, finrank_bot, add_zero] at hgr
  have hdimM2 : Module.finrank F M₂ = 2 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq z.1.submodule p₂.1.submodule
    rwa [z.1.finrank_submodule, p₂.1.finrank_submodule, hdisj_zp2, finrank_bot, add_zero] at hgr
  have hdim_perp : Module.finrank F (kleinSixPerp F π) = 3 := by
    have h := finrank_kleinSixPerp_add_finrank π
    omega
  have hdim_sup : Module.finrank F ↥(M₁ ⊔ M₂) = 3 := by
    have heq_span : M₁ ⊔ M₂ = z.1.submodule ⊔ (p₁.1.submodule ⊔ p₂.1.submodule) := by
      dsimp only [M₁, M₂]
      rw [sup_assoc, ← sup_assoc p₁.1.submodule z.1.submodule p₂.1.submodule,
        sup_comm p₁.1.submodule z.1.submodule, sup_assoc, ← sup_assoc, sup_idem]
    have hdisj_p12 : p₁.1.submodule ⊓ p₂.1.submodule = ⊥ :=
      submodule_inf_eq_bot_of_ne (fun h ↦ hadj.ne (Subtype.ext h))
    have hdim_p12 : Module.finrank F ↥(p₁.1.submodule ⊔ p₂.1.submodule) = 2 := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq p₁.1.submodule p₂.1.submodule
      rwa [p₁.1.finrank_submodule, p₂.1.finrank_submodule, hdisj_p12, finrank_bot, add_zero] at hgr
    rw [heq_span]
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      z.1.submodule (p₁.1.submodule ⊔ p₂.1.submodule)
    rwa [z.1.finrank_submodule, hdim_p12, hdisj_z_ell, finrank_bot, add_zero] at hgr
  have hM12_sup : M₁ ⊔ M₂ = kleinSixPerp F π :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (sup_le hz_perp (le_sup_left.trans hell_perp))
        (sup_le hz_perp (le_sup_right.trans hell_perp)))
      (by omega)
  have hM12_inter : M₁ ⊓ M₂ = z.1.submodule := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
    rw [hdim_sup, hdimM1, hdimM2] at hgr
    have hdim_inf : Module.finrank F ↥(M₁ ⊓ M₂) = 1 := by omega
    exact (Submodule.eq_of_le_of_finrank_eq (le_inf le_sup_left le_sup_left)
      (by rw [z.1.finrank_submodule, hdim_inf])).symm
  have hz_mem_W : z.1.rep ∈ W :=
    hzW (by rw [submodule_eq_span_rep z.1]; exact Submodule.mem_span_singleton_self _)
  have hpol_zp1 : QuadraticMap.polar (kleinSixForm F) z.1.rep p₁.1.rep = 0 :=
    (mem_kleinSixPerp_iff.mp hz_mem_W) p₁.1.rep
      (Submodule.mem_sup_left
        (by rw [submodule_eq_span_rep p₁.1]; exact Submodule.mem_span_singleton_self _))
  have hpol_zp2 : QuadraticMap.polar (kleinSixForm F) z.1.rep p₂.1.rep = 0 :=
    (mem_kleinSixPerp_iff.mp hz_mem_W) p₂.1.rep
      (Submodule.mem_sup_right
        (by rw [submodule_eq_span_rep p₂.1]; exact Submodule.mem_span_singleton_self _))
  have hset_perp :
      {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ kleinSixPerp F π} =
      {p | p.1.submodule ≤ M₁ ∨ p.1.submodule ≤ M₂} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have hp_rep : p.1.rep ∈ M₁ ⊔ M₂ :=
        hM12_sup ▸ (submodule_eq_span_rep p.1 ▸ hp) (Submodule.mem_span_singleton_self _)
      rw [Submodule.mem_sup] at hp_rep
      obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hp_rep
      dsimp only [M₁] at hy₁
      dsimp only [M₂] at hy₂
      rw [submodule_eq_span_rep z.1, submodule_eq_span_rep p₁.1, ← Submodule.span_insert,
        Submodule.mem_span_pair] at hy₁
      rw [submodule_eq_span_rep z.1, submodule_eq_span_rep p₂.1, ← Submodule.span_insert,
        Submodule.mem_span_pair] at hy₂
      obtain ⟨c₁, a, rfl⟩ := hy₁
      obtain ⟨c₂, b, rfl⟩ := hy₂
      have hQ : kleinSixForm F ((c₁ + c₂) • z.1.rep + a • p₁.1.rep + b • p₂.1.rep) = 0 := by
        have heq : (c₁ + c₂) • z.1.rep + a • p₁.1.rep + b • p₂.1.rep = p.1.rep := by
          rw [← hsum, add_smul]; abel
        rw [heq]; exact (Projectivization.mem_projectiveQuadric_iff_rep).mp p.2
      simp only [QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul,
        (Projectivization.mem_projectiveQuadric_iff_rep).mp z.2,
        (Projectivization.mem_projectiveQuadric_iff_rep).mp p₁.2,
        (Projectivization.mem_projectiveQuadric_iff_rep).mp p₂.2,
        QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, hpol_zp1, hpol_zp2, smul_eq_mul, mul_zero, zero_add,
        add_zero] at hQ
      have hab0 : a = 0 ∨ b = 0 := by
        have hmul : (a * b) * QuadraticMap.polar (kleinSixForm F) p₁.1.rep p₂.1.rep = 0 := by
          linear_combination hQ
        exact mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpol12)
      rcases hab0 with rfl | rfl
      · right
        dsimp only [M₂]
        rw [submodule_eq_span_rep p.1, Submodule.span_singleton_le_iff_mem, ← hsum, zero_smul,
          add_zero, submodule_eq_span_rep z.1, submodule_eq_span_rep p₂.1, ← Submodule.span_insert,
          Submodule.mem_span_pair]
        exact ⟨c₁ + c₂, b, by rw [add_smul]; abel⟩
      · left
        dsimp only [M₁]
        rw [submodule_eq_span_rep p.1, Submodule.span_singleton_le_iff_mem, ← hsum, zero_smul,
          add_zero, submodule_eq_span_rep z.1, submodule_eq_span_rep p₁.1, ← Submodule.span_insert,
          Submodule.mem_span_pair]
        exact ⟨c₁ + c₂, a, by rw [add_smul]; abel⟩
    · rintro (hp1 | hp2)
      · exact hp1.trans (hM12_sup ▸ le_sup_left)
      · exact hp2.trans (hM12_sup ▸ le_sup_right)
  exact ⟨hdim_perp, hdimM1, hdimM2, hM12_sup, hM12_inter,
    quadric_sup_isotropic hpol_zp1, quadric_sup_isotropic hpol_zp2, hset_perp⟩

/-- Secant plane-pair structure theorem: if `p₁` and `p₂` are adjacent in
`kleinQuadricGraph F` and `π ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)` is a
`3`-dimensional subspace containing more than `q + 1` points of `Q^+(5, q)`, then `π` and
`kleinSixPerp F π` each meet `Q^+(5, q)` in the union of two isotropic lines meeting at a unique
point `z ∈ Q^+(5, q)` (`π ⊓ kleinSixPerp F π = z.1.submodule`), each containing `2 * q + 1` points
of `Q^+(5, q)` (`4 * q + 1` in their union). -/
theorem exists_secant_plane_pair_structure [Fintype F]
    {p₁ p₂ : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj p₁ p₂)
    {π : Submodule F (Fin 6 → F)}
    (hπ_le : π ≤ kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule))
    (hdimπ : Module.finrank F π = 3)
    (hgt : Fintype.card F + 1 <
      {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π}.ncard) :
    ∃ z : Projectivization.projectiveQuadric (kleinSixForm F),
      ∃ L₁ L₂ M₁ M₂ : Submodule F (Fin 6 → F),
        π ⊓ kleinSixPerp F π = z.1.submodule ∧
        IsSecantPlanePair F π L₁ L₂ z ∧
        IsSecantPlanePair F (kleinSixPerp F π) M₁ M₂ z := by
  classical
  let W := kleinSixPerp F (p₁.1.submodule ⊔ p₂.1.submodule)
  let eL := secantPerpLinearEquiv hadj
  let ιW : (Fin 4 → F) →ₗ[F] (Fin 6 → F) := W.subtype.comp eL.1.toLinearMap
  have hιW_inj : Function.Injective ιW := W.injective_subtype.comp eL.1.injective
  let H : Submodule F (Fin 4 → F) := π.comap ιW
  let eH : H ≃ₗ[F] π :=
    { toFun := fun x ↦ ⟨ιW x.1, x.2⟩
      invFun := fun x ↦ ⟨eL.1.symm ⟨x.1, hπ_le x.2⟩, by simp [H, ιW, x.2]⟩
      left_inv := fun x ↦ Subtype.ext (by simp [ιW])
      right_inv := fun x ↦ Subtype.ext (by simp [ιW])
      map_add' := fun _ _ ↦ Subtype.ext (map_add ιW _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul ιW _ _) }
  have hdimH : Module.finrank F H = 3 := eH.finrank_eq.trans hdimπ
  have hdual_pos : 0 < Module.finrank F H.dualAnnihilator := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    rw [hdimH, Module.finrank_fin_fun] at h
    omega
  obtain ⟨⟨α, hα_mem⟩, hα_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdual_pos
  have hα0 : α ≠ 0 := fun h ↦ hα_ne (Subtype.ext h)
  have hker_eq : H = LinearMap.ker α := by
    have hle : H ≤ LinearMap.ker α := fun x hx ↦
      LinearMap.mem_ker.mpr ((_root_.Submodule.mem_dualAnnihilator α).mp hα_mem x hx)
    have hrange : LinearMap.range α = ⊤ := by
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hα0
      rw [Submodule.eq_top_iff']
      intro c
      exact ⟨(c * (α v)⁻¹) • v,
        by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker α
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  let c : Fin 4 → F := fun i ↦ α (Pi.single i 1)
  have hα_segre : ∀ u v : Fin 2 → F,
      α (QuadraticForm.kleinSegreVec u v) =
        c 0 * u 0 * v 0 + c 1 * u 0 * v 1 + c 2 * u 1 * v 0 + c 3 * u 1 * v 1 := by
    intro u v
    rw [dual_fin4_apply α]
    simp only [c, QuadraticForm.kleinSegreVec_zero_apply, QuadraticForm.kleinSegreVec_one_apply,
      QuadraticForm.kleinSegreVec_two_apply, QuadraticForm.kleinSegreVec_three_apply]
    ring
  let e := secantPerpSegreEquiv hadj
  let Qπ : Set (ℙ F (Fin 2 → F) × ℙ F (Fin 2 → F)) :=
    e.symm '' {p : {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ W} | p.1.1.submodule ≤ π}
  let eQπ : ↥{p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} ≃
      ↥{p : {p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ W} | p.1.1.submodule ≤ π} :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.trans hπ_le⟩, p.2⟩
      invFun := fun p ↦ ⟨p.1.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_Qπ :
      {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π}.ncard =
        Qπ.ncard := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, Nat.card_congr eQπ]
  have hQπ_ker : ∀ x ∈ Qπ, ∀ u v : Fin 2 → F, ∀ hu : u ≠ 0, ∀ hv : v ≠ 0,
      x = (Projectivization.mk F u hu, Projectivization.mk F v hv) →
      c 0 * u 0 * v 0 + c 1 * u 0 * v 1 + c 2 * u 1 * v 0 + c 3 * u 1 * v 1 = 0 := by
    rintro x ⟨px, hpx, rfl⟩ u v hu hv hpq
    have he_eq : e (Projectivization.mk F u hu, Projectivization.mk F v hv) = px := by
      rw [← hpq, e.apply_symm_apply]
    have hmem_π : (e (Projectivization.mk F u hu, Projectivization.mk F v hv)).1.1.submodule ≤
        π := he_eq ▸ hpx
    have hmk_eq :
        (e (Projectivization.mk F u hu, Projectivization.mk F v hv)).1.1 =
          Projectivization.mk F (ιW (QuadraticForm.kleinSegreVec u v))
            (fun h ↦ QuadraticForm.kleinSegreVec_ne_zero hu hv
              (hιW_inj (h.trans (map_zero ιW).symm))) := by
      change Projectivization.map W.subtype W.injective_subtype
        (Projectivization.mapEquiv eL.1
          ((QuadraticForm.kleinSegreEquiv F)
            (Projectivization.mk F u hu, Projectivization.mk F v hv)).1) = _
      rw [QuadraticForm.coe_kleinSegreEquiv_apply, QuadraticForm.kleinSegreEmbedding_mk,
        Projectivization.mapEquiv_mk, Projectivization.map_mk]
      rfl
    rw [hmk_eq, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hmem_π
    have hmem_H : QuadraticForm.kleinSegreVec u v ∈ H := hmem_π
    rw [hker_eq, LinearMap.mem_ker, hα_segre] at hmem_H
    exact hmem_H
  have hdet0 : c 0 * c 3 - c 1 * c 2 = 0 :=
    det_eq_zero_of_ncard_segre_gt c hQπ_ker (hcard_Qπ ▸ hgt)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bilinear_factor_of_det_eq_zero hα0 hdet0
  have hab' : ∀ u v : Fin 2 → F,
      α (QuadraticForm.kleinSegreVec u v) =
        (a 0 * u 0 + a 1 * u 1) * (b 0 * v 0 + b 1 * v 1) :=
    fun u v ↦ (hα_segre u v).trans (hab u v)
  obtain ⟨z, L₁, L₂, hpair_π, hz_perp, hinter_π⟩ :=
    exists_secantPlanePair_of_hyperplane eL hπ_le hdimπ hα0 hker_eq ha hb hab'
  have hz_π : z.1.submodule ≤ π :=
    (hpair_π.2.2.2.2.1 ▸ inf_le_left : z.1.submodule ≤ L₁).trans
      (hpair_π.2.2.2.1 ▸ le_sup_left)
  exact ⟨z, L₁, L₂, z.1.submodule ⊔ p₁.1.submodule, z.1.submodule ⊔ p₂.1.submodule,
    hinter_π, hpair_π, isSecantPlanePair_kleinSixPerp hadj hπ_le hdimπ hz_π hz_perp⟩

end SecantPlaneExistence

end Papers.arxiv_2405_11584
