module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abror Khudoyberdiyev, Doston Jumaniyozov,
   "Local derivations and automorphisms of nilpotent Lie algebras", arXiv:2405.04209,
   https://arxiv.org/abs/2405.04209. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04209.CentralRange

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two-Generated Local Derivations and Central-Range Local Automorphisms

This module formalizes Proposition 3.9 and Section 4 (Theorem 4.3 and Corollaries 4.4–4.6) of
Abror Khudoyberdiyev and Doston Jumaniyozov, *"Local derivations and automorphisms of nilpotent Lie
algebras"* (`arXiv:2405.04209`), under standard Lean axioms.

## Main declarations

* `exists_isProperLocalDerivation_of_two_generated`:
  Proposition 3.9 (TeX label `prop2gen`).
* `exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center`:
  Theorem 4.3 (TeX label `mainthm4`).
* `exists_isProperLocalAutomorphism_of_bracket_lowerCentralSeries_ne_bot`:
  Corollary 4.4 (TeX label `cor1`).
* `exists_isProperLocalAutomorphism_of_nilindex_eq_four`:
  Corollary 4.5.
* `exists_isProperLocalAutomorphism_of_two_generated`:
  Corollary 4.6.
-/

public section

namespace Papers.arxiv_2405_04209

/-! ### Section 3: Proposition 3.9 (Two-Generated Nilpotent Lie Algebras) -/

section TwoGenerated

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma center_bracket_left {z : L} (hz : z ∈ LieAlgebra.center K L) (x : L) :
    ⁅z, x⁆ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hz; rw [← lie_skew, hz x, neg_zero]

private lemma center_bracket_right {z : L} (hz : z ∈ LieAlgebra.center K L) (x : L) :
    ⁅x, z⁆ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hz; exact hz x

private lemma adDeriv_pow_eq_zero_of_lcs_eq_bot (x : L) {q : ℕ}
    (hq : LieModule.lowerCentralSeries K L L q = ⊥) :
    (adDeriv (K := K) x : Module.End K L) ^ q = 0 := by
  have hmem : ∀ (k : ℕ) (y : L),
      ((adDeriv (K := K) x : Module.End K L) ^ k) y ∈ LieModule.lowerCentralSeries K L L k := by
    intro k; induction k with
    | zero => intro y; exact LieSubmodule.mem_top y
    | succ k ih =>
      intro y; rw [pow_succ', mul_apply_eq_comp]
      change ⁅x, ((adDeriv (K := K) x : Module.End K L) ^ k) y⁆ ∈ _
      exact LieModule.lie_mem_lowerCentralSeries_succ x (ih y)
  ext y; have hy := hmem q y; rw [hq, LieSubmodule.mem_bot] at hy; exact hy

private lemma three_le_nilindex_of_nonabelian [LieRing.IsNilpotent L]
    (hnonab : ¬ IsLieAbelian L) : 3 ≤ LieAlgebra.nilindex K L := by
  have hp1 : 1 ≤ LieAlgebra.nilindex K L :=
    (LieAlgebra.one_le_nilindex_iff_isNilpotent (R := K) (L := L)).mpr inferInstance
  by_contra hlt; have hcases : LieAlgebra.nilindex K L = 1 ∨ LieAlgebra.nilindex K L = 2 := by omega
  apply hnonab; refine ⟨fun a b ↦ ?_⟩
  rcases hcases with h1 | h2
  · have hbot := LieAlgebra.lowerCentralSeries_nilindex_sub_one_eq_bot (R := K) (L := L)
    rw [h1] at hbot
    have hab : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries K L L 0 := LieSubmodule.mem_top _
    rwa [hbot, LieSubmodule.mem_bot] at hab
  · obtain ⟨hlcs1, _⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) (by omega : 2 ≤ 2)).mp h2
    have hb0 : b ∈ LieModule.lowerCentralSeries K L L 0 := by
      rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b
    have hab := LieModule.lie_mem_lowerCentralSeries_succ a hb0
    rwa [hlcs1, LieSubmodule.mem_bot] at hab

private lemma span_pair_sup_lcs1_eq_top_of_two_generated (x₁ x₂ : L)
    (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ((K ∙ x₁) ⊔ (K ∙ x₂)) ⊔ (LieModule.lowerCentralSeries K L L 1).toSubmodule = ⊤ := by
  let S : LieSubalgebra K L :=
    { toSubmodule := ((K ∙ x₁) ⊔ (K ∙ x₂)) ⊔ (LieModule.lowerCentralSeries K L L 1).toSubmodule
      lie_mem' := fun {a b} _ _ ↦ Submodule.mem_sup_right
        (LieModule.lie_mem_lowerCentralSeries_succ a
          (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b)) }
  have hsub : ({x₁, x₂} : Set L) ⊆ S := by
    intro y hy; rcases hy with hy1 | hy2
    · rw [hy1]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₁))
    · rw [Set.mem_singleton_iff] at hy2; rw [hy2]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₂))
  have htop : (⊤ : LieSubalgebra K L) ≤ S := hgen ▸ LieSubalgebra.lieSpan_le.mpr hsub
  rw [eq_top_iff]; intro x _; exact htop (LieSubalgebra.mem_top (R := K) x)

private lemma exists_two_gen_coords (hp : 3 ≤ LieAlgebra.nilindex K L) {x₁ x₂ : L}
    (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ∃ (f₁ f₂ f₃ : Module.Dual K L),
      (∀ w ∈ LieModule.lowerCentralSeries K L L 2, f₁ w = 0 ∧ f₂ w = 0 ∧ f₃ w = 0) ∧
      (∀ y ∈ LieModule.lowerCentralSeries K L L 1, f₁ y = 0 ∧ f₂ y = 0) ∧
      f₁ x₁ = 1 ∧ f₁ x₂ = 0 ∧ f₁ ⁅x₁, x₂⁆ = 0 ∧
      f₂ x₁ = 0 ∧ f₂ x₂ = 1 ∧ f₂ ⁅x₁, x₂⁆ = 0 ∧
      f₃ x₁ = 0 ∧ f₃ x₂ = 0 ∧ f₃ ⁅x₁, x₂⁆ = 1 ∧
      ∀ x : L, x - (f₁ x • x₁ + f₂ x • x₂ + f₃ x • ⁅x₁, x₂⁆) ∈
        LieModule.lowerCentralSeries K L L 2 := by
  classical
  obtain ⟨_, hbr2⟩ :=
    LieSubalgebra.linearIndependent_pair_of_two_generated_of_three_le_nilindex hgen hp
  let L₂ : Submodule K L := (LieModule.lowerCentralSeries K L L 2).toSubmodule
  have hkill_br : ∀ c : K, c • ⁅x₁, x₂⁆ ∈ LieModule.lowerCentralSeries K L L 2 → c = 0 := by
    intro c hc; by_contra hne; apply hbr2
    have hsmul := L₂.smul_mem c⁻¹ hc
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  have hbr_x2x1 : ⁅x₂, x₁⁆ = -⁅x₁, x₂⁆ := by rw [← lie_skew]
  have hbr1_mem : ⁅x₁, x₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
    LieModule.lie_mem_lowerCentralSeries_succ x₁
      (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top x₂)
  have hmod_indep : ∀ c₁ c₂ c₃ : K,
      c₁ • x₁ + c₂ • x₂ + c₃ • ⁅x₁, x₂⁆ ∈ LieModule.lowerCentralSeries K L L 2 →
        c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₁ c₂ c₃ hmem
    have hmem1 : c₁ • x₁ + c₂ • x₂ + c₃ • ⁅x₁, x₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.antitone_lowerCentralSeries K L L (by omega : 1 ≤ 2) hmem
    have hc2 : c₂ = 0 := hkill_br c₂ (by
      have hm2 := LieModule.lie_mem_lowerCentralSeries_succ x₁ hbr1_mem
      have hlhs2 := LieModule.lie_mem_lowerCentralSeries_succ x₁ hmem1
      have hsub := sub_mem hlhs2 (Submodule.smul_mem L₂ c₃ hm2)
      rwa [lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, zero_add,
        add_sub_cancel_right] at hsub)
    have hc1 : c₁ = 0 := hkill_br c₁ (by
      have hm2 := LieModule.lie_mem_lowerCentralSeries_succ x₂ hbr1_mem
      have hlhs2 := LieModule.lie_mem_lowerCentralSeries_succ x₂ hmem1
      have hsub := sub_mem hlhs2 (Submodule.smul_mem L₂ c₃ hm2)
      rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, add_zero,
        hbr_x2x1, smul_neg, add_sub_cancel_right] at hsub; simpa using neg_mem hsub)
    rw [hc1, hc2, zero_smul, zero_add, zero_smul, zero_add] at hmem
    exact ⟨hc1, hc2, hkill_br c₃ hmem⟩
  let vec : Fin 3 → L := ![x₁, x₂, ⁅x₁, x₂⁆]
  have hv0 : vec 0 = x₁ := rfl; have hv1 : vec 1 = x₂ := rfl; have hv2 : vec 2 = ⁅x₁, x₂⁆ := rfl
  have hli : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three, hv0, hv1, hv2] at hg
    have hmem0 : g 0 • x₁ + g 1 • x₂ + g 2 • ⁅x₁, x₂⁆ ∈ LieModule.lowerCentralSeries K L L 2 := by
      rw [hg]; exact Submodule.zero_mem _
    obtain ⟨h0, h1, h2⟩ := hmod_indep (g 0) (g 1) (g 2) hmem0
    intro i; fin_cases i <;> assumption
  let S : Submodule K L := Submodule.span K (Set.range vec)
  have hlcs1 := LieSubalgebra.lowerCentralSeries_one_eq_span_bracket_sup_of_two_generated hgen
  have hcompl : IsCompl S L₂ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; intro y hyS hyL2
      rcases (Finsupp.mem_span_range_iff_exists_finsupp).mp hyS with ⟨c, rfl⟩
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (vec i)),
        Fin.sum_univ_three, hv0, hv1, hv2] at hyL2 ⊢
      obtain ⟨h0, h1, h2⟩ := hmod_indep (c 0) (c 1) (c 2) hyL2; simp [h0, h1, h2]
    · rw [codisjoint_iff]
      have htop := span_pair_sup_lcs1_eq_top_of_two_generated x₁ x₂ hgen
      rw [hlcs1, ← sup_assoc] at htop
      have hsub : ((K ∙ x₁) ⊔ (K ∙ x₂)) ⊔ (K ∙ ⁅x₁, x₂⁆) ≤ S := sup_le (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨0, rfl⟩))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨1, rfl⟩)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨2, rfl⟩))
      rw [← top_le_iff, ← htop]; exact sup_le_sup_right hsub L₂
  let bS : Module.Basis (Fin 3) K S := Module.Basis.span hli
  let projS : L →ₗ[K] S := S.projectionOnto L₂ hcompl
  let f : Fin 3 → Module.Dual K L := fun i ↦ (bS.coord i).comp projS
  have hf_L2 : ∀ (i : Fin 3) {w : L}, w ∈ LieModule.lowerCentralSeries K L L 2 → f i w = 0 := by
    intro i w hw; have hw' : w ∈ L₂ := hw
    simp [f, projS, Submodule.projectionOnto_apply_right hcompl (⟨w, hw'⟩ : L₂)]
  have hf_vec : ∀ i j : Fin 3, f i (vec j) = (Pi.single i (1 : K) : Fin 3 → K) j := by
    intro i j; have hjS : vec j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hpj : projS (vec j) = ⟨vec j, hjS⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨vec j, hjS⟩
    have hbj : bS j = ⟨vec j, hjS⟩ := Module.Basis.span_apply hli j
    change (bS.coord i) (projS (vec j)) = _
    rw [hpj, ← hbj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hij), ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij)]
  have hf_lcs1 : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, f 0 y = 0 ∧ f 1 y = 0 := by
    intro y hy; have hy' : y ∈ (K ∙ ⁅x₁, x₂⁆) ⊔ L₂ := by rwa [← hlcs1]
    rcases Submodule.mem_sup.mp hy' with ⟨u, hu, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hf0br : f 0 ⁅x₁, x₂⁆ = 0 := by simpa [hv2] using hf_vec 0 2
    have hf1br : f 1 ⁅x₁, x₂⁆ = 0 := by simpa [hv2] using hf_vec 1 2
    simp [map_add, map_smul, hf0br, hf1br, hf_L2 0 hw, hf_L2 1 hw]
  refine ⟨f 0, f 1, f 2, fun w hw ↦ ⟨hf_L2 0 hw, hf_L2 1 hw, hf_L2 2 hw⟩, hf_lcs1,
    by simpa [hv0] using hf_vec 0 0, by simpa [hv1] using hf_vec 0 1,
    by simpa [hv2] using hf_vec 0 2, by simpa [hv0] using hf_vec 1 0,
    by simpa [hv1] using hf_vec 1 1, by simpa [hv2] using hf_vec 1 2,
    by simpa [hv0] using hf_vec 2 0, by simpa [hv1] using hf_vec 2 1,
    by simpa [hv2] using hf_vec 2 2, fun x ↦ ?_⟩
  obtain ⟨s, hsS, w, hwL2, hdecomp⟩ := exists_decomp_of_isCompl hcompl.symm x
  have hps : projS x = ⟨s, hsS⟩ := by
    have hp_add : projS (s + w) = projS s + projS w := map_add projS s w
    rw [← hdecomp, Submodule.projectionOnto_apply_left hcompl ⟨s, hsS⟩,
      Submodule.projectionOnto_apply_right hcompl (⟨w, hwL2⟩ : L₂), add_zero] at hp_add
    exact hp_add
  have hs_eq : s = f 0 x • x₁ + f 1 x • x₂ + f 2 x • ⁅x₁, x₂⁆ := by
    have hval := congrArg Subtype.val (bS.sum_repr ⟨s, hsS⟩)
    simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul] at hval
    have hb0 : ((bS 0 : S) : L) = x₁ := congrArg Subtype.val (Module.Basis.span_apply hli 0)
    have hb1 : ((bS 1 : S) : L) = x₂ := congrArg Subtype.val (Module.Basis.span_apply hli 1)
    have hb2 : ((bS 2 : S) : L) = ⁅x₁, x₂⁆ := congrArg Subtype.val (Module.Basis.span_apply hli 2)
    have hc : ∀ i : Fin 3, bS.repr ⟨s, hsS⟩ i = f i x := fun i ↦ by simp [f, hps]
    rw [hb0, hb1, hb2, hc 0, hc 1, hc 2] at hval; exact hval.symm
  rw [← hs_eq, sub_eq_of_eq_add (hdecomp.trans (add_comm s w))]; exact hwL2

private lemma two_gen_nilindex_three_data (hp : LieAlgebra.nilindex K L = 3)
    (hnonab : ¬ IsLieAbelian L) {x₁ x₂ : L}
    (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ∃ (f₁ f₂ f₃ : Module.Dual K L),
      (∀ y ∈ LieModule.lowerCentralSeries K L L 1, f₁ y = 0 ∧ f₂ y = 0) ∧
      f₁ x₁ = 1 ∧ f₁ x₂ = 0 ∧ f₁ ⁅x₁, x₂⁆ = 0 ∧
      f₂ x₁ = 0 ∧ f₂ x₂ = 1 ∧ f₂ ⁅x₁, x₂⁆ = 0 ∧
      f₃ x₁ = 0 ∧ f₃ x₂ = 0 ∧ f₃ ⁅x₁, x₂⁆ = 1 ∧
      ⁅x₁, x₂⁆ ∈ LieAlgebra.center K L ∧ (⁅x₁, x₂⁆ : L) ≠ 0 ∧
      (∀ a : L, a = f₁ a • x₁ + f₂ a • x₂ + f₃ a • ⁅x₁, x₂⁆) ∧
      (∀ a b : L, ⁅a, b⁆ = (f₁ a * f₂ b - f₂ a * f₁ b) • ⁅x₁, x₂⁆) := by
  obtain ⟨h2, _⟩ := (LieAlgebra.nilindex_eq_three_iff (R := K) (L := L)).mp hp
  have hcenter : LieModule.lowerCentralSeries K L L 1 ≤ LieAlgebra.center K L :=
    LieModule.lowerCentralSeries_le_center_of_succ_eq_bot (k := 1) h2
  obtain ⟨f₁, f₂, f₃, _, hflcs1, hf1x1, hf1x2, hf1br, hf2x1, hf2x2, hf2br,
    hf3x1, hf3x2, hf3br, hrem⟩ := exists_two_gen_coords (by omega) hgen
  have hbr_cent : ⁅x₁, x₂⁆ ∈ LieAlgebra.center K L :=
    hcenter (LieModule.lie_mem_lowerCentralSeries_succ x₁
      (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top x₂))
  have hdecomp : ∀ a : L, a = f₁ a • x₁ + f₂ a • x₂ + f₃ a • ⁅x₁, x₂⁆ := fun a ↦ by
    have hr := hrem a; rw [h2, LieSubmodule.mem_bot] at hr; exact sub_eq_zero.mp hr
  have hbr_x2x1 : ⁅x₂, x₁⁆ = -⁅x₁, x₂⁆ := by rw [← lie_skew]
  have hbr_eq : ∀ a b : L, ⁅a, b⁆ = (f₁ a * f₂ b - f₂ a * f₁ b) • ⁅x₁, x₂⁆ := fun a b ↦ by
    conv_lhs => rw [hdecomp a, hdecomp b]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
      center_bracket_left hbr_cent, center_bracket_right hbr_cent, hbr_x2x1]; module
  exact ⟨f₁, f₂, f₃, hflcs1, hf1x1, hf1x2, hf1br, hf2x1, hf2x2, hf2br, hf3x1, hf3x2, hf3br,
    hbr_cent, fun h0 ↦ hnonab ⟨fun a b ↦ by rw [hbr_eq a b, h0, smul_zero]⟩, hdecomp, hbr_eq⟩

private lemma exists_nilpotent_derivation_central_range_of_two_generated
    (hp : 4 ≤ LieAlgebra.nilindex K L) {x₁ x₂ : L}
    (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ∃ D : LieDerivation K L L,
      (∃ q : ℕ, (D : Module.End K L) ^ q = 0) ∧
      (∀ a b : L, ⁅D a, D b⁆ = 0) ∧
      (∀ y ∈ LieModule.lowerCentralSeries K L L 1, D y ∈ LieAlgebra.center K L) ∧
      (∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) := by
  let p := LieAlgebra.nilindex K L
  have hp4 : 4 ≤ p := hp
  obtain ⟨hp1, hp2⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) (by omega : 2 ≤ p)).mp rfl
  have hcenter : LieModule.lowerCentralSeries K L L (p - 2) ≤ LieAlgebra.center K L :=
    LieModule.lowerCentralSeries_le_center_of_succ_eq_bot (k := p - 2)
      (by rwa [show p - 2 + 1 = p - 1 by omega])
  have hp3_succ : p - 3 + 1 = p - 2 := by omega
  obtain ⟨a, z, hz, haz⟩ :=
    exists_bracket_ne_bot_of_lcs_succ_ne_bot (k := p - 3) (hp3_succ ▸ hp2)
  have hxz : ⁅x₁, z⁆ ≠ 0 ∨ ⁅x₂, z⁆ ≠ 0 := by
    by_contra hboth; push Not at hboth
    let Ann : LieSubalgebra K L :=
      { carrier := { u : L | ⁅u, z⁆ = 0 }, zero_mem' := zero_lie z
        add_mem' := fun {u v} hu hv ↦ by change ⁅u + v, z⁆ = 0; rw [add_lie, hu, hv, add_zero]
        smul_mem' := fun c {u} hu ↦ by change ⁅c • u, z⁆ = 0; rw [smul_lie, hu, smul_zero]
        lie_mem' := fun {u v} hu hv ↦ by
          change ⁅⁅u, v⁆, z⁆ = 0
          have hzu : ⁅z, u⁆ = 0 := by rw [← lie_skew, hu, neg_zero]
          have hzv : ⁅z, v⁆ = 0 := by rw [← lie_skew, hv, neg_zero]
          rw [← lie_skew, leibniz_lie, hzu, hzv, zero_lie, lie_zero, add_zero, neg_zero] }
    have hsub : ({x₁, x₂} : Set L) ⊆ Ann := by
      intro u hu; rcases hu with hu1 | hu2
      · rw [hu1]; exact hboth.1
      · rw [Set.mem_singleton_iff] at hu2; rw [hu2]; exact hboth.2
    exact haz ((LieSubalgebra.lieSpan_le.mpr hsub) (hgen ▸ LieSubalgebra.mem_top (R := K) a))
  obtain ⟨f₁, f₂, f₃, hfL2, hflcs1, hf1x1, hf1x2, hf1br, hf2x1, hf2x2, hf2br,
    hf3x1, hf3x2, hf3br, hrem⟩ :=
    exists_two_gen_coords (by omega : 3 ≤ LieAlgebra.nilindex K L) hgen
  have hz_lcs1 : z ∈ LieModule.lowerCentralSeries K L L 1 :=
    LieModule.antitone_lowerCentralSeries K L L (by omega) hz
  have hbr_z_lcs1 : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → ⁅z, w⁆ = 0 := by
    intro w hw
    have hm : ⁅z, w⁆ ∈ LieModule.lowerCentralSeries K L L ((p - 3) + 1 + 1) :=
      LieModule.lowerCentralSeries_bracket_le (p - 3) 1 (LieSubmodule.lie_mem_lie hz hw)
    rw [show (p - 3) + 1 + 1 = p - 1 by omega, hp1, LieSubmodule.mem_bot] at hm; exact hm
  have hrem1 : ∀ u : L,
      f₃ u • ⁅x₁, x₂⁆ + (u - (f₁ u • x₁ + f₂ u • x₂ + f₃ u • ⁅x₁, x₂⁆)) ∈
        LieModule.lowerCentralSeries K L L 1 := fun u ↦
    add_mem (Submodule.smul_mem _ _
      (LieModule.lie_mem_lowerCentralSeries_succ x₁
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top x₂)))
      (LieModule.antitone_lowerCentralSeries K L L (by omega) (hrem u))
  have hbr_decomp : ∀ a b : L,
      ⁅a, b⁆ - (f₁ a * f₂ b - f₂ a * f₁ b) • ⁅x₁, x₂⁆ ∈
        LieModule.lowerCentralSeries K L L 2 := by
    intro a b
    let ra := a - (f₁ a • x₁ + f₂ a • x₂ + f₃ a • ⁅x₁, x₂⁆)
    let rb := b - (f₁ b • x₁ + f₂ b • x₂ + f₃ b • ⁅x₁, x₂⁆)
    have ha : a = f₁ a • x₁ + f₂ a • x₂ + (f₃ a • ⁅x₁, x₂⁆ + ra) := by dsimp only [ra]; abel
    have hb : b = f₁ b • x₁ + f₂ b • x₂ + (f₃ b • ⁅x₁, x₂⁆ + rb) := by dsimp only [rb]; abel
    have hbr_x2x1 : ⁅x₂, x₁⁆ = -⁅x₁, x₂⁆ := by rw [← lie_skew]
    have hexp : ⁅a, b⁆ - (f₁ a * f₂ b - f₂ a * f₁ b) • ⁅x₁, x₂⁆ =
        ⁅f₁ a • x₁ + f₂ a • x₂, f₃ b • ⁅x₁, x₂⁆ + rb⁆ +
        ⁅f₃ a • ⁅x₁, x₂⁆ + ra, f₁ b • x₁ + f₂ b • x₂⁆ +
        ⁅f₃ a • ⁅x₁, x₂⁆ + ra, f₃ b • ⁅x₁, x₂⁆ + rb⁆ := by
      conv_lhs => arg 1; rw [ha, hb]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
        hbr_x2x1]; module
    rw [hexp]
    refine add_mem (add_mem (LieModule.lie_mem_lowerCentralSeries_succ _ (hrem1 b)) ?_)
      (LieModule.lie_mem_lowerCentralSeries_succ _ (hrem1 b))
    rw [← lie_skew]; exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ _ (hrem1 a))
  have hbuild : ∀ (g : Module.Dual K L) (u₀ u₁ : L),
      (∀ w ∈ LieModule.lowerCentralSeries K L L 2, g w = 0) →
      g u₀ = 0 → g ⁅x₁, x₂⁆ = 0 →
      u₁ ∈ LieModule.lowerCentralSeries K L L (p - 2) → u₁ ≠ 0 →
      (∀ a b : L, g a • ⁅u₀, b⁆ + g b • ⁅a, u₀⁆ = (f₁ a * f₂ b - f₂ a * f₁ b) • u₁) →
      ∃ D : LieDerivation K L L,
        (∃ q : ℕ, (D : Module.End K L) ^ q = 0) ∧
        (∀ a b : L, ⁅D a, D b⁆ = 0) ∧
        (∀ y ∈ LieModule.lowerCentralSeries K L L 1, D y ∈ LieAlgebra.center K L) ∧
        (∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) := by
    intro g u₀ u₁ hgL2 hgu0 hgbr hu1_mem hu1_ne hcomm_id
    have hu1_L2 : u₁ ∈ LieModule.lowerCentralSeries K L L 2 :=
      LieModule.antitone_lowerCentralSeries K L L (by omega) hu1_mem
    have hL2_van : ∀ w ∈ LieModule.lowerCentralSeries K L L 2,
        (g.smulRight u₀ + f₃.smulRight u₁) w = 0 := fun w hw ↦ by
      simp [hgL2 w hw, (hfL2 w hw).2.2]
    let D : LieDerivation K L L :=
      { toLinearMap := g.smulRight u₀ + f₃.smulRight u₁
        leibniz' := fun a b ↦ by
          have hlhs : (g.smulRight u₀ + f₃.smulRight u₁) ⁅a, b⁆ =
              (f₁ a * f₂ b - f₂ a * f₁ b) • u₁ := by
            have hsub := hL2_van _ (hbr_decomp a b)
            rw [map_sub, map_smul] at hsub
            have hval : (g.smulRight u₀ + f₃.smulRight u₁) ⁅x₁, x₂⁆ = u₁ := by simp [hgbr, hf3br]
            rw [hval] at hsub; exact sub_eq_zero.mp hsub
          rw [hlhs]
          simp only [LinearMap.add_apply, LinearMap.smulRight_apply, lie_add, lie_smul,
            center_bracket_right (hcenter hu1_mem), smul_zero, add_zero]
          rw [← hcomm_id a b, ← lie_skew u₀ b, smul_neg, sub_eq_add_neg, add_comm] }
    have hD_apply : ∀ x : L, D x = g x • u₀ + f₃ x • u₁ := fun _ ↦ rfl
    have hD_L2 : ∀ w ∈ LieModule.lowerCentralSeries K L L 2, D w = 0 := fun w hw ↦ hL2_van w hw
    refine ⟨D, ⟨3, ?_⟩, ?_, ?_, ⟨⁅x₁, x₂⁆,
      LieModule.lie_mem_lowerCentralSeries_succ x₁
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top x₂), ?_⟩⟩
    · ext x
      have hDu0 : D u₀ ∈ LieModule.lowerCentralSeries K L L 2 := by
        rw [hD_apply, hgu0, zero_smul, zero_add]; exact Submodule.smul_mem _ _ hu1_L2
      have hD2x : D (D x) ∈ LieModule.lowerCentralSeries K L L 2 := by
        rw [hD_apply x, map_add, map_smul, map_smul, hD_L2 u₁ hu1_L2, smul_zero, add_zero]
        exact Submodule.smul_mem _ _ hDu0
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact hD_L2 _ hD2x
    · intro a b
      rw [hD_apply a, hD_apply b]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
        center_bracket_left (hcenter hu1_mem), center_bracket_right (hcenter hu1_mem),
        smul_zero, add_zero]
    · intro y hy
      have hy_eq : y = f₃ y • ⁅x₁, x₂⁆ +
          (y - (f₁ y • x₁ + f₂ y • x₂ + f₃ y • ⁅x₁, x₂⁆)) := by
        rw [(hflcs1 y hy).1, (hflcs1 y hy).2]; simp
      have hDy : D y = f₃ y • u₁ := by
        conv_lhs => rw [hy_eq]
        rw [map_add, hD_L2 _ (hrem y), add_zero, map_smul, hD_apply, hgbr, hf3br,
          zero_smul, zero_add, one_smul]
      rw [hDy]; exact Submodule.smul_mem _ _ (hcenter hu1_mem)
    · rw [hD_apply, hgbr, hf3br, zero_smul, zero_add, one_smul]; exact hu1_ne
  have hzb_gen : ∀ a : L, ⁅z, a⁆ = -(f₁ a • ⁅x₁, z⁆ + f₂ a • ⁅x₂, z⁆) := fun a ↦ by
    have ha_eq : a = f₁ a • x₁ + f₂ a • x₂ +
        (f₃ a • ⁅x₁, x₂⁆ + (a - (f₁ a • x₁ + f₂ a • x₂ + f₃ a • ⁅x₁, x₂⁆))) := by abel
    have hzx1 : ⁅z, x₁⁆ = -⁅x₁, z⁆ := by rw [← lie_skew]
    have hzx2 : ⁅z, x₂⁆ = -⁅x₂, z⁆ := by rw [← lie_skew]
    conv_lhs => rw [ha_eq]
    simp only [lie_add, lie_smul, hbr_z_lcs1 (hrem1 a), hzx1, hzx2]; module
  rcases hxz with hx1z | hx2z
  · have hu1_mem : ⁅x₁, z⁆ ∈ LieModule.lowerCentralSeries K L L (p - 2) := by
      have hm := LieModule.lie_mem_lowerCentralSeries_succ x₁ hz; rwa [hp3_succ] at hm
    refine hbuild f₂ z ⁅x₁, z⁆ (fun w hw ↦ (hfL2 w hw).2.1) (hflcs1 z hz_lcs1).2 hf2br
      hu1_mem hx1z (fun a b ↦ ?_)
    have haz : ⁅a, z⁆ = -⁅z, a⁆ := by rw [← lie_skew]
    rw [hzb_gen b, haz, hzb_gen a]; module
  · have hu1_mem : ⁅x₂, z⁆ ∈ LieModule.lowerCentralSeries K L L (p - 2) := by
      have hm := LieModule.lie_mem_lowerCentralSeries_succ x₂ hz; rwa [hp3_succ] at hm
    refine hbuild f₁ (-z) ⁅x₂, z⁆ (fun w hw ↦ (hfL2 w hw).1)
      (by rw [map_neg, (hflcs1 z hz_lcs1).1, neg_zero]) hf1br
      hu1_mem hx2z (fun a b ↦ ?_)
    have haz : ⁅a, -z⁆ = ⁅z, a⁆ := by rw [lie_neg, ← lie_skew, neg_neg]
    rw [neg_lie, hzb_gen b, haz, hzb_gen a]; module

/-- **Proposition 3.9** (`\label{prop2gen}`): Every non-abelian two-generated nilpotent Lie
algebra `L` over a field `K` admits a proper local Lie derivation. -/
theorem exists_isProperLocalDerivation_of_two_generated
    [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L)
    {x₁ x₂ : L} (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ∃ Δ : L →ₗ[K] L, LieDerivation.IsProperLocalDerivation Δ := by
  have hp3 : 3 ≤ LieAlgebra.nilindex K L := three_le_nilindex_of_nonabelian (K := K) hnonab
  by_cases hp4 : 4 ≤ LieAlgebra.nilindex K L
  · obtain ⟨D, _, _, hDZ, hDne⟩ :=
      exists_nilpotent_derivation_central_range_of_two_generated hp4 hgen
    exact exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center hp4 D hDZ hDne
  · obtain ⟨f₁, f₂, f₃, hflcs1, hf1x1, hf1x2, hf1br, hf2x1, hf2x2, hf2br,
      hf3x1, hf3x2, hf3br, hbr_cent, hbr_ne, hdecomp, hbr_eq⟩ :=
      two_gen_nilindex_three_data (by omega) hnonab hgen
    let Δ : L →ₗ[K] L := f₃.smulRight ⁅x₁, x₂⁆
    have hrank : ∀ (x : L) (g : Module.Dual K L),
        (∀ y ∈ LieModule.lowerCentralSeries K L L 1, g y = 0) →
        g x ≠ 0 → ∃ D : LieDerivation K L L, Δ x = D x := by
      intro x g hg hgx
      refine ⟨LieDerivation.rankOne g ((f₃ x * (g x)⁻¹) • ⁅x₁, x₂⁆) hg
        (Submodule.smul_mem _ _ hbr_cent), ?_⟩
      rw [LieDerivation.rankOne_apply]
      change f₃ x • ⁅x₁, x₂⁆ = g x • ((f₃ x * (g x)⁻¹) • ⁅x₁, x₂⁆)
      rw [smul_smul, mul_left_comm, mul_inv_cancel₀ hgx, mul_one]
    refine ⟨Δ, LieDerivation.isProperLocalDerivation_iff.mpr ⟨?_, ?_⟩⟩
    · rw [LieDerivation.isLocalDerivation_iff]; intro x
      by_cases hx1 : f₁ x ≠ 0
      · exact hrank x f₁ (fun y hy ↦ (hflcs1 y hy).1) hx1
      · push Not at hx1
        by_cases hx2 : f₂ x ≠ 0
        · exact hrank x f₂ (fun y hy ↦ (hflcs1 y hy).2) hx2
        · push Not at hx2
          have hbr_x2x1 : ⁅x₂, x₁⁆ = -⁅x₁, x₂⁆ := by rw [← lie_skew]
          let D₁ : LieDerivation K L L :=
            { toLinearMap := f₁.smulRight x₁ + Δ
              leibniz' := fun a b ↦ by
                have hD1_apply : ∀ u : L, (f₁.smulRight x₁ + Δ) u =
                    f₁ u • x₁ + f₃ u • ⁅x₁, x₂⁆ := fun _ ↦ rfl
                have hD1_ab : (f₁.smulRight x₁ + Δ) ⁅a, b⁆ =
                    (f₁ a * f₂ b - f₂ a * f₁ b) • ⁅x₁, x₂⁆ := by
                  rw [hbr_eq a b, map_smul, hD1_apply, hf1br, hf3br, zero_smul, zero_add, one_smul]
                have h1 := congrArg (fun u ↦ ⁅u, f₁ b • x₁ + f₃ b • ⁅x₁, x₂⁆⁆) (hdecomp a)
                have h2 := congrArg (fun u ↦ ⁅u, f₁ a • x₁ + f₃ a • ⁅x₁, x₂⁆⁆) (hdecomp b)
                rw [hD1_ab, hD1_apply a, hD1_apply b, h1, h2]
                simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add,
                  add_zero, center_bracket_left hbr_cent, center_bracket_right hbr_cent, hbr_x2x1]
                module }
          refine ⟨D₁, ?_⟩; change Δ x = f₁ x • x₁ + Δ x; rw [hx1, zero_smul, zero_add]
    · rintro ⟨D', hD'⟩
      have hDeq : ∀ y : L, D' y = Δ y := fun y ↦ LinearMap.congr_fun hD' y
      have hder := D'.apply_lie_eq_add x₁ x₂
      rw [hDeq ⁅x₁, x₂⁆, hDeq x₁, hDeq x₂] at hder
      change f₃ ⁅x₁, x₂⁆ • ⁅x₁, x₂⁆ = ⁅x₁, f₃ x₂ • ⁅x₁, x₂⁆⁆ + ⁅f₃ x₁ • ⁅x₁, x₂⁆, x₂⁆ at hder
      rw [hf3br, hf3x1, hf3x2, one_smul, zero_smul, zero_lie, lie_zero, add_zero] at hder
      exact hbr_ne hder

end TwoGenerated

/-! ### Section 4: Theorem 4.3 and Corollaries 4.4, 4.5, 4.6 -/

section CentralRangeAutomorphisms

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

private lemma deriv_pow_mem_lcs1 (D : LieDerivation K L L) (m : ℕ) {w : L}
    (hw : w ∈ LieModule.lowerCentralSeries K L L 1) :
    ((D : Module.End K L) ^ m) w ∈ LieModule.lowerCentralSeries K L L 1 := by
  induction m generalizing w with
  | zero => exact hw
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have hD1 : D w ∈ LieModule.lowerCentralSeries K L L 1 := by
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hw
      rintro _ ⟨a, -, b, -, rfl⟩; rw [D.apply_lie_eq_add]
      have hb0 : D b ∈ LieModule.lowerCentralSeries K L L 0 := by
        rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top (D b)
      exact add_mem (LieModule.lie_mem_lowerCentralSeries_succ a hb0)
        (LieModule.lie_mem_lowerCentralSeries_succ (D a)
          (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b))
    exact ih hD1

private lemma deriv_pow_mem_center (D : LieDerivation K L L) (m : ℕ) {z : L}
    (hz : z ∈ LieAlgebra.center K L) :
    ((D : Module.End K L) ^ m) z ∈ LieAlgebra.center K L := by
  induction m generalizing z with
  | zero => exact hz
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have hDz : D z ∈ LieAlgebra.center K L := by
      rw [LieModule.mem_maxTrivSubmodule] at hz ⊢; intro a
      have h0 : D ⁅a, z⁆ = 0 := by rw [hz a, map_zero]
      rwa [D.apply_lie_eq_add, hz (D a), add_zero] at h0
    exact ih hDz

private lemma exists_isProperLocalAutomorphism_of_oneAddAut
    [LieRing.IsNilpotent L]
    (D : LieDerivation K L L) (q : ℕ)
    (hcomm : ∀ a b : L, ⁅D a, D b⁆ = 0)
    (hnilp : (D : Module.End K L) ^ q = 0)
    (hDZ : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, D y ∈ LieAlgebra.center K L)
    (hDne : ∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) :
    ∃ F : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism F := by
  classical
  let W : Submodule K L := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
  let projW : L →ₗ[K] L := W.subtype.comp (W.projectionOnto V hV)
  let Φ : L ≃ₗ⁅K⁆ L := LieDerivation.oneAddAut D q hcomm hnilp
  let F : L →ₗ[K] L := (LinearMap.id - projW) + Φ.toLinearEquiv.toLinearMap.comp projW
  have hF_v : ∀ {v : L}, v ∈ V → F v = v := fun {v} hv ↦ by
    simp [F, projW, Submodule.projectionOnto_apply_right hV (⟨v, hv⟩ : V)]
  have hF_w : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → F w = w + D w := fun {w} hw ↦ by
    have hw' : w ∈ W := hw
    simp [F, projW, Submodule.projectionOnto_apply_left hV (⟨w, hw'⟩ : W), Φ]
  refine ⟨F, LieEquiv.isProperLocalAutomorphism_iff.mpr ⟨?_, ?_⟩⟩
  · rw [LieEquiv.isLocalAutomorphism_iff]; intro x
    obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV x
    by_cases hv0 : v = 0
    · refine ⟨Φ, ?_⟩
      rw [hv0, zero_add, hF_w hw]
      exact (LieDerivation.oneAddAut_apply D q hcomm hnilp w).symm
    · have hvW : v ∉ W := fun hvW ↦ hv0 <| by
        have hmem : v ∈ W ⊓ V := ⟨hvW, hv⟩
        rwa [hV.inf_eq_bot, Submodule.mem_bot] at hmem
      obtain ⟨f, hfW, hfv⟩ := exists_dual_eq_one_of_notMem W hvW
      have hf : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, f y = 0 := fun y hy ↦ hfW y hy
      have hDw_lcs1 : D w ∈ LieModule.lowerCentralSeries K L L 1 := by
        simpa using deriv_pow_mem_lcs1 D 1 hw
      refine ⟨LieEquiv.rankOneShear f (D w) hf (hDZ w hw) (hf (D w) hDw_lcs1), ?_⟩
      rw [LieEquiv.rankOneShear_apply, map_add, hF_v hv, hF_w hw, map_add, hfv, hf w hw,
        add_zero, one_smul, add_assoc]
  · rintro ⟨φ, hφ⟩
    have hφ_eq : ∀ x : L, φ x = F x := fun x ↦ LinearMap.congr_fun hφ x
    obtain ⟨k, hk1, hDz, hDvan⟩ := exists_max_lcs_derivation_ne_zero D hDne
    obtain ⟨a, b, hb, hDab⟩ := exists_bracket_derivation_ne_zero hk1 D hDz
    have hab_lcs1 : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ a
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b)
    by_cases hk_eq : k = 1
    · obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV a
      obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV b
      have hw₁' : w₁ ∈ LieModule.lowerCentralSeries K L L 1 := hw₁
      have hw₂' : w₂ ∈ LieModule.lowerCentralSeries K L L 1 := hw₂
      have hrem_lcs2 : ⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆ ∈
          LieModule.lowerCentralSeries K L L (k + 1) := by
        rw [hk_eq]
        refine add_mem (add_mem (LieModule.lie_mem_lowerCentralSeries_succ v₁ hw₂') ?_)
          (LieModule.lie_mem_lowerCentralSeries_succ w₁ hw₂')
        rw [← lie_skew]; exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ v₂ hw₁')
      have hexp : ⁅v₁ + w₁, v₂ + w₂⁆ = ⁅v₁, v₂⁆ + (⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆) := by
        simp only [add_lie, lie_add]; abel
      have hDv1v2 : D ⁅v₁, v₂⁆ ≠ 0 := by
        rw [hexp, map_add, hDvan _ hrem_lcs2, add_zero] at hDab; exact hDab
      have hv1v2_lcs1 : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.lie_mem_lowerCentralSeries_succ v₁
          (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top v₂)
      have hiso := φ.map_lie v₁ v₂
      rw [hφ_eq ⁅v₁, v₂⁆, hφ_eq v₁, hφ_eq v₂, hF_w hv1v2_lcs1, hF_v hv₁, hF_v hv₂] at hiso
      exact hDv1v2 (add_eq_left.mp hiso)
    · have hb_lcs1 : b ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.antitone_lowerCentralSeries K L L (by omega) hb
      obtain ⟨va, hva, wa, hwa, rfl⟩ := exists_decomp_of_isCompl hV a
      have hwa' : wa ∈ LieModule.lowerCentralSeries K L L 1 := hwa
      have hFa_eq : F (va + wa) = (va + wa) + D wa := by
        rw [map_add, hF_v hva, hF_w hwa']; abel
      have hFb_eq : F b = b + D b := hF_w hb_lcs1
      have hiso := φ.map_lie (va + wa) b
      rw [hφ_eq ⁅va + wa, b⁆, hφ_eq (va + wa), hφ_eq b, hF_w hab_lcs1, hFa_eq, hFb_eq] at hiso
      simp only [add_lie, lie_add, center_bracket_left (hDZ wa hwa'),
        center_bracket_right (hDZ b hb_lcs1), add_zero] at hiso
      rw [← add_lie] at hiso
      exact hDab (add_eq_left.mp hiso)

/-- **Theorem 4.3** (`\label{mainthm4}`): Let `L` be a nilpotent Lie algebra over a field `K` of
characteristic zero with `4 ≤ LieAlgebra.nilindex K L`. If there exists a nilpotent derivation
`D : LieDerivation K L L` mapping `[L, L]` into `LieAlgebra.center K L` and not vanishing on
`[L, L]`, then `L` admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_derivation_lowerCentralSeries_le_center
    [CharZero K]
    (hp : 4 ≤ LieAlgebra.nilindex K L)
    (D : LieDerivation K L L)
    (hnilp : ∃ q : ℕ, (D : Module.End K L) ^ q = 0)
    (hDZ : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, D y ∈ LieAlgebra.center K L)
    (hDne : ∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) :
    ∃ F : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism F := by
  classical
  obtain ⟨q, hq⟩ := hnilp
  obtain ⟨y₀, hy₀, hDy₀⟩ := hDne
  have hq2 : 2 ≤ q := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)) with
      hq0 | hq1
    · rw [hq0, pow_zero] at hq
      have h0 := congrArg (fun f : Module.End K L ↦ f y₀) hq
      change y₀ = 0 at h0
      exact hDy₀ (by rw [h0, map_zero])
    · rw [hq1, pow_one] at hq; exact hDy₀ (LinearMap.congr_fun hq y₀)
  have hnilpL : LieRing.IsNilpotent L :=
    LieAlgebra.isNilpotent_of_one_le_nilindex (le_trans (by decide : 1 ≤ 4) hp)
  let W : Submodule K L := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
  let projW : L →ₗ[K] L := W.subtype.comp (W.projectionOnto V hV)
  let Φ : L ≃ₗ⁅K⁆ L := LieDerivation.expNilpotent D q hq
  let S : Module.End K L :=
    ∑ m ∈ Finset.range (q - 1), ((Nat.factorial (m + 1) : K)⁻¹) • (D : Module.End K L) ^ m
  have hΦ_sub : ∀ x : L, Φ x - x = S (D x) := fun x ↦ by
    rw [LieDerivation.expNilpotent_apply]
    conv_lhs => arg 1; rw [show q = (q - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self,
      one_smul, add_sub_cancel_right, S, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_succ, mul_apply_eq_comp]; rfl
  have hS_inj : ∀ u : L, S u = 0 → u = 0 := by
    intro u hu
    let T : Module.End K L :=
      ∑ j ∈ Finset.range (q - 2), ((Nat.factorial (j + 2) : K)⁻¹) • (D : Module.End K L) ^ j
    let N : Module.End K L := (D : Module.End K L) * T
    have hS_eq : S = 1 + N := by
      dsimp only [S]; rw [show q - 1 = (q - 2) + 1 by omega, Finset.sum_range_succ', add_comm]
      congr 1
      · simp
      · dsimp only [N, T]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Algebra.mul_smul_comm, ← pow_succ']
    have hcomm : Commute (D : Module.End K L) T :=
      Commute.sum_right _ _ _ fun j _ ↦ (Commute.self_pow (D : Module.End K L) j).smul_right _
    have hN_pow : N ^ q = 0 := by dsimp only [N]; rw [hcomm.mul_pow, hq, zero_mul]
    have hinv : (∑ k ∈ Finset.range q, (-N) ^ k) * S = 1 := by
      rw [hS_eq, ← sub_neg_eq_add (1 : Module.End K L) N, geom_sum_mul_neg (-N) q,
        neg_pow, hN_pow, mul_zero, sub_zero]
    have h1 := congrArg (fun f : Module.End K L ↦ f u) hinv
    simp only [mul_apply_eq_comp, hu, map_zero, one_apply_eq_self] at h1; exact h1.symm
  have hΦ_sub_W : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 →
      Φ w - w ∈ LieModule.lowerCentralSeries K L L 1 := fun {w} hw ↦ by
    rw [hΦ_sub w]; simp only [S, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
      (deriv_pow_mem_lcs1 D m (deriv_pow_mem_lcs1 D 1 (by simpa using hw)))
  have hΦ_sub_center : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 →
      Φ w - w ∈ LieAlgebra.center K L := fun {w} hw ↦ by
    rw [hΦ_sub w]; simp only [S, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (deriv_pow_mem_center D m (hDZ w hw))
  let F : L →ₗ[K] L := (LinearMap.id - projW) + Φ.toLinearEquiv.toLinearMap.comp projW
  have hF_v : ∀ {v : L}, v ∈ V → F v = v := fun {v} hv ↦ by
    simp [F, projW, Submodule.projectionOnto_apply_right hV (⟨v, hv⟩ : V)]
  have hF_w : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → F w = Φ w := fun {w} hw ↦ by
    have hw' : w ∈ W := hw
    simp [F, projW, Submodule.projectionOnto_apply_left hV (⟨w, hw'⟩ : W)]
  refine ⟨F, LieEquiv.isProperLocalAutomorphism_iff.mpr ⟨?_, ?_⟩⟩
  · rw [LieEquiv.isLocalAutomorphism_iff]; intro x
    obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV x
    by_cases hv0 : v = 0
    · refine ⟨Φ, ?_⟩; rw [hv0, zero_add, hF_w hw]
    · have hvW : v ∉ W := fun hvW ↦ hv0 <| by
        have hmem : v ∈ W ⊓ V := ⟨hvW, hv⟩
        rwa [hV.inf_eq_bot, Submodule.mem_bot] at hmem
      obtain ⟨f, hfW, hfv⟩ := exists_dual_eq_one_of_notMem W hvW
      have hf : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, f y = 0 := fun y hy ↦ hfW y hy
      let z := Φ w - w
      refine ⟨LieEquiv.rankOneShear f z hf (hΦ_sub_center hw) (hf z (hΦ_sub_W hw)), ?_⟩
      rw [LieEquiv.rankOneShear_apply, map_add, hF_v hv, hF_w hw, map_add, hfv, hf w hw,
        add_zero, one_smul]
      dsimp only [z]; abel
  · rintro ⟨φ, hφ⟩
    have hφ_eq : ∀ x : L, φ x = F x := fun x ↦ LinearMap.congr_fun hφ x
    obtain ⟨k, hk1, hDz, hDvan⟩ := exists_max_lcs_derivation_ne_zero D ⟨y₀, hy₀, hDy₀⟩
    obtain ⟨a, b, hb, hDab⟩ := exists_bracket_derivation_ne_zero hk1 D hDz
    have hab_lcs1 : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ a
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b)
    by_cases hk_eq : k = 1
    · obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV a
      obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV b
      have hw₁' : w₁ ∈ LieModule.lowerCentralSeries K L L 1 := hw₁
      have hw₂' : w₂ ∈ LieModule.lowerCentralSeries K L L 1 := hw₂
      have hrem_lcs2 : ⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆ ∈
          LieModule.lowerCentralSeries K L L (k + 1) := by
        rw [hk_eq]
        refine add_mem (add_mem (LieModule.lie_mem_lowerCentralSeries_succ v₁ hw₂') ?_)
          (LieModule.lie_mem_lowerCentralSeries_succ w₁ hw₂')
        rw [← lie_skew]; exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ v₂ hw₁')
      have hexp : ⁅v₁ + w₁, v₂ + w₂⁆ = ⁅v₁, v₂⁆ + (⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆) := by
        simp only [add_lie, lie_add]; abel
      have hDv1v2 : D ⁅v₁, v₂⁆ ≠ 0 := by
        rw [hexp, map_add, hDvan _ hrem_lcs2, add_zero] at hDab; exact hDab
      have hv1v2_lcs1 : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.lie_mem_lowerCentralSeries_succ v₁
          (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top v₂)
      have hiso := φ.map_lie v₁ v₂
      rw [hφ_eq ⁅v₁, v₂⁆, hφ_eq v₁, hφ_eq v₂, hF_w hv1v2_lcs1, hF_v hv₁, hF_v hv₂] at hiso
      exact hDv1v2 (hS_inj _ ((hΦ_sub ⁅v₁, v₂⁆).symm.trans (sub_eq_zero.mpr hiso)))
    · have hb_lcs1 : b ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.antitone_lowerCentralSeries K L L (by omega) hb
      obtain ⟨va, hva, wa, hwa, rfl⟩ := exists_decomp_of_isCompl hV a
      have hwa' : wa ∈ LieModule.lowerCentralSeries K L L 1 := hwa
      have hFa_eq : F (va + wa) = (va + wa) + (Φ wa - wa) := by
        rw [map_add, hF_v hva, hF_w hwa']; abel
      have hFb_eq : F b = b + (Φ b - b) := by rw [hF_w hb_lcs1]; abel
      have hiso := φ.map_lie (va + wa) b
      rw [hφ_eq ⁅va + wa, b⁆, hφ_eq (va + wa), hφ_eq b, hF_w hab_lcs1, hFa_eq, hFb_eq] at hiso
      simp only [add_lie, lie_add, center_bracket_left (hΦ_sub_center hwa'),
        center_bracket_right (hΦ_sub_center hb_lcs1), add_zero] at hiso
      rw [← add_lie] at hiso
      exact hDab (hS_inj _ ((hΦ_sub ⁅va + wa, b⁆).symm.trans (sub_eq_zero.mpr hiso)))

/-- **Corollary 4.4** (`\label{cor1}`): Let `L` be a nilpotent Lie algebra over an arbitrary
field `K` with `LieAlgebra.nilindex K L = p` (`5 ≤ p`). If
`⁅lowerCentralSeries K L L (p - 4), lowerCentralSeries K L L 1⁆ ≠ ⊥`, then `L` admits a proper
local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_bracket_lowerCentralSeries_ne_bot
    {p : ℕ} (hp5 : 5 ≤ p) (hp : LieAlgebra.nilindex K L = p)
    (hbr : ⁅LieModule.lowerCentralSeries K L L (p - 4),
      LieModule.lowerCentralSeries K L L 1⁆ ≠ ⊥) :
    ∃ F : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism F := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_bracket_ne_zero_of_lie_ne_bot hbr
  obtain ⟨hp1, _⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) (by omega : 2 ≤ p)).mp hp
  have : LieRing.IsNilpotent L :=
    LieAlgebra.isNilpotent_of_one_le_nilindex (hp ▸ (by omega : 1 ≤ p))
  have hcenter :=
    lcs_sub_two_le_center_of_nilindex_eq (K := K) (L := L) (p := p) (by omega : 2 ≤ p) hp
  refine exists_isProperLocalAutomorphism_of_oneAddAut (adDeriv x) (p - 1)
    (fun a b ↦ ?_) (adDeriv_pow_eq_zero_of_lcs_eq_bot x hp1) (fun z hz ↦ ?_) ⟨y, hy, hxy⟩
  · have ha : adDeriv (K := K) x a ∈ LieModule.lowerCentralSeries K L L (p - 3) := by
      rw [adDeriv_apply, ← lie_skew, show p - 3 = (p - 4) + 1 by omega]
      exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ a hx)
    have hb : adDeriv (K := K) x b ∈ LieModule.lowerCentralSeries K L L (p - 3) := by
      rw [adDeriv_apply, ← lie_skew, show p - 3 = (p - 4) + 1 by omega]
      exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ b hx)
    have hm := LieModule.lowerCentralSeries_bracket_le (p - 3) (p - 3)
      (LieSubmodule.lie_mem_lie ha hb)
    have hle := LieModule.antitone_lowerCentralSeries K L L
      (by omega : p - 1 ≤ (p - 3) + (p - 3) + 1) hm
    rwa [hp1, LieSubmodule.mem_bot] at hle
  · rw [adDeriv_apply]
    have hmem := LieModule.lowerCentralSeries_bracket_le (p - 4) 1 (LieSubmodule.lie_mem_lie hx hz)
    have hidx : (p - 4) + 1 + 1 = p - 2 := by omega
    rw [hidx] at hmem; exact hcenter hmem

/-- **Corollary 4.5**: Every nilpotent Lie algebra `L` over an arbitrary field `K` with nilindex `4`
admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_nilindex_eq_four
    (hp : LieAlgebra.nilindex K L = 4) :
    ∃ F : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism F := by
  obtain ⟨h3, h2⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) (by decide : 2 ≤ 4)).mp hp
  obtain ⟨x, y, hy, hxy⟩ := exists_bracket_ne_bot_of_lcs_succ_ne_bot (k := 1) h2
  have : LieRing.IsNilpotent L :=
    LieAlgebra.isNilpotent_of_one_le_nilindex (hp ▸ (by decide : 1 ≤ 4))
  have hcenter :=
    lcs_sub_two_le_center_of_nilindex_eq (K := K) (L := L) (p := 4) (by decide : 2 ≤ 4) hp
  refine exists_isProperLocalAutomorphism_of_oneAddAut (adDeriv x) 3
    (fun a b ↦ ?_) (adDeriv_pow_eq_zero_of_lcs_eq_bot x h3) (fun z hz ↦ ?_) ⟨y, hy, hxy⟩
  · have ha : adDeriv (K := K) x a ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ x
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top a)
    have hb : adDeriv (K := K) x b ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ x
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top b)
    have hm := LieModule.lowerCentralSeries_bracket_le 1 1 (LieSubmodule.lie_mem_lie ha hb)
    rwa [h3, LieSubmodule.mem_bot] at hm
  · rw [adDeriv_apply]; exact hcenter (LieModule.lie_mem_lowerCentralSeries_succ x hz)

/-- **Corollary 4.6**: Every non-abelian two-generated nilpotent Lie algebra `L` over a field `K`
of characteristic `≠ 2` admits a proper local Lie automorphism. -/
theorem exists_isProperLocalAutomorphism_of_two_generated
    [LieRing.IsNilpotent L] (h2 : (2 : K) ≠ 0) (hnonab : ¬ IsLieAbelian L)
    {x₁ x₂ : L} (hgen : LieSubalgebra.lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    ∃ F : L →ₗ[K] L, LieEquiv.IsProperLocalAutomorphism F := by
  have hp3 : 3 ≤ LieAlgebra.nilindex K L := three_le_nilindex_of_nonabelian (K := K) hnonab
  by_cases hp4 : 4 ≤ LieAlgebra.nilindex K L
  · obtain ⟨D, ⟨q, hq⟩, hcomm, hDZ, hDne⟩ :=
      exists_nilpotent_derivation_central_range_of_two_generated hp4 hgen
    exact exists_isProperLocalAutomorphism_of_oneAddAut D q hcomm hq hDZ hDne
  · obtain ⟨f₁, f₂, f₃, hflcs1, hf1x1, hf1x2, hf1br, hf2x1, hf2x2, hf2br,
      hf3x1, hf3x2, hf3br, hbr_cent, hbr_ne, hdecomp, hbr_eq⟩ :=
      two_gen_nilindex_three_data (by omega) hnonab hgen
    let F : L →ₗ[K] L := LinearMap.id + f₃.smulRight ⁅x₁, x₂⁆
    have hshear : ∀ (x : L) (g : Module.Dual K L),
        (∀ y ∈ LieModule.lowerCentralSeries K L L 1, g y = 0) →
        g ⁅x₁, x₂⁆ = 0 → g x ≠ 0 → ∃ φ : L ≃ₗ⁅K⁆ L, F x = φ x := by
      intro x g hg hgbr hgx
      let z := (f₃ x * (g x)⁻¹) • ⁅x₁, x₂⁆
      refine ⟨LieEquiv.rankOneShear g z hg (Submodule.smul_mem _ _ hbr_cent)
        (by dsimp only [z]; rw [map_smul, hgbr, smul_zero]), ?_⟩
      rw [LieEquiv.rankOneShear_apply]
      change x + f₃ x • ⁅x₁, x₂⁆ = x + g x • ((f₃ x * (g x)⁻¹) • ⁅x₁, x₂⁆)
      rw [smul_smul, mul_left_comm, mul_inv_cancel₀ hgx, mul_one]
    refine ⟨F, LieEquiv.isProperLocalAutomorphism_iff.mpr ⟨?_, ?_⟩⟩
    · rw [LieEquiv.isLocalAutomorphism_iff]; intro x
      by_cases hx1 : f₁ x ≠ 0
      · exact hshear x f₁ (fun y hy ↦ (hflcs1 y hy).1) hf1br hx1
      · push Not at hx1
        by_cases hx2 : f₂ x ≠ 0
        · exact hshear x f₂ (fun y hy ↦ (hflcs1 y hy).2) hf2br hx2
        · push Not at hx2
          have hbr_x2x1 : ⁅x₂, x₁⁆ = -⁅x₁, x₂⁆ := by rw [← lie_skew]
          let fwd : L →ₗ[K] L := LinearMap.id + f₁.smulRight x₁ + f₃.smulRight ⁅x₁, x₂⁆
          let inv : L →ₗ[K] L :=
            LinearMap.id - (2 : K)⁻¹ • (f₁.smulRight x₁ + f₃.smulRight ⁅x₁, x₂⁆)
          have hfwd_basis : ∀ u : L, fwd u =
              ((2 : K) * f₁ u) • x₁ + f₂ u • x₂ + ((2 : K) * f₃ u) • ⁅x₁, x₂⁆ := fun u ↦ by
            change u + f₁ u • x₁ + f₃ u • ⁅x₁, x₂⁆ = _; conv_lhs => rw [hdecomp u]
            simp only [map_add, map_smul, hf1x1, hf1x2, hf1br, hf3x1, hf3x2, hf3br,
              smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]; module
          let Ψ : L ≃ₗ⁅K⁆ L :=
            { toFun := fwd, map_add' := fwd.map_add, map_smul' := fwd.map_smul, invFun := inv
              left_inv := fun y ↦ by
                change (y + f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆) - (2 : K)⁻¹ •
                  (f₁ (y + f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆) • x₁ +
                    f₃ (y + f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆) • ⁅x₁, x₂⁆) = y
                simp only [map_add, map_smul, hf1x1, hf1br, hf3x1, hf3br, smul_eq_mul, mul_one,
                  mul_zero, add_zero, zero_add, sub_eq_add_neg, smul_add, smul_smul, neg_add,
                  ← neg_smul, add_assoc]
                have h1 : f₁ y • x₁ + -((2 : K)⁻¹ * (f₁ y + f₁ y)) • x₁ = 0 := by
                  rw [← add_smul]; convert zero_smul K x₁; field_simp; ring
                have h3 : f₃ y • ⁅x₁, x₂⁆ + -((2 : K)⁻¹ * (f₃ y + f₃ y)) • ⁅x₁, x₂⁆ = 0 := by
                  rw [← add_smul]; convert zero_smul K ⁅x₁, x₂⁆; field_simp; ring
                calc y + (f₁ y • x₁ + (f₃ y • ⁅x₁, x₂⁆ +
                      (-((2 : K)⁻¹ * (f₁ y + f₁ y)) • x₁ +
                        -((2 : K)⁻¹ * (f₃ y + f₃ y)) • ⁅x₁, x₂⁆)))
                    = y + ((f₁ y • x₁ + -((2 : K)⁻¹ * (f₁ y + f₁ y)) • x₁) +
                        (f₃ y • ⁅x₁, x₂⁆ + -((2 : K)⁻¹ * (f₃ y + f₃ y)) • ⁅x₁, x₂⁆)) := by abel
                  _ = y := by rw [h1, h3, add_zero, add_zero]
              right_inv := fun y ↦ by
                change (y - (2 : K)⁻¹ • (f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆)) +
                  f₁ (y - (2 : K)⁻¹ • (f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆)) • x₁ +
                  f₃ (y - (2 : K)⁻¹ • (f₁ y • x₁ + f₃ y • ⁅x₁, x₂⁆)) • ⁅x₁, x₂⁆ = y
                simp only [map_smul, map_add, hf1x1, hf1br, hf3x1, hf3br, smul_eq_mul,
                  mul_one, mul_zero, add_zero, zero_add, sub_eq_add_neg, smul_add, smul_smul,
                  neg_add, ← neg_smul, add_assoc]
                have h1 : -((2 : K)⁻¹ * f₁ y) • x₁ + (f₁ y + -((2 : K)⁻¹ * f₁ y)) • x₁ = 0 := by
                  rw [← add_smul]; convert zero_smul K x₁; field_simp; ring
                have h3 : -((2 : K)⁻¹ * f₃ y) • ⁅x₁, x₂⁆ +
                    (f₃ y + -((2 : K)⁻¹ * f₃ y)) • ⁅x₁, x₂⁆ = 0 := by
                  rw [← add_smul]; convert zero_smul K ⁅x₁, x₂⁆; field_simp; ring
                calc y + (-((2 : K)⁻¹ * f₁ y) • x₁ + (-((2 : K)⁻¹ * f₃ y) • ⁅x₁, x₂⁆ +
                      ((f₁ y + -((2 : K)⁻¹ * f₁ y)) • x₁ +
                        (f₃ y + -((2 : K)⁻¹ * f₃ y)) • ⁅x₁, x₂⁆)))
                    = y + ((-((2 : K)⁻¹ * f₁ y) • x₁ + (f₁ y + -((2 : K)⁻¹ * f₁ y)) • x₁) +
                        (-((2 : K)⁻¹ * f₃ y) • ⁅x₁, x₂⁆ +
                          (f₃ y + -((2 : K)⁻¹ * f₃ y)) • ⁅x₁, x₂⁆)) := by abel
                  _ = y := by rw [h1, h3, add_zero, add_zero]
              map_lie' := fun {a b} ↦ by
                have hΨab : fwd ⁅a, b⁆ = ((2 : K) * (f₁ a * f₂ b - f₂ a * f₁ b)) • ⁅x₁, x₂⁆ := by
                  rw [hbr_eq a b, map_smul]
                  change (f₁ a * f₂ b - f₂ a * f₁ b) •
                    (⁅x₁, x₂⁆ + f₁ ⁅x₁, x₂⁆ • x₁ + f₃ ⁅x₁, x₂⁆ • ⁅x₁, x₂⁆) = _
                  rw [hf1br, hf3br, zero_smul, add_zero, one_smul, ← two_smul K,
                    smul_smul, mul_comm]
                change fwd ⁅a, b⁆ = ⁅fwd a, fwd b⁆
                rw [hΨab, hfwd_basis a, hfwd_basis b]
                simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add,
                  add_zero, center_bracket_left hbr_cent, center_bracket_right hbr_cent, hbr_x2x1]
                module }
          refine ⟨Ψ, ?_⟩
          change x + f₃ x • ⁅x₁, x₂⁆ = x + f₁ x • x₁ + f₃ x • ⁅x₁, x₂⁆
          rw [hx1, zero_smul, add_zero]
    · rintro ⟨φ, hφ⟩
      have hφ_eq : ∀ y : L, φ y = F y := fun y ↦ LinearMap.congr_fun hφ y
      have hiso := φ.map_lie x₁ x₂
      rw [hφ_eq ⁅x₁, x₂⁆, hφ_eq x₁, hφ_eq x₂] at hiso
      change ⁅x₁, x₂⁆ + f₃ ⁅x₁, x₂⁆ • ⁅x₁, x₂⁆ =
        ⁅x₁ + f₃ x₁ • ⁅x₁, x₂⁆, x₂ + f₃ x₂ • ⁅x₁, x₂⁆⁆ at hiso
      rw [hf3br, hf3x1, hf3x2, one_smul, zero_smul, add_zero, add_zero] at hiso
      exact hbr_ne (by have h0 := congrArg (fun u ↦ u - ⁅x₁, x₂⁆) hiso; simpa using h0)

end CentralRangeAutomorphisms

end Papers.arxiv_2405_04209
