module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunsheng Ding, Zhonghua Sun, Qianqian Yan,
   "The Support Designs of Several Families of Lifted Linear Codes", arXiv:2407.15104 (v3),
   https://arxiv.org/abs/2407.15104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15104.HammingExamples

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Support $2$-Designs of the Lifted Binary $[15, 11, 3]$ Hamming Code

This module completes the formalization of Section 4.2, Example 26
(`main.tex:944–963`, `arXiv:2407.15104v3`) of Cunsheng Ding,
Zhonghua Sun, and Qianqian Yan, *The Support Designs of Several Families of Lifted Linear Codes*,
strictly under standard Lean axioms:

1. **Complete support-block characterization for weights $w \ge 6$**
   (`mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff`): a $w$-subset $S$ is the support
   of a codeword in $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ iff it avoids coloop affine hyperplanes
   (`#(S ∩ aff a) ≠ 1`) and, when $w = 7$, is not contained in any single affine hyperplane
   `aff a`.
2. **Exact block counts and complete designs** (`card_supportBlocks_liftedHamming_six`,
   `card_supportBlocks_liftedHamming_seven`, `card_supportBlocks_liftedHamming_eight`,
   `supportBlocks_liftedHamming_ge_nine`): exact cardinalities `#B_6 = 2485`, `#B_7 = 5475`,
   `#B_8 = 6315`, and equality `B_w = Finset.univ.powersetCard w` for $9 \le w \le 15$.
3. **Full summary, $\lambda_i$ erratum, and $\mathbb{F}_4$ instantiation**
   (`liftedHammingCode_two_four_two_example`,
   `liftedHammingCode_two_four_two_completeDesign_erratum`,
   `liftedHammingCode_two_four_two_galoisField_benchmark`): $[15, 11, 3]_4$ parameters, exact weight
   polynomial, all thirteen support $2$-designs (`w = 3..15`), refutation of `main.tex:958`'s
   printed $\lambda_i = \binom{15}{i}$ for $9 \le i \le 14$, and concrete witness on
   `GaloisField 2 2`.

## Source correspondence

* `main.tex` (`arXiv:2407.15104v3`, Section 4.2, Example 26,
  `944–963`):
  * Support characterization ($w \ge 6$): `mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff`.
  * Exact block counts ($w = 6, 7, 8$) and complete block families ($9 \le w \le 15$):
    `card_supportBlocks_liftedHamming_six`, `card_supportBlocks_liftedHamming_seven`,
    `card_supportBlocks_liftedHamming_eight`, `supportBlocks_liftedHamming_ge_nine`.
  * Complete Example 26 summary & `GaloisField 2 2` benchmark:
    `liftedHammingCode_two_four_two_example`,
    `liftedHammingCode_two_four_two_galoisField_benchmark`.
  * Erratum on $\lambda_i$ for $9 \le i \le 14$:
    `liftedHammingCode_two_four_two_completeDesign_erratum`.

## Formalization Notes

* `main.tex:958`: states that $\mathbb{D}_i(\mathcal{H}_{(2,4)}(2 \mid 2^2))$ is a
  $2$-$(15, i, \binom{15}{i})$ complete design for $9 \le i \le 15$. While the block family is
  indeed complete (`B_i = Finset.univ.powersetCard i`), the true $2$-design parameter is
  $\lambda_i = \binom{13}{i - 2}$, which differs from the block count $\binom{15}{i}$ for all
  $9 \le i \le 14$ (`liftedHammingCode_two_four_two_completeDesign_erratum`).
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function
open scoped BigOperators

section LiftedHammingExample26

/-- Local finite-type instance on `P24 = Projectivization (ZMod 2) (Fin 4 → ZMod 2)`. -/
noncomputable local instance instFintypeProjZModTwoFourLocal : Fintype P24 :=
  instFintypeProjZModTwoFour

/-- Local decidable equality instance on `P24 = Projectivization (ZMod 2) (Fin 4 → ZMod 2)`. -/
noncomputable local instance instDecidableEqProjZModTwoFourLocal : DecidableEq P24 :=
  instDecidableEqProjZModTwoFour

/-! ### 1. Support-block characterization for weights `w ≥ 6` -/

private lemma sum_univ_rep : ∑ p : P24, p.rep = 0 := by
  have hbij : ∑ p : P24, p.rep =
      ∑ v ∈ (Finset.univ.filter fun v : Fin 4 → ZMod 2 ↦ v ≠ 0), v := by
    refine Finset.sum_bij (fun p _ ↦ p.rep) ?_ (fun _ _ _ _ h ↦ rep_injective_zmod_two h) ?_
      fun _ _ ↦ rfl
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.rep_ne_zero⟩
    · intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      exact ⟨Projectivization.mk (ZMod 2) v hv0, Finset.mem_univ _, rep_mk_zmod_two v hv0⟩
  rw [hbij]
  decide

private lemma isZeroSum_compl_aff {a : Fin 4 → ZMod 2} (ha : a ≠ 0) :
    isZeroSum ((aff a)ᶜ) := by
  rw [isZeroSum_def]
  have hsum : ∑ p ∈ aff a ∪ (aff a)ᶜ, p.rep =
      ∑ p ∈ aff a, p.rep + ∑ p ∈ (aff a)ᶜ, p.rep :=
    Finset.sum_union (Finset.disjoint_left.mpr fun _ hp hc ↦ (Finset.mem_compl.mp hc) hp)
  rw [Finset.union_compl, sum_univ_rep, sum_aff_rep ha, zero_add] at hsum
  exact hsum.symm

private lemma card_compl_aff_cases {T : Finset P24} {a : Fin 4 → ZMod 2} (ha : a ≠ 0)
    (hT : isZeroSum T) (hsub : T ⊆ (aff a)ᶜ) :
    #T = 0 ∨ #T = 3 ∨ #T = 4 ∨ #T = 7 := by
  have hle : #T ≤ 7 := (Finset.card_le_card hsub).trans_eq (card_compl_aff ha)
  have hdiff : symmDiff ((aff a)ᶜ) T = (aff a)ᶜ \ T := by
    ext p; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (hsub h'.1) h'.2, fun h ↦ Or.inl h⟩
  have hzd : isZeroSum ((aff a)ᶜ \ T) := hdiff ▸ isZeroSum_symmDiff (isZeroSum_compl_aff ha) hT
  have hcd : #((aff a)ᶜ \ T) = 7 - #T := by
    rw [Finset.card_sdiff_of_subset hsub, card_compl_aff ha]
  by_cases h0 : #T = 0
  · left; exact h0
  have h3 := three_le_card_of_isZeroSum_ne_empty hT (Finset.card_pos.mp (Nat.pos_of_ne_zero h0))
  by_cases h7 : #T = 7
  · right; right; right; exact h7
  have h3' := three_le_card_of_isZeroSum_ne_empty hzd (Finset.card_pos.mp (by omega))
  omega

private lemma exists_ker_sumLin_eq {S T : Finset P24} (hsub : T ⊆ S) (hT : isZeroSum T) :
    ∃ f ∈ LinearMap.ker (sumLin S), suppSub S f = T := by
  let f : S → ZMod 2 := fun p ↦ if p.1 ∈ T then 1 else 0
  have hsupp : suppSub S f = T := by
    ext q
    constructor
    · intro hq
      have hqS := suppSub_subset S f hq
      have hm := mem_suppSub (S := S) (f := f) (p := ⟨q, hqS⟩).mp hq
      by_contra hqn
      simp [f, hqn] at hm
    · intro hq
      exact mem_suppSub (S := S) (f := f) (p := ⟨q, hsub hq⟩).mpr (by simp [f, hq])
  refine ⟨f, LinearMap.mem_ker.mpr ?_, hsupp⟩
  rw [← sum_rep_suppSub, hsupp, ← isZeroSum_def]
  exact hT

private lemma sumLin_single {S : Finset P24} (p : S) : sumLin S (Pi.single p 1) = p.1.rep := by
  have hsupp : suppSub S (Pi.single p (1 : ZMod 2)) = {p.1} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hqS := suppSub_subset S _ hq
      have hm := mem_suppSub (S := S) (f := Pi.single p (1 : ZMod 2)) (p := ⟨q, hqS⟩).mp hq
      by_contra hne
      have hne' : (⟨q, hqS⟩ : S) ≠ p := fun h ↦ hne (congrArg Subtype.val h)
      simp [hne'] at hm
    · intro hq
      subst hq
      exact mem_suppSub.mpr (by simp)
  rw [← sum_rep_suppSub, hsupp, Finset.sum_singleton]

private lemma exists_aff_of_compl_ker_sub {S : Finset P24} (y : S → ZMod 2) (hy0 : y ≠ 0)
    (hker : ∀ f ∈ LinearMap.ker (sumLin S), ∑ p : S, y p * f p = 0) :
    ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ ∀ p : S, a ⬝ᵥ p.1.rep = y p := by
  set L := sumLin S
  let ψ : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f ↦ ∑ p : S, y p * f p
      map_add' := fun f g ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring }
  have hsub : LinearMap.ker L ≤ LinearMap.ker ψ := fun f hf ↦ LinearMap.mem_ker.mpr (hker f hf)
  obtain ⟨Q, hQ⟩ := (LinearMap.range L).exists_isCompl
  let proj : (Fin 4 → ZMod 2) →ₗ[ZMod 2] LinearMap.range L :=
    LinearMap.linearProjOfIsCompl Q (LinearMap.range L).subtype Subtype.val_injective
      (by simpa using hQ)
  let g₀ : ((S → ZMod 2) ⧸ LinearMap.ker L) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (LinearMap.ker L) ψ hsub
  let g : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    g₀ ∘ₗ (L.quotKerEquivRange).symm.toLinearMap ∘ₗ proj
  let a : Fin 4 → ZMod 2 := fun i ↦ g (Pi.single i 1)
  have hdot : ∀ p : S, a ⬝ᵥ p.1.rep = y p := fun p ↦ by
    rw [← linearMap_eq_dotProduct, ← sumLin_single p]
    dsimp [g]
    have hproj : proj (L (Pi.single p (1 : ZMod 2))) =
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left Q (LinearMap.range L).subtype
        Subtype.val_injective (by simpa using hQ)
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩
    rw [hproj]
    have hq : (L.quotKerEquivRange).symm
        ⟨L (Pi.single p (1 : ZMod 2)), LinearMap.mem_range_self L _⟩ =
        Submodule.Quotient.mk (Pi.single p (1 : ZMod 2)) :=
      (L.quotKerEquivRange).symm_apply_apply (Submodule.Quotient.mk (Pi.single p (1 : ZMod 2)))
    rw [hq, Submodule.liftQ_apply]
    change ∑ q : S, y q * (Pi.single p (1 : ZMod 2) : S → ZMod 2) q = y p
    rw [Finset.sum_eq_single p (fun q _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp
  have ha0 : a ≠ 0 := fun h0 ↦ by
    apply hy0; ext p; have h := hdot p; simp [h0] at h; exact h.symm
  exact ⟨a, ha0, hdot⟩

private lemma exists_dual_not_mem_of_notMem {V : Type*} [Fintype V]
    (W : Submodule (ZMod 2) (V → ZMod 2)) {x : V → ZMod 2} (hx : x ∉ W) :
    ∃ y : V → ZMod 2, (∑ v : V, y v * x v = 1) ∧ ∀ w ∈ W, ∑ v : V, y v * w v = 0 := by
  classical
  let q := W.mkQ
  have hqx0 : q x ≠ 0 := by
    simpa [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx
  have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ q x) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have h0 : c 0 • q x = 0 := by simpa using hc
      rcases smul_eq_zero.mp h0 with h | h
      · simpa [Fin.eq_zero i] using h
      · exact absurd h hqx0
  let L₁ := Submodule.span (ZMod 2) (Set.range fun _ : Fin 1 ↦ q x)
  obtain ⟨Q, hQ⟩ := L₁.exists_isCompl
  let b := Module.Basis.span hli
  let proj := LinearMap.linearProjOfIsCompl Q L₁.subtype Subtype.val_injective (by simpa using hQ)
  let ψ : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (b.constr (ZMod 2) fun _ ↦ 1) ∘ₗ proj ∘ₗ q
  let y : V → ZMod 2 := fun v ↦ ψ (Pi.single v 1)
  have hψ : ∀ f : V → ZMod 2, ψ f = ∑ v : V, y v * f v := fun f ↦ by
    have hf : f = ∑ v : V, f v • Pi.single v (1 : ZMod 2) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by simp [y, map_smul, smul_eq_mul, mul_comm]
  refine ⟨y, ?_, fun w hw ↦ ?_⟩
  · rw [← hψ x]; dsimp [ψ]
    have hm : q x ∈ L₁ := Submodule.subset_span ⟨0, rfl⟩
    have hp : proj (q x) = ⟨q x, hm⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left Q L₁.subtype Subtype.val_injective
        (by simpa using hQ) ⟨q x, hm⟩
    rw [hp, ← Module.Basis.span_apply hli 0, Module.Basis.constr_basis]
  · rw [← hψ w]; dsimp [ψ]
    have hqw : q w = 0 := by
      simpa [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hw
    simp [hqw]

private lemma card_sdiff_ge_three_of_no_cover {S S₁ : Finset P24} (hsub : S₁ ⊆ S)
    (hz1 : isZeroSum S₁) (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1)
    (hno : ¬ ∃ T₁ T₂ : Finset P24, T₁ ⊆ S ∧ T₂ ⊆ S ∧
      isZeroSum T₁ ∧ isZeroSum T₂ ∧ T₁ ∪ T₂ = S) :
    3 ≤ #(S \ S₁) := by
  by_contra hlt
  rcases (by omega : #(S \ S₁) = 0 ∨ #(S \ S₁) = 1 ∨ #(S \ S₁) = 2) with h0 | h1 | h2
  · have heq : S₁ = S := Finset.eq_of_subset_of_card_le hsub (by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega)
    exact hno ⟨S₁, ∅, hsub, Finset.empty_subset S, hz1, isZeroSum_empty,
      by rw [Finset.union_empty, heq]⟩
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpS : p ∈ S := Finset.sdiff_subset (hp ▸ Finset.mem_singleton_self p)
    obtain ⟨T, hTS, hzT, hpT⟩ := exists_isZeroSum_mem_of_no_coloop hpS hnc
    refine hno ⟨S₁, T, hsub, hTS, hz1, hzT,
      Finset.Subset.antisymm (Finset.union_subset hsub hTS) fun q hq ↦ ?_⟩
    by_cases hq1 : q ∈ S₁
    · exact Finset.mem_union_left _ hq1
    · have hqR : q ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hq, hq1⟩
      rw [hp, Finset.mem_singleton] at hqR; exact Finset.mem_union_right _ (hqR ▸ hpT)
  · obtain ⟨p₁, p₂, hpne, hp⟩ := Finset.card_eq_two.mp h2
    obtain ⟨T₁, hT1S, hzT1, hp1T1⟩ :=
      exists_isZeroSum_mem_of_no_coloop (p₀ := p₁) (Finset.sdiff_subset (by rw [hp]; simp)) hnc
    obtain ⟨T₂, hT2S, hzT2, hp2T2⟩ :=
      exists_isZeroSum_mem_of_no_coloop (p₀ := p₂) (Finset.sdiff_subset (by rw [hp]; simp)) hnc
    have hcov : ∀ {T : Finset P24}, T ⊆ S → isZeroSum T → p₁ ∈ T → p₂ ∈ T → False :=
      fun {T} hTS hzT h1T h2T ↦ hno ⟨S₁, T, hsub, hTS, hz1, hzT,
        Finset.Subset.antisymm (Finset.union_subset hsub hTS) fun q hq ↦ by
          by_cases hq1 : q ∈ S₁
          · exact Finset.mem_union_left _ hq1
          · have hqR : q ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hq, hq1⟩
            rw [hp, Finset.mem_insert, Finset.mem_singleton] at hqR
            rcases hqR with rfl | rfl <;> exact Finset.mem_union_right _ ‹_›⟩
    by_cases h21 : p₂ ∈ T₁
    · exact hcov hT1S hzT1 hp1T1 h21
    by_cases h12 : p₁ ∈ T₂
    · exact hcov hT2S hzT2 h12 hp2T2
    have hsdS : symmDiff T₁ T₂ ⊆ S := fun q hq ↦ by
      rw [Finset.mem_symmDiff] at hq; exact hq.elim (fun h ↦ hT1S h.1) (fun h ↦ hT2S h.1)
    exact hcov hsdS (isZeroSum_symmDiff hzT1 hzT2)
      (Finset.mem_symmDiff.mpr (Or.inl ⟨hp1T1, h12⟩))
      (Finset.mem_symmDiff.mpr (Or.inr ⟨hp2T2, h21⟩))

private lemma exists_aff_of_max_zeroSum_subset {S S₁ : Finset P24} (hsub : S₁ ⊆ S)
    (hz1 : isZeroSum S₁) (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1)
    (hno : ¬ ∃ T₁ T₂ : Finset P24, T₁ ⊆ S ∧ T₂ ⊆ S ∧
      isZeroSum T₁ ∧ isZeroSum T₂ ∧ T₁ ∪ T₂ = S) :
    ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ S₁ ⊆ (aff a)ᶜ ∧ S ∩ aff a ⊆ S \ S₁ ∧
      3 ≤ #(S ∩ aff a) := by
  set R := S \ S₁
  let res : LinearMap.ker (sumLin S) →ₗ[ZMod 2] (R → ZMod 2) :=
    { toFun := fun f p ↦ f.1 ⟨p.1, Finset.sdiff_subset p.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h1_notMem : (fun _ : R ↦ (1 : ZMod 2)) ∉ LinearMap.range res := by
    rintro ⟨⟨f, hf⟩, hfeq⟩
    have hRsub : R ⊆ suppSub S f := fun p hp ↦ by
      have h1 : f ⟨p, Finset.sdiff_subset hp⟩ = 1 := congrFun hfeq ⟨p, hp⟩
      exact mem_suppSub (S := S) (f := f) (p := ⟨p, Finset.sdiff_subset hp⟩).mpr
        (by rw [h1]; decide)
    refine hno ⟨S₁, suppSub S f, hsub, suppSub_subset S f, hz1, isZeroSum_suppSub hf,
      Finset.Subset.antisymm (Finset.union_subset hsub (suppSub_subset S f)) fun q hq ↦ ?_⟩
    by_cases hq1 : q ∈ S₁
    · exact Finset.mem_union_left _ hq1
    · exact Finset.mem_union_right _ (hRsub (Finset.mem_sdiff.mpr ⟨hq, hq1⟩))
  obtain ⟨y, hy1, hyker⟩ := exists_dual_not_mem_of_notMem (LinearMap.range res) h1_notMem
  let yExt : S → ZMod 2 := fun p ↦ if h : p.1 ∈ R then y ⟨p.1, h⟩ else 0
  have hyExt_sum : ∑ p : S, yExt p = ∑ p : R, y p := by
    have hsplit : ∑ p : S, yExt p = ∑ p ∈ Finset.univ.filter (fun p : S ↦ p.1 ∈ R), yExt p := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      rw [Finset.mem_filter, not_and] at hp; simp [yExt, hp (Finset.mem_univ p)]
    rw [hsplit]
    exact Finset.sum_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : R))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : R ↦ x.1) h))
      (fun p _ ↦ ⟨⟨p.1, Finset.sdiff_subset p.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      (fun p hp ↦ by simp [yExt, (Finset.mem_filter.mp hp).2])
  have hyExt_ne : yExt ≠ 0 := fun h0 ↦ by
    have hsum1 : ∑ p : R, y p = 1 := by simpa using hy1
    have hzero : ∀ p : R, y p = 0 := fun p ↦ by
      simpa [yExt, p.2] using congrFun h0 ⟨p.1, Finset.sdiff_subset p.2⟩
    simp [hzero] at hsum1
  have hyExt_ker : ∀ f ∈ LinearMap.ker (sumLin S), ∑ p : S, yExt p * f p = 0 := by
    intro f hf
    have hsplit : ∑ p : S, yExt p * f p =
        ∑ p ∈ Finset.univ.filter (fun p : S ↦ p.1 ∈ R), yExt p * f p := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
      rw [Finset.mem_filter, not_and] at hp; simp [yExt, hp (Finset.mem_univ p)]
    rw [hsplit]
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : S ↦ p.1 ∈ R), yExt p * f p =
        ∑ p : R, y p * f ⟨p.1, Finset.sdiff_subset p.2⟩ :=
      Finset.sum_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : R))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : R ↦ x.1) h))
        (fun p _ ↦ ⟨⟨p.1, Finset.sdiff_subset p.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
        (fun p hp ↦ by simp [yExt, (Finset.mem_filter.mp hp).2])
    rw [hbij]; exact hyker (res ⟨f, hf⟩) ⟨⟨f, hf⟩, rfl⟩
  obtain ⟨a, ha0, hdot⟩ := exists_aff_of_compl_ker_sub yExt hyExt_ne hyExt_ker
  have hS1_compl : S₁ ⊆ (aff a)ᶜ := fun p hp ↦ by
    rw [Finset.mem_compl, mem_aff, not_not]
    have hpR : p ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hp
    simpa [yExt, hpR] using hdot ⟨p, hsub hp⟩
  have hinter_sub : S ∩ aff a ⊆ R := fun p hp ↦ by
    rw [Finset.mem_inter] at hp
    exact Finset.mem_sdiff.mpr ⟨hp.1, fun hp1 ↦ (Finset.mem_compl.mp (hS1_compl hp1)) hp.2⟩
  have hodd : (#(S ∩ aff a) : ZMod 2) = 1 := by
    have hcard : (#(S ∩ aff a) : ZMod 2) = ∑ p : S, if p.1 ∈ aff a then (1 : ZMod 2) else 0 := by
      have h1 : #(S ∩ aff a) = #(Finset.univ.filter (fun p : S ↦ p.1 ∈ aff a)) :=
        Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_inter.mp hp).1⟩)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p hp ↦ ⟨p.1, Finset.mem_inter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      rw [h1, Finset.card_filter]; simp
    have heq_y : ∀ p : S, (if p.1 ∈ aff a then (1 : ZMod 2) else 0) = yExt p := fun p ↦ by
      rw [← hdot p]
      by_cases hpa : p.1 ∈ aff a
      · rcases zmod_two_eq_zero_or_one (a ⬝ᵥ p.1.rep) with h | h
        · exact absurd h (mem_aff.mp hpa)
        · simp [hpa, h]
      · have hz : a ⬝ᵥ p.1.rep = 0 := by simpa [mem_aff] using hpa
        simp [hpa, hz]
    rw [hcard, Finset.sum_congr rfl fun p _ ↦ heq_y p, hyExt_sum]
    simpa using hy1
  have hne0 : #(S ∩ aff a) ≠ 0 := fun h0 ↦ by simp [h0] at hodd
  have hne1 : #(S ∩ aff a) ≠ 1 := fun h1 ↦ hnc ⟨a, ha0, h1⟩
  have hne2 : #(S ∩ aff a) ≠ 2 := fun h2 ↦ by rw [h2] at hodd; exact absurd hodd (by decide)
  exact ⟨a, ha0, hS1_compl, hinter_sub, by omega⟩

private lemma exists_max_zeroSum_gt_half {S : Finset P24} (hSne : S.Nonempty)
    (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1) :
    ∃ S₁ ⊆ S, isZeroSum S₁ ∧ #S < 2 * #S₁ ∧
      ∀ T ⊆ S, isZeroSum T → #T ≤ #S₁ := by
  classical
  set K₀ := LinearMap.ker (sumLin S)
  have : Finite K₀ := Subtype.finite
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  obtain ⟨f₀, -, hf₀max⟩ := Finset.exists_max_image (Finset.univ : Finset K₀)
    (fun f ↦ #(suppSub S f.1)) ⟨0, Finset.mem_univ _⟩
  set S₁ := suppSub S f₀.1
  have hS1_sub : S₁ ⊆ S := suppSub_subset S f₀.1
  have hS1_zs : isZeroSum S₁ := isZeroSum_suppSub f₀.2
  have hmax : ∀ T ⊆ S, isZeroSum T → #T ≤ #S₁ := fun T hTS hzT ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_ker_sumLin_eq hTS hzT; exact hf₀max ⟨f, hf⟩ (Finset.mem_univ _)
  have hhalf_p : ∀ p : S, 2 * #(Finset.univ.filter fun f : K₀ ↦ f.1 p ≠ 0) = Fintype.card K₀ := by
    intro p
    obtain ⟨T, hTS, hzT, hpT⟩ := exists_isZeroSum_mem_of_no_coloop p.2 hnc
    obtain ⟨g, hg, hg_eq⟩ := exists_ker_sumLin_eq hTS hzT
    let g₀ : K₀ := ⟨g, hg⟩
    have hg₀p : g₀.1 p ≠ 0 := mem_suppSub.mp (hg_eq.symm ▸ hpT)
    have hbij : #(Finset.univ.filter fun f : K₀ ↦ f.1 p = 0) =
        #(Finset.univ.filter fun f : K₀ ↦ f.1 p ≠ 0) := by
      refine Finset.card_bij (fun f _ ↦ f + g₀) ?_ (fun a _ b _ h ↦ by simpa using h) ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change f.1 p + g₀.1 p ≠ 0
        rw [hf.2, zero_add]; exact hg₀p
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨f + g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change f.1 p + g₀.1 p = 0
          rcases zmod_two_eq_zero_or_one (f.1 p) with h | h <;>
            rcases zmod_two_eq_zero_or_one (g₀.1 p) with h' | h'
          · exact absurd h hf.2
          · exact absurd h hf.2
          · exact absurd h' hg₀p
          · rw [h, h']; decide
        · ext x
          change (f.1 x + g₀.1 x) + g₀.1 x = f.1 x
          rcases zmod_two_eq_zero_or_one (f.1 x) with hx | hx <;>
            rcases zmod_two_eq_zero_or_one (g₀.1 x) with hg' | hg' <;>
            · rw [hx, hg']; decide
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K₀))
      (p := fun f : K₀ ↦ f.1 p ≠ 0)
    simp only [not_not, Finset.card_univ] at hsplit
    omega
  have hK₀_ge2 : 2 ≤ Fintype.card K₀ := by
    obtain ⟨p, hp⟩ := hSne
    obtain ⟨T, hTS, hzT, hpT⟩ := exists_isZeroSum_mem_of_no_coloop hp hnc
    obtain ⟨g, hg, hg_eq⟩ := exists_ker_sumLin_eq hTS hzT
    have hne : (⟨g, hg⟩ : K₀) ≠ 0 := fun h0 ↦ by
      have hsub_eq := congrArg (fun x : K₀ ↦ suppSub S x.1) h0
      rw [hg_eq] at hsub_eq
      have h0e : suppSub S (0 : S → ZMod 2) = ∅ := by
        ext q; constructor
        · intro hq
          have hm := mem_suppSub (S := S) (f := (0 : S → ZMod 2))
            (p := ⟨q, suppSub_subset S _ hq⟩).mp hq
          simp at hm
        · simp
      change T = suppSub S (0 : S → ZMod 2) at hsub_eq
      rw [h0e] at hsub_eq; exact absurd (hsub_eq ▸ hpT) (Finset.notMem_empty p)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨g, hg⟩, 0, hne⟩
  have hsum_eq : 2 * ∑ f : K₀, #(suppSub S f.1) = #S * Fintype.card K₀ := by
    have hcard_supp : ∀ f : K₀, #(suppSub S f.1) =
        ∑ p : S, if f.1 p ≠ 0 then 1 else 0 := fun f ↦ by
      have hbij : #(suppSub S f.1) = #(Finset.univ.filter fun p : S ↦ f.1 p ≠ 0) :=
        Finset.card_bij (fun q hq ↦ ⟨q, suppSub_subset S f.1 hq⟩)
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_suppSub.mp hq⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p hp ↦ ⟨p.1, mem_suppSub.mpr (Finset.mem_filter.mp hp).2, rfl⟩)
      rw [hbij, Finset.card_filter]
    rw [Finset.sum_congr rfl fun f _ ↦ hcard_supp f, Finset.sum_comm, Finset.mul_sum]
    have hsum_p : ∀ p : S, 2 * ∑ f : K₀, (if f.1 p ≠ 0 then 1 else 0) = Fintype.card K₀ := by
      intro p; rw [← Finset.card_filter]; exact hhalf_p p
    rw [Finset.sum_congr rfl fun p _ ↦ hsum_p p, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_coe]
  have hsum_le : ∑ f : K₀, #(suppSub S f.1) ≤ (Fintype.card K₀ - 1) * #S₁ := by
    have h0 : #(suppSub S (0 : K₀).1) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hm := mem_suppSub (S := S) (f := (0 : S → ZMod 2))
        (p := ⟨q, suppSub_subset S _ hq⟩).mp hq
      simp at hm
    have herase : ∑ f : K₀, #(suppSub S f.1) =
        ∑ f ∈ (Finset.univ : Finset K₀).erase 0, #(suppSub S f.1) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset K₀) _ (Finset.mem_univ 0), h0, zero_add]
    rw [herase]
    calc ∑ f ∈ (Finset.univ : Finset K₀).erase 0, #(suppSub S f.1)
        ≤ ∑ _f ∈ (Finset.univ : Finset K₀).erase 0, #S₁ :=
          Finset.sum_le_sum fun f _ ↦ hf₀max f (Finset.mem_univ _)
      _ = (Fintype.card K₀ - 1) * #S₁ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ]
  have hlt_mul : #S * Fintype.card K₀ < (2 * #S₁) * Fintype.card K₀ := by
    have hpos_S : 0 < #S := Finset.card_pos.mpr hSne
    have hle1 : #S * Fintype.card K₀ ≤ 2 * ((Fintype.card K₀ - 1) * #S₁) :=
      hsum_eq ▸ Nat.mul_le_mul_left 2 hsum_le
    have hS1_pos : 0 < #S₁ := by
      by_contra h0
      have hS1_0 : #S₁ = 0 := by omega
      rw [hS1_0, mul_zero, mul_zero] at hle1
      rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle1) with hS0 | hK0 <;> omega
    have hsub1 : Fintype.card K₀ - 1 + 1 = Fintype.card K₀ := by omega
    have hle2 : 2 * ((Fintype.card K₀ - 1) * #S₁) < 2 * (Fintype.card K₀ * #S₁) := by
      calc 2 * ((Fintype.card K₀ - 1) * #S₁)
          < 2 * ((Fintype.card K₀ - 1) * #S₁ + #S₁) := by omega
        _ = 2 * ((Fintype.card K₀ - 1 + 1) * #S₁) := by ring
        _ = 2 * (Fintype.card K₀ * #S₁) := by rw [hsub1]
    have hlt := lt_of_le_of_lt hle1 hle2; linarith
  exact ⟨S₁, hS1_sub, hS1_zs, Nat.lt_of_mul_lt_mul_right hlt_mul, hmax⟩

private lemma isZeroSum_sdiff_of_subset_compl_aff {a : Fin 4 → ZMod 2} (ha : a ≠ 0)
    {R₁ : Finset P24} (hR1 : R₁ ⊆ aff a) {q : P24} (hq : q ∈ (aff a)ᶜ)
    (hsum_eq : ∑ p ∈ R₁, p.rep = q.rep) :
    isZeroSum (((aff a)ᶜ \ {q}) ∪ R₁) := by
  rw [isZeroSum_def]
  have hdisj1 : Disjoint ((aff a)ᶜ \ {q}) R₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp hx1).1) (hR1 hx2)
  rw [Finset.sum_union hdisj1]
  have hcompl_split : ∑ p ∈ (aff a)ᶜ, p.rep = q.rep + ∑ p ∈ (aff a)ᶜ \ {q}, p.rep := by
    have h := Finset.add_sum_erase ((aff a)ᶜ) (fun p ↦ p.rep) hq
    rw [Finset.erase_eq] at h; exact h.symm
  have hcompl0 : ∑ p ∈ (aff a)ᶜ, p.rep = 0 := by
    rw [← isZeroSum_def]; exact isZeroSum_compl_aff ha
  rw [hcompl0] at hcompl_split
  have hsub : ∑ p ∈ (aff a)ᶜ \ {q}, p.rep = q.rep := by
    have h := congrArg (fun v ↦ q.rep + v) hcompl_split
    rw [add_zero, ← add_assoc] at h
    have h2 : q.rep + q.rep = 0 := by ext i; simp [CharTwo.add_self_eq_zero]
    rw [h2, zero_add] at h; exact h.symm
  rw [hsub, hsum_eq]; ext i; simp [CharTwo.add_self_eq_zero]

private lemma isZeroSum_union_of_compl_aff {a : Fin 4 → ZMod 2} (ha : a ≠ 0)
    {R₁ : Finset P24} (hR1 : R₁ ⊆ aff a) (hsum0 : ∑ p ∈ R₁, p.rep = 0) :
    isZeroSum ((aff a)ᶜ ∪ R₁) := by
  rw [isZeroSum_def]
  have hdisj : Disjoint ((aff a)ᶜ) R₁ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_compl.mp hx1) (hR1 hx2)
  rw [Finset.sum_union hdisj]
  have hcompl0 : ∑ p ∈ (aff a)ᶜ, p.rep = 0 := by
    rw [← isZeroSum_def]; exact isZeroSum_compl_aff ha
  rw [hcompl0, hsum0, add_zero]

private lemma exists_cover_of_compl_aff_subset {S : Finset P24} {a : Fin 4 → ZMod 2} (ha : a ≠ 0)
    (hcsub : (aff a)ᶜ ⊆ S) (hge2 : 2 ≤ #(S ∩ aff a)) :
    ∃ T₁ T₂ : Finset P24, T₁ ⊆ S ∧ T₂ ⊆ S ∧ isZeroSum T₁ ∧ isZeroSum T₂ ∧ T₁ ∪ T₂ = S := by
  set R := S ∩ aff a
  have hRS : R ⊆ S := Finset.inter_subset_left
  have hRa : R ⊆ aff a := Finset.inter_subset_right
  have hSR : (aff a)ᶜ ∪ R = S := by
    ext p; simp only [Finset.mem_union, Finset.mem_compl, R, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim (fun hp ↦ hcsub (Finset.mem_compl.mpr hp)) And.left,
      fun hp ↦ by by_cases hpa : p ∈ aff a <;> [exact Or.inr ⟨hp, hpa⟩; exact Or.inl hpa]⟩
  have hsum_even : ∀ {R₀ : Finset P24}, R₀ ⊆ aff a → Even #R₀ →
      a ⬝ᵥ (∑ p ∈ R₀, p.rep) = 0 := by
    intro R₀ hR₀ hev
    rw [dotProduct_sum]
    have h1 : ∑ p ∈ R₀, a ⬝ᵥ p.rep = ∑ _p ∈ R₀, (1 : ZMod 2) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rcases zmod_two_eq_zero_or_one (a ⬝ᵥ p.rep) with h | h
        · exact absurd h (mem_aff.mp (hR₀ hp))
        · exact h
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨m, hm⟩ := hev
    rw [hm, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  have hmk_even : ∀ {R₀ : Finset P24}, R₀ ⊆ R → Even #R₀ →
      ∀ (hv : ∑ p ∈ R₀, p.rep ≠ 0),
        let q := Projectivization.mk (ZMod 2) (∑ p ∈ R₀, p.rep) hv
        q ∈ (aff a)ᶜ ∧ isZeroSum (((aff a)ᶜ \ {q}) ∪ R₀) ∧ (((aff a)ᶜ \ {q}) ∪ R₀) ⊆ S ∧
          isZeroSum (insert q R₀) ∧ insert q R₀ ⊆ S := by
    intro R₀ hR₀ hev hv
    let v := ∑ p ∈ R₀, p.rep
    let q := Projectivization.mk (ZMod 2) v hv
    have hq_rep : q.rep = v := rep_mk_zmod_two v hv
    have hq_compl : q ∈ (aff a)ᶜ := by
      rw [Finset.mem_compl, mem_aff, not_not, hq_rep]; exact hsum_even (hR₀.trans hRa) hev
    have hq_notMem : q ∉ R₀ := fun hqR ↦ (Finset.mem_compl.mp hq_compl) (hRa (hR₀ hqR))
    have hzs_ins : isZeroSum (insert q R₀) := by
      rw [isZeroSum_def, Finset.sum_insert hq_notMem, hq_rep]
      ext i; exact CharTwo.add_self_eq_zero ((∑ p ∈ R₀, p.rep) i)
    exact ⟨hq_compl, isZeroSum_sdiff_of_subset_compl_aff ha (hR₀.trans hRa) hq_compl hq_rep.symm,
      Finset.union_subset (Finset.sdiff_subset.trans hcsub) (hR₀.trans hRS), hzs_ins,
      Finset.insert_subset (hcsub hq_compl) (hR₀.trans hRS)⟩
  rcases Nat.even_or_odd #R with hev | hodd
  · by_cases hv : ∑ p ∈ R, p.rep = 0
    · exact ⟨(aff a)ᶜ, R, hcsub, hRS, isZeroSum_compl_aff ha, by rw [isZeroSum_def]; exact hv, hSR⟩
    · obtain ⟨_, _, _, hzs, hsub⟩ := hmk_even Finset.Subset.rfl hev hv
      refine ⟨(aff a)ᶜ, insert (Projectivization.mk (ZMod 2) (∑ p ∈ R, p.rep) hv) R,
        hcsub, hsub, isZeroSum_compl_aff ha, hzs,
        Finset.Subset.antisymm (Finset.union_subset hcsub hsub) fun p hp ↦ ?_⟩
      rw [← hSR] at hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact Finset.mem_union_left _ hp1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hp2)
  · obtain ⟨p₁, p₂, hpne, hp1R, hp2R⟩ : ∃ p₁ p₂, p₁ ≠ p₂ ∧ p₁ ∈ R ∧ p₂ ∈ R := by
      obtain ⟨p₁, hp1⟩ := Finset.card_pos.mp (by omega : 0 < #R)
      obtain ⟨p₂, hp2⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hp1]; omega : 0 < #(R.erase p₁))
      exact ⟨p₁, p₂, (Finset.mem_erase.mp hp2).1.symm, hp1, (Finset.mem_erase.mp hp2).2⟩
    set R₁ := R.erase p₁
    set R₂ := R.erase p₂
    have hev1 : Even #R₁ := by
      rw [Finset.card_erase_of_mem hp1R]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have hev2 : Even #R₂ := by
      rw [Finset.card_erase_of_mem hp2R]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have hR1R2_union : R₁ ∪ R₂ = R := by
      ext p; simp only [R₁, R₂, Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hp ↦ by
        by_cases h1 : p = p₁ <;> [exact Or.inr ⟨h1 ▸ hpne, hp⟩; exact Or.inl ⟨h1, hp⟩]⟩
    have hne_sums : ∑ p ∈ R₁, p.rep ≠ ∑ p ∈ R₂, p.rep := fun heq ↦ by
      have h1 : p₁.rep + ∑ p ∈ R₁, p.rep = ∑ p ∈ R, p.rep := Finset.add_sum_erase R _ hp1R
      have h2 : p₂.rep + ∑ p ∈ R₂, p.rep = ∑ p ∈ R, p.rep := Finset.add_sum_erase R _ hp2R
      rw [heq] at h1
      exact hpne (rep_injective_zmod_two (add_right_cancel (h1.trans h2.symm)))
    by_cases hv1 : ∑ p ∈ R₁, p.rep = 0
    · have hv2 : ∑ p ∈ R₂, p.rep ≠ 0 := fun h ↦ hne_sums (hv1.trans h.symm)
      obtain ⟨_, _, _, hz2, hs2⟩ := hmk_even (Finset.erase_subset p₂ R) hev2 hv2
      have hs1 : (aff a)ᶜ ∪ R₁ ⊆ S :=
        Finset.union_subset hcsub ((Finset.erase_subset p₁ R).trans hRS)
      refine ⟨(aff a)ᶜ ∪ R₁, insert _ R₂, hs1, hs2,
        isZeroSum_union_of_compl_aff ha ((Finset.erase_subset p₁ R).trans hRa) hv1, hz2,
        Finset.Subset.antisymm (Finset.union_subset hs1 hs2) fun p hp ↦ ?_⟩
      rw [← hSR, ← hR1R2_union, Finset.mem_union, Finset.mem_union] at hp
      rcases hp with hp | hp | hp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hp)
    · by_cases hv2 : ∑ p ∈ R₂, p.rep = 0
      · obtain ⟨_, _, _, hz1, hs1⟩ := hmk_even (Finset.erase_subset p₁ R) hev1 hv1
        have hs2 : (aff a)ᶜ ∪ R₂ ⊆ S :=
          Finset.union_subset hcsub ((Finset.erase_subset p₂ R).trans hRS)
        refine ⟨insert _ R₁, (aff a)ᶜ ∪ R₂, hs1, hs2, hz1,
          isZeroSum_union_of_compl_aff ha ((Finset.erase_subset p₂ R).trans hRa) hv2,
          Finset.Subset.antisymm (Finset.union_subset hs1 hs2) fun p hp ↦ ?_⟩
        rw [← hSR, ← hR1R2_union, Finset.mem_union, Finset.mem_union] at hp
        rcases hp with hp | hp | hp
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hp)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hp)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
      · set q₁ := Projectivization.mk (ZMod 2) (∑ p ∈ R₁, p.rep) hv1
        set q₂ := Projectivization.mk (ZMod 2) (∑ p ∈ R₂, p.rep) hv2
        have hqne : q₁ ≠ q₂ := fun heq ↦ by
          apply hne_sums
          have := congrArg Projectivization.rep heq
          rwa [rep_mk_zmod_two, rep_mk_zmod_two] at this
        obtain ⟨_, hz1, hs1, _, _⟩ := hmk_even (Finset.erase_subset p₁ R) hev1 hv1
        obtain ⟨_, hz2, hs2, _, _⟩ := hmk_even (Finset.erase_subset p₂ R) hev2 hv2
        refine ⟨((aff a)ᶜ \ {q₁}) ∪ R₁, ((aff a)ᶜ \ {q₂}) ∪ R₂, hs1, hs2, hz1, hz2,
          Finset.Subset.antisymm (Finset.union_subset hs1 hs2) fun p hp ↦ ?_⟩
        rw [← hSR, ← hR1R2_union, Finset.mem_union, Finset.mem_union] at hp
        rcases hp with hp | hp | hp
        · by_cases h1 : p = q₁
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hp, Finset.notMem_singleton.mpr (h1 ▸ hqne)⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hp, Finset.notMem_singleton.mpr h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)


private lemma exists_aff_of_seven_and_four {S S₁ : Finset P24} {a : Fin 4 → ZMod 2}
    (hcS : #S = 7) (hsub : S₁ ⊆ S) (hc1 : #S₁ = 4) (hz1 : isZeroSum S₁)
    (hS1_compl : S₁ ⊆ (aff a)ᶜ) (hinter_sub : S ∩ aff a ⊆ S \ S₁)
    (hinter_ge3 : 3 ≤ #(S ∩ aff a))
    (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1)
    (hno : ¬ ∃ T₁ T₂ : Finset P24, T₁ ⊆ S ∧ T₂ ⊆ S ∧
      isZeroSum T₁ ∧ isZeroSum T₂ ∧ T₁ ∪ T₂ = S) :
    ∃ b : Fin 4 → ZMod 2, b ≠ 0 ∧ S ⊆ aff b := by
  have hsd : #(S \ S₁) = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  have hR_eq : S ∩ aff a = S \ S₁ :=
    Finset.eq_of_subset_of_card_le hinter_sub (by omega)
  set R := S \ S₁
  have hun_S1R : S₁ ∪ R = S := Finset.union_sdiff_of_subset hsub
  set K₀ := LinearMap.ker (sumLin S)
  let res : K₀ →ₗ[ZMod 2] (R → ZMod 2) :=
    { toFun := fun f p ↦ f.1 ⟨p.1, Finset.sdiff_subset p.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let parityMap : (R → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ ∑ p : R, v p
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum] }
  let evenSub : Submodule (ZMod 2) (R → ZMod 2) := LinearMap.ker parityMap
  have hrange_le : LinearMap.range res ≤ evenSub := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ p : R, f ⟨p.1, Finset.sdiff_subset p.2⟩ = 0
    have ha_sum : a ⬝ᵥ sumLin S f = 0 := by rw [LinearMap.mem_ker.mp hf]; simp
    rw [← sum_rep_suppSub f, dotProduct_sum] at ha_sum
    have hfilter : ∑ q ∈ suppSub S f, a ⬝ᵥ q.rep =
        ∑ q ∈ (suppSub S f) ∩ aff a, (1 : ZMod 2) := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqa := mem_aff.mp (Finset.mem_inter.mp hq).2
        rcases zmod_two_eq_zero_or_one (a ⬝ᵥ q.rep) with h | h
        · exact absurd h hqa
        · exact h
      · intro q hq hqn
        simpa [mem_aff] using fun haq ↦ hqn (Finset.mem_inter.mpr ⟨hq, haq⟩)
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one] at ha_sum
    have hbij : #((suppSub S f) ∩ aff a) =
        #(Finset.univ.filter fun p : R ↦ f ⟨p.1, Finset.sdiff_subset p.2⟩ ≠ 0) :=
      Finset.card_bij (fun q hq ↦ ⟨q, by
          rw [← hR_eq]
          exact Finset.mem_inter.mpr ⟨suppSub_subset S f (Finset.mem_inter.mp hq).1,
            (Finset.mem_inter.mp hq).2⟩⟩)
        (fun _ hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_suppSub.mp (Finset.mem_inter.mp hq).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun p hp ↦ ⟨p.1, Finset.mem_inter.mpr ⟨mem_suppSub.mpr (Finset.mem_filter.mp hp).2,
          (Finset.mem_inter.mp (by rw [hR_eq]; exact p.2)).2⟩, rfl⟩)
    rw [hbij] at ha_sum
    have heq_f : ∀ x : R, (if f ⟨x.1, Finset.sdiff_subset x.2⟩ ≠ 0 then (1 : ZMod 2) else 0) =
        f ⟨x.1, Finset.sdiff_subset x.2⟩ := fun x ↦ by
      rcases zmod_two_eq_zero_or_one (f ⟨x.1, Finset.sdiff_subset x.2⟩) with h | h <;> simp [h]
    calc ∑ x : R, f ⟨x.1, Finset.sdiff_subset x.2⟩
        = ∑ x : R, if f ⟨x.1, Finset.sdiff_subset x.2⟩ ≠ 0 then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ (heq_f x).symm
      _ = (#(Finset.univ.filter fun x : R ↦ f ⟨x.1, Finset.sdiff_subset x.2⟩ ≠ 0) : ZMod 2) := by
          simp [Finset.card_filter]
      _ = 0 := ha_sum
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker res) ≤ 1 := by
    let f₁₀_fn : S → ZMod 2 := fun p ↦ if p.1 ∈ S₁ then 1 else 0
    have hind_ker : ∀ {T : Finset P24} (f : S → ZMod 2), suppSub S f = T →
        f = fun p : S ↦ if p.1 ∈ T then (1 : ZMod 2) else 0 := by
      intro T f hsupp
      ext p
      by_cases hp : p.1 ∈ T
      · rcases zmod_two_eq_zero_or_one (f p) with h | h
        · exact absurd h (mem_suppSub.mp (hsupp.symm ▸ hp))
        · simp [hp, h]
      · have h0 : f p = 0 := by by_contra hnz; exact hp (hsupp ▸ mem_suppSub.mpr hnz)
        simp [hp, h0]
    have hf₁₀_mem : f₁₀_fn ∈ K₀ := by
      obtain ⟨f₁, hf₁, hsupp₁⟩ := exists_ker_sumLin_eq hsub hz1
      rwa [hind_ker f₁ hsupp₁] at hf₁
    let f₁₀ : K₀ := ⟨f₁₀_fn, hf₁₀_mem⟩
    have hsub_span : LinearMap.ker res ≤ Submodule.span (ZMod 2) {f₁₀} := by
      rintro ⟨f, hf⟩ hfk
      rw [LinearMap.mem_ker] at hfk
      have hsupp_sub : suppSub S f ⊆ S₁ := fun q hq ↦ by
        have hqS := suppSub_subset S f hq
        by_contra hq1
        have h0 : f ⟨q, Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨hqS, hq1⟩)⟩ = 0 :=
          congrFun hfk ⟨q, Finset.mem_sdiff.mpr ⟨hqS, hq1⟩⟩
        exact mem_suppSub.mp hq h0
      have hcard_cases : #(suppSub S f) = 0 ∨ #(suppSub S f) = 4 := by
        have hle : #(suppSub S f) ≤ 4 := (Finset.card_le_card hsupp_sub).trans_eq hc1
        by_cases h0 : #(suppSub S f) = 0
        · exact Or.inl h0
        have h3 := three_le_card_of_isZeroSum_ne_empty (isZeroSum_suppSub hf)
          (Finset.card_pos.mp (Nat.pos_of_ne_zero h0))
        by_cases h4 : #(suppSub S f) = 4
        · exact Or.inr h4
        have hdiff : symmDiff S₁ (suppSub S f) = S₁ \ suppSub S f := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (hsupp_sub h'.1) h'.2, fun h ↦ Or.inl h⟩
        have hzd := hdiff ▸ isZeroSum_symmDiff hz1 (isZeroSum_suppSub hf)
        have hcd : #(S₁ \ suppSub S f) = 4 - #(suppSub S f) := by
          rw [Finset.card_sdiff_of_subset hsupp_sub, hc1]
        have h3' := three_le_card_of_isZeroSum_ne_empty hzd (Finset.card_pos.mp (by omega))
        omega
      rcases hcard_cases with h0 | h4
      · have hf0 : (⟨f, hf⟩ : K₀) = 0 := by
          ext p
          by_contra hnz
          have hm : p.1 ∈ suppSub S f := mem_suppSub.mpr hnz
          rw [Finset.card_eq_zero.mp h0] at hm
          exact Finset.notMem_empty _ hm
        rw [hf0]
        exact Submodule.zero_mem _
      · have hseq : suppSub S f = S₁ := Finset.eq_of_subset_of_card_le hsupp_sub (by omega)
        have hfeq : (⟨f, hf⟩ : K₀) = f₁₀ := Subtype.ext (hind_ker f hseq)
        rw [hfeq]
        exact Submodule.subset_span (Set.mem_singleton _)
    refine (Submodule.finrank_mono hsub_span).trans ?_
    by_cases hv : f₁₀ = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton hv]
  have hK₀_dim : 3 ≤ Module.finrank (ZMod 2) K₀ := by
    have hrk := (sumLin S).finrank_range_add_finrank_ker
    have hdom : Module.finrank (ZMod 2) (S → ZMod 2) = 7 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcS]
    have hrng : Module.finrank (ZMod 2) (LinearMap.range (sumLin S)) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (sumLin S))
    change Module.finrank (ZMod 2) (LinearMap.range (sumLin S)) +
      Module.finrank (ZMod 2) K₀ = Module.finrank (ZMod 2) (S → ZMod 2) at hrk
    omega
  have heven_dim : Module.finrank (ZMod 2) evenSub = 2 := by
    have hsurj : LinearMap.range parityMap = ⊤ := by
      rw [eq_top_iff]
      intro c _
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #R)
      refine ⟨Pi.single ⟨p₀, hp₀⟩ c, ?_⟩
      change ∑ p : R, Pi.single ⟨p₀, hp₀⟩ c p = c
      simp
    have hrk := parityMap.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hsd] at hrk
    change 1 + Module.finrank (ZMod 2) evenSub = 3 at hrk
    omega
  have hrange_eq : LinearMap.range res = evenSub := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    have hrk := res.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_mono hrange_le
    rw [heven_dim] at hle
    omega
  obtain ⟨p₁, hp1R, p₂, hp2R, p₃, hp3R, hp12, hp13, hp23, hR_set⟩ :
      ∃ p₁ ∈ R, ∃ p₂ ∈ R, ∃ p₃ ∈ R, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ R = {p₁, p₂, p₃} := by
    obtain ⟨p₁, S', h1S', hR1, hS'⟩ := Finset.card_eq_succ.mp hsd
    obtain ⟨p₂, p₃, hp23, rfl⟩ := Finset.card_eq_two.mp hS'
    refine ⟨p₁, by rw [← hR1]; simp, p₂, by rw [← hR1]; simp, p₃, by rw [← hR1]; simp,
      ?_, ?_, hp23, hR1.symm⟩
    · intro heq; subst heq; exact h1S' (by simp)
    · intro heq; subst heq; exact h1S' (by simp)
  have hex_pair_T : ∀ {q₁ q₂ q₃ : P24}, q₁ ∈ R → q₂ ∈ R → q₃ ∈ R →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → R = {q₁, q₂, q₃} →
      ∃ T ⊆ S, isZeroSum T ∧ T ∩ R = {q₁, q₂} ∧ #(T ∩ S₁) = 2 := by
    intro q₁ q₂ q₃ hq1 hq2 hq3 hq12 hq13 hq23 hRq
    let v : R → ZMod 2 := fun p ↦ if p.1 = q₁ ∨ p.1 = q₂ then 1 else 0
    have hv_even : v ∈ evenSub := by
      rw [LinearMap.mem_ker]
      change ∑ p : R, v p = 0
      have hun : (Finset.univ : Finset R) = {⟨q₁, hq1⟩, ⟨q₂, hq2⟩, ⟨q₃, hq3⟩} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]
        have hpR : p.1 ∈ ({q₁, q₂, q₃} : Finset P24) := hRq ▸ p.2
        simpa [Finset.mem_insert, Finset.mem_singleton] using hpR
      rw [hun, Finset.sum_insert (by simp [Subtype.ext_iff, hq12, hq13]),
        Finset.sum_insert (by simp [Subtype.ext_iff, hq23]), Finset.sum_singleton]
      have hv1 : v ⟨q₁, hq1⟩ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
      have hv2 : v ⟨q₂, hq2⟩ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
      have hv3 : v ⟨q₃, hq3⟩ = 0 := ite_eq_right_iff.mpr fun h ↦
        h.elim (fun h' ↦ absurd h'.symm hq13) (fun h' ↦ absurd h'.symm hq23)
      rw [hv1, hv2, hv3]
      decide
    rw [← hrange_eq] at hv_even
    obtain ⟨⟨f, hf⟩, hfeq⟩ := hv_even
    set T := suppSub S f
    have hTS : T ⊆ S := suppSub_subset S f
    have hzT : isZeroSum T := isZeroSum_suppSub hf
    have hTR : T ∩ R = {q₁, q₂} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxT, hxR⟩
        have hfx : f ⟨x, Finset.sdiff_subset hxR⟩ = v ⟨x, hxR⟩ := congrFun hfeq ⟨x, hxR⟩
        have hnz := (mem_suppSub (S := S) (f := f) (p := ⟨x, Finset.sdiff_subset hxR⟩)).mp hxT
        rw [hfx] at hnz
        by_contra hno'; simp [v, hno'] at hnz
      · rintro (hx | hx)
        · subst x
          refine ⟨(mem_suppSub (S := S) (f := f) (p := ⟨q₁, Finset.sdiff_subset hq1⟩)).mpr ?_,
            hq1⟩
          have hfx : f ⟨q₁, Finset.sdiff_subset hq1⟩ = v ⟨q₁, hq1⟩ := congrFun hfeq ⟨q₁, hq1⟩
          rw [hfx]; simp [v]
        · subst x
          refine ⟨(mem_suppSub (S := S) (f := f) (p := ⟨q₂, Finset.sdiff_subset hq2⟩)).mpr ?_,
            hq2⟩
          have hfx : f ⟨q₂, Finset.sdiff_subset hq2⟩ = v ⟨q₂, hq2⟩ := congrFun hfeq ⟨q₂, hq2⟩
          rw [hfx]; simp [v]
    have hT_split : T = (T ∩ S₁) ∪ (T ∩ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hx ↦ by
        by_cases hx1 : x ∈ S₁
        · exact Or.inl ⟨hx, hx1⟩
        · exact Or.inr ⟨hx, Finset.mem_sdiff.mpr ⟨hTS hx, hx1⟩⟩, fun h ↦ h.elim And.left And.left⟩
    have hdisj_T : Disjoint (T ∩ S₁) (T ∩ R) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hT_card : #T = #(T ∩ S₁) + 2 := by
      conv_lhs => rw [hT_split]
      rw [Finset.card_union_of_disjoint hdisj_T, hTR, Finset.card_pair hq12]
    have hneT : T.Nonempty := ⟨q₁, (Finset.mem_inter.mp (by rw [hTR]; simp)).1⟩
    have h3T := three_le_card_of_isZeroSum_ne_empty hzT hneT
    have hle4 : #(T ∩ S₁) ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hc1
    have hcov_of : ∀ {T' T₃ : Finset P24}, T' ⊆ S → isZeroSum T' → T' ∩ R = {q₁, q₂} →
        T₃ ⊆ S → isZeroSum T₃ → q₃ ∈ T₃ → S₁ ⊆ T' ∪ T₃ → False := by
      intro T' T₃ hT'S hzT' hT'R hT3S hzT3 hq3_mem hS1_cov
      refine hno ⟨T', T₃, hT'S, hT3S, hzT', hzT3,
        Finset.Subset.antisymm (Finset.union_subset hT'S hT3S) fun y hy ↦ ?_⟩
      rw [← hun_S1R, Finset.mem_union] at hy
      rcases hy with hy1 | hyR
      · exact hS1_cov hy1
      · rw [hRq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyR
        rcases hyR with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp (by rw [hT'R]; simp)).1
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp (by rw [hT'R]; simp)).1
        · exact Finset.mem_union_right _ hq3_mem
    have hcov_three : ∀ {T' : Finset P24}, T' ⊆ S → isZeroSum T' → T' ∩ R = {q₁, q₂} →
        #(T' ∩ S₁) = 3 → False := by
      intro T' hT'S hzT' hT'R h3
      have hdiff_c : #(S₁ \ (T' ∩ S₁)) = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hc1, h3]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_c
      have hx1 : x ∈ S₁ := Finset.sdiff_subset (by rw [hx]; exact Finset.mem_singleton_self x)
      obtain ⟨T₃, hT3S, hzT3, hq3_mem⟩ :=
        exists_isZeroSum_mem_of_no_coloop (Finset.sdiff_subset hq3) hnc
      have hS1_rest : ∀ y ∈ S₁, y ≠ x → y ∈ T' := fun y hy hyx ↦ by
        by_contra hyn
        have hy_diff : y ∈ S₁ \ (T' ∩ S₁) :=
          Finset.mem_sdiff.mpr ⟨hy, fun h ↦ hyn (Finset.mem_inter.mp h).1⟩
        rw [hx, Finset.mem_singleton] at hy_diff
        exact hyx hy_diff
      by_cases hxT3 : x ∈ T₃
      · exact hcov_of hT'S hzT' hT'R hT3S hzT3 hq3_mem fun y hy ↦ by
          by_cases hyx : y = x
          · exact Finset.mem_union_right _ (hyx ▸ hxT3)
          · exact Finset.mem_union_left _ (hS1_rest y hy hyx)
      · have hsdS : symmDiff S₁ T₃ ⊆ S := fun y hy ↦ by
          rw [Finset.mem_symmDiff] at hy; exact hy.elim (fun h ↦ hsub h.1) (fun h ↦ hT3S h.1)
        exact hcov_of hT'S hzT' hT'R hsdS (isZeroSum_symmDiff hz1 hzT3)
          (Finset.mem_symmDiff.mpr (Or.inr ⟨hq3_mem, fun h ↦ (Finset.mem_sdiff.mp hq3).2 h⟩))
          fun y hy ↦ by
            by_cases hyx : y = x
            · exact Finset.mem_union_right _
                (Finset.mem_symmDiff.mpr (Or.inl ⟨hyx ▸ hx1, hyx ▸ hxT3⟩))
            · exact Finset.mem_union_left _ (hS1_rest y hy hyx)
    by_cases h4 : #(T ∩ S₁) = 4
    · obtain ⟨T₃, hT3S, hzT3, hq3_mem⟩ :=
        exists_isZeroSum_mem_of_no_coloop (Finset.sdiff_subset hq3) hnc
      have hS1_sub' : S₁ ⊆ T :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans_subset
          Finset.inter_subset_left
      exact absurd
        (hcov_of hTS hzT hTR hT3S hzT3 hq3_mem (hS1_sub'.trans Finset.subset_union_left)) id
    by_cases h3 : #(T ∩ S₁) = 3
    · exact absurd h3 (hcov_three hTS hzT hTR)
    by_cases h1 : #(T ∩ S₁) = 1
    · set T' := symmDiff S₁ T
      have hT'S : T' ⊆ S := fun y hy ↦ by
        rw [Finset.mem_symmDiff] at hy; exact hy.elim (fun h ↦ hsub h.1) (fun h ↦ hTS h.1)
      have hT'R : T' ∩ R = {q₁, q₂} := by
        ext y; simp only [T', Finset.mem_inter, Finset.mem_symmDiff]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨(⟨hy1, _⟩ | ⟨hyT, _⟩), hyR⟩
          · exact absurd hy1 (Finset.mem_sdiff.mp hyR).2
          · exact hTR ▸ Finset.mem_inter.mpr ⟨hyT, hyR⟩
        · have hyTR : y ∈ T ∩ R := hTR ▸ hy
          exact ⟨Or.inr ⟨(Finset.mem_inter.mp hyTR).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyTR).2).2⟩, (Finset.mem_inter.mp hyTR).2⟩
      have hT'S1 : T' ∩ S₁ = S₁ \ (T ∩ S₁) := by
        ext y; simp only [T', Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
      have h3' : #(T' ∩ S₁) = 3 := by
        rw [hT'S1, Finset.card_sdiff_of_subset Finset.inter_subset_right, hc1, h1]
      exact absurd h3' (hcov_three hT'S (isZeroSum_symmDiff hz1 hzT) hT'R)
    exact ⟨T, hTS, hzT, hTR, by omega⟩
  obtain ⟨T₁₂, hT12S, hzT12, hT12R, hcT12⟩ :=
    hex_pair_T hp1R hp2R hp3R hp12 hp13 hp23 hR_set
  obtain ⟨T₁₃, hT13S, hzT13, hT13R, hcT13⟩ := hex_pair_T hp1R hp3R hp2R hp13 hp12 hp23.symm (by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hR_set]; tauto)
  obtain ⟨x₁, T_rest, hx1S1, hS1_eq, hcT_rest⟩ := Finset.card_eq_succ.mp hc1
  obtain ⟨x₂, x₃, x₄, hx23, hx24, hx34, hT_rest⟩ :
      ∃ x₂ x₃ x₄ : P24, x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧ T_rest = {x₂, x₃, x₄} := by
    obtain ⟨x₂, T_rest2, hx2, rfl, hc2⟩ := Finset.card_eq_succ.mp hcT_rest
    obtain ⟨x₃, x₄, hx34, rfl⟩ := Finset.card_eq_two.mp hc2
    exact ⟨x₂, x₃, x₄, fun h ↦ hx2 (by simp [h]), fun h ↦ hx2 (by simp [h]), hx34, rfl⟩
  have hS1_eq' : S₁ = {x₁, x₂, x₃, x₄} := hS1_eq.symm.trans (by rw [hT_rest])
  have hx12 : x₁ ≠ x₂ := fun h ↦ hx1S1 (by rw [hT_rest]; simp [h])
  have hx13 : x₁ ≠ x₃ := fun h ↦ hx1S1 (by rw [hT_rest]; simp [h])
  have hx14 : x₁ ≠ x₄ := fun h ↦ hx1S1 (by rw [hT_rest]; simp [h])
  have hS1_elems : ∀ y, y ∈ S₁ ↔ y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ := fun y ↦ by
    rw [hS1_eq']; simp [Finset.mem_insert, Finset.mem_singleton]
  have hli : LinearIndependent (ZMod 2) ![x₁.rep, x₂.rep, x₃.rep, p₁.rep] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_vec : ∑ i : Fin 4, c i • ![x₁.rep, x₂.rep, x₃.rep, p₁.rep] i =
        c 0 • x₁.rep + c 1 • x₂.rep + c 2 • x₃.rep + c 3 • p₁.rep := by
      simp [Fin.sum_univ_four, add_assoc]
    rw [hsum_vec] at hc
    have hcoeff_a : c 3 = 0 := by
      have ha_dot := congrArg (fun v ↦ a ⬝ᵥ v) hc
      rw [dotProduct_zero] at ha_dot
      have hxc : ∀ y ∈ S₁, a ⬝ᵥ y.rep = 0 := fun y hy ↦ by
        simpa [mem_aff] using Finset.mem_compl.mp (hS1_compl hy)
      have hp1a : a ⬝ᵥ p₁.rep = 1 := by
        have hp1_aff : p₁ ∈ aff a := (Finset.mem_inter.mp (hR_eq.symm ▸ hp1R)).2
        rcases zmod_two_eq_zero_or_one (a ⬝ᵥ p₁.rep) with h | h
        · exact absurd h (mem_aff.mp hp1_aff)
        · exact h
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
        hxc x₁ ((hS1_elems x₁).mpr (Or.inl rfl)),
        hxc x₂ ((hS1_elems x₂).mpr (Or.inr (Or.inl rfl))),
        hxc x₃ ((hS1_elems x₃).mpr (Or.inr (Or.inr (Or.inl rfl)))), hp1a,
        mul_zero, add_zero, zero_add, mul_one] at ha_dot
      exact ha_dot
    have hc' : c 0 • x₁.rep + c 1 • x₂.rep + c 2 • x₃.rep = 0 := by simpa [hcoeff_a] using hc
    have hadd_self : ∀ v : Fin 4 → ZMod 2, v + v = 0 :=
      fun v ↦ by ext k; exact CharTwo.add_self_eq_zero (v k)
    have hzero4 : x₁.rep + x₂.rep + x₃.rep + x₄.rep = 0 := by
      rw [isZeroSum_def, hS1_eq'] at hz1
      rwa [Finset.sum_insert (by simp [hx12, hx13, hx14]),
        Finset.sum_insert (by simp [hx23, hx24]), Finset.sum_pair hx34,
        ← add_assoc, ← add_assoc] at hz1
    have hc012 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one (c 2) with h2 | h2
      · exact ⟨h0, h1, h2⟩
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hc'
        exact x₃.rep_ne_zero hc'
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hc'
        exact x₂.rep_ne_zero hc'
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hc'
        exact hx23 (rep_injective_zmod_two (add_right_cancel (hc'.trans (hadd_self x₃.rep).symm)))
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc'
        exact x₁.rep_ne_zero hc'
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc'
        exact hx13 (rep_injective_zmod_two (add_right_cancel (hc'.trans (hadd_self x₃.rep).symm)))
      · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hc'
        exact hx12 (rep_injective_zmod_two (add_right_cancel (hc'.trans (hadd_self x₂.rep).symm)))
      · exfalso; simp only [h0, h1, h2, one_smul] at hc'
        rw [hc', zero_add] at hzero4; exact x₄.rep_ne_zero hzero4
    intro i; fin_cases i <;> [exact hc012.1; exact hc012.2.1; exact hc012.2.2; exact hcoeff_a]
  let bas : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let g : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := bas.constr (ZMod 2) fun _ ↦ 1
  have hbas_coe : ∀ i : Fin 4, g (![x₁.rep, x₂.rep, x₃.rep, p₁.rep] i) = 1 := fun i ↦ by
    have hbi : bas i = ![x₁.rep, x₂.rep, x₃.rep, p₁.rep] i := by
      simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [← hbi]; exact Module.Basis.constr_basis bas (ZMod 2) (fun _ ↦ (1 : ZMod 2)) i
  have gx1 : g x₁.rep = 1 := hbas_coe 0
  have gx2 : g x₂.rep = 1 := hbas_coe 1
  have gx3 : g x₃.rep = 1 := hbas_coe 2
  have gp1 : g p₁.rep = 1 := hbas_coe 3
  have gx4 : g x₄.rep = 1 := by
    rw [isZeroSum_def, hS1_eq'] at hz1
    have hsum : g (∑ p ∈ ({x₁, x₂, x₃, x₄} : Finset P24), p.rep) = 0 := by rw [hz1, map_zero]
    rw [Finset.sum_insert (by simp [hx12, hx13, hx14]),
      Finset.sum_insert (by simp [hx23, hx24]), Finset.sum_pair hx34,
      map_add, map_add, map_add, gx1, gx2, gx3] at hsum
    rcases zmod_two_eq_zero_or_one (g x₄.rep) with h | h
    · exfalso; rw [h] at hsum; exact absurd hsum (by decide)
    · exact h
  have gS1 : ∀ x ∈ S₁, g x.rep = 1 := fun x hx ↦ by
    rw [hS1_elems] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hg_pair : ∀ {T : Finset P24} {q₂ : P24}, T ⊆ S → isZeroSum T →
      T ∩ R = {p₁, q₂} → p₁ ≠ q₂ → #(T ∩ S₁) = 2 → g q₂.rep = 1 := by
    intro T q₂ hTS hzT hTR hne2 h2S1
    obtain ⟨u, v, huv, hTS1⟩ := Finset.card_eq_two.mp h2S1
    have hu1 : u ∈ S₁ := (Finset.mem_inter.mp (by rw [hTS1]; simp)).2
    have hv1 : v ∈ S₁ := (Finset.mem_inter.mp (by rw [hTS1]; simp)).2
    have hT_split : T = (T ∩ S₁) ∪ (T ∩ R) := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hy ↦ by
        by_cases hy1 : y ∈ S₁
        · exact Or.inl ⟨hy, hy1⟩
        · exact Or.inr ⟨hy, Finset.mem_sdiff.mpr ⟨hTS hy, hy1⟩⟩, fun h ↦ h.elim And.left And.left⟩
    have hdisj_T : Disjoint (T ∩ S₁) (T ∩ R) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
    have hsum0 : g (∑ p ∈ T, p.rep) = 0 := by rw [isZeroSum_def] at hzT; rw [hzT, map_zero]
    conv_lhs at hsum0 => rw [hT_split, Finset.sum_union hdisj_T, hTS1, hTR, map_add,
      Finset.sum_pair huv, Finset.sum_pair hne2, map_add, map_add, gS1 u hu1, gS1 v hv1, gp1]
    rcases zmod_two_eq_zero_or_one (g q₂.rep) with h | h
    · exfalso; rw [h] at hsum0; exact absurd hsum0 (by decide)
    · exact h
  have gp2 : g p₂.rep = 1 := hg_pair hT12S hzT12 hT12R hp12 hcT12
  have gp3 : g p₃.rep = 1 := hg_pair hT13S hzT13 hT13R hp13 hcT13
  let b : Fin 4 → ZMod 2 := fun i ↦ g (Pi.single i 1)
  have hb_dot : ∀ p ∈ S, b ⬝ᵥ p.rep = 1 := fun p hp ↦ by
    rw [← linearMap_eq_dotProduct]
    rw [← hun_S1R, Finset.mem_union] at hp
    rcases hp with hp1 | hpR
    · exact gS1 p hp1
    · rw [hR_set, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpR
      rcases hpR with rfl | rfl | rfl <;> assumption
  have hb0 : b ≠ 0 := fun h0 ↦ by
    have h := hb_dot p₁ (Finset.sdiff_subset hp1R); simp [h0] at h
  exact ⟨b, hb0, fun p hp ↦ mem_aff.mpr (by rw [hb_dot p hp]; decide)⟩

private lemma mem_supportBlocks_liftedHamming_ge_six_mpr (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {w : ℕ} (hw : 6 ≤ w)
    {S : Finset P24} (hcS : #S = w)
    (hnc : ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1)
    (h7 : w = 7 → ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ S ⊆ aff a) :
    S ∈ (liftedCode K binHam4 : Set (P24 → K)).supportBlocks w := by
  rw [mem_supportBlocks_liftedHamming_iff K hdimK]
  refine ⟨hcS, ?_⟩
  by_contra hno
  have hno' : ¬ ∃ T₁ T₂ : Finset P24, T₁ ⊆ S ∧ T₂ ⊆ S ∧
      isZeroSum T₁ ∧ isZeroSum T₂ ∧ T₁ ∪ T₂ = S := by
    rintro ⟨T₁, T₂, _, _, hz1, hz2, hun⟩; exact hno ⟨T₁, T₂, hz1, hz2, hun⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S₁, hS1_sub, hz1, hgt_half, _⟩ := exists_max_zeroSum_gt_half hSne hnc
  have hR_ge3 := card_sdiff_ge_three_of_no_cover hS1_sub hz1 hnc hno'
  obtain ⟨a, ha0, hS1_compl, hinter_sub, hinter_ge3⟩ :=
    exists_aff_of_max_zeroSum_subset hS1_sub hz1 hnc hno'
  have hsd_eq : #(S \ S₁) = w - #S₁ := by
    have := Finset.card_sdiff_add_card_eq_card hS1_sub; omega
  rcases card_compl_aff_cases ha0 hz1 hS1_compl with h0 | h3 | h4 | h7'
  · omega
  · omega
  · have hw7 : w = 7 := by omega
    obtain ⟨b, hb0, hb_sub⟩ :=
      exists_aff_of_seven_and_four (by omega) hS1_sub h4 hz1 hS1_compl hinter_sub
        hinter_ge3 hnc hno'
    exact h7 hw7 ⟨b, hb0, hb_sub⟩
  · have hS1_eq_compl : S₁ = (aff a)ᶜ :=
      Finset.eq_of_subset_of_card_le hS1_compl (by rw [card_compl_aff ha0, h7'])
    exact hno' (exists_cover_of_compl_aff_subset ha0 (hS1_eq_compl ▸ hS1_sub) (by omega))

/-- **Support-block characterization for weights `6 ≤ w` of $\mathcal{H}_{(2,4)}(2 \mid 2^2)$**:
a `w`-subset `S` of `PG(3, 2)` lies in `supportBlocks w` iff `S` has no coloop affine hyperplane
(`#(S ∩ aff a) = 1`) and, when `w = 7`, is not contained in any affine hyperplane `aff a`. -/
theorem mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {w : ℕ} (hw : 6 ≤ w)
    {S : Finset P24} :
    S ∈ (liftedCode K binHam4 : Set (P24 → K)).supportBlocks w ↔
      #S = w ∧ (¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ #(S ∩ aff a) = 1) ∧
        (w = 7 → ¬ ∃ a : Fin 4 → ZMod 2, a ≠ 0 ∧ S ⊆ aff a) :=
  ⟨mem_supportBlocks_liftedHamming_ge_six_mp K hdimK,
    fun ⟨hcS, hnc, h7⟩ ↦ mem_supportBlocks_liftedHamming_ge_six_mpr K hdimK hw hcS hnc h7⟩

/-! ### 2. Exact block counts (`w = 6, 7, 8`) and complete designs (`9 ≤ w ≤ 15`) -/

private noncomputable def nz4 : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.filter fun a ↦ a ≠ 0

private lemma card_nz4 : #nz4 = 15 := by decide

private noncomputable def badColoop (w : ℕ) (a : Fin 4 → ZMod 2) : Finset (Finset P24) :=
  (Finset.univ.powersetCard w).filter fun S ↦ #(S ∩ aff a) = 1

private noncomputable def badAff7 (a : Fin 4 → ZMod 2) : Finset (Finset P24) :=
  (aff a).powersetCard 7

private lemma badColoop_pairwiseDisjoint {w : ℕ} (hw : 6 ≤ w) :
    (nz4 : Set (Fin 4 → ZMod 2)).PairwiseDisjoint (badColoop w) := by
  intro a₁ ha₁ a₂ ha₂ hne
  rw [Finset.mem_coe, nz4, Finset.mem_filter] at ha₁ ha₂
  rw [Function.onFun, Finset.disjoint_left]
  intro S h1 h2
  simp only [badColoop, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
  have hsub : S ⊆ ((aff a₁)ᶜ ∩ (aff a₂)ᶜ) ∪ (S ∩ aff a₁) ∪ (S ∩ aff a₂) := fun p hp ↦ by
    by_cases hpa1 : p ∈ aff a₁
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, hpa1⟩))
    · by_cases hpa2 : p ∈ aff a₂
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, hpa2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨Finset.mem_compl.mpr hpa1, Finset.mem_compl.mpr hpa2⟩))
  have hle : #S ≤ #((aff a₁)ᶜ ∩ (aff a₂)ᶜ) + #(S ∩ aff a₁) + #(S ∩ aff a₂) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [h1.1.2, card_inter_compl_aff ha₁.2 ha₂.2 hne, h1.2, h2.2] at hle
  omega

private lemma card_badColoop {w : ℕ} (hw : 1 ≤ w) {a : Fin 4 → ZMod 2} (ha : a ≠ 0) :
    #(badColoop w a) = 8 * (7 : ℕ).choose (w - 1) := by
  have hbij : #(badColoop w a) = #(aff a ×ˢ ((aff a)ᶜ).powersetCard (w - 1)) := by
    refine (Finset.card_bij (fun (q : P24 × Finset P24) _ ↦ insert q.1 q.2) ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hq
      have hpT : q.1 ∉ q.2 := fun h ↦ Finset.mem_compl.mp (hq.2.1 h) hq.1
      have hinter : insert q.1 q.2 ∩ aff a = {q.1} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxa⟩ ↦ hx.elim id fun hxT ↦ absurd hxa (Finset.mem_compl.mp (hq.2.1 hxT)),
          fun hx ↦ ⟨Or.inl hx, hx ▸ hq.1⟩⟩
      simp only [badColoop, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨?_, by rw [hinter, Finset.card_singleton]⟩
      rw [Finset.card_insert_of_notMem hpT, hq.2.2]
      omega
    · intro q₁ h1 q₂ h2 heq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
      have hinter_eq : ∀ {p : P24} {T : Finset P24}, p ∈ aff a → T ⊆ (aff a)ᶜ →
          insert p T ∩ aff a = {p} ∧ insert p T ∩ (aff a)ᶜ = T := by
        intro p T hp hT
        refine ⟨?_, ?_⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.elim id fun hxT ↦ absurd hxa (Finset.mem_compl.mp (hT hxT)),
            fun hx ↦ ⟨Or.inl hx, hx ▸ hp⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hp) hxa) id,
            fun hxT ↦ ⟨Or.inr hxT, Finset.mem_compl.mp (hT hxT)⟩⟩
      have hi1 := hinter_eq h1.1 h1.2.1
      have hi2 := hinter_eq h2.1 h2.2.1
      have hp_eq : q₁.1 = q₂.1 := Finset.singleton_injective <| by
        rw [← hi1.1, ← hi2.1]; exact congrArg (· ∩ aff a) heq
      have hT_eq : q₁.2 = q₂.2 := by
        rw [← hi1.2, ← hi2.2]; exact congrArg (· ∩ (aff a)ᶜ) heq
      exact Prod.ext hp_eq hT_eq
    · intro S hS
      simp only [badColoop, Finset.mem_filter, Finset.mem_powersetCard] at hS
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hS.2
      have hpa : p ∈ S ∩ aff a := hp ▸ Finset.mem_singleton_self p
      have hpS : p ∈ S := (Finset.mem_inter.mp hpa).1
      have hpa' : p ∈ aff a := (Finset.mem_inter.mp hpa).2
      let T := S ∩ (aff a)ᶜ
      have hST : S = insert p T := by
        ext x; simp only [Finset.mem_insert, T, Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun hx ↦ by
          by_cases hxa : x ∈ aff a
          · left; exact Finset.mem_singleton.mp (hp ▸ Finset.mem_inter.mpr ⟨hx, hxa⟩)
          · exact Or.inr ⟨hx, hxa⟩, fun h ↦ h.elim (fun h ↦ h ▸ hpS) And.left⟩
      have hpT : p ∉ T := fun h ↦ Finset.mem_compl.mp (Finset.mem_inter.mp h).2 hpa'
      have hcT : #T = w - 1 := by
        have := congrArg Finset.card hST
        rw [Finset.card_insert_of_notMem hpT, hS.1.2] at this
        omega
      refine ⟨(p, T), Finset.mem_product.mpr ⟨hpa',
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcT⟩⟩, hST.symm⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, card_aff ha, card_compl_aff ha]

private lemma card_supportBlocks_liftedHamming_six_or_eight (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {w : ℕ} (hw : 6 ≤ w)
    (hne7 : w ≠ 7) :
    #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks w) =
      (15 : ℕ).choose w - 15 * (8 * (7 : ℕ).choose (w - 1)) := by
  have heq : (liftedCode K binHam4 : Set (P24 → K)).supportBlocks w =
      Finset.univ.powersetCard w \ nz4.biUnion (badColoop w) := by
    ext S
    rw [Finset.mem_sdiff, Finset.mem_powersetCard,
      mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff K hdimK hw]
    refine ⟨fun ⟨hcS, hnc, _⟩ ↦ ⟨⟨Finset.subset_univ _, hcS⟩, fun hmem ↦ ?_⟩,
      fun ⟨⟨_, hcS⟩, hnot⟩ ↦ ⟨hcS, fun ⟨a, ha0, h1⟩ ↦ ?_, fun h7 ↦ absurd h7 hne7⟩⟩
    · rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hS⟩
      exact hnc ⟨a, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hS).2⟩
    · exact hnot (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcS⟩, h1⟩⟩)
  have hsub : nz4.biUnion (badColoop w) ⊆ Finset.univ.powersetCard w :=
    Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ _
  have hsum : ∑ a ∈ nz4, #(badColoop w a) = ∑ _a ∈ nz4, 8 * (7 : ℕ).choose (w - 1) :=
    Finset.sum_congr rfl fun a ha ↦ card_badColoop (by omega) (Finset.mem_filter.mp ha).2
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ,
    card_projectivization_zmod_two_four, Finset.card_biUnion (badColoop_pairwiseDisjoint hw),
    hsum, Finset.sum_const, smul_eq_mul, card_nz4]

/-- Exact number of weight-`6` support blocks of $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ (`#B_6 = 2485`).
-/
theorem card_supportBlocks_liftedHamming_six (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 6) = 2485 := by
  rw [card_supportBlocks_liftedHamming_six_or_eight K hdimK (by decide) (by decide)]
  decide

/-- Exact number of weight-`7` support blocks of $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ (`#B_7 = 5475`).
-/
theorem card_supportBlocks_liftedHamming_seven (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 7) = 5475 := by
  have heq : (liftedCode K binHam4 : Set (P24 → K)).supportBlocks 7 =
      Finset.univ.powersetCard 7 \ (nz4.biUnion (badColoop 7) ∪ nz4.biUnion badAff7) := by
    ext S
    rw [Finset.mem_sdiff, Finset.mem_powersetCard,
      mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff K hdimK (by decide)]
    refine ⟨fun ⟨hcS, hnc, h7⟩ ↦ ⟨⟨Finset.subset_univ _, hcS⟩, fun hmem ↦ ?_⟩,
      fun ⟨⟨_, hcS⟩, hnot⟩ ↦ ⟨hcS, fun ⟨a, ha0, h1⟩ ↦ ?_, fun _ ⟨a, ha0, hsub⟩ ↦ ?_⟩⟩
    · rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_biUnion.mp h with ⟨a, ha, hS⟩
        exact hnc ⟨a, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hS).2⟩
      · rcases Finset.mem_biUnion.mp h with ⟨a, ha, hS⟩
        exact h7 rfl ⟨a, (Finset.mem_filter.mp ha).2, (Finset.mem_powersetCard.mp hS).1⟩
    · exact hnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcS⟩, h1⟩⟩))
    · exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩,
        Finset.mem_powersetCard.mpr ⟨hsub, hcS⟩⟩))
  have hsub1 : nz4.biUnion (badColoop 7) ⊆ Finset.univ.powersetCard 7 :=
    Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ _
  have hsub2 : nz4.biUnion badAff7 ⊆ Finset.univ.powersetCard 7 :=
    Finset.biUnion_subset.mpr fun a _ _ hS ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hS).2⟩
  have hdisj_aff : (nz4 : Set (Fin 4 → ZMod 2)).PairwiseDisjoint badAff7 := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, nz4, Finset.mem_filter] at ha₁ ha₂
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    simp only [badAff7, Finset.mem_powersetCard] at h1 h2
    have hle : #S ≤ #(aff a₁ ∩ aff a₂) := Finset.card_le_card (Finset.subset_inter h1.1 h2.1)
    rw [h1.2, card_inter_aff ha₁.2 ha₂.2 hne] at hle
    omega
  have hdisj_ba : Disjoint (nz4.biUnion (badColoop 7)) (nz4.biUnion badAff7) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_biUnion, nz4, badColoop, badAff7, Finset.mem_filter,
      Finset.mem_powersetCard] at h1 h2
    obtain ⟨a, ha0, ⟨⟨-, hcS⟩, ha1⟩⟩ := h1
    obtain ⟨b, hb0, ⟨hSb, -⟩⟩ := h2
    by_cases hab : a = b
    · subst hab
      rw [Finset.inter_eq_left.mpr hSb, hcS] at ha1
      omega
    · have hsub : S ⊆ (S ∩ aff a) ∪ (aff b \ aff a) := fun p hp ↦ by
        by_cases hpa : p ∈ aff a
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, hpa⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSb hp, hpa⟩)
      have hcd : #(aff b \ aff a) = 4 := by
        have := Finset.card_inter_add_card_sdiff (aff b) (aff a)
        rw [card_aff hb0.2, Finset.inter_comm, card_inter_aff ha0.2 hb0.2 hab] at this
        omega
      have hle : #S ≤ #(S ∩ aff a) + #(aff b \ aff a) :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hcS, ha1, hcd] at hle
      omega
  have hsum1 : ∑ a ∈ nz4, #(badColoop 7 a) = ∑ _a ∈ nz4, 8 * (7 : ℕ).choose 6 :=
    Finset.sum_congr rfl fun a ha ↦ card_badColoop (by decide) (Finset.mem_filter.mp ha).2
  have hcard1 : #(nz4.biUnion (badColoop 7)) = 15 * (8 * (7 : ℕ).choose 6) := by
    rw [Finset.card_biUnion (badColoop_pairwiseDisjoint (by decide)), hsum1,
      Finset.sum_const, smul_eq_mul, card_nz4]
  have hsum2 : ∑ a ∈ nz4, #(badAff7 a) = ∑ _a ∈ nz4, (8 : ℕ).choose 7 :=
    Finset.sum_congr rfl fun a ha ↦ by
      simp [badAff7, Finset.card_powersetCard, card_aff (Finset.mem_filter.mp ha).2]
  have hcard2 : #(nz4.biUnion badAff7) = 15 * (8 : ℕ).choose 7 := by
    rw [Finset.card_biUnion hdisj_aff, hsum2, Finset.sum_const, smul_eq_mul, card_nz4]
  rw [heq, Finset.card_sdiff_of_subset (Finset.union_subset hsub1 hsub2),
    Finset.card_union_of_disjoint hdisj_ba, Finset.card_powersetCard, Finset.card_univ,
    card_projectivization_zmod_two_four, hcard1, hcard2]
  decide

/-- Exact number of weight-`8` support blocks of $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ (`#B_8 = 6315`).
-/
theorem card_supportBlocks_liftedHamming_eight (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 8) = 6315 := by
  rw [card_supportBlocks_liftedHamming_six_or_eight K hdimK (by decide) (by decide)]
  decide

/-- For every weight `w ≥ 9`, every `w`-subset of `PG(3, 2)` is the support of a codeword in
$\mathcal{H}_{(2,4)}(2 \mid 2^2)$, so the support block family is the complete family
`Finset.univ.powersetCard w`. -/
theorem supportBlocks_liftedHamming_ge_nine (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) {w : ℕ} (hw : 9 ≤ w) :
    (liftedCode K binHam4 : Set (P24 → K)).supportBlocks w = Finset.univ.powersetCard w := by
  ext S
  rw [mem_supportBlocks_liftedHamming_two_four_two_ge_six_iff K hdimK (by omega),
    Finset.mem_powersetCard]
  refine ⟨fun ⟨hcS, _, _⟩ ↦ ⟨Finset.subset_univ _, hcS⟩,
    fun ⟨_, hcS⟩ ↦ ⟨hcS, ?_, fun h7 ↦ by omega⟩⟩
  rintro ⟨a, ha0, h1⟩
  have hsub : S ⊆ (S ∩ aff a) ∪ (aff a)ᶜ := fun p hp ↦ by
    by_cases hpa : p ∈ aff a
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, hpa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hpa)
  have hle : #S ≤ #(S ∩ aff a) + #((aff a)ᶜ) :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hcS, h1, card_compl_aff ha0] at hle
  omega

/-! ### 3. Complete Example 26 summary, $\lambda_i$ erratum, and `GaloisField 2 2` benchmark -/

/-- Complete parameter, weight-polynomial, and support $2$-design summary for the lifted Hamming
code $\mathcal{H}_{(2,4)}(2 \mid 2^2)$: `[15, 11, 3]_4` parameters, exact weight polynomial, and
all thirteen support $2$-designs (`w = 3..8` and complete designs `B_i = Finset.univ.powersetCard i`
with `λ_i = Nat.choose 13 (i - 2)` for `9 ≤ i ≤ 15`). -/
theorem liftedHammingCode_two_four_two_example (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := liftedCode K (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2))
      let Hs := (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K))
      Fintype.card K = 4 ∧ Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank K H = 11 ∧ Hs.hammingMinDist = 3 ∧
        Hs.weightPolynomial =
          1 + Polynomial.C (105 : ℤ) * Polynomial.X ^ 3 +
            Polynomial.C (315 : ℤ) * Polynomial.X ^ 4 +
            Polynomial.C (2394 : ℤ) * Polynomial.X ^ 5 +
            Polynomial.C (15750 : ℤ) * Polynomial.X ^ 6 +
            Polynomial.C (54855 : ℤ) * Polynomial.X ^ 7 +
            Polynomial.C (160695 : ℤ) * Polynomial.X ^ 8 +
            Polynomial.C (391020 : ℤ) * Polynomial.X ^ 9 +
            Polynomial.C (688212 : ℤ) * Polynomial.X ^ 10 +
            Polynomial.C (949095 : ℤ) * Polynomial.X ^ 11 +
            Polynomial.C (937965 : ℤ) * Polynomial.X ^ 12 +
            Polynomial.C (659610 : ℤ) * Polynomial.X ^ 13 +
            Polynomial.C (277830 : ℤ) * Polynomial.X ^ 14 +
            Polynomial.C (56457 : ℤ) * Polynomial.X ^ 15 ∧
        (Hs.supportBlocks 3).IsTDesign 2 15 3 1 ∧ (Hs.supportBlocks 4).IsTDesign 2 15 4 6 ∧
        (Hs.supportBlocks 5).IsTDesign 2 15 5 46 ∧ (Hs.supportBlocks 6).IsTDesign 2 15 6 355 ∧
        (Hs.supportBlocks 7).IsTDesign 2 15 7 1095 ∧ (Hs.supportBlocks 8).IsTDesign 2 15 8 1684 ∧
        ∀ i ∈ Finset.Icc 9 15,
          (Hs.supportBlocks i).IsTDesign 2 15 i (Nat.choose 13 (i - 2)) ∧
            Hs.supportBlocks i = Finset.univ.powersetCard i := by
  have hp := liftedHamming_params_aux K hdimK
  have hwp := weightPolynomial_liftedHamming_aux K hdimK
  have hwd := weightDistribution_liftedHamming_aux K hdimK
  have hdes3 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 3).IsTDesign 2 15 3 1 := by
    rw [supportBlocks_liftedHamming_three_eq]; exact binaryHamming_designs_aux.1
  have hdes4 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 4).IsTDesign 2 15 4 6 := by
    rw [supportBlocks_liftedHamming_four_eq K hdimK]; exact binaryHamming_designs_aux.2.1
  have mkDes : ∀ {w b l : ℕ}, 3 ≤ w →
      0 < (liftedCode K binHam4 : Set (P24 → K)).weightDistribution w →
      #((liftedCode K binHam4 : Set (P24 → K)).supportBlocks w) = b →
      b * w.choose 2 = l * (15 : ℕ).choose 2 →
      ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks w).IsTDesign 2 15 w l := by
    intro w b l hw hAw hcB hmul
    have hex := liftedHammingCode_supportBlocks_isTDesign_two (ZMod 2) K (m := 4) hw hAw
    rw [card_projectivization_zmod_two_four] at hex
    exact isTDesign_of_exists_and_card hex hcB hmul
  have hdes5 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 5).IsTDesign 2 15 5 46 :=
    mkDes (by decide) (by rw [hwd.2.2.1]; decide) (card_supportBlocks_liftedHamming_five K hdimK)
      (by decide)
  have hdes6 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 6).IsTDesign 2 15 6 355 :=
    mkDes (by decide) (by rw [hwd.2.2.2.1]; decide) (card_supportBlocks_liftedHamming_six K hdimK)
      (by decide)
  have hdes7 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 7).IsTDesign 2 15 7 1095 :=
    mkDes (by decide) (by rw [hwd.2.2.2.2.1]; decide)
      (card_supportBlocks_liftedHamming_seven K hdimK) (by decide)
  have hdes8 : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks 8).IsTDesign 2 15 8 1684 :=
    mkDes (by decide) (by rw [hwd.2.2.2.2.2.1]; decide)
      (card_supportBlocks_liftedHamming_eight K hdimK) (by decide)
  have hge9 : ∀ i ∈ Finset.Icc 9 15,
      ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks i).IsTDesign 2 15 i
        (Nat.choose 13 (i - 2)) ∧
      (liftedCode K binHam4 : Set (P24 → K)).supportBlocks i = Finset.univ.powersetCard i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hbeq := supportBlocks_liftedHamming_ge_nine K hdimK hi.1
    refine ⟨?_, hbeq⟩
    have hcd := Finset.isTDesign_powersetCard_univ (V := P24) (t := 2) (k := i) (by omega)
      (by rw [card_projectivization_zmod_two_four]; exact hi.2)
    rw [card_projectivization_zmod_two_four] at hcd
    rwa [hbeq]
  exact ⟨instFintypeProjZModTwoFour,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hwp, hdes3, hdes4, hdes5, hdes6, hdes7, hdes8, hge9⟩

/-- For every weight `9 ≤ i ≤ 14`, the complete support family `B_i = Finset.univ.powersetCard i`
of $\mathcal{H}_{(2,4)}(2 \mid 2^2)$ is a `2-(15, i, Nat.choose 13 (i - 2))` design, and NOT a
`2-(15, i, Nat.choose 15 i)` design. -/
theorem liftedHammingCode_two_four_two_completeDesign_erratum (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let H := liftedCode K (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2))
      let Hs := (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K))
      ∀ i ∈ Finset.Icc 9 14,
        (Hs.supportBlocks i).IsTDesign 2 15 i (Nat.choose 13 (i - 2)) ∧
          ¬ (Hs.supportBlocks i).IsTDesign 2 15 i (Nat.choose 15 i) := by
  refine ⟨instFintypeProjZModTwoFour, fun i hi ↦ ?_⟩
  have hi' : 9 ≤ i ∧ i ≤ 14 := Finset.mem_Icc.mp hi
  have hbeq := supportBlocks_liftedHamming_ge_nine K hdimK hi'.1
  have hdes : ((liftedCode K binHam4 : Set (P24 → K)).supportBlocks i).IsTDesign 2 15 i
      (Nat.choose 13 (i - 2)) := by
    have hcd := Finset.isTDesign_powersetCard_univ (V := P24) (t := 2) (k := i) (by omega)
      (by rw [card_projectivization_zmod_two_four]; omega)
    rw [card_projectivization_zmod_two_four] at hcd
    rwa [hbeq]
  refine ⟨hdes, fun hfalse ↦ ?_⟩
  have heq1 := hdes.card_mul_choose_eq
  have heq2 := hfalse.card_mul_choose_eq
  have hmul : Nat.choose 13 (i - 2) * Nat.choose 15 2 = Nat.choose 15 i * Nat.choose 15 2 :=
    heq1.symm.trans heq2
  have hcho : Nat.choose 13 (i - 2) = Nat.choose 15 i :=
    Nat.eq_of_mul_eq_mul_right (by decide) hmul
  have hne : Nat.choose 13 (i - 2) ≠ Nat.choose 15 i := by
    have hforall : ∀ j ∈ Finset.Icc 9 14, Nat.choose 13 (j - 2) ≠ Nat.choose 15 j := by decide
    exact hforall i hi
  exact hne hcho

/-- Concrete non-vacuity benchmark for the lifted Hamming code $\mathcal{H}_{(2,4)}(2 \mid 2^2)$
instantiated on `GaloisField 2 2`. -/
theorem liftedHammingCode_two_four_two_galoisField_benchmark :
    ∃ (inst : DecidableEq (GaloisField 2 2)) (_ : Fintype (GaloisField 2 2))
      (_ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2))),
      let H := liftedCode (GaloisField 2 2)
        (TauCeti.projectiveHammingCode (ZMod 2) (Fin 4 → ZMod 2))
      let Hs := (H : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → GaloisField 2 2))
      Fintype.card (GaloisField 2 2) = 4 ∧
        Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank (GaloisField 2 2) H = 11 ∧
        @Set.hammingMinDist (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) _ _ (fun _ ↦ inst) Hs =
          3 ∧
        @Set.weightPolynomial (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) _ _ _ (fun _ ↦ inst)
          Hs =
          1 + Polynomial.C (105 : ℤ) * Polynomial.X ^ 3 +
            Polynomial.C (315 : ℤ) * Polynomial.X ^ 4 +
            Polynomial.C (2394 : ℤ) * Polynomial.X ^ 5 +
            Polynomial.C (15750 : ℤ) * Polynomial.X ^ 6 +
            Polynomial.C (54855 : ℤ) * Polynomial.X ^ 7 +
            Polynomial.C (160695 : ℤ) * Polynomial.X ^ 8 +
            Polynomial.C (391020 : ℤ) * Polynomial.X ^ 9 +
            Polynomial.C (688212 : ℤ) * Polynomial.X ^ 10 +
            Polynomial.C (949095 : ℤ) * Polynomial.X ^ 11 +
            Polynomial.C (937965 : ℤ) * Polynomial.X ^ 12 +
            Polynomial.C (659610 : ℤ) * Polynomial.X ^ 13 +
            Polynomial.C (277830 : ℤ) * Polynomial.X ^ 14 +
            Polynomial.C (56457 : ℤ) * Polynomial.X ^ 15 ∧
        (Hs.supportBlocks 3).IsTDesign 2 15 3 1 ∧ (Hs.supportBlocks 4).IsTDesign 2 15 4 6 ∧
        (Hs.supportBlocks 5).IsTDesign 2 15 5 46 ∧ (Hs.supportBlocks 6).IsTDesign 2 15 6 355 ∧
        (Hs.supportBlocks 7).IsTDesign 2 15 7 1095 ∧ (Hs.supportBlocks 8).IsTDesign 2 15 8 1684 ∧
        ∀ i ∈ Finset.Icc 9 15,
          (Hs.supportBlocks i).IsTDesign 2 15 i (Nat.choose 13 (i - 2)) ∧
            Hs.supportBlocks i = Finset.univ.powersetCard i := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  let instKF : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨instP, hex⟩ := liftedHammingCode_two_four_two_example (GaloisField 2 2)
    (GaloisField.finrank 2 (by decide))
  exact ⟨instK, instKF, instP, hex⟩

end LiftedHammingExample26

end Papers.arxiv_2407_15104

end
