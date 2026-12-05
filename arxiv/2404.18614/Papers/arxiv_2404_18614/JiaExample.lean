module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.StoneBaireExamples

/-!
# Jia's Maximal-Element Space and Sequential Noetherian Approximations

This module constructs Jia's non-coherent $T_1$ maximal-element space `JiaMaxSpace` and its
sequential Noetherian approximations `JiaMaxStage n` from Section 4 of Jean Goubault-Larrecq,
*A Few Projective Classes of (Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`).

## Main declarations

- `Papers.arxiv_2404_18614.jiaMaxTopology`, `Papers.arxiv_2404_18614.JiaMaxSpace`,
  `Papers.arxiv_2404_18614.isClosed_jiaMaxSpace_iff`,
  `Papers.arxiv_2404_18614.instT1SpaceJiaMaxSpace`,
  `Papers.arxiv_2404_18614.isCompact_jiaMaxSpace_iff`: Jia's $T_1$ space `ℕ ⊕ ℕ` and the exact
  classification of its compact subsets.
- `Papers.arxiv_2404_18614.jiaOddSet`, `Papers.arxiv_2404_18614.jiaEvenSet`,
  `Papers.arxiv_2404_18614.isCompactSaturated_jiaOddSet`,
  `Papers.arxiv_2404_18614.isCompactSaturated_jiaEvenSet`,
  `Papers.arxiv_2404_18614.jiaOddSet_inter_jiaEvenSet`,
  `Papers.arxiv_2404_18614.not_isCoherentSpace_jiaMaxSpace`,
  `Papers.arxiv_2404_18614.not_isCoherentSpace_topLift_jiaMaxSpace`: explicit compact saturated
  subsets whose intersection `Set.range JiaMaxSpace.inr` is non-compact, refuting coherence of
  `JiaMaxSpace` and `TopLift JiaMaxSpace`.
- `Papers.arxiv_2404_18614.jiaMaxStageTopology`, `Papers.arxiv_2404_18614.JiaMaxStage`,
  `Papers.arxiv_2404_18614.jiaMaxStageTopology_antitone`,
  `Papers.arxiv_2404_18614.instNoetherianSpaceJiaMaxStage`,
  `Papers.arxiv_2404_18614.instIsCoherentSpaceJiaMaxStage`,
  `Papers.arxiv_2404_18614.instIsCoherentSpaceTopLiftJiaMaxStage`,
  `Papers.arxiv_2404_18614.iInf_jiaMaxStageTopology`,
  `Papers.arxiv_2404_18614.jiaMaxInverseLimitHomeomorph`,
  `Papers.arxiv_2404_18614.jiaMaxDiagram`, `Papers.arxiv_2404_18614.jiaMaxCone`,
  `Papers.arxiv_2404_18614.isLimitJiaMaxCone`,
  `Papers.arxiv_2404_18614.isLimitLiftJiaMaxCone`: sequential Noetherian approximations
  `JiaMaxStage n` whose projective limit is `JiaMaxSpace`.

## Source correspondence

- `projlim.tex` (`arXiv:2404.18614v2`), Section 4:
  `\label{exa:projective:coh:no}` (and stage data for `\label{corl:coh:proj}`).

## Formalization notes

None (Example 4.1 in `arXiv:2404.18614v2` states *"Hence $X$ is not coherent"* at lines
1003–1004).
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

private lemma noetherianSpace_sum' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [NoetherianSpace α] [NoetherianSpace β] : NoetherianSpace (α ⊕ β) := by
  let S : Bool → Set (α ⊕ β) := fun b ↦ if b then range Sum.inl else range Sum.inr
  have hS : ∀ b : Bool, NoetherianSpace (S b) := fun b ↦ by
    cases b
    · exact NoetherianSpace.range Sum.inr continuous_inr
    · exact NoetherianSpace.range Sum.inl continuous_inl
  have huniv : (⋃ b : Bool, S b) = univ := by
    ext x; cases x with
    | inl a => exact iff_of_true (mem_iUnion.mpr ⟨true, ⟨a, rfl⟩⟩) (mem_univ _)
    | inr b => exact iff_of_true (mem_iUnion.mpr ⟨false, ⟨b, rfl⟩⟩) (mem_univ _)
  have hU : NoetherianSpace (⋃ b : Bool, S b) := NoetherianSpace.iUnion S
  rw [huniv] at hU
  exact noetherian_univ_iff.mp hU

/-- Topology of Jia's maximal-element space on `ℕ ⊕ ℕ` (`Sum.inl n` represents $n^-$ and
`Sum.inr n` represents $n^+$), where $C$ is closed iff $C$ is finite or contains all of
`Set.range Sum.inl` ($X^-$). -/
@[instance_reducible]
def jiaMaxTopology : TopologicalSpace (ℕ ⊕ ℕ) :=
  TopologicalSpace.ofClosed
    {C : Set (ℕ ⊕ ℕ) | C.Finite ∨ range Sum.inl ⊆ C}
    (Or.inl finite_empty)
    (fun A hA ↦ by
      by_cases hall : ∀ C ∈ A, range Sum.inl ⊆ C
      · exact Or.inr (subset_sInter hall)
      · push Not at hall
        obtain ⟨C₀, hC₀A, hnot⟩ := hall
        rcases hA hC₀A with hfin | hsub
        · exact Or.inl (hfin.subset (sInter_subset_of_mem hC₀A))
        · exact False.elim (hnot hsub))
    (fun C₁ h₁ C₂ h₂ ↦ by
      rcases h₁ with h₁fin | h₁sub
      · rcases h₂ with h₂fin | h₂sub
        · exact Or.inl (h₁fin.union h₂fin)
        · exact Or.inr (h₂sub.trans subset_union_right)
      · exact Or.inr (h₁sub.trans subset_union_left))

/-- Characterization of closed sets in `jiaMaxTopology`. -/
theorem isClosed_jiaMaxTopology_iff {C : Set (ℕ ⊕ ℕ)} :
    IsClosed[jiaMaxTopology] C ↔ C.Finite ∨ range Sum.inl ⊆ C := by
  rw [← @isOpen_compl_iff (ℕ ⊕ ℕ) C jiaMaxTopology]
  change Cᶜᶜ ∈ {D : Set (ℕ ⊕ ℕ) | D.Finite ∨ range Sum.inl ⊆ D} ↔ _
  rw [compl_compl]
  rfl

/-- Jia's maximal-element space $X = X^- \sqcup X^+$ (`ℕ ⊕ ℕ` equipped with `jiaMaxTopology`). -/
def JiaMaxSpace : Type := ℕ ⊕ ℕ

/-- Topology instance on `JiaMaxSpace`. -/
instance instTopologicalSpaceJiaMaxSpace : TopologicalSpace JiaMaxSpace := jiaMaxTopology
/-- `JiaMaxSpace` is nonempty. -/
instance instNonemptyJiaMaxSpace : Nonempty JiaMaxSpace := ⟨(Sum.inl 0 : ℕ ⊕ ℕ)⟩
/-- `JiaMaxSpace` is nontrivial. -/
instance instNontrivialJiaMaxSpace : Nontrivial JiaMaxSpace :=
  ⟨⟨(Sum.inl 0 : ℕ ⊕ ℕ), (Sum.inr 0 : ℕ ⊕ ℕ), nofun⟩⟩

/-- Canonical equivalence from `ℕ ⊕ ℕ` to `JiaMaxSpace`. -/
def toJiaMax : ℕ ⊕ ℕ ≃ JiaMaxSpace := Equiv.refl (ℕ ⊕ ℕ)
/-- Canonical equivalence from `JiaMaxSpace` to `ℕ ⊕ ℕ`. -/
def ofJiaMax : JiaMaxSpace ≃ ℕ ⊕ ℕ := Equiv.refl (ℕ ⊕ ℕ)
/-- Left injection $n \mapsto n^-$ (`Sum.inl n`) into `JiaMaxSpace`. -/
def JiaMaxSpace.inl (n : ℕ) : JiaMaxSpace := toJiaMax (Sum.inl n)
/-- Right injection $n \mapsto n^+$ (`Sum.inr n`) into `JiaMaxSpace`. -/
def JiaMaxSpace.inr (n : ℕ) : JiaMaxSpace := toJiaMax (Sum.inr n)

/-- Closed-subset characterization on `JiaMaxSpace`: $C$ is closed iff $C$ is finite or
`Set.range JiaMaxSpace.inl ⊆ C`. -/
theorem isClosed_jiaMaxSpace_iff {C : Set JiaMaxSpace} :
    IsClosed C ↔ C.Finite ∨ range JiaMaxSpace.inl ⊆ C :=
  isClosed_jiaMaxTopology_iff

/-- Open-subset characterization on `JiaMaxSpace`: $U$ is open iff $U^c$ is finite or
$U \subseteq \mathrm{range}\,\mathrm{JiaMaxSpace.inr}$ (so every subset of $X^+$ is open). -/
theorem isOpen_jiaMaxSpace_iff {U : Set JiaMaxSpace} :
    IsOpen U ↔ Uᶜ.Finite ∨ U ⊆ range JiaMaxSpace.inr := by
  rw [← isClosed_compl_iff, isClosed_jiaMaxSpace_iff]
  refine or_congr_right ⟨fun h x hxU ↦ ?_, fun h x hx hxU ↦ ?_⟩
  · rcases hxeq : ofJiaMax x with n | n
    · exact False.elim (h ⟨n, hxeq.symm⟩ hxU)
    · exact ⟨n, hxeq.symm⟩
  · obtain ⟨n, rfl⟩ := hx
    obtain ⟨m, hm⟩ := h hxU
    exact Sum.inr_ne_inl hm

/-- `JiaMaxSpace` is a $T_1$ space because every singleton is finite and therefore closed. -/
instance instT1SpaceJiaMaxSpace : T1Space JiaMaxSpace where
  t1 x := isClosed_jiaMaxSpace_iff.mpr (Or.inl (finite_singleton x))

/-- Exact classification of compact subsets of `JiaMaxSpace`: $K$ is compact if and only if either
$K$ is a finite subset of $X^+ = \mathrm{range}\,\mathrm{JiaMaxSpace.inr}$ or $K$ intersects
$X^- = \mathrm{range}\,\mathrm{JiaMaxSpace.inl}$. -/
theorem isCompact_jiaMaxSpace_iff {K : Set JiaMaxSpace} :
    IsCompact K ↔
      (K ⊆ range JiaMaxSpace.inr ∧ K.Finite) ∨
        (K ∩ range JiaMaxSpace.inl).Nonempty := by
  constructor
  · intro hK
    by_cases hhit : (K ∩ range JiaMaxSpace.inl).Nonempty
    · exact Or.inr hhit
    · rw [not_nonempty_iff_eq_empty] at hhit
      have hsub : K ⊆ range JiaMaxSpace.inr := fun x hxK ↦ by
        rcases hxeq : ofJiaMax x with n | n
        · exact False.elim ((eq_empty_iff_forall_notMem.mp hhit x) ⟨hxK, n, hxeq.symm⟩)
        · exact ⟨n, hxeq.symm⟩
      refine Or.inl ⟨hsub, ?_⟩
      have hopen : ∀ x : K, IsOpen ({x.1} : Set JiaMaxSpace) := fun x ↦
        isOpen_jiaMaxSpace_iff.mpr (Or.inr (singleton_subset_iff.mpr (hsub x.2)))
      have hcov : K ⊆ ⋃ x : K, ({x.1} : Set JiaMaxSpace) := fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, mem_singleton x⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ({x.1} : Set JiaMaxSpace)) hopen hcov
      exact (t.finite_toSet.biUnion fun x _ ↦ finite_singleton x.1).subset ht
  · rintro (⟨_, hfin⟩ | ⟨x₀, hx₀K, n₀, rfl⟩)
    · exact hfin.isCompact
    · refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_
      classical
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hx₀K)
      rcases isOpen_jiaMaxSpace_iff.mp (hU i₀) with hfin | hsub
      · let R : Set JiaMaxSpace := K \ U i₀
        have hR_fin : R.Finite := hfin.subset fun _ hx ↦ hx.2
        have : Fintype R := hR_fin.fintype
        choose idx hidx using fun y : R ↦ mem_iUnion.mp (hcov y.2.1)
        refine ⟨insert i₀ (Finset.univ.image idx), fun z hzK ↦ ?_⟩
        by_cases hz : z ∈ U i₀
        · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hz⟩
        · exact mem_iUnion₂.mpr ⟨idx ⟨z, hzK, hz⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ _)),
            hidx ⟨z, hzK, hz⟩⟩
      · obtain ⟨m, hm⟩ := hsub hi₀
        exact False.elim (Sum.inr_ne_inl hm)

/-- The odd-indexed subset $Q = \{n^- \mid n \text{ odd}\} \cup X^+$ of `JiaMaxSpace`. -/
def jiaOddSet : Set JiaMaxSpace :=
  {x : JiaMaxSpace | ∃ n : ℕ, Odd n ∧ x = JiaMaxSpace.inl n} ∪ range JiaMaxSpace.inr

/-- Definitional unfolding of `jiaOddSet`. -/
lemma jiaOddSet_def :
    jiaOddSet =
      {x : JiaMaxSpace | ∃ n : ℕ, Odd n ∧ x = JiaMaxSpace.inl n} ∪ range JiaMaxSpace.inr := rfl

/-- The even-indexed subset $Q' = \{n^- \mid n \text{ even}\} \cup X^+$ of `JiaMaxSpace`. -/
def jiaEvenSet : Set JiaMaxSpace :=
  {x : JiaMaxSpace | ∃ n : ℕ, Even n ∧ x = JiaMaxSpace.inl n} ∪ range JiaMaxSpace.inr

/-- Definitional unfolding of `jiaEvenSet`. -/
lemma jiaEvenSet_def :
    jiaEvenSet =
      {x : JiaMaxSpace | ∃ n : ℕ, Even n ∧ x = JiaMaxSpace.inl n} ∪ range JiaMaxSpace.inr := rfl

/-- `jiaOddSet` is compact saturated in `JiaMaxSpace`. -/
theorem isCompactSaturated_jiaOddSet : IsCompactSaturated jiaOddSet := by
  rw [isCompactSaturated_iff_isCompact, isCompact_jiaMaxSpace_iff]
  exact Or.inr ⟨JiaMaxSpace.inl 1, Or.inl ⟨1, odd_one, rfl⟩, 1, rfl⟩

/-- `jiaEvenSet` is compact saturated in `JiaMaxSpace`. -/
theorem isCompactSaturated_jiaEvenSet : IsCompactSaturated jiaEvenSet := by
  rw [isCompactSaturated_iff_isCompact, isCompact_jiaMaxSpace_iff]
  exact Or.inr ⟨JiaMaxSpace.inl 0, Or.inl ⟨0, Even.zero, rfl⟩, 0, rfl⟩

/-- The intersection `jiaOddSet ∩ jiaEvenSet` is `Set.range JiaMaxSpace.inr` ($X^+$). -/
theorem jiaOddSet_inter_jiaEvenSet :
    jiaOddSet ∩ jiaEvenSet = range JiaMaxSpace.inr := by
  ext x
  constructor
  · rintro ⟨hodd | hr, heven | hr⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := hodd
      obtain ⟨n₂, hn₂, hx₂⟩ := heven
      have heq : n₁ = n₂ := Sum.inl.inj hx₂
      exact False.elim ((Nat.not_even_iff_odd.mpr hn₁) (heq ▸ hn₂))
    · exact hr
    · exact hr
    · exact hr
  · intro hr
    exact ⟨Or.inr hr, Or.inr hr⟩

/-- `Set.range JiaMaxSpace.inr` ($X^+$) is not compact in `JiaMaxSpace`. -/
theorem not_isCompact_range_inr_jiaMaxSpace :
    ¬ IsCompact (range JiaMaxSpace.inr) := by
  rw [isCompact_jiaMaxSpace_iff]
  rintro (⟨_, hfin⟩ | ⟨_, ⟨m, rfl⟩, ⟨n, hmn⟩⟩)
  · have hinj : Injective JiaMaxSpace.inr := Sum.inr_injective
    exact infinite_range_of_injective hinj hfin
  · exact Sum.inl_ne_inr hmn

/-- `JiaMaxSpace` is not domain-theoretically coherent. -/
theorem not_isCoherentSpace_jiaMaxSpace : ¬ IsCoherentSpace JiaMaxSpace := by
  intro hcoh
  have hcomp :=
    (hcoh.isCompactSaturated_inter
      isCompactSaturated_jiaOddSet isCompactSaturated_jiaEvenSet).isCompact
  rw [jiaOddSet_inter_jiaEvenSet] at hcomp
  exact not_isCompact_range_inr_jiaMaxSpace hcomp

/-- The lifted space `TopLift JiaMaxSpace` is compact, $T_0$, and not coherent. -/
theorem not_isCoherentSpace_topLift_jiaMaxSpace : ¬ IsCoherentSpace (TopLift JiaMaxSpace) := by
  rw [TopLift.isCoherentSpace_iff]
  exact not_isCoherentSpace_jiaMaxSpace

private lemma jiaStagePred_iff_stone (n : ℕ) (C : Set (ℕ ⊕ ℕ)) :
    (C.Finite ∨ ∃ A : Set ℕ, C = range Sum.inl ∪ (Sum.inr '' A) ∧ (A.Finite ∨ Ici n ⊆ A)) ↔
      C.Finite ∨ (range Sum.inl ⊆ C ∧ IsClosed[stoneTopology n] (Sum.inr ⁻¹' C)) := by
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨A, rfl, hA⟩
    have hpre : Sum.inr ⁻¹' (range (Sum.inl : ℕ → ℕ ⊕ ℕ) ∪ Sum.inr '' A) = A := by
      ext k
      simp
    refine ⟨subset_union_left, ?_⟩
    rw [hpre, isClosed_stoneTopology_iff]
    exact hA.imp (fun hfin ↦ hfin.subset inter_subset_left) id
  · rintro ⟨hsub, hstone⟩
    refine ⟨Sum.inr ⁻¹' C, ?_, ?_⟩
    · ext x
      rcases x with k | k
      · exact iff_of_true (hsub ⟨k, rfl⟩) (Or.inl ⟨k, rfl⟩)
      · simp
    · rw [isClosed_stoneTopology_iff] at hstone
      refine hstone.imp (fun hfin ↦ ?_) id
      have hcov : Sum.inr ⁻¹' C ⊆ Iio n ∪ (Sum.inr ⁻¹' C ∩ Ici n) := fun k hk ↦ by
        by_cases hkn : k < n
        · exact Or.inl hkn
        · exact Or.inr ⟨hk, Nat.le_of_not_lt hkn⟩
      exact ((finite_lt_nat n).union hfin).subset hcov

/-- Stage-$n$ topology $\tau_n$ on `ℕ ⊕ ℕ` approximating `jiaMaxTopology`: $C$ is closed iff $C$ is
finite or $C = X^- \cup \mathrm{Sum.inr}(A)$ for $A \subseteq \mathbb{N}$ with $A$ finite or
$[n, \infty) \subseteq A$. -/
@[instance_reducible]
def jiaMaxStageTopology (n : ℕ) : TopologicalSpace (ℕ ⊕ ℕ) :=
  TopologicalSpace.ofClosed
    {C : Set (ℕ ⊕ ℕ) |
      C.Finite ∨ ∃ A : Set ℕ, C = range Sum.inl ∪ (Sum.inr '' A) ∧ (A.Finite ∨ Ici n ⊆ A)}
    (Or.inl finite_empty)
    (fun S hS ↦ by
      rw [mem_ofPred_eq, jiaStagePred_iff_stone]
      by_cases hex_fin : ∃ C ∈ S, C.Finite
      · obtain ⟨C₀, hC₀S, hfin⟩ := hex_fin
        exact Or.inl (hfin.subset (sInter_subset_of_mem hC₀S))
      · push Not at hex_fin
        have hall : ∀ C ∈ S, range Sum.inl ⊆ C ∧ IsClosed[stoneTopology n] (Sum.inr ⁻¹' C) :=
          fun C hCS ↦ ((jiaStagePred_iff_stone n C).mp (hS hCS)).resolve_left (hex_fin C hCS)
        refine Or.inr ⟨subset_sInter fun C hCS ↦ (hall C hCS).1, ?_⟩
        rw [preimage_sInter]
        exact @isClosed_biInter ℕ _ (stoneTopology n) S _ fun C hCS ↦ (hall C hCS).2)
    (fun C₁ h₁ C₂ h₂ ↦ by
      rw [mem_ofPred_eq, jiaStagePred_iff_stone] at h₁ h₂ ⊢
      have hfin_stone : ∀ {D : Set (ℕ ⊕ ℕ)}, D.Finite →
          IsClosed[stoneTopology n] (Sum.inr ⁻¹' D) := fun hD ↦
        (isClosed_stoneTopology_iff n).mpr
          (Or.inl ((hD.preimage Sum.inr_injective.injOn).subset inter_subset_left))
      rcases h₁ with h₁fin | ⟨h₁sub, h₁cl⟩
      · rcases h₂ with h₂fin | ⟨h₂sub, h₂cl⟩
        · exact Or.inl (h₁fin.union h₂fin)
        · exact Or.inr ⟨h₂sub.trans subset_union_right,
            @IsClosed.union ℕ _ _ (stoneTopology n) (hfin_stone h₁fin) h₂cl⟩
      · rcases h₂ with h₂fin | ⟨_, h₂cl⟩
        · exact Or.inr ⟨h₁sub.trans subset_union_left,
            @IsClosed.union ℕ _ _ (stoneTopology n) h₁cl (hfin_stone h₂fin)⟩
        · exact Or.inr ⟨h₁sub.trans subset_union_left,
            @IsClosed.union ℕ _ _ (stoneTopology n) h₁cl h₂cl⟩)

/-- Closed-set characterization for `jiaMaxStageTopology n`. -/
theorem isClosed_jiaMaxStageTopology_iff (n : ℕ) {C : Set (ℕ ⊕ ℕ)} :
    IsClosed[jiaMaxStageTopology n] C ↔
      C.Finite ∨ ∃ A : Set ℕ, C = range Sum.inl ∪ (Sum.inr '' A) ∧ (A.Finite ∨ Ici n ⊆ A) := by
  rw [← @isOpen_compl_iff (ℕ ⊕ ℕ) C (jiaMaxStageTopology n)]
  change Cᶜᶜ ∈ {D : Set (ℕ ⊕ ℕ) |
    D.Finite ∨ ∃ A : Set ℕ, D = range Sum.inl ∪ (Sum.inr '' A) ∧ (A.Finite ∨ Ici n ⊆ A)} ↔ _
  rw [compl_compl]
  rfl

/-- Type carrier for the $n$-th stage $X_n$ of Jia's counterexample (`ℕ ⊕ ℕ` equipped with
`jiaMaxStageTopology n`). -/
def JiaMaxStage : ℕ → Type | _ => ℕ ⊕ ℕ

/-- Stage topology instance on `JiaMaxStage n`. -/
instance instTopologicalSpaceJiaMaxStage (n : ℕ) : TopologicalSpace (JiaMaxStage n) :=
  jiaMaxStageTopology n
/-- `JiaMaxStage n` is nonempty. -/
instance instNonemptyJiaMaxStage (n : ℕ) : Nonempty (JiaMaxStage n) := ⟨(Sum.inl 0 : ℕ ⊕ ℕ)⟩
/-- `JiaMaxStage n` is nontrivial. -/
instance instNontrivialJiaMaxStage (n : ℕ) : Nontrivial (JiaMaxStage n) :=
  ⟨⟨(Sum.inl 0 : ℕ ⊕ ℕ), (Sum.inr 0 : ℕ ⊕ ℕ), nofun⟩⟩

/-- Canonical equivalence from `ℕ ⊕ ℕ` to `JiaMaxStage n`. -/
def toJiaMaxStage (n : ℕ) : ℕ ⊕ ℕ ≃ JiaMaxStage n := Equiv.refl (ℕ ⊕ ℕ)
/-- Canonical equivalence from `JiaMaxStage n` to `ℕ ⊕ ℕ`. -/
def ofJiaMaxStage (n : ℕ) : JiaMaxStage n ≃ ℕ ⊕ ℕ := Equiv.refl (ℕ ⊕ ℕ)
@[simp, grind =] lemma ofJiaMaxStage_toJiaMaxStage (n : ℕ) (w : ℕ ⊕ ℕ) :
    ofJiaMaxStage n (toJiaMaxStage n w) = w := rfl
@[simp, grind =] lemma toJiaMaxStage_ofJiaMaxStage (n : ℕ) (x : JiaMaxStage n) :
    toJiaMaxStage n (ofJiaMaxStage n x) = x := rfl

/-- Closed-subset characterization on `JiaMaxStage n`. -/
theorem isClosed_jiaMaxStage_iff (n : ℕ) {C : Set (JiaMaxStage n)} :
    IsClosed C ↔
      (ofJiaMaxStage n '' C).Finite ∨ ∃ A : Set ℕ,
        ofJiaMaxStage n '' C = range Sum.inl ∪ (Sum.inr '' A) ∧ (A.Finite ∨ Ici n ⊆ A) := by
  have himg : ofJiaMaxStage n '' C = (C : Set (ℕ ⊕ ℕ)) := image_id C
  rw [himg]
  exact isClosed_jiaMaxStageTopology_iff n

/-- As $n$ increases, `jiaMaxStageTopology n` becomes finer (`jiaMaxStageTopology n ≤
jiaMaxStageTopology m` for `m ≤ n`). -/
theorem jiaMaxStageTopology_antitone : Antitone jiaMaxStageTopology := by
  intro m n hmn
  rw [TopologicalSpace.le_def]
  intro U hU
  have hC : IsClosed[jiaMaxStageTopology m] Uᶜ :=
    (@isClosed_compl_iff (ℕ ⊕ ℕ) (jiaMaxStageTopology m) U).mpr hU
  have hC' : IsClosed[jiaMaxStageTopology n] Uᶜ := by
    rw [isClosed_jiaMaxStageTopology_iff, jiaStagePred_iff_stone] at hC ⊢
    refine hC.imp id fun ⟨hsub, hcl⟩ ↦ ⟨hsub, ?_⟩
    have hopen : IsOpen[stoneTopology n] (Sum.inr ⁻¹' Uᶜ)ᶜ :=
      TopologicalSpace.le_def.mp (stoneTopology_antitone hmn) _
        ((@isClosed_compl_iff ℕ (stoneTopology m) (Sum.inr ⁻¹' Uᶜ)ᶜ).mp (by rwa [compl_compl]))
    exact (@isClosed_compl_iff ℕ (stoneTopology n) (Sum.inr ⁻¹' Uᶜ)ᶜ).mpr (by simpa using hopen)
      |> fun h ↦ by rwa [compl_compl] at h
  exact (@isClosed_compl_iff (ℕ ⊕ ℕ) (jiaMaxStageTopology n) U).mp hC'

/-- Identity transition map `JiaMaxStage n → JiaMaxStage m` for `m ≤ n`. -/
def jiaMaxBond ⦃m n : ℕ⦄ (_ : m ≤ n) (x : JiaMaxStage n) : JiaMaxStage m :=
  toJiaMaxStage m (ofJiaMaxStage n x)

@[simp, grind =]
lemma ofJiaMaxStage_jiaMaxBond {m n : ℕ} (h : m ≤ n) (x : JiaMaxStage n) :
    ofJiaMaxStage m (jiaMaxBond h x) = ofJiaMaxStage n x := rfl

/-- For `m ≤ n`, the identity transition map `jiaMaxBond h : JiaMaxStage n → JiaMaxStage m` is
continuous. -/
theorem continuous_jiaMaxBond {m n : ℕ} (h : m ≤ n) :
    Continuous (jiaMaxBond h) :=
  continuous_id_iff_le.mpr (jiaMaxStageTopology_antitone h)

/-- Every `JiaMaxStage n` is a $T_1$ space. -/
instance instT1SpaceJiaMaxStage (n : ℕ) : T1Space (JiaMaxStage n) where
  t1 x := (isClosed_jiaMaxStage_iff n).mpr
    (Or.inl ((finite_singleton x).image (ofJiaMaxStage n)))

/-- Every `JiaMaxStage n` is a Noetherian topological space, realized as a continuous surjective
image of `CofiniteTopology ℕ ⊕ StoneSpace n`. -/
instance instNoetherianSpaceJiaMaxStage (n : ℕ) : NoetherianSpace (JiaMaxStage n) := by
  have : NoetherianSpace (CofiniteTopology ℕ ⊕ StoneSpace n) := noetherianSpace_sum'
  let g : CofiniteTopology ℕ ⊕ StoneSpace n → JiaMaxStage n :=
    Sum.elim (fun a ↦ toJiaMaxStage n (Sum.inl (CofiniteTopology.of.symm a)))
      (fun b ↦ toJiaMaxStage n (Sum.inr (ofStone n b)))
  have hg_cont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro C hC
    rw [isClosed_sum_iff]
    rw [isClosed_jiaMaxStage_iff, jiaStagePred_iff_stone] at hC
    rcases hC with hfin | ⟨hsub, hstone⟩
    · refine ⟨CofiniteTopology.isClosed_iff.mpr (Or.inr ?_), ?_⟩
      · have hinj : Injective (fun a : CofiniteTopology ℕ ↦
            Sum.inl (CofiniteTopology.of.symm a) : CofiniteTopology ℕ → ℕ ⊕ ℕ) :=
          Sum.inl_injective.comp CofiniteTopology.of.symm.injective
        refine (hfin.preimage hinj.injOn).subset fun a ha ↦ ?_
        exact ⟨toJiaMaxStage n (Sum.inl (CofiniteTopology.of.symm a)), ha, rfl⟩
      · refine (isClosed_stoneSpace_iff n).mpr (Or.inl ?_)
        have hsub_pre : ofStone n '' (Sum.inr ⁻¹' (g ⁻¹' C)) ⊆
            Sum.inr ⁻¹' (ofJiaMaxStage n '' C) := by
          rintro k ⟨x, hx, rfl⟩
          exact ⟨toJiaMaxStage n (Sum.inr (ofStone n x)), hx, rfl⟩
        exact ((hfin.preimage Sum.inr_injective.injOn).subset inter_subset_left).subset
          (inter_subset_inter_left _ hsub_pre)
    · refine ⟨CofiniteTopology.isClosed_iff.mpr (Or.inl ?_), ?_⟩
      · refine eq_univ_iff_forall.mpr fun a ↦ ?_
        obtain ⟨y, hyC, hyeq⟩ := hsub ⟨CofiniteTopology.of.symm a, rfl⟩
        have hy' : toJiaMaxStage n (Sum.inl (CofiniteTopology.of.symm a)) = y := by
          rw [← hyeq]
          rfl
        change toJiaMaxStage n (Sum.inl (CofiniteTopology.of.symm a)) ∈ C
        rwa [hy']
      · rw [isClosed_stoneSpace_iff]
        have hpre_eq : ofStone n '' (Sum.inr ⁻¹' (g ⁻¹' C)) =
            Sum.inr ⁻¹' (ofJiaMaxStage n '' C) := by
          ext k
          refine ⟨fun ⟨x, hx, hxk⟩ ↦ ⟨toJiaMaxStage n (Sum.inr (ofStone n x)), hx,
            congrArg Sum.inr hxk⟩, fun ⟨y, hyC, hyk⟩ ↦ ?_⟩
          have hy' : toJiaMaxStage n (Sum.inr k) = y := by
            rw [← hyk]
            rfl
          refine ⟨toStone n k, ?_, rfl⟩
          change toJiaMaxStage n (Sum.inr k) ∈ C
          rwa [hy']
        rw [hpre_eq]
        rwa [← isClosed_stoneTopology_iff]
  have hg_surj : Surjective g := fun x ↦ by
    rcases hxeq : ofJiaMaxStage n x with k | k
    · exact ⟨Sum.inl (CofiniteTopology.of k), hxeq.symm⟩
    · exact ⟨Sum.inr (toStone n k), hxeq.symm⟩
  exact noetherianSpace_of_surjective g hg_cont hg_surj

/-- Every `JiaMaxStage n` is compact. -/
instance instCompactSpaceJiaMaxStage (n : ℕ) : CompactSpace (JiaMaxStage n) := inferInstance

/-- Every `JiaMaxStage n` is coherent (since it is Noetherian). -/
instance instIsCoherentSpaceJiaMaxStage (n : ℕ) : IsCoherentSpace (JiaMaxStage n) := inferInstance

/-- Every lifted stage `TopLift (JiaMaxStage n)` is coherent (and compact). -/
instance instIsCoherentSpaceTopLiftJiaMaxStage (n : ℕ) :
    IsCoherentSpace (TopLift (JiaMaxStage n)) :=
  TopLift.isCoherentSpace_iff.mpr inferInstance

/-- The infimum `⨅ n : ℕ, jiaMaxStageTopology n` coincides with `jiaMaxTopology`. -/
theorem iInf_jiaMaxStageTopology : (⨅ n : ℕ, jiaMaxStageTopology n) = jiaMaxTopology := by
  refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
  · rw [TopologicalSpace.le_def]
    intro U hU
    have hU_jia : @IsOpen JiaMaxSpace instTopologicalSpaceJiaMaxSpace U := hU
    rcases isOpen_jiaMaxSpace_iff.mp hU_jia with hfin | hsub
    · have h0 : IsOpen[jiaMaxStageTopology 0] U := by
        rw [← @isClosed_compl_iff (ℕ ⊕ ℕ) (jiaMaxStageTopology 0) U,
          isClosed_jiaMaxStageTopology_iff]
        exact Or.inl hfin
      exact TopologicalSpace.le_def.mp (iInf_le jiaMaxStageTopology 0) U h0
    · have hsing : ∀ k : ℕ, IsOpen[⨅ n, jiaMaxStageTopology n] {Sum.inr k} := fun k ↦ by
        have hk_open : IsOpen[jiaMaxStageTopology (k + 1)] {Sum.inr k} := by
          rw [← @isClosed_compl_iff (ℕ ⊕ ℕ) (jiaMaxStageTopology (k + 1)) {Sum.inr k},
            isClosed_jiaMaxStageTopology_iff, jiaStagePred_iff_stone]
          refine Or.inr ⟨fun _ hx h ↦ ?_, ?_⟩
          · obtain ⟨m, rfl⟩ := hx
            exact Sum.inl_ne_inr (mem_singleton_iff.mp h)
          · rw [isClosed_stoneTopology_iff]
            refine Or.inr fun m hm hmk ↦ ?_
            have heq : m = k := Sum.inr.inj (mem_singleton_iff.mp hmk)
            have hle : k + 1 ≤ m := hm
            omega
        exact TopologicalSpace.le_def.mp (iInf_le jiaMaxStageTopology (k + 1)) _ hk_open
      have hU_eq : U = ⋃ (k : ℕ) (_ : Sum.inr k ∈ U), ({Sum.inr k} : Set (ℕ ⊕ ℕ)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨k, rfl⟩ := hsub hx
          exact mem_iUnion₂.mpr ⟨k, hx, mem_singleton _⟩
        · intro hx
          obtain ⟨k, hkU, hxk⟩ := mem_iUnion₂.mp hx
          exact (mem_singleton_iff.mp hxk) ▸ hkU
      rw [hU_eq]
      exact @isOpen_iUnion _ _ (⨅ n, jiaMaxStageTopology n) _ fun k ↦
        @isOpen_iUnion _ _ (⨅ n, jiaMaxStageTopology n) _ fun _ ↦ hsing k
  · rw [TopologicalSpace.le_def]
    intro U hU
    have hC : IsClosed[jiaMaxStageTopology n] Uᶜ :=
      (@isClosed_compl_iff (ℕ ⊕ ℕ) (jiaMaxStageTopology n) U).mpr hU
    rw [isClosed_jiaMaxStageTopology_iff, jiaStagePred_iff_stone] at hC
    have hC_jia : IsClosed[jiaMaxTopology] Uᶜ :=
      isClosed_jiaMaxTopology_iff.mpr (hC.imp id And.left)
    exact (@isClosed_compl_iff (ℕ ⊕ ℕ) jiaMaxTopology U).mp hC_jia

/-- Concrete projective-limit homeomorphism for Jia's space: `JiaMaxSpace` is homeomorphic to the
sequential inverse limit of the Noetherian coherent spaces `(JiaMaxStage n)_{n ∈ ℕ}` along identity
bonding maps `jiaMaxBond`. -/
def jiaMaxInverseLimitHomeomorph :
    JiaMaxSpace ≃ₜ Topology.DirectedInverseLimit JiaMaxStage jiaMaxBond where
  toFun := Topology.DirectedInverseLimit.lift (P := JiaMaxStage) (f := jiaMaxBond)
    (fun n x ↦ toJiaMaxStage n (ofJiaMax x)) (fun ⦃_ _⦄ _ _ ↦ rfl)
  invFun y := toJiaMax (ofJiaMaxStage 0 (Topology.DirectedInverseLimit.proj 0 y))
  left_inv _ := rfl
  right_inv y := Topology.DirectedInverseLimit.ext fun n ↦ (y.bond (Nat.zero_le n)).symm
  continuous_toFun := by
    refine Topology.DirectedInverseLimit.continuous_lift _ _ fun n ↦ ?_
    rw [continuous_iff_isClosed]
    intro C hC
    rw [isClosed_jiaMaxSpace_iff]
    rw [isClosed_jiaMaxStage_iff, jiaStagePred_iff_stone] at hC
    rcases hC with hfin | ⟨hsub, _⟩
    · have hinj : Injective (fun x : JiaMaxSpace ↦ toJiaMaxStage n (ofJiaMax x)) :=
        (toJiaMaxStage n).injective.comp ofJiaMax.injective
      have hfin' : (toJiaMaxStage n ⁻¹' (ofJiaMaxStage n '' C)).Finite :=
        hfin.preimage (toJiaMaxStage n).injective.injOn
      exact Or.inl ((hfin'.preimage hinj.injOn).subset fun x hx ↦
        ⟨toJiaMaxStage n (ofJiaMax x), hx, rfl⟩)
    · refine Or.inr fun x hx ↦ ?_
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨y, hyC, hyeq⟩ := hsub ⟨k, rfl⟩
      have hy' : toJiaMaxStage n (Sum.inl k) = y := by rw [← hyeq]; rfl
      change toJiaMaxStage n (Sum.inl k) ∈ C
      rwa [hy']
  continuous_invFun := by
    refine continuous_def.mpr fun U hU ↦ ?_
    rcases isOpen_jiaMaxSpace_iff.mp hU with hfin | hsub
    · let V : Set (JiaMaxStage 0) := (toJiaMax ∘ ofJiaMaxStage 0) ⁻¹' U
      have hV_open : IsOpen V := by
        rw [← isClosed_compl_iff, isClosed_jiaMaxStage_iff]
        have hinj : Injective (toJiaMax ∘ ofJiaMaxStage 0) :=
          toJiaMax.injective.comp (ofJiaMaxStage 0).injective
        exact Or.inl ((hfin.preimage hinj.injOn).image (ofJiaMaxStage 0))
      exact hV_open.preimage (Topology.DirectedInverseLimit.continuous_proj 0)
    · refine isOpen_iff_mem_nhds.mpr fun y hyU ↦ ?_
      obtain ⟨k, hk⟩ := hsub hyU
      have hk_open : IsOpen ({toJiaMaxStage (k + 1) (Sum.inr k)} : Set (JiaMaxStage (k + 1))) := by
        rw [← isClosed_compl_iff, isClosed_jiaMaxStage_iff, jiaStagePred_iff_stone]
        refine Or.inr ⟨fun _ hx ↦ ?_, ?_⟩
        · obtain ⟨m, rfl⟩ := hx
          exact ⟨toJiaMaxStage (k + 1) (Sum.inl m), fun h ↦ Sum.inl_ne_inr
            (congrArg (ofJiaMaxStage (k + 1)) (mem_singleton_iff.mp h)), rfl⟩
        · rw [isClosed_stoneTopology_iff]
          refine Or.inr fun m hm ↦ ⟨toJiaMaxStage (k + 1) (Sum.inr m), fun h ↦ ?_, rfl⟩
          have heq : m = k := Sum.inr.inj
            (congrArg (ofJiaMaxStage (k + 1)) (mem_singleton_iff.mp h))
          have hle : k + 1 ≤ m := hm
          omega
      have hyW : y ∈ Topology.DirectedInverseLimit.proj (k + 1) ⁻¹'
          {toJiaMaxStage (k + 1) (Sum.inr k)} := by
        have hb : ofJiaMaxStage 0 (Topology.DirectedInverseLimit.proj 0 y) =
            ofJiaMaxStage (k + 1) (Topology.DirectedInverseLimit.proj (k + 1) y) :=
          congrArg (ofJiaMaxStage 0) (y.bond (Nat.zero_le (k + 1))).symm
        have h0 : ofJiaMaxStage 0 (Topology.DirectedInverseLimit.proj 0 y) = Sum.inr k :=
          congrArg ofJiaMax hk.symm
        exact mem_singleton_iff.mpr ((toJiaMaxStage_ofJiaMaxStage (k + 1) _).symm.trans
          (congrArg (toJiaMaxStage (k + 1)) (hb.symm.trans h0)))
      refine Filter.mem_of_superset
        ((hk_open.preimage (Topology.DirectedInverseLimit.continuous_proj (k + 1))).mem_nhds hyW)
        fun z hz ↦ ?_
      have hzk : Topology.DirectedInverseLimit.proj (k + 1) z = toJiaMaxStage (k + 1) (Sum.inr k) :=
        mem_singleton_iff.mp hz
      have hzb : ofJiaMaxStage 0 (Topology.DirectedInverseLimit.proj 0 z) =
          ofJiaMaxStage (k + 1) (Topology.DirectedInverseLimit.proj (k + 1) z) :=
        congrArg (ofJiaMaxStage 0) (z.bond (Nat.zero_le (k + 1))).symm
      change toJiaMax (ofJiaMaxStage 0 (Topology.DirectedInverseLimit.proj 0 z)) ∈ U
      rw [hzb, hzk, ofJiaMaxStage_toJiaMaxStage]
      change JiaMaxSpace.inr k ∈ U
      rw [hk]
      exact hyU

/-- Jia's contravariant sequential diagram `ℕᵒᵖ ⥤ TopCat.{0}` sending `op n` to `JiaMaxStage n`
and `(homOfLE h).op` to the identity map. -/
def jiaMaxDiagram : ℕᵒᵖ ⥤ TopCat.{0} :=
  antitoneTopologyDiagram jiaMaxStageTopology jiaMaxStageTopology_antitone

/-- Canonical cone with vertex `TopCat.of JiaMaxSpace` over `jiaMaxDiagram`. -/
def jiaMaxCone : Cone jiaMaxDiagram where
  pt := TopCat.of JiaMaxSpace
  π :=
    { app := fun n ↦
        @TopCat.ofHom JiaMaxSpace (JiaMaxStage n.unop)
          jiaMaxTopology (jiaMaxStageTopology n.unop)
          (@ContinuousMap.mk _ _ jiaMaxTopology (jiaMaxStageTopology n.unop) id
            (continuous_id_iff_le.mpr
              (iInf_jiaMaxStageTopology ▸ iInf_le jiaMaxStageTopology n.unop)))
      naturality := fun _ _ _ ↦ rfl }

/-- `jiaMaxCone` is a limit cone in `TopCat.{0}`, exhibiting the non-coherent space
`JiaMaxSpace` as the categorical $\omega$-projective limit of the coherent Noetherian spaces
`JiaMaxStage n`. -/
noncomputable def isLimitJiaMaxCone : IsLimit jiaMaxCone := by
  have heq : (⨅ n : ℕ, jiaMaxStageTopology n) = jiaMaxTopology :=
    iInf_jiaMaxStageTopology
  let eIso : (antitoneTopologyCone jiaMaxStageTopology jiaMaxStageTopology_antitone).pt ≅
      jiaMaxCone.pt :=
    @TopCat.isoOfHomeo
      (antitoneTopologyCone jiaMaxStageTopology jiaMaxStageTopology_antitone).pt
      jiaMaxCone.pt
      (@Homeomorph.mk (ℕ ⊕ ℕ) JiaMaxSpace
        (⨅ n, jiaMaxStageTopology n) jiaMaxTopology
        (Equiv.refl (ℕ ⊕ ℕ))
        (continuous_id_iff_le.mpr heq.le) (continuous_id_iff_le.mpr heq.ge))
  exact IsLimit.ofIsoLimit
    (isLimitAntitoneTopologyCone jiaMaxStageTopology jiaMaxStageTopology_antitone)
    (Cone.ext eIso fun _ ↦ by ext; rfl)

/-- Applying `TopCat.liftFunctor` preserves the limit cone `jiaMaxCone`, exhibiting the
compact non-coherent space `TopLift JiaMaxSpace` as the $\omega$-projective limit of the compact
coherent spaces `TopLift (JiaMaxStage n)`. -/
noncomputable def isLimitLiftJiaMaxCone :
    IsLimit (TopCat.liftFunctor.mapCone jiaMaxCone) :=
  isLimitOfPreserves TopCat.liftFunctor isLimitJiaMaxCone

end Papers.arxiv_2404_18614
