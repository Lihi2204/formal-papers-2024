module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.AntiCompactness
public import Papers.arxiv_2404_01733.CompactFamilies
public import Papers.arxiv_2404_01733.RapidFarah

/-!
# Farah Families and Keszegh's Hypergraph

This module formalizes Section 4.C (`\subsection{Farah families}`,
`ZOO-fin.tex:496–532`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under
standard Lean axioms:

1. **General Farah families $\mathrm{Fh}(\mathcal{Q})$ (`genFarahFamily`, `ZOO-fin.tex:505–508`)**:
   Cantor closure formula, everywhere perfectness (`isEverywherePerfect_genFarahFamily`), property
   $(S^*)$ (`hasPropertySStar_genFarahFamily`), and the canonical linear isometric equivalence
   $X_{\mathrm{Fh}(\mathcal{Q})} \simeq_{\mathrm{isom}} (\bigoplus_i X_{\mathcal{Q}_i})_{\ell_1}$
   (`CombSpace.genFarahEquivLpOne`).
2. **Example 4.5 — Farah family $\mathrm{Fh}$ (`farahFamily`, `ZOO-fin.tex:499–503`)**:
   exact equivalence with $|F \cap [2^{n-1}, 2^n)| \le 2^{n-1}/n$, property $(S^*)$, everywhere
   perfectness, the Schur property, and non-isomorphism $X_{\mathrm{Fh}} \not\simeq \ell_1$
   (`isEmpty_continuousLinearEquiv_farah_lp_one` and `..._nat`).
3. **Example 4.7 — Keszegh's hypergraph (`\label{exa-balazs}`, `ZOO-fin.tex:520–531`)**:
   for $m > 1$, the $k$-uniform hypergraph $\mathcal{H}_k$ on $[\{0, \dots, mk - 1\}]^k$, double
   counting $\|x\|_1 \le m \|x\|_{\mathcal{Q}_k} \le m \|x\|_1$, $m$-isomorphism of
   $X_{\mathrm{Fh}(\mathcal{Q})}$ with $\ell_1(V)$, non-covering by $(m - 1)k$ edges, and covering
   by any $(m - 1)k + 1$ edges (Remark 4.6 is in `Indecomposable.lean`).

## Main declarations

- `Papers.arxiv_2404_01733.genFarahFamily`,
  `Papers.arxiv_2404_01733.isEverywherePerfect_genFarahFamily`,
  `Papers.arxiv_2404_01733.hasPropertySStar_genFarahFamily`,
  `Papers.arxiv_2404_01733.CombSpace.genFarahEquivLpOne`
- `Papers.arxiv_2404_01733.farahFamily`,
  `Papers.arxiv_2404_01733.isEmpty_continuousLinearEquiv_farah_lp_one`
- `Papers.arxiv_2404_01733.keszeghFamily`,
  `Papers.arxiv_2404_01733.keszegh_l1_le_mul_norm`,
  `Papers.arxiv_2404_01733.keszeghFarahEquivLpOne`,
  `Papers.arxiv_2404_01733.keszegh_not_covered_of_card_eq`,
  `Papers.arxiv_2404_01733.keszegh_covered_of_card_gt`

## Source correspondence

- `ZOO-fin.tex`, lines 496–508, 520–532 (Examples 4.5
  `\label{exa-farah}` and 4.7 `\label{exa-balazs}`).

## Formalization Notes

None in Section 4.C.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. General Farah families $\mathrm{Fh}(\mathcal{Q})$ and $\ell_1$-direct sums -/

section GenFarah

/-- **General Farah family** (`ZOO-fin.tex:506`): given blocks $(V_i)_{i \in \iota}$ of $\Omega$ and
families $\mathcal{Q}_i \subseteq \mathcal{P}(V_i)$,
$\mathrm{Fh}(\mathcal{Q}) = \{F \in [\Omega]^{<\infty} :
\forall i,\; F \cap V_i \in \mathcal{Q}_i\}$. -/
def genFarahFamily {ι Ω : Type*} (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) : Set (Set Ω) :=
  {F ∈ finiteSubsets Ω | ∀ i : ι, (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i}

theorem genFarahFamily_def {ι Ω : Type*} (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) :
    genFarahFamily V 𝒬 =
      {F ∈ finiteSubsets Ω | ∀ i : ι, (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i} := by rfl

@[simp]
theorem mem_genFarahFamily_iff {ι Ω : Type*} {V : ι → Set Ω} {𝒬 : ∀ i, Set (Set (V i))}
    {F : Set Ω} :
    F ∈ genFarahFamily V 𝒬 ↔ F.Finite ∧ ∀ i : ι, (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i := by
  rw [genFarahFamily_def]
  change (F ∈ finiteSubsets Ω ∧ ∀ i : ι, (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i) ↔ _
  rw [mem_finiteSubsets_iff]

instance instIsHereditaryGenFarahFamily {ι Ω : Type*} (V : ι → Set Ω)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsHereditary (𝒬 i)] :
    IsHereditary (genFarahFamily V 𝒬) where
  subset_mem _ _ hAB hB := by
    rw [mem_genFarahFamily_iff] at hB ⊢
    exact ⟨hB.1.subset hAB, fun i ↦ IsHereditary.subset_mem (preimage_mono hAB) (hB.2 i)⟩

theorem isCover_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsCover (genFarahFamily V 𝒬) where
  covers x := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨G, hG, hxG⟩ := IsCover.covers (𝒞 := 𝒬 i) ⟨x, hxi⟩
    refine ⟨Subtype.val '' G, mem_genFarahFamily_iff.mpr ⟨(IsFHC.finite hG).image Subtype.val,
      fun j ↦ ?_⟩, ⟨⟨x, hxi⟩, hxG, rfl⟩⟩
    by_cases hji : j = i
    · subst hji
      rwa [Subtype.val_injective.preimage_image]
    · have h0 : (Subtype.val ⁻¹' (Subtype.val '' G) : Set (V j)) = ∅ := by
        ext z
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w _ hwz
        exact disjoint_left.mp (hdisj hji) z.2 (hwz ▸ w.2)
      rw [h0]
      exact IsFHC.empty_mem

theorem isFHC_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsFHC (genFarahFamily V 𝒬) :=
  let _ : IsCover (genFarahFamily V 𝒬) := isCover_genFarahFamily hdisj hcov 𝒬
  { empty_mem := mem_genFarahFamily_iff.mpr ⟨finite_empty, fun _ ↦ IsFHC.empty_mem⟩
    finite := fun _ hF ↦ (mem_genFarahFamily_iff.mp hF).1 }

theorem singleton_mem_fhc {X : Type*} (𝒬 : Set (Set X)) [IsFHC 𝒬] (x : X) :
    ({x} : Set X) ∈ 𝒬 := by
  obtain ⟨G, hG, hxG⟩ := IsCover.covers (𝒞 := 𝒬) x
  exact IsHereditary.subset_mem (singleton_subset_iff.mpr hxG) hG

/-- Exact Cantor closure formula for $\mathrm{Fh}(\mathcal{Q})$ over a partition $(V_i)$ into finite
sets: $\overline{\mathrm{Fh}(\mathcal{Q})} = \{A \subseteq \Omega : \forall i,\; A \cap V_i \in
\mathcal{Q}_i\}$. -/
theorem cantorClosure_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    cantorClosure (genFarahFamily V 𝒬) =
      {A : Set Ω | ∀ i : ι, (Subtype.val ⁻¹' A : Set (V i)) ∈ 𝒬 i} := by
  ext A
  rw [mem_cantorClosure_iff_finset]
  change (∀ I : Finset Ω, ∃ C ∈ genFarahFamily V 𝒬, ∀ k ∈ I, k ∈ C ↔ k ∈ A) ↔
    ∀ i : ι, (Subtype.val ⁻¹' A : Set (V i)) ∈ 𝒬 i
  refine ⟨fun h i ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨C, hC, hCA⟩ := h (hfin i).toFinset
    have heq : (Subtype.val ⁻¹' A : Set (V i)) = Subtype.val ⁻¹' C := by
      ext z
      exact (hCA z.1 ((hfin i).mem_toFinset.mpr z.2)).symm
    rw [heq]
    exact (mem_genFarahFamily_iff.mp hC).2 i
  · classical
    have hex_blk (x : Ω) : ∃ i : ι, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    choose blkOf hblkOf using hex_blk
    let B : Finset ι := I.image blkOf
    let C : Set Ω := A ∩ ⋃ i ∈ B, V i
    have hCfin : C.Finite :=
      (B.finite_toSet.biUnion fun i _ ↦ hfin i).subset inter_subset_right
    refine ⟨C, mem_genFarahFamily_iff.mpr ⟨hCfin, fun i ↦ ?_⟩, fun k hkI ↦ ?_⟩
    · by_cases hi : i ∈ B
      · have heq : (Subtype.val ⁻¹' C : Set (V i)) = Subtype.val ⁻¹' A := by
          ext z
          simp only [C, mem_preimage, mem_inter_iff, mem_iUnion, exists_prop, and_iff_left_iff_imp]
          exact fun _ ↦ ⟨i, hi, z.2⟩
        rw [heq]; exact h i
      · have heq : (Subtype.val ⁻¹' C : Set (V i)) = ∅ := by
          ext z
          simp only [C, mem_preimage, mem_inter_iff, mem_iUnion, exists_prop,
            mem_empty_iff_false, iff_false, not_and, not_exists]
          intro _ j hjB hzj
          have hij : i ≠ j := fun h' ↦ hi (h' ▸ hjB)
          exact disjoint_left.mp (hdisj hij) z.2 hzj
        rw [heq]; exact IsFHC.empty_mem
    · simp only [C, mem_inter_iff, mem_iUnion, exists_prop, and_iff_left_iff_imp]
      exact fun _ ↦ ⟨blkOf k, Finset.mem_image_of_mem blkOf hkI, hblkOf k⟩

/-- **Everywhere perfectness of $\mathrm{Fh}(\mathcal{Q})$ (`ZOO-fin.tex:507`)**. -/
theorem isEverywherePerfect_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsEverywherePerfect (genFarahFamily V 𝒬) := by
  let _ : IsFHC (genFarahFamily V 𝒬) := isFHC_genFarahFamily hdisj hcov 𝒬
  rw [isEverywherePerfect_iff]
  intro H hHinf F hF hFH
  classical
  have hF_mem := mem_genFarahFamily_iff.mp hF
  have hex_blk (x : Ω) : ∃ i : ι, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  choose blkOf hblkOf using hex_blk
  let BF : Finset ι := hF_mem.1.toFinset.image blkOf
  let U : Set Ω := ⋃ i ∈ BF, V i
  have hUfin : U.Finite := BF.finite_toSet.biUnion fun i _ ↦ hfin i
  have hFU : F ⊆ U := fun x hx ↦ mem_iUnion₂.mpr
    ⟨blkOf x, Finset.mem_image_of_mem blkOf (hF_mem.1.mem_toFinset.mpr hx), hblkOf x⟩
  have hHdiff_inf : (H \ U).Infinite := (mem_infiniteSubsets_iff.mp hHinf).sdiff hUfin
  let hitIdx : Set ι := {i : ι | i ∉ BF ∧ (H ∩ V i).Nonempty}
  have hhit_pick : ∀ i : hitIdx, ∃ x : Ω, x ∈ H ∩ V i.1 := fun i ↦ i.2.2
  choose pick hpick using hhit_pick
  have hpick_inj : Injective pick := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (hpick i).2 (hij ▸ (hpick j).2)
  have hhit_inf : Infinite hitIdx := by
    by_contra hnot_inf
    rw [not_infinite_iff_finite] at hnot_inf
    have hsub : H \ U ⊆ ⋃ i : hitIdx, V i.1 := by
      intro x ⟨hxH, hxU⟩
      have hiBF : blkOf x ∉ BF := fun hmem ↦ hxU (mem_iUnion₂.mpr ⟨blkOf x, hmem, hblkOf x⟩)
      exact mem_iUnion.mpr ⟨⟨blkOf x, hiBF, ⟨x, hxH, hblkOf x⟩⟩, hblkOf x⟩
    exact hHdiff_inf ((finite_iUnion fun i : hitIdx ↦ hfin i.1).subset hsub)
  let A : Set Ω := F ∪ range pick
  refine ⟨A, ⟨?_, mem_infiniteSubsets_iff.mpr
    ((infinite_range_of_injective hpick_inj).mono subset_union_right)⟩,
    subset_union_left, union_subset hFH (by rintro _ ⟨i, rfl⟩; exact (hpick i).1)⟩
  rw [cantorClosure_genFarahFamily hdisj hcov hfin 𝒬]
  intro i
  by_cases hiBF : i ∈ BF
  · have heq : (Subtype.val ⁻¹' A : Set (V i)) = Subtype.val ⁻¹' F := by
      ext z
      simp only [A, mem_preimage, mem_union, mem_range, or_iff_left_iff_imp]
      rintro ⟨j, hzj⟩
      exfalso
      have hij : j.1 = i := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) (hpick j).2 (hzj ▸ z.2)
      exact j.2.1 (hij ▸ hiBF)
    rw [heq]; exact hF_mem.2 i
  · have hFV : (Subtype.val ⁻¹' F : Set (V i)) = ∅ := by
      ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hzF
      exact hiBF (by
        have hblk : blkOf z.1 = i := by
          by_contra hne
          exact disjoint_left.mp (hdisj hne) (hblkOf z.1) z.2
        exact hblk ▸ Finset.mem_image_of_mem blkOf (hF_mem.1.mem_toFinset.mpr hzF))
    by_cases hne : (H ∩ V i).Nonempty
    · let j₀ : hitIdx := ⟨i, hiBF, hne⟩
      have heq : (Subtype.val ⁻¹' A : Set (V i)) = {⟨pick j₀, (hpick j₀).2⟩} := by
        ext z
        simp only [A, mem_preimage, mem_union, mem_range, mem_singleton_iff, Subtype.ext_iff]
        refine ⟨?_, fun hz ↦ Or.inr ⟨j₀, hz.symm⟩⟩
        rintro (hzF | ⟨j, hzj⟩)
        · exact False.elim (by
            have : z ∈ (∅ : Set (V i)) := hFV ▸ hzF
            exact this)
        · have hji : j = j₀ := by
            apply Subtype.ext
            by_contra hne'
            exact disjoint_left.mp (hdisj hne') (hpick j).2 (hzj ▸ z.2)
          exact (congrArg pick hji ▸ hzj).symm
      rw [heq]
      exact singleton_mem_fhc (𝒬 i) _
    · have heq : (Subtype.val ⁻¹' A : Set (V i)) = ∅ := by
        ext z
        simp only [A, mem_preimage, mem_union, mem_range, mem_empty_iff_false, iff_false, not_or,
          not_exists]
        refine ⟨fun hzF ↦ by
          have : z ∈ (∅ : Set (V i)) := hFV ▸ hzF
          exact this, fun j hzj ↦ ?_⟩
        have hji : j.1 = i := by
          by_contra hne'
          exact disjoint_left.mp (hdisj hne') (hpick j).2 (hzj ▸ z.2)
        exact hne (hji ▸ j.2.2)
      rw [heq]; exact IsFHC.empty_mem

/-- **Property $(S^*)$ for $\mathrm{Fh}(\mathcal{Q})$ (`ZOO-fin.tex:507`)**: every pairwise disjoint
sequence in $\mathrm{Fh}(\mathcal{Q})$ has infinitely many terms covered by a single set
$A \in \overline{\mathrm{Fh}(\mathcal{Q})}$. -/
theorem hasPropertySStar_genFarahFamily {ι : Type*} {V : ι → Set ℕ}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    HasPropertySStar (genFarahFamily V 𝒬) := by
  classical
  rw [hasPropertySStar_def]
  intro F hFdisj hFmem
  by_cases hfreq0 : ∃ᶠ n in atTop, F n = ∅
  · exact ⟨∅, by simp, hfreq0.mono fun n hn ↦ by simp [hn]⟩
  · have hev_ne : ∀ᶠ n in atTop, F n ≠ ∅ := by
      simpa [Filter.Frequently, not_not] using hfreq0
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_ne
    have hex_blk (x : ℕ) : ∃ i : ι, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    choose blkOf hblkOf using hex_blk
    let suppBlk (n : ℕ) : Finset ι :=
      ((mem_genFarahFamily_iff.mp (hFmem n)).1).toFinset.image blkOf
    have hstep (M : ℕ) (B : Finset ι) :
        ∃ m : ℕ, M ≤ m ∧ Disjoint (suppBlk m) B := by
      let U : Finset ℕ := B.biUnion fun i ↦ (hfin i).toFinset
      by_contra hnone
      push Not at hnone
      have hex_hit (r : Fin (U.card + 1)) :
          ∃ x ∈ U, x ∈ F (max M N₀ + r.1) := by
        obtain ⟨i, hi_supp, hiB⟩ := Finset.not_disjoint_iff.mp (hnone (max M N₀ + r.1) (by omega))
        obtain ⟨x, hxF, hxb⟩ := Finset.mem_image.mp hi_supp
        exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hiB, (hfin i).mem_toFinset.mpr (hxb ▸ hblkOf x)⟩,
          ((mem_genFarahFamily_iff.mp (hFmem _)).1).mem_toFinset.mp hxF⟩
      choose xOf hxOfU hxOfF using hex_hit
      let hitPt : Fin (U.card + 1) → U := fun r ↦ ⟨xOf r, hxOfU r⟩
      have hinj : Injective hitPt := by
        intro r₁ r₂ hEq
        have hval : xOf r₁ = xOf r₂ := congrArg Subtype.val hEq
        ext
        by_contra hne
        have hm_ne : max M N₀ + r₁.1 ≠ max M N₀ + r₂.1 := by omega
        exact disjoint_left.mp (hFdisj hm_ne) (hval ▸ hxOfF r₁) (hxOfF r₂)
      have hcard := Fintype.card_le_of_injective hitPt hinj
      simp at hcard
    let state : ℕ → ℕ × Finset ι := fun k ↦
      Nat.rec (N₀, ∅)
        (fun _ prev ↦
          let m := (hstep (prev.1 + 1) prev.2).choose
          (m, prev.2 ∪ suppBlk m))
        k
    let seq : ℕ → ℕ := fun k ↦ (state (k + 1)).1
    have hstate_lt (k : ℕ) : (state k).1 < (state (k + 1)).1 :=
      Nat.lt_of_succ_le (hstep ((state k).1 + 1) (state k).2).choose_spec.1
    have hseq_lt : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ hstate_lt (k + 1)
    have hsupp_sub (k : ℕ) : suppBlk (seq k) ⊆ (state (k + 1)).2 :=
      Finset.subset_union_right
    have hstate_mono : Monotone (fun k ↦ (state k).2) :=
      monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
    have hdisj_state (k : ℕ) : Disjoint (suppBlk (seq k)) (state k).2 :=
      (hstep ((state k).1 + 1) (state k).2).choose_spec.2
    have hdisj_seq : Pairwise (fun a b : ℕ ↦ Disjoint (suppBlk (seq a)) (suppBlk (seq b))) := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact (hdisj_state b).symm.mono_left
          ((hsupp_sub a).trans (hstate_mono (Nat.succ_le_of_lt hlt)))
      · exact (hdisj_state a).mono_right
          ((hsupp_sub b).trans (hstate_mono (Nat.succ_le_of_lt hgt)))
    let A : Set ℕ := ⋃ k : ℕ, F (seq k)
    have hAcl : A ∈ cantorClosure (genFarahFamily V 𝒬) := by
      rw [cantorClosure_genFarahFamily hdisj hcov hfin 𝒬]
      intro i
      by_cases hex : ∃ k : ℕ, i ∈ suppBlk (seq k)
      · obtain ⟨k₀, hk₀⟩ := hex
        have heq : (Subtype.val ⁻¹' A : Set (V i)) = Subtype.val ⁻¹' F (seq k₀) := by
          ext z
          simp only [A, mem_preimage, mem_iUnion]
          refine ⟨fun ⟨k, hzk⟩ ↦ ?_, fun h ↦ ⟨k₀, h⟩⟩
          have hik : i ∈ suppBlk (seq k) := by
            have hblk : blkOf z.1 = i := by
              by_contra hne
              exact disjoint_left.mp (hdisj hne) (hblkOf z.1) z.2
            exact hblk ▸ Finset.mem_image_of_mem blkOf
              (((mem_genFarahFamily_iff.mp (hFmem _)).1).mem_toFinset.mpr hzk)
          have hkk₀ : k = k₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_seq hne) hik hk₀
          exact hkk₀ ▸ hzk
        rw [heq]
        exact (mem_genFarahFamily_iff.mp (hFmem (seq k₀))).2 i
      · push Not at hex
        have heq : (Subtype.val ⁻¹' A : Set (V i)) = ∅ := by
          ext z
          simp only [A, mem_preimage, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
          intro k hzk
          have hblk : blkOf z.1 = i := by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) (hblkOf z.1) z.2
          exact hex k (hblk ▸ Finset.mem_image_of_mem blkOf
            (((mem_genFarahFamily_iff.mp (hFmem _)).1).mem_toFinset.mpr hzk))
        rw [heq]
        exact IsFHC.empty_mem
    refine ⟨{A}, by simpa using hAcl, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
    refine ⟨seq M, hseq_lt.id_le M, ?_⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact subset_iUnion (fun k ↦ F (seq k)) M

/-- Extended combinatorial norm of $\mathrm{Fh}(\mathcal{Q})$ equals the $\ell_1$-sum of block norms
$\sum'_{i \in \iota} \|x \upharpoonright V_i\|_{\mathcal{Q}_i}$ (`ZOO-fin.tex:507`). -/
theorem combENorm_genFarahFamily {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] (f : Ω → ℝ) :
    combENorm (genFarahFamily V 𝒬) f =
      ∑' i : ι, combENorm (𝒬 i) (fun z : V i ↦ f z.1) := by
  classical
  let _ : IsFHC (genFarahFamily V 𝒬) := isFHC_genFarahFamily hdisj hcov 𝒬
  have hex_blk (x : Ω) : ∃ i : ι, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  choose blkOf hblkOf using hex_blk
  refine le_antisymm ?_ ?_
  · rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    refine iSup₂_le fun F hF ↦ ?_
    let B : Finset ι := F.image blkOf
    have hpart : F = B.biUnion fun i ↦ F.filter (· ∈ V i) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hxF ↦ ⟨blkOf x, Finset.mem_image_of_mem blkOf hxF, hxF, hblkOf x⟩,
        fun ⟨_, _, hxF, _⟩ ↦ hxF⟩
    have hBdisj : (B : Set ι).PairwiseDisjoint (fun i ↦ F.filter (· ∈ V i)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      exact disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
    have hsum_split : ∑ x ∈ F, |f x| = ∑ i ∈ B, ∑ x ∈ F.filter (· ∈ V i), |f x| := by
      conv_lhs => rw [hpart]
      exact Finset.sum_biUnion hBdisj
    rw [hsum_split,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
      (CompleteLattice.summable.sum_le_tsum B fun _ _ ↦ bot_le)
    let Gi : Finset (V i) := (F.subtype (· ∈ V i))
    have hGi_mem : (Gi : Set (V i)) ∈ 𝒬 i := by
      have heq : (Gi : Set (V i)) = Subtype.val ⁻¹' (F : Set Ω) := by
        ext z; simp [Gi]
      rw [heq]
      exact (mem_genFarahFamily_iff.mp hF).2 i
    have hGi_sum : ∑ x ∈ F.filter (· ∈ V i), |f x| = ∑ z ∈ Gi, |f z.1| := by
      refine (Finset.sum_nbij (fun z : V i ↦ z.1)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hz, z.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hGi_sum, combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    exact le_iSup₂_of_le Gi hGi_mem le_rfl
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun B ↦ ?_
    have hex_opt (i : ι) : ∃ Gi : Finset (V i), (Gi : Set (V i)) ∈ 𝒬 i ∧
        combENorm (𝒬 i) (fun z : V i ↦ f z.1) = ENNReal.ofReal (∑ z ∈ Gi, |f z.1|) := by
      have _ : Finite (V i) := (hfin i).to_subtype
      let _ : Fintype (V i) := Fintype.ofFinite (V i)
      let valid : Finset (Finset (V i)) := Finset.univ.filter fun G ↦ (G : Set (V i)) ∈ 𝒬 i
      have hv_ne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using IsFHC.empty_mem (ℱ := 𝒬 i)⟩⟩
      obtain ⟨Gi, hGi, hmax⟩ := valid.exists_max_image (fun G ↦ ∑ z ∈ G, |f z.1|) hv_ne
      refine ⟨Gi, (Finset.mem_filter.mp hGi).2, le_antisymm ?_ ?_⟩
      · rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
        exact iSup₂_le fun G hG ↦ ENNReal.ofReal_le_ofReal
          (hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩))
      · rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
        exact le_iSup₂_of_le Gi (Finset.mem_filter.mp hGi).2 le_rfl
    choose Gopt hGopt_mem hGopt_eq using hex_opt
    let F : Finset Ω := B.biUnion fun i ↦ (Gopt i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_mem : (F : Set Ω) ∈ genFarahFamily V 𝒬 := by
      refine mem_genFarahFamily_iff.mpr ⟨F.finite_toSet, fun i ↦ ?_⟩
      by_cases hi : i ∈ B
      · have heq : (Subtype.val ⁻¹' (F : Set Ω) : Set (V i)) = Gopt i := by
          ext z
          simp only [F, Finset.coe_biUnion, Finset.mem_coe, mem_preimage, mem_iUnion,
            Finset.coe_map, Function.Embedding.coeFn_mk, mem_image]
          refine ⟨fun ⟨j, hjB, w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨i, hi, z, hz, rfl⟩⟩
          have hij : j = i := by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) w.2 (hwz ▸ z.2)
          subst hij
          exact Subtype.ext hwz ▸ hw
        rw [heq]; exact hGopt_mem i
      · have heq : (Subtype.val ⁻¹' (F : Set Ω) : Set (V i)) = ∅ := by
          ext z
          simp only [F, Finset.coe_biUnion, Finset.mem_coe, mem_preimage, mem_iUnion,
            Finset.coe_map, Function.Embedding.coeFn_mk, mem_image, mem_empty_iff_false,
            iff_false, not_exists, not_and]
          intro j hjB w _ hwz
          have hij : j ≠ i := fun h ↦ hi (h ▸ hjB)
          exact disjoint_left.mp (hdisj hij) w.2 (hwz ▸ z.2)
        rw [heq]; exact IsFHC.empty_mem
    have hBdisj : (B : Set ι).PairwiseDisjoint
        (fun i ↦ (Gopt i).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      rcases Finset.mem_map.mp hxi with ⟨z, _, rfl⟩
      rcases Finset.mem_map.mp hxj with ⟨w, _, hwz⟩
      have hwz' : w.1 = z.1 := hwz
      exact disjoint_left.mp (hdisj hij) z.2 (hwz' ▸ w.2)
    have hsum_eq : ∑ i ∈ B, combENorm (𝒬 i) (fun z : V i ↦ f z.1) =
        ENNReal.ofReal (∑ x ∈ F, |f x|) := by
      calc ∑ i ∈ B, combENorm (𝒬 i) (fun z : V i ↦ f z.1)
          = ∑ i ∈ B, ENNReal.ofReal (∑ z ∈ Gopt i, |f z.1|) :=
            Finset.sum_congr rfl fun i _ ↦ hGopt_eq i
        _ = ENNReal.ofReal (∑ i ∈ B, ∑ z ∈ Gopt i, |f z.1|) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).symm
        _ = ENNReal.ofReal (∑ x ∈ F, |f x|) := by
            congr 1
            rw [Finset.sum_biUnion hBdisj]
            exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum_eq, combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ IsFHC.finite hA)]
    exact le_iSup₂_of_le F hF_mem le_rfl

/-- **$\ell_1$-direct sum theorem for $\mathrm{Fh}(\mathcal{Q})$ (`ZOO-fin.tex:507`)**: for any
partition $(V_i)_{i \in \iota}$ of $\Omega$ into finite sets, $X_{\mathrm{Fh}(\mathcal{Q})}$ is
linearly isometric to $(\bigoplus_{i \in \iota} X_{\mathcal{Q}_i})_{\ell_1}$. -/
def CombSpace.genFarahEquivLpOne {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)]
    [IsCover (genFarahFamily V 𝒬)] :
    CombSpace (genFarahFamily V 𝒬) ≃ₗᵢ[ℝ] lp (fun i : ι ↦ CombSpace (𝒬 i)) 1 := by
  classical
  have hexh_blk (i : ι) (g : V i → ℝ) : IsExhMem (𝒬 i) g := by
    have _ : Finite (V i) := (hfin i).to_subtype
    let _ : Fintype (V i) := Fintype.ofFinite (V i)
    exact isExhMem_of_finSupp (𝒬 i) Finset.univ g fun z hz ↦ absurd (Finset.mem_univ z) hz
  have hex_blk (x : Ω) : ∃ i : ι, x ∈ V i := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  choose blkOf hblkOf using hex_blk
  let glue (y : ∀ i, V i → ℝ) (k : Ω) : ℝ := y (blkOf k) ⟨k, hblkOf k⟩
  have hglue_apply (y : ∀ i, V i → ℝ) (i : ι) (z : V i) : glue y z.1 = y i z := by
    rcases z with ⟨k, hki⟩
    dsimp [glue]
    have hbi : blkOf k = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hblkOf k) hki
    revert hki
    rw [← hbi]
    intro _
    rfl
  have hmem_lp (x : CombSpace (genFarahFamily V 𝒬)) :
      Memℓp (fun i : ι ↦ (⟨fun z : V i ↦ x z.1, hexh_blk i _⟩ : CombSpace (𝒬 i))) 1 := by
    rw [memℓp_gen_iff zero_lt_one]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hlt : ∑' i : ι, combENorm (𝒬 i) (fun z : V i ↦ x z.1) < ⊤ := by
      rw [← combENorm_genFarahFamily hdisj hcov hfin 𝒬 x]
      exact isFinMem_iff.mp x.exh_mem'.isFinMem
    refine ENNReal.summable_toReal hlt.ne |>.congr fun i ↦ ?_
    rfl
  refine
    { toFun := fun x ↦ ⟨fun i ↦ ⟨fun z : V i ↦ x z.1, hexh_blk i _⟩, hmem_lp x⟩
      invFun := fun y ↦ ⟨glue (fun i z ↦ y i z), by
        rw [isExhMem_iff_forall_pos]
        intro ε hε
        have hsumm : Summable (fun i : ι ↦ ‖y i‖) := by
          simpa using y.2.summable zero_lt_one
        obtain ⟨B, hB⟩ := summable_iff_vanishing_norm.mp hsumm (ε / 2) (half_pos hε)
        let E : Finset Ω := B.biUnion fun i ↦ (hfin i).toFinset
        refine ⟨E, ?_⟩
        rw [combENorm_genFarahFamily hdisj hcov hfin 𝒬]
        have hvanish : ∀ i ∈ B, combENorm (𝒬 i) (fun z : V i ↦
            coordProj (E : Set Ω)ᶜ (glue fun j w ↦ y j w) z.1) = 0 := by
          intro i hiB
          have h0 : (fun z : V i ↦ coordProj (E : Set Ω)ᶜ (glue fun j w ↦ y j w) z.1) = 0 := by
            ext z
            have hzE : z.1 ∈ (E : Set Ω) := by
              rw [Finset.mem_coe, Finset.mem_biUnion]
              exact ⟨i, hiB, (hfin i).mem_toFinset.mpr z.2⟩
            exact coordProj_apply_of_notMem (not_not_intro hzE)
          simp [h0]
        have hle_i (i : ι) : combENorm (𝒬 i) (fun z : V i ↦
            coordProj (E : Set Ω)ᶜ (glue fun j w ↦ y j w) z.1) ≤
              ENNReal.ofReal (if i ∈ B then 0 else ‖y i‖) := by
          by_cases hi : i ∈ B
          · simp [hi, hvanish i hi]
          · simp only [hi, ↓reduceIte]
            refine le_trans (combENorm_mono_pointwise (𝒬 i) fun z ↦ ?_)
              (CombSpace.ofReal_norm (𝒬 i) (y i)).symm.le
            exact (abs_coordProj_le (E : Set Ω)ᶜ _ z.1).trans_eq
              (by rw [hglue_apply (fun j w ↦ y j w) i z])
        have hsum_compl : Summable (fun i : ι ↦ if i ∈ B then (0 : ℝ) else ‖y i‖) :=
          hsumm.of_nonneg_of_le (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi])
            (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi])
        have htsum_le : ∑' i : ι, (if i ∈ B then (0 : ℝ) else ‖y i‖) ≤ ε / 2 := by
          refine hsum_compl.tsum_le_of_sum_le fun S ↦ ?_
          have hS : ∑ i ∈ S, (if i ∈ B then (0 : ℝ) else ‖y i‖) = ∑ i ∈ S \ B, ‖y i‖ := by
            have hFG : S = (S \ B) ∪ (S ∩ B) := (Finset.sdiff_union_inter S B).symm
            conv_lhs => rw [hFG]
            rw [Finset.sum_union (Finset.disjoint_sdiff_inter S B)]
            have h0 : ∑ i ∈ S ∩ B, (if i ∈ B then (0 : ℝ) else ‖y i‖) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_inter.mp hi).2]
            have h1 : ∑ i ∈ S \ B, (if i ∈ B then (0 : ℝ) else ‖y i‖) = ∑ i ∈ S \ B, ‖y i‖ :=
              Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
            linarith
          rw [hS]
          have hlt := hB (S \ B) Finset.sdiff_disjoint
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
          exact hlt.le
        calc ∑' i : ι, combENorm (𝒬 i)
              (fun z : V i ↦ coordProj (E : Set Ω)ᶜ (glue fun j w ↦ y j w) z.1)
            ≤ ∑' i : ι, ENNReal.ofReal (if i ∈ B then 0 else ‖y i‖) :=
              tsum_le_tsum hle_i
          _ = ENNReal.ofReal (∑' i : ι, (if i ∈ B then 0 else ‖y i‖)) :=
              (ENNReal.ofReal_tsum_of_nonneg
                (fun i ↦ by split_ifs <;> positivity) hsum_compl).symm
          _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal htsum_le
          _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)⟩
      left_inv := fun x ↦ by
        ext k
        exact hglue_apply (fun i z ↦ x z.1) (blkOf k) ⟨k, hblkOf k⟩
      right_inv := fun y ↦ by
        ext i z
        exact hglue_apply (fun j w ↦ y j w) i z
      map_add' := fun _ _ ↦ by ext i z; rfl
      map_smul' := fun _ _ ↦ by ext i z; rfl
      norm_map' := fun x ↦ by
        let y : lp (fun i : ι ↦ CombSpace (𝒬 i)) 1 :=
          ⟨fun i ↦ ⟨fun z : V i ↦ x z.1, hexh_blk i _⟩, hmem_lp x⟩
        change ‖y‖ = ‖x‖
        rw [lp.norm_eq_tsum_rpow zero_lt_one, CombSpace.norm_def,
          combENorm_genFarahFamily hdisj hcov hfin 𝒬 x]
        simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
        rw [ENNReal.tsum_toReal_eq fun i ↦ ?_]
        · rfl
        · rw [← CombSpace.ofReal_norm (𝒬 i) (y i)]
          exact ENNReal.ofReal_ne_top }

end GenFarah

/-! ### 2. Example 4.5: The Farah family $\mathrm{Fh}$ (`ZOO-fin.tex:499–503`) -/

section FarahExample

/-- $2^{n-1} \ge n$ for every $n \ge 1$, ensuring $2^{n-1}/n \ge 1$. -/
theorem one_le_dyadic_farah_quota (n : ℕ+) : 1 ≤ 2 ^ ((n : ℕ) - 1) / (n : ℕ) := by
  have hpow : (n : ℕ) ≤ 2 ^ ((n : ℕ) - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' n.pos
    rw [hk, Nat.add_sub_cancel]
    clear hk n
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  exact (Nat.le_div_iff_mul_le n.pos).mpr (by simpa using hpow)

/-- Block family $\mathcal{Q}_n = [I_n]^{\le \lfloor 2^{n-1}/n \rfloor}$ on
$I_n = [2^{n-1}, 2^n)$. -/
def farahBlockFamily (n : ℕ+) : Set (Set (dyadicBlock n)) :=
  atMostSubsets (dyadicBlock n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))

theorem farahBlockFamily_def (n : ℕ+) :
    farahBlockFamily n =
      atMostSubsets (dyadicBlock n) (2 ^ ((n : ℕ) - 1) / (n : ℕ)) := by rfl

theorem isFHC_atMostSubsets {X : Type*} {r : ℕ} (hr : 1 ≤ r) :
    IsFHC (atMostSubsets X r) where
  subset_mem _ _ hAB hB := by
    rw [mem_atMostSubsets_iff] at hB ⊢
    exact ⟨hB.1.subset hAB, (ncard_le_ncard hAB hB.1).trans hB.2⟩
  empty_mem := mem_atMostSubsets_iff.mpr ⟨finite_empty, by simp⟩
  covers x := ⟨{x}, mem_atMostSubsets_iff.mpr ⟨finite_singleton x, by simp [hr]⟩, mem_singleton x⟩
  finite _ hF := (mem_atMostSubsets_iff.mp hF).1

instance instIsFHCFarahBlockFamily (n : ℕ+) : IsFHC (farahBlockFamily n) := by
  rw [farahBlockFamily_def]
  exact isFHC_atMostSubsets (one_le_dyadic_farah_quota n)

/-- **Example 4.5 — Farah family $\mathrm{Fh}$ (`\label{exa-farah}`, `ZOO-fin.tex:500`)**:
$\mathrm{Fh} = \{F \in [\mathbb{N}_+]^{<\infty} : \forall n \ge 1,\; |F \cap [2^{n-1}, 2^n)| \le
2^{n-1}/n\}$. -/
def farahFamily : Set (Set ℕ+) :=
  genFarahFamily dyadicBlock farahBlockFamily

theorem farahFamily_def :
    farahFamily = genFarahFamily dyadicBlock farahBlockFamily := by rfl

/-- Exact equivalence with the real-valued inequality $|F \cap [2^{n-1}, 2^n)| \le 2^{n-1}/n$ from
`ZOO-fin.tex:500`. -/
theorem mem_farahFamily_iff {F : Set ℕ+} :
    F ∈ farahFamily ↔
      F.Finite ∧ ∀ n : ℕ+, ((F ∩ dyadicBlock n).ncard : ℝ) ≤
        ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) := by
  rw [farahFamily_def, mem_genFarahFamily_iff]
  refine and_congr_right fun hFfin ↦ forall_congr' fun n ↦ ?_
  rw [farahBlockFamily_def, mem_atMostSubsets_iff]
  have himg : Subtype.val '' (Subtype.val ⁻¹' F : Set (dyadicBlock n)) = F ∩ dyadicBlock n := by
    ext k; simp [and_comm]
  have hcard : (Subtype.val ⁻¹' F : Set (dyadicBlock n)).ncard = (F ∩ dyadicBlock n).ncard := by
    rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
  have hpre_fin : (Subtype.val ⁻¹' F : Set (dyadicBlock n)).Finite :=
    hFfin.preimage Subtype.val_injective.injOn
  rw [and_iff_right hpre_fin, hcard]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  rw [le_div_iff₀ hn_pos, Nat.le_div_iff_mul_le n.pos]
  exact_mod_cast Iff.rfl

instance instIsCoverFarahFamily : IsCover farahFamily := by
  rw [farahFamily_def]
  exact isCover_genFarahFamily dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock farahBlockFamily

instance instIsFHCFarahFamily : IsFHC farahFamily := by
  rw [farahFamily_def]
  exact isFHC_genFarahFamily dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock farahBlockFamily

/-- $\mathrm{Fh}$ is everywhere perfect (`ZOO-fin.tex:501`). -/
theorem isEverywherePerfect_farahFamily : IsEverywherePerfect farahFamily := by
  rw [farahFamily_def]
  exact isEverywherePerfect_genFarahFamily dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock
    (fun n ↦ (coe_dyadicBlockFinset n) ▸ (dyadicBlockFinset n).finite_toSet) farahBlockFamily

/-- Reindexed to $\mathbb{N}$, $\mathrm{Fh}$ satisfies property $(S^*)$ (`ZOO-fin.tex:501`). -/
theorem hasPropertySStar_farahFamily_nat :
    HasPropertySStar (reindexFamily Equiv.pnatEquivNat.symm farahFamily) := by
  let e := Equiv.pnatEquivNat.symm
  let V : ℕ+ → Set ℕ := fun n ↦ e ⁻¹' dyadicBlock n
  have hdisj : Pairwise (Disjoint on V) := fun m n hmn ↦
    disjoint_left.mpr fun k hkm hkn ↦ disjoint_left.mp (dyadicBlock_pairwiseDisjoint hmn) hkm hkn
  have hcov : ⋃ n, V n = univ := by
    ext k; simp [V, ← preimage_iUnion, iUnion_dyadicBlock]
  have hfin (n : ℕ+) : (V n).Finite :=
    ((coe_dyadicBlockFinset n) ▸ (dyadicBlockFinset n).finite_toSet).preimage e.injective.injOn
  let eqv (n : ℕ+) : V n ≃ dyadicBlock n :=
    { toFun := fun z ↦ ⟨e z.1, z.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by simp [V, w.2]⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  let 𝒬 : ∀ n : ℕ+, Set (Set (V n)) := fun n ↦ reindexFamily (eqv n) (farahBlockFamily n)
  have heq : reindexFamily e farahFamily = genFarahFamily V 𝒬 := by
    ext F
    rw [mem_reindexFamily_iff, farahFamily_def, mem_genFarahFamily_iff, mem_genFarahFamily_iff,
      finite_image_iff e.injective.injOn]
    refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
    rw [mem_reindexFamily_iff]
    have himg : (eqv n) '' (Subtype.val ⁻¹' F : Set (V n)) =
        (Subtype.val ⁻¹' (e '' F) : Set (dyadicBlock n)) := by
      ext w
      simp only [mem_image, mem_preimage, Subtype.exists]
      refine ⟨fun ⟨k, hkV, hkF, hkw⟩ ↦ ?_, fun ⟨k, hkF, hkw⟩ ↦ ⟨k, ?_, hkF, Subtype.ext hkw⟩⟩
      · have hw : e k = w.1 := congrArg Subtype.val hkw
        exact ⟨k, hkF, hw⟩
      · change e k ∈ dyadicBlock n
        exact hkw ▸ w.2
    rw [himg]
  rw [heq]
  exact hasPropertySStar_genFarahFamily hdisj hcov hfin 𝒬

/-- $X_{\mathrm{Fh}}$ has the Schur property (`ZOO-fin.tex:501`). -/
theorem hasSchurProperty_farahFamily :
    NormedSpace.HasSchurProperty ℝ (CombSpace farahFamily) := by
  have hS : NormedSpace.HasSchurProperty ℝ
      (CombSpace (reindexFamily Equiv.pnatEquivNat.symm farahFamily)) :=
    (hasSchurProperty_iff_hasPropertyS _).mpr hasPropertySStar_farahFamily_nat.hasPropertyS
  exact ((CombSpace.reindexLinearIsometryEquiv Equiv.pnatEquivNat.symm farahFamily
    ).toContinuousLinearEquiv.hasSchurProperty_iff).mp hS

/-- **Example 4.5 ($X_{\mathrm{Fh}} \not\simeq \ell_1$, `ZOO-fin.tex:501`)**: $X_{\mathrm{Fh}}$ is
not linearly homeomorphic to $\ell^1(\mathbb{N}_+, \mathbb{R})$. -/
theorem isEmpty_continuousLinearEquiv_farah_lp_one :
    IsEmpty (CombSpace farahFamily ≃L[ℝ] ℓ^1(ℕ+, ℝ)) := by
  refine ⟨fun e ↦ ?_⟩
  have heq₁ : (CombSpace.basis farahFamily).IsEquivalent
      ((lp.unconditionalBasis (ι := ℕ+) (𝕜 := ℝ) ENNReal.one_ne_top).map e.symm) :=
    lp.isEquivalent_of_continuousLinearEquiv_one e.symm
      (CombSpace.isNormalized_basis farahFamily).isSeminormalized
      ((lp.isNormalized_unconditionalBasis ENNReal.one_ne_top).isSeminormalized.map e.symm)
  have heq : (CombSpace.basis farahFamily).IsEquivalent
      (lp.unconditionalBasis (ι := ℕ+) (𝕜 := ℝ) ENNReal.one_ne_top) :=
    heq₁.trans (GeneralSchauderBasis.isEquivalent_map_left _ e.symm)
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds] at heq
  obtain ⟨_, _, C, hC, hbounds⟩ := heq
  let N : ℕ := ⌈C⌉₊ + 2
  let n : ℕ+ := ⟨N, by positivity⟩
  let E : Finset ℕ+ := dyadicBlockFinset n
  have hlp_norm : ‖∑ k ∈ E, (1 : ℝ) •
      lp.unconditionalBasis (ι := ℕ+) (𝕜 := ℝ) ENNReal.one_ne_top k‖ = (2 : ℝ) ^ (N - 1) := by
    let u := ∑ k ∈ E, (1 : ℝ) • lp.unconditionalBasis (ι := ℕ+) (𝕜 := ℝ) ENNReal.one_ne_top k
    change ‖u‖ = _
    rw [lp.norm_eq_tsum_rpow zero_lt_one]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div]
    have hu_apply (k : ℕ+) : u k = if k ∈ E then 1 else 0 := by
      simp only [u, lp.unconditionalBasis_apply, one_smul]
      have hsum_apply : ∀ S : Finset ℕ+,
          (∑ j ∈ S, lp.single (E := fun _ : ℕ+ ↦ ℝ) 1 j (1 : ℝ)) k =
            if k ∈ S then 1 else 0 := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply]
          by_cases hka : k = a
          · subst hka; simp [ha]
          · simp [hka]
      exact hsum_apply E
    rw [tsum_eq_sum (s := E) fun k hk ↦ by simp [hu_apply k, hk]]
    have hsum1 : ∑ k ∈ E, ‖u k‖ = (E.card : ℝ) := by
      calc ∑ k ∈ E, ‖u k‖ = ∑ _ ∈ E, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [hu_apply k, hk]
        _ = (E.card : ℝ) := by simp
    rw [hsum1, card_dyadicBlockFinset n]
    simp [n]
  let v : CombSpace farahFamily := ∑ k ∈ E, (1 : ℝ) • CombSpace.basis farahFamily k
  have hv_norm : ‖v‖ ≤ ((2 : ℝ) ^ (N - 1)) / (N : ℝ) := by
    rw [CombSpace.norm_le_iff (by positivity),
      combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ instIsFHCFarahFamily.finite hF)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    have hv_apply (k : ℕ+) : v k = if k ∈ E then 1 else 0 := by
      simp only [v, CombSpace.sum_apply, CombSpace.basis_apply, one_smul]
      by_cases hk : k ∈ E
      · rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ CombSpace.basisVec_apply_of_ne _ hjk.symm)
          (fun h ↦ absurd hk h)]
        simp [hk]
      · refine (Finset.sum_eq_zero fun j hj ↦ ?_).trans (by simp [hk])
        exact CombSpace.basisVec_apply_of_ne _ (fun h ↦ hk (h ▸ hj))
    have hsum_inter : ∑ k ∈ F, |v k| = ((F ∩ E).card : ℝ) := by
      have hFE : F = (F \ E) ∪ (F ∩ E) := (Finset.sdiff_union_inter F E).symm
      conv_lhs => rw [hFE]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter F E)]
      have h0 : ∑ k ∈ F \ E, |v k| = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp [hv_apply k, (Finset.mem_sdiff.mp hk).2]
      have h1 : ∑ k ∈ F ∩ E, |v k| = ((F ∩ E).card : ℝ) := by
        calc ∑ k ∈ F ∩ E, |v k| = ∑ _ ∈ F ∩ E, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk ↦ by simp [hv_apply k, (Finset.mem_inter.mp hk).2]
          _ = ((F ∩ E).card : ℝ) := by simp
      linarith
    rw [hsum_inter]
    have hcard_eq : (F ∩ E).card = ((F : Set ℕ+) ∩ dyadicBlock n).ncard := by
      rw [← coe_dyadicBlockFinset n, ← Finset.coe_inter, Set.ncard_coe_finset]
    rw [hcard_eq]
    simpa [n] using (mem_farahFamily_iff.mp hF).2 n
  have hb := (hbounds E (fun _ ↦ 1)).2
  rw [hlp_norm] at hb
  have hineq : (2 : ℝ) ^ (N - 1) ≤ C * (((2 : ℝ) ^ (N - 1)) / (N : ℝ)) :=
    hb.trans (mul_le_mul_of_nonneg_left hv_norm hC.le)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNC : (N : ℝ) ≤ C := by
    rw [mul_div_assoc', le_div_iff₀ hN_pos] at hineq
    exact le_of_mul_le_mul_right (by simpa [mul_comm] using hineq) hpow_pos
  have hlt : C < (N : ℝ) := by
    have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have hN_eq : (N : ℝ) = (⌈C⌉₊ : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  linarith

/-- $X_{\mathrm{Fh}}$ is not linearly homeomorphic to $\ell^1(\mathbb{N}, \mathbb{R})$. -/
theorem isEmpty_continuousLinearEquiv_farah_lp_one_nat :
    IsEmpty (CombSpace farahFamily ≃L[ℝ] ℓ^1(ℕ, ℝ)) := by
  have hcongr {Ω : Type} {𝒞 𝒟 : Set (Set Ω)} [IsCover 𝒞] [IsCover 𝒟] (h : 𝒞 = 𝒟) :
      CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by subst h; exact LinearIsometryEquiv.refl ℝ _
  refine ⟨fun e ↦ isEmpty_continuousLinearEquiv_farah_lp_one.false (e.trans ?_)⟩
  let eqv := Equiv.pnatEquivNat
  have h : reindexFamily eqv (finiteSubsets ℕ) = finiteSubsets ℕ+ := by
    ext E; simp [mem_reindexFamily_iff, mem_finiteSubsets_iff,
      finite_image_iff eqv.injective.injOn]
  exact ((CombSpace.finiteSubsetsEquivLpOne ℕ).symm.trans
    ((CombSpace.reindexLinearIsometryEquiv eqv (finiteSubsets ℕ)).symm.trans
      ((hcongr h).trans (CombSpace.finiteSubsetsEquivLpOne ℕ+)))).toContinuousLinearEquiv

end FarahExample


/-! ### 3. Example 4.7: Keszegh's hypergraph (`\label{exa-balazs}`, `ZOO-fin.tex:520–531`) -/

section KeszeghHypergraph

/-- Vertex set $V_k = [\{0, \dots, mk - 1\}]^k$ of Keszegh's $k$-uniform hypergraph
(`ZOO-fin.tex:522`). -/
abbrev keszeghVertices (m k : ℕ) : Type :=
  {a : Finset (Fin (m * k)) // a.card = k}

/-- Hyperedge $H^k_i = \{a \in V_k : i \in a\}$ (`ZOO-fin.tex:523`). -/
def keszeghEdge (m k : ℕ) (i : Fin (m * k)) : Set (keszeghVertices m k) :=
  {a : keszeghVertices m k | i ∈ a.1}

theorem keszeghEdge_def (m k : ℕ) (i : Fin (m * k)) :
    keszeghEdge m k i = {a : keszeghVertices m k | i ∈ a.1} := by rfl

/-- Hereditary closure $\mathcal{Q}_k = \mathrm{hc}(\mathcal{H}_k)$ (`ZOO-fin.tex:524`). -/
def keszeghFamily (m k : ℕ) : Set (Set (keszeghVertices m k)) :=
  hereditaryClosure (range (keszeghEdge m k))

theorem keszeghFamily_def (m k : ℕ) :
    keszeghFamily m k = hereditaryClosure (range (keszeghEdge m k)) := by rfl

instance instIsHereditaryKeszeghFamily (m k : ℕ) : IsHereditary (keszeghFamily m k) := by
  rw [keszeghFamily_def]
  infer_instance

instance instIsFHCKeszeghFamily {m k : ℕ} [Fact (1 < m)] [Fact (1 ≤ k)] :
    IsFHC (keszeghFamily m k) where
  empty_mem := by
    have hm : 1 < m := Fact.out
    have hk : 1 ≤ k := Fact.out
    have hpos : 0 < m * k := Nat.mul_pos (by omega) (by omega)
    rw [keszeghFamily_def, mem_hereditaryClosure_iff]
    exact ⟨keszeghEdge m k ⟨0, hpos⟩, ⟨⟨0, hpos⟩, rfl⟩, empty_subset _⟩
  covers a := by
    have hk : 1 ≤ k := Fact.out
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (a.2.symm ▸ hk)
    rw [keszeghFamily_def]
    exact ⟨keszeghEdge m k i, subset_hereditaryClosure _ ⟨i, rfl⟩, hi⟩
  finite _ _ := Set.toFinite _

/-- Every function on the finite vertex set $V_k$ belongs to $X_{\mathcal{Q}_k}$. -/
theorem isExhMem_keszeghFamily {m k : ℕ}
    (x : keszeghVertices m k → ℝ) : IsExhMem (keszeghFamily m k) x :=
  isExhMem_of_finSupp (keszeghFamily m k) Finset.univ x
    fun z hz ↦ absurd (Finset.mem_univ z) hz

/-- **Double-counting $m$-equivalence bound (`ZOO-fin.tex:525`)**: for every $m > 1$, $k \ge 1$,
and $x \in X_{\mathcal{Q}_k}$,
$\|x\|_{\mathcal{Q}_k} \le \sum_{a \in V_k} |x(a)| \le m \|x\|_{\mathcal{Q}_k}$. -/
theorem keszegh_l1_le_mul_norm {m k : ℕ} [Fact (1 < m)] [Fact (1 ≤ k)]
    (x : CombSpace (keszeghFamily m k)) :
    ‖x‖ ≤ ∑ a : keszeghVertices m k, |x a| ∧
      ∑ a : keszeghVertices m k, |x a| ≤ (m : ℝ) * ‖x‖ := by
  classical
  have hm : 1 < m := Fact.out
  have hk : 1 ≤ k := Fact.out
  refine ⟨?_, ?_⟩
  · rw [CombSpace.norm_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    exact iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
  · have hedge_le (i : Fin (m * k)) :
        ∑ a : keszeghVertices m k with i ∈ a.1, |x a| ≤ ‖x‖ := by
      let Fi : Finset (keszeghVertices m k) := Finset.univ.filter fun a ↦ i ∈ a.1
      have hFi : (Fi : Set (keszeghVertices m k)) ∈ keszeghFamily m k := by
        rw [keszeghFamily_def, mem_hereditaryClosure_iff]
        refine ⟨keszeghEdge m k i, ⟨i, rfl⟩, fun a ha ↦ ?_⟩
        rw [keszeghEdge_def]
        exact (Finset.mem_filter.mp ha).2
      exact CombSpace.sum_abs_le_norm (keszeghFamily m k) x hFi
    have hdouble : (k : ℝ) * ∑ a : keszeghVertices m k, |x a| =
        ∑ i : Fin (m * k), ∑ a : keszeghVertices m k with i ∈ a.1, |x a| := by
      calc (k : ℝ) * ∑ a : keszeghVertices m k, |x a|
          = ∑ a : keszeghVertices m k, (a.1.card : ℝ) * |x a| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [a.2]
        _ = ∑ a : keszeghVertices m k, ∑ _i ∈ a.1, |x a| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp
        _ = ∑ a : keszeghVertices m k,
              ∑ i : Fin (m * k), (if i ∈ a.1 then |x a| else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_filter]
            have hf : Finset.univ.filter (fun i ↦ i ∈ a.1) = a.1 := by ext i; simp
            rw [hf]
        _ = ∑ i : Fin (m * k),
              ∑ a : keszeghVertices m k, (if i ∈ a.1 then |x a| else 0) := Finset.sum_comm
        _ = ∑ i : Fin (m * k), ∑ a : keszeghVertices m k with i ∈ a.1, |x a| :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    have hsum_le : (k : ℝ) * ∑ a : keszeghVertices m k, |x a| ≤ ((m * k : ℕ) : ℝ) * ‖x‖ := by
      rw [hdouble]
      calc ∑ i : Fin (m * k), ∑ a : keszeghVertices m k with i ∈ a.1, |x a|
          ≤ ∑ _i : Fin (m * k), ‖x‖ := Finset.sum_le_sum fun i _ ↦ hedge_le i
        _ = ((m * k : ℕ) : ℝ) * ‖x‖ := by simp
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hmul : (k : ℝ) * ∑ a : keszeghVertices m k, |x a| ≤ (k : ℝ) * ((m : ℝ) * ‖x‖) := by
      calc (k : ℝ) * ∑ a : keszeghVertices m k, |x a|
          ≤ ((m * k : ℕ) : ℝ) * ‖x‖ := hsum_le
        _ = (k : ℝ) * ((m : ℝ) * ‖x‖) := by push_cast; ring
    exact le_of_mul_le_mul_left hmul hk_pos

/-- **Non-covering by $(m - 1)k$ hyperedges (`ZOO-fin.tex:530`)**: for every subset
$I \subseteq \{0, \dots, mk - 1\}$ of cardinality $(m - 1)k$, $V_k \setminus \bigcup_{i \in I}
H^k_i$ consists of the single complement $k$-set $\{0, \dots, mk - 1\} \setminus I$. -/
theorem keszegh_not_covered_of_card_eq {m k : ℕ} (hm : 1 < m) (hk : 1 ≤ k)
    {I : Finset (Fin (m * k))} (hI : I.card = (m - 1) * k) :
    ∃ a₀ : keszeghVertices m k,
      (univ \ ⋃ i ∈ I, keszeghEdge m k i) = {a₀} := by
  have hsub : I ⊆ Finset.univ := Finset.subset_univ I
  have hcard_compl : (Finset.univ \ I).card = k := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hI]
    have hmk : m * k = (m - 1) * k + k := by
      calc m * k = ((m - 1) + 1) * k := by congr 1; omega
        _ = (m - 1) * k + k := by ring
    omega
  let a₀ : keszeghVertices m k := ⟨Finset.univ \ I, hcard_compl⟩
  refine ⟨a₀, ?_⟩
  ext a
  simp only [Set.mem_sdiff, mem_univ, true_and, mem_iUnion, exists_prop, not_exists, not_and,
    keszeghEdge_def, mem_singleton_iff]
  change (∀ i ∈ I, i ∉ a.1) ↔ a = a₀
  refine ⟨fun hdisj ↦ Subtype.ext ?_, fun ha i hiI hia ↦ ?_⟩
  · have hsub_c : a.1 ⊆ Finset.univ \ I := fun i hi ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiI ↦ hdisj i hiI hi⟩
    exact Finset.eq_of_subset_of_card_le hsub_c (by rw [hcard_compl, a.2])
  · subst ha
    exact (Finset.mem_sdiff.mp hia).2 hiI

/-- **Covering by any $(m - 1)k + 1$ (or more) hyperedges (`ZOO-fin.tex:530`)**: whenever
$m > 1$ and $|I| > (m - 1)k$, $\bigcup_{i \in I} H^k_i = V_k$. -/
theorem keszegh_covered_of_card_gt {m k : ℕ} (hm : 1 < m)
    {I : Finset (Fin (m * k))} (hI : (m - 1) * k < I.card) :
    (⋃ i ∈ I, keszeghEdge m k i) = univ := by
  ext a
  simp only [mem_iUnion, exists_prop, keszeghEdge_def, mem_univ, iff_true]
  change ∃ i ∈ I, i ∈ a.1
  by_contra hnone
  push Not at hnone
  have hsub : a.1 ⊆ Finset.univ \ I := fun i hi ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiI ↦ hnone i hiI hi⟩
  have hle := Finset.card_le_card hsub
  have hcard_I : I.card ≤ m * k := by simpa using Finset.card_le_univ I
  rw [a.2, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
    Fintype.card_fin] at hle
  have hmk : m * k = (m - 1) * k + k := by
    calc m * k = ((m - 1) + 1) * k := by congr 1; omega
      _ = (m - 1) * k + k := by ring
  omega

/-- Disjoint union $V = \bigsqcup_{k \ge 1} V_k$ of Keszegh vertex blocks (`ZOO-fin.tex:524`). -/
abbrev keszeghTotalVertices (m : ℕ) : Type :=
  Σ k : ℕ+, keszeghVertices m k

/-- Block slice $V_k \subseteq V$ inside `keszeghTotalVertices m`. -/
def keszeghBlockSet (m : ℕ) (k : ℕ+) : Set (keszeghTotalVertices m) :=
  {p : keszeghTotalVertices m | p.1 = k}

@[simp]
theorem mem_keszeghBlockSet_iff {m : ℕ} {k : ℕ+} {p : keszeghTotalVertices m} :
    p ∈ keszeghBlockSet m k ↔ p.1 = k := by rfl

/-- Lifted hypergraph family on `keszeghBlockSet m k`. -/
def keszeghBlockFamily (m : ℕ) (k : ℕ+) : Set (Set (keszeghBlockSet m k)) :=
  reindexFamily
    { toFun := fun z : keszeghBlockSet m k ↦
        ((mem_keszeghBlockSet_iff.mp z.2) ▸ z.1.2 : keszeghVertices m k)
      invFun := fun a ↦ ⟨⟨k, a⟩, mem_keszeghBlockSet_iff.mpr rfl⟩
      left_inv := fun ⟨⟨j, a⟩, h⟩ ↦ by
        have hjk : j = k := mem_keszeghBlockSet_iff.mp h
        subst hjk; rfl
      right_inv := fun _ ↦ rfl }
    (keszeghFamily m k)

instance instIsFHCKeszeghBlockFamily {m : ℕ} [Fact (1 < m)] (k : ℕ+) :
    IsFHC (keszeghBlockFamily m k) := by
  have _ : Fact (1 ≤ (k : ℕ)) := ⟨k.pos⟩
  rw [keszeghBlockFamily]
  infer_instance

instance instIsCoverKeszeghGenFarah {m : ℕ} [Fact (1 < m)] :
    IsCover (genFarahFamily (keszeghBlockSet m) (keszeghBlockFamily m)) :=
  isCover_genFarahFamily
    (fun _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_keszeghBlockSet_iff.mp h₁).symm.trans (mem_keszeghBlockSet_iff.mp h₂)))
    (eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr ⟨p.1, mem_keszeghBlockSet_iff.mpr rfl⟩)
    (keszeghBlockFamily m)

/-- **Example 4.7 ($m$-isomorphism $X_{\mathrm{Fh}(\mathcal{Q})} \simeq \ell_1(V)$,
`ZOO-fin.tex:524–525`)**: for every $m > 1$, the Farah space built from Keszegh's hypergraphs is
$m$-isomorphic to $\ell^1(V, \mathbb{R})$. -/
theorem keszeghFarahEquivLpOne {m : ℕ} [Fact (1 < m)] :
    ∃ T : CombSpace (genFarahFamily (keszeghBlockSet m) (keszeghBlockFamily m)) ≃L[ℝ]
        ℓ^1(keszeghTotalVertices m, ℝ),
      ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (m : ℝ) * ‖x‖ := by
  classical
  have hm : 1 < m := Fact.out
  let ℱ := genFarahFamily (keszeghBlockSet m) (keszeghBlockFamily m)
  have hdisj : Pairwise (Disjoint on keszeghBlockSet m) :=
    fun _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_keszeghBlockSet_iff.mp h₁).symm.trans (mem_keszeghBlockSet_iff.mp h₂))
  have hcov : ⋃ k : ℕ+, keszeghBlockSet m k = univ :=
    eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr ⟨p.1, mem_keszeghBlockSet_iff.mpr rfl⟩
  have hfin (k : ℕ+) : (keszeghBlockSet m k).Finite :=
    (Set.finite_univ (α := keszeghVertices m k)).image (fun a ↦ (⟨k, a⟩ : keszeghTotalVertices m))
      |>.subset fun p h ↦ by
        rcases p with ⟨j, a⟩
        have hjk : j = k := mem_keszeghBlockSet_iff.mp h
        subst hjk; exact ⟨a, mem_univ a, rfl⟩
  let _ : IsFHC ℱ := isFHC_genFarahFamily hdisj hcov (keszeghBlockFamily m)
  have hbound (x : keszeghTotalVertices m → ℝ) (k : ℕ+) :
      let _ : Fact (1 ≤ (k : ℕ)) := ⟨k.pos⟩
      let uk : CombSpace (keszeghFamily m k) := ⟨fun a ↦ x ⟨k, a⟩, isExhMem_keszeghFamily _⟩
      combENorm (keszeghBlockFamily m k) (fun z : keszeghBlockSet m k ↦ x z.1) =
        ENNReal.ofReal ‖uk‖ ∧
      ‖uk‖ ≤ ∑ a : keszeghVertices m k, |x ⟨k, a⟩| ∧
      ∑ a : keszeghVertices m k, |x ⟨k, a⟩| ≤ (m : ℝ) * ‖uk‖ := by
    let _ : Fact (1 ≤ (k : ℕ)) := ⟨k.pos⟩
    let eqv : keszeghBlockSet m k ≃ keszeghVertices m k :=
      { toFun := fun z ↦ (mem_keszeghBlockSet_iff.mp z.2) ▸ z.1.2
        invFun := fun a ↦ ⟨⟨k, a⟩, mem_keszeghBlockSet_iff.mpr rfl⟩
        left_inv := fun ⟨⟨j, _⟩, h⟩ ↦ by
          have hjk : j = k := mem_keszeghBlockSet_iff.mp h
          subst hjk; rfl
        right_inv := fun _ ↦ rfl }
    let uk : CombSpace (keszeghFamily m k) := ⟨fun a ↦ x ⟨k, a⟩, isExhMem_keszeghFamily _⟩
    have hpt : (fun z : keszeghBlockSet m k ↦ x z.1) = (uk : keszeghVertices m k → ℝ) ∘ eqv := by
      ext ⟨⟨j, _⟩, h⟩
      have hjk : j = k := mem_keszeghBlockSet_iff.mp h
      subst hjk; rfl
    refine ⟨?_, keszegh_l1_le_mul_norm uk⟩
    rw [keszeghBlockFamily, hpt, combENorm_comp_equiv eqv (keszeghFamily m k) uk,
      ← CombSpace.ofReal_norm (keszeghFamily m k) uk]
  have hen_bounds (f : keszeghTotalVertices m → ℝ) :
      combENorm ℱ f ≤ combENorm (finiteSubsets (keszeghTotalVertices m)) f ∧
      combENorm (finiteSubsets (keszeghTotalVertices m)) f ≤
        ENNReal.ofReal (m : ℝ) * combENorm ℱ f := by
    refine ⟨?_, ?_⟩
    · rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ (mem_genFarahFamily_iff.mp hF).1),
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF)]
      exact iSup₂_le fun F hF ↦
        le_iSup₂_of_le F (mem_finiteSubsets_iff.mpr (mem_genFarahFamily_iff.mp hF).1) le_rfl
    · rw [combENorm_genFarahFamily hdisj hcov hfin (keszeghBlockFamily m) f,
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF)]
      refine iSup₂_le fun F _ ↦ ?_
      let B : Finset ℕ+ := F.image Sigma.fst
      have hsum_F : ∑ p ∈ F, |f p| ≤ ∑ k ∈ B, ∑ a : keszeghVertices m k, |f ⟨k, a⟩| := by
        have hsub : F ⊆ B.sigma (fun k ↦ (Finset.univ : Finset (keszeghVertices m k))) :=
          fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hp, Finset.mem_univ _⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans_eq
          (Finset.sum_sigma B _ _)
      calc ENNReal.ofReal (∑ p ∈ F, |f p|)
          ≤ ENNReal.ofReal (∑ k ∈ B, ∑ a : keszeghVertices m k, |f ⟨k, a⟩|) :=
            ENNReal.ofReal_le_ofReal hsum_F
        _ = ∑ k ∈ B, ENNReal.ofReal (∑ a : keszeghVertices m k, |f ⟨k, a⟩|) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ ∑ k ∈ B, ENNReal.ofReal (m : ℝ) *
              combENorm (keszeghBlockFamily m k) (fun z ↦ f z.1) :=
            Finset.sum_le_sum fun k _ ↦ by
              obtain ⟨heq, _, h2⟩ := hbound f k
              rw [heq, ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal h2
        _ = ENNReal.ofReal (m : ℝ) *
              ∑ k ∈ B, combENorm (keszeghBlockFamily m k) (fun z ↦ f z.1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (m : ℝ) *
              ∑' k : ℕ+, combENorm (keszeghBlockFamily m k) (fun z ↦ f z.1) :=
            mul_le_mul_of_nonneg_left
              (CompleteLattice.summable.sum_le_tsum B fun _ _ ↦ bot_le) bot_le
  have hexh_iff (f : keszeghTotalVertices m → ℝ) :
      IsExhMem ℱ f ↔ IsExhMem (finiteSubsets (keszeghTotalVertices m)) f := by
    rw [isExhMem_iff_forall_pos, isExhMem_iff_forall_pos]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨E, hE⟩ := h (ε / (m : ℝ)) (div_pos hε hm_pos)
      refine ⟨E, lt_of_le_of_lt (hen_bounds _).2 ?_⟩
      calc ENNReal.ofReal (m : ℝ) * combENorm ℱ (coordProj (E : Set _)ᶜ f)
          = combENorm ℱ (coordProj (E : Set _)ᶜ f) * ENNReal.ofReal (m : ℝ) := mul_comm _ _
        _ < ENNReal.ofReal (ε / (m : ℝ)) * ENNReal.ofReal (m : ℝ) :=
            ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hm_pos).ne'
              ENNReal.ofReal_ne_top hE
        _ = ENNReal.ofReal ε := by
            rw [mul_comm, ← ENNReal.ofReal_mul hm_pos.le, mul_div_cancel₀ ε hm_pos.ne']
    · obtain ⟨E, hE⟩ := h ε hε
      exact ⟨E, lt_of_le_of_lt (hen_bounds _).1 hE⟩
  let toFiniteCLM : CombSpace ℱ →L[ℝ] CombSpace (finiteSubsets (keszeghTotalVertices m)) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨x, (hexh_iff x).mp x.exh_mem'⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (m : ℝ)
      (fun x ↦ by
        let y : CombSpace (finiteSubsets (keszeghTotalVertices m)) :=
          ⟨x, (hexh_iff x).mp x.exh_mem'⟩
        change ‖y‖ ≤ (m : ℝ) * ‖x‖
        rw [CombSpace.norm_le_iff (mul_nonneg (by positivity) (norm_nonneg x)),
          ENNReal.ofReal_mul (by positivity), CombSpace.ofReal_norm ℱ x]
        exact (hen_bounds x).2)
  let fromFiniteCLM : CombSpace (finiteSubsets (keszeghTotalVertices m)) →L[ℝ] CombSpace ℱ :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨y, (hexh_iff y).mpr y.exh_mem'⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun y ↦ by
        rw [one_mul, CombSpace.norm_le_iff (norm_nonneg y), CombSpace.ofReal_norm _ y]
        exact (hen_bounds y).1)
  let equivFin : CombSpace ℱ ≃L[ℝ] CombSpace (finiteSubsets (keszeghTotalVertices m)) :=
    ContinuousLinearEquiv.equivOfInverse toFiniteCLM fromFiniteCLM (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨equivFin.trans (CombSpace.finiteSubsetsEquivLpOne _).toContinuousLinearEquiv, fun x ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]
  refine ⟨?_, toFiniteCLM.le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg x))⟩
  have h1 := fromFiniteCLM.le_opNorm (equivFin x)
  have hle1 : ‖fromFiniteCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖x‖ = ‖fromFiniteCLM (equivFin x)‖ := rfl
    _ ≤ ‖fromFiniteCLM‖ * ‖equivFin x‖ := h1
    _ ≤ 1 * ‖equivFin x‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    _ = ‖equivFin x‖ := one_mul _

end KeszeghHypergraph

end Papers.arxiv_2404_01733
