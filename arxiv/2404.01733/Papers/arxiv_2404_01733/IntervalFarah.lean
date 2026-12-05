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

public import Papers.arxiv_2404_01733.FarahFamilies
public import Papers.arxiv_2404_01733.Structural
import Mathlib.Analysis.PSeries

/-!
# Farah Families with Intervals (`\mathrm{iFh}(\mathcal{Q})`, Examples 4.8 and 4.9)

This module formalizes the first part of Section 4.D (`\subsection{Farah families with intervals}`,
`ZOO-fin.tex:533–551`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under
standard Lean axioms (Example 4.10 and the Example 4.8 zoo-cell sharp repair are formalized in
`SchreierIntervalFarah.lean`):

1. **General Farah families with intervals $\mathrm{iFh}(\mathcal{Q})$
   (`intervalFarahFamilyGen`, `ZOO-fin.tex:534–537`)**:
   equivalence of the "all but possibly one block" definition with
   $\{F \cup E : F \in \mathrm{Fh}(\mathcal{Q}),\; E \subseteq V_i\}$, Cantor closure formula,
   everywhere perfectness (`isEverywherePerfect_intervalFarahFamilyGen`), and combinatorial norm
   upper bound (`combENorm_intervalFarahFamilyGen_le`).
2. **Example 4.8 — $\mathrm{Fh}$ with intervals (`\label{exa-spoiled-farah}`,
   `ZOO-fin.tex:539–544`)**:
   `intervalFarahFamily` ($\mathrm{iFh}$ on $\mathbb{N}_+$) and `intervalFarahFamilyNat` (on
   $\mathbb{N}$), failure of $(U_S)$ (`not_hasUniformSchur_intervalFarahFamilyNat`), isomorphic copy
   of $c_0$ (`containsCopy_zeroAtInfty_intervalFarahFamilyNat` and `..._intervalFarahFamily`), plus
   the counterexample refuting the prose remark that $\mathrm{iFh}$ satisfies $(U_{\neg c_0})$
   (`not_hasUniformNoC0_intervalFarahFamilyNat`, witnessed by $F_r = I_{2^{r+1}}$) paired with
   divergence on the unthinned dyadic interval sequence
   (`iSup_tsum_dyadicBlocks_intervalFarahFamilyNat_eq_top`).
3. **Example 4.9 — "$n^2$ Farah" with intervals (`\label{iFh-n2}`, `ZOO-fin.tex:546–550`)**:
   `triadicIntervalFarah` on $V_n = [3^{n-1}, 3^n)$, quota bound $1 \le 2 \cdot 3^{n-1}/n^2$,
   everywhere perfectness, and failure of $(U_{\neg c_0})$ witnessed directly by $(V_n)$.

## Main declarations

- `Papers.arxiv_2404_01733.intervalFarahFamilyGen`,
  `Papers.arxiv_2404_01733.intervalFarahFamilyGen_eq_union`,
  `Papers.arxiv_2404_01733.cantorClosure_intervalFarahFamilyGen`,
  `Papers.arxiv_2404_01733.isEverywherePerfect_intervalFarahFamilyGen`
- `Papers.arxiv_2404_01733.intervalFarahFamily`,
  `Papers.arxiv_2404_01733.not_hasUniformSchur_intervalFarahFamilyNat`,
  `Papers.arxiv_2404_01733.containsCopy_zeroAtInfty_intervalFarahFamily`,
  `Papers.arxiv_2404_01733.not_hasUniformNoC0_intervalFarahFamilyNat`,
  `Papers.arxiv_2404_01733.iSup_tsum_dyadicBlocks_intervalFarahFamilyNat_eq_top`
- `Papers.arxiv_2404_01733.triadicIntervalFarah`,
  `Papers.arxiv_2404_01733.not_hasUniformNoC0_triadicIntervalFarah`

## Source correspondence

- `ZOO-fin.tex`, lines 533–551 (Examples 4.8 and 4.9).

## Source notes

- **Example 4.8 (`ZOO-fin.tex:542`)**: The prose states that $\mathrm{iFh}$ satisfies
  $(U_{\neg c_0})$. In fact, along the thinned dyadic blocks $F_r = I_{2^{r+1}}$ ($r \ge 0$), every
  $A \in \overline{\mathrm{iFh}}$ satisfies $|A \cap I_n| \le |I_n|/n$ for all $n$ except at most
  one $n_0$, giving $\sum_{r=0}^\infty |A \cap F_r|/|F_r| \le 1 + \sum_{r=0}^\infty 2^{-(r+1)} = 2$
  (`not_hasUniformNoC0_intervalFarahFamilyNat`). On the unthinned sequence $(I_n)_{n \ge 1}$ the
  supremum-series does diverge (`iSup_tsum_dyadicBlocks_intervalFarahFamilyNat_eq_top`), and a
  genuine zoo witness satisfying `IsEverywherePerfect`, `HasUniformNoC0`, `¬ HasUniformSchur`, and
  `ContainsCopy ℝ C₀(ℕ, ℝ)` simultaneously is constructed in `SchreierIntervalFarah.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. General Farah families with intervals $\mathrm{iFh}(\mathcal{Q})$ -/

section GenIntervalFarah

/-- **General Farah family with intervals** (`ZOO-fin.tex:534`):
$\mathrm{iFh}(\mathcal{Q}) = \{F \in [\Omega]^{<\infty} : F \cap V_i \in \mathcal{Q}_i
\text{ for all but possibly one } i\}$. -/
def intervalFarahFamilyGen {ι Ω : Type*} (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) :
    Set (Set Ω) :=
  {F ∈ finiteSubsets Ω | ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i}

theorem intervalFarahFamilyGen_def {ι Ω : Type*} (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) :
    intervalFarahFamilyGen V 𝒬 =
      {F ∈ finiteSubsets Ω |
        ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i} := by rfl

@[simp]
theorem mem_intervalFarahFamilyGen_iff {ι Ω : Type*} {V : ι → Set Ω}
    {𝒬 : ∀ i, Set (Set (V i))} {F : Set Ω} :
    F ∈ intervalFarahFamilyGen V 𝒬 ↔
      F.Finite ∧ ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → (Subtype.val ⁻¹' F : Set (V i)) ∈ 𝒬 i := by
  rw [intervalFarahFamilyGen_def]
  change (F ∈ finiteSubsets Ω ∧ _) ↔ _
  rw [mem_finiteSubsets_iff]

theorem genFarahFamily_subset_intervalFarahFamilyGen {ι Ω : Type*} [Nonempty ι]
    (V : ι → Set Ω) (𝒬 : ∀ i, Set (Set (V i))) :
    genFarahFamily V 𝒬 ⊆ intervalFarahFamilyGen V 𝒬 := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  intro F hF
  rcases mem_genFarahFamily_iff.mp hF with ⟨hfin, hall⟩
  exact mem_intervalFarahFamilyGen_iff.mpr ⟨hfin, i₀, fun i _ ↦ hall i⟩

theorem block_subset_mem_intervalFarahFamilyGen {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] (i₀ : ι) {E : Set Ω} (hE : E ⊆ V i₀) :
    E ∈ intervalFarahFamilyGen V 𝒬 := by
  refine mem_intervalFarahFamilyGen_iff.mpr ⟨(hfin i₀).subset hE, i₀, fun i hi ↦ ?_⟩
  have h0 : (Subtype.val ⁻¹' E : Set (V i)) = ∅ := by
    ext z
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hzE ↦ disjoint_left.mp (hdisj hi) z.2 (hE hzE)
  rw [h0]
  exact IsFHC.empty_mem

/-- **Union-with-interval presentation (`ZOO-fin.tex:535`)**:
$\mathrm{iFh}(\mathcal{Q}) = \{F \cup E : F \in \mathrm{Fh}(\mathcal{Q}) \text{ and } E \subseteq
V_i \text{ for some } i\}$. -/
theorem intervalFarahFamilyGen_eq_union {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    intervalFarahFamilyGen V 𝒬 =
      {G : Set Ω | ∃ F ∈ genFarahFamily V 𝒬, ∃ i₀ : ι, ∃ E ⊆ V i₀, G = F ∪ E} := by
  ext G
  refine ⟨fun hG ↦ ?_, ?_⟩
  · rcases mem_intervalFarahFamilyGen_iff.mp hG with ⟨hGfin, i₀, hall⟩
    refine ⟨G \ V i₀, mem_genFarahFamily_iff.mpr ⟨hGfin.sdiff, fun i ↦ ?_⟩,
      i₀, G ∩ V i₀, inter_subset_right, (sdiff_union_inter G (V i₀)).symm⟩
    by_cases hi : i = i₀
    · subst hi
      have h0 : (Subtype.val ⁻¹' (G \ V i) : Set (V i)) = ∅ := by
        ext z; simp
      rw [h0]
      exact IsFHC.empty_mem
    · exact IsHereditary.subset_mem (preimage_mono sdiff_subset) (hall i hi)
  · rintro ⟨F, hF, i₀, E, hEV, rfl⟩
    rcases mem_genFarahFamily_iff.mp hF with ⟨hFfin, hFslices⟩
    refine mem_intervalFarahFamilyGen_iff.mpr
      ⟨hFfin.union ((hfin i₀).subset hEV), i₀, fun i hi ↦ ?_⟩
    have heq : (Subtype.val ⁻¹' (F ∪ E) : Set (V i)) = Subtype.val ⁻¹' F := by
      ext z
      simp only [mem_preimage, mem_union, or_iff_left_iff_imp]
      exact fun hzE ↦ (disjoint_left.mp (hdisj hi) z.2 (hEV hzE)).elim
    rw [heq]
    exact hFslices i

instance instIsHereditaryIntervalFarahFamilyGen {ι Ω : Type*} (V : ι → Set Ω)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsHereditary (𝒬 i)] :
    IsHereditary (intervalFarahFamilyGen V 𝒬) where
  subset_mem _ _ hAB hB := by
    rcases mem_intervalFarahFamilyGen_iff.mp hB with ⟨hfin, i₀, hall⟩
    exact mem_intervalFarahFamilyGen_iff.mpr
      ⟨hfin.subset hAB, i₀, fun i hi ↦ IsHereditary.subset_mem (preimage_mono hAB) (hall i hi)⟩

theorem isCover_intervalFarahFamilyGen {ι Ω : Type*} [Nonempty ι] {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsCover (intervalFarahFamilyGen V 𝒬) where
  covers x := by
    have _ := isCover_genFarahFamily hdisj hcov 𝒬
    obtain ⟨F, hF, hxF⟩ := IsCover.covers (𝒞 := genFarahFamily V 𝒬) x
    exact ⟨F, genFarahFamily_subset_intervalFarahFamilyGen V 𝒬 hF, hxF⟩

theorem isFHC_intervalFarahFamilyGen {ι Ω : Type*} [Nonempty ι] {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsFHC (intervalFarahFamilyGen V 𝒬) :=
  { instIsHereditaryIntervalFarahFamilyGen V 𝒬,
    isCover_intervalFarahFamilyGen hdisj hcov 𝒬 with
    empty_mem := by
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      exact mem_intervalFarahFamilyGen_iff.mpr ⟨finite_empty, i₀, fun _ _ ↦ IsFHC.empty_mem⟩
    finite := fun _ hF ↦ (mem_intervalFarahFamilyGen_iff.mp hF).1 }

/-- **Cantor closure of $\mathrm{iFh}(\mathcal{Q})$**: when every block $V_i$ is finite,
$\overline{\mathrm{iFh}(\mathcal{Q})} = \{A \subseteq \Omega : \exists i_0,\; \forall i \ne i_0,\;
A \cap V_i \in \mathcal{Q}_i\}$. -/
theorem cantorClosure_intervalFarahFamilyGen {ι Ω : Type*} [Nonempty ι] {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    cantorClosure (intervalFarahFamilyGen V 𝒬) =
      {A : Set Ω | ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → (Subtype.val ⁻¹' A : Set (V i)) ∈ 𝒬 i} := by
  let _ := isFHC_intervalFarahFamilyGen hdisj hcov 𝒬
  ext A
  rw [mem_cantorClosure_iff_forall_finite_subset]
  refine ⟨fun hA ↦ ?_, fun ⟨i₀, hall⟩ F hFA hFfin ↦ ?_⟩
  · by_contra hnot
    have hnot' : ∀ i₀ : ι, ∃ i ≠ i₀, (Subtype.val ⁻¹' A : Set (V i)) ∉ 𝒬 i := by
      simpa [not_exists, not_forall] using hnot
    obtain ⟨j₀⟩ := (inferInstance : Nonempty ι)
    obtain ⟨i₁, hi₁_ne, hi₁_bad⟩ := hnot' j₀
    obtain ⟨i₂, hi₂_ne, hi₂_bad⟩ := hnot' i₁
    let S : Set Ω := A ∩ (V i₁ ∪ V i₂)
    have hSfin : S.Finite := ((hfin i₁).union (hfin i₂)).subset inter_subset_right
    have hSmem := hA S inter_subset_left hSfin
    rcases mem_intervalFarahFamilyGen_iff.mp hSmem with ⟨_, k, hk⟩
    have hpre₁ : (Subtype.val ⁻¹' S : Set (V i₁)) = Subtype.val ⁻¹' A := by
      ext z; simp [S]
    have hpre₂ : (Subtype.val ⁻¹' S : Set (V i₂)) = Subtype.val ⁻¹' A := by
      ext z; simp [S]
    by_cases hk₁ : i₁ = k
    · subst hk₁
      exact hi₂_bad (hpre₂ ▸ hk i₂ hi₂_ne)
    · exact hi₁_bad (hpre₁ ▸ hk i₁ hk₁)
  · refine mem_intervalFarahFamilyGen_iff.mpr ⟨hFfin, i₀, fun i hi ↦ ?_⟩
    exact IsHereditary.subset_mem (preimage_mono hFA) (hall i hi)

/-- **Everywhere perfectness of $\mathrm{iFh}(\mathcal{Q})$ (`ZOO-fin.tex:537`)**: for any partition
$(V_i)_{i \in \iota}$ of $\Omega$ into finite sets, $\mathrm{iFh}(\mathcal{Q})$ is everywhere
perfect. -/
theorem isEverywherePerfect_intervalFarahFamilyGen {ι Ω : Type*} [Nonempty ι] {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] :
    IsEverywherePerfect (intervalFarahFamilyGen V 𝒬) := by
  let _ := isFHC_genFarahFamily hdisj hcov 𝒬
  let _ := isFHC_intervalFarahFamilyGen hdisj hcov 𝒬
  rw [isEverywherePerfect_iff]
  intro H hH F hF hFH
  rw [intervalFarahFamilyGen_eq_union hdisj hfin 𝒬] at hF
  rcases hF with ⟨F₀, hF₀, i₀, E₀, hE₀V, rfl⟩
  have hH_inf : H.Infinite := mem_infiniteSubsets_iff.mp hH
  have hH'_inf : (H \ V i₀).Infinite := fun hfin_diff ↦
    hH_inf ((hfin_diff.union (hfin i₀)).subset fun x hx ↦ by
      by_cases hV : x ∈ V i₀
      · exact Or.inr hV
      · exact Or.inl ⟨hx, hV⟩)
  have hF₀'_mem : F₀ \ V i₀ ∈ genFarahFamily V 𝒬 := IsHereditary.subset_mem sdiff_subset hF₀
  have hF₀'_sub : F₀ \ V i₀ ⊆ H \ V i₀ := sdiff_subset_sdiff_left (subset_union_left.trans hFH)
  obtain ⟨A₀, ⟨hA₀_cl, hA₀_inf⟩, hF₀'_A₀, hA₀_H'⟩ :=
    (isEverywherePerfect_iff (genFarahFamily V 𝒬)).mp
      (isEverywherePerfect_genFarahFamily hdisj hcov hfin 𝒬)
      (H \ V i₀) (mem_infiniteSubsets_iff.mpr hH'_inf) (F₀ \ V i₀) hF₀'_mem hF₀'_sub
  let K : Set Ω := (F₀ ∪ E₀) ∩ V i₀
  refine ⟨A₀ ∪ K, ⟨?_, ?_⟩, ?_, union_subset (hA₀_H'.trans sdiff_subset)
    (inter_subset_left.trans hFH)⟩
  · rw [cantorClosure_intervalFarahFamilyGen hdisj hcov hfin 𝒬]
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have heq : (Subtype.val ⁻¹' (A₀ ∪ K) : Set (V i)) = Subtype.val ⁻¹' A₀ := by
      ext z
      simp only [mem_preimage, mem_union, or_iff_left_iff_imp]
      exact fun hzK ↦ (disjoint_left.mp (hdisj hi) z.2 hzK.2).elim
    rw [heq]
    rw [cantorClosure_genFarahFamily hdisj hcov hfin 𝒬] at hA₀_cl
    exact hA₀_cl i
  · exact mem_infiniteSubsets_iff.mpr ((mem_infiniteSubsets_iff.mp hA₀_inf).mono subset_union_left)
  · intro x hx
    by_cases hxV : x ∈ V i₀
    · exact Or.inr ⟨hx, hxV⟩
    · rcases hx with hxF₀ | hxE₀
      · exact Or.inl (hF₀'_A₀ ⟨hxF₀, hxV⟩)
      · exact (hxV (hE₀V hxE₀)).elim

/-- Norm bound $\|f\|_{\mathrm{iFh}(\mathcal{Q})} \le \|f\|_{\mathrm{Fh}(\mathcal{Q})} +
\sup_i \sum_{z \in V_i} |f(z)|$ (`ZOO-fin.tex:543, 573`). -/
theorem combENorm_intervalFarahFamilyGen_le {ι Ω : Type*} [Nonempty ι] {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ) (hfin : ∀ i, (V i).Finite)
    (𝒬 : ∀ i, Set (Set (V i))) [∀ i, IsFHC (𝒬 i)] (f : Ω → ℝ) :
    combENorm (intervalFarahFamilyGen V 𝒬) f ≤
      combENorm (genFarahFamily V 𝒬) f +
        ⨆ i : ι, ENNReal.ofReal (∑ x ∈ (hfin i).toFinset, |f x|) := by
  classical
  let _ := isFHC_genFarahFamily hdisj hcov 𝒬
  let _ := isFHC_intervalFarahFamilyGen hdisj hcov 𝒬
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
  refine iSup₂_le fun G hG ↦ ?_
  have hG' : (G : Set Ω) ∈ intervalFarahFamilyGen V 𝒬 := hG
  rw [intervalFarahFamilyGen_eq_union hdisj hfin 𝒬] at hG'
  rcases hG' with ⟨F, hF, i₀, E, hEV, hGEq⟩
  let Ff : Finset Ω := (mem_genFarahFamily_iff.mp hF).1.toFinset
  let Ef : Finset Ω := (hfin i₀).toFinset
  have hsub : G ⊆ Ff ∪ Ef := fun x hx ↦ by
    have hx' : x ∈ F ∪ E := hGEq ▸ hx
    rcases hx' with hxF | hxE
    · exact Finset.mem_union_left _ (((mem_genFarahFamily_iff.mp hF).1).mem_toFinset.mpr hxF)
    · exact Finset.mem_union_right _ ((hfin i₀).mem_toFinset.mpr (hEV hxE))
  have hsum_le : ∑ x ∈ G, |f x| ≤ (∑ x ∈ Ff, |f x|) + ∑ x ∈ Ef, |f x| := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ abs_nonneg (f x)
    have h2 := Finset.sum_union_inter (s₁ := Ff) (s₂ := Ef) (f := fun x ↦ |f x|)
    have h3 : 0 ≤ ∑ x ∈ Ff ∩ Ef, |f x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hFf_mem : (Ff : Set Ω) ∈ genFarahFamily V 𝒬 := by simpa [Ff] using hF
  calc ENNReal.ofReal (∑ x ∈ G, |f x|)
      ≤ ENNReal.ofReal ((∑ x ∈ Ff, |f x|) + ∑ x ∈ Ef, |f x|) := ENNReal.ofReal_le_ofReal hsum_le
    _ = ENNReal.ofReal (∑ x ∈ Ff, |f x|) + ENNReal.ofReal (∑ x ∈ Ef, |f x|) :=
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ ≤ combENorm (genFarahFamily V 𝒬) f +
          ⨆ i : ι, ENNReal.ofReal (∑ x ∈ (hfin i).toFinset, |f x|) := by
        gcongr
        · rw [combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ IsFHC.finite hA)]
          exact le_iSup₂_of_le Ff hFf_mem le_rfl
        · exact le_iSup (fun i : ι ↦ ENNReal.ofReal (∑ x ∈ (hfin i).toFinset, |f x|)) i₀

end GenIntervalFarah

/-! ### 2. Example 4.8: $\mathrm{Fh}$ with intervals -/

section SpoiledFarah

/-- **Example 4.8 — $\mathrm{Fh}$ with intervals (`\label{exa-spoiled-farah}`,
`ZOO-fin.tex:540–541`)**: $\mathrm{iFh}$ on $\mathbb{N}_+$ with dyadic blocks
$I_n = [2^{n-1}, 2^n)$. -/
def intervalFarahFamily : Set (Set ℕ+) :=
  intervalFarahFamilyGen dyadicBlock farahBlockFamily

theorem intervalFarahFamily_def :
    intervalFarahFamily = intervalFarahFamilyGen dyadicBlock farahBlockFamily := by rfl

/-- Exact match to `ZOO-fin.tex:541`:
$\mathrm{iFh} = \{F \cup E : F \in \mathrm{Fh} \text{ and } E \subseteq I_n \text{ for some } n\}$.
-/
theorem intervalFarahFamily_eq_union :
    intervalFarahFamily =
      {G : Set ℕ+ | ∃ F ∈ farahFamily, ∃ n : ℕ+, ∃ E ⊆ dyadicBlock n, G = F ∪ E} := by
  rw [intervalFarahFamily_def, farahFamily_def]
  exact intervalFarahFamilyGen_eq_union dyadicBlock_pairwiseDisjoint
    (fun n ↦ coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet) farahBlockFamily

instance instIsFHCIntervalFarahFamily : IsFHC intervalFarahFamily := by
  rw [intervalFarahFamily_def]
  exact isFHC_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock
    farahBlockFamily

/-- $\mathrm{iFh}$ on $\mathbb{N}_+$ is everywhere perfect (`ZOO-fin.tex:537`). -/
theorem isEverywherePerfect_intervalFarahFamily : IsEverywherePerfect intervalFarahFamily := by
  rw [intervalFarahFamily_def]
  exact isEverywherePerfect_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint iUnion_dyadicBlock
    (fun n ↦ coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet) farahBlockFamily

/-- $0$-indexed presentation of $\mathrm{iFh}$ on $\mathbb{N}$ via `Equiv.pnatEquivNat.symm`. -/
def intervalFarahFamilyNat : Set (Set ℕ) :=
  reindexFamily Equiv.pnatEquivNat.symm intervalFarahFamily

theorem intervalFarahFamilyNat_def :
    intervalFarahFamilyNat = reindexFamily Equiv.pnatEquivNat.symm intervalFarahFamily := by rfl

instance instIsFHCIntervalFarahFamilyNat : IsFHC intervalFarahFamilyNat := by
  rw [intervalFarahFamilyNat_def]
  infer_instance

/-- Explicit realization of `intervalFarahFamilyNat` as `intervalFarahFamilyGen` on $\mathbb{N}$. -/
private theorem intervalFarahFamilyNat_eq_gen :
    intervalFarahFamilyNat =
      intervalFarahFamilyGen
        (fun n : ℕ+ ↦ Equiv.pnatEquivNat '' dyadicBlock n)
        (fun n : ℕ+ ↦
          atMostSubsets (Equiv.pnatEquivNat '' dyadicBlock n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))) := by
  let e := Equiv.pnatEquivNat
  ext F
  rw [intervalFarahFamilyNat_def, mem_reindexFamily_iff, intervalFarahFamily_def,
    mem_intervalFarahFamilyGen_iff, mem_intervalFarahFamilyGen_iff]
  have hfin_iff : (e.symm '' F).Finite ↔ F.Finite := finite_image_iff e.symm.injective.injOn
  rw [hfin_iff]
  refine and_congr_right fun hFfin ↦ exists_congr fun n₀ ↦ forall_congr' fun n ↦
    imp_congr_right fun _ ↦ ?_
  rw [farahBlockFamily_def, mem_atMostSubsets_iff, mem_atMostSubsets_iff]
  have hf₁ : (Subtype.val ⁻¹' (e.symm '' F) : Set (dyadicBlock n)).Finite :=
    ((hFfin.image e.symm).preimage Subtype.val_injective.injOn)
  have hf₂ : (Subtype.val ⁻¹' F : Set (e '' dyadicBlock n)).Finite :=
    hFfin.preimage Subtype.val_injective.injOn
  have hcard₁ : (Subtype.val ⁻¹' (e.symm '' F) : Set (dyadicBlock n)).ncard =
      ((e.symm '' F) ∩ dyadicBlock n).ncard := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' (e.symm '' F) : Set (dyadicBlock n)) =
        (e.symm '' F) ∩ dyadicBlock n := by ext x; simp [and_comm]
    rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
  have hcard₂ : (Subtype.val ⁻¹' F : Set (e '' dyadicBlock n)).ncard =
      (F ∩ (e '' dyadicBlock n)).ncard := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' F : Set (e '' dyadicBlock n)) =
        F ∩ (e '' dyadicBlock n) := by ext x; simp [and_comm]
    rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
  have himg_inter : e '' ((e.symm '' F) ∩ dyadicBlock n) = F ∩ (e '' dyadicBlock n) := by
    ext k
    simp only [mem_image, mem_inter_iff]
    refine ⟨fun ⟨p, ⟨⟨m, hmF, hmp⟩, hp_blk⟩, hpk⟩ ↦ ?_,
      fun ⟨hkF, p, hp_blk, hpk⟩ ↦ ⟨p, ⟨⟨k, hkF, by simp [← hpk]⟩, hp_blk⟩, hpk⟩⟩
    have hmk : m = k := by rw [← hpk, ← hmp, e.apply_symm_apply]
    exact ⟨hmk ▸ hmF, p, hp_blk, hpk⟩
  have hncard_eq : ((e.symm '' F) ∩ dyadicBlock n).ncard = (F ∩ (e '' dyadicBlock n)).ncard := by
    rw [← himg_inter, ncard_image_of_injective _ e.injective]
  rw [hcard₁, hcard₂, hncard_eq]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨hf₂, hle⟩, fun ⟨_, hle⟩ ↦ ⟨hf₁, hle⟩⟩

/-- `intervalFarahFamilyNat` is everywhere perfect (`ZOO-fin.tex:537`). -/
theorem isEverywherePerfect_intervalFarahFamilyNat :
    IsEverywherePerfect intervalFarahFamilyNat := by
  let e := Equiv.pnatEquivNat
  have hdisj : Pairwise (Disjoint on fun n : ℕ+ ↦ e '' dyadicBlock n) := fun _ _ hne ↦
    disjoint_image_of_injective e.injective (dyadicBlock_pairwiseDisjoint hne)
  have hcov : (⋃ n : ℕ+, e '' dyadicBlock n) = univ := by
    rw [← image_iUnion, iUnion_dyadicBlock, image_univ]; exact e.surjective.range_eq
  have hfin (n : ℕ+) : (e '' dyadicBlock n).Finite :=
    (coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).image e
  let _ (n : ℕ+) : IsFHC
      (atMostSubsets (e '' dyadicBlock n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))) :=
    isFHC_atMostSubsets (one_le_dyadic_farah_quota n)
  rw [intervalFarahFamilyNat_eq_gen]
  exact isEverywherePerfect_intervalFarahFamilyGen hdisj hcov hfin _

/-- Key slice density bound for any $A \in \overline{\mathrm{iFh}}$: there is at most one block
$n_0 \in \mathbb{N}_+$ outside which $|A \cap I_n| / |I_n| \le 1 / n$. -/
private theorem exists_exceptional_block_density_le {A : Set ℕ}
    (hA : A ∈ cantorClosure intervalFarahFamilyNat) :
    ∃ n₀ : ℕ+, ∀ n : ℕ+, n ≠ n₀ →
      ((A ∩ (Equiv.pnatEquivNat '' dyadicBlock n)).ncard : ℝ) /
        ((Equiv.pnatEquivNat '' dyadicBlock n).ncard : ℝ) ≤ 1 / (n : ℝ) := by
  let e := Equiv.pnatEquivNat
  have hdisj : Pairwise (Disjoint on fun n : ℕ+ ↦ e '' dyadicBlock n) := fun _ _ hne ↦
    disjoint_image_of_injective e.injective (dyadicBlock_pairwiseDisjoint hne)
  have hcov : (⋃ n : ℕ+, e '' dyadicBlock n) = univ := by
    rw [← image_iUnion, iUnion_dyadicBlock, image_univ]; exact e.surjective.range_eq
  have hfin (n : ℕ+) : (e '' dyadicBlock n).Finite :=
    (coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).image e
  let _ (n : ℕ+) : IsFHC
      (atMostSubsets (e '' dyadicBlock n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))) :=
    isFHC_atMostSubsets (one_le_dyadic_farah_quota n)
  rw [intervalFarahFamilyNat_eq_gen,
    cantorClosure_intervalFarahFamilyGen hdisj hcov hfin] at hA
  rcases hA with ⟨n₀, hall⟩
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hmem := mem_atMostSubsets_iff.mp (hall n hn)
  have hcard_inter : (A ∩ (e '' dyadicBlock n)).ncard =
      (Subtype.val ⁻¹' A : Set (e '' dyadicBlock n)).ncard := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set (e '' dyadicBlock n)) =
        A ∩ (e '' dyadicBlock n) := by ext x; simp [and_comm]
    rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
  have hcard_blk : (e '' dyadicBlock n).ncard = 2 ^ ((n : ℕ) - 1) := by
    rw [ncard_image_of_injective _ e.injective, ncard_dyadicBlock]
  rw [hcard_inter, hcard_blk, Nat.cast_pow, Nat.cast_ofNat]
  have hle_nat : ((Subtype.val ⁻¹' A : Set (e '' dyadicBlock n)).ncard : ℝ) ≤
      ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) := by
    have hmul : (Subtype.val ⁻¹' A : Set (e '' dyadicBlock n)).ncard * (n : ℕ) ≤
        2 ^ ((n : ℕ) - 1) := (Nat.le_div_iff_mul_le n.pos).mp hmem.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    rw [le_div_iff₀ hn_pos]
    exact_mod_cast hmul
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℕ) - 1) := by positivity
  rw [div_le_iff₀ hpow_pos]
  calc ((Subtype.val ⁻¹' A : Set (e '' dyadicBlock n)).ncard : ℝ)
      ≤ ((2 : ℝ) ^ ((n : ℕ) - 1)) / (n : ℝ) := hle_nat
    _ = 1 / (n : ℝ) * (2 : ℝ) ^ ((n : ℕ) - 1) := by ring

/-- **Example 4.8 (`\label{exa-spoiled-farah}`, `ZOO-fin.tex:542`)**: $\mathrm{iFh}$ does **not**
satisfy $(U_S)$. -/
theorem not_hasUniformSchur_intervalFarahFamilyNat :
    ¬ HasUniformSchur intervalFarahFamilyNat := by
  intro hUS
  let e := Equiv.pnatEquivNat
  let F : ℕ → Set ℕ := fun m ↦ e '' dyadicBlock m.succPNat
  have hF_disj : Pairwise (Disjoint on F) := fun a b hab ↦
    disjoint_image_of_injective e.injective
      (dyadicBlock_pairwiseDisjoint (fun h ↦ hab (Nat.succPNat_injective h)))
  have hF_mem (m : ℕ) : F m ∈ intervalFarahFamilyNat ∧ F m ≠ ∅ := by
    refine ⟨?_, ?_⟩
    · rw [intervalFarahFamilyNat_def, mem_reindexFamily_iff]
      have himg : e.symm '' (e '' dyadicBlock m.succPNat) = dyadicBlock m.succPNat := by
        ext p; simp
      rw [himg, intervalFarahFamily_def]
      exact block_subset_mem_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint
        (fun n ↦ coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet)
        farahBlockFamily m.succPNat Subset.rfl
    · let p₀ : ℕ+ := ⟨2 ^ m, by positivity⟩
      have hp : e p₀ ∈ F m := by
        refine ⟨p₀, ?_, rfl⟩
        rw [mem_dyadicBlock_iff]
        change 2 ^ ((m + 1) - 1) ≤ 2 ^ m ∧ 2 ^ m < 2 ^ (m + 1)
        exact ⟨le_rfl, Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)⟩
      exact nonempty_iff_ne_empty.mp ⟨_, hp⟩
  obtain ⟨A, hAcl, δ, hδ, hfreq⟩ :=
    (hasUniformSchur_iff_frequently intervalFarahFamilyNat).mp hUS F hF_disj hF_mem
  obtain ⟨n₀, hn₀⟩ := exists_exceptional_block_density_le hAcl
  let M : ℕ := max (n₀ : ℕ) (⌈1 / δ⌉₊ + 1)
  obtain ⟨m, hmM, hge⟩ := (Filter.frequently_atTop.mp hfreq) M
  have hm_ne : m.succPNat ≠ n₀ := by
    intro heq
    have : m + 1 = (n₀ : ℕ) := congrArg (fun p : ℕ+ ↦ (p : ℕ)) heq
    have : (n₀ : ℕ) ≤ m := (le_max_left _ _).trans hmM
    omega
  have hle := hn₀ m.succPNat hm_ne
  have hlt : 1 / ((m.succPNat : ℕ) : ℝ) < δ := by
    have hm_gt : 1 / δ < ((m + 1 : ℕ) : ℝ) := by
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hM : ⌈1 / δ⌉₊ + 1 ≤ m := (le_max_right _ _).trans hmM
      have hM_cast : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM
      push_cast at hM_cast ⊢
      linarith
    rw [div_lt_iff₀ hδ] at hm_gt
    have hcoe : ((m.succPNat : ℕ+) : ℕ) = m + 1 := rfl
    rw [hcoe, div_lt_iff₀ (by positivity), mul_comm]
    exact hm_gt
  linarith

/-- **Source note counterexample (`ZOO-fin.tex:542`)**: contrary to the prose remark in Example 4.8,
$\mathrm{iFh}$ does **not** satisfy $(U_{\neg c_0})$! Along the thinned dyadic blocks
$F_r = I_{2^{r+1}}$ ($r \ge 0$), every $A \in \overline{\mathrm{iFh}}$ satisfies
$\sum_{r=0}^\infty |A \cap F_r| / |F_r| \le 2 < \infty$. -/
theorem not_hasUniformNoC0_intervalFarahFamilyNat :
    ¬ HasUniformNoC0 intervalFarahFamilyNat := by
  rw [hasUniformNoC0_def]
  intro hU
  let e := Equiv.pnatEquivNat
  let idx (r : ℕ) : ℕ+ := ⟨2 ^ (r + 1), by positivity⟩
  have hidx_inj : Injective idx := fun r₁ r₂ h ↦ by
    have hpow : 2 ^ (r₁ + 1) = 2 ^ (r₂ + 1) := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h
    have hinj := Nat.pow_right_injective (a := 2) (by omega) hpow
    omega
  let F : ℕ → Set ℕ := fun r ↦ e '' dyadicBlock (idx r)
  have hF_disj : Pairwise (Disjoint on F) := fun r₁ r₂ hne ↦
    disjoint_image_of_injective e.injective (dyadicBlock_pairwiseDisjoint (hidx_inj.ne hne))
  have hF_mem (r : ℕ) : F r ∈ intervalFarahFamilyNat ∧ F r ≠ ∅ := by
    refine ⟨?_, ?_⟩
    · rw [intervalFarahFamilyNat_def, mem_reindexFamily_iff]
      have himg : e.symm '' (e '' dyadicBlock (idx r)) = dyadicBlock (idx r) := by ext p; simp
      rw [himg, intervalFarahFamily_def]
      exact block_subset_mem_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint
        (fun n ↦ coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet)
        farahBlockFamily (idx r) Subset.rfl
    · let p₀ : ℕ+ := ⟨2 ^ ((idx r : ℕ) - 1), by positivity⟩
      have hp : e p₀ ∈ F r := by
        refine ⟨p₀, ?_, rfl⟩
        rw [mem_dyadicBlock_iff]
        have hlt : 2 ^ ((idx r : ℕ) - 1) < 2 ^ (idx r : ℕ) :=
          Nat.pow_lt_pow_right (by omega) (Nat.sub_lt (idx r).pos zero_lt_one)
        exact ⟨le_rfl, hlt⟩
      exact nonempty_iff_ne_empty.mp ⟨_, hp⟩
  have htop := hU F hF_disj hF_mem
  have hle_two :
      (⨆ A ∈ cantorClosure intervalFarahFamilyNat,
        ∑' r : ℕ, ENNReal.ofReal (((A ∩ F r).ncard : ℝ) / ((F r).ncard : ℝ))) ≤
          ENNReal.ofReal 2 := by
    refine iSup₂_le fun A hAcl ↦ ?_
    obtain ⟨n₀, hn₀⟩ := exists_exceptional_block_density_le hAcl
    let g : ℕ → ℝ := fun r ↦
      (if idx r = n₀ then (1 : ℝ) else 0) + (1 / 2 : ℝ) ^ (r + 1)
    have hg_nonneg (r : ℕ) : 0 ≤ g r := by
      dsimp [g]; split_ifs <;> positivity
    have hterm_le (r : ℕ) :
        ((A ∩ F r).ncard : ℝ) / ((F r).ncard : ℝ) ≤ g r := by
      by_cases hr : idx r = n₀
      · have hfinF : (F r).Finite :=
          ((coe_dyadicBlockFinset (idx r) ▸ (dyadicBlockFinset (idx r)).finite_toSet).image e)
        have hle1 : ((A ∩ F r).ncard : ℝ) / ((F r).ncard : ℝ) ≤ 1 := by
          refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
          exact_mod_cast ncard_le_ncard inter_subset_right hfinF
        have hg_eq : g r = 1 + (1 / 2 : ℝ) ^ (r + 1) := by simp [g, hr]
        rw [hg_eq]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (r + 1)]
      · have h1 := hn₀ (idx r) hr
        have heq_pow : 1 / ((idx r : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (r + 1) := by
          change 1 / ((2 ^ (r + 1) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (r + 1)
          push_cast
          rw [one_div_pow, one_div]
        have hg_eq : g r = (1 / 2 : ℝ) ^ (r + 1) := by simp [g, hr]
        rw [hg_eq, ← heq_pow]
        exact h1
    have hsum_ite : Summable (fun r : ℕ ↦ if idx r = n₀ then (1 : ℝ) else 0) := by
      classical
      by_cases hex : ∃ r₀, idx r₀ = n₀
      · obtain ⟨r₀, hr₀⟩ := hex
        exact summable_of_ne_finset_zero (s := {r₀}) fun r hr ↦ by
          have hne : idx r ≠ n₀ := fun h ↦
            hr (Finset.mem_singleton.mpr (hidx_inj (h.trans hr₀.symm)))
          simp [hne]
      · push Not at hex
        simp [hex]
    have hsum_geom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) :=
      (summable_geometric_two.mul_left (1 / 2)).congr fun r ↦ by ring
    have hg_summ : Summable g := hsum_ite.add hsum_geom
    have htsum_ite_le : (∑' r : ℕ, if idx r = n₀ then (1 : ℝ) else 0) ≤ 1 := by
      classical
      by_cases hex : ∃ r₀, idx r₀ = n₀
      · obtain ⟨r₀, hr₀⟩ := hex
        rw [tsum_eq_single r₀]
        · simp [hr₀]
        · intro r hr
          have hne : idx r ≠ n₀ := fun h ↦ hr (hidx_inj (h.trans hr₀.symm))
          simp [hne]
      · push Not at hex
        simp [hex]
    have htsum_geom : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
      have h1 : (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) = fun r ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        ext r; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]
      norm_num
    calc ∑' r : ℕ, ENNReal.ofReal (((A ∩ F r).ncard : ℝ) / ((F r).ncard : ℝ))
        ≤ ∑' r : ℕ, ENNReal.ofReal (g r) :=
          tsum_le_tsum fun r ↦ ENNReal.ofReal_le_ofReal (hterm_le r)
      _ = ENNReal.ofReal (∑' r : ℕ, g r) := (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summ).symm
      _ = ENNReal.ofReal ((∑' r : ℕ, if idx r = n₀ then (1 : ℝ) else 0) +
            ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) := by
          rw [hsum_ite.tsum_add hsum_geom]
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
  rw [htop] at hle_two
  exact (ENNReal.ofReal_ne_top (r := 2)) (top_unique hle_two)

/-- **Sharp Repair 1 for Example 4.8 (`ZOO-fin.tex:542`)**: along the *unthinned* sequence of all
dyadic blocks $I_{m+1}$ ($m \ge 0$), the supremum-series
$\sup_{A \in \overline{\mathrm{iFh}}} \sum_{m=0}^\infty |A \cap I_{m+1}| / |I_{m+1}|$ **does**
diverge to $\infty$ (since $\lfloor 2^m / (m + 1) \rfloor / 2^m \ge \frac{1}{2(m+1)}$ for $m \ge 1$
and the harmonic series diverges). -/
theorem iSup_tsum_dyadicBlocks_intervalFarahFamilyNat_eq_top :
    (⨆ A ∈ cantorClosure intervalFarahFamilyNat,
      ∑' m : ℕ,
        ENNReal.ofReal
          (((A ∩ (Equiv.pnatEquivNat '' dyadicBlock m.succPNat)).ncard : ℝ) /
            ((Equiv.pnatEquivNat '' dyadicBlock m.succPNat).ncard : ℝ))) = ⊤ := by
  classical
  let e := Equiv.pnatEquivNat
  let V : ℕ+ → Set ℕ := fun n ↦ e '' dyadicBlock n
  have hdisj : Pairwise (Disjoint on V) := fun _ _ hne ↦
    disjoint_image_of_injective e.injective (dyadicBlock_pairwiseDisjoint hne)
  have hcov : (⋃ n : ℕ+, V n) = univ := by
    rw [← image_iUnion, iUnion_dyadicBlock, image_univ]; exact e.surjective.range_eq
  have hfin (n : ℕ+) : (V n).Finite :=
    (coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).image e
  let _ (n : ℕ+) : IsFHC (atMostSubsets (V n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))) :=
    isFHC_atMostSubsets (one_le_dyadic_farah_quota n)
  have hex_slice (n : ℕ+) :
      ∃ Sn : Set ℕ, Sn ⊆ V n ∧ Sn.ncard = 2 ^ ((n : ℕ) - 1) / (n : ℕ) := by
    have hle : 2 ^ ((n : ℕ) - 1) / (n : ℕ) ≤ (hfin n).toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ (hfin n),
        ncard_image_of_injective _ e.injective, ncard_dyadicBlock]
      exact Nat.div_le_self _ _
    obtain ⟨Fn, hFn_sub, hFn_card⟩ := (hfin n).toFinset.exists_subset_card_eq hle
    exact ⟨Fn, fun x hx ↦ (hfin n).mem_toFinset.mp (hFn_sub hx),
      by rw [Set.ncard_coe_finset, hFn_card]⟩
  choose Sn hSn_sub hSn_card using hex_slice
  let A : Set ℕ := ⋃ n : ℕ+, Sn n
  have hA_cl : A ∈ cantorClosure intervalFarahFamilyNat := by
    rw [intervalFarahFamilyNat_eq_gen, cantorClosure_intervalFarahFamilyGen hdisj hcov hfin]
    refine ⟨1, fun n _ ↦ ?_⟩
    have _ : Finite (V n) := (hfin n).to_subtype
    refine mem_atMostSubsets_iff.mpr ⟨Set.toFinite _, ?_⟩
    have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set (V n)) = Sn n := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hxSn ↦ ⟨⟨x, hSn_sub n hxSn⟩, ?_, rfl⟩⟩
      · rcases mem_iUnion.mp hz with ⟨m, hzm⟩
        have hmn : m = n := by
          by_contra hne
          exact disjoint_left.mp (hdisj hne) (hSn_sub m hzm) z.2
        exact hzx ▸ hmn ▸ hzm
      · exact mem_iUnion.mpr ⟨n, hxSn⟩
    have hcard : (Subtype.val ⁻¹' A : Set (V n)).ncard = (Sn n).ncard := by
      rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
    rw [hcard, hSn_card n]
  have hterm_ge (m : ℕ) :
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) ≤
        ENNReal.ofReal (((A ∩ V m.succPNat).ncard : ℝ) / ((V m.succPNat).ncard : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hinter : A ∩ V m.succPNat = Sn m.succPNat := by
      ext x
      simp only [A, mem_inter_iff, mem_iUnion]
      refine ⟨fun ⟨⟨n, hxn⟩, hxV⟩ ↦ ?_, fun hx ↦ ⟨⟨m.succPNat, hx⟩, hSn_sub _ hx⟩⟩
      have hnm : n = m.succPNat := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) (hSn_sub n hxn) hxV
      exact hnm ▸ hxn
    have hcoe : ((m.succPNat : ℕ+) : ℕ) = m + 1 := rfl
    rw [hinter, hSn_card m.succPNat]
    have hVcard : (V m.succPNat).ncard = 2 ^ m := by
      rw [ncard_image_of_injective _ e.injective, ncard_dyadicBlock, hcoe, Nat.add_sub_cancel]
    rw [hVcard, hcoe, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
    have hq_ge : 2 ^ m ≤ 2 * ((2 ^ m / (m + 1)) * (m + 1)) := by
      have hqpos : 1 ≤ 2 ^ m / (m + 1) := one_le_dyadic_farah_quota m.succPNat
      have hmod := Nat.div_add_mod (2 ^ m) (m + 1)
      have hlt_mod : 2 ^ m % (m + 1) < m + 1 := Nat.mod_lt _ (by positivity)
      nlinarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlhs : (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by ring
    rw [hlhs, div_le_div_iff₀ (by positivity) hpow_pos]
    have hcast : ((2 ^ m : ℕ) : ℝ) ≤
        2 * (((2 ^ m / (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by exact_mod_cast hq_ge
    push_cast at hcast ⊢
    linarith
  have hdiv : ¬ Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by
    intro hs
    have hs' : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) := by
      simpa [one_div] using hs.mul_left 2
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs')
  have htsum_top :
      (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)))) = ⊤ := by
    by_contra hne_top
    refine hdiv ((ENNReal.summable_toReal hne_top).congr fun m ↦ ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := htsum_top.symm
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (((A ∩ V m.succPNat).ncard : ℝ) / ((V m.succPNat).ncard : ℝ)) :=
        tsum_le_tsum hterm_ge
    _ ≤ ⨆ B ∈ cantorClosure intervalFarahFamilyNat,
          ∑' m : ℕ, ENNReal.ofReal (((B ∩ V m.succPNat).ncard : ℝ) / ((V m.succPNat).ncard : ℝ)) :=
        le_iSup₂ (f := fun (B : Set ℕ) _ ↦
          ∑' m : ℕ, ENNReal.ofReal (((B ∩ V m.succPNat).ncard : ℝ) / ((V m.succPNat).ncard : ℝ)))
          A hA_cl

/-- **Example 4.8 (`\label{exa-spoiled-farah}`, `ZOO-fin.tex:542–544`)**: $X_{\mathrm{iFh}}$ (on
$\mathbb{N}$) contains an isomorphic copy of $c_0$, witnessed by the normalized block sequence
$x_r = 2^{-2^{r+1}} \chi_{I_{2^{r+1}+1}}$ whose formal sum satisfies
$\|\sum_r x_r\|_{\mathrm{iFh}} \le 2 < \infty$. -/
theorem containsCopy_zeroAtInfty_intervalFarahFamilyNat :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace intervalFarahFamilyNat) := by
  classical
  let e := Equiv.pnatEquivNat
  -- Under `e : ℕ+ ≃ ℕ` (`e p = p - 1`), `dyadicBlock ⟨2^(r+1)+1, _⟩` maps to
  -- `[2^(2^(r+1)) - 1, 2^(2^(r+1)+1) - 1)`.
  let blkIdx (r : ℕ) : ℕ+ := ⟨2 ^ (r + 1) + 1, by positivity⟩
  let m (r : ℕ) : ℕ := 2 ^ (2 ^ (r + 1)) - 1
  have hm_lt (r : ℕ) : m r < m (r + 1) := by
    have hexp : 2 ^ (r + 1) < 2 ^ (r + 1 + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow : 2 ^ (2 ^ (r + 1)) < 2 ^ (2 ^ (r + 1 + 1)) :=
      Nat.pow_lt_pow_right (by omega) hexp
    have hpos : 1 ≤ 2 ^ (2 ^ (r + 1)) := Nat.one_le_pow _ _ (by omega)
    dsimp [m]
    omega
  let supp (r : ℕ) : Finset ℕ :=
    Finset.Ico (2 ^ (2 ^ (r + 1)) - 1) (2 ^ (2 ^ (r + 1) + 1) - 1)
  have hsupp_sub (r : ℕ) : supp r ⊆ Finset.Ico (m r) (m (r + 1)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    have hexp_le : 2 ^ (r + 1) + 1 ≤ 2 ^ (r + 1 + 1) := by
      have hpos : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ]
      omega
    have hpow_le : 2 ^ (2 ^ (r + 1) + 1) ≤ 2 ^ (2 ^ (r + 1 + 1)) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    exact ⟨hk.1, lt_of_lt_of_le hk.2 (Nat.sub_le_sub_right hpow_le 1)⟩
  have hsupp_eq_blk (r : ℕ) : (supp r : Set ℕ) = e '' dyadicBlock (blkIdx r) := by
    ext k
    simp only [supp, Finset.mem_coe, Finset.mem_Ico, mem_image]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩,
      fun ⟨p, hp, hpk⟩ ↦ ?_⟩
    · rw [mem_dyadicBlock_iff]
      change 2 ^ ((2 ^ (r + 1) + 1) - 1) ≤ k + 1 ∧ k + 1 < 2 ^ (2 ^ (r + 1) + 1)
      have hp1 : 1 ≤ 2 ^ (2 ^ (r + 1)) := Nat.one_le_pow _ _ (by omega)
      have hp2 : 1 ≤ 2 ^ (2 ^ (r + 1) + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_sub_cancel]
      omega
    · subst hpk
      rw [mem_dyadicBlock_iff] at hp
      change 2 ^ ((2 ^ (r + 1) + 1) - 1) ≤ (p : ℕ) ∧ (p : ℕ) < 2 ^ (2 ^ (r + 1) + 1) at hp
      rw [Nat.add_sub_cancel] at hp
      have hp_val : e p = (p : ℕ) - 1 := rfl
      rw [hp_val]
      have hp_pos := p.pos
      omega
  have hsupp_card (r : ℕ) : (supp r).card = 2 ^ (2 ^ (r + 1)) := by
    rw [← Set.ncard_coe_finset, hsupp_eq_blk r, ncard_image_of_injective _ e.injective,
      ncard_dyadicBlock]
    simp [blkIdx]
  have hsupp_mem (r : ℕ) : (supp r : Set ℕ) ∈ intervalFarahFamilyNat := by
    rw [hsupp_eq_blk r, intervalFarahFamilyNat_def, mem_reindexFamily_iff]
    have himg : e.symm '' (e '' dyadicBlock (blkIdx r)) = dyadicBlock (blkIdx r) := by ext p; simp
    rw [himg, intervalFarahFamily_def]
    exact block_subset_mem_intervalFarahFamilyGen dyadicBlock_pairwiseDisjoint
      (fun n ↦ coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet)
      farahBlockFamily (blkIdx r) Subset.rfl
  let rawX (r : ℕ) (k : ℕ) : ℝ :=
    if k ∈ supp r then ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ else 0
  have hraw_exh (r : ℕ) : IsExhMem intervalFarahFamilyNat (rawX r) :=
    isExhMem_of_finSupp intervalFarahFamilyNat (supp r) (rawX r) fun k hk ↦ by simp [rawX, hk]
  let x (r : ℕ) : CombSpace intervalFarahFamilyNat := ⟨rawX r, hraw_exh r⟩
  have hx_norm (r : ℕ) : ‖x r‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [CombSpace.norm_le_iff zero_le_one,
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      refine iSup₂_le fun F _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hle_sum : ∑ k ∈ F, |rawX r k| ≤ ∑ k ∈ supp r, |rawX r k| := by
        have hFS : F = (F \ supp r) ∪ (F ∩ supp r) := (Finset.sdiff_union_inter F (supp r)).symm
        conv_lhs => rw [hFS]
        rw [Finset.sum_union (Finset.disjoint_sdiff_inter F (supp r))]
        have h0 : ∑ k ∈ F \ supp r, |rawX r k| = 0 := Finset.sum_eq_zero fun k hk ↦ by
          simp [rawX, (Finset.mem_sdiff.mp hk).2]
        have h1 : ∑ k ∈ F ∩ supp r, |rawX r k| ≤ ∑ k ∈ supp r, |rawX r k| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ abs_nonneg _
        linarith
      have hsum1 : ∑ k ∈ supp r, |rawX r k| = 1 := by
        calc ∑ k ∈ supp r, |rawX r k|
            = ∑ _k ∈ supp r, ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ :=
              Finset.sum_congr rfl fun k hk ↦ by simp [rawX, hk]
          _ = ((supp r).card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by simp
          _ = 1 := by
              rw [hsupp_card r, Nat.cast_pow, Nat.cast_ofNat]
              exact mul_inv_cancel₀ (by positivity)
      linarith
    · have hsum1 : ∑ k ∈ supp r, |(x r : ℕ → ℝ) k| = 1 := by
        calc ∑ k ∈ supp r, |rawX r k|
            = ∑ _k ∈ supp r, ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ :=
              Finset.sum_congr rfl fun k hk ↦ by simp [rawX, hk]
          _ = ((supp r).card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by simp
          _ = 1 := by
              rw [hsupp_card r, Nat.cast_pow, Nat.cast_ofNat]
              exact mul_inv_cancel₀ (by positivity)
      simpa [hsum1] using CombSpace.sum_abs_le_norm intervalFarahFamilyNat (x r) (hsupp_mem r)
  have hx_blk : IsNormBlockSeq intervalFarahFamilyNat x m := by
    rw [isNormBlockSeq_def]
    refine ⟨hm_lt, hx_norm, fun r ↦ ?_⟩
    ext k
    rw [CombSpace.coe_projCLM]
    by_cases hk : k ∈ (Finset.Ico (m r) (m (r + 1)) : Set ℕ)
    · exact coordProj_apply_of_mem hk
    · rw [coordProj_apply_of_notMem hk]
      have hnot : k ∉ supp r := fun hs ↦ hk (Finset.mem_coe.mpr (hsupp_sub r hs))
      simp [x, rawX, hnot]
  refine containsCopy_zeroAtInfty_of_isFinMem_formalBlockSum hx_blk ?_
  -- Bound `combENorm intervalFarahFamilyNat (formalBlockSum x) ≤ ENNReal.ofReal 2 < ⊤`.
  rw [isFinMem_iff]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2))
  let V : ℕ+ → Set ℕ := fun n ↦ e '' dyadicBlock n
  have hdisj : Pairwise (Disjoint on V) := fun _ _ hne ↦
    disjoint_image_of_injective e.injective (dyadicBlock_pairwiseDisjoint hne)
  have hcov : (⋃ n : ℕ+, V n) = univ := by
    rw [← image_iUnion, iUnion_dyadicBlock, image_univ]; exact e.surjective.range_eq
  have hfin (n : ℕ+) : (V n).Finite :=
    (coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet).image e
  let 𝒬 (n : ℕ+) := atMostSubsets (V n) (2 ^ ((n : ℕ) - 1) / (n : ℕ))
  let _ (n : ℕ+) : IsFHC (𝒬 n) := isFHC_atMostSubsets (one_le_dyadic_farah_quota n)
  let fbs : ℕ → ℝ := formalBlockSum x
  change combENorm intervalFarahFamilyNat fbs ≤ ENNReal.ofReal 2
  rw [intervalFarahFamilyNat_eq_gen]
  refine (combENorm_intervalFarahFamilyGen_le hdisj hcov hfin 𝒬 fbs).trans ?_
  have hblkIdx_inj : Injective blkIdx := fun r₁ r₂ h ↦ by
    have heq : 2 ^ (r₁ + 1) + 1 = 2 ^ (r₂ + 1) + 1 := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h
    have hinj := Nat.pow_right_injective (a := 2) (by omega)
      (by omega : 2 ^ (r₁ + 1) = 2 ^ (r₂ + 1))
    omega
  have hfbs_on_supp (r : ℕ) {k : ℕ} (hk : k ∈ supp r) :
      |formalBlockSum x k| = ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by
    rw [hx_blk.formalBlockSum_apply_of_mem (hsupp_sub r hk)]
    simp [x, rawX, hk]
  have hfbs_off (n : ℕ+) (hnot : ∀ r, blkIdx r ≠ n) {k : ℕ} (hk : k ∈ V n) :
      formalBlockSum x k = 0 := by
    by_cases hex : ∃ r, k ∈ Finset.Ico (m r) (m (r + 1))
    · obtain ⟨r, hkr⟩ := hex
      rw [hx_blk.formalBlockSum_apply_of_mem hkr]
      have hks : k ∉ supp r := fun hs ↦ by
        have hkVr : k ∈ V (blkIdx r) := by
          dsimp [V]; rw [← hsupp_eq_blk r]; exact Finset.mem_coe.mpr hs
        exact disjoint_left.mp (hdisj (hnot r)) hkVr hk
      simp [x, rawX, hks]
    · push Not at hex
      exact hx_blk.formalBlockSum_apply_of_notMem_iUnion hex
  -- 1. Single-block supremum ≤ 1.
  have hiSup_le :
      (⨆ n : ℕ+, ENNReal.ofReal (∑ k ∈ (hfin n).toFinset, |formalBlockSum x k|)) ≤
        ENNReal.ofReal 1 := by
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hex : ∃ r, blkIdx r = n
    · obtain ⟨r, rfl⟩ := hex
      have htf : (hfin (blkIdx r)).toFinset = supp r := by
        ext k; rw [Finite.mem_toFinset, ← Finset.mem_coe, hsupp_eq_blk r]
      rw [htf]
      refine (?_ : ∑ k ∈ supp r, |formalBlockSum x k| = 1).le
      calc ∑ k ∈ supp r, |formalBlockSum x k|
          = ∑ _k ∈ supp r, ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ :=
            Finset.sum_congr rfl fun k hk ↦ hfbs_on_supp r hk
        _ = ((supp r).card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by simp
        _ = 1 := by
            rw [hsupp_card r, Nat.cast_pow, Nat.cast_ofNat]
            exact mul_inv_cancel₀ (by positivity)
    · push Not at hex
      have h0 : ∑ k ∈ (hfin n).toFinset, |formalBlockSum x k| = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hfbs_off n hex ((hfin n).mem_toFinset.mp hk), abs_zero]
      linarith
  -- 2. `genFarahFamily` norm ≤ 1.
  have hgen_le : combENorm (genFarahFamily V 𝒬) (formalBlockSum x) ≤ ENNReal.ofReal 1 := by
    rw [combENorm_genFarahFamily hdisj hcov hfin 𝒬]
    have hslice_eq (r : ℕ) :
        combENorm (𝒬 (blkIdx r)) (fun z : V (blkIdx r) ↦ formalBlockSum x z.1) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 1)) := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
      refine iSup₂_le fun G hG ↦ ENNReal.ofReal_le_ofReal ?_
      have hGcard : G.card ≤ 2 ^ (2 ^ (r + 1)) / (2 ^ (r + 1) + 1) := by
        simpa [𝒬, blkIdx, Set.ncard_coe_finset] using (mem_atMostSubsets_iff.mp hG).2
      have hsum_G : ∑ z ∈ G, |formalBlockSum x z.1| =
          (G.card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by
        calc ∑ z ∈ G, |formalBlockSum x z.1|
            = ∑ _z ∈ G, ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := Finset.sum_congr rfl fun z _ ↦
                hfbs_on_supp r (Finset.mem_coe.mp (hsupp_eq_blk r ▸ z.2))
          _ = (G.card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ := by simp
      rw [hsum_G]
      have hnat : G.card * 2 ^ (r + 1) ≤ 2 ^ (2 ^ (r + 1)) := by
        have hm1 : G.card * (2 ^ (r + 1) + 1) ≤ 2 ^ (2 ^ (r + 1)) :=
          (Nat.le_div_iff_mul_le (by positivity)).mp hGcard
        nlinarith
      have hcast : (G.card : ℝ) * (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (2 ^ (r + 1)) := by
        exact_mod_cast hnat
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (r + 1)) := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
      rw [one_div_pow, ← inv_eq_one_div]
      rw [← mul_le_mul_iff_left₀ hp1]
      have lhs_eq : (G.card : ℝ) * ((2 : ℝ) ^ (2 ^ (r + 1)))⁻¹ * (2 : ℝ) ^ (2 ^ (r + 1)) =
          (G.card : ℝ) := by field_simp
      rw [lhs_eq]
      rw [← mul_le_mul_iff_left₀ hp2]
      have rhs_eq : ((2 : ℝ) ^ (r + 1))⁻¹ * (2 : ℝ) ^ (2 ^ (r + 1)) * (2 : ℝ) ^ (r + 1) =
          (2 : ℝ) ^ (2 ^ (r + 1)) := by field_simp
      rwa [rhs_eq]
    have hslice_zero (n : ℕ+) (hnot : ∀ r, blkIdx r ≠ n) :
        combENorm (𝒬 n) (fun z : V n ↦ formalBlockSum x z.1) = 0 := by
      have h0 : (fun z : V n ↦ formalBlockSum x z.1) = 0 := by
        ext z; exact hfbs_off n hnot z.2
      simp [h0]
    have htsum_le :
        (∑' n : ℕ+, combENorm (𝒬 n) (fun z : V n ↦ formalBlockSum x z.1)) ≤
          ∑' r : ℕ, combENorm (𝒬 (blkIdx r)) (fun z : V (blkIdx r) ↦ formalBlockSum x z.1) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      let R : Finset ℕ := S.preimage blkIdx hblkIdx_inj.injOn
      have hsum_eq : ∑ n ∈ S, combENorm (𝒬 n) (fun z : V n ↦ formalBlockSum x z.1) =
          ∑ r ∈ R, combENorm (𝒬 (blkIdx r)) (fun z : V (blkIdx r) ↦ formalBlockSum x z.1) := by
        rw [← Finset.sum_image (f := fun n ↦ combENorm (𝒬 n) (fun z : V n ↦ formalBlockSum x z.1))
          (fun _ _ _ _ h ↦ hblkIdx_inj h)]
        refine (Finset.sum_subset (fun n hn ↦ ?_) fun n _ hn_not ↦ ?_).symm
        · rcases Finset.mem_image.mp hn with ⟨r, hrR, rfl⟩
          exact Finset.mem_preimage.mp hrR
        · exact hslice_zero n fun r hr ↦ hn_not (Finset.mem_image.mpr
            ⟨r, Finset.mem_preimage.mpr (hr ▸ ‹n ∈ S›), hr⟩)
      rw [hsum_eq]
      exact CompleteLattice.summable.sum_le_tsum R fun _ _ ↦ bot_le
    have hsum_geom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) :=
      (summable_geometric_two.mul_left (1 / 2)).congr fun r ↦ by ring
    have htsum_geom : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
      have h1 : (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) = fun r ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        ext r; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]
      norm_num
    calc ∑' n : ℕ+, combENorm (𝒬 n) (fun z : V n ↦ formalBlockSum x z.1)
        ≤ ∑' r : ℕ, combENorm (𝒬 (blkIdx r)) (fun z : V (blkIdx r) ↦ formalBlockSum x z.1) :=
          htsum_le
      _ ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 1)) := tsum_le_tsum hslice_eq
      _ = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom).symm
      _ = ENNReal.ofReal 1 := by rw [htsum_geom]
  calc combENorm (genFarahFamily V 𝒬) (formalBlockSum x) +
        ⨆ n : ℕ+, ENNReal.ofReal (∑ k ∈ (hfin n).toFinset, |formalBlockSum x k|)
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := add_le_add hgen_le hiSup_le
    _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num

/-- **Example 4.8 on $\mathbb{N}_+$ (`\label{exa-spoiled-farah}`, `ZOO-fin.tex:542–544`)**:
$X_{\mathrm{iFh}}$ contains an isomorphic copy of $c_0$. -/
theorem containsCopy_zeroAtInfty_intervalFarahFamily :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace intervalFarahFamily) := by
  have hcongr {𝒞 𝒟 : Set (Set ℕ)} [IsCover 𝒞] [IsCover 𝒟] (h : 𝒞 = 𝒟) :
      CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by subst h; exact LinearIsometryEquiv.refl ℝ _
  let heqv : CombSpace intervalFarahFamilyNat ≃L[ℝ] CombSpace intervalFarahFamily :=
    ((hcongr intervalFarahFamilyNat_def).trans
      (CombSpace.reindexLinearIsometryEquiv Equiv.pnatEquivNat.symm
        intervalFarahFamily)).toContinuousLinearEquiv
  exact containsCopy_zeroAtInfty_intervalFarahFamilyNat.trans
    (NormedSpace.ContainsCopy.of_continuousLinearEquiv heqv)

end SpoiledFarah

/-! ### 3. Example 4.9: "$n^2$ Farah" with intervals (`\label{iFh-n2}`, `ZOO-fin.tex:546–550`) -/

section TriadicIntervalFarah

/-- $0$-indexed triadic block $V_n = \{k \in \mathbb{N} : 3^n \le k + 1 < 3^{n+1}\}$
(corresponding to $V_{m} = [3^{m-1}, 3^m) \subseteq \mathbb{N}_+$ for $m = n + 1 \ge 1$ in
`ZOO-fin.tex:547`). -/
def triadicBlock (n : ℕ) : Set ℕ :=
  {k : ℕ | 3 ^ n ≤ k + 1 ∧ k + 1 < 3 ^ (n + 1)}

theorem triadicBlock_def (n : ℕ) :
    triadicBlock n = {k : ℕ | 3 ^ n ≤ k + 1 ∧ k + 1 < 3 ^ (n + 1)} := by rfl

/-- Unique triadic block index $\lfloor \log_3 (k + 1) \rfloor$ containing $k \in \mathbb{N}$. -/
def triadicBlockOf (k : ℕ) : ℕ := Nat.log 3 (k + 1)

theorem mem_triadicBlock_iff_triadicBlockOf_eq {n k : ℕ} :
    k ∈ triadicBlock n ↔ triadicBlockOf k = n := by
  rw [triadicBlock_def]
  change (3 ^ n ≤ k + 1 ∧ k + 1 < 3 ^ (n + 1)) ↔ Nat.log 3 (k + 1) = n
  refine ⟨fun ⟨hle, hlt⟩ ↦ le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hle),
    fun h ↦ by
      subst h
      exact ⟨Nat.pow_log_le_self 3 (by omega), Nat.lt_pow_succ_log_self (by omega) (k + 1)⟩⟩

theorem triadicBlock_pairwiseDisjoint : Pairwise (Disjoint on triadicBlock) := fun _ _ hne ↦
  disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    (mem_triadicBlock_iff_triadicBlockOf_eq.mp h₁).symm.trans
      (mem_triadicBlock_iff_triadicBlockOf_eq.mp h₂)

theorem iUnion_triadicBlock : (⋃ n : ℕ, triadicBlock n) = univ :=
  eq_univ_iff_forall.mpr fun k ↦
    mem_iUnion.mpr ⟨triadicBlockOf k, mem_triadicBlock_iff_triadicBlockOf_eq.mpr rfl⟩

/-- `triadicBlock n` as a `Finset ℕ`, namely `Finset.Ico (3 ^ n - 1) (3 ^ (n + 1) - 1)`. -/
def triadicBlockFinset (n : ℕ) : Finset ℕ :=
  Finset.Ico (3 ^ n - 1) (3 ^ (n + 1) - 1)

@[simp]
theorem coe_triadicBlockFinset (n : ℕ) : (triadicBlockFinset n : Set ℕ) = triadicBlock n := by
  ext k
  simp only [triadicBlockFinset, Finset.mem_coe, Finset.mem_Ico, triadicBlock_def]
  change (3 ^ n - 1 ≤ k ∧ k < 3 ^ (n + 1) - 1) ↔ 3 ^ n ≤ k + 1 ∧ k + 1 < 3 ^ (n + 1)
  have hp1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  omega

@[simp]
theorem ncard_triadicBlock (n : ℕ) : (triadicBlock n).ncard = 2 * 3 ^ n := by
  rw [← coe_triadicBlockFinset, Set.ncard_coe_finset, triadicBlockFinset, Nat.card_Ico]
  have hp1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
  omega

/-- **Quota bound (`ZOO-fin.tex:549`)**: $2 \cdot 3^n / (n + 1)^2 \ge 1$ for every $n \ge 0$
(matching $2 \cdot 3^{m-1} / m^2 \ge 1$ for $m = n + 1 \ge 1$). -/
theorem one_le_triadic_quota (n : ℕ) : 1 ≤ (2 * 3 ^ n) / (n + 1) ^ 2 := by
  have hle : (n + 1) ^ 2 ≤ 2 * 3 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        calc (n + 2) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
          _ ≤ (n + 1) ^ 2 + 2 * (n + 1) ^ 2 := by nlinarith
          _ = 3 * (n + 1) ^ 2 := by ring
          _ ≤ 3 * (2 * 3 ^ n) := Nat.mul_le_mul_left 3 ih
          _ = 2 * 3 ^ (n + 1) := by ring
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hle)

/-- Block family $\mathcal{Q}_n = [V_n]^{\le \lfloor 2 \cdot 3^n / (n + 1)^2 \rfloor}$
(`ZOO-fin.tex:548`). -/
def triadicBlockFamily (n : ℕ) : Set (Set (triadicBlock n)) :=
  atMostSubsets (triadicBlock n) ((2 * 3 ^ n) / (n + 1) ^ 2)

instance instIsFHCTriadicBlockFamily (n : ℕ) : IsFHC (triadicBlockFamily n) :=
  isFHC_atMostSubsets (one_le_triadic_quota n)

/-- **Example 4.9 — "$n^2$ Farah" with intervals (`\label{iFh-n2}`, `ZOO-fin.tex:547–548`)**. -/
def triadicIntervalFarah : Set (Set ℕ) :=
  intervalFarahFamilyGen triadicBlock triadicBlockFamily

theorem triadicIntervalFarah_def :
    triadicIntervalFarah = intervalFarahFamilyGen triadicBlock triadicBlockFamily := by rfl

instance instIsFHCTriadicIntervalFarah : IsFHC triadicIntervalFarah := by
  rw [triadicIntervalFarah_def]
  exact isFHC_intervalFarahFamilyGen triadicBlock_pairwiseDisjoint iUnion_triadicBlock
    triadicBlockFamily

/-- `triadicIntervalFarah` is everywhere perfect (`ZOO-fin.tex:537`). -/
theorem isEverywherePerfect_triadicIntervalFarah :
    IsEverywherePerfect triadicIntervalFarah := by
  rw [triadicIntervalFarah_def]
  exact isEverywherePerfect_intervalFarahFamilyGen triadicBlock_pairwiseDisjoint
    iUnion_triadicBlock (fun n ↦ coe_triadicBlockFinset n ▸ (triadicBlockFinset n).finite_toSet)
    triadicBlockFamily

/-- **Example 4.9 (`\label{iFh-n2}`, `ZOO-fin.tex:549–550`)**: the sequence $(V_n)_{n \ge 0}$
directly witnesses that `triadicIntervalFarah` does **not** satisfy $(U_{\neg c_0})$. -/
theorem not_hasUniformNoC0_triadicIntervalFarah :
    ¬ HasUniformNoC0 triadicIntervalFarah := by
  rw [hasUniformNoC0_def]
  intro hU
  have hfin (n : ℕ) : (triadicBlock n).Finite :=
    coe_triadicBlockFinset n ▸ (triadicBlockFinset n).finite_toSet
  have hmem (n : ℕ) : triadicBlock n ∈ triadicIntervalFarah ∧ triadicBlock n ≠ ∅ := by
    refine ⟨?_, ?_⟩
    · rw [triadicIntervalFarah_def]
      exact block_subset_mem_intervalFarahFamilyGen triadicBlock_pairwiseDisjoint hfin
        triadicBlockFamily n Subset.rfl
    · have hc : 0 < (triadicBlock n).ncard := by rw [ncard_triadicBlock]; positivity
      exact nonempty_iff_ne_empty.mp ((ncard_pos (hfin n)).mp hc)
  have htop := hU triadicBlock triadicBlock_pairwiseDisjoint hmem
  have hsum_inv_sq : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact (summable_nat_add_iff 1).mpr hs
  let B : ℝ := 1 + ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ 2)
  have hle_B :
      (⨆ A ∈ cantorClosure triadicIntervalFarah,
        ∑' n : ℕ,
          ENNReal.ofReal (((A ∩ triadicBlock n).ncard : ℝ) / ((triadicBlock n).ncard : ℝ))) ≤
        ENNReal.ofReal B := by
    refine iSup₂_le fun A hAcl ↦ ?_
    rw [triadicIntervalFarah_def,
      cantorClosure_intervalFarahFamilyGen triadicBlock_pairwiseDisjoint iUnion_triadicBlock hfin]
      at hAcl
    rcases hAcl with ⟨n₀, hall⟩
    let g : ℕ → ℝ := fun n ↦
      (if n = n₀ then (1 : ℝ) else 0) + 1 / ((n + 1 : ℕ) : ℝ) ^ 2
    have hg_nonneg (n : ℕ) : 0 ≤ g n :=
      add_nonneg (by by_cases hn : n = n₀ <;> simp [hn]) (by positivity)
    have hterm_le (n : ℕ) :
        ((A ∩ triadicBlock n).ncard : ℝ) / ((triadicBlock n).ncard : ℝ) ≤ g n := by
      by_cases hn : n = n₀
      · have hle1 : ((A ∩ triadicBlock n).ncard : ℝ) / ((triadicBlock n).ncard : ℝ) ≤ 1 := by
          refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
          exact_mod_cast ncard_le_ncard inter_subset_right (hfin n)
        have hg_eq : g n = 1 + 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by simp [g, hn]
        rw [hg_eq]
        linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 by positivity]
      · have hq := (mem_atMostSubsets_iff.mp (hall n hn)).2
        have hcard : (A ∩ triadicBlock n).ncard =
            (Subtype.val ⁻¹' A : Set (triadicBlock n)).ncard := by
          have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set (triadicBlock n)) =
              A ∩ triadicBlock n := by ext x; simp [and_comm]
          rw [← himg, ncard_image_of_injective _ Subtype.val_injective]
        have hmul : (A ∩ triadicBlock n).ncard * (n + 1) ^ 2 ≤ 2 * 3 ^ n := by
          rw [hcard]
          exact (Nat.le_div_iff_mul_le (by positivity)).mp hq
        have hg_eq : g n = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by simp [g, hn]
        rw [hg_eq, ncard_triadicBlock n]
        have hp1 : (0 : ℝ) < ((2 * 3 ^ n : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [div_le_div_iff₀ hp1 hp2, one_mul]
        exact_mod_cast hmul
    have hsum_ite : Summable (fun n : ℕ ↦ if n = n₀ then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ by
        simp [Finset.mem_singleton.not.mp hn]
    have hg_summ : Summable g := hsum_ite.add hsum_inv_sq
    have htsum_ite : (∑' n : ℕ, if n = n₀ then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single n₀ (fun n hn ↦ by simp [hn])]
      simp
    calc ∑' n : ℕ, ENNReal.ofReal (((A ∩ triadicBlock n).ncard : ℝ) / ((triadicBlock n).ncard : ℝ))
        ≤ ∑' n : ℕ, ENNReal.ofReal (g n) :=
          tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hterm_le n)
      _ = ENNReal.ofReal (∑' n : ℕ, g n) := (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summ).symm
      _ = ENNReal.ofReal B := by
          rw [hsum_ite.tsum_add hsum_inv_sq, htsum_ite]
  rw [htop] at hle_B
  exact (ENNReal.ofReal_ne_top (r := B)) (top_unique hle_B)

end TriadicIntervalFarah

end Papers.arxiv_2404_01733
