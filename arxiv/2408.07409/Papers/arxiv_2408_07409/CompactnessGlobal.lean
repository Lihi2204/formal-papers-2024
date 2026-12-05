module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactness.SigmaCompact
public import Papers.arxiv_2408_07409.CompactnessLocal

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Separation.Regular
import Papers.arxiv_2408_07409.DenseSelection
import Papers.arxiv_2408_07409.UniformSpaceMu

/-!
# Global Compactness, Discreteness, and Local `σ`-Compactness of `MU(X, Y)`

This module completes the characterization of compactness, local compactness, `σ`-compactness,
local `σ`-compactness, and discreteness of the space `MinimalUscoSpace X Y` (`MU(X, Y)`) from
Section 3 of Bardyla, Novotný, and Šupina:

- Lemma: if `Y` is non-compact and `MU(X, Y)` is locally `σ`-compact,
  then `X` is compact.
- Theorem: `MU(X, Y)` is `σ`-compact if and only if either `Y` is compact
  and `X` is discrete (in which case `MU(X, Y)` is compact), or `Y` is `σ`-compact and `X` is
  finite; in both cases `MU(X, Y) ≃ᵤ (X → Y)`.
- Proposition: `MU(X, Y)` is discrete iff `D_2(X, Y)` is discrete iff `Y`
  is discrete and `X` is compact.
- Theorem: four-case characterization of local compactness of `MU(X, Y)`.
- Theorem: `MU(X, Y)` is locally `σ`-compact iff it is locally compact or `Y`
  is locally `σ`-compact and `X` is finite.
- Corollary 3.14: when `X` and `Y` are infinite, `MU(X, Y)` is locally `σ`-compact iff it is
  compact or discrete.
- Proposition: when `Y` is a nontrivial completely metrizable topological
  vector space over `ℝ` or `ℂ` (more generally `[RCLike 𝕜]`), local compactness, `σ`-compactness,
  and local `σ`-compactness of `MU(X, Y)` are all equivalent to `Y` being finite-dimensional and
  `X` being finite.

## Main declarations

- `Papers.arxiv_2408_07409.
    compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace`:
  compactness of `X` when `Y` is non-compact and `MU(X, Y)` is locally `σ`-compact.
- `Papers.arxiv_2408_07409.sigmaCompactSpace_minimalUscoSpace_iff`,
  `Papers.arxiv_2408_07409.sigmaCompactSpace_minimalUscoSpace_moreover`: characterization of
  `σ`-compactness of `MU(X, Y)` and its accompanying `MU(X, Y) ≃ᵤ (X → Y)` and compactness
  properties.
- `Papers.arxiv_2408_07409.discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace`,
  `Papers.arxiv_2408_07409.discreteTopology_minimalUscoSpace_tfae`: equivalence of discreteness
  of `MU(X, Y)`, discreteness of `D_2(X, Y)`, and discreteness of `Y` with compactness of `X`.
- `Papers.arxiv_2408_07409.locallyCompactSpace_minimalUscoSpace_iff`,
  `Papers.arxiv_2408_07409.locallyCompactSpace_minimalUscoSpace_moreover`: characterization of
  local compactness of `MU(X, Y)`.
- `Papers.arxiv_2408_07409.isLocallySigmaCompact_minimalUscoSpace_iff`: characterization of
  local `σ`-compactness of `MU(X, Y)`.
- `Papers.arxiv_2408_07409.isLocallySigmaCompact_minimalUscoSpace_iff_of_infinite`: dichotomy
  for infinite `X` and `Y` (Corollary 3.14).
- `Papers.arxiv_2408_07409.locallyCompactSpace_minimalUscoSpace_tvs_tfae`: equivalence for
  nontrivial completely metrizable topological vector spaces over `𝕜` with `[RCLike 𝕜]`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409`), Section 3:
  - Lines 346--352:
    `compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace`.
  - Lines 360--375: `sigmaCompactSpace_minimalUscoSpace_iff`,
    `sigmaCompactSpace_minimalUscoSpace_moreover`.
  - Lines 379--394: `discreteTopology_minimalUscoSpace_tfae`.
  - Lines 398--423: `locallyCompactSpace_minimalUscoSpace_iff`,
    `locallyCompactSpace_minimalUscoSpace_moreover`.
  - Lines 427--445: `isLocallySigmaCompact_minimalUscoSpace_iff`.
  - Lines 451--459 (Corollary 3.14): `isLocallySigmaCompact_minimalUscoSpace_iff_of_infinite`.
  - Lines 464--483: `locallyCompactSpace_minimalUscoSpace_tvs_tfae`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Uniformity

namespace Papers.arxiv_2408_07409

/-! ### Auxiliary topological embeddings, local `σ`-compactness, and Baire space `ℕ → ℕ` -/

section Auxiliary

private lemma isClosedEmbedding_prodMkLeft {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [T1Space Z] (z : Z) :
    _root_.Topology.IsClosedEmbedding (fun w : W ↦ (w, z)) where
  __ := isEmbedding_prodMkLeft z
  isClosed_range := by
    have hrange : Set.range (fun w : W ↦ (w, z)) = Set.univ ×ˢ ({z} : Set Z) := by
      ext ⟨w, z'⟩
      simp [eq_comm]
    rw [hrange]
    exact isClosed_univ.prod isClosed_singleton

private lemma isClosedEmbedding_prodMkRight {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [T1Space W] (w : W) :
    _root_.Topology.IsClosedEmbedding (Prod.mk w : Z → W × Z) where
  __ := isEmbedding_prodMkRight w
  isClosed_range := by
    have hrange : Set.range (Prod.mk w : Z → W × Z) = ({w} : Set W) ×ˢ Set.univ := by
      ext ⟨w', z⟩
      simp [eq_comm]
    rw [hrange]
    exact isClosed_singleton.prod isClosed_univ

private lemma isLocallySigmaCompact_of_homeomorph {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] (e : W ≃ₜ Z) (hZ : IsLocallySigmaCompact Z) :
    IsLocallySigmaCompact W := by
  rw [isLocallySigmaCompact_iff] at hZ ⊢
  intro w
  obtain ⟨U, hU_nhds, hU_sigma⟩ := hZ (e w)
  refine ⟨e ⁻¹' U, e.continuous.continuousAt hU_nhds, ?_⟩
  rw [e.isEmbedding.isSigmaCompact_iff, e.image_preimage]
  exact hU_sigma

private lemma isLocallySigmaCompact_of_locallyCompactSpace {Z : Type*} [TopologicalSpace Z]
    [LocallyCompactSpace Z] : IsLocallySigmaCompact Z := by
  rw [isLocallySigmaCompact_iff]
  intro z
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds z
  exact ⟨K, hK_nhds, hKc.isSigmaCompact⟩

private lemma isLocallySigmaCompact_of_sigmaCompactSpace {Z : Type*} [TopologicalSpace Z]
    [SigmaCompactSpace Z] : IsLocallySigmaCompact Z := by
  rw [isLocallySigmaCompact_iff]
  exact fun _ ↦ ⟨Set.univ, Filter.univ_mem, isSigmaCompact_univ⟩

private lemma isLocallySigmaCompact_pi {ι Z : Type*} [Finite ι] [TopologicalSpace Z]
    (hZ : IsLocallySigmaCompact Z) : IsLocallySigmaCompact (ι → Z) := by
  rw [isLocallySigmaCompact_iff] at hZ ⊢
  intro f
  choose U hU_nhds hU_sigma using fun i ↦ hZ (f i)
  refine ⟨Set.univ.pi U, set_pi_mem_nhds Set.finite_univ fun i _ ↦ hU_nhds i, ?_⟩
  let e : ((i : ι) → ↥(U i)) ≃ₜ ↥(Set.univ.pi U) :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i _ ↦ (g i).2⟩
      invFun := fun g i ↦ ⟨g.1 i, g.2 i trivial⟩
      left_inv := fun g ↦ by ext i; rfl
      right_inv := fun g ↦ by ext i; rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun :=
        continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }
  have _ : ∀ i, SigmaCompactSpace ↥(U i) :=
    fun i ↦ isSigmaCompact_iff_sigmaCompactSpace.mp (hU_sigma i)
  rw [isSigmaCompact_iff_sigmaCompactSpace]
  exact e.symm.isClosedEmbedding.sigmaCompactSpace

private lemma not_isLocallySigmaCompact_nat_fun : ¬ IsLocallySigmaCompact (ℕ → ℕ) := by
  intro hloc
  rw [isLocallySigmaCompact_iff] at hloc
  obtain ⟨U, hU_nhds, hU_sigma⟩ := hloc (fun _ ↦ 0)
  rw [nhds_pi, Filter.mem_pi'] at hU_nhds
  obtain ⟨I, t, ht0, htU⟩ := hU_nhds
  let B : Set (ℕ → ℕ) := {f | ∀ i ∈ I, f i = 0}
  have hBU : B ⊆ U := fun f hf ↦ htU fun i hi ↦ by
    rw [hf i hi]
    exact mem_of_mem_nhds (ht0 i)
  have hB_closed : IsClosed B := by
    have hBeq : B = ⋂ i ∈ I, {f : ℕ → ℕ | f i = 0} := by
      ext f
      simp [B]
    rw [hBeq]
    exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage (continuous_apply i)
  obtain ⟨C, hC_comp, hC_union⟩ := hU_sigma.of_isClosed_subset hB_closed hBU
  let m : ℕ := I.sup id + 1
  have hm_gt : ∀ i ∈ I, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hC_fin : ∀ n : ℕ, ((fun f : ℕ → ℕ ↦ f (m + n)) '' C n).Finite :=
    fun n ↦ ((hC_comp n).image (continuous_apply (m + n))).finite_of_discrete
  let M : ℕ → ℕ := fun n ↦ (hC_fin n).toFinset.sup id + 1
  let g : ℕ → ℕ := fun j ↦ if j < m then 0 else M (j - m)
  have hgB : g ∈ B := fun i hi ↦ ite_eq_left (hm_gt i hi)
  rw [← hC_union] at hgB
  obtain ⟨n, hn⟩ := mem_iUnion.mp hgB
  have hmem : g (m + n) ∈ (hC_fin n).toFinset :=
    (hC_fin n).mem_toFinset.mpr ⟨g, hn, rfl⟩
  have hle : g (m + n) ≤ (hC_fin n).toFinset.sup id := Finset.le_sup (f := id) hmem
  have hval : g (m + n) = (hC_fin n).toFinset.sup id + 1 := by
    have hnot : ¬ m + n < m := not_lt_of_ge (Nat.le_add_right m n)
    simp [g, hnot, M]
  omega

private lemma exists_isClosedEmbedding_nat_of_not_compactSpace {Y : Type*} [MetricSpace Y]
    (hY : ¬ CompactSpace Y) :
    ∃ b : ℕ → Y, _root_.Topology.IsClosedEmbedding b := by
  have hnot_seq : ¬ IsSeqCompact (Set.univ : Set Y) := by
    rw [← isCompact_iff_isSeqCompact]
    exact fun hc ↦ hY ⟨hc⟩
  rw [IsSeqCompact] at hnot_seq
  push Not at hnot_seq
  obtain ⟨x, -, hx⟩ := hnot_seq
  have hnext : ∀ N : ℕ, ∃ n > N, ∀ j ≤ N, x n ≠ x j := by
    intro N
    by_contra! hno
    have hcov : Set.Ioi N ⊆ ⋃ j ∈ Set.Iic N, {n : ℕ | x n = x j} := fun n hn ↦ by
      obtain ⟨j, hjN, hnj⟩ := hno n hn
      exact mem_biUnion hjN hnj
    have hinf : ¬ (⋃ j ∈ Set.Iic N, {n : ℕ | x n = x j}).Finite := by
      intro hfin
      obtain ⟨k, hk⟩ := (hfin.subset hcov).bddAbove
      have hmem : k + N + 1 ∈ Set.Ioi N := by
        simp only [mem_Ioi]
        omega
      have hle : k + N + 1 ≤ k := hk hmem
      omega
    have hex_inf : ∃ j ∈ Set.Iic N, ({n : ℕ | x n = x j} : Set ℕ).Infinite := by
      by_contra! hfin_all
      exact hinf ((Set.finite_Iic N).biUnion hfin_all)
    obtain ⟨j, -, hj_inf⟩ := hex_inf
    let ψ : ℕ → ℕ := Nat.rec (hj_inf.nonempty.some) fun _ k ↦
      (hj_inf.sdiff (Set.finite_Iic k)).nonempty.some
    have hψ_mem : ∀ k, x (ψ k) = x j := fun k ↦ by
      cases k with
      | zero => exact hj_inf.nonempty.some_mem
      | succ k => exact ((hj_inf.sdiff (Set.finite_Iic (ψ k))).nonempty.some_mem).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      not_le.mp (mem_Iic.not.mp ((hj_inf.sdiff (Set.finite_Iic (ψ k))).nonempty.some_mem).2)
    have htend : Tendsto (x ∘ ψ) atTop (𝓝 (x j)) := by
      have heq : x ∘ ψ = fun _ ↦ x j := funext hψ_mem
      rw [heq]
      exact tendsto_const_nhds
    exact hx (x j) (mem_univ _) ψ hψ_mono htend
  let φ : ℕ → ℕ := Nat.rec 0 fun _ k ↦ (hnext k).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hnext (φ k)).choose_spec.1
  let b : ℕ → Y := x ∘ φ
  have hlt_ne : ∀ {i j : ℕ}, i < j → b i ≠ b j := by
    intro i j hij
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ j' =>
      have hi_le : φ i ≤ φ j' := hφ_mono.monotone (Nat.lt_succ_iff.mp hij)
      exact ((hnext (φ j')).choose_spec.2 (φ i) hi_le).symm
  have hb_inj : Function.Injective b := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_ne hlt)
    · rfl
    · exact absurd hij.symm (hlt_ne hgt)
  have hb_no_conv : ∀ (y : Y) (ψ : ℕ → ℕ), StrictMono ψ → ¬ Tendsto (b ∘ ψ) atTop (𝓝 y) :=
    fun y ψ hψ ht ↦ hx y (mem_univ _) (φ ∘ ψ) (hφ_mono.comp hψ) ht
  have hb_closed : IsClosedMap b := by
    intro S _
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨u, huS, huy⟩ := mem_closure_iff_seq_limit.mp hy
    choose n hnS hnu using huS
    have hn_fin : (Set.range n).Finite := by
      by_contra hn_not
      have hn_inf : (Set.range n).Infinite := Set.not_finite.mp hn_not
      have hex : ∀ k₀ : ℕ, ∃ k > k₀, n k₀ < n k := fun k₀ ↦ by
        let M : ℕ := (Finset.range (k₀ + 1)).sup n
        obtain ⟨_, ⟨k, rfl⟩, hm⟩ := (hn_inf.sdiff (Set.finite_Iic M)).nonempty
        have hM_lt : M < n k := not_le.mp (mem_Iic.not.mp hm)
        have hk₀_lt : k₀ < k := by
          by_contra hle
          have hleM : n k ≤ M :=
            Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
          exact not_le_of_gt hM_lt hleM
        have hk₀_le : n k₀ ≤ M := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k₀))
        exact ⟨k, hk₀_lt, lt_of_le_of_lt hk₀_le hM_lt⟩
      let ψ : ℕ → ℕ := Nat.rec 0 fun _ k ↦ (hex k).choose
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ (hex (ψ k)).choose_spec.1
      have hnψ_mono : StrictMono (n ∘ ψ) :=
        strictMono_nat_of_lt_succ fun k ↦ (hex (ψ k)).choose_spec.2
      have htend : Tendsto (b ∘ (n ∘ ψ)) atTop (𝓝 y) := by
        have heq : b ∘ (n ∘ ψ) = u ∘ ψ := funext fun k ↦ hnu (ψ k)
        rw [heq]
        exact huy.comp hψ_mono.tendsto_atTop
      exact hb_no_conv y (n ∘ ψ) hnψ_mono htend
    have himg_closed : IsClosed (b '' (Set.range n ∩ S)) :=
      (hn_fin.inter_of_left S).image b |>.isClosed
    have hy_mem : y ∈ b '' (Set.range n ∩ S) :=
      himg_closed.mem_of_tendsto huy (Filter.Eventually.of_forall fun k ↦
        ⟨n k, ⟨Set.mem_range_self k, hnS k⟩, hnu k⟩)
    exact image_mono inter_subset_right hy_mem
  exact ⟨b, _root_.Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology hb_inj hb_closed⟩

private lemma isClosedEmbedding_nat_fun_of_infinite {D Y : Type*} [Infinite D] [MetricSpace Y]
    (hY : ¬ CompactSpace Y) :
    ∃ φ : (ℕ → ℕ) → (D → Y), _root_.Topology.IsClosedEmbedding φ := by
  classical
  obtain ⟨b, hb⟩ := exists_isClosedEmbedding_nat_of_not_compactSpace hY
  let e : ℕ ↪ D := Infinite.natEmbedding D
  let R : Type _ := ↥(Set.range e)ᶜ
  let σ : ℕ ⊕ R ≃ D :=
    ((Equiv.ofInjective e e.injective).sumCongr (.refl R)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let H : (ℕ → Y) × (R → Y) ≃ₜ (D → Y) :=
    { toFun := fun p d ↦ Sum.elim p.1 p.2 (σ.symm d)
      invFun := fun w ↦ (fun n ↦ w (σ (.inl n)), fun r ↦ w (σ (.inr r)))
      left_inv := fun ⟨u, v⟩ ↦ by ext n <;> simp
      right_inv := fun w ↦ by
        ext d
        dsimp only
        cases h : σ.symm d with
        | inl n =>
          have hd : σ (.inl n) = d := by rw [← h]; simp
          simp [hd]
        | inr r =>
          have hd : σ (.inr r) = d := by rw [← h]; simp
          simp [hd]
      continuous_toFun := continuous_pi fun d ↦ by
        cases h : σ.symm d with
        | inl n =>
          exact ((continuous_apply n).comp continuous_fst).congr fun p ↦ by simp
        | inr r =>
          exact ((continuous_apply r).comp continuous_snd).congr fun p ↦ by simp
      continuous_invFun :=
        (continuous_pi fun n ↦ continuous_apply (σ (.inl n))).prodMk
          (continuous_pi fun r ↦ continuous_apply (σ (.inr r))) }
  have h1 : _root_.Topology.IsClosedEmbedding (Pi.map (fun _ : ℕ ↦ b)) :=
    _root_.Topology.IsClosedEmbedding.piMap fun _ ↦ hb
  have h2 : _root_.Topology.IsClosedEmbedding (fun u : ℕ → Y ↦ (u, (fun _ : R ↦ b 0))) :=
    isClosedEmbedding_prodMkLeft (fun _ : R ↦ b 0)
  exact ⟨fun f ↦ H ((Pi.map (fun _ : ℕ ↦ b) f), (fun _ : R ↦ b 0)),
    H.isClosedEmbedding.comp (h2.comp h1)⟩

end Auxiliary

/-! ### Compactness of `X` from non-compact `Y` -/

section DomainCompactness

/-- **Lemma 3.9**: If `Y` is a non-compact metric space and `MU(X, Y)` is
locally `σ`-compact (for locally compact Hausdorff `X`), then `X` is compact. -/
theorem compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [MetricSpace Y]
    (hY : ¬ CompactSpace Y) (hMU : IsLocallySigmaCompact (MinimalUscoSpace X Y)) :
    CompactSpace X := by
  by_contra hX
  have _ : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun _ ↦ hY inferInstance
  have hD₂ : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y) :=
    IsClosed.isLocallySigmaCompact (isClosed_twoValuedMinimalUscoSet X Y) hMU
  obtain ⟨K, hKc, hKo, hKc_disc⟩ :=
    exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued X Y hD₂
  have hKclopen : IsClopen K := ⟨hKc.isClosed, hKo⟩
  have hKc_inf : Infinite (↥Kᶜ) := by
    by_contra hnot
    have hKc_fin : (Kᶜ : Set X).Finite := not_infinite_iff_finite.mp hnot
    have huniv : IsCompact (Set.univ : Set X) := by
      rw [← union_compl_self K]
      exact hKc.union hKc_fin.isCompact
    exact hX ⟨huniv⟩
  let y₀ : Y := Classical.arbitrary Y
  have hprod : _root_.Topology.IsClosedEmbedding
      (fun F : MinimalUscoSpace (↥Kᶜ) Y ↦ (constMinimalUsco K y₀, F)) :=
    isClosedEmbedding_prodMkRight (constMinimalUsco K y₀)
  have hcompl_emb : _root_.Topology.IsClosedEmbedding
      (fun F : MinimalUscoSpace (↥Kᶜ) Y ↦
        (clopenHomeomorph (Y := Y) hKclopen).symm (constMinimalUsco K y₀, F)) :=
    (clopenHomeomorph hKclopen).symm.isClosedEmbedding.comp hprod
  have hloc_compl : IsLocallySigmaCompact (MinimalUscoSpace (↥Kᶜ) Y) :=
    Topology.IsClosedEmbedding.isLocallySigmaCompact hcompl_emb hMU
  have hloc_fun : IsLocallySigmaCompact (↥Kᶜ → Y) :=
    isLocallySigmaCompact_of_homeomorph (discreteUniformEquiv (↥Kᶜ) Y).symm.toHomeomorph hloc_compl
  obtain ⟨φ, hφ⟩ := isClosedEmbedding_nat_fun_of_infinite (D := ↥Kᶜ) hY
  exact not_isLocallySigmaCompact_nat_fun
    (Topology.IsClosedEmbedding.isLocallySigmaCompact hφ hloc_fun)

end DomainCompactness

/-! ### Characterization of `σ`-compactness -/

section SigmaCompactness

/-- In case (i) of Theorem `\ref{thm:sigma}` (`Y` compact, `X` discrete), `MU(X, Y)` is compact.
-/
theorem compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology
    (X Y : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [UniformSpace Y] [T2Space Y] [CompactSpace Y] :
    CompactSpace (MinimalUscoSpace X Y) :=
  (discreteUniformEquiv X Y).toHomeomorph.symm.compactSpace

/-- **Theorem 3.10**: For a nonempty locally compact Hausdorff space `X` and
a nontrivial metric space `Y`, `MU(X, Y)` is `σ`-compact if and only if either `Y` is compact and
`X` is discrete, or `Y` is `σ`-compact and `X` is finite. -/
theorem sigmaCompactSpace_minimalUscoSpace_iff
    (X Y : Type*) [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    SigmaCompactSpace (MinimalUscoSpace X Y) ↔
      (CompactSpace Y ∧ DiscreteTopology X) ∨ (SigmaCompactSpace Y ∧ Finite X) := by
  constructor
  · intro hσ
    have hY_sigma : SigmaCompactSpace Y :=
      (isClosedEmbedding_constMinimalUsco X (Y := Y)).sigmaCompactSpace
    have hD₂_sigma : SigmaCompactSpace (TwoValuedMinimalUscoSpace X Y) :=
      (isClosed_twoValuedMinimalUscoSet X Y).sigmaCompactSpace
    have hX_disc : DiscreteTopology X := discreteTopology_of_sigmaCompactSpace_twoValued X Y
    by_cases hY_comp : CompactSpace Y
    · exact Or.inl ⟨hY_comp, hX_disc⟩
    · have hMU_loc : IsLocallySigmaCompact (MinimalUscoSpace X Y) :=
        isLocallySigmaCompact_of_sigmaCompactSpace
      have hX_comp : CompactSpace X :=
        compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
          X Y hY_comp hMU_loc
      exact Or.inr ⟨hY_sigma, finite_of_compact_of_discrete⟩
  · rintro (⟨hY_comp, hX_disc⟩ | ⟨hY_sigma, hX_fin⟩)
    · have _ : CompactSpace (MinimalUscoSpace X Y) :=
        compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology X Y
      infer_instance
    · have _ : DiscreteTopology X := inferInstance
      exact (discreteUniformEquiv X Y).toHomeomorph.isClosedEmbedding.sigmaCompactSpace

/-- Companion "Moreover" assertion to Theorem `\ref{thm:sigma}`: in both cases of
`sigmaCompactSpace_minimalUscoSpace_iff`, `X` is discrete (so `MU(X, Y) ≃ᵤ (X → Y)` and every
`F : MinimalUscoSpace X Y` is single-valued), and in case (i) `MU(X, Y)` is compact. -/
theorem sigmaCompactSpace_minimalUscoSpace_moreover
    (X Y : Type*) [TopologicalSpace X] [T2Space X] [UniformSpace Y] [T2Space Y]
    (h : (CompactSpace Y ∧ DiscreteTopology X) ∨ (SigmaCompactSpace Y ∧ Finite X)) :
    DiscreteTopology X ∧
      (∀ F : MinimalUscoSpace X Y, ∀ x : X, ∃ y : Y, F x = {y}) ∧
      ((CompactSpace Y ∧ DiscreteTopology X) → CompactSpace (MinimalUscoSpace X Y)) := by
  have hX_disc : DiscreteTopology X := by
    rcases h with ⟨_, hdisc⟩ | ⟨_, _⟩
    · exact hdisc
    · infer_instance
  refine ⟨hX_disc, fun F x ↦ F.eq_singleton_of_discreteTopology x, fun ⟨_, _⟩ ↦
    compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology X Y⟩

end SigmaCompactness

/-! ### Characterization of discreteness -/

section Discreteness

/-- If `Y` is a discrete metric space and `X` is compact, then `MU(X, Y)` is discrete. -/
theorem discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace
    (X Y : Type*) [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] [DiscreteTopology Y] :
    DiscreteTopology (MinimalUscoSpace X Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro F
  have hS_comp : IsCompact (⋃ x ∈ (Set.univ : Set X), F x) :=
    F.isUsco.isCompact_biUnion isCompact_univ
  have hS_fin : (⋃ x ∈ (Set.univ : Set X), F x).Finite := hS_comp.finite_of_discrete
  have hr_ex : ∀ y : Y, ∃ r : ℝ, 0 < r ∧ ∀ z : Y, dist y z < r → z = y := fun y ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({y} : Set Y)) y rfl
    exact ⟨r, hr, fun z hz ↦ mem_singleton_iff.mp (hball (Metric.mem_ball'.mpr hz))⟩
  choose r hr_pos hr_eq using hr_ex
  let t : Finset Y := hS_fin.toFinset
  obtain ⟨ε, hε, hε_le⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ (⋃ x ∈ (Set.univ : Set X), F x), ∀ z : Y, dist y z < ε → z = y := by
    by_cases ht : t.Nonempty
    · refine ⟨t.inf' ht r, (Finset.lt_inf'_iff ht).mpr fun y _ ↦ hr_pos y, fun y hy z hzy ↦ ?_⟩
      have hyt : y ∈ t := hS_fin.mem_toFinset.mpr hy
      exact hr_eq y z (lt_of_lt_of_le hzy (Finset.inf'_le r hyt))
    · refine ⟨1, zero_lt_one, fun y hy _ _ ↦ ?_⟩
      exact absurd ⟨y, hS_fin.mem_toFinset.mpr hy⟩ ht
  have hball_nhds : F.ball Set.univ ε ∈ 𝓝 F :=
    (MinimalUscoSpace.hasBasis_nhds F).mem_of_mem (i := (Set.univ, ε)) ⟨isCompact_univ, hε⟩
  have hball_sub : F.ball Set.univ ε ⊆ ({F} : Set (MinimalUscoSpace X Y)) := by
    intro G hG
    rw [MinimalUscoSpace.mem_ball] at hG
    rw [mem_singleton_iff]
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hfin : Metric.hausdorffEDist (F x) (G x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (F.nonempty x) (G.nonempty x) (F.isCompact x).isBounded (G.isCompact x).isBounded
    ext y
    constructor
    · intro hyG
      obtain ⟨z, hzF, hzy⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt' hyG (hG x (mem_univ x)) hfin
      have hzS : z ∈ ⋃ x' ∈ (Set.univ : Set X), F x' := mem_biUnion (mem_univ x) hzF
      exact (hε_le z hzS y hzy).symm ▸ hzF
    · intro hyF
      obtain ⟨z, hzG, hyz⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt hyF (hG x (mem_univ x)) hfin
      have hyS : y ∈ ⋃ x' ∈ (Set.univ : Set X), F x' := mem_biUnion (mem_univ x) hyF
      exact (hε_le y hyS z hyz).symm ▸ hzG
  exact isOpen_iff_mem_nhds.mpr fun G hG ↦ by
    rw [mem_singleton_iff.mp hG]
    exact Filter.mem_of_superset hball_nhds hball_sub

/-- **Proposition 3.11**: For a nonempty locally compact Hausdorff space
`X` and a nontrivial metric space `Y`, the following are equivalent:
1. `MU(X, Y)` is discrete;
2. `D_2(X, Y)` is discrete;
3. `Y` is discrete and `X` is compact. -/
theorem discreteTopology_minimalUscoSpace_tfae
    (X Y : Type*) [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    List.TFAE
      [DiscreteTopology (MinimalUscoSpace X Y),
       DiscreteTopology (TwoValuedMinimalUscoSpace X Y),
       DiscreteTopology Y ∧ CompactSpace X] := by
  tfae_have 1 → 2 := fun _ ↦ _root_.Topology.IsEmbedding.subtypeVal.discreteTopology
  tfae_have 2 → 3 := by
    intro hD₂_disc
    have hY_disc : DiscreteTopology Y :=
      (isClosedEmbedding_constTwoValuedMinimalUsco X (Y := Y)).isEmbedding.discreteTopology
    refine ⟨hY_disc, ?_⟩
    by_contra hX_nc
    obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    let F₀ : TwoValuedMinimalUscoSpace X Y :=
      ⟨constMinimalUsco X a, constMinimalUsco_mem_twoValuedMinimalUscoSet X a⟩
    have hsing_nhds : ({F₀} : Set (TwoValuedMinimalUscoSpace X Y)) ∈ 𝓝 F₀ :=
      (isOpen_discrete _).mem_nhds (mem_singleton _)
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hsing_nhds
    obtain ⟨W, hW_nhds, hW_sub⟩ := hsing_nhds
    obtain ⟨⟨K, ε⟩, ⟨hKc, hε⟩, hballW⟩ :=
      (MinimalUscoSpace.hasBasis_nhds (constMinimalUsco X a)).mem_iff.mp hW_nhds
    obtain ⟨U, hUo, hKU, hclUc⟩ := exists_isOpen_superset_isCompact_closure hKc
    have hclU_ne : (closure U)ᶜ.Nonempty := by
      rw [nonempty_compl]
      intro huniv
      exact hX_nc ⟨huniv ▸ hclUc⟩
    obtain ⟨x₀, hx₀cl⟩ := hclU_ne
    let F : MinimalUscoSpace X Y :=
      MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco U a b)
        (isMinimalUsco_twoPointMinimalUsco hUo a b)
    have hFD₂ : F ∈ twoValuedMinimalUscoSet X Y :=
      twoPointMinimalUsco_mem_twoValuedMinimalUscoSet hUo a b
    have hF_ball : F ∈ (constMinimalUsco X a).ball K ε := by
      rw [MinimalUscoSpace.mem_ball]
      intro z hzK
      rw [MinimalUscoSpace.ofMinimalUsco_apply, twoPointMinimalUsco_of_mem a b hUo (hKU hzK),
        constMinimalUsco_apply]
      simpa [Metric.hausdorffDist] using hε
    have hF_eq : (⟨F, hFD₂⟩ : TwoValuedMinimalUscoSpace X Y) = F₀ :=
      mem_singleton_iff.mp (hW_sub (hballW hF_ball))
    have hval := congrArg (fun M : TwoValuedMinimalUscoSpace X Y ↦ M.1 x₀) hF_eq
    dsimp only [F, F₀] at hval
    rw [MinimalUscoSpace.ofMinimalUsco_apply, twoPointMinimalUsco_of_notMem_closure a b hx₀cl,
      constMinimalUsco_apply] at hval
    exact hab.symm (singleton_eq_singleton_iff.mp hval)
  tfae_have 3 → 1 := fun ⟨_, _⟩ ↦
    discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace X Y
  tfae_finish

end Discreteness

/-! ### Characterization of local compactness -/

section LocalCompactness

/-- **Theorem 3.12**: For a nonempty locally compact Hausdorff space `X` and
a nontrivial metric space `Y`, `MU(X, Y)` is locally compact if and only if one of the following
holds:
1. `Y` is compact and `X` is discrete;
2. `Y` is discrete and `X` is compact;
3. `Y` is locally compact and `X` is finite;
4. `Y` is finite and `X` splits as a compact open set `K` and a discrete complement `Kᶜ`. -/
theorem locallyCompactSpace_minimalUscoSpace_iff
    (X Y : Type*) [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    LocallyCompactSpace (MinimalUscoSpace X Y) ↔
      (CompactSpace Y ∧ DiscreteTopology X) ∨
      (DiscreteTopology Y ∧ CompactSpace X) ∨
      (LocallyCompactSpace Y ∧ Finite X) ∨
      (Finite Y ∧ ∃ K : Set X, IsCompact K ∧ IsOpen K ∧ DiscreteTopology (Kᶜ : Set X)) := by
  constructor
  · intro hMU_lc
    by_cases hMU_comp : CompactSpace (MinimalUscoSpace X Y)
    · exact Or.inl (((compactSpace_minimalUscoSpace_tfae X Y).out 1 3).mp hMU_comp)
    by_cases hMU_disc : DiscreteTopology (MinimalUscoSpace X Y)
    · exact Or.inr (Or.inl (((discreteTopology_minimalUscoSpace_tfae X Y).out 1 3).mp hMU_disc))
    have hMU_ls : IsLocallySigmaCompact (MinimalUscoSpace X Y) :=
      isLocallySigmaCompact_of_locallyCompactSpace
    have hD₂_ls : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y) :=
      IsClosed.isLocallySigmaCompact (isClosed_twoValuedMinimalUscoSet X Y) hMU_ls
    by_cases hY_disc : DiscreteTopology Y
    · have hY_fin : Finite Y := by
        by_contra hY_inf
        have hY_nc : ¬ CompactSpace Y := fun _ ↦ hY_inf finite_of_compact_of_discrete
        have hX_comp : CompactSpace X :=
          compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
            X Y hY_nc hMU_ls
        exact hMU_disc (((discreteTopology_minimalUscoSpace_tfae X Y).out 1 3).mpr
          (And.intro hY_disc hX_comp))
      exact Or.inr (Or.inr (Or.inr ⟨hY_fin,
        exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued X Y hD₂_ls⟩))
    · have hX_disc : DiscreteTopology X :=
        discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology
          X Y hD₂_ls hY_disc
      have hY_lc : LocallyCompactSpace Y :=
        (isClosedEmbedding_constMinimalUsco X (Y := Y)).locallyCompactSpace
      have hY_nc : ¬ CompactSpace Y := fun hY_comp ↦
        hMU_comp (((compactSpace_minimalUscoSpace_tfae X Y).out 1 3).mpr
          (And.intro hY_comp hX_disc))
      have hX_comp : CompactSpace X :=
        compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
          X Y hY_nc hMU_ls
      exact Or.inr (Or.inr (Or.inl ⟨hY_lc, finite_of_compact_of_discrete⟩))
  · rintro (⟨hY_comp, hX_disc⟩ | ⟨hY_disc, hX_comp⟩ | ⟨hY_lc, hX_fin⟩ |
        ⟨hY_fin, K, hKc, hKo, hKc_disc⟩)
    · have _ : CompactSpace (MinimalUscoSpace X Y) :=
        compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology X Y
      infer_instance
    · have _ : DiscreteTopology (MinimalUscoSpace X Y) :=
        discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace X Y
      infer_instance
    · have _ : DiscreteTopology X := inferInstance
      exact (discreteUniformEquiv X Y).toHomeomorph.isClosedEmbedding.locallyCompactSpace
    · have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
      have _ : DiscreteTopology Y := inferInstance
      have _ : CompactSpace Y := inferInstance
      have _ : DiscreteTopology (MinimalUscoSpace K Y) :=
        discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace K Y
      have _ : CompactSpace (MinimalUscoSpace (↥Kᶜ) Y) :=
        compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology (↥Kᶜ) Y
      have hKclopen : IsClopen K := ⟨hKc.isClosed, hKo⟩
      exact (clopenHomeomorph (Y := Y) hKclopen).isClosedEmbedding.locallyCompactSpace

/-- Companion "Moreover" assertion to Theorem `\ref{locallycomp}`: `MU(X, Y)` is compact in case
(i) and discrete in case (ii). -/
theorem locallyCompactSpace_minimalUscoSpace_moreover
    (X Y : Type*) [TopologicalSpace X] [MetricSpace Y] :
    ((CompactSpace Y ∧ DiscreteTopology X) → CompactSpace (MinimalUscoSpace X Y)) ∧
      ((DiscreteTopology Y ∧ CompactSpace X) → DiscreteTopology (MinimalUscoSpace X Y)) :=
  ⟨fun ⟨_, _⟩ ↦ compactSpace_minimalUscoSpace_of_compactSpace_discreteTopology X Y,
   fun ⟨_, _⟩ ↦ discreteTopology_minimalUscoSpace_of_discreteTopology_of_compactSpace X Y⟩

end LocalCompactness

/-! ### Local `σ`-compactness (`\label{newlocal}` and Corollary 3.14) -/

section LocalSigmaCompactness

/-- **Theorem 3.13**: For a nonempty locally compact Hausdorff space `X` and a
nontrivial metric space `Y`, `MU(X, Y)` is locally `σ`-compact if and only if either `MU(X, Y)` is
locally compact, or `Y` is locally `σ`-compact and `X` is finite. -/
theorem isLocallySigmaCompact_minimalUscoSpace_iff
    (X Y : Type*) [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y] :
    IsLocallySigmaCompact (MinimalUscoSpace X Y) ↔
      LocallyCompactSpace (MinimalUscoSpace X Y) ∨ (IsLocallySigmaCompact Y ∧ Finite X) := by
  constructor
  · intro hMU
    have hD₂ : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y) :=
      IsClosed.isLocallySigmaCompact (isClosed_twoValuedMinimalUscoSet X Y) hMU
    have hY_ls : IsLocallySigmaCompact Y :=
      Topology.IsClosedEmbedding.isLocallySigmaCompact
        (isClosedEmbedding_constMinimalUsco X (Y := Y)) hMU
    by_cases hY_disc : DiscreteTopology Y <;> by_cases hY_comp : CompactSpace Y
    · have hY_fin : Finite Y := finite_of_compact_of_discrete
      have hK := exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued X Y hD₂
      exact Or.inl ((locallyCompactSpace_minimalUscoSpace_iff X Y).mpr
        (Or.inr (Or.inr (Or.inr ⟨hY_fin, hK⟩))))
    · have hX_comp : CompactSpace X :=
        compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
          X Y hY_comp hMU
      exact Or.inl ((locallyCompactSpace_minimalUscoSpace_iff X Y).mpr
        (Or.inr (Or.inl ⟨hY_disc, hX_comp⟩)))
    · have hX_disc : DiscreteTopology X :=
        discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology
          X Y hD₂ hY_disc
      exact Or.inl ((locallyCompactSpace_minimalUscoSpace_iff X Y).mpr
        (Or.inl ⟨hY_comp, hX_disc⟩))
    · have hX_disc : DiscreteTopology X :=
        discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology
          X Y hD₂ hY_disc
      have hX_comp : CompactSpace X :=
        compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace
          X Y hY_comp hMU
      exact Or.inr ⟨hY_ls, finite_of_compact_of_discrete⟩
  · rintro (hMU_lc | ⟨hY_ls, hX_fin⟩)
    · exact isLocallySigmaCompact_of_locallyCompactSpace
    · have _ : DiscreteTopology X := inferInstance
      exact isLocallySigmaCompact_of_homeomorph (discreteUniformEquiv X Y).toHomeomorph
        (isLocallySigmaCompact_pi hY_ls)

/-- **Corollary 3.14**: When `X` and `Y` are infinite (with `X` locally compact Hausdorff and `Y`
metric), `MU(X, Y)` is locally `σ`-compact if and only if `MU(X, Y)` is either compact or
discrete. -/
theorem isLocallySigmaCompact_minimalUscoSpace_iff_of_infinite
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [Infinite X]
    [MetricSpace Y] [Infinite Y] :
    IsLocallySigmaCompact (MinimalUscoSpace X Y) ↔
      CompactSpace (MinimalUscoSpace X Y) ∨ DiscreteTopology (MinimalUscoSpace X Y) := by
  constructor
  · intro hMU
    rcases (isLocallySigmaCompact_minimalUscoSpace_iff X Y).mp hMU with hMU_lc | ⟨-, hX_fin⟩
    · rcases (locallyCompactSpace_minimalUscoSpace_iff X Y).mp hMU_lc with
          ⟨hY_comp, hX_disc⟩ | ⟨hY_disc, hX_comp⟩ | ⟨-, hX_fin⟩ | ⟨hY_fin, -⟩
      · exact Or.inl (((compactSpace_minimalUscoSpace_tfae X Y).out 1 3).mpr
          (And.intro hY_comp hX_disc))
      · exact Or.inr (((discreteTopology_minimalUscoSpace_tfae X Y).out 1 3).mpr
          (And.intro hY_disc hX_comp))
      · exact False.elim (@_root_.not_finite X _ hX_fin)
      · exact False.elim (@_root_.not_finite Y _ hY_fin)
    · exact False.elim (@_root_.not_finite X _ hX_fin)
  · rintro (hcomp | hdisc) <;> exact isLocallySigmaCompact_of_locallyCompactSpace

end LocalSigmaCompactness

/-! ### Completely metrizable topological vector spaces -/

section TopologicalVectorSpaces

/-- **Proposition 3.15**: Let `Y` be a nontrivial topological vector space over
`𝕜` (`ℝ` or `ℂ`, more generally `[RCLike 𝕜]`) equipped with a complete metric, and let `X` be a
nonempty locally compact Hausdorff space. The following are equivalent:
1. `MU(X, Y)` is locally compact;
2. `MU(X, Y)` is `σ`-compact;
3. `MU(X, Y)` is locally `σ`-compact;
4. `Y` is finite-dimensional over `𝕜` and `X` is finite. -/
theorem locallyCompactSpace_minimalUscoSpace_tvs_tfae
    (𝕜 X Y : Type*) [RCLike 𝕜]
    [Nonempty X] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [AddCommGroup Y] [Module 𝕜 Y] [MetricSpace Y] [CompleteSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [Nontrivial Y] :
    List.TFAE
      [LocallyCompactSpace (MinimalUscoSpace X Y),
       SigmaCompactSpace (MinimalUscoSpace X Y),
       IsLocallySigmaCompact (MinimalUscoSpace X Y),
       FiniteDimensional 𝕜 Y ∧ Finite X] := by
  tfae_have 1 → 3 := fun _ ↦ isLocallySigmaCompact_of_locallyCompactSpace
  tfae_have 2 → 3 := fun _ ↦ isLocallySigmaCompact_of_sigmaCompactSpace
  tfae_have 3 → 4 := by
    intro hMU_ls
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    have hsmul : _root_.Topology.IsClosedEmbedding (fun t : 𝕜 ↦ t • y₀) :=
      isClosedEmbedding_smul_left hy₀
    have hY_nc : ¬ CompactSpace Y := by
      intro _
      have _ : CompactSpace 𝕜 := hsmul.compactSpace
      obtain ⟨r, hr⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := 𝕜)).isBounded
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hdist : dist (n : 𝕜) 0 ≤ r := hr (mem_univ _) (mem_univ _)
      rw [dist_zero_right, norm_natCast] at hdist
      linarith
    have hY_nd : ¬ DiscreteTopology Y := by
      intro _
      have _ : DiscreteTopology 𝕜 := hsmul.isEmbedding.discreteTopology
      obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt 𝕜 zero_lt_one
      have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
      have htend : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 (0 : 𝕜)) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1
      have h0_open : ({(0 : 𝕜)} : Set 𝕜) ∈ 𝓝 (0 : 𝕜) := (isOpen_discrete _).mem_nhds rfl
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend h0_open)
      exact pow_ne_zero N hc_ne (mem_singleton_iff.mp (hN N le_rfl))
    have h_ls_fin : IsLocallySigmaCompact Y ∧ Finite X := by
      rcases (isLocallySigmaCompact_minimalUscoSpace_iff X Y).mp hMU_ls with
          hMU_lc | ⟨hY_ls, hX_fin⟩
      · rcases (locallyCompactSpace_minimalUscoSpace_iff X Y).mp hMU_lc with
            ⟨hY_comp, -⟩ | ⟨hY_disc, -⟩ | ⟨hY_lc, hX_fin⟩ | ⟨hY_fin, -⟩
        · exact absurd hY_comp hY_nc
        · exact absurd hY_disc hY_nd
        · exact ⟨isLocallySigmaCompact_of_locallyCompactSpace, hX_fin⟩
        · have _ : Finite Y := hY_fin
          exact absurd Finite.compactSpace hY_nc
      · exact ⟨hY_ls, hX_fin⟩
    obtain ⟨hY_ls, hX_fin⟩ := h_ls_fin
    obtain ⟨C, hC_nhds, hC_closed, -, hC_sigma⟩ :=
      hY_ls.exists_mem_nhds_isClosed_isSigmaCompact (z := (0 : Y)) Filter.univ_mem
    obtain ⟨K, hKc, hKC⟩ := hC_sigma
    have hint_ne : (interior C).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hC_nhds⟩
    have _ : BaireSpace Y := BaireSpace.of_completelyPseudoMetrizable
    have _ : BaireSpace ↥(interior C) := isOpen_interior.baireSpace
    have hsub_closed : ∀ n : ℕ, IsClosed (Subtype.val ⁻¹' K n : Set ↥(interior C)) :=
      fun n ↦ (hKc n).isClosed.preimage continuous_subtype_val
    have hsub_union : ⋃ n : ℕ, (Subtype.val ⁻¹' K n : Set ↥(interior C)) = Set.univ := by
      ext ⟨y, hy⟩
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      have hyC : y ∈ C := interior_subset hy
      rw [← hKC] at hyC
      exact mem_iUnion.mp hyC
    have _ : Nonempty ↥(interior C) := hint_ne.to_subtype
    obtain ⟨n, z, hz_int⟩ := nonempty_interior_of_iUnion_of_closed hsub_closed hsub_union
    have hz_nhds : K n ∈ 𝓝 z.1 := by
      have hopen : IsOpen (Subtype.val '' interior (Subtype.val ⁻¹' K n : Set ↥(interior C))) :=
        isOpen_interior.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨z, hz_int, rfl⟩) ?_
      rintro w ⟨w', hw', rfl⟩
      exact (interior_subset hw' : w' ∈ Subtype.val ⁻¹' K n)
    have _ : WeaklyLocallyCompactSpace Y := by
      refine ⟨fun x ↦ ?_⟩
      let τ : Y ≃ₜ Y := Homeomorph.addRight (x - z.1)
      refine ⟨τ '' K n, (hKc n).image τ.continuous, ?_⟩
      simpa [τ] using τ.isOpenMap.image_mem_nhds hz_nhds
    exact ⟨FiniteDimensional.of_locallyCompactSpace 𝕜, hX_fin⟩
  tfae_have 4 → 1 := by
    rintro ⟨hY_fd, hX_fin⟩
    have _ : FiniteDimensional 𝕜 Y := hY_fd
    have _ : LocallyCompactSpace Y := LocallyCompactSpace.of_finiteDimensional_of_complete 𝕜 Y
    exact (locallyCompactSpace_minimalUscoSpace_iff X Y).mpr
      (Or.inr (Or.inr (Or.inl ⟨inferInstance, hX_fin⟩)))
  tfae_have 4 → 2 := by
    rintro ⟨hY_fd, hX_fin⟩
    have _ : FiniteDimensional 𝕜 Y := hY_fd
    obtain ⟨ι, ⟨b⟩⟩ := Module.Basis.exists_basis 𝕜 Y
    have _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b
    let e : Y ≃ₜ (ι → 𝕜) := b.equivFunL.toHomeomorph
    have _ : SigmaCompactSpace Y := e.isClosedEmbedding.sigmaCompactSpace
    exact (sigmaCompactSpace_minimalUscoSpace_iff X Y).mpr (Or.inr ⟨inferInstance, hX_fin⟩)
  tfae_finish

end TopologicalVectorSpaces

end Papers.arxiv_2408_07409
