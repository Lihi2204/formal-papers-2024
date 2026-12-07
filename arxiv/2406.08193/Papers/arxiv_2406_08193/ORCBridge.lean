module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2406_08193.ImportanceSampling
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Ordered Random Coding (ORC) and Exact ORC-to-MRC Bridge

This module formalizes the Ordered Random Coding (ORC) encoder (Eq. (10), Section V,
lines 240–254) and the exact ORC-to-MRC distributional identity (`Theis & Yosri 2022`, Theorem 3.1)
for `arXiv:2406.08193v1`:

* **Ordered Random Coding encoder**: `WithBot ℝ`-valued Gumbel-perturbed
  log-density score `orcScore` (sending $\rho = 0$ to $-\infty$), unit-scale Gumbel law
  `orcGumbelLaw` and i.i.d. product law `orcGumbelTupleLaw`, descendingly ordered Gumbel sequence
  `orderedGumbel` ($\tilde{G}_1 \ge \dots \ge \tilde{G}_N$ via `Tuple.sortDesc`), deterministic
  tie-breaking ORC index selector `orcEncoder`, unordered Gumbel-Max counterpart `gumbelMaxEncoder`,
  pushforward index law `orcIndexLaw`, and rank-monotonicity `orcIndexProb_antitone`.
* **ORC-to-MRC bridge (`Theis & Yosri 2022`, Theorem 3.1)**: sorting invariance
  `measurePreserving_sortDesc_codebook`, exponential-race characterization
  `gumbelMaxEncoder_eq_firstArgmin`, and exact marginal identities
  `integral_orcEncoder_eq_mrcExpectation`, `thm1_part_ii_mrc_identity`, and
  `thm1_part_ii_exact_distribution`.

## Main declarations

* `Papers.arxiv_2406_08193.orcScore`
* `Papers.arxiv_2406_08193.orcGumbelLaw`
* `Papers.arxiv_2406_08193.orcGumbelTupleLaw`
* `Papers.arxiv_2406_08193.orderedGumbel`
* `Papers.arxiv_2406_08193.orcEncoder`
* `Papers.arxiv_2406_08193.gumbelMaxEncoder`
* `Papers.arxiv_2406_08193.orcIndexLaw`
* `Papers.arxiv_2406_08193.orcOutputLaw`
* `Papers.arxiv_2406_08193.orcIndexProb_antitone`
* `Papers.arxiv_2406_08193.measurePreserving_sortDesc_codebook`
* `Papers.arxiv_2406_08193.gumbelMaxEncoder_eq_firstArgmin`
* `Papers.arxiv_2406_08193.integral_orcEncoder_eq_mrcExpectation`
* `Papers.arxiv_2406_08193.integral_orcOutputLaw_eq_mrcExpectation`

## Source correspondence

* `main.tex`, Section V Eq. (10) (lines 240–254).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 1. Ordered Random Coding Encoder and Rank-Monotonicity -/

section ORCEncoder

variable {W : Type*} [MeasurableSpace W]

/-- ORC Gumbel-perturbed log-density score $\log \rho_w(\hat{w}) + g \in [-\infty, \infty)$
(`main.tex`, Eq. (10)), returning `⊥` ($-\infty$) when $\rho_w(\hat{w}) = 0$. -/
def orcScore (P : Kernel W W) (Q : Measure W) (w x : W) (g : ℝ) : WithBot ℝ :=
  if rnDensity P Q w x = 0 then ⊥ else ↑(Real.log (rnDensity P Q w x) + g)

/-- Definitional unfolding of `orcScore`. -/
theorem orcScore_def (P : Kernel W W) (Q : Measure W) (w x : W) (g : ℝ) :
    orcScore P Q w x g =
      if rnDensity P Q w x = 0 then ⊥ else ↑(Real.log (rnDensity P Q w x) + g) := by rfl

private lemma orcScore_mono_g (P : Kernel W W) (Q : Measure W) (w x : W) {g₁ g₂ : ℝ}
    (hg : g₁ ≤ g₂) : orcScore P Q w x g₁ ≤ orcScore P Q w x g₂ := by
  simp only [orcScore]
  split_ifs
  · exact le_rfl
  · exact WithBot.coe_le_coe.mpr (by linarith)

private lemma orcScore_le_iff {P : Kernel W W} {Q : Measure W} {w x₁ x₂ : W} {g₁ g₂ : ℝ} :
    orcScore P Q w x₁ g₁ ≤ orcScore P Q w x₂ g₂ ↔
      rnDensity P Q w x₁ = 0 ∨
        (rnDensity P Q w x₂ ≠ 0 ∧
          Real.log (rnDensity P Q w x₁) + g₁ ≤ Real.log (rnDensity P Q w x₂) + g₂) := by
  rw [orcScore, orcScore]
  split_ifs with h1 h2 h2
  · simp [h1]
  · simp [h1]
  · simp [h1, h2]
  · simp only [WithBot.coe_le_coe, h1, false_or, h2, ne_eq, not_false_eq_true, true_and]

/-- Measurability of pairwise ORC score comparison sets. -/
theorem measurableSet_orcScore_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Kernel W W) (Q : Measure W) (w : W) {c : Ω → Fin N → W} {g : Ω → Fin N → ℝ}
    (hc : ∀ i : Fin N, Measurable (fun ω ↦ c ω i))
    (hg : ∀ i : Fin N, Measurable (fun ω ↦ g ω i)) (j k : Fin N) :
    MeasurableSet {ω | orcScore P Q w (c ω j) (g ω j) ≤ orcScore P Q w (c ω k) (g ω k)} := by
  have heq : {ω | orcScore P Q w (c ω j) (g ω j) ≤ orcScore P Q w (c ω k) (g ω k)} =
      {ω | rnDensity P Q w (c ω j) = 0} ∪
        ({ω | rnDensity P Q w (c ω k) ≠ 0} ∩
          {ω | Real.log (rnDensity P Q w (c ω j)) + g ω j ≤
            Real.log (rnDensity P Q w (c ω k)) + g ω k}) := by
    ext ω
    simp only [mem_ofPred_eq, orcScore_le_iff, mem_union, mem_inter_iff]
  rw [heq]
  have hρ : ∀ i : Fin N, Measurable (fun ω ↦ rnDensity P Q w (c ω i)) := fun i ↦
    (measurable_rnDensity P Q w).comp (hc i)
  have h0 : MeasurableSet {ω | rnDensity P Q w (c ω j) = 0} :=
    (hρ j) (measurableSet_singleton 0)
  have hne : MeasurableSet {ω | rnDensity P Q w (c ω k) ≠ 0} :=
    ((hρ k) (measurableSet_singleton 0)).compl
  have hle : MeasurableSet {ω | Real.log (rnDensity P Q w (c ω j)) + g ω j ≤
      Real.log (rnDensity P Q w (c ω k)) + g ω k} :=
    measurableSet_le ((Real.measurable_log.comp (hρ j)).add (hg j))
      ((Real.measurable_log.comp (hρ k)).add (hg k))
  exact h0.union (hne.inter hle)

/-- Standard unit-scale Gumbel distribution (`main.tex`, Section V, line 240). -/
def orcGumbelLaw : Measure ℝ := TauCeti.Probability.gumbelMeasure 0 1

/-- Definitional unfolding of `orcGumbelLaw`. -/
theorem orcGumbelLaw_def : orcGumbelLaw = TauCeti.Probability.gumbelMeasure 0 1 := by rfl

/-- `orcGumbelLaw` is a probability measure. -/
scoped instance isProbabilityMeasure_orcGumbelLaw : IsProbabilityMeasure orcGumbelLaw :=
  TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0

/-- Product law of $N$ i.i.d. unit-scale Gumbel variables $(G_1, \dots, G_N)$ (`main.tex`,
Section V, line 240). -/
def orcGumbelTupleLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ orcGumbelLaw)

/-- `orcGumbelTupleLaw N` is a probability measure. -/
scoped instance isProbabilityMeasure_orcGumbelTupleLaw (N : ℕ) :
    IsProbabilityMeasure (orcGumbelTupleLaw N) := by
  rw [orcGumbelTupleLaw]
  infer_instance

/-- Descendingly ordered sequence $\tilde{G}_1 \ge \dots \ge \tilde{G}_N$ obtained by sorting a
tuple $g : \mathrm{Fin}\, N \to \mathbb{R}$ via `Tuple.sortDesc` (`main.tex`, line 240). -/
def orderedGumbel {N : ℕ} (g : Fin N → ℝ) : Fin N → ℝ :=
  g ∘ Tuple.sortDesc g

/-- Definitional unfolding of `orderedGumbel`. -/
theorem orderedGumbel_def {N : ℕ} (g : Fin N → ℝ) : orderedGumbel g = g ∘ Tuple.sortDesc g := by rfl

/-- The ordered Gumbel tuple satisfies $\tilde{G}_k \ge \tilde{G}_m$ whenever $k \le m$. -/
theorem orderedGumbel_antitone {N : ℕ} (g : Fin N → ℝ) : Antitone (orderedGumbel g) :=
  Tuple.antitone_sortDesc g

private theorem measurableSet_sortDesc_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {g : Fin N → ℝ | Tuple.sortDesc g = σ} := by
  have heq : {g : Fin N → ℝ | Tuple.sortDesc g = σ} =
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≤ j), {g : Fin N → ℝ | g (σ j) ≤ g (σ i)}) ∩
        (⋂ i : Fin N, ⋂ j : Fin N,
          ({g : Fin N → ℝ | g i = g j}ᶜ ∪ {g : Fin N → ℝ | i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j})) := by
    ext g
    simp only [mem_ofPred_eq, eq_comm (a := Tuple.sortDesc g), Tuple.eq_sortDesc_iff,
      Antitone, Tuple.isStable_iff, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    exact and_congr_right' (forall₂_congr fun _ _ ↦ imp_iff_not_or)
  rw [heq]
  have hpi : ∀ k : Fin N, Measurable (fun g : Fin N → ℝ ↦ g k) := measurable_pi_apply
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hpi (σ j)) (hpi (σ i))).inter ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    ((measurableSet_eq_fun (hpi i) (hpi j)).compl).union (MeasurableSet.const _)

/-- Each coordinate $g \mapsto \tilde{G}_i$ of `orderedGumbel` is measurable. -/
@[fun_prop]
theorem measurable_orderedGumbel_apply {N : ℕ} (i : Fin N) :
    Measurable (fun g : Fin N → ℝ ↦ orderedGumbel g i) := by
  intro s hs
  have hpre : (fun g : Fin N → ℝ ↦ orderedGumbel g i) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin N),
        ({g : Fin N → ℝ | Tuple.sortDesc g = σ} ∩ {g : Fin N → ℝ | g (σ i) ∈ s}) := by
    ext g
    simp only [mem_preimage, orderedGumbel, Function.comp_apply, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Tuple.sortDesc g, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ.symm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦
    (measurableSet_sortDesc_eq σ).inter ((measurable_pi_apply (σ i)) hs)

/-- Deterministic tie-breaking maximizer on `Fin N`, selecting the smallest index achieving
$\max_{j \in [N]} f(j)$ in any `LinearOrder α`. -/
def firstArgmax {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α] (f : Fin N → α) : Fin N :=
  let M := Finset.univ.sup' Finset.univ_nonempty f
  have hne : (Finset.univ.filter fun i : Fin N ↦ M ≤ f i).Nonempty := by
    obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi.le⟩⟩
  (Finset.univ.filter fun i : Fin N ↦ M ≤ f i).min' hne

/-- Exact characterization of `firstArgmax`: index $k$ is chosen iff $f(j) \le f(k)$ for all $j$
and $f(j) < f(k)$ for all $j < k$. -/
theorem firstArgmax_eq_iff {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α]
    {f : Fin N → α} {k : Fin N} :
    firstArgmax f = k ↔ (∀ j : Fin N, f j ≤ f k) ∧ (∀ j : Fin N, j < k → f j < f k) := by
  have hprop : ∀ m : Fin N, firstArgmax f = m →
      (∀ j : Fin N, f j ≤ f m) ∧ (∀ j : Fin N, j < m → f j < f m) := by
    intro m hm
    set M := Finset.univ.sup' Finset.univ_nonempty f
    set S := Finset.univ.filter fun i : Fin N ↦ M ≤ f i
    have hne : S.Nonempty := by
      obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi.le⟩⟩
    have hm_eq : S.min' hne = m := hm
    have hm_mem : m ∈ S := hm_eq ▸ Finset.min'_mem S hne
    have hM_le : M ≤ f m := (Finset.mem_filter.mp hm_mem).2
    refine ⟨fun j ↦ (Finset.le_sup' f (Finset.mem_univ j)).trans hM_le, fun j hjm ↦ ?_⟩
    have hj_not : j ∉ S := fun hjS ↦ not_le_of_gt hjm (hm_eq ▸ Finset.min'_le S j hjS)
    have hltM : f j < M := not_le.mp fun hle ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      hle⟩)
    exact hltM.trans_le hM_le
  refine ⟨hprop k, fun ⟨hle_k, hlt_k⟩ ↦ ?_⟩
  obtain ⟨hle_m, hlt_m⟩ := hprop (firstArgmax f) rfl
  rcases lt_trichotomy (firstArgmax f) k with hmk | hmk | hmk
  · exact absurd (hlt_k _ hmk) (not_lt_of_ge (hle_m k))
  · exact hmk
  · exact absurd (hlt_m _ hmk) (not_lt_of_ge (hle_k _))

/-- `firstArgmax f` achieves at least $f(j)$ for every $j \in \mathrm{Fin}\, N$. -/
theorem apply_le_firstArgmax {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α]
    (f : Fin N → α) (j : Fin N) : f j ≤ f (firstArgmax f) :=
  (firstArgmax_eq_iff.mp rfl).1 j

/-- Measurability of `ω ↦ firstArgmax (F ω)` from measurability of pairwise comparisons. -/
theorem measurable_firstArgmax {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    {N : ℕ} [NeZero N] {F : Ω → Fin N → α}
    (hle : ∀ j k : Fin N, MeasurableSet {ω | F ω j ≤ F ω k}) :
    Measurable (fun ω ↦ firstArgmax (F ω)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : (fun ω ↦ firstArgmax (F ω)) ⁻¹' {k} =
      (⋂ j : Fin N, {ω | F ω j ≤ F ω k}) ∩
        (⋂ j : Fin N, ⋂ (_ : j < k), {ω | F ω k ≤ F ω j}ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, firstArgmax_eq_iff, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hpre]
  exact (MeasurableSet.iInter fun j ↦ hle j k).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hle k j).compl)

/-- **Ordered Random Coding (ORC) encoder** (Eq. (10), `main.tex`, Section V, line 242):
selects $K = \arg\max_{n \in [N]} \{\log \rho_w(\tilde{W}_{\mathbf{U}}[n]) + \tilde{G}_n\}$ with
smallest-index tie-breaking. -/
def orcEncoder {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (g : Fin N → ℝ) : Fin N :=
  firstArgmax (fun i : Fin N ↦ orcScore P Q w (c i) (orderedGumbel g i))

/-- Definitional unfolding of `orcEncoder`. -/
theorem orcEncoder_def {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (g : Fin N → ℝ) :
    orcEncoder P Q w c g =
      firstArgmax (fun i : Fin N ↦ orcScore P Q w (c i) (orderedGumbel g i)) := by rfl

/-- Unordered Gumbel-Max encoder maximizing $\log \rho_w(\tilde{W}_{\mathbf{U}}[n]) + G_n$
(`main.tex`, Section V, line 254). -/
def gumbelMaxEncoder {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (g : Fin N → ℝ) : Fin N :=
  firstArgmax (fun i : Fin N ↦ orcScore P Q w (c i) (g i))

/-- `orcEncoder` maximizes the ORC score across all codebook indices $i \in [N]$. -/
theorem orcScore_le_orcEncoder {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (g : Fin N → ℝ) (i : Fin N) :
    orcScore P Q w (c i) (orderedGumbel g i) ≤
      orcScore P Q w (c (orcEncoder P Q w c g)) (orderedGumbel g (orcEncoder P Q w c g)) := by
  rw [orcEncoder]
  exact apply_le_firstArgmax (fun j ↦ orcScore P Q w (c j) (orderedGumbel g j)) i

/-- Sorting-permutation equivalence between the maximum ORC score on `c ∘ Tuple.sortDesc g` and
the maximum Gumbel-Max score on `c` (`main.tex`, line 254, after Theis & Yosri 2022 Thm. 3.1). -/
theorem max_orcScore_comp_sortDesc_eq {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (g : Fin N → ℝ) :
    (let k := orcEncoder P Q w (c ∘ Tuple.sortDesc g) g
     orcScore P Q w ((c ∘ Tuple.sortDesc g) k) (orderedGumbel g k)) =
      (let j := gumbelMaxEncoder P Q w c g
       orcScore P Q w (c j) (g j)) := by
  dsimp only
  set σ := Tuple.sortDesc g
  apply le_antisymm
  · set k := orcEncoder P Q w (c ∘ σ) g
    have h := apply_le_firstArgmax (fun i ↦ orcScore P Q w (c i) (g i)) (σ k)
    rwa [← gumbelMaxEncoder] at h
  · set j := gumbelMaxEncoder P Q w c g
    have h := orcScore_le_orcEncoder P Q w (c ∘ σ) g (σ.symm j)
    simpa only [orderedGumbel, Function.comp_apply, Equiv.apply_symm_apply, σ] using h

/-- Joint measurability of `(c, g) ↦ orcEncoder P Q w c g` for fixed $w \in \mathcal{W}$. -/
theorem measurable_orcEncoder {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦ orcEncoder P Q w p.1 p.2) :=
  measurable_firstArgmax (measurableSet_orcScore_le P Q w
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i ↦ (measurable_orderedGumbel_apply i).comp measurable_snd))

/-- Joint measurability of `(c, g) ↦ gumbelMaxEncoder P Q w c g` for fixed $w \in \mathcal{W}$. -/
theorem measurable_gumbelMaxEncoder {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦ gumbelMaxEncoder P Q w p.1 p.2) :=
  measurable_firstArgmax (measurableSet_orcScore_le P Q w
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd))

/-- Deterministic coordinate-swap implication underlying ORC rank-monotonicity: if $k < m$ and
`orcEncoder P Q w c g = m`, then swapping codewords $k$ and $m$ yields
`orcEncoder P Q w (c ∘ Equiv.swap k m) g = k`. -/
theorem orcEncoder_comp_swap_eq_of_lt {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    {c : Fin N → W} {g : Fin N → ℝ} {k m : Fin N} (hkm : k < m)
    (hm : orcEncoder P Q w c g = m) :
    orcEncoder P Q w (c ∘ Equiv.swap k m) g = k := by
  rw [orcEncoder] at hm ⊢
  obtain ⟨hle_m, hlt_m⟩ := firstArgmax_eq_iff.mp hm
  have hgk_ge : orderedGumbel g m ≤ orderedGumbel g k := orderedGumbel_antitone g hkm.le
  have hlt_km : orcScore P Q w (c k) (orderedGumbel g k) <
      orcScore P Q w (c m) (orderedGumbel g m) := hlt_m k hkm
  have hsk_ge : orcScore P Q w (c m) (orderedGumbel g m) ≤
      orcScore P Q w ((c ∘ Equiv.swap k m) k) (orderedGumbel g k) := by
    simpa only [Function.comp_apply, Equiv.swap_apply_left] using
      orcScore_mono_g P Q w (c m) hgk_ge
  refine firstArgmax_eq_iff.mpr ⟨fun j ↦ ?_, fun j hjk ↦ ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · by_cases hjm : j = m
      · rw [hjm]
        have hsm_lt : orcScore P Q w ((c ∘ Equiv.swap k m) m) (orderedGumbel g m) <
            orcScore P Q w (c m) (orderedGumbel g m) := by
          simp only [Function.comp_apply, Equiv.swap_apply_right]
          exact (orcScore_mono_g P Q w (c k) hgk_ge).trans_lt hlt_km
        exact (hsm_lt.trans_le hsk_ge).le
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjk hjm]
        exact (hle_m j).trans hsk_ge
  · have hjk_ne : j ≠ k := hjk.ne
    have hjm_ne : j ≠ m := (hjk.trans hkm).ne
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjk_ne hjm_ne]
    exact (hlt_m j (hjk.trans hkm)).trans_le hsk_ge

/-- Marginal law of the ORC index $K_{\mathrm{ORC}} \in \mathrm{Fin}\, N$ under
$Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$ (`main.tex`, Eq. (10)). -/
def orcIndexLaw {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) : Measure (Fin N) :=
  ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).map (fun p ↦ orcEncoder P Q w p.1 p.2)

/-- Definitional unfolding of `orcIndexLaw`. -/
theorem orcIndexLaw_def {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) :
    orcIndexLaw (N := N) P Q w =
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).map
        (fun p ↦ orcEncoder P Q w p.1 p.2) := by rfl

/-- `orcIndexLaw P Q w` is a probability measure whenever `Q` is a probability measure. -/
scoped instance isProbabilityMeasure_orcIndexLaw {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    IsProbabilityMeasure (orcIndexLaw (N := N) P Q w) := by
  rw [orcIndexLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_orcEncoder (N := N) P Q w).aemeasurable).mpr inferInstance

/-- **ORC Index Rank-Monotonicity** (Theis & Yosri 2022, Section 3): under the joint codebook and
Gumbel law $Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$, the selection probability
$k \mapsto \mathbb{P}(K_{\mathrm{ORC}} = k)$ is antitone on `Fin N`. -/
theorem orcIndexProb_antitone {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) :
    Antitone (fun k : Fin N ↦
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).real
        {p : (Fin N → W) × (Fin N → ℝ) | orcEncoder P Q w p.1 p.2 = k}) := by
  intro k m hkm
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · exact le_rfl
  · set M := (codebookMeasure Q N).prod (orcGumbelTupleLaw N)
    let Φ : (Fin N → W) × (Fin N → ℝ) ≃ᵐ (Fin N → W) × (Fin N → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ W) (Equiv.swap k m)).prodCongr
        (MeasurableEquiv.refl (Fin N → ℝ))
    have hpres : MeasurePreserving Φ M M := by
      dsimp only [M, Φ]
      rw [codebookMeasure_def]
      exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ Q)
        (Equiv.swap k m)).prod (MeasurePreserving.id _)
    set Sk := {p : (Fin N → W) × (Fin N → ℝ) | orcEncoder P Q w p.1 p.2 = k}
    set Sm := {p : (Fin N → W) × (Fin N → ℝ) | orcEncoder P Q w p.1 p.2 = m}
    have hSk_meas : MeasurableSet Sk := (measurable_orcEncoder P Q w) (measurableSet_singleton k)
    have hsub : Sm ⊆ Φ ⁻¹' Sk := by
      intro p hp
      change orcEncoder P Q w
        (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ W) (Equiv.swap k m) p.1) p.2 = k
      have hfst : MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ W) (Equiv.swap k m) p.1 =
          p.1 ∘ Equiv.swap k m := by
        ext i
        change Equiv.piCongrLeft (fun _ : Fin N ↦ W) (Equiv.swap k m) p.1 i =
          p.1 (Equiv.swap k m i)
        conv_lhs => rw [← Equiv.swap_apply_self k m i]
        exact Equiv.piCongrLeft_apply_apply _ _ _ _
      rw [hfst]
      exact orcEncoder_comp_swap_eq_of_lt P Q w hlt hp
    calc M.real Sm ≤ M.real (Φ ⁻¹' Sk) := measureReal_mono hsub
      _ = M.real Sk := by
          rw [measureReal_def, measureReal_def, hpres.measure_preimage hSk_meas.nullMeasurableSet]

end ORCEncoder

/-! ### 2. ORC-to-MRC Bridge (`Theis & Yosri 2022`, Theorem 3.1) -/

section ORCBridge

variable {W : Type*} [MeasurableSpace W]

/-- Reordering the random codebook according to `Tuple.sortDesc g` preserves the product law
$Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$. -/
theorem measurePreserving_sortDesc_codebook {N : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun p : (Fin N → W) × (Fin N → ℝ) ↦ (p.1 ∘ Tuple.sortDesc p.2, p.2))
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N))
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) := by
  let Φ : (Fin N → W) × (Fin N → ℝ) → (Fin N → W) × (Fin N → ℝ) :=
    fun p ↦ (p.1 ∘ Tuple.sortDesc p.2, p.2)
  have hcoord : ∀ i : Fin N, Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦
      p.1 (Tuple.sortDesc p.2 i)) := fun i s hs ↦ by
    have hpre : (fun p : (Fin N → W) × (Fin N → ℝ) ↦ p.1 (Tuple.sortDesc p.2 i)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin N),
          (univ ×ˢ {g : Fin N → ℝ | Tuple.sortDesc g = σ}) ∩
            {p : (Fin N → W) × (Fin N → ℝ) | p.1 (σ i) ∈ s} := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Tuple.sortDesc p.2, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ.symm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun σ ↦
      (MeasurableSet.univ.prod (measurableSet_sortDesc_eq σ)).inter
        (((measurable_pi_apply (σ i)).comp measurable_fst) hs)
  have hmeas : Measurable Φ := (measurable_pi_iff.mpr hcoord).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun g ↦ ?_
  set σ := Tuple.sortDesc g
  have hpre_c : (fun c : Fin N → W ↦ (c, g)) ⁻¹' (Φ ⁻¹' s) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ W) σ.symm) ⁻¹'
        ((fun c : Fin N → W ↦ (c, g)) ⁻¹' s) := by
    ext c
    simp only [mem_preimage, Φ]
    have hpi : MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ W) σ.symm c = c ∘ σ := by
      ext i
      change Equiv.piCongrLeft (fun _ : Fin N ↦ W) σ.symm c i = c (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ W) σ.symm c (σ i)
    rw [hpi]
  have hpres := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ Q) σ.symm
  have hs_c : MeasurableSet ((fun c : Fin N → W ↦ (c, g)) ⁻¹' s) := measurable_prodMk_right hs
  rw [hpre_c, codebookMeasure_def, hpres.measure_preimage hs_c.nullMeasurableSet]

/-- Deterministic tie-breaking minimizer on `Fin N`, selecting the smallest index achieving
$\min_{j \in [N]} f(j)$. -/
def firstArgmin {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α] (f : Fin N → α) : Fin N :=
  firstArgmax (OrderDual.toDual ∘ f)

/-- Exact characterization of `firstArgmin`: index $k$ is chosen iff $f(k) \le f(j)$ for all $j$
and $f(k) < f(j)$ for all $j < k$. -/
theorem firstArgmin_eq_iff {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α]
    {f : Fin N → α} {k : Fin N} :
    firstArgmin f = k ↔ (∀ j : Fin N, f k ≤ f j) ∧ (∀ j : Fin N, j < k → f k < f j) := by
  simp only [firstArgmin, firstArgmax_eq_iff, Function.comp_apply, OrderDual.toDual_le_toDual,
    OrderDual.toDual_lt_toDual]

/-- `firstArgmin f` achieves at most $f(j)$ for every $j \in \mathrm{Fin}\, N$. -/
theorem firstArgmin_le_apply {N : ℕ} [NeZero N] {α : Type*} [LinearOrder α]
    (f : Fin N → α) (j : Fin N) : f (firstArgmin f) ≤ f j :=
  (firstArgmin_eq_iff.mp rfl).1 j

private theorem measurable_firstArgmin {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    {N : ℕ} [NeZero N] {F : Ω → Fin N → α}
    (hle : ∀ j k : Fin N, MeasurableSet {ω | F ω j ≤ F ω k}) :
    Measurable (fun ω ↦ firstArgmin (F ω)) :=
  measurable_firstArgmax (F := fun ω i ↦ OrderDual.toDual (F ω i)) fun j k ↦ by
    simpa only [OrderDual.toDual_le_toDual] using hle k j

/-- Exponential race arrival time $e / \rho \in (0, \infty]$ corresponding to Gumbel score
$\log \rho - \log e$, taking value `⊤` ($\infty$) when $\rho = 0$. -/
def expTimeScore (ρ e : ℝ) : WithTop ℝ :=
  if ρ = 0 then ⊤ else ↑(e / ρ)

/-- Definitional unfolding of `expTimeScore`. -/
theorem expTimeScore_def (ρ e : ℝ) :
    expTimeScore ρ e = if ρ = 0 then ⊤ else ↑(e / ρ) := by rfl

/-- Equivalence between `orcScore` under $-\log E$ and `expTimeScore`. -/
theorem orcScore_neg_log_le_iff {ρ₁ ρ₂ e₁ e₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    (if ρ₁ = 0 then (⊥ : WithBot ℝ) else ↑(Real.log ρ₁ + -Real.log e₁)) ≤
        (if ρ₂ = 0 then (⊥ : WithBot ℝ) else ↑(Real.log ρ₂ + -Real.log e₂)) ↔
      expTimeScore ρ₂ e₂ ≤ expTimeScore ρ₁ e₁ := by
  by_cases h1 : ρ₁ = 0 <;> by_cases h2 : ρ₂ = 0
  · simp [expTimeScore, h1, h2]
  · simp [expTimeScore, h1, h2]
  · simp [expTimeScore, h1, h2]
  · have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_ne hρ₁ (Ne.symm h1)
    have hρ₂_pos : 0 < ρ₂ := lt_of_le_of_ne hρ₂ (Ne.symm h2)
    simp only [expTimeScore, h1, h2, ↓reduceIte, WithBot.coe_le_coe, WithTop.coe_le_coe]
    rw [show Real.log ρ₁ + -Real.log e₁ = Real.log (ρ₁ / e₁) by
        rw [Real.log_div hρ₁_pos.ne' he₁.ne']; ring,
      show Real.log ρ₂ + -Real.log e₂ = Real.log (ρ₂ / e₂) by
        rw [Real.log_div hρ₂_pos.ne' he₂.ne']; ring,
      Real.log_le_log_iff (div_pos hρ₁_pos he₁) (div_pos hρ₂_pos he₂),
      div_le_div_iff₀ he₁ he₂, div_le_div_iff₀ hρ₂_pos hρ₁_pos]
    constructor <;> intro h <;> linarith

/-- **Exponential-race characterization of `gumbelMaxEncoder`**: when $G_i = -\log E_i$ with
$E_i > 0$, maximizing $\log \rho_w(\tilde{W}_{\mathbf{U}}[i]) + G_i$ coincides with minimizing
$E_i / \rho_w(\tilde{W}_{\mathbf{U}}[i])$. -/
theorem gumbelMaxEncoder_eq_firstArgmin {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W)
    (w : W) (c : Fin N → W) {e : Fin N → ℝ} (he : ∀ i : Fin N, 0 < e i) :
    gumbelMaxEncoder P Q w c (fun i ↦ -Real.log (e i)) =
      firstArgmin (fun i ↦ expTimeScore (rnDensity P Q w (c i)) (e i)) := by
  rw [gumbelMaxEncoder]
  have hle : ∀ j k : Fin N,
      orcScore P Q w (c j) (-Real.log (e j)) ≤ orcScore P Q w (c k) (-Real.log (e k)) ↔
        expTimeScore (rnDensity P Q w (c k)) (e k) ≤
          expTimeScore (rnDensity P Q w (c j)) (e j) := fun j k ↦ by
    simpa only [orcScore] using orcScore_neg_log_le_iff
      (rnDensity_nonneg P Q w (c j)) (rnDensity_nonneg P Q w (c k)) (he j) (he k)
  have hlt : ∀ j k : Fin N,
      orcScore P Q w (c j) (-Real.log (e j)) < orcScore P Q w (c k) (-Real.log (e k)) ↔
        expTimeScore (rnDensity P Q w (c k)) (e k) <
          expTimeScore (rnDensity P Q w (c j)) (e j) := fun j k ↦ by
    simp only [lt_iff_not_ge, hle k j]
  obtain ⟨h1, h2⟩ := firstArgmin_eq_iff.mp (rfl : firstArgmin
    (fun i ↦ expTimeScore (rnDensity P Q w (c i)) (e i)) = _)
  exact firstArgmax_eq_iff.mpr ⟨fun j ↦ (hle j _).mpr (h1 j), fun j hj ↦ (hlt j _).mpr (h2 j hj)⟩

private lemma expTimeScore_le_iff {N : ℕ} {ρ : Fin N → ℝ} {e : Fin N → ℝ} (j k : Fin N) :
    expTimeScore (ρ j) (e j) ≤ expTimeScore (ρ k) (e k) ↔
      ρ k = 0 ∨ (ρ j ≠ 0 ∧ e j / ρ j ≤ e k / ρ k) := by
  rw [expTimeScore, expTimeScore]
  split_ifs with hj hk hk
  · simp [hj, hk]
  · simp [hj, hk]
  · simp [hj, hk]
  · simp only [WithTop.coe_le_coe, hk, false_or, hj, ne_eq, not_false_eq_true, true_and]

private lemma measurable_firstArgmin_expTimeScore {N : ℕ} [NeZero N] (ρ : Fin N → ℝ) :
    Measurable (fun e : Fin N → ℝ ↦ firstArgmin (fun i ↦ expTimeScore (ρ i) (e i))) := by
  refine measurable_firstArgmin fun j k ↦ ?_
  have heq : {e : Fin N → ℝ | expTimeScore (ρ j) (e j) ≤ expTimeScore (ρ k) (e k)} =
      {e | ρ k = 0} ∪ ({e | ρ j ≠ 0} ∩ {e | e j / ρ j ≤ e k / ρ k}) := by
    ext e; simp only [mem_ofPred_eq, expTimeScore_le_iff, mem_union, mem_inter_iff]
  rw [heq]
  exact (MeasurableSet.const _).union ((MeasurableSet.const _).inter
    (measurableSet_le (f := fun e : Fin N → ℝ ↦ e j / ρ j) (g := fun e : Fin N → ℝ ↦ e k / ρ k)
      (by fun_prop) (by fun_prop)))

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) = a⁻¹ := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have h1 : (1 : ℝ) = ∫ x, (1 : ℝ) ∂(expMeasure a) := by simp
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi ha] at h1
  simp only [smul_eq_mul, mul_one, integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Standard exponential product vectors have strictly positive coordinates almost surely. -/
theorem expRace_ae_pos {N : ℕ} :
    ∀ᵐ e ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1), ∀ i : Fin N, 0 < e i := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ae_all_iff.mpr fun i ↦ (MeasureTheory.measurePreserving_eval
    (fun _ : Fin N ↦ expMeasure 1) i).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

private lemma setIntegral_map_invariant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {Φ : α → β} (hpres : MeasurePreserving Φ μ ν)
    {S : Set β} (hS : MeasurableSet S) {S' : Set α} (hpre : Φ ⁻¹' S = S') {g : β → ℝ}
    (hg : Measurable g) :
    ∫ x in S, g x ∂ν = ∫ y in S', g (Φ y) ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator (hpre ▸ hpres.measurable hS)]
  conv_lhs => rw [show ν = μ.map Φ from hpres.map_eq.symm]
  rw [integral_map hpres.measurable.aemeasurable (hg.indicator hS).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ S'
  · have hΦ : Φ y ∈ S := by rwa [← hpre] at hy
    rw [indicator_of_mem hΦ, indicator_of_mem hy]
  · have hΦ : Φ y ∉ S := by rwa [← hpre] at hy
    rw [indicator_of_notMem hΦ, indicator_of_notMem hy]

private lemma orcEncoder_comp_sortDesc_eq_symm_of_strict {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) (w : W) (c : Fin N → W) (g : Fin N → ℝ) (j : Fin N)
    (hlt : ∀ i : Fin N, i ≠ j → orcScore P Q w (c i) (g i) < orcScore P Q w (c j) (g j)) :
    orcEncoder P Q w (c ∘ Tuple.sortDesc g) g = (Tuple.sortDesc g).symm j := by
  set σ := Tuple.sortDesc g
  have hσ_eq : Tuple.sortDesc g = σ := rfl
  rw [orcEncoder]
  refine firstArgmax_eq_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hkj : k = σ.symm j
    · rw [hkj]
    · have hne : σ k ≠ j := fun h ↦ hkj (by rw [← h, Equiv.symm_apply_apply])
      simp only [Function.comp_apply, orderedGumbel, hσ_eq, Equiv.apply_symm_apply]
      exact (hlt (σ k) hne).le
  · have hne : σ k ≠ j := fun h ↦ hk.ne (by rw [← h, Equiv.symm_apply_apply])
    simp only [Function.comp_apply, orderedGumbel, hσ_eq, Equiv.apply_symm_apply]
    exact (hlt (σ k) hne)

private lemma expRace_prob_succ {m : ℕ} {ρ : Fin (m + 1) → ℝ} (hρ_nn : ∀ i, 0 ≤ ρ i)
    (hρ_sum : ∑ i : Fin (m + 1), ρ i ≠ 0) (j : Fin (m + 1)) :
    (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).real
        {e : Fin (m + 1) → ℝ | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = j} =
      ρ j / ∑ i : Fin (m + 1), ρ i := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1
  have hsum_pos : 0 < ∑ i : Fin (m + 1), ρ i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hρ_nn i) (Ne.symm hρ_sum)
  have hge : ∀ k : Fin (m + 1), ρ k / ∑ i : Fin (m + 1), ρ i ≤
      E.real {e | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = k} := fun k ↦ by
    by_cases hk0 : ρ k = 0
    · rw [hk0, zero_div]; exact measureReal_nonneg
    · have hk_pos : 0 < ρ k := lt_of_le_of_ne (hρ_nn k) (Ne.symm hk0)
      let Sk : Set (Fin (m + 1) → ℝ) :=
        {e | (∀ i, 0 < e i) ∧ ∀ i ≠ k, ρ i ≠ 0 → e k / ρ k < e i / ρ i}
      have hSk_sub : Sk ⊆ {e | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = k} := by
        rintro e ⟨_, he_lt⟩
        refine firstArgmin_eq_iff.mpr ⟨fun i ↦ ?_, fun i hik ↦ ?_⟩
        · by_cases hik : i = k
          · rw [hik]
          · by_cases hi0 : ρ i = 0
            · simp [expTimeScore, hk0, hi0]
            · simp only [expTimeScore, hk0, hi0, ↓reduceIte, WithTop.coe_le_coe]
              exact (he_lt i hik hi0).le
        · by_cases hi0 : ρ i = 0
          · simp [expTimeScore, hk0, hi0]
          · simp only [expTimeScore, hk0, hi0, ↓reduceIte, WithTop.coe_lt_coe]
            exact he_lt i hik.ne hi0
      let Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
      let E' := Measure.pi fun _ : Fin m ↦ expMeasure 1
      have hpres := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ expMeasure 1) k
      have hSk_meas : MeasurableSet Sk := by
        have heq : Sk = (⋂ i, {e : Fin (m + 1) → ℝ | 0 < e i}) ∩
            (⋂ i, ⋂ (_ : i ≠ k), ⋂ (_ : ρ i ≠ 0),
              {e : Fin (m + 1) → ℝ | e k / ρ k < e i / ρ i}) := by ext e; simp [Sk]
        rw [heq]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
          (measurable_pi_apply i)).inter (MeasurableSet.iInter fun i ↦
          MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
            (f := fun e : Fin (m + 1) → ℝ ↦ e k / ρ k)
            (g := fun e : Fin (m + 1) → ℝ ↦ e i / ρ i) (by fun_prop) (by fun_prop))
      let T : Set (ℝ × (Fin m → ℝ)) :=
        {p | 0 < p.1 ∧ ∀ i : Fin m, ρ (k.succAbove i) * (p.1 / ρ k) < p.2 i}
      have hpre : Φ.symm ⁻¹' Sk = T := by
        ext ⟨t, e'⟩
        simp only [mem_preimage, Sk, T, mem_ofPred_eq]
        constructor
        · rintro ⟨hpos, hlt⟩
          refine ⟨by simpa [Φ] using hpos k, fun i ↦ ?_⟩
          by_cases hi0 : ρ (k.succAbove i) = 0
          · simpa [hi0, Φ] using hpos (k.succAbove i)
          · have hρi_pos : 0 < ρ (k.succAbove i) := lt_of_le_of_ne (hρ_nn _) (Ne.symm hi0)
            have hlt_i := hlt (k.succAbove i) (Fin.succAbove_ne k i) hi0
            simp only [Φ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt_i
            rw [mul_comm]; exact (lt_div_iff₀ hρi_pos).mp hlt_i
        · rintro ⟨ht, hgt⟩
          have hpos : ∀ i : Fin (m + 1), 0 < (Φ.symm (t, e')) i := fun i ↦ by
            by_cases hik : i = k
            · subst hik; simpa [Φ] using ht
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
              simp only [Φ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                Fin.insertNth_apply_succAbove]
              exact (mul_nonneg (hρ_nn _) (div_nonneg ht.le hk_pos.le)).trans_lt (hgt i')
          refine ⟨hpos, fun i hik hi0 ↦ ?_⟩
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
          have hρi_pos : 0 < ρ (k.succAbove i') := lt_of_le_of_ne (hρ_nn _) (Ne.symm hi0)
          simp only [Φ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [lt_div_iff₀ hρi_pos, mul_comm]; exact hgt i'
      have hT_meas : MeasurableSet T := by
        have heq : T = {p : ℝ × (Fin m → ℝ) | 0 < p.1} ∩
            ⋂ i : Fin m, {p : ℝ × (Fin m → ℝ) | ρ (k.succAbove i) * (p.1 / ρ k) < p.2 i} := by
          ext p; simp [T]
        rw [heq]
        exact (measurableSet_lt measurable_const measurable_fst).inter
          (MeasurableSet.iInter fun i ↦ measurableSet_lt
            (f := fun p : ℝ × (Fin m → ℝ) ↦ ρ (k.succAbove i) * (p.1 / ρ k))
            (g := fun p : ℝ × (Fin m → ℝ) ↦ p.2 i) (by fun_prop) (by fun_prop))
      have hmeas_E : E Sk = ∫⁻ t, E' (Prod.mk t ⁻¹' T) ∂(expMeasure 1) := by
        rw [(hpres.symm.measure_preimage hSk_meas.nullMeasurableSet).symm, hpre,
          Measure.prod_apply hT_meas]
      have hinner : ∀ t : ℝ, 0 < t →
          E' (Prod.mk t ⁻¹' T) =
            ENNReal.ofReal (Real.exp (-((∑ i : Fin m, ρ (k.succAbove i)) * (t / ρ k)))) := by
        intro t ht
        have hpi : Prod.mk t ⁻¹' T =
            Set.pi Set.univ fun i : Fin m ↦ Ioi (ρ (k.succAbove i) * (t / ρ k)) := by
          ext e'; simp [T, ht]
        rw [hpi]; dsimp only [E']; rw [Measure.pi_pi]
        have hterm : ∀ i : Fin m,
            expMeasure 1 (Ioi (ρ (k.succAbove i) * (t / ρ k))) =
              ENNReal.ofReal (Real.exp (-(ρ (k.succAbove i) * (t / ρ k)))) := fun i ↦ by
          have hnn : 0 ≤ ρ (k.succAbove i) * (t / ρ k) :=
            mul_nonneg (hρ_nn _) (div_nonneg ht.le hk_pos.le)
          rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one, one_mul,
            ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hsum_rest : (∑ i : Fin m, ρ (k.succAbove i)) = (∑ i : Fin (m + 1), ρ i) - ρ k := by
        have hsplit := Fin.sum_univ_succAbove (fun i : Fin (m + 1) ↦ ρ i) k; linarith
      let g : ℝ → ℝ := fun t ↦ if 0 < t then
        Real.exp (-((∑ i : Fin m, ρ (k.succAbove i)) * (t / ρ k))) else 0
      have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by dsimp [g]; split_ifs <;> positivity
      have hg_int : Integrable g (expMeasure 1) :=
        Integrable.of_mem_Icc 0 1
          (Measurable.ite measurableSet_Ioi
            (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.div_const _)).neg))
            measurable_const).aemeasurable
          (ae_of_all _ fun t ↦ ⟨hg_nn t, by
            dsimp [g]; split_ifs with ht
            · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
                (Finset.sum_nonneg fun i _ ↦ hρ_nn _) (div_nonneg ht.le hk_pos.le)))
            · exact zero_le_one⟩)
      have hlint_eq : E Sk = ENNReal.ofReal (ρ k / ∑ i : Fin (m + 1), ρ i) := by
        have h1 : E Sk = ∫⁻ t, ENNReal.ofReal (g t) ∂(expMeasure 1) := by
          rw [hmeas_E]; refine lintegral_congr_ae ?_
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t ht
          rw [hinner t ht]; simp [g, ht]
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
          TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
        congr 1
        have hfun : EqOn (fun t ↦ (1 * Real.exp (-(1 * t))) • g t)
            (fun t ↦ Real.exp (-(((∑ i : Fin (m + 1), ρ i) / ρ k) * t))) (Ioi 0) := by
          intro t ht
          simp only [smul_eq_mul, one_mul, g,
            ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp ht) h), ← Real.exp_add]
          congr 1; rw [hsum_rest]; field_simp [hk_pos.ne']; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hfun,
          integral_Ioi_exp_neg_mul (div_pos hsum_pos hk_pos), inv_div]
      have hSk_real : E.real Sk = ρ k / ∑ i : Fin (m + 1), ρ i := by
        rw [measureReal_def, hlint_eq, ENNReal.toReal_ofReal (div_nonneg (hρ_nn k) hsum_pos.le)]
      exact hSk_real.symm.trans_le (measureReal_mono hSk_sub)
  have hsum_lhs : ∑ k : Fin (m + 1), ρ k / ∑ i : Fin (m + 1), ρ i = 1 := by
    rw [← Finset.sum_div, div_self hρ_sum]
  have hsum_rhs : ∑ k : Fin (m + 1),
      E.real {e : Fin (m + 1) → ℝ | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = k} = 1 := by
    have huniv : (univ : Set (Fin (m + 1) → ℝ)) =
        ⋃ k : Fin (m + 1), {e | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = k} := by
      ext e; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (m + 1) ↦
        {e : Fin (m + 1) → ℝ | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = k}) := by
      intro a b hab; rw [Function.onFun, Set.disjoint_iff]
      rintro e ⟨ha, hb⟩; exact hab (ha.symm.trans hb)
    have hsum_m := measureReal_iUnion_fintype (μ := E) hdisj
      (fun k ↦ (measurable_firstArgmin_expTimeScore ρ) (measurableSet_singleton k))
      (fun k ↦ measure_ne_top E _)
    rw [← huniv, probReal_univ] at hsum_m; exact hsum_m.symm
  exact ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hge k).mp (hsum_lhs.trans hsum_rhs.symm)
    j (Finset.mem_univ j)).symm

/-- For fixed density vector $\rho$ with $\sum_i \rho_i \ne 0$, the exponential race
$\arg\min_i (E_i / \rho_i)$ selects index $j$ with probability $\rho_j / \sum_i \rho_i$. -/
theorem expRace_prob_eq {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (hρ_nn : ∀ i, 0 ≤ ρ i)
    (hρ_sum : ∑ i : Fin N, ρ i ≠ 0) (j : Fin N) :
    (Measure.pi fun _ : Fin N ↦ expMeasure 1).real
        {e : Fin N → ℝ | firstArgmin (fun i ↦ expTimeScore (ρ i) (e i)) = j} =
      ρ j / ∑ i : Fin N, ρ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact expRace_prob_succ hρ_nn hρ_sum j

/-- Exponential race ratios $e_i / \rho_i$ for nonzero weights $\rho_i \ne 0$ are distinct
and coordinates $e_i$ are strictly positive almost surely. -/
theorem ae_expRace_distinct_and_pos {N : ℕ} (ρ : Fin N → ℝ) :
    ∀ᵐ e ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1),
      (∀ i : Fin N, 0 < e i) ∧
        ∀ i j : Fin N, i ≠ j → ρ i ≠ 0 → ρ j ≠ 0 → e i / ρ i ≠ e j / ρ j := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine expRace_ae_pos.and ?_
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_iff]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hi0 : ρ i = 0
    · simp [hi0]
    · by_cases hj0 : ρ j = 0
      · simp [hj0]
      · have hN0 : N ≠ 0 := by rintro rfl; exact Fin.elim0 i
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        let Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
        have hpres := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ expMeasure 1) i
        have hset_eq : {e : Fin (m + 1) → ℝ |
              ¬ (i ≠ j → ρ i ≠ 0 → ρ j ≠ 0 → e i / ρ i ≠ e j / ρ j)} =
            {e | e i / ρ i = e j / ρ j} := by ext e; simp [hij, hi0, hj0]
        have hset : MeasurableSet {e : Fin (m + 1) → ℝ |
            ¬ (i ≠ j → ρ i ≠ 0 → ρ j ≠ 0 → e i / ρ i ≠ e j / ρ j)} :=
          hset_eq ▸ measurableSet_eq_fun (f := fun e : Fin (m + 1) → ℝ ↦ e i / ρ i)
            (g := fun e : Fin (m + 1) → ℝ ↦ e j / ρ j) (by fun_prop) (by fun_prop)
        rw [← hpres.symm.measure_preimage hset.nullMeasurableSet]
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        have hpre : Φ.symm ⁻¹' {e : Fin (m + 1) → ℝ |
              ¬ (i ≠ j → ρ i ≠ 0 → ρ j ≠ 0 → e i / ρ i ≠ e j / ρ j)} =
            {p : ℝ × (Fin m → ℝ) | p.1 = (ρ i / ρ j) * p.2 j'} := by
          ext ⟨t, e'⟩
          simp only [mem_preimage, mem_ofPred_eq, not_imp, not_ne_iff, Φ,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same]
          rw [show (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) i t e') j = e' j' by
            rw [← hj', Fin.insertNth_apply_succAbove]]
          constructor
          · rintro ⟨_, _, _, h⟩; rw [div_eq_div_iff hi0 hj0] at h; field_simp [hj0]; linarith
          · intro h; refine ⟨hij, hi0, hj0, ?_⟩
            rw [div_eq_div_iff hi0 hj0]; field_simp [hj0] at h; linarith
        have hm_eq : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = (ρ i / ρ j) * p.2 j'} :=
          measurableSet_eq_fun measurable_fst
            (measurable_const.mul ((measurable_pi_apply j').comp measurable_snd))
        rw [hpre, Measure.prod_apply_symm hm_eq]
        refine lintegral_eq_zero_iff' (measurable_measure_prodMk_right hm_eq).aemeasurable |>.mpr
          (ae_of_all _ fun e' ↦ ?_)
        have heq : (fun t ↦ (t, e')) ⁻¹'
            {p : ℝ × (Fin m → ℝ) | p.1 = (ρ i / ρ j) * p.2 j'} =
            {(ρ i / ρ j) * e' j'} := by ext t; simp
        change (expMeasure 1) ((fun t ↦ (t, e')) ⁻¹'
          {p : ℝ × (Fin m → ℝ) | p.1 = (ρ i / ρ j) * p.2 j'}) = 0
        rw [heq, measure_singleton]

private lemma measurable_apply_index {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {N : ℕ} {c : Ω → Fin N → W} (hc : ∀ k, Measurable (fun ω ↦ c ω k))
    {K : Ω → Fin N} (hK : Measurable K) {f : W → α} (hf : Measurable f) :
    Measurable (fun ω ↦ f (c ω (K ω))) := by
  intro s hs
  have hpre : (fun ω ↦ f (c ω (K ω))) ⁻¹' s =
      ⋃ k : Fin N, ({ω | K ω = k} ∩ {ω | f (c ω k) ∈ s}) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨K ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hK (measurableSet_singleton k)).inter ((hf.comp (hc k)) hs)

private lemma measurable_apply_index_tuple {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {N : ℕ} {c : Ω → Fin N → W} (hc : ∀ k, Measurable (fun ω ↦ c ω k))
    {K : Ω → Fin N} (hK : Measurable K) {F : (Fin N → W) → Fin N → α}
    (hF : ∀ k : Fin N, Measurable (fun c' : Fin N → W ↦ F c' k)) :
    Measurable (fun ω ↦ F (c ω) (K ω)) := by
  intro s hs
  have hc_pi : Measurable c := measurable_pi_iff.mpr hc
  have hpre : (fun ω ↦ F (c ω) (K ω)) ⁻¹' s =
      ⋃ k : Fin N, ({ω | K ω = k} ∩ {ω | F (c ω) k ∈ s}) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨K ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (hK (measurableSet_singleton k)).inter (((hF k).comp hc_pi) hs)

/-- `orcGumbelTupleLaw N` equals the pushforward of i.i.d. $\mathrm{Exp}(1)$ variables
under $e \mapsto (-\log e_i)_{i \in [N]}$. -/
theorem orcGumbelTupleLaw_eq_map_exp (N : ℕ) :
    orcGumbelTupleLaw N =
      (Measure.pi fun _ : Fin N ↦ expMeasure 1).map (fun e i ↦ -Real.log (e i)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [orcGumbelTupleLaw, orcGumbelLaw, TauCeti.Probability.gumbelMeasure_of_pos zero_lt_one 0]
  simp only [zero_sub, one_mul]
  exact (Measure.pi_map_pi (f := fun (_ : Fin N) (e : ℝ) ↦ -Real.log e)
    (fun _ ↦ (measurable_neg.comp Real.measurable_log).aemeasurable)).symm

/-- **Generalized Permutation-Equivariant ORC-to-MRC Integral Identity**
(`Theis & Yosri 2022`, Theorem 3.1): for any bounded measurable permutation-equivariant
observable $F : (\mathrm{Fin}\, N \to \mathcal{W}) \to \mathrm{Fin}\, N \to \mathbb{R}$,
the expected value of $F(\tilde{W}_{\mathbf{U}}, K_{\mathrm{ORC}})$ under
$Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$ equals the expectation of the
MRC conditional expectation over $Q^{\otimes N}$ (defaulting to $F(\tilde{W}_{\mathbf{U}}, 0)$
when $\sum_i \rho_w(\tilde{W}_{\mathbf{U}}[i]) = 0$). -/
theorem integral_orcEncoder_permEquiv_eq_mrcExpectation {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) {F : (Fin N → W) → Fin N → ℝ}
    (hF_meas : ∀ k : Fin N, Measurable (fun c : Fin N → W ↦ F c k))
    (hF_bdd : ∃ C : ℝ, ∀ (c : Fin N → W) (k : Fin N), |F c k| ≤ C)
    (hF_perm : ∀ (c : Fin N → W) (σ : Equiv.Perm (Fin N)) (k : Fin N),
      F (c ∘ σ) k = F c (σ k)) :
    ∫ p : (Fin N → W) × (Fin N → ℝ), F p.1 (orcEncoder P Q w p.1 p.2)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) =
      ∫ c : Fin N → W,
        (if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then F c 0
         else mrcExpectation P Q w c (F c)) ∂(codebookMeasure Q N) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨C, hC⟩ := hF_bdd
  set M_G := (codebookMeasure Q N).prod (orcGumbelTupleLaw N)
  set M_E := (codebookMeasure Q N).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1)
  have hF_orc_meas : Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦
      F p.1 (orcEncoder P Q w p.1 p.2)) :=
    measurable_apply_index_tuple (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (measurable_orcEncoder P Q w) hF_meas
  let B₀ : Set (Fin N → W) := {c | ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0}
  have hB₀_meas : MeasurableSet B₀ :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_rnDensity P Q w).comp (measurable_pi_apply i))
      (measurableSet_singleton 0)).compl
  have hB_meas : MeasurableSet (B₀ ×ˢ (univ : Set (Fin N → ℝ))) :=
    hB₀_meas.prod MeasurableSet.univ
  have hsplit := integral_add_compl hB_meas
    (Integrable.of_mem_Icc (μ := M_G) (-C) C hF_orc_meas.aemeasurable
      (ae_of_all _ fun p ↦ abs_le.mp (hC _ _)))
  rw [show (B₀ ×ˢ (univ : Set (Fin N → ℝ)))ᶜ = B₀ᶜ ×ˢ univ by ext ⟨c, g⟩; simp] at hsplit
  have hzero_term : ∫ p in B₀ᶜ ×ˢ univ, F p.1 (orcEncoder P Q w p.1 p.2) ∂M_G =
      ∫ c in B₀ᶜ, F c 0 ∂(codebookMeasure Q N) := by
    have hcongr : EqOn (fun p : (Fin N → W) × (Fin N → ℝ) ↦ F p.1 (orcEncoder P Q w p.1 p.2))
        (fun p ↦ F p.1 0) (B₀ᶜ ×ˢ univ) := by
      rintro ⟨c, g⟩ ⟨hc, _⟩
      simp only [B₀, mem_compl_iff, mem_ofPred_eq, not_not] at hc
      have hρ0 : ∀ i : Fin N, rnDensity P Q w (c i) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ rnDensity_nonneg P Q w (c j)).mp hc i
          (Finset.mem_univ i)
      have horc0 : orcEncoder P Q w c g = 0 := by
        rw [orcEncoder]; refine firstArgmax_eq_iff.mpr ⟨fun j ↦ by simp [orcScore, hρ0],
          fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
      change F c (orcEncoder P Q w c g) = F c 0; rw [horc0]
    rw [setIntegral_congr_fun (hB₀_meas.compl.prod MeasurableSet.univ) hcongr]
    dsimp only [M_G]
    rw [setIntegral_prod (fun p : (Fin N → W) × (Fin N → ℝ) ↦ F p.1 0)
      (Integrable.of_mem_Icc (-C) C
        (((hF_meas 0).comp measurable_fst).aemeasurable)
        (ae_of_all _ fun p ↦ abs_le.mp (hC _ _))).integrableOn]
    simp [probReal_univ]
  let Φ : (Fin N → W) × (Fin N → ℝ) → (Fin N → W) × (Fin N → ℝ) :=
    fun p ↦ (p.1 ∘ Tuple.sortDesc p.2, p.2)
  have hpres := measurePreserving_sortDesc_codebook (N := N) Q
  let logNeg : (Fin N → ℝ) → (Fin N → ℝ) := fun e i ↦ -Real.log (e i)
  have hlogNeg_meas : Measurable logNeg :=
    measurable_pi_iff.mpr fun i ↦ (Real.measurable_log.comp (measurable_pi_apply i)).neg
  have hpres_log : MeasurePreserving (Prod.map id logNeg) M_E M_G :=
    (MeasurePreserving.id _).prod ⟨hlogNeg_meas, (orcGumbelTupleLaw_eq_map_exp N).symm⟩
  have hpos_term : ∫ p in B₀ ×ˢ univ, F p.1 (orcEncoder P Q w p.1 p.2) ∂M_G =
      ∫ c in B₀, mrcExpectation P Q w c (F c) ∂(codebookMeasure Q N) := by
    have hpre_B : Φ ⁻¹' (B₀ ×ˢ univ) = B₀ ×ˢ univ := by
      ext ⟨c, g⟩; simp only [mem_preimage, mem_prod, mem_univ, and_true, B₀, mem_ofPred_eq, Φ]
      change ∑ i : Fin N, rnDensity P Q w (c (Tuple.sortDesc g i)) ≠ 0 ↔
        ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0
      rw [Equiv.sum_comp (Tuple.sortDesc g) (fun i ↦ rnDensity P Q w (c i))]
    have hpre_log : Prod.map id logNeg ⁻¹' (B₀ ×ˢ univ) = B₀ ×ˢ univ := by
      ext ⟨c, e⟩; simp [Prod.map]
    rw [setIntegral_map_invariant hpres hB_meas hpre_B hF_orc_meas]
    dsimp only [Φ]
    rw [show (codebookMeasure Q N).prod (orcGumbelTupleLaw N) = M_G from rfl,
      setIntegral_map_invariant hpres_log hB_meas hpre_log
        (g := fun p : (Fin N → W) × (Fin N → ℝ) ↦ F (p.1 ∘ Tuple.sortDesc p.2)
          (orcEncoder P Q w (p.1 ∘ Tuple.sortDesc p.2) p.2))
        (hF_orc_meas.comp hpres.measurable)]
    dsimp only [M_E]
    simp only [Prod.map, id_eq]
    rw [setIntegral_prod (fun p : (Fin N → W) × (Fin N → ℝ) ↦
        F (p.1 ∘ Tuple.sortDesc (logNeg p.2))
          (orcEncoder P Q w (p.1 ∘ Tuple.sortDesc (logNeg p.2)) (logNeg p.2)))
      (Integrable.of_mem_Icc (μ :=
        (codebookMeasure Q N).prod (Measure.pi fun _ : Fin N ↦ expMeasure 1))
        (-C) C (hF_orc_meas.comp (hpres.measurable.comp hpres_log.measurable)).aemeasurable
        (ae_of_all _ fun p ↦ abs_le.mp (hC _ _))).integrableOn]
    refine setIntegral_congr_fun hB₀_meas fun c hc ↦ ?_
    simp only [setIntegral_univ]
    have hc_sum : ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0 := hc
    let ρ : Fin N → ℝ := fun i ↦ rnDensity P Q w (c i)
    let Jfun : (Fin N → ℝ) → Fin N := fun e ↦ firstArgmin (fun i ↦ expTimeScore (ρ i) (e i))
    have hJ_meas : Measurable Jfun := measurable_firstArgmin_expTimeScore ρ
    have hae_eq : ∀ᵐ e ∂(Measure.pi fun _ : Fin N ↦ expMeasure 1),
        F (c ∘ Tuple.sortDesc (logNeg e))
          (orcEncoder P Q w (c ∘ Tuple.sortDesc (logNeg e)) (logNeg e)) =
          F c (Jfun e) := by
      filter_upwards [ae_expRace_distinct_and_pos ρ] with e ⟨he_pos, he_dist⟩
      set g := logNeg e; set σ := Tuple.sortDesc g; set j := Jfun e
      have hj_rho : ρ j ≠ 0 := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_sum
        intro hj0
        have hle := firstArgmin_le_apply (fun i ↦ expTimeScore (ρ i) (e i)) i₀
        have hi₀' : ρ i₀ ≠ 0 := hi₀
        change expTimeScore (ρ j) (e j) ≤ expTimeScore (ρ i₀) (e i₀) at hle
        simp [expTimeScore, hj0, hi₀'] at hle
      have hscore_lt : ∀ i : Fin N, i ≠ j →
          orcScore P Q w (c i) (g i) < orcScore P Q w (c j) (g j) := fun i hij ↦ by
        by_cases hi0 : ρ i = 0
        · dsimp only [ρ] at hi0 hj_rho; simp [orcScore, hi0, hj_rho]
        · have hle := firstArgmin_le_apply (fun l ↦ expTimeScore (ρ l) (e l)) i
          change expTimeScore (ρ j) (e j) ≤ expTimeScore (ρ i) (e i) at hle
          simp only [expTimeScore, hj_rho, hi0, ↓reduceIte, WithTop.coe_le_coe] at hle
          have hlt := lt_of_le_of_ne hle ((he_dist i j hij hi0 hj_rho).symm)
          have hle_iff := orcScore_neg_log_le_iff (rnDensity_nonneg P Q w (c j))
            (rnDensity_nonneg P Q w (c i)) (he_pos j) (he_pos i)
          rw [← not_le]; intro hle'
          have hle'' : orcScore P Q w (c j) (g j) ≤ orcScore P Q w (c i) (g i) := hle'
          simp only [orcScore, g, logNeg] at hle''
          have h2 := hle_iff.mp hle''
          dsimp only [ρ] at hi0 hj_rho
          simp only [expTimeScore, hi0, hj_rho, ↓reduceIte, WithTop.coe_le_coe] at h2
          linarith
      rw [orcEncoder_comp_sortDesc_eq_symm_of_strict P Q w c g j hscore_lt,
        hF_perm, Equiv.apply_symm_apply]
    rw [integral_congr_ae hae_eq,
      (integral_map hJ_meas.aemeasurable (f := fun k : Fin N ↦ F c k)
        measurable_from_top.aestronglyMeasurable).symm]
    have hprob_map : IsProbabilityMeasure ((Measure.pi fun _ : Fin N ↦ expMeasure 1).map Jfun) :=
      (Measure.isProbabilityMeasure_map_iff hJ_meas.aemeasurable).mpr inferInstance
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    trans (∑ k : Fin N, F c k * rnDensity P Q w (c k)) / ∑ i : Fin N, rnDensity P Q w (c i)
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmeas_k : ((Measure.pi fun _ : Fin N ↦ expMeasure 1).map Jfun).real {k} =
          (Measure.pi fun _ : Fin N ↦ expMeasure 1).real {e | Jfun e = k} := by
        rw [measureReal_def, measureReal_def, Measure.map_apply hJ_meas (measurableSet_singleton k)]
        rfl
      rw [hmeas_k, expRace_prob_eq (fun i ↦ rnDensity_nonneg P Q w (c i)) hc_sum k]; ring
    · rw [mrcExpectation_def]
  rw [← hsplit, hzero_term, hpos_term]
  have hB₀_compl_meas : MeasurableSet {c : Fin N → W | ∑ i : Fin N, rnDensity P Q w (c i) = 0} :=
    (show B₀ᶜ = {c : Fin N → W | ∑ i : Fin N, rnDensity P Q w (c i) = 0} by
      ext c; simp [B₀]) ▸ hB₀_meas.compl
  have hrhs_meas : Measurable (fun c : Fin N → W ↦
      if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then F c 0
      else mrcExpectation P Q w c (F c)) := by
    simp_rw [mrcExpectation_def]
    exact Measurable.ite hB₀_compl_meas (hF_meas 0)
      ((Finset.measurable_sum Finset.univ fun k _ ↦ (hF_meas k).mul
        ((measurable_rnDensity P Q w).comp (measurable_pi_apply k))).div
        (Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_rnDensity P Q w).comp (measurable_pi_apply k)))
  have hrhs_int : Integrable (fun c : Fin N → W ↦
      if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then F c 0
      else mrcExpectation P Q w c (F c)) (codebookMeasure Q N) := by
    refine Integrable.of_mem_Icc (-C) C hrhs_meas.aemeasurable (ae_of_all _ fun c ↦ ?_)
    split_ifs with h0
    · exact abs_le.mp (hC _ _)
    · have hmrc_bd : |mrcExpectation P Q w c (F c)| ≤ C := abs_le.mpr
        ⟨(mrcExpectation_const P Q w c (-C) h0).symm.trans_le
            (mrcExpectation_mono P Q w c fun k ↦ (abs_le.mp (hC c k)).1),
          (mrcExpectation_mono P Q w c fun k ↦ (abs_le.mp (hC c k)).2).trans_eq
            (mrcExpectation_const P Q w c C h0)⟩
      exact abs_le.mp hmrc_bd
  rw [← integral_add_compl hB₀_meas.compl hrhs_int, compl_compl]
  have hc1 : EqOn (fun c : Fin N → W ↦
        if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then F c 0
        else mrcExpectation P Q w c (F c))
      (fun c ↦ F c 0) B₀ᶜ := fun c hc ↦ by
    simp only [B₀, mem_compl_iff, mem_ofPred_eq, not_not] at hc; simp [hc]
  have hc2 : EqOn (fun c : Fin N → W ↦
        if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then F c 0
        else mrcExpectation P Q w c (F c))
      (fun c ↦ mrcExpectation P Q w c (F c)) B₀ := fun c hc ↦ by
    have hc' : ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0 := hc; simp [hc']
  rw [setIntegral_congr_fun hB₀_meas.compl hc1, setIntegral_congr_fun hB₀_meas hc2]
  ring

/-- **Exact ORC-to-MRC Integral Identity** (`Theis & Yosri 2022`, Theorem 3.1): for any bounded
measurable observable $f : \mathcal{W} \to \mathbb{R}$, the expected value of
$f(\tilde{W}_{\mathbf{U}}[K_{\mathrm{ORC}}])$ under
$Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$ equals the expectation of the
MRC conditional expectation over $Q^{\otimes N}$ (defaulting to $f(\tilde{W}_{\mathbf{U}}[0])$
when $\sum_i \rho_w(\tilde{W}_{\mathbf{U}}[i]) = 0$). -/
theorem integral_orcEncoder_eq_mrcExpectation {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) {f : W → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : W, |f x| ≤ C) :
    ∫ p : (Fin N → W) × (Fin N → ℝ), f (p.1 (orcEncoder P Q w p.1 p.2))
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) =
      ∫ c : Fin N → W,
        (if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then f (c 0)
         else mrcExpectation P Q w c (fun k ↦ f (c k))) ∂(codebookMeasure Q N) :=
  integral_orcEncoder_permEquiv_eq_mrcExpectation P Q w (F := fun c k ↦ f (c k))
    (fun k ↦ hf_meas.comp (measurable_pi_apply k))
    (let ⟨C, hC⟩ := hf_bdd; ⟨C, fun c k ↦ hC (c k)⟩)
    (fun _ _ _ ↦ rfl)

/-- Law of the selected codeword $\tilde{W}_{\mathbf{U}}[K_{\mathrm{ORC}}] \in \mathcal{W}$
under $Q^{\otimes N} \otimes \mathrm{Gumbel}(0, 1)^{\otimes N}$ (`main.tex`, line 254). -/
def orcOutputLaw {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) : Measure W :=
  ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).map
    (fun p ↦ p.1 (orcEncoder P Q w p.1 p.2))

/-- Definitional unfolding of `orcOutputLaw`. -/
theorem orcOutputLaw_def {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) :
    orcOutputLaw (N := N) P Q w =
      ((codebookMeasure Q N).prod (orcGumbelTupleLaw N)).map
        (fun p ↦ p.1 (orcEncoder P Q w p.1 p.2)) := by rfl

/-- `orcOutputLaw` is a probability measure whenever `Q` is a probability measure. -/
scoped instance isProbabilityMeasure_orcOutputLaw {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    IsProbabilityMeasure (orcOutputLaw (N := N) P Q w) := by
  rw [orcOutputLaw]
  have hm : Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦
      p.1 (orcEncoder P Q w p.1 p.2)) :=
    measurable_apply_index (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (measurable_orcEncoder P Q w) measurable_id
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Expected value of any bounded measurable observable $f$ under `orcOutputLaw` equals its
MRC importance-weighted expectation (`Theis & Yosri 2022`, Theorem 3.1). -/
theorem integral_orcOutputLaw_eq_mrcExpectation {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) {f : W → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x : W, |f x| ≤ C) :
    ∫ x, f x ∂(orcOutputLaw (N := N) P Q w) =
      ∫ c : Fin N → W,
        (if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then f (c 0)
         else mrcExpectation P Q w c (fun k ↦ f (c k))) ∂(codebookMeasure Q N) := by
  rw [orcOutputLaw]
  have hm : Measurable (fun p : (Fin N → W) × (Fin N → ℝ) ↦
      p.1 (orcEncoder P Q w p.1 p.2)) :=
    measurable_apply_index (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (measurable_orcEncoder P Q w) measurable_id
  rw [integral_map hm.aemeasurable hf_meas.aestronglyMeasurable]
  exact integral_orcEncoder_eq_mrcExpectation P Q w hf_meas hf_bdd

end ORCBridge

end Papers.arxiv_2406_08193
