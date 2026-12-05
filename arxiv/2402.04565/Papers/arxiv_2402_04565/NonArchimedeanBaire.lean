module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Spaces of metrics are
   Baire", arXiv:2402.04565, https://arxiv.org/abs/2402.04565. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04565.ArchimedeanBaire
public import Papers.arxiv_2402_04565.UltraPseudometric
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Non-Archimedean Baire Category Theorems, Discrepancy Counterexamples, and Witnesses

This module formalizes the non-Archimedean main results (Theorems 1.5–1.8 and Theorem 2.2) of
Yoshito Ishiki's paper *Spaces of metrics are Baire* (`arXiv:2402.04565`), together with sharp
counterexamples for non-characteristic range sets and intended-domain non-vacuity witnesses:

- `exists_ultraContinuousPseudometric_lebesgueNumber` and `ultraLebesgueNumberSet_nonempty`
  (Theorem 2.2): for every ultraparacompact space $X$, every range set $R \neq \{0\}$, and every
  open covering $\mathcal{C}$ of $X$, there exists $D \in \mathrm{UCPM}(X, R)$ admitting a
  positive Lebesgue number $r \in R \setminus \{0\}$ for $\mathcal{C}$.
- `isOpen_ultraLebesgueNumberSet`, `dense_ultraLebesgueNumberSet`, and
  `isOpen_and_dense_ultraLebesgueNumberSet` (Theorem 1.5): $\mathrm{UL}(\mathcal{C}; R)$ is
  unconditionally open in $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$, and whenever $R$ is a
  characteristic range set and $X$ is ultraparacompact, $\mathrm{UL}(\mathcal{C}; R)$ is also
  dense in $\mathrm{UCPM}(X, R)$.
- `mem_residual_ultraUniformIdSet` (Theorem 1.6): for every characteristic range set $R$, every
  $R$-valued ultrametrizable space $X$, and every $w \in \mathrm{CPM}(X)$, the locus
  $\mathrm{UI}(w; R)$ is comeager in $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$.
- `mem_residual_ultraCompatibleMetricSet` and `baireSpace_ultraCompatibleMetricSet`
  (Theorem 1.7): for every characteristic range set $R$ and every $R$-valued ultrametrizable
  space $X$, $\mathrm{UMet}(X; R)$ is comeager in $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$;
  moreover, $(\mathrm{UMet}(X; R), \mathcal{UD}_X^R)$ is a Baire space for *every* range set $R$.
- `mem_residual_ultraCompleteMetricSet` and
  `mem_residual_ultraCompleteMetricSet_in_ultraCompatibleMetricSet` (Theorem 1.8): for every
  completely metrizable $R$-valued ultrametrizable space $X$, $\mathrm{UComp}(X; R)$ is comeager
  in $(\mathrm{UCPM}(X, R), \mathcal{UD}_X^R)$ when $R$ is characteristic, and comeager in
  $(\mathrm{UMet}(X; R), \mathcal{UD}_X^R)$ for *every* range set $R$.
- `not_ultraLebesgueNumberSet_nonempty_bool_zero`,
  `not_dense_ultraLebesgueNumberSet_bool_zero_one`,
  `not_mem_residual_ultraUniformIdSet_bool_zero_one`,
  `not_mem_residual_ultraCompatibleMetricSet_bool_zero_one`,
  `not_mem_residual_ultraCompleteMetricSet_bool_zero_one`: counterexamples on `Bool` showing that
  $R \neq \{0\}$ is required in Theorem 2.2 and `IsCharacteristicRangeSet R` is required for the
  ambient-$\mathrm{UCPM}(X, R)$ density/comeagerness conclusions of Theorems 1.5–1.8.
- `harmonicRangeSet`, `piNatBool_intendedDomain_witness`, and `piNatReal_intendedDomain_witness`:
  intended-domain non-vacuity witnesses on Cantor space `ℕ → Bool` and the non-separable product
  `ℕ → ℝ`.

## Main declarations

- `Papers.arxiv_2402_04565.exists_ultraContinuousPseudometric_lebesgueNumber`,
  `Papers.arxiv_2402_04565.ultraLebesgueNumberSet_nonempty`: existence of $R$-valued continuous
  pseudo-ultrametrics with positive Lebesgue numbers.
- `Papers.arxiv_2402_04565.isOpen_ultraLebesgueNumberSet`,
  `Papers.arxiv_2402_04565.dense_ultraLebesgueNumberSet`,
  `Papers.arxiv_2402_04565.isOpen_and_dense_ultraLebesgueNumberSet`: openness and density of
  $\mathrm{UL}(\mathcal{C}; R)$.
- `Papers.arxiv_2402_04565.mem_residual_ultraUniformIdSet`: comeagerness of $\mathrm{UI}(w; R)$.
- `Papers.arxiv_2402_04565.mem_residual_ultraCompatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_ultraCompatibleMetricSet`: comeagerness and Baireness of
  $\mathrm{UMet}(X; R)$.
- `Papers.arxiv_2402_04565.mem_residual_ultraCompleteMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_ultraCompleteMetricSet_in_ultraCompatibleMetricSet`:
  comeagerness of $\mathrm{UComp}(X; R)$ in $\mathrm{UCPM}(X, R)$ and $\mathrm{UMet}(X; R)$.
- `Papers.arxiv_2402_04565.not_ultraLebesgueNumberSet_nonempty_bool_zero`,
  `Papers.arxiv_2402_04565.not_dense_ultraLebesgueNumberSet_bool_zero_one`,
  `Papers.arxiv_2402_04565.not_mem_residual_ultraUniformIdSet_bool_zero_one`,
  `Papers.arxiv_2402_04565.not_mem_residual_ultraCompatibleMetricSet_bool_zero_one`,
  `Papers.arxiv_2402_04565.not_mem_residual_ultraCompleteMetricSet_bool_zero_one`:
  counterexamples on `Bool` for non-characteristic range sets.
- `Papers.arxiv_2402_04565.harmonicRangeSet`,
  `Papers.arxiv_2402_04565.piNatBool_intendedDomain_witness`,
  `Papers.arxiv_2402_04565.piNatReal_intendedDomain_witness`: intended-domain non-vacuity
  witnesses.

## Source correspondence

- Source preprint: `smbaire.tex` (`arXiv:2402.04565`).
- Theorem 2.2:
  `Papers.arxiv_2402_04565.exists_ultraContinuousPseudometric_lebesgueNumber`,
  `Papers.arxiv_2402_04565.ultraLebesgueNumberSet_nonempty`.
- Theorem 1.5:
  `Papers.arxiv_2402_04565.isOpen_ultraLebesgueNumberSet`,
  `Papers.arxiv_2402_04565.dense_ultraLebesgueNumberSet`,
  `Papers.arxiv_2402_04565.isOpen_and_dense_ultraLebesgueNumberSet`.
- Theorem 1.6:
  `Papers.arxiv_2402_04565.mem_residual_ultraUniformIdSet`.
- Theorem 1.7:
  `Papers.arxiv_2402_04565.mem_residual_ultraCompatibleMetricSet`,
  `Papers.arxiv_2402_04565.baireSpace_ultraCompatibleMetricSet`.
- Theorem 1.8:
  `Papers.arxiv_2402_04565.mem_residual_ultraCompleteMetricSet`,
  `Papers.arxiv_2402_04565.mem_residual_ultraCompleteMetricSet_in_ultraCompatibleMetricSet`.

## Formalization Notes

- Theorem 2.2 requires $R \neq \{0\}$ (`(R \ {0}).Nonempty`): for $R = \{0\}$
  on `Bool` with the open cover $\{\{\mathrm{false}\}, \{\mathrm{true}\}\}$, $\mathrm{UCPM}(X, R) =
  \{0\}$ and $\mathrm{UL}(\mathcal{C}; R) = \emptyset$.
- Theorems 1.5–1.8 (`\label{thm:mainna00}`–`\label{thm:mainnacomp}`) require $R$ to be
  characteristic (`IsCharacteristicRangeSet R`) for their ambient-$\mathrm{UCPM}(X, R)$ density
  and comeagerness conclusions: in Case 2 of the proof of Theorem 1.5 (`smbaire.tex`), taking
  $\delta = \frac{1}{2}\inf(R \setminus \{0\})$ yields $U(x, \delta; d) = \{x\}$ only when $d$ is a
  metric, not for general pseudometrics $d \in \mathrm{UCPM}(X, R)$ such as $d = 0$ on `Bool`
  with $R = \{0, 1\}$. By contrast, openness of $\mathrm{UL}(\mathcal{C}; R)$ in Theorem 1.5,
  Baireness of $\mathrm{UMet}(X; R)$ in Theorem 1.7, and comeagerness of $\mathrm{UComp}(X; R)$ in
  $\mathrm{UMet}(X; R)$ in Theorem 1.8 remain true for arbitrary range sets $R$.
-/

@[expose] public section

namespace Papers.arxiv_2402_04565

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

universe u v

section UltraLebesgueExistence

private noncomputable def partitionUltraDist {X I : Type*} (O : I → Set X) (r : ℝ)
    (x y : X) : ℝ := by
  classical
  exact if ∃ i, x ∈ O i ∧ y ∈ O i then 0 else r

private lemma partitionUltraDist_of_exists {X I : Type*} {O : I → Set X} {r : ℝ} {x y : X}
    (h : ∃ i, x ∈ O i ∧ y ∈ O i) :
    partitionUltraDist O r x y = 0 := by
  classical
  simp only [partitionUltraDist, h, ↓reduceIte]

private lemma partitionUltraDist_of_not_exists {X I : Type*} {O : I → Set X} {r : ℝ} {x y : X}
    (h : ¬ ∃ i, x ∈ O i ∧ y ∈ O i) :
    partitionUltraDist O r x y = r := by
  classical
  simp only [partitionUltraDist, h, ↓reduceIte]

private lemma partitionUltraDist_eq_zero_iff {X I : Type*} {O : I → Set X}
    {r : ℝ} (hr0 : 0 < r) (x y : X) :
    partitionUltraDist O r x y = 0 ↔ ∃ i, x ∈ O i ∧ y ∈ O i := by
  by_cases h : ∃ i, x ∈ O i ∧ y ∈ O i
  · rw [partitionUltraDist_of_exists h]
    exact iff_of_true rfl h
  · rw [partitionUltraDist_of_not_exists h]
    exact iff_of_false hr0.ne' h

private noncomputable def partitionUltraPseudometric {X I : Type*} [TopologicalSpace X]
    {R : Set ℝ} (hR : IsRangeSet R) {O : I → Set X} (hOo : ∀ i, IsOpen (O i))
    (hOdisj : Pairwise (Disjoint on O)) (hOu : ⋃ i, O i = univ)
    {r : ℝ} (hrR : r ∈ R) (hr0 : 0 < r) :
    UltraContinuousPseudometric X R where
  dist := partitionUltraDist O r
  dist_self x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hOu ▸ mem_univ x)
    exact partitionUltraDist_of_exists ⟨i, hi, hi⟩
  dist_comm x y := by
    by_cases h : ∃ i, x ∈ O i ∧ y ∈ O i
    · have h' : ∃ i, y ∈ O i ∧ x ∈ O i := by
        obtain ⟨i, hxi, hyi⟩ := h
        exact ⟨i, hyi, hxi⟩
      rw [partitionUltraDist_of_exists h, partitionUltraDist_of_exists h']
    · have h' : ¬ ∃ i, y ∈ O i ∧ x ∈ O i := fun ⟨i, hyi, hxi⟩ ↦ h ⟨i, hxi, hyi⟩
      rw [partitionUltraDist_of_not_exists h, partitionUltraDist_of_not_exists h']
  dist_triangle_max x y z := by
    by_cases hxz : ∃ i, x ∈ O i ∧ z ∈ O i
    · rw [partitionUltraDist_of_exists hxz]
      by_cases hxy : ∃ i, x ∈ O i ∧ y ∈ O i
      · rw [partitionUltraDist_of_exists hxy]
        exact le_max_left _ _
      · rw [partitionUltraDist_of_not_exists hxy]
        exact le_max_of_le_left hr0.le
    · rw [partitionUltraDist_of_not_exists hxz]
      by_cases hxy : ∃ i, x ∈ O i ∧ y ∈ O i
      · have hyz : ¬ ∃ i, y ∈ O i ∧ z ∈ O i := by
          rintro ⟨j, hyj, hzj⟩
          obtain ⟨i, hxi, hyi⟩ := hxy
          have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hOdisj hne) hyi hyj
          exact hxz ⟨i, hxi, hij ▸ hzj⟩
        rw [partitionUltraDist_of_not_exists hyz]
        exact le_max_right _ _
      · rw [partitionUltraDist_of_not_exists hxy]
        exact le_max_left _ _
  continuous_dist := by
    classical
    let W : Set (X × X) := ⋃ i : I, O i ×ˢ O i
    have hWo : IsOpen W := isOpen_iUnion fun i ↦ (hOo i).prod (hOo i)
    have hOcompl : ∀ i : I, IsOpen (O i)ᶜ := by
      intro i
      have heq : (O i)ᶜ = ⋃ (j : I) (_ : j ≠ i), O j := by
        ext x
        simp only [mem_compl_iff, mem_iUnion]
        refine ⟨fun hxi ↦ ?_, fun ⟨j, hji, hxj⟩ hxi ↦ Set.disjoint_left.mp (hOdisj hji) hxj hxi⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.mp (hOu ▸ mem_univ x)
        exact ⟨j, fun hji ↦ hxi (hji ▸ hxj), hxj⟩
      rw [heq]
      exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hOo j
    have hWcompl : IsOpen Wᶜ := by
      have heq : Wᶜ = ⋃ i : I, O i ×ˢ (O i)ᶜ := by
        ext ⟨x, y⟩
        simp only [W, mem_compl_iff, mem_iUnion, mem_prod, not_exists, not_and]
        refine ⟨fun h ↦ ?_, fun ⟨i, hxi, hyi⟩ j hxj hyj ↦ ?_⟩
        · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hOu ▸ mem_univ x)
          exact ⟨i, hxi, h i hxi⟩
        · have hij : i = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hOdisj hne) hxi hxj
          exact hyi (hij ▸ hyj)
      rw [heq]
      exact isOpen_iUnion fun i ↦ (hOo i).prod (hOcompl i)
    rw [continuous_def]
    intro U hUo
    have hset : (fun p : X × X ↦ partitionUltraDist O r p.1 p.2) ⁻¹' U =
        (if (0 : ℝ) ∈ U then W else ∅) ∪ (if r ∈ U then Wᶜ else ∅) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_union, mem_ite_empty_right]
      by_cases hxy : ∃ i, x ∈ O i ∧ y ∈ O i
      · rw [partitionUltraDist_of_exists hxy]
        have hW : (x, y) ∈ W := mem_iUnion.mpr ⟨hxy.choose, hxy.choose_spec⟩
        simp [hW]
      · rw [partitionUltraDist_of_not_exists hxy]
        have hW : (x, y) ∉ W := by
          simp only [W, mem_iUnion, mem_prod]
          exact hxy
        simp [hW]
    rw [hset]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact hWo
      · exact isOpen_empty
    · split_ifs
      · exact hWcompl
      · exact isOpen_empty
  mem_range x y := by
    by_cases h : ∃ i, x ∈ O i ∧ y ∈ O i
    · rw [partitionUltraDist_of_exists h]
      exact hR.zero_mem
    · rw [partitionUltraDist_of_not_exists h]
      exact hrR

/-- Every open covering `C` of an ultraparacompact space `X` admits an `R`-valued continuous
pseudo-ultrametric `D` and a positive Lebesgue number `r ∈ R \ {0}`, provided `R` is a range set
with `(R \ {0}).Nonempty`. -/
theorem exists_ultraContinuousPseudometric_lebesgueNumber {X : Type u} {I : Type v}
    [TopologicalSpace X] [inst : UltraparacompactSpace.{u, v} X] {R : Set ℝ} (hR : IsRangeSet R)
    (hneR : (R \ {0}).Nonempty) {C : I → Set X} (hCo : ∀ i, IsOpen (C i))
    (hCu : ⋃ i, C i = univ) :
    ∃ D : UltraContinuousPseudometric X R, ∃ r : ℝ,
      IsLebesgueNumber C D.toContinuousPseudometric r := by
  obtain ⟨r, hrR, hr0_ne⟩ := hneR
  have hr0 : 0 < r := lt_of_le_of_ne (hR.nonneg hrR) (Ne.symm hr0_ne)
  obtain ⟨O, hOo, hOdisj, hOu, hOsub⟩ :=
    inst.exists_precise_pairwiseDisjoint_open_refinement C hCo hCu
  let D : UltraContinuousPseudometric X R :=
    partitionUltraPseudometric hR hOo hOdisj hOu hrR hr0
  refine ⟨D, r, hr0, fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hOu ▸ mem_univ x)
  refine ⟨i, fun y hy ↦ hOsub i ?_⟩
  rw [ContinuousPseudometric.mem_openBall_iff] at hy
  have hxy : ∃ j, x ∈ O j ∧ y ∈ O j := by
    by_contra hnot
    have hval : D x y = r := partitionUltraDist_of_not_exists hnot
    exact hy.not_ge (hval ▸ le_rfl)
  obtain ⟨j, hxj, hyj⟩ := hxy
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hOdisj hne) hxi hxj
  exact hij ▸ hyj

/-- For every open covering `C` of an ultraparacompact space `X` and every range set `R ≠ {0}`,
`ultraLebesgueNumberSet C R` is nonempty. -/
theorem ultraLebesgueNumberSet_nonempty {X : Type u} {I : Type v} [TopologicalSpace X]
    [UltraparacompactSpace.{u, v} X] {R : Set ℝ} (hR : IsRangeSet R) (hneR : (R \ {0}).Nonempty)
    {C : I → Set X} (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    (ultraLebesgueNumberSet C R).Nonempty := by
  obtain ⟨D, r, hr⟩ := exists_ultraContinuousPseudometric_lebesgueNumber hR hneR hCo hCu
  exact ⟨D, r, hr⟩

end UltraLebesgueExistence

section MainNonArchimedeanTheorems

/-- For any topological space `X`, any indexed family `C : I → Set X`, and any `R : Set ℝ`,
`ultraLebesgueNumberSet C R` is open in `(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem isOpen_ultraLebesgueNumberSet {X I : Type*} [TopologicalSpace X] (C : I → Set X)
    (R : Set ℝ) :
    IsOpen (ultraLebesgueNumberSet C R) := by
  rw [EMetric.isOpen_iff]
  intro d ⟨r, hr0, hcov⟩
  refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr0, fun e he ↦ ?_⟩
  rw [Metric.mem_eball, edist_comm] at he
  obtain ⟨δ, _, _, hδ_lt, hle⟩ := UltraContinuousPseudometric.exists_lt_of_edist_lt he
  refine ⟨r, hr0, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  refine ⟨i, fun y hy ↦ hi ?_⟩
  rw [ContinuousPseudometric.mem_openBall_iff] at hy ⊢
  exact (hle x y).1.trans_lt (max_lt hy hδ_lt)

/-- For every characteristic range set `R` and every open covering `C` of an ultraparacompact
space `X`, `ultraLebesgueNumberSet C R` is dense in
`(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem dense_ultraLebesgueNumberSet {X : Type u} {I : Type v} [TopologicalSpace X]
    [UltraparacompactSpace.{u, v} X] {R : Set ℝ} (hR : IsCharacteristicRangeSet R)
    {C : I → Set X} (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    Dense (ultraLebesgueNumberSet C R) := by
  have hneR : (R \ {0}).Nonempty :=
    (isCharacteristicRangeSet_iff_sInf_eq_zero hR.1).mp hR |>.1
  rw [EMetric.dense_iff]
  intro d ε hε
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := (ENNReal.lt_iff_exists_add_pos_lt (a := 0) (b := ε)).mp hε
  rw [zero_add] at hr₀_lt
  obtain ⟨e, l, hl0, hcov⟩ := exists_ultraContinuousPseudometric_lebesgueNumber hR.1 hneR hCo hCu
  let z : ℝ := min (r₀ : ℝ) l
  have hz_pos : 0 < z := lt_min hr₀_pos hl0
  obtain ⟨η, hηR, hη0, hηz⟩ := hR.2 z hz_pos
  let h : UltraContinuousPseudometric X R := e.trunc hηR hη0.le
  let p : UltraContinuousPseudometric X R := d.supDist h
  refine ⟨p, ?_, ?_⟩
  · have hbound : edist d p ≤ ENNReal.ofReal η := by
      refine UltraContinuousPseudometric.edist_le_ofReal_of_mem hηR hη0.le fun x y ↦ ⟨?_, ?_⟩
      · exact le_max_of_le_left (le_max_left _ _)
      · change max (d x y) (min (e x y) η) ≤ max (d x y) η
        exact max_le (le_max_left _ _) ((min_le_right _ _).trans (le_max_right _ _))
    have hlt_r₀ : ENNReal.ofReal η < (r₀ : ℝ≥0∞) := by
      have hcast : (r₀ : ℝ≥0∞) = ENNReal.ofReal (r₀ : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (hηz.trans_le (min_le_left _ _))
    change edist p d < ε
    rw [edist_comm]
    exact hbound.trans_lt (hlt_r₀.trans hr₀_lt)
  · refine ⟨η, hη0, fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨i, fun y hy ↦ hi ?_⟩
    rw [ContinuousPseudometric.mem_openBall_iff] at hy ⊢
    have hpy : max (d x y) (min (e x y) η) < η := hy
    have hmin : min (e x y) η < η := (le_max_right _ _).trans_lt hpy
    have hey : e x y < η := by
      by_contra! hge
      rw [min_eq_right hge] at hmin
      exact lt_irrefl η hmin
    exact hey.trans (hηz.trans_le (min_le_right _ _))

/-- For every characteristic range set `R` and every open covering `C` of an ultraparacompact
space `X`, `ultraLebesgueNumberSet C R` is open and dense in
`(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem isOpen_and_dense_ultraLebesgueNumberSet {X : Type u} {I : Type v} [TopologicalSpace X]
    [UltraparacompactSpace.{u, v} X] {R : Set ℝ} (hR : IsCharacteristicRangeSet R)
    {C : I → Set X} (hCo : ∀ i, IsOpen (C i)) (hCu : ⋃ i, C i = univ) :
    IsOpen (ultraLebesgueNumberSet C R) ∧ Dense (ultraLebesgueNumberSet C R) :=
  ⟨isOpen_ultraLebesgueNumberSet C R, dense_ultraLebesgueNumberSet hR hCo hCu⟩

/-- For every characteristic range set `R`, every `R`-valued ultrametrizable space `X`, and every
`w : ContinuousPseudometric X`, `ultraUniformIdSet w R` is comeager (`residual`) in
`(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem mem_residual_ultraUniformIdSet {X : Type u} [TopologicalSpace X]
    {R : Set ℝ} (hR : IsCharacteristicRangeSet R) (hX : IsRUltrametrizable X R)
    (w : ContinuousPseudometric X) :
    ultraUniformIdSet w R ∈ residual (UltraContinuousPseudometric X R) := by
  have instUltra : UltraparacompactSpace.{u, u} X :=
    ultraparacompactSpace_of_isRUltrametrizable hX
  let O : ℕ → X → Set X := fun n x ↦ w.openBall x ((1 / 2 : ℝ) ^ n)
  have hOo : ∀ n x, IsOpen (O n x) := fun n x ↦ w.isOpen_openBall x _
  have hOu : ∀ n, ⋃ x : X, O n x = univ := fun n ↦ by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨x, w.mem_openBall_self x (by positivity)⟩
  have hres :
      (⋂ n : ℕ, ultraLebesgueNumberSet (O n) R) ∈ residual (UltraContinuousPseudometric X R) := by
    have _ : BaireSpace (UltraContinuousPseudometric X R) :=
      baireSpace_ultraContinuousPseudometric X R
    rw [mem_residual]
    refine ⟨⋂ n : ℕ, ultraLebesgueNumberSet (O n) R, Subset.rfl, ?_, ?_⟩
    · exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_ultraLebesgueNumberSet (O n) R
    · exact dense_iInter_of_isOpen_nat (fun n ↦ isOpen_ultraLebesgueNumberSet (O n) R)
        fun n ↦ @dense_ultraLebesgueNumberSet X X _ instUltra R hR (O n) (hOo n) (hOu n)
  refine mem_of_superset hres fun d hd ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hdm : d ∈ ultraLebesgueNumberSet (O (m + 1)) R := mem_iInter.mp hd (m + 1)
  obtain ⟨δ, hδ_pos, hcov⟩ := hdm
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hcov x
  have hzx : w z x < (1 / 2 : ℝ) ^ (m + 1) :=
    hz (ContinuousPseudometric.mem_openBall_self d.toContinuousPseudometric x hδ_pos)
  have hzy : w z y < (1 / 2 : ℝ) ^ (m + 1) :=
    hz hxy
  have htri : w x y ≤ w z x + w z y := by
    rw [w.dist_comm z x]
    exact w.dist_triangle x z y
  have hpow : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    ring
  linarith

/-- For every characteristic range set `R` and every `R`-valued ultrametrizable space `X`,
`ultraCompatibleMetricSet X R` is comeager (`residual`) in
`(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem mem_residual_ultraCompatibleMetricSet {X : Type*} [TopologicalSpace X]
    {R : Set ℝ} (hR : IsCharacteristicRangeSet R) (hX : IsRUltrametrizable X R) :
    ultraCompatibleMetricSet X R ∈ residual (UltraContinuousPseudometric X R) := by
  have _ : MetrizableSpace X := metrizableSpace_of_isRUltrametrizable X R hX
  obtain ⟨m⟩ :=
    (PaperLib.TopologicalSpace.CompatibleMetric.nonempty_iff_metrizableSpace (X := X)).mpr
      inferInstance
  let w : ContinuousPseudometric X := toContinuousPseudometric m
  have hw : w ∈ compatibleMetricSet X := toContinuousPseudometric_mem_compatibleMetricSet m
  exact mem_of_superset (mem_residual_ultraUniformIdSet hR hX w)
    (ultraUniformIdSet_subset_ultraCompatibleMetricSet hw)

private lemma isClosed_ultraCompatibleMetricSet_of_not_isCharacteristicRangeSet
    {X : Type*} [TopologicalSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (hnchar : ¬ IsCharacteristicRangeSet R) :
    IsClosed (ultraCompatibleMetricSet X R) := by
  by_cases hsub : Subsingleton X
  · have huniv : ultraCompatibleMetricSet X R = univ := by
      ext d
      simp only [mem_ultraCompatibleMetricSet_iff, mem_univ, iff_true]
      refine ⟨fun x y _ ↦ Subsingleton.elim x y,
        fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y _ ↦ Subsingleton.elim x y ▸ hx⟩, fun _ ↦ ?_⟩⟩
      · by_cases hs : s.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hs
          have hsuniv : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x₀ y ▸ hx₀
          exact hsuniv ▸ isOpen_univ
        · rw [not_nonempty_iff_eq_empty] at hs
          exact hs ▸ isOpen_empty
    rw [huniv]
    exact isClosed_univ
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hneR : (R \ {0}).Nonempty
    · have hinf_ne : sInf (R \ {0}) ≠ 0 :=
        fun h0 ↦ hnchar ((isCharacteristicRangeSet_iff_sInf_eq_zero hR).mpr ⟨hneR, h0⟩)
      have hinf_nonneg : 0 ≤ sInf (R \ {0}) := le_csInf hneR fun r hr ↦ hR.nonneg hr.1
      have hinf_pos : 0 < sInf (R \ {0}) := lt_of_le_of_ne hinf_nonneg (Ne.symm hinf_ne)
      rw [← isOpen_compl_iff, EMetric.isOpen_iff]
      intro d hd
      refine ⟨ENNReal.ofReal (sInf (R \ {0})), ENNReal.ofReal_pos.mpr hinf_pos, fun e he ↦ ?_⟩
      rw [Metric.mem_eball, edist_comm] at he
      obtain ⟨ε, _, hε0, hε_lt, hle⟩ := UltraContinuousPseudometric.exists_lt_of_edist_lt he
      intro he_mem
      apply hd
      have hsep : ∀ ⦃x y : X⦄, d x y = 0 → x = y := by
        intro x y hd0
        by_contra hxy
        have hey_ne : e x y ≠ 0 := fun hey0 ↦ hxy (he_mem.1 hey0)
        have hinf_le : sInf (R \ {0}) ≤ e x y :=
          csInf_le ⟨0, fun r hr ↦ hR.nonneg hr.1⟩ ⟨e.mem_range x y, hey_ne⟩
        have hle' := (hle x y).2
        rw [hd0, max_eq_right hε0] at hle'
        exact (hinf_le.trans hle').not_gt hε_lt
      refine ⟨hsep, fun s ↦ ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩⟩
      · obtain ⟨δ, hδ_pos, hδ_sub⟩ := (he_mem.2 s).mp hs x hx
        refine ⟨min δ (sInf (R \ {0})), lt_min hδ_pos hinf_pos, fun y hy ↦ ?_⟩
        have hy_lt_inf : d x y < sInf (R \ {0}) := hy.trans_le (min_le_right _ _)
        have hd0 : d x y = 0 := by
          by_contra hd_ne
          have hinf_le : sInf (R \ {0}) ≤ d x y :=
            csInf_le ⟨0, fun r hr ↦ hR.nonneg hr.1⟩ ⟨d.mem_range x y, hd_ne⟩
          exact hy_lt_inf.not_ge hinf_le
        have hyx : x = y := hsep hd0
        exact hyx ▸ hx
      · refine (he_mem.2 s).mpr fun x hx ↦ ?_
        refine ⟨sInf (R \ {0}), hinf_pos, fun y hy ↦ ?_⟩
        have hey0 : e x y = 0 := by
          by_contra he_ne
          have hinf_le : sInf (R \ {0}) ≤ e x y :=
            csInf_le ⟨0, fun r hr ↦ hR.nonneg hr.1⟩ ⟨e.mem_range x y, he_ne⟩
          exact hy.not_ge hinf_le
        have hyx : x = y := he_mem.1 hey0
        exact hyx ▸ hx
    · have hemp : ultraCompatibleMetricSet X R = ∅ := by
        ext d
        simp only [mem_ultraCompatibleMetricSet_iff, mem_empty_iff_false, iff_false]
        intro hd
        obtain ⟨x, y, hxy⟩ := hsub.exists_pair_ne
        have hd_ne : d x y ≠ 0 := fun hd0 ↦ hxy (hd.1 hd0)
        exact hneR ⟨d x y, d.mem_range x y, hd_ne⟩
      rw [hemp]
      exact isClosed_empty

/-- For every range set `R` (characteristic or not) and every `R`-valued ultrametrizable space
`X`, `(ultraCompatibleMetricSet X R, ultraSupEDist)` is a Baire space. -/
theorem baireSpace_ultraCompatibleMetricSet {X : Type*} [TopologicalSpace X]
    {R : Set ℝ} (hR : IsRangeSet R) (hX : IsRUltrametrizable X R) :
    BaireSpace (ultraCompatibleMetricSet X R) := by
  have _ : BaireSpace (UltraContinuousPseudometric X R) :=
    baireSpace_ultraContinuousPseudometric X R
  by_cases hchar : IsCharacteristicRangeSet R
  · exact baireSpace_of_mem_residual (mem_residual_ultraCompatibleMetricSet hchar hX)
  · have hclosed : IsClosed (ultraCompatibleMetricSet X R) :=
      isClosed_ultraCompatibleMetricSet_of_not_isCharacteristicRangeSet hR hchar
    have _ : CompleteSpace (ultraCompatibleMetricSet X R) := hclosed.completeSpace_coe
    exact BaireSpace.of_completelyPseudoMetrizable

/-- For every characteristic range set `R` and every completely metrizable `R`-valued
ultrametrizable space `X`, `ultraCompleteMetricSet X R` is comeager (`residual`) in
`(UltraContinuousPseudometric X R, ultraSupEDist)`. -/
theorem mem_residual_ultraCompleteMetricSet {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {R : Set ℝ} (hR : IsCharacteristicRangeSet R)
    (hX : IsRUltrametrizable X R) :
    ultraCompleteMetricSet X R ∈ residual (UltraContinuousPseudometric X R) := by
  let m : PaperLib.TopologicalSpace.CompatibleMetric X :=
    PaperLib.TopologicalSpace.CompatibleMetric.ofMetricSpace (completelyMetrizableMetric X) rfl
  have hm_comp : m.IsComplete := by
    rw [PaperLib.TopologicalSpace.CompatibleMetric.isComplete_def]
    have hu : m.toMetricSpace.toUniformSpace = (completelyMetrizableMetric X).toUniformSpace := by
      refine UniformSpace.ext ?_
      rw [@PseudoMetricSpace.uniformity_dist X m.toMetricSpace.toPseudoMetricSpace,
        @PseudoMetricSpace.uniformity_dist X (completelyMetrizableMetric X).toPseudoMetricSpace]
      rfl
    rw [hu]
    exact complete_completelyMetrizableMetric X
  let w : ContinuousPseudometric X := toContinuousPseudometric m
  have hw_met : w ∈ compatibleMetricSet X := toContinuousPseudometric_mem_compatibleMetricSet m
  have hw_comp : w.IsComplete := (isComplete_toContinuousPseudometric_iff m).mpr hm_comp
  refine mem_of_superset (mem_residual_ultraUniformIdSet hR hX w) fun d hd ↦ ?_
  refine ⟨ultraUniformIdSet_subset_ultraCompatibleMetricSet hw_met hd, ?_⟩
  rw [UltraContinuousPseudometric.isComplete_def, ContinuousPseudometric.isComplete_def]
  refine @Metric.complete_of_cauchySeq_tendsto X d.toPseudoMetricSpace ?_
  intro u hu
  have huw : @CauchySeq X ℕ w.toPseudoMetricSpace.toUniformSpace _ u := by
    let _ : PseudoMetricSpace X := w.toPseudoMetricSpace
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, himp⟩ := hd ε hε
    obtain ⟨N, hN⟩ := by
      let _ : PseudoMetricSpace X := d.toPseudoMetricSpace
      exact Metric.cauchySeq_iff.mp hu δ hδ
    exact ⟨N, fun m hm n hn ↦ himp (u m) (u n) (hN m hm n hn)⟩
  obtain ⟨p, hp⟩ := @cauchySeq_tendsto_of_complete X ℕ w.toPseudoMetricSpace.toUniformSpace _
    hw_comp u huw
  refine ⟨p, ?_⟩
  have hd_gen : d.GeneratesTopology := ultraUniformIdSet_subset_ultraCompatibleMetricSet hw_met hd
  have hw_gen : w.GeneratesTopology := hw_met
  let _ : PseudoMetricSpace X := d.toPseudoMetricSpace
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (hd_gen.2 {y | d p y < ε}).mp
    (d.toContinuousPseudometric.isOpen_openBall p ε) p (by simp [hε])
  obtain ⟨η, hη_pos, hη_sub⟩ := (hw_gen.2 {y | d p y < δ}).mp
    (d.toContinuousPseudometric.isOpen_openBall p δ) p (by simp [hδ_pos])
  obtain ⟨N, hN⟩ := by
    let _ : PseudoMetricSpace X := w.toPseudoMetricSpace
    exact Metric.tendsto_atTop.mp hp η hη_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hwn : w (u n) p < η := hN n hn
  have hwp : w p (u n) < η := by rwa [w.dist_comm p (u n)]
  have hdn : d p (u n) < δ := hη_sub (u n) hwp
  have hdp : d p (u n) < ε := hδ_sub (u n) hdn
  simpa [ContinuousPseudometric.toPseudoMetricSpace_dist, d.dist_comm (u n) p] using hdp

/-- For every range set `R` (characteristic or not) and every completely metrizable `R`-valued
ultrametrizable space `X`, `ultraCompleteMetricSet X R` is comeager (`residual`) in
`(ultraCompatibleMetricSet X R, ultraSupEDist)`. -/
theorem mem_residual_ultraCompleteMetricSet_in_ultraCompatibleMetricSet {X : Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (hX : IsRUltrametrizable X R) :
    (Subtype.val : ultraCompatibleMetricSet X R → UltraContinuousPseudometric X R) ⁻¹'
      ultraCompleteMetricSet X R ∈ residual (ultraCompatibleMetricSet X R) := by
  have _ : BaireSpace (UltraContinuousPseudometric X R) :=
    baireSpace_ultraContinuousPseudometric X R
  by_cases hchar : IsCharacteristicRangeSet R
  · exact mem_residual_subtype_of_mem_residual
      (ultraCompleteMetricSet_subset_ultraCompatibleMetricSet X R)
      (mem_residual_ultraCompleteMetricSet hchar hX)
  · have hpre :
        (Subtype.val : ultraCompatibleMetricSet X R → UltraContinuousPseudometric X R) ⁻¹'
          ultraCompleteMetricSet X R = univ := by
      ext ⟨d, hd⟩
      simp only [mem_preimage, mem_ultraCompleteMetricSet_iff, mem_univ, iff_true]
      refine ⟨hd, ?_⟩
      by_cases hsub : Subsingleton X
      · rw [UltraContinuousPseudometric.isComplete_def, ContinuousPseudometric.isComplete_def]
        refine @Metric.complete_of_cauchySeq_tendsto X d.toPseudoMetricSpace fun u _ ↦ ?_
        by_cases hne : Nonempty X
        · obtain ⟨x₀⟩ := hne
          refine ⟨x₀, ?_⟩
          have hconst : u = fun _ ↦ x₀ := funext fun n ↦ Subsingleton.elim (u n) x₀
          rw [hconst]
          exact @tendsto_const_nhds X
            d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℕ x₀ atTop
        · exact False.elim (hne ⟨u 0⟩)
      · rw [not_subsingleton_iff_nontrivial] at hsub
        obtain ⟨x₀, y₀, hxy₀⟩ := hsub.exists_pair_ne
        have hd_ne₀ : d x₀ y₀ ≠ 0 := fun h0 ↦ hxy₀ (hd.1 h0)
        have hneR : (R \ {0}).Nonempty := ⟨d x₀ y₀, d.mem_range x₀ y₀, hd_ne₀⟩
        have hinf_ne : sInf (R \ {0}) ≠ 0 :=
          fun h0 ↦ hchar ((isCharacteristicRangeSet_iff_sInf_eq_zero hR).mpr ⟨hneR, h0⟩)
        have hinf_nonneg : 0 ≤ sInf (R \ {0}) := le_csInf hneR fun r hr ↦ hR.nonneg hr.1
        have hinf_pos : 0 < sInf (R \ {0}) := lt_of_le_of_ne hinf_nonneg (Ne.symm hinf_ne)
        rw [UltraContinuousPseudometric.isComplete_def, ContinuousPseudometric.isComplete_def]
        refine @Metric.complete_of_cauchySeq_tendsto X d.toPseudoMetricSpace fun u hu ↦ ?_
        obtain ⟨N, hN⟩ := by
          let _ : PseudoMetricSpace X := d.toPseudoMetricSpace
          exact Metric.cauchySeq_iff.mp hu (sInf (R \ {0})) hinf_pos
        have hconst : ∀ n ≥ N, u n = u N := by
          intro n hn
          have hlt : d (u n) (u N) < sInf (R \ {0}) := hN n hn N le_rfl
          have hd0 : d (u n) (u N) = 0 := by
            by_contra hd_ne
            have hinf_le : sInf (R \ {0}) ≤ d (u n) (u N) :=
              csInf_le ⟨0, fun r hr ↦ hR.nonneg hr.1⟩ ⟨d.mem_range (u n) (u N), hd_ne⟩
            exact hlt.not_ge hinf_le
          exact hd.1 hd0
        refine ⟨u N, ?_⟩
        have hev : u =ᶠ[atTop] fun _ ↦ u N :=
          (eventually_ge_atTop N).mono fun n hn ↦ hconst n hn
        exact (@tendsto_const_nhds X
          d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℕ (u N) atTop).congr' hev.symm
    rw [hpre]
    exact univ_mem

end MainNonArchimedeanTheorems

section NonCharacteristicCounterexamples

/-- The two-element open cover `{{false}, {true}}` of `Bool`. -/
def boolSingletonCover (b : Bool) : Set Bool := {b}

/-- The discrete `{0, 1}`-valued continuous pseudo-ultrametric on `Bool`. -/
def boolDiscreteUltra : UltraContinuousPseudometric Bool ({0, 1} : Set ℝ) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle_max x y z := by
    by_cases hxz : x = z
    · by_cases hzy : z = y <;> simp [hxz, hzy]
    · by_cases hxy : x = y
      · subst hxy
        simp [hxz]
      · simp [hxz, hxy]
  continuous_dist := continuous_of_discreteTopology
  mem_range x y := by
    by_cases h : x = y <;> simp [h]

/-- The identically zero `{0, 1}`-valued continuous pseudo-ultrametric on `Bool`. -/
def boolZeroUltra : UltraContinuousPseudometric Bool ({0, 1} : Set ℝ) where
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle_max _ _ _ := by simp
  continuous_dist := continuous_const
  mem_range _ _ := by simp

/-- The discrete `{0, 1}`-valued continuous pseudometric on `Bool`. -/
def boolDiscreteArch : ContinuousPseudometric Bool :=
  boolDiscreteUltra.toContinuousPseudometric

private lemma ultraparacompactSpace_bool : UltraparacompactSpace Bool := by
  have _ : UltranormalSpace Bool :=
    ⟨fun A B _ _ hAB ↦ ⟨A, isClopen_discrete A, Subset.rfl, hAB⟩⟩
  exact ultraparacompactSpace_of_ultranormal_paracompact Bool

private lemma boolDiscreteUltra_mem_ultraCompatibleMetricSet :
    boolDiscreteUltra ∈ ultraCompatibleMetricSet Bool ({0, 1} : Set ℝ) := by
  refine ⟨fun x y hxy ↦ ?_, fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩,
    fun _ ↦ isOpen_discrete s⟩⟩
  · by_contra hne
    simp [boolDiscreteUltra, hne] at hxy
  · have hxy : x = y := by
      by_contra hne
      simp [boolDiscreteUltra, hne] at hy
      linarith
    exact hxy ▸ hx

private lemma boolDiscreteArch_mem_compatibleMetricSet :
    boolDiscreteArch ∈ compatibleMetricSet Bool :=
  boolDiscreteUltra_mem_ultraCompatibleMetricSet

private lemma not_mem_ultraLebesgueNumberSet_of_eq_zero
    {d : UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)} (hd : d false true = 0) :
    d ∉ ultraLebesgueNumberSet boolSingletonCover ({0, 1} : Set ℝ) := by
  rintro ⟨r, hr0, hcov⟩
  obtain ⟨b, hb⟩ := hcov false
  have hfalse : false ∈ d.toContinuousPseudometric.openBall false r :=
    ContinuousPseudometric.mem_openBall_self d.toContinuousPseudometric false hr0
  have htrue : true ∈ d.toContinuousPseudometric.openBall false r := by
    rw [ContinuousPseudometric.mem_openBall_iff]
    change d false true < r
    rwa [hd]
  have hf_eq : false = b := hb hfalse
  have ht_eq : true = b := hb htrue
  exact Bool.false_ne_true (hf_eq.trans ht_eq.symm)

private lemma edist_boolZeroUltra_eq_one_of_ne_zero
    {e : UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)} (he : e false true ≠ 0) :
    edist boolZeroUltra e = 1 := by
  have he1 : e false true = 1 := by
    have hr := e.mem_range false true
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with h0 | h1
    · exact False.elim (he h0)
    · exact h1
  refine le_antisymm ?_ ?_
  · refine (UltraContinuousPseudometric.edist_le_ofReal_of_mem (by simp) zero_le_one
      fun x y ↦ ⟨?_, ?_⟩).trans_eq ENNReal.ofReal_one
    · simp [boolZeroUltra]
    · have hr := e.mem_range x y
      simp only [boolZeroUltra, UltraContinuousPseudometric.coe_mk, mem_insert_iff,
        mem_singleton_iff] at hr ⊢
      rcases hr with h0 | h1
      · simp [h0]
      · simp [h1]
  · refine le_sInf ?_
    rintro u ⟨ε, _, _, rfl, hle⟩
    have h1_le : (1 : ℝ) ≤ ε := by
      have h' := (hle false true).2
      change e.dist false true ≤ max (boolZeroUltra.dist false true) ε at h'
      rw [he1] at h'
      change (1 : ℝ) ≤ max 0 ε at h'
      rcases le_max_iff.mp h' with h10 | h1ε
      · linarith
      · exact h1ε
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal h1_le

private lemma not_mem_eball_boolZeroUltra_half_of_ne_zero
    {e : UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)}
    (he_ball : e ∈ Metric.eball boolZeroUltra (1 / 2)) (he_ne : e false true ≠ 0) :
    False := by
  have hed : edist e boolZeroUltra = 1 := by
    rw [edist_comm]
    exact edist_boolZeroUltra_eq_one_of_ne_zero he_ne
  rw [Metric.mem_eball, hed] at he_ball
  norm_num at he_ball

/-- Counterexample to Theorem 2.2 when `R = {0}`: `R = {0}` is a range set
and `Bool` is an ultraparacompact Hausdorff space, yet `ultraLebesgueNumberSet C {0} = ∅` for the
singleton open covering `C b = {b}`. -/
theorem not_ultraLebesgueNumberSet_nonempty_bool_zero :
    IsRangeSet ({0} : Set ℝ) ∧
      UltraparacompactSpace Bool ∧
      ¬ (ultraLebesgueNumberSet boolSingletonCover ({0} : Set ℝ)).Nonempty := by
  refine ⟨⟨by simp, by simp⟩, ultraparacompactSpace_bool, ?_⟩
  rintro ⟨d, r, hr0, hcov⟩
  obtain ⟨b, hb⟩ := hcov false
  have hfalse : false ∈ d.toContinuousPseudometric.openBall false r :=
    ContinuousPseudometric.mem_openBall_self d.toContinuousPseudometric false hr0
  have htrue : true ∈ d.toContinuousPseudometric.openBall false r := by
    rw [ContinuousPseudometric.mem_openBall_iff]
    change d false true < r
    have hd0 : d false true = 0 := by simpa using d.mem_range false true
    rwa [hd0]
  exact Bool.false_ne_true ((hb hfalse).trans (hb htrue).symm)

/-- Counterexample to Theorem 1.5 when `R = {0, 1}` (non-characteristic):
`ultraLebesgueNumberSet C {0, 1}` is not dense in `UltraContinuousPseudometric Bool {0, 1}`. -/
theorem not_dense_ultraLebesgueNumberSet_bool_zero_one :
    IsRangeSet ({0, 1} : Set ℝ) ∧
      UltraparacompactSpace Bool ∧
      ¬ Dense (ultraLebesgueNumberSet boolSingletonCover ({0, 1} : Set ℝ)) := by
  refine ⟨⟨fun x hx ↦ ?_, by simp⟩, ultraparacompactSpace_bool, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro hdense
    rw [EMetric.dense_iff] at hdense
    obtain ⟨e, he_ball, he_mem⟩ := hdense boolZeroUltra (1 / 2) (by norm_num)
    exact not_mem_eball_boolZeroUltra_half_of_ne_zero he_ball
      fun he0 ↦ not_mem_ultraLebesgueNumberSet_of_eq_zero he0 he_mem

/-- Counterexample to Theorem 1.6 when `R = {0, 1}` (non-characteristic):
`ultraUniformIdSet w {0, 1}` is not comeager in `UltraContinuousPseudometric Bool {0, 1}`. -/
theorem not_mem_residual_ultraUniformIdSet_bool_zero_one :
    IsRUltrametrizable Bool ({0, 1} : Set ℝ) ∧
      boolDiscreteArch ∈ compatibleMetricSet Bool ∧
      ultraUniformIdSet boolDiscreteArch ({0, 1} : Set ℝ) ∉
        residual (UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)) := by
  refine ⟨⟨boolDiscreteUltra, boolDiscreteUltra_mem_ultraCompatibleMetricSet⟩,
    boolDiscreteArch_mem_compatibleMetricSet, ?_⟩
  intro hres
  have _ : BaireSpace (UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)) :=
    baireSpace_ultraContinuousPseudometric Bool ({0, 1} : Set ℝ)
  have hdense : Dense (ultraUniformIdSet boolDiscreteArch ({0, 1} : Set ℝ)) :=
    dense_of_mem_residual hres
  rw [EMetric.dense_iff] at hdense
  obtain ⟨e, he_ball, he_mem⟩ := hdense boolZeroUltra (1 / 2) (by norm_num)
  refine not_mem_eball_boolZeroUltra_half_of_ne_zero he_ball fun he0 ↦ ?_
  obtain ⟨δ, hδ_pos, himp⟩ := he_mem (1 / 2) (by norm_num)
  have hlt := himp false true (by change e false true < δ; rwa [he0])
  simp [boolDiscreteArch, boolDiscreteUltra] at hlt
  linarith

/-- Counterexample to Theorem 1.7 when `R = {0, 1}`
(non-characteristic): `ultraCompatibleMetricSet Bool {0, 1}` is not comeager in
`UltraContinuousPseudometric Bool {0, 1}`. -/
theorem not_mem_residual_ultraCompatibleMetricSet_bool_zero_one :
    IsRUltrametrizable Bool ({0, 1} : Set ℝ) ∧
      ultraCompatibleMetricSet Bool ({0, 1} : Set ℝ) ∉
        residual (UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)) := by
  refine ⟨⟨boolDiscreteUltra, boolDiscreteUltra_mem_ultraCompatibleMetricSet⟩, fun hres ↦ ?_⟩
  have _ : BaireSpace (UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)) :=
    baireSpace_ultraContinuousPseudometric Bool ({0, 1} : Set ℝ)
  have hdense : Dense (ultraCompatibleMetricSet Bool ({0, 1} : Set ℝ)) :=
    dense_of_mem_residual hres
  rw [EMetric.dense_iff] at hdense
  obtain ⟨e, he_ball, he_mem⟩ := hdense boolZeroUltra (1 / 2) (by norm_num)
  exact not_mem_eball_boolZeroUltra_half_of_ne_zero he_ball
    fun he0 ↦ Bool.false_ne_true (he_mem.1 he0)

/-- Counterexample to Theorem 1.8 when `R = {0, 1}`
(non-characteristic): `ultraCompleteMetricSet Bool {0, 1}` is not comeager in
`UltraContinuousPseudometric Bool {0, 1}`. -/
theorem not_mem_residual_ultraCompleteMetricSet_bool_zero_one :
    IsCompletelyMetrizableSpace Bool ∧
      IsRUltrametrizable Bool ({0, 1} : Set ℝ) ∧
      ultraCompleteMetricSet Bool ({0, 1} : Set ℝ) ∉
        residual (UltraContinuousPseudometric Bool ({0, 1} : Set ℝ)) := by
  refine ⟨inferInstance, ⟨boolDiscreteUltra, boolDiscreteUltra_mem_ultraCompatibleMetricSet⟩, ?_⟩
  intro hres
  exact not_mem_residual_ultraCompatibleMetricSet_bool_zero_one.2
    (mem_of_superset hres (ultraCompleteMetricSet_subset_ultraCompatibleMetricSet Bool _))

end NonCharacteristicCounterexamples

section IntendedDomainWitnesses

/-- The harmonic range set `R = {0} ∪ {(n + 1)⁻¹ | n ∈ ℕ}`, the value set of the reciprocal
first-difference ultrametric on sequence spaces `ℕ → A`. -/
noncomputable def harmonicRangeSet : Set ℝ :=
  insert 0 (range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)

/-- `harmonicRangeSet` is a characteristic range set. -/
theorem isCharacteristicRangeSet_harmonicRangeSet :
    IsCharacteristicRangeSet harmonicRangeSet := by
  refine ⟨⟨?_, mem_insert 0 _⟩, fun z hz ↦ ?_⟩
  · intro x hx
    simp only [harmonicRangeSet, mem_insert_iff, mem_range] at hx
    rcases hx with rfl | ⟨n, rfl⟩
    · exact le_rfl
    · exact inv_nonneg.mpr (by positivity)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / z)
    refine ⟨((n : ℝ) + 1)⁻¹, Or.inr ⟨n, rfl⟩, inv_pos.mpr (by positivity), ?_⟩
    rw [inv_lt_comm₀ (by positivity) hz]
    rw [one_div] at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def piNatHarmonicUltra (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    UltraContinuousPseudometric (ℕ → A) harmonicRangeSet where
  dist := PiNat.invFirstDiffDist
  dist_self := PiNat.invFirstDiffDist_self
  dist_comm := PiNat.invFirstDiffDist_comm
  dist_triangle_max := PiNat.invFirstDiffDist_ultrametric
  continuous_dist := by
    let m : MetricSpace (ℕ → A) := PiNat.invFirstDiffMetricSpace A
    have htop : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
      PiNat.topologicalSpace_invFirstDiffMetricSpace_eq A
    have hcont : @Continuous ((ℕ → A) × (ℕ → A)) ℝ
        (@instTopologicalSpaceProd (ℕ → A) (ℕ → A)
          m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) _
        (fun p ↦ @Dist.dist (ℕ → A) m.toDist p.1 p.2) :=
      @continuous_dist (ℕ → A) m.toPseudoMetricSpace
    have hdist_eq : (fun p : (ℕ → A) × (ℕ → A) ↦ @Dist.dist (ℕ → A) m.toDist p.1 p.2) =
        fun p ↦ PiNat.invFirstDiffDist p.1 p.2 := by
      ext ⟨x, y⟩
      exact PiNat.invFirstDiffMetricSpace_dist_eq x y
    rw [hdist_eq] at hcont
    simpa only [htop] using hcont
  mem_range x y := by
    rcases eq_or_ne x y with rfl | hne
    · rw [PiNat.invFirstDiffDist_self]
      exact mem_insert 0 _
    · rw [PiNat.invFirstDiffDist_of_ne hne]
      exact Or.inr ⟨_, rfl⟩

private lemma piNatHarmonicUltra_mem_ultraCompatibleMetricSet
    (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    piNatHarmonicUltra A ∈ ultraCompatibleMetricSet (ℕ → A) harmonicRangeSet := by
  refine ⟨fun x y hxy0 ↦ (PiNat.invFirstDiffMetricSpace A).eq_of_dist_eq_zero hxy0, fun s ↦ ?_⟩
  exact PiNat.isOpen_iff_invFirstDiffDist s

/-- Intended-domain non-vacuity witness on Cantor space `ℕ → Bool`: `ℕ → Bool` is completely
metrizable and `harmonicRangeSet`-valued ultrametrizable, its spaces
`compatibleMetricSet (ℕ → Bool)` and `ultraCompatibleMetricSet (ℕ → Bool) harmonicRangeSet` are
nontrivial, and the main Baire category conclusions hold simultaneously on `ℕ → Bool`. -/
theorem piNatBool_intendedDomain_witness :
    IsCompletelyMetrizableSpace (ℕ → Bool) ∧
      IsCharacteristicRangeSet harmonicRangeSet ∧
      IsRUltrametrizable (ℕ → Bool) harmonicRangeSet ∧
      Nontrivial (compatibleMetricSet (ℕ → Bool)) ∧
      Nontrivial (ultraCompatibleMetricSet (ℕ → Bool) harmonicRangeSet) ∧
      BaireSpace (compatibleMetricSet (ℕ → Bool)) ∧
      BaireSpace (ultraCompatibleMetricSet (ℕ → Bool) harmonicRangeSet) := by
  have hchar := isCharacteristicRangeSet_harmonicRangeSet
  have hultra : IsRUltrametrizable (ℕ → Bool) harmonicRangeSet :=
    ⟨piNatHarmonicUltra Bool, piNatHarmonicUltra_mem_ultraCompatibleMetricSet Bool⟩
  let d₁ : UltraContinuousPseudometric (ℕ → Bool) harmonicRangeSet := piNatHarmonicUltra Bool
  let d₂ : UltraContinuousPseudometric (ℕ → Bool) harmonicRangeSet :=
    d₁.trunc (Or.inr ⟨1, rfl⟩) (inv_nonneg.mpr (by positivity))
  have hd₂_mem : d₂ ∈ ultraCompatibleMetricSet (ℕ → Bool) harmonicRangeSet := by
    have hd₁_mem := piNatHarmonicUltra_mem_ultraCompatibleMetricSet Bool
    refine ⟨fun x y hxy0 ↦ ?_, fun s ↦ ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩⟩
    · have hmin0 : min (d₁.dist x y) (((1 : ℕ) : ℝ) + 1)⁻¹ = 0 := hxy0
      rcases min_eq_iff.mp hmin0 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hd₁_mem.1 h1
      · norm_num at h2
    · obtain ⟨ε, hε, hsub⟩ := (hd₁_mem.2 s).mp hs x hx
      refine ⟨min ε (((1 : ℕ) : ℝ) + 1)⁻¹, lt_min hε (inv_pos.mpr (by positivity)),
        fun y hy ↦ hsub y ?_⟩
      change min (d₁.dist x y) (((1 : ℕ) : ℝ) + 1)⁻¹ < min ε (((1 : ℕ) : ℝ) + 1)⁻¹ at hy
      have hlt2 : min (d₁.dist x y) (((1 : ℕ) : ℝ) + 1)⁻¹ < (((1 : ℕ) : ℝ) + 1)⁻¹ :=
        hy.trans_le (min_le_right _ _)
      have hd1_lt2 : d₁.dist x y < (((1 : ℕ) : ℝ) + 1)⁻¹ := by
        by_contra! hge
        rw [min_eq_right hge] at hlt2
        exact lt_irrefl _ hlt2
      rw [min_eq_left hd1_lt2.le] at hy
      exact hy.trans_le (min_le_left _ _)
    · refine (hd₁_mem.2 s).mpr fun x hx ↦ ?_
      obtain ⟨ε, hε, hsub⟩ := hs x hx
      refine ⟨ε, hε, fun y hy ↦ hsub y ?_⟩
      change min (d₁.dist x y) (((1 : ℕ) : ℝ) + 1)⁻¹ < ε
      exact (min_le_left _ _).trans_lt hy
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    obtain ⟨x₀, y₀, _, hd1_eq1⟩ := PiNat.exists_ne_invFirstDiffDist_eq_one
    have hval : d₁.dist x₀ y₀ = d₂.dist x₀ y₀ :=
      congrFun (congrFun (congrArg UltraContinuousPseudometric.dist heq) x₀) y₀
    change PiNat.invFirstDiffDist x₀ y₀ =
      min (PiNat.invFirstDiffDist x₀ y₀) (((1 : ℕ) : ℝ) + 1)⁻¹ at hval
    rw [hd1_eq1] at hval
    norm_num at hval
  have hnt_ultra : Nontrivial (ultraCompatibleMetricSet (ℕ → Bool) harmonicRangeSet) :=
    ⟨⟨⟨d₁, piNatHarmonicUltra_mem_ultraCompatibleMetricSet Bool⟩, ⟨d₂, hd₂_mem⟩,
      fun h ↦ hd_ne (Subtype.ext_iff.mp h)⟩⟩
  have hnt_arch : Nontrivial (compatibleMetricSet (ℕ → Bool)) :=
    ⟨⟨⟨d₁.toContinuousPseudometric, piNatHarmonicUltra_mem_ultraCompatibleMetricSet Bool⟩,
      ⟨d₂.toContinuousPseudometric, hd₂_mem⟩,
      fun h ↦ hd_ne (UltraContinuousPseudometric.toContinuousPseudometric_injective
        (Subtype.ext_iff.mp h))⟩⟩
  exact ⟨inferInstance, hchar, hultra, hnt_arch, hnt_ultra,
    baireSpace_compatibleMetricSet (ℕ → Bool),
    baireSpace_ultraCompatibleMetricSet hchar.1 hultra⟩

/-- Intended-domain non-vacuity witness on the non-separable product `ℕ → ℝ` (equipped with the
product of the discrete topology on `ℝ`): `ℕ → ℝ` is completely metrizable, non-separable, and
`harmonicRangeSet`-valued ultrametrizable, and both `compatibleMetricSet` and
`ultraCompatibleMetricSet` are Baire spaces on `ℕ → ℝ`. -/
theorem piNatReal_intendedDomain_witness :
    let _ : TopologicalSpace ℝ := ⊥
    IsCompletelyMetrizableSpace (ℕ → ℝ) ∧
      ¬ TopologicalSpace.SeparableSpace (ℕ → ℝ) ∧
      IsRUltrametrizable (ℕ → ℝ) harmonicRangeSet ∧
      BaireSpace (compatibleMetricSet (ℕ → ℝ)) ∧
      BaireSpace (ultraCompatibleMetricSet (ℕ → ℝ) harmonicRangeSet) := by
  let _ : TopologicalSpace ℝ := ⊥
  have _ : DiscreteTopology ℝ := ⟨rfl⟩
  have hcomp : IsCompletelyMetrizableSpace (ℕ → ℝ) := inferInstance
  have hnonsep : ¬ TopologicalSpace.SeparableSpace (ℕ → ℝ) := by
    intro hsep
    obtain ⟨s, hsc, hsd⟩ := hsep
    have hsurj : ∀ r : ℝ, ∃ x ∈ s, x 0 = r := by
      intro r
      have hopen : IsOpen ((fun x : ℕ → ℝ ↦ x 0) ⁻¹' ({r} : Set ℝ)) :=
        (isOpen_discrete {r}).preimage (continuous_apply 0)
      obtain ⟨x, hxs, hxr⟩ := hsd.exists_mem_open hopen ⟨fun _ ↦ r, rfl⟩
      exact ⟨x, hxs, hxr⟩
    choose f hf_mem hf_eq using hsurj
    have hinj : Function.Injective f := fun r₁ r₂ h ↦ by
      have := congrFun h 0
      rwa [hf_eq r₁, hf_eq r₂] at this
    have hcount_real : Set.Countable (univ : Set ℝ) := by
      have : (univ : Set ℝ) ⊆ f ⁻¹' s := fun r _ ↦ hf_mem r
      exact (hsc.preimage hinj).mono this
    exact Cardinal.not_countable_real hcount_real
  have hultra : IsRUltrametrizable (ℕ → ℝ) harmonicRangeSet :=
    ⟨piNatHarmonicUltra ℝ, piNatHarmonicUltra_mem_ultraCompatibleMetricSet ℝ⟩
  exact ⟨hcomp, hnonsep, hultra,
    baireSpace_compatibleMetricSet (ℕ → ℝ),
    baireSpace_ultraCompatibleMetricSet isCharacteristicRangeSet_harmonicRangeSet.1 hultra⟩

end IntendedDomainWitnesses

end Papers.arxiv_2402_04565
