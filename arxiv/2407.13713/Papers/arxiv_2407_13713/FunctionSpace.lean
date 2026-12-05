module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Tanusri Senapati, Debmalya
   Sain, "Orthogonality of bilinear forms and application to matrices", arXiv:2407.13713v1,
   https://arxiv.org/abs/2407.13713v1, DOI: https://doi.org/10.1016/j.laa.2020.12.032. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Birkhoff--James Orthogonality in Function Spaces and Operator Restrictions

This module formalizes Section 1 and Section 2 (up to the operator unit-sphere corollaries) of
Saikat Roy, Tanusri Senapati, and Debmalya Sain, *Orthogonality of bilinear forms and application to
matrices* (`main.tex`, lines 81--199), proving each theorem directly
by the paper's compactness, convex-combination, and open-separation arguments over the canonical
carriers of `PaperLib.Analysis.NormedSpace.ContinuousMapOrthogonality`.

## Main declarations

* `Papers.«arxiv-2407.13713».ContinuousMap`
  `.isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus`:
  characterization of Birkhoff--James orthogonality `f ⊥_B g` in `C(U, X)` over a compact space
  `U` via `NormedSpace.birkhoffPlus` and `NormedSpace.birkhoffMinus` at norm-attaining points.
* `Papers.«arxiv-2407.13713».ContinuousMap`
  `.isBirkhoffOrthogonal_iff_exists_pointwise_of_isConnected`:
  pointwise Birkhoff--James orthogonality characterization when `f.normAttainmentSet` is connected.
* `Papers.«arxiv-2407.13713».ContinuousMap.sinPiIcc_isBirkhoffOrthogonal_constOne_not_pointwise`:
  explicit counterexample on `C([0, 2], ℝ)` with `f(u) = sin (π * u)` and `g(u) = 1` showing that
  connectedness of `f.normAttainmentSet` cannot be dropped.
* `Papers.«arxiv-2407.13713».ContinuousMap`
  `.exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal`:
  preconnected-subset equivalence between simultaneous forward/backward half-space attainment and
  pointwise orthogonality.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.not_forall_finDim_isBirkhoffOrthogonal_iff_birkhoffPlus_minus`:
  formal disproof on `Fin 0 → ℝ` of the finite-dimensional operator corollary as stated in the
  source.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus`:
  sharp repaired operator characterization over proper nontrivial real normed spaces.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg` and
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.exists_pointwise_isBirkhoffOrthogonal_of_normAttainmentSet_eq_union_neg`:
  connected antipodal norm-attainment characterization and one-way corollary for operators on proper
  real normed spaces.
* `Papers.«arxiv-2407.13713».ContinuousLinearMap.fin2Proj_isBirkhoffOrthogonal_connected_witness`:
  explicit non-Hilbert Banach-space witness on `ℓ^∞_2 = Fin 2 → ℝ` realizing
  `T.normAttainmentSet = D ∪ (-D)` for a connected unit-sphere face `D` and `T ⊥_B A`.

## Source correspondence

- Source paper: `main.tex` (Sections 1--2, lines 1--199).
- `\label{realcontinuity}` (lines 111--145):
  `Papers.«arxiv-2407.13713».ContinuousMap`
  `.isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus`
  (generalizes the source by dropping the unused hypothesis `g ≠ 0`).
- `\label{connectedcontinuity}` (lines 149--162):
  `Papers.«arxiv-2407.13713».ContinuousMap.isBirkhoffOrthogonal_iff_exists_pointwise_of_isConnected`
  (omits the unused hypothesis `f ≠ 0`, which is not required since `IsConnected` implies
  `Nonempty U`).
- `Example` on `[0, 2]` (lines 166--168):
  `Papers.«arxiv-2407.13713».ContinuousMap.sinPiIcc_isBirkhoffOrthogonal_constOne_not_pointwise`.
- `\label{componentcontinuity}` (lines 172--176):
  `Papers.«arxiv-2407.13713».ContinuousMap`
  `.exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal`
  (generalizes the source by omitting unused `CompactSpace U`, `f ≠ 0`, `g ≠ 0`, and
  `D ⊆ f.normAttainmentSet`, and weakening `IsConnected D` to `IsPreconnected D`).
- `\label{linearoperator}` (lines 180--190):
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.not_forall_finDim_isBirkhoffOrthogonal_iff_birkhoffPlus_minus` and
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus`
  (repaired with `[Nontrivial X]` and generalized to `[ProperSpace X]` and distinct codomain `Y`).
- `\label{linearoperatorconnected}` (lines 192--198):
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg` and
  `Papers.«arxiv-2407.13713».ContinuousLinearMap`
  `.exists_pointwise_isBirkhoffOrthogonal_of_normAttainmentSet_eq_union_neg`
  (generalizes finite-dimensional Banach spaces to `[ProperSpace X]` and `X →L[ℝ] Y`).
-/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Papers.arxiv_2407_13713

namespace ContinuousMap

section FunctionSpaceTheorems

variable {U X : Type*} [TopologicalSpace U] [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_mem_normAttainmentSet_mem_birkhoffPlus [CompactSpace U] [Nonempty U]
    {f g : C(U, X)} (h : NormedSpace.IsBirkhoffOrthogonal ℝ f g) :
    ∃ u₁ ∈ f.normAttainmentSet, g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) := by
  classical
  by_contra hno
  push Not at hno
  have hdrop : ∀ u : f.normAttainmentSet, ∃ t : ℝ, 0 < t ∧ ‖f u.1 + t • g u.1‖ < ‖f‖ := by
    intro u
    have hnot := hno u.1 u.2
    rw [NormedSpace.mem_birkhoffPlus_iff] at hnot
    push Not at hnot
    obtain ⟨t, ht0, hlt⟩ := hnot
    have htu : ‖f u.1‖ = ‖f‖ := (_root_.ContinuousMap.mem_normAttainmentSet_iff f).mp u.2
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h0 ↦ by
      rw [← h0, zero_smul, add_zero] at hlt
      exact hlt.false)
    exact ⟨t, ht_pos, htu ▸ hlt⟩
  let tFun : f.normAttainmentSet → ℝ := fun u ↦ (hdrop u).choose
  have htFun_pos : ∀ u : f.normAttainmentSet, 0 < tFun u := fun u ↦ (hdrop u).choose_spec.1
  have htFun_lt : ∀ u : f.normAttainmentSet, ‖f u.1 + tFun u • g u.1‖ < ‖f‖ :=
    fun u ↦ (hdrop u).choose_spec.2
  let W : f.normAttainmentSet → Set U := fun u ↦ {v : U | ‖f v + tFun u • g v‖ < ‖f‖}
  have hW_open : ∀ u : f.normAttainmentSet, IsOpen (W u) := fun u ↦
    isOpen_lt (by fun_prop) continuous_const
  have hW_cov : f.normAttainmentSet ⊆ ⋃ u : f.normAttainmentSet, W u := fun v hv ↦
    Set.mem_iUnion.mpr ⟨⟨v, hv⟩, htFun_lt ⟨v, hv⟩⟩
  obtain ⟨s, hs⟩ := f.isCompact_normAttainmentSet.elim_finite_subcover W hW_open hW_cov
  obtain ⟨u₀, hu₀⟩ := f.normAttainmentSet_nonempty
  have hs_ne : s.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hs hu₀) with ⟨u, hus, _⟩
    exact ⟨u, hus⟩
  let t₀ : ℝ := s.inf' hs_ne tFun
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ htFun_pos u
  let WUnion : Set U := ⋃ u ∈ s, W u
  have hWUnion_open : IsOpen WUnion := isOpen_biUnion fun u _ ↦ hW_open u
  have hWUnion_lt : ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ v ∈ WUnion, ‖f v + t • g v‖ < ‖f‖ := by
    intro t ht_pos ht_le v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨u, hus, hvu⟩
    exact NormedSpace.norm_add_smul_lt_of_norm_le (f.norm_coe_le_norm v) (htFun_pos u) hvu
      ht_pos (ht_le.trans (Finset.inf'_le tFun hus))
  let K : Set U := WUnionᶜ
  have hK_compact : IsCompact K := hWUnion_open.isClosed_compl.isCompact
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hall : ∀ v : U, ‖(f + t₀ • g) v‖ < ‖f‖ := fun v ↦ by
      have hv : v ∈ WUnion := by
        by_contra hnv
        have hmem : v ∈ K := hnv
        rw [hK_empty] at hmem
        exact hmem
      simpa using hWUnion_lt t₀ ht₀_pos le_rfl v hv
    have hnorm_lt : ‖f + t₀ • g‖ < ‖f‖ :=
      (_root_.ContinuousMap.norm_lt_iff_of_nonempty (f + t₀ • g)).mpr hall
    exact not_lt_of_ge (NormedSpace.isBirkhoffOrthogonal_def.mp h t₀) hnorm_lt
  · obtain ⟨v₀, hv₀K, hv₀_max⟩ := hK_compact.exists_isMaxOn hK_ne f.continuous.norm.continuousOn
    have hv₀_notM : v₀ ∉ f.normAttainmentSet := fun hv₀M ↦ hv₀K (hs hv₀M)
    have hv₀_lt : ‖f v₀‖ < ‖f‖ :=
      lt_of_le_of_ne (f.norm_coe_le_norm v₀) (fun heq ↦ hv₀_notM heq)
    let δ : ℝ := ‖f‖ - ‖f v₀‖
    have hδ_pos : 0 < δ := sub_pos.mpr hv₀_lt
    let denom : ℝ := 2 * (‖g‖ + 1)
    have hdenom_pos : 0 < denom := by positivity
    let t : ℝ := min t₀ (δ / denom)
    have ht_pos : 0 < t := lt_min ht₀_pos (div_pos hδ_pos hdenom_pos)
    have hall : ∀ v : U, ‖(f + t • g) v‖ < ‖f‖ := fun v ↦ by
      by_cases hv : v ∈ WUnion
      · simpa using hWUnion_lt t ht_pos (min_le_left _ _) v hv
      · have hvK : v ∈ K := hv
        have hfv_le : ‖f v‖ ≤ ‖f v₀‖ := hv₀_max hvK
        have htg : t * ‖g v‖ < δ := by
          have hg_le : ‖g v‖ ≤ ‖g‖ := g.norm_coe_le_norm v
          have ht_div : t ≤ δ / denom := min_le_right _ _
          have h1 : t * ‖g v‖ ≤ (δ / denom) * ‖g‖ :=
            mul_le_mul ht_div hg_le (norm_nonneg _) (div_pos hδ_pos hdenom_pos).le
          have h2 : (δ / denom) * ‖g‖ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
            dsimp [denom]
            nlinarith [norm_nonneg g]
          exact h1.trans_lt h2
        calc
          ‖(f + t • g) v‖ = ‖f v + t • g v‖ := rfl
          _ ≤ ‖f v‖ + ‖t • g v‖ := norm_add_le _ _
          _ = ‖f v‖ + t * ‖g v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ < ‖f v₀‖ + δ := by linarith
          _ = ‖f‖ := by dsimp [δ]; ring
    have hnorm_lt : ‖f + t • g‖ < ‖f‖ :=
      (_root_.ContinuousMap.norm_lt_iff_of_nonempty (f + t • g)).mpr hall
    exact not_lt_of_ge (NormedSpace.isBirkhoffOrthogonal_def.mp h t) hnorm_lt

private lemma isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus_of_nonempty
    [CompactSpace U] [Nonempty U] (f g : C(U, X)) :
    NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      ∃ u₁ ∈ f.normAttainmentSet, ∃ u₂ ∈ f.normAttainmentSet,
        g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) ∧ g u₂ ∈ NormedSpace.birkhoffMinus (f u₂) := by
  constructor
  · intro h
    obtain ⟨u₁, hu₁, hg₁⟩ := exists_mem_normAttainmentSet_mem_birkhoffPlus h
    obtain ⟨u₂, hu₂, hg₂⟩ := exists_mem_normAttainmentSet_mem_birkhoffPlus
      (NormedSpace.isBirkhoffOrthogonal_neg_right.mpr h)
    refine ⟨u₁, hu₁, u₂, hu₂, hg₁, NormedSpace.neg_mem_birkhoffPlus_iff.mp ?_⟩
    simpa using hg₂
  · rintro ⟨u₁, hu₁, u₂, hu₂, hg₁, hg₂⟩
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rw [NormedSpace.mem_birkhoffPlus_iff] at hg₁
    rw [NormedSpace.mem_birkhoffMinus_iff] at hg₂
    rcases le_total 0 c with hc | hc
    · calc
        ‖f‖ = ‖f u₁‖ := ((_root_.ContinuousMap.mem_normAttainmentSet_iff f).mp hu₁).symm
        _ ≤ ‖f u₁ + c • g u₁‖ := hg₁ c hc
        _ = ‖(f + c • g) u₁‖ := rfl
        _ ≤ ‖f + c • g‖ := (f + c • g).norm_coe_le_norm u₁
    · calc
        ‖f‖ = ‖f u₂‖ := ((_root_.ContinuousMap.mem_normAttainmentSet_iff f).mp hu₂).symm
        _ ≤ ‖f u₂ + c • g u₂‖ := hg₂ c hc
        _ = ‖(f + c • g) u₂‖ := rfl
        _ ≤ ‖f + c • g‖ := (f + c • g).norm_coe_le_norm u₂

/-- Over a compact topological space `U`, a nonzero continuous map `f : C(U, X)` is
Birkhoff--James orthogonal to `g : C(U, X)` if and only if there exist
`u₁, u₂ ∈ f.normAttainmentSet` such that `g u₁ ∈ NormedSpace.birkhoffPlus (f u₁)` and
`g u₂ ∈ NormedSpace.birkhoffMinus (f u₂)`. -/
theorem isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus
    [CompactSpace U] {f : C(U, X)} (hf : f ≠ 0) (g : C(U, X)) :
    NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      ∃ u₁ ∈ f.normAttainmentSet, ∃ u₂ ∈ f.normAttainmentSet,
        g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) ∧ g u₂ ∈ NormedSpace.birkhoffMinus (f u₂) := by
  have : Nonempty U := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hf (by ext u; exact (IsEmpty.false u).elim)
  exact isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus_of_nonempty f g

/-- On a preconnected subset `D` of a topological space `U`, simultaneous existence of points
`u₁, u₂ ∈ D` with `g u₁ ∈ NormedSpace.birkhoffPlus (f u₁)` and
`g u₂ ∈ NormedSpace.birkhoffMinus (f u₂)` is equivalent to existence of `u₀ ∈ D` with
`f u₀` Birkhoff--James orthogonal to `g u₀`. -/
theorem exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal
    {f g : C(U, X)} {D : Set U} (hD : IsPreconnected D) :
    (∃ u₁ ∈ D, ∃ u₂ ∈ D,
      g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) ∧ g u₂ ∈ NormedSpace.birkhoffMinus (f u₂)) ↔
      ∃ u₀ ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (f u₀) (g u₀) := by
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hg₁, hg₂⟩
    by_contra hno
    push Not at hno
    let A : Set U := {u : U | ∃ t : ℝ, t < 0 ∧ ‖f u + t • g u‖ < ‖f u‖}
    let B : Set U := {u : U | ∃ t : ℝ, 0 < t ∧ ‖f u + t • g u‖ < ‖f u‖}
    have hA_open : IsOpen A := by
      have hA_eq : A = ⋃ t : {t : ℝ // t < 0}, {u : U | ‖f u + t.1 • g u‖ < ‖f u‖} := by
        ext u
        simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
        exact ⟨fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, hlt⟩, fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, hlt⟩⟩
      rw [hA_eq]
      exact isOpen_iUnion fun t ↦ isOpen_lt (by fun_prop) (by fun_prop)
    have hB_open : IsOpen B := by
      have hB_eq : B = ⋃ t : {t : ℝ // 0 < t}, {u : U | ‖f u + t.1 • g u‖ < ‖f u‖} := by
        ext u
        simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
        exact ⟨fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, hlt⟩, fun ⟨t, ht, hlt⟩ ↦ ⟨t, ht, hlt⟩⟩
      rw [hB_eq]
      exact isOpen_iUnion fun t ↦ isOpen_lt (by fun_prop) (by fun_prop)
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro u huA huB
      obtain ⟨t, ht, hlt⟩ := huB
      exact not_lt_of_gt (NormedSpace.norm_lt_of_exists_neg_norm_lt huA ht) hlt
    have hnotA_iff : ∀ u : U, u ∉ A ↔ g u ∈ NormedSpace.birkhoffMinus (f u) := by
      intro u
      rw [NormedSpace.mem_birkhoffMinus_iff]
      simp only [A, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
      refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ h t ht.le⟩
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact h t hlt
      · simp
    have hnotB_iff : ∀ u : U, u ∉ B ↔ g u ∈ NormedSpace.birkhoffPlus (f u) := by
      intro u
      rw [NormedSpace.mem_birkhoffPlus_iff]
      simp only [B, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
      refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ h t ht.le⟩
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact h t hlt
      · simp
    have hD_sub : D ⊆ A ∪ B := by
      intro u huD
      have hnot_orth := hno u huD
      rw [NormedSpace.isBirkhoffOrthogonal_iff_mem_birkhoffPlus_and_mem_birkhoffMinus] at hnot_orth
      by_contra huAB
      rw [Set.mem_union, not_or] at huAB
      exact hnot_orth ⟨(hnotB_iff u).mp huAB.2, (hnotA_iff u).mp huAB.1⟩
    rcases hD.subset_or_subset hA_open hB_open hAB_disj hD_sub with hDA | hDB
    · exact (hnotA_iff u₂).mpr hg₂ (hDA hu₂)
    · exact (hnotB_iff u₁).mpr hg₁ (hDB hu₁)
  · rintro ⟨u₀, hu₀, h0⟩
    rw [NormedSpace.isBirkhoffOrthogonal_iff_mem_birkhoffPlus_and_mem_birkhoffMinus] at h0
    exact ⟨u₀, hu₀, u₀, hu₀, h0.1, h0.2⟩

/-- If `U` is compact and `f.normAttainmentSet` is connected, then `f` is Birkhoff--James
orthogonal to `g` in `C(U, X)` if and only if there exists `u₀ ∈ f.normAttainmentSet` with
`f u₀` Birkhoff--James orthogonal to `g u₀` in `X`. -/
theorem isBirkhoffOrthogonal_iff_exists_pointwise_of_isConnected
    [CompactSpace U] {f : C(U, X)} (hM : IsConnected f.normAttainmentSet) (g : C(U, X)) :
    NormedSpace.IsBirkhoffOrthogonal ℝ f g ↔
      ∃ u₀ ∈ f.normAttainmentSet, NormedSpace.IsBirkhoffOrthogonal ℝ (f u₀) (g u₀) := by
  obtain ⟨u, _⟩ := hM.nonempty
  have : Nonempty U := ⟨u⟩
  rw [isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus_of_nonempty f g,
    exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal hM.isPreconnected]

end FunctionSpaceTheorems

section DisconnectedExample

private lemma sin_pi_mul_eq_one_iff_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.sin (Real.pi * u) = 1 ↔ u = 1 / 2 := by
  refine ⟨fun h1 ↦ ?_, fun hu ↦ ?_⟩
  · have hlt_pi : Real.pi * u ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have hsub0 : 0 ≤ Real.pi * u - Real.pi := sub_nonneg.mpr hgt.le
      have hsub_pi : Real.pi * u - Real.pi ≤ Real.pi := by nlinarith [Real.pi_pos]
      have hsin_nonpos : Real.sin (Real.pi * u) ≤ 0 := by
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hsub0 hsub_pi
        rw [show Real.pi * u - Real.pi = Real.pi * u + (-Real.pi) by ring, Real.sin_add,
          Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi] at hsin
        linarith
      linarith
    have hpi_nonneg : 0 ≤ Real.pi * u := mul_nonneg Real.pi_nonneg hu0
    rcases le_total (Real.pi * u) (Real.pi / 2) with hle | hge
    · have heq : Real.pi * u = Real.pi / 2 := by
        by_contra hne
        have hlt : Real.pi * u < Real.pi / 2 := lt_of_le_of_ne hle hne
        have hmono := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hle⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
        rw [Real.sin_pi_div_two, h1] at hmono
        exact lt_irrefl 1 hmono
      exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    · have heq : Real.pi * u = Real.pi / 2 := by
        by_contra hne
        have hlt : Real.pi / 2 < Real.pi * u := lt_of_le_of_ne hge (Ne.symm hne)
        have hsub_lt : Real.pi - Real.pi * u < Real.pi / 2 := by linarith
        have hmono := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hsub_lt
        rw [Real.sin_pi_sub, Real.sin_pi_div_two, h1] at hmono
        exact lt_irrefl 1 hmono
      exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  · rw [hu, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma abs_sin_pi_mul_eq_one_iff {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    |Real.sin (Real.pi * u)| = 1 ↔ u = 1 / 2 ∨ u = 3 / 2 := by
  rw [abs_eq zero_le_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with h1 | hm1
    · exact Or.inl ((sin_pi_mul_eq_one_iff_of_mem_Icc hu0 hu2).mp h1)
    · have hgt_pi : 1 ≤ u := by
        by_contra hlt
        push Not at hlt
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg hu0)
          (by nlinarith [Real.pi_pos])
        linarith
      have hsin_sub : Real.sin (Real.pi * (u - 1)) = 1 := by
        rw [mul_sub, mul_one, show Real.pi * u - Real.pi = Real.pi * u + (-Real.pi) by ring,
          Real.sin_add, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
        linarith
      have hu1_eq : u - 1 = 1 / 2 :=
        (sin_pi_mul_eq_one_iff_of_mem_Icc (sub_nonneg.mpr hgt_pi) (by linarith)).mp hsin_sub
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two])
    · refine Or.inr ?_
      rw [show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]

/-- Counterexample on `C([0, 2], ℝ)` showing that the connectedness hypothesis cannot be dropped
from the pointwise Birkhoff--James orthogonality characterization: for `f(u) = sin (π * u)` and
`g(u) = 1` on `[0, 2]`, `f` and `g` are nonzero, `f.normAttainmentSet = {1 / 2, 3 / 2}` is
disconnected, `g (1 / 2) ∈ NormedSpace.birkhoffPlus (f (1 / 2))`,
`g (3 / 2) ∈ NormedSpace.birkhoffMinus (f (3 / 2))`, and `f` is Birkhoff--James orthogonal to `g`,
yet `g v ≠ 0` and `f v` fails to be Birkhoff--James orthogonal to `g v` at every
`v ∈ f.normAttainmentSet`. -/
theorem sinPiIcc_isBirkhoffOrthogonal_constOne_not_pointwise :
    let u₁ : Set.Icc (0 : ℝ) 2 := ⟨1 / 2, by norm_num⟩
    let u₂ : Set.Icc (0 : ℝ) 2 := ⟨3 / 2, by norm_num⟩
    let f : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun u ↦ Real.sin (Real.pi * (u : ℝ)), by fun_prop⟩
    let g : C(Set.Icc (0 : ℝ) 2, ℝ) := ContinuousMap.const _ 1
    (f ≠ 0 ∧ g ≠ 0) ∧
      f.normAttainmentSet = {u₁, u₂} ∧
      ¬ IsConnected f.normAttainmentSet ∧
      (g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) ∧ g u₂ ∈ NormedSpace.birkhoffMinus (f u₂)) ∧
      NormedSpace.IsBirkhoffOrthogonal ℝ f g ∧
      ∀ v ∈ f.normAttainmentSet, g v ≠ 0 ∧ ¬ NormedSpace.IsBirkhoffOrthogonal ℝ (f v) (g v) := by
  intro u₁ u₂ f g
  have : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨u₁⟩
  have hfu₁ : f u₁ = 1 := by
    change Real.sin (Real.pi * (1 / 2 : ℝ)) = 1
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hfu₂ : f u₂ = -1 := by
    change Real.sin (Real.pi * (3 / 2 : ℝ)) = -1
    rw [show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hgu₁ : g u₁ = 1 := rfl
  have hgu₂ : g u₂ = 1 := rfl
  have hf_ne : f ≠ 0 := by
    intro h0
    have hu : f u₁ = 0 := by simpa using DFunLike.congr_fun h0 u₁
    linarith [hfu₁]
  have hg_ne : g ≠ 0 := by
    intro h0
    have hu : g u₁ = 0 := by simpa using DFunLike.congr_fun h0 u₁
    linarith [hgu₁]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (_root_.ContinuousMap.norm_le f zero_le_one).mpr fun u ↦ ?_
      simpa [f, Real.norm_eq_abs] using Real.abs_sin_le_one (Real.pi * u)
    · simpa [hfu₁] using f.norm_coe_le_norm u₁
  have hM : f.normAttainmentSet = {u₁, u₂} := by
    ext u
    rw [_root_.ContinuousMap.mem_normAttainmentSet_iff, hf_norm, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    change |Real.sin (Real.pi * (u : ℝ))| = 1 ↔ u = u₁ ∨ u = u₂
    rw [abs_sin_pi_mul_eq_one_iff u.2.1 u.2.2, Subtype.ext_iff, Subtype.ext_iff]
  have hnot_conn : ¬ IsConnected f.normAttainmentSet := by
    intro hconn
    let U₁ : Set (Set.Icc (0 : ℝ) 2) := Subtype.val ⁻¹' Set.Iio 1
    let U₂ : Set (Set.Icc (0 : ℝ) 2) := Subtype.val ⁻¹' Set.Ioi 1
    have hU₁ : IsOpen U₁ := isOpen_Iio.preimage continuous_subtype_val
    have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage continuous_subtype_val
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact lt_asymm hx₁ hx₂
    have hsub : f.normAttainmentSet ⊆ U₁ ∪ U₂ := by
      intro u hu
      rw [hM, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact Or.inl (by change (1 / 2 : ℝ) < 1; norm_num)
      · exact Or.inr (by change (1 : ℝ) < 3 / 2; norm_num)
    rcases hconn.isPreconnected.subset_or_subset hU₁ hU₂ hdisj hsub with h₁ | h₂
    · have hu₂M : u₂ ∈ f.normAttainmentSet := by rw [hM]; exact Or.inr rfl
      have hbad : (3 / 2 : ℝ) < 1 := h₁ hu₂M
      norm_num at hbad
    · have hu₁M : u₁ ∈ f.normAttainmentSet := by rw [hM]; exact Or.inl rfl
      have hbad : (1 : ℝ) < 1 / 2 := h₂ hu₁M
      norm_num at hbad
  have hg₁ : g u₁ ∈ NormedSpace.birkhoffPlus (f u₁) := by
    rw [Real.mem_birkhoffPlus_iff, hfu₁, hgu₁]
    exact Or.inr (by norm_num)
  have hg₂ : g u₂ ∈ NormedSpace.birkhoffMinus (f u₂) := by
    rw [Real.mem_birkhoffMinus_iff, hfu₂, hgu₂]
    exact Or.inr (by norm_num)
  have horth : NormedSpace.IsBirkhoffOrthogonal ℝ f g :=
    (isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus hf_ne g).mpr
      ⟨u₁, by rw [hM]; exact Or.inl rfl, u₂, by rw [hM]; exact Or.inr rfl, hg₁, hg₂⟩
  have hnot_pt :
      ∀ v ∈ f.normAttainmentSet, g v ≠ 0 ∧ ¬ NormedSpace.IsBirkhoffOrthogonal ℝ (f v) (g v) := by
    intro v hv
    have hgv_ne : g v ≠ 0 := by simp [g]
    refine ⟨hgv_ne, fun hv_orth ↦ ?_⟩
    rw [hM, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · have hlt := NormedSpace.isBirkhoffOrthogonal_def.mp hv_orth (-1)
      simp only [hfu₁, hgu₁, smul_eq_mul, mul_one, Real.norm_eq_abs] at hlt
      norm_num at hlt
    · have hlt := NormedSpace.isBirkhoffOrthogonal_def.mp hv_orth 1
      simp only [hfu₂, hgu₂, smul_eq_mul, one_mul, Real.norm_eq_abs] at hlt
      norm_num at hlt
  exact ⟨⟨hf_ne, hg_ne⟩, hM, hnot_conn, ⟨hg₁, hg₂⟩, horth, hnot_pt⟩

end DisconnectedExample

end ContinuousMap

namespace ContinuousLinearMap

section OperatorOrthogonality

/-- Formal disproof of the unguarded finite-dimensional operator characterization: without a
nontriviality assumption (`Nontrivial X` / positive dimension), the equivalence fails on the
zero-dimensional real Banach space `X = Fin 0 → ℝ` with `T = A = 0`, where `0 ⊥_B 0` holds
while `T.normAttainmentSet = ∅`. -/
theorem not_forall_finDim_isBirkhoffOrthogonal_iff_birkhoffPlus_minus :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        [CompleteSpace X] (T A : X →L[ℝ] X),
      NormedSpace.IsBirkhoffOrthogonal ℝ T A ↔
        ∃ x ∈ T.normAttainmentSet, ∃ y ∈ T.normAttainmentSet,
          A x ∈ NormedSpace.birkhoffPlus (T x) ∧ A y ∈ NormedSpace.birkhoffMinus (T y)) := by
  intro hall
  obtain ⟨horth, hM⟩ :=
    _root_.ContinuousLinearMap.isBirkhoffOrthogonal_zero_fin0_and_normAttainmentSet_eq_empty
  have hequiv := hall (Fin 0 → ℝ) 0 0
  obtain ⟨x, hx, _⟩ := hequiv.mp horth
  rw [hM] at hx
  exact hx

/-- **Repaired operator Birkhoff--James characterization**: for continuous linear operators
`T, A : X →L[ℝ] Y` from a proper nontrivial real normed space `X` to a real normed space `Y`,
`T` is Birkhoff--James orthogonal to `A` if and only if there exist `x, y ∈ T.normAttainmentSet`
with `A x ∈ NormedSpace.birkhoffPlus (T x)` and `A y ∈ NormedSpace.birkhoffMinus (T y)`. -/
theorem operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T A : X →L[ℝ] Y) :
    NormedSpace.IsBirkhoffOrthogonal ℝ T A ↔
      ∃ x ∈ T.normAttainmentSet, ∃ y ∈ T.normAttainmentSet,
        A x ∈ NormedSpace.birkhoffPlus (T x) ∧ A y ∈ NormedSpace.birkhoffMinus (T y) := by
  have : Nonempty (Metric.sphere (0 : X) 1) := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    refine ⟨⟨‖x₀‖⁻¹ • x₀, ?_⟩⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [_root_.ContinuousLinearMap.isBirkhoffOrthogonal_iff_restrictSphere]
  constructor
  · intro hsp
    by_cases hT : T.restrictSphere = 0
    · obtain ⟨u₀⟩ := this
      have hT0 : T = 0 := by
        ext x
        by_cases hx : x = 0
        · simp [hx]
        · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
          let u : Metric.sphere (0 : X) 1 := ⟨‖x‖⁻¹ • x, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']⟩
          have hTu : T u.1 = 0 := by
            simpa [_root_.ContinuousLinearMap.restrictSphere_apply] using DFunLike.congr_fun hT u
          have hx_eq : x = ‖x‖ • u.1 := by
            simp [u, smul_smul, hxp.ne']
          rw [hx_eq, map_smul, hTu, smul_zero, zero_apply]
      have huM : u₀.1 ∈ T.normAttainmentSet := by
        have hnorm : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
        simp [hT0, hnorm]
      refine ⟨u₀.1, huM, u₀.1, huM, ?_, ?_⟩
      · simp [hT0, NormedSpace.birkhoffPlus_zero]
      · simp [hT0, NormedSpace.birkhoffMinus_zero]
    · obtain ⟨x, hx, y, hy, hx_plus, hy_minus⟩ :=
        (ContinuousMap.isBirkhoffOrthogonal_iff_exists_mem_birkhoffPlus_and_mem_birkhoffMinus
          hT A.restrictSphere).mp hsp
      exact ⟨x.1, (_root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphere_iff T).mp hx,
        y.1, (_root_.ContinuousLinearMap.mem_normAttainmentSet_restrictSphere_iff T).mp hy,
        hx_plus, hy_minus⟩
  · rintro ⟨x, hx, y, hy, hx_plus, hy_minus⟩
    rw [← _root_.ContinuousLinearMap.isBirkhoffOrthogonal_iff_restrictSphere,
      NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rw [NormedSpace.mem_birkhoffPlus_iff] at hx_plus
    rw [NormedSpace.mem_birkhoffMinus_iff] at hy_minus
    rcases le_total 0 c with hc | hc
    · have hxS := (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hx
      calc
        ‖T‖ = ‖T x‖ := hxS.2.symm
        _ ≤ ‖T x + c • A x‖ := hx_plus c hc
        _ = ‖(T + c • A) x‖ := rfl
        _ ≤ ‖T + c • A‖ * ‖x‖ := (T + c • A).le_opNorm x
        _ = ‖T + c • A‖ := by rw [hxS.1, mul_one]
    · have hyS := (_root_.ContinuousLinearMap.mem_normAttainmentSet_iff T).mp hy
      calc
        ‖T‖ = ‖T y‖ := hyS.2.symm
        _ ≤ ‖T y + c • A y‖ := hy_minus c hc
        _ = ‖(T + c • A) y‖ := rfl
        _ ≤ ‖T + c • A‖ * ‖y‖ := (T + c • A).le_opNorm y
        _ = ‖T + c • A‖ := by rw [hyS.1, mul_one]

/-- If `X` is a proper real normed space and `T.normAttainmentSet = D ∪ (-D)` for a connected
subset `D ⊆ Metric.sphere (0 : X) 1`, then `T` is Birkhoff--James orthogonal to `A` if and only if
there exists `x ∈ D` such that `T x` is Birkhoff--James orthogonal to `A x`. -/
theorem operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T A : X →L[ℝ] Y} {D : Set X}
    (hD_sub : D ⊆ Metric.sphere (0 : X) 1) (hD_conn : IsConnected D)
    (hM : T.normAttainmentSet = D ∪ (-D)) :
    NormedSpace.IsBirkhoffOrthogonal ℝ T A ↔
      ∃ x ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (T x) (A x) := by
  obtain ⟨d₀, hd₀⟩ := hD_conn.nonempty
  have hd₀_ne : d₀ ≠ 0 := Metric.ne_of_mem_sphere (hD_sub hd₀) one_ne_zero
  have : Nontrivial X := ⟨⟨d₀, 0, hd₀_ne⟩⟩
  rw [operator_isBirkhoffOrthogonal_iff_exists_birkhoffPlus_minus]
  constructor
  · rintro ⟨x, hxM, y, hyM, hx_plus, hy_minus⟩
    rw [hM] at hxM hyM
    have hxD : ∃ x' ∈ D, A x' ∈ NormedSpace.birkhoffPlus (T x') := by
      rcases hxM with hx | hx
      · exact ⟨x, hx, hx_plus⟩
      · refine ⟨-x, Set.mem_neg.mp hx, ?_⟩
        rw [map_neg, map_neg, NormedSpace.neg_mem_birkhoffPlus_neg_iff]
        exact hx_plus
    have hyD : ∃ y' ∈ D, A y' ∈ NormedSpace.birkhoffMinus (T y') := by
      rcases hyM with hy | hy
      · exact ⟨y, hy, hy_minus⟩
      · refine ⟨-y, Set.mem_neg.mp hy, ?_⟩
        rw [map_neg, map_neg, NormedSpace.neg_mem_birkhoffMinus_neg_iff]
        exact hy_minus
    obtain ⟨x₁, hx₁D, hx₁_plus⟩ := hxD
    obtain ⟨y₁, hy₁D, hy₁_minus⟩ := hyD
    simpa only [_root_.ContinuousMap.coe_mk] using
      (ContinuousMap.exists_birkhoffPlus_and_birkhoffMinus_iff_exists_isBirkhoffOrthogonal
        (f := (⟨T, T.continuous⟩ : C(X, Y))) (g := (⟨A, A.continuous⟩ : C(X, Y)))
        hD_conn.isPreconnected).mp ⟨x₁, hx₁D, y₁, hy₁D, hx₁_plus, hy₁_minus⟩
  · rintro ⟨x, hxD, horth⟩
    have hxM : x ∈ T.normAttainmentSet := by
      rw [hM]
      exact Or.inl hxD
    rw [NormedSpace.isBirkhoffOrthogonal_iff_mem_birkhoffPlus_and_mem_birkhoffMinus] at horth
    exact ⟨x, hxM, x, hxM, horth.1, horth.2⟩

/-- If `X` is a proper real normed space, `T.normAttainmentSet = D ∪ (-D)` for a connected
subset `D ⊆ Metric.sphere (0 : X) 1`, and `T` is Birkhoff--James orthogonal to `A`, then there
exists `x ∈ D` such that `T x` is Birkhoff--James orthogonal to `A x`. -/
theorem exists_pointwise_isBirkhoffOrthogonal_of_normAttainmentSet_eq_union_neg
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T A : X →L[ℝ] Y} {D : Set X}
    (hD_sub : D ⊆ Metric.sphere (0 : X) 1) (hD_conn : IsConnected D)
    (hM : T.normAttainmentSet = D ∪ (-D)) (hTA : NormedSpace.IsBirkhoffOrthogonal ℝ T A) :
    ∃ x ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (T x) (A x) :=
  (operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg hD_sub hD_conn hM).mp hTA

end OperatorOrthogonality

section NonHilbertBanachWitness

private lemma norm_fin2_eq_max (y : Fin 2 → ℝ) : ‖y‖ = max |y 0| |y 1| := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun i ↦ ?_
    fin_cases i <;> simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1

/-- Non-Hilbert Banach-space operator witness on `ℓ^∞_2 = Fin 2 → ℝ`: for the rank-one operators
`T x = (x 0, 0)` and `A x = (x 1, 0)` constructed via `ContinuousLinearMap.proj` and `smulRight`,
and the unit-sphere face `D = {v : Fin 2 → ℝ | v 0 = 1 ∧ |v 1| ≤ 1}`, we have
`D ⊆ Metric.sphere 0 1`, `IsConnected D`, `T.normAttainmentSet = D ∪ (-D)`,
`NormedSpace.IsBirkhoffOrthogonal ℝ T A`, and
`∃ x ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (T x) (A x)`. -/
theorem fin2Proj_isBirkhoffOrthogonal_connected_witness :
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (_root_.ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight e₀
    let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (_root_.ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight e₀
    let D : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | v 0 = 1 ∧ |v 1| ≤ 1}
    D ⊆ Metric.sphere (0 : Fin 2 → ℝ) 1 ∧
      IsConnected D ∧
      T.normAttainmentSet = D ∪ (-D) ∧
      NormedSpace.IsBirkhoffOrthogonal ℝ T A ∧
      ∃ x ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (T x) (A x) := by
  intro e₀ T A D
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_fin2_eq_max]
    norm_num [e₀]
  have hTx_norm : ∀ x : Fin 2 → ℝ, ‖T x‖ = |x 0| := fun x ↦ by
    change ‖x 0 • e₀‖ = |x 0|
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hD_sub : D ⊆ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    intro v hv
    rw [Metric.mem_sphere, dist_zero_right, norm_fin2_eq_max, hv.1, abs_one,
      max_eq_left (by simpa using hv.2)]
  have hD_conn : IsConnected D := by
    let γ : ℝ → (Fin 2 → ℝ) := fun t i ↦ if i = 0 then 1 else t
    have hγ_cont : Continuous γ :=
      continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_id
    have hγ_img : γ '' Set.Icc (-1 : ℝ) 1 = D := by
      ext v
      simp only [Set.mem_image, Set.mem_Icc, D, Set.mem_ofPred_eq]
      refine ⟨?_, fun hv ↦ ⟨v 1, abs_le.mp hv.2, ?_⟩⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨by simp [γ], ?_⟩
        simpa [γ] using abs_le.mpr ht
      · ext i
        fin_cases i <;> simp [γ, hv.1]
    rw [← hγ_img]
    exact (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)).image γ hγ_cont.continuousOn
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul, hTx_norm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    · have hle := T.le_opNorm e₀
      rw [hTx_norm, he₀_norm, mul_one] at hle
      simpa [e₀] using hle
  have hM : T.normAttainmentSet = D ∪ (-D) := by
    ext x
    rw [_root_.ContinuousLinearMap.mem_normAttainmentSet_iff, hT_norm, hTx_norm,
      norm_fin2_eq_max, Set.mem_union, Set.mem_neg]
    simp only [D, Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_iff_eq_neg, abs_neg]
    constructor
    · rintro ⟨hmax, hx0⟩
      have hx1 : |x 1| ≤ 1 := hmax ▸ le_max_right _ _
      rcases (abs_eq zero_le_one).mp hx0 with hpos | hneg
      · exact Or.inl ⟨hpos, hx1⟩
      · exact Or.inr ⟨hneg, hx1⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · have hax0 : |x 0| = 1 := by rw [hx0, abs_one]
        exact ⟨by rw [hax0, max_eq_left hx1], hax0⟩
      · have hax0 : |x 0| = 1 := by rw [hx0, abs_neg, abs_one]
        exact ⟨by rw [hax0, max_eq_left hx1], hax0⟩
  have he₀_D : e₀ ∈ D := by
    refine ⟨by simp [e₀], ?_⟩
    simp [e₀]
  have hpt : ∃ x ∈ D, NormedSpace.IsBirkhoffOrthogonal ℝ (T x) (A x) := by
    refine ⟨e₀, he₀_D, ?_⟩
    have hAe₀ : A e₀ = 0 := by
      change e₀ 1 • e₀ = 0
      simp [e₀]
    rw [hAe₀]
    exact NormedSpace.isBirkhoffOrthogonal_zero_right (T e₀)
  have horth : NormedSpace.IsBirkhoffOrthogonal ℝ T A :=
    (operator_isBirkhoffOrthogonal_iff_of_normAttainmentSet_eq_union_neg hD_sub hD_conn hM).mpr hpt
  exact ⟨hD_sub, hD_conn, hM, horth, hpt⟩

end NonHilbertBanachWitness

end ContinuousLinearMap

end Papers.arxiv_2407_13713
