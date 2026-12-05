module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02526.ImmanentCulture
public import Papers.arxiv_2406_02526.SubgroupCongruences
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum

/-!
# Similarity Filtration on the Fundamental Group and Lower Central Series

This module formalizes the characterization of `r`-similarity of pointed circle maps into a
Hausdorff CW complex `Y` via the lower central series of `π₁(Y, y₀)`, its indistinguishability
consequence, and a concrete non-abelian Hausdorff CW witness, following S. S. Podkorytov,
*Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`), under standard Lean axioms.

1. For any group `G` and formal `ℤ`-linear combination `Z` of `n`-tuples in `G` with unit
   coefficient at `z₀`, vanishing `tupleProjEnsemble K Z` for `|K| ≤ r`, and
   `tupleProd z ∈ γ^{r + 1} G` at all other supported tuples, we prove `tupleProd z₀ ∈ γ^{r + 1} G`
   in both indexed-sum and `Finsupp` forms.
2. For any Hausdorff CW complex `Y` and basepoint `y₀ : Y`, we prove that both
   `similaritySubgroup Circle 1 Y y₀ r` and `fundamentalGroupSimilaritySubgroup Y y₀ r` equal the
   `(r + 1)`-st lower central subgroup `(⊤ : Subgroup _).lowerCentralSeries r`.
3. Combining the lower central series characterization with `ord f = deg f`, we show that any
   `g ∈ π₁(Y, y₀) \ γ^{r + 1} π₁(Y, y₀)` undistinguished from `1` by abelian-group-valued
   functions of degree `≤ r` is not `r`-similar to `1` yet agrees with `1` under all invariants of
   order `≤ r`.
4. On the figure-eight Hausdorff CW complex `FigureEight = S¹ ∨ S¹`, we construct the petal
   commutator `figureEightCommutator` and prove the strict chain
   `similaritySubgroup ... 2 < similaritySubgroup ... 1 < similaritySubgroup ... 0`.

## Main declarations

* `Papers.arxiv_2406_02526.tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble_sum`,
  `Papers.arxiv_2406_02526.tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble`
* `Papers.arxiv_2406_02526.fundamentalGroupSimilaritySubgroup`,
  `Papers.arxiv_2406_02526.similaritySubgroup_circle_eq_lowerCentralSeries`,
  `Papers.arxiv_2406_02526.fundamentalGroupSimilaritySubgroup_eq_lowerCentralSeries`,
  `Papers.arxiv_2406_02526.isHomotopySimilar_circle_iff_inv_mul_mem_lowerCentralSeries`
* `Papers.arxiv_2406_02526.not_isHomotopySimilar_and_eq_of_circleInvariantOrder_le`,
  `Papers.arxiv_2406_02526.not_isHomotopySimilar_and_eq_of_mulEquiv_group`
* `Papers.arxiv_2406_02526.FigureEight`, `Papers.arxiv_2406_02526.figureEightPetal`,
  `Papers.arxiv_2406_02526.figureEightCommutator`,
  `Papers.arxiv_2406_02526.figureEightCommutator_mem_similaritySubgroup_one`,
  `Papers.arxiv_2406_02526.figureEightCommutator_notMem_similaritySubgroup_two`,
  `Papers.arxiv_2406_02526.similaritySubgroup_figureEight_two_lt_one`,
  `Papers.arxiv_2406_02526.similaritySubgroup_figureEight_one_lt_zero`

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §11, Lemma 11.1 (lines 2163–2276):
  `tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble_sum`,
  `tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble`.
* §11, Theorem 11.2 (, lines 2278–2324) and §1 (`\eqref{cri}` for `S¹`):
  `fundamentalGroupSimilaritySubgroup`, `similaritySubgroup_circle_eq_lowerCentralSeries`,
  `fundamentalGroupSimilaritySubgroup_eq_lowerCentralSeries`,
  `isHomotopySimilar_circle_iff_inv_mul_mem_lowerCentralSeries`.
* §1 indistinguishability discussion (lines 341–366):
  `not_isHomotopySimilar_and_eq_of_circleInvariantOrder_le`,
  `not_isHomotopySimilar_and_eq_of_mulEquiv_group`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Subgroup Topology TauCeti
open scoped commutatorElement

namespace Papers.arxiv_2406_02526

/-! ### 1. Lower Central Series Membership from Tuple Projections (§11, Lemma 11.1) -/

/-- Indexed-sum form of the tuple-projection lower central series criterion: if a formal `ℤ`-linear
combination `∑ i : ι, u i • single (z i) 1` of `n`-tuples in a group `G` has coefficient `u i₀ = 1`
at a distinguished index `i₀`, vanishes under `tupleProjEnsemble K` for all subsets
`K : Finset (Fin n)` with `K.card ≤ r`, and satisfies
`tupleProd (z i) ∈ (⊤ : Subgroup G).lowerCentralSeries r` for every `i ≠ i₀`, then
`tupleProd (z i₀) ∈ (⊤ : Subgroup G).lowerCentralSeries r`. -/
theorem tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble_sum {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] {n r : ℕ} (u : ι → ℤ) (z : ι → Fin n → G) (i₀ : ι)
    (hu₀ : u i₀ = 1)
    (hproj : ∀ K : Finset (Fin n), K.card ≤ r →
      tupleProjEnsemble K (∑ i : ι, u i • Finsupp.single (z i) 1) = 0)
    (hmem : ∀ i : ι, i ≠ i₀ → tupleProd (z i) ∈ (⊤ : Subgroup G).lowerCentralSeries r) :
    tupleProd (z i₀) ∈ (⊤ : Subgroup G).lowerCentralSeries r := by
  classical
  obtain ⟨m, g, hg_inj, hg_cov⟩ := exists_injective_cover_tuples z
  obtain ⟨q, P, d, hP_deg, hcong⟩ :=
    exists_lowerCentralSeries_poly_congruences
      (fun p : Fin (n * m) ↦ g (finProdFinEquiv.symm p).2) r
  rw [tupleProd_eq_prod_indicator_zpow hg_inj (hg_cov i₀), hcong]
  intro j
  have hsum :
      (∑ i : ι, (u i : ℚ) *
        MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i))) (P j)) = 0 :=
    sum_zsmul_eval_tupleIndicatorInt_eq_zero u z g hproj (hP_deg j)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : ι ↦ (u i : ℚ) *
      MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i))) (P j))
    (Finset.mem_univ i₀)
  rw [hsum, hu₀, Int.cast_one, one_mul] at hsplit
  have heval_i₀ :
      MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i₀))) (P j) =
        -∑ i ∈ Finset.univ.erase i₀,
          (u i : ℚ) * MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i))) (P j) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hex_other (i : {i : ι // i ∈ Finset.univ.erase i₀}) :
      ∃ c : ℤ,
        MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i.1))) (P j) =
          (d j : ℚ) * (c : ℚ) := by
    have hne : i.1 ≠ i₀ := Finset.ne_of_mem_erase i.2
    have hi_mem := hmem i.1 hne
    rw [tupleProd_eq_prod_indicator_zpow hg_inj (hg_cov i.1), hcong] at hi_mem
    exact hi_mem j
  choose c hc using hex_other
  refine ⟨-∑ i ∈ (Finset.univ.erase i₀).attach, u i.1 * c i, ?_⟩
  rw [heval_i₀, ← Finset.sum_attach (Finset.univ.erase i₀)]
  have hsum_eq :
      (∑ i ∈ (Finset.univ.erase i₀).attach,
          (u i.1 : ℚ) * MvPolynomial.eval (intToRatVec (tupleIndicatorInt g (z i.1))) (P j)) =
        (d j : ℚ) *
          ∑ i ∈ (Finset.univ.erase i₀).attach, ((u i.1 : ℚ) * (c i : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i]
    ring
  rw [hsum_eq]
  push_cast
  ring

/-- `Finsupp` form of the tuple-projection lower central series criterion: if `Z : (Fin n → G) →₀ ℤ`
satisfies `Z z₀ = 1`, vanishes under `tupleProjEnsemble K` whenever `K.card ≤ r`, and satisfies
`tupleProd z ∈ (⊤ : Subgroup G).lowerCentralSeries r` for every `z ∈ Z.support` with `z ≠ z₀`, then
`tupleProd z₀ ∈ (⊤ : Subgroup G).lowerCentralSeries r`. -/
theorem tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble {G : Type*} [Group G]
    {n r : ℕ} (Z : (Fin n → G) →₀ ℤ) (z₀ : Fin n → G)
    (hz₀ : Z z₀ = 1)
    (hproj : ∀ K : Finset (Fin n), K.card ≤ r → tupleProjEnsemble K Z = 0)
    (hmem : ∀ z ∈ Z.support, z ≠ z₀ → tupleProd z ∈ (⊤ : Subgroup G).lowerCentralSeries r) :
    tupleProd z₀ ∈ (⊤ : Subgroup G).lowerCentralSeries r := by
  have hz₀_mem : z₀ ∈ Z.support := Finsupp.mem_support_iff.mpr (by rw [hz₀]; exact one_ne_zero)
  let i₀ : Z.support := ⟨z₀, hz₀_mem⟩
  have hZ_sum : (∑ i : Z.support, Z i.1 • Finsupp.single i.1 (1 : ℤ)) = Z := by
    rw [Finset.sum_coe_sort Z.support (fun w ↦ Z w • Finsupp.single w (1 : ℤ))]
    conv_rhs => rw [← Z.sum_single]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finsupp.smul_single_one]
  exact tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble_sum
    (fun i : Z.support ↦ Z i.1) (fun i : Z.support ↦ i.1) i₀ hz₀
    (fun K hK ↦ by rw [hZ_sum]; exact hproj K hK)
    (fun i hi ↦ hmem i.1 i.2 (Subtype.coe_ne_coe.mpr hi))

/-! ### 2. Similarity Subgroup on `π₁(Y, y₀)` Equals the Lower Central Series (§11, Theorem 11.2)
-/

private lemma map_mulEquiv_lowerCentralSeries {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (r : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries r).map e.toMonoidHom =
      (⊤ : Subgroup H).lowerCentralSeries r := by
  induction r with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator, ih,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
      Subgroup.lowerCentralSeries_succ]

/-- The `r`-similarity subgroup `π₁(Y, y₀)^{(r + 1)}` on `FundamentalGroup Y y₀`, defined as the
image of `similaritySubgroup Circle 1 Y y₀ r` under `circleFundamentalGroupMulEquiv Y y₀`. -/
def fundamentalGroupSimilaritySubgroup (Y : Type*) [TopologicalSpace Y] (y₀ : Y) (r : ℕ) :
    Subgroup (FundamentalGroup Y y₀) :=
  (similaritySubgroup Circle 1 Y y₀ r).map (circleFundamentalGroupMulEquiv Y y₀).toMonoidHom

/-- Definitional unfolding of `fundamentalGroupSimilaritySubgroup`. -/
theorem fundamentalGroupSimilaritySubgroup_def (Y : Type*) [TopologicalSpace Y] (y₀ : Y)
    (r : ℕ) :
    fundamentalGroupSimilaritySubgroup Y y₀ r =
      (similaritySubgroup Circle 1 Y y₀ r).map
        (circleFundamentalGroupMulEquiv Y y₀).toMonoidHom := by
  rw [fundamentalGroupSimilaritySubgroup]

@[simp, grind =]
theorem mem_fundamentalGroupSimilaritySubgroup_iff {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {r : ℕ} {g : FundamentalGroup Y y₀} :
    g ∈ fundamentalGroupSimilaritySubgroup Y y₀ r ↔
      IsHomotopySimilar r 1 ((circleFundamentalGroupMulEquiv Y y₀).symm g) := by
  rw [fundamentalGroupSimilaritySubgroup_def, Subgroup.mem_map]
  refine ⟨?_, fun hg ↦ ⟨(circleFundamentalGroupMulEquiv Y y₀).symm g,
    mem_similaritySubgroup_iff.mpr hg, (circleFundamentalGroupMulEquiv Y y₀).apply_symm_apply g⟩⟩
  rintro ⟨α, hα, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact mem_similaritySubgroup_iff.mp hα

/-- Antitone monotonicity of `fundamentalGroupSimilaritySubgroup Y y₀` in `r : ℕ`. -/
theorem fundamentalGroupSimilaritySubgroup_antitone {Y : Type*} [TopologicalSpace Y] (y₀ : Y) :
    Antitone (fundamentalGroupSimilaritySubgroup Y y₀) := by
  intro r₁ r₂ hr
  rw [fundamentalGroupSimilaritySubgroup_def, fundamentalGroupSimilaritySubgroup_def]
  exact Subgroup.map_mono (similaritySubgroup_antitone hr)

/-- On any Hausdorff CW complex `Y` with basepoint `y₀ : Y`, the `r`-similarity subgroup
`similaritySubgroup Circle 1 Y y₀ r` on `[Circle, Y]_*` coincides with the `(r + 1)`-st lower
central subgroup `(⊤ : Subgroup (PointedHomotopySet Circle 1 Y y₀)).lowerCentralSeries r`. -/
theorem similaritySubgroup_circle_eq_lowerCentralSeries
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    (y₀ : Y) (r : ℕ) :
    similaritySubgroup Circle 1 Y y₀ r =
      (⊤ : Subgroup (PointedHomotopySet Circle 1 Y y₀)).lowerCentralSeries r := by
  refine le_antisymm ?_ (lowerCentralSeries_le_similaritySubgroup r)
  intro α hα
  rw [← SetLike.mem_coe, coe_similaritySubgroup, mem_similaritySet_iff_exists_map] at hα
  rcases hα with ⟨a, rfl, ha⟩
  rcases (isMapSimilar_def r _ a).mp ha with ⟨D, hD_supp, hD_coh⟩
  have hcoh_zero : IsCoherentZero r (singleMap a - D) :=
    (isCoherentZero_def r _).mpr ((isCoherent_def r (singleMap a) D).mp hD_coh.symm)
  let u : Option D.support → ℤ
    | none => 1
    | some d => -D d.1
  let b : Option D.support → BasedMap Circle Y 1 y₀
    | none => a
    | some d => d.1
  have hD_sum : (∑ d : D.support, D d.1 • singleMap d.1) = D := by
    rw [Finset.sum_coe_sort D.support (fun c ↦ D c • singleMap c)]
    conv_rhs => rw [← D.sum_single]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [singleMap_def, Finsupp.smul_single_one]
  have hsum_eq : (∑ i : Option D.support, u i • singleMap (b i)) = singleMap a - D := by
    rw [Fintype.sum_option]
    dsimp only [u, b]
    have hneg : (∑ d : D.support, (-D d.1) • singleMap d.1) = -D := by
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib, hD_sum]
    rw [one_smul, hneg, ← sub_eq_add_neg]
  have hfin_eq :
      Fintype.ofFinite (Option D.support) = (inferInstance : Fintype (Option D.support)) :=
    Subsingleton.elim _ _
  have hcoh_sum : IsCoherentZero r
      (let _ := Fintype.ofFinite (Option D.support)
       ∑ i : Option D.support, u i • singleMap (b i)) := by
    change IsCoherentZero r
      (@Finset.sum (Option D.support) _ _
        (@Finset.univ (Option D.support) (Fintype.ofFinite (Option D.support)))
        fun i ↦ u i • singleMap (b i))
    rw [hfin_eq, hsum_eq]
    exact hcoh_zero
  obtain ⟨n, _, z, hz_prod, hz_proj⟩ :=
    exists_fundamentalGroupTuple_of_isCoherentZero_sum y₀ u b hcoh_sum
  have hz_proj' (K : Finset (Fin n)) (hK : K.card ≤ r) :
      tupleProjEnsemble K
        (∑ i : Option D.support, u i • Finsupp.single (z i) 1) = 0 := by
    have hp := hz_proj K hK
    change tupleProjEnsemble K
      (@Finset.sum (Option D.support) _ _
        (@Finset.univ (Option D.support) (Fintype.ofFinite (Option D.support)))
        fun i ↦ u i • Finsupp.single (z i) 1) = 0 at hp
    rwa [hfin_eq] at hp
  have hz_other (i : Option D.support) (hi : i ≠ none) :
      tupleProd (z i) ∈ (⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r := by
    cases i with
    | none => exact (hi rfl).elim
    | some d =>
      rw [← hz_prod (some d)]
      dsimp only [b]
      have hmk_one : PointedHomotopySet.mk d.1 = (1 : PointedHomotopySet Circle 1 Y y₀) := by
        rw [← AdmissibleCouple.const_eq_one, ← mk_constBasedMap, PointedHomotopySet.mk_eq_mk_iff]
        exact hD_supp d.1 d.2
      rw [hmk_one, map_one]
      exact one_mem _
  have hz_none :
      tupleProd (z none) ∈ (⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r :=
    tupleProd_mem_lowerCentralSeries_of_tupleProjEnsemble_sum u z none rfl hz_proj' hz_other
  have himg_mem :
      circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk a) ∈
        ((⊤ : Subgroup (PointedHomotopySet Circle 1 Y y₀)).lowerCentralSeries r).map
          (circleFundamentalGroupMulEquiv Y y₀).toMonoidHom := by
    rw [map_mulEquiv_lowerCentralSeries, hz_prod none]
    exact hz_none
  rcases Subgroup.mem_map.mp himg_mem with ⟨β, hβ, hβ_eq⟩
  have hβα : β = PointedHomotopySet.mk a :=
    (circleFundamentalGroupMulEquiv Y y₀).injective hβ_eq
  rwa [← hβα]

/-- Fundamental-group form of the circle similarity filtration theorem: on any Hausdorff CW complex
`Y` with basepoint `y₀ : Y`, `fundamentalGroupSimilaritySubgroup Y y₀ r` equals
`(⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r`. -/
theorem fundamentalGroupSimilaritySubgroup_eq_lowerCentralSeries
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    (y₀ : Y) (r : ℕ) :
    fundamentalGroupSimilaritySubgroup Y y₀ r =
      (⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r := by
  rw [fundamentalGroupSimilaritySubgroup_def, similaritySubgroup_circle_eq_lowerCentralSeries,
    map_mulEquiv_lowerCentralSeries]

/-- Two pointed homotopy classes `α, β : PointedHomotopySet Circle 1 Y y₀` into a Hausdorff CW
complex `Y` are `r`-similar if and only if `α⁻¹ * β` belongs to the `(r + 1)`-st lower central
subgroup `(⊤ : Subgroup (PointedHomotopySet Circle 1 Y y₀)).lowerCentralSeries r`. -/
theorem isHomotopySimilar_circle_iff_inv_mul_mem_lowerCentralSeries
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {y₀ : Y} (r : ℕ) (α β : PointedHomotopySet Circle 1 Y y₀) :
    IsHomotopySimilar r α β ↔
      α⁻¹ * β ∈ (⊤ : Subgroup (PointedHomotopySet Circle 1 Y y₀)).lowerCentralSeries r := by
  rw [isHomotopySimilar_iff_inv_mul_mem, similaritySubgroup_circle_eq_lowerCentralSeries]

/-! ### 3. Indistinguishability of Non-`r`-Similar Classes by Order-`≤ r` Invariants (§1) -/

/-- On a Hausdorff CW complex `Y` with basepoint `y₀ : Y`, if an element `g : FundamentalGroup Y y₀`
lies outside `(⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r` yet agrees with `1`
under every abelian-group-valued function of algebraic degree at most `r`, then
`1` and `(circleFundamentalGroupMulEquiv Y y₀).symm g` are not `r`-similar in `[Circle, Y]_*`,
while every abelian-group-valued invariant `f` of `circleInvariantOrder` at most `r` satisfies
`f 1 = f g`. -/
theorem not_isHomotopySimilar_and_eq_of_circleInvariantOrder_le.{u, v}
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {y₀ : Y} {r : ℕ} {g : FundamentalGroup Y y₀}
    (hg : g ∉ (⊤ : Subgroup (FundamentalGroup Y y₀)).lowerCentralSeries r)
    (hdeg : ∀ {L : Type u} [AddCommGroup L] (f : FundamentalGroup Y y₀ → L),
      groupFuncDegree f ≤ (r : WithBot ℕ∞) → f 1 = f g) :
    ¬ IsHomotopySimilar r 1 ((circleFundamentalGroupMulEquiv Y y₀).symm g) ∧
      ∀ {L : Type u} [AddCommGroup L] (f : FundamentalGroup Y y₀ → L),
        circleInvariantOrder (y₀ := y₀) f ≤ (r : WithBot ℕ∞) → f 1 = f g := by
  refine ⟨?_, fun f hord ↦ ?_⟩
  · rw [← mem_fundamentalGroupSimilaritySubgroup_iff,
      fundamentalGroupSimilaritySubgroup_eq_lowerCentralSeries]
    exact hg
  · rw [circleInvariantOrder_eq_groupFuncDegree] at hord
    exact hdeg f hord

/-- Transported group-realization form of indistinguishability: given an abstract group `G`, an
element `g ∈ G \ γ^{r + 1} G` undistinguished from `1` by abelian-group-valued functions of
algebraic degree at most `r`, and a Hausdorff CW complex `(Y, y₀)` with an isomorphism
`e : FundamentalGroup Y y₀ ≃* G`, the class `(circleFundamentalGroupMulEquiv Y y₀).symm (e.symm g)`
is not `r`-similar to `1`, yet cannot be distinguished from `1` by any invariant of
`circleInvariantOrder` at most `r`. -/
theorem not_isHomotopySimilar_and_eq_of_mulEquiv_group.{u, v, w}
    {G : Type w} [Group G] {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)] {y₀ : Y}
    (e : FundamentalGroup Y y₀ ≃* G) {r : ℕ} {g : G}
    (hg : g ∉ (⊤ : Subgroup G).lowerCentralSeries r)
    (hdeg : ∀ {L : Type u} [AddCommGroup L] (f : G → L),
      groupFuncDegree f ≤ (r : WithBot ℕ∞) → f 1 = f g) :
    ¬ IsHomotopySimilar r 1 ((circleFundamentalGroupMulEquiv Y y₀).symm (e.symm g)) ∧
      ∀ {L : Type u} [AddCommGroup L] (f : FundamentalGroup Y y₀ → L),
        circleInvariantOrder (y₀ := y₀) f ≤ (r : WithBot ℕ∞) → f 1 = f (e.symm g) := by
  refine not_isHomotopySimilar_and_eq_of_circleInvariantOrder_le.{u, v} ?_ fun f hf ↦ ?_
  · intro hmem
    apply hg
    rw [← map_mulEquiv_lowerCentralSeries e r]
    exact ⟨e.symm g, hmem, e.apply_symm_apply g⟩
  · have hf_comp : groupFuncDegree (f ∘ e.symm) ≤ (r : WithBot ℕ∞) :=
      (groupFuncDegree_comp_monoidHom_le e.symm.toMonoidHom f).trans hf
    have heq := hdeg (f ∘ e.symm) hf_comp
    simpa only [Function.comp_apply, map_one] using heq

/-! ### 4. Non-Abelian Hausdorff CW Complex Witness on the Figure-Eight `S¹ ∨ S¹` -/

/-- The figure-eight space `S¹ ∨ S¹`, realized as the wedge sum of two pointed circles at `1`. -/
abbrev FigureEight : Type :=
  WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))

/-- Classical CW complex structure on `Set.univ : Set FigureEight` induced by
`TauCeti.WedgeSum.circleCWComplex`. -/
local instance instCWComplexFigureEight : Topology.CWComplex (Set.univ : Set FigureEight) :=
  TauCeti.WedgeSum.circleCWComplex

/-- Canonical group isomorphism `[Circle, FigureEight]_* ≃* FreeGroup (Fin 2)` composing
`circleFundamentalGroupMulEquiv` with Van Kampen's wedge-of-circles isomorphism
`TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin 2)`. -/
def figureEightFreeGroupMulEquiv :
    PointedHomotopySet Circle 1 FigureEight (WedgeSum.base _) ≃* FreeGroup (Fin 2) :=
  (circleFundamentalGroupMulEquiv FigureEight (WedgeSum.base _)).trans
    (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin 2))

/-- Definitional unfolding of `figureEightFreeGroupMulEquiv`. -/
theorem figureEightFreeGroupMulEquiv_def :
    figureEightFreeGroupMulEquiv =
      (circleFundamentalGroupMulEquiv FigureEight (WedgeSum.base _)).trans
        (TauCeti.WedgeSum.circleFundamentalGroupMulEquiv (Fin 2)) := by
  rw [figureEightFreeGroupMulEquiv]

/-- Pointed homotopy class `[ι_i] ∈ [Circle, FigureEight]_*` of the `i`-th circle petal inclusion
into `FigureEight`. -/
def figureEightPetal (i : Fin 2) : PointedHomotopySet Circle 1 FigureEight (WedgeSum.base _) :=
  PointedHomotopySet.mk (wedgeInclBasedMap (fun _ : Fin 2 ↦ (1 : Circle)) i)

/-- Definitional unfolding of `figureEightPetal`. -/
theorem figureEightPetal_def (i : Fin 2) :
    figureEightPetal i =
      PointedHomotopySet.mk (wedgeInclBasedMap (fun _ : Fin 2 ↦ (1 : Circle)) i) := by
  rw [figureEightPetal]

/-- Commutator `⁅[ι₀], [ι₁]⁆` of the two petal classes in
`PointedHomotopySet Circle 1 FigureEight (WedgeSum.base _)`. -/
def figureEightCommutator : PointedHomotopySet Circle 1 FigureEight (WedgeSum.base _) :=
  ⁅figureEightPetal 0, figureEightPetal 1⁆

/-- Definitional unfolding of `figureEightCommutator`. -/
theorem figureEightCommutator_def :
    figureEightCommutator = ⁅figureEightPetal 0, figureEightPetal 1⁆ := by
  rw [figureEightCommutator]

@[simp, grind =]
theorem figureEightFreeGroupMulEquiv_petal (i : Fin 2) :
    figureEightFreeGroupMulEquiv (figureEightPetal i) = FreeGroup.of i := by
  let fam : Fin 2 → Circle := fun _ ↦ 1
  rw [figureEightFreeGroupMulEquiv_def, figureEightPetal_def, MulEquiv.trans_apply,
    circleFundamentalGroupMulEquiv_mk]
  have hloop :
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (circleToLoop (wedgeInclBasedMap fam i))) =
        FundamentalGroup.mapOfEq (WedgeSum.incl fam i) (WedgeSum.incl_apply_self i)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
    congr 1
    have hmap :
        (Path.Homotopic.Quotient.map
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)).asHom
            (WedgeSum.incl fam i)).cast
          (WedgeSum.incl_apply_self i).symm (WedgeSum.incl_apply_self i).symm =
        Path.Homotopic.Quotient.mk
          ((Circle.expLoop.map (WedgeSum.incl fam i).continuous).cast
            (WedgeSum.incl_apply_self i).symm (WedgeSum.incl_apply_self i).symm) := rfl
    rw [hmap]
    congr 1
    ext t
    simp [fam, circleToLoop_apply, Circle.expLoop_apply]
  rw [hloop, TauCeti.WedgeSum.circleFundamentalGroupMulEquiv_expLoop]

@[simp, grind =]
theorem figureEightFreeGroupMulEquiv_commutator :
    figureEightFreeGroupMulEquiv figureEightCommutator =
      ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  rw [figureEightCommutator_def, map_commutatorElement,
    figureEightFreeGroupMulEquiv_petal, figureEightFreeGroupMulEquiv_petal]

private lemma jetLeadingPart_jetGen {n r : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    (jetLeadingPart n r 1 hr (jetGen n r i)).1 = freeAlgWord ℚ (FreeMonoid.of i) := by
  have hmem : FreeAlgebra.ι ℚ i ∈ freeAlgHomogeneous n 1 := by
    rw [← freeAlgWord_of]
    exact word_mem_freeAlgHomogeneous (n := n) (s := 1) (w := FreeMonoid.of i) rfl
  rw [jetLeadingPart_def, jetGen_val, add_sub_cancel_left, truncGen_def,
    truncHomogeneousProj_mk_of_mem n r 1 hr hmem, freeAlgWord_of]

private lemma freeGroup_of_notMem_lowerCentralSeries_one :
    FreeGroup.of (0 : Fin 2) ∉ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 1 := by
  intro hmem
  have hmk : freeNilpotentMk 2 1 (FreeGroup.of 0) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  have hmag : freeMagnusHom 2 1 (FreeGroup.of 0) = 1 := by rw [← magnusHom_mk, hmk, map_one]
  rw [freeMagnusHom_of] at hmag
  have hlead := congrArg (fun u : JetGroup 2 1 ↦
    freeAlgWordCoeff ℚ 2 (FreeMonoid.of 0) (jetLeadingPart 2 1 1 le_rfl u).1) hmag
  simp only [jetLeadingPart_jetGen le_rfl, jetLeadingPart_one, Submodule.coe_zero, map_zero,
    freeAlgWordCoeff_word, reduceIte] at hlead
  exact one_ne_zero hlead

private lemma freeGroup_commutator_notMem_lowerCentralSeries_two :
    ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ ∉
      (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2 := by
  intro hmem
  have hmk : freeNilpotentMk 2 2 ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  have hmag : freeMagnusHom 2 2 ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ = 1 := by
    rw [← magnusHom_mk, hmk, map_one]
  rw [map_commutatorElement, freeMagnusHom_of, freeMagnusHom_of] at hmag
  have hu0 : jetGen 2 2 0 ∈ jetFiltration 2 2 1 := by rw [jetFiltration_one]; exact mem_top _
  have hu1 : jetGen 2 2 1 ∈ jetFiltration 2 2 1 := by rw [jetFiltration_one]; exact mem_top _
  have hlead := congrArg (fun u : JetGroup 2 2 ↦ (jetLeadingPart 2 2 2 le_rfl u).1) hmag
  rw [jetLeadingPart_commutator le_rfl le_rfl le_rfl hu0 hu1, jetLeadingPart_one,
    Submodule.coe_zero, jetLeadingPart_jetGen (by omega), jetLeadingPart_jetGen (by omega),
    ← freeAlgWord_mul, ← freeAlgWord_mul] at hlead
  have hcoeff := congrArg (freeAlgWordCoeff ℚ 2 (FreeMonoid.of 0 * FreeMonoid.of 1)) hlead
  rw [map_sub, map_zero, freeAlgWordCoeff_word, freeAlgWordCoeff_word] at hcoeff
  have h01 : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1).toList = [0, 1] := rfl
  have h10 : (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0).toList = [1, 0] := rfl
  rw [h01, h10] at hcoeff
  norm_num at hcoeff

/-- The commutator `figureEightCommutator` of the two petal classes on `FigureEight` is `1`-similar
to `1`, i.e., belongs to `similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 1`. -/
theorem figureEightCommutator_mem_similaritySubgroup_one :
    figureEightCommutator ∈ similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 1 := by
  rw [similaritySubgroup_circle_eq_lowerCentralSeries, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_zero, figureEightCommutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The commutator `figureEightCommutator` on `FigureEight` is not `2`-similar to `1`, i.e., does
not belong to `similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 2`. -/
theorem figureEightCommutator_notMem_similaritySubgroup_two :
    figureEightCommutator ∉ similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 2 := by
  rw [similaritySubgroup_circle_eq_lowerCentralSeries]
  intro hmem
  apply freeGroup_commutator_notMem_lowerCentralSeries_two
  rw [← figureEightFreeGroupMulEquiv_commutator,
    ← map_mulEquiv_lowerCentralSeries figureEightFreeGroupMulEquiv 2]
  exact Subgroup.mem_map_of_mem _ hmem

/-- The petal class `figureEightPetal 0` on `FigureEight` is not `1`-similar to `1`. -/
theorem figureEightPetal_zero_notMem_similaritySubgroup_one :
    figureEightPetal 0 ∉ similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 1 := by
  rw [similaritySubgroup_circle_eq_lowerCentralSeries]
  intro hmem
  apply freeGroup_of_notMem_lowerCentralSeries_one
  rw [← figureEightFreeGroupMulEquiv_petal 0,
    ← map_mulEquiv_lowerCentralSeries figureEightFreeGroupMulEquiv 1]
  exact Subgroup.mem_map_of_mem _ hmem

/-- Strict refinement `similaritySubgroup ... 2 < similaritySubgroup ... 1` of the circle
similarity filtration on the non-abelian Hausdorff CW complex `FigureEight = S¹ ∨ S¹`. -/
theorem similaritySubgroup_figureEight_two_lt_one :
    similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 2 <
      similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 1 :=
  lt_of_le_not_ge (similaritySubgroup_antitone (by omega : 1 ≤ 2)) fun hle ↦
    figureEightCommutator_notMem_similaritySubgroup_two
      (hle figureEightCommutator_mem_similaritySubgroup_one)

/-- Strict refinement `similaritySubgroup ... 1 < similaritySubgroup ... 0` at the top of the
circle similarity filtration on `FigureEight = S¹ ∨ S¹`. -/
theorem similaritySubgroup_figureEight_one_lt_zero :
    similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 1 <
      similaritySubgroup Circle 1 FigureEight (WedgeSum.base _) 0 :=
  lt_of_le_not_ge (similaritySubgroup_antitone (Nat.zero_le 1)) fun hle ↦
    figureEightPetal_zero_notMem_similaritySubgroup_one
      (hle (by rw [similaritySubgroup_zero_eq_top]; exact Subgroup.mem_top _))

end Papers.arxiv_2406_02526
