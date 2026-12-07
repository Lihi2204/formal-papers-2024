module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.PoissonMixing
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.RankOneEntropy
public import Papers.arxiv_2410_11787.SidonRankOne
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Linear Non-Recurrence for Zero-Entropy Mixing Poisson Suspensions

Formalizes Section 4 of `arXiv:2410.11787` (`Linear non-recurrence`) under standard Lean axioms:

1. **Piecewise floor permutations and involutive floor swap**: constructs general stage-`j`
   floor-permuting automorphisms `piecewiseFloorPerm` of `(PhaseSpace, phaseVol)` and specializes
   to the involutive two-floor exchange `floorSwapEquiv` ($\mathbf{R}$ in `main.tex`).
2. **Sharp Poisson cylinder overlap bound and strict-inequality counterexample**: defines
   the Poisson cylinder `poissonSwapCylinder` ($D = C(E, 0) \cap C(\mathbf{R}E, 1)$), proves
   `RD ∩ D = ∅`, proves the sharp non-strict overlap bound `poisson_overlap_le_base_overlap`
   $$\mu_\circ(RD \cap (T^{-n}RT^n)^{-1} D) \le 2 \cdot \mu(\mathbf{T}^n F \cap F),$$
   and exhibits the concrete rank-one counterexample `counterexample_strict_overlap_bound` refuting
   the strict `<` printed on `main.tex` line 200 when $\mu(\mathbf{T}^n F \cap F) = 0$.
3. **4-fold linear non-recurrence**: lifts fourth-power Sidon summability to the 4-fold product
   Poisson suspension (`sidonFourFoldS`, `sidonFourFoldT`, `sidonFourFold_spec`) and establishes
   the main Section 4 theorem `exists_linearNonRecurrent_zeroEntropy_pair` via Borel–Cantelli
   tail excision on a power $p \ge 1$.

## Main declarations

- `Papers.«arxiv-2410.11787».piecewiseFloorPerm`,
  `Papers.«arxiv-2410.11787».measurePreserving_piecewiseFloorPerm`: stage-`j` floor permutation.
- `Papers.«arxiv-2410.11787».floorSwapEquiv`,
  `Papers.«arxiv-2410.11787».poissonSwapCylinder`,
  `Papers.«arxiv-2410.11787».poisson_overlap_le_base_overlap`,
  `Papers.«arxiv-2410.11787».counterexample_strict_overlap_bound`: involutive floor swap, cylinder
  overlap bound, and strict-inequality counterexample.
- `Papers.«arxiv-2410.11787».sidonFourFoldS`, `Papers.«arxiv-2410.11787».sidonFourFoldT`,
  `Papers.«arxiv-2410.11787».sidonFourFold_spec`,
  `Papers.«arxiv-2410.11787».exists_linearNonRecurrent_zeroEntropy_pair`: zero-entropy linear
  non-recurrence on the 4-fold product Poisson suspension.

## Source correspondence

Corresponds to Section 4 (`Linear non-recurrence`, `main.tex` lines 180–210) of `arXiv:2410.11787`.

## Formalization notes

On `main.tex` line 200 (`arXiv:2410.11787v3`), the displayed strict inequality
$\mu_\circ(RD \cap T^{-n}RT^n D) < \mathrm{const} \cdot \mu(\mathbf{T}^n F \cap F)$ fails whenever
$\mu(\mathbf{T}^n F \cap F) = 0$, where both sides equal $0$ (as noted in the paper's next two
sentences on lines 201–202). See `poisson_overlap_le_base_overlap` for the sharp non-strict bound
and `counterexample_strict_overlap_bound` for a concrete rank-one counterexample at $n = 1$.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal symmDiff Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Stage Floor Permutations and Involutive Floor Swap -/

section FloorPermutations

private def piecewiseFloorFun (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) (x : PhaseSpace) : PhaseSpace := by
  classical
  exact if hx : ∃ k < p.height j, x ∈ p.floorSetIoi j k then
    let k := Nat.find hx
    ⟨(x : ℝ) - p.floorStart j k + p.floorStart j (π k), by
      have hk_spec := Nat.find_spec hx
      have hmem := p.mem_floorSetIoi_iff.mp hk_spec.2
      have hπk_lt : π k < p.height j := by
        by_contra hge
        have hk_ge : π k ≥ p.height j := Nat.not_lt.mp hge
        have h1 : π (π k) = π k := hπ (π k) hk_ge
        have h2 : π k = k := π.injective h1
        omega
      have hstart_nonneg : 0 ≤ p.floorStart j (π k) := p.floorStart_nonneg j hπk_lt
      rw [Set.mem_Ioi]
      linarith [hmem.1]⟩
  else x

private lemma piecewiseFloorFun_apply_floor (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) {k : ℕ} (hk : k < p.height j)
    {x : PhaseSpace} (hx : x ∈ p.floorSetIoi j k) :
    (piecewiseFloorFun p j π hπ x : ℝ) = (x : ℝ) - p.floorStart j k + p.floorStart j (π k) ∧
      piecewiseFloorFun p j π hπ x ∈ p.floorSetIoi j (π k) ∧
      π k < p.height j := by
  classical
  have hex : ∃ m < p.height j, x ∈ p.floorSetIoi j m := ⟨k, hk, hx⟩
  have hfind_eq : Nat.find hex = k := by
    by_contra hne
    have hspec := Nat.find_spec hex
    exact Set.disjoint_left.mp
      (p.pairwiseDisjoint_floorSetIoi j
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hspec.1))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hne) hspec.2 hx
  have hπk_lt : π k < p.height j := by
    by_contra hge
    have hk_ge : π k ≥ p.height j := Nat.not_lt.mp hge
    have hfix : π (π k) = π k := hπ (π k) hk_ge
    have heq : π k = k := π.injective hfix
    omega
  have hval : (piecewiseFloorFun p j π hπ x : ℝ) =
      (x : ℝ) - p.floorStart j k + p.floorStart j (π k) := by
    dsimp only [piecewiseFloorFun]
    rw [dite_eq_left hex]
    change (x : ℝ) - p.floorStart j (Nat.find hex) + p.floorStart j (π (Nat.find hex)) = _
    rw [hfind_eq]
  refine ⟨hval, ?_, hπk_lt⟩
  rw [p.mem_floorSetIoi_iff] at hx ⊢
  rw [hval]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma piecewiseFloorFun_apply_not_tower (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) {x : PhaseSpace}
    (hx : ∀ k < p.height j, x ∉ p.floorSetIoi j k) :
    piecewiseFloorFun p j π hπ x = x := by
  classical
  have hnot : ¬∃ k < p.height j, x ∈ p.floorSetIoi j k := fun ⟨k, hk, hxk⟩ ↦ hx k hk hxk
  dsimp only [piecewiseFloorFun]
  exact dite_eq_right hnot

private lemma piecewiseFloorFun_symm_comp (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k)
    (hπ_symm : ∀ k ≥ p.height j, π.symm k = k) (x : PhaseSpace) :
    piecewiseFloorFun p j π.symm hπ_symm (piecewiseFloorFun p j π hπ x) = x := by
  classical
  by_cases hx : ∃ k < p.height j, x ∈ p.floorSetIoi j k
  · obtain ⟨k, hk, hxk⟩ := hx
    obtain ⟨hval1, hmem1, hπk⟩ := piecewiseFloorFun_apply_floor p j π hπ hk hxk
    obtain ⟨hval2, _, _⟩ := piecewiseFloorFun_apply_floor p j π.symm hπ_symm hπk hmem1
    ext1
    rw [hval2, hval1, π.symm_apply_apply]
    ring
  · have hnot : ∀ k < p.height j, x ∉ p.floorSetIoi j k := fun k hk hxk ↦ hx ⟨k, hk, hxk⟩
    rw [piecewiseFloorFun_apply_not_tower p j π hπ hnot,
      piecewiseFloorFun_apply_not_tower p j π.symm hπ_symm hnot]

private lemma measurable_piecewiseFloorFun (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) :
    Measurable (piecewiseFloorFun p j π hπ) := by
  have hcoe : Measurable (fun x : PhaseSpace ↦ (piecewiseFloorFun p j π hπ x : ℝ)) := by
    intro s hs
    let Tset : Set PhaseSpace := ⋃ k ∈ Finset.range (p.height j), p.floorSetIoi j k
    have hTm : MeasurableSet Tset :=
      Finset.measurableSet_biUnion _ fun k _ ↦ p.measurableSet_floorSetIoi j k
    have hcov : (fun x : PhaseSpace ↦ (piecewiseFloorFun p j π hπ x : ℝ)) ⁻¹' s =
        (⋃ k ∈ Finset.range (p.height j),
          p.floorSetIoi j k ∩
            ((fun x : PhaseSpace ↦ (x : ℝ) - p.floorStart j k + p.floorStart j (π k)) ⁻¹' s)) ∪
        (Tsetᶜ ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' s)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_compl_iff, Tset, exists_prop]
      by_cases hex : ∃ k < p.height j, x ∈ p.floorSetIoi j k
      · obtain ⟨k, hk, hxk⟩ := hex
        obtain ⟨hval, _, _⟩ := piecewiseFloorFun_apply_floor p j π hπ hk hxk
        have hnot_compl : ¬¬∃ m < p.height j, x ∈ p.floorSetIoi j m := not_not.mpr ⟨k, hk, hxk⟩
        constructor
        · intro hxs
          refine Or.inl ⟨k, hk, hxk, ?_⟩
          rwa [← hval]
        · rintro (⟨k', hk', hxk', hxs'⟩ | ⟨hne, _⟩)
          · have hkk' : k' = k := by
              by_contra hne
              exact Set.disjoint_left.mp
                (p.pairwiseDisjoint_floorSetIoi j
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'))
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hne) hxk' hxk
            subst hkk'
            rwa [hval]
          · exact False.elim (hnot_compl hne)
      · have hnot : ∀ k < p.height j, x ∉ p.floorSetIoi j k := fun k hk hxk ↦ hex ⟨k, hk, hxk⟩
        rw [piecewiseFloorFun_apply_not_tower p j π hπ hnot]
        constructor
        · intro hxs
          exact Or.inr ⟨hex, hxs⟩
        · rintro (⟨k, hk, hxk, _⟩ | ⟨_, hxs⟩)
          · exact False.elim (hex ⟨k, hk, hxk⟩)
          · exact hxs
    rw [hcov]
    refine MeasurableSet.union ?_ (hTm.compl.inter (measurable_subtype_coe hs))
    refine Finset.measurableSet_biUnion _ fun k _ ↦ (p.measurableSet_floorSetIoi j k).inter ?_
    exact ((measurable_subtype_coe.sub_const _).add_const _) hs
  exact hcoe.subtype_mk

/-- Stage-`j` floor-permuting measurable automorphism of `PhaseSpace`: translates floor `k` onto
floor `π k` for `k < p.height j` and acts as the identity outside `p.towerSet j`. -/
def piecewiseFloorPerm (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) : PhaseSpace ≃ᵐ PhaseSpace :=
  have hπ_symm : ∀ k ≥ p.height j, π.symm k = k := fun k hk ↦
    π.injective (by rw [π.apply_symm_apply, hπ k hk])
  { toFun := piecewiseFloorFun p j π hπ
    invFun := piecewiseFloorFun p j π.symm hπ_symm
    left_inv := piecewiseFloorFun_symm_comp p j π hπ hπ_symm
    right_inv := piecewiseFloorFun_symm_comp p j π.symm hπ_symm hπ
    measurable_toFun := measurable_piecewiseFloorFun p j π hπ
    measurable_invFun := measurable_piecewiseFloorFun p j π.symm hπ_symm }

/-- On floor `k < p.height j`, `piecewiseFloorPerm` translates by
`floorStart j (π k) - floorStart j k` onto floor `π k`. -/
theorem piecewiseFloorPerm_apply_floorSetIoi (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) {k : ℕ} (hk : k < p.height j)
    {x : PhaseSpace} (hx : x ∈ p.floorSetIoi j k) :
    (piecewiseFloorPerm p j π hπ x : ℝ) = (x : ℝ) - p.floorStart j k + p.floorStart j (π k) ∧
      piecewiseFloorPerm p j π hπ x ∈ p.floorSetIoi j (π k) := by
  obtain ⟨h1, h2, _⟩ := piecewiseFloorFun_apply_floor p j π hπ hk hx
  exact ⟨h1, h2⟩

/-- Outside `p.towerSet j` (or on any floor fixed by `π`), `piecewiseFloorPerm` fixes `x`. -/
theorem piecewiseFloorPerm_apply_of_fixed (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) {x : PhaseSpace}
    (hfix : ∀ k < p.height j, x ∈ p.floorSetIoi j k → π k = k) :
    piecewiseFloorPerm p j π hπ x = x := by
  by_cases hex : ∃ k < p.height j, x ∈ p.floorSetIoi j k
  · obtain ⟨k, hk, hxk⟩ := hex
    obtain ⟨hval, _⟩ := piecewiseFloorPerm_apply_floorSetIoi p j π hπ hk hxk
    ext1
    rw [hval, hfix k hk hxk]
    ring
  · exact piecewiseFloorFun_apply_not_tower p j π hπ fun k hk hxk ↦ hex ⟨k, hk, hxk⟩

/-- Image of floor `k < p.height j` under `piecewiseFloorPerm` is floor `π k`. -/
theorem image_piecewiseFloorPerm_floorSetIoi (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) {k : ℕ} (hk : k < p.height j) :
    (piecewiseFloorPerm p j π hπ : PhaseSpace → PhaseSpace) '' p.floorSetIoi j k =
      p.floorSetIoi j (π k) := by
  have hπ_symm : ∀ m ≥ p.height j, π.symm m = m := fun m hm ↦
    π.injective (by rw [π.apply_symm_apply, hπ m hm])
  have hπk : π k < p.height j := by
    by_contra hge
    have hfix := hπ (π k) (Nat.not_lt.mp hge)
    have heq := π.injective hfix
    omega
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hxk, rfl⟩
    exact (piecewiseFloorPerm_apply_floorSetIoi p j π hπ hk hxk).2
  · intro hy
    refine ⟨(piecewiseFloorPerm p j π hπ).symm y, ?_,
      (piecewiseFloorPerm p j π hπ).apply_symm_apply y⟩
    have hmem := (piecewiseFloorFun_apply_floor p j π.symm hπ_symm hπk hy).2.1
    rwa [π.symm_apply_apply] at hmem

/-- Inverse of `piecewiseFloorPerm` is `piecewiseFloorPerm` for `π.symm`. -/
theorem piecewiseFloorPerm_symm (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) :
    (piecewiseFloorPerm p j π hπ).symm =
      piecewiseFloorPerm p j π.symm
        (fun k hk ↦ π.injective (by rw [π.apply_symm_apply, hπ k hk])) := by
  rfl

/-- Every `piecewiseFloorPerm` preserves `phaseVol`. -/
theorem measurePreserving_piecewiseFloorPerm (p : RankOneParams) (j : ℕ) (π : Equiv.Perm ℕ)
    (hπ : ∀ k ≥ p.height j, π k = k) :
    MeasurePreserving (piecewiseFloorPerm p j π hπ) phaseVol phaseVol := by
  let P := piecewiseFloorPerm p j π hπ
  refine ⟨P.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply P.measurable hE]
  let Tset : Set PhaseSpace := ⋃ k ∈ Finset.range (p.height j), p.floorSetIoi j k
  have hTm : MeasurableSet Tset :=
    Finset.measurableSet_biUnion _ fun k _ ↦ p.measurableSet_floorSetIoi j k
  have hdisj : (Finset.range (p.height j) : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) :=
    p.pairwiseDisjoint_floorSetIoi j
  have hpre_split : P ⁻¹' E = (P ⁻¹' E ∩ Tset) ∪ (P ⁻¹' E ∩ Tsetᶜ) :=
    (Set.inter_union_compl (P ⁻¹' E) Tset).symm
  have hE_split : E = (E ∩ Tset) ∪ (E ∩ Tsetᶜ) := (Set.inter_union_compl E Tset).symm
  have hcompl_eq : P ⁻¹' E ∩ Tsetᶜ = E ∩ Tsetᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Tset, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    refine and_congr_left fun hnot ↦ ?_
    have hfix : P x = x := piecewiseFloorPerm_apply_of_fixed p j π hπ fun k hk hxk ↦
      False.elim (hnot ⟨k, hk, hxk⟩)
    rw [hfix]
  have hfloor_meas : ∀ k < p.height j,
      phaseVol ((P ⁻¹' E) ∩ p.floorSetIoi j k) = phaseVol (E ∩ p.floorSetIoi j (π k)) := by
    intro k hk
    let c : ℝ := p.floorStart j (π k) - p.floorStart j k
    rw [phaseVol_apply, phaseVol_apply]
    have himg : (Subtype.val : PhaseSpace → ℝ) '' ((P ⁻¹' E) ∩ p.floorSetIoi j k) =
        (fun r : ℝ ↦ r + c) ⁻¹'
          ((Subtype.val : PhaseSpace → ℝ) '' (E ∩ p.floorSetIoi j (π k))) := by
      ext r
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxE, hxk⟩, rfl⟩
        obtain ⟨hval, hmem⟩ := piecewiseFloorPerm_apply_floorSetIoi p j π hπ hk hxk
        refine ⟨P x, ⟨hxE, hmem⟩, ?_⟩
        dsimp only [c]
        linarith
      · rintro ⟨y, ⟨hyE, hyk⟩, hrc⟩
        have hπ_symm : ∀ m ≥ p.height j, π.symm m = m := fun m hm ↦
          π.injective (by rw [π.apply_symm_apply, hπ m hm])
        have hπk : π k < p.height j := by
          by_contra hge
          have hfix := hπ (π k) (Nat.not_lt.mp hge)
          have heq := π.injective hfix
          omega
        obtain ⟨hval_inv, hmem_inv⟩ :=
          piecewiseFloorPerm_apply_floorSetIoi p j π.symm hπ_symm hπk hyk
        rw [π.symm_apply_apply] at hval_inv hmem_inv
        change (P.symm y : ℝ) = _ at hval_inv
        change P.symm y ∈ _ at hmem_inv
        refine ⟨P.symm y, ⟨?_, hmem_inv⟩, ?_⟩
        · simpa using hyE
        · dsimp only [c] at hrc
          linarith
    rw [himg, measure_preimage_add_right volume c]
  have hT_meas : phaseVol (P ⁻¹' E ∩ Tset) = phaseVol (E ∩ Tset) := by
    have h1 : P ⁻¹' E ∩ Tset = ⋃ k ∈ Finset.range (p.height j), (P ⁻¹' E ∩ p.floorSetIoi j k) := by
      simp only [Tset, Set.inter_iUnion₂]
    have h2 : E ∩ Tset = ⋃ k ∈ Finset.range (p.height j), (E ∩ p.floorSetIoi j k) := by
      simp only [Tset, Set.inter_iUnion₂]
    rw [h1, h2,
      measure_biUnion_finset
        (fun a ha b hb hne ↦ (hdisj ha hb hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun k _ ↦ (P.measurable hE).inter (p.measurableSet_floorSetIoi j k)),
      measure_biUnion_finset
        (fun a ha b hb hne ↦ (hdisj ha hb hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun k _ ↦ hE.inter (p.measurableSet_floorSetIoi j k))]
    have hbij : Finset.sum (Finset.range (p.height j))
        (fun k ↦ phaseVol (P ⁻¹' E ∩ p.floorSetIoi j k)) =
        Finset.sum (Finset.range (p.height j))
          (fun k ↦ phaseVol (E ∩ p.floorSetIoi j (π k))) :=
      Finset.sum_congr rfl fun k hk ↦ hfloor_meas k (Finset.mem_range.mp hk)
    rw [hbij]
    refine Finset.sum_bij (fun k _ ↦ π k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      by_contra hge
      have hfix := hπ (π k) (Nat.not_lt.mp hge)
      have heq := π.injective hfix
      omega
    · intro a _ b _ hab
      exact π.injective hab
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨π.symm b, Finset.mem_range.mpr ?_, π.apply_symm_apply b⟩
      by_contra hge
      have hfix := hπ (π.symm b) (Nat.not_lt.mp hge)
      rw [π.apply_symm_apply] at hfix
      omega
  have hdisj_pre : Disjoint (P ⁻¹' E ∩ Tset) (P ⁻¹' E ∩ Tsetᶜ) :=
    disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
  have hdisj_E : Disjoint (E ∩ Tset) (E ∩ Tsetᶜ) :=
    disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
  rw [hpre_split, measure_union hdisj_pre ((P.measurable hE).inter hTm.compl),
    hT_meas, hcompl_eq, ← measure_union hdisj_E (hE.inter hTm.compl), ← hE_split]

/-- Involutive exchange `R` of two distinct stage-`j` floors `i₁, i₂ < p.height j`, acting as the
identity outside `floorSetIoi j i₁ ∪ floorSetIoi j i₂`. -/
def floorSwapEquiv (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) : PhaseSpace ≃ᵐ PhaseSpace :=
  piecewiseFloorPerm p j (Equiv.swap i₁ i₂) fun k hk ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- `floorSwapEquiv` preserves `phaseVol`. -/
theorem measurePreserving_floorSwapEquiv (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) :
    MeasurePreserving (floorSwapEquiv p j i₁ i₂ hi₁ hi₂) phaseVol phaseVol :=
  measurePreserving_piecewiseFloorPerm p j (Equiv.swap i₁ i₂) _

/-- `floorSwapEquiv` is an involution (`R (R x) = x`). -/
theorem floorSwapEquiv_involutive (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) (x : PhaseSpace) :
    floorSwapEquiv p j i₁ i₂ hi₁ hi₂ (floorSwapEquiv p j i₁ i₂ hi₁ hi₂ x) = x := by
  have hsymm : (floorSwapEquiv p j i₁ i₂ hi₁ hi₂).symm = floorSwapEquiv p j i₁ i₂ hi₁ hi₂ := by
    rw [floorSwapEquiv, piecewiseFloorPerm_symm]
    have hswap : (Equiv.swap i₁ i₂).symm = Equiv.swap i₁ i₂ := Equiv.symm_swap i₁ i₂
    have heq : ∀ (π₁ π₂ : Equiv.Perm ℕ) (h₁ : ∀ k ≥ p.height j, π₁ k = k)
        (h₂ : ∀ k ≥ p.height j, π₂ k = k), π₁ = π₂ →
        piecewiseFloorPerm p j π₁ h₁ = piecewiseFloorPerm p j π₂ h₂ := by
      rintro π _ h₁ h₂ rfl
      rfl
    exact heq _ _ _ _ hswap
  calc
    floorSwapEquiv p j i₁ i₂ hi₁ hi₂ (floorSwapEquiv p j i₁ i₂ hi₁ hi₂ x) =
        (floorSwapEquiv p j i₁ i₂ hi₁ hi₂).symm (floorSwapEquiv p j i₁ i₂ hi₁ hi₂ x) := by
      rw [hsymm]
    _ = x := (floorSwapEquiv p j i₁ i₂ hi₁ hi₂).symm_apply_apply x

/-- `floorSwapEquiv` fixes every point outside `floorSetIoi j i₁ ∪ floorSetIoi j i₂`. -/
theorem floorSwapEquiv_eq_self_of_notMem (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) {x : PhaseSpace}
    (hx : x ∉ p.floorSetIoi j i₁ ∪ p.floorSetIoi j i₂) :
    floorSwapEquiv p j i₁ i₂ hi₁ hi₂ x = x := by
  refine piecewiseFloorPerm_apply_of_fixed p j (Equiv.swap i₁ i₂) _ fun k _ hxk ↦ ?_
  have hne1 : k ≠ i₁ := fun h ↦ hx (Or.inl (h ▸ hxk))
  have hne2 : k ≠ i₂ := fun h ↦ hx (Or.inr (h ▸ hxk))
  exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Image of `floorSetIoi j i₁` under `floorSwapEquiv` is `floorSetIoi j i₂`. -/
theorem image_floorSwapEquiv_left (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) :
    (floorSwapEquiv p j i₁ i₂ hi₁ hi₂ : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₁ =
      p.floorSetIoi j i₂ := by
  simpa [floorSwapEquiv] using
    image_piecewiseFloorPerm_floorSetIoi p j (Equiv.swap i₁ i₂)
      (fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) hi₁

/-- Image of `floorSetIoi j i₂` under `floorSwapEquiv` is `floorSetIoi j i₁`. -/
theorem image_floorSwapEquiv_right (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) :
    (floorSwapEquiv p j i₁ i₂ hi₁ hi₂ : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₂ =
      p.floorSetIoi j i₁ := by
  simpa [floorSwapEquiv] using
    image_piecewiseFloorPerm_floorSetIoi p j (Equiv.swap i₁ i₂)
      (fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) hi₂

end FloorPermutations

/-! ### 2. Poisson Swap Cylinder, Sharp Overlap Bound, and Strict-Inequality Counterexample -/

section OverlapAndCounterexample

/-- The Section 4 Poisson cylinder `D = C(E, 0) ∩ C(E', 1)` consisting of counting measures with
count `0` on `E` and count `1` on `E'`. -/
def poissonSwapCylinder (E E' : Set PhaseSpace) : Set (Measure PhaseSpace) :=
  {θ : Measure PhaseSpace | θ E = 0 ∧ θ E' = 1}

lemma measurableSet_poissonSwapCylinder {E E' : Set PhaseSpace}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') :
    MeasurableSet (poissonSwapCylinder E E') :=
  ((Measure.measurable_coe hE) (measurableSet_singleton 0)).inter
    ((Measure.measurable_coe hE') (measurableSet_singleton 1))

private lemma poissonLaw_count_eq_zero {A : Set PhaseSpace} (hA : MeasurableSet A)
    (hfin : phaseVol A < ⊤) :
    phaseVol.poissonLaw {θ : Measure PhaseSpace | θ A = 0} =
      ENNReal.ofReal (Real.exp (-(phaseVol A).toReal)) := by
  have hlaw := (isPoissonRandomMeasure_poissonLaw phaseVol).hasLaw hA hfin
  change phaseVol.poissonLaw ((fun ω : Measure PhaseSpace ↦ (id ω) A) ⁻¹' {(0 : ℝ≥0∞)}) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} := by ext n; simp
  rw [hpre, poissonMeasure_singleton]
  have hcoe : ((phaseVol A).toNNReal : ℝ) = (phaseVol A).toReal := rfl
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hcoe]

private lemma poissonLaw_count_eq_one {A : Set PhaseSpace} (hA : MeasurableSet A)
    (hfin : phaseVol A < ⊤) :
    phaseVol.poissonLaw {θ : Measure PhaseSpace | θ A = 1} =
      ENNReal.ofReal ((phaseVol A).toReal * Real.exp (-(phaseVol A).toReal)) := by
  have hlaw := (isPoissonRandomMeasure_poissonLaw phaseVol).hasLaw hA hfin
  change phaseVol.poissonLaw ((fun ω : Measure PhaseSpace ↦ (id ω) A) ⁻¹' {(1 : ℝ≥0∞)}) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 1),
    hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(1 : ℝ≥0∞)} = {1} := by ext n; simp
  rw [hpre, poissonMeasure_singleton]
  have hcoe : ((phaseVol A).toNNReal : ℝ) = (phaseVol A).toReal := rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, hcoe, mul_comm]

/-- Exact positive measure of `poissonSwapCylinder E E'` when `E, E'` are disjoint measurable sets
of positive finite `phaseVol`. -/
theorem poissonLaw_poissonSwapCylinder_pos {E E' : Set PhaseSpace}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (hdisj : Disjoint E E')
    (_hE_pos : 0 < phaseVol E) (hE_fin : phaseVol E < ⊤)
    (hE'_pos : 0 < phaseVol E') (hE'_fin : phaseVol E' < ⊤) :
    0 < phaseVol.poissonLaw (poissonSwapCylinder E E') := by
  let A : Fin 2 → Set PhaseSpace := ![E, E']
  have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ by fin_cases i <;> assumption
  have hAfin : ∀ i, phaseVol (A i) < ⊤ := fun i ↦ by fin_cases i <;> assumption
  have hAdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have hindep := (isPoissonRandomMeasure_poissonLaw phaseVol).iIndepFun hAm hAfin hAdisj
  have hind2 := hindep.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hprod := hind2.measure_inter_preimage_eq_mul {(0 : ℝ≥0∞)} {(1 : ℝ≥0∞)}
    (measurableSet_singleton 0) (measurableSet_singleton 1)
  have hset_eq : ((fun ω : Measure PhaseSpace ↦ (id ω) (A 0)) ⁻¹' {(0 : ℝ≥0∞)} ∩
      (fun ω : Measure PhaseSpace ↦ (id ω) (A 1)) ⁻¹' {(1 : ℝ≥0∞)}) =
      poissonSwapCylinder E E' := by
    ext θ
    simp [poissonSwapCylinder, A]
  rw [hset_eq] at hprod
  change phaseVol.poissonLaw (poissonSwapCylinder E E') =
    phaseVol.poissonLaw {θ | θ E = 0} * phaseVol.poissonLaw {θ | θ E' = 1} at hprod
  rw [hprod, poissonLaw_count_eq_zero hE hE_fin, poissonLaw_count_eq_one hE' hE'_fin]
  have hE'_real_pos : 0 < (phaseVol E').toReal := ENNReal.toReal_pos hE'_pos.ne' hE'_fin.ne
  exact ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (mul_pos hE'_real_pos (Real.exp_pos _))).ne'

/-- Under the Poisson suspension `R` of `floorSwapEquiv`, `R '' D` is disjoint from `D`. -/
theorem disjoint_poissonSwapCylinder_image (p : RankOneParams) (j i₁ i₂ : ℕ)
    (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j) :
    let R_base := floorSwapEquiv p j i₁ i₂ hi₁ hi₂
    let R := poissonAut R_base (measurePreserving_floorSwapEquiv p j i₁ i₂ hi₁ hi₂)
    let D := poissonSwapCylinder (p.floorSetIoi j i₁) (p.floorSetIoi j i₂)
    Disjoint (R '' D) D := by
  intro R_base R D
  rw [Set.disjoint_left]
  rintro _ ⟨θ, hθD, rfl⟩ hRD
  have hpre1 : R_base ⁻¹' p.floorSetIoi j i₁ = p.floorSetIoi j i₂ := by
    ext x
    rw [Set.mem_preimage]
    constructor
    · intro hx
      have himg : R_base (R_base x) ∈ (R_base : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₁ :=
        ⟨R_base x, hx, rfl⟩
      rw [floorSwapEquiv_involutive, image_floorSwapEquiv_left p j i₁ i₂ hi₁ hi₂] at himg
      exact himg
    · intro hx
      have himg : R_base x ∈ (R_base : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₂ :=
        ⟨x, hx, rfl⟩
      rwa [image_floorSwapEquiv_right p j i₁ i₂ hi₁ hi₂] at himg
  have h1 : (R θ) (p.floorSetIoi j i₁) = θ (p.floorSetIoi j i₂) := by
    rw [poissonAut_apply, Measure.map_apply R_base.measurable (p.measurableSet_floorSetIoi j i₁),
      hpre1]
  have hzero : (R θ) (p.floorSetIoi j i₁) = 0 := hRD.1
  have hone : θ (p.floorSetIoi j i₂) = 1 := hθD.2
  rw [h1, hone] at hzero
  exact one_ne_zero hzero

private lemma poissonLaw_count_ge_one_le {B : Set PhaseSpace} (hB : MeasurableSet B)
    (hBfin : phaseVol B < ⊤) :
    phaseVol.poissonLaw {θ : Measure PhaseSpace | θ B ≠ 0} ≤ phaseVol B := by
  have hcompl : {θ : Measure PhaseSpace | θ B ≠ 0} = {θ : Measure PhaseSpace | θ B = 0}ᶜ := by
    ext θ; simp
  have h0m : MeasurableSet {θ : Measure PhaseSpace | θ B = 0} :=
    (Measure.measurable_coe hB) (measurableSet_singleton 0)
  rw [hcompl, prob_compl_eq_one_sub h0m, poissonLaw_count_eq_zero hB hBfin]
  have hle_real : 1 - Real.exp (-(phaseVol B).toReal) ≤ (phaseVol B).toReal := by
    linarith [Real.add_one_le_exp (-(phaseVol B).toReal)]
  have h1_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-(phaseVol B).toReal)) =
      ENNReal.ofReal (1 - Real.exp (-(phaseVol B).toReal)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  calc
    (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-(phaseVol B).toReal)) =
        ENNReal.ofReal (1 - Real.exp (-(phaseVol B).toReal)) := h1_eq
    _ ≤ ENNReal.ofReal (phaseVol B).toReal := ENNReal.ofReal_le_ofReal hle_real
    _ = phaseVol B := ENNReal.ofReal_toReal hBfin.ne

/-- **Sharp Section 4 cylinder overlap inequality** (repairing the strict `<` on `main.tex` L200):
for any measure-preserving automorphism `T_base` of `(PhaseSpace, phaseVol)` and involutive floor
swap `R_base` on `F = E ∪ E'`,
$$\mu_\circ(RD \cap (T^{-n} \circ R \circ T^n)^{-1} D) \le
  2 \cdot \mathrm{phaseVol}(T_{\mathrm{base}}^n F \cap F).$$ -/
theorem poisson_overlap_le_base_overlap
    (T_base : PhaseSpace ≃ᵐ PhaseSpace) (hT_base : MeasurePreserving T_base phaseVol phaseVol)
    (p : RankOneParams) (j i₁ i₂ : ℕ) (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j)
    (n : ℕ) :
    let E := p.floorSetIoi j i₁
    let E' := p.floorSetIoi j i₂
    let F := E ∪ E'
    let R_base := floorSwapEquiv p j i₁ i₂ hi₁ hi₂
    let hR_base := measurePreserving_floorSwapEquiv p j i₁ i₂ hi₁ hi₂
    let T := poissonAut T_base hT_base
    let R := poissonAut R_base hR_base
    let D := poissonSwapCylinder E E'
    phaseVol.poissonLaw ((R '' D) ∩ ((T.symm^[n] ∘ R ∘ T^[n]) ⁻¹' D)) ≤
      2 * phaseVol ((T_base^[n] '' F) ∩ F) := by
  intro E E' F R_base hR_base T R D
  let g : PhaseSpace → PhaseSpace := T_base.symm^[n] ∘ R_base ∘ T_base^[n]
  have hgm : Measurable g :=
    (T_base.symm.measurable.iterate n).comp (R_base.measurable.comp (T_base.measurable.iterate n))
  have hR_map_F : ∀ y ∈ F, R_base y ∈ F := by
    rintro y (hy1 | hy2)
    · apply Or.inr
      have himg : R_base y ∈ (R_base : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₁ :=
        ⟨y, hy1, rfl⟩
      rwa [image_floorSwapEquiv_left p j i₁ i₂ hi₁ hi₂] at himg
    · apply Or.inl
      have himg : R_base y ∈ (R_base : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i₂ :=
        ⟨y, hy2, rfl⟩
      rwa [image_floorSwapEquiv_right p j i₁ i₂ hi₁ hi₂] at himg
  let B : Set PhaseSpace := ((T_base^[n]) ⁻¹' F) ∩ F
  have hFm : MeasurableSet F :=
    (p.measurableSet_floorSetIoi j i₁).union (p.measurableSet_floorSetIoi j i₂)
  have hFfin : phaseVol F < ⊤ :=
    lt_of_le_of_lt (measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨(p.volume_floorSetIoi_ne_top j i₁).lt_top,
        (p.volume_floorSetIoi_ne_top j i₂).lt_top⟩)
  have hBm : MeasurableSet B := ((T_base.measurable.iterate n) hFm).inter hFm
  have hB_meas_eq : phaseVol B = phaseVol ((T_base^[n] '' F) ∩ F) := by
    have hpre : (T_base^[n]) ⁻¹' ((T_base^[n] '' F) ∩ F) = F ∩ (T_base^[n]) ⁻¹' F := by
      rw [Set.preimage_inter, (T_base.bijective.iterate n).injective.preimage_image]
    have himg_meas : MeasurableSet (T_base^[n] '' F) := by
      rw [iterate_image_eq_preimage T_base.symm_apply_apply T_base.apply_symm_apply n F]
      exact (T_base.symm.measurable.iterate n) hFm
    rw [← (hT_base.iterate n).measure_preimage (himg_meas.inter hFm).nullMeasurableSet,
      hpre, Set.inter_comm]
  have hBfin : phaseVol B < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hFfin
  let M : Set PhaseSpace := B ∪ (g ⁻¹' B)
  have hMm : MeasurableSet M := hBm.union (hgm hBm)
  have hgp : MeasurePreserving g phaseVol phaseVol :=
    ((hT_base.symm T_base).iterate n).comp (hR_base.comp (hT_base.iterate n))
  have hM_le : phaseVol M ≤ 2 * phaseVol B := by
    calc
      phaseVol M ≤ phaseVol B + phaseVol (g ⁻¹' B) := measure_union_le _ _
      _ = phaseVol B + phaseVol B := by rw [hgp.measure_preimage hBm.nullMeasurableSet]
      _ = 2 * phaseVol B := (two_mul _).symm
  have hMfin : phaseVol M < ⊤ :=
    lt_of_le_of_lt hM_le (ENNReal.mul_lt_top (by norm_num) hBfin)
  have hconj_apply : ∀ θ : Measure PhaseSpace,
      T.symm^[n] (R (T^[n] θ)) = θ.map g := fun θ ↦ by
    rw [poissonAut_iterate_apply, poissonAut_apply, poissonAut_symm_iterate_apply,
      Measure.map_map R_base.measurable (T_base.measurable.iterate n),
      Measure.map_map (T_base.symm.measurable.iterate n)
        (R_base.measurable.comp (T_base.measurable.iterate n))]
  have hfix_sdiff : ∀ S ⊆ F, g ⁻¹' S \ M = S \ M := by
    intro S hSF
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage]
    refine and_congr_left fun hx_notM ↦ ?_
    by_cases hTn : T_base^[n] x ∈ F
    · constructor
      · intro hgxS
        have hTn_gx : T_base^[n] (g x) ∈ F := by
          simp only [g, Function.comp_apply]
          rw [iterate_left_inv T_base.apply_symm_apply]
          exact hR_map_F _ hTn
        exact False.elim (hx_notM (Or.inr ⟨hTn_gx, hSF hgxS⟩))
      · intro hxS
        exact False.elim (hx_notM (Or.inl ⟨hTn, hSF hxS⟩))
    · have hgx_eq : g x = x := by
        simp only [g, Function.comp_apply]
        rw [floorSwapEquiv_eq_self_of_notMem p j i₁ i₂ hi₁ hi₂ hTn,
          iterate_left_inv T_base.symm_apply_apply]
      rw [hgx_eq]
  have hmeas_eq_of_zero : ∀ (θ : Measure PhaseSpace) {S : Set PhaseSpace},
      MeasurableSet S → S ⊆ F → θ M = 0 → (θ.map g) S = θ S := by
    intro θ S hSm hSF hθM0
    rw [Measure.map_apply hgm hSm]
    have hsplit1 : θ (g ⁻¹' S) = θ (g ⁻¹' S \ M) + θ (g ⁻¹' S ∩ M) := by
      rw [← measure_union
        (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
        ((hgm hSm).inter hMm), Set.sdiff_union_inter]
    have hsplit2 : θ S = θ (S \ M) + θ (S ∩ M) := by
      rw [← measure_union
        (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
        (hSm.inter hMm), Set.sdiff_union_inter]
    have h0_1 : θ (g ⁻¹' S ∩ M) = 0 := measure_mono_null Set.inter_subset_right hθM0
    have h0_2 : θ (S ∩ M) = 0 := measure_mono_null Set.inter_subset_right hθM0
    rw [hsplit1, hsplit2, h0_1, h0_2, add_zero, add_zero, hfix_sdiff S hSF]
  have hsub_event : (R '' D) ∩ ((T.symm^[n] ∘ R ∘ T^[n]) ⁻¹' D) ⊆
      {θ : Measure PhaseSpace | θ M ≠ 0} := by
    intro θ ⟨hθRD, hθconj⟩ hθM0
    have hθD_eq : θ ∈ D := by
      change (T.symm^[n] (R (T^[n] θ))) ∈ D at hθconj
      rw [hconj_apply θ] at hθconj
      have heq1 := hmeas_eq_of_zero θ (p.measurableSet_floorSetIoi j i₁) Set.subset_union_left hθM0
      have heq2 := hmeas_eq_of_zero θ (p.measurableSet_floorSetIoi j i₂) Set.subset_union_right hθM0
      exact ⟨heq1.symm.trans hθconj.1, heq2.symm.trans hθconj.2⟩
    exact Set.disjoint_left.mp (disjoint_poissonSwapCylinder_image p j i₁ i₂ hi₁ hi₂) hθRD hθD_eq
  calc
    phaseVol.poissonLaw ((R '' D) ∩ ((T.symm^[n] ∘ R ∘ T^[n]) ⁻¹' D))
        ≤ phaseVol.poissonLaw {θ : Measure PhaseSpace | θ M ≠ 0} := measure_mono hsub_event
    _ ≤ phaseVol M := poissonLaw_count_ge_one_le hMm hMfin
    _ ≤ 2 * phaseVol B := hM_le
    _ = 2 * phaseVol ((T_base^[n] '' F) ∩ F) := by rw [hB_meas_eq]

private lemma height_three_ge_eight (p : RankOneParams) : 8 ≤ p.height 3 := by
  have hstep : ∀ j, 2 * p.height j ≤ p.height (j + 1) := fun j ↦ by
    rw [p.height_succ j]
    exact le_trans (Nat.mul_le_mul_right _ (p.hr j)) (Nat.le_add_right _ _)
  have h0 : 1 ≤ p.height 0 := p.height_pos 0
  have h1 : 2 ≤ p.height 1 := by simpa using le_trans (Nat.mul_le_mul_left 2 h0) (hstep 0)
  have h2 : 4 ≤ p.height 2 := by simpa using le_trans (Nat.mul_le_mul_left 2 h1) (hstep 1)
  exact le_trans (Nat.mul_le_mul_left 2 h2) (hstep 2)

/-- **Section 4 overlap bound counterexample (`main.tex` line 200)**: on `sidonRankOneParams`,
taking the two distinct stage-`3` floors `E = floor 0` and `E' = floor 2` (so `F = E ∪ E'`)
and shift `n = 1`, every standing assumption of Section 4 holds (mixing rank-one `T_base`,
involutive floor swap `R_base` on `F`, positive-measure cylinder `D = C(E, 0) ∩ C(E', 1)` with
`R '' D ∩ D = ∅`), yet `phaseVol (T_base^[1] '' F ∩ F) = 0`, so the strict inequality
`< C * phaseVol (T_base^n F ∩ F)` fails for every constant `C : ℝ≥0∞`. -/
theorem counterexample_strict_overlap_bound :
    ∃ (p : RankOneParams) (j i₁ i₂ : ℕ) (hi₁ : i₁ < p.height j) (hi₂ : i₂ < p.height j),
      let E := p.floorSetIoi j i₁
      let E' := p.floorSetIoi j i₂
      let F := E ∪ E'
      let T_base := p.equiv
      let R_base := floorSwapEquiv p j i₁ i₂ hi₁ hi₂
      let hR_base := measurePreserving_floorSwapEquiv p j i₁ i₂ hi₁ hi₂
      let T := poissonAut T_base p.measurePreserving
      let R := poissonAut R_base hR_base
      let D := poissonSwapCylinder E E'
      i₁ ≠ i₂ ∧
      (∀ A B, MeasurableSet A → phaseVol A < ⊤ → MeasurableSet B → phaseVol B < ⊤ →
        Tendsto (fun n : ℕ ↦ phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' A ∩ B))
          atTop (𝓝 0)) ∧
      0 < phaseVol.poissonLaw D ∧
      Disjoint (R '' D) D ∧
      phaseVol ((T_base : PhaseSpace → PhaseSpace)^[1] '' F ∩ F) = 0 ∧
      ∀ C : ℝ≥0∞,
        ¬(phaseVol.poissonLaw ((R '' D) ∩ ((T.symm^[1] ∘ R ∘ T^[1]) ⁻¹' D)) <
          C * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[1] '' F ∩ F)) := by
  let p := sidonRankOneParams
  have hh3 : 8 ≤ p.height 3 := height_three_ge_eight p
  have hi₁ : 0 < p.height 3 := by omega
  have hi₂ : 2 < p.height 3 := by omega
  have hemp : (p.equiv : PhaseSpace → PhaseSpace)^[1] ''
      (p.floorSetIoi 3 0 ∪ p.floorSetIoi 3 2) ∩
      (p.floorSetIoi 3 0 ∪ p.floorSetIoi 3 2) = ∅ := by
    rw [Set.image_union,
      p.image_iterate_floorSetIoi 3 (i := 0) (k := 1) (by omega),
      p.image_iterate_floorSetIoi 3 (i := 2) (k := 1) (by omega)]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (hx1 | hx3) (hx0 | hx2)
    · exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi 3
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁)) (by decide)) hx1 hx0
    · exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi 3
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) (by decide)) hx1 hx2
    · exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi 3
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁)) (by decide)) hx3 hx0
    · exact Set.disjoint_left.mp (p.pairwiseDisjoint_floorSetIoi 3
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) (by decide)) hx3 hx2
  refine ⟨p, 3, 0, 2, hi₁, hi₂, by decide, sidonRankOne_mixing, ?_,
    disjoint_poissonSwapCylinder_image p 3 0 2 hi₁ hi₂, ?_, ?_⟩
  · refine poissonLaw_poissonSwapCylinder_pos (p.measurableSet_floorSetIoi 3 0)
      (p.measurableSet_floorSetIoi 3 2)
      (p.pairwiseDisjoint_floorSetIoi 3 (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) (by decide))
      ?_ (p.volume_floorSetIoi_ne_top 3 0).lt_top ?_ (p.volume_floorSetIoi_ne_top 3 2).lt_top
    · rw [p.volume_floorSetIoi]
      exact ENNReal.ofReal_pos.mpr (p.floorLen_pos 3)
    · rw [p.volume_floorSetIoi]
      exact ENNReal.ofReal_pos.mpr (p.floorLen_pos 3)
  · rw [hemp, measure_empty]
  · intro C
    rw [hemp, measure_empty, mul_zero]
    exact not_lt_zero

end OverlapAndCounterexample

/-! ### 3. Strong Mixing of Poisson Suspensions and 4-Fold Linear Non-Recurrence -/

section LinearNonRecurrenceMain

private lemma sidon_hi₁ : 0 < sidonRankOneParams.height 3 := by
  have := height_three_ge_eight sidonRankOneParams
  omega

private lemma sidon_hi₂ : 2 < sidonRankOneParams.height 3 := by
  have := height_three_ge_eight sidonRankOneParams
  omega

/-- Poisson suspension of the Sidon rank-one transformation `sidonRankOneParams.equiv`. -/
def sidonFourFoldSuspT : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  poissonAut sidonRankOneParams.equiv sidonRankOneParams.measurePreserving

/-- Poisson suspension of the involutive floor swap `R` on floors `0` and `2` of stage `3`. -/
def sidonFourFoldSuspR : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  poissonAut (floorSwapEquiv sidonRankOneParams 3 0 2 sidon_hi₁ sidon_hi₂)
    (measurePreserving_floorSwapEquiv sidonRankOneParams 3 0 2 sidon_hi₁ sidon_hi₂)

/-- Conjugate Poisson suspension `S = R ∘ T ∘ R⁻¹`. -/
def sidonFourFoldSuspS : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  sidonFourFoldSuspR.trans (sidonFourFoldSuspT.trans sidonFourFoldSuspR.symm)

/-- 4-fold product of the involutive floor-swap suspension `R`. -/
def sidonFourFoldR :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivProd (measurableEquivProd sidonFourFoldSuspR sidonFourFoldSuspR)
    (measurableEquivProd sidonFourFoldSuspR sidonFourFoldSuspR)

/-- `m`-th power of the 4-fold product Poisson suspension `(T^×4)^m`. -/
def sidonFourFoldT (m : ℕ) :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivIterate
    (measurableEquivProd (measurableEquivProd sidonFourFoldSuspT sidonFourFoldSuspT)
      (measurableEquivProd sidonFourFoldSuspT sidonFourFoldSuspT)) m

/-- `m`-th power of the 4-fold conjugate product Poisson suspension `(S^×4)^m`. -/
def sidonFourFoldS (m : ℕ) :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivIterate
    (measurableEquivProd (measurableEquivProd sidonFourFoldSuspS sidonFourFoldSuspS)
      (measurableEquivProd sidonFourFoldSuspS sidonFourFoldSuspS)) m

lemma sidonFourFoldSuspT_eq :
    sidonFourFoldSuspT =
      poissonAut sidonRankOneParams.equiv sidonRankOneParams.measurePreserving := by
  rfl

lemma sidonFourFoldSuspR_inv (θ : Measure PhaseSpace) :
    sidonFourFoldSuspR (sidonFourFoldSuspR θ) = θ := by
  dsimp only [sidonFourFoldSuspR]
  rw [poissonAut_apply, poissonAut_apply,
    Measure.map_map (floorSwapEquiv _ _ _ _ _ _).measurable
      (floorSwapEquiv _ _ _ _ _ _).measurable]
  have hcomp : ((floorSwapEquiv sidonRankOneParams 3 0 2 sidon_hi₁ sidon_hi₂ :
      PhaseSpace → PhaseSpace) ∘
      floorSwapEquiv sidonRankOneParams 3 0 2 sidon_hi₁ sidon_hi₂) = id :=
    funext (floorSwapEquiv_involutive sidonRankOneParams 3 0 2 sidon_hi₁ sidon_hi₂)
  rw [hcomp, Measure.map_id]

lemma sidonFourFoldSuspR_symm_eq : sidonFourFoldSuspR.symm = sidonFourFoldSuspR := by
  refine MeasurableEquiv.ext (funext fun θ ↦ ?_)
  calc
    sidonFourFoldSuspR.symm θ =
        sidonFourFoldSuspR.symm (sidonFourFoldSuspR (sidonFourFoldSuspR θ)) := by
      rw [sidonFourFoldSuspR_inv]
    _ = sidonFourFoldSuspR θ := sidonFourFoldSuspR.symm_apply_apply (sidonFourFoldSuspR θ)

lemma sidonFourFoldSuspS_apply (θ : Measure PhaseSpace) :
    sidonFourFoldSuspS θ = sidonFourFoldSuspR (sidonFourFoldSuspT (sidonFourFoldSuspR θ)) := by
  change sidonFourFoldSuspR.symm (sidonFourFoldSuspT (sidonFourFoldSuspR θ)) = _
  rw [sidonFourFoldSuspR_symm_eq]

lemma sidonFourFoldR_apply (θ₁ θ₂ θ₃ θ₄ : Measure PhaseSpace) :
    sidonFourFoldR ((θ₁, θ₂), (θ₃, θ₄)) =
      ((sidonFourFoldSuspR θ₁, sidonFourFoldSuspR θ₂),
       (sidonFourFoldSuspR θ₃, sidonFourFoldSuspR θ₄)) := by
  dsimp only [sidonFourFoldR]
  simp only [measurableEquivProd_apply]

lemma sidonFourFoldR_inv
    (x : (Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :
    sidonFourFoldR (sidonFourFoldR x) = x := by
  rcases x with ⟨⟨θ₁, θ₂⟩, ⟨θ₃, θ₄⟩⟩
  rw [sidonFourFoldR_apply, sidonFourFoldR_apply]
  simp [sidonFourFoldSuspR_inv]

lemma sidonFourFoldR_mp :
    let μ₀ := phaseVol.poissonLaw
    let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    MeasurePreserving sidonFourFoldR μ₄ μ₄ := by
  intro μ₀ μ₄
  have hR : MeasurePreserving sidonFourFoldSuspR μ₀ μ₀ :=
    measurePreserving_poissonAut _ (measurePreserving_floorSwapEquiv sidonRankOneParams 3 0 2 _ _)
  exact measurePreserving_measurableEquivProd
    (measurePreserving_measurableEquivProd hR hR)
    (measurePreserving_measurableEquivProd hR hR)

lemma sidonFourFoldT_apply (m : ℕ) (θ₁ θ₂ θ₃ θ₄ : Measure PhaseSpace) :
    sidonFourFoldT m ((θ₁, θ₂), (θ₃, θ₄)) =
      ((sidonFourFoldSuspT^[m] θ₁, sidonFourFoldSuspT^[m] θ₂),
       (sidonFourFoldSuspT^[m] θ₃, sidonFourFoldSuspT^[m] θ₄)) := by
  dsimp only [sidonFourFoldT]
  rw [measurableEquivIterate_apply]
  simp only [measurableEquivProd_coe, prod_map_iterate]
  rfl

lemma sidonFourFoldS_conj (m : ℕ)
    (x : (Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :
    sidonFourFoldS m x = sidonFourFoldR (sidonFourFoldT m (sidonFourFoldR x)) := by
  rcases x with ⟨⟨θ₁, θ₂⟩, ⟨θ₃, θ₄⟩⟩
  have hS_iter : ∀ (n : ℕ) (θ : Measure PhaseSpace),
      (sidonFourFoldSuspS : Measure PhaseSpace → Measure PhaseSpace)^[n] θ =
        sidonFourFoldSuspR ((sidonFourFoldSuspT : Measure PhaseSpace → Measure PhaseSpace)^[n]
          (sidonFourFoldSuspR θ)) := by
    intro n
    induction n with
    | zero => intro θ; simp [sidonFourFoldSuspR_inv]
    | succ k ih =>
      intro θ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih θ,
        sidonFourFoldSuspS_apply, sidonFourFoldSuspR_inv]
  dsimp only [sidonFourFoldS]
  rw [measurableEquivIterate_apply]
  simp only [measurableEquivProd_coe, prod_map_iterate, sidonFourFoldR_apply, sidonFourFoldT_apply]
  simp only [Prod.map_apply, hS_iter]

/-- Explicit witness `m ≥ 1` and `D' ⊆ Ω₄` for the 4-fold linear non-recurrence pair
`(sidonFourFoldS m, sidonFourFoldT m)`. -/
theorem sidonFourFold_spec :
    let Ω := Measure PhaseSpace
    let μ₀ := phaseVol.poissonLaw
    let Ω₄ := (Ω × Ω) × (Ω × Ω)
    let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    ∃ (m : ℕ) (D' : Set Ω₄),
      1 ≤ m ∧
      MeasurePreserving (sidonFourFoldS m) μ₄ μ₄ ∧
      MeasurePreserving (sidonFourFoldT m) μ₄ μ₄ ∧
      IsStronglyMixing (sidonFourFoldS m) μ₄ ∧
      IsStronglyMixing (sidonFourFoldT m) μ₄ ∧
      kolmogorovSinaiEntropy (sidonFourFoldS m) μ₄ = 0 ∧
      kolmogorovSinaiEntropy (sidonFourFoldT m) μ₄ = 0 ∧
      MeasurableSet D' ∧
      0 < μ₄ D' ∧
      ∀ n ≥ 1, Disjoint ((sidonFourFoldS m : Ω₄ → Ω₄)^[n] '' D')
        ((sidonFourFoldT m : Ω₄ → Ω₄)^[n] '' D') := by
  intro Ω μ₀ Ω₄ μ₄
  let p := sidonRankOneParams
  have hi₁ : 0 < p.height 3 := sidon_hi₁
  have hi₂ : 2 < p.height 3 := sidon_hi₂
  let E := p.floorSetIoi 3 0
  let E' := p.floorSetIoi 3 2
  let F := E ∪ E'
  let T_base := p.equiv
  let hT_base := p.measurePreserving
  let R_base := floorSwapEquiv p 3 0 2 hi₁ hi₂
  let hR_base := measurePreserving_floorSwapEquiv p 3 0 2 hi₁ hi₂
  let T := sidonFourFoldSuspT
  let R := sidonFourFoldSuspR
  let S := sidonFourFoldSuspS
  have hT : MeasurePreserving T μ₀ μ₀ := measurePreserving_poissonAut T_base hT_base
  have hR : MeasurePreserving R μ₀ μ₀ := measurePreserving_poissonAut R_base hR_base
  have hR_inv : ∀ θ : Ω, R (R θ) = θ := sidonFourFoldSuspR_inv
  have hR_symm_eq : R.symm = R := sidonFourFoldSuspR_symm_eq
  have hS_apply : ∀ θ : Ω, S θ = R (T (R θ)) := sidonFourFoldSuspS_apply
  have hS : MeasurePreserving S μ₀ μ₀ := (hR.symm R).comp (hT.comp hR)
  have hT_mix : IsStronglyMixing T μ₀ :=
    isStronglyMixing_poissonAut_of_mixing T_base hT_base sidonRankOne_mixing
  have hS_mix : IsStronglyMixing S μ₀ := by
    have hconj_eq : (S : Ω → Ω) = (R : Ω → Ω) ∘ T ∘ R.symm := by
      ext θ
      simp [hS_apply, hR_symm_eq]
    rw [hconj_eq]
    exact (hR.isStronglyMixing_conjugate_iff (T := T)).mpr hT_mix
  have hT_ent : kolmogorovSinaiEntropy T μ₀ = 0 :=
    kolmogorovSinaiEntropy_poissonAut_eq_zero p
  have hS_ent : kolmogorovSinaiEntropy S μ₀ = 0 := by
    have hsem : Function.Semiconj R S T := fun θ ↦ by
      rw [hS_apply, hR_inv]
    rw [hS.kolmogorovSinaiEntropy_congr_equiv hT hR hsem, hT_ent]
  let D : Set Ω := poissonSwapCylinder E E'
  have hDm : MeasurableSet D :=
    measurableSet_poissonSwapCylinder (p.measurableSet_floorSetIoi 3 0)
      (p.measurableSet_floorSetIoi 3 2)
  have hD_pos : 0 < μ₀ D :=
    poissonLaw_poissonSwapCylinder_pos (p.measurableSet_floorSetIoi 3 0)
      (p.measurableSet_floorSetIoi 3 2)
      (p.pairwiseDisjoint_floorSetIoi 3 (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) (by decide))
      (by rw [p.volume_floorSetIoi]; exact ENNReal.ofReal_pos.mpr (p.floorLen_pos 3))
      (p.volume_floorSetIoi_ne_top 3 0).lt_top
      (by rw [p.volume_floorSetIoi]; exact ENNReal.ofReal_pos.mpr (p.floorLen_pos 3))
      (p.volume_floorSetIoi_ne_top 3 2).lt_top
  have hS_iter : ∀ n : ℕ, ∀ θ : Ω, (S : Ω → Ω)^[n] θ = R ((T : Ω → Ω)^[n] (R θ)) := by
    intro n
    induction n with
    | zero => intro θ; simp [hR_inv]
    | succ k ih =>
      intro θ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih θ, hS_apply, hR_inv]
  have hSD_TD_bound : ∀ n : ℕ,
      μ₀ ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) ≤
        2 * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F) := by
    intro n
    let g_susp : Ω → Ω := (T.symm : Ω → Ω)^[n] ∘ R ∘ (T : Ω → Ω)^[n]
    have hg_inv : ∀ θ : Ω, g_susp (g_susp θ) = θ := fun θ ↦ by
      simp only [g_susp, Function.comp_apply]
      rw [iterate_left_inv T.apply_symm_apply, hR_inv, iterate_left_inv T.symm_apply_apply]
    have hg_mp : MeasurePreserving g_susp μ₀ μ₀ :=
      ((hT.symm T).iterate n).comp (hR.comp (hT.iterate n))
    have hpre_eq : ((T : Ω → Ω)^[n]) ⁻¹' ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) =
        g_susp ⁻¹' (R '' D) ∩ D := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨ω₁, hω₁D, hSω₁⟩, ⟨ω₂, hω₂D, hTω₂⟩⟩
        have hω₂_eq : ω₂ = θ := (T.bijective.iterate n).injective hTω₂
        rw [hω₂_eq] at hω₂D hTω₂
        refine ⟨⟨ω₁, hω₁D, ?_⟩, hω₂D⟩
        rw [hS_iter n ω₁] at hSω₁
        calc
          R ω₁ = (T.symm : Ω → Ω)^[n] ((T : Ω → Ω)^[n] (R ω₁)) :=
            (iterate_left_inv T.symm_apply_apply n (R ω₁)).symm
          _ = (T.symm : Ω → Ω)^[n] (R (R ((T : Ω → Ω)^[n] (R ω₁)))) := by rw [hR_inv]
          _ = g_susp θ := by simp [g_susp, hSω₁]
      · rintro ⟨⟨ω₁, hω₁D, hRω₁⟩, hθD⟩
        refine ⟨⟨ω₁, hω₁D, ?_⟩, ⟨θ, hθD, rfl⟩⟩
        rw [hS_iter n ω₁, hRω₁]
        simp only [g_susp, Function.comp_apply]
        rw [iterate_left_inv T.apply_symm_apply, hR_inv]
    have hset2 : g_susp ⁻¹' (g_susp ⁻¹' (R '' D) ∩ D) = (R '' D) ∩ (g_susp ⁻¹' D) := by
      ext θ
      simp [hg_inv θ]
    have hRD_meas : MeasurableSet (R '' D) := by
      have himg : R '' D = R ⁻¹' D := by
        ext θ
        exact ⟨by rintro ⟨ω, hω, rfl⟩; change R (R ω) ∈ D; rwa [hR_inv],
          fun h ↦ ⟨R θ, h, hR_inv θ⟩⟩
      rw [himg]
      exact R.measurable hDm
    have hSD_meas : MeasurableSet ((S : Ω → Ω)^[n] '' D) := by
      rw [iterate_image_eq_preimage S.symm_apply_apply S.apply_symm_apply n D]
      exact (S.symm.measurable.iterate n) hDm
    have hTD_meas : MeasurableSet ((T : Ω → Ω)^[n] '' D) := by
      rw [iterate_image_eq_preimage T.symm_apply_apply T.apply_symm_apply n D]
      exact (T.symm.measurable.iterate n) hDm
    have hm1 : μ₀ ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) =
        μ₀ (g_susp ⁻¹' (R '' D) ∩ D) := by
      rw [← (hT.iterate n).measure_preimage (hSD_meas.inter hTD_meas).nullMeasurableSet, hpre_eq]
    have hm2 : μ₀ (g_susp ⁻¹' (R '' D) ∩ D) = μ₀ ((R '' D) ∩ (g_susp ⁻¹' D)) := by
      rw [← hg_mp.measure_preimage ((hg_mp.measurable hRD_meas).inter hDm).nullMeasurableSet,
        hset2]
    rw [hm1, hm2]
    exact poisson_overlap_le_base_overlap T_base hT_base p 3 0 2 hi₁ hi₂ n
  let T₂ : (Ω × Ω) ≃ᵐ (Ω × Ω) := measurableEquivProd T T
  let S₂ : (Ω × Ω) ≃ᵐ (Ω × Ω) := measurableEquivProd S S
  let T₄ : Ω₄ ≃ᵐ Ω₄ := measurableEquivProd T₂ T₂
  let S₄ : Ω₄ ≃ᵐ Ω₄ := measurableEquivProd S₂ S₂
  have hT₂_mp : MeasurePreserving T₂ (μ₀.prod μ₀) (μ₀.prod μ₀) :=
    measurePreserving_measurableEquivProd hT hT
  have hS₂_mp : MeasurePreserving S₂ (μ₀.prod μ₀) (μ₀.prod μ₀) :=
    measurePreserving_measurableEquivProd hS hS
  have hT₄_mp : MeasurePreserving T₄ μ₄ μ₄ :=
    measurePreserving_measurableEquivProd hT₂_mp hT₂_mp
  have hS₄_mp : MeasurePreserving S₄ μ₄ μ₄ :=
    measurePreserving_measurableEquivProd hS₂_mp hS₂_mp
  have hT₄_mix : IsStronglyMixing T₄ μ₄ :=
    isStronglyMixing_measurableEquivProd
      (isStronglyMixing_measurableEquivProd hT_mix hT_mix)
      (isStronglyMixing_measurableEquivProd hT_mix hT_mix)
  have hS₄_mix : IsStronglyMixing S₄ μ₄ :=
    isStronglyMixing_measurableEquivProd
      (isStronglyMixing_measurableEquivProd hS_mix hS_mix)
      (isStronglyMixing_measurableEquivProd hS_mix hS_mix)
  have hprod_fun0 : Prod.map (T : Ω → Ω) T = fun q : Ω × Ω ↦ (T q.1, T q.2) := rfl
  have hprod_funS : Prod.map (S : Ω → Ω) S = fun q : Ω × Ω ↦ (S q.1, S q.2) := rfl
  have hprod_fun2 : Prod.map (T₂ : Ω × Ω → Ω × Ω) T₂ = fun q : Ω₄ ↦ (T₂ q.1, T₂ q.2) := rfl
  have hprod_funS2 : Prod.map (S₂ : Ω × Ω → Ω × Ω) S₂ = fun q : Ω₄ ↦ (S₂ q.1, S₂ q.2) := rfl
  have hT₂_ent : kolmogorovSinaiEntropy T₂ (μ₀.prod μ₀) = 0 := by
    dsimp only [T₂]
    rw [measurableEquivProd_coe, hprod_fun0]
    exact kolmogorovSinaiEntropy_prod_eq_zero hT hT hT_ent hT_ent
  have hS₂_ent : kolmogorovSinaiEntropy S₂ (μ₀.prod μ₀) = 0 := by
    dsimp only [S₂]
    rw [measurableEquivProd_coe, hprod_funS]
    exact kolmogorovSinaiEntropy_prod_eq_zero hS hS hS_ent hS_ent
  have hT₄_ent : kolmogorovSinaiEntropy T₄ μ₄ = 0 := by
    dsimp only [T₄]
    rw [measurableEquivProd_coe, hprod_fun2]
    exact kolmogorovSinaiEntropy_prod_eq_zero hT₂_mp hT₂_mp hT₂_ent hT₂_ent
  have hS₄_ent : kolmogorovSinaiEntropy S₄ μ₄ = 0 := by
    dsimp only [S₄]
    rw [measurableEquivProd_coe, hprod_funS2]
    exact kolmogorovSinaiEntropy_prod_eq_zero hS₂_mp hS₂_mp hS₂_ent hS₂_ent
  let D₄ : Set Ω₄ := (D ×ˢ D) ×ˢ (D ×ˢ D)
  have hD₄m : MeasurableSet D₄ := (hDm.prod hDm).prod (hDm.prod hDm)
  have hD₄_meas : μ₄ D₄ = μ₀ D ^ 4 := by
    dsimp only [D₄, μ₄]
    rw [Measure.prod_prod, Measure.prod_prod]
    ring
  have hD₄_pos : 0 < μ₄ D₄ := by
    rw [hD₄_meas, pos_iff_ne_zero]
    exact pow_ne_zero 4 hD_pos.ne'
  have hD₄_overlap : ∀ n : ℕ,
      μ₄ ((S₄ : Ω₄ → Ω₄)^[n] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[n] '' D₄) =
        μ₀ ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) ^ 4 := by
    intro n
    have hS4_img : (S₄ : Ω₄ → Ω₄)^[n] '' D₄ =
        (((S : Ω → Ω)^[n] '' D) ×ˢ ((S : Ω → Ω)^[n] '' D)) ×ˢ
        (((S : Ω → Ω)^[n] '' D) ×ˢ ((S : Ω → Ω)^[n] '' D)) := by
      dsimp only [Ω₄, S₄, S₂, D₄]
      rw [measurableEquivProd_coe, measurableEquivProd_coe, prod_map_iterate, prod_map_iterate,
        Set.prodMap_image_prod, Set.prodMap_image_prod]
    have hT4_img : (T₄ : Ω₄ → Ω₄)^[n] '' D₄ =
        (((T : Ω → Ω)^[n] '' D) ×ˢ ((T : Ω → Ω)^[n] '' D)) ×ˢ
        (((T : Ω → Ω)^[n] '' D) ×ˢ ((T : Ω → Ω)^[n] '' D)) := by
      dsimp only [Ω₄, T₄, T₂, D₄]
      rw [measurableEquivProd_coe, measurableEquivProd_coe, prod_map_iterate, prod_map_iterate,
        Set.prodMap_image_prod, Set.prodMap_image_prod]
    rw [hS4_img, hT4_img, Set.prod_inter_prod, Set.prod_inter_prod]
    dsimp only [μ₄]
    rw [Measure.prod_prod, Measure.prod_prod]
    ring
  have hF_bi : F = ⋃ i ∈ ({0, 2} : Finset ℕ), p.floorSetIoi 3 i := by
    ext x
    simp [F, E, E']
  have hsum_base : Summable (fun n : ℕ ↦
      16 * (phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F)).toReal ^ 4) := by
    rw [hF_bi]
    exact (sidonRankOne_summable_fourth 3 {0, 2} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega)).mul_left 16
  let a : ℕ → ℝ := fun n ↦
    (μ₄ ((S₄ : Ω₄ → Ω₄)^[n] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[n] '' D₄)).toReal
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ ↦ ENNReal.toReal_nonneg
  have ha_le : ∀ n : ℕ, a n ≤
      16 * (phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F)).toReal ^ 4 := by
    intro n
    have hFfin : phaseVol F < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _)
        (ENNReal.add_lt_top.mpr ⟨(p.volume_floorSetIoi_ne_top 3 0).lt_top,
          (p.volume_floorSetIoi_ne_top 3 2).lt_top⟩)
    have hinter_fin : phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) hFfin
    have hbound4 : μ₄ ((S₄ : Ω₄ → Ω₄)^[n] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[n] '' D₄) ≤
        (2 * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F)) ^ 4 := by
      rw [hD₄_overlap n]
      exact pow_le_pow_left' (hSD_TD_bound n) 4
    have hrhs_ne : (2 * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F)) ^ 4 ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) hinter_fin.ne)
    have htr := ENNReal.toReal_mono hrhs_ne hbound4
    change a n ≤ _ at htr
    refine htr.trans_eq ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    ring
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le hsum_base
  have htail_zero : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, a (k + M)) atTop (𝓝 0) :=
    tendsto_sum_nat_add a
  have hD₄_real_pos : 0 < (μ₄ D₄).toReal :=
    ENNReal.toReal_pos hD₄_pos.ne' (measure_ne_top μ₄ D₄)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htail_zero ((μ₄ D₄).toReal / 2) (by positivity)
  let m : ℕ := max M₀ 1
  have hm_ge1 : 1 ≤ m := le_max_right _ _
  have hm_geM₀ : M₀ ≤ m := le_max_left _ _
  have htail_lt : (∑' k : ℕ, a (k + m)) < (μ₄ D₄).toReal := by
    have hd := hM₀ m hm_geM₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ ha_nonneg _)] at hd
    linarith
  have hsubseq_le : (∑' k : ℕ, a (m * (k + 1))) ≤ ∑' r : ℕ, a (r + m) := by
    have hsum_shift : Summable (fun r : ℕ ↦ a (r + m)) :=
      (summable_nat_add_iff m).mpr ha_sum
    have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun k₁ k₂ heq ↦
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by omega)) heq
    have hterm_eq : ∀ k : ℕ, a (m * (k + 1)) = a (m * k + m) := fun k ↦
      congrArg a (Nat.mul_succ m k)
    simp_rw [hterm_eq]
    exact tsum_comp_le_tsum_of_inj hsum_shift (fun _ ↦ ha_nonneg _) hinj
  have hsum_enn_lt : (∑' k : ℕ,
      μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄)) <
      μ₄ D₄ := by
    have hsum_sub : Summable (fun k : ℕ ↦ a (m * (k + 1))) :=
      ha_sum.comp_injective fun k₁ k₂ heq ↦ by
        have hsucc := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by omega)) heq
        omega
    have henn_eq : (∑' k : ℕ,
        μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄)) =
        ENNReal.ofReal (∑' k : ℕ, a (m * (k + 1))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ha_nonneg _) hsum_sub]
      congr 1
      ext k
      exact (ENNReal.ofReal_toReal (measure_ne_top μ₄ _)).symm
    rw [henn_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ₄ D₄)]
    exact ENNReal.ofReal_lt_ofReal_iff hD₄_real_pos |>.mpr (hsubseq_le.trans_lt htail_lt)
  let S_fin := sidonFourFoldS m
  let T_fin := sidonFourFoldT m
  let bad : ℕ → Set Ω₄ := fun k ↦
    ((S_fin : Ω₄ → Ω₄)^[k + 1]) ⁻¹'
      (((S_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) ∩ ((T_fin : Ω₄ → Ω₄)^[k + 1] '' D₄))
  have hbad_meas : ∀ k : ℕ, MeasurableSet (bad k) := by
    intro k
    have hSm : MeasurableSet ((S_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) := by
      rw [iterate_image_eq_preimage S_fin.symm_apply_apply S_fin.apply_symm_apply (k + 1) D₄]
      exact (S_fin.symm.measurable.iterate (k + 1)) hD₄m
    have hTm : MeasurableSet ((T_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) := by
      rw [iterate_image_eq_preimage T_fin.symm_apply_apply T_fin.apply_symm_apply (k + 1) D₄]
      exact (T_fin.symm.measurable.iterate (k + 1)) hD₄m
    exact (S_fin.measurable.iterate (k + 1)) (hSm.inter hTm)
  have hS_fin_mp : MeasurePreserving S_fin μ₄ μ₄ :=
    measurePreserving_measurableEquivIterate hS₄_mp m
  have hT_fin_mp : MeasurePreserving T_fin μ₄ μ₄ :=
    measurePreserving_measurableEquivIterate hT₄_mp m
  have hS_fin_coe : (S_fin : Ω₄ → Ω₄) = (S₄ : Ω₄ → Ω₄)^[m] := by
    dsimp only [S_fin, sidonFourFoldS, S₄, S₂]
    exact measurableEquivIterate_coe _ m
  have hT_fin_coe : (T_fin : Ω₄ → Ω₄) = (T₄ : Ω₄ → Ω₄)^[m] := by
    dsimp only [T_fin, sidonFourFoldT, T₄, T₂]
    exact measurableEquivIterate_coe _ m
  have hbad_vol : ∀ k : ℕ, μ₄ (bad k) =
      μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄) := by
    intro k
    have hSm : MeasurableSet ((S_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) := by
      rw [iterate_image_eq_preimage S_fin.symm_apply_apply S_fin.apply_symm_apply (k + 1) D₄]
      exact (S_fin.symm.measurable.iterate (k + 1)) hD₄m
    have hTm : MeasurableSet ((T_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) := by
      rw [iterate_image_eq_preimage T_fin.symm_apply_apply T_fin.apply_symm_apply (k + 1) D₄]
      exact (T_fin.symm.measurable.iterate (k + 1)) hD₄m
    dsimp only [bad]
    rw [(hS_fin_mp.iterate (k + 1)).measure_preimage (hSm.inter hTm).nullMeasurableSet,
      hS_fin_coe, hT_fin_coe, ← Function.iterate_mul, ← Function.iterate_mul]
  let D' : Set Ω₄ := D₄ \ ⋃ k : ℕ, bad k
  have hD'm : MeasurableSet D' := hD₄m.diff (MeasurableSet.iUnion hbad_meas)
  have hD'_pos : 0 < μ₄ D' := by
    have hunion_lt : μ₄ (⋃ k : ℕ, bad k) < μ₄ D₄ := by
      refine lt_of_le_of_lt (measure_iUnion_le bad) ?_
      simp_rw [hbad_vol]
      exact hsum_enn_lt
    have hle : μ₄ D₄ ≤ μ₄ D' + μ₄ (⋃ k : ℕ, bad k) := by
      calc
        μ₄ D₄ ≤ μ₄ (D' ∪ ⋃ k : ℕ, bad k) :=
          measure_mono fun x hx ↦ by
            by_cases h : x ∈ ⋃ k, bad k
            · exact Or.inr h
            · exact Or.inl ⟨hx, h⟩
        _ ≤ μ₄ D' + μ₄ (⋃ k : ℕ, bad k) := measure_union_le _ _
    by_contra hzero
    have hD'0 : μ₄ D' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
    rw [hD'0, zero_add] at hle
    exact (not_le_of_gt hunion_lt) hle
  refine ⟨m, D', hm_ge1, hS_fin_mp, hT_fin_mp,
    isStronglyMixing_measurableEquivIterate hS₄_mix hm_ge1,
    isStronglyMixing_measurableEquivIterate hT₄_mix hm_ge1,
    ?_, ?_, hD'm, hD'_pos, ?_⟩
  · rw [hS_fin_coe, hS₄_mp.kolmogorovSinaiEntropy_iterate m, hS₄_ent, smul_zero]
  · rw [hT_fin_coe, hT₄_mp.kolmogorovSinaiEntropy_iterate m, hT₄_ent, smul_zero]
  · intro n hn
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxD', rfl⟩ ⟨y, hyD', hyx⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply hxD'.2
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    exact ⟨⟨x, hxD'.1, rfl⟩, ⟨y, hyD'.1, hyx⟩⟩

/-- **Main Section 4 Theorem (`arXiv:2410.11787`, lines 181–210)**: there exist a probability
space `(Ω₄, μ₄)` (realized as the 4-fold product of the Poisson suspension over
`sidonRankOneParams`), two strongly mixing zero-entropy automorphisms `S_fin, T_fin : Ω₄ ≃ᵐ Ω₄`,
and a measurable set `D' ⊆ Ω₄` of strictly positive measure such that for every `n ≥ 1`,
`S_fin^[n] '' D' ∩ T_fin^[n] '' D' = ∅`. -/
theorem exists_linearNonRecurrent_zeroEntropy_pair :
    let Ω := Measure PhaseSpace
    let μ₀ := phaseVol.poissonLaw
    let Ω₄ := (Ω × Ω) × (Ω × Ω)
    let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    ∃ (S_fin T_fin : Ω₄ ≃ᵐ Ω₄) (D' : Set Ω₄),
      MeasurePreserving S_fin μ₄ μ₄ ∧
      MeasurePreserving T_fin μ₄ μ₄ ∧
      IsStronglyMixing S_fin μ₄ ∧
      IsStronglyMixing T_fin μ₄ ∧
      kolmogorovSinaiEntropy S_fin μ₄ = 0 ∧
      kolmogorovSinaiEntropy T_fin μ₄ = 0 ∧
      MeasurableSet D' ∧
      0 < μ₄ D' ∧
      ∀ n ≥ 1, Disjoint ((S_fin : Ω₄ → Ω₄)^[n] '' D') ((T_fin : Ω₄ → Ω₄)^[n] '' D') := by
  intro Ω μ₀ Ω₄ μ₄
  obtain ⟨m, D', _, hS_mp, hT_mp, hS_mix, hT_mix, hS_ent, hT_ent, hD', hD'_pos, hdisj⟩ :=
    sidonFourFold_spec
  exact ⟨sidonFourFoldS m, sidonFourFoldT m, D',
    hS_mp, hT_mp, hS_mix, hT_mix, hS_ent, hT_ent, hD', hD'_pos, hdisj⟩

end LinearNonRecurrenceMain

end Papers.arxiv_2410_11787
