module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Bounded
public import PaperLib.Topology.ContinuousMap.Multiplier
public import Papers.arxiv_2405_11148.MainTheorem

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Section 6: Bounded Groups of Lattice Isomorphisms

Formalizes Section 6 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`:

- **Bounded subgroups & `‖·‖_G`**: `IsBoundedLatticeEquivGroup`, `groupSupSeminorm`, lattice
  equivalence, `G`-invariance, and AM-norm preservation (`groupSupSeminorm_sup_of_nonneg`).
- **Weighted norm formula**: `groupWeightInf` (`m`),
  `groupWeightSup` (`m_G`), uniform bounds, and `‖f‖_G = ⨆ t, m_G t * |f t|`.
- **Continuity under local equicontinuity**: continuity and bounded
  multiplier realization `groupWeightBCF` of `m_G`, giving `‖f‖_G = ‖M_{m_G} f‖_∞`.
- **Counterexample remark (`arXiv:2405.11148v1`, L1951–1960)**: compact ultrametric space
  `BoundedIsoRemarkPoint` (`{0,1} × ℕ ∪ {∞}`) and dyadic group `remarkGroup` exhibiting
  failure of local equicontinuity of `(a_g)`, discontinuity of `m`, SOT-divergence of `(g_n)`,
  and SOT-convergence of `(f ↦ f ∘ φ_n)` to `1`.
- **Isometric conjugation & displays**:
  `conjGroupWeightEquiv` (`Φ T = M_{m_G} T M_{m_G⁻¹}`), `conjGroupWeightCLMEquiv`, norm & SOT
  bicontinuity, `isDisplayableOn_of_isBounded_isLocallyEquicontinuous`,
  `isDisplayableOn_of_isBounded_isLocallyEquicontinuous_exists_metric`, and direct unconjugated
  norm realization `exists_renorming_eq_latticeEquiv_range_of_bounded`.
  (The `C_b(X)` representation and displayability subsection `\label{p:isomorphisms of Cb}` is
  formalized in `Papers.arxiv_2405_11148.CbLatticeIsoGroups`.)

## Source correspondence

- Section 6 setup (`arXiv:2405.11148v1`, L1907–1916): `IsBoundedLatticeEquivGroup`,
  `groupSupSeminorm`, `isLatticeEquivNorm_groupSupSeminorm`, `groupSupSeminorm_map_of_mem`,
  `groupSupSeminorm_sup_of_nonneg`, `groupSupSeminorm_sup_of_nonneg_c0`.
- `\label{t: bounded-group-weighted-norm}` (L1919–1936): `groupWeightInf`, `groupWeightSup`,
  `groupSupSeminorm_le_one_iff_abs_le_groupWeightInf`, `groupSupSeminorm_eq_iSup_mul`.
- `\label{nice renorming}` (L1938–1949): `continuous_groupWeightInf`,
  `continuous_groupWeightSup`, `groupWeightBCF`, `groupSupSeminorm_eq_norm_mulZeroAtInfty`.
- Remark (L1951–1960): `BoundedIsoRemarkPoint`, `remarkGen`, `remarkGroup`,
  `isBoundedLatticeEquivGroup_remarkGroup`, `not_isLocallyEquicontinuous_remarkGroup_weight`,
  `groupWeightInf_remarkGroup_infty`, `groupWeightInf_remarkGroup_true`,
  `not_continuous_groupWeightInf_remarkGroup`, `not_tendsto_sot_remarkGen`,
  `tendsto_sot_comp_remarkFlip`.
- `\label{handle groups}` (L1962–1972): `conjGroupWeightEquiv`, `conjGroupWeightCLMEquiv`,
  `conjGroupWeightToIsometry`, `exists_hom_latticeEquiv_to_latticeIsometry`.
- `\label{display of bounded groups}` (L1974–1978):
  `isDisplayableOn_of_isBounded_isLocallyEquicontinuous`,
  `isDisplayableOn_of_isBounded_isLocallyEquicontinuous_exists_metric`,
  `exists_renorming_eq_latticeEquiv_range_of_bounded`.

## Formalization Notes

- In the Remark at `arXiv:2405.11148v1`, L1959, the source refers forward to `Φ⁻¹` and `Φ g_n`
  before `Φ` is defined at L1963 via `mult_{m_G}` (which is not bounded-continuous here); the
  formalization verifies the remark directly via `g_n` and `compHomeomorphLatticeIsometry φ_n`
  (which agrees pointwise with `m_G · g_n(m · f)` on bounded functions).
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty BoundedContinuousFunction

/-! ### 1. Bounded subgroups of `LatticeEquiv E` and the invariant norm `‖·‖_G` -/

section BoundedGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

/-- A subgroup `G ≤ LatticeEquiv E` is *bounded* if `C⁻¹ * ‖x‖ ≤ ‖g x‖ ≤ C * ‖x‖` holds
uniformly for all `g ∈ G` and `x ∈ E` for some `C > 0`. -/
def IsBoundedLatticeEquivGroup (G : Subgroup (LatticeEquiv E)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : E), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖

theorem isBoundedLatticeEquivGroup_def (G : Subgroup (LatticeEquiv E)) :
    IsBoundedLatticeEquivGroup G =
      (∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : E), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖) := rfl

@[simp, grind =]
theorem isBoundedLatticeEquivGroup_iff (G : Subgroup (LatticeEquiv E)) :
    IsBoundedLatticeEquivGroup G ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (g : G) (x : E), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖ := Iff.rfl

/-- `G ≤ LatticeEquiv E` is bounded iff the operator norms `{‖g‖ | g ∈ G}` are bounded above. -/
theorem isBoundedLatticeEquivGroup_iff_bddAbove_opNorm (G : Subgroup (LatticeEquiv E)) :
    IsBoundedLatticeEquivGroup G ↔
      BddAbove (Set.range fun g : G ↦
        ‖(g.1.toContinuousLinearEquiv : E →L[ℝ] E)‖) := by
  constructor
  · rintro ⟨C, hC, hbounds⟩
    refine ⟨C, Set.forall_mem_range.mpr fun g ↦ ?_⟩
    exact ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ (hbounds g x).2
  · rintro ⟨M, hM⟩
    let C : ℝ := max M 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hupper : ∀ (g : G) (x : E), ‖g.1 x‖ ≤ C * ‖x‖ := fun g x ↦ by
      have hop : ‖(g.1.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤ C :=
        (hM ⟨g, rfl⟩).trans (le_max_left M 1)
      exact ((g.1.toContinuousLinearEquiv : E →L[ℝ] E).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
    refine ⟨C, hC, fun g x ↦ ⟨?_, hupper g x⟩⟩
    have hinv := hupper g⁻¹ (g.1 x)
    have hid : (g⁻¹).1 (g.1 x) = x := by
      rw [Subgroup.coe_inv]; exact g.1.inv_apply_self x
    rw [hid] at hinv
    exact (inv_mul_le_iff₀ hC).mpr hinv

private lemma bddAbove_range_norm_apply {G : Subgroup (LatticeEquiv E)}
    (hG : IsBoundedLatticeEquivGroup G) (x : E) :
    BddAbove (Set.range fun g : G ↦ ‖g.1 x‖) := by
  obtain ⟨C, _, hbounds⟩ := hG
  exact ⟨C * ‖x‖, Set.forall_mem_range.mpr fun g ↦ (hbounds g x).2⟩

/-- The `G`-invariant supremum seminorm `‖x‖_G = ⨆ g : G, ‖g x‖` of a bounded group `G`. -/
noncomputable def groupSupSeminorm (G : Subgroup (LatticeEquiv E))
    (hG : IsBoundedLatticeEquivGroup G) : Seminorm ℝ E where
  toFun x := ⨆ g : G, ‖g.1 x‖
  map_zero' := by simp
  add_le' x y := by
    refine ciSup_le fun g ↦ ?_
    calc ‖g.1 (x + y)‖ = ‖g.1 x + g.1 y‖ := by rw [map_add]
      _ ≤ ‖g.1 x‖ + ‖g.1 y‖ := norm_add_le _ _
      _ ≤ (⨆ h : G, ‖h.1 x‖) + ⨆ h : G, ‖h.1 y‖ :=
          add_le_add (le_ciSup (bddAbove_range_norm_apply hG x) g)
            (le_ciSup (bddAbove_range_norm_apply hG y) g)
  neg' x := by simp [map_neg]
  smul' r x := by
    rw [Real.norm_eq_abs]
    by_cases hr : r = 0
    · simp [hr]
    · have hpos : 0 < |r| := abs_pos.mpr hr
      refine le_antisymm (ciSup_le fun g ↦ ?_) ?_
      · rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_range_norm_apply hG x) g) hpos.le
      · rw [← le_div_iff₀' hpos, div_eq_inv_mul]
        refine ciSup_le fun g ↦ ?_
        have hle := le_ciSup (bddAbove_range_norm_apply hG (r • x)) g
        change ‖g.1 (r • x)‖ ≤ ⨆ h : G, ‖h.1 (r • x)‖ at hle
        rw [map_smul, norm_smul, Real.norm_eq_abs] at hle
        exact (le_inv_mul_iff₀ hpos).mpr hle

theorem groupSupSeminorm_def (G : Subgroup (LatticeEquiv E))
    (hG : IsBoundedLatticeEquivGroup G) (x : E) :
    groupSupSeminorm G hG x = ⨆ g : G, ‖g.1 x‖ := rfl

@[simp, grind =]
theorem groupSupSeminorm_apply (G : Subgroup (LatticeEquiv E))
    (hG : IsBoundedLatticeEquivGroup G) (x : E) :
    groupSupSeminorm G hG x = ⨆ g : G, ‖g.1 x‖ := rfl

/-- For `0 ≤ r`, `groupSupSeminorm G hG x ≤ r ↔ ∀ g : G, ‖g.1 x‖ ≤ r`. -/
theorem groupSupSeminorm_le_iff {G : Subgroup (LatticeEquiv E)}
    (hG : IsBoundedLatticeEquivGroup G) {x : E} {r : ℝ} :
    groupSupSeminorm G hG x ≤ r ↔ ∀ g : G, ‖g.1 x‖ ≤ r :=
  ciSup_le_iff (bddAbove_range_norm_apply hG x)

/-- Individual bound `‖g x‖ ≤ ‖x‖_G` for every `g : G`. -/
theorem le_groupSupSeminorm {G : Subgroup (LatticeEquiv E)}
    (hG : IsBoundedLatticeEquivGroup G) (g : G) (x : E) :
    ‖g.1 x‖ ≤ groupSupSeminorm G hG x :=
  le_ciSup (bddAbove_range_norm_apply hG x) g

/-- Lower bound `‖x‖ ≤ ‖x‖_G` obtained at `1 ∈ G`. -/
theorem norm_le_groupSupSeminorm {G : Subgroup (LatticeEquiv E)}
    (hG : IsBoundedLatticeEquivGroup G) (x : E) :
    ‖x‖ ≤ groupSupSeminorm G hG x := by
  simpa using le_groupSupSeminorm hG 1 x

/-- `groupSupSeminorm G hG` is an equivalent lattice norm whenever `E` has a solid norm. -/
theorem isLatticeEquivNorm_groupSupSeminorm [HasSolidNorm E]
    (G : Subgroup (LatticeEquiv E)) (hG : IsBoundedLatticeEquivGroup G) :
    IsLatticeEquivNorm (groupSupSeminorm G hG) := by
  rcases hG with ⟨C, hC, hbounds⟩
  have hG' : IsBoundedLatticeEquivGroup G := ⟨C, hC, hbounds⟩
  refine ⟨fun x y hxy ↦ ciSup_le fun g ↦ ?_, 1, C, zero_lt_one, fun x ↦ ?_⟩
  · have hmono : Monotone g.1 := g.1.toOrderIso.monotone
    have habs : |g.1 x| ≤ |g.1 y| := by
      rw [← g.1.map_abs, ← g.1.map_abs]; exact hmono hxy
    exact (HasSolidNorm.solid habs).trans (le_groupSupSeminorm hG' g y)
  · rw [one_mul]
    exact ⟨norm_le_groupSupSeminorm hG' x,
      (groupSupSeminorm_le_iff hG').mpr fun g ↦ (hbounds g x).2⟩

/-- `groupSupSeminorm G hG` is invariant under every element `g₀ ∈ G`. -/
theorem groupSupSeminorm_map_of_mem {G : Subgroup (LatticeEquiv E)}
    (hG : IsBoundedLatticeEquivGroup G) (g₀ : G) (x : E) :
    groupSupSeminorm G hG (g₀.1 x) = groupSupSeminorm G hG x := by
  refine le_antisymm ?_ ?_
  · refine (groupSupSeminorm_le_iff hG).mpr fun g ↦ ?_
    simpa only [Subgroup.coe_mul, LatticeEquiv.mul_apply] using le_groupSupSeminorm hG (g * g₀) x
  · refine (groupSupSeminorm_le_iff hG).mpr fun g ↦ ?_
    have heq : (g * g₀⁻¹).1 (g₀.1 x) = g.1 x := by
      simp [LatticeEquiv.mul_apply]
    simpa only [heq] using le_groupSupSeminorm hG (g * g₀⁻¹) (g₀.1 x)

/-- **AM-norm preservation**: if `‖·‖` is an AM-norm on `E` (i.e. `‖a ⊔ b‖ = max ‖a‖ ‖b‖` for
`0 ≤ a, 0 ≤ b`), then `groupSupSeminorm G hG` is also an AM-norm. -/
theorem groupSupSeminorm_sup_of_nonneg (G : Subgroup (LatticeEquiv E))
    (hG : IsBoundedLatticeEquivGroup G)
    (hAM : ∀ a b : E, 0 ≤ a → 0 ≤ b → ‖a ⊔ b‖ = max ‖a‖ ‖b‖)
    {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    groupSupSeminorm G hG (x ⊔ y) =
      max (groupSupSeminorm G hG x) (groupSupSeminorm G hG y) := by
  refine le_antisymm ?_ ?_
  · refine (groupSupSeminorm_le_iff hG).mpr fun g ↦ ?_
    have hgx : 0 ≤ g.1 x := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hx
    have hgy : 0 ≤ g.1 y := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hy
    rw [g.1.map_sup, hAM _ _ hgx hgy]
    exact max_le_max (le_groupSupSeminorm hG g x) (le_groupSupSeminorm hG g y)
  · refine max_le ?_ ?_
    · refine (groupSupSeminorm_le_iff hG).mpr fun g ↦ ?_
      have hgx : 0 ≤ g.1 x := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hx
      have hgy : 0 ≤ g.1 y := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hy
      have hmax : ‖g.1 x‖ ≤ max ‖g.1 x‖ ‖g.1 y‖ := le_max_left _ _
      rw [← hAM _ _ hgx hgy, ← g.1.map_sup] at hmax
      exact hmax.trans (le_groupSupSeminorm hG g (x ⊔ y))
    · refine (groupSupSeminorm_le_iff hG).mpr fun g ↦ ?_
      have hgx : 0 ≤ g.1 x := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hx
      have hgy : 0 ≤ g.1 y := by simpa only [map_zero] using g.1.map_le_map_iff.mpr hy
      have hmax : ‖g.1 y‖ ≤ max ‖g.1 x‖ ‖g.1 y‖ := le_max_right _ _
      rw [← hAM _ _ hgx hgy, ← g.1.map_sup] at hmax
      exact hmax.trans (le_groupSupSeminorm hG g (x ⊔ y))

/-- Specialization of `groupSupSeminorm_sup_of_nonneg` to `C₀(X, ℝ)`. -/
theorem groupSupSeminorm_sup_of_nonneg_c0 {X : Type*} [TopologicalSpace X]
    (G : Subgroup (LatticeEquiv C₀(X, ℝ))) (hG : IsBoundedLatticeEquivGroup G)
    {x y : C₀(X, ℝ)} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    groupSupSeminorm G hG (x ⊔ y) =
      max (groupSupSeminorm G hG x) (groupSupSeminorm G hG y) := by
  refine groupSupSeminorm_sup_of_nonneg G hG (fun a b ha hb ↦ le_antisymm ?_ ?_) hx hy
  · refine (ZeroAtInftyContinuousMap.norm_le (le_max_iff.mpr (Or.inl (norm_nonneg a)))).mpr
      fun t ↦ ?_
    have ha0 : 0 ≤ a t := ha t
    have hb0 : 0 ≤ b t := hb t
    change |max (a t) (b t)| ≤ max ‖a‖ ‖b‖
    rw [abs_of_nonneg (le_sup_iff.mpr (Or.inl ha0))]
    exact max_le_max ((le_abs_self (a t)).trans (a.norm_coe_le_norm t))
      ((le_abs_self (b t)).trans (b.norm_coe_le_norm t))
  · refine max_le ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (a ⊔ b))).mpr fun t ↦ ?_
      have ha0 : 0 ≤ a t := ha t
      have hb0 : 0 ≤ b t := hb t
      change |a t| ≤ ‖a ⊔ b‖
      rw [abs_of_nonneg ha0]
      exact (le_max_left (a t) (b t)).trans
        ((le_abs_self (max (a t) (b t))).trans ((a ⊔ b).norm_coe_le_norm t))
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (a ⊔ b))).mpr fun t ↦ ?_
      have hb0 : 0 ≤ b t := hb t
      change |b t| ≤ ‖a ⊔ b‖
      rw [abs_of_nonneg hb0]
      exact (le_max_right (a t) (b t)).trans
        ((le_abs_self (max (a t) (b t))).trans ((a ⊔ b).norm_coe_le_norm t))

end BoundedGroups

/-! ### 2. Weighted norm formula -/

section WeightedGroupNorm

section WeightedTopologyFree

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

private lemma weight_bounds_of_isBounded {G : Subgroup (LatticeEquiv C₀(X, ℝ))} {C : ℝ}
    (hC : 0 < C) (hbounds : ∀ (g : G) (x : C₀(X, ℝ)), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖)
    (g : G) (t : X) :
    C⁻¹ ≤ g.1.latticeWeight t ∧ g.1.latticeWeight t ≤ C := by
  have hop_le : ∀ h : G, ‖(h.1.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤ C := fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ (hbounds h x).2
  have hupper : ∀ (h : G) (s : X), h.1.latticeWeight s ≤ C := fun h s ↦ by
    have hnorm : ‖h.1.latticeWeight‖ ≤ C := by
      rw [← h.1.opNorm_eq_norm_latticeWeight]; exact hop_le h
    have habs : |h.1.latticeWeight s| ≤ ‖h.1.latticeWeight‖ := by
      simpa only [Real.norm_eq_abs] using h.1.latticeWeight.norm_coe_le_norm s
    exact (le_abs_self _).trans (habs.trans hnorm)
  refine ⟨?_, hupper g t⟩
  have hinv := hupper g⁻¹ (g.1.latticeHomeomorph t)
  rw [Subgroup.coe_inv, LatticeEquiv.latticeWeight_inv_apply, Homeomorph.symm_apply_apply] at hinv
  exact inv_le_of_inv_le₀ (g.1.latticeWeight_pos t) hinv

/-- Pointwise infimum weight `m(t) = ⨅ g : G, a_g(t)`. -/
noncomputable def groupWeightInf (G : Subgroup (LatticeEquiv C₀(X, ℝ))) (t : X) : ℝ :=
  ⨅ g : G, g.1.latticeWeight t

/-- Pointwise reciprocal weight `m_G(t) = m(t)⁻¹`. -/
noncomputable def groupWeightSup (G : Subgroup (LatticeEquiv C₀(X, ℝ))) (t : X) : ℝ :=
  (groupWeightInf G t)⁻¹

theorem groupWeightInf_def (G : Subgroup (LatticeEquiv C₀(X, ℝ))) (t : X) :
    groupWeightInf G t = ⨅ g : G, g.1.latticeWeight t := rfl

theorem groupWeightSup_def (G : Subgroup (LatticeEquiv C₀(X, ℝ))) (t : X) :
    groupWeightSup G t = (groupWeightInf G t)⁻¹ := rfl

private lemma bddBelow_range_latticeWeight {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G) (t : X) :
    BddBelow (Set.range fun g : G ↦ g.1.latticeWeight t) := by
  obtain ⟨C, hC, hbounds⟩ := hG
  exact ⟨C⁻¹, Set.forall_mem_range.mpr fun g ↦ (weight_bounds_of_isBounded hC hbounds g t).1⟩

/-- Uniform bounds `C⁻¹ ≤ groupWeightInf G t ≤ 1` for bounded `G` with constant `C`. -/
theorem groupWeightInf_bounds {G : Subgroup (LatticeEquiv C₀(X, ℝ))} {C : ℝ} (hC : 0 < C)
    (hbounds : ∀ (g : G) (x : C₀(X, ℝ)), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖) (t : X) :
    C⁻¹ ≤ groupWeightInf G t ∧ groupWeightInf G t ≤ 1 := by
  have hG : IsBoundedLatticeEquivGroup G := ⟨C, hC, hbounds⟩
  refine ⟨le_ciInf fun g ↦ (weight_bounds_of_isBounded hC hbounds g t).1, ?_⟩
  have hle := ciInf_le (bddBelow_range_latticeWeight hG t) (1 : G)
  change groupWeightInf G t ≤ (1 : G).1.latticeWeight t at hle
  simpa only [Subgroup.coe_one, LatticeEquiv.latticeWeight_one,
    FunLike.coe_one, Pi.one_apply] using hle

/-- `0 < groupWeightInf G t` whenever `G` is bounded. -/
theorem groupWeightInf_pos {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G) (t : X) : 0 < groupWeightInf G t := by
  obtain ⟨C, hC, hbounds⟩ := hG
  exact lt_of_lt_of_le (inv_pos.mpr hC) (groupWeightInf_bounds hC hbounds t).1

/-- Uniform bounds `1 ≤ groupWeightSup G t ≤ C` for bounded `G` with constant `C`. -/
theorem groupWeightSup_bounds {G : Subgroup (LatticeEquiv C₀(X, ℝ))} {C : ℝ} (hC : 0 < C)
    (hbounds : ∀ (g : G) (x : C₀(X, ℝ)), C⁻¹ * ‖x‖ ≤ ‖g.1 x‖ ∧ ‖g.1 x‖ ≤ C * ‖x‖) (t : X) :
    1 ≤ groupWeightSup G t ∧ groupWeightSup G t ≤ C := by
  have hG : IsBoundedLatticeEquivGroup G := ⟨C, hC, hbounds⟩
  have hpos := groupWeightInf_pos hG t
  have hinf := groupWeightInf_bounds hC hbounds t
  refine ⟨(one_le_inv₀ hpos).mpr hinf.2, (inv_le_comm₀ hC hpos).mp hinf.1⟩

/-- `0 < groupWeightSup G t` whenever `G` is bounded. -/
theorem groupWeightSup_pos {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G) (t : X) : 0 < groupWeightSup G t :=
  inv_pos.mpr (groupWeightInf_pos hG t)

/-- Level-set equivalence `‖x‖_G ≤ 1 ↔ ∀ t, |x t| ≤ m(t)` for the bounded-group supremum norm. -/
theorem groupSupSeminorm_le_one_iff_abs_le_groupWeightInf
    {G : Subgroup (LatticeEquiv C₀(X, ℝ))} (hG : IsBoundedLatticeEquivGroup G) (x : C₀(X, ℝ)) :
    groupSupSeminorm G hG x ≤ 1 ↔ ∀ t : X, |x t| ≤ groupWeightInf G t := by
  rw [groupSupSeminorm_le_iff hG]
  have h1 : (∀ g : G, ‖g.1 x‖ ≤ 1) ↔ ∀ (g : G) (t : X), |(g.1 x) t| ≤ 1 :=
    forall_congr' fun g ↦ ZeroAtInftyContinuousMap.norm_le zero_le_one
  have h2 : (∀ (g : G) (t : X), |(g.1 x) t| ≤ 1) ↔
      ∀ (g : G) (t : X), |x (g.1.latticeHomeomorph t)| ≤
        g⁻¹.1.latticeWeight (g.1.latticeHomeomorph t) := by
    refine forall₂_congr fun g t ↦ ?_
    rw [g.1.apply_eq_latticeWeight_mul, abs_mul,
      abs_of_pos (g.1.latticeWeight_pos t), Subgroup.coe_inv,
      LatticeEquiv.latticeWeight_inv_apply, Homeomorph.symm_apply_apply]
    have ha : 0 < g.1.latticeWeight t := g.1.latticeWeight_pos t
    constructor
    · intro h
      exact (le_div_iff₀' ha).mpr (by simpa only [div_eq_inv_mul] using h) |> fun h' ↦ by
        rwa [one_div] at h'
    · intro h
      have h' : g.1.latticeWeight t * |x (g.1.latticeHomeomorph t)| ≤
          g.1.latticeWeight t * (g.1.latticeWeight t)⁻¹ :=
        mul_le_mul_of_nonneg_left h ha.le
      rwa [mul_inv_cancel₀ ha.ne'] at h'
  have h3 : (∀ (g : G) (t : X), |x (g.1.latticeHomeomorph t)| ≤
        g⁻¹.1.latticeWeight (g.1.latticeHomeomorph t)) ↔
      ∀ (t : X) (g : G), |x t| ≤ g.1.latticeWeight t := by
    constructor
    · intro h t g
      simpa only [inv_inv, Homeomorph.apply_symm_apply] using
        h g⁻¹ ((g⁻¹).1.latticeHomeomorph.symm t)
    · intro h g t
      exact h (g.1.latticeHomeomorph t) g⁻¹
  rw [h1, h2, h3]
  exact forall_congr' fun t ↦ (le_ciInf_iff (bddBelow_range_latticeWeight hG t)).symm

/-- For any bounded subgroup `G ≤ LatticeEquiv C₀(X, ℝ)`, the supremum norm satisfies
`‖x‖_G = ⨆ t : X, m_G(t) * |x(t)|` for every `x : C₀(X, ℝ)`. -/
theorem groupSupSeminorm_eq_iSup_mul {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G) (x : C₀(X, ℝ)) :
    groupSupSeminorm G hG x = ⨆ t : X, groupWeightSup G t * |x t| := by
  obtain ⟨C, hC, hbounds⟩ := hG
  have hG' : IsBoundedLatticeEquivGroup G := ⟨C, hC, hbounds⟩
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have hx0 : x = 0 := ZeroAtInftyContinuousMap.ext fun t ↦ isEmptyElim t
    subst hx0; simp
  · have hbdd : BddAbove (Set.range fun t : X ↦ groupWeightSup G t * |x t|) := by
      refine ⟨C * ‖x‖, Set.forall_mem_range.mpr fun t ↦ ?_⟩
      exact mul_le_mul (groupWeightSup_bounds hC hbounds t).2
        (ZeroAtInftyContinuousMap.norm_coe_le_norm x t) (abs_nonneg _) hC.le
    have hiff : ∀ r : ℝ, 0 < r →
        (groupSupSeminorm G hG' x ≤ r ↔ (⨆ t : X, groupWeightSup G t * |x t|) ≤ r) := by
      intro r hr
      rw [ciSup_le_iff hbdd]
      have hsc : groupSupSeminorm G hG' x ≤ r ↔ groupSupSeminorm G hG' (r⁻¹ • x) ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact (inv_mul_le_one₀ hr).symm
      rw [hsc, groupSupSeminorm_le_one_iff_abs_le_groupWeightInf hG']
      refine forall_congr' fun t ↦ ?_
      have hm : 0 < groupWeightInf G t := groupWeightInf_pos hG' t
      rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), groupWeightSup_def]
      constructor
      · intro h
        have h1 : |x t| ≤ r * groupWeightInf G t := (inv_mul_le_iff₀ hr).mp h
        have h2 : (groupWeightInf G t)⁻¹ * |x t| ≤
            (groupWeightInf G t)⁻¹ * (r * groupWeightInf G t) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hm).le
        have h3 : (groupWeightInf G t)⁻¹ * (r * groupWeightInf G t) = r := by
          rw [mul_comm r, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
        rwa [h3] at h2
      · intro h
        have h1 : |x t| ≤ groupWeightInf G t * r := (inv_mul_le_iff₀ hm).mp h
        have h2 : r⁻¹ * |x t| ≤ r⁻¹ * (groupWeightInf G t * r) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
        have h3 : r⁻¹ * (groupWeightInf G t * r) = groupWeightInf G t := by
          rw [mul_comm (groupWeightInf G t) r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        rwa [h3] at h2
    refine le_antisymm ?_ ?_
    · by_cases hzero : (⨆ t : X, groupWeightSup G t * |x t|) = 0
      · have hx0 : x = 0 := ZeroAtInftyContinuousMap.ext fun t ↦ by
          have ht : groupWeightSup G t * |x t| ≤ 0 := hzero ▸ le_ciSup hbdd t
          have ht_pos : 0 < groupWeightSup G t := groupWeightSup_pos hG' t
          have habs : |x t| ≤ 0 := nonpos_of_mul_nonpos_right ht ht_pos
          exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
        rw [hzero, hx0, map_zero]
      · have hpos : 0 < ⨆ t : X, groupWeightSup G t * |x t| :=
          lt_of_le_of_ne (le_ciSup_of_le hbdd (Classical.arbitrary X)
            (mul_nonneg (groupWeightSup_pos hG' _).le (abs_nonneg _))) (Ne.symm hzero)
        exact (hiff _ hpos).mpr le_rfl
    · by_cases hzero : groupSupSeminorm G hG' x = 0
      · have hx0 : x = 0 :=
          (isLatticeEquivNorm_groupSupSeminorm G hG').eq_zero_iff x |>.mp hzero
        rw [hzero, hx0]
        exact ciSup_le fun t ↦ by simp
      · have hpos : 0 < groupSupSeminorm G hG' x :=
          lt_of_le_of_ne (apply_nonneg _ x) (Ne.symm hzero)
        exact (hiff _ hpos).mp le_rfl

end WeightedTopologyFree

section NiceRenorming

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- If `G ≤ LatticeEquiv C₀(X, ℝ)` is bounded and `(g.1.latticeWeight)_{g : G}` is locally
equicontinuous, then `groupWeightInf G` is continuous on `X`. -/
theorem continuous_groupWeightInf {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    Continuous (groupWeightInf G) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds t
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    isLocallyEquicontinuous_iff_metric.mp ha_eq K hK_comp (ε / 2) (half_pos hε)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK_nhds
  refine ⟨min δ r, lt_min hδ hr_pos, fun s hs ↦ ?_⟩
  have hsK : s ∈ K := hr_sub (Metric.mem_ball.mpr (hs.trans_le (min_le_right δ r)))
  have htK : t ∈ K := mem_of_mem_nhds hK_nhds
  have hst : dist s t < δ := hs.trans_le (min_le_left δ r)
  have h1 : groupWeightInf G s ≤ groupWeightInf G t + ε / 2 := by
    have hev : ∀ g : G, groupWeightInf G s - ε / 2 ≤ g.1.latticeWeight t := fun g ↦ by
      have hpt : |g.1.latticeWeight s - g.1.latticeWeight t| < ε / 2 :=
        hδ_bound s hsK t htK hst g
      have hle : groupWeightInf G s ≤ g.1.latticeWeight s :=
        ciInf_le (bddBelow_range_latticeWeight hG s) g
      linarith [(abs_sub_lt_iff.mp hpt).1]
    have hinf : groupWeightInf G s - ε / 2 ≤ groupWeightInf G t := le_ciInf hev
    linarith
  have h2 : groupWeightInf G t ≤ groupWeightInf G s + ε / 2 := by
    have hev : ∀ g : G, groupWeightInf G t - ε / 2 ≤ g.1.latticeWeight s := fun g ↦ by
      have hpt : |g.1.latticeWeight s - g.1.latticeWeight t| < ε / 2 :=
        hδ_bound s hsK t htK hst g
      have hle : groupWeightInf G t ≤ g.1.latticeWeight t :=
        ciInf_le (bddBelow_range_latticeWeight hG t) g
      linarith [(abs_sub_lt_iff.mp hpt).2]
    have hinf : groupWeightInf G t - ε / 2 ≤ groupWeightInf G s := le_ciInf hev
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- `groupWeightSup G` is continuous whenever `G` is bounded and `(g.1.latticeWeight)_{g : G}` is
locally equicontinuous. -/
theorem continuous_groupWeightSup {G : Subgroup (LatticeEquiv C₀(X, ℝ))}
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    Continuous (groupWeightSup G) :=
  (continuous_groupWeightInf hG ha_eq).inv₀ fun t ↦ (groupWeightInf_pos hG t).ne'

/-- Bounded continuous multiplier `m_G : X →ᵇ ℝ` realizing `‖x‖_G = ‖m_G · x‖_∞`. -/
noncomputable def groupWeightBCF (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (groupWeightSup G)
    (continuous_groupWeightSup hG ha_eq) hG.choose fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (groupWeightSup_pos hG t)]
      exact (groupWeightSup_bounds hG.choose_spec.1 hG.choose_spec.2 t).2

@[simp, grind =]
theorem groupWeightBCF_apply (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) (t : X) :
    groupWeightBCF G hG ha_eq t = groupWeightSup G t := rfl

/-- Bounded continuous reciprocal multiplier `m = m_G⁻¹ : X →ᵇ ℝ`. -/
noncomputable def groupWeightInvBCF (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (groupWeightInf G)
    (continuous_groupWeightInf hG ha_eq) 1 fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (groupWeightInf_pos hG t)]
      exact (groupWeightInf_bounds hG.choose_spec.1 hG.choose_spec.2 t).2

@[simp, grind =]
theorem groupWeightInvBCF_apply (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) (t : X) :
    groupWeightInvBCF G hG ha_eq t = groupWeightInf G t := rfl

/-- Uniform norm identity `‖x‖_G = ‖M_{m_G} x‖_∞` on `C₀(X, ℝ)` when `(a_g)` is locally
equicontinuous. -/
theorem groupSupSeminorm_eq_norm_mulZeroAtInfty (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (x : C₀(X, ℝ)) :
    groupSupSeminorm G hG x =
      ‖BoundedContinuousFunction.mulZeroAtInftyCLM (groupWeightBCF G hG ha_eq) x‖ := by
  rw [groupSupSeminorm_eq_iSup_mul hG x, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ ?_
  rw [BoundedContinuousFunction.mulZeroAtInftyCLM_apply, groupWeightBCF_apply, Real.norm_eq_abs,
    abs_mul, abs_of_pos (groupWeightSup_pos hG t)]

end NiceRenorming

end WeightedGroupNorm

/-! ### 3. Counterexample remark for discontinuous `m` and non-SOT-continuous `Φ⁻¹` -/

section RemarkExample

/-- One-point compactification `{0,1} × ℕ ∪ {∞}` of `Bool × ℕ` (`false` = `0`, `true` = `1`). -/
inductive BoundedIsoRemarkPoint : Type
  | infty : BoundedIsoRemarkPoint
  | pt : Bool → ℕ → BoundedIsoRemarkPoint
  deriving DecidableEq

namespace BoundedIsoRemarkPoint

private def level : BoundedIsoRemarkPoint → WithTop ℕ
  | infty => ⊤
  | pt _ k => k

/-- Distance function on `BoundedIsoRemarkPoint` inducing the ultrametric topology. -/
noncomputable def distFn (u v : BoundedIsoRemarkPoint) : ℝ :=
  if u = v then 0
  else match u, v with
    | infty, pt _ k => (2 : ℝ)⁻¹ ^ k
    | pt _ k, infty => (2 : ℝ)⁻¹ ^ k
    | pt _ k, pt _ m => (2 : ℝ)⁻¹ ^ min k m
    | infty, infty => 0

private lemma distFn_eq_level (u v : BoundedIsoRemarkPoint) (hne : u ≠ v) :
    ∃ n : ℕ, min (level u) (level v) = (n : WithTop ℕ) ∧ distFn u v = (2 : ℝ)⁻¹ ^ n := by
  cases u with
  | infty => cases v with
    | infty => exact absurd rfl hne
    | pt b k => exact ⟨k, rfl, by simp [distFn, hne]⟩
  | pt b₁ k => cases v with
    | infty => exact ⟨k, rfl, by simp [distFn, hne]⟩
    | pt b₂ m => exact ⟨min k m, rfl, by simp [distFn, hne]⟩

lemma distFn_self (u : BoundedIsoRemarkPoint) : distFn u u = 0 := by simp [distFn]

lemma distFn_comm (u v : BoundedIsoRemarkPoint) : distFn u v = distFn v u := by
  cases u <;> cases v <;> simp [distFn, eq_comm, min_comm]

lemma distFn_eq_zero {u v : BoundedIsoRemarkPoint} (h : distFn u v = 0) : u = v := by
  by_contra hne
  obtain ⟨n, -, hdist⟩ := distFn_eq_level u v hne
  rw [hdist] at h
  exact (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n).ne' h

private lemma distFn_nonneg (u v : BoundedIsoRemarkPoint) : 0 ≤ distFn u v := by
  by_cases h : u = v
  · subst h; rw [distFn_self]
  · obtain ⟨n, -, hdist⟩ := distFn_eq_level u v h
    rw [hdist]; positivity

lemma distFn_triangle (u v w : BoundedIsoRemarkPoint) :
    distFn u w ≤ distFn u v + distFn v w := by
  by_cases huw : u = w
  · subst huw; rw [distFn_self]; exact add_nonneg (distFn_nonneg _ _) (distFn_nonneg _ _)
  · obtain ⟨nuw, hluw, hduw⟩ := distFn_eq_level u w huw
    rw [hduw]
    by_cases huv : u = v
    · subst huv; rw [distFn_self, zero_add]
      obtain ⟨nvw, hlvw, hdvw⟩ := distFn_eq_level u w huw
      rw [hdvw]; rw [hluw] at hlvw; cases hlvw; rfl
    · by_cases hvw : v = w
      · subst hvw; rw [distFn_self, add_zero]
        obtain ⟨nuv, hluv, hduv⟩ := distFn_eq_level u v huw
        rw [hduv]; rw [hluw] at hluv; cases hluv; rfl
      · obtain ⟨nuv, hluv, hduv⟩ := distFn_eq_level u v huv
        obtain ⟨nvw, hlvw, hdvw⟩ := distFn_eq_level v w hvw
        rw [hduv, hdvw]
        have hmin : min nuv nvw ≤ nuw := by
          have hle : min (min (level u) (level v)) (min (level v) (level w)) ≤
              min (level u) (level w) :=
            le_min (min_le_of_left_le (min_le_left _ _))
              (min_le_of_right_le (min_le_right _ _))
          rw [hluv, hlvw, hluw] at hle
          exact WithTop.coe_le_coe.mp hle
        rcases le_total nuv nvw with h | h
        · have h1 : (2 : ℝ)⁻¹ ^ nuw ≤ (2 : ℝ)⁻¹ ^ nuv :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by simpa [min_eq_left h] using hmin)
          linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ nvw by positivity]
        · have h2 : (2 : ℝ)⁻¹ ^ nuw ≤ (2 : ℝ)⁻¹ ^ nvw :=
            pow_le_pow_of_le_one (by positivity) (by norm_num)
              (by simpa [min_eq_right h] using hmin)
          linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ nuv by positivity]

/-- Ultrametric `MetricSpace` structure on `BoundedIsoRemarkPoint`. -/
noncomputable instance instMetricSpace : MetricSpace BoundedIsoRemarkPoint where
  dist := distFn
  dist_self := distFn_self
  dist_comm := distFn_comm
  dist_triangle := distFn_triangle
  eq_of_dist_eq_zero := distFn_eq_zero

lemma dist_eq (u v : BoundedIsoRemarkPoint) : dist u v = distFn u v := rfl

/-- Distance from `(b, k)` to `∞` in `BoundedIsoRemarkPoint` is `2⁻¹ ^ k`. -/
theorem dist_pt_infty (b : Bool) (k : ℕ) : dist (pt b k) infty = (2 : ℝ)⁻¹ ^ k := by
  rw [dist_eq]; simp [distFn]

instance instCountable : Countable BoundedIsoRemarkPoint := by
  let f : BoundedIsoRemarkPoint → Option (Bool × ℕ)
    | infty => none
    | pt b k => some (b, k)
  exact Function.Injective.countable (f := f) fun a b h ↦ by
    cases a <;> cases b <;> simp_all [f]

/-- `BoundedIsoRemarkPoint` is compact (the one-point compactification of `{0,1} × ℕ`). -/
instance instCompactSpace : CompactSpace BoundedIsoRemarkPoint := ⟨by
  rw [isCompact_iff_finite_subcover]
  classical
  intro α U hUo hc
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hc (mem_univ infty))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hUo i₀).mem_nhds hi₀)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  choose i_fin hi_fin using fun p : Bool × Fin N ↦ mem_iUnion.mp (hc (mem_univ (pt p.1 p.2.1)))
  refine ⟨insert i₀ (Finset.univ.image i_fin), fun u _ ↦ ?_⟩
  cases u with
  | infty => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | pt b k =>
    by_cases hk : k < N
    · exact mem_iUnion₂.mpr ⟨i_fin (b, ⟨k, hk⟩),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        hi_fin (b, ⟨k, hk⟩)⟩
    · refine mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hball (Metric.mem_ball.mpr ?_)⟩
      rw [dist_pt_infty]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hk)).trans_lt hN⟩

instance instPolishSpace : PolishSpace BoundedIsoRemarkPoint := inferInstance

end BoundedIsoRemarkPoint

/-- Coordinate-flip map on `BoundedIsoRemarkPoint` along fibers `n ∈ s`. -/
def remarkFlipFn (s : Finset ℕ) : BoundedIsoRemarkPoint → BoundedIsoRemarkPoint
  | .infty => .infty
  | .pt b n => .pt (if n ∈ s then !b else b) n

lemma continuous_remarkFlipFn (s : Finset ℕ) : Continuous (remarkFlipFn s) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun u v ↦ ?_)
  rw [BoundedIsoRemarkPoint.dist_eq, BoundedIsoRemarkPoint.dist_eq]
  cases u with
  | infty => cases v with
    | infty => rfl
    | pt b k => simp [remarkFlipFn, BoundedIsoRemarkPoint.distFn]
  | pt b₁ k => cases v with
    | infty => simp [remarkFlipFn, BoundedIsoRemarkPoint.distFn]
    | pt b₂ m =>
      by_cases hk : k = m
      · subst hk; by_cases hin : k ∈ s <;> by_cases hb : b₁ = b₂ <;>
          simp [remarkFlipFn, hin, hb, BoundedIsoRemarkPoint.distFn]
      · have hne1 : BoundedIsoRemarkPoint.pt (if k ∈ s then !b₁ else b₁) k ≠
            BoundedIsoRemarkPoint.pt (if m ∈ s then !b₂ else b₂) m := by
          intro h; apply hk; injection h
        have hne2 : BoundedIsoRemarkPoint.pt b₁ k ≠ BoundedIsoRemarkPoint.pt b₂ m := by
          intro h; apply hk; injection h
        simp [remarkFlipFn, BoundedIsoRemarkPoint.distFn, hne1, hne2]

/-- Homeomorphism of `BoundedIsoRemarkPoint` flipping the `Bool` coordinate on fibers `n ∈ s`. -/
def remarkFlipHomeomorph (s : Finset ℕ) :
    BoundedIsoRemarkPoint ≃ₜ BoundedIsoRemarkPoint where
  toFun := remarkFlipFn s
  invFun := remarkFlipFn s
  left_inv u := by
    cases u with
    | infty => rfl
    | pt b n => by_cases hn : n ∈ s <;> simp [remarkFlipFn, hn]
  right_inv u := by
    cases u with
    | infty => rfl
    | pt b n => by_cases hn : n ∈ s <;> simp [remarkFlipFn, hn]
  continuous_toFun := continuous_remarkFlipFn s
  continuous_invFun := continuous_remarkFlipFn s

@[simp]
theorem remarkFlipHomeomorph_infty (s : Finset ℕ) :
    remarkFlipHomeomorph s BoundedIsoRemarkPoint.infty = BoundedIsoRemarkPoint.infty := rfl

@[simp]
theorem remarkFlipHomeomorph_pt (s : Finset ℕ) (b : Bool) (n : ℕ) :
    remarkFlipHomeomorph s (.pt b n) = .pt (if n ∈ s then !b else b) n := rfl

@[simp]
theorem remarkFlipHomeomorph_trans (s t : Finset ℕ) :
    (remarkFlipHomeomorph s).trans (remarkFlipHomeomorph t) =
      remarkFlipHomeomorph (symmDiff s t) := by
  ext u
  cases u with
  | infty => rfl
  | pt b n =>
    simp only [Homeomorph.trans_apply, remarkFlipHomeomorph_pt]
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [hs, ht, symmDiff_def]

/-- Raw weight function `a_s` on `BoundedIsoRemarkPoint` for `remarkWeightBCF`. -/
noncomputable def remarkWeightFn (s : Finset ℕ) : BoundedIsoRemarkPoint → ℝ
  | .infty => 1
  | .pt b n => if n ∈ s then (if b then 1 / 2 else 2) else 1

lemma continuous_remarkWeightFn (s : Finset ℕ) :
    Continuous (remarkWeightFn s) := by
  rw [continuous_iff_continuousAt]
  intro u
  cases u with
  | infty =>
    let N : ℕ := s.sup id + 1
    refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventually_of_mem
      (Metric.ball_mem_nhds BoundedIsoRemarkPoint.infty
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N)) fun v hv ↦ ?_)
    cases v with
    | infty => rfl
    | pt b n =>
      rw [Metric.mem_ball, BoundedIsoRemarkPoint.dist_pt_infty] at hv
      have hnot : n ∉ s := fun hns ↦ by
        have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
        have hpow : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ n :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith
      simp [remarkWeightFn, hnot]
  | pt b k =>
    refine (continuousAt_const (y := remarkWeightFn s (.pt b k))).congr (Filter.eventually_of_mem
      (Metric.ball_mem_nhds (BoundedIsoRemarkPoint.pt b k)
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))) fun v hv ↦ ?_)
    have heq : v = BoundedIsoRemarkPoint.pt b k := by
      by_contra hne
      rw [Metric.mem_ball] at hv
      cases v with
      | infty =>
        rw [dist_comm, BoundedIsoRemarkPoint.dist_pt_infty] at hv
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
        linarith
      | pt b' m =>
        have hd : dist (BoundedIsoRemarkPoint.pt b' m) (.pt b k) = (2 : ℝ)⁻¹ ^ min m k := by
          rw [BoundedIsoRemarkPoint.dist_eq]; simp [BoundedIsoRemarkPoint.distFn, hne]
        rw [hd] at hv
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ min m k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num)
            (Nat.le_succ_of_le (min_le_right m k))
        linarith
    subst heq; rfl

/-- Bounded continuous weight `a_s` on `BoundedIsoRemarkPoint` taking `2` at `(false, n)` and
`1 / 2` at `(true, n)` for `n ∈ s`, and `1` elsewhere. -/
noncomputable def remarkWeightBCF (s : Finset ℕ) : BoundedIsoRemarkPoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (remarkWeightFn s)
    (continuous_remarkWeightFn s) 2 fun u ↦ by
      rw [Real.norm_eq_abs]
      cases u with
      | infty => dsimp [remarkWeightFn]; norm_num
      | pt b n => dsimp [remarkWeightFn]; split_ifs <;> norm_num

@[simp]
theorem remarkWeightBCF_infty (s : Finset ℕ) :
    remarkWeightBCF s BoundedIsoRemarkPoint.infty = 1 := rfl

@[simp]
theorem remarkWeightBCF_pt (s : Finset ℕ) (b : Bool) (n : ℕ) :
    remarkWeightBCF s (.pt b n) = if n ∈ s then (if b then 1 / 2 else 2) else 1 := rfl

/-- Weighted involution `g_s` on `C₀(BoundedIsoRemarkPoint, ℝ)` for `s : Finset ℕ`. -/
noncomputable def remarkOp (s : Finset ℕ) : LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ) :=
  weightedBCFLatticeEquiv (remarkFlipHomeomorph s) (remarkWeightBCF s)
    ⟨1 / 2, by norm_num, fun u ↦ by
      cases u with
      | infty => norm_num
      | pt b n => simp only [remarkWeightBCF_pt]; split_ifs <;> norm_num⟩

@[simp]
theorem remarkOp_apply (s : Finset ℕ) (f : C₀(BoundedIsoRemarkPoint, ℝ))
    (u : BoundedIsoRemarkPoint) :
    remarkOp s f u = remarkWeightBCF s u * f (remarkFlipHomeomorph s u) := rfl

@[simp]
theorem remarkOp_empty : remarkOp ∅ = 1 := by
  ext f u; cases u <;> simp

theorem remarkOp_mul (s t : Finset ℕ) :
    remarkOp s * remarkOp t = remarkOp (symmDiff s t) := by
  ext f u
  cases u with
  | infty => simp
  | pt b n =>
    simp only [LatticeEquiv.mul_apply, remarkOp_apply, remarkWeightBCF_pt,
      remarkFlipHomeomorph_pt]
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> cases b <;>
      simp [hs, ht, Finset.mem_symmDiff]

/-- Generator `g_n` on `C₀(BoundedIsoRemarkPoint, ℝ)` acting at coordinate `n` with weights `2`
and `1 / 2`. -/
noncomputable def remarkGen (n : ℕ) : LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ) :=
  remarkOp {n}

@[simp]
theorem remarkGen_latticeWeight_infty (n : ℕ) :
    (remarkGen n).latticeWeight BoundedIsoRemarkPoint.infty = 1 := by
  simp [remarkGen, remarkOp]

@[simp]
theorem remarkGen_latticeWeight_false (n : ℕ) :
    (remarkGen n).latticeWeight (.pt false n) = 2 := by
  simp [remarkGen, remarkOp]

@[simp]
theorem remarkGen_latticeWeight_true (n : ℕ) :
    (remarkGen n).latticeWeight (.pt true n) = 1 / 2 := by
  simp [remarkGen, remarkOp]

/-- The group `G ≤ LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ)` generated by `{remarkGen n | n : ℕ}`.
-/
noncomputable def remarkGroup : Subgroup (LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ)) :=
  Subgroup.closure (Set.range remarkGen)

private lemma mem_remarkGroup_iff {T : LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ)} :
    T ∈ remarkGroup ↔ ∃ s : Finset ℕ, T = remarkOp s := by
  constructor
  · intro hT
    refine Subgroup.closure_induction (p := fun U _ ↦ ∃ s : Finset ℕ, U = remarkOp s)
      ?_ ⟨∅, remarkOp_empty.symm⟩ ?_ ?_ hT
    · rintro _ ⟨n, rfl⟩; exact ⟨{n}, rfl⟩
    · rintro _ _ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨symmDiff s t, remarkOp_mul s t⟩
    · rintro _ _ ⟨s, rfl⟩
      refine ⟨s, inv_eq_of_mul_eq_one_left ?_⟩
      rw [remarkOp_mul, symmDiff_self, Finset.bot_eq_empty, remarkOp_empty]
  · rintro ⟨s, rfl⟩
    induction s using Finset.induction with
    | empty => rw [remarkOp_empty]; exact Subgroup.one_mem _
    | insert a s ha ih =>
      have heq : symmDiff {a} s = insert a s := by
        ext k; by_cases hka : k = a <;> simp [Finset.mem_symmDiff, hka, ha]
      rw [← heq, ← remarkOp_mul]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, rfl⟩) ih

/-- `remarkGroup` is a bounded group of lattice isomorphisms (with bound `C = 2`). -/
theorem isBoundedLatticeEquivGroup_remarkGroup :
    IsBoundedLatticeEquivGroup remarkGroup := by
  have hnorm : ∀ (t : Finset ℕ) (x : C₀(BoundedIsoRemarkPoint, ℝ)), ‖remarkOp t x‖ ≤ 2 * ‖x‖ :=
    fun t x ↦ (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun u ↦ by
      rw [remarkOp_apply, Real.norm_eq_abs, abs_mul]
      have hw : |remarkWeightBCF t u| ≤ 2 := by
        cases u with
        | infty => norm_num
        | pt b n => simp only [remarkWeightBCF_pt]; split_ifs <;> norm_num
      exact mul_le_mul hw (ZeroAtInftyContinuousMap.norm_coe_le_norm x _) (abs_nonneg _)
        (by norm_num)
  refine ⟨2, by norm_num, fun g f ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_remarkGroup_iff.mp g.2
  refine ⟨?_, hs ▸ hnorm s f⟩
  obtain ⟨t, ht⟩ := mem_remarkGroup_iff.mp (g⁻¹).2
  have hid : remarkOp t (g.1 f) = f := by
    rw [← ht, Subgroup.coe_inv]; exact g.1.inv_apply_self f
  have hle := hnorm t (g.1 f)
  rw [hid] at hle
  exact (inv_mul_le_iff₀ (by norm_num)).mpr hle

/-- The weight family `{a_g | g ∈ remarkGroup}` fails to be locally equicontinuous at `∞`. -/
theorem not_isLocallyEquicontinuous_remarkGroup_weight :
    ¬ IsLocallyEquicontinuous
      (fun g : remarkGroup ↦ (g.1.latticeWeight : BoundedIsoRemarkPoint → ℝ)) := by
  intro heq
  obtain ⟨δ, hδ, hδ_bound⟩ := isLocallyEquicontinuous_iff_metric.mp heq
    Set.univ isCompact_univ (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  let g : remarkGroup := ⟨remarkGen n, Subgroup.subset_closure ⟨n, rfl⟩⟩
  have hdist : dist (BoundedIsoRemarkPoint.pt false n) BoundedIsoRemarkPoint.infty < δ := by
    rwa [BoundedIsoRemarkPoint.dist_pt_infty]
  have hpt := hδ_bound (.pt false n) (mem_univ _) .infty (mem_univ _) hdist g
  simp only [Real.dist_eq, g, remarkGen_latticeWeight_false, remarkGen_latticeWeight_infty] at hpt
  norm_num at hpt

/-- Witness of discontinuity of `m := groupWeightInf remarkGroup`: `m ∞ = 1`. -/
theorem groupWeightInf_remarkGroup_infty :
    groupWeightInf remarkGroup BoundedIsoRemarkPoint.infty = 1 := by
  have heq : (fun g : remarkGroup ↦ g.1.latticeWeight BoundedIsoRemarkPoint.infty) = fun _ ↦ 1 := by
    ext g; obtain ⟨s, hs⟩ := mem_remarkGroup_iff.mp g.2; simp [hs, remarkOp]
  rw [groupWeightInf_def, heq, ciInf_const]

/-- Witness of discontinuity of `m := groupWeightInf remarkGroup`: `m (true, n) = 1 / 2`. -/
theorem groupWeightInf_remarkGroup_true (n : ℕ) :
    groupWeightInf remarkGroup (.pt true n) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let g : remarkGroup := ⟨remarkGen n, Subgroup.subset_closure ⟨n, rfl⟩⟩
    have hle := ciInf_le (bddBelow_range_latticeWeight isBoundedLatticeEquivGroup_remarkGroup
      (.pt true n)) g
    change groupWeightInf remarkGroup (.pt true n) ≤ g.1.latticeWeight (.pt true n) at hle
    simpa only [g, remarkGen_latticeWeight_true] using hle
  · refine le_ciInf fun g ↦ ?_
    obtain ⟨s, hs⟩ := mem_remarkGroup_iff.mp g.2
    rw [hs, remarkOp, LatticeEquiv.latticeWeight_weightedBCFLatticeEquiv, remarkWeightBCF_pt]
    split_ifs <;> norm_num

/-- `m := groupWeightInf remarkGroup` is discontinuous at `∞`. -/
theorem not_continuous_groupWeightInf_remarkGroup :
    ¬ Continuous (groupWeightInf remarkGroup) := by
  intro hcont
  have htend : Tendsto (fun n : ℕ ↦ groupWeightInf remarkGroup (.pt true n))
      atTop (𝓝 (groupWeightInf remarkGroup .infty)) := by
    refine hcont.continuousAt.tendsto.comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨N, fun n hn ↦ by
      rw [BoundedIsoRemarkPoint.dist_pt_infty]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN⟩
  simp_rw [groupWeightInf_remarkGroup_true, groupWeightInf_remarkGroup_infty] at htend
  have h12 : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique htend tendsto_const_nhds
  norm_num at h12

/-- `(remarkGen n)_{n : ℕ}` diverges in SOT (tested on the constant `1` function). -/
theorem not_tendsto_sot_remarkGen :
    ¬ ∃ T : LatticeEquiv C₀(BoundedIsoRemarkPoint, ℝ), Tendsto remarkGen atTop (𝓝 T) := by
  rintro ⟨T, hT⟩
  let oneC0 : C₀(BoundedIsoRemarkPoint, ℝ) :=
    ⟨⟨fun _ ↦ 1, continuous_const⟩, by simp [cocompact_eq_bot]⟩
  have hone : ∀ u : BoundedIsoRemarkPoint, oneC0 u = 1 := fun _ ↦ rfl
  have hnorm : Tendsto (fun n : ℕ ↦ remarkGen n oneC0) atTop (𝓝 (T oneC0)) :=
    (LatticeEquiv.tendsto_sot_iff.mp hT) oneC0
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hnorm.cauchySeq (1 / 2) (by norm_num)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : (1 : ℝ) ≤ dist (remarkGen N oneC0) (remarkGen (N + 1) oneC0) := by
    rw [dist_eq_norm]
    let diff : C₀(BoundedIsoRemarkPoint, ℝ) := remarkGen N oneC0 - remarkGen (N + 1) oneC0
    have hpt : |diff (.pt false N)| = 1 := by
      have h1 : remarkGen N oneC0 (.pt false N) = 2 := by simp [remarkGen, remarkOp, hone]
      have h2 : remarkGen (N + 1) oneC0 (.pt false N) = 1 := by simp [remarkGen, remarkOp, hone]
      change |remarkGen N oneC0 (.pt false N) - remarkGen (N + 1) oneC0 (.pt false N)| = 1
      rw [h1, h2]; norm_num
    rw [← hpt]
    simpa only [Real.norm_eq_abs] using diff.norm_coe_le_norm (.pt false N)
  linarith

/-- `(compHomeomorphLatticeIsometry (remarkFlipHomeomorph {n}))_{n : ℕ}` converges in SOT to `1`
on `C₀(BoundedIsoRemarkPoint, ℝ)`. -/
theorem tendsto_sot_comp_remarkFlip :
    Tendsto (fun n : ℕ ↦ compHomeomorphLatticeIsometry (remarkFlipHomeomorph {n}))
      atTop (𝓝 (1 : LatticeIsometry C₀(BoundedIsoRemarkPoint, ℝ))) := by
  rw [LatticeIsometry.tendsto_sot_iff]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun u ↦ ?_)
    (half_lt_self hε)
  cases u with
  | infty =>
    change |f (remarkFlipHomeomorph {n} .infty) - f .infty| ≤ ε / 2
    rw [remarkFlipHomeomorph_infty, sub_self, abs_zero]
    exact (half_pos hε).le
  | pt b k =>
    by_cases hkn : k = n
    · subst hkn
      have hdist : dist (remarkFlipHomeomorph {k} (.pt b k)) (.pt b k) < δ := by
        have hne : BoundedIsoRemarkPoint.pt (!b) k ≠ .pt b k := by
          cases b <;> intro h <;> cases h
        have hd : dist (BoundedIsoRemarkPoint.pt (!b) k) (.pt b k) = (2 : ℝ)⁻¹ ^ k := by
          rw [BoundedIsoRemarkPoint.dist_eq]; simp [BoundedIsoRemarkPoint.distFn, hne]
        simpa only [remarkFlipHomeomorph_pt, Finset.mem_singleton, ↓reduceIte, hd] using
          (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN
      simpa only [sub_apply, compHomeomorphLatticeIsometry_apply, LatticeIsometry.one_apply,
        Real.norm_eq_abs, ← Real.dist_eq] using (huc hdist).le
    · have hnot : k ∉ ({n} : Finset ℕ) := Finset.notMem_singleton.mpr hkn
      change |f (remarkFlipHomeomorph {n} (.pt b k)) - f (.pt b k)| ≤ ε / 2
      simp only [remarkFlipHomeomorph_pt, hnot, ↓reduceIte, sub_self, abs_zero]
      exact (half_pos hε).le

end RemarkExample

/-! ### 4. Isometric conjugation and displayability -/

section HandleGroups

/-- Multiplication operator `f ↦ (t ↦ w t * f t)` bundled in `LatticeEquiv C₀(X, ℝ)`. -/
noncomputable def mulWeightLatticeEquiv {X : Type*} [TopologicalSpace X] (w : X →ᵇ ℝ)
    (hw : ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ w t) : LatticeEquiv C₀(X, ℝ) :=
  weightedBCFLatticeEquiv (Homeomorph.refl X) w hw

@[simp, grind =]
theorem mulWeightLatticeEquiv_apply {X : Type*} [TopologicalSpace X] (w : X →ᵇ ℝ)
    (hw : ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ w t) (f : C₀(X, ℝ)) (t : X) :
    mulWeightLatticeEquiv w hw f t = w t * f t := rfl

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

@[simp, grind =]
theorem mulWeightLatticeEquiv_latticeHomeomorph (w : X →ᵇ ℝ)
    (hw : ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ w t) :
    (mulWeightLatticeEquiv w hw).latticeHomeomorph = Homeomorph.refl X :=
  LatticeEquiv.latticeHomeomorph_weightedBCFLatticeEquiv _ _ _

@[simp, grind =]
theorem mulWeightLatticeEquiv_latticeWeight (w : X →ᵇ ℝ)
    (hw : ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ w t) :
    (mulWeightLatticeEquiv w hw).latticeWeight = w :=
  LatticeEquiv.latticeWeight_weightedBCFLatticeEquiv _ _ _

/-- Uniform positive lower bound `1 ≤ groupWeightBCF G hG ha_eq t`. -/
theorem groupWeightBCF_lower_bound (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ groupWeightBCF G hG ha_eq t :=
  ⟨1, zero_lt_one, fun t ↦ (groupWeightSup_bounds hG.choose_spec.1 hG.choose_spec.2 t).1⟩

/-- Uniform positive lower bound `C⁻¹ ≤ groupWeightInvBCF G hG ha_eq t`. -/
theorem groupWeightInvBCF_lower_bound (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ groupWeightInvBCF G hG ha_eq t :=
  ⟨hG.choose⁻¹, inv_pos.mpr hG.choose_spec.1,
    fun t ↦ (groupWeightInf_bounds hG.choose_spec.1 hG.choose_spec.2 t).1⟩

private lemma mulWeight_inv_eq (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    (mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq)
      (groupWeightBCF_lower_bound G hG ha_eq))⁻¹ =
      mulWeightLatticeEquiv (groupWeightInvBCF G hG ha_eq)
        (groupWeightInvBCF_lower_bound G hG ha_eq) := by
  refine inv_eq_of_mul_eq_one_right (LatticeEquiv.ext fun f ↦ ZeroAtInftyContinuousMap.ext
    fun t ↦ ?_)
  change groupWeightSup G t * (groupWeightInf G t * f t) = f t
  rw [groupWeightSup_def, ← mul_assoc, inv_mul_cancel₀ (groupWeightInf_pos hG t).ne', one_mul]

/-- Conjugation topological group isomorphism `Φ T = M_{m_G} * T * M_{m_G⁻¹}` on
`LatticeEquiv C₀(X, ℝ)` under the strong operator topology. -/
noncomputable def conjGroupWeightEquiv (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    LatticeEquiv C₀(X, ℝ) ≃ₜ* LatticeEquiv C₀(X, ℝ) :=
  let M : LatticeEquiv C₀(X, ℝ) :=
    mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq) (groupWeightBCF_lower_bound G hG ha_eq)
  { toFun := fun T ↦ M * T * M⁻¹
    invFun := fun T ↦ M⁻¹ * T * M
    left_inv := fun T ↦ by simp [mul_assoc]
    right_inv := fun T ↦ by simp [mul_assoc]
    map_mul' := fun S T ↦ by simp [mul_assoc]
    continuous_toFun := by
      rw [LatticeEquiv.continuous_iff_forall_continuous_eval]; intro f
      exact M.toContinuousLinearEquiv.continuous.comp
        ((continuous_eval_const (F := LatticeEquiv C₀(X, ℝ)) (M⁻¹ f)))
    continuous_invFun := by
      rw [LatticeEquiv.continuous_iff_forall_continuous_eval]; intro f
      exact M⁻¹.toContinuousLinearEquiv.continuous.comp
        ((continuous_eval_const (F := LatticeEquiv C₀(X, ℝ)) (M f))) }

@[simp, grind =]
theorem conjGroupWeightEquiv_apply (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (T : LatticeEquiv C₀(X, ℝ)) (f : C₀(X, ℝ)) (t : X) :
    conjGroupWeightEquiv G hG ha_eq T f t =
      groupWeightSup G t * T (mulWeightLatticeEquiv (groupWeightInvBCF G hG ha_eq)
        (groupWeightInvBCF_lower_bound G hG ha_eq) f) t := by
  simp [conjGroupWeightEquiv, mulWeight_inv_eq]

@[simp, grind =]
theorem conjGroupWeightEquiv_latticeHomeomorph (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (T : LatticeEquiv C₀(X, ℝ)) :
    (conjGroupWeightEquiv G hG ha_eq T).latticeHomeomorph = T.latticeHomeomorph := by
  change (mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq) _ * T *
    (mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq) _)⁻¹).latticeHomeomorph = _
  ext x
  simp [LatticeEquiv.latticeHomeomorph_mul, LatticeEquiv.latticeHomeomorph_inv]

/-- `conjGroupWeightEquiv` sends every `g ∈ G` into an isometry of `(C₀(X, ℝ), ‖·‖_∞)`. -/
theorem conjGroupWeightEquiv_norm_map (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (g : G) (f : C₀(X, ℝ)) :
    ‖conjGroupWeightEquiv G hG ha_eq g.1 f‖ = ‖f‖ := by
  let M : LatticeEquiv C₀(X, ℝ) :=
    mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq) (groupWeightBCF_lower_bound G hG ha_eq)
  let N := groupSupSeminorm G hG
  have hN_mul : ∀ x : C₀(X, ℝ), N x = ‖M x‖ := fun x ↦ by
    rw [groupSupSeminorm_eq_norm_mulZeroAtInfty G hG ha_eq x]; rfl
  calc ‖conjGroupWeightEquiv G hG ha_eq g.1 f‖
      = ‖M (g.1 (M⁻¹ f))‖ := rfl
    _ = N (g.1 (M⁻¹ f)) := (hN_mul (g.1 (M⁻¹ f))).symm
    _ = N (M⁻¹ f) := groupSupSeminorm_map_of_mem hG g (M⁻¹ f)
    _ = ‖M (M⁻¹ f)‖ := hN_mul (M⁻¹ f)
    _ = ‖f‖ := by rw [M.apply_inv_self]

/-- Continuous group homomorphism `Φ : G →ₜ* LatticeIsometry C₀(X, ℝ)` induced by conjugation with
`groupWeightBCF`. -/
noncomputable def conjGroupWeightToIsometry (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    G →ₜ* LatticeIsometry C₀(X, ℝ) where
  toFun g :=
    let U := conjGroupWeightEquiv G hG ha_eq g.1
    { toLinearIsometryEquiv :=
        { toLinearEquiv := U.toContinuousLinearEquiv.toLinearEquiv
          norm_map' := conjGroupWeightEquiv_norm_map G hG ha_eq g }
      map_sup' := U.map_sup }
  map_one' := LatticeIsometry.ext fun f ↦ by
    change conjGroupWeightEquiv G hG ha_eq 1 f = f; simp
  map_mul' g₁ g₂ := LatticeIsometry.ext fun f ↦ by
    change conjGroupWeightEquiv G hG ha_eq (g₁ * g₂).1 f =
      conjGroupWeightEquiv G hG ha_eq g₁.1 (conjGroupWeightEquiv G hG ha_eq g₂.1 f)
    simp
  continuous_toFun := by
    rw [LatticeIsometry.isEmbedding_toLatticeEquiv.continuous_iff]
    exact (conjGroupWeightEquiv G hG ha_eq).continuous.comp continuous_subtype_val

@[simp, grind =]
theorem toLatticeEquiv_conjGroupWeightToIsometry (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) (g : G) :
    (conjGroupWeightToIsometry G hG ha_eq g).toLatticeEquiv =
      conjGroupWeightEquiv G hG ha_eq g.1 :=
  LatticeEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem latticeHomeomorph_conjGroupWeightToIsometry (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) (g : G) :
    (conjGroupWeightToIsometry G hG ha_eq g).latticeHomeomorph = g.1.latticeHomeomorph := by
  change (conjGroupWeightToIsometry G hG ha_eq g).toLatticeEquiv.latticeHomeomorph = _
  rw [toLatticeEquiv_conjGroupWeightToIsometry, conjGroupWeightEquiv_latticeHomeomorph]

/-- `conjGroupWeightEquiv` is operator-norm continuous (in fact bi-Lipschitz with constant
`‖M_{m_G}‖`). -/
theorem opNorm_conjGroupWeightEquiv_sub_le (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (S T : LatticeEquiv C₀(X, ℝ)) :
    ‖((conjGroupWeightEquiv G hG ha_eq S).toContinuousLinearEquiv :
          C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) -
        ((conjGroupWeightEquiv G hG ha_eq T).toContinuousLinearEquiv :
          C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤
      hG.choose *
        ‖(S.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) -
          (T.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ := by
  let L :=
    (S.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) -
      (T.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))
  have hC := hG.choose_spec.1
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg L)) fun f ↦ ?_
  refine (ZeroAtInftyContinuousMap.norm_le
    (mul_nonneg (mul_nonneg hC.le (norm_nonneg L)) (norm_nonneg f))).mpr fun t ↦ ?_
  let f₀ : C₀(X, ℝ) := mulWeightLatticeEquiv (groupWeightInvBCF G hG ha_eq)
    (groupWeightInvBCF_lower_bound G hG ha_eq) f
  have hf₀_norm : ‖f₀‖ ≤ ‖f‖ := (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun s ↦ by
    rw [mulWeightLatticeEquiv_apply, groupWeightInvBCF_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (groupWeightInf_pos hG s)]
    exact (mul_le_mul (groupWeightInf_bounds hC hG.choose_spec.2 s).2
      (ZeroAtInftyContinuousMap.norm_coe_le_norm f s) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  change |conjGroupWeightEquiv G hG ha_eq S f t - conjGroupWeightEquiv G hG ha_eq T f t| ≤ _
  rw [conjGroupWeightEquiv_apply, conjGroupWeightEquiv_apply, ← mul_sub, abs_mul,
    abs_of_pos (groupWeightSup_pos hG t)]
  have hsup_le : groupWeightSup G t ≤ hG.choose :=
    (groupWeightSup_bounds hC hG.choose_spec.2 t).2
  have hpt : |S f₀ t - T f₀ t| ≤ ‖L‖ * ‖f‖ := by
    change |(L f₀) t| ≤ ‖L‖ * ‖f‖
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (L f₀) t).trans
      ((L.le_opNorm f₀).trans (mul_le_mul_of_nonneg_left hf₀_norm (norm_nonneg L)))
  calc groupWeightSup G t * |S f₀ t - T f₀ t| ≤ hG.choose * (‖L‖ * ‖f‖) :=
        mul_le_mul hsup_le hpt (abs_nonneg _) hC.le
    _ = hG.choose * ‖L‖ * ‖f‖ := (mul_assoc _ _ _).symm

/-- Operator-norm continuous linear equivalence `T ↦ M_{m_G} ∘L T ∘L M_{m_G⁻¹}` on
`C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)` implementing conjugation by `groupWeightBCF`. -/
noncomputable def conjGroupWeightCLMEquiv (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    (C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) ≃L[ℝ] (C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) :=
  let M : C₀(X, ℝ) ≃L[ℝ] C₀(X, ℝ) :=
    (mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq)
      (groupWeightBCF_lower_bound G hG ha_eq)).toContinuousLinearEquiv
  M.arrowCongr M

@[simp]
theorem conjGroupWeightCLMEquiv_apply (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (L : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) (f : C₀(X, ℝ)) :
    conjGroupWeightCLMEquiv G hG ha_eq L f =
      (mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq)
        (groupWeightBCF_lower_bound G hG ha_eq))
        (L ((mulWeightLatticeEquiv (groupWeightBCF G hG ha_eq)
          (groupWeightBCF_lower_bound G hG ha_eq))⁻¹ f)) := rfl

@[simp]
theorem conjGroupWeightCLMEquiv_toContinuousLinearEquiv (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (T : LatticeEquiv C₀(X, ℝ)) :
    conjGroupWeightCLMEquiv G hG ha_eq (T.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) =
      ((conjGroupWeightEquiv G hG ha_eq T).toContinuousLinearEquiv :
        C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) := by
  ext f t; rfl

/-- Any bounded group `G ≤ LatticeEquiv C₀(X, ℝ)` with locally equicontinuous weights `{a_g}`
admits a topological group embedding `Φ : G →ₜ* LatticeIsometry C₀(X, ℝ)` under SOT, induced by an
operator-norm and SOT bicontinuous conjugation on `C₀(X, ℝ)` that preserves underlying
homeomorphisms (`φ_{Φ g} = φ_g`) and satisfies the operator-norm Lipschitz bound
`‖Φ g - Φ h‖ ≤ C * ‖g - h‖`. -/
theorem exists_hom_latticeEquiv_to_latticeIsometry (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    ∃ (Φ : G →ₜ* LatticeIsometry C₀(X, ℝ)) (C : ℝ),
      0 < C ∧
      Topology.IsEmbedding Φ ∧
      (∀ g h : G,
        ‖((Φ g).toLatticeEquiv.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) -
            ((Φ h).toLatticeEquiv.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤
          C * ‖(g.1.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ)) -
            (h.1.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖) ∧
      (∀ g : G, (Φ g).latticeHomeomorph = g.1.latticeHomeomorph) := by
  let Φ := conjGroupWeightToIsometry G hG ha_eq
  have hemb_Φ : Topology.IsEmbedding Φ := by
    have hcomp : LatticeIsometry.toLatticeEquiv ∘ Φ =
        conjGroupWeightEquiv G hG ha_eq ∘ Subtype.val := by
      ext g f; rfl
    exact LatticeIsometry.isEmbedding_toLatticeEquiv.of_comp_iff.mp
      (hcomp ▸ (conjGroupWeightEquiv G hG ha_eq).toHomeomorph.isEmbedding.comp
        Topology.IsEmbedding.subtypeVal)
  refine ⟨Φ, hG.choose, hG.choose_spec.1, hemb_Φ, fun g h ↦ ?_,
    latticeHomeomorph_conjGroupWeightToIsometry G hG ha_eq⟩
  dsimp only [Φ]
  rw [toLatticeEquiv_conjGroupWeightToIsometry, toLatticeEquiv_conjGroupWeightToIsometry]
  exact opNorm_conjGroupWeightEquiv_sub_le G hG ha_eq g.1 h.1

private lemma isClosed_range_conjGroupWeightToIsometry (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeEquiv C₀(X, ℝ)))) :
    IsClosed ((conjGroupWeightToIsometry G hG ha_eq).toMonoidHom.range :
      Set (LatticeIsometry C₀(X, ℝ))) := by
  let Ψ := conjGroupWeightEquiv G hG ha_eq
  let Φ := conjGroupWeightToIsometry G hG ha_eq
  have himg_closed : IsClosed (Ψ '' (G : Set (LatticeEquiv C₀(X, ℝ)))) :=
    Ψ.toHomeomorph.isClosedMap _ hG_closed
  have hpre : LatticeIsometry.toLatticeEquiv ⁻¹' (Ψ '' (G : Set (LatticeEquiv C₀(X, ℝ)))) =
      (Φ.toMonoidHom.range : Set (LatticeIsometry C₀(X, ℝ))) := by
    ext S
    simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range]
    constructor
    · rintro ⟨T, hTG, hΨ⟩
      refine ⟨⟨T, hTG⟩, LatticeIsometry.toLatticeEquiv_injective ?_⟩
      change (Φ ⟨T, hTG⟩).toLatticeEquiv = S.toLatticeEquiv
      rw [toLatticeEquiv_conjGroupWeightToIsometry, hΨ]
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, g.2, toLatticeEquiv_conjGroupWeightToIsometry G hG ha_eq g⟩
  rw [← hpre]
  exact himg_closed.preimage LatticeIsometry.isEmbedding_toLatticeEquiv.continuous

private lemma isNowhereDense_conjGroupWeightRange (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) (x : X) :
    IsNowhereDense (Set.range fun g' : (conjGroupWeightToIsometry G hG ha_eq).toMonoidHom.range ↦
      g'.1.latticeHomeomorph x) := by
  let Φ := conjGroupWeightToIsometry G hG ha_eq
  have heq : (Set.range fun g' : Φ.toMonoidHom.range ↦ g'.1.latticeHomeomorph x) =
      Set.range fun g : G ↦ g.1.latticeHomeomorph x := by
    ext y; simp only [Set.mem_range]; constructor
    · rintro ⟨g', rfl⟩
      obtain ⟨g, hg⟩ := g'.2
      refine ⟨g, ?_⟩
      have h0 : g'.1 = Φ g := hg.symm
      rw [h0, latticeHomeomorph_conjGroupWeightToIsometry]
    · rintro ⟨g, rfl⟩
      refine ⟨⟨Φ g, g, rfl⟩, ?_⟩
      change (Φ g).latticeHomeomorph x = g.1.latticeHomeomorph x
      rw [latticeHomeomorph_conjGroupWeightToIsometry]
  rw [heq]; exact hnd x

private lemma isLocallyEquicontinuous_conjGroupWeightRange (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (hφ_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeHomeomorph : X → X))) :
    IsLocallyEquicontinuous
      (fun g' : (conjGroupWeightToIsometry G hG ha_eq).toMonoidHom.range ↦
        (g'.1.latticeHomeomorph : X → X)) := by
  let Φ := conjGroupWeightToIsometry G hG ha_eq
  rw [isLocallyEquicontinuous_iff_metric]
  intro K hK ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := isLocallyEquicontinuous_iff_metric.mp hφ_eq K hK ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy g' ↦ ?_⟩
  obtain ⟨g, hg⟩ := g'.2
  have h1 : g'.1.latticeHomeomorph = g.1.latticeHomeomorph := by
    have h0 : g'.1 = Φ g := hg.symm
    rw [h0, latticeHomeomorph_conjGroupWeightToIsometry]
  rw [h1]; exact hδ_bound x hx y hy hxy g

private noncomputable def continuousMulEquivConjRange (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG : IsBoundedLatticeEquivGroup G)
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ))) :
    G ≃ₜ* (conjGroupWeightToIsometry G hG ha_eq).toMonoidHom.range :=
  let Φ := conjGroupWeightToIsometry G hG ha_eq
  have hemb_Φ : Topology.IsEmbedding Φ := by
    have hcomp : LatticeIsometry.toLatticeEquiv ∘ Φ =
        conjGroupWeightEquiv G hG ha_eq ∘ Subtype.val := by ext g f; rfl
    exact LatticeIsometry.isEmbedding_toLatticeEquiv.of_comp_iff.mp
      (hcomp ▸ (conjGroupWeightEquiv G hG ha_eq).toHomeomorph.isEmbedding.comp
        Topology.IsEmbedding.subtypeVal)
  let e : G ≃ Φ.toMonoidHom.range := Equiv.ofBijective Φ.toMonoidHom.rangeRestrict
    ⟨fun _ _ h ↦ hemb_Φ.injective (congrArg Subtype.val h), Φ.toMonoidHom.rangeRestrict_surjective⟩
  have hind : Topology.IsInducing e :=
    Topology.IsInducing.of_comp (hemb_Φ.continuous.subtype_mk _) continuous_subtype_val
      hemb_Φ.isInducing
  { e.toHomeomorphOfIsInducing hind with map_mul' := Φ.toMonoidHom.rangeRestrict.map_mul' }

/-- If `X` is a locally compact Polish metric space and `G ≤ LatticeEquiv C₀(X, ℝ)` is bounded,
relatively SOT-closed, has locally equicontinuous weights `{a_g}` and homeomorphisms `{φ_g}`, and
has nowhere-dense orbits in `X`, then `G` is displayable on `C₀(X, ℝ)`. -/
theorem isDisplayableOn_of_isBounded_isLocallyEquicontinuous [PolishSpace X]
    (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG_bdd : IsBoundedLatticeEquivGroup G)
    (hG_closed : IsClosed (G : Set (LatticeEquiv C₀(X, ℝ))))
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (hφ_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeHomeomorph : X → X)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) :
    IsDisplayableOn G C₀(X, ℝ) :=
  (isDisplayableOn_of_isClosed_isLocallyEquicontinuous
    (conjGroupWeightToIsometry G hG_bdd ha_eq).toMonoidHom.range
    (isClosed_range_conjGroupWeightToIsometry G hG_bdd ha_eq hG_closed)
    (isNowhereDense_conjGroupWeightRange G hG_bdd ha_eq hnd)
    (isLocallyEquicontinuous_conjGroupWeightRange G hG_bdd ha_eq hφ_eq)).of_continuousMulEquiv
    (continuousMulEquivConjRange G hG_bdd ha_eq)

/-- Existential complete-metric criterion for displayability of a bounded relatively SOT-closed
subgroup `G ≤ LatticeEquiv C₀(Y, ℝ)` on a locally compact Polish space `Y`. -/
theorem isDisplayableOn_of_isBounded_isLocallyEquicontinuous_exists_metric
    {Y : Type*} [t : TopologicalSpace Y] [LocallyCompactSpace Y] [PolishSpace Y]
    (G : Subgroup (LatticeEquiv C₀(Y, ℝ)))
    (hG_bdd : IsBoundedLatticeEquivGroup G)
    (hG_closed : IsClosed (G : Set (LatticeEquiv C₀(Y, ℝ))))
    (hnd : ∀ y : Y, IsNowhereDense (Set.range fun g : G ↦
      (@LatticeEquiv.latticeHomeomorph Y t _
        (by let := TopologicalSpace.upgradeIsCompletelyMetrizable Y; infer_instance) g.1) y))
    (heq : ∃ (m : MetricSpace Y) (_ : m.toUniformSpace.toTopologicalSpace = t),
      @CompleteSpace Y m.toUniformSpace ∧
        IsLocallyEquicontinuous (fun g : G ↦
          ((@LatticeEquiv.latticeWeight Y t _
            (by let := TopologicalSpace.upgradeIsCompletelyMetrizable Y; infer_instance) g.1 :
            Y →ᵇ ℝ) : Y → ℝ)) ∧
        @IsLocallyEquicontinuous G Y Y t m.toUniformSpace (fun g : G ↦
          ((@LatticeEquiv.latticeHomeomorph Y t _
            (by let := TopologicalSpace.upgradeIsCompletelyMetrizable Y; infer_instance) g.1 :
            Y ≃ₜ Y) : Y → Y))) :
    IsDisplayableOn G C₀(Y, ℝ) := by
  rcases heq with ⟨m, hm, _, ha_eq, hφ_eq⟩
  subst hm
  let := m
  exact isDisplayableOn_of_isBounded_isLocallyEquicontinuous G hG_bdd hG_closed ha_eq hφ_eq hnd

/-- Direct unconjugated renorming realization for bounded groups: there exists an equivalent
lattice norm `N₀` on `C₀(X, ℝ)` whose group of lattice isometries in `LatticeEquiv C₀(X, ℝ)` is
literally `G` itself (`G = {T | ∀ f, N₀ (T f) = N₀ f}`). -/
theorem exists_renorming_eq_latticeEquiv_range_of_bounded [PolishSpace X]
    (G : Subgroup (LatticeEquiv C₀(X, ℝ)))
    (hG_bdd : IsBoundedLatticeEquivGroup G)
    (hG_closed : IsClosed (G : Set (LatticeEquiv C₀(X, ℝ))))
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeWeight : X → ℝ)))
    (hφ_eq : IsLocallyEquicontinuous (fun g : G ↦ (g.1.latticeHomeomorph : X → X)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) :
    ∃ N₀ : Seminorm ℝ C₀(X, ℝ), IsLatticeEquivNorm N₀ ∧
      (G : Set (LatticeEquiv C₀(X, ℝ))) = {T : LatticeEquiv C₀(X, ℝ) | ∀ f, N₀ (T f) = N₀ f} := by
  let Φ := conjGroupWeightToIsometry G hG_bdd ha_eq
  let G' : Subgroup (LatticeIsometry C₀(X, ℝ)) := Φ.toMonoidHom.range
  obtain ⟨N, hN, -, hrange⟩ :=
    exists_renorming_eq_latticeEquiv_range G'
      (isClosed_range_conjGroupWeightToIsometry G hG_bdd ha_eq hG_closed)
      (isNowhereDense_conjGroupWeightRange G hG_bdd ha_eq hnd)
      (isLocallyEquicontinuous_conjGroupWeightRange G hG_bdd ha_eq hφ_eq)
      (by norm_num : (1 : ℝ) < 2)
  let M : LatticeEquiv C₀(X, ℝ) :=
    mulWeightLatticeEquiv (groupWeightBCF G hG_bdd ha_eq)
      (groupWeightBCF_lower_bound G hG_bdd ha_eq)
  let N₀ : Seminorm ℝ C₀(X, ℝ) := N.comp M.toContinuousLinearEquiv.toLinearMap
  have hN₀ : IsLatticeEquivNorm N₀ := by
    refine ⟨fun u v huv ↦ hN.1 (M u) (M v) ?_, ?_⟩
    · rw [← M.map_abs, ← M.map_abs]; exact M.toOrderIso.monotone huv
    · obtain ⟨c, C, hc, hbounds⟩ := hN.2
      have hM_low : ∀ f : C₀(X, ℝ), ‖f‖ ≤ ‖M f‖ := fun f ↦
        (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun t ↦ by
          have ht : 1 ≤ groupWeightSup G t :=
            (groupWeightSup_bounds hG_bdd.choose_spec.1 hG_bdd.choose_spec.2 t).1
          have hpt : |f t| ≤ |M f t| := by
            change |f t| ≤ |groupWeightSup G t * f t|
            rw [abs_mul, abs_of_pos (groupWeightSup_pos hG_bdd t)]
            calc |f t| = 1 * |f t| := (one_mul _).symm
              _ ≤ groupWeightSup G t * |f t| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
          simpa only [Real.norm_eq_abs] using hpt.trans ((M f).norm_coe_le_norm t)
      have hM_up : ∀ f : C₀(X, ℝ), ‖M f‖ ≤ hG_bdd.choose * ‖f‖ := fun f ↦
        (ZeroAtInftyContinuousMap.norm_le
          (mul_nonneg hG_bdd.choose_spec.1.le (norm_nonneg f))).mpr fun t ↦ by
            change |groupWeightSup G t * f t| ≤ hG_bdd.choose * ‖f‖
            rw [abs_mul, abs_of_pos (groupWeightSup_pos hG_bdd t)]
            exact mul_le_mul (groupWeightSup_bounds hG_bdd.choose_spec.1 hG_bdd.choose_spec.2 t).2
              (f.norm_coe_le_norm t) (abs_nonneg _) hG_bdd.choose_spec.1.le
      let C' : ℝ := max C 1
      have hC'_nonneg : 0 ≤ C' := zero_le_one.trans (le_max_right C 1)
      refine ⟨c, C' * hG_bdd.choose, hc, fun f ↦ ⟨?_, ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_left (hM_low f) hc.le).trans (hbounds (M f)).1
      · calc N₀ f ≤ C * ‖M f‖ := (hbounds (M f)).2
          _ ≤ C' * ‖M f‖ := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)
          _ ≤ C' * (hG_bdd.choose * ‖f‖) := mul_le_mul_of_nonneg_left (hM_up f) hC'_nonneg
          _ = (C' * hG_bdd.choose) * ‖f‖ := (mul_assoc _ _ _).symm
  refine ⟨N₀, hN₀, Set.ext fun T ↦ ?_⟩
  let Ψ := conjGroupWeightEquiv G hG_bdd ha_eq
  have hpres : (∀ f : C₀(X, ℝ), N₀ (T f) = N₀ f) ↔ ∀ y : C₀(X, ℝ), N (Ψ T y) = N y := by
    constructor
    · intro h y
      have hy : N (M (T (M⁻¹ y))) = N (M (M⁻¹ y)) := h (M⁻¹ y)
      rwa [M.apply_inv_self] at hy
    · intro h f
      have hf : N (M (T (M⁻¹ (M f)))) = N (M f) := h (M f)
      rwa [M.inv_apply_self] at hf
  have hΨ_mem : Ψ T ∈ Set.range (fun g' : G' ↦ g'.1.toLatticeEquiv) ↔
      ∀ y : C₀(X, ℝ), N (Ψ T y) = N y := by
    rw [hrange]; rfl
  change T ∈ (G : Set (LatticeEquiv C₀(X, ℝ))) ↔ ∀ f : C₀(X, ℝ), N₀ (T f) = N₀ f
  rw [hpres, ← hΨ_mem]
  constructor
  · intro hTG
    exact ⟨⟨Φ ⟨T, hTG⟩, ⟨T, hTG⟩, rfl⟩, toLatticeEquiv_conjGroupWeightToIsometry G hG_bdd ha_eq _⟩
  · rintro ⟨g', hg'⟩
    obtain ⟨g, hg⟩ := g'.2
    have hΨ_eq : Ψ g.1 = Ψ T := by
      rw [← toLatticeEquiv_conjGroupWeightToIsometry G hG_bdd ha_eq g]
      have hg1 : (Φ g).toLatticeEquiv = g'.1.toLatticeEquiv := congrArg _ hg
      exact hg1.trans hg'
    exact Ψ.injective hΨ_eq ▸ g.2

end HandleGroups

end Papers.arxiv_2405_11148

end
