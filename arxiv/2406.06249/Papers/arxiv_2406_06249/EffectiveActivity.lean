module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v2, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2406_06249.HierarchicalMetric
public import Papers.arxiv_2406_06249.PartitionFunction

/-!
# Effective Activities, Top-Down Probabilities, and Infinite-Product Factorizations

Effective activities $\widehat z(B)$, multiplicative partition-function recurrences, the
top-down inclusion probability map $\widehat\rho_z : \mathrm{HierCube}\,d \to [0, 1]$, ancestor
ray summability equivalences, truncation convergence, and infinite-product representations of
finite and infinite partition functions on hierarchical dyadic cubes.

## Main declarations

* `Papers.arxiv_2406_06249.effActivity`,
  `Papers.arxiv_2406_06249.partitionFn_eq_one_add_effActivity_mul`,
  `Papers.arxiv_2406_06249.topDownProb`,
  `Papers.arxiv_2406_06249.coe_toNNReal_topDownProb_eq_div_partitionFn`: effective activity,
  multiplicative recurrence, and top-down probability map $\widehat\rho_z$.
* `Papers.arxiv_2406_06249.IsHomogeneous.effActivity`,
  `Papers.arxiv_2406_06249.summable_blocksAbove_effActivity_iff_cube`,
  `Papers.arxiv_2406_06249.summable_blocksAbove_effActivity_of_partitionFn_eq_top`,
  `Papers.arxiv_2406_06249.summable_blocksAbove_topDownProb_iff_effActivity`,
  `Papers.arxiv_2406_06249.summable_blocksAbove_effActivity_iff_of_isHomogeneous`: homogeneity
  invariance and ancestor-ray summability equivalences.
* `Papers.arxiv_2406_06249.effActivity_restrict_eq_indicator`,
  `Papers.arxiv_2406_06249.tendsto_effActivity_trunc`,
  `Papers.arxiv_2406_06249.tendsto_topDownProb_trunc`,
  `Papers.arxiv_2406_06249.tendsto_restrictTrunc_topDownProb`: restrictions and truncations.
* `Papers.arxiv_2406_06249.finitePFBlocks`, `Papers.arxiv_2406_06249.maxFinitePFBlocks`,
  `Papers.arxiv_2406_06249.partitionFn_trunc_eq_tprod`,
  `Papers.arxiv_2406_06249.partitionFn_eq_tprod_of_lt_top`,
  `Papers.arxiv_2406_06249.partitionFn_eq_tprod_iff_of_eq_top`: infinite-product factorizations.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Sections 2.2 (`eq:zhat`, `thm:existence-hom` and
`thm:existence` summability conditions and remarks), 3.1 (`eq:pfr`, `eq:rhohat2`,
`lem:finite-pf`, `eq:xifi`, `lem:infinite-pf`), and 3.2 (`lem:convergence-void-weak` truncation
limits for $\widehat\rho_{z_\Lambda^{(n)}}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter Set
open scoped ENNReal NNReal Topology

section EffectiveActivityAndTopDownProb

variable {d : ℕ} [NeZero d]

private lemma one_le_prod_children_partitionFn (z : HierCube d → ℝ≥0) (B : HierCube d) :
    1 ≤ ∏ C ∈ B.children, partitionFn z C :=
  Finset.one_le_prod fun C _ ↦ one_le_partitionFn z C

private lemma prod_children_partitionFn_ne_zero (z : HierCube d → ℝ≥0) (B : HierCube d) :
    ∏ C ∈ B.children, partitionFn z C ≠ 0 :=
  (zero_lt_one.trans_le (one_le_prod_children_partitionFn z B)).ne'

/-- Effective activity `effActivity z B = z B / ∏_{C ∈ B.children} Ξ_C(z)` in `ℝ≥0`. -/
noncomputable def effActivity (z : HierCube d → ℝ≥0) (B : HierCube d) : ℝ≥0 :=
  ((z B : ℝ≥0∞) / ∏ C ∈ B.children, partitionFn z C).toNNReal

theorem effActivity_def (z : HierCube d → ℝ≥0) (B : HierCube d) :
    effActivity z B = ((z B : ℝ≥0∞) / ∏ C ∈ B.children, partitionFn z C).toNNReal := by
  rw [effActivity]

/-- Coercion of `effActivity z B` to `ℝ≥0∞` equals the exact quotient by child `partitionFn`s. -/
@[simp] theorem coe_effActivity (z : HierCube d → ℝ≥0) (B : HierCube d) :
    (effActivity z B : ℝ≥0∞) = (z B : ℝ≥0∞) / ∏ C ∈ B.children, partitionFn z C :=
  effActivity_def z B ▸ ENNReal.coe_toNNReal
    (ENNReal.div_ne_top ENNReal.coe_ne_top (prod_children_partitionFn_ne_zero z B))

/-- The effective activity never exceeds the bare activity: `effActivity z B ≤ z B`. -/
theorem effActivity_le (z : HierCube d → ℝ≥0) (B : HierCube d) : effActivity z B ≤ z B :=
  ENNReal.coe_le_coe.1 <| coe_effActivity z B ▸
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (one_le_prod_children_partitionFn z B))

/-- If the bare activity vanishes at `B`, so does the effective activity. -/
theorem effActivity_eq_zero_of_z_eq_zero {z : HierCube d → ℝ≥0} {B : HierCube d} (hz : z B = 0) :
    effActivity z B = 0 := by simp [← ENNReal.coe_eq_zero, hz]

/-- If any child `C ∈ B.children` has infinite partition function, `effActivity z B = 0`. -/
theorem effActivity_eq_zero_of_child_partitionFn_eq_top {z : HierCube d → ℝ≥0} {B C : HierCube d}
    (hC : C ∈ B.children) (htop : partitionFn z C = ⊤) : effActivity z B = 0 := by
  classical
  have hprod_top : ∏ C' ∈ B.children, partitionFn z C' = ⊤ := by
    rw [← Finset.insert_erase hC, Finset.prod_insert (Finset.notMem_erase C B.children), htop]
    exact ENNReal.top_mul
      (zero_lt_one.trans_le (Finset.one_le_prod fun C' _ ↦ one_le_partitionFn z C')).ne'
  rw [← ENNReal.coe_eq_zero, coe_effActivity, hprod_top, ENNReal.div_top]

/-- If `B` itself has infinite partition function, `effActivity z B = 0`. -/
theorem effActivity_eq_zero_of_partitionFn_eq_top {z : HierCube d → ℝ≥0} {B : HierCube d}
    (htop : partitionFn z B = ⊤) : effActivity z B = 0 := by
  have hrec := partitionFn_recurrence z B; rw [htop, eq_comm, ENNReal.add_eq_top] at hrec
  rw [← ENNReal.coe_eq_zero, coe_effActivity, hrec.resolve_left ENNReal.coe_ne_top,
    ENNReal.div_top]

/-- If a cube `Λ ≤ B` has infinite partition function, then `effActivity z B = 0`. -/
theorem effActivity_eq_zero_of_le_partitionFn_eq_top {z : HierCube d → ℝ≥0} {Λ B : HierCube d}
    (hle : Λ ≤ B) (htop : partitionFn z Λ = ⊤) : effActivity z B = 0 :=
  effActivity_eq_zero_of_partitionFn_eq_top (top_le_iff.1 (htop ▸ partitionFn_mono_cube z hle))

/-- Strict-inclusion specialization of `effActivity_eq_zero_of_le_partitionFn_eq_top`. -/
theorem effActivity_eq_zero_of_lt_partitionFn_eq_top {z : HierCube d → ℝ≥0} {Λ B : HierCube d}
    (hlt : Λ < B) (htop : partitionFn z Λ = ⊤) : effActivity z B = 0 :=
  effActivity_eq_zero_of_le_partitionFn_eq_top hlt.le htop

/-- Multiplicative tree recurrence `Ξ_Λ(z) = (1 + effActivity z Λ) * ∏_{C ∈ Λ.children} Ξ_C(z)`. -/
theorem partitionFn_eq_one_add_effActivity_mul (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ = (1 + (effActivity z Λ : ℝ≥0∞)) * ∏ C ∈ Λ.children, partitionFn z C := by
  rw [partitionFn_recurrence]; set P := ∏ C ∈ Λ.children, partitionFn z C
  by_cases hP : P = ⊤
  · rw [hP, add_top, ENNReal.mul_top (by positivity)]
  · rw [add_mul, one_mul, coe_effActivity,
      ENNReal.div_mul_cancel (prod_children_partitionFn_ne_zero z Λ) hP, add_comm]

/-- The top-down single-cube probability `effActivity z B / (1 + effActivity z B)` in `[0, 1]`. -/
noncomputable def topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) : unitInterval :=
  ⟨(effActivity z B : ℝ) / (1 + (effActivity z B : ℝ)),
    unitInterval.div_mem (NNReal.coe_nonneg _) (by positivity) (by linarith)⟩

theorem topDownProb_def (z : HierCube d → ℝ≥0) (B : HierCube d) :
    topDownProb z B = ⟨(effActivity z B : ℝ) / (1 + (effActivity z B : ℝ)),
      unitInterval.div_mem (NNReal.coe_nonneg _) (by positivity) (by linarith)⟩ := by
  rw [topDownProb]

/-- Real coercion of `topDownProb z B`. -/
@[simp] theorem coe_topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) :
    (topDownProb z B : ℝ) = (effActivity z B : ℝ) / (1 + (effActivity z B : ℝ)) := by
  rw [topDownProb_def]

/-- `ℝ≥0` value of `topDownProb z B`. -/
@[simp] theorem toNNReal_topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) :
    unitInterval.toNNReal (topDownProb z B) = effActivity z B / (1 + effActivity z B) := by
  ext; simp [coe_topDownProb]

/-- Complementary probability `1 - topDownProb z B` in `ℝ≥0` equals `(1 + effActivity z B)⁻¹`. -/
@[simp] theorem toNNReal_symm_topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) :
    unitInterval.toNNReal (unitInterval.symm (topDownProb z B)) = (1 + effActivity z B)⁻¹ := by
  ext; simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, coe_topDownProb,
    NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one]
  have hpos : (0 : ℝ) < 1 + (effActivity z B : ℝ) := by positivity
  field_simp; ring

/-- Complementary probability `1 - topDownProb z B` coerced to `ℝ≥0∞`. -/
theorem coe_toNNReal_symm_topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) :
    (unitInterval.toNNReal (unitInterval.symm (topDownProb z B)) : ℝ≥0∞) =
      (1 + (effActivity z B : ℝ≥0∞))⁻¹ := by
  rw [toNNReal_symm_topDownProb, ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_one]

/-- Every top-down probability associated with a finite bare activity is strictly less than `1`. -/
theorem topDownProb_lt_one (z : HierCube d → ℝ≥0) (B : HierCube d) : (topDownProb z B : ℝ) < 1 := by
  rw [coe_topDownProb, div_lt_one (by positivity)]; linarith

/-- `topDownProb z B` never exceeds `effActivity z B` in `ℝ≥0`. -/
theorem toNNReal_topDownProb_le_effActivity (z : HierCube d → ℝ≥0) (B : HierCube d) :
    unitInterval.toNNReal (topDownProb z B) ≤ effActivity z B := by
  rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal, coe_topDownProb]
  exact div_le_self (NNReal.coe_nonneg _) (by linarith [NNReal.coe_nonneg (effActivity z B)])

/-- Partition-function ratio identity `topDownProb z B = z B / Ξ_B(z)` in `ℝ≥0∞`, valid whether
`Ξ_B(z)` is finite or `⊤`. -/
theorem coe_toNNReal_topDownProb_eq_div_partitionFn (z : HierCube d → ℝ≥0) (B : HierCube d) :
    (unitInterval.toNNReal (topDownProb z B) : ℝ≥0∞) = (z B : ℝ≥0∞) / partitionFn z B := by
  by_cases htop : partitionFn z B = ⊤
  · rw [toNNReal_topDownProb, effActivity_eq_zero_of_partitionFn_eq_top htop, htop]; simp
  · rw [ENNReal.eq_div_iff (partitionFn_ne_zero z B) htop]
    set P := ∏ C ∈ B.children, partitionFn z C
    have hrec : partitionFn z B = (1 + (effActivity z B : ℝ≥0∞)) * P :=
      partitionFn_eq_one_add_effActivity_mul z B
    have h1_ne_zero : (1 : ℝ≥0∞) + (effActivity z B : ℝ≥0∞) ≠ 0 := by positivity
    have h1_ne_top : (1 : ℝ≥0∞) + (effActivity z B : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩
    have hP_ne_top : P ≠ ⊤ := fun hp ↦ htop (by rw [hrec, hp, ENNReal.mul_top h1_ne_zero])
    rw [toNNReal_topDownProb, ENNReal.coe_div (by positivity), ENNReal.coe_add, ENNReal.coe_one,
      hrec, mul_comm ((1 + _) * P), ← mul_assoc, ENNReal.div_mul_cancel h1_ne_zero h1_ne_top,
      coe_effActivity, ENNReal.div_mul_cancel (prod_children_partitionFn_ne_zero z B) hP_ne_top]

/-- Infinite product of `1 - topDownProb z B'` over `blocksBelow B` as an inverse product. -/
theorem tprod_blocksBelow_symm_topDownProb (z : HierCube d → ℝ≥0) (B : HierCube d) :
    ∏' B' : blocksBelow B,
      (unitInterval.toNNReal (unitInterval.symm (topDownProb z B'.1)) : ℝ≥0∞) =
      (∏' B' : blocksBelow B, (1 + (effActivity z B'.1 : ℝ≥0∞)))⁻¹ := by
  simp_rw [coe_toNNReal_symm_topDownProb]
  exact (ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add).symm

end EffectiveActivityAndTopDownProb

section HomogeneityAndAncestorSummability

variable {d : ℕ} [NeZero d]

/-- For homogeneous `z`, `∏ C ∈ B.children, Ξ_C(z) = Ξ_{originCube d (B.scale - 1)}(z) ^ (2^d)`. -/
theorem prod_children_partitionFn_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) (B : HierCube d) :
    ∏ C ∈ B.children, partitionFn z C = partitionFn z (originCube d (B.scale - 1)) ^ (2 ^ d) := by
  have hcongr : ∀ C ∈ B.children, partitionFn z C = partitionFn z (originCube d (B.scale - 1)) :=
    fun C hC ↦ by
      have hp := congrArg HierCube.scale (HierCube.mem_children.1 hC)
      simp only [HierCube.parent_scale] at hp
      exact partitionFn_hom_eq hz ((by omega : C.scale = B.scale - 1).trans
        (originCube_scale d (B.scale - 1)).symm)
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, HierCube.card_children]

/-- Effective activity preserves homogeneity across cubes of equal scale. -/
theorem IsHomogeneous.effActivity {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z) :
    IsHomogeneous (effActivity z) := by
  rw [isHomogeneous_def]; intro B B' hs
  rw [← ENNReal.coe_inj, coe_effActivity, coe_effActivity, hz.eq_of_scale_eq hs,
    prod_children_partitionFn_of_isHomogeneous hz B,
    prod_children_partitionFn_of_isHomogeneous hz B', hs]

/-- Top-down probabilities of a homogeneous activity depend only on the cube scale. -/
theorem IsHomogeneous.topDownProb {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    {B B' : HierCube d} (hs : B.scale = B'.scale) : topDownProb z B = topDownProb z B' :=
  Subtype.ext <| by simp only [coe_topDownProb, hz.effActivity.eq_of_scale_eq hs]

private lemma summable_blocksAbove_real_iff_cube (f : HierCube d → ℝ) (B₁ B₂ : HierCube d) :
    Summable (fun B' : blocksAbove B₁ ↦ f B'.1) ↔ Summable (fun B' : blocksAbove B₂ ↦ f B'.1) := by
  classical
  have hstep (A₁ A₂ : HierCube d) (h : Summable (fun B' : blocksAbove A₂ ↦ f B'.1)) :
      Summable (fun B' : blocksAbove A₁ ↦ f B'.1) := by
    change Summable (f ∘ Subtype.val) at h ⊢
    rw [summable_subtype_iff_indicator] at h ⊢
    have hfin : ((blocksAbove A₁ \ blocksAbove A₂) ∪ (blocksAbove A₂ \ blocksAbove A₁)).Finite :=
      (blocksAbove_symmDiff_finite A₁ A₂).union (blocksAbove_symmDiff_finite A₂ A₁)
    have hdiff : Summable ((blocksAbove A₁).indicator f - (blocksAbove A₂).indicator f) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ by
        rw [Set.Finite.mem_toFinset, mem_union, Set.mem_sdiff, Set.mem_sdiff] at hx
        push Not at hx
        by_cases h₁ : x ∈ blocksAbove A₁
        · rw [Pi.sub_apply, Set.indicator_of_mem h₁, Set.indicator_of_mem (hx.1 h₁), sub_self]
        · rw [Pi.sub_apply, Set.indicator_of_notMem h₁,
            Set.indicator_of_notMem (fun h₂ ↦ h₁ (hx.2 h₂)), sub_zero]
    exact (hdiff.add h).congr fun x ↦ sub_add_cancel _ _
  exact ⟨hstep B₂ B₁, hstep B₁ B₂⟩

/-- Summability of `effActivity z` on `blocksAbove B` is independent of the base cube `B`. -/
theorem summable_blocksAbove_effActivity_iff_cube (z : HierCube d → ℝ≥0) (B₁ B₂ : HierCube d) :
    Summable (fun B' : blocksAbove B₁ ↦ effActivity z B'.1) ↔
      Summable (fun B' : blocksAbove B₂ ↦ effActivity z B'.1) := by
  rw [← NNReal.summable_coe, ← NNReal.summable_coe]
  exact summable_blocksAbove_real_iff_cube (fun B ↦ (effActivity z B : ℝ)) B₁ B₂

/-- If any cube `Λ` has infinite partition function, `effActivity z` is summable over
`blocksAbove B` for every cube `B`. -/
theorem summable_blocksAbove_effActivity_of_partitionFn_eq_top {z : HierCube d → ℝ≥0}
    {Λ : HierCube d} (htop : partitionFn z Λ = ⊤) (B : HierCube d) :
    Summable (fun B' : blocksAbove B ↦ effActivity z B'.1) := by
  rw [summable_blocksAbove_effActivity_iff_cube z B Λ,
    show (fun B' : blocksAbove Λ ↦ effActivity z B'.1) = fun _ ↦ 0 from funext fun B' ↦
      effActivity_eq_zero_of_le_partitionFn_eq_top (mem_blocksAbove.1 B'.2) htop]
  exact summable_zero

/-- Summability of `topDownProb z` over `blocksAbove B` is equivalent to summability of
`effActivity z` over `blocksAbove B`. -/
theorem summable_blocksAbove_topDownProb_iff_effActivity (z : HierCube d → ℝ≥0) (B : HierCube d) :
    Summable (fun B' : blocksAbove B ↦ (topDownProb z B'.1 : ℝ)) ↔
      Summable (fun B' : blocksAbove B ↦ effActivity z B'.1) := by
  classical
  rw [← NNReal.summable_coe]
  refine ⟨fun hr ↦ ?_, fun heff ↦ Summable.of_nonneg_of_le (fun _ ↦ unitInterval.nonneg _)
    (fun B' ↦ by
      rw [coe_topDownProb]
      exact div_le_self (NNReal.coe_nonneg _)
        (by linarith [NNReal.coe_nonneg (effActivity z B'.1)])) heff⟩
  let S : Set (blocksAbove B) := {B' | ¬(topDownProb z B'.1 : ℝ) < 1 / 2}
  have hfin : S.Finite := hr.tendsto_cofinite_zero (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let g : blocksAbove B → ℝ := S.indicator fun B' ↦ (effActivity z B'.1 : ℝ)
  have hg : Summable g := summable_of_ne_finset_zero (s := hfin.toFinset) fun B' hB' ↦
    Set.indicator_of_notMem (by rwa [Set.Finite.mem_toFinset] at hB') _
  refine Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) (fun B' ↦ ?_)
    ((hr.mul_left 2).add hg)
  by_cases hS : B' ∈ S
  · linarith [mul_nonneg zero_le_two (unitInterval.nonneg (topDownProb z B'.1)),
      Set.indicator_of_mem hS (fun A : blocksAbove B ↦ (effActivity z A.1 : ℝ))]
  · have hg_eq : g B' = 0 := Set.indicator_of_notMem hS _
    have hlt_half : (topDownProb z B'.1 : ℝ) < 1 / 2 := not_not.1 hS
    rw [coe_topDownProb] at hlt_half ⊢
    set u : ℝ := (effActivity z B'.1 : ℝ)
    have hu0 : 0 ≤ u := NNReal.coe_nonneg _
    have hu1 : 0 < 1 + u := by positivity
    have hlt : u < 1 := by rw [div_lt_iff₀ hu1] at hlt_half; linarith
    nlinarith [mul_div_cancel₀ u hu1.ne', div_nonneg hu0 hu1.le]

/-- Homogeneous ancestor-ray summability as the scale-shifted series `B.scale + k`. -/
theorem summable_blocksAbove_effActivity_iff_scale_add_of_isHomogeneous
    {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z) (B : HierCube d) :
    Summable (fun B' : blocksAbove B ↦ effActivity z B'.1) ↔
      Summable (fun k : ℕ ↦ effActivity z (originCube d (B.scale + k))) := by
  rw [← (blocksAboveEquivNat B).symm.summable_iff]
  exact summable_congr fun k ↦
    hz.effActivity.eq_of_scale_eq (by simp [blocksAboveEquivNat_symm_apply])

/-- For a homogeneous activity, summability of `effActivity z` on `blocksAbove B` reduces to
`Summable (fun j : ℕ ↦ effActivity z (originCube d j))`. -/
theorem summable_blocksAbove_effActivity_iff_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) (B : HierCube d) :
    Summable (fun B' : blocksAbove B ↦ effActivity z B'.1) ↔
      Summable (fun j : ℕ ↦ effActivity z (originCube d j)) := by
  rw [summable_blocksAbove_effActivity_iff_cube z B (unitCube d),
    summable_blocksAbove_effActivity_iff_scale_add_of_isHomogeneous hz (unitCube d)]
  simp only [unitCube_scale, zero_add]

end HomogeneityAndAncestorSummability

section TruncationsAndConvergence

variable {d : ℕ} [NeZero d]

/-- Upward activity restriction to `Λ` leaves `effActivity · B` unchanged for `B ≤ Λ`. -/
theorem effActivity_restrict_of_le (z : HierCube d → ℝ≥0) {Λ B : HierCube d} (h : B ≤ Λ) :
    effActivity (restrictActivity z Λ) B = effActivity z B := by
  rw [← ENNReal.coe_inj, coe_effActivity, coe_effActivity, restrictActivity_of_le z h]
  exact congrArg ((z B : ℝ≥0∞) / ·) (Finset.prod_congr rfl fun C hC ↦
    partitionFn_restrict_of_le z (((HierCube.mem_children.1 hC) ▸ C.le_parent).trans h))

/-- Upward activity restriction to `Λ` sets `effActivity · B = 0` when `¬ B ≤ Λ`. -/
theorem effActivity_restrict_of_not_le (z : HierCube d → ℝ≥0) {Λ B : HierCube d} (h : ¬ B ≤ Λ) :
    effActivity (restrictActivity z Λ) B = 0 :=
  effActivity_eq_zero_of_z_eq_zero (restrictActivity_of_not_le z h)

/-- Effective activity commutes with indicator restriction to `blocksBelow Λ`. -/
theorem effActivity_restrict_eq_indicator (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    effActivity (restrictActivity z Λ) = (blocksBelow Λ).indicator (effActivity z) := by
  ext B; by_cases h : B ≤ Λ
  · rw [effActivity_restrict_of_le z h, Set.indicator_of_mem (mem_blocksBelow.2 h)]
  · rw [effActivity_restrict_of_not_le z h,
      Set.indicator_of_notMem (by simpa only [mem_blocksBelow] using h)]

/-- Upward activity restriction to `Λ` preserves `topDownProb` on cubes `B ≤ Λ`. -/
theorem topDownProb_restrict_of_le (z : HierCube d → ℝ≥0) {Λ B : HierCube d} (h : B ≤ Λ) :
    topDownProb (restrictActivity z Λ) B = topDownProb z B :=
  Subtype.ext <| by simp only [coe_topDownProb, effActivity_restrict_of_le z h]

/-- Upward activity restriction to `Λ` sets `topDownProb` to `0` when `¬ B ≤ Λ`. -/
theorem topDownProb_restrict_of_not_le (z : HierCube d → ℝ≥0) {Λ B : HierCube d} (h : ¬ B ≤ Λ) :
    topDownProb (restrictActivity z Λ) B = 0 :=
  Subtype.ext <| by simp [coe_topDownProb, effActivity_restrict_of_not_le z h]

/-- Downward truncation at `-n` sets `effActivity (truncActivity z n) B = 0` for `B.scale < -n`. -/
theorem effActivity_trunc_of_lt (z : HierCube d → ℝ≥0) {n : ℤ} {B : HierCube d}
    (h : B.scale < -n) : effActivity (truncActivity z n) B = 0 :=
  effActivity_eq_zero_of_z_eq_zero (truncActivity_of_lt z h)

/-- Effective activities of downward-truncated activities are dominated by the bare activity. -/
theorem effActivity_trunc_le (z : HierCube d → ℝ≥0) (n : ℤ) (B : HierCube d) :
    effActivity (truncActivity z n) B ≤ z B :=
  (effActivity_le (truncActivity z n) B).trans (truncActivity_le z n B)

private lemma tendsto_prod_children_partitionFn_trunc (z : HierCube d → ℝ≥0) (B : HierCube d) :
    Tendsto (fun n : ℤ ↦ ∏ C ∈ B.children, partitionFn (truncActivity z n) C)
      atTop (𝓝 (∏ C ∈ B.children, partitionFn z C)) := by
  classical
  have aux : ∀ s : Finset (HierCube d),
      Tendsto (fun n : ℤ ↦ ∏ C ∈ s, partitionFn (truncActivity z n) C)
        atTop (𝓝 (∏ C ∈ s, partitionFn z C)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert C s hC ih =>
      simp_rw [Finset.prod_insert hC]
      have hs_ne := (zero_lt_one.trans_le
        (Finset.one_le_prod fun C' (_ : C' ∈ s) ↦ one_le_partitionFn z C')).ne'
      exact ENNReal.Tendsto.mul (partitionFn_trunc_tendsto z C)
        (Or.inl (partitionFn_ne_zero z C)) ih (Or.inl hs_ne)
  exact aux B.children

/-- Pointwise convergence of effective activities under downward truncation as `n → ∞`. -/
theorem tendsto_effActivity_trunc (z : HierCube d → ℝ≥0) (B : HierCube d) :
    Tendsto (fun n : ℤ ↦ effActivity (truncActivity z n) B) atTop (𝓝 (effActivity z B)) := by
  rw [← ENNReal.tendsto_coe, coe_effActivity, div_eq_mul_inv]
  have hinv : Tendsto (fun n : ℤ ↦ (∏ C ∈ B.children, partitionFn (truncActivity z n) C)⁻¹)
      atTop (𝓝 (∏ C ∈ B.children, partitionFn z C)⁻¹) :=
    (continuous_inv.tendsto _).comp (tendsto_prod_children_partitionFn_trunc z B)
  refine (ENNReal.Tendsto.const_mul hinv (Or.inr ENNReal.coe_ne_top)).congr' ?_
  filter_upwards [eventually_ge_atTop (-B.scale)] with n hn
  rw [coe_effActivity, truncActivity_of_le z (by omega), div_eq_mul_inv]

/-- Pointwise convergence of `topDownProb (truncActivity z n) B` to `topDownProb z B`. -/
theorem tendsto_topDownProb_trunc (z : HierCube d → ℝ≥0) (B : HierCube d) :
    Tendsto (fun n : ℤ ↦ topDownProb (truncActivity z n) B) atTop (𝓝 (topDownProb z B)) := by
  refine tendsto_subtype_rng.2 ?_; simp_rw [coe_topDownProb]
  have heff := (NNReal.continuous_coe.tendsto _).comp (tendsto_effActivity_trunc z B)
  exact heff.div (tendsto_const_nhds.add heff) (by positivity)

/-- Pointwise convergence of `topDownProb (restrictTruncActivity z Λ n) B` to
`topDownProb (restrictActivity z Λ) B`. -/
theorem tendsto_restrictTrunc_topDownProb (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    Tendsto (fun n : ℤ ↦ topDownProb (restrictTruncActivity z Λ n) B)
      atTop (𝓝 (topDownProb (restrictActivity z Λ) B)) := by
  simp_rw [restrictTruncActivity_eq_trunc_restrict]
  exact tendsto_topDownProb_trunc (restrictActivity z Λ) B

/-- `ℕ`-indexed version of `tendsto_restrictTrunc_topDownProb`. -/
theorem tendsto_restrictTrunc_topDownProb_nat (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    Tendsto (fun n : ℕ ↦ topDownProb (restrictTruncActivity z Λ (n : ℤ)) B)
      atTop (𝓝 (topDownProb (restrictActivity z Λ) B)) :=
  (tendsto_restrictTrunc_topDownProb z Λ B).comp tendsto_natCast_atTop_atTop

end TruncationsAndConvergence

section InfiniteProductFactorizations

variable {d : ℕ} [NeZero d]

/-- The set of cubes below `Λ` with finite partition function (`𝔽_Λ(z)`). -/
def finitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) : Set (HierCube d) :=
  {B ∈ blocksBelow Λ | partitionFn z B < ⊤}

theorem finitePFBlocks_def (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    finitePFBlocks z Λ = {B ∈ blocksBelow Λ | partitionFn z B < ⊤} := by rw [finitePFBlocks]

@[simp, grind =] theorem mem_finitePFBlocks {z : HierCube d → ℝ≥0} {Λ B : HierCube d} :
    B ∈ finitePFBlocks z Λ ↔ B ≤ Λ ∧ partitionFn z B < ⊤ := by simp [finitePFBlocks_def]

/-- `finitePFBlocks z Λ` is contained in `blocksBelow Λ`. -/
theorem finitePFBlocks_subset_blocksBelow (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    finitePFBlocks z Λ ⊆ blocksBelow Λ := fun _ h ↦ h.1

/-- Inclusion-maximal cubes of `finitePFBlocks z Λ` (`𝕄_Λ(z)`). -/
def maxFinitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) : Set (HierCube d) :=
  maxBlocks (finitePFBlocks z Λ)

theorem maxFinitePFBlocks_def (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    maxFinitePFBlocks z Λ = maxBlocks (finitePFBlocks z Λ) := by rw [maxFinitePFBlocks]

@[simp, grind =] theorem mem_maxFinitePFBlocks {z : HierCube d → ℝ≥0} {Λ M : HierCube d} :
    M ∈ maxFinitePFBlocks z Λ ↔
      M ∈ finitePFBlocks z Λ ∧ ∀ B ∈ finitePFBlocks z Λ, M ≤ B → B = M := by
  rw [maxFinitePFBlocks_def, mem_maxBlocks]

/-- `finitePFBlocks z Λ` decomposes as `⋃ M ∈ maxFinitePFBlocks z Λ, blocksBelow M`. -/
theorem finitePFBlocks_eq_biUnion_maxFinitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    finitePFBlocks z Λ = ⋃ M ∈ maxFinitePFBlocks z Λ, blocksBelow M := by
  have hbdd : ∃ N : ℤ, ∀ B ∈ finitePFBlocks z Λ, B.scale ≤ N :=
    ⟨Λ.scale, fun B hB ↦ scale_le_of_le (mem_finitePFBlocks.1 hB).1⟩
  have hdown : ∀ ⦃B B' : HierCube d⦄,
      B ∈ finitePFBlocks z Λ → B' ≤ B → B' ∈ finitePFBlocks z Λ := fun B B' hB hle ↦ by
    rw [mem_finitePFBlocks] at hB ⊢
    exact ⟨hle.trans hB.1, (partitionFn_mono_cube z hle).trans_lt hB.2⟩
  rw [maxFinitePFBlocks_def, ← blocksBelowSet_def]
  exact (blocksBelowSet_maxBlocks_eq_of_downwardClosed hbdd hdown).symm

/-- The subcube cones `blocksBelow M` for `M ∈ maxFinitePFBlocks z Λ` are pairwise disjoint. -/
theorem pairwiseDisjoint_blocksBelow_maxFinitePFBlocks (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) : (maxFinitePFBlocks z Λ).PairwiseDisjoint blocksBelow := by
  intro M₁ hM₁ M₂ hM₂ hne
  have hno := isNonOverlap_maxBlocks (finitePFBlocks z Λ)
  rw [maxFinitePFBlocks_def] at hM₁ hM₂
  have hdisj := (isNonOverlap_iff.1 hno) M₁ hM₁ M₂ hM₂ hne
  exact Set.disjoint_left.2 fun B h₁ h₂ ↦
    not_disjoint_iff_comparable.2
      (comparable_of_le (mem_blocksBelow.1 h₁) (mem_blocksBelow.1 h₂)) hdisj

private lemma partitionFn_eq_tprod_of_vanish_below {z : HierCube d → ℝ≥0} (m : ℤ) :
    ∀ (k : ℕ) (Λ : HierCube d),
      (∀ B ≤ Λ, B.scale < m → z B = 0) → Λ.scale < m + k →
      partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞))
  | 0, Λ, hz, hscale => by
      have hall : ∀ B ≤ Λ, z B = 0 := fun B hB ↦
        hz B hB (lt_of_le_of_lt (scale_le_of_le hB) (by omega))
      rw [partitionFn_eq_one_of_forall_eq_zero z Λ hall,
        show (fun B : blocksBelow Λ ↦ (1 : ℝ≥0∞) + (effActivity z B.1 : ℝ≥0∞)) = fun _ ↦ 1 from
          funext fun B ↦ by
            rw [effActivity_eq_zero_of_z_eq_zero (hall B.1 (mem_blocksBelow.1 B.2)),
              ENNReal.coe_zero, add_zero], tprod_one]
  | k + 1, Λ, hz, hscale => by
      classical
      let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
      have hf1 : ∀ B, 1 ≤ f B := fun _ ↦ le_self_add
      have hdisj_ch : (Λ.children : Set (HierCube d)).PairwiseDisjoint blocksBelow :=
        fun C₁ hC₁ C₂ hC₂ hne ↦ Set.disjoint_left.2 fun B h₁ h₂ ↦
          not_disjoint_iff_comparable.2
            (comparable_of_le (mem_blocksBelow.1 h₁) (mem_blocksBelow.1 h₂))
            (Λ.children_pairwiseDisjoint hC₁ hC₂ hne)
      have hunion : blocksBelow Λ = ({Λ} : Set (HierCube d)) ∪
          (⋃ C ∈ Λ.children, blocksBelow C) := by
        ext B; simp only [mem_blocksBelow, mem_union, mem_singleton_iff, mem_iUnion, exists_prop]
        refine ⟨fun hB ↦ ?_, ?_⟩
        · by_cases heq : B = Λ
          · exact Or.inl heq
          · obtain ⟨C, ⟨hC, hBC⟩, _⟩ :=
              HierCube.existsUnique_mem_children_ge_of_lt (lt_of_le_of_ne hB heq)
            exact Or.inr ⟨C, hC, hBC⟩
        · rintro (rfl | ⟨C, hC, hBC⟩)
          · exact le_rfl
          · exact hBC.trans ((HierCube.mem_children.1 hC) ▸ C.le_parent)
      have hdisj_top : Disjoint ({Λ} : Set (HierCube d)) (⋃ C ∈ Λ.children, blocksBelow C) := by
        rw [Set.disjoint_singleton_left, mem_iUnion]; rintro ⟨C, h⟩
        rw [mem_iUnion, exists_prop] at h
        exact lt_irrefl Λ ((mem_blocksBelow.1 h.2).trans_lt
          ((HierCube.mem_children.1 h.1) ▸ C.lt_parent))
      have hsing : ∏' B : ({Λ} : Set (HierCube d)), f B.1 = f Λ := by
        rw [← Finset.coe_singleton, Finset.tprod_subtype' ({Λ} : Finset (HierCube d)) f,
          Finset.prod_singleton]
      rw [tprod_congr_set_coe f hunion,
        ennreal_tprod_union_of_disjoint_of_one_le (f := f) hf1 hdisj_top, hsing,
        ennreal_tprod_finset_biUnion_of_one_le (f := f) hf1 Λ.children blocksBelow hdisj_ch,
        partitionFn_eq_one_add_effActivity_mul z Λ]
      refine congrArg (f Λ * ·) (Finset.prod_congr rfl fun C hC ↦ ?_)
      have hCΛ : C ≤ Λ := (HierCube.mem_children.1 hC) ▸ C.le_parent
      have hp := congrArg HierCube.scale (HierCube.mem_children.1 hC)
      simp only [HierCube.parent_scale] at hp
      exact partitionFn_eq_tprod_of_vanish_below m k C
        (fun B hBC ↦ hz B (hBC.trans hCΛ)) (by omega)

/-- Downward-truncated partition functions factor as infinite products over `blocksBelow Λ`. -/
theorem partitionFn_trunc_eq_tprod (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    partitionFn (truncActivity z n) Λ =
      ∏' B : blocksBelow Λ, (1 + (effActivity (truncActivity z n) B.1 : ℝ≥0∞)) :=
  partitionFn_eq_tprod_of_vanish_below (-n) (Λ.scale + n + 1).toNat Λ
    (fun _ _ hlt ↦ truncActivity_of_lt z hlt) (by omega)

/-- Finite partition functions `Ξ_Λ(z) < ⊤` factor as infinite products over `blocksBelow Λ`. -/
theorem partitionFn_eq_tprod_of_lt_top {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hfin : partitionFn z Λ < ⊤) :
    partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) := by
  have hsum := (partitionFn_lt_top_iff_summable z Λ).1 hfin
  have hlhs : Tendsto (fun n : ℕ ↦ partitionFn (truncActivity z (n : ℤ)) Λ)
      atTop (𝓝 (partitionFn z Λ)) :=
    (partitionFn_trunc_tendsto z Λ).comp tendsto_natCast_atTop_atTop
  have hrhs : Tendsto
      (fun n : ℕ ↦ ∏' B : blocksBelow Λ, (1 + (effActivity (truncActivity z (n : ℤ)) B.1 : ℝ≥0∞)))
      atTop (𝓝 (∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)))) :=
    tendsto_tprod_one_add_of_summable
      (fun B ↦ (tendsto_effActivity_trunc z B.1).comp tendsto_natCast_atTop_atTop)
      (fun n B ↦ effActivity_trunc_le z (n : ℤ) B.1) hsum
  simp_rw [← partitionFn_trunc_eq_tprod z Λ] at hrhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Cubes below `Λ` with infinite partition function contribute factor `1` to the product. -/
theorem tprod_blocksBelow_eq_tprod_finitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) =
      ∏' B : finitePFBlocks z Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) := by
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
  have hunion := (Set.union_sdiff_cancel (finitePFBlocks_subset_blocksBelow z Λ)).symm
  rw [tprod_congr_set_coe f hunion,
    ennreal_tprod_union_of_disjoint_of_one_le (f := f) (fun _ ↦ le_self_add)
      disjoint_sdiff_self_right]
  have h1 : (fun B : ↑(blocksBelow Λ \ finitePFBlocks z Λ) ↦ f B.1) = fun _ ↦ 1 := funext fun B ↦ by
    have hmem := B.2; rw [Set.mem_sdiff, mem_blocksBelow, mem_finitePFBlocks, not_and] at hmem
    dsimp [f]
    rw [effActivity_eq_zero_of_partitionFn_eq_top (top_unique (not_lt.1 (hmem.2 hmem.1))),
      ENNReal.coe_zero, add_zero]
  rw [h1, tprod_one, mul_one]

/-- Infinite product over `finitePFBlocks z Λ` as the product over `maxFinitePFBlocks z Λ`. -/
theorem tprod_finitePFBlocks_eq_tprod_maxFinitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    ∏' B : finitePFBlocks z Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) =
      ∏' M : maxFinitePFBlocks z Λ, partitionFn z M.1 := by
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
  rw [tprod_congr_set_coe f (finitePFBlocks_eq_biUnion_maxFinitePFBlocks z Λ),
    ennreal_tprod_biUnion_of_one_le (f := f) (fun _ ↦ le_self_add)
      (pairwiseDisjoint_blocksBelow_maxFinitePFBlocks z Λ)]
  exact tprod_congr fun M ↦ (partitionFn_eq_tprod_of_lt_top (mem_maxFinitePFBlocks.1 M.2).1.2).symm

/-- Combining `tprod_blocksBelow_eq_tprod_finitePFBlocks` and
`tprod_finitePFBlocks_eq_tprod_maxFinitePFBlocks`. -/
theorem tprod_blocksBelow_eq_tprod_maxFinitePFBlocks (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) =
      ∏' M : maxFinitePFBlocks z Λ, partitionFn z M.1 :=
  (tprod_blocksBelow_eq_tprod_finitePFBlocks z Λ).trans
    (tprod_finitePFBlocks_eq_tprod_maxFinitePFBlocks z Λ)

/-- `∑' B : blocksBelow Λ, effActivity z B` is bounded by `∑' B : finitePFBlocks z Λ, z B`. -/
theorem tsum_blocksBelow_effActivity_le_tsum_finitePFBlocks (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) :
    ∑' B : blocksBelow Λ, (effActivity z B.1 : ℝ≥0∞) ≤
      ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) := by
  rw [tsum_subtype (blocksBelow Λ) (fun A ↦ (effActivity z A : ℝ≥0∞)),
    tsum_subtype (finitePFBlocks z Λ) (fun A ↦ (z A : ℝ≥0∞))]
  refine tsum_le_tsum fun B ↦ ?_
  by_cases hF : B ∈ finitePFBlocks z Λ
  · rw [Set.indicator_of_mem (finitePFBlocks_subset_blocksBelow z Λ hF), Set.indicator_of_mem hF]
    exact ENNReal.coe_le_coe.2 (effActivity_le z B)
  · rw [Set.indicator_of_notMem hF]
    by_cases hB : B ∈ blocksBelow Λ
    · have htop : partitionFn z B = ⊤ :=
        top_unique (not_lt.1 fun hlt ↦ hF (mem_finitePFBlocks.2 ⟨mem_blocksBelow.1 hB, hlt⟩))
      rw [Set.indicator_of_mem hB, effActivity_eq_zero_of_partitionFn_eq_top htop, ENNReal.coe_zero]
    · simp [Set.indicator_of_notMem hB]

/-- When `partitionFn z Λ = ⊤`, `partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + effActivity z B)`
holds if and only if `∑' B : finitePFBlocks z Λ, z B = ⊤`. -/
theorem partitionFn_eq_tprod_iff_of_eq_top {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hinf : partitionFn z Λ = ⊤) :
    (partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞))) ↔
      ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) = ⊤ := by
  rw [hinf, eq_comm]; refine ⟨fun hprod ↦ ?_, fun htsum ↦ ?_⟩
  · have hnsum : ¬Summable (fun B : blocksBelow Λ ↦ effActivity z B.1) := fun hs ↦
      ((ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 hs).ne hprod
    have htop := not_ne_iff.1 (mt ENNReal.tsum_coe_ne_top_iff_summable.1 hnsum)
    exact top_le_iff.1 (htop ▸ tsum_blocksBelow_effActivity_le_tsum_finitePFBlocks z Λ)
  · rw [tprod_blocksBelow_eq_tprod_maxFinitePFBlocks, ← top_le_iff]
    have hsplit : ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) =
        ∑' M : maxFinitePFBlocks z Λ, ∑' B : blocksBelow M.1, (z B.1 : ℝ≥0∞) := by
      rw [tsum_congr_set_coe (fun B ↦ (z B : ℝ≥0∞))
          (finitePFBlocks_eq_biUnion_maxFinitePFBlocks z Λ),
        tsum_biUnion (f := fun B : HierCube d ↦ (z B : ℝ≥0∞))
          (pairwiseDisjoint_blocksBelow_maxFinitePFBlocks z Λ)]
    calc (⊤ : ℝ≥0∞) = 1 + ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) := by rw [htsum, add_top]
      _ = 1 + ∑' M : maxFinitePFBlocks z Λ, ∑' B : blocksBelow M.1, (z B.1 : ℝ≥0∞) := by rw [hsplit]
      _ ≤ ∏' M : maxFinitePFBlocks z Λ, (1 + ∑' B : blocksBelow M.1, (z B.1 : ℝ≥0∞)) :=
          one_add_tsum_le_tprod_one_add _
      _ ≤ ∏' M : maxFinitePFBlocks z Λ, partitionFn z M.1 :=
          ennreal_tprod_le_tprod (fun M ↦ one_add_tsum_le_partitionFn z M.1)
            (Or.inl fun _ ↦ le_self_add)

/-- `¬Summable` formulation of `partitionFn_eq_tprod_iff_of_eq_top`. -/
theorem partitionFn_eq_tprod_iff_not_summable_of_eq_top {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hinf : partitionFn z Λ = ⊤) :
    (partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞))) ↔
      ¬Summable (fun B : finitePFBlocks z Λ ↦ z B.1) := by
  rw [partitionFn_eq_tprod_iff_of_eq_top hinf, ← not_ne_iff, ENNReal.tsum_coe_ne_top_iff_summable]

/-- Unconditional characterization of `Ξ_Λ(z) = ∏' B : blocksBelow Λ, (1 + effActivity z B)`. -/
theorem partitionFn_eq_tprod_iff (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    (partitionFn z Λ = ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞))) ↔
      (partitionFn z Λ = ⊤ → ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) = ⊤) := by
  by_cases htop : partitionFn z Λ = ⊤
  · simpa only [htop, true_implies] using partitionFn_eq_tprod_iff_of_eq_top htop
  · exact iff_of_true (partitionFn_eq_tprod_of_lt_top (lt_top_iff_ne_top.2 htop))
      fun h ↦ absurd h htop

end InfiniteProductFactorizations

end Papers.arxiv_2406_06249
