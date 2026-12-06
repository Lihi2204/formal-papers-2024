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

public import Papers.arxiv_2405_11148.C0Cocycles
public import PaperLib.Topology.UniformSpace.EquicontinuousClosure
public import Mathlib.Topology.CompactOpen

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Strong Operator Topology Convergence on `C₀(X, ℝ)` Lattice Isomorphism Groups

Formalizes Section 2 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside `Papers.arxiv_2405_11148`:

- **Compact thickenings**: `compactThickening` (guarded at `K = ∅`),
  `exists_isCompact_compactThickening`.
- **SOT convergence characterization**: norm/weight bridges, filter and `ℕ`-sequence equivalences
  `tendsto_sot_iff_latticeEquiv` / `tendsto_sot_iff_latticeIsometry`, locally equicontinuous inverse
  upgrades `tendsto_sot_iff_of_isLocallyEquicontinuous_inv` /
  `tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv`, and compact-open continuity.
- **Equicontinuity counterexample**: `EquicontinuousRequiredPoint`,
  `equicontinuousRequiredHomeomorph`, `equicontinuousRequiredWitnessFn`, and
  `exists_not_tendsto_sot_of_tendstoUniformlyOn_homeomorph`.
- **Equicontinuous subgroups**: `tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup` and
  `tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup_atTop`.

## Source correspondence

- `\label{l:compact}` (`arXiv:2405.11148v1`, Sec. 2, L338–350): `compactThickening`,
  `exists_isCompact_compactThickening`.
- `\label{p:characterize-SOT-convergence}` (`arXiv:2405.11148v1`, Sec. 2, L318–456, sharpened):
  `tendsto_sot_iff_latticeEquiv`, `tendsto_sot_iff_of_isLocallyEquicontinuous_inv`,
  `tendsto_sot_iff_latticeIsometry`,
  `tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv`.
- `\label{r:equicontinuity required}` (`arXiv:2405.11148v1`, Sec. 2, L458–476):
  `EquicontinuousRequiredPoint`, `equicontinuousRequiredHomeomorph`,
  `exists_not_tendsto_sot_of_tendstoUniformlyOn_homeomorph`.
- `\label{l:equicontinuous+SOT=isometry}` (`arXiv:2405.11148v1`, Sec. 2, L523–545):
  `tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup`,
  `tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup_atTop`.

## Formalization Notes

None (the sharp inverse-bound and weight-convergence hypotheses are explicit in the signatures).
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty CompactlySupported BoundedContinuousFunction

/-! ### 1. Compact thickenings -/

section CompactThickening

/-- Closed `δ`-thickening `{t | ∃ k ∈ K, dist t k ≤ δ}` of `K`, guarded at `K = ∅`. -/
def compactThickening {X : Type*} [PseudoMetricSpace X] (K : Set X) (δ : ℝ) : Set X :=
  {t : X | ∃ k ∈ K, dist t k ≤ δ}

theorem compactThickening_def {X : Type*} [PseudoMetricSpace X] (K : Set X) (δ : ℝ) :
    compactThickening K δ = {t : X | ∃ k ∈ K, dist t k ≤ δ} := rfl

@[simp, grind =]
theorem mem_compactThickening_iff {X : Type*} [PseudoMetricSpace X] {K : Set X} {δ : ℝ} {t : X} :
    t ∈ compactThickening K δ ↔ ∃ k ∈ K, dist t k ≤ δ := Iff.rfl

@[simp, grind =]
theorem compactThickening_empty {X : Type*} [PseudoMetricSpace X] (δ : ℝ) :
    compactThickening (∅ : Set X) δ = ∅ := by ext t; simp

/-- Every set `K` is contained in `compactThickening K δ` for `0 ≤ δ`. -/
theorem subset_compactThickening {X : Type*} [PseudoMetricSpace X] {K : Set X} {δ : ℝ}
    (hδ : 0 ≤ δ) : K ⊆ compactThickening K δ := fun k hk ↦
  ⟨k, hk, by simpa only [dist_self] using hδ⟩

/-- Monotonicity of `compactThickening` in both set and radius. -/
theorem compactThickening_mono {X : Type*} [PseudoMetricSpace X] {K₁ K₂ : Set X} {δ₁ δ₂ : ℝ}
    (hK : K₁ ⊆ K₂) (hδ : δ₁ ≤ δ₂) :
    compactThickening K₁ δ₁ ⊆ compactThickening K₂ δ₂ := fun _ ⟨k, hk, hle⟩ ↦
  ⟨k, hK hk, hle.trans hδ⟩

/-- The closed `δ`-thickening of a compact set is closed. -/
theorem isClosed_compactThickening_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) (δ : ℝ) : IsClosed (compactThickening K δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [isClosed_empty]
  have heq : compactThickening K δ = (fun t ↦ Metric.infDist t K) ⁻¹' Iic δ := by
    ext t; refine ⟨fun ⟨k, hk, hle⟩ ↦ (Metric.infDist_le_dist_of_mem hk).trans hle, fun hle ↦ ?_⟩
    obtain ⟨k, hk, hdist⟩ := hK.exists_infDist_eq_dist hKne t; exact ⟨k, hk, hdist ▸ hle⟩
  rw [heq]; exact isClosed_Iic.preimage (Metric.continuous_infDist_pt K)

/-- Any smaller thickening of a compact set inside a compact thickening is compact. -/
theorem isCompact_compactThickening_of_le {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂)
    (hcomp : IsCompact (compactThickening K δ₂)) : IsCompact (compactThickening K δ₁) :=
  hcomp.of_isClosed_subset (isClosed_compactThickening_of_isCompact hK δ₁)
    (compactThickening_mono Subset.rfl hle)

/-- Every compact subset of a locally compact metric space admits a compact `δ`-thickening for
some `δ > 0`. -/
theorem exists_isCompact_compactThickening {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) : ∃ δ > 0, IsCompact (compactThickening K δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  have hloc : ∀ k : K, ∃ (C : Set X) (r : ℝ), IsCompact C ∧ 0 < r ∧ Metric.ball k.1 r ⊆ C := by
    intro k; obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds k.1
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hCn; exact ⟨C, r, hCc, hr, hsub⟩
  choose C r hC_comp hr_pos hr_sub using hloc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun k : K ↦ Metric.ball k.1 (r k / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun k hk ↦ mem_iUnion.mpr ⟨⟨k, hk⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨k, hk⟩))⟩
  have hs_ne : s.Nonempty :=
    let ⟨_, hk⟩ := hKne; let ⟨k', hk', _⟩ := mem_iUnion₂.mp (hs hk); ⟨k', hk'⟩
  let δ : ℝ := s.inf' hs_ne fun k ↦ r k / 2
  refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦ half_pos (hr_pos k),
    (s.finite_toSet.isCompact_biUnion fun k _ ↦ hC_comp k).of_isClosed_subset
      (isClosed_compactThickening_of_isCompact hK δ) fun t ⟨k₀, hk₀, hdtk₀⟩ ↦ ?_⟩
  obtain ⟨k, hks, hkU⟩ := mem_iUnion₂.mp (hs hk₀)
  have hdt : dist t k.1 < r k := ((dist_triangle t k₀ k.1).trans_lt <| add_lt_add_of_le_of_lt
    (hdtk₀.trans (Finset.inf'_le _ hks)) (by simpa [Metric.mem_ball] using hkU)).trans_eq
      (add_halves (r k))
  exact mem_iUnion₂.mpr ⟨k, hks, hr_sub k (by simpa [Metric.mem_ball, dist_comm] using hdt)⟩

end CompactThickening

/-! ### 2. Operator-norm and weight-bound bridges -/

section WeightNormBridges

/-- Uniform boundedness of `‖(u i)⁻¹‖` is equivalent to a uniform positive lower bound on
`(u i).latticeWeight`. -/
theorem bddAbove_opNorm_inv_iff_exists_lower_bound_latticeWeight
    {ι X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (u : ι → LatticeEquiv C₀(X, ℝ)) :
    BddAbove (Set.range fun i ↦
        ‖((u i)⁻¹.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖) ↔
      ∃ m : ℝ, 0 < m ∧ ∀ (i : ι) (x : X), m ≤ (u i).latticeWeight x := by
  constructor
  · rintro ⟨M, hM⟩; let M' : ℝ := max M 1
    refine ⟨M'⁻¹, inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M 1)), fun i x ↦ ?_⟩
    have hpt : |(u i)⁻¹.latticeWeight ((u i).latticeHomeomorph x)| ≤ M' := by
      simpa only [Real.norm_eq_abs] using
        ((u i)⁻¹.latticeWeight.norm_coe_le_norm ((u i).latticeHomeomorph x)).trans
          ((u i)⁻¹.opNorm_eq_norm_latticeWeight ▸ (hM ⟨i, rfl⟩).trans (le_max_left M 1))
    rw [LatticeEquiv.latticeWeight_inv_apply, Homeomorph.symm_apply_apply,
      abs_of_pos (inv_pos.mpr ((u i).latticeWeight_pos x))] at hpt
    exact inv_le_of_inv_le₀ ((u i).latticeWeight_pos x) hpt
  · rintro ⟨m, hm, hweight⟩; refine ⟨m⁻¹, Set.forall_mem_range.mpr fun i ↦ ?_⟩
    rw [(u i)⁻¹.opNorm_eq_norm_latticeWeight]
    refine (BoundedContinuousFunction.norm_le (inv_nonneg.mpr hm.le)).mpr fun y ↦ ?_
    rw [LatticeEquiv.latticeWeight_inv_apply, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ((u i).latticeWeight_pos _))]
    exact inv_anti₀ hm (hweight i ((u i).latticeHomeomorph.symm y))

/-- Uniform boundedness of `‖u i‖` is equivalent to a uniform upper bound on
`(u i).latticeWeight`. -/
theorem bddAbove_opNorm_iff_exists_upper_bound_latticeWeight
    {ι X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (u : ι → LatticeEquiv C₀(X, ℝ)) :
    BddAbove (Set.range fun i ↦
        ‖((u i).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (x : X), (u i).latticeWeight x ≤ C := by
  constructor
  · rintro ⟨M, hM⟩; let C : ℝ := max M 1
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun i x ↦ ?_⟩
    exact (le_abs_self _).trans <| by
      simpa only [Real.norm_eq_abs] using ((u i).latticeWeight.norm_coe_le_norm x).trans
        ((u i).opNorm_eq_norm_latticeWeight ▸ (hM ⟨i, rfl⟩).trans (le_max_left M 1))
  · rintro ⟨C, hC, hweight⟩; refine ⟨C, Set.forall_mem_range.mpr fun i ↦ ?_⟩
    rw [(u i).opNorm_eq_norm_latticeWeight]
    refine (BoundedContinuousFunction.norm_le hC.le).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos ((u i).latticeWeight_pos x)]; exact hweight i x

/-- Every `T : LatticeIsometry C₀(X, ℝ)` has operator norm at most `1` on `C₀(X, ℝ)`. -/
theorem opNorm_toLatticeEquiv_le_one {X : Type*} [TopologicalSpace X]
    (T : LatticeIsometry C₀(X, ℝ)) :
    ‖((T.toLatticeEquiv).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    change ‖T f‖ ≤ 1 * ‖f‖; rw [T.norm_map f, one_mul]

end WeightNormBridges

/-! ### 3. Characterization of SOT convergence on `LatticeEquiv` and `LatticeIsometry` -/

section SOTCharacterization

variable {ι X : Type*} [MetricSpace X] [LocallyCompactSpace X] {l : Filter ι}

/-- Forward homeomorphism condition: SOT convergence `u → g` in `LatticeEquiv C₀(X, ℝ)` implies
uniform convergence `(u i).latticeHomeomorph → g.latticeHomeomorph` on every compact `K ⊆ X`. -/
theorem tendstoUniformlyOn_latticeHomeomorph_of_tendsto_sot
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (h : Tendsto u l (𝓝 g)) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hopen : ∀ x : K, ∃ (f : C₀(X, ℝ)) (η : ℝ) (U : Set X),
      0 < η ∧ IsOpen U ∧ x.1 ∈ U ∧
      (∀ w, w ∉ Metric.ball (g.latticeHomeomorph x.1) (ε / 2) → f w = 0) ∧
      (∀ z ∈ U, η < (g f) z ∧ dist (g.latticeHomeomorph z) (g.latticeHomeomorph x.1) < ε / 2) := by
    intro x
    obtain ⟨f, hfy, hf_supp, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen
      (Metric.isOpen_ball (x := g.latticeHomeomorph x.1) (ε := ε / 2))
      (Metric.mem_ball_self (half_pos hε))
    let η : ℝ := g.latticeWeight x.1 / 2
    refine ⟨f, η, {z : X | η < (g f) z} ∩
        g.latticeHomeomorph ⁻¹' Metric.ball (g.latticeHomeomorph x.1) (ε / 2),
      half_pos (g.latticeWeight_pos x.1),
      (isOpen_lt continuous_const (map_continuous (g f))).inter
        (Metric.isOpen_ball.preimage g.latticeHomeomorph.continuous),
      ⟨by change η < (g f) x.1; rw [g.apply_eq_latticeWeight_mul f x.1, hfy, mul_one]
          exact half_lt_self (g.latticeWeight_pos x.1), Metric.mem_ball_self (half_pos hε)⟩,
      hf_supp, fun z hz ↦ ⟨hz.1, by simpa only [mem_preimage, Metric.mem_ball] using hz.2⟩⟩
  choose f η U hη_pos hU_open hxU hf_supp hU_prop using hopen
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hev : ∀ᶠ i in l, ∀ x ∈ s, ‖u i (f x) - g (f x)‖ < η x :=
    (Filter.eventually_all_finset s).mpr fun x _ ↦ by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp ((LatticeEquiv.tendsto_sot_iff.mp h) (f x)) (η x) (hη_pos x)
  filter_upwards [hev] with i hi z hzK
  obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hs hzK)
  obtain ⟨hg_gt, hgz_ball⟩ := hU_prop x z hzx
  have hnorm_lt : |(u i (f x)) z - (g (f x)) z| < η x :=
    lt_of_le_of_lt (ZeroAtInftyContinuousMap.norm_coe_le_norm (u i (f x) - g (f x)) z) (hi x hxs)
  have hu_pos : 0 < (u i (f x)) z := by linarith [(abs_sub_lt_iff.mp hnorm_lt).2]
  rw [(u i).apply_eq_latticeWeight_mul (f x) z] at hu_pos
  have hui_ball : dist ((u i).latticeHomeomorph z) (g.latticeHomeomorph x.1) < ε / 2 := by
    by_contra hnot
    have hf_pos : 0 < (f x) ((u i).latticeHomeomorph z) :=
      pos_of_mul_pos_right hu_pos ((u i).latticeWeight_pos z).le
    linarith [hf_supp x ((u i).latticeHomeomorph z) (by simpa [Metric.mem_ball] using hnot)]
  linarith [dist_triangle_right (g.latticeHomeomorph z) ((u i).latticeHomeomorph z)
    (g.latticeHomeomorph x.1)]

/-- `T ↦ (T.latticeHomeomorph : C(X, X))` is continuous from SOT to the compact-open topology. -/
theorem continuous_latticeHomeomorph_toContinuousMap :
    Continuous (fun T : LatticeEquiv C₀(X, ℝ) ↦ (T.latticeHomeomorph : C(X, X))) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ hK ↦
      tendstoUniformlyOn_latticeHomeomorph_of_tendsto_sot tendsto_id hK

/-- `T ↦ (T.latticeHomeomorph : C(X, X))` on `LatticeIsometry C₀(X, ℝ)` is SOT-to-compact-open
continuous. -/
theorem continuous_latticeHomeomorph_toContinuousMap_isometry :
    Continuous (fun T : LatticeIsometry C₀(X, ℝ) ↦ (T.latticeHomeomorph : C(X, X))) :=
  continuous_latticeHomeomorph_toContinuousMap.comp LatticeIsometry.continuous_toLatticeEquiv

/-- `T ↦ (T.latticeHomeomorph.symm : C(X, X))` on `LatticeIsometry C₀(X, ℝ)` is
SOT-to-compact-open continuous. -/
theorem continuous_latticeHomeomorph_symm_toContinuousMap_isometry :
    Continuous (fun T : LatticeIsometry C₀(X, ℝ) ↦ (T.latticeHomeomorph.symm : C(X, X))) := by
  have hcomp : (fun T : LatticeIsometry C₀(X, ℝ) ↦ (T.latticeHomeomorph.symm : C(X, X))) =
      fun T : LatticeIsometry C₀(X, ℝ) ↦ (T⁻¹.latticeHomeomorph : C(X, X)) := by ext T x; simp
  rw [hcomp]; exact continuous_latticeHomeomorph_toContinuousMap_isometry.comp continuous_inv

/-- Forward weight condition: SOT convergence `u → g` in `LatticeEquiv C₀(X, ℝ)` implies uniform
convergence `(u i).latticeWeight → g.latticeWeight` on every compact `K ⊆ X`. -/
theorem tendstoUniformlyOn_latticeWeight_of_tendsto_sot
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (h : Tendsto u l (𝓝 g)) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x ↦ (u i).latticeWeight x) g.latticeWeight l K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  obtain ⟨ε, hε, hLε⟩ :=
    exists_isCompact_compactThickening (hK.image g.latticeHomeomorph.continuous)
  obtain ⟨f, hf1, -, -⟩ := ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
    hLε isOpen_univ (subset_univ _)
  filter_upwards [Metric.tendsto_nhds.mp ((LatticeEquiv.tendsto_sot_iff.mp h) f) δ hδ,
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_latticeHomeomorph_of_tendsto_sot h hK) ε hε] with i hi_norm hi_φ t htK
  have hfg : g f t = g.latticeWeight t := by
    rw [g.apply_eq_latticeWeight_mul,
      hf1 (subset_compactThickening hε.le (mem_image_of_mem _ htK)), Pi.one_apply, mul_one]
  have hfu : u i f t = (u i).latticeWeight t := by
    rw [(u i).apply_eq_latticeWeight_mul, hf1 ⟨g.latticeHomeomorph t, mem_image_of_mem _ htK,
      by simpa only [dist_comm] using (hi_φ t htK).le⟩, Pi.one_apply, mul_one]
  rw [Real.dist_eq, abs_sub_comm, ← hfg, ← hfu]
  exact lt_of_le_of_lt (ZeroAtInftyContinuousMap.norm_coe_le_norm (u i f - g f) t)
    (by simpa only [dist_eq_norm] using hi_norm)

/-- `T ↦ (T.latticeWeight : C(X, ℝ))` is continuous from SOT to the compact-open topology. -/
theorem continuous_latticeWeight_toContinuousMap :
    Continuous (fun T : LatticeEquiv C₀(X, ℝ) ↦ (T.latticeWeight : C(X, ℝ))) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ hK ↦
      tendstoUniformlyOn_latticeWeight_of_tendsto_sot tendsto_id hK

/-- Forward inverse-thickening condition: if `u → g` in SOT and `((u i)⁻¹)` is uniformly
operator-norm bounded, then `(u i).latticeHomeomorph.symm '' K` eventually lies in the
`ε`-thickening of `g.latticeHomeomorph.symm '' K`. -/
theorem compactThickening_symm_of_tendsto_sot
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (h : Tendsto u l (𝓝 g))
    (hinv : BddAbove (Set.range fun i ↦
      ‖((u i)⁻¹.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (u i).latticeHomeomorph.symm '' K ⊆
        compactThickening (g.latticeHomeomorph.symm '' K) ε := by
  obtain ⟨m, hm_pos, hm_all⟩ := (bddAbove_opNorm_inv_iff_exists_lower_bound_latticeWeight u).mp hinv
  let W : Set X :=
    g.latticeHomeomorph.symm ⁻¹' (⋃ ℓ ∈ g.latticeHomeomorph.symm '' K, Metric.ball ℓ ε)
  have hKW : K ⊆ W := fun t ht ↦ mem_iUnion₂.mpr
    ⟨g.latticeHomeomorph.symm t, mem_image_of_mem _ ht, Metric.mem_ball_self hε⟩
  obtain ⟨f, hfK, hf_supp, -⟩ := ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
    hK ((isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).preimage
      g.latticeHomeomorph.symm.continuous) hKW
  filter_upwards [(Metric.tendsto_nhds.mp ((LatticeEquiv.tendsto_sot_iff.mp h) f)) m hm_pos] with
    i hi_norm y hy
  rw [dist_eq_norm] at hi_norm; obtain ⟨t, htK, rfl⟩ := hy; by_contra hy_not
  have hgy_notW : g.latticeHomeomorph ((u i).latticeHomeomorph.symm t) ∉ W := by
    simp only [W, mem_preimage, Homeomorph.symm_apply_apply]
    intro hyV; obtain ⟨ℓ, hℓ, hb⟩ := mem_iUnion₂.mp hyV
    exact hy_not ⟨ℓ, hℓ, (Metric.mem_ball.mp hb).le⟩
  have hgf_zero : (g f) ((u i).latticeHomeomorph.symm t) = 0 := by
    rw [g.apply_eq_latticeWeight_mul,
      Function.notMem_support.mp fun hsupp ↦ hgy_notW (hf_supp hsupp), mul_zero]
  have huf_ge : m ≤ (u i f) ((u i).latticeHomeomorph.symm t) := by
    rw [(u i).apply_eq_latticeWeight_mul, Homeomorph.apply_symm_apply, hfK htK, Pi.one_apply,
      mul_one]; exact hm_all i _
  have hnorm_le := ZeroAtInftyContinuousMap.norm_coe_le_norm (u i f - g f)
    ((u i).latticeHomeomorph.symm t)
  change |(u i f) ((u i).latticeHomeomorph.symm t) -
    (g f) ((u i).latticeHomeomorph.symm t)| ≤ ‖u i f - g f‖ at hnorm_le
  rw [hgf_zero, sub_zero, abs_of_nonneg (hm_pos.le.trans huf_ge)] at hnorm_le
  linarith

/-- Sequence specialization of `compactThickening_symm_of_tendsto_sot` giving an index bound `N`
and `dist` witness in `K`. -/
theorem compactThickening_symm_of_tendsto_sot_atTop
    {g_n : ℕ → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (h : Tendsto g_n atTop (𝓝 g))
    (hinv : BddAbove (Set.range fun n ↦
      ‖((g_n n)⁻¹.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ K,
      ∃ k ∈ K, dist ((g_n n).latticeHomeomorph.symm t) (g.latticeHomeomorph.symm k) ≤ ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (compactThickening_symm_of_tendsto_sot h hinv hK hε)
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  obtain ⟨_, ⟨k, hkK, rfl⟩, hdist⟩ := hN n hn (mem_image_of_mem _ ht); exact ⟨k, hkK, hdist⟩

/-- Backward SOT convergence criterion from uniform convergence of homeomorphisms and weights on
compacts and inverse compact thickening, under a uniform operator-norm bound on `u`. -/
theorem tendsto_sot_of_uniformOn_latticeHomeomorph_weight_symm
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (hbdd : BddAbove (Set.range fun i ↦
      ‖((u i).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖))
    (hφ : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K)
    (ha : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun i x ↦ (u i).latticeWeight x) g.latticeWeight l K)
    (hsymm : ∀ K : Set X, IsCompact K → ∀ ε > 0,
      ∀ᶠ i in l,
        (u i).latticeHomeomorph.symm '' K ⊆
          compactThickening (g.latticeHomeomorph.symm '' K) ε) :
    Tendsto u l (𝓝 g) := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  let M : ℝ := max (max C₀ ‖(g.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_g : ‖(g.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤ M :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hM_u : ∀ i, ‖((u i).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ ≤ M := fun i ↦
    (hC₀ ⟨i, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  rw [LatticeEquiv.tendsto_sot_iff]; intro f; rw [Metric.tendsto_nhds]; intro η hη
  have h_cc : ∀ f₀ : C_c(X, ℝ), ∀ ε > 0,
      ∀ᶠ i in l, ‖u i f₀.toZeroAtInfty - g f₀.toZeroAtInfty‖ < ε := by
    intro f₀ ε hε; let K : Set X := tsupport (f₀ : X → ℝ); let f₀C := f₀.toZeroAtInfty
    obtain ⟨r, hr_pos, hr_comp⟩ := exists_isCompact_compactThickening
      (f₀.hasCompactSupport.image g.latticeHomeomorph.symm.continuous)
    let L' : Set X := compactThickening (g.latticeHomeomorph.symm '' K) r
    let η₁ : ℝ := ε / (3 * M); let η₂ : ℝ := ε / (3 * (‖f₀C‖ + 1))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous f₀C) η₁ (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hφ L' hr_comp) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp (ha L' hr_comp) η₂ (by positivity),
      hsymm K f₀.hasCompactSupport r hr_pos] with i hiφ hia hisymm
    have hi_w : ∀ t : X, |(u i).latticeWeight t| ≤ M := fun t ↦ by
      have hn : ‖(u i).latticeWeight‖ ≤ M := (u i).opNorm_eq_norm_latticeWeight ▸ hM_u i
      simpa only [Real.norm_eq_abs] using ((u i).latticeWeight.norm_coe_le_norm t).trans hn
    refine lt_of_le_of_lt
      ((ZeroAtInftyContinuousMap.norm_le (by positivity : 0 ≤ 2 * ε / 3)).mpr fun t ↦ ?_)
      (by linarith)
    change |(u i f₀C) t - (g f₀C) t| ≤ 2 * ε / 3
    rw [(u i).apply_eq_latticeWeight_mul, g.apply_eq_latticeWeight_mul]
    by_cases htL' : t ∈ L'
    · have hsplit : (u i).latticeWeight t * f₀C ((u i).latticeHomeomorph t) -
            g.latticeWeight t * f₀C (g.latticeHomeomorph t) =
          (u i).latticeWeight t *
              (f₀C ((u i).latticeHomeomorph t) - f₀C (g.latticeHomeomorph t)) +
            ((u i).latticeWeight t - g.latticeWeight t) * f₀C (g.latticeHomeomorph t) := by ring
      have h1 : |(u i).latticeWeight t| *
          |f₀C ((u i).latticeHomeomorph t) - f₀C (g.latticeHomeomorph t)| ≤ ε / 3 :=
        (mul_le_mul (hi_w t) (hδ (by rw [dist_comm]; exact hiφ t htL')).le
          (abs_nonneg _) hM_pos.le).trans_eq (by dsimp [η₁]; field_simp)
      have h2 : |(u i).latticeWeight t - g.latticeWeight t| *
          |f₀C (g.latticeHomeomorph t)| ≤ ε / 3 := by
        have hw : |(u i).latticeWeight t - g.latticeWeight t| ≤ η₂ := by
          simpa only [Real.dist_eq, abs_sub_comm] using (hia t htL').le
        have hf_bd : |f₀C (g.latticeHomeomorph t)| ≤ ‖f₀C‖ + 1 :=
          le_trans (by simpa only [Real.norm_eq_abs] using
            ZeroAtInftyContinuousMap.norm_coe_le_norm f₀C (g.latticeHomeomorph t))
            (by linarith)
        exact (mul_le_mul hw hf_bd (abs_nonneg _) (by positivity)).trans_eq
          (by dsimp [η₂]; field_simp)
      have htri : |(u i).latticeWeight t * f₀C ((u i).latticeHomeomorph t) -
          g.latticeWeight t * f₀C (g.latticeHomeomorph t)| ≤ _ :=
        hsplit ▸ (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      linarith
    · have hgu : g.latticeHomeomorph t ∉ K := fun hm ↦ htL' <| subset_compactThickening hr_pos.le
        ⟨g.latticeHomeomorph t, hm, Homeomorph.symm_apply_apply _ _⟩
      have huu : (u i).latticeHomeomorph t ∉ K := fun hm ↦ htL' <|
        hisymm ⟨(u i).latticeHomeomorph t, hm, Homeomorph.symm_apply_apply _ _⟩
      change |(u i).latticeWeight t * f₀ ((u i).latticeHomeomorph t) -
          g.latticeWeight t * f₀ (g.latticeHomeomorph t)| ≤ 2 * ε / 3
      rw [image_eq_zero_of_notMem_tsupport huu, image_eq_zero_of_notMem_tsupport hgu,
        mul_zero, mul_zero, sub_zero, abs_zero]; positivity
  obtain ⟨f₀, hf₀⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := X) (E := ℝ))
    f (η / (3 * M)) (by positivity)
  have hM_dist : M * ‖f - f₀.toZeroAtInfty‖ < η / 3 :=
    (mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm, norm_sub_rev] using hf₀)
      hM_pos).trans_eq (by field_simp)
  filter_upwards [h_cc f₀ (η / 3) (by positivity)] with i hi_f₀
  rw [dist_eq_norm]
  have h1 : ‖u i (f - f₀.toZeroAtInfty)‖ < η / 3 :=
    ((u i).toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm _).trans_lt <|
      (mul_le_mul_of_nonneg_right (hM_u i) (norm_nonneg _)).trans_lt hM_dist
  have h2 : ‖g (f - f₀.toZeroAtInfty)‖ < η / 3 :=
    (g.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm _).trans_lt <|
      (mul_le_mul_of_nonneg_right hM_g (norm_nonneg _)).trans_lt hM_dist
  have hnorm : ‖u i f - g f‖ ≤ ‖u i (f - f₀.toZeroAtInfty)‖ +
      ‖u i f₀.toZeroAtInfty - g f₀.toZeroAtInfty‖ + ‖g (f - f₀.toZeroAtInfty)‖ := by
    have hsplit : u i f - g f = u i (f - f₀.toZeroAtInfty) +
        (u i f₀.toZeroAtInfty - g f₀.toZeroAtInfty) - g (f - f₀.toZeroAtInfty) := by
      simp only [map_sub]; abel
    rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- When `((u i).latticeHomeomorph.symm)` is locally equicontinuous, uniform convergence
`(u i).latticeHomeomorph → g.latticeHomeomorph` on compacts upgrades to uniform convergence of
`(u i).latticeHomeomorph.symm → g.latticeHomeomorph.symm` on compacts. -/
theorem tendstoUniformlyOn_latticeHomeomorph_symm_of_isLocallyEquicontinuous_inv
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (heq : IsLocallyEquicontinuous (fun i ↦ ((u i).latticeHomeomorph.symm : X → X)))
    (hφ : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K)
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph.symm x)
      g.latticeHomeomorph.symm l K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨ρ, hρ_pos, hKρ_comp⟩ := exists_isCompact_compactThickening hK
  obtain ⟨δ, hδ_pos, hδ⟩ := isLocallyEquicontinuous_iff_metric.mp heq
    (compactThickening K ρ) hKρ_comp ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hφ (g.latticeHomeomorph.symm '' K) (hK.image g.latticeHomeomorph.symm.continuous))
      (min ρ δ) (lt_min hρ_pos hδ_pos)] with i hi t htK
  have hdist_lt : dist t ((u i).latticeHomeomorph (g.latticeHomeomorph.symm t)) < min ρ δ := by
    simpa only [Homeomorph.apply_symm_apply] using
      hi (g.latticeHomeomorph.symm t) (mem_image_of_mem _ htK)
  have hu_mem : (u i).latticeHomeomorph (g.latticeHomeomorph.symm t) ∈ compactThickening K ρ :=
    ⟨t, htK, by simpa only [dist_comm] using (hdist_lt.trans_le (min_le_left ρ δ)).le⟩
  rw [dist_comm]
  simpa only [Homeomorph.symm_apply_apply] using hδ t (subset_compactThickening hρ_pos.le htK)
    ((u i).latticeHomeomorph (g.latticeHomeomorph.symm t)) hu_mem
    (hdist_lt.trans_le (min_le_right ρ δ)) i

/-- Local equicontinuity of `((u i).latticeHomeomorph.symm)` and uniform convergence of
`(u i).latticeHomeomorph` on compacts imply the inverse compact-thickening condition. -/
theorem symm_thickening_of_isLocallyEquicontinuous_inv
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (heq : IsLocallyEquicontinuous (fun i ↦ ((u i).latticeHomeomorph.symm : X → X)))
    (hφ : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (u i).latticeHomeomorph.symm '' K ⊆ compactThickening (g.latticeHomeomorph.symm '' K) ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_latticeHomeomorph_symm_of_isLocallyEquicontinuous_inv heq hφ hK)
    ε hε] with i hi y hy
  obtain ⟨t, htK, rfl⟩ := hy
  exact ⟨g.latticeHomeomorph.symm t, mem_image_of_mem _ htK,
    by simpa only [dist_comm] using (hi t htK).le⟩

/-- Full characterization of SOT convergence for norm- and inverse-norm-bounded families in
`LatticeEquiv C₀(X, ℝ)`. -/
theorem tendsto_sot_iff_latticeEquiv
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (hbdd : BddAbove (Set.range fun i ↦
      ‖((u i).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖))
    (hinv : BddAbove (Set.range fun i ↦
      ‖((u i)⁻¹.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖)) :
    Tendsto u l (𝓝 g) ↔
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K) ∧
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeWeight x) g.latticeWeight l K) ∧
      (∀ K : Set X, IsCompact K → ∀ ε > 0,
        ∀ᶠ i in l, (u i).latticeHomeomorph.symm '' K ⊆
          compactThickening (g.latticeHomeomorph.symm '' K) ε) :=
  ⟨fun h ↦ ⟨fun _ hK ↦ tendstoUniformlyOn_latticeHomeomorph_of_tendsto_sot h hK,
      fun _ hK ↦ tendstoUniformlyOn_latticeWeight_of_tendsto_sot h hK,
      fun _ hK _ hε ↦ compactThickening_symm_of_tendsto_sot h hinv hK hε⟩,
    fun ⟨hφ, ha, hsymm⟩ ↦
      tendsto_sot_of_uniformOn_latticeHomeomorph_weight_symm hbdd hφ ha hsymm⟩

/-- Repaired characterization of SOT convergence in `LatticeEquiv C₀(X, ℝ)` when
`((u i).latticeHomeomorph.symm)` is locally equicontinuous: requires a uniform operator-norm
bound on `u` together with uniform convergence of homeomorphisms and weights on compacts. -/
theorem tendsto_sot_iff_of_isLocallyEquicontinuous_inv
    {u : ι → LatticeEquiv C₀(X, ℝ)} {g : LatticeEquiv C₀(X, ℝ)}
    (hbdd : BddAbove (Set.range fun i ↦
      ‖((u i).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖))
    (heq : IsLocallyEquicontinuous (fun i ↦ ((u i).latticeHomeomorph.symm : X → X))) :
    Tendsto u l (𝓝 g) ↔
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K) ∧
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeWeight x) g.latticeWeight l K) :=
  ⟨fun h ↦ ⟨fun _ hK ↦ tendstoUniformlyOn_latticeHomeomorph_of_tendsto_sot h hK,
      fun _ hK ↦ tendstoUniformlyOn_latticeWeight_of_tendsto_sot h hK⟩,
    fun ⟨hφ, ha⟩ ↦ tendsto_sot_of_uniformOn_latticeHomeomorph_weight_symm hbdd hφ ha
      fun _ hK _ hε ↦ symm_thickening_of_isLocallyEquicontinuous_inv heq hφ hK hε⟩

/-- Characterization of SOT convergence in `LatticeIsometry C₀(X, ℝ)`. -/
theorem tendsto_sot_iff_latticeIsometry
    {u : ι → LatticeIsometry C₀(X, ℝ)} {g : LatticeIsometry C₀(X, ℝ)} :
    Tendsto u l (𝓝 g) ↔
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K) ∧
      (∀ K : Set X, IsCompact K → ∀ ε > 0,
        ∀ᶠ i in l, (u i).latticeHomeomorph.symm '' K ⊆
          compactThickening (g.latticeHomeomorph.symm '' K) ε) := by
  rw [LatticeIsometry.isEmbedding_toLatticeEquiv.tendsto_nhds_iff]
  change Tendsto (fun i ↦ (u i).toLatticeEquiv) l (𝓝 g.toLatticeEquiv) ↔ _
  rw [tendsto_sot_iff_latticeEquiv ⟨1, Set.forall_mem_range.mpr fun i ↦
        opNorm_toLatticeEquiv_le_one (u i)⟩
      ⟨1, Set.forall_mem_range.mpr fun i ↦ by
        simpa only [← MonoidHom.map_inv] using opNorm_toLatticeEquiv_le_one (u i)⁻¹⟩]
  have ha : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun i x ↦ (u i).toLatticeEquiv.latticeWeight x)
        g.toLatticeEquiv.latticeWeight l K := fun K _ ↦ by
    simp only [LatticeIsometry.latticeWeight_toLatticeEquiv, FunLike.coe_one, Pi.one_apply]
    change TendstoUniformlyOn (fun _ _ ↦ (1 : ℝ)) (1 : X → ℝ) l K
    rw [Pi.one_def]; exact (tendsto_const_nhds (x := (1 : ℝ))).tendstoUniformlyOn_const K
  simp only [LatticeIsometry.latticeHomeomorph_toLatticeEquiv]
  exact ⟨fun ⟨hφ, _, hsymm⟩ ↦ ⟨hφ, hsymm⟩, fun ⟨hφ, hsymm⟩ ↦ ⟨hφ, ha, hsymm⟩⟩

/-- When `((u i).latticeHomeomorph.symm)` is locally equicontinuous, SOT convergence in
`LatticeIsometry C₀(X, ℝ)` coincides with uniform convergence of `(u i).latticeHomeomorph` on
every compact subset `K ⊆ X`. -/
theorem tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv
    {u : ι → LatticeIsometry C₀(X, ℝ)} {g : LatticeIsometry C₀(X, ℝ)}
    (heq : IsLocallyEquicontinuous (fun i ↦ ((u i).latticeHomeomorph.symm : X → X))) :
    Tendsto u l (𝓝 g) ↔
      ∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (u i).latticeHomeomorph x) g.latticeHomeomorph l K := by
  rw [tendsto_sot_iff_latticeIsometry]
  exact ⟨fun h ↦ h.1, fun hφ ↦ ⟨hφ, fun K hK ε hε ↦ symm_thickening_of_isLocallyEquicontinuous_inv
    (u := fun i ↦ (u i).toLatticeEquiv) (g := g.toLatticeEquiv) heq hφ hK hε⟩⟩

/-- Sequence specialization of `tendsto_sot_iff_latticeIsometry` using explicit `N` bounds. -/
theorem tendsto_sot_iff_latticeIsometry_atTop
    {g_n : ℕ → LatticeIsometry C₀(X, ℝ)} {g : LatticeIsometry C₀(X, ℝ)} :
    Tendsto g_n atTop (𝓝 g) ↔
      (∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun n x ↦ (g_n n).latticeHomeomorph x) g.latticeHomeomorph atTop K) ∧
      (∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ K,
        ∃ k ∈ K, dist ((g_n n).latticeHomeomorph.symm t) (g.latticeHomeomorph.symm k) ≤ ε) := by
  rw [tendsto_sot_iff_latticeIsometry]
  refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦ forall₂_congr fun ε _ ↦ ?_
  simp only [Filter.eventually_atTop, Set.subset_def, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_compactThickening_iff]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn t ht ↦ let ⟨_, ⟨k, hk, rfl⟩, hd⟩ := hN n hn t ht; ⟨k, hk, hd⟩⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun n hn t ht ↦ let ⟨k, hk, hd⟩ := hN n hn t ht; ⟨_, ⟨k, hk, rfl⟩, hd⟩⟩⟩

/-- Sequence specialization of `tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv`. -/
theorem tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv_atTop
    {g_n : ℕ → LatticeIsometry C₀(X, ℝ)} {g : LatticeIsometry C₀(X, ℝ)}
    (heq : IsLocallyEquicontinuous (fun n ↦ ((g_n n).latticeHomeomorph.symm : X → X))) :
    Tendsto g_n atTop (𝓝 g) ↔
      ∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun n x ↦ (g_n n).latticeHomeomorph x) g.latticeHomeomorph atTop K :=
  tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv heq

end SOTCharacterization

/-! ### 4. Necessity of local equicontinuity of inverses -/

section EquicontinuousRequired

/-- Point carrier `(ℕ ∪ {∞}) ⊔ (ℕ × ℕ)` witnessing that uniform convergence of homeomorphisms on
compact sets does not imply SOT convergence without local equicontinuity of the inverses. -/
inductive EquicontinuousRequiredPoint : Type
  | inl : WithTop ℕ → EquicontinuousRequiredPoint
  | inr : ℕ × ℕ → EquicontinuousRequiredPoint
  deriving DecidableEq

namespace EquicontinuousRequiredPoint

/-- Canonical equivalence with `(WithTop ℕ) ⊕ (ℕ × ℕ)`. -/
def equivSum : EquicontinuousRequiredPoint ≃ (WithTop ℕ) ⊕ (ℕ × ℕ) where
  toFun | inl x => Sum.inl x | inr a => Sum.inr a
  invFun | Sum.inl x => inl x | Sum.inr a => inr a
  left_inv | inl _ => rfl | inr _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

lemma withTop_nat_cases {P : WithTop ℕ → Prop} (ht : P ⊤) (hc : ∀ k : ℕ, P k) :
    ∀ x : WithTop ℕ, P x | none => ht | some k => hc k

/-- Dyadic ultrametric radial weight on `WithTop ℕ`, taking `⊤ ↦ 0` and `(n : ℕ) ↦ 2⁻¹ ^ n`. -/
noncomputable def withTopPowHalf : WithTop ℕ → ℝ | ⊤ => 0 | (n : ℕ) => (2 : ℝ)⁻¹ ^ n

lemma withTopPowHalf_nonneg (x : WithTop ℕ) : 0 ≤ withTopPowHalf x := by
  cases x <;> simp [withTopPowHalf]

lemma withTopPowHalf_le_one (x : WithTop ℕ) : withTopPowHalf x ≤ 1 := by
  cases x <;> [norm_num [withTopPowHalf]; exact pow_le_one₀ (by positivity) (by norm_num)]

lemma withTopPowHalf_antitone : Antitone withTopPowHalf := fun x y hxy ↦ by
  cases x with
  | top => simp [top_unique hxy]
  | coe _ => cases y with
    | top => exact withTopPowHalf_nonneg _
    | coe _ => exact pow_le_pow_of_le_one (by positivity) (by norm_num) (WithTop.coe_le_coe.mp hxy)

/-- Ultrametric distance function on `EquicontinuousRequiredPoint`. -/
noncomputable def distFn : EquicontinuousRequiredPoint → EquicontinuousRequiredPoint → ℝ
  | inl x, inl y => if x = y then 0 else withTopPowHalf (min x y)
  | inr a, inr b => if a = b then 0 else 1
  | _, _ => 1

lemma distFn_nonneg (p q : EquicontinuousRequiredPoint) : 0 ≤ distFn p q := by
  cases p <;> cases q <;> simp [distFn]; all_goals split_ifs <;> simp [withTopPowHalf_nonneg]

lemma distFn_le_one (p q : EquicontinuousRequiredPoint) : distFn p q ≤ 1 := by
  cases p <;> cases q <;> simp [distFn]; all_goals split_ifs <;> simp [withTopPowHalf_le_one]

lemma distFn_ultrametric (p q r : EquicontinuousRequiredPoint) :
    distFn p r ≤ max (distFn p q) (distFn q r) := by
  by_cases hpr : p = r
  · subst hpr; have h0 : distFn p p = 0 := by cases p <;> simp [distFn]
    rw [h0]; exact le_max_of_le_left (distFn_nonneg p q)
  by_cases hpq : p = q
  · subst hpq; exact le_max_right _ _
  by_cases hqr : q = r
  · subst hqr; exact le_max_left _ _
  cases p with
  | inr a =>
    refine (distFn_le_one _ _).trans (le_max_of_le_left ?_)
    cases q with
    | inl _ => rfl
    | inr b => simp [distFn, show a ≠ b from fun h ↦ hpq (by simp [h])]
  | inl x => cases q with
    | inr _ => exact (distFn_le_one _ _).trans (le_max_of_le_left (by simp [distFn]))
    | inl y => cases r with
      | inr _ => exact (distFn_le_one _ _).trans (le_max_of_le_right (by simp [distFn]))
      | inl z =>
        simp only [distFn, show x ≠ z from fun h ↦ hpr (by simp [h]),
          show x ≠ y from fun h ↦ hpq (by simp [h]), show y ≠ z from fun h ↦ hqr (by simp [h]),
          ↓reduceIte]
        have hmin : min (min x y) (min y z) ≤ min x z := le_min
          ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
        rcases le_total (min x y) (min y z) with h | h
        · exact (withTopPowHalf_antitone (min_eq_left h ▸ hmin)).trans (le_max_left _ _)
        · exact (withTopPowHalf_antitone (min_eq_right h ▸ hmin)).trans (le_max_right _ _)

lemma eq_of_distFn_eq_zero {p q : EquicontinuousRequiredPoint} (h : distFn p q = 0) : p = q := by
  by_contra hne; cases p <;> cases q <;> simp only [distFn] at h
  case inl.inl x y =>
    have hxy : x ≠ y := fun h0 ↦ hne (by simp [h0]); simp only [hxy, ↓reduceIte] at h
    cases x <;> cases y <;>
      simp only [← WithTop.coe_min, withTopPowHalf, min_top_left, min_top_right] at h
    · exact hxy rfl
    all_goals exact absurd h (by positivity)
  case inr.inr a b => simp [show a ≠ b from fun h0 ↦ hne (by simp [h0])] at h
  all_goals norm_num at h

/-- Ultrametric `MetricSpace` structure on `EquicontinuousRequiredPoint`. -/
noncomputable instance instMetricSpace : MetricSpace EquicontinuousRequiredPoint where
  dist := distFn
  dist_self p := by cases p <;> simp [distFn]
  dist_comm p q := by cases p <;> cases q <;> simp [distFn, min_comm, eq_comm]
  dist_triangle p q r :=
    (distFn_ultrametric p q r).trans (max_le_add_of_nonneg (distFn_nonneg p q) (distFn_nonneg q r))
  eq_of_dist_eq_zero := eq_of_distFn_eq_zero

@[simp] theorem dist_inl_coe_inl_coe {m n : ℕ} (hmn : m ≠ n) :
    dist (inl m) (inl n) = (2 : ℝ)⁻¹ ^ min m n := by
  change distFn (inl (WithTop.some m)) (inl (WithTop.some n)) = _
  have hne : WithTop.some m ≠ WithTop.some n := by simpa only [ne_eq, WithTop.coe_inj] using hmn
  simp only [distFn, hne, ↓reduceIte]; rw [← WithTop.coe_min]; rfl

@[simp] theorem dist_inl_coe_inl_top (m : ℕ) : dist (inl m) (inl ⊤) = (2 : ℝ)⁻¹ ^ m := by
  change distFn (inl (WithTop.some m)) (inl ⊤) = _
  simp only [distFn, WithTop.coe_ne_top, ↓reduceIte, min_top_right]; rfl

@[simp] theorem dist_inl_top_inl_coe (m : ℕ) :
    dist (inl ⊤) (inl m) = (2 : ℝ)⁻¹ ^ m := by rw [dist_comm, dist_inl_coe_inl_top]

@[simp] theorem dist_inl_inr (x : WithTop ℕ) (a : ℕ × ℕ) : dist (inl x) (inr a) = 1 := rfl
@[simp] theorem dist_inr_inl (a : ℕ × ℕ) (x : WithTop ℕ) : dist (inr a) (inl x) = 1 := rfl
@[simp] theorem dist_inr_inr_of_ne {a b : ℕ × ℕ} (hab : a ≠ b) :
    dist (inr a) (inr b) = 1 := by change distFn (inr a) (inr b) = 1; simp [distFn, hab]

lemma lt_of_pow_half_lt {M k : ℕ} (h : (2 : ℝ)⁻¹ ^ k < (2 : ℝ)⁻¹ ^ M) : M < k := by
  by_contra hle
  exact absurd h (not_lt.mpr (pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hle)))

/-- Every point `inr a` is isolated in `EquicontinuousRequiredPoint`. -/
theorem isOpen_singleton_inr (a : ℕ × ℕ) : IsOpen ({inr a} : Set EquicontinuousRequiredPoint) := by
  have hball : Metric.ball (inr a) (1 / 2) = {inr a} := by
    ext p; simp only [Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ by subst h; norm_num⟩
    cases p with
    | inl x => linarith [dist_inl_inr x a]
    | inr b => by_contra hba; linarith [dist_inr_inr_of_ne (fun h ↦ hba (congrArg inr h))]
  rw [← hball]; exact Metric.isOpen_ball

/-- Every finite point `inl k` is isolated in `EquicontinuousRequiredPoint`. -/
theorem isOpen_singleton_inl_coe (k : ℕ) :
    IsOpen ({inl k} : Set EquicontinuousRequiredPoint) := by
  have hball : Metric.ball (inl k) ((2 : ℝ)⁻¹ ^ (k + 1)) = {inl k} := by
    ext p; simp only [Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ by subst h; rw [dist_self]; positivity⟩
    have hlt : (2 : ℝ)⁻¹ ^ (k + 1) < (2 : ℝ)⁻¹ ^ k :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)
    cases p with
    | inr a =>
      have : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith [dist_inr_inl a k]
    | inl x => induction x using withTop_nat_cases with
      | ht => linarith [dist_inl_top_inl_coe k]
      | hc m =>
        by_contra hne; rw [dist_inl_coe_inl_coe (fun h ↦ hne (by simp [h]))] at hp
        have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ min m k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (min_le_right m k); linarith
  rw [← hball]; exact Metric.isOpen_ball

/-- `Set.range inl` is open in `EquicontinuousRequiredPoint`. -/
theorem isOpen_range_inl : IsOpen (Set.range inl) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨x, rfl⟩; refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
  cases q with
  | inl y => exact ⟨y, rfl⟩
  | inr a => rw [Metric.mem_ball, dist_inr_inl] at hq; linarith

/-- `Set.range inl` is compact in `EquicontinuousRequiredPoint`. -/
theorem isCompact_range_inl : IsCompact (Set.range inl) := by
  rw [isCompact_iff_finite_subcover]; classical
  intro α U hUo hc
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hc ⟨⊤, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hUo i₀).mem_nhds hi₀)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  choose i_fin hi_fin using fun k : Fin N ↦ mem_iUnion.mp (hc ⟨k.1, rfl⟩)
  refine ⟨insert i₀ (Finset.univ.image i_fin), fun p ⟨x, hx⟩ ↦ ?_⟩
  subst hx; induction x using withTop_nat_cases with
  | ht => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  | hc k =>
    by_cases hk : k < N
    · exact mem_iUnion₂.mpr ⟨i_fin ⟨k, hk⟩,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hi_fin ⟨k, hk⟩⟩
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hball <| Metric.mem_ball.mpr <| by
        rw [dist_inl_coe_inl_top]
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hk)).trans_lt hN⟩

/-- `EquicontinuousRequiredPoint` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace EquicontinuousRequiredPoint := by
  refine ⟨fun p n hn ↦ ?_⟩
  cases p with
  | inr a => exact ⟨{inr a}, (isOpen_singleton_inr a).mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩
  | inl x => induction x using withTop_nat_cases with
    | ht =>
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hε one_half_pos)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨Metric.closedBall (inl ⊤) ((2 : ℝ)⁻¹ ^ N),
        Metric.closedBall_mem_nhds _ (by positivity),
        (Metric.closedBall_subset_ball (hN.trans_le (min_le_left _ _))).trans hball,
        isCompact_range_inl.of_isClosed_subset Metric.isClosed_closedBall fun q hq ↦ ?_⟩
      cases q with
      | inl y => exact ⟨y, rfl⟩
      | inr a =>
        exact absurd ((Metric.mem_closedBall.mp hq).trans_lt (hN.trans_le (min_le_right _ _)))
          (not_lt.mpr (by rw [dist_inr_inl]; norm_num))
    | hc k => exact ⟨{inl k}, (isOpen_singleton_inl_coe k).mem_nhds rfl,
        Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩

/-- Every compact subset of `EquicontinuousRequiredPoint` avoids `inr (i, j)` for large `i`. -/
theorem exists_nat_forall_ge_notMem_inr_of_isCompact
    {K : Set EquicontinuousRequiredPoint} (hK : IsCompact K) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ j : ℕ, inr (i, j) ∉ K := by
  let U : Option (ℕ × ℕ) → Set EquicontinuousRequiredPoint
    | none => Set.range inl | some a => {inr a}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun o ↦ by cases o <;> [exact isOpen_range_inl; exact isOpen_singleton_inr _])
    fun p _ ↦ by
      cases p <;> [exact mem_iUnion.mpr ⟨none, _, rfl⟩; exact mem_iUnion.mpr ⟨some _, rfl⟩]
  let idxFin : Finset ℕ := s.image fun o ↦ match o with | none => 0 | some a => a.1 + 1
  refine ⟨idxFin.sup id + 1, fun i hi j hinr ↦ ?_⟩
  obtain ⟨o, hos, ho_mem⟩ := mem_iUnion₂.mp (hs hinr)
  cases o with
  | none => obtain ⟨_, hx⟩ := ho_mem; cases hx
  | some a =>
    obtain rfl : (i, j) = a := inr.inj ho_mem
    have : i + 1 ≤ idxFin.sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨some (i, j), hos, rfl⟩); omega

/-- Forward map of the `n`-th shifting homeomorphism on `EquicontinuousRequiredPoint`. -/
def phiFun (n : ℕ) : EquicontinuousRequiredPoint → EquicontinuousRequiredPoint
  | inl none => inl ⊤
  | inl (some k) => if n ≤ k then inl ((k + 1 : ℕ) : WithTop ℕ) else inl (k : WithTop ℕ)
  | inr (i, j) =>
    if i = n ∧ n ≤ j then (if j = n then inl n else inr (n, j - 1)) else inr (i, j)

/-- Inverse map of the `n`-th shifting homeomorphism on `EquicontinuousRequiredPoint`. -/
def psiFun (n : ℕ) : EquicontinuousRequiredPoint → EquicontinuousRequiredPoint
  | inl none => inl ⊤
  | inl (some k) =>
    if n < k then inl ((k - 1 : ℕ) : WithTop ℕ) else if k = n then inr (n, n) else inl k
  | inr (i, j) => if i = n ∧ n ≤ j then inr (n, j + 1) else inr (i, j)

@[simp] lemma phiFun_inl_top (n : ℕ) : phiFun n (inl ⊤) = inl ⊤ := rfl
@[simp] lemma phiFun_inl_coe (n k : ℕ) :
    phiFun n (inl k) = if n ≤ k then inl (k + 1 : ℕ) else inl k := by
  rw [← ENat.some_eq_natCast]; rfl
@[simp] lemma phiFun_inr (n i j : ℕ) : phiFun n (inr (i, j)) =
    if i = n ∧ n ≤ j then (if j = n then inl n else inr (n, j - 1)) else inr (i, j) := rfl
@[simp] lemma psiFun_inl_top (n : ℕ) : psiFun n (inl ⊤) = inl ⊤ := rfl
@[simp] lemma psiFun_inl_coe (n k : ℕ) : psiFun n (inl k) =
    if n < k then inl (k - 1 : ℕ) else if k = n then inr (n, n) else inl k := by
  rw [← ENat.some_eq_natCast]; rfl
@[simp] lemma psiFun_inr (n i j : ℕ) :
    psiFun n (inr (i, j)) = if i = n ∧ n ≤ j then inr (n, j + 1) else inr (i, j) := rfl

lemma psiFun_phiFun (n : ℕ) (p : EquicontinuousRequiredPoint) : psiFun n (phiFun n p) = p := by
  rcases p with x | ⟨i, j⟩
  · induction x using withTop_nat_cases with
    | ht => rfl
    | hc k =>
      simp only [phiFun_inl_coe]; split_ifs
      · simp only [psiFun_inl_coe, show n < k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      · simp only [psiFun_inl_coe, show ¬ n < k by omega, show k ≠ n by omega, ↓reduceIte]
  · simp only [phiFun_inr]; split_ifs with h1 h2
    · simp only [psiFun_inl_coe, lt_irrefl, ↓reduceIte, inr.injEq, Prod.mk.injEq]
      exact ⟨h1.1.symm, h2.symm⟩
    · rw [psiFun_inr]; split_ifs with hc
      · exact congrArg inr (Prod.ext h1.1.symm (Nat.sub_add_cancel (by omega)))
      · exact absurd ⟨rfl, by omega⟩ hc
    · simp only [psiFun_inr, h1, ↓reduceIte]

lemma phiFun_psiFun (n : ℕ) (q : EquicontinuousRequiredPoint) : phiFun n (psiFun n q) = q := by
  rcases q with x | ⟨i, j⟩
  · induction x using withTop_nat_cases with
    | ht => rfl
    | hc k =>
      simp only [psiFun_inl_coe]; split_ifs with hnk hkn
      · simp only [phiFun_inl_coe, show n ≤ k - 1 by omega, ↓reduceIte,
          Nat.sub_add_cancel (by omega : 1 ≤ k)]
      · simp only [phiFun_inr, le_rfl, and_self, ↓reduceIte, hkn]
      · simp only [phiFun_inl_coe, show ¬ n ≤ k by omega, ↓reduceIte]
  · simp only [psiFun_inr]; split_ifs with h1
    · rw [phiFun_inr]; split_ifs with hc hne
      · exact absurd hne (by omega)
      · exact congrArg inr (Prod.ext h1.1.symm rfl)
      · exact absurd ⟨rfl, by omega⟩ hc
    · simp only [phiFun_inr, h1, ↓reduceIte]

lemma continuousAt_of_isOpen_singleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (h : IsOpen ({x} : Set X)) : ContinuousAt f x :=
  continuousAt_const.congr
    (Filter.eventually_of_mem (h.mem_nhds rfl) fun _ hy ↦ by rw [mem_singleton_iff.mp hy])

lemma continuous_of_continuousAt_top
    {f : EquicontinuousRequiredPoint → EquicontinuousRequiredPoint}
    (hf : ContinuousAt f (inl ⊤)) : Continuous f := by
  rw [continuous_iff_continuousAt]; rintro (x | a)
  · induction x using withTop_nat_cases with
    | ht => exact hf
    | hc k => exact continuousAt_of_isOpen_singleton (isOpen_singleton_inl_coe k)
  · exact continuousAt_of_isOpen_singleton (isOpen_singleton_inr a)

lemma continuous_phiFun (n : ℕ) : Continuous (phiFun n) := by
  refine continuous_of_continuousAt_top (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(2 : ℝ)⁻¹ ^ M, by positivity, fun p hp ↦ ?_⟩
  rcases p with x | a
  · induction x using withTop_nat_cases with
    | ht => simpa using hε
    | hc k =>
      rw [dist_inl_coe_inl_top] at hp; have hMk := lt_of_pow_half_lt hp
      rw [phiFun_inl_top, phiFun_inl_coe]; split_ifs
      · rw [dist_inl_coe_inl_top]
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
          (by omega : M ≤ k + 1)).trans_lt hM
      · rw [dist_inl_coe_inl_top]; exact hp.trans hM
  · linarith [dist_inr_inl a ⊤, (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ M ≤ 1)]

lemma continuous_psiFun (n : ℕ) : Continuous (psiFun n) := by
  refine continuous_of_continuousAt_top (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(2 : ℝ)⁻¹ ^ (max M n + 1), by positivity, fun p hp ↦ ?_⟩
  rcases p with x | a
  · induction x using withTop_nat_cases with
    | ht => simpa using hε
    | hc k =>
      rw [dist_inl_coe_inl_top] at hp; have hNk := lt_of_pow_half_lt hp
      simp only [psiFun_inl_top, psiFun_inl_coe, show n < k by omega, ↓reduceIte,
        dist_inl_coe_inl_top]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : M ≤ k - 1)).trans_lt hM
  · linarith [dist_inr_inl a ⊤,
      (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ (max M n + 1) ≤ 1)]

end EquicontinuousRequiredPoint

/-- Sequence of homeomorphisms `φ_n` on `EquicontinuousRequiredPoint` converging uniformly to `id`
on compacts while failing local equicontinuity of `(φ_n⁻¹)`. -/
def equicontinuousRequiredHomeomorph (n : ℕ) :
    EquicontinuousRequiredPoint ≃ₜ EquicontinuousRequiredPoint where
  toFun := EquicontinuousRequiredPoint.phiFun n
  invFun := EquicontinuousRequiredPoint.psiFun n
  left_inv := EquicontinuousRequiredPoint.psiFun_phiFun n
  right_inv := EquicontinuousRequiredPoint.phiFun_psiFun n
  continuous_toFun := EquicontinuousRequiredPoint.continuous_phiFun n
  continuous_invFun := EquicontinuousRequiredPoint.continuous_psiFun n

@[simp] theorem equicontinuousRequiredHomeomorph_inl_top (n : ℕ) :
    equicontinuousRequiredHomeomorph n (.inl ⊤) = .inl ⊤ := rfl
@[simp] theorem equicontinuousRequiredHomeomorph_inr_diag (n : ℕ) :
    equicontinuousRequiredHomeomorph n (.inr (n, n)) = .inl n := by
  change EquicontinuousRequiredPoint.phiFun n (.inr (n, n)) = _
  simp [EquicontinuousRequiredPoint.phiFun_inr]
@[simp] theorem equicontinuousRequiredHomeomorph_symm_inl_coe (n : ℕ) :
    (equicontinuousRequiredHomeomorph n).symm (.inl n) = .inr (n, n) := by
  change EquicontinuousRequiredPoint.psiFun n (.inl n) = _
  simp [EquicontinuousRequiredPoint.psiFun_inl_coe]
@[simp] theorem equicontinuousRequiredHomeomorph_symm_inl_top (n : ℕ) :
    (equicontinuousRequiredHomeomorph n).symm (.inl ⊤) = .inl ⊤ := rfl

/-- On every compact subset `K`, `equicontinuousRequiredHomeomorph n` converges uniformly
to `id`. -/
theorem tendstoUniformlyOn_equicontinuousRequiredHomeomorph
    {K : Set EquicontinuousRequiredPoint} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ equicontinuousRequiredHomeomorph n x) id atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := EquicontinuousRequiredPoint.exists_nat_forall_ge_notMem_inr_of_isCompact hK
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun n hn p hpK ↦ ?_⟩
  rcases p with x | ⟨i, j⟩
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => rw [id_eq, equicontinuousRequiredHomeomorph_inl_top, dist_self]; exact hε
    | hc k =>
      change dist (.inl k) (EquicontinuousRequiredPoint.phiFun n (.inl k)) < ε
      rw [EquicontinuousRequiredPoint.phiFun_inl_coe]; split_ifs with hnk
      · rw [EquicontinuousRequiredPoint.dist_inl_coe_inl_coe (by omega),
          min_eq_left (Nat.le_succ k)]
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
          (((le_max_right N₀ N₁).trans hn).trans hnk)).trans_lt hN₁
      · rw [dist_self]; exact hε
  · have hin : i ≠ n := fun heq ↦ hN₀ n ((le_max_left N₀ N₁).trans hn) j (heq ▸ hpK)
    have hfix : equicontinuousRequiredHomeomorph n (.inr (i, j)) = .inr (i, j) := by
      change EquicontinuousRequiredPoint.phiFun n (.inr (i, j)) = _
      simp [EquicontinuousRequiredPoint.phiFun_inr, hin]
    rw [id_eq, hfix, dist_self]; exact hε

/-- The inverse family `((equicontinuousRequiredHomeomorph n).symm)` is not locally
equicontinuous on `EquicontinuousRequiredPoint`. -/
theorem not_isLocallyEquicontinuous_equicontinuousRequiredHomeomorph_symm :
    ¬ IsLocallyEquicontinuous (fun n x ↦ (equicontinuousRequiredHomeomorph n).symm x) := by
  intro heq
  obtain ⟨δ, hδ, hbound⟩ := isLocallyEquicontinuous_iff_metric.mp heq
    (Set.range EquicontinuousRequiredPoint.inl)
    EquicontinuousRequiredPoint.isCompact_range_inl 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlt := hbound _ ⟨n, rfl⟩ _ ⟨⊤, rfl⟩
    (by rw [EquicontinuousRequiredPoint.dist_inl_coe_inl_top]; exact hn) n
  rw [equicontinuousRequiredHomeomorph_symm_inl_coe, equicontinuousRequiredHomeomorph_symm_inl_top,
    EquicontinuousRequiredPoint.dist_inr_inl] at hlt
  exact lt_irrefl 1 hlt

/-- Witness function `f ∈ C₀(EquicontinuousRequiredPoint, ℝ)` equal to `1` on `Set.range inl`
and `0` on `Set.range inr`. -/
noncomputable def equicontinuousRequiredWitnessFn : C₀(EquicontinuousRequiredPoint, ℝ) where
  toFun | .inl _ => 1 | .inr _ => 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; rintro (x | a)
    · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
      | ht =>
        exact continuousAt_const.congr (Filter.eventually_of_mem
          (EquicontinuousRequiredPoint.isOpen_range_inl.mem_nhds ⟨⊤, rfl⟩)
          fun y ⟨z, hz⟩ ↦ by subst hz; rfl)
      | hc k =>
        exact EquicontinuousRequiredPoint.continuousAt_of_isOpen_singleton
          (EquicontinuousRequiredPoint.isOpen_singleton_inl_coe k)
    · exact EquicontinuousRequiredPoint.continuousAt_of_isOpen_singleton
        (EquicontinuousRequiredPoint.isOpen_singleton_inr a)
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    refine Filter.mem_cocompact.mpr ⟨Set.range EquicontinuousRequiredPoint.inl,
      EquicontinuousRequiredPoint.isCompact_range_inl, fun q hq ↦ ?_⟩
    cases q with | inl x => exact absurd ⟨x, rfl⟩ hq | inr _ => simpa using hε

@[simp] theorem equicontinuousRequiredWitnessFn_inl (x : WithTop ℕ) :
    equicontinuousRequiredWitnessFn (.inl x) = 1 := rfl
@[simp] theorem equicontinuousRequiredWitnessFn_inr (a : ℕ × ℕ) :
    equicontinuousRequiredWitnessFn (.inr a) = 0 := rfl

/-- Composition with `equicontinuousRequiredHomeomorph n` fails to converge to
`equicontinuousRequiredWitnessFn` in norm. -/
theorem not_tendsto_compHomeomorphLatticeIsometry_equicontinuousRequired :
    ¬ Tendsto (fun n ↦ compHomeomorphLatticeIsometry (equicontinuousRequiredHomeomorph n)
        equicontinuousRequiredWitnessFn) atTop (𝓝 equicontinuousRequiredWitnessFn) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp h 1 zero_lt_one)
  have hpt := (ZeroAtInftyContinuousMap.norm_coe_le_norm
    (compHomeomorphLatticeIsometry (equicontinuousRequiredHomeomorph N)
      equicontinuousRequiredWitnessFn - equicontinuousRequiredWitnessFn)
    (.inr (N, N))).trans_lt (by simpa only [dist_eq_norm] using hN N le_rfl)
  change |equicontinuousRequiredWitnessFn (equicontinuousRequiredHomeomorph N (.inr (N, N))) -
    equicontinuousRequiredWitnessFn (.inr (N, N))| < 1 at hpt
  rw [equicontinuousRequiredHomeomorph_inr_diag, equicontinuousRequiredWitnessFn_inl,
    equicontinuousRequiredWitnessFn_inr, sub_zero, abs_one] at hpt; exact lt_irrefl 1 hpt

/-- Consequently, `compHomeomorphLatticeIsometry (equicontinuousRequiredHomeomorph n)` does not
converge to `1` in the strong operator topology. -/
theorem not_tendsto_sot_compHomeomorphLatticeIsometry_equicontinuousRequired :
    ¬ Tendsto (fun n ↦ compHomeomorphLatticeIsometry (equicontinuousRequiredHomeomorph n))
      atTop (𝓝 (1 : LatticeIsometry C₀(EquicontinuousRequiredPoint, ℝ))) :=
  fun h ↦ not_tendsto_compHomeomorphLatticeIsometry_equicontinuousRequired
    ((LatticeIsometry.tendsto_sot_iff.mp h) equicontinuousRequiredWitnessFn)

/-- Bundled witness that uniform convergence on compact sets of homeomorphisms does not imply SOT
convergence without local equicontinuity of the inverses. -/
theorem exists_not_tendsto_sot_of_tendstoUniformlyOn_homeomorph :
    ∃ (φ : ℕ → EquicontinuousRequiredPoint ≃ₜ EquicontinuousRequiredPoint)
      (f : C₀(EquicontinuousRequiredPoint, ℝ)),
      (∀ K : Set EquicontinuousRequiredPoint, IsCompact K →
        TendstoUniformlyOn (fun n x ↦ φ n x) id atTop K) ∧
      ¬ IsLocallyEquicontinuous (fun n x ↦ (φ n).symm x) ∧
      ¬ Tendsto (fun n ↦ compHomeomorphLatticeIsometry (φ n) f) atTop (𝓝 f) :=
  ⟨equicontinuousRequiredHomeomorph, equicontinuousRequiredWitnessFn,
    fun _ hK ↦ tendstoUniformlyOn_equicontinuousRequiredHomeomorph hK,
    not_isLocallyEquicontinuous_equicontinuousRequiredHomeomorph_symm,
    not_tendsto_compHomeomorphLatticeIsometry_equicontinuousRequired⟩

end EquicontinuousRequired

/-! ### 5. Equicontinuous subgroups of lattice isometries -/

section EquicontinuousSubgroup

/-- For a subgroup `G` of `LatticeIsometry C₀(X, ℝ)` whose underlying homeomorphisms act locally
equicontinuously on a locally compact metric space `X`, SOT convergence along any filter `l` is
equivalent to pointwise convergence of the underlying homeomorphisms on `X`. -/
theorem tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup
    {ι X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (heq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {l : Filter ι} {g : ι → G} {g₀ : G} :
    Tendsto g l (𝓝 g₀) ↔
      ∀ x : X, Tendsto (fun i ↦ (g i : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x) l
        (𝓝 ((g₀ : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x)) := by
  rw [tendsto_subtype_rng, tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv
    ((isLocallyEquicontinuous_symm_of_subgroup heq).comp_index g)]
  refine ⟨fun hunif x ↦ (hunif {x} isCompact_singleton).tendsto_at (mem_singleton x),
    fun hpt K hK ↦ ((heq.comp_index g) K hK).tendstoUniformlyOn_of_dense hK
      (g₀ : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph.continuous.continuousOn
      Subset.rfl subset_closure (fun x _ ↦ hpt x)⟩

/-- Sequence specialization of `tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup`. -/
theorem tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup_atTop
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (heq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {g : ℕ → G} {g₀ : G} :
    Tendsto g atTop (𝓝 g₀) ↔
      ∀ x : X, Tendsto (fun n ↦ (g n : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x) atTop
        (𝓝 ((g₀ : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x)) :=
  tendsto_sot_iff_tendsto_latticeHomeomorph_of_subgroup heq

end EquicontinuousSubgroup

end Papers.arxiv_2405_11148

end
