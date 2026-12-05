module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.ConformalIFS.Basic
public import Papers.arxiv_2403_15608.SGapShift
public import Papers.arxiv_2403_15608.Subfractal

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Upper Box Dimension Bounds, Stopping-Word Covers, Geometric Overlap Engines, and Shear Refutation

This module formalizes the geometric dimension-bound arguments from Section 4 of Elizabeth Sattler,
*"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts"*
(`arXiv:2403.15608v1`), together with three unconditional geometric regimes under which the
stopping-word bounded-overlap step holds and an explicit planar bi-Lipschitz counterexample refuting
the stated lower bound and bounded-overlap claim under the Open Set Condition alone:

1. **Unconditional upper box-counting dimension bound**: for any hyperbolic bi-Lipschitz IFS
   `IsBiLipschitzIFS K f c cBar` on $\mathbb{R}^d$ and any subshift $Y$, if
   $\sum_{n=0}^{\infty} \sum_{w \in \mathcal{L}_n(Y)} \bar{c}_w^t < \infty$ for all $t > H \ge 0$,
   then $\overline{\dim}_{\mathrm{B}}(\mathcal{F}_Y) \le H$ (and hence also
   $\dim_{\mathrm{H}}(\mathcal{F}_Y) \le H$ and $\underline{\dim}_{\mathrm{B}}(\mathcal{F}_Y)
   \le H$), proved via a multiplicative stopping-word cover without invoking the Open Set
   Condition.
2. **Diameter stopping-word covers $\mathcal{U}_r$**: `Papers.arxiv_2403_15608.diamStoppingWords`
   collects allowable words $w \in \mathcal{L}(Y) \setminus \{\varepsilon\}$ with
   $\mathrm{diam}(f_w(K)) < r \le \mathrm{diam}(f_{w^-}(K))$, which are pairwise
   prefix-incomparable and cover every $\tau \in Y$ whenever $0 < r \le \mathrm{diam}(K)$.
3. **Geometric Hausdorff dimension lower bounds via mass distribution**: given a Borel probability
   measure $\xi$ on $\{0, 1\}^{\mathbb{N}}$ with $\xi(Y) = 1$ and cylinder decay
   $\xi([\![w]\!]) \le K_2 c_w^h$, we prove $\dim_{\mathrm{H}}(\mathcal{F}_Y) \ge h$ directly
   under each of three geometric hypotheses:
   - strong separation $f_{\mathrm{false}}(K) \cap f_{\mathrm{true}}(K) = \emptyset$
     (`dimH_subfractal_ge_of_disjoint`),
   - a conformal IFS satisfying the Open Set Condition and cone condition
     (`dimH_subfractal_ge_of_isConformalIFS`),
   - a contracting-similarity IFS satisfying Sattler's Open Set Condition
     (`dimH_subfractal_ge_of_similarity_osc`).
4. **Planar shear counterexample**: `Papers.arxiv_2403_15608.shearCounterexampleIFS` on the unit
   square $[0, 1]^2 \subseteq \mathbb{R}^2$ satisfies `IsBiLipschitzIFS` with
   $c_i = 1/6$, $\bar{c}_i = 3/4$ and `SatisfiesSubfractalOSC` witnessed by $(0, 1)^2$, yet fixes
   the origin under both branches, collapsing every nonempty subfractal $\mathcal{F}_Y$ to $\{0\}$
   (dimension $0$) and exhibiting unbounded stopping-word overlap at the origin whenever the
   subshift language cardinality is unbounded.

## Main declarations

- `Papers.arxiv_2403_15608.upperBoxDim_subfractal_le_of_summable`,
  `Papers.arxiv_2403_15608.lowerBoxDim_subfractal_le_of_summable`,
  `Papers.arxiv_2403_15608.dimH_subfractal_le_of_summable`: unconditional upper box, lower box,
  and Hausdorff dimension bounds from summability of upper contraction sums.
- `Papers.arxiv_2403_15608.diamStoppingWords`,
  `Papers.arxiv_2403_15608.mem_diamStoppingWords_iff`,
  `Papers.arxiv_2403_15608.pairwise_incomparable_diamStoppingWords`,
  `Papers.arxiv_2403_15608.exists_prefix_mem_diamStoppingWords`: diameter stopping-word finset
  $\mathcal{U}_r$, pairwise prefix incomparability, and covering property.
- `Papers.arxiv_2403_15608.dimH_subfractal_ge_of_disjoint`,
  `Papers.arxiv_2403_15608.dimH_subfractal_ge_of_isConformalIFS`,
  `Papers.arxiv_2403_15608.dimH_subfractal_ge_of_similarity_osc`: Hausdorff dimension lower bounds
  under strong separation, conformal IFSs, and contracting similarities with the Open Set Condition.
- `Papers.arxiv_2403_15608.unitSquare2D`, `Papers.arxiv_2403_15608.openUnitSquare2D`,
  `Papers.arxiv_2403_15608.shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.isBiLipschitzIFS_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.satisfiesSubfractalOSC_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.ifsCodingMap_shearCounterexampleIFS_eq_zero`,
  `Papers.arxiv_2403_15608.ifsAttractor_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.subfractal_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.dimH_subfractal_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.lowerBoxDim_subfractal_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.upperBoxDim_subfractal_shearCounterexampleIFS`,
  `Papers.arxiv_2403_15608.not_exists_bounded_overlap_shearCounterexampleIFS`: planar bi-Lipschitz
  Open Set Condition counterexample with singleton collapse and unbounded stopping-word overlap.

## Source correspondence

- `sgapsubshifts.tex`, Section 4 (lines 353, 379--394): `diamStoppingWords`,
  `dimH_subfractal_ge_of_disjoint`, `dimH_subfractal_ge_of_isConformalIFS`,
  `dimH_subfractal_ge_of_similarity_osc`.
- `sgapsubshifts.tex`, Section 4 (lines 397--424): `upperBoxDim_subfractal_le_of_summable`,
  `lowerBoxDim_subfractal_le_of_summable`, `dimH_subfractal_le_of_summable`.

## Formalization Notes

- In `sgapsubshifts.tex` (Section 4, lines 353 and 357--394 of `arXiv:2403.15608v1`), the
  bounded-overlap bound on $\mathcal{U}_r$ and the resulting lower bound $h \le
  \dim_{\mathrm{H}}(\mathcal{F}_{X(S)})$ are asserted for general hyperbolic bi-Lipschitz IFSs
  under the Open Set Condition alone. As shown by `shearCounterexampleIFS`, bi-Lipschitz maps
  satisfying the Open Set Condition on $[0, 1]^2$ can share a boundary fixed point, causing the
  entire attractor and every nonempty subfractal to collapse to $\{0\}$ (Hausdorff dimension $0$,
  strictly below $h > 0$ for any nontrivial $S$-gap shift) while infinitely many distinct cells in
  $\mathcal{U}_r$ meet $B(0, r)$ as $r \to 0^+$. The lower bound holds under strong separation,
  conformality, or similarity contractions.
- In `sgapsubshifts.tex` (Section 4, lines 398--404), the inequality
  $\sum_{\omega \in \mathcal{L}_\delta} |f_\omega(\mathrm{cl}(V))|^H \le
  \sum_{\omega \in \mathcal{L}_k} |f_\omega(\mathrm{cl}(V))|^H$ does not hold from set inclusion
  $\bigcup_{\mathcal{U}_\delta} U \subseteq \bigcup_{\mathcal{U}_k} U$ alone when $H \ne 1$. The
  upper bound $\overline{\dim}_{\mathrm{B}}(\mathcal{F}_Y) \le H$ nevertheless holds
  unconditionally via summability of $\sum_{n} \sum_{w \in \mathcal{L}_n(Y)} \bar{c}_w^t$ for every
  $t > H$, proved here in `upperBoxDim_subfractal_le_of_summable`.
-/

@[expose] public section

namespace Papers.arxiv_2403_15608

open Filter MeasureTheory Set SymbolicDynamics.FullShift
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Auxiliary Word-Prefix and Decay Helpers -/

section Helpers

private lemma wordProd_le_max_pow_local {r : Bool → ℝ} (hr : ∀ i : Bool, 0 ≤ r i)
    (w : List Bool) : Dynamics.wordProd r w ≤ (max (r false) (r true)) ^ w.length := by
  have hmax : 0 ≤ max (r false) (r true) := (hr false).trans (le_max_left _ _)
  induction w with
  | nil => simp [Dynamics.wordProd_nil]
  | cons i u ih =>
    rw [Dynamics.wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (by cases i <;> [exact le_max_left _ _; exact le_max_right _ _]) ih
      (Dynamics.wordProd_nonneg hr u) hmax

private lemma min_mul_wordProd_dropLast_le {r : Bool → ℝ} (hr : ∀ i : Bool, 0 ≤ r i)
    {w : List Bool} (hw : w ≠ []) :
    min (r false) (r true) * Dynamics.wordProd r w.dropLast ≤ Dynamics.wordProd r w := by
  conv_rhs => rw [← List.dropLast_append_getLast hw]
  rw [Dynamics.wordProd_append, Dynamics.wordProd_singleton, mul_comm (Dynamics.wordProd r _)]
  exact mul_le_mul_of_nonneg_right
    (by cases w.getLast hw <;> [exact min_le_left _ _; exact min_le_right _ _])
    (Dynamics.wordProd_nonneg hr _)

private lemma wordProd_anti_of_prefix {r : Bool → ℝ} (hr0 : ∀ i : Bool, 0 ≤ r i)
    (hr1 : ∀ i : Bool, r i ≤ 1) {u v : List Bool} (huv : u <+: v) :
    Dynamics.wordProd r v ≤ Dynamics.wordProd r u := by
  rcases huv with ⟨t, rfl⟩
  rw [Dynamics.wordProd_append]
  have ht : Dynamics.wordProd r t ≤ 1 := by
    induction t with
    | nil => simp
    | cons i s ih =>
      rw [Dynamics.wordProd_cons]
      exact (mul_le_mul_of_nonneg_left ih (hr0 i)).trans (by linarith [hr1 i])
  exact mul_le_of_le_one_right (Dynamics.wordProd_nonneg hr0 u) ht

private lemma prefix_dropLast_of_prefix_ne {u v : List Bool} (huv : u <+: v) (hne : u ≠ v) :
    u <+: v.dropLast := by
  rcases huv with ⟨t, rfl⟩
  cases t with
  | nil => exact (hne (by simp)).elim
  | cons a rest =>
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a rest)]
    exact List.prefix_append u (a :: rest).dropLast

private lemma seqRestrict_dropLast (ω : ℕ → Bool) (n : ℕ) :
    (Dynamics.seqRestrict ω (n + 1)).dropLast = Dynamics.seqRestrict ω n := by
  rw [Dynamics.seqRestrict_succ_append, List.dropLast_concat]

private lemma exists_prefix_stopping_nat {P : ℕ → Prop} (h0 : ¬ P 0) (hex : ∃ n : ℕ, P n) :
    ∃ n : ℕ, 0 < n ∧ P n ∧ ¬ P (n - 1) := by
  classical
  let k := Nat.find hex; have hk : P k := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hk)
  exact ⟨k, hk_pos, hk, Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)⟩

private lemma exists_nat_pow_lt_of_pos {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr : 0 < r) :
    ∃ N : ℕ, ρ ^ N < r :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually (gt_mem_nhds hr)).exists

private lemma wordCylinder_inter_subshift_nonempty_of_mem_prefixLanguage
    {Y : Subshift Bool ℕ} {w : List Bool} (hw : w ∈ prefixLanguage (Y : Set (ℕ → Bool))) :
    ((Y : Set (ℕ → Bool)) ∩ PiNat.wordCylinder w).Nonempty := by
  rcases mem_prefixLanguage_iff.mp hw with ⟨ω, hωY, hpre⟩
  exact ⟨ω, hωY, mem_wordCylinder_iff_prefixWord.mpr hpre⟩

private lemma seqRestrict_mem_prefixLanguage {Y : Subshift Bool ℕ} {ω : ℕ → Bool} (hω : ω ∈ Y)
    (n : ℕ) : Dynamics.seqRestrict ω n ∈ prefixLanguage (Y : Set (ℕ → Bool)) := by
  rw [seqRestrict_eq_prefixWord]; exact prefixWord_mem_prefixLanguage hω n

end Helpers

/-! ### 2. Unconditional Upper Box Dimension Bound via Stopping Words -/

section UpperBoxBound

private lemma hasBoxScaling_subfractal_of_summable {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hdiam : 0 < Metric.diam K) {Y : Subshift Bool ℕ} {t : ℝ} (ht : 0 < t)
    (hsumm : Summable fun n : ℕ ↦
      ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t) :
    ∃ C : ℝ≥0, Metric.HasBoxScaling C (Real.toNNReal t)
      (subfractal K f (Y : Set (ℕ → Bool))) := by
  classical
  let cMax : ℝ := max (cBar false) (cBar true)
  let cMin : ℝ := min (cBar false) (cBar true)
  have hcMax0 : 0 ≤ cMax := (hIFS.cBar_nonneg false).trans (le_max_left _ _)
  have hcMax1 : cMax < 1 := max_lt (hIFS.cBar_lt_one false) (hIFS.cBar_lt_one true)
  have hcMin_pos : 0 < cMin := lt_min (hIFS.cBar_pos false) (hIFS.cBar_pos true)
  let S : ℝ := ∑' n : ℕ, ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n ↦ Finset.sum_nonneg fun w _ ↦
    Real.rpow_nonneg (Dynamics.wordProd_nonneg hIFS.cBar_nonneg w) t
  let κ : ℝ := min (1 / 2) (1 / (2 * Metric.diam K))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  let C_real : ℝ := S / (cMin * κ) ^ t
  have hC_nonneg : 0 ≤ C_real := div_nonneg hS_nonneg (Real.rpow_nonneg (by positivity) t)
  refine ⟨Real.toNNReal C_real, hIFS.isBounded_subfractal _, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0; have hε_le1 : (ε : ℝ) ≤ 1 := hε1
  let r : ℝ := min (1 / 2) ((ε : ℝ) / (2 * Metric.diam K))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hκ_eps_le_r : κ * (ε : ℝ) ≤ r := le_min
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hε_pos.le).trans (by nlinarith))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hε_pos.le).trans_eq (by ring))
  obtain ⟨N, hN⟩ := exists_nat_pow_lt_of_pos hcMax0 hcMax1 hr_pos
  let W : Finset (List Bool) :=
    ((Finset.range (N + 1)).biUnion fun n ↦ subshiftLangFinset Y n).filter fun w ↦
      w ≠ [] ∧ Dynamics.wordProd cBar w ≤ r ∧ r < Dynamics.wordProd cBar w.dropLast
  have hmem_W : ∀ w : List Bool, w ∈ W ↔
      w ∈ prefixLanguage (Y : Set (ℕ → Bool)) ∧ w ≠ [] ∧
        Dynamics.wordProd cBar w ≤ r ∧ r < Dynamics.wordProd cBar w.dropLast := fun w ↦ by
    simp only [W, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      mem_subshiftLangFinset_iff]
    refine ⟨fun ⟨⟨_, _, _, hwL⟩, hrest⟩ ↦ ⟨hwL, hrest⟩, fun ⟨hwL, hw_ne, hle, hgt⟩ ↦
      ⟨⟨w.length, ?_, rfl, hwL⟩, hw_ne, hle, hgt⟩⟩
    by_contra hlen
    have hge : N ≤ w.dropLast.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hw_ne; omega
    linarith [(wordProd_le_max_pow_local hIFS.cBar_nonneg w.dropLast).trans
      (pow_le_pow_of_le_one hcMax0 hcMax1.le hge)]
  have hW_cov_word : ∀ ω ∈ (Y : Set (ℕ → Bool)), ∃ w ∈ W, ω ∈ PiNat.wordCylinder w := fun ω hωY ↦ by
    have h0 : ¬ Dynamics.wordProd cBar (Dynamics.seqRestrict ω 0) ≤ r := by
      simp [Dynamics.seqRestrict_zero, Dynamics.wordProd_nil]; linarith
    have hex : ∃ n : ℕ, Dynamics.wordProd cBar (Dynamics.seqRestrict ω n) ≤ r :=
      ⟨N, ((wordProd_le_max_pow_local hIFS.cBar_nonneg _).trans_eq
        (by rw [Dynamics.length_seqRestrict])).trans hN.le⟩
    obtain ⟨n, hn_pos, hn_le, hn_gt⟩ := exists_prefix_stopping_nat h0 hex
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    refine ⟨Dynamics.seqRestrict ω (m + 1), (hmem_W _).mpr ⟨seqRestrict_mem_prefixLanguage hωY _,
      by simp [Dynamics.seqRestrict_succ], hn_le, ?_⟩, mem_wordCylinder_seqRestrict ω (m + 1)⟩
    rw [seqRestrict_dropLast]; exact lt_of_not_ge (by simpa using hn_gt)
  choose witness hwit_Y hwit_cyl using fun w : W ↦
    wordCylinder_inter_subshift_nonempty_of_mem_prefixLanguage ((hmem_W w.1).mp w.2).1
  let centers : Finset (EuclideanSpace ℝ (Fin d)) :=
    W.attach.image fun w ↦ ifsCodingMap K f (witness w)
  have hcenters_sub : (centers : Set (EuclideanSpace ℝ (Fin d))) ⊆
      subfractal K f (Y : Set (ℕ → Bool)) := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, _, rfl⟩
    exact mem_subfractal_iff.mpr ⟨witness w, hwit_Y w, rfl⟩
  have hcenters_cov : Metric.IsCover ε (subfractal K f (Y : Set (ℕ → Bool)))
      (centers : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨ω, hωY, rfl⟩
    obtain ⟨w, hwW, hω_cyl⟩ := hW_cov_word ω hωY
    let ws : W := ⟨w, hwW⟩
    refine mem_iUnion₂.mpr ⟨ifsCodingMap K f (witness ws),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach W ws)), ?_⟩
    rw [Metric.mem_closedBall]
    calc
      dist (ifsCodingMap K f ω) (ifsCodingMap K f (witness ws))
          ≤ Metric.diam (Dynamics.ifsCell f K w) :=
        Metric.dist_le_diam_of_mem (hIFS.isCompact_ifsCell w).isBounded
          (hIFS.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder hω_cyl)
          (hIFS.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder (hwit_cyl ws))
      _ ≤ Dynamics.wordProd cBar w * Metric.diam K := (hIFS.diam_ifsCell_bounds w).2
      _ ≤ r * Metric.diam K := mul_le_mul_of_nonneg_right ((hmem_W w).mp hwW).2.2.1 hdiam.le
      _ ≤ ((ε : ℝ) / (2 * Metric.diam K)) * Metric.diam K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hdiam.le
      _ = (ε : ℝ) / 2 := by field_simp [hdiam.ne']
      _ ≤ (ε : ℝ) := half_le_self hε_pos.le
  have hcov_card : Metric.coveringNumber ε (subfractal K f (Y : Set (ℕ → Bool))) ≤ W.card :=
    (hcenters_cov.coveringNumber_le_encard hcenters_sub).trans <| by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_attach)
  have hW_sum_le : ∑ w ∈ W, (Dynamics.wordProd cBar w) ^ t ≤ S := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ)
        (fun n ↦ subshiftLangFinset Y n) := fun m _ n _ hmn ↦
      Finset.disjoint_left.mpr fun w hwm hwn ↦ hmn <| by
        rw [← (mem_subshiftLangFinset_iff.mp hwm).1, (mem_subshiftLangFinset_iff.mp hwn).1]
    calc
      ∑ w ∈ W, (Dynamics.wordProd cBar w) ^ t
          ≤ ∑ w ∈ (Finset.range (N + 1)).biUnion fun n ↦ subshiftLangFinset Y n,
              (Dynamics.wordProd cBar w) ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ ↦
          Real.rpow_nonneg (Dynamics.wordProd_nonneg hIFS.cBar_nonneg w) t
      _ = ∑ n ∈ Finset.range (N + 1),
            ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t :=
        Finset.sum_biUnion hdisj
      _ ≤ S := hsumm.sum_le_tsum (Finset.range (N + 1)) fun n _ ↦
          Finset.sum_nonneg fun w _ ↦
            Real.rpow_nonneg (Dynamics.wordProd_nonneg hIFS.cBar_nonneg w) t
  have hW_low : (W.card : ℝ) * (cMin * (κ * (ε : ℝ))) ^ t ≤
      ∑ w ∈ W, (Dynamics.wordProd cBar w) ^ t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rcases (hmem_W w).mp hw with ⟨_, hw_ne, _, hgt⟩
    refine Real.rpow_le_rpow (by positivity) ?_ ht.le
    calc
      cMin * (κ * (ε : ℝ)) ≤ cMin * r := mul_le_mul_of_nonneg_left hκ_eps_le_r hcMin_pos.le
      _ ≤ cMin * Dynamics.wordProd cBar w.dropLast :=
        mul_le_mul_of_nonneg_left hgt.le hcMin_pos.le
      _ ≤ Dynamics.wordProd cBar w := min_mul_wordProd_dropLast_le hIFS.cBar_nonneg hw_ne
  have hcard_real : (W.card : ℝ) ≤ C_real * (ε : ℝ)⁻¹ ^ t := by
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) t)).mpr
      (hW_low.trans hW_sum_le)).trans_eq ?_
    dsimp only [C_real]
    rw [show cMin * (κ * (ε : ℝ)) = (cMin * κ) * (ε : ℝ) by ring,
      Real.mul_rpow (by positivity) hε_pos.le, Real.inv_rpow hε_pos.le]
    field_simp [(Real.rpow_pos_of_pos (by positivity) t).ne',
      (Real.rpow_pos_of_pos hε_pos t).ne']
  calc
    (Metric.coveringNumber ε (subfractal K f (Y : Set (ℕ → Bool))) : ℝ≥0∞)
        ≤ (W.card : ℝ≥0∞) := by simpa using ENat.toENNReal_mono hcov_card
    _ = ((W.card : ℝ≥0) : ℝ≥0∞) := by simp
    _ ≤ ((Real.toNNReal C_real * ε⁻¹ ^ (Real.toNNReal t : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      refine ENNReal.coe_le_coe.mpr ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_rpow,
        NNReal.coe_inv, Real.coe_toNNReal C_real hC_nonneg, Real.coe_toNNReal t ht.le]
      exact hcard_real

/-- **Unconditional upper box-counting dimension bound**: for any hyperbolic bi-Lipschitz IFS
`IsBiLipschitzIFS K f c cBar` on $\mathbb{R}^d$, any subshift $Y \subseteq \{0, 1\}^{\mathbb{N}}$,
and any $H \ge 0$ such that $\sum_{n=0}^{\infty} \sum_{w \in \mathcal{L}_n(Y)} \bar{c}_w^t < \infty$
for every $t > H$, the subfractal $\mathcal{F}_Y$ satisfies
$\overline{\dim}_{\mathrm{B}}(\mathcal{F}_Y) \le H$. -/
theorem upperBoxDim_subfractal_le_of_summable {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (Y : Subshift Bool ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hsumm : ∀ t : ℝ, H < t →
      Summable fun n : ℕ ↦ ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t) :
    Metric.upperBoxDim (subfractal K f (Y : Set (ℕ → Bool))) ≤ ENNReal.ofReal H := by
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := K)) with hdiam0 | hdiam_pos
  · obtain ⟨x₀, hx₀⟩ := hIFS.nonempty_K
    have hK_sub : K ⊆ {x₀} := fun y hy ↦ Set.mem_singleton_iff.mpr <|
      dist_le_zero.mp ((Metric.dist_le_diam_of_mem hIFS.isBounded_K hy hx₀).trans_eq hdiam0.symm)
    rw [((Set.finite_singleton x₀).subset
      ((hIFS.subfractal_subset_K _).trans hK_sub)).upperBoxDim_eq_zero]
    exact zero_le
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have ht_gt : H < H + (δ : ℝ) := lt_add_of_pos_right H (NNReal.coe_pos.mpr hδ)
    obtain ⟨C, hC⟩ := hasBoxScaling_subfractal_of_summable hIFS hdiam_pos (hH.trans_lt ht_gt)
      (hsumm (H + (δ : ℝ)) ht_gt)
    refine (Metric.upperBoxDim_le_of_hasBoxScaling hC).trans_eq ?_
    change ENNReal.ofReal (H + (δ : ℝ)) = ENNReal.ofReal H + (δ : ℝ≥0∞)
    rw [ENNReal.ofReal_add hH δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Unconditional lower box-counting dimension upper bound**: under the summability hypotheses of
`upperBoxDim_subfractal_le_of_summable`, $\underline{\dim}_{\mathrm{B}}(\mathcal{F}_Y) \le H$. -/
theorem lowerBoxDim_subfractal_le_of_summable {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (Y : Subshift Bool ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hsumm : ∀ t : ℝ, H < t →
      Summable fun n : ℕ ↦ ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t) :
    Metric.lowerBoxDim (subfractal K f (Y : Set (ℕ → Bool))) ≤ ENNReal.ofReal H :=
  (Metric.lowerBoxDim_le_upperBoxDim _).trans
    (upperBoxDim_subfractal_le_of_summable hIFS Y hH hsumm)

/-- **Unconditional Hausdorff dimension upper bound**: under the summability hypotheses of
`upperBoxDim_subfractal_le_of_summable`, $\dim_{\mathrm{H}}(\mathcal{F}_Y) \le H$. -/
theorem dimH_subfractal_le_of_summable {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (Y : Subshift Bool ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hsumm : ∀ t : ℝ, H < t →
      Summable fun n : ℕ ↦ ∑ w ∈ subshiftLangFinset Y n, (Dynamics.wordProd cBar w) ^ t) :
    dimH (subfractal K f (Y : Set (ℕ → Bool))) ≤ ENNReal.ofReal H :=
  (Metric.dimH_le_lowerBoxDim _).trans
    (lowerBoxDim_subfractal_le_of_summable hIFS Y hH hsumm)

end UpperBoxBound

/-! ### 3. Diameter Stopping-Word Cover $\mathcal{U}_r$ and Mass Distribution Bridge -/

section DiamStoppingWords

/-- The cutoff word length bounding `diamStoppingWords Y K f r`: the least $N \in \mathbb{N}$ such
that every allowable word of length $N$ has cell diameter strictly less than $r$ (or $0$ if no such
length exists). -/
noncomputable def diamStoppingCutoff {d : ℕ} (Y : Subshift Bool ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ w ∈ subshiftLangFinset Y N, Metric.diam (Dynamics.ifsCell f K w) < r
    then Nat.find h else 0

/-- Definitional expansion of `diamStoppingCutoff`. -/
theorem diamStoppingCutoff_def {d : ℕ} (Y : Subshift Bool ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diamStoppingCutoff Y K f r = by
      classical
      exact if h : ∃ N : ℕ, ∀ w ∈ subshiftLangFinset Y N, Metric.diam (Dynamics.ifsCell f K w) < r
        then Nat.find h else 0 := rfl

/-- The finite set of diameter stopping words at scale $r$: allowable nonempty words
$w \in \mathcal{L}(Y) \setminus \{\varepsilon\}$ of length at most `diamStoppingCutoff Y K f r`
satisfying $\mathrm{diam}(f_w(K)) < r \le \mathrm{diam}(f_{w^-}(K))$. Under `IsBiLipschitzIFS` and
$r > 0$, this captures every allowable stopping word without length truncation (see
`mem_diamStoppingWords_iff`). -/
noncomputable def diamStoppingWords {d : ℕ} (Y : Subshift Bool ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finset (List Bool) := by
  classical
  exact ((Finset.range (diamStoppingCutoff Y K f r + 1)).biUnion fun n ↦
    subshiftLangFinset Y n).filter fun w ↦
      w ≠ [] ∧ Metric.diam (Dynamics.ifsCell f K w) < r ∧
        r ≤ Metric.diam (Dynamics.ifsCell f K w.dropLast)

/-- Definitional expansion of `diamStoppingWords`. -/
theorem diamStoppingWords_def {d : ℕ} (Y : Subshift Bool ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diamStoppingWords Y K f r = by
      classical
      exact ((Finset.range (diamStoppingCutoff Y K f r + 1)).biUnion fun n ↦
        subshiftLangFinset Y n).filter fun w ↦
          w ≠ [] ∧ Metric.diam (Dynamics.ifsCell f K w) < r ∧
            r ≤ Metric.diam (Dynamics.ifsCell f K w.dropLast) := rfl

private lemma exists_cutoff_of_isBiLipschitzIFS {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar) (Y : Subshift Bool ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ w ∈ subshiftLangFinset Y N, Metric.diam (Dynamics.ifsCell f K w) < r := by
  have hcMax0 : 0 ≤ max (cBar false) (cBar true) := (hIFS.cBar_nonneg false).trans (le_max_left _ _)
  have hcMax1 : max (cBar false) (cBar true) < 1 :=
    max_lt (hIFS.cBar_lt_one false) (hIFS.cBar_lt_one true)
  have htend : Tendsto (fun n : ℕ ↦ (max (cBar false) (cBar true)) ^ n * Metric.diam K)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hcMax0 hcMax1).mul_const (Metric.diam K)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hr)).exists
  refine ⟨N, fun w hw ↦ ?_⟩
  exact ((hIFS.diam_ifsCell_le_pow w).trans_eq
    (by rw [(mem_subshiftLangFinset_iff.mp hw).1])).trans_lt hN

private lemma ifsCell_subset_of_prefix {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {u v : List Bool} (huv : u <+: v) :
    Dynamics.ifsCell f K v ⊆ Dynamics.ifsCell f K u := by
  rcases huv with ⟨t, rfl⟩
  rw [Dynamics.ifsCell_append, Dynamics.ifsCell_def]
  exact Set.image_mono (Dynamics.ifsCell_subset_of_mapsTo (fun i ↦ hIFS.image_subset_K i) t)

/-- Exact membership characterization of `diamStoppingWords Y K f r` under `IsBiLipschitzIFS` and
$0 < r$. -/
theorem mem_diamStoppingWords_iff {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {Y : Subshift Bool ℕ} {r : ℝ} (hr : 0 < r) {w : List Bool} :
    w ∈ diamStoppingWords Y K f r ↔
      w ∈ prefixLanguage (Y : Set (ℕ → Bool)) ∧ w ≠ [] ∧
        Metric.diam (Dynamics.ifsCell f K w) < r ∧
        r ≤ Metric.diam (Dynamics.ifsCell f K w.dropLast) := by
  classical
  have hex := exists_cutoff_of_isBiLipschitzIFS hIFS Y hr
  have hcut_spec : ∀ u ∈ subshiftLangFinset Y (diamStoppingCutoff Y K f r),
      Metric.diam (Dynamics.ifsCell f K u) < r := by
    rw [diamStoppingCutoff_def, dite_eq_left hex]; exact Nat.find_spec hex
  rw [diamStoppingWords_def]
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_subshiftLangFinset_iff]
  refine ⟨fun ⟨⟨_, _, _, hwL⟩, hrest⟩ ↦ ⟨hwL, hrest⟩, fun ⟨hwL, hw_ne, hlt, hge⟩ ↦
    ⟨⟨w.length, ?_, rfl, hwL⟩, hw_ne, hlt, hge⟩⟩
  by_contra hnot
  set N := diamStoppingCutoff Y K f r
  have hN_le : N ≤ w.dropLast.length := by
    rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hw_ne; omega
  let u : List Bool := w.dropLast.take N
  have hu_pre : u <+: w.dropLast := List.take_prefix N w.dropLast
  have hu_mem : u ∈ subshiftLangFinset Y N := mem_subshiftLangFinset_iff.mpr
    ⟨by rw [List.length_take]; exact Nat.min_eq_left hN_le,
      mem_prefixLanguage_of_isPrefix (hu_pre.trans (List.dropLast_prefix w)) hwL⟩
  linarith [hcut_spec u hu_mem,
    Metric.diam_mono (ifsCell_subset_of_prefix hIFS hu_pre) (hIFS.isCompact_ifsCell u).isBounded]

/-- Distinct words in `diamStoppingWords Y K f r` are pairwise prefix-incomparable. -/
theorem pairwise_incomparable_diamStoppingWords {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (Y : Subshift Bool ℕ) {r : ℝ} (hr : 0 < r) :
    (diamStoppingWords Y K f r : Set (List Bool)).Pairwise fun u v ↦
      ¬ u <+: v ∧ ¬ v <+: u := by
  intro u hu v hv huv
  have hnot : ∀ a b : List Bool, a ∈ diamStoppingWords Y K f r →
      b ∈ diamStoppingWords Y K f r → a ≠ b → ¬ a <+: b := fun a b ha hb hab hpre ↦ by
    have ha' := (mem_diamStoppingWords_iff hIFS hr).mp ha
    have hb' := (mem_diamStoppingWords_iff hIFS hr).mp hb
    have hsub := ifsCell_subset_of_prefix hIFS (prefix_dropLast_of_prefix_ne hpre hab)
    linarith [ha'.2.2.1, hb'.2.2.2, Metric.diam_mono hsub (hIFS.isCompact_ifsCell a).isBounded]
  exact ⟨hnot u v hu hv huv, hnot v u hv hu huv.symm⟩

/-- For $0 < r \le \mathrm{diam}(K)$, every sequence $\tau \in Y$ admits a prefix word
$w \in \mathrm{diamStoppingWords}(Y, K, f, r)$, so $\tau \in [\![w]\!]$ and
$\pi(\tau) \in f_w(K)$. -/
theorem exists_prefix_mem_diamStoppingWords {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {Y : Subshift Bool ℕ} {r : ℝ} (hr : 0 < r) (hrK : r ≤ Metric.diam K)
    {τ : ℕ → Bool} (hτ : τ ∈ (Y : Set (ℕ → Bool))) :
    ∃ w ∈ diamStoppingWords Y K f r,
      τ ∈ PiNat.wordCylinder w ∧ ifsCodingMap K f τ ∈ Dynamics.ifsCell f K w := by
  have h0 : ¬ Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict τ 0)) < r := by
    rw [Dynamics.seqRestrict_zero, Dynamics.ifsCell_nil]; exact not_lt.mpr hrK
  obtain ⟨N, hN⟩ := exists_cutoff_of_isBiLipschitzIFS hIFS Y hr
  have hex : ∃ n : ℕ, Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict τ n)) < r :=
    ⟨N, hN _ (by rw [seqRestrict_eq_prefixWord]; exact prefixWord_mem_subshiftLangFinset hτ N)⟩
  obtain ⟨n, hn_pos, hn_lt, hn_ge⟩ := exists_prefix_stopping_nat h0 hex
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  refine ⟨Dynamics.seqRestrict τ (m + 1), (mem_diamStoppingWords_iff hIFS hr).mpr
    ⟨seqRestrict_mem_prefixLanguage hτ _, by simp [Dynamics.seqRestrict_succ], hn_lt, ?_⟩,
    mem_wordCylinder_seqRestrict τ (m + 1), hIFS.ifsCodingMap_mem_ifsCell τ (m + 1)⟩
  rw [seqRestrict_dropLast]; exact le_of_not_gt (by simpa using hn_ge)

private lemma pushforward_subfractal_ne_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    {Y : Subshift Bool ℕ} {ξ : Measure (ℕ → Bool)} (hξY : ξ (Y : Set (ℕ → Bool)) = 1) :
    (ξ.map (ifsCodingMap K f)) (subfractal K f (Y : Set (ℕ → Bool))) ≠ 0 := by
  have hsub_meas : MeasurableSet (subfractal K f (Y : Set (ℕ → Bool))) :=
    (hIFS.isCompact_subfractal Y.isClosed).isClosed.measurableSet
  have hge : (1 : ℝ≥0∞) ≤ (ξ.map (ifsCodingMap K f)) (subfractal K f (Y : Set (ℕ → Bool))) :=
    calc
      (1 : ℝ≥0∞) = ξ (Y : Set (ℕ → Bool)) := hξY.symm
      _ ≤ ξ (ifsCodingMap K f ⁻¹' subfractal K f (Y : Set (ℕ → Bool))) :=
        measure_mono (Set.subset_preimage_image _ _)
      _ = (ξ.map (ifsCodingMap K f)) (subfractal K f (Y : Set (ℕ → Bool))) :=
        (Measure.map_apply hIFS.measurable_ifsCodingMap hsub_meas).symm
  exact ne_of_gt (zero_lt_one.trans_le hge)

private theorem dimH_subfractal_ge_of_diamStoppingWords_overlap {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hdiam : 0 < Metric.diam K) {Y : Subshift Bool ℕ}
    {h K₂ : ℝ} (hh : 0 ≤ h) (hK₂ : 0 < K₂)
    {ξ : Measure (ℕ → Bool)} [IsProbabilityMeasure ξ]
    (hξY : ξ (Y : Set (ℕ → Bool)) = 1)
    (hξ_cyl : ∀ w : List Bool,
      ξ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ h))
    {M : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hoverlap : ∀ x ∈ subfractal K f (Y : Set (ℕ → Bool)), ∀ r ∈ Ioo (0 : ℝ) r₀,
      ∀ s : Finset (List Bool),
        (∀ w ∈ s, w ∈ diamStoppingWords Y K f r ∧
          (Dynamics.ifsCell f K w ∩ Metric.ball x r).Nonempty) → s.card ≤ M) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (Y : Set (ℕ → Bool))) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := ξ.map (ifsCodingMap K f)
  have hξ_compl : ξ ((Y : Set (ℕ → Bool))ᶜ) = 0 := by
    have hcompl := prob_compl_eq_one_sub (μ := ξ) (s := (Y : Set (ℕ → Bool)))
      Y.isClosed.measurableSet
    rw [hξY, tsub_self] at hcompl; exact hcompl
  let C : ℝ := ((M : ℝ) + 1) * K₂ / (Metric.diam K) ^ h
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul
    (pushforward_subfractal_ne_zero hIFS hξY) fun x hx ↦ ⟨C, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hdiam)] with r ⟨hr_pos, hr_lt⟩
  let L : Finset (List Bool) :=
    (diamStoppingWords Y K f r).filter fun w ↦
      (Dynamics.ifsCell f K w ∩ Metric.ball x r).Nonempty
  have hpre_sub : (Y : Set (ℕ → Bool)) ∩ ifsCodingMap K f ⁻¹' Metric.ball x r ⊆
      ⋃ w ∈ (L : Set (List Bool)), PiNat.wordCylinder w := fun τ ⟨hτY, hτ_ball⟩ ↦ by
    obtain ⟨w, hwW, hτ_cyl, hπ_cell⟩ := exists_prefix_mem_diamStoppingWords hIFS hr_pos
      (hr_lt.trans_le (min_le_right _ _)).le hτY
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hwW, ⟨ifsCodingMap K f τ, hπ_cell, hτ_ball⟩⟩), hτ_cyl⟩
  have hμ_ball : μ (Metric.ball x r) ≤ ∑ w ∈ L, ξ (PiNat.wordCylinder w) := by
    rw [Measure.map_apply hIFS.measurable_ifsCodingMap Metric.isOpen_ball.measurableSet]
    have hsplit : ξ (ifsCodingMap K f ⁻¹' Metric.ball x r) ≤
        ξ ((Y : Set (ℕ → Bool)) ∩ ifsCodingMap K f ⁻¹' Metric.ball x r) := by
      calc
        ξ (ifsCodingMap K f ⁻¹' Metric.ball x r)
            ≤ ξ (((Y : Set (ℕ → Bool)) ∩ ifsCodingMap K f ⁻¹' Metric.ball x r) ∪
                (Y : Set (ℕ → Bool))ᶜ) :=
          measure_mono fun τ hτ ↦ (em (τ ∈ (Y : Set (ℕ → Bool)))).elim
            (fun h ↦ Or.inl ⟨h, hτ⟩) Or.inr
        _ ≤ ξ ((Y : Set (ℕ → Bool)) ∩ ifsCodingMap K f ⁻¹' Metric.ball x r) +
              ξ ((Y : Set (ℕ → Bool))ᶜ) := measure_union_le _ _
        _ = ξ ((Y : Set (ℕ → Bool)) ∩ ifsCodingMap K f ⁻¹' Metric.ball x r) := by
          rw [hξ_compl, add_zero]
    exact hsplit.trans ((measure_mono hpre_sub).trans (measure_biUnion_finset_le L _))
  have hterm : ∀ w ∈ L,
      ξ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K₂ * (r / Metric.diam K) ^ h) := fun w hw ↦ by
    have hdiam_lt := ((mem_diamStoppingWords_iff hIFS hr_pos).mp (Finset.mem_filter.mp hw).1).2.2.1
    have hcw_le : Dynamics.wordProd c w ≤ r / Metric.diam K :=
      (le_div_iff₀ hdiam).mpr ((hIFS.diam_ifsCell_bounds w).1.trans hdiam_lt.le)
    exact (hξ_cyl w).trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Dynamics.wordProd_nonneg hIFS.c_nonneg w) hcw_le hh) hK₂.le
  have hL_card : L.card ≤ M :=
    hoverlap x hx r ⟨hr_pos, hr_lt.trans_le (min_le_left _ _)⟩ L fun _ hw ↦ Finset.mem_filter.mp hw
  calc
    μ (Metric.ball x r) ≤ ∑ w ∈ L, ξ (PiNat.wordCylinder w) := hμ_ball
    _ ≤ ∑ _w ∈ L, ENNReal.ofReal (K₂ * (r / Metric.diam K) ^ h) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((L.card : ℝ) * (K₂ * (r / Metric.diam K) ^ h)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C * r ^ h) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.div_rpow hr_pos.le hdiam.le]; dsimp only [C]
      have hcard_r : (L.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hL_card.trans (Nat.le_succ M)
      calc
        (L.card : ℝ) * (K₂ * (r ^ h / Metric.diam K ^ h))
            ≤ ((M : ℝ) + 1) * (K₂ * (r ^ h / Metric.diam K ^ h)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = ((M : ℝ) + 1) * K₂ / Metric.diam K ^ h * r ^ h := by ring

end DiamStoppingWords

/-! ### 4. Three Callback-Free Geometric Lower-Bound Engines -/

section GeometricLowerBounds

private lemma exists_pos_dist_of_disjoint_isCompact {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
    (hA.prod hB).exists_isMinOn (hAne.prod hBne) continuous_dist.continuousOn
  exact ⟨dist a₀ b₀, dist_pos.mpr fun heq ↦ Set.disjoint_left.mp hdisj ha₀ (heq ▸ hb₀),
    fun a ha b hb ↦ hmin (Set.mk_mem_prod ha hb)⟩

/-- **Strong-separation Hausdorff dimension lower bound**: for any hyperbolic bi-Lipschitz IFS
`IsBiLipschitzIFS K f c cBar` with disjoint branch images
$f_{\mathrm{false}}(K) \cap f_{\mathrm{true}}(K) = \emptyset$, any subshift $Y$, and any Borel
measure $\xi$ with $\xi(Y) = 1$ and $\xi([\![w]\!]) \le K_2 c_w^h$ ($h \ge 0$,
$K_2 > 0$), we have $h \le \dim_{\mathrm{H}}(\mathcal{F}_Y)$. -/
theorem dimH_subfractal_ge_of_disjoint {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hdisj : Disjoint (f false '' K) (f true '' K))
    {Y : Subshift Bool ℕ} {h K₂ : ℝ} (hh : 0 ≤ h) (hK₂ : 0 < K₂)
    {ξ : Measure (ℕ → Bool)}
    (hξY : ξ (Y : Set (ℕ → Bool)) = 1)
    (hξ_cyl : ∀ w : List Bool,
      ξ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ h)) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (Y : Set (ℕ → Bool))) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_disjoint_isCompact
    (hIFS.isCompact_K.image_of_continuousOn (hIFS.continuousOn false))
    (hIFS.isCompact_K.image_of_continuousOn (hIFS.continuousOn true))
    (hIFS.nonempty_K.image _) (hIFS.nonempty_K.image _) hdisj
  have hsep_symm : ∀ {i j : Bool}, i ≠ j → ∀ a ∈ f i '' K, ∀ b ∈ f j '' K, δ ≤ dist a b := by
    intro i j hij a ha b hb
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hsep a ha b hb
    · rw [dist_comm]; exact hsep b hb a ha
    · exact (hij rfl).elim
  let cMax : ℝ := max (c false) (c true)
  have hcMax0 : 0 ≤ cMax := (hIFS.c_nonneg false).trans (le_max_left _ _)
  have hcMax1 : cMax < 1 := max_lt ((hIFS.c_le_cBar false).trans_lt (hIFS.cBar_lt_one false))
    ((hIFS.c_le_cBar true).trans_lt (hIFS.cBar_lt_one true))
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul
    (pushforward_subfractal_ne_zero hIFS hξY) fun x hx ↦ ⟨K₂ / δ ^ h, by positivity, ?_⟩
  rcases mem_subfractal_iff.mp hx with ⟨ω₀, -, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr_pos, hr_lt⟩
  have h0 : ¬ Dynamics.wordProd c (Dynamics.seqRestrict ω₀ 0) < r / δ := by
    rw [Dynamics.seqRestrict_zero, Dynamics.wordProd_nil, not_lt]
    exact (div_le_one hδ).mpr hr_lt.le
  obtain ⟨N, hN⟩ := exists_nat_pow_lt_of_pos hcMax0 hcMax1 (div_pos hr_pos hδ)
  have hex : ∃ n : ℕ, Dynamics.wordProd c (Dynamics.seqRestrict ω₀ n) < r / δ :=
    ⟨N, ((wordProd_le_max_pow_local hIFS.c_nonneg _).trans_eq
      (by rw [Dynamics.length_seqRestrict])).trans_lt hN⟩
  obtain ⟨n, hn_pos, hn_lt, hn_ge⟩ := exists_prefix_stopping_nat h0 hex
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  let w : List Bool := Dynamics.seqRestrict ω₀ (m + 1)
  have hpre_sub : ifsCodingMap K f ⁻¹' Metric.ball (ifsCodingMap K f ω₀) r ⊆
      PiNat.wordCylinder w := fun τ hτ_ball ↦ by
    rw [mem_preimage, Metric.mem_ball] at hτ_ball
    by_contra hnot
    have hex_ne : ∃ k < m + 1, τ k ≠ ω₀ k := by
      by_contra hall; push Not at hall
      refine hnot (PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_)
      have him : i < m + 1 := by simpa [w, Dynamics.length_seqRestrict] using hi
      rw [(PiNat.mem_wordCylinder_iff.mp (mem_wordCylinder_seqRestrict ω₀ (m + 1)) i hi).symm]
      exact hall i him
    classical
    let k : ℕ := Nat.find hex_ne
    have hk_spec : k < m + 1 ∧ τ k ≠ ω₀ k := Nat.find_spec hex_ne
    have hk_min : ∀ j < k, τ j = ω₀ j := fun j hj ↦ by
      by_contra hne; exact Nat.find_min hex_ne hj ⟨hj.trans hk_spec.1, hne⟩
    let u : List Bool := Dynamics.seqRestrict ω₀ k
    have hτ_u : Dynamics.seqRestrict τ k = u := by
      have h1 : τ ∈ PiNat.wordCylinder u := PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
        have hik : i < k := by simpa [u, Dynamics.length_seqRestrict] using hi
        rw [(PiNat.mem_wordCylinder_iff.mp (mem_wordCylinder_seqRestrict ω₀ k) i hi).symm]
        exact hk_min i hik
      simpa [u, Dynamics.length_seqRestrict] using seqRestrict_eq_of_mem_wordCylinder h1
    have hπτ : ifsCodingMap K f τ =
        Dynamics.wordMap f u (ifsCodingMap K f (Dynamics.seqShift^[k] τ)) := by
      conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift τ k, hτ_u]
      exact hIFS.ifsCodingMap_seqAppendWord u _
    have hπω : ifsCodingMap K f ω₀ =
        Dynamics.wordMap f u (ifsCodingMap K f (Dynamics.seqShift^[k] ω₀)) := by
      conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift ω₀ k]
      exact hIFS.ifsCodingMap_seqAppendWord u _
    have hmem_τ : ifsCodingMap K f (Dynamics.seqShift^[k] τ) ∈ f (τ k) '' K := by
      have h1 := hIFS.ifsCodingMap_mem_ifsCell (Dynamics.seqShift^[k] τ) 1
      rwa [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_zero, Dynamics.ifsCell_singleton,
        Dynamics.seqShift_iterate, zero_add] at h1
    have hmem_ω : ifsCodingMap K f (Dynamics.seqShift^[k] ω₀) ∈ f (ω₀ k) '' K := by
      have h1 := hIFS.ifsCodingMap_mem_ifsCell (Dynamics.seqShift^[k] ω₀) 1
      rwa [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_zero, Dynamics.ifsCell_singleton,
        Dynamics.seqShift_iterate, zero_add] at h1
    have hu_pre : u <+: Dynamics.seqRestrict ω₀ m := by
      have htake : (Dynamics.seqRestrict ω₀ m).take k = u :=
        Dynamics.wordTruncate_seqRestrict (Nat.le_of_lt_succ hk_spec.1)
      rw [← htake]; exact List.take_prefix k _
    have hc_u_ge : r / δ ≤ Dynamics.wordProd c u :=
      (le_of_not_gt (by simpa using hn_ge)).trans (wordProd_anti_of_prefix hIFS.c_nonneg
        (fun i ↦ (hIFS.c_le_cBar i).trans (hIFS.cBar_lt_one i).le) hu_pre)
    have hdist_ge : r ≤ dist (ifsCodingMap K f τ) (ifsCodingMap K f ω₀) := by
      rw [hπτ, hπω]
      calc
        r = (r / δ) * δ := by field_simp [hδ.ne']
        _ ≤ Dynamics.wordProd c u * δ := mul_le_mul_of_nonneg_right hc_u_ge hδ.le
        _ ≤ Dynamics.wordProd c u *
              dist (ifsCodingMap K f (Dynamics.seqShift^[k] τ))
                (ifsCodingMap K f (Dynamics.seqShift^[k] ω₀)) :=
          mul_le_mul_of_nonneg_left (hsep_symm hk_spec.2 _ hmem_τ _ hmem_ω)
            (Dynamics.wordProd_nonneg hIFS.c_nonneg u)
        _ ≤ dist (Dynamics.wordMap f u (ifsCodingMap K f (Dynamics.seqShift^[k] τ)))
              (Dynamics.wordMap f u (ifsCodingMap K f (Dynamics.seqShift^[k] ω₀))) :=
          (hIFS.dist_wordMap_bounds u _ (hIFS.image_subset_K _ hmem_τ)
            _ (hIFS.image_subset_K _ hmem_ω)).1
    linarith
  calc
    (ξ.map (ifsCodingMap K f)) (Metric.ball (ifsCodingMap K f ω₀) r)
        = ξ (ifsCodingMap K f ⁻¹' Metric.ball (ifsCodingMap K f ω₀) r) :=
      Measure.map_apply hIFS.measurable_ifsCodingMap Metric.isOpen_ball.measurableSet
    _ ≤ ξ (PiNat.wordCylinder w) := measure_mono hpre_sub
    _ ≤ ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ h) := hξ_cyl w
    _ ≤ ENNReal.ofReal (K₂ / δ ^ h * r ^ h) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show K₂ / δ ^ h * r ^ h = K₂ * (r / δ) ^ h by
        rw [Real.div_rpow hr_pos.le hδ.le]; ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Dynamics.wordProd_nonneg hIFS.c_nonneg w) hn_lt.le hh) hK₂.le

/-- **Conformal-IFS Hausdorff dimension lower bound**: on a nontrivial Euclidean space
$\mathbb{R}^d$, for any hyperbolic bi-Lipschitz IFS `IsBiLipschitzIFS K f c cBar` that is also a
conformal IFS `Dynamics.IsConformalIFS f K U`, any subshift $Y$, and any Borel probability measure
$\xi$ with $\xi(Y) = 1$ and $\xi([\![w]\!]) \le K_2 c_w^h$ ($h \ge 0$, $K_2 > 0$), we have
$h \le \dim_{\mathrm{H}}(\mathcal{F}_Y)$. -/
theorem dimH_subfractal_ge_of_isConformalIFS {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c cBar : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c cBar)
    (hcifs : Dynamics.IsConformalIFS f K U)
    {Y : Subshift Bool ℕ} {h K₂ : ℝ} (hh : 0 ≤ h) (hK₂ : 0 < K₂)
    {ξ : Measure (ℕ → Bool)} [IsProbabilityMeasure ξ]
    (hξY : ξ (Y : Set (ℕ → Bool)) = 1)
    (hξ_cyl : ∀ w : List Bool,
      ξ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ h)) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (Y : Set (ℕ → Bool))) := by
  classical
  obtain ⟨D₁, hD₁_ge1, hdiamX⟩ := hcifs.exists_diam_image_X_bounds
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := hcifs.bdp
  obtain ⟨M, -, hbo⟩ := hcifs.exists_bounded_overlap
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  let dMin : ℝ := min (Dynamics.derivSupNorm f U [false]) (Dynamics.derivSupNorm f U [true])
  have hdMin_pos : 0 < dMin :=
    lt_min (hcifs.derivSupNorm_pos [false]) (hcifs.derivSupNorm_pos [true])
  let κ : ℝ := dMin / (D₁ ^ 2 * K_bdp)
  have hκ_pos : 0 < κ := by positivity
  let N_cov : ℕ := ⌈(1 + 2 / κ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))⌉₊
  refine dimH_subfractal_ge_of_diamStoppingWords_overlap hIFS hcifs.diam_X_pos hh hK₂ hξY hξ_cyl
    (M := N_cov * M) (r₀ := 1) zero_lt_one fun x _ r ⟨hr_pos, _⟩ s hs ↦ ?_
  have hdiam_low : ∀ w ∈ s, κ * r ≤ Metric.diam (Dynamics.wordMap f w '' K) := fun w hw ↦ by
    rcases (mem_diamStoppingWords_iff hIFS hr_pos).mp (hs w hw).1 with ⟨_, hw_ne, _, hdrop_ge⟩
    have hsn_drop : r / D₁ ≤ Dynamics.derivSupNorm f U w.dropLast := by
      rw [div_le_iff₀ hD₁_pos, mul_comm]; rw [Dynamics.ifsCell_def] at hdrop_ge
      exact hdrop_ge.trans (hdiamX w.dropLast).2
    have hsn_w : K_bdp⁻¹ * Dynamics.derivSupNorm f U w.dropLast * dMin ≤
        Dynamics.derivSupNorm f U w := by
      conv_rhs => rw [← List.dropLast_append_getLast hw_ne]
      have hfac : 0 ≤ K_bdp⁻¹ * Dynamics.derivSupNorm f U w.dropLast :=
        mul_nonneg (inv_nonneg.mpr hK_pos.le) (Dynamics.derivSupNorm_nonneg f U _)
      refine (mul_le_mul_of_nonneg_left ?_ hfac).trans
        (hcifs.le_derivSupNorm_append hK_pos hbdp w.dropLast [w.getLast hw_ne])
      cases w.getLast hw_ne <;> [exact min_le_left _ _; exact min_le_right _ _]
    calc
      κ * r = D₁⁻¹ * (K_bdp⁻¹ * (r / D₁) * dMin) := by
        dsimp only [κ]; field_simp [hD₁_pos.ne', hK_pos.ne']
      _ ≤ D₁⁻¹ * (K_bdp⁻¹ * Dynamics.derivSupNorm f U w.dropLast * dMin) := by gcongr
      _ ≤ D₁⁻¹ * Dynamics.derivSupNorm f U w :=
        mul_le_mul_of_nonneg_left hsn_w (inv_nonneg.mpr hD₁_pos.le)
      _ ≤ Metric.diam (Dynamics.wordMap f w '' K) := (hdiamX w).1
  let ρ : ℝ := (2 * κ) * r; have hρ_pos : 0 < ρ := mul_pos (mul_pos two_pos hκ_pos) hr_pos
  have hsub_pair : (s : Set (List Bool)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u :=
    (pairwise_incomparable_diamStoppingWords hIFS Y hr_pos).mono
      (Finset.coe_subset.mpr fun w hw ↦ (hs w hw).1)
  let δ_rad : ℝ≥0 := Real.toNNReal (κ * r)
  have hδ_pos : 0 < δ_rad := Real.toNNReal_pos.mpr (mul_pos hκ_pos hr_pos)
  obtain ⟨Nnet, _, hNnet_cov, hNnet_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := EuclideanSpace ℝ (Fin d))
      (x := x) (r := Real.toNNReal r) (ε := δ_rad) hδ_pos.ne'
      (Metric.ball_subset_closedBall.trans (by rw [Real.coe_toNNReal r hr_pos.le]))
  have hNnet_le : Nnet.card ≤ N_cov := by
    have hreal : (Nnet.card : ℝ) ≤
        (1 + 2 / κ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      refine hNnet_card.trans_eq ?_
      congr 1
      rw [Real.coe_toNNReal r hr_pos.le,
        Real.coe_toNNReal (κ * r) (mul_pos hκ_pos hr_pos).le]
      field_simp [hκ_pos.ne', hr_pos.ne']
    exact (Nat.cast_le (α := ℝ)).mp (hreal.trans (Nat.le_ceil _))
  let slice : EuclideanSpace ℝ (Fin d) → Finset (List Bool) := fun y ↦
    s.filter fun w ↦ (Metric.ball y ρ ∩ (Dynamics.wordMap f w '' K)).Nonempty
  have hs_sub : s ⊆ Nnet.biUnion slice := fun w hw ↦ by
    obtain ⟨p, hp_cell, hp_ball⟩ := (hs w hw).2
    obtain ⟨y, hyN, hpy⟩ := hNnet_cov hp_ball
    refine Finset.mem_biUnion.mpr ⟨y, hyN, Finset.mem_filter.mpr ⟨hw, p, ?_, ?_⟩⟩
    · rw [Metric.mem_ball]
      have hdist_le : dist p y ≤ κ * r := by
        have h1 := (ENNReal.toReal_le_toReal (edist_ne_top p y) ENNReal.coe_ne_top).mpr hpy
        simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, δ_rad,
          Real.coe_toNNReal _ (mul_pos hκ_pos hr_pos).le] using h1
      dsimp only [ρ]; linarith [mul_pos hκ_pos hr_pos]
    · rwa [Dynamics.ifsCell_def] at hp_cell
  have hslice_card : ∀ y ∈ Nnet, (slice y).card ≤ M := fun y _ ↦
    hbo y hρ_pos (slice y) (hsub_pair.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      fun w hw ↦ ⟨(Finset.mem_filter.mp hw).2, by
        rw [show ρ / 2 = κ * r by dsimp only [ρ]; ring]
        exact hdiam_low w (Finset.mem_filter.mp hw).1⟩
  calc
    s.card ≤ (Nnet.biUnion slice).card := Finset.card_le_card hs_sub
    _ ≤ ∑ y ∈ Nnet, (slice y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Nnet, M := Finset.sum_le_sum hslice_card
    _ = Nnet.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N_cov * M := Nat.mul_le_mul_right M hNnet_le

private lemma ball_subset_image_ball_of_similarity {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v₀ : EuclideanSpace ℝ (Fin d)} {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hsim : ∀ x ∈ Metric.closedBall v₀ ρ, ∀ y ∈ Metric.closedBall v₀ ρ,
      dist (g x) (g y) = α * dist x y) :
    Metric.ball (g v₀) (α * ρ) ⊆ g '' Metric.ball v₀ ρ := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ : E → E := fun u ↦ α⁻¹ • (g (v₀ + u) - g v₀)
  have hΦ_norm : ∀ u : E, ‖u‖ ≤ ρ → ‖Φ u‖ = ‖u‖ := fun u hu ↦ by
    have hu_cb : v₀ + u ∈ Metric.closedBall v₀ ρ := by simpa [Metric.mem_closedBall] using hu
    dsimp only [Φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm,
      hsim (v₀ + u) hu_cb v₀ (Metric.mem_closedBall_self hρ.le), dist_self_add_left,
      inv_mul_cancel_left₀ hα.ne']
  have hΦ_sub : ∀ u v : E, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖Φ u - Φ v‖ = ‖u - v‖ := fun u v hu hv ↦ by
    have hu_cb : v₀ + u ∈ Metric.closedBall v₀ ρ := by simpa [Metric.mem_closedBall] using hu
    have hv_cb : v₀ + v ∈ Metric.closedBall v₀ ρ := by simpa [Metric.mem_closedBall] using hv
    dsimp only [Φ]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm,
      hsim (v₀ + u) hu_cb (v₀ + v) hv_cb, dist_add_left, dist_eq_norm,
      inv_mul_cancel_left₀ hα.ne']
  have hΦ_inner : ∀ u v : E, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → @inner ℝ E _ (Φ u) (Φ v) = @inner ℝ E _ u v := by
    intro u v hu hv
    have h1 := norm_sub_sq_real (Φ u) (Φ v); have h2 := norm_sub_sq_real u v
    rw [hΦ_sub u v hu hv, hΦ_norm u hu, hΦ_norm v hv] at h1; linarith
  have hΦ_smul : ∀ (s : ℝ) (u : E), ‖u‖ ≤ ρ → ‖s • u‖ ≤ ρ → Φ (s • u) = s • Φ u := by
    intro s u hu hsu
    refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
    have hsq : ‖Φ (s • u) - s • Φ u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hΦ_norm (s • u) hsu, real_inner_smul_right,
        hΦ_inner (s • u) u hsu hu, norm_smul, norm_smul, hΦ_norm u hu, real_inner_smul_left,
        real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    nlinarith [norm_nonneg (Φ (s • u) - s • Φ u)]
  have hΦ_add : ∀ u v : E, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖u + v‖ ≤ ρ → Φ (u + v) = Φ u + Φ v := by
    intro u v hu hv huv
    refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
    have hsq : ‖Φ (u + v) - (Φ u + Φ v)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, hΦ_norm (u + v) huv,
        hΦ_norm u hu, hΦ_norm v hv, hΦ_inner (u + v) u huv hu, hΦ_inner (u + v) v huv hv,
        hΦ_inner u v hu hv, norm_add_sq_real, inner_add_left, inner_add_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
      ring
    nlinarith [norm_nonneg (Φ (u + v) - (Φ u + Φ v))]
  let L_fun : E → E := fun u ↦ if u = 0 then 0 else (2 * ‖u‖ / ρ) • Φ ((ρ / (2 * ‖u‖)) • u)
  have hL_eq_of_le : ∀ {u : E} {t : ℝ}, 0 < t → ‖t • u‖ ≤ ρ → L_fun u = t⁻¹ • Φ (t • u) := by
    intro u t ht htu
    by_cases hu0 : u = 0
    · subst hu0; simp [L_fun, Φ]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let s : ℝ := ρ / (2 * ‖u‖); have hs_pos : 0 < s := by positivity
      have hsu : ‖s • u‖ ≤ ρ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have : s * ‖u‖ = ρ / 2 := by dsimp only [s]; field_simp [hun.ne']
        linarith
      have hL_u : L_fun u = s⁻¹ • Φ (s • u) := by
        dsimp only [L_fun]
        rw [ite_eq_right hu0, show 2 * ‖u‖ / ρ = s⁻¹ by dsimp only [s]; rw [inv_div]]
      rw [hL_u]
      rcases le_total t s with hts | hst
      · have hratio : (t / s) • (s • u) = t • u := by rw [smul_smul, div_mul_cancel₀ t hs_pos.ne']
        have hstep : Φ (t • u) = (t / s) • Φ (s • u) := by
          rw [← hratio]; exact hΦ_smul (t / s) (s • u) hsu (hratio ▸ htu)
        rw [hstep, smul_smul t⁻¹ (t / s) (Φ (s • u)),
          show t⁻¹ * (t / s) = s⁻¹ by field_simp [ht.ne', hs_pos.ne']]
      · have hratio : (s / t) • (t • u) = s • u := by rw [smul_smul, div_mul_cancel₀ s ht.ne']
        have hstep : Φ (s • u) = (s / t) • Φ (t • u) := by
          rw [← hratio]; exact hΦ_smul (s / t) (t • u) htu (hratio ▸ hsu)
        rw [hstep, smul_smul s⁻¹ (s / t) (Φ (t • u)),
          show s⁻¹ * (s / t) = t⁻¹ by field_simp [ht.ne', hs_pos.ne']]
  have hL_on_ball : ∀ u : E, ‖u‖ ≤ ρ → L_fun u = Φ u := fun u hu ↦ by
    simpa using hL_eq_of_le (t := 1) zero_lt_one (by simpa using hu)
  have hL_norm : ∀ u : E, ‖L_fun u‖ = ‖u‖ := fun u ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp [L_fun]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let t : ℝ := ρ / (2 * ‖u‖); have ht : 0 < t := by positivity
      have htu : ‖t • u‖ ≤ ρ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        have : t * ‖u‖ = ρ / 2 := by dsimp only [t]; field_simp [hun.ne']
        linarith
      rw [hL_eq_of_le ht htu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        hΦ_norm _ htu, norm_smul, Real.norm_of_nonneg ht.le, inv_mul_cancel_left₀ ht.ne']
  have hL_add : ∀ u v : E, L_fun (u + v) = L_fun u + L_fun v := fun u v ↦ by
    let M : ℝ := ‖u‖ + ‖v‖ + 1; have hM : 0 < M := by positivity
    let t : ℝ := ρ / M; have ht : 0 < t := div_pos hρ hM
    have htu : ‖t • u‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [norm_nonneg u, norm_nonneg v]
    have htv : ‖t • v‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [norm_nonneg u, norm_nonneg v]
    have htuv : ‖t • (u + v)‖ ≤ ρ := by
      rw [smul_add]
      calc
        ‖t • u + t • v‖ ≤ ‖t • u‖ + ‖t • v‖ := norm_add_le _ _
        _ = t * (‖u‖ + ‖v‖) := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le]; ring
        _ ≤ ρ := by
          dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hM]
          nlinarith [norm_nonneg u, norm_nonneg v]
    rw [hL_eq_of_le ht htuv, hL_eq_of_le ht htu, hL_eq_of_le ht htv, smul_add,
      hΦ_add (t • u) (t • v) htu htv (by rwa [← smul_add]), smul_add]
  have hL_smul : ∀ (c : ℝ) (u : E), L_fun (c • u) = c • L_fun u := fun c u ↦ by
    let M : ℝ := (|c| + 1) * ‖u‖ + 1; have hM : 0 < M := by positivity
    let t : ℝ := ρ / M; have ht : 0 < t := div_pos hρ hM
    have htu : ‖t • u‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp only [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      have h1 : ‖u‖ ≤ M := by dsimp only [M]; nlinarith [abs_nonneg c, norm_nonneg u]
      nlinarith
    have htcu : ‖t • (c • u)‖ ≤ ρ := by
      rw [smul_comm, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp only [t]
      rw [show |c| * (ρ / M * ‖u‖) = ρ * (|c| * ‖u‖) / M by ring, div_le_iff₀ hM]
      have h1 : |c| * ‖u‖ ≤ M := by dsimp only [M]; nlinarith [abs_nonneg c, norm_nonneg u]
      nlinarith
    rw [hL_eq_of_le ht htcu, hL_eq_of_le ht htu, smul_comm t c u,
      hΦ_smul c (t • u) htu (by rwa [← smul_comm]), smul_comm]
  let L : E →ₗ[ℝ] E := { toFun := L_fun, map_add' := hL_add, map_smul' := hL_smul }
  have hL_inj : Function.Injective L := fun u v huv ↦ by
    have hsub0 : L_fun (u - v) = 0 := by change L (u - v) = 0; rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hL_norm (u - v), hsub0, norm_zero]))
  intro z hz
  obtain ⟨u, hu_eq⟩ := (LinearMap.injective_iff_surjective.mp hL_inj) (α⁻¹ • (z - g v₀))
  have hu_lt : ‖u‖ < ρ := by
    have hlu : ‖L u‖ = ‖u‖ := hL_norm u
    rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm] at hlu
    rw [← hlu, inv_mul_lt_iff₀ hα]; exact Metric.mem_ball.mp hz
  refine ⟨v₀ + u, by simpa [Metric.mem_ball] using hu_lt, ?_⟩
  have hΦu : Φ u = α⁻¹ • (z - g v₀) := (hL_on_ball u hu_lt.le).symm.trans hu_eq
  have hsmul : g (v₀ + u) - g v₀ = z - g v₀ := by
    have h1 := congrArg (fun w : E ↦ α • w) hΦu
    dsimp only [Φ] at h1
    rwa [smul_smul, mul_inv_cancel₀ hα.ne', one_smul,
      smul_smul, mul_inv_cancel₀ hα.ne', one_smul] at h1
  exact sub_left_inj.mp hsmul

/-- **Contracting-similarity OSC Hausdorff dimension lower bound**: for any hyperbolic
contracting-similarity IFS on $K \subseteq \mathbb{R}^d$ (`IsBiLipschitzIFS K f c c`, so
$\mathrm{dist}(f_i(x), f_i(y)) = c_i\, \mathrm{dist}(x, y)$ on $K$) satisfying Sattler's Open Set
Condition `SatisfiesSubfractalOSC K f`, any subshift $Y$, and any Borel probability measure $\xi$
with $\xi(Y) = 1$ and $\xi([\![w]\!]) \le K_2 c_w^h$ ($h \ge 0$, $K_2 > 0$), we have
$h \le \dim_{\mathrm{H}}(\mathcal{F}_Y)$. -/
theorem dimH_subfractal_ge_of_similarity_osc {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : Bool → ℝ} (hIFS : IsBiLipschitzIFS K f c c)
    (hOSC : SatisfiesSubfractalOSC K f)
    {Y : Subshift Bool ℕ} {h K₂ : ℝ} (hh : 0 ≤ h) (hK₂ : 0 < K₂)
    {ξ : Measure (ℕ → Bool)} [IsProbabilityMeasure ξ]
    (hξY : ξ (Y : Set (ℕ → Bool)) = 1)
    (hξ_cyl : ∀ w : List Bool,
      ξ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K₂ * (Dynamics.wordProd c w) ^ h)) :
    ENNReal.ofReal h ≤ dimH (subfractal K f (Y : Set (ℕ → Bool))) := by
  classical
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := hOSC.nontrivial
  have hdiamK : 0 < Metric.diam K := hOSC.diam_K_pos hIFS.isCompact_K
  obtain ⟨V, hV_open, ⟨v₀, hv₀⟩, hVK, hV_maps, hV_disj⟩ := hOSC
  obtain ⟨ρ₀, hρ₀, hball_V⟩ := Metric.isOpen_iff.mp hV_open v₀ hv₀
  let ρ : ℝ := ρ₀ / 2; have hρ : 0 < ρ := half_pos hρ₀
  have hcb_V : Metric.closedBall v₀ ρ ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans hball_V
  let cMin : ℝ := min (c false) (c true)
  have hcMin_pos : 0 < cMin := lt_min (hIFS.c_pos false) (hIFS.c_pos true)
  let δ : ℝ := cMin * ρ / Metric.diam K; have hδ_pos : 0 < δ := by positivity
  let dimE : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  let M : ℕ := ⌈((2 : ℝ) / δ) ^ dimE⌉₊
  refine dimH_subfractal_ge_of_diamStoppingWords_overlap hIFS hdiamK hh hK₂ hξY hξ_cyl
    (M := M) (r₀ := 1) zero_lt_one fun x _ r ⟨hr_pos, _⟩ s hs ↦ ?_
  have hpair : (s : Set (List Bool)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u :=
    (pairwise_incomparable_diamStoppingWords hIFS Y hr_pos).mono
      (Finset.coe_subset.mpr fun w hw ↦ (hs w hw).1)
  have hball_in_V : ∀ w ∈ s,
      Metric.ball (Dynamics.wordMap f w v₀) (δ * r) ⊆ Dynamics.wordMap f w '' V := fun w hw ↦ by
    rcases (mem_diamStoppingWords_iff hIFS hr_pos).mp (hs w hw).1 with ⟨_, hw_ne, _, hdrop_ge⟩
    have hsim : ∀ a ∈ Metric.closedBall v₀ ρ, ∀ b ∈ Metric.closedBall v₀ ρ,
        dist (Dynamics.wordMap f w a) (Dynamics.wordMap f w b) =
          Dynamics.wordProd c w * dist a b := fun a ha b hb ↦ by
      have hbds := hIFS.dist_wordMap_bounds w a (hVK (hcb_V ha)) b (hVK (hcb_V hb))
      exact le_antisymm hbds.2 hbds.1
    have hcw_ge : cMin * (r / Metric.diam K) ≤ Dynamics.wordProd c w :=
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hdiamK).mpr
        (hdrop_ge.trans (hIFS.diam_ifsCell_bounds w.dropLast).2)) hcMin_pos.le).trans
        (min_mul_wordProd_dropLast_le hIFS.c_nonneg hw_ne)
    have hrad_le : δ * r ≤ Dynamics.wordProd c w * ρ :=
      (show δ * r = (cMin * (r / Metric.diam K)) * ρ by dsimp only [δ]; ring) ▸
        mul_le_mul_of_nonneg_right hcw_ge hρ.le
    exact (Metric.ball_subset_ball hrad_le).trans <|
      (ball_subset_image_ball_of_similarity hρ (Dynamics.wordProd_pos hIFS.c_pos w) hsim).trans
        (Set.image_mono (Metric.ball_subset_closedBall.trans hcb_V))
  have hball_in_2r : ∀ w ∈ s,
      Metric.ball (Dynamics.wordMap f w v₀) (δ * r) ⊆ Metric.ball x (2 * r) := fun w hw ↦ by
    have hwW := (mem_diamStoppingWords_iff hIFS hr_pos).mp (hs w hw).1
    obtain ⟨p, hp_cell, hp_ball⟩ := (hs w hw).2
    have hcell_sub : Dynamics.ifsCell f K w ⊆ Metric.ball x (2 * r) := fun y hy ↦ by
      rw [Metric.mem_ball]
      have hpy := Metric.dist_le_diam_of_mem (hIFS.isCompact_ifsCell w).isBounded hy hp_cell
      linarith [dist_triangle y p x, Metric.mem_ball.mp hp_ball, hwW.2.2.1]
    exact (hball_in_V w hw).trans ((Set.image_mono hVK).trans (by rwa [← Dynamics.ifsCell_def]))
  let μV : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hdisj : Set.PairwiseDisjoint (s : Set (List Bool))
      fun w ↦ Metric.ball (Dynamics.wordMap f w v₀) (δ * r) := fun u hu v hv huv ↦
    (hIFS.disjoint_image_wordMap_of_not_isPrefix hVK hV_maps hV_disj
      (hpair hu hv huv).1 (hpair hu hv huv).2).mono (hball_in_V u hu) (hball_in_V v hv)
  have hV₁_ne0 : μV (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos μV 0 zero_lt_one).ne'
  have hvol_le : (s.card : ℝ≥0∞) * (ENNReal.ofReal ((δ * r) ^ dimE) *
      μV (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      ENNReal.ofReal ((2 * r) ^ dimE) * μV (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc
      (s.card : ℝ≥0∞) * (ENNReal.ofReal ((δ * r) ^ dimE) *
          μV (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
          = ∑ w ∈ s, μV (Metric.ball (Dynamics.wordMap f w v₀) (δ * r)) := by
            rw [Finset.sum_congr rfl fun w _ ↦
              Measure.addHaar_ball μV (Dynamics.wordMap f w v₀) (mul_pos hδ_pos hr_pos).le,
              Finset.sum_const, nsmul_eq_mul]
      _ = μV (⋃ w ∈ s, Metric.ball (Dynamics.wordMap f w v₀) (δ * r)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ μV (Metric.ball x (2 * r)) :=
          measure_mono (Set.iUnion₂_subset fun w hw ↦ hball_in_2r w hw)
      _ = ENNReal.ofReal ((2 * r) ^ dimE) *
          μV (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          Measure.addHaar_ball μV x (mul_pos two_pos hr_pos).le
  have hreal_le : (s.card : ℝ) * (δ * r) ^ dimE ≤ (2 * r) ^ dimE := by
    have hmul_cancel : (s.card : ℝ≥0∞) * ENNReal.ofReal ((δ * r) ^ dimE) ≤
        ENNReal.ofReal ((2 * r) ^ dimE) := by
      rw [← mul_assoc] at hvol_le
      exact (ENNReal.mul_le_mul_iff_left hV₁_ne0 measure_ball_lt_top.ne).mp hvol_le
    have htr := ENNReal.toReal_le_of_le_ofReal (by positivity) hmul_cancel
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at htr
  have hcard_real : (s.card : ℝ) ≤ ((2 : ℝ) / δ) ^ dimE := by
    rw [div_pow, le_div_iff₀ (pow_pos hδ_pos dimE)]
    refine le_of_mul_le_mul_right ?_ (pow_pos hr_pos dimE)
    calc
      (s.card : ℝ) * δ ^ dimE * r ^ dimE = (s.card : ℝ) * (δ * r) ^ dimE := by
        rw [mul_pow, mul_assoc]
      _ ≤ (2 * r) ^ dimE := hreal_le
      _ = (2 : ℝ) ^ dimE * r ^ dimE := mul_pow 2 r dimE
  exact (Nat.cast_le (α := ℝ)).mp (hcard_real.trans (Nat.le_ceil _))

end GeometricLowerBounds

/-! ### 5. Planar Shear Counterexample Refuting Lower Bound and Bounded Overlap under OSC Alone -/

section ShearCounterexample

/-- The compact unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
/-- Definitional expansion of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := rfl
/-- Membership characterization for `unitSquare2D`. -/
@[simp, grind =] theorem mem_unitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2D ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl

/-- The open unit square $(0, 1)^2 \subseteq \mathbb{R}^2$. -/
def openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
/-- Definitional expansion of `openUnitSquare2D`. -/
theorem openUnitSquare2D_def :
    openUnitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} :=
  rfl
/-- Membership characterization for `openUnitSquare2D`. -/
@[simp, grind =] theorem mem_openUnitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openUnitSquare2D ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := Iff.rfl

/-- Planar bi-Lipschitz shear IFS on $[0, 1]^2 \subseteq \mathbb{R}^2$:
$f_{\mathrm{false}}(x_0, x_1) = ((2 x_0 + x_1)/4,\, x_1/4)$ and
$f_{\mathrm{true}}(x_0, x_1) = (x_0/4,\, (x_0 + 2 x_1)/4)$. -/
noncomputable def shearCounterexampleIFS (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  match b with
  | false => WithLp.toLp 2 ![(2 * x 0 + x 1) / 4, x 1 / 4]
  | true => WithLp.toLp 2 ![x 0 / 4, (x 0 + 2 * x 1) / 4]
/-- Definitional expansion of `shearCounterexampleIFS`. -/
theorem shearCounterexampleIFS_def (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    shearCounterexampleIFS b x = match b with
      | false => WithLp.toLp 2 ![(2 * x 0 + x 1) / 4, x 1 / 4]
      | true => WithLp.toLp 2 ![x 0 / 4, (x 0 + 2 * x 1) / 4] := rfl
/-- Evaluation of the `false` branch of `shearCounterexampleIFS`. -/
@[simp, grind =] theorem shearCounterexampleIFS_false (x : EuclideanSpace ℝ (Fin 2)) :
    shearCounterexampleIFS false x = WithLp.toLp 2 ![(2 * x 0 + x 1) / 4, x 1 / 4] := rfl
/-- Evaluation of the `true` branch of `shearCounterexampleIFS`. -/
@[simp, grind =] theorem shearCounterexampleIFS_true (x : EuclideanSpace ℝ (Fin 2)) :
    shearCounterexampleIFS true x = WithLp.toLp 2 ![x 0 / 4, (x 0 + 2 * x 1) / 4] := rfl
/-- Both branches of `shearCounterexampleIFS` fix the origin $0 \in \mathbb{R}^2$. -/
@[simp, grind =] theorem shearCounterexampleIFS_zero (b : Bool) :
    shearCounterexampleIFS b 0 = 0 := by
  cases b <;> ext i <;> fin_cases i <;> simp

private lemma dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma mapsTo_shearCounterexampleIFS_openUnitSquare2D (b : Bool) :
    Set.MapsTo (shearCounterexampleIFS b) openUnitSquare2D openUnitSquare2D := fun x hx ↦ by
  cases b
  · simp only [shearCounterexampleIFS_false, mem_openUnitSquare2D_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2],
      by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  · simp only [shearCounterexampleIFS_true, mem_openUnitSquare2D_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith [hx.1], by linarith [hx.2.1],
      by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2]⟩

private lemma disjoint_shearCounterexampleIFS_openUnitSquare2D :
    Disjoint (shearCounterexampleIFS false '' openUnitSquare2D)
      (shearCounterexampleIFS true '' openUnitSquare2D) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
  rcases h₁ with ⟨x, hx, rfl⟩; rcases h₂ with ⟨y, hy, hxy⟩
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
  simp only [shearCounterexampleIFS_false, shearCounterexampleIFS_true,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith [hx.1, hy.2.2.1]

/-- Compactness of `unitSquare2D`. -/
theorem isCompact_unitSquare2D : IsCompact unitSquare2D := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have heq : unitSquare2D =
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Icc 0 1) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Icc 0 1) := by
      ext x; simp [Set.mem_Icc]; tauto
    rw [heq]; exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    have hsq : dist x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [dist_sq_fin_two]; simp only [PiLp.zero_apply, sub_zero]
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    nlinarith [dist_nonneg (x := x) (y := 0)]

/-- `openUnitSquare2D` is open in $\mathbb{R}^2$. -/
theorem isOpen_openUnitSquare2D : IsOpen openUnitSquare2D := by
  have heq : openUnitSquare2D =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Ioo 0 1) ∩
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Ioo 0 1) := by
    ext x; simp [Set.mem_Ioo]; tauto
  rw [heq]; exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

/-- The topological closure of `openUnitSquare2D` is `unitSquare2D`. -/
theorem closure_openUnitSquare2D_eq_unitSquare2D :
    closure openUnitSquare2D = unitSquare2D := by
  refine Subset.antisymm (closure_minimal
    (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩)
    isCompact_unitSquare2D.isClosed) fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let t : ℝ := min (1 / 2) (ε / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(1 - t) * x 0 + t * (1 / 2), (1 - t) * x 1 + t * (1 / 2)]
  refine ⟨y, ?_, ?_⟩
  · simp only [mem_openUnitSquare2D_iff, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2.1], by nlinarith [hx.2.2.1],
      by nlinarith [hx.2.2.2]⟩
  · have hsq : dist x y ^ 2 < ε ^ 2 := by
      rw [dist_sq_fin_two]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : (x 0 - ((1 - t) * x 0 + t * (1 / 2))) ^ 2 ≤ t ^ 2 := by
        rw [show x 0 - ((1 - t) * x 0 + t * (1 / 2)) = t * (x 0 - 1 / 2) by ring, mul_pow]
        have : (x 0 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
        nlinarith [sq_nonneg t]
      have h1 : (x 1 - ((1 - t) * x 1 + t * (1 / 2))) ^ 2 ≤ t ^ 2 := by
        rw [show x 1 - ((1 - t) * x 1 + t * (1 / 2)) = t * (x 1 - 1 / 2) by ring, mul_pow]
        have : (x 1 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hx.2.2.1, hx.2.2.2]
        nlinarith [sq_nonneg t]
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := y)]

/-- `shearCounterexampleIFS` satisfies `IsBiLipschitzIFS` on `unitSquare2D` with uniform lower
ratio $c_i = 1/6$ and upper ratio $\bar{c}_i = 3/4$. -/
theorem isBiLipschitzIFS_shearCounterexampleIFS :
    IsBiLipschitzIFS unitSquare2D shearCounterexampleIFS (fun _ ↦ 1 / 6) (fun _ ↦ 3 / 4) := by
  refine ⟨isCompact_unitSquare2D, ⟨0, by simp⟩, ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun b x _ y _ ↦ ?_⟩
  · intro b x hx; cases b
    · simp only [shearCounterexampleIFS_false, mem_unitSquare2D_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2],
        by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    · simp only [shearCounterexampleIFS_true, mem_unitSquare2D_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by linarith [hx.1], by linarith [hx.2.1],
        by linarith [hx.1, hx.2.2.1], by linarith [hx.2.1, hx.2.2.2]⟩
  · have hdist_sq : ∀ (a c_ : ℝ),
        (1 / 6 : ℝ) ^ 2 * (a ^ 2 + c_ ^ 2) ≤ ((2 * a + c_) / 4) ^ 2 + (c_ / 4) ^ 2 ∧
        ((2 * a + c_) / 4) ^ 2 + (c_ / 4) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 * (a ^ 2 + c_ ^ 2) := fun a c_ ↦
      ⟨by nlinarith [sq_nonneg (2 * a + 3 * c_)], by nlinarith [sq_nonneg (a - c_)]⟩
    cases b
    · have hsq_eq : dist (shearCounterexampleIFS false x) (shearCounterexampleIFS false y) ^ 2 =
          ((2 * (x 0 - y 0) + (x 1 - y 1)) / 4) ^ 2 + ((x 1 - y 1) / 4) ^ 2 := by
        rw [dist_sq_fin_two]
        simp only [shearCounterexampleIFS_false, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      obtain ⟨hlo, hhi⟩ := hdist_sq (x 0 - y 0) (x 1 - y 1)
      rw [← dist_sq_fin_two x y, ← hsq_eq] at hlo hhi
      constructor <;> nlinarith [dist_nonneg (x := x) (y := y),
        dist_nonneg (x := shearCounterexampleIFS false x) (y := shearCounterexampleIFS false y)]
    · have hsq_eq : dist (shearCounterexampleIFS true x) (shearCounterexampleIFS true y) ^ 2 =
          ((2 * (x 1 - y 1) + (x 0 - y 0)) / 4) ^ 2 + ((x 0 - y 0) / 4) ^ 2 := by
        rw [dist_sq_fin_two]
        simp only [shearCounterexampleIFS_true, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hxy : dist x y ^ 2 = (x 1 - y 1) ^ 2 + (x 0 - y 0) ^ 2 := by rw [dist_sq_fin_two]; ring
      obtain ⟨hlo, hhi⟩ := hdist_sq (x 1 - y 1) (x 0 - y 0)
      rw [← hxy, ← hsq_eq] at hlo hhi
      constructor <;> nlinarith [dist_nonneg (x := x) (y := y),
        dist_nonneg (x := shearCounterexampleIFS true x) (y := shearCounterexampleIFS true y)]

/-- `shearCounterexampleIFS` satisfies Sattler's Open Set Condition `SatisfiesSubfractalOSC` on
`unitSquare2D`, witnessed by `openUnitSquare2D`. -/
theorem satisfiesSubfractalOSC_shearCounterexampleIFS :
    SatisfiesSubfractalOSC unitSquare2D shearCounterexampleIFS :=
  ⟨openUnitSquare2D, isOpen_openUnitSquare2D,
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by simp; norm_num⟩,
    fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩,
    mapsTo_shearCounterexampleIFS_openUnitSquare2D,
    disjoint_shearCounterexampleIFS_openUnitSquare2D⟩

/-- Every finite word map of `shearCounterexampleIFS` fixes the origin $0$. -/
@[simp] theorem wordMap_shearCounterexampleIFS_zero (w : List Bool) :
    Dynamics.wordMap shearCounterexampleIFS w 0 = 0 := by
  induction w with
  | nil => simp [Dynamics.wordMap_nil]
  | cons b u ih => rw [Dynamics.wordMap_cons, Function.comp_apply, ih, shearCounterexampleIFS_zero]

/-- The coding map of `shearCounterexampleIFS` is identically $0$. -/
@[simp] theorem ifsCodingMap_shearCounterexampleIFS_eq_zero (ω : ℕ → Bool) :
    ifsCodingMap unitSquare2D shearCounterexampleIFS ω = 0 := by
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ⋂ n : ℕ, Dynamics.ifsCell shearCounterexampleIFS unitSquare2D (Dynamics.seqRestrict ω n) :=
    Set.mem_iInter.mpr fun n ↦ by
      rw [Dynamics.ifsCell_def]; exact ⟨0, by simp, wordMap_shearCounterexampleIFS_zero _⟩
  rw [isBiLipschitzIFS_shearCounterexampleIFS.iInter_ifsCell_eq_singleton ω] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- The full attractor of `shearCounterexampleIFS` collapses to the singleton $\{0\}$. -/
theorem ifsAttractor_shearCounterexampleIFS :
    ifsAttractor unitSquare2D shearCounterexampleIFS = {0} := by
  ext x; simp [ifsAttractor_def, eq_comm]

/-- Every nonempty subfractal of `shearCounterexampleIFS` collapses to the singleton $\{0\}$. -/
theorem subfractal_shearCounterexampleIFS {Y : Set (ℕ → Bool)} (hY : Y.Nonempty) :
    subfractal unitSquare2D shearCounterexampleIFS Y = {0} := by
  ext x; rcases hY with ⟨ω₀, hω₀⟩
  simp only [mem_subfractal_iff, ifsCodingMap_shearCounterexampleIFS_eq_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨ω₀, hω₀, hx.symm⟩⟩

/-- Every nonempty subfractal of `shearCounterexampleIFS` has Hausdorff dimension $0$. -/
theorem dimH_subfractal_shearCounterexampleIFS {Y : Set (ℕ → Bool)} (hY : Y.Nonempty) :
    dimH (subfractal unitSquare2D shearCounterexampleIFS Y) = 0 := by
  rw [subfractal_shearCounterexampleIFS hY]; exact dimH_singleton 0

/-- Every nonempty subfractal of `shearCounterexampleIFS` has lower box-counting dimension $0$. -/
theorem lowerBoxDim_subfractal_shearCounterexampleIFS {Y : Set (ℕ → Bool)} (hY : Y.Nonempty) :
    Metric.lowerBoxDim (subfractal unitSquare2D shearCounterexampleIFS Y) = 0 := by
  rw [subfractal_shearCounterexampleIFS hY]; exact Metric.lowerBoxDim_singleton 0

/-- Every nonempty subfractal of `shearCounterexampleIFS` has upper box-counting dimension $0$. -/
theorem upperBoxDim_subfractal_shearCounterexampleIFS {Y : Set (ℕ → Bool)} (hY : Y.Nonempty) :
    Metric.upperBoxDim (subfractal unitSquare2D shearCounterexampleIFS Y) = 0 := by
  rw [subfractal_shearCounterexampleIFS hY]; exact Metric.upperBoxDim_singleton 0

private lemma isOpenMap_shearCounterexampleIFS (b : Bool) :
    IsOpenMap (shearCounterexampleIFS b) := by
  let inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := match b with
    | false => fun y ↦ WithLp.toLp 2 ![2 * y 0 - 2 * y 1, 4 * y 1]
    | true => fun y ↦ WithLp.toLp 2 ![4 * y 0, 2 * y 1 - 2 * y 0]
  have hcont_inv : Continuous inv := by
    cases b <;> dsimp only [inv] <;>
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_) <;> fin_cases i <;>
      fun_prop
  have hleft : Function.LeftInverse inv (shearCounterexampleIFS b) := fun x ↦ by
    cases b <;> ext i <;> fin_cases i
    · change 2 * ((2 * x 0 + x 1) / 4) - 2 * (x 1 / 4) = x 0; ring
    · change 4 * (x 1 / 4) = x 1; ring
    · change 4 * (x 0 / 4) = x 0; ring
    · change 2 * ((x 0 + 2 * x 1) / 4) - 2 * (x 0 / 4) = x 1; ring
  have hright : Function.RightInverse inv (shearCounterexampleIFS b) := fun y ↦ by
    cases b <;> ext i <;> fin_cases i
    · change (2 * (2 * y 0 - 2 * y 1) + 4 * y 1) / 4 = y 0; ring
    · change (4 * y 1) / 4 = y 1; ring
    · change (4 * y 0) / 4 = y 0; ring
    · change (4 * y 0 + 2 * (2 * y 1 - 2 * y 0)) / 4 = y 1; ring
  intro U hU
  have heq : shearCounterexampleIFS b '' U = inv ⁻¹' U := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨inv y, hy, hright y⟩⟩
    rw [mem_preimage, ← hxy, hleft x]; exact hx
  rw [heq]; exact hU.preimage hcont_inv

private lemma continuous_shearCounterexampleIFS (b : Bool) :
    Continuous (shearCounterexampleIFS b) := by
  cases b <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_) <;> fin_cases i <;>
    fun_prop

private lemma isOpenMap_wordMap_shearCounterexampleIFS (w : List Bool) :
    IsOpenMap (Dynamics.wordMap shearCounterexampleIFS w) := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact IsOpenMap.id
  | cons b u ih => rw [Dynamics.wordMap_cons]; exact (isOpenMap_shearCounterexampleIFS b).comp ih

private lemma ifsCell_ne_of_incomparable_shearCounterexampleIFS {w₁ w₂ : List Bool}
    (h₁₂ : ¬ w₁ <+: w₂) (h₂₁ : ¬ w₂ <+: w₁) :
    Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w₁ ≠
      Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w₂ := fun heq ↦ by
  have hsub_sq : openUnitSquare2D ⊆ unitSquare2D := fun _ hx ↦
    ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  have hcl : ∀ w : List Bool,
      closure (Dynamics.wordMap shearCounterexampleIFS w '' openUnitSquare2D) =
        Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w := fun w ↦
    Subset.antisymm
      (closure_minimal (by rw [Dynamics.ifsCell_def]; exact Set.image_mono hsub_sq)
        (isBiLipschitzIFS_shearCounterexampleIFS.isCompact_ifsCell w).isClosed)
      (by
        rw [Dynamics.ifsCell_def, ← closure_openUnitSquare2D_eq_unitSquare2D]
        exact image_closure_subset_closure_image
          (Dynamics.continuous_wordMap continuous_shearCounterexampleIFS w))
  have hopen₁ : IsOpen (Dynamics.wordMap shearCounterexampleIFS w₁ '' openUnitSquare2D) :=
    isOpenMap_wordMap_shearCounterexampleIFS w₁ _ isOpen_openUnitSquare2D
  obtain ⟨z, hz₁⟩ : (Dynamics.wordMap shearCounterexampleIFS w₁ '' openUnitSquare2D).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (show (WithLp.toLp 2 ![1 / 2, 1 / 2] :
      EuclideanSpace ℝ (Fin 2)) ∈ openUnitSquare2D by simp; norm_num)⟩
  have hz_cl₂ : z ∈ closure (Dynamics.wordMap shearCounterexampleIFS w₂ '' openUnitSquare2D) := by
    rw [hcl w₂, ← heq, ← hcl w₁]; exact subset_closure hz₁
  obtain ⟨y, hy₁, hy₂⟩ := mem_closure_iff.mp hz_cl₂ _ hopen₁ hz₁
  exact Set.disjoint_left.mp
    (isBiLipschitzIFS_shearCounterexampleIFS.disjoint_image_wordMap_of_not_isPrefix hsub_sq
      mapsTo_shearCounterexampleIFS_openUnitSquare2D
      disjoint_shearCounterexampleIFS_openUnitSquare2D h₁₂ h₂₁) hy₁ hy₂

/-- **Refutation of bounded overlap under `SatisfiesSubfractalOSC` alone**: for any subshift $Y$
with unbounded word complexity (`∀ M, ∃ n, M < (subshiftLangFinset Y n).card`), there is no
uniform bound $M \in \mathbb{N}$ on the number of distinct diameter-stopping cells
$f_w([0, 1]^2)$ ($w \in \mathrm{diamStoppingWords}(Y, [0, 1]^2, f, r)$) intersecting $B(0, r)$ for
all $r \in (0, 1)$. -/
theorem not_exists_bounded_overlap_shearCounterexampleIFS {Y : Subshift Bool ℕ}
    (hunbdd : ∀ M : ℕ, ∃ n : ℕ, M < (subshiftLangFinset Y n).card) :
    ¬ ∃ M : ℕ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∃ s : Finset (Set (EuclideanSpace ℝ (Fin 2))),
        (∀ w ∈ diamStoppingWords Y unitSquare2D shearCounterexampleIFS r,
          (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w ∩ Metric.ball 0 r).Nonempty →
            Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w ∈ s) ∧
        s.card ≤ M := by
  classical
  rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := hunbdd M
  have hdiam_pos : 0 < Metric.diam unitSquare2D :=
    satisfiesSubfractalOSC_shearCounterexampleIFS.diam_K_pos isCompact_unitSquare2D
  have hdiam_ge1 : 1 ≤ Metric.diam unitSquare2D := by
    have hdist : dist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      have hsq : dist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 = 1 := by
        rw [dist_sq_fin_two]; simp
      nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) (y := 0)]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem isCompact_unitSquare2D.isBounded (by simp) (by simp)
  let r : ℝ := min (1 / 2) ((1 / 6 : ℝ) ^ n * Metric.diam unitSquare2D)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_leK : r ≤ Metric.diam unitSquare2D := (min_le_left _ _).trans (by linarith)
  let W_r : Finset (List Bool) := diamStoppingWords Y unitSquare2D shearCounterexampleIFS r
  obtain ⟨s, hs_cov, hs_card⟩ := hM r ⟨hr_pos, hr_lt1⟩
  have himg_sub : W_r.image (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D) ⊆ s := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨w, hwW, rfl⟩
    refine hs_cov w hwW ⟨0, ?_, Metric.mem_ball_self hr_pos⟩
    rw [Dynamics.ifsCell_def]; exact ⟨0, by simp, wordMap_shearCounterexampleIFS_zero w⟩
  have hinj_cell : Set.InjOn (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D)
      (W_r : Set (List Bool)) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    by_contra hne
    have hinc := pairwise_incomparable_diamStoppingWords isBiLipschitzIFS_shearCounterexampleIFS
      Y hr_pos hw₁ hw₂ hne
    exact ifsCell_ne_of_incomparable_shearCounterexampleIFS hinc.1 hinc.2 heq
  have hW_le_s : W_r.card ≤ s.card :=
    (Finset.card_image_of_injOn hinj_cell).symm.trans_le (Finset.card_le_card himg_sub)
  have hn_le_W : (subshiftLangFinset Y n).card ≤ W_r.card := by
    have hlen_ge : ∀ u ∈ subshiftLangFinset Y n, ∃ w ∈ W_r, u <+: w := fun u hu ↦ by
      rcases mem_subshiftLangFinset_iff.mp hu with ⟨hu_len, huL⟩
      obtain ⟨ω, hωY, hω_cyl⟩ := wordCylinder_inter_subshift_nonempty_of_mem_prefixLanguage huL
      obtain ⟨w, hwW, hω_w, _⟩ :=
        exists_prefix_mem_diamStoppingWords isBiLipschitzIFS_shearCounterexampleIFS
          hr_pos hr_leK hωY
      have hw_len_ge : n ≤ w.length := by
        by_contra hlt
        have hdiam_w_ge :
            r ≤ Metric.diam (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w) := by
          calc
            r ≤ (1 / 6 : ℝ) ^ n * Metric.diam unitSquare2D := min_le_right _ _
            _ ≤ (1 / 6 : ℝ) ^ w.length * Metric.diam unitSquare2D :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_ge hlt))
                hdiam_pos.le
            _ = Dynamics.wordProd (fun _ : Bool ↦ (1 / 6 : ℝ)) w * Metric.diam unitSquare2D := by
              rw [Dynamics.wordProd_const]
            _ ≤ Metric.diam (Dynamics.ifsCell shearCounterexampleIFS unitSquare2D w) :=
              (isBiLipschitzIFS_shearCounterexampleIFS.diam_ifsCell_bounds w).1
        linarith [((mem_diamStoppingWords_iff isBiLipschitzIFS_shearCounterexampleIFS
          hr_pos).mp hwW).2.2.1]
      refine ⟨w, hwW, ?_⟩
      have h1 : Dynamics.seqRestrict ω w.length = w := seqRestrict_eq_of_mem_wordCylinder hω_w
      have h2 : Dynamics.seqRestrict ω n = u := by
        rw [← hu_len]; exact seqRestrict_eq_of_mem_wordCylinder hω_cyl
      rw [← h1, ← h2, ← Dynamics.wordTruncate_seqRestrict hw_len_ge]; exact List.take_prefix n _
    choose g hgW hgu using fun u : subshiftLangFinset Y n ↦ hlen_ge u.1 u.2
    have hg_inj : Function.Injective g := fun u₁ u₂ heq ↦ Subtype.ext <| by
      have ht₁ : (g u₁).take n = u₁.1 := by
        rcases hgu u₁ with ⟨t, ht⟩
        rw [← ht, List.take_left' (mem_subshiftLangFinset_iff.mp u₁.2).1]
      have ht₂ : (g u₁).take n = u₂.1 := by
        rcases heq ▸ hgu u₂ with ⟨t, ht⟩
        rw [← ht, List.take_left' (mem_subshiftLangFinset_iff.mp u₂.2).1]
      exact ht₁.symm.trans ht₂
    calc
      (subshiftLangFinset Y n).card
          = ((subshiftLangFinset Y n).attach.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
      _ ≤ W_r.card := Finset.card_le_card fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact hgW u
  omega

end ShearCounterexample

end Papers.arxiv_2403_15608
