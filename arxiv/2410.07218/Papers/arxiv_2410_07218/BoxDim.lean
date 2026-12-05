module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Ponte Bejarano, Juan Carlos Ponte
   Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos, "Estimaci\'on de la
   dimensi\'on de Hausdorff por dimensi\'on de conteo por cajas y dimensi\'on de informaci\'on",
   arXiv:2410.07218 (v1), https://arxiv.org/abs/2410.07218. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.MeasureTheory.Covering.PackingNumber
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure

import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Box-Counting (Minkowski) Dimension and Hausdorff Dimension Upper Bound

Formalization of the box-counting (Minkowski--Bouligand) dimension theory and its comparison with
Hausdorff dimension on Euclidean spaces $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_07218.epsNeighborhood`: the closed $\varepsilon$-parallel body
  $A_\varepsilon = \{x \in \mathbb{R}^n : \exists a \in A,\ \|x - a\| \le \varepsilon\}$,
  with union-of-balls decomposition, inclusion into `Metric.cthickening`, singleton identity, and
  three-dimensional singleton volume $\frac{4}{3}\pi\varepsilon^3$.
* `Papers.arxiv_2410_07218.unitBallVol`, `Papers.arxiv_2410_07218.volumeBoxRatio`,
  `Papers.arxiv_2410_07218.eUpperMinkowskiDim`, `Papers.arxiv_2410_07218.eLowerMinkowskiDim`,
  `Papers.arxiv_2410_07218.HasMinkowskiDim`, `Papers.arxiv_2410_07218.HasBoxDim`:
  Minkowski volume-scaling and box-covering formulations of box-counting dimension.
* `Papers.arxiv_2410_07218.volume_epsNeighborhood_le_coveringNumber_mul`,
  `Papers.arxiv_2410_07218.packingNumber_mul_le_volume_epsNeighborhood`,
  `Papers.arxiv_2410_07218.eUpperMinkowskiDim_eq_eUpperBoxDim`,
  `Papers.arxiv_2410_07218.eLowerMinkowskiDim_eq_lowerBoxDim`,
  `Papers.arxiv_2410_07218.hasMinkowskiDim_iff_hasBoxDim`:
  two-sided volume comparison for $A_\varepsilon$ and equivalence between the Minkowski volume
  and box-covering definitions.
* `Papers.arxiv_2410_07218.hausdorffMeasure_le_rpow_of_hasDiamCover`,
  `Papers.arxiv_2410_07218.dimH_le_lowerBoxDim_euclidean`,
  `Papers.arxiv_2410_07218.dimH_le_upperBoxDim_euclidean`,
  `Papers.arxiv_2410_07218.dimH_le_of_hasBoxDim`:
  Hausdorff premeasure bound from finite diameter covers and the upper bound
  $\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{B}}(A)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_07218

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Closed $\varepsilon$-Neighborhoods and Euclidean Ball Volumes -/

section EpsNeighborhood

/-- The closed $\varepsilon$-neighborhood (parallel body) $A_\varepsilon$ of a subset
$A \subseteq \mathbb{R}^n$, consisting of all points within Euclidean distance at most $\varepsilon$
of some point of $A$. -/
def epsNeighborhood {n : ℕ} (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ a ∈ A, dist x a ≤ ε}

/-- Definitional unfolding of `epsNeighborhood`. -/
theorem epsNeighborhood_def {n : ℕ} (ε : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    epsNeighborhood ε A = {x | ∃ a ∈ A, dist x a ≤ ε} :=
  rfl

/-- Membership characterization for `epsNeighborhood`. -/
@[simp, grind =]
theorem mem_epsNeighborhood_iff {n : ℕ} {ε : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ epsNeighborhood ε A ↔ ∃ a ∈ A, dist x a ≤ ε :=
  Iff.rfl

/-- Representation of `epsNeighborhood ε A` as the union of closed $\varepsilon$-balls centered at
points of $A$. -/
theorem epsNeighborhood_eq_biUnion_closedBall {n : ℕ} (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    epsNeighborhood ε A = ⋃ a ∈ A, Metric.closedBall a ε := by
  ext x
  simp [epsNeighborhood, Metric.mem_closedBall]

/-- Every point of `epsNeighborhood ε A` lies in the metric closed thickening
`Metric.cthickening ε A`. -/
theorem epsNeighborhood_subset_cthickening {n : ℕ} (ε : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    epsNeighborhood ε A ⊆ Metric.cthickening ε A := by
  rintro x ⟨a, ha, hxa⟩
  exact Metric.closedBall_subset_cthickening ha ε (Metric.mem_closedBall.mpr hxa)

/-- The $\varepsilon$-neighborhood of a singleton $\{x\} \subseteq \mathbb{R}^n$ is the closed
ball of radius $\varepsilon$ centered at $x$. -/
@[simp]
theorem epsNeighborhood_singleton {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    epsNeighborhood ε ({x} : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall x ε := by
  ext y
  simp [epsNeighborhood, Metric.mem_closedBall]

/-- In $\mathbb{R}^3$, the Lebesgue volume of the $\varepsilon$-neighborhood of a singleton $\{x\}$
for $\varepsilon \ge 0$ equals $\frac{4}{3}\pi\varepsilon^3$. -/
theorem volume_epsNeighborhood_singleton_fin_three (x : EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 ≤ ε) :
    volume (epsNeighborhood ε ({x} : Set (EuclideanSpace ℝ (Fin 3)))) =
      ENNReal.ofReal (4 / 3 * Real.pi * ε ^ 3) := by
  rw [epsNeighborhood_singleton, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow hε, ← ENNReal.ofReal_mul (pow_nonneg hε 3)]
  congr 1
  ring

end EpsNeighborhood

/-! ### Minkowski Volume Ratios and Box-Counting Dimensions -/

section Definitions

/-- The $n$-dimensional Lebesgue volume $C_n$ of the closed unit ball in $\mathbb{R}^n$. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Definitional unfolding of `unitBallVol`. -/
theorem unitBallVol_def (n : ℕ) :
    unitBallVol n = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
  rfl

/-- The unit ball volume $C_n$ in $\mathbb{R}^n$ is strictly positive for every
$n \in \mathbb{N}$. -/
theorem unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  cases n with
  | zero =>
    have huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [_root_.volume_euclideanSpace_eq_dirac, measure_univ]
    simp [unitBallVol_def, huniv, hvol]
  | succ m =>
    rw [unitBallVol_def, EuclideanSpace.volume_closedBall (Fin (m + 1)) 0 1, Fintype.card_fin]
    have hgamma : 0 < Real.Gamma ((m + 1 : ℕ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpos : 0 < √Real.pi ^ (m + 1) / Real.Gamma ((m + 1 : ℕ) / 2 + 1) := by positivity
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hpos.le]
    exact hpos

/-- The Lebesgue volume of any closed ball of radius $r \ge 0$ in $\mathbb{R}^n$ equals
$C_n r^n$. -/
theorem volume_closedBall_eq_unitBallVol_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVol n * r ^ n) := by
  cases n with
  | zero =>
    have hball : Metric.closedBall x r = Set.univ := by
      ext y
      simp [Subsingleton.elim y x, hr]
    have huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext y
      simp [Subsingleton.elim y 0]
    simp [unitBallVol_def, hball, huniv]
  | succ m =>
    have hunit :
        unitBallVol (m + 1) = √Real.pi ^ (m + 1) / Real.Gamma ((m + 1 : ℕ) / 2 + 1) := by
      have hpos : 0 < √Real.pi ^ (m + 1) / Real.Gamma ((m + 1 : ℕ) / 2 + 1) :=
        div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
          (Real.Gamma_pos_of_pos (by positivity))
      rw [unitBallVol_def, EuclideanSpace.volume_closedBall (Fin (m + 1)) 0 1, Fintype.card_fin]
      simpa using ENNReal.toReal_ofReal hpos.le
    rw [EuclideanSpace.volume_closedBall (Fin (m + 1)) x r, Fintype.card_fin, ← hunit,
      ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _), mul_comm]

/-- The Minkowski volume scaling ratio
$n + \log(\mathrm{Vol}(A_\varepsilon)) / (-\log \varepsilon)$ in $\overline{\mathbb{R}}$. -/
noncomputable def volumeBoxRatio {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : EReal :=
  (((n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε) : ℝ) : EReal)

/-- Definitional unfolding of `volumeBoxRatio`. -/
theorem volumeBoxRatio_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    volumeBoxRatio A ε =
      (((n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `volumeBoxRatio`. -/
@[simp, grind =]
theorem volumeBoxRatio_apply {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    volumeBoxRatio A ε =
      (((n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε) : ℝ) : EReal) :=
  rfl

/-- The extended upper Minkowski dimension of $A \subseteq \mathbb{R}^n$, defined as the upper
limit of `volumeBoxRatio A ε` as $\varepsilon \to 0^+$. -/
noncomputable def eUpperMinkowskiDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  Filter.limsup (volumeBoxRatio A) (𝓝[>] 0)

/-- Definitional unfolding of `eUpperMinkowskiDim`. -/
theorem eUpperMinkowskiDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    eUpperMinkowskiDim A = Filter.limsup (volumeBoxRatio A) (𝓝[>] 0) :=
  rfl

/-- The extended lower Minkowski dimension of $A \subseteq \mathbb{R}^n$, defined as the lower
limit of `volumeBoxRatio A ε` as $\varepsilon \to 0^+$. -/
noncomputable def eLowerMinkowskiDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  Filter.liminf (volumeBoxRatio A) (𝓝[>] 0)

/-- Definitional unfolding of `eLowerMinkowskiDim`. -/
theorem eLowerMinkowskiDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    eLowerMinkowskiDim A = Filter.liminf (volumeBoxRatio A) (𝓝[>] 0) :=
  rfl

/-- Predicate stating that $A \subseteq \mathbb{R}^n$ has Minkowski (volume-scaling) dimension
$d \in \mathbb{R}$, i.e., $n + \log(\mathrm{Vol}(A_\varepsilon)) / (-\log \varepsilon) \to d$
as $\varepsilon \to 0^+$. -/
def HasMinkowskiDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun ε ↦ (n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε))
    (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasMinkowskiDim`. -/
theorem hasMinkowskiDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    HasMinkowskiDim A d =
      Filter.Tendsto
        (fun ε ↦ (n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε))
        (𝓝[>] 0) (𝓝 d) :=
  rfl

/-- Logical characterization of `HasMinkowskiDim`. -/
@[simp, grind =]
theorem hasMinkowskiDim_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ} :
    HasMinkowskiDim A d ↔
      Filter.Tendsto
        (fun ε ↦ (n : ℝ) + Real.log (volume.real (epsNeighborhood ε A)) / (-Real.log ε))
        (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

/-- Predicate stating that $A \subseteq \mathbb{R}^n$ has box-counting dimension $d \in \mathbb{R}$,
i.e., $\log N_\varepsilon(A) / (-\log \varepsilon) \to d$ as $\varepsilon \to 0^+$. -/
def HasBoxDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun ε ↦ Real.log ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.log ε))
    (𝓝[>] 0) (𝓝 d)

/-- Definitional unfolding of `HasBoxDim`. -/
theorem hasBoxDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    HasBoxDim A d =
      Filter.Tendsto
        (fun ε ↦ Real.log ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.log ε))
        (𝓝[>] 0) (𝓝 d) :=
  rfl

/-- Logical characterization of `HasBoxDim`. -/
@[simp, grind =]
theorem hasBoxDim_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} {d : ℝ} :
    HasBoxDim A d ↔
      Filter.Tendsto
        (fun ε ↦ Real.log ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.log ε))
        (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

end Definitions

/-! ### Equivalence Between Minkowski Volume and Box-Covering Dimensions -/

section MinkowskiBoxEquivalence

private lemma totallyBounded_of_isBounded_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    TotallyBounded A := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hA
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).totallyBounded.subset hr

private lemma coveringNumber_ne_top_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber ε.toNNReal A ≠ ⊤ := by
  have htb := totallyBounded_of_isBounded_euclidean hA
  have hpos : 0 < ε.toNNReal := Real.toNNReal_pos.mpr hε
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hpos htb)

/-- Upper bound on the volume of the $\varepsilon$-neighborhood $A_\varepsilon$ in terms of the
$\varepsilon$-covering number: $\mathrm{Vol}(A_\varepsilon) \le N_\varepsilon(A) \cdot C_n
\cdot (2\varepsilon)^n$. -/
theorem volume_epsNeighborhood_le_coveringNumber_mul {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    volume (epsNeighborhood ε A) ≤
      ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ≥0∞) *
        ENNReal.ofReal (unitBallVol n * (2 * ε) ^ n) := by
  obtain ⟨C, _, hCf, hC_cov, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (coveringNumber_ne_top_euclidean hA hε)
  have hsub : epsNeighborhood ε A ⊆ ⋃ c ∈ hCf.toFinset, Metric.closedBall c (2 * ε) := by
    rintro x ⟨a, ha, hxa⟩
    rcases mem_iUnion₂.mp
      ((Metric.isCover_iff_subset_iUnion_closedBall.mp hC_cov) ha) with ⟨c, hcC, hac⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε.le] at hac
    refine mem_iUnion₂.mpr ⟨c, hCf.mem_toFinset.mpr hcC, Metric.mem_closedBall.mpr ?_⟩
    exact (dist_triangle x a c).trans (by linarith)
  have hcard : hCf.toFinset.card = (Metric.coveringNumber ε.toNNReal A).toNat := by
    rw [← hC_card, hCf.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  calc
    volume (epsNeighborhood ε A) ≤ volume (⋃ c ∈ hCf.toFinset, Metric.closedBall c (2 * ε)) :=
      measure_mono hsub
    _ ≤ ∑ c ∈ hCf.toFinset, volume (Metric.closedBall c (2 * ε)) :=
      measure_biUnion_finset_le _ _
    _ = ∑ _c ∈ hCf.toFinset, ENNReal.ofReal (unitBallVol n * (2 * ε) ^ n) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact volume_closedBall_eq_unitBallVol_mul c (by positivity)
    _ = ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ≥0∞) *
          ENNReal.ofReal (unitBallVol n * (2 * ε) ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Lower bound on the volume of the $\varepsilon$-neighborhood $A_\varepsilon$ in terms of the
$(2\varepsilon)$-packing number: $P_{2\varepsilon}(A) \cdot C_n \cdot \varepsilon^n \le
\mathrm{Vol}(A_\varepsilon)$. -/
theorem packingNumber_mul_le_volume_epsNeighborhood {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} (hε : 0 < ε) :
    ((Metric.packingNumber (2 * ε).toNNReal A).toNat : ℝ≥0∞) *
        ENNReal.ofReal (unitBallVol n * ε ^ n) ≤
      volume (epsNeighborhood ε A) := by
  by_cases htop : Metric.packingNumber (2 * ε).toNNReal A = ⊤
  · simp [htop]
  · obtain ⟨C, hCA, hCf, hC_sep, hC_card⟩ := Metric.exists_set_encard_eq_packingNumber htop
    have hdisj : (hCf.toFinset : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
        (fun x ↦ Metric.closedBall x ε) := by
      intro x hx y hy hxy
      simp only [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_closedBall] at hzx hzy
      have hsep := hC_sep (hCf.mem_toFinset.mp hx) (hCf.mem_toFinset.mp hy) hxy
      dsimp only at hsep
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hsep
      have hlt := (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mp hsep
      have htri := dist_triangle x z y
      rw [dist_comm x z] at htri
      linarith
    have hsub : (⋃ x ∈ hCf.toFinset, Metric.closedBall x ε) ⊆ epsNeighborhood ε A :=
      iUnion₂_subset fun x hx y hy ↦
        ⟨x, hCA (hCf.mem_toFinset.mp hx), Metric.mem_closedBall.mp hy⟩
    have hcard : hCf.toFinset.card = (Metric.packingNumber (2 * ε).toNNReal A).toNat := by
      rw [← hC_card, hCf.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    calc
      ((Metric.packingNumber (2 * ε).toNNReal A).toNat : ℝ≥0∞) *
          ENNReal.ofReal (unitBallVol n * ε ^ n)
        = ∑ _x ∈ hCf.toFinset, ENNReal.ofReal (unitBallVol n * ε ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ x ∈ hCf.toFinset, volume (Metric.closedBall x ε) :=
          Finset.sum_congr rfl fun x _ ↦ (volume_closedBall_eq_unitBallVol_mul x hε.le).symm
      _ = volume (⋃ x ∈ hCf.toFinset, Metric.closedBall x ε) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ volume (epsNeighborhood ε A) := measure_mono hsub

private lemma one_le_packingNumber_toNat_of_nonempty {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ (Metric.packingNumber δ.toNNReal A).toNat := by
  obtain ⟨a, ha⟩ := hA_ne
  have h1 : (1 : ℕ∞) ≤ Metric.packingNumber δ.toNNReal A := by
    have hsing : ({a} : Set (EuclideanSpace ℝ (Fin n))).encard ≤
        Metric.packingNumber δ.toNNReal A :=
      le_iSup₂_of_le {a} (singleton_subset_iff.mpr ha)
        (le_iSup_of_le (Set.pairwise_singleton _ _) le_rfl)
    simpa using hsing
  have hne_top : Metric.packingNumber δ.toNNReal A ≠ ⊤ := by
    have h2 : δ.toNNReal = 2 * (δ / 2).toNNReal := by
      ext
      push_cast
      rw [Real.coe_toNNReal _ hδ.le, Real.coe_toNNReal _ (half_pos hδ).le]
      ring
    have hle : Metric.packingNumber δ.toNNReal A ≤ Metric.coveringNumber (δ / 2).toNNReal A :=
      h2 ▸ (Metric.packingNumber_two_mul_le_externalCoveringNumber (δ / 2).toNNReal A).trans
        (Metric.externalCoveringNumber_le_coveringNumber (δ / 2).toNNReal A)
    exact ne_top_of_le_ne_top (coveringNumber_ne_top_euclidean hA_bdd (half_pos hδ)) hle
  have h1' := ENat.toNat_le_toNat h1 hne_top
  simpa using h1'

private lemma one_le_coveringNumber_toNat_of_nonempty {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    1 ≤ (Metric.coveringNumber ε.toNNReal A).toNat := by
  have hpos : 0 < Metric.coveringNumber ε.toNNReal A := Metric.coveringNumber_pos_iff.mpr hA_ne
  have h1 : (1 : ℕ∞) ≤ Metric.coveringNumber ε.toNNReal A := Order.one_le_iff_pos.mpr hpos
  have h1' := ENat.toNat_le_toNat h1 (coveringNumber_ne_top_euclidean hA_bdd hε)
  simpa using h1'

private lemma volumeBoxRatio_sandwich {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Metric.boxDimScaleRatio (fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat) ε +
        ((Real.log (unitBallVol n) / -Real.log ε : ℝ) : EReal) ≤
      volumeBoxRatio A ε ∧
    volumeBoxRatio A ε ≤
      Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat) ε +
        ((Real.log (unitBallVol n * 2 ^ n) / -Real.log ε : ℝ) : EReal) := by
  have hnlog_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  have hCn : 0 < unitBallVol n := unitBallVol_pos n
  have hP1 : (1 : ℝ) ≤ (Metric.packingNumber (2 * ε).toNNReal A).toNat :=
    Nat.one_le_cast.mpr (one_le_packingNumber_toNat_of_nonempty hA_ne hA_bdd (mul_pos two_pos hε0))
  have hN1 : (1 : ℝ) ≤ (Metric.coveringNumber ε.toNNReal A).toNat :=
    Nat.one_le_cast.mpr (one_le_coveringNumber_toNat_of_nonempty hA_ne hA_bdd hε0)
  have hV_ne_top : volume (epsNeighborhood ε A) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (volume_epsNeighborhood_le_coveringNumber_mul hA_bdd hε0)
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hlo_real :
      ((Metric.packingNumber (2 * ε).toNNReal A).toNat : ℝ) * (unitBallVol n * ε ^ n) ≤
        volume.real (epsNeighborhood ε A) := by
    simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ unitBallVol n * ε ^ n by positivity)] using
      ENNReal.toReal_mono hV_ne_top (packingNumber_mul_le_volume_epsNeighborhood (A := A) hε0)
  have hV_pos : 0 < volume.real (epsNeighborhood ε A) :=
    lt_of_lt_of_le (by positivity) hlo_real
  have hhi_real :
      volume.real (epsNeighborhood ε A) ≤
        ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) * (unitBallVol n * (2 * ε) ^ n) := by
    simpa [Measure.real,
      ENNReal.toReal_ofReal (show 0 ≤ unitBallVol n * (2 * ε) ^ n by positivity)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        (volume_epsNeighborhood_le_coveringNumber_mul hA_bdd hε0)
  refine ⟨?_, ?_⟩
  · rw [Metric.boxDimScaleRatio_apply, volumeBoxRatio_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← mul_le_mul_iff_right₀ hnlog_pos, mul_add, mul_add,
      mul_div_cancel₀ _ hnlog_pos.ne', mul_div_cancel₀ _ hnlog_pos.ne',
      mul_div_cancel₀ _ hnlog_pos.ne']
    have hlog := Real.log_le_log (by positivity) hlo_real
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hCn.ne' (pow_pos hε0 n).ne', Real.log_pow] at hlog
    nlinarith [Real.log_nonneg hP1]
  · rw [Metric.boxDimScaleRatio_apply, volumeBoxRatio_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← mul_le_mul_iff_right₀ hnlog_pos, mul_add, mul_add,
      mul_div_cancel₀ _ hnlog_pos.ne', mul_div_cancel₀ _ hnlog_pos.ne',
      mul_div_cancel₀ _ hnlog_pos.ne']
    have hlog := Real.log_le_log hV_pos hhi_real
    rw [mul_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hCn.ne' (mul_pos (pow_pos two_pos n) (pow_pos hε0 n)).ne',
      Real.log_mul (pow_pos two_pos n).ne' (pow_pos hε0 n).ne',
      Real.log_pow, Real.log_pow] at hlog
    rw [Real.log_mul hCn.ne' (pow_pos two_pos n).ne', Real.log_pow]
    linarith

private lemma tendsto_const_div_neg_log_ereal (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((c / -Real.log ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun ε : ℝ ↦ c / -Real.log ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  simpa only [Function.comp_def, EReal.coe_zero] using (continuous_coe_real_ereal.tendsto 0).comp h0

private lemma limsup_add_tendsto_zero {u : ℝ → EReal} {v : ℝ → ℝ}
    (hv : Tendsto (fun ε ↦ ((v ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0)) :
    Filter.limsup (fun ε ↦ u ε + ((v ε : ℝ) : EReal)) (𝓝[>] 0) = Filter.limsup u (𝓝[>] 0) := by
  have hneg_v : Tendsto (fun ε ↦ -((v ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using hv.neg
  have h0_sup : Filter.limsup (fun ε ↦ ((v ε : ℝ) : EReal)) (𝓝[>] 0) = 0 := hv.limsup_eq
  have hneg_sup : Filter.limsup (fun ε ↦ -((v ε : ℝ) : EReal)) (𝓝[>] 0) = 0 := hneg_v.limsup_eq
  refine le_antisymm ?_ ?_
  · calc Filter.limsup (fun ε ↦ u ε + ((v ε : ℝ) : EReal)) (𝓝[>] 0)
      _ ≤ Filter.limsup u (𝓝[>] 0) + Filter.limsup (fun ε ↦ ((v ε : ℝ) : EReal)) (𝓝[>] 0) :=
          EReal.limsup_add_le (Or.inr (by simp [h0_sup])) (Or.inr (by simp [h0_sup]))
      _ = Filter.limsup u (𝓝[>] 0) := by simp [h0_sup]
  · have h_eq : u = fun ε ↦ (u ε + ((v ε : ℝ) : EReal)) + (-((v ε : ℝ) : EReal)) := by
      ext ε
      rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    calc Filter.limsup u (𝓝[>] 0)
      _ = Filter.limsup (fun ε ↦ (u ε + ((v ε : ℝ) : EReal)) + (-((v ε : ℝ) : EReal)))
            (𝓝[>] 0) := by rw [← h_eq]
      _ ≤ Filter.limsup (fun ε ↦ u ε + ((v ε : ℝ) : EReal)) (𝓝[>] 0) +
            Filter.limsup (fun ε ↦ -((v ε : ℝ) : EReal)) (𝓝[>] 0) :=
          EReal.limsup_add_le (Or.inr (by simp [hneg_sup])) (Or.inr (by simp [hneg_sup]))
      _ = Filter.limsup (fun ε ↦ u ε + ((v ε : ℝ) : EReal)) (𝓝[>] 0) := by simp [hneg_sup]

private lemma liminf_add_tendsto_zero {u : ℝ → EReal} {v : ℝ → ℝ}
    (hv : Tendsto (fun ε ↦ ((v ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0)) :
    Filter.liminf (fun ε ↦ u ε + ((v ε : ℝ) : EReal)) (𝓝[>] 0) = Filter.liminf u (𝓝[>] 0) := by
  have hneg_v : Tendsto (fun ε : ℝ ↦ ((-v ε : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [EReal.coe_neg, neg_zero] using hv.neg
  have h_eq : (fun ε ↦ -(u ε + ((v ε : ℝ) : EReal))) = fun ε ↦ (-u) ε + ((-v ε : ℝ) : EReal) := by
    ext ε
    simp only [Pi.neg_apply, EReal.coe_neg]
    exact EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))
  rw [← neg_inj, ← EReal.limsup_neg, ← EReal.limsup_neg]
  change Filter.limsup (fun ε ↦ -(u ε + ((v ε : ℝ) : EReal))) (𝓝[>] 0) =
    Filter.limsup (-u) (𝓝[>] 0)
  rw [h_eq]
  exact limsup_add_tendsto_zero hneg_v

private lemma limsup_boxDimScaleRatio_mul_le {f g : ℝ → ℕ} {c : ℝ} (hc : 0 < c)
    (hfg : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = g (c * r)) :
    Filter.limsup (Metric.boxDimScaleRatio f) (𝓝[>] 0) ≤
      Filter.limsup (Metric.boxDimScaleRatio g) (𝓝[>] 0) := by
  let φ : ℝ → ℝ := fun r ↦ c * r
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous φ := continuous_const.mul continuous_id
      simpa [φ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hc hr
  let r₀ : ℝ := min 1 (1 / c)
  have hcr : ∀ r ∈ Ioo 0 r₀, 0 < c * r ∧ c * r < 1 := fun r hr ↦
    ⟨mul_pos hc hr.1, by
      calc c * r < c * (1 / c) := mul_lt_mul_of_pos_left (hr.2.trans_le (min_le_right _ _)) hc
        _ = 1 := mul_one_div_cancel hc.ne'⟩
  have hr₀_mem : Ioo 0 r₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min zero_lt_one (one_div_pos.mpr hc))
  have h_eq :
      Metric.boxDimScaleRatio f =ᶠ[𝓝[>] 0]
        ((Metric.boxDimScaleRatio g ∘ φ) *
          fun r ↦ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal)) := by
    filter_upwards [hfg, hr₀_mem] with r hfg_r hr
    simp only [Metric.boxDimScaleRatio_apply, Function.comp_apply, Pi.mul_apply, φ]
    rw [hfg_r, ← EReal.coe_mul,
      div_mul_div_cancel₀ (neg_ne_zero.mpr (Real.log_neg (hcr r hr).1 (hcr r hr).2).ne)]
  have hv_lim :
      Tendsto (fun r : ℝ ↦ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 1) := by
    have h_congr :
        (fun r : ℝ ↦ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
          fun r ↦ (((1 : ℝ) + (-Real.log c) / -Real.log r : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hnlog : -Real.log r ≠ 0 := neg_ne_zero.mpr (Real.log_neg hr.1 hr.2).ne
      congr 1
      rw [Real.log_mul hc.ne' hr.1.ne',
        show -(Real.log c + Real.log r) = 1 * (-Real.log r) + (-Real.log c) by ring,
        add_div, mul_div_cancel_right₀ 1 hnlog]
    refine ((continuous_coe_real_ereal.tendsto 1).comp ?_).congr' h_congr.symm
    have h0 : Tendsto (fun r : ℝ ↦ (-Real.log c) / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hu_nonneg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ (Metric.boxDimScaleRatio g ∘ φ) r := by
    filter_upwards [hr₀_mem] with r hr
    simp only [Metric.boxDimScaleRatio_apply, Function.comp_apply, φ, EReal.coe_nonneg]
    refine div_nonneg ?_ (neg_nonneg.mpr (Real.log_nonpos (hcr r hr).1.le (hcr r hr).2.le))
    rcases (g (c * r)).eq_zero_or_pos with h0 | hp
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hv_nonneg :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : EReal) ≤ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal) := by
    filter_upwards [hr₀_mem] with r hr
    exact EReal.coe_nonneg.mpr (div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos (hcr r hr).1.le (hcr r hr).2.le))
      (neg_nonneg.mpr (Real.log_nonpos hr.1.le (hr.2.le.trans (min_le_left _ _)))))
  calc
    Filter.limsup (Metric.boxDimScaleRatio f) (𝓝[>] 0)
      = Filter.limsup ((Metric.boxDimScaleRatio g ∘ φ) *
          fun r ↦ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) :=
        limsup_congr h_eq
    _ ≤ Filter.limsup (Metric.boxDimScaleRatio g ∘ φ) (𝓝[>] 0) *
          Filter.limsup (fun r : ℝ ↦ ((-Real.log (c * r) / -Real.log r : ℝ) : EReal))
            (𝓝[>] 0) :=
        EReal.limsup_mul_le hu_nonneg.frequently hv_nonneg
          (Or.inr (by rw [hv_lim.limsup_eq]; exact EReal.coe_ne_top 1))
          (Or.inr (by rw [hv_lim.limsup_eq]; exact EReal.coe_ne_zero.mpr one_ne_zero))
    _ = Filter.limsup (Metric.boxDimScaleRatio g ∘ φ) (𝓝[>] 0) := by
        rw [hv_lim.limsup_eq, mul_one]
    _ ≤ Filter.limsup (Metric.boxDimScaleRatio g) (𝓝[>] 0) := hφ.limsup_comp_le_limsup

private lemma limsup_boxDimScaleRatio_two_mul_packingNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    Filter.limsup
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat))
        (𝓝[>] 0) =
      Metric.eUpperBoxDim A := by
  rw [Metric.eUpperBoxDim_eq_limsup_packingNumber (totallyBounded_of_isBounded_euclidean hA)]
  refine le_antisymm ?_ ?_
  · exact limsup_boxDimScaleRatio_mul_le two_pos (Eventually.of_forall fun _ ↦ rfl)
  · refine limsup_boxDimScaleRatio_mul_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
    filter_upwards with r
    rw [show 2 * (1 / 2 * r) = r by ring]

private lemma liminf_coe_ofReal_eq {f : ℝ → ℝ} (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ f r) :
    ((Filter.liminf (fun r ↦ ENNReal.ofReal (f r)) (𝓝[>] 0) : ℝ≥0∞) : EReal) =
      Filter.liminf (fun r ↦ ((f r : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt _
    continuous_coe_ennreal_ereal.continuousAt]
  refine liminf_congr ?_
  filter_upwards [hf] with r hr
  simp only [Function.comp_apply, EReal.coe_ennreal_ofReal, max_eq_left hr]

private lemma lowerBoxDim_eq_liminf_coveringNumber {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_bdd : Bornology.IsBounded A) :
    (Metric.lowerBoxDim A : EReal) =
      Filter.liminf
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat))
        (𝓝[>] 0) := by
  have h1 := Metric.lowerBoxDim_eq_liminf_log_div_neg_log hA_bdd zero_lt_one zero_lt_one zero_lt_one
    (N := fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat)
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean hA_bdd hρ.1)])
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean hA_bdd hρ.1)]
      exact Metric.coveringNumber_le_packingNumber ρ.toNNReal A)
  rw [h1, liminf_coe_ofReal_eq]
  · rfl
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    refine div_nonneg ?_ (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
    rcases ((Metric.coveringNumber r.toNNReal A).toNat).eq_zero_or_pos with h0 | hp
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)

/-- For every nonempty bounded subset $A \subseteq \mathbb{R}^n$, the extended upper Minkowski
dimension `eUpperMinkowskiDim A` equals `Metric.eUpperBoxDim A`. -/
theorem eUpperMinkowskiDim_eq_eUpperBoxDim {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    eUpperMinkowskiDim A = Metric.eUpperBoxDim A := by
  have htb := totallyBounded_of_isBounded_euclidean hA_bdd
  refine le_antisymm ?_ ?_
  · have hle : eUpperMinkowskiDim A ≤
        Filter.limsup (fun ε ↦ Metric.boxDimScaleRatio
          (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat) ε +
          ((Real.log (unitBallVol n * 2 ^ n) / -Real.log ε : ℝ) : EReal)) (𝓝[>] 0) :=
      limsup_le_limsup (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦
        (volumeBoxRatio_sandwich hA_ne hA_bdd hε.1 hε.2).2)
    rwa [limsup_add_tendsto_zero (tendsto_const_div_neg_log_ereal _),
      ← Metric.eUpperBoxDim_eq_limsup_coveringNumber htb] at hle
  · have hge :
        Filter.limsup (fun ε ↦ Metric.boxDimScaleRatio
          (fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat) ε +
          ((Real.log (unitBallVol n) / -Real.log ε : ℝ) : EReal)) (𝓝[>] 0) ≤
        eUpperMinkowskiDim A :=
      limsup_le_limsup (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦
        (volumeBoxRatio_sandwich hA_ne hA_bdd hε.1 hε.2).1)
    rwa [limsup_add_tendsto_zero (tendsto_const_div_neg_log_ereal _),
      limsup_boxDimScaleRatio_two_mul_packingNumber hA_bdd] at hge

/-- For every nonempty bounded subset $A \subseteq \mathbb{R}^n$, the extended lower Minkowski
dimension `eLowerMinkowskiDim A` equals `(Metric.lowerBoxDim A : EReal)`. -/
theorem eLowerMinkowskiDim_eq_lowerBoxDim {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    eLowerMinkowskiDim A = (Metric.lowerBoxDim A : EReal) := by
  have htb := totallyBounded_of_isBounded_euclidean hA_bdd
  have hpack_eq : (Metric.lowerBoxDim A : EReal) = Filter.liminf
      (Metric.boxDimScaleRatio (fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat))
      (𝓝[>] 0) := by
    have h2 := Metric.lowerBoxDim_eq_liminf_log_div_neg_log hA_bdd two_pos
      (by norm_num : (0 : ℝ) < 4) zero_lt_one
      (N := fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat)
      (fun ρ hρ ↦ by
        have h4pos : (0 : ℝ) < 4 * ρ := by linarith [hρ.1]
        have hcov_diam : Metric.coveringNumber (4 * ρ).toNNReal A ≤
            (Metric.diamCoveringNumber (4 * ρ) A : ℕ∞) := by
          simpa only [Real.coe_toNNReal (4 * ρ) h4pos.le] using
            Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
              (Real.toNNReal_pos.mpr h4pos) htb
        have hdiam_pack : Metric.diamCoveringNumber (4 * ρ) A ≤
            (Metric.packingNumber (2 * ρ).toNNReal A).toNat := by
          rw [show 4 * ρ = 2 * (2 * ρ) by ring]
          exact Metric.diamCoveringNumber_two_mul_le_packingNumber htb (by linarith [hρ.1])
        exact hcov_diam.trans (Nat.cast_le.mpr hdiam_pack))
      (fun ρ _ ↦ ENat.natCast_toNat_le_self _)
    rw [h2, liminf_coe_ofReal_eq]
    · rfl
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      refine div_nonneg ?_ (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
      rcases ((Metric.packingNumber (2 * r).toNNReal A).toNat).eq_zero_or_pos with h0 | hp
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast hp)
  refine le_antisymm ?_ ?_
  · have hle : eLowerMinkowskiDim A ≤
        Filter.liminf (fun ε ↦ Metric.boxDimScaleRatio
          (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat) ε +
          ((Real.log (unitBallVol n * 2 ^ n) / -Real.log ε : ℝ) : EReal)) (𝓝[>] 0) :=
      liminf_le_liminf (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦
        (volumeBoxRatio_sandwich hA_ne hA_bdd hε.1 hε.2).2)
    rwa [liminf_add_tendsto_zero (tendsto_const_div_neg_log_ereal _),
      ← lowerBoxDim_eq_liminf_coveringNumber hA_bdd] at hle
  · have hge :
        Filter.liminf (fun ε ↦ Metric.boxDimScaleRatio
          (fun r ↦ (Metric.packingNumber (2 * r).toNNReal A).toNat) ε +
          ((Real.log (unitBallVol n) / -Real.log ε : ℝ) : EReal)) (𝓝[>] 0) ≤
        eLowerMinkowskiDim A :=
      liminf_le_liminf (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hε ↦
        (volumeBoxRatio_sandwich hA_ne hA_bdd hε.1 hε.2).1)
    rwa [liminf_add_tendsto_zero (tendsto_const_div_neg_log_ereal _), ← hpack_eq] at hge

/-- Equivalence between the Minkowski volume-scaling and box-covering definitions of
box-counting dimension for any nonempty bounded subset $A \subseteq \mathbb{R}^n$. -/
theorem hasMinkowskiDim_iff_hasBoxDim {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A)
    {d : ℝ} :
    HasMinkowskiDim A d ↔ HasBoxDim A d := by
  have htb := totallyBounded_of_isBounded_euclidean hA_bdd
  constructor
  · intro hM
    have hM_ereal : Tendsto (volumeBoxRatio A) (𝓝[>] 0) (𝓝 (d : EReal)) :=
      (continuous_coe_real_ereal.tendsto d).comp hM
    have hbox_sup : Filter.limsup
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat))
        (𝓝[>] 0) = (d : EReal) := by
      rw [← Metric.eUpperBoxDim_eq_limsup_coveringNumber htb,
        ← eUpperMinkowskiDim_eq_eUpperBoxDim hA_ne hA_bdd, eUpperMinkowskiDim_def,
        hM_ereal.limsup_eq]
    have hbox_inf : Filter.liminf
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat))
        (𝓝[>] 0) = (d : EReal) := by
      rw [← lowerBoxDim_eq_liminf_coveringNumber hA_bdd,
        ← eLowerMinkowskiDim_eq_lowerBoxDim hA_ne hA_bdd, eLowerMinkowskiDim_def,
        hM_ereal.liminf_eq]
    exact EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hbox_inf hbox_sup)
  · intro hB
    have hB_ereal : Tendsto
        (Metric.boxDimScaleRatio (fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat))
        (𝓝[>] 0) (𝓝 (d : EReal)) := by
      rw [Metric.boxDimScaleRatio_def]
      exact (continuous_coe_real_ereal.tendsto d).comp hB
    have hsup : eUpperMinkowskiDim A = (d : EReal) := by
      rw [eUpperMinkowskiDim_eq_eUpperBoxDim hA_ne hA_bdd,
        Metric.eUpperBoxDim_eq_limsup_coveringNumber htb, hB_ereal.limsup_eq]
    have hinf : eLowerMinkowskiDim A = (d : EReal) := by
      rw [eLowerMinkowskiDim_eq_lowerBoxDim hA_ne hA_bdd,
        lowerBoxDim_eq_liminf_coveringNumber hA_bdd, hB_ereal.liminf_eq]
    exact EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hinf hsup)

end MinkowskiBoxEquivalence

/-! ### Hausdorff Dimension Upper Bound by Box-Counting Dimension -/

section HausdorffComparison

/-- A finite diameter-$\varepsilon$ cover of $A \subseteq \mathbb{R}^n$ of cardinality $m$ bounds
the $s$-dimensional $\varepsilon$-Hausdorff premeasure of $A$ by $m \varepsilon^s$. -/
theorem hausdorffMeasure_le_rpow_of_hasDiamCover {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {ε s : ℝ} {m : ℕ}
    (hε : 0 < ε) (hs : 0 < s) (hcov : Metric.HasDiamCover ε A m) :
    (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ k, t k)
        (_ : ∀ k, Metric.ediam (t k) ≤ ENNReal.ofReal ε),
      ∑' k, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) ≤
      (m : ℝ≥0∞) * ENNReal.ofReal (ε ^ s) := by
  obtain ⟨U, hU_cov, hU_diam⟩ := hcov
  let t : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ if hk : k < m then U ⟨k, hk⟩ else ∅
  have ht_cov : A ⊆ ⋃ k, t k := fun x hx ↦ by
    rcases mem_iUnion.mp (hU_cov hx) with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i.1, by simp [t, i.2, hi]⟩
  have ht_diam : ∀ k, Metric.ediam (t k) ≤ ENNReal.ofReal ε := fun k ↦ by
    by_cases hk : k < m
    · simp only [t, hk, ↓reduceDIte]
      refine Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        ((Metric.dist_le_diam_of_mem (hU_diam ⟨k, hk⟩).1 hx hy).trans (hU_diam ⟨k, hk⟩).2)
    · simp [t, hk]
  refine (iInf₂_le t ht_cov).trans ((iInf_le _ ht_diam).trans ?_)
  have hterm : ∀ k : ℕ, (⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s) ≤
      if k < m then ENNReal.ofReal ε ^ s else 0 := fun k ↦ by
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte]
      exact iSup_le fun _ ↦ ENNReal.rpow_le_rpow (ht_diam k) hs.le
    · simp [t, hk, hs]
  calc
    (∑' k : ℕ, ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ s)
      ≤ ∑' k : ℕ, if k < m then ENNReal.ofReal ε ^ s else 0 := tsum_le_tsum hterm
    _ = ∑ k ∈ Finset.range m, if k < m then ENNReal.ofReal ε ^ s else 0 :=
        tsum_eq_sum fun k hk ↦ ite_eq_right_iff.mpr fun hkm ↦ absurd (Finset.mem_range.mpr hkm) hk
    _ = (m : ℝ≥0∞) * ENNReal.ofReal ε ^ s := by
        rw [Finset.sum_congr rfl fun k hk ↦
          ite_eq_left_iff.mpr fun hkm ↦ absurd (Finset.mem_range.mp hk) hkm]
        simp
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (ε ^ s) := by rw [ENNReal.ofReal_rpow_of_pos hε]

/-- On $\mathbb{R}^n$, the Hausdorff dimension of any subset $A$ is bounded above by its lower
box-counting dimension: $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem dimH_le_lowerBoxDim_euclidean {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dimH A ≤ Metric.lowerBoxDim A :=
  Metric.dimH_le_lowerBoxDim A

/-- On $\mathbb{R}^n$, the Hausdorff dimension of any subset $A$ is bounded above by its upper
box-counting dimension: $\dim_{\mathrm{H}}(A) \le \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem dimH_le_upperBoxDim_euclidean {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dimH A ≤ Metric.upperBoxDim A :=
  Metric.dimH_le_upperBoxDim A

/-- If a bounded subset $A \subseteq \mathbb{R}^n$ admits a finite box-counting dimension
$d \in \mathbb{R}$, then its Hausdorff dimension satisfies $\dim_{\mathrm{H}}(A) \le d$. -/
theorem dimH_le_of_hasBoxDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) {d : ℝ} (hd : HasBoxDim A d) :
    dimH A ≤ ENNReal.ofReal d := by
  have hub := Metric.upperBoxDim_eq_limsup_log_div_neg_log hA zero_lt_one zero_lt_one zero_lt_one
    (N := fun r ↦ (Metric.coveringNumber r.toNNReal A).toNat)
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean hA hρ.1)])
    (fun ρ hρ ↦ by
      rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_euclidean hA hρ.1)]
      exact Metric.coveringNumber_le_packingNumber ρ.toNNReal A)
  have htend :
      Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log ((Metric.coveringNumber r.toNNReal A).toNat : ℝ) /
          (-Real.log r)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.tendsto d).comp hd
  exact (dimH_le_upperBoxDim_euclidean A).trans_eq (hub.trans htend.limsup_eq)

end HausdorffComparison

end Papers.arxiv_2410_07218
