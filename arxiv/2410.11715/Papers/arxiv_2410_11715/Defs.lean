module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.DirichletHeatKernel
public import PaperLib.Combinatorics.WeightedGraph.IntrinsicMetricExt
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Combinatorics.WeightedGraph.MinimalHeatKernel
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Standing Graph Setup, Functional Inequalities, and Heat Subsolutions on Weighted Graphs

This module establishes the shared definitions, standing metric-measure graph setup, analytic
rate and correction functions, heat subsolution and finite-domain Dirichlet heat solution APIs,
and concrete integer-lattice instances for Christian Rose's characterization of Gaussian upper
heat kernel bounds and relative Faber-Krahn inequalities on locally finite weighted graphs
(`arXiv:2410.11715v1`), under standard Lean axioms.

## Main declarations

- **Intrinsic path metric setup**: `Papers.arxiv_2410_11715.IsIntrinsicPathMetric`,
  `Papers.arxiv_2410_11715.ballFinset`, `Papers.arxiv_2410_11715.ρ_eq_zero_iff`,
  `Papers.arxiv_2410_11715.ρ_pos_of_ne`, `Papers.arxiv_2410_11715.jumpSize_pos_of_nontrivial`,
  `Papers.arxiv_2410_11715.exists_geodesic_walk`, `Papers.arxiv_2410_11715.combinatorialDist`,
  `Papers.arxiv_2410_11715.isIntrinsicPathMetric_normalizing`,
  `Papers.arxiv_2410_11715.jumpSize_combinatorialDist_eq_one`.
- **Integer lattice instance**: `Papers.arxiv_2410_11715.intGraphWeight`,
  `Papers.arxiv_2410_11715.intDist`,
  `Papers.arxiv_2410_11715.isIntrinsicPathMetric_int_counting`,
  `Papers.arxiv_2410_11715.isIntrinsicPathMetric_int_normalizing`,
  `Papers.arxiv_2410_11715.jumpSize_int_eq_one`,
  `Papers.arxiv_2410_11715.intrinsicDiam_int_eq_top`.
- **Davies-Pang rate function and core properties**: `Papers.arxiv_2410_11715.zeta`,
  `Papers.arxiv_2410_11715.tendsto_zeta_div_quadratic_atTop`,
  `Papers.arxiv_2410_11715.FaberKrahn`, `Papers.arxiv_2410_11715.FaberKrahnFrom`,
  `Papers.arxiv_2410_11715.GaussianUpperBound`,
  `Papers.arxiv_2410_11715.GaussianUpperBoundFrom`, `Papers.arxiv_2410_11715.VolumeDoubling`,
  `Papers.arxiv_2410_11715.VolumeDoublingUpTo`, `Papers.arxiv_2410_11715.VolumeDoublingGlobal`,
  `Papers.arxiv_2410_11715.LocalRegularity`, `Papers.arxiv_2410_11715.LocalRegularityFrom`,
  `Papers.arxiv_2410_11715.OnDiagonalBound`,
  `Papers.arxiv_2410_11715.onDiagonalBound_of_gaussianUpperBound`.
- **Correction functions and cylinders**: `Papers.arxiv_2410_11715.theta`,
  `Papers.arxiv_2410_11715.tauRho`, `Papers.arxiv_2410_11715.nuTerm`,
  `Papers.arxiv_2410_11715.phiLarge`, `Papers.arxiv_2410_11715.phiFull`,
  `Papers.arxiv_2410_11715.psiTerm`, `Papers.arxiv_2410_11715.spaceTimeCyl`,
  `Papers.arxiv_2410_11715.setSup`.
- **Combinatorial interior, heat subsolutions, and discrete carré du champ**:
  `Papers.arxiv_2410_11715.combInterior`, `Papers.arxiv_2410_11715.IsHeatSubsolutionOn`,
  `Papers.arxiv_2410_11715.IsHeatSolutionOn`,
  `Papers.arxiv_2410_11715.IsHeatSubsolutionOn.hasDerivWithinAt_Icc`,
  `Papers.arxiv_2410_11715.isHeatSolutionOn_minimalHeatApply`,
  `Papers.arxiv_2410_11715.isHeatSubsolutionOn_minimalHeatApply`,
  `Papers.arxiv_2410_11715.IsDirichletHeatSolutionOn`,
  `Papers.arxiv_2410_11715.isDirichletHeatSolutionOn_dirichletHeatApply`,
  `Papers.arxiv_2410_11715.dGamma`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`):
- Section 1.1 (`main.tex:188–308`, Definitions `(FK)`, `(G)`, `(VD)`, and
  large-time Gaussian asymptotics of $\zeta$).
- Section 1.2 (`main.tex:386–430`, `515–537`, Definition `(L)` and degree-dependent correction
  functions $\theta$, $\tau_\rho$, $\nu$, $\Phi$, $\Psi$, $Q_x(s, t)$, and $\|\cdot\|_W$).
- Section 2 (`main.tex:642–650`), Section 3 (`main.tex:828–833`, `889–892`), Section 4
  (`main.tex:1527–1581`), Section 6 (`main.tex:2185–2189`), and Section 7 (`main.tex:2267–2274`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Standing Graph and Intrinsic Path Metric Setup -/

section GraphSetup

variable {X : Type*}

/-- Standing metric-measure graph assumption: $(X, b)$ is a locally finite connected weighted graph
over a positive vertex measure $m : X \to (0, \infty)$, and $\rho : X \to X \to \mathbb{R}$ is an
intrinsic walk metric for $(b, m)$ with finite closed distance balls and finite jump size. -/
structure IsIntrinsicPathMetric (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) : Prop where
  /-- Symmetry, nonnegativity, vanishing diagonal, and local summability of the edge weight $b$. -/
  hb : IsGraphWeight b
  /-- Local finiteness of $\{y \in X \mid b(x, y) \ne 0\}$ at every vertex $x \in X$. -/
  hfin : IsLocallyFiniteWeight b
  /-- Strict positivity $m(x) > 0$ of the vertex measure at every vertex $x \in X$. -/
  hm : IsVertexMeasure m
  /-- Intrinsic pseudometric bound $\sum_y b(x, y) \rho(x, y)^2 \le m(x)$ at every $x \in X$. -/
  hintr : IsIntrinsicPseudometric b m ρ
  /-- Finiteness (compactness in the discrete topology) of all closed distance balls $B_x(r)$. -/
  hballs : ∀ (x : X) (r : ℝ), (intrinsicBall ρ x r).Finite
  /-- Uniform boundedness $S < \infty$ of edge lengths $\rho(x, y)$ across $b(x, y) > 0$. -/
  hjump : HasFiniteJumpSize b ρ
  /-- Connectedness of the support graph and shortest-walk representation of $\rho$. -/
  hpath : (supportGraph b hb).Connected ∧
    ∃ w : X → X → ℝ, (supportGraph b hb).IsPosEdgeWeight w ∧
      ρ = (supportGraph b hb).weightedDist w

@[instance_reducible]
private noncomputable def locallyFiniteSupportGraph {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) : (supportGraph b hb).LocallyFinite :=
  fun x ↦ ((hfin x).subset fun _ hy ↦ ne_of_gt hy).fintype

/-- The underlying pseudometric structure extracted from `IsIntrinsicPathMetric`. -/
theorem IsIntrinsicPathMetric.isPseudometric {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) : IsPseudometric ρ := hG.hintr.isPseudometric

/-- Closed intrinsic ball $B_x(r) = \{y \in X \mid \rho(x, y) \le r\}$ bundled as a `Finset X`. -/
noncomputable def ballFinset {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) (r : ℝ) : Finset X := (hG.hballs x r).toFinset

lemma ballFinset_def {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) (r : ℝ) :
    ballFinset hG x r = (hG.hballs x r).toFinset := rfl

@[simp, grind =] lemma mem_ballFinset {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {x : X} {r : ℝ} {y : X} :
    y ∈ ballFinset hG x r ↔ ρ x y ≤ r := by simp [ballFinset_def]

@[simp, grind =] lemma coe_ballFinset {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) (r : ℝ) :
    (ballFinset hG x r : Set X) = intrinsicBall ρ x r := (hG.hballs x r).coe_toFinset

/-- Every center $x \in X$ lies in its finite ball `ballFinset hG x r` for $r \ge 0$. -/
theorem self_mem_ballFinset {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {r : ℝ} (hr : 0 ≤ r) : x ∈ ballFinset hG x r :=
  (mem_ballFinset hG).mpr ((hG.isPseudometric.self x).trans_le hr)

/-- Nonemptiness of `ballFinset hG x r` for $r \ge 0$. -/
theorem ballFinset_nonempty {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    (ballFinset hG x r).Nonempty := ⟨x, self_mem_ballFinset hG x hr⟩

/-- Monotonicity of `ballFinset hG x r` with respect to the radius $r$. -/
theorem ballFinset_mono {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballFinset hG x r₁ ⊆ ballFinset hG x r₂ :=
  fun _ hy ↦ (mem_ballFinset hG).mpr (((mem_ballFinset hG).mp hy).trans hr)

/-- Finite-sum representation of the vertex measure $m(B_x(r))$ of an intrinsic ball. -/
theorem subsetMeasure_intrinsicBall_eq_sum {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) (r : ℝ) :
    subsetMeasure m (intrinsicBall ρ x r) = ∑ y ∈ ballFinset hG x r, m y := by
  rw [← coe_ballFinset hG x r, subsetMeasure_coe_finset]

/-- Strict positivity $m(B_x(r)) > 0$ for every $x \in X$ and $r \ge 0$. -/
theorem subsetMeasure_intrinsicBall_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    0 < subsetMeasure m (intrinsicBall ρ x r) :=
  subsetMeasure_pos_of_nonempty_finite hG.hm
    ⟨x, self_mem_intrinsicBall hG.isPseudometric x hr⟩ (hG.hballs x r)

/-- Under `IsIntrinsicPathMetric`, $\rho$ separates points: $\rho(x, y) = 0 \iff x = y$. -/
theorem ρ_eq_zero_iff {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {x y : X} : ρ x y = 0 ↔ x = y := by
  obtain ⟨hconn, w, hw, hρ⟩ := hG.hpath
  rw [hρ]
  let instLF : (supportGraph b hG.hb).LocallyFinite := locallyFiniteSupportGraph hG.hb hG.hfin
  exact @SimpleGraph.weightedDist_eq_zero_iff _ (supportGraph b hG.hb) instLF hconn w
    (fun _ _ h ↦ hw.pos h) x y

/-- Distinct vertices $x \ne y$ have strictly positive intrinsic path distance $\rho(x, y) > 0$. -/
theorem ρ_pos_of_ne {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {x y : X} (hxy : x ≠ y) : 0 < ρ x y :=
  lt_of_le_of_ne (hG.isPseudometric.nonneg x y) fun h0 ↦ hxy ((ρ_eq_zero_iff hG).mp h0.symm)

/-- On any nontrivial graph satisfying `IsIntrinsicPathMetric`, `jumpSize b ρ` is positive. -/
theorem jumpSize_pos_of_nontrivial [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) : 0 < jumpSize b ρ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨p⟩ := hG.hpath.1 x y
  cases p with
  | nil => exact False.elim (hxy rfl)
  | cons hadj _ =>
    exact lt_of_lt_of_le (ρ_pos_of_ne hG hadj.ne) (le_jumpSize_of_pos_weight hG.hjump hadj)

/-- **Discrete Hopf-Rinow Geodesic Path Theorem**: any $x, y \in X$ are joined by a simple path $p$
in `supportGraph b hG.hb` along which distances add, with edge lengths bounded by `jumpSize b ρ`. -/
theorem exists_geodesic_walk {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (x y : X) :
    ∃ p : (supportGraph b hG.hb).Walk x y,
      p.IsPath ∧ (∀ z ∈ p.support, ρ x y = ρ x z + ρ z y) ∧
        ∀ ⦃u v : X⦄, (supportGraph b hG.hb).Adj u v → ρ u v ≤ jumpSize b ρ := by
  classical
  obtain ⟨hconn, w, hw, hρ⟩ := hG.hpath
  let G := supportGraph b hG.hb
  let instLF : G.LocallyFinite := locallyFiniteSupportGraph hG.hb hG.hfin
  have hcomp : @CompleteSpace (G.WeightedMetric w hconn hw)
      (@SimpleGraph.instMetricSpaceWeightedMetric _ G instLF w hconn hw).toUniformSpace := by
    refine (@SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite _ G instLF w
      hconn hw).mpr fun x₀ r ↦ ?_
    simpa [G, ← hρ, intrinsicBall_def] using hG.hballs x₀ r
  obtain ⟨p, hp, hwt⟩ := @SimpleGraph.exists_isPath_weight_eq_weightedDist_of_complete _ G instLF
    w hconn hw hcomp x y
  refine ⟨p, hp, fun z hz ↦ ?_, fun u v hadj ↦ le_jumpSize_of_pos_weight hG.hjump hadj⟩
  rw [hρ]
  have hsplit := congrArg (SimpleGraph.Walk.weight w) (p.take_spec hz)
  rw [SimpleGraph.Walk.weight_append, hwt] at hsplit
  have h1 := G.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (p.takeUntil z hz)
  have h2 := G.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (p.dropUntil z hz)
  have h3 := G.weightedDist_triangle hconn (fun _ _ h ↦ hw.nonneg h) x z y
  dsimp only [G] at hsplit h1 h2 h3
  linarith

/-- The combinatorial shortest-path metric $\rho_c$ (`w ≡ 1`) on `supportGraph b hb`. -/
noncomputable def combinatorialDist (b : X → X → ℝ) (hb : IsGraphWeight b) : X → X → ℝ :=
  (supportGraph b hb).weightedDist (fun _ _ ↦ 1)

lemma combinatorialDist_def (b : X → X → ℝ) (hb : IsGraphWeight b) :
    combinatorialDist b hb = (supportGraph b hb).weightedDist (fun _ _ ↦ 1) := rfl

/-- On any nontrivial locally finite connected weighted graph $(X, b)$, `combinatorialDist b hb`
satisfies `IsIntrinsicPathMetric` for the normalizing measure $m = \mathrm{weightedDegree}(b)$. -/
theorem isIntrinsicPathMetric_normalizing [Nontrivial X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) :
    IsIntrinsicPathMetric b (weightedDegree b) (combinatorialDist b hb) := by
  let G := supportGraph b hb
  let instLF : G.LocallyFinite := locallyFiniteSupportGraph hb hfin
  have hw : G.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := G.isPosEdgeWeight_const zero_lt_one
  have hm : IsVertexMeasure (weightedDegree b) := fun x ↦ by
    classical
    obtain ⟨y, z, hyz⟩ := exists_pair_ne X
    obtain ⟨u, hxu⟩ : ∃ u : X, x ≠ u :=
      if hxy : x = y then ⟨z, hxy ▸ hyz⟩ else ⟨y, hxy⟩
    obtain ⟨p⟩ := hconn x u
    cases p with
    | nil => exact False.elim (hxu rfl)
    | cons hadj _ =>
      exact lt_of_lt_of_le hadj ((hb.summable x).le_tsum _ fun w _ ↦ hb.nonneg x w)
  have hcomp : @CompleteSpace (G.WeightedMetric (fun _ _ ↦ 1) hconn hw)
      (@SimpleGraph.instMetricSpaceWeightedMetric _ G instLF _ hconn hw).toUniformSpace :=
    (@SimpleGraph.completeSpace_weightedMetric_iff_forall_ray_not_summable _ G instLF _ hconn
      hw).mpr fun _ _ hsum ↦ by simpa using hsum.tendsto_atTop_zero
  exact
    { hb := hb, hfin := hfin, hm := hm
      hintr := isIntrinsicPseudometric_weightedDist_one hb hconn
      hballs := (@SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite _ G instLF
        _ hconn hw).mp hcomp
      hjump := hasFiniteJumpSize_weightedDist_one hb
      hpath := ⟨hconn, fun _ _ ↦ 1, hw, rfl⟩ }

/-- On any nontrivial connected weighted graph $(X, b)$, `combinatorialDist b hb` has jump size
$1$. -/
theorem jumpSize_combinatorialDist_eq_one [Nontrivial X] {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) : jumpSize b (combinatorialDist b hb) = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact False.elim (hxy rfl)
  | cons hadj _ => exact jumpSize_weightedDist_one_eq_one hb ⟨_, _, hadj⟩

end GraphSetup

/-! ### Concrete Intended-Domain Instance on the Integer Lattice $\mathbb{Z}$ -/

section IntegerLattice

/-- Nearest-neighbor edge weight on $\mathbb{Z}$ assigning weight $1 / 2$ to $|j - k| = 1$. -/
noncomputable def intGraphWeight (j k : ℤ) : ℝ := if |j - k| = 1 then 1 / 2 else 0

lemma intGraphWeight_def (j k : ℤ) :
    intGraphWeight j k = if |j - k| = 1 then 1 / 2 else 0 := rfl

/-- Standard distance $\rho(j, k) = |(j : \mathbb{R}) - (k : \mathbb{R})|$ on $\mathbb{Z}$. -/
def intDist (j k : ℤ) : ℝ := |(j : ℝ) - (k : ℝ)|

lemma intDist_def (j k : ℤ) : intDist j k = |(j : ℝ) - (k : ℝ)| := rfl

private lemma abs_sub_eq_one_iff (j k : ℤ) : |j - k| = 1 ↔ k = j - 1 ∨ k = j + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- `intGraphWeight` is a valid symmetric locally summable graph weight on $\mathbb{Z}$. -/
theorem isGraphWeight_intGraphWeight : IsGraphWeight intGraphWeight := by
  refine ⟨fun j k ↦ ?_, fun j k ↦ by simp only [intGraphWeight, abs_sub_comm],
    fun j ↦ by simp [intGraphWeight], fun j ↦ ?_⟩
  · dsimp only [intGraphWeight]; split_ifs <;> norm_num
  · refine summable_of_ne_finset_zero (s := {j - 1, j + 1}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [intGraphWeight, mt (abs_sub_eq_one_iff j k).mp (not_or.mpr hk)]

/-- `intGraphWeight` is locally finite on $\mathbb{Z}$. -/
theorem isLocallyFiniteWeight_intGraphWeight : IsLocallyFiniteWeight intGraphWeight := by
  intro j
  refine ({j - 1, j + 1} : Finset ℤ).finite_toSet.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, intGraphWeight, ne_eq, ite_eq_right_iff, one_div, inv_eq_zero,
    OfNat.ofNat_ne_zero, imp_false, Decidable.not_not] at hk
  simpa [Finset.coe_insert, Finset.coe_singleton] using (abs_sub_eq_one_iff j k).mp hk

/-- Every integer $j \in \mathbb{Z}$ has unit weighted degree under `intGraphWeight`. -/
@[simp, grind =] theorem weightedDegree_intGraphWeight (j : ℤ) :
    weightedDegree intGraphWeight j = 1 := by
  rw [weightedDegree_def, tsum_eq_sum (s := ({j - 1, j + 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by omega : j - 1 ≠ j + 1)]
    have h1 : |j - (j - 1)| = 1 := by rw [show j - (j - 1) = 1 by ring]; norm_num
    have h2 : |j - (j + 1)| = 1 := by rw [show j - (j + 1) = -1 by ring]; norm_num
    simp only [intGraphWeight_def, h1, h2, ↓reduceIte]; norm_num
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [intGraphWeight, mt (abs_sub_eq_one_iff j k).mp (not_or.mpr hk)]

private lemma exists_intWalk_add (j : ℤ) (d : ℕ) :
    ∃ p : (supportGraph intGraphWeight isGraphWeight_intGraphWeight).Walk j (j + d),
      p.weight (fun _ _ ↦ (1 : ℝ)) = d := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := ih
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hadj : (supportGraph intGraphWeight isGraphWeight_intGraphWeight).Adj
        (j + d) (j + d + 1) := by
      rw [supportGraph_adj, intGraphWeight_def]
      have h1 : |j + (d : ℤ) - (j + (d : ℤ) + 1)| = 1 := by
        rw [show j + (d : ℤ) - (j + (d : ℤ) + 1) = -1 by ring]; norm_num
      simp only [h1, ↓reduceIte]; norm_num
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.weight_concat, hp, Nat.cast_add, Nat.cast_one]⟩

/-- The support graph of `intGraphWeight` on $\mathbb{Z}$ is connected. -/
theorem connected_supportGraph_intGraphWeight :
    (supportGraph intGraphWeight isGraphWeight_intGraphWeight).Connected := by
  refine ⟨fun j k ↦ ?_⟩
  rcases le_total j k with hjk | hkj
  · let d : ℕ := (k - j).toNat
    have hk : k = j + d := by omega
    obtain ⟨p, _⟩ := exists_intWalk_add j d
    exact hk ▸ ⟨p⟩
  · let d : ℕ := (j - k).toNat
    have hj : j = k + d := by omega
    obtain ⟨p, _⟩ := exists_intWalk_add k d
    exact hj ▸ ⟨p.reverse⟩

/-- The combinatorial walk distance of `intGraphWeight` coincides with `intDist`. -/
theorem combinatorialDist_intGraphWeight :
    combinatorialDist intGraphWeight isGraphWeight_intGraphWeight = intDist := by
  let G := supportGraph intGraphWeight isGraphWeight_intGraphWeight
  ext j k
  have hlow : ∀ {u v : ℤ} (p : G.Walk u v), intDist u v ≤ p.weight (fun _ _ ↦ 1) := by
    intro u v p
    induction p with
    | nil => simp [intDist]
    | @cons a b c hadj q ih =>
      rw [SimpleGraph.Walk.weight_cons]
      have hab : |a - b| = 1 := by
        rw [supportGraph_adj, intGraphWeight_def] at hadj
        split_ifs at hadj with h
        · exact h
        · linarith
      have hab_real : |(a : ℝ) - (b : ℝ)| = 1 := by exact_mod_cast hab
      calc |(a : ℝ) - (c : ℝ)|
          ≤ |(a : ℝ) - (b : ℝ)| + |(b : ℝ) - (c : ℝ)| := abs_sub_le _ _ _
        _ = 1 + intDist b c := by rw [hab_real, intDist]
        _ ≤ 1 + q.weight (fun _ _ ↦ 1) := by linarith
  refine le_antisymm ?_ ?_
  · rcases le_total j k with hjk | hkj
    · let d : ℕ := (k - j).toNat
      have hk : k = j + d := by omega
      obtain ⟨p, hp⟩ := exists_intWalk_add j d
      rw [hk, combinatorialDist_def]
      refine (G.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans ?_
      rw [hp, intDist]; push_cast
      rw [show (j : ℝ) - ((j : ℝ) + (d : ℝ)) = -(d : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg d)]
    · let d : ℕ := (j - k).toNat
      have hj : j = k + d := by omega
      obtain ⟨p, hp⟩ := exists_intWalk_add k d
      rw [hj, combinatorialDist_def, G.weightedDist_symm (fun _ _ ↦ rfl)]
      refine (G.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans ?_
      rw [hp, intDist]; push_cast
      rw [show (k : ℝ) + (d : ℝ) - (k : ℝ) = (d : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg d)]
  · obtain ⟨p⟩ := connected_supportGraph_intGraphWeight j k
    rw [combinatorialDist_def, SimpleGraph.weightedDist_def]
    exact le_csInf ⟨p.weight (fun _ _ ↦ 1), p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ hlow q

/-- Concrete instantiation of `IsIntrinsicPathMetric` on $\mathbb{Z}$ for the normalizing measure
$m = \mathrm{weightedDegree}(\mathrm{intGraphWeight})$. -/
theorem isIntrinsicPathMetric_int_normalizing :
    IsIntrinsicPathMetric intGraphWeight (weightedDegree intGraphWeight) intDist := by
  rw [← combinatorialDist_intGraphWeight]
  exact isIntrinsicPathMetric_normalizing isGraphWeight_intGraphWeight
    isLocallyFiniteWeight_intGraphWeight connected_supportGraph_intGraphWeight

/-- Concrete instantiation of `IsIntrinsicPathMetric` on $\mathbb{Z}$ for the counting measure
$m \equiv 1$. -/
theorem isIntrinsicPathMetric_int_counting :
    IsIntrinsicPathMetric intGraphWeight (fun _ ↦ 1) intDist := by
  have hdeg : weightedDegree intGraphWeight = fun _ : ℤ ↦ (1 : ℝ) :=
    funext weightedDegree_intGraphWeight
  simpa [hdeg] using isIntrinsicPathMetric_int_normalizing

/-- The jump size of `intDist` on $(\mathbb{Z}, \mathrm{intGraphWeight})$ equals $1$. -/
theorem jumpSize_int_eq_one : jumpSize intGraphWeight intDist = 1 := by
  rw [← combinatorialDist_intGraphWeight]
  exact jumpSize_combinatorialDist_eq_one isGraphWeight_intGraphWeight
    connected_supportGraph_intGraphWeight

/-- The intrinsic diameter of $(\mathbb{Z}, \mathrm{intDist})$ is infinite ($\top$). -/
theorem intrinsicDiam_int_eq_top : intrinsicDiam intDist = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast]
  refine iSup_le fun k : ℕ ↦ ?_
  have heq : (k : ℝ≥0∞) = ENNReal.ofReal (intDist 0 (k : ℤ)) := by rw [intDist_def]; simp
  exact heq ▸ ofReal_le_intrinsicDiam intDist 0 (k : ℤ)

end IntegerLattice

/-! ### Davies-Pang Rate Function and Core Functional/Heat-Kernel Properties -/

section CoreProperties

/-- Davies-Pang off-diagonal rate function
$\zeta(S, d, t) = \frac{d}{S} \mathrm{arsinh}\bigl(\frac{d S}{t}\bigr) -
\frac{1}{S^2}\bigl(\sqrt{d^2 S^2 + t^2} - t\bigr)$ (with $\zeta(0, d, t) = 0$). -/
noncomputable def zeta (S d t : ℝ) : ℝ :=
  if S = 0 then 0
  else (d / S) * Real.arsinh (d * S / t) -
    (1 / S ^ 2) * (Real.sqrt (d ^ 2 * S ^ 2 + t ^ 2) - t)

lemma zeta_def (S d t : ℝ) :
    zeta S d t = if S = 0 then 0
      else (d / S) * Real.arsinh (d * S / t) -
        (1 / S ^ 2) * (Real.sqrt (d ^ 2 * S ^ 2 + t ^ 2) - t) := rfl

@[simp, grind =] lemma zeta_zero_left (d t : ℝ) : zeta 0 d t = 0 := by simp [zeta]

lemma zeta_of_ne_zero {S : ℝ} (hS : S ≠ 0) (d t : ℝ) :
    zeta S d t = (d / S) * Real.arsinh (d * S / t) -
      (1 / S ^ 2) * (Real.sqrt (d ^ 2 * S ^ 2 + t ^ 2) - t) := by
  simp [zeta_def, hS]

/-- At zero distance $d = 0$ and time $t \ge 0$, $\zeta(S, 0, t) = 0$. -/
theorem zeta_zero_dist (S : ℝ) {t : ℝ} (ht : 0 ≤ t) : zeta S 0 t = 0 := by
  by_cases hS : S = 0
  · simp [hS]
  · rw [zeta_of_ne_zero hS]; simp [Real.sqrt_sq ht]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfa : 0 ≤ f a) (hd : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Set.Ioo a b, 0 ≤ f' s) : 0 ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hfa
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    have hsub : 0 ≤ f b - f a := by
      have hdiv : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hpos c hc
      exact ((div_nonneg_iff.mp hdiv).resolve_right fun h ↦ by linarith [h.2]).1
    linarith

private lemma legendre_cosh_bounds {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ u * Real.sinh u - Real.cosh u + 1 ∧
      u * Real.sinh u - Real.cosh u + 1 ≤ Real.cosh u * (u ^ 2 / 2) ∧
      u ≤ Real.sinh u ∧ Real.sinh u ≤ u * Real.cosh u := by
  have hcosh : ∀ s : ℝ, 0 ≤ s → s ≤ u → Real.cosh s ≤ Real.cosh u := fun s hs hsu ↦ by
    have h := nonneg_of_hasDerivAt_nonneg hsu (by simp)
      (fun x ↦ (Real.hasDerivAt_cosh x).sub_const (Real.cosh s))
      (fun x hx ↦ Real.sinh_nonneg_iff.mpr (hs.trans hx.1.le))
    linarith
  have hd_sq : ∀ s : ℝ, HasDerivAt (fun x ↦ x ^ 2 / 2) s s := fun s ↦ by
    simpa [sq, show (s + s) / 2 = s by ring] using
      (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2)
  have hd_leg : ∀ s : ℝ, HasDerivAt (fun x ↦ x * Real.sinh x - Real.cosh x + 1)
      (s * Real.cosh s) s := fun s ↦ by
    have h := (((hasDerivAt_id s).mul (Real.hasDerivAt_sinh s)).sub
      (Real.hasDerivAt_cosh s)).add_const 1
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have h1 := nonneg_of_hasDerivAt_nonneg hu (by norm_num)
    (fun s ↦ ((hd_leg s).sub (hd_sq s)).congr_deriv (by ring))
    (fun s hs ↦ mul_nonneg hs.1.le (sub_nonneg.mpr (Real.one_le_cosh s)))
  have h2 := nonneg_of_hasDerivAt_nonneg hu (by norm_num)
    (fun s ↦ (((hd_sq s).const_mul (Real.cosh u)).sub (hd_leg s)).congr_deriv (by ring))
    (fun s hs ↦ mul_nonneg hs.1.le (sub_nonneg.mpr (hcosh s hs.1.le hs.2.le)))
  have h3 := nonneg_of_hasDerivAt_nonneg hu (by simp)
    (fun s ↦ (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
    (fun s _ ↦ sub_nonneg.mpr (Real.one_le_cosh s))
  have h4 := nonneg_of_hasDerivAt_nonneg hu (by simp)
    (fun s ↦ (((hasDerivAt_id s).mul_const (Real.cosh u)).sub (Real.hasDerivAt_sinh s)).congr_deriv
      (by ring))
    (fun s hs ↦ sub_nonneg.mpr (hcosh s hs.1.le hs.2.le))
  simp only [Pi.sub_apply, id_eq] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma zeta_eq_sinh_cosh {S d t : ℝ} (hS : S ≠ 0) (ht : 0 < t) :
    let u := Real.arsinh (d * S / t)
    zeta S d t = (t / S ^ 2) * (u * Real.sinh u - Real.cosh u + 1) := by
  intro u
  have hx : d * S / t = Real.sinh u := (Real.sinh_arsinh _).symm
  have hsqrt : Real.sqrt (d ^ 2 * S ^ 2 + t ^ 2) = t * Real.cosh u := by
    have harg : d ^ 2 * S ^ 2 + t ^ 2 = t ^ 2 * (1 + (d * S / t) ^ 2) := by
      field_simp [ht.ne']; ring
    rw [harg, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, ← Real.cosh_arsinh]
  have hdS : d / S = (t / S ^ 2) * Real.sinh u := by rw [← hx]; field_simp [hS, ht.ne']
  rw [zeta_of_ne_zero hS, hdS, hsqrt]
  change (t / S ^ 2) * Real.sinh u * u - 1 / S ^ 2 * (t * Real.cosh u - t) = _
  ring

/-- Nonnegativity of $\zeta(S, d, t)$ for $S \ge 0$, $d \ge 0$, and $t > 0$. -/
theorem zeta_nonneg {S d t : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (ht : 0 < t) : 0 ≤ zeta S d t := by
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · simp
  · rw [zeta_eq_sinh_cosh hSpos.ne' ht]
    have hu : 0 ≤ Real.arsinh (d * S / t) :=
      Real.arsinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hd hS) ht.le)
    exact mul_nonneg (div_nonneg ht.le (sq_nonneg S))
      (le_trans (div_nonneg (sq_nonneg _) zero_le_two) (legendre_cosh_bounds hu).1)

/-- **Large-time Gaussian asymptotics of $\zeta$**: for $S > 0$ and $r > 0$,
$\zeta(S, r, t) / (r^2 / (2 t)) \to 1$ as $t \to \infty$. -/
theorem tendsto_zeta_div_quadratic_atTop {S r : ℝ} (hS : 0 < S) (hr : 0 < r) :
    Filter.Tendsto (fun t : ℝ ↦ zeta S r t / (r ^ 2 / (2 * t))) Filter.atTop (nhds 1) := by
  let u : ℝ → ℝ := fun t ↦ Real.arsinh (r * S / t)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) :=
    (Real.continuous_arsinh.tendsto' 0 0 Real.arsinh_zero).comp
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have hcosh_tendsto : Filter.Tendsto (fun t : ℝ ↦ Real.cosh (u t)) Filter.atTop (nhds 1) :=
    (Real.continuous_cosh.tendsto' 0 1 Real.cosh_zero).comp hu_tendsto
  have hlow_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ 1 / (Real.cosh (u t)) ^ 2) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div (hcosh_tendsto.pow 2) (by norm_num)
    rwa [one_pow, div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto hcosh_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    have hx : 0 < r * S / t := div_pos (mul_pos hr hS) ht
    have hu_pos : 0 < u t := Real.arsinh_pos_iff.mpr hx
    obtain ⟨hb1, _, _, hb4⟩ := legendre_cosh_bounds hu_pos.le
    have hsinh_eq : Real.sinh (u t) = r * S / t := Real.sinh_arsinh _
    have hden : r ^ 2 / (2 * t) = (t / S ^ 2) * ((Real.sinh (u t)) ^ 2 / 2) := by
      rw [hsinh_eq]; field_simp [hS.ne', ht.ne']
    rw [zeta_eq_sinh_cosh hS.ne' ht, hden,
      mul_div_mul_left _ _ (div_pos ht (sq_pos_of_pos hS)).ne']
    have hsinh_pos : 0 < Real.sinh (u t) := hsinh_eq ▸ hx
    have hsq_le : (Real.sinh (u t)) ^ 2 / 2 ≤ (Real.cosh (u t)) ^ 2 * ((u t) ^ 2 / 2) := by
      have hmul := pow_le_pow_left₀ hsinh_pos.le hb4 2
      linarith
    have hnum_pos : 0 < (u t) ^ 2 / 2 := div_pos (sq_pos_of_pos hu_pos) zero_lt_two
    have hden_pos : 0 < (Real.sinh (u t)) ^ 2 / 2 := div_pos (sq_pos_of_pos hsinh_pos) zero_lt_two
    calc 1 / (Real.cosh (u t)) ^ 2
        = ((u t) ^ 2 / 2) / ((Real.cosh (u t)) ^ 2 * ((u t) ^ 2 / 2)) := by
            field_simp [hu_pos.ne']
      _ ≤ (u t * Real.sinh (u t) - Real.cosh (u t) + 1) / ((Real.sinh (u t)) ^ 2 / 2) :=
            div_le_div₀ (hb1.trans' hnum_pos.le) hb1 hden_pos hsq_le
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    have hx : 0 < r * S / t := div_pos (mul_pos hr hS) ht
    have hu_pos : 0 < u t := Real.arsinh_pos_iff.mpr hx
    obtain ⟨_, hb2, hb3, _⟩ := legendre_cosh_bounds hu_pos.le
    have hsinh_eq : Real.sinh (u t) = r * S / t := Real.sinh_arsinh _
    have hden : r ^ 2 / (2 * t) = (t / S ^ 2) * ((Real.sinh (u t)) ^ 2 / 2) := by
      rw [hsinh_eq]; field_simp [hS.ne', ht.ne']
    rw [zeta_eq_sinh_cosh hS.ne' ht, hden,
      mul_div_mul_left _ _ (div_pos ht (sq_pos_of_pos hS)).ne']
    have hsq_ge : (u t) ^ 2 / 2 ≤ (Real.sinh (u t)) ^ 2 / 2 := by
      have hmul := pow_le_pow_left₀ hu_pos.le hb3 2
      linarith
    have hnum_pos : 0 < (u t) ^ 2 / 2 := div_pos (sq_pos_of_pos hu_pos) zero_lt_two
    calc (u t * Real.sinh (u t) - Real.cosh (u t) + 1) / ((Real.sinh (u t)) ^ 2 / 2)
        ≤ (Real.cosh (u t) * ((u t) ^ 2 / 2)) / ((u t) ^ 2 / 2) :=
            div_le_div₀ (mul_nonneg (Real.cosh_pos _).le hnum_pos.le) hb2 hnum_pos hsq_ge
      _ = Real.cosh (u t) := by field_simp [hu_pos.ne']

variable {X : Type*}

/-- Relative Faber-Krahn inequality $FK(R_1, R_2, a, n)$ in $B \subseteq X$. -/
def FaberKrahn (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (a n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r ∈ Set.Icc R₁ R₂, ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x r →
    (a x r / r ^ 2) * (subsetMeasure m (intrinsicBall ρ x r) / subsetMeasure m U) ^ (2 / n x r) ≤
      dirichletEigenvalue b m U

lemma faberKrahn_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (a n : X → ℝ → ℝ) (B : Set X) :
    FaberKrahn b m ρ R₁ R₂ a n B =
      ∀ x ∈ B, ∀ r ∈ Set.Icc R₁ R₂, ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x r →
        (a x r / r ^ 2) *
          (subsetMeasure m (intrinsicBall ρ x r) / subsetMeasure m U) ^ (2 / n x r) ≤
          dirichletEigenvalue b m U := rfl

/-- Unbounded-scale relative Faber-Krahn inequality $FK(R_1, a, n)$ in $B \subseteq X$. -/
def FaberKrahnFrom (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (a n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r : ℝ, R₁ ≤ r → ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x r →
    (a x r / r ^ 2) * (subsetMeasure m (intrinsicBall ρ x r) / subsetMeasure m U) ^ (2 / n x r) ≤
      dirichletEigenvalue b m U

lemma faberKrahnFrom_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (a n : X → ℝ → ℝ) (B : Set X) :
    FaberKrahnFrom b m ρ R₁ a n B =
      ∀ x ∈ B, ∀ r : ℝ, R₁ ≤ r → ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ x r →
        (a x r / r ^ 2) *
          (subsetMeasure m (intrinsicBall ρ x r) / subsetMeasure m U) ^ (2 / n x r) ≤
          dirichletEigenvalue b m U := rfl

/-- Equivalence between `FaberKrahnFrom` from $R_1$ and `FaberKrahn` on all $[R_1, R_2]$. -/
theorem faberKrahnFrom_iff_forall_ge (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (a n : X → ℝ → ℝ) (B : Set X) :
    FaberKrahnFrom b m ρ R₁ a n B ↔ ∀ R₂ : ℝ, R₁ ≤ R₂ → FaberKrahn b m ρ R₁ R₂ a n B :=
  ⟨fun h _ _ x hx r hr U hU hUsub ↦ h x hx r hr.1 U hU hUsub,
    fun h x hx r hr U hU hUsub ↦ h r hr x hx r ⟨hr, le_rfl⟩ U hU hUsub⟩

/-- Gaussian upper heat kernel bound $G(R_1, R_2, \Psi, n)$ in $B \subseteq X$. -/
def GaussianUpperBound (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (Ψ : X → X → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, 0 < t → R₁ ^ 2 ≤ t →
    let S := jumpSize b ρ
    let s := min (Real.sqrt t) R₂
    let nxy := (n x s + n y s) / 2
    minimalHeatKernel b m t x y ≤
      Ψ x y s *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
            subsetMeasure m (intrinsicBall ρ y s))) *
        Real.exp (-spectralBottom b m * (t - min t (R₂ ^ 2)) - zeta S (ρ x y) t)

lemma gaussianUpperBound_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (Ψ : X → X → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) :
    GaussianUpperBound b m ρ R₁ R₂ Ψ n B =
      ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, 0 < t → R₁ ^ 2 ≤ t →
        let S := jumpSize b ρ; let s := min (Real.sqrt t) R₂; let nxy := (n x s + n y s) / 2
        minimalHeatKernel b m t x y ≤ Ψ x y s *
          ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
            Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
              subsetMeasure m (intrinsicBall ρ y s))) *
          Real.exp (-spectralBottom b m * (t - min t (R₂ ^ 2)) - zeta S (ρ x y) t) := rfl

/-- Unbounded-scale Gaussian upper heat kernel bound $G(R_1, \Psi, n)$ in $B \subseteq X$. -/
def GaussianUpperBoundFrom (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (Ψ : X → X → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, 0 < t → R₁ ^ 2 ≤ t →
    let S := jumpSize b ρ
    let s := Real.sqrt t
    let nxy := (n x s + n y s) / 2
    minimalHeatKernel b m t x y ≤
      Ψ x y s *
        ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
          Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
            subsetMeasure m (intrinsicBall ρ y s))) *
        Real.exp (-zeta S (ρ x y) t)

lemma gaussianUpperBoundFrom_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (Ψ : X → X → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) :
    GaussianUpperBoundFrom b m ρ R₁ Ψ n B =
      ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, 0 < t → R₁ ^ 2 ≤ t →
        let S := jumpSize b ρ; let s := Real.sqrt t; let nxy := (n x s + n y s) / 2
        minimalHeatKernel b m t x y ≤ Ψ x y s *
          ((max 1 ((t / S ^ 2) * (Real.arsinh (ρ x y * S / t)) ^ 2)) ^ (nxy / 2) /
            Real.sqrt (subsetMeasure m (intrinsicBall ρ x s) *
              subsetMeasure m (intrinsicBall ρ y s))) *
          Real.exp (-zeta S (ρ x y) t) := rfl

/-- Passing from bounded-scale `GaussianUpperBound` for arbitrarily large $R_2$ to
`GaussianUpperBoundFrom`. -/
theorem gaussianUpperBoundFrom_of_forall_ge {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    {R₁ R₀ : ℝ} {Ψ : X → X → ℝ → ℝ} {n : X → ℝ → ℝ} {B : Set X}
    (h : ∀ R₂ : ℝ, R₀ ≤ R₂ → GaussianUpperBound b m ρ R₁ R₂ Ψ n B) :
    GaussianUpperBoundFrom b m ρ R₁ Ψ n B := by
  intro x hx y hy t ht hR₁t
  let R₂ := max R₀ (Real.sqrt t)
  have hst : Real.sqrt t ≤ R₂ := le_max_right _ _
  have htR₂ : t ≤ R₂ ^ 2 := (Real.sq_sqrt ht.le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg t) hst 2)
  simpa [min_eq_left hst, min_eq_left htR₂] using h R₂ (le_max_left _ _) x hx y hy t ht hR₁t

/-- Volume doubling property $V(R_1, R_2, \Phi, n)$ on scales $R_1 \le r \le R \le R_2$. -/
def VolumeDoubling (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r R : ℝ, R₁ ≤ r → r ≤ R → R ≤ R₂ →
    subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
      Φ x r R * (R / r) ^ (n x R)

lemma volumeDoubling_def (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) :
    VolumeDoubling m ρ R₁ R₂ Φ n B =
      ∀ x ∈ B, ∀ r R : ℝ, R₁ ≤ r → r ≤ R → R ≤ R₂ →
        subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
          Φ x r R * (R / r) ^ (n x R) := rfl

/-- Volume doubling property $V(R_2, \Phi, n)$ for all positive radii $0 < r \le R \le R_2$. -/
def VolumeDoublingUpTo (m : X → ℝ) (ρ : X → X → ℝ) (R₂ : ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ R₂ →
    subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
      Φ x r R * (R / r) ^ (n x R)

lemma volumeDoublingUpTo_def (m : X → ℝ) (ρ : X → X → ℝ) (R₂ : ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) :
    VolumeDoublingUpTo m ρ R₂ Φ n B =
      ∀ x ∈ B, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ R₂ →
        subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
          Φ x r R * (R / r) ^ (n x R) := rfl

/-- Global volume doubling property $V(\Phi, n)$ for all $0 < r \le R$ in $B \subseteq X$. -/
def VolumeDoublingGlobal (m : X → ℝ) (ρ : X → X → ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r R : ℝ, 0 < r → r ≤ R →
    subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
      Φ x r R * (R / r) ^ (n x R)

lemma volumeDoublingGlobal_def (m : X → ℝ) (ρ : X → X → ℝ)
    (Φ : X → ℝ → ℝ → ℝ) (n : X → ℝ → ℝ) (B : Set X) :
    VolumeDoublingGlobal m ρ Φ n B =
      ∀ x ∈ B, ∀ r R : ℝ, 0 < r → r ≤ R →
        subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r) ≤
          Φ x r R * (R / r) ^ (n x R) := rfl

/-- Passing from `VolumeDoublingUpTo` for arbitrarily large $R_2$ to `VolumeDoublingGlobal`. -/
theorem volumeDoublingGlobal_of_forall_ge {m : X → ℝ} {ρ : X → X → ℝ} {R₀ : ℝ}
    {Φ : X → ℝ → ℝ → ℝ} {n : X → ℝ → ℝ} {B : Set X}
    (h : ∀ R₂ : ℝ, R₀ ≤ R₂ → VolumeDoublingUpTo m ρ R₂ Φ n B) :
    VolumeDoublingGlobal m ρ Φ n B :=
  fun x hx r R hr hrR ↦ h (max R₀ R) (le_max_left _ _) x hx r R hr hrR (le_max_right _ _)

/-- Local regularity property $L(R_1, R_2, \nu, n)$ in $B \subseteq X$. -/
def LocalRegularity (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (ν n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r ∈ Set.Icc R₁ R₂,
    subsetMeasure m (intrinsicBall ρ x r) / m x ≤ ν x r * r ^ (n x r)

lemma localRegularity_def (m : X → ℝ) (ρ : X → X → ℝ) (R₁ R₂ : ℝ)
    (ν n : X → ℝ → ℝ) (B : Set X) :
    LocalRegularity m ρ R₁ R₂ ν n B =
      ∀ x ∈ B, ∀ r ∈ Set.Icc R₁ R₂,
        subsetMeasure m (intrinsicBall ρ x r) / m x ≤ ν x r * r ^ (n x r) := rfl

/-- Unbounded-scale local regularity property $L(R_1, \nu, n)$ in $B \subseteq X$. -/
def LocalRegularityFrom (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (ν n : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ r : ℝ, R₁ ≤ r →
    subsetMeasure m (intrinsicBall ρ x r) / m x ≤ ν x r * r ^ (n x r)

lemma localRegularityFrom_def (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (ν n : X → ℝ → ℝ) (B : Set X) :
    LocalRegularityFrom m ρ R₁ ν n B =
      ∀ x ∈ B, ∀ r : ℝ, R₁ ≤ r →
        subsetMeasure m (intrinsicBall ρ x r) / m x ≤ ν x r * r ^ (n x r) := rfl

/-- Equivalence between `LocalRegularityFrom` from $R_1$ and `LocalRegularity` on all
$[R_1, R_2]$. -/
theorem localRegularityFrom_iff_forall_ge (m : X → ℝ) (ρ : X → X → ℝ) (R₁ : ℝ)
    (ν n : X → ℝ → ℝ) (B : Set X) :
    LocalRegularityFrom m ρ R₁ ν n B ↔ ∀ R₂ : ℝ, R₁ ≤ R₂ → LocalRegularity m ρ R₁ R₂ ν n B :=
  ⟨fun h _ _ x hx r hr ↦ h x hx r hr.1, fun h x hx r hr ↦ h r hr x hx r ⟨hr, le_rfl⟩⟩

/-- On-diagonal heat kernel upper bound $O(r_1, r_2, \Psi)$ in $B \subseteq X$. -/
def OnDiagonalBound (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (r₁ r₂ : ℝ)
    (Ψ : X → ℝ → ℝ) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ t : ℝ, 0 < t → t ∈ Set.Icc (r₁ ^ 2) (r₂ ^ 2) →
    minimalHeatKernel b m t x x ≤
      Ψ x (Real.sqrt t) / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))

lemma onDiagonalBound_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (r₁ r₂ : ℝ)
    (Ψ : X → ℝ → ℝ) (B : Set X) :
    OnDiagonalBound b m ρ r₁ r₂ Ψ B =
      ∀ x ∈ B, ∀ t : ℝ, 0 < t → t ∈ Set.Icc (r₁ ^ 2) (r₂ ^ 2) →
        minimalHeatKernel b m t x x ≤
          Ψ x (Real.sqrt t) / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := rfl

/-- Specialization of `GaussianUpperBound` to the diagonal $x = y$: for $0 \le R_1 \le R_2$,
$G(R_1, R_2, \Psi, n)$ in $B$ implies $O(R_1, R_2, x \mapsto \Psi_{xx})$ in $B$. -/
theorem onDiagonalBound_of_gaussianUpperBound {b : X → X → ℝ} {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {Ψ : X → X → ℝ → ℝ} {n : X → ℝ → ℝ} {B : Set X}
    (hG : GaussianUpperBound b m ρ R₁ R₂ Ψ n B) :
    OnDiagonalBound b m ρ R₁ R₂ (fun x s ↦ Ψ x x s) B := by
  intro x hx t ht htIcc
  have hst : Real.sqrt t ≤ R₂ :=
    (Real.sqrt_le_sqrt htIcc.2).trans_eq (Real.sqrt_sq (hR₁.trans hR₁₂))
  have hspec := hG x hx x hx t ht htIcc.1
  dsimp only at hspec
  simp only [min_eq_left hst, min_eq_left htIcc.2, hρ.self x, zero_mul, zero_div,
    Real.arsinh_zero, zero_pow two_ne_zero, mul_zero, max_eq_left zero_le_one, Real.one_rpow,
    zeta_zero_dist _ ht.le, sub_self, Real.exp_zero, mul_one,
    Real.sqrt_mul_self (subsetMeasure_nonneg hm _), mul_one_div] at hspec
  exact hspec

end CoreProperties

/-! ### Correction Functions and Space-Time Cylinders -/

section CorrectionFunctions

variable {X : Type*}

/-- Scale-decaying exponent
$\theta(S, n, r) = \frac{n + 2}{n} \min\bigl(1, (288 S / r)^{1 / (n + 2)}\bigr)$. -/
noncomputable def theta (S n r : ℝ) : ℝ :=
  ((n + 2) / n) * min 1 ((288 * S / r) ^ (1 / (n + 2)))

lemma theta_def (S n r : ℝ) :
    theta S n r = ((n + 2) / n) * min 1 ((288 * S / r) ^ (1 / (n + 2))) := rfl

/-- Nonnegativity of $\theta(S, n, r)$ for $S \ge 0$, $n > 0$, and $r \ge 0$. -/
theorem theta_nonneg {S n r : ℝ} (hS : 0 ≤ S) (hn : 0 < n) (hr : 0 ≤ r) : 0 ≤ theta S n r :=
  mul_nonneg (div_nonneg (by linarith) hn.le)
    (le_min zero_le_one (Real.rpow_nonneg (div_nonneg (by linarith) hr) _))

/-- Uniform upper bound $\theta(S, n, r) \le (n + 2) / n$ for $n > 0$. -/
theorem theta_le {S n r : ℝ} (hn : 0 < n) : theta S n r ≤ (n + 2) / n :=
  mul_le_of_le_one_right (div_nonneg (by linarith) hn.le) (min_le_left _ _)

/-- Antitonicity of $r \mapsto \theta(S, n, r)$ on $(0, \infty)$ for $S \ge 0$ and $n > 0$. -/
theorem theta_anti_right {S n r₁ r₂ : ℝ} (hS : 0 ≤ S) (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) : theta S n r₂ ≤ theta S n r₁ :=
  mul_le_mul_of_nonneg_left (min_le_min_left 1 (Real.rpow_le_rpow
    (div_nonneg (by linarith) (hr₁.trans_le hr).le)
    (div_le_div_of_nonneg_left (by linarith) hr₁ hr) (div_nonneg zero_le_one (by linarith))))
    (div_nonneg (by linarith) hn.le)

/-- Large-radius vanishing $\theta(S, n, r) \to 0$ as $r \to \infty$ for $n > 0$. -/
theorem tendsto_theta_atTop_zero {S n : ℝ} (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ theta S n r) Filter.atTop (nhds 0) := by
  have hexp : (0 : ℝ) < 1 / (n + 2) := div_pos zero_lt_one (by linarith)
  have hdiv : Filter.Tendsto (fun r : ℝ ↦ 288 * S / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ (288 * S / r) ^ (1 / (n + 2)))
      Filter.atTop (nhds 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / (n + 2)) (Or.inr hexp.le)).tendsto.comp hdiv
    rwa [Real.zero_rpow hexp.ne'] at hc
  have hmin : Filter.Tendsto (fun r : ℝ ↦ min (1 : ℝ) ((288 * S / r) ^ (1 / (n + 2))))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).min hrpow
    rwa [min_eq_right zero_le_one] at hm
  have hmul := hmin.const_mul ((n + 2) / n)
  rwa [mul_zero] at hmul

/-- Effective off-diagonal time scale
$\tau_\rho(S, \tau, d) = \min\bigl(\tau / 2, S^2 / (2\,\mathrm{arsinh}^2(d S / \tau))\bigr)$. -/
noncomputable def tauRho (S τ d : ℝ) : ℝ :=
  if Real.arsinh (d * S / τ) = 0 then τ / 2
  else min (τ / 2) (S ^ 2 / (2 * (Real.arsinh (d * S / τ)) ^ 2))

lemma tauRho_def (S τ d : ℝ) :
    tauRho S τ d = if Real.arsinh (d * S / τ) = 0 then τ / 2
      else min (τ / 2) (S ^ 2 / (2 * (Real.arsinh (d * S / τ)) ^ 2)) := rfl

@[simp, grind =] lemma tauRho_zero_dist (S τ : ℝ) : tauRho S τ 0 = τ / 2 := by simp [tauRho]
@[simp, grind =] lemma tauRho_zero_left (τ d : ℝ) : tauRho 0 τ d = τ / 2 := by simp [tauRho]

/-- Strict positivity of `tauRho S τ d` whenever $S > 0$ and $\tau > 0$. -/
theorem tauRho_pos {S τ d : ℝ} (hS : 0 < S) (hτ : 0 < τ) : 0 < tauRho S τ d := by
  rw [tauRho_def]; split_ifs with h0
  · linarith
  · exact lt_min (by linarith) (div_pos (sq_pos_of_pos hS) (mul_pos two_pos (sq_pos_of_ne_zero h0)))

/-- Upper bound `tauRho S τ d ≤ τ / 2`. -/
theorem tauRho_le_half (S τ d : ℝ) : tauRho S τ d ≤ τ / 2 := by
  rw [tauRho_def]; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Pointwise vertex-degree factor $\nu_{x, n} = \bigl(\max(1, \deg_x / m(x))\bigr)^{n / 2}$. -/
noncomputable def nuTerm (b : X → X → ℝ) (m : X → ℝ) (x : X) (nVal : ℝ) : ℝ :=
  (max 1 (normWeightedDegree b m x)) ^ (nVal / 2)

lemma nuTerm_def (b : X → X → ℝ) (m : X → ℝ) (x : X) (nVal : ℝ) :
    nuTerm b m x nVal = (max 1 (normWeightedDegree b m x)) ^ (nVal / 2) := rfl

/-- Strict positivity of `nuTerm`. -/
theorem nuTerm_pos (b : X → X → ℝ) (m : X → ℝ) (x : X) (nVal : ℝ) : 0 < nuTerm b m x nVal :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _

/-- Lower bound $1 \le \nu_{x, n}$ for $n \ge 0$. -/
theorem one_le_nuTerm {b : X → X → ℝ} {m : X → ℝ} (x : X) {nVal : ℝ} (hn : 0 ≤ nVal) :
    1 ≤ nuTerm b m x nVal := Real.one_le_rpow (le_max_left 1 _) (by linarith)

/-- For the normalizing measure $m = \mathrm{weightedDegree}(b)$, `nuTerm` is identically $1$. -/
@[simp, grind =] theorem nuTerm_weightedDegree (b : X → X → ℝ) (x : X) (nVal : ℝ) :
    nuTerm b (weightedDegree b) x nVal = 1 := by
  rw [nuTerm_def, normWeightedDegree_apply]
  have hle : weightedDegree b x / weightedDegree b x ≤ 1 := by
    by_cases h0 : weightedDegree b x = 0 <;> simp [h0]
  rw [max_eq_left hle, Real.one_rpow]

/-- Large-scale volume-doubling error factor
$\Phi_x^{n(R)}(r) = \nu_{x, n_x(R)}^{\theta(S, n_x(R), r)}$. -/
noncomputable def phiLarge (b : X → X → ℝ) (m : X → ℝ) (S : ℝ) (n : X → ℝ → ℝ)
    (x : X) (r R : ℝ) : ℝ :=
  (nuTerm b m x (n x R)) ^ (theta S (n x R) r)

lemma phiLarge_def (b : X → X → ℝ) (m : X → ℝ) (S : ℝ) (n : X → ℝ → ℝ) (x : X) (r R : ℝ) :
    phiLarge b m S n x r R = (nuTerm b m x (n x R)) ^ (theta S (n x R) r) := rfl

/-- Strict positivity of `phiLarge`. -/
theorem phiLarge_pos (b : X → X → ℝ) (m : X → ℝ) (S : ℝ) (n : X → ℝ → ℝ) (x : X) (r R : ℝ) :
    0 < phiLarge b m S n x r R := Real.rpow_pos_of_pos (nuTerm_pos b m x (n x R)) _

/-- Lower bound $1 \le \mathrm{phiLarge}$ when $S \ge 0$, $n_x(R) > 0$, and $r \ge 0$. -/
theorem one_le_phiLarge {b : X → X → ℝ} {m : X → ℝ} {S : ℝ} (hS : 0 ≤ S) {n : X → ℝ → ℝ}
    {x : X} {r R : ℝ} (hn : 0 < n x R) (hr : 0 ≤ r) : 1 ≤ phiLarge b m S n x r R :=
  Real.one_le_rpow (one_le_nuTerm x hn.le) (theta_nonneg hS hn hr)

/-- For the normalizing measure $m = \mathrm{weightedDegree}(b)$, `phiLarge` is identically $1$. -/
@[simp, grind =] theorem phiLarge_weightedDegree (b : X → X → ℝ) (S : ℝ) (n : X → ℝ → ℝ)
    (x : X) (r R : ℝ) : phiLarge b (weightedDegree b) S n x r R = 1 := by simp [phiLarge_def]

/-- Full-scale volume-doubling error factor extending `phiLarge` across $r < R_1$. -/
noncomputable def phiFull (b : X → X → ℝ) (m : X → ℝ) (S R₁ : ℝ) (n : X → ℝ → ℝ)
    (x : X) (r R : ℝ) : ℝ :=
  if r < R₁ then
    (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) * R₁ ^ (n x R₁) * nuTerm b m x (n x R₁)
  else phiLarge b m S n x r R

lemma phiFull_def (b : X → X → ℝ) (m : X → ℝ) (S R₁ : ℝ) (n : X → ℝ → ℝ)
    (x : X) (r R : ℝ) :
    phiFull b m S R₁ n x r R =
      if r < R₁ then
        (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) * R₁ ^ (n x R₁) * nuTerm b m x (n x R₁)
      else phiLarge b m S n x r R := rfl

lemma phiFull_of_lt {b : X → X → ℝ} {m : X → ℝ} {S R₁ : ℝ} {n : X → ℝ → ℝ}
    {x : X} {r R : ℝ} (hr : r < R₁) :
    phiFull b m S R₁ n x r R =
      (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) * R₁ ^ (n x R₁) * nuTerm b m x (n x R₁) := by
  simp [phiFull_def, hr]

lemma phiFull_of_ge {b : X → X → ℝ} {m : X → ℝ} {S R₁ : ℝ} {n : X → ℝ → ℝ}
    {x : X} {r R : ℝ} (hr : R₁ ≤ r) :
    phiFull b m S R₁ n x r R = phiLarge b m S n x r R := by
  simp [phiFull_def, not_lt.mpr hr]

/-- Gaussian heat-kernel prefactor
$\Psi_{xy}(s) = \sqrt{\Phi_x^{n(s)}(\sqrt{\tau_\rho}) \, \Phi_y^{n(s)}(\sqrt{\tau_\rho})}$. -/
noncomputable def psiTerm (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (S : ℝ)
    (n : X → ℝ → ℝ) (x y : X) (s : ℝ) : ℝ :=
  Real.sqrt
    (phiLarge b m S n x (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s *
      phiLarge b m S n y (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s)

lemma psiTerm_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (S : ℝ)
    (n : X → ℝ → ℝ) (x y : X) (s : ℝ) :
    psiTerm b m ρ S n x y s =
      Real.sqrt
        (phiLarge b m S n x (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s *
          phiLarge b m S n y (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s) := rfl

/-- Strict positivity of `psiTerm`. -/
theorem psiTerm_pos (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) (S : ℝ)
    (n : X → ℝ → ℝ) (x y : X) (s : ℝ) : 0 < psiTerm b m ρ S n x y s :=
  Real.sqrt_pos.mpr (mul_pos (phiLarge_pos _ _ _ _ _ _ _) (phiLarge_pos _ _ _ _ _ _ _))

/-- Lower bound $1 \le \Psi_{xy}(s)$ when $S \ge 0$, $n_x(s) > 0$, and $n_y(s) > 0$. -/
theorem one_le_psiTerm {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ} {S : ℝ} (hS : 0 ≤ S)
    {n : X → ℝ → ℝ} {x y : X} {s : ℝ} (hnx : 0 < n x s) (hny : 0 < n y s) :
    1 ≤ psiTerm b m ρ S n x y s := by
  rw [psiTerm_def, Real.le_sqrt zero_le_one (mul_nonneg (phiLarge_pos _ _ _ _ _ _ _).le
    (phiLarge_pos _ _ _ _ _ _ _).le), one_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_phiLarge hS hnx (Real.sqrt_nonneg _))
    (one_le_phiLarge hS hny (Real.sqrt_nonneg _))

/-- For the normalizing measure $m = \mathrm{weightedDegree}(b)$, `psiTerm` is identically $1$. -/
@[simp, grind =] theorem psiTerm_weightedDegree (b : X → X → ℝ) (ρ : X → X → ℝ) (S : ℝ)
    (n : X → ℝ → ℝ) (x y : X) (s : ℝ) :
    psiTerm b (weightedDegree b) ρ S n x y s = 1 := by simp [psiTerm_def]

/-- Space-time cylinder $Q_x(s, t) = B_x(t) \times [s, t] \subseteq X \times \mathbb{R}$. -/
def spaceTimeCyl (ρ : X → X → ℝ) (x : X) (s t : ℝ) : Set (X × ℝ) :=
  intrinsicBall ρ x t ×ˢ Set.Icc s t

lemma spaceTimeCyl_def (ρ : X → X → ℝ) (x : X) (s t : ℝ) :
    spaceTimeCyl ρ x s t = intrinsicBall ρ x t ×ˢ Set.Icc s t := rfl

@[simp, grind =] lemma mem_spaceTimeCyl {ρ : X → X → ℝ} {x : X} {s t : ℝ} {p : X × ℝ} :
    p ∈ spaceTimeCyl ρ x s t ↔ ρ x p.1 ≤ t ∧ p.2 ∈ Set.Icc s t := Iff.rfl

/-- Supremum seminorm $\|f\|_W = \sup \{|f(z)| \mid z \in W\}$ of $f : \alpha \to \mathbb{R}$. -/
noncomputable def setSup {α : Type*} (f : α → ℝ) (W : Set α) : ℝ := sSup ((fun z ↦ |f z|) '' W)

lemma setSup_def {α : Type*} (f : α → ℝ) (W : Set α) :
    setSup f W = sSup ((fun z ↦ |f z|) '' W) := rfl

/-- Nonnegativity of `setSup f W` for all $f$ and $W$. -/
theorem setSup_nonneg {α : Type*} (f : α → ℝ) (W : Set α) : 0 ≤ setSup f W := by
  rw [setSup_def]
  rcases W.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  · by_cases hbdd : BddAbove ((fun z ↦ |f z|) '' W)
    · exact (abs_nonneg (f z)).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound $|f(z)| \le \mathrm{setSup}\, f\, W$ under `BddAbove`. -/
theorem abs_le_setSup {α : Type*} {f : α → ℝ} {W : Set α}
    (hbdd : BddAbove ((fun z ↦ |f z|) '' W)) {z : α} (hz : z ∈ W) : |f z| ≤ setSup f W :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Pointwise bound $|f(z)| \le \mathrm{setSup}\, f\, W$ on any finite subset $W$. -/
theorem abs_le_setSup_of_finite {α : Type*} {f : α → ℝ} {W : Set α} (hW : W.Finite)
    {z : α} (hz : z ∈ W) : |f z| ≤ setSup f W :=
  abs_le_setSup (hW.image _).bddAbove hz

end CorrectionFunctions

/-! ### Combinatorial Interior, Heat Subsolutions/Solutions, and Discrete Carré du Champ -/

section HeatSubsolutionsAndGamma

variable {X : Type*}

/-- Combinatorial interior $B^\circ = \{x \in B \mid \forall y \notin B,\, b(x, y) = 0\}$. -/
def combInterior (b : X → X → ℝ) (B : Set X) : Set X := {x ∈ B | ∀ y, y ∉ B → b x y = 0}

lemma combInterior_def (b : X → X → ℝ) (B : Set X) :
    combInterior b B = {x ∈ B | ∀ y, y ∉ B → b x y = 0} := rfl

@[simp, grind =] lemma mem_combInterior {b : X → X → ℝ} {B : Set X} {x : X} :
    x ∈ combInterior b B ↔ x ∈ B ∧ ∀ y, y ∉ B → b x y = 0 := Iff.rfl

/-- Inclusion $B^\circ \subseteq B$. -/
theorem combInterior_subset (b : X → X → ℝ) (B : Set X) : combInterior b B ⊆ B := fun _ hx ↦ hx.1

/-- If the $(R + S)$-neighborhood of a nonempty set $A$ lies in $B$, then its $R$-neighborhood
lies in the combinatorial interior $B^\circ$. -/
theorem intrinsicNeighborhood_subset_combInterior {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {A B : Set X} (hA : A.Nonempty) {R : ℝ}
    (hsub : intrinsicNeighborhood ρ A (R + jumpSize b ρ) ⊆ B) :
    intrinsicNeighborhood ρ A R ⊆ combInterior b B := by
  intro x hx
  have hS : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
  refine ⟨hsub (by rw [mem_intrinsicNeighborhood] at hx ⊢; linarith), fun y hyB ↦ ?_⟩
  rcases eq_or_lt_of_le (hG.hb.nonneg x y) with hb0 | hbpos
  · exact hb0.symm
  · exfalso
    have hxy : ρ x y ≤ jumpSize b ρ := le_jumpSize_of_pos_weight hG.hjump hbpos
    have hlip := abs_infDistToSet_sub_le hG.isPseudometric hA y x
    have hyN : y ∈ intrinsicNeighborhood ρ A (R + jumpSize b ρ) := by
      rw [mem_intrinsicNeighborhood] at hx ⊢
      linarith [(abs_le.mp hlip).2, hG.isPseudometric.symm y x]
    exact hyB (hsub hyN)

/-- Heat subsolution on $[T_1, T_2] \times B$: $t \mapsto u(t, x)$ is continuous on $[T_1, T_2]$
for all $x \in X$, and for each $x \in B$ its derivative on $(T_1, T_2)$ extends continuously to
$u' : [T_1, T_2] \to \mathbb{R}$ satisfying $u'(t) + (\Delta_{b, m} u_t)(x) \le 0$. -/
def IsHeatSubsolutionOn (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Set X)
    (u : ℝ → X → ℝ) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
    ∀ x ∈ B, ∃ u' : ℝ → ℝ,
      ContinuousOn u' (Set.Icc T₁ T₂) ∧
        (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ u s x) (u' t) t) ∧
        ∀ t ∈ Set.Icc T₁ T₂, u' t + weightedFormalLaplacian b m (u t) x ≤ 0

lemma isHeatSubsolutionOn_def (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Set X)
    (u : ℝ → X → ℝ) :
    IsHeatSubsolutionOn b m T₁ T₂ B u =
      ((∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
        ∀ x ∈ B, ∃ u' : ℝ → ℝ, ContinuousOn u' (Set.Icc T₁ T₂) ∧
          (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ u s x) (u' t) t) ∧
          ∀ t ∈ Set.Icc T₁ T₂, u' t + weightedFormalLaplacian b m (u t) x ≤ 0) := rfl

/-- Heat solution on $[T_1, T_2] \times B$: equality counterpart of `IsHeatSubsolutionOn`. -/
def IsHeatSolutionOn (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Set X)
    (u : ℝ → X → ℝ) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
    ∀ x ∈ B, ∃ u' : ℝ → ℝ,
      ContinuousOn u' (Set.Icc T₁ T₂) ∧
        (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ u s x) (u' t) t) ∧
        ∀ t ∈ Set.Icc T₁ T₂, u' t + weightedFormalLaplacian b m (u t) x = 0

lemma isHeatSolutionOn_def (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Set X)
    (u : ℝ → X → ℝ) :
    IsHeatSolutionOn b m T₁ T₂ B u =
      ((∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
        ∀ x ∈ B, ∃ u' : ℝ → ℝ, ContinuousOn u' (Set.Icc T₁ T₂) ∧
          (∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt (fun s ↦ u s x) (u' t) t) ∧
          ∀ t ∈ Set.Icc T₁ T₂, u' t + weightedFormalLaplacian b m (u t) x = 0) := rfl

/-- Every heat solution on $[T_1, T_2] \times B$ is a heat subsolution on $[T_1, T_2] \times B$. -/
theorem IsHeatSolutionOn.isHeatSubsolutionOn {b : X → X → ℝ} {m : X → ℝ} {T₁ T₂ : ℝ}
    {B : Set X} {u : ℝ → X → ℝ} (hu : IsHeatSolutionOn b m T₁ T₂ B u) :
    IsHeatSubsolutionOn b m T₁ T₂ B u :=
  ⟨hu.1, fun x hx ↦ let ⟨u', hc, hd, heq⟩ := hu.2 x hx; ⟨u', hc, hd, fun t ht ↦ (heq t ht).le⟩⟩

/-- Restriction of a heat subsolution to $[S_1, S_2] \subseteq [T_1, T_2]$ and $B' \subseteq B$. -/
theorem IsHeatSubsolutionOn.mono {b : X → X → ℝ} {m : X → ℝ} {T₁ T₂ S₁ S₂ : ℝ}
    {B B' : Set X} {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m T₁ T₂ B u)
    (h1 : T₁ ≤ S₁) (h2 : S₂ ≤ T₂) (hB : B' ⊆ B) :
    IsHeatSubsolutionOn b m S₁ S₂ B' u := by
  have hIcc := Set.Icc_subset_Icc h1 h2
  refine ⟨fun x ↦ (hu.1 x).mono hIcc, fun x hx ↦ ?_⟩
  obtain ⟨u', hc, hd, hsub⟩ := hu.2 x (hB hx)
  exact ⟨u', hc.mono hIcc, fun t ht ↦ hd t (Set.Ioo_subset_Ioo h1 h2 ht),
    fun t ht ↦ hsub t (hIcc ht)⟩

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : ContinuousOn f (Set.Icc T₁ T₂)) (hf' : ContinuousOn f' (Set.Icc T₁ T₂))
    (hd : ∀ t ∈ Set.Ioo T₁ T₂, HasDerivAt f (f' t) t) {t : ℝ} (ht : t ∈ Set.Icc T₁ T₂) :
    HasDerivWithinAt f (f' t) (Set.Icc T₁ T₂) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf' t ht) ε hε
  refine ⟨δ, hδ, fun y ⟨hyIcc, hyt⟩ hdist ↦ ?_⟩
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hyt) with hlt | hgt
  · have hsubIcc : Set.Icc y t ⊆ Set.Icc T₁ T₂ := Set.Icc_subset_Icc hyIcc.1 ht.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hf.mono hsubIcc)
      (fun s hs ↦ hd s ⟨lt_of_le_of_lt hyIcc.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
    have hslope' : slope f t y = f' c := by
      rw [slope_def_field, hslope]
      field_simp [(sub_ne_zero.mpr hlt.ne'), (sub_ne_zero.mpr hlt.ne)]; ring
    rw [hslope']
    refine hclose (hsubIcc ⟨hc.1.le, hc.2.le⟩) ?_
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_of_neg (by linarith)] at hdist
    rw [abs_of_neg (by linarith [hc.2])]
    linarith [hc.1]
  · have hsubIcc : Set.Icc t y ⊆ Set.Icc T₁ T₂ := Set.Icc_subset_Icc ht.1 hyIcc.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt (hf.mono hsubIcc)
      (fun s hs ↦ hd s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hyIcc.2⟩)
    rw [show slope f t y = f' c by rw [slope_def_field, hslope]]
    refine hclose (hsubIcc ⟨hc.1.le, hc.2.le⟩) ?_
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_of_pos (by linarith)] at hdist
    rw [abs_of_pos (by linarith [hc.1])]
    linarith [hc.2]

/-- Endpoint-inclusive `HasDerivWithinAt` extraction on $[T_1, T_2]$ for a heat subsolution. -/
theorem IsHeatSubsolutionOn.hasDerivWithinAt_Icc {b : X → X → ℝ} {m : X → ℝ} {T₁ T₂ : ℝ}
    {B : Set X} {u : ℝ → X → ℝ} (hu : IsHeatSubsolutionOn b m T₁ T₂ B u)
    {x : X} (hx : x ∈ B) :
    ∃ u' : ℝ → ℝ, ContinuousOn u' (Set.Icc T₁ T₂) ∧
      (∀ t ∈ Set.Icc T₁ T₂, HasDerivWithinAt (fun s ↦ u s x) (u' t) (Set.Icc T₁ T₂) t) ∧
      ∀ t ∈ Set.Icc T₁ T₂, u' t + weightedFormalLaplacian b m (u t) x ≤ 0 := by
  obtain ⟨u', hc, hd, hsub⟩ := hu.2 x hx
  exact ⟨u', hc, fun t ht ↦ hasDerivWithinAt_Icc_of_hasDerivAt_Ioo (hu.1 x) hc hd ht, hsub⟩

/-- For $f \in \ell^2(X, m)$ and $T_1 \ge 0$, `minimalHeatApply b m t f x` solves the heat equation
on $[T_1, T_2] \times B$. -/
theorem isHeatSolutionOn_minimalHeatApply {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (T₂ : ℝ) (B : Set X)
    {f : X → ℝ} (hf : Summable (fun y ↦ m y * (f y) ^ 2)) :
    IsHeatSolutionOn b m T₁ T₂ B (fun t x ↦ minimalHeatApply b m t f x) := by
  have hcont : ∀ z : X, ContinuousOn (fun t ↦ minimalHeatApply b m t f z) (Set.Icc T₁ T₂) :=
    fun z ↦ (continuousOn_minimalHeatApply hG.hb hG.hfin hG.hm hf z).mono fun _ ht ↦ hT₁.trans ht.1
  refine ⟨hcont, fun x _ ↦ ⟨fun t ↦ -weightedFormalLaplacian b m (minimalHeatApply b m t f) x,
    ?_, fun t ht ↦ hasDerivAt_minimalHeatApply hG.hb hG.hfin hG.hm hf x (lt_of_le_of_lt hT₁ ht.1),
    fun _ _ ↦ neg_add_cancel _⟩⟩
  have heq : (fun t ↦ -weightedFormalLaplacian b m (minimalHeatApply b m t f) x) =
      fun t ↦ -((m x)⁻¹ * ∑ y ∈ (hG.hfin x).toFinset, b x y *
        (minimalHeatApply b m t f x - minimalHeatApply b m t f y)) :=
    funext fun _ ↦ by rw [weightedFormalLaplacian_eq_sum_toFinset hG.hfin]
  rw [heq]
  exact (continuousOn_const.mul (continuousOn_sum_finset _ fun y _ ↦
    continuousOn_const.mul ((hcont x).sub (hcont y)))).neg

/-- For $f \in \ell^2(X, m)$ and $T_1 \ge 0$, `minimalHeatApply b m t f x` is a heat subsolution on
$[T_1, T_2] \times B$ for every $B \subseteq X$. -/
theorem isHeatSubsolutionOn_minimalHeatApply {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (T₂ : ℝ) (B : Set X)
    {f : X → ℝ} (hf : Summable (fun y ↦ m y * (f y) ^ 2)) :
    IsHeatSubsolutionOn b m T₁ T₂ B (fun t x ↦ minimalHeatApply b m t f x) :=
  (isHeatSolutionOn_minimalHeatApply hG hT₁ T₂ B hf).isHeatSubsolutionOn

/-- Finite-subset Dirichlet heat solution on $[T_1, T_2] \times B$. -/
def IsDirichletHeatSolutionOn (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Finset X)
    (u : ℝ → X → ℝ) : Prop :=
  (∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
    (∀ t ∈ Set.Icc T₁ T₂, ∀ x : X, x ∉ B → u t x = 0) ∧
    ∀ x ∈ B, ∀ t ∈ Set.Ioo T₁ T₂,
      HasDerivAt (fun s ↦ u s x) (-weightedFormalLaplacian b m (u t) x) t

lemma isDirichletHeatSolutionOn_def (b : X → X → ℝ) (m : X → ℝ) (T₁ T₂ : ℝ) (B : Finset X)
    (u : ℝ → X → ℝ) :
    IsDirichletHeatSolutionOn b m T₁ T₂ B u =
      ((∀ x : X, ContinuousOn (fun t ↦ u t x) (Set.Icc T₁ T₂)) ∧
        (∀ t ∈ Set.Icc T₁ T₂, ∀ x : X, x ∉ B → u t x = 0) ∧
        ∀ x ∈ B, ∀ t ∈ Set.Ioo T₁ T₂,
          HasDerivAt (fun s ↦ u s x) (-weightedFormalLaplacian b m (u t) x) t) := rfl

/-- Endpoint-inclusive `HasDerivWithinAt` extraction on $[T_1, T_2]$ for a finite-domain Dirichlet
heat solution. -/
theorem IsDirichletHeatSolutionOn.hasDerivWithinAt_Icc {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} {T₁ T₂ : ℝ} {B : Finset X} {u : ℝ → X → ℝ}
    (hu : IsDirichletHeatSolutionOn b m T₁ T₂ B u) {x : X} (hx : x ∈ B)
    {t : ℝ} (ht : t ∈ Set.Icc T₁ T₂) :
    HasDerivWithinAt (fun s ↦ u s x) (-weightedFormalLaplacian b m (u t) x)
      (Set.Icc T₁ T₂) t := by
  have heq : Set.EqOn (fun s ↦ -weightedFormalLaplacian b m (u s) x)
      (fun s ↦ -((m x)⁻¹ * (weightedDegree b x * u s x - ∑ y ∈ B, b x y * u s y)))
      (Set.Icc T₁ T₂) := fun s hs ↦ by
    have hdom : InFormalDomain b (u s) := fun _ ↦
      summable_of_ne_finset_zero (s := B) fun y hy ↦ by rw [hu.2.1 s hs y hy, abs_zero, mul_zero]
    have htsum : (∑' y, b x y * u s y) = ∑ y ∈ B, b x y * u s y :=
      tsum_eq_sum fun y hy ↦ by rw [hu.2.1 s hs y hy, mul_zero]
    simp only [weightedFormalLaplacian_apply, formalLaplacian_eq_deg_mul_sub hb hdom x, htsum]
  have hcont_lap : ContinuousOn (fun s ↦ -weightedFormalLaplacian b m (u s) x)
      (Set.Icc T₁ T₂) :=
    ContinuousOn.congr (continuousOn_const.mul ((continuousOn_const.mul (hu.1 x)).sub
      (continuousOn_sum_finset B fun y _ ↦ continuousOn_const.mul (hu.1 y)))).neg heq
  exact hasDerivWithinAt_Icc_of_hasDerivAt_Ioo (hu.1 x) hcont_lap (hu.2.2 x hx) ht

/-- For every finite subset $B \subseteq X$, time interval $[T_1, T_2]$, and initial profile $f$,
`dirichletHeatApply b m B t f x` solves the Dirichlet heat problem on $[T_1, T_2] \times B$. -/
theorem isDirichletHeatSolutionOn_dirichletHeatApply {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) (T₁ T₂ : ℝ) (B : Finset X) (f : X → ℝ) :
    IsDirichletHeatSolutionOn b m T₁ T₂ B (fun t x ↦ dirichletHeatApply b m B t f x) := by
  refine ⟨fun x ↦ ?_, fun t _ x hx ↦ dirichletHeatApply_of_notMem b m t f hx, fun x hx t _ ↦ ?_⟩
  · by_cases hx : x ∈ B
    · exact (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_dirichletHeatApply hb hm f hx t).continuousAt).continuousOn
    · rw [show (fun t ↦ dirichletHeatApply b m B t f x) = fun _ ↦ 0 from
        funext fun t ↦ dirichletHeatApply_of_notMem b m t f hx]
      exact continuousOn_const
  · simpa only [weightedFormalLaplacian_apply] using hasDerivAt_dirichletHeatApply hb hm f hx t

/-- Discrete symmetric absolute carré du champ
$\mathrm{d}\Gamma(\varphi, \psi)(x) = \sum_{y \in X} \frac{b(x, y)}{m(x)}
|(\varphi(x) - \varphi(y))(\psi(x) - \psi(y))|$. -/
noncomputable def dGamma (b : X → X → ℝ) (m : X → ℝ) (φ ψ : X → ℝ) (x : X) : ℝ :=
  ∑' y, (b x y / m x) * |(φ x - φ y) * (ψ x - ψ y)|

lemma dGamma_def (b : X → X → ℝ) (m : X → ℝ) (φ ψ : X → ℝ) (x : X) :
    dGamma b m φ ψ x = ∑' y, (b x y / m x) * |(φ x - φ y) * (ψ x - ψ y)| := rfl

/-- Symmetry of `dGamma` in its two function arguments. -/
theorem dGamma_symm (b : X → X → ℝ) (m : X → ℝ) (φ ψ : X → ℝ) (x : X) :
    dGamma b m φ ψ x = dGamma b m ψ φ x :=
  tsum_congr fun y ↦ by rw [mul_comm (φ x - φ y) (ψ x - ψ y)]

/-- Nonnegativity of `dGamma` for a graph weight $b$ and nonnegative vertex measure $m \ge 0$. -/
theorem dGamma_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) (φ ψ : X → ℝ) (x : X) : 0 ≤ dGamma b m φ ψ x :=
  tsum_nonneg fun y ↦ mul_nonneg (div_nonneg (hb.nonneg x y) (hm x)) (abs_nonneg _)

/-- On a locally finite weighted graph, `dGamma` reduces to a finite neighbor sum. -/
theorem dGamma_eq_sum_toFinset {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b) (m : X → ℝ)
    (φ ψ : X → ℝ) (x : X) :
    dGamma b m φ ψ x =
      ∑ y ∈ (hfin x).toFinset, (b x y / m x) * |(φ x - φ y) * (ψ x - ψ y)| := by
  rw [dGamma_def, tsum_eq_sum (s := (hfin x).toFinset)]
  intro y hy
  have hb0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [hb0, zero_div, zero_mul]

@[simp] lemma dGamma_const_left (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (ψ : X → ℝ) (x : X) :
    dGamma b m (fun _ ↦ c) ψ x = 0 := by simp [dGamma_def]

@[simp] lemma dGamma_const_right (b : X → X → ℝ) (m : X → ℝ) (φ : X → ℝ) (c : ℝ) (x : X) :
    dGamma b m φ (fun _ ↦ c) x = 0 := by simp [dGamma_def]

end HeatSubsolutionsAndGamma

end Papers.arxiv_2410_11715
