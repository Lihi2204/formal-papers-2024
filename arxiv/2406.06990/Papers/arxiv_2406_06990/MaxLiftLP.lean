module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v1),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe
public import Papers.arxiv_2406_06990.ChannelBijection

import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Max-Lift Polytope $\Pi_\varepsilon$, Pool Linear Program, and Mechanism Synthesis

Formalizes Steps 1–3 of the $\alpha = \infty$ privacy-utility tradeoff optimization in Section 2
(Equations (14)–(19), lines 257–302) of Zarrabian and Sadeghi (*Privacy-Utility Tradeoff Based on
$\alpha$-lift*, `arXiv:2406.06990v1`):

1. **Max-lift polytope $\Pi_\varepsilon$ (`V2.tex`, Equation (14), lines 272–280)**: matrix
   half-space presentation `maxLiftPolytope_eq_halfspacePolyhedron`, compactness, convexity,
   nonemptiness for $\varepsilon \ge 0$, `Convex.IsCompactPolyhedron`, `Convex.IsPolytope`, and
   finiteness of extreme points.
2. **Pool LP, Dantzig–Wolfe optimality, and Steps 1–3 (`V2.tex`, Equations (15)–(19))**:
   `PoolLPFeasible`, `poolLPObj`, `PoolLPOptimal`, reduction to
   `LinearProgramming.IsDWMasterOptimal` giving attainment from convex-hull membership,
   mechanism reconstruction `mechanismOfPoolLP`, and global $(\varepsilon, \infty)$-privacy
   optimality (`exists_maxLift_put_optimal`).

## Main declarations

- `Papers.arxiv_2406_06990.maxLiftPolytope`, `isCompactPolyhedron_maxLiftPolytope`,
  `isPolytope_maxLiftPolytope`, `convexHull_extremePoints_maxLiftPolytope`: $\Pi_\varepsilon$
  polytope and Minkowski–Weyl vertex representation.
- `Papers.arxiv_2406_06990.PoolLPFeasible`, `poolLPObj`, `PoolLPOptimal`,
  `exists_poolLPOptimal_of_mem_convexHull`, `mechanismOfPoolLP`,
  `channelMutualInfoNat_le_of_poolLP_optimal`, `exists_maxLift_put_optimal`: Pool LP optimality,
  Steps 1–3 synthesis, and global $\alpha = \infty$ tradeoff optimality.

## Source correspondence

- `V2.tex`, lines 270–280: `maxLiftPolytope`,
  `maxLiftPolytope_eq_halfspacePolyhedron`, `isCompactPolyhedron_maxLiftPolytope`,
  `isPolytope_maxLiftPolytope`, `extremePoints_maxLiftPolytope_finite`,
  `convexHull_extremePoints_maxLiftPolytope`.
- `V2.tex`, lines 282–292: `PoolLPFeasible`,
  `poolLPObj`, `PoolLPOptimal`, `exists_poolLPOptimal_of_feasible`,
  `exists_poolLPOptimal_of_mem_convexHull`.
- `V2.tex`, lines 294–301 (`\label{step:3}`, `\label{eq:output Y}`–`\label{eq:output Pxgy}`):
  `outputPMFOfPoolLP`, `backwardOfPoolLP`, `mechanismOfPoolLP`,
  `isAlphaLiftPrivate_mechanismOfPoolLP`, `channelMutualInfoNat_mechanismOfPoolLP`,
  `exists_maxLift_put_optimal`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory LinearProgramming MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Max-lift polytope $\Pi_\varepsilon$ -/

section MaxLiftPolytope

variable {S X : Type*}

/-- Max-lift feasible posterior polytope $\Pi_\varepsilon$ (`V2.tex`, Equation (14), lines
272–280): probability distributions $\mathbf{V} \in \mathbb{R}^{\mathcal{X}}$ satisfying
$P_{S|X}\mathbf{V} \preceq e^\varepsilon P_S$. -/
def maxLiftPolytope [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (ε : ℝ) : Set (X → ℝ) :=
  {V : X → ℝ | IsProbDist V ∧
    ∀ s : S, ∑ x : X, V x * (condSGivenX P_SX hX x s).toReal ≤
      Real.exp ε * (marginalS P_SX s).toReal}

/-- Definitional unfolding of `maxLiftPolytope`. -/
lemma maxLiftPolytope_def [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (ε : ℝ) :
    maxLiftPolytope P_SX hX ε =
      {V : X → ℝ | IsProbDist V ∧
        ∀ s : S, ∑ x : X, V x * (condSGivenX P_SX hX x s).toReal ≤
          Real.exp ε * (marginalS P_SX s).toReal} := rfl

/-- Membership characterization for `maxLiftPolytope`. -/
@[simp, grind =]
lemma mem_maxLiftPolytope_iff [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {ε : ℝ} {V : X → ℝ} :
    V ∈ maxLiftPolytope P_SX hX ε ↔ IsProbDist V ∧
      ∀ s : S, ∑ x : X, V x * (condSGivenX P_SX hX x s).toReal ≤
        Real.exp ε * (marginalS P_SX s).toReal := Iff.rfl

/-- Characterization of `maxLiftPolytope` as
`{V | IsProbDist V ∧ alphaLiftOfVec ... ⊤ V ≤ e^ε}`. -/
theorem mem_maxLiftPolytope_iff_alphaLiftOfVec [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) (V : X → ℝ) :
    V ∈ maxLiftPolytope P_SX hX ε ↔ IsProbDist V ∧ alphaLiftOfVec P_SX hX ⊤ V ≤ Real.exp ε := by
  let _ := Fintype.ofFinite S
  refine ⟨fun ⟨hV, hrow⟩ ↦ ⟨hV, ?_⟩, fun ⟨hV, hα⟩ ↦ ⟨hV, ?_⟩⟩
  · rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX ENNReal.zero_lt_top hV,
      alphaLift_top_le_iff (support_channelOutputPMF_condSGivenX_subset P_SX hX hV.toPMF)]
    intro s
    rw [toReal_channelOutputPMF_apply]
    simp_rw [hV.toReal_toPMF_apply]
    exact hrow s
  · rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX ENNReal.zero_lt_top hV,
      alphaLift_top_le_iff (support_channelOutputPMF_condSGivenX_subset P_SX hX hV.toPMF)] at hα
    intro s
    have hs := hα s
    rw [toReal_channelOutputPMF_apply] at hs
    simp_rw [hV.toReal_toPMF_apply] at hs
    exact hs

/-- Explicit matrix half-space presentation `A.halfspacePolyhedron b` of `maxLiftPolytope`
(`V2.tex`, Equation (14)). -/
theorem maxLiftPolytope_eq_halfspacePolyhedron [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) :
    ∃ (A : Matrix (Unit ⊕ Unit ⊕ X ⊕ S) X ℝ) (b : Unit ⊕ Unit ⊕ X ⊕ S → ℝ),
      maxLiftPolytope P_SX hX ε = A.halfspacePolyhedron b := by
  classical
  let A : Matrix (Unit ⊕ Unit ⊕ X ⊕ S) X ℝ := Matrix.of fun r x ↦
    match r with
    | .inl () => 1
    | .inr (.inl ()) => -1
    | .inr (.inr (.inl x₀)) => if x = x₀ then -1 else 0
    | .inr (.inr (.inr s)) => (condSGivenX P_SX hX x s).toReal
  let b : Unit ⊕ Unit ⊕ X ⊕ S → ℝ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1)
      (Sum.elim (fun _ ↦ 0) (fun s ↦ Real.exp ε * (marginalS P_SX s).toReal)))
  refine ⟨A, b, ?_⟩
  ext V
  rw [mem_maxLiftPolytope_iff, isProbDist_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [Sum.forall, Matrix.mulVec, dotProduct, Matrix.of_apply, A, b, Sum.elim_inl,
    Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, neg_le_neg_iff, neg_nonpos]
  constructor
  · rintro ⟨⟨hnn, hsum⟩, hrow⟩
    refine ⟨fun _ ↦ hsum.le, ⟨fun _ ↦ hsum.ge, hnn, fun s ↦ ?_⟩⟩
    simpa only [mul_comm] using hrow s
  · rintro ⟨hle, ⟨hge, hnn, hrow⟩⟩
    refine ⟨⟨hnn, le_antisymm (hle ()) (hge ())⟩, fun s ↦ ?_⟩
    simpa only [mul_comm] using hrow s

/-- `maxLiftPolytope P_SX hX ε` is convex. -/
theorem convex_maxLiftPolytope [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) :
    Convex ℝ (maxLiftPolytope P_SX hX ε) := by
  obtain ⟨A, b, hEq⟩ := maxLiftPolytope_eq_halfspacePolyhedron P_SX hX ε
  rw [hEq]
  exact A.convex_halfspacePolyhedron b

/-- `maxLiftPolytope P_SX hX ε` is closed. -/
theorem isClosed_maxLiftPolytope [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) :
    IsClosed (maxLiftPolytope P_SX hX ε) := by
  obtain ⟨A, b, hEq⟩ := maxLiftPolytope_eq_halfspacePolyhedron P_SX hX ε
  rw [hEq]
  exact A.isClosed_halfspacePolyhedron b

/-- `maxLiftPolytope P_SX hX ε` is compact as a closed subset of the simplex. -/
theorem isCompact_maxLiftPolytope [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) :
    IsCompact (maxLiftPolytope P_SX hX ε) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.of_isClosed_subset
    (isClosed_maxLiftPolytope P_SX hX ε) fun _ hV ↦ hV.1

/-- When `ε ≥ 0`, the marginal distribution $P_X$ belongs to `maxLiftPolytope P_SX hX ε`. -/
theorem marginalX_mem_maxLiftPolytope [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (marginalX P_SX).toProbDist ∈ maxLiftPolytope P_SX hX ε := by
  refine ⟨(marginalX P_SX).isProbDist_toProbDist, fun s ↦ ?_⟩
  have hsum : ∑ x : X, (marginalX P_SX).toProbDist x * (condSGivenX P_SX hX x s).toReal =
      (marginalS P_SX s).toReal := by
    simp_rw [PMF.toProbDist_apply]
    rw [← toReal_channelOutputPMF_apply (marginalX P_SX) (condSGivenX P_SX hX) s,
      channelOutputPMF_marginalX_condSGivenX P_SX hX]
  rw [hsum]
  exact le_mul_of_one_le_left ENNReal.toReal_nonneg (Real.one_le_exp hε)

/-- When `ε ≥ 0`, `maxLiftPolytope P_SX hX ε` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_maxLiftPolytope [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsCompactPolyhedron (maxLiftPolytope P_SX hX ε) := by
  obtain ⟨A, b, hEq⟩ := maxLiftPolytope_eq_halfspacePolyhedron P_SX hX ε
  have hpoly : TauCeti.IsConvexPolyhedron (maxLiftPolytope P_SX hX ε) := by
    rw [hEq, A.halfspacePolyhedron_eq_tauCeti_polyhedron b]
    let l : Unit ⊕ Unit ⊕ X ⊕ S → (X → ℝ) →ᴬ[ℝ] ℝ := fun i ↦
      (∑ x : X, A i x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (X → ℝ) (b i)
    have hcarrier : TauCeti.polyhedron (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin)) (-b) =
        {V : X → ℝ | ∀ i, l i V ≤ 0} := by
      ext V
      simp only [TauCeti.mem_polyhedron, LinearMap.neg_apply, LinearMap.coe_comp,
        LinearMap.coe_proj, Function.comp_apply, Matrix.mulVecLin_apply, Pi.neg_apply,
        neg_le_neg_iff, Set.mem_ofPred_eq, ContinuousAffineMap.coe_sub,
        ContinuousAffineMap.coe_const, Function.const_apply, Pi.sub_apply, sub_nonpos,
        ContinuousLinearMap.coe_toContinuousAffineMap, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, l,
        Matrix.mulVec, dotProduct]
    rw [hcarrier]
    exact TauCeti.isConvexPolyhedron_setOf_forall l
  exact ⟨⟨_, marginalX_mem_maxLiftPolytope P_SX hX hε⟩, isCompact_maxLiftPolytope P_SX hX ε,
    hpoly⟩

/-- When `ε ≥ 0`, `maxLiftPolytope P_SX hX ε` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_maxLiftPolytope [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsPolytope (maxLiftPolytope P_SX hX ε) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_maxLiftPolytope P_SX hX hε)).2

/-- `maxLiftPolytope P_SX hX ε` has finitely many extreme points whenever `ε ≥ 0`. -/
theorem extremePoints_maxLiftPolytope_finite [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ((maxLiftPolytope P_SX hX ε).extremePoints ℝ).Finite :=
  (isPolytope_maxLiftPolytope P_SX hX hε).extremePoints_finite

/-- Minkowski–Weyl vertex representation of $\Pi_\varepsilon$ (`V2.tex`, lines 282–283): for
`ε ≥ 0`, `maxLiftPolytope` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_maxLiftPolytope [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    maxLiftPolytope P_SX hX ε =
      convexHull ℝ ((maxLiftPolytope P_SX hX ε).extremePoints ℝ) :=
  (isPolytope_maxLiftPolytope P_SX hX hε).convexHull_extremePoints

end MaxLiftPolytope

/-! ### Pool LP, Dantzig–Wolfe duality bridge, Steps 1–3, and $\alpha = \infty$ optimality -/

section PoolLPAndSynthesis

variable {S X ι : Type*}

/-- Finite-mixture concavity of `entropyVec` over simplex weights `w : ι → ℝ` (`IsSimplexWeight`)
and distributions `V : ι → X → ℝ` satisfying `IsProbDist`. -/
theorem sum_mul_entropyVec_le [Fintype ι] [Fintype X] {w : ι → ℝ} (hw : IsSimplexWeight w)
    {V : ι → X → ℝ} (hV : ∀ i : ι, IsProbDist (V i)) :
    ∑ i : ι, w i * entropyVec (V i) ≤ entropyVec (fun x : X ↦ ∑ i : ι, w i * V i x) :=
  sum_mul_entropyVec_le_of_isProbDist (isProbDist_iff.mpr ⟨hw.nonneg, hw.sum_eq_one⟩) hV

/-- Primal feasibility of convex-combination weights `q : ι → ℝ` for the Pool LP (Equation (16),
`V2.tex` lines 286–292) over a finite candidate pool `V : ι → X → ℝ`: `q` is a simplex weight
and $\sum_i q_i \mathbf{V}^i = P_X$. -/
def PoolLPFeasible [Fintype ι] (P_SX : PMF (S × X)) (V : ι → X → ℝ)
    (q : ι → ℝ) : Prop :=
  IsSimplexWeight q ∧ ∀ x : X, ∑ i : ι, q i * V i x = (marginalX P_SX x).toReal

/-- Definitional unfolding of `PoolLPFeasible`. -/
lemma poolLPFeasible_def [Fintype ι] (P_SX : PMF (S × X)) (V : ι → X → ℝ)
    (q : ι → ℝ) :
    PoolLPFeasible P_SX V q =
      (IsSimplexWeight q ∧ ∀ x : X, ∑ i : ι, q i * V i x = (marginalX P_SX x).toReal) := rfl

/-- Characterization of `PoolLPFeasible`. -/
@[simp, grind =]
lemma poolLPFeasible_iff [Fintype ι] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    {q : ι → ℝ} :
    PoolLPFeasible P_SX V q ↔
      IsSimplexWeight q ∧ ∀ x : X, ∑ i : ι, q i * V i x = (marginalX P_SX x).toReal := Iff.rfl

/-- Objective $\sum_i q_i h(\mathbf{V}^i)$ of the Pool LP (`V2.tex`, Equation (16)). -/
def poolLPObj [Fintype ι] [Fintype X] (V : ι → X → ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * entropyVec (V i)

/-- Definitional unfolding of `poolLPObj`. -/
lemma poolLPObj_def [Fintype ι] [Fintype X] (V : ι → X → ℝ) (q : ι → ℝ) :
    poolLPObj V q = ∑ i : ι, q i * entropyVec (V i) := rfl

/-- Optimality of `q` for minimizing `poolLPObj V` over `PoolLPFeasible P_SX V`. -/
def PoolLPOptimal [Fintype ι] [Fintype X] (P_SX : PMF (S × X)) (V : ι → X → ℝ)
    (q : ι → ℝ) : Prop :=
  PoolLPFeasible P_SX V q ∧ ∀ q', PoolLPFeasible P_SX V q' → poolLPObj V q ≤ poolLPObj V q'

/-- Definitional unfolding of `PoolLPOptimal`. -/
lemma poolLPOptimal_def [Fintype ι] [Fintype X] (P_SX : PMF (S × X)) (V : ι → X → ℝ)
    (q : ι → ℝ) :
    PoolLPOptimal P_SX V q =
      (PoolLPFeasible P_SX V q ∧
        ∀ q', PoolLPFeasible P_SX V q' → poolLPObj V q ≤ poolLPObj V q') := rfl

/-- Characterization of `PoolLPOptimal`. -/
@[simp, grind =]
lemma poolLPOptimal_iff [Fintype ι] [Fintype X] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    {q : ι → ℝ} :
    PoolLPOptimal P_SX V q ↔
      PoolLPFeasible P_SX V q ∧
        ∀ q', PoolLPFeasible P_SX V q' → poolLPObj V q ≤ poolLPObj V q' := Iff.rfl

private def poolDWRes (V : ι → X → ℝ) (i : ι) : X ⊕ X → ℝ :=
  Sum.elim (V i) (-V i)

private def poolDWRhs (P_SX : PMF (S × X)) : X ⊕ X → ℝ :=
  Sum.elim (fun x ↦ (marginalX P_SX x).toReal) (fun x ↦ -(marginalX P_SX x).toReal)

private def poolDWVal [Fintype X] (V : ι → X → ℝ) (i : ι) : ℝ :=
  -entropyVec (V i)

private lemma isDWMasterFeasible_pool_iff [Fintype ι] (P_SX : PMF (S × X))
    (V : ι → X → ℝ) (q : ι → ℝ) :
    IsDWMasterFeasible (poolDWRes V) (poolDWRhs P_SX) q ↔ PoolLPFeasible P_SX V q := by
  rw [isDWMasterFeasible_iff, poolLPFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Sum.forall, masterUsage_apply, poolDWRes, poolDWRhs, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
  exact ⟨fun ⟨hle, hge⟩ x ↦ le_antisymm (hle x) (hge x),
    fun h ↦ ⟨fun x ↦ (h x).le, fun x ↦ (h x).ge⟩⟩

private lemma masterObj_pool_eq [Fintype ι] [Fintype X] (V : ι → X → ℝ) (q : ι → ℝ) :
    masterObj (poolDWVal V) q = -poolLPObj V q := by
  simp [poolLPObj_def, poolDWVal, Finset.sum_neg_distrib]

private lemma isDWMasterOptimal_pool_iff [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (V : ι → X → ℝ) (q : ι → ℝ) :
    IsDWMasterOptimal (poolDWVal V) (poolDWRes V) (poolDWRhs P_SX) q ↔ PoolLPOptimal P_SX V q := by
  rw [isDWMasterOptimal_iff, poolLPOptimal_iff, isDWMasterFeasible_pool_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun q' ↦ ?_
  rw [isDWMasterFeasible_pool_iff, masterObj_pool_eq, masterObj_pool_eq, neg_le_neg_iff]

/-- Whenever the Pool LP has a feasible simplex weight, it attains a minimum. -/
theorem exists_poolLPOptimal_of_feasible [Fintype ι] [Fintype X] {P_SX : PMF (S × X)}
    {V : ι → X → ℝ} (hfeas : ∃ q, PoolLPFeasible P_SX V q) :
    ∃ qOpt, PoolLPOptimal P_SX V qOpt := by
  have hdw : ∃ q, IsDWMasterFeasible (poolDWRes V) (poolDWRhs P_SX) q := by
    obtain ⟨q, hq⟩ := hfeas
    exact ⟨q, (isDWMasterFeasible_pool_iff P_SX V q).mpr hq⟩
  obtain ⟨qOpt, _, _, hopt, _⟩ :=
    exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible (val := poolDWVal V) hdw
  exact ⟨qOpt, (isDWMasterOptimal_pool_iff P_SX V qOpt).mp hopt⟩

private lemma sum_fiber_eq {ι E U : Type*} [Fintype ι] [AddCommMonoid U] [Module ℝ U]
    [DecidableEq E] (V : ι → E) (w : E → ℝ) (g : E → U) :
    let fiber : E → Finset ι := fun v ↦ Finset.univ.filter (fun i : ι ↦ V i = v)
    ∑ i : ι, (w (V i) / ((fiber (V i)).card : ℝ)) • g (V i) =
      ∑ v ∈ Finset.univ.image V, w v • g v := by
  classical
  intro fiber
  rw [← Finset.sum_fiberwise_of_maps_to (g := V) (s := Finset.univ) (t := Finset.univ.image V)
    (fun i _ ↦ Finset.mem_image_of_mem V (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hconst : ∀ i ∈ fiber v,
      (w (V i) / ((fiber (V i)).card : ℝ)) • g (V i) = (w v / ((fiber v).card : ℝ)) • g v := by
    intro i hi
    have hVi : V i = v := (Finset.mem_filter.mp hi).2
    simp [hVi]
  have hcard_v : ((fiber v).card : ℝ) ≠ 0 := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hv
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
  calc
    ∑ i ∈ Finset.univ.filter (fun i ↦ V i = v),
        (w (V i) / ((fiber (V i)).card : ℝ)) • g (V i)
        = ∑ _i ∈ fiber v, (w v / ((fiber v).card : ℝ)) • g v := Finset.sum_congr rfl hconst
    _ = ((fiber v).card : ℝ) • ((w v / ((fiber v).card : ℝ)) • g v) := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
    _ = w v • g v := by
        rw [smul_smul, mul_div_cancel₀ _ hcard_v]

private lemma exists_simplexWeight_sum_of_mem_convexHull [Fintype ι] {V : ι → X → ℝ}
    {u : X → ℝ} (hmem : u ∈ convexHull ℝ (Set.range V)) :
    ∃ w : ι → ℝ, IsSimplexWeight w ∧ ∀ x : X, ∑ i : ι, w i * V i x = u x := by
  classical
  have hne : (Set.range V).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hmem
  have himg : (Finset.univ.image V : Set (X → ℝ)) = Set.range V := by
    ext v; simp
  rw [← himg, Finset.mem_convexHull'] at hmem
  obtain ⟨w, hw0, hw1, hsum⟩ := hmem
  let fiber : (X → ℝ) → Finset ι := fun v ↦ Finset.univ.filter (fun i : ι ↦ V i = v)
  let q : ι → ℝ := fun i ↦ w (V i) / ((fiber (V i)).card : ℝ)
  have hcard_pos : ∀ i : ι, 0 < ((fiber (V i)).card : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  have hq_nn : ∀ i : ι, 0 ≤ q i := fun i ↦
    div_nonneg (hw0 (V i) (Finset.mem_image_of_mem V (Finset.mem_univ i))) (hcard_pos i).le
  have hq_sum : ∑ i : ι, q i = 1 := by
    have h1 := sum_fiber_eq V w (fun _ ↦ (1 : ℝ))
    have h1' : ∑ i : ι, q i = ∑ v ∈ Finset.univ.image V, w v := by
      simpa [q, fiber, smul_eq_mul] using h1
    exact h1'.trans hw1
  have hq_vec : ∑ i : ι, q i • V i = u := by
    have h1 := sum_fiber_eq V w id
    have h1' : ∑ i : ι, q i • V i = ∑ v ∈ Finset.univ.image V, w v • v := by
      simpa [q, fiber] using h1
    exact h1'.trans (by simpa [Finset.centerMass, hw1] using hsum)
  refine ⟨q, ⟨hq_nn, hq_sum⟩, fun x ↦ ?_⟩
  have hx := congrFun hq_vec x
  simpa [Finset.sum_apply, smul_eq_mul] using hx

/-- Existence of a Pool LP feasible weight whenever `(marginalX P_SX).toProbDist` lies in the
convex hull of `Set.range V`. -/
theorem exists_poolLPFeasible_of_mem_convexHull [Fintype ι] {P_SX : PMF (S × X)}
    {V : ι → X → ℝ} (hmem : (marginalX P_SX).toProbDist ∈ convexHull ℝ (Set.range V)) :
    ∃ q, PoolLPFeasible P_SX V q := by
  obtain ⟨q, hqw, hqx⟩ := exists_simplexWeight_sum_of_mem_convexHull hmem
  exact ⟨q, hqw, fun x ↦ by simpa using hqx x⟩

/-- Existence of a Pool LP optimal weight whenever `(marginalX P_SX).toProbDist` lies in the
convex hull of `Set.range V`. -/
theorem exists_poolLPOptimal_of_mem_convexHull [Fintype ι] [Fintype X] {P_SX : PMF (S × X)}
    {V : ι → X → ℝ} (hmem : (marginalX P_SX).toProbDist ∈ convexHull ℝ (Set.range V)) :
    ∃ qOpt, PoolLPOptimal P_SX V qOpt :=
  exists_poolLPOptimal_of_feasible (exists_poolLPFeasible_of_mem_convexHull hmem)

private lemma sum_subtype_eq_sum_ite {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (f : ι → ℝ) :
    (∑ i : {i : ι // p i}, f i.1) = ∑ i : ι, if p i then f i else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- Step 3 output distribution $P_Y$ supported on the strictly positive weights `{i | q i > 0}`
(`V2.tex`, Equations (17)–(18), lines 295–298). -/
def outputPMFOfPoolLP [Fintype ι] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) : PMF {i : ι // 0 < q i} :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i.1)) (by
    classical
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hq.1.nonneg i.1]
    have hsum : ∑ i : {i : ι // 0 < q i}, q i.1 = ∑ i : ι, q i := by
      rw [sum_subtype_eq_sum_ite (fun i ↦ 0 < q i) q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < q i
      · simp [hi]
      · simp [le_antisymm (not_lt.mp hi) (hq.1.nonneg i)]
    rw [hsum, hq.1.sum_eq_one, ENNReal.ofReal_one])

/-- Definitional unfolding of `outputPMFOfPoolLP`. -/
lemma outputPMFOfPoolLP_def [Fintype ι] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) :
    outputPMFOfPoolLP q hq =
      PMF.ofFintype (fun i : {i : ι // 0 < q i} ↦ ENNReal.ofReal (q i.1)) (by
        classical
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hq.1.nonneg i.1]
        have hsum : ∑ i : {i : ι // 0 < q i}, q i.1 = ∑ i : ι, q i := by
          rw [sum_subtype_eq_sum_ite (fun i ↦ 0 < q i) q]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : 0 < q i
          · simp [hi]
          · simp [le_antisymm (not_lt.mp hi) (hq.1.nonneg i)]
        rw [hsum, hq.1.sum_eq_one, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `outputPMFOfPoolLP`. -/
@[simp, grind =]
theorem outputPMFOfPoolLP_apply [Fintype ι] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) (i : {i : ι // 0 < q i}) :
    outputPMFOfPoolLP q hq i = ENNReal.ofReal (q i.1) := rfl

/-- Every output symbol in `{i : ι // 0 < q i}` has strictly positive mass under
`outputPMFOfPoolLP`. -/
theorem outputPMFOfPoolLP_ne_zero [Fintype ι] {P_SX : PMF (S × X)} {V : ι → X → ℝ}
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) (i : {i : ι // 0 < q i}) :
    outputPMFOfPoolLP q hq i ≠ 0 := by
  rw [outputPMFOfPoolLP_apply, ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le.mpr i.2

/-- Step 3 backward posterior channel $P_{X|Y=i} = \mathbf{V}^i$ on active indices
`{i : ι // 0 < q i}` (`V2.tex`, Equation (19), line 300). -/
def backwardOfPoolLP [Fintype X] {V : ι → X → ℝ} (q : ι → ℝ)
    (hV : ∀ i : ι, IsProbDist (V i)) : DiscreteChannel {i : ι // 0 < q i} X :=
  fun i ↦ (hV i.1).toPMF

/-- Definitional unfolding of `backwardOfPoolLP`. -/
lemma backwardOfPoolLP_def [Fintype X] {V : ι → X → ℝ} (q : ι → ℝ)
    (hV : ∀ i : ι, IsProbDist (V i)) :
    backwardOfPoolLP q hV = fun i : {i : ι // 0 < q i} ↦ (hV i.1).toPMF := rfl

/-- Pointwise evaluation of `backwardOfPoolLP`. -/
@[simp, grind =]
theorem backwardOfPoolLP_apply [Fintype X] {V : ι → X → ℝ} (q : ι → ℝ)
    (hV : ∀ i : ι, IsProbDist (V i)) (i : {i : ι // 0 < q i}) :
    backwardOfPoolLP q hV i = (hV i.1).toPMF := rfl

/-- Marginal consistency $P_{X|Y} P_Y = P_X$ for the Step 3 output distribution and backward
channel synthesized from `PoolLPFeasible`. -/
theorem channelOutputPMF_outputPMFOfPoolLP_backwardOfPoolLP [Fintype ι] [Fintype X]
    {P_SX : PMF (S × X)} {V : ι → X → ℝ} (hV : ∀ i : ι, IsProbDist (V i)) {q : ι → ℝ}
    (hq : PoolLPFeasible P_SX V q) :
    channelOutputPMF (outputPMFOfPoolLP q hq) (backwardOfPoolLP q hV) = marginalX P_SX := by
  classical
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top x)
    ((marginalX P_SX).apply_ne_top x), toReal_channelOutputPMF_apply]
  have hterm : ∀ i : {i : ι // 0 < q i},
      (outputPMFOfPoolLP q hq i).toReal * (backwardOfPoolLP q hV i x).toReal = q i.1 * V i.1 x :=
    fun i ↦ by
      rw [outputPMFOfPoolLP_apply, backwardOfPoolLP_apply, ENNReal.toReal_ofReal i.2.le,
        (hV i.1).toReal_toPMF_apply]
  simp_rw [hterm]
  have hsum : ∑ i : {i : ι // 0 < q i}, q i.1 * V i.1 x = ∑ i : ι, q i * V i x := by
    rw [sum_subtype_eq_sum_ite (fun i ↦ 0 < q i) (fun i ↦ q i * V i x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < q i
    · simp [hi]
    · simp [le_antisymm (not_lt.mp hi) (hq.1.nonneg i)]
  rw [hsum, hq.2 x]

/-- Step 3 forward privacy mechanism synthesized from a Pool LP feasible solution `(V, q)`
(`V2.tex`, Equations (17)–(19)). -/
def mechanismOfPoolLP [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) : DiscreteChannel X {i : ι // 0 < q i} :=
  forwardChannelOfBackward P_SX hX (outputPMFOfPoolLP q hq) (backwardOfPoolLP q hV)
    (channelOutputPMF_outputPMFOfPoolLP_backwardOfPoolLP hV hq)

/-- Output marginal of `mechanismOfPoolLP` equals `outputPMFOfPoolLP q hq`. -/
@[simp]
theorem marginalY_mechanismOfPoolLP [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) :
    marginalY P_SX (mechanismOfPoolLP P_SX hX V hV q hq) = outputPMFOfPoolLP q hq :=
  marginalY_forwardChannelOfBackward P_SX hX _ _ _

/-- Every output symbol of `mechanismOfPoolLP` has nonzero marginal probability. -/
theorem marginalY_mechanismOfPoolLP_ne_zero [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) (y : {i : ι // 0 < q i}) :
    marginalY P_SX (mechanismOfPoolLP P_SX hX V hV q hq) y ≠ 0 := by
  rw [marginalY_mechanismOfPoolLP]
  exact outputPMFOfPoolLP_ne_zero q hq y

/-- Every posterior $P_{X|Y=y}$ of `mechanismOfPoolLP` recovers `(hV y.1).toPMF`. -/
theorem condXGivenY_mechanismOfPoolLP [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) (y : {i : ι // 0 < q i})
    (hy : marginalY P_SX (mechanismOfPoolLP P_SX hX V hV q hq) y ≠ 0) :
    condXGivenY P_SX (mechanismOfPoolLP P_SX hX V hV q hq) y hy = (hV y.1).toPMF :=
  condXGivenY_forwardChannelOfBackward P_SX hX _ _ _ y hy

/-- Mutual information achieved by `mechanismOfPoolLP`:
$I(X; Y) = H(X) - \sum_i q_i h(\mathbf{V}^i)$. -/
theorem channelMutualInfoNat_mechanismOfPoolLP [Fintype ι] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) :
    channelMutualInfoNat (marginalX P_SX) (mechanismOfPoolLP P_SX hX V hV q hq) =
      pmfShannonEntropyReal (marginalX P_SX) - poolLPObj V q := by
  classical
  rw [mechanismOfPoolLP, channelMutualInfoNat_forwardChannelOfBackward]
  congr 1
  have hterm : ∀ i : {i : ι // 0 < q i},
      (outputPMFOfPoolLP q hq i).toReal * pmfShannonEntropyReal (backwardOfPoolLP q hV i) =
        q i.1 * entropyVec (V i.1) := fun i ↦ by
    rw [outputPMFOfPoolLP_apply, backwardOfPoolLP_apply, ENNReal.toReal_ofReal i.2.le,
      ← entropyVec_toPMF (hV i.1)]
  simp_rw [hterm, poolLPObj_def]
  rw [sum_subtype_eq_sum_ite (fun i ↦ 0 < q i) (fun i ↦ q i * entropyVec (V i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < q i
  · simp [hi]
  · simp [le_antisymm (not_lt.mp hi) (hq.1.nonneg i)]

/-- $(\varepsilon, \alpha)$-lift privacy of `mechanismOfPoolLP` whenever every pool column satisfies
$\alpha\text{-lift}(P_{S|X} \mathbf{V}^i \Vert P_S) \le e^\varepsilon$. -/
theorem isAlphaLiftPrivate_mechanismOfPoolLP [Fintype S] [Fintype ι] [Fintype X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 0 < α)
    {ε : ℝ} (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (hpriv : ∀ i : ι, alphaLiftOfVec P_SX hX α (V i) ≤ Real.exp ε)
    (q : ι → ℝ) (hq : PoolLPFeasible P_SX V q) :
    IsAlphaLiftPrivate P_SX α ε (mechanismOfPoolLP P_SX hX V hV q hq) := by
  intro y hy
  dsimp only [mechanismOfPoolLP] at hy ⊢
  rw [condSGivenY_forwardChannelOfBackward P_SX hX _ _ _ y hy,
    backwardOfPoolLP_apply, ← alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX hα (hV y.1)]
  exact hpriv y.1

/-- Pool LP upper bound on any finite mechanism `M'` whose active posteriors lie in
`convexHull ℝ (Set.range V)`. -/
theorem channelMutualInfoNat_le_sub_poolLPObj [Fintype ι] [Fintype X] {Y' : Type*} [Fintype Y']
    (P_SX : PMF (S × X)) (V : ι → X → ℝ) (hV : ∀ i : ι, IsProbDist (V i))
    (M' : DiscreteChannel X Y')
    (hpost : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈ convexHull ℝ (Set.range V)) :
    ∃ q' : ι → ℝ, PoolLPFeasible P_SX V q' ∧
      channelMutualInfoNat (marginalX P_SX) M' ≤
        pmfShannonEntropyReal (marginalX P_SX) - poolLPObj V q' := by
  classical
  let Y₀ := {y : Y' // marginalY P_SX M' y ≠ 0}
  have hw_ex : ∀ y : Y₀, ∃ w : ι → ℝ, IsSimplexWeight w ∧
      ∀ x : X, ∑ i : ι, w i * V i x = (condXGivenY P_SX M' y.1 y.2).toProbDist x := fun y ↦
    exists_simplexWeight_sum_of_mem_convexHull (hpost y.1 y.2)
  choose w hw_simp hw_eq using hw_ex
  let q' : ι → ℝ := fun i ↦ ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * w y i
  have hsum_Y₀ : ∑ y : Y₀, (marginalY P_SX M' y.1).toReal = 1 := by
    rw [sum_subtype_eq_sum_ite (fun y : Y' ↦ marginalY P_SX M' y ≠ 0)
      (fun y : Y' ↦ (marginalY P_SX M' y).toReal)]
    have hite :
        (∑ y : Y', if marginalY P_SX M' y ≠ 0 then (marginalY P_SX M' y).toReal else 0) =
          ∑ y : Y', (marginalY P_SX M' y).toReal :=
      Finset.sum_congr rfl fun y _ ↦ by
        split_ifs with hy
        · rfl
        · rw [not_not.mp hy, ENNReal.toReal_zero]
    rw [hite, (marginalY P_SX M').sum_toReal_eq_one]
  have hback : ∀ x : X,
      ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * (condXGivenY P_SX M' y.1 y.2 x).toReal =
        (marginalX P_SX x).toReal := fun x ↦ by
    have hterm : ∀ y : Y₀,
        (marginalY P_SX M' y.1).toReal * (condXGivenY P_SX M' y.1 y.2 x).toReal =
          (marginalX P_SX x).toReal * (M' x y.1).toReal := fun y ↦ by
      rw [toReal_condXGivenY_apply]
      have hy_pos : 0 < (marginalY P_SX M' y.1).toReal :=
        ENNReal.toReal_pos y.2 ((marginalY P_SX M').apply_ne_top y.1)
      field_simp [hy_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hx : marginalX P_SX x = 0
    · simp [hx]
    · have hsub : ∑ y : Y₀, (M' x y.1).toReal = ∑ y : Y', (M' x y).toReal := by
        rw [sum_subtype_eq_sum_ite (fun y : Y' ↦ marginalY P_SX M' y ≠ 0)
          (fun y : Y' ↦ (M' x y).toReal)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy0
        · rfl
        · have hy0' : marginalY P_SX M' y = 0 := not_not.mp hy0
          have hle : marginalX P_SX x * M' x y ≤ marginalY P_SX M' y := by
            rw [marginalY_apply]
            exact Finset.single_le_sum (f := fun x' : X ↦ marginalX P_SX x' * M' x' y)
              (fun _ _ ↦ zero_le) (Finset.mem_univ x)
          have hprod0 : marginalX P_SX x * M' x y = 0 := le_antisymm (hle.trans_eq hy0') zero_le
          have hM0 : M' x y = 0 := (mul_eq_zero.mp hprod0).resolve_left hx
          rw [hM0, ENNReal.toReal_zero]
      rw [hsub, (M' x).sum_toReal_eq_one, mul_one]
  have hfeas : PoolLPFeasible P_SX V q' := by
    refine ⟨⟨fun i ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg ENNReal.toReal_nonneg ((hw_simp y).nonneg i), ?_⟩, fun x ↦ ?_⟩
    · calc
        ∑ i : ι, q' i = ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * ∑ i : ι, w y i := by
          dsimp only [q']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
        _ = ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * 1 := by
          refine Finset.sum_congr rfl fun y _ ↦ by rw [(hw_simp y).sum_eq_one]
        _ = 1 := by simpa only [mul_one] using hsum_Y₀
    · calc
        ∑ i : ι, q' i * V i x =
            ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * ∑ i : ι, w y i * V i x := by
          dsimp only [q']
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
        _ = ∑ y : Y₀, (marginalY P_SX M' y.1).toReal *
              (condXGivenY P_SX M' y.1 y.2 x).toReal := by
          refine Finset.sum_congr rfl fun y _ ↦ by
            rw [hw_eq y, PMF.toProbDist_apply]
        _ = (marginalX P_SX x).toReal := hback x
  refine ⟨q', hfeas, ?_⟩
  have hconc : ∀ y : Y₀, ∑ i : ι, w y i * entropyVec (V i) ≤
      pmfShannonEntropyReal (condXGivenY P_SX M' y.1 y.2) := fun y ↦ by
    have hle := sum_mul_entropyVec_le (hw_simp y) hV
    have hvec : (fun x : X ↦ ∑ i : ι, w y i * V i x) =
        (condXGivenY P_SX M' y.1 y.2).toProbDist := funext fun x ↦ hw_eq y x
    rwa [hvec, entropyVec_toProbDist] at hle
  have hpool_le : poolLPObj V q' ≤
      ∑ y : Y', if hy : marginalY P_SX M' y ≠ 0 then
        (marginalY P_SX M' y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M' y hy)
      else 0 := by
    calc
      poolLPObj V q' =
          ∑ y : Y₀, (marginalY P_SX M' y.1).toReal * ∑ i : ι, w y i * entropyVec (V i) := by
        rw [poolLPObj_def]
        simp_rw [q', Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      _ ≤ ∑ y : Y₀, (marginalY P_SX M' y.1).toReal *
            pmfShannonEntropyReal (condXGivenY P_SX M' y.1 y.2) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hconc y) ENNReal.toReal_nonneg
      _ = ∑ y ∈ Finset.univ.filter (fun y : Y' ↦ marginalY P_SX M' y ≠ 0),
            if hy : marginalY P_SX M' y ≠ 0 then
              (marginalY P_SX M' y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M' y hy)
            else 0 := by
        refine Finset.sum_bij (fun y _ ↦ y.1)
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          fun y _ ↦ by rw [dite_eq_left y.2]
      _ = ∑ y : Y', if hy : marginalY P_SX M' y ≠ 0 then
            (marginalY P_SX M' y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M' y hy)
          else 0 := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
        have hy0 : ¬ marginalY P_SX M' y ≠ 0 := fun hne ↦
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
        rw [dite_eq_right hy0]
  rw [channelMutualInfoNat_eq_sub_condEntropy]
  linarith

/-- Any optimal Pool LP solution `(V, qOpt)` beats every finite mechanism `M'` whose active
posteriors belong to `convexHull ℝ (Set.range V)`. -/
theorem channelMutualInfoNat_le_of_poolLP_optimal [Fintype ι] [Fintype X] {Y' : Type*}
    [Fintype Y'] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    {V : ι → X → ℝ} (hV : ∀ i : ι, IsProbDist (V i)) {qOpt : ι → ℝ}
    (hqOpt : PoolLPOptimal P_SX V qOpt) (M' : DiscreteChannel X Y')
    (hpost : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈ convexHull ℝ (Set.range V)) :
    channelMutualInfoNat (marginalX P_SX) M' ≤
      channelMutualInfoNat (marginalX P_SX) (mechanismOfPoolLP P_SX hX V hV qOpt hqOpt.1) := by
  obtain ⟨q', hq'feas, hle⟩ := channelMutualInfoNat_le_sub_poolLPObj P_SX V hV M' hpost
  rw [channelMutualInfoNat_mechanismOfPoolLP]
  linarith [hqOpt.2 q' hq'feas]

/-- **Global $\alpha = \infty$ PUT optimality (`V2.tex`, Equations (10)–(19))**: for any joint
source $P_{SX}$ with full $X$-support and privacy budget $\varepsilon \ge 0$, there exists a
finite mechanism $M^\star : \mathcal{X} \to \mathrm{PMF}(\mathrm{Fin}\,k)$ (`k > 0`) that is
$(\varepsilon, \infty)$-lift private, whose active posteriors are extreme points (vertices) of
$\Pi_\varepsilon$, and that maximizes $I(X; Y)$ over all finite mechanisms satisfying
$(\varepsilon, \infty)$-lift privacy. -/
theorem exists_maxLift_put_optimal [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (k : ℕ) (MOpt : DiscreteChannel X (Fin k)),
      0 < k ∧ IsAlphaLiftPrivate P_SX ⊤ ε MOpt ∧
      (∀ (y : Fin k) (hy : marginalY P_SX MOpt y ≠ 0),
        (condXGivenY P_SX MOpt y hy).toProbDist ∈ (maxLiftPolytope P_SX hX ε).extremePoints ℝ) ∧
      (∀ {Y' : Type*} [Fintype Y'] (M' : DiscreteChannel X Y'),
        IsAlphaLiftPrivate P_SX ⊤ ε M' →
          channelMutualInfoNat (marginalX P_SX) M' ≤
            channelMutualInfoNat (marginalX P_SX) MOpt) := by
  classical
  let Vset : Finset (X → ℝ) := (extremePoints_maxLiftPolytope_finite P_SX hX hε).toFinset
  let vert : Vset → X → ℝ := fun v ↦ v.1
  have hV_mem : ∀ v : Vset, vert v ∈ maxLiftPolytope P_SX hX ε := fun v ↦
    extremePoints_subset ((extremePoints_maxLiftPolytope_finite P_SX hX hε).mem_toFinset.mp v.2)
  have hV_prob : ∀ v : Vset, IsProbDist (vert v) := fun v ↦ (hV_mem v).1
  have hV_priv : ∀ v : Vset, alphaLiftOfVec P_SX hX ⊤ (vert v) ≤ Real.exp ε := fun v ↦
    ((mem_maxLiftPolytope_iff_alphaLiftOfVec P_SX hX ε (vert v)).mp (hV_mem v)).2
  have hrange : Set.range vert = (maxLiftPolytope P_SX hX ε).extremePoints ℝ := by
    ext u
    simp only [Set.mem_range, Subtype.exists, vert]
    exact ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸
        (extremePoints_maxLiftPolytope_finite P_SX hX hε).mem_toFinset.mp hv,
      fun hu ↦ ⟨u, (extremePoints_maxLiftPolytope_finite P_SX hX hε).mem_toFinset.mpr hu, rfl⟩⟩
  have hconv : maxLiftPolytope P_SX hX ε = convexHull ℝ (Set.range vert) := by
    rw [hrange]
    exact convexHull_extremePoints_maxLiftPolytope P_SX hX hε
  have hmem_px : (marginalX P_SX).toProbDist ∈ convexHull ℝ (Set.range vert) :=
    hconv ▸ marginalX_mem_maxLiftPolytope P_SX hX hε
  obtain ⟨qOpt, hqOpt⟩ := exists_poolLPOptimal_of_mem_convexHull hmem_px
  let M_raw := mechanismOfPoolLP P_SX hX vert hV_prob qOpt hqOpt.1
  have hne : Nonempty {v : Vset // 0 < qOpt v} :=
    (outputPMFOfPoolLP qOpt hqOpt.1).support_nonempty.nonempty
  let e := Fintype.equivFin {v : Vset // 0 < qOpt v}
  let k := Fintype.card {v : Vset // 0 < qOpt v}
  let MOpt : DiscreteChannel X (Fin k) := fun x ↦ (M_raw x).map e
  have hk_pos : 0 < k := Fintype.card_pos
  have hpriv_raw : IsAlphaLiftPrivate P_SX ⊤ ε M_raw :=
    isAlphaLiftPrivate_mechanismOfPoolLP P_SX hX ENNReal.zero_lt_top
      vert hV_prob hV_priv qOpt hqOpt.1
  have hpriv : IsAlphaLiftPrivate P_SX ⊤ ε MOpt :=
    isAlphaLiftPrivate_map_equiv P_SX ⊤ ε M_raw e hpriv_raw
  have hext : ∀ (y : Fin k) (hy : marginalY P_SX MOpt y ≠ 0),
      (condXGivenY P_SX MOpt y hy).toProbDist ∈ (maxLiftPolytope P_SX hX ε).extremePoints ℝ := by
    intro y hy
    obtain ⟨hy_raw, hcond_eq⟩ := condXGivenY_map_equiv P_SX M_raw e y hy
    rw [hcond_eq]
    have hc : condXGivenY P_SX M_raw (e.symm y) hy_raw = (hV_prob (e.symm y).1).toPMF :=
      condXGivenY_mechanismOfPoolLP P_SX hX vert hV_prob qOpt hqOpt.1 (e.symm y) hy_raw
    rw [hc, (hV_prob (e.symm y).1).toProbDist_toPMF]
    exact (extremePoints_maxLiftPolytope_finite P_SX hX hε).mem_toFinset.mp (e.symm y).1.2
  refine ⟨k, MOpt, hk_pos, hpriv, hext, fun {Y'} _ M' hM' ↦ ?_⟩
  have hpost : ∀ (y : Y') (hy : marginalY P_SX M' y ≠ 0),
      (condXGivenY P_SX M' y hy).toProbDist ∈ convexHull ℝ (Set.range vert) := by
    intro y hy
    rw [← hconv, mem_maxLiftPolytope_iff_alphaLiftOfVec]
    refine ⟨(condXGivenY P_SX M' y hy).isProbDist_toProbDist, ?_⟩
    rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX ENNReal.zero_lt_top
        (condXGivenY P_SX M' y hy).isProbDist_toProbDist,
      PMF.toPMF_toProbDist, ← condSGivenY_eq_channelOutputPMF P_SX hX M' y hy]
    exact hM' y hy
  have hle_raw := channelMutualInfoNat_le_of_poolLP_optimal P_SX hX hV_prob hqOpt M' hpost
  rwa [← channelMutualInfoNat_map_equiv (marginalX P_SX) M_raw e] at hle_raw

end PoolLPAndSynthesis

end Papers.arxiv_2406_06990

end
