module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03847.Formulation

import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

/-!
# Example 1 (Building Heating Control), Convex Reformulation, and Appendix A

Formalizes Example 1 (Eq. (6)), its convex worst-case reformulation (Eq. (11), Section
3.1), and the Appendix A worst-case equivalences (Eqs. (24)–(29)) from Andrea Simonetto, *Flexible
Optimization for Cyber-Physical and Human Systems* (`main-arXiv.tex`,
`arXiv:2403.03847v1`).

## Main declarations

- `Papers.arxiv_2403_03847.buildingCost`, `Papers.arxiv_2403_03847.buildingCost_eq_phiFlexObj`,
  `Papers.arxiv_2403_03847.strongConvexOn_buildingCost`.
- `Papers.arxiv_2403_03847.buildingRobustSet`,
  `Papers.arxiv_2403_03847.buildingReformulatedSet`,
  `Papers.arxiv_2403_03847.diagRowL1Norm`, `Papers.arxiv_2403_03847.diagRowL1Norm_eq_sum_abs`.
- `Papers.arxiv_2403_03847.ap1_affine_worst_case_iff`,
  `Papers.arxiv_2403_03847.ap1_ball_worst_case_iff`,
  `Papers.arxiv_2403_03847.mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet`,
  `Papers.arxiv_2403_03847.isMinOn_buildingProblem_iff_exists_isMinOn_buildingReformulated`,
  `Papers.arxiv_2403_03847.isMinOn_buildingReformulated_fst`,
  `Papers.arxiv_2403_03847.convex_buildingReformulatedSet`,
  `Papers.arxiv_2403_03847.convex_buildingRobustSet`,
  `Papers.arxiv_2403_03847.ex1_nontrivial_witness`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Example 1 (Eq. (6)) & Section 3.1 (Eq. (11)):
  `buildingCost`, `buildingRobustSet`, `buildingReformulatedSet`,
  `convex_buildingReformulatedSet`, `strongConvexOn_buildingCost`,
  `isMinOn_buildingProblem_iff_exists_isMinOn_buildingReformulated`,
  `isMinOn_buildingReformulated_fst`, `ex1_nontrivial_witness`.
- Appendix A (Eqs. (24)–(29)): `diagRowL1Norm`, `diagRowL1Norm_eq_sum_abs`,
  `ap1_affine_worst_case_iff`, `ap1_ball_worst_case_iff`.
-/

public section

open Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2403_03847

section BuildingExampleAndAppendixA

private lemma mem_unitHyperbox_iff_norm_toLp_top_le {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitHyperbox n ↔ ‖WithLp.toLp ⊤ (z.ofLp - 0)‖ ≤ 1 := by
  rw [mem_unitHyperbox_iff, sub_zero, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  simpa only [Real.norm_eq_abs, abs_le] using Set.mem_Icc

/-- Building heating control objective `(1 / 2) ‖x‖^2 + ∑ i, w_i (-β_i + (ε / 2) β_i^2)` from
Example 1 (`eq.ex`). -/
noncomputable def buildingCost {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / 2 : ℝ) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty ε (y.snd i)

/-- Definitional unfolding of `buildingCost`. -/
theorem buildingCost_def {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    buildingCost w ε y = (1 / 2 : ℝ) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty ε (y.snd i) := by rfl

/-- Evaluation of `buildingCost`. -/
@[simp, grind =]
theorem buildingCost_apply {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    buildingCost w ε y = (1 / 2 : ℝ) * ‖y.fst‖ ^ 2 + ∑ i, w i * quadPenalty ε (y.snd i) := by rfl

/-- `buildingCost` is the `phiFlexObj` specialization with `f(x) = (1 / 2) ‖x‖^2` and
`φ_i = quadPenalty ε`. -/
theorem buildingCost_eq_phiFlexObj {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) :
    buildingCost w ε =
      phiFlexObj w (fun _ ↦ quadPenalty ε)
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  ext y; simp [buildingCost_apply, phiFlexObj_apply]

/-- Strong convexity of `buildingCost w ε` on any convex set `S`, with modulus `min 1 (w_min * ε)`
when `∀ i, w_min ≤ w i` and `0 ≤ ε`. -/
theorem strongConvexOn_buildingCost {n : ℕ}
    {S : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    (hS : Convex ℝ S) {w : Fin n → ℝ} {w_min ε : ℝ} (hw : ∀ i, w_min ≤ w i) (hε : 0 ≤ ε) :
    StrongConvexOn S (min 1 (w_min * ε)) (buildingCost w ε) := by
  have hf : StrongConvexOn Set.univ 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2) =
        fun _ ↦ 0 := by ext x; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  rw [buildingCost_eq_phiFlexObj]
  exact strongConvexOn_phiFlexObj_quadPenalty hS hw hε hf

/-- Robust feasible set for Example 1 (`eq.ex`):
`y ∈ flexDomain n` such that for all `z ∈ unitHyperbox n`,
`‖diagMul z y.snd + y.fst - xref‖^2 ≤ γ` and `D (diagMul z y.snd + y.fst) ≤ e`. -/
def buildingRobustSet {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | y ∈ flexDomain n ∧
    ∀ z ∈ unitHyperbox n,
      ‖diagMul z y.snd + y.fst - xref‖ ^ 2 ≤ γ ∧
        ∀ j, (D.mulVec (diagMul z y.snd + y.fst).ofLp) j ≤ e j}

/-- Definitional unfolding of `buildingRobustSet`. -/
theorem buildingRobustSet_def {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    buildingRobustSet xref γ D e =
      {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        y ∈ flexDomain n ∧
          ∀ z ∈ unitHyperbox n,
            ‖diagMul z y.snd + y.fst - xref‖ ^ 2 ≤ γ ∧
              ∀ j, (D.mulVec (diagMul z y.snd + y.fst).ofLp) j ≤ e j} := by rfl

/-- Membership characterization for `buildingRobustSet`. -/
@[simp, grind =]
theorem mem_buildingRobustSet_iff {n c : ℕ} {xref : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ buildingRobustSet xref γ D e ↔
      y ∈ flexDomain n ∧
        ∀ z ∈ unitHyperbox n,
          ‖diagMul z y.snd + y.fst - xref‖ ^ 2 ≤ γ ∧
            ∀ j, (D.mulVec (diagMul z y.snd + y.fst).ofLp) j ≤ e j := by rfl

/-- Convex worst-case reformulated feasible set (`eq.ex-rob`) in `(y, s)` with auxiliary
bounding vector `s : EuclideanSpace ℝ (Fin n)`. -/
def buildingReformulatedSet {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    Set ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ flexDomain n ∧ ‖p.2‖ ^ 2 ≤ γ ∧
    (∀ i, |p.1.snd i| + |p.1.fst i - xref i| ≤ p.2 i) ∧
    (∀ j, (D.mulVec p.1.fst.ofLp) j - e j + ∑ i, |D j i * p.1.snd i| ≤ 0)}

/-- Definitional unfolding of `buildingReformulatedSet`. -/
theorem buildingReformulatedSet_def {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    buildingReformulatedSet xref γ D e =
      {p : (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
          EuclideanSpace ℝ (Fin n) |
        p.1 ∈ flexDomain n ∧ ‖p.2‖ ^ 2 ≤ γ ∧
          (∀ i, |p.1.snd i| + |p.1.fst i - xref i| ≤ p.2 i) ∧
          (∀ j, (D.mulVec p.1.fst.ofLp) j - e j + ∑ i, |D j i * p.1.snd i| ≤ 0)} := by rfl

/-- Membership characterization for `buildingReformulatedSet`. -/
@[simp, grind =]
theorem mem_buildingReformulatedSet_iff {n c : ℕ} {xref : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ}
    {p : (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin n)} :
    p ∈ buildingReformulatedSet xref γ D e ↔
      p.1 ∈ flexDomain n ∧ ‖p.2‖ ^ 2 ≤ γ ∧
        (∀ i, |p.1.snd i| + |p.1.fst i - xref i| ≤ p.2 i) ∧
        (∀ j, (D.mulVec p.1.fst.ofLp) j - e j + ∑ i, |D j i * p.1.snd i| ≤ 0) := by rfl

/-- The `ℓ₁` norm `‖[diag(d)] β‖₁` of the coordinatewise product of a row `d : Fin n → ℝ` with
`β : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagRowL1Norm {n : ℕ} (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 1 (fun i ↦ d i * β i)‖

/-- Definitional unfolding of `diagRowL1Norm`. -/
theorem diagRowL1Norm_def {n : ℕ} (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    diagRowL1Norm d β = ‖WithLp.toLp 1 (fun i ↦ d i * β i)‖ := by rfl

/-- Exact sum-of-absolute-values formula `‖[diag(d)] β‖₁ = ∑ i, |d i * β i|`. -/
@[simp, grind =]
theorem diagRowL1Norm_eq_sum_abs {n : ℕ} (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    diagRowL1Norm d β = ∑ i, |d i * β i| := by
  rw [diagRowL1Norm_def, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- **Appendix A affine worst-case equivalence (`ap.1`)**: a row constraint
`(D (diagMul z β + x))_j ≤ e_j` holds uniformly over `z ∈ [-1, 1]^n` if and only if
`(D x)_j - e_j + ‖[diag(D_j)] β‖₁ ≤ 0`. -/
theorem ap1_affine_worst_case_iff {n c : ℕ} {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ}
    {x β : EuclideanSpace ℝ (Fin n)} (j : Fin c) :
    (∀ z ∈ unitHyperbox n, (D.mulVec (diagMul z β + x).ofLp) j ≤ e j) ↔
      (D.mulVec x.ofLp) j - e j + diagRowL1Norm (D j) β ≤ 0 := by
  let a : Unit → Fin n → ℝ := fun _ i ↦ D j i * β i
  let b : Unit → ℝ := fun _ ↦ (D.mulVec x.ofLp) j - e j
  have hgreat := ChanceConstrained.isGreatest_biaffineEval_over_lInfBall a b zero_le_one () 0
  have heval : ∀ z : EuclideanSpace ℝ (Fin n),
      (D.mulVec (diagMul z β + x).ofLp) j - e j =
        ChanceConstrained.biaffineEval a b () z.ofLp := by
    intro z
    rw [ChanceConstrained.biaffineEval_apply]
    simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_add, Pi.add_apply, diagMul_apply, mul_add,
      Finset.sum_add_distrib, a, b]
    have hswap : ∑ i : Fin n, D j i * (z i * β i) = ∑ i : Fin n, z i * (D j i * β i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap]; ring
  have hdual : ChanceConstrained.biaffineDualUpper 1 a b 1 () 0 =
      (D.mulVec x.ofLp) j - e j + diagRowL1Norm (D j) β := by
    rw [ChanceConstrained.biaffineDualUpper_apply, diagRowL1Norm_def, zero_dotProduct]
    simp only [one_mul, add_zero, a, b]; ring
  rw [← hdual]
  constructor
  · intro hz
    rcases hgreat.1 with ⟨ζ, hζ, hEq⟩
    rw [← hEq]
    have hz' : WithLp.toLp 2 ζ ∈ unitHyperbox n := mem_unitHyperbox_iff_norm_toLp_top_le.mpr hζ
    have hle := hz (WithLp.toLp 2 ζ) hz'
    rw [← heval (WithLp.toLp 2 ζ)]
    exact sub_nonpos.mpr hle
  · intro hle z hz
    have hmem : ChanceConstrained.biaffineEval a b () z.ofLp ∈
        ChanceConstrained.biaffineEval a b () ''
          {ζ : Fin n → ℝ | ‖WithLp.toLp ⊤ (ζ - 0)‖ ≤ 1} :=
      ⟨z.ofLp, mem_unitHyperbox_iff_norm_toLp_top_le.mp hz, rfl⟩
    have htop := (hgreat.2 hmem).trans hle
    rw [← heval z] at htop
    exact sub_nonpos.mp htop

/-- **Appendix A ball worst-case equivalence (`ap.1`)**: the robust Euclidean ball constraint
`‖diagMul z β + x - xref‖^2 ≤ γ` holds for all `z ∈ [-1, 1]^n` if and only if there exists
`s ∈ ℝ^n` with `‖s‖^2 ≤ γ` and `|β_i| + |x_i - xref_i| ≤ s_i` for every `i`. -/
theorem ap1_ball_worst_case_iff {n : ℕ} {xref x β : EuclideanSpace ℝ (Fin n)} {γ : ℝ} :
    (∀ z ∈ unitHyperbox n, ‖diagMul z β + x - xref‖ ^ 2 ≤ γ) ↔
      ∃ s : EuclideanSpace ℝ (Fin n), ‖s‖ ^ 2 ≤ γ ∧ ∀ i, |β i| + |x i - xref i| ≤ s i := by
  constructor
  · intro h
    let s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |β i| + |x i - xref i|)
    let z : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦
        if 0 ≤ x i - xref i then (if 0 ≤ β i then (1 : ℝ) else -1)
        else (if 0 ≤ β i then (-1 : ℝ) else 1))
    have hz : z ∈ unitHyperbox n := by
      rw [mem_unitHyperbox_iff]
      intro i
      simp only [z, Set.mem_Icc]
      split_ifs <;> constructor <;> norm_num
    have hnorm : ‖s‖ ^ 2 = ‖diagMul z β + x - xref‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, diagMul_apply, s, z]
      split_ifs with hx hβ hβ
      · rw [abs_of_nonneg hx, abs_of_nonneg hβ]; ring
      · rw [abs_of_nonneg hx, abs_of_neg (lt_of_not_ge hβ)]; ring
      · rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonneg hβ]; ring
      · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hβ)]; ring
    refine ⟨s, hnorm ▸ h z hz, fun i ↦ le_rfl⟩
  · rintro ⟨s, hsγ, hs⟩ z hz
    have hsq : ‖diagMul z β + x - xref‖ ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hzi : |z i| ≤ 1 := abs_le.mpr (mem_unitHyperbox_iff.mp hz i)
      have hcoord : |(diagMul z β + x - xref) i| ≤ s i := by
        simp only [PiLp.sub_apply, PiLp.add_apply, diagMul_apply]
        have htri : |z i * β i + (x i - xref i)| ≤ |z i * β i| + |x i - xref i| :=
          abs_add_le _ _
        have hprod : |z i * β i| ≤ |β i| := by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hzi (abs_nonneg (β i))
        have hadd : z i * β i + x i - xref i = z i * β i + (x i - xref i) := by ring
        rw [hadd]
        exact htri.trans ((add_le_add_left hprod _).trans (hs i))
      have hpow := (sq_le_sq₀ (abs_nonneg _) (hcoord.trans' (abs_nonneg _))).mpr hcoord
      simpa only [Real.norm_eq_abs, sq_abs] using hpow
    exact hsq.trans hsγ

/-- Exact feasibility equivalence between Example 1 (`eq.ex`) and its worst-case reformulation
(`eq.ex-rob`). -/
theorem mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet {n c : ℕ}
    {xref : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ buildingRobustSet xref γ D e ↔
      ∃ s : EuclideanSpace ℝ (Fin n), (y, s) ∈ buildingReformulatedSet xref γ D e := by
  constructor
  · intro hy
    rw [mem_buildingRobustSet_iff] at hy
    rcases hy with ⟨hdom, hrob⟩
    have hball : ∀ z ∈ unitHyperbox n, ‖diagMul z y.snd + y.fst - xref‖ ^ 2 ≤ γ :=
      fun z hz ↦ (hrob z hz).1
    obtain ⟨s, hsγ, hs⟩ := ap1_ball_worst_case_iff.mp hball
    refine ⟨s, ?_⟩
    rw [mem_buildingReformulatedSet_iff]
    refine ⟨hdom, hsγ, hs, fun j ↦ ?_⟩
    have hrow : ∀ z ∈ unitHyperbox n, (D.mulVec (diagMul z y.snd + y.fst).ofLp) j ≤ e j :=
      fun z hz ↦ (hrob z hz).2 j
    have haff := (ap1_affine_worst_case_iff j).mp hrow
    rwa [diagRowL1Norm_eq_sum_abs] at haff
  · rintro ⟨s, hsmem⟩
    rw [mem_buildingReformulatedSet_iff] at hsmem
    rcases hsmem with ⟨hdom, hsγ, hs, haff⟩
    have hball : ∀ z ∈ unitHyperbox n, ‖diagMul z y.snd + y.fst - xref‖ ^ 2 ≤ γ :=
      ap1_ball_worst_case_iff.mpr ⟨s, hsγ, hs⟩
    rw [mem_buildingRobustSet_iff]
    refine ⟨hdom, fun z hz ↦ ⟨hball z hz, fun j ↦ ?_⟩⟩
    have hrow : (D.mulVec y.fst.ofLp) j - e j + diagRowL1Norm (D j) y.snd ≤ 0 := by
      rw [diagRowL1Norm_eq_sum_abs]
      exact haff j
    exact (ap1_affine_worst_case_iff j).mpr hrow z hz

/-- Any minimizer `(y, s)` of `eq.ex-rob` projects via `y` to a minimizer of `buildingCost` on
`buildingRobustSet`. -/
theorem isMinOn_buildingReformulated_fst {n c : ℕ} {xref : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ} {w : Fin n → ℝ} {ε : ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun p ↦ buildingCost w ε p.1) (buildingReformulatedSet xref γ D e) (y, s)) :
    IsMinOn (buildingCost w ε) (buildingRobustSet xref γ D e) y := by
  rw [isMinOn_iff] at hmin ⊢
  intro y' hy'
  obtain ⟨s', hs'⟩ := mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet.mp hy'
  exact hmin (y', s') hs'

/-- Exact equivalence of optimal solutions between Example 1 (`eq.ex`) and its worst-case
reformulation (`eq.ex-rob`). -/
theorem isMinOn_buildingProblem_iff_exists_isMinOn_buildingReformulated {n c : ℕ}
    {xref : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {D : Matrix (Fin c) (Fin n) ℝ} {e : Fin c → ℝ}
    {w : Fin n → ℝ} {ε : ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    (y ∈ buildingRobustSet xref γ D e ∧
        IsMinOn (buildingCost w ε) (buildingRobustSet xref γ D e) y) ↔
      ∃ s : EuclideanSpace ℝ (Fin n),
        (y, s) ∈ buildingReformulatedSet xref γ D e ∧
          IsMinOn (fun p ↦ buildingCost w ε p.1) (buildingReformulatedSet xref γ D e) (y, s) := by
  constructor
  · rintro ⟨hy, hmin⟩
    obtain ⟨s, hs⟩ := mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet.mp hy
    refine ⟨s, hs, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    intro p hp
    exact hmin p.1 (mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet.mpr ⟨p.2, hp⟩)
  · rintro ⟨s, hs, hmin⟩
    exact ⟨mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet.mpr ⟨s, hs⟩,
      isMinOn_buildingReformulated_fst hmin⟩

/-- Convexity of the reformulated feasible set `buildingReformulatedSet xref γ D e`. -/
theorem convex_buildingReformulatedSet {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    Convex ℝ (buildingReformulatedSet xref γ D e) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_buildingReformulatedSet_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hdom₁, hball₁, hs₁, haff₁⟩
  rcases hp₂ with ⟨hdom₂, hball₂, hs₂, haff₂⟩
  refine ⟨convex_flexDomain n hdom₁ hdom₂ ha hb hab, ?_, ?_, ?_⟩
  · by_cases hγ : 0 ≤ γ
    · have h1 : p₁.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt γ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact Real.le_sqrt_of_sq_le hball₁
      have h2 : p₂.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt γ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact Real.le_sqrt_of_sq_le hball₂
      have hc := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt γ)) h1 h2 ha hb hab
      rw [Metric.mem_closedBall, dist_zero_right] at hc
      exact (Real.le_sqrt (norm_nonneg _) hγ).mp hc
    · exfalso
      exact hγ ((sq_nonneg ‖p₁.2‖).trans hball₁)
  · intro i
    change |(a * p₁.1.snd i + b * p₂.1.snd i)| + |(a * p₁.1.fst i + b * p₂.1.fst i) - xref i| ≤
      a * p₁.2 i + b * p₂.2 i
    have hβ_tri : |a * p₁.1.snd i + b * p₂.1.snd i| ≤ a * |p₁.1.snd i| + b * |p₂.1.snd i| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (a := a), abs_mul (a := b), abs_of_nonneg ha, abs_of_nonneg hb]
    have hx_eq : a * p₁.1.fst i + b * p₂.1.fst i - xref i =
        a * (p₁.1.fst i - xref i) + b * (p₂.1.fst i - xref i) := by
      obtain rfl := eq_sub_of_add_eq hab; ring
    have hx_tri : |a * p₁.1.fst i + b * p₂.1.fst i - xref i| ≤
        a * |p₁.1.fst i - xref i| + b * |p₂.1.fst i - xref i| := by
      rw [hx_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (a := a), abs_mul (a := b), abs_of_nonneg ha, abs_of_nonneg hb]
    have hsi : a * (|p₁.1.snd i| + |p₁.1.fst i - xref i|) +
        b * (|p₂.1.snd i| + |p₂.1.fst i - xref i|) ≤ a * p₁.2 i + b * p₂.2 i :=
      add_le_add (mul_le_mul_of_nonneg_left (hs₁ i) ha) (mul_le_mul_of_nonneg_left (hs₂ i) hb)
    linarith
  · intro j
    change (D.mulVec (a • p₁.1.fst.ofLp + b • p₂.1.fst.ofLp)) j - e j +
        ∑ i, |D j i * (a * p₁.1.snd i + b * p₂.1.snd i)| ≤ 0
    have hmulVec : (D.mulVec (a • p₁.1.fst.ofLp + b • p₂.1.fst.ofLp)) j =
        a * (D.mulVec p₁.1.fst.ofLp) j + b * (D.mulVec p₂.1.fst.ofLp) j := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
    have hsum_tri : ∑ i : Fin n, |D j i * (a * p₁.1.snd i + b * p₂.1.snd i)| ≤
        a * (∑ i : Fin n, |D j i * p₁.1.snd i|) +
          b * (∑ i : Fin n, |D j i * p₂.1.snd i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrew : D j i * (a * p₁.1.snd i + b * p₂.1.snd i) =
          a * (D j i * p₁.1.snd i) + b * (D j i * p₂.1.snd i) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      have ha_abs : |a * (D j i * p₁.1.snd i)| = a * |D j i * p₁.1.snd i| := by
        rw [abs_mul, abs_of_nonneg ha]
      have hb_abs : |b * (D j i * p₂.1.snd i)| = b * |D j i * p₂.1.snd i| := by
        rw [abs_mul, abs_of_nonneg hb]
      rw [ha_abs, hb_abs]
    have hcomb : a * ((D.mulVec p₁.1.fst.ofLp) j - e j + ∑ i, |D j i * p₁.1.snd i|) +
        b * ((D.mulVec p₂.1.fst.ofLp) j - e j + ∑ i, |D j i * p₂.1.snd i|) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (haff₁ j))
        (mul_nonpos_of_nonneg_of_nonpos hb (haff₂ j))
    have he_eq : a * e j + b * e j = e j := by rw [← add_mul, hab, one_mul]
    rw [hmulVec]
    linarith

/-- Convexity of the robust feasible set `buildingRobustSet xref γ D e`. -/
theorem convex_buildingRobustSet {n c : ℕ} (xref : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (D : Matrix (Fin c) (Fin n) ℝ) (e : Fin c → ℝ) :
    Convex ℝ (buildingRobustSet xref γ D e) := by
  have himg : buildingRobustSet xref γ D e =
      (LinearMap.fst ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace ℝ (Fin n))) '' buildingReformulatedSet xref γ D e := by
    ext y
    simp only [Set.mem_image, LinearMap.fst_apply, Prod.exists, exists_and_right, exists_eq_right,
      mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet]
  rw [himg]
  exact (convex_buildingReformulatedSet xref γ D e).linear_image _

/-- Concrete non-degenerate intended-domain witness for Example 1 (`ex.1`, `eq.ex`, `eq.ex-rob`)
with `n = 2`, `c = 1`, `xref = (1, 1)`, `γ = 4`, `D = [1, -1]`, `e = [1]`, `w = [1, 1]`,
`ε = 1`: exhibits a strictly flexible decision `y = (x, β)` with `β = (1/4, 1/4) ≠ 0` inside
`buildingRobustSet`, its witness `s = (3/4, 3/4)` in `buildingReformulatedSet`, strong convexity
of `buildingCost w ε` with modulus `1`, strict cost improvement over zero flexibility `(x, 0)`,
and a non-membership witness with `β' = (1, 1)` outside `buildingRobustSet`. -/
theorem ex1_nontrivial_witness :
    let xref : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let γ : ℝ := 4
    let D : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
    let e : Fin 1 → ℝ := ![1]
    let w : Fin 2 → ℝ := ![1, 1]
    let ε : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    let y : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (x, β)
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 3 / 4]
    let yBad : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (x, WithLp.toLp 2 ![1, 1])
    β ≠ 0 ∧
      y ∈ buildingRobustSet xref γ D e ∧
      (y, s) ∈ buildingReformulatedSet xref γ D e ∧
      StrongConvexOn Set.univ 1 (buildingCost w ε) ∧
      buildingCost w ε y < buildingCost w ε (WithLp.toLp 2 (x, 0)) ∧
      yBad ∉ buildingRobustSet xref γ D e := by
  intro xref γ D e w ε x β y s yBad
  have hβ : β ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [β] at h00
  have hys : (y, s) ∈ buildingReformulatedSet xref γ D e := by
    rw [mem_buildingReformulatedSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_flexDomain_iff]; intro i; fin_cases i <;> simp [y, β]
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [s, γ]
    · intro i; fin_cases i <;> norm_num [y, x, β, xref, s]
    · intro j
      fin_cases j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, x, β, D, e,
        WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]
      norm_num
  have hy : y ∈ buildingRobustSet xref γ D e :=
    mem_buildingRobustSet_iff_exists_mem_buildingReformulatedSet.mpr ⟨s, hys⟩
  have hsc : StrongConvexOn Set.univ 1 (buildingCost w ε) := by
    have hmin : min (1 : ℝ) (1 * ε) = 1 := by norm_num [ε]
    rw [← hmin]
    exact strongConvexOn_buildingCost convex_univ (fun i ↦ by fin_cases i <;> norm_num [w])
      (by norm_num [ε])
  have hcost : buildingCost w ε y < buildingCost w ε (WithLp.toLp 2 (x, 0)) := by
    simp only [buildingCost_apply, WithLp.toLp_fst, WithLp.toLp_snd, quadPenalty_apply,
      Fin.sum_univ_two, PiLp.zero_apply, y, x, β, w, ε]
    norm_num
  have hbad : yBad ∉ buildingRobustSet xref γ D e := by
    intro hmem
    rw [mem_buildingRobustSet_iff] at hmem
    have hz : WithLp.toLp 2 ![1, -1] ∈ unitHyperbox 2 := by
      rw [mem_unitHyperbox_iff]; intro i; fin_cases i <;> simp [Set.mem_Icc]
    have hineq := (hmem.2 (WithLp.toLp 2 ![1, -1]) hz).2 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply,
      diagMul_apply, yBad, x, D, e, WithLp.toLp_fst, WithLp.toLp_snd] at hineq
    norm_num at hineq
  exact ⟨hβ, hy, hys, hsc, hcost, hbad⟩

end BuildingExampleAndAppendixA

end Papers.arxiv_2403_03847
