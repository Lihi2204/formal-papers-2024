module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu,
   and Chaoyue Zhao, "A Distributionally Robust Optimization Framework for Stochastic Assessment
   of Power System Flexibility in Economic Dispatch", arXiv:2407.14947 (v1),
   https://arxiv.org/abs/2407.14947v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.McCormick.BinaryProduct
public import PaperLib.Optimization.MeanAmbiguity.Basic

/-!
# Definitions and Core Properties for Distributionally Robust Power System Flexibility

Core structures, feasibility predicates, optimization objectives, and analytical properties for the
distributionally robust flexibility assessment framework of Zhao, Fan, Ding, Liu, and Zhao
(`arXiv:2407.14947v1`):

1. **Hyperbox uncertainty set**: `Papers.arxiv_2407_14947.netLoadHyperbox`.
2. **Violation LP and deterministic flexibility**: `Papers.arxiv_2407_14947.ConstraintMatrices`,
   `Papers.arxiv_2407_14947.ViolationSlack`, `Papers.arxiv_2407_14947.pointwiseViolation`,
   `Papers.arxiv_2407_14947.phi`, `Papers.arxiv_2407_14947.phiNonneg`,
   `Papers.arxiv_2407_14947.coordLipBound`, `Papers.arxiv_2407_14947.IsDetFlexFeasible`,
   `Papers.arxiv_2407_14947.detFlexOpt`, `Papers.arxiv_2407_14947.IsDetFlexFeasibleNonneg`,
   `Papers.arxiv_2407_14947.detFlexOptNonneg`.
3. **Stochastic DRO model, dual LP, MILP subproblem, and master cuts**:
   `Papers.arxiv_2407_14947.droAmbiguitySet`,
   `Papers.arxiv_2407_14947.worstCaseExpectedViolation`,
   `Papers.arxiv_2407_14947.IsStoFlexFeasible`, `Papers.arxiv_2407_14947.stoFlexOpt`,
   `Papers.arxiv_2407_14947.dualMasObj`, `Papers.arxiv_2407_14947.IsDualMasFeasibleLiteral`,
   `Papers.arxiv_2407_14947.IsDualMasFeasibleEq`,
   `Papers.arxiv_2407_14947.MilpSubproblemVars`, `Papers.arxiv_2407_14947.IsMilpLinearCons`,
   `Papers.arxiv_2407_14947.milpSubproblemObj`, `Papers.arxiv_2407_14947.feasibilityCutLhs`,
   `Papers.arxiv_2407_14947.mcCormickCutLhs`,
   `Papers.arxiv_2407_14947.IsBilinearMasterFeasible`,
   `Papers.arxiv_2407_14947.IsMcCormickMasterFeasible`.

## Main declarations

- `Papers.arxiv_2407_14947.netLoadHyperbox`,
  `Papers.arxiv_2407_14947.netLoadHyperbox_eq_symBox`,
  `Papers.arxiv_2407_14947.netLoadHyperbox_zero`,
  `Papers.arxiv_2407_14947.center_mem_netLoadHyperbox`,
  `Papers.arxiv_2407_14947.netLoadHyperbox_mono_lam`,
  `Papers.arxiv_2407_14947.netLoadHyperbox_mono_deltaD`,
  `Papers.arxiv_2407_14947.convex_netLoadHyperbox`,
  `Papers.arxiv_2407_14947.isCompact_netLoadHyperbox`.
- `Papers.arxiv_2407_14947.ConstraintMatrices`, `Papers.arxiv_2407_14947.ViolationSlack`,
  `Papers.arxiv_2407_14947.ViolationSlack.IsNonneg`,
  `Papers.arxiv_2407_14947.ViolationSlack.total`,
  `Papers.arxiv_2407_14947.IsViolationPrimalFeasible`,
  `Papers.arxiv_2407_14947.IsNonnegViolationPrimalFeasible`,
  `Papers.arxiv_2407_14947.canonicalViolationSlack`,
  `Papers.arxiv_2407_14947.pointwiseViolation`, `Papers.arxiv_2407_14947.phi`,
  `Papers.arxiv_2407_14947.phiNonneg`, `Papers.arxiv_2407_14947.coordLipBound`,
  `Papers.arxiv_2407_14947.abs_phi_sub_le`,
  `Papers.arxiv_2407_14947.abs_phiNonneg_sub_le`, `Papers.arxiv_2407_14947.continuous_phi`,
  `Papers.arxiv_2407_14947.continuous_phiNonneg`,
  `Papers.arxiv_2407_14947.integrable_phi_of_mem_meanAmbiguitySet`,
  `Papers.arxiv_2407_14947.integrable_phiNonneg_of_mem_meanAmbiguitySet`,
  `Papers.arxiv_2407_14947.IsDetFlexFeasible`, `Papers.arxiv_2407_14947.detFlexOpt`,
  `Papers.arxiv_2407_14947.IsDetFlexFeasibleNonneg`,
  `Papers.arxiv_2407_14947.detFlexOptNonneg`.
- `Papers.arxiv_2407_14947.droAmbiguitySet`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolation`,
  `Papers.arxiv_2407_14947.worstCaseExpectedViolationNonneg`,
  `Papers.arxiv_2407_14947.IsStoFlexFeasible`, `Papers.arxiv_2407_14947.stoFlexOpt`,
  `Papers.arxiv_2407_14947.IsStoFlexFeasibleNonneg`,
  `Papers.arxiv_2407_14947.stoFlexOptNonneg`, `Papers.arxiv_2407_14947.dualMasObj`,
  `Papers.arxiv_2407_14947.IsDualMasFeasibleLiteral`,
  `Papers.arxiv_2407_14947.IsDualMasFeasibleEq`,
  `Papers.arxiv_2407_14947.MilpSubproblemVars`, `Papers.arxiv_2407_14947.IsMilpLinearCons`,
  `Papers.arxiv_2407_14947.IsMilpSubproblemFeasibleLiteral`,
  `Papers.arxiv_2407_14947.IsMilpSubproblemFeasibleEq`,
  `Papers.arxiv_2407_14947.milpSubproblemObj`, `Papers.arxiv_2407_14947.feasibilityCutLhs`,
  `Papers.arxiv_2407_14947.mcCormickCutLhs`,
  `Papers.arxiv_2407_14947.IsBilinearMasterFeasible`,
  `Papers.arxiv_2407_14947.IsMcCormickMasterFeasible`.

## Source correspondence

- `arXiv:2407.14947v1`:
  - Section II-A: `netLoadHyperbox`.
  - Section II-B: `ConstraintMatrices`, `ViolationSlack`, `phi`, `phiNonneg`,
    `IsDetFlexFeasible`, `detFlexOpt`.
  - Section II-C: `droAmbiguitySet`, `IsStoFlexFeasible`,
    `stoFlexOpt`, `dualMasObj`, `IsDualMasFeasibleLiteral`, `IsDualMasFeasibleEq`,
    `MilpSubproblemVars`, `milpSubproblemObj`, `feasibilityCutLhs`, `mcCormickCutLhs`,
    `IsBilinearMasterFeasible`, `IsMcCormickMasterFeasible`.

## Formalization Notes

- In `(9b)`, the source writes `A₁ᵀ μ + A₂ᵀ ν ≤ 0` (the dual constraint
  corresponding to `x ≥ 0`, formalized as `IsDualMasFeasibleLiteral`), whereas `(3)` states
  `min_{x, u}` without `x ≥ 0` (whose exact dual constraint is `A₁ᵀ μ + A₂ᵀ ν = 0`, formalized as
  `IsDualMasFeasibleEq`). Both variants and both inner violation functions `phi` and `phiNonneg`
  are formalized.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Optimization

/-- Scalar McCormick envelope on `lam ∈ [0, 1]` and `y ∈ [-K, K]` for `w ≈ lam * y`. -/
def IsUnitSymMcCormick (K lam y w : ℝ) : Prop :=
  -lam * K ≤ w ∧ y + lam * K - K ≤ w ∧ w ≤ y - lam * K + K ∧ w ≤ lam * K

lemma isUnitSymMcCormick_iff {K lam y w : ℝ} :
    IsUnitSymMcCormick K lam y w ↔
      -lam * K ≤ w ∧ y + lam * K - K ≤ w ∧ w ≤ y - lam * K + K ∧ w ≤ lam * K := Iff.rfl

/-- Coordinatewise McCormick envelope on `lam ∈ [0, 1]` and `γ ∈ [-K, K]^ι`. -/
def IsVecUnitSymMcCormick {ι : Type*} (K lam : ℝ) (γ w : ι → ℝ) : Prop :=
  ∀ i, IsUnitSymMcCormick K lam (γ i) (w i)

lemma isVecUnitSymMcCormick_iff {ι : Type*} {K lam : ℝ} {γ w : ι → ℝ} :
    IsVecUnitSymMcCormick K lam γ w ↔ ∀ i, IsUnitSymMcCormick K lam (γ i) (w i) := Iff.rfl

theorem isVecUnitSymMcCormick_smul {ι : Type*} {K lam : ℝ} {γ : ι → ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hγ : ∀ i, γ i ∈ Set.Icc (-K) K) :
    IsVecUnitSymMcCormick K lam γ (lam • γ) := fun i ↦ by
  rcases hlam with ⟨h0, h1⟩; rcases hγ i with ⟨hL, hU⟩
  simp only [IsUnitSymMcCormick, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem exists_isUnitSymMcCormick_mul_ne {K lam : ℝ} (hK : 0 < K)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y : ℝ, y ∈ Set.Icc (-K) K ∧ IsUnitSymMcCormick K lam y 0 ∧ y ≠ 0 ∧ lam * y ≠ 0 := by
  let y : ℝ := min (lam * K) ((1 - lam) * K)
  have hyPos : 0 < y := lt_min (mul_pos hlam.1 hK) (mul_pos (sub_pos.mpr hlam.2) hK)
  have hyLe1 : y ≤ lam * K := min_le_left _ _
  have hyLe2 : y ≤ (1 - lam) * K := min_le_right _ _
  exact ⟨y, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
    ne_of_gt hyPos, mul_ne_zero (ne_of_gt hlam.1) (ne_of_gt hyPos)⟩

/-- Perspective recovery `w / lam` (returning `0` at `lam = 0`). -/
noncomputable def vecPerspectiveRecover {ι : Type*} (lam : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i ↦ w i / lam

theorem smul_vecPerspectiveRecover {ι : Type*} {K lam : ℝ} {w : ι → ℝ}
    (hw : ∀ i, -lam * K ≤ w i ∧ w i ≤ lam * K) :
    lam • vecPerspectiveRecover lam w = w := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, vecPerspectiveRecover]
  by_cases hlam : lam = 0
  · subst hlam; rcases hw i with ⟨h1, h2⟩; simp only [neg_zero, zero_mul] at h1 h2; linarith
  · exact mul_div_cancel₀ (w i) hlam

theorem vecPerspectiveRecover_mem_Icc {ι : Type*} {K lam : ℝ} {w : ι → ℝ} (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hw : ∀ i, -lam * K ≤ w i ∧ w i ≤ lam * K) (i : ι) :
    vecPerspectiveRecover lam w i ∈ Set.Icc (-K) K := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [vecPerspectiveRecover, div_zero, Set.mem_Icc]; exact ⟨neg_nonpos.mpr hK, hK⟩
  · rcases hw i with ⟨hL, hU⟩; simp only [vecPerspectiveRecover, Set.mem_Icc]
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Glover binary-continuous product linearization specialized to `y ∈ [-1, 0]`. -/
def IsBinaryNonposProd (z y w : ℝ) : Prop := PaperLib.Optimization.IsGloverProd (-1) 0 z y w

theorem isBinaryNonposProd_mul {z y : ℝ} (hz : z = 0 ∨ z = 1) (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    IsBinaryNonposProd z y (z * y) := PaperLib.Optimization.isGloverProd_mul hz hy

theorem IsBinaryNonposProd.eq_mul {z y w : ℝ} (h : IsBinaryNonposProd z y w) (hz : z = 0 ∨ z = 1) :
    w = z * y := PaperLib.Optimization.IsGloverProd.eq_mul h hz

/-- Complementary binary direction pair `(zPos, zNeg)` with `zPos i + zNeg i = 1`. -/
def IsBinaryDirPair {ι : Type*} (zPos zNeg : ι → ℝ) : Prop :=
  (∀ i, zPos i = 0 ∨ zPos i = 1) ∧ (∀ i, zNeg i = 0 ∨ zNeg i = 1) ∧ ∀ i, zPos i + zNeg i = 1

lemma isBinaryDirPair_iff {ι : Type*} {zPos zNeg : ι → ℝ} :
    IsBinaryDirPair zPos zNeg ↔
      (∀ i, zPos i = 0 ∨ zPos i = 1) ∧ (∀ i, zNeg i = 0 ∨ zNeg i = 1) ∧
        ∀ i, zPos i + zNeg i = 1 := Iff.rfl

theorem isBinaryDirPair_const_one_zero {ι : Type*} :
    IsBinaryDirPair (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl, fun _ ↦ add_zero 1⟩

theorem finite_isBinaryDirPair {ι : Type*} [Finite ι] :
    {p : (ι → ℝ) × (ι → ℝ) | IsBinaryDirPair p.1 p.2}.Finite := by
  have hpi : (Set.univ.pi fun _ : ι ↦ ({(0 : ℝ), 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
  refine (hpi.prod hpi).subset fun p hp ↦ ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · rcases hp.1 i with h | h <;> simp [h]
  · rcases hp.2.1 i with h | h <;> simp [h]

def nonposPartA (v : ℝ) : ℝ := PaperLib.Optimization.nonposPartA v
def nonposPartB (v : ℝ) : ℝ := PaperLib.Optimization.nonposPartB v

theorem nonposPartA_sub_nonposPartB (v : ℝ) : nonposPartA v - nonposPartB v = v :=
  PaperLib.Optimization.nonposPartA_sub_nonposPartB v

theorem nonposPartA_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    nonposPartA v ∈ Set.Icc (-1 : ℝ) 0 := PaperLib.Optimization.nonposPartA_mem_Icc zero_le_one hv

theorem nonposPartB_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    nonposPartB v ∈ Set.Icc (-1 : ℝ) 0 := PaperLib.Optimization.nonposPartB_mem_Icc zero_le_one hv

theorem mem_Icc_neg_one_one_iff_exists_nonpos_sub {v : ℝ} :
    v ∈ Set.Icc (-1 : ℝ) 1 ↔
      ∃ va ∈ Set.Icc (-1 : ℝ) 0, ∃ vb ∈ Set.Icc (-1 : ℝ) 0, v = va - vb :=
  PaperLib.Optimization.mem_Icc_neg_iff_exists_nonpos_sub zero_le_one

/-- Scaled symmetric hyperbox with center `dBar` and coordinatewise half-width `lam * deltaD`. -/
def hyperboxSet {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) : Set (ι → ℝ) :=
  {ξ | ∀ i, dBar i - lam * deltaD i ≤ ξ i ∧ ξ i ≤ dBar i + lam * deltaD i}

private lemma hyperboxSet_eq {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) :
    hyperboxSet dBar deltaD lam = PaperLib.Optimization.hyperboxSet dBar (lam • deltaD) := by
  ext ξ; exact PaperLib.Optimization.mem_hyperboxSet_iff.symm

lemma mem_hyperboxSet_iff {ι : Type*} {dBar deltaD : ι → ℝ} {lam : ℝ} {ξ : ι → ℝ} :
    ξ ∈ hyperboxSet dBar deltaD lam ↔
      ∀ i, dBar i - lam * deltaD i ≤ ξ i ∧ ξ i ≤ dBar i + lam * deltaD i := Iff.rfl

theorem hyperboxSet_zero {ι : Type*} (dBar deltaD : ι → ℝ) :
    hyperboxSet dBar deltaD 0 = {dBar} := by simp [hyperboxSet_eq]

theorem center_mem_hyperboxSet {ι : Type*} {dBar deltaD : ι → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdelta : ∀ i, 0 ≤ deltaD i) : dBar ∈ hyperboxSet dBar deltaD lam := by
  rw [hyperboxSet_eq]
  exact PaperLib.Optimization.center_mem_hyperboxSet fun i ↦ mul_nonneg hlam (hdelta i)

theorem hyperboxSet_mono_lam {ι : Type*} {dBar deltaD : ι → ℝ} {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (hdelta : ∀ i, 0 ≤ deltaD i) :
    hyperboxSet dBar deltaD lam₁ ⊆ hyperboxSet dBar deltaD lam₂ := by
  rw [hyperboxSet_eq, hyperboxSet_eq]
  exact PaperLib.Optimization.hyperboxSet_mono fun i ↦ mul_le_mul_of_nonneg_right hlam (hdelta i)

theorem hyperboxSet_mono_deltaD {ι : Type*} {dBar deltaD₁ deltaD₂ : ι → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hdelta : ∀ i, deltaD₁ i ≤ deltaD₂ i) :
    hyperboxSet dBar deltaD₁ lam ⊆ hyperboxSet dBar deltaD₂ lam := by
  rw [hyperboxSet_eq, hyperboxSet_eq]
  exact PaperLib.Optimization.hyperboxSet_mono fun i ↦ mul_le_mul_of_nonneg_left (hdelta i) hlam

theorem convex_hyperboxSet {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) :
    Convex ℝ (hyperboxSet dBar deltaD lam) := by
  rw [hyperboxSet_eq]; exact PaperLib.Optimization.convex_hyperboxSet dBar (lam • deltaD)

theorem isClosed_hyperboxSet {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) :
    IsClosed (hyperboxSet dBar deltaD lam) := by
  rw [hyperboxSet_eq]; exact PaperLib.Optimization.isClosed_hyperboxSet dBar (lam • deltaD)

theorem isCompact_hyperboxSet {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) :
    IsCompact (hyperboxSet dBar deltaD lam) := by
  rw [hyperboxSet_eq]; exact PaperLib.Optimization.isCompact_hyperboxSet dBar (lam • deltaD)

/-- Scaled hyperbox vertex induced by binary direction pair `(zPos, zNeg)`. -/
def hyperboxVertex {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) (zPos zNeg : ι → ℝ) : ι → ℝ :=
  PaperLib.Optimization.hyperboxVertex dBar (lam • deltaD) (zPos - zNeg)

lemma hyperboxVertex_apply {ι : Type*} (dBar deltaD : ι → ℝ) (lam : ℝ) (zPos zNeg : ι → ℝ)
    (i : ι) :
    hyperboxVertex dBar deltaD lam zPos zNeg i = dBar i + (zPos i - zNeg i) * (lam * deltaD i) :=
  rfl

theorem hyperboxVertex_mem_hyperboxSet {ι : Type*} {dBar deltaD : ι → ℝ} {lam : ℝ}
    {zPos zNeg : ι → ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ i, 0 ≤ deltaD i)
    (hz : IsBinaryDirPair zPos zNeg) :
    hyperboxVertex dBar deltaD lam zPos zNeg ∈ hyperboxSet dBar deltaD lam := by
  rw [hyperboxSet_eq]
  refine PaperLib.Optimization.hyperboxVertex_mem_hyperboxSet
    (radius := lam • deltaD) (fun i ↦ mul_nonneg hlam (hdelta i)) fun i ↦ ?_
  have hsum := hz.2.2 i
  rcases hz.1 i with hP | hP <;> rcases hz.2.1 i with hN | hN <;>
    simp only [Pi.sub_apply, hP, hN] at hsum ⊢
  · norm_num at hsum
  · simp
  · simp
  · norm_num at hsum

theorem hyperboxVertex_mul_eq_of_isBinaryNonposProd {ι : Type*} {dBar deltaD : ι → ℝ} {lam : ℝ}
    {zPos zNeg : ι → ℝ} (hz : IsBinaryDirPair zPos zNeg) (i : ι) {y wPos wNeg : ℝ}
    (hP : IsBinaryNonposProd (zPos i) y wPos) (hN : IsBinaryNonposProd (zNeg i) y wNeg) :
    hyperboxVertex dBar deltaD lam zPos zNeg i * y =
      dBar i * y + lam * deltaD i * wPos - lam * deltaD i * wNeg := by
  rw [hyperboxVertex_apply, hP.eq_mul (hz.1 i), hN.eq_mul (hz.2.1 i)]; ring

theorem hyperboxVertex_mul_sub_eq_of_isBinaryNonposProd {ι : Type*} {dBar deltaD : ι → ℝ} {lam : ℝ}
    {zPos zNeg : ι → ℝ} (hz : IsBinaryDirPair zPos zNeg) (i : ι)
    {v va vb waPos waNeg wbPos wbNeg : ℝ}
    (haP : IsBinaryNonposProd (zPos i) va waPos) (haN : IsBinaryNonposProd (zNeg i) va waNeg)
    (hbP : IsBinaryNonposProd (zPos i) vb wbPos) (hbN : IsBinaryNonposProd (zNeg i) vb wbNeg)
    (hv : v = va - vb) :
    hyperboxVertex dBar deltaD lam zPos zNeg i * v =
      dBar i * (va - vb) + lam * deltaD i * (waPos - wbPos) - lam * deltaD i * (waNeg - wbNeg) := by
  rw [hyperboxVertex_apply, hv, haP.eq_mul (hz.1 i), haN.eq_mul (hz.2.1 i),
    hbP.eq_mul (hz.1 i), hbN.eq_mul (hz.2.1 i)]; ring

theorem exists_isBinaryDirPair_isGreatest_affine_hyperboxSet {ι : Type*} [Fintype ι]
    {dBar deltaD : ι → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hdelta : ∀ i, 0 ≤ deltaD i)
    (c₀ : ℝ) (c : ι → ℝ) :
    ∃ zPos zNeg : ι → ℝ, IsBinaryDirPair zPos zNeg ∧
      IsGreatest ((fun ξ ↦ c₀ + c ⬝ᵥ ξ) '' hyperboxSet dBar deltaD lam)
        (c₀ + c ⬝ᵥ hyperboxVertex dBar deltaD lam zPos zNeg) := by
  obtain ⟨σ, hσ, hG⟩ := PaperLib.Optimization.exists_signDir_isGreatest_affine_hyperboxSet
    (center := dBar) (radius := lam • deltaD) (fun i ↦ mul_nonneg hlam (hdelta i)) c₀ c
  let zPos : ι → ℝ := fun i ↦ (1 + σ i) / 2
  let zNeg : ι → ℝ := fun i ↦ (1 - σ i) / 2
  have hsub : zPos - zNeg = σ := funext fun i ↦ by dsimp [zPos, zNeg]; ring
  refine ⟨zPos, zNeg, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ by dsimp [zPos, zNeg]; ring⟩, ?_⟩
  · rcases hσ i with h | h
    · left; dsimp [zPos]; rw [h]; norm_num
    · rw [Set.mem_singleton_iff] at h; right; dsimp [zPos]; rw [h]; norm_num
  · rcases hσ i with h | h
    · right; dsimp [zNeg]; rw [h]; norm_num
    · rw [Set.mem_singleton_iff] at h; left; dsimp [zNeg]; rw [h]; norm_num
  · simpa only [hyperboxVertex, hyperboxSet_eq, hsub] using hG

end Optimization

namespace Papers.arxiv_2407_14947

/-! ### 1. Hyperbox Uncertainty Set -/

section Hyperbox

variable {B : Type*}

/-- Hyperbox uncertainty set
`U(λ) = {ξ : B → ℝ | ∀ b, dBar b - λ * deltaD b ≤ ξ b ≤ dBar b + λ * deltaD b}`
centered at nominal net load `dBar` with peak deviations `deltaD` and scaling `lam`. -/
def netLoadHyperbox (dBar deltaD : B → ℝ) (lam : ℝ) : Set (B → ℝ) :=
  Optimization.hyperboxSet dBar deltaD lam

lemma netLoadHyperbox_def (dBar deltaD : B → ℝ) (lam : ℝ) :
    netLoadHyperbox dBar deltaD lam = Optimization.hyperboxSet dBar deltaD lam := rfl

@[simp, grind =] lemma mem_netLoadHyperbox_iff {dBar deltaD : B → ℝ} {lam : ℝ} {ξ : B → ℝ} :
    ξ ∈ netLoadHyperbox dBar deltaD lam ↔
      ∀ b, dBar b - lam * deltaD b ≤ ξ b ∧ ξ b ≤ dBar b + lam * deltaD b := by
  rw [netLoadHyperbox_def, Optimization.mem_hyperboxSet_iff]

/-- Identification of `netLoadHyperbox dBar deltaD lam` with
`Optimization.symBox dBar (lam • deltaD)`. -/
theorem netLoadHyperbox_eq_symBox (dBar deltaD : B → ℝ) (lam : ℝ) :
    netLoadHyperbox dBar deltaD lam = Optimization.symBox dBar (lam • deltaD) := by
  ext ξ
  simp only [mem_netLoadHyperbox_iff, Optimization.mem_symBox_iff, Pi.smul_apply, smul_eq_mul]

/-- At `lam = 0`, `netLoadHyperbox dBar deltaD 0` collapses to `{dBar}`. -/
@[simp] theorem netLoadHyperbox_zero (dBar deltaD : B → ℝ) :
    netLoadHyperbox dBar deltaD 0 = {dBar} := by
  rw [netLoadHyperbox_def, Optimization.hyperboxSet_zero]

/-- For `0 ≤ lam` and `∀ b, 0 ≤ deltaD b`, the nominal center `dBar` lies in `netLoadHyperbox`. -/
theorem center_mem_netLoadHyperbox {dBar deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdelta : ∀ b, 0 ≤ deltaD b) : dBar ∈ netLoadHyperbox dBar deltaD lam :=
  Optimization.center_mem_hyperboxSet hlam hdelta

/-- For `0 ≤ lam` and `∀ b, 0 ≤ deltaD b`, `netLoadHyperbox dBar deltaD lam` is nonempty. -/
theorem netLoadHyperbox_nonempty {dBar deltaD : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdelta : ∀ b, 0 ≤ deltaD b) : (netLoadHyperbox dBar deltaD lam).Nonempty :=
  ⟨dBar, center_mem_netLoadHyperbox hlam hdelta⟩

/-- Monotonicity of `netLoadHyperbox` in `lam` when `deltaD` is coordinatewise nonnegative. -/
theorem netLoadHyperbox_mono_lam {dBar deltaD : B → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hdelta : ∀ b, 0 ≤ deltaD b) :
    netLoadHyperbox dBar deltaD lam₁ ⊆ netLoadHyperbox dBar deltaD lam₂ :=
  Optimization.hyperboxSet_mono_lam hlam hdelta

/-- Monotonicity of `netLoadHyperbox` in `deltaD` when `0 ≤ lam`. -/
theorem netLoadHyperbox_mono_deltaD {dBar deltaD₁ deltaD₂ : B → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdelta : ∀ b, deltaD₁ b ≤ deltaD₂ b) :
    netLoadHyperbox dBar deltaD₁ lam ⊆ netLoadHyperbox dBar deltaD₂ lam :=
  Optimization.hyperboxSet_mono_deltaD hlam hdelta

/-- Every `netLoadHyperbox dBar deltaD lam` is convex over `ℝ`. -/
theorem convex_netLoadHyperbox (dBar deltaD : B → ℝ) (lam : ℝ) :
    Convex ℝ (netLoadHyperbox dBar deltaD lam) :=
  Optimization.convex_hyperboxSet dBar deltaD lam

/-- Every `netLoadHyperbox dBar deltaD lam` is closed in `B → ℝ`. -/
theorem isClosed_netLoadHyperbox (dBar deltaD : B → ℝ) (lam : ℝ) :
    IsClosed (netLoadHyperbox dBar deltaD lam) :=
  Optimization.isClosed_hyperboxSet dBar deltaD lam

/-- Every `netLoadHyperbox dBar deltaD lam` is compact in `B → ℝ`. -/
theorem isCompact_netLoadHyperbox (dBar deltaD : B → ℝ) (lam : ℝ) :
    IsCompact (netLoadHyperbox dBar deltaD lam) :=
  Optimization.isCompact_hyperboxSet dBar deltaD lam

/-- Every complementary binary direction vertex lies in `netLoadHyperbox dBar deltaD lam`. -/
theorem hyperboxVertex_mem_netLoadHyperbox {dBar deltaD : B → ℝ} {lam : ℝ} {zPos zNeg : B → ℝ}
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) (hz : Optimization.IsBinaryDirPair zPos zNeg) :
    Optimization.hyperboxVertex dBar deltaD lam zPos zNeg ∈ netLoadHyperbox dBar deltaD lam :=
  Optimization.hyperboxVertex_mem_hyperboxSet hlam hdelta hz

end Hyperbox

/-! ### 2. Violation LP and Deterministic Flexibility Assessment -/

section ViolationLP

/-- Linear constraint matrices `(A₁, h₁, H₁, A₂, h₂, H₂)` specifying the inequality system
`A₁ x ≤ h₁ + H₁ ξ` and equality system `A₂ x = h₂ + H₂ ξ`. -/
@[ext]
structure ConstraintMatrices (B Kx M₁ M₂ : Type*) where
  /-- Inequality constraint matrix on decision variables `x`. -/
  A₁ : Matrix M₁ Kx ℝ
  /-- Inequality constant right-hand-side vector. -/
  h₁ : M₁ → ℝ
  /-- Inequality uncertainty sensitivity matrix on `ξ`. -/
  H₁ : Matrix M₁ B ℝ
  /-- Equality constraint matrix on decision variables `x`. -/
  A₂ : Matrix M₂ Kx ℝ
  /-- Equality constant right-hand-side vector. -/
  h₂ : M₂ → ℝ
  /-- Equality uncertainty sensitivity matrix on `ξ`. -/
  H₂ : Matrix M₂ B ℝ

/-- Slack variables `u = (u₁, u₂⁺, u₂⁻)` measuring constraint violations for `(A₁, h₁, H₁)` and
`(A₂, h₂, H₂)`. -/
@[ext]
structure ViolationSlack (M₁ M₂ : Type*) where
  /-- Violation slack for inequality constraints. -/
  u₁ : M₁ → ℝ
  /-- Positive slack for equality constraints. -/
  u₂Pos : M₂ → ℝ
  /-- Negative slack for equality constraints. -/
  u₂Neg : M₂ → ℝ

/-- Coordinatewise nonnegativity `u ≥ 0` of a violation slack vector. -/
def ViolationSlack.IsNonneg {M₁ M₂ : Type*} (u : ViolationSlack M₁ M₂) : Prop :=
  (∀ m, 0 ≤ u.u₁ m) ∧ (∀ m, 0 ≤ u.u₂Pos m) ∧ ∀ m, 0 ≤ u.u₂Neg m

lemma ViolationSlack.isNonneg_def {M₁ M₂ : Type*} (u : ViolationSlack M₁ M₂) :
    u.IsNonneg = ((∀ m, 0 ≤ u.u₁ m) ∧ (∀ m, 0 ≤ u.u₂Pos m) ∧ ∀ m, 0 ≤ u.u₂Neg m) := rfl

@[simp, grind =] lemma ViolationSlack.isNonneg_iff {M₁ M₂ : Type*} {u : ViolationSlack M₁ M₂} :
    u.IsNonneg ↔ (∀ m, 0 ≤ u.u₁ m) ∧ (∀ m, 0 ≤ u.u₂Pos m) ∧ ∀ m, 0 ≤ u.u₂Neg m := Iff.rfl

/-- Total `ℓ₁` violation objective `1ᵀ u` of a slack vector `u = (u₁, u₂⁺, u₂⁻)`. -/
def ViolationSlack.total {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (u : ViolationSlack M₁ M₂) : ℝ :=
  (∑ m, u.u₁ m) + (∑ m, u.u₂Pos m) + ∑ m, u.u₂Neg m

lemma ViolationSlack.total_def {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (u : ViolationSlack M₁ M₂) : u.total = (∑ m, u.u₁ m) + (∑ m, u.u₂Pos m) + ∑ m, u.u₂Neg m :=
  rfl

@[simp, grind =] lemma ViolationSlack.total_apply {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (u : ViolationSlack M₁ M₂) : u.total = (∑ m, u.u₁ m) + (∑ m, u.u₂Pos m) + ∑ m, u.u₂Neg m :=
  rfl

/-- Nonnegativity of `u.total` when `u.IsNonneg`. -/
theorem ViolationSlack.total_nonneg {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    {u : ViolationSlack M₁ M₂} (hu : u.IsNonneg) : 0 ≤ u.total := by
  rw [ViolationSlack.total_apply]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun m _ ↦ hu.1 m)
    (Finset.sum_nonneg fun m _ ↦ hu.2.1 m)) (Finset.sum_nonneg fun m _ ↦ hu.2.2 m)

section InnerLP

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx]

/-- Primal feasibility of `(x, u)` in the inner violation LP for realization `ξ`. -/
def IsViolationPrimalFeasible (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ)
    (u : ViolationSlack M₁ M₂) : Prop :=
  (∀ m, (M.A₁ *ᵥ x) m - u.u₁ m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
    (∀ m, (M.A₂ *ᵥ x) m + u.u₂Pos m - u.u₂Neg m = M.h₂ m + (M.H₂ *ᵥ ξ) m) ∧ u.IsNonneg

lemma isViolationPrimalFeasible_def (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) (u : ViolationSlack M₁ M₂) : IsViolationPrimalFeasible M ξ x u =
      ((∀ m, (M.A₁ *ᵥ x) m - u.u₁ m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
        (∀ m, (M.A₂ *ᵥ x) m + u.u₂Pos m - u.u₂Neg m = M.h₂ m + (M.H₂ *ᵥ ξ) m) ∧ u.IsNonneg) :=
  rfl

@[simp, grind =] lemma isViolationPrimalFeasible_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {ξ : B → ℝ} {x : Kx → ℝ} {u : ViolationSlack M₁ M₂} :
    IsViolationPrimalFeasible M ξ x u ↔
      (∀ m, (M.A₁ *ᵥ x) m - u.u₁ m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
        (∀ m, (M.A₂ *ᵥ x) m + u.u₂Pos m - u.u₂Neg m = M.h₂ m + (M.H₂ *ᵥ ξ) m) ∧ u.IsNonneg :=
  Iff.rfl

/-- Primal feasibility of `(x, u)` in the inner violation LP with `x ≥ 0`. -/
def IsNonnegViolationPrimalFeasible (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ)
    (u : ViolationSlack M₁ M₂) : Prop :=
  (∀ k, 0 ≤ x k) ∧ IsViolationPrimalFeasible M ξ x u

lemma isNonnegViolationPrimalFeasible_def (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) (u : ViolationSlack M₁ M₂) : IsNonnegViolationPrimalFeasible M ξ x u =
      ((∀ k, 0 ≤ x k) ∧ IsViolationPrimalFeasible M ξ x u) := rfl

@[simp, grind =] lemma isNonnegViolationPrimalFeasible_iff
    {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ} {x : Kx → ℝ} {u : ViolationSlack M₁ M₂} :
    IsNonnegViolationPrimalFeasible M ξ x u ↔
      (∀ k, 0 ≤ x k) ∧ IsViolationPrimalFeasible M ξ x u := Iff.rfl

/-- Restricted `x ≥ 0` feasibility implies unrestricted feasibility. -/
theorem IsNonnegViolationPrimalFeasible.isViolationPrimalFeasible
    {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ} {x : Kx → ℝ}
    {u : ViolationSlack M₁ M₂} (h : IsNonnegViolationPrimalFeasible M ξ x u) :
    IsViolationPrimalFeasible M ξ x u := h.2

/-- Canonical minimal violation slack for fixed `(M, ξ, x)`. -/
def canonicalViolationSlack (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ) :
    ViolationSlack M₁ M₂ where
  u₁ m := max 0 ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m))
  u₂Pos m := max 0 (M.h₂ m + (M.H₂ *ᵥ ξ) m - (M.A₂ *ᵥ x) m)
  u₂Neg m := max 0 ((M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ ξ) m))

@[simp] lemma canonicalViolationSlack_u₁ (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) (m : M₁) :
    (canonicalViolationSlack M ξ x).u₁ m =
      max 0 ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m)) := rfl

@[simp] lemma canonicalViolationSlack_u₂Pos (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) (m : M₂) :
    (canonicalViolationSlack M ξ x).u₂Pos m =
      max 0 (M.h₂ m + (M.H₂ *ᵥ ξ) m - (M.A₂ *ᵥ x) m) := rfl

@[simp] lemma canonicalViolationSlack_u₂Neg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) (m : M₂) :
    (canonicalViolationSlack M ξ x).u₂Neg m =
      max 0 ((M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ ξ) m)) := rfl

/-- For every `x`, `canonicalViolationSlack M ξ x` is primal feasible in the violation LP. -/
theorem isViolationPrimalFeasible_canonicalViolationSlack (M : ConstraintMatrices B Kx M₁ M₂)
    (ξ : B → ℝ) (x : Kx → ℝ) :
    IsViolationPrimalFeasible M ξ x (canonicalViolationSlack M ξ x) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ le_max_left _ _, fun m ↦ le_max_left _ _,
    fun m ↦ le_max_left _ _⟩
  · simp only [canonicalViolationSlack_u₁]
    linarith [le_max_right (0 : ℝ) ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m))]
  · simp only [canonicalViolationSlack_u₂Pos, canonicalViolationSlack_u₂Neg]
    rcases le_total ((M.A₂ *ᵥ x) m) (M.h₂ m + (M.H₂ *ᵥ ξ) m) with hle | hle
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring

/-- For every `x ≥ 0`, `canonicalViolationSlack M ξ x` satisfies
`IsNonnegViolationPrimalFeasible`. -/
theorem isNonnegViolationPrimalFeasible_canonicalViolationSlack
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) {x : Kx → ℝ} (hx : ∀ k, 0 ≤ x k) :
    IsNonnegViolationPrimalFeasible M ξ x (canonicalViolationSlack M ξ x) :=
  ⟨hx, isViolationPrimalFeasible_canonicalViolationSlack M ξ x⟩

variable [Fintype M₁] [Fintype M₂]

/-- Minimum constraint violation achieved at a fixed decision vector `x` and realization `ξ`. -/
def pointwiseViolation (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ) : ℝ :=
  (canonicalViolationSlack M ξ x).total

lemma pointwiseViolation_def (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ) :
    pointwiseViolation M ξ x = (canonicalViolationSlack M ξ x).total := rfl

/-- Closed-form expression for `pointwiseViolation` as `∑ max 0 (ineq) + ∑ |eq|`. -/
@[simp, grind =] theorem pointwiseViolation_eq (M : ConstraintMatrices B Kx M₁ M₂)
    (ξ : B → ℝ) (x : Kx → ℝ) :
    pointwiseViolation M ξ x =
      (∑ m, max 0 ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m))) +
        ∑ m, |(M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ ξ) m)| := by
  rw [pointwiseViolation_def, ViolationSlack.total_apply, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [canonicalViolationSlack_u₂Pos, canonicalViolationSlack_u₂Neg]
  rcases le_total ((M.A₂ *ᵥ x) m) (M.h₂ m + (M.H₂ *ᵥ ξ) m) with hle | hle
  · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle),
      abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr hle)]; ring

/-- Every `pointwiseViolation` is nonnegative. -/
theorem pointwiseViolation_nonneg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    (x : Kx → ℝ) : 0 ≤ pointwiseViolation M ξ x :=
  (canonicalViolationSlack M ξ x).total_nonneg
    (isViolationPrimalFeasible_canonicalViolationSlack M ξ x).2.2

/-- Optimality of `canonicalViolationSlack`: for any primal feasible slack `u`,
`pointwiseViolation M ξ x ≤ u.total`. -/
theorem pointwiseViolation_le_total {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ} {x : Kx → ℝ}
    {u : ViolationSlack M₁ M₂} (hu : IsViolationPrimalFeasible M ξ x u) :
    pointwiseViolation M ξ x ≤ u.total := by
  rw [pointwiseViolation_def, ViolationSlack.total_apply, ViolationSlack.total_apply]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun m _ ↦ max_le (hu.2.2.1 m) (by linarith [hu.1 m])
  · exact Finset.sum_le_sum fun m _ ↦ max_le (hu.2.2.2.1 m) (by linarith [hu.2.1 m, hu.2.2.2.2 m])
  · exact Finset.sum_le_sum fun m _ ↦ max_le (hu.2.2.2.2 m) (by linarith [hu.2.1 m, hu.2.2.2.1 m])

/-- Inner violation function `φ(ξ) = inf {1ᵀ u | IsViolationPrimalFeasible M ξ x u}`
with unrestricted decision variables `x`. -/
noncomputable def phi (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) : ℝ :=
  sInf ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
    {p | IsViolationPrimalFeasible M ξ p.1 p.2})

lemma phi_def (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phi M ξ = sInf ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsViolationPrimalFeasible M ξ p.1 p.2}) := rfl

/-- Inner violation function `φ₊(ξ)` with sign-constrained decision variables `x ≥ 0`. -/
noncomputable def phiNonneg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) : ℝ :=
  sInf ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
    {p | IsNonnegViolationPrimalFeasible M ξ p.1 p.2})

lemma phiNonneg_def (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phiNonneg M ξ = sInf ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsNonnegViolationPrimalFeasible M ξ p.1 p.2}) := rfl

/-- Reduction of `phi M ξ` to the infimum of `pointwiseViolation M ξ x` over `x : Kx → ℝ`. -/
theorem phi_eq_sInf_pointwiseViolation (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phi M ξ = sInf (Set.range (pointwiseViolation M ξ)) := by
  rw [phi_def]
  have hneS : ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsViolationPrimalFeasible M ξ p.1 p.2}).Nonempty :=
    ⟨_, (0, canonicalViolationSlack M ξ 0),
      isViolationPrimalFeasible_canonicalViolationSlack M ξ 0, rfl⟩
  have hbddS : BddBelow ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsViolationPrimalFeasible M ξ p.1 p.2}) :=
    ⟨0, by rintro _ ⟨⟨x, u⟩, hu, rfl⟩; exact u.total_nonneg hu.2.2⟩
  have hbddR : BddBelow (Set.range (pointwiseViolation M ξ)) :=
    ⟨0, Set.forall_mem_range.mpr fun x ↦ pointwiseViolation_nonneg M ξ x⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (le_csInf hneS ?_)
  · rintro _ ⟨x, rfl⟩
    exact csInf_le hbddS ⟨(x, canonicalViolationSlack M ξ x),
      isViolationPrimalFeasible_canonicalViolationSlack M ξ x, rfl⟩
  · rintro _ ⟨⟨x, u⟩, hu, rfl⟩
    exact (csInf_le hbddR ⟨x, rfl⟩).trans (pointwiseViolation_le_total hu)

/-- Reduction of `phiNonneg M ξ` to the infimum of `pointwiseViolation M ξ x` over `x ≥ 0`. -/
theorem phiNonneg_eq_sInf_pointwiseViolation (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phiNonneg M ξ = sInf ((pointwiseViolation M ξ) '' {x : Kx → ℝ | ∀ k, 0 ≤ x k}) := by
  rw [phiNonneg_def]
  have hx0 : (0 : Kx → ℝ) ∈ {x : Kx → ℝ | ∀ k, 0 ≤ x k} := fun _ ↦ le_rfl
  have hneS : ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsNonnegViolationPrimalFeasible M ξ p.1 p.2}).Nonempty :=
    ⟨_, (0, canonicalViolationSlack M ξ 0),
      isNonnegViolationPrimalFeasible_canonicalViolationSlack M ξ hx0, rfl⟩
  have hbddS : BddBelow ((fun p : (Kx → ℝ) × ViolationSlack M₁ M₂ ↦ p.2.total) ''
      {p | IsNonnegViolationPrimalFeasible M ξ p.1 p.2}) :=
    ⟨0, by rintro _ ⟨⟨x, u⟩, hu, rfl⟩; exact u.total_nonneg hu.2.2.2⟩
  have hneR : ((pointwiseViolation M ξ) '' {x : Kx → ℝ | ∀ k, 0 ≤ x k}).Nonempty :=
    ⟨_, 0, hx0, rfl⟩
  have hbddR : BddBelow ((pointwiseViolation M ξ) '' {x : Kx → ℝ | ∀ k, 0 ≤ x k}) :=
    ⟨0, Set.forall_mem_image.mpr fun x _ ↦ pointwiseViolation_nonneg M ξ x⟩
  refine le_antisymm (le_csInf hneR ?_) (le_csInf hneS ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact csInf_le hbddS ⟨(x, canonicalViolationSlack M ξ x),
      isNonnegViolationPrimalFeasible_canonicalViolationSlack M ξ hx, rfl⟩
  · rintro _ ⟨⟨x, u⟩, hu, rfl⟩
    exact (csInf_le hbddR ⟨x, hu.1, rfl⟩).trans (pointwiseViolation_le_total hu.2)

/-- Nonnegativity `0 ≤ phi M ξ`. -/
theorem phi_nonneg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) : 0 ≤ phi M ξ := by
  rw [phi_eq_sInf_pointwiseViolation]
  exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr (pointwiseViolation_nonneg M ξ))

/-- Nonnegativity `0 ≤ phiNonneg M ξ`. -/
theorem phiNonneg_nonneg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    0 ≤ phiNonneg M ξ := by
  rw [phiNonneg_eq_sInf_pointwiseViolation]
  exact le_csInf ⟨_, 0, fun _ ↦ le_rfl, rfl⟩
    (Set.forall_mem_image.mpr fun x _ ↦ pointwiseViolation_nonneg M ξ x)

/-- Upper bound `phi M ξ ≤ pointwiseViolation M ξ x` for any `x`. -/
theorem phi_le_pointwiseViolation (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (x : Kx → ℝ) :
    phi M ξ ≤ pointwiseViolation M ξ x := by
  rw [phi_eq_sInf_pointwiseViolation]
  exact csInf_le ⟨0, Set.forall_mem_range.mpr (pointwiseViolation_nonneg M ξ)⟩ ⟨x, rfl⟩

/-- Upper bound `phiNonneg M ξ ≤ pointwiseViolation M ξ x` for any `x ≥ 0`. -/
theorem phiNonneg_le_pointwiseViolation (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ)
    {x : Kx → ℝ} (hx : ∀ k, 0 ≤ x k) :
    phiNonneg M ξ ≤ pointwiseViolation M ξ x := by
  rw [phiNonneg_eq_sInf_pointwiseViolation]
  exact csInf_le ⟨0, Set.forall_mem_image.mpr fun y _ ↦ pointwiseViolation_nonneg M ξ y⟩
    ⟨x, hx, rfl⟩

/-- Monotonicity `phi M ξ ≤ phiNonneg M ξ`. -/
theorem phi_le_phiNonneg (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) :
    phi M ξ ≤ phiNonneg M ξ := by
  rw [phiNonneg_eq_sInf_pointwiseViolation]
  exact le_csInf ⟨_, 0, fun _ ↦ le_rfl, rfl⟩ (Set.forall_mem_image.mpr fun x _ ↦
    phi_le_pointwiseViolation M ξ x)

/-- If there exists `x` satisfying all constraints without slack at `ξ`, then `phi M ξ = 0`. -/
theorem phi_eq_zero_of_feasible {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ}
    (h : ∃ x : Kx → ℝ, (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
      ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m) :
    phi M ξ = 0 := by
  obtain ⟨x, hx₁, hx₂⟩ := h
  refine le_antisymm ((phi_le_pointwiseViolation M ξ x).trans_eq ?_) (phi_nonneg M ξ)
  rw [pointwiseViolation_eq]
  simp [fun m ↦ max_eq_left (sub_nonpos.mpr (hx₁ m)),
    fun m ↦ abs_eq_zero.mpr (sub_eq_zero.mpr (hx₂ m))]

/-- If there exists `x ≥ 0` satisfying all constraints without slack at `ξ`, then
`phiNonneg M ξ = 0`. -/
theorem phiNonneg_eq_zero_of_feasible {M : ConstraintMatrices B Kx M₁ M₂} {ξ : B → ℝ}
    (h : ∃ x : Kx → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ m, (M.A₁ *ᵥ x) m ≤ M.h₁ m + (M.H₁ *ᵥ ξ) m) ∧
      ∀ m, (M.A₂ *ᵥ x) m = M.h₂ m + (M.H₂ *ᵥ ξ) m) :
    phiNonneg M ξ = 0 := by
  obtain ⟨x, hx0, hx₁, hx₂⟩ := h
  refine le_antisymm ((phiNonneg_le_pointwiseViolation M ξ hx0).trans_eq ?_) (phiNonneg_nonneg M ξ)
  rw [pointwiseViolation_eq]
  simp [fun m ↦ max_eq_left (sub_nonpos.mpr (hx₁ m)),
    fun m ↦ abs_eq_zero.mpr (sub_eq_zero.mpr (hx₂ m))]

omit [Fintype B] [Fintype Kx] in
/-- Coordinatewise Lipschitz constant `(∑ m, |H₁ m b|) + ∑ m, |H₂ m b|` of `phi` with respect to
coordinate `ξ b`. -/
def coordLipBound (M : ConstraintMatrices B Kx M₁ M₂) (b : B) : ℝ :=
  (∑ m, |M.H₁ m b|) + ∑ m, |M.H₂ m b|

omit [Fintype B] [Fintype Kx] in
lemma coordLipBound_def (M : ConstraintMatrices B Kx M₁ M₂) (b : B) :
    coordLipBound M b = (∑ m, |M.H₁ m b|) + ∑ m, |M.H₂ m b| := rfl

omit [Fintype B] [Fintype Kx] in
@[simp, grind =] lemma coordLipBound_apply (M : ConstraintMatrices B Kx M₁ M₂) (b : B) :
    coordLipBound M b = (∑ m, |M.H₁ m b|) + ∑ m, |M.H₂ m b| := rfl

omit [Fintype B] [Fintype Kx] in
/-- Nonnegativity of `coordLipBound M b`. -/
theorem coordLipBound_nonneg (M : ConstraintMatrices B Kx M₁ M₂) (b : B) :
    0 ≤ coordLipBound M b := by
  rw [coordLipBound_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_mulVec_sub_le {M' : Type*} (H : Matrix M' B ℝ)
    (ξ η : B → ℝ) (m : M') :
    |(H *ᵥ η) m - (H *ᵥ ξ) m| ≤ ∑ b, |H m b| * |ξ b - η b| := by
  calc |(H *ᵥ η) m - (H *ᵥ ξ) m|
      = |∑ b, H m b * (η b - ξ b)| := by
          congr 1; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    _ ≤ ∑ b, |H m b * (η b - ξ b)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, |H m b| * |ξ b - η b| :=
          Finset.sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_sub_comm]

/-- Coordinatewise Lipschitz continuity of `pointwiseViolation M · x`. -/
theorem abs_pointwiseViolation_sub_le (M : ConstraintMatrices B Kx M₁ M₂)
    (ξ η : B → ℝ) (x : Kx → ℝ) :
    |pointwiseViolation M ξ x - pointwiseViolation M η x| ≤
      ∑ b, coordLipBound M b * |ξ b - η b| := by
  rw [pointwiseViolation_eq, pointwiseViolation_eq]
  have hsplit : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ + b₁ - (a₂ + b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| :=
    fun a₁ a₂ b₁ b₂ ↦ by
      rw [show a₁ + b₁ - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]
      exact abs_add_le _ _
  refine (hsplit _ _ _ _).trans ?_
  have h1 : |(∑ m, max 0 ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m))) -
      ∑ m, max 0 ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ η) m))| ≤
      ∑ b, (∑ m, |M.H₁ m b|) * |ξ b - η b| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun m ↦ ∑ b, |M.H₁ m b| * |ξ b - η b|) fun m _ ↦ ?_).trans_eq ?_
    · refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
      rw [show (M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ ξ) m) -
          ((M.A₁ *ᵥ x) m - (M.h₁ m + (M.H₁ *ᵥ η) m)) =
          (M.H₁ *ᵥ η) m - (M.H₁ *ᵥ ξ) m by ring]
      exact abs_mulVec_sub_le M.H₁ ξ η m
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
  have h2 : |(∑ m, |(M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ ξ) m)|) -
      (∑ m, |(M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ η) m)|)| ≤
      ∑ b, (∑ m, |M.H₂ m b|) * |ξ b - η b| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun m ↦ ∑ b, |M.H₂ m b| * |ξ b - η b|) fun m _ ↦ ?_).trans_eq ?_
    · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [show (M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ ξ) m) -
          ((M.A₂ *ᵥ x) m - (M.h₂ m + (M.H₂ *ᵥ η) m)) =
          (M.H₂ *ᵥ η) m - (M.H₂ *ᵥ ξ) m by ring]
      exact abs_mulVec_sub_le M.H₂ ξ η m
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← add_mul, coordLipBound_apply]

/-- Coordinatewise Lipschitz continuity of `phi M`. -/
theorem abs_phi_sub_le (M : ConstraintMatrices B Kx M₁ M₂) (ξ η : B → ℝ) :
    |phi M ξ - phi M η| ≤ ∑ b, coordLipBound M b * |ξ b - η b| := by
  have hle : ∀ u v : B → ℝ, phi M u - phi M v ≤ ∑ b, coordLipBound M b * |u b - v b| := by
    intro u v
    have hsub : phi M u - ∑ b, coordLipBound M b * |u b - v b| ≤ phi M v := by
      rw [phi_eq_sInf_pointwiseViolation M v]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have hdiff := (le_abs_self _).trans (abs_pointwiseViolation_sub_le M u v x)
      linarith [phi_le_pointwiseViolation M u x]
    linarith
  refine abs_le.mpr ⟨?_, hle ξ η⟩
  have hsym := hle η ξ
  have heq : ∑ b, coordLipBound M b * |η b - ξ b| = ∑ b, coordLipBound M b * |ξ b - η b| :=
    Finset.sum_congr rfl fun b _ ↦ by rw [abs_sub_comm]
  linarith

/-- Coordinatewise Lipschitz continuity of `phiNonneg M`. -/
theorem abs_phiNonneg_sub_le (M : ConstraintMatrices B Kx M₁ M₂) (ξ η : B → ℝ) :
    |phiNonneg M ξ - phiNonneg M η| ≤ ∑ b, coordLipBound M b * |ξ b - η b| := by
  have hle : ∀ u v : B → ℝ,
      phiNonneg M u - phiNonneg M v ≤ ∑ b, coordLipBound M b * |u b - v b| := by
    intro u v
    have hsub : phiNonneg M u - ∑ b, coordLipBound M b * |u b - v b| ≤ phiNonneg M v := by
      rw [phiNonneg_eq_sInf_pointwiseViolation M v]
      refine le_csInf ⟨_, 0, fun _ ↦ le_rfl, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hdiff := (le_abs_self _).trans (abs_pointwiseViolation_sub_le M u v x)
      linarith [phiNonneg_le_pointwiseViolation M u hx]
    linarith
  refine abs_le.mpr ⟨?_, hle ξ η⟩
  have hsym := hle η ξ
  have heq : ∑ b, coordLipBound M b * |η b - ξ b| = ∑ b, coordLipBound M b * |ξ b - η b| :=
    Finset.sum_congr rfl fun b _ ↦ by rw [abs_sub_comm]
  linarith

private lemma continuous_of_coordLip {f : (B → ℝ) → ℝ} {L : B → ℝ}
    (hLip : ∀ ξ η : B → ℝ, |f ξ - f η| ≤ ∑ b, L b * |ξ b - η b|) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro η
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ξ ↦ hLip ξ η) ?_
  have hcont : Continuous (fun ξ : B → ℝ ↦ ∑ b, L b * |ξ b - η b|) := by fun_prop
  simpa using (hcont.continuousAt (x := η)).tendsto

/-- Continuity of `phi M` on `B → ℝ`. -/
theorem continuous_phi (M : ConstraintMatrices B Kx M₁ M₂) : Continuous (phi M) :=
  continuous_of_coordLip (abs_phi_sub_le M)

/-- Continuity of `phiNonneg M` on `B → ℝ`. -/
theorem continuous_phiNonneg (M : ConstraintMatrices B Kx M₁ M₂) : Continuous (phiNonneg M) :=
  continuous_of_coordLip (abs_phiNonneg_sub_le M)

omit [Fintype B] in
private lemma coord_sub_abs_le_of_mem_netLoadHyperbox {dBar deltaD : B → ℝ}
    {lam : ℝ} {ξ : B → ℝ} (hξ : ξ ∈ netLoadHyperbox dBar deltaD lam) (b : B) :
    |ξ b - dBar b| ≤ |lam * deltaD b| := by
  rw [mem_netLoadHyperbox_iff] at hξ
  exact (abs_le.mpr ⟨by linarith [(hξ b).1], by linarith [(hξ b).2]⟩).trans
    (le_abs_self (lam * deltaD b))

/-- Explicit uniform upper bound on `phi M ξ` over `netLoadHyperbox dBar deltaD lam`. -/
theorem phi_le_of_mem_netLoadHyperbox (M : ConstraintMatrices B Kx M₁ M₂)
    {dBar deltaD : B → ℝ} {lam : ℝ} {ξ : B → ℝ}
    (hξ : ξ ∈ netLoadHyperbox dBar deltaD lam) :
    phi M ξ ≤ phi M dBar + ∑ b, coordLipBound M b * |lam * deltaD b| := by
  have h1 := (le_abs_self _).trans (abs_phi_sub_le M ξ dBar)
  have h2 : ∑ b, coordLipBound M b * |ξ b - dBar b| ≤
      ∑ b, coordLipBound M b * |lam * deltaD b| :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (coord_sub_abs_le_of_mem_netLoadHyperbox hξ b) (coordLipBound_nonneg M b)
  linarith

/-- Explicit uniform upper bound on `phiNonneg M ξ` over `netLoadHyperbox dBar deltaD lam`. -/
theorem phiNonneg_le_of_mem_netLoadHyperbox (M : ConstraintMatrices B Kx M₁ M₂)
    {dBar deltaD : B → ℝ} {lam : ℝ} {ξ : B → ℝ}
    (hξ : ξ ∈ netLoadHyperbox dBar deltaD lam) :
    phiNonneg M ξ ≤ phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b| := by
  have h1 := (le_abs_self _).trans (abs_phiNonneg_sub_le M ξ dBar)
  have h2 : ∑ b, coordLipBound M b * |ξ b - dBar b| ≤
      ∑ b, coordLipBound M b * |lam * deltaD b| :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (coord_sub_abs_le_of_mem_netLoadHyperbox hξ b) (coordLipBound_nonneg M b)
  linarith

/-- Boundedness above of `phi M '' netLoadHyperbox dBar deltaD lam`. -/
theorem bddAbove_phi_netLoadHyperbox (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    BddAbove (phi M '' netLoadHyperbox dBar deltaD lam) :=
  ⟨phi M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|,
    Set.forall_mem_image.mpr fun _ hξ ↦ phi_le_of_mem_netLoadHyperbox M hξ⟩

/-- Boundedness above of `phiNonneg M '' netLoadHyperbox dBar deltaD lam`. -/
theorem bddAbove_phiNonneg_netLoadHyperbox (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    BddAbove (phiNonneg M '' netLoadHyperbox dBar deltaD lam) :=
  ⟨phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|,
    Set.forall_mem_image.mpr fun _ hξ ↦ phiNonneg_le_of_mem_netLoadHyperbox M hξ⟩

/-- Integrability of `phi M` with respect to every probability measure in
`Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar`. -/
theorem integrable_phi_of_mem_meanAmbiguitySet (M : ConstraintMatrices B Kx M₁ M₂)
    {dBar deltaD : B → ℝ} {lam : ℝ} {P : Measure (B → ℝ)}
    (hP : P ∈ Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar) :
    Integrable (phi M) P := by
  have : IsProbabilityMeasure P := hP.1
  refine Optimization.integrable_of_boundedOn_support hP.2.1
    (continuous_phi M).aestronglyMeasurable
    (C := phi M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|) fun ξ hξ ↦ ?_
  rw [abs_of_nonneg (phi_nonneg M ξ)]
  exact phi_le_of_mem_netLoadHyperbox M hξ

/-- Integrability of `phiNonneg M` with respect to every probability measure in
`Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar`. -/
theorem integrable_phiNonneg_of_mem_meanAmbiguitySet (M : ConstraintMatrices B Kx M₁ M₂)
    {dBar deltaD : B → ℝ} {lam : ℝ} {P : Measure (B → ℝ)}
    (hP : P ∈ Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar) :
    Integrable (phiNonneg M) P := by
  have : IsProbabilityMeasure P := hP.1
  refine Optimization.integrable_of_boundedOn_support hP.2.1
    (continuous_phiNonneg M).aestronglyMeasurable
    (C := phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|) fun ξ hξ ↦ ?_
  rw [abs_of_nonneg (phiNonneg_nonneg M ξ)]
  exact phiNonneg_le_of_mem_netLoadHyperbox M hξ

/-- Deterministic flexibility feasibility at level `lam ∈ [0, 1]`:
`sSup (phi M '' netLoadHyperbox dBar deltaD lam) ≤ 0`. -/
def IsDetFlexFeasible (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phi M '' netLoadHyperbox dBar deltaD lam) ≤ 0

lemma isDetFlexFeasible_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (lam : ℝ) :
    IsDetFlexFeasible M dBar deltaD lam =
      (lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phi M '' netLoadHyperbox dBar deltaD lam) ≤ 0) := rfl

@[simp, grind =] lemma isDetFlexFeasible_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} :
    IsDetFlexFeasible M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phi M '' netLoadHyperbox dBar deltaD lam) ≤ 0 := Iff.rfl

/-- Under nonnegative deviation bounds `0 ≤ deltaD`, deterministic flexibility feasibility at `lam`
is equivalent to `lam ∈ [0, 1]` and `phi M ξ = 0` for all `ξ ∈ netLoadHyperbox dBar deltaD lam`. -/
theorem isDetFlexFeasible_iff_forall_eq_zero {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsDetFlexFeasible M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, phi M ξ = 0 := by
  rw [isDetFlexFeasible_iff]
  refine and_congr_right fun hlam ↦ ?_
  have hne : (phi M '' netLoadHyperbox dBar deltaD lam).Nonempty :=
    ⟨phi M dBar, dBar, center_mem_netLoadHyperbox hlam.1 hdelta, rfl⟩
  refine ⟨fun hsup ξ hξ ↦ le_antisymm
      ((le_csSup (bddAbove_phi_netLoadHyperbox M dBar deltaD lam) ⟨ξ, hξ, rfl⟩).trans hsup)
      (phi_nonneg M ξ),
    fun hzero ↦ csSup_le hne (Set.forall_mem_image.mpr fun ξ hξ ↦ (hzero ξ hξ).le)⟩

/-- Optimal deterministic flexibility index `sup {lam | IsDetFlexFeasible M dBar deltaD lam}`. -/
noncomputable def detFlexOpt (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) : ℝ :=
  sSup {lam : ℝ | IsDetFlexFeasible M dBar deltaD lam}

lemma detFlexOpt_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) :
    detFlexOpt M dBar deltaD = sSup {lam : ℝ | IsDetFlexFeasible M dBar deltaD lam} := rfl

/-- Deterministic flexibility feasibility for sign-constrained `x ≥ 0`. -/
def IsDetFlexFeasibleNonneg (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phiNonneg M '' netLoadHyperbox dBar deltaD lam) ≤ 0

lemma isDetFlexFeasibleNonneg_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (lam : ℝ) :
    IsDetFlexFeasibleNonneg M dBar deltaD lam =
      (lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phiNonneg M '' netLoadHyperbox dBar deltaD lam) ≤ 0) :=
  rfl

@[simp, grind =] lemma isDetFlexFeasibleNonneg_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} :
    IsDetFlexFeasibleNonneg M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ sSup (phiNonneg M '' netLoadHyperbox dBar deltaD lam) ≤ 0 :=
  Iff.rfl

/-- Characterization of `IsDetFlexFeasibleNonneg` as zero violation everywhere on `U(λ)`. -/
theorem isDetFlexFeasibleNonneg_iff_forall_eq_zero {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b) :
    IsDetFlexFeasibleNonneg M dBar deltaD lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ ξ ∈ netLoadHyperbox dBar deltaD lam, phiNonneg M ξ = 0 := by
  rw [isDetFlexFeasibleNonneg_iff]
  refine and_congr_right fun hlam ↦ ?_
  have hne : (phiNonneg M '' netLoadHyperbox dBar deltaD lam).Nonempty :=
    ⟨phiNonneg M dBar, dBar, center_mem_netLoadHyperbox hlam.1 hdelta, rfl⟩
  refine ⟨fun hsup ξ hξ ↦ le_antisymm
      ((le_csSup (bddAbove_phiNonneg_netLoadHyperbox M dBar deltaD lam) ⟨ξ, hξ, rfl⟩).trans hsup)
      (phiNonneg_nonneg M ξ),
    fun hzero ↦ csSup_le hne (Set.forall_mem_image.mpr fun ξ hξ ↦ (hzero ξ hξ).le)⟩

/-- Optimal deterministic flexibility index for `x ≥ 0`. -/
noncomputable def detFlexOptNonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) : ℝ :=
  sSup {lam : ℝ | IsDetFlexFeasibleNonneg M dBar deltaD lam}

lemma detFlexOptNonneg_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) :
    detFlexOptNonneg M dBar deltaD =
      sSup {lam : ℝ | IsDetFlexFeasibleNonneg M dBar deltaD lam} := rfl

/-- Deterministic flexibility feasibility with `x ≥ 0` implies unrestricted deterministic
flexibility feasibility when `0 ≤ deltaD`. -/
theorem IsDetFlexFeasibleNonneg.isDetFlexFeasible {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b)
    (h : IsDetFlexFeasibleNonneg M dBar deltaD lam) :
    IsDetFlexFeasible M dBar deltaD lam := by
  rw [isDetFlexFeasibleNonneg_iff_forall_eq_zero hdelta] at h
  rw [isDetFlexFeasible_iff_forall_eq_zero hdelta]
  exact ⟨h.1, fun ξ hξ ↦ le_antisymm ((phi_le_phiNonneg M ξ).trans_eq (h.2 ξ hξ)) (phi_nonneg M ξ)⟩

end InnerLP

end ViolationLP

/-! ### 3. Stochastic DRO Model, Dual LP, MILP Subproblem, and Master Cuts -/

section StochasticDRO

/-- Equality-mean moment ambiguity set `D(λ)` supported on `netLoadHyperbox dBar deltaD lam`
with mean vector `dBar` (Eq. `(4)`). -/
def droAmbiguitySet {B : Type*} (dBar deltaD : B → ℝ) (lam : ℝ) : Set (Measure (B → ℝ)) :=
  Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar

lemma droAmbiguitySet_def {B : Type*} (dBar deltaD : B → ℝ) (lam : ℝ) :
    droAmbiguitySet dBar deltaD lam =
      Optimization.meanAmbiguitySet (netLoadHyperbox dBar deltaD lam) dBar := rfl

@[simp, grind =] lemma mem_droAmbiguitySet_iff {B : Type*} {dBar deltaD : B → ℝ} {lam : ℝ}
    {P : Measure (B → ℝ)} :
    P ∈ droAmbiguitySet dBar deltaD lam ↔
      IsProbabilityMeasure P ∧ P (netLoadHyperbox dBar deltaD lam)ᶜ = 0 ∧
        (∀ b, Integrable (fun ξ ↦ ξ b) P) ∧ ∀ b, (∫ ξ, ξ b ∂P) = dBar b := by
  rw [droAmbiguitySet_def, Optimization.mem_meanAmbiguitySet_iff]

/-- Point-mass Dirac measure at `dBar` belongs to `droAmbiguitySet dBar deltaD lam` when
`0 ≤ lam` and `0 ≤ deltaD`. -/
theorem dirac_mem_droAmbiguitySet {B : Type*} [Countable B] {dBar deltaD : B → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    Measure.dirac dBar ∈ droAmbiguitySet dBar deltaD lam :=
  Optimization.dirac_self_mem_meanAmbiguitySet (center_mem_netLoadHyperbox hlam hdelta)

section DroFlex

variable {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype Kx] [Fintype M₁] [Fintype M₂]

/-- Worst-case expected violation `sup_{P ∈ D(λ)} E_P[φ(ξ)]` for unrestricted `x`. -/
noncomputable def worstCaseExpectedViolation (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun P ↦ ∫ ξ, phi M ξ ∂P) '' droAmbiguitySet dBar deltaD lam)

lemma worstCaseExpectedViolation_def (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    worstCaseExpectedViolation M dBar deltaD lam =
      sSup ((fun P ↦ ∫ ξ, phi M ξ ∂P) '' droAmbiguitySet dBar deltaD lam) := rfl

/-- Worst-case expected violation `sup_{P ∈ D(λ)} E_P[φ₊(ξ)]` for sign-constrained `x ≥ 0`. -/
noncomputable def worstCaseExpectedViolationNonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun P ↦ ∫ ξ, phiNonneg M ξ ∂P) '' droAmbiguitySet dBar deltaD lam)

lemma worstCaseExpectedViolationNonneg_def (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) :
    worstCaseExpectedViolationNonneg M dBar deltaD lam =
      sSup ((fun P ↦ ∫ ξ, phiNonneg M ξ ∂P) '' droAmbiguitySet dBar deltaD lam) := rfl

/-- Upper bound `worstCaseExpectedViolation ≤ worstCaseExpectedViolationNonneg`. -/
theorem worstCaseExpectedViolation_le_nonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (hdelta : ∀ b, 0 ≤ deltaD b) :
    worstCaseExpectedViolation M dBar deltaD lam ≤
      worstCaseExpectedViolationNonneg M dBar deltaD lam := by
  rw [worstCaseExpectedViolation_def, worstCaseExpectedViolationNonneg_def]
  have hne : ((fun P ↦ ∫ ξ, phi M ξ ∂P) '' droAmbiguitySet dBar deltaD lam).Nonempty :=
    ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hlam hdelta, rfl⟩
  have hbdd : BddAbove ((fun P ↦ ∫ ξ, phiNonneg M ξ ∂P) '' droAmbiguitySet dBar deltaD lam) := by
    refine ⟨phiNonneg M dBar + ∑ b, coordLipBound M b * |lam * deltaD b|,
      Set.forall_mem_image.mpr fun P hP ↦ ?_⟩
    exact (Optimization.integral_le_sSup_of_mem_meanAmbiguitySet hP
      (integrable_phiNonneg_of_mem_meanAmbiguitySet M hP)
      (bddAbove_phiNonneg_netLoadHyperbox M dBar deltaD lam)).trans
      (csSup_le ⟨_, dBar, center_mem_netLoadHyperbox hlam hdelta, rfl⟩
        (Set.forall_mem_image.mpr fun _ hξ ↦ phiNonneg_le_of_mem_netLoadHyperbox M hξ))
  refine csSup_le hne ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (integral_mono (integrable_phi_of_mem_meanAmbiguitySet M hP)
    (integrable_phiNonneg_of_mem_meanAmbiguitySet M hP) (phi_le_phiNonneg M)).trans
    (le_csSup hbdd ⟨P, hP, rfl⟩)

/-- Stochastic DRO flexibility feasibility at level `lam ∈ [0, 1]` and tolerance `beta`
(Eq. `(5)`): `worstCaseExpectedViolation M dBar deltaD lam ≤ beta`. -/
def IsStoFlexFeasible (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolation M dBar deltaD lam ≤ beta

lemma isStoFlexFeasible_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta lam : ℝ) : IsStoFlexFeasible M dBar deltaD beta lam =
      (lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolation M dBar deltaD lam ≤ beta) := rfl

@[simp, grind =] lemma isStoFlexFeasible_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} : IsStoFlexFeasible M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolation M dBar deltaD lam ≤ beta := Iff.rfl

/-- Stochastic DRO flexibility feasibility for sign-constrained `x ≥ 0`. -/
def IsStoFlexFeasibleNonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolationNonneg M dBar deltaD lam ≤ beta

lemma isStoFlexFeasibleNonneg_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta lam : ℝ) : IsStoFlexFeasibleNonneg M dBar deltaD beta lam =
      (lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolationNonneg M dBar deltaD lam ≤ beta) := rfl

@[simp, grind =] lemma isStoFlexFeasibleNonneg_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} : IsStoFlexFeasibleNonneg M dBar deltaD beta lam ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ worstCaseExpectedViolationNonneg M dBar deltaD lam ≤ beta := Iff.rfl

/-- Optimal stochastic flexibility index `sup {lam | IsStoFlexFeasible M dBar deltaD beta lam}`
for unrestricted `x`. -/
noncomputable def stoFlexOpt (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) : ℝ :=
  sSup {lam : ℝ | IsStoFlexFeasible M dBar deltaD beta lam}

lemma stoFlexOpt_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (beta : ℝ) :
    stoFlexOpt M dBar deltaD beta = sSup {lam : ℝ | IsStoFlexFeasible M dBar deltaD beta lam} :=
  rfl

/-- Optimal stochastic flexibility index for sign-constrained `x ≥ 0`. -/
noncomputable def stoFlexOptNonneg (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (beta : ℝ) : ℝ :=
  sSup {lam : ℝ | IsStoFlexFeasibleNonneg M dBar deltaD beta lam}

lemma stoFlexOptNonneg_def (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta : ℝ) : stoFlexOptNonneg M dBar deltaD beta =
      sSup {lam : ℝ | IsStoFlexFeasibleNonneg M dBar deltaD beta lam} := rfl

/-- When `0 ≤ beta`, every deterministic-feasible `lam` is also stochastic-feasible. -/
theorem IsDetFlexFeasible.isStoFlexFeasible {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta lam : ℝ} (hdelta : ∀ b, 0 ≤ deltaD b)
    (hbeta : 0 ≤ beta) (hdet : IsDetFlexFeasible M dBar deltaD lam) :
    IsStoFlexFeasible M dBar deltaD beta lam := by
  rw [isDetFlexFeasible_iff_forall_eq_zero hdelta] at hdet
  refine ⟨hdet.1, ?_⟩
  rw [worstCaseExpectedViolation_def]
  refine csSup_le ⟨_, Measure.dirac dBar, dirac_mem_droAmbiguitySet hdet.1.1 hdelta, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  dsimp only
  have hae : phi M =ᵐ[P] 0 := (ae_iff.mpr hP.2.1).mono fun ξ hξ ↦ hdet.2 ξ hξ
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
  exact hbeta

end DroFlex

/-- Dual objective `(h₁ + H₁ ξ)ᵀ μ + (h₂ + H₂ ξ)ᵀ ν` of the inner violation LP (Eq. `(9a)`). -/
def dualMasObj {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) : ℝ :=
  (M.h₁ + M.H₁ *ᵥ ξ) ⬝ᵥ μ + (M.h₂ + M.H₂ *ᵥ ξ) ⬝ᵥ ν

lemma dualMasObj_def {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    dualMasObj M ξ μ ν = (M.h₁ + M.H₁ *ᵥ ξ) ⬝ᵥ μ + (M.h₂ + M.H₂ *ᵥ ξ) ⬝ᵥ ν := rfl

@[simp, grind =] lemma dualMasObj_apply {B Kx M₁ M₂ : Type*} [Fintype B] [Fintype M₁]
    [Fintype M₂] (M : ConstraintMatrices B Kx M₁ M₂) (ξ : B → ℝ) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    dualMasObj M ξ μ ν = (M.h₁ + M.H₁ *ᵥ ξ) ⬝ᵥ μ + (M.h₂ + M.H₂ *ᵥ ξ) ⬝ᵥ ν := rfl

/-- Literal printed dual feasibility from Eqs. `(9b)–(9c)` (`A₁ᵀ μ + A₂ᵀ ν ≤ 0`, corresponding to
sign-constrained primal `x ≥ 0`). -/
def IsDualMasFeasibleLiteral {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ) : Prop :=
  (∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k ≤ 0) ∧
    (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1

lemma isDualMasFeasibleLiteral_def {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    IsDualMasFeasibleLiteral M μ ν = ((∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k ≤ 0) ∧
      (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1) := rfl

@[simp, grind =] lemma isDualMasFeasibleLiteral_iff {B Kx M₁ M₂ : Type*} [Fintype M₁]
    [Fintype M₂] {M : ConstraintMatrices B Kx M₁ M₂} {μ : M₁ → ℝ} {ν : M₂ → ℝ} :
    IsDualMasFeasibleLiteral M μ ν ↔ (∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k ≤ 0) ∧
      (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Exact dual feasibility for unrestricted primal `x` (`A₁ᵀ μ + A₂ᵀ ν = 0`). -/
def IsDualMasFeasibleEq {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ) : Prop :=
  (∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k = 0) ∧
    (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1

lemma isDualMasFeasibleEq_def {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (μ : M₁ → ℝ) (ν : M₂ → ℝ) :
    IsDualMasFeasibleEq M μ ν = ((∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k = 0) ∧
      (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1) := rfl

@[simp, grind =] lemma isDualMasFeasibleEq_iff {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {μ : M₁ → ℝ} {ν : M₂ → ℝ} :
    IsDualMasFeasibleEq M μ ν ↔ (∀ k, (M.A₁ᵀ *ᵥ μ) k + (M.A₂ᵀ *ᵥ ν) k = 0) ∧
      (∀ m, μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ ∀ m, ν m ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Zero dual multipliers `(0, 0)` satisfy `IsDualMasFeasibleEq`. -/
theorem isDualMasFeasibleEq_zero {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) : IsDualMasFeasibleEq M 0 0 := by
  simp only [isDualMasFeasibleEq_iff, Matrix.mulVec_zero, Pi.zero_apply, add_zero,
    Set.mem_Icc, Left.neg_nonpos_iff, zero_le_one, le_refl, and_self, implies_true]

/-- Every `IsDualMasFeasibleEq` pair satisfies `IsDualMasFeasibleLiteral`. -/
theorem IsDualMasFeasibleEq.isDualMasFeasibleLiteral {B Kx M₁ M₂ : Type*} [Fintype M₁]
    [Fintype M₂] {M : ConstraintMatrices B Kx M₁ M₂} {μ : M₁ → ℝ} {ν : M₂ → ℝ}
    (h : IsDualMasFeasibleEq M μ ν) : IsDualMasFeasibleLiteral M μ ν :=
  ⟨fun k ↦ (h.1 k).le, h.2.1, h.2.2⟩

/-- Zero dual multipliers `(0, 0)` satisfy `IsDualMasFeasibleLiteral`. -/
theorem isDualMasFeasibleLiteral_zero {B Kx M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) : IsDualMasFeasibleLiteral M 0 0 :=
  (isDualMasFeasibleEq_zero M).isDualMasFeasibleLiteral

/-- Decision variables of the MILP subproblem `(11)` (`z⁺`, `z⁻`, `μ`, `νᵃ`, `νᵇ`, and
Glover linearization variables `μHat⁺`, `μHat⁻`, `νHatᵃ⁺`, `νHatᵃ⁻`, `νHatᵇ⁺`, `νHatᵇ⁻`). -/
@[ext]
structure MilpSubproblemVars (B M₁ M₂ : Type*) where
  /-- Positive hyperbox vertex direction indicator `z⁺`. -/
  zPos : B → ℝ
  /-- Negative hyperbox vertex direction indicator `z⁻`. -/
  zNeg : B → ℝ
  /-- Inequality dual variable `μ ∈ [-1, 0]^{M₁}`. -/
  μ : M₁ → ℝ
  /-- Nonpositive component `νᵃ ∈ [-1, 0]^{M₂}` of equality dual `ν = νᵃ - νᵇ`. -/
  νa : M₂ → ℝ
  /-- Nonpositive component `νᵇ ∈ [-1, 0]^{M₂}` of equality dual `ν = νᵃ - νᵇ`. -/
  νb : M₂ → ℝ
  /-- Glover linearization variable for `z⁺_b * μ_m`. -/
  μHatPos : B → M₁ → ℝ
  /-- Glover linearization variable for `z⁻_b * μ_m`. -/
  μHatNeg : B → M₁ → ℝ
  /-- Glover linearization variable for `z⁺_b * νᵃ_m`. -/
  νHatAPos : B → M₂ → ℝ
  /-- Glover linearization variable for `z⁻_b * νᵃ_m`. -/
  νHatANeg : B → M₂ → ℝ
  /-- Glover linearization variable for `z⁺_b * νᵇ_m`. -/
  νHatBPos : B → M₂ → ℝ
  /-- Glover linearization variable for `z⁻_b * νᵇ_m`. -/
  νHatBNeg : B → M₂ → ℝ

/-- Reconstructed signed equality dual multiplier `ν = νᵃ - νᵇ` from `MilpSubproblemVars`. -/
def MilpSubproblemVars.ν {B M₁ M₂ : Type*} (v : MilpSubproblemVars B M₁ M₂) : M₂ → ℝ :=
  v.νa - v.νb

lemma MilpSubproblemVars.ν_def {B M₁ M₂ : Type*} (v : MilpSubproblemVars B M₁ M₂) :
    v.ν = v.νa - v.νb := rfl

@[simp, grind =] lemma MilpSubproblemVars.ν_apply {B M₁ M₂ : Type*}
    (v : MilpSubproblemVars B M₁ M₂) (m : M₂) : v.ν m = v.νa m - v.νb m := rfl

/-- Linearization and binary direction constraints `(11c)–(11e)` of the MILP subproblem `(11)`. -/
def IsMilpLinearCons {B M₁ M₂ : Type*} (v : MilpSubproblemVars B M₁ M₂) : Prop :=
  (∀ m, v.μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ (∀ m, v.νa m ∈ Set.Icc (-1 : ℝ) 0) ∧
    (∀ m, v.νb m ∈ Set.Icc (-1 : ℝ) 0) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.μ m) (v.μHatPos b m)) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.μ m) (v.μHatNeg b m)) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νa m) (v.νHatAPos b m)) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νa m) (v.νHatANeg b m)) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νb m) (v.νHatBPos b m)) ∧
    (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νb m) (v.νHatBNeg b m)) ∧
    Optimization.IsBinaryDirPair v.zPos v.zNeg

@[simp, grind =] lemma isMilpLinearCons_iff {B M₁ M₂ : Type*}
    {v : MilpSubproblemVars B M₁ M₂} :
    IsMilpLinearCons v ↔
      (∀ m, v.μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ (∀ m, v.νa m ∈ Set.Icc (-1 : ℝ) 0) ∧
        (∀ m, v.νb m ∈ Set.Icc (-1 : ℝ) 0) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.μ m) (v.μHatPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.μ m) (v.μHatNeg b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νa m) (v.νHatAPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νa m) (v.νHatANeg b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νb m) (v.νHatBPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νb m) (v.νHatBNeg b m)) ∧
        Optimization.IsBinaryDirPair v.zPos v.zNeg := Iff.rfl

lemma isMilpLinearCons_def {B M₁ M₂ : Type*} (v : MilpSubproblemVars B M₁ M₂) :
    IsMilpLinearCons v =
      ((∀ m, v.μ m ∈ Set.Icc (-1 : ℝ) 0) ∧ (∀ m, v.νa m ∈ Set.Icc (-1 : ℝ) 0) ∧
        (∀ m, v.νb m ∈ Set.Icc (-1 : ℝ) 0) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.μ m) (v.μHatPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.μ m) (v.μHatNeg b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νa m) (v.νHatAPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νa m) (v.νHatANeg b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zPos b) (v.νb m) (v.νHatBPos b m)) ∧
        (∀ b m, Optimization.IsBinaryNonposProd (v.zNeg b) (v.νb m) (v.νHatBNeg b m)) ∧
        Optimization.IsBinaryDirPair v.zPos v.zNeg) := rfl

section MilpAndMaster

variable {B Kx M₁ M₂ : Type*}

/-- MILP subproblem feasibility using the literal inequality `A₁ᵀ μ + A₂ᵀ ν ≤ 0` (`(9b)`). -/
def IsMilpSubproblemFeasibleLiteral [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (v : MilpSubproblemVars B M₁ M₂) : Prop :=
  (∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k ≤ 0) ∧ IsMilpLinearCons v

lemma isMilpSubproblemFeasibleLiteral_def [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (v : MilpSubproblemVars B M₁ M₂) :
    IsMilpSubproblemFeasibleLiteral M v =
      ((∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k ≤ 0) ∧ IsMilpLinearCons v) := rfl

@[simp, grind =] lemma isMilpSubproblemFeasibleLiteral_iff [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {v : MilpSubproblemVars B M₁ M₂} :
    IsMilpSubproblemFeasibleLiteral M v ↔
      (∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k ≤ 0) ∧ IsMilpLinearCons v := Iff.rfl

/-- MILP subproblem feasibility using the exact equality `A₁ᵀ μ + A₂ᵀ ν = 0` for
unrestricted primal `x`. -/
def IsMilpSubproblemFeasibleEq [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (v : MilpSubproblemVars B M₁ M₂) : Prop :=
  (∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k = 0) ∧ IsMilpLinearCons v

lemma isMilpSubproblemFeasibleEq_def [Fintype M₁] [Fintype M₂]
    (M : ConstraintMatrices B Kx M₁ M₂) (v : MilpSubproblemVars B M₁ M₂) :
    IsMilpSubproblemFeasibleEq M v =
      ((∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k = 0) ∧ IsMilpLinearCons v) := rfl

@[simp, grind =] lemma isMilpSubproblemFeasibleEq_iff [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {v : MilpSubproblemVars B M₁ M₂} :
    IsMilpSubproblemFeasibleEq M v ↔
      (∀ k, (M.A₁ᵀ *ᵥ v.μ) k + (M.A₂ᵀ *ᵥ v.ν) k = 0) ∧ IsMilpLinearCons v := Iff.rfl

/-- Any `IsMilpSubproblemFeasibleEq` tuple induces an `IsDualMasFeasibleEq` dual pair. -/
theorem IsMilpSubproblemFeasibleEq.isDualMasFeasibleEq [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {v : MilpSubproblemVars B M₁ M₂}
    (hv : IsMilpSubproblemFeasibleEq M v) : IsDualMasFeasibleEq M v.μ v.ν :=
  ⟨hv.1, hv.2.1, fun m ↦ Optimization.mem_Icc_neg_one_one_iff_exists_nonpos_sub.mpr
    ⟨v.νa m, hv.2.2.1 m, v.νb m, hv.2.2.2.1 m, rfl⟩⟩

/-- Any `IsMilpSubproblemFeasibleLiteral` tuple induces an `IsDualMasFeasibleLiteral` dual
pair. -/
theorem IsMilpSubproblemFeasibleLiteral.isDualMasFeasibleLiteral [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {v : MilpSubproblemVars B M₁ M₂}
    (hv : IsMilpSubproblemFeasibleLiteral M v) : IsDualMasFeasibleLiteral M v.μ v.ν :=
  ⟨hv.1, hv.2.1, fun m ↦ Optimization.mem_Icc_neg_one_one_iff_exists_nonpos_sub.mpr
    ⟨v.νa m, hv.2.2.1 m, v.νb m, hv.2.2.2.1 m, rfl⟩⟩

/-- Every `IsMilpSubproblemFeasibleEq` tuple satisfies `IsMilpSubproblemFeasibleLiteral`. -/
theorem IsMilpSubproblemFeasibleEq.isMilpSubproblemFeasibleLiteral [Fintype M₁] [Fintype M₂]
    {M : ConstraintMatrices B Kx M₁ M₂} {v : MilpSubproblemVars B M₁ M₂}
    (hv : IsMilpSubproblemFeasibleEq M v) : IsMilpSubproblemFeasibleLiteral M v :=
  ⟨fun k ↦ (hv.1 k).le, hv.2⟩

variable [Fintype B] [Fintype M₁] [Fintype M₂]

/-- MILP subproblem objective `ψ(λ, γ, v)` from Eq. `(11a)`. -/
def milpSubproblemObj (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ)
    (γ : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) : ℝ :=
  M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
    (∑ b, ∑ m, (dBar b * M.H₁ m b * v.μ m +
      lam * deltaD b * M.H₁ m b * v.μHatPos b m -
      lam * deltaD b * M.H₁ m b * v.μHatNeg b m)) +
    (∑ b, ∑ m, (dBar b * M.H₂ m b * (v.νa m - v.νb m) +
      lam * deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
      lam * deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))) -
    ∑ b, (dBar b * γ b + lam * deltaD b * γ b * v.zPos b -
      lam * deltaD b * γ b * v.zNeg b)

@[simp, grind =] lemma milpSubproblemObj_apply (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) :
    milpSubproblemObj M dBar deltaD lam γ v = M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
      (∑ b, ∑ m, (dBar b * M.H₁ m b * v.μ m + lam * deltaD b * M.H₁ m b * v.μHatPos b m -
        lam * deltaD b * M.H₁ m b * v.μHatNeg b m)) +
      (∑ b, ∑ m, (dBar b * M.H₂ m b * (v.νa m - v.νb m) +
        lam * deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
        lam * deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))) -
      ∑ b, (dBar b * γ b + lam * deltaD b * γ b * v.zPos b -
        lam * deltaD b * γ b * v.zNeg b) := rfl

/-- Left-hand side of the bilinear feasibility cut `(13b)` (`dBarᵀ γ + ψ(λ, γ, v)`). -/
def feasibilityCutLhs (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ)
    (γ : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) : ℝ :=
  (∑ b, ((∑ m, (deltaD b * M.H₁ m b * v.μHatPos b m - deltaD b * M.H₁ m b * v.μHatNeg b m)) +
    (∑ m, (deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
      deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))) -
    (deltaD b * v.zPos b - deltaD b * v.zNeg b) * γ b)) * lam +
  M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
  ∑ b, ((∑ m, dBar b * M.H₁ m b * v.μ m) + ∑ m, dBar b * M.H₂ m b * (v.νa m - v.νb m))

@[simp, grind =] lemma feasibilityCutLhs_apply (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) :
    feasibilityCutLhs M dBar deltaD lam γ v =
      (∑ b, ((∑ m, (deltaD b * M.H₁ m b * v.μHatPos b m - deltaD b * M.H₁ m b * v.μHatNeg b m)) +
        (∑ m, (deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
          deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))) -
        (deltaD b * v.zPos b - deltaD b * v.zNeg b) * γ b)) * lam +
      M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
      ∑ b, ((∑ m, dBar b * M.H₁ m b * v.μ m) + ∑ m, dBar b * M.H₂ m b * (v.νa m - v.νb m)) := rfl

/-- Algebraic identity equating the bilinear feasibility cut `(13b)` and the subproblem check
`dBar ⬝ᵥ γ + milpSubproblemObj M dBar deltaD lam γ v` from `(12)`. -/
theorem feasibilityCutLhs_eq_dotProduct_add_milpSubproblemObj
    (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ) (γ : B → ℝ)
    (v : MilpSubproblemVars B M₁ M₂) :
    feasibilityCutLhs M dBar deltaD lam γ v =
      dBar ⬝ᵥ γ + milpSubproblemObj M dBar deltaD lam γ v := by
  simp only [feasibilityCutLhs_apply, milpSubproblemObj_apply, dotProduct]
  have h1 : (∑ b, ∑ m, (dBar b * M.H₁ m b * v.μ m + lam * deltaD b * M.H₁ m b * v.μHatPos b m -
      lam * deltaD b * M.H₁ m b * v.μHatNeg b m)) = (∑ b, ∑ m, dBar b * M.H₁ m b * v.μ m) +
      lam * ∑ b, ∑ m,
        (deltaD b * M.H₁ m b * v.μHatPos b m - deltaD b * M.H₁ m b * v.μHatNeg b m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 : (∑ b, ∑ m, (dBar b * M.H₂ m b * (v.νa m - v.νb m) +
      lam * deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
      lam * deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))) =
      (∑ b, ∑ m, dBar b * M.H₂ m b * (v.νa m - v.νb m)) + lam * ∑ b, ∑ m,
        (deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
          deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h3 : (∑ b, (dBar b * γ b + lam * deltaD b * γ b * v.zPos b -
      lam * deltaD b * γ b * v.zNeg b)) = (∑ b, dBar b * γ b) +
        lam * ∑ b, (deltaD b * v.zPos b - deltaD b * v.zNeg b) * γ b := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1, h2, h3]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Linearized McCormick master feasibility cut left-hand side obtaining `(13b)` with each
bilinear term `lam * γ b` substituted by `w b` (line 205). -/
def mcCormickCutLhs (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ) (lam : ℝ)
    (w : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) : ℝ :=
  (∑ b, ((∑ m, (deltaD b * M.H₁ m b * v.μHatPos b m - deltaD b * M.H₁ m b * v.μHatNeg b m)) +
    (∑ m, (deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
      deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))))) * lam -
  (∑ b, (deltaD b * v.zPos b - deltaD b * v.zNeg b) * w b) +
  M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
  ∑ b, ((∑ m, dBar b * M.H₁ m b * v.μ m) + ∑ m, dBar b * M.H₂ m b * (v.νa m - v.νb m))

@[simp, grind =] lemma mcCormickCutLhs_apply (M : ConstraintMatrices B Kx M₁ M₂)
    (dBar deltaD : B → ℝ) (lam : ℝ) (w : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) :
    mcCormickCutLhs M dBar deltaD lam w v =
      (∑ b, ((∑ m, (deltaD b * M.H₁ m b * v.μHatPos b m - deltaD b * M.H₁ m b * v.μHatNeg b m)) +
        (∑ m, (deltaD b * M.H₂ m b * (v.νHatAPos b m - v.νHatBPos b m) -
          deltaD b * M.H₂ m b * (v.νHatANeg b m - v.νHatBNeg b m))))) * lam -
      (∑ b, (deltaD b * v.zPos b - deltaD b * v.zNeg b) * w b) +
      M.h₁ ⬝ᵥ v.μ + M.h₂ ⬝ᵥ v.ν +
      ∑ b, ((∑ m, dBar b * M.H₁ m b * v.μ m) + ∑ m, dBar b * M.H₂ m b * (v.νa m - v.νb m)) := rfl

/-- When `w = lam • γ`, `mcCormickCutLhs` equals `feasibilityCutLhs`. -/
theorem mcCormickCutLhs_smul (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (lam : ℝ) (γ : B → ℝ) (v : MilpSubproblemVars B M₁ M₂) :
    mcCormickCutLhs M dBar deltaD lam (lam • γ) v =
      feasibilityCutLhs M dBar deltaD lam γ v := by
  simp only [mcCormickCutLhs_apply, feasibilityCutLhs_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ b, (deltaD b * v.zPos b - deltaD b * v.zNeg b) * (lam * γ b)) =
      (∑ b, (deltaD b * v.zPos b - deltaD b * v.zNeg b) * γ b) * lam := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Feasibility of `(lam, γ)` in the bilinear master problem `(13)` with bounded `γ ∈ [-K, K]^B`
and cut set `cuts`. -/
def IsBilinearMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) (lam : ℝ) (γ : B → ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ b, γ b ∈ Set.Icc (-K) K) ∧
    ∀ v ∈ cuts, feasibilityCutLhs M dBar deltaD lam γ v ≤ beta

@[simp, grind =] lemma isBilinearMasterFeasible_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    {lam : ℝ} {γ : B → ℝ} :
    IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        ∀ v ∈ cuts, feasibilityCutLhs M dBar deltaD lam γ v ≤ beta := Iff.rfl

/-- Feasibility of `(lam, γ, w)` in the McCormick-relaxed master problem `(13)–(14)`. -/
def IsMcCormickMasterFeasible (M : ConstraintMatrices B Kx M₁ M₂) (dBar deltaD : B → ℝ)
    (beta K : ℝ) (cuts : Set (MilpSubproblemVars B M₁ M₂)) (lam : ℝ) (γ w : B → ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ b, γ b ∈ Set.Icc (-K) K) ∧
    Optimization.IsVecUnitSymMcCormick K lam γ w ∧
    ∀ v ∈ cuts, mcCormickCutLhs M dBar deltaD lam w v ≤ beta

@[simp, grind =] lemma isMcCormickMasterFeasible_iff {M : ConstraintMatrices B Kx M₁ M₂}
    {dBar deltaD : B → ℝ} {beta K : ℝ} {cuts : Set (MilpSubproblemVars B M₁ M₂)}
    {lam : ℝ} {γ w : B → ℝ} :
    IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ w ↔
      lam ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ b, γ b ∈ Set.Icc (-K) K) ∧
        Optimization.IsVecUnitSymMcCormick K lam γ w ∧
        ∀ v ∈ cuts, mcCormickCutLhs M dBar deltaD lam w v ≤ beta := Iff.rfl

/-- Every bilinear-master-feasible pair `(lam, γ)` embeds into `IsMcCormickMasterFeasible`
via `w = lam • γ`. -/
theorem IsBilinearMasterFeasible.isMcCormickMasterFeasible
    {M : ConstraintMatrices B Kx M₁ M₂} {dBar deltaD : B → ℝ} {beta K : ℝ}
    {cuts : Set (MilpSubproblemVars B M₁ M₂)} {lam : ℝ} {γ : B → ℝ}
    (h : IsBilinearMasterFeasible M dBar deltaD beta K cuts lam γ) :
    IsMcCormickMasterFeasible M dBar deltaD beta K cuts lam γ (lam • γ) := by
  refine ⟨h.1, h.2.1, Optimization.isVecUnitSymMcCormick_smul h.1 h.2.1, fun v hv ↦ ?_⟩
  rw [mcCormickCutLhs_smul]; exact h.2.2 v hv

end MilpAndMaster

end StochasticDRO

end Papers.arxiv_2407_14947
