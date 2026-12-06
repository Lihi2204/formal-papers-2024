module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435, https://arxiv.org/abs/2411.08435, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Duality
public import Mathlib.Analysis.Normed.Lp.PiLp
import Papers.arxiv_2411_08435.GeneralizedModels
import Papers.arxiv_2411_08435.GeneralizedRectExample

/-!
# Inclusion Hierarchy and `(ξ, η)`-Rectangularity Comparison

Formalization of Figure 4 (`fig:inclusion_model_simplified`) strict inclusion and
cross-branch separation hierarchy, together with Remark 4 (`(ξ, η)`-rectangularity) of Julien
Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in
Robust Markov Decision Processes* (`arXiv:2411.08435`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,Duality}`.

## Main declarations

- Figure 4 strict inclusion hierarchy (`fig:inclusion_model_simplified`):
  `Papers.arxiv_2411_08435.rRectNotSSet`, `Papers.arxiv_2411_08435.sRectNotGenRSet`,
  `Papers.arxiv_2411_08435.genRNotSPlusRSet`,
  `Papers.arxiv_2411_08435.recModel_strict_hierarchy`.
- Remark 4 (`(ξ, η)`-rectangularity):
  `Papers.arxiv_2411_08435.xiEtaRectSet`, `Papers.arxiv_2411_08435.IsXiEtaRectangular`,
  `Papers.arxiv_2411_08435.xiEtaWitnessSet`,
  `Papers.arxiv_2411_08435.isXiEtaRectangular_xiEtaWitnessSet`,
  `Papers.arxiv_2411_08435.not_hasWeakSSSP_xiEtaWitnessSet`,
  `Papers.arxiv_2411_08435.not_isWeaklySDPCompatible_xiEtaWitnessSet`,
  `Papers.arxiv_2411_08435.not_isGeneralizedRectangular_xiEtaWitnessSet`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Section 4.1.2 Remark 4 and
Section 4.2 Figure 4:
- `fig:inclusion_model_simplified`: `Papers.arxiv_2411_08435.recModel_strict_hierarchy`
  (combining `rRectNotSSet`, `sRectNotGenRSet`, `genRNotSPlusRSet`, `exSPlusRSet`, and
  `exGenRectSet`).
- Remark 4 (`(ξ, η)`-rectangularity, `moor_arxiv.tex` line 865):
  `Papers.arxiv_2411_08435.IsXiEtaRectangular` and `Papers.arxiv_2411_08435.xiEtaWitnessSet`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Private Affine Compactness, Convexity, and Cauchy Helpers -/

section PrivateHelpers

private lemma isCompact_affine1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : ℝ → E) (haff : ∀ p, K p = K 0 + p • (K 1 - K 0)) :
    IsCompact {P | ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K p} := by
  have heq : {P | ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K p} =
      (fun p : ℝ ↦ K 0 + p • (K 1 - K 0)) '' Set.Icc (0 : ℝ) 1 := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_image, ← haff]
    exact ⟨fun ⟨p, hp, hP⟩ ↦ ⟨p, hp, hP.symm⟩, fun ⟨p, hp, hP⟩ ↦ ⟨p, hp, hP.symm⟩⟩
  rw [heq]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private lemma convex_affine1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℝ → E) (haff : ∀ p, K p = K 0 + p • (K 1 - K 0)) :
    Convex ℝ {P | ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K p} := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ x y hx hy hxy
  refine ⟨x * p₁ + y * p₂, convex_Icc (0 : ℝ) 1 hp₁ hp₂ hx hy hxy, ?_⟩
  calc x • K p₁ + y • K p₂
      = (x + y) • K 0 + (x * p₁ + y * p₂) • (K 1 - K 0) := by
          rw [haff p₁, haff p₂]; simp only [smul_add, smul_smul, add_smul]; abel
    _ = K (x * p₁ + y * p₂) := by rw [hxy, one_smul, ← haff]

private lemma xiEta_cauchy_contra {x y u00 u01 u10 u11 : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≤ (1 / 4) ^ 2)
    (hu0sum : u00 + u01 = 1) (hu00 : 0 ≤ u00) (hu01 : 0 ≤ u01)
    (hu1sum : u10 + u11 = 1) (hu10 : 0 ≤ u10) (hu11 : 0 ≤ u11)
    (hdu0 : (u00 - 1) ^ 2 + u01 ^ 2 ≤ (1 / 4) ^ 2)
    (hdu1 : u10 ^ 2 + (u11 - 1) ^ 2 ≤ (1 / 4) ^ 2)
    (hlin0 : u00 * x + u01 * y ≤ -(1 / 4))
    (hlin1 : u10 * x + u11 * y ≤ -(1 / 4)) : False := by
  have hcs0 : (u00 * x + u01 * y) ^ 2 ≤ (u00 ^ 2 + u01 ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (u00 * y - u01 * x)]
  have hcs1 : (u10 * x + u11 * y) ^ 2 ≤ (u10 ^ 2 + u11 ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (u10 * y - u11 * x)]
  have hmul0 : u00 * u01 = 0 := by nlinarith [mul_nonneg hu00 hu01]
  have hmul1 : u10 * u11 = 0 := by nlinarith [mul_nonneg hu10 hu11]
  have hu0_val : u00 = 1 ∧ u01 = 0 := by
    rcases mul_eq_zero.mp hmul0 with rfl | rfl <;> [nlinarith; exact ⟨by linarith, rfl⟩]
  have hu1_val : u10 = 0 ∧ u11 = 1 := by
    rcases mul_eq_zero.mp hmul1 with rfl | rfl <;> [exact ⟨rfl, by linarith⟩; nlinarith]
  rw [hu0_val.1, hu0_val.2] at hlin0
  rw [hu1_val.1, hu1_val.2] at hlin1
  nlinarith

end PrivateHelpers

/-! ### 1. Figure 4 Strict Inclusion Hierarchy and Cross-Branch Separations -/

section InclusionHierarchy

/-- Witness 1 (`Fin 2 × Fin 1`): a compact convex `r`-rectangular MDP kernel set that is neither
`s`-rectangular nor `(s, a)`-rectangular. -/
def rRectNotSSet : Set (Fin 2 → Fin 1 → Fin 2 → ℝ) :=
  rRectangularSet 1 (fun _ _ _ ↦ 1) (fun _ ↦ probDistSet (Fin 2))

/-- Unfolding formula for `rRectNotSSet`. -/
lemma rRectNotSSet_def :
    rRectNotSSet = rRectangularSet 1 (fun _ _ _ ↦ 1) (fun _ ↦ probDistSet (Fin 2)) := by rfl

/-- Membership characterization for `rRectNotSSet`. -/
@[simp, grind =] lemma mem_rRectNotSSet_iff {P : Fin 2 → Fin 1 → Fin 2 → ℝ} :
    P ∈ rRectNotSSet ↔ ∃ p ∈ probDistSet (Fin 2), ∀ s a s', P s a s' = p s' := by
  simp only [rRectNotSSet_def, mem_rRectangularSet_iff, Set.mem_univ_pi, Fin.sum_univ_one, one_mul]
  exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w 0, hw 0, hP⟩, fun ⟨p, hp, hP⟩ ↦ ⟨fun _ ↦ p, fun _ ↦ hp, hP⟩⟩

/-- `rRectNotSSet` is nonempty. -/
theorem nonempty_rRectNotSSet : rRectNotSSet.Nonempty :=
  ⟨fun _ _ ↦ binaryPrior 0, mem_rRectNotSSet_iff.mpr ⟨binaryPrior 0,
    mem_probDistSet_iff.mpr (isProbDist_binaryPrior le_rfl zero_le_one), fun _ _ _ ↦ rfl⟩⟩

/-- `rRectNotSSet` is compact. -/
theorem isCompact_rRectNotSSet : IsCompact rRectNotSSet :=
  isCompact_rRectangularSet _ fun _ ↦ isCompact_probDistSet (Fin 2)

/-- `rRectNotSSet` is convex over `ℝ`. -/
theorem convex_rRectNotSSet : Convex ℝ rRectNotSSet := by
  rintro P hP Q hQ x y hx hy hxy
  obtain ⟨p, hp, hPp⟩ := mem_rRectNotSSet_iff.mp hP
  obtain ⟨q, hq, hQq⟩ := mem_rRectNotSSet_iff.mp hQ
  exact mem_rRectNotSSet_iff.mpr ⟨x • p + y • q, convex_probDistSet (Fin 2) hp hq hx hy hxy,
    fun s a s' ↦ by simp [hPp s a s', hQq s a s']⟩

/-- `rRectNotSSet` is `r`-rectangular. -/
theorem isRRectangular_rRectNotSSet : IsRRectangular rRectNotSSet :=
  ⟨1, Nat.one_pos, fun _ _ _ ↦ 1, fun _ ↦ probDistSet (Fin 2),
    fun _ _ ↦ isProbDist_const_one, fun _ ↦ Set.Subset.rfl, rfl⟩

/-- `rRectNotSSet` is an `IsMDPKernelSet`. -/
theorem isMDPKernelSet_rRectNotSSet : IsMDPKernelSet rRectNotSSet :=
  isRRectangular_rRectNotSSet.isMDPKernelSet

/-- `rRectNotSSet` is not `s`-rectangular. -/
theorem not_isSRectangular_rRectNotSSet : ¬ IsSRectangular rRectNotSSet := by
  intro hrec
  let P₀ : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 0
  let P₁ : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 1
  have hP₀ : P₀ ∈ rRectNotSSet := mem_rRectNotSSet_iff.mpr ⟨binaryPrior 0,
    mem_probDistSet_iff.mpr (isProbDist_binaryPrior le_rfl zero_le_one), fun _ _ _ ↦ rfl⟩
  have hP₁ : P₁ ∈ rRectNotSSet := mem_rRectNotSSet_iff.mpr ⟨binaryPrior 1,
    mem_probDistSet_iff.mpr (isProbDist_binaryPrior zero_le_one le_rfl), fun _ _ _ ↦ rfl⟩
  let Pmix : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s ↦ if s = 0 then P₀ 0 else P₁ 1
  have hmem : Pmix ∈ sRectExt rRectNotSSet := mem_sRectExt_iff.mpr fun s ↦ by
    fin_cases s <;> [exact mem_sMarginal_iff.mpr ⟨P₀, hP₀, rfl⟩;
      exact mem_sMarginal_iff.mpr ⟨P₁, hP₁, rfl⟩]
  obtain ⟨p, _, hp⟩ := mem_rRectNotSSet_iff.mp ((isSRectangular_iff_subset.mp hrec) hmem)
  have e0 := hp 0 0 0; have e1 := hp 1 0 0
  simp [Pmix, P₀, P₁] at e0 e1; linarith

/-- `rRectNotSSet` is not `(s, a)`-rectangular. -/
theorem not_isSARectangular_rRectNotSSet : ¬ IsSARectangular rRectNotSSet :=
  fun hSA ↦ not_isSRectangular_rRectNotSSet hSA.isSRectangular

/-- Witness 2 (`Fin 2 × Fin 2`): a compact convex `s`-rectangular MDP kernel set that fails weak
`(s, a)`-SSP, and hence is neither generalized `r`-rectangular, `r`-rectangular, nor
`(s, a)`-rectangular. -/
def sRectNotGenRSet : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) :=
  {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
    P = fun s a ↦ if s = 0 then (if a = 0 then binaryPrior ξ else binaryPrior (1 - ξ))
      else binaryPrior 0}

/-- Unfolding formula for `sRectNotGenRSet`. -/
lemma sRectNotGenRSet_def : sRectNotGenRSet =
    {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      P = fun s a ↦ if s = 0 then (if a = 0 then binaryPrior ξ else binaryPrior (1 - ξ))
        else binaryPrior 0} := by rfl

/-- Membership characterization for `sRectNotGenRSet`. -/
@[simp, grind =] lemma mem_sRectNotGenRSet_iff {P : Fin 2 → Fin 2 → Fin 2 → ℝ} :
    P ∈ sRectNotGenRSet ↔ ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      P = fun s a ↦ if s = 0 then (if a = 0 then binaryPrior ξ else binaryPrior (1 - ξ))
        else binaryPrior 0 := by rfl

private lemma sRectNotGenRKernel_affine (ξ : ℝ) :
    (fun (s a : Fin 2) ↦ if s = 0 then (if a = 0 then binaryPrior ξ else binaryPrior (1 - ξ))
      else binaryPrior 0) =
      (fun (s a : Fin 2) ↦ if s = 0 then (if a = 0 then binaryPrior 0 else binaryPrior (1 - 0))
        else binaryPrior 0) +
      ξ • ((fun (s a : Fin 2) ↦ if s = 0 then (if a = 0 then binaryPrior 1 else binaryPrior (1 - 1))
        else binaryPrior 0) -
        (fun (s a : Fin 2) ↦ if s = 0 then (if a = 0 then binaryPrior 0 else binaryPrior (1 - 0))
        else binaryPrior 0)) := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring

/-- `sRectNotGenRSet` is nonempty. -/
theorem nonempty_sRectNotGenRSet : sRectNotGenRSet.Nonempty :=
  ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- `sRectNotGenRSet` is compact. -/
theorem isCompact_sRectNotGenRSet : IsCompact sRectNotGenRSet :=
  isCompact_affine1 _ sRectNotGenRKernel_affine

/-- `sRectNotGenRSet` is convex over `ℝ`. -/
theorem convex_sRectNotGenRSet : Convex ℝ sRectNotGenRSet :=
  convex_affine1 _ sRectNotGenRKernel_affine

/-- `sRectNotGenRSet` is an `IsMDPKernelSet`. -/
theorem isMDPKernelSet_sRectNotGenRSet : IsMDPKernelSet sRectNotGenRSet := by
  rintro _ ⟨ξ, ⟨hξ0, hξ1⟩, rfl⟩
  refine isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ ?_
  fin_cases s <;> fin_cases a <;> exact isProbDist_binaryPrior (by linarith) (by linarith)

/-- `sRectNotGenRSet` is `s`-rectangular. -/
theorem isSRectangular_sRectNotGenRSet : IsSRectangular sRectNotGenRSet := by
  refine isSRectangular_iff_subset.mpr fun P hP ↦ ?_
  obtain ⟨Q, ⟨ξ, hξ, rfl⟩, hQ0⟩ := mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP 0)
  obtain ⟨R, ⟨_, _, rfl⟩, hR1⟩ := mem_sMarginal_iff.mp (mem_sRectExt_iff.mp hP 1)
  refine mem_sRectNotGenRSet_iff.mpr ⟨ξ, hξ, ?_⟩
  ext s a s'; fin_cases s <;> dsimp
  · exact (congrFun (congrFun hQ0 a) s').symm
  · exact (congrFun (congrFun hR1 a) s').symm

/-- `sRectNotGenRSet` fails weak `(s, a)`-SSP. -/
theorem not_hasWeakSASSP_sRectNotGenRSet : ¬ HasWeakSASSP sRectNotGenRSet := by
  intro hSSP
  obtain ⟨P, hP⟩ := hSSP (fun s' : Fin 2 ↦ if s' = 0 then 1 else 0)
  have h00 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 0)
  have h01 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 1)
  obtain ⟨ξ, _, rfl⟩ := mem_sRectNotGenRSet_iff.mp h00.1
  have hle0 := h00.2 _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hle1 := h01.2 _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  simp at hle0 hle1; linarith

/-- `sRectNotGenRSet` is not generalized `r`-rectangular. -/
theorem not_isGeneralizedRRectangular_sRectNotGenRSet :
    ¬ IsGeneralizedRRectangular sRectNotGenRSet := fun hrec ↦
  not_hasWeakSASSP_sRectNotGenRSet (hrec.hasWeakSASSP nonempty_sRectNotGenRSet)

/-- `sRectNotGenRSet` is not `r`-rectangular. -/
theorem not_isRRectangular_sRectNotGenRSet : ¬ IsRRectangular sRectNotGenRSet := fun hrec ↦
  not_hasWeakSASSP_sRectNotGenRSet
    (hrec.hasWeakSASSP nonempty_sRectNotGenRSet isCompact_sRectNotGenRSet)

/-- `sRectNotGenRSet` is not `(s, a)`-rectangular. -/
theorem not_isSARectangular_sRectNotGenRSet : ¬ IsSARectangular sRectNotGenRSet := fun hrec ↦
  not_isRRectangular_sRectNotGenRSet (hrec.isRRectangular isMDPKernelSet_sRectNotGenRSet)

/-- Witness 3 (`Fin 2 × Fin 2`, `r = 2`): a compact convex generalized `r`-rectangular MDP kernel
set that is neither `r`-rectangular, `(s + r)`-rectangular, nor `s`-rectangular. -/
def genRNotSPlusRSet : Set (Fin 2 → Fin 2 → Fin 2 → ℝ) :=
  genRectSet 2 (fun i ↦ if i = 0 then probDistSet (Fin 2) else {binaryPrior 0})
    (fun _ ↦ Set.univ.pi fun a ↦ if a = 0 then probDistSet (Fin 2) else {binaryPrior 1})

/-- Unfolding formula for `genRNotSPlusRSet`. -/
lemma genRNotSPlusRSet_def : genRNotSPlusRSet =
    genRectSet 2 (fun i ↦ if i = 0 then probDistSet (Fin 2) else {binaryPrior 0})
      (fun _ ↦ Set.univ.pi fun a ↦ if a = 0 then probDistSet (Fin 2) else {binaryPrior 1}) := by
  rfl

/-- Coordinate characterization of `genRNotSPlusRSet`: `P ∈ genRNotSPlusRSet` iff each row is a
probability distribution with `P 0 1 = P 1 1` and `P s 0 0 ≤ P 0 1 0` for `s ∈ {0, 1}`. -/
@[simp, grind =] lemma mem_genRNotSPlusRSet_iff {P : Fin 2 → Fin 2 → Fin 2 → ℝ} :
    P ∈ genRNotSPlusRSet ↔
      IsMDPTransitionKernel P ∧ P 0 1 0 = P 1 1 0 ∧ P 0 0 0 ≤ P 0 1 0 ∧ P 1 0 0 ≤ P 0 1 0 := by
  refine ⟨fun hP ↦ ?_, fun ⟨hKer, heq, h0le, h1le⟩ ↦ ?_⟩
  · obtain ⟨w, hw, u, hu, hPeq⟩ := mem_genRectSet_iff.mp hP
    have hw0 : IsProbDist (w 0) := by simpa using hw 0 trivial
    have hw1 : w 1 = binaryPrior 0 := by simpa using hw 1 trivial
    have hu0 : ∀ s : Fin 2, IsProbDist (u s 0) := fun s ↦ by simpa using hu s trivial 0 trivial
    have hu1 : ∀ s : Fin 2, u s 1 = binaryPrior 1 := fun s ↦ by simpa using hu s trivial 1 trivial
    have hKer : IsMDPTransitionKernel P :=
      isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ isProbDist_iff.mpr
        ⟨fun s' ↦ hPeq s a s' ▸ sum_nonneg fun i _ ↦ mul_nonneg
          (by fin_cases a <;> [exact (hu0 s).nonneg i;
              (dsimp; rw [hu1 s]; exact (isProbDist_binaryPrior zero_le_one le_rfl).nonneg i)])
          (by fin_cases i <;> [exact hw0.nonneg s';
              (dsimp; rw [hw1]; exact (isProbDist_binaryPrior le_rfl zero_le_one).nonneg s')]),
        by
          have hsum : ∀ i, ∑ s', w i s' = 1 := fun i ↦ by
            fin_cases i <;> [exact hw0.sum_eq_one;
              (dsimp; rw [hw1]; exact (isProbDist_binaryPrior le_rfl zero_le_one).sum_eq_one)]
          have husum : ∑ i, u s a i = 1 := by
            fin_cases a <;> [exact (hu0 s).sum_eq_one;
              (dsimp; rw [hu1 s]; exact (isProbDist_binaryPrior zero_le_one le_rfl).sum_eq_one)]
          simp_rw [hPeq s a]; rw [sum_comm]; simp_rw [← mul_sum, hsum, mul_one, husum]⟩
    have hP01 : P 0 1 0 = w 0 0 := by rw [hPeq 0 1 0, Fin.sum_univ_two, hu1 0, hw1]; simp
    have hP11 : P 1 1 0 = w 0 0 := by rw [hPeq 1 1 0, Fin.sum_univ_two, hu1 1, hw1]; simp
    have hP00 : P 0 0 0 = u 0 0 0 * w 0 0 := by rw [hPeq 0 0 0, Fin.sum_univ_two, hw1]; simp
    have hP10 : P 1 0 0 = u 1 0 0 * w 0 0 := by rw [hPeq 1 0 0, Fin.sum_univ_two, hw1]; simp
    exact ⟨hKer, hP01.trans hP11.symm,
      calc P 0 0 0 = u 0 0 0 * w 0 0 := hP00
        _ ≤ w 0 0 := mul_le_of_le_one_left (hw0.nonneg 0) ((hu0 0).le_one 0)
        _ = P 0 1 0 := hP01.symm,
      calc P 1 0 0 = u 1 0 0 * w 0 0 := hP10
        _ ≤ w 0 0 := mul_le_of_le_one_left (hw0.nonneg 0) ((hu0 1).le_one 0)
        _ = P 0 1 0 := hP01.symm⟩
  · have hP_prob := isMDPTransitionKernel_iff_forall_isProbDist.mp hKer
    let p := P 0 1 0
    have hp0 : 0 ≤ p := (hP_prob 0 1).nonneg 0
    have hp1 : p ≤ 1 := (hP_prob 0 1).le_one 0
    let α : Fin 2 → ℝ := fun s ↦ if p = 0 then 1 else P s 0 0 / p
    have hα_bd : ∀ s, 0 ≤ α s ∧ α s ≤ 1 := fun s ↦ by
      by_cases hpz : p = 0
      · simp [α, hpz]
      · simp only [α, hpz, ↓reduceIte]
        have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        refine ⟨div_nonneg ((hP_prob s 0).nonneg 0) hp0, (div_le_one hp_pos).mpr ?_⟩
        fin_cases s <;> [exact h0le; exact h1le]
    let w : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then binaryPrior p else binaryPrior 0
    let u : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a ↦
      if a = 0 then binaryPrior (α s) else binaryPrior 1
    refine mem_genRectSet_iff.mpr ⟨w, fun i _ ↦ ?_, u, fun s _ a _ ↦ ?_, fun s a s' ↦ ?_⟩
    · fin_cases i <;> [exact mem_probDistSet_iff.mpr (isProbDist_binaryPrior hp0 hp1); exact rfl]
    · fin_cases a <;>
        [exact mem_probDistSet_iff.mpr (isProbDist_binaryPrior (hα_bd s).1 (hα_bd s).2); exact rfl]
    · have hrow1 : ∀ s, P s 0 1 = 1 - P s 0 0 := fun s ↦ by
        have h := (hP_prob s 0).sum_eq_one; rw [Fin.sum_univ_two] at h; linarith
      have hrow1' : ∀ s, P s 1 1 = 1 - P s 1 0 := fun s ↦ by
        have h := (hP_prob s 1).sum_eq_one; rw [Fin.sum_univ_two] at h; linarith
      have hPs00 : ∀ s, α s * p = P s 0 0 := fun s ↦ by
        by_cases hpz : p = 0
        · have hn := (hP_prob s 0).nonneg 0
          have hs0 : P s 0 0 = 0 := by fin_cases s <;> dsimp at hn ⊢ <;> linarith
          simp [α, hpz, hs0]
        · simp [α, hpz, div_mul_cancel₀ _ hpz]
      fin_cases s <;> fin_cases a <;> fin_cases s' <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, w, u, p,
          binaryPrior_zero, binaryPrior_one, hrow1, hrow1', ↓reduceIte, one_ne_zero,
          mul_one, mul_zero, one_mul, add_zero, sub_zero, sub_self] <;>
        first | exact (hPs00 0).symm | exact (hPs00 1).symm | linarith [hPs00 0, hPs00 1, heq]

/-- `genRNotSPlusRSet` is generalized `r`-rectangular. -/
theorem isGeneralizedRRectangular_genRNotSPlusRSet :
    IsGeneralizedRRectangular genRNotSPlusRSet := by
  refine ⟨2, by decide, _, _, fun i ↦ ?_, fun s ↦ ⟨fun a ↦
    if a = 0 then probDistSet (Fin 2) else {binaryPrior 1}, fun a ↦ ?_, rfl⟩, rfl⟩
  · fin_cases i
    · exact ⟨Set.Subset.rfl, isCompact_probDistSet (Fin 2)⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr
        (isProbDist_binaryPrior (by norm_num) (by norm_num))), isCompact_singleton⟩
  · fin_cases a
    · exact ⟨Set.Subset.rfl, isCompact_probDistSet (Fin 2)⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr
        (isProbDist_binaryPrior (by norm_num) (by norm_num))), isCompact_singleton⟩

/-- `genRNotSPlusRSet` is an `IsMDPKernelSet`. -/
theorem isMDPKernelSet_genRNotSPlusRSet : IsMDPKernelSet genRNotSPlusRSet :=
  isGeneralizedRRectangular_genRNotSPlusRSet.isMDPKernelSet

/-- `genRNotSPlusRSet` is compact. -/
theorem isCompact_genRNotSPlusRSet : IsCompact genRNotSPlusRSet :=
  isGeneralizedRRectangular_genRNotSPlusRSet.isCompact

/-- `genRNotSPlusRSet` is nonempty. -/
theorem nonempty_genRNotSPlusRSet : genRNotSPlusRSet.Nonempty :=
  ⟨fun _ _ ↦ binaryPrior 0, mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦
      isProbDist_binaryPrior le_rfl zero_le_one, rfl, le_rfl, le_rfl⟩⟩

/-- `genRNotSPlusRSet` is convex over `ℝ`. -/
theorem convex_genRNotSPlusRSet : Convex ℝ genRNotSPlusRSet := by
  rintro P hP Q hQ x y hx hy hxy
  obtain ⟨hPK, hPeq, hP0, hP1⟩ := mem_genRNotSPlusRSet_iff.mp hP
  obtain ⟨hQK, hQeq, hQ0, hQ1⟩ := mem_genRNotSPlusRSet_iff.mp hQ
  have hKer : IsMDPTransitionKernel (x • P + y • Q) :=
    mem_mdpKernelSet_iff.mp (convex_mdpKernelSet (Fin 2) (Fin 2)
      (mem_mdpKernelSet_iff.mpr hPK) (mem_mdpKernelSet_iff.mpr hQK) hx hy hxy)
  refine mem_genRNotSPlusRSet_iff.mpr ⟨hKer, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPeq, hQeq]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith

/-- `genRNotSPlusRSet` is not `r`-rectangular. -/
theorem not_isRRectangular_genRNotSPlusRSet : ¬ IsRRectangular genRNotSPlusRSet := by
  rintro ⟨r, _, u, W, hu, hW, hPs_eq⟩
  let P₀₀ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 0
  let P₀₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then binaryPrior 0 else binaryPrior 1
  let P₁₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 1
  have hP₀₀ : P₀₀ ∈ genRNotSPlusRSet := mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦
      isProbDist_binaryPrior le_rfl zero_le_one, rfl, le_rfl, le_rfl⟩
  have hP₀₁ : P₀₁ ∈ genRNotSPlusRSet := mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ a ↦ by
      fin_cases a <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num), rfl,
      by norm_num [P₀₁], by norm_num [P₀₁]⟩
  have hP₁₁ : P₁₁ ∈ genRNotSPlusRSet := mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦
      isProbDist_binaryPrior zero_le_one le_rfl, rfl, le_rfl, le_rfl⟩
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := mem_rRectangularSet_iff.mp (hPs_eq ▸ hP₀₀)
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := mem_rRectangularSet_iff.mp (hPs_eq ▸ hP₀₁)
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := mem_rRectangularSet_iff.mp (hPs_eq ▸ hP₁₁)
  have hw_bd : ∀ w ∈ Set.univ.pi W, ∀ i, 0 ≤ w i 0 ∧ w i 0 ≤ 1 := fun w hw i ↦
    ⟨(mem_probDistSet_iff.mp (hW i (hw i trivial))).nonneg 0,
      (mem_probDistSet_iff.mp (hW i (hw i trivial))).le_one 0⟩
  have hzero : ∀ {w}, w ∈ Set.univ.pi W → ∀ s a,
      ∑ i, u s a i * w i 0 = 0 → ∀ i, 0 < u s a i → w i 0 = 0 := fun {w} hw s a hs i hui ↦
    ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg ((hu s a).nonneg j) (hw_bd _ hw j).1).mp hs i (mem_univ i))).resolve_left hui.ne')
  have hone : ∀ {w}, w ∈ Set.univ.pi W → ∀ s a,
      ∑ i, u s a i * w i 0 = 1 → ∀ i, 0 < u s a i → w i 0 = 1 := fun {w} hw s a hs i hui ↦ by
    have hdiff : ∑ j, u s a j * (1 - w j 0) = 0 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, (hu s a).sum_eq_one, hs, sub_self]
    have hterm := (sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg ((hu s a).nonneg j) (sub_nonneg.mpr (hw_bd _ hw j).2)).mp hdiff i (mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hui.ne') |>.symm
  have hw₀0 := hzero hw₀ 0 1 (by simpa [P₀₀] using (hw₀_eq 0 1 0).symm)
  have hw₁0 := hone hw₁ 0 0 (by simpa [P₁₁] using (hw₁_eq 0 0 0).symm)
  have hx0 := hzero hw₂ 0 0 (by simpa [P₀₁] using (hw₂_eq 0 0 0).symm)
  have hx1 := hone hw₂ 0 1 (by simpa [P₀₁] using (hw₂_eq 0 1 0).symm)
  classical
  let wstar : Fin r → Fin 2 → ℝ := fun i ↦ if w₂ i 0 = 1 then w₀ i else w₁ i
  let Pstar : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a s' ↦ ∑ i, u s a i * wstar i s'
  have hPstar : Pstar ∈ genRNotSPlusRSet := hPs_eq ▸ mem_rRectangularSet_iff.mpr
    ⟨wstar, fun i _ ↦ by
      dsimp only [wstar]; split_ifs <;> [exact hw₀ i trivial; exact hw₁ i trivial],
      fun _ _ _ ↦ rfl⟩
  have h00_one : Pstar 0 0 0 = 1 := by
    have hsum : ∑ i, u 0 0 i * wstar i 0 = ∑ i, u 0 0 i * 1 := sum_congr rfl fun i _ ↦ by
      rcases eq_or_lt_of_le ((hu 0 0).nonneg i) with hi0 | hipos
      · simp [← hi0]
      · have hne : w₂ i 0 ≠ 1 := by linarith [hx0 i hipos]
        simp [wstar, hne, hw₁0 i hipos]
    simpa [Pstar, (hu 0 0).sum_eq_one] using hsum
  have h01_zero : Pstar 0 1 0 = 0 := by
    have hsum : ∑ i, u 0 1 i * wstar i 0 = ∑ i, u 0 1 i * 0 := sum_congr rfl fun i _ ↦ by
      rcases eq_or_lt_of_le ((hu 0 1).nonneg i) with hi0 | hipos
      · simp [← hi0]
      · simp [wstar, hx1 i hipos, hw₀0 i hipos]
    simpa [Pstar] using hsum
  linarith [(mem_genRNotSPlusRSet_iff.mp hPstar).2.2.1]

/-- `genRNotSPlusRSet` is not `(s + r)`-rectangular. -/
theorem not_isSPlusRRectangular_genRNotSPlusRSet : ¬ IsSPlusRRectangular genRNotSPlusRSet := by
  rintro ⟨S₁, M, r, hr, u, W, hM, hu, hW, hPs_eq⟩
  let P₀ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 0
  let P₁ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ binaryPrior 1
  have hP₀ : P₀ ∈ genRNotSPlusRSet := mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦
      isProbDist_binaryPrior le_rfl zero_le_one, rfl, le_rfl, le_rfl⟩
  have hP₁ : P₁ ∈ genRNotSPlusRSet := mem_genRNotSPlusRSet_iff.mpr
    ⟨isMDPTransitionKernel_iff_forall_isProbDist.mpr fun _ _ ↦
      isProbDist_binaryPrior zero_le_one le_rfl, rfl, le_rfl, le_rfl⟩
  have hS1_empty : ∀ s₀ : Fin 2, s₀ ∉ S₁ := fun s₀ hs₀ ↦ by
    obtain ⟨hP0_1, _⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hP₀)
    obtain ⟨hP1_1, w, hw, hP1_2⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hP₁)
    let Pmix : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s ↦ if s = s₀ then P₀ s₀ else P₁ s
    have hPmix : Pmix ∈ genRNotSPlusRSet := hPs_eq ▸ mem_sPlusRRectSet_iff.mpr ⟨fun s hs ↦ by
        by_cases hss : s = s₀
        · subst hss; simpa [Pmix] using hP0_1 s hs₀
        · simpa [Pmix, hss] using hP1_1 s hs,
      w, hw, fun s hs a s' ↦ by
        have hss : s ≠ s₀ := fun h ↦ hs (h ▸ hs₀)
        simpa [Pmix, hss] using hP1_2 s hs a s'⟩
    have heq := (mem_genRNotSPlusRSet_iff.mp hPmix).2.1
    fin_cases s₀ <;> simp [Pmix, P₀, P₁] at heq
  have hR : IsRRectangular genRNotSPlusRSet := by
    refine ⟨r, hr, u, W, fun s a ↦ hu s (hS1_empty s) a, fun i ↦ (hW i).1, ?_⟩
    rw [hPs_eq]; ext P; simp only [mem_sPlusRRectSet_iff, mem_rRectangularSet_iff]
    exact ⟨fun ⟨_, w, hw, hP⟩ ↦ ⟨w, hw, fun s a s' ↦ hP s (hS1_empty s) a s'⟩,
      fun ⟨w, hw, hP⟩ ↦ ⟨fun s hs ↦ False.elim (hS1_empty s hs), w, hw, fun s _ a s' ↦ hP s a s'⟩⟩
  exact not_isRRectangular_genRNotSPlusRSet hR

/-- `genRNotSPlusRSet` is not `s`-rectangular. -/
theorem not_isSRectangular_genRNotSPlusRSet : ¬ IsSRectangular genRNotSPlusRSet := fun hrec ↦
  not_isSPlusRRectangular_genRNotSPlusRSet
    (isSPlusRRectangular_of_isSRectangular isCompact_genRNotSPlusRSet
      isMDPKernelSet_genRNotSPlusRSet hrec)

/-- Full Figure 4 (`fig:inclusion_model_simplified`) inclusion and separation hierarchy:
all 7 inclusions hold unconditionally on compact MDP kernel sets (with nonempty `S`), and all
strict inclusions and cross-branch non-inclusions are witnessed by nonempty compact convex MDP
kernel sets (`rRectNotSSet`, `sRectNotGenRSet`, `genRNotSPlusRSet`, `exSPlusRSet`,
`exGenRectSet`). -/
theorem recModel_strict_hierarchy.{u, v} :
    (∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] {Ps : Set (S → A → S → ℝ)},
      IsCompact Ps → IsMDPKernelSet Ps →
        (IsSARectangular Ps → IsSRectangular Ps) ∧
        (IsSARectangular Ps → IsRRectangular Ps) ∧
        (IsRRectangular Ps → IsGeneralizedRRectangular Ps) ∧
        (IsRRectangular Ps → IsSPlusRRectangular Ps) ∧
        (IsSRectangular Ps → IsSPlusRRectangular Ps) ∧
        (IsSPlusRRectangular Ps → IsGeneralizedRectangular Ps) ∧
        (IsGeneralizedRRectangular Ps → IsGeneralizedRectangular Ps)) ∧
    (∃ Ps : Set (Fin 2 → Fin 1 → Fin 2 → ℝ), Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧
      IsMDPKernelSet Ps ∧ IsRRectangular Ps ∧ ¬ IsSARectangular Ps ∧ ¬ IsSRectangular Ps) ∧
    (∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧
      IsMDPKernelSet Ps ∧ IsSRectangular Ps ∧ ¬ IsGeneralizedRRectangular Ps ∧
      ¬ IsRRectangular Ps ∧ ¬ IsSARectangular Ps) ∧
    (∃ Ps : Set (Fin 2 → Fin 2 → Fin 2 → ℝ), Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧
      IsMDPKernelSet Ps ∧ IsGeneralizedRRectangular Ps ∧ ¬ IsRRectangular Ps ∧
      ¬ IsSPlusRRectangular Ps ∧ ¬ IsSRectangular Ps) ∧
    (∃ Ps : Set (Fin 5 → Fin 2 → Fin 5 → ℝ), Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧
      IsMDPKernelSet Ps ∧ IsSPlusRRectangular Ps ∧ ¬ IsSRectangular Ps ∧
      ¬ IsRRectangular Ps ∧ ¬ IsGeneralizedRRectangular Ps) ∧
    (∃ Ps : Set (Fin 4 → Fin 3 → Fin 4 → ℝ), Ps.Nonempty ∧ IsCompact Ps ∧ Convex ℝ Ps ∧
      IsMDPKernelSet Ps ∧ IsGeneralizedRectangular Ps ∧ ¬ IsSPlusRRectangular Ps ∧
      ¬ IsGeneralizedRRectangular Ps ∧ ¬ IsRRectangular Ps ∧ ¬ IsSRectangular Ps) :=
  ⟨fun hc hPs ↦
    ⟨isSRectangular_of_isSARectangular, fun hrec ↦ hrec.isRRectangular hPs,
      isGeneralizedRRectangular_of_isRRectangular hc, isSPlusRRectangular_of_isRRectangular hc,
      isSPlusRRectangular_of_isSRectangular hc hPs,
      isGeneralizedRectangular_of_isSPlusRRectangular,
      isGeneralizedRectangular_of_isGeneralizedRRectangular⟩,
    ⟨rRectNotSSet, nonempty_rRectNotSSet, isCompact_rRectNotSSet, convex_rRectNotSSet,
      isMDPKernelSet_rRectNotSSet, isRRectangular_rRectNotSSet,
      not_isSARectangular_rRectNotSSet, not_isSRectangular_rRectNotSSet⟩,
    ⟨sRectNotGenRSet, nonempty_sRectNotGenRSet, isCompact_sRectNotGenRSet, convex_sRectNotGenRSet,
      isMDPKernelSet_sRectNotGenRSet, isSRectangular_sRectNotGenRSet,
      not_isGeneralizedRRectangular_sRectNotGenRSet, not_isRRectangular_sRectNotGenRSet,
      not_isSARectangular_sRectNotGenRSet⟩,
    ⟨genRNotSPlusRSet, nonempty_genRNotSPlusRSet, isCompact_genRNotSPlusRSet,
      convex_genRNotSPlusRSet, isMDPKernelSet_genRNotSPlusRSet,
      isGeneralizedRRectangular_genRNotSPlusRSet, not_isRRectangular_genRNotSPlusRSet,
      not_isSPlusRRectangular_genRNotSPlusRSet, not_isSRectangular_genRNotSPlusRSet⟩,
    ⟨exSPlusRSet, nonempty_exSPlusRSet, isCompact_exSPlusRSet, convex_exSPlusRSet,
      isMDPKernelSet_exSPlusRSet, isSPlusRRectangular_exSPlusRSet,
      not_isSRectangular_exSPlusRSet, not_isRRectangular_exSPlusRSet,
      not_isGeneralizedRRectangular_exSPlusRSet⟩,
    ⟨exGenRectSet, nonempty_exGenRectSet, isCompact_exGenRectSet, convex_exGenRectSet,
      isMDPKernelSet_exGenRectSet, isGeneralizedRectangular_exGenRectSet,
      not_isSPlusRRectangular_exGenRectSet, not_isGeneralizedRRectangular_exGenRectSet,
      not_isRRectangular_exGenRectSet, not_isSRectangular_exGenRectSet⟩⟩

end InclusionHierarchy

/-! ### 2. Remark 4: `(ξ, η)`-Rectangularity vs Generalized Rectangularity -/

section XiEtaRectangularity

variable {S A : Type*}

/-- The `(ξ, η)`-rectangular uncertainty set generated by nominal factors `wHat`, nominal
coefficients `uHat`, and factorwise Euclidean `ℓ₂` radii `R` and `R'`. -/
def xiEtaRectSet [Fintype S] (r : ℕ) (wHat : Fin r → S → ℝ) (uHat : S → A → Fin r → ℝ)
    (R R' : ℝ) : Set (S → A → S → ℝ) :=
  {P | ∃ (w : Fin r → S → ℝ) (u : S → A → Fin r → ℝ),
    (∀ i, IsProbDist (w i)) ∧ (∀ s a, IsProbDist (u s a)) ∧
    (∀ s', dist (WithLp.toLp 2 fun i ↦ w i s') (WithLp.toLp 2 fun i ↦ wHat i s') ≤ R) ∧
    (∀ s a, dist (WithLp.toLp 2 fun i ↦ u s a i) (WithLp.toLp 2 fun i ↦ uHat s a i) ≤ R') ∧
    ∀ s a s', P s a s' = ∑ i, u s a i * w i s'}

/-- Unfolding formula for `xiEtaRectSet`. -/
lemma xiEtaRectSet_def [Fintype S] (r : ℕ) (wHat : Fin r → S → ℝ) (uHat : S → A → Fin r → ℝ)
    (R R' : ℝ) : xiEtaRectSet r wHat uHat R R' =
      {P | ∃ (w : Fin r → S → ℝ) (u : S → A → Fin r → ℝ),
        (∀ i, IsProbDist (w i)) ∧ (∀ s a, IsProbDist (u s a)) ∧
        (∀ s', dist (WithLp.toLp 2 fun i ↦ w i s') (WithLp.toLp 2 fun i ↦ wHat i s') ≤ R) ∧
        (∀ s a, dist (WithLp.toLp 2 fun i ↦ u s a i) (WithLp.toLp 2 fun i ↦ uHat s a i) ≤ R') ∧
        ∀ s a s', P s a s' = ∑ i, u s a i * w i s'} := by rfl

/-- Membership characterization for `xiEtaRectSet`. -/
@[simp, grind =] lemma mem_xiEtaRectSet_iff [Fintype S] {r : ℕ} {wHat : Fin r → S → ℝ}
    {uHat : S → A → Fin r → ℝ} {R R' : ℝ} {P : S → A → S → ℝ} :
    P ∈ xiEtaRectSet r wHat uHat R R' ↔ ∃ (w : Fin r → S → ℝ) (u : S → A → Fin r → ℝ),
      (∀ i, IsProbDist (w i)) ∧ (∀ s a, IsProbDist (u s a)) ∧
      (∀ s', dist (WithLp.toLp 2 fun i ↦ w i s') (WithLp.toLp 2 fun i ↦ wHat i s') ≤ R) ∧
      (∀ s a, dist (WithLp.toLp 2 fun i ↦ u s a i) (WithLp.toLp 2 fun i ↦ uHat s a i) ≤ R') ∧
      ∀ s a s', P s a s' = ∑ i, u s a i * w i s' := by rfl

/-- An uncertainty set `Ps` is `(ξ, η)`-rectangular (Remark 4) if it equals
`xiEtaRectSet r wHat uHat R R'` for `r > 0`, radii `R, R' > 0`, and nominal simplex factors and
coefficients. -/
def IsXiEtaRectangular [Fintype S] (Ps : Set (S → A → S → ℝ)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (wHat : Fin r → S → ℝ) (uHat : S → A → Fin r → ℝ) (R R' : ℝ),
    0 < R ∧ 0 < R' ∧ (∀ i, IsProbDist (wHat i)) ∧ (∀ s a, IsProbDist (uHat s a)) ∧
      Ps = xiEtaRectSet r wHat uHat R R'

/-- Characterization of `IsXiEtaRectangular`. -/
@[simp, grind =] lemma isXiEtaRectangular_iff [Fintype S] {Ps : Set (S → A → S → ℝ)} :
    IsXiEtaRectangular Ps ↔
      ∃ (r : ℕ) (_ : 0 < r) (wHat : Fin r → S → ℝ) (uHat : S → A → Fin r → ℝ) (R R' : ℝ),
        0 < R ∧ 0 < R' ∧ (∀ i, IsProbDist (wHat i)) ∧ (∀ s a, IsProbDist (uHat s a)) ∧
          Ps = xiEtaRectSet r wHat uHat R R' := by rfl

/-- Every `(ξ, η)`-rectangular uncertainty set is an `IsMDPKernelSet`. -/
theorem IsXiEtaRectangular.isMDPKernelSet [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsXiEtaRectangular Ps) : IsMDPKernelSet Ps := by
  obtain ⟨r, _, wHat, uHat, R, R', _, _, _, _, rfl⟩ := hPs
  intro P hP
  obtain ⟨w, u, hw, hu, _, _, hPeq⟩ := mem_xiEtaRectSet_iff.mp hP
  refine isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ isProbDist_iff.mpr
    ⟨fun s' ↦ hPeq s a s' ▸ sum_nonneg fun i _ ↦
      mul_nonneg ((hu s a).nonneg i) ((hw i).nonneg s'), by
      simp_rw [hPeq s a]; rw [sum_comm]
      simp_rw [← mul_sum, (hw _).sum_eq_one, mul_one, (hu s a).sum_eq_one]⟩

/-- Every `(ξ, η)`-rectangular uncertainty set is nonempty (attained at `(wHat, uHat)`). -/
theorem IsXiEtaRectangular.nonempty [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsXiEtaRectangular Ps) : Ps.Nonempty := by
  obtain ⟨r, _, wHat, uHat, R, R', hR, hR', hwHat, huHat, rfl⟩ := hPs
  refine ⟨fun s a s' ↦ ∑ i, uHat s a i * wHat i s', mem_xiEtaRectSet_iff.mpr
    ⟨wHat, uHat, hwHat, huHat, fun s' ↦ by simpa using hR.le, fun s a ↦ by simpa using hR'.le,
      fun _ _ _ ↦ rfl⟩⟩

/-- Every `xiEtaRectSet` is compact. -/
theorem isCompact_xiEtaRectSet [Fintype S] (r : ℕ) (wHat : Fin r → S → ℝ)
    (uHat : S → A → Fin r → ℝ) (R R' : ℝ) : IsCompact (xiEtaRectSet r wHat uHat R R') := by
  let K : Set ((Fin r → S → ℝ) × (S → A → Fin r → ℝ)) :=
    {wu | (∀ i, wu.1 i ∈ probDistSet S) ∧
      (∀ s, wu.2 s ∈ Set.univ.pi (fun _ : A ↦ probDistSet (Fin r))) ∧
      (∀ s', √(∑ i, dist (wu.1 i s') (wHat i s') ^ 2) ≤ R) ∧
      (∀ s a, √(∑ i, dist (wu.2 s a i) (uHat s a i) ^ 2) ≤ R')}
  have hK_closed : IsClosed K := by
    have hKeq : K =
        (Set.univ.pi (fun _ : Fin r ↦ probDistSet S) ×ˢ
          Set.univ.pi (fun _ : S ↦ Set.univ.pi (fun _ : A ↦ probDistSet (Fin r)))) ∩
        (⋂ s' : S, {wu : (Fin r → S → ℝ) × (S → A → Fin r → ℝ) |
          √(∑ i, dist (wu.1 i s') (wHat i s') ^ 2) ≤ R}) ∩
        (⋂ s : S, ⋂ a : A, {wu : (Fin r → S → ℝ) × (S → A → Fin r → ℝ) |
          √(∑ i, dist (wu.2 s a i) (uHat s a i) ^ 2) ≤ R'}) := by
      ext ⟨w, u⟩; simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_prod,
        Set.mem_univ_pi, Set.mem_ofPred_eq]; tauto
    rw [hKeq]
    refine ((IsClosed.prod (isClosed_set_pi fun _ _ ↦ isClosed_probDistSet S)
      (isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦ isClosed_probDistSet (Fin r))).inter
      (isClosed_iInter fun s' ↦ isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ isClosed_le (by fun_prop) continuous_const)
  have hK_comp : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ isCompact_probDistSet S).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_probDistSet (Fin r))).of_isClosed_subset hK_closed
      fun _ hwu ↦ ⟨fun i _ ↦ hwu.1 i, fun s _ ↦ hwu.2.1 s⟩
  let Φ : (Fin r → S → ℝ) × (S → A → Fin r → ℝ) → (S → A → S → ℝ) :=
    fun wu s a s' ↦ ∑ i, wu.2 s a i * wu.1 i s'
  have himg : xiEtaRectSet r wHat uHat R R' = Φ '' K := by
    ext P; simp only [mem_xiEtaRectSet_iff, Set.mem_image, K, mem_probDistSet_iff,
      Set.mem_univ_pi, Prod.exists, Φ, PiLp.dist_eq_of_L2]
    exact ⟨fun ⟨w, u, hw, hu, hdw, hdu, hP⟩ ↦
        ⟨w, u, ⟨hw, fun s a ↦ hu s a, hdw, hdu⟩,
          funext fun s ↦ funext fun a ↦ funext fun s' ↦ (hP s a s').symm⟩,
      fun ⟨w, u, ⟨hw, hu, hdw, hdu⟩, hP⟩ ↦
        ⟨w, u, hw, fun s a ↦ hu s a, hdw, hdu, fun s a s' ↦ hP ▸ rfl⟩⟩
  rw [himg]; exact hK_comp.image (by dsimp only [Φ]; fun_prop)

/-- Every `(ξ, η)`-rectangular uncertainty set is compact. -/
theorem IsXiEtaRectangular.isCompact [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hPs : IsXiEtaRectangular Ps) : IsCompact Ps := by
  obtain ⟨r, _, wHat, uHat, R, R', _, _, _, _, rfl⟩ := hPs
  exact isCompact_xiEtaRectSet r wHat uHat R R'

/-- Concrete compact `(ξ, η)`-rectangular witness (`Fin 2 × Fin 1`, `r = 2`, `R = R' = 1 / 4`,
`wHat = (1/2, 1/2)`, `uHat 0 0 = (1, 0)`, `uHat 1 0 = (0, 1)`). -/
noncomputable def xiEtaWitnessSet : Set (Fin 2 → Fin 1 → Fin 2 → ℝ) :=
  xiEtaRectSet 2 (fun _ _ ↦ 1 / 2)
    (fun s _ ↦ if s = 0 then binaryPrior 1 else binaryPrior 0) (1 / 4) (1 / 4)

/-- Unfolding formula for `xiEtaWitnessSet`. -/
lemma xiEtaWitnessSet_def : xiEtaWitnessSet =
    xiEtaRectSet 2 (fun _ _ ↦ 1 / 2)
      (fun s _ ↦ if s = 0 then binaryPrior 1 else binaryPrior 0) (1 / 4) (1 / 4) := by rfl

/-- Membership characterization for `xiEtaWitnessSet`. -/
@[simp, grind =] lemma mem_xiEtaWitnessSet_iff {P : Fin 2 → Fin 1 → Fin 2 → ℝ} :
    P ∈ xiEtaWitnessSet ↔ P ∈ xiEtaRectSet 2 (fun _ _ ↦ 1 / 2)
      (fun s _ ↦ if s = 0 then binaryPrior 1 else binaryPrior 0) (1 / 4) (1 / 4) := by rfl

/-- `xiEtaWitnessSet` is `(ξ, η)`-rectangular. -/
theorem isXiEtaRectangular_xiEtaWitnessSet : IsXiEtaRectangular xiEtaWitnessSet := by
  refine ⟨2, by decide, fun _ _ ↦ 1 / 2,
    fun s _ ↦ if s = 0 then binaryPrior 1 else binaryPrior 0, 1 / 4, 1 / 4,
    by norm_num, by norm_num, fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩,
    fun s _ ↦ by fin_cases s <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num), rfl⟩

/-- `xiEtaWitnessSet` is nonempty. -/
theorem nonempty_xiEtaWitnessSet : xiEtaWitnessSet.Nonempty :=
  isXiEtaRectangular_xiEtaWitnessSet.nonempty

/-- `xiEtaWitnessSet` is compact. -/
theorem isCompact_xiEtaWitnessSet : IsCompact xiEtaWitnessSet :=
  isXiEtaRectangular_xiEtaWitnessSet.isCompact

/-- `xiEtaWitnessSet` is an `IsMDPKernelSet`. -/
theorem isMDPKernelSet_xiEtaWitnessSet : IsMDPKernelSet xiEtaWitnessSet :=
  isXiEtaRectangular_xiEtaWitnessSet.isMDPKernelSet

/-- Remark 4: `xiEtaWitnessSet` fails weak `s`-SSP because the factorwise `ℓ₂`-ball couples
`w 0` and `w 1` across `i ∈ Fin 2` so that states `0` and `1` cannot be simultaneously minimized.
-/
theorem not_hasWeakSSSP_xiEtaWitnessSet : ¬ HasWeakSSSP xiEtaWitnessSet := by
  intro hSSP
  let π : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let V : Fin 2 → ℝ := fun s' ↦ if s' = 0 then 1 else 0
  obtain ⟨P, hP⟩ := hSSP π V fun _ ↦ isProbDist_const_one
  have hP0 := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP 0)
  have hP1 := mem_sArgMin_iff.mp (Set.mem_iInter.mp hP 1)
  obtain ⟨w, u, hw, hu, hdw, hdu, hPeq⟩ := mem_xiEtaRectSet_iff.mp hP0.1
  let wA : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then binaryPrior (1 / 4) else binaryPrior (1 / 2)
  let wB : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then binaryPrior (1 / 2) else binaryPrior (1 / 4)
  let u₀ : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then binaryPrior 1 else binaryPrior 0
  let PA : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s a s' ↦ ∑ i, u₀ s a i * wA i s'
  let PB : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s a s' ↦ ∑ i, u₀ s a i * wB i s'
  have hPA : PA ∈ xiEtaWitnessSet := mem_xiEtaRectSet_iff.mpr ⟨wA, u₀,
    fun i ↦ by fin_cases i <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
    fun s _ ↦ by fin_cases s <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
    fun s' ↦ by rw [PiLp.dist_eq_of_L2]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                fin_cases s' <;> simp [wA, Fin.sum_univ_two, Real.dist_eq] <;> norm_num,
    fun s a ↦ by fin_cases a; simp [u₀], fun _ _ _ ↦ rfl⟩
  have hPB : PB ∈ xiEtaWitnessSet := mem_xiEtaRectSet_iff.mpr ⟨wB, u₀,
    fun i ↦ by fin_cases i <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
    fun s _ ↦ by fin_cases s <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
    fun s' ↦ by rw [PiLp.dist_eq_of_L2]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
                fin_cases s' <;> simp [wB, Fin.sum_univ_two, Real.dist_eq] <;> norm_num,
    fun s a ↦ by fin_cases a; simp [u₀], fun _ _ _ ↦ rfl⟩
  have hle0 := hP0.2 PA hPA; have hle1 := hP1.2 PB hPB
  simp only [π, V, Fin.sum_univ_one, one_mul, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, hPeq, PA, PB, Fin.sum_univ_two, wA, wB, u₀,
    binaryPrior_zero, binaryPrior_one] at hle0 hle1
  norm_num at hle0 hle1
  have hdw0 : (w 0 0 - 1 / 2) ^ 2 + (w 1 0 - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
    have h := hdw 0; rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two] at h
    simpa [Real.dist_eq, sq_abs] using (Real.sqrt_le_iff.mp h).2
  have hdu0 : (u 0 0 0 - 1) ^ 2 + u 0 0 1 ^ 2 ≤ (1 / 4) ^ 2 := by
    have h := hdu 0 0; rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two] at h
    simpa [Real.dist_eq, sq_abs] using (Real.sqrt_le_iff.mp h).2
  have hdu1 : u 1 0 0 ^ 2 + (u 1 0 1 - 1) ^ 2 ≤ (1 / 4) ^ 2 := by
    have h := hdu 1 0; rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two] at h
    simpa [Real.dist_eq, sq_abs] using (Real.sqrt_le_iff.mp h).2
  have hu0_sum : u 0 0 0 + u 0 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hu 0 0).sum_eq_one
  have hu1_sum : u 1 0 0 + u 1 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hu 1 0).sum_eq_one
  exact xiEta_cauchy_contra hdw0 hu0_sum ((hu 0 0).nonneg 0) ((hu 0 0).nonneg 1)
    hu1_sum ((hu 1 0).nonneg 0) ((hu 1 0).nonneg 1) hdu0 hdu1
    (by linarith) (by linarith)

/-- Remark 4: `xiEtaWitnessSet` is not weakly `s`-DP-compatible. -/
theorem not_isWeaklySDPCompatible_xiEtaWitnessSet :
    ¬ IsWeaklySDPCompatible xiEtaWitnessSet := fun hCompat ↦
  not_hasWeakSSSP_xiEtaWitnessSet
    (((tfae_isWeaklySDPCompatible nonempty_xiEtaWitnessSet isCompact_xiEtaWitnessSet
      isMDPKernelSet_xiEtaWitnessSet) _ (by simp) _ (by simp)).mp hCompat)

/-- Remark 4: `xiEtaWitnessSet` is not generalized rectangular. -/
theorem not_isGeneralizedRectangular_xiEtaWitnessSet :
    ¬ IsGeneralizedRectangular xiEtaWitnessSet := fun hrec ↦
  not_hasWeakSSSP_xiEtaWitnessSet (hrec.hasWeakSSSP nonempty_xiEtaWitnessSet)

end XiEtaRectangularity

end Papers.arxiv_2411_08435
