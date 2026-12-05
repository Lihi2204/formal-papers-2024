module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.FrechetBasis
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Shift
public import PaperLib.Dynamics.LinearDynamics.Expansivity.Permanence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Topological Expansivity of Weighted Shifts on Fréchet Sequence Spaces

This module formalizes the characterization of topological expansivity and topological positive
expansivity for bilateral and unilateral weighted shifts on Fréchet sequence spaces under
standard Lean axioms, together with shift operators on the full sequence space
$\omega(\mathbb{Z})$ and the Banach-space hyperbolic counterexample separating topological
expansivity from positive expansivity of $T$ or $T^{-1}$ (`arXiv:2403.02843v2`).

## Main declarations

- **Full sequence space $\omega(\mathbb{Z}) = (\mathbb{Z} \to \mathbb{K})$ and positive expansivity
  bridge**: `omegaBiForwardShift`, `omegaBiBackwardShift`,
  `omegaBiForwardShift_symm_eq_backwardShift`, `omegaBiBackwardShift_symm_eq_forwardShift`,
  `omegaIsFrechetSequenceSpace`, `omegaHasBilateralBasisInt`,
  `isPositivelyExpansiveWithSeminorms_iff_pos_nat`, `isPositivelyExpansiveCLM_iff_pos_nat`.
- **Unweighted bilateral forward shifts on Fréchet sequence spaces**:
  `unweightedBiForwardShift_positivelyExpansive_iff`,
  `unweightedBiForwardShift_symm_positivelyExpansive_iff`,
  `unweightedBiForwardShift_expansive_tfae`.
- **Forward-shift diagonal rescaling cocycle and weighted bilateral forward shifts**:
  `forwardShiftCocycle`, `forwardShiftCocycle_ne_zero`, `forwardShiftCocycle_coboundary`,
  `diagRescaleEquiv_comp_unweightedForward_eq_weightedForward`,
  `weightedBiForwardShift_positivelyExpansive_iff`,
  `weightedBiForwardShift_symm_positivelyExpansive_iff`,
  `weightedBiForwardShift_expansive_tfae`.
- **Unilateral shifts, bilateral backward shifts, and Banach-space counterexample**:
  `uniForwardShift_positivelyExpansive_iff`,
  `not_isPositivelyExpansiveCLM_uniBackwardShift_of_unitZero`,
  `weightedBiBackwardShift_positivelyExpansive_iff`,
  `weightedBiBackwardShift_symm_positivelyExpansive_iff`,
  `weightedBiBackwardShift_expansive_tfae`, `isExpansiveCLM_of_positivelyExpansive_or_symm`,
  `hyperbolicProdEquiv`, `isExpansiveCLM_hyperbolicProdEquiv_and_not_pos`.

## Source correspondence

Corresponds to Section 5 (`\label{TEWS}`, lines 1954–2132) of `Manuscript.tex`
(`arXiv:2403.02843v2`):
- Shift operators on $\omega(\mathbb{Z})$ and inverse formulas (L1959–1990):
  `omegaBiForwardShift`, `omegaBiBackwardShift`, `omegaBiForwardShift_symm_eq_backwardShift`,
  `omegaBiBackwardShift_symm_eq_forwardShift`, `omegaIsFrechetSequenceSpace`,
  `omegaHasBilateralBasisInt`.
- Definition 40 (`\label{topologicallyEXPANsive}`, L1994–2000):
  `isPositivelyExpansiveWithSeminorms_iff_pos_nat`, `isPositivelyExpansiveCLM_iff_pos_nat`,
  together with `WithSeminorms.isPositivelyExpansiveCLM_iff`.
- Theorem 41 (`\label{shift_space}`, L2002–2056): `unweightedBiForwardShift_expansive_tfae`.
- Forward-shift cocycle and conjugacy diagram (L2058–2082) & Theorem 42 (`\label{shift_space_w}`,
  L2084–2101): `forwardShiftCocycle`, `forwardShiftCocycle_coboundary`,
  `diagRescaleEquiv_comp_unweightedForward_eq_weightedForward`,
  `weightedBiForwardShift_expansive_tfae`.
- Remark 43(a)(b)(c) (L2103–2122): `unweightedBiForwardShift_positivelyExpansive_iff`,
  `unweightedBiForwardShift_symm_positivelyExpansive_iff`,
  `weightedBiForwardShift_positivelyExpansive_iff`,
  `weightedBiForwardShift_symm_positivelyExpansive_iff`,
  `uniForwardShift_positivelyExpansive_iff`, `weightedBiBackwardShift_expansive_tfae`,
  `weightedBiBackwardShift_positivelyExpansive_iff`,
  `weightedBiBackwardShift_symm_positivelyExpansive_iff`,
  `not_isPositivelyExpansiveCLM_uniBackwardShift_of_unitZero`.
- Remark 44 (L2124–2132): `isExpansiveCLM_of_positivelyExpansive_or_symm`,
  `hyperbolicProdEquiv`, `isExpansiveCLM_hyperbolicProdEquiv_and_not_pos`.

Köthe sequence space applications (Corollary 45 and Example 46) are formalized in
`Papers/arxiv_2403_02843/KotheWeightedShifts.lean`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2403_02843

/-! ### Section 1: Shift Operators on $\omega(\mathbb{Z})$ and Positive Expansivity Bridge -/

section OmegaShiftsAndPositiveExpansivity

/-- The invertible bilateral weighted forward shift $F_w(x)_n = w_{n-1} x_{n-1}$ on the full
sequence space $\omega(\mathbb{Z}) = (\mathbb{Z} \to \mathbb{K})$. -/
def omegaBiForwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0) :
    (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜) where
  toFun x n := w (n - 1) * x (n - 1)
  invFun x n := (w n)⁻¹ * x (n + 1)
  left_inv x := funext fun n ↦ by simp [add_sub_cancel_right, inv_mul_cancel_left₀ (hw n)]
  right_inv x := funext fun n ↦ by simp [sub_add_cancel, mul_inv_cancel_left₀ (hw (n - 1))]
  map_add' x y := funext fun n ↦ by simp [mul_add]
  map_smul' c x := funext fun n ↦ by simp [mul_left_comm]
  continuous_toFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply (n - 1))
  continuous_invFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply (n + 1))

/-- Definitional unfolding of `omegaBiForwardShift`. -/
theorem omegaBiForwardShift_def {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) : omegaBiForwardShift w hw x = fun n ↦ w (n - 1) * x (n - 1) := by rfl

@[simp, grind =]
theorem omegaBiForwardShift_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) (n : ℤ) : omegaBiForwardShift w hw x n = w (n - 1) * x (n - 1) := by rfl

@[simp, grind =]
theorem omegaBiForwardShift_symm_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) (n : ℤ) : (omegaBiForwardShift w hw).symm x n = (w n)⁻¹ * x (n + 1) := by rfl

/-- The invertible bilateral weighted backward shift $B_w(x)_n = w_{n+1} x_{n+1}$ on the full
sequence space $\omega(\mathbb{Z}) = (\mathbb{Z} \to \mathbb{K})$. -/
def omegaBiBackwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0) :
    (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜) where
  toFun x n := w (n + 1) * x (n + 1)
  invFun x n := (w n)⁻¹ * x (n - 1)
  left_inv x := funext fun n ↦ by simp [sub_add_cancel, inv_mul_cancel_left₀ (hw n)]
  right_inv x := funext fun n ↦ by simp [add_sub_cancel_right, mul_inv_cancel_left₀ (hw (n + 1))]
  map_add' x y := funext fun n ↦ by simp [mul_add]
  map_smul' c x := funext fun n ↦ by simp [mul_left_comm]
  continuous_toFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply (n + 1))
  continuous_invFun := continuous_pi fun n ↦ continuous_const.mul (continuous_apply (n - 1))

/-- Definitional unfolding of `omegaBiBackwardShift`. -/
theorem omegaBiBackwardShift_def {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) : omegaBiBackwardShift w hw x = fun n ↦ w (n + 1) * x (n + 1) := by rfl

@[simp, grind =]
theorem omegaBiBackwardShift_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) (n : ℤ) : omegaBiBackwardShift w hw x n = w (n + 1) * x (n + 1) := by rfl

@[simp, grind =]
theorem omegaBiBackwardShift_symm_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (x : ℤ → 𝕜) (n : ℤ) : (omegaBiBackwardShift w hw).symm x n = (w n)⁻¹ * x (n - 1) := by rfl

/-- On $\omega(\mathbb{Z})$, the inverse of $F_w$ is $B_v$ where $v_n = (w_{n-1})^{-1}$. -/
theorem omegaBiForwardShift_symm_eq_backwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ n : ℤ, w n ≠ 0) :
    (omegaBiForwardShift w hw).symm =
      omegaBiBackwardShift (fun n ↦ (w (n - 1))⁻¹) (fun n ↦ inv_ne_zero (hw (n - 1))) := by
  ext x n
  simp [add_sub_cancel_right]

/-- On $\omega(\mathbb{Z})$, the inverse of $B_w$ is $F_u$ where $u_n = (w_{n+1})^{-1}$. -/
theorem omegaBiBackwardShift_symm_eq_forwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ n : ℤ, w n ≠ 0) :
    (omegaBiBackwardShift w hw).symm =
      omegaBiForwardShift (fun n ↦ (w (n + 1))⁻¹) (fun n ↦ inv_ne_zero (hw (n + 1))) := by
  ext x n
  simp [sub_add_cancel]

/-- Canonical Fréchet sequence space structure on $\omega(\mathbb{Z}) = (\mathbb{Z} \to \mathbb{K})$
equipped with the product topology and coordinate projections. -/
@[instance_reducible] def omegaIsFrechetSequenceSpace (𝕜 : Type*) [RCLike 𝕜] :
    SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ (ℤ → 𝕜) where
  toIsFrechetSpace :=
    @IsFrechetSpace.pi 𝕜 ℤ _ _ (fun _ ↦ 𝕜) _ _ _ (fun _ ↦ IsFrechetSpace.of_normed)
  coord n := ContinuousLinearMap.proj n
  coord_injective _ _ h := funext fun n ↦ congrFun h n

@[simp, grind =]
theorem omegaSeqCoord_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℤ) (x : ℤ → 𝕜) :
    @SequenceSpace.seqCoord 𝕜 ℤ (ℤ → 𝕜) _ _ _ _ (omegaIsFrechetSequenceSpace 𝕜) n x = x n := by rfl

/-- Canonical bilateral basis `(Pi.single n 1)_{n ∈ ℤ}` on $\omega(\mathbb{Z})$. -/
@[instance_reducible] def omegaHasBilateralBasisInt (𝕜 : Type*) [RCLike 𝕜] :
    @SequenceSpace.HasBilateralBasisInt 𝕜 _ (ℤ → 𝕜) _ _ _ (omegaIsFrechetSequenceSpace 𝕜) := by
  let _ := omegaIsFrechetSequenceSpace 𝕜
  exact {
    e := fun n ↦ Pi.single n 1
    coord_e := fun i j ↦ by simp [Pi.single_apply]
    tendsto_partialSum := fun x ↦ by
      rw [tendsto_pi_nhds]
      intro i
      refine tendsto_const_nhds.congr' ?_
      refine eventually_prod_iff.mpr
        ⟨fun m : ℕ ↦ -(m : ℤ) ≤ i,
          eventually_atTop.mpr ⟨(-i).toNat, fun m hm ↦ by omega⟩,
         fun n : ℕ ↦ i ≤ (n : ℤ),
          eventually_atTop.mpr ⟨i.toNat, fun n hn ↦ by omega⟩, ?_⟩
      intro m hm n hn
      have hi : i ∈ Finset.Icc (-(m : ℤ)) (n : ℤ) := Finset.mem_Icc.mpr ⟨hm, hn⟩
      dsimp only
      symm
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi'
        exact absurd hi hi' }

/-- The canonical bilateral basis vectors of $\omega(\mathbb{Z})$ are `Pi.single n 1`. -/
@[simp, grind =]
theorem omegaHasBilateralBasisInt_e {𝕜 : Type*} [RCLike 𝕜] (n : ℤ) :
    @SequenceSpace.HasBilateralBasisInt.e 𝕜 _ (ℤ → 𝕜) _ _ _
      (omegaIsFrechetSequenceSpace 𝕜) (omegaHasBilateralBasisInt 𝕜) n = Pi.single n 1 := by rfl

private lemma bddAbove_range_nat_iff_pos (f : ℕ → ℝ) :
    BddAbove (Set.range f) ↔ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = f n} := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun _ ⟨n, _, hval⟩ ↦ hval ▸ hM ⟨n, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M (f 0), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact le_max_right _ _
    · exact (hM ⟨n, Nat.one_le_iff_ne_zero.mpr hn, rfl⟩).trans (le_max_left _ _)

private lemma bddAbove_pos_nat_iff_range_add_one (f : ℕ → ℝ) :
    BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = f n} ↔
      BddAbove (Set.range fun n : ℕ ↦ f (n + 1)) := by
  have hset : {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = f n} = Set.range fun n : ℕ ↦ f (n + 1) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n - 1, by congr 1; omega⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by omega, rfl⟩
  rw [hset]

private lemma bddAbove_range_nat_iff_drop_prefix (f : ℕ → ℝ) (N : ℕ) :
    BddAbove (Set.range f) ↔ BddAbove {val : ℝ | ∃ n : ℕ, N ≤ n ∧ val = f n} := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun _ ⟨n, _, hval⟩ ↦ hval ▸ hM ⟨n, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ f), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact (Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    · exact (hM ⟨n, not_lt.mp hn, rfl⟩).trans (le_max_left _ _)

/-- Equivalence between `Dynamics.IsPositivelyExpansiveWithSeminorms` (unboundedness over all
$n \in \mathbb{N}_0$) and unboundedness over strictly positive integers $n \ge 1$. -/
theorem isPositivelyExpansiveWithSeminorms_iff_pos_nat {𝕜 X ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι)
    (T : X →L[𝕜] X) :
    Dynamics.IsPositivelyExpansiveWithSeminorms p T ↔
      ∀ x : X, x ≠ 0 → ∃ α : ι,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = p α ((T ^ n) x)} := by
  rw [Dynamics.isPositivelyExpansiveWithSeminorms_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun α ↦ not_congr ?_
  exact bddAbove_range_nat_iff_pos fun n ↦ p α ((T ^ n) x)

/-- Equivalence between `Dynamics.IsPositivelyExpansiveCLM` (unboundedness over all
$n \in \mathbb{N}_0$) and unboundedness over strictly positive integers $n \ge 1$. -/
theorem isPositivelyExpansiveCLM_iff_pos_nat {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    Dynamics.IsPositivelyExpansiveCLM T ↔
      ∀ x : X, x ≠ 0 → ∃ q : Seminorm 𝕜 X, Continuous q ∧
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧ val = q ((T ^ n) x)} := by
  rw [Dynamics.isPositivelyExpansiveCLM_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦ not_congr ?_
  exact bddAbove_range_nat_iff_pos fun n ↦ q ((T ^ n) x)

/-- For any invertible operator $T$ on a topological module $X$, topological positive expansivity of
$T$ or $T^{-1}$ implies topological expansivity of $T$. -/
theorem isExpansiveCLM_of_positivelyExpansive_or_symm {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] {T : X ≃L[𝕜] X}
    (h : Dynamics.IsPositivelyExpansiveCLM (T : X →L[𝕜] X) ∨
      Dynamics.IsPositivelyExpansiveCLM (T.symm : X →L[𝕜] X)) :
    Dynamics.IsExpansiveCLM T :=
  h.elim Dynamics.IsPositivelyExpansiveCLM.isExpansiveCLM fun hsymm ↦
    (Dynamics.isExpansiveCLM_symm_iff T).mpr hsymm.isExpansiveCLM

end OmegaShiftsAndPositiveExpansivity

/-! ### Section 2: Unweighted Bilateral Forward Shifts on Fréchet Sequence Spaces -/

section UnweightedBilateralForwardShift

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_coord_ne_zero_of_ne_zero_int {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] {x : X} (hx : x ≠ 0) :
    ∃ j : ℤ, SequenceSpace.seqCoord 𝕜 ℤ j x ≠ 0 := by
  by_contra! h0
  exact hx ((SequenceSpace.IsFrechetSequenceSpace.eq_zero_iff (𝕜 := 𝕜) (J := ℤ)).mpr h0)

variable (X : Type*) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]

/-- Characterization of topological positive expansivity for an invertible unweighted bilateral
forward shift $F$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral basis. -/
theorem unweightedBiForwardShift_positivelyExpansive_iff
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜)))
    (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜))) :
    Dynamics.IsPositivelyExpansiveCLM
        (SequenceSpace.biForwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜)) (fun _ ↦ one_ne_zero) hmem hinv :
          X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove (Set.range fun n : ℕ ↦
        q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))) := by
  let F := SequenceSpace.biForwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜)) (fun _ ↦ one_ne_zero) hmem hinv
  rw [hq.isPositivelyExpansiveCLM_iff, Dynamics.isPositivelyExpansiveWithSeminorms_iff]
  constructor
  · intro hpe
    obtain ⟨k, hunb⟩ := hpe (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0)
      (SequenceSpace.HasBilateralBasisInt.e_ne_zero (𝕜 := 𝕜) 0)
    refine ⟨k, fun ⟨M, hM⟩ ↦ hunb ?_⟩
    rw [bddAbove_range_nat_iff_pos, bddAbove_pos_nat_iff_range_add_one]
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpow : ((F : X →L[𝕜] X) ^ (n + 1))
        (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) =
        SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1) := by
      rw [SequenceSpace.biForwardShiftCLE_toContinuousLinearMap,
        SequenceSpace.biForwardShiftCLM_pow_e]
      simp [Nat.cast_add, Nat.cast_one]
    dsimp only
    rw [hpow]
    exact hM ⟨n, rfl⟩
  · rintro ⟨k, hunb⟩ x hx
    obtain ⟨m_k, D, hD, hbd⟩ :=
      SequenceSpace.HasBilateralBasisInt.exists_bound_coord_smul_e hq hq_mono k
    obtain ⟨j, hj⟩ := exists_coord_ne_zero_of_ne_zero_int (𝕜 := 𝕜) hx
    have hj_pos : 0 < ‖SequenceSpace.seqCoord 𝕜 ℤ j x‖ := norm_pos_iff.mpr hj
    refine ⟨m_k, fun ⟨M, hM⟩ ↦ hunb ?_⟩
    rw [bddAbove_range_nat_iff_drop_prefix _ (j - 1).toNat]
    refine ⟨D * max M 0 / ‖SequenceSpace.seqCoord 𝕜 ℤ j x‖, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hnj : j ≤ (n : ℤ) + 1 := by omega
    let m : ℕ := ((n : ℤ) + 1 - j).toNat
    have hmj : (m : ℤ) + j = (n : ℤ) + 1 := by omega
    have hcoord : SequenceSpace.seqCoord 𝕜 ℤ ((m : ℤ) + j) (((F : X →L[𝕜] X) ^ m) x) =
        SequenceSpace.seqCoord 𝕜 ℤ j x := by
      rw [SequenceSpace.biForwardShiftCLE_toContinuousLinearMap,
        SequenceSpace.coord_biForwardShiftCLM_pow]
      simp [add_sub_cancel_left]
    have hstep := hbd (((F : X →L[𝕜] X) ^ m) x) ((m : ℤ) + j)
    rw [hcoord, hmj, map_smul_eq_mul] at hstep
    have hleM : q m_k (((F : X →L[𝕜] X) ^ m) x) ≤ max M 0 :=
      (hM ⟨m, rfl⟩).trans (le_max_left _ _)
    rw [le_div_iff₀ hj_pos, mul_comm]
    exact hstep.trans (mul_le_mul_of_nonneg_left hleM hD.le)

/-- Characterization of topological positive expansivity for the inverse $F^{-1}$ of an invertible
unweighted bilateral forward shift $F$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical
bilateral basis. -/
theorem unweightedBiForwardShift_symm_positivelyExpansive_iff
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜)))
    (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜))) :
    Dynamics.IsPositivelyExpansiveCLM
        ((SequenceSpace.biForwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜))
          (fun _ ↦ one_ne_zero) hmem hinv).symm : X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove (Set.range fun n : ℕ ↦
        q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((n : ℤ) + 1)))) := by
  let F := SequenceSpace.biForwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜)) (fun _ ↦ one_ne_zero) hmem hinv
  rw [hq.isPositivelyExpansiveCLM_iff, Dynamics.isPositivelyExpansiveWithSeminorms_iff]
  constructor
  · intro hpe
    obtain ⟨k, hunb⟩ := hpe (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0)
      (SequenceSpace.HasBilateralBasisInt.e_ne_zero (𝕜 := 𝕜) 0)
    refine ⟨k, fun ⟨M, hM⟩ ↦ hunb ?_⟩
    rw [bddAbove_range_nat_iff_pos, bddAbove_pos_nat_iff_range_add_one]
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpow : ((F.symm : X →L[𝕜] X) ^ (n + 1))
        (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) =
        SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((n : ℤ) + 1)) := by
      rw [SequenceSpace.biForwardShiftCLE_symm_pow_e]
      simp [Nat.cast_add, Nat.cast_one]
    dsimp only
    rw [hpow]
    exact hM ⟨n, rfl⟩
  · rintro ⟨k, hunb⟩ x hx
    obtain ⟨m_k, D, hD, hbd⟩ :=
      SequenceSpace.HasBilateralBasisInt.exists_bound_coord_smul_e hq hq_mono k
    obtain ⟨j, hj⟩ := exists_coord_ne_zero_of_ne_zero_int (𝕜 := 𝕜) hx
    have hj_pos : 0 < ‖SequenceSpace.seqCoord 𝕜 ℤ j x‖ := norm_pos_iff.mpr hj
    refine ⟨m_k, fun ⟨M, hM⟩ ↦ hunb ?_⟩
    rw [bddAbove_range_nat_iff_drop_prefix _ (-j - 1).toNat]
    refine ⟨D * max M 0 / ‖SequenceSpace.seqCoord 𝕜 ℤ j x‖, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hnj : -((n : ℤ) + 1) ≤ j := by omega
    let m : ℕ := (j + ((n : ℤ) + 1)).toNat
    have hmj : j - (m : ℤ) = -((n : ℤ) + 1) := by omega
    have hcoord : SequenceSpace.seqCoord 𝕜 ℤ (j - (m : ℤ)) (((F.symm : X →L[𝕜] X) ^ m) x) =
        SequenceSpace.seqCoord 𝕜 ℤ j x := by
      rw [SequenceSpace.coord_biForwardShiftCLE_symm_pow]
      simp [sub_add_cancel]
    have hstep := hbd (((F.symm : X →L[𝕜] X) ^ m) x) (j - (m : ℤ))
    rw [hcoord, hmj, map_smul_eq_mul] at hstep
    have hleM : q m_k (((F.symm : X →L[𝕜] X) ^ m) x) ≤ max M 0 :=
      (hM ⟨m, rfl⟩).trans (le_max_left _ _)
    rw [le_div_iff₀ hj_pos, mul_comm]
    exact hstep.trans (mul_le_mul_of_nonneg_left hleM hD.le)

/-- Characterization of topological expansivity for an invertible unweighted bilateral forward
shift $F$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral basis. -/
theorem unweightedBiForwardShift_expansive_tfae
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜)))
    (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X (fun _ : ℤ ↦ (1 : 𝕜))) :
    let F := SequenceSpace.biForwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜)) (fun _ ↦ one_ne_zero) hmem hinv
    List.TFAE [
      Dynamics.IsExpansiveCLM F,
      ∃ k : ℕ,
        ¬ BddAbove (Set.range fun n : ℕ ↦
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))) ∨
        ¬ BddAbove (Set.range fun n : ℕ ↦
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((n : ℤ) + 1)))),
      Dynamics.IsPositivelyExpansiveCLM (F : X →L[𝕜] X) ∨
        Dynamics.IsPositivelyExpansiveCLM (F.symm : X →L[𝕜] X) ] := by
  intro F
  tfae_have 1 → 2 := by
    intro hexp
    rw [hq.isExpansiveCLM_iff, Dynamics.isExpansiveWithSeminorms_iff] at hexp
    obtain ⟨k, hunb⟩ := hexp (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0)
      (SequenceSpace.HasBilateralBasisInt.e_ne_zero (𝕜 := 𝕜) 0)
    refine ⟨k, ?_⟩
    by_contra! hbd
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := hbd
    refine hunb ⟨max (q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0))
      (max M₁ M₂), ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rcases m with (_ | n) | n
    · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero]
      change q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) ≤ _
      exact le_max_left _ _
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      rw [Dynamics.cle_pow_apply_eq_clm_pow_apply]
      have hpow : ((F : X →L[𝕜] X) ^ (n + 1))
          (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) =
          SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1) := by
        rw [SequenceSpace.biForwardShiftCLE_toContinuousLinearMap,
          SequenceSpace.biForwardShiftCLM_pow_e]
        simp [Nat.cast_add, Nat.cast_one]
      rw [hpow]
      exact (hM₁ ⟨n, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [show F ^ Int.negSucc n = F.symm ^ (n + 1) by
        change F ^ Int.negSucc n = F⁻¹ ^ (n + 1); rw [zpow_negSucc, inv_pow]]
      rw [Dynamics.cle_pow_apply_eq_clm_pow_apply]
      have hpow : ((F.symm : X →L[𝕜] X) ^ (n + 1))
          (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0) =
          SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((n : ℤ) + 1)) := by
        rw [SequenceSpace.biForwardShiftCLE_symm_pow_e]
        simp [Nat.cast_add, Nat.cast_one]
      rw [hpow]
      exact (hM₂ ⟨n, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  tfae_have 2 → 3 := by
    rintro ⟨k, hpos | hneg⟩
    · exact Or.inl ((unweightedBiForwardShift_positivelyExpansive_iff X hq hq_mono hmem hinv).mpr
        ⟨k, hpos⟩)
    · exact Or.inr ((unweightedBiForwardShift_symm_positivelyExpansive_iff X hq hq_mono hmem
        hinv).mpr ⟨k, hneg⟩)
  tfae_have 3 → 1 := by
    rintro (hpos | hneg)
    · exact hpos.isExpansiveCLM
    · exact (Dynamics.isExpansiveCLM_symm_iff F).mpr hneg.isExpansiveCLM
  tfae_finish

end UnweightedBilateralForwardShift

/-! ### Section 3: Forward-Shift Diagonal Rescaling and Weighted Bilateral Forward Shifts -/

section WeightedBilateralForwardShift

/-- The bilateral forward-shift diagonal rescaling cocycle $v : \mathbb{Z} \to \mathbb{K}$
associated to a weight sequence $w : \mathbb{Z} \to \mathbb{K}$, given by
$v_n = (\prod_{\nu=n}^0 w_\nu)^{-1}$ for $n \le 0$, $v_1 = 1$, and
$v_n = \prod_{\nu=1}^{n-1} w_\nu$ for $n \ge 2$. -/
def forwardShiftCocycle {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (n : ℤ) : 𝕜 :=
  if n ≤ 0 then (∏ ν ∈ Finset.Icc n (0 : ℤ), w ν)⁻¹
  else if n = 1 then 1
  else ∏ ν ∈ Finset.Ico (1 : ℤ) n, w ν

/-- Definitional unfolding of `forwardShiftCocycle`. -/
theorem forwardShiftCocycle_def {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (n : ℤ) :
    forwardShiftCocycle w n =
      if n ≤ 0 then (∏ ν ∈ Finset.Icc n (0 : ℤ), w ν)⁻¹
      else if n = 1 then 1
      else ∏ ν ∈ Finset.Ico (1 : ℤ) n, w ν := by rfl

/-- Evaluation of `forwardShiftCocycle` for $n \le 0$. -/
@[simp, grind =]
theorem forwardShiftCocycle_of_nonpos {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) {n : ℤ} (hn : n ≤ 0) :
    forwardShiftCocycle w n = (∏ ν ∈ Finset.Icc n (0 : ℤ), w ν)⁻¹ := by
  rw [forwardShiftCocycle_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Evaluation of `forwardShiftCocycle` at $n = 1$. -/
@[simp, grind =]
theorem forwardShiftCocycle_one {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) :
    forwardShiftCocycle w 1 = 1 := by
  rw [forwardShiftCocycle_def]; simp

/-- Evaluation of `forwardShiftCocycle` for $n \ge 2$. -/
theorem forwardShiftCocycle_of_two_le {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) {n : ℤ} (hn : 2 ≤ n) :
    forwardShiftCocycle w n = ∏ ν ∈ Finset.Ico (1 : ℤ) n, w ν := by
  rw [forwardShiftCocycle_def]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

/-- Evaluation of `forwardShiftCocycle` at $(n : \mathbb{Z}) + 1$ for any $n : \mathbb{N}$. -/
theorem forwardShiftCocycle_natCast_add_one {𝕜 : Type*} [Field 𝕜] (w : ℤ → 𝕜) (n : ℕ) :
    forwardShiftCocycle w ((n : ℤ) + 1) = ∏ ν ∈ Finset.Icc (1 : ℤ) (n : ℤ), w ν := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h2 : (2 : ℤ) ≤ (n : ℤ) + 1 := by omega
    rw [forwardShiftCocycle_of_two_le w h2]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega

/-- Every entry of `forwardShiftCocycle w` is nonzero when `w` is a sequence of nonzero scalars. -/
theorem forwardShiftCocycle_ne_zero {𝕜 : Type*} [Field 𝕜] {w : ℤ → 𝕜} (hw : ∀ n : ℤ, w n ≠ 0)
    (n : ℤ) : forwardShiftCocycle w n ≠ 0 := by
  rw [forwardShiftCocycle_def]
  split_ifs
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _)
  · exact one_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _

/-- Coboundary identity $v_j = w_{j-1} v_{j-1}$ for `forwardShiftCocycle`. -/
theorem forwardShiftCocycle_coboundary {𝕜 : Type*} [Field 𝕜] {w : ℤ → 𝕜} (hw : ∀ n : ℤ, w n ≠ 0)
    (j : ℤ) : forwardShiftCocycle w j = w (j - 1) * forwardShiftCocycle w (j - 1) := by
  by_cases hj0 : j ≤ 0
  · have hj1 : j - 1 ≤ 0 := by omega
    rw [forwardShiftCocycle_of_nonpos w hj0, forwardShiftCocycle_of_nonpos w hj1]
    have hsplit : Finset.Icc (j - 1) (0 : ℤ) = insert (j - 1) (Finset.Icc j (0 : ℤ)) := by
      ext ν; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : j - 1 ∉ Finset.Icc j (0 : ℤ) := by simp
    rw [hsplit, Finset.prod_insert hnotmem, mul_inv, mul_inv_cancel_left₀ (hw (j - 1))]
  · by_cases hj1 : j = 1
    · subst hj1
      rw [forwardShiftCocycle_one, show (1 : ℤ) - 1 = 0 by ring,
        forwardShiftCocycle_of_nonpos w le_rfl]
      simp [mul_inv_cancel₀ (hw 0)]
    · have hj2 : 2 ≤ j := by omega
      by_cases hj_eq2 : j = 2
      · subst hj_eq2
        rw [forwardShiftCocycle_of_two_le w le_rfl, show (2 : ℤ) - 1 = 1 by ring,
          forwardShiftCocycle_one, mul_one]
        have hIco : Finset.Ico (1 : ℤ) 2 = {1} := by
          ext ν; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.prod_singleton]
      · have hj3 : 3 ≤ j := by omega
        have hj2' : 2 ≤ j - 1 := by omega
        rw [forwardShiftCocycle_of_two_le w hj2, forwardShiftCocycle_of_two_le w hj2']
        have hsplit : Finset.Ico (1 : ℤ) j = insert (j - 1) (Finset.Ico (1 : ℤ) (j - 1)) := by
          ext ν; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : j - 1 ∉ Finset.Ico (1 : ℤ) (j - 1) := by simp
        rw [hsplit, Finset.prod_insert hnotmem]

section ConjugacyAndWeightedForward

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma withSeminorms_diagRescale {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (v : ℤ → 𝕜) :
    WithSeminorms (fun k : ℕ ↦
      (q k).comp (SequenceSpace.diagRescaleEquiv (J := ℤ) v).toLinearMap) := by
  have hind : Topology.IsInducing
      (SequenceSpace.diagRescaleEquiv (𝕜 := 𝕜) (J := ℤ) (E := X) v).toLinearMap :=
    (SequenceSpace.diagRescaleEquiv (𝕜 := 𝕜) (J := ℤ) (E := X) v).toHomeomorph.isInducing
  exact hind.withSeminorms hq

/-- **Forward-shift diagonal rescaling conjugacy**: for an invertible bilateral weighted forward
shift $F_w : X \simeq_L X$ and $v = \text{forwardShiftCocycle } w$, the unweighted bilateral forward
shift $F$ is invertible on $X_v = \text{DiagRescale } \mathbb{K}\ \mathbb{Z}\ X\ v$ and satisfies
$F_w \circ \phi_v = \phi_v \circ F$. -/
theorem diagRescaleEquiv_comp_unweightedForward_eq_weightedForward (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X w) (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X w) :
    let v : ℤ → 𝕜 := forwardShiftCocycle w
    let hv : ∀ j : ℤ, v j ≠ 0 := forwardShiftCocycle_ne_zero hw
    let instFS : SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ (SequenceSpace.DiagRescale 𝕜 ℤ X v) :=
      SequenceSpace.DiagRescale.isFrechetSequenceSpace v hv
    ∃ (hmem1 : @SequenceSpace.IsBiForwardInv 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _
        instFS (fun _ ↦ 1))
      (hinv1 : @SequenceSpace.IsBiForwardSymmInv 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _
        instFS (fun _ ↦ 1)),
      ∀ y : SequenceSpace.DiagRescale 𝕜 ℤ X v,
        SequenceSpace.biForwardShiftCLE w hw hmem hinv (SequenceSpace.diagRescaleEquiv v y) =
          SequenceSpace.diagRescaleEquiv v
            (@SequenceSpace.biForwardShiftCLE 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _ instFS
              (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hmem1 hinv1 y) := by
  let v : ℤ → 𝕜 := forwardShiftCocycle w
  have hv : ∀ j : ℤ, v j ≠ 0 := forwardShiftCocycle_ne_zero hw
  let instFS : SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ (SequenceSpace.DiagRescale 𝕜 ℤ X v) :=
    SequenceSpace.DiagRescale.isFrechetSequenceSpace v hv
  have hmem1 : @SequenceSpace.IsBiForwardInv 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _
      instFS (fun _ ↦ 1) := fun y ↦
    ⟨⟨SequenceSpace.biForwardShiftCLE w hw hmem hinv y.toTarget⟩, fun j ↦ by
      rw [SequenceSpace.DiagRescale.coord_apply v hv, SequenceSpace.DiagRescale.coord_apply v hv,
        SequenceSpace.diagRescaleEquiv_apply, SequenceSpace.diagRescaleEquiv_apply,
        SequenceSpace.coord_biForwardShiftCLE, one_mul, ← mul_assoc]
      congr 1
      dsimp only [v]
      rw [forwardShiftCocycle_coboundary hw j, mul_inv, mul_comm (w (j - 1))⁻¹, mul_assoc,
        inv_mul_cancel₀ (hw (j - 1)), mul_one]⟩
  have hinv1 : @SequenceSpace.IsBiForwardSymmInv 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _
      instFS (fun _ ↦ 1) := fun y ↦
    ⟨⟨(SequenceSpace.biForwardShiftCLE w hw hmem hinv).symm y.toTarget⟩, fun j ↦ by
      rw [SequenceSpace.DiagRescale.coord_apply v hv, SequenceSpace.DiagRescale.coord_apply v hv,
        SequenceSpace.diagRescaleEquiv_apply, SequenceSpace.diagRescaleEquiv_apply,
        SequenceSpace.coord_biForwardShiftCLE_symm, inv_one, one_mul, ← mul_assoc]
      congr 1
      dsimp only [v]
      have hcob := forwardShiftCocycle_coboundary hw (j + 1)
      rw [add_sub_cancel_right] at hcob
      rw [hcob, mul_inv, mul_comm]⟩
  refine ⟨hmem1, hinv1, fun y ↦ SequenceSpace.IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ)
    fun j ↦ ?_⟩
  rw [SequenceSpace.coord_diagRescaleEquiv v hv, SequenceSpace.coord_biForwardShiftCLE,
    @SequenceSpace.coord_biForwardShiftCLE 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _ instFS,
    one_mul, SequenceSpace.coord_diagRescaleEquiv v hv y (j - 1), ← mul_assoc]
  exact congrArg (· * _) (forwardShiftCocycle_coboundary hw j).symm

private def rescaledBasisSeminorm {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (k : ℕ) (m : ℤ) : ℝ :=
  let v : ℤ → 𝕜 := forwardShiftCocycle w
  let hv : ∀ j : ℤ, v j ≠ 0 := forwardShiftCocycle_ne_zero hw
  let instFS := SequenceSpace.DiagRescale.isFrechetSequenceSpace (𝕜 := 𝕜) (E := X) v hv
  let instBasis := SequenceSpace.DiagRescale.hasBilateralBasisInt (𝕜 := 𝕜) (E := X) v hv
  ((q k).comp (SequenceSpace.diagRescaleEquiv (J := ℤ) v).toLinearMap)
    (@SequenceSpace.HasBilateralBasisInt.e 𝕜 _ (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _
      instFS instBasis m)

private lemma bddAbove_rescaled_pos_branch_iff {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X]
    [SequenceSpace.HasBilateralBasisInt 𝕜 X] {q : ℕ → Seminorm 𝕜 X} (w : ℤ → 𝕜)
    (hw : ∀ j : ℤ, w j ≠ 0) (k : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦ rescaledBasisSeminorm (q := q) w hw k ((n : ℤ) + 1)) ↔
      BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))} := by
  have hterm : ∀ n : ℕ, rescaledBasisSeminorm (q := q) w hw k ((n : ℤ) + 1) =
      (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
        q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1)) := fun n ↦ by
    dsimp only [rescaledBasisSeminorm, Seminorm.comp_apply]
    change q k (SequenceSpace.diagRescaleEquiv (forwardShiftCocycle w) _) = _
    rw [SequenceSpace.diagRescaleEquiv_e _ (forwardShiftCocycle_ne_zero hw), map_smul_eq_mul,
      forwardShiftCocycle_natCast_add_one, norm_prod]
  have hset : (Set.range fun n : ℕ ↦ rescaledBasisSeminorm (q := q) w hw k ((n : ℤ) + 1)) =
      {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))} ∪
      {q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 1)} := by
    ext val
    simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rw [hterm]
      rcases eq_or_ne n 0 with rfl | hn
      · right; simp
      · left; exact ⟨n, Nat.one_le_iff_ne_zero.mpr hn, rfl⟩
    · rintro (⟨n, _, rfl⟩ | rfl)
      · exact ⟨n, hterm n⟩
      · refine ⟨0, ?_⟩; rw [hterm 0]; simp
  rw [hset, bddAbove_union]
  simp [bddAbove_singleton]

private lemma bddAbove_rescaled_neg_branch_iff {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X]
    [SequenceSpace.HasBilateralBasisInt 𝕜 X] {q : ℕ → Seminorm 𝕜 X} (w : ℤ → 𝕜)
    (hw : ∀ j : ℤ, w j ≠ 0) (k : ℕ) :
    BddAbove (Set.range fun n : ℕ ↦ rescaledBasisSeminorm (q := q) w hw k (-((n : ℤ) + 1))) ↔
      BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹ *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))} := by
  have hterm : ∀ n : ℕ, rescaledBasisSeminorm (q := q) w hw k (-((n : ℤ) + 1)) =
      (∏ i ∈ Finset.Icc (-((n : ℤ) + 1)) 0, ‖w i‖)⁻¹ *
        q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-((n : ℤ) + 1))) := fun n ↦ by
    dsimp only [rescaledBasisSeminorm, Seminorm.comp_apply]
    change q k (SequenceSpace.diagRescaleEquiv (forwardShiftCocycle w) _) = _
    rw [SequenceSpace.diagRescaleEquiv_e _ (forwardShiftCocycle_ne_zero hw), map_smul_eq_mul,
      forwardShiftCocycle_of_nonpos w (by omega), norm_inv, norm_prod]
  have hset : {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹ *
        q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))} =
      (Set.range fun n : ℕ ↦ rescaledBasisSeminorm (q := q) w hw k (-((n : ℤ) + 1))) ∪
      {‖w 0‖⁻¹ * q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) 0)} := by
    ext val
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases eq_or_ne n 1 with rfl | hn1
      · right; simp
      · left
        refine ⟨n - 2, ?_⟩
        rw [hterm (n - 2), show -(((n - 2 : ℕ) : ℤ) + 1) = -(n : ℤ) + 1 by omega]
    · rintro (⟨m, rfl⟩ | rfl)
      · rw [hterm m]
        exact ⟨m + 2, by omega, by rw [show -(((m + 2 : ℕ) : ℤ)) + 1 = -((m : ℤ) + 1) by omega]⟩
      · exact ⟨1, le_rfl, by simp⟩
  rw [hset, bddAbove_union]
  simp [bddAbove_singleton]

/-- Characterization of topological positive expansivity for an invertible bilateral weighted
forward shift $F_w$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral basis. -/
theorem weightedBiForwardShift_positivelyExpansive_iff (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X w) (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X w) :
    Dynamics.IsPositivelyExpansiveCLM
        (SequenceSpace.biForwardShiftCLE w hw hmem hinv : X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))} := by
  let v := forwardShiftCocycle w
  have hv := forwardShiftCocycle_ne_zero hw
  obtain ⟨hmem1, hinv1, hconj⟩ :=
    diagRescaleEquiv_comp_unweightedForward_eq_weightedForward X w hw hmem hinv
  let instFS := SequenceSpace.DiagRescale.isFrechetSequenceSpace (𝕜 := 𝕜) (E := X) v hv
  let F_v := @SequenceSpace.biForwardShiftCLE 𝕜 (SequenceSpace.DiagRescale 𝕜 ℤ X v) _ _ _ _ instFS
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hmem1 hinv1
  have hconj' : ∀ y : SequenceSpace.DiagRescale 𝕜 ℤ X v,
      SequenceSpace.diagRescaleEquiv v ((F_v : _ →L[𝕜] _) y) =
        (SequenceSpace.biForwardShiftCLE w hw hmem hinv : X →L[𝕜] X)
          (SequenceSpace.diagRescaleEquiv v y) := fun y ↦ (hconj y).symm
  rw [← Dynamics.isPositivelyExpansiveCLM_iff_of_conjugate hconj',
    @unweightedBiForwardShift_positivelyExpansive_iff 𝕜 _ (SequenceSpace.DiagRescale 𝕜 ℤ X v)
      _ _ _ instFS (SequenceSpace.DiagRescale.hasBilateralBasisInt v hv)
      (fun k ↦ (q k).comp (SequenceSpace.diagRescaleEquiv (J := ℤ) v).toLinearMap)
      (withSeminorms_diagRescale hq v)
      (fun a b hab y ↦ hq_mono hab (SequenceSpace.diagRescaleEquiv v y)) hmem1 hinv1]
  exact exists_congr fun k ↦ not_congr (bddAbove_rescaled_pos_branch_iff (q := q) w hw k)

/-- Characterization of topological positive expansivity for the inverse $F_w^{-1}$ of an invertible
bilateral weighted forward shift $F_w$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical
bilateral basis. -/
theorem weightedBiForwardShift_symm_positivelyExpansive_iff (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X w) (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((SequenceSpace.biForwardShiftCLE w hw hmem hinv).symm : X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹ *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))} := by
  obtain ⟨hmem1, hinv1, hconj⟩ :=
    diagRescaleEquiv_comp_unweightedForward_eq_weightedForward X w hw hmem hinv
  have hv := forwardShiftCocycle_ne_zero hw
  let instFS := SequenceSpace.DiagRescale.isFrechetSequenceSpace (𝕜 := 𝕜) (E := X)
    (forwardShiftCocycle w) hv
  let F_v := @SequenceSpace.biForwardShiftCLE 𝕜
    (SequenceSpace.DiagRescale 𝕜 ℤ X (forwardShiftCocycle w)) _ _ _ _ instFS
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hmem1 hinv1
  let F_w := SequenceSpace.biForwardShiftCLE w hw hmem hinv
  have hconj_symm : ∀ y : SequenceSpace.DiagRescale 𝕜 ℤ X (forwardShiftCocycle w),
      SequenceSpace.diagRescaleEquiv (forwardShiftCocycle w) ((F_v.symm : _ →L[𝕜] _) y) =
        (F_w.symm : X →L[𝕜] X) (SequenceSpace.diagRescaleEquiv (forwardShiftCocycle w) y) :=
    fun y ↦ F_w.injective <| by
      change F_w (SequenceSpace.diagRescaleEquiv _ (F_v.symm y)) =
        F_w (F_w.symm (SequenceSpace.diagRescaleEquiv _ y))
      rw [hconj (F_v.symm y), F_v.apply_symm_apply, F_w.apply_symm_apply]
  rw [← Dynamics.isPositivelyExpansiveCLM_iff_of_conjugate hconj_symm,
    @unweightedBiForwardShift_symm_positivelyExpansive_iff 𝕜 _
      (SequenceSpace.DiagRescale 𝕜 ℤ X (forwardShiftCocycle w))
      _ _ _ instFS (SequenceSpace.DiagRescale.hasBilateralBasisInt (forwardShiftCocycle w) hv)
      (fun k ↦ (q k).comp
        (SequenceSpace.diagRescaleEquiv (J := ℤ) (forwardShiftCocycle w)).toLinearMap)
      (withSeminorms_diagRescale hq (forwardShiftCocycle w))
      (fun a b hab y ↦ hq_mono hab (SequenceSpace.diagRescaleEquiv _ y)) hmem1 hinv1]
  exact exists_congr fun k ↦ not_congr (bddAbove_rescaled_neg_branch_iff (q := q) w hw k)

/-- **Characterization of topological expansivity for invertible bilateral weighted forward shifts**
on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral basis. -/
theorem weightedBiForwardShift_expansive_tfae (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiForwardInv 𝕜 X w) (hinv : SequenceSpace.IsBiForwardSymmInv 𝕜 X w) :
    let F_w := SequenceSpace.biForwardShiftCLE w hw hmem hinv
    List.TFAE [
      Dynamics.IsExpansiveCLM F_w,
      ∃ k : ℕ,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖w i‖) *
            q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))} ∨
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖w i‖)⁻¹ *
            q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))},
      Dynamics.IsPositivelyExpansiveCLM (F_w : X →L[𝕜] X) ∨
        Dynamics.IsPositivelyExpansiveCLM (F_w.symm : X →L[𝕜] X) ] := by
  intro F_w
  tfae_have 2 ↔ 3 := by
    rw [exists_or, weightedBiForwardShift_positivelyExpansive_iff X hq hq_mono w hw hmem hinv,
      weightedBiForwardShift_symm_positivelyExpansive_iff X hq hq_mono w hw hmem hinv]
  tfae_have 3 → 1 := isExpansiveCLM_of_positivelyExpansive_or_symm
  tfae_have 1 → 2 := by
    intro hexp
    rcases diagRescaleEquiv_comp_unweightedForward_eq_weightedForward X w hw hmem hinv with
      ⟨hmem1, hinv1, hconj⟩
    let instFS := SequenceSpace.DiagRescale.isFrechetSequenceSpace (𝕜 := 𝕜) (E := X)
      (forwardShiftCocycle w) (forwardShiftCocycle_ne_zero hw)
    have htfae_v := @unweightedBiForwardShift_expansive_tfae 𝕜 _
      (SequenceSpace.DiagRescale 𝕜 ℤ X (forwardShiftCocycle w))
      _ _ _ instFS (SequenceSpace.DiagRescale.hasBilateralBasisInt _
        (forwardShiftCocycle_ne_zero hw))
      (fun k ↦ (q k).comp
        (SequenceSpace.diagRescaleEquiv (J := ℤ) (forwardShiftCocycle w)).toLinearMap)
      (withSeminorms_diagRescale hq (forwardShiftCocycle w))
      (fun a b hab y ↦ hq_mono hab (SequenceSpace.diagRescaleEquiv _ y)) hmem1 hinv1
    dsimp only at htfae_v
    obtain ⟨k, hk⟩ := (htfae_v.out 1 2).mp
      ((Dynamics.isExpansiveCLM_iff_of_conjugate fun y ↦ (hconj y).symm).mpr hexp)
    refine ⟨k, ?_⟩
    rwa [← not_congr (bddAbove_rescaled_pos_branch_iff (q := q) w hw k),
      ← not_congr (bddAbove_rescaled_neg_branch_iff (q := q) w hw k)]
  tfae_finish

end ConjugacyAndWeightedForward

end WeightedBilateralForwardShift

/-! ### Section 4: Unilateral Shifts, Bilateral Backward Shifts, and Hyperbolic Counterexample -/

section UnilateralBackwardAndCounterexample

section UnilateralShifts

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_coord_ne_zero_of_ne_zero_nat {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℕ X] {x : X} (hx : x ≠ 0) :
    ∃ j : ℕ, SequenceSpace.seqCoord 𝕜 ℕ j x ≠ 0 := by
  by_contra! h0
  exact hx ((SequenceSpace.IsFrechetSequenceSpace.eq_zero_iff (𝕜 := 𝕜) (J := ℕ)).mpr h0)

/-- Exact coordinate formula for iterates of `SequenceSpace.uniForwardShiftCLM`:
`seqCoord 𝕜 ℕ (j + n) ((F_w ^ n) x) = (∏ i ∈ Finset.range n, w (j + i)) * seqCoord 𝕜 ℕ j x`. -/
private lemma coord_uniForwardShiftCLM_pow_add {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℕ X] (w : ℕ → 𝕜)
    (hmem : SequenceSpace.IsUniForwardInv 𝕜 X w) (n j : ℕ) (x : X) :
    SequenceSpace.seqCoord 𝕜 ℕ (j + n) (((SequenceSpace.uniForwardShiftCLM w hmem) ^ n) x) =
      (∏ i ∈ Finset.range n, w (j + i)) * SequenceSpace.seqCoord 𝕜 ℕ j x := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hmul : (((SequenceSpace.uniForwardShiftCLM w hmem) ^ (n + 1)) x) =
        SequenceSpace.uniForwardShiftCLM w hmem
          (((SequenceSpace.uniForwardShiftCLM w hmem) ^ n) x) := by
      rw [pow_succ']
      rfl
    rw [hmul, show j + (n + 1) = (j + n) + 1 by omega, SequenceSpace.coord_uniForwardShiftCLM_succ,
      ih j, Finset.prod_range_succ]
    ring

/-- Characterization of topological positive expansivity for a unilateral weighted forward shift
$F_w$ on a Fréchet sequence space over $\mathbb{N}$ with canonical unilateral basis. -/
theorem uniForwardShift_positivelyExpansive_iff (X : Type*) [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℕ X]
    [SequenceSpace.HasCanonicalBasisNat 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℕ → 𝕜) (hw : ∀ j : ℕ, w j ≠ 0) (hmem : SequenceSpace.IsUniForwardInv 𝕜 X w) :
    Dynamics.IsPositivelyExpansiveCLM (SequenceSpace.uniForwardShiftCLM w hmem) ↔
      ∃ k : ℕ, ¬ BddAbove (Set.range fun n : ℕ ↦
        (∏ i ∈ Finset.range n, ‖w i‖) *
          q k (SequenceSpace.HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) n)) := by
  let F_w := SequenceSpace.uniForwardShiftCLM w hmem
  rw [hq.isPositivelyExpansiveCLM_iff, Dynamics.isPositivelyExpansiveWithSeminorms_iff]
  constructor
  · intro hpe
    have he0 : SequenceSpace.HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) 0 ≠ 0 := fun h0 ↦ by
      have h1 := SequenceSpace.HasCanonicalBasisNat.coord_e_self (𝕜 := 𝕜) (E := X) 0
      simp [h0] at h1
    obtain ⟨k, hunb⟩ := hpe (SequenceSpace.HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) 0) he0
    refine ⟨k, fun ⟨M, hM⟩ ↦ hunb ⟨M, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [SequenceSpace.uniForwardShiftCLM_pow_e, zero_add, map_smul_eq_mul, norm_prod]
    simpa only [zero_add] using hM ⟨n, rfl⟩
  · rintro ⟨k, hunb⟩ x hx
    obtain ⟨m_k, D, hD, hbd⟩ :=
      SequenceSpace.HasCanonicalBasisNat.exists_bound_coord_smul_e hq hq_mono k
    obtain ⟨j, hj⟩ := exists_coord_ne_zero_of_ne_zero_nat (𝕜 := 𝕜) hx
    have hj_pos : 0 < ‖SequenceSpace.seqCoord 𝕜 ℕ j x‖ := norm_pos_iff.mpr hj
    have hpref_pos : 0 < ∏ i ∈ Finset.range j, ‖w i‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hw i)
    refine ⟨m_k, fun ⟨M, hM⟩ ↦ hunb ?_⟩
    rw [bddAbove_range_nat_iff_drop_prefix _ j]
    refine ⟨(∏ i ∈ Finset.range j, ‖w i‖) * (D * max M 0 / ‖SequenceSpace.seqCoord 𝕜 ℕ j x‖), ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    let m : ℕ := n - j
    have hmj : j + m = n := Nat.add_sub_of_le hn
    have hprod_split : ∏ i ∈ Finset.range n, ‖w i‖ =
        (∏ i ∈ Finset.range j, ‖w i‖) * ∏ i ∈ Finset.range m, ‖w (j + i)‖ := by
      rw [← hmj, Finset.prod_range_add]
    have hstep := hbd ((F_w ^ m) x) (j + m)
    rw [coord_uniForwardShiftCLM_pow_add, hmj, map_smul_eq_mul, norm_mul, norm_prod,
      mul_comm _ ‖SequenceSpace.seqCoord 𝕜 ℕ j x‖, mul_assoc] at hstep
    have hleM : q m_k ((F_w ^ m) x) ≤ max M 0 := (hM ⟨m, rfl⟩).trans (le_max_left _ _)
    have htail : (∏ i ∈ Finset.range m, ‖w (j + i)‖) *
        q k (SequenceSpace.HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := X) n) ≤
        D * max M 0 / ‖SequenceSpace.seqCoord 𝕜 ℕ j x‖ := by
      rw [le_div_iff₀ hj_pos, mul_comm]
      exact hstep.trans (mul_le_mul_of_nonneg_left hleM hD.le)
    rw [hprod_split, mul_assoc]
    exact mul_le_mul_of_nonneg_left htail hpref_pos.le

/-- On a Fréchet sequence space over $\mathbb{N}$, if a vector $a$ has $0$-th coordinate $1$ and
vanishing coordinates for all $j \ge 1$, then no unilateral weighted backward shift $B_w$ is
topologically positively expansive because $B_w a = 0$. -/
theorem not_isPositivelyExpansiveCLM_uniBackwardShift_of_unitZero (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℕ X]
    (w : ℕ → 𝕜) (hmem : SequenceSpace.IsUniBackwardInv 𝕜 X w)
    {a : X} (ha0 : SequenceSpace.seqCoord 𝕜 ℕ 0 a = 1)
    (haj : ∀ j : ℕ, 1 ≤ j → SequenceSpace.seqCoord 𝕜 ℕ j a = 0) :
    ¬ Dynamics.IsPositivelyExpansiveCLM (SequenceSpace.uniBackwardShiftCLM w hmem) := by
  let B_w := SequenceSpace.uniBackwardShiftCLM w hmem
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at ha0
    exact zero_ne_one ha0
  have hBa : B_w a = 0 := SequenceSpace.IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun j ↦ by
    rw [map_zero, SequenceSpace.coord_uniBackwardShiftCLM, haj (j + 1) (by omega), mul_zero]
  intro hpe
  rw [isPositivelyExpansiveCLM_iff_pos_nat] at hpe
  obtain ⟨q, _, hunb⟩ := hpe a ha_ne
  refine hunb ⟨0, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hpow : (B_w ^ (m + 1)) a = 0 := by
    rw [pow_succ, mul_apply_eq_comp, hBa, map_zero]
  rw [hpow, map_zero]

end UnilateralShifts

section BilateralBackwardShifts

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma dualForward_hmem {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] {w : ℤ → 𝕜}
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) :
    SequenceSpace.IsBiForwardInv 𝕜 X (fun m ↦ (w (m + 1))⁻¹) := fun x ↦
  ⟨(hinv x).choose, fun j ↦ by simpa only [sub_add_cancel] using (hinv x).choose_spec j⟩

private lemma dualForward_hinv {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] {w : ℤ → 𝕜}
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w) :
    SequenceSpace.IsBiForwardSymmInv 𝕜 X (fun m ↦ (w (m + 1))⁻¹) := fun x ↦
  ⟨(hmem x).choose, fun j ↦ by simpa only [inv_inv] using (hmem x).choose_spec j⟩

private noncomputable def dualForwardShiftOfBackward {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w)
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) : X ≃L[𝕜] X :=
  SequenceSpace.biForwardShiftCLE (fun m ↦ (w (m + 1))⁻¹) (fun m ↦ inv_ne_zero (hw (m + 1)))
    (dualForward_hmem hinv) (dualForward_hinv hmem)

private lemma biBackwardShiftCLE_eq_dualForward_symm {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X]
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w)
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) :
    SequenceSpace.biBackwardShiftCLE w hw hmem hinv =
      (dualForwardShiftOfBackward w hw hmem hinv).symm := by
  ext x
  exact SequenceSpace.IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun j ↦ by
    simp [dualForwardShiftOfBackward]

/-- Characterization of topological positive expansivity for an invertible bilateral weighted
backward shift $B_w$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral
basis. -/
theorem weightedBiBackwardShift_positivelyExpansive_iff (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w)
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) :
    Dynamics.IsPositivelyExpansiveCLM
        (SequenceSpace.biBackwardShiftCLE w hw hmem hinv : X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 2) 1, ‖w i‖) *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))} := by
  rw [biBackwardShiftCLE_eq_dualForward_symm w hw hmem hinv]
  dsimp only [dualForwardShiftOfBackward]
  rw [weightedBiForwardShift_symm_positivelyExpansive_iff X hq hq_mono]
  refine exists_congr fun k ↦ not_congr ?_
  have hprod : ∀ n : ℕ, (∏ i ∈ Finset.Icc (-(n : ℤ) + 1) 0, ‖(w (i + 1))⁻¹‖)⁻¹ =
      ∏ i ∈ Finset.Icc (-(n : ℤ) + 2) 1, ‖w i‖ := fun n ↦ by
    simp_rw [norm_inv]
    rw [Finset.prod_inv_distrib, inv_inv]
    exact Finset.prod_bij' (fun i _ ↦ i + 1) (fun m _ ↦ m - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun i _ ↦ by ring) (fun m _ ↦ by ring) (fun i _ ↦ rfl)
  simp_rw [hprod]

/-- Characterization of topological positive expansivity for the inverse $B_w^{-1}$ of an invertible
bilateral weighted backward shift $B_w$ on a Fréchet sequence space over $\mathbb{Z}$ with canonical
bilateral basis. -/
theorem weightedBiBackwardShift_symm_positivelyExpansive_iff (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w)
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) :
    Dynamics.IsPositivelyExpansiveCLM
        ((SequenceSpace.biBackwardShiftCLE w hw hmem hinv).symm : X →L[𝕜] X) ↔
      ∃ k : ℕ, ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        val = (∏ i ∈ Finset.Icc (2 : ℤ) ((n : ℤ) + 1), ‖w i‖)⁻¹ *
          q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))} := by
  rw [biBackwardShiftCLE_eq_dualForward_symm w hw hmem hinv, ContinuousLinearEquiv.symm_symm]
  dsimp only [dualForwardShiftOfBackward]
  rw [weightedBiForwardShift_positivelyExpansive_iff X hq hq_mono]
  refine exists_congr fun k ↦ not_congr ?_
  have hprod : ∀ n : ℕ, (∏ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖(w (i + 1))⁻¹‖) =
      (∏ i ∈ Finset.Icc (2 : ℤ) ((n : ℤ) + 1), ‖w i‖)⁻¹ := fun n ↦ by
    simp_rw [norm_inv]
    rw [Finset.prod_inv_distrib]
    exact congrArg Inv.inv (Finset.prod_bij' (fun i _ ↦ i + 1) (fun m _ ↦ m - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun i _ ↦ by ring) (fun m _ ↦ by ring) (fun i _ ↦ rfl))
  simp_rw [hprod]

/-- **Characterization of topological expansivity for invertible bilateral weighted backward
shifts** on a Fréchet sequence space over $\mathbb{Z}$ with canonical bilateral basis. -/
theorem weightedBiBackwardShift_expansive_tfae (X : Type*)
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [SequenceSpace.IsFrechetSequenceSpace 𝕜 ℤ X] [SequenceSpace.HasBilateralBasisInt 𝕜 X]
    {q : ℕ → Seminorm 𝕜 X} (hq : WithSeminorms q) (hq_mono : Monotone q)
    (w : ℤ → 𝕜) (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : SequenceSpace.IsBiBackwardInv 𝕜 X w)
    (hinv : SequenceSpace.IsBiBackwardSymmInv 𝕜 X w) :
    let B_w := SequenceSpace.biBackwardShiftCLE w hw hmem hinv
    List.TFAE [
      Dynamics.IsExpansiveCLM B_w,
      ∃ k : ℕ,
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (∏ i ∈ Finset.Icc (-(n : ℤ) + 2) 1, ‖w i‖) *
            q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) (-(n : ℤ) + 1))} ∨
        ¬ BddAbove {val : ℝ | ∃ n : ℕ, 1 ≤ n ∧
          val = (∏ i ∈ Finset.Icc (2 : ℤ) ((n : ℤ) + 1), ‖w i‖)⁻¹ *
            q k (SequenceSpace.HasBilateralBasisInt.e (𝕜 := 𝕜) (E := X) ((n : ℤ) + 1))},
      Dynamics.IsPositivelyExpansiveCLM (B_w : X →L[𝕜] X) ∨
        Dynamics.IsPositivelyExpansiveCLM (B_w.symm : X →L[𝕜] X) ] := by
  intro B_w
  have hBF : B_w = (dualForwardShiftOfBackward w hw hmem hinv).symm :=
    biBackwardShiftCLE_eq_dualForward_symm w hw hmem hinv
  tfae_have 2 ↔ 3 := by
    rw [exists_or, weightedBiBackwardShift_positivelyExpansive_iff X hq hq_mono w hw hmem hinv,
      weightedBiBackwardShift_symm_positivelyExpansive_iff X hq hq_mono w hw hmem hinv]
  tfae_have 3 → 1 := isExpansiveCLM_of_positivelyExpansive_or_symm
  tfae_have 1 → 3 := by
    intro hexp
    rw [hBF, ← Dynamics.isExpansiveCLM_symm_iff] at hexp
    have htfae_u := weightedBiForwardShift_expansive_tfae X hq hq_mono
      (fun m ↦ (w (m + 1))⁻¹) (fun m ↦ inv_ne_zero (hw (m + 1)))
      (dualForward_hmem hinv) (dualForward_hinv hmem)
    dsimp only at htfae_u
    have h3 := (htfae_u.out 1 3).mp hexp
    rw [hBF, ContinuousLinearEquiv.symm_symm]
    exact h3.symm
  tfae_finish

end BilateralBackwardShifts

section HyperbolicCounterexample

/-- Hyperbolic diagonal operator $(x, y) \mapsto (2 x, 2^{-1} y)$ on the Banach space
$\mathbb{K} \times \mathbb{K}$. -/
noncomputable def hyperbolicProdEquiv (𝕜 : Type*) [RCLike 𝕜] : (𝕜 × 𝕜) ≃L[𝕜] (𝕜 × 𝕜) where
  toFun p := ((2 : 𝕜) • p.1, (2 : 𝕜)⁻¹ • p.2)
  invFun p := ((2 : 𝕜)⁻¹ • p.1, (2 : 𝕜) • p.2)
  left_inv p := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    ext
    · exact inv_smul_smul₀ h2 p.1
    · exact smul_inv_smul₀ h2 p.2
  right_inv p := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    ext
    · exact smul_inv_smul₀ h2 p.1
    · exact inv_smul_smul₀ h2 p.2
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' c p := by ext <;> simp [mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =]
theorem hyperbolicProdEquiv_apply {𝕜 : Type*} [RCLike 𝕜] (p : 𝕜 × 𝕜) :
    hyperbolicProdEquiv 𝕜 p = ((2 : 𝕜) • p.1, (2 : 𝕜)⁻¹ • p.2) := by rfl

@[simp, grind =]
theorem hyperbolicProdEquiv_symm_apply {𝕜 : Type*} [RCLike 𝕜] (p : 𝕜 × 𝕜) :
    (hyperbolicProdEquiv 𝕜).symm p = ((2 : 𝕜)⁻¹ • p.1, (2 : 𝕜) • p.2) := by rfl

private lemma hyperbolicProdEquiv_pow_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (p : 𝕜 × 𝕜) :
    ((hyperbolicProdEquiv 𝕜 : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ n) p =
      ((2 : 𝕜) ^ n • p.1, ((2 : 𝕜)⁻¹) ^ n • p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (((hyperbolicProdEquiv 𝕜 : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ (n + 1)) p) =
        hyperbolicProdEquiv 𝕜 (((hyperbolicProdEquiv 𝕜 : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ n) p) := by
      rw [pow_succ']
      rfl
    rw [hmul, ih, hyperbolicProdEquiv_apply, smul_smul, smul_smul, ← pow_succ', ← pow_succ']

private lemma hyperbolicProdEquiv_symm_pow_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (p : 𝕜 × 𝕜) :
    (((hyperbolicProdEquiv 𝕜).symm : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ n) p =
      (((2 : 𝕜)⁻¹) ^ n • p.1, (2 : 𝕜) ^ n • p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : ((((hyperbolicProdEquiv 𝕜).symm : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ (n + 1)) p) =
        (hyperbolicProdEquiv 𝕜).symm
          ((((hyperbolicProdEquiv 𝕜).symm : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ n) p) := by
      rw [pow_succ']
      rfl
    rw [hmul, ih, hyperbolicProdEquiv_symm_apply, smul_smul, smul_smul, ← pow_succ', ← pow_succ']

/-- Banach-space counterexample to the converse of `isExpansiveCLM_of_positivelyExpansive_or_symm`:
`hyperbolicProdEquiv 𝕜` on $\mathbb{K} \times \mathbb{K}$ is topologically expansive, yet neither
$T$ nor $T^{-1}$ is topologically positively expansive. -/
theorem isExpansiveCLM_hyperbolicProdEquiv_and_not_pos (𝕜 : Type*) [RCLike 𝕜] :
    Dynamics.IsExpansiveCLM (hyperbolicProdEquiv 𝕜) ∧
      ¬ Dynamics.IsPositivelyExpansiveCLM
          (hyperbolicProdEquiv 𝕜 : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ∧
      ¬ Dynamics.IsPositivelyExpansiveCLM
          ((hyperbolicProdEquiv 𝕜).symm : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) := by
  have hnorm2 : ‖(2 : 𝕜)‖ = 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.isExpansiveCLM_normed_iff]
    intro p hp ⟨M, hM⟩
    have hp_or : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h0
      exact hp (Prod.ext h0.1 h0.2)
    rcases hp_or with hp1 | hp2
    · have hp1_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max M 0 / ‖p.1‖) (by norm_num : (1 : ℝ) < 2)
      have hle := hM ⟨(n : ℤ), rfl⟩
      dsimp only at hle
      rw [zpow_natCast, Dynamics.cle_pow_apply_eq_clm_pow_apply,
        hyperbolicProdEquiv_pow_apply] at hle
      have hfst : (2 : ℝ) ^ n * ‖p.1‖ ≤ ‖((2 : 𝕜) ^ n • p.1, ((2 : 𝕜)⁻¹) ^ n • p.2)‖ := by
        simp [Prod.norm_def, norm_pow]
      have hgt : max M 0 < (2 : ℝ) ^ n * ‖p.1‖ := (div_lt_iff₀ hp1_pos).mp hn
      linarith [le_max_left M 0]
    · have hp2_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp2
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max M 0 / ‖p.2‖) (by norm_num : (1 : ℝ) < 2)
      have hle := hM ⟨-((n + 1 : ℕ) : ℤ), rfl⟩
      dsimp only at hle
      have hzpow : ((hyperbolicProdEquiv 𝕜) ^ (-((n + 1 : ℕ) : ℤ))) p =
          (((hyperbolicProdEquiv 𝕜).symm : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)) ^ (n + 1)) p := by
        rw [show (-((n + 1 : ℕ) : ℤ)) = Int.negSucc n from rfl]
        rw [show hyperbolicProdEquiv 𝕜 ^ Int.negSucc n = (hyperbolicProdEquiv 𝕜).symm ^ (n + 1) by
          change hyperbolicProdEquiv 𝕜 ^ Int.negSucc n = (hyperbolicProdEquiv 𝕜)⁻¹ ^ (n + 1)
          rw [zpow_negSucc, inv_pow]]
        exact Dynamics.cle_pow_apply_eq_clm_pow_apply _ _ _
      rw [hzpow, hyperbolicProdEquiv_symm_pow_apply] at hle
      have hsnd : (2 : ℝ) ^ (n + 1) * ‖p.2‖ ≤
          ‖(((2 : 𝕜)⁻¹) ^ (n + 1) • p.1, (2 : 𝕜) ^ (n + 1) • p.2)‖ := by
        simp [Prod.norm_def, norm_pow]
      have hpow_ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      have hgt : max M 0 < (2 : ℝ) ^ (n + 1) * ‖p.2‖ :=
        lt_of_lt_of_le ((div_lt_iff₀ hp2_pos).mp hn)
          (mul_le_mul_of_nonneg_right hpow_ge hp2_pos.le)
      linarith [le_max_left M 0]
  · rw [Dynamics.isPositivelyExpansiveCLM_normed_iff]
    intro hpe
    refine hpe (0, 1) (by simp) ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hyperbolicProdEquiv_pow_apply, Prod.norm_def]
    simp only [smul_eq_mul, mul_zero, mul_one, norm_zero, norm_pow, norm_inv, hnorm2]
    exact max_le zero_le_one (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [Dynamics.isPositivelyExpansiveCLM_normed_iff]
    intro hpe
    refine hpe (1, 0) (by simp) ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hyperbolicProdEquiv_symm_pow_apply, Prod.norm_def]
    simp only [smul_eq_mul, mul_zero, mul_one, norm_zero, norm_pow, norm_inv, hnorm2]
    exact max_le (pow_le_one₀ (by norm_num) (by norm_num)) zero_le_one

end HyperbolicCounterexample

end UnilateralBackwardAndCounterexample

end Papers.arxiv_2403_02843
