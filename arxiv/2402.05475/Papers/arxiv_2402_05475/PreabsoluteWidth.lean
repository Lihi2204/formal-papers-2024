module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.OperatorWidthDuality
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Finite-Dimensional Isometric Extensions and Preabsolute Linear Widths

Formalization of Section 2 (`main.tex:293-460`) of Alexander Kushpel, *"Optimal linear
approximation and isometric extensions"* (`arXiv:2402.05475v1`), proved under standard Lean axioms
on canonical shared normed-space and approximation-width carriers (building on
`OperatorWidthDuality` for Section 1):

* **Section 2 (`main.tex:293-460`)**: Best-approximation functionals on the dual unit ball
  (`linSpanDualSeminorm`, `IsDualBallBestApprox`, `exists_isDualBallBestApprox`), bidual quotient
  projection `quotientOutDoubleDual`, extension subspaces `bidualSubspaceExtension` and
  `NormedSpace.dualBallSubspaceExtension`, `\label{THEOREM 1}` (`theorem1_bidual_attained`,
  `theorem1_attained`, `theorem1_forall_eps`, `errata_theorem1_unbounded_bestApprox`),
  `\label{DEF 1}` (`preabsoluteLinearWidth`), and `\label{ooo}` (`preabsoluteLinearWidth_chain`).
* **Intended-Domain Non-Vacuity**: Strict gap on `Metric.euclideanThreeOctahedron`
  (`preabsoluteLinearWidth_strict_lt_euclideanThreeOctahedron`) and infinite-dimensional Hilbert
  cube `hilbertCubeLp2` in `lp (fun _ : ℕ ↦ ℝ) 2` (`intendedDomain_hilbertCubeLp2_witness`).
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_05475

/-! ### Section 2: Finite-Dimensional Isometric Extensions and Preabsolute Linear Widths -/

section FiniteDimExtensionTheorem

universe u

section SeminormedExtension

variable {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Dual seminorm on `StrongDual ℝ X` induced by supremum pairing against a subset `A ⊆ X`. -/
noncomputable def linSpanDualSeminorm (A : Set X) (ψ : StrongDual ℝ X) : ℝ :=
  sSup ((fun x ↦ |ψ x|) '' A)

/-- Unapplied definitional formula for `linSpanDualSeminorm`. -/
theorem linSpanDualSeminorm_def (A : Set X) :
    linSpanDualSeminorm A = fun ψ ↦ sSup ((fun x ↦ |ψ x|) '' A) := by rfl

@[simp]
theorem linSpanDualSeminorm_apply (A : Set X) (ψ : StrongDual ℝ X) :
    linSpanDualSeminorm A ψ = sSup ((fun x ↦ |ψ x|) '' A) := by rfl

/-- Predicate stating that `c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X` assigns to every
functional `ψ` in the closed dual unit ball a best approximation from `span {φ k}` with respect to
`linSpanDualSeminorm A`. -/
def IsDualBallBestApprox (A : Set X) {n : ℕ} (φ : Fin n → StrongDual ℝ X)
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) : Prop :=
  ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
    linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c k ψ) • φ k) ≤
      linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k)

/-- Unapplied definitional formula for `IsDualBallBestApprox`. -/
theorem isDualBallBestApprox_def (A : Set X) {n : ℕ} (φ : Fin n → StrongDual ℝ X) :
    IsDualBallBestApprox A φ = fun c ↦
      ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c k ψ) • φ k) ≤
          linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k) := by rfl

@[simp]
theorem isDualBallBestApprox_iff {A : Set X} {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    {c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X} :
    IsDualBallBestApprox A φ c ↔
      ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c k ψ) • φ k) ≤
          linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k) := by rfl

private lemma linSpanDualSeminorm_sub_sum_eq (A : Set X) {n : ℕ} (φ : Fin n → StrongDual ℝ X)
    (ψ : StrongDual ℝ X) (b : Fin n → ℝ) :
    linSpanDualSeminorm A (ψ - ∑ k : Fin n, b k • φ k) =
      sSup ((fun x ↦ ‖ψ x - ∑ k : Fin n, b k * φ k x‖) '' A) := by
  rw [linSpanDualSeminorm_apply]; congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by simp [Real.norm_eq_abs]

private lemma bddAbove_image_norm_sub_sum_of_isBounded {A : Set X} (hA_bdd : Bornology.IsBounded A)
    {n : ℕ} (φ : Fin n → StrongDual ℝ X) (ψ : StrongDual ℝ X) (b : Fin n → ℝ) :
    BddAbove ((fun x ↦ ‖ψ x - ∑ k : Fin n, b k * φ k x‖) '' A) := by
  let L : StrongDual ℝ X := ψ - ∑ k : Fin n, b k • φ k
  obtain ⟨C, hC⟩ := hA_bdd.subset_closedBall (0 : X)
  refine ⟨‖L‖ * max C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ max C 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx : ‖x‖ ≤ C).trans
      (le_max_left _ _)
  have hLx : L x = ψ x - ∑ k : Fin n, b k * φ k x := by simp [L]
  change ‖ψ x - ∑ k : Fin n, b k * φ k x‖ ≤ ‖L‖ * max C 0
  rw [← hLx]; exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxC (norm_nonneg L))

/-- For every bounded, convex, origin-symmetric subset `A ⊆ X` and `φ : Fin n → StrongDual ℝ X`,
bounded dual-ball best-approximation functionals `c` exist. -/
theorem exists_isDualBallBestApprox {A : Set X} (hA_bdd : Bornology.IsBounded A)
    (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ} (φ : Fin n → StrongDual ℝ X) :
    ∃ c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X, IsDualBallBestApprox A φ c := by
  have hA_bal : Balanced ℝ A := (balanced_iff_neg_mem hA_conv).mpr hA_symm
  obtain ⟨c, hc_best, -⟩ := Metric.exists_bounded_bestApprox_dualBall hA_bdd hA_bal hA_conv φ
  refine ⟨c, isDualBallBestApprox_iff.mpr fun ψ b ↦ ?_⟩
  rw [linSpanDualSeminorm_sub_sum_eq, linSpanDualSeminorm_sub_sum_eq]
  exact (hc_best ψ).2 b (bddAbove_image_norm_sub_sum_of_isBounded hA_bdd φ ψ.1 b)

/-- Any bounded tuple `c` satisfying `IsDualBallBestApprox A φ c` achieves worst-case residual norm
at most `sSup ((norm : X → ℝ) '' (A ∩ {x | ∀ k, φ k x = 0}))` inside `DualBallBoundedSpace ℝ X`. -/
theorem norm_universalExtension_sub_le_of_isDualBallBestApprox {A : Set X}
    (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ}
    {φ : Fin n → StrongDual ℝ X} {c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X}
    (hc : IsDualBallBestApprox A φ c) :
    ∀ x ∈ A, ‖NormedSpace.universalIsometricExtension ℝ X x - ∑ k : Fin n, φ k x • c k‖ ≤
      sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) := by
  have hA_bal : Balanced ℝ A := (balanced_iff_neg_mem hA_conv).mpr hA_symm
  obtain ⟨c₀, hc₀_best, -⟩ := Metric.exists_bounded_bestApprox_dualBall hA_bdd hA_bal hA_conv φ
  let KS : Set X := A ∩ {x : X | ∀ k : Fin n, φ k x = 0}
  obtain ⟨C₀, hC₀⟩ := hA_bdd.subset_closedBall (0 : X)
  have hKS_bdd : BddAbove ((norm : X → ℝ) '' KS) :=
    ⟨max C₀ 0, by rintro _ ⟨y, hy, rfl⟩
                  exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hy.1 :
                    ‖y‖ ≤ C₀).trans (le_max_left _ _)⟩
  have hKS_nonneg : 0 ≤ sSup ((norm : X → ℝ) '' KS) :=
    Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg y)
  intro x hx; refine lp.norm_le_of_forall_le hKS_nonneg fun ψ ↦ ?_
  have hval : (NormedSpace.universalIsometricExtension ℝ X x - ∑ k : Fin n, φ k x • c k) ψ =
      ψ.1 x - ∑ k : Fin n, c k ψ * φ k x := by
    simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, NormedSpace.universalIsometricExtension_apply]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hval]
  have hle_c₀ : sSup ((fun y ↦ ‖ψ.1 y - ∑ k : Fin n, c k ψ * φ k y‖) '' A) ≤
      sSup ((fun y ↦ ‖ψ.1 y - ∑ k : Fin n, c₀ k ψ * φ k y‖) '' A) := by
    rw [← linSpanDualSeminorm_sub_sum_eq, ← linSpanDualSeminorm_sub_sum_eq]
    exact isDualBallBestApprox_iff.mp hc ψ (fun k ↦ c₀ k ψ)
  calc ‖ψ.1 x - ∑ k : Fin n, c k ψ * φ k x‖
      ≤ sSup ((fun y ↦ ‖ψ.1 y - ∑ k : Fin n, c k ψ * φ k y‖) '' A) :=
        le_csSup (bddAbove_image_norm_sub_sum_of_isBounded hA_bdd φ ψ.1 (fun k ↦ c k ψ))
          ⟨x, hx, rfl⟩
    _ ≤ sSup ((fun y ↦ ‖ψ.1 y - ∑ k : Fin n, c₀ k ψ * φ k y‖) '' A) := hle_c₀
    _ = sSup ((fun y ↦ ‖ψ.1 y‖) '' KS) := (hc₀_best ψ).1
    _ ≤ sSup ((norm : X → ℝ) '' KS) := Real.sSup_le
        (by rintro _ ⟨y, hy, rfl⟩
            exact (ψ.1.le_opNorm y).trans
              ((mul_le_mul (mem_closedBall_zero_iff.mp ψ.2) (le_csSup hKS_bdd ⟨y, hy, rfl⟩)
                (norm_nonneg y) zero_le_one).trans_eq (one_mul _)))
        hKS_nonneg

/-- Annihilation-of-bidual-elements projection sending `c` to `0` when `c` lies in the canonical
image of the bidual `StrongDual ℝ (StrongDual ℝ X)` and to `c` otherwise. -/
noncomputable def quotientOutDoubleDual
    (c : NormedSpace.DualBallBoundedSpace ℝ X) : NormedSpace.DualBallBoundedSpace ℝ X := by
  classical exact if c ∈ Set.range (NormedSpace.doubleDualToDualBallBounded ℝ X) then 0 else c

@[simp]
theorem quotientOutDoubleDual_eq_zero_of_mem {c : NormedSpace.DualBallBoundedSpace ℝ X}
    (hc : c ∈ Set.range (NormedSpace.doubleDualToDualBallBounded ℝ X)) :
    quotientOutDoubleDual c = 0 := by
  classical rw [quotientOutDoubleDual]; split_ifs with h <;> [rfl; exact absurd hc h]

@[simp]
theorem quotientOutDoubleDual_eq_self_of_not_mem {c : NormedSpace.DualBallBoundedSpace ℝ X}
    (hc : c ∉ Set.range (NormedSpace.doubleDualToDualBallBounded ℝ X)) :
    quotientOutDoubleDual c = c := by
  classical rw [quotientOutDoubleDual]; split_ifs with h <;> [exact absurd h hc; rfl]

/-- Subspace of `DualBallBoundedSpace ℝ X` spanned by the canonical image of the bidual $X^{**}$
together with `quotientOutDoubleDual (c k)` for `k : Fin n`. -/
noncomputable def bidualSubspaceExtension {n : ℕ}
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) :
    Submodule ℝ (NormedSpace.DualBallBoundedSpace ℝ X) :=
  LinearMap.range (NormedSpace.doubleDualToDualBallBounded ℝ X).toLinearMap ⊔
    Submodule.span ℝ (Set.range fun k ↦ quotientOutDoubleDual (c k))

/-- Definitional formula for `bidualSubspaceExtension`. -/
theorem bidualSubspaceExtension_def {n : ℕ} (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) :
    bidualSubspaceExtension c =
      LinearMap.range (NormedSpace.doubleDualToDualBallBounded ℝ X).toLinearMap ⊔
        Submodule.span ℝ (Set.range fun k ↦ quotientOutDoubleDual (c k)) := by rfl

/-- Replacing `quotientOutDoubleDual (c k)` by `c k` leaves `bidualSubspaceExtension c` unchanged,
because any `c k` belonging to the bidual image already lies in the first summand. -/
theorem bidualSubspaceExtension_eq_sup_span {n : ℕ}
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) :
    bidualSubspaceExtension c =
      LinearMap.range (NormedSpace.doubleDualToDualBallBounded ℝ X).toLinearMap ⊔
        Submodule.span ℝ (Set.range c) := by
  rw [bidualSubspaceExtension_def]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; change quotientOutDoubleDual (c k) ∈ _
    by_cases hk : c k ∈ Set.range (NormedSpace.doubleDualToDualBallBounded ℝ X)
    · rw [quotientOutDoubleDual_eq_zero_of_mem hk]; exact zero_mem _
    · rw [quotientOutDoubleDual_eq_self_of_not_mem hk]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    by_cases hk : c k ∈ Set.range (NormedSpace.doubleDualToDualBallBounded ℝ X)
    · rcases hk with ⟨F, hF⟩; exact Submodule.mem_sup_left ⟨F, hF⟩
    · rw [← quotientOutDoubleDual_eq_self_of_not_mem hk]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)

private lemma universalIsometricExtension_mem_bidualRange (x : X) :
    NormedSpace.universalIsometricExtension ℝ X x ∈
      LinearMap.range (NormedSpace.doubleDualToDualBallBounded ℝ X).toLinearMap :=
  ⟨NormedSpace.inclusionInDoubleDual ℝ X x,
    (DFunLike.congr_fun (NormedSpace.universalIsometricExtension_eq_comp ℝ X) x).symm⟩

/-- Canonical linear isometric embedding of `X` into `bidualSubspaceExtension c`. -/
noncomputable def bidualExtensionIsometry {n : ℕ}
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) : X →ₗᵢ[ℝ] bidualSubspaceExtension c where
  toLinearMap := (NormedSpace.universalIsometricExtension ℝ X).toLinearMap.codRestrict
    (bidualSubspaceExtension c) fun x ↦
      Submodule.mem_sup_left (universalIsometricExtension_mem_bidualRange x)
  norm_map' x := (NormedSpace.universalIsometricExtension ℝ X).norm_map x

@[simp]
theorem bidualExtensionIsometry_coe {n : ℕ}
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) (x : X) :
    (bidualExtensionIsometry c x : NormedSpace.DualBallBoundedSpace ℝ X) =
      NormedSpace.universalIsometricExtension ℝ X x := by rfl

/-- When `X` is reflexive, `bidualSubspaceExtension c` coincides identically with the finite
codimension extension `NormedSpace.dualBallSubspaceExtension c`. -/
theorem bidualSubspaceExtension_eq_dualBallSubspaceExtension_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) {n : ℕ}
    (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) :
    bidualSubspaceExtension c = NormedSpace.dualBallSubspaceExtension c := by
  rw [bidualSubspaceExtension_eq_sup_span, NormedSpace.dualBallSubspaceExtension_def]
  congr 1; ext f; simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap]
  exact ⟨by rintro ⟨F, rfl⟩; obtain ⟨x, rfl⟩ := hX F
            exact ⟨x, DFunLike.congr_fun (NormedSpace.universalIsometricExtension_eq_comp ℝ X) x⟩,
         by rintro ⟨x, rfl⟩; exact universalIsometricExtension_mem_bidualRange x⟩

private lemma linearWidth_bidualSubspaceExtension_le {A : Set X} {n : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X) {M : ℝ}
    (hM0 : 0 ≤ M) (hbound : ∀ x ∈ A,
      ‖NormedSpace.universalIsometricExtension ℝ X x - ∑ k : Fin n, φ k x • c k‖ ≤ M) :
    Metric.linearWidth ℝ (bidualExtensionIsometry c '' A) n ≤ M := by
  have hc_mem (k : Fin n) : c k ∈ bidualSubspaceExtension c := by
    rw [bidualSubspaceExtension_eq_sup_span]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩)
  let cW : Fin n → bidualSubspaceExtension c := fun k ↦ ⟨c k, hc_mem k⟩
  let ψW : Fin n → StrongDual ℝ (bidualSubspaceExtension c) :=
    fun k ↦ (NormedSpace.extendStrongDualToDualBallBounded (φ k)).comp
      (bidualSubspaceExtension c).subtypeL
  let P : bidualSubspaceExtension c →L[ℝ] bidualSubspaceExtension c :=
    ∑ k : Fin n, (ψW k).smulRight (cW k)
  refine Metric.linearWidth_le_of_forall_norm_sub_le (Metric.rank_range_sum_smulRight_le ψW cW)
    hM0 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hPx : (P (bidualExtensionIsometry c x) : NormedSpace.DualBallBoundedSpace ℝ X) =
      ∑ k : Fin n, φ k x • c k := by
    rw [sum_apply, Submodule.coe_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, Submodule.coe_smul]
    have hψk : ψW k (bidualExtensionIsometry c x) = φ k x := by
      change NormedSpace.extendStrongDualToDualBallBounded (φ k)
        (bidualExtensionIsometry c x : NormedSpace.DualBallBoundedSpace ℝ X) = φ k x
      rw [bidualExtensionIsometry_coe,
        NormedSpace.extendStrongDualToDualBallBounded_universalIsometricExtension]
    rw [hψk]
  change ‖(bidualExtensionIsometry c x : NormedSpace.DualBallBoundedSpace ℝ X) -
    (P (bidualExtensionIsometry c x) : NormedSpace.DualBallBoundedSpace ℝ X)‖ ≤ M
  rw [bidualExtensionIsometry_coe, hPx]; exact hbound x hx

end SeminormedExtension

section NormedExtension

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact attainment in `bidualSubspaceExtension c`: if `A ⊆ X` is compact, convex, and
origin-symmetric, `φ` attains `Metric.setGelfandWidth ℝ A n`, and `c` satisfies
`IsDualBallBestApprox A φ c`, then `Metric.linearWidth ℝ (bidualExtensionIsometry c '' A) n =
Metric.absoluteLinearWidth ℝ A n`. -/
theorem theorem1_bidual_attained {A : Set X} (hA_compact : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ : ∀ ε : ℝ, 0 < ε → sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) ≤
      Metric.setGelfandWidth ℝ A n + ε)
    {c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X} (hc : IsDualBallBestApprox A φ c) :
    Metric.linearWidth ℝ (bidualExtensionIsometry c '' A) n =
      Metric.absoluteLinearWidth ℝ A n := by
  have hA_bdd : Bornology.IsBounded A := hA_compact.isBounded
  rw [Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]
  refine le_antisymm ?_
    (Metric.setGelfandWidth_le_linearWidth_isometry (bidualExtensionIsometry c) hA_bdd n)
  exact linearWidth_bidualSubspaceExtension_le φ c
    (Metric.setGelfandWidth_nonneg ℝ A n) fun x hx ↦
      (norm_universalExtension_sub_le_of_isDualBallBestApprox hA_bdd hA_conv hA_symm hc x hx).trans
        (le_of_forall_pos_le_add hφ)

/-- Exact attainment in a codimension-at-most-`n` extension of `X`: if `A ⊆ X` is compact, convex,
and origin-symmetric, `φ` attains `Metric.setGelfandWidth ℝ A n`, and `c` satisfies
`IsDualBallBestApprox A φ c`, then `NormedSpace.dualBallSubspaceExtension c` has codimension at
most `n` over `X` and attains `Metric.absoluteLinearWidth ℝ A n`. -/
theorem theorem1_attained {A : Set X} (hA_compact : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ : ∀ ε : ℝ, 0 < ε → sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) ≤
      Metric.setGelfandWidth ℝ A n + ε)
    {c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X} (hc : IsDualBallBestApprox A φ c) :
    Module.rank ℝ (NormedSpace.dualBallSubspaceExtension c ⧸
        LinearMap.range (NormedSpace.universalIsometricExtensionSubspace c).toLinearMap) ≤ n ∧
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n =
        Metric.absoluteLinearWidth ℝ A n := by
  have hA_bdd : Bornology.IsBounded A := hA_compact.isBounded
  obtain ⟨hrank, hlw_le⟩ := Metric.linearWidth_subspace_extension_le φ c
    (Metric.setGelfandWidth_nonneg ℝ A n) fun x hx ↦
      (norm_universalExtension_sub_le_of_isDualBallBestApprox hA_bdd hA_conv hA_symm hc x hx).trans
        (le_of_forall_pos_le_add hφ)
  refine ⟨hrank, le_antisymm ?_ ?_⟩
  · rwa [Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]
  · rw [Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]
    exact Metric.setGelfandWidth_le_linearWidth_isometry
      (NormedSpace.universalIsometricExtensionSubspace c) hA_bdd n

/-- General $\varepsilon > 0$ finite-dimensional extension theorem: for any bounded, convex,
origin-symmetric `A ⊆ X` and `ε > 0`, there exist `φ : Fin n → StrongDual ℝ X` and best
approximants `c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X` achieving linear $n$-width at most
`Metric.absoluteLinearWidth ℝ A n + ε` inside an extension of `X` of codimension at most `n` (as
well as inside `bidualSubspaceExtension c`). -/
theorem theorem1_forall_eps {A : Set X} (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A)
    (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Fin n → StrongDual ℝ X) (c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X),
      IsDualBallBestApprox A φ c ∧
      Module.rank ℝ (NormedSpace.dualBallSubspaceExtension c ⧸
          LinearMap.range (NormedSpace.universalIsometricExtensionSubspace c).toLinearMap) ≤ n ∧
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n ≤
        Metric.absoluteLinearWidth ℝ A n + ε ∧
      Metric.linearWidth ℝ (bidualExtensionIsometry c '' A) n ≤
        Metric.absoluteLinearWidth ℝ A n + ε := by
  have hne_dual :
      { r : ℝ | ∃ φ : Fin n → StrongDual ℝ X,
        BddAbove ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) ∧
        sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) = r }.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := hA_bdd.subset_closedBall (0 : X); refine ⟨_, 0, ⟨C₀, ?_⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hx.1
  have hlt : Metric.setGelfandWidth ℝ A n < Metric.setGelfandWidth ℝ A n + ε :=
    lt_add_of_pos_right _ hε
  rw [Metric.setGelfandWidth_eq_sInf_strongDual A n] at hlt
  obtain ⟨r, ⟨φ, -, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne_dual hlt
  rw [← Metric.setGelfandWidth_eq_sInf_strongDual A n] at hr_lt
  obtain ⟨c, hc⟩ := exists_isDualBallBestApprox hA_bdd hA_conv hA_symm φ
  have hbound (x : X) (hx : x ∈ A) :
      ‖NormedSpace.universalIsometricExtension ℝ X x - ∑ k : Fin n, φ k x • c k‖ ≤
        Metric.absoluteLinearWidth ℝ A n + ε := by
    rw [Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]
    exact (norm_universalExtension_sub_le_of_isDualBallBestApprox hA_bdd hA_conv hA_symm hc x hx)
      |>.trans hr_lt.le
  have hM0 : 0 ≤ Metric.absoluteLinearWidth ℝ A n + ε :=
    add_nonneg (Metric.absoluteLinearWidth_nonneg ℝ A n) hε.le
  obtain ⟨hrank, hlw_sub⟩ := Metric.linearWidth_subspace_extension_le φ c hM0 hbound
  exact ⟨φ, c, hc, hrank, hlw_sub, linearWidth_bidualSubspaceExtension_le φ c hM0 hbound⟩

private lemma memℓp_of_isDualBallBestApprox_raw {A : Set X} (hA_bdd : Bornology.IsBounded A)
    {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ_li : LinearIndependent ℝ
      (fun k : Fin n ↦ (φ k).toLinearMap.domRestrict (Submodule.span ℝ A)))
    {c_raw : Fin n → Metric.closedBall (0 : StrongDual ℝ X) 1 → ℝ}
    (hc_raw : ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
      linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c_raw k ψ) • φ k) ≤
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k)) :
    ∀ k : Fin n, Memℓp (c_raw k) ⊤ := by
  by_cases hn : n = 0
  · subst hn; intro k; exact Fin.elim0 k
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let k₀ : Fin n := ⟨0, hn_pos⟩
    have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [Set.not_nonempty_iff_eq_empty] at hA_empty
      have hzero : (φ k₀).toLinearMap.domRestrict (Submodule.span ℝ A) = 0 := by
        ext ⟨x, hx⟩
        rw [hA_empty, Submodule.span_empty, Submodule.mem_bot] at hx
        subst hx
        simp
      exact hφ_li.ne_zero k₀ hzero
    obtain ⟨C_A, hCA⟩ := hA_bdd.subset_closedBall (0 : X)
    let M_A : ℝ := max C_A 0
    have hMA_nonneg : 0 ≤ M_A := le_max_right _ _
    have hx_norm : ∀ x ∈ A, ‖x‖ ≤ M_A := fun x hx ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hCA hx : ‖x‖ ≤ C_A).trans
        (le_max_left _ _)
    have hbdd_ξ : ∀ ξ : StrongDual ℝ X, BddAbove ((fun x ↦ |ξ x|) '' A) := fun ξ ↦
      ⟨‖ξ‖ * M_A, by
        rintro _ ⟨x, hx, rfl⟩
        exact (ξ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hx_norm x hx) (norm_nonneg ξ))⟩
    have hle_opNorm : ∀ ξ : StrongDual ℝ X, linSpanDualSeminorm A ξ ≤ ‖ξ‖ * M_A := fun ξ ↦
      csSup_le (hA_ne.image _) fun _ ⟨x, hx, hrx⟩ ↦
        hrx ▸ (ξ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hx_norm x hx) (norm_nonneg ξ))
    have hsubadd : ∀ ξ η : StrongDual ℝ X,
        linSpanDualSeminorm A (ξ + η) ≤ linSpanDualSeminorm A ξ + linSpanDualSeminorm A η := by
      intro ξ η
      rw [linSpanDualSeminorm_apply]
      refine csSup_le (hA_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      calc |(ξ + η) x| = |ξ x + η x| := rfl
        _ ≤ |ξ x| + |η x| := abs_add_le _ _
        _ ≤ linSpanDualSeminorm A ξ + linSpanDualSeminorm A η :=
          add_le_add (le_csSup (hbdd_ξ ξ) ⟨x, hx, rfl⟩) (le_csSup (hbdd_ξ η) ⟨x, hx, rfl⟩)
    have hLip : LipschitzWith ⟨M_A, hMA_nonneg⟩ (linSpanDualSeminorm A) := by
      refine LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_
      have h1 : linSpanDualSeminorm A ξ ≤ linSpanDualSeminorm A η + ‖ξ - η‖ * M_A := by
        calc linSpanDualSeminorm A ξ
            = linSpanDualSeminorm A (η + (ξ - η)) := by rw [add_sub_cancel]
          _ ≤ linSpanDualSeminorm A η + linSpanDualSeminorm A (ξ - η) := hsubadd η (ξ - η)
          _ ≤ linSpanDualSeminorm A η + ‖ξ - η‖ * M_A :=
            add_le_add le_rfl (hle_opNorm (ξ - η))
      have h2 : linSpanDualSeminorm A η ≤ linSpanDualSeminorm A ξ + ‖ξ - η‖ * M_A := by
        calc linSpanDualSeminorm A η
            = linSpanDualSeminorm A (ξ + (η - ξ)) := by rw [add_sub_cancel]
          _ ≤ linSpanDualSeminorm A ξ + linSpanDualSeminorm A (η - ξ) := hsubadd ξ (η - ξ)
          _ ≤ linSpanDualSeminorm A ξ + ‖η - ξ‖ * M_A :=
            add_le_add le_rfl (hle_opNorm (η - ξ))
          _ = linSpanDualSeminorm A ξ + ‖ξ - η‖ * M_A := by rw [norm_sub_rev]
      rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
      change linSpanDualSeminorm A ξ - linSpanDualSeminorm A η ≤ M_A * ‖ξ - η‖ ∧
        linSpanDualSeminorm A η - linSpanDualSeminorm A ξ ≤ M_A * ‖ξ - η‖
      rw [mul_comm M_A]
      exact ⟨sub_le_iff_le_add'.mpr h1, sub_le_iff_le_add'.mpr h2⟩
    let N : (Fin n → ℝ) → ℝ := fun b ↦ linSpanDualSeminorm A (∑ k : Fin n, b k • φ k)
    have hN_cont : Continuous N :=
      hLip.continuous.comp
        (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).smul continuous_const)
    have hs_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
      ⟨Pi.single k₀ (1 : ℝ), by simp [Pi.norm_single]⟩
    obtain ⟨b₀, hb₀_mem, hb₀_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hs_ne hN_cont.continuousOn
    have hb₀_norm : ‖b₀‖ = 1 := by simpa using hb₀_mem
    let δ : ℝ := N b₀
    have hδ_nonneg : 0 ≤ δ :=
      Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)
    have hδ_pos : 0 < δ := by
      by_contra hδ_not_pos
      have hδ0 : δ = 0 := le_antisymm (not_lt.mp hδ_not_pos) hδ_nonneg
      have hx_zero : ∀ x ∈ A, (∑ k : Fin n, b₀ k • φ k) x = 0 := by
        intro x hx
        have habs : |(∑ k : Fin n, b₀ k • φ k) x| ≤ 0 := by
          calc |(∑ k : Fin n, b₀ k • φ k) x|
              ≤ δ := le_csSup (hbdd_ξ _) ⟨x, hx, rfl⟩
            _ = 0 := hδ0
        exact abs_nonpos_iff.mp habs
      have hspan_zero : ∀ y ∈ Submodule.span ℝ A, (∑ k : Fin n, b₀ k • φ k) y = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx => exact hx_zero x hx
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul r x _ hx => rw [map_smul, hx, smul_zero]
      have hlin_zero :
          ∑ k : Fin n, b₀ k • ((φ k).toLinearMap.domRestrict (Submodule.span ℝ A)) = 0 := by
        ext ⟨y, hy⟩
        have hy0 := hspan_zero y hy
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hy0
      have hb₀_zero : b₀ = 0 := by
        ext k
        exact linearIndependent_iff'.mp hφ_li Finset.univ b₀ hlin_zero k (Finset.mem_univ k)
      rw [hb₀_zero, norm_zero] at hb₀_norm
      exact zero_ne_one hb₀_norm
    have hN_lower : ∀ b : Fin n → ℝ, δ * ‖b‖ ≤ N b := by
      intro b
      by_cases hb : b = 0
      · subst hb; rw [norm_zero, mul_zero]
        exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)
      · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        let u : Fin n → ℝ := ‖b‖⁻¹ • b
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos),
            inv_mul_cancel₀ hb_pos.ne']
        have hNu_le : N u ≤ ‖b‖⁻¹ * N b := by
          dsimp only [N]
          rw [linSpanDualSeminorm_apply]
          refine csSup_le (hA_ne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          have hval : (∑ k : Fin n, u k • φ k) x = ‖b‖⁻¹ * (∑ k : Fin n, b k • φ k) x := by
            simp only [u, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_apply]
          dsimp only
          rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
          exact mul_le_mul_of_nonneg_left (le_csSup (hbdd_ξ _) ⟨x, hx, rfl⟩)
            (inv_pos.mpr hb_pos).le
        calc δ * ‖b‖
            ≤ N u * ‖b‖ :=
              mul_le_mul_of_nonneg_right (hb₀_min (mem_sphere_zero_iff_norm.mpr hu_norm))
                hb_pos.le
          _ ≤ (‖b‖⁻¹ * N b) * ‖b‖ := mul_le_mul_of_nonneg_right hNu_le hb_pos.le
          _ = N b := by
              rw [mul_assoc, mul_comm (N b), ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
    have hneg : ∀ η : StrongDual ℝ X,
        linSpanDualSeminorm A (-η) = linSpanDualSeminorm A η := fun η ↦ by
      simp only [linSpanDualSeminorm_apply, neg_apply, abs_neg]
    intro k
    refine memℓp_infty ⟨2 * M_A / δ, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    let b : Fin n → ℝ := fun j ↦ c_raw j ψ
    let S : StrongDual ℝ X := ∑ j : Fin n, b j • φ j
    have hS_bound : N b ≤ 2 * M_A := by
      have hbest0 : linSpanDualSeminorm A (ψ.1 - S) ≤ linSpanDualSeminorm A ψ.1 := by
        simpa [S, b] using hc_raw ψ 0
      have hψ_bound : linSpanDualSeminorm A ψ.1 ≤ M_A :=
        (hle_opNorm ψ.1).trans
          ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp ψ.2) hMA_nonneg).trans_eq
            (one_mul _))
      calc N b = linSpanDualSeminorm A (ψ.1 + (-(ψ.1 - S))) := by
              rw [neg_sub, add_sub_cancel]
        _ ≤ linSpanDualSeminorm A ψ.1 + linSpanDualSeminorm A (-(ψ.1 - S)) :=
              hsubadd ψ.1 (-(ψ.1 - S))
        _ = linSpanDualSeminorm A ψ.1 + linSpanDualSeminorm A (ψ.1 - S) := by rw [hneg]
        _ ≤ linSpanDualSeminorm A ψ.1 + linSpanDualSeminorm A ψ.1 := add_le_add le_rfl hbest0
        _ ≤ M_A + M_A := add_le_add hψ_bound hψ_bound
        _ = 2 * M_A := (two_mul M_A).symm
    have hb_norm : ‖b‖ ≤ 2 * M_A / δ := (le_div_iff₀' hδ_pos).mpr ((hN_lower b).trans hS_bound)
    exact (norm_le_pi_norm b k).trans hb_norm

/-- Exact attainment in `bidualSubspaceExtension c` from an arbitrary pointwise best-approximation
selector `c_raw` when `φ` is linearly independent on `Submodule.span ℝ A`. -/
theorem theorem1_bidual_attained_of_linearIndependent {A : Set X} (hA_compact : IsCompact A)
    (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ : ∀ ε : ℝ, 0 < ε → sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) ≤
      Metric.setGelfandWidth ℝ A n + ε)
    (hφ_li : LinearIndependent ℝ
      (fun k : Fin n ↦ (φ k).toLinearMap.domRestrict (Submodule.span ℝ A)))
    {c_raw : Fin n → Metric.closedBall (0 : StrongDual ℝ X) 1 → ℝ}
    (hc_raw : ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
      linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c_raw k ψ) • φ k) ≤
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k)) :
    ∃ hc : ∀ k, Memℓp (c_raw k) ⊤,
      let c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X := fun k ↦ ⟨c_raw k, hc k⟩
      Metric.linearWidth ℝ (bidualExtensionIsometry c '' A) n =
        Metric.absoluteLinearWidth ℝ A n := by
  have hc : ∀ k, Memℓp (c_raw k) ⊤ :=
    memℓp_of_isDualBallBestApprox_raw hA_compact.isBounded hφ_li hc_raw
  let c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X := fun k ↦ ⟨c_raw k, hc k⟩
  have hc_best : IsDualBallBestApprox A φ c := isDualBallBestApprox_iff.mpr hc_raw
  exact ⟨hc, theorem1_bidual_attained hA_compact hA_conv hA_symm hφ hc_best⟩

/-- Exact attainment in a codimension-at-most-`n` extension of `X` from an arbitrary pointwise
best-approximation selector `c_raw` when `φ` is linearly independent on `Submodule.span ℝ A`. -/
theorem theorem1_attained_of_linearIndependent {A : Set X} (hA_compact : IsCompact A)
    (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n : ℕ} {φ : Fin n → StrongDual ℝ X}
    (hφ : ∀ ε : ℝ, 0 < ε → sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin n, φ k x = 0})) ≤
      Metric.setGelfandWidth ℝ A n + ε)
    (hφ_li : LinearIndependent ℝ
      (fun k : Fin n ↦ (φ k).toLinearMap.domRestrict (Submodule.span ℝ A)))
    {c_raw : Fin n → Metric.closedBall (0 : StrongDual ℝ X) 1 → ℝ}
    (hc_raw : ∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin n → ℝ,
      linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, (c_raw k ψ) • φ k) ≤
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin n, b k • φ k)) :
    ∃ hc : ∀ k, Memℓp (c_raw k) ⊤,
      let c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X := fun k ↦ ⟨c_raw k, hc k⟩
      Module.rank ℝ (NormedSpace.dualBallSubspaceExtension c ⧸
          LinearMap.range (NormedSpace.universalIsometricExtensionSubspace c).toLinearMap) ≤ n ∧
        Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n =
          Metric.absoluteLinearWidth ℝ A n := by
  have hc : ∀ k, Memℓp (c_raw k) ⊤ :=
    memℓp_of_isDualBallBestApprox_raw hA_compact.isBounded hφ_li hc_raw
  let c : Fin n → NormedSpace.DualBallBoundedSpace ℝ X := fun k ↦ ⟨c_raw k, hc k⟩
  have hc_best : IsDualBallBestApprox A φ c := isDualBallBestApprox_iff.mpr hc_raw
  exact ⟨hc, theorem1_attained hA_compact hA_conv hA_symm hφ hc_best⟩

end NormedExtension

/-- Concrete counterexample showing that when `φ` has redundant coordinates on `span ℝ A`, an
unconstrained pointwise best-approximation selection `c_raw` on the dual unit ball can fail to be
bounded (`¬ Memℓp (c_raw 1) ⊤`), justifying the explicit boundedness requirement in
`IsDualBallBestApprox`. -/
theorem errata_theorem1_unbounded_bestApprox :
    let X := EuclideanSpace ℝ (Fin 2)
    let e₀ : X := EuclideanSpace.single 0 1
    let A : Set X := segment ℝ (-e₀) e₀
    ∃ (φ : Fin 2 → StrongDual ℝ X)
      (c_raw : Fin 2 → Metric.closedBall (0 : StrongDual ℝ X) 1 → ℝ),
      IsCompact A ∧ Convex ℝ A ∧ (∀ x ∈ A, -x ∈ A) ∧
      (∀ ε : ℝ, 0 < ε → sSup ((norm : X → ℝ) '' (A ∩ {x : X | ∀ k : Fin 2, φ k x = 0})) ≤
        Metric.setGelfandWidth ℝ A 2 + ε) ∧
      (∀ ψ : Metric.closedBall (0 : StrongDual ℝ X) 1, ∀ b : Fin 2 → ℝ,
        linSpanDualSeminorm A (ψ.1 - ∑ k : Fin 2, (c_raw k ψ) • φ k) ≤
          linSpanDualSeminorm A (ψ.1 - ∑ k : Fin 2, b k • φ k)) ∧
      ¬ Memℓp (c_raw 1) ⊤ := by
  classical
  set X := EuclideanSpace ℝ (Fin 2); set e₀ : X := EuclideanSpace.single 0 1
  set A : Set X := segment ℝ (-e₀) e₀
  let φ : Fin 2 → StrongDual ℝ X := fun k ↦
    { toFun := fun x ↦ x.ofLp k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply k).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous }
  let c_raw : Fin 2 → Metric.closedBall (0 : StrongDual ℝ X) 1 → ℝ := fun k ψ ↦
    if k = 0 then ψ.1 e₀ else if ‖ψ.1‖ = 0 then 0 else ‖ψ.1‖⁻¹
  have hA_compact : IsCompact A := by
    rw [show A = segment ℝ (-e₀) e₀ from rfl, segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hzero_A : (0 : X) ∈ A := by
    rw [show A = segment ℝ (-e₀) e₀ from rfl, segment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp only; module⟩
  refine ⟨φ, c_raw, hA_compact, convex_segment (-e₀) e₀, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [segment_eq_image'] at hx ⊢
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by dsimp only; module⟩
  · intro ε hε
    have hker : A ∩ {x : X | ∀ k : Fin 2, φ k x = 0} = {(0 : X)} := by
      ext x; exact ⟨by rintro ⟨_, hkx⟩; ext i; exact hkx i,
        by rintro rfl; exact ⟨hzero_A, fun _ ↦ rfl⟩⟩
    rw [hker, Set.image_singleton, norm_zero, csSup_singleton]
    exact add_nonneg (Metric.setGelfandWidth_nonneg ℝ A 2) hε.le
  · intro ψ b
    have hzero_err : linSpanDualSeminorm A (ψ.1 - ∑ k : Fin 2, (c_raw k ψ) • φ k) = 0 := by
      rw [linSpanDualSeminorm_apply]
      have himg : ((fun x ↦ |(ψ.1 - ∑ k : Fin 2, (c_raw k ψ) • φ k) x|) '' A) = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨?_, by rintro rfl; exact ⟨0, hzero_A, by simp⟩⟩
        rintro ⟨x, hx, rfl⟩
        rw [show A = segment ℝ (-e₀) e₀ from rfl, segment_eq_image'] at hx
        rcases hx with ⟨t, -, rfl⟩; dsimp only
        have hx_smul : (-e₀) + t • (e₀ - (-e₀)) = (2 * t - 1) • e₀ := by module
        rw [hx_smul, map_smul, smul_eq_mul]
        have heval : (ψ.1 - ∑ k : Fin 2, (c_raw k ψ) • φ k) e₀ = 0 := by
          have hφ0 : φ 0 e₀ = 1 := by
            change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1; simp
          have hφ1 : φ 1 e₀ = 0 := by
            change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0; simp
          have hc0 : c_raw 0 ψ = ψ.1 e₀ := rfl
          rw [sub_apply, Fin.sum_univ_two, add_apply, smul_apply, smul_apply, hφ0, hφ1, hc0]; ring
        rw [heval, mul_zero, abs_zero]
      rw [himg, csSup_singleton]
    rw [hzero_err, linSpanDualSeminorm_apply]
    exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)
  · rw [memℓp_infty_iff]; rintro ⟨C, hC⟩
    have hφ0_norm : ‖φ 0‖ = 1 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
      · rw [one_mul, Real.norm_eq_abs]
        have hsq : (x.ofLp 0) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
            Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x.ofLp 1)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg x))
      · have he0_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
        have hle := (φ 0).le_opNorm e₀
        have heval : φ 0 e₀ = 1 := by
          change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1; simp
        rw [heval, he0_norm, mul_one, Real.norm_eq_abs, abs_one] at hle; exact hle
    let N : ℕ := Nat.ceil (max C 0) + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    let ψN : Metric.closedBall (0 : StrongDual ℝ X) 1 :=
      ⟨(N : ℝ)⁻¹ • φ 0, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hφ0_norm, mul_one,
          abs_of_pos (inv_pos.mpr hN_pos), inv_le_one₀ hN_pos]
        exact_mod_cast Nat.succ_pos _⟩
    have hψN_norm : ‖ψN.1‖ = (N : ℝ)⁻¹ := by
      change ‖(N : ℝ)⁻¹ • φ 0‖ = (N : ℝ)⁻¹
      rw [norm_smul, Real.norm_eq_abs, hφ0_norm, mul_one, abs_of_pos (inv_pos.mpr hN_pos)]
    have hc_val : ‖c_raw 1 ψN‖ = N := by
      have hne0 : ‖ψN.1‖ ≠ 0 := by rw [hψN_norm]; exact inv_ne_zero hN_pos.ne'
      have h1 : c_raw 1 ψN = (N : ℝ) := by
        dsimp only [c_raw]; split_ifs with hk0
        · exact absurd hk0 (by decide)
        · rw [hψN_norm, inv_inv]
      rw [h1, Real.norm_eq_abs, abs_of_pos hN_pos]
    have hle_C : (N : ℝ) ≤ C := hc_val ▸ hC ⟨ψN, rfl⟩
    have hC_lt_N : C < (N : ℝ) := by
      have h1 : C ≤ max C 0 := le_max_left _ _
      have h2 : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
      dsimp [N]; push_cast; linarith
    linarith

end FiniteDimExtensionTheorem

/-! ### Preabsolute Linear Widths and Monotonicity Hierarchy -/

section PreabsoluteLinearWidth

universe u

section ExplicitAmbientSpace

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The $m$-preabsolute linear $n$-width $\Lambda_{n,m}(A, X)$ of a subset `A ⊆ X`: the infimum of
`Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n` over all tuples
`c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X` generating extensions of codimension at most
`m` inside `NormedSpace.DualBallBoundedSpace ℝ X`. -/
noncomputable def preabsoluteLinearWidth (A : Set X) (n m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X,
    Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n = r }

/-- Definitional formula for `preabsoluteLinearWidth`. -/
theorem preabsoluteLinearWidth_def (A : Set X) (n m : ℕ) :
    preabsoluteLinearWidth X A n m =
      sInf { r : ℝ | ∃ c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X,
        Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n = r } := by
  rfl

private lemma bddBelow_preabsoluteLinearWidthSet (A : Set X) (n m : ℕ) :
    BddBelow { r : ℝ | ∃ c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X,
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n = r } :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact Metric.linearWidth_nonneg ℝ _ n⟩

private lemma nonempty_preabsoluteLinearWidthSet (A : Set X) (n m : ℕ) :
    { r : ℝ | ∃ c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X,
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n = r
    }.Nonempty := ⟨_, 0, rfl⟩

/-- `preabsoluteLinearWidth` is always nonnegative. -/
theorem preabsoluteLinearWidth_nonneg (A : Set X) (n m : ℕ) : 0 ≤ preabsoluteLinearWidth X A n m :=
  Real.sInf_nonneg (by rintro _ ⟨c, rfl⟩; exact Metric.linearWidth_nonneg ℝ _ n)

end ExplicitAmbientSpace

section ImplicitBounds

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every tuple `c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X` gives an upper bound on
`preabsoluteLinearWidth X A n m`. -/
theorem preabsoluteLinearWidth_le (A : Set X) (n : ℕ) {m : ℕ}
    (c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X) :
    preabsoluteLinearWidth X A n m ≤
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n :=
  csInf_le (bddBelow_preabsoluteLinearWidthSet X A n m) ⟨c, rfl⟩

/-- Lower-bound characterization of `preabsoluteLinearWidth X A n m`. -/
theorem le_preabsoluteLinearWidth_iff {A : Set X} {n m : ℕ} {r : ℝ} :
    r ≤ preabsoluteLinearWidth X A n m ↔
      ∀ c : Fin m → NormedSpace.DualBallBoundedSpace ℝ X,
        r ≤ Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n := by
  rw [preabsoluteLinearWidth_def, le_csInf_iff (bddBelow_preabsoluteLinearWidthSet X A n m)
    (nonempty_preabsoluteLinearWidthSet X A n m)]
  exact ⟨fun h c ↦ h _ ⟨c, rfl⟩, by rintro h _ ⟨c, rfl⟩; exact h c⟩

end ImplicitBounds

section ExplicitMonotonicity

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At extension dimension $m = 0$, the preabsolute linear $n$-width equals the intrinsic linear
$n$-width `Metric.linearWidth ℝ A n`. -/
@[simp]
theorem preabsoluteLinearWidth_zero_right (A : Set X) (n : ℕ) :
    preabsoluteLinearWidth X A n 0 = Metric.linearWidth ℝ A n := by
  have heq (c : Fin 0 → NormedSpace.DualBallBoundedSpace ℝ X) :
      Metric.linearWidth ℝ (NormedSpace.universalIsometricExtensionSubspace c '' A) n =
        Metric.linearWidth ℝ A n := by
    have hsurj : Function.Surjective (NormedSpace.universalIsometricExtensionSubspace c) := by
      rintro ⟨y, hy⟩
      rw [NormedSpace.dualBallSubspaceExtension_def, Set.range_eq_empty, Submodule.span_empty,
        sup_bot_eq] at hy
      rcases hy with ⟨x, rfl⟩
      exact ⟨x, Subtype.ext (NormedSpace.universalIsometricExtensionSubspace_coe c x)⟩
    exact Metric.linearWidth_image_linearIsometryEquiv
      (LinearIsometryEquiv.ofSurjective (NormedSpace.universalIsometricExtensionSubspace c) hsurj)
      A n
  refine le_antisymm ?_ (le_preabsoluteLinearWidth_iff.mpr fun c ↦ (heq c).ge)
  exact (preabsoluteLinearWidth_le A n (0 : Fin 0 → NormedSpace.DualBallBoundedSpace ℝ X)).trans_eq
    (heq 0)

/-- `preabsoluteLinearWidth X A n` is antitone (nonincreasing) in the extension dimension `m`. -/
theorem preabsoluteLinearWidth_antitone_right (A : Set X) (n : ℕ) :
    Antitone (preabsoluteLinearWidth X A n) := by
  intro m₁ m₂ hm; refine le_preabsoluteLinearWidth_iff.mpr fun c₁ ↦ ?_
  let c₂ : Fin m₂ → NormedSpace.DualBallBoundedSpace ℝ X :=
    fun i ↦ if h : i.1 < m₁ then c₁ ⟨i.1, h⟩ else 0
  have hsub_eq : NormedSpace.dualBallSubspaceExtension c₁ =
      NormedSpace.dualBallSubspaceExtension c₂ := by
    rw [NormedSpace.dualBallSubspaceExtension_def, NormedSpace.dualBallSubspaceExtension_def]
    congr 1; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      have hcj : c₂ ⟨j.1, j.2.trans_le hm⟩ = c₁ j := by
        dsimp only [c₂]; split_ifs with hj <;> [rfl; exact absurd j.2 hj]
      rw [← hcj]; exact Submodule.subset_span ⟨⟨j.1, j.2.trans_le hm⟩, rfl⟩
    · rintro _ ⟨i, rfl⟩; dsimp only [c₂]; split_ifs with hi
      · exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
      · exact zero_mem _
  let e : NormedSpace.dualBallSubspaceExtension c₁ ≃ₗᵢ[ℝ]
      NormedSpace.dualBallSubspaceExtension c₂ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hsub_eq, norm_map' := fun _ ↦ rfl }
  have himg : NormedSpace.universalIsometricExtensionSubspace c₂ '' A =
      e '' (NormedSpace.universalIsometricExtensionSubspace c₁ '' A) := by
    rw [← Set.image_comp]; refine Set.image_congr fun x _ ↦ Subtype.ext ?_
    change (NormedSpace.universalIsometricExtensionSubspace c₂ x :
      NormedSpace.DualBallBoundedSpace ℝ X) =
      (NormedSpace.universalIsometricExtensionSubspace c₁ x : NormedSpace.DualBallBoundedSpace ℝ X)
    rw [NormedSpace.universalIsometricExtensionSubspace_coe,
      NormedSpace.universalIsometricExtensionSubspace_coe]
  refine (preabsoluteLinearWidth_le A n c₂).trans_eq ?_
  rw [himg, Metric.linearWidth_image_linearIsometryEquiv]

end ExplicitMonotonicity

section ImplicitHierarchy

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On any bounded subset `A ⊆ X`, `preabsoluteLinearWidth X A n m` is antitone in `n`. -/
theorem preabsoluteLinearWidth_antitone_left {A : Set X} (hA : Bornology.IsBounded A) (m : ℕ) :
    Antitone (fun n ↦ preabsoluteLinearWidth X A n m) := fun _ n₂ hn ↦
  le_preabsoluteLinearWidth_iff.mpr fun c ↦
    (preabsoluteLinearWidth_le A n₂ c).trans (Metric.linearWidth_antitone ℝ
      ((NormedSpace.universalIsometricExtensionSubspace c).isometry.lipschitzWith.isBounded_image
        hA) hn)

/-- Subset monotonicity of `preabsoluteLinearWidth` when the larger subset is bounded. -/
theorem preabsoluteLinearWidth_mono_set {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂)
    (hA₂ : Bornology.IsBounded A₂) (n m : ℕ) :
    preabsoluteLinearWidth X A₁ n m ≤ preabsoluteLinearWidth X A₂ n m :=
  le_preabsoluteLinearWidth_iff.mpr fun c ↦
    (preabsoluteLinearWidth_le A₁ n c).trans (Metric.linearWidth_mono_set (Set.image_mono hsub)
      ((NormedSpace.universalIsometricExtensionSubspace c).isometry.lipschitzWith.isBounded_image
        hA₂) n)

/-- On any bounded subset `A ⊆ X`, the Gelfand $n$-width bounds `preabsoluteLinearWidth X A n m`
from below for all `n, m : ℕ`. -/
theorem gelfandWidth_le_preabsoluteLinearWidth {A : Set X} (hA : Bornology.IsBounded A)
    (n m : ℕ) : Metric.setGelfandWidth ℝ A n ≤ preabsoluteLinearWidth X A n m :=
  le_preabsoluteLinearWidth_iff.mpr fun c ↦
    Metric.setGelfandWidth_le_linearWidth_isometry
      (NormedSpace.universalIsometricExtensionSubspace c) hA n

/-- For any bounded, convex, origin-symmetric subset `A ⊆ X` and `n ≤ m`,
`preabsoluteLinearWidth X A n m = Metric.absoluteLinearWidth ℝ A n`. -/
theorem preabsoluteLinearWidth_eq_absoluteLinearWidth_of_le {A : Set X}
    (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n m : ℕ}
    (hnm : n ≤ m) : preabsoluteLinearWidth X A n m = Metric.absoluteLinearWidth ℝ A n := by
  refine le_antisymm ((preabsoluteLinearWidth_antitone_right X A n hnm).trans ?_) ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, -, hlw⟩ := Metric.exists_finDim_extension_linearWidth_le hA_bdd
      ((balanced_iff_neg_mem hA_conv).mpr hA_symm) hA_conv n hε
    exact (preabsoluteLinearWidth_le A n c).trans hlw
  · rw [Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]
    exact gelfandWidth_le_preabsoluteLinearWidth hA_bdd n m

/-- At $m = n$, the preabsolute linear $n$-width coincides with the absolute linear $n$-width on
every bounded, convex, origin-symmetric subset `A ⊆ X`. -/
theorem preabsoluteLinearWidth_self_eq_absoluteLinearWidth {A : Set X}
    (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) :
    preabsoluteLinearWidth X A n n = Metric.absoluteLinearWidth ℝ A n :=
  preabsoluteLinearWidth_eq_absoluteLinearWidth_of_le hA_bdd hA_conv hA_symm le_rfl

/-- At $m = n$, the preabsolute linear $n$-width coincides with the Gelfand $n$-width on every
bounded, convex, origin-symmetric subset `A ⊆ X`. -/
theorem preabsoluteLinearWidth_self_eq_gelfandWidth {A : Set X} (hA_bdd : Bornology.IsBounded A)
    (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) (n : ℕ) :
    preabsoluteLinearWidth X A n n = Metric.setGelfandWidth ℝ A n := by
  rw [preabsoluteLinearWidth_self_eq_absoluteLinearWidth hA_bdd hA_conv hA_symm n,
    Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n]

/-- Complete preabsolute-width hierarchy on bounded, convex, origin-symmetric subsets `A ⊆ X` for
`0 ≤ m ≤ n`:
`d^n(A, X) = Λ_n(A, X) = Λ_{n,n}(A, X) ≤ Λ_{n,m}(A, X) ≤ Λ_{n,0}(A, X) = λ_n(A, X)`. -/
theorem preabsoluteLinearWidth_chain_of_isBounded {A : Set X} (hA_bdd : Bornology.IsBounded A)
    (hA_conv : Convex ℝ A) (hA_symm : ∀ x ∈ A, -x ∈ A) {n m : ℕ} (hm : m ≤ n) :
    Metric.setGelfandWidth ℝ A n = Metric.absoluteLinearWidth ℝ A n ∧
      Metric.absoluteLinearWidth ℝ A n = preabsoluteLinearWidth X A n n ∧
      preabsoluteLinearWidth X A n n ≤ preabsoluteLinearWidth X A n m ∧
      preabsoluteLinearWidth X A n m ≤ preabsoluteLinearWidth X A n 0 ∧
      preabsoluteLinearWidth X A n 0 = Metric.linearWidth ℝ A n :=
  ⟨(Metric.absoluteLinearWidth_eq_setGelfandWidth_real hA_bdd hA_conv hA_symm n).symm,
    (preabsoluteLinearWidth_self_eq_absoluteLinearWidth hA_bdd hA_conv hA_symm n).symm,
    preabsoluteLinearWidth_antitone_right X A n hm,
    preabsoluteLinearWidth_antitone_right X A n (Nat.zero_le m),
    preabsoluteLinearWidth_zero_right X A n⟩

/-- Complete preabsolute-width hierarchy on compact, convex, origin-symmetric subsets `A ⊆ X` for
`0 ≤ m ≤ n`. -/
theorem preabsoluteLinearWidth_chain {A : Set X} (hA_compact : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_symm : ∀ x ∈ A, -x ∈ A) {n m : ℕ} (hm : m ≤ n) :
    Metric.setGelfandWidth ℝ A n = Metric.absoluteLinearWidth ℝ A n ∧
      Metric.absoluteLinearWidth ℝ A n = preabsoluteLinearWidth X A n n ∧
      preabsoluteLinearWidth X A n n ≤ preabsoluteLinearWidth X A n m ∧
      preabsoluteLinearWidth X A n m ≤ preabsoluteLinearWidth X A n 0 ∧
      preabsoluteLinearWidth X A n 0 = Metric.linearWidth ℝ A n :=
  preabsoluteLinearWidth_chain_of_isBounded hA_compact.isBounded hA_conv hA_symm hm

end ImplicitHierarchy

end PreabsoluteLinearWidth

/-! ### Intended-Domain Non-Vacuity: Strict Finite-Dimensional Gap and Infinite-Dimensional Cube -/

section NonVacuityWitnesses

/-- `Metric.euclideanThreeOctahedron` is a compact subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_euclideanThreeOctahedron : IsCompact Metric.euclideanThreeOctahedron := by
  have hclosed : IsClosed Metric.euclideanThreeOctahedron := by
    rw [Metric.euclideanThreeOctahedron_def]
    exact isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_abs.comp
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous)) continuous_const
  have hbdd : Bornology.IsBounded Metric.euclideanThreeOctahedron := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).subset ?_
    intro x hx; rw [Metric.mem_euclideanThreeOctahedron_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : |x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2| ≤ 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hx
    have h0 : 0 ≤ |x.ofLp 0| := abs_nonneg _; have h1 : 0 ≤ |x.ofLp 1| := abs_nonneg _
    have h2 : 0 ≤ |x.ofLp 2| := abs_nonneg _
    refine Real.sqrt_le_one.mpr ?_; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1), sq_abs (x.ofLp 2),
      mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Intrinsic preabsolute width $\Lambda_{1,0}$ of `Metric.euclideanThreeOctahedron` equals
`Real.sqrt (2 / 3)`. -/
theorem preabsoluteLinearWidth_euclideanThreeOctahedron_one_zero :
    preabsoluteLinearWidth (EuclideanSpace ℝ (Fin 3)) Metric.euclideanThreeOctahedron 1 0 =
      Real.sqrt (2 / 3) := by
  rw [preabsoluteLinearWidth_zero_right, Metric.linearWidth_euclideanThreeOctahedron_one]

/-- One-dimensional extension preabsolute width $\Lambda_{1,1}$ of `Metric.euclideanThreeOctahedron`
equals `1 / Real.sqrt 2`. -/
theorem preabsoluteLinearWidth_euclideanThreeOctahedron_one_one :
    preabsoluteLinearWidth (EuclideanSpace ℝ (Fin 3)) Metric.euclideanThreeOctahedron 1 1 =
      1 / Real.sqrt 2 := by
  have hconv : Convex ℝ Metric.euclideanThreeOctahedron := by
    intro x hx y hy a b ha hb hab; rw [Metric.mem_euclideanThreeOctahedron_iff] at hx hy ⊢
    calc ∑ i : Fin 3, |(a • x + b • y).ofLp i|
        ≤ ∑ i : Fin 3, (a * |x.ofLp i| + b * |y.ofLp i|) := Finset.sum_le_sum fun i _ ↦ by
            change |a * x.ofLp i + b * y.ofLp i| ≤ a * |x.ofLp i| + b * |y.ofLp i|
            exact (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * (∑ i : Fin 3, |x.ofLp i|) + b * (∑ i : Fin 3, |y.ofLp i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hsymm : ∀ x ∈ Metric.euclideanThreeOctahedron, -x ∈ Metric.euclideanThreeOctahedron :=
    fun _ hx ↦ by simpa [Metric.mem_euclideanThreeOctahedron_iff] using hx
  rw [preabsoluteLinearWidth_self_eq_absoluteLinearWidth
    isCompact_euclideanThreeOctahedron.isBounded hconv hsymm 1,
    Metric.absoluteLinearWidth_euclideanThreeOctahedron_one]

/-- Strict gap $\Lambda_{1,1}(A, X) < \Lambda_{1,0}(A, X)$ on `Metric.euclideanThreeOctahedron`,
showing that a single extension coordinate strictly decreases the linear $1$-width. -/
theorem preabsoluteLinearWidth_strict_lt_euclideanThreeOctahedron :
    preabsoluteLinearWidth (EuclideanSpace ℝ (Fin 3)) Metric.euclideanThreeOctahedron 1 1 <
      preabsoluteLinearWidth (EuclideanSpace ℝ (Fin 3)) Metric.euclideanThreeOctahedron 1 0 := by
  rw [preabsoluteLinearWidth_euclideanThreeOctahedron_one_one,
    preabsoluteLinearWidth_euclideanThreeOctahedron_one_zero,
    ← Metric.absoluteLinearWidth_euclideanThreeOctahedron_one,
    ← Metric.linearWidth_euclideanThreeOctahedron_one]
  exact Metric.absoluteLinearWidth_lt_linearWidth_euclideanThreeOctahedron_one

/-- Dyadic Hilbert cube `{x ∈ ℓ_2(ℕ) | ∀ k, |x k| ≤ (1 / 2) ^ k}` inside the infinite-dimensional
Banach space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def hilbertCubeLp2 : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  { x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ k }

/-- Definitional formula for `hilbertCubeLp2`. -/
theorem hilbertCubeLp2_def :
    hilbertCubeLp2 = { x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ k } := by rfl

@[simp]
theorem mem_hilbertCubeLp2_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ hilbertCubeLp2 ↔ ∀ k : ℕ, |x k| ≤ (1 / 2 : ℝ) ^ k := by rfl

/-- The linear span of `hilbertCubeLp2` inside `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem not_finite_span_hilbertCubeLp2 :
    ¬ Module.Finite ℝ (Submodule.span ℝ hilbertCubeLp2) := by
  intro hfin
  let fam : ℕ → Submodule.span ℝ hilbertCubeLp2 := fun k ↦
    ⟨((1 / 2 : ℝ) ^ k) • lp.single 2 k (1 : ℝ), Submodule.subset_span fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [lp.coeFn_single, Pi.single_eq_of_ne hjk]⟩
  have hli : LinearIndependent ℝ fam := by
    rw [linearIndependent_iff']; intro s c hc k hk
    have heval := congrArg (fun f : Submodule.span ℝ hilbertCubeLp2 ↦ f.1 k) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fam] at heval
    have hsum : (∑ i ∈ s, c i * (((1 / 2 : ℝ) ^ i) *
        (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) k)) = c k * (1 / 2 : ℝ) ^ k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; rw [lp.coeFn_single, Pi.single_eq_of_ne hik.symm, mul_zero, mul_zero]
      · intro hk'; exact absurd hk hk'
    rw [hsum] at heval; exact (mul_eq_zero.mp heval).resolve_right (by positivity)
  have hlt := hli.lt_aleph0_of_finiteDimensional; simp at hlt

/-- `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finite_lp2 : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  not_finite_span_hilbertCubeLp2
    (Module.Finite.of_injective (Submodule.subtype _) Subtype.coe_injective)

/-- `hilbertCubeLp2` is convex over `ℝ`. -/
theorem convex_hilbertCubeLp2 : Convex ℝ hilbertCubeLp2 := by
  intro x hx y hy a b ha hb hab k; change |a * x k + b * y k| ≤ (1 / 2 : ℝ) ^ k
  calc |a * x k + b * y k| ≤ a * |x k| + b * |y k| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ ≤ a * (1 / 2 : ℝ) ^ k + b * (1 / 2 : ℝ) ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = (1 / 2 : ℝ) ^ k := by rw [← add_mul, hab, one_mul]

/-- `hilbertCubeLp2` is symmetric about the origin. -/
theorem symm_hilbertCubeLp2 : ∀ x ∈ hilbertCubeLp2, -x ∈ hilbertCubeLp2 :=
  fun _ hx k ↦ by simpa using hx k

/-- `hilbertCubeLp2` is a compact subset of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompact_hilbertCubeLp2 : IsCompact hilbertCubeLp2 := by
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let Box := ∀ k : ℕ, Set.Icc (-r k) (r k)
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hp2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by rw [hp2]; norm_num
  have hsum_r2 : Summable (fun k : ℕ ↦ (r k) ^ 2) := by
    have hgeom : (fun k : ℕ ↦ (r k) ^ 2) = fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
      ext k; dsimp [r]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hgeom]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmem_lp (u : Box) : Memℓp (fun k : ℕ ↦ (u k).1) 2 := by
    rw [memℓp_gen_iff hp2_pos]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_r2
    rw [hp2, Real.rpow_two, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (u k).2) 2
  let Φ : Box → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ ⟨fun k ↦ (u k).1, hmem_lp u⟩
  let Φn (n : ℕ) (u : Box) : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ∑ k ∈ Finset.range n, (u k).1 • lp.single 2 k (1 : ℝ)
  have hΦn_cont (n : ℕ) : Continuous (Φn n) :=
    continuous_finsetSum _ fun k _ ↦
      continuous_smul.comp ((continuous_subtype_val.comp (continuous_apply k)).prodMk
        continuous_const)
  have htail_bound (n : ℕ) (u : Box) : ‖Φ u - Φn n u‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    refine lp.norm_le_of_tsum_le hp2_pos (by positivity) ?_
    have hterm (k : ℕ) : ‖(Φ u - Φn n u) k‖ ^ (2 : ℝ≥0∞).toReal ≤
        if k < n then 0 else (1 / 4 : ℝ) ^ k := by
      rw [hp2, Real.rpow_two]
      have hsub_k : (Φ u - Φn n u) k = if k < n then 0 else (u k).1 := by
        simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Φ, Φn]
        split_ifs with hkn
        · have hsum_eq : (∑ i ∈ Finset.range n, (u i).1 * (lp.single 2 i (1 : ℝ) :
              lp (fun _ : ℕ ↦ ℝ) 2) k) = (u k).1 := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hik; rw [lp.coeFn_single, Pi.single_eq_of_ne hik.symm, mul_zero]
            · intro hk'; exact absurd (Finset.mem_range.mpr hkn) hk'
          rw [hsum_eq, sub_self]
        · have hsum_eq : (∑ i ∈ Finset.range n, (u i).1 * (lp.single 2 i (1 : ℝ) :
              lp (fun _ : ℕ ↦ ℝ) 2) k) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hik : k ≠ i := fun h ↦ hkn (h ▸ Finset.mem_range.mp hi)
              rw [lp.coeFn_single, Pi.single_eq_of_ne hik, mul_zero]
          rw [hsum_eq, sub_zero]
      rw [hsub_k]; split_ifs with hkn
      · simp
      · rw [Real.norm_eq_abs]
        calc |(u k).1| ^ 2 ≤ (r k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (u k).2) 2
          _ = (1 / 4 : ℝ) ^ k := by dsimp [r]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsum_ite : Summable (fun k : ℕ ↦ if k < n then (0 : ℝ) else (1 / 4 : ℝ) ^ k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    have htsum_le : (∑' k : ℕ, ‖(Φ u - Φn n u) k‖ ^ (2 : ℝ≥0∞).toReal) ≤
        ∑' k : ℕ, (if k < n then (0 : ℝ) else (1 / 4 : ℝ) ^ k) :=
      Summable.tsum_le_tsum hterm ((lp.memℓp (Φ u - Φn n u)).summable hp2_pos) hsum_ite
    refine htsum_le.trans ?_
    rw [← hsum_ite.sum_add_tsum_nat_add n]
    have hhead0 : (∑ i ∈ Finset.range n, (if i < n then (0 : ℝ) else (1 / 4 : ℝ) ^ i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h
    have htail_eq : (fun k : ℕ ↦ (if k + n < n then (0 : ℝ) else (1 / 4 : ℝ) ^ (k + n))) =
        fun k : ℕ ↦ (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ k := by
      ext k; rw [ite_eq_right_iff.mpr (by omega), pow_add, mul_comm]
    rw [hhead0, zero_add, htail_eq, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), hp2, Real.rpow_two]
    have hpow : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hunif : TendstoUniformly Φn Φ Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2
    filter_upwards [htend0.eventually (gt_mem_nhds hε)] with n hn u
    rw [dist_eq_norm]; exact (htail_bound n u).trans_lt hn
  have hΦ_cont : Continuous Φ :=
    hunif.continuous (Filter.Eventually.of_forall hΦn_cont).frequently
  have hrange : Set.range Φ = hilbertCubeLp2 := by
    ext x; exact ⟨by rintro ⟨u, rfl⟩ k; exact abs_le.mpr (u k).2,
      fun hx ↦ ⟨fun k ↦ ⟨x k, abs_le.mp (hx k)⟩, by ext k; rfl⟩⟩
  rw [← hrange]; exact isCompact_range hΦ_cont

/-- Every $m$-preabsolute linear $1$-width of `hilbertCubeLp2` is bounded below by `1 / 2`. -/
theorem half_le_preabsoluteLinearWidth_hilbertCubeLp2 (m : ℕ) :
    (1 / 2 : ℝ) ≤ preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 m := by
  refine le_trans ?_ (gelfandWidth_le_preabsoluteLinearWidth isCompact_hilbertCubeLp2.isBounded 1 m)
  rw [Metric.setGelfandWidth_eq_sInf_strongDual]
  obtain ⟨C₀, hC₀⟩ := isCompact_hilbertCubeLp2.isBounded.subset_closedBall 0
  refine le_csInf ⟨_, 0, ⟨C₀, by rintro _ ⟨x, hx, rfl⟩
                                 simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hx.1⟩,
    rfl⟩ ?_
  rintro _ ⟨φ, hbdd, rfl⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • lp.single 2 1 (1 : ℝ)
  have he₀_mem : e₀ ∈ hilbertCubeLp2 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk <;> [simp [e₀]; simp [e₀, Pi.single_eq_of_ne hk]]
  have he₁_mem : e₁ ∈ hilbertCubeLp2 := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp [e₁]
    · by_cases hk1 : k = 1
      · subst hk1; simp [e₁]
      · simp [e₁, lp.coeFn_single, Pi.single_eq_of_ne hk1]
  have he₀_norm : (1 / 2 : ℝ) ≤ ‖e₀‖ := by
    have h0 : (1 : ℝ) = ‖e₀ 0‖ := by simp [e₀]
    linarith [h0 ▸ lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) e₀ 0]
  have he₁_norm : (1 / 2 : ℝ) ≤ ‖e₁‖ := by
    have h1 : (1 / 2 : ℝ) = ‖e₁ 1‖ := by simp [e₁]
    exact h1 ▸ lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) e₁ 1
  let a₀ : ℝ := φ 0 e₀; let a₁ : ℝ := φ 0 e₁
  by_cases ha₀ : a₀ = 0
  · exact he₀_norm.trans (le_csSup hbdd ⟨e₀, ⟨he₀_mem, fun i ↦ by fin_cases i; exact ha₀⟩, rfl⟩)
  · by_cases ha₁ : a₁ = 0
    · exact he₁_norm.trans (le_csSup hbdd ⟨e₁, ⟨he₁_mem, fun i ↦ by fin_cases i; exact ha₁⟩, rfl⟩)
    · let M : ℝ := max |a₀| |a₁|
      have hM_pos : 0 < M := lt_max_of_lt_left (abs_pos.mpr ha₀)
      let w : lp (fun _ : ℕ ↦ ℝ) 2 := (a₁ / M) • e₀ - (a₀ / M) • e₁
      have hw_apply (k : ℕ) : w k = (a₁ / M) * Pi.single (M := fun _ : ℕ ↦ ℝ) 0 (1 : ℝ) k -
          (a₀ / M) * ((1 / 2 : ℝ) * Pi.single (M := fun _ : ℕ ↦ ℝ) 1 (1 : ℝ) k) := by
        simp only [w, e₀, e₁, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_single,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hw0 : w 0 = a₁ / M := by rw [hw_apply]; simp
      have hw1 : w 1 = -(a₀ / M) * (1 / 2) := by rw [hw_apply]; simp
      have hw_mem : w ∈ hilbertCubeLp2 := fun k ↦ by
        by_cases hk0 : k = 0
        · subst hk0; rw [hw0, abs_div, abs_of_pos hM_pos, pow_zero, div_le_one hM_pos]
          exact le_max_right _ _
        · by_cases hk1 : k = 1
          · subst hk1; rw [hw1, abs_mul, abs_neg, abs_div, abs_of_pos hM_pos, pow_one]
            have hle1 : |a₀| / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_left _ _)
            have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
            rw [hhalf]; linarith
          · rw [hw_apply, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]; norm_num
      have hw_ker : ∀ i : Fin 1, φ i w = 0 := fun i ↦ by
        fin_cases i; simp only [w, map_sub, map_smul, smul_eq_mul]
        change (a₁ / M) * a₀ - (a₀ / M) * a₁ = 0; ring
      have hw_norm : (1 / 2 : ℝ) ≤ ‖w‖ := by
        rcases max_choice |a₀| |a₁| with hM0 | hM1
        · have hw1_abs : ‖w 1‖ = 1 / 2 := by
            rw [hw1, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hM_pos,
              show M = |a₀| from hM0, div_self (abs_ne_zero.mpr ha₀), one_mul]; norm_num
          exact hw1_abs ▸ lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w 1
        · have hw0_abs : ‖w 0‖ = 1 := by
            rw [hw0, Real.norm_eq_abs, abs_div, abs_of_pos hM_pos, show M = |a₁| from hM1,
              div_self (abs_ne_zero.mpr ha₁)]
          linarith [hw0_abs ▸ lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w 0]
      exact hw_norm.trans (le_csSup hbdd ⟨w, ⟨hw_mem, hw_ker⟩, rfl⟩)

/-- Intended-domain infinite-dimensional Banach-space witness bundling infinite-dimensionality of
both `lp (fun _ : ℕ ↦ ℝ) 2` and `Submodule.span ℝ hilbertCubeLp2`, compactness, convexity, origin
symmetry, strict positivity `0 < Λ_{1,1}(hilbertCubeLp2, ℓ_2)`, and the preabsolute-width
monotonicity chain. -/
theorem intendedDomain_hilbertCubeLp2_witness :
    ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ Module.Finite ℝ (Submodule.span ℝ hilbertCubeLp2) ∧
      IsCompact hilbertCubeLp2 ∧ Convex ℝ hilbertCubeLp2 ∧
      (∀ x ∈ hilbertCubeLp2, -x ∈ hilbertCubeLp2) ∧
      0 < preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 1 ∧
      Metric.setGelfandWidth ℝ hilbertCubeLp2 1 = Metric.absoluteLinearWidth ℝ hilbertCubeLp2 1 ∧
      Metric.absoluteLinearWidth ℝ hilbertCubeLp2 1 =
        preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 1 ∧
      preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 1 ≤
        preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 0 ∧
      preabsoluteLinearWidth (lp (fun _ : ℕ ↦ ℝ) 2) hilbertCubeLp2 1 0 =
        Metric.linearWidth ℝ hilbertCubeLp2 1 := by
  obtain ⟨h1, h2, _, -, h5⟩ := preabsoluteLinearWidth_chain isCompact_hilbertCubeLp2
    convex_hilbertCubeLp2 symm_hilbertCubeLp2 (n := 1) (m := 1) le_rfl
  exact ⟨not_finite_lp2, not_finite_span_hilbertCubeLp2, isCompact_hilbertCubeLp2,
    convex_hilbertCubeLp2, symm_hilbertCubeLp2,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (half_le_preabsoluteLinearWidth_hilbertCubeLp2 1),
    h1, h2, preabsoluteLinearWidth_antitone_right _ hilbertCubeLp2 1 (Nat.zero_le 1), h5⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_05475
