module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.Metrizable.HilbertCube
public import Papers.arxiv_2409_20464.Compactness
public import Papers.arxiv_2409_20464.Defs
import Papers.arxiv_2409_20464.NormalityFibrations
import Papers.arxiv_2409_20464.TietzeContractibility
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# The Brouwer Fixed Point Theorem via Finite-Space Lifting Properties

This module formalizes Section 5 (Theorem `thm:BrowerFP`) of arXiv:2409.20464 under standard Lean
axioms:

* `brouwerFixedPoint_hilbertCube`: every continuous self-map of the Hilbert cube
  `TopologicalSpace.HilbertCube` has a fixed point, proved via finite-cube approximations and
  `TauCeti.brouwerFixedPoint_closedBall`.
* `exists_fixedPt_of_isRetract_hilbertCube`: the fixed point property passes to topological
  retracts of `TopologicalSpace.HilbertCube`.
* `thm_brouwer_fixed_point` and `thm_brouwer_fixed_point_hom`: universe-polymorphic Theorem 5.1 —
  if `K` is a separable metrizable space satisfying both
  `(K → •) ∈ contractibleGenProp.llp.rlp` and `(K → •) ∈ finiteClosedLt5Prop.llp.rlp`, then every
  continuous endomorphism of `K` has a fixed point.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology TopologicalSpace Set Filter

universe u

/-! ### Finite-dimensional cube approximations of the Hilbert cube -/

/-- The finite-dimensional unit cube `[0, 1]^n` used to approximate `HilbertCube`. -/
private abbrev FiniteCube (n : ℕ) : Type := Fin n → Set.Icc (0 : ℝ) 1

/-- Coordinate projection `HilbertCube → FiniteCube n` retaining the first `n` coordinates. -/
private def hilbertCubeProj (n : ℕ) : C(HilbertCube, FiniteCube n) where
  toFun x i := x i.val
  continuous_toFun := continuous_pi fun i ↦ continuous_apply i.val

/-- Zero-padding section `FiniteCube n → HilbertCube` extending by `0` beyond index `n`. -/
private def hilbertCubeIncl (n : ℕ) : C(FiniteCube n, HilbertCube) where
  toFun y k := if h : k < n then y ⟨k, h⟩ else hilbertCubeZero k
  continuous_toFun := continuous_pi fun k ↦ by
    by_cases h : k < n
    · simp only [h, dite_true]
      exact continuous_apply (⟨k, h⟩ : Fin n)
    · simp only [h, dite_false]
      exact continuous_const

private lemma hilbertCubeIncl_apply_lt (n : ℕ) (y : FiniteCube n) {k : ℕ} (hk : k < n) :
    hilbertCubeIncl n y k = y ⟨k, hk⟩ := by
  change (if h : k < n then y ⟨k, h⟩ else hilbertCubeZero k) = y ⟨k, hk⟩
  simp [hk]

/-- Homeomorphism between `FiniteCube n` and the closed unit ball in `Fin n → ℝ` (sup norm),
via the coordinatewise affine map `t ↦ 2 * t - 1`. -/
private noncomputable def finiteCubeHomeomorphClosedBall (n : ℕ) :
    FiniteCube n ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 where
  toFun y :=
    ⟨fun i ↦ 2 * (y i : ℝ) - 1, by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      have h0 : (0 : ℝ) ≤ (y i : ℝ) := (y i).2.1
      have h1 : (y i : ℝ) ≤ 1 := (y i).2.2
      constructor <;> linarith⟩
  invFun z i :=
    ⟨((z : Fin n → ℝ) i + 1) / 2, by
      have hz : ‖(z : Fin n → ℝ)‖ ≤ 1 := by
        have h := z.2
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact h
      have hi : |(z : Fin n → ℝ) i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z : Fin n → ℝ) i).trans hz
      rw [abs_le] at hi
      constructor <;> linarith⟩
  left_inv y := by
    ext i
    change ((2 * (y i : ℝ) - 1) + 1) / 2 = (y i : ℝ)
    ring
  right_inv z := by
    ext i
    change 2 * (((z : Fin n → ℝ) i + 1) / 2) - 1 = (z : Fin n → ℝ) i
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hcoord : Continuous (fun y : FiniteCube n ↦ (y i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact (continuous_const.mul hcoord).sub continuous_const
  continuous_invFun := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    have hcoord : Continuous (fun z : Metric.closedBall (0 : Fin n → ℝ) 1 ↦ (z : Fin n → ℝ) i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (hcoord.add continuous_const).div_const 2

/-- Brouwer fixed point theorem for `FiniteCube n`. -/
private theorem exists_fixedPt_finiteCube (n : ℕ) (g : C(FiniteCube n, FiniteCube n)) :
    ∃ y : FiniteCube n, g y = y := by
  let e := finiteCubeHomeomorphClosedBall n
  let g' : C(Metric.closedBall (0 : Fin n → ℝ) 1, Metric.closedBall (0 : Fin n → ℝ) 1) :=
    ⟨fun z ↦ e (g (e.symm z)), e.continuous.comp (g.continuous.comp e.symm.continuous)⟩
  obtain ⟨z, hz⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : Fin n → ℝ) zero_le_one g'
  refine ⟨e.symm z, ?_⟩
  have h1 : e (g (e.symm z)) = z := hz
  have h2 := congrArg e.symm h1
  simpa using h2

/-! ### Brouwer fixed point theorem for the Hilbert cube and its retracts -/

/-- Every continuous self-map of the Hilbert cube `[0, 1]^ℕ` has a fixed point. -/
theorem brouwerFixedPoint_hilbertCube (f : C(HilbertCube, HilbertCube)) :
    ∃ x : HilbertCube, f x = x := by
  have happrox : ∀ n : ℕ, ∃ x : HilbertCube, ∀ k < n, f x k = x k := by
    intro n
    let g : C(FiniteCube n, FiniteCube n) :=
      (hilbertCubeProj n).comp (f.comp (hilbertCubeIncl n))
    obtain ⟨y, hy⟩ := exists_fixedPt_finiteCube n g
    refine ⟨hilbertCubeIncl n y, fun k hk ↦ ?_⟩
    have hfix := congrFun hy ⟨k, hk⟩
    change f (hilbertCubeIncl n y) k = y ⟨k, hk⟩ at hfix
    rw [hilbertCubeIncl_apply_lt n y hk]
    exact hfix
  choose x hx using happrox
  obtain ⟨x₀, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (x n))
  refine ⟨x₀, funext fun k ↦ ?_⟩
  have hlim_x : Tendsto (fun m ↦ x (φ m) k) atTop (𝓝 (x₀ k)) :=
    ((continuous_apply k).tendsto x₀).comp hφ_lim
  have hlim_fx : Tendsto (fun m ↦ f (x (φ m)) k) atTop (𝓝 (f x₀ k)) :=
    (((continuous_apply k).comp f.continuous).tendsto x₀).comp hφ_lim
  have hev : (fun m ↦ f (x (φ m)) k) =ᶠ[atTop] (fun m ↦ x (φ m) k) := by
    refine Filter.eventually_atTop.mpr ⟨k + 1, fun m hm ↦ ?_⟩
    have hlt : k < φ m := lt_of_lt_of_le (Nat.lt_succ_self k) (hm.trans (hφ_mono.id_le m))
    exact hx (φ m) k hlt
  exact tendsto_nhds_unique hlim_fx (hlim_x.congr' hev.symm)

/-- The fixed point property passes to every topological retract of `HilbertCube`. -/
theorem exists_fixedPt_of_isRetract_hilbertCube {K : Type*} [TopologicalSpace K]
    (hK : IsRetract K HilbertCube) (f : C(K, K)) :
    ∃ x : K, f x = x := by
  obtain ⟨i, r, hri⟩ := isRetract_iff.mp hK
  obtain ⟨q, hq⟩ := brouwerFixedPoint_hilbertCube ((i.comp f).comp r)
  refine ⟨r q, ?_⟩
  have hrq := congrArg r hq
  have hleft : r (i (f (r q))) = f (r q) := by
    have := DFunLike.congr_fun hri (f (r q))
    simpa [ContinuousMap.comp_apply] using this
  simpa [ContinuousMap.comp_apply, hleft] using hrq

/-! ### Brouwer fixed point theorem via lifting properties (`thm:BrowerFP`) -/

/-- Retract characterization for a compact separable metrizable space satisfying the contractibility
lifting property `(K → •) ∈ {M → Λ, Λ → •}^{lr}`. -/
private theorem isRetract_hilbertCube_of_compact_contractible {K : Type u} [TopologicalSpace K]
    [SeparableSpace K] [MetrizableSpace K] [CompactSpace K]
    (hcontr : contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of K))) :
    IsRetract K HilbertCube := by
  obtain ⟨j, hj_emb⟩ := exists_isEmbedding_hilbertCube K
  let jUp : TopCat.of K ⟶ TopCat.of (ULift.{u} HilbertCube) :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (j x), continuous_uliftUp.comp hj_emb.continuous⟩
  have _ : MetrizableSpace (ULift.{u} HilbertCube) :=
    Homeomorph.ulift.isEmbedding.metrizableSpace
  have _ : T2Space (ULift.{u} HilbertCube) :=
    Homeomorph.ulift.isEmbedding.t2Space
  have hjUp_emb : Topology.IsEmbedding jUp :=
    Homeomorph.ulift.symm.isEmbedding.comp hj_emb
  have hjUp_closed : Topology.IsClosedEmbedding jUp :=
    ⟨hjUp_emb, (isCompact_range hjUp_emb.continuous).isClosed⟩
  have hllp : contractibleGenProp.{u}.llp jUp := by
    rw [llp_contractibleGenProp_iff]
    exact ⟨(hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding_of_metrizable jUp).mp hjUp_closed,
      hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding hjUp_closed⟩
  have hlift : HasLiftingProperty jUp (toPt (TopCat.of K)) := hcontr jUp hllp
  rw [hasLiftingProperty_toPt_iff] at hlift
  obtain ⟨rUp, hrUp⟩ := hlift (𝟙 (TopCat.of K))
  rw [isRetract_iff]
  refine ⟨⟨j, hj_emb.continuous⟩,
    ⟨fun q ↦ rUp (ULift.up q), rUp.hom.continuous.comp continuous_uliftUp⟩, ?_⟩
  ext x
  exact hrUp x

/-- Brouwer fixed point theorem via finite-space lifting properties (Theorem 5.1, `thm:BrowerFP`):
let `K` be a separable metrizable space such that `(K → •) ∈ {M → Λ, Λ → •}^{lr}` and
`(K → •) ∈ finiteClosedLt5Prop.llp.rlp`. Then every continuous self-map `f : C(K, K)` has a fixed
point. -/
theorem thm_brouwer_fixed_point {K : Type u} [TopologicalSpace K] [SeparableSpace K]
    [MetrizableSpace K]
    (hcontr : contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of K)))
    (hcomp : finiteClosedLt5Prop.{u}.llp.rlp (toPt (TopCat.of K)))
    (f : C(K, K)) :
    ∃ x : K, f x = x := by
  have _ : CompactSpace K :=
    (compactSpace_iff_mem_rlp_llp_finiteClosedLt5Prop K).mpr hcomp
  exact exists_fixedPt_of_isRetract_hilbertCube
    (isRetract_hilbertCube_of_compact_contractible hcontr) f

/-- `TopCat` endomorphism form of the Brouwer fixed point theorem via finite-space lifting
properties (Theorem 5.1, `thm:BrowerFP`). -/
theorem thm_brouwer_fixed_point_hom {K : Type u} [TopologicalSpace K] [SeparableSpace K]
    [MetrizableSpace K]
    (hcontr : contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of K)))
    (hcomp : finiteClosedLt5Prop.{u}.llp.rlp (toPt (TopCat.of K)))
    (f : TopCat.of K ⟶ TopCat.of K) :
    ∃ x : K, f x = x :=
  thm_brouwer_fixed_point hcontr hcomp f.hom

/-- Concrete non-degenerate witness verifying both lifting hypotheses of `thm_brouwer_fixed_point`
on `[-1, 1]`. -/
theorem thm_brouwer_fixed_point_Icc_witness :
    contractibleGenProp.{0}.llp.rlp (toPt (TopCat.of (Set.Icc (-1 : ℝ) 1))) ∧
      finiteClosedLt5Prop.{0}.llp.rlp (toPt (TopCat.of (Set.Icc (-1 : ℝ) 1))) :=
  ⟨Icc_neg_one_one_mem_rlp_llp,
    (compactSpace_iff_mem_rlp_llp_finiteClosedLt5Prop (Set.Icc (-1 : ℝ) 1)).mp inferInstance⟩

end Papers.arxiv_2409_20464
