module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2407_19276.Defs
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Infinite-Dimensional Characterizations, Matrix Representations, and Monomial Maps

Formalizes Section 3 of `arXiv:2407.19276v1` over `𝕜` (`ℝ` or `ℂ`,
`[RCLike 𝕜]`):

- Coordinate characterizations of TEA pairs and norm-parallel pairs in `ℓ₁(Λ)`, `c₀(Λ)`, and
  `ℓ_∞(Λ)`, plus strict-convexity characterizations in `ℓ_p(Λ)`
  (`1 < p < ∞`).
- The isometric isomorphism `ℓ_∞(Λ) ≃ₗᵢ[𝕜] C(StoneCech Λ, 𝕜)`.
- Infinite matrix representations for `ℓ_p(Λ)` and `c₀(Λ)`: uniqueness for continuous operators on
  `ℓ_p(Λ)` (`p < ∞`) and `c₀(Λ)`, counterexamples on `c₀(ℕ)` and `ℓ_∞(ℕ)` with zero matrix, and
  uniqueness for weak*-to-weak* continuous linear maps on `ℓ_∞(Λ)`.
- Infinite-dimensional bounded invertible monomial operators and generalized permutation isometries
  on `ℓ_p(Λ)` and `c₀(Λ)`, and preservation invariance under `γ • (U ∘ₗ T ∘ₗ V)`.

## Main declarations

- `NormedSpace.preservesTEAPairs_pos_smul_iff`,
  `NormedSpace.preservesNormParallel_pos_smul_iff`,
  `NormedSpace.preservesTEAPairs_pos_smul_comp_iff`,
  `NormedSpace.preservesNormParallel_pos_smul_comp_iff`.
- `lp.isTEAPair_iff_of_one_lt_lt_top`, `lp.isNormParallel_iff_of_one_lt_lt_top`.
- `lp.isTEAPair_one_iff`, `lp.isNormParallel_one_iff`,
  `ZeroAtInftyContinuousMap.peakSet`, `ZeroAtInftyContinuousMap.peakSet_def`,
  `ZeroAtInftyContinuousMap.mem_peakSet`, `ZeroAtInftyContinuousMap.finite_peakSet`,
  `ZeroAtInftyContinuousMap.nonempty_peakSet`, `ZeroAtInftyContinuousMap.isTEAPair_iff`,
  `ZeroAtInftyContinuousMap.isNormParallel_iff`, `lp.isTEAPair_top_iff`,
  `lp.isNormParallel_top_iff`.
- `lp.stoneCechExtendBall`, `lp.topLinearIsometryEquivContinuousMapStoneCech`,
  `lp.topLinearIsometryEquivContinuousMapStoneCech_apply_unit`,
  `lp.topLinearIsometryEquivContinuousMapStoneCech_symm_apply`.
- `lp.repMatrix`, `ZeroAtInftyContinuousMap.repMatrix`, `lp.hasSum_repMatrix_mul`,
  `lp.eq_of_repMatrix_eq`, `ZeroAtInftyContinuousMap.hasSum_repMatrix_mul`,
  `ZeroAtInftyContinuousMap.eq_of_repMatrix_eq`,
  `ZeroAtInftyContinuousMap.exists_ne_zero_repMatrix_eq_zero`,
  `lp.exists_top_clm_ne_zero_repMatrix_eq_zero`, `lp.inftyToWeakDual`,
  `lp.tendsto_inftyToWeakDual_sum_single`, `lp.eq_of_repMatrix_eq_of_weakStarContinuous`.
- `lp.memℓp_monomial`, `lp.norm_monomial_le`, `lp.monomialCLM`, `lp.monomialLinearEquiv`,
  `lp.genPermLinearIsometryEquiv`, `ZeroAtInftyContinuousMap.tendsto_genPerm_cofinite`,
  `ZeroAtInftyContinuousMap.genPermLinearIsometryEquiv`, and their preservation equivalences.

## Source correspondence

- Section 3 (`\label{s:inf-dim}`, `arXiv:2407.19276v1`, lines 811–902):
  - Strict convexity remarks (lines 838–844): `lp.isTEAPair_iff_of_one_lt_lt_top`,
    `lp.isNormParallel_iff_of_one_lt_lt_top`.
  - Stone–Čech remark (lines 848–850): `lp.topLinearIsometryEquivContinuousMapStoneCech`.
  - `\label{lem:inf-seqn-para}` (lines 852–867):
    (a) `lp.isTEAPair_one_iff`, `lp.isNormParallel_one_iff`;
    (b) `ZeroAtInftyContinuousMap.isTEAPair_iff`, `ZeroAtInftyContinuousMap.isNormParallel_iff`;
    (c) `lp.isTEAPair_top_iff`, `lp.isNormParallel_top_iff`.
  - Matrix representations & counterexamples (lines 869–886): `lp.repMatrix`,
    `ZeroAtInftyContinuousMap.repMatrix`, `lp.eq_of_repMatrix_eq`,
    `ZeroAtInftyContinuousMap.eq_of_repMatrix_eq`,
    `ZeroAtInftyContinuousMap.exists_ne_zero_repMatrix_eq_zero`,
    `lp.exists_top_clm_ne_zero_repMatrix_eq_zero`, `lp.eq_of_repMatrix_eq_of_weakStarContinuous`.
  - Monomial & generalized permutation invariance (lines 888–902): `lp.monomialCLM`,
    `lp.monomialLinearEquiv`, `lp.genPermLinearIsometryEquiv`,
    `ZeroAtInftyContinuousMap.genPermLinearIsometryEquiv`, and preservation equivalences.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2407_19276

open _root_.ZeroAtInftyContinuousMap

/-! ### Private Helpers -/

private lemma isNonnegReal_ofReal_pos_mul_iff {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r)
    {z : 𝕜} : RCLike.IsNonnegReal ((r : 𝕜) * z) ↔ RCLike.IsNonnegReal z := by
  refine ⟨fun h ↦ ?_, fun h ↦ (RCLike.isNonnegReal_ofReal_iff.mpr hr.le).mul h⟩
  have hprod := (RCLike.isNonnegReal_ofReal_iff.mpr (inv_nonneg.mpr hr.le)).mul h
  rwa [← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one,
    one_mul] at hprod

private lemma star_mul_self_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [RCLike.star_def, RCLike.conj_mul, hz, RCLike.ofReal_one, one_pow]

private lemma mul_star_self_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

private lemma eq_left_of_mul_eq_of_le {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hc0 : 0 < c) (hd0 : 0 < d) (hac : a ≤ c) (hbd : b ≤ d) (hprod : a * b = c * d) :
    a = c ∧ b = d := by
  have ha : a = c := by
    by_contra hne
    have hlt : a < c := lt_of_le_of_ne hac hne
    have hmul : a * b < c * d :=
      (mul_le_mul_of_nonneg_left hbd ha0).trans_lt (mul_lt_mul_of_pos_right hlt hd0)
    linarith
  have hb : b = d := by nlinarith
  exact ⟨ha, hb⟩

/-! ### Positive-Scalar and Two-Sided Equivalence Invariance of Preservers -/

namespace NormedSpace

section PosSmulComp

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

/-- Scaling a linear map by a positive real scalar `(γ : 𝕜)` preserves TEA-pair preservation in
both directions. -/
theorem preservesTEAPairs_pos_smul_iff {γ : ℝ} (hγ : 0 < γ) (T : E₂ →ₗ[𝕜] F₁) :
    PreservesTEAPairs (((γ : ℝ) : 𝕜) • T) ↔ PreservesTEAPairs T := by
  have hnorm (z : F₁) : ‖((γ : ℝ) : 𝕜) • z‖ = γ * ‖z‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hγ.le]
  rw [preservesTEAPairs_iff, preservesTEAPairs_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  simp only [isTEAPair_iff, LinearMap.smul_apply]
  rw [← smul_add, hnorm, hnorm, hnorm, ← mul_add]
  exact mul_left_cancel_iff_of_pos hγ

/-- Scaling a linear map by a positive real scalar `(γ : 𝕜)` preserves norm-parallel preservation in
both directions. -/
theorem preservesNormParallel_pos_smul_iff {γ : ℝ} (hγ : 0 < γ) (T : E₂ →ₗ[𝕜] F₁) :
    PreservesNormParallel (((γ : ℝ) : 𝕜) • T) ↔ PreservesNormParallel T := by
  have hnorm (z : F₁) : ‖((γ : ℝ) : 𝕜) • z‖ = γ * ‖z‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hγ.le]
  rw [preservesNormParallel_iff, preservesNormParallel_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ exists_congr fun μ ↦
    and_congr_right fun _ ↦ ?_
  have hsmul : ((γ : ℝ) : 𝕜) • T x + μ • ((γ : ℝ) : 𝕜) • T y =
      ((γ : ℝ) : 𝕜) • (T x + μ • T y) := by rw [smul_add, smul_comm]
  simp only [LinearMap.smul_apply]
  rw [hsmul, hnorm, hnorm, hnorm, ← mul_add]
  exact mul_left_cancel_iff_of_pos hγ

/-- Composing `T` on the left by a two-way TEA preserver `U`, on the right by a surjective
two-way TEA preserver `V`, and scaling by positive `γ` preserves TEA preservation both ways. -/
theorem preservesTEAPairs_pos_smul_comp_iff {γ : ℝ} (hγ : 0 < γ)
    {U : F₁ →ₗ[𝕜] F₂} {V : E₁ →ₗ[𝕜] E₂} {T : E₂ →ₗ[𝕜] F₁}
    (hU : PreservesTEAPairsBothWays U) (hV : PreservesTEAPairsBothWays V)
    (hV_surj : Function.Surjective V) :
    PreservesTEAPairs (((γ : ℝ) : 𝕜) • (U.comp (T.comp V))) ↔ PreservesTEAPairs T := by
  rw [preservesTEAPairs_pos_smul_iff hγ, preservesTEAPairs_iff, preservesTEAPairs_iff]
  rw [preservesTEAPairsBothWays_iff] at hU hV
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ (hU _ _).mpr (h (V x) (V y) ((hV x y).mpr hxy))⟩
  obtain ⟨x', rfl⟩ := hV_surj x
  obtain ⟨y', rfl⟩ := hV_surj y
  exact (hU _ _).mp (h x' y' ((hV x' y').mp hxy))

/-- Composing `T` on the left by a two-way norm-parallel preserver `U`, on the right by a
surjective two-way norm-parallel preserver `V`, and scaling by positive `γ` preserves norm-parallel
preservation both ways. -/
theorem preservesNormParallel_pos_smul_comp_iff {γ : ℝ} (hγ : 0 < γ)
    {U : F₁ →ₗ[𝕜] F₂} {V : E₁ →ₗ[𝕜] E₂} {T : E₂ →ₗ[𝕜] F₁}
    (hU : PreservesNormParallelBothWays U) (hV : PreservesNormParallelBothWays V)
    (hV_surj : Function.Surjective V) :
    PreservesNormParallel (((γ : ℝ) : 𝕜) • (U.comp (T.comp V))) ↔ PreservesNormParallel T := by
  rw [preservesNormParallel_pos_smul_iff hγ, preservesNormParallel_iff, preservesNormParallel_iff]
  rw [preservesNormParallelBothWays_iff] at hU hV
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ (hU _ _).mpr (h (V x) (V y) ((hV x y).mpr hxy))⟩
  obtain ⟨x', rfl⟩ := hV_surj x
  obtain ⟨y', rfl⟩ := hV_surj y
  exact (hU _ _).mp (h x' y' ((hV x' y').mp hxy))

end PosSmulComp

end NormedSpace

/-! ### Lemma 3.1: Characterizations of TEA and Parallel Pairs in `ℓ₁`, `c₀`, `ℓ_∞`, and `ℓ_p` -/

namespace lp

section StrictConvexAndL1

variable {𝕜 Λ : Type*} [RCLike 𝕜]

/-- For `1 < p < ∞`, two nonzero vectors `x, y` in `lp (fun _ : Λ ↦ 𝕜) p` form a TEA pair if and
only if `x = t • y` for some `t : ℝ` with `0 < t`. -/
theorem isTEAPair_iff_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {x y : lp (fun _ : Λ ↦ 𝕜) p} (hx : x ≠ 0) (hy : y ≠ 0) :
    NormedSpace.IsTEAPair x y ↔ ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have hsc : StrictConvexSpace ℝ (lp (fun _ : Λ ↦ 𝕜) p) :=
    strictConvexSpace_of_one_lt_lt_top hp hp_top
  refine ⟨fun h ↦ h.exists_pos_smul_eq hx hy, ?_⟩
  rintro ⟨t, ht, rfl⟩
  have hadd : t • y + y = (t + 1) • y := by rw [add_smul, one_smul]
  rw [NormedSpace.isTEAPair_iff, hadd, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (by linarith), add_mul, one_mul]

/-- For `1 < p < ∞`, two nonzero vectors `x, y` in `lp (fun _ : Λ ↦ 𝕜) p` are norm-parallel if
and only if `x = c • y` for some scalar `c : 𝕜`. -/
theorem isNormParallel_iff_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {x y : lp (fun _ : Λ ↦ 𝕜) p} (hx : x ≠ 0) (hy : y ≠ 0) :
    NormedSpace.IsNormParallel 𝕜 x y ↔ ∃ c : 𝕜, x = c • y := by
  have hsc : StrictConvexSpace ℝ (lp (fun _ : Λ ↦ 𝕜) p) :=
    strictConvexSpace_of_one_lt_lt_top hp hp_top
  exact ⟨fun h ↦ h.exists_smul_eq hx hy,
    fun h ↦ NormedSpace.isNormParallel_of_linearDependent (Or.inl h)⟩

/-- **Lemma 3.1(a) (TEA pairs in `ℓ₁`)**: two vectors `x, y` in `lp (fun _ : Λ ↦ 𝕜) 1` form a
TEA pair if and only if `star (x l) * y l` is a nonnegative real scalar for every `l : Λ`. -/
theorem isTEAPair_one_iff {x y : lp (fun _ : Λ ↦ 𝕜) 1} :
    NormedSpace.IsTEAPair x y ↔ ∀ l : Λ, RCLike.IsNonnegReal (star (x l) * y l) := by
  have hx : HasSum (fun l ↦ ‖x l‖) ‖x‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) x
  have hy : HasSum (fun l ↦ ‖y l‖) ‖y‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) y
  have hxy : HasSum (fun l ↦ ‖x l + y l‖) ‖x + y‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) (x + y)
  rw [NormedSpace.isTEAPair_iff]
  constructor
  · intro h l
    have hdiff : HasSum (fun i ↦ ‖x i‖ + ‖y i‖ - ‖x i + y i‖) 0 := by
      have h0 : ‖x‖ + ‖y‖ - ‖x + y‖ = 0 := by linarith
      simpa [h0] using (hx.add hy).sub hxy
    have hzero := (hasSum_zero_iff_of_nonneg fun i ↦
      sub_nonneg.mpr (norm_add_le (x i) (y i))).mp hdiff
    have hl : ‖x l‖ + ‖y l‖ - ‖x l + y l‖ = 0 := congrFun hzero l
    exact RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp (by linarith)
  · intro h
    have heq : (fun l ↦ ‖x l + y l‖) = fun l ↦ ‖x l‖ + ‖y l‖ := funext fun l ↦
      RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr (h l)
    exact hxy.unique (heq ▸ hx.add hy)

/-- **Lemma 3.1(a) (parallel pairs in `ℓ₁`)**: two vectors `x, y` in `lp (fun _ : Λ ↦ 𝕜) 1` are
norm-parallel if and only if there exists a unimodular scalar `μ : 𝕜` (`‖μ‖ = 1`) such that
`μ * (star (x l) * y l)` is a nonnegative real scalar for every `l : Λ`. -/
theorem isNormParallel_one_iff {x y : lp (fun _ : Λ ↦ 𝕜) 1} :
    NormedSpace.IsNormParallel 𝕜 x y ↔
      ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ∀ l : Λ, RCLike.IsNonnegReal (μ * (star (x l) * y l)) := by
  rw [NormedSpace.isNormParallel_iff_exists_isTEAPair]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [isTEAPair_one_iff]
  exact forall_congr' fun l ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end StrictConvexAndL1

end lp

namespace ZeroAtInftyContinuousMap

section PeakSetAndC0

variable {Λ 𝕜 : Type*} [TopologicalSpace Λ]

/-- The *peak set* of a function `x : C₀(Λ, 𝕜)` is the set of indices where `‖x l‖ = ‖x‖`. -/
def peakSet [SeminormedAddCommGroup 𝕜] (x : C₀(Λ, 𝕜)) : Set Λ :=
  {l | ‖x l‖ = ‖x‖}

/-- Definitional equality for `ZeroAtInftyContinuousMap.peakSet`. -/
theorem peakSet_def [SeminormedAddCommGroup 𝕜] (x : C₀(Λ, 𝕜)) :
    peakSet x = {l | ‖x l‖ = ‖x‖} := rfl

/-- Membership characterization for `ZeroAtInftyContinuousMap.peakSet`. -/
@[simp, grind =]
theorem mem_peakSet [SeminormedAddCommGroup 𝕜] {x : C₀(Λ, 𝕜)} {l : Λ} :
    l ∈ peakSet x ↔ ‖x l‖ = ‖x‖ := Iff.rfl

/-- For a nonzero element `x` of `C₀(Λ, 𝕜)` on a discrete space `Λ`, the peak set is finite. -/
theorem finite_peakSet [DiscreteTopology Λ] [NormedAddCommGroup 𝕜] {x : C₀(Λ, 𝕜)} (hx : x ≠ 0) :
    (peakSet x).Finite := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfin : {l : Λ | ¬‖x l‖ < ‖x‖}.Finite :=
    Filter.eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp x.tendsto_cofinite _ hxpos)
  exact hfin.subset fun l hl ↦ not_lt.mpr (mem_peakSet.mp hl).ge

/-- For a nonzero element `x` of `C₀(Λ, 𝕜)` on a discrete space `Λ`, the peak set is nonempty. -/
theorem nonempty_peakSet [DiscreteTopology Λ] [SeminormedAddCommGroup 𝕜] {x : C₀(Λ, 𝕜)}
    (hx : x ≠ 0) : (peakSet x).Nonempty := by
  have hne : Nonempty Λ := not_isEmpty_iff.mp fun _ ↦ hx (eq_of_empty x 0)
  exact exists_norm_coe_eq_norm x

/-- **Lemma 3.1(b) (TEA pairs in `c₀`)**: for nonempty discrete `Λ`, two vectors `x, y` in
`C₀(Λ, 𝕜)` form a TEA pair if and only if `star (x l) * y l = ((‖x‖ * ‖y‖ : ℝ) : 𝕜)` at some
index `l : Λ`. -/
theorem isTEAPair_iff [DiscreteTopology Λ] [Nonempty Λ] [RCLike 𝕜] {x y : C₀(Λ, 𝕜)} :
    NormedSpace.IsTEAPair x y ↔ ∃ l : Λ, star (x l) * y l = ((‖x‖ * ‖y‖ : ℝ) : 𝕜) := by
  rw [NormedSpace.isTEAPair_iff]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := exists_norm_coe_eq_norm (x + y)
    have htri : ‖x l + y l‖ ≤ ‖x l‖ + ‖y l‖ := norm_add_le (x l) (y l)
    have hxl_le : ‖x l‖ ≤ ‖x‖ := norm_coe_le_norm x l
    have hyl_le : ‖y l‖ ≤ ‖y‖ := norm_coe_le_norm y l
    have hl' : ‖x l + y l‖ = ‖x‖ + ‖y‖ := hl.trans h
    have hadd_eq : ‖x l + y l‖ = ‖x l‖ + ‖y l‖ := by linarith
    have hxl : ‖x l‖ = ‖x‖ := by linarith
    have hyl : ‖y l‖ = ‖y‖ := by linarith
    obtain ⟨r, hr, hst⟩ :=
      RCLike.isNonnegReal_iff.mp (RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp hadd_eq)
    have hr_eq : r = ‖x‖ * ‖y‖ := by
      have hnorm := congrArg norm hst
      rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg hr, hxl, hyl] at hnorm
      exact hnorm.symm
    exact ⟨l, by rw [hst, hr_eq]⟩
  · rintro ⟨l, hl⟩
    by_cases hx : x = 0; · simp [hx]
    by_cases hy : y = 0; · simp [hy]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hprod : ‖x l‖ * ‖y l‖ = ‖x‖ * ‖y‖ := by
      have hnorm := congrArg norm hl
      simpa [norm_mul, norm_star, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg hx_pos.le hy_pos.le)] using hnorm
    obtain ⟨hxl, hyl⟩ := eq_left_of_mul_eq_of_le (norm_nonneg _) hx_pos hy_pos
      (norm_coe_le_norm x l) (norm_coe_le_norm y l) hprod
    have hnn : RCLike.IsNonnegReal (star (x l) * y l) :=
      RCLike.isNonnegReal_iff.mpr ⟨‖x‖ * ‖y‖, mul_nonneg hx_pos.le hy_pos.le, hl⟩
    have hadd_eq : ‖x l + y l‖ = ‖x l‖ + ‖y l‖ :=
      RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn
    have hle₁ : ‖x l + y l‖ ≤ ‖x + y‖ := by simpa using norm_coe_le_norm (x + y) l
    have hle₂ : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    linarith

/-- **Lemma 3.1(b) (parallel pairs in `c₀`)**: for nonempty discrete `Λ`, two vectors `x, y` in
`C₀(Λ, 𝕜)` are norm-parallel if and only if `‖star (x l) * y l‖ = ‖x‖ * ‖y‖` at some index
`l : Λ`. -/
theorem isNormParallel_iff [DiscreteTopology Λ] [Nonempty Λ] [RCLike 𝕜] {x y : C₀(Λ, 𝕜)} :
    NormedSpace.IsNormParallel 𝕜 x y ↔ ∃ l : Λ, ‖star (x l) * y l‖ = ‖x‖ * ‖y‖ := by
  rw [NormedSpace.isNormParallel_iff_exists_isTEAPair]
  constructor
  · rintro ⟨μ, hμ, htea⟩
    obtain ⟨l, hl⟩ := isTEAPair_iff.mp htea
    refine ⟨l, ?_⟩
    have hnorm := congrArg norm hl
    rw [norm_smul, hμ, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))] at hnorm
    simpa [norm_mul, norm_star, hμ] using hnorm
  · rintro ⟨l, hl⟩
    obtain ⟨μ, hμ, hμz⟩ := RCLike.exists_unimodular_mul_eq_norm (star (x l) * y l)
    refine ⟨μ, hμ, isTEAPair_iff.mpr ⟨l, ?_⟩⟩
    rw [norm_smul, hμ, one_mul, _root_.smul_apply, smul_eq_mul, mul_left_comm, hμz, hl]

end PeakSetAndC0

end ZeroAtInftyContinuousMap

namespace lp

section LInftyCharacterizations

variable {𝕜 Λ : Type*} [RCLike 𝕜]

private lemma exists_ultrafilter_limit_in_closedBall {x : lp (fun _ : Λ ↦ 𝕜) ∞}
    (U : Ultrafilter Λ) :
    ∃ a : 𝕜, ‖a‖ ≤ ‖x‖ ∧ Filter.Tendsto (fun l ↦ x l) ↑U (𝓝 a) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hmem : Metric.closedBall (0 : 𝕜) ‖x‖ ∈ (U.map (fun l ↦ x l) : Filter 𝕜) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    refine Filter.univ_mem' fun l ↦ ?_
    change x l ∈ Metric.closedBall (0 : 𝕜) ‖x‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x l
  obtain ⟨a, ha_mem, ha_lim⟩ :=
    (isCompact_closedBall (0 : 𝕜) ‖x‖).ultrafilter_le_nhds (U.map (fun l ↦ x l))
      (Filter.le_principal_iff.mpr hmem)
  rw [Metric.mem_closedBall, dist_zero_right] at ha_mem
  exact ⟨a, ha_mem, ha_lim⟩

private lemma exists_tendsto_norm_add_atTop [Nonempty Λ] (x y : lp (fun _ : Λ ↦ 𝕜) ∞) :
    ∃ l : ℕ → Λ, Filter.Tendsto (fun n ↦ ‖x (l n) + y (l n)‖) Filter.atTop (𝓝 ‖x + y‖) := by
  have hstep (n : ℕ) : ∃ l : Λ, ‖x + y‖ - 1 / ((n : ℝ) + 1) < ‖(x + y) l‖ := by
    have hlt : ‖x + y‖ - 1 / ((n : ℝ) + 1) < ‖x + y‖ := sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨l, rfl⟩, hl, _⟩ := (lp.isLUB_norm (x + y)).exists_between hlt
    exact ⟨l, hl⟩
  choose l hl using hstep
  have hzero : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Filter.Tendsto (fun n : ℕ ↦ ‖x + y‖ - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 ‖x + y‖) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  exact ⟨l, tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ (hl n).le)
    (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) (l n))⟩

/-- **Lemma 3.1(c) (TEA pairs in `ℓ_∞`)**: for nonempty `Λ`, two vectors `x, y` in
`lp (fun _ : Λ ↦ 𝕜) ∞` form a TEA pair if and only if there exists an ultrafilter `U` on `Λ`
along which `star (x l) * y l` converges to `((‖x‖ * ‖y‖ : ℝ) : 𝕜)`. -/
theorem isTEAPair_top_iff [Nonempty Λ] {x y : lp (fun _ : Λ ↦ 𝕜) ∞} :
    NormedSpace.IsTEAPair x y ↔
      ∃ U : Ultrafilter Λ,
        Filter.Tendsto (fun l ↦ star (x l) * y l) ↑U (𝓝 ((‖x‖ * ‖y‖ : ℝ) : 𝕜)) := by
  rw [NormedSpace.isTEAPair_iff]
  constructor
  · intro h
    obtain ⟨l, hl_lim⟩ := exists_tendsto_norm_add_atTop x y
    let U : Ultrafilter Λ := Ultrafilter.of (Filter.map l Filter.atTop)
    have hU_add : Filter.Tendsto (fun i ↦ ‖x i + y i‖) ↑U (𝓝 (‖x‖ + ‖y‖)) := by
      rw [← h]
      exact le_trans (Filter.map_mono (Ultrafilter.of_le _)) hl_lim
    obtain ⟨a, ha_le, ha_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := x) U
    obtain ⟨b, hb_le, hb_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := y) U
    have hnorm_ab : ‖a + b‖ = ‖x‖ + ‖y‖ :=
      tendsto_nhds_unique ((ha_lim.add hb_lim).norm) hU_add
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have ha_eq : ‖a‖ = ‖x‖ := by linarith
    have hb_eq : ‖b‖ = ‖y‖ := by linarith
    have hadd_eq : ‖a + b‖ = ‖a‖ + ‖b‖ := by linarith
    obtain ⟨r, hr, hst⟩ :=
      RCLike.isNonnegReal_iff.mp (RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp hadd_eq)
    have hr_eq : r = ‖x‖ * ‖y‖ := by
      have hnorm := congrArg norm hst
      rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg hr, ha_eq, hb_eq] at hnorm
      exact hnorm.symm
    exact ⟨U, by rw [← hr_eq, ← hst]; exact ha_lim.star.mul hb_lim⟩
  · rintro ⟨U, hU⟩
    by_cases hx : x = 0; · simp [hx]
    by_cases hy : y = 0; · simp [hy]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨a, ha_le, ha_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := x) U
    obtain ⟨b, hb_le, hb_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := y) U
    have hab : star a * b = ((‖x‖ * ‖y‖ : ℝ) : 𝕜) :=
      tendsto_nhds_unique (ha_lim.star.mul hb_lim) hU
    have hprod : ‖a‖ * ‖b‖ = ‖x‖ * ‖y‖ := by
      have hnorm := congrArg norm hab
      simpa [norm_mul, norm_star, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg hx_pos.le hy_pos.le)] using hnorm
    obtain ⟨ha_eq, hb_eq⟩ :=
      eq_left_of_mul_eq_of_le (norm_nonneg _) hx_pos hy_pos ha_le hb_le hprod
    have hnn : RCLike.IsNonnegReal (star a * b) :=
      RCLike.isNonnegReal_iff.mpr ⟨‖x‖ * ‖y‖, mul_nonneg hx_pos.le hy_pos.le, hab⟩
    have hadd_eq : ‖a + b‖ = ‖a‖ + ‖b‖ :=
      RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn
    have hle_lim : ‖a + b‖ ≤ ‖x + y‖ := by
      refine le_of_tendsto (ha_lim.add hb_lim).norm (Filter.Eventually.of_forall fun l ↦ ?_)
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) l
    have hle_tri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    linarith

/-- **Lemma 3.1(c) (parallel pairs in `ℓ_∞`)**: for nonempty `Λ`, two vectors `x, y` in
`lp (fun _ : Λ ↦ 𝕜) ∞` are norm-parallel if and only if there exists an ultrafilter `U` on `Λ`
along which `‖star (x l) * y l‖` converges to `‖x‖ * ‖y‖`. -/
theorem isNormParallel_top_iff [Nonempty Λ] {x y : lp (fun _ : Λ ↦ 𝕜) ∞} :
    NormedSpace.IsNormParallel 𝕜 x y ↔
      ∃ U : Ultrafilter Λ, Filter.Tendsto (fun l ↦ ‖star (x l) * y l‖) ↑U (𝓝 (‖x‖ * ‖y‖)) := by
  rw [NormedSpace.isNormParallel_iff_exists_isTEAPair]
  constructor
  · rintro ⟨μ, hμ, htea⟩
    obtain ⟨U, hU⟩ := isTEAPair_top_iff.mp htea
    refine ⟨U, ?_⟩
    have hnorm := hU.norm
    rw [norm_smul, hμ, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))] at hnorm
    refine hnorm.congr fun l ↦ ?_
    simp [norm_mul, hμ]
  · rintro ⟨U, hU⟩
    obtain ⟨a, _, ha_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := x) U
    obtain ⟨b, _, hb_lim⟩ := exists_ultrafilter_limit_in_closedBall (x := y) U
    have hnorm_ab : ‖star a * b‖ = ‖x‖ * ‖y‖ :=
      tendsto_nhds_unique (ha_lim.star.mul hb_lim).norm hU
    obtain ⟨μ, hμ, hμz⟩ := RCLike.exists_unimodular_mul_eq_norm (star a * b)
    refine ⟨μ, hμ, isTEAPair_top_iff.mpr ⟨U, ?_⟩⟩
    rw [norm_smul, hμ, one_mul, ← hnorm_ab, ← hμz]
    have hconv : Filter.Tendsto (fun l ↦ μ * (star (x l) * y l)) ↑U (𝓝 (μ * (star a * b))) :=
      tendsto_const_nhds.mul (ha_lim.star.mul hb_lim)
    refine hconv.congr fun l ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end LInftyCharacterizations

/-! ### Stone–Čech Compactification Isometry for `ℓ_∞(Λ)` -/

section StoneCech

/-- Extend `x : lp (fun _ : Λ ↦ 𝕜) ∞` continuously to `StoneCech Λ` via its compact range ball.
-/
noncomputable def stoneCechExtendBall {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] (x : lp (fun _ : Λ ↦ 𝕜) ∞) : C(StoneCech Λ, 𝕜) :=
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (Metric.closedBall (0 : 𝕜) ‖x‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖x‖)
  let f : Λ → Metric.closedBall (0 : 𝕜) ‖x‖ := fun l ↦
    ⟨x l, Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using lp.norm_apply_le_norm ENNReal.top_ne_zero x l)⟩
  ⟨Subtype.val ∘ stoneCechExtend (continuous_of_discreteTopology (f := f)),
    continuous_subtype_val.comp (continuous_stoneCechExtend _)⟩

private lemma stoneCechExtendBall_unit {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] (x : lp (fun _ : Λ ↦ 𝕜) ∞) (l : Λ) :
    stoneCechExtendBall x (stoneCechUnit l) = x l := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (Metric.closedBall (0 : 𝕜) ‖x‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖x‖)
  exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f :=
    fun l ↦ (⟨x l, Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using lp.norm_apply_le_norm ENNReal.top_ne_zero x l)⟩ :
      Metric.closedBall (0 : 𝕜) ‖x‖))) l)

private lemma norm_stoneCechExtendBall_le {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ]
    [DiscreteTopology Λ] (x : lp (fun _ : Λ ↦ 𝕜) ∞) (u : StoneCech Λ) :
    ‖stoneCechExtendBall x u‖ ≤ ‖x‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (Metric.closedBall (0 : 𝕜) ‖x‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖x‖)
  have hmem := (stoneCechExtend (continuous_of_discreteTopology (f := fun l ↦
    (⟨x l, Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using lp.norm_apply_le_norm ENNReal.top_ne_zero x l)⟩ :
      Metric.closedBall (0 : 𝕜) ‖x‖))) u).2
  change ‖(stoneCechExtendBall x u)‖ ≤ ‖x‖
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- The isometric linear isomorphism `lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] C(StoneCech Λ, 𝕜)` identifying
bounded families on a discrete space `Λ` with continuous functions on the Stone–Čech
compactification `StoneCech Λ`. -/
noncomputable def topLinearIsometryEquivContinuousMapStoneCech (𝕜 Λ : Type*) [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] :
    lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] C(StoneCech Λ, 𝕜) where
  toFun := stoneCechExtendBall
  invFun F := ⟨fun l ↦ F (stoneCechUnit l), memℓp_infty ⟨‖F‖, by
    rintro _ ⟨l, rfl⟩
    exact F.norm_coe_le_norm (stoneCechUnit l)⟩⟩
  left_inv x := by ext l; exact stoneCechExtendBall_unit x l
  right_inv F := by
    ext u
    have hfun : (stoneCechExtendBall ⟨fun l ↦ F (stoneCechUnit l), memℓp_infty ⟨‖F‖, by
        rintro _ ⟨l, rfl⟩
        exact F.norm_coe_le_norm (stoneCechUnit l)⟩⟩ : StoneCech Λ → 𝕜) = F :=
      stoneCech_hom_ext (map_continuous _) F.continuous
        (funext fun l ↦ stoneCechExtendBall_unit _ l)
    exact congrFun hfun u
  map_add' x y := by
    ext u
    have hfun : (stoneCechExtendBall (x + y) : StoneCech Λ → 𝕜) =
        ⇑(stoneCechExtendBall x + stoneCechExtendBall y) :=
      stoneCech_hom_ext (map_continuous _) (map_continuous _)
        (funext fun l ↦ by simp [stoneCechExtendBall_unit])
    exact congrFun hfun u
  map_smul' c x := by
    ext u
    have hfun : (stoneCechExtendBall (c • x) : StoneCech Λ → 𝕜) =
        ⇑(c • stoneCechExtendBall x) :=
      stoneCech_hom_ext (map_continuous _) (map_continuous _)
        (funext fun l ↦ by simp [stoneCechExtendBall_unit])
    exact congrFun hfun u
  norm_map' x := by
    refine le_antisymm ?_ (lp.norm_le_of_forall_le (norm_nonneg _) fun l ↦ by
      rw [← stoneCechExtendBall_unit x l]
      exact (stoneCechExtendBall x).norm_coe_le_norm (stoneCechUnit l))
    exact (ContinuousMap.norm_le _ (lp.norm_nonneg' x)).mpr (norm_stoneCechExtendBall_le x)

/-- Evaluating the Stone–Čech extension of `x : lp (fun _ : Λ ↦ 𝕜) ∞` at `stoneCechUnit l`
recovers `x l`. -/
@[simp]
theorem topLinearIsometryEquivContinuousMapStoneCech_apply_unit (𝕜 Λ : Type*) [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] (x : lp (fun _ : Λ ↦ 𝕜) ∞) (l : Λ) :
    topLinearIsometryEquivContinuousMapStoneCech 𝕜 Λ x (stoneCechUnit l) = x l :=
  stoneCechExtendBall_unit x l

/-- Evaluating the inverse Stone–Čech map on `F : C(StoneCech Λ, 𝕜)` at `l : Λ` yields
`F (stoneCechUnit l)`. -/
@[simp]
theorem topLinearIsometryEquivContinuousMapStoneCech_symm_apply (𝕜 Λ : Type*) [RCLike 𝕜]
    [TopologicalSpace Λ] [DiscreteTopology Λ] (F : C(StoneCech Λ, 𝕜)) (l : Λ) :
    (topLinearIsometryEquivContinuousMapStoneCech 𝕜 Λ).symm F l = F (stoneCechUnit l) := rfl

end StoneCech

/-! ### Infinite Matrix Representations and Counterexamples -/

section RepMatrix

/-- The infinite matrix representation `(t_{αβ})` of a `𝕜`-linear endomorphism `T` of
`lp (fun _ : Λ ↦ 𝕜) p`, defined by `t_{αβ} = (T e_β)_α`. -/
def repMatrix {𝕜 Λ : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [DecidableEq Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) (α β : Λ) : 𝕜 :=
  T (lp.single (E := fun _ : Λ ↦ 𝕜) p β 1) α

/-- Definitional equality for `lp.repMatrix`. -/
theorem repMatrix_def {𝕜 Λ : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [DecidableEq Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) :
    repMatrix T = fun α β ↦ T (lp.single (E := fun _ : Λ ↦ 𝕜) p β 1) α := rfl

/-- Entrywise evaluation of `lp.repMatrix`. -/
@[simp, grind =]
theorem repMatrix_apply {𝕜 Λ : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [DecidableEq Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) (α β : Λ) :
    repMatrix T α β = T (lp.single (E := fun _ : Λ ↦ 𝕜) p β 1) α := rfl

section Algebraic

variable {𝕜 Λ : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [DecidableEq Λ]

/-- The zero operator on `lp` has zero representation matrix. -/
theorem repMatrix_zero (α β : Λ) :
    repMatrix (0 : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) α β = 0 := by simp

/-- The identity operator on `lp` has Kronecker-delta representation matrix. -/
theorem repMatrix_id (α β : Λ) :
    repMatrix (LinearMap.id : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) α β =
      if α = β then 1 else 0 := by simp [Pi.single_apply]

/-- Addition of operators on `lp` adds their representation matrices. -/
theorem repMatrix_add (S T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p)
    (α β : Λ) : repMatrix (S + T) α β = repMatrix S α β + repMatrix T α β := by simp

/-- Scalar multiplication of operators on `lp` scales their representation matrices. -/
theorem repMatrix_smul (c : 𝕜) (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p)
    (α β : Λ) : repMatrix (c • T) α β = c * repMatrix T α β := by simp

variable [Fact (1 ≤ p)]

/-- For `1 ≤ p < ∞`, the `α`-coordinate of `T x` for a bounded operator `T` on
`lp (fun _ : Λ ↦ 𝕜) p` is the unconditional sum `∑' β, repMatrix T.toLinearMap α β * x β`. -/
theorem hasSum_repMatrix_mul (hp : p ≠ ∞)
    (T : lp (fun _ : Λ ↦ 𝕜) p →L[𝕜] lp (fun _ : Λ ↦ 𝕜) p) (x : lp (fun _ : Λ ↦ 𝕜) p)
    (α : Λ) :
    HasSum (fun β ↦ repMatrix T.toLinearMap α β * x β) (T x α) := by
  have h1 := ((lp.hasSum_single hp x).map T T.continuous).map (lp.evalCLM 𝕜 (fun _ : Λ ↦ 𝕜) p α)
    (lp.evalCLM 𝕜 (fun _ : Λ ↦ 𝕜) p α).continuous
  have hev (z : lp (fun _ : Λ ↦ 𝕜) p) : lp.evalCLM 𝕜 (fun _ : Λ ↦ 𝕜) p α z = z α := rfl
  refine h1.congr_fun fun β ↦ ?_
  have hsingle : lp.single p β (x β) = x β • lp.single (E := fun _ : Λ ↦ 𝕜) p β 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  dsimp only [Function.comp_def]
  rw [hsingle, hev, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    repMatrix_apply, ContinuousLinearMap.coe_coe]

/-- For `1 ≤ p < ∞`, a bounded linear operator on `lp (fun _ : Λ ↦ 𝕜) p` is uniquely determined
by its representation matrix. -/
theorem eq_of_repMatrix_eq (hp : p ≠ ∞)
    {S T : lp (fun _ : Λ ↦ 𝕜) p →L[𝕜] lp (fun _ : Λ ↦ 𝕜) p}
    (h : ∀ α β, repMatrix S.toLinearMap α β = repMatrix T.toLinearMap α β) : S = T := by
  refine lp.ext_continuousLinearMap hp fun β ↦ ContinuousLinearMap.ext fun c ↦ ?_
  have hsingle : lp.single p β c = c • lp.single (E := fun _ : Λ ↦ 𝕜) p β 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hsingle,
    map_smul]
  congr 1
  ext α
  exact h α β

end Algebraic

end RepMatrix

section LInftyCounterexampleAndWeakStar

/-- Counterexample on `ℓ_∞(ℕ)`: there exists a nonzero bounded linear operator
`T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞` whose representation matrix vanishes
identically. -/
theorem exists_top_clm_ne_zero_repMatrix_eq_zero {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
      T ≠ 0 ∧ ∀ α β, lp.repMatrix T.toLinearMap α β = 0 := by
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map (stoneCechUnit : ℕ → StoneCech ℕ)) (Filter.le_principal_iff.mpr Filter.univ_mem)
  let ev : C(StoneCech ℕ, 𝕜) →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ F u₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun F ↦ by simpa using F.norm_coe_le_norm u₀)
  let Φ : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] C(StoneCech ℕ, 𝕜) :=
    (topLinearIsometryEquivContinuousMapStoneCech 𝕜 ℕ).toLinearIsometry.toContinuousLinearMap
  let g : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] 𝕜 := ev.comp Φ
  let T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    g.smulRight (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ 0 1)
  have hones : g (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) = 1 := by
    have hconst : topLinearIsometryEquivContinuousMapStoneCech 𝕜 ℕ (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) =
        ContinuousMap.const (StoneCech ℕ) (1 : 𝕜) := by
      ext u
      exact congrFun (stoneCech_hom_ext (map_continuous _) continuous_const
        (funext fun n ↦ by simp)) u
    change ev (topLinearIsometryEquivContinuousMapStoneCech 𝕜 ℕ (1 : lp (fun _ : ℕ ↦ 𝕜) ∞)) = 1
    rw [hconst]
    rfl
  refine ⟨T, ?_, fun α β ↦ ?_⟩
  · intro hT0
    have h0 := congrArg (fun S : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ S 1 0) hT0
    have h1 : T 1 0 = 1 := by simp [T, hones]
    rw [h1] at h0
    exact one_ne_zero h0
  · have hgβ : g (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ β 1) = 0 := by
      let F := topLinearIsometryEquivContinuousMapStoneCech 𝕜 ℕ
        (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ β 1)
      have hlim₁ : Filter.Tendsto (fun n : ℕ ↦ F (stoneCechUnit n)) ↑U (𝓝 (F u₀)) :=
        (F.continuous.tendsto u₀).comp hu₀
      have hlim₂ : Filter.Tendsto (fun n : ℕ ↦ F (stoneCechUnit n)) ↑U (𝓝 (0 : 𝕜)) := by
        refine tendsto_const_nhds.congr' (hU_le ?_)
        filter_upwards [Filter.eventually_ge_atTop (β + 1)] with n hn
        simp [F, (Nat.lt_of_lt_of_le (Nat.lt_succ_self β) hn).ne']
      exact tendsto_nhds_unique hlim₁ hlim₂
    simp [lp.repMatrix_apply, T, hgβ]

/-- Canonical identification of `lp (fun _ : Λ ↦ 𝕜) ∞` with the weak* dual of
`lp (fun _ : Λ ↦ 𝕜) 1`, transferring the weak* topology `σ(ℓ_∞(Λ), ℓ_1(Λ))`. -/
noncomputable def inftyToWeakDual (𝕜 Λ : Type*) [RCLike 𝕜] :
    lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] WeakDual 𝕜 (lp (fun _ : Λ ↦ 𝕜) 1) :=
  (lp.dualEquiv 𝕜 Λ ∞ 1 ENNReal.one_ne_top).toLinearEquiv.trans StrongDual.toWeakDual

/-- Evaluation of `lp.inftyToWeakDual 𝕜 Λ x` at `y : lp (fun _ : Λ ↦ 𝕜) 1` is the pairing
`∑' l, x l * y l`. -/
@[simp]
theorem inftyToWeakDual_apply {𝕜 Λ : Type*} [RCLike 𝕜] (x : lp (fun _ : Λ ↦ 𝕜) ∞)
    (y : lp (fun _ : Λ ↦ 𝕜) 1) :
    inftyToWeakDual 𝕜 Λ x y = ∑' l, x l * y l :=
  lp.dualEquiv_apply ENNReal.one_ne_top x y

/-- Finite truncations `∑ β ∈ s, lp.single ∞ β (x β)` converge to `x` in the weak* topology
`σ(ℓ_∞(Λ), ℓ_1(Λ))`. -/
theorem tendsto_inftyToWeakDual_sum_single {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ]
    (x : lp (fun _ : Λ ↦ 𝕜) ∞) :
    Filter.Tendsto
      (fun s : Finset Λ ↦ inftyToWeakDual 𝕜 Λ (∑ β ∈ s, lp.single ∞ β (x β)))
      Filter.atTop (𝓝 (inftyToWeakDual 𝕜 Λ x)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro y
  have hsum : Summable fun β ↦ x β * y β := by
    refine Summable.of_norm_bounded (((lp.memℓp y).summable (by simp)).mul_left ‖x‖) fun β ↦ ?_
    simpa [norm_mul, Real.rpow_one] using mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x β) (norm_nonneg (y β))
  have hpair (s : Finset Λ) :
      topDualPairing 𝕜 (lp (fun _ : Λ ↦ 𝕜) 1)
          (inftyToWeakDual 𝕜 Λ (∑ β ∈ s, lp.single ∞ β (x β))) y =
        ∑ β ∈ s, x β * y β := by
    change inftyToWeakDual 𝕜 Λ (∑ β ∈ s, lp.single ∞ β (x β)) y = ∑ β ∈ s, x β * y β
    rw [inftyToWeakDual_apply]
    have hterm : (fun β ↦ (∑ j ∈ s, lp.single ∞ j (x j)) β * y β) =
        fun β ↦ if β ∈ s then x β * y β else 0 := by
      ext β
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hβ : β ∈ s <;> simp [lp.single_apply, Pi.single_apply, hβ]
    rw [hterm, tsum_eq_sum (s := s) fun β hβ ↦ by simp [hβ]]
    exact Finset.sum_congr rfl fun β hβ ↦ by simp [hβ]
  simp_rw [hpair]
  change Filter.Tendsto (fun s : Finset Λ ↦ ∑ β ∈ s, x β * y β) Filter.atTop
    (𝓝 (inftyToWeakDual 𝕜 Λ x y))
  rw [inftyToWeakDual_apply]
  exact hsum.hasSum

/-- A weak*-to-weak* continuous linear endomorphism of `lp (fun _ : Λ ↦ 𝕜) ∞` is uniquely
determined by its representation matrix. -/
theorem eq_of_repMatrix_eq_of_weakStarContinuous {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ]
    {S T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hS : Continuous (fun w : WeakDual 𝕜 (lp (fun _ : Λ ↦ 𝕜) 1) ↦
      inftyToWeakDual 𝕜 Λ (S ((inftyToWeakDual 𝕜 Λ).symm w))))
    (hT : Continuous (fun w : WeakDual 𝕜 (lp (fun _ : Λ ↦ 𝕜) 1) ↦
      inftyToWeakDual 𝕜 Λ (T ((inftyToWeakDual 𝕜 Λ).symm w))))
    (h : ∀ α β, lp.repMatrix S α β = lp.repMatrix T α β) : S = T := by
  ext x α
  have hsingle (β : Λ) : S (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ β 1) =
      T (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ β 1) := by ext γ; exact h γ β
  have hfin (s : Finset Λ) :
      S (∑ β ∈ s, lp.single ∞ β (x β)) = T (∑ β ∈ s, lp.single ∞ β (x β)) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hs : lp.single ∞ β (x β) = x β • lp.single (E := fun _ : Λ ↦ 𝕜) ∞ β 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, hsingle β]
  have hlimS := (hS.tendsto (inftyToWeakDual 𝕜 Λ x)).comp (tendsto_inftyToWeakDual_sum_single x)
  have hlimT := (hT.tendsto (inftyToWeakDual 𝕜 Λ x)).comp (tendsto_inftyToWeakDual_sum_single x)
  simp only [Function.comp_def, LinearEquiv.symm_apply_apply] at hlimS hlimT
  have hlimST : Filter.Tendsto
      (fun s : Finset Λ ↦ inftyToWeakDual 𝕜 Λ (S (∑ β ∈ s, lp.single ∞ β (x β))))
      Filter.atTop (𝓝 (inftyToWeakDual 𝕜 Λ (T x))) :=
    hlimT.congr fun s ↦ by rw [hfin s]
  have heq_vec : S x = T x :=
    (inftyToWeakDual 𝕜 Λ).injective (tendsto_nhds_unique hlimS hlimST)
  exact congrFun (congrArg (⇑) heq_vec) α

end LInftyCounterexampleAndWeakStar

end lp

namespace ZeroAtInftyContinuousMap

section RepMatrix

variable {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ] [DiscreteTopology Λ] [DecidableEq Λ]

/-- The infinite matrix representation `(t_{αβ})` of a `𝕜`-linear endomorphism `T` of
`C₀(Λ, 𝕜)`, defined by `t_{αβ} = (T (single β 1)) α`. -/
def repMatrix (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) (α β : Λ) : 𝕜 :=
  T (single β 1) α

/-- Definitional equality for `ZeroAtInftyContinuousMap.repMatrix`. -/
theorem repMatrix_def (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) :
    repMatrix T = fun α β ↦ T (single β 1) α := rfl

/-- Entrywise evaluation of `ZeroAtInftyContinuousMap.repMatrix`. -/
@[simp, grind =]
theorem repMatrix_apply (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) (α β : Λ) :
    repMatrix T α β = T (single β 1) α := rfl

/-- The zero operator on `C₀(Λ, 𝕜)` has zero representation matrix. -/
theorem repMatrix_zero (α β : Λ) :
    repMatrix (0 : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) α β = 0 := by simp

/-- The identity operator on `C₀(Λ, 𝕜)` has Kronecker-delta representation matrix. -/
theorem repMatrix_id (α β : Λ) :
    repMatrix (LinearMap.id : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) α β =
      if α = β then 1 else 0 := by simp [Pi.single_apply]

/-- Addition of operators on `C₀(Λ, 𝕜)` adds their representation matrices. -/
theorem repMatrix_add (S T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) (α β : Λ) :
    repMatrix (S + T) α β = repMatrix S α β + repMatrix T α β := by simp

/-- Scalar multiplication of operators on `C₀(Λ, 𝕜)` scales their representation matrices. -/
theorem repMatrix_smul (c : 𝕜) (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) (α β : Λ) :
    repMatrix (c • T) α β = c * repMatrix T α β := by simp

/-- For a bounded linear operator `T` on `C₀(Λ, 𝕜)`, the `α`-coordinate of `T x` is the
unconditional sum `∑' β, repMatrix T.toLinearMap α β * x β`. -/
theorem hasSum_repMatrix_mul (T : C₀(Λ, 𝕜) →L[𝕜] C₀(Λ, 𝕜)) (x : C₀(Λ, 𝕜)) (α : Λ) :
    HasSum (fun β ↦ repMatrix T.toLinearMap α β * x β) (T x α) := by
  have h := ((hasSum_smul_single_one x).mapL T).mapL (evalCLM 𝕜 α)
  rw [evalCLM_apply] at h
  refine h.congr_fun fun β ↦ ?_
  rw [evalCLM_apply, map_smul, _root_.smul_apply, smul_eq_mul, mul_comm,
    repMatrix_apply, ContinuousLinearMap.coe_coe]

/-- A bounded linear operator on `C₀(Λ, 𝕜)` is uniquely determined by its representation matrix. -/
theorem eq_of_repMatrix_eq {S T : C₀(Λ, 𝕜) →L[𝕜] C₀(Λ, 𝕜)}
    (h : ∀ α β, repMatrix S.toLinearMap α β = repMatrix T.toLinearMap α β) : S = T := by
  refine continuousLinearMap_ext_single_one fun β ↦ ?_
  ext α
  exact h α β

end RepMatrix

section C0Counterexample

/-- Counterexample on `c₀(ℕ)`: there exists a nonzero (necessarily unbounded) `𝕜`-linear
endomorphism `T : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜)` whose representation matrix vanishes identically. -/
theorem exists_ne_zero_repMatrix_eq_zero {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜), T ≠ 0 ∧ ∀ α β, repMatrix T α β = 0 := by
  let S : Submodule 𝕜 C₀(ℕ, 𝕜) :=
    Submodule.span 𝕜 (Set.range fun n : ℕ ↦ single n (1 : 𝕜))
  let x₀ : C₀(ℕ, 𝕜) :=
    mkOfDiscrete (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜)) <| by
      rw [Nat.cofinite_eq_atTop]
      have hlim := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, RCLike.ofReal_zero] using hlim
  have hx₀_not_mem : x₀ ∉ S := by
    intro hx₀
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx₀
    obtain ⟨c, hc⟩ := hx₀
    let m : ℕ := (c.support.sup id) + 1
    have hm_not : m ∉ c.support := fun hm ↦ Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)
    have hzero : x₀ m = 0 := by
      have hm_eq := congrArg (fun f : C₀(ℕ, 𝕜) ↦ f m) hc
      rw [← hm_eq, Finsupp.sum, coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hmn : m ≠ n := fun h ↦ hm_not (h ▸ hn)
      simp [single_apply, hmn]
    have hx₀_val : x₀ m = ((1 / ((m : ℝ) + 1) : ℝ) : 𝕜) := by
      change mkOfDiscrete (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : 𝕜)) _ m = _
      rw [coe_mkOfDiscrete]
    rw [hx₀_val] at hzero
    exact RCLike.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity)) hzero
  obtain ⟨f, hf_x₀, hf_ker⟩ := Submodule.exists_le_ker_of_notMem hx₀_not_mem
  refine ⟨f.smulRight (single 0 (1 : 𝕜)), ?_, fun α β ↦ ?_⟩
  · intro hT0
    have h0 := congrArg (fun T : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) ↦ T x₀ 0) hT0
    simp only [LinearMap.smulRight_apply, LinearMap.zero_apply, _root_.smul_apply,
      coe_single, Pi.single_eq_same, smul_eq_mul, mul_one, zero_apply] at h0
    exact hf_x₀ h0
  · have hβ_mem : single β (1 : 𝕜) ∈ S := Submodule.subset_span ⟨β, rfl⟩
    have hzero : f (single β (1 : 𝕜)) = 0 := LinearMap.mem_ker.mp (hf_ker hβ_mem)
    simp [repMatrix_apply, hzero]

end C0Counterexample

end ZeroAtInftyContinuousMap

/-! ### Infinite-Dimensional Monomial and Generalized Permutation Operators -/

namespace lp

section MonomialOperators

variable {𝕜 Λ : Type*} [RCLike 𝕜]

/-- Membership in `lp` is preserved under bounded coordinatewise scaling and coordinate
permutation. -/
theorem memℓp_monomial {p : ℝ≥0∞} (u : Λ → 𝕜ˣ) (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) (x : lp (fun _ : Λ ↦ 𝕜) p) :
    Memℓp (fun j ↦ (u (e.symm j) : 𝕜) * x (e.symm j)) p := by
  obtain ⟨C, hC⟩ := hu_bdd
  let C' : ℝ := max C 0
  have hC0 : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ l, ‖(u l : 𝕜)‖ ≤ C' := fun l ↦ (hC l).trans (le_max_left C 0)
  rcases p.trichotomy with rfl | rfl | hp
  · refine memℓp_zero ((Set.Finite.preimage e.symm.injective.injOn
      (lp.memℓp x).finite_dsupport).subset fun j hj hx0 ↦ hj (by simp [hx0]))
  · refine memℓp_infty ⟨C' * ‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hC' _) (lp.norm_apply_le_norm ENNReal.top_ne_zero x _) (norm_nonneg _) hC0)
  · refine memℓp_gen ?_
    have hsum_perm : Summable fun j ↦ C' ^ p.toReal * ‖x (e.symm j)‖ ^ p.toReal :=
      (Equiv.summable_iff e.symm).mpr (((lp.memℓp x).summable hp).mul_left (C' ^ p.toReal))
    refine hsum_perm.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hC' _) hp.le) (by positivity)

/-- Operator norm bound for a bounded monomial transformation on `lp (fun _ : Λ ↦ 𝕜) p`. -/
theorem norm_monomial_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ) (x : lp (fun _ : Λ ↦ 𝕜) p) :
    ‖(⟨fun j ↦ (u (e.symm j) : 𝕜) * x (e.symm j),
      memℓp_monomial u ⟨C, hC⟩ e x⟩ : lp (fun _ : Λ ↦ 𝕜) p)‖ ≤ C * ‖x‖ := by
  classical
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases p.trichotomy with rfl | rfl | hp_pos
  · exact absurd rfl hp
  · refine lp.norm_le_of_forall_le (mul_nonneg hC0 (norm_nonneg x)) fun j ↦ ?_
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hC _) (lp.norm_apply_le_norm ENNReal.top_ne_zero x _) (norm_nonneg _) hC0)
  · refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hC0 (norm_nonneg x)) fun s ↦ ?_
    rw [Real.mul_rpow hC0 (norm_nonneg x)]
    have hsum_le : ∑ j ∈ s, ‖(u (e.symm j) : 𝕜) * x (e.symm j)‖ ^ p.toReal ≤
        ∑ j ∈ s, C ^ p.toReal * ‖x (e.symm j)‖ ^ p.toReal := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hC _) hp_pos.le) (by positivity)
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (f := fun i ↦ ‖x i‖ ^ p.toReal) fun _ _ _ _ h ↦ e.symm.injective h]
    exact lp.sum_rpow_le_norm_rpow hp_pos x _

/-- A bounded monomial operator on `lp (fun _ : Λ ↦ 𝕜) p`, sending `x` to
`j ↦ (u (e.symm j) : 𝕜) * x (e.symm j)`. -/
noncomputable def monomialCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ) :
    lp (fun _ : Λ ↦ 𝕜) p →L[𝕜] lp (fun _ : Λ ↦ 𝕜) p :=
  let C : ℝ := max hu_bdd.choose 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ l, ‖(u l : 𝕜)‖ ≤ C := fun l ↦ (hu_bdd.choose_spec l).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ (u (e.symm j) : 𝕜) * x (e.symm j), memℓp_monomial u hu_bdd e x⟩
      map_add' := fun x y ↦ by ext j; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext j; exact mul_left_comm _ _ _ }
    C (norm_monomial_le u hC0 hC e)

/-- Coordinate evaluation of `lp.monomialCLM`. -/
@[simp, grind =]
theorem monomialCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ)
    (x : lp (fun _ : Λ ↦ 𝕜) p) (j : Λ) :
    monomialCLM p u hu_bdd e x j = (u (e.symm j) : 𝕜) * x (e.symm j) := rfl

/-- Representation matrix of `lp.monomialCLM`. -/
theorem repMatrix_monomialCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq Λ] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ) (α β : Λ) :
    repMatrix (monomialCLM p u hu_bdd e).toLinearMap α β = if e β = α then (u β : 𝕜) else 0 := by
  rw [repMatrix_apply, ContinuousLinearMap.coe_coe, monomialCLM_apply, lp.single_apply,
    Pi.single_apply]
  by_cases h : e β = α
  · have hsymm : e.symm α = β := by rw [← h, e.symm_apply_apply]
    simp [h, hsymm]
  · have hsymm : e.symm α ≠ β := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
    simp [h, hsymm]

/-- An invertible bounded monomial operator on `lp (fun _ : Λ ↦ 𝕜) p` as a continuous linear
equivalence `lp (fun _ : Λ ↦ 𝕜) p ≃L[𝕜] lp (fun _ : Λ ↦ 𝕜) p`. -/
noncomputable def monomialLinearEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) :
    lp (fun _ : Λ ↦ 𝕜) p ≃L[𝕜] lp (fun _ : Λ ↦ 𝕜) p :=
  let v : Λ → 𝕜ˣ := fun j ↦ (u (e.symm j))⁻¹
  have hv_bdd : ∃ C, ∀ l, ‖(v l : 𝕜)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu_inv_bdd
    refine ⟨C, fun l ↦ ?_⟩
    rw [show (v l : 𝕜) = ((u (e.symm l))⁻¹ : 𝕜) from Units.val_inv_eq_inv_val _]
    exact hC (e.symm l)
  ContinuousLinearEquiv.equivOfInverse
    (monomialCLM p u hu_bdd e)
    (monomialCLM p v hv_bdd e.symm)
    (fun x ↦ by ext i; simp [v])
    (fun y ↦ by ext j; simp [v])

/-- Underlying continuous linear map of `lp.monomialLinearEquiv`. -/
@[simp]
theorem monomialLinearEquiv_toContinuousLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) :
    (monomialLinearEquiv p u hu_bdd hu_inv_bdd e).toContinuousLinearMap =
      monomialCLM p u hu_bdd e := rfl

/-- Coordinate evaluation of `lp.monomialLinearEquiv`. -/
@[simp, grind =]
theorem monomialLinearEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) (x : lp (fun _ : Λ ↦ 𝕜) p) (j : Λ) :
    monomialLinearEquiv p u hu_bdd hu_inv_bdd e x j = (u (e.symm j) : 𝕜) * x (e.symm j) := rfl

/-- Coordinate evaluation of the inverse of `lp.monomialLinearEquiv`. -/
@[simp, grind =]
theorem monomialLinearEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) (y : lp (fun _ : Λ ↦ 𝕜) p) (i : Λ) :
    (monomialLinearEquiv p u hu_bdd hu_inv_bdd e).symm y i = ((u i)⁻¹ : 𝕜) * y (e i) := by
  have hv_bdd : ∃ C, ∀ l, ‖(((u (e.symm l))⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu_inv_bdd
    exact ⟨C, fun l ↦ by rw [Units.val_inv_eq_inv_val]; exact hC (e.symm l)⟩
  change (monomialCLM p (fun j ↦ (u (e.symm j))⁻¹) hv_bdd e.symm y) i = _
  simp [Units.val_inv_eq_inv_val]

/-- Representation matrix of `lp.monomialLinearEquiv`. -/
theorem repMatrix_monomialLinearEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq Λ] (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) (α β : Λ) :
    repMatrix (monomialLinearEquiv p u hu_bdd hu_inv_bdd e :
        lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) α β =
      if e β = α then (u β : 𝕜) else 0 :=
  repMatrix_monomialCLM p u hu_bdd e α β

/-- A generalized permutation operator on `lp (fun _ : Λ ↦ 𝕜) p` attached to unimodular scalars
`μ : Λ → 𝕜` (`‖μ l‖ = 1`) and a permutation `e : Equiv.Perm Λ`. -/
noncomputable def genPermLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Λ → 𝕜)
    (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) :
    lp (fun _ : Λ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) p :=
  let u : Λ → 𝕜ˣ := fun l ↦ Units.mk0 (μ l) (norm_ne_zero_iff.mp (by rw [hμ l]; exact one_ne_zero))
  have hu : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C := ⟨1, fun l ↦ (hμ l).le⟩
  let v : Λ → 𝕜ˣ := fun l ↦
    Units.mk0 (star (μ (e.symm l))) (norm_ne_zero_iff.mp (by rw [norm_star, hμ]; exact one_ne_zero))
  have hv : ∃ C, ∀ l, ‖(v l : 𝕜)‖ ≤ C := ⟨1, fun l ↦ by rw [Units.val_mk0, norm_star, hμ]⟩
  have hmem (x : lp (fun _ : Λ ↦ 𝕜) p) : Memℓp (fun j ↦ μ (e.symm j) * x (e.symm j)) p :=
    memℓp_monomial u hu e x
  have hmem_inv (y : lp (fun _ : Λ ↦ 𝕜) p) : Memℓp (fun i ↦ star (μ i) * y (e i)) p := by
    have h := memℓp_monomial v hv e.symm y
    simpa [v] using h
  { toFun := fun x ↦ ⟨fun j ↦ μ (e.symm j) * x (e.symm j), hmem x⟩
    invFun := fun y ↦ ⟨fun i ↦ star (μ i) * y (e i), hmem_inv y⟩
    left_inv := fun x ↦ by
      ext i; simp only [Equiv.symm_apply_apply, ← mul_assoc]
      rw [star_mul_self_of_norm_eq_one (hμ i), one_mul]
    right_inv := fun y ↦ by
      ext j; simp only [Equiv.apply_symm_apply, ← mul_assoc]
      rw [mul_star_self_of_norm_eq_one (hμ (e.symm j)), one_mul]
    map_add' := fun x y ↦ by ext j; exact mul_add _ _ _
    map_smul' := fun c x ↦ by ext j; exact mul_left_comm _ _ _
    norm_map' := fun x ↦ by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hcoord (j : Λ) : ‖μ (e.symm j) * x (e.symm j)‖ = ‖x (e.symm j)‖ := by
        rw [norm_mul, hμ, one_mul]
      rcases p.trichotomy with rfl | rfl | hp_pos
      · exact absurd rfl hp0
      · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
        exact e.symm.iSup_congr fun j ↦ (hcoord j).symm
      · rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
        congr 1
        exact (tsum_congr fun j ↦ congrArg (· ^ p.toReal) (hcoord j)).trans
          (e.symm.tsum_eq fun i ↦ ‖x i‖ ^ p.toReal) }

/-- Coordinate evaluation of `lp.genPermLinearIsometryEquiv`. -/
@[simp, grind =]
theorem genPermLinearIsometryEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Λ → 𝕜)
    (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) (x : lp (fun _ : Λ ↦ 𝕜) p) (j : Λ) :
    genPermLinearIsometryEquiv p μ hμ e x j = μ (e.symm j) * x (e.symm j) := rfl

/-- Coordinate evaluation of the inverse of `lp.genPermLinearIsometryEquiv`. -/
@[simp, grind =]
theorem genPermLinearIsometryEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Λ → 𝕜)
    (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) (y : lp (fun _ : Λ ↦ 𝕜) p) (i : Λ) :
    (genPermLinearIsometryEquiv p μ hμ e).symm y i = star (μ i) * y (e i) := rfl

/-- Representation matrix of `lp.genPermLinearIsometryEquiv`. -/
theorem repMatrix_genPermLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq Λ]
    (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) (α β : Λ) :
    repMatrix (genPermLinearIsometryEquiv p μ hμ e).toLinearMap α β =
      if e β = α then μ β else 0 := by
  change (genPermLinearIsometryEquiv p μ hμ e (lp.single (E := fun _ : Λ ↦ 𝕜) p β 1)) α = _
  rw [genPermLinearIsometryEquiv_apply, lp.single_apply, Pi.single_apply]
  by_cases h : e β = α
  · have hsymm : e.symm α = β := by rw [← h, e.symm_apply_apply]
    simp [h, hsymm]
  · have hsymm : e.symm α ≠ β := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
    simp [h, hsymm]

/-- The identity generalized permutation operator on `lp (fun _ : Λ ↦ 𝕜) p` is the identity
isometric equivalence. -/
@[simp]
theorem genPermLinearIsometryEquiv_refl (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    genPermLinearIsometryEquiv p (fun _ : Λ ↦ (1 : 𝕜)) (fun _ ↦ norm_one) (Equiv.refl Λ) =
      LinearIsometryEquiv.refl 𝕜 _ := by
  ext x j; simp

/-- Inverting a generalized permutation operator on `lp (fun _ : Λ ↦ 𝕜) p` conjugates and
permutes its multipliers and inverts its permutation. -/
theorem genPermLinearIsometryEquiv_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Λ → 𝕜)
    (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) :
    (genPermLinearIsometryEquiv p μ hμ e).symm =
      genPermLinearIsometryEquiv p (fun l ↦ star (μ (e.symm l)))
        (fun l ↦ by rw [norm_star, hμ]) e.symm := by
  ext y i; simp

/-- Composing generalized permutation operators on `lp (fun _ : Λ ↦ 𝕜) p` multiplies their
scalars and composes their permutations. -/
theorem genPermLinearIsometryEquiv_trans (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ₁ μ₂ : Λ → 𝕜)
    (hμ₁ : ∀ l, ‖μ₁ l‖ = 1) (hμ₂ : ∀ l, ‖μ₂ l‖ = 1) (e₁ e₂ : Equiv.Perm Λ) :
    (genPermLinearIsometryEquiv p μ₁ hμ₁ e₁).trans (genPermLinearIsometryEquiv p μ₂ hμ₂ e₂) =
      genPermLinearIsometryEquiv p (fun l ↦ μ₁ l * μ₂ (e₁ l))
        (fun l ↦ by rw [norm_mul, hμ₁, hμ₂, one_mul]) (e₁.trans e₂) := by
  ext x k; simp [mul_assoc, mul_comm (μ₂ _)]

end MonomialOperators

section MonomialPreservation

variable {𝕜 Λ : Type*} [RCLike 𝕜]

/-- Every bounded monomial operator on `lp (fun _ : Λ ↦ 𝕜) 1` preserves TEA pairs in both
directions. -/
theorem preservesTEAPairsBothWays_monomialCLM_one (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ) :
    NormedSpace.PreservesTEAPairsBothWays (monomialCLM 1 u hu_bdd e).toLinearMap := by
  rw [NormedSpace.preservesTEAPairsBothWays_iff]
  intro x y
  rw [isTEAPair_one_iff, isTEAPair_one_iff]
  have hcoord (j : Λ) :
      RCLike.IsNonnegReal
          (star ((monomialCLM 1 u hu_bdd e) x j) * (monomialCLM 1 u hu_bdd e) y j) ↔
        RCLike.IsNonnegReal (star (x (e.symm j)) * y (e.symm j)) := by
    rw [monomialCLM_apply, monomialCLM_apply]
    have halg : star ((u (e.symm j) : 𝕜) * x (e.symm j)) *
          ((u (e.symm j) : 𝕜) * y (e.symm j)) =
        ((‖(u (e.symm j) : 𝕜)‖ ^ 2 : ℝ) : 𝕜) * (star (x (e.symm j)) * y (e.symm j)) := by
      calc star ((u (e.symm j) : 𝕜) * x (e.symm j)) * ((u (e.symm j) : 𝕜) * y (e.symm j))
          = (star (u (e.symm j) : 𝕜) * (u (e.symm j) : 𝕜)) *
              (star (x (e.symm j)) * y (e.symm j)) := by rw [star_mul]; ring
        _ = ((‖(u (e.symm j) : 𝕜)‖ ^ 2 : ℝ) : 𝕜) * (star (x (e.symm j)) * y (e.symm j)) := by
            rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [halg]
    exact isNonnegReal_ofReal_pos_mul_iff (sq_pos_of_pos (norm_pos_iff.mpr (u (e.symm j)).ne_zero))
  refine ⟨fun h i ↦ ?_, fun h j ↦ (hcoord j).mpr (h (e.symm j))⟩
  simpa using (hcoord (e i)).mp (h (e i))

/-- Every bounded monomial operator on `lp (fun _ : Λ ↦ 𝕜) 1` preserves norm-parallel pairs in
both directions. -/
theorem preservesNormParallelBothWays_monomialCLM_one (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (e : Equiv.Perm Λ) :
    NormedSpace.PreservesNormParallelBothWays (monomialCLM 1 u hu_bdd e).toLinearMap :=
  (preservesTEAPairsBothWays_monomialCLM_one u hu_bdd e).preservesNormParallelBothWays

/-- Every invertible bounded monomial equivalence on `lp (fun _ : Λ ↦ 𝕜) 1` preserves TEA pairs in
both directions. -/
theorem preservesTEAPairsBothWays_monomialLinearEquiv_one (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) :
    NormedSpace.PreservesTEAPairsBothWays
      (monomialLinearEquiv 1 u hu_bdd hu_inv_bdd e :
        lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :=
  preservesTEAPairsBothWays_monomialCLM_one u hu_bdd e

/-- Every invertible bounded monomial equivalence on `lp (fun _ : Λ ↦ 𝕜) 1` preserves
norm-parallel pairs in both directions. -/
theorem preservesNormParallelBothWays_monomialLinearEquiv_one (u : Λ → 𝕜ˣ)
    (hu_bdd : ∃ C, ∀ l, ‖(u l : 𝕜)‖ ≤ C) (hu_inv_bdd : ∃ C, ∀ l, ‖((u l)⁻¹ : 𝕜)‖ ≤ C)
    (e : Equiv.Perm Λ) :
    NormedSpace.PreservesNormParallelBothWays
      (monomialLinearEquiv 1 u hu_bdd hu_inv_bdd e :
        lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :=
  preservesNormParallelBothWays_monomialCLM_one u hu_bdd e

/-- For positive `γ` and invertible bounded monomial equivalences `U, V` on `lp (fun _ : Λ ↦ 𝕜) 1`,
`γ • (U ∘ₗ T ∘ₗ V)` preserves TEA pairs if and only if `T` does. -/
theorem preservesTEAPairs_one_smul_comp_monomial_iff {γ : ℝ} (hγ : 0 < γ)
    {u₁ u₂ : Λ → 𝕜ˣ} {hu₁ : ∃ C, ∀ l, ‖(u₁ l : 𝕜)‖ ≤ C}
    {hu₁_inv : ∃ C, ∀ l, ‖((u₁ l)⁻¹ : 𝕜)‖ ≤ C} {e₁ : Equiv.Perm Λ}
    {hu₂ : ∃ C, ∀ l, ‖(u₂ l : 𝕜)‖ ≤ C}
    {hu₂_inv : ∃ C, ∀ l, ‖((u₂ l)⁻¹ : 𝕜)‖ ≤ C} {e₂ : Equiv.Perm Λ}
    (T : lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :
    NormedSpace.PreservesTEAPairs (((γ : ℝ) : 𝕜) •
        ((monomialLinearEquiv 1 u₁ hu₁ hu₁_inv e₁ :
            lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1).comp
          (T.comp (monomialLinearEquiv 1 u₂ hu₂ hu₂_inv e₂ :
            lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1)))) ↔
      NormedSpace.PreservesTEAPairs T :=
  NormedSpace.preservesTEAPairs_pos_smul_comp_iff hγ
    (preservesTEAPairsBothWays_monomialLinearEquiv_one u₁ hu₁ hu₁_inv e₁)
    (preservesTEAPairsBothWays_monomialLinearEquiv_one u₂ hu₂ hu₂_inv e₂)
    (monomialLinearEquiv 1 u₂ hu₂ hu₂_inv e₂).surjective

/-- For positive `γ` and invertible bounded monomial equivalences `U, V` on `lp (fun _ : Λ ↦ 𝕜) 1`,
`γ • (U ∘ₗ T ∘ₗ V)` preserves norm-parallel pairs if and only if `T` does. -/
theorem preservesNormParallel_one_smul_comp_monomial_iff {γ : ℝ} (hγ : 0 < γ)
    {u₁ u₂ : Λ → 𝕜ˣ} {hu₁ : ∃ C, ∀ l, ‖(u₁ l : 𝕜)‖ ≤ C}
    {hu₁_inv : ∃ C, ∀ l, ‖((u₁ l)⁻¹ : 𝕜)‖ ≤ C} {e₁ : Equiv.Perm Λ}
    {hu₂ : ∃ C, ∀ l, ‖(u₂ l : 𝕜)‖ ≤ C}
    {hu₂_inv : ∃ C, ∀ l, ‖((u₂ l)⁻¹ : 𝕜)‖ ≤ C} {e₂ : Equiv.Perm Λ}
    (T : lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :
    NormedSpace.PreservesNormParallel (((γ : ℝ) : 𝕜) •
        ((monomialLinearEquiv 1 u₁ hu₁ hu₁_inv e₁ :
            lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1).comp
          (T.comp (monomialLinearEquiv 1 u₂ hu₂ hu₂_inv e₂ :
            lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1)))) ↔
      NormedSpace.PreservesNormParallel T :=
  NormedSpace.preservesNormParallel_pos_smul_comp_iff hγ
    (preservesNormParallelBothWays_monomialLinearEquiv_one u₁ hu₁ hu₁_inv e₁)
    (preservesNormParallelBothWays_monomialLinearEquiv_one u₂ hu₂ hu₂_inv e₂)
    (monomialLinearEquiv 1 u₂ hu₂ hu₂_inv e₂).surjective

/-- Every generalized permutation isometry on `lp (fun _ : Λ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) preserves TEA
pairs in both directions. -/
theorem preservesTEAPairsBothWays_genPermLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) :
    NormedSpace.PreservesTEAPairsBothWays (genPermLinearIsometryEquiv p μ hμ e).toLinearMap :=
  NormedSpace.preservesTEAPairsBothWays_of_smul_isometry zero_lt_one fun x ↦ by
    rw [one_mul]
    exact (genPermLinearIsometryEquiv p μ hμ e).norm_map x

/-- Every generalized permutation isometry on `lp (fun _ : Λ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) preserves
norm-parallel pairs in both directions. -/
theorem preservesNormParallelBothWays_genPermLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) :
    NormedSpace.PreservesNormParallelBothWays
      (genPermLinearIsometryEquiv p μ hμ e).toLinearMap :=
  (preservesTEAPairsBothWays_genPermLinearIsometryEquiv p μ hμ e).preservesNormParallelBothWays

/-- For positive `γ` and generalized permutation isometries `U, V` on `lp (fun _ : Λ ↦ 𝕜) p`
(`1 ≤ p ≤ ∞`), `γ • (U ∘ₗ T ∘ₗ V)` preserves TEA pairs if and only if `T` does. -/
theorem preservesTEAPairs_smul_comp_genPerm_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℝ} (hγ : 0 < γ)
    {μ₁ μ₂ : Λ → 𝕜} {hμ₁ : ∀ l, ‖μ₁ l‖ = 1} {hμ₂ : ∀ l, ‖μ₂ l‖ = 1}
    {e₁ e₂ : Equiv.Perm Λ} (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) :
    NormedSpace.PreservesTEAPairs (((γ : ℝ) : 𝕜) •
        ((genPermLinearIsometryEquiv p μ₁ hμ₁ e₁).toLinearMap.comp
          (T.comp (genPermLinearIsometryEquiv p μ₂ hμ₂ e₂).toLinearMap))) ↔
      NormedSpace.PreservesTEAPairs T :=
  NormedSpace.preservesTEAPairs_pos_smul_comp_iff hγ
    (preservesTEAPairsBothWays_genPermLinearIsometryEquiv p μ₁ hμ₁ e₁)
    (preservesTEAPairsBothWays_genPermLinearIsometryEquiv p μ₂ hμ₂ e₂)
    (genPermLinearIsometryEquiv p μ₂ hμ₂ e₂).surjective

/-- For positive `γ` and generalized permutation isometries `U, V` on `lp (fun _ : Λ ↦ 𝕜) p`
(`1 ≤ p ≤ ∞`), `γ • (U ∘ₗ T ∘ₗ V)` preserves norm-parallel pairs if and only if `T` does. -/
theorem preservesNormParallel_smul_comp_genPerm_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℝ} (hγ : 0 < γ)
    {μ₁ μ₂ : Λ → 𝕜} {hμ₁ : ∀ l, ‖μ₁ l‖ = 1} {hμ₂ : ∀ l, ‖μ₂ l‖ = 1}
    {e₁ e₂ : Equiv.Perm Λ} (T : lp (fun _ : Λ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) p) :
    NormedSpace.PreservesNormParallel (((γ : ℝ) : 𝕜) •
        ((genPermLinearIsometryEquiv p μ₁ hμ₁ e₁).toLinearMap.comp
          (T.comp (genPermLinearIsometryEquiv p μ₂ hμ₂ e₂).toLinearMap))) ↔
      NormedSpace.PreservesNormParallel T :=
  NormedSpace.preservesNormParallel_pos_smul_comp_iff hγ
    (preservesNormParallelBothWays_genPermLinearIsometryEquiv p μ₁ hμ₁ e₁)
    (preservesNormParallelBothWays_genPermLinearIsometryEquiv p μ₂ hμ₂ e₂)
    (genPermLinearIsometryEquiv p μ₂ hμ₂ e₂).surjective

end MonomialPreservation

end lp

namespace ZeroAtInftyContinuousMap

section GenPermOperators

variable {𝕜 Λ : Type*} [RCLike 𝕜] [TopologicalSpace Λ] [DiscreteTopology Λ]

/-- Unimodular scaling and coordinate permutation preserve vanishing at infinity on discrete
spaces. -/
theorem tendsto_genPerm_cofinite (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ)
    (x : C₀(Λ, 𝕜)) :
    Filter.Tendsto (fun j ↦ μ (e.symm j) * x (e.symm j)) Filter.cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  have hx := NormedAddGroup.tendsto_nhds_zero.mp
    (x.tendsto_cofinite.comp e.symm.injective.tendsto_cofinite)
  intro ε hε
  refine (hx ε hε).mono fun j hj ↦ ?_
  simpa [norm_mul, hμ] using hj

/-- A generalized permutation operator on `C₀(Λ, 𝕜)` attached to unimodular scalars `μ : Λ → 𝕜`
(`‖μ l‖ = 1`) and a permutation `e : Equiv.Perm Λ`, as a linear isometric equivalence. -/
noncomputable def genPermLinearIsometryEquiv (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1)
    (e : Equiv.Perm Λ) : C₀(Λ, 𝕜) ≃ₗᵢ[𝕜] C₀(Λ, 𝕜) where
  toFun x := mkOfDiscrete (fun j ↦ μ (e.symm j) * x (e.symm j)) (tendsto_genPerm_cofinite μ hμ e x)
  invFun y := mkOfDiscrete (fun i ↦ star (μ i) * y (e i)) (by
    have hstar : ∀ l, ‖star (μ (e.symm l))‖ = 1 := fun l ↦ by rw [norm_star, hμ]
    simpa using tendsto_genPerm_cofinite (fun l ↦ star (μ (e.symm l))) hstar e.symm y)
  left_inv x := by
    ext i; simp only [coe_mkOfDiscrete, Equiv.symm_apply_apply, ← mul_assoc]
    rw [star_mul_self_of_norm_eq_one (hμ i), one_mul]
  right_inv y := by
    ext j; simp only [coe_mkOfDiscrete, Equiv.apply_symm_apply, ← mul_assoc]
    rw [mul_star_self_of_norm_eq_one (hμ (e.symm j)), one_mul]
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp [mul_left_comm]
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · refine (norm_le (norm_nonneg x)).mpr fun j ↦ ?_
      simp [norm_mul, hμ, norm_coe_le_norm]
    · refine (norm_le (norm_nonneg _)).mpr fun i ↦ ?_
      have h := norm_coe_le_norm
        (mkOfDiscrete (fun j ↦ μ (e.symm j) * x (e.symm j)) (tendsto_genPerm_cofinite μ hμ e x))
        (e i)
      simpa [norm_mul, hμ] using h

/-- Coordinate evaluation of `ZeroAtInftyContinuousMap.genPermLinearIsometryEquiv`. -/
@[simp, grind =]
theorem genPermLinearIsometryEquiv_apply (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ)
    (x : C₀(Λ, 𝕜)) (j : Λ) :
    genPermLinearIsometryEquiv μ hμ e x j = μ (e.symm j) * x (e.symm j) := by
  change mkOfDiscrete (fun k ↦ μ (e.symm k) * x (e.symm k))
    (tendsto_genPerm_cofinite μ hμ e x) j = _
  rw [coe_mkOfDiscrete]

/-- Coordinate evaluation of the inverse of
`ZeroAtInftyContinuousMap.genPermLinearIsometryEquiv`. -/
@[simp, grind =]
theorem genPermLinearIsometryEquiv_symm_apply (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1)
    (e : Equiv.Perm Λ) (y : C₀(Λ, 𝕜)) (i : Λ) :
    (genPermLinearIsometryEquiv μ hμ e).symm y i = star (μ i) * y (e i) := by
  change mkOfDiscrete (fun k ↦ star (μ k) * y (e k)) _ i = _
  rw [coe_mkOfDiscrete]

/-- Representation matrix of `ZeroAtInftyContinuousMap.genPermLinearIsometryEquiv`. -/
theorem repMatrix_genPermLinearIsometryEquiv [DecidableEq Λ] (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1)
    (e : Equiv.Perm Λ) (α β : Λ) :
    repMatrix (genPermLinearIsometryEquiv μ hμ e).toLinearMap α β =
      if e β = α then μ β else 0 := by
  change (genPermLinearIsometryEquiv μ hμ e (single β 1)) α = _
  rw [genPermLinearIsometryEquiv_apply, single_apply]
  by_cases h : e β = α
  · have hsymm : e.symm α = β := by rw [← h, e.symm_apply_apply]
    simp [h, hsymm]
  · have hsymm : e.symm α ≠ β := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
    simp [h, hsymm]

/-- The identity generalized permutation operator on `C₀(Λ, 𝕜)` is the identity isometric
equivalence. -/
@[simp]
theorem genPermLinearIsometryEquiv_refl :
    genPermLinearIsometryEquiv (𝕜 := 𝕜) (fun _ : Λ ↦ (1 : 𝕜)) (fun _ ↦ norm_one)
        (Equiv.refl Λ) =
      LinearIsometryEquiv.refl 𝕜 _ := by
  ext x j; simp

/-- Inverting a generalized permutation operator on `C₀(Λ, 𝕜)` conjugates and permutes its
multipliers and inverts its permutation. -/
theorem genPermLinearIsometryEquiv_symm (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1) (e : Equiv.Perm Λ) :
    (genPermLinearIsometryEquiv μ hμ e).symm =
      genPermLinearIsometryEquiv (fun l ↦ star (μ (e.symm l)))
        (fun l ↦ by rw [norm_star, hμ]) e.symm := by
  ext y i; simp

/-- Composing generalized permutation operators on `C₀(Λ, 𝕜)` multiplies their scalars and
composes their permutations. -/
theorem genPermLinearIsometryEquiv_trans (μ₁ μ₂ : Λ → 𝕜)
    (hμ₁ : ∀ l, ‖μ₁ l‖ = 1) (hμ₂ : ∀ l, ‖μ₂ l‖ = 1) (e₁ e₂ : Equiv.Perm Λ) :
    (genPermLinearIsometryEquiv μ₁ hμ₁ e₁).trans (genPermLinearIsometryEquiv μ₂ hμ₂ e₂) =
      genPermLinearIsometryEquiv (fun l ↦ μ₁ l * μ₂ (e₁ l))
        (fun l ↦ by rw [norm_mul, hμ₁, hμ₂, one_mul]) (e₁.trans e₂) := by
  ext x k; simp [mul_assoc, mul_comm (μ₂ _)]

/-- Every generalized permutation isometry on `C₀(Λ, 𝕜)` preserves TEA pairs in both directions. -/
theorem preservesTEAPairsBothWays_genPermLinearIsometryEquiv (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1)
    (e : Equiv.Perm Λ) :
    NormedSpace.PreservesTEAPairsBothWays (genPermLinearIsometryEquiv μ hμ e).toLinearMap :=
  NormedSpace.preservesTEAPairsBothWays_of_smul_isometry zero_lt_one fun x ↦ by
    rw [one_mul]
    exact (genPermLinearIsometryEquiv μ hμ e).norm_map x

/-- Every generalized permutation isometry on `C₀(Λ, 𝕜)` preserves norm-parallel pairs in both
directions. -/
theorem preservesNormParallelBothWays_genPermLinearIsometryEquiv (μ : Λ → 𝕜) (hμ : ∀ l, ‖μ l‖ = 1)
    (e : Equiv.Perm Λ) :
    NormedSpace.PreservesNormParallelBothWays (genPermLinearIsometryEquiv μ hμ e).toLinearMap :=
  (preservesTEAPairsBothWays_genPermLinearIsometryEquiv μ hμ e).preservesNormParallelBothWays

/-- For positive `γ` and generalized permutation isometries `U, V` on `C₀(Λ, 𝕜)`,
`γ • (U ∘ₗ T ∘ₗ V)` preserves TEA pairs if and only if `T` does. -/
theorem preservesTEAPairs_smul_comp_genPerm_iff {γ : ℝ} (hγ : 0 < γ)
    {μ₁ μ₂ : Λ → 𝕜} {hμ₁ : ∀ l, ‖μ₁ l‖ = 1} {hμ₂ : ∀ l, ‖μ₂ l‖ = 1}
    {e₁ e₂ : Equiv.Perm Λ} (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) :
    NormedSpace.PreservesTEAPairs (((γ : ℝ) : 𝕜) •
        ((genPermLinearIsometryEquiv μ₁ hμ₁ e₁).toLinearMap.comp
          (T.comp (genPermLinearIsometryEquiv μ₂ hμ₂ e₂).toLinearMap))) ↔
      NormedSpace.PreservesTEAPairs T :=
  NormedSpace.preservesTEAPairs_pos_smul_comp_iff hγ
    (preservesTEAPairsBothWays_genPermLinearIsometryEquiv μ₁ hμ₁ e₁)
    (preservesTEAPairsBothWays_genPermLinearIsometryEquiv μ₂ hμ₂ e₂)
    (genPermLinearIsometryEquiv μ₂ hμ₂ e₂).surjective

/-- For positive `γ` and generalized permutation isometries `U, V` on `C₀(Λ, 𝕜)`,
`γ • (U ∘ₗ T ∘ₗ V)` preserves norm-parallel pairs if and only if `T` does. -/
theorem preservesNormParallel_smul_comp_genPerm_iff {γ : ℝ} (hγ : 0 < γ)
    {μ₁ μ₂ : Λ → 𝕜} {hμ₁ : ∀ l, ‖μ₁ l‖ = 1} {hμ₂ : ∀ l, ‖μ₂ l‖ = 1}
    {e₁ e₂ : Equiv.Perm Λ} (T : C₀(Λ, 𝕜) →ₗ[𝕜] C₀(Λ, 𝕜)) :
    NormedSpace.PreservesNormParallel (((γ : ℝ) : 𝕜) •
        ((genPermLinearIsometryEquiv μ₁ hμ₁ e₁).toLinearMap.comp
          (T.comp (genPermLinearIsometryEquiv μ₂ hμ₂ e₂).toLinearMap))) ↔
      NormedSpace.PreservesNormParallel T :=
  NormedSpace.preservesNormParallel_pos_smul_comp_iff hγ
    (preservesNormParallelBothWays_genPermLinearIsometryEquiv μ₁ hμ₁ e₁)
    (preservesNormParallelBothWays_genPermLinearIsometryEquiv μ₂ hμ₂ e₂)
    (genPermLinearIsometryEquiv μ₂ hμ₂ e₂).surjective

end GenPermOperators

end ZeroAtInftyContinuousMap

end Papers.arxiv_2407_19276
