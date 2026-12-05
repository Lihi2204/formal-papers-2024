module

/- Source paper attribution (adapted work):
Adapted from Stephen Simons, "Faces of quasidensity", arXiv:2407.00479
(staged source `FacesArx07.tex`, 2025-10-06), https://arxiv.org/abs/2407.00479.
Copyright © 2024–2025 Stephen Simons, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
Modifications: AI-generated Lean 4 formalization adapted from the LaTeX preprint;
nothing in this adaptation implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2407_00479.Potentials
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import PaperLib.Analysis.SequenceSpace.BanachLimit

/-!
# Maximally Monotone Sets of Type (NI), the Tail Operator, and Surjectivity

Maximally monotone subsets of type `(NI)`, the tail-operator counterexamples, properties of the
Gossez extension $M^\sharp$, and nonreflexive and reflexive surjectivity theorems for Stephen
Simons, *Faces of quasidensity* (`arXiv:2407.00479`, Remark 4.3 and Section 9).

## Main declarations

* `opGraph`, `opInv`,
  `opRange`,
  `opAdd`, `gossezMultifun`,
  `linearMapGraph`:
  graphs, inverses, ranges, pointwise Minkowski sums, Gossez extensions of multifunctions, and
  graphs of linear operators into the dual.
* `isMaximalMonotoneSubset_linearMapGraph`: every monotone linear map with
  full
  domain from a real seminormed space into its continuous dual has a maximally monotone graph.
* `tailOpLp`, `tailOpDual`,
  `half_tsum_sq_le_tailOpDual_self`,
  `isMaximalMonotoneSubset_tailOpDual`,
  `exists_iInf_tailOpDual_ge_half`,
  `not_isTypeNI_tailOpDual`:
  the tail operator $T \colon \ell_1 \to \ell_\infty = (\ell_1)^*$ defined by
  $(Tx)_n = \sum_{k \ge n} x_k$, its maximal monotonicity, and the Banach-limit proof that $G(T)$
  is not of type `(NI)`.
* `IsTypeNI.combo_simonsG_add_simonsQ_nonneg`,
  `IsTypeNI.combo_simonsF_add_simonsQ_nonneg`,
  `IsTypeNI.infimalConv_simonsG_simonsQ_eq_zero_of_eq_zero`,
  `IsTypeNI.simonsBiconj_simonsPhi_simonsL_eq_of_simonsF_eq_zero`: convex
  combination and infimal-convolution identities for $G_M$, $F_M$, and $\Phi_M^{**}$ under
  `IsTypeNI`.
* `IsMaximalMonotoneSubset.isMaximalMonotoneSubset_gossezExt`,
  `isTypeNI_of_surjective`,
  `IsMaximalMonotoneSubset.image_simonsL_eq_gossezExt_of_surjective`:
  maximal
  monotonicity of $M^\sharp$ for type `(NI)` sets and type `(NI)` behavior of surjective graphs.
* `tailOpC0`, `tailOpC0InvGraph`,
  `isMaximalMonotoneSubset_tailOpC0InvGraph`,
  `isTypeNI_tailOpC0InvGraph`,
  `gossezExt_tailOpC0InvGraph_eq_image_simonsL`,
  `image_dualIdentEquiv_gossezExt_tailOpC0InvGraph`,
  `isMaximalMonotoneSubset_gossezExt_tailOpC0InvGraph`,
  `not_isTypeNI_gossezExt_tailOpC0InvGraph`: the predual tail operator
  $U \colon \ell_1 \to c_0$ whose inverse graph $U^{-1} \subseteq c_0 \times \ell_1$ is maximally
  monotone of type `(NI)` while $(U^{-1})^\sharp \simeq G(T)$ is maximally monotone but not of
  type `(NI)`.
* `IsMaximalMonotoneSubset.exists_mem_gossezExt_simonsR_eq_zero`,
  `isMaximalMonotoneSubset_gossezMultifun`,
  `exists_mem_gossezMultifun_add_dualitySet`,
  `range_inclusionInDoubleDual_subset_opRange_gossezMultifun_add_dualitySet`,
  `opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ`,
  `IsMaximalMonotoneSubset.isTypeNI_of_reflexive`,
  `IsMaximalMonotoneSubset.gossezExt_eq_image_simonsL_of_reflexive`,
  `rockafellar_surjectivity_of_reflexive`: the fundamental attaining
  property of
  type `(NI)` sets, nonreflexive surjectivity theorems for $S^\sharp + \mathbb{J}$ and
  $(S^\sharp)^{-1} + \mathbb{J}^{-1}$, reflexive invariance, and Rockafellar's surjectivity theorem.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{TAILrem}`: `tailOpLp`, `tailOpDual`.
* `\label{NIsec}`, `\label{DUALMONdef}`: `IsMonotoneSubset` instantiated
  on
  `StrongDual ℝ E`, together with the results below.
* `\label{FOLKLORE}`: `linearMapGraph`,
  `isMaximalMonotoneSubset_linearMapGraph`.
* `\label{TAILNIex}`: `half_tsum_sq_le_tailOpDual_self`,
  `isMaximalMonotoneSubset_tailOpDual`,
  `exists_iInf_tailOpDual_ge_half`,
  `not_isTypeNI_tailOpDual`.
* `\label{GFlem}`, `\eqref{G1}`, `\eqref{F1}`, `\eqref{FG2}`, `\eqref{FG3}`:
  `IsTypeNI.combo_simonsG_add_simonsQ_nonneg`,
  `IsTypeNI.combo_simonsF_add_simonsQ_nonneg`,
  `IsTypeNI.infimalConv_simonsG_simonsQ_eq_zero_of_eq_zero`,
  `IsTypeNI.simonsBiconj_simonsPhi_simonsL_eq_of_simonsF_eq_zero`.
* `\label{AFMAXthm}`:
  `IsMaximalMonotoneSubset.isMaximalMonotoneSubset_gossezExt`.
* `\label{SURlem}`: `isTypeNI_of_surjective`,
  `IsMaximalMonotoneSubset.image_simonsL_eq_gossezExt_of_surjective`.
* `\label{TAILGex}`: `tailOpC0`,
  `tailOpC0InvGraph`,
  `image_dualIdentEquiv_simonsL_tailOpC0InvGraph`,
  `isMaximalMonotoneSubset_tailOpC0InvGraph`,
  `isTypeNI_tailOpC0InvGraph`,
  `gossezExt_tailOpC0InvGraph_eq_image_simonsL`,
  `image_dualIdentEquiv_gossezExt_tailOpC0InvGraph`,
  `isMaximalMonotoneSubset_gossezExt_tailOpC0InvGraph`,
  `not_isTypeNI_gossezExt_tailOpC0InvGraph`.
* `\label{AFRLthm}`:
  `IsMaximalMonotoneSubset.exists_mem_gossezExt_simonsR_eq_zero`.
* `\label{NISURcor}`, `\eqref{NISUR1}`, `\eqref{NISUR2}`: `opGraph`,
  `opInv`, `opRange`,
  `opAdd`,
  `gossezMultifun`,
  `isMaximalMonotoneSubset_gossezMultifun`,
  `exists_mem_gossezMultifun_add_dualitySet`,
  `range_inclusionInDoubleDual_subset_opRange_gossezMultifun_add_dualitySet`,
  `opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ`.
* `\label{NIrefl}`: `IsMaximalMonotoneSubset.isTypeNI_of_reflexive`,
  `IsMaximalMonotoneSubset.gossezExt_eq_image_simonsL_of_reflexive`.
* `\label{ROCKSURcor}`: `rockafellar_surjectivity_of_reflexive`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise ZeroAtInfty
namespace Papers.arxiv_2407_00479

/-! ### Multifunction and linear-map graph primitives -/

section MultifunctionPrimitives

/-- The graph of a set-valued map `S : X → Set Y` inside the $\ell_2$-product `WithLp 2 (X × Y)`. -/
def opGraph {X Y : Type*} (S : X → Set Y) : Set (WithLp 2 (X × Y)) :=
  {b | b.snd ∈ S b.fst}

theorem opGraph_def {X Y : Type*} (S : X → Set Y) :
    opGraph S = {b : WithLp 2 (X × Y) | b.snd ∈ S b.fst} := (rfl)

@[simp, grind =]
theorem mem_opGraph_iff {X Y : Type*} {S : X → Set Y} {b : WithLp 2 (X × Y)} :
    b ∈ opGraph S ↔ b.snd ∈ S b.fst := (Iff.rfl)

@[grind =]
theorem toLp_mem_opGraph_iff {X Y : Type*} {S : X → Set Y} {x : X} {y : Y} :
    WithLp.toLp 2 (x, y) ∈ opGraph S ↔ y ∈ S x := (Iff.rfl)

/-- The inverse multifunction `S⁻¹ : Y → Set X` of `S : X → Set Y`, given by `{x | y ∈ S x}`. -/
def opInv {X Y : Type*} (S : X → Set Y) (y : Y) : Set X :=
  {x | y ∈ S x}

theorem opInv_def {X Y : Type*} (S : X → Set Y) (y : Y) :
    opInv S y = {x | y ∈ S x} := (rfl)

@[simp, grind =]
theorem mem_opInv_iff {X Y : Type*} {S : X → Set Y} {y : Y} {x : X} :
    x ∈ opInv S y ↔ y ∈ S x := (Iff.rfl)

/-- The range `R(S) = ⋃ x, S x` of a multifunction `S : X → Set Y`. -/
def opRange {X Y : Type*} (S : X → Set Y) : Set Y :=
  ⋃ x : X, S x

theorem opRange_def {X Y : Type*} (S : X → Set Y) :
    opRange S = ⋃ x : X, S x := (rfl)

@[simp, grind =]
theorem mem_opRange_iff {X Y : Type*} {S : X → Set Y} {y : Y} :
    y ∈ opRange S ↔ ∃ x : X, y ∈ S x := mem_iUnion

/-- The pointwise Minkowski sum `(S + T)(x) = S(x) + T(x)` of two multifunctions into an additive
target. -/
def opAdd {X Y : Type*} [Add Y] (S T : X → Set Y) (x : X) : Set Y :=
  S x + T x

theorem opAdd_def {X Y : Type*} [Add Y] (S T : X → Set Y) (x : X) :
    opAdd S T x = S x + T x := (rfl)

theorem mem_opAdd_iff {X Y : Type*} [Add Y] {S T : X → Set Y} {x : X} {y : Y} :
    y ∈ opAdd S T x ↔ ∃ a ∈ S x, ∃ b ∈ T x, a + b = y := mem_add

/-- The Gossez extension multifunction $S^\sharp \colon E^* \rightrightarrows E^{**}$ of
`S : E → Set (StrongDual ℝ E)`, characterized by $G(S^\sharp) = G(S)^\sharp$. -/
def gossezMultifun {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → Set (StrongDual ℝ E)) (yStar : StrongDual ℝ E) :
    Set (StrongDual ℝ (StrongDual ℝ E)) :=
  {yBidual | WithLp.toLp 2 (yStar, yBidual) ∈ gossezExt (opGraph S)}

theorem gossezMultifun_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → Set (StrongDual ℝ E)) (yStar : StrongDual ℝ E) :
    gossezMultifun S yStar =
      {yBidual | WithLp.toLp 2 (yStar, yBidual) ∈ gossezExt (opGraph S)} := (rfl)

@[simp, grind =]
theorem mem_gossezMultifun_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Set (StrongDual ℝ E)} {yStar : StrongDual ℝ E}
    {yBidual : StrongDual ℝ (StrongDual ℝ E)} :
    yBidual ∈ gossezMultifun S yStar ↔
      WithLp.toLp 2 (yStar, yBidual) ∈ gossezExt (opGraph S) := (Iff.rfl)

/-- The graph of `gossezMultifun S` coincides with `gossezExt (opGraph S)`. -/
theorem opGraph_gossezMultifun {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → Set (StrongDual ℝ E)) :
    opGraph (gossezMultifun S) = gossezExt (opGraph S) := by
  ext b; rfl

/-- The graph `G(T) ⊆ PrimalDualProd E` of a linear operator `T : E →ₗ[ℝ] StrongDual ℝ E`. -/
def linearMapGraph {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] StrongDual ℝ E) : Set (PrimalDualProd E) :=
  {b | b.snd = T b.fst}

theorem linearMapGraph_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] StrongDual ℝ E) :
    linearMapGraph T = {b : PrimalDualProd E | b.snd = T b.fst} := (rfl)

@[simp, grind =]
theorem mem_linearMapGraph_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →ₗ[ℝ] StrongDual ℝ E} {b : PrimalDualProd E} :
    b ∈ linearMapGraph T ↔ b.snd = T b.fst := (Iff.rfl)

theorem toLp_mem_linearMapGraph_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →ₗ[ℝ] StrongDual ℝ E} {x : E} {xStar : StrongDual ℝ E} :
    WithLp.toLp 2 (x, xStar) ∈ linearMapGraph T ↔ xStar = T x := (Iff.rfl)

/-- Parametric range representation of `linearMapGraph T`. -/
theorem linearMapGraph_eq_range {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] StrongDual ℝ E) :
    linearMapGraph T = Set.range fun x : E ↦ WithLp.toLp 2 (x, T x) := by
  ext b
  simp only [mem_linearMapGraph_iff, mem_range]
  constructor
  · intro hb
    refine ⟨b.fst, (WithLp.ext_iff 2).mpr (Prod.ext rfl hb.symm)⟩
  · rintro ⟨x, rfl⟩
    rfl

end MultifunctionPrimitives

/-! ### Maximal monotonicity of full-domain monotone linear maps -/

section LinearMapGraphMaximality

/-- Every monotone linear map with full domain from a real seminormed space into its continuous
dual has a maximally monotone graph in `PrimalDualProd E`. -/
theorem isMaximalMonotoneSubset_linearMapGraph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →ₗ[ℝ] StrongDual ℝ E} (hT : ∀ x : E, 0 ≤ T x x) :
    IsMaximalMonotoneSubset (linearMapGraph T) := by
  rw [isMaximalMonotoneSubset_iff, isMonotoneSubset_iff]
  refine ⟨fun d hd e he ↦ ?_, fun b hb ↦ ?_⟩
  · rw [mem_linearMapGraph_iff] at hd he
    rw [simonsQ_def, WithLp.sub_fst, WithLp.sub_snd, hd, he, ← map_sub]
    exact hT (d.fst - e.fst)
  · rw [mem_linearMapGraph_iff]
    ext z
    have hquad (t : ℝ) : 0 ≤ t * (T b.fst - b.snd) z + t ^ 2 * T z z := by
      have hm : WithLp.toLp 2 (b.fst + t • z, T (b.fst + t • z)) ∈ linearMapGraph T :=
        toLp_mem_linearMapGraph_iff.mpr rfl
      have hq := hb hm
      rw [simonsQ_def] at hq
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        add_sub_cancel_left, map_add, map_smul, add_apply, smul_apply, sub_apply, smul_eq_mul]
        at hq ⊢
      linarith
    set u : ℝ := (T b.fst - b.snd) z
    set a : ℝ := T z z
    have ha : 0 ≤ a := hT z
    have hapos : 0 < a + 1 := by linarith
    have htest := hquad (-u / (a + 1))
    have hid : (-u / (a + 1)) * u + (-u / (a + 1)) ^ 2 * a = -(u ^ 2 / (a + 1) ^ 2) := by
      field_simp [hapos.ne']
      ring
    rw [hid, neg_nonneg] at htest
    have hsq_nonpos : u ^ 2 ≤ 0 :=
      (div_nonpos_iff.mp htest).elim
        (fun h ↦ absurd h.2 (sq_pos_of_pos hapos).not_ge) (fun h ↦ h.1)
    have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg u))
    dsimp only [u] at hu0
    rw [sub_apply, sub_eq_zero] at hu0
    exact hu0.symm

end LinearMapGraphMaximality

/-! ### The tail operator on `ℓ₁` and its non-type-(NI) example -/

section TailOperator

private lemma summable_tailOp_terms (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    Summable fun k : ℕ ↦ x (n + k) := by
  have hx : Summable (⇑x) := (lp.memℓp x).summable_of_one
  simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr hx

private lemma abs_tsum_tailOp_le (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    ‖∑' k : ℕ, x (n + k)‖ ≤ ‖x‖ := by
  have hx_abs : Summable fun k : ℕ ↦ |x k| := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  have hxn_abs : Summable fun k : ℕ ↦ ‖x (n + k)‖ := by
    simpa only [Real.norm_eq_abs, Nat.add_comm] using (summable_nat_add_iff n).mpr hx_abs
  have hsplit := hx_abs.sum_add_tsum_nat_add n
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have htsum_le : (∑' k : ℕ, ‖x (n + k)‖) ≤ ∑' k : ℕ, |x k| := by
    calc ∑' k : ℕ, ‖x (n + k)‖
        = ∑' k : ℕ, |x (k + n)| := tsum_congr fun k ↦ by rw [Real.norm_eq_abs, Nat.add_comm]
      _ ≤ ∑' k : ℕ, |x k| := by linarith
  have hnorm_x : ‖x‖ = ∑' k : ℕ, |x k| := by
    simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) x
  exact (norm_tsum_le_tsum_norm hxn_abs).trans (htsum_le.trans_eq hnorm_x.symm)

/-- The **tail operator** `T : ℓ₁ →L[ℝ] ℓ∞` defined by `(T x)_n = ∑' k, x (n + k)`. -/
def tailOpLp : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun x :=
        ⟨fun n ↦ ∑' k : ℕ, x (n + k),
          memℓp_infty ⟨‖x‖, Set.forall_mem_range.2 (abs_tsum_tailOp_le x)⟩⟩
      map_add' x y := by
        ext n
        simpa only [lp.coeFn_add, Pi.add_apply] using
          (summable_tailOp_terms x n).tsum_add (summable_tailOp_terms y n)
      map_smul' c x := by
        ext n
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using
          tsum_mul_left (a := c) (f := fun k ↦ x (n + k)) }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) (abs_tsum_tailOp_le x)

theorem tailOpLp_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    ⇑(tailOpLp x) = fun n ↦ ∑' k : ℕ, x (n + k) := (rfl)

@[simp, grind =]
theorem tailOpLp_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    tailOpLp x n = ∑' k : ℕ, x (n + k) := (rfl)

/-- The tail operator `tailOpLp : ℓ₁ →L[ℝ] ℓ∞` has operator norm at most `1`. -/
theorem norm_tailOpLp_le_one : ‖tailOpLp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For every `x ∈ ℓ₁`, `(tailOpLp x)_n → 0` as `n → ∞`. -/
theorem tendsto_tailOpLp_atTop (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Tendsto (fun n ↦ tailOpLp x n) atTop (𝓝 0) :=
  (tendsto_sum_nat_add (⇑x)).congr fun n ↦ tsum_congr fun k ↦ by rw [Nat.add_comm]

/-- The tail operator viewed as a continuous linear map into `(ℓ₁)*` via `lp.dualEquiv`. -/
def tailOpDual : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap ∘L tailOpLp

theorem tailOpDual_def :
    tailOpDual =
      (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap ∘L
        tailOpLp := (rfl)

theorem tailOpDual_apply (x y : lp (fun _ : ℕ ↦ ℝ) 1) :
    tailOpDual x y = ∑' n : ℕ, tailOpLp x n * y n := by
  rw [tailOpDual_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, lp.dualEquiv_apply]

/-- Quadratic positivity estimate `(1 / 2) * (∑' n, x n)^2 ≤ tailOpDual x x` for `x ∈ ℓ₁`. -/
theorem half_tsum_sq_le_tailOpDual_self (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    (1 / 2 : ℝ) * (∑' n : ℕ, x n) ^ 2 ≤ tailOpDual x x := by
  have hx_sum : Summable (⇑x) := (lp.memℓp x).summable_of_one
  have hx_abs : Summable fun n : ℕ ↦ |x n| := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  have hprod_sum : Summable fun n : ℕ ↦ tailOpLp x n * x n := by
    refine Summable.of_norm_bounded (hx_abs.mul_left ‖tailOpLp x‖) fun n ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (x n)]
    exact mul_le_mul_of_nonneg_right
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (tailOpLp x) n) (abs_nonneg _)
  set σ : ℝ := ∑' k : ℕ, x k
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, x k
  have htail_eq (n : ℕ) : tailOpLp x n = σ - S n := by
    have hsplit := hx_sum.sum_add_tsum_nat_add n
    have hcomm : (∑' k : ℕ, x (k + n)) = tailOpLp x n := by
      rw [tailOpLp_apply]
      exact tsum_congr fun k ↦ congrArg (⇑x) (Nat.add_comm k n)
    dsimp only [S, σ] at hsplit ⊢
    linarith
  have hstep (n : ℕ) :
      σ * (S (n + 1) - S n) - (1 / 2 : ℝ) * (S (n + 1) ^ 2 - S n ^ 2) ≤ tailOpLp x n * x n := by
    have hsucc : S (n + 1) = S n + x n := Finset.sum_range_succ (⇑x) n
    rw [htail_eq n, hsucc]
    nlinarith [sq_nonneg (x n)]
  have hpartial (N : ℕ) :
      σ * S N - (1 / 2 : ℝ) * S N ^ 2 ≤ ∑ n ∈ Finset.range N, tailOpLp x n * x n := by
    have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hstep n
    have hS0 : S 0 = 0 := by simp [S]
    have htel1 : ∑ n ∈ Finset.range N, (S (n + 1) - S n) = S N := by
      rw [Finset.sum_range_sub S N, hS0, sub_zero]
    have htel2 : ∑ n ∈ Finset.range N, (S (n + 1) ^ 2 - S n ^ 2) = S N ^ 2 := by
      rw [Finset.sum_range_sub (fun k ↦ S k ^ 2) N, hS0]
      ring
    have hlhs :
        ∑ n ∈ Finset.range N, (σ * (S (n + 1) - S n) - (1 / 2 : ℝ) * (S (n + 1) ^ 2 - S n ^ 2)) =
          σ * S N - (1 / 2 : ℝ) * S N ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel1, htel2]
    exact hlhs ▸ hsum_le
  have hS_tend : Tendsto S atTop (𝓝 σ) := hx_sum.hasSum.tendsto_sum_nat
  have hlhs_tend :
      Tendsto (fun N ↦ σ * S N - (1 / 2 : ℝ) * S N ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * σ ^ 2)) := by
    have hlim : σ * σ - (1 / 2 : ℝ) * σ ^ 2 = (1 / 2 : ℝ) * σ ^ 2 := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.mul hS_tend).sub (tendsto_const_nhds.mul (hS_tend.pow 2))
  have hrhs_tend :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, tailOpLp x n * x n) atTop (𝓝 (tailOpDual x x)) := by
    simpa only [tailOpDual_apply] using hprod_sum.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hpartial

/-- The graph of `tailOpDual` is maximally monotone in `PrimalDualProd (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem isMaximalMonotoneSubset_tailOpDual :
    IsMaximalMonotoneSubset (linearMapGraph tailOpDual.toLinearMap) :=
  isMaximalMonotoneSubset_linearMapGraph fun x ↦
    le_trans (by positivity) (half_tsum_sq_le_tailOpDual_self x)

/-- Using a Banach limit `L`, the type-`(NI)` infimum for `tailOpDual` is bounded below by `1 / 2`
at `(e, L)` where `e = (1, 1, …)`. -/
theorem exists_iInf_tailOpDual_ge_half :
    ∃ (yStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
      (yBidual : StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))),
      ((1 / 2 : ℝ) : EReal) ≤
        ⨅ m ∈ linearMapGraph tailOpDual.toLinearMap,
          (((NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) m.fst - yBidual)
            (m.snd - yStar) : ℝ) : EReal) := by
  obtain ⟨L, hL⟩ := SequenceSpace.exists_isBanachLimit
  set yStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top 1
  set yBidual : StrongDual ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    L.comp (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨yStar, yBidual, le_iInf₂ fun m hm ↦ ?_⟩
  rw [mem_linearMapGraph_iff] at hm
  set x : lp (fun _ : ℕ ↦ ℝ) 1 := m.fst
  have hm_snd : m.snd = tailOpDual x := hm
  rw [hm_snd]
  have hyStar_x : yStar x = ∑' n : ℕ, x n := by
    simp only [yStar, lp.dualEquiv_apply, lp.infty_coeFn_one, Pi.one_apply, one_mul]
  have hyBidual_T : yBidual (tailOpDual x) = 0 := by
    have hsymm :
        (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).symm (tailOpDual x) = tailOpLp x := by
      rw [tailOpDual_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
    simp only [yBidual, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hsymm]
    exact hL.apply_eq_of_tendsto (tendsto_tailOpLp_atTop x)
  have hyBidual_yStar : yBidual yStar = 1 := by
    simp only [yBidual, yStar, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply]
    exact hL.map_one
  have hexpand :
      (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) x - yBidual)
        (tailOpDual x - yStar) =
          tailOpDual x x - (∑' n : ℕ, x n) + 1 := by
    simp only [sub_apply, NormedSpace.dual_def, map_sub]
    rw [hyStar_x, hyBidual_T, hyBidual_yStar]
    ring
  rw [EReal.coe_le_coe_iff, hexpand]
  have hquad := half_tsum_sq_le_tailOpDual_self x
  nlinarith [sq_nonneg ((∑' n : ℕ, x n) - 1)]

/-- The graph of the tail operator `tailOpDual` is not of type `(NI)`. -/
theorem not_isTypeNI_tailOpDual :
    ¬ IsTypeNI (linearMapGraph tailOpDual.toLinearMap) := by
  intro hNI
  obtain ⟨yStar, yBidual, hge⟩ := exists_iInf_tailOpDual_ge_half
  have hle := isTypeNI_iff_expanded.mp hNI yStar yBidual
  have hcontra : ((1 / 2 : ℝ) : EReal) ≤ 0 := hge.trans hle
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hcontra
  linarith

end TailOperator

/-! ### Convex combination and infimal-convolution lemmas for `IsTypeNI` -/

section TypeNILemmas

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex-combination quadratic inequality for `G_M` when `M` is of type `(NI)`:
for `λ, μ > 0` with `λ + μ = 1`, `λ G_M(d*) + μ G_M(e*) + λ μ q̃(e* - d*) ≥ 0`. -/
theorem IsTypeNI.combo_simonsG_add_simonsQ_nonneg {M : Set (PrimalDualProd E)} (hNI : IsTypeNI M)
    (dStar eStar : PrimalDualProd (StrongDual ℝ E)) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hsum : lam + mu = 1) :
    (0 : EReal) ≤ (lam : EReal) * simonsG M dStar + (mu : EReal) * simonsG M eStar +
      ((lam * mu * simonsQ (eStar - dStar) : ℝ) : EReal) := by
  have hd_nn : (0 : EReal) ≤ simonsG M dStar := isTypeNI_iff.mp hNI dStar
  have he_nn : (0 : EReal) ≤ simonsG M eStar := isTypeNI_iff.mp hNI eStar
  have hld_nn : (0 : EReal) ≤ (lam : EReal) * simonsG M dStar :=
    mul_nonneg (EReal.coe_nonneg.mpr hlam.le) hd_nn
  have hme_nn : (0 : EReal) ≤ (mu : EReal) * simonsG M eStar :=
    mul_nonneg (EReal.coe_nonneg.mpr hmu.le) he_nn
  have hld_bot : (lam : EReal) * simonsG M dStar ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hld_nn
  have hme_bot : (mu : EReal) * simonsG M eStar ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hme_nn
  rcases eq_or_ne (simonsG M dStar) ⊤ with hd_top | hd_top
  · rw [hd_top, EReal.coe_mul_top_of_pos hlam, EReal.top_add_of_ne_bot hme_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  rcases eq_or_ne (simonsG M eStar) ⊤ with he_top | he_top
  · rw [he_top, EReal.coe_mul_top_of_pos hmu, EReal.add_top_of_ne_bot hld_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  set gd : ℝ := (simonsG M dStar).toReal
  set ge : ℝ := (simonsG M eStar).toReal
  have hd_bot : simonsG M dStar ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hd_nn
  have he_bot : simonsG M eStar ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot he_nn
  have hgd : simonsG M dStar = (gd : EReal) := (EReal.coe_toReal hd_top hd_bot).symm
  have hge : simonsG M eStar = (ge : EReal) := (EReal.coe_toReal he_top he_bot).symm
  rw [hgd, hge, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have hG_combo :
      simonsG M (lam • dStar + mu • eStar) ≤
        ((lam * gd + mu * ge + lam * mu * simonsQ (eStar - dStar) : ℝ) : EReal) := by
    refine simonsG_le_iff.mpr fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
    have hmd : -simonsQ (simonsL m - dStar) ≤ gd :=
      EReal.coe_le_coe_iff.mp (hgd ▸ le_simonsG_of_mem hm dStar)
    have hme : -simonsQ (simonsL m - eStar) ≤ ge :=
      EReal.coe_le_coe_iff.mp (hge ▸ le_simonsG_of_mem hm eStar)
    have hpar := simonsQ_simonsL_sub_combo hsum m dStar eStar
    rw [← sub_add_eq_sub_sub] at hpar
    nlinarith [hlam.le, hmu.le]
  exact EReal.coe_le_coe_iff.mp
    ((isTypeNI_iff.mp hNI (lam • dStar + mu • eStar)).trans hG_combo)

/-- Convex-combination quadratic inequality for `F_M` when `M` is maximally monotone of type `(NI)`:
for `λ, μ > 0` with `λ + μ = 1`, `λ F_M(d*) + μ F_M(e*) + λ μ q̃(e* - d*) ≥ 0`. -/
theorem IsTypeNI.combo_simonsF_add_simonsQ_nonneg {M : Set (PrimalDualProd E)}
    (hNI : IsTypeNI M) (hM : IsMaximalMonotoneSubset M)
    (dStar eStar : PrimalDualProd (StrongDual ℝ E)) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hsum : lam + mu = 1) :
    (0 : EReal) ≤ (lam : EReal) * simonsF M dStar + (mu : EReal) * simonsF M eStar +
      ((lam * mu * simonsQ (eStar - dStar) : ℝ) : EReal) := by
  refine (hNI.combo_simonsG_add_simonsQ_nonneg dStar eStar hlam hmu hsum).trans ?_
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (hM.simonsG_le_simonsF dStar) (EReal.coe_nonneg.mpr hlam.le)
  · exact mul_le_mul_of_nonneg_left (hM.simonsG_le_simonsF eStar) (EReal.coe_nonneg.mpr hmu.le)

private lemma infimalConv_simonsQ_eq_zero_of_combo_nonneg
    {f : PrimalDualProd (StrongDual ℝ E) → EReal}
    (hf_nn : ∀ bStar, (0 : EReal) ≤ f bStar)
    (hcombo : ∀ (dStar eStar : PrimalDualProd (StrongDual ℝ E)) {lam mu : ℝ},
      0 < lam → 0 < mu → lam + mu = 1 →
      (0 : EReal) ≤ (lam : EReal) * f dStar + (mu : EReal) * f eStar +
        ((lam * mu * simonsQ (eStar - dStar) : ℝ) : EReal))
    {eStar : PrimalDualProd (StrongDual ℝ E)} (he : f eStar = 0) :
    TauCeti.infimalConv f (fun z ↦ (simonsQ z : EReal)) eStar = 0 := by
  refine le_antisymm ?_ (TauCeti.le_infimalConv_iff.mpr fun dStar ↦ ?_)
  · simpa [he, sub_self] using
      TauCeti.infimalConv_le f (fun z ↦ (simonsQ z : EReal)) eStar eStar
  · rcases eq_or_ne (f dStar) ⊤ with hd_top | hd_top
    · rw [hd_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    set fd : ℝ := (f dStar).toReal
    have hfd : f dStar = (fd : EReal) :=
      (EReal.coe_toReal hd_top (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hf_nn dStar))).symm
    rw [hfd, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    let lamSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
    let muSeq : ℕ → ℝ := fun n ↦ 1 - lamSeq n
    have hbound (n : ℕ) : 0 ≤ fd + muSeq n * simonsQ (eStar - dStar) := by
      have hlam_pos : 0 < lamSeq n := by positivity
      have hmu_pos : 0 < muSeq n := by
        have hlt : lamSeq n < 1 := by
          dsimp only [lamSeq]
          rw [div_lt_one (by positivity)]
          linarith
        dsimp only [muSeq]
        linarith
      have hc := hcombo dStar eStar hlam_pos hmu_pos (add_sub_cancel _ _)
      rw [hfd, he, mul_zero, add_zero, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hc
      have hfac : lamSeq n * fd + lamSeq n * muSeq n * simonsQ (eStar - dStar) =
          lamSeq n * (fd + muSeq n * simonsQ (eStar - dStar)) := by ring
      rw [hfac] at hc
      exact (mul_nonneg_iff_of_pos_left hlam_pos).mp hc
    have hlam_tend : Tendsto lamSeq atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa only [lamSeq] using h
    have hmu_tend : Tendsto muSeq atTop (𝓝 1) := by
      simpa only [muSeq, sub_zero] using tendsto_const_nhds.sub hlam_tend
    have hrhs_tend :
        Tendsto (fun n ↦ fd + muSeq n * simonsQ (eStar - dStar)) atTop
          (𝓝 (fd + simonsQ (eStar - dStar))) := by
      simpa only [one_mul] using tendsto_const_nhds.add (hmu_tend.mul tendsto_const_nhds)
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall hbound)

/-- If `M` is of type `(NI)` and `G_M(e*) = 0`, then `(G_M □ q̃)(e*) = 0`. -/
theorem IsTypeNI.infimalConv_simonsG_simonsQ_eq_zero_of_eq_zero {M : Set (PrimalDualProd E)}
    (hNI : IsTypeNI M) {eStar : PrimalDualProd (StrongDual ℝ E)} (he : simonsG M eStar = 0) :
    TauCeti.infimalConv (simonsG M) (fun z ↦ (simonsQ z : EReal)) eStar = 0 :=
  infimalConv_simonsQ_eq_zero_of_combo_nonneg (isTypeNI_iff.mp hNI)
    (fun dStar eStar _ _ hlam hmu hsum ↦
      hNI.combo_simonsG_add_simonsQ_nonneg dStar eStar hlam hmu hsum)
    he

/-- If `M` is maximally monotone of type `(NI)` and `F_M(e*) = 0`, then
`Φ_M**(L̃ e*) = q̃(e*)`. -/
theorem IsTypeNI.simonsBiconj_simonsPhi_simonsL_eq_of_simonsF_eq_zero
    {M : Set (PrimalDualProd E)} (hNI : IsTypeNI M) (hM : IsMaximalMonotoneSubset M)
    {eStar : PrimalDualProd (StrongDual ℝ E)} (he : simonsF M eStar = 0) :
    simonsBiconj (simonsPhi M) (simonsL eStar) = (simonsQ eStar : EReal) := by
  have hinf : TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) eStar = 0 :=
    infimalConv_simonsQ_eq_zero_of_combo_nonneg
      (fun bStar ↦ (isTypeNI_iff.mp hNI bStar).trans (hM.simonsG_le_simonsF bStar))
      (fun dStar eStar _ _ hlam hmu hsum ↦
        hNI.combo_simonsF_add_simonsQ_nonneg hM dStar eStar hlam hmu hsum)
      he
  rw [hM.simonsBiconj_simonsPhi_simonsL eStar, hinf, sub_zero]

end TypeNILemmas

/-! ### Maximality of the Gossez extension and surjectivity criteria -/

section GossezMaximalityAndSurjectivity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `M` is maximally monotone of type `(NI)`, then its Gossez extension `gossezExt M` is a
maximally monotone subset of `PrimalDualProd (StrongDual ℝ E)`. -/
theorem IsMaximalMonotoneSubset.isMaximalMonotoneSubset_gossezExt {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (hNI : IsTypeNI M) :
    IsMaximalMonotoneSubset (gossezExt M) := by
  rw [isMaximalMonotoneSubset_iff, isMonotoneSubset_iff]
  refine ⟨fun dStar hd eStar he ↦ ?_, fun bStar hb ↦ ?_⟩
  · rw [mem_gossezExt_iff_simonsG_nonpos] at hd he
    have hcombo := hNI.combo_simonsG_add_simonsQ_nonneg dStar eStar
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hq_nonneg :
        (0 : EReal) ≤ (((1 / 2 : ℝ) * (1 / 2) * simonsQ (eStar - dStar) : ℝ) : EReal) := by
      have h1 : ((1 / 2 : ℝ) : EReal) * simonsG M dStar ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
      have h2 : ((1 / 2 : ℝ) : EReal) * simonsG M eStar ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) he
      have hsum_le :
          ((1 / 2 : ℝ) : EReal) * simonsG M dStar + ((1 / 2 : ℝ) : EReal) * simonsG M eStar +
            (((1 / 2 : ℝ) * (1 / 2) * simonsQ (eStar - dStar) : ℝ) : EReal) ≤
              (((1 / 2 : ℝ) * (1 / 2) * simonsQ (eStar - dStar) : ℝ) : EReal) :=
        (add_le_add ((add_le_add h1 h2).trans_eq (add_zero 0)) le_rfl).trans_eq (zero_add _)
      exact hcombo.trans hsum_le
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hq_nonneg
    rw [simonsQ_sub_comm]
    linarith
  · refine mem_gossezExt_iff.mpr fun m hm ↦ ?_
    rw [simonsQ_sub_comm]
    exact hb (hM.isMonotoneSubset.image_simonsL_subset_gossezExt (mem_image_of_mem simonsL hm))

/-- If `M` projects surjectively onto `StrongDual ℝ E` (every dual element `x*` occurs as the
second coordinate of some `(x, x*) ∈ M`), then `M` is of type `(NI)`. -/
theorem isTypeNI_of_surjective {M : Set (PrimalDualProd E)}
    (hsurj : ∀ xStar : StrongDual ℝ E, ∃ x : E, WithLp.toLp 2 (x, xStar) ∈ M) :
    IsTypeNI M := by
  rw [isTypeNI_iff]
  intro bStar
  obtain ⟨x, hx⟩ := hsurj bStar.fst
  have hq : simonsQ (simonsL (WithLp.toLp 2 (x, bStar.fst)) - bStar) = 0 := by
    rw [simonsQ_def]
    simp
  have hle := le_simonsG_of_mem hx bStar
  rwa [hq, neg_zero, EReal.coe_zero] at hle

/-- If `M` is maximally monotone, projects surjectively onto `StrongDual ℝ E`, and `L(M)` is
maximally monotone in `PrimalDualProd (StrongDual ℝ E)`, then `L(M) = gossezExt M`. -/
theorem IsMaximalMonotoneSubset.image_simonsL_eq_gossezExt_of_surjective
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hsurj : ∀ xStar : StrongDual ℝ E, ∃ x : E, WithLp.toLp 2 (x, xStar) ∈ M)
    (hL : IsMaximalMonotoneSubset (simonsL '' M)) :
    simonsL '' M = gossezExt M := by
  have hNI : IsTypeNI M := isTypeNI_of_surjective hsurj
  have hGmax := hM.isMaximalMonotoneSubset_gossezExt hNI
  exact (isMaximalMonotoneSubset_iff_maximal.mp hL).2 hGmax.isMonotoneSubset
    hM.isMonotoneSubset.image_simonsL_subset_gossezExt |>.symm

end GossezMaximalityAndSurjectivity

/-! ### The predual tail operator `U : ℓ₁ → c₀` and its Gossez extension -/

section TailOpC0Example

/-- The predual tail operator `U : ℓ₁ →L[ℝ] C₀(ℕ, ℝ)` defined by `(U x)_n = ∑' k, x (n + k)`. -/
def tailOpC0 : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun x :=
        ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ tailOpLp x n)
          (Nat.cofinite_eq_atTop.symm ▸ tendsto_tailOpLp_atTop x)
      map_add' x y := by ext n; simp [map_add]
      map_smul' c x := by ext n; simp [map_smul] }
    1 fun x ↦ by
      rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)]
      intro n
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ tailOpLp x n) _ n‖ ≤ ‖x‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (tailOpLp x) n).trans
        ((tailOpLp.le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg x) norm_tailOpLp_le_one))

theorem tailOpC0_def (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    tailOpC0 x =
      ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ tailOpLp x n)
        (Nat.cofinite_eq_atTop.symm ▸ tendsto_tailOpLp_atTop x) := (rfl)

@[simp, grind =]
theorem tailOpC0_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    tailOpC0 x n = tailOpLp x n := by
  rw [tailOpC0_def, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- The inverse graph `U⁻¹ = {(U x, x) | x ∈ ℓ₁}` in `PrimalDualProd C₀(ℕ, ℝ)`. -/
def tailOpC0InvGraph : Set (PrimalDualProd C₀(ℕ, ℝ)) :=
  {WithLp.toLp 2 (tailOpC0 x, ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ x) |
    x : lp (fun _ : ℕ ↦ ℝ) 1}

theorem tailOpC0InvGraph_def :
    tailOpC0InvGraph =
      {WithLp.toLp 2 (tailOpC0 x, ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ x) |
        x : lp (fun _ : ℕ ↦ ℝ) 1} := (rfl)

@[simp, grind =]
theorem mem_tailOpC0InvGraph_iff {b : PrimalDualProd C₀(ℕ, ℝ)} :
    b ∈ tailOpC0InvGraph ↔
      ∃ x : lp (fun _ : ℕ ↦ ℝ) 1,
        WithLp.toLp 2 (tailOpC0 x, ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ x) = b := (Iff.rfl)

/-- Under the dual identification `(C₀(ℕ, ℝ))* ≃ₗᵢ ℓ₁`, `L(U⁻¹)` is carried onto `G(T)`. -/
theorem image_dualIdentEquiv_simonsL_tailOpC0InvGraph :
    dualIdentEquiv (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ) '' (simonsL '' tailOpC0InvGraph) =
      linearMapGraph tailOpDual.toLinearMap := by
  set e := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  have hpt (x : lp (fun _ : ℕ ↦ ℝ) 1) :
      dualIdentEquiv e (simonsL (WithLp.toLp 2 (tailOpC0 x, e x))) =
        WithLp.toLp 2 (x, tailOpDual x) := by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · change (dualIdentEquiv e (simonsL (WithLp.toLp 2 (tailOpC0 x, e x)))).fst =
        (WithLp.toLp 2 (x, tailOpDual x)).fst
      rw [dualIdentEquiv_fst, simonsL_fst, WithLp.toLp_fst, WithLp.toLp_snd, e.symm_apply_apply]
    · ext y
      change (dualIdentEquiv e (simonsL (WithLp.toLp 2 (tailOpC0 x, e x)))).snd y =
        (WithLp.toLp 2 (x, tailOpDual x)).snd y
      rw [dualIdentEquiv_snd, simonsL_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, NormedSpace.dual_def,
        ZeroAtInftyContinuousMap.dualEquiv_apply, tailOpDual_apply]
      exact tsum_congr fun n ↦ by rw [tailOpC0_apply, mul_comm]
  ext bStar
  simp only [mem_image, mem_tailOpC0InvGraph_iff, mem_linearMapGraph_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    rw [hpt x, WithLp.toLp_snd, WithLp.toLp_fst]
    rfl
  · intro hb
    refine ⟨simonsL (WithLp.toLp 2 (tailOpC0 bStar.fst, e bStar.fst)),
      ⟨WithLp.toLp 2 (tailOpC0 bStar.fst, e bStar.fst), ⟨bStar.fst, rfl⟩, rfl⟩, ?_⟩
    rw [hpt bStar.fst]
    exact (WithLp.ext_iff 2).mpr (Prod.ext rfl hb.symm)

/-- The inverse graph `U⁻¹` in `PrimalDualProd C₀(ℕ, ℝ)` is maximally monotone. -/
theorem isMaximalMonotoneSubset_tailOpC0InvGraph :
    IsMaximalMonotoneSubset tailOpC0InvGraph := by
  set e := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  have hL_max : IsMaximalMonotoneSubset (simonsL '' tailOpC0InvGraph) := by
    rw [← isMaximalMonotoneSubset_image_dualIdentEquiv e,
      image_dualIdentEquiv_simonsL_tailOpC0InvGraph]
    exact isMaximalMonotoneSubset_tailOpDual
  rw [isMaximalMonotoneSubset_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [← isMonotoneSubset_image_simonsL]
    exact hL_max.isMonotoneSubset
  · have hLb : simonsL b ∈ simonsL '' tailOpC0InvGraph := by
      refine hL_max.mem_of_forall_simonsQ_nonneg ?_
      rintro _ ⟨m, hm, rfl⟩
      rw [← map_sub, simonsQ_simonsL]
      exact hb hm
    obtain ⟨m, hm, hm_eq⟩ := hLb
    have hinj : Function.Injective (simonsL (E := C₀(ℕ, ℝ))) := LinearIsometry.injective _
    exact (hinj hm_eq) ▸ hm

/-- The inverse graph `U⁻¹` in `PrimalDualProd C₀(ℕ, ℝ)` is of type `(NI)`. -/
theorem isTypeNI_tailOpC0InvGraph : IsTypeNI tailOpC0InvGraph := by
  refine isTypeNI_of_surjective fun xStar ↦ ?_
  set e := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  refine ⟨tailOpC0 (e.symm xStar), e.symm xStar, ?_⟩
  rw [e.apply_symm_apply xStar]

/-- The Gossez extension `(U⁻¹)♯` coincides with `L(U⁻¹)`. -/
theorem gossezExt_tailOpC0InvGraph_eq_image_simonsL :
    gossezExt tailOpC0InvGraph = simonsL '' tailOpC0InvGraph := by
  set e := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  have hL_max : IsMaximalMonotoneSubset (simonsL '' tailOpC0InvGraph) := by
    rw [← isMaximalMonotoneSubset_image_dualIdentEquiv e,
      image_dualIdentEquiv_simonsL_tailOpC0InvGraph]
    exact isMaximalMonotoneSubset_tailOpDual
  exact (isMaximalMonotoneSubset_tailOpC0InvGraph.image_simonsL_eq_gossezExt_of_surjective
    (fun xStar ↦ ⟨tailOpC0 (e.symm xStar), e.symm xStar, by rw [e.apply_symm_apply]⟩)
    hL_max).symm

/-- Under the dual identification `(C₀(ℕ, ℝ))* ≃ₗᵢ ℓ₁`, `(U⁻¹)♯` maps onto the graph of
`tailOpDual`. -/
theorem image_dualIdentEquiv_gossezExt_tailOpC0InvGraph :
    dualIdentEquiv (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ) '' gossezExt tailOpC0InvGraph =
      linearMapGraph tailOpDual.toLinearMap := by
  rw [gossezExt_tailOpC0InvGraph_eq_image_simonsL, image_dualIdentEquiv_simonsL_tailOpC0InvGraph]

/-- The Gossez extension `(U⁻¹)♯` is maximally monotone. -/
theorem isMaximalMonotoneSubset_gossezExt_tailOpC0InvGraph :
    IsMaximalMonotoneSubset (gossezExt tailOpC0InvGraph) :=
  isMaximalMonotoneSubset_tailOpC0InvGraph.isMaximalMonotoneSubset_gossezExt
    isTypeNI_tailOpC0InvGraph

/-- The Gossez extension `(U⁻¹)♯` is not of type `(NI)`. -/
theorem not_isTypeNI_gossezExt_tailOpC0InvGraph :
    ¬ IsTypeNI (gossezExt tailOpC0InvGraph) := by
  rw [← isTypeNI_image_dualIdentEquiv (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ),
    image_dualIdentEquiv_gossezExt_tailOpC0InvGraph]
  exact not_isTypeNI_tailOpDual

end TailOpC0Example

/-! ### Fundamental attaining property, surjectivity theorems, and reflexive specialization -/

section SurjectivityAndReflexive

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fundamental property of type `(NI)` sets**: if `M` is maximally monotone of type `(NI)`, then
for every `c : PrimalDualProd E` there exists `b* ∈ gossezExt M` with `r̃(L c - b*) = 0`. -/
theorem IsMaximalMonotoneSubset.exists_mem_gossezExt_simonsR_eq_zero {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (hNI : IsTypeNI M) (c : PrimalDualProd E) :
    ∃ bStar ∈ gossezExt M, simonsR (simonsL c - bStar) = 0 := by
  have hF : ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar :=
    fun bStar ↦ (isTypeNI_iff.mp hNI bStar).trans (hM.simonsG_le_simonsF bStar)
  obtain ⟨bStar, hf0, hr0⟩ := hM.exists_simonsF_eq_zero_and_simonsR_eq_zero hF c
  have hbStar_mem : bStar ∈ gossezExt M :=
    mem_gossezExt_iff_simonsG_nonpos.mpr ((hM.simonsG_le_simonsF bStar).trans_eq hf0)
  exact ⟨bStar, hbStar_mem, hr0⟩

/-- If `S : E → Set (StrongDual ℝ E)` has a maximally monotone graph of type `(NI)`, then its
Gossez extension multifunction `gossezMultifun S` has a maximally monotone graph. -/
theorem isMaximalMonotoneSubset_gossezMultifun {S : E → Set (StrongDual ℝ E)}
    (hS : IsMaximalMonotoneSubset (opGraph S)) (hNI : IsTypeNI (opGraph S)) :
    IsMaximalMonotoneSubset (opGraph (gossezMultifun S)) := by
  rw [opGraph_gossezMultifun]
  exact hS.isMaximalMonotoneSubset_gossezExt hNI

/-- Nonreflexive surjectivity decompositions for a maximally monotone multifunction `S` of type
`(NI)`: for every `(x, x*) ∈ E × E*`, there exist `(y*, y**) ∈ E* × E**` such that
`x̂ ∈ S♯(y*) + J(y* - x*)` and `x* ∈ (S♯)⁻¹(y**) + J⁻¹(y** - x̂)`. -/
theorem exists_mem_gossezMultifun_add_dualitySet {S : E → Set (StrongDual ℝ E)}
    (hS : IsMaximalMonotoneSubset (opGraph S)) (hNI : IsTypeNI (opGraph S))
    (x : E) (xStar : StrongDual ℝ E) :
    ∃ (yStar : StrongDual ℝ E) (yBidual : StrongDual ℝ (StrongDual ℝ E)),
      NormedSpace.inclusionInDoubleDual ℝ E x ∈
        gossezMultifun S yStar + TauCeti.dualitySet ℝ (yStar - xStar) ∧
      xStar ∈
        opInv (gossezMultifun S) yBidual +
          opInv (TauCeti.dualitySet ℝ) (yBidual - NormedSpace.inclusionInDoubleDual ℝ E x) := by
  obtain ⟨bStar, hbStar, hr0⟩ :=
    hS.exists_mem_gossezExt_simonsR_eq_zero hNI (WithLp.toLp 2 (x, xStar))
  set yStar : StrongDual ℝ E := bStar.fst
  set yBidual : StrongDual ℝ (StrongDual ℝ E) := bStar.snd
  have hy_mem : yBidual ∈ gossezMultifun S yStar := by
    rw [mem_gossezMultifun_iff]
    exact hbStar
  have hdiff1 :
      simonsL (WithLp.toLp 2 (x, xStar)) - bStar =
        WithLp.toLp 2 (-(yStar - xStar), NormedSpace.inclusionInDoubleDual ℝ E x - yBidual) := by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · simp [yStar, neg_sub]
    · simp [yBidual]
  have hJ1 :
      NormedSpace.inclusionInDoubleDual ℝ E x - yBidual ∈ TauCeti.dualitySet ℝ (yStar - xStar) := by
    rw [hdiff1, simonsR_neg_fst_eq_zero_iff] at hr0
    exact hr0
  have hdiff2 :
      simonsL (WithLp.toLp 2 (x, xStar)) - bStar =
        WithLp.toLp 2 (xStar - yStar, -(yBidual - NormedSpace.inclusionInDoubleDual ℝ E x)) := by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · simp [yStar]
    · simp [yBidual]
  have hJ2 :
      xStar - yStar ∈
        opInv (TauCeti.dualitySet ℝ) (yBidual - NormedSpace.inclusionInDoubleDual ℝ E x) := by
    rw [hdiff2, simonsR_neg_snd_eq_zero_iff] at hr0
    exact hr0
  refine ⟨yStar, yBidual, ?_, ?_⟩
  · refine Set.mem_add.mpr ⟨yBidual, hy_mem,
      NormedSpace.inclusionInDoubleDual ℝ E x - yBidual, hJ1, ?_⟩
    abel
  · refine Set.mem_add.mpr ⟨yStar, hy_mem, xStar - yStar, hJ2, ?_⟩
    abel

/-- Range inclusion `range(inclusionInDoubleDual) ⊆ opRange (gossezMultifun S + J)` for a
maximally monotone multifunction `S` of type `(NI)`. -/
theorem range_inclusionInDoubleDual_subset_opRange_gossezMultifun_add_dualitySet
    {S : E → Set (StrongDual ℝ E)} (hS : IsMaximalMonotoneSubset (opGraph S))
    (hNI : IsTypeNI (opGraph S)) :
    Set.range (NormedSpace.inclusionInDoubleDual ℝ E) ⊆
      opRange (opAdd (gossezMultifun S) (TauCeti.dualitySet ℝ)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨yStar, _, hy, _⟩ := exists_mem_gossezMultifun_add_dualitySet hS hNI x 0
  rw [sub_zero] at hy
  exact mem_opRange_iff.mpr ⟨yStar, hy⟩

/-- Full surjectivity `opRange ((gossezMultifun S)⁻¹ + J⁻¹) = Set.univ` for a maximally monotone
multifunction `S` of type `(NI)`. -/
theorem opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ
    {S : E → Set (StrongDual ℝ E)} (hS : IsMaximalMonotoneSubset (opGraph S))
    (hNI : IsTypeNI (opGraph S)) :
    opRange (opAdd (opInv (gossezMultifun S)) (opInv (TauCeti.dualitySet ℝ))) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun xStar ↦ ?_
  obtain ⟨_, yBidual, _, hxStar⟩ := exists_mem_gossezMultifun_add_dualitySet hS hNI 0 xStar
  rw [map_zero] at hxStar
  simp only [sub_zero] at hxStar
  exact mem_opRange_iff.mpr ⟨yBidual, hxStar⟩

/-- When `NormedSpace.inclusionInDoubleDual ℝ E` is surjective, every maximally monotone subset
`M ⊆ PrimalDualProd E` is of type `(NI)`. -/
theorem IsMaximalMonotoneSubset.isTypeNI_of_reflexive {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M)
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    IsTypeNI M := by
  rw [isTypeNI_iff]
  intro bStar
  obtain ⟨b, rfl⟩ := surjective_simonsL_of_surjective_inclusionInDoubleDual hRefl bStar
  rw [simonsG_simonsL]
  exact hM.simonsP_nonneg b

/-- When `NormedSpace.inclusionInDoubleDual ℝ E` is surjective, the Gossez extension of any
maximally monotone subset `M` equals `L(M)`. -/
theorem IsMaximalMonotoneSubset.gossezExt_eq_image_simonsL_of_reflexive
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    gossezExt M = simonsL '' M := by
  refine Subset.antisymm (fun bStar hbStar ↦ ?_) hM.isMonotoneSubset.image_simonsL_subset_gossezExt
  obtain ⟨b, rfl⟩ := surjective_simonsL_of_surjective_inclusionInDoubleDual hRefl bStar
  exact mem_image_of_mem simonsL (hM.simonsL_mem_gossezExt_iff.mp hbStar)

/-- **Rockafellar's surjectivity theorem**: if `NormedSpace.inclusionInDoubleDual ℝ E` is
surjective and `S : E → Set (StrongDual ℝ E)` has a maximally monotone graph, then `S + J` is
surjective onto `StrongDual ℝ E`. -/
theorem rockafellar_surjectivity_of_reflexive {S : E → Set (StrongDual ℝ E)}
    (hS : IsMaximalMonotoneSubset (opGraph S))
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    opRange (opAdd S (TauCeti.dualitySet ℝ)) = Set.univ := by
  have hNI : IsTypeNI (opGraph S) := hS.isTypeNI_of_reflexive hRefl
  refine eq_univ_iff_forall.mpr fun xStar ↦ ?_
  have hmem :
      xStar ∈ opRange (opAdd (opInv (gossezMultifun S)) (opInv (TauCeti.dualitySet ℝ))) := by
    rw [opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ hS hNI]
    trivial
  obtain ⟨yBidual, zStar, hzStar, wStar, hwStar, hsum⟩ :=
    (mem_opRange_iff.mp hmem).imp fun _ h ↦ h
  rcases hRefl yBidual with ⟨x, rfl⟩
  have hz_S : zStar ∈ S x := by
    rw [mem_opInv_iff, mem_gossezMultifun_iff] at hzStar
    have hL_eq :
        WithLp.toLp 2 (zStar, NormedSpace.inclusionInDoubleDual ℝ E x) =
          simonsL (WithLp.toLp 2 (x, zStar)) := by
      refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp
    have hL : simonsL (WithLp.toLp 2 (x, zStar)) ∈ gossezExt (opGraph S) := hL_eq ▸ hzStar
    rwa [hS.simonsL_mem_gossezExt_iff, toLp_mem_opGraph_iff] at hL
  have hw_J : wStar ∈ TauCeti.dualitySet ℝ x := by
    rw [mem_opInv_iff, ← simonsR_neg_fst_eq_zero_iff] at hwStar
    have hL_eq :
        WithLp.toLp 2 (-wStar, NormedSpace.inclusionInDoubleDual ℝ E x) =
          simonsL (WithLp.toLp 2 (x, -wStar)) := by
      refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp
    rw [hL_eq, simonsR_simonsL, simonsR_neg_snd_eq_zero_iff] at hwStar
    exact hwStar
  refine mem_opRange_iff.mpr ⟨x, Set.mem_add.mpr ⟨zStar, hz_S, wStar, hw_J, hsum⟩⟩

end SurjectivityAndReflexive

end Papers.arxiv_2407_00479
end
end
