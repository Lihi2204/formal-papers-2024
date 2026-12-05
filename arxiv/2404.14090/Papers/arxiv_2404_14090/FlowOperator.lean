module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.BufferedNetwork
public import Papers.arxiv_2404_14090.IntervalSobolevCalculus
public import Papers.arxiv_2404_14090.PositiveCompactPerturbation

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Buffered Network Flow Operator, Matrix Boundary Conditions, Dispersivity, and Conservation

This module formalizes the unbounded differential transport operator `A` (`flowGenerator`), its
unperturbed diagonal-transport part `C` (`unperturbedGenerator`), and the buffer-inflow
perturbation `A - C` (`bufferInflowPerturbation`) on the canonical abstract `L`-space
`StateSpace net` under standard Lean axioms:

1. **Unique Sobolev edge lift, boundary conditions, and domain (`flowDomain`)**: injectivity of
   `TauCeti.W1p.value : UnitIntervalW11 → UnitIntervalL1` determines a canonical edge profile
   `edgeW11 net f : net.Edge → UnitIntervalW11` for each `f : flowDomain net`. We prove equivalence
   between `ℓ¹`-summability of `‖u e‖_{W^{1,1}}` and `ℓ¹`-summability of `‖(c_e u_e)'‖_{L¹}`,
   together with automatic `ℓ¹(B)`-summability of `(k_v b_v)_{v ∈ B}` from the buffer boundary
   condition for arbitrary (possibly unbounded) positive release rates `k_v`, the buffer outflow
   identity, and Kirchhoff's conservation law at unbuffered vertices.
2. **Matrix characterization of the domain**: equivalence between the vertexwise buffer/unbuffered
   boundary conditions and the `ℓ¹(E)` operator identity
   `(c_e(1) u_e(1))_{e ∈ E} = 𝔹_{NB} (c_e(0) u_e(0))_{e ∈ E} + 𝔹_B (k_v b_v)_{v ∈ B}`, as well as
   the unbuffered all-vertex Kirchhoff identity
   `(c_e(1) u_e(1))_{e ∈ E} = 𝔹 (c_e(0) u_e(0))_{e ∈ E}`.
3. **Transport operators (`flowGenerator`, `unperturbedGenerator`, `bufferInflowPerturbation`)**:
   partial linear operators on `StateSpace net` with common domain `flowDomain net` satisfying
   `flowGenerator net = unperturbedGenerator net + bufferInflowPerturbation net`.
4. **Dispersivity and mass conservation**: construction of the explicit positive-indicator duality
   functional `signFunctional net f ∈ posDualitySet f`, sharp boundary-dissipation estimate for
   `unperturbedGenerator net`, dispersivity of both `unperturbedGenerator net` and
   `flowGenerator net`, explicit integral-sum formula for `NormedSpace.alNormFunctional` on
   `StateSpace net`, and `NormedSpace.alNormFunctional (flowGenerator net f) = 0` on
   `flowDomain net`.

## Main declarations

* `Papers.«arxiv-2404.14090».unitIntervalW11_value_injective`,
  `Papers.«arxiv-2404.14090».nonneg_w11Rep_of_value_nonneg`
* `Papers.«arxiv-2404.14090».SatisfiesBufferBC`, `Papers.«arxiv-2404.14090».SatisfiesUnbufBC`,
  `Papers.«arxiv-2404.14090».summable_rate_mul_of_satisfiesBufferBC`,
  `Papers.«arxiv-2404.14090».flowDomain`
* `Papers.«arxiv-2404.14090».edgeW11`, `Papers.«arxiv-2404.14090».headFlux`,
  `Papers.«arxiv-2404.14090».tailFlux`, `Papers.«arxiv-2404.14090».rateBuf`,
  `Papers.«arxiv-2404.14090».tsum_outgoing_buffer_eq_rate_mul`,
  `Papers.«arxiv-2404.14090».kirchhoff_law_unbuf`
* `Papers.«arxiv-2404.14090».mem_flowDomain_iff_exists_rateBuf`,
  `Papers.«arxiv-2404.14090».mem_flowDomain_iff_matrix`,
  `Papers.«arxiv-2404.14090».tailFlux_eq`,
  `Papers.«arxiv-2404.14090».forall_kirchhoff_iff_adjOp`
* `Papers.«arxiv-2404.14090».flowGenerator`, `Papers.«arxiv-2404.14090».unperturbedGenerator`,
  `Papers.«arxiv-2404.14090».bufferInflowPerturbation`,
  `Papers.«arxiv-2404.14090».flowGenerator_eq_add`
* `Papers.«arxiv-2404.14090».signFunctional`,
  `Papers.«arxiv-2404.14090».signFunctional_mem_posDualitySet`,
  `Papers.«arxiv-2404.14090».signFunctional_unperturbedGenerator_le`,
  `Papers.«arxiv-2404.14090».isDispersive_unperturbedGenerator`,
  `Papers.«arxiv-2404.14090».isDispersive_flowGenerator`
* `Papers.«arxiv-2404.14090».alNormFunctional_stateSpace_apply`,
  `Papers.«arxiv-2404.14090».alNormFunctional_flowGenerator_eq_zero`

## Source correspondence

* Section 2 (`network_flow.tex`, lines 305--313) and Section 4 (`network_flow.tex`, lines 479--498):
  `\eqref{equation:boundary-conditions-buffer}`, `\eqref{equation:boundary-conditions-no-buffer}`,
  buffer outflow identity, generalized Kirchhoff law, `flowDomain`, `flowGenerator` (`A`).
* Lemma 4.1 (`\label{lemma:characterization-domain-of-A}`,
  `\eqref{equation:boundary-conditions-matrix-form}`, lines 502--525):
  `mem_flowDomain_iff_exists_rateBuf`, `mem_flowDomain_iff_matrix`, `tailFlux_eq`.
* Remark 4.2 (`\label{remark:characterization-domain-of-A-without-buffers}`, lines 527--534):
  `forall_kirchhoff_iff_adjOp`.
* Operator splitting (`\eqref{equation:definition-perturbation}`, lines 536--544):
  `unperturbedGenerator` (`C`), `bufferInflowPerturbation` (`A - C`), `flowGenerator_eq_add`.
* Lemma 4.3 (`\label{lemma:C-is-dispersive}`, lines 548--573): `signFunctional`,
  `signFunctional_mem_posDualitySet`, `signFunctional_unperturbedGenerator_le`,
  `isDispersive_unperturbedGenerator`, `isDispersive_flowGenerator`.
* Lemma 4.7 (`\label{lemma:functional-1-in-kernel-of-A}`, lines 662--678):
  `alNormFunctional_stateSpace_apply`, `alNormFunctional_flowGenerator_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_14090

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Injectivity of `W^{1,1}` Value Embedding and `ℓ¹` Sequence Sum Helpers -/

/-- The canonical `L¹((0, 1))` value map `TauCeti.W1p.value : UnitIntervalW11 → UnitIntervalL1` is
injective: a `W^{1,1}((0, 1))` function is uniquely determined by its `L¹` equivalence class. -/
theorem unitIntervalW11_value_injective :
    Function.Injective (TauCeti.W1p.value : UnitIntervalW11 → UnitIntervalL1) := by
  intro u v huv
  apply w11Rep_injective
  exact (w11Rep_eq_iff u (w11Rep v)).2 (huv ▸ value_ae_eq_w11Rep v)

/-- If `u ∈ W^{1,1}((0, 1))` has nonnegative `L¹` value (`0 ≤ TauCeti.W1p.value u`), then its
continuous representative `w11Rep u` is pointwise nonnegative on `[0, 1]`. -/
theorem nonneg_w11Rep_of_value_nonneg {u : UnitIntervalW11} (hu : 0 ≤ TauCeti.W1p.value u)
    (x : Icc (0 : ℝ) 1) : 0 ≤ w11Rep u x := by
  have heq : TauCeti.W1p.posPart ENNReal.one_ne_top u = u := by
    apply unitIntervalW11_value_injective
    rw [TauCeti.W1p.value_posPart]
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value u),
      (Lp.coeFn_nonneg (TauCeti.W1p.value u)).2 hu] with y hpos hy
    rw [hpos]
    exact max_eq_left hy
  rw [← heq, w11Rep_posPart_apply]
  exact le_max_right _ _

private lemma lp_zero_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (i : ι) : (0 : lp E p) i = 0 := rfl

private lemma lp_neg_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x : lp E p) (i : ι) : (-x) i = -(x i) := rfl

private lemma lp_add_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x + y) i = x i + y i := rfl

private lemma lp_sub_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x - y) i = x i - y i := rfl

private lemma lp_smul_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} (c : ℝ) (x : lp E p) (i : ι) :
    (c • x) i = c • (x i) := rfl

private lemma lp_real_posPart_apply {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) (i : ι) :
    (x⁺) i = max (x i) 0 := rfl

private lemma summable_norm_lp_one_elem {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    Summable (fun i : ι ↦ ‖x i‖) := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable

private lemma norm_lp_one_elem_eq_tsum {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    ‖x‖ = ∑' i : ι, ‖x i‖ := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).tsum_eq.symm

private lemma summable_real_lp_one {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable (fun i : ι ↦ x i) :=
  (summable_norm_lp_one_elem x).of_norm

private lemma tsum_real_lp_one_eq_norm_of_nonneg {ι : Type*} {x : lp (fun _ : ι ↦ ℝ) 1}
    (hx : 0 ≤ x) : (∑' i : ι, x i) = ‖x‖ := by
  rw [norm_lp_one_elem_eq_tsum]
  exact tsum_congr fun i ↦ (Real.norm_of_nonneg (hx i)).symm

private lemma tsum_real_lp_one_sub {ι : Type*} (x y : lp (fun _ : ι ↦ ℝ) 1) :
    (∑' i : ι, (x - y) i) = (∑' i : ι, x i) - ∑' i : ι, y i :=
  (summable_real_lp_one x).tsum_sub (summable_real_lp_one y)

private lemma tsum_real_lp_one_add {ι : Type*} (x y : lp (fun _ : ι ↦ ℝ) 1) :
    (∑' i : ι, (x + y) i) = (∑' i : ι, x i) + ∑' i : ι, y i :=
  (summable_real_lp_one x).tsum_add (summable_real_lp_one y)

private lemma tsum_real_lp_one_neg {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    (∑' i : ι, (-x) i) = -∑' i : ι, x i := by
  simpa using (summable_real_lp_one x).hasSum.neg.tsum_eq

/-- A positive bounded operator `T : ℓ¹(β) →L[ℝ] ℓ¹(α)` that preserves norms on the nonnegative
cone preserves coordinate sums on all of `ℓ¹(β)`. -/
private lemma tsum_apply_eq_tsum_of_norm_eq_on_nonneg {α β : Type*}
    (T : lp (fun _ : β ↦ ℝ) 1 →L[ℝ] lp (fun _ : α ↦ ℝ) 1)
    (hpos : ∀ {x : lp (fun _ : β ↦ ℝ) 1}, 0 ≤ x → 0 ≤ T x)
    (hnorm : ∀ {x : lp (fun _ : β ↦ ℝ) 1}, 0 ≤ x → ‖T x‖ = ‖x‖)
    (x : lp (fun _ : β ↦ ℝ) 1) :
    (∑' i : α, T x i) = ∑' j : β, x j := by
  have hcone : ∀ {u : lp (fun _ : β ↦ ℝ) 1}, 0 ≤ u → (∑' i : α, T u i) = ∑' j : β, u j :=
    fun {u} hu ↦ by
      rw [tsum_real_lp_one_eq_norm_of_nonneg (hpos hu),
        tsum_real_lp_one_eq_norm_of_nonneg hu, hnorm hu]
  calc (∑' i : α, T x i)
      = ∑' i : α, T (x⁺ - x⁻) i := by rw [posPart_sub_negPart]
    _ = (∑' i : α, T x⁺ i) - ∑' i : α, T x⁻ i := by
        rw [map_sub, tsum_real_lp_one_sub]
    _ = (∑' j : β, x⁺ j) - ∑' j : β, x⁻ j := by
        rw [hcone (posPart_nonneg x), hcone (negPart_nonneg x)]
    _ = ∑' j : β, x j := by
        rw [← tsum_real_lp_one_sub, posPart_sub_negPart]

/-! ### 2. Boundary Conditions, Automatic Rate-Buffer Summability, and Domain `flowDomain` -/

section FlowDomain

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Velocity positivity witness `0 < w11Rep (net.vel e) x` on `[0, 1]` for every edge `e`. -/
theorem vel_w11Rep_pos (e : net.Edge) (x : Icc (0 : ℝ) 1) :
    0 < w11Rep (net.vel e) x := by
  rw [w11Rep_def]
  exact net.cMin_pos.trans_le (net.cMin_le_vel e x)

@[grind =]
theorem evalZeroL_vel (e : net.Edge) : evalZeroL (net.vel e) = net.velZero e := by
  rw [evalZeroL_apply, w11Rep_def, net.velZero_def]

@[grind =]
theorem evalOneL_vel (e : net.Edge) : evalOneL (net.vel e) = net.velOne e := by
  rw [evalOneL_apply, w11Rep_def, net.velOne_def]

/-- Uniform equivalence constant relating `‖u_e‖_{W^{1,1}}` to `‖u_e‖_{L¹} + ‖(c_e u_e)'‖_{L¹}`
across all edges of `net`. -/
def edgeGraphEquivConst : ℝ :=
  4 * (net.cMin⁻¹ + (net.cMin ^ 2)⁻¹ * net.w11Bound) * (2 * net.w11Bound + 1)

theorem edgeGraphEquivConst_def :
    edgeGraphEquivConst net =
      4 * (net.cMin⁻¹ + (net.cMin ^ 2)⁻¹ * net.w11Bound) * (2 * net.w11Bound + 1) := rfl

theorem edgeGraphEquivConst_pos : 0 < edgeGraphEquivConst net := by
  rw [edgeGraphEquivConst_def]
  have hc : 0 < net.cMin := net.cMin_pos
  have hw : 0 ≤ net.w11Bound := net.w11Bound_nonneg
  positivity

/-- Uniform bound `‖u‖_{W^{1,1}} ≤ edgeGraphEquivConst net * (‖value u‖ + ‖gradient (c_e u)‖)` on
every edge `e` of `net`. -/
theorem norm_w11_le_edgeGraphEquivConst (e : net.Edge) (u : UnitIntervalW11) :
    ‖u‖ ≤ edgeGraphEquivConst net *
      (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul (net.vel e) u)‖) :=
  norm_le_mul_value_add_gradient_w11Mul net.cMin_pos
    (fun x ↦ by rw [w11Rep_def]; exact net.cMin_le_vel e x) (net.norm_vel_le e) u

/-- Reverse uniform bound `‖value u‖ + ‖gradient (c_e u)‖ ≤ (4 * net.w11Bound + 1) * ‖u‖` on every
edge `e` of `net`. -/
theorem norm_value_add_gradient_vel_mul_le (e : net.Edge) (u : UnitIntervalW11) :
    ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient (w11Mul (net.vel e) u)‖ ≤
      (4 * net.w11Bound + 1) * ‖u‖ :=
  norm_value_add_gradient_w11Mul_le (net.norm_vel_le e) u

/-- For an edge family `u : net.Edge → UnitIntervalW11` whose `L¹` values form an `ℓ¹(E; L¹)`
vector, summability of `‖u e‖_{W^{1,1}}` is equivalent to summability of
`‖(c_e u_e)'‖_{L¹((0, 1))}`. -/
theorem summable_norm_w11_iff_summable_norm_gradient (f : StateSpace net)
    (u : net.Edge → UnitIntervalW11)
    (hval : ∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e) :
    Summable (fun e : net.Edge ↦ ‖u e‖) ↔
      Summable (fun e : net.Edge ↦ ‖TauCeti.W1p.gradient (w11Mul (net.vel e) (u e))‖) := by
  refine ⟨fun hu ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans
      (norm_value_add_gradient_vel_mul_le net e (u e)))
    (hu.mul_left (4 * net.w11Bound + 1)), fun hgrad ↦ ?_⟩
  have hval_sum : Summable (fun e : net.Edge ↦ ‖TauCeti.W1p.value (u e)‖) := by
    simp_rw [hval]
    exact summable_norm_lp_one_elem f.ofLp.1
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ norm_w11_le_edgeGraphEquivConst net e (u e))
    ((hval_sum.add hgrad).mul_left (edgeGraphEquivConst net))

/-- Boundary condition at buffered vertices (`v ∈ B`): for every edge `e ∈ E`,
`φ⁻_{v, e} c_e(1) u_e(1) = w_{v, e} k_v b_v`. -/
def SatisfiesBufferBC (u : net.Edge → UnitIntervalW11) (b : net.BufL1) : Prop :=
  ∀ (v : net.Buf) (e : net.Edge),
    net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
      net.weight v.1 e * (net.rate v * b v)

theorem satisfiesBufferBC_def (u : net.Edge → UnitIntervalW11) (b : net.BufL1) :
    SatisfiesBufferBC net u b =
      (∀ (v : net.Buf) (e : net.Edge),
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
          net.weight v.1 e * (net.rate v * b v)) := rfl

@[simp, grind =]
theorem satisfiesBufferBC_iff {u : net.Edge → UnitIntervalW11} {b : net.BufL1} :
    SatisfiesBufferBC net u b ↔
      ∀ (v : net.Buf) (e : net.Edge),
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
          net.weight v.1 e * (net.rate v * b v) := Iff.rfl

/-- Boundary condition at unbuffered vertices (`v ∈ N = V \ B`): for every edge `e ∈ E`,
`φ⁻_{v, e} c_e(1) u_e(1) = w_{v, e} ∑'_{k ∈ E} φ⁺_{v, k} c_k(0) u_k(0)`. -/
def SatisfiesUnbufBC (u : net.Edge → UnitIntervalW11) : Prop :=
  ∀ (v : net.Unbuf) (e : net.Edge),
    net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
      net.weight v.1 e *
        ∑' k : net.Edge, net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k))

theorem satisfiesUnbufBC_def (u : net.Edge → UnitIntervalW11) :
    SatisfiesUnbufBC net u =
      (∀ (v : net.Unbuf) (e : net.Edge),
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
          net.weight v.1 e *
            ∑' k : net.Edge, net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k))) :=
  rfl

@[simp, grind =]
theorem satisfiesUnbufBC_iff {u : net.Edge → UnitIntervalW11} :
    SatisfiesUnbufBC net u ↔
      ∀ (v : net.Unbuf) (e : net.Edge),
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e)) =
          net.weight v.1 e *
            ∑' k : net.Edge, net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k)) :=
  Iff.rfl

/-- Summability of head boundary fluxes `‖c_e(0) u_e(0)‖` from `Summable (fun e ↦ ‖u e‖)`. -/
theorem summable_norm_velZero_mul_evalZeroL {u : net.Edge → UnitIntervalW11}
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    Summable (fun e : net.Edge ↦ ‖net.velZero e * evalZeroL (u e)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun e ↦ ?_)
    (hu.mul_left (net.cMax * (3 / 2 : ℝ)))
  rw [norm_mul, Real.norm_of_nonneg (net.velZero_pos e).le, Real.norm_eq_abs, evalZeroL_apply]
  calc net.velZero e * |w11Rep (u e) ⟨0, left_mem_Icc.2 zero_le_one⟩|
      ≤ net.cMax * ((3 / 2 : ℝ) * ‖u e‖) :=
        mul_le_mul (net.velZero_le_cMax e) (abs_w11Rep_le_three_halves_mul_norm (u e) _)
          (abs_nonneg _) net.cMax_pos.le
    _ = net.cMax * (3 / 2 : ℝ) * ‖u e‖ := by ring

/-- Summability of tail boundary fluxes `‖c_e(1) u_e(1)‖` from `Summable (fun e ↦ ‖u e‖)`. -/
theorem summable_norm_velOne_mul_evalOneL {u : net.Edge → UnitIntervalW11}
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    Summable (fun e : net.Edge ↦ ‖net.velOne e * evalOneL (u e)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun e ↦ ?_)
    (hu.mul_left (net.cMax * (3 / 2 : ℝ)))
  rw [norm_mul, Real.norm_of_nonneg (net.velOne_pos e).le, Real.norm_eq_abs, evalOneL_apply]
  calc net.velOne e * |w11Rep (u e) ⟨1, right_mem_Icc.2 zero_le_one⟩|
      ≤ net.cMax * ((3 / 2 : ℝ) * ‖u e‖) :=
        mul_le_mul (net.velOne_le_cMax e) (abs_w11Rep_le_three_halves_mul_norm (u e) _)
          (abs_nonneg _) net.cMax_pos.le
    _ = net.cMax * (3 / 2 : ℝ) * ‖u e‖ := by ring

/-- Head boundary flux sequence `(c_e(0) u_e(0))_{e ∈ E} ∈ ℓ¹(E)` associated to a summable
`W^{1,1}` edge family `u`. -/
def headFluxOfW11 (u : net.Edge → UnitIntervalW11)
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) : net.EdgeL1 :=
  ⟨fun e ↦ net.velZero e * evalZeroL (u e), by
    change Memℓp (fun e ↦ net.velZero e * evalZeroL (u e)) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa using summable_norm_velZero_mul_evalZeroL net hu⟩

@[simp, grind =]
theorem headFluxOfW11_apply (u : net.Edge → UnitIntervalW11)
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) (e : net.Edge) :
    headFluxOfW11 net u hu e = net.velZero e * evalZeroL (u e) := rfl

/-- Tail boundary flux sequence `(c_e(1) u_e(1))_{e ∈ E} ∈ ℓ¹(E)` associated to a summable
`W^{1,1}` edge family `u`. -/
def tailFluxOfW11 (u : net.Edge → UnitIntervalW11)
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) : net.EdgeL1 :=
  ⟨fun e ↦ net.velOne e * evalOneL (u e), by
    change Memℓp (fun e ↦ net.velOne e * evalOneL (u e)) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa using summable_norm_velOne_mul_evalOneL net hu⟩

@[simp, grind =]
theorem tailFluxOfW11_apply (u : net.Edge → UnitIntervalW11)
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) (e : net.Edge) :
    tailFluxOfW11 net u hu e = net.velOne e * evalOneL (u e) := rfl

/-- Automatic `ℓ¹(B)`-summability of `(k_v b_v)_{v ∈ B}` for any summable `W^{1,1}` edge family `u`
and buffer vector `b` satisfying `SatisfiesBufferBC net u b`, valid for arbitrary (possibly
unbounded) positive release rates `k_v`. -/
theorem summable_rate_mul_of_satisfiesBufferBC {u : net.Edge → UnitIntervalW11}
    (hu : Summable (fun e : net.Edge ↦ ‖u e‖)) {b : net.BufL1}
    (hbuf : SatisfiesBufferBC net u b) :
    Summable (fun v : net.Buf ↦ ‖net.rate v * b v‖) := by
  have htail := summable_norm_velOne_mul_evalOneL net hu
  have hrow : ∀ v : net.Buf,
      ENNReal.ofReal ‖net.rate v * b v‖ =
        ∑' e : net.Edge,
          ENNReal.ofReal ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖ := by
    intro v
    have h1 : ‖net.rate v * b v‖ =
        ∑' e : net.Edge, ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖ := by
      calc ‖net.rate v * b v‖
          = (∑' e : net.Edge, net.weight v.1 e) * ‖net.rate v * b v‖ := by
              rw [net.tsum_weight_eq_one v.1, one_mul]
        _ = ∑' e : net.Edge, net.weight v.1 e * ‖net.rate v * b v‖ := tsum_mul_right.symm
        _ = ∑' e : net.Edge,
              ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖ := by
              refine tsum_congr fun e ↦ ?_
              rw [hbuf v e, norm_mul (net.weight v.1 e) (net.rate v * b v),
                Real.norm_of_nonneg (net.weight_nonneg v.1 e)]
    have hsum_v : Summable (fun e : net.Edge ↦
        ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖) := by
      have hcongr : (fun e : net.Edge ↦
          ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖) =
          fun e : net.Edge ↦ net.weight v.1 e * ‖net.rate v * b v‖ := by
        ext e
        rw [hbuf v e, norm_mul (net.weight v.1 e) (net.rate v * b v),
          Real.norm_of_nonneg (net.weight_nonneg v.1 e)]
      rw [hcongr]
      exact (net.summable_weight v.1).mul_right ‖net.rate v * b v‖
    rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_v]
  have hcol : ∀ e : net.Edge,
      (∑' v : net.Buf,
        ENNReal.ofReal ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖) ≤
        ENNReal.ofReal ‖net.velOne e * evalOneL (u e)‖ := by
    intro e
    by_cases hmem : net.tail e ∈ net.buffered
    · let v₀ : net.Buf := ⟨net.tail e, hmem⟩
      rw [tsum_eq_single v₀ fun v hv ↦ ?_]
      · simp [v₀]
      · rw [net.outgoingIncidence_of_ne (fun heq ↦ hv (Subtype.ext heq)), zero_mul, norm_zero,
          ENNReal.ofReal_zero]
    · have hz : (∑' v : net.Buf,
          ENNReal.ofReal ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖) = 0 := by
        refine (tsum_congr fun v ↦ ?_).trans tsum_zero
        rw [net.outgoingIncidence_of_ne (fun heq ↦ hmem (heq ▸ v.2)), zero_mul, norm_zero,
          ENNReal.ofReal_zero]
      rw [hz]
      positivity
  have hlt_top : (∑' v : net.Buf, (‖net.rate v * b v‖₊ : ℝ≥0∞)) < ∞ := by
    calc (∑' v : net.Buf, (‖net.rate v * b v‖₊ : ℝ≥0∞))
        = ∑' v : net.Buf, ENNReal.ofReal ‖net.rate v * b v‖ :=
            tsum_congr fun _ ↦ by rw [ofReal_norm, eNorm_eq_nnNorm]
      _ = ∑' v : net.Buf, ∑' e : net.Edge,
            ENNReal.ofReal ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖ :=
            tsum_congr hrow
      _ = ∑' e : net.Edge, ∑' v : net.Buf,
            ENNReal.ofReal ‖net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))‖ :=
            tsum_comm
      _ ≤ ∑' e : net.Edge, ENNReal.ofReal ‖net.velOne e * evalOneL (u e)‖ := tsum_le_tsum hcol
      _ = ENNReal.ofReal (∑' e : net.Edge, ‖net.velOne e * evalOneL (u e)‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) htail).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  simpa only [coe_nnNorm] using
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt_top.ne)

/-- Domain `D(A)` of the buffered network flow operator on `StateSpace net`, consisting of states
`f = ((u_e)_{e ∈ E}, (b_v)_{v ∈ B})` whose edge profiles come from an `ℓ¹`-summable family
`u_e ∈ W^{1,1}((0, 1))` satisfying the buffered and unbuffered vertex boundary conditions. -/
def flowDomain : Submodule ℝ (StateSpace net) where
  carrier := {f : StateSpace net |
    ∃ u : net.Edge → UnitIntervalW11,
      (∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e) ∧
      Summable (fun e : net.Edge ↦ ‖u e‖) ∧
      SatisfiesBufferBC net u f.ofLp.2 ∧
      SatisfiesUnbufBC net u}
  zero_mem' := by
    refine ⟨0, fun e ↦ ?_, by simp, ?_, ?_⟩
    · rw [Pi.zero_apply, ← TauCeti.W1p.valueL_apply, map_zero, WithLp.ofLp_zero]
      exact (lp_zero_apply (E := fun _ : net.Edge ↦ EdgeFuncSpace) (p := 1) e).symm
    · rw [satisfiesBufferBC_iff]
      intro v e
      rw [Pi.zero_apply, map_zero, mul_zero, mul_zero, WithLp.ofLp_zero]
      have hz : ((0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1).2 : net.BufL1) v = 0 :=
        lp_zero_apply v
      rw [hz, mul_zero, mul_zero]
    · rw [satisfiesUnbufBC_iff]
      intro v e
      simp only [Pi.zero_apply, map_zero, mul_zero, tsum_zero]
  add_mem' := by
    rintro f₁ f₂ ⟨u₁, hval₁, hsum₁, hbuf₁, hunbuf₁⟩ ⟨u₂, hval₂, hsum₂, hbuf₂, hunbuf₂⟩
    refine ⟨u₁ + u₂, fun e ↦ ?_, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, hval₁ e, hval₂ e, WithLp.ofLp_add]
      exact (lp_add_apply f₁.ofLp.1 f₂.ofLp.1 e).symm
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun e ↦ norm_add_le (u₁ e) (u₂ e)) (hsum₁.add hsum₂)
    · rw [satisfiesBufferBC_iff]
      intro v e
      have h1 := hbuf₁ v e
      have h2 := hbuf₂ v e
      have hadd_b : (f₁ + f₂).ofLp.2 v = f₁.ofLp.2 v + f₂.ofLp.2 v := by
        rw [WithLp.ofLp_add]
        exact lp_add_apply f₁.ofLp.2 f₂.ofLp.2 v
      rw [Pi.add_apply, map_add, hadd_b]
      linarith
    · rw [satisfiesUnbufBC_iff]
      intro v e
      have hs₁ := net.summable_incomingIncidence_mul (headFluxOfW11 net u₁ hsum₁) v.1
      have hs₂ := net.summable_incomingIncidence_mul (headFluxOfW11 net u₂ hsum₂) v.1
      have h1 := hunbuf₁ v e
      have h2 := hunbuf₂ v e
      simp_rw [Pi.add_apply, map_add]
      have htsum : (∑' k : net.Edge,
          net.incomingIncidence v.1 k * (net.velZero k * (evalZeroL (u₁ k) + evalZeroL (u₂ k)))) =
          (∑' k : net.Edge,
            net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u₁ k))) +
          ∑' k : net.Edge,
            net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u₂ k)) := by
        have hcongr : (fun k : net.Edge ↦
            net.incomingIncidence v.1 k *
              (net.velZero k * (evalZeroL (u₁ k) + evalZeroL (u₂ k)))) =
            fun k : net.Edge ↦
              net.incomingIncidence v.1 k * (headFluxOfW11 net u₁ hsum₁ k) +
                net.incomingIncidence v.1 k * (headFluxOfW11 net u₂ hsum₂ k) := by
          ext k
          rw [headFluxOfW11_apply, headFluxOfW11_apply]
          ring
        rw [hcongr, hs₁.tsum_add hs₂]
        rfl
      rw [htsum]
      linarith
  smul_mem' := by
    rintro c f ⟨u, hval, hsum, hbuf, hunbuf⟩
    refine ⟨c • u, fun e ↦ ?_, ?_, ?_, ?_⟩
    · rw [Pi.smul_apply, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hval e,
        WithLp.ofLp_smul]
      exact (lp_smul_apply c f.ofLp.1 e).symm
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun e ↦ (norm_smul c (u e)).le) (hsum.mul_left ‖c‖)
    · rw [satisfiesBufferBC_iff]
      intro v e
      have h1 := hbuf v e
      have hsmul_b : (c • f).ofLp.2 v = c * f.ofLp.2 v := by
        rw [WithLp.ofLp_smul]
        exact lp_smul_apply c f.ofLp.2 v
      rw [Pi.smul_apply, map_smul, smul_eq_mul, hsmul_b]
      calc net.outgoingIncidence v.1 e * (net.velOne e * (c * evalOneL (u e)))
          = c * (net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))) := by ring
        _ = c * (net.weight v.1 e * (net.rate v * f.ofLp.2 v)) := by rw [h1]
        _ = net.weight v.1 e * (net.rate v * (c * f.ofLp.2 v)) := by ring
    · intro v e
      have h1 := hunbuf v e
      simp_rw [Pi.smul_apply, map_smul, smul_eq_mul]
      have htsum : (∑' k : net.Edge,
          net.incomingIncidence v.1 k * (net.velZero k * (c * evalZeroL (u k)))) =
          c * ∑' k : net.Edge,
            net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k)) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      rw [htsum]
      calc net.outgoingIncidence v.1 e * (net.velOne e * (c * evalOneL (u e)))
          = c * (net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (u e))) := by ring
        _ = c * (net.weight v.1 e * ∑' k : net.Edge,
              net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k))) := by rw [h1]
        _ = net.weight v.1 e * (c * ∑' k : net.Edge,
              net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (u k))) := by ring

theorem mem_flowDomain_iff {f : StateSpace net} :
    f ∈ flowDomain net ↔
      ∃ u : net.Edge → UnitIntervalW11,
        (∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e) ∧
        Summable (fun e : net.Edge ↦ ‖u e‖) ∧
        SatisfiesBufferBC net u f.ofLp.2 ∧
        SatisfiesUnbufBC net u := Iff.rfl

/-! ### 3. Canonical Projections on `flowDomain` and Vertex Conservation Laws -/

/-- Canonical linear projection `flowDomain net →ₗ[ℝ] (net.Edge → UnitIntervalW11)` extracting the
unique `W^{1,1}((0, 1))` edge family of `f ∈ flowDomain net`. -/
def edgeW11 : flowDomain net →ₗ[ℝ] (net.Edge → UnitIntervalW11) where
  toFun f := f.2.choose
  map_add' f g := by
    funext e
    apply unitIntervalW11_value_injective
    have hf := f.2.choose_spec.1 e
    have hg := g.2.choose_spec.1 e
    have hfg := (f + g).2.choose_spec.1 e
    rw [hfg, Pi.add_apply, ← TauCeti.W1p.valueL_apply (f.2.choose e + g.2.choose e), map_add,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hf, hg, Submodule.coe_add,
      WithLp.ofLp_add]
    exact lp_add_apply (f : StateSpace net).ofLp.1 (g : StateSpace net).ofLp.1 e
  map_smul' c f := by
    funext e
    apply unitIntervalW11_value_injective
    have hf := f.2.choose_spec.1 e
    have hcf := (c • f).2.choose_spec.1 e
    rw [RingHom.id_apply, hcf, Pi.smul_apply,
      ← TauCeti.W1p.valueL_apply (c • f.2.choose e), map_smul, TauCeti.W1p.valueL_apply, hf,
      SetLike.val_smul, WithLp.ofLp_smul]
    exact lp_smul_apply c (f : StateSpace net).ofLp.1 e

private lemma edgeW11_eq_choose (f : flowDomain net) :
    edgeW11 net f = f.2.choose := rfl

@[simp, grind =]
theorem value_edgeW11 (f : flowDomain net) (e : net.Edge) :
    TauCeti.W1p.value (edgeW11 net f e) = (f : StateSpace net).ofLp.1 e := by
  rw [edgeW11_eq_choose]
  exact f.2.choose_spec.1 e

/-- Uniqueness of `edgeW11`: any `W^{1,1}` edge family representing `f.ofLp.1` agrees with
`edgeW11 net f`. -/
theorem edgeW11_eq_of_value_eq (f : flowDomain net) {u : net.Edge → UnitIntervalW11}
    (hu : ∀ e : net.Edge, TauCeti.W1p.value (u e) = (f : StateSpace net).ofLp.1 e) :
    edgeW11 net f = u := by
  funext e
  exact unitIntervalW11_value_injective ((value_edgeW11 net f e).trans (hu e).symm)

theorem summable_norm_edgeW11 (f : flowDomain net) :
    Summable (fun e : net.Edge ↦ ‖edgeW11 net f e‖) := by
  rw [edgeW11_eq_choose]
  exact f.2.choose_spec.2.1

theorem satisfiesBufferBC_edgeW11 (f : flowDomain net) :
    SatisfiesBufferBC net (edgeW11 net f) (f : StateSpace net).ofLp.2 := by
  rw [edgeW11_eq_choose]
  exact f.2.choose_spec.2.2.1

theorem satisfiesUnbufBC_edgeW11 (f : flowDomain net) :
    SatisfiesUnbufBC net (edgeW11 net f) := by
  rw [edgeW11_eq_choose]
  exact f.2.choose_spec.2.2.2

/-- Linear head-flux map `f ↦ (c_e(0) u_e(0))_{e ∈ E} ∈ ℓ¹(E)` on `flowDomain net`. -/
def headFlux : flowDomain net →ₗ[ℝ] net.EdgeL1 where
  toFun f := headFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f)
  map_add' f g := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change headFluxOfW11 net (edgeW11 net (f + g)) (summable_norm_edgeW11 net (f + g)) e =
      headFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f) e +
        headFluxOfW11 net (edgeW11 net g) (summable_norm_edgeW11 net g) e
    rw [headFluxOfW11_apply, headFluxOfW11_apply, headFluxOfW11_apply,
      map_add, Pi.add_apply, map_add, mul_add]
  map_smul' c f := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change headFluxOfW11 net (edgeW11 net (c • f)) (summable_norm_edgeW11 net (c • f)) e =
      c * headFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f) e
    rw [headFluxOfW11_apply, headFluxOfW11_apply, map_smul, Pi.smul_apply, map_smul,
      smul_eq_mul, mul_left_comm]

@[simp, grind =]
theorem headFlux_apply (f : flowDomain net) (e : net.Edge) :
    headFlux net f e = net.velZero e * evalZeroL (edgeW11 net f e) := rfl

/-- Linear tail-flux map `f ↦ (c_e(1) u_e(1))_{e ∈ E} ∈ ℓ¹(E)` on `flowDomain net`. -/
def tailFlux : flowDomain net →ₗ[ℝ] net.EdgeL1 where
  toFun f := tailFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f)
  map_add' f g := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change tailFluxOfW11 net (edgeW11 net (f + g)) (summable_norm_edgeW11 net (f + g)) e =
      tailFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f) e +
        tailFluxOfW11 net (edgeW11 net g) (summable_norm_edgeW11 net g) e
    rw [tailFluxOfW11_apply, tailFluxOfW11_apply, tailFluxOfW11_apply,
      map_add, Pi.add_apply, map_add, mul_add]
  map_smul' c f := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change tailFluxOfW11 net (edgeW11 net (c • f)) (summable_norm_edgeW11 net (c • f)) e =
      c * tailFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f) e
    rw [tailFluxOfW11_apply, tailFluxOfW11_apply, map_smul, Pi.smul_apply, map_smul,
      smul_eq_mul, mul_left_comm]

@[simp, grind =]
theorem tailFlux_apply (f : flowDomain net) (e : net.Edge) :
    tailFlux net f e = net.velOne e * evalOneL (edgeW11 net f e) := rfl

/-- Linear buffer-outflow sequence `f ↦ (k_v b_v)_{v ∈ B} ∈ ℓ¹(B)` on `flowDomain net`,
well-defined for arbitrary positive release rates `k_v` by
`summable_rate_mul_of_satisfiesBufferBC`. -/
def rateBuf : flowDomain net →ₗ[ℝ] net.BufL1 where
  toFun f := ⟨fun v ↦ net.rate v * (f : StateSpace net).ofLp.2 v, by
    change Memℓp (fun v ↦ net.rate v * (f : StateSpace net).ofLp.2 v) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa using summable_rate_mul_of_satisfiesBufferBC net (summable_norm_edgeW11 net f)
      (satisfiesBufferBC_edgeW11 net f)⟩
  map_add' f g := by
    refine Subtype.ext (funext fun v ↦ ?_)
    have hadd_b : ((f + g : flowDomain net) : StateSpace net).ofLp.2 v =
        (f : StateSpace net).ofLp.2 v + (g : StateSpace net).ofLp.2 v := by
      rw [Submodule.coe_add, WithLp.ofLp_add]
      exact lp_add_apply (f : StateSpace net).ofLp.2 (g : StateSpace net).ofLp.2 v
    change net.rate v * ((f + g : flowDomain net) : StateSpace net).ofLp.2 v =
      net.rate v * (f : StateSpace net).ofLp.2 v + net.rate v * (g : StateSpace net).ofLp.2 v
    rw [hadd_b, mul_add]
  map_smul' c f := by
    refine Subtype.ext (funext fun v ↦ ?_)
    have hsmul_b : ((c • f : flowDomain net) : StateSpace net).ofLp.2 v =
        c * (f : StateSpace net).ofLp.2 v := by
      rw [SetLike.val_smul, WithLp.ofLp_smul]
      exact lp_smul_apply c (f : StateSpace net).ofLp.2 v
    change net.rate v * ((c • f : flowDomain net) : StateSpace net).ofLp.2 v =
      c * (net.rate v * (f : StateSpace net).ofLp.2 v)
    rw [hsmul_b, mul_left_comm]

@[simp, grind =]
theorem rateBuf_apply (f : flowDomain net) (v : net.Buf) :
    rateBuf net f v = net.rate v * (f : StateSpace net).ofLp.2 v := rfl

/-- Buffer outflow identity at buffered vertex `v ∈ B`: total outgoing edge flux equals `k_v b_v`.
-/
theorem tsum_outgoing_buffer_eq_rate_mul (f : flowDomain net) (v : net.Buf) :
    (∑' e : net.Edge, net.outgoingIncidence v.1 e * tailFlux net f e) = rateBuf net f v := by
  have hcongr : (fun e : net.Edge ↦ net.outgoingIncidence v.1 e * tailFlux net f e) =
      fun e : net.Edge ↦ net.weight v.1 e * rateBuf net f v := by
    funext e
    rw [tailFlux_apply, rateBuf_apply]
    exact satisfiesBufferBC_edgeW11 net f v e
  rw [hcongr, tsum_mul_right, net.tsum_weight_eq_one v.1, one_mul]

/-- Generalized Kirchhoff conservation law at unbuffered vertex `v ∈ N`: total outgoing edge flux
equals total incoming edge flux. -/
theorem kirchhoff_law_unbuf (f : flowDomain net) (v : net.Unbuf) :
    (∑' e : net.Edge, net.outgoingIncidence v.1 e * tailFlux net f e) =
      ∑' e : net.Edge, net.incomingIncidence v.1 e * headFlux net f e := by
  have hcongr : (fun e : net.Edge ↦ net.outgoingIncidence v.1 e * tailFlux net f e) =
      fun e : net.Edge ↦
        net.weight v.1 e * ∑' k : net.Edge, net.incomingIncidence v.1 k * headFlux net f k := by
    funext e
    rw [tailFlux_apply]
    simp_rw [headFlux_apply]
    exact satisfiesUnbufBC_edgeW11 net f v e
  rw [hcongr, tsum_mul_right, net.tsum_weight_eq_one v.1, one_mul]

/-! ### 4. Matrix Characterization of the Domain -/

/-- Pointwise matrix characterization of `flowDomain net`: for any `f : StateSpace net` admitting a
summable `W^{1,1}` lift `u` of `f.ofLp.1`, `f ∈ flowDomain net` if and only if
`c_e(1) u_e(1) = (𝔹_{NB} (c_k(0) u_k(0)))_e + ∑'_{v ∈ B} (𝔹_B)_{e, v} k_v b_v` for every `e ∈ E`. -/
theorem mem_flowDomain_iff_matrix {f : StateSpace net} {u : net.Edge → UnitIntervalW11}
    (hval : ∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e)
    (hsum : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    f ∈ flowDomain net ↔
      ∀ e : net.Edge,
        net.velOne e * evalOneL (u e) =
          net.adjOpNB (headFluxOfW11 net u hsum) e +
            ∑' v : net.Buf, net.adjMatrixB e v * (net.rate v * f.ofLp.2 v) := by
  refine ⟨fun hf e ↦ ?_, fun hmat ↦ ⟨u, hval, hsum, ?_, ?_⟩⟩
  · obtain ⟨u', hval', _, hbuf, hunbuf⟩ := hf
    have hu_eq : u' = u := by
      funext d
      exact unitIntervalW11_value_injective ((hval' d).trans (hval d).symm)
    subst hu_eq
    by_cases hmem : net.tail e ∈ net.buffered
    · let v₀ : net.Buf := ⟨net.tail e, hmem⟩
      rw [net.adjOpNB_apply_of_tail_mem _ hmem, zero_add,
        tsum_eq_single v₀ fun v hv ↦ by
          rw [net.adjMatrixB_eq_weight,
            net.weight_eq_zero_of_ne_tail v.1 e (fun heq ↦ hv (Subtype.ext heq)), zero_mul]]
      have hb := hbuf v₀ e
      rw [show v₀.1 = net.tail e from rfl, net.outgoingIncidence_tail, one_mul] at hb
      rw [hb, net.adjMatrixB_eq_weight]
    · let v₀ : net.Unbuf := ⟨net.tail e, hmem⟩
      have htsum_zero : (∑' v : net.Buf, net.adjMatrixB e v * (net.rate v * f.ofLp.2 v)) = 0 :=
        (tsum_congr fun v ↦ by
          rw [net.adjMatrixB_eq_weight,
            net.weight_eq_zero_of_ne_tail v.1 e
              (fun heq : v.1 = net.tail e ↦ hmem (by rw [← heq]; exact v.2)),
            zero_mul]).trans tsum_zero
      rw [htsum_zero, add_zero, net.adjOpNB_apply_of_tail_notMem _ hmem]
      have hu0 := hunbuf v₀ e
      rw [show v₀.1 = net.tail e from rfl, net.outgoingIncidence_tail, one_mul] at hu0
      exact hu0
  · intro v e
    by_cases hve : v.1 = net.tail e
    · have hmem : net.tail e ∈ net.buffered := hve ▸ v.2
      rw [net.outgoingIncidence_of_eq hve, one_mul, hmat e,
        net.adjOpNB_apply_of_tail_mem _ hmem, zero_add,
        tsum_eq_single v fun w hw ↦ by
          rw [net.adjMatrixB_eq_weight,
            net.weight_eq_zero_of_ne_tail w.1 e
              (fun heq : w.1 = net.tail e ↦ hw (Subtype.ext (heq.trans hve.symm))),
            zero_mul],
        net.adjMatrixB_eq_weight]
    · rw [net.outgoingIncidence_of_ne hve, zero_mul, net.weight_eq_zero_of_ne_tail v.1 e hve,
        zero_mul]
  · intro v e
    by_cases hve : v.1 = net.tail e
    · have hnotmem : net.tail e ∉ net.buffered := hve ▸ v.2
      have htsum_zero : (∑' w : net.Buf, net.adjMatrixB e w * (net.rate w * f.ofLp.2 w)) = 0 :=
        (tsum_congr fun w ↦ by
          rw [net.adjMatrixB_eq_weight,
            net.weight_eq_zero_of_ne_tail w.1 e
              (fun heq : w.1 = net.tail e ↦ hnotmem (by rw [← heq]; exact w.2)),
            zero_mul]).trans tsum_zero
      rw [net.outgoingIncidence_of_eq hve, one_mul, hmat e, htsum_zero, add_zero,
        net.adjOpNB_apply_of_tail_notMem _ hnotmem, ← hve]
      simp_rw [headFluxOfW11_apply]
    · rw [net.outgoingIncidence_of_ne hve, zero_mul, net.weight_eq_zero_of_ne_tail v.1 e hve,
        zero_mul]

/-- `ℓ¹`-operator characterization of `flowDomain net`: for any `f : StateSpace net` admitting a
summable `W^{1,1}` lift `u` of `f.ofLp.1`, `f ∈ flowDomain net` if and only if `(k_v b_v)_{v ∈ B}`
defines a vector `kb ∈ ℓ¹(B)` satisfying
`tailFluxOfW11 net u hsum = net.adjOpNB (headFluxOfW11 net u hsum) + net.adjOpB kb`. -/
theorem mem_flowDomain_iff_exists_rateBuf {f : StateSpace net} {u : net.Edge → UnitIntervalW11}
    (hval : ∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e)
    (hsum : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    f ∈ flowDomain net ↔
      ∃ kb : net.BufL1,
        (∀ v : net.Buf, kb v = net.rate v * f.ofLp.2 v) ∧
        tailFluxOfW11 net u hsum =
          net.adjOpNB (headFluxOfW11 net u hsum) + net.adjOpB kb := by
  rw [mem_flowDomain_iff_matrix net hval hsum]
  refine ⟨fun hmat ↦ ?_, fun ⟨kb, hkb, heq⟩ e ↦ ?_⟩
  · have hf : f ∈ flowDomain net := (mem_flowDomain_iff_matrix net hval hsum).2 hmat
    refine ⟨rateBuf net ⟨f, hf⟩, fun _ ↦ rfl, ?_⟩
    ext e
    rw [tailFluxOfW11_apply, lp_add_apply, net.adjOpB_apply]
    simp_rw [rateBuf_apply]
    exact hmat e
  · have he := congrArg (fun x : net.EdgeL1 ↦ x e) heq
    rw [tailFluxOfW11_apply, lp_add_apply, net.adjOpB_apply] at he
    simpa only [hkb] using he

/-- Operator boundary identity
`tailFlux net f = net.adjOpNB (headFlux net f) + net.adjOpB (rateBuf net f)` in `ℓ¹(E)` for every
`f : flowDomain net`. -/
theorem tailFlux_eq (f : flowDomain net) :
    tailFlux net f = net.adjOpNB (headFlux net f) + net.adjOpB (rateBuf net f) := by
  ext e
  have hmat := (mem_flowDomain_iff_matrix net (value_edgeW11 net f)
    (summable_norm_edgeW11 net f)).1 f.2 e
  have hh : headFlux net f =
      headFluxOfW11 net (edgeW11 net f) (summable_norm_edgeW11 net f) := rfl
  rw [tailFlux_apply, lp_add_apply, net.adjOpB_apply, hh]
  simp_rw [rateBuf_apply]
  exact hmat

/-- All-vertex unbuffered Kirchhoff characterization: for any summable `W^{1,1}` edge family `u`,
the Kirchhoff boundary condition holds at **every** vertex `v : V` if and only if
`(c_e(1) u_e(1))_{e ∈ E} = 𝔹 (c_e(0) u_e(0))_{e ∈ E}` in `ℓ¹(E)`. -/
theorem forall_kirchhoff_iff_adjOp {u : net.Edge → UnitIntervalW11}
    (hsum : Summable (fun e : net.Edge ↦ ‖u e‖)) :
    (∀ (v : V) (e : net.Edge),
      net.outgoingIncidence v e * (net.velOne e * evalOneL (u e)) =
        net.weight v e *
          ∑' k : net.Edge, net.incomingIncidence v k * (net.velZero k * evalZeroL (u k))) ↔
      tailFluxOfW11 net u hsum = net.adjOp (headFluxOfW11 net u hsum) := by
  have hadj_entry : ∀ e k : net.Edge,
      net.adjMatrix e k = net.weight (net.tail e) e * net.incomingIncidence (net.tail e) k := by
    intro e k
    rw [net.adjMatrix_eq_weight_head]
    by_cases hke : net.head k = net.tail e
    · rw [hke, net.incomingIncidence_of_eq hke.symm, mul_one]
    · rw [net.weight_eq_zero_of_ne_tail _ _ hke, net.incomingIncidence_of_ne (Ne.symm hke),
        mul_zero]
  have hadj_apply : ∀ e : net.Edge,
      net.adjOp (headFluxOfW11 net u hsum) e =
        net.weight (net.tail e) e *
          ∑' k : net.Edge, net.incomingIncidence (net.tail e) k *
            (net.velZero k * evalZeroL (u k)) := by
    intro e
    rw [net.adjOp_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hadj_entry e k, headFluxOfW11_apply, mul_assoc]
  refine ⟨fun hkirch ↦ ?_, fun heq v e ↦ ?_⟩
  · ext e
    rw [tailFluxOfW11_apply, hadj_apply e]
    have h := hkirch (net.tail e) e
    rwa [net.outgoingIncidence_tail, one_mul] at h
  · by_cases hve : v = net.tail e
    · subst hve
      rw [net.outgoingIncidence_tail, one_mul, ← tailFluxOfW11_apply net u hsum e, heq,
        hadj_apply e]
    · rw [net.outgoingIncidence_of_ne hve, zero_mul, net.weight_eq_zero_of_ne_tail v e hve,
        zero_mul]

end FlowDomain

/-! ### 5. Transport Operators `flowGenerator`, `unperturbedGenerator`, and Perturbation -/

section Operators

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Linear map `f ↦ ((c_e u_e)')_{e ∈ E} ∈ ℓ¹(E; L¹((0, 1)))` on `flowDomain net`. -/
def edgeDerivL1 : flowDomain net →ₗ[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 where
  toFun f := ⟨fun e ↦ TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)), by
    change Memℓp (fun e ↦ TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e))) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simpa using (summable_norm_w11_iff_summable_norm_gradient net (f : StateSpace net)
      (edgeW11 net f) (value_edgeW11 net f)).1 (summable_norm_edgeW11 net f)⟩
  map_add' f g := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net (f + g) e)) =
      TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) +
        TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net g e))
    rw [map_add, Pi.add_apply, w11Mul_add, ← TauCeti.W1p.gradientL_apply, map_add,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  map_smul' c f := by
    refine Subtype.ext (funext fun e ↦ ?_)
    change TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net (c • f) e)) =
      c • TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e))
    rw [map_smul, Pi.smul_apply, w11Mul_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply]

@[simp, grind =]
theorem edgeDerivL1_apply (f : flowDomain net) (e : net.Edge) :
    edgeDerivL1 net f e = TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) := rfl

/-- Unperturbed diagonal-transport partial linear operator `C` on `StateSpace net` with domain
`flowDomain net` and action `f ↦ (((c_e u_e)')_{e ∈ E}, (-k_v b_v)_{v ∈ B})`. -/
def unperturbedGenerator : StateSpace net →ₗ.[ℝ] StateSpace net where
  domain := flowDomain net
  toFun :=
    { toFun f := WithLp.toLp 1 (edgeDerivL1 net f, -rateBuf net f)
      map_add' f g := by
        rw [← WithLp.toLp_add]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (map_add _ f g)
            (by rw [Prod.snd_add]; dsimp only; rw [map_add, neg_add_rev]; abel))
      map_smul' c f := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (map_smul _ c f)
            (by rw [Prod.smul_snd]; dsimp only; rw [map_smul, smul_neg])) }

@[simp]
theorem unperturbedGenerator_domain : (unperturbedGenerator net).domain = flowDomain net := rfl

@[simp, grind =]
theorem unperturbedGenerator_apply (f : flowDomain net) :
    unperturbedGenerator net f = WithLp.toLp 1 (edgeDerivL1 net f, -rateBuf net f) := rfl

@[simp, grind =]
theorem unperturbedGenerator_fst_apply (f : flowDomain net) (e : net.Edge) :
    (unperturbedGenerator net f).ofLp.1 e =
      TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) := rfl

@[simp, grind =]
theorem unperturbedGenerator_snd_apply (f : flowDomain net) (v : net.Buf) :
    (unperturbedGenerator net f).ofLp.2 v = -net.rate v * (f : StateSpace net).ofLp.2 v := by
  have h : (unperturbedGenerator net f).ofLp.2 = -rateBuf net f := rfl
  rw [h, lp_neg_apply, rateBuf_apply]
  ring

/-- Buffer-inflow perturbation `A - C` on `StateSpace net` with domain `flowDomain net` and action
`f ↦ (0, ((Φ^+)_B (c_e(0) u_e(0)))_{v ∈ B})`. -/
def bufferInflowPerturbation : StateSpace net →ₗ.[ℝ] StateSpace net where
  domain := flowDomain net
  toFun :=
    { toFun f := WithLp.toLp 1 (0, net.inflowOpB (headFlux net f))
      map_add' f g := by
        rw [← WithLp.toLp_add]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (zero_add 0).symm
            (by rw [Prod.snd_add]; dsimp only; rw [map_add, map_add]))
      map_smul' c f := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (smul_zero c).symm
            (by rw [Prod.smul_snd]; dsimp only; rw [map_smul, map_smul])) }

@[simp]
theorem bufferInflowPerturbation_domain :
    (bufferInflowPerturbation net).domain = flowDomain net := rfl

@[simp, grind =]
theorem bufferInflowPerturbation_apply (f : flowDomain net) :
    bufferInflowPerturbation net f = WithLp.toLp 1 (0, net.inflowOpB (headFlux net f)) := rfl

@[simp, grind =]
theorem bufferInflowPerturbation_fst_apply (f : flowDomain net)
    (e : net.Edge) : (bufferInflowPerturbation net f).ofLp.1 e = 0 := rfl

@[grind =]
theorem bufferInflowPerturbation_snd_apply (f : flowDomain net)
    (v : net.Buf) :
    (bufferInflowPerturbation net f).ofLp.2 v =
      ∑' e : net.Edge,
        net.incomingIncidence v.1 e * (net.velZero e * evalZeroL (edgeW11 net f e)) := by
  have h : (bufferInflowPerturbation net f).ofLp.2 = net.inflowOpB (headFlux net f) := rfl
  rw [h, net.inflowOpB_apply]
  simp_rw [headFlux_apply]

/-- Full buffered network flow generator `A` on `StateSpace net` with domain `flowDomain net` and
action `f ↦ (((c_e u_e)')_{e ∈ E}, (-k_v b_v + ∑_e φ^+_{v, e} c_e(0) u_e(0))_{v ∈ B})`. -/
def flowGenerator : StateSpace net →ₗ.[ℝ] StateSpace net where
  domain := flowDomain net
  toFun :=
    { toFun f := WithLp.toLp 1 (edgeDerivL1 net f,
        -rateBuf net f + net.inflowOpB (headFlux net f))
      map_add' f g := by
        rw [← WithLp.toLp_add]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (map_add _ f g)
            (by rw [Prod.snd_add]; dsimp only; rw [map_add, map_add, map_add, neg_add_rev]; abel))
      map_smul' c f := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        exact congrArg (WithLp.toLp 1)
          (Prod.ext (map_smul _ c f) (by
            rw [Prod.smul_snd]; dsimp only
            rw [map_smul, map_smul, map_smul, smul_add, smul_neg])) }

@[simp]
theorem flowGenerator_domain : (flowGenerator net).domain = flowDomain net := rfl

@[simp, grind =]
theorem flowGenerator_apply (f : flowDomain net) :
    flowGenerator net f =
      WithLp.toLp 1 (edgeDerivL1 net f, -rateBuf net f + net.inflowOpB (headFlux net f)) := rfl

@[simp, grind =]
theorem flowGenerator_fst_apply (f : flowDomain net) (e : net.Edge) :
    (flowGenerator net f).ofLp.1 e =
      TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) := rfl

@[grind =]
theorem flowGenerator_snd_apply (f : flowDomain net) (v : net.Buf) :
    (flowGenerator net f).ofLp.2 v =
      -net.rate v * (f : StateSpace net).ofLp.2 v +
        ∑' e : net.Edge,
          net.incomingIncidence v.1 e * (net.velZero e * evalZeroL (edgeW11 net f e)) := by
  have h : (flowGenerator net f).ofLp.2 = -rateBuf net f + net.inflowOpB (headFlux net f) := rfl
  rw [h, lp_add_apply, lp_neg_apply, rateBuf_apply, net.inflowOpB_apply]
  simp_rw [headFlux_apply]
  ring

/-- Operator splitting `flowGenerator net = unperturbedGenerator net + bufferInflowPerturbation net`
as partial linear maps on `StateSpace net`. -/
theorem flowGenerator_eq_add :
    flowGenerator net = unperturbedGenerator net + bufferInflowPerturbation net := by
  refine LinearPMap.ext (by simp [LinearPMap.add_domain]) fun x hx hy ↦ ?_
  rw [LinearPMap.add_apply]
  change WithLp.toLp 1 (edgeDerivL1 net ⟨x, hx⟩,
      -rateBuf net ⟨x, hx⟩ + net.inflowOpB (headFlux net ⟨x, hx⟩)) =
    WithLp.toLp 1 (edgeDerivL1 net ⟨x, hy.1⟩, -rateBuf net ⟨x, hy.1⟩) +
      WithLp.toLp 1 (0, net.inflowOpB (headFlux net ⟨x, hy.2⟩))
  rw [← WithLp.toLp_add]
  exact congrArg (WithLp.toLp 1) (Prod.ext (add_zero _).symm rfl)

/-- Pointwise operator splitting `A f = C f + (A - C) f` for `f : flowDomain net`. -/
theorem flowGenerator_apply_eq_add (f : flowDomain net) :
    flowGenerator net f = unperturbedGenerator net f + bufferInflowPerturbation net f := by
  change WithLp.toLp 1 (edgeDerivL1 net f, -rateBuf net f + net.inflowOpB (headFlux net f)) =
    WithLp.toLp 1 (edgeDerivL1 net f, -rateBuf net f) +
      WithLp.toLp 1 (0, net.inflowOpB (headFlux net f))
  rw [← WithLp.toLp_add]
  exact congrArg (WithLp.toLp 1) (Prod.ext (add_zero _).symm rfl)

end Operators

/-! ### 6. Dispersivity of `unperturbedGenerator` and `flowGenerator`, and Mass Conservation -/

section DispersivityAndConservation

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private lemma aestronglyMeasurable_posIndicator (w : EdgeFuncSpace) :
    AEStronglyMeasurable (fun x : ℝ ↦ if 0 < w x then (1 : ℝ) else 0)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have heq : (fun x : ℝ ↦ if 0 < w x then (1 : ℝ) else 0) =
      ((Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) ∘ ⇑w := by
    ext x
    simp [Set.indicator]
  rw [heq]
  exact ((measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
    (Lp.aestronglyMeasurable w).aemeasurable).aestronglyMeasurable

private lemma integrable_mul_posIndicator (g w : EdgeFuncSpace) :
    Integrable (fun x : ℝ ↦ g x * (if 0 < w x then (1 : ℝ) else 0))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : Integrable (fun x : ℝ ↦ (if 0 < w x then (1 : ℝ) else 0) * g x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (L1.integrable_coeFn g).bdd_mul (c := 1) (aestronglyMeasurable_posIndicator w)
      (Eventually.of_forall fun x ↦ by split_ifs <;> simp)
  exact h1.congr (Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma norm_integral_mul_posIndicator_le (g w : EdgeFuncSpace) :
    ‖∫ x in Ioo (0 : ℝ) 1, g x * (if 0 < w x then (1 : ℝ) else 0)‖ ≤ ‖g‖ := by
  calc ‖∫ x in Ioo (0 : ℝ) 1, g x * (if 0 < w x then (1 : ℝ) else 0)‖
      ≤ ∫ x in Ioo (0 : ℝ) 1, ‖g x * (if 0 < w x then (1 : ℝ) else 0)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖g x‖ := by
        refine integral_mono_ae (integrable_mul_posIndicator g w).norm
          (L1.integrable_coeFn g).norm (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        split_ifs <;> simp
    _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm

private lemma summable_norm_integral_mul_posIndicator (g f : StateSpace net) :
    Summable (fun e : net.Edge ↦
      ‖∫ x in Ioo (0 : ℝ) 1,
        g.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ norm_integral_mul_posIndicator_le (g.ofLp.1 e) (f.ofLp.1 e))
    (summable_norm_lp_one_elem g.ofLp.1)

private lemma summable_norm_buf_mul_posIndicator (g f : StateSpace net) :
    Summable (fun v : net.Buf ↦
      ‖g.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ by split_ifs <;> simp)
    (summable_norm_lp_one_elem g.ofLp.2)

/-- Explicit positive-indicator duality functional `ψ_f ∈ X'` associated to `f : StateSpace net`,
pairing `g` with `(∑_e ∫_0^1 g_e 1_{[f_e > 0]}) + ∑_v g_v 1_{[b_v > 0]}`. -/
def signFunctional (f : StateSpace net) : StrongDual ℝ (StateSpace net) :=
  LinearMap.mkContinuous
    { toFun := fun g : StateSpace net ↦
        (∑' e : net.Edge,
          ∫ x in Ioo (0 : ℝ) 1,
            g.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)) +
        ∑' v : net.Buf, g.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)
      map_add' := fun g₁ g₂ ↦ by
        have h1 : (∑' e : net.Edge,
            ∫ x in Ioo (0 : ℝ) 1,
              (g₁ + g₂).ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)) =
            (∑' e : net.Edge,
              ∫ x in Ioo (0 : ℝ) 1,
                g₁.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)) +
            ∑' e : net.Edge,
              ∫ x in Ioo (0 : ℝ) 1,
                g₂.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0) := by
          rw [← (summable_norm_integral_mul_posIndicator net g₁ f).of_norm.tsum_add
            (summable_norm_integral_mul_posIndicator net g₂ f).of_norm]
          refine tsum_congr fun e ↦ ?_
          rw [← integral_add (integrable_mul_posIndicator (g₁.ofLp.1 e) (f.ofLp.1 e))
            (integrable_mul_posIndicator (g₂.ofLp.1 e) (f.ofLp.1 e))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (g₁.ofLp.1 e) (g₂.ofLp.1 e)] with x hx
          change (g₁.ofLp.1 e + g₂.ofLp.1 e) x * _ = _
          rw [hx, Pi.add_apply, add_mul]
        have h2 : (∑' v : net.Buf,
            (g₁ + g₂).ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)) =
            (∑' v : net.Buf, g₁.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)) +
            ∑' v : net.Buf, g₂.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0) := by
          rw [← (summable_norm_buf_mul_posIndicator net g₁ f).of_norm.tsum_add
            (summable_norm_buf_mul_posIndicator net g₂ f).of_norm]
          exact tsum_congr fun v ↦ add_mul (g₁.ofLp.2 v) (g₂.ofLp.2 v) _
        dsimp only
        rw [h1, h2]
        abel
      map_smul' := fun c g ↦ by
        have h1 : (∑' e : net.Edge,
            ∫ x in Ioo (0 : ℝ) 1,
              (c • g).ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)) =
            c * ∑' e : net.Edge,
              ∫ x in Ioo (0 : ℝ) 1,
                g.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun e ↦ ?_
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c (g.ofLp.1 e)] with x hx
          change (c • g.ofLp.1 e) x * _ = _
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        have h2 : (∑' v : net.Buf,
            (c • g).ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)) =
            c * ∑' v : net.Buf, g.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0) := by
          rw [← tsum_mul_left]
          exact tsum_congr fun v ↦ mul_assoc c (g.ofLp.2 v) _
        dsimp only
        rw [RingHom.id_apply, smul_eq_mul, h1, h2, mul_add] }
    1
    fun g ↦ by
      rw [one_mul, norm_stateSpace_eq]
      have h1 : ‖∑' e : net.Edge,
          ∫ x in Ioo (0 : ℝ) 1,
            g.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)‖ ≤
          ∑' e : net.Edge, ‖g.ofLp.1 e‖ :=
        (norm_tsum_le_tsum_norm (summable_norm_integral_mul_posIndicator net g f)).trans
          ((summable_norm_integral_mul_posIndicator net g f).tsum_le_tsum
            (fun e ↦ norm_integral_mul_posIndicator_le (g.ofLp.1 e) (f.ofLp.1 e))
            (summable_norm_lp_one_elem g.ofLp.1))
      have h2 : ‖∑' v : net.Buf, g.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0)‖ ≤
          ∑' v : net.Buf, |g.ofLp.2 v| :=
        (norm_tsum_le_tsum_norm (summable_norm_buf_mul_posIndicator net g f)).trans
          ((summable_norm_buf_mul_posIndicator net g f).tsum_le_tsum
            (fun v ↦ by split_ifs <;> simp)
            (by simpa only [Real.norm_eq_abs] using summable_norm_lp_one_elem g.ofLp.2))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

@[simp, grind =]
theorem signFunctional_apply (f g : StateSpace net) :
    signFunctional net f g =
      (∑' e : net.Edge,
        ∫ x in Ioo (0 : ℝ) 1,
          g.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0)) +
      ∑' v : net.Buf, g.ofLp.2 v * (if 0 < f.ofLp.2 v then (1 : ℝ) else 0) := rfl

/-- For every `f : StateSpace net`, `signFunctional net f` belongs to the positive duality set
`posDualitySet f`. -/
theorem signFunctional_mem_posDualitySet (f : StateSpace net) :
    signFunctional net f ∈ posDualitySet f := by
  refine ⟨fun g hg ↦ ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _, ?_⟩
  · have hg' : (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1) ≤ g.ofLp := hg
    rw [signFunctional_apply]
    refine add_nonneg (tsum_nonneg fun e ↦ ?_) (tsum_nonneg fun v ↦ ?_)
    · refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_nonneg (g.ofLp.1 e)).2 (hg'.1 e)] with x hgx
      exact mul_nonneg hgx (by split_ifs <;> norm_num)
    · exact mul_nonneg (hg'.2 v) (by split_ifs <;> norm_num)
  · rw [signFunctional_apply, norm_stateSpace_eq f⁺]
    have hfpos_fst : ∀ e : net.Edge, (f⁺).ofLp.1 e = (f.ofLp.1 e)⁺ := by
      intro e
      change (f.ofLp.1)⁺ e = (f.ofLp.1 e)⁺
      exact lp.posPart_apply f.ofLp.1 e
    have hfpos_snd : ∀ v : net.Buf, (f⁺).ofLp.2 v = max (f.ofLp.2 v) 0 := by
      intro v
      change (f.ofLp.2)⁺ v = max (f.ofLp.2 v) 0
      rw [lp.posPart_apply, posPart_def]
    congr 1
    · refine tsum_congr fun e ↦ ?_
      rw [hfpos_fst e, L1.norm_eq_integral_of_nonneg (posPart_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sup (f.ofLp.1 e) 0,
        Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1))] with x hsup hzero
      rw [posPart_def, hsup, Pi.sup_apply, hzero, Pi.zero_apply]
      change f.ofLp.1 e x * (if 0 < f.ofLp.1 e x then (1 : ℝ) else 0) = max (f.ofLp.1 e x) 0
      by_cases hx : 0 < f.ofLp.1 e x
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim, mul_one, max_eq_left hx.le]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hx hp).elim, mul_zero, max_eq_right (not_lt.mp hx)]
    · refine tsum_congr fun v ↦ ?_
      rw [hfpos_snd v, abs_of_nonneg (le_max_right _ _)]
      by_cases hv : 0 < f.ofLp.2 v
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv).elim, mul_one, max_eq_left hv.le]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hv hp).elim, mul_zero, max_eq_right (not_lt.mp hv)]

/-- Sharp Stampacchia dissipation estimate for `unperturbedGenerator net`:
`⟨C f, ψ_f⟩ ≤ - ∑'_{v ∈ B} ((Φ^+)_B (headFlux net f)⁺)_v` for every `f : flowDomain net`. -/
theorem signFunctional_unperturbedGenerator_le (f : flowDomain net) :
    signFunctional net (f : StateSpace net) (unperturbedGenerator net f) ≤
      -∑' v : net.Buf, net.inflowOpB (headFlux net f)⁺ v := by
  let u := edgeW11 net f
  have hedge : ∀ e : net.Edge,
      ∫ x in Ioo (0 : ℝ) 1,
        (unperturbedGenerator net f).ofLp.1 e x *
          (if 0 < (f : StateSpace net).ofLp.1 e x then (1 : ℝ) else 0) =
        (tailFlux net f)⁺ e - (headFlux net f)⁺ e := by
    intro e
    have hval_eq : (f : StateSpace net).ofLp.1 e = TauCeti.W1p.value (u e) :=
      (value_edgeW11 net f e).symm
    have hval_coe : ∀ x : ℝ, (f : StateSpace net).ofLp.1 e x =
        (TauCeti.W1p.value (u e) : EdgeFuncSpace) x :=
      fun x ↦ congrArg (fun h : EdgeFuncSpace ↦ h x) hval_eq
    simp_rw [unperturbedGenerator_fst_apply, hval_coe]
    rw [integral_gradient_w11Mul_mul_pos_indicator (net.vel e) (u e) (vel_w11Rep_pos net e),
      evalOneL_vel, evalZeroL_vel, lp_real_posPart_apply, lp_real_posPart_apply,
      tailFlux_apply, headFlux_apply]
  have hbuf_term : ∀ v : net.Buf,
      (unperturbedGenerator net f).ofLp.2 v *
        (if 0 < (f : StateSpace net).ofLp.2 v then (1 : ℝ) else 0) =
        (-(rateBuf net f)⁺) v := by
    intro v
    rw [unperturbedGenerator_snd_apply, lp_neg_apply, lp_real_posPart_apply, rateBuf_apply]
    have hpos_iff : 0 < (f : StateSpace net).ofLp.2 v ↔
        0 < net.rate v * (f : StateSpace net).ofLp.2 v :=
      (mul_pos_iff_of_pos_left (net.rate_pos v)).symm
    by_cases hv : 0 < (f : StateSpace net).ofLp.2 v
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv).elim, mul_one,
        max_eq_left (hpos_iff.mp hv).le]
      ring
    · rw [ite_eq_right_iff.mpr fun hp ↦ (hv hp).elim, mul_zero,
        max_eq_right (not_lt.mp fun hp ↦ hv (hpos_iff.mpr hp)), neg_zero]
  rw [signFunctional_apply]
  simp_rw [hedge, ← lp_sub_apply (tailFlux net f)⁺ (headFlux net f)⁺, hbuf_term]
  rw [tsum_real_lp_one_sub, tsum_real_lp_one_neg]
  have htail_pos_le : (tailFlux net f)⁺ ≤
      net.adjOpNB (headFlux net f)⁺ + net.adjOpB (rateBuf net f)⁺ := by
    refine sup_le ?_ (add_nonneg (net.adjOpNB_nonneg (posPart_nonneg _))
      (net.adjOpB_nonneg (posPart_nonneg _)))
    rw [tailFlux_eq net f]
    exact add_le_add
      ((IsPositiveOperator.monotone fun _ hx ↦ net.adjOpNB_nonneg hx) (le_posPart _))
      ((IsPositiveOperator.monotone fun _ hx ↦ net.adjOpB_nonneg hx) (le_posPart _))
  have htail_sum_le : (∑' e : net.Edge, (tailFlux net f)⁺ e) ≤
      (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
        ∑' v : net.Buf, (rateBuf net f)⁺ v := by
    calc (∑' e : net.Edge, (tailFlux net f)⁺ e)
        ≤ ∑' e : net.Edge, (net.adjOpNB (headFlux net f)⁺ + net.adjOpB (rateBuf net f)⁺) e :=
          (summable_real_lp_one _).tsum_le_tsum (fun e ↦ htail_pos_le e) (summable_real_lp_one _)
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
            ∑' e : net.Edge, net.adjOpB (rateBuf net f)⁺ e := tsum_real_lp_one_add _ _
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
            ∑' v : net.Buf, (rateBuf net f)⁺ v := by
          rw [tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOpB (fun hx ↦ net.adjOpB_nonneg hx)
            (fun hx ↦ net.norm_adjOpB_eq_of_nonneg hx)]
  have hhead_decomp : (∑' e : net.Edge, (headFlux net f)⁺ e) =
      (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
        ∑' v : net.Buf, net.inflowOpB (headFlux net f)⁺ v := by
    calc (∑' e : net.Edge, (headFlux net f)⁺ e)
        = ∑' e : net.Edge, net.adjOp (headFlux net f)⁺ e :=
          (tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOp (fun hx ↦ net.adjOp_nonneg hx)
            (fun hx ↦ net.norm_adjOp_eq_of_nonneg hx) _).symm
      _ = ∑' e : net.Edge,
            (net.adjOpNB (headFlux net f)⁺ +
              net.adjOpB (net.inflowOpB (headFlux net f)⁺)) e := by
          rw [net.adjOp_eq_add_comp]; rfl
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
            ∑' e : net.Edge, net.adjOpB (net.inflowOpB (headFlux net f)⁺) e :=
          tsum_real_lp_one_add _ _
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f)⁺ e) +
            ∑' v : net.Buf, net.inflowOpB (headFlux net f)⁺ v := by
          rw [tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOpB (fun hx ↦ net.adjOpB_nonneg hx)
            (fun hx ↦ net.norm_adjOpB_eq_of_nonneg hx)]
  linarith

/-- Upper bound `⟨(A - C) f, ψ_f⟩ ≤ ∑'_{v ∈ B} ((Φ^+)_B (headFlux net f)⁺)_v` on the buffer-inflow
perturbation against `signFunctional`. -/
theorem signFunctional_bufferInflowPerturbation_le (f : flowDomain net) :
    signFunctional net (f : StateSpace net) (bufferInflowPerturbation net f) ≤
      ∑' v : net.Buf, net.inflowOpB (headFlux net f)⁺ v := by
  rw [signFunctional_apply]
  have hzero : (∑' e : net.Edge,
      ∫ x in Ioo (0 : ℝ) 1,
        (bufferInflowPerturbation net f).ofLp.1 e x *
          (if 0 < (f : StateSpace net).ofLp.1 e x then (1 : ℝ) else 0)) = 0 := by
    refine (tsum_congr fun e ↦ ?_).trans tsum_zero
    rw [bufferInflowPerturbation_fst_apply]
    refine (integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ)) ?_).trans (by simp)
    filter_upwards [Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    change (0 : EdgeFuncSpace) x * _ = 0
    rw [hx, Pi.zero_apply, zero_mul]
  rw [hzero, zero_add]
  refine (summable_norm_buf_mul_posIndicator net (bufferInflowPerturbation net f)
    (f : StateSpace net)).of_norm.tsum_le_tsum (fun v ↦ ?_)
    (summable_real_lp_one (net.inflowOpB (headFlux net f)⁺))
  have hle_pos : net.inflowOpB (headFlux net f) v ≤ net.inflowOpB (headFlux net f)⁺ v :=
    (IsPositiveOperator.monotone fun _ hx ↦ net.inflowOpB_nonneg hx) (le_posPart _) v
  have hnonneg : 0 ≤ net.inflowOpB (headFlux net f)⁺ v :=
    net.inflowOpB_nonneg (posPart_nonneg _) v
  have hb_snd : (bufferInflowPerturbation net f).ofLp.2 = net.inflowOpB (headFlux net f) := rfl
  rw [hb_snd]
  split_ifs
  · rw [mul_one]; exact hle_pos
  · rw [mul_zero]; exact hnonneg

/-- The unperturbed transport operator `unperturbedGenerator net` (`C`) is dispersive on
`StateSpace net`. -/
theorem isDispersive_unperturbedGenerator : IsDispersive (unperturbedGenerator net) := by
  intro f
  let f' : flowDomain net := ⟨f.1, f.2⟩
  refine ⟨signFunctional net (f : StateSpace net),
    signFunctional_mem_posDualitySet net (f : StateSpace net), ?_⟩
  have hnonneg : 0 ≤ ∑' v : net.Buf, net.inflowOpB (headFlux net f')⁺ v :=
    tsum_nonneg fun v ↦ net.inflowOpB_nonneg (posPart_nonneg _) v
  have hle : signFunctional net (f : StateSpace net) (unperturbedGenerator net f) ≤
      -∑' v : net.Buf, net.inflowOpB (headFlux net f')⁺ v :=
    signFunctional_unperturbedGenerator_le net f'
  linarith

/-- Nonpositivity `⟨A f, ψ_f⟩ ≤ 0` of `flowGenerator net` against `signFunctional net f`. -/
theorem signFunctional_flowGenerator_nonpos (f : flowDomain net) :
    signFunctional net (f : StateSpace net) (flowGenerator net f) ≤ 0 := by
  rw [flowGenerator_apply_eq_add net f, map_add]
  linarith [signFunctional_unperturbedGenerator_le net f,
    signFunctional_bufferInflowPerturbation_le net f]

/-- The full buffered network flow operator `flowGenerator net` (`A`) is dispersive on
`StateSpace net` for every `net : BufferedNetwork V` (finite or infinite buffers, bounded or
unbounded release rates). -/
theorem isDispersive_flowGenerator : IsDispersive (flowGenerator net) :=
  fun f ↦ ⟨signFunctional net (f : StateSpace net),
    signFunctional_mem_posDualitySet net (f : StateSpace net),
    signFunctional_flowGenerator_nonpos net ⟨f.1, f.2⟩⟩

private lemma summable_norm_edge_integral (g : StateSpace net) :
    Summable (fun e : net.Edge ↦ ‖∫ x in Ioo (0 : ℝ) 1, g.ofLp.1 e x‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun e ↦ (norm_integral_le_integral_norm _).trans_eq
      (L1.norm_eq_integral_norm (g.ofLp.1 e)).symm)
    (summable_norm_lp_one_elem g.ofLp.1)

/-- Explicit evaluation of the canonical `AL` order-unit functional `NormedSpace.alNormFunctional`
(`𝟏 ∈ X'`) on `StateSpace net`:
`⟨g, 𝟏⟩ = (∑'_{e ∈ E} ∫_0^1 g_e(x) dx) + ∑'_{v ∈ B} g_v`. -/
theorem alNormFunctional_stateSpace_apply (g : StateSpace net) :
    NormedSpace.alNormFunctional g =
      (∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, g.ofLp.1 e x) +
        ∑' v : net.Buf, g.ofLp.2 v := by
  have hcone : ∀ {h : StateSpace net}, 0 ≤ h →
      ‖h‖ = (∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, h.ofLp.1 e x) +
        ∑' v : net.Buf, h.ofLp.2 v := by
    intro h hh
    have hh' : (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1) ≤ h.ofLp := hh
    rw [norm_stateSpace_eq h]
    congr 1
    · exact tsum_congr fun e ↦ L1.norm_eq_integral_of_nonneg (hh'.1 e)
    · exact tsum_congr fun v ↦ abs_of_nonneg (hh'.2 v)
  have hedge_sub : (∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, g.ofLp.1 e x) =
      (∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, (g⁺).ofLp.1 e x) -
        ∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, (g⁻).ofLp.1 e x := by
    rw [← (summable_norm_edge_integral net g⁺).of_norm.tsum_sub
      (summable_norm_edge_integral net g⁻).of_norm]
    refine tsum_congr fun e ↦ ?_
    rw [← integral_sub (L1.integrable_coeFn ((g⁺).ofLp.1 e))
      (L1.integrable_coeFn ((g⁻).ofLp.1 e))]
    refine integral_congr_ae ?_
    have heq_e : g.ofLp.1 e = (g⁺).ofLp.1 e - (g⁻).ofLp.1 e := by
      conv_lhs => rw [← posPart_sub_negPart g]
      rfl
    filter_upwards [Lp.coeFn_sub ((g⁺).ofLp.1 e) ((g⁻).ofLp.1 e)] with x hx
    rw [heq_e, hx, Pi.sub_apply]
  have hbuf_sub : (∑' v : net.Buf, g.ofLp.2 v) =
      (∑' v : net.Buf, (g⁺).ofLp.2 v) - ∑' v : net.Buf, (g⁻).ofLp.2 v := by
    have heq_b : g.ofLp.2 = (g⁺).ofLp.2 - (g⁻).ofLp.2 := by
      conv_lhs => rw [← posPart_sub_negPart g]
      rfl
    rw [heq_b, tsum_real_lp_one_sub]
  rw [NormedSpace.alNormFunctional_apply, hcone (posPart_nonneg g), hcone (negPart_nonneg g),
    hedge_sub, hbuf_sub]
  ring

/-- Mass conservation (`𝟏 ∈ ker A'`): `NormedSpace.alNormFunctional (flowGenerator net f) = 0` for
every `f : (flowGenerator net).domain`. -/
theorem alNormFunctional_flowGenerator_eq_zero (f : (flowGenerator net).domain) :
    NormedSpace.alNormFunctional (flowGenerator net f) = 0 := by
  let f' : flowDomain net := ⟨f.1, f.2⟩
  change NormedSpace.alNormFunctional (flowGenerator net f') = 0
  rw [alNormFunctional_stateSpace_apply]
  have hedge_ftc : (∑' e : net.Edge, ∫ x in Ioo (0 : ℝ) 1, (flowGenerator net f').ofLp.1 e x) =
      (∑' e : net.Edge, tailFlux net f' e) - ∑' e : net.Edge, headFlux net f' e := by
    rw [← tsum_real_lp_one_sub]
    refine tsum_congr fun e ↦ ?_
    rw [flowGenerator_fst_apply, integral_gradient_eq_evalOne_sub_evalZero,
      evalOneL_w11Mul, evalZeroL_w11Mul, evalOneL_vel, evalZeroL_vel,
      lp_sub_apply, tailFlux_apply, headFlux_apply]
  have htail_sum : (∑' e : net.Edge, tailFlux net f' e) =
      (∑' e : net.Edge, net.adjOpNB (headFlux net f') e) +
        ∑' v : net.Buf, rateBuf net f' v := by
    rw [tailFlux_eq net f', tsum_real_lp_one_add,
      tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOpB (fun hx ↦ net.adjOpB_nonneg hx)
        (fun hx ↦ net.norm_adjOpB_eq_of_nonneg hx)]
  have hhead_sum : (∑' e : net.Edge, headFlux net f' e) =
      (∑' e : net.Edge, net.adjOpNB (headFlux net f') e) +
        ∑' v : net.Buf, net.inflowOpB (headFlux net f') v := by
    calc (∑' e : net.Edge, headFlux net f' e)
        = ∑' e : net.Edge, net.adjOp (headFlux net f') e :=
          (tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOp (fun hx ↦ net.adjOp_nonneg hx)
            (fun hx ↦ net.norm_adjOp_eq_of_nonneg hx) _).symm
      _ = ∑' e : net.Edge,
            (net.adjOpNB (headFlux net f') +
              net.adjOpB (net.inflowOpB (headFlux net f'))) e := by
          rw [net.adjOp_eq_add_comp]; rfl
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f') e) +
            ∑' e : net.Edge, net.adjOpB (net.inflowOpB (headFlux net f')) e :=
          tsum_real_lp_one_add _ _
      _ = (∑' e : net.Edge, net.adjOpNB (headFlux net f') e) +
            ∑' v : net.Buf, net.inflowOpB (headFlux net f') v := by
          rw [tsum_apply_eq_tsum_of_norm_eq_on_nonneg net.adjOpB (fun hx ↦ net.adjOpB_nonneg hx)
            (fun hx ↦ net.norm_adjOpB_eq_of_nonneg hx)]
  have hbuf_sum : (∑' v : net.Buf, (flowGenerator net f').ofLp.2 v) =
      -(∑' v : net.Buf, rateBuf net f' v) + ∑' v : net.Buf, net.inflowOpB (headFlux net f') v := by
    have h : (flowGenerator net f').ofLp.2 = -rateBuf net f' + net.inflowOpB (headFlux net f') :=
      rfl
    rw [h, tsum_real_lp_one_add, tsum_real_lp_one_neg]
  rw [hedge_ftc, htail_sum, hhead_sum, hbuf_sum]
  ring

end DispersivityAndConservation

end Papers.arxiv_2404_14090

end
