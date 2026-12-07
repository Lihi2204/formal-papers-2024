module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2409_19380.Discretization
public import Papers.arxiv_2409_19380.KabschUmeyama

/-!
# FFT-Accelerated Successive Kabsch–Umeyama Alignment for Closed Curves in $\mathbb{R}^d$

This module formalizes under standard Lean axioms the Discrete / Fast Fourier Transform
(DFT/FFT) formulation of successive optimal rotation computations across all starting points of a
closed curve in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **Continuous shifted rotational alignment energy**: `shiftedRotEnergy` measuring the $L^2$
   mismatch `∫_0^1 ‖q₁(t) - R q₂(t₀ + t)‖^2 dt` across starting-point shifts `t₀ ∈ ℝ` and
   orthogonal transformations `R`, its reduction to `rotEnergy`, periodicity in `t₀` for
   `1`-periodic `q₂`, and cross-covariance trace expansion.
2. **Uniform closed-curve indexing, cyclic nodal shifts, and discretized energy**: cyclic nodal
   shifts `shiftedClosedNodes` (`q_2^{m ⊕ l}`) on uniform `(L + 1)`-node partitions (`L ≥ 1`),
   endpoint closure, exact sampling agreement with `1`-periodic functions on `[0, 1]`, cyclic sum
   invariance, the uniform closed-curve rotational energy `discrShiftedRotEnergy`, and its exact
   agreement with the trapezoidal `discrRotEnergy` when `q₁` is closed.
3. **Shifted cross-covariance matrices and trace identities**: unscaled shifted cross-covariances
   `fftCrossCov` (`A(m)`), inner-product trace identity `sum_inner_shiftedClosedNodes_eq_trace`,
   shift-uniform quadratic norm decomposition `discrShiftedRotEnergy_eq_sub_two_div_trace`,
   fixed-shift and joint `(m, R)` variational equivalences over `SO(d)`, and `1 / L` scaling
   relation `discrCrossCov_uniform_eq_smul_fftCrossCov` against `discrCrossCov`.
4. **Time-reversed coordinates and the cyclic DFT convolution theorem**: reversed coordinate
   vectors `revCoordSeq` (`q̂_{1k}`) and `coordSeq` (`q_{2j}`), their `ZMod L` lifts `revCoordZMod`
   and `coordZMod`, negation reindexing under closedness of `q₁`, the exact DFT convolution theorem
   `invDFT_dft_revCoordZMod_mul_dft_coordZMod` expressing all `A_{kj}(m)` via
   `ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))`, and a concrete
   `L = 2` (`N = 3`) counterexample witnessing sharpness of the closed-curve hypothesis.
5. **Top-`itop` selection, the `KU2` algorithm (`kabschUmeyamaFFT`), and sequential `KU`
   equivalence**: deterministic descending-score selection `selectTopCouples` with tail dominance,
   head global optimality, and positive-scaling invariance; `fftCrossCovDFT`, `ku2AtShift`, and
   `kabschUmeyamaFFT`; dimension `d = 1` specialization (`R = 1`); exact trace, energy, and
   selected-shift agreement with sequential `kabschUmeyama`; joint global minimization over
   `K_idx × SO(d)`; and a non-degenerate 3D closed-polygon recovery witness on `L = 4` (`N = 5`).

## Main declarations

* **Continuous shifted rotational energy**:
  `shiftedRotEnergy`, `shiftedRotEnergy_def`, `shiftedRotEnergy_eq_rotEnergy`,
  `shiftedRotEnergy_zero_shift`, `shiftedRotEnergy_periodic_add_one`, `shiftedRotEnergy_eq_trace`.
* **Cyclic nodal shifts and uniform closed-curve discretized energy**:
  `shiftedClosedNodes`, `shiftedClosedNodes_def`, `shiftedClosedNodes_apply`,
  `shiftedClosedNodes_closed_endpoints`, `shiftedClosedNodes_zero`,
  `shiftedClosedNodes_eq_periodic_sample`, `sum_shiftedClosedNodes_eq`,
  `discrShiftedRotEnergy`, `discrShiftedRotEnergy_def`,
  `discrShiftedRotEnergy_eq_discrRotEnergy`.
* **Shifted cross-covariances and trace equivalences**:
  `fftCrossCov`, `fftCrossCov_def`, `fftCrossCov_apply`, `sum_inner_shiftedClosedNodes_eq_trace`,
  `discrShiftedRotEnergy_eq_sub_two_div_trace`,
  `minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace`,
  `jointly_minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace`,
  `discrCrossCov_uniform_eq_smul_fftCrossCov`.
* **Time-reversed coordinates and cyclic DFT convolution**:
  `revCoordSeq`, `revCoordSeq_def`, `revCoordSeq_apply`, `coordSeq`, `coordSeq_def`,
  `coordSeq_apply`, `revCoordZMod`, `revCoordZMod_def`, `revCoordZMod_apply`, `coordZMod`,
  `coordZMod_def`, `coordZMod_apply`, `revCoordZMod_eq_neg_val`,
  `cyclicConv_revCoordZMod_coordZMod`, `invDFT_dft_revCoordZMod_mul_dft_coordZMod`,
  `re_invDFT_dft_revCoordZMod_mul_dft_coordZMod`, `im_invDFT_dft_revCoordZMod_mul_dft_coordZMod`,
  `nonclosedWitnessQ₁`, `nonclosedWitnessQ₁_def`, `nonclosedWitnessQ₂`, `nonclosedWitnessQ₂_def`,
  `re_invDFT_ne_fftCrossCov_of_nonclosed_fin_two`.
* **Top-`itop` selection, `KU2` (`kabschUmeyamaFFT`), and 3D recovery witness**:
  `topCoupleLE`, `topCoupleLE_def`, `sortTopCouples`, `sortTopCouples_def`,
  `selectTopCouples`, `selectTopCouples_def`, `score_le_of_mem_selectTopCouples_of_mem_drop`,
  `head_selectTopCouples_maximizes_score`, `map_fst_selectTopCouples_pos_scale`,
  `fftCrossCovDFT`, `fftCrossCovDFT_def`, `fftCrossCovDFT_apply`, `fftCrossCovDFT_eq_fftCrossCov`,
  `ku2AtShift`, `ku2AtShift_def`, `ku2AtShift_snd`, `kabschUmeyamaFFT`, `kabschUmeyamaFFT_def`,
  `kabschUmeyamaFFT_snd_eq_one_fin_one`, `kabschUmeyama_snd_eq_div_ku2AtShift_snd`,
  `discrRotEnergy_ku2AtShift_eq_kabschUmeyama`,
  `kabschUmeyamaFFT_shifts_eq_sequential_kabschUmeyama`,
  `kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy`,
  `closedPolygon3DQ₂`, `closedPolygon3DQ₂_def`, `closedPolygon3DRot`, `closedPolygon3DRot_def`,
  `closedPolygon3DQ₁`, `closedPolygon3DQ₁_def`, `kabschUmeyamaFFT_recovers_closedPolygon3D`.

## Source correspondence

`paperesdistd.tex` (arXiv:2409.19380v1), Section 5 (lines 1232–1407)
and Procedure 2 top-`itop` selection (Section 4, lines 1187–1190):
* Continuous shifted alignment energy Equation (12) (lines 1251–1256):
  `shiftedRotEnergy`, `shiftedRotEnergy_eq_rotEnergy`, `shiftedRotEnergy_zero_shift`,
  `shiftedRotEnergy_eq_trace`.
* Closed-curve hypothesis remark (line 1243) and sharpness:
  `revCoordZMod_eq_neg_val`, `re_invDFT_ne_fftCrossCov_of_nonclosed_fin_two`.
* Uniform partition shifts $q_2^{m \oplus l} = q_2(t_m + t_l)$ and closed-curve discretized energy
  Equation (13) (lines 1258–1308): `shiftedClosedNodes`, `shiftedClosedNodes_zero`,
  `shiftedClosedNodes_closed_endpoints`, `shiftedClosedNodes_eq_periodic_sample`,
  `discrShiftedRotEnergy`, `discrShiftedRotEnergy_eq_discrRotEnergy`.
* Shifted cross-covariance matrices $A(m)$ Equation (14) and trace identity
  Equation (15) (lines 1309–1325): `fftCrossCov`,
  `sum_inner_shiftedClosedNodes_eq_trace`, `discrShiftedRotEnergy_eq_sub_two_div_trace`,
  `minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace`,
  `jointly_minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace`,
  `discrCrossCov_uniform_eq_smul_fftCrossCov`.
* Reversed coordinate sequences $\hat{q}_{1k}$ and cyclic DFT convolution identity
  (lines 1269, 1327–1348, 1367–1373): `revCoordSeq`, `coordSeq`, `revCoordZMod`, `coordZMod`,
  `cyclicConv_revCoordZMod_coordZMod`, `invDFT_dft_revCoordZMod_mul_dft_coordZMod`,
  `re_invDFT_dft_revCoordZMod_mul_dft_coordZMod`, `im_invDFT_dft_revCoordZMod_mul_dft_coordZMod`.
* Algorithm `KU2` (`kabschUmeyamaFFT`), top-`itop` tracking, `d = 1` remark, and equivalence with
  sequential `KU` in Procedure 2 / Procedure 3 (lines 1187–1190, 1359–1407):
  `selectTopCouples`, `fftCrossCovDFT`, `ku2AtShift`, `kabschUmeyamaFFT`,
  `kabschUmeyamaFFT_snd_eq_one_fin_one`, `kabschUmeyama_snd_eq_div_ku2AtShift_snd`,
  `discrRotEnergy_ku2AtShift_eq_kabschUmeyama`,
  `kabschUmeyamaFFT_shifts_eq_sequential_kabschUmeyama`,
  `kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2409_19380

/-! ### 1. Continuous Shifted Rotational Alignment Energy -/

/-- Continuous shifted rigid-rotation alignment energy
`∫_0^1 ‖q₁(t) - R q₂(t₀ + t)‖^2 dt` at starting-point shift `t₀` and matrix `R`. -/
@[expose] def shiftedRotEnergy {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖q₁ t - Matrix.toEuclideanLin R (q₂ (t₀ + t))‖ ^ 2

/-- Definitional unfolding of `shiftedRotEnergy`. -/
theorem shiftedRotEnergy_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    shiftedRotEnergy q₁ q₂ t₀ R =
      ∫ t in (0 : ℝ)..1, ‖q₁ t - Matrix.toEuclideanLin R (q₂ (t₀ + t))‖ ^ 2 := rfl

/-- Identification of `shiftedRotEnergy q₁ q₂ t₀ R` with `rotEnergy` applied to the shifted second
curve `t ↦ q₂ (t₀ + t)`. -/
theorem shiftedRotEnergy_eq_rotEnergy {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    shiftedRotEnergy q₁ q₂ t₀ R = rotEnergy q₁ (fun t ↦ q₂ (t₀ + t)) R := rfl

/-- At zero starting-point shift `t₀ = 0`, `shiftedRotEnergy` reduces to `rotEnergy`. -/
@[simp, grind =]
theorem shiftedRotEnergy_zero_shift {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (R : Matrix (Fin d) (Fin d) ℝ) :
    shiftedRotEnergy q₁ q₂ 0 R = rotEnergy q₁ q₂ R := by
  simp [shiftedRotEnergy_eq_rotEnergy]

/-- Nonnegativity of `shiftedRotEnergy`. -/
theorem shiftedRotEnergy_nonneg {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ shiftedRotEnergy q₁ q₂ t₀ R := by
  rw [shiftedRotEnergy_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Periodicity of `shiftedRotEnergy` in the starting-point shift `t₀` whenever `q₂` is
`1`-periodic. -/
theorem shiftedRotEnergy_periodic_add_one {d : ℕ} (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    {q₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hq₂ : Function.Periodic q₂ 1)
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    shiftedRotEnergy q₁ q₂ (t₀ + 1) R = shiftedRotEnergy q₁ q₂ t₀ R := by
  have hshift : (fun t ↦ q₂ ((t₀ + 1) + t)) = fun t ↦ q₂ (t₀ + t) := by
    funext t
    have hadd : (t₀ + 1) + t = (t₀ + t) + 1 := by ring
    rw [hadd, hq₂ (t₀ + t)]
  rw [shiftedRotEnergy_eq_rotEnergy, shiftedRotEnergy_eq_rotEnergy, hshift]

/-- Cross-covariance trace expansion of `shiftedRotEnergy` for orthogonal matrices `R ∈ O(d)` when
`q₁` and the shifted profile `t ↦ q₂ (t₀ + t)` belong to `L^2([0, 1])`. -/
theorem shiftedRotEnergy_eq_trace {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp (fun t ↦ q₂ (t₀ + t)) 2 (volume.restrict (Icc 0 1)))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    shiftedRotEnergy q₁ q₂ t₀ R =
      (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) + (∫ t in (0 : ℝ)..1, ‖q₂ (t₀ + t)‖ ^ 2) -
        2 * (R * (contCrossCov q₁ (fun t ↦ q₂ (t₀ + t)))ᵀ).trace := by
  rw [shiftedRotEnergy_eq_rotEnergy, rotEnergy_eq_trace hq₁ hq₂ hR]

/-! ### 2. Uniform Closed-Curve Indexing, Cyclic Shifts, and Discretized Energy -/

private lemma finZModEquiv_left_inv {L : ℕ} [NeZero L] (l : Fin L) :
    (⟨((l.1 : ZMod L)).val, ((l.1 : ZMod L)).val_lt⟩ : Fin L) = l := by
  ext
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt l.2]

private lemma finZModEquiv_right_inv {L : ℕ} [NeZero L] (z : ZMod L) :
    ((⟨z.val, z.val_lt⟩ : Fin L).1 : ZMod L) = z :=
  ZMod.natCast_zmod_val z

private def finZModEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun l := (l.1 : ZMod L)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv := finZModEquiv_left_inv
  right_inv := finZModEquiv_right_inv

private def cyclicShiftEquiv {L : ℕ} [NeZero L] (m : Fin L) : Fin L ≃ Fin L :=
  (finZModEquiv L).trans ((Equiv.addLeft (m.1 : ZMod L)).trans (finZModEquiv L).symm)

private lemma cyclicShiftEquiv_val {L : ℕ} [NeZero L] (m l : Fin L) :
    (cyclicShiftEquiv m l).1 = (m.1 + l.1) % L := by
  change (((m.1 : ZMod L) + (l.1 : ZMod L))).val = (m.1 + l.1) % L
  rw [← Nat.cast_add, ZMod.val_natCast]

/-- Cyclically shifted `(L + 1)`-node closed-curve sequence `q₂^{m ⊕ l}` sending `l : Fin (L + 1)`
to `q₂ ⟨(m + l) % L, _⟩` for a shift index `m : Fin L` (`L ≥ 1`). -/
@[expose] def shiftedClosedNodes {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin d) :=
  q₂ ⟨(m.1 + l.1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos L))⟩

/-- Function-level definitional unfolding of `shiftedClosedNodes`. -/
theorem shiftedClosedNodes_def {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    shiftedClosedNodes q₂ m =
      fun l ↦ q₂ ⟨(m.1 + l.1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos L))⟩ := rfl

/-- Nodal evaluation of `shiftedClosedNodes`. -/
@[simp, grind =]
theorem shiftedClosedNodes_apply {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) (l : Fin (L + 1)) :
    shiftedClosedNodes q₂ m l =
      q₂ ⟨(m.1 + l.1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos L))⟩ := rfl

/-- Endpoint closure of `shiftedClosedNodes`: the terminal value at index `L` always coincides with
the initial value at index `0`. -/
@[grind =]
theorem shiftedClosedNodes_closed_endpoints {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    shiftedClosedNodes q₂ m ⟨L, Nat.lt_succ_self L⟩ =
      shiftedClosedNodes q₂ m ⟨0, Nat.zero_lt_succ L⟩ := by
  simp [shiftedClosedNodes_apply, Nat.add_mod_right]

/-- At shift `m = 0`, `shiftedClosedNodes q₂ ⟨0, _⟩` reproduces any closed nodal sequence `q₂`
satisfying `q₂ ⟨L, _⟩ = q₂ ⟨0, _⟩`. -/
theorem shiftedClosedNodes_zero {d L : ℕ} [NeZero L]
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩) :
    shiftedClosedNodes q₂ ⟨0, NeZero.pos L⟩ = q₂ := by
  funext l
  rw [shiftedClosedNodes_apply]
  by_cases hl : l.1 < L
  · have hmod : (0 + l.1) % L = l.1 := by rw [zero_add, Nat.mod_eq_of_lt hl]
    exact congrArg q₂ (Fin.ext hmod)
  · have hlast : l = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by have := l.2; dsimp; omega)
    subst hlast
    simpa only [zero_add, Nat.mod_self] using hq₂.symm

/-- Sampling agreement with `1`-periodic functions: if `Q₂` is `1`-periodic on `ℝ` and `q₂` samples
`Q₂` at the nodes of `uniformUnitPartition hN`, then `shiftedClosedNodes q₂ m l` equals
`Q₂ (t_m + t_l)` at every shift `m : Fin L` and node `l : Fin (L + 1)`. -/
theorem shiftedClosedNodes_eq_periodic_sample {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {Q₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hQ₂ : Function.Periodic Q₂ 1)
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : ∀ j : Fin (L + 1), q₂ j = Q₂ ((uniformUnitPartition hN).pts j))
    (m : Fin L) (l : Fin (L + 1)) :
    shiftedClosedNodes q₂ m l =
      Q₂ ((uniformUnitPartition hN).pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩ +
        (uniformUnitPartition hN).pts l) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [shiftedClosedNodes_apply, hq₂]
  simp only [uniformUnitPartition_pts, Nat.add_sub_cancel]
  by_cases hlt : m.1 + l.1 < L
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, add_div]
  · have hge : L ≤ m.1 + l.1 := Nat.le_of_not_lt hlt
    have hmod : (m.1 + l.1) % L = m.1 + l.1 - L := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hpts : ((m.1 : ℝ) / (L : ℝ) + (l.1 : ℝ) / (L : ℝ)) =
        (((m.1 + l.1 - L : ℕ) : ℝ) / (L : ℝ)) + 1 := by
      rw [Nat.cast_sub hge, Nat.cast_add]; field_simp [hL_ne]; ring
    rw [hmod, hpts, hQ₂]

/-- Cyclic reindexing invariance: summing any scalar functional `g` over the first `L` nodes of
`shiftedClosedNodes q₂ m` is independent of the shift `m : Fin L`. -/
theorem sum_shiftedClosedNodes_eq {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ l : Fin L, g (shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩)) =
      ∑ l : Fin L, g (q₂ ⟨l.1, Nat.lt_succ_of_lt l.2⟩) := by
  refine Fintype.sum_equiv (cyclicShiftEquiv m) _ _ fun l ↦ ?_
  rw [shiftedClosedNodes_apply]
  exact congrArg (fun idx : Fin (L + 1) ↦ g (q₂ idx)) (Fin.ext (cyclicShiftEquiv_val m l).symm)

/-- Discretized closed-curve shifted rotational alignment energy
`(1 / L) * ∑_{l=0}^{L-1} ‖q₁ l - R q₂^{m ⊕ l}‖^2` on the uniform `(L + 1)`-node partition. -/
@[expose] def discrShiftedRotEnergy {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L,
    ‖q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
      Matrix.toEuclideanLin R (shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2

/-- Definitional unfolding of `discrShiftedRotEnergy`. -/
theorem discrShiftedRotEnergy_def {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) :
    discrShiftedRotEnergy q₁ q₂ m R =
      (1 / (L : ℝ)) * ∑ l : Fin L,
        ‖q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
          Matrix.toEuclideanLin R (shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `discrShiftedRotEnergy`. -/
theorem discrShiftedRotEnergy_nonneg {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ discrShiftedRotEnergy q₁ q₂ m R := by
  rw [discrShiftedRotEnergy_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Closed-curve trapezoidal equivalence: whenever `q₁` satisfies the closed-curve endpoint
condition `q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`, `discrShiftedRotEnergy q₁ q₂ m R` equals the full uniform
trapezoidal `discrRotEnergy` between `q₁` and `shiftedClosedNodes q₂ m`. -/
theorem discrShiftedRotEnergy_eq_discrRotEnergy {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) :
    discrShiftedRotEnergy q₁ q₂ m R =
      discrRotEnergy (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m) R := by
  let f : Fin (L + 1) → ℝ :=
    fun l ↦ ‖q₁ l - Matrix.toEuclideanLin R (shiftedClosedNodes q₂ m l)‖ ^ 2
  have hf : f ⟨L, Nat.lt_succ_self L⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
    simp only [f, hq₁, shiftedClosedNodes_closed_endpoints]
  rw [discrRotEnergy_def, discrShiftedRotEnergy_def]
  exact (sum_uniform_trapWeight_of_closed hN hf).symm

/-! ### 3. Shifted Cross-Covariance Matrices and Trace Identities -/

/-- Unscaled shifted cross-covariance matrix `A(m)` with entries
`A_{k j}(m) = ∑_{l=0}^{L-1} q₁(t_l)_k * q₂^{m ⊕ l}_j`. -/
@[expose] def fftCrossCov {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦
    ∑ l : Fin L,
      q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ k *
        shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩ j

/-- Definitional unfolding of `fftCrossCov`. -/
theorem fftCrossCov_def {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    fftCrossCov q₁ q₂ m =
      Matrix.of fun k j ↦
        ∑ l : Fin L,
          q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ k *
            shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩ j := rfl

/-- Entrywise evaluation of `fftCrossCov`. -/
@[simp, grind =]
theorem fftCrossCov_apply {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) (k j : Fin d) :
    fftCrossCov q₁ q₂ m k j =
      ∑ l : Fin L,
        q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ k *
          shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩ j := rfl

private lemma discrCrossCov_ones_eq_fftCrossCov {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    discrCrossCov (fun _ : Fin L ↦ (1 : ℝ))
      (fun l : Fin L ↦ q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
      (fun l : Fin L ↦ shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) =
      fftCrossCov q₁ q₂ m := by
  ext k j
  simp [discrCrossCov_apply, fftCrossCov_apply]

/-- Trace identity rewriting the shifted inner-product sum
`∑_{l=0}^{L-1} ⟪q₁ l, R q₂^{m ⊕ l}⟫` as `(R * (fftCrossCov q₁ q₂ m)ᵀ).trace`. -/
theorem sum_inner_shiftedClosedNodes_eq_trace {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    (∑ l : Fin L,
      inner ℝ (q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
        (Matrix.toEuclideanLin R (shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩))) =
      (R * (fftCrossCov q₁ q₂ m)ᵀ).trace := by
  have h := sum_weighted_inner_toEuclideanLin_eq_trace (fun _ : Fin L ↦ (1 : ℝ))
    (fun l : Fin L ↦ q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
    (fun l : Fin L ↦ shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) R
  simpa only [one_mul, discrCrossCov_ones_eq_fftCrossCov] using h

/-- Orthogonal quadratic expansion of `discrShiftedRotEnergy`: for `R ∈ O(d)`,
`discrShiftedRotEnergy q₁ q₂ m R` equals a constant independent of both `m` and `R` minus
`(2 / L) * (R * (fftCrossCov q₁ q₂ m)ᵀ).trace`. -/
theorem discrShiftedRotEnergy_eq_sub_two_div_trace {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    discrShiftedRotEnergy q₁ q₂ m R =
      (1 / (L : ℝ)) *
          (∑ l : Fin L,
            (‖q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2 +
              ‖q₂ ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2)) -
        (2 / (L : ℝ)) * (R * (fftCrossCov q₁ q₂ m)ᵀ).trace := by
  have hunit := discrRotEnergy_eq_sum_sub_two_trace (fun _ : Fin L ↦ (1 : ℝ))
    (fun l : Fin L ↦ q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)
    (fun l : Fin L ↦ shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) hR
  simp only [discrRotEnergy_def, one_mul, discrCrossCov_ones_eq_fftCrossCov] at hunit
  have hnorm_shift :
      (∑ l : Fin L, ‖shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2) =
        ∑ l : Fin L, ‖q₂ ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2 :=
    sum_shiftedClosedNodes_eq q₂ m (fun v ↦ ‖v‖ ^ 2)
  rw [discrShiftedRotEnergy_def, hunit, Finset.sum_add_distrib, hnorm_shift,
    ← Finset.sum_add_distrib]
  ring

/-- For fixed shift `m : Fin L`, minimizing `discrShiftedRotEnergy q₁ q₂ m` over `SO(d)` is
equivalent to maximizing `R ↦ (R * (fftCrossCov q₁ q₂ m)ᵀ).trace` over `SO(d)`. -/
theorem minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L)
    {R₀ : Matrix (Fin d) (Fin d) ℝ} (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrShiftedRotEnergy q₁ q₂ m R₀ ≤ discrShiftedRotEnergy q₁ q₂ m R) ↔
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤ (R₀ * (fftCrossCov q₁ q₂ m)ᵀ).trace) := by
  have hL_pos : (0 : ℝ) < (2 / (L : ℝ)) :=
    div_pos two_pos (Nat.cast_pos.mpr (NeZero.pos L))
  have hR₀_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
  constructor <;> intro hopt R hR
  · have hle := hopt R hR
    rw [discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m hR₀_orth,
      discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1] at hle
    have hmul : (2 / (L : ℝ)) * (R * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤
        (2 / (L : ℝ)) * (R₀ * (fftCrossCov q₁ q₂ m)ᵀ).trace := by linarith
    exact le_of_mul_le_mul_left hmul hL_pos
  · have hmul := mul_le_mul_of_nonneg_left (hopt R hR) hL_pos.le
    rw [discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m hR₀_orth,
      discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1]
    linarith

/-- Joint variational equivalence across starting-point shifts `K_idx` and rotations `SO(d)`:
a pair `(m₀, R₀)` with `R₀ ∈ SO(d)` globally minimizes `discrShiftedRotEnergy q₁ q₂ m R` over
`m ∈ K_idx` and `R ∈ SO(d)` if and only if it globally maximizes
`(R * (fftCrossCov q₁ q₂ m)ᵀ).trace` over `m ∈ K_idx` and `R ∈ SO(d)`. -/
theorem jointly_minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace
    {d L : ℕ} [NeZero L] (K_idx : Finset (Fin L))
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m₀ : Fin L) {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (∀ m ∈ K_idx, ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrShiftedRotEnergy q₁ q₂ m₀ R₀ ≤ discrShiftedRotEnergy q₁ q₂ m R) ↔
    (∀ m ∈ K_idx, ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤ (R₀ * (fftCrossCov q₁ q₂ m₀)ᵀ).trace) := by
  have hL_pos : (0 : ℝ) < (2 / (L : ℝ)) :=
    div_pos two_pos (Nat.cast_pos.mpr (NeZero.pos L))
  have hR₀_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
  constructor <;> intro hopt m hm R hR
  · have hle := hopt m hm R hR
    rw [discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m₀ hR₀_orth,
      discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1] at hle
    have hmul : (2 / (L : ℝ)) * (R * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤
        (2 / (L : ℝ)) * (R₀ * (fftCrossCov q₁ q₂ m₀)ᵀ).trace := by linarith
    exact le_of_mul_le_mul_left hmul hL_pos
  · have hmul := mul_le_mul_of_nonneg_left (hopt m hm R hR) hL_pos.le
    rw [discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m₀ hR₀_orth,
      discrShiftedRotEnergy_eq_sub_two_div_trace q₁ q₂ m
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1]
    linarith

/-- Uniform trapezoidal cross-covariance scaling: when `q₁` is closed (`q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`),
`discrCrossCov` with uniform trapezoidal weights on `shiftedClosedNodes q₂ m` equals
`(1 / L) • fftCrossCov q₁ q₂ m`. -/
theorem discrCrossCov_uniform_eq_smul_fftCrossCov {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    discrCrossCov (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m) =
      (1 / (L : ℝ)) • fftCrossCov q₁ q₂ m := by
  ext k j
  let f : Fin (L + 1) → ℝ := fun l ↦ q₁ l k * shiftedClosedNodes q₂ m l j
  have hf : f ⟨L, Nat.lt_succ_self L⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
    simp only [f, hq₁, shiftedClosedNodes_closed_endpoints]
  rw [discrCrossCov_apply, Matrix.smul_apply, smul_eq_mul, fftCrossCov_apply]
  exact sum_uniform_trapWeight_of_closed hN hf

/-! ### 4. Time-Reversed Coordinates and the Cyclic DFT Convolution Theorem -/

/-- Time-reversed `k`-th coordinate sequence `a ↦ q₁(t_{L - a})_k` of length `L`, corresponding to
the reversed vector `(q_{1k}^N, q_{1k}^{N-1}, ..., q_{1k}^2)`. -/
@[expose] def revCoordSeq {d L : ℕ} (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (a : Fin L) : ℝ :=
  q₁ ⟨L - a.1, by omega⟩ k

/-- Function-level definitional unfolding of `revCoordSeq`. -/
theorem revCoordSeq_def {d L : ℕ} (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    revCoordSeq q₁ k = fun a : Fin L ↦ q₁ ⟨L - a.1, by omega⟩ k := rfl

/-- Pointwise evaluation of `revCoordSeq`. -/
@[simp, grind =]
theorem revCoordSeq_apply {d L : ℕ} (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (a : Fin L) :
    revCoordSeq q₁ k a = q₁ ⟨L - a.1, by omega⟩ k := rfl

/-- Truncated `j`-th coordinate sequence `a ↦ q₂(t_a)_j` of length `L`, corresponding to
`(q_{2j}^1, ..., q_{2j}^{N-1})`. -/
@[expose] def coordSeq {d L : ℕ} (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (a : Fin L) : ℝ :=
  q₂ ⟨a.1, Nat.lt_succ_of_lt a.2⟩ j

/-- Function-level definitional unfolding of `coordSeq`. -/
theorem coordSeq_def {d L : ℕ} (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSeq q₂ j = fun a : Fin L ↦ q₂ ⟨a.1, Nat.lt_succ_of_lt a.2⟩ j := rfl

/-- Pointwise evaluation of `coordSeq`. -/
@[simp, grind =]
theorem coordSeq_apply {d L : ℕ} (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (j : Fin d) (a : Fin L) :
    coordSeq q₂ j a = q₂ ⟨a.1, Nat.lt_succ_of_lt a.2⟩ j := rfl

/-- Complex-valued lift of `revCoordSeq q₁ k` to the cyclic group `ZMod L`. -/
@[expose] def revCoordZMod {d L : ℕ} [NeZero L]
    (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin d) (z : ZMod L) : ℂ :=
  ((revCoordSeq q₁ k ⟨z.val, z.val_lt⟩ : ℝ) : ℂ)

/-- Function-level definitional unfolding of `revCoordZMod`. -/
theorem revCoordZMod_def {d L : ℕ} [NeZero L]
    (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    revCoordZMod q₁ k = fun z : ZMod L ↦ ((revCoordSeq q₁ k ⟨z.val, z.val_lt⟩ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `revCoordZMod`. -/
@[simp, grind =]
theorem revCoordZMod_apply {d L : ℕ} [NeZero L]
    (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin d) (z : ZMod L) :
    revCoordZMod q₁ k z = ((revCoordSeq q₁ k ⟨z.val, z.val_lt⟩ : ℝ) : ℂ) := rfl

/-- Complex-valued lift of `coordSeq q₂ j` to the cyclic group `ZMod L`. -/
@[expose] def coordZMod {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) (z : ZMod L) : ℂ :=
  ((q₂ ⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩ j : ℝ) : ℂ)

/-- Function-level definitional unfolding of `coordZMod`. -/
theorem coordZMod_def {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordZMod q₂ j =
      fun z : ZMod L ↦ ((q₂ ⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩ j : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `coordZMod`. -/
@[simp, grind =]
theorem coordZMod_apply {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) (z : ZMod L) :
    coordZMod q₂ j z = ((q₂ ⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩ j : ℝ) : ℂ) := rfl

/-- Agreement of `coordZMod` with the real sequence `coordSeq`. -/
theorem coordZMod_eq_coordSeq {d L : ℕ} [NeZero L]
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (j : Fin d) (z : ZMod L) :
    coordZMod q₂ j z = ((coordSeq q₂ j ⟨z.val, z.val_lt⟩ : ℝ) : ℂ) := rfl

/-- When `q₁` is closed (`q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`), `revCoordZMod q₁ k` implements exact group
inversion `z ↦ q₁((-z).val)_k` on `ZMod L`. -/
theorem revCoordZMod_eq_neg_val {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (k : Fin d) (z : ZMod L) :
    revCoordZMod q₁ k z = ((q₁ ⟨(-z).val, Nat.lt_succ_of_lt (-z).val_lt⟩ k : ℝ) : ℂ) := by
  rw [revCoordZMod_apply, revCoordSeq_apply]
  by_cases hz : z = 0
  · subst hz
    simp only [ZMod.val_zero, Nat.sub_zero, neg_zero]
    exact congrArg Complex.ofReal (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hq₁)
  · have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun hv0 ↦
      hz (by rw [← ZMod.natCast_zmod_val z, hv0, Nat.cast_zero])
    have hlt : L - z.val < L := by have := z.val_lt; omega
    have hneg_eq : (-z : ZMod L) = ((L - z.val : ℕ) : ZMod L) :=
      (eq_neg_of_add_eq_zero_left <| calc
        ((L - z.val : ℕ) : ZMod L) + z
            = ((L - z.val : ℕ) : ZMod L) + (z.val : ZMod L) := by rw [ZMod.natCast_zmod_val]
        _ = ((L - z.val + z.val : ℕ) : ZMod L) := (Nat.cast_add _ _).symm
        _ = (L : ZMod L) := by rw [Nat.sub_add_cancel (le_of_lt z.val_lt)]
        _ = 0 := ZMod.natCast_self L).symm
    have hval : (-z).val = L - z.val := by rw [hneg_eq, ZMod.val_natCast_of_lt hlt]
    exact congrArg Complex.ofReal
      (congrArg (fun idx : Fin (L + 1) ↦ q₁ idx k) (Fin.ext hval.symm))

/-- Cyclic convolution identity on `ZMod L`: when `q₁` is closed, the cyclic convolution of
`revCoordZMod q₁ k` and `coordZMod q₂ j` at `(m.1 : ZMod L)` equals `fftCrossCov q₁ q₂ m k j`. -/
theorem cyclicConv_revCoordZMod_coordZMod {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (k j : Fin d) (m : Fin L) :
    ZMod.cyclicConv (revCoordZMod q₁ k) (coordZMod q₂ j) (m.1 : ZMod L) =
      ((fftCrossCov q₁ q₂ m k j : ℝ) : ℂ) := by
  rw [ZMod.cyclicConv_apply]
  have hneg : (∑ t : ZMod L, revCoordZMod q₁ k t * coordZMod q₂ j ((m.1 : ZMod L) - t)) =
      ∑ z : ZMod L, revCoordZMod q₁ k (-z) * coordZMod q₂ j ((m.1 : ZMod L) + z) :=
    Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun t ↦ by simp [Equiv.neg_apply, sub_eq_add_neg]
  have hfin : (∑ z : ZMod L, revCoordZMod q₁ k (-z) * coordZMod q₂ j ((m.1 : ZMod L) + z)) =
      ∑ l : Fin L, revCoordZMod q₁ k (-(l.1 : ZMod L)) *
        coordZMod q₂ j ((m.1 : ZMod L) + (l.1 : ZMod L)) :=
    Fintype.sum_equiv (finZModEquiv L).symm _ _ fun z ↦ by
      change revCoordZMod q₁ k (-z) * coordZMod q₂ j ((m.1 : ZMod L) + z) =
        revCoordZMod q₁ k (-finZModEquiv L ((finZModEquiv L).symm z)) *
          coordZMod q₂ j ((m.1 : ZMod L) + finZModEquiv L ((finZModEquiv L).symm z))
      rw [(finZModEquiv L).apply_symm_apply]
  rw [hneg, hfin, fftCrossCov_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [revCoordZMod_eq_neg_val hq₁ k (-(l.1 : ZMod L)), neg_neg, coordZMod_apply, Complex.ofReal_mul]
  have hval_l : ((l.1 : ZMod L)).val = l.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt l.2]
  have hval_ml : (((m.1 : ZMod L) + (l.1 : ZMod L))).val = (m.1 + l.1) % L := by
    rw [← Nat.cast_add, ZMod.val_natCast]
  congr 1
  · exact congrArg Complex.ofReal (congrArg (fun idx : Fin (L + 1) ↦ q₁ idx k) (Fin.ext hval_l))
  · exact congrArg Complex.ofReal (congrArg (fun idx : Fin (L + 1) ↦ q₂ idx j) (Fin.ext hval_ml))

/-- **Cyclic DFT Convolution Theorem for Shifted Cross-Covariances**: whenever `q₁` satisfies the
closed-curve boundary condition `q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`, the inverse DFT of the pointwise product
`ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j)` evaluates at `(m.1 : ZMod L)` to the
exact real entry `fftCrossCov q₁ q₂ m k j`. -/
theorem invDFT_dft_revCoordZMod_mul_dft_coordZMod {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k j : Fin d) (m : Fin L) :
    ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j)) (m.1 : ZMod L) =
      ((fftCrossCov q₁ q₂ m k j : ℝ) : ℂ) := by
  rw [← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply,
    cyclicConv_revCoordZMod_coordZMod hq₁ q₂ k j m]

/-- Real-part corollary of `invDFT_dft_revCoordZMod_mul_dft_coordZMod`. -/
theorem re_invDFT_dft_revCoordZMod_mul_dft_coordZMod {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k j : Fin d) (m : Fin L) :
    (ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))
      (m.1 : ZMod L)).re = fftCrossCov q₁ q₂ m k j := by
  rw [invDFT_dft_revCoordZMod_mul_dft_coordZMod hq₁ q₂ k j m, Complex.ofReal_re]

/-- Vanishing imaginary-part corollary of `invDFT_dft_revCoordZMod_mul_dft_coordZMod`. -/
theorem im_invDFT_dft_revCoordZMod_mul_dft_coordZMod {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (k j : Fin d) (m : Fin L) :
    (ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))
      (m.1 : ZMod L)).im = 0 := by
  rw [invDFT_dft_revCoordZMod_mul_dft_coordZMod hq₁ q₂ k j m, Complex.ofReal_im]

/-- Non-closed `3`-node (`L = 2`) curve sample `(0, 0, 1)` in `ℝ¹` used to witness sharpness of
the closed-curve assumption in the cyclic DFT cross-covariance identity. -/
@[expose] def nonclosedWitnessQ₁ (l : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if l.1 = 2 then 1 else 0

/-- Definitional unfolding of `nonclosedWitnessQ₁`. -/
theorem nonclosedWitnessQ₁_def (l : Fin 3) :
    nonclosedWitnessQ₁ l = WithLp.toLp 2 (fun _ ↦ if l.1 = 2 then 1 else 0) := rfl

/-- Closed `3`-node (`L = 2`) curve sample `(1, 0, 1)` in `ℝ¹` paired with `nonclosedWitnessQ₁`. -/
@[expose] def nonclosedWitnessQ₂ (l : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if l.1 = 1 then 0 else 1

/-- Definitional unfolding of `nonclosedWitnessQ₂`. -/
theorem nonclosedWitnessQ₂_def (l : Fin 3) :
    nonclosedWitnessQ₂ l = WithLp.toLp 2 (fun _ ↦ if l.1 = 1 then 0 else 1) := rfl

/-- **Sharpness of the closed-curve hypothesis** (`L = 2`, `N = 3`): `nonclosedWitnessQ₁` is not
closed (`q₁ 2 ≠ q₁ 0`), `nonclosedWitnessQ₂` is closed (`q₂ 2 = q₂ 0`), and the inverse-DFT
formula evaluates to `1` at `m = 0` whereas `fftCrossCov` equals `0`. -/
theorem re_invDFT_ne_fftCrossCov_of_nonclosed_fin_two :
    nonclosedWitnessQ₁ ⟨2, by omega⟩ ≠ nonclosedWitnessQ₁ ⟨0, by omega⟩ ∧
    nonclosedWitnessQ₂ ⟨2, by omega⟩ = nonclosedWitnessQ₂ ⟨0, by omega⟩ ∧
    (ZMod.dft.symm
      (ZMod.dft (revCoordZMod nonclosedWitnessQ₁ 0) *
        ZMod.dft (coordZMod nonclosedWitnessQ₂ 0))
      (0 : ZMod 2)).re ≠
      fftCrossCov nonclosedWitnessQ₁ nonclosedWitnessQ₂ ⟨0, by omega⟩ 0 0 := by
  refine ⟨fun h ↦ ?_, by ext i; fin_cases i; simp [nonclosedWitnessQ₂_def], ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [nonclosedWitnessQ₁_def] at h0
  · rw [← ZMod.dft_cyclicConv, ZMod.dft.symm_apply_apply]
    have hconv : ZMod.cyclicConv (revCoordZMod nonclosedWitnessQ₁ 0)
        (coordZMod nonclosedWitnessQ₂ 0) (0 : ZMod 2) = 1 := by
      rw [ZMod.cyclicConv_apply]
      have hsum : (∑ t : ZMod 2, revCoordZMod nonclosedWitnessQ₁ 0 t *
          coordZMod nonclosedWitnessQ₂ 0 ((0 : ZMod 2) - t)) =
          revCoordZMod nonclosedWitnessQ₁ 0 0 * coordZMod nonclosedWitnessQ₂ 0 0 +
            revCoordZMod nonclosedWitnessQ₁ 0 1 * coordZMod nonclosedWitnessQ₂ 0 (0 - 1) := by
        rw [← (finZModEquiv 2).sum_comp, Fin.sum_univ_two]; rfl
      have hv1 : ((1 : ZMod 2)).val = 1 := rfl
      have hm1 : ((0 : ZMod 2) - 1) = 1 := rfl
      rw [hsum]
      simp [revCoordZMod_apply, revCoordSeq_apply, coordZMod_apply,
        nonclosedWitnessQ₁_def, nonclosedWitnessQ₂_def, hv1, hm1]
    have hcov : fftCrossCov nonclosedWitnessQ₁ nonclosedWitnessQ₂ ⟨0, by omega⟩ 0 0 = 0 := by
      rw [fftCrossCov_apply, Fin.sum_univ_two]
      simp [shiftedClosedNodes_apply, nonclosedWitnessQ₁_def, nonclosedWitnessQ₂_def]
    rw [hconv, hcov]; norm_num

/-! ### 5. Deterministic Top-`itop` Selection and Optimality Properties -/

/-- Total transitive relation on `(α × β × ℝ)` ordering candidates by descending real score and
breaking score ties by ascending `α`. -/
@[expose] def topCoupleLE {α β : Type*} [LinearOrder α] (x y : α × β × ℝ) : Prop :=
  y.2.2 < x.2.2 ∨ (x.2.2 = y.2.2 ∧ x.1 ≤ y.1)

/-- Definitional unfolding of `topCoupleLE`. -/
theorem topCoupleLE_def {α β : Type*} [LinearOrder α] (x y : α × β × ℝ) :
    topCoupleLE x y ↔ y.2.2 < x.2.2 ∨ (x.2.2 = y.2.2 ∧ x.1 ≤ y.1) := Iff.rfl

/-- Simp characterization of `topCoupleLE`. -/
@[simp, grind =]
theorem topCoupleLE_iff {α β : Type*} [LinearOrder α] (x y : α × β × ℝ) :
    topCoupleLE x y ↔ y.2.2 < x.2.2 ∨ (x.2.2 = y.2.2 ∧ x.1 ≤ y.1) := Iff.rfl

/-- If `topCoupleLE x y`, then `y`'s score is at most `x`'s score. -/
theorem score_le_of_topCoupleLE {α β : Type*} [LinearOrder α] {x y : α × β × ℝ}
    (h : topCoupleLE x y) : y.2.2 ≤ x.2.2 := by
  rcases h with hlt | ⟨heq, -⟩
  · exact hlt.le
  · exact heq.ge

private lemma isTrans_topCoupleLE {α β : Type*} [LinearOrder α] :
    IsTrans (α × β × ℝ) topCoupleLE := ⟨fun _ _ _ hxy hyz ↦ by
  rcases hxy with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hyz with hlt₂ | ⟨heq₂, hle₂⟩
  · exact Or.inl (hlt₂.trans hlt₁)
  · exact Or.inl (heq₂ ▸ hlt₁)
  · exact Or.inl (heq₁.symm ▸ hlt₂)
  · exact Or.inr ⟨heq₁.trans heq₂, hle₁.trans hle₂⟩⟩

private lemma total_topCoupleLE {α β : Type*} [LinearOrder α] :
    Std.Total (topCoupleLE (α := α) (β := β)) := ⟨fun x y ↦ by
  rcases lt_trichotomy x.2.2 y.2.2 with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total x.1 y.1 with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inl (Or.inl hgt)⟩

/-- Sorts `(α × β × ℝ)` candidates descendingly by score in `ℝ`, breaking ties by `≤` on `α`,
via insertion sort. -/
@[expose] def sortTopCouples {α β : Type*} [LinearOrder α]
    (candidates : List (α × β × ℝ)) : List (α × β × ℝ) :=
  let _ : DecidableRel (topCoupleLE (α := α) (β := β)) := Classical.decRel _
  candidates.insertionSort topCoupleLE

/-- Definitional unfolding of `sortTopCouples`. -/
theorem sortTopCouples_def {α β : Type*} [LinearOrder α] (candidates : List (α × β × ℝ)) :
    sortTopCouples candidates =
      @List.insertionSort _ topCoupleLE (Classical.decRel _) candidates := rfl

/-- Selects the top `itop` triples `(a, b, score)` from `candidates` ordered by `topCoupleLE`. -/
@[expose] def selectTopCouples {α β : Type*} [LinearOrder α]
    (itop : ℕ) (candidates : List (α × β × ℝ)) : List (α × β × ℝ) :=
  (sortTopCouples candidates).take itop

/-- Definitional unfolding of `selectTopCouples`. -/
theorem selectTopCouples_def {α β : Type*} [LinearOrder α]
    (itop : ℕ) (candidates : List (α × β × ℝ)) :
    selectTopCouples itop candidates = (sortTopCouples candidates).take itop := rfl

/-- `sortTopCouples cs` is a permutation of `cs`. -/
theorem perm_sortTopCouples {α β : Type*} [LinearOrder α] (cs : List (α × β × ℝ)) :
    (sortTopCouples cs).Perm cs := by
  let _ : DecidableRel (topCoupleLE (α := α) (β := β)) := Classical.decRel _
  exact List.perm_insertionSort topCoupleLE cs

/-- `sortTopCouples cs` is pairwise ordered by `topCoupleLE`. -/
theorem pairwise_topCoupleLE_sortTopCouples {α β : Type*} [LinearOrder α]
    (cs : List (α × β × ℝ)) :
    (sortTopCouples cs).Pairwise topCoupleLE := by
  let _ : DecidableRel (topCoupleLE (α := α) (β := β)) := Classical.decRel _
  have _ : IsTrans (α × β × ℝ) topCoupleLE := isTrans_topCoupleLE
  have _ : Std.Total (topCoupleLE (α := α) (β := β)) := total_topCoupleLE
  exact List.pairwise_insertionSort topCoupleLE cs

/-- Length of `sortTopCouples cs` equals `cs.length`. -/
@[simp, grind =]
theorem length_sortTopCouples {α β : Type*} [LinearOrder α] (cs : List (α × β × ℝ)) :
    (sortTopCouples cs).length = cs.length :=
  (perm_sortTopCouples cs).length_eq

/-- Length of `selectTopCouples itop cs` equals `min itop cs.length`. -/
@[simp, grind =]
theorem length_selectTopCouples {α β : Type*} [LinearOrder α]
    (itop : ℕ) (cs : List (α × β × ℝ)) :
    (selectTopCouples itop cs).length = min itop cs.length := by
  rw [selectTopCouples_def, List.length_take, length_sortTopCouples]

/-- `selectTopCouples itop cs` is a sublist of `sortTopCouples cs`. -/
theorem sublist_sortTopCouples_selectTopCouples {α β : Type*} [LinearOrder α]
    (itop : ℕ) (cs : List (α × β × ℝ)) :
    List.Sublist (selectTopCouples itop cs) (sortTopCouples cs) :=
  List.take_sublist itop (sortTopCouples cs)

/-- Every selected candidate in `selectTopCouples itop cs` belongs to `cs`. -/
theorem mem_of_mem_selectTopCouples {α β : Type*} [LinearOrder α]
    {itop : ℕ} {cs : List (α × β × ℝ)} {x : α × β × ℝ}
    (hx : x ∈ selectTopCouples itop cs) : x ∈ cs :=
  (perm_sortTopCouples cs).mem_iff.mp (List.mem_of_mem_take hx)

/-- `selectTopCouples itop cs` is pairwise ordered by `topCoupleLE`. -/
theorem pairwise_topCoupleLE_selectTopCouples {α β : Type*} [LinearOrder α]
    (itop : ℕ) (cs : List (α × β × ℝ)) :
    (selectTopCouples itop cs).Pairwise topCoupleLE :=
  (pairwise_topCoupleLE_sortTopCouples cs).sublist (sublist_sortTopCouples_selectTopCouples itop cs)

/-- **Top-`itop` optimality property**: every selected triple `x ∈ selectTopCouples itop cs` has
score at least as large as every unselected triple `y` in the remaining tail
`(sortTopCouples cs).drop itop`. -/
theorem score_le_of_mem_selectTopCouples_of_mem_drop {α β : Type*} [LinearOrder α]
    {itop : ℕ} {cs : List (α × β × ℝ)} {x y : α × β × ℝ}
    (hx : x ∈ selectTopCouples itop cs) (hy : y ∈ (sortTopCouples cs).drop itop) :
    y.2.2 ≤ x.2.2 := by
  have hp := pairwise_topCoupleLE_sortTopCouples cs
  rw [← List.take_append_drop itop (sortTopCouples cs), List.pairwise_append] at hp
  exact score_le_of_topCoupleLE (hp.2.2 x hx y hy)

/-- When `1 ≤ itop` and `cs ≠ []`, `selectTopCouples itop cs` is nonempty. -/
theorem selectTopCouples_ne_nil {α β : Type*} [LinearOrder α]
    {itop : ℕ} (hitop : 1 ≤ itop) {cs : List (α × β × ℝ)} (hcs : cs ≠ []) :
    selectTopCouples itop cs ≠ [] := by
  intro hemp
  have hlen := congrArg List.length hemp
  rw [length_selectTopCouples, List.length_nil] at hlen
  have hpos : 0 < cs.length := List.length_pos_iff.mpr hcs
  omega

/-- **Global optimality of the top selected candidate**: whenever `1 ≤ itop` and `cs ≠ []`, the
head of `selectTopCouples itop cs` belongs to `cs` and achieves the maximum score across all
elements of `cs`. -/
theorem head_selectTopCouples_maximizes_score {α β : Type*} [LinearOrder α]
    {itop : ℕ} (hitop : 1 ≤ itop) {cs : List (α × β × ℝ)} (hcs : cs ≠ []) :
    let hne := selectTopCouples_ne_nil hitop hcs
    let top := (selectTopCouples itop cs).head hne
    top ∈ cs ∧ ∀ y ∈ cs, y.2.2 ≤ top.2.2 := by
  intro hne top
  have htop_mem : top ∈ selectTopCouples itop cs := List.head_mem hne
  refine ⟨mem_of_mem_selectTopCouples htop_mem, fun y hy ↦ ?_⟩
  have hsort_ne : sortTopCouples cs ≠ [] := List.ne_nil_of_length_pos
    (by rw [length_sortTopCouples]; exact List.length_pos_iff.mpr hcs)
  obtain ⟨z, zs, hsort_eq⟩ := List.exists_cons_of_ne_nil hsort_ne
  obtain ⟨k, rfl⟩ : ∃ k, itop = k + 1 := ⟨itop - 1, by omega⟩
  have htop_eq : top = z := by
    change ((sortTopCouples cs).take (k + 1)).head hne = z
    simp only [hsort_eq, List.take_succ_cons, List.head_cons]
  have hy_sort : y ∈ z :: zs := hsort_eq ▸ (perm_sortTopCouples cs).mem_iff.mpr hy
  rcases List.mem_cons.mp hy_sort with rfl | hy_zs
  · rw [htop_eq]
  · have hp := hsort_eq ▸ pairwise_topCoupleLE_sortTopCouples cs
    rw [htop_eq]
    exact score_le_of_topCoupleLE ((List.pairwise_cons.mp hp).1 y hy_zs)

private lemma map_sortTopCouples_of_iff {α β₁ β₂ : Type*} [LinearOrder α]
    (f : α × β₁ × ℝ → α × β₂ × ℝ) (cs : List (α × β₁ × ℝ))
    (hf : ∀ x ∈ cs, ∀ y ∈ cs, topCoupleLE x y ↔ topCoupleLE (f x) (f y)) :
    (sortTopCouples cs).map f = sortTopCouples (cs.map f) := by
  let _ : DecidableRel (topCoupleLE (α := α) (β := β₁)) := Classical.decRel _
  let _ : DecidableRel (topCoupleLE (α := α) (β := β₂)) := Classical.decRel _
  exact List.map_insertionSort topCoupleLE topCoupleLE f cs hf

private lemma topCoupleLE_pos_scale_iff {α β₁ β₂ : Type*} [LinearOrder α]
    {c : ℝ} (hc : 0 < c) {a₁ a₂ : α} {b₁ b₁' : β₁} {b₂ b₂' : β₂} {s₁ s₂ : ℝ} :
    topCoupleLE (a₁, b₁, s₁) (a₂, b₁', s₂) ↔
      topCoupleLE (a₁, b₂, c * s₁) (a₂, b₂', c * s₂) := by
  simp only [topCoupleLE_iff]
  have hlt : s₂ < s₁ ↔ c * s₂ < c * s₁ :=
    ⟨fun h ↦ mul_lt_mul_of_pos_left h hc, fun h ↦ lt_of_mul_lt_mul_left h hc.le⟩
  have heq : s₁ = s₂ ↔ c * s₁ = c * s₂ := (mul_right_inj' hc.ne').symm
  rw [hlt, heq]

/-- Positive-scaling equivariance of `selectTopCouples`: scaling all candidate scores by a positive
constant `0 < c` commutes with `selectTopCouples`. -/
theorem selectTopCouples_map_pos_scale {α β : Type*} [LinearOrder α]
    {c : ℝ} (hc : 0 < c) (itop : ℕ) (cs : List (α × β × ℝ)) :
    selectTopCouples itop (cs.map fun x ↦ (x.1, x.2.1, c * x.2.2)) =
      (selectTopCouples itop cs).map fun x ↦ (x.1, x.2.1, c * x.2.2) := by
  let f : α × β × ℝ → α × β × ℝ := fun x ↦ (x.1, x.2.1, c * x.2.2)
  have hf : ∀ x ∈ cs, ∀ y ∈ cs, topCoupleLE x y ↔ topCoupleLE (f x) (f y) :=
    fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ ↦ topCoupleLE_pos_scale_iff hc
  rw [selectTopCouples_def, selectTopCouples_def, ← map_sortTopCouples_of_iff f cs hf,
    List.map_take]

/-- Positive-scaling invariance of selected indices: multiplying all scores by `c > 0` preserves
the exact ordered list of selected `α` indices in `selectTopCouples`. -/
theorem map_fst_selectTopCouples_pos_scale {α β : Type*} [LinearOrder α]
    {c : ℝ} (hc : 0 < c) (itop : ℕ) (cs : List (α × β × ℝ)) :
    (selectTopCouples itop (cs.map fun x ↦ (x.1, x.2.1, c * x.2.2))).map Prod.fst =
      (selectTopCouples itop cs).map Prod.fst := by
  rw [selectTopCouples_map_pos_scale hc, List.map_map]
  rfl

/-- Cross-payload positive-scaling index invariance: if two candidate lists generated over the same
index list `idx` have scores related by a positive factor `0 < c`, `selectTopCouples` selects the
exact same ordered list of `α` indices from both. -/
theorem map_fst_selectTopCouples_eq_of_pos_scale_scores {α β₁ β₂ : Type*} [LinearOrder α]
    {c : ℝ} (hc : 0 < c) (itop : ℕ) (idx : List α)
    (g₁ : α → β₁ × ℝ) (g₂ : α → β₂ × ℝ)
    (hscale : ∀ a ∈ idx, (g₁ a).2 = c * (g₂ a).2) :
    (selectTopCouples itop (idx.map fun a ↦ (a, (g₁ a).1, (g₁ a).2))).map Prod.fst =
      (selectTopCouples itop (idx.map fun a ↦ (a, (g₂ a).1, (g₂ a).2))).map Prod.fst := by
  let cs₁ := idx.map fun a ↦ (a, (g₁ a).1, (g₁ a).2)
  let cs₂ := idx.map fun a ↦ (a, (g₂ a).1, (g₂ a).2)
  let p₁ : α × β₁ × ℝ → α × Unit × ℝ := fun x ↦ (x.1, (), x.2.2)
  let p₂ : α × β₂ × ℝ → α × Unit × ℝ := fun x ↦ (x.1, (), c * x.2.2)
  have hmap : cs₁.map p₁ = cs₂.map p₂ := by
    simp only [cs₁, cs₂, List.map_map, Function.comp_def, p₁, p₂]
    exact List.map_congr_left fun a ha ↦ by rw [hscale a ha]
  have hp₁ : (selectTopCouples itop cs₁).map p₁ = selectTopCouples itop (cs₁.map p₁) := by
    rw [selectTopCouples_def, selectTopCouples_def, List.map_take,
      map_sortTopCouples_of_iff p₁ cs₁ fun _ _ _ _ ↦ Iff.rfl]
  have hp₂ : (selectTopCouples itop cs₂).map p₂ = selectTopCouples itop (cs₂.map p₂) := by
    rw [selectTopCouples_def, selectTopCouples_def, List.map_take,
      map_sortTopCouples_of_iff p₂ cs₂ fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ ↦ topCoupleLE_pos_scale_iff hc]
  have heq : (selectTopCouples itop cs₁).map p₁ = (selectTopCouples itop cs₂).map p₂ := by
    rw [hp₁, hp₂, hmap]
  have hfst := congrArg (List.map Prod.fst) heq
  simpa only [List.map_map, Function.comp_def, p₁, p₂] using hfst

/-! ### 6. Algorithm `KU2` (`kabschUmeyamaFFT`), Equivalence with Sequential `KU`, and 3D Witness -/

/-- Shifted cross-covariance matrix `A(m)` computed via the discrete Fourier transform on `ZMod L`:
`A_{k j}(m) = Re(DFT⁻¹(DFT(q̂_{1k}) * DFT(q_{2j}))(m))`. -/
@[expose] def fftCrossCovDFT {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦
    (ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))
      (m.1 : ZMod L)).re

/-- Definitional unfolding of `fftCrossCovDFT`. -/
theorem fftCrossCovDFT_def {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    fftCrossCovDFT q₁ q₂ m =
      Matrix.of fun k j ↦
        (ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))
          (m.1 : ZMod L)).re := rfl

/-- Entrywise evaluation of `fftCrossCovDFT`. -/
@[simp, grind =]
theorem fftCrossCovDFT_apply {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) (k j : Fin d) :
    fftCrossCovDFT q₁ q₂ m k j =
      (ZMod.dft.symm (ZMod.dft (revCoordZMod q₁ k) * ZMod.dft (coordZMod q₂ j))
        (m.1 : ZMod L)).re := rfl

/-- Exact matrix equality `fftCrossCovDFT q₁ q₂ m = fftCrossCov q₁ q₂ m` whenever `q₁` is closed
(`q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`). -/
theorem fftCrossCovDFT_eq_fftCrossCov {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    fftCrossCovDFT q₁ q₂ m = fftCrossCov q₁ q₂ m := by
  ext k j
  rw [fftCrossCovDFT_apply, re_invDFT_dft_revCoordZMod_mul_dft_coordZMod hq₁ q₂ k j m]

/-- Single-shift Kabsch–Umeyama step of the `KU2` algorithm at shift index `m : Fin L`, computing
`(R, (R * A(m)ᵀ).trace)` from the canonical full SVD of `A(m) = fftCrossCovDFT q₁ q₂ m`. -/
@[expose] def ku2AtShift {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    Matrix (Fin d) (Fin d) ℝ × ℝ :=
  let A := fftCrossCovDFT q₁ q₂ m
  let svd := Matrix.canonicalFullSVD A
  let R := Matrix.kabschRotation svd.U svd.V
  (R, (R * Aᵀ).trace)

/-- Definitional unfolding of `ku2AtShift`. -/
theorem ku2AtShift_def {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    ku2AtShift q₁ q₂ m =
      (Matrix.kabschRotation (Matrix.canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)).U
          (Matrix.canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)).V,
        (Matrix.kabschRotation (Matrix.canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)).U
            (Matrix.canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)).V *
          (fftCrossCovDFT q₁ q₂ m)ᵀ).trace) := rfl

/-- The scalar component `(ku2AtShift q₁ q₂ m).2` equals
`((ku2AtShift q₁ q₂ m).1 * (fftCrossCovDFT q₁ q₂ m)ᵀ).trace`. -/
@[simp, grind =]
theorem ku2AtShift_snd {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    (ku2AtShift q₁ q₂ m).2 = ((ku2AtShift q₁ q₂ m).1 * (fftCrossCovDFT q₁ q₂ m)ᵀ).trace := rfl

/-- The rotation matrix `(ku2AtShift q₁ q₂ m).1` always lies in `SO(d)`. -/
theorem ku2AtShift_fst_mem_specialOrthogonalGroup {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    (ku2AtShift q₁ q₂ m).1 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  (kabsch_umeyama_maximizes_trace
    (isSVD_of_isFullSVD (Matrix.isFullSVD_canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)))).1

/-- In dimension `d = 1`, `(ku2AtShift q₁ q₂ m).1` is always the identity matrix `1`. -/
@[simp, grind =]
theorem ku2AtShift_fst_fin_one {L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin 1)) (m : Fin L) :
    (ku2AtShift q₁ q₂ m).1 = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (ku2AtShift_fst_mem_specialOrthogonalGroup q₁ q₂ m)

/-- **Algorithm Kabsch–Umeyama with FFT (`KU2`)**: evaluates `ku2AtShift q₁ q₂ m` over all
candidate shift indices `m ∈ K_idx` (iterated in ascending order `K_idx.sort (· ≤ ·)`) and returns
the top `itop` shift-rotation couples `(m_i, R_i)` ordered by `maxtrace`. -/
@[expose] def kabschUmeyamaFFT {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    List (Fin L × Matrix (Fin d) (Fin d) ℝ) :=
  (selectTopCouples itop
    ((K_idx.sort (· ≤ ·)).map fun m ↦
      let res := ku2AtShift q₁ q₂ m
      (m, res.1, res.2))).map
    fun x ↦ (x.1, x.2.1)

/-- Definitional unfolding of `kabschUmeyamaFFT`. -/
theorem kabschUmeyamaFFT_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    kabschUmeyamaFFT K_idx itop q₁ q₂ =
      (selectTopCouples itop
        ((K_idx.sort (· ≤ ·)).map fun m ↦
          let res := ku2AtShift q₁ q₂ m
          (m, res.1, res.2))).map
        fun x ↦ (x.1, x.2.1) := rfl

/-- Number of couples returned by `kabschUmeyamaFFT` equals `min itop K_idx.card`. -/
@[simp, grind =]
theorem length_kabschUmeyamaFFT {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    (kabschUmeyamaFFT K_idx itop q₁ q₂).length = min itop K_idx.card := by
  rw [kabschUmeyamaFFT_def, List.length_map, length_selectTopCouples, List.length_map,
    Finset.length_sort]

/-- Every couple `(m, R)` returned by `kabschUmeyamaFFT` satisfies `m ∈ K_idx`,
`R = (ku2AtShift q₁ q₂ m).1`, and `R ∈ SO(d)`. -/
theorem mem_kabschUmeyamaFFT {d L : ℕ} [NeZero L]
    {K_idx : Finset (Fin L)} {itop : ℕ}
    {q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    {p : Fin L × Matrix (Fin d) (Fin d) ℝ}
    (hp : p ∈ kabschUmeyamaFFT K_idx itop q₁ q₂) :
    p.1 ∈ K_idx ∧
      p.2 = (ku2AtShift q₁ q₂ p.1).1 ∧
      p.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [kabschUmeyamaFFT_def, List.mem_map] at hp
  rcases hp with ⟨x, hx_sel, rfl⟩
  have hx_cand := mem_of_mem_selectTopCouples hx_sel
  rw [List.mem_map] at hx_cand
  rcases hx_cand with ⟨m, hm_sort, rfl⟩
  exact ⟨(Finset.mem_sort (· ≤ ·)).mp hm_sort, rfl,
    ku2AtShift_fst_mem_specialOrthogonalGroup q₁ q₂ m⟩

/-- In dimension `d = 1`, every couple `(m, R)` returned by `kabschUmeyamaFFT` has `R = 1`. -/
theorem kabschUmeyamaFFT_snd_eq_one_fin_one {L : ℕ} [NeZero L]
    {K_idx : Finset (Fin L)} {itop : ℕ}
    {q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin 1)}
    {p : Fin L × Matrix (Fin 1) (Fin 1) ℝ}
    (hp : p ∈ kabschUmeyamaFFT K_idx itop q₁ q₂) :
    p.2 = 1 := by
  rcases mem_kabschUmeyamaFFT hp with ⟨-, hR, -⟩
  rw [hR, ku2AtShift_fst_fin_one]

/-- When `q₁` is closed (`q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`), `(ku2AtShift q₁ q₂ m).1` globally maximizes
`R ↦ (R * (fftCrossCov q₁ q₂ m)ᵀ).trace` over all `R ∈ SO(d)`. -/
theorem ku2AtShift_maximizes_fftCrossCov_trace {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤
        ((ku2AtShift q₁ q₂ m).1 * (fftCrossCov q₁ q₂ m)ᵀ).trace := by
  have hmax : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (fftCrossCovDFT q₁ q₂ m)ᵀ).trace ≤
        ((ku2AtShift q₁ q₂ m).1 * (fftCrossCovDFT q₁ q₂ m)ᵀ).trace :=
    (kabsch_umeyama_maximizes_trace
      (isSVD_of_isFullSVD (Matrix.isFullSVD_canonicalFullSVD (fftCrossCovDFT q₁ q₂ m)))).2
  intro R hR
  rw [← fftCrossCovDFT_eq_fftCrossCov hq₁ q₂ m]
  exact hmax R hR

/-- When `q₁` is closed (`q₁ ⟨L, _⟩ = q₁ ⟨0, _⟩`), `(ku2AtShift q₁ q₂ m).1` globally minimizes
`discrShiftedRotEnergy q₁ q₂ m` over all `R ∈ SO(d)`. -/
theorem ku2AtShift_minimizes_discrShiftedRotEnergy {d L : ℕ} [NeZero L]
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrShiftedRotEnergy q₁ q₂ m (ku2AtShift q₁ q₂ m).1 ≤
        discrShiftedRotEnergy q₁ q₂ m R :=
  (minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace q₁ q₂ m
    (ku2AtShift_fst_mem_specialOrthogonalGroup q₁ q₂ m)).mpr
    (ku2AtShift_maximizes_fftCrossCov_trace hq₁ q₂ m)

/-- When `q₁` is closed, `(ku2AtShift q₁ q₂ m).1` globally minimizes the uniform trapezoidal
`discrRotEnergy` between `q₁` and `shiftedClosedNodes q₂ m` over `SO(d)`. -/
theorem ku2AtShift_minimizes_uniform_discrRotEnergy {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrRotEnergy (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m)
        (ku2AtShift q₁ q₂ m).1 ≤
        discrRotEnergy (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m) R := by
  intro R hR
  rw [← discrShiftedRotEnergy_eq_discrRotEnergy hN hq₁,
    ← discrShiftedRotEnergy_eq_discrRotEnergy hN hq₁]
  exact ku2AtShift_minimizes_discrShiftedRotEnergy hq₁ q₂ m R hR

/-- **Exact optimal trace agreement between `kabschUmeyama` and `ku2AtShift`**: when `q₁` is
closed, the optimal trace returned by `kabschUmeyama` with uniform trapezoidal weights on
`shiftedClosedNodes q₂ m` equals `(1 / L) * (ku2AtShift q₁ q₂ m).2`. -/
theorem kabschUmeyama_snd_eq_div_ku2AtShift_snd {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    (kabschUmeyama (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m)).2 =
      (1 / (L : ℝ)) * (ku2AtShift q₁ q₂ m).2 := by
  let w := (uniformUnitPartition hN).trapWeight
  let y := shiftedClosedNodes q₂ m
  let R₁ := (kabschUmeyama w q₁ y).1
  let R₂ := (ku2AtShift q₁ q₂ m).1
  have hR₁ : R₁ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    kabschUmeyama_fst_mem_specialOrthogonalGroup w q₁ y
  have hR₂ : R₂ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    ku2AtShift_fst_mem_specialOrthogonalGroup q₁ q₂ m
  have hcov : discrCrossCov w q₁ y = (1 / (L : ℝ)) • fftCrossCov q₁ q₂ m :=
    discrCrossCov_uniform_eq_smul_fftCrossCov hN hq₁ q₂ m
  have htr_scale : ∀ R : Matrix (Fin d) (Fin d) ℝ,
      (R * (discrCrossCov w q₁ y)ᵀ).trace =
        (1 / (L : ℝ)) * (R * (fftCrossCov q₁ q₂ m)ᵀ).trace := fun R ↦ by
    rw [hcov, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hle₁ : (1 / (L : ℝ)) * (R₂ * (fftCrossCov q₁ q₂ m)ᵀ).trace ≤
      (R₁ * (discrCrossCov w q₁ y)ᵀ).trace := by
    rw [← htr_scale R₂]; exact kabschUmeyama_maximizes_trace w q₁ y R₂ hR₂
  have hle₂ : (R₁ * (discrCrossCov w q₁ y)ᵀ).trace ≤
      (1 / (L : ℝ)) * (R₂ * (fftCrossCov q₁ q₂ m)ᵀ).trace := by
    rw [htr_scale R₁]
    exact mul_le_mul_of_nonneg_left (ku2AtShift_maximizes_fftCrossCov_trace hq₁ q₂ m R₁ hR₁)
      (one_div_nonneg.mpr (Nat.cast_nonneg L))
  rw [kabschUmeyama_snd, ku2AtShift_snd, fftCrossCovDFT_eq_fftCrossCov hq₁ q₂ m]
  exact le_antisymm hle₂ hle₁

/-- **Exact optimal energy agreement between `ku2AtShift` and `kabschUmeyama`**: when `q₁` is
closed, the rotation matrices returned by `ku2AtShift` and by sequential `kabschUmeyama` achieve
the exact same minimum rotational alignment energy. -/
theorem discrRotEnergy_ku2AtShift_eq_kabschUmeyama {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin L) :
    discrRotEnergy (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m)
      (ku2AtShift q₁ q₂ m).1 =
      discrRotEnergy (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m)
        (kabschUmeyama (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m)).1 := by
  let w := (uniformUnitPartition hN).trapWeight
  let y := shiftedClosedNodes q₂ m
  exact le_antisymm
    (ku2AtShift_minimizes_uniform_discrRotEnergy hN hq₁ q₂ m (kabschUmeyama w q₁ y).1
      (kabschUmeyama_fst_mem_specialOrthogonalGroup w q₁ y))
    (kabschUmeyama_minimizes_discrRotEnergy w q₁ y (ku2AtShift q₁ q₂ m).1
      (ku2AtShift_fst_mem_specialOrthogonalGroup q₁ q₂ m))

/-- **Exact selected-shift equivalence between `kabschUmeyamaFFT` (`KU2`) and sequential
`kabschUmeyama` (`KU`)**: when `q₁` is closed, `kabschUmeyamaFFT` selects the exact same ordered
list of top-`itop` starting-point shift indices `m ∈ K_idx` as running sequential `kabschUmeyama`
with uniform trapezoidal weights across `K_idx.sort (· ≤ ·)`. -/
theorem kabschUmeyamaFFT_shifts_eq_sequential_kabschUmeyama
    {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (itop : ℕ)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    (kabschUmeyamaFFT K_idx itop q₁ q₂).map Prod.fst =
      (selectTopCouples itop
        ((K_idx.sort (· ≤ ·)).map fun m ↦
          let res := kabschUmeyama (uniformUnitPartition hN).trapWeight q₁
            (shiftedClosedNodes q₂ m)
          (m, res.1, res.2))).map Prod.fst := by
  have hc : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))
  have hsymm := map_fst_selectTopCouples_eq_of_pos_scale_scores hc itop
    (K_idx.sort (· ≤ ·))
    (fun m ↦ kabschUmeyama (uniformUnitPartition hN).trapWeight q₁ (shiftedClosedNodes q₂ m))
    (fun m ↦ ku2AtShift q₁ q₂ m)
    (fun m _ ↦ kabschUmeyama_snd_eq_div_ku2AtShift_snd hN hq₁ q₂ m)
  rw [kabschUmeyamaFFT_def, List.map_map]
  exact hsymm.symm

/-- When `1 ≤ itop` and `K_idx` is nonempty, `kabschUmeyamaFFT K_idx itop q₁ q₂` is nonempty. -/
theorem kabschUmeyamaFFT_ne_nil {d L : ℕ} [NeZero L]
    {K_idx : Finset (Fin L)} (hK : K_idx.Nonempty) {itop : ℕ} (hitop : 1 ≤ itop)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    kabschUmeyamaFFT K_idx itop q₁ q₂ ≠ [] := by
  intro hemp
  have hlen := congrArg List.length hemp
  rw [length_kabschUmeyamaFFT, List.length_nil] at hlen
  have hcard : 0 < K_idx.card := Finset.card_pos.mpr hK
  omega

/-- **Joint global optimality of the top `kabschUmeyamaFFT` couple over `K_idx × SO(d)`**:
whenever `q₁` is closed, `1 ≤ itop`, and `K_idx` is nonempty, the leading couple `(m₀, R₀)`
returned by `kabschUmeyamaFFT K_idx itop q₁ q₂` lies in `K_idx × SO(d)` and globally minimizes
`discrShiftedRotEnergy q₁ q₂ m R` jointly across all shifts `m ∈ K_idx` and all rotations
`R ∈ SO(d)`. -/
theorem kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy {d L : ℕ} [NeZero L]
    {K_idx : Finset (Fin L)} (hK : K_idx.Nonempty) {itop : ℕ} (hitop : 1 ≤ itop)
    {q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : q₁ ⟨L, Nat.lt_succ_self L⟩ = q₁ ⟨0, Nat.zero_lt_succ L⟩)
    (q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :
    let hne := kabschUmeyamaFFT_ne_nil hK hitop q₁ q₂
    let top := (kabschUmeyamaFFT K_idx itop q₁ q₂).head hne
    top.1 ∈ K_idx ∧ top.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      ∀ m ∈ K_idx, ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
        discrShiftedRotEnergy q₁ q₂ top.1 top.2 ≤ discrShiftedRotEnergy q₁ q₂ m R := by
  intro hne top
  let cs := (K_idx.sort (· ≤ ·)).map fun m ↦
    let res := ku2AtShift q₁ q₂ m; (m, res.1, res.2)
  have hcs : cs ≠ [] := fun h0 ↦ by
    have hlen := congrArg List.length h0
    simp only [cs, List.length_map, Finset.length_sort, List.length_nil] at hlen
    exact (Finset.card_pos.mpr hK).ne' hlen
  have hsel_ne := selectTopCouples_ne_nil hitop hcs
  obtain ⟨htop_cand_mem, htop_cand_max⟩ := head_selectTopCouples_maximizes_score hitop hcs
  obtain ⟨x, xs, hsel_eq⟩ := List.exists_cons_of_ne_nil hsel_ne
  let topCand := (selectTopCouples itop cs).head hsel_ne
  have htopCand_eq : topCand = x := by
    change (selectTopCouples itop cs).head hsel_ne = x; simp only [hsel_eq, List.head_cons]
  have hk_eq : kabschUmeyamaFFT K_idx itop q₁ q₂ =
      (x.1, x.2.1) :: xs.map (fun z ↦ (z.1, z.2.1)) := by
    rw [kabschUmeyamaFFT_def]
    change (selectTopCouples itop cs).map (fun z ↦ (z.1, z.2.1)) = _
    rw [hsel_eq, List.map_cons]
  have htop_eq : top = (x.1, x.2.1) := by
    change (kabschUmeyamaFFT K_idx itop q₁ q₂).head hne = (x.1, x.2.1)
    simp only [hk_eq, List.head_cons]
  have hmem := mem_kabschUmeyamaFFT (List.head_mem hne)
  refine ⟨hmem.1, hmem.2.2, ?_⟩
  rw [jointly_minimizes_discrShiftedRotEnergy_iff_maximizes_fftCrossCov_trace K_idx q₁ q₂ top.1
    hmem.2.2]
  have hcand_eq : topCand = (top.1, (ku2AtShift q₁ q₂ top.1).1, (ku2AtShift q₁ q₂ top.1).2) := by
    rw [List.mem_map] at htop_cand_mem
    rcases htop_cand_mem with ⟨m, -, hm_eq⟩
    have hm_x : (m, (ku2AtShift q₁ q₂ m).1, (ku2AtShift q₁ q₂ m).2) = x :=
      hm_eq.trans htopCand_eq
    have hm_fst : m = top.1 :=
      (congrArg Prod.fst hm_x).trans (congrArg Prod.fst htop_eq).symm
    subst hm_fst; exact hm_eq.symm
  intro m hm R hR
  have hm_cand : (m, (ku2AtShift q₁ q₂ m).1, (ku2AtShift q₁ q₂ m).2) ∈ cs :=
    List.mem_map.mpr ⟨m, (Finset.mem_sort (· ≤ ·)).mpr hm, rfl⟩
  have hscore_le : (ku2AtShift q₁ q₂ m).2 ≤ topCand.2.2 := htop_cand_max _ hm_cand
  rw [hcand_eq] at hscore_le; dsimp only at hscore_le
  rw [ku2AtShift_snd, ku2AtShift_snd, fftCrossCovDFT_eq_fftCrossCov hq₁ q₂ m,
    fftCrossCovDFT_eq_fftCrossCov hq₁ q₂ top.1] at hscore_le
  rw [hmem.2.1]
  exact (ku2AtShift_maximizes_fftCrossCov_trace hq₁ q₂ m R hR).trans hscore_le

/-! ### 7. Concrete Non-Degenerate 3D Closed-Polygon Recovery Witness (`L = 4`, `N = 5`) -/

/-- Non-coplanar `5`-node (`L = 4`) closed-curve sample in `ℝ³` whose four distinct edge vectors
`(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, `(-1, -1, -1)` span `ℝ³` and sum to zero. -/
@[expose] def closedPolygon3DQ₂ (l : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  match l.1 with
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1]
  | 3 => WithLp.toLp 2 ![-1, -1, -1]
  | _ => WithLp.toLp 2 ![1, 0, 0]

/-- Definitional unfolding of `closedPolygon3DQ₂`. -/
theorem closedPolygon3DQ₂_def (l : Fin 5) :
    closedPolygon3DQ₂ l = match l.1 with
      | 0 => WithLp.toLp 2 ![1, 0, 0]
      | 1 => WithLp.toLp 2 ![0, 1, 0]
      | 2 => WithLp.toLp 2 ![0, 0, 1]
      | 3 => WithLp.toLp 2 ![-1, -1, -1]
      | _ => WithLp.toLp 2 ![1, 0, 0] := rfl

/-- Non-identity orientation-preserving 3D rotation matrix `R* ∈ SO(3)` cycling standard basis
coordinates (`e₀ ↦ e₁ ↦ e₂ ↦ e₀`). -/
@[expose] def closedPolygon3DRot : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `closedPolygon3DRot`. -/
theorem closedPolygon3DRot_def :
    closedPolygon3DRot = Matrix.of ![![(0 : ℝ), 0, 1], ![1, 0, 0], ![0, 1, 0]] := rfl

/-- Target `5`-node closed-curve sample in `ℝ³` obtained by cyclically shifting
`closedPolygon3DQ₂` by `m* = 2` and rotating by `closedPolygon3DRot ∈ SO(3)`. -/
@[expose] def closedPolygon3DQ₁ (l : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin closedPolygon3DRot (shiftedClosedNodes closedPolygon3DQ₂ ⟨2, by omega⟩ l)

/-- Definitional unfolding of `closedPolygon3DQ₁`. -/
theorem closedPolygon3DQ₁_def (l : Fin 5) :
    closedPolygon3DQ₁ l = Matrix.toEuclideanLin closedPolygon3DRot
      (shiftedClosedNodes closedPolygon3DQ₂ ⟨2, by omega⟩ l) := rfl

private lemma closedPolygon3DRot_mem_so3 :
    closedPolygon3DRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, by simp [closedPolygon3DRot_def, Matrix.det_fin_three]⟩
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [closedPolygon3DRot_def, Matrix.mul_apply, Fin.sum_univ_three]

private lemma norm_sq_toEuclideanLin_of_orth {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin R v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := fun w ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm, hnorm]
  change dotProduct (R *ᵥ v.ofLp) (R *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRtR, Matrix.vecMul_one]

private lemma norm_sq_fin_three (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma toEuclideanLin_basis_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    (Matrix.toEuclideanLin M (WithLp.toLp 2 ![1, 0, 0])) i = M i 0 ∧
      (Matrix.toEuclideanLin M (WithLp.toLp 2 ![0, 1, 0])) i = M i 1 ∧
      (Matrix.toEuclideanLin M (WithLp.toLp 2 ![0, 0, 1])) i = M i 2 := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma eq_singleton_head_of_length_eq_one {α : Type*} {l : List α}
    (hlen : l.length = 1) (hne : l ≠ []) : l = [l.head hne] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as =>
    have has : as = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst has; rfl

/-- **3D Closed-Polygon Recovery Witness (`L = 4`, `N = 5` in `ℝ³`)**: `closedPolygon3DQ₁` and
`closedPolygon3DQ₂` are closed, `closedPolygon3DRot ∈ SO(3)` is non-trivial, the unaligned energy
at `(m = 0, R = 1)` is strictly positive, and `kabschUmeyamaFFT Finset.univ 1` uniquely recovers
the exact shift-rotation pair `(2, closedPolygon3DRot)` with zero `discrShiftedRotEnergy`. -/
theorem kabschUmeyamaFFT_recovers_closedPolygon3D :
    closedPolygon3DQ₁ ⟨4, by omega⟩ = closedPolygon3DQ₁ ⟨0, by omega⟩ ∧
    closedPolygon3DQ₂ ⟨4, by omega⟩ = closedPolygon3DQ₂ ⟨0, by omega⟩ ∧
    closedPolygon3DRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    closedPolygon3DRot ≠ 1 ∧
    0 < discrShiftedRotEnergy closedPolygon3DQ₁ closedPolygon3DQ₂ ⟨0, by omega⟩ 1 ∧
    kabschUmeyamaFFT Finset.univ 1 closedPolygon3DQ₁ closedPolygon3DQ₂ =
      [(⟨2, by omega⟩, closedPolygon3DRot)] ∧
    discrShiftedRotEnergy closedPolygon3DQ₁ closedPolygon3DQ₂
      ⟨2, by omega⟩ closedPolygon3DRot = 0 := by
  have hq₁_closed : closedPolygon3DQ₁ ⟨4, by omega⟩ = closedPolygon3DQ₁ ⟨0, by omega⟩ := by
    simp [closedPolygon3DQ₁_def]
  have hq₂_closed : closedPolygon3DQ₂ ⟨4, by omega⟩ = closedPolygon3DQ₂ ⟨0, by omega⟩ := rfl
  have hR_so3 := closedPolygon3DRot_mem_so3
  have hR_ne : closedPolygon3DRot ≠ 1 := fun h1 ↦ by
    have h00 := congrFun (congrFun h1 0) 0; norm_num [closedPolygon3DRot_def] at h00
  have henergy_zero :
      discrShiftedRotEnergy closedPolygon3DQ₁ closedPolygon3DQ₂
        ⟨2, by omega⟩ closedPolygon3DRot = 0 := by
    simp [discrShiftedRotEnergy_def, closedPolygon3DQ₁_def]
  have henergy_pos :
      0 < discrShiftedRotEnergy closedPolygon3DQ₁ closedPolygon3DQ₂ ⟨0, by omega⟩ 1 := by
    rw [discrShiftedRotEnergy_def]; refine mul_pos (by norm_num) ?_
    let g : Fin 4 → ℝ := fun l ↦
      ‖closedPolygon3DQ₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
        Matrix.toEuclideanLin 1
          (shiftedClosedNodes closedPolygon3DQ₂ ⟨0, by omega⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2
    have hg1 : 0 < g ⟨1, by omega⟩ := by
      dsimp only [g]; rw [norm_sq_fin_three]
      simp only [PiLp.sub_apply, closedPolygon3DQ₁_def, closedPolygon3DQ₂_def,
        closedPolygon3DRot_def, shiftedClosedNodes_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact lt_of_lt_of_le hg1 (Finset.single_le_sum (f := g) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (⟨1, by omega⟩ : Fin 4)))
  have hK : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlen :
      (kabschUmeyamaFFT Finset.univ 1 closedPolygon3DQ₁ closedPolygon3DQ₂).length = 1 := by
    rw [length_kabschUmeyamaFFT]; simp
  have hne := kabschUmeyamaFFT_ne_nil hK le_rfl closedPolygon3DQ₁ closedPolygon3DQ₂
  let p₀ := (kabschUmeyamaFFT Finset.univ 1 closedPolygon3DQ₁ closedPolygon3DQ₂).head hne
  have hp₀_list : kabschUmeyamaFFT Finset.univ 1 closedPolygon3DQ₁ closedPolygon3DQ₂ = [p₀] :=
    eq_singleton_head_of_length_eq_one hlen hne
  obtain ⟨-, hp₀_so3, hp₀_min⟩ :=
    kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy hK le_rfl hq₁_closed closedPolygon3DQ₂
  have hp₀_energy_zero :
      discrShiftedRotEnergy closedPolygon3DQ₁ closedPolygon3DQ₂ p₀.1 p₀.2 = 0 :=
    le_antisymm
      ((hp₀_min ⟨2, by omega⟩ (Finset.mem_univ _) closedPolygon3DRot hR_so3).trans_eq henergy_zero)
      (discrShiftedRotEnergy_nonneg _ _ _ _)
  have hterm_zero : ∀ l : Fin 4,
      closedPolygon3DQ₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ =
        Matrix.toEuclideanLin p₀.2
          (shiftedClosedNodes closedPolygon3DQ₂ p₀.1 ⟨l.1, Nat.lt_succ_of_lt l.2⟩) := by
    have hsum_zero : (∑ l : Fin 4,
        ‖closedPolygon3DQ₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
          Matrix.toEuclideanLin p₀.2
            (shiftedClosedNodes closedPolygon3DQ₂ p₀.1 ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2) = 0 := by
      rw [discrShiftedRotEnergy_def] at hp₀_energy_zero; nlinarith
    intro l
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero l
        (Finset.mem_univ l))))
  have hm_eq : p₀.1 = ⟨2, by omega⟩ := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) (hterm_zero ⟨1, by omega⟩)
    dsimp only at h1
    rw [closedPolygon3DQ₁_def, norm_sq_toEuclideanLin_of_orth hR_so3.1,
      norm_sq_toEuclideanLin_of_orth hp₀_so3.1] at h1
    have hnorm3 : ‖shiftedClosedNodes closedPolygon3DQ₂ ⟨2, by omega⟩ ⟨1, by omega⟩‖ ^ 2 = 3 := by
      rw [shiftedClosedNodes_apply, norm_sq_fin_three]; norm_num [closedPolygon3DQ₂_def]
    rw [hnorm3] at h1
    rcases hp₀_eta : p₀ with ⟨⟨m, hm⟩, R₀⟩
    have h1' : 3 = ‖shiftedClosedNodes closedPolygon3DQ₂ ⟨m, hm⟩ ⟨1, by omega⟩‖ ^ 2 := by
      simpa only [hp₀_eta] using h1
    interval_cases m
    · rw [shiftedClosedNodes_apply, norm_sq_fin_three] at h1'
      norm_num [closedPolygon3DQ₂_def] at h1'
    · rw [shiftedClosedNodes_apply, norm_sq_fin_three] at h1'
      norm_num [closedPolygon3DQ₂_def] at h1'
    · rfl
    · rw [shiftedClosedNodes_apply, norm_sq_fin_three] at h1'
      norm_num [closedPolygon3DQ₂_def] at h1'
  have hR_eq : p₀.2 = closedPolygon3DRot := by
    have he₀ := hterm_zero ⟨2, by omega⟩
    have he₁ := hterm_zero ⟨3, by omega⟩
    have he₂ := hterm_zero ⟨0, by omega⟩
    rw [hm_eq] at he₀ he₁ he₂
    simp only [closedPolygon3DQ₁_def, shiftedClosedNodes_apply, closedPolygon3DQ₂_def]
      at he₀ he₁ he₂
    ext i j; fin_cases j
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) he₀.symm
      rwa [(toEuclideanLin_basis_fin_three p₀.2 i).1,
        (toEuclideanLin_basis_fin_three closedPolygon3DRot i).1] at hi
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) he₁.symm
      rwa [(toEuclideanLin_basis_fin_three p₀.2 i).2.1,
        (toEuclideanLin_basis_fin_three closedPolygon3DRot i).2.1] at hi
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) he₂.symm
      rwa [(toEuclideanLin_basis_fin_three p₀.2 i).2.2,
        (toEuclideanLin_basis_fin_three closedPolygon3DRot i).2.2] at hi
  have hp₀_eq : p₀ = (⟨2, by omega⟩, closedPolygon3DRot) := Prod.ext hm_eq hR_eq
  rw [hp₀_eq] at hp₀_list
  exact ⟨hq₁_closed, hq₂_closed, hR_so3, hR_ne, henergy_pos, hp₀_list, henergy_zero⟩

end Papers.arxiv_2409_19380
