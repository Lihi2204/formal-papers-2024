module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v2), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.SCASurrogate
public import Mathlib.Topology.Order.Compact

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Semidefinite Relaxation Tightness and SCA Algorithm

This module formalizes the remaining components of Section III-A2 (`MA_ISAC.tex:272-302`) of
`arXiv:2412.19470v2` (*Movable Antenna-Aided Near-Field Integrated Sensing and Communication*):
constructive rank-one covariance reduction for positive semidefinite matrices, convexity,
nonemptiness, Slater interior feasibility, and compactness of the relaxed semidefinite
programming feasible set, Proposition 2 (`MA_ISAC.tex:278-280`) on rank-one SDR tightness and
global optimality over all relaxed feasible points, and Algorithm 1 (`\label{SCA}`,
`MA_ISAC.tex:285-302`) with its finite-horizon feasibility and monotonic ascent guarantees.

## Main declarations

- `Papers.arxiv_2412_19470.cauchy_schwarz_posSemidef`, `sdrRankOneBeamformer`,
  `sdrRankOneCov`, `posSemidef_sub_sdrRankOneCov`, `quadForm_sdrRankOneCov_self`,
  `sdrRankOneLiftS`, `txCovarianceMat_sdrRankOneLift`, `isFeasibleDLCovariance_sdrRankOneLift`,
  `hatWSR_sdrRankOneLift`, `coherentHatWSR_sdrRankOneLift`,
  `weightedSumRateMat_sdrRankOneLift`: constructive rank-one covariance reduction preserving
  the total transmit covariance $\mathbf{R}$, feasibility C3a--C3b, both SCA surrogates, and
  `weightedSumRateMat` when $L \ge 1$.
- `Papers.arxiv_2412_19470.sdrFeasibleSet`, `convex_sdrFeasibleSet`,
  `zero_mem_sdrFeasibleSet`, `slater_mem_sdrFeasibleSet`, `isCompact_sdrFeasibleSet`,
  `exists_isMaxOn_coherentHatWSR_sdr`, `exists_isMaxOn_hatWSR_sdr`,
  `proposition2_sdr_rankOne_optimal`, `proposition2_hatWSR_rankOne_optimal`: compactness,
  Slater strict feasibility, extreme-value attainment, and Proposition 2 rank-one SDR tightness.
- `Papers.arxiv_2412_19470.IsSCAStep`, `scaStep`, `scaLoop`, `algorithm1SCA`,
  `algorithm1SCA_feasible`, `algorithm1SCA_mono`: finite-horizon SCA loop
  with tolerance-gated early stopping, C3/C4 feasibility, and monotonic `weightedSumRate`
  ascent.

## Source correspondence

- Section III-A2, `MA_ISAC.tex:272-302`, equation (39), Proposition 2
  (`MA_ISAC.tex:278-280`), Algorithm 1 (`\label{SCA}`, `MA_ISAC.tex:285-302`).

## Formalization Notes

None for Section III-A2 (`MA_ISAC.tex:272-302`), subject to the ISAC standing setting $L \ge 1$
(`MA_ISAC.tex:69`, modeled by `[NeZero L]`) under which excess rank in $\mathbf{W}_k$ is
absorbed into $\mathbf{S}_0$ while preserving $\mathbf{R}$ identically.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace Matrix.Norms.Elementwise

noncomputable section

/-! ### Part 1: PSD Cauchy--Schwarz and Constructive Rank-One Reduction -/

section RankOneReduction

private lemma star_mul_self_eq_norm_sq' (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.conj_mul']
  norm_cast

private lemma inner_eq_star_dot' {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma quadForm_add_smul_herm {n : Type*} [Fintype n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (x y : EuclideanSpace ℂ n) (c : ℂ) :
    quadForm Q (x + c • y) =
      quadForm Q x + 2 * (c * (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))).re + ‖c‖ ^ 2 * quadForm Q y := by
  have hsymm : star y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = star (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
    symm
    calc star (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))
        = star (Q *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      _ = star y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
          rw [Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec]
  set z : ℂ := star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)
  have hexp : star (x + c • y).ofLp ⬝ᵥ (Q *ᵥ (x + c • y).ofLp) = (star x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) +
      c * z + star (c * z) + ((‖c‖ ^ 2 : ℝ) : ℂ) * (star y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
    change star (x.ofLp + c • y.ofLp) ⬝ᵥ (Q *ᵥ (x.ofLp + c • y.ofLp)) = _
    rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsymm, star_mul, ← mul_assoc,
      star_mul_self_eq_norm_sq']
    ring
  rw [quadForm_def, quadForm_def, quadForm_def, hexp]
  simp only [RCLike.re_eq_complex_re, RCLike.star_def, Complex.add_re, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Sesquilinear Cauchy--Schwarz inequality $|u^H W v|^2 \le (u^H W u)(v^H W v)$ for a
positive semidefinite matrix $W \succeq \mathbf{0}$. -/
theorem cauchy_schwarz_posSemidef {n : Type*} [Fintype n] {W : Matrix n n ℂ}
    (hW : W.PosSemidef) (u v : EuclideanSpace ℂ n) :
    ‖star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp)‖ ^ 2 ≤ quadForm W u * quadForm W v := by
  set z : ℂ := star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp)
  have hquad : ∀ r : ℝ, 0 ≤ quadForm W u - 2 * r * ‖z‖ ^ 2 + r ^ 2 * ‖z‖ ^ 2 * quadForm W v := by
    intro r
    set c : ℂ := -(r : ℂ) * star z
    have h0 := quadForm_nonneg_of_posSemidef hW (u + c • v)
    have hc : c * z = -((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      calc c * z = -(r : ℂ) * (star z * z) := by dsimp [c]; ring
        _ = -((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [star_mul_self_eq_norm_sq']; push_cast; ring
    have hn : ‖c‖ = |r| * ‖z‖ := by
      rw [show c = -(r : ℂ) * star z from rfl, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, norm_star]
    rw [quadForm_add_smul_herm hW.isHermitian, hc, Complex.neg_re, Complex.ofReal_re, hn,
      mul_pow, sq_abs] at h0
    linarith
  rcases (quadForm_nonneg_of_posSemidef hW v).eq_or_lt with hv0 | hv_pos
  · rw [← hv0, mul_zero]
    by_cases hz : z = 0
    · simp [hz]
    · exfalso
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have h0 := hquad ((quadForm W u + 1) / (2 * ‖z‖ ^ 2))
      rw [← hv0, mul_zero, add_zero] at h0
      have h1 : 2 * ((quadForm W u + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = quadForm W u + 1 := by
        field_simp [hz2.ne']
      linarith
  · have h0 := hquad (quadForm W v)⁻¹
    have h1 : 2 * (quadForm W v)⁻¹ * ‖z‖ ^ 2 -
        (quadForm W v)⁻¹ ^ 2 * ‖z‖ ^ 2 * quadForm W v = ‖z‖ ^ 2 / quadForm W v := by
      field_simp [hv_pos.ne']
      ring
    exact (div_le_iff₀ hv_pos).mp (by linarith)

/-- Constructive rank-one projection vector for $\mathbf{W} \succeq \mathbf{0}$ along channel
$\mathbf{h}$: $\mathbf{0}$ if $\mathbf{h}^H \mathbf{W} \mathbf{h} = 0$, and
$(\mathbf{h}^H \mathbf{W} \mathbf{h})^{-1/2} \mathbf{W}\mathbf{h}$ otherwise. -/
def sdrRankOneBeamformer {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  if quadForm W h = 0 then 0
  else ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) • WithLp.toLp 2 (W *ᵥ h.ofLp)

theorem sdrRankOneBeamformer_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) :
    sdrRankOneBeamformer W h =
      if quadForm W h = 0 then 0
      else ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) • WithLp.toLp 2 (W *ᵥ h.ofLp) := by
  rfl

theorem sdrRankOneBeamformer_of_eq_zero {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    {h : EuclideanSpace ℂ (Fin N)} (h0 : quadForm W h = 0) :
    sdrRankOneBeamformer W h = 0 := by
  rw [sdrRankOneBeamformer_def]
  exact ite_eq_left_iff.mpr fun hne => (hne h0).elim

theorem sdrRankOneBeamformer_of_ne_zero {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    {h : EuclideanSpace ℂ (Fin N)} (hne : quadForm W h ≠ 0) :
    sdrRankOneBeamformer W h =
      ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) • WithLp.toLp 2 (W *ᵥ h.ofLp) := by
  rw [sdrRankOneBeamformer_def]
  exact ite_eq_right_iff.mpr fun h0 => (hne h0).elim

/-- Constructive rank-at-most-one covariance matrix
$\mathbf{W}' = \mathbf{w}' (\mathbf{w}')^H$ obtained from `sdrRankOneBeamformer`. -/
def sdrRankOneCov {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  outerProd (sdrRankOneBeamformer W h) (sdrRankOneBeamformer W h)

theorem sdrRankOneCov_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) :
    sdrRankOneCov W h = outerProd (sdrRankOneBeamformer W h) (sdrRankOneBeamformer W h) := by
  rfl

/-- `sdrRankOneCov W h` is positive semidefinite. -/
theorem posSemidef_sdrRankOneCov {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) : (sdrRankOneCov W h).PosSemidef := by
  rw [sdrRankOneCov_def]
  exact posSemidef_outerProd_self (sdrRankOneBeamformer W h)

/-- `sdrRankOneCov W h` has matrix rank at most $1$. -/
theorem rank_sdrRankOneCov_le_one {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (h : EuclideanSpace ℂ (Fin N)) : (sdrRankOneCov W h).rank ≤ 1 := by
  rw [sdrRankOneCov_def]
  exact rank_outerProd_le_one _ _

/-- For $\mathbf{W} \succeq \mathbf{0}$, the residual $\mathbf{W} - \mathbf{W}'$ is positive
semidefinite (`sdrRankOneCov W h ⪯ W`). -/
theorem posSemidef_sub_sdrRankOneCov {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (h : EuclideanSpace ℂ (Fin N)) :
    (W - sdrRankOneCov W h).PosSemidef := by
  have hHerm : (W - sdrRankOneCov W h).IsHermitian :=
    hW.isHermitian.sub (posSemidef_sdrRankOneCov W h).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  set u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
  have hu : u.ofLp = x := rfl
  have hre : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian →
      star x ⬝ᵥ (Q *ᵥ x) = (quadForm Q u : ℂ) := fun Q hQ => by
    rw [← hu]
    exact (coe_quadForm_of_isHermitian hQ u).symm
  rw [hre W hW.isHermitian,
    hre (sdrRankOneCov W h) (posSemidef_sdrRankOneCov W h).isHermitian, Complex.real_le_real]
  by_cases h0 : quadForm W h = 0
  · rw [sdrRankOneCov_def, sdrRankOneBeamformer_of_eq_zero h0, outerProd_zero_left,
      quadForm_zero_left]
    exact quadForm_nonneg_of_posSemidef hW u
  · have hpos : 0 < quadForm W h :=
      lt_of_le_of_ne (quadForm_nonneg_of_posSemidef hW h) (Ne.symm h0)
    rw [sdrRankOneCov_def, sdrRankOneBeamformer_of_ne_zero h0, outerProd_smul_left,
      outerProd_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal]
    have hc : ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) *
        ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) = ((1 / quadForm W h : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    rw [hc, quadForm_smul_real_left, quadForm_outerProd_self]
    have hdot : inner ℂ (WithLp.toLp 2 (W *ᵥ h.ofLp) : EuclideanSpace ℂ (Fin N)) u =
        star (star u.ofLp ⬝ᵥ (W *ᵥ h.ofLp)) := by
      rw [inner_eq_star_dot']
      change star (W *ᵥ h.ofLp) ⬝ᵥ u.ofLp = _
      rw [Matrix.star_dotProduct, dotProduct_comm]
    rw [hdot, norm_star, one_div, inv_mul_le_iff₀ hpos, mul_comm]
    exact cauchy_schwarz_posSemidef hW u h

/-- Exact signal-power preservation $\mathbf{h}^H \mathbf{W}' \mathbf{h} =
\mathbf{h}^H \mathbf{W} \mathbf{h}$ under `sdrRankOneCov`. -/
theorem quadForm_sdrRankOneCov_self {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (h : EuclideanSpace ℂ (Fin N)) :
    quadForm (sdrRankOneCov W h) h = quadForm W h := by
  by_cases h0 : quadForm W h = 0
  · rw [sdrRankOneCov_def, sdrRankOneBeamformer_of_eq_zero h0, outerProd_zero_left,
      quadForm_zero_left, h0]
  · have hpos : 0 < quadForm W h :=
      lt_of_le_of_ne (quadForm_nonneg_of_posSemidef hW h) (Ne.symm h0)
    rw [sdrRankOneCov_def, sdrRankOneBeamformer_of_ne_zero h0, outerProd_smul_left,
      outerProd_smul_right, smul_smul, Complex.star_def, Complex.conj_ofReal]
    have hc : ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) *
        ((1 / Real.sqrt (quadForm W h) : ℝ) : ℂ) = ((1 / quadForm W h : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    rw [hc, quadForm_smul_real_left, quadForm_outerProd_self]
    have hinner : inner ℂ (WithLp.toLp 2 (W *ᵥ h.ofLp) : EuclideanSpace ℂ (Fin N)) h =
        (quadForm W h : ℂ) := by
      rw [inner_eq_star_dot']
      change star (W *ᵥ h.ofLp) ⬝ᵥ h.ofLp = _
      rw [Matrix.star_mulVec, hW.isHermitian.eq, ← Matrix.dotProduct_mulVec]
      exact (coe_quadForm_of_isHermitian hW.isHermitian h).symm
    rw [hinner, Complex.norm_of_nonneg hpos.le]
    field_simp [hpos.ne']

/-- Trace of the rank-one covariance matrix satisfies $\|\mathbf{w}'\|_2^2 =
\mathrm{Re}\,\mathrm{Tr}(\mathbf{W}') \le \mathrm{Re}\,\mathrm{Tr}(\mathbf{W})$. -/
theorem norm_sq_sdrRankOneBeamformer_le_trace {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (h : EuclideanSpace ℂ (Fin N)) :
    ‖sdrRankOneBeamformer W h‖ ^ 2 ≤ RCLike.re W.trace := by
  have htr : 0 ≤ RCLike.re (W - sdrRankOneCov W h).trace :=
    (RCLike.nonneg_iff.mp (by simpa using (posSemidef_sub_sdrRankOneCov hW h).trace_nonneg)).1
  rw [Matrix.trace_sub, map_sub, sub_nonneg, sdrRankOneCov_def,
    rclike_re_trace_outerProd_self] at htr
  exact htr

/-- Constructive rank-one lift of the sensing covariance family when $L \ge 1$ (`[NeZero L]`):
shifts the excess PSD covariance $\sum_{k \in \mathcal{K}} (\mathbf{W}_k - \mathbf{W}'_k)$ into
$\mathbf{S}_0$, keeping all other $\mathbf{S}_l$ ($l \ne 0$) unchanged. -/
def sdrRankOneLiftS {N K L : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (l : Fin L) : Matrix (Fin N) (Fin N) ℂ :=
  if l = 0 then S 0 + ∑ k, (W k - sdrRankOneCov (W k) (h k)) else S l

theorem sdrRankOneLiftS_def {N K L : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    sdrRankOneLiftS S W h l =
      if l = 0 then S 0 + ∑ k, (W k - sdrRankOneCov (W k) (h k)) else S l := by
  rfl

private lemma posSemidef_finset_sum_sdr {m ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

/-- Each lifted sensing covariance matrix `sdrRankOneLiftS S W h l` is positive semidefinite. -/
theorem posSemidef_sdrRankOneLiftS {N K L : ℕ} [NeZero L]
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ l, (S l).PosSemidef)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k, (W k).PosSemidef)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    (sdrRankOneLiftS S W h l).PosSemidef := by
  rw [sdrRankOneLiftS_def]
  split_ifs with hl
  · exact (hS 0).add (posSemidef_finset_sum_sdr Finset.univ _ fun k _ =>
      posSemidef_sub_sdrRankOneCov (hW k) (h k))
  · exact hS l

/-- The sum of the lifted sensing covariances equals
$\sum_l \mathbf{S}_l + \sum_k (\mathbf{W}_k - \mathbf{W}'_k)$. -/
theorem sum_sdrRankOneLiftS {N K L : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) :
    (∑ l, sdrRankOneLiftS S W h l) =
      (∑ l, S l) + ∑ k, (W k - sdrRankOneCov (W k) (h k)) := by
  classical
  let D : Matrix (Fin N) (Fin N) ℂ := ∑ k, (W k - sdrRankOneCov (W k) (h k))
  have hcongr : ∑ l : Fin L, sdrRankOneLiftS S W h l =
      ∑ l : Fin L, (S l + if l = 0 then D else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sdrRankOneLiftS_def]
    split_ifs with hl
    · simp [hl, D]
    · simp
  rw [hcongr, Finset.sum_add_distrib]
  simp [D]

/-- Exact transmit covariance preservation:
`txCovarianceMat (sdrRankOneLiftS S W h) (fun k => sdrRankOneCov (W k) (h k)) =
txCovarianceMat S W`. -/
theorem txCovarianceMat_sdrRankOneLift {N K L : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) :
    txCovarianceMat (sdrRankOneLiftS S W h) (fun k => sdrRankOneCov (W k) (h k)) =
      txCovarianceMat S W := by
  rw [txCovarianceMat_def, txCovarianceMat_def, sum_sdrRankOneLiftS, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => sub_add_cancel _ _

/-- Exact transmit covariance preservation in beamformer form via `sdrRankOneBeamformer`. -/
theorem txCovariance_sdrRankOneLift {N K L : ℕ} [NeZero L]
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) :
    txCovariance (sdrRankOneLiftS S W h) (fun k => sdrRankOneBeamformer (W k) (h k)) =
      txCovarianceMat S W := by
  rw [← txCovarianceMat_outerProd]
  exact txCovarianceMat_sdrRankOneLift S W h

/-- Preserves C3a--C3b (`IsFeasibleDLCovariance`) and satisfies rank-1 constraint C3c
(`IsRankOneFamily`) under `[NeZero L]`. -/
theorem isFeasibleDLCovariance_sdrRankOneLift {N K L : ℕ} [NeZero L] {P_D_max : ℝ}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hfeas : IsFeasibleDLCovariance P_D_max S W) (h : Fin K → EuclideanSpace ℂ (Fin N)) :
    IsFeasibleDLCovariance P_D_max (sdrRankOneLiftS S W h)
        (fun k => sdrRankOneCov (W k) (h k)) ∧
      IsRankOneFamily (fun k => sdrRankOneCov (W k) (h k)) := by
  rcases (isFeasibleDLCovariance_iff P_D_max S W).mp hfeas with ⟨hS, hW, hP⟩
  refine ⟨(isFeasibleDLCovariance_iff _ _ _).mpr ⟨posSemidef_sdrRankOneLiftS hS hW h,
    fun k => posSemidef_sdrRankOneCov (W k) (h k), ?_⟩,
    (isRankOneFamily_iff _).mpr fun k => rank_sdrRankOneCov_le_one (W k) (h k)⟩
  have hcov := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => RCLike.re M.trace)
    (txCovarianceMat_sdrRankOneLift S W h)
  rw [txCovarianceMat_def, txCovarianceMat_def, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_sum, Matrix.trace_sum, Matrix.trace_sum,
    map_add, map_add, map_sum, map_sum, map_sum, map_sum] at hcov
  linarith

/-- C3 beamforming feasibility of `(sdrRankOneLiftS S W h, fun k => sdrRankOneBeamformer (W k)
(h k))` from C3a--C3b covariance feasibility `(S, W)`. -/
theorem isFeasibleDLBeamforming_sdrRankOneLift {N K L : ℕ} [NeZero L] {P_D_max : ℝ}
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hfeas : IsFeasibleDLCovariance P_D_max S W) (h : Fin K → EuclideanSpace ℂ (Fin N)) :
    IsFeasibleDLBeamforming P_D_max (sdrRankOneLiftS S W h)
      (fun k => sdrRankOneBeamformer (W k) (h k)) := by
  rw [← isFeasibleDLBeamforming_iff_outerProd]
  exact isFeasibleDLCovariance_sdrRankOneLift hfeas h

private lemma hatBeta3_sdrRankOneLift {N K J L : ℕ} [NeZero L]
    (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N)) (sigmaD_sq : Fin K → ℝ)
    (x_c : SCAVars N K J L) (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k, (W k).PosSemidef) (p : Fin J → ℝ) :
    hatBeta3 wD h sigmaD_sq x_c
        (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      hatBeta3 wD h sigmaD_sq x_c (S, W, p) := by
  let S' : Fin L → Matrix (Fin N) (Fin N) ℂ := sdrRankOneLiftS S W h
  let W' : Fin K → Matrix (Fin N) (Fin N) ℂ := fun k => sdrRankOneCov (W k) (h k)
  let G_S : Matrix (Fin N) (Fin N) ℂ := gradBeta3S wD h sigmaD_sq x_c
  let G_W : Fin K → Matrix (Fin N) (Fin N) ℂ := gradBeta3W wD h sigmaD_sq x_c
  have hdiff : scaGradCLM (fun _ => G_S) G_W (fun _ => 0) ((S', W', p) - x_c) -
      scaGradCLM (fun _ => G_S) G_W (fun _ => 0) ((S, W, p) - x_c) =
      scaGradCLM (fun _ => G_S) G_W (fun _ : Fin J => 0) (S' - S, W' - W, (0 : Fin J → ℝ)) := by
    rw [← map_sub]
    congr 1
    ext <;> simp
  suffices h0 : scaGradCLM (fun _ => G_S) G_W (fun _ : Fin J => 0)
      (S' - S, W' - W, (0 : Fin J → ℝ)) = 0 by
    rw [hatBeta3_def, hatBeta3_def]
    linarith [hdiff]
  have hsumS : ∑ l : Fin L, RCLike.re (G_Sᴴ * (S' l - S l)).trace =
      RCLike.re (G_Sᴴ * ((∑ l, S' l) - ∑ l, S l)).trace := by
    rw [← Finset.sum_sub_distrib, ← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have hsubS : (∑ l : Fin L, S' l) - ∑ l : Fin L, S l =
      ∑ k : Fin K, (W k - W' k) := by
    rw [sum_sdrRankOneLiftS S W h, add_sub_cancel_left]
  have hsplit : ∀ k : Fin K, G_W k = G_S -
      ((wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k : ℝ) : ℂ) • outerProd (h k) (h k) :=
    fun k => (sub_sub_cancel G_S (G_W k)).symm.trans
      (congrArg (G_S - ·) (gradBeta3S_sub_gradBeta3W wD h sigmaD_sq x_c k))
  have hsumW : ∑ k : Fin K, RCLike.re ((G_W k)ᴴ * (W' k - W k)).trace =
      (∑ k, RCLike.re (G_Sᴴ * (W' k - W k)).trace) -
        ∑ k, (wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k) *
          (quadForm (W' k) (h k) - quadForm (W k) (h k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsplit k, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, sub_mul, Matrix.trace_sub, map_sub, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    rw [show RCLike.re (((wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k : ℝ) : ℂ) *
          ((outerProd (h k) (h k))ᴴ * (W' k - W k)).trace) =
        (wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k) *
          RCLike.re (((outerProd (h k) (h k))ᴴ * (W' k - W k)).trace) from
      RCLike.re_ofReal_mul _ _]
    rw [conjTranspose_outerProd]
    congr 1
    rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.trace_sub, map_sub,
      re_trace_mul_outerProd, re_trace_mul_outerProd]
  have hvanish : ∀ k : Fin K, quadForm (W' k) (h k) - quadForm (W k) (h k) = 0 := fun k => by
    rw [quadForm_sdrRankOneCov_self (hW k) (h k), sub_self]
  have hS_W : (∑ l, RCLike.re (G_Sᴴ * (S' l - S l)).trace) +
      ∑ k, RCLike.re (G_Sᴴ * (W' k - W k)).trace = 0 := by
    rw [hsumS, hsubS]
    have hzero : (∑ k : Fin K, ((W k - W' k) + (W' k - W k))) = 0 :=
      Finset.sum_eq_zero fun k _ => (sub_add_sub_cancel (W k) (W' k) (W k)).trans (sub_self (W k))
    have h1 : RCLike.re (G_Sᴴ * ∑ k : Fin K, (W k - W' k)).trace +
        ∑ k : Fin K, RCLike.re (G_Sᴴ * (W' k - W k)).trace =
        RCLike.re (G_Sᴴ * ((∑ k : Fin K, (W k - W' k)) + ∑ k : Fin K, (W' k - W k))).trace := by
      rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← map_add, ← Matrix.trace_add,
        ← Matrix.mul_add]
    have h2 : (∑ k : Fin K, (W k - W' k)) + ∑ k : Fin K, (W' k - W k) = 0 := by
      rw [← Finset.sum_add_distrib, hzero]
    rw [h1, h2, Matrix.mul_zero, Matrix.trace_zero, map_zero]
  have hsum_zero : ∑ k, (wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k) *
      (quadForm (W' k) (h k) - quadForm (W k) (h k)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hvanish k, mul_zero]
  simp only [scaGradCLM_apply, Pi.sub_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsumW]
  linarith

private lemma scaGradCLM_eq_cov_sdr {N K J L : ℕ} [NeZero L]
    (G_cov : Matrix (Fin N) (Fin N) ℂ) (g_P : Fin J → ℝ)
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (p : Fin J → ℝ) (x_c : SCAVars N K J L) :
    scaGradCLM (fun _ => G_cov) (fun _ => G_cov) g_P
        ((sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) - x_c) =
      scaGradCLM (fun _ => G_cov) (fun _ => G_cov) g_P ((S, W, p) - x_c) := by
  simp only [scaGradCLM_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  have hSW : (∑ l : Fin L, RCLike.re (G_covᴴ * (sdrRankOneLiftS S W h l - x_c.1 l)).trace) +
      (∑ k : Fin K, RCLike.re (G_covᴴ * (sdrRankOneCov (W k) (h k) - x_c.2.1 k)).trace) =
      (∑ l : Fin L, RCLike.re (G_covᴴ * (S l - x_c.1 l)).trace) +
        (∑ k : Fin K, RCLike.re (G_covᴴ * (W k - x_c.2.1 k)).trace) := by
    simp only [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, Finset.sum_sub_distrib]
    have hcov : ((∑ l, sdrRankOneLiftS S W h l) + ∑ k, sdrRankOneCov (W k) (h k)) =
        (∑ l, S l) + ∑ k, W k := by
      rw [← txCovarianceMat_def, ← txCovarianceMat_def, txCovarianceMat_sdrRankOneLift]
    have hsum_eq : ((∑ l, sdrRankOneLiftS S W h l) - ∑ l, x_c.1 l) +
        ((∑ k, sdrRankOneCov (W k) (h k)) - ∑ k, x_c.2.1 k) =
        ((∑ l, S l) - ∑ l, x_c.1 l) + ((∑ k, W k) - ∑ k, x_c.2.1 k) := by
      calc ((∑ l, sdrRankOneLiftS S W h l) - ∑ l, x_c.1 l) +
            ((∑ k, sdrRankOneCov (W k) (h k)) - ∑ k, x_c.2.1 k)
          = ((∑ l, sdrRankOneLiftS S W h l) + ∑ k, sdrRankOneCov (W k) (h k)) -
              ((∑ l, x_c.1 l) + ∑ k, x_c.2.1 k) := by abel
        _ = ((∑ l, S l) + ∑ k, W k) - ((∑ l, x_c.1 l) + ∑ k, x_c.2.1 k) := by rw [hcov]
        _ = ((∑ l, S l) - ∑ l, x_c.1 l) + ((∑ k, W k) - ∑ k, x_c.2.1 k) := by abel
    have hsplit_left : RCLike.re (G_covᴴ * ((∑ l, sdrRankOneLiftS S W h l) - ∑ l, x_c.1 l)).trace +
        RCLike.re (G_covᴴ * ((∑ k, sdrRankOneCov (W k) (h k)) - ∑ k, x_c.2.1 k)).trace =
        RCLike.re (G_covᴴ * (((∑ l, sdrRankOneLiftS S W h l) - ∑ l, x_c.1 l) +
          ((∑ k, sdrRankOneCov (W k) (h k)) - ∑ k, x_c.2.1 k))).trace := by
      rw [← map_add, ← Matrix.trace_add, ← Matrix.mul_add]
    have hsplit_right : RCLike.re (G_covᴴ * ((∑ l, S l) - ∑ l, x_c.1 l)).trace +
        RCLike.re (G_covᴴ * ((∑ k, W k) - ∑ k, x_c.2.1 k)).trace =
        RCLike.re (G_covᴴ * (((∑ l, S l) - ∑ l, x_c.1 l) +
          ((∑ k, W k) - ∑ k, x_c.2.1 k))).trace := by
      rw [← map_add, ← Matrix.trace_add, ← Matrix.mul_add]
    linarith [congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => RCLike.re (G_covᴴ * M).trace) hsum_eq]
  linarith

/-- Exact preservation of the printed SCA surrogate `hatWSR` under the rank-one lift. -/
theorem hatWSR_sdrRankOneLift {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k, (W k).PosSemidef) (p : Fin J → ℝ) :
    hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c
        (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (S, W, p) := by
  have hcov := txCovarianceMat_sdrRankOneLift S W h
  have ha1 : alpha1 wS f G H_SI sigmaBS_sq u
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      alpha1 wS f G H_SI sigmaBS_sq u (S, W, p) := by
    simp only [alpha1_def, hcov]
  have ha2 : alpha2 wU f G H_SI sigmaBS_sq b
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      alpha2 wU f G H_SI sigmaBS_sq b (S, W, p) := by
    simp only [alpha2_def, hcov]
  have ha3 : alpha3 wD h sigmaD_sq
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      alpha3 wD h sigmaD_sq (S, W, p) := by
    simp only [alpha3_def, hcov]
  have hb1 : hatBeta1 wS f G H_SI sigmaBS_sq u x_c
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      hatBeta1 wS f G H_SI sigmaBS_sq u x_c (S, W, p) := by
    rw [hatBeta1_def, hatBeta1_def, scaGradCLM_eq_cov_sdr]
  have hb2 : hatBeta2 wU f G H_SI sigmaBS_sq b x_c
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      hatBeta2 wU f G H_SI sigmaBS_sq b x_c (S, W, p) := by
    rw [hatBeta2_def, hatBeta2_def, scaGradCLM_eq_cov_sdr]
  have hb3 := hatBeta3_sdrRankOneLift wD h sigmaD_sq x_c S hW p
  rw [hatWSR_def, hatWSR_def, ha1, ha2, ha3, hb1, hb2, hb3]

/-- Exact preservation of the coherent SCA surrogate `coherentHatWSR` under the rank-one lift. -/
theorem coherentHatWSR_sdrRankOneLift {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hW : ∀ k, (W k).PosSemidef) (p : Fin J → ℝ) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c
        (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (S, W, p) := by
  have hcov := txCovarianceMat_sdrRankOneLift S W h
  have ha1 : coherentAlpha1 wS f G H_SI sigmaBS_sq u
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      coherentAlpha1 wS f G H_SI sigmaBS_sq u (S, W, p) := by
    simp only [coherentAlpha1_def, hcov]
  have ha2 : coherentAlpha2 wU f G H_SI sigmaBS_sq b
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      coherentAlpha2 wU f G H_SI sigmaBS_sq b (S, W, p) := by
    simp only [coherentAlpha2_def, hcov]
  have ha3 : alpha3 wD h sigmaD_sq
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      alpha3 wD h sigmaD_sq (S, W, p) := by
    simp only [alpha3_def, hcov]
  have hb1 : coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c (S, W, p) := by
    rw [coherentHatBeta1_def, coherentHatBeta1_def, scaGradCLM_eq_cov_sdr]
  have hb2 : coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c
      (sdrRankOneLiftS S W h, fun k => sdrRankOneCov (W k) (h k), p) =
      coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c (S, W, p) := by
    rw [coherentHatBeta2_def, coherentHatBeta2_def, scaGradCLM_eq_cov_sdr]
  have hb3 := hatBeta3_sdrRankOneLift wD h sigmaD_sq x_c S hW p
  rw [coherentHatWSR_def, coherentHatWSR_def, ha1, ha2, ha3, hb1, hb2, hb3]

/-- Exact preservation of the matrix-lifted WSR `weightedSumRateMat` under the rank-one lift. -/
theorem weightedSumRateMat_sdrRankOneLift {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (S : Fin L → Matrix (Fin N) (Fin N) ℂ) {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W k).PosSemidef) (p : Fin J → ℝ) :
    weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b
        (sdrRankOneLiftS S W h) (fun k => sdrRankOneCov (W k) (h k)) p =
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p := by
  have hcov := txCovarianceMat_sdrRankOneLift S W h
  have hdl : ∀ k, dlRateMat h (sdrRankOneLiftS S W h)
      (fun i => sdrRankOneCov (W i) (h i)) sigmaD_sq k = dlRateMat h S W sigmaD_sq k := by
    intro k
    rw [dlRateMat_def, dlRateMat_def, dlSINRMat_def, dlSINRMat_def,
      quadForm_sdrRankOneCov_self (hW k) (h k)]
    have hcov_qf : quadForm (txCovarianceMat (sdrRankOneLiftS S W h)
        (fun i => sdrRankOneCov (W i) (h i))) (h k) =
        quadForm (txCovarianceMat S W) (h k) := by rw [hcov]
    rw [txCovarianceMat_def, txCovarianceMat_def, quadForm_add_left, quadForm_add_left,
      quadForm_sum_left, quadForm_sum_left, quadForm_sum_left, quadForm_sum_left] at hcov_qf
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun i => quadForm (sdrRankOneCov (W i) (h i)) (h k)) (Finset.mem_univ k)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun i => quadForm (W i) (h k)) (Finset.mem_univ k)
    rw [quadForm_sdrRankOneCov_self (hW k) (h k)] at hsplit1
    have hden : (∑ i ∈ Finset.univ.erase k, quadForm (sdrRankOneCov (W i) (h i)) (h k)) +
        (∑ l, quadForm (sdrRankOneLiftS S W h l) (h k)) + sigmaD_sq k =
        (∑ i ∈ Finset.univ.erase k, quadForm (W i) (h k)) +
          (∑ l, quadForm (S l) (h k)) + sigmaD_sq k := by
      linarith
    rw [hden]
  rw [weightedSumRateMat_def, weightedSumRateMat_def, hcov]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (wD k * ·) (hdl k)

end RankOneReduction

/-! ### Part 2: SDR Feasible Set, Compactness, Slater Point, and Proposition 2 -/

section SDRTightness

/-- Relaxed SDR feasible set of covariance and power variables: constraints C3a, C3b, and C4
without rank-one constraint C3c. -/
def sdrFeasibleSet (N K J L : ℕ) (P_D_max P_U_max : ℝ) : Set (SCAVars N K J L) :=
  {x | IsFeasibleDLCovariance P_D_max x.1 x.2.1 ∧ IsFeasibleULPower P_U_max x.2.2}

@[simp]
theorem mem_sdrFeasibleSet_iff {N K J L : ℕ} {P_D_max P_U_max : ℝ} (x : SCAVars N K J L) :
    x ∈ sdrFeasibleSet N K J L P_D_max P_U_max ↔
      IsFeasibleDLCovariance P_D_max x.1 x.2.1 ∧ IsFeasibleULPower P_U_max x.2.2 := Iff.rfl

theorem sdrFeasibleSet_subset_scaCone (N K J L : ℕ) (P_D_max P_U_max : ℝ) :
    sdrFeasibleSet N K J L P_D_max P_U_max ⊆ scaCone N K J L := by
  intro x hx
  rcases hx with ⟨hDL, hUL⟩
  rcases (isFeasibleDLCovariance_iff P_D_max x.1 x.2.1).mp hDL with ⟨hS, hW, _⟩
  exact (mem_scaCone_iff x).mpr
    ⟨hS, hW, fun j => ((isFeasibleULPower_iff P_U_max x.2.2).mp hUL j).1⟩

/-- The relaxed SDR feasible set is convex over $\mathbb{R}$. -/
theorem convex_sdrFeasibleSet (N K J L : ℕ) (P_D_max P_U_max : ℝ) :
    Convex ℝ (sdrFeasibleSet N K J L P_D_max P_U_max) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hDLx, hUx⟩
  rcases hy with ⟨hDLy, hUy⟩
  rcases (isFeasibleDLCovariance_iff P_D_max x.1 x.2.1).mp hDLx with ⟨hSx, hWx, hPx⟩
  rcases (isFeasibleDLCovariance_iff P_D_max y.1 y.2.1).mp hDLy with ⟨hSy, hWy, hPy⟩
  rw [isFeasibleULPower_iff] at hUx hUy
  refine ⟨(isFeasibleDLCovariance_iff P_D_max _ _).mpr ⟨fun l => ((hSx l).smul ha).add
    ((hSy l).smul hb), fun k => ((hWx k).smul ha).add ((hWy k).smul hb), ?_⟩,
    (isFeasibleULPower_iff P_U_max _).mpr fun j => ⟨?_, ?_⟩⟩
  · have htr : (∑ l, RCLike.re ((a • x + b • y).1 l).trace) +
        (∑ k, RCLike.re ((a • x + b • y).2.1 k).trace) =
        a * ((∑ l, RCLike.re (x.1 l).trace) + ∑ k, RCLike.re (x.2.1 k).trace) +
          b * ((∑ l, RCLike.re (y.1 l).trace) + ∑ k, RCLike.re (y.2.1 k).trace) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.re_eq_complex_re,
        Complex.real_smul, Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [htr]
    calc a * ((∑ l, RCLike.re (x.1 l).trace) + ∑ k, RCLike.re (x.2.1 k).trace) +
          b * ((∑ l, RCLike.re (y.1 l).trace) + ∑ k, RCLike.re (y.2.1 k).trace)
        ≤ a * P_D_max + b * P_D_max :=
          add_le_add (mul_le_mul_of_nonneg_left hPx ha) (mul_le_mul_of_nonneg_left hPy hb)
      _ = P_D_max := by rw [← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha (hUx j).1) (mul_nonneg hb (hUy j).1)
  · calc a * x.2.2 j + b * y.2.2 j
        ≤ a * P_U_max + b * P_U_max :=
          add_le_add (mul_le_mul_of_nonneg_left (hUx j).2 ha)
            (mul_le_mul_of_nonneg_left (hUy j).2 hb)
      _ = P_U_max := by rw [← add_mul, hab, one_mul]

/-- The zero tuple `(0, 0, 0)` belongs to `sdrFeasibleSet` whenever `0 ≤ P_D_max` and `0 ≤ P_U_max`.
-/
theorem zero_mem_sdrFeasibleSet (N K J L : ℕ) {P_D_max P_U_max : ℝ}
    (hD : 0 ≤ P_D_max) (hU : 0 ≤ P_U_max) :
    (0 : SCAVars N K J L) ∈ sdrFeasibleSet N K J L P_D_max P_U_max :=
  ⟨(isFeasibleDLCovariance_iff P_D_max _ _).mpr
    ⟨fun _ => Matrix.PosSemidef.zero, fun _ => Matrix.PosSemidef.zero, by simpa using hD⟩,
    (isFeasibleULPower_iff P_U_max _).mpr fun _ => ⟨le_rfl, hU⟩⟩

/-- Explicit Slater interior feasible point `(δ I, δ I, P_U_max / 2)` in `sdrFeasibleSet` when
`0 < P_D_max` and `0 < P_U_max`, having strictly positive definite covariance matrices and strictly
satisfied power budgets. -/
theorem slater_mem_sdrFeasibleSet (N K J L : ℕ) {P_D_max P_U_max : ℝ}
    (hD : 0 < P_D_max) (hU : 0 < P_U_max) :
    let δ : ℝ := P_D_max / (2 * (((L : ℝ) + (K : ℝ)) * (N : ℝ) + 1))
    let S₀ : Fin L → Matrix (Fin N) (Fin N) ℂ := fun _ => (δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let W₀ : Fin K → Matrix (Fin N) (Fin N) ℂ := fun _ => (δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let p₀ : Fin J → ℝ := fun _ => P_U_max / 2
    (S₀, W₀, p₀) ∈ sdrFeasibleSet N K J L P_D_max P_U_max ∧
      (∀ l, (S₀ l).PosDef) ∧ (∀ k, (W₀ k).PosDef) ∧
      (∑ l, RCLike.re (S₀ l).trace) + (∑ k, RCLike.re (W₀ k).trace) < P_D_max ∧
      ∀ j, 0 < p₀ j ∧ p₀ j < P_U_max := by
  intro δ S₀ W₀ p₀
  have hden : 0 < 2 * (((L : ℝ) + (K : ℝ)) * (N : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos hD hden
  have hPD_one : ∀ M_mat : Matrix (Fin N) (Fin N) ℂ,
      M_mat = (δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) → M_mat.PosDef := fun M_mat hM => by
    rw [hM, show ((δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = δ • (1 : Matrix (Fin N) (Fin N) ℂ) by
      ext i j; simp [Complex.real_smul]]
    exact Matrix.PosDef.one.smul hδ
  have hS_pd : ∀ l, (S₀ l).PosDef := fun l => hPD_one (S₀ l) rfl
  have hW_pd : ∀ k, (W₀ k).PosDef := fun k => hPD_one (W₀ k) rfl
  have hsum_lt : (∑ l, RCLike.re (S₀ l).trace) + (∑ k, RCLike.re (W₀ k).trace) < P_D_max := by
    have htr : RCLike.re ((δ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).trace = δ * (N : ℝ) := by
      simp [Matrix.trace_one, Complex.real_smul]
    simp only [S₀, W₀, htr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hle : ((L : ℝ) * (δ * (N : ℝ)) + (K : ℝ) * (δ * (N : ℝ))) =
        δ * (((L : ℝ) + (K : ℝ)) * (N : ℝ)) := by ring
    have hlt1 : (((L : ℝ) + (K : ℝ)) * (N : ℝ)) < (((L : ℝ) + (K : ℝ)) * (N : ℝ) + 1) := by
      linarith
    have hlt2 : δ * (((L : ℝ) + (K : ℝ)) * (N : ℝ)) <
        δ * (((L : ℝ) + (K : ℝ)) * (N : ℝ) + 1) := mul_lt_mul_of_pos_left hlt1 hδ
    have heq : δ * (((L : ℝ) + (K : ℝ)) * (N : ℝ) + 1) = P_D_max / 2 := by
      dsimp [δ]; field_simp [hden.ne']
    linarith
  have hp_strict : ∀ j, 0 < p₀ j ∧ p₀ j < P_U_max := fun _ => ⟨half_pos hU, half_lt_self hU⟩
  exact ⟨⟨(isFeasibleDLCovariance_iff P_D_max _ _).mpr
      ⟨fun l => (hS_pd l).posSemidef, fun k => (hW_pd k).posSemidef, hsum_lt.le⟩,
    (isFeasibleULPower_iff P_U_max _).mpr fun j => ⟨(hp_strict j).1.le, (hp_strict j).2.le⟩⟩,
    hS_pd, hW_pd, hsum_lt, hp_strict⟩

private lemma re_trace_posSemidef_bound_entry {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) {C : ℝ} (htr : RCLike.re A.trace ≤ C) (i j : Fin N) :
    ‖A i j‖ ≤ C := by
  have hdiag_nn : ∀ a : Fin N, 0 ≤ RCLike.re (A a a) := fun a =>
    (RCLike.nonneg_iff.mp (by simpa using hA.diag_nonneg (i := a))).1
  have hdiag_le : ∀ a : Fin N, RCLike.re (A a a) ≤ C := fun a => by
    have hle : RCLike.re (A a a) ≤ RCLike.re A.trace := by
      rw [Matrix.trace, map_sum]
      exact Finset.single_le_sum (fun b _ => hdiag_nn b) (Finset.mem_univ a)
    exact hle.trans htr
  have hC : 0 ≤ C := (hdiag_nn i).trans (hdiag_le i)
  refine le_of_sq_le_sq ?_ hC
  calc ‖A i j‖ ^ 2 = RCLike.normSq (A i j) := (RCLike.normSq_eq_def' _).symm
    _ ≤ RCLike.re (A i i) * RCLike.re (A j j) := hA.normSq_le i j
    _ ≤ C * C := mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag_nn j) hC
    _ = C ^ 2 := (sq C).symm

private lemma cont_finset_sum_sdr {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {g : ι → α → β}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a => ∑ i ∈ s, g i a) :=
  continuous_multiset_sum s.val hg

/-- Closedness of `sdrFeasibleSet` in `SCAVars N K J L`. -/
theorem isClosed_sdrFeasibleSet (N K J L : ℕ) (P_D_max P_U_max : ℝ) :
    IsClosed (sdrFeasibleSet N K J L P_D_max P_U_max) := by
  have hS_closed : IsClosed {x : SCAVars N K J L | ∀ l, (x.1 l).PosSemidef} := by
    rw [show {x : SCAVars N K J L | ∀ l, (x.1 l).PosSemidef} =
        ⋂ l, (fun x : SCAVars N K J L => x.1 l) ⁻¹'
          {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef} by ext x; simp]
    exact isClosed_iInter fun l =>
      (isClosed_setOfPred_posSemidef :
          IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef}).preimage
        ((continuous_apply l).comp continuous_fst)
  have hW_closed : IsClosed {x : SCAVars N K J L | ∀ k, (x.2.1 k).PosSemidef} := by
    rw [show {x : SCAVars N K J L | ∀ k, (x.2.1 k).PosSemidef} =
        ⋂ k, (fun x : SCAVars N K J L => x.2.1 k) ⁻¹'
          {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef} by ext x; simp]
    exact isClosed_iInter fun k =>
      (isClosed_setOfPred_posSemidef :
          IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.PosSemidef}).preimage
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd))
  have htr_cont : Continuous fun x : SCAVars N K J L =>
      (∑ l, RCLike.re (x.1 l).trace) + (∑ k, RCLike.re (x.2.1 k).trace) := by
    have htr1 : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => RCLike.re A.trace := by
      have heq : (fun A : Matrix (Fin N) (Fin N) ℂ => RCLike.re A.trace) =
          fun A => ∑ i : Fin N, Complex.re (A i i) := by
        ext A; simp [Matrix.trace]
      rw [heq]
      exact cont_finset_sum_sdr _ fun i _ =>
        Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
    exact (cont_finset_sum_sdr _ fun l _ =>
        htr1.comp ((continuous_apply l).comp continuous_fst)).add
      (cont_finset_sum_sdr _ fun k _ =>
        htr1.comp ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
  have hP_closed : IsClosed {x : SCAVars N K J L |
      (∑ l, RCLike.re (x.1 l).trace) + (∑ k, RCLike.re (x.2.1 k).trace) ≤ P_D_max} :=
    isClosed_le htr_cont continuous_const
  have hU_closed : IsClosed {x : SCAVars N K J L | IsFeasibleULPower P_U_max x.2.2} := by
    rw [show {x : SCAVars N K J L | IsFeasibleULPower P_U_max x.2.2} =
        ⋂ j, {x : SCAVars N K J L | 0 ≤ x.2.2 j ∧ x.2.2 j ≤ P_U_max} by
      ext x; simp [isFeasibleULPower_iff]]
    exact isClosed_iInter fun j =>
      (isClosed_le continuous_const ((continuous_apply j).comp
        (continuous_snd.comp continuous_snd))).inter
      (isClosed_le ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
        continuous_const)
  have heq : sdrFeasibleSet N K J L P_D_max P_U_max =
      {x : SCAVars N K J L | ∀ l, (x.1 l).PosSemidef} ∩
        {x : SCAVars N K J L | ∀ k, (x.2.1 k).PosSemidef} ∩
        {x : SCAVars N K J L |
          (∑ l, RCLike.re (x.1 l).trace) + (∑ k, RCLike.re (x.2.1 k).trace) ≤ P_D_max} ∩
        {x : SCAVars N K J L | IsFeasibleULPower P_U_max x.2.2} := by
    ext x
    simp [sdrFeasibleSet, isFeasibleDLCovariance_iff]
    tauto
  rw [heq]
  exact ((hS_closed.inter hW_closed).inter hP_closed).inter hU_closed

/-- Boundedness of `sdrFeasibleSet` under `Matrix.Norms.Elementwise`. -/
theorem isBounded_sdrFeasibleSet (N K J L : ℕ) (P_D_max P_U_max : ℝ) :
    Bornology.IsBounded (sdrFeasibleSet N K J L P_D_max P_U_max) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (max P_D_max P_U_max) 0, fun x hx => ?_⟩
  rcases hx with ⟨hDL, hUL⟩
  rcases (isFeasibleDLCovariance_iff P_D_max x.1 x.2.1).mp hDL with ⟨hS, hW, hP⟩
  have hU := (isFeasibleULPower_iff P_U_max x.2.2).mp hUL
  have hS_tr_nn : ∀ l, 0 ≤ RCLike.re (x.1 l).trace := fun l =>
    (RCLike.nonneg_iff.mp (by simpa using (hS l).trace_nonneg)).1
  have hW_tr_nn : ∀ k, 0 ≤ RCLike.re (x.2.1 k).trace := fun k =>
    (RCLike.nonneg_iff.mp (by simpa using (hW k).trace_nonneg)).1
  have hC_nn : 0 ≤ max (max P_D_max P_U_max) 0 := le_max_right _ _
  have hPD_le : P_D_max ≤ max (max P_D_max P_U_max) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hPU_le : P_U_max ≤ max (max P_D_max P_U_max) 0 := (le_max_right _ _).trans (le_max_left _ _)
  rw [Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg hC_nn]
    intro l
    rw [Matrix.norm_le_iff hC_nn]
    have htr : RCLike.re (x.1 l).trace ≤ P_D_max := by
      have h1 : RCLike.re (x.1 l).trace ≤ ∑ l', RCLike.re (x.1 l').trace :=
        Finset.single_le_sum (fun l' _ => hS_tr_nn l') (Finset.mem_univ l)
      have h2 : 0 ≤ ∑ k, RCLike.re (x.2.1 k).trace := Finset.sum_nonneg fun k _ => hW_tr_nn k
      linarith
    exact re_trace_posSemidef_bound_entry (hS l) (htr.trans hPD_le)
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg hC_nn]
      intro k
      rw [Matrix.norm_le_iff hC_nn]
      have htr : RCLike.re (x.2.1 k).trace ≤ P_D_max := by
        have h1 : RCLike.re (x.2.1 k).trace ≤ ∑ k', RCLike.re (x.2.1 k').trace :=
          Finset.single_le_sum (fun k' _ => hW_tr_nn k') (Finset.mem_univ k)
        have h2 : 0 ≤ ∑ l, RCLike.re (x.1 l).trace := Finset.sum_nonneg fun l _ => hS_tr_nn l
        linarith
      exact re_trace_posSemidef_bound_entry (hW k) (htr.trans hPD_le)
    · rw [pi_norm_le_iff_of_nonneg hC_nn]
      intro j
      rw [Real.norm_of_nonneg (hU j).1]
      exact (hU j).2.trans hPU_le

/-- Compactness of the relaxed SDR feasible set in the finite-dimensional normed space
`SCAVars N K J L`. -/
theorem isCompact_sdrFeasibleSet (N K J L : ℕ) (P_D_max P_U_max : ℝ) :
    IsCompact (sdrFeasibleSet N K J L P_D_max P_U_max) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_sdrFeasibleSet N K J L P_D_max P_U_max)
    (isBounded_sdrFeasibleSet N K J L P_D_max P_U_max)

/-- Attainment of a global maximizer of `coherentHatWSR` on `sdrFeasibleSet` under positive AWGN
variances and `0 ≤ P_D_max`, `0 ≤ P_U_max`. -/
theorem exists_isMaxOn_coherentHatWSR_sdr {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 ≤ P_D_max) (hPU : 0 ≤ P_U_max)
    (x_c : SCAVars N K J L) :
    ∃ xStar ∈ sdrFeasibleSet N K J L P_D_max P_U_max,
      IsMaxOn (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
        (sdrFeasibleSet N K J L P_D_max P_U_max) xStar :=
  (isCompact_sdrFeasibleSet N K J L P_D_max P_U_max).exists_isMaxOn
    ⟨0, zero_mem_sdrFeasibleSet N K J L hPD hPU⟩
    ((continuousOn_coherentHatWSR wS wU wD f h G H_SI hBS hD u b x_c).mono
      (sdrFeasibleSet_subset_scaCone N K J L P_D_max P_U_max))

/-- Attainment of a global maximizer of `hatWSR` on `sdrFeasibleSet` under positive AWGN variances
and `0 ≤ P_D_max`, `0 ≤ P_U_max`. -/
theorem exists_isMaxOn_hatWSR_sdr {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 ≤ P_D_max) (hPU : 0 ≤ P_U_max)
    (x_c : SCAVars N K J L) :
    ∃ xStar ∈ sdrFeasibleSet N K J L P_D_max P_U_max,
      IsMaxOn (hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
        (sdrFeasibleSet N K J L P_D_max P_U_max) xStar :=
  (isCompact_sdrFeasibleSet N K J L P_D_max P_U_max).exists_isMaxOn
    ⟨0, zero_mem_sdrFeasibleSet N K J L hPD hPU⟩
    ((continuousOn_hatWSR wS wU wD f h G H_SI hBS hD u b x_c).mono
      (sdrFeasibleSet_subset_scaCone N K J L P_D_max P_U_max))

/-- Rank-one SDR tightness for `coherentHatWSR` under $L \ge 1$ (`[NeZero L]`): when
$P_{\mathrm{D}}^{\max} > 0$ and $P_{\mathrm{U}}^{\max} \ge 0$, there exists a feasible solution
$(S^*, W^*, p^*)$ with rank-at-most-one beamforming matrices
$\mathbf{W}_k^* = \mathbf{w}_k^* (\mathbf{w}_k^*)^H$ (`IsRankOneFamily W*` and
`IsFeasibleDLBeamforming P_D_max S* w*`) that globally maximizes `coherentHatWSR` over the entire
relaxed SDR feasible set (C3a, C3b, C4). -/
theorem proposition2_sdr_rankOne_optimal {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (x_c : SCAVars N K J L) :
    ∃ (SStar : Fin L → Matrix (Fin N) (Fin N) ℂ) (wStar : Fin K → EuclideanSpace ℂ (Fin N))
      (pStar : Fin J → ℝ),
      let WStar : Fin K → Matrix (Fin N) (Fin N) ℂ := fun k => outerProd (wStar k) (wStar k)
      IsFeasibleDLBeamforming P_D_max SStar wStar ∧ IsRankOneFamily WStar ∧
        IsFeasibleULPower P_U_max pStar ∧
        (SStar, WStar, pStar) ∈ sdrFeasibleSet N K J L P_D_max P_U_max ∧
        IsMaxOn (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
          (sdrFeasibleSet N K J L P_D_max P_U_max) (SStar, WStar, pStar) := by
  obtain ⟨xOpt, hxOpt, hmax⟩ := exists_isMaxOn_coherentHatWSR_sdr
    wS wU wD f h G H_SI hBS hD u b hPD.le hPU x_c
  rcases xOpt with ⟨S0, W0, p0⟩
  rcases hxOpt with ⟨hDL0, hUL0⟩
  have hW0 : ∀ k, (W0 k).PosSemidef := ((isFeasibleDLCovariance_iff P_D_max S0 W0).mp hDL0).2.1
  let SStar := sdrRankOneLiftS S0 W0 h
  let wStar := fun k => sdrRankOneBeamformer (W0 k) (h k)
  let WStar : Fin K → Matrix (Fin N) (Fin N) ℂ := fun k => outerProd (wStar k) (wStar k)
  have hDLStar : IsFeasibleDLCovariance P_D_max SStar WStar ∧ IsRankOneFamily WStar :=
    isFeasibleDLCovariance_sdrRankOneLift hDL0 h
  have hBeamStar : IsFeasibleDLBeamforming P_D_max SStar wStar :=
    (isFeasibleDLBeamforming_iff_outerProd P_D_max SStar wStar).mp hDLStar
  have heq : coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (SStar, WStar, p0) =
      coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (S0, W0, p0) :=
    coherentHatWSR_sdrRankOneLift wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c S0 hW0 p0
  refine ⟨SStar, wStar, p0, hBeamStar, hDLStar.2, hUL0, ⟨hDLStar.1, hUL0⟩, ?_⟩
  intro y hy
  exact (hmax hy).trans_eq heq.symm

/-- Rank-one SDR tightness for `hatWSR` under $L \ge 1$ (`[NeZero L]`): existence of rank-one
beamforming matrices achieving the global maximum of `hatWSR` over all relaxed feasible points in
`sdrFeasibleSet`. -/
theorem proposition2_hatWSR_rankOne_optimal {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (x_c : SCAVars N K J L) :
    ∃ (SStar : Fin L → Matrix (Fin N) (Fin N) ℂ) (wStar : Fin K → EuclideanSpace ℂ (Fin N))
      (pStar : Fin J → ℝ),
      let WStar : Fin K → Matrix (Fin N) (Fin N) ℂ := fun k => outerProd (wStar k) (wStar k)
      IsFeasibleDLBeamforming P_D_max SStar wStar ∧ IsRankOneFamily WStar ∧
        IsFeasibleULPower P_U_max pStar ∧
        (SStar, WStar, pStar) ∈ sdrFeasibleSet N K J L P_D_max P_U_max ∧
        IsMaxOn (hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
          (sdrFeasibleSet N K J L P_D_max P_U_max) (SStar, WStar, pStar) := by
  obtain ⟨xOpt, hxOpt, hmax⟩ := exists_isMaxOn_hatWSR_sdr
    wS wU wD f h G H_SI hBS hD u b hPD.le hPU x_c
  rcases xOpt with ⟨S0, W0, p0⟩
  rcases hxOpt with ⟨hDL0, hUL0⟩
  have hW0 : ∀ k, (W0 k).PosSemidef := ((isFeasibleDLCovariance_iff P_D_max S0 W0).mp hDL0).2.1
  let SStar := sdrRankOneLiftS S0 W0 h
  let wStar := fun k => sdrRankOneBeamformer (W0 k) (h k)
  let WStar : Fin K → Matrix (Fin N) (Fin N) ℂ := fun k => outerProd (wStar k) (wStar k)
  have hDLStar : IsFeasibleDLCovariance P_D_max SStar WStar ∧ IsRankOneFamily WStar :=
    isFeasibleDLCovariance_sdrRankOneLift hDL0 h
  have hBeamStar : IsFeasibleDLBeamforming P_D_max SStar wStar :=
    (isFeasibleDLBeamforming_iff_outerProd P_D_max SStar wStar).mp hDLStar
  have heq : hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (SStar, WStar, p0) =
      hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (S0, W0, p0) :=
    hatWSR_sdrRankOneLift wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c S0 hW0 p0
  refine ⟨SStar, wStar, p0, hBeamStar, hDLStar.2, hUL0, ⟨hDLStar.1, hUL0⟩, ?_⟩
  intro y hy
  exact (hmax hy).trans_eq heq.symm

end SDRTightness

/-! ### Part 3: Algorithm 1 (SCA Iteration, Feasibility, and Monotone Ascent) -/

section Algorithm1SCA

/-- Predicate characterizing one valid rank-one SCA step: `(S', w', p')` belongs to
`sdrFeasibleSet` (via `W' k = outerProd (w' k) (w' k)`), satisfies C3/C4, and maximizes
`coherentHatWSR` around `x_c` over the entire relaxed SDR feasible set. -/
def IsSCAStep {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max : ℝ) (x_c : SCAVars N K J L)
    (S' : Fin L → Matrix (Fin N) (Fin N) ℂ) (w' : Fin K → EuclideanSpace ℂ (Fin N))
    (p' : Fin J → ℝ) : Prop :=
  IsFeasibleDLBeamforming P_D_max S' w' ∧ IsFeasibleULPower P_U_max p' ∧
    IsMaxOn (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
      (sdrFeasibleSet N K J L P_D_max P_U_max) (S', fun k => outerProd (w' k) (w' k), p')

theorem isSCAStep_iff {N M K J L : ℕ}
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max : ℝ) (x_c : SCAVars N K J L)
    (S' : Fin L → Matrix (Fin N) (Fin N) ℂ) (w' : Fin K → EuclideanSpace ℂ (Fin N))
    (p' : Fin J → ℝ) :
    IsSCAStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max x_c S' w' p' ↔
      IsFeasibleDLBeamforming P_D_max S' w' ∧ IsFeasibleULPower P_U_max p' ∧
        IsMaxOn (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
          (sdrFeasibleSet N K J L P_D_max P_U_max)
          (S', fun k => outerProd (w' k) (w' k), p') := Iff.rfl

/-- Single-step monotonic ascent of `weightedSumRateMat` across any valid SCA step. -/
theorem coherentHatWSR_step_mono {N M K J L : ℕ}
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {P_D_max P_U_max : ℝ} {x_c : SCAVars N K J L}
    (hx_c : x_c ∈ sdrFeasibleSet N K J L P_D_max P_U_max)
    {S' : Fin L → Matrix (Fin N) (Fin N) ℂ} {w' : Fin K → EuclideanSpace ℂ (Fin N)}
    {p' : Fin J → ℝ}
    (hstep : IsSCAStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max x_c S' w' p') :
    weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c.1 x_c.2.1 x_c.2.2 ≤
        coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c
          (S', fun k => outerProd (w' k) (w' k), p') ∧
      coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c
          (S', fun k => outerProd (w' k) (w' k), p') ≤
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S' w' p' := by
  have hx_c_cone : x_c ∈ scaCone N K J L := sdrFeasibleSet_subset_scaCone N K J L _ _ hx_c
  let x' : SCAVars N K J L := (S', fun k => outerProd (w' k) (w' k), p')
  have hx'_feas : x' ∈ sdrFeasibleSet N K J L P_D_max P_U_max :=
    ⟨((isFeasibleDLBeamforming_iff_outerProd P_D_max S' w').mpr hstep.1).1, hstep.2.1⟩
  have hx'_cone : x' ∈ scaCone N K J L := sdrFeasibleSet_subset_scaCone N K J L _ _ hx'_feas
  constructor
  · rw [← coherentHatWSR_self_eq_weightedSumRateMat wS wU wD f h G H_SI hu hb hx_c_cone hBS hD]
    exact hstep.2.2 hx_c
  · rw [← weightedSumRateMat_outerProd]
    exact coherentHatWSR_le_weightedSumRateMat hwS hwU hwD f h G H_SI hBS hD hu hb hx_c_cone
      hx'_cone

/-- Canonical rank-one SCA step selector returning a tuple `(S', w', p')` satisfying `IsSCAStep`
when `0 < P_D_max`, `0 ≤ P_U_max`, `0 < sigmaBS_sq`, `∀ k, 0 < sigmaD_sq k`, and `[NeZero L]`,
and falling back to `(S_c, w_c, p_c)` otherwise. -/
def scaStep {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max : ℝ) (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w_c : Fin K → EuclideanSpace ℂ (Fin N)) (p_c : Fin J → ℝ) :
    (Fin L → Matrix (Fin N) (Fin N) ℂ) × (Fin K → EuclideanSpace ℂ (Fin N)) × (Fin J → ℝ) := by
  classical
  exact if cond : 0 < P_D_max ∧ 0 ≤ P_U_max ∧ 0 < sigmaBS_sq ∧ (∀ k, 0 < sigmaD_sq k) then
    let x_c : SCAVars N K J L := (S_c, fun k => outerProd (w_c k) (w_c k), p_c)
    let hEx := proposition2_sdr_rankOne_optimal wS wU wD f h G H_SI cond.2.2.1 cond.2.2.2 u b
      cond.1 cond.2.1 x_c
    (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))
  else
    (S_c, w_c, p_c)

theorem scaStep_of_pos {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ) (w_c : Fin K → EuclideanSpace ℂ (Fin N))
    (p_c : Fin J → ℝ) :
    let cond : 0 < P_D_max ∧ 0 ≤ P_U_max ∧ 0 < sigmaBS_sq ∧ (∀ k, 0 < sigmaD_sq k) :=
      ⟨hPD, hPU, hBS, hD⟩
    let x_c : SCAVars N K J L := (S_c, fun k => outerProd (w_c k) (w_c k), p_c)
    let hEx := proposition2_sdr_rankOne_optimal wS wU wD f h G H_SI cond.2.2.1 cond.2.2.2 u b
      cond.1 cond.2.1 x_c
    scaStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max S_c w_c p_c =
      (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
        Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))) := by
  dsimp only
  dsimp [scaStep]
  exact dite_eq_left ⟨hPD, hPU, hBS, hD⟩

theorem scaStep_isSCAStep {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max)
    (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ) (w_c : Fin K → EuclideanSpace ℂ (Fin N))
    (p_c : Fin J → ℝ) :
    let res := scaStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max S_c w_c p_c
    IsSCAStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max
      (S_c, fun k => outerProd (w_c k) (w_c k), p_c) res.1 res.2.1 res.2.2 := by
  dsimp only
  rw [scaStep_of_pos wS wU wD f h G H_SI hBS hD u b hPD hPU S_c w_c p_c]
  set hEx := proposition2_sdr_rankOne_optimal wS wU wD f h G H_SI hBS hD u b hPD hPU
    (S_c, fun k => outerProd (w_c k) (w_c k), p_c)
  rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx)) with
    ⟨hBeam, _, hUL, _, hMax⟩
  exact ⟨hBeam, hUL, hMax⟩

/-- Finite-horizon repeat-until SCA loop performing up to `rem` iterations from `(S_c, w_c, p_c)`
and stopping early whenever the surrogate increment drops below `eps`. -/
def scaLoop {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max eps : ℝ) :
    ℕ → (Fin L → Matrix (Fin N) (Fin N) ℂ) → (Fin K → EuclideanSpace ℂ (Fin N)) → (Fin J → ℝ) →
      (Fin L → Matrix (Fin N) (Fin N) ℂ) × (Fin K → EuclideanSpace ℂ (Fin N)) × (Fin J → ℝ)
  | 0, S_c, w_c, p_c => (S_c, w_c, p_c)
  | rem + 1, S_c, w_c, p_c =>
    let x_c : SCAVars N K J L := (S_c, fun k => outerProd (w_c k) (w_c k), p_c)
    let nxt := scaStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max S_c w_c p_c
    let x_nxt : SCAVars N K J L := (nxt.1, fun k => outerProd (nxt.2.1 k) (nxt.2.1 k), nxt.2.2)
    let inc := coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_nxt -
      coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_c
    if inc < eps then (nxt.1, nxt.2.1, nxt.2.2)
    else scaLoop wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps rem
      nxt.1 nxt.2.1 nxt.2.2

/-- Finite-horizon rank-one SCA solver for inner transmit beamforming, sensing covariances, and
uplink powers with maximum iteration count `C` and convergence tolerance `eps`. -/
def algorithm1SCA {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max eps : ℝ) (C : ℕ)
    (S₀ : Fin L → Matrix (Fin N) (Fin N) ℂ) (w₀ : Fin K → EuclideanSpace ℂ (Fin N))
    (p₀ : Fin J → ℝ) :
    (Fin L → Matrix (Fin N) (Fin N) ℂ) × (Fin K → EuclideanSpace ℂ (Fin N)) × (Fin J → ℝ) :=
  scaLoop wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps C S₀ w₀ p₀

theorem algorithm1SCA_def {N M K J L : ℕ} [NeZero L]
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (P_D_max P_U_max eps : ℝ) (C : ℕ)
    (S₀ : Fin L → Matrix (Fin N) (Fin N) ℂ) (w₀ : Fin K → EuclideanSpace ℂ (Fin N))
    (p₀ : Fin J → ℝ) :
    algorithm1SCA wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps C S₀ w₀ p₀ =
      scaLoop wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps C S₀ w₀ p₀ := by
  rfl

private lemma scaLoop_feasible_and_mono {N M K J L : ℕ} [NeZero L]
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) :
    ∀ (rem : ℕ) (S_c : Fin L → Matrix (Fin N) (Fin N) ℂ)
      (w_c : Fin K → EuclideanSpace ℂ (Fin N)) (p_c : Fin J → ℝ),
      IsFeasibleDLBeamforming P_D_max S_c w_c → IsFeasibleULPower P_U_max p_c →
      let out := scaLoop wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps rem
        S_c w_c p_c
      IsFeasibleDLBeamforming P_D_max out.1 out.2.1 ∧ IsFeasibleULPower P_U_max out.2.2 ∧
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S_c w_c p_c ≤
          weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b out.1 out.2.1 out.2.2
  | 0, S_c, w_c, p_c, hDL, hUL => ⟨hDL, hUL, le_rfl⟩
  | rem + 1, S_c, w_c, p_c, hDL, hUL => by
    dsimp [scaLoop]
    have hstep := scaStep_isSCAStep wS wU wD f h G H_SI hBS hD u b hPD hPU S_c w_c p_c
    set nxt := scaStep wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max S_c w_c p_c
    have hxc : (S_c, fun k => outerProd (w_c k) (w_c k), p_c) ∈
        sdrFeasibleSet N K J L P_D_max P_U_max :=
      ⟨((isFeasibleDLBeamforming_iff_outerProd P_D_max S_c w_c).mpr hDL).1, hUL⟩
    have hmono1 := coherentHatWSR_step_mono hwS hwU hwD f h G H_SI hBS hD hu hb hxc hstep
    rw [weightedSumRateMat_outerProd] at hmono1
    have hwsr1 : weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S_c w_c p_c ≤
        weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b nxt.1 nxt.2.1 nxt.2.2 :=
      hmono1.1.trans hmono1.2
    split_ifs with hstop
    · exact ⟨hstep.1, hstep.2.1, hwsr1⟩
    · have ih := scaLoop_feasible_and_mono hwS hwU hwD f h G H_SI hBS hD hu hb hPD hPU eps
        rem nxt.1 nxt.2.1 nxt.2.2 hstep.1 hstep.2.1
      exact ⟨ih.1, ih.2.1, hwsr1.trans ih.2.2⟩

/-- Feasibility preservation (C3 and C4) for `algorithm1SCA`. -/
theorem algorithm1SCA_feasible {N M K J L : ℕ} [NeZero L]
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C : ℕ)
    {S₀ : Fin L → Matrix (Fin N) (Fin N) ℂ} {w₀ : Fin K → EuclideanSpace ℂ (Fin N)}
    {p₀ : Fin J → ℝ} (hDL₀ : IsFeasibleDLBeamforming P_D_max S₀ w₀)
    (hUL₀ : IsFeasibleULPower P_U_max p₀) :
    let out := algorithm1SCA wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps C
      S₀ w₀ p₀
    IsFeasibleDLBeamforming P_D_max out.1 out.2.1 ∧ IsFeasibleULPower P_U_max out.2.2 := by
  have hres := scaLoop_feasible_and_mono hwS hwU hwD f h G H_SI hBS hD hu hb hPD hPU eps C
    S₀ w₀ p₀ hDL₀ hUL₀
  rw [algorithm1SCA_def]
  exact ⟨hres.1, hres.2.1⟩

/-- Monotonic weighted sum-rate ascent guarantee for `algorithm1SCA`. -/
theorem algorithm1SCA_mono {N M K J L : ℕ} [NeZero L]
    {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {P_D_max P_U_max : ℝ} (hPD : 0 < P_D_max) (hPU : 0 ≤ P_U_max) (eps : ℝ) (C : ℕ)
    {S₀ : Fin L → Matrix (Fin N) (Fin N) ℂ} {w₀ : Fin K → EuclideanSpace ℂ (Fin N)}
    {p₀ : Fin J → ℝ} (hDL₀ : IsFeasibleDLBeamforming P_D_max S₀ w₀)
    (hUL₀ : IsFeasibleULPower P_U_max p₀) :
    let out := algorithm1SCA wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b P_D_max P_U_max eps C
      S₀ w₀ p₀
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S₀ w₀ p₀ ≤
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b out.1 out.2.1 out.2.2 := by
  rw [algorithm1SCA_def]
  exact (scaLoop_feasible_and_mono hwS hwU hwD f h G H_SI hBS hD hu hb hPD hPU eps C
    S₀ w₀ p₀ hDL₀ hUL₀).2.2

end Algorithm1SCA

end

end Papers.arxiv_2412_19470
