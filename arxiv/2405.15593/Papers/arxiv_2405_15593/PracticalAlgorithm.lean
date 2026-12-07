module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v2), https://arxiv.org/abs/2405.15593v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Basic
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.NumericalAnalysis.FloatingPoint.UniformQuantization
public import PaperLib.Optimization.FirstOrder.Adam

/-!
# Practical MicroAdam, Memory Footprint Analysis, and Compressor Contraction

Coordinate extrema on `EuclideanSpace ℝ (Fin d)`, practical MicroAdam operators (deterministic
quantization, dynamic sliding-window `AdamStats`, and sparse update step), optimizer-state memory
footprint equations and break-even thresholds, and the Top-$k$ and low-rank SVD contractive
gradient compressor bridges for `arXiv:2405.15593v2`, formalized under standard Lean axioms.

## Main declarations

- **Coordinate extrema**: `vecMin`, `vecMax`, `vecMin_le`, `le_vecMax`, `vecMin_le_vecMax`,
  `exists_eq_vecMin`, `exists_eq_vecMax`, `vecMin_zero`, `vecMax_zero`, `continuous_vecMin`,
  `continuous_vecMax`, `vecMax_sq_add_vecMin_sq_pos_of_ne_zero`.
- **Practical MicroAdam procedures**: `detQuant`, `detDequant`, `detQuantVec`, `detDequantVec`,
  `detDequant_detQuant_eq_affineUniformQuantize`, `abs_detDequant_detQuant_sub_le`, `adamStats`,
  `sqSparseBuf`, `adamStats_sqSparseBuf_nonneg`, `practicalUpdate`, `adamStats_eq_movingAvg_of_le`,
  `adamStats_eq_adamFirstMomentHat_of_le`, `card_support_adamStats_le`,
  `card_support_practicalUpdate_le`, `card_support_practicalUpdate_ten_le`,
  `sparsity_practicalUpdate_ten_ge`, `zeroOutSupport_eq_sub_topKApply`, `microAdamPracticalStep`,
  `card_support_microAdamPracticalStep_le`.
- **Memory footprint & contractive compressor bridges**: `memAdamW32`, `memAdamW16`, `memAdamW8`,
  `memMicroAdam`, `gaLoreProjDim`, `gaLoreProjDim_eq_mul_sum`, `gaLoreProjDim_nonneg`,
  `memGaLore16`, `memGaLore8`, `memMicroAdam_eq_memAdamW8_iff`, `memMicroAdam_lt_memAdamW8_iff`,
  `memMicroAdam_ten`, `memMicroAdam_ten_lt_half_memAdamW8`, `memGaLore8_le_memGaLore16`,
  `isContractiveGradCompressor_topK`, `frobenius_norm_truncatedSVD_sub_sq_le_div`,
  `frobenius_norm_truncatedSVD_sub_le_sqrt`, `isDetContractiveCompressor_truncatedSVD`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v2`):
  - `\label{section:microadam}`, `\label{algorithm:procedures}`
    (Section 3.1, Algorithms 1 and 2, lines 183–256): practical quantization, `adamStats`, and step.
  - Section 3.2 (lines 391–411) and `\label{appendix:memory-python}` (Appendix D, lines 808–837):
    memory footprint formulas, `gaLoreProjDim`, and 8-bit AdamW break-even threshold $37.5$.
  - Section 4.1 (line 441): `isContractiveGradCompressor_topK`,
    `frobenius_norm_truncatedSVD_sub_sq_le_div`, `frobenius_norm_truncatedSVD_sub_le_sqrt`,
    `isDetContractiveCompressor_truncatedSVD`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

/-! ### Coordinate extrema on `EuclideanSpace ℝ (Fin d)` -/

section CoordinateExtrema

variable {d : ℕ} [NeZero d]

/-- Minimum coordinate $\delta = \min_{1 \le i \le d} x_i$ of $x \in \mathbb{R}^d$ (`d ≥ 1`). -/
noncomputable def vecMin (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i)
theorem vecMin_def (x : EuclideanSpace ℝ (Fin d)) :
    vecMin x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i) := rfl

/-- Maximum coordinate $\Delta = \max_{1 \le i \le d} x_i$ of $x \in \mathbb{R}^d$ (`d ≥ 1`). -/
noncomputable def vecMax (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
theorem vecMax_def (x : EuclideanSpace ℝ (Fin d)) :
    vecMax x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) := rfl

theorem vecMin_le (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : vecMin x ≤ x i :=
  Finset.inf'_le (fun j ↦ x j) (Finset.mem_univ i)
theorem le_vecMax (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : x i ≤ vecMax x :=
  Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
theorem vecMin_le_vecMax (x : EuclideanSpace ℝ (Fin d)) : vecMin x ≤ vecMax x :=
  (vecMin_le x ⟨0, NeZero.pos d⟩).trans (le_vecMax x ⟨0, NeZero.pos d⟩)

theorem exists_eq_vecMin (x : EuclideanSpace ℝ (Fin d)) : ∃ i : Fin d, x i = vecMin x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin d ↦ x j)
  ⟨i, hi.symm⟩
theorem exists_eq_vecMax (x : EuclideanSpace ℝ (Fin d)) : ∃ i : Fin d, x i = vecMax x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ x j)
  ⟨i, hi.symm⟩

@[simp] theorem vecMin_zero : vecMin (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  le_antisymm (by simpa using vecMin_le (0 : EuclideanSpace ℝ (Fin d)) ⟨0, NeZero.pos d⟩)
    (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ by simp)
@[simp] theorem vecMax_zero : vecMax (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp)
    (by simpa using le_vecMax (0 : EuclideanSpace ℝ (Fin d)) ⟨0, NeZero.pos d⟩)

theorem continuous_vecMin : Continuous (vecMin (d := d)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
theorem continuous_vecMax : Continuous (vecMax (d := d)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i

/-- For any nonzero $x \in \mathbb{R}^d$, at least one extreme coordinate is nonzero, so
$\Delta^2 + \delta^2 > 0$. -/
theorem vecMax_sq_add_vecMin_sq_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < vecMax x ^ 2 + vecMin x ^ 2 := by
  by_contra hnp
  have hmax0 : vecMax x = 0 := by nlinarith [sq_nonneg (vecMax x), sq_nonneg (vecMin x)]
  have hmin0 : vecMin x = 0 := by nlinarith [sq_nonneg (vecMax x), sq_nonneg (vecMin x)]
  refine hx ?_
  ext i
  exact le_antisymm ((le_vecMax x i).trans_eq hmax0) (hmin0.symm.trans_le (vecMin_le x i))

end CoordinateExtrema

/-! ### Deterministic quantization, sliding-window `AdamStats`, and practical step -/

section PracticalProcedures

/-- Deterministic $b$-bit quantizer $Q(x, \delta, \Delta) = \lfloor(x - \delta)/u + 1/2\rfloor$
with step size $u = (\Delta - \delta) / (2^b - 1)$. -/
noncomputable def detQuant (b : ℕ) (x δ Δ : ℝ) : ℤ :=
  ⌊(x - δ) / FloatingPoint.bitQuantStep (Δ - δ) b + 1 / 2⌋
theorem detQuant_def (b : ℕ) (x δ Δ : ℝ) :
    detQuant b x δ Δ = ⌊(x - δ) / FloatingPoint.bitQuantStep (Δ - δ) b + 1 / 2⌋ := rfl
@[simp, grind =] theorem detQuant_apply (b : ℕ) (x δ Δ : ℝ) :
    detQuant b x δ Δ = ⌊(x - δ) / FloatingPoint.bitQuantStep (Δ - δ) b + 1 / 2⌋ := rfl

/-- Inverse quantizer $Q^{-1}(x_Q, \delta, \Delta) = x_Q \cdot u + \delta$ with step size
$u = (\Delta - \delta) / (2^b - 1)$. -/
noncomputable def detDequant (b : ℕ) (xQ : ℤ) (δ Δ : ℝ) : ℝ :=
  (xQ : ℝ) * FloatingPoint.bitQuantStep (Δ - δ) b + δ
theorem detDequant_def (b : ℕ) (xQ : ℤ) (δ Δ : ℝ) :
    detDequant b xQ δ Δ = (xQ : ℝ) * FloatingPoint.bitQuantStep (Δ - δ) b + δ := rfl
@[simp, grind =] theorem detDequant_apply (b : ℕ) (xQ : ℤ) (δ Δ : ℝ) :
    detDequant b xQ δ Δ = (xQ : ℝ) * FloatingPoint.bitQuantStep (Δ - δ) b + δ := rfl

/-- Coordinatewise deterministic quantizer on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def detQuantVec {d : ℕ} (b : ℕ) (x : EuclideanSpace ℝ (Fin d)) (δ Δ : ℝ) :
    Fin d → ℤ := fun i ↦ detQuant b (x i) δ Δ
theorem detQuantVec_def {d : ℕ} (b : ℕ) (x : EuclideanSpace ℝ (Fin d)) (δ Δ : ℝ) :
    detQuantVec b x δ Δ = fun i ↦ detQuant b (x i) δ Δ := rfl
@[simp, grind =] theorem detQuantVec_apply {d : ℕ} (b : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (δ Δ : ℝ) (i : Fin d) : detQuantVec b x δ Δ i = detQuant b (x i) δ Δ := rfl

/-- Coordinatewise inverse quantizer mapping `Fin d → ℤ` back to `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def detDequantVec {d : ℕ} (b : ℕ) (xQ : Fin d → ℤ) (δ Δ : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ detDequant b (xQ i) δ Δ
theorem detDequantVec_def {d : ℕ} (b : ℕ) (xQ : Fin d → ℤ) (δ Δ : ℝ) :
    detDequantVec b xQ δ Δ = WithLp.toLp 2 fun i ↦ detDequant b (xQ i) δ Δ := rfl
@[simp, grind =] theorem detDequantVec_apply {d : ℕ} (b : ℕ) (xQ : Fin d → ℤ) (δ Δ : ℝ)
    (i : Fin d) : detDequantVec b xQ δ Δ i = detDequant b (xQ i) δ Δ := rfl
@[simp] theorem detDequantVec_zero_zero {d : ℕ} (b : ℕ) :
    detDequantVec b (fun _ : Fin d ↦ (0 : ℤ)) 0 0 = 0 := by
  ext i; simp [FloatingPoint.bitQuantStep_def]

/-- Exact bridge between round-trip deterministic quantization
$Q^{-1}(Q(x, \delta, \Delta), \delta, \Delta)$ and `FloatingPoint.affineUniformQuantize`. -/
theorem detDequant_detQuant_eq_affineUniformQuantize (b : ℕ) (x δ Δ : ℝ) :
    detDequant b (detQuant b x δ Δ) δ Δ =
      FloatingPoint.affineUniformQuantize δ Δ (FloatingPoint.bitQuantStep 1 b) x := by
  rw [detDequant_def, detQuant_def, FloatingPoint.affineUniformQuantize_apply,
    FloatingPoint.uniformQuantize_apply, div_div, FloatingPoint.mul_bitQuantStep_one]
  have hmul : (Δ - δ) * (FloatingPoint.bitQuantStep 1 b *
      (⌊(x - δ) / FloatingPoint.bitQuantStep (Δ - δ) b + 1 / 2⌋ : ℝ)) =
      (⌊(x - δ) / FloatingPoint.bitQuantStep (Δ - δ) b + 1 / 2⌋ : ℝ) *
        FloatingPoint.bitQuantStep (Δ - δ) b := by
    rw [← mul_assoc, FloatingPoint.mul_bitQuantStep_one, mul_comm]
  rw [hmul, add_comm]

/-- Half-step deterministic quantization error bound when $\delta < \Delta$ and $1 \le b$:
$|Q^{-1}(Q(x, \delta, \Delta), \delta, \Delta) - x| \le (\Delta - \delta) / (2 (2^b - 1))$. -/
theorem abs_detDequant_detQuant_sub_le {b : ℕ} {δ Δ : ℝ} (hδΔ : δ < Δ) (hb : 1 ≤ b) (x : ℝ) :
    |detDequant b (detQuant b x δ Δ) δ Δ - x| ≤ (Δ - δ) / (2 * ((2 : ℝ) ^ b - 1)) := by
  rw [detDequant_detQuant_eq_affineUniformQuantize]
  exact FloatingPoint.abs_affineUniformQuantize_bitQuantStep_sub_le hδΔ hb x

/-- Dynamic sliding-window sparse statistics `AdamStats` computing the bias-corrected unrolled
exponential moving average over active circular buffer slots $s \in \{0, \dots, \min(t, m) - 1\}$
with decay exponent $r = (t - 1 - s) \bmod m$. -/
noncomputable def adamStats {m d : ℕ} (β : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((1 - β) / (1 - β ^ t)) •
    ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < min t m),
      (β ^ ((t - 1 - s.1) % m)) •
        WithLp.toLp 2 (fun j ↦ if j ∈ (G_buf s).1 then (G_buf s).2 j else 0)
theorem adamStats_def {m d : ℕ} (β : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (t : ℕ) :
    adamStats β G_buf t = ((1 - β) / (1 - β ^ t)) •
      ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < min t m),
        (β ^ ((t - 1 - s.1) % m)) •
          WithLp.toLp 2 (fun j ↦ if j ∈ (G_buf s).1 then (G_buf s).2 j else 0) := rfl
@[simp, grind =] theorem adamStats_apply {m d : ℕ} (β : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (t : ℕ) (j : Fin d) :
    adamStats β G_buf t j = ((1 - β) / (1 - β ^ t)) *
      ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < min t m),
        β ^ ((t - 1 - s.1) % m) * (if j ∈ (G_buf s).1 then (G_buf s).2 j else 0) := by
  rw [adamStats_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  exact (map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) j) _ _).trans (by simp)
@[simp] theorem adamStats_zero {m d : ℕ} (β : ℝ) (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) :
    adamStats β G_buf 0 = 0 := by ext j; simp

/-- Element-wise value squaring $\mathcal{G}^2 = (\mathcal{I}, \mathcal{V}^2)$ of the sparse
sliding-window buffer. -/
def sqSparseBuf {m d : ℕ} (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) :
    Fin m → Finset (Fin d) × (Fin d → ℝ) := fun s ↦ ((G_buf s).1, fun j ↦ ((G_buf s).2 j) ^ 2)
theorem sqSparseBuf_def {m d : ℕ} (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) :
    sqSparseBuf G_buf = fun s ↦ ((G_buf s).1, fun j ↦ ((G_buf s).2 j) ^ 2) := rfl
@[simp, grind =] theorem sqSparseBuf_fst {m d : ℕ} (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ))
    (s : Fin m) : (sqSparseBuf G_buf s).1 = (G_buf s).1 := rfl
@[simp, grind =] theorem sqSparseBuf_snd {m d : ℕ} (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ))
    (s : Fin m) (j : Fin d) : (sqSparseBuf G_buf s).2 j = ((G_buf s).2 j) ^ 2 := rfl

/-- Coordinatewise nonnegativity of the second-moment estimate `adamStats β (sqSparseBuf G_buf) t`
for $0 \le \beta < 1$ and $t \ge 1$ (where $1 - \beta^t > 0$). -/
theorem adamStats_sqSparseBuf_nonneg {m d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) {t : ℕ} (ht : 1 ≤ t) (j : Fin d) :
    0 ≤ adamStats β (sqSparseBuf G_buf) t j := by
  have hden : 0 < 1 - β ^ t := by linarith [pow_lt_one₀ hβ0 hβ1 (by omega : t ≠ 0)]
  rw [adamStats_apply]
  refine mul_nonneg (div_nonneg (by linarith) hden.le) (Finset.sum_nonneg fun s _ ↦ ?_)
  refine mul_nonneg (pow_nonneg hβ0 _) ?_
  by_cases hj : j ∈ (G_buf s).1 <;> simp [hj, sq_nonneg]

/-- Practical MicroAdam preconditioned update direction
$u_t = \hat{m}_t / (\epsilon + \sqrt{\hat{v}_t})$. -/
noncomputable def practicalUpdate {d : ℕ} (mHat vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ mHat i / (ε + Real.sqrt (vHat i))
theorem practicalUpdate_def {d : ℕ} (mHat vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    practicalUpdate mHat vHat ε = WithLp.toLp 2 fun i ↦ mHat i / (ε + Real.sqrt (vHat i)) := rfl
@[simp, grind =] theorem practicalUpdate_apply {d : ℕ} (mHat vHat : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (i : Fin d) : practicalUpdate mHat vHat ε i = mHat i / (ε + Real.sqrt (vHat i)) := rfl

/-- When $t \le m$ and each slot $s < t$ of `G_buf` stores $g_{s+1}$, `adamStats` coincides with
the exact bias-corrected Adam moving average
$\frac{1}{1 - \beta^t} ((1 - \beta) \sum_{\tau=1}^t \beta^{t-\tau} g_\tau)$ (with strictly positive
denominator $1 - \beta^t > 0$ whenever $1 \le t$ and $0 \le \beta < 1$, and $0 = 0$ at $t = 0$). -/
theorem adamStats_eq_movingAvg_of_le {m d : ℕ} (β : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (htm : t ≤ m)
    (hslot : ∀ s : Fin m, s.1 < t →
      WithLp.toLp 2 (fun j ↦ if j ∈ (G_buf s).1 then (G_buf s).2 j else 0) = g (s.1 + 1)) :
    adamStats β G_buf t =
      (1 / (1 - β ^ t)) • ((1 - β) • ∑ τ ∈ Finset.Icc 1 t, (β ^ (t - τ)) • g τ) := by
  rw [adamStats_def, smul_smul, one_div_mul_eq_div, Nat.min_eq_left htm]; congr 1
  refine Finset.sum_bij (fun (s : Fin m) _ ↦ s.1 + 1) (fun s hs ↦ by
      have hlt := (Finset.mem_filter.mp hs).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by omega)) (fun τ hτ ↦ ?_) (fun s hs ↦ ?_)
  · rcases Finset.mem_Icc.mp hτ with ⟨h1, hle⟩
    exact ⟨⟨τ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp; omega⟩
  · have hlt := (Finset.mem_filter.mp hs).2
    rw [show (t - 1 - s.1) % m = t - (s.1 + 1) by
      rw [show t - 1 - s.1 = t - (s.1 + 1) by omega, Nat.mod_eq_of_lt (by omega)], hslot s hlt]

private lemma adamRollout_firstMoment_unrolled {d : ℕ} (cfg : Optimization.AdamParams)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin d → ℝ) :
    ∀ t : ℕ, ∀ j : Fin d,
      (Optimization.adamRollout cfg (fun n _ ↦ fun i ↦ g (n + 1) i) t
          (Optimization.AdamState.init θ₀)).firstMoment j =
        (1 - cfg.beta1) * ∑ τ ∈ Finset.Icc 1 t, cfg.beta1 ^ (t - τ) * g τ j
  | 0, _ => by simp
  | t + 1, j => by
    rw [Optimization.adamRollout_succ, Optimization.adamStep_firstMoment,
      Optimization.adamRollout_step, Optimization.AdamState.init_step, zero_add,
      adamRollout_firstMoment_unrolled cfg g θ₀ t j]
    have hsplit : Finset.Icc 1 (t + 1) = Insert.insert (t + 1) (Finset.Icc 1 t) := by
      ext τ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
    have hsum : ∑ x ∈ Finset.Icc 1 t, cfg.beta1 ^ (t + 1 - x) * g x j =
        cfg.beta1 * ∑ x ∈ Finset.Icc 1 t, cfg.beta1 ^ (t - x) * g x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ t := (Finset.mem_Icc.mp hx).2
      rw [show t + 1 - x = (t - x) + 1 by omega, pow_succ]; ring
    rw [hsum]; ring

/-- Coordinatewise equivalence between `adamStats` and `Optimization.adamFirstMomentHat` along
`Optimization.adamRollout` when $t \le m$. -/
theorem adamStats_eq_adamFirstMomentHat_of_le {m d : ℕ} (cfg : Optimization.AdamParams)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : Fin d → ℝ) {t : ℕ} (htm : t ≤ m)
    (hslot : ∀ s : Fin m, s.1 < t →
      WithLp.toLp 2 (fun j ↦ if j ∈ (G_buf s).1 then (G_buf s).2 j else 0) = g (s.1 + 1))
    (j : Fin d) :
    adamStats cfg.beta1 G_buf t j = Optimization.adamFirstMomentHat cfg
      (Optimization.adamRollout cfg (fun n _ ↦ fun i ↦ g (n + 1) i) t
        (Optimization.AdamState.init θ₀)) j := by
  rw [adamStats_eq_movingAvg_of_le cfg.beta1 G_buf g htm hslot,
    Optimization.adamFirstMomentHat_def, Optimization.adamRollout_step,
    Optimization.AdamState.init_step, zero_add, adamRollout_firstMoment_unrolled cfg g θ₀ t j]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ τ ∈ Finset.Icc 1 t, (cfg.beta1 ^ (t - τ)) • g τ) j =
      ∑ τ ∈ Finset.Icc 1 t, cfg.beta1 ^ (t - τ) * g τ j :=
    (map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) j) _ _).trans (by simp)
  rw [hsum]; ring

/-- Active-coordinate support bound for `adamStats`: at most $m k$ nonzero coordinates. -/
theorem card_support_adamStats_le {m d k : ℕ} (β : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (t : ℕ)
    (hcard : ∀ s : Fin m, ((G_buf s).1).card ≤ k) :
    (Finset.univ.filter fun i : Fin d ↦ adamStats β G_buf t i ≠ 0).card ≤ m * k := by
  have hsub : (Finset.univ.filter fun i : Fin d ↦ adamStats β G_buf t i ≠ 0) ⊆
      Finset.univ.biUnion (fun s : Fin m ↦ (G_buf s).1) := fun i hi ↦ by
    have hne : adamStats β G_buf t i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hnot
    exact hne (by rw [adamStats_apply, Finset.sum_eq_zero (fun s _ ↦ by simp [hnot s]), mul_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun s _ ↦ hcard s).trans_eq (by simp [Finset.sum_const])))

/-- Active-coordinate support bound for $u_t = \hat{m}_t / (\epsilon + \sqrt{\hat{v}_t})$. -/
theorem card_support_practicalUpdate_le {m d k : ℕ} (β₁ ε : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (vHat : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcard : ∀ s : Fin m, ((G_buf s).1).card ≤ k) :
    (Finset.univ.filter fun i : Fin d ↦
        practicalUpdate (adamStats β₁ G_buf t) vHat ε i ≠ 0).card ≤ m * k := by
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (card_support_adamStats_le β₁ G_buf t hcard)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, fun hm0 ↦ hi.2 (by rw [practicalUpdate_apply, hm0, zero_div])⟩

/-- At window size $m = 10$ and per-step Top-$k$ budget $k = \lfloor d / 100 \rfloor$, the update
$u_t$ has at most $\lfloor d / 10 \rfloor$ active coordinates. -/
theorem card_support_practicalUpdate_ten_le {d : ℕ} (β₁ ε : ℝ)
    (G_buf : Fin 10 → Finset (Fin d) × (Fin d → ℝ)) (vHat : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcard : ∀ s : Fin 10, ((G_buf s).1).card ≤ d / 100) :
    (Finset.univ.filter fun i : Fin d ↦
        practicalUpdate (adamStats β₁ G_buf t) vHat ε i ≠ 0).card ≤ d / 10 := by
  have h1 := card_support_practicalUpdate_le β₁ ε G_buf vHat t hcard; omega

/-- At window size $m = 10$ and per-step Top-$k$ budget $k = \lfloor d / 100 \rfloor$, at least
$90\%$ of coordinates of $u_t$ are zero. -/
theorem sparsity_practicalUpdate_ten_ge {d : ℕ} (β₁ ε : ℝ)
    (G_buf : Fin 10 → Finset (Fin d) × (Fin d → ℝ)) (vHat : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcard : ∀ s : Fin 10, ((G_buf s).1).card ≤ d / 100) :
    0.9 * (d : ℝ) ≤ ((Finset.univ.filter fun i : Fin d ↦
        practicalUpdate (adamStats β₁ G_buf t) vHat ε i = 0).card : ℝ) := by
  let p : Fin d → Prop := fun i ↦ practicalUpdate (adamStats β₁ G_buf t) vHat ε i = 0
  have hpart := Finset.card_filter_add_card_filter_not p (s := (Finset.univ : Finset (Fin d)))
  simp only [Finset.card_fin] at hpart
  have hnz := card_support_practicalUpdate_ten_le β₁ ε G_buf vHat t hcard
  have hmul : (10 : ℝ) * ((d / 10 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 10
  have hpart_r : ((Finset.univ.filter p).card : ℝ) +
      ((Finset.univ.filter fun i : Fin d ↦ ¬ p i).card : ℝ) = (d : ℝ) := by exact_mod_cast hpart
  have hnz_r : ((Finset.univ.filter fun i : Fin d ↦ ¬ p i).card : ℝ) ≤ ((d / 10 : ℕ) : ℝ) := by
    exact_mod_cast hnz
  linarith

/-- Zeroing out the Top-$k$ support $a_t[\mathcal{I}_t] \gets 0$ equals $a_t - T_k(a_t)$. -/
theorem zeroOutSupport_eq_sub_topKApply {d : ℕ} (k : ℕ) (a : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (fun j ↦ if j ∈ Optimization.topKSupport (Fin d) k a then 0 else a j) =
      a - Optimization.topKApply (Fin d) k a := by
  ext j; rw [PiLp.sub_apply, Optimization.topKApply_apply]
  by_cases hj : j ∈ Optimization.topKSupport (Fin d) k a <;> simp [hj]

/-- Single step of Practical MicroAdam updating parameters $\theta_t$, quantized error feedback
$(e_t, \delta_t, \Delta_t)$, and circular sparse gradient window $\mathcal{G}$. -/
noncomputable def microAdamPracticalStep {m d : ℕ} [NeZero m] [NeZero d]
    (b k : ℕ) (β₁ β₂ ε η_t : ℝ) (t : ℕ)
    (θ_t : EuclideanSpace ℝ (Fin d)) (e_t : Fin d → ℤ) (δ_t Δ_t : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (g_t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) × ℝ × ℝ × (Fin m → Finset (Fin d) × (Fin d → ℝ)) :=
  let a_t := g_t + detDequantVec b e_t δ_t Δ_t
  let gTilde_t := Optimization.topKApply (Fin d) k a_t
  let r_t := a_t - gTilde_t
  let G_next := Function.update G_buf ⟨(t - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    (Optimization.topKSupport (Fin d) k a_t, fun j ↦ gTilde_t j)
  (θ_t - η_t • practicalUpdate (adamStats β₁ G_next t) (adamStats β₂ (sqSparseBuf G_next) t) ε,
    detQuantVec b r_t (vecMin r_t) (vecMax r_t), vecMin r_t, vecMax r_t, G_next)
theorem microAdamPracticalStep_def {m d : ℕ} [NeZero m] [NeZero d]
    (b k : ℕ) (β₁ β₂ ε η_t : ℝ) (t : ℕ)
    (θ_t : EuclideanSpace ℝ (Fin d)) (e_t : Fin d → ℤ) (δ_t Δ_t : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (g_t : EuclideanSpace ℝ (Fin d)) :
    microAdamPracticalStep b k β₁ β₂ ε η_t t θ_t e_t δ_t Δ_t G_buf g_t =
      let a_t := g_t + detDequantVec b e_t δ_t Δ_t
      let gTilde_t := Optimization.topKApply (Fin d) k a_t
      let r_t := a_t - gTilde_t
      let G_next := Function.update G_buf ⟨(t - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
        (Optimization.topKSupport (Fin d) k a_t, fun j ↦ gTilde_t j)
      (θ_t - η_t • practicalUpdate (adamStats β₁ G_next t) (adamStats β₂ (sqSparseBuf G_next) t) ε,
        detQuantVec b r_t (vecMin r_t) (vecMax r_t), vecMin r_t, vecMax r_t, G_next) := rfl

/-- `microAdamPracticalStep` preserves per-slot support $\le k$ and updates $\le m k$ entries. -/
theorem card_support_microAdamPracticalStep_le {m d : ℕ} [NeZero m] [NeZero d]
    (b k : ℕ) (β₁ β₂ ε η_t : ℝ) (t : ℕ)
    (θ_t : EuclideanSpace ℝ (Fin d)) (e_t : Fin d → ℤ) (δ_t Δ_t : ℝ)
    (G_buf : Fin m → Finset (Fin d) × (Fin d → ℝ)) (g_t : EuclideanSpace ℝ (Fin d))
    (hcard : ∀ s : Fin m, ((G_buf s).1).card ≤ k) :
    (∀ s : Fin m,
        (((microAdamPracticalStep b k β₁ β₂ ε η_t t θ_t e_t δ_t Δ_t G_buf g_t).2.2.2.2 s).1).card ≤
          k) ∧
      (Finset.univ.filter fun i : Fin d ↦
        (microAdamPracticalStep b k β₁ β₂ ε η_t t θ_t e_t δ_t Δ_t G_buf g_t).1 i - θ_t i ≠
          0).card ≤ m * k := by
  let out := microAdamPracticalStep b k β₁ β₂ ε η_t t θ_t e_t δ_t Δ_t G_buf g_t
  have hG_next : ∀ s : Fin m, ((out.2.2.2.2 s).1).card ≤ k := fun s ↦ by
    dsimp only [out]; rw [microAdamPracticalStep_def]; dsimp only
    by_cases hs : s = ⟨(t - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    · subst hs; rw [Function.update_self, Optimization.card_topKSupport]; exact Nat.min_le_left k _
    · rw [Function.update_of_ne hs]; exact hcard s
  let vHat_t := adamStats β₂ (sqSparseBuf out.2.2.2.2) t
  refine ⟨hG_next, (Finset.card_le_card fun i hi ↦ ?_).trans
    (card_support_practicalUpdate_le β₁ ε out.2.2.2.2 vHat_t t hG_next)⟩
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, fun hu0 ↦ hi.2 ?_⟩
  have hθ : out.1 i - θ_t i = -(η_t * practicalUpdate (adamStats β₁ out.2.2.2.2 t) vHat_t ε i) := by
    change (θ_t - η_t • practicalUpdate (adamStats β₁ out.2.2.2.2 t) vHat_t ε) i - θ_t i = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hθ, hu0, mul_zero, neg_zero]

end PracticalProcedures

/-! ### Optimizer-state memory footprint analysis -/

section MemoryFootprint

/-- Theoretical optimizer-state memory footprint (in bytes) of 32-bit AdamW ($8d$). -/
def memAdamW32 (d : ℝ) : ℝ := 8 * d
theorem memAdamW32_def (d : ℝ) : memAdamW32 d = 8 * d := rfl
@[simp, grind =] theorem memAdamW32_apply (d : ℝ) : memAdamW32 d = 8 * d := rfl

/-- Theoretical optimizer-state memory footprint (in bytes) of 16-bit AdamW ($4d$). -/
def memAdamW16 (d : ℝ) : ℝ := 4 * d
theorem memAdamW16_def (d : ℝ) : memAdamW16 d = 4 * d := rfl
@[simp, grind =] theorem memAdamW16_apply (d : ℝ) : memAdamW16 d = 4 * d := rfl

/-- Theoretical optimizer-state memory footprint (in bytes) of 8-bit AdamW ($2d$). -/
def memAdamW8 (d : ℝ) : ℝ := 2 * d
theorem memAdamW8_def (d : ℝ) : memAdamW8 d = 2 * d := rfl
@[simp, grind =] theorem memAdamW8_apply (d : ℝ) : memAdamW8 d = 2 * d := rfl

/-- Theoretical optimizer-state memory footprint (in bytes) of MicroAdam ($0.5d + 4mk$). -/
def memMicroAdam (d m k : ℝ) : ℝ := 0.5 * d + 4 * m * k
theorem memMicroAdam_def (d m k : ℝ) : memMicroAdam d m k = 0.5 * d + 4 * m * k := rfl
@[simp, grind =] theorem memMicroAdam_apply (d m k : ℝ) :
    memMicroAdam d m k = 0.5 * d + 4 * m * k := rfl

/-- Total GaLore low-rank projection entries $d_r = \sum_{i=1}^L A_i r$ for rank $r$. -/
def gaLoreProjDim {L : ℕ} (A : Fin L → ℝ) (r : ℝ) : ℝ := ∑ i : Fin L, A i * r
theorem gaLoreProjDim_def {L : ℕ} (A : Fin L → ℝ) (r : ℝ) :
    gaLoreProjDim A r = ∑ i : Fin L, A i * r := rfl

/-- Factorization $\sum_{i=1}^L A_i r = r \sum_{i=1}^L A_i$ of `gaLoreProjDim`. -/
theorem gaLoreProjDim_eq_mul_sum {L : ℕ} (A : Fin L → ℝ) (r : ℝ) :
    gaLoreProjDim A r = r * ∑ i : Fin L, A i := by
  rw [gaLoreProjDim_def, ← Finset.sum_mul, mul_comm]

/-- Nonnegativity of `gaLoreProjDim` when $A_i \ge 0$ and $r \ge 0$. -/
theorem gaLoreProjDim_nonneg {L : ℕ} {A : Fin L → ℝ} {r : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hr : 0 ≤ r) : 0 ≤ gaLoreProjDim A r := by
  rw [gaLoreProjDim_def]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA i) hr

/-- Theoretical memory footprint (in bytes) of 16-bit GaLore ($6d_r + 2\epsilon_1$). -/
def memGaLore16 (d_r ε₁ : ℝ) : ℝ := 6 * d_r + 2 * ε₁
theorem memGaLore16_def (d_r ε₁ : ℝ) : memGaLore16 d_r ε₁ = 6 * d_r + 2 * ε₁ := rfl
@[simp, grind =] theorem memGaLore16_apply (d_r ε₁ : ℝ) :
    memGaLore16 d_r ε₁ = 6 * d_r + 2 * ε₁ := rfl

/-- Theoretical memory footprint (in bytes) of 8-bit GaLore ($4d_r + 2\epsilon_1$). -/
def memGaLore8 (d_r ε₁ : ℝ) : ℝ := 4 * d_r + 2 * ε₁
theorem memGaLore8_def (d_r ε₁ : ℝ) : memGaLore8 d_r ε₁ = 4 * d_r + 2 * ε₁ := rfl
@[simp, grind =] theorem memGaLore8_apply (d_r ε₁ : ℝ) :
    memGaLore8 d_r ε₁ = 4 * d_r + 2 * ε₁ := rfl

/-- Exact window-size break-even threshold $m_{\max} = 37.5$ at $k = d / 100$ ($d > 0$). -/
theorem memMicroAdam_eq_memAdamW8_iff {d m : ℝ} (hd : 0 < d) :
    memMicroAdam d m (d / 100) = memAdamW8 d ↔ m = 37.5 := by
  rw [memMicroAdam_def, memAdamW8_def]; constructor <;> intro h <;> nlinarith

/-- Strict memory savings $M_{\mu\mathrm{A}}(m) < M_{\mathrm{AW8}}$ iff $m < 37.5$ ($d > 0$). -/
theorem memMicroAdam_lt_memAdamW8_iff {d m : ℝ} (hd : 0 < d) :
    memMicroAdam d m (d / 100) < memAdamW8 d ↔ m < 37.5 := by
  rw [memMicroAdam_def, memAdamW8_def]; constructor <;> intro h <;> nlinarith

/-- At $m = 10$ and $k = d / 100$, MicroAdam uses $0.9 d$ bytes of optimizer state. -/
theorem memMicroAdam_ten (d : ℝ) : memMicroAdam d 10 (d / 100) = 0.9 * d := by
  rw [memMicroAdam_def]; ring

/-- At $m = 10$ and $k = d / 100$ ($d > 0$), MicroAdam uses less than half of 8-bit AdamW. -/
theorem memMicroAdam_ten_lt_half_memAdamW8 {d : ℝ} (hd : 0 < d) :
    memMicroAdam d 10 (d / 100) < 0.5 * memAdamW8 d := by
  rw [memMicroAdam_ten, memAdamW8_def]; linarith

/-- 8-bit GaLore uses at most as much memory as 16-bit GaLore whenever $d_r \ge 0$. -/
theorem memGaLore8_le_memGaLore16 {d_r ε₁ : ℝ} (hdr : 0 ≤ d_r) :
    memGaLore8 d_r ε₁ ≤ memGaLore16 d_r ε₁ := by
  rw [memGaLore8_def, memGaLore16_def]; linarith

end MemoryFootprint

/-! ### Top-`k` contractive gradient compressor bridge -/

section TopKBridge

/-- Top-$k$ coordinate sparsification (`Optimization.topKApply (Fin d) k`) satisfies
`IsContractiveGradCompressor` with contraction factor $q = \sqrt{1 - k / d}$ for $1 \le k \le d$. -/
theorem isContractiveGradCompressor_topK {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsContractiveGradCompressor (Optimization.topKApply (Fin d) k)
      (Real.sqrt (1 - (k : ℝ) / (d : ℝ))) := by
  have hd1 : 1 ≤ d := hk1.trans hkd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hkd_r : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hdiv_pos : 0 < (k : ℝ) / (d : ℝ) := div_pos (Nat.cast_pos.mpr hk1) hd_pos
  have hsub_nonneg : 0 ≤ 1 - (k : ℝ) / (d : ℝ) := sub_nonneg.mpr ((div_le_one hd_pos).mpr hkd_r)
  rw [isContractiveGradCompressor_iff]
  refine ⟨Optimization.measurable_topKApply (Fin d) k, Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt hsub_nonneg (by linarith)).trans_eq Real.sqrt_one, fun x ↦ ?_⟩
  have hsq := Optimization.norm_topKApply_sub_sq_le_div (ι := Fin d) (by simpa using hd1)
    (by simpa using hkd) x
  simp only [Fintype.card_fin] at hsq
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hsub_nonneg, Real.sqrt_sq (norm_nonneg _)] at hrt

end TopKBridge

/-! ### Low-rank SVD contractive gradient compressor bridge -/

section LowRankSVDCompressor

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius approximation error bound for rank-$R$ truncated singular-value projection
on `Matrix (Fin d) (Fin d) ℝ`: when $1 \le d$ and $R \le d$,
$\|\mathrm{truncatedSVD}_R(A) - A\|_F^2 \le (1 - R / d) \|A\|_F^2$. -/
theorem frobenius_norm_truncatedSVD_sub_sq_le_div {d R : ℕ} (hd : 1 ≤ d) (hRd : R ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.truncatedSVD R - A‖ ^ 2 ≤ (1 - (R : ℝ) / (d : ℝ)) * ‖A‖ ^ 2 := by
  let m := min (Fintype.card (Fin d)) (Fintype.card (Fin d))
  have hm : m = d := by simp [m]
  let σ : ℕ → ℝ := (Matrix.toEuclideanLin A).singularValues
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < R
  let T : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ R ≤ (j : ℕ)
  have hhead : ‖A.truncatedSVD R‖ ^ 2 = ∑ j ∈ S, σ j ^ 2 :=
    PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A R
  have htail : ‖A.truncatedSVD R - A‖ ^ 2 = ∑ j ∈ T, σ j ^ 2 := by
    rw [norm_sub_rev]
    exact A.frobenius_norm_sub_truncatedSVD_sq R
  have hfull : ‖A‖ ^ 2 = ∑ j : Fin m, σ j ^ 2 := by
    have hd_svd : A.truncatedSVD d = A :=
      PaperLib.Matrix.truncatedSVD_of_card_right_le A (by simp)
    have hsq := PaperLib.Matrix.frobenius_norm_truncatedSVD_sq A d
    rw [hd_svd] at hsq
    change ‖A‖ ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < d), σ j ^ 2 at hsq
    have hflt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < d) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ hm ▸ j.isLt
    rwa [hflt] at hsq
  have hT_eq : T = Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < R) := by
    ext j
    simp [T]
  have hpyth : ‖A.truncatedSVD R‖ ^ 2 + ‖A.truncatedSVD R - A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [hhead, htail, hfull, hT_eq]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < R)
      (fun j : Fin m ↦ σ j ^ 2)
  have hS_nat : S.card = R := by
    dsimp only [S]
    rw [Fin.card_filter_val_lt]
    omega
  have hT_nat : T.card = d - R := by
    have hcard := Finset.card_filter_add_card_filter_not (fun j : Fin m ↦ (j : ℕ) < R)
      (s := (Finset.univ : Finset (Fin m)))
    rw [← hT_eq, hS_nat, Finset.card_fin] at hcard
    omega
  have hS_card : (S.card : ℝ) = (R : ℝ) := by exact_mod_cast hS_nat
  have hT_card : (T.card : ℝ) = (d : ℝ) - (R : ℝ) := by rw [hT_nat, Nat.cast_sub hRd]
  have hdouble : ∑ i ∈ S, ∑ j ∈ T, σ j ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ T, σ i ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      (Matrix.toEuclideanLin A).sq_singularValues_antitone
        ((Finset.mem_filter.mp hi).2.le.trans (Finset.mem_filter.mp hj).2)
  have hlhs : ∑ i ∈ S, ∑ j ∈ T, σ j ^ 2 = (R : ℝ) * ‖A.truncatedSVD R - A‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hS_card, htail]
  have hrhs : ∑ i ∈ S, ∑ j ∈ T, σ i ^ 2 = ((d : ℝ) - (R : ℝ)) * ‖A.truncatedSVD R‖ ^ 2 := by
    have hinner : ∑ i ∈ S, ∑ _ ∈ T, σ i ^ 2 = ∑ i ∈ S, (T.card : ℝ) * σ i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hinner, ← Finset.mul_sum, hT_card, hhead]
  have hmul_le : (d : ℝ) * ‖A.truncatedSVD R - A‖ ^ 2 ≤ ((d : ℝ) - (R : ℝ)) * ‖A‖ ^ 2 := by
    calc (d : ℝ) * ‖A.truncatedSVD R - A‖ ^ 2
        = (R : ℝ) * ‖A.truncatedSVD R - A‖ ^ 2 +
            ((d : ℝ) - (R : ℝ)) * ‖A.truncatedSVD R - A‖ ^ 2 := by ring
      _ ≤ ((d : ℝ) - (R : ℝ)) * ‖A.truncatedSVD R‖ ^ 2 +
            ((d : ℝ) - (R : ℝ)) * ‖A.truncatedSVD R - A‖ ^ 2 := by linarith
      _ = ((d : ℝ) - (R : ℝ)) * (‖A.truncatedSVD R‖ ^ 2 + ‖A.truncatedSVD R - A‖ ^ 2) := by ring
      _ = ((d : ℝ) - (R : ℝ)) * ‖A‖ ^ 2 := by rw [hpyth]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdiv : ‖A.truncatedSVD R - A‖ ^ 2 ≤ (((d : ℝ) - (R : ℝ)) / (d : ℝ)) * ‖A‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hd_pos]
    exact hmul_le
  rwa [sub_div, div_self hd_pos.ne'] at hdiv

/-- Frobenius approximation error bound for rank-$R$ truncated singular-value projection on
`Matrix (Fin d) (Fin d) ℝ`: when $1 \le d$ and $R \le d$,
$\|\mathrm{truncatedSVD}_R(A) - A\|_F \le \sqrt{1 - R / d} \, \|A\|_F$. -/
theorem frobenius_norm_truncatedSVD_sub_le_sqrt {d R : ℕ} (hd : 1 ≤ d) (hRd : R ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.truncatedSVD R - A‖ ≤ Real.sqrt (1 - (R : ℝ) / (d : ℝ)) * ‖A‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub_nonneg : 0 ≤ 1 - (R : ℝ) / (d : ℝ) :=
    sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast hRd))
  have hrt := Real.sqrt_le_sqrt (frobenius_norm_truncatedSVD_sub_sq_le_div hd hRd A)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hsub_nonneg, Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Rank-$R$ truncated singular-value projection (`fun A ↦ A.truncatedSVD R`) on
`Matrix (Fin d) (Fin d) ℝ` is a deterministic $(R / d)$-contractive compressor in the Frobenius
norm (`Optimization.IsDetContractiveCompressor`) whenever $1 \le d$ and $R \le d$. -/
theorem isDetContractiveCompressor_truncatedSVD {d R : ℕ} (hd : 1 ≤ d) (hRd : R ≤ d) :
    Optimization.IsDetContractiveCompressor
      (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.truncatedSVD R) ((R : ℝ) / (d : ℝ)) := by
  rw [Optimization.isDetContractiveCompressor_iff]
  exact fun A ↦ frobenius_norm_truncatedSVD_sub_sq_le_div hd hRd A

end LowRankSVDCompressor

end Papers.arxiv_2405_15593
