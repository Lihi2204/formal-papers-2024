module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.FaceSolutions
public import Papers.arxiv_2407_01451.VertexSolutions
public import Papers.arxiv_2407_01451.ZnGeneralization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancies and Sharp Repairs (`arXiv:2407.01451v3`)

This module formalizes compiling genuine-carrier counterexamples and sharp mathematical repairs
for the four compiled-source misstatements in Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v3`), verified under standard Lean axioms:

1. **Erratum 1 — Modular period $\pmod{\pi}$ instead of $\pmod{\pi i}$ in Section 5 and
   Appendix A**: for the unrescaled hyperbolic weights entering
   $\Gamma_f = 2\cosh(b_f + \sum_{j \in s(f)} w_{f,j}\sigma_j^z)$ and
   $\Gamma_v = 2\cosh(b_v + \sum_{j \in s(v)} w_{v,j}\sigma_j^z)$, the modular period is $\pi i$
   (along the imaginary axis), whereas $\pi$ is the period only after dividing by $i$ in the
   rescaled cosine formulation $\cos(b + \sum_j w_j \sigma_j^z)$.
2. **Erratum 2 — Unmultiplied hidden bias $b$ in Section 8, Equation (25)**: the hidden bias $b$
   must couple linearly to the $N$-dimensional hidden qudit variable $u \in \{0, \dots, N-1\}$
   via $\exp(u \frac{2\pi i}{N} (b + \sum_i a_i v_i))$ rather than appearing outside the $u$
   factor as $\exp(b + \sum_i u w_i v_i)$.
3. **Erratum 3 — $\mathbb{Z}_N$ self-inverses and unsigned face flux in Section 8,
   Equation (24)**: for $N \ge 3$ elements of $\mathbb{Z}_N$ are not self-inverse ($1 \neq -1$
   in $\mathbb{Z}_3$), and the unsigned flux sum $\sum_i v_i$ breaks both global torus neutrality
   and $A_v^g$ vertex gauge invariance, both of which hold for the oriented flux
   `znFaceFluxSum`.
4. **Erratum 4 — $A_+$ vs. $A_-$ ambiguity in Appendix B, lines 661–665 and Equation (49)**:
   when $b \neq 0$, the all-$+1$ vertex factor $A_+ = \cos(b + \sum w_j)$ and all-$-1$ factor
   $A_- = \cos(b - \sum w_j)$ can differ ($A_+ = 1 \neq -1 = A_-$ on `halfPiBiasParams`), so
   Selected Configurations 1–2 fail if $A$ is replaced uniformly by $A_+$, while distinguishing
   $A_+$ from $A_-$ yields Equation (50) ($A_-^4 = A_+^4$) and hence $A_-^{12} = A_+^{12}$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-! ## Erratum 1: Modular Period $\pmod{\pi}$ vs. $\pmod{\pi i}$ -/

private lemma cosh_real_add_imag_ne_zero {x y : ℝ} (hx : x ≠ 0) :
    Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  rw [cosh_eq_zero_iff] at hzero
  rcases hzero with ⟨k, hk⟩
  have hk' : ((x : ℂ) + (y : ℂ) * Complex.I).re =
      ((((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I).re := by
    rw [hk]
    congr 1
    push_cast
    ring
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero] at hk'
  exact hx hk'

private lemma gammaVertex_deng_ne_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (W : FRRBMParams) (hbv : W.bv = 0) (hwv : ∀ j, W.wv j = (Real.pi / 2 : ℂ) * Complex.I)
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex W Lx Ly v S ≠ 0 := by
  rw [gammaVertex_def, hbv]
  simp only [hwv, zero_add, spinAtC_def, spinAt_def]
  refine mul_ne_zero (by norm_num) ?_
  have harg :
      (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
      (((Real.pi / 2) * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) +
        bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v)))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.cosh_mul_I]
  cases S (edgeEquiv Lx Ly (vertexEdge1 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge2 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge3 v)) <;>
    cases S (edgeEquiv Lx Ly (vertexEdge4 v))
  all_goals
    simp only [bitSpin_false, bitSpin_true]
    norm_num
    first | done | { ring_nf; rw [mul_comm (Real.pi : ℂ) 2, Complex.cos_two_pi]; norm_num }

private lemma faceFlux_singleHorizFlip_ne_one {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLy : 2 ≤ Ly) :
    faceFlux ((0 : Fin Lx), (0 : Fin Ly))
      (flipEdges {horizEdge (0 : Fin Lx) (0 : Fin Ly)} (configS1 Lx Ly)) ≠ 1 := by
  have hLy1 : Ly ≠ 1 := by omega
  rw [faceFlux_def]
  simp only [spinAt_def, flipEdges_apply, Finset.mem_singleton, faceEdge1_def, faceEdge2_def,
    faceEdge3_def, faceEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, ↓reduceIte,
    Sum.inl.injEq, Prod.mk.injEq, true_and, configS1_apply, Bool.not_true, bitSpin_true,
    bitSpin_false]
  simp [hLy1]
  norm_num

/-- FRRBM parameters testing the real-$\pi$ bias shift $(b_f, w_{f,j}) = (\pi, \frac{\pi}{4} i)$
with standard isotropic vertex parameters $(b_v, w_{v,j}) = (0, \frac{\pi}{2} i)$. -/
noncomputable def faceRealPiBiasParams : FRRBMParams where
  a := 0
  bv := 0
  wv := fun _ ↦ (Real.pi / 2 : ℂ) * Complex.I
  bf := (Real.pi : ℂ)
  wf := fun _ ↦ (Real.pi / 4 : ℂ) * Complex.I

private lemma faceRealPiBiasParams_bv : faceRealPiBiasParams.bv = 0 := rfl
private lemma faceRealPiBiasParams_wv (j : Fin 4) :
    faceRealPiBiasParams.wv j = (Real.pi / 2 : ℂ) * Complex.I := rfl
private lemma faceRealPiBiasParams_bf : faceRealPiBiasParams.bf = (Real.pi : ℂ) := rfl
private lemma faceRealPiBiasParams_wf (j : Fin 4) :
    faceRealPiBiasParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := rfl

/-- **Erratum 1(a) Counterexample (Section 5 & Appendix A)**: taking $b_f = \pi \equiv 0 \pmod{\pi}$
and $w_{f,j} = \frac{\pi}{4} i$ gives $\cosh(\pi + \frac{\pi}{2} i) \neq 0$ on the odd-parity
configuration $(\mathrm{true}, \mathrm{false}, \mathrm{false}, \mathrm{false})$, violating
`IsFaceStabilizerParams` and breaking face stabilizer invariance $B_f |\Psi\rangle = |\Psi\rangle$
on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem erratum_face_real_pi_bias_counterexample :
    Complex.cosh
        (faceRealPiBiasParams.bf +
          faceRealPiBiasParams.wf 0 * (bitSpin true : ℂ) +
          faceRealPiBiasParams.wf 1 * (bitSpin false : ℂ) +
          faceRealPiBiasParams.wf 2 * (bitSpin false : ℂ) +
          faceRealPiBiasParams.wf 3 * (bitSpin false : ℂ)) ≠ 0 ∧
      ¬ IsFaceStabilizerParams faceRealPiBiasParams.bf faceRealPiBiasParams.wf ∧
      ∀ (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly], 2 ≤ Lx → 2 ≤ Ly →
        ¬ IsToricGroundState Lx Ly (frrbmState faceRealPiBiasParams Lx Ly) := by
  have hcosh :
      Complex.cosh
        (faceRealPiBiasParams.bf +
          faceRealPiBiasParams.wf 0 * (bitSpin true : ℂ) +
          faceRealPiBiasParams.wf 1 * (bitSpin false : ℂ) +
          faceRealPiBiasParams.wf 2 * (bitSpin false : ℂ) +
          faceRealPiBiasParams.wf 3 * (bitSpin false : ℂ)) ≠ 0 := by
    simp only [faceRealPiBiasParams_bf, faceRealPiBiasParams_wf, bitSpin_true, bitSpin_false,
      Complex.ofReal_neg, Complex.ofReal_one]
    have harg :
        (Real.pi : ℂ) + (Real.pi / 4 : ℂ) * Complex.I * -1 +
          (Real.pi / 4 : ℂ) * Complex.I * 1 + (Real.pi / 4 : ℂ) * Complex.I * 1 +
          (Real.pi / 4 : ℂ) * Complex.I * 1 =
        (Real.pi : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact cosh_real_add_imag_ne_zero Real.pi_ne_zero
  refine ⟨hcosh, ?_, ?_⟩
  · intro hparams
    have hodd : bitSpin true * bitSpin false * bitSpin false * bitSpin false = -1 := by
      simp [bitSpin_true, bitSpin_false]
    exact hcosh (((isFaceStabilizerParams_def _ _).mp hparams true false false false).mpr hodd)
  · intro Lx Ly _ _ _ hLy hgs
    rcases (isToricGroundState_iff Lx Ly).mp hgs with ⟨_, hfAll⟩
    have hfluxAll := (faceOp_frrbmState_eq_self_iff faceRealPiBiasParams Lx Ly).mp hfAll
    let Serr : SpinConfig Lx Ly :=
      flipEdges {horizEdge (0 : Fin Lx) (0 : Fin Ly)} (configS1 Lx Ly)
    have hwave : frrbmWave faceRealPiBiasParams Lx Ly Serr ≠ 0 := by
      rw [frrbmWave_def]
      refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
          gammaVertex_deng_ne_zero faceRealPiBiasParams faceRealPiBiasParams_bv
            faceRealPiBiasParams_wv v Serr
      · refine Finset.prod_ne_zero_iff.mpr fun f _ ↦ ?_
        rw [gammaFace_def]
        simp only [faceRealPiBiasParams_bf, faceRealPiBiasParams_wf, spinAtC_def, spinAt_def]
        refine mul_ne_zero (by norm_num) ?_
        have harg :
            (Real.pi : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge1 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge2 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge3 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge4 f))) : ℂ) =
            (Real.pi : ℂ) +
              (((Real.pi / 4) * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge1 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge2 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge3 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge4 f)))) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        exact cosh_real_add_imag_ne_zero Real.pi_ne_zero
    exact faceFlux_singleHorizFlip_ne_one hLy (hfluxAll Serr hwave (0, 0))

/-- FRRBM parameters testing a real-$\pi$ weight shift $w_{f,0} = \frac{\pi}{4} i + \pi$,
$w_{f,1} = w_{f,2} = w_{f,3} = \frac{\pi}{4} i$ with $b_f = 0$. -/
noncomputable def faceRealPiWeightParams : FRRBMParams where
  a := 0
  bv := 0
  wv := fun _ ↦ (Real.pi / 2 : ℂ) * Complex.I
  bf := 0
  wf := ![(Real.pi / 4 : ℂ) * Complex.I + Real.pi,
    (Real.pi / 4 : ℂ) * Complex.I,
    (Real.pi / 4 : ℂ) * Complex.I,
    (Real.pi / 4 : ℂ) * Complex.I]

private lemma faceRealPiWeightParams_bv : faceRealPiWeightParams.bv = 0 := rfl
private lemma faceRealPiWeightParams_wv (j : Fin 4) :
    faceRealPiWeightParams.wv j = (Real.pi / 2 : ℂ) * Complex.I := rfl
private lemma faceRealPiWeightParams_bf : faceRealPiWeightParams.bf = 0 := rfl
private lemma faceRealPiWeightParams_wf_0 :
    faceRealPiWeightParams.wf 0 = (Real.pi / 4 : ℂ) * Complex.I + Real.pi := rfl
private lemma faceRealPiWeightParams_wf_1 :
    faceRealPiWeightParams.wf 1 = (Real.pi / 4 : ℂ) * Complex.I := rfl
private lemma faceRealPiWeightParams_wf_2 :
    faceRealPiWeightParams.wf 2 = (Real.pi / 4 : ℂ) * Complex.I := rfl
private lemma faceRealPiWeightParams_wf_3 :
    faceRealPiWeightParams.wf 3 = (Real.pi / 4 : ℂ) * Complex.I := rfl

/-- **Erratum 1(b) Counterexample (Section 5 & Appendix A)**: taking $b_f = 0$,
$w_{f,0} = \frac{\pi}{4} i + \pi$, and $w_{f,1} = w_{f,2} = w_{f,3} = \frac{\pi}{4} i$ (so all
four weights are congruent to $\frac{\pi}{4} i \pmod{\pi}$) gives
$\cosh(-\pi + \frac{\pi}{2} i) \neq 0$ on $(\mathrm{true}, \mathrm{false}, \mathrm{false},
\mathrm{false})$, violating `IsFaceStabilizerParams` and breaking $B_f |\Psi\rangle = |\Psi\rangle$
on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem erratum_face_real_pi_weight_counterexample :
    Complex.cosh
        (faceRealPiWeightParams.bf +
          faceRealPiWeightParams.wf 0 * (bitSpin true : ℂ) +
          faceRealPiWeightParams.wf 1 * (bitSpin false : ℂ) +
          faceRealPiWeightParams.wf 2 * (bitSpin false : ℂ) +
          faceRealPiWeightParams.wf 3 * (bitSpin false : ℂ)) ≠ 0 ∧
      ¬ IsFaceStabilizerParams faceRealPiWeightParams.bf faceRealPiWeightParams.wf ∧
      ∀ (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly], 2 ≤ Lx → 2 ≤ Ly →
        ¬ IsToricGroundState Lx Ly (frrbmState faceRealPiWeightParams Lx Ly) := by
  have hcosh :
      Complex.cosh
        (faceRealPiWeightParams.bf +
          faceRealPiWeightParams.wf 0 * (bitSpin true : ℂ) +
          faceRealPiWeightParams.wf 1 * (bitSpin false : ℂ) +
          faceRealPiWeightParams.wf 2 * (bitSpin false : ℂ) +
          faceRealPiWeightParams.wf 3 * (bitSpin false : ℂ)) ≠ 0 := by
    simp only [faceRealPiWeightParams_bf, faceRealPiWeightParams_wf_0,
      faceRealPiWeightParams_wf_1, faceRealPiWeightParams_wf_2, faceRealPiWeightParams_wf_3,
      bitSpin_true, bitSpin_false, Complex.ofReal_neg, Complex.ofReal_one]
    have harg :
        (0 : ℂ) + ((Real.pi / 4 : ℂ) * Complex.I + Real.pi) * -1 +
          (Real.pi / 4 : ℂ) * Complex.I * 1 + (Real.pi / 4 : ℂ) * Complex.I * 1 +
          (Real.pi / 4 : ℂ) * Complex.I * 1 =
        ((-Real.pi : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    exact cosh_real_add_imag_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero)
  refine ⟨hcosh, ?_, ?_⟩
  · intro hparams
    have hodd : bitSpin true * bitSpin false * bitSpin false * bitSpin false = -1 := by
      simp [bitSpin_true, bitSpin_false]
    exact hcosh (((isFaceStabilizerParams_def _ _).mp hparams true false false false).mpr hodd)
  · intro Lx Ly _ _ _ hLy hgs
    rcases (isToricGroundState_iff Lx Ly).mp hgs with ⟨_, hfAll⟩
    have hfluxAll := (faceOp_frrbmState_eq_self_iff faceRealPiWeightParams Lx Ly).mp hfAll
    let Serr : SpinConfig Lx Ly :=
      flipEdges {horizEdge (0 : Fin Lx) (0 : Fin Ly)} (configS1 Lx Ly)
    have hwave : frrbmWave faceRealPiWeightParams Lx Ly Serr ≠ 0 := by
      rw [frrbmWave_def]
      refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
          gammaVertex_deng_ne_zero faceRealPiWeightParams faceRealPiWeightParams_bv
            faceRealPiWeightParams_wv v Serr
      · refine Finset.prod_ne_zero_iff.mpr fun f _ ↦ ?_
        rw [gammaFace_def]
        simp only [faceRealPiWeightParams_bf, faceRealPiWeightParams_wf_0,
          faceRealPiWeightParams_wf_1, faceRealPiWeightParams_wf_2, faceRealPiWeightParams_wf_3,
          spinAtC_def, spinAt_def]
        refine mul_ne_zero (by norm_num) ?_
        have harg :
            (0 : ℂ) +
              ((Real.pi / 4 : ℂ) * Complex.I + Real.pi) *
                (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge1 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I *
                (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge2 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I *
                (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge3 f))) : ℂ) +
              (Real.pi / 4 : ℂ) * Complex.I *
                (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge4 f))) : ℂ) =
            ((Real.pi * bitSpin (Serr (edgeEquiv Lx Ly (faceEdge1 f))) : ℝ) : ℂ) +
              (((Real.pi / 4) * (bitSpin (Serr (edgeEquiv Lx Ly (faceEdge1 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge2 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge3 f))) +
                bitSpin (Serr (edgeEquiv Lx Ly (faceEdge4 f)))) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        refine cosh_real_add_imag_ne_zero ?_
        cases Serr (edgeEquiv Lx Ly (faceEdge1 f)) <;> simp [Real.pi_ne_zero]
    exact faceFlux_singleHorizFlip_ne_one hLy (hfluxAll Serr hwave (0, 0))

/-- FRRBM parameters testing the real-$\pi$ vertex shift $(b_v, w_{v,j}) = (\pi, \pi)$
(matching Section 5, line 259 modulo $\pi$) with exact isotropic face weights
$(b_f, w_{f,j}) = (0, \frac{\pi}{4} i)$. -/
noncomputable def vertexRealPiBiasParams : FRRBMParams where
  a := 0
  bv := (Real.pi : ℂ)
  wv := fun _ ↦ (Real.pi : ℂ)
  bf := 0
  wf := fun _ ↦ (Real.pi / 4 : ℂ) * Complex.I

private lemma vertexRealPiBiasParams_bv : vertexRealPiBiasParams.bv = (Real.pi : ℂ) := rfl
private lemma vertexRealPiBiasParams_wv (j : Fin 4) :
    vertexRealPiBiasParams.wv j = (Real.pi : ℂ) := rfl
private lemma vertexRealPiBiasParams_bf : vertexRealPiBiasParams.bf = 0 := rfl
private lemma vertexRealPiBiasParams_wf (j : Fin 4) :
    vertexRealPiBiasParams.wf j = (Real.pi / 4 : ℂ) * Complex.I := rfl

private noncomputable def vertexRealPiGammaReal {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) : ℝ :=
  2 * Real.cosh
    (Real.pi * (1 + spinAt S (vertexEdge1 v) + spinAt S (vertexEdge2 v) +
      spinAt S (vertexEdge3 v) + spinAt S (vertexEdge4 v)))

private lemma gammaVertex_vertexRealPiBiasParams {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex vertexRealPiBiasParams Lx Ly v S = (vertexRealPiGammaReal v S : ℂ) := by
  rw [gammaVertex_def, vertexRealPiGammaReal]
  simp only [vertexRealPiBiasParams_bv, vertexRealPiBiasParams_wv, spinAtC_def,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh, Complex.ofReal_add,
    Complex.ofReal_one]
  congr 2
  ring

private lemma vertexRealPiGammaReal_pos {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    0 < vertexRealPiGammaReal v S :=
  mul_pos (by norm_num) (Real.cosh_pos _)

private lemma spinAt_bounds {Lx Ly : ℕ} (S : SpinConfig Lx Ly) (e : TorusEdge Lx Ly) :
    -1 ≤ spinAt S e ∧ spinAt S e ≤ 1 := by
  rw [spinAt_def]
  cases S (edgeEquiv Lx Ly e) <;> simp

private lemma vertexRealPiGammaReal_le_allUp {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    vertexRealPiGammaReal v S ≤ vertexRealPiGammaReal v (fun _ ↦ false) := by
  unfold vertexRealPiGammaReal
  have hall : ∀ e : TorusEdge Lx Ly,
      spinAt (fun _ : Fin (numQubits Lx Ly) ↦ false) e = 1 := fun e ↦ by
    simp [spinAt_def, bitSpin_false]
  rw [hall, hall, hall, hall]
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (by norm_num)
  have hs1 := spinAt_bounds S (vertexEdge1 v)
  have hs2 := spinAt_bounds S (vertexEdge2 v)
  have hs3 := spinAt_bounds S (vertexEdge3 v)
  have hs4 := spinAt_bounds S (vertexEdge4 v)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (by nlinarith : 0 < Real.pi * (1 + 1 + 1 + 1 + 1)), abs_le]
  constructor <;> nlinarith

private lemma vertexRealPiGammaReal_lt_allUp_of_sum_le_two {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly)
    (hsum : spinAt S (vertexEdge1 v) + spinAt S (vertexEdge2 v) +
      spinAt S (vertexEdge3 v) + spinAt S (vertexEdge4 v) ≤ 2) :
    vertexRealPiGammaReal v S < vertexRealPiGammaReal v (fun _ ↦ false) := by
  unfold vertexRealPiGammaReal
  have hall : ∀ e : TorusEdge Lx Ly,
      spinAt (fun _ : Fin (numQubits Lx Ly) ↦ false) e = 1 := fun e ↦ by
    simp [spinAt_def, bitSpin_false]
  rw [hall, hall, hall, hall]
  refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.mpr ?_) (by norm_num)
  have hs1 := spinAt_bounds S (vertexEdge1 v)
  have hs2 := spinAt_bounds S (vertexEdge2 v)
  have hs3 := spinAt_bounds S (vertexEdge3 v)
  have hs4 := spinAt_bounds S (vertexEdge4 v)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (by nlinarith : 0 < Real.pi * (1 + 1 + 1 + 1 + 1)), abs_lt]
  constructor <;> nlinarith

private lemma norm_gammaFace_fluxFree {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) (hflux : faceFlux f S = 1) :
    ‖gammaFace vertexRealPiBiasParams Lx Ly f S‖ = 2 := by
  rw [gammaFace_def]
  simp only [vertexRealPiBiasParams_bf, vertexRealPiBiasParams_wf, zero_add, spinAtC_def,
    spinAt_def, norm_mul, Complex.norm_ofNat]
  suffices h1 :
      ‖Complex.cosh
          ((Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) : ℂ) +
            (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) : ℂ) +
            (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) : ℂ) +
            (Real.pi / 4 : ℂ) * Complex.I *
              (bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f))) : ℂ))‖ = 1 by
    rw [h1, mul_one]
  have harg :
      (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) : ℂ) +
        (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) : ℂ) +
        (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) : ℂ) +
        (Real.pi / 4 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f))) : ℂ) =
      (((Real.pi / 4) * (bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) +
        bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) +
        bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) +
        bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f)))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.cosh_mul_I]
  rw [faceFlux_def, spinAt_def, spinAt_def, spinAt_def, spinAt_def] at hflux
  cases h1 : S (edgeEquiv Lx Ly (faceEdge1 f)) <;>
    cases h2 : S (edgeEquiv Lx Ly (faceEdge2 f)) <;>
    cases h3 : S (edgeEquiv Lx Ly (faceEdge3 f)) <;>
    cases h4 : S (edgeEquiv Lx Ly (faceEdge4 f)) <;>
    simp only [h1, h2, h3, h4, bitSpin_false, bitSpin_true] at hflux ⊢ <;>
    try linarith
  all_goals
    ring_nf
    simp

/-- **Erratum 1(c) Counterexample (Section 5, line 259)**: taking $b_v = \pi \equiv 0 \pmod{\pi}$
and $w_{v,j} = \pi \equiv 0 \pmod{\pi}$ breaks vertex stabilizer invariance
$A_{(0,0)} |\Psi\rangle = |\Psi\rangle$ on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$):
flipping the four edges around $v_0 = (0, 0)$ on the all-up configuration $S_0$ strictly decreases
the wave-function amplitude norm $|\Psi(h_{(0,0)}(S_0))| < |\Psi(S_0)|$. -/
theorem erratum_vertex_real_pi_bias_counterexample (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let S0 : SpinConfig Lx Ly := fun _ ↦ false
    ‖frrbmWave vertexRealPiBiasParams Lx Ly (vertexFlip ((0 : Fin Lx), (0 : Fin Ly)) S0)‖ <
        ‖frrbmWave vertexRealPiBiasParams Lx Ly S0‖ ∧
      ¬ IsToricGroundState Lx Ly (frrbmState vertexRealPiBiasParams Lx Ly) := by
  dsimp only
  let S0 : SpinConfig Lx Ly := fun _ ↦ false
  let S0' : SpinConfig Lx Ly := vertexFlip ((0 : Fin Lx), (0 : Fin Ly)) S0
  have hflux0 : ∀ f : Fin Lx × Fin Ly, faceFlux f S0 = 1 := fun f ↦ by
    simp [faceFlux_def, spinAt_def, S0, bitSpin_false]
  have hflux0' : ∀ f : Fin Lx × Fin Ly, faceFlux f S0' = 1 := fun f ↦ by
    simpa [S0'] using
      (faceFlux_vertexFlip hLx hLy ((0 : Fin Lx), (0 : Fin Ly)) f S0).trans (hflux0 f)
  have hwave_norm : ∀ S : SpinConfig Lx Ly, (∀ f, faceFlux f S = 1) →
      ‖frrbmWave vertexRealPiBiasParams Lx Ly S‖ =
        (∏ v : Fin Lx × Fin Ly, vertexRealPiGammaReal v S) * (2 : ℝ) ^ (Lx * Ly) := by
    intro S hfl
    rw [frrbmWave_def, norm_mul, norm_mul, norm_prod, norm_prod]
    have ha_zero : vertexRealPiBiasParams.a = 0 := rfl
    have ha : ‖Complex.exp (vertexRealPiBiasParams.a *
        ∑ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ))‖ = 1 := by
      rw [ha_zero, zero_mul, Complex.exp_zero, norm_one]
    rw [Finset.prod_congr rfl (fun f _ ↦ norm_gammaFace_fluxFree f S (hfl f)),
      ha, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [gammaVertex_vertexRealPiBiasParams, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (vertexRealPiGammaReal_pos v S)]
  have hcard : 0 < (vertexEdges ((0 : Fin Lx), (0 : Fin Ly))).card := by
    rw [vertexEdges_card hLx hLy]; norm_num
  rcases Finset.card_pos.mp hcard with ⟨e, he⟩
  have he_flip : S0' (edgeEquiv Lx Ly e) = true := by
    simp [S0', vertexFlip_def, flipEdges_apply, he, S0]
  have hex_strict : ∃ v₀ : Fin Lx × Fin Ly,
      vertexRealPiGammaReal v₀ S0' < vertexRealPiGammaReal v₀ S0 := by
    rcases e with ⟨x, y⟩ | ⟨x, y⟩
    · refine ⟨(x, y), vertexRealPiGammaReal_lt_allUp_of_sum_le_two (x, y) S0' ?_⟩
      have hs1 : spinAt S0' (vertexEdge1 (x, y)) = -1 := by
        simp [spinAt_def, vertexEdge1_def, horizEdge_def, he_flip, bitSpin_true]
      have hs2 := spinAt_bounds S0' (vertexEdge2 (x, y))
      have hs3 := spinAt_bounds S0' (vertexEdge3 (x, y))
      have hs4 := spinAt_bounds S0' (vertexEdge4 (x, y))
      linarith
    · refine ⟨(x, y), vertexRealPiGammaReal_lt_allUp_of_sum_le_two (x, y) S0' ?_⟩
      have hs4 : spinAt S0' (vertexEdge4 (x, y)) = -1 := by
        simp [spinAt_def, vertexEdge4_def, vertEdge_def, he_flip, bitSpin_true]
      have hs1 := spinAt_bounds S0' (vertexEdge1 (x, y))
      have hs2 := spinAt_bounds S0' (vertexEdge2 (x, y))
      have hs3 := spinAt_bounds S0' (vertexEdge3 (x, y))
      linarith
  rcases hex_strict with ⟨v₀, hv₀⟩
  have hprod_lt :
      ∏ v : Fin Lx × Fin Ly, vertexRealPiGammaReal v S0' <
        ∏ v : Fin Lx × Fin Ly, vertexRealPiGammaReal v S0 := by
    have hsplit : ∀ (T : Finset (Fin Lx × Fin Ly)), v₀ ∈ T →
        ∏ v ∈ T, vertexRealPiGammaReal v S0' < ∏ v ∈ T, vertexRealPiGammaReal v S0 := by
      intro T hvT
      rw [← Finset.mul_prod_erase T _ hvT, ← Finset.mul_prod_erase T _ hvT]
      have hrest :
          ∏ v ∈ T.erase v₀, vertexRealPiGammaReal v S0' ≤
            ∏ v ∈ T.erase v₀, vertexRealPiGammaReal v S0 := by
        induction (T.erase v₀) using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_pos : 0 < vertexRealPiGammaReal a S0' := vertexRealPiGammaReal_pos a S0'
          have ha_le := vertexRealPiGammaReal_le_allUp a S0'
          have hU_pos : 0 ≤ ∏ v ∈ U, vertexRealPiGammaReal v S0' :=
            le_of_lt (Finset.prod_pos (fun v _ ↦ vertexRealPiGammaReal_pos v S0'))
          nlinarith
      have hrest_pos : 0 < ∏ v ∈ T.erase v₀, vertexRealPiGammaReal v S0' :=
        Finset.prod_pos (fun v _ ↦ vertexRealPiGammaReal_pos v S0')
      have htop_pos : 0 < vertexRealPiGammaReal v₀ S0 := vertexRealPiGammaReal_pos v₀ S0
      nlinarith
    exact hsplit Finset.univ (Finset.mem_univ v₀)
  have hnorm_lt : ‖frrbmWave vertexRealPiBiasParams Lx Ly S0'‖ <
      ‖frrbmWave vertexRealPiBiasParams Lx Ly S0‖ := by
    rw [hwave_norm S0' hflux0', hwave_norm S0 hflux0]
    exact mul_lt_mul_of_pos_right hprod_lt (pow_pos (by norm_num) _)
  refine ⟨hnorm_lt, ?_⟩
  intro hgs
  rcases (isToricGroundState_iff Lx Ly).mp hgs with ⟨hvAll, _⟩
  have hvFlip := (vertexOp_frrbmState_eq_self_iff vertexRealPiBiasParams Lx Ly).mp hvAll
    (0, 0) S0
  rw [hvFlip] at hnorm_lt
  exact lt_irrefl _ hnorm_lt

/-- **Erratum 1 Sharp Repair (Imaginary Period $\pmod{\pi i}$)**: when $b_f = n_b \pi i \equiv 0
\pmod{\pi i}$ ($n_b \in \mathbb{Z}$), `IsFaceStabilizerParams bf wf` holds if and only if each
$w_{f,j}$ lies in $\{\frac{\pi}{4} i, \frac{3\pi}{4} i\} \pmod{\pi i}$ with an even number of
weights in each residue class. -/
theorem erratum_face_mod_pi_I_repair (nb : ℤ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams ((nb : ℂ) * Real.pi * Complex.I) wf ↔
      ∃ (c0 c1 c2 c3 : Bool) (n0 n1 n2 n3 : ℤ),
        wf 0 = ((if c0 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n0 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 1 = ((if c1 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n1 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 2 = ((if c2 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n2 : ℂ) * Real.pi) *
          Complex.I ∧
        wf 3 = ((if c3 then (3 : ℂ) else 1) * (Real.pi / 4 : ℂ) + (n3 : ℂ) * Real.pi) *
          Complex.I ∧
        Even (boolZeroOne c0 + boolZeroOne c1 + boolZeroOne c2 + boolZeroOne c3) := by
  have hshift : IsFaceStabilizerParams ((nb : ℂ) * Real.pi * Complex.I) wf ↔
      IsFaceStabilizerParams 0 wf := by
    rw [isFaceStabilizerParams_iff, isFaceStabilizerParams_zero_iff]
    constructor
    · rintro ⟨kb, m0, m1, m2, m3, hbf, h0, h1, h2, h3, heven⟩
      have hh : (Real.pi / 2 : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num))
          Complex.I_ne_zero
      have hkb : (kb : ℂ) = ((2 * nb : ℤ) : ℂ) := by
        apply mul_right_cancel₀ hh
        calc
          (kb : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)
            = (kb : ℂ) * (Real.pi / 2 : ℂ) * Complex.I := by ring
          _ = (nb : ℂ) * Real.pi * Complex.I := hbf.symm
          _ = ((2 * nb : ℤ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
      have hkb' : kb = 2 * nb := Int.cast_injective hkb
      subst hkb'
      refine ⟨m0, m1, m2, m3, h0, h1, h2, h3, ?_⟩
      rw [Int.even_iff] at heven ⊢
      omega
    · rintro ⟨m0, m1, m2, m3, h0, h1, h2, h3, heven⟩
      refine ⟨2 * nb, m0, m1, m2, m3, ?_, h0, h1, h2, h3, ?_⟩
      · push_cast; ring
      · rw [Int.even_iff] at heven ⊢; omega
  exact hshift.trans (isFaceStabilizerParams_zero_iff_mod_pi_I wf)

/-- **Erratum 1 Sharp Repair (Rescaled Cosine Convention)**: dividing $(b_f, w_{f,j})$ by $i$
converts `IsFaceStabilizerParams` into `IsFaceStabilizerCosParams`, where the modular period is
$\pi$ ($b = k_b \frac{\pi}{2}$ and $w_j = (2 m_j + 1) \frac{\pi}{4}$ with
$k_b + m_0 + m_1 + m_2 + m_3$ even). -/
theorem erratum_face_rescaled_cosine_repair (bf : ℂ) (wf : Fin 4 → ℂ) :
    IsFaceStabilizerParams bf wf ↔
      ∃ (kb m0 m1 m2 m3 : ℤ),
        bf / Complex.I = (kb : ℂ) * (Real.pi / 2 : ℂ) ∧
        wf 0 / Complex.I = ((2 * m0 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        wf 1 / Complex.I = ((2 * m1 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        wf 2 / Complex.I = ((2 * m2 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        wf 3 / Complex.I = ((2 * m3 + 1 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) ∧
        Even (kb + m0 + m1 + m2 + m3) :=
  (isFaceStabilizerParams_iff_cos bf wf).trans
    (isFaceStabilizerCosParams_iff (bf / Complex.I) (fun j ↦ wf j / Complex.I))

/-- **Erratum 1 Sharp Repair (Toric Face Stabilizer Invariance)**: whenever $(b_f, w_{f,j})$
satisfies `IsFaceStabilizerParams`, the FRRBM state on any $L_x \times L_y$ torus satisfies
$B_f |\Psi\rangle = |\Psi\rangle$ for every face $f$. -/
theorem erratum_face_stabilizer_of_isFaceStabilizerParams (W : FRRBMParams)
    (hface : IsFaceStabilizerParams W.bf W.wf) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    ∀ f : Fin Lx × Fin Ly, faceOp f (frrbmState W Lx Ly) = frrbmState W Lx Ly := by
  rw [faceOp_frrbmState_eq_self_iff]
  intro S hwave f
  by_contra hflux
  apply hwave
  rw [frrbmWave_def, mul_eq_zero]
  right
  refine Finset.prod_eq_zero (Finset.mem_univ f) ?_
  rw [gammaFace_def, mul_eq_zero]
  right
  have hodd :
      bitSpin (S (edgeEquiv Lx Ly (faceEdge1 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge2 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge3 f))) *
        bitSpin (S (edgeEquiv Lx Ly (faceEdge4 f))) = -1 := by
    rw [faceFlux_def, spinAt_def, spinAt_def, spinAt_def, spinAt_def] at hflux
    cases h1 : S (edgeEquiv Lx Ly (faceEdge1 f)) <;>
      cases h2 : S (edgeEquiv Lx Ly (faceEdge2 f)) <;>
      cases h3 : S (edgeEquiv Lx Ly (faceEdge3 f)) <;>
      cases h4 : S (edgeEquiv Lx Ly (faceEdge4 f)) <;>
      simp only [h1, h2, h3, h4, bitSpin_false, bitSpin_true] at hflux ⊢
    all_goals norm_num at hflux
    all_goals norm_num
  simpa [spinAtC_def, spinAt_def] using
    ((isFaceStabilizerParams_def _ _).mp hface (S (edgeEquiv Lx Ly (faceEdge1 f)))
      (S (edgeEquiv Lx Ly (faceEdge2 f))) (S (edgeEquiv Lx Ly (faceEdge3 f)))
      (S (edgeEquiv Lx Ly (faceEdge4 f)))).mpr hodd

private lemma cos_add_int_mul_pi_err (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + ((n : ℤ) : ℂ) * Real.pi) + Real.pi
      by push_cast; ring, Complex.cos_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]
    ring
  | pred n ih =>
    have h := Complex.cos_add_pi (z + ((-n : ℤ) : ℂ) * Real.pi - Real.pi)
    simp only [sub_add_cancel] at h
    rw [show z + ((-n - 1 : ℤ) : ℂ) * Real.pi = (z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi by
      push_cast; ring,
      show Complex.cos ((z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi) =
        -Complex.cos (z + ((-n : ℤ) : ℂ) * Real.pi) by rw [h, neg_neg], ih,
      zpow_sub₀ (by norm_num), zpow_one]
    norm_num
    ring

private lemma frrbmParams_eq {p q : FRRBMParams}
    (ha : p.a = q.a) (hbv : p.bv = q.bv) (hwv : ∀ j, p.wv j = q.wv j)
    (hbf : p.bf = q.bf) (hwf : ∀ j, p.wf j = q.wf j) : p = q := by
  cases p
  cases q
  simp only [FRRBMParams.mk.injEq]
  exact ⟨ha, hbv, funext hwv, hbf, funext hwf⟩

/-- **Erratum 1 Sharp Repair (Vertex Weights Imaginary Period $\pmod{\pi i}$)**:
shifting `(b_v, w_{v,j})` by arbitrary integer multiples of $\pi i$ (`nb * π * i` and
`mj j * π * i`, corresponding to real shifts by $\pi$ in the rescaled cosine convention) preserves
both `VertexCriteriaSystem` and exact 2D toric code ground-state invariance `IsToricGroundState` on
every $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem erratum_vertex_mod_pi_I_repair (nb : ℤ) (mj : Fin 4 → ℤ) {w : Fin 4 → ℂ}
    (hCrit : VertexCriteriaSystem w) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    let w' : Fin 4 → ℂ := fun j ↦ w j + (mj j : ℂ) * Real.pi
    let W : FRRBMParams :=
      { a := 0
        bv := (nb : ℂ) * Real.pi * Complex.I
        wv := fun j ↦ Complex.I * w j + (mj j : ℂ) * Real.pi * Complex.I
        bf := 0
        wf := fun _ ↦ (Real.pi / 4 : ℂ) * Complex.I }
    VertexCriteriaSystem w' ∧
      IsToricGroundState Lx Ly (frrbmState W Lx Ly) := by
  intro w' W
  have hW : W = rescaledVertexParams ((nb : ℂ) * Real.pi) w' := by
    refine frrbmParams_eq ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
    · simp [W]
    · simp [W]; ring
    · simp [W, w']; ring
    · simp [W]
    · simp [W]
  rw [hW]
  rcases (vertexCriteriaSystem_iff w).mp hCrit with
    ⟨n, hwn, hev⟩ | ⟨σ, m0, m1, m2, h0, h1, h2, hA⟩
  · let n' : Fin 4 → ℤ := fun j ↦ n j + 2 * mj j
    have hwn' : ∀ j : Fin 4, w' j = (n' j : ℂ) * (Real.pi / 2) := fun j ↦ by
      dsimp only [w', n']
      rw [hwn j]
      push_cast
      ring
    have hev' : Even (n' 0 + n' 1 + n' 2 + n' 3) := by
      dsimp only [n']
      rw [Int.even_iff] at hev ⊢
      omega
    exact ⟨vertexCriteriaSystem_of_even_halfPi n' hwn' hev',
      rescaledVertexParams_isToricGroundState_of_all_halfPi ((nb : ℂ) * Real.pi) n' hwn'
        Lx Ly hLx hLy⟩
  · have hw0' : w' (σ 0) = ((m0 + 2 * mj (σ 0) : ℤ) : ℂ) * (Real.pi / 2) := by
      dsimp only [w']; rw [h0]; push_cast; ring
    have hw1' : w' (σ 1) = ((m1 + 2 * mj (σ 1) : ℤ) : ℂ) * (Real.pi / 2) := by
      dsimp only [w']; rw [h1]; push_cast; ring
    have hw2' : w' (σ 2) = ((m2 + 2 * mj (σ 2) : ℤ) : ℂ) * (Real.pi / 2) := by
      dsimp only [w']; rw [h2]; push_cast; ring
    have hA' : vertexPhaseA w' ≠ 0 := by
      rw [vertexPhaseA_def]
      have harg : w' 0 + w' 1 + w' 2 + w' 3 =
          (w 0 + w 1 + w 2 + w 3) + ((mj 0 + mj 1 + mj 2 + mj 3 : ℤ) : ℂ) * Real.pi := by
        dsimp only [w']
        push_cast
        ring
      rw [harg, cos_add_int_mul_pi_err, ← vertexPhaseA_def]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hA
    exact ⟨vertexCriteriaSystem_of_three_halfPi_perm σ
        (m0 + 2 * mj (σ 0)) (m1 + 2 * mj (σ 1)) (m2 + 2 * mj (σ 2)) hw0' hw1' hw2' hA',
      rescaledVertexParams_isToricGroundState_of_three_halfPi_bias (2 * nb)
        (by push_cast; ring) σ (m0 + 2 * mj (σ 0)) (m1 + 2 * mj (σ 1)) (m2 + 2 * mj (σ 2))
        hw0' hw1' hw2' Lx Ly hLx hLy⟩

/-! ## Erratum 2: Unmultiplied Hidden Bias $b$ in Section 8, Equation (25) -/

/-- Literal left-hand side of Equation (25) in Section 8 of `arXiv:2407.01451v3`, where the
hidden bias $b$ is added outside the factor of the hidden qudit variable $u \in \{0, \dots, N-1\}$:
$\sum_{u=0}^{N-1} \exp(b + u \frac{2\pi i}{N} v_{\mathrm{sum}})$. -/
noncomputable def znLiteralEq25Lhs (N : ℕ) (b : ℂ) (vSum : ℂ) : ℂ :=
  ∑ u : Fin N, Complex.exp (b + (u : ℂ) * ((2 * Real.pi * Complex.I / N) * vSum))

/-- Definitional expansion of `znLiteralEq25Lhs`. -/
lemma znLiteralEq25Lhs_def (N : ℕ) (b : ℂ) (vSum : ℂ) :
    znLiteralEq25Lhs N b vSum =
      ∑ u : Fin N, Complex.exp (b + (u : ℂ) * ((2 * Real.pi * Complex.I / N) * vSum)) := by
  unfold znLiteralEq25Lhs
  rfl

/-- Factoring $e^b$ out of `znLiteralEq25Lhs`: the unmultiplied bias $b$ contributes only a global
prefactor $e^b$ rather than entering the modulo-$N$ Kronecker delta condition. -/
theorem znLiteralEq25Lhs_eq_exp_mul (N : ℕ) (b : ℂ) (vSum : ℂ) :
    znLiteralEq25Lhs N b vSum =
      Complex.exp b *
        ∑ u : Fin N, Complex.exp ((u : ℂ) * ((2 * Real.pi * Complex.I / N) * vSum)) := by
  rw [znLiteralEq25Lhs_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Complex.exp_add]

/-- **Erratum 2(a) Counterexample (Section 8, Equation (25))**: for $N = 2$, $b = 2$, and
$v_{\mathrm{sum}} = 0$ (so $b + v_{\mathrm{sum}} = 2 \equiv 0 \pmod{2}$), the literal left-hand
side of Equation (25) evaluates to $2 e^2 \neq 2$. -/
theorem erratum_zn_eq25_nonzero_bias_counterexample :
    znLiteralEq25Lhs 2 2 0 = 2 * Complex.exp 2 ∧ znLiteralEq25Lhs 2 2 0 ≠ 2 := by
  have heval : znLiteralEq25Lhs 2 2 0 = 2 * Complex.exp 2 := by
    rw [znLiteralEq25Lhs_def, Fin.sum_univ_two]
    simp
    ring
  refine ⟨heval, ?_⟩
  rw [heval]
  intro h2
  have hexp1 : Complex.exp (2 : ℂ) = 1 := by
    have hmul : (2 : ℂ) * Complex.exp 2 = (2 : ℂ) * 1 := by simpa using h2
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hmul
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨k, hk⟩
  have hk' : (2 : ℂ).im = (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I).im := by
    rw [hk]
    congr 1
    push_cast
    ring
  simp only [Complex.im_ofNat, Complex.mul_I_im, Complex.ofReal_re, zero_eq_mul] at hk'
  rcases hk' with hk0 | hpi0
  · have hkc : (k : ℂ) = 0 := by
      exact_mod_cast (by linarith : (k : ℝ) = 0)
    rw [hkc] at hk
    simp at hk
  · exact Real.pi_ne_zero hpi0

/-- **Erratum 2(b) Counterexample (Section 8, Equation (25))**: for $N = 2$, $b = 1$, and
$v_{\mathrm{sum}} = 1$ (so $b + v_{\mathrm{sum}} = 2 \equiv 0 \pmod{2}$), the literal left-hand
side of Equation (25) evaluates to $0 \neq 2$. -/
theorem erratum_zn_eq25_odd_bias_counterexample :
    znLiteralEq25Lhs 2 1 1 = 0 ∧ znLiteralEq25Lhs 2 1 1 ≠ 2 := by
  have heval : znLiteralEq25Lhs 2 1 1 = 0 := by
    rw [znLiteralEq25Lhs_def, Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_mul, add_zero,
      Nat.one_mod, Nat.cast_one, one_mul, Nat.cast_ofNat]
    have hpi : (2 : ℂ) * Real.pi * Complex.I / 2 = (Real.pi : ℂ) * Complex.I := by ring
    rw [hpi, mul_one, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  refine ⟨heval, ?_⟩
  rw [heval]
  norm_num

/-- **Erratum 2 Sharp Repair (Section 8, Equation (25))**: multiplying the bias $b$ by the hidden
qudit variable $u \in \{0, \dots, N-1\}$ with weight $w_0 = \frac{2\pi i}{N}$ (and oriented visible
couplings $w_i = \frac{2\pi i}{N} a_i$) yields $N$ when $b + \sum_i a_i v_i \equiv 0 \pmod{N}$
and $0$ otherwise. -/
theorem erratum_zn_eq25_repair {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (b : ℤ) (a v : ι → ℤ) :
    (∑ u : Fin N,
        Complex.exp
          ((u : ℂ) * (2 * Real.pi * Complex.I / N) *
            ((b : ℂ) + ∑ i : ι, (a i : ℂ) * (v i : ℂ)))) =
      if (((b + ∑ i : ι, a i * v i : ℤ) : ZMod N) = 0) then (N : ℂ) else 0 := by
  set m : ℤ := b + ∑ i : ι, a i * v i
  set x : ZMod N := (m : ZMod N)
  have hmod : (((m - (x.val : ℤ)) : ℤ) : ZMod N) = 0 := by
    simp [x]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hm_eq : (m : ℂ) = (x.val : ℂ) + (N : ℂ) * (q : ℂ) := by
    have hq' : m = (x.val : ℤ) + (N : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_eq :
      (∑ u : Fin N,
        Complex.exp
          ((u : ℂ) * (2 * Real.pi * Complex.I / N) *
            ((b : ℂ) + ∑ i : ι, (a i : ℂ) * (v i : ℂ)))) =
      znHiddenQuditSum N x := by
    rw [znHiddenQuditSum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcast : ((b : ℂ) + ∑ i : ι, (a i : ℂ) * (v i : ℂ)) = (m : ℂ) := by
      dsimp only [m]
      push_cast
      rfl
    rw [hcast, hm_eq]
    have harg :
        (u : ℂ) * (2 * Real.pi * Complex.I / N) * ((x.val : ℂ) + (N : ℂ) * (q : ℂ)) =
          2 * Real.pi * Complex.I * (u : ℂ) * (x.val : ℂ) / N +
            (((u : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN]
    rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [hsum_eq, znHiddenQuditSum_eq]

/-- Corollary of `erratum_zn_eq25_repair` directly for `ZMod N` variables $(b, a_i, v_i)$. -/
theorem erratum_zn_eq25_repair_zmod {ι : Type*} [Fintype ι] (N : ℕ) [NeZero N]
    (b : ZMod N) (a v : ι → ZMod N) :
    (∑ u : Fin N,
        Complex.exp
          ((u : ℂ) * (2 * Real.pi * Complex.I / N) *
            ((b.val : ℂ) + ∑ i : ι, ((a i).val : ℂ) * ((v i).val : ℂ)))) =
      if (b + ∑ i : ι, a i * v i = 0) then (N : ℂ) else 0 := by
  have h := erratum_zn_eq25_repair N (b.val : ℤ) (fun i ↦ ((a i).val : ℤ)) (fun i ↦ ((v i).val : ℤ))
  have hcast :
      (((b.val : ℤ) + ∑ i : ι, ((a i).val : ℤ) * ((v i).val : ℤ) : ℤ) : ZMod N) =
        b + ∑ i : ι, a i * v i := by
    push_cast
    simp
  simpa [hcast] using h

/-! ## Erratum 3: $\mathbb{Z}_N$ Self-Inverses and Unsigned Face Flux in Section 8 -/

/-- Literal unsigned face flux sum $\sum_{i=1}^4 v_i \in \mathbb{Z}_N$ from Section 8,
Equation (24) (`main.tex:439-441`). -/
def znUnsignedFluxSum {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Fin Lx × Fin Ly) (v : ZnConfig Lx Ly N) : ZMod N :=
  v (edgeEquiv Lx Ly (faceEdge1 f)) + v (edgeEquiv Lx Ly (faceEdge2 f)) +
    v (edgeEquiv Lx Ly (faceEdge3 f)) + v (edgeEquiv Lx Ly (faceEdge4 f))

/-- **Erratum 3(a) Counterexample (Section 8, line 439)**: in $\mathbb{Z}_N$ for every $N \ge 3$
(in particular $N = 3$), elements are **not** self-inverse: $1 \neq -1$ in $\mathbb{Z}_3$. -/
theorem erratum_zn_self_inverse_counterexample :
    (1 : ZMod 3) ≠ -(1 : ZMod 3) ∧
      ∀ N : ℕ, 3 ≤ N → ¬ ∀ x : ZMod N, x = -x := by
  refine ⟨by decide, fun N hN hall ↦ ?_⟩
  have h1 := hall (1 : ZMod N)
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    have hadd : (1 : ZMod N) + 1 = 0 := eq_neg_iff_add_eq_zero.mp h1
    rw [show ((2 : ℕ) : ZMod N) = 1 + 1 by norm_num]
    exact hadd
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hle : N ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

/-- **Erratum 3(b) Counterexample (Section 8, Equation (24))**: on a $2 \times 2$ torus with
$G = \mathbb{Z}_3$, the uniform configuration $v \equiv 1$ violates global flux neutrality under
the unsigned sum $\sum_i v_i$, giving $\sum_f \Phi_f^{\mathrm{unsign}}(v) = 1 \neq 0$, whereas
the oriented sum `znFaceFluxSum` sums to $0$. -/
theorem erratum_zn_unsigned_flux_nonneutral_counterexample :
    let v : ZnConfig 2 2 3 := fun _ ↦ 1
    znUnsignedFluxSum ((0 : Fin 2), (0 : Fin 2)) v = 1 ∧
      (∑ f : Fin 2 × Fin 2, znUnsignedFluxSum f v) = 1 ∧
      (∑ f : Fin 2 × Fin 2, znUnsignedFluxSum f v) ≠ 0 ∧
      (∑ f : Fin 2 × Fin 2, znFaceFluxSum f v) = 0 := by
  intro v
  have hf : znUnsignedFluxSum ((0 : Fin 2), (0 : Fin 2)) v = 1 := by
    dsimp [znUnsignedFluxSum, v]; decide
  have hsum : (∑ f : Fin 2 × Fin 2, znUnsignedFluxSum f v) = 1 := by
    have hall : ∀ f : Fin 2 × Fin 2, znUnsignedFluxSum f v = 1 := fun f ↦ by
      dsimp [znUnsignedFluxSum, v]; decide
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    decide
  exact ⟨hf, hsum, by rw [hsum]; decide, sum_znFaceFluxSum_eq_zero v⟩

/-- **Erratum 3(c) Counterexample (Section 8, Equation (24))**: on a $3 \times 3$ torus with
$G = \mathbb{Z}_3$, the unsigned face sum $\sum_i v_i$ is **not** invariant under vertex gauge
transformations $A_{(0,0)}^1$, mapping the zero configuration to unsigned flux $1 \neq 0$ at
face $(0,0)$. -/
theorem erratum_zn_unsigned_flux_gauge_counterexample :
    let v0 : ZnConfig 3 3 3 := 0
    let v1 : ZnConfig 3 3 3 := znVertexGauge ((0 : Fin 3), (0 : Fin 3)) (1 : ZMod 3) v0
    znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v1 = 1 ∧
      znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v0 = 0 ∧
      znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v1 ≠
        znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v0 := by
  intro v0 v1
  have h1 : znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v1 = 1 := by
    dsimp [v1, v0, znUnsignedFluxSum]
    simp only [znVertexGauge_apply, Equiv.symm_apply_apply, faceEdge1_def, faceEdge2_def,
      faceEdge3_def, faceEdge4_def, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def,
      vertexEdge4_def, horizEdge_def, vertEdge_def, Pi.zero_apply]
    decide
  have h0 : znUnsignedFluxSum ((0 : Fin 3), (0 : Fin 3)) v0 = 0 := by
    dsimp [v0, znUnsignedFluxSum]; decide
  exact ⟨h1, h0, by rw [h1, h0]; decide⟩

/-- **Erratum 3 Sharp Repair (Oriented $\mathbb{Z}_N$ Face Flux, Section 8)**: using the oriented
flux sum `znFaceFluxSum f v = v_S + v_E - v_N - v_W`, global torus flux neutrality
$\sum_f \Phi_f(v) = 0$, gauge invariance under all $A_u^g$, and operator commutativity
$B_f A_u^g = A_u^g B_f$ hold for all $N \ge 1$ and all $L_x, L_y \ge 1$. -/
theorem erratum_zn_oriented_flux_repair (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]
    (u f : Fin Lx × Fin Ly) (g : ZMod N) (w : ZnConfig Lx Ly N) :
    (∑ f' : Fin Lx × Fin Ly, znFaceFluxSum f' w) = 0 ∧
      znFaceFluxSum f (znVertexGauge u g w) = znFaceFluxSum f w ∧
      znFaceProjector Lx Ly N f ∘ₗ znVertexOp Lx Ly N u g =
        znVertexOp Lx Ly N u g ∘ₗ znFaceProjector Lx Ly N f := by
  refine ⟨sum_znFaceFluxSum_eq_zero w, znFaceFluxSum_znVertexGauge u f g w, ?_⟩
  ext ψ v
  simp only [LinearMap.coe_comp, Function.comp_apply, znFaceProjector_apply, znVertexOp_apply,
    znFaceFluxSum_znVertexGauge]

/-! ## Erratum 4: $A_+$ vs. $A_-$ Ambiguity in Appendix B, Equation (49) -/

/-- **Erratum 4 Counterexample (Appendix B, lines 661–665 and Equation (49))**:
On the genuine non-zero $b = \frac{\pi}{2}$ FRRBM ground state `halfPiBiasParams`
(`rescaledVertexParams (Real.pi / 2) halfPiBiasWeights`), we have $A_+ = 1 \neq -1 = A_-$.
Conflating $A_+$ and $A_-$ into a single symbol $A$:
- breaks Selected Configuration 1's four-factor equation ($P_4 = -1 \neq 1 = A_+^4$),
- breaks Selected Configuration 2's $A^3$ relation ($A_+ P_{21} = A_-^3 = -1 \neq 1 = A_+^3$),
while Equation (49)'s 12th-power identity happens to hold for both ($A_-^{12} = 1 = A_+^{12}$). -/
theorem erratum_extra_config_Ap_counterexample :
    let b : ℂ := Real.pi / 2
    let w : Fin 4 → ℂ := halfPiBiasWeights
    IsToricGroundState 4 4 (frrbmState halfPiBiasParams 4 4) ∧
      vertexPhaseAPos b w = 1 ∧
      vertexPhaseANeg b w = -1 ∧
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
        Complex.cos (b - w 0 - w 1 + w 2 - w 3) * Complex.cos (b - w 0 - w 1 - w 2 + w 3) =
          -1 ∧
      (-1 : ℂ) ≠ (vertexPhaseAPos b w) ^ 4 ∧
      vertexPhaseAPos b w *
        (Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 + w 1 - w 2 - w 3)) =
          (vertexPhaseANeg b w) ^ 3 ∧
      (vertexPhaseANeg b w) ^ 3 ≠ (vertexPhaseAPos b w) ^ 3 ∧
      (Complex.cos (b - w 0 - w 1 + w 2 + w 3) * Complex.cos (b + w 0 - w 1 - w 2 + w 3) *
        Complex.cos (b + w 0 + w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 + w 2 - w 3) *
        Complex.cos (b + w 0 - w 1 - w 2 - w 3) ^ 2 *
        Complex.cos (b - w 0 + w 1 - w 2 - w 3) ^ 2 *
        Complex.cos (b - w 0 - w 1 + w 2 - w 3) ^ 2 *
        Complex.cos (b - w 0 - w 1 - w 2 + w 3) ^ 2 = (vertexPhaseANeg b w) ^ 12) ∧
      (vertexPhaseANeg b w) ^ 12 = (vertexPhaseAPos b w) ^ 12 := by
  intro b w
  have hp : halfPiBiasParams = rescaledVertexParams b w := by
    refine frrbmParams_eq ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
    · simp
    · simp [b]
    · fin_cases j <;> simp [w]
    · simp
    · simp
  have hgs33 : IsToricGroundState 3 3 (frrbmState (rescaledVertexParams b w) 3 3) := by
    rw [← hp]
    exact halfPiBias_isToricGroundState 3 3 (by norm_num) (by norm_num)
  have hgs44 : IsToricGroundState 4 4 (frrbmState (rescaledVertexParams b w) 4 4) := by
    rw [← hp]
    exact halfPiBias_isToricGroundState 4 4 (by norm_num) (by norm_num)
  obtain ⟨hAp, hAm⟩ := halfPiBias_phases
  have hAm_ne : vertexPhaseANeg b w ≠ 0 := by rw [hAm]; norm_num
  have h1 := selectedConfig1_of_isToricGroundState (by norm_num : 3 ≤ 4) (by norm_num : 3 ≤ 4)
    hgs44 hAm_ne
  have hP4 :
      Complex.cos (b + w 0 - w 1 - w 2 - w 3) * Complex.cos (b - w 0 + w 1 - w 2 - w 3) *
        Complex.cos (b - w 0 - w 1 + w 2 - w 3) * Complex.cos (b - w 0 - w 1 - w 2 + w 3) =
        -1 := by
    rw [hAp, hAm, one_mul] at h1
    simpa [mul_assoc] using h1.trans (by norm_num)
  have h21_3 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 3) hgs33 hAm_ne
  have h21_4 := selectedConfig2_pow_of_isToricGroundState (by norm_num : 3 ≤ 4) hgs44 hAm_ne
  rw [pow_mul] at h21_3 h21_4
  have h21 := cancel_three_four_pow (pow_ne_zero 3 hAm_ne) h21_3 h21_4
  have h49 := extraConfig_of_isToricGroundState (by norm_num : 4 ≤ 4) (by norm_num : 4 ≤ 4)
    hgs44 hAm_ne
  refine ⟨halfPiBias_isToricGroundState 4 4 (by norm_num) (by norm_num),
    hAp, hAm, hP4, ?_, by linear_combination h21, ?_, h49, ?_⟩
  · rw [hAp]; norm_num
  · rw [hAp, hAm]; norm_num
  · rw [hAp, hAm]; norm_num

/-- **Erratum 4 Sharp Repair (Distinguishing $A_+$ and $A_-$, Appendix B)**:
keeping $A_+ = \cos(b + \sum_j w_j)$ distinct from $A_- = \cos(b - \sum_j w_j)$ in the
$b$-shifted torus equations (`selectedConfig1_of_isToricGroundState`, `2`, `3`, and
`extraConfig_of_isToricGroundState`) derives Equation (50) $A_-^4 = A_+^4$ cleanly whenever
$A_- \neq 0$, which in turn implies $A_-^{12} = A_+^{12}$ in Equation (49). -/
theorem erratum_extra_config_Ap_Am_repair {b : ℂ} {w : Fin 4 → ℂ}
    (hGS33 : IsToricGroundState 3 3 (frrbmState (rescaledVertexParams b w) 3 3))
    (hGS44 : IsToricGroundState 4 4 (frrbmState (rescaledVertexParams b w) 4 4))
    (hS1 : frrbmWave (rescaledVertexParams b w) 4 4 (configS1 4 4) ≠ 0) :
    (vertexPhaseANeg b w) ^ 4 = (vertexPhaseAPos b w) ^ 4 ∧
      (vertexPhaseANeg b w) ^ 12 = (vertexPhaseAPos b w) ^ 12 := by
  have h50 : (vertexPhaseANeg b w) ^ 4 = (vertexPhaseAPos b w) ^ 4 := by
    simpa [vertexPhaseANeg_def, vertexPhaseAPos_def] using
      vertexBiasRestriction_of_isToricGroundState hGS33 hGS44 hS1
  refine ⟨h50, ?_⟩
  calc
    (vertexPhaseANeg b w) ^ 12 = ((vertexPhaseANeg b w) ^ 4) ^ 3 := by ring
    _ = ((vertexPhaseAPos b w) ^ 4) ^ 3 := by rw [h50]
    _ = (vertexPhaseAPos b w) ^ 12 := by ring

end

end Papers.arxiv_2407_01451
