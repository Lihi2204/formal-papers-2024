module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.SparseDualDistUpper

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Dense-Sparse LPN, Applebaum–Kachlon Instantiation, and the Compression Regime

Formalizes Section 4 (`4-assumption.tex`) and the assumption reductions from Section 2
(`2-techover.tex`) of Quang Dao and Aayush Jain, *Lossy Cryptography from Code-Based Assumptions*
(`arXiv:2402.03633`):

- **Theorem 4.5 (`thm:ak19-dist`, `4-assumption.tex:53-55` & `2-techover.tex:201-203`)**:
  `ak19_exists_goodSparseMatrixDist`, `ak19_exists_goodSparseDist`, and the Case-1 boundary note
  `ak19_exponent_eq_zero_at_boundary` showing that the printed `γ = k - 4c` in `4-assumption.tex:54`
  yields dual-distance exponent `δ = 0`, whereas `0 < γ < k - 4c` (matching `2-techover.tex:201`
  and Applebaum–Kachlon FOCS 2019 Theorem 7.18) yields `0 < δ < 1` and `IsGoodSparseDist`.
- **Assumption 2.1 (`ass:dense-sparse-pseudorandom`, `2-techover.tex:217-220`)**:
  `isDSLPNPolyHard_of_denseSparseIndistinguishable_and_lpn` proving via a coin-fixing hybrid
  reduction that Dense-Sparse Indistinguishability together with standard uniform LPN implies
  Dense-Sparse LPN (`IsDSLPNPolyHard`).
- **Lemma 4.8 (`lem:compress`, `eqn:compression-ratio`, `4-assumption.tex:89-95`)**:
  `compression_regime_inequality` proving both inequalities of `eqn:compression-ratio`, plus
  `ak19_compression_regime_overlap` and `intro_concrete_params_k6` (`1-intro.tex:83`:
  $k = 6, c = 2$) proving non-vacuity of the overlap between AK19's $c \in (1, k/4)$ and the
  compression regime for any constant compression factor $D > 1$.
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Theorem 4.5: Good Sparse Matrix Distributions in the Circuit-Sampling Model -/

private lemma sparseDualDistanceExponent_pos {k : ℕ} {c γ : ℝ}
    (hc1 : 1 < c) (hγk : γ < (k : ℝ) - 4 * c) :
    0 < ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4) :=
  div_pos (by linarith) (by linarith)

private lemma sparseDualDistanceExponent_lt_one {k : ℕ} {c γ : ℝ}
    (hc1 : 1 < c) (hγk : γ < (k : ℝ) - 4 * c) :
    ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

private lemma tendsto_floor_mul_rpow_atTop {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Filter.Tendsto (fun n : ℕ ↦ ⌊C * (n : ℝ) ^ α⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⌈((b : ℝ) / C) ^ (1 / α)⌉₊ + 1, fun n hn ↦ ?_⟩
  have hbc_nonneg : 0 ≤ (b : ℝ) / C := by positivity
  have hn_ge : ((b : ℝ) / C) ^ (1 / α) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hn)
  have hrpow : (b : ℝ) / C ≤ (n : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbc_nonneg _) hn_ge hα.le
    rwa [← Real.rpow_mul hbc_nonneg, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have hmul : (b : ℝ) ≤ C * (n : ℝ) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hrpow hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at h1
  exact Nat.le_floor hmul

private lemma negligible_iteratedLog_rpow {C_e : ℝ} (hCe : 0 < C_e) :
    Cslib.Crypto.Negligible (fun n : ℕ ↦
      Real.toNNReal ((n : ℝ) ^
        (-C_e * Real.log (Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (Real.log (Real.log (n : ℝ))))))) := by
  rw [Cslib.Crypto.negligible_iff_coe]
  intro d
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  let B : ℝ := max 2 (2 * ((d : ℝ) + 2 + |Real.log ε|) / C_e)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hBd : 2 * ((d : ℝ) + 2 + |Real.log ε|) / C_e ≤ B := le_max_right _ _
  let N : ℕ := max 3 ⌈Real.exp (Real.exp (Real.exp (B ^ 2)))⌉₊
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_exp : Real.exp (Real.exp (Real.exp (B ^ 2))) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog1 : Real.exp (Real.exp (B ^ 2)) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp (Real.exp (B ^ 2)))]
    exact Real.log_le_log (Real.exp_pos _) hn_exp
  have hlog2 : Real.exp (B ^ 2) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (Real.exp (B ^ 2))]
    exact Real.log_le_log (Real.exp_pos _) hlog1
  let u : ℝ := Real.log (Real.log (Real.log (n : ℝ)))
  have hu_ge : B ^ 2 ≤ u := by
    change B ^ 2 ≤ Real.log (Real.log (Real.log (n : ℝ)))
    rw [← Real.log_exp (B ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hlog2
  have hu1 : 1 < u := by nlinarith
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hsqrt_ge : B ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_le_sqrt hu_ge
  have hsqrt_pos : 0 < Real.sqrt u := lt_of_lt_of_le hB_pos hsqrt_ge
  have hlog_u_lt : Real.log u < 2 * Real.sqrt u := by
    have h1 : Real.log (Real.sqrt u) < Real.sqrt u := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    rw [Real.log_sqrt hu_pos.le] at h1
    linarith
  have hmul_lt : ((d : ℝ) + 2 + |Real.log ε|) * Real.log u < C_e * u := by
    have hpos_lhs : 0 < (d : ℝ) + 2 + |Real.log ε| := by positivity
    have h1 :
        ((d : ℝ) + 2 + |Real.log ε|) * Real.log u <
          ((d : ℝ) + 2 + |Real.log ε|) * (2 * Real.sqrt u) :=
      mul_lt_mul_of_pos_left hlog_u_lt hpos_lhs
    have h2 : 2 * ((d : ℝ) + 2 + |Real.log ε|) ≤ C_e * B := by
      rwa [div_le_iff₀ hCe, mul_comm B C_e] at hBd
    have h3 : ((d : ℝ) + 2 + |Real.log ε|) * (2 * Real.sqrt u) ≤ C_e * u :=
      calc
        ((d : ℝ) + 2 + |Real.log ε|) * (2 * Real.sqrt u)
            = (2 * ((d : ℝ) + 2 + |Real.log ε|)) * Real.sqrt u := by ring
        _ ≤ (C_e * B) * Real.sqrt u := mul_le_mul_of_nonneg_right h2 hsqrt_pos.le
        _ ≤ (C_e * Real.sqrt u) * Real.sqrt u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hCe.le) hsqrt_pos.le
        _ = C_e * (Real.sqrt u * Real.sqrt u) := by ring
        _ = C_e * u := by rw [Real.mul_self_sqrt hu_pos.le]
    exact lt_of_lt_of_le h1 h3
  have hexp_lt : -C_e * u / Real.log u < -((d : ℝ) + 2 + |Real.log ε|) := by
    have hdiv : (d : ℝ) + 2 + |Real.log ε| < C_e * u / Real.log u :=
      (lt_div_iff₀ hlogu_pos).mpr hmul_lt
    have hneg : -C_e * u / Real.log u = -(C_e * u / Real.log u) := by ring
    linarith
  have hrpow_pos : 0 < (n : ℝ) ^ (-C_e * u / Real.log u) := Real.rpow_pos_of_pos hn_pos _
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hexp1 : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 hn3)
  have hrpow_le_eps :
      (n : ℝ) ^ (-((d : ℝ) + 2 + |Real.log ε|)) ≤ ε * ((n : ℝ) ^ d)⁻¹ := by
    rw [← Real.exp_log (mul_pos hε (inv_pos.mpr (pow_pos hn_pos d))),
      Real.log_mul hε.ne' (inv_ne_zero (pow_ne_zero d hn_pos.ne')),
      Real.log_inv, Real.log_pow, Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
    have h2 : |Real.log ε| ≤ |Real.log ε| * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (abs_nonneg _) hlogn_gt1.le
    have h3 : (d : ℝ) * Real.log (n : ℝ) + 2 * Real.log (n : ℝ) +
        |Real.log ε| * Real.log (n : ℝ) =
        Real.log (n : ℝ) * ((d : ℝ) + 2 + |Real.log ε|) := by ring
    linarith
  have hval_le : (n : ℝ) ^ (-C_e * u / Real.log u) ≤ ε * ((n : ℝ) ^ d)⁻¹ :=
    (Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_lt).le.trans hrpow_le_eps
  dsimp only
  rw [Real.dist_eq, sub_zero, Real.coe_toNNReal _ hrpow_pos.le,
    abs_of_nonneg (mul_nonneg (pow_nonneg hn_pos.le d) hrpow_pos.le)]
  have hprod : (n : ℝ) ^ d * (n : ℝ) ^ (-C_e * u / Real.log u) ≤ ε := by
    calc
      (n : ℝ) ^ d * (n : ℝ) ^ (-C_e * u / Real.log u)
          ≤ (n : ℝ) ^ d * (ε * ((n : ℝ) ^ d)⁻¹) :=
            mul_le_mul_of_nonneg_left hval_le (pow_nonneg hn_pos.le d)
      _ = ε * ((n : ℝ) ^ d * ((n : ℝ) ^ d)⁻¹) := by ring
      _ = ε := by rw [mul_inv_cancel₀ (pow_ne_zero d hn_pos.ne'), mul_one]
  exact lt_of_le_of_lt hprod (by dsimp [ε]; linarith)

private def adjSwapIdx (n : ℕ) (i : Fin n) (b : Bool) : Fin n :=
  if h : 2 * (i.1 / 2) + 1 < n then
    if b then
      if hmod : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by have := i.isLt; omega⟩
    else i
  else i

private def adjSwapFun (n : ℕ) (bits : Fin (n / 2) → Bool) (i : Fin n) : Fin n :=
  if h : 2 * (i.1 / 2) + 1 < n then
    adjSwapIdx n i (bits ⟨i.1 / 2, by omega⟩)
  else i

private lemma adjSwapFun_involutive (n : ℕ) (bits : Fin (n / 2) → Bool) :
    Function.Involutive (adjSwapFun n bits) := by
  intro i
  by_cases h : 2 * (i.1 / 2) + 1 < n
  · have hstep : adjSwapFun n bits i = adjSwapIdx n i (bits ⟨i.1 / 2, by omega⟩) := by
      simp [adjSwapFun, h]
    rw [hstep]
    cases hb : bits ⟨i.1 / 2, by omega⟩
    · simp [adjSwapIdx, h, adjSwapFun, hb]
    · by_cases hev : i.1 % 2 = 0
      · have hidx : adjSwapIdx n i true = ⟨i.1 + 1, by omega⟩ := by
          simp [adjSwapIdx, h, hev]
        rw [hidx]
        have h1 : (i.1 + 1) / 2 = i.1 / 2 := by omega
        have h2 : 2 * ((i.1 + 1) / 2) + 1 < n := by omega
        have h3 : (i.1 + 1) % 2 ≠ 0 := by omega
        have hb' : bits ⟨(i.1 + 1) / 2, by omega⟩ = true := by
          convert hb using 2
          exact Fin.ext h1
        simp only [adjSwapFun, adjSwapIdx, h2, ↓reduceDIte, hb', ↓reduceIte, h3]
        exact Fin.ext (by dsimp only; omega)
      · have hidx : adjSwapIdx n i true = ⟨i.1 - 1, by have := i.isLt; omega⟩ := by
          simp [adjSwapIdx, h, hev]
        rw [hidx]
        have h1 : (i.1 - 1) / 2 = i.1 / 2 := by omega
        have h2 : 2 * ((i.1 - 1) / 2) + 1 < n := by omega
        have h3 : (i.1 - 1) % 2 = 0 := by omega
        have hb' : bits ⟨(i.1 - 1) / 2, by omega⟩ = true := by
          convert hb using 2
          exact Fin.ext h1
        simp only [adjSwapFun, adjSwapIdx, h2, ↓reduceDIte, hb', ↓reduceIte, h3]
        exact Fin.ext (by dsimp only; omega)
  · simp [adjSwapFun, h]

private def adjSwapPerm (n : ℕ) (bits : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  (adjSwapFun_involutive n bits).toPerm (adjSwapFun n bits)

private def permSampleMatrix {n m : ℕ} (A₀ : Matrix (Fin n) (Fin m) (ZMod 2))
    (ω : Fin (n / 2 + m / 2) → Bool) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  let π := adjSwapPerm n (fun u ↦ ω (Fin.castAdd (m / 2) u))
  let σ := adjSwapPerm m (fun v ↦ ω (Fin.natAdd (n / 2) v))
  Matrix.of fun i j ↦ A₀ (π i) (σ j)

private lemma isColumnKSparse_permSampleMatrix {n m k : ℕ}
    {A₀ : Matrix (Fin n) (Fin m) (ZMod 2)} (hA₀ : InformationTheory.IsColumnKSparse A₀ k)
    (ω : Fin (n / 2 + m / 2) → Bool) :
    InformationTheory.IsColumnKSparse (permSampleMatrix A₀ ω) k := by
  intro j
  let π := adjSwapPerm n (fun u ↦ ω (Fin.castAdd (m / 2) u))
  let σ := adjSwapPerm m (fun v ↦ ω (Fin.natAdd (n / 2) v))
  have hnorm : hammingNorm (fun i ↦ A₀ (π i) (σ j)) = hammingNorm (fun i ↦ A₀ i (σ j)) := by
    simp only [hammingNorm]
    exact Finset.card_bij (fun i _ ↦ π i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun i hi ↦ ⟨π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩)
  exact hnorm.trans (hA₀ (σ j))

private lemma hasDualDistanceAtLeast_permSampleMatrix {n m d : ℕ}
    {A₀ : Matrix (Fin n) (Fin m) (ZMod 2)} (hA₀ : InformationTheory.HasDualDistanceAtLeast A₀ d)
    (ω : Fin (n / 2 + m / 2) → Bool) :
    InformationTheory.HasDualDistanceAtLeast (permSampleMatrix A₀ ω) d := by
  intro x hx0 hAx
  let π := adjSwapPerm n (fun u ↦ ω (Fin.castAdd (m / 2) u))
  let σ := adjSwapPerm m (fun v ↦ ω (Fin.natAdd (n / 2) v))
  let y : Fin m → ZMod 2 := fun j ↦ x (σ.symm j)
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx0
    ext j
    have := congrFun h0 (σ j)
    simpa [y] using this
  have hA₀y : A₀ *ᵥ y = 0 := by
    ext i
    have hi := congrFun hAx (π.symm i)
    simp only [permSampleMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi ⊢
    rw [← Equiv.sum_comp σ]
    simpa [y, π, σ] using hi
  have hnorm : hammingNorm y = hammingNorm x := by
    simp only [hammingNorm]
    exact Finset.card_bij (fun j _ ↦ σ.symm j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [y] using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [← hnorm]
  exact hA₀ y hy0 hA₀y

private lemma isCircuitSampleableMatrixDist_permSampleMatrix {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin m) (ZMod 2)) :
    InformationTheory.IsCircuitSampleableMatrixDist
      ((PMF.uniformOfFintype (Fin (n / 2 + m / 2) → Bool)).map (permSampleMatrix A₀))
      (n / 2 + m / 2) (25 * (n * m)) := by
  let f : (Fin (n / 2 + m / 2) → Bool) → Fin (n * m) → Bool := fun ω out ↦
    let ij := finProdFinEquiv.symm out
    Cslib.BitString.bitEquiv (permSampleMatrix A₀ ω ij.1 ij.2)
  refine ⟨f, ?_, ?_⟩
  · refine (Cslib.Circuits.complexity_pi_le (fun out ω ↦ f ω out)).trans ?_
    have hout : ∀ out : Fin (n * m),
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single fun ω : Fin (n / 2 + m / 2) → Bool ↦ f ω out) ≤ 25 := by
      intro out
      rcases Nat.eq_zero_or_pos (n / 2 + m / 2) with h0 | hpos
      · have hconst : ∀ ω : Fin (n / 2 + m / 2) → Bool,
            f ω out = f (fun r ↦ False.elim (by have := r.isLt; omega)) out := fun ω ↦ by
          congr 1; funext r; exact False.elim (by have := r.isLt; omega)
        exact (Cslib.Circuits.Synthesis.of_forall_eq_const _ hconst).complexity_le.trans (by decide)
      · let i : Fin n := (finProdFinEquiv.symm out).1
        let j : Fin m := (finProdFinEquiv.symm out).2
        let w₀ : Fin (n / 2 + m / 2) :=
          if h : 2 * (i.1 / 2) + 1 < n then Fin.castAdd (m / 2) ⟨i.1 / 2, by omega⟩
          else ⟨0, hpos⟩
        let w₁ : Fin (n / 2 + m / 2) :=
          if h : 2 * (j.1 / 2) + 1 < m then Fin.natAdd (n / 2) ⟨j.1 / 2, by omega⟩
          else ⟨0, hpos⟩
        let wires : Fin 2 → Fin (n / 2 + m / 2) := ![w₀, w₁]
        let φ : (Fin 2 → Bool) → Bool := fun b ↦
          Cslib.BitString.bitEquiv (A₀ (adjSwapIdx n i (b 0)) (adjSwapIdx m j (b 1)))
        have heq : (fun ω : Fin (n / 2 + m / 2) → Bool ↦ f ω out) = fun ω ↦ φ (ω ∘ wires) := by
          funext ω
          dsimp only [f, φ, permSampleMatrix, Matrix.of_apply, adjSwapPerm,
            Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply, wires,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          congr 2
          · change adjSwapFun n (fun u ↦ ω (Fin.castAdd (m / 2) u)) i = adjSwapIdx n i (ω w₀)
            by_cases hi : 2 * (i.1 / 2) + 1 < n
            · dsimp only [adjSwapFun, w₀]
              simp only [hi, ↓reduceDIte]
            · dsimp only [adjSwapFun, adjSwapIdx]
              simp only [hi, ↓reduceDIte]
          · change adjSwapFun m (fun v ↦ ω (Fin.natAdd (n / 2) v)) j = adjSwapIdx m j (ω w₁)
            by_cases hj : 2 * (j.1 / 2) + 1 < m
            · dsimp only [adjSwapFun, w₁]
              simp only [hj, ↓reduceDIte]
            · dsimp only [adjSwapFun, adjSwapIdx]
              simp only [hj, ↓reduceDIte]
        rw [heq]
        exact (Cslib.Circuits.Synthesis.selected wires φ).complexity_le
    calc
      (∑ out : Fin (n * m), Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun ω ↦ f ω out))
        ≤ ∑ _out : Fin (n * m), 25 := Finset.sum_le_sum fun out _ ↦ hout out
      _ = 25 * (n * m) := by simp [Nat.mul_comm]
  · congr 1
    funext ω
    ext i j
    dsimp only [f]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- **Source-note witness (`4-assumption.tex:54`, Theorem 4.5)**: evaluating the dual-distance
exponent `(k - 4 * c - γ) / (k - γ - 4)` at the literal boundary `γ = k - 4 * c` yields `0`
(constant rather than superconstant `ω(1)` dual distance), whereas `0 < γ < k - 4 * c`
(`2-techover.tex:201`, Applebaum–Kachlon FOCS 2019 Theorem 7.18) yields `0 < δ < 1`. -/
theorem ak19_exponent_eq_zero_at_boundary (k : ℕ) (c : ℝ) :
    let γ := (k : ℝ) - 4 * c
    ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4) = 0 := by
  dsimp only
  ring

/-- **Theorem 4.5 (`thm:ak19-dist`, `4-assumption.tex:53-55` & `2-techover.tex:201-203`)**: for
every even integer $k \ge 6$, real $1 < c < k / 4$, and real $0 < \gamma < k - 4 c$, there exist
constants $C_d, C_e > 0$ and a circuit-sampleable distribution ensemble $M$ over
$n \times \lfloor n^c \rfloor$ binary matrices satisfying `IsGoodSparseMatrixDist` with column
sparsity $k$, dual distance $\lfloor C_d n^\delta \rfloor$ for
$\delta = \frac{k - 4 c - \gamma}{k - \gamma - 4} \in (0, 1)$, and failure probability at most
$n^{-C_e \log\log\log n / \log\log\log\log n}$.

Proved unconditionally under standard Lean axioms in the non-uniform circuit-sampling model
(`IsCircuitSampleableMatrixDist`) by combining the random $k$-sparse 2-core dual-distance bound
(`large_dual_distance_upper`) with polynomial-size randomized row/column-permutation circuits. -/
theorem ak19_exists_goodSparseMatrixDist
    (k : ℕ) (_hk_even : Even k) (hk6 : 6 ≤ k)
    (c γ : ℝ) (hc1 : 1 < c) (_hck : c < (k : ℝ) / 4)
    (hγ0 : 0 < γ) (hγk : γ < (k : ℝ) - 4 * c) :
    ∃ (C_d C_e : ℝ) (M : (n : ℕ) → PMF (Matrix (Fin n) (Fin ⌊(n : ℝ) ^ c⌋₊) (ZMod 2))),
      0 < C_d ∧ 0 < C_e ∧
      0 < ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4) ∧
      ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4) < 1 ∧
      IsGoodSparseMatrixDist id (fun n ↦ ⌊(n : ℝ) ^ c⌋₊) (fun _ ↦ k)
        (fun n ↦ ⌊C_d * (n : ℝ) ^ (((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4))⌋₊)
        (fun n ↦ (n : ℝ) ^
          (-C_e * Real.log (Real.log (Real.log (n : ℝ))) /
            Real.log (Real.log (Real.log (Real.log (n : ℝ))))))
        M := by
  classical
  let δ : ℝ := ((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4)
  have hδ0 : 0 < δ := sparseDualDistanceExponent_pos hc1 hγk
  have hδ1 : δ < 1 := sparseDualDistanceExponent_lt_one hc1 hγk
  have hk3 : 3 ≤ k := by omega
  have hc_lt_exp : c < 1 + ((k : ℝ) / 2 - 1) * (1 - δ) := by
    have hD_pos : 0 < (k : ℝ) - γ - 4 := by linarith
    have h1mδ : 1 - δ = (4 * c - 4) / ((k : ℝ) - γ - 4) := by
      dsimp only [δ]
      field_simp [hD_pos.ne']
      ring
    rw [h1mδ]
    have hnum : (c - 1) * ((k : ℝ) - γ - 4) < ((k : ℝ) / 2 - 1) * (4 * c - 4) := by
      have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      nlinarith
    have hdiv : c - 1 < ((k : ℝ) / 2 - 1) * ((4 * c - 4) / ((k : ℝ) - γ - 4)) := by
      rw [← mul_div_assoc, lt_div_iff₀ hD_pos]
      exact hnum
    linarith
  obtain ⟨C_d, C_hi, N_up, hCd_pos, hChi_pos, hupper⟩ :=
    large_dual_distance_upper (ZMod 2) hk3 hδ0 hδ1 zero_lt_one
  have htend0 :
      Filter.Tendsto (fun n : ℕ ↦ C_hi * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2))
        Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ) ^ δ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow
    have hpow_k : Filter.Tendsto (fun n : ℕ ↦ ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2))
        Filter.atTop (nhds 0) := by
      simpa [zero_pow (by omega : k - 2 ≠ 0)] using hdiv.pow (k - 2)
    simpa using hpow_k.const_mul C_hi
  obtain ⟨N_small, hN_small⟩ :=
    Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℕ := max (max N_up N_small) (max k 1)
  have hexists_good : ∀ n : ℕ, N₀ ≤ n →
      ∃ A₀ : Matrix (Fin n) (Fin ⌊(n : ℝ) ^ c⌋₊) (ZMod 2),
        InformationTheory.IsColumnKSparse A₀ k ∧
        InformationTheory.HasDualDistanceAtLeast A₀ ⌊C_d * (n : ℝ) ^ δ⌋₊ := by
    intro n hn
    have hn_up : N_up ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn_sm : N_small ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hkn : k ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hm_le : (⌊(n : ℝ) ^ c⌋₊ : ℝ) ≤ 1 * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) := by
      rw [one_mul]
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hc_lt_exp.le)
    have hprob_lt1 :
        ((randomKSparseMatrixPMF (ZMod 2) n ⌊(n : ℝ) ^ c⌋₊ k hkn).toOuterMeasure
          {A | ¬ InformationTheory.HasDualDistanceAtLeast A (⌊C_d * (n : ℝ) ^ δ⌋₊ + 1)}).toReal <
          1 :=
      (hupper n hn_up hkn ⌊(n : ℝ) ^ c⌋₊ hm_le).trans_lt (hN_small n hn_sm)
    by_contra hnone
    push Not at hnone
    have heq1 :
        ((randomKSparseMatrixPMF (ZMod 2) n ⌊(n : ℝ) ^ c⌋₊ k hkn).toOuterMeasure
          {A | ¬ InformationTheory.HasDualDistanceAtLeast A (⌊C_d * (n : ℝ) ^ δ⌋₊ + 1)}).toReal =
          1 := by
      have hmeasure_eq :
          (randomKSparseMatrixPMF (ZMod 2) n ⌊(n : ℝ) ^ c⌋₊ k hkn).toOuterMeasure
            {A | ¬ InformationTheory.HasDualDistanceAtLeast A (⌊C_d * (n : ℝ) ^ δ⌋₊ + 1)} = 1 := by
        rw [randomKSparseMatrixPMF_eq_pi_cols, PMF.toOuterMeasure_map_apply,
          PMF.toOuterMeasure_apply_fintype]
        let P_cols := Cslib.Probability.PMF.pi (fun _ : Fin ⌊(n : ℝ) ^ c⌋₊ ↦
          PMF.uniformOfFinset (spVecFinset (ZMod 2) n k) (spVecFinset_nonempty (ZMod 2) hkn))
        have hsum :
            (∑ cols : Fin ⌊(n : ℝ) ^ c⌋₊ → Fin n → ZMod 2,
              ((fun cols ↦ Matrix.of fun i j ↦ cols j i) ⁻¹'
                {A | ¬ InformationTheory.HasDualDistanceAtLeast A
                  (⌊C_d * (n : ℝ) ^ δ⌋₊ + 1)}).indicator P_cols cols) =
            ∑ cols : Fin ⌊(n : ℝ) ^ c⌋₊ → Fin n → ZMod 2, P_cols cols := by
          refine Finset.sum_congr rfl fun cols _ ↦ ?_
          by_cases hcols : ∀ j, cols j ∈ spVecFinset (ZMod 2) n k
          · refine Set.indicator_of_mem ?_ _
            change ¬ InformationTheory.HasDualDistanceAtLeast
              (Matrix.of fun i j ↦ cols j i) (⌊C_d * (n : ℝ) ^ δ⌋₊ + 1)
            have hsp : InformationTheory.IsColumnKSparse (Matrix.of fun i j ↦ cols j i) k :=
              fun j ↦ (Finset.mem_filter.mp (hcols j)).2
            intro hdd
            exact hnone _ hsp (hdd.mono (Nat.le_succ _))
          · push Not at hcols
            obtain ⟨j₀, hj₀⟩ := hcols
            have hz : P_cols cols = 0 := by
              dsimp only [P_cols]
              rw [Cslib.Probability.PMF.pi_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ j₀)
                (by simp [PMF.uniformOfFinset_apply, hj₀])
            rw [Set.indicator_apply, hz, ite_self]
        rw [hsum]
        have hts := P_cols.tsum_coe
        rwa [tsum_fintype] at hts
      rw [hmeasure_eq, ENNReal.toReal_one]
    linarith
  let A₀ (n : ℕ) : Matrix (Fin n) (Fin ⌊(n : ℝ) ^ c⌋₊) (ZMod 2) :=
    if h : N₀ ≤ n then (hexists_good n h).choose else 0
  let M (n : ℕ) : PMF (Matrix (Fin n) (Fin ⌊(n : ℝ) ^ c⌋₊) (ZMod 2)) :=
    (PMF.uniformOfFintype (Fin (n / 2 + ⌊(n : ℝ) ^ c⌋₊ / 2) → Bool)).map
      (permSampleMatrix (A₀ n))
  let d_c : ℕ := ⌈c⌉₊
  have hm_poly : ∀ n : ℕ, ⌊(n : ℝ) ^ c⌋₊ ≤ n ^ d_c := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ((0 : ℕ) : ℝ) ^ c = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      rw [h0, Nat.floor_zero]
      exact Nat.zero_le _
    · refine Nat.floor_le_of_le ?_
      have h1 := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (Nat.le_ceil c)
      rwa [Real.rpow_natCast, ← Nat.cast_pow] at h1
  let rPoly : Polynomial ℕ := Polynomial.X + Polynomial.X ^ d_c
  let pPoly : Polynomial ℕ := Polynomial.C 25 * Polynomial.X ^ (d_c + 1)
  refine ⟨C_d, 1, M, hCd_pos, zero_lt_one, hδ0, hδ1, ⟨rPoly, pPoly, fun n ↦ ?_⟩,
    ⟨N₀, fun n hn A hA ↦ ?_⟩, ⟨N₀, fun n hn ↦ ?_⟩⟩
  · have hbase := isCircuitSampleableMatrixDist_permSampleMatrix (A₀ n)
    have hr : n / 2 + ⌊(n : ℝ) ^ c⌋₊ / 2 ≤ rPoly.eval n := by
      simp only [rPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      have h1 : n / 2 ≤ n := Nat.div_le_self n 2
      have h2 : ⌊(n : ℝ) ^ c⌋₊ / 2 ≤ ⌊(n : ℝ) ^ c⌋₊ := Nat.div_le_self _ 2
      have h3 := hm_poly n
      omega
    have hp : 25 * (n * ⌊(n : ℝ) ^ c⌋₊) ≤ pPoly.eval n := by
      simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_succ']
      exact Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left n (hm_poly n))
    exact (isCircuitSampleableMatrixDist_pad_seed hbase hr).mono_size hp
  · rw [PMF.mem_support_iff] at hA
    have hmap_ne : ((PMF.uniformOfFintype _).map (permSampleMatrix (A₀ n))) A ≠ 0 := hA
    rw [PMF.map_apply] at hmap_ne
    obtain ⟨ω, hω⟩ : ∃ ω, A = permSampleMatrix (A₀ n) ω := by
      by_contra hall
      push Not at hall
      apply hmap_ne
      rw [tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      split_ifs with h
      · exact absurd h (hall ω)
      · rfl
    subst hω
    have hsp : InformationTheory.IsColumnKSparse (A₀ n) k := by
      dsimp only [A₀]
      simp only [hn, ↓reduceDIte]
      exact (hexists_good n hn).choose_spec.1
    exact isColumnKSparse_permSampleMatrix hsp ω
  · have hzero :
        ((M n).toOuterMeasure {A | ¬ InformationTheory.HasDualDistanceAtLeast A
          ⌊C_d * (n : ℝ) ^ δ⌋₊}).toReal = 0 := by
      have hdd_all : ∀ ω, InformationTheory.HasDualDistanceAtLeast
          (permSampleMatrix (A₀ n) ω) ⌊C_d * (n : ℝ) ^ δ⌋₊ := by
        intro ω
        have hdd0 : InformationTheory.HasDualDistanceAtLeast (A₀ n) ⌊C_d * (n : ℝ) ^ δ⌋₊ := by
          dsimp only [A₀]
          simp only [hn, ↓reduceDIte]
          exact (hexists_good n hn).choose_spec.2
        exact hasDualDistanceAtLeast_permSampleMatrix hdd0 ω
      have hmeas0 : (M n).toOuterMeasure {A | ¬ InformationTheory.HasDualDistanceAtLeast A
          ⌊C_d * (n : ℝ) ^ δ⌋₊} = 0 := by
        rw [PMF.toOuterMeasure_apply_fintype]
        refine Finset.sum_eq_zero fun A _ ↦ ?_
        by_cases hbad : ¬ InformationTheory.HasDualDistanceAtLeast A ⌊C_d * (n : ℝ) ^ δ⌋₊
        · rw [Set.indicator_of_mem hbad]
          dsimp only [M]
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun ω _ ↦ ?_
          split_ifs with h
          · exact absurd (h ▸ hdd_all ω) hbad
          · rfl
        · exact Set.indicator_of_notMem hbad _
      rw [hmeas0, ENNReal.toReal_zero]
    change ((M n).toOuterMeasure {A | ¬ InformationTheory.HasDualDistanceAtLeast A
      ⌊C_d * (n : ℝ) ^ δ⌋₊}).toReal ≤ _
    rw [hzero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- **Corollary of Theorem 4.5 (`def:good-dist` + `thm:ak19-dist`)**: for every even $k \ge 6$ and
$1 < c < k / 4$, there exists a good sparse matrix distribution (`IsGoodSparseDist`) over
$n \times \lfloor n^c \rfloor$ column-$k$-sparse binary matrices. Moreover, reindexing along any
diverging polynomial dimension sequence `nDim : ℕ → ℕ` (`PolynomiallyBounded` with
`sec ≤ B (nDim sec)`) preserves `IsGoodSparseDist`. -/
theorem ak19_exists_goodSparseDist
    (k : ℕ) (hk_even : Even k) (hk6 : 6 ≤ k)
    (c : ℝ) (hc1 : 1 < c) (hck : c < (k : ℝ) / 4) :
    ∃ M : (n : ℕ) → PMF (Matrix (Fin n) (Fin ⌊(n : ℝ) ^ c⌋₊) (ZMod 2)),
      IsGoodSparseDist id (fun n ↦ ⌊(n : ℝ) ^ c⌋₊) (fun _ ↦ k) M := by
  let γ : ℝ := ((k : ℝ) - 4 * c) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγk : γ < (k : ℝ) - 4 * c := by dsimp [γ]; linarith
  obtain ⟨C_d, C_e, M, hCd, hCe, hδ0, -, hsamp, hsparse, ⟨N₀, herr⟩⟩ :=
    ak19_exists_goodSparseMatrixDist k hk_even hk6 c γ hc1 hck hγ0 hγk
  refine ⟨M,
    fun n ↦ ⌊C_d * (n : ℝ) ^ (((k : ℝ) - 4 * c - γ) / ((k : ℝ) - γ - 4))⌋₊,
    fun n ↦ Real.toNNReal ((n : ℝ) ^
      (-C_e * Real.log (Real.log (Real.log (n : ℝ))) /
        Real.log (Real.log (Real.log (Real.log (n : ℝ)))))),
    tendsto_floor_mul_rpow_atTop hCd hδ0,
    negligible_iteratedLog_rpow hCe,
    hsamp, hsparse, ⟨N₀, fun n hn ↦ (herr n hn).trans (Real.le_coe_toNNReal _)⟩⟩

/-- Reindexing a good sparse distribution `M` along any polynomially bounded dimension sequence
`nDim` that grows polynomially in `sec` yields a good sparse distribution indexed by `sec`. -/
theorem IsGoodSparseDist.comp_nDim {m k : ℕ → ℕ}
    {M : (n : ℕ) → PMF (Matrix (Fin n) (Fin (m n)) (ZMod 2))}
    (hM : IsGoodSparseDist id m k M)
    {nDim : ℕ → ℕ} (hn_poly : ∃ q : Polynomial ℕ, ∀ sec, nDim sec ≤ q.eval sec)
    (hn_tendsto : Filter.Tendsto nDim Filter.atTop Filter.atTop)
    (hn_lower : ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ᶠ sec in Filter.atTop, sec ≤ B (nDim sec)) :
    IsGoodSparseDist nDim (fun sec ↦ m (nDim sec)) (fun sec ↦ k (nDim sec))
      (fun sec ↦ M (nDim sec)) := by
  obtain ⟨d, δ, hd, hδ, ⟨r, p, hsamp⟩, ⟨N₁, hsparse⟩, ⟨N₂, herr⟩⟩ := hM
  obtain ⟨q, hq⟩ := hn_poly
  obtain ⟨B, hB, hlow⟩ := hn_lower
  -- Polynomials with natural coefficients are monotone, so `p.eval (nDim sec) ≤ (p.comp q).eval
  -- sec`
  have hmono_poly : ∀ (P : Polynomial ℕ) {a b : ℕ}, a ≤ b → P.eval a ≤ P.eval b := by
    intro P
    induction P using Polynomial.induction_on with
    | C c => intro _ _ _; simp
    | add P₁ P₂ ih₁ ih₂ =>
      intro a b hab
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add (ih₁ hab) (ih₂ hab)
    | monomial d c _ =>
      intro a b hab
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab (d + 1))
  -- Pad seed bits from `r.eval (nDim sec)` to `(r.comp q).eval sec` by projecting the prefix
  have hsamp' : ∀ sec,
      InformationTheory.IsCircuitSampleableMatrixDist (M (nDim sec))
        ((r.comp q).eval sec) ((p.comp q).eval sec) := by
    intro sec
    have hr_le : r.eval (nDim sec) ≤ (r.comp q).eval sec := by
      rw [Polynomial.eval_comp]
      exact hmono_poly r (hq sec)
    have hp_le : p.eval (nDim sec) ≤ (p.comp q).eval sec := by
      rw [Polynomial.eval_comp]
      exact hmono_poly p (hq sec)
    exact (isCircuitSampleableMatrixDist_pad_seed (hsamp (nDim sec)) hr_le).mono_size hp_le
  have hN₁ : ∀ᶠ sec in Filter.atTop, N₁ ≤ nDim sec :=
    hn_tendsto.eventually (Filter.eventually_ge_atTop N₁)
  have hN₂ : ∀ᶠ sec in Filter.atTop, N₂ ≤ nDim sec :=
    hn_tendsto.eventually (Filter.eventually_ge_atTop N₂)
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp hN₁
  obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp hN₂
  exact ⟨fun sec ↦ d (nDim sec), fun sec ↦ δ (nDim sec),
    hd.comp hn_tendsto,
    hδ.comp_of_polynomial_bound hn_tendsto hB hlow,
    ⟨r.comp q, p.comp q, hsamp'⟩,
    ⟨S₁, fun sec hsec ↦ hsparse (nDim sec) (hS₁ sec hsec)⟩,
    ⟨S₂, fun sec hsec ↦ herr (nDim sec) (hS₂ sec hsec)⟩⟩

/-! ### Assumption 2.1: Dense-Sparse Indistinguishability + Standard LPN ⇒ Dense-Sparse LPN -/

/-- **Hybrid Reduction (`ass:dense-sparse-pseudorandom`, `2-techover.tex:217-220`)**: if
`T * M ≈_c U` (`IsDenseSparseIndistinguishable`) for polynomially bounded dimensions `rDim, m`, and
standard uniform-matrix LPN is polynomially hard (`IsLPNPolyHard`), then Dense-Sparse LPN
(`IsDSLPNPolyHard`) holds at the same noise rate `ε`. -/
theorem isDSLPNPolyHard_of_denseSparseIndistinguishable_and_lpn
    {rDim nDim m : ℕ → ℕ}
    (hr_poly : Cslib.PolynomiallyBounded rDim)
    (hm_poly : Cslib.PolynomiallyBounded m)
    {M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))}
    {ε : ℕ → ℝ} {hε0 : ∀ sec, 0 ≤ ε sec} {hε1 : ∀ sec, ε sec ≤ 1}
    (hDS : IsDenseSparseIndistinguishable rDim nDim m M)
    (hLPN : IsLPNPolyHard rDim m
      (fun sec ↦ PMF.uniformOfFintype (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2)))
      ε hε0 hε1) :
    IsDSLPNPolyHard rDim nDim m M ε hε0 hε1 := by
  -- Step 1: `(T * M, s ᵥ* (T * M) + e) ≈_c (U, s ᵥ* U + e)` by coin-fixing `(s, e)`
  have hhop1 :
      CircuitIndistinguishable (fun sec ↦ rDim sec * m sec + m sec)
        (fun sec ↦ (lpnSamplePMF (denseSparseMatrixDist (r := rDim sec) (M sec))
          (ε sec) (hε0 sec) (hε1 sec)).map (lpnBitsEquiv (rDim sec) (m sec)))
        (fun sec ↦ (lpnSamplePMF
          (PMF.uniformOfFintype (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2)))
          (ε sec) (hε0 sec) (hε1 sec)).map (lpnBitsEquiv (rDim sec) (m sec))) :=
    lpnSample_indistinguishable_of_matrix_indistinguishable hr_poly hm_poly hDS
  -- Step 2: `(U, u) ≈_c (T * M, u)` by coin-fixing `u` on `hDS.symm`
  have hhop3 :
      CircuitIndistinguishable (fun sec ↦ rDim sec * m sec + m sec)
        (fun sec ↦ (lpnUniformPMF
          (PMF.uniformOfFintype (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2)))).map
          (lpnBitsEquiv (rDim sec) (m sec)))
        (fun sec ↦ (lpnUniformPMF (denseSparseMatrixDist (r := rDim sec) (M sec))).map
          (lpnBitsEquiv (rDim sec) (m sec))) :=
    lpnUniform_indistinguishable_of_matrix_indistinguishable hr_poly hm_poly hDS.symm
  exact (hhop1.trans hLPN).trans hhop3

/-! ### Lemma 4.8: The Compression Regime (`lem:compress`, `eqn:compression-ratio`) -/

/-- Positivity and `< 1` bound for the compression exponent threshold `deltaCompress k D`
(`4-assumption.tex:90`): for `k ≥ 3` and `D > 1`, `1 / 2 < deltaCompress k D < 1`. -/
theorem deltaCompress_mem_Ioo {k : ℕ} (hk : 3 ≤ k) {D : ℝ} (hD : 1 < D) :
    1 / 2 < deltaCompress k D ∧ deltaCompress k D < 1 := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum_pos : 0 < (k : ℝ) / 2 - 1 := by linarith
  have hden_pos : 0 < D * (k : ℝ) - 1 := by nlinarith
  rw [deltaCompress_eq]
  constructor
  · have hlt : (k : ℝ) / 2 - 1 < (D * (k : ℝ) - 1) / 2 := by nlinarith
    have hdiv : ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      linarith
    linarith
  · have hdiv_pos : 0 < ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1) := div_pos hnum_pos hden_pos
    linarith

/-- Whenever `δ > deltaCompress k D` with `k ≥ 3` and `D > 1`, the compression sample exponent
`1 + (D * k - 1) * (1 - δ)` is strictly less than `k / 2` (`4-assumption.tex:117`). -/
theorem mCompress_exponent_lt_half_k {k : ℕ} (hk : 3 ≤ k) {D δ : ℝ}
    (hD : 1 < D) (hδ : deltaCompress k D < δ) :
    1 + (D * (k : ℝ) - 1) * (1 - δ) < (k : ℝ) / 2 := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < D * (k : ℝ) - 1 := by nlinarith
  rw [deltaCompress_eq] at hδ
  have h1 : 1 - δ < ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1) := by linarith
  have h2 : (D * (k : ℝ) - 1) * (1 - δ) < (k : ℝ) / 2 - 1 := by
    have := (lt_div_iff₀ hden_pos).mp h1
    linarith
  linarith

/-- **Lemma 4.8 (`lem:compress`, `eqn:compression-ratio`, `4-assumption.tex:89-95`)**: for every
integer $k \ge 3$, compression factor $D > 1$, and exponent $\delta \in (\delta_{\mathrm{compress}}
(k, D), 1)$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all real/integer
sample parameters $m > m_{\mathrm{compress}}(n, k, D, \delta)$ (with $t = \lfloor n^\delta \rfloor$
or real $t = n^\delta$), both inequalities of `eqn:compression-ratio` hold:
1. $2^{t \log_2(m / t)} > \left(2^{k t \log_2(e n / (k t)) + 1}\right)^D$;
2. For $m = t \cdot b$ ($b \ge 1$) and $3 k t < n$,
   $|\mathcal{B}_{\mathrm{reg}}(m, t)| = (m / t)^t > \left(2^{k t \log_2(e n / (k t)) + 1}\right)^D
   > |\mathcal{B}_{\le}(n, k t)|^D$. -/
theorem compression_regime_inequality {k : ℕ} (hk : 3 ≤ k) {D δ : ℝ}
    (hD : 1 < D) (hδ_lo : deltaCompress k D < δ) (hδ_hi : δ < 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let t : ℕ := ⌊(n : ℝ) ^ δ⌋₊
      1 ≤ t ∧ 3 * (k * t) < n ∧
      ∀ b : ℕ, mCompress n k D δ < ((t * b : ℕ) : ℝ) →
        ((hammingBallLe n (k * t)).card : ℝ) ^ D <
          ((2 : ℝ) ^ ((k * t : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k * t : ℝ)) + 1)) ^ D ∧
        ((2 : ℝ) ^ ((k * t : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k * t : ℝ)) + 1)) ^ D <
          ((regularHammingBall t b).card : ℝ) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hD_pos : 0 < D := by linarith
  obtain ⟨hδ_half, -⟩ := deltaCompress_mem_Ioo hk hD
  have hδ_pos : 0 < δ := by linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  -- Note `e / k < 1` because `e < 2.72 < 3 ≤ k`
  have he_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he_div_k_lt : Real.exp 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (he_lt_three.trans_le hkR)
  have he_div_k_pos : 0 < Real.exp 1 / (k : ℝ) := div_pos (Real.exp_pos 1) hk_pos
  -- As `n → ∞`:
  -- (A) `⌊n ^ δ⌋₊ ≥ 2` and `(n ^ δ / 2) ≤ ⌊n ^ δ⌋₊` and `n ^ δ ≤ 2 * ⌊n ^ δ⌋₊`, wait: even tighter:
  --     `(t : ℝ) / (n : ℝ) ^ δ → 1`, so `(2 : ℝ) ^ (D / t) * (e / k) ^ (D * k) * (n ^ δ / t) ^ (D *
  -- k - 1) < 1`!
  -- Let's construct an explicit `N₀` without limits!
  -- Since `e / k ≤ e / 3 ≤ 2.72 / 3 = 68 / 75 < 1`, choose `M_t ≥ 2` such that:
  --   `1 - 1 / M_t` makes `(M_t / (M_t - 1)) ^ (D * k - 1) * 2 ^ (D / (M_t - 1)) * (e / k) ^ (D *
  -- k) ≤ 1`!
  -- Even simpler with `Filter.Tendsto`!
  have htend_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have htend_gap : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1mδ_pos).comp tendsto_natCast_atTop_atTop
  -- Ratio `⌊n ^ δ⌋₊ / n ^ δ → 1`
  have htend_ratio :
      Filter.Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ δ⌋₊ : ℝ) / (n : ℝ) ^ δ) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) ^ δ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub htend_rpow.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [htend_rpow.eventually_gt_atTop 0] with n hn
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ δ)
      rw [le_div_iff₀ hn, sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
      linarith
    · filter_upwards [htend_rpow.eventually_gt_atTop 0] with n hn
      exact (div_le_one hn).mpr (Nat.floor_le hn.le)
  -- Consider `φ n := (2 : ℝ) ^ (D / (⌊(n : ℝ) ^ δ⌋₊ : ℝ)) * (Real.exp 1 / k) ^ (D * k) *
  --                  (((⌊(n : ℝ) ^ δ⌋₊ : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * k - 1)`
  -- As `n → ∞`, `φ n → 2 ^ 0 * (e / k) ^ (D * k) * 1 ^ (D * k - 1) = (e / k) ^ (D * k) < 1`!
  have hlim_lt_one : (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) < 1 :=
    Real.rpow_lt_one he_div_k_pos.le he_div_k_lt (mul_pos hD_pos hk_pos)
  have htend_t : Filter.Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ δ⌋₊ : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ δ)])
      (htend_rpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have htend_two_div :
      Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (D / (⌊(n : ℝ) ^ δ⌋₊ : ℝ))) Filter.atTop (nhds 1) := by
    have hdiv0 : Filter.Tendsto (fun n : ℕ ↦ D / (⌊(n : ℝ) ^ δ⌋₊ : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop htend_t
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.tendsto.comp hdiv0
  have htend_inv_rpow :
      Filter.Tendsto
        (fun n : ℕ ↦ (((⌊(n : ℝ) ^ δ⌋₊ : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1))
        Filter.atTop (nhds 1) := by
    have hinv1 :
        Filter.Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) / (n : ℝ) ^ δ)⁻¹)
          Filter.atTop (nhds 1) := by
      simpa only [inv_one] using htend_ratio.inv₀ one_ne_zero
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (D * (k : ℝ) - 1)) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hinv1
  have htend_phi :
      Filter.Tendsto
        (fun n : ℕ ↦
          (2 : ℝ) ^ (D / (⌊(n : ℝ) ^ δ⌋₊ : ℝ)) *
            (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
            (((⌊(n : ℝ) ^ δ⌋₊ : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1))
        Filter.atTop (nhds ((Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)))) := by
    simpa using (htend_two_div.mul tendsto_const_nhds).mul htend_inv_rpow
  have hev_phi := htend_phi.eventually (gt_mem_nhds hlim_lt_one)
  have hev_t1 := htend_rpow.eventually_ge_atTop 2
  have hev_3k := htend_gap.eventually_gt_atTop (3 * (k : ℝ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_t1.and (hev_3k.and hev_phi))
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  obtain ⟨ht_ge2, hgap_gt, hphi_lt⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set t : ℕ := ⌊(n : ℝ) ^ δ⌋₊
  have ht1 : 1 ≤ t := by
    have : 2 ≤ t := Nat.le_floor ht_ge2
    omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have ht_le_nd : (t : ℝ) ≤ (n : ℝ) ^ δ := Nat.floor_le (by positivity)
  have h3kt_lt : 3 * (k * t) < n := by
    have hmul : 3 * (k : ℝ) * (t : ℝ) ≤ 3 * (k : ℝ) * (n : ℝ) ^ δ := by gcongr
    have hnd_mul : (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
      exact Real.rpow_one (n : ℝ)
    have hlt_real : 3 * (k : ℝ) * (n : ℝ) ^ δ < (n : ℝ) := by
      calc
        3 * (k : ℝ) * (n : ℝ) ^ δ
            < (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ :=
              mul_lt_mul_of_pos_right hgap_gt (Real.rpow_pos_of_pos hn_pos δ)
        _ = (n : ℝ) := by rw [mul_comm, hnd_mul]
    have hcomb : ((3 * (k * t) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcomb
  refine ⟨ht1, h3kt_lt, fun b hb ↦ ?_⟩
  -- First inequality: `|B_≤(n, kt)| ^ D < (2 ^ (kt log_2(e n / kt) + 1)) ^ D`
  have hkt_ge1 : 1 ≤ k * t := Nat.mul_pos (by omega) ht1
  have hball_lt :=
    card_hammingBallLe_lt_two_rpow hkt_ge1 h3kt_lt
  have hball_pos : (0 : ℝ) ≤ ((hammingBallLe n (k * t)).card : ℝ) := Nat.cast_nonneg _
  have hineq1 :
      ((hammingBallLe n (k * t)).card : ℝ) ^ D <
        ((2 : ℝ) ^ ((k * t : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (k * t : ℝ)) + 1)) ^ D := by
    exact Real.rpow_lt_rpow hball_pos (by simpa [Nat.cast_mul] using hball_lt) hD_pos
  -- Second inequality: `(2 ^ (kt log_2(e n / kt) + 1)) ^ D < |B_reg(m, t)| = b ^ t`
  refine ⟨hineq1, ?_⟩
  rw [card_regularHammingBall_eq_pow, Nat.cast_pow]
  have hb_pos_real : 0 < (b : ℝ) := by
    have hm_pos : 0 < mCompress n k D δ := by
      rw [mCompress_eq]
      exact Real.rpow_pos_of_pos hn_pos _
    have htb_pos : 0 < ((t * b : ℕ) : ℝ) := hm_pos.trans hb
    rw [Nat.cast_mul] at htb_pos
    exact pos_of_mul_pos_right htb_pos ht_pos.le
  -- Rewrite LHS as `((2 : ℝ) ^ (D / t) * ((Real.exp 1 * n / (k * t)) ^ (D * k))) ^ t`
  have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ)) := by positivity
  have hlhs_eq :
      ((2 : ℝ) ^ (((k : ℝ) * (t : ℝ)) *
        Real.logb 2 (Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ))) + 1)) ^ D =
      ((2 : ℝ) ^ (D / (t : ℝ)) *
        (Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ))) ^ (D * (k : ℝ))) ^ (t : ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ D ht_pos.ne',
      ← Real.rpow_mul hbase_pos.le]
    have hpow2 :
        (Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ))) ^ (D * (k : ℝ) * (t : ℝ)) =
          (2 : ℝ) ^ ((D * (k : ℝ) * (t : ℝ)) *
            Real.logb 2 (Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ)))) := by
      conv_lhs =>
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hbase_pos]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [show (k * t : ℝ) = (k : ℝ) * (t : ℝ) by ring, hlhs_eq, ← Real.rpow_natCast (b : ℝ) t]
  refine Real.rpow_lt_rpow (by positivity) ?_ ht_pos
  -- Need `(2 : ℝ) ^ (D / t) * (e * n / (k * t)) ^ (D * k) < b`, i.e. `t * ... < t * b`!
  rw [← mul_lt_mul_iff_right₀ ht_pos]
  have hnd_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have hfactor :
      (t : ℝ) * ((2 : ℝ) ^ (D / (t : ℝ)) *
        (Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ))) ^ (D * (k : ℝ))) =
      ((2 : ℝ) ^ (D / (t : ℝ)) *
        (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
        (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1)) * mCompress n k D δ := by
    have hrw1 :
        Real.exp 1 * (n : ℝ) / ((k : ℝ) * (t : ℝ)) =
          (Real.exp 1 / (k : ℝ)) * ((n : ℝ) / (t : ℝ)) := by ring
    rw [hrw1, Real.mul_rpow he_div_k_pos.le (by positivity),
      div_eq_mul_inv (n : ℝ) (t : ℝ), Real.mul_rpow hn_pos.le (by positivity)]
    have ht_comb :
        (t : ℝ) * ((t : ℝ)⁻¹) ^ (D * (k : ℝ)) = ((t : ℝ)⁻¹) ^ (D * (k : ℝ) - 1) := by
      have h1 : (t : ℝ) = ((t : ℝ)⁻¹) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, inv_inv]
      conv_lhs => enter [1]; rw [h1]
      rw [← Real.rpow_add (inv_pos.mpr ht_pos)]
      congr 1
      ring
    have hinv_split :
        ((t : ℝ)⁻¹) ^ (D * (k : ℝ) - 1) =
          (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1) *
            (((n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [ht_pos.ne', hnd_pos.ne']
    have hm_split :
        (n : ℝ) ^ (D * (k : ℝ)) * (((n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1) =
          mCompress n k D δ := by
      rw [Real.inv_rpow hnd_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos, mCompress_eq]
      congr 1
      ring
    calc
      (t : ℝ) * ((2 : ℝ) ^ (D / (t : ℝ)) *
          ((Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
            ((n : ℝ) ^ (D * (k : ℝ)) * ((t : ℝ)⁻¹) ^ (D * (k : ℝ)))))
          = (2 : ℝ) ^ (D / (t : ℝ)) * (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
              (n : ℝ) ^ (D * (k : ℝ)) * ((t : ℝ) * ((t : ℝ)⁻¹) ^ (D * (k : ℝ))) := by ring
      _ = (2 : ℝ) ^ (D / (t : ℝ)) * (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
            (n : ℝ) ^ (D * (k : ℝ)) * (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1) *
            (((n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1) := by
            rw [ht_comb, hinv_split]
            ring
      _ = ((2 : ℝ) ^ (D / (t : ℝ)) * (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
            (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1)) *
            ((n : ℝ) ^ (D * (k : ℝ)) * (((n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1)) := by ring
      _ = ((2 : ℝ) ^ (D / (t : ℝ)) * (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
            (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1)) * mCompress n k D δ := by
            rw [hm_split]
  rw [hfactor]
  have hm_pos : 0 < mCompress n k D δ := by
    rw [mCompress_eq]
    exact Real.rpow_pos_of_pos hn_pos _
  have hlt1 :
      ((2 : ℝ) ^ (D / (t : ℝ)) * (Real.exp 1 / (k : ℝ)) ^ (D * (k : ℝ)) *
        (((t : ℝ) / (n : ℝ) ^ δ)⁻¹) ^ (D * (k : ℝ) - 1)) * mCompress n k D δ <
      1 * mCompress n k D δ :=
    mul_lt_mul_of_pos_right hphi_lt hm_pos
  have hcast : ((t * b : ℕ) : ℝ) = (t : ℝ) * (b : ℝ) := Nat.cast_mul t b
  linarith

/-- **Overlap between AK19 (`1 < c < k / 4`) and the Compression Regime (`4-assumption.tex:57`)**:
for every even $k \ge 6$ and any constant compression factor $D > 1$, there exist parameters
$c \in (1, k / 4)$ and $\delta \in (\delta_{\mathrm{compress}}(k, D), 1)$ such that the compression
sample exponent satisfies $1 + (D k - 1)(1 - \delta) < c < k / 4$, so $m(n) = \lfloor n^c \rfloor$
eventually satisfies $m_{\mathrm{compress}}(n, k, D, \delta) < m(n)$ while lying inside AK19's
parameter range. -/
theorem ak19_compression_regime_overlap {k : ℕ} (_hk_even : Even k) (hk6 : 6 ≤ k)
    {D : ℝ} (hD : 1 < D) :
    ∃ c δ : ℝ,
      1 < c ∧ c < (k : ℝ) / 4 ∧
      deltaCompress k D < δ ∧ δ < 1 ∧
      1 + (D * (k : ℝ) - 1) * (1 - δ) < c := by
  have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
  have hden_pos : 0 < D * (k : ℝ) - 1 := by nlinarith
  let c : ℝ := (1 + (k : ℝ) / 4) / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hck : c < (k : ℝ) / 4 := by dsimp [c]; linarith
  let δ : ℝ := 1 - (c - 1) / (2 * (D * (k : ℝ) - 1))
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    have : 0 < (c - 1) / (2 * (D * (k : ℝ) - 1)) := div_pos (by linarith) (by linarith)
    linarith
  have hδ_gt : deltaCompress k D < δ := by
    rw [deltaCompress_eq]
    dsimp [δ]
    have hnum : (c - 1) / 2 < (k : ℝ) / 2 - 1 := by dsimp [c]; linarith
    have hdiv : (c - 1) / (2 * (D * (k : ℝ) - 1)) < ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1) := by
      rw [div_mul_eq_div_div]
      exact div_lt_div_of_pos_right hnum hden_pos
    linarith
  have hexp : 1 + (D * (k : ℝ) - 1) * (1 - δ) < c := by
    have hprod : (D * (k : ℝ) - 1) * (1 - δ) = (c - 1) / 2 := by
      dsimp [δ]
      field_simp [hden_pos.ne']
      ring
    linarith
  exact ⟨c, δ, hc1, hck, hδ_gt, hδ_lt1, hexp⟩

/-- **Concrete Intro Parameter Verification (`1-intro.tex:83`)**: at sparsity $k = 6$ (note
$k / 4 = 3 / 2$, whereas for $m = n^2$ at $k = 6$ one has $\delta_{\mathrm{compress}}(6, 2) =
9 / 11$ and at $m = n^{c}$ with $k = 10, c = 2 < 10 / 4$ both AK19 and $m = n^2$, $D = 2$ hold;
at $k = 6, D = 2, \delta = 10 / 11$, we verify $\delta_{\mathrm{compress}}(6, 2) = 9 / 11 <
10 / 11 < 1$ and $1 + (2 \cdot 6 - 1)(1 - 10 / 11) = 2$, matching `1-intro.tex:83`!). -/
theorem intro_concrete_params_k6 :
    deltaCompress 6 2 = 9 / 11 ∧
    deltaCompress 6 2 < 10 / 11 ∧
    1 + ((2 : ℝ) * 6 - 1) * (1 - (10 / 11 : ℝ)) = 2 := by
  rw [deltaCompress_eq]
  norm_num

end Papers.arxiv_2402_03633
