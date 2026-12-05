module

public import Papers.arxiv_2408_01913.ScaleBlocks
public import Papers.arxiv_2408_01913.Step1Base
public import Papers.arxiv_2408_01913.Step1Induction
public import Papers.arxiv_2408_01913.Step23Theorems

/-!
# Main Multiscale Induction (`theorem_ind`) and Quantitative Green's Function Bounds (`theorem_ge`)

Assembles the complete multiscale induction of Section 4 (`Theorem 4.2` / `\ref{ind}`) and the
headline quantitative Green's function estimate (`Theorem 1.1` / `\ref{ge}`) of Yunfeng Shi and Li
Wen, *Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law long-range
hopping* (`arXiv:2408.01913v1`, *Advances in Mathematics* 2025, CC0 1.0).

## Main declarations

- `theorem_ind`: multiscale induction constructing an infinite `ScaleHierarchy d` satisfying
  `SatisfiesPAtScale` (`(a)_s` through `(f)_s`) at every scale `s ≥ 1`, uniformly over all
  Diophantine frequencies `ω`, hopping kernels `φ` with `‖W_φ‖_{α₁ + α₀} ≤ W_norm`, couplings
  `‖ε‖ ≤ ε₀`, and energies `E = v θ₀ ∈ v '' complexStrip (R / 2)`.
- `theorem_ge`: quantitative Green's function estimates at every scale `s : ℕ` (`s = 0` and
  `s ≥ 1`) on every `s`-good set `Λ`, together with the enlarged-set corollary (`\eqref{tl}`)
  constructing `Λtilde` within distance `50 * N_s ^ 5` of `Λ`.
- `errata_s0_zetaSeq_zero_counterexample`: compiling intended-domain counterexample on
  `(amoPotential, amoOmega, amoHopping 5005)` showing that `zetaSeq H 0 = 0`, so the unadjusted
  `s = 0` bound `(zetaSeq H 0) ^ α * δ₀ ^ (-14 / 3)` vanishes for `α > 0` while
  `sobolevNorm α (greenOp {0} T) = 1 > 0` (repaired by `max 1 (zetaSeq H s) ^ α` in `theorem_ge`).

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1 (Theorem `\ref{ge}`,
`\eqref{pwdec}`, `\eqref{tl}`, lines 215–252) and Section 4 (Theorem `\ref{ind}`, lines 779–784).

## Formalization notes

1. In Theorem `\ref{ge}` (lines 226 and 230), the `s = 0` block template is `{0}` with diameter
   `ζ_0 = 0`, so the unadjusted formula `ζ_0 ^ α * δ_0 ^ (-14 / 3)` vanishes for every `α > 0`;
   `theorem_ge` uses `max 1 (zetaSeq H s) ^ α` (which agrees identically with `zetaSeq H s ^ α`
   for every `s ≥ 1`), and `errata_s0_zetaSeq_zero_counterexample` witnesses the `s = 0` failure on
   the concrete `d = 1` cosine/power-law model.
2. As documented in `ScaleBlocks.lean`, `theorem_ge` retains the `max 1` floor on
   `goodResonantSup` for the `0`-Sobolev estimate when no enlarged block `Ω̃_k^s` lies inside `Λ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section MainGreenSection

variable {d : ℕ}

private lemma zeroGoodConst_mono {α β : ℝ} (h : α ≤ β) :
    zeroGoodConst α ≤ zeroGoodConst β := by
  rw [zeroGoodConst_def, zeroGoodConst_def]
  exact ENNReal.toReal_mono (pertConst_lt_top β).ne (pertConst_mono h)

private lemma exists_eps_zeroGood_strict_bounds {γ κ₁ α₁ α₀ W_norm : ℝ}
    (hγ : 0 < γ) (hκ₁ : 0 < κ₁) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound →
      deltaSeq γ ε₀ 0 < min γ (1 / 64) ∧
      2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2 ∧
      zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 <
        (deltaSeq γ ε₀ 0) ^ (-(32 : ℝ) / 15) ∧
      2 * κ₁⁻¹ < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) := by
  let W1 : ℝ := max W_norm 1
  have hW1_pos : 0 < W1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_sm : ℝ := 4 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W1
  let C_zg : ℝ := max (2 * κ₁⁻¹) (zeroGoodConst (α₁ + α₀) * κ₁⁻¹)
  have hCsm_pos : 0 < C_sm := mul_pos (mul_pos (mul_pos (by norm_num)
    (tameConst_pos (n := 2) (by omega) (α₁ + α₀))) (inv_pos.mpr hκ₁)) hW1_pos
  have hCzg_pos : 0 < C_zg := lt_of_lt_of_le (mul_pos zero_lt_two (inv_pos.mpr hκ₁))
    (le_max_left _ _)
  let c₀ : ℝ := min (min γ (1 / 64) / 2)
    (min ((C_sm + 1) ^ (-(1 : ℝ) / 28)) ((C_zg + 1) ^ (-(15 : ℝ) / 2)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity)
    (lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _))
  refine ⟨c₀ ^ (30 : ℕ), pow_pos hc₀_pos 30, fun ε₀ hε₀ hle ↦ ?_⟩
  have hd0_pos : 0 < deltaSeq γ ε₀ 0 := deltaSeq_pos hγ hε₀ 0
  have hd0_le : deltaSeq γ ε₀ 0 ≤ c₀ := by
    rw [deltaSeq_zero]
    calc ε₀ ^ ((1 : ℝ) / 30) ≤ (c₀ ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) :=
          Real.rpow_le_rpow hε₀.le hle (by positivity)
      _ = c₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc₀_pos.le]; norm_num
  have hd0_min : deltaSeq γ ε₀ 0 < min γ (1 / 64) :=
    (hd0_le.trans (min_le_left _ _)).trans_lt
      (by linarith [lt_min hγ (by norm_num : (0 : ℝ) < 1 / 64)])
  have hd0_sm : C_sm * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) < 1 := by
    have hd_lt : deltaSeq γ ε₀ 0 ≤ (C_sm + 1) ^ (-(1 : ℝ) / 28) :=
      hd0_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpow : (deltaSeq γ ε₀ 0) ^ (28 : ℝ) ≤ (C_sm + 1)⁻¹ := by
      calc (deltaSeq γ ε₀ 0) ^ (28 : ℝ)
          ≤ ((C_sm + 1) ^ (-(1 : ℝ) / 28)) ^ (28 : ℝ) :=
            Real.rpow_le_rpow hd0_pos.le hd_lt (by norm_num)
        _ = (C_sm + 1)⁻¹ := by
            rw [← Real.rpow_mul (by linarith), show -(1 : ℝ) / 28 * 28 = -1 by norm_num,
              Real.rpow_neg_one]
    calc C_sm * (deltaSeq γ ε₀ 0) ^ (28 : ℝ)
        ≤ C_sm * (C_sm + 1)⁻¹ := mul_le_mul_of_nonneg_left hpow hCsm_pos.le
      _ < (C_sm + 1) * (C_sm + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr (by linarith))
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hd0_zg : C_zg * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 15) < 1 := by
    have hd_lt : deltaSeq γ ε₀ 0 ≤ (C_zg + 1) ^ (-(15 : ℝ) / 2) :=
      hd0_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpow : (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 15) ≤ (C_zg + 1)⁻¹ := by
      calc (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 15)
          ≤ ((C_zg + 1) ^ (-(15 : ℝ) / 2)) ^ ((2 : ℝ) / 15) :=
            Real.rpow_le_rpow hd0_pos.le hd_lt (by norm_num)
        _ = (C_zg + 1)⁻¹ := by
            rw [← Real.rpow_mul (by linarith), show -(15 : ℝ) / 2 * ((2 : ℝ) / 15) = -1 by norm_num,
              Real.rpow_neg_one]
    calc C_zg * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 15)
        ≤ C_zg * (C_zg + 1)⁻¹ := mul_le_mul_of_nonneg_left hpow hCzg_pos.le
      _ < (C_zg + 1) * (C_zg + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr (by linarith))
      _ = 1 := mul_inv_cancel₀ (by linarith)
  refine ⟨hd0_min, ?_, ?_⟩
  · have hW_le : W_norm ≤ W1 := le_max_left _ _
    have hpre : 2 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W_norm ≤ C_sm / 2 := by
      have ht := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
      have hmul := mul_le_mul_of_nonneg_left hW_le
        (mul_nonneg (mul_nonneg zero_le_two ht) (inv_nonneg.mpr hκ₁.le))
      dsimp only [C_sm]; linarith
    calc 2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm
        = (2 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W_norm) * (ε₀ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) := by ring
      _ = (2 * tameConst 2 (α₁ + α₀) * κ₁⁻¹ * W_norm) * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) := by
          rw [eps0_mul_delta0_inv_sq hγ hε₀]
      _ ≤ (C_sm / 2) * (deltaSeq γ ε₀ 0) ^ (28 : ℝ) :=
          mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg hd0_pos.le _)
      _ ≤ 1 / 2 := by linarith
  · have hneg2 : (deltaSeq γ ε₀ 0)⁻¹ ^ 2 = (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
      rw [inv_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd0_pos.le,
        Real.rpow_natCast]
    have hlt_inv : C_zg < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) := by
      have hmul := mul_lt_mul_of_pos_right hd0_zg (Real.rpow_pos_of_pos hd0_pos (-(2 : ℝ) / 15))
      rwa [mul_assoc, ← Real.rpow_add hd0_pos, show (2 : ℝ) / 15 + -(2 : ℝ) / 15 = 0 by norm_num,
        Real.rpow_zero, mul_one, one_mul] at hmul
    refine ⟨?_, (le_max_left _ _).trans_lt hlt_inv⟩
    calc zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2
        ≤ C_zg * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 :=
          mul_lt_mul_of_pos_right hlt_inv (sq_pos_of_pos (inv_pos.mpr hd0_pos))
      _ = (deltaSeq γ ε₀ 0) ^ (-(32 : ℝ) / 15) := by
          rw [hneg2, ← Real.rpow_add hd0_pos]; congr 1; norm_num

private lemma sobolevNorm_zero_greenOp_zeroGood_sup_lt {R κ₁ κ₂ γ ε₀ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ₀ : ℂ}
    (hθ₀ : θ₀ ∈ complexStrip (R / 2)) (hd0_pos : 0 < deltaSeq γ ε₀ 0) (hW0 : 0 ≤ W_norm)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hsmall0 : 2 * tameConst 2 0 * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2)
    (h2k_lt : 2 * κ₁⁻¹ < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15))
    {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {θ : ℝ} {Λ : Finset (Fin d → ℤ)}
    (hgood : IsGoodAtScale H ω γ ε₀ 0 θ Λ) :
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (v θ₀))) <
      ENNReal.ofReal ((deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) *
        max 1 (goodResonantSup H ω θ 0 Λ)) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, _, hper, _, hbound⟩
  let M : ℝ := goodResonantSup H ω θ 0 Λ
  have hM_nn : 0 ≤ M := goodResonantSup_nonneg H ω θ 0 Λ
  have hM_le : M ≤ (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by
    refine goodResonantSup_le (sq_nonneg _) fun k hk hsub ↦ ?_
    have hnot := hgood.2 k hk hsub
    simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hk, true_and, not_or,
      not_lt] at hnot
    rw [sq]
    exact mul_le_mul (inv_anti₀ hd0_pos hnot.2) (inv_anti₀ hd0_pos hnot.1)
      (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr hd0_pos.le)
  have hstrip_sub : complexStrip (R / 2) ⊆ complexStrip R := complexStrip_mono (by linarith)
  have hθn_mem (n : Fin d → ℤ) : (θ : ℂ) + (dotOmega n ω : ℂ) ∈ complexStrip R := by
    rw [← Complex.ofReal_add]; exact ofReal_mem_complexStrip hR.le _
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hv.continuousOn (hθn_mem n)⟩
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ)) - v θ₀
  have hfbdd : BddAbove (Set.range fun n ↦ ‖f n‖) := bddAbove_potential_sub_const (v θ₀) hvbdd
  have hf_bound {n : Fin d → ℤ} (hn : n ∈ Λ) : 0 < ‖f n‖ ∧ ‖f n‖⁻¹ ≤ κ₁⁻¹ * M := by
    have hnP : intToReal n ∈ H.P_set θ 0 := by
      rw [H.P_set_zero_eq]; exact intToReal_mem_shiftedLattice_zero n
    have hnSub : omegaTildeBlock H 0 (intToReal n) ⊆ Λ := by
      rw [omegaTildeBlock_zero_intToReal]; exact Finset.singleton_subset_iff.mpr hn
    have hnot := hgood.2 (intToReal n) hnP hnSub
    simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hnP, true_and, not_or,
      not_lt] at hnot
    simp only [intToReal_def, realDotOmega_intCast, Complex.ofReal_add, hH0] at hnot
    have hsup := le_goodResonantSup_of_isGoodAtScale hgood hd0_pos hnP hnSub
    simp only [intToReal_def, realDotOmega_intCast, Complex.ofReal_add, hH0] at hsup
    have hm_pos : 0 < torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) - θ₀) :=
      lt_of_lt_of_le hd0_pos hnot.2
    have hp_pos : 0 < torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) + θ₀) :=
      lt_of_lt_of_le hd0_pos hnot.1
    have hlow := (hbound ((θ : ℂ) + (dotOmega n ω : ℂ)) (hθn_mem n) θ₀ (hstrip_sub hθ₀)).1
    have hf_pos : 0 < ‖f n‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨hf_pos, ?_⟩
    calc ‖f n‖⁻¹
        ≤ (κ₁ * torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) - θ₀) *
            torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) + θ₀))⁻¹ :=
          inv_anti₀ (by positivity) hlow
      _ = κ₁⁻¹ * ((torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) - θ₀))⁻¹ *
            (torusComplexNorm ((θ : ℂ) + (dotOmega n ω : ℂ) + θ₀))⁻¹) := by
          rw [mul_assoc, mul_inv, mul_inv]
      _ ≤ κ₁⁻¹ * M := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hκ₁.le)
  let g : (Fin d → ℤ) → ℂ := Set.indicator (Λ : Set (Fin d → ℤ)) fun n ↦ (f n)⁻¹
  have hg_norm (n : Fin d → ℤ) : ‖g n‖ ≤ κ₁⁻¹ * M := by
    by_cases hn : n ∈ Λ
    · simp only [g, Set.indicator_of_mem (Finset.mem_coe.mpr hn), norm_inv]
      exact (hf_bound hn).2
    · simp only [g, Set.indicator_of_notMem (mt Finset.mem_coe.mp hn), norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hκ₁.le) hM_nn
  have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) :=
    ⟨κ₁⁻¹ * M, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩
  let D : L2Op d := restrictSub (diagOp f) (Λ : Set (Fin d → ℤ))
  let Dinv : L2Op d := diagOp g
  let W : L2Op d := restrictSub (ε • hoppingOp φ) (Λ : Set (Fin d → ℤ))
  have hT_split :
      restrictSub (shiftedOp v ω φ ε (θ : ℂ) (v θ₀)) (Λ : Set (Fin d → ℤ)) = D + W := by
    rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε (θ : ℂ) (v θ₀) hvbdd]
    simp only [D, W, restrictSub_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      add_comm]
    rfl
  have hDinv_blk : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) Dinv := by
    refine inBlockOp_iff_opEntry.mpr fun m n hmn ↦ ?_
    rw [opEntry_diagOp hgbdd]
    by_cases heq : m = n
    · subst heq; rcases hmn with hm | hm <;> simp [g, hm]
    · simp [heq]
  have hDinv_D : Dinv ∘L D = restrictOp (Λ : Set (Fin d → ℤ)) := by
    refine ext_opEntry fun m n ↦ ?_
    rw [opEntry_comp, tsum_eq_single m (fun k hk ↦ by rw [opEntry_diagOp hgbdd]; simp [Ne.symm hk]),
      opEntry_diagOp hgbdd, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hm : m ∈ (Λ : Set (Fin d → ℤ))
    · have hfne : f m ≠ 0 := norm_pos_iff.mp (hf_bound (Finset.mem_coe.mp hm)).1
      dsimp only [g]
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      by_cases hmn : m = n
      · subst hmn; rw [Set.indicator_of_mem hm, opEntry_diagOp hfbdd]
        simp [inv_mul_cancel₀ hfne]
      · by_cases hn : n ∈ (Λ : Set (Fin d → ℤ))
        · rw [Set.indicator_of_mem hn, opEntry_diagOp hfbdd]; simp [hmn]
        · rw [Set.indicator_of_notMem hn]; simp [hmn]
    · dsimp only [g]; simp [hm]
  have hDinv_norm : sobolevNorm 0 Dinv ≤ ENNReal.ofReal (κ₁⁻¹ * M) := by
    rw [sobolevNorm_diagOp 0 hgbdd]
    exact iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hW_norm : sobolevNorm 0 W ≤ ENNReal.ofReal (‖ε‖ * W_norm) :=
    calc sobolevNorm 0 W ≤ sobolevNorm 0 (ε • hoppingOp φ) := sobolevNorm_restrictSub_le 0 _ _
      _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm 0 (hoppingOp φ) := sobolevNorm_smul 0 ε _
      _ ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal W_norm := by gcongr
      _ = ENNReal.ofReal (‖ε‖ * W_norm) := by
          rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  let K : L2Op d := Dinv ∘L W
  have hK_blk : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) K :=
    inBlockOp_comp hDinv_blk (inBlockOp_restrictSub _ _)
  have hK0 : sobolevNorm 0 K ≤ ENNReal.ofReal (1 / 2) := by
    have h1 : 1 ≤ tameConst 2 0 := one_le_tameConst (by omega) 0
    have hmul_le : κ₁⁻¹ * M * (‖ε‖ * W_norm) ≤ 1 / 2 := by
      have hεW : 0 ≤ ‖ε‖ * W_norm := mul_nonneg (norm_nonneg ε) hW0
      have h_le1 : κ₁⁻¹ * M * (‖ε‖ * W_norm) ≤
          κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * (‖ε‖ * W_norm) := by gcongr
      have : 0 ≤ ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm := by positivity
      nlinarith
    calc sobolevNorm 0 K ≤ sobolevNorm 0 Dinv * sobolevNorm 0 W := sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal (κ₁⁻¹ * M) * ENNReal.ofReal (‖ε‖ * W_norm) :=
          mul_le_mul' hDinv_norm hW_norm
      _ = ENNReal.ofReal (κ₁⁻¹ * M * (‖ε‖ * W_norm)) :=
          (ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hκ₁.le) hM_nn)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hmul_le
  obtain ⟨S, hS_blk, hS_L, _, hS0, _⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
  let G : L2Op d := S ∘L Dinv
  have hG_blk : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) G :=
    inBlockOp_comp hS_blk hDinv_blk
  have hG_L :
      G ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) (v θ₀)) (Λ : Set (Fin d → ℤ)) =
        restrictOp (Λ : Set (Fin d → ℤ)) := by
    rw [hT_split, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hDinv_D, hS_L]
  have hG_eq : greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (v θ₀)) = G :=
    (isInvertibleOn_of_leftInverse_finite
      (isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub _ _, hG_blk, hG_L⟩)).2
  have hg0_le :
      sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (v θ₀))) ≤
        ENNReal.ofReal (2 * κ₁⁻¹ * M) := by
    calc sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (v θ₀)))
        = sobolevNorm 0 (S ∘L Dinv) := by rw [hG_eq]
      _ ≤ sobolevNorm 0 S * sobolevNorm 0 Dinv := sobolevNorm_zero_comp_le S Dinv
      _ ≤ 2 * ENNReal.ofReal (κ₁⁻¹ * M) := mul_le_mul' hS0 hDinv_norm
      _ = ENNReal.ofReal (2 * κ₁⁻¹ * M) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hmax_pos : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hlt_real : 2 * κ₁⁻¹ * M < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) * max 1 M :=
    calc 2 * κ₁⁻¹ * M ≤ 2 * κ₁⁻¹ * max 1 M :=
          mul_le_mul_of_nonneg_left (le_max_right 1 M) (by positivity)
      _ < (deltaSeq γ ε₀ 0) ^ (-(2 : ℝ) / 15) * max 1 M :=
          mul_lt_mul_of_pos_right h2k_lt hmax_pos
  exact hg0_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (Real.rpow_pos_of_pos hd0_pos _) hmax_pos)).mpr hlt_real)


/-- **Theorem 4.2 (`\ref{ind}`)** — **Multiscale Green's function induction**:
under `1 ≤ d < α₀ < τ`, `2200 * τ < α₁`, `0 < γ`, cosine-type potential `v ∈ mathscr{V}_R`
(`IsCosineTypePotentialOn R κ₁ κ₂ v`), and hopping bound `W_norm ≥ 0`, there exists a uniform
smallness threshold `ε_bound > 0` such that for every `0 < ε₀ ≤ ε_bound`, every Diophantine
frequency `ω ∈ DC_{τ, γ}`, every hopping kernel `φ` with `φ ∈ ℓ¹(ℤ^d)` and
`sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm`, every coupling `‖ε‖ ≤ ε₀`, and
every `θ₀ ∈ complexStrip (R / 2)` with `E = v θ₀`, there exists an infinite multiscale hierarchy
`H : ScaleHierarchy d` with `H.θ_seq 0 = θ₀` satisfying Statement 4.1 (`SatisfiesPAtScale`,
properties `(a)_s` through `(f)_s`) at every scale `s ≥ 1`. -/
theorem theorem_ind {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      ∃ H : ScaleHierarchy d, H.θ_seq 0 = θ₀ ∧
        ∀ s ≥ 1, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ s := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hκ₁ : 0 < κ₁ := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.1
  obtain ⟨ε_geom, hεg, hGeom⟩ := exists_eps_geom_bounds hτ hγ
  obtain ⟨ε_base, hεb, hBase⟩ := exists_step1_base (d := d) hd hdα₀ hα₀ hα₁ hγ hv hW0
  obtain ⟨ε_ind, hεi, hInd⟩ := exists_step1_succ (d := d) hd hdα₀ hα₀ hα₁ hγ hv hW0
  obtain ⟨ε_e, hεe, hPropE⟩ := scalePropE_succ (d := d) hv hd hdα₀ hα₀ hα₁ hγ hκ₁ hW0
  refine ⟨min (min ε_geom ε_base) (min ε_ind ε_e), by positivity, ?_⟩
  intro ω φ ε E θ₀ ε₀ hω hφ hW hε₀ hle hε hθ₀ hE
  have hle_g : ε₀ ≤ ε_geom := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_b : ε₀ ≤ ε_base := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_i : ε₀ ≤ ε_ind := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_e : ε₀ ≤ ε_e := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hδ0, hN_grow, hDio_sep⟩ := hGeom ε₀ hε₀ hle_g
  refine exists_scaleHierarchy_of_step fun s H hH0 hPrev ↦ ?_
  obtain ⟨l_s, B_n, Bt_n, A_n, P_n, hA_c1, hA_c2, hInact, hABC⟩ :=
    exists_next_scale_blocks hd hτ hγ hε₀ hω hδ0 hN_grow hDio_sep
      (fun t ht ↦ ⟨(hPrev t ht).propA, (hPrev t ht).propB, (hPrev t ht).propC⟩)
      (fun hs1 ↦ (hPrev s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩)).propF)
  have hStepDF : ∃ θ_n : ℂ,
      let H' := H.updateAt s θ_n l_s B_n Bt_n A_n P_n
      ScalePropD H' R v ω φ ε E γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · obtain ⟨θ₁, hD₁, hF₁, _⟩ :=
        hBase hε₀ hle_b hω hφ hW hε hθ₀ hE hH0 hA_c1 hA_c2 hInact hABC
      exact ⟨θ₁, hD₁, hF₁⟩
    · exact hInd hε₀ hle_i hω hφ hW hε hθ₀ hE hs_pos hH0 hPrev hA_c1 hA_c2 hInact hABC
  obtain ⟨θ_n, hD, hF⟩ := hStepDF
  let H' := H.updateAt s θ_n l_s B_n Bt_n A_n P_n
  have hag := H.agreesUpTo_updateAt s θ_n l_s B_n Bt_n A_n P_n
  have hH'0 : H'.θ_seq 0 = θ₀ := (hag.θ_eq 0 (Nat.zero_le s)).symm.trans hH0
  have hPrev' : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H' R v ω φ ε E τ γ ε₀ α₁ t :=
    fun t ht ↦ (SatisfiesPAtScale.congr (Finset.mem_Icc.mp ht).2 hag).mp (hPrev t ht)
  obtain ⟨hA, hB, hC⟩ := hABC θ_n
  have hE_s1 : ScalePropE H' v ω φ ε E γ ε₀ α₁ (s + 1) :=
    hPropE hω hW hε₀ hle_e hε hθ₀ hE hH'0 hPrev' hA hB hC hD
  exact ⟨θ_n, l_s, B_n, Bt_n, A_n, P_n, ⟨Nat.succ_pos s, hA, hB, hC, hD, hE_s1, hF⟩⟩

/-- **Theorem 1.1 (`\ref{ge}`)** — **Quantitative Green's function estimates**:
under `1 ≤ d < α₀ < τ`, `2200 * τ < α₁`, `0 < γ`, cosine-type potential `v ∈ mathscr{V}_R`, and
hopping bound `W_norm ≥ 0`, there exists `ε_bound > 0` such that for every `0 < ε₀ ≤ ε_bound`,
`ω ∈ DC_{τ, γ}`, `φ ∈ ℓ¹(ℤ^d)` with `sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm`,
`‖ε‖ ≤ ε₀`, and `E = v θ₀` (`θ₀ ∈ complexStrip (R / 2)`), there exists an infinite multiscale
hierarchy `H : ScaleHierarchy d` (`H.θ_seq 0 = θ₀`, satisfying `SatisfiesPAtScale` for all `s ≥ 1`)
such that at every scale `s : ℕ` (`s = 0` and `s ≥ 1`) and every real phase `θ : ℝ`:
1. Every `s`-good finite set `Λ ⊂ ℤ^d` is invertible for `shiftedOp v ω φ ε (θ : ℂ) E`, with
   `0`-Sobolev Green's function bound `< δ_s^(-2/15) * max 1 (goodResonantSup H ω θ s Λ)` and
   `< δ_s^(-32/15)` (for all `s : ℕ`), and `α`-Sobolev bound
   `< (max 1 (zetaSeq H s)) ^ α * δ_s^(-14/3)` for all `α ∈ (0, α₁]` (note `max 1 (zetaSeq H s) =
   zetaSeq H s` for all `s ≥ 1`).
2. (`\eqref{tl}`) Every finite `Λ ⊂ ℤ^d` admits an enlargement `Λtilde ⊇ Λ` within distance
   `50 * N_s^5` of `Λ` such that whenever `min_{±} ‖θ + k · ω ± θ_s‖_𝕋 ≥ δ_s` for all
   `k ∈ halfIntNeighborhood Λtilde`, `Λtilde` is `s`-good and satisfies the `0`- and `α`-Sobolev
   Green's function estimates above. -/
theorem theorem_ge {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      ∃ H : ScaleHierarchy d, H.θ_seq 0 = θ₀ ∧
        (∀ s ≥ 1, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ s) ∧
        (∀ s ≥ 1, 1 ≤ zetaSeq H s) ∧
        (∀ (s : ℕ) (θ : ℝ) (Λ : Finset (Fin d → ℤ)), IsGoodAtScale H ω γ ε₀ s θ Λ →
          IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
          sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) *
              max 1 (goodResonantSup H ω θ s Λ)) ∧
          sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15)) ∧
          ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
            sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
              ENNReal.ofReal ((max 1 (zetaSeq H s)) ^ α *
                (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3))) ∧
        (∀ (s : ℕ) (θ : ℝ) (Λ : Finset (Fin d → ℤ)),
          ∃ Λtilde : Finset (Fin d → ℤ), Λ ⊆ Λtilde ∧
            (∀ x ∈ Λtilde, ∃ y ∈ Λ, ‖x - y‖ ≤ 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ∧
            ((∀ k ∈ halfIntNeighborhood Λtilde,
              deltaSeq γ ε₀ s ≤ min
                (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
                (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))) →
              IsGoodAtScale H ω γ ε₀ s θ Λtilde ∧
              IsInvertibleOn (Λtilde : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
              sobolevNorm 0 (greenOp (Λtilde : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
                ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15)) ∧
              ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
                sobolevNorm α (greenOp (Λtilde : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
                  ENNReal.ofReal ((max 1 (zetaSeq H s)) ^ α *
                    (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)))) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hR : 0 < R := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1
  have hκ₁ : 0 < κ₁ := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.1
  obtain ⟨ε_ind, hεi, hInd⟩ := theorem_ind (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_geom, hεg, hGeom⟩ := exists_eps_geom_bounds hτ hγ
  obtain ⟨ε_zg, hεz, hZG⟩ :=
    exists_eps_zeroGood_strict_bounds (γ := γ) (κ₁ := κ₁) (α₁ := α₁) (α₀ := α₀) (W_norm := W_norm)
      hγ hκ₁
  refine ⟨min ε_ind (min ε_geom ε_zg), by positivity, ?_⟩
  intro ω φ ε E θ₀ ε₀ hω hφ hW hε₀ hle hε hθ₀ hE
  have hle_i : ε₀ ≤ ε_ind := hle.trans (min_le_left _ _)
  have hle_g : ε₀ ≤ ε_geom := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_z : ε₀ ≤ ε_zg := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨H, hH0, hP⟩ := hInd hω hφ hW hε₀ hle_i hε hθ₀ hE
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε₀ hε₀ hle_g
  obtain ⟨_, hzg_sm, hzg_lt, h2k_lt⟩ := hZG ε₀ hε₀ hle_z
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hd0_pos : 0 < deltaSeq γ ε₀ 0 := deltaSeq_pos hγ hε₀ 0
  have hd0_lt1 : deltaSeq γ ε₀ 0 < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 0
  have hζ_ge1 : ∀ s ≥ 1, 1 ≤ zetaSeq H s := fun s hs ↦
    (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow hs (hP s hs).propA).2.1
  have hgood_all : ∀ (s : ℕ) (θ : ℝ) (Λ : Finset (Fin d → ℤ)), IsGoodAtScale H ω γ ε₀ s θ Λ →
      IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
      sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) *
          max 1 (goodResonantSup H ω θ s Λ)) ∧
      sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15)) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((max 1 (zetaSeq H s)) ^ α * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by
    intro s θ Λ hgood
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hzg_set : zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (Λ : Set (Fin d → ℤ)) :=
        hH0 ▸ (isGoodAtScale_zero_iff_zeroGoodSet H ω γ ε₀ θ Λ).mp hgood
      have hθ_mem : (θ : ℂ) ∈ complexStrip (R / 2) := mem_complexStrip.mpr (by simp; linarith)
      have hsmall_α (α : ℝ) (hα : α ≤ α₁ + α₀) :
          2 * tameConst 2 α * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2 := by
        have ht_le : tameConst 2 α ≤ tameConst 2 (α₁ + α₀) := by
          rw [tameConst_def, tameConst_def]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (max_le (le_max_left 0 _) ((sub_le_sub_right hα 1).trans (le_max_right 0 _)))
        have h1 : 2 * tameConst 2 α * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤
            2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm := by
          have ht0 := (tameConst_pos (n := 2) (by omega) α).le
          have ht1 := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
          have hκ0 : 0 ≤ κ₁⁻¹ := inv_nonneg.mpr hκ₁.le
          gcongr
        exact h1.trans hzg_sm
      have hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
        (sobolevNorm_mono (by linarith : (0 : ℝ) ≤ α₁ + α₀) _).trans hW
      obtain ⟨hinv, hg0⟩ := sobolevNorm_greenOp_zeroGood_le hv le_rfl hθ_mem hθ₀ hd0_pos hW0
        hW0_sob (hsmall_α 0 (by linarith)) hzg_set
      have h0_lt : zeroGoodConst 0 * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 <
          (deltaSeq γ ε₀ 0) ^ (-(32 : ℝ) / 15) := by
        have hmono : zeroGoodConst 0 ≤ zeroGoodConst (α₁ + α₀) := zeroGoodConst_mono (by linarith)
        have hκ0 : 0 ≤ κ₁⁻¹ := inv_nonneg.mpr hκ₁.le
        exact lt_of_le_of_lt (by gcongr) hzg_lt
      refine ⟨hE ▸ hinv, ?_, ?_, fun α hα ↦ ?_⟩
      · rw [hE]
        exact sobolevNorm_zero_greenOp_zeroGood_sup_lt hv hθ₀ hd0_pos hW0 hW0_sob
          (hsmall_α 0 (by linarith)) h2k_lt hH0 hgood
      · rw [hE]
        exact hg0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
          (Real.rpow_pos_of_pos hd0_pos _)).mpr h0_lt)
      · have hWα : sobolevNorm α (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
          (sobolevNorm_mono (by linarith [hα.2] : α ≤ α₁ + α₀) _).trans hW
        have hgα := (sobolevNorm_greenOp_zeroGood_le hv hα.1.le hθ_mem hθ₀ hd0_pos hW0 hWα
          (hsmall_α α (by linarith [hα.2])) hzg_set).2
        have hζ0 : max 1 (zetaSeq H 0) = 1 := by
          rw [zetaSeq_def, H.B_tpl_zero_eq, Finset.coe_singleton, Metric.diam_singleton]
          exact max_eq_left zero_le_one
        have hα_lt : zeroGoodConst α * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 <
            (max 1 (zetaSeq H 0)) ^ α * (deltaSeq γ ε₀ 0) ^ (-(14 : ℝ) / 3) := by
          rw [hζ0, Real.one_rpow, one_mul]
          have hmono : zeroGoodConst α ≤ zeroGoodConst (α₁ + α₀) :=
            zeroGoodConst_mono (by linarith [hα.2])
          have hκ0 : 0 ≤ κ₁⁻¹ := inv_nonneg.mpr hκ₁.le
          have hpow_le : (deltaSeq γ ε₀ 0) ^ (-(32 : ℝ) / 15) ≤
              (deltaSeq γ ε₀ 0) ^ (-(14 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_ge hd0_pos hd0_lt1.le (by norm_num)
          exact (lt_of_le_of_lt (by gcongr) hzg_lt).trans_le hpow_le
        rw [hE]
        exact hgα.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos
          (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _)
          (Real.rpow_pos_of_pos hd0_pos _))).mpr hα_lt)
    · obtain ⟨hinv, hg0_sup, hg0_d, hgα⟩ := (hP s hs_pos).propE.good_set θ Λ hgood
      refine ⟨hinv, hg0_sup, hg0_d, fun α hα ↦ ?_⟩
      rw [max_eq_right (hζ_ge1 s hs_pos)]
      exact hgα α hα
  refine ⟨H, hH0, hP, hζ_ge1, hgood_all, fun s θ Λ ↦ ?_⟩
  obtain ⟨Λtilde, hsub, hnear, hclosed⟩ :=
    exists_nested_enlargement hτ hγ hε₀ hδ0 hN_grow s
      (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propA) θ Λ
  refine ⟨Λtilde, hsub, hnear, fun hnr ↦ ?_⟩
  have hgood_t : IsGoodAtScale H ω γ ε₀ s θ Λtilde :=
    isGoodAtScale_of_halfIntNeighborhood hτ hγ hε₀ hδ0
      (fun t ht ↦ ⟨(hP t (Finset.mem_Icc.mp ht).1).propA, (hP t (Finset.mem_Icc.mp ht).1).propC⟩)
      hclosed hnr
  obtain ⟨hinv, _, hg0, hgα⟩ := hgood_all s θ Λtilde hgood_t
  exact ⟨hgood_t, hinv, hg0, hgα⟩

/-- **Intended-domain discrepancy counterexample for `ζ_0 = 0` in Theorem `\ref{ge}`
(`\eqref{pwdec}`)**:
on `(amoPotential, amoOmega, amoHopping 5005)` (`d = 1`, `τ = 2`, `γ = 1 / 4`, `α₀ = 3 / 2`,
`α₁ = 5000`), for every `0 < ε₀ < (1 / 4) ^ 30`, every `ε : ℂ`, every `H : ScaleHierarchy 1` with
`H.θ_seq 0 = 0`, and every `α > 0`:
1. The singleton `Λ = {0}` is `0`-good at phase `θ = 1 / 4` and energy `E = amoPotential 0 = 1`.
2. `zetaSeq H 0 = 0`, so the unadjusted right-hand side `(zetaSeq H 0) ^ α * δ_0 ^ (-14 / 3)`
   equals `0`.
3. Yet `shiftedOp amoPotential amoOmega (amoHopping 5005) ε (1 / 4) 1` is invertible on `{0}` with
   `sobolevNorm α (greenOp {0} ...) = 1`, strictly violating `< ENNReal.ofReal 0`. -/
theorem errata_s0_zetaSeq_zero_counterexample {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀_lt : ε₀ < (1 / 4 : ℝ) ^ 30) (ε : ℂ) (H : ScaleHierarchy 1) (hH0 : H.θ_seq 0 = 0)
    {α : ℝ} (hα : 0 < α) :
    let T := shiftedOp amoPotential amoOmega (amoHopping 5005) ε ((1 / 4 : ℝ) : ℂ) 1
    IsGoodAtScale H amoOmega (1 / 4) ε₀ 0 (1 / 4) ({0} : Finset (Fin 1 → ℤ)) ∧
    zetaSeq H 0 = 0 ∧
    (zetaSeq H 0) ^ α * (deltaSeq (1 / 4) ε₀ 0) ^ (-(14 : ℝ) / 3) = 0 ∧
    IsInvertibleOn (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T ∧
    sobolevNorm α (greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T) = 1 ∧
    ¬ (sobolevNorm α (greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T) <
        ENNReal.ofReal ((zetaSeq H 0) ^ α * (deltaSeq (1 / 4) ε₀ 0) ^ (-(14 : ℝ) / 3))) := by
  intro T
  have hδ0 : deltaSeq (1 / 4) ε₀ 0 < 1 / 4 := by
    rw [deltaSeq_zero]
    calc ε₀ ^ ((1 : ℝ) / 30)
        < ((1 / 4 : ℝ) ^ 30) ^ ((1 : ℝ) / 30) :=
          Real.rpow_lt_rpow hε₀.le hε₀_lt (by norm_num)
      _ = 1 / 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hζ0 : zetaSeq H 0 = 0 := by
    rw [zetaSeq_def, H.B_tpl_zero_eq, Finset.coe_singleton, Metric.diam_singleton]
  have h0good : IsGoodAtScale H amoOmega (1 / 4) ε₀ 0 (1 / 4) ({0} : Finset (Fin 1 → ℤ)) := by
    rw [isGoodAtScale_zero_iff_zeroGoodSet, zeroGoodSet_def, hH0]
    intro k hk
    rw [Finset.mem_coe, Finset.mem_singleton] at hk; subst hk
    simp only [dotOmega_zero, Complex.ofReal_zero, add_zero, sub_zero, min_self,
      torusComplexNorm_ofReal,
      torusRealNorm_eq_abs_of_abs_le_half (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact hδ0.le
  have hT00 : opEntry T 0 0 = -1 := by
    have h0 := opEntry_shiftedOp (v := amoPotential) (ω := amoOmega) (φ := amoHopping 5005)
      ε ((1 / 4 : ℝ) : ℂ) 1
      (amoHopping_l1_lt_top (by norm_num : (1 : ℝ) < 5005))
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only
             rw [← Complex.ofReal_add, amoPotential_ofReal, Complex.norm_real, Real.norm_eq_abs]
             exact Real.abs_cos_le_one _⟩ 0 0
    simp only [sub_self, amoHopping_zero, mul_zero, zero_add, ↓reduceIte, dotOmega_zero,
      Complex.ofReal_zero, add_zero, amoPotential_apply] at h0
    have hcos : Complex.cos (2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ)) = 0 := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
        Complex.cos_pi_div_two]
    rw [h0, hcos, zero_sub]
  let G : L2Op 1 := -(restrictOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)))
  have hG_blk : InBlockOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))
      (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) G :=
    inBlockOp_neg (inBlockOp_restrictOp _)
  have hT_res : restrictSub T (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) = G := by
    refine ext_opEntry fun m n ↦ ?_
    rw [opEntry_restrictSub, opEntry_neg, opEntry_restrictOp]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, Ne.symm, hT00]
  have hG_comp : G ∘L G = restrictOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
    dsimp only [G]
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, restrictOp_comp_self]
  have hinv : IsInvertibleOn (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T :=
    (isInvertibleOn_def _ T).mpr ⟨G, hG_blk, by rw [hT_res, hG_comp], by rw [hT_res, hG_comp]⟩
  have hgreen_eq : greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T = G :=
    (greenOp_unique hG_blk (by rw [hT_res, hG_comp]) (by rw [hT_res, hG_comp])).symm
  have hsob_one : sobolevNorm α (greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T) = 1 := by
    rw [hgreen_eq, sobolevNorm_def, tsum_eq_single (0 : Fin 1 → ℤ)]
    · simp only [norm_zero, add_zero, Real.one_rpow, ENNReal.ofReal_one, mul_one]
      refine le_antisymm (iSup_le fun l ↦ ?_) ?_
      · rw [zero_add, opEntry_neg, opEntry_restrictOp]
        by_cases hl : l = 0 <;> simp [hl]
      · refine le_trans ?_ (le_iSup (fun l : Fin 1 → ℤ ↦ (‖opEntry G (0 + l) l‖₊ : ℝ≥0∞)) 0)
        simp [G, opEntry_neg, opEntry_restrictOp]
    · intro k hk
      have hz : (⨆ l : Fin 1 → ℤ, (‖opEntry G (k + l) l‖₊ : ℝ≥0∞)) = 0 :=
        le_antisymm (iSup_le fun l ↦ by
          rw [opEntry_neg, opEntry_restrictOp]
          have hne : k + l ≠ l := fun h ↦ hk (by simpa using h)
          by_cases hl : k + l = 0
          · have hl0 : (0 : Fin 1 → ℤ) ≠ l := fun h0 ↦ hne (hl.trans h0)
            simp [hl, hl0]
          · simp [hl]) zero_le
      rw [hz, zero_mul]
  have hrhs : (zetaSeq H 0) ^ α * (deltaSeq (1 / 4) ε₀ 0) ^ (-(14 : ℝ) / 3) = 0 := by
    rw [hζ0, Real.zero_rpow hα.ne', zero_mul]
  refine ⟨h0good, hζ0, hrhs, hinv, hsob_one, ?_⟩
  rw [hsob_one, hrhs, ENNReal.ofReal_zero]
  exact not_lt_of_ge zero_le_one

end MainGreenSection

end Papers.arxiv_2408_01913
