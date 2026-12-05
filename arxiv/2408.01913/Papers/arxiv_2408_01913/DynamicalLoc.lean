module

public import Papers.arxiv_2408_01913.PowerLawLoc

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Polynomially Dynamical Localization (`theorem_adl`)

Formalizes Section 6 (`Theorem 1.3` / `\ref{adl}`) of Yunfeng Shi and Li Wen, *Green's function
estimates for quasi-periodic operators on `ℤ^d` with power-law long-range hopping*
(`arXiv:2408.01913v1`, *Advances in Mathematics* 2025, CC0 1.0).

## Main declarations

- `purePoint_of_diophantine_doublePhase`: pure-point spectrum
  `(H.realSpectralPVM hSA).purePointSubspace = ⊤` for every phase `θ ∈ Θ^*_{τ₁, A}`
  (`A ∈ (0, 1)`).
- `theorem_adl`: polynomially dynamical localization (`Theorem 1.3` / `\ref{adl}`): for every
  `p ∈ (0, α₁ / 60 - 2 d)` there exists `C = C(α₁, p, d) > 0` such that uniformly in `t ∈ ℝ`,
  `∑' n, (1 + ‖n‖)^p * ‖⟪e^{i t H(θ)} δ_0, δ_n⟫‖ ≤ C * max (A^{-29(p+2d)/τ}) (ε₀^{-29(p+2d)/τ})`.
- `amo_theorem_adl_witness`: concrete `d = 1` intended-domain witness on
  `(amoPotential, amoOmega, amoHopping 5005)`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1 (`Theorem \ref{adl}`,
`\eqref{TA}`, lines 285–300) and Section 6 (`\eqref{dyn}`–`\eqref{dynb}`, lines 2814–2890).

## Formalization notes

Note that `θ ∈ Θ^*_{τ₁, A}` (`∀ n ≠ 0, A / ‖n‖^{τ₁} < ‖2θ + n · ω‖_𝕋` with `A ∈ (0, 1)`)
does not imply finiteness of `{n | ‖2θ + n · ω‖_𝕋 ≤ 1 / ‖n‖^{τ₁}}`, so pure-point spectrum on
`Θ^*_{τ₁, A}` is proved directly via the parameterized annulus-decay theorem
(`purePoint_of_diophantine_doublePhase`) rather than by invoking `theorem_apl`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Scale-Sequence, Lattice-Sum, and Eigenfunction Helpers -/

section Helpers

variable {d : ℕ}

private lemma scaleN_two_pow_le {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (j : ℕ) : (2 : ℝ) ^ j ≤ (scaleN τ γ ε₀ j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ j : ℝ) :=
      Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 j)
    have h5 : (scaleN τ γ ε₀ j : ℝ) ≤ (scaleN τ γ ε₀ j : ℝ) ^ 5 :=
      le_self_pow₀ h1 (by omega : 5 ≠ 0)
    have hgrow := hN_grow j
    rw [pow_succ']
    linarith

private lemma scaleN_succ_le_two_mul_pow30 {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {j : ℕ} (hj : 2 ≤ j) :
    (scaleN τ γ ε₀ j : ℝ) ≤ 2 * (scaleN τ γ ε₀ (j - 1) : ℝ) ^ (30 : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  have hrat_pos : 0 < γ / deltaSeq γ ε₀ k := div_pos hγ (deltaSeq_pos hγ hε₀ k)
  have h500 : (500 : ℝ) < (scaleN τ γ ε₀ (k + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow (Nat.succ_pos k)
  have hfl : (γ / deltaSeq γ ε₀ k) ^ ((1 : ℝ) / (30 * τ)) < (scaleN τ γ ε₀ (k + 1) : ℝ) + 1 := by
    rw [scaleN_succ]; exact Nat.lt_floor_add_one _
  have hadd : (scaleN τ γ ε₀ (k + 1) : ℝ) + 1 ≤ (501 / 500 : ℝ) * (scaleN τ γ ε₀ (k + 1) : ℝ) := by
    linarith
  have h501 : ((501 / 500 : ℝ) ^ (30 : ℕ)) ≤ 2 := by
    have h1 : (501 / 500 : ℝ) ≤ 51 / 50 := by norm_num
    have h2 : ((51 / 50 : ℝ) ^ (30 : ℕ)) ≤ 2 := by norm_num
    exact (pow_le_pow_left₀ (by norm_num) h1 30).trans h2
  calc (scaleN τ γ ε₀ (k + 2) : ℝ)
      ≤ (γ / deltaSeq γ ε₀ (k + 1)) ^ ((1 : ℝ) / (30 * τ)) := scaleN_le_rpow hγ hε₀ (k + 1)
    _ = ((γ / deltaSeq γ ε₀ k) ^ (30 : ℕ)) ^ ((1 : ℝ) / (30 * τ)) := by
        rw [ratio_deltaSeq_succ hγ hε₀ k]
    _ = ((γ / deltaSeq γ ε₀ k) ^ ((1 : ℝ) / (30 * τ))) ^ (30 : ℕ) := by
        rw [← Real.rpow_natCast _ 30, ← Real.rpow_natCast _ 30,
          ← Real.rpow_mul hrat_pos.le, ← Real.rpow_mul hrat_pos.le, mul_comm]
    _ ≤ ((501 / 500 : ℝ) * (scaleN τ γ ε₀ (k + 1) : ℝ)) ^ (30 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hrat_pos.le _) (hfl.le.trans hadd) 30
    _ = (501 / 500 : ℝ) ^ (30 : ℕ) * (scaleN τ γ ε₀ (k + 1) : ℝ) ^ (30 : ℕ) := mul_pow _ _ 30
    _ ≤ 2 * (scaleN τ γ ε₀ (k + 1) : ℝ) ^ (30 : ℕ) :=
        mul_le_mul_of_nonneg_right h501 (by positivity)

private lemma scaleN_rpow_neg_fifteen_le {τ γ ε₀ α₁ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (hα₁ : 0 < α₁)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {j : ℕ} (hj : 2 ≤ j) :
    (scaleN τ γ ε₀ (j - 1) : ℝ) ^ (-15 * α₁) ≤
      (2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2)) := by
  have hNj_pos : (0 : ℝ) < (scaleN τ γ ε₀ j : ℝ) :=
    Nat.cast_pos.mpr (scaleN_pos hτ hγ hε₀ hδ0 j)
  have hNp_pos : (0 : ℝ) < (scaleN τ γ ε₀ (j - 1) : ℝ) :=
    Nat.cast_pos.mpr (scaleN_pos hτ hγ hε₀ hδ0 (j - 1))
  have hstep := scaleN_succ_le_two_mul_pow30 hτ hγ hε₀ hδ0 hN_grow hj
  have hdiv : (scaleN τ γ ε₀ j : ℝ) / 2 ≤ (scaleN τ γ ε₀ (j - 1) : ℝ) ^ (30 : ℕ) := by linarith
  have hrp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (scaleN τ γ ε₀ j : ℝ) / 2)
    hdiv (by linarith : -(α₁ / 2) ≤ 0)
  have hlhs : ((scaleN τ γ ε₀ (j - 1) : ℝ) ^ (30 : ℕ)) ^ (-(α₁ / 2)) =
      (scaleN τ γ ε₀ (j - 1) : ℝ) ^ (-15 * α₁) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp_pos.le]
    congr 1; push_cast; ring
  have hrhs : ((scaleN τ γ ε₀ j : ℝ) / 2) ^ (-(α₁ / 2)) =
      (2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2)) := by
    rw [Real.div_rpow hNj_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  rwa [hlhs, hrhs] at hrp

private lemma scaleN_le_inv_rpow_of_le_delta {τ γ ε₀ A : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hA : 0 < A) {m : ℕ} (hm : 1 ≤ m)
    (hAle : A ≤ (deltaSeq γ ε₀ (m - 1)) ^ ((1 : ℝ) / 30)) :
    (scaleN τ γ ε₀ m : ℝ) ≤ A ^ (-(1 / τ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hAle
  have hdk_pos : 0 < deltaSeq γ ε₀ k := deltaSeq_pos hγ hε₀ k
  have hA30 : A ^ (30 : ℝ) ≤ deltaSeq γ ε₀ k := by
    calc A ^ (30 : ℝ) ≤ ((deltaSeq γ ε₀ k) ^ ((1 : ℝ) / 30)) ^ (30 : ℝ) :=
          Real.rpow_le_rpow hA.le hAle (by norm_num)
      _ = deltaSeq γ ε₀ k := by
          rw [← Real.rpow_mul hdk_pos.le]; norm_num
  have hrat : γ / deltaSeq γ ε₀ k ≤ A ^ (-30 : ℝ) := by
    rw [Real.rpow_neg hA.le, ← one_div]
    exact div_le_div₀ zero_le_one hγ1 (Real.rpow_pos_of_pos hA 30) hA30
  calc (scaleN τ γ ε₀ (k + 1) : ℝ)
      ≤ (γ / deltaSeq γ ε₀ k) ^ ((1 : ℝ) / (30 * τ)) := scaleN_le_rpow hγ hε₀ k
    _ ≤ (A ^ (-30 : ℝ)) ^ ((1 : ℝ) / (30 * τ)) :=
        Real.rpow_le_rpow (div_pos hγ hdk_pos).le hrat (by positivity)
    _ = A ^ (-(1 / τ)) := by
        rw [← Real.rpow_mul hA.le]; congr 1; field_simp [hτ.ne']

private lemma scaleN_one_le_eps_rpow {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    (scaleN τ γ ε₀ 1 : ℝ) ≤ ε₀ ^ (-(1 / τ)) := by
  have hle : ε₀ ≤ (deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / 30) := by
    rw [deltaSeq_zero, ← Real.rpow_mul hε₀.le]
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε₀ hε1 (by norm_num : (1 : ℝ) / 30 * ((1 : ℝ) / 30) ≤ 1)
  exact scaleN_le_inv_rpow_of_le_delta hτ hγ hγ1 hε₀ hε₀ le_rfl hle

private lemma exists_scale_delta_bracket {γ ε₀ A : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (hA : 0 < A) :
    ∃ m : ℕ, (deltaSeq γ ε₀ m) ^ ((1 : ℝ) / 30) < A ∧
      (1 ≤ m → A ≤ (deltaSeq γ ε₀ (m - 1)) ^ ((1 : ℝ) / 30)) := by
  classical
  have hex : ∃ s : ℕ, (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) < A := by
    have htend := deltaSeq_tendsto_zero hγ hε₀ hδ0
    obtain ⟨s, hs⟩ := (htend.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hA 30))).exists
    refine ⟨s, ?_⟩
    calc (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30)
        < (A ^ (30 : ℝ)) ^ ((1 : ℝ) / 30) :=
          Real.rpow_lt_rpow (deltaSeq_pos hγ hε₀ s).le hs (by norm_num)
      _ = A := by rw [← Real.rpow_mul hA.le]; norm_num
  refine ⟨Nat.find hex, Nat.find_spec hex, fun hm ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact Nat.find_min hex (Nat.pred_lt (Nat.pos_of_ne_zero (by omega)).ne') hlt

private lemma norm_apply_le_norm_l2 (u : L2Lattice d) (n : Fin d → ℤ) : ‖u n‖ ≤ ‖u‖ := by
  rw [← inner_deltaBasis_left n u]
  exact (norm_inner_le_norm (deltaBasis n) u).trans_eq (by rw [norm_deltaBasis, one_mul])

private lemma tsum_norm_sq_l2 (u : L2Lattice d) :
    Summable (fun n : Fin d → ℤ ↦ ‖u n‖ ^ 2) ∧ (∑' n : Fin d → ℤ, ‖u n‖ ^ 2) = ‖u‖ ^ 2 := by
  have hsum : Summable fun n : Fin d → ℤ ↦ ‖u n‖ ^ 2 :=
    (u.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr fun n ↦ by simp
  refine ⟨hsum, ?_⟩
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.symm

private lemma shiftedOp_eq_zero_of_eigenvector {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ : ℝ} {E : ℝ} {ψ : L2Lattice d}
    (heig : qpHamiltonian v ω φ ε (θ : ℂ) ψ = (E : ℂ) • ψ) :
    ∀ n : Fin d → ℤ,
      Summable (fun m ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m) ∧
      (∑' m, opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m) = 0 := by
  intro n
  have hrow := hasSum_opEntry_mul (qpHamiltonian v ω φ ε (θ : ℂ)) ψ n
  rw [heig, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hrow
  have hdiag : Summable fun m : Fin d → ℤ ↦ if m = n then (E : ℂ) * ψ n else 0 :=
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
  have hterm (m : Fin d → ℤ) :
      opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m =
        opEntry (qpHamiltonian v ω φ ε (θ : ℂ)) n m * ψ m -
          if m = n then (E : ℂ) * ψ n else 0 := by
    rw [shiftedOp_def, opEntry_sub, opEntry_smul, opEntry_one]
    by_cases hmn : m = n
    · subst hmn; simp [sub_mul]
    · simp [hmn, Ne.symm hmn]
  simp_rw [hterm]
  refine ⟨hrow.summable.sub hdiag, ?_⟩
  rw [hrow.summable.tsum_sub hdiag, tsum_ite_eq, hrow.tsum_eq, sub_self]

private lemma sobolevNorm_d_qpHamiltonian_lt_top {R κ₁ κ₂ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hdα₀ : (d : ℝ) < α₀) (hα₁0 : 0 ≤ α₁)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm) :
    sobolevNorm (d : ℝ) (qpHamiltonian v ω φ ε (θ : ℂ)) < ⊤ := by
  have hvbdd := bddAbove_potential_ofReal hv ω θ
  have hW_d : sobolevNorm (d : ℝ) (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_mono (by linarith) _).trans hW
  have hhop_lt : sobolevNorm (d : ℝ) (ε • hoppingOp φ) < ⊤ := by
    rw [sobolevNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hW_d.trans_lt ENNReal.ofReal_lt_top)
  have hdiag_lt :
      sobolevNorm (d : ℝ) (diagOp fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ))) < ⊤ := by
    rw [sobolevNorm_diagOp (d : ℝ) hvbdd]
    rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
    have hsup : (⨆ n : Fin d → ℤ, (‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖₊ : ℝ≥0∞)) ≤
        ENNReal.ofReal (stripSupNorm R v) := iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal <| norm_le_stripSupNorm hper hana.continuousOn
        (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))
    exact hsup.trans_lt ENNReal.ofReal_lt_top
  rw [qpHamiltonian_def]
  exact (sobolevNorm_add_le (d : ℝ) _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hhop_lt, hdiag_lt⟩)

private lemma rowsConst_toReal_summable {β : ℝ} (hβ : (d : ℝ) < β) :
    Summable (fun x : Fin d → ℤ ↦ (1 + ‖x‖) ^ (-β)) ∧
      (∑' x : Fin d → ℤ, (1 + ‖x‖) ^ (-β)) = (rowsConst d β).toReal := by
  have hlt : rowsConst d β < ⊤ := rowsConst_lt_top d hβ
  have hne : (∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x‖) ^ (-β))) ≠ ⊤ := by
    simpa only [rowsConst_def] using hlt.ne
  have hsum : Summable fun x : Fin d → ℤ ↦ (1 + ‖x‖) ^ (-β) :=
    (ENNReal.summable_toReal hne).congr fun x ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
  refine ⟨hsum, ?_⟩
  have heq : ENNReal.ofReal (∑' x : Fin d → ℤ, (1 + ‖x‖) ^ (-β)) = rowsConst d β := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
      hsum, rowsConst_def]
  rw [← heq, ENNReal.toReal_ofReal
    (tsum_nonneg fun x ↦ Real.rpow_nonneg (by linarith [norm_nonneg x]) _)]

private lemma card_latticeBox_four_scaleN {N : ℕ} (hN : 1 ≤ N) :
    ((latticeBoxFinset (d := d) (4 * N ^ 29)).card : ℝ) ≤ (9 : ℝ) ^ d * (N : ℝ) ^ (29 * d) := by
  rw [card_latticeBoxFinset]
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (29 : ℕ) := one_le_pow₀ (Nat.one_le_cast.mpr hN)
  have hbase : ((2 * (4 * N ^ 29) + 1 : ℕ) : ℝ) ≤ 9 * (N : ℝ) ^ (29 : ℕ) := by
    push_cast; linarith
  calc (((2 * (4 * N ^ 29) + 1) ^ d : ℕ) : ℝ)
      = ((2 * (4 * N ^ 29) + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
    _ ≤ (9 * (N : ℝ) ^ (29 : ℕ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase d
    _ = (9 : ℝ) ^ d * ((N : ℝ) ^ (29 : ℕ)) ^ d := mul_pow _ _ d
    _ = (9 : ℝ) ^ d * (N : ℝ) ^ (29 * d) := by rw [← pow_mul]

private lemma finite_and_card_le_of_finset_card_le {α : Type*} {S : Set α} {M : ℕ}
    (hcard : ∀ F : Finset α, (F : Set α) ⊆ S → F.card ≤ M) :
    ∃ hfin : S.Finite, hfin.toFinset.card ≤ M := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf (M + 1))
    have := hcard F hFsub
    omega
  exact ⟨hfin, hcard hfin.toFinset (by intro x hx; exact hfin.mem_toFinset.mp hx)⟩

end Helpers

/-! ### 2. Pure-Point Spectrum on `Θ^*_{τ₁, A}` -/

section PurePointDiophantine

variable {d : ℕ}

/-- Every generalized eigenpair `(E, ψ)` of `qpHamiltonian v ω φ ε (θ : ℂ)` at a phase
`θ ∈ Θ^*_{τ₁, A}` (`A ∈ (0, 1)`) decays as `(1 + ‖n‖)^{-α₁/60}` and lies in `ℓ²(ℤ^d)`, hence
`qpHamiltonian v ω φ ε (θ : ℂ)` has pure-point spectrum whenever it is self-adjoint. -/
theorem purePoint_of_diophantine_doublePhase {R κ₁ κ₂ τ τ₁ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hdτ₁ : (d : ℝ) < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      ∀ {A : ℝ} (θ : ℝ), 0 < A → A < 1 →
        (∀ n : Fin d → ℤ, n ≠ 0 →
          A / ‖n‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega n ω)) →
        (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) →
        ((qpHamiltonian v ω φ ε (θ : ℂ)).realSpectralPVM hSA).purePointSubspace = ⊤ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hτ_pos : 0 < τ := hd_pos.trans (hdα₀.trans hα₀)
  have hτ₁0 : 0 < τ₁ := hd_pos.trans hdτ₁
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  obtain ⟨ε_strip, hε_strip, hStrip⟩ := generalizedEigenpair_mem_image_complexStrip hv hdα₀ hW0
  obtain ⟨ε_ind, hε_ind, hInd⟩ := theorem_ind (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_geom, hε_geom, hGeom⟩ := exists_eps_geom_bounds hτ_pos hγ
  obtain ⟨ε_res, hε_res, hRes⟩ :=
    exists_resonant_near_origin_of_lower_bound (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_ann, hε_ann, hAnn⟩ :=
    annulus_decay_of_hierarchy (d := d) hv hd hdα₀ hα₀ hα₁ hτ₁0 hτ₁ hγ hW0
  let ε_bound : ℝ := min (min ε_strip ε_ind) (min ε_geom (min ε_res (min ε_ann 1)))
  refine ⟨ε_bound, by dsimp only [ε_bound]; positivity, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε A θ hA_pos _ hdp hSA
  have hle_strip : ε₀ ≤ ε_strip := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_ind : ε₀ ≤ ε_ind := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_geom : ε₀ ≤ ε_geom := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_res : ε₀ ≤ ε_res :=
    (hle.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_ann : ε₀ ≤ ε_ann :=
    (hle.trans (min_le_right _ _)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε₀ hε₀ hle_geom
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  have hsob_d : sobolevNorm (d : ℝ) (qpHamiltonian v ω φ ε (θ : ℂ)) < ⊤ :=
    sobolevNorm_d_qpHamiltonian_lt_top hv hdα₀ hα₁_pos.le θ hW
  refine shnol_purePoint_of_generalizedEigenpair hd _ hSA hsob_d fun E ψ hge ↦ ?_
  obtain ⟨hge_ne, hge_poly, _⟩ := (isGeneralizedEigenpair_def _ _ _).mp hge
  have hW_α₀ : sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_mono (by linarith) _).trans hW
  obtain ⟨θ₀, hθ₀, hE⟩ := hStrip θ hφ hW_α₀ (hε.trans hle_strip) hge
  obtain ⟨H_hier, _, hP⟩ := hInd hω hφ hW hε₀ hle_ind hε hθ₀ hE.symm
  obtain ⟨m_A, hmA_lt, _⟩ := exists_scale_delta_bracket hγ hε₀ hδ0 hA_pos
  have hψ_ne : ∃ m₀ : Fin d → ℤ, ψ m₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hge_ne (funext hall)
  obtain ⟨m₀, hm₀_ne⟩ := hψ_ne
  have hm₀_pos : 0 < ‖ψ m₀‖ := norm_pos_iff.mpr hm₀_ne
  have hmono := scaleN_strictMono_of_five_lt hτ_pos hγ hε₀ hδ0 hN_grow
  have htend_N : Tendsto (fun s : ℕ ↦ (scaleN τ γ ε₀ s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hev_small : ∀ᶠ s : ℕ in atTop, (scaleN τ γ ε₀ s : ℝ) ^ (-15 * α₁) ≤ ‖ψ m₀‖ := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 15 * α₁)).comp htend_N).eventually
      (eventually_le_nhds hm₀_pos)
    exact h1.mono fun s hs ↦ by simpa [neg_mul] using hs
  have hev_m₀ : ∀ᶠ s : ℕ in atTop, 4 * ‖m₀‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    filter_upwards [htend_N.eventually_ge_atTop (max 1 (4 * ‖m₀‖))] with s hs
    exact ((le_max_right _ _).trans hs).trans
      (le_self_pow₀ ((le_max_left _ _).trans hs) (by omega : 29 ≠ 0))
  obtain ⟨s₀, hs₀_m, hs₀_small, hs₀_m₀⟩ :=
    ((eventually_ge_atTop (max m_A 1)).and (hev_small.and hev_m₀)).exists
  have hs₀_1 : 1 ≤ s₀ := (le_max_right m_A 1).trans hs₀_m
  have heq_T := shiftedOp_eq_zero_of_isGeneralizedEigenpair hge
  have htail_lt (n : Fin d → ℤ) (hn : 4 * (scaleN τ γ ε₀ s₀ : ℝ) ^ 29 < ‖n‖) :
      ‖ψ n‖ < (1 + ‖n‖) ^ (-(α₁ / 60)) := by
    obtain ⟨s, hs, hns_lb, hns_ub⟩ := exists_annulus_scale_of_gt hτ_pos hγ hε₀ hδ0 hN_grow s₀ hn
    have hNs_le : (scaleN τ γ ε₀ s₀ : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) :=
      Nat.cast_le.mpr (hmono.monotone hs)
    have hNs₀_pos : 0 < (scaleN τ γ ε₀ s₀ : ℝ) :=
      Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε₀ hδ0 s₀)
    have hres_s : ∃ k₀ ∈ QSet H_hier ω γ ε₀ θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      refine hRes hω hφ hW hε₀ hle_res hε hP zero_lt_one (fun k ↦ by simpa using hge_poly k)
        heq_T (hs₀_1.trans hs) (hs₀_m₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hNs_le 29)) ?_
      rw [one_mul]
      exact (Real.rpow_le_rpow_of_nonpos hNs₀_pos hNs_le (by linarith)).trans hs₀_small
    have hδ_le_A : (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) ≤ A :=
      (Real.rpow_le_rpow (deltaSeq_pos hγ hε₀ s).le
        (deltaSeq_antitone hγ hε₀ hδ0 ((le_max_left m_A 1).trans (hs₀_m.trans hs)))
        (by norm_num)).trans hmA_lt.le
    have hdp_s : ∀ k : Fin d → ℤ, (scaleN τ γ ε₀ s : ℝ) ≤ ‖k‖ →
        ‖k‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 →
        A / ‖k‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega k ω) := fun k hk _ ↦ by
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; rw [norm_zero] at hk
        have hpos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
          Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε₀ hδ0 s)
        linarith
      exact hdp k hk0
    have hns_ub8 : ‖n‖ ≤ 8 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 :=
      hns_ub.trans (by linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 by positivity])
    simpa only [one_mul] using hAnn hω hφ hW hε₀ hle_ann hε hP hA_pos zero_lt_one
      (fun k ↦ by simpa using hge_poly k) heq_T (hs₀_1.trans hs) hδ_le_A hres_s hdp_s n hns_lb
      hns_ub8
  let R_cut : ℝ := 4 * (scaleN τ γ ε₀ s₀ : ℝ) ^ 29
  let C : ℝ := (1 + R_cut) ^ ((d : ℝ) + α₁ / 60)
  have hR_cut_nn : 0 ≤ R_cut := by dsimp only [R_cut]; positivity
  have hC_ge1 : 1 ≤ C := Real.one_le_rpow (by linarith) (by positivity)
  have hglobal (n : Fin d → ℤ) : ‖ψ n‖ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
    by_cases hn : R_cut < ‖n‖
    · exact (htail_lt n hn).le.trans (le_mul_of_one_le_left
        (Real.rpow_nonneg (by linarith [norm_nonneg n]) _) hC_ge1)
    · push Not at hn
      have h1pos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
      calc ‖ψ n‖ ≤ (1 + ‖n‖) ^ d := hge_poly n
        _ = (1 + ‖n‖) ^ ((d : ℝ) + α₁ / 60) * (1 + ‖n‖) ^ (-(α₁ / 60)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add h1pos]; congr 1; ring
        _ ≤ C * (1 + ‖n‖) ^ (-(α₁ / 60)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1pos.le (by linarith) (by positivity))
              (Real.rpow_nonneg h1pos.le _)
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat]
  have hsum_rows := (rowsConst_toReal_summable (d := d)
    (by linarith [hd_pos.trans (hdα₀.trans hα₀)] : (d : ℝ) < 2 * (α₁ / 60))).1
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hsum_rows.mul_left (C ^ 2))
  have h1pos : 0 < 1 + ‖n‖ := by linarith [norm_nonneg n]
  calc ‖ψ n‖ ^ (2 : ℝ) = ‖ψ n‖ ^ (2 : ℕ) := Real.rpow_natCast _ 2
    _ ≤ (C * (1 + ‖n‖) ^ (-(α₁ / 60))) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (norm_nonneg _) (hglobal n) 2
    _ = C ^ 2 * ((1 + ‖n‖) ^ (-(α₁ / 60))) ^ (2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast]; norm_num
    _ = C ^ 2 * (1 + ‖n‖) ^ (-(2 * (α₁ / 60))) := by
        rw [← Real.rpow_mul h1pos.le]; congr 2; ring

end PurePointDiophantine

/-! ### 3. Hilbert–Schmidt Cardinality Bound & Weighted `ℓ¹` Estimate -/

section EigenbasisEstimates

variable {d : ℕ}

private lemma hilbert_schmidt_card_bound {α₁ : ℝ} (hd : 1 ≤ d) (hα₁ : 2200 * (d : ℝ) < α₁)
    (φ_eig : HilbertBasis (Fin d → ℤ) ℂ (L2Lattice d)) {N₁ N_K : ℕ} (hN₁_pos : 1 ≤ N₁)
    (hN_le : N₁ ≤ N_K)
    (hR_tail : 2 * (rowsConst d ((d : ℝ) + 1)).toReal ≤ 4 * (N₁ : ℝ) ^ (29 : ℕ))
    {I : Set (Fin d → ℤ)}
    (hdec : ∀ q ∈ I, ∀ x : Fin d → ℤ,
      4 * (N_K : ℝ) ^ (29 : ℕ) < ‖x‖ → ‖φ_eig q x‖ < (1 + ‖x‖) ^ (-(α₁ / 60))) :
    ∃ hfin : I.Finite, (hfin.toFinset.card : ℝ) ≤ 2 * (9 : ℝ) ^ d * (N_K : ℝ) ^ (29 * d) := by
  let Λ : Finset (Fin d → ℤ) := latticeBoxFinset (4 * N_K ^ 29)
  have hNK_pos : 1 ≤ N_K := hN₁_pos.trans hN_le
  have h4N1_pos : (0 : ℝ) < 4 * (N₁ : ℝ) ^ (29 : ℕ) := by
    have : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
    positivity
  have h4N1_le_K : 4 * (N₁ : ℝ) ^ (29 : ℕ) ≤ 4 * (N_K : ℝ) ^ (29 : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN_le) 29)
      (by norm_num)
  obtain ⟨hrows_sum, hrows_eq⟩ := rowsConst_toReal_summable (d := d) (by linarith : (d : ℝ) < d + 1)
  have hbox_half (q : Fin d → ℤ) (hq : q ∈ I) :
      (1 / 2 : ℝ) ≤ ∑ x ∈ Λ, ‖φ_eig q x‖ ^ 2 := by
    obtain ⟨hq_sum, hq_tsum⟩ := tsum_norm_sq_l2 (φ_eig q)
    have hnorm1 : ‖φ_eig q‖ = 1 := φ_eig.orthonormal.1 q
    rw [hnorm1, one_pow] at hq_tsum
    have hsplit : (∑ x ∈ Λ, ‖φ_eig q x‖ ^ 2) +
        (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ‖φ_eig q x.1‖ ^ 2) = 1 := by
      rw [← hq_tsum]
      exact hq_sum.sum_add_tsum_subtype_compl Λ
    have htail_le : (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ‖φ_eig q x.1‖ ^ 2) ≤ 1 / 2 := by
      have hterm (x : {y : Fin d → ℤ // y ∉ Λ}) :
          ‖φ_eig q x.1‖ ^ 2 ≤ (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ * (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) := by
        have hx_gt : 4 * (N_K : ℝ) ^ (29 : ℕ) < ‖x.1‖ := by
          by_contra hle; push Not at hle
          refine x.2 (mem_latticeBoxFinset_of_norm_le ?_)
          simpa [Nat.cast_mul, Nat.cast_pow] using hle
        have h1pos : 0 < 1 + ‖x.1‖ := by linarith [norm_nonneg x.1]
        have h1ge : 1 ≤ 1 + ‖x.1‖ := by linarith [norm_nonneg x.1]
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        have hexp : -(α₁ / 30) ≤ -1 - ((d : ℝ) + 1) := by linarith
        have hinv_le : (1 + ‖x.1‖) ^ (-1 : ℝ) ≤ (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ := by
          rw [Real.rpow_neg_one]
          exact inv_anti₀ h4N1_pos (by linarith)
        calc ‖φ_eig q x.1‖ ^ 2
            ≤ ((1 + ‖x.1‖) ^ (-(α₁ / 60))) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (norm_nonneg _) (hdec q hq x.1 hx_gt).le 2
          _ = (1 + ‖x.1‖) ^ (-(α₁ / 30)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h1pos.le]; congr 1; push_cast; ring
          _ ≤ (1 + ‖x.1‖) ^ (-1 - ((d : ℝ) + 1)) :=
              Real.rpow_le_rpow_of_exponent_le h1ge hexp
          _ = (1 + ‖x.1‖) ^ (-1 : ℝ) * (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) := by
              rw [sub_eq_add_neg, Real.rpow_add h1pos]
          _ ≤ (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ * (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg h1pos.le _)
      have hsub_sum : Summable fun x : {y : Fin d → ℤ // y ∉ Λ} ↦
          (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ * (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) :=
        (hrows_sum.subtype _).mul_left _
      have hle_full : (∑' x : {y : Fin d → ℤ // y ∉ Λ}, (1 + ‖x.1‖) ^ (-((d : ℝ) + 1))) ≤
          (rowsConst d ((d : ℝ) + 1)).toReal := by
        rw [← hrows_eq]
        exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun y _ ↦ Real.rpow_nonneg (by linarith [norm_nonneg y]) _) (fun _ ↦ le_rfl)
          (hrows_sum.subtype _) hrows_sum
      calc (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ‖φ_eig q x.1‖ ^ 2)
          ≤ ∑' x : {y : Fin d → ℤ // y ∉ Λ},
              (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ * (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) :=
            (hq_sum.subtype _).tsum_le_tsum hterm hsub_sum
        _ = (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ *
              ∑' x : {y : Fin d → ℤ // y ∉ Λ}, (1 + ‖x.1‖) ^ (-((d : ℝ) + 1)) := tsum_mul_left
        _ ≤ (4 * (N₁ : ℝ) ^ (29 : ℕ))⁻¹ * (rowsConst d ((d : ℝ) + 1)).toReal :=
            mul_le_mul_of_nonneg_left hle_full (by positivity)
        _ ≤ 1 / 2 := by
            rw [inv_mul_le_iff₀ h4N1_pos]; linarith
    linarith
  have hF_card (F : Finset (Fin d → ℤ)) (hF : (F : Set (Fin d → ℤ)) ⊆ I) :
      F.card ≤ 2 * Λ.card := by
    have hreal : (1 / 2 : ℝ) * (F.card : ℝ) ≤ (Λ.card : ℝ) := by
      calc (1 / 2 : ℝ) * (F.card : ℝ)
          = ∑ _q ∈ F, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ q ∈ F, ∑ x ∈ Λ, ‖φ_eig q x‖ ^ 2 :=
            Finset.sum_le_sum fun q hq ↦ hbox_half q (hF hq)
        _ = ∑ x ∈ Λ, ∑ q ∈ F, ‖φ_eig q x‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ x ∈ Λ, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
            have hsum_q : Summable fun q : Fin d → ℤ ↦ ‖φ_eig q x‖ ^ 2 :=
              (φ_eig.summable_norm_sq_inner (deltaBasis x)).congr fun q ↦ by
                rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]
            rw [← tsum_norm_sq_eigenvectors_eq_one φ_eig x]
            exact hsum_q.sum_le_tsum F (fun q _ ↦ sq_nonneg _)
        _ = (Λ.card : ℝ) := by simp
    exact_mod_cast (by linarith : (F.card : ℝ) ≤ (2 * Λ.card : ℝ))
  obtain ⟨hfin, hcard⟩ := finite_and_card_le_of_finset_card_le hF_card
  refine ⟨hfin, ?_⟩
  calc (hfin.toFinset.card : ℝ) ≤ (2 * Λ.card : ℕ) := Nat.cast_le.mpr hcard
    _ = 2 * (Λ.card : ℝ) := by push_cast; rfl
    _ ≤ 2 * ((9 : ℝ) ^ d * (N_K : ℝ) ^ (29 * d)) :=
        mul_le_mul_of_nonneg_left (card_latticeBox_four_scaleN hNK_pos) (by norm_num)
    _ = 2 * (9 : ℝ) ^ d * (N_K : ℝ) ^ (29 * d) := by ring

private lemma weighted_l1_bound_of_tail_decay {α₁ p : ℝ} (hp : 0 < p)
    (hp_ub : p < α₁ / 60 - 2 * (d : ℝ)) {N_K : ℕ} (hNK_pos : 1 ≤ N_K)
    {u : L2Lattice d} (hu1 : ‖u‖ = 1)
    (hdec : ∀ x : Fin d → ℤ, 4 * (N_K : ℝ) ^ (29 : ℕ) < ‖x‖ →
      ‖u x‖ < (1 + ‖x‖) ^ (-(α₁ / 60))) :
    (∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖u x‖)) ≤
      ENNReal.ofReal (((9 : ℝ) ^ d * (5 : ℝ) ^ p + (rowsConst d (α₁ / 60 - p)).toReal) *
        (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) := by
  let Λ : Finset (Fin d → ℤ) := latticeBoxFinset (4 * N_K ^ 29)
  have hNK_1 : (1 : ℝ) ≤ (N_K : ℝ) := Nat.one_le_cast.mpr hNK_pos
  have hNK_posR : (0 : ℝ) < (N_K : ℝ) := zero_lt_one.trans_le hNK_1
  have hNK29_1 : (1 : ℝ) ≤ (N_K : ℝ) ^ (29 : ℕ) := one_le_pow₀ hNK_1
  have hβ : (d : ℝ) < α₁ / 60 - p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨hrows_sum, hrows_eq⟩ := rowsConst_toReal_summable (d := d) hβ
  have hsplit : (∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖u x‖)) =
      (∑ x ∈ Λ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖u x‖)) +
        (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖)) := by
    rw [← sum_add_tsum_compl Λ]
    rfl
  have hbox_le : (∑ x ∈ Λ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖u x‖)) ≤
      ENNReal.ofReal ((9 : ℝ) ^ d * (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm (x : Fin d → ℤ) (hx : x ∈ Λ) :
        (1 + ‖x‖) ^ p * ‖u x‖ ≤ (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * p) := by
      have hx_ub : ‖x‖ ≤ 4 * (N_K : ℝ) ^ (29 : ℕ) := by
        simpa [Λ, Nat.cast_mul, Nat.cast_pow] using norm_le_of_mem_latticeBoxFinset hx
      have hux : ‖u x‖ ≤ 1 := (norm_apply_le_norm_l2 u x).trans_eq hu1
      calc (1 + ‖x‖) ^ p * ‖u x‖
          ≤ (1 + ‖x‖) ^ p * 1 := mul_le_mul_of_nonneg_left hux (by positivity)
        _ = (1 + ‖x‖) ^ p := mul_one _
        _ ≤ (5 * (N_K : ℝ) ^ (29 : ℕ)) ^ p :=
            Real.rpow_le_rpow (by linarith [norm_nonneg x]) (by linarith) hp.le
        _ = (5 : ℝ) ^ p * ((N_K : ℝ) ^ (29 : ℕ)) ^ p :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNK_posR.le]; norm_cast
    have hcard := card_latticeBox_four_scaleN (d := d) hNK_pos
    calc ∑ x ∈ Λ, (1 + ‖x‖) ^ p * ‖u x‖
        ≤ ∑ _x ∈ Λ, (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * p) := Finset.sum_le_sum hterm
      _ = (Λ.card : ℝ) * ((5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * p)) := by simp
      _ ≤ ((9 : ℝ) ^ d * (N_K : ℝ) ^ (29 * d)) * ((5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * p)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (9 : ℝ) ^ d * (5 : ℝ) ^ p * ((N_K : ℝ) ^ (29 * p) * (N_K : ℝ) ^ (29 * d)) := by ring
      _ = (9 : ℝ) ^ d * (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * (p + (d : ℝ))) := by
          rw [← Real.rpow_natCast (N_K : ℝ) (29 * d), ← Real.rpow_add hNK_posR]
          congr 2; push_cast; ring
  have htail_le :
      (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖)) ≤
      ENNReal.ofReal ((rowsConst d (α₁ / 60 - p)).toReal * (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) := by
    have hle_rows :
        (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖)) ≤
        rowsConst d (α₁ / 60 - p) := by
      calc (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖))
          ≤ ∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ (-(α₁ / 60 - p))) := by
            refine tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal ?_
            have hx_gt : 4 * (N_K : ℝ) ^ (29 : ℕ) < ‖x.1‖ := by
              by_contra hle; push Not at hle
              refine x.2 (mem_latticeBoxFinset_of_norm_le ?_)
              simpa [Λ, Nat.cast_mul, Nat.cast_pow] using hle
            have h1pos : 0 < 1 + ‖x.1‖ := by linarith [norm_nonneg x.1]
            calc (1 + ‖x.1‖) ^ p * ‖u x.1‖
                ≤ (1 + ‖x.1‖) ^ p * (1 + ‖x.1‖) ^ (-(α₁ / 60)) :=
                  mul_le_mul_of_nonneg_left (hdec x.1 hx_gt).le (by positivity)
              _ = (1 + ‖x.1‖) ^ (-(α₁ / 60 - p)) := by
                  rw [← Real.rpow_add h1pos]; congr 1; ring
        _ ≤ ∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(α₁ / 60 - p))) :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun x : Fin d → ℤ ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (-(α₁ / 60 - p))))
        _ = rowsConst d (α₁ / 60 - p) := (rowsConst_def d _).symm
    have hpow_ge1 : (1 : ℝ) ≤ (N_K : ℝ) ^ (29 * (p + (d : ℝ))) :=
      Real.one_le_rpow hNK_1 (by positivity)
    calc (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖))
        ≤ rowsConst d (α₁ / 60 - p) := hle_rows
      _ = ENNReal.ofReal (rowsConst d (α₁ / 60 - p)).toReal :=
          (ENNReal.ofReal_toReal (rowsConst_lt_top d hβ).ne).symm
      _ ≤ ENNReal.ofReal ((rowsConst d (α₁ / 60 - p)).toReal *
            (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg hpow_ge1)
  rw [hsplit]
  calc (∑ x ∈ Λ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖u x‖)) +
        (∑' x : {y : Fin d → ℤ // y ∉ Λ}, ENNReal.ofReal ((1 + ‖x.1‖) ^ p * ‖u x.1‖))
      ≤ ENNReal.ofReal ((9 : ℝ) ^ d * (5 : ℝ) ^ p * (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) +
          ENNReal.ofReal ((rowsConst d (α₁ / 60 - p)).toReal *
            (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) := add_le_add hbox_le htail_le
    _ = ENNReal.ofReal (((9 : ℝ) ^ d * (5 : ℝ) ^ p + (rowsConst d (α₁ / 60 - p)).toReal) *
          (N_K : ℝ) ^ (29 * (p + (d : ℝ)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end EigenbasisEstimates

/-! ### 4. Polynomially Dynamical Localization (`theorem_adl`) & Concrete Witness -/

section DynamicalLoc

variable {d : ℕ}

/-- Polynomially dynamical localization (`Theorem 1.3` / `\ref{adl}`): under `1 ≤ d < α₀ < τ`,
`2200 * τ < α₁`, `d < τ₁ < τ`, `0 < γ`, cosine-type potential `v`, and hopping bound `W_norm ≥ 0`,
there exists `ε_bound > 0` such that for every `p ∈ (0, α₁ / 60 - 2 d)` there is a constant
`C = C(α₁, p, d) > 0` satisfying
`sup_{t ∈ ℝ} ∑' n, (1 + ‖n‖)^p * ‖⟪e^{i t H(θ)} δ_0, δ_n⟫‖`
`≤ C * max (A^{-29(p+2d)/τ}) (ε₀^{-29(p+2d)/τ})`
for every Diophantine `ω`, `0 < ε₀ ≤ ε_bound`, `‖ε‖ ≤ ε₀`, `A ∈ (0, 1)`, and `θ ∈ Θ^*_{τ₁, A}`
with `H(θ)` self-adjoint. -/
theorem theorem_adl {R κ₁ κ₂ τ τ₁ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hdτ₁ : (d : ℝ) < τ₁) (hτ₁ : τ₁ < τ) (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {p : ℝ}, 0 < p → p < α₁ / 60 - 2 * (d : ℝ) →
      ∃ C > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
        IsDiophantine τ γ ω →
        (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
        sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
        0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
        ∀ {A : ℝ} (θ : ℝ), 0 < A → A < 1 →
          (∀ n : Fin d → ℤ, n ≠ 0 →
            A / ‖n‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega n ω)) →
          (hSA : IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) →
          let H := qpHamiltonian v ω φ ε (θ : ℂ)
          let B := C * max (A ^ (-(29 * (p + 2 * (d : ℝ)) / τ)))
                           (ε₀ ^ (-(29 * (p + 2 * (d : ℝ)) / τ)))
          (∀ t : ℝ,
            Summable (fun n : Fin d → ℤ ↦
              (1 + ‖n‖) ^ p *
                ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)),
                  deltaBasis n⟫_ℂ‖) ∧
            (∑' n : Fin d → ℤ,
              (1 + ‖n‖) ^ p *
                ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)),
                  deltaBasis n⟫_ℂ‖) ≤ B) ∧
          sSup (Set.range fun t : ℝ ↦
            ∑' n : Fin d → ℤ,
              (1 + ‖n‖) ^ p *
                ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)),
                  deltaBasis n⟫_ℂ‖) ≤ B := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hτ_pos : 0 < τ := hd_pos.trans (hdα₀.trans hα₀)
  have hτ₁0 : 0 < τ₁ := hd_pos.trans hdτ₁
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hα₁_d : 2200 * (d : ℝ) < α₁ := by linarith [hdα₀.trans hα₀]
  obtain ⟨ε_pp, hε_pp, hPP⟩ :=
    purePoint_of_diophantine_doublePhase (d := d) hv hd hdα₀ hα₀ hα₁ hdτ₁ hτ₁ hγ hW0
  obtain ⟨ε_strip, hε_strip, hStrip⟩ := eigenvector_mem_image_complexStrip (d := d) hv hdα₀ hW0
  obtain ⟨ε_ind, hε_ind, hInd⟩ := theorem_ind (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_geom, hε_geom, hGeom⟩ := exists_eps_geom_bounds hτ_pos hγ
  obtain ⟨ε_res, hε_res, hRes⟩ :=
    exists_resonant_near_origin_of_lower_bound (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_ann, hε_ann, hAnn⟩ :=
    annulus_decay_of_hierarchy (d := d) hv hd hdα₀ hα₀ hα₁ hτ₁0 hτ₁ hγ hW0
  let R_tail : ℝ := (rowsConst d ((d : ℝ) + 1)).toReal
  let B_tail : ℝ := (2 * (R_tail + 1)) ^ (30 * τ)
  obtain ⟨ε_tail, hε_tail, hTail_eps⟩ := exists_eps_bound_of_ratio_bound hγ B_tail
  let ε_bound : ℝ :=
    min (min (min ε_pp ε_strip) (min ε_ind ε_geom)) (min (min ε_res ε_ann) (min ε_tail 1))
  refine ⟨ε_bound, by dsimp only [ε_bound]; positivity, ?_⟩
  intro p hp hp_ub
  let C₁ : ℝ := (9 : ℝ) ^ d * (5 : ℝ) ^ p + (rowsConst d (α₁ / 60 - p)).toReal
  let C : ℝ := 2 * (9 : ℝ) ^ d * C₁ * (1 + 2 * (2 : ℝ) ^ (α₁ / 2))
  have hC₁_pos : 0 < C₁ := add_pos_of_pos_of_nonneg (by positivity) ENNReal.toReal_nonneg
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε A θ hA_pos hA_lt1 hdp hSA H B
  have hle_pp : ε₀ ≤ ε_pp :=
    ((hle.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_strip : ε₀ ≤ ε_strip :=
    ((hle.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_ind : ε₀ ≤ ε_ind :=
    ((hle.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hle_geom : ε₀ ≤ ε_geom :=
    ((hle.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hle_res : ε₀ ≤ ε_res :=
    ((hle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_ann : ε₀ ≤ ε_ann :=
    ((hle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_tail : ε₀ ≤ ε_tail :=
    ((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε1 : ε₀ ≤ 1 :=
    ((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε₀ hε₀ hle_geom
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  have hmono := scaleN_strictMono_of_five_lt hτ_pos hγ hε₀ hδ0 hN_grow
  have hN1_pos : 1 ≤ scaleN τ γ ε₀ 1 := scaleN_pos hτ_pos hγ hε₀ hδ0 1
  -- Step 1: Pure-point spectrum and orthonormal eigenbasis
  have hpp : (H.realSpectralPVM hSA).purePointSubspace = ⊤ :=
    hPP hω hφ hW hε₀ hle_pp hε θ hA_pos hA_lt1 hdp hSA
  obtain ⟨φ_eig, E_eig, heig⟩ := exists_orthonormalBasis_eigenvectors_of_purePoint hd H hSA hpp
  -- Step 2: Scale `m` for `A` and tail decay on `I_j`
  obtain ⟨m, hm_lt, hm_ge⟩ := exists_scale_delta_bracket hγ hε₀ hδ0 hA_pos
  let I : ℕ → Set (Fin d → ℤ) := fun j ↦
    {q : Fin d → ℤ | (scaleN τ γ ε₀ j : ℝ) ^ (-15 * α₁) < ‖φ_eig q 0‖}
  have hI_mono {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) : I j₁ ⊆ I j₂ := by
    intro q hq
    have hpos : (0 : ℝ) < (scaleN τ γ ε₀ j₁ : ℝ) :=
      Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε₀ hδ0 j₁)
    have hleN : (scaleN τ γ ε₀ j₁ : ℝ) ≤ (scaleN τ γ ε₀ j₂ : ℝ) :=
      Nat.cast_le.mpr (hmono.monotone h12)
    exact (Real.rpow_le_rpow_of_nonpos hpos hleN (by linarith)).trans_lt hq
  have hW_α₀ : sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_mono (by linarith) _).trans hW
  have hdec_I (j : ℕ) (hj : 1 ≤ j) (q : Fin d → ℤ) (hq : q ∈ I j) (x : Fin d → ℤ)
      (hx : 4 * (scaleN τ γ ε₀ (max m j) : ℝ) ^ (29 : ℕ) < ‖x‖) :
      ‖φ_eig q x‖ < (1 + ‖x‖) ^ (-(α₁ / 60)) := by
    have hnorm1 : ‖φ_eig q‖ = 1 := φ_eig.orthonormal.1 q
    have hq_ne : φ_eig q ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
    obtain ⟨θ₀, hθ₀, hE⟩ := hStrip θ hφ hW_α₀ (hε.trans hle_strip) hq_ne (heig q)
    obtain ⟨H_q, _, hPq⟩ := hInd hω hφ hW hε₀ hle_ind hε hθ₀ hE.symm
    have hpoly_q (n : Fin d → ℤ) : ‖φ_eig q n‖ ≤ 1 * (1 + ‖n‖) ^ d := by
      rw [one_mul]
      exact ((norm_apply_le_norm_l2 (φ_eig q) n).trans_eq hnorm1).trans
        (one_le_pow₀ (by linarith [norm_nonneg n]))
    have heq_q := shiftedOp_eq_zero_of_eigenvector (heig q)
    obtain ⟨s, hsK, hxs_lb, hxs_ub⟩ :=
      exists_annulus_scale_of_gt hτ_pos hγ hε₀ hδ0 hN_grow (max m j) hx
    have hsj : j ≤ s := (le_max_right m j).trans hsK
    have hsm : m ≤ s := (le_max_left m j).trans hsK
    have hs1 : 1 ≤ s := hj.trans hsj
    have hres_s : ∃ k₀ ∈ QSet H_q ω γ ε₀ θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      have hNj_pos : (0 : ℝ) < (scaleN τ γ ε₀ j : ℝ) :=
        Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε₀ hδ0 j)
      have hNj_le : (scaleN τ γ ε₀ j : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) :=
        Nat.cast_le.mpr (hmono.monotone hsj)
      refine hRes hω hφ hW hε₀ hle_res hε hPq zero_lt_one hpoly_q heq_q hs1
        (by rw [norm_zero, mul_zero]; positivity) ?_
      rw [one_mul]
      exact ((Real.rpow_le_rpow_of_nonpos hNj_pos hNj_le (by linarith)).trans_lt hq).le
    have hδ_le_A : (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 30) ≤ A :=
      (Real.rpow_le_rpow (deltaSeq_pos hγ hε₀ s).le
        (deltaSeq_antitone hγ hε₀ hδ0 hsm) (by norm_num)).trans hm_lt.le
    have hdp_s : ∀ k : Fin d → ℤ, (scaleN τ γ ε₀ s : ℝ) ≤ ‖k‖ →
        ‖k‖ ≤ 11 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 →
        A / ‖k‖ ^ τ₁ < torusRealNorm (2 * θ + dotOmega k ω) := fun k hk _ ↦ by
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; rw [norm_zero] at hk
        have hpos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
          Nat.cast_pos.mpr (scaleN_pos hτ_pos hγ hε₀ hδ0 s)
        linarith
      exact hdp k hk0
    have hxs_ub8 : ‖x‖ ≤ 8 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 :=
      hxs_ub.trans (by linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 by positivity])
    simpa only [one_mul] using hAnn hω hφ hW hε₀ hle_ann hε hPq hA_pos zero_lt_one hpoly_q
      heq_q hs1 hδ_le_A hres_s hdp_s x hxs_lb hxs_ub8
  -- Step 3: Hilbert–Schmidt cardinality bound on `I j` for every `j ≥ 1`
  have hR_tail_bound : 2 * R_tail ≤ 4 * (scaleN τ γ ε₀ 1 : ℝ) ^ (29 : ℕ) := by
    have hrat_gt : B_tail < γ / deltaSeq γ ε₀ 0 := (hTail_eps ε₀ hε₀ hle_tail).1
    have h2R_pos : 0 < 2 * (R_tail + 1) := by dsimp only [R_tail]; positivity
    have hlt_pow : 2 * (R_tail + 1) < (γ / deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / (30 * τ)) := by
      calc 2 * (R_tail + 1)
          = B_tail ^ ((1 : ℝ) / (30 * τ)) := by
            dsimp only [B_tail]; rw [← Real.rpow_mul h2R_pos.le, mul_one_div_cancel (by positivity),
              Real.rpow_one]
        _ < (γ / deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / (30 * τ)) :=
            Real.rpow_lt_rpow (by dsimp only [B_tail]; positivity) hrat_gt (by positivity)
    have hle_2N1 := rpow_le_two_mul_scaleN hτ_pos hγ hε₀ hδ0 0
    have hN1_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) := Nat.one_le_cast.mpr hN1_pos
    have hN1_29 : (scaleN τ γ ε₀ 1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) ^ (29 : ℕ) :=
      le_self_pow₀ hN1_1 (by omega : 29 ≠ 0)
    linarith
  have hHS (j : ℕ) (hj : 1 ≤ j) :
      ∃ hfin : (I j).Finite,
        (hfin.toFinset.card : ℝ) ≤ 2 * (9 : ℝ) ^ d * (scaleN τ γ ε₀ (max m j) : ℝ) ^ (29 * d) :=
    hilbert_schmidt_card_bound hd hα₁_d φ_eig hN1_pos
      (hmono.monotone (hj.trans (le_max_right m j))) hR_tail_bound (hdec_I j hj)
  -- Step 4: Weighted `ℓ¹` bound and summation over `q` in `ℝ≥0∞`
  let g : (Fin d → ℤ) → ℝ≥0∞ := fun q ↦
    (∑' x : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x‖) ^ p * ‖φ_eig q x‖)) *
      ENNReal.ofReal ‖φ_eig q 0‖
  let M : ℕ := max m 1
  have hM1 : 1 ≤ M := le_max_right m 1
  let hfin_I : ∀ j : ℕ, 1 ≤ j → (I j).Finite := fun j hj ↦ (hHS j hj).choose
  have hcard_I (j : ℕ) (hj : 1 ≤ j) :
      ((hfin_I j hj).toFinset.card : ℝ) ≤
        2 * (9 : ℝ) ^ d * (scaleN τ γ ε₀ (max m j) : ℝ) ^ (29 * d) := (hHS j hj).choose_spec
  let J₀ : Finset (Fin d → ℤ) := (hfin_I M hM1).toFinset
  let D : ℕ → Finset (Fin d → ℤ) := fun k ↦
    (hfin_I (M + k + 1) (by omega)).toFinset \ (hfin_I (M + k) (by omega)).toFinset
  have hcov (q : Fin d → ℤ) :
      g q ≤ (if q ∈ J₀ then g q else 0) + ∑' k : ℕ, if q ∈ D k then g q else 0 := by
    by_cases hq0 : q ∈ J₀
    · simp only [hq0, ↓reduceIte]; exact le_self_add
    · by_cases hφ0 : φ_eig q 0 = 0
      · simp [g, hφ0]
      · have hpos0 : 0 < ‖φ_eig q 0‖ := norm_pos_iff.mpr hφ0
        have htend_N : Tendsto (fun s : ℕ ↦ (scaleN τ γ ε₀ s : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
        have hex : ∃ s : ℕ, 1 ≤ s ∧ q ∈ I s := by
          have hev : ∀ᶠ s : ℕ in atTop, (scaleN τ γ ε₀ s : ℝ) ^ (-15 * α₁) < ‖φ_eig q 0‖ := by
            have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < 15 * α₁)).comp
              htend_N).eventually (gt_mem_nhds hpos0)
            exact h1.mono fun s hs ↦ by simpa [neg_mul] using hs
          exact ((eventually_ge_atTop 1).and hev).exists
        let j : ℕ := Nat.find hex
        have hj_spec : 1 ≤ j ∧ q ∈ I j := Nat.find_spec hex
        have hq_not_M : q ∉ I M := fun h ↦ hq0 ((hfin_I M hM1).mem_toFinset.mpr h)
        have hM_lt_j : M < j := by
          by_contra hle; push Not at hle
          exact hq_not_M (hI_mono hle hj_spec.2)
        let k : ℕ := j - (M + 1)
        have hj_eq : j = M + k + 1 := by omega
        have hq_not_prev : q ∉ I (M + k) := by
          intro hprev
          exact Nat.find_min hex (by omega : M + k < j) ⟨by omega, hprev⟩
        have hq_Dk : q ∈ D k := by
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · exact (hfin_I (M + k + 1) (by omega)).mem_toFinset.mpr (hj_eq ▸ hj_spec.2)
          · intro hmem; exact hq_not_prev ((hfin_I (M + k) (by omega)).mem_toFinset.mp hmem)
        calc g q = if q ∈ D k then g q else 0 := by simp [hq_Dk]
          _ ≤ ∑' k' : ℕ, if q ∈ D k' then g q else 0 :=
              le_tsum (fun k' ↦ if q ∈ D k' then g q else 0) k
          _ ≤ (if q ∈ J₀ then g q else 0) + ∑' k' : ℕ, if q ∈ D k' then g q else 0 := le_add_self
  -- Bound the `J₀` block sum
  have hNM_pos : 1 ≤ scaleN τ γ ε₀ M := scaleN_pos hτ_pos hγ hε₀ hδ0 M
  have hNM_posR : (0 : ℝ) < (scaleN τ γ ε₀ M : ℝ) := Nat.cast_pos.mpr hNM_pos
  have hsum_J₀ : (∑ q ∈ J₀, g q) ≤
      ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ)))) := by
    have hmax_M : max m M = M := max_eq_right (le_max_left m 1)
    have hterm (q : Fin d → ℤ) (hq : q ∈ J₀) :
        g q ≤ ENNReal.ofReal (C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ)))) := by
      have hqI : q ∈ I M := (hfin_I M hM1).mem_toFinset.mp hq
      have h1 := weighted_l1_bound_of_tail_decay hp hp_ub hNM_pos (φ_eig.orthonormal.1 q)
        (by simpa [hmax_M] using hdec_I M hM1 q hqI)
      have h0le1 : ENNReal.ofReal ‖φ_eig q 0‖ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          ((norm_apply_le_norm_l2 (φ_eig q) 0).trans_eq (φ_eig.orthonormal.1 q))
      exact (mul_le_mul' h1 h0le1).trans_eq (mul_one _)
    calc ∑ q ∈ J₀, g q
        ≤ ∑ _q ∈ J₀, ENNReal.ofReal (C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal ((J₀.card : ℝ) * (C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ *
            (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcardM := hcard_I M hM1
          rw [hmax_M] at hcardM
          calc (J₀.card : ℝ) * (C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ))))
              ≤ (2 * (9 : ℝ) ^ d * (scaleN τ γ ε₀ M : ℝ) ^ (29 * d)) *
                  (C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcardM (by positivity)
            _ = 2 * (9 : ℝ) ^ d * C₁ *
                  ((scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + (d : ℝ))) *
                    (scaleN τ γ ε₀ M : ℝ) ^ (29 * d)) := by ring
            _ = 2 * (9 : ℝ) ^ d * C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ))) := by
                rw [← Real.rpow_natCast (scaleN τ γ ε₀ M : ℝ) (29 * d),
                  ← Real.rpow_add hNM_posR]
                congr 2; push_cast; ring
  -- Bound each `D k` shell sum
  have hsum_D (k : ℕ) : (∑ q ∈ D k, g q) ≤
      ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * (1 / 2 : ℝ) ^ k) := by
    let j : ℕ := M + k + 1
    have hj2 : 2 ≤ j := by omega
    have hj1 : 1 ≤ j := by omega
    have hmax_j : max m j = j := max_eq_right (by omega)
    have hNj_pos : 1 ≤ scaleN τ γ ε₀ j := scaleN_pos hτ_pos hγ hε₀ hδ0 j
    have hNj_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ j : ℝ) := Nat.one_le_cast.mpr hNj_pos
    have hNj_posR : (0 : ℝ) < (scaleN τ γ ε₀ j : ℝ) := zero_lt_one.trans_le hNj_1
    have hterm (q : Fin d → ℤ) (hq : q ∈ D k) :
        g q ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (α₁ / 2) *
          (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2)) := by
      have hmem := Finset.mem_sdiff.mp hq
      have hqI : q ∈ I j := (hfin_I j hj1).mem_toFinset.mp hmem.1
      have hq_not_prev : q ∉ I (j - 1) := by
        intro hp'; exact hmem.2 ((hfin_I (M + k) (by omega)).mem_toFinset.mpr hp')
      have hq0_le : ‖φ_eig q 0‖ ≤ (2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2)) := by
        have hle_prev : ‖φ_eig q 0‖ ≤ (scaleN τ γ ε₀ (j - 1) : ℝ) ^ (-15 * α₁) := by
          by_contra hlt; push Not at hlt; exact hq_not_prev hlt
        exact hle_prev.trans (scaleN_rpow_neg_fifteen_le hτ_pos hγ hε₀ hδ0 hα₁_pos hN_grow hj2)
      have h1 := weighted_l1_bound_of_tail_decay hp hp_ub hNj_pos (φ_eig.orthonormal.1 q)
        (by simpa [hmax_j] using hdec_I j hj1 q hqI)
      calc g q ≤ ENNReal.ofReal (C₁ * (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)))) *
              ENNReal.ofReal ((2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2))) :=
            mul_le_mul' h1 (ENNReal.ofReal_le_ofReal hq0_le)
        _ = ENNReal.ofReal (C₁ * (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ))) *
              ((2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2)))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (C₁ * (2 : ℝ) ^ (α₁ / 2) *
              (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2)) := by
            congr 1
            rw [show C₁ * (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ))) *
                ((2 : ℝ) ^ (α₁ / 2) * (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2))) =
                C₁ * (2 : ℝ) ^ (α₁ / 2) *
                  ((scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ))) *
                    (scaleN τ γ ε₀ j : ℝ) ^ (-(α₁ / 2))) by ring,
              ← Real.rpow_add hNj_posR, ← sub_eq_add_neg]
    have hD_card : ((D k).card : ℝ) ≤ 2 * (9 : ℝ) ^ d * (scaleN τ γ ε₀ j : ℝ) ^ (29 * d) := by
      have hsub : (D k).card ≤ (hfin_I j hj1).toFinset.card :=
        Finset.card_le_card Finset.sdiff_subset
      have hc := hcard_I j hj1
      rw [hmax_j] at hc
      exact (Nat.cast_le.mpr hsub).trans hc
    have hexp_le : 29 * (p + 2 * (d : ℝ)) - α₁ / 2 ≤ -1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hNj_decay :
        (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + 2 * (d : ℝ)) - α₁ / 2) ≤ (1 / 2 : ℝ) ^ k := by
      have h2j : (2 : ℝ) ^ j ≤ (scaleN τ γ ε₀ j : ℝ) :=
        scaleN_two_pow_le hτ_pos hγ hε₀ hδ0 hN_grow j
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + 2 * (d : ℝ)) - α₁ / 2)
          ≤ (scaleN τ γ ε₀ j : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNj_1 hexp_le
        _ = ((scaleN τ γ ε₀ j : ℝ))⁻¹ := Real.rpow_neg_one _
        _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (h2k.trans h2j)
        _ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
    calc ∑ q ∈ D k, g q
        ≤ ∑ _q ∈ D k, ENNReal.ofReal (C₁ * (2 : ℝ) ^ (α₁ / 2) *
            (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2)) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((D k).card : ℝ) * (C₁ * (2 : ℝ) ^ (α₁ / 2) *
            (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * (1 / 2 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((D k).card : ℝ) * (C₁ * (2 : ℝ) ^ (α₁ / 2) *
                  (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2))
              ≤ (2 * (9 : ℝ) ^ d * (scaleN τ γ ε₀ j : ℝ) ^ (29 * d)) *
                  (C₁ * (2 : ℝ) ^ (α₁ / 2) *
                    (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2)) :=
                mul_le_mul_of_nonneg_right hD_card (by positivity)
            _ = 2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) *
                  ((scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + (d : ℝ)) - α₁ / 2) *
                    (scaleN τ γ ε₀ j : ℝ) ^ (29 * d)) := by ring
            _ = 2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) *
                  (scaleN τ γ ε₀ j : ℝ) ^ (29 * (p + 2 * (d : ℝ)) - α₁ / 2) := by
                rw [← Real.rpow_natCast (scaleN τ γ ε₀ j : ℝ) (29 * d),
                  ← Real.rpow_add hNj_posR]
                congr 2; push_cast; ring
            _ ≤ 2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hNj_decay (by positivity)
  -- Sum over `k` and compare `N_M` with `max (A^{-1/τ}) (ε₀^{-1/τ})`
  let M_pow : ℝ :=
    max (A ^ (-(29 * (p + 2 * (d : ℝ)) / τ))) (ε₀ ^ (-(29 * (p + 2 * (d : ℝ)) / τ)))
  have h1_le_Mpow : 1 ≤ M_pow := by
    have hA_ge1 : 1 ≤ A ^ (-(29 * (p + 2 * (d : ℝ)) / τ)) := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos hA_pos hA_lt1.le (by positivity |> neg_nonpos.mpr :
          -(29 * (p + 2 * (d : ℝ)) / τ) ≤ 0)
    exact hA_ge1.trans (le_max_left _ _)
  have hNM_le_Mpow : (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ))) ≤ M_pow := by
    by_cases hm0 : m = 0
    · have hM_eq : M = 1 := by simp [M, hm0]
      rw [hM_eq]
      have h1 := scaleN_one_le_eps_rpow hτ_pos hγ hγ1 hε₀ hε1
      calc (scaleN τ γ ε₀ 1 : ℝ) ^ (29 * (p + 2 * (d : ℝ)))
          ≤ (ε₀ ^ (-(1 / τ))) ^ (29 * (p + 2 * (d : ℝ))) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
        _ = ε₀ ^ (-(29 * (p + 2 * (d : ℝ)) / τ)) := by
            rw [← Real.rpow_mul hε₀.le]; congr 1; ring
        _ ≤ M_pow := le_max_right _ _
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hM_eq : M = m := max_eq_left hm1
      rw [hM_eq]
      have h1 := scaleN_le_inv_rpow_of_le_delta hτ_pos hγ hγ1 hε₀ hA_pos hm1 (hm_ge hm1)
      calc (scaleN τ γ ε₀ m : ℝ) ^ (29 * (p + 2 * (d : ℝ)))
          ≤ (A ^ (-(1 / τ))) ^ (29 * (p + 2 * (d : ℝ))) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
        _ = A ^ (-(29 * (p + 2 * (d : ℝ)) / τ)) := by
            rw [← Real.rpow_mul hA_pos.le]; congr 1; ring
        _ ≤ M_pow := le_max_left _ _
  have hsum_D_total : (∑' k : ℕ, ∑ q ∈ D k, g q) ≤
      ENNReal.ofReal (4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2)) := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑' k : ℕ, ∑ q ∈ D k, g q
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * (1 / 2 : ℝ) ^ k) :=
          tsum_le_tsum hsum_D
      _ = ENNReal.ofReal (∑' k : ℕ, 2 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * (1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgeom.mul_left _)).symm
      _ = ENNReal.ofReal (4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2)) := by
          rw [tsum_mul_left, tsum_geometric_two]; congr 1; ring
  have hB_eq : B = C * M_pow := rfl
  have hB_nn : 0 ≤ B := mul_nonneg hC_pos.le (zero_le_one.trans h1_le_Mpow)
  have htotal_q : (∑' q : Fin d → ℤ, g q) ≤ ENNReal.ofReal B := by
    have htsum_ite (S : Finset (Fin d → ℤ)) :
        (∑' q : Fin d → ℤ, if q ∈ S then g q else 0) = ∑ q ∈ S, g q := by
      rw [tsum_eq_sum (s := S) fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [hq]
    calc ∑' q : Fin d → ℤ, g q
        ≤ ∑' q : Fin d → ℤ,
            ((if q ∈ J₀ then g q else 0) + ∑' k : ℕ, if q ∈ D k then g q else 0) :=
          tsum_le_tsum hcov
      _ = (∑' q : Fin d → ℤ, if q ∈ J₀ then g q else 0) +
            ∑' q : Fin d → ℤ, ∑' k : ℕ, if q ∈ D k then g q else 0 := tsum_add
      _ = (∑ q ∈ J₀, g q) + ∑' k : ℕ, ∑ q ∈ D k, g q := by
          rw [htsum_ite J₀, tsum_comm]; simp_rw [htsum_ite]
      _ ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ)))) +
            ENNReal.ofReal (4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2)) :=
          add_le_add hsum_J₀ hsum_D_total
      _ = ENNReal.ofReal (2 * (9 : ℝ) ^ d * C₁ *
            (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ))) +
            4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal B := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 * (9 : ℝ) ^ d * C₁ * (scaleN τ γ ε₀ M : ℝ) ^ (29 * (p + 2 * (d : ℝ))) ≤
              2 * (9 : ℝ) ^ d * C₁ * M_pow :=
            mul_le_mul_of_nonneg_left hNM_le_Mpow (by positivity)
          have h2 : 4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) ≤
              4 * (9 : ℝ) ^ d * C₁ * (2 : ℝ) ^ (α₁ / 2) * M_pow :=
            le_mul_of_one_le_right (by positivity) h1_le_Mpow
          rw [hB_eq]; dsimp only [C]; linarith
  -- Tonelli bridge to Schrödinger time evolution
  have htime (t : ℝ) :
      Summable (fun n : Fin d → ℤ ↦
        (1 + ‖n‖) ^ p *
          ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)), deltaBasis n⟫_ℂ‖) ∧
      (∑' n : Fin d → ℤ,
        (1 + ‖n‖) ^ p *
          ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)), deltaBasis n⟫_ℂ‖) ≤ B := by
    let f_t : (Fin d → ℤ) → ℝ := fun n ↦
      (1 + ‖n‖) ^ p *
        ‖⟪H.schrodingerGroup hSA (-t) (deltaBasis (0 : Fin d → ℤ)), deltaBasis n⟫_ℂ‖
    have hf_nn (n : Fin d → ℤ) : 0 ≤ f_t n := by positivity
    have hprod_sum (n : Fin d → ℤ) : Summable fun q : Fin d → ℤ ↦ ‖φ_eig q 0‖ * ‖φ_eig q n‖ := by
      have h0 : Summable fun q : Fin d → ℤ ↦ ‖φ_eig q 0‖ ^ 2 :=
        (φ_eig.summable_norm_sq_inner (deltaBasis 0)).congr fun q ↦ by
          rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]
      have hn : Summable fun q : Fin d → ℤ ↦ ‖φ_eig q n‖ ^ 2 :=
        (φ_eig.summable_norm_sq_inner (deltaBasis n)).congr fun q ↦ by
          rw [← inner_conj_symm, inner_deltaBasis_left, RCLike.norm_conj]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun q ↦ by nlinarith [sq_nonneg (‖φ_eig q 0‖ - ‖φ_eig q n‖)])
        ((h0.add hn).mul_left (1 / 2 : ℝ))
    have henn_le : (∑' n : Fin d → ℤ, ENNReal.ofReal (f_t n)) ≤ ENNReal.ofReal B := by
      calc ∑' n : Fin d → ℤ, ENNReal.ofReal (f_t n)
          ≤ ∑' n : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖n‖) ^ p * ∑' q : Fin d → ℤ, ‖φ_eig q 0‖ * ‖φ_eig q n‖) := by
            refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left
              (norm_inner_schrodingerGroup_le_tsum H hSA φ_eig E_eig heig t 0 n) (by positivity)
        _ = ∑' n : Fin d → ℤ, ∑' q : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖n‖) ^ p * ‖φ_eig q n‖) * ENNReal.ofReal ‖φ_eig q 0‖ := by
            refine tsum_congr fun n ↦ ?_
            rw [← tsum_mul_left,
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((hprod_sum n).mul_left _)]
            refine tsum_congr fun q ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ∑' q : Fin d → ℤ, ∑' n : Fin d → ℤ,
              ENNReal.ofReal ((1 + ‖n‖) ^ p * ‖φ_eig q n‖) * ENNReal.ofReal ‖φ_eig q 0‖ :=
            tsum_comm
        _ = ∑' q : Fin d → ℤ, g q := tsum_congr fun q ↦ ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal B := htotal_q
    have hne_top : (∑' n : Fin d → ℤ, ENNReal.ofReal (f_t n)) ≠ ⊤ :=
      (henn_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hsum_t : Summable f_t :=
      (ENNReal.summable_toReal hne_top).congr fun n ↦ ENNReal.toReal_ofReal (hf_nn n)
    refine ⟨hsum_t, ?_⟩
    have hofReal : ENNReal.ofReal (∑' n : Fin d → ℤ, f_t n) ≤ ENNReal.ofReal B := by
      rwa [ENNReal.ofReal_tsum_of_nonneg hf_nn hsum_t]
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hofReal
  refine ⟨htime, csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (htime t).2

/-- Concrete `d = 1` intended-domain witness for polynomially dynamical localization on
`(amoPotential, amoOmega, amoHopping 5005)` (`α₀ = 3 / 2`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`,
`τ₁ = 7 / 4`, `p = 1`). -/
theorem amo_theorem_adl_witness :
    ∃ ε_bound > 0, ∃ C > 0, ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ : ℝ,
      ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε_bound →
        let H := qpHamiltonian amoPotential amoOmega (amoHopping 5005) (ε : ℂ) (θ : ℂ)
        let hSA := isSelfAdjoint_amoHamiltonian_5005 ε θ
        let B := C * max (A ^ (-(29 * ((1 : ℝ) + 2 * ((1 : ℕ) : ℝ)) / 2)))
                         (|ε| ^ (-(29 * ((1 : ℝ) + 2 * ((1 : ℕ) : ℝ)) / 2)))
        (∀ t : ℝ,
          Summable (fun n : Fin 1 → ℤ ↦
            (1 + ‖n‖) ^ (1 : ℝ) *
              ‖⟪H.schrodingerGroup hSA (-t)
                (deltaBasis (0 : Fin 1 → ℤ)), deltaBasis n⟫_ℂ‖) ∧
          (∑' n : Fin 1 → ℤ,
            (1 + ‖n‖) ^ (1 : ℝ) *
              ‖⟪H.schrodingerGroup hSA (-t)
                (deltaBasis (0 : Fin 1 → ℤ)), deltaBasis n⟫_ℂ‖) ≤ B) ∧
        sSup (Set.range fun t : ℝ ↦
          ∑' n : Fin 1 → ℤ,
            (1 + ‖n‖) ^ (1 : ℝ) *
              ‖⟪H.schrodingerGroup hSA (-t)
                (deltaBasis (0 : Fin 1 → ℤ)), deltaBasis n⟫_ℂ‖) ≤ B := by
  let W_norm : ℝ := (sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005))).toReal
  have hW_eq : sobolevNorm (5000 + 3 / 2) (hoppingOp (amoHopping 5005)) = ENNReal.ofReal W_norm :=
    (ENNReal.ofReal_toReal sobolevNorm_hoppingOp_amoHopping_5005_lt_top.ne).symm
  obtain ⟨ε_bound, hε_bound, hAdl⟩ := theorem_adl (d := 1)
    isCosineTypePotentialOn_amoPotential le_rfl (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : 2200 * 2 < (5000 : ℝ))
    (by norm_num : ((1 : ℕ) : ℝ) < 7 / 4) (by norm_num : (7 / 4 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) ENNReal.toReal_nonneg
  obtain ⟨C, hC_pos, hC⟩ := hAdl (p := 1) (by norm_num) (by norm_num)
  obtain ⟨A, ⟨hA_pos, hA_lt1⟩, θ, hdp⟩ := exists_diophantine_doublePhase_amoOmega
  refine ⟨ε_bound, hε_bound, C, hC_pos, A, ⟨hA_pos, hA_lt1⟩, θ, fun ε hε_pos hε_le ↦ ?_⟩
  have hεC : ‖(ε : ℂ)‖ ≤ |ε| := by simp [Complex.norm_real, Real.norm_eq_abs]
  exact hC isDiophantine_amoOmega (amoHopping_l1_lt_top (by norm_num)) hW_eq.le
    hε_pos hε_le hεC θ hA_pos hA_lt1 hdp (isSelfAdjoint_amoHamiltonian_5005 ε θ)

end DynamicalLoc

end Papers.arxiv_2408_01913
