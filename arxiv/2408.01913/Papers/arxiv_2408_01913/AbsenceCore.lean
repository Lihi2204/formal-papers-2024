module

public import Papers.arxiv_2408_01913.AubryDual
public import Papers.arxiv_2408_01913.OperatorBridge
public import Papers.arxiv_2408_01913.ScaleResonance
public import Papers.arxiv_2408_01913.ShnolTheorem
public import Papers.arxiv_2408_01913.Step23Patch

/-!
# Borel–Cantelli Resonance Exclusion and Absence of Eigenvalues for Aubry Dual Operators

Establishes the scale-hierarchy specialization of Borel–Cantelli resonance exclusion (`Lemma 8.1` /
`\label{0e}`) and proves absence of eigenvalues for the Aubry dual operator `aubryDualOp v ω φ ε x`
for every `x : Fin d → ℝ` (`Theorem 1.5` / `\ref{aps}`) via Aubry duality, pointwise Poisson
expansion on `s`-good enlarged boxes, and power-law off-diagonal Green's function decay.

## Main declarations

- `ae_eventually_resonantSet_disjoint_box_hierarchy`:
  Borel–Cantelli exclusion `Q_s(θ) ∩ Λ_{2 N_s^{29}} = ∅` for all sufficiently large `s` and a.e.
  `θ ∈ [0, 1]`.
- `exists_good_enlarged_box_of_resonant_disjoint`:
  construction of an `s`-good enlarged box `Λtilde_s ⊇ Λ_{N_s^{29}}` inside `Λ_{2 N_s^{29}}`
  whenever `Q_s(θ)` is disjoint from the ball of radius `2 N_s^{29}`.
- `aubryDualWave_eq_zero_of_scaleHierarchy`:
  pointwise vanishing `aubryDualWave ψ (θ : AddCircle 1) = 0` at every typical phase `θ`.
- `aubryDualOp_no_eigenvalues_of_scaleHierarchy`:
  absence of eigenvalues for `aubryDualOp v ω φ ε x` across all `x : Fin d → ℝ` and `E : ℂ`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1.3 (`\eqref{md2}`,
Theorem `\ref{aps}`, lines 328–356) and Section 8 (Lemma `\ref{0e}`, `\eqref{pai}`–`\eqref{poi}`,
lines 3026–3134) of Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic
operators on `ℤ^d` with power-law long-range hopping* (`arXiv:2408.01913v1`).

## Formalization notes

In `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), lines 3122 and 3127 write the intermediate upper
bound `δ_s^{α₁ / 36}` for `(I)` and `(II)` (used solely to pass to the limit `s → ∞`). Because
`N_s ≈ (γ / δ_s)^{1 / (900 τ)}` carries a `1 / τ` exponent factor, `loc_decay_bound` in
`Parameters.lean` establishes the sharp bound `δ_s^{α₁ / (45 τ)} → 0` for all `0 < d < α₀ < τ`
and `α₁ > 2200 τ`, preserving the limit `0` as `s → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open AddCircle Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

section AbsenceOfEigenvalues

variable {d : ℕ}

private lemma norm_le_of_mem_latticeBoxFinset {N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxFinset N) : ‖z‖ ≤ (N : ℝ) :=
  (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr fun i ↦ by
    rw [Int.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast (mem_latticeBoxFinset.mp hz i).1,
      by exact_mod_cast (mem_latticeBoxFinset.mp hz i).2⟩

private lemma mem_latticeBoxFinset_of_norm_le {N : ℕ} {z : Fin d → ℤ}
    (hz : ‖z‖ ≤ (N : ℝ)) : z ∈ latticeBoxFinset N :=
  mem_latticeBoxFinset.mpr fun i ↦ by
    have hi := (norm_le_pi_norm z i).trans hz
    rw [Int.norm_eq_abs, abs_le] at hi
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

private lemma zero_mem_latticeBoxFinset (N : ℕ) : (0 : Fin d → ℤ) ∈ latticeBoxFinset N :=
  mem_latticeBoxFinset.mpr fun _ ↦ by simp

private lemma one_add_norm_le_mul_self {m n : Fin d → ℤ} :
    1 + ‖n‖ ≤ (1 + ‖m‖) * (1 + ‖m - n‖) := by
  have h1 : ‖n‖ ≤ ‖m‖ + ‖m - n‖ := by
    calc ‖n‖ = ‖m - (m - n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖m‖ + ‖m - n‖ := norm_sub_le m (m - n)
  nlinarith [norm_nonneg m, norm_nonneg (m - n)]

private lemma sum_finset_opEntry_weighted_le {S : Finset (Fin d → ℤ)} {M : L2Op d}
    {m : Fin d → ℤ} {α : ℝ} :
    ∑ n' ∈ S, (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α) ≤
      sobolevNorm α M := by
  calc ∑ n' ∈ S, (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α)
      ≤ ∑' n' : Fin d → ℤ,
          (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α) := sum_le_tsum S
    _ = ∑' k : Fin d → ℤ,
          (‖opEntry M m (m - k)‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α) := by
        rw [← (Equiv.subLeft m).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        simp [Equiv.subLeft]
    _ ≤ sobolevNorm α M := by
        rw [sobolevNorm_def]
        refine tsum_le_tsum fun k ↦ mul_le_mul' ?_ le_rfl
        have hk : m = k + (m - k) := (add_sub_cancel k m).symm
        calc (‖opEntry M m (m - k)‖₊ : ℝ≥0∞)
            = (‖opEntry M (k + (m - k)) (m - k)‖₊ : ℝ≥0∞) := by rw [← hk]
          _ ≤ ⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞) :=
              le_iSup (fun l : Fin d → ℤ ↦ (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) (m - k)

private lemma sum_finset_opEntry_norm_le_toReal {S : Finset (Fin d → ℤ)} {M : L2Op d}
    {m : Fin d → ℤ} {α : ℝ} (hM : sobolevNorm α M < ⊤) :
    ∑ n' ∈ S, ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α ≤ (sobolevNorm α M).toReal := by
  have hnn : ∀ n' ∈ S, 0 ≤ ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α := fun n' _ ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [norm_nonneg (m - n')]) _)
  have h1 : ENNReal.ofReal (∑ n' ∈ S, ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α) ≤
      sobolevNorm α M := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    calc ∑ n' ∈ S, ENNReal.ofReal (‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α)
        = ∑ n' ∈ S, (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α) := by
          refine Finset.sum_congr rfl fun n' _ ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      _ ≤ sobolevNorm α M := sum_finset_opEntry_weighted_le
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hM.ne).mpr h1 |>.trans' <| by
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- **Lemma 8.1 for `ScaleHierarchy`**: for a.e. `θ ∈ [0, 1]`, there exists
`s₀ : ℕ` such that for all `s ≥ s₀`, every resonant center `k ∈ Q_s(θ)` satisfies
`‖k‖ > 2 * N_s^{29}`. -/
theorem ae_eventually_resonantSet_disjoint_box_hierarchy {τ γ ε₀ : ℝ}
    (hdτ : (d : ℝ) < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (ω : Fin d → ℝ) (H : ScaleHierarchy d) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∀ k ∈ resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∪
          resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s),
        2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖ :=
  ae_eventually_resonantSet_disjoint_box hdτ hγ hε₀ hδ0 ω H.θ_seq (cumShift H.l_seq)

/-- Enlarged box `Λtilde_s ⊇ Λ_{N_s^{29}}` inside `Λ_{2 N_s^{29}}` is `s`-good (`1 ≤ s`) whenever
every `k ∈ Q_s(θ)` has `‖k‖ > 2 * N_s^{29}`. -/
theorem exists_good_enlarged_box_of_resonant_disjoint {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hA : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t)
    (hC : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t)
    (hF : ScalePropF H ω γ ε₀ s) {θ : ℝ}
    (hdisj : ∀ k ∈ resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∪
        resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s),
      2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖) :
    ∃ Λtilde : Finset (Fin d → ℤ),
      latticeBoxFinset (scaleN τ γ ε₀ s ^ 29) ⊆ Λtilde ∧
      (0 : Fin d → ℤ) ∈ Λtilde ∧
      (∀ y ∈ Λtilde, ‖y‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29) ∧
      IsGoodAtScale H ω γ ε₀ s θ Λtilde := by
  let R_box : ℕ := scaleN τ γ ε₀ s ^ 29
  obtain ⟨Λtilde, hsub, hnear, hclosed⟩ :=
    exists_nested_enlargement hτ hγ hε₀ hδ0 hN_grow s hA θ (latticeBoxFinset R_box)
  have hNs_gt : (500 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow hs
  have hNs_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by linarith
  have hNs_5_le_29 : (scaleN τ γ ε₀ s : ℝ) ^ 5 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
    pow_le_pow_right₀ hNs_1 (by omega : 5 ≤ 29)
  have hNs_6_le_29 : (scaleN τ γ ε₀ s : ℝ) ^ 6 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
    pow_le_pow_right₀ hNs_1 (by omega : 6 ≤ 29)
  have hy_norm : ∀ y ∈ Λtilde, ‖y‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hnear y hy
    have hz_norm : ‖z‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      simpa [R_box, Nat.cast_pow] using norm_le_of_mem_latticeBoxFinset hz
    have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      simpa using norm_add_le (y - z) z
    nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  refine ⟨Λtilde, hsub, hsub (zero_mem_latticeBoxFinset R_box), hy_norm, ?_⟩
  refine isGoodAtScale_of_disjoint_qSet
    (fun t ht ↦ ⟨hA t ht, hC t ht⟩) hclosed fun k hk hsub_k ↦ ?_
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs, le_rfl⟩
  obtain ⟨y, hy⟩ := omegaTildeBlock_nonempty_of_propAC
    (Or.inr ⟨hA s hs_mem, hC s hs_mem⟩) (hk.elim And.left And.left)
  have hy_in : y ∈ Λtilde := hsub_k hy
  have hy_k : ‖intToReal y - k‖ ≤
      (scaleN τ γ ε₀ s : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 :=
    norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0 (hA s hs_mem) (mem_omegaTildeBlock.mp hy)
  have h50_prev : 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ s : ℝ) / 10 := by
    have hg := hN_grow (s - 1)
    rwa [show s - 1 + 1 = s by omega] at hg
  have hNs_le_5 : (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
    le_self_pow₀ hNs_1 (by omega : 5 ≠ 0)
  have hk_norm : ‖k‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    obtain ⟨z, hz, hyz⟩ := hnear y hy_in
    have hz_norm : ‖z‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      simpa [R_box, Nat.cast_pow] using norm_le_of_mem_latticeBoxFinset hz
    have hy_le : ‖intToReal y‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 + 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      rw [norm_intToReal]
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
      linarith
    have htri_k : ‖k‖ ≤ ‖intToReal y‖ + ‖intToReal y - k‖ := by
      have : k = intToReal y - (intToReal y - k) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have hpow6 : (scaleN τ γ ε₀ s : ℝ) ^ 6 = (scaleN τ γ ε₀ s : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      ring
    nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  have hcap := hasResonantCapture_of_propAF (hA s hs_mem) hF (deltaSeq_pos hγ hε₀ s)
  have hres := resonantSet_eq_at_scale hcap (deltaSeq_pos hγ hε₀ s)
    (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s) θ
  have hk_res : k ∈ resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∪
      resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s) := by
    rw [← hres.1, ← hres.2.1]; exact hk
  exact not_lt_of_ge hk_norm (hdisj k hk_res)

private lemma poisson_step_vanish_bound {τ γ α₀ α₁ W_norm ε₀ C_θ : ℝ}
    (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hW0 : 0 ≤ W_norm) (hCθ : 0 < C_θ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ}
    (hε : ‖ε‖ ≤ ε₀) (hε_le_one : ε₀ ≤ 1)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {H : ScaleHierarchy d} {θ : ℝ} {s : ℕ}
    (hA_s1 : ScalePropA H ω τ γ ε₀ (s + 1))
    (hE_s1 : ScalePropE H v ω φ ε E γ ε₀ α₁ (s + 1))
    {Λtilde : Finset (Fin d → ℤ)}
    (hbox : latticeBoxFinset (scaleN τ γ ε₀ (s + 1) ^ 29) ⊆ Λtilde)
    (h0_mem : (0 : Fin d → ℤ) ∈ Λtilde)
    (hy_norm : ∀ y ∈ Λtilde, ‖y‖ ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29)
    (hgood : IsGoodAtScale H ω γ ε₀ (s + 1) θ Λtilde)
    {ξ : (Fin d → ℤ) → ℂ}
    (hpoly : ∀ n : Fin d → ℤ, ‖ξ n‖ ≤ C_θ * (1 + ‖n‖) ^ d)
    (heq : ∀ n : Fin d → ℤ,
      Summable (fun m ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ξ m) ∧
      (∑' m, opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ξ m) = 0)
    (hvbdd_θ : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖)) :
    ‖ξ 0‖ ≤ C_θ * (2 ^ α₁ + 6 ^ α₁ * 3 ^ d) * W_norm *
      (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
  classical
  let T : L2Op d := shiftedOp v ω φ ε (θ : ℂ) E
  obtain ⟨hinv, _, hg0_lt, hgα_lt⟩ := hE_s1.good_set θ Λtilde hgood
  let G : L2Op d := greenOp (Λtilde : Set (Fin d → ℤ)) T
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hα₀_pos : 0 < α₀ := hd_pos.trans hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hNs1_gt : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow (Nat.succ_pos s)
  have hNs1_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by linarith
  let R_box : ℕ := scaleN τ γ ε₀ (s + 1) ^ 29
  let R_s : ℝ := (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29
  have hRs_gt_500 : 500 < R_s := lt_of_lt_of_le hNs1_gt (le_self_pow₀ hNs1_1 (by omega : 29 ≠ 0))
  have hRs_1 : 1 ≤ R_s := by linarith
  have hRs_pos : 0 < R_s := zero_lt_one.trans_le hRs_1
  have hds1_pos : 0 < deltaSeq γ ε₀ (s + 1) := deltaSeq_pos hγ hε₀ (s + 1)
  have hds1_lt1 : deltaSeq γ ε₀ (s + 1) < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 (s + 1)
  have hW_hop : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ (α₁ + α₀))) ≤
      ENNReal.ofReal W_norm := by
    rwa [← sobolevNorm_hoppingOp (α₁ + α₀) hφ]
  have hW_ne_top : (∑' k : Fin d → ℤ,
      (‖φ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ (α₁ + α₀))) ≠ ⊤ :=
    (hW_hop.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum_hop_real : Summable fun k : Fin d → ℤ ↦ ‖φ k‖ * (1 + ‖k‖) ^ (α₁ + α₀) := by
    refine (ENNReal.summable_toReal hW_ne_top).congr fun k ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [norm_nonneg k]) _)]
  have htsum_hop_le : (∑' k : Fin d → ℤ, ‖φ k‖ * (1 + ‖k‖) ^ (α₁ + α₀)) ≤ W_norm := by
    have h1 : ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k‖ * (1 + ‖k‖) ^ (α₁ + α₀)) ≤
        ENNReal.ofReal W_norm := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (by linarith [norm_nonneg k]) _)) hsum_hop_real]
      refine (tsum_le_tsum fun k ↦ ?_).trans hW_hop
      rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal_iff hW0).mp h1
  have hε1 : ‖ε‖ ≤ 1 := hε.trans hε_le_one
  have hentry_off {n' : Fin d → ℤ} (hn' : n' ∈ Λtilde) (n'' : {y : Fin d → ℤ // y ∉ Λtilde}) :
      ‖opEntry T n' n''.1‖ ≤ ‖φ (n' - n''.1)‖ := by
    have hne : n' ≠ n''.1 := fun h ↦ n''.2 (h ▸ hn')
    dsimp only [T]
    rw [opEntry_shiftedOp ε (θ : ℂ) E hφ hvbdd_θ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      add_zero, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hε1
  have htail_summable {n' : Fin d → ℤ} (hn' : n' ∈ Λtilde) :
      Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦
        ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖ := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hmaj : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦
        C_θ * (1 + ‖n'‖) ^ d * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) :=
      (hsum_hop_real.comp_injective hsub_inj).mul_left (C_θ * (1 + ‖n'‖) ^ d)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n'' ↦ ?_) hmaj
    have h1 : (1 + ‖n''.1‖) ^ d ≤ (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) := by
      calc (1 + ‖n''.1‖) ^ d ≤ ((1 + ‖n'‖) * (1 + ‖n' - n''.1‖)) ^ d :=
            pow_le_pow_left₀ (by linarith [norm_nonneg n''.1]) one_add_norm_le_mul_self d
        _ = (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ d := mul_pow _ _ d
        _ = (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ ((d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (n' - n''.1)])
                (by linarith))
              (pow_nonneg (by linarith [norm_nonneg n']) d)
    calc ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖
        ≤ ‖φ (n' - n''.1)‖ * (C_θ * (1 + ‖n''.1‖) ^ d) :=
          mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖φ (n' - n''.1)‖ * (C_θ * ((1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCθ.le) (norm_nonneg _)
      _ = C_θ * (1 + ‖n'‖) ^ d * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) := by ring
  -- Zone (I) tail bound for `‖n'‖ ≤ (1 / 2) * R_s`
  have hsum_sub_le (n' : Fin d → ℤ) :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde},
        ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) ≤ W_norm := by
    let g_hop : (Fin d → ℤ) → ℝ := fun k ↦ ‖φ k‖ * (1 + ‖k‖) ^ (α₁ + α₀)
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hsc : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ g_hop (n' - n''.1) :=
      hsum_hop_real.comp_injective hsub_inj
    have hle1 : (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, g_hop (n' - n''.1)) ≤ ∑' k, g_hop k :=
      hsc.tsum_le_tsum_of_inj (fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ n' - n''.1) hsub_inj
        (fun k _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [norm_nonneg k]) _))
        (fun _ ↦ le_rfl) hsum_hop_real
    exact hle1.trans htsum_hop_le
  have htail_I {n' : Fin d → ℤ} (hn' : n' ∈ Λtilde) (hn'_le : ‖n'‖ ≤ (1 / 2) * R_s) :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖) ≤
        C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ)) * W_norm := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hsum_comp_sub : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦
        ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) :=
      hsum_hop_real.comp_injective hsub_inj
    have hsum_le := hsum_sub_le n'
    have hterm (n'' : {y : Fin d → ℤ // y ∉ Λtilde}) :
        ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖ ≤
          (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ))) *
            (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) := by
      have hn''_gt : R_s < ‖n''.1‖ := by
        by_contra hle; push Not at hle
        exact n''.2 (hbox (mem_latticeBoxFinset_of_norm_le
          (by simpa [R_box, R_s, Nat.cast_pow] using hle)))
      have htri : ‖n''.1‖ ≤ ‖n' - n''.1‖ + ‖n'‖ := by
        have h := norm_sub_le n' (n' - n''.1)
        rw [sub_sub_cancel, add_comm] at h; exact h
      have hdist_gt : (1 / 2) * R_s < ‖n' - n''.1‖ := by linarith
      have hn''_le_two : 1 + ‖n''.1‖ ≤ 2 * (1 + ‖n' - n''.1‖) := by linarith
      have hpow_d : (1 + ‖n''.1‖) ^ d ≤ 2 ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by
        calc (1 + ‖n''.1‖) ^ d ≤ (2 * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by linarith [norm_nonneg n''.1]) hn''_le_two d
          _ = 2 ^ d * (1 + ‖n' - n''.1‖) ^ d := mul_pow _ _ d
          _ = 2 ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by rw [Real.rpow_natCast]
      have hhalf_ge1 : 1 ≤ (1 / 2) * R_s := by linarith
      have hhalf_le : ((1 / 2) * R_s) ^ (α₁ - (d : ℝ)) ≤
          (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)) := by
        calc ((1 / 2) * R_s) ^ (α₁ - (d : ℝ))
            ≤ (1 + ‖n' - n''.1‖) ^ (α₁ - (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ ≤ (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (n' - n''.1)])
                (by linarith)
      have hone_le : 1 ≤ 2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) *
          (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)) := by
        have hinv : (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ))) *
            ((1 / 2) * R_s) ^ (α₁ - (d : ℝ)) = 1 := by
          rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← mul_assoc,
            mul_right_comm (2 ^ (α₁ - (d : ℝ))), ← Real.rpow_add zero_lt_two, mul_assoc,
            ← Real.rpow_add hRs_pos]
          simp
        calc (1 : ℝ) = (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ))) *
              ((1 / 2) * R_s) ^ (α₁ - (d : ℝ)) := hinv.symm
          _ ≤ (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ))) *
              (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      have h2d_eq : (2 : ℝ) ^ d * (2 : ℝ) ^ (α₁ - (d : ℝ)) = (2 : ℝ) ^ α₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]; congr 1; ring
      have hrp_comb : (1 + ‖n' - n''.1‖) ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)) =
          (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) := by
        rw [← Real.rpow_add (by linarith [norm_nonneg (n' - n''.1)])]; congr 1; ring
      have hfac_le : (1 + ‖n' - n''.1‖) ^ (d : ℝ) ≤ (1 + ‖n' - n''.1‖) ^ (d : ℝ) *
          (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) *
            (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ))) :=
        le_mul_of_one_le_right
          (Real.rpow_nonneg (by linarith [norm_nonneg (n' - n''.1)]) (d : ℝ)) hone_le
      calc ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖
          ≤ ‖φ (n' - n''.1)‖ * (C_θ * (1 + ‖n''.1‖) ^ d) :=
            mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖φ (n' - n''.1)‖ * (C_θ * (2 ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_d hCθ.le) (norm_nonneg _)
        _ ≤ ‖φ (n' - n''.1)‖ * (C_θ * (2 ^ d * ((1 + ‖n' - n''.1‖) ^ (d : ℝ) *
              (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) *
                (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ)))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac_le (by positivity))
                hCθ.le)
              (norm_nonneg _)
        _ = (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ))) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) := by
            have hrearr : C_θ * (2 ^ d * ((1 + ‖n' - n''.1‖) ^ (d : ℝ) *
                (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) *
                  (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ))))) =
                C_θ * (2 ^ d * 2 ^ (α₁ - (d : ℝ))) * R_s ^ (-α₁ + (d : ℝ)) *
                  ((1 + ‖n' - n''.1‖) ^ (d : ℝ) *
                    (1 + ‖n' - n''.1‖) ^ (α₁ + α₀ - (d : ℝ))) := by ring
            rw [hrearr, h2d_eq, hrp_comb]; ring
    calc (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖)
        ≤ ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde},
            (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ))) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) :=
          (htail_summable hn').tsum_le_tsum hterm (hsum_comp_sub.mul_left _)
      _ = (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ))) *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde},
              ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) := tsum_mul_left
      _ ≤ C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ)) * W_norm :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- Zone (II) tail bound for `n' ∈ Λtilde`
  have htail_II {n' : Fin d → ℤ} (hn' : n' ∈ Λtilde) :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖) ≤
        C_θ * 3 ^ d * R_s ^ (d : ℝ) * W_norm := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hsum_comp_sub : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦
        ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) :=
      hsum_hop_real.comp_injective hsub_inj
    have hsum_le := hsum_sub_le n'
    have hn'_3 : 1 + ‖n'‖ ≤ 3 * R_s := by linarith [hy_norm n' hn']
    have hterm (n'' : {y : Fin d → ℤ // y ∉ Λtilde}) :
        ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖ ≤
          (C_θ * 3 ^ d * R_s ^ (d : ℝ)) *
            (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) := by
      have h1 : (1 + ‖n''.1‖) ^ d ≤ 3 ^ d * R_s ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) := by
        calc (1 + ‖n''.1‖) ^ d ≤ ((1 + ‖n'‖) * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by linarith [norm_nonneg n''.1]) one_add_norm_le_mul_self d
          _ ≤ ((3 * R_s) * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hn'_3 (by linarith [norm_nonneg (n' - n''.1)])) d
          _ = 3 ^ d * R_s ^ d * (1 + ‖n' - n''.1‖) ^ d := by rw [mul_pow, mul_pow]
          _ = 3 ^ d * R_s ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_natCast]
          _ ≤ 3 ^ d * R_s ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (n' - n''.1)])
                  (by linarith))
                (by positivity)
      calc ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖
          ≤ ‖φ (n' - n''.1)‖ * (C_θ * (1 + ‖n''.1‖) ^ d) :=
            mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖φ (n' - n''.1)‖ * (C_θ * (3 ^ d * R_s ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCθ.le) (norm_nonneg _)
        _ = (C_θ * 3 ^ d * R_s ^ (d : ℝ)) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) := by ring
    calc (∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖)
        ≤ ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde},
            (C_θ * 3 ^ d * R_s ^ (d : ℝ)) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀)) :=
          (htail_summable hn').tsum_le_tsum hterm (hsum_comp_sub.mul_left _)
      _ = (C_θ * 3 ^ d * R_s ^ (d : ℝ)) *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde},
              ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ (α₁ + α₀) := tsum_mul_left
      _ ≤ C_θ * 3 ^ d * R_s ^ (d : ℝ) * W_norm :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- Split Poisson identity into `(I)` and `(II)`
  have hpoi := poisson_identity_pointwise heq hinv h0_mem
  have hpoi_norm : ‖ξ 0‖ ≤ ∑ n' ∈ Λtilde, ‖opEntry G 0 n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖ := by
    rw [hpoi, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' hn' ↦ ?_)
    have hsumm_n : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λtilde} ↦
        ‖opEntry G 0 n' * opEntry T n' n''.1 * ξ n''.1‖ := by
      refine ((htail_summable hn').mul_left ‖opEntry G 0 n'‖).congr fun n'' ↦ ?_
      simp [mul_assoc]
    refine (norm_tsum_le_tsum_norm hsumm_n).trans_eq ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n'' ↦ by simp [mul_assoc]
  let P_in : (Fin d → ℤ) → Prop := fun n' ↦ ‖n'‖ ≤ (1 / 2) * R_s
  rw [← Finset.sum_filter_add_sum_filter_not Λtilde P_in] at hpoi_norm
  -- Bound `(I)`
  have hG0_toReal : (sobolevNorm 0 G).toReal ≤
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
    have h1 : (sobolevNorm 0 G).toReal ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(32 : ℝ) / 15) :=
      ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hds1_pos.le _) hg0_lt.le
    have h2 : (deltaSeq γ ε₀ (s + 1)) ^ (-(32 : ℝ) / 15) ≤
        (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hds1_pos hds1_lt1.le (by norm_num)
    have h3 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ :=
      Real.one_le_rpow (one_le_pow₀ hNs1_1) hα₁_pos.le
    exact h1.trans (h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hds1_pos.le _) h3))
  have hRs_d_le : R_s ^ (-α₁ + (d : ℝ)) ≤ R_s ^ (-α₁ + 2 * (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hRs_1 (by linarith)
  have hsum_I : (∑ n' ∈ Λtilde.filter P_in, ‖opEntry G 0 n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖) ≤
      C_θ * 2 ^ α₁ * W_norm *
        (R_s ^ (-α₁ + 2 * (d : ℝ)) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
    have hG_sum : ∑ n' ∈ Λtilde.filter P_in, ‖opEntry G 0 n'‖ ≤ (sobolevNorm 0 G).toReal := by
      simpa using sum_finset_opEntry_norm_le_toReal (S := Λtilde.filter P_in) (M := G) (m := 0)
        (α := 0) (hg0_lt.trans ENNReal.ofReal_lt_top)
    calc (∑ n' ∈ Λtilde.filter P_in, ‖opEntry G 0 n'‖ *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖)
        ≤ ∑ n' ∈ Λtilde.filter P_in,
            ‖opEntry G 0 n'‖ * (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ)) * W_norm) :=
          Finset.sum_le_sum fun n' hn' ↦ mul_le_mul_of_nonneg_left
            (htail_I (Finset.mem_filter.mp hn').1 (Finset.mem_filter.mp hn').2) (norm_nonneg _)
      _ = (∑ n' ∈ Λtilde.filter P_in, ‖opEntry G 0 n'‖) *
            (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + (d : ℝ)) * W_norm) := (Finset.sum_mul _ _ _).symm
      _ ≤ (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) *
            (C_θ * 2 ^ α₁ * R_s ^ (-α₁ + 2 * (d : ℝ)) * W_norm) :=
          mul_le_mul (hG_sum.trans hG0_toReal)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRs_d_le (by positivity)) hW0)
            (by positivity) (by positivity)
      _ = C_θ * 2 ^ α₁ * W_norm *
            (R_s ^ (-α₁ + 2 * (d : ℝ)) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by ring
  -- Bound `(II)`
  have hzeta_ub : (zetaSeq H (s + 1)) ^ α₁ ≤ 3 ^ α₁ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ := by
    have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (Nat.succ_pos s) hA_s1
    have hNs1_3_le_5 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
      pow_le_pow_right₀ hNs1_1 (by omega : 3 ≤ 5)
    have hle : zetaSeq H (s + 1) ≤ 3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      have : zetaSeq H (s + 1) ≤ 201 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := hgu.2.2.2.1
      have : 201 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
        have hsq : (201 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 := by nlinarith
        have hp5 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 =
            (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by ring
        nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 by positivity]
      linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 by positivity]
    exact (Real.rpow_le_rpow (zetaSeq_nonneg H _) hle hα₁_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))
  have hGα_toReal : (sobolevNorm α₁ G).toReal ≤
      3 ^ α₁ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
    have h1 := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Real.rpow_nonneg (zetaSeq_nonneg H _) _) (Real.rpow_nonneg hds1_pos.le _))
      (hgα_lt α₁ ⟨hα₁_pos, le_rfl⟩).le
    exact h1.trans (mul_le_mul_of_nonneg_right hzeta_ub (Real.rpow_nonneg hds1_pos.le _))
  have hsum_II : (∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖) ≤
      C_θ * (6 ^ α₁ * 3 ^ d) * W_norm *
        (R_s ^ (-α₁ + 2 * (d : ℝ)) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
    have hG_weighted : ∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖ ≤
        2 ^ α₁ * R_s ^ (-α₁) * (sobolevNorm α₁ G).toReal := by
      have hw : ∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖ ≤
          (2 ^ α₁ * R_s ^ (-α₁)) *
            ∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖ * (1 + ‖0 - n'‖) ^ α₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n' hn' ↦ ?_
        have hgt : (1 / 2) * R_s < ‖n'‖ := lt_of_not_ge (Finset.mem_filter.mp hn').2
        have h1 : 1 ≤ 2 ^ α₁ * R_s ^ (-α₁) * (1 + ‖0 - n'‖) ^ α₁ := by
          have hrp : ((1 / 2) * R_s) ^ α₁ ≤ (1 + ‖0 - n'‖) ^ α₁ := by
            rw [zero_sub, norm_neg]
            exact Real.rpow_le_rpow (by positivity) (by linarith) hα₁_pos.le
          have hinv : (2 ^ α₁ * R_s ^ (-α₁)) * ((1 / 2) * R_s) ^ α₁ = 1 := by
            rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), ← mul_assoc,
              mul_right_comm (2 ^ α₁), ← Real.rpow_add zero_lt_two, mul_assoc,
              ← Real.rpow_add hRs_pos]
            simp
          calc (1 : ℝ) = (2 ^ α₁ * R_s ^ (-α₁)) * ((1 / 2) * R_s) ^ α₁ := hinv.symm
            _ ≤ (2 ^ α₁ * R_s ^ (-α₁)) * (1 + ‖0 - n'‖) ^ α₁ :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
        calc ‖opEntry G 0 n'‖ = ‖opEntry G 0 n'‖ * 1 := (mul_one _).symm
          _ ≤ ‖opEntry G 0 n'‖ * (2 ^ α₁ * R_s ^ (-α₁) * (1 + ‖0 - n'‖) ^ α₁) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = 2 ^ α₁ * R_s ^ (-α₁) * (‖opEntry G 0 n'‖ * (1 + ‖0 - n'‖) ^ α₁) := by ring
      exact hw.trans (mul_le_mul_of_nonneg_left
        (sum_finset_opEntry_norm_le_toReal
          ((hgα_lt α₁ ⟨hα₁_pos, le_rfl⟩).trans ENNReal.ofReal_lt_top)) (by positivity))
    have h6_eq : (2 : ℝ) ^ α₁ * (3 : ℝ) ^ α₁ = (6 : ℝ) ^ α₁ := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hRs_comb : R_s ^ (-α₁) * R_s ^ (d : ℝ) = R_s ^ (-α₁ + (d : ℝ)) :=
      (Real.rpow_add hRs_pos _ _).symm
    calc (∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖ *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λtilde}, ‖opEntry T n' n''.1‖ * ‖ξ n''.1‖)
        ≤ ∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'),
            ‖opEntry G 0 n'‖ * (C_θ * 3 ^ d * R_s ^ (d : ℝ) * W_norm) :=
          Finset.sum_le_sum fun n' hn' ↦ mul_le_mul_of_nonneg_left
            (htail_II (Finset.mem_filter.mp hn').1) (norm_nonneg _)
      _ = (∑ n' ∈ Λtilde.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G 0 n'‖) *
            (C_θ * 3 ^ d * R_s ^ (d : ℝ) * W_norm) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 ^ α₁ * R_s ^ (-α₁) * (3 ^ α₁ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3))) *
            (C_θ * 3 ^ d * R_s ^ (d : ℝ) * W_norm) :=
          mul_le_mul (hG_weighted.trans (mul_le_mul_of_nonneg_left hGα_toReal (by positivity)))
            le_rfl (by positivity) (by positivity)
      _ = C_θ * ((2 ^ α₁ * 3 ^ α₁) * 3 ^ d) * W_norm *
            ((R_s ^ (-α₁) * R_s ^ (d : ℝ)) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by ring
      _ ≤ C_θ * (6 ^ α₁ * 3 ^ d) * W_norm *
            (R_s ^ (-α₁ + 2 * (d : ℝ)) * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
          rw [h6_eq, hRs_comb]
          gcongr
  calc ‖ξ 0‖ ≤ _ := hpoi_norm
    _ ≤ C_θ * 2 ^ α₁ * W_norm * (R_s ^ (-α₁ + 2 * (d : ℝ)) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) +
        C_θ * (6 ^ α₁ * 3 ^ d) * W_norm * (R_s ^ (-α₁ + 2 * (d : ℝ)) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) :=
      add_le_add hsum_I hsum_II
    _ = C_θ * (2 ^ α₁ + 6 ^ α₁ * 3 ^ d) * W_norm *
          (((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
            ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
      dsimp only [R_s]; ring

/-- Pointwise vanishing `aubryDualWave ψ (θ : AddCircle 1) = 0` at every phase `θ : ℝ` satisfying
polynomial growth, the `shiftedOp` eigenfunction equation for `reflectHopping φ`, and eventual
resonant-set disjointness from `Λ_{2 N_s^{29}}`. -/
theorem aubryDualWave_eq_zero_of_scaleHierarchy {R κ₁ κ₂ τ γ α₀ α₁ W_norm ε₀ : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hε_le_one : ε₀ ≤ 1) (hW0 : 0 ≤ W_norm)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (hloc : ∀ s : ℕ, ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) <
      (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ)))
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ}
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hε : ‖ε‖ ≤ ε₀)
    {H : ScaleHierarchy d}
    (hP : ∀ s ≥ 1, SatisfiesPAtScale H R v ω (reflectHopping φ) ε E τ γ ε₀ α₁ s)
    (x : Fin d → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (θ : ℝ)
    {C_θ : ℝ} (hCθ : 0 < C_θ)
    (hpoly : ∀ n : Fin d → ℤ, ‖aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ))‖ ≤
      C_θ * (1 + ‖n‖) ^ d)
    (heq : ∀ n : Fin d → ℤ,
      Summable (fun m ↦ opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
        aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) ∧
      (∑' m, opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) E) n m *
        aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) = 0)
    {s₀ : ℕ}
    (hdisj : ∀ s ≥ s₀,
      ∀ k ∈ resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∪
          resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s),
        2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖) :
    aubryDualWave ψ (θ : AddCircle (1 : ℝ)) = 0 := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hvbdd_θ : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hana.continuousOn
        (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
  have hφ_ref : (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) < ⊤ := by
    rwa [tsum_nnnorm_reflectHopping]
  have hW_ref : sobolevNorm (α₁ + α₀) (hoppingOp (reflectHopping φ)) ≤ ENNReal.ofReal W_norm := by
    rwa [sobolevNorm_hoppingOp_reflectHopping]
  let K_c : ℝ := C_θ * (2 ^ α₁ + 6 ^ α₁ * 3 ^ d) * W_norm
  have hKc_nn : 0 ≤ K_c := by positivity
  have hbound (s : ℕ) (hs : s₀ ≤ s + 1) :
      ‖aubryDualWave ψ (θ : AddCircle (1 : ℝ))‖ ≤
        K_c * (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ)) := by
    obtain ⟨Λtilde, hbox, h0_mem, hy_norm, hgood⟩ :=
      exists_good_enlarged_box_of_resonant_disjoint hτ hγ hγ1 hε₀ hδ0 hN_grow
        (Nat.succ_pos s) (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propA)
        (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propC)
        (hP (s + 1) (Nat.succ_pos s)).propF (hdisj (s + 1) hs)
    have hstep := poisson_step_vanish_bound hd hdα₀ hα₀ hα₁ hγ hγ1 hε₀ hδ0 hW0 hCθ hN_grow
      hε hε_le_one hφ_ref hW_ref
      (hP (s + 1) (Nat.succ_pos s)).propA (hP (s + 1) (Nat.succ_pos s)).propE
      hbox h0_mem hy_norm hgood hpoly heq hvbdd_θ
    rw [aubryDualSeq_zero] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (hloc s).le hKc_nn)
  have hexp_pos : 0 < α₁ / (45 * τ) := by positivity
  have htend : Tendsto (fun s : ℕ ↦ K_c * (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ)))
      atTop (nhds 0) := by
    have h1 := (deltaSeq_tendsto_zero hγ hε₀ hδ0).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun s : ℕ ↦ (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ))) atTop (𝓝 0) := by
      have h := h1.rpow_const (Or.inr hexp_pos.le)
      rwa [Real.zero_rpow hexp_pos.ne'] at h
    simpa only [mul_zero] using h2.const_mul K_c
  have hle_zero : ‖aubryDualWave ψ (θ : AddCircle (1 : ℝ))‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨s₀, fun s hs ↦ hbound s (by omega)⟩)
  exact norm_eq_zero.mp (le_antisymm hle_zero (norm_nonneg _))

/-- **Theorem 1.5 (`\ref{aps}`)** — **Absence of eigenvalues for the Aubry dual operator**:
under the Diophantine frequency condition (`1 ≤ d < α₀ < τ`, `α₁ > 2200 τ`), cosine-type
potential `v ∈ mathscr{V}_R`, and hopping kernel `φ` with `‖W_φ‖_{α₁ + α₀} ≤ W_norm < ∞`, there
exists `ε_bound > 0` such that whenever `0 < ε₀ ≤ ε_bound`, `‖ε‖ ≤ ε₀`, and `reflectHopping φ`
admits a multiscale hierarchy `ScaleHierarchy d` across `θ₀ ∈ complexStrip (R / 2)`, the Aubry
dual operator `aubryDualOp v ω φ ε x` has no eigenvalues for any `x : Fin d → ℝ`. -/
theorem aubryDualOp_no_eigenvalues_of_scaleHierarchy {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      (∀ θ₀ ∈ complexStrip (R / 2), ∃ H : ScaleHierarchy d,
        H.θ_seq 0 = θ₀ ∧
        ∀ s ≥ 1, SatisfiesPAtScale H R v ω (reflectHopping φ) ε (v θ₀) τ γ ε₀ α₁ s) →
      ∀ x : Fin d → ℝ, ∀ E : ℂ,
        ¬ Module.End.HasEigenvalue
          (aubryDualOp v ω φ ε x : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) E := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hdτ : (d : ℝ) < τ := hdα₀.trans hα₀
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  obtain ⟨ε₁, hε₁, hgeom⟩ := exists_eps_geom_bounds hτ hγ
  obtain ⟨η_v, hη_v, hstrip⟩ := exists_eta_eigenvalue_mem_image_complexStrip hv
  obtain ⟨ε₂, hε₂, hloc⟩ := loc_decay_bound (d := d) (C := 1) hdτ hα₁ hγ zero_lt_one
  let ε_strip : ℝ := η_v / (W_norm + 1)
  have hε_strip : 0 < ε_strip := div_pos hη_v (by linarith)
  refine ⟨min (min ε₁ ε₂) (min ε_strip 1), by positivity, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε hHier x E hEig
  have hle1 : ε₀ ≤ ε₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle2 : ε₀ ≤ ε₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_s : ε₀ ≤ ε_strip := (hle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_le_one : ε₀ ≤ 1 := (hle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  obtain ⟨hδ0_min, hN_grow, _⟩ := hgeom ε₀ hε₀ hle1
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  obtain ⟨ψ, hψ_ne, heig⟩ := exists_eigenvector_of_hasEigenvalue v ω φ ε x hEig
  have hφ_summ : Summable fun k : Fin d → ℤ ↦ ‖φ k‖ :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hφ.ne)
  have hW_0 : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) ≤ ENNReal.ofReal W_norm := by
    calc (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞))
        = sobolevNorm 0 (hoppingOp φ) := by
          rw [sobolevNorm_hoppingOp 0 hφ]; simp
      _ ≤ sobolevNorm (α₁ + α₀) (hoppingOp φ) := sobolevNorm_mono (by positivity) _
      _ ≤ ENNReal.ofReal W_norm := hW
  have htsum_le : (∑' k : Fin d → ℤ, ‖φ k‖) ≤ W_norm := by
    have h1 : ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k‖) ≤ ENNReal.ofReal W_norm := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hφ_summ]
      refine (tsum_le_tsum fun k ↦ ?_).trans hW_0
      rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal_iff hW0).mp h1
  have hsmall_strip : ‖ε‖ * W_norm ≤ η_v := by
    calc ‖ε‖ * W_norm ≤ ε₀ * W_norm := mul_le_mul_of_nonneg_right hε hW0
      _ ≤ ε_strip * W_norm := mul_le_mul_of_nonneg_right hle_s hW0
      _ = η_v * (W_norm / (W_norm + 1)) := by dsimp only [ε_strip]; ring
      _ ≤ η_v * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) hη_v.le
      _ = η_v := mul_one _
  obtain ⟨θ₀, hθ₀, hE_eq⟩ := hstrip ω hφ_summ htsum_le ε x hψ_ne heig hsmall_strip
  obtain ⟨H, _, hP⟩ := hHier θ₀ hθ₀
  subst hE_eq
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hae_wave : aubryDualWave ψ =ᵐ[volume] 0 := by
    filter_upwards [ae_addCircle_aubryDualSeq_eigenvalue_eq hv ω hφ_summ ε x heig,
      ae_addCircle_eventually_resonantSet_disjoint_box hdτ hγ hε₀ hδ0 ω H.θ_seq
        (cumShift H.l_seq)] with z ⟨⟨C_θ, hCθ, hpoly_z⟩, hsum_z, heq_z⟩ hs₀_z
    obtain ⟨θ, rfl⟩ := Quotient.exists_rep z
    obtain ⟨s₀, hs₀⟩ := hs₀_z
    have hvbdd_θ : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
      ⟨stripSupNorm R v, by
        rintro _ ⟨n, rfl⟩
        exact norm_le_stripSupNorm hper hana.continuousOn
          (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
    have hφ_ref : (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) < ⊤ := by
      rwa [tsum_nnnorm_reflectHopping]
    have heq_θ (n : Fin d → ℤ) :
        Summable (fun m ↦ opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) (v θ₀)) n m *
          aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) ∧
        (∑' m, opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) (v θ₀)) n m *
          aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) = 0 := by
      have hop_eq (m : Fin d → ℤ) :
          opEntry (shiftedOp v ω (reflectHopping φ) ε (θ : ℂ) (v θ₀)) n m *
            aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ)) =
          ε * (reflectHopping φ (n - m) * aubryDualSeq x ω ψ m (θ : AddCircle (1 : ℝ))) +
            if m = n then
              (v ((θ + dotOmega n ω : ℝ) : ℂ) - v θ₀) *
                aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ))
            else 0 := by
        rw [opEntry_shiftedOp ε (θ : ℂ) (v θ₀) hφ_ref hvbdd_θ, add_mul, mul_assoc]; congr 1
        by_cases hmn : m = n
        · subst hmn; simp [Complex.ofReal_add]
        · simp [hmn, Ne.symm hmn]
      have hs1 := (hsum_z n).of_norm.mul_left ε
      have hs2 : Summable fun m : Fin d → ℤ ↦ if m = n then
          (v ((θ + dotOmega n ω : ℝ) : ℂ) - v θ₀) *
            aubryDualSeq x ω ψ n (θ : AddCircle (1 : ℝ)) else 0 :=
        summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
      simp_rw [hop_eq]; refine ⟨hs1.add hs2, ?_⟩
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_ite_eq, add_comm]
      simpa only [← QuotientAddGroup.mk_add, liftCosinePotential_coe] using heq_z n
    exact aubryDualWave_eq_zero_of_scaleHierarchy hv hd hdα₀ hα₀ hα₁ hγ hγ1 hε₀ hδ0
      hε_le_one hW0 hN_grow (fun s ↦ by simpa only [one_mul] using hloc ε₀ hε₀ hle2 s)
      hφ hW hε hP x ψ θ hCθ hpoly_z heq_θ fun s hs ↦
        (addCircleResonantDisjoint_coe_iff (cumShift H.l_seq s) ω θ (H.θ_seq s)
          (deltaSeq_pos hγ hε₀ s) (2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29))).mp (hs₀ s hs)
  exact not_ae_zero_aubryDualWave hψ_ne hae_wave

end AbsenceOfEigenvalues

end Papers.arxiv_2408_01913
