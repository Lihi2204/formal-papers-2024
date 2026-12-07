module

public import Papers.arxiv_2408_01913.Step1IndC1
public import Papers.arxiv_2408_01913.Step1IndC2

/-!
# Inductive Step-1 Spectral Root Selection and `0`-Sobolev Green's Function Bounds

Combines the separated `(C1)_s`, proximity `(C2)_s`, and inactive Step-1 cases (`s → s + 1`,
`s ≥ 1`) of the multiscale inductive step in `arXiv:2408.01913v2`, constructing `θ_{s+1}` and
verifying `ScalePropD` and `ScalePropF` at scale `s + 1` uniformly for `0 < ε₀ ≤ ε_bound`,
`‖ε‖ ≤ ε₀`, `θ₀ ∈ complexStrip (R / 2)`, and `E = v θ₀` (`ShiWen-manuscript.tex`, Section 4.3
Step 1, `\eqref{-+s}`–`\eqref{tos+1}`, lines 1621–2292).

## Main declarations

- `exists_step1_succ`: scale-, energy-, and phase-uniform inductive Step-1 theorem (`s → s + 1`)
  establishing `ScalePropD` and `ScalePropF` at scale `s + 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1InductionSection

variable {d : ℕ}

/-- **Inductive-step spectral root construction (`s → s + 1`, `s ≥ 1`)**: there exists a uniform
smallness threshold `ε_bound > 0` depending only on
`(d, τ, γ, α₀, α₁, R, κ₁, κ₂, stripSupNorm R v, W_norm)` such that for `0 < ε₀ ≤ ε_bound`,
`‖ε‖ ≤ ε₀`, `θ₀ ∈ complexStrip (R / 2)` with `E = v θ₀`, `H.θ_seq 0 = θ₀`, prior scale
invariants `SatisfiesPAtScale` for `t ∈ [1, s]`, and `(l_s, B_next, Bt_next, A_next, P_next)`
from `exists_next_scale_blocks`, there exists `θ_{s+1} ∈ complexStrip (R / 2)` so that
`H' := H.updateAt s θ_{s+1} l_s B_next Bt_next A_next P_next` satisfies `ScalePropD` and
`ScalePropF` at scale `s + 1`. -/
theorem exists_step1_succ (hd : 1 ≤ d) {τ γ α₀ α₁ R κ₁ κ₂ W_norm : ℝ}
    (hd_α₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ)
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε_bound →
      ∀ {ω : Fin d → ℝ}, IsDiophantine τ γ ω →
      ∀ {φ : (Fin d → ℤ) → ℂ},
        (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤ →
        sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      ∀ {ε θ₀ E : ℂ}, ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      ∀ {H : ScaleHierarchy d} {s : ℕ}, 1 ≤ s → H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ∀ {l_s : Fin d → ℤ} {B_next Bt_next A_next : Finset (Fin d → ℝ)}
        {P_next : ℝ → Set (Fin d → ℝ)},
        (IsCaseC1At H ω τ γ ε₀ 0 s → A_next = H.A_tpl s) →
        (IsCaseC2At H ω τ γ ε₀ 0 s →
          A_next = (H.A_tpl s).image (· - halfVec l_s) ∪
            (H.A_tpl s).image (· + halfVec l_s)) →
        (deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im| → l_s = 0 ∧ ∀ θ : ℝ, P_next θ = ∅) →
        (∀ θ_n : ℂ,
          let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
          ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧
          ScalePropC H' ω γ ε₀ (s + 1)) →
      ∃ θ_n : ℂ,
        let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
        ScalePropD H' R v ω φ ε E γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
  have hτ : 0 < τ := ((by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d).trans hd_α₀).trans hα₀
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₀_pos : 0 < α₀ := ((by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < d).trans hd_α₀)
  let W : ℝ := W_norm + 1
  have hW_pos : 0 < W := by linarith
  obtain ⟨ε_bound, hε_bound_pos, hISpec⟩ :=
    exists_ind_eps_pack hd hd_α₀ hα₀ hα₁ hγ hv hW0 (v := v)
  refine ⟨ε_bound, hε_bound_pos, fun {ε₀} hε₀ hle {ω} hω {φ} hφ hφ_sob {ε θ₀ E} hε hθ₀ hE
    {H s} hs hH0 hPrev {l_s B_next Bt_next A_next P_next} hA_c1 hA_c2 hInact hABC ↦ ?_⟩
  subst hE
  have hI := hISpec hε₀ hle
  have hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W :=
    (sobolevNorm_mono (by linarith : (0 : ℝ) ≤ α₁ + α₀) _).trans
      (hφ_sob.trans (ENNReal.ofReal_le_ofReal (by dsimp only [W]; linarith)))
  have hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W :=
    (sobolevNorm_mono (by linarith : α₁ ≤ α₁ + α₀) _).trans
      (hφ_sob.trans (ENNReal.ofReal_le_ofReal (by dsimp only [W]; linarith)))
  by_cases hAct : |(H.θ_seq s).im| < deltaSeq γ ε₀ s
  · by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
    · exact step1_ind_caseC2 hd hv hτ hγ hα₁_pos hω hφ hW_pos hW0_sob hWα_sob hε₀ hε hθ₀ hH0
        hs hPrev hc2 (hA_c2 hc2) hABC hI
    · have hc1 := (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2
      exact step1_ind_caseC1 hd hv hτ hγ hα₁_pos hω hφ hW_pos hW0_sob hWα_sob hε₀ hε hθ₀ hH0
        hs hPrev hAct hc1 (hA_c1 hc1) hABC hI
  · have hIn : deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im| := le_of_not_gt hAct
    have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
    have hF_inact : 10 * (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 3) ≤ deltaSeq γ ε₀ s := by
      linarith [hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s,
        Real.rpow_pos_of_pos (deltaSeq_pos hγ hε₀ s) ((3 : ℝ) / 2)]
    exact ⟨H.θ_seq s, step1_inactive_subcase (v := v) (φ := φ) (ε := ε) (E := v θ₀)
      hPs.propD.θ_mem hIn (hInact hIn).2 hF_inact⟩

end Step1InductionSection

end Papers.arxiv_2408_01913
