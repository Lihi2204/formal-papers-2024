module

public import Papers.arxiv_2408_01913.AbsenceCore
public import Papers.arxiv_2408_01913.MainGreen

/-!
# Borel–Cantelli Resonance Exclusion and Absence of Eigenvalues (`Lemma 8.1` and `Theorem 1.5`)

Proves the headline resonance-exclusion lemma (`Lemma 8.1` / `\ref{0e}`) and the absence of
eigenvalues for the Aubry dual operator `aubryDualOp v ω φ ε x` (`Theorem 1.5` / `\ref{aps}`) of
Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic operators on `ℤ^d` with
power-law long-range hopping* (`arXiv:2408.01913v1`, *Advances in Mathematics* 2025, CC0 1.0).

## Main declarations

- `lemma_0e`: **Lemma 8.1 (`\ref{0e}`)** — Borel–Cantelli exclusion
  `Q_s(θ) ∩ Λ_{2 N_s^{29}} = ∅` for all sufficiently large `s` and a.e. `θ ∈ [0, 1]`.
- `theorem_aps`: **Theorem 1.5 (`\ref{aps}`)** — absence of eigenvalues for
  `aubryDualOp v ω φ ε x : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)` across every `x : Fin d → ℝ` and
  every `E : ℂ` (for all sufficiently small `0 < ε₀ ≤ ε_bound`, `‖ε‖ ≤ ε₀`, `ω ∈ DC_{τ, γ}`, and
  `sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm`, without requiring `aubryDualOp` to
  be self-adjoint).

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1.3 (`\eqref{md2}`,
Theorem `\ref{aps}`, lines 328–356) and Section 8 (Lemma `\ref{0e}`, `\eqref{pai}`–`\eqref{poi}`,
lines 3026–3134).

## Formalization notes

The intermediate decay exponent `δ_s^{α₁ / (45 τ)} → 0` inside `AbsenceCore` preserves the
vanishing limit `s → ∞` of `ShiWen-manuscript.tex` lines 3122 and 3127.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section AbsenceOfEigenvaluesMain

variable {d : ℕ}

/-- **Lemma 8.1 (`\ref{0e}`)** — **Borel–Cantelli resonance exclusion**:
under `(d : ℝ) < τ`, `0 < γ`, `0 < ε₀`, and `deltaSeq γ ε₀ 0 < γ`, for almost every `θ ∈ [0, 1]`
there exists `s₀ : ℕ` such that for every `s ≥ s₀`, every resonant center `k ∈ Q_s(θ)` has
`‖k‖ > 2 * N_s^{29}`. -/
theorem lemma_0e {τ γ ε₀ : ℝ} (hdτ : (d : ℝ) < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0 : deltaSeq γ ε₀ 0 < γ) (ω : Fin d → ℝ) (H : ScaleHierarchy d) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∀ k ∈ resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∪
          resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s),
        2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖ :=
  ae_eventually_resonantSet_disjoint_box_hierarchy hdτ hγ hε₀ hδ0 ω H

/-- **Theorem 1.5 (`\ref{aps}`)** — **Absence of eigenvalues for the Aubry dual operator**:
under `1 ≤ d < α₀ < τ`, `2200 * τ < α₁`, `0 < γ`, cosine-type potential `v ∈ mathscr{V}_R`
(`IsCosineTypePotentialOn R κ₁ κ₂ v`), and hopping bound `W_norm ≥ 0`, there exists a uniform
smallness threshold `ε_bound > 0` such that for every `0 < ε₀ ≤ ε_bound`, every Diophantine
frequency `ω ∈ DC_{τ, γ}`, every hopping kernel `φ ∈ ℓ¹(ℤ^d)` with
`sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm`, and every coupling `‖ε‖ ≤ ε₀`,
the Aubry dual operator `aubryDualOp v ω φ ε x` has no eigenvalues `E : ℂ` for any
`x : Fin d → ℝ` (whether or not `aubryDualOp` is self-adjoint). -/
theorem theorem_aps {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      ∀ x : Fin d → ℝ, ∀ E : ℂ,
        ¬ Module.End.HasEigenvalue
          (aubryDualOp v ω φ ε x : Module.End ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) E := by
  obtain ⟨ε_ind, hε_ind, hInd⟩ := theorem_ind (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_noeig, hε_noeig, hNoEig⟩ :=
    aubryDualOp_no_eigenvalues_of_scaleHierarchy (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  refine ⟨min ε_ind ε_noeig, lt_min hε_ind hε_noeig, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε x E
  have hle_ind : ε₀ ≤ ε_ind := hle.trans (min_le_left _ _)
  have hle_noeig : ε₀ ≤ ε_noeig := hle.trans (min_le_right _ _)
  have hφ_ref : (∑' k : Fin d → ℤ, (‖reflectHopping φ k‖₊ : ℝ≥0∞)) < ⊤ := by
    rwa [tsum_nnnorm_reflectHopping]
  have hW_ref : sobolevNorm (α₁ + α₀) (hoppingOp (reflectHopping φ)) ≤ ENNReal.ofReal W_norm := by
    rwa [sobolevNorm_hoppingOp_reflectHopping]
  refine hNoEig hω hφ hW hε₀ hle_noeig hε (fun θ₀ hθ₀ ↦ ?_) x E
  exact hInd hω hφ_ref hW_ref hε₀ hle_ind hε hθ₀ rfl

end AbsenceOfEigenvaluesMain

end Papers.arxiv_2408_01913
