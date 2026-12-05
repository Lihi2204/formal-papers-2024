module

public import Papers.arxiv_2408_01913.ScaleHierarchy

/-!
# Kronecker Phase Invariance, Resonant Symmetry, and Collar Goodness

Establishes Kronecker-density phase invariance of opposite-branch resonance-difference sets on
half-integer shifted lattices, phase independence of the proximity and separated regimes `(C2)_s`
and `(C1)_s`, symmetry of distances between `(Q̃_s^-, Q_s^+)` and `(Q̃_s^+, Q_s^-)`, phase-uniform
optimal shift and center selection in Case `(C2)_s`, annular collar `(s - 1)`-goodness, top-down
nested finite-set enlargement, and sufficient criteria for multiscale `s`-goodness.

## Main declarations

- **Resonant capture and Kronecker phase invariance**: `HasResonantCapture`,
  `hasResonantCapture_zero`, `hasResonantCapture_of_propAF`, `deltaSeq_lt_two_thirds_rpow`,
  `resonantSet_eq_at_scale`, `resonantDiffSet`, `resonantDiffSet_eq_of_isDiophantine`,
  `isCaseC2At_iff_zero`, `isCaseC1At_iff_zero`, `sInf_dist_Qtilde_at_scale_symm`,
  `dist_gt_QtildePlus_QMinus_of_isCaseC1At`.
- **Resonant emptiness, nonemptiness, and Case `(C2)` shift selection**:
  `qSet_eq_empty_of_deltaSeq_le_abs_im`, `qPlus_qMinus_nonempty_of_abs_im_lt_deltaSeq`,
  `exists_c2_shift_and_center`.
- **Collar goodness, nested enlargement, and `s`-goodness criteria**:
  `omegaTildeBlock_nonempty_of_propAC`, `isGoodAtScale_collar_of_abc`,
  `norm_le_of_mem_btilde_tpl`, `exists_nested_enlargement`, `isGoodAtScale_of_disjoint_qSet`,
  `isGoodAtScale_of_halfIntNeighborhood`, `exists_eps_geom_bounds`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1 (Theorem `\ref{ge}`,
`\eqref{tl}`, line 250), Section 4.2 (Remark `\ref{dsq1}`, lines 875–904, 974–1038, 1218–1257),
and Section 4.3 (Remark on line 1636, `\eqref{dqs1+}`, lines 1630–1695, 1905–2002) of Yunfeng Shi
and Li Wen, *Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law
long-range hopping* (`arXiv:2408.01913v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Kronecker `θ`-Invariance, Resonant Distance Symmetry, and Collar Goodness -/

section KroneckerAndResonance
variable {d : ℕ}

/-- Resonant-capture property at scale `s`: `P_set θ s ⊆ shiftedLattice (cumShift H.l_seq s)` and
every shifted-lattice point within `< δ_s^(2/3)` of `∓θ_seq s` lies in `P_set θ s`. -/
@[expose] def HasResonantCapture (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ)
    (s : ℕ) : Prop :=
  (∀ θ : ℝ, H.P_set θ s ⊆ shiftedLattice (cumShift H.l_seq s)) ∧
  ∀ θ : ℝ, ∀ k ∈ shiftedLattice (cumShift H.l_seq s),
    min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
      (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)) <
      (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) → k ∈ H.P_set θ s

theorem hasResonantCapture_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) :
    HasResonantCapture H ω γ ε₀ s ↔
      (∀ θ : ℝ, H.P_set θ s ⊆ shiftedLattice (cumShift H.l_seq s)) ∧
      ∀ θ : ℝ, ∀ k ∈ shiftedLattice (cumShift H.l_seq s),
        min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)) <
          (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) → k ∈ H.P_set θ s := Iff.rfl

/-- At scale `0`, `HasResonantCapture` holds unconditionally because `P_0(θ) = shiftedLattice 0`. -/
theorem hasResonantCapture_zero (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) :
    HasResonantCapture H ω γ ε₀ 0 := ⟨fun _ ↦ by simp, fun _ _ hk _ ↦ by simpa using hk⟩

/-- `ScalePropA` and `ScalePropF` at scale `s` imply `HasResonantCapture` whenever `0 < δ_s`. -/
theorem hasResonantCapture_of_propAF {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {s : ℕ}
    (hA : ScalePropA H ω τ γ ε₀ s) (hF : ScalePropF H ω γ ε₀ s) (hδ : 0 < deltaSeq γ ε₀ s) :
    HasResonantCapture H ω γ ε₀ s :=
  ⟨hA.P_sub, fun θ k hk hlt ↦ hF θ k hk (hlt.trans (by
    linarith [Real.rpow_pos_of_pos hδ ((2 : ℝ) / 3)]))⟩

/-- Strict fractional-power inequality `δ_s < δ_s^(2/3)` when `0 < δ_s < 1`. -/
theorem deltaSeq_lt_two_thirds_rpow {γ ε₀ : ℝ} {s : ℕ} (h0 : 0 < deltaSeq γ ε₀ s)
    (h1 : deltaSeq γ ε₀ s < 1) : deltaSeq γ ε₀ s < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
  simpa using Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num : (2 : ℝ) / 3 < 1)

/-- Under `HasResonantCapture` and `0 < δ_s < 1`, `QPlus`, `QMinus`, `QtildePlus`, and
`QtildeMinus` coincide with full shifted-lattice `resonantSet`s. -/
theorem resonantSet_eq_at_scale {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (θ : ℝ) :
    QPlus H ω γ ε₀ θ s = resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) (deltaSeq γ ε₀ s) ∧
    QMinus H ω γ ε₀ θ s = resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) (deltaSeq γ ε₀ s) ∧
    QtildePlus H ω γ ε₀ θ s =
      resonantSet (cumShift H.l_seq s) ω θ (H.θ_seq s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) ∧
    QtildeMinus H ω γ ε₀ θ s =
      resonantSet (cumShift H.l_seq s) ω θ (-H.θ_seq s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) := by
  have hlt23 := deltaSeq_lt_two_thirds_rpow hδ0 hδ1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k
  · simp only [mem_QPlus, mem_resonantSet]
    exact ⟨fun ⟨hk, h⟩ ↦ ⟨hcap.1 θ hk, h⟩,
      fun ⟨hk, h⟩ ↦ ⟨hcap.2 θ k hk ((min_le_left _ _).trans_lt (h.trans hlt23)), h⟩⟩
  · simp only [mem_QMinus, mem_resonantSet, ← sub_eq_add_neg]
    exact ⟨fun ⟨hk, h⟩ ↦ ⟨hcap.1 θ hk, h⟩,
      fun ⟨hk, h⟩ ↦ ⟨hcap.2 θ k hk ((min_le_right _ _).trans_lt (h.trans hlt23)), h⟩⟩
  · simp only [mem_QtildePlus, mem_resonantSet]
    exact ⟨fun ⟨hk, h⟩ ↦ ⟨hcap.1 θ hk, h⟩,
      fun ⟨hk, h⟩ ↦ ⟨hcap.2 θ k hk ((min_le_left _ _).trans_lt h), h⟩⟩
  · simp only [mem_QtildeMinus, mem_resonantSet, ← sub_eq_add_neg]
    exact ⟨fun ⟨hk, h⟩ ↦ ⟨hcap.1 θ hk, h⟩,
      fun ⟨hk, h⟩ ↦ ⟨hcap.2 θ k hk ((min_le_right _ _).trans_lt h), h⟩⟩

/-- Integer difference set `{l ∈ ℤ^d | ∃ i ∈ resonantSet L ω θ z δ, ∃ j ∈ resonantSet L ω θ (-z) δ',
l = i - j}` between opposite-branch resonant sets on `shiftedLattice L`. -/
@[expose] def resonantDiffSet (L : Fin d → ℤ) (ω : Fin d → ℝ) (θ : ℝ) (z : ℂ) (δ δ' : ℝ) :
    Set (Fin d → ℤ) :=
  {l : Fin d → ℤ | ∃ i ∈ resonantSet L ω θ z δ, ∃ j ∈ resonantSet L ω θ (-z) δ',
    intToReal l = i - j}

theorem resonantDiffSet_def (L : Fin d → ℤ) (ω : Fin d → ℝ) (θ : ℝ) (z : ℂ) (δ δ' : ℝ) :
    resonantDiffSet L ω θ z δ δ' =
      {l : Fin d → ℤ | ∃ i ∈ resonantSet L ω θ z δ, ∃ j ∈ resonantSet L ω θ (-z) δ',
        intToReal l = i - j} := rfl

/-- Kronecker-density `θ`-invariance: for Diophantine `ω` (`d ≥ 1`, `γ > 0`), `resonantDiffSet` is
identical across all phases `θ₁, θ₂ : ℝ`. -/
theorem resonantDiffSet_eq_of_isDiophantine (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (L : Fin d → ℤ) (θ₁ θ₂ : ℝ) (z : ℂ)
    (δ δ' : ℝ) : resonantDiffSet L ω θ₁ z δ δ' = resonantDiffSet L ω θ₂ z δ δ' := by
  have hsub : ∀ a b : ℝ, resonantDiffSet L ω a z δ δ' ⊆ resonantDiffSet L ω b z δ δ' := by
    rintro a b l ⟨i, hi, j, hj, hl⟩
    rw [mem_resonantSet] at hi hj
    obtain ⟨m, hm⟩ := dense_dotOmega_of_isDiophantine hd hγ hω (b - a)
      (lt_min (sub_pos.mpr hi.2) (sub_pos.mpr hj.2))
    have hshift : ∀ (p : Fin d → ℝ) (w : ℂ) (r : ℝ), p ∈ shiftedLattice L →
        torusComplexNorm (((a + realDotOmega p ω : ℝ) : ℂ) + w) < r →
        torusRealNorm (b - a + dotOmega m ω) < r -
          torusComplexNorm (((a + realDotOmega p ω : ℝ) : ℂ) + w) →
        p + intToReal m ∈ resonantSet L ω b w r := fun p w r hp hpr hmr ↦ by
      refine mem_resonantSet.mpr ⟨add_intToReal_mem_shiftedLattice hp m, ?_⟩
      rw [show (((b + realDotOmega (p + intToReal m) ω : ℝ) : ℂ) + w) =
          (((b - a + dotOmega m ω : ℝ) : ℂ)) + (((a + realDotOmega p ω : ℝ) : ℂ) + w) by
        simp only [realDotOmega_add, intToReal_def, realDotOmega_intCast]; push_cast; ring]
      have htri := torusComplexNorm_add_le (((b - a + dotOmega m ω : ℝ) : ℂ))
        (((a + realDotOmega p ω : ℝ) : ℂ) + w)
      rw [torusComplexNorm_ofReal] at htri; linarith
    exact ⟨i + intToReal m, hshift i z δ hi.1 hi.2 (hm.trans_le (min_le_left _ _)),
      j + intToReal m, hshift j (-z) δ' hj.1 hj.2 (hm.trans_le (min_le_right _ _)),
      by rw [add_sub_add_right_eq_sub, hl]⟩
  exact Set.Subset.antisymm (hsub θ₁ θ₂) (hsub θ₂ θ₁)

private lemma qDiffSet_eq_resonantDiffSet {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ}
    {s : ℕ} (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (θ : ℝ) :
    {l : Fin d → ℤ | ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
      intToReal l = i - j} =
      resonantDiffSet (cumShift H.l_seq s) ω θ (H.θ_seq s)
        (deltaSeq γ ε₀ s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) := by
  have h := resonantSet_eq_at_scale hcap hδ0 hδ1 θ; simp only [resonantDiffSet, h.1, h.2.2.2]

/-- Phase independence of `IsCaseC2At`: `IsCaseC2At H ω τ γ ε₀ θ s` is equivalent to its `θ = 0`
instance whenever `ω` is Diophantine and `HasResonantCapture` holds at scale `s`. -/
theorem isCaseC2At_iff_zero (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ) {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (θ : ℝ) :
    IsCaseC2At H ω τ γ ε₀ θ s ↔ IsCaseC2At H ω τ γ ε₀ 0 s := by
  have hchar (φ : ℝ) : IsCaseC2At H ω τ γ ε₀ φ s ↔
      ∃ l ∈ resonantDiffSet (cumShift H.l_seq s) ω φ (H.θ_seq s)
        (deltaSeq γ ε₀ s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)),
        ‖l‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
    rw [← qDiffSet_eq_resonantDiffSet hcap hδ0 hδ1 φ]
    refine ⟨fun ⟨i, hi, j, hj, hle⟩ ↦ ?_, fun ⟨l, ⟨i, hi, j, hj, hl⟩, hle⟩ ↦
      ⟨i, hi, j, hj, by rwa [← hl, norm_intToReal]⟩⟩
    obtain ⟨l, hl⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice (hcap.1 φ hi.1) (hcap.1 φ hj.1)
    exact ⟨l, ⟨i, hi, j, hj, hl⟩, by rwa [← norm_intToReal, hl]⟩
  rw [hchar θ, hchar 0, resonantDiffSet_eq_of_isDiophantine hd hγ hω _ θ 0]

/-- Phase independence of `IsCaseC1At`: `IsCaseC1At H ω τ γ ε₀ θ s` is equivalent to its `θ = 0`
instance whenever `ω` is Diophantine and `HasResonantCapture` holds at scale `s`. -/
theorem isCaseC1At_iff_zero (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ) {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (θ : ℝ) :
    IsCaseC1At H ω τ γ ε₀ θ s ↔ IsCaseC1At H ω τ γ ε₀ 0 s := by
  rw [← not_isCaseC2At_iff_isCaseC1At, ← not_isCaseC2At_iff_isCaseC1At,
    isCaseC2At_iff_zero hd hγ hω hcap hδ0 hδ1 θ]

/-- Symmetry `dist(Q̃_s^-, Q_s^+) = dist(Q̃_s^+, Q_s^-)` of infimum distances between
opposite-branch enlarged and un-enlarged resonant sets at scale `s` when `ω` is Diophantine and
`HasResonantCapture` holds. -/
theorem sInf_dist_Qtilde_at_scale_symm (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (θ : ℝ) :
    sInf {r : ℝ | ∃ j ∈ QtildeMinus H ω γ ε₀ θ s, ∃ i ∈ QPlus H ω γ ε₀ θ s, ‖j - i‖ = r} =
      sInf {r : ℝ | ∃ j ∈ QtildePlus H ω γ ε₀ θ s, ∃ i ∈ QMinus H ω γ ε₀ θ s, ‖j - i‖ = r} := by
  have h := resonantSet_eq_at_scale hcap hδ0 hδ1 θ
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  simpa only [neg_neg] using sInf_dist_Qtilde_symm hd hγ hω θ (-H.θ_seq s)
    ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) (deltaSeq γ ε₀ s) (cumShift H.l_seq s)

/-- In the separated regime `IsCaseC1At H ω τ γ ε₀ θ s`, opposite-branch separation
`100 * N_{s+1}^3 < ‖i - j‖` also holds for all `i ∈ QMinus H ω γ ε₀ θ s` and
`j ∈ QtildePlus H ω γ ε₀ θ s`. -/
theorem dist_gt_QtildePlus_QMinus_of_isCaseC1At (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) {θ : ℝ} (hc1 : IsCaseC1At H ω τ γ ε₀ θ s)
    {i : Fin d → ℝ} (hi : i ∈ QMinus H ω γ ε₀ θ s)
    {j : Fin d → ℝ} (hj : j ∈ QtildePlus H ω γ ε₀ θ s) :
    100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 < ‖i - j‖ := by
  by_contra hle
  push Not at hle
  have hres := resonantSet_eq_at_scale hcap hδ0 hδ1 θ
  rw [hres.2.1] at hi; rw [hres.2.2.1] at hj
  obtain ⟨i', hi', j', hj', hle'⟩ := (exists_dist_le_Qtilde_symm hd hγ hω θ (H.θ_seq s)
    (deltaSeq γ ε₀ s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) (cumShift H.l_seq s)
    (100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3)).mpr ⟨i, hi, j, hj, hle⟩
  rw [← hres.1] at hi'; rw [← hres.2.2.2] at hj'
  exact not_lt_of_ge hle' (hc1 i' hi' j' hj')

/-- When `deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im|`, all resonant sets `QPlus`, `QMinus`, and `QSet` at
scale `s` are empty for every phase `θ : ℝ`. -/
theorem qSet_eq_empty_of_deltaSeq_le_abs_im {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ}
    {s : ℕ} (him : deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im|) (θ : ℝ) :
    QPlus H ω γ ε₀ θ s = ∅ ∧ QMinus H ω γ ε₀ θ s = ∅ ∧ QSet H ω γ ε₀ θ s = ∅ := by
  have hp : QPlus H ω γ ε₀ θ s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    rw [mem_QPlus] at hk
    have h1 := abs_im_le_torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at h1; linarith [hk.2]
  have hm : QMinus H ω γ ε₀ θ s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    rw [mem_QMinus] at hk
    have h1 := abs_im_le_torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1; linarith [hk.2]
  exact ⟨hp, hm, by rw [qSet_def, hp, hm, Set.empty_union]⟩

/-- When `|(H.θ_seq s).im| < deltaSeq γ ε₀ s`, both `QPlus` and `QMinus` are nonempty at every
phase `θ : ℝ`. -/
theorem qPlus_qMinus_nonempty_of_abs_im_lt_deltaSeq (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (him : |(H.θ_seq s).im| < deltaSeq γ ε₀ s) (θ : ℝ) :
    (QPlus H ω γ ε₀ θ s).Nonempty ∧ (QMinus H ω γ ε₀ θ s).Nonempty := by
  have hres := resonantSet_eq_at_scale hcap hδ0 hδ1 θ
  have hex : ∀ z : ℂ, |z.im| < deltaSeq γ ε₀ s →
      (resonantSet (cumShift H.l_seq s) ω θ z (deltaSeq γ ε₀ s)).Nonempty := fun z hz ↦ by
    have hdiff : 0 < deltaSeq γ ε₀ s ^ 2 - z.im ^ 2 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    obtain ⟨m, hm⟩ := dense_dotOmega_of_isDiophantine hd hγ hω
      (θ + realDotOmega (halfVec (cumShift H.l_seq s)) ω + z.re) (Real.sqrt_pos.mpr hdiff)
    refine ⟨intToReal m + halfVec (cumShift H.l_seq s), mem_resonantSet.mpr
      ⟨mem_shiftedLattice_iff_halfVec.mpr ⟨m, rfl⟩, ?_⟩⟩
    rw [torusComplexNorm_def,
      show (((θ + realDotOmega (intToReal m + halfVec (cumShift H.l_seq s)) ω : ℝ) : ℂ) + z).re =
        (θ + realDotOmega (halfVec (cumShift H.l_seq s)) ω + z.re) + dotOmega m ω by
        simp only [realDotOmega_add, intToReal_def, realDotOmega_intCast, Complex.add_re,
          Complex.ofReal_re]; ring,
      show (((θ + realDotOmega (intToReal m + halfVec (cumShift H.l_seq s)) ω : ℝ) : ℂ) + z).im =
        z.im by simp, ← Real.sqrt_sq hδ0.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by
      nlinarith [torusRealNorm_nonneg ((θ + realDotOmega (halfVec (cumShift H.l_seq s)) ω +
        z.re) + dotOmega m ω), Real.sq_sqrt hdiff.le])
  exact ⟨hres.1 ▸ hex (H.θ_seq s) him, hres.2.1 ▸ hex (-H.θ_seq s) (by simpa using him)⟩

private lemma int_inf_norm_nat (l : Fin d → ℤ) : ∃ n : ℕ, (n : ℝ) = ‖l‖ := by
  by_cases hd : d = 0
  · subst hd; exact ⟨0, by rw [Subsingleton.elim l 0, norm_zero, Nat.cast_zero]⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ ‖l j‖₊)
    exact ⟨(l i).natAbs, by
      rw [Pi.norm_def, hi, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]⟩

/-- Phase-independent choice of optimal integer shift `l_s ∈ ℤ^d` and half-integer center
`c_s ∈ {0, 1 / 2}` in the proximity regime `IsCaseC2At H ω τ γ ε₀ 0 s`. -/
theorem exists_c2_shift_and_center (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {H : ScaleHierarchy d} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) (hc2 : IsCaseC2At H ω τ γ ε₀ 0 s) :
    ∃ (l_s : Fin d → ℤ) (c_s : ℝ),
      ‖l_s‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ∧
      (∀ θ : ℝ, ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
        intToReal l_s = i - j) ∧
      (∀ θ : ℝ, ∀ i ∈ QPlus H ω γ ε₀ θ s, ∀ j ∈ QtildeMinus H ω γ ε₀ θ s,
        ‖l_s‖ ≤ ‖i - j‖) ∧ (c_s = 0 ∨ c_s = 1 / 2) ∧
      torusComplexNorm ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) <
        (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
  classical
  let D := fun θ : ℝ ↦ resonantDiffSet (cumShift H.l_seq s) ω θ (H.θ_seq s)
    (deltaSeq γ ε₀ s) ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
  have hEx : ∃ n : ℕ, ∃ l ∈ D 0, (n : ℝ) = ‖l‖ := by
    obtain ⟨i₀, hi₀, j₀, hj₀, _⟩ := hc2
    obtain ⟨l₀, hl₀⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice
      (hcap.1 0 hi₀.1) (hcap.1 0 hj₀.1)
    obtain ⟨n₀, hn₀⟩ := int_inf_norm_nat l₀
    refine ⟨n₀, l₀, ?_, hn₀⟩
    dsimp only [D]
    rw [← qDiffSet_eq_resonantDiffSet hcap hδ0 hδ1 0]
    exact ⟨i₀, hi₀, j₀, hj₀, hl₀⟩
  obtain ⟨l_s, hl_s, hn_min⟩ := Nat.find_spec hEx
  have hmin : ∀ θ : ℝ, ∀ i ∈ QPlus H ω γ ε₀ θ s, ∀ j ∈ QtildeMinus H ω γ ε₀ θ s,
      ‖l_s‖ ≤ ‖i - j‖ := fun θ i hi j hj ↦ by
    obtain ⟨l, hl⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice (hcap.1 θ hi.1) (hcap.1 θ hj.1)
    have hlD : l ∈ D 0 := by
      dsimp only [D]; rw [← resonantDiffSet_eq_of_isDiophantine hd hγ hω _ θ 0,
        ← qDiffSet_eq_resonantDiffSet hcap hδ0 hδ1 θ]; exact ⟨i, hi, j, hj, hl⟩
    obtain ⟨m, hm⟩ := int_inf_norm_nat l
    rw [← hn_min, ← hl, norm_intToReal, ← hm]; exact_mod_cast Nat.find_min' hEx ⟨l, hlD, hm⟩
  obtain ⟨i_w, hi_w, j_w, hj_w, hle_w⟩ := hc2
  have hl_bound : ‖l_s‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 :=
    (hmin 0 i_w hi_w j_w hj_w).trans hle_w
  have hl_all (θ : ℝ) : ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
      intToReal l_s = i - j := by
    have hlθ : l_s ∈ D θ := by
      dsimp only [D] at hl_s ⊢; rwa [resonantDiffSet_eq_of_isDiophantine hd hγ hω _ θ 0]
    dsimp only [D] at hlθ; rwa [← qDiffSet_eq_resonantDiffSet hcap hδ0 hδ1 θ] at hlθ
  obtain ⟨i₀, hi₀, j₀, hj₀, hl₀⟩ := hl_all 0
  let w : ℂ := (realDotOmega (intToReal l_s) ω : ℂ) + 2 * H.θ_seq s
  have hw_lt : torusComplexNorm w < 2 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
    rw [show w = (((0 + realDotOmega i₀ ω : ℝ) : ℂ) + H.θ_seq s) -
      (((0 + realDotOmega j₀ ω : ℝ) : ℂ) - H.θ_seq s) by
      simp only [w, hl₀, realDotOmega_sub]; push_cast; ring]
    linarith [torusComplexNorm_sub_le (((0 + realDotOmega i₀ ω : ℝ) : ℂ) + H.θ_seq s)
      (((0 + realDotOmega j₀ ω : ℝ) : ℂ) - H.θ_seq s), hi₀.2, hj₀.2,
      deltaSeq_lt_two_thirds_rpow hδ0 hδ1]
  have hmin_c := torusComplexNorm_half_mul w
  rw [show w / 2 = (realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s by
    have hhd : realDotOmega (halfVec l_s) ω = realDotOmega (intToReal l_s) ω / 2 := by
      simp only [realDotOmega_def, halfVec_apply, intToReal_apply, div_mul_eq_mul_div,
        Finset.sum_div]
    simp only [w, hhd]; push_cast; ring] at hmin_c
  by_cases hc_le : torusComplexNorm ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s) ≤
      torusComplexNorm ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - 1 / 2)
  · exact ⟨l_s, 0, hl_bound, hl_all, hmin, Or.inl rfl, by
      rw [Complex.ofReal_zero, sub_zero]; linarith [min_eq_left hc_le ▸ hmin_c]⟩
  · exact ⟨l_s, 1 / 2, hl_bound, hl_all, hmin, Or.inr rfl, by
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num]
      linarith [min_eq_right (le_of_not_ge hc_le) ▸ hmin_c]⟩

/-- Every enlarged block `omegaTildeBlock H t k` (`k ∈ H.P_set θ t`) is nonempty when `t = 0` or
`ScalePropA` and `ScalePropC` hold at scale `t`. -/
theorem omegaTildeBlock_nonempty_of_propAC {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} {t : ℕ}
    (ht : t = 0 ∨ (ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t))
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ t) : (omegaTildeBlock H t k).Nonempty := by
  rcases ht with rfl | ⟨hA, hC⟩
  · obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp (H.P_set_zero_eq θ ▸ hk)
    rw [show k = intToReal m by ext i; simp [hm]]; simp
  · refine Finset.card_pos.mp ?_
    rw [omegaTildeBlock_def, card_intBlockOfTemplate hA.Btilde_sub (hA.P_sub θ hk)]
    exact hC.one_le_card.trans (Finset.card_le_card (hC.A_sub_B.trans hA.B_sub_Btilde))

/-- Collar `(s - 1)`-goodness: for every `s ≥ 1` and `k ∈ H.P_set θ s`, the annular collar
`omegaTildeBlock H s k \ omegaBlock H s k` is `(s - 1)`-good whenever `(a)_t` and `(c)_t` hold up
to scale `s`. -/
theorem isGoodAtScale_collar_of_abc {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hPrev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t)
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ s) :
    IsGoodAtScale H ω γ ε₀ (s - 1) θ (omegaTildeBlock H s k \ omegaBlock H s k) := by
  have ⟨hAs, hCs⟩ := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  have hcore_good := hCs.sdiff_good θ k hk
  have hcol_sub : omegaTildeBlock H s k \ omegaBlock H s k ⊆
      omegaTildeBlock H s k \ coreBlock H s k :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (intBlockOfTemplate_mono hCs.A_sub_B k)
  refine ⟨fun s' hs' k' hk' k'' hk'' hsub1 hsub2 ↦ ?_,
    fun k' hk' hsub ↦ hcore_good.2 k' hk' (hsub.trans hcol_sub)⟩
  have h1 := hcore_good.1 s' hs' k' hk' k'' hk'' (hsub1.trans hcol_sub) hsub2
  obtain ⟨y, hy⟩ := omegaTildeBlock_nonempty_of_propAC (by
    rcases Nat.eq_zero_or_pos s' with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (hPrev s' (Finset.mem_Icc.mpr ⟨hpos, by omega⟩))) (hk'.elim And.left And.left)
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (h1 hx)).1, fun hxB ↦ ?_⟩
  have hinc := hAs.nest_B θ k hk (s' + 1) (by omega) k'' hk'' ⟨x, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩
  exact (Finset.mem_sdiff.mp (hsub1 hy)).2 (hinc (intBlockOfTemplate_mono
    (hPrev (s' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1.B_sub_Btilde k'' (hsub2 hy)))

/-- Uniform radius bound `‖x‖ ≤ N_t^5 + 50 N_{t-1}^5` for elements of `H.Btilde_tpl t` under
`ScalePropA`. -/
theorem norm_le_of_mem_btilde_tpl {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ} {t : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (h0 : deltaSeq γ ε₀ 0 < γ)
    (hA : ScalePropA H ω τ γ ε₀ t) {x : Fin d → ℝ} (hx : x ∈ H.Btilde_tpl t) :
    ‖x‖ ≤ (scaleN τ γ ε₀ t : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (t - 1) : ℝ) ^ 5 := by
  by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 (t - 1)
  · exact (hA.caseC2 hc2).2.2.2.2.2.2.2 x hx
  · have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 t
    linarith [(hA.caseC1 ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (t - 1)).mp hc2)).2.2.2.2.2
      x hx, pow_le_pow_right₀ hN1 (by omega : 3 ≤ 5)]

/-- Finite-set nested enlargement: every finite `Λ ⊂ ℤ^d` admits an enlargement `Λtilde ⊇ Λ`
within distance `50 * N_s^5` that is closed under intersecting enlarged blocks `Ω̃_k^t` across
scales `1 ≤ t ≤ s`. -/
theorem exists_nested_enlargement {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (s : ℕ) (hA : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t) (θ : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    ∃ Λtilde : Finset (Fin d → ℤ), Λ ⊆ Λtilde ∧
      (∀ x ∈ Λtilde, ∃ y ∈ Λ, ‖x - y‖ ≤ 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ∧
      ∀ t ∈ Finset.Icc 1 s, ∀ k ∈ H.P_set θ t,
        (Λtilde ∩ omegaTildeBlock H t k).Nonempty → omegaTildeBlock H t k ⊆ Λtilde := by
  let D (t : ℕ) : ℝ := 2 * ((scaleN τ γ ε₀ t : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (t - 1) : ℝ) ^ 5)
  obtain ⟨Λtilde, hsub, hdist, hclosed⟩ := enlargeNestedFinset s Λ
    (fun t ↦ (omegaTildeBlock H t) '' H.P_set θ t) D (fun t _ ↦ by dsimp only [D]; positivity)
    (fun t ht B ⟨k, _, hBk⟩ x hx y hy ↦ by
      subst hBk
      have hxy : ‖x - y‖ ≤ ‖intToReal x - k‖ + ‖intToReal y - k‖ := by
        rw [← norm_intToReal_sub, show intToReal x - intToReal y =
          (intToReal x - k) - (intToReal y - k) by abel]; exact norm_sub_le _ _
      dsimp only [D]
      linarith [norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0 (hA t ht) (mem_omegaTildeBlock.mp hx),
        norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0 (hA t ht) (mem_omegaTildeBlock.mp hy)])
    (fun t ht _ ⟨k₁, hk₁, hB₁⟩ _ ⟨k₂, hk₂, hB₂⟩ hne ↦ by
      subst hB₁; subst hB₂
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hsep := (hA t ht).sep θ k₁ hk₁ k₂ hk₂ (fun h ↦ hne (congrArg _ h)) x hx₁ x hx₂
      simp only [sub_self, norm_zero] at hsep; linarith [zetaTildeSeq_nonneg H t])
    (fun t' t _ hlt hts _ ⟨k', hk', hB'⟩ _ ⟨k, hk, hB⟩ hne ↦ by
      subst hB'; subst hB; rw [Finset.inter_comm] at hne
      exact (hA t (Finset.mem_Icc.mpr ⟨by omega, hts⟩)).nest_Btilde θ k hk t' hlt k' hk' hne)
  have hsum_le (n : ℕ) : ∑ t ∈ Finset.Icc 1 n, D t ≤ 50 * (scaleN τ γ ε₀ n : ℝ) ^ 5 := by
    cases n with
    | zero => simp
    | succ m =>
        have hstrong : ∀ r : ℕ,
            ∑ t ∈ Finset.Icc 1 (r + 1), D t ≤ 3 * (scaleN τ γ ε₀ (r + 1) : ℝ) ^ 5 := fun r ↦ by
          induction r with
          | zero =>
              have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ 1 : ℝ) := by
                exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 1
              simp only [Finset.Icc_self, Finset.sum_singleton, D, Nat.sub_self]
              linarith [le_self_pow₀ hN1 (by omega : 5 ≠ 0), hN_grow 0]
          | succ r ih =>
              rw [Finset.sum_Icc_succ_top (by omega)]
              have hNr : (1 : ℝ) ≤ (scaleN τ γ ε₀ (r + 2) : ℝ) := by
                exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (r + 2)
              have hD : D (r + 1 + 1) = 2 * ((scaleN τ γ ε₀ (r + 2) : ℝ) ^ 5 +
                  50 * (scaleN τ γ ε₀ (r + 1) : ℝ) ^ 5) := rfl
              rw [hD]; nlinarith [le_self_pow₀ hNr (by omega : 5 ≠ 0), hN_grow (r + 1),
                show (0 : ℝ) ≤ (scaleN τ γ ε₀ (r + 1) : ℝ) ^ 5 by positivity]
        exact (hstrong m).trans (by
          nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ (m + 1) : ℝ) ^ 5 by positivity])
  refine ⟨Λtilde, hsub, fun x hx ↦ ?_, fun t ht k hk hne ↦ hclosed t ht _ ⟨k, hk, rfl⟩ hne⟩
  obtain ⟨y, hy, hxy⟩ := hdist x hx; exact ⟨y, hy, hxy.trans (hsum_le s)⟩

/-- Any finite set `Λtilde` closed under intersecting `Ω̃_k^t` (`1 ≤ t ≤ s`) and containing no
resonant block `Ω̃_k^s` (`k ∈ Q_s(θ)`) is `s`-good. -/
theorem isGoodAtScale_of_disjoint_qSet {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    {s : ℕ} (hAC : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t)
    {θ : ℝ} {Λtilde : Finset (Fin d → ℤ)}
    (hclosed : ∀ t ∈ Finset.Icc 1 s, ∀ k ∈ H.P_set θ t,
      (Λtilde ∩ omegaTildeBlock H t k).Nonempty → omegaTildeBlock H t k ⊆ Λtilde)
    (hdisj : ∀ k ∈ QSet H ω γ ε₀ θ s, ¬ omegaTildeBlock H s k ⊆ Λtilde) :
    IsGoodAtScale H ω γ ε₀ s θ Λtilde := by
  refine ⟨fun s' hs' k' hk' k hk hsub1 hsub2 ↦ ?_, fun k _ hsub hq ↦ hdisj k hq hsub⟩
  obtain ⟨x, hx⟩ := omegaTildeBlock_nonempty_of_propAC (by
    rcases Nat.eq_zero_or_pos s' with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (hAC s' (Finset.mem_Icc.mpr ⟨hpos, by omega⟩))) (hk'.elim And.left And.left)
  have hs'1 : s' + 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact hclosed (s' + 1) hs'1 k hk ⟨x, Finset.mem_inter.mpr ⟨hsub1 hx,
    intBlockOfTemplate_mono (hAC (s' + 1) hs'1).1.B_sub_Btilde k (hsub2 hx)⟩⟩

/-- If every `k ∈ halfIntNeighborhood Λtilde` avoids `(∓θ_seq s)` by at least `δ_s`, and `Λtilde`
is closed under `Ω̃_k^t` (`1 ≤ t ≤ s`), then `Λtilde` is `s`-good. -/
theorem isGoodAtScale_of_halfIntNeighborhood {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    {s : ℕ} (hAC : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t)
    {θ : ℝ} {Λtilde : Finset (Fin d → ℤ)}
    (hclosed : ∀ t ∈ Finset.Icc 1 s, ∀ k ∈ H.P_set θ t,
      (Λtilde ∩ omegaTildeBlock H t k).Nonempty → omegaTildeBlock H t k ⊆ Λtilde)
    (hnr : ∀ k ∈ halfIntNeighborhood Λtilde,
      deltaSeq γ ε₀ s ≤ min
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))) :
    IsGoodAtScale H ω γ ε₀ s θ Λtilde := by
  refine isGoodAtScale_of_disjoint_qSet hAC hclosed fun k hk hsub ↦ ?_
  have hkP : k ∈ H.P_set θ s := hk.elim And.left And.left
  have hkL : k ∈ shiftedLattice (cumShift H.l_seq s) := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simpa using hkP
    · exact (hAC s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)).1.P_sub θ hkP
  obtain ⟨m₀, hm₀⟩ := mem_shiftedLattice_iff_halfVec.mp hkL
  let n : Fin d → ℤ := fun i ↦ ⌊k i + 1 / 2⌋
  have hdist : ‖intToReal n - k‖ ≤ 1 / 2 :=
    pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun i ↦ by
      rw [Pi.sub_apply, intToReal_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Int.lt_floor_add_one (k i + 1 / 2)],
        by linarith [Int.floor_le (k i + 1 / 2)]⟩
  have hn_mem : n ∈ omegaTildeBlock H s k := by
    rw [mem_omegaTildeBlock]
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have hkm : k = intToReal m₀ := by ext i; simp [hm₀]
      have hnm : n = m₀ := by
        ext i; dsimp only [n]; rw [hkm, intToReal_apply, Int.floor_intCast_add]
        have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        omega
      simp [hkm, hnm]
    · have hAs := (hAC s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)).1
      have hsubL := intToReal_sub_mem_shiftedLattice hkL n
      have hNs1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 s
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 (s - 1)
      · exact (hAs.caseC2 hc2).2.2.2.2.2.2.1 _ hsubL
          (hdist.trans (by linarith [one_le_pow₀ hNs1 (n := 5)]))
      · exact (hAs.caseC1 ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (s - 1)).mp hc2)).2.2.2.2.1
          _ hsubL (hdist.trans (by linarith [one_le_pow₀ hNs1 (n := 3)]))
  have hk_nbhd : k ∈ halfIntNeighborhood Λtilde := mem_halfIntNeighborhood.mpr
    ⟨⟨m₀ + m₀ + cumShift H.l_seq s, by ext i; simp [hm₀, intToReal_apply]; ring⟩,
     n, hsub hn_mem, by rwa [norm_sub_rev]⟩
  have hge := hnr k hk_nbhd
  rcases hk with ⟨_, hlt⟩ | ⟨_, hlt⟩
  · linarith [hge.trans (min_le_left _ _)]
  · linarith [hge.trans (min_le_right _ _)]

/-- Parameter threshold `ε_max > 0` ensuring `δ_0 < min γ (1 / 64)`, the scale-growth bound
`50 * N_t^5 < N_{t+1} / 10`, and the Diophantine cluster-separation bound across all scales. -/
theorem exists_eps_geom_bounds {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ ε_max > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_max →
      deltaSeq γ ε₀ 0 < min γ (1 / 64) ∧
      (∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10) ∧
      (∀ t : ℕ, 1000 * (scaleN τ γ ε₀ (t + 1) : ℝ) ^ 5 <
        (γ / (20 * (deltaSeq γ ε₀ t) ^ ((2 : ℝ) / 3))) ^ (1 / τ)) := by
  let c : ℝ := min γ (1 / 64) / 2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨ε₂, hε₂, hg⟩ := scaleN_five_lt_div_ten hτ hγ
  obtain ⟨ε₃, hε₃, hd⟩ := diophantine_sep_gt_scaleN_five hτ hγ
  refine ⟨min (c ^ (30 : ℕ)) (min ε₂ ε₃), by positivity, fun ε₀ hε₀ hle ↦ ?_⟩
  refine ⟨?_, hg ε₀ hε₀ ((hle.trans (min_le_right _ _)).trans (min_le_left _ _)),
    hd ε₀ hε₀ ((hle.trans (min_le_right _ _)).trans (min_le_right _ _))⟩
  rw [deltaSeq_zero]
  calc ε₀ ^ ((1 : ℝ) / 30) ≤ (c ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) :=
        Real.rpow_le_rpow hε₀.le (hle.trans (min_le_left _ _)) (by positivity)
    _ = c := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]; norm_num
    _ < min γ (1 / 64) := by dsimp only [c]; linarith [lt_min hγ (by norm_num : (0 : ℝ) < 1 / 64)]

end KroneckerAndResonance

end Papers.arxiv_2408_01913
