module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Physically
   Consistent Modeling of Stacked Intelligent Metasurfaces Implemented with Beyond Diagonal
   RIS", arXiv:2402.12602 (v2), https://arxiv.org/abs/2402.12602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12602.NetworkModel

/-!
# General and Simplified SIM-Aided Channel Models

This module formalizes Section III (equations `(17)`–`(35)`) and Section IV (equations
`(36)`–`(40)`) of Nerini and Clerckx (`arXiv:2402.12602v2`), deriving the physically consistent
multiport SIM-aided channel matrix and its unilateral, decoupled simplification.

## Main declarations

- `Papers.arxiv_2402_12602.SimSystem.blockScattering`: single-block scattering matrix
  $\mathbf{S}^{(\ell)} = \mathbf{H}^{(\ell)} \star \boldsymbol{\Theta}^{(\ell)}$
  (equations `(17)`–`(21)`).
- `Papers.arxiv_2402_12602.SimSystem.cumulScattering`: recursive cumulative scattering matrix
  $\bar{\mathbf{S}}^{(\ell)}$ of the first $\ell$ SIM blocks (equations `(22)`–`(26)`).
- `Papers.arxiv_2402_12602.SimSystem.totalScattering`: end-to-end scattering matrix
  $\mathbf{S} = \bar{\mathbf{S}}^{(L)} \star \mathbf{H}^{R}$ (equations `(27)`–`(31)`).
- `Papers.arxiv_2402_12602.generalChannelMatrix` and
  `Papers.arxiv_2402_12602.terminal_voltage_relation_matched`: derivation of
  $\mathbf{H} = \mathbf{S}_{21}(\mathbf{I} + \mathbf{S}_{11})^{-1}$ under matched terminations
  (equations `(32)`–`(35)`).
- `Papers.arxiv_2402_12602.SimSystem.IsUnilateralDecoupled`,
  `Papers.arxiv_2402_12602.SimSystem.simCascadeProduct`, and
  `Papers.arxiv_2402_12602.generalChannelMatrix_of_isUnilateralDecoupled`: reduction to the
  simplified cascade channel model
  $\mathbf{H} = \bar{\mathbf{H}}^{R}\bar{\boldsymbol{\Theta}}^{(L)}\bar{\mathbf{H}}^{(L)}
  \cdots\bar{\boldsymbol{\Theta}}^{(1)}\bar{\mathbf{H}}^{(1)}$ (equations `(36)`–`(40)`).

## Source correspondence

- Section III, equations `(17)`–`(35)`: single-block, cumulative, and total SIM scattering
  matrices and matched-termination voltage transfer matrix.
- Section IV, equations `(36)`–`(40)`: unilateral and mutual-coupling-free specialization.
-/

public section

namespace Papers.arxiv_2402_12602

open scoped Matrix

section GeneralChannelModel

variable {M K N L : ℕ}

/-- Input port index type of the `ℓ`th SIM block (`0`-indexed): `Fin M` for `ℓ = 0` (`\ell = 1`)
and `Fin N` for `ℓ = k + 1` (`\ell = 2, ..., L`). -/
abbrev blockInPort (M N : ℕ) : ℕ → Type
  | 0 => Fin M
  | _ + 1 => Fin N

/-- Scattering matrix `S^{(\ell)}` of the `ℓ`th SIM block (`0`-indexed `ℓ < L`), formed by
cascading the channel `H^{(\ell)}` with the RIS `Θ^{(\ell)}` via the Redheffer star product
(equation `(17)`). -/
@[expose] noncomputable def SimSystem.blockScattering (sys : SimSystem M K N L) (ℓ : ℕ)
    (hℓ : ℓ < L) :
    Matrix (blockInPort M N ℓ ⊕ Fin N) (blockInPort M N ℓ ⊕ Fin N) ℂ :=
  match ℓ with
  | 0 => Matrix.redhefferStar sys.firstChannel (sys.risScattering ⟨0, hℓ⟩)
  | k + 1 =>
    Matrix.redhefferStar (sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hℓ⟩)
      (sys.risScattering ⟨k + 1, hℓ⟩)

@[simp]
theorem SimSystem.blockScattering_zero (sys : SimSystem M K N L) (h0 : 0 < L) :
    sys.blockScattering 0 h0 = Matrix.redhefferStar sys.firstChannel (sys.risScattering ⟨0, h0⟩) :=
  rfl

@[simp]
theorem SimSystem.blockScattering_succ (sys : SimSystem M K N L) (k : ℕ) (hk : k + 1 < L) :
    sys.blockScattering (k + 1) hk =
      Matrix.redhefferStar (sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩)
        (sys.risScattering ⟨k + 1, hk⟩) :=
  rfl

/-- `(1, 1)` block of the first SIM block scattering matrix `S^{(1)}` (equation `(18)`). -/
theorem SimSystem.blockScattering_zero_toBlocks₁₁ (sys : SimSystem M K N L) (h0 : 0 < L) :
    (sys.blockScattering 0 h0).toBlocks₁₁ =
      sys.firstChannel.toBlocks₁₁ +
        sys.firstChannel.toBlocks₁₂ *
          (1 - (sys.risScattering ⟨0, h0⟩).toBlocks₁₁ * sys.firstChannel.toBlocks₂₂)⁻¹ *
          (sys.risScattering ⟨0, h0⟩).toBlocks₁₁ * sys.firstChannel.toBlocks₂₁ :=
  rfl

/-- `(1, 2)` block of the first SIM block scattering matrix `S^{(1)}` (equation `(19)`). -/
theorem SimSystem.blockScattering_zero_toBlocks₁₂ (sys : SimSystem M K N L) (h0 : 0 < L) :
    (sys.blockScattering 0 h0).toBlocks₁₂ =
      sys.firstChannel.toBlocks₁₂ *
        (1 - (sys.risScattering ⟨0, h0⟩).toBlocks₁₁ * sys.firstChannel.toBlocks₂₂)⁻¹ *
        (sys.risScattering ⟨0, h0⟩).toBlocks₁₂ :=
  rfl

/-- `(2, 1)` block of the first SIM block scattering matrix `S^{(1)}` (equation `(20)`). -/
theorem SimSystem.blockScattering_zero_toBlocks₂₁ (sys : SimSystem M K N L) (h0 : 0 < L) :
    (sys.blockScattering 0 h0).toBlocks₂₁ =
      (sys.risScattering ⟨0, h0⟩).toBlocks₂₁ *
        (1 - sys.firstChannel.toBlocks₂₂ * (sys.risScattering ⟨0, h0⟩).toBlocks₁₁)⁻¹ *
        sys.firstChannel.toBlocks₂₁ :=
  rfl

/-- `(2, 2)` block of the first SIM block scattering matrix `S^{(1)}` (equation `(21)`). -/
theorem SimSystem.blockScattering_zero_toBlocks₂₂ (sys : SimSystem M K N L) (h0 : 0 < L) :
    (sys.blockScattering 0 h0).toBlocks₂₂ =
      (sys.risScattering ⟨0, h0⟩).toBlocks₂₂ +
        (sys.risScattering ⟨0, h0⟩).toBlocks₂₁ *
          (1 - sys.firstChannel.toBlocks₂₂ * (sys.risScattering ⟨0, h0⟩).toBlocks₁₁)⁻¹ *
          sys.firstChannel.toBlocks₂₂ * (sys.risScattering ⟨0, h0⟩).toBlocks₁₂ :=
  rfl

/-- `(1, 1)` block of the `(k + 2)`-th SIM block scattering matrix `S^{(\ell)}` for `\ell ≥ 2`
(equation `(18)`). -/
theorem SimSystem.blockScattering_succ_toBlocks₁₁ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let H := sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let Θ := sys.risScattering ⟨k + 1, hk⟩
    (sys.blockScattering (k + 1) hk).toBlocks₁₁ =
      H.toBlocks₁₁ + H.toBlocks₁₂ * (1 - Θ.toBlocks₁₁ * H.toBlocks₂₂)⁻¹ *
        Θ.toBlocks₁₁ * H.toBlocks₂₁ :=
  rfl

/-- `(1, 2)` block of the `(k + 2)`-th SIM block scattering matrix `S^{(\ell)}` for `\ell ≥ 2`
(equation `(19)`). -/
theorem SimSystem.blockScattering_succ_toBlocks₁₂ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let H := sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let Θ := sys.risScattering ⟨k + 1, hk⟩
    (sys.blockScattering (k + 1) hk).toBlocks₁₂ =
      H.toBlocks₁₂ * (1 - Θ.toBlocks₁₁ * H.toBlocks₂₂)⁻¹ * Θ.toBlocks₁₂ :=
  rfl

/-- `(2, 1)` block of the `(k + 2)`-th SIM block scattering matrix `S^{(\ell)}` for `\ell ≥ 2`
(equation `(20)`). -/
theorem SimSystem.blockScattering_succ_toBlocks₂₁ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let H := sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let Θ := sys.risScattering ⟨k + 1, hk⟩
    (sys.blockScattering (k + 1) hk).toBlocks₂₁ =
      Θ.toBlocks₂₁ * (1 - H.toBlocks₂₂ * Θ.toBlocks₁₁)⁻¹ * H.toBlocks₂₁ :=
  rfl

/-- `(2, 2)` block of the `(k + 2)`-th SIM block scattering matrix `S^{(\ell)}` for `\ell ≥ 2`
(equation `(21)`). -/
theorem SimSystem.blockScattering_succ_toBlocks₂₂ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let H := sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let Θ := sys.risScattering ⟨k + 1, hk⟩
    (sys.blockScattering (k + 1) hk).toBlocks₂₂ =
      Θ.toBlocks₂₂ + Θ.toBlocks₂₁ * (1 - H.toBlocks₂₂ * Θ.toBlocks₁₁)⁻¹ *
        H.toBlocks₂₂ * Θ.toBlocks₁₂ :=
  rfl

/-- Recursive equivalent scattering matrix `\bar{S}^{(\ell)}` of the first `k + 1` SIM blocks
(equations `(22)`–`(26)`): `\bar{S}^{(1)} = S^{(1)}` and
`\bar{S}^{(\ell)} = \bar{S}^{(\ell-1)} \star S^{(\ell)}`. -/
@[expose] noncomputable def SimSystem.cumulScattering (sys : SimSystem M K N L) :
    (k : ℕ) → k < L → Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ
  | 0, h0 => sys.blockScattering 0 h0
  | k + 1, hk =>
    Matrix.redhefferStar (sys.cumulScattering k (Nat.lt_of_succ_lt hk))
      (sys.blockScattering (k + 1) hk)

@[simp]
theorem SimSystem.cumulScattering_zero (sys : SimSystem M K N L) (h0 : 0 < L) :
    sys.cumulScattering 0 h0 = sys.blockScattering 0 h0 :=
  rfl

@[simp]
theorem SimSystem.cumulScattering_succ (sys : SimSystem M K N L) (k : ℕ) (hk : k + 1 < L) :
    sys.cumulScattering (k + 1) hk =
      Matrix.redhefferStar (sys.cumulScattering k (Nat.lt_of_succ_lt hk))
        (sys.blockScattering (k + 1) hk) :=
  rfl

/-- Recursive `(1, 1)` block of `\bar{S}^{(\ell)}` (equation `(23)`). -/
theorem SimSystem.cumulScattering_succ_toBlocks₁₁ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let Sbar := sys.cumulScattering k (Nat.lt_of_succ_lt hk)
    let Snext := sys.blockScattering (k + 1) hk
    (sys.cumulScattering (k + 1) hk).toBlocks₁₁ =
      Sbar.toBlocks₁₁ + Sbar.toBlocks₁₂ * (1 - Snext.toBlocks₁₁ * Sbar.toBlocks₂₂)⁻¹ *
        Snext.toBlocks₁₁ * Sbar.toBlocks₂₁ :=
  rfl

/-- Recursive `(1, 2)` block of `\bar{S}^{(\ell)}` (equation `(24)`). -/
theorem SimSystem.cumulScattering_succ_toBlocks₁₂ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let Sbar := sys.cumulScattering k (Nat.lt_of_succ_lt hk)
    let Snext := sys.blockScattering (k + 1) hk
    (sys.cumulScattering (k + 1) hk).toBlocks₁₂ =
      Sbar.toBlocks₁₂ * (1 - Snext.toBlocks₁₁ * Sbar.toBlocks₂₂)⁻¹ * Snext.toBlocks₁₂ :=
  rfl

/-- Recursive `(2, 1)` block of `\bar{S}^{(\ell)}` (equation `(25)`). -/
theorem SimSystem.cumulScattering_succ_toBlocks₂₁ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let Sbar := sys.cumulScattering k (Nat.lt_of_succ_lt hk)
    let Snext := sys.blockScattering (k + 1) hk
    (sys.cumulScattering (k + 1) hk).toBlocks₂₁ =
      Snext.toBlocks₂₁ * (1 - Sbar.toBlocks₂₂ * Snext.toBlocks₁₁)⁻¹ * Sbar.toBlocks₂₁ :=
  rfl

/-- Recursive `(2, 2)` block of `\bar{S}^{(\ell)}` (equation `(26)`). -/
theorem SimSystem.cumulScattering_succ_toBlocks₂₂ (sys : SimSystem M K N L) (k : ℕ)
    (hk : k + 1 < L) :
    let Sbar := sys.cumulScattering k (Nat.lt_of_succ_lt hk)
    let Snext := sys.blockScattering (k + 1) hk
    (sys.cumulScattering (k + 1) hk).toBlocks₂₂ =
      Snext.toBlocks₂₂ + Snext.toBlocks₂₁ * (1 - Sbar.toBlocks₂₂ * Snext.toBlocks₁₁)⁻¹ *
        Sbar.toBlocks₂₂ * Snext.toBlocks₁₂ :=
  rfl

/-- End-to-end scattering matrix `S = \bar{S}^{(L)} \star H^R` of the SIM-aided wireless
channel between the `M` transmit antennas and `K` receive antennas (equation `(27)`). -/
@[expose] noncomputable def SimSystem.totalScattering (sys : SimSystem M K N L) (hL : 0 < L) :
    Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ :=
  Matrix.redhefferStar (sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one)) sys.rxChannel

/-- Definitional unfolding lemma for `SimSystem.totalScattering`. -/
theorem SimSystem.totalScattering_def (sys : SimSystem M K N L) (hL : 0 < L) :
    sys.totalScattering hL =
      Matrix.redhefferStar (sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one))
        sys.rxChannel :=
  rfl

/-- `(1, 1)` block of the end-to-end scattering matrix `S` (equation `(28)`). -/
theorem SimSystem.totalScattering_toBlocks₁₁ (sys : SimSystem M K N L) (hL : 0 < L) :
    let SbarL := sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one)
    (sys.totalScattering hL).toBlocks₁₁ =
      SbarL.toBlocks₁₁ + SbarL.toBlocks₁₂ *
        (1 - sys.rxChannel.toBlocks₁₁ * SbarL.toBlocks₂₂)⁻¹ *
        sys.rxChannel.toBlocks₁₁ * SbarL.toBlocks₂₁ :=
  rfl

/-- `(1, 2)` block of the end-to-end scattering matrix `S` (equation `(29)`). -/
theorem SimSystem.totalScattering_toBlocks₁₂ (sys : SimSystem M K N L) (hL : 0 < L) :
    let SbarL := sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one)
    (sys.totalScattering hL).toBlocks₁₂ =
      SbarL.toBlocks₁₂ * (1 - sys.rxChannel.toBlocks₁₁ * SbarL.toBlocks₂₂)⁻¹ *
        sys.rxChannel.toBlocks₁₂ :=
  rfl

/-- `(2, 1)` block of the end-to-end scattering matrix `S` (equation `(30)`). -/
theorem SimSystem.totalScattering_toBlocks₂₁ (sys : SimSystem M K N L) (hL : 0 < L) :
    let SbarL := sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one)
    (sys.totalScattering hL).toBlocks₂₁ =
      sys.rxChannel.toBlocks₂₁ * (1 - SbarL.toBlocks₂₂ * sys.rxChannel.toBlocks₁₁)⁻¹ *
        SbarL.toBlocks₂₁ :=
  rfl

/-- `(2, 2)` block of the end-to-end scattering matrix `S` (equation `(31)`). -/
theorem SimSystem.totalScattering_toBlocks₂₂ (sys : SimSystem M K N L) (hL : 0 < L) :
    let SbarL := sys.cumulScattering (L - 1) (Nat.sub_lt hL zero_lt_one)
    (sys.totalScattering hL).toBlocks₂₂ =
      sys.rxChannel.toBlocks₂₂ + sys.rxChannel.toBlocks₂₁ *
        (1 - SbarL.toBlocks₂₂ * sys.rxChannel.toBlocks₁₁)⁻¹ *
        SbarL.toBlocks₂₂ * sys.rxChannel.toBlocks₁₂ :=
  rfl

/-- General SIM-aided channel matrix `H = S₂₁ * (1 + S₁₁)⁻¹` relating transmitter port voltages
to receiver port voltages under matched terminations (equation `(35)`). -/
@[expose] noncomputable def generalChannelMatrix (S : Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  S.toBlocks₂₁ * (1 + S.toBlocks₁₁)⁻¹

/-- Definitional unfolding lemma for `generalChannelMatrix`. -/
theorem generalChannelMatrix_def (S : Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ) :
    generalChannelMatrix S = S.toBlocks₂₁ * (1 + S.toBlocks₁₁)⁻¹ :=
  rfl

private lemma elim_scattering_eq {S : Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ}
    {aT bT : Fin M → ℂ} {aR bR : Fin K → ℂ}
    (hS : S *ᵥ Sum.elim aT aR = Sum.elim bT bR) :
    S.toBlocks₁₁ *ᵥ aT + S.toBlocks₁₂ *ᵥ aR = bT ∧
      S.toBlocks₂₁ *ᵥ aT + S.toBlocks₂₂ *ᵥ aR = bR := by
  have hS' : Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ *ᵥ
      Sum.elim aT aR = Sum.elim bT bR := by
    rwa [Matrix.fromBlocks_toBlocks]
  rw [Matrix.fromBlocks_mulVec] at hS'
  refine ⟨?_, ?_⟩
  · ext i
    have h1 := congr_fun hS' (Sum.inl i)
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h1
    exact h1
  · ext j
    have h2 := congr_fun hS' (Sum.inr j)
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h2
    exact h2

/-- Under matched source and load impedances `Z_T = Z₀ I`, `Z_R = Z₀ I` (`2 * Z₀ ≠ 0`), the
termination boundary conditions `(1)` and `(7)` reduce to `a_T = b_{s,T}` and `a_R = 0`
(equation `(33)`). -/
theorem matched_boundary_waves {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    {vsT aT bT : Fin M → ℂ} {aR bR : Fin K → ℂ}
    (hTx : TxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT aT bT)
    (hRx : RxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin K ↦ Z₀) Z₀) aR bR) :
    aT = sourceWaveVector (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT ∧ aR = 0 := by
  have hΓT : reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀ *ᵥ bT = 0 := by
    rw [reflectionCoeffMatrix_eq_zero_of_matched hZ₀, Matrix.zero_mulVec]
  have hΓR : reflectionCoeffMatrix (fun _ : Fin K ↦ Z₀) Z₀ = 0 :=
    reflectionCoeffMatrix_eq_zero_of_matched hZ₀
  rw [txBoundaryRelation_iff, hΓT, add_zero] at hTx
  rw [rxBoundaryRelation_iff, hΓR, Matrix.zero_mulVec] at hRx
  exact ⟨hTx, hRx⟩

/-- Under matched terminations, the receiver and transmitter port voltages satisfy
`v_R = S₂₁ b_{s,T}` and `v_T = (I + S₁₁) b_{s,T}` (equations `(32)`–`(34)`). -/
theorem matched_port_voltages (S : Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ)
    {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0)
    {vsT aT bT : Fin M → ℂ} {aR bR : Fin K → ℂ}
    (hS : S *ᵥ Sum.elim aT aR = Sum.elim bT bR)
    (hTx : TxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT aT bT)
    (hRx : RxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin K ↦ Z₀) Z₀) aR bR) :
    let bsT := sourceWaveVector (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT
    portVoltage aR bR = S.toBlocks₂₁ *ᵥ bsT ∧
      portVoltage aT bT = (1 + S.toBlocks₁₁) *ᵥ bsT := by
  dsimp only
  obtain ⟨haT, haR⟩ := matched_boundary_waves hZ₀ hTx hRx
  obtain ⟨hS₁, hS₂⟩ := elim_scattering_eq hS
  rw [haT, haR, Matrix.mulVec_zero, add_zero] at hS₁ hS₂
  have hvR : portVoltage aR bR = S.toBlocks₂₁ *ᵥ
      sourceWaveVector (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT := by
    ext i
    simp [portVoltage_apply, haR, hS₂]
  have hvT : portVoltage aT bT = (1 + S.toBlocks₁₁) *ᵥ
      sourceWaveVector (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT := by
    ext i
    simp [portVoltage_apply, haT, hS₁, Matrix.add_mulVec, Matrix.one_mulVec]
  exact ⟨hvR, hvT⟩

/-- Derivation of the general SIM-aided channel transfer relation
`v_R = H v_T` with `H = S₂₁ (I + S₁₁)⁻¹` from the matched-termination wave equations
`(32)`–`(34)` (equation `(35)`). -/
theorem terminal_voltage_relation_matched (S : Matrix (Fin M ⊕ Fin K) (Fin M ⊕ Fin K) ℂ)
    {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0) (hInv : IsUnit (1 + S.toBlocks₁₁))
    {vsT aT bT : Fin M → ℂ} {aR bR : Fin K → ℂ}
    (hS : S *ᵥ Sum.elim aT aR = Sum.elim bT bR)
    (hTx : TxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin M ↦ Z₀) Z₀) vsT aT bT)
    (hRx : RxBoundaryRelation (reflectionCoeffMatrix (fun _ : Fin K ↦ Z₀) Z₀) aR bR) :
    portVoltage aR bR = generalChannelMatrix S *ᵥ portVoltage aT bT := by
  obtain ⟨hvR, hvT⟩ := matched_port_voltages S hZ₀ hS hTx hRx
  rw [generalChannelMatrix_def, hvR, hvT, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]

end GeneralChannelModel

section SimplifiedChannelModel

variable {M K N L : ℕ}

/-- Unilateral propagation and absence of antenna/RIS mutual coupling assumptions (Section IV):
`H^{(1)}_{11} = 0`, `H^{(1)}_{12} = 0`, `H^{(1)}_{22} = 0`,
`H^{(\ell)}_{11} = 0`, `H^{(\ell)}_{12} = 0`, `H^{(\ell)}_{22} = 0` for `ℓ = 2, ..., L`, and
`H^R_{11} = 0`. -/
structure SimSystem.IsUnilateralDecoupled (sys : SimSystem M K N L) : Prop where
  /-- Vanishing mutual coupling at the transmitter (`H^{(1)}_{11} = 0`). -/
  first_toBlocks₁₁ : sys.firstChannel.toBlocks₁₁ = 0
  /-- Unilateral approximation between transmitter and first SIM layer (`H^{(1)}_{12} = 0`). -/
  first_toBlocks₁₂ : sys.firstChannel.toBlocks₁₂ = 0
  /-- Vanishing mutual coupling at the first SIM layer (`H^{(1)}_{22} = 0`). -/
  first_toBlocks₂₂ : sys.firstChannel.toBlocks₂₂ = 0
  /-- Vanishing mutual coupling at layer `\ell - 1` (`H^{(\ell)}_{11} = 0`). -/
  inter_toBlocks₁₁ : ∀ k : Fin (L - 1), (sys.interChannel k).toBlocks₁₁ = 0
  /-- Unilateral approximation between consecutive SIM layers (`H^{(\ell)}_{12} = 0`). -/
  inter_toBlocks₁₂ : ∀ k : Fin (L - 1), (sys.interChannel k).toBlocks₁₂ = 0
  /-- Vanishing mutual coupling at layer `\ell` (`H^{(\ell)}_{22} = 0`). -/
  inter_toBlocks₂₂ : ∀ k : Fin (L - 1), (sys.interChannel k).toBlocks₂₂ = 0
  /-- Vanishing mutual coupling at the `L`th SIM layer in `H^R` (`H^R_{11} = 0`). -/
  rx_toBlocks₁₁ : sys.rxChannel.toBlocks₁₁ = 0

/-- Simplification of the first SIM block scattering matrix `S^{(1)}` under unilateral and
decoupled propagation (equation `(36)` for `\ell = 1`). -/
theorem SimSystem.blockScattering_zero_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (h0 : 0 < L) :
    sys.blockScattering 0 h0 =
      Matrix.fromBlocks 0 0
        ((sys.risScattering ⟨0, h0⟩).toBlocks₂₁ * sys.firstChannel.toBlocks₂₁)
        (sys.risScattering ⟨0, h0⟩).toBlocks₂₂ := by
  rw [blockScattering_zero]
  exact Matrix.redhefferStar_of_unilateral (sys.risScattering ⟨0, h0⟩)
    hSim.first_toBlocks₁₁ hSim.first_toBlocks₁₂ hSim.first_toBlocks₂₂

/-- Simplification of the `(k + 2)`-th SIM block scattering matrix `S^{(\ell)}` under unilateral
and decoupled propagation (equation `(36)` for `\ell = 2, ..., L`). -/
theorem SimSystem.blockScattering_succ_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (k : ℕ) (hk : k + 1 < L) :
    let H := sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let Θ := sys.risScattering ⟨k + 1, hk⟩
    sys.blockScattering (k + 1) hk =
      Matrix.fromBlocks 0 0 (Θ.toBlocks₂₁ * H.toBlocks₂₁) Θ.toBlocks₂₂ := by
  rw [blockScattering_succ]
  exact Matrix.redhefferStar_of_unilateral _
    (hSim.inter_toBlocks₁₁ _) (hSim.inter_toBlocks₁₂ _) (hSim.inter_toBlocks₂₂ _)

/-- Recursive simplification of the cumulative scattering matrix `\bar{S}^{(\ell)}` under
unilateral and decoupled propagation (equation `(37)`). -/
theorem SimSystem.cumulScattering_succ_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (k : ℕ) (hk : k + 1 < L) :
    let Sbar := sys.cumulScattering k (Nat.lt_of_succ_lt hk)
    let Snext := sys.blockScattering (k + 1) hk
    sys.cumulScattering (k + 1) hk =
      Matrix.fromBlocks Sbar.toBlocks₁₁ 0 (Snext.toBlocks₂₁ * Sbar.toBlocks₂₁)
        Snext.toBlocks₂₂ := by
  dsimp only
  rw [cumulScattering_succ, blockScattering_succ_of_isUnilateralDecoupled sys hSim k hk,
    Matrix.redhefferStar_def]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, sub_zero,
    inv_one, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- Prefix cascade product
`\bar{\Theta}^{(k+1)}\bar{H}^{(k+1)}\cdots\bar{\Theta}^{(1)}\bar{H}^{(1)}` for `k < L`
(Section IV). -/
@[expose] noncomputable def SimSystem.simCascadePrefix (sys : SimSystem M K N L) :
    (k : ℕ) → k < L → Matrix (Fin N) (Fin M) ℂ
  | 0, h0 => (sys.risScattering ⟨0, h0⟩).toBlocks₂₁ * sys.firstChannel.toBlocks₂₁
  | k + 1, hk =>
    ((sys.risScattering ⟨k + 1, hk⟩).toBlocks₂₁ *
        (sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩).toBlocks₂₁) *
      sys.simCascadePrefix k (Nat.lt_of_succ_lt hk)

@[simp]
theorem SimSystem.simCascadePrefix_zero (sys : SimSystem M K N L) (h0 : 0 < L) :
    sys.simCascadePrefix 0 h0 =
      (sys.risScattering ⟨0, h0⟩).toBlocks₂₁ * sys.firstChannel.toBlocks₂₁ :=
  rfl

@[simp]
theorem SimSystem.simCascadePrefix_succ (sys : SimSystem M K N L) (k : ℕ) (hk : k + 1 < L) :
    sys.simCascadePrefix (k + 1) hk =
      ((sys.risScattering ⟨k + 1, hk⟩).toBlocks₂₁ *
          (sys.interChannel ⟨k, Nat.lt_sub_of_add_lt hk⟩).toBlocks₂₁) *
        sys.simCascadePrefix k (Nat.lt_of_succ_lt hk) :=
  rfl

/-- Closed-form cascade product
`\bar{\Theta}^{(L)}\bar{H}^{(L)}\cdots\bar{\Theta}^{(1)}\bar{H}^{(1)}` across all `L` SIM
blocks (equations `(38)` and `(40)`). -/
@[expose] noncomputable def SimSystem.simCascadeProduct (sys : SimSystem M K N L) (hL : 0 < L) :
    Matrix (Fin N) (Fin M) ℂ :=
  sys.simCascadePrefix (L - 1) (Nat.sub_lt hL zero_lt_one)

/-- Definitional unfolding lemma for `SimSystem.simCascadeProduct`. -/
theorem SimSystem.simCascadeProduct_def (sys : SimSystem M K N L) (hL : 0 < L) :
    sys.simCascadeProduct hL = sys.simCascadePrefix (L - 1) (Nat.sub_lt hL zero_lt_one) :=
  rfl

private lemma SimSystem.cumulScattering_prefix_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) :
    ∀ (k : ℕ) (hk : k < L),
      sys.cumulScattering k hk =
        Matrix.fromBlocks 0 0 (sys.simCascadePrefix k hk) (sys.risScattering ⟨k, hk⟩).toBlocks₂₂
  | 0, h0 => by
    rw [cumulScattering_zero, blockScattering_zero_of_isUnilateralDecoupled sys hSim h0,
      simCascadePrefix_zero]
  | k + 1, hk => by
    have hk' := Nat.lt_of_succ_lt hk
    have ih := sys.cumulScattering_prefix_of_isUnilateralDecoupled hSim k hk'
    rw [cumulScattering_succ_of_isUnilateralDecoupled sys hSim k hk, ih,
      blockScattering_succ_of_isUnilateralDecoupled sys hSim k hk, simCascadePrefix_succ]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂]

/-- Closed-form `L`-block scattering matrix `\bar{S}^{(L)}` under unilateral and decoupled
propagation (equation `(38)`). -/
theorem SimSystem.cumulScattering_last_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (hL : 0 < L) :
    let hLast := Nat.sub_lt hL zero_lt_one
    sys.cumulScattering (L - 1) hLast =
      Matrix.fromBlocks 0 0 (sys.simCascadeProduct hL)
        (sys.risScattering ⟨L - 1, hLast⟩).toBlocks₂₂ :=
  sys.cumulScattering_prefix_of_isUnilateralDecoupled hSim (L - 1) (Nat.sub_lt hL zero_lt_one)

/-- End-to-end simplified scattering matrix `S` under unilateral and decoupled propagation
(equation `(39)`). -/
theorem SimSystem.totalScattering_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (hL : 0 < L) :
    let hLast := Nat.sub_lt hL zero_lt_one
    sys.totalScattering hL =
      Matrix.fromBlocks 0 0
        (sys.rxChannel.toBlocks₂₁ * sys.simCascadeProduct hL)
        (sys.rxChannel.toBlocks₂₂ +
          sys.rxChannel.toBlocks₂₁ * (sys.risScattering ⟨L - 1, hLast⟩).toBlocks₂₂ *
            sys.rxChannel.toBlocks₁₂) := by
  dsimp only
  rw [totalScattering_def, cumulScattering_last_of_isUnilateralDecoupled sys hSim hL,
    Matrix.redhefferStar_def, hSim.rx_toBlocks₁₁]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, sub_zero,
    inv_one, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- Simplified SIM-aided channel model (equation `(40)`): under unilateral and
mutual-coupling-free propagation, the general channel matrix reduces to
`H = \bar{H}^R \bar{\Theta}^{(L)} \bar{H}^{(L)} \cdots \bar{\Theta}^{(1)} \bar{H}^{(1)}`. -/
theorem generalChannelMatrix_of_isUnilateralDecoupled (sys : SimSystem M K N L)
    (hSim : sys.IsUnilateralDecoupled) (hL : 0 < L) :
    generalChannelMatrix (sys.totalScattering hL) =
      sys.rxChannel.toBlocks₂₁ * sys.simCascadeProduct hL := by
  rw [generalChannelMatrix_def, sys.totalScattering_of_isUnilateralDecoupled hSim hL]
  simp

/-- Explicit 2-layer, 2-element unilateral and decoupled SISO SIM instance witnessing joint
satisfiability of `SimSystem.IsUnilateralDecoupled` with transmissive D-RIS layers. -/
@[expose] noncomputable def sampleUnilateralSim : SimSystem 1 1 2 2 where
  firstChannel := Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) 0
  interChannel _ := Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0
  risScattering ℓ := diagonalRisScattering (fun i ↦ (ℓ.val + i.val : ℝ))
  rxChannel := Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) 0

/-- `sampleUnilateralSim` satisfies the unilateral and decoupled propagation assumptions of
Section IV. -/
theorem sampleUnilateralSim_isUnilateralDecoupled :
    sampleUnilateralSim.IsUnilateralDecoupled where
  first_toBlocks₁₁ := rfl
  first_toBlocks₁₂ := rfl
  first_toBlocks₂₂ := rfl
  inter_toBlocks₁₁ _ := rfl
  inter_toBlocks₁₂ _ := rfl
  inter_toBlocks₂₂ _ := rfl
  rx_toBlocks₁₁ := rfl

/-- Instantiation of the simplified SIM-aided channel formula `(40)` on `sampleUnilateralSim`. -/
theorem generalChannelMatrix_sampleUnilateralSim :
    generalChannelMatrix (sampleUnilateralSim.totalScattering (by decide)) =
      sampleUnilateralSim.rxChannel.toBlocks₂₁ *
        sampleUnilateralSim.simCascadeProduct (by decide) :=
  generalChannelMatrix_of_isUnilateralDecoupled sampleUnilateralSim
    sampleUnilateralSim_isUnilateralDecoupled (by decide)

end SimplifiedChannelModel

end Papers.arxiv_2402_12602
