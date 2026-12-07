module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# System, Channel, and SINR Definitions for STAR-RIS-Assisted Radar Coexistence

Core definitions and algebraic properties for the STAR-RIS-assisted communication radar coexistence
system of Papazafeiropoulos, Kourtessis, and Chatzinotas (`arXiv:2404.16394v1`).

## Main declarations

- `RisRegion`, `regionUsers`, `modeSelect`, `passiveBeamforming`, `IsUnitModulusPhase`,
  `IsStarRisPhase`, `IsEnergySplittingAmplitude`, `IsModeSwitchingAmplitude`: STAR-RIS protocols.
- `radarPulse`, `ulaSteeringVec`, `hoydisSteeringMatrix`, `hoydisCorrMatrix`, `sincRisCorrMatrix`:
  radar probing pulse train and spatial correlation matrices.
- `corrRayleighMatrix`, `corrRayleighVec`, `effChannelBS`, `effChannelRS`, `risQuadTrace`,
  `re_trace_mul_nonneg_of_posSemidef`, `covBSk`, `covRSk`, `normFactor`, `budgetNormFactor`:
  correlated Rayleigh channels, effective links, covariances, and MRT normalization.
- `vecNormSq`, `radarTargetMatrix`, `radarEcho`, `radarBSInterference`, `radarReceivedSignal`,
  `ueReceivedSignal`, `stochRadarSINR`, `stochCommSINR`, `radarInterfScale`, `radarInterfMatrix`,
  `radarInterfScaleCascaded`, `closedFormRadarSINR`, `sigPower`, `radarInterfTerm`,
  `interfPowerGauss`, `interfPowerLiteral`, `interfPowerCascaded`, `commSINRGauss`,
  `commSINRLiteral`, `commSINRCascaded`, `commSINRNoRadarGauss`, `commSINRNoRadarLiteral`, `sumSE`.

## Source correspondence

- Section II and II.C: ES/MS protocols, probing pulse, correlated Rayleigh channels
  (eqs. (3)–(5)), and spatial correlation models.
- Section III: eqs. (8)–(11), (14), (16), Theorem 1 (eq. (15)), Theorem 2 (eqs. (17)–(19)), and
  sum SE (eq. (20)).
- Section IV.B: radar-free communication SINR (eq. (38)).
-/

public section

namespace Papers.arxiv_2404_16394

open scoped Matrix ComplexOrder MatrixOrder BigOperators

/-! ### Section II.A: STAR-RIS Regions, Protocols, and Passive Beamforming -/

/-- Operating region of a UE relative to the STAR-RIS: transmission (`t`) or reflection (`r`). -/
structure RisRegion where
  /-- `true` for the transmission region (`t`), `false` for the reflection region (`r`). -/
  isTrans : Bool
  deriving DecidableEq, Repr

/-- Transmission region (`t`) of the STAR-RIS. -/
@[expose] def RisRegion.trans : RisRegion := ⟨true⟩

/-- Reflection region (`r`) of the STAR-RIS. -/
@[expose] def RisRegion.refl : RisRegion := ⟨false⟩

@[simp] theorem RisRegion.trans_eq_refl_iff : (RisRegion.trans = RisRegion.refl) ↔ False := by
  simp [RisRegion.trans, RisRegion.refl]

@[simp] theorem RisRegion.refl_eq_trans_iff : (RisRegion.refl = RisRegion.trans) ↔ False := by
  simp [RisRegion.trans, RisRegion.refl]

/-- Every `RisRegion` is either `.trans` or `.refl`. -/
theorem risRegion_eq_trans_or_refl (u : RisRegion) : u = .trans ∨ u = .refl := by
  cases u with
  | mk b => cases b <;> simp [RisRegion.trans, RisRegion.refl]

/-- Explicit `Fintype` instance for `RisRegion` enumerating `.trans` and `.refl`. -/
instance instFintypeRisRegion : Fintype RisRegion where
  elems := {.trans, .refl}
  complete x := by
    rcases risRegion_eq_trans_or_refl x with rfl | rfl <;> simp

/-- Subset of user indices `{0, ..., K - 1}` in region `u` under `w : Fin K → RisRegion`. -/
def regionUsers {K : ℕ} (w : Fin K → RisRegion) (u : RisRegion) : Finset (Fin K) :=
  Finset.univ.filter (fun k ↦ w k = u)
theorem regionUsers_def {K : ℕ} (w : Fin K → RisRegion) (u : RisRegion) :
    regionUsers w u = Finset.univ.filter (fun k ↦ w k = u) := by rfl
@[simp] theorem mem_regionUsers {K : ℕ} {w : Fin K → RisRegion} {u : RisRegion} {k : Fin K} :
    k ∈ regionUsers w u ↔ w k = u := by simp [regionUsers]

/-- The transmission and reflection user subsets partition all `K` users. -/
theorem card_regionUsers_trans_add_refl {K : ℕ} (w : Fin K → RisRegion) :
    (regionUsers w .trans).card + (regionUsers w .refl).card = K := by
  have hcompl : Finset.univ.filter (fun k : Fin K ↦ ¬w k = .trans) = regionUsers w .refl := by
    ext k
    rcases risRegion_eq_trans_or_refl (w k) with h | h <;> simp [h]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    (fun k ↦ w k = .trans)
  rwa [hcompl, Finset.card_fin] at hpart

/-- Region-dependent selector returning `xt` for `.trans` and `xr` for `.refl`. -/
def modeSelect {α : Type*} (xt xr : α) (u : RisRegion) : α :=
  if u.isTrans then xt else xr
@[simp] theorem modeSelect_trans {α : Type*} (xt xr : α) : modeSelect xt xr .trans = xt := by rfl
@[simp] theorem modeSelect_refl {α : Type*} (xt xr : α) : modeSelect xt xr .refl = xr := by rfl

noncomputable section

/-- Diagonal STAR-RIS passive beamforming matrix `\mathrm{diag}(\beta_n \theta_n)`. -/
def passiveBeamforming {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (β n : ℂ) * θ n)
theorem passiveBeamforming_def {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    passiveBeamforming β θ = Matrix.diagonal (fun n ↦ (β n : ℂ) * θ n) := by rfl

@[simp] theorem passiveBeamforming_apply_same {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) (n : Fin N) :
    passiveBeamforming β θ n n = (β n : ℂ) * θ n := by simp [passiveBeamforming]

@[simp] theorem passiveBeamforming_apply_ne {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) {i j : Fin N}
    (hij : i ≠ j) : passiveBeamforming β θ i j = 0 := by simp [passiveBeamforming, hij]

@[simp] theorem passiveBeamforming_conjTranspose {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    (passiveBeamforming β θ)ᴴ = passiveBeamforming β (fun n ↦ star (θ n)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [passiveBeamforming, mul_comm]
  · simp [passiveBeamforming, hij, Ne.symm hij]

/-- Simultaneous negation of amplitudes and phases leaves `passiveBeamforming` invariant. -/
theorem passiveBeamforming_neg_neg {N : ℕ} (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    passiveBeamforming (-β) (-θ) = passiveBeamforming β θ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [passiveBeamforming]
  · simp [passiveBeamforming, hij]

/-- Unit-modulus constraint `|\theta_n| = 1` for each of the `N` RIS phase shifts. -/
def IsUnitModulusPhase {N : ℕ} (θ : Fin N → ℂ) : Prop := ∀ n, ‖θ n‖ = 1
@[simp] theorem isUnitModulusPhase_iff {N : ℕ} {θ : Fin N → ℂ} :
    IsUnitModulusPhase θ ↔ ∀ n, ‖θ n‖ = 1 := by rfl

/-- Feasible STAR-RIS phase-shift set `\Theta`: unit-modulus transmission and reflection phases. -/
def IsStarRisPhase {N : ℕ} (θt θr : Fin N → ℂ) : Prop :=
  IsUnitModulusPhase θt ∧ IsUnitModulusPhase θr
@[simp] theorem isStarRisPhase_iff {N : ℕ} {θt θr : Fin N → ℂ} :
    IsStarRisPhase θt θr ↔ IsUnitModulusPhase θt ∧ IsUnitModulusPhase θr := by rfl

/-- Energy splitting (ES) amplitude constraint: `\beta_n^t, \beta_n^r \ge 0` and unit energy sum. -/
def IsEnergySplittingAmplitude {N : ℕ} (βt βr : Fin N → ℝ) : Prop :=
  (∀ n, 0 ≤ βt n) ∧ (∀ n, 0 ≤ βr n) ∧ ∀ n, βt n ^ 2 + βr n ^ 2 = 1
@[simp] theorem isEnergySplittingAmplitude_iff {N : ℕ} {βt βr : Fin N → ℝ} :
    IsEnergySplittingAmplitude βt βr ↔
      (∀ n, 0 ≤ βt n) ∧ (∀ n, 0 ≤ βr n) ∧ ∀ n, βt n ^ 2 + βr n ^ 2 = 1 := by rfl

/-- Under energy splitting, every transmission amplitude satisfies `\beta_n^t \le 1`. -/
theorem IsEnergySplittingAmplitude.le_one_left {N : ℕ} {βt βr : Fin N → ℝ}
    (h : IsEnergySplittingAmplitude βt βr) (n : Fin N) : βt n ≤ 1 := by
  nlinarith [h.1 n, h.2.2 n, sq_nonneg (βr n)]

/-- Under energy splitting, every reflection amplitude satisfies `\beta_n^r \le 1`. -/
theorem IsEnergySplittingAmplitude.le_one_right {N : ℕ} {βt βr : Fin N → ℝ}
    (h : IsEnergySplittingAmplitude βt βr) (n : Fin N) : βr n ≤ 1 := by
  nlinarith [h.2.1 n, h.2.2 n, sq_nonneg (βt n)]

/-- Mode switching (MS) amplitude constraint: binary amplitudes with unit energy sum. -/
def IsModeSwitchingAmplitude {N : ℕ} (βt βr : Fin N → ℝ) : Prop :=
  (∀ n, βt n = 0 ∨ βt n = 1) ∧ (∀ n, βr n = 0 ∨ βr n = 1) ∧ ∀ n, βt n ^ 2 + βr n ^ 2 = 1
@[simp] theorem isModeSwitchingAmplitude_iff {N : ℕ} {βt βr : Fin N → ℝ} :
    IsModeSwitchingAmplitude βt βr ↔
      (∀ n, βt n = 0 ∨ βt n = 1) ∧ (∀ n, βr n = 0 ∨ βr n = 1) ∧ ∀ n, βt n ^ 2 + βr n ^ 2 = 1 := by
  rfl

/-- Every mode-switching amplitude pair belongs to the energy-splitting amplitude set. -/
theorem IsModeSwitchingAmplitude.isEnergySplittingAmplitude {N : ℕ} {βt βr : Fin N → ℝ}
    (h : IsModeSwitchingAmplitude βt βr) : IsEnergySplittingAmplitude βt βr := by
  rcases h with ⟨ht, hr, hsum⟩
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, hsum⟩
  · rcases ht n with h0 | h1 <;> linarith
  · rcases hr n with h0 | h1 <;> linarith

/-! ### Sections II.B, II.C, and III: Radar Probing Pulse and Array Correlation Geometries -/

/-- Radar probing pulse `\bar{\mathbf{x}}[l]` at time index `l` over `Z` directions and PRI `L`. -/
def radarPulse {Z Q : ℕ} (L : ℕ) (uBar : Fin Z → Fin Q → ℂ) (sBar : Fin Z → ℂ) (l : ℕ) :
    Fin Q → ℂ :=
  if h : 1 ≤ L ∧ 1 ≤ l ∧ (l - 1) % L = 0 ∧ (l - 1) / L < Z then
    sBar ⟨(l - 1) / L, h.2.2.2⟩ • uBar ⟨(l - 1) / L, h.2.2.2⟩
  else 0
theorem radarPulse_def {Z Q : ℕ} (L : ℕ) (uBar : Fin Z → Fin Q → ℂ) (sBar : Fin Z → ℂ) (l : ℕ) :
    radarPulse L uBar sBar l =
      if h : 1 ≤ L ∧ 1 ≤ l ∧ (l - 1) % L = 0 ∧ (l - 1) / L < Z then
        sBar ⟨(l - 1) / L, h.2.2.2⟩ • uBar ⟨(l - 1) / L, h.2.2.2⟩
      else 0 := by rfl

/-- At transmission index `z * L + 1` (`L > 0`), the radar pulse equals `sBar z • uBar z`. -/
theorem radarPulse_at_pri {Z Q L : ℕ} (hL : 0 < L) (uBar : Fin Z → Fin Q → ℂ)
    (sBar : Fin Z → ℂ) (z : Fin Z) : radarPulse L uBar sBar (z.1 * L + 1) = sBar z • uBar z := by
  have hcond : 1 ≤ L ∧ 1 ≤ z.1 * L + 1 ∧
      (z.1 * L + 1 - 1) % L = 0 ∧ (z.1 * L + 1 - 1) / L < Z :=
    ⟨Nat.succ_le_of_lt hL, Nat.le_add_left 1 _,
      by simp [Nat.mul_mod_left], by simp [Nat.mul_div_cancel _ hL, z.2]⟩
  have hz : (⟨(z.1 * L + 1 - 1) / L, hcond.2.2.2⟩ : Fin Z) = z := by
    ext
    simp [Nat.mul_div_cancel _ hL]
  rw [radarPulse]
  split_ifs
  exact congr_arg₂ (· • ·) (congr_arg sBar hz) (congr_arg uBar hz)

/-- Away from all transmission indices `z * L + 1`, the radar probing pulse vanishes. -/
theorem radarPulse_eq_zero_of_forall_ne {Z Q L l : ℕ} (uBar : Fin Z → Fin Q → ℂ)
    (sBar : Fin Z → ℂ) (hl : ∀ z : Fin Z, l ≠ z.1 * L + 1) : radarPulse L uBar sBar l = 0 := by
  rw [radarPulse]
  split_ifs with h
  · exfalso
    rcases h with ⟨_, hl1, hmod, hlt⟩
    have hdiv : (l - 1) / L * L = l - 1 := by
      have hdm := Nat.div_add_mod (l - 1) L
      rwa [hmod, add_zero, mul_comm] at hdm
    exact hl ⟨(l - 1) / L, hlt⟩ (by dsimp; omega)
  · rfl

/-- ULA steering vector `\mathbf{a}(\bar{\theta})` with `Q` elements, spacing, and angle. -/
def ulaSteeringVec (Q : ℕ) (spacing wavelength θ : ℝ) : Fin Q → ℂ :=
  fun q : Fin Q ↦ Complex.exp
    (Complex.I * ((2 * Real.pi * spacing / wavelength * (q : ℝ) * Real.sin θ : ℝ) : ℂ))
theorem ulaSteeringVec_def (Q : ℕ) (spacing wavelength θ : ℝ) :
    ulaSteeringVec Q spacing wavelength θ = fun q : Fin Q ↦ Complex.exp
      (Complex.I * ((2 * Real.pi * spacing / wavelength * (q : ℝ) * Real.sin θ : ℝ) : ℂ)) := by rfl
@[simp] theorem norm_ulaSteeringVec_apply (Q : ℕ) (spacing wavelength θ : ℝ) (q : Fin Q) :
    ‖ulaSteeringVec Q spacing wavelength θ q‖ = 1 := by simp [ulaSteeringVec, Complex.norm_exp]

/-- The squared Euclidean norm of a `Q`-element ULA steering vector equals `Q`. -/
theorem sum_norm_sq_ulaSteeringVec (Q : ℕ) (spacing wavelength θ : ℝ) :
    ∑ q : Fin Q, ‖ulaSteeringVec Q spacing wavelength θ q‖ ^ 2 = (Q : ℝ) := by simp

/-- One-ring steering matrix `\mathbf{A} \in \mathbb{C}^{M \times P}` for spacing `\omega`. -/
def hoydisSteeringMatrix (M P : ℕ) (ω : ℝ) (φ : Fin P → ℝ) : Matrix (Fin M) (Fin P) ℂ :=
  Matrix.of fun (m : Fin M) (p : Fin P) ↦ ((1 / Real.sqrt P : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * ω * (m : ℝ) * Real.sin (φ p) : ℝ) : ℂ))
theorem hoydisSteeringMatrix_def (M P : ℕ) (ω : ℝ) (φ : Fin P → ℝ) :
    hoydisSteeringMatrix M P ω φ = Matrix.of fun (m : Fin M) (p : Fin P) ↦
      ((1 / Real.sqrt P : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * ω * (m : ℝ) * Real.sin (φ p) : ℝ) : ℂ)) := by rfl

/-- Spatial correlation matrix `\mathbf{A}\mathbf{A}^{\mathsf{H}}` under the one-ring model. -/
def hoydisCorrMatrix (M P : ℕ) (ω : ℝ) (φ : Fin P → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  hoydisSteeringMatrix M P ω φ * (hoydisSteeringMatrix M P ω φ)ᴴ
theorem hoydisCorrMatrix_def (M P : ℕ) (ω : ℝ) (φ : Fin P → ℝ) :
    hoydisCorrMatrix M P ω φ =
      hoydisSteeringMatrix M P ω φ * (hoydisSteeringMatrix M P ω φ)ᴴ := by rfl

/-- The one-ring spatial correlation matrix `\mathbf{A}\mathbf{A}^{\mathsf{H}}` is PSD. -/
theorem posSemidef_hoydisCorrMatrix (M P : ℕ) (ω : ℝ) (φ : Fin P → ℝ) :
    (hoydisCorrMatrix M P ω φ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (hoydisSteeringMatrix M P ω φ)

/-- Isotropic `sinc` spatial correlation matrix `\mathbf{R}_{\mathrm{RIS}}` (eq. (7) /
Björnson & Sanguinetti 2020) for positions `pos` and wavelength `\lambda`, using the normalized
sinc function `\mathrm{sinc}(x) = \sin(\pi x)/(\pi x) = \mathrm{Real.sinc}(\pi x)`. -/
def sincRisCorrMatrix {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 3)) (wavelength : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun l m ↦ (Real.sinc (Real.pi * (2 * ‖pos l - pos m‖ / wavelength)) : ℂ)
theorem sincRisCorrMatrix_def {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 3)) (wavelength : ℝ) :
    sincRisCorrMatrix pos wavelength =
      Matrix.of fun l m ↦ (Real.sinc (Real.pi * (2 * ‖pos l - pos m‖ / wavelength)) : ℂ) := by rfl

/-- The isotropic `sinc` spatial correlation matrix is Hermitian. -/
theorem isHermitian_sincRisCorrMatrix {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ) : (sincRisCorrMatrix pos wavelength).IsHermitian := by
  ext l m
  simp [sincRisCorrMatrix, norm_sub_rev]

@[simp] theorem sincRisCorrMatrix_diag {N : ℕ} (pos : Fin N → EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ) (n : Fin N) : sincRisCorrMatrix pos wavelength n n = 1 := by
  simp [sincRisCorrMatrix]

/-! ### Sections II.C and III: Correlated Rayleigh Channels and Statistical Covariances -/

/-- Correlated Rayleigh channel matrix `\sqrt{\tilde{\beta}}\mathbf{R}_{\mathrm{left}}^{1/2}
\mathbf{Z}\mathbf{R}_{\mathrm{right}}^{1/2}` (eqs. (3)–(4)). -/
def corrRayleighMatrix {m n : ℕ} (βTilde : ℝ) (Rleft : Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin m) (Fin n) ℂ) (Rright : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  (Real.sqrt βTilde : ℂ) • (CFC.sqrt Rleft * Z * CFC.sqrt Rright)
theorem corrRayleighMatrix_def {m n : ℕ} (βTilde : ℝ) (Rleft : Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin m) (Fin n) ℂ) (Rright : Matrix (Fin n) (Fin n) ℂ) :
    corrRayleighMatrix βTilde Rleft Z Rright =
      (Real.sqrt βTilde : ℂ) • (CFC.sqrt Rleft * Z * CFC.sqrt Rright) := by rfl

/-- Correlated Rayleigh channel vector `\sqrt{\tilde{\beta}}\mathbf{R}^{1/2}\mathbf{z}`. -/
def corrRayleighVec {m : ℕ} (βTilde : ℝ) (R : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    Fin m → ℂ := (Real.sqrt βTilde : ℂ) • (CFC.sqrt R *ᵥ z)
theorem corrRayleighVec_def {m : ℕ} (βTilde : ℝ) (R : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    corrRayleighVec βTilde R z = (Real.sqrt βTilde : ℂ) • (CFC.sqrt R *ᵥ z) := by rfl

/-- Effective BS-to-UE `k` channel `\mathbf{h}_{Bk} + \mathbf{H}_{BS}\mathbf{\Phi}\mathbf{h}`. -/
def effChannelBS {M N : ℕ} (hBk : Fin M → ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hSk : Fin N → ℂ) : Fin M → ℂ := hBk + (HBS * Φ) *ᵥ hSk
theorem effChannelBS_def {M N : ℕ} (hBk : Fin M → ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hSk : Fin N → ℂ) :
    effChannelBS hBk HBS Φ hSk = hBk + (HBS * Φ) *ᵥ hSk := by rfl

/-- Effective radar-to-UE `k` channel `\mathbf{h}_{Rk} + \mathbf{H}_{SR}^{\mathsf{H}}\mathbf{\Phi}
\mathbf{h}_{Sk}`. -/
def effChannelRS {N Q : ℕ} (hRk : Fin Q → ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hSk : Fin N → ℂ) : Fin Q → ℂ := hRk + (HSRᴴ * Φ) *ᵥ hSk
theorem effChannelRS_def {N Q : ℕ} (hRk : Fin Q → ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (hSk : Fin N → ℂ) :
    effChannelRS hRk HSR Φ hSk = hRk + (HSRᴴ * Φ) *ᵥ hSk := by rfl

/-- `\mathrm{Re}(\mathrm{tr}(A B)) \ge 0` for positive-semidefinite matrices `A` and `B`. -/
theorem re_trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  have hS : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hpsd : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hS.eq] using hA.mul_mul_conjTranspose_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

/-- Quadratic trace coupling `\mathrm{Re}(\mathrm{tr}(\mathbf{R}_{\mathrm{RIS}}\mathbf{\Phi}
\mathbf{R}_{\mathrm{RIS}}\mathbf{\Phi}^{\mathsf{H}}))`. -/
def risQuadTrace {N : ℕ} (Rris Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((Rris * Φ * Rris * Φᴴ).trace).re
theorem risQuadTrace_def {N : ℕ} (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    risQuadTrace Rris Φ = ((Rris * Φ * Rris * Φᴴ).trace).re := by rfl

/-- Cyclic symmetry of the STAR-RIS quadratic trace coupling. -/
theorem risQuadTrace_comm {N : ℕ} (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    ((Φᴴ * Rris * Φ * Rris).trace).re = risQuadTrace Rris Φ := by
  unfold risQuadTrace
  congr 1
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Φᴴ (Rris * Φ * Rris)

/-- Simultaneous sign flip of `(\beta, \theta)` preserves `risQuadTrace`. -/
theorem risQuadTrace_neg_neg {N : ℕ} (Rris : Matrix (Fin N) (Fin N) ℂ)
    (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    risQuadTrace Rris (passiveBeamforming (-β) (-θ)) =
      risQuadTrace Rris (passiveBeamforming β θ) := by rw [passiveBeamforming_neg_neg]

/-- For `\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N` and unit-modulus `\theta`, `risQuadTrace` equals
`\sum_n \beta_n^2`. -/
theorem risQuadTrace_one {N : ℕ} (β : Fin N → ℝ) {θ : Fin N → ℂ} (hθ : IsUnitModulusPhase θ) :
    risQuadTrace (1 : Matrix (Fin N) (Fin N) ℂ) (passiveBeamforming β θ) =
      ∑ n : Fin N, β n ^ 2 := by
  rw [risQuadTrace, one_mul, mul_one, passiveBeamforming_conjTranspose]
  simp only [passiveBeamforming, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hunit : θ n * star (θ n) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ n]
    norm_num
  calc (((β n : ℂ) * θ n) * ((β n : ℂ) * star (θ n))).re
      = (((β n : ℂ) * (β n : ℂ)) * (θ n * star (θ n))).re := by ring_nf
    _ = (((β n ^ 2 : ℝ) : ℂ)).re := by rw [hunit, mul_one, ← Complex.ofReal_mul, sq]
    _ = β n ^ 2 := Complex.ofReal_re _

/-- For positive-semidefinite `\mathbf{R}_{\mathrm{RIS}}`, `risQuadTrace` is nonnegative. -/
theorem risQuadTrace_nonneg {N : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ} (hR : Rris.PosSemidef)
    (Φ : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ risQuadTrace Rris Φ := by
  simpa only [risQuadTrace, Matrix.mul_assoc] using
    re_trace_mul_nonneg_of_posSemidef hR (hR.mul_mul_conjTranspose_same Φ)

/-- For Hermitian `\mathbf{R}_{\mathrm{RIS}}`, `\mathrm{tr}(\mathbf{R}_{\mathrm{RIS}}\mathbf{\Phi}
\mathbf{R}_{\mathrm{RIS}}\mathbf{\Phi}^{\mathsf{H}})` is real. -/
theorem ofReal_risQuadTrace {N : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ} (hR : Rris.IsHermitian)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (risQuadTrace Rris Φ : ℂ) = (Rris * Φ * Rris * Φᴴ).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (Rris * Φ * Rris * Φᴴ).trace = (Rris * Φ * Rris * Φᴴ).trace
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Φ * Rris * Φᴴ) Rris

/-- Effective BS-to-UE `k` spatial covariance matrix `\mathbf{R}_{BSk}`. -/
def covBSk {M N : ℕ} (βBk βBSk : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris Φ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((βBk + βBSk * risQuadTrace Rris Φ : ℝ) : ℂ) • Rbs
theorem covBSk_def {M N : ℕ} (βBk βBSk : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    covBSk βBk βBSk Rbs Rris Φ = ((βBk + βBSk * risQuadTrace Rris Φ : ℝ) : ℂ) • Rbs := by rfl

/-- `\mathbf{R}_{BSk}` is Hermitian whenever `\mathbf{R}_{\mathrm{BS}}` is Hermitian. -/
theorem isHermitian_covBSk {M N : ℕ} (βBk βBSk : ℝ) {Rbs : Matrix (Fin M) (Fin M) ℂ}
    (hRbs : Rbs.IsHermitian) (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    (covBSk βBk βBSk Rbs Rris Φ).IsHermitian := by simp [covBSk, Matrix.IsHermitian, hRbs.eq]

/-- `\mathbf{R}_{BSk}` is PSD for nonnegative gains and PSD `\mathbf{R}_{\mathrm{BS}},
\mathbf{R}_{\mathrm{RIS}}`. -/
theorem posSemidef_covBSk {M N : ℕ} {βBk βBSk : ℝ} (hBk : 0 ≤ βBk) (hBSk : 0 ≤ βBSk)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (covBSk βBk βBSk Rbs Rris Φ).PosSemidef := by
  have hc := add_nonneg hBk (mul_nonneg hBSk (risQuadTrace_nonneg hRris Φ))
  exact hRbs.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

/-- Effective radar-to-UE `k` spatial covariance matrix `\mathbf{R}_{RSk}`. -/
def covRSk {N Q : ℕ} (βRk βRSk : ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (Rris Φ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  ((βRk + βRSk * risQuadTrace Rris Φ : ℝ) : ℂ) • Rr
theorem covRSk_def {N Q : ℕ} (βRk βRSk : ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    covRSk βRk βRSk Rr Rris Φ = ((βRk + βRSk * risQuadTrace Rris Φ : ℝ) : ℂ) • Rr := by rfl

/-- `\mathbf{R}_{RSk}` is Hermitian whenever `\mathbf{R}_{\mathrm{R}}` is Hermitian. -/
theorem isHermitian_covRSk {N Q : ℕ} (βRk βRSk : ℝ) {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    (hRr : Rr.IsHermitian) (Rris Φ : Matrix (Fin N) (Fin N) ℂ) :
    (covRSk βRk βRSk Rr Rris Φ).IsHermitian := by simp [covRSk, Matrix.IsHermitian, hRr.eq]

/-- `\mathbf{R}_{RSk}` is PSD for nonnegative gains and PSD `\mathbf{R}_{\mathrm{R}},
\mathbf{R}_{\mathrm{RIS}}`. -/
theorem posSemidef_covRSk {N Q : ℕ} {βRk βRSk : ℝ} (hRk : 0 ≤ βRk) (hRSk : 0 ≤ βRSk)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (covRSk βRk βRSk Rr Rris Φ).PosSemidef := by
  have hc := add_nonneg hRk (mul_nonneg hRSk (risQuadTrace_nonneg hRris Φ))
  exact hRr.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

/-- MRT precoding power normalization `\bar{\lambda}` (eq. (16)). -/
def normFactor {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (∑ i : Fin K, ((Rbsi i).trace).re)⁻¹
theorem normFactor_def {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    normFactor Rbsi = (∑ i : Fin K, ((Rbsi i).trace).re)⁻¹ := by rfl

/-- Equal-power precoding budget normalization `K / \sum_i \mathrm{Re}(\mathrm{tr}(R_{BSi}))`. -/
def budgetNormFactor {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (K : ℝ) / ∑ i : Fin K, ((Rbsi i).trace).re
theorem budgetNormFactor_def {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    budgetNormFactor Rbsi = (K : ℝ) / ∑ i : Fin K, ((Rbsi i).trace).re := by rfl

/-- Relation `budgetNormFactor = K * normFactor` between the two printed normalizations. -/
theorem budgetNormFactor_eq_mul_normFactor {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    budgetNormFactor Rbsi = (K : ℝ) * normFactor Rbsi := by
  simp [budgetNormFactor, normFactor, div_eq_mul_inv]

/-! ### Sections III & IV.B: Received Signals, Stochastic SINRs, Closed-Form SINRs, and Sum SE -/

/-- Squared Euclidean norm `\sum_{i=1}^n \|v_i\|^2` of a complex vector `v : Fin n → ℂ`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2
theorem vecNormSq_def {n : ℕ} (v : Fin n → ℂ) : vecNormSq v = ∑ i : Fin n, ‖v i‖ ^ 2 := by rfl

/-- The squared Euclidean norm `vecNormSq v` is nonnegative. -/
theorem vecNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem ofReal_vecNormSq {n : ℕ} (v : Fin n → ℂ) : (vecNormSq v : ℂ) = star v ⬝ᵥ v := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Rank-one symmetric target response matrix `\mathbf{a}\mathbf{a}^{\mathsf{T}}`. -/
def radarTargetMatrix {Q : ℕ} (a : Fin Q → ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun p q ↦ a p * a q
theorem radarTargetMatrix_def {Q : ℕ} (a : Fin Q → ℂ) :
    radarTargetMatrix a = Matrix.of fun p q ↦ a p * a q := by rfl

/-- Action of `radarTargetMatrix a` on `u` via the transpose bilinear pairing `a ⬝ᵥ u`. -/
theorem radarTargetMatrix_mulVec {Q : ℕ} (a u : Fin Q → ℂ) :
    radarTargetMatrix a *ᵥ u = (a ⬝ᵥ u) • a := by
  ext p
  simp only [radarTargetMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Radar target echo `\bar{\mathbf{y}}_z[l]` (eq. (8)). -/
def radarEcho {Q : ℕ} (αz : ℂ) (az xBarDelayed : Fin Q → ℂ) : Fin Q → ℂ :=
  αz • (radarTargetMatrix az *ᵥ xBarDelayed)
theorem radarEcho_def {Q : ℕ} (αz : ℂ) (az xBarDelayed : Fin Q → ℂ) :
    radarEcho αz az xBarDelayed = αz • (radarTargetMatrix az *ᵥ xBarDelayed) := by rfl

/-- BS-to-radar mutual interference `\tilde{\mathbf{y}}_z[l]` (eq. (9)). -/
def radarBSInterference {M N Q : ℕ} (HBR : Matrix (Fin M) (Fin Q) ℂ)
    (HSR : Matrix (Fin N) (Fin Q) ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (s : Fin M → ℂ) : Fin Q → ℂ :=
  (HBRᴴ + HSRᴴ * Φᴴ * HBSᴴ) *ᵥ s
theorem radarBSInterference_def {M N Q : ℕ} (HBR : Matrix (Fin M) (Fin Q) ℂ)
    (HSR : Matrix (Fin N) (Fin Q) ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (s : Fin M → ℂ) :
    radarBSInterference HBR HSR HBS Φ s = (HBRᴴ + HSRᴴ * Φᴴ * HBSᴴ) *ᵥ s := by rfl

/-- Total received signal `\mathbf{y}_z[l]` at the radar receiver (eq. (10)). -/
def radarReceivedSignal {M N Q : ℕ} (αz : ℂ) (az xBarDelayed : Fin Q → ℂ)
    (HBR : Matrix (Fin M) (Fin Q) ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (HBS : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (s : Fin M → ℂ) (n : Fin Q → ℂ) : Fin Q → ℂ :=
  radarEcho αz az xBarDelayed + radarBSInterference HBR HSR HBS Φ s + n
theorem radarReceivedSignal_def {M N Q : ℕ} (αz : ℂ) (az xBarDelayed : Fin Q → ℂ)
    (HBR : Matrix (Fin M) (Fin Q) ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (HBS : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (s : Fin M → ℂ) (n : Fin Q → ℂ) :
    radarReceivedSignal αz az xBarDelayed HBR HSR HBS Φ s n =
      radarEcho αz az xBarDelayed + radarBSInterference HBR HSR HBS Φ s + n := by rfl

/-- Received communication signal `y_k[l]` at UE `k` at discrete time index `l`. -/
def ueReceivedSignal {M N Q : ℕ} (hBk : Fin M → ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (hSk : Fin N → ℂ) (hRk : Fin Q → ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (s : Fin M → ℂ) (xBar : Fin Q → ℂ) (nc : ℂ) : ℂ :=
  star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ s + star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ xBar + nc
theorem ueReceivedSignal_def {M N Q : ℕ} (hBk : Fin M → ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ)
    (hSk : Fin N → ℂ) (hRk : Fin Q → ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (s : Fin M → ℂ) (xBar : Fin Q → ℂ) (nc : ℂ) :
    ueReceivedSignal hBk HBS hSk hRk HSR Φ s xBar nc =
      star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ s + star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ xBar + nc := by
  rfl

/-- Stochastic radar SINR `\gamma_z` under receive combiner `\mathbf{w}_z` (eq. (11)). -/
def stochRadarSINR {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) {M N Q K : ℕ}
    (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (lamBar ρ σrSq : ℝ) (HBR : Ω → Matrix (Fin M) (Fin Q) ℂ)
    (HSR : Ω → Matrix (Fin N) (Fin Q) ℂ) (HBS : Ω → Matrix (Fin M) (Fin N) ℂ)
    (Φrad : Matrix (Fin N) (Fin N) ℂ) (f : Fin K → Ω → Fin M → ℂ) : ℝ :=
  ‖star wz ⬝ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))‖ ^ 2 /
    ((lamBar * ρ / (K : ℝ)) * (∫ ω, ‖star wz ⬝ᵥ
        (((HBR ω)ᴴ + (HSR ω)ᴴ * Φradᴴ * (HBS ω)ᴴ) *ᵥ (∑ i : Fin K, f i ω))‖ ^ 2 ∂P) +
      σrSq * vecNormSq wz)
theorem stochRadarSINR_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {M N Q K : ℕ} (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (lamBar ρ σrSq : ℝ)
    (HBR : Ω → Matrix (Fin M) (Fin Q) ℂ) (HSR : Ω → Matrix (Fin N) (Fin Q) ℂ)
    (HBS : Ω → Matrix (Fin M) (Fin N) ℂ) (Φrad : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin K → Ω → Fin M → ℂ) :
    stochRadarSINR P wz uBarz az αz lamBar ρ σrSq HBR HSR HBS Φrad f =
      ‖star wz ⬝ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))‖ ^ 2 /
        ((lamBar * ρ / (K : ℝ)) * (∫ ω, ‖star wz ⬝ᵥ
            (((HBR ω)ᴴ + (HSR ω)ᴴ * Φradᴴ * (HBS ω)ᴴ) *ᵥ (∑ i : Fin K, f i ω))‖ ^ 2 ∂P) +
          σrSq * vecNormSq wz) := by rfl

/-- Stochastic downlink communication SINR `\gamma_k` at UE `k` (eq. (14)). -/
def stochCommSINR {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) {M Q K Z : ℕ}
    (k : Fin K) (hBSk : Ω → Fin M → ℂ) (f : Fin K → Ω → Fin M → ℂ) (hRSk : Ω → Fin Q → ℂ)
    (uBar : Fin Z → Fin Q → ℂ) (lamBar ρ σcSq : ℝ) (L : ℕ) : ℝ :=
  ‖∫ ω, star (hBSk ω) ⬝ᵥ f k ω ∂P‖ ^ 2 /
    ((∫ ω, ‖star (hBSk ω) ⬝ᵥ f k ω - (∫ ω', star (hBSk ω') ⬝ᵥ f k ω' ∂P)‖ ^ 2 ∂P) +
      (∑ i ∈ Finset.univ.erase k, ∫ ω, ‖star (hBSk ω) ⬝ᵥ f i ω‖ ^ 2 ∂P) +
      ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) *
        (∑ z : Fin Z, ∫ ω, ‖star (hRSk ω) ⬝ᵥ uBar z‖ ^ 2 ∂P) + σcSq * (K : ℝ) / (lamBar * ρ))
theorem stochCommSINR_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {M Q K Z : ℕ} (k : Fin K) (hBSk : Ω → Fin M → ℂ) (f : Fin K → Ω → Fin M → ℂ)
    (hRSk : Ω → Fin Q → ℂ) (uBar : Fin Z → Fin Q → ℂ) (lamBar ρ σcSq : ℝ) (L : ℕ) :
    stochCommSINR P k hBSk f hRSk uBar lamBar ρ σcSq L =
      ‖∫ ω, star (hBSk ω) ⬝ᵥ f k ω ∂P‖ ^ 2 /
        ((∫ ω, ‖star (hBSk ω) ⬝ᵥ f k ω - (∫ ω', star (hBSk ω') ⬝ᵥ f k ω' ∂P)‖ ^ 2 ∂P) +
          (∑ i ∈ Finset.univ.erase k, ∫ ω, ‖star (hBSk ω) ⬝ᵥ f i ω‖ ^ 2 ∂P) +
          ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) *
            (∑ z : Fin Z, ∫ ω, ‖star (hRSk ω) ⬝ᵥ uBar z‖ ^ 2 ∂P) +
          σcSq * (K : ℝ) / (lamBar * ρ)) := by rfl

/-- Scalar BS-to-radar interference gain multiplying `\mathbf{R}_{\mathrm{R}}`. -/
def radarInterfScale {K M N : ℕ} (lamBar ρ : ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBSR : ℝ) (Rris Φrad : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (lamBar * ρ / (K : ℝ)) *
    ((∑ i : Fin K, ((Rbsi i * Rbs).trace).re) * (βBR + βBSR * risQuadTrace Rris Φrad))
theorem radarInterfScale_def {K M N : ℕ} (lamBar ρ : ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBSR : ℝ) (Rris Φrad : Matrix (Fin N) (Fin N) ℂ) :
    radarInterfScale lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad = (lamBar * ρ / (K : ℝ)) *
      ((∑ i : Fin K, ((Rbsi i * Rbs).trace).re) * (βBR + βBSR * risQuadTrace Rris Φrad)) := by rfl

/-- `radarInterfScale` is nonnegative under nonnegative gains and PSD correlation matrices. -/
theorem radarInterfScale_nonneg {K M N : ℕ} {lamBar ρ βBR βBSR : ℝ}
    (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (hBR : 0 ≤ βBR) (hBSR : 0 ≤ βBSR)
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} (hRbsi : ∀ i, (Rbsi i).PosSemidef)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef) (Φrad : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ radarInterfScale lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad := by
  refine mul_nonneg (div_nonneg (mul_nonneg hlam hρ) (Nat.cast_nonneg K)) (mul_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ re_trace_mul_nonneg_of_posSemidef (hRbsi i) hRbs
  · exact add_nonneg hBR (mul_nonneg hBSR (risQuadTrace_nonneg hRris Φrad))

/-- BS-to-radar interference covariance matrix `\mathbf{A}` (eq. (15)). -/
def radarInterfMatrix {K M N Q : ℕ} (lamBar ρ : ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBSR : ℝ) (Rris Φrad : Matrix (Fin N) (Fin N) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  (radarInterfScale lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad : ℂ) • Rr
theorem radarInterfMatrix_def {K M N Q : ℕ} (lamBar ρ : ℝ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBSR : ℝ)
    (Rris Φrad : Matrix (Fin N) (Fin N) ℂ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) :
    radarInterfMatrix lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad Rr =
      (radarInterfScale lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad : ℂ) • Rr := by rfl

/-- `radarInterfMatrix` is Hermitian whenever `\mathbf{R}_{\mathrm{R}}` is Hermitian. -/
theorem isHermitian_radarInterfMatrix {K M N Q : ℕ} (lamBar ρ : ℝ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBSR : ℝ)
    (Rris Φrad : Matrix (Fin N) (Fin N) ℂ) {Rr : Matrix (Fin Q) (Fin Q) ℂ}
    (hRr : Rr.IsHermitian) :
    (radarInterfMatrix lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad Rr).IsHermitian := by
  simp [radarInterfMatrix, Matrix.IsHermitian, hRr.eq]

/-- `radarInterfMatrix` is PSD under nonnegative gains and PSD correlation matrices. -/
theorem posSemidef_radarInterfMatrix {K M N Q : ℕ} {lamBar ρ βBR βBSR : ℝ}
    (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (hBR : 0 ≤ βBR) (hBSR : 0 ≤ βBSR)
    {Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ} (hRbsi : ∀ i, (Rbsi i).PosSemidef)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φrad : Matrix (Fin N) (Fin N) ℂ) {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) :
    (radarInterfMatrix lamBar ρ Rbsi Rbs βBR βBSR Rris Φrad Rr).PosSemidef := by
  have hc := radarInterfScale_nonneg hlam hρ hBR hBSR hRbsi hRbs hRris Φrad
  exact hRr.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

/-- Exact cascaded-Rayleigh BS-to-radar interference scalar gain with fourth-moment coupling. -/
def radarInterfScaleCascaded {K M N : ℕ} (lamBar ρ : ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBS βSR : ℝ) (βSk : Fin K → ℝ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (Φrad : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  radarInterfScale lamBar ρ Rbsi Rbs βBR (βBS * βSR) Rris Φrad + (lamBar * ρ / (K : ℝ)) *
    (βBS ^ 2 * βSR * ((Rbs.trace).re) ^ 2 * ∑ i : Fin K,
      βSk i * (((Rris * Φrad * Rris * Φradᴴ) * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re)
theorem radarInterfScaleCascaded_def {K M N : ℕ} (lamBar ρ : ℝ)
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (βBR βBS βSR : ℝ)
    (βSk : Fin K → ℝ) (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (Φrad : Matrix (Fin N) (Fin N) ℂ) :
    radarInterfScaleCascaded lamBar ρ Rbsi Rbs βBR βBS βSR βSk Rris Φ w Φrad =
      radarInterfScale lamBar ρ Rbsi Rbs βBR (βBS * βSR) Rris Φrad + (lamBar * ρ / (K : ℝ)) *
        (βBS ^ 2 * βSR * ((Rbs.trace).re) ^ 2 * ∑ i : Fin K, βSk i *
          (((Rris * Φrad * Rris * Φradᴴ) * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re) := by
  rfl

/-- Closed-form radar SINR `\gamma_z` for interference matrix `Arad` (eq. (15)). -/
def closedFormRadarSINR {Q : ℕ} (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (σrSq : ℝ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) : ℝ :=
  ‖star wz ⬝ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))‖ ^ 2 /
    ((star wz ⬝ᵥ (Arad *ᵥ wz)).re + σrSq * vecNormSq wz)
theorem closedFormRadarSINR_def {Q : ℕ} (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (σrSq : ℝ)
    (Arad : Matrix (Fin Q) (Fin Q) ℂ) :
    closedFormRadarSINR wz uBarz az αz σrSq Arad =
      ‖star wz ⬝ᵥ (αz • (radarTargetMatrix az *ᵥ uBarz))‖ ^ 2 /
        ((star wz ⬝ᵥ (Arad *ᵥ wz)).re + σrSq * vecNormSq wz) := by rfl

/-- Closed-form desired signal power `S_k = (\mathrm{Re}(\mathrm{tr}(\mathbf{R}_{BSk})))^2`. -/
def sigPower {M : ℕ} (Rbsk : Matrix (Fin M) (Fin M) ℂ) : ℝ := ((Rbsk.trace).re) ^ 2
theorem sigPower_def {M : ℕ} (Rbsk : Matrix (Fin M) (Fin M) ℂ) :
    sigPower Rbsk = ((Rbsk.trace).re) ^ 2 := by rfl

/-- Desired signal power `sigPower` is nonnegative. -/
theorem sigPower_nonneg {M : ℕ} (Rbsk : Matrix (Fin M) (Fin M) ℂ) : 0 ≤ sigPower Rbsk := sq_nonneg _

/-- Radar-to-UE `k` interference trace sum `\sum_z \mathrm{Re}(\bar{\mathbf{u}}_z^{\mathsf{H}}
\mathbf{R}_{RSk}\bar{\mathbf{u}}_z)`. -/
def radarInterfTerm {Q Z : ℕ} (uBar : Fin Z → Fin Q → ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) : ℝ :=
  ∑ z : Fin Z, (star (uBar z) ⬝ᵥ (Rrsk *ᵥ uBar z)).re
theorem radarInterfTerm_def {Q Z : ℕ} (uBar : Fin Z → Fin Q → ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    radarInterfTerm uBar Rrsk = ∑ z : Fin Z, (star (uBar z) ⬝ᵥ (Rrsk *ᵥ uBar z)).re := by rfl

/-- Quadratic-form to matrix-trace identity for `radarInterfTerm`. -/
theorem radarInterfTerm_eq_sum_trace {Q Z : ℕ} (uBar : Fin Z → Fin Q → ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) :
    radarInterfTerm uBar Rrsk =
      ∑ z : Fin Z, ((Matrix.vecMulVec (uBar z) (star (uBar z)) * Rrsk).trace).re := by
  simp only [radarInterfTerm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Gaussian-equivalent downlink interference-plus-noise denominator for UE `k` under MRT. -/
def interfPowerGauss {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  ((Rbsi k * Rbsi k).trace).re + (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
    ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) * radarInterfTerm uBar Rrsk +
    σcSq * (K : ℝ) / (lamBar * ρ)
theorem interfPowerGauss_def {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k =
      ((Rbsi k * Rbsi k).trace).re + (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
        ((K : ℝ) / (lamBar * ρ * (Z : ℝ) * (L : ℝ))) * radarInterfTerm uBar Rrsk +
        σcSq * (K : ℝ) / (lamBar * ρ) := by rfl

/-- Literal interference-plus-noise expression `I_k` printed in eq. (19) for UE `k`. -/
def interfPowerLiteral {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k - sigPower (Rbsi k)
theorem interfPowerLiteral_def {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    interfPowerLiteral Rbsi Rrsk uBar lamBar ρ σcSq L k =
      interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k - sigPower (Rbsi k) := by rfl

/-- Exact cascaded-Rayleigh interference-plus-noise denominator for UE `k` under MRT precoding. -/
def interfPowerCascaded {K M N Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (βBS : Fin K → ℝ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  let Mk := Rris * Φ (w k) * Rris * (Φ (w k))ᴴ
  interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k +
    βBS k ^ 2 * (((Rbs * Rbs).trace).re + ((Rbs.trace).re) ^ 2) * ((Mk * Mk).trace).re +
    ∑ i ∈ Finset.univ.erase k, βBS k * βBS i * ((Rbs.trace).re) ^ 2 *
      ((Mk * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re
theorem interfPowerCascaded_def {K M N Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (βBS : Fin K → ℝ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    interfPowerCascaded Rbsi Rrsk Rbs Rris Φ w βBS uBar lamBar ρ σcSq L k =
      let Mk := Rris * Φ (w k) * Rris * (Φ (w k))ᴴ
      interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k +
        βBS k ^ 2 * (((Rbs * Rbs).trace).re + ((Rbs.trace).re) ^ 2) * ((Mk * Mk).trace).re +
        ∑ i ∈ Finset.univ.erase k, βBS k * βBS i * ((Rbs.trace).re) ^ 2 *
          ((Mk * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re := by rfl

/-- Gaussian-equivalent closed-form communication SINR `S_k / I_k^{\mathrm{Gauss}}` for UE `k`. -/
def commSINRGauss {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  sigPower (Rbsi k) / interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k
theorem commSINRGauss_def {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    commSINRGauss Rbsi Rrsk uBar lamBar ρ σcSq L k =
      sigPower (Rbsi k) / interfPowerGauss Rbsi Rrsk uBar lamBar ρ σcSq L k := by rfl

/-- Literal closed-form communication SINR `S_k / I_k` printed in eq. (17) for UE `k`. -/
def commSINRLiteral {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  sigPower (Rbsi k) / interfPowerLiteral Rbsi Rrsk uBar lamBar ρ σcSq L k
theorem commSINRLiteral_def {K M Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    commSINRLiteral Rbsi Rrsk uBar lamBar ρ σcSq L k =
      sigPower (Rbsi k) / interfPowerLiteral Rbsi Rrsk uBar lamBar ρ σcSq L k := by rfl

/-- Exact cascaded-Rayleigh closed-form communication SINR `S_k / I_k^{\mathrm{casc}}`. -/
def commSINRCascaded {K M N Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (βBS : Fin K → ℝ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) : ℝ :=
  sigPower (Rbsi k) / interfPowerCascaded Rbsi Rrsk Rbs Rris Φ w βBS uBar lamBar ρ σcSq L k
theorem commSINRCascaded_def {K M N Q Z : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → RisRegion) (βBS : Fin K → ℝ) (uBar : Fin Z → Fin Q → ℂ)
    (lamBar ρ σcSq : ℝ) (L : ℕ) (k : Fin K) :
    commSINRCascaded Rbsi Rrsk Rbs Rris Φ w βBS uBar lamBar ρ σcSq L k =
      sigPower (Rbsi k) /
        interfPowerCascaded Rbsi Rrsk Rbs Rris Φ w βBS uBar lamBar ρ σcSq L k := by rfl

/-- Gaussian-equivalent radar-interference-free communication SINR for UE `k`. -/
def commSINRNoRadarGauss {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (lamBar ρ σcSq : ℝ) (k : Fin K) : ℝ :=
  sigPower (Rbsi k) / (((Rbsi k * Rbsi k).trace).re +
    (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
theorem commSINRNoRadarGauss_def {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (lamBar ρ σcSq : ℝ) (k : Fin K) :
    commSINRNoRadarGauss Rbsi lamBar ρ σcSq k =
      sigPower (Rbsi k) / (((Rbsi k * Rbsi k).trace).re +
        (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
          σcSq * (K : ℝ) / (lamBar * ρ)) := by rfl

/-- Literal radar-interference-free communication SINR printed in eq. (38) for UE `k`. -/
def commSINRNoRadarLiteral {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (lamBar ρ σcSq : ℝ) (k : Fin K) : ℝ :=
  sigPower (Rbsi k) / (((Rbsi k * Rbsi k).trace).re - sigPower (Rbsi k) +
    (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) + σcSq * (K : ℝ) / (lamBar * ρ))
theorem commSINRNoRadarLiteral_def {K M : ℕ} (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (lamBar ρ σcSq : ℝ) (k : Fin K) :
    commSINRNoRadarLiteral Rbsi lamBar ρ σcSq k =
      sigPower (Rbsi k) / (((Rbsi k * Rbsi k).trace).re - sigPower (Rbsi k) +
        (∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re) +
          σcSq * (K : ℝ) / (lamBar * ρ)) := by rfl

/-- Downlink achievable sum spectral efficiency `\mathrm{SE}` (eq. (20)). -/
def sumSE {K : ℕ} (τc : ℝ) (γ : Fin K → ℝ) : ℝ := (1 / τc) * ∑ k : Fin K, Real.logb 2 (1 + γ k)
theorem sumSE_def {K : ℕ} (τc : ℝ) (γ : Fin K → ℝ) :
    sumSE τc γ = (1 / τc) * ∑ k : Fin K, Real.logb 2 (1 + γ k) := by rfl

/-- `sumSE` is nonnegative for `\tau_{\mathrm{c}} \ge 0` and `\gamma_k \ge 0`. -/
theorem sumSE_nonneg {K : ℕ} {τc : ℝ} (hτ : 0 ≤ τc) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    0 ≤ sumSE τc γ := by
  refine mul_nonneg (one_div_nonneg.mpr hτ) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact Real.logb_nonneg (by norm_num) (by linarith [hγ k])

end

end Papers.arxiv_2404_16394
