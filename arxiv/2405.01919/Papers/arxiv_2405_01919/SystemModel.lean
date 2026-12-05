module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Ove Edfors, "Channel
   Orthogonalization in Panel-Based LIS", arXiv:2405.01919 (v1),
   https://arxiv.org/abs/2405.01919v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01919.Defs

/-!
# System Model and Space-Time ISI Channel Structure for Panel-Based LIS

This module formalizes the system model, receive-and-retransmit (RRTx) signal recurrence,
space-time inter-symbol interference (ISI) channel matrix, and block-tridiagonal Gram matrix
decomposition for panel-based large intelligent surfaces (P-LIS) from Juan Vidal Alegría and
Ove Edfors, *"Channel Orthogonalization in Panel-Based LIS"*, `arXiv:2405.01919v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01919.activeReceivedSignal`: Active LIS-panel received signal vector
  $\boldsymbol{y}[t] = \boldsymbol{H}_0 \boldsymbol{s}[t] +
  \boldsymbol{H}_1 \boldsymbol{\Theta} \boldsymbol{r}[t-1] + \boldsymbol{n}[t]$.
- `Papers.arxiv_2405_01919.lpRxReceivedSignal`: Low-power receive (LP-Rx) panel received signal
  $\boldsymbol{r}[t] = \boldsymbol{H}_2 \boldsymbol{s}[t] +
  \boldsymbol{H}_{12} \boldsymbol{r}[t-1] + \tilde{\boldsymbol{n}}[t]$.
- `Papers.arxiv_2405_01919.rrtxAggregateChannel`: Aggregate RRTx channel matrix
  $\widetilde{\boldsymbol{H}}(\boldsymbol{\Theta}) =
  \boldsymbol{H}_1 \boldsymbol{\Theta} \boldsymbol{H}_2$.
- `Papers.arxiv_2405_01919.isiReceivedSignal`: Effective two-tap ISI received signal vector
  $\boldsymbol{y}[t] = \boldsymbol{H}_0 \boldsymbol{s}[t] +
  \widetilde{\boldsymbol{H}} \boldsymbol{s}[t-1] + \boldsymbol{n}[t]$.
- `Papers.arxiv_2405_01919.isiChannelMatrix`: Space-time $(T+1)M \times TK$ block-Toeplitz ISI
  channel matrix $\boldsymbol{\mathcal{H}}$.
- `Papers.arxiv_2405_01919.stackedReceivedVector` and
  `Papers.arxiv_2405_01919.stackedReceivedVector_eq_isiReceivedSignal`: Stacked reception model
  $\boldsymbol{y}_{\mathrm{C}} = \boldsymbol{\mathcal{H}} \boldsymbol{s}_{\mathrm{C}} +
  \boldsymbol{n}_{\mathrm{C}}$ and its slot-by-slot equivalence with `isiReceivedSignal`.
- `Papers.arxiv_2405_01919.spatialGramG` and `Papers.arxiv_2405_01919.isiCrossZ`: Spatial
  Gram matrix $\boldsymbol{G} = \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 +
  \widetilde{\boldsymbol{H}}^{\mathrm{H}} \widetilde{\boldsymbol{H}}$ and inter-slot cross-term
  matrix $\boldsymbol{Z} = \boldsymbol{H}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}}$.
- `Papers.arxiv_2405_01919.isiChannelMatrix_conjTranspose_mul_self`: Block-tridiagonal structure
  of $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}}$.
- `Papers.arxiv_2405_01919.isiChannelMatrix_orth_iff`,
  `Papers.arxiv_2405_01919.isiChannelMatrix_diag_orth_iff`, and
  `Papers.arxiv_2405_01919.mrc_stackedReceivedVector_of_orth`: Equivalence between space-time
  channel orthogonality $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} =
  \beta \mathbf{I}_{TK}$ and $(\boldsymbol{G} = \beta \mathbf{I}_K, \boldsymbol{Z} = \mathbf{0})$,
  diagonal relaxation, and interference-free maximum ratio combining (MRC).

## Source correspondence

- Section II, Eq. (1): `activeReceivedSignal`.
- Section II, Eq. (2): `lpRxReceivedSignal`.
- Section III.A, Assumptions 1–2,
  Eq. (3): `rrtxAggregateChannel`, `isiReceivedSignal`,
  `activeReceivedSignal_eq_isiReceivedSignal_of_h12_eq_zero`,
  `activeReceivedSignal_eq_isiReceivedSignal_of_assumptions`.
- Section III.A, Eqs. (4)–(5):
  `isiChannelMatrix`, `stackedReceivedVector`, `stackedReceivedVector_eq_isiReceivedSignal`.
- Section III.A, Eqs. (6)–(9): `spatialGramG`, `isiCrossZ`,
  `isiChannelMatrix_conjTranspose_mul_self`, `isiChannelMatrix_orth_of_spatialGramG_and_isiCrossZ`,
  `isiChannelMatrix_orth_iff`, `isiChannelMatrix_diag_orth_iff`,
  `mrc_stackedReceivedVector_of_orth`.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2405_01919

/-! ### Part 1: Active Panel & Low-Power RRTx Signal Model -/

/-- Received signal vector at the active LIS-panel at time-slot $t$:
$\boldsymbol{y}[t] = \boldsymbol{H}_0 \boldsymbol{s}[t] +
\boldsymbol{H}_1 \boldsymbol{\Theta} \boldsymbol{r}[t-1] + \boldsymbol{n}[t]$. -/
def activeReceivedSignal {M K : ℕ} (H0 : Matrix (Fin M) (Fin K) ℂ)
    (H1 Theta : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_t : Fin M → ℂ) : Fin M → ℂ :=
  H0.mulVec s_t + (H1 * Theta).mulVec r_prev + n_t

/-- Definitional unfolding lemma for `activeReceivedSignal`. -/
theorem activeReceivedSignal_def {M K : ℕ} (H0 : Matrix (Fin M) (Fin K) ℂ)
    (H1 Theta : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ) (r_prev n_t : Fin M → ℂ) :
    activeReceivedSignal H0 H1 Theta s_t r_prev n_t =
      H0.mulVec s_t + (H1 * Theta).mulVec r_prev + n_t := by rfl

/-- Componentwise evaluation of `activeReceivedSignal`. -/
@[simp, grind =]
theorem activeReceivedSignal_apply {M K : ℕ} (H0 : Matrix (Fin M) (Fin K) ℂ)
    (H1 Theta : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_t : Fin M → ℂ) (m : Fin M) :
    activeReceivedSignal H0 H1 Theta s_t r_prev n_t m =
      H0.mulVec s_t m + (H1 * Theta).mulVec r_prev m + n_t m := by rfl

/-- Received signal vector at the low-power receive (LP-Rx) panel at time-slot $t$:
$\boldsymbol{r}[t] = \boldsymbol{H}_2 \boldsymbol{s}[t] +
\boldsymbol{H}_{12} \boldsymbol{r}[t-1] + \tilde{\boldsymbol{n}}[t]$. -/
def lpRxReceivedSignal {M K : ℕ} (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H12 : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_tilde_t : Fin M → ℂ) : Fin M → ℂ :=
  H2.mulVec s_t + H12.mulVec r_prev + n_tilde_t

/-- Definitional unfolding lemma for `lpRxReceivedSignal`. -/
theorem lpRxReceivedSignal_def {M K : ℕ} (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H12 : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ) (r_prev n_tilde_t : Fin M → ℂ) :
    lpRxReceivedSignal H2 H12 s_t r_prev n_tilde_t =
      H2.mulVec s_t + H12.mulVec r_prev + n_tilde_t := by rfl

/-- Componentwise evaluation of `lpRxReceivedSignal`. -/
@[simp, grind =]
theorem lpRxReceivedSignal_apply {M K : ℕ} (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H12 : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_tilde_t : Fin M → ℂ) (m : Fin M) :
    lpRxReceivedSignal H2 H12 s_t r_prev n_tilde_t m =
      H2.mulVec s_t m + H12.mulVec r_prev m + n_tilde_t m := by rfl

/-- Under inter-panel isolation ($\boldsymbol{H}_{12} = \mathbf{0}$), the LP-Rx recurrence drops its
dependence on $\boldsymbol{r}[t-1]$. -/
theorem lpRxReceivedSignal_of_h12_eq_zero {M K : ℕ} (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H12 : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_tilde_t : Fin M → ℂ) (hH12 : H12 = 0) :
    lpRxReceivedSignal H2 H12 s_t r_prev n_tilde_t = H2.mulVec s_t + n_tilde_t := by
  rw [lpRxReceivedSignal_def, hH12, Matrix.zero_mulVec, add_zero]

/-- Under inter-panel isolation ($\boldsymbol{H}_{12} = \mathbf{0}$) and negligible LP-Rx noise
($\tilde{\boldsymbol{n}}[t] = \mathbf{0}$), the LP-Rx received vector reduces to
$\boldsymbol{H}_2 \boldsymbol{s}[t]$. -/
theorem lpRxReceivedSignal_of_assumptions {M K : ℕ} (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H12 : Matrix (Fin M) (Fin M) ℂ) (s_t : Fin K → ℂ)
    (r_prev n_tilde_t : Fin M → ℂ) (hH12 : H12 = 0) (hNoise : n_tilde_t = 0) :
    lpRxReceivedSignal H2 H12 s_t r_prev n_tilde_t = H2.mulVec s_t := by
  rw [lpRxReceivedSignal_of_h12_eq_zero H2 H12 s_t r_prev n_tilde_t hH12, hNoise, add_zero]

/-- Aggregate channel matrix associated to the RRTx process:
$\widetilde{\boldsymbol{H}}(\boldsymbol{\Theta}) =
\boldsymbol{H}_1 \boldsymbol{\Theta} \boldsymbol{H}_2$. -/
def rrtxAggregateChannel {M K : ℕ} (H1 Theta : Matrix (Fin M) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  H1 * Theta * H2

/-- Definitional unfolding lemma for `rrtxAggregateChannel`. -/
theorem rrtxAggregateChannel_def {M K : ℕ} (H1 Theta : Matrix (Fin M) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin K) ℂ) :
    rrtxAggregateChannel H1 Theta H2 = H1 * Theta * H2 := by rfl

/-- Effective two-tap inter-symbol interference (ISI) received signal vector at time-slot $t$:
$\boldsymbol{y}[t] = \boldsymbol{H}_0 \boldsymbol{s}[t] +
\widetilde{\boldsymbol{H}} \boldsymbol{s}[t-1] + \boldsymbol{n}[t]$. -/
def isiReceivedSignal {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_t s_prev : Fin K → ℂ) (n_t : Fin M → ℂ) : Fin M → ℂ :=
  H0.mulVec s_t + H_tilde.mulVec s_prev + n_t

/-- Definitional unfolding lemma for `isiReceivedSignal`. -/
theorem isiReceivedSignal_def {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_t s_prev : Fin K → ℂ) (n_t : Fin M → ℂ) :
    isiReceivedSignal H0 H_tilde s_t s_prev n_t =
      H0.mulVec s_t + H_tilde.mulVec s_prev + n_t := by rfl

/-- Componentwise evaluation of `isiReceivedSignal`. -/
@[simp, grind =]
theorem isiReceivedSignal_apply {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_t s_prev : Fin K → ℂ) (n_t : Fin M → ℂ) (m : Fin M) :
    isiReceivedSignal H0 H_tilde s_t s_prev n_t m =
      H0.mulVec s_t m + H_tilde.mulVec s_prev m + n_t m := by rfl

/-- Under inter-panel isolation ($\boldsymbol{H}_{12} = \mathbf{0}$) alone, the active panel
received signal reduces to the two-tap ISI model with aggregate channel
$\widetilde{\boldsymbol{H}}(\boldsymbol{\Theta}) =
\boldsymbol{H}_1 \boldsymbol{\Theta} \boldsymbol{H}_2$ and effective colored noise
$\boldsymbol{H}_1 \boldsymbol{\Theta} \tilde{\boldsymbol{n}}[t-1] + \boldsymbol{n}[t]$. -/
theorem activeReceivedSignal_eq_isiReceivedSignal_of_h12_eq_zero {M K : ℕ}
    (H0 H2 : Matrix (Fin M) (Fin K) ℂ) (H1 Theta H12 : Matrix (Fin M) (Fin M) ℂ)
    (s_t s_prev : Fin K → ℂ) (r_prev2 n_tilde_prev n_t : Fin M → ℂ) (hH12 : H12 = 0) :
    activeReceivedSignal H0 H1 Theta s_t
      (lpRxReceivedSignal H2 H12 s_prev r_prev2 n_tilde_prev) n_t =
      isiReceivedSignal H0 (rrtxAggregateChannel H1 Theta H2) s_t s_prev
        ((H1 * Theta).mulVec n_tilde_prev + n_t) := by
  rw [lpRxReceivedSignal_of_h12_eq_zero H2 H12 s_prev r_prev2 n_tilde_prev hH12,
    activeReceivedSignal_def, isiReceivedSignal_def, rrtxAggregateChannel_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- Under both simplifying assumptions ($\boldsymbol{H}_{12} = \mathbf{0}$ and negligible RRTx noise
$\tilde{\boldsymbol{n}}[t-1] = \mathbf{0}$), the active panel received vector reduces directly to
$\boldsymbol{y}[t] = \boldsymbol{H}_0 \boldsymbol{s}[t] +
\widetilde{\boldsymbol{H}}(\boldsymbol{\Theta}) \boldsymbol{s}[t-1] + \boldsymbol{n}[t]$. -/
theorem activeReceivedSignal_eq_isiReceivedSignal_of_assumptions {M K : ℕ}
    (H0 H2 : Matrix (Fin M) (Fin K) ℂ) (H1 Theta H12 : Matrix (Fin M) (Fin M) ℂ)
    (s_t s_prev : Fin K → ℂ) (r_prev2 n_tilde_prev n_t : Fin M → ℂ)
    (hH12 : H12 = 0) (hNoise : n_tilde_prev = 0) :
    activeReceivedSignal H0 H1 Theta s_t
      (lpRxReceivedSignal H2 H12 s_prev r_prev2 n_tilde_prev) n_t =
      isiReceivedSignal H0 (rrtxAggregateChannel H1 Theta H2) s_t s_prev n_t := by
  rw [activeReceivedSignal_eq_isiReceivedSignal_of_h12_eq_zero H0 H2 H1 Theta H12
    s_t s_prev r_prev2 n_tilde_prev n_t hH12, hNoise, Matrix.mulVec_zero, zero_add]

/-! ### Part 2: Space-Time ISI Channel Matrix and Stacked Reception Model -/

/-- The $(T+1)M \times TK$ block-Toeplitz space-time ISI channel matrix $\boldsymbol{\mathcal{H}}$
having $\boldsymbol{H}_0$ on the main block diagonal ($t_{\mathrm{rx}} = t_{\mathrm{tx}}$) and
$\widetilde{\boldsymbol{H}}$ on the first block subdiagonal
($t_{\mathrm{rx}} = t_{\mathrm{tx}} + 1$). -/
def isiChannelMatrix {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin (T + 1) × Fin M) (Fin T × Fin K) ℂ :=
  Matrix.of fun (t_rx, m) (t_tx, k) ↦
    if t_rx.val = t_tx.val then H0 m k
    else if t_rx.val = t_tx.val + 1 then H_tilde m k
    else 0

/-- Definitional unfolding lemma for `isiChannelMatrix`. -/
theorem isiChannelMatrix_def {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    isiChannelMatrix (T := T) H0 H_tilde =
      Matrix.of fun (t_rx, m) (t_tx, k) ↦
        if t_rx.val = t_tx.val then H0 m k
        else if t_rx.val = t_tx.val + 1 then H_tilde m k
        else 0 := by rfl

/-- Entrywise evaluation of `isiChannelMatrix`. -/
@[simp, grind =]
theorem isiChannelMatrix_apply {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (t_rx : Fin (T + 1)) (m : Fin M) (t_tx : Fin T) (k : Fin K) :
    isiChannelMatrix H0 H_tilde (t_rx, m) (t_tx, k) =
      if t_rx.val = t_tx.val then H0 m k
      else if t_rx.val = t_tx.val + 1 then H_tilde m k
      else 0 := by rfl

/-- On the main block diagonal ($t_{\mathrm{rx}} = t_{\mathrm{tx}}$), `isiChannelMatrix` equals
$\boldsymbol{H}_0$. -/
theorem isiChannelMatrix_apply_diag {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (t_rx : Fin (T + 1)) (m : Fin M) (t_tx : Fin T) (k : Fin K) (h : t_rx.val = t_tx.val) :
    isiChannelMatrix H0 H_tilde (t_rx, m) (t_tx, k) = H0 m k := by
  simp [isiChannelMatrix_apply, h]

/-- On the first block subdiagonal ($t_{\mathrm{rx}} = t_{\mathrm{tx}} + 1$), `isiChannelMatrix`
equals $\widetilde{\boldsymbol{H}}$. -/
theorem isiChannelMatrix_apply_subdiag {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (t_rx : Fin (T + 1)) (m : Fin M) (t_tx : Fin T) (k : Fin K) (h : t_rx.val = t_tx.val + 1) :
    isiChannelMatrix H0 H_tilde (t_rx, m) (t_tx, k) = H_tilde m k := by
  simp [isiChannelMatrix_apply, h]

/-- Outside the main block diagonal and first block subdiagonal, `isiChannelMatrix` vanishes. -/
theorem isiChannelMatrix_apply_other {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (t_rx : Fin (T + 1)) (m : Fin M) (t_tx : Fin T) (k : Fin K)
    (h₀ : t_rx.val ≠ t_tx.val) (h₁ : t_rx.val ≠ t_tx.val + 1) :
    isiChannelMatrix H0 H_tilde (t_rx, m) (t_tx, k) = 0 := by
  simp [isiChannelMatrix_apply, h₀, h₁]

/-- Complete stacked received signal vector across $T + 1$ reception slots for $T$ symbol
transmissions: $\boldsymbol{y}_{\mathrm{C}} =
\boldsymbol{\mathcal{H}} \boldsymbol{s}_{\mathrm{C}} + \boldsymbol{n}_{\mathrm{C}}$. -/
def stackedReceivedVector {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_C : Fin T × Fin K → ℂ) (n_C : Fin (T + 1) × Fin M → ℂ) :
    Fin (T + 1) × Fin M → ℂ :=
  (isiChannelMatrix H0 H_tilde).mulVec s_C + n_C

/-- Definitional unfolding lemma for `stackedReceivedVector`. -/
theorem stackedReceivedVector_def {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_C : Fin T × Fin K → ℂ) (n_C : Fin (T + 1) × Fin M → ℂ) :
    stackedReceivedVector H0 H_tilde s_C n_C =
      (isiChannelMatrix H0 H_tilde).mulVec s_C + n_C := by rfl

/-- Componentwise evaluation of `stackedReceivedVector`. -/
@[simp, grind =]
theorem stackedReceivedVector_apply {T M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s_C : Fin T × Fin K → ℂ) (n_C : Fin (T + 1) × Fin M → ℂ)
    (idx : Fin (T + 1) × Fin M) :
    stackedReceivedVector H0 H_tilde s_C n_C idx =
      (isiChannelMatrix H0 H_tilde).mulVec s_C idx + n_C idx := by rfl

/-- Current-slot transmitted symbol vector at reception time-slot $t_{\mathrm{rx}} \in
\{0, \dots, T\}$, padded with $\mathbf{0}$ at the tail reception slot $t_{\mathrm{rx}} = T$
(corresponding to $\boldsymbol{s}[T+1] = \mathbf{0}$ in $1$-indexed time-slot notation). -/
def currentSlotSymbol {T K : ℕ} (s : Fin T → Fin K → ℂ) (t_rx : Fin (T + 1)) : Fin K → ℂ :=
  if h : t_rx.val < T then s ⟨t_rx.val, h⟩ else 0

/-- Definitional unfolding lemma for `currentSlotSymbol`. -/
theorem currentSlotSymbol_def {T K : ℕ} (s : Fin T → Fin K → ℂ) (t_rx : Fin (T + 1)) :
    currentSlotSymbol s t_rx = if h : t_rx.val < T then s ⟨t_rx.val, h⟩ else 0 := by rfl

/-- Previous-slot transmitted symbol vector at reception time-slot $t_{\mathrm{rx}} \in
\{0, \dots, T\}$, padded with $\mathbf{0}$ at the initial reception slot $t_{\mathrm{rx}} = 0$
(corresponding to $\boldsymbol{s}[0] = \mathbf{0}$ in $1$-indexed time-slot notation). -/
def prevSlotSymbol {T K : ℕ} (s : Fin T → Fin K → ℂ) (t_rx : Fin (T + 1)) : Fin K → ℂ :=
  if h : 0 < t_rx.val then s ⟨t_rx.val - 1, by omega⟩ else 0

/-- Definitional unfolding lemma for `prevSlotSymbol`. -/
theorem prevSlotSymbol_def {T K : ℕ} (s : Fin T → Fin K → ℂ) (t_rx : Fin (T + 1)) :
    prevSlotSymbol s t_rx = if h : 0 < t_rx.val then s ⟨t_rx.val - 1, by omega⟩ else 0 := by rfl

/-- The stacked space-time equation
$\boldsymbol{y}_{\mathrm{C}} = \boldsymbol{\mathcal{H}} \boldsymbol{s}_{\mathrm{C}} +
\boldsymbol{n}_{\mathrm{C}}$ agrees slot-by-slot with the two-tap ISI received signal model
under boundary conditions $\boldsymbol{s}[0] = \mathbf{0}$ and
$\boldsymbol{s}[T+1] = \mathbf{0}$. -/
theorem stackedReceivedVector_eq_isiReceivedSignal {T M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin T → Fin K → ℂ) (n : Fin (T + 1) → Fin M → ℂ)
    (t_rx : Fin (T + 1)) (m : Fin M) :
    stackedReceivedVector H0 H_tilde (fun (t, k) ↦ s t k) (fun (t_rx, m) ↦ n t_rx m)
      (t_rx, m) =
      isiReceivedSignal H0 H_tilde (currentSlotSymbol s t_rx) (prevSlotSymbol s t_rx)
        (n t_rx) m := by
  simp only [stackedReceivedVector_apply, isiReceivedSignal_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, isiChannelMatrix_apply]
  have hSplit :
      ∀ (t_tx : Fin T) (k : Fin K),
        (if t_rx.val = t_tx.val then H0 m k
          else if t_rx.val = t_tx.val + 1 then H_tilde m k else 0) * s t_tx k =
        (if t_rx.val = t_tx.val then H0 m k * s t_tx k else 0) +
        (if t_rx.val = t_tx.val + 1 then H_tilde m k * s t_tx k else 0) := by
    intro t_tx k
    by_cases h₀ : t_rx.val = t_tx.val
    · simp [h₀]
    · by_cases h₁ : t_rx.val = t_tx.val + 1 <;> simp [h₀, h₁]
  simp_rw [hSplit, Finset.sum_add_distrib]
  congr 1
  · rw [currentSlotSymbol_def]
    by_cases hlt : t_rx.val < T
    · simp only [hlt, ↓reduceDIte]
      let t₀ : Fin T := ⟨t_rx.val, hlt⟩
      rw [Finset.sum_eq_single t₀]
      · simp [t₀]
      · intro t_tx _ hne
        have hval : t_rx.val ≠ t_tx.val := fun hv ↦ hne (Fin.ext hv.symm)
        simp [hval]
      · intro hnot
        exact absurd (Finset.mem_univ t₀) hnot
    · simp only [hlt, ↓reduceDIte]
      have hzero : ∀ t_tx : Fin T, t_rx.val ≠ t_tx.val := by
        intro t_tx
        have := t_tx.isLt
        omega
      simp [hzero]
  · rw [prevSlotSymbol_def]
    by_cases hpos : 0 < t_rx.val
    · simp only [hpos, ↓reduceDIte]
      let t₁ : Fin T := ⟨t_rx.val - 1, by omega⟩
      rw [Finset.sum_eq_single t₁]
      · have hval : t_rx.val = t₁.val + 1 := by dsimp [t₁]; omega
        simp [hval]
      · intro t_tx _ hne
        have hval : t_rx.val ≠ t_tx.val + 1 := by
          intro hv; apply hne; ext; dsimp [t₁]; omega
        simp [hval]
      · intro hnot
        exact absurd (Finset.mem_univ t₁) hnot
    · simp only [hpos, ↓reduceDIte]
      have hzero : ∀ t_tx : Fin T, t_rx.val ≠ t_tx.val + 1 := fun _ ↦ by omega
      simp [hzero]

/-! ### Part 3: Space-Time Gram Decomposition and Orthogonality Equivalence -/

/-- Spatial Gram matrix $\boldsymbol{G} = \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 +
\widetilde{\boldsymbol{H}}^{\mathrm{H}} \widetilde{\boldsymbol{H}}$ occupying the main block
diagonal of $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}}$. -/
def spatialGramG {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  H0ᴴ * H0 + H_tildeᴴ * H_tilde

/-- Definitional unfolding lemma for `spatialGramG`. -/
theorem spatialGramG_def {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    spatialGramG H0 H_tilde = H0ᴴ * H0 + H_tildeᴴ * H_tilde := by rfl

/-- The spatial Gram matrix $\boldsymbol{G}$ is Hermitian. -/
@[simp]
theorem spatialGramG_conjTranspose {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    (spatialGramG H0 H_tilde)ᴴ = spatialGramG H0 H_tilde := by
  rw [spatialGramG_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- Inter-slot ISI cross-term matrix $\boldsymbol{Z} =
\boldsymbol{H}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}}$ occupying the first block subdiagonal of
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}}$. -/
def isiCrossZ {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  H0ᴴ * H_tilde

/-- Definitional unfolding lemma for `isiCrossZ`. -/
theorem isiCrossZ_def {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    isiCrossZ H0 H_tilde = H0ᴴ * H_tilde := by rfl

/-- Conjugate transpose of `isiCrossZ`:
$\boldsymbol{Z}^{\mathrm{H}} = \widetilde{\boldsymbol{H}}^{\mathrm{H}} \boldsymbol{H}_0$. -/
theorem isiCrossZ_conjTranspose {M K : ℕ} (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) :
    (isiCrossZ H0 H_tilde)ᴴ = H_tildeᴴ * H0 := by
  rw [isiCrossZ_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem isiChannelMatrix_term_mul_eq_zero {M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (m : Fin M) (k₁ k₂ : Fin K)
    (r t₁ t₂ : ℕ) (h : ¬ ((r = t₁ ∨ r = t₁ + 1) ∧ (r = t₂ ∨ r = t₂ + 1))) :
    star (if r = t₁ then H0 m k₁ else if r = t₁ + 1 then H_tilde m k₁ else 0) *
      (if r = t₂ then H0 m k₂ else if r = t₂ + 1 then H_tilde m k₂ else 0) = 0 := by
  split_ifs <;> first | omega | simp

/-- Block-tridiagonal Gram matrix decomposition of the space-time ISI channel matrix:
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}}$ has $\boldsymbol{G}$ on the main
block diagonal ($t_1 = t_2$), $\boldsymbol{Z}$ on the first block subdiagonal ($t_1 = t_2 + 1$),
$\boldsymbol{Z}^{\mathrm{H}}$ on the first block superdiagonal ($t_2 = t_1 + 1$), and $\mathbf{0}$
elsewhere. -/
theorem isiChannelMatrix_conjTranspose_mul_self {T M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (t₁ t₂ : Fin T) (k₁ k₂ : Fin K) :
    ((isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
        isiChannelMatrix (T := T) H0 H_tilde) (t₁, k₁) (t₂, k₂) =
      if t₁.val = t₂.val then spatialGramG H0 H_tilde k₁ k₂
      else if t₁.val = t₂.val + 1 then isiCrossZ H0 H_tilde k₁ k₂
      else if t₂.val = t₁.val + 1 then (isiCrossZ H0 H_tilde)ᴴ k₁ k₂
      else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    isiChannelMatrix_apply]
  by_cases h0 : t₁.val = t₂.val
  · simp only [h0, ↓reduceIte]
    have ht : t₁ = t₂ := Fin.ext h0
    subst ht
    let r₀ : Fin (T + 1) := Fin.castSucc t₁
    let r₁ : Fin (T + 1) := Fin.succ t₁
    have hr_ne : r₀ ≠ r₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [r₀, r₁] at hv
    rw [Finset.sum_eq_add r₀ r₁ hr_ne]
    · simp [r₀, r₁, spatialGramG_def, Matrix.mul_apply]
    · rintro r _ ⟨hne₀, hne₁⟩
      have hv₀ : r.val ≠ t₁.val := fun hv ↦ hne₀ (Fin.ext (by simp [r₀, hv]))
      have hv₁ : r.val ≠ t₁.val + 1 := fun hv ↦ hne₁ (Fin.ext (by simp [r₁, hv]))
      exact Finset.sum_eq_zero fun m _ ↦
        isiChannelMatrix_term_mul_eq_zero H0 H_tilde m k₁ k₂ r.val t₁.val t₁.val (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_univ r₀) hnot
    · exact fun hnot ↦ absurd (Finset.mem_univ r₁) hnot
  · simp only [h0, ↓reduceIte]
    by_cases h1 : t₁.val = t₂.val + 1
    · simp only [h1, ↓reduceIte]
      let r₀ : Fin (T + 1) := Fin.castSucc t₁
      rw [Finset.sum_eq_single r₀]
      · simp [r₀, h1, isiCrossZ_def, Matrix.mul_apply]
      · intro r _ hne
        have hv : r.val ≠ t₁.val := fun hv ↦ hne (Fin.ext (by simp [r₀, hv]))
        exact Finset.sum_eq_zero fun m _ ↦
          isiChannelMatrix_term_mul_eq_zero H0 H_tilde m k₁ k₂ r.val (t₂.val + 1) t₂.val
            (by omega)
      · exact fun hnot ↦ absurd (Finset.mem_univ r₀) hnot
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t₂.val = t₁.val + 1
      · simp only [h2, ↓reduceIte]
        let r₀ : Fin (T + 1) := Fin.castSucc t₂
        rw [Finset.sum_eq_single r₀]
        · simp [r₀, h2, isiCrossZ_def, Matrix.mul_apply, mul_comm]
        · intro r _ hne
          have hv : r.val ≠ t₂.val := fun hv ↦ hne (Fin.ext (by simp [r₀, hv]))
          exact Finset.sum_eq_zero fun m _ ↦
            isiChannelMatrix_term_mul_eq_zero H0 H_tilde m k₁ k₂ r.val t₁.val (t₁.val + 1)
              (by omega)
        · exact fun hnot ↦ absurd (Finset.mem_univ r₀) hnot
      · simp only [h2, ↓reduceIte]
        exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m _ ↦
          isiChannelMatrix_term_mul_eq_zero H0 H_tilde m k₁ k₂ r.val t₁.val t₂.val (by omega)

/-- If $\boldsymbol{G} = \beta \mathbf{I}_K$ and $\boldsymbol{Z} = \mathbf{0}$, then the
space-time ISI channel matrix satisfies $\boldsymbol{\mathcal{H}}^{\mathrm{H}}
\boldsymbol{\mathcal{H}} = \beta \mathbf{I}_{TK}$. -/
theorem isiChannelMatrix_orth_of_spatialGramG_and_isiCrossZ {T M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ)
    (hG : spatialGramG H0 H_tilde = (beta : ℂ) • 1) (hZ : isiCrossZ H0 H_tilde = 0) :
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde = (beta : ℂ) • 1 := by
  ext ⟨t₁, k₁⟩ ⟨t₂, k₂⟩
  rw [isiChannelMatrix_conjTranspose_mul_self, hG, hZ, Matrix.conjTranspose_zero]
  by_cases ht : t₁.val = t₂.val
  · have hteq : t₁ = t₂ := Fin.ext ht
    subst hteq
    by_cases hk : k₁ = k₂ <;> simp [hk]
  · have hne : (t₁, k₁) ≠ (t₂, k₂) := fun h ↦ ht (congrArg (fun p ↦ p.1.val) h)
    by_cases h1 : t₁.val = t₂.val + 1
    · simp [h1, hne]
    · by_cases h2 : t₂.val = t₁.val + 1 <;> simp [ht, h1, h2, hne]

/-- When $1 \le T$, space-time channel orthogonality
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} = \beta \mathbf{I}_{TK}$ implies
$\boldsymbol{G} = \beta \mathbf{I}_K$. -/
theorem spatialGramG_eq_of_isiChannelMatrix_orth {T M K : ℕ} (hT : 1 ≤ T)
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ)
    (hOrth : (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde = (beta : ℂ) • 1) :
    spatialGramG H0 H_tilde = (beta : ℂ) • 1 := by
  let t₀ : Fin T := ⟨0, hT⟩
  ext k₁ k₂
  have hEntry := congrFun (congrFun hOrth (t₀, k₁)) (t₀, k₂)
  rw [isiChannelMatrix_conjTranspose_mul_self] at hEntry
  simp only [↓reduceIte] at hEntry
  rw [hEntry]
  by_cases hk : k₁ = k₂ <;> simp [hk]

/-- When $2 \le T$, space-time channel orthogonality
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} = \beta \mathbf{I}_{TK}$ implies
$\boldsymbol{Z} = \mathbf{0}$. -/
theorem isiCrossZ_eq_zero_of_isiChannelMatrix_orth {T M K : ℕ} (hT : 2 ≤ T)
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ)
    (hOrth : (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde = (beta : ℂ) • 1) :
    isiCrossZ H0 H_tilde = 0 := by
  let t₁ : Fin T := ⟨1, hT⟩
  let t₀ : Fin T := ⟨0, by omega⟩
  ext k₁ k₂
  have hEntry := congrFun (congrFun hOrth (t₁, k₁)) (t₀, k₂)
  rw [isiChannelMatrix_conjTranspose_mul_self] at hEntry
  have hne : (t₁, k₁) ≠ (t₀, k₂) := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.val) h
    simp [t₁, t₀] at hv
  simpa [t₁, t₀, hne] using hEntry

/-- For $2 \le T$ transmission slots, simultaneous space-time orthogonality
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} = \beta \mathbf{I}_{TK}$ holds if
and only if $\boldsymbol{G} = \beta \mathbf{I}_K$ and $\boldsymbol{Z} = \mathbf{0}$. -/
theorem isiChannelMatrix_orth_iff {T M K : ℕ} (hT : 2 ≤ T)
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ) :
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde = (beta : ℂ) • 1 ↔
      spatialGramG H0 H_tilde = (beta : ℂ) • 1 ∧ isiCrossZ H0 H_tilde = 0 := by
  refine ⟨fun hOrth ↦ ⟨spatialGramG_eq_of_isiChannelMatrix_orth (by omega) H0 H_tilde beta hOrth,
    isiCrossZ_eq_zero_of_isiChannelMatrix_orth hT H0 H_tilde beta hOrth⟩, ?_⟩
  rintro ⟨hG, hZ⟩
  exact isiChannelMatrix_orth_of_spatialGramG_and_isiCrossZ H0 H_tilde beta hG hZ

/-- Relaxation of space-time channel orthogonality to an arbitrary diagonal spatial Gram matrix
$\boldsymbol{G} = \mathrm{diag}(\boldsymbol{d})$ with $\boldsymbol{Z} = \mathbf{0}$ yields a
diagonal space-time Gram matrix $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}}$. -/
theorem isiChannelMatrix_diag_orth_of_spatialGramG_and_isiCrossZ {T M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (d : Fin K → ℂ)
    (hG : spatialGramG H0 H_tilde = Matrix.diagonal d) (hZ : isiCrossZ H0 H_tilde = 0) :
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde =
      Matrix.diagonal (fun (_, k) ↦ d k) := by
  ext ⟨t₁, k₁⟩ ⟨t₂, k₂⟩
  rw [isiChannelMatrix_conjTranspose_mul_self, hG, hZ, Matrix.conjTranspose_zero]
  by_cases ht : t₁.val = t₂.val
  · have hteq : t₁ = t₂ := Fin.ext ht
    subst hteq
    by_cases hk : k₁ = k₂ <;> simp [hk]
  · have hne : (t₁, k₁) ≠ (t₂, k₂) := fun h ↦ ht (congrArg (fun p ↦ p.1.val) h)
    by_cases h1 : t₁.val = t₂.val + 1
    · simp [h1, hne]
    · by_cases h2 : t₂.val = t₁.val + 1 <;> simp [ht, h1, h2, hne]

/-- For $2 \le T$, the space-time Gram matrix $\boldsymbol{\mathcal{H}}^{\mathrm{H}}
\boldsymbol{\mathcal{H}}$ equals the block-repeated diagonal matrix
$\mathbf{I}_T \otimes \mathrm{diag}(\boldsymbol{d})$ if and only if
$\boldsymbol{G} = \mathrm{diag}(\boldsymbol{d})$ and $\boldsymbol{Z} = \mathbf{0}$. -/
theorem isiChannelMatrix_diag_orth_iff {T M K : ℕ} (hT : 2 ≤ T)
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (d : Fin K → ℂ) :
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde =
      Matrix.diagonal (fun (_, k) ↦ d k) ↔
      spatialGramG H0 H_tilde = Matrix.diagonal d ∧ isiCrossZ H0 H_tilde = 0 := by
  constructor
  · intro hOrth
    let t₀ : Fin T := ⟨0, by omega⟩
    let t₁ : Fin T := ⟨1, hT⟩
    refine ⟨?_, ?_⟩
    · ext k₁ k₂
      have hEntry := congrFun (congrFun hOrth (t₀, k₁)) (t₀, k₂)
      rw [isiChannelMatrix_conjTranspose_mul_self] at hEntry
      simp only [↓reduceIte] at hEntry
      rw [hEntry]
      by_cases hk : k₁ = k₂ <;> simp [hk]
    · ext k₁ k₂
      have hEntry := congrFun (congrFun hOrth (t₁, k₁)) (t₀, k₂)
      rw [isiChannelMatrix_conjTranspose_mul_self] at hEntry
      have hne : (t₁, k₁) ≠ (t₀, k₂) := fun h ↦ by
        have hv := congrArg (fun p ↦ p.1.val) h
        simp [t₁, t₀] at hv
      simpa [t₁, t₀, hne] using hEntry
  · rintro ⟨hG, hZ⟩
    exact isiChannelMatrix_diag_orth_of_spatialGramG_and_isiCrossZ H0 H_tilde d hG hZ

/-- Applying maximum ratio combining (MRC) $\boldsymbol{\mathcal{H}}^{\mathrm{H}}$ to the stacked
received signal vector $\boldsymbol{y}_{\mathrm{C}} =
\boldsymbol{\mathcal{H}} \boldsymbol{s}_{\mathrm{C}} + \boldsymbol{n}_{\mathrm{C}}$ under
space-time channel orthogonality $\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} =
\beta \mathbf{I}_{TK}$ decouples all $TK$ symbol streams into parallel interferenceless channels
$\beta \boldsymbol{s}_{\mathrm{C}} + \boldsymbol{\mathcal{H}}^{\mathrm{H}}
\boldsymbol{n}_{\mathrm{C}}$. -/
theorem mrc_stackedReceivedVector_of_orth {T M K : ℕ}
    (H0 H_tilde : Matrix (Fin M) (Fin K) ℂ) (beta : ℝ)
    (s_C : Fin T × Fin K → ℂ) (n_C : Fin (T + 1) × Fin M → ℂ)
    (hOrth : (isiChannelMatrix (T := T) H0 H_tilde)ᴴ *
      isiChannelMatrix (T := T) H0 H_tilde = (beta : ℂ) • 1) :
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ.mulVec
      (stackedReceivedVector H0 H_tilde s_C n_C) =
      (beta : ℂ) • s_C + (isiChannelMatrix (T := T) H0 H_tilde)ᴴ.mulVec n_C := by
  rw [stackedReceivedVector_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, hOrth,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end Papers.arxiv_2405_01919
