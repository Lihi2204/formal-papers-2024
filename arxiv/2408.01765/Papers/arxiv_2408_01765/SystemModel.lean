module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlu Zhang, Yansha Deng, Toktam Mahmoodi,
   "Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated Learning",
   arXiv:2408.01765 (v1), https://arxiv.org/abs/2408.01765, DOI:
   https://doi.org/10.1109/GLOBECOM52923.2024.10901166. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wireless Time-Triggered Federated Learning System Model with Pruning

Formalizes Section II (Eqs. (1)–(13e)) of Xinlu Zhang, Yansha Deng, and Toktam
Mahmoodi, *Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated
Learning* (`arXiv:2408.01765v1`):

1. **Tier partitioning and schedule**: number of tiers $M = \lceil T / \Delta T \rceil$, round
   participation predicate $k \bmod m = 0$, and broadcast schedule $(k - 1) \bmod m = 0$.
2. **Multi-tier federated aggregation**: global empirical loss, local gradient
   descent, intra-tier sample-weighted averaging, global
   asynchronous tier aggregation, and heuristic tier weights with
   simplex normalization $\sum_{m=1}^M \alpha_m^k = 1$.
3. **Model pruning and latency**: pruning ratio, weight importance,
   rectangular parameter count, Hadamard mask, fully-connected
   pruned weight count, local computation latency, Shannon
   uplink rate and communication latency, and joint feasibility.

## Main declarations

- `Papers.arxiv_2408_01765.numTiers`, `tierActive`, `broadcastTierActive`
- `Papers.arxiv_2408_01765.empiricalLoss`, `localUpdate`, `intraTierAggr`, `tierWeight`,
  `sum_tierWeight_eq_one`, `tierWeight_eq_zero_of_add_le`, `globalAggr`, `globalAggr_eq_split`
- `Papers.arxiv_2408_01765.pruningRatio`, `weightImportance`, `prunedParamCount`,
  `applyPruningMask`, `prunedWeightCount`
- `Papers.arxiv_2408_01765.compLatency`, `uplinkRate`, `payloadBits`, `commLatency`,
  `totalLatency`, `totalLatency_eq_mul`, `IsJointlyFeasible`

## Source correspondence

Anchored to `conference_main.tex`:
- Section II.A (`Eqs. (1)–(5)`): `numTiers`, `tierActive`, `broadcastTierActive`,
  `empiricalLoss`, `localUpdate`, `intraTierAggr`, `globalAggr`, `tierWeight`.
- Section II.B (`Eqs. (6)–(8)`): `pruningRatio`, `weightImportance`,
  `prunedParamCount`.
- Section II.C (`Eqs. (9)–(12)`): `applyPruningMask`, `prunedWeightCount`,
  `compLatency`, `uplinkRate`, `payloadBits`, `commLatency`, `totalLatency`.
- Section II.D (`Eqs. (13b)–(13e)`): `IsJointlyFeasible`.

## Formalization Notes

`IsJointlyFeasible` enforces $0 < b_{k, m}$ (guarding `commLatency` against division by zero at
$b_{k, m} = 0$). (See `README.md#formalization-notes` for full notes and Theorem 1 in
Section III.A.)
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2408_01765

/-! ### 1. Tier Partitioning and Round Participation -/

/-- Number of tiers $M = \lceil T / \Delta T \rceil$ determined by slowest local round duration
$T$ and global aggregation period $\Delta T$. -/
def numTiers (T ΔT : ℝ) : ℕ := Nat.ceil (T / ΔT)

/-- Definitional unfolding of `numTiers`. -/
theorem numTiers_def (T ΔT : ℝ) : numTiers T ΔT = Nat.ceil (T / ΔT) := by rfl

/-- When both $T > 0$ and $\Delta T > 0$, the system has at least one tier. -/
theorem numTiers_pos {T ΔT : ℝ} (hT : 0 < T) (hΔ : 0 < ΔT) : 1 ≤ numTiers T ΔT :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hT hΔ)).ne'

/-- The real tier count bounds $T / \Delta T$ from above. -/
theorem div_le_numTiers (T ΔT : ℝ) : T / ΔT ≤ (numTiers T ΔT : ℝ) :=
  Nat.le_ceil (T / ΔT)

/-- Predicate indicating that tier $m$ participates in global aggregation round $k$, i.e.,
$k \bmod m = 0$. -/
def tierActive (k m : ℕ) : Prop := k % m = 0

/-- Definitional unfolding of `tierActive`. -/
theorem tierActive_def (k m : ℕ) : tierActive k m = (k % m = 0) := by rfl

@[simp] theorem tierActive_iff (k m : ℕ) : tierActive k m ↔ k % m = 0 := by exact Iff.rfl

instance (k m : ℕ) : Decidable (tierActive k m) :=
  inferInstanceAs (Decidable (k % m = 0))

/-- Tier $1$ participates in every global aggregation round. -/
theorem tierActive_one (k : ℕ) : tierActive k 1 := Nat.mod_one k

/-- Tier $m$ participates in round $m$. -/
theorem tierActive_self (m : ℕ) : tierActive m m := Nat.mod_self m

/-- For $0 < k < m$, tier $m$ does not participate in round $k$. -/
theorem not_tierActive_of_lt {k m : ℕ} (hk : 0 < k) (hkm : k < m) : ¬ tierActive k m := by
  rw [tierActive_iff, Nat.mod_eq_of_lt hkm]
  exact hk.ne'

/-- Predicate indicating that tier $m$ receives the global model broadcast at the end of round
$k - 1$, i.e., $(k - 1) \bmod m = 0$. -/
def broadcastTierActive (k m : ℕ) : Prop := tierActive (k - 1) m

/-- Definitional unfolding of `broadcastTierActive`. -/
theorem broadcastTierActive_def (k m : ℕ) : broadcastTierActive k m = tierActive (k - 1) m := by rfl

@[simp] theorem broadcastTierActive_iff (k m : ℕ) : broadcastTierActive k m ↔ (k - 1) % m = 0 := by
  exact Iff.rfl

/-! ### 2. Multi-Tier Federated Aggregation -/

/-- Global empirical loss objective (Eq. (1)): sample-averaged loss across all users $u$ and
local samples $i \in \mathcal{D}_u$, normalized by total data volume $|\mathcal{D}| = \sum_u
|\mathcal{D}_u|$. -/
def empiricalLoss {U : Type*} [Fintype U] {ι : U → Type*} [∀ u, Fintype (ι u)]
    {W : Type*} (ℓ : (u : U) → ι u → W → ℝ) (w : W) : ℝ :=
  (∑ u : U, ∑ i : ι u, ℓ u i w) / ∑ u : U, (Fintype.card (ι u) : ℝ)

/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def {U : Type*} [Fintype U] {ι : U → Type*} [∀ u, Fintype (ι u)]
    {W : Type*} (ℓ : (u : U) → ι u → W → ℝ) (w : W) :
    empiricalLoss ℓ w =
      (∑ u : U, ∑ i : ι u, ℓ u i w) / ∑ u : U, (Fintype.card (ι u) : ℝ) := by rfl

/-- Single-step local model gradient update (Eq. (2)):
$w_{\mathrm{L}, u}^k = w_{\mathrm{G}}^{k-m} - \lambda g_u$. -/
def localUpdate {W : Type*} [Sub W] [SMul ℝ W] (wPrev : W) (lam : ℝ) (grad : W) : W :=
  wPrev - lam • grad

/-- Definitional unfolding of `localUpdate`. -/
theorem localUpdate_def {W : Type*} [Sub W] [SMul ℝ W] (wPrev : W) (lam : ℝ) (grad : W) :
    localUpdate wPrev lam grad = wPrev - lam • grad := by rfl

/-- Intra-tier sample-weighted model aggregation (Eq. (3)) over the user set $\mathcal{S}_m$
of tier $m$. -/
def intraTierAggr {U : Type*} {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (S : Finset U) (D : U → ℝ) (wLocal : U → W) : W :=
  ∑ u ∈ S, (D u / ∑ v ∈ S, D v) • wLocal u

/-- Definitional unfolding of `intraTierAggr`. -/
theorem intraTierAggr_def {U : Type*} {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (S : Finset U) (D : U → ℝ) (wLocal : U → W) :
    intraTierAggr S D wLocal = ∑ u ∈ S, (D u / ∑ v ∈ S, D v) • wLocal u := by rfl

/-- When all users in $\mathcal{S}_m$ report the same model $w_0$ and $\sum_{v \in \mathcal{S}_m}
D_v \neq 0$, intra-tier aggregation returns $w_0$. -/
theorem intraTierAggr_const {U : Type*} {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (S : Finset U) (D : U → ℝ) (hD : ∑ v ∈ S, D v ≠ 0) (w₀ : W) :
    intraTierAggr S D (fun _ ↦ w₀) = w₀ := by
  rw [intraTierAggr_def, ← Finset.sum_smul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hD, one_smul]

/-- Heuristic tier aggregation weight Eq. (5):
$\alpha_m^k = \lfloor k / (M + 1 - m) \rfloor / \sum_{j=1}^M \lfloor k / j \rfloor$. -/
def tierWeight (M k m : ℕ) : ℝ :=
  ((k / (M + 1 - m) : ℕ) : ℝ) / ∑ j ∈ Finset.Icc 1 M, ((k / j : ℕ) : ℝ)

/-- Definitional unfolding of `tierWeight`. -/
theorem tierWeight_def (M k m : ℕ) :
    tierWeight M k m =
      ((k / (M + 1 - m) : ℕ) : ℝ) / ∑ j ∈ Finset.Icc 1 M, ((k / j : ℕ) : ℝ) := by rfl

/-- Heuristic tier weights are always nonnegative. -/
theorem tierWeight_nonneg (M k m : ℕ) : 0 ≤ tierWeight M k m := by
  rw [tierWeight_def]
  exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- For $1 \le M$ and $1 \le k$, the heuristic tier weights Eq. (5) sum to $1$ across
tiers $m \in \{1, \dots, M\}$. -/
theorem sum_tierWeight_eq_one {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 M, tierWeight M k m = 1 := by
  simp only [tierWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum :
      ∑ m ∈ Finset.Icc 1 M, ((k / (M + 1 - m) : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 M, ((k / j : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun m _ ↦ M + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨M + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hpos : (0 : ℝ) < ∑ j ∈ Finset.Icc 1 M, ((k / j : ℕ) : ℝ) := by
    refine Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, ?_⟩
    rw [Nat.div_one]
    exact Nat.cast_pos.mpr hk
  rw [hsum, mul_inv_cancel₀ hpos.ne']

/-- Whenever $k + m \le M$, we have $k < M + 1 - m$, so the heuristic weight Eq. (5) of tier
$m$ vanishes in round $k$. In particular, at round $k = 1$ with $M \ge 2$, the only active tier
$m = 1$ has zero weight. -/
theorem tierWeight_eq_zero_of_add_le {M k m : ℕ} (hkm : k + m ≤ M) :
    tierWeight M k m = 0 := by
  have hlt : k < M + 1 - m := by omega
  rw [tierWeight_def, Nat.div_eq_of_lt hlt, Nat.cast_zero, zero_div]

/-- Global asynchronous multi-tier aggregation Eq. (4) combining active intra-tier models
$w_{\mathrm{I}, m}^k$ ($k \bmod m = 0$) and the previous global model $w_{\mathrm{G}}^{k-1}$
($k \bmod m \neq 0$). -/
def globalAggr {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (M k : ℕ) (α : ℕ → ℝ) (wTier : ℕ → W) (wPrev : W) : W :=
  ∑ m ∈ Finset.Icc 1 M, if tierActive k m then α m • wTier m else α m • wPrev

/-- Definitional unfolding of `globalAggr`. -/
theorem globalAggr_def {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (M k : ℕ) (α : ℕ → ℝ) (wTier : ℕ → W) (wPrev : W) :
    globalAggr M k α wTier wPrev =
      ∑ m ∈ Finset.Icc 1 M, if tierActive k m then α m • wTier m else α m • wPrev := by rfl

/-- Exact equivalence with the indicator-split form in Eq. (4):
$w_{\mathrm{G}}^k = \sum_{m=1}^M \mathds{1}\{k \bmod m = 0\} \alpha_m w_{\mathrm{I}, m}
+ \sum_{m=1}^M (1 - \mathds{1}\{k \bmod m = 0\}) \alpha_m w_{\mathrm{G}}^{k-1}$. -/
theorem globalAggr_eq_split {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (M k : ℕ) (α : ℕ → ℝ) (wTier : ℕ → W) (wPrev : W) :
    globalAggr M k α wTier wPrev =
      (∑ m ∈ Finset.Icc 1 M, (if tierActive k m then (1 : ℝ) else 0) • (α m • wTier m)) +
      (∑ m ∈ Finset.Icc 1 M, (1 - if tierActive k m then (1 : ℝ) else 0) • (α m • wPrev)) := by
  rw [globalAggr_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : k % m = 0 <;> simp [tierActive_iff, h]

/-- If every active tier $m$ ($k \bmod m = 0$) has weight $\alpha_m = 0$ and total weights sum to
$1$, then global aggregation leaves $w_{\mathrm{G}}^{k-1}$ unchanged. -/
theorem globalAggr_eq_prev_of_active_weight_zero {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (M k : ℕ) (α : ℕ → ℝ) (wTier : ℕ → W) (wPrev : W)
    (hact : ∀ m ∈ Finset.Icc 1 M, tierActive k m → α m = 0)
    (hsum : ∑ m ∈ Finset.Icc 1 M, α m = 1) :
    globalAggr M k α wTier wPrev = wPrev := by
  have hterm :
      ∑ m ∈ Finset.Icc 1 M, (if tierActive k m then α m • wTier m else α m • wPrev) =
        ∑ m ∈ Finset.Icc 1 M, α m • wPrev := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    split_ifs with h
    · rw [hact m hm h, zero_smul, zero_smul]
    · rfl
  rw [globalAggr_def, hterm, ← Finset.sum_smul, hsum, one_smul]

/-! ### 3. Model Pruning and Weight Counts -/

/-- Tier pruning ratio Eq. (6): $\rho_{k, m} = M_p / M_{\mathrm{orig}}$. -/
def pruningRatio (Mp Morig : ℝ) : ℝ := Mp / Morig

/-- Definitional unfolding of `pruningRatio`. -/
theorem pruningRatio_def (Mp Morig : ℝ) : pruningRatio Mp Morig = Mp / Morig := by rfl

/-- Magnitude-change weight importance score Eq. (7):
$\hat{I}_{u, j} = |w_{u, j} - \hat{w}_{u, j}|$. -/
def weightImportance (w wHat : ℝ) : ℝ := |w - wHat|

/-- Definitional unfolding of `weightImportance`. -/
theorem weightImportance_def (w wHat : ℝ) : weightImportance w wHat = |w - wHat| := by rfl

/-- Pruned parameter count formula Eq. (8):
$W_{u, m} = \lceil (1 - \rho_{k, m}) W_{u, m, \mathrm{in}} \rceil
\lceil (1 - \rho_{k, m}) W_{u, m, \mathrm{out}} \rceil$. -/
def prunedParamCount (ρ Win Wout : ℝ) : ℕ :=
  Nat.ceil ((1 - ρ) * Win) * Nat.ceil ((1 - ρ) * Wout)

/-- Definitional unfolding of `prunedParamCount`. -/
theorem prunedParamCount_def (ρ Win Wout : ℝ) :
    prunedParamCount ρ Win Wout = Nat.ceil ((1 - ρ) * Win) * Nat.ceil ((1 - ρ) * Wout) := by rfl

/-- Hadamard product pruning mask Eq. (9):
$\widetilde{\boldsymbol{w}}_{k, m}^u = \boldsymbol{w}_{k, m}^u \odot \boldsymbol{m}_{k, m}^u$. -/
def applyPruningMask {ι : Type*} (w m : ι → ℝ) : ι → ℝ := fun j ↦ w j * m j

/-- Definitional unfolding of `applyPruningMask`. -/
theorem applyPruningMask_def {ι : Type*} (w m : ι → ℝ) :
    applyPruningMask w m = fun j ↦ w j * m j := by rfl

@[simp] theorem applyPruningMask_apply {ι : Type*} (w m : ι → ℝ) (j : ι) :
    applyPruningMask w m j = w j * m j := by rfl

/-- Effective number of weights after fully-connected layer pruning Eq. (10):
$W_{\rho_{k, m}} = W_{u, \mathrm{conv}} + (1 - \rho_{k, m}) W_{u, \mathrm{fully}}$. -/
def prunedWeightCount (Wconv Wfully ρ : ℝ) : ℝ := Wconv + (1 - ρ) * Wfully

/-- Definitional unfolding of `prunedWeightCount`. -/
theorem prunedWeightCount_def (Wconv Wfully ρ : ℝ) :
    prunedWeightCount Wconv Wfully ρ = Wconv + (1 - ρ) * Wfully := by rfl

/-- At $\rho = 0$ (no pruning), all convolutional and fully-connected weights remain active. -/
@[simp] theorem prunedWeightCount_zero (Wconv Wfully : ℝ) :
    prunedWeightCount Wconv Wfully 0 = Wconv + Wfully := by
  rw [prunedWeightCount_def, sub_zero, one_mul]

/-- At $\rho = 1$ (full FC pruning), only the convolutional weights remain. -/
@[simp] theorem prunedWeightCount_one (Wconv Wfully : ℝ) :
    prunedWeightCount Wconv Wfully 1 = Wconv := by
  rw [prunedWeightCount_def, sub_self, zero_mul, add_zero]

/-- For $\rho \le 1$, $W_{\mathrm{conv}} \ge 0$, and $W_{\mathrm{fully}} \ge 0$, the pruned weight
count is nonnegative. -/
theorem prunedWeightCount_nonneg {Wconv Wfully ρ : ℝ} (hconv : 0 ≤ Wconv) (hfully : 0 ≤ Wfully)
    (hρ : ρ ≤ 1) : 0 ≤ prunedWeightCount Wconv Wfully ρ := by
  rw [prunedWeightCount_def]
  exact add_nonneg hconv (mul_nonneg (sub_nonneg.mpr hρ) hfully)

/-! ### 4. Computation and Communication Latency and Joint Constraints -/

/-- Local computation latency Eq. (11):
$\tau_{u, k}^{\mathrm{cp}} = \zeta W_{\rho} c_u / f_u$. -/
def compLatency (ζ Wρ c f : ℝ) : ℝ := ζ * (Wρ * c / f)

/-- Definitional unfolding of `compLatency`. -/
theorem compLatency_def (ζ Wρ c f : ℝ) : compLatency ζ Wρ c f = ζ * (Wρ * c / f) := by rfl

/-- Shannon uplink transmission rate Eq. (12):
$R_{k, u}^{\mathrm{up}} = b_{k, m} B \log_2(1 + p g_{k, u} / N_0)$. -/
def uplinkRate (b B p g N0 : ℝ) : ℝ := b * B * Real.logb 2 (1 + p * g / N0)

/-- Definitional unfolding of `uplinkRate`. -/
theorem uplinkRate_def (b B p g N0 : ℝ) :
    uplinkRate b B p g N0 = b * B * Real.logb 2 (1 + p * g / N0) := by rfl

/-- Under positive bandwidth share $b > 0$, total bandwidth $B > 0$, transmit power $p > 0$,
channel gain $g > 0$, and noise power $N_0 > 0$, the Shannon uplink rate is strictly positive. -/
theorem uplinkRate_pos {b B p g N0 : ℝ} (hb : 0 < b) (hB : 0 < B) (hp : 0 < p) (hg : 0 < g)
    (hN0 : 0 < N0) : 0 < uplinkRate b B p g N0 := by
  rw [uplinkRate_def]
  have hsnr : 1 < 1 + p * g / N0 := lt_add_of_pos_right 1 (div_pos (mul_pos hp hg) hN0)
  have hlog : 0 < Real.logb 2 (1 + p * g / N0) := Real.logb_pos (by norm_num) hsnr
  exact mul_pos (mul_pos hb hB) hlog

/-- Quantized uplink payload size in bits Eq. (12): $Z = \hat{q} W_{\rho}$. -/
def payloadBits (qHat Wρ : ℝ) : ℝ := qHat * Wρ

/-- Definitional unfolding of `payloadBits`. -/
theorem payloadBits_def (qHat Wρ : ℝ) : payloadBits qHat Wρ = qHat * Wρ := by rfl

/-- Uplink communication latency Eq. (12): $\tau_{k, u}^{\mathrm{cm}} = Z / R$. -/
def commLatency (qHat Wρ R : ℝ) : ℝ := payloadBits qHat Wρ / R

/-- Definitional unfolding of `commLatency`. -/
theorem commLatency_def (qHat Wρ R : ℝ) : commLatency qHat Wρ R = (qHat * Wρ) / R := by rfl

/-- Unit per-weight computation plus communication latency $\zeta \frac{c_u}{f_u} +
\frac{\hat{q}}{R}$. -/
def unitWeightDelay (ζ qHat c f R : ℝ) : ℝ := ζ * (c / f) + qHat / R

/-- Definitional unfolding of `unitWeightDelay`. -/
theorem unitWeightDelay_def (ζ qHat c f R : ℝ) :
    unitWeightDelay ζ qHat c f R = ζ * (c / f) + qHat / R := by rfl

/-- Unit per-weight delay is strictly positive for positive parameters. -/
theorem unitWeightDelay_pos {ζ qHat c f R : ℝ} (hζ : 0 < ζ) (hq : 0 < qHat) (hc : 0 < c)
    (hf : 0 < f) (hR : 0 < R) : 0 < unitWeightDelay ζ qHat c f R :=
  add_pos (mul_pos hζ (div_pos hc hf)) (div_pos hq hR)

/-- Total per-round computation plus communication latency for user $u$ in tier $m$. -/
def totalLatency (ζ qHat Wconv Wfully ρ c f R : ℝ) : ℝ :=
  compLatency ζ (prunedWeightCount Wconv Wfully ρ) c f +
    commLatency qHat (prunedWeightCount Wconv Wfully ρ) R

/-- Definitional unfolding of `totalLatency`. -/
theorem totalLatency_def (ζ qHat Wconv Wfully ρ c f R : ℝ) :
    totalLatency ζ qHat Wconv Wfully ρ c f R =
      compLatency ζ (prunedWeightCount Wconv Wfully ρ) c f +
        commLatency qHat (prunedWeightCount Wconv Wfully ρ) R := by rfl

/-- Factoring the total latency into pruned weight count times unit per-weight delay,
connecting Eqs. (11)–(12) with Eq. (13b) and Eq. (20). -/
theorem totalLatency_eq_mul (ζ qHat Wconv Wfully ρ c f R : ℝ) :
    totalLatency ζ qHat Wconv Wfully ρ c f R =
      (Wconv + (1 - ρ) * Wfully) * unitWeightDelay ζ qHat c f R := by
  rw [totalLatency_def, compLatency_def, commLatency_def, prunedWeightCount_def,
    unitWeightDelay_def]
  ring

/-- Joint feasibility predicate (Eqs. (13b)–(13e)) for bandwidth allocation $b_{k, m}$ and tier
pruning ratios $\rho_{k, m}$ across $K$ rounds and $M$ tiers. Enforces $0 < b_{k, m}$ so that the
uplink rate $R_{k, u}^{\mathrm{up}}$ is strictly positive and `commLatency` avoids division by zero.
-/
def IsJointlyFeasible (K M : ℕ) (ΔT ζ qHat B p N0 : ℝ)
    (Wconv Wfully c f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b ρ : ℕ → ℕ → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M,
    totalLatency ζ qHat (Wconv m) (Wfully m) (ρ k m) (c m) (f m)
      (uplinkRate (b k m) B p (g k m) N0) ≤ (m : ℝ) * ΔT) ∧
  (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, b k m ≤ 1) ∧
  (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < b k m ∧ b k m ≤ 1) ∧
  (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 ≤ ρ k m ∧ ρ k m ≤ 1)

/-- Definitional unfolding of `IsJointlyFeasible`. -/
theorem isJointlyFeasible_def (K M : ℕ) (ΔT ζ qHat B p N0 : ℝ)
    (Wconv Wfully c f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b ρ : ℕ → ℕ → ℝ) :
    IsJointlyFeasible K M ΔT ζ qHat B p N0 Wconv Wfully c f g b ρ =
      ((∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M,
        totalLatency ζ qHat (Wconv m) (Wfully m) (ρ k m) (c m) (f m)
          (uplinkRate (b k m) B p (g k m) N0) ≤ (m : ℝ) * ΔT) ∧
      (∀ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 M, b k m ≤ 1) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 < b k m ∧ b k m ≤ 1) ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ m ∈ Finset.Icc 1 M, 0 ≤ ρ k m ∧ ρ k m ≤ 1)) := by rfl

attribute [nolint defsWithUnderscore]
  numTiers tierActive instDecidableTierActive broadcastTierActive empiricalLoss localUpdate
  intraTierAggr tierWeight globalAggr pruningRatio weightImportance prunedParamCount
  applyPruningMask prunedWeightCount compLatency uplinkRate payloadBits commLatency
  unitWeightDelay totalLatency IsJointlyFeasible

end Papers.arxiv_2408_01765
