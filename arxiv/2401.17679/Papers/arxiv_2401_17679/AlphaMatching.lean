module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
public import Papers.arxiv_2401_17679.MatchingFunction
public import Papers.arxiv_2401_17679.GeneralComparison
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Matching Synchronization and Brjuno Difference Series (Lemma 5.6)

Formalization of Section 5.3, Lemma 5.6 (`\label{l:matching}`,
`BCM.tex:1247-1321`) and its parameter-monotonicity consequences
(`BCM.tex:1333-1348`) of Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`) under standard Lean
axioms only:

1. **Synchronization State Machine `(A)`, `(B)`, `(C)`**:
   - Case `(R)` ($1/2 \le \alpha' < \alpha \le \phi(\alpha')$, $\alpha < g$): `SyncStateRA`,
     `SyncStateRB`, `SyncStateRC`, initial state `syncStateR_zero`, transitions
     `syncStateR_step_of_A`, `syncStateR_step_of_B`, `syncStateR_step_of_C`, and full orbit
     classification `syncStateR_spec`.
   - Case `(L)` ($\gamma < \alpha < \alpha' \le 1/2$): `SyncStateLA`, `SyncStateLB`, `SyncStateLC`,
     with the sharp $k = 0$ closed-endpoint behavior ($x_0 \in [1 - \alpha', 1 - \alpha]$) versus
     $k \ge 1$ half-open behavior ($x_k \in (1 - \alpha', 1 - \alpha]$).
2. **Lemma 5.6 Series Identities and Case `(L)` Boundary Counterexample**:
   - `brjunoFun_sub_eq_tsum_of_R` (with `summable_matchingTerm_R`),
   - `brjunoFun_sub_eq_tsum_of_L_sharp` (exact sharp Case `(L)` identity for all irrational $x$),
   - `brjunoFun_sub_eq_tsum_of_L`, `brjunoFun_sub_eq_tsum_of_L_rat`,
     `brjunoFun_sub_eq_tsum_of_L_half` (literal $(1-\alpha', 1-\alpha]$ sum when
     $x_0 \ne 1 - \alpha'$ or $\alpha' \in \mathbb{Q}$),
   - `not_lemma_5_6_L_literal`: explicit counterexample $\alpha' = (2 + (3 + g)^{-1})^{-1}$,
     $\alpha = 17/40$, $x = 1 - \alpha'$ where all $k \ge 0$ stay outside $(1 - \alpha', 1 -
     \alpha]$
     while $B_\alpha(x) - B_{\alpha'}(x) = h(1 - \alpha') > 0$.
3. **Weak and Strict `ENNReal` Inequalities for All $x \in \mathbb{R}$**:
   - `brjunoFun_le_of_R_nonneg`, `brjunoFun_le_of_R_nonpos`, `brjunoFun_le_of_L`,
   - `brjunoFun_lt_of_R_pos_visit`, `brjunoFun_lt_of_R_neg_visit`, `brjunoFun_lt_of_L_visit`.
-/

public section

open Filter Finset Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Private Orbit, Series, and Telescoping Helpers -/

section MatchingHelpers

private lemma irrational_one_sub {y : ℝ} (hy : Irrational y) : Irrational (1 - y) := by
  simpa [sub_eq_add_neg, add_comm] using hy.neg.add_intCast 1

private lemma ne_half_of_irrational {y : ℝ} (hy : Irrational y) : y ≠ 1 / 2 := fun h ↦ by
  have hnot : ¬ Irrational (1 / 2 : ℝ) := by simp
  rw [h] at hy
  exact hnot hy

private lemma irrational_of_brjunoFun_ne_top {α x : ℝ} (hfin : brjunoFun α x ≠ ⊤) :
    Irrational x := by
  by_contra hnot
  exact hfin (brjunoFun_of_not_irrational hnot)

private lemma brjunoFun_ne_top_iff_of_pos {α α' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hα'0 : 0 < α') (hα'1 : α' ≤ 1) (x : ℝ) :
    brjunoFun α x ≠ ⊤ ↔ brjunoFun α' x ≠ ⊤ :=
  (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα0 hα1 x).trans
    (brjunoFun_ne_top_iff_brjunoFun_one_ne_top_of_pos hα'0 hα'1 x).symm

private noncomputable def brjunoTerm (α x : ℝ) (j : ℕ) : ℝ :=
  alphaBeta α x j * Real.log (1 / alphaOrbit α x j)

private lemma brjunoTerm_nonneg {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (j : ℕ) : 0 ≤ brjunoTerm α x j := by
  refine mul_nonneg (alphaBeta_nonneg α x j) ?_
  have hpos := alphaOrbit_pos_of_irrational (α := α) hx j
  have hle := (alphaOrbit_le_alphaBar α x j).trans (alphaBar_le_one hα0 hα1)
  exact Real.log_nonneg ((one_le_div hpos).mpr hle)

private lemma summable_brjunoTerm_of_ne_top {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hfin : brjunoFun α x ≠ ⊤) : Summable (brjunoTerm α x) := by
  rw [brjunoFun_of_irrational hx] at hfin
  exact (ENNReal.summable_toReal hfin).congr fun j ↦
    ENNReal.toReal_ofReal (brjunoTerm_nonneg hα0 hα1 hx j)

private lemma toReal_brjunoFun_eq_tsum {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) :
    (brjunoFun α x).toReal = ∑' j : ℕ, brjunoTerm α x j := by
  rw [brjunoFun_of_irrational hx, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun j ↦ ENNReal.toReal_ofReal (brjunoTerm_nonneg hα0 hα1 hx j)

private lemma tendsto_sum_brjunoTerm {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hfin : brjunoFun α x ≠ ⊤) :
    Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, brjunoTerm α x j) atTop
      (𝓝 (brjunoFun α x).toReal) := by
  rw [toReal_brjunoFun_eq_tsum hα0 hα1 hx]
  exact (summable_brjunoTerm_of_ne_top hα0 hα1 hx hfin).hasSum.tendsto_sum_nat

private lemma summable_alphaBeta_mul_bound {α x : ℝ} (M : ℝ) (hα0 : 0 < α) (hαg : α ≤ goldenInv)
    (hx : Irrational x) {w : ℕ → ℝ} (hw : ∀ k : ℕ, |w k| ≤ M) :
    Summable (fun k : ℕ ↦ alphaBeta α x k * w k) := by
  rw [← summable_nat_add_iff 1]
  have hη0 : 0 ≤ alphaDecayEta α := (alphaDecayEta_pos α).le
  have hη1 : alphaDecayEta α < 1 :=
    alphaDecayEta_lt_one hα0 (hαg.trans_lt goldenInv_lt_one)
  have hg : Summable (fun k : ℕ ↦ (alphaBar α * M) * alphaDecayEta α ^ k) :=
    (summable_geometric_of_lt_one hη0 hη1).mul_left (alphaBar α * M)
  refine hg.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alphaBeta_nonneg α x (k + 1))]
  have hbeta := alphaBeta_le_alphaBar_mul_eta_pow hα0 hαg hx k
  calc alphaBeta α x (k + 1) * |w (k + 1)|
      ≤ (alphaBar α * alphaDecayEta α ^ k) * M :=
        mul_le_mul hbeta (hw (k + 1)) (abs_nonneg _)
          (mul_nonneg (alphaBar_pos α).le (pow_nonneg hη0 k))
    _ = (alphaBar α * M) * alphaDecayEta α ^ k := by ring

private lemma tendsto_eq_of_eq_or_succ_eq {P Q : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hP : Tendsto P atTop (𝓝 L₁)) (hQ : Tendsto Q atTop (𝓝 L₂))
    (hPQ : ∀ K : ℕ, P K = Q K ∨ P (K + 1) = Q (K + 1)) : L₁ = L₂ := by
  by_contra hne
  have hsub : Tendsto (fun K ↦ P K - Q K) atTop (𝓝 (L₁ - L₂)) := hP.sub hQ
  have hε : 0 < |L₁ - L₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub (|L₁ - L₂| / 2) hε
  have hne_of_le : ∀ K : ℕ, N ≤ K → P K ≠ Q K := fun K hKN heq ↦ by
    have hd := hN K hKN
    rw [Real.dist_eq, heq, sub_self, zero_sub, abs_neg] at hd
    linarith
  rcases hPQ N with h0 | h1
  · exact hne_of_le N le_rfl h0
  · exact hne_of_le (N + 1) (Nat.le_succ N) h1

private lemma matchingWeight_pair_diff {α α' x : ℝ} {k : ℕ}
    (hy0 : 1 / 2 < alphaOrbit α x k) (hy1 : alphaOrbit α x k < 1)
    (hx' : alphaOrbit α' x k = 1 - alphaOrbit α x k)
    (hβ : alphaBeta α' x k = alphaBeta α x k)
    (hx1 : alphaOrbit α x (k + 1) = (2 * alphaOrbit α x k - 1) / alphaOrbit α x k)
    (hx'1 : alphaOrbit α' x (k + 1) = (2 * alphaOrbit α x k - 1) / (1 - alphaOrbit α x k)) :
    (brjunoTerm α x k + brjunoTerm α x (k + 1)) -
        (brjunoTerm α' x k + brjunoTerm α' x (k + 1)) =
      alphaBeta α x k * matchingWeight (alphaOrbit α x k) := by
  set y : ℝ := alphaOrbit α x k
  have hinv1 : 1 / alphaOrbit α x (k + 1) = y / (2 * y - 1) := by rw [hx1, one_div_div]
  have hinv2 : 1 / alphaOrbit α' x (k + 1) = (1 - y) / (2 * y - 1) := by rw [hx'1, one_div_div]
  dsimp only [brjunoTerm]
  rw [alphaBeta_succ, alphaBeta_succ, hx', hβ, hinv1, hinv2, matchingWeight_eq_logs hy0 hy1]
  have hmul1 : y * ((2 * y - 1) / y) = 2 * y - 1 := mul_div_cancel₀ _ (by linarith)
  have hmul2 : (1 - y) * ((2 * y - 1) / (1 - y)) = 2 * y - 1 := mul_div_cancel₀ _ (by linarith)
  have h1 : alphaBeta α x k * y * Real.log (y / (2 * y - 1)) =
      alphaBeta α x k * (y * Real.log (y / (2 * y - 1))) := by ring
  have h2 : alphaBeta α x k * (1 - y) * Real.log ((1 - y) / (2 * y - 1)) =
      alphaBeta α x k * ((1 - y) * Real.log ((1 - y) / (2 * y - 1))) := by ring
  rw [h1, h2]
  ring

private lemma gaussMap_from_inv_diff_R {α α' x y : ℝ} {d : ℤ}
    (hα' : 1 / 2 ≤ α') (hα'α : α' < α) (hα1 : α < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hinv : x⁻¹ = y⁻¹ + d) :
    (alphaGaussMap α x < α' ∧ alphaGaussMap α' y = alphaGaussMap α x) ∨
      (alphaGaussMap α x ∈ Ico α' α ∧ alphaGaussMap α' y = 1 - alphaGaussMap α x) := by
  rw [alphaGaussMap_of_ne_zero hx, alphaGaussMap_of_ne_zero hy]
  set m : ℤ := ⌊x⁻¹ - α + 1⌋
  have hlo : (m : ℝ) ≤ x⁻¹ - α + 1 := Int.floor_le _
  have hhi : x⁻¹ - α + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hu_lo : α - 1 ≤ x⁻¹ - m := by linarith
  have hu_hi : x⁻¹ - m < α := by linarith
  by_cases hcut : x⁻¹ - m < α'
  · left
    have hfl' : ⌊y⁻¹ - α' + 1⌋ = m - d :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hv_eq : y⁻¹ - ((m - d : ℤ) : ℝ) = x⁻¹ - m := by push_cast; linarith
    have hlt : |x⁻¹ - m| < α' := by rw [abs_lt]; constructor <;> linarith
    rw [hfl', hv_eq]
    exact ⟨hlt, rfl⟩
  · push Not at hcut
    right
    have hpos : 0 < x⁻¹ - m := by linarith
    have habs : |x⁻¹ - m| = x⁻¹ - m := abs_of_nonneg hpos.le
    have hfl' : ⌊y⁻¹ - α' + 1⌋ = m - d + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hv1 : y⁻¹ - ((m - d + 1 : ℤ) : ℝ) = (x⁻¹ - m) - 1 := by push_cast; linarith
    have hneg : (x⁻¹ - m) - 1 < 0 := by linarith
    rw [hfl', hv1, abs_of_neg hneg, habs]
    exact ⟨⟨hcut, hu_hi⟩, by ring⟩

private lemma gaussMap_from_inv_diff_L {α α' x y : ℝ} {d : ℤ}
    (hα0 : 0 < α) (hαα' : α < α') (hα' : α' ≤ 1 / 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hinv : x⁻¹ = y⁻¹ + d) :
    (alphaGaussMap α x ≤ 1 - α' ∧ alphaGaussMap α' y = alphaGaussMap α x) ∨
      (alphaGaussMap α x ∈ Ioc (1 - α') (1 - α) ∧
        alphaGaussMap α' y = 1 - alphaGaussMap α x) := by
  rw [alphaGaussMap_of_ne_zero hx, alphaGaussMap_of_ne_zero hy]
  set m : ℤ := ⌊x⁻¹ - α + 1⌋
  have hlo : (m : ℝ) ≤ x⁻¹ - α + 1 := Int.floor_le _
  have hhi : x⁻¹ - α + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hu_lo : α - 1 ≤ x⁻¹ - m := by linarith
  have hu_hi : x⁻¹ - m < α := by linarith
  by_cases hcut : α' - 1 ≤ x⁻¹ - m
  · left
    have hfl' : ⌊y⁻¹ - α' + 1⌋ = m - d :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hv_eq : y⁻¹ - ((m - d : ℤ) : ℝ) = x⁻¹ - m := by push_cast; linarith
    have hle : |x⁻¹ - m| ≤ 1 - α' := by rw [abs_le]; constructor <;> linarith
    rw [hfl', hv_eq]
    exact ⟨hle, rfl⟩
  · push Not at hcut
    right
    have hneg : x⁻¹ - m < 0 := by linarith
    have habs : |x⁻¹ - m| = m - x⁻¹ := by rw [abs_of_neg hneg]; ring
    have hfl' : ⌊y⁻¹ - α' + 1⌋ = m - d - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hv_pos : 0 < y⁻¹ - ((m - d - 1 : ℤ) : ℝ) := by push_cast; linarith
    have hv_eq : |y⁻¹ - ((m - d - 1 : ℤ) : ℝ)| = 1 - |x⁻¹ - m| := by
      rw [abs_of_pos hv_pos, habs]; push_cast; linarith
    rw [hfl', hv_eq]
    exact ⟨⟨by rw [habs]; linarith, by rw [habs]; linarith⟩, rfl⟩

end MatchingHelpers

/-! ### Synchronization State Machine `(A)`, `(B)`, `(C)` for Case `(R)` -/

section SyncStateR

/-- Synchronization state `(A)` in Case `(R)`: $x_k < \alpha'$ and $x'_k = x_k$. -/
def SyncStateRA (α α' x : ℝ) (k : ℕ) : Prop :=
  alphaOrbit α x k < α' ∧ alphaOrbit α' x k = alphaOrbit α x k

theorem syncStateRA_def (α α' x : ℝ) (k : ℕ) :
    SyncStateRA α α' x k =
      (alphaOrbit α x k < α' ∧ alphaOrbit α' x k = alphaOrbit α x k) := by rfl

@[simp]
theorem syncStateRA_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateRA α α' x k ↔
      alphaOrbit α x k < α' ∧ alphaOrbit α' x k = alphaOrbit α x k := Iff.rfl

/-- Synchronization state `(B)` in Case `(R)`: $x_k \in [\alpha', \alpha)$ and
$x'_k = 1 - x_k$. -/
def SyncStateRB (α α' x : ℝ) (k : ℕ) : Prop :=
  alphaOrbit α x k ∈ Ico α' α ∧ alphaOrbit α' x k = 1 - alphaOrbit α x k

theorem syncStateRB_def (α α' x : ℝ) (k : ℕ) :
    SyncStateRB α α' x k =
      (alphaOrbit α x k ∈ Ico α' α ∧ alphaOrbit α' x k = 1 - alphaOrbit α x k) := by rfl

@[simp]
theorem syncStateRB_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateRB α α' x k ↔
      alphaOrbit α x k ∈ Ico α' α ∧ alphaOrbit α' x k = 1 - alphaOrbit α x k := Iff.rfl

/-- Synchronization state `(C)` in Case `(R)`: $x_k < \alpha'$ and
$x_k^{-1} - (x'_k)^{-1} = 1$. -/
def SyncStateRC (α α' x : ℝ) (k : ℕ) : Prop :=
  alphaOrbit α x k < α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1

theorem syncStateRC_def (α α' x : ℝ) (k : ℕ) :
    SyncStateRC α α' x k =
      (alphaOrbit α x k < α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1) := by rfl

@[simp]
theorem syncStateRC_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateRC α α' x k ↔
      alphaOrbit α x k < α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1 := Iff.rfl

theorem not_syncStateRA_and_RB {α α' x : ℝ} {k : ℕ}
    (hA : SyncStateRA α α' x k) (hB : SyncStateRB α α' x k) : False :=
  not_lt_of_ge hB.1.1 hA.1

theorem not_syncStateRA_and_RC {α α' x : ℝ} {k : ℕ}
    (hA : SyncStateRA α α' x k) (hC : SyncStateRC α α' x k) : False := by
  have h := hC.2; rw [hA.2, sub_self] at h; norm_num at h

theorem not_syncStateRB_and_RC {α α' x : ℝ} {k : ℕ}
    (hB : SyncStateRB α α' x k) (hC : SyncStateRC α α' x k) : False :=
  not_lt_of_ge hB.1.1 hC.1

/-- Initial step $k = 0$ in Case `(R)` (`BCM.tex:1284-1286`): `(x_0, x'_0)` starts in State `(A)`
or State `(B)`. -/
theorem syncStateR_zero {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α) (hα1 : α < 1) :
    SyncStateRA α α' x 0 ∨ SyncStateRB α α' x 0 := by
  rw [syncStateRA_iff, syncStateRB_iff, alphaOrbit_zero, alphaOrbit_zero,
    alphaMod_of_ge_half (hα'.trans hα'α.le), alphaMod_of_ge_half hα']
  set m : ℤ := ⌊x - α + 1⌋
  have hlo : (m : ℝ) ≤ x - α + 1 := Int.floor_le _
  have hhi : x - α + 1 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hcut : x - m < α'
  · left
    have hfl' : ⌊x - α' + 1⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hlt : |x - m| < α' := by rw [abs_lt]; constructor <;> linarith
    rw [hfl']
    exact ⟨hlt, rfl⟩
  · push Not at hcut
    right
    have hpos : 0 < x - m := by linarith
    have hfl' : ⌊x - α' + 1⌋ = m + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hneg : x - ((m + 1 : ℤ) : ℝ) < 0 := by push_cast; linarith
    rw [hfl', abs_of_pos hpos, abs_of_neg hneg]
    refine ⟨⟨hcut, by linarith⟩, ?_⟩
    push_cast; ring

/-- Transition `(A) -> (A) ∨ (B)` in Case `(R)` (`BCM.tex:1271`). -/
theorem syncStateR_step_of_A {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α) (hα1 : α < 1)
    (hx : Irrational x) {k : ℕ} (hA : SyncStateRA α α' x k) :
    SyncStateRA α α' x (k + 1) ∨ SyncStateRB α α' x (k + 1) := by
  have hx_ne : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hx'_ne : alphaOrbit α' x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hinv : (alphaOrbit α x k)⁻¹ = (alphaOrbit α' x k)⁻¹ + ((0 : ℤ) : ℝ) := by
    rw [hA.2, Int.cast_zero, add_zero]
  simpa only [alphaOrbit_succ, syncStateRA_iff, syncStateRB_iff] using
    gaussMap_from_inv_diff_R hα' hα'α hα1 hx_ne hx'_ne hinv

/-- Transition `(B) -> (C)` in Case `(R)` (`BCM.tex:1271-1274`) with product and reciprocal
identities. -/
theorem syncStateR_step_of_B {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) {k : ℕ}
    (hB : SyncStateRB α α' x k) :
    SyncStateRC α α' x (k + 1) ∧
      alphaOrbit α x (k + 1) = (2 * alphaOrbit α x k - 1) / alphaOrbit α x k ∧
      alphaOrbit α' x (k + 1) = (2 * alphaOrbit α x k - 1) / (1 - alphaOrbit α x k) ∧
      alphaOrbit α x k * alphaOrbit α x (k + 1) = 2 * alphaOrbit α x k - 1 ∧
      alphaOrbit α' x k * alphaOrbit α' x (k + 1) = 2 * alphaOrbit α x k - 1 := by
  set y : ℝ := alphaOrbit α x k
  have hy_gt_half : 1 / 2 < y :=
    lt_of_le_of_ne (hB.1.1.trans' hα')
      (Ne.symm (ne_half_of_irrational (irrational_alphaOrbit hx k)))
  have hy_lt_α : y < α := hB.1.2
  have hy_pos : 0 < y := by linarith
  have h1y_pos : 0 < 1 - y := by linarith [hαg.trans goldenInv_lt_one]
  have hα_prod : α * (1 + α) < 1 := by
    have hg_id : goldenInv * (1 + goldenInv) = 1 := by linear_combination goldenInv_sq
    nlinarith [hα', hα'α, hαg, goldenInv_pos]
  have hmul_y : y * y⁻¹ = 1 := mul_inv_cancel₀ hy_pos.ne'
  have hy_inv_gt : 1 + α < y⁻¹ := by nlinarith
  have hy_inv_lt : y⁻¹ < 2 := by nlinarith
  have hfl : ⌊y⁻¹ - α + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hx1_eq : alphaOrbit α x (k + 1) = (2 * y - 1) / y := by
    rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hy_pos.ne', hfl, Int.cast_ofNat,
      abs_of_neg (by linarith)]
    field_simp [hy_pos.ne']; ring
  have h1y_lo : (2 + α')⁻¹ < 1 - y := by
    rw [← one_sub_matchingPhi (by linarith)]
    linarith [hy_lt_α.trans_le hαφ]
  have hmul_1y : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y_pos.ne'
  have hmul_2a : (2 + α') * (2 + α')⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h1y_inv_lt : (1 - y)⁻¹ < 2 + α' := by nlinarith
  have h1y_inv_gt : 2 < (1 - y)⁻¹ := by nlinarith
  have hfl' : ⌊(1 - y)⁻¹ - α' + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hα'α, hαg, goldenInv_lt_one],
      by norm_num; linarith⟩
  have hx'1_eq : alphaOrbit α' x (k + 1) = (2 * y - 1) / (1 - y) := by
    rw [alphaOrbit_succ, hB.2, alphaGaussMap_of_ne_zero h1y_pos.ne', hfl', Int.cast_ofNat,
      abs_of_pos (by linarith)]
    field_simp [h1y_pos.ne']; ring
  have hx1_lt : alphaOrbit α x (k + 1) < α' := by
    rw [hx1_eq, div_lt_iff₀ hy_pos]
    have h2y_lt : 2 * y - 1 < y * (1 - α) := by nlinarith
    have h1α_le : 1 - α ≤ α' := by linarith [hα', hα'α]
    nlinarith
  have hinv_sub : (alphaOrbit α x (k + 1))⁻¹ - (alphaOrbit α' x (k + 1))⁻¹ = 1 := by
    have h2y_ne : 2 * y - 1 ≠ 0 := by linarith
    rw [hx1_eq, hx'1_eq, inv_div, inv_div, ← sub_div,
      show y - (1 - y) = 2 * y - 1 by ring, div_self h2y_ne]
  refine ⟨⟨hx1_lt, hinv_sub⟩, hx1_eq, hx'1_eq, ?_, ?_⟩
  · rw [hx1_eq, mul_div_cancel₀ _ hy_pos.ne']
  · rw [hB.2, hx'1_eq, mul_div_cancel₀ _ h1y_pos.ne']

/-- Transition `(C) -> (A) ∨ (B)` in Case `(R)` (`BCM.tex:1273-1275`). -/
theorem syncStateR_step_of_C {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α) (hα1 : α < 1)
    (hx : Irrational x) {k : ℕ} (hC : SyncStateRC α α' x k) :
    SyncStateRA α α' x (k + 1) ∨ SyncStateRB α α' x (k + 1) := by
  have hx_ne : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hx'_ne : alphaOrbit α' x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hinv : (alphaOrbit α x k)⁻¹ = (alphaOrbit α' x k)⁻¹ + ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one]; linarith [hC.2]
  simpa only [alphaOrbit_succ, syncStateRA_iff, syncStateRB_iff] using
    gaussMap_from_inv_diff_R hα' hα'α hα1 hx_ne hx'_ne hinv

/-- Two-step transition `(B) -> (A) ∨ (B)` at $k + 2$ in Case `(R)`. -/
theorem syncStateR_step_two_of_B {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) {k : ℕ}
    (hB : SyncStateRB α α' x k) :
    SyncStateRA α α' x (k + 2) ∨ SyncStateRB α α' x (k + 2) :=
  syncStateR_step_of_C hα' hα'α (hαg.trans goldenInv_lt_one) hx
    (syncStateR_step_of_B hα' hα'α hαφ hαg hx hB).1

/-- Full inductive classification of the Case `(R)` state machine for all $k \in \mathbb{N}$:
states `(A)`, `(B)`, `(C)` partition the orbit, `(B)` holds iff $x_k \in [\alpha', \alpha)$,
and $\beta_{k-1}(x) = \beta'_{k-1}(x)$ whenever `(A)` or `(B)` holds (`BCM.tex:1275-1317`). -/
theorem syncStateR_spec {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) (k : ℕ) :
    ((SyncStateRA α α' x k ∧ alphaBeta α x k = alphaBeta α' x k) ∨
      (SyncStateRB α α' x k ∧ alphaBeta α x k = alphaBeta α' x k) ∨
      (SyncStateRC α α' x k ∧ 1 ≤ k ∧ SyncStateRB α α' x (k - 1) ∧
        alphaBeta α x (k + 1) = alphaBeta α' x (k + 1))) ∧
      (SyncStateRB α α' x k ↔ alphaOrbit α x k ∈ Ico α' α) := by
  have hα1 : α < 1 := hαg.trans goldenInv_lt_one
  have hind : ∀ n : ℕ,
      (SyncStateRA α α' x n ∧ alphaBeta α x n = alphaBeta α' x n) ∨
      (SyncStateRB α α' x n ∧ alphaBeta α x n = alphaBeta α' x n) ∨
      (SyncStateRC α α' x n ∧ 1 ≤ n ∧ SyncStateRB α α' x (n - 1) ∧
        alphaBeta α x (n + 1) = alphaBeta α' x (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rcases syncStateR_zero hα' hα'α hα1 (x := x) with hA | hB
      · exact Or.inl ⟨hA, by simp⟩
      · exact Or.inr (Or.inl ⟨hB, by simp⟩)
    | succ n ih =>
      rcases ih with ⟨hA, hβ⟩ | ⟨hB, hβ⟩ | ⟨hC, _, _, hβ1⟩
      · have hβ1' : alphaBeta α x (n + 1) = alphaBeta α' x (n + 1) := by
          rw [alphaBeta_succ, alphaBeta_succ, hβ, hA.2]
        rcases syncStateR_step_of_A hα' hα'α hα1 hx hA with hA' | hB'
        · exact Or.inl ⟨hA', hβ1'⟩
        · exact Or.inr (Or.inl ⟨hB', hβ1'⟩)
      · obtain ⟨hC', _, _, hm1, hm2⟩ := syncStateR_step_of_B hα' hα'α hαφ hαg hx hB
        have hβ2 : alphaBeta α x (n + 2) = alphaBeta α' x (n + 2) := by
          rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_succ,
            mul_assoc, mul_assoc, hm1, hm2, hβ]
        exact Or.inr (Or.inr ⟨hC', Nat.le_add_left 1 n, by simpa using hB, hβ2⟩)
      · rcases syncStateR_step_of_C hα' hα'α hα1 hx hC with hA' | hB'
        · exact Or.inl ⟨hA', hβ1⟩
        · exact Or.inr (Or.inl ⟨hB', hβ1⟩)
  refine ⟨hind k, ⟨fun hB ↦ hB.1, fun hmem ↦ ?_⟩⟩
  rcases hind k with ⟨hA, _⟩ | ⟨hB, _⟩ | ⟨hC, _⟩
  · exact absurd hmem.1 (not_le_of_gt hA.1)
  · exact hB
  · exact absurd hmem.1 (not_le_of_gt hC.1)

theorem syncStateR_state_or {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) (k : ℕ) :
    SyncStateRA α α' x k ∨ SyncStateRB α α' x k ∨ SyncStateRC α α' x k := by
  rcases (syncStateR_spec hα' hα'α hαφ hαg hx k).1 with ⟨hA, _⟩ | ⟨hB, _⟩ | ⟨hC, _⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

theorem syncStateRB_iff_mem_Ico {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) (k : ℕ) :
    SyncStateRB α α' x k ↔ alphaOrbit α x k ∈ Ico α' α :=
  (syncStateR_spec hα' hα'α hαφ hαg hx k).2

theorem alphaBeta_eq_of_syncStateRA_or_RB {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x) {k : ℕ}
    (hk : SyncStateRA α α' x k ∨ SyncStateRB α α' x k) :
    alphaBeta α x k = alphaBeta α' x k := by
  rcases (syncStateR_spec hα' hα'α hαφ hαg hx k).1 with ⟨_, hβ⟩ | ⟨_, hβ⟩ | ⟨hC, _⟩
  · exact hβ
  · exact hβ
  · rcases hk with hA | hB
    · exact absurd hC (fun h ↦ not_syncStateRA_and_RC hA h)
    · exact absurd hC (fun h ↦ not_syncStateRB_and_RC hB h)

end SyncStateR

/-! ### Synchronization State Machine `(A)`, `(B)`, `(C)` for Case `(L)` -/

section SyncStateL

/-- Synchronization state `(A)` in Case `(L)`: $x'_k = x_k$, with $x_0 < 1 - \alpha'$ at $k = 0$
and $x_k \le 1 - \alpha'$ for $k \ge 1$. -/
def SyncStateLA (α α' x : ℝ) (k : ℕ) : Prop :=
  (if k = 0 then alphaOrbit α x k < 1 - α' else alphaOrbit α x k ≤ 1 - α') ∧
    alphaOrbit α' x k = alphaOrbit α x k

theorem syncStateLA_def (α α' x : ℝ) (k : ℕ) :
    SyncStateLA α α' x k =
      ((if k = 0 then alphaOrbit α x k < 1 - α' else alphaOrbit α x k ≤ 1 - α') ∧
        alphaOrbit α' x k = alphaOrbit α x k) := by rfl

@[simp]
theorem syncStateLA_zero_iff (α α' x : ℝ) :
    SyncStateLA α α' x 0 ↔
      alphaOrbit α x 0 < 1 - α' ∧ alphaOrbit α' x 0 = alphaOrbit α x 0 := by
  simp [syncStateLA_def]

@[simp]
theorem syncStateLA_succ_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateLA α α' x (k + 1) ↔
      alphaOrbit α x (k + 1) ≤ 1 - α' ∧ alphaOrbit α' x (k + 1) = alphaOrbit α x (k + 1) := by
  simp [syncStateLA_def]

/-- Synchronization state `(B)` in Case `(L)`: $x'_k = 1 - x_k$, with
$x_0 \in [1 - \alpha', 1 - \alpha]$ at $k = 0$ and $x_k \in (1 - \alpha', 1 - \alpha]$ for
$k \ge 1$. -/
def SyncStateLB (α α' x : ℝ) (k : ℕ) : Prop :=
  (if k = 0 then alphaOrbit α x k ∈ Icc (1 - α') (1 - α)
    else alphaOrbit α x k ∈ Ioc (1 - α') (1 - α)) ∧
    alphaOrbit α' x k = 1 - alphaOrbit α x k

theorem syncStateLB_def (α α' x : ℝ) (k : ℕ) :
    SyncStateLB α α' x k =
      ((if k = 0 then alphaOrbit α x k ∈ Icc (1 - α') (1 - α)
        else alphaOrbit α x k ∈ Ioc (1 - α') (1 - α)) ∧
        alphaOrbit α' x k = 1 - alphaOrbit α x k) := by rfl

@[simp]
theorem syncStateLB_zero_iff (α α' x : ℝ) :
    SyncStateLB α α' x 0 ↔
      alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) ∧
        alphaOrbit α' x 0 = 1 - alphaOrbit α x 0 := by
  simp [syncStateLB_def]

@[simp]
theorem syncStateLB_succ_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateLB α α' x (k + 1) ↔
      alphaOrbit α x (k + 1) ∈ Ioc (1 - α') (1 - α) ∧
        alphaOrbit α' x (k + 1) = 1 - alphaOrbit α x (k + 1) := by
  simp [syncStateLB_def]

/-- Synchronization state `(C)` in Case `(L)`: $x_k < 1 - \alpha'$ and
$x_k^{-1} - (x'_k)^{-1} = 1$. -/
def SyncStateLC (α α' x : ℝ) (k : ℕ) : Prop :=
  alphaOrbit α x k < 1 - α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1

theorem syncStateLC_def (α α' x : ℝ) (k : ℕ) :
    SyncStateLC α α' x k =
      (alphaOrbit α x k < 1 - α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1) := by rfl

@[simp]
theorem syncStateLC_iff (α α' x : ℝ) (k : ℕ) :
    SyncStateLC α α' x k ↔
      alphaOrbit α x k < 1 - α' ∧ (alphaOrbit α x k)⁻¹ - (alphaOrbit α' x k)⁻¹ = 1 := Iff.rfl

theorem not_syncStateLA_and_LB {α α' x : ℝ} {k : ℕ}
    (hA : SyncStateLA α α' x k) (hB : SyncStateLB α α' x k) : False := by
  cases k with
  | zero =>
    rw [syncStateLA_zero_iff] at hA
    rw [syncStateLB_zero_iff] at hB
    exact not_lt_of_ge hB.1.1 hA.1
  | succ k =>
    rw [syncStateLA_succ_iff] at hA
    rw [syncStateLB_succ_iff] at hB
    exact not_le_of_gt hB.1.1 hA.1

theorem not_syncStateLA_and_LC {α α' x : ℝ} {k : ℕ}
    (hA : SyncStateLA α α' x k) (hC : SyncStateLC α α' x k) : False := by
  have h := hC.2
  rw [hA.2, sub_self] at h
  norm_num at h

theorem not_syncStateLB_and_LC {α α' x : ℝ} {k : ℕ}
    (hB : SyncStateLB α α' x k) (hC : SyncStateLC α α' x k) : False := by
  cases k with
  | zero =>
    rw [syncStateLB_zero_iff] at hB
    exact not_lt_of_ge hB.1.1 hC.1
  | succ k =>
    rw [syncStateLB_succ_iff] at hB
    linarith [hB.1.1, hC.1]

/-- For $\alpha > \gamma$, we have $1 - \alpha < 1 - \gamma < \gamma^*$. -/
theorem one_sub_lt_gammaStar_of_silverInv_lt {α : ℝ} (hγα : silverInv < α) :
    1 - α < gammaStar :=
  (sub_lt_sub_left hγα 1).trans one_sub_silverInv_lt_gammaStar

/-- On $(1 - \alpha', 1 - \alpha]$ with $\gamma < \alpha < \alpha' \le 1/2$, the weight $h$ is
strictly positive. -/
theorem matchingWeight_pos_of_mem_Ioc_L {α α' y : ℝ} (hγα : silverInv < α)
    (hα' : α' ≤ 1 / 2) (hy : y ∈ Ioc (1 - α') (1 - α)) : 0 < matchingWeight y :=
  matchingWeight_pos_of_mem_Ioo (lt_of_le_of_lt (by linarith) hy.1)
    (hy.2.trans_lt (one_sub_lt_gammaStar_of_silverInv_lt hγα))

/-- On $[1 - \alpha', 1 - \alpha]$ with $\gamma < \alpha < \alpha' \le 1/2$, the weight $h$ is
nonnegative. -/
theorem matchingWeight_nonneg_of_mem_Icc_L {α α' y : ℝ} (hγα : silverInv < α)
    (hα' : α' ≤ 1 / 2) (hy : y ∈ Icc (1 - α') (1 - α)) : 0 ≤ matchingWeight y :=
  matchingWeight_nonneg_of_mem_Ico (by linarith [hy.1])
    (hy.2.trans (one_sub_lt_gammaStar_of_silverInv_lt hγα).le)

/-- Initial step $k = 0$ in Case `(L)`: `(x_0, x'_0)` is in State `(A)` (`x_0 < 1 - α'`) or
State `(B)` (`x_0 ∈ [1 - α', 1 - α]`), and $x'_0 = 1 - x_0$ holds iff
$x_0 \in [1 - \alpha', 1 - \alpha]$. -/
theorem syncStateL_zero {α α' x : ℝ} (hα0 : 0 < α) (hαα' : α < α') (hα' : α' ≤ 1 / 2) :
    SyncStateLA α α' x 0 ∨ SyncStateLB α α' x 0 := by
  rw [syncStateLA_zero_iff, syncStateLB_zero_iff, alphaOrbit_zero, alphaOrbit_zero,
    alphaMod_def, alphaMod_def, alphaBar_of_le_half (hαα'.le.trans hα'), alphaBar_of_le_half hα']
  have hsub1 : ∀ z : ℝ, z - (1 - α) + 1 = z + α := fun z ↦ by ring
  have hsub2 : ∀ z : ℝ, z - (1 - α') + 1 = z + α' := fun z ↦ by ring
  rw [hsub1, hsub2]
  set m : ℤ := ⌊x + α⌋
  have hlo : (m : ℝ) ≤ x + α := Int.floor_le _
  have hhi : x + α < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hcut : x - m < 1 - α'
  · left
    have hfl' : ⌊x + α'⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hlt : |x - m| < 1 - α' := by rw [abs_lt]; constructor <;> linarith
    rw [hfl']
    exact ⟨hlt, rfl⟩
  · push Not at hcut
    right
    have hpos : 0 < x - m := by linarith
    have hfl' : ⌊x + α'⌋ = m + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hneg : x - ((m + 1 : ℤ) : ℝ) < 0 := by push_cast; linarith
    rw [hfl', abs_of_pos hpos, abs_of_neg hneg]
    refine ⟨⟨hcut, by linarith⟩, ?_⟩
    push_cast; ring

theorem alphaOrbit_zero_eq_one_sub_iff_L {α α' x : ℝ} (hα0 : 0 < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) :
    alphaOrbit α' x 0 = 1 - alphaOrbit α x 0 ↔
      alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) := by
  constructor
  · intro heq
    rcases syncStateL_zero hα0 hαα' hα' (x := x) with hA | hB
    · rw [syncStateLA_zero_iff] at hA
      exact absurd (by linarith [hA.2, heq] : alphaOrbit α x 0 = 1 / 2)
        (ne_half_of_irrational (irrational_alphaOrbit hx 0))
    · exact ((syncStateLB_zero_iff α α' x).mp hB).1
  · intro hmem
    rcases syncStateL_zero hα0 hαα' hα' (x := x) with hA | hB
    · rw [syncStateLA_zero_iff] at hA
      exact absurd hmem.1 (not_le_of_gt hA.1)
    · exact ((syncStateLB_zero_iff α α' x).mp hB).2

/-- Transition `(A) -> (A) ∨ (B)` in Case `(L)`. -/
theorem syncStateL_step_of_A {α α' x : ℝ} (hα0 : 0 < α) (hαα' : α < α') (hα' : α' ≤ 1 / 2)
    (hx : Irrational x) {k : ℕ} (hA : SyncStateLA α α' x k) :
    SyncStateLA α α' x (k + 1) ∨ SyncStateLB α α' x (k + 1) := by
  have hx_ne : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hx'_ne : alphaOrbit α' x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hinv : (alphaOrbit α x k)⁻¹ = (alphaOrbit α' x k)⁻¹ + ((0 : ℤ) : ℝ) := by
    rw [hA.2, Int.cast_zero, add_zero]
  simpa only [alphaOrbit_succ, syncStateLA_succ_iff, syncStateLB_succ_iff] using
    gaussMap_from_inv_diff_L hα0 hαα' hα' hx_ne hx'_ne hinv

/-- Transition `(B) -> (C)` in Case `(L)` (`BCM.tex:1319`), including the closed boundary points
$x_0 = 1 - \alpha'$ and $x_k = 1 - \alpha$. -/
theorem syncStateL_step_of_B {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) {k : ℕ} (hB : SyncStateLB α α' x k) :
    SyncStateLC α α' x (k + 1) ∧
      alphaOrbit α x (k + 1) = (2 * alphaOrbit α x k - 1) / alphaOrbit α x k ∧
      alphaOrbit α' x (k + 1) = (2 * alphaOrbit α x k - 1) / (1 - alphaOrbit α x k) ∧
      alphaOrbit α x k * alphaOrbit α x (k + 1) = 2 * alphaOrbit α x k - 1 ∧
      alphaOrbit α' x k * alphaOrbit α' x (k + 1) = 2 * alphaOrbit α x k - 1 := by
  set y : ℝ := alphaOrbit α x k
  have hα0 : 0 < α := silverInv_pos.trans hγα
  have hy_mem : 1 - α' ≤ y ∧ y ≤ 1 - α := by
    cases k with
    | zero => exact ((syncStateLB_zero_iff α α' x).mp hB).1
    | succ k =>
      have h := ((syncStateLB_succ_iff α α' x k).mp hB).1
      exact ⟨h.1.le, h.2⟩
  have hy'_eq : alphaOrbit α' x k = 1 - y := by
    cases k with
    | zero => exact ((syncStateLB_zero_iff α α' x).mp hB).2
    | succ k => exact ((syncStateLB_succ_iff α α' x k).mp hB).2
  have hy_gt_half : 1 / 2 < y :=
    lt_of_le_of_ne (by linarith [hy_mem.1, hα'])
      (Ne.symm (ne_half_of_irrational (irrational_alphaOrbit hx k)))
  have hy_pos : 0 < y := by linarith
  have h1y_lo : α ≤ 1 - y := by linarith [hy_mem.2]
  have h1y_lt : 1 - y < 1 / 2 := by linarith [hy_gt_half]
  have h1y_pos : 0 < 1 - y := lt_of_lt_of_le hα0 h1y_lo
  have hmul_y : y * y⁻¹ = 1 := mul_inv_cancel₀ hy_pos.ne'
  have hα_prod : (1 - α) * (1 + α) < 1 := by nlinarith [sq_pos_of_pos hα0]
  have hy_inv_gt : 1 + α < y⁻¹ := by nlinarith [hy_mem.2]
  have hy_inv_lt : y⁻¹ < 2 := by nlinarith
  have hfl : ⌊y⁻¹ - α + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hx1_eq : alphaOrbit α x (k + 1) = (2 * y - 1) / y := by
    rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hy_pos.ne', hfl, Int.cast_ofNat,
      abs_of_neg (by linarith)]
    field_simp [hy_pos.ne']; ring
  have hmul_1y : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ h1y_pos.ne'
  have h1y_inv_gt : 2 < (1 - y)⁻¹ := by nlinarith
  have h1y_inv_lt : (1 - y)⁻¹ < 2 + α' := by
    have hγ_id : silverInv * (2 + silverInv) = 1 := by linear_combination silverInv_sq
    have hmul : 1 < α * (2 + α') := by nlinarith [hγα, hαα', silverInv_pos]
    nlinarith
  have hfl' : ⌊(1 - y)⁻¹ - α' + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hx'1_eq : alphaOrbit α' x (k + 1) = (2 * y - 1) / (1 - y) := by
    rw [alphaOrbit_succ, hy'_eq, alphaGaussMap_of_ne_zero h1y_pos.ne', hfl', Int.cast_ofNat,
      abs_of_pos (by linarith)]
    field_simp [h1y_pos.ne']; ring
  have hx1_lt : alphaOrbit α x (k + 1) < 1 - α' := by
    have h25 : 2 / 5 < α := two_fifths_lt_silverInv.trans hγα
    have hy1_lt_half : (2 * y - 1) / y < 1 / 2 := by
      rw [div_lt_iff₀ hy_pos]; linarith [hy_mem.2]
    rw [hx1_eq]; linarith
  have hinv_sub : (alphaOrbit α x (k + 1))⁻¹ - (alphaOrbit α' x (k + 1))⁻¹ = 1 := by
    have h2y_ne : 2 * y - 1 ≠ 0 := by linarith
    rw [hx1_eq, hx'1_eq, inv_div, inv_div, ← sub_div,
      show y - (1 - y) = 2 * y - 1 by ring, div_self h2y_ne]
  refine ⟨⟨hx1_lt, hinv_sub⟩, hx1_eq, hx'1_eq, ?_, ?_⟩
  · rw [hx1_eq, mul_div_cancel₀ _ hy_pos.ne']
  · rw [hy'_eq, hx'1_eq, mul_div_cancel₀ _ h1y_pos.ne']

/-- Transition `(C) -> (A) ∨ (B)` in Case `(L)`. -/
theorem syncStateL_step_of_C {α α' x : ℝ} (hα0 : 0 < α) (hαα' : α < α') (hα' : α' ≤ 1 / 2)
    (hx : Irrational x) {k : ℕ} (hC : SyncStateLC α α' x k) :
    SyncStateLA α α' x (k + 1) ∨ SyncStateLB α α' x (k + 1) := by
  have hx_ne : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hx'_ne : alphaOrbit α' x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
  have hinv : (alphaOrbit α x k)⁻¹ = (alphaOrbit α' x k)⁻¹ + ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one]; linarith [hC.2]
  simpa only [alphaOrbit_succ, syncStateLA_succ_iff, syncStateLB_succ_iff] using
    gaussMap_from_inv_diff_L hα0 hαα' hα' hx_ne hx'_ne hinv

/-- Two-step transition `(B) -> (A) ∨ (B)` at $k + 2$ in Case `(L)`. -/
theorem syncStateL_step_two_of_B {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) {k : ℕ} (hB : SyncStateLB α α' x k) :
    SyncStateLA α α' x (k + 2) ∨ SyncStateLB α α' x (k + 2) :=
  syncStateL_step_of_C (silverInv_pos.trans hγα) hαα' hα' hx
    (syncStateL_step_of_B hγα hαα' hα' hx hB).1

/-- Full inductive classification of the Case `(L)` state machine for all $k \in \mathbb{N}$:
states `(A)`, `(B)`, `(C)` partition the orbit, `(B)` holds at $k = 0$ iff
$x_0 \in [1 - \alpha', 1 - \alpha]$ and at $k + 1$ iff $x_{k+1} \in (1 - \alpha', 1 - \alpha]$,
and $\beta_{k-1}(x) = \beta'_{k-1}(x)$ whenever `(A)` or `(B)` holds. -/
theorem syncStateL_spec {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) (k : ℕ) :
    (SyncStateLA α α' x k ∧ alphaBeta α x k = alphaBeta α' x k) ∨
      (SyncStateLB α α' x k ∧ alphaBeta α x k = alphaBeta α' x k) ∨
      (SyncStateLC α α' x k ∧ 1 ≤ k ∧ SyncStateLB α α' x (k - 1) ∧
        alphaBeta α x (k + 1) = alphaBeta α' x (k + 1)) := by
  have hα0 : 0 < α := silverInv_pos.trans hγα
  induction k with
  | zero =>
    rcases syncStateL_zero hα0 hαα' hα' (x := x) with hA | hB
    · exact Or.inl ⟨hA, by simp⟩
    · exact Or.inr (Or.inl ⟨hB, by simp⟩)
  | succ n ih =>
    rcases ih with ⟨hA, hβ⟩ | ⟨hB, hβ⟩ | ⟨hC, _, _, hβ1⟩
    · have hβ1' : alphaBeta α x (n + 1) = alphaBeta α' x (n + 1) := by
        rw [alphaBeta_succ, alphaBeta_succ, hβ, hA.2]
      rcases syncStateL_step_of_A hα0 hαα' hα' hx hA with hA' | hB'
      · exact Or.inl ⟨hA', hβ1'⟩
      · exact Or.inr (Or.inl ⟨hB', hβ1'⟩)
    · obtain ⟨hC', _, _, hm1, hm2⟩ := syncStateL_step_of_B hγα hαα' hα' hx hB
      have hβ2 : alphaBeta α x (n + 2) = alphaBeta α' x (n + 2) := by
        rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_succ,
          mul_assoc, mul_assoc, hm1, hm2, hβ]
      exact Or.inr (Or.inr ⟨hC', Nat.le_add_left 1 n, by simpa using hB, hβ2⟩)
    · rcases syncStateL_step_of_C hα0 hαα' hα' hx hC with hA' | hB'
      · exact Or.inl ⟨hA', hβ1⟩
      · exact Or.inr (Or.inl ⟨hB', hβ1⟩)

theorem syncStateL_state_or {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) (k : ℕ) :
    SyncStateLA α α' x k ∨ SyncStateLB α α' x k ∨ SyncStateLC α α' x k := by
  rcases syncStateL_spec hγα hαα' hα' hx k with ⟨hA, _⟩ | ⟨hB, _⟩ | ⟨hC, _⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

theorem syncStateLB_zero_iff_mem_Icc {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) :
    SyncStateLB α α' x 0 ↔ alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) := by
  refine ⟨fun hB ↦ ((syncStateLB_zero_iff α α' x).mp hB).1, fun hmem ↦ ?_⟩
  rcases syncStateL_state_or hγα hαα' hα' hx 0 with hA | hB | hC
  · exact absurd hmem.1 (not_le_of_gt ((syncStateLA_zero_iff α α' x).mp hA).1)
  · exact hB
  · exact absurd hmem.1 (not_le_of_gt hC.1)

theorem syncStateLB_succ_iff_mem_Ioc {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) (k : ℕ) :
    SyncStateLB α α' x (k + 1) ↔ alphaOrbit α x (k + 1) ∈ Ioc (1 - α') (1 - α) := by
  refine ⟨fun hB ↦ ((syncStateLB_succ_iff α α' x k).mp hB).1, fun hmem ↦ ?_⟩
  rcases syncStateL_state_or hγα hαα' hα' hx (k + 1) with hA | hB | hC
  · exact absurd hmem.1 (not_lt_of_ge ((syncStateLA_succ_iff α α' x k).mp hA).1)
  · exact hB
  · exact absurd hmem.1 (not_lt_of_ge hC.1.le)

theorem syncStateLA_of_eq_one_sub_succ {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) {k : ℕ}
    (heq : alphaOrbit α x (k + 1) = 1 - α') :
    SyncStateLA α α' x (k + 1) ∧ alphaOrbit α' x (k + 1) = 1 - α' := by
  rcases syncStateL_state_or hγα hαα' hα' hx (k + 1) with hA | hB | hC
  · exact ⟨hA, by rw [hA.2, heq]⟩
  · exfalso; linarith [((syncStateLB_succ_iff α α' x k).mp hB).1.1]
  · exfalso; linarith [hC.1]

theorem alphaBeta_eq_of_syncStateLA_or_LB {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) {k : ℕ}
    (hk : SyncStateLA α α' x k ∨ SyncStateLB α α' x k) :
    alphaBeta α x k = alphaBeta α' x k := by
  rcases syncStateL_spec hγα hαα' hα' hx k with ⟨_, hβ⟩ | ⟨_, hβ⟩ | ⟨hC, _⟩
  · exact hβ
  · exact hβ
  · rcases hk with hA | hB
    · exact absurd hC (fun h ↦ not_syncStateLA_and_LC hA h)
    · exact absurd hC (fun h ↦ not_syncStateLB_and_LC hB h)

end SyncStateL

/-! ### Lemma 5.6: Difference Series and Case `(L)` Boundary -/

section Lemma56Series

theorem summable_matchingTerm_R {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαg : α ≤ goldenInv) (hx : Irrational x) :
    Summable (fun k : ℕ ↦ alphaBeta α x k *
      (if alphaOrbit α x k ∈ Ico α' α then matchingWeight (alphaOrbit α x k) else 0)) := by
  obtain ⟨M, hM, hMb⟩ := matchingWeight_bounded_on_Icc
  refine summable_alphaBeta_mul_bound M (by linarith) hαg hx fun k ↦ ?_
  split_ifs with hmem
  · exact hMb _ ⟨hα'.trans hmem.1, hmem.2.le.trans hαg⟩
  · simpa using hM.le

private lemma brjunoFun_sub_hasSum_of_sync {α α' x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hα'0 : 0 < α') (hα'1 : α' ≤ 1)
    (hx : Irrational x) (hfin : brjunoFun α x ≠ ⊤)
    (A B C : ℕ → Prop) (w : ℕ → ℝ)
    (hw_sum : Summable (fun k : ℕ ↦ alphaBeta α x k * w k))
    (h0 : A 0 ∨ B 0)
    (hA_step : ∀ k : ℕ, A k →
      alphaOrbit α' x k = alphaOrbit α x k ∧ w k = 0 ∧ (A (k + 1) ∨ B (k + 1)))
    (hB_step : ∀ k : ℕ, B k →
      1 / 2 < alphaOrbit α x k ∧ alphaOrbit α x k < 1 ∧
        alphaOrbit α' x k = 1 - alphaOrbit α x k ∧
        w k = matchingWeight (alphaOrbit α x k) ∧
        C (k + 1) ∧
        alphaOrbit α x (k + 1) = (2 * alphaOrbit α x k - 1) / alphaOrbit α x k ∧
        alphaOrbit α' x (k + 1) = (2 * alphaOrbit α x k - 1) / (1 - alphaOrbit α x k) ∧
        alphaOrbit α x k * alphaOrbit α x (k + 1) =
          alphaOrbit α' x k * alphaOrbit α' x (k + 1))
    (hC_step : ∀ k : ℕ, C k → w k = 0 ∧ (A (k + 1) ∨ B (k + 1))) :
    HasSum (fun k : ℕ ↦ alphaBeta α x k * w k)
      ((brjunoFun α x).toReal - (brjunoFun α' x).toReal) := by
  have hfin' : brjunoFun α' x ≠ ⊤ :=
    (brjunoFun_ne_top_iff_of_pos hα0 hα1 hα'0 hα'1 x).mp hfin
  let P : ℕ → ℝ := fun K ↦
    ∑ j ∈ Finset.range K, brjunoTerm α x j - ∑ j ∈ Finset.range K, brjunoTerm α' x j
  let Q : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.range K, alphaBeta α x k * w k
  have hind : ∀ K : ℕ,
      (A K ∧ P K = Q K ∧ alphaBeta α x K = alphaBeta α' x K) ∨
      (B K ∧ P K = Q K ∧ alphaBeta α x K = alphaBeta α' x K) ∨
      (C K ∧ P (K + 1) = Q (K + 1) ∧ alphaBeta α x (K + 1) = alphaBeta α' x (K + 1)) := by
    intro K
    induction K with
    | zero =>
      rcases h0 with hA0 | hB0
      · exact Or.inl ⟨hA0, by simp [P, Q], by simp⟩
      · exact Or.inr (Or.inl ⟨hB0, by simp [P, Q], by simp⟩)
    | succ k ih =>
      rcases ih with ⟨hAk, hPQ, hβ⟩ | ⟨hBk, hPQ, hβ⟩ | ⟨hCk, hPQ1, hβ1⟩
      · obtain ⟨hx'k, hwk, hnext⟩ := hA_step k hAk
        have hterm : brjunoTerm α x k = brjunoTerm α' x k := by
          dsimp only [brjunoTerm]; rw [hx'k, hβ]
        have hPQ1 : P (k + 1) = Q (k + 1) := by
          dsimp only [P, Q] at hPQ ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hwk,
            mul_zero, add_zero, hterm]
          linarith
        have hβ1 : alphaBeta α x (k + 1) = alphaBeta α' x (k + 1) := by
          rw [alphaBeta_succ, alphaBeta_succ, hβ, hx'k]
        rcases hnext with hA1 | hB1
        · exact Or.inl ⟨hA1, hPQ1, hβ1⟩
        · exact Or.inr (Or.inl ⟨hB1, hPQ1, hβ1⟩)
      · obtain ⟨hy0, hy1, hx'k, hwk, hCk1, hx1, hx'1, hprod⟩ := hB_step k hBk
        have hwk1 : w (k + 1) = 0 := (hC_step (k + 1) hCk1).1
        have hdiff := matchingWeight_pair_diff hy0 hy1 hx'k hβ.symm hx1 hx'1
        have hPQ2 : P (k + 2) = Q (k + 2) := by
          dsimp only [P, Q] at hPQ ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hwk, hwk1]
          linarith [hPQ, hdiff]
        have hβ2 : alphaBeta α x (k + 2) = alphaBeta α' x (k + 2) := by
          rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_succ, alphaBeta_succ,
            mul_assoc, mul_assoc, hprod, hβ]
        exact Or.inr (Or.inr ⟨hCk1, hPQ2, hβ2⟩)
      · rcases (hC_step k hCk).2 with hA1 | hB1
        · exact Or.inl ⟨hA1, hPQ1, hβ1⟩
        · exact Or.inr (Or.inl ⟨hB1, hPQ1, hβ1⟩)
  have hPQ : ∀ K : ℕ, P K = Q K ∨ P (K + 1) = Q (K + 1) := fun K ↦ by
    rcases hind K with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hP : Tendsto P atTop (𝓝 ((brjunoFun α x).toReal - (brjunoFun α' x).toReal)) :=
    (tendsto_sum_brjunoTerm hα0.le hα1 hx hfin).sub
      (tendsto_sum_brjunoTerm hα'0.le hα'1 hx hfin')
  have hQ : Tendsto Q atTop (𝓝 (∑' k : ℕ, alphaBeta α x k * w k)) := hw_sum.hasSum.tendsto_sum_nat
  have heq : (brjunoFun α x).toReal - (brjunoFun α' x).toReal =
      ∑' k : ℕ, alphaBeta α x k * w k := tendsto_eq_of_eq_or_succ_eq hP hQ hPQ
  rw [heq]
  exact hw_sum.hasSum

theorem brjunoFun_sub_hasSum_of_R {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x)
    (hfin : brjunoFun α x ≠ ⊤) :
    HasSum (fun k : ℕ ↦ alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ico α' α then matchingWeight (alphaOrbit α x k) else 0))
      ((brjunoFun α x).toReal - (brjunoFun α' x).toReal) := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := hαg.trans goldenInv_lt_one
  refine brjunoFun_sub_hasSum_of_sync hα0 hα1.le (by linarith) (hα'α.le.trans hα1.le) hx hfin
    (SyncStateRA α α' x) (SyncStateRB α α' x) (SyncStateRC α α' x)
    (fun k ↦ if alphaOrbit α x k ∈ Ico α' α then matchingWeight (alphaOrbit α x k) else 0)
    (summable_matchingTerm_R hα' hα'α hαg.le hx) (syncStateR_zero hα' hα'α hα1) ?_ ?_ ?_
  · intro k hA
    have hnot : alphaOrbit α x k ∉ Ico α' α := fun h ↦ not_lt_of_ge h.1 hA.1
    exact ⟨hA.2, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      syncStateR_step_of_A hα' hα'α hα1 hx hA⟩
  · intro k hB
    obtain ⟨hC1, hx1, hx'1, hm1, hm2⟩ := syncStateR_step_of_B hα' hα'α hαφ hαg hx hB
    exact ⟨lt_of_le_of_ne (hα'.trans hB.1.1)
        (Ne.symm (ne_half_of_irrational (irrational_alphaOrbit hx k))),
      hB.1.2.trans hα1, hB.2, ite_eq_left_iff.mpr fun h ↦ absurd hB.1 h,
      hC1, hx1, hx'1, hm1.trans hm2.symm⟩
  · intro k hC
    have hnot : alphaOrbit α x k ∉ Ico α' α := fun h ↦ not_lt_of_ge h.1 hC.1
    exact ⟨ite_eq_right_iff.mpr fun h ↦ absurd h hnot, syncStateR_step_of_C hα' hα'α hα1 hx hC⟩

/-- **Lemma 5.6 (`\label{l:matching}`, Case `(R)`, `BCM.tex:1253`)**: difference series identity
for $\frac{1}{2} \le \alpha' < \alpha \le \phi(\alpha')$, $\alpha < g$. -/
theorem brjunoFun_sub_eq_tsum_of_R {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hx : Irrational x)
    (hfin : brjunoFun α x ≠ ⊤) :
    (brjunoFun α x).toReal - (brjunoFun α' x).toReal =
      ∑' k : ℕ, alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ico α' α then matchingWeight (alphaOrbit α x k) else 0) :=
  (brjunoFun_sub_hasSum_of_R hα' hα'α hαφ hαg hx hfin).tsum_eq.symm

theorem summable_matchingTerm_L {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) :
    Summable (fun k : ℕ ↦ alphaBeta α x k *
      (if alphaOrbit α x k ∈ Ioc (1 - α') (1 - α) then
        matchingWeight (alphaOrbit α x k) else 0)) := by
  obtain ⟨M, hM, hMb⟩ := matchingWeight_bounded_on_Icc
  refine summable_alphaBeta_mul_bound M (silverInv_pos.trans hγα)
    (hαα'.le.trans (hα'.trans one_half_lt_goldenInv.le)) hx fun k ↦ ?_
  split_ifs with hmem
  · exact hMb _ ⟨by linarith [hα', hmem.1],
      hmem.2.trans ((one_sub_lt_gammaStar_of_silverInv_lt hγα).trans gammaStar_lt_goldenInv).le⟩
  · simpa using hM.le

theorem summable_matchingTerm_L_succ {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) :
    Summable (fun k : ℕ ↦ alphaBeta α x (k + 1) *
      (if alphaOrbit α x (k + 1) ∈ Ioc (1 - α') (1 - α) then
        matchingWeight (alphaOrbit α x (k + 1)) else 0)) :=
  (summable_nat_add_iff 1).mpr (summable_matchingTerm_L hγα hαα' hα' hx)

/-- **Lemma 5.6 (`\label{l:matching}`, sharp Case `(L)`, `BCM.tex:1253`)**: for all irrational
$x$ with $B_\alpha(x) < \infty$, the $k = 0$ term carries the closed interval
$[1 - \alpha', 1 - \alpha]$ while all $k \ge 1$ terms carry $(1 - \alpha', 1 - \alpha]$. -/
theorem brjunoFun_sub_eq_tsum_of_L_sharp {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) (hfin : brjunoFun α x ≠ ⊤) :
    (brjunoFun α x).toReal - (brjunoFun α' x).toReal =
      (if alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) then
          matchingWeight (alphaOrbit α x 0) else 0) +
        ∑' k : ℕ, alphaBeta α x (k + 1) *
          (if alphaOrbit α x (k + 1) ∈ Ioc (1 - α') (1 - α) then
            matchingWeight (alphaOrbit α x (k + 1)) else 0) := by
  have hα0 : 0 < α := silverInv_pos.trans hγα
  have hα1 : α ≤ 1 := hαα'.le.trans (hα'.trans (by norm_num))
  let w : ℕ → ℝ := fun k ↦
    if k = 0 then
      (if alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) then matchingWeight (alphaOrbit α x 0) else 0)
    else
      (if alphaOrbit α x k ∈ Ioc (1 - α') (1 - α) then matchingWeight (alphaOrbit α x k) else 0)
  have hsum_succ : Summable (fun k : ℕ ↦ alphaBeta α x (k + 1) * w (k + 1)) :=
    (summable_matchingTerm_L_succ hγα hαα' hα' hx).congr fun k ↦ by simp [w]
  have hsum : Summable (fun k : ℕ ↦ alphaBeta α x k * w k) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hhas : HasSum (fun k : ℕ ↦ alphaBeta α x k * w k)
      ((brjunoFun α x).toReal - (brjunoFun α' x).toReal) := by
    refine brjunoFun_sub_hasSum_of_sync hα0 hα1 (hα0.trans hαα') (hα'.trans (by norm_num)) hx hfin
      (SyncStateLA α α' x) (SyncStateLB α α' x) (SyncStateLC α α' x) w hsum
      (syncStateL_zero hα0 hαα' hα') ?_ ?_ ?_
    · intro k hA
      refine ⟨hA.2, ?_, syncStateL_step_of_A hα0 hαα' hα' hx hA⟩
      cases k with
      | zero =>
        have hnot : alphaOrbit α x 0 ∉ Icc (1 - α') (1 - α) :=
          fun h ↦ not_lt_of_ge h.1 ((syncStateLA_zero_iff α α' x).mp hA).1
        dsimp only [w]; split_ifs <;> first | contradiction | rfl
      | succ m =>
        have hnot : alphaOrbit α x (m + 1) ∉ Ioc (1 - α') (1 - α) :=
          fun h ↦ not_le_of_gt h.1 ((syncStateLA_succ_iff α α' x m).mp hA).1
        dsimp only [w]; split_ifs <;> first | contradiction | rfl
    · intro k hB
      have hy_mem : 1 - α' ≤ alphaOrbit α x k ∧ alphaOrbit α x k ≤ 1 - α := by
        cases k with
        | zero => exact ((syncStateLB_zero_iff α α' x).mp hB).1
        | succ m => exact ⟨((syncStateLB_succ_iff α α' x m).mp hB).1.1.le,
            ((syncStateLB_succ_iff α α' x m).mp hB).1.2⟩
      have hy'_eq : alphaOrbit α' x k = 1 - alphaOrbit α x k := by
        cases k with
        | zero => exact ((syncStateLB_zero_iff α α' x).mp hB).2
        | succ m => exact ((syncStateLB_succ_iff α α' x m).mp hB).2
      have hwm : w k = matchingWeight (alphaOrbit α x k) := by
        cases k with
        | zero =>
          have hmem := ((syncStateLB_zero_iff α α' x).mp hB).1
          dsimp only [w]; split_ifs <;> first | contradiction | rfl
        | succ m =>
          have hmem := ((syncStateLB_succ_iff α α' x m).mp hB).1
          dsimp only [w]; split_ifs <;> first | contradiction | rfl
      obtain ⟨hC1, hx1, hx'1, hm1, hm2⟩ := syncStateL_step_of_B hγα hαα' hα' hx hB
      exact ⟨lt_of_le_of_ne (by linarith [hα', hy_mem.1])
          (Ne.symm (ne_half_of_irrational (irrational_alphaOrbit hx k))),
        hy_mem.2.trans_lt (by linarith [hα0]), hy'_eq, hwm, hC1, hx1, hx'1, hm1.trans hm2.symm⟩
    · intro k hC
      refine ⟨?_, syncStateL_step_of_C hα0 hαα' hα' hx hC⟩
      cases k with
      | zero =>
        have hnot : alphaOrbit α x 0 ∉ Icc (1 - α') (1 - α) :=
          fun h ↦ not_lt_of_ge h.1 hC.1
        dsimp only [w]; split_ifs <;> first | contradiction | rfl
      | succ m =>
        have hnot : alphaOrbit α x (m + 1) ∉ Ioc (1 - α') (1 - α) :=
          fun h ↦ by linarith [h.1, hC.1]
        dsimp only [w]; split_ifs <;> first | contradiction | rfl
  rw [← hhas.tsum_eq, hsum.tsum_eq_zero_add, alphaBeta_zero, one_mul]
  simp only [w, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]

/-- **Lemma 5.6 (`\label{l:matching}`, Case `(L)`, `BCM.tex:1253`)**: literal `(1 - α', 1 - α]`
difference series whenever `alphaOrbit α x 0 ≠ 1 - α'`. -/
theorem brjunoFun_sub_eq_tsum_of_L {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hx : Irrational x) (hx0 : alphaOrbit α x 0 ≠ 1 - α')
    (hfin : brjunoFun α x ≠ ⊤) :
    (brjunoFun α x).toReal - (brjunoFun α' x).toReal =
      ∑' k : ℕ, alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ioc (1 - α') (1 - α) then
          matchingWeight (alphaOrbit α x k) else 0) := by
  rw [brjunoFun_sub_eq_tsum_of_L_sharp hγα hαα' hα' hx hfin,
    (summable_matchingTerm_L hγα hαα' hα' hx).tsum_eq_zero_add, alphaBeta_zero, one_mul]
  congr 1
  by_cases hmem : alphaOrbit α x 0 ∈ Ioc (1 - α') (1 - α)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hmem.1.le, hmem.2⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  · have hnot : alphaOrbit α x 0 ∉ Icc (1 - α') (1 - α) := fun h ↦
      hmem ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), h.2⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]

/-- Corollary of Lemma 5.6 Case `(L)` for rational $\alpha' = q \in \mathbb{Q}$. -/
theorem brjunoFun_sub_eq_tsum_of_L_rat {α : ℝ} (q : ℚ) (hγα : silverInv < α)
    (hαq : α < (q : ℝ)) (hq : (q : ℝ) ≤ 1 / 2) {x : ℝ} (hx : Irrational x)
    (hfin : brjunoFun α x ≠ ⊤) :
    (brjunoFun α x).toReal - (brjunoFun (q : ℝ) x).toReal =
      ∑' k : ℕ, alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ioc (1 - (q : ℝ)) (1 - α) then
          matchingWeight (alphaOrbit α x k) else 0) := by
  have hx0 : alphaOrbit α x 0 ≠ 1 - (q : ℝ) := fun heq ↦ by
    have hrat : 1 - (q : ℝ) = ((1 - q : ℚ) : ℝ) := by push_cast; ring
    have hq_irr : Irrational ((1 - q : ℚ) : ℝ) := by
      rw [← hrat, ← heq]
      exact irrational_alphaOrbit (α := α) hx 0
    exact Rat.not_irrational (1 - q) hq_irr
  exact brjunoFun_sub_eq_tsum_of_L hγα hαq hq hx hx0 hfin

/-- Corollary of Lemma 5.6 Case `(L)` at $\alpha' = 1/2$. -/
theorem brjunoFun_sub_eq_tsum_of_L_half {α x : ℝ} (hγα : silverInv < α)
    (hα : α < 1 / 2) (hx : Irrational x) (hfin : brjunoFun α x ≠ ⊤) :
    (brjunoFun α x).toReal - (brjunoFun (1 / 2) x).toReal =
      ∑' k : ℕ, alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ioc (1 / 2) (1 - α) then
          matchingWeight (alphaOrbit α x k) else 0) := by
  have h := brjunoFun_sub_eq_tsum_of_L_rat (1 / 2) hγα (by norm_num; exact hα)
    (by norm_num) hx hfin
  norm_num at h ⊢
  exact h

/-- Explicit boundary parameter $\alpha' = (2 + (3 + g)^{-1})^{-1} \in (17/40, 1/2)$. -/
noncomputable def matchingBoundaryAlpha' : ℝ := (2 + (3 + goldenInv)⁻¹)⁻¹

theorem matchingBoundaryAlpha'_def :
    matchingBoundaryAlpha' = (2 + (3 + goldenInv)⁻¹)⁻¹ := by rfl

/-- Explicit rational parameter $\alpha = 17/40 \in (\gamma, \alpha')$. -/
noncomputable def matchingBoundaryAlpha : ℝ := 17 / 40

theorem matchingBoundaryAlpha_def : matchingBoundaryAlpha = 17 / 40 := by rfl

/-- Explicit boundary point $x = 1 - \alpha'$ avoiding $(1 - \alpha', 1 - \alpha]$ for all
$k \ge 0$. -/
noncomputable def matchingBoundaryX : ℝ := 1 - matchingBoundaryAlpha'

theorem matchingBoundaryX_def : matchingBoundaryX = 1 - matchingBoundaryAlpha' := by rfl

private lemma matchingBoundaryAlpha'_bounds :
    3 / 7 < matchingBoundaryAlpha' ∧ matchingBoundaryAlpha' < 4 / 9 := by
  have hg0 : 0 < goldenInv := goldenInv_pos
  have hg1 : goldenInv < 1 := goldenInv_lt_one
  have hinv_lo : (1 / 4 : ℝ) < (3 + goldenInv)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (by linarith)]; linarith
  have hinv_hi : (3 + goldenInv)⁻¹ < 1 / 3 := by
    rw [one_div, inv_lt_inv₀ (by linarith) (by norm_num)]; linarith
  rw [matchingBoundaryAlpha'_def]
  constructor
  · rw [show (3 / 7 : ℝ) = (7 / 3)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num) (by linarith)]
    linarith
  · rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num, inv_lt_inv₀ (by linarith) (by norm_num)]
    linarith

private lemma silverInv_lt_matchingBoundaryAlpha : silverInv < matchingBoundaryAlpha := by
  rw [matchingBoundaryAlpha_def, silverInv_def]
  have hsq : (2 : ℝ) < (57 / 40 : ℝ) ^ 2 := by norm_num
  have hsqrt : Real.sqrt 2 < 57 / 40 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 57 / 40)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  linarith

private lemma matchingBoundaryX_irrational : Irrational matchingBoundaryX := by
  have hg : Irrational goldenInv := by
    rw [goldenInv_eq_goldenRatio_sub_one]
    simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)
  have h3g : Irrational (3 + goldenInv) := by simpa [add_comm] using hg.add_intCast 3
  have h2g : Irrational (2 + (3 + goldenInv)⁻¹) := by
    simpa [add_comm] using h3g.inv.add_intCast 2
  have hα' : Irrational matchingBoundaryAlpha' := by
    rw [matchingBoundaryAlpha'_def]; exact h2g.inv
  rw [matchingBoundaryX_def]
  exact irrational_one_sub hα'

private lemma matchingBoundary_orbit_zero :
    alphaOrbit matchingBoundaryAlpha matchingBoundaryX 0 = matchingBoundaryX := by
  have hα' := matchingBoundaryAlpha'_bounds
  have hα : matchingBoundaryAlpha = 17 / 40 := matchingBoundaryAlpha_def
  rw [alphaOrbit_zero]
  refine alphaMod_eq_self_of_lt_alphaBar
    (by linarith [silverInv_lt_matchingBoundaryAlpha, silverInv_pos])
    (by rw [hα]; norm_num) (by rw [matchingBoundaryX_def]; linarith [hα'.2]) ?_
  rw [alphaBar_of_le_half (by rw [hα]; norm_num), matchingBoundaryX_def, hα]
  linarith [hα'.1]

private lemma matchingBoundary_orbit_step1 :
    alphaOrbit matchingBoundaryAlpha matchingBoundaryX 1 = (4 + goldenInv)⁻¹ := by
  have hα' := matchingBoundaryAlpha'_bounds
  have hα : matchingBoundaryAlpha = 17 / 40 := matchingBoundaryAlpha_def
  have hx0 := matchingBoundary_orbit_zero
  have hx0_pos : 0 < matchingBoundaryX := by rw [matchingBoundaryX_def]; linarith [hα'.2]
  have h3g : 3 + goldenInv ≠ 0 := by linarith [goldenInv_pos]
  have h4g : 4 + goldenInv ≠ 0 := by linarith [goldenInv_pos]
  have h7g : 7 + 2 * goldenInv ≠ 0 := by linarith [goldenInv_pos]
  have hα'_eq : matchingBoundaryAlpha' = (3 + goldenInv) / (7 + 2 * goldenInv) := by
    rw [matchingBoundaryAlpha'_def, eq_div_iff h7g]
    have hne : 2 + (3 + goldenInv)⁻¹ ≠ 0 := by have := goldenInv_pos; positivity
    rw [inv_mul_eq_iff_eq_mul₀ hne]
    field_simp [h3g]
    ring
  have hX_eq : matchingBoundaryX = (4 + goldenInv) / (7 + 2 * goldenInv) := by
    rw [matchingBoundaryX_def, hα'_eq, one_sub_div h7g]
    ring
  have hinv_eq : matchingBoundaryX⁻¹ = (7 + 2 * goldenInv) / (4 + goldenInv) := by
    rw [hX_eq, inv_div]
  have hinv_gt_74 : 7 / 4 < matchingBoundaryX⁻¹ := by
    rw [show (7 / 4 : ℝ) = (4 / 7)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num) hx0_pos]
    rw [matchingBoundaryX_def]; linarith [hα'.1]
  have hinv_lt_95 : matchingBoundaryX⁻¹ < 9 / 5 := by
    rw [show (9 / 5 : ℝ) = (5 / 9)⁻¹ by norm_num, inv_lt_inv₀ hx0_pos (by norm_num)]
    rw [matchingBoundaryX_def]; linarith [hα'.2]
  have hfl : ⌊matchingBoundaryX⁻¹ - matchingBoundaryAlpha + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by rw [hα]; norm_num; linarith, by rw [hα]; norm_num; linarith⟩
  have hneg : matchingBoundaryX⁻¹ - 2 < 0 := by linarith
  rw [alphaOrbit_succ, hx0, alphaGaussMap_of_ne_zero hx0_pos.ne', hfl, Int.cast_ofNat,
    abs_of_neg hneg, neg_sub, hinv_eq]
  field_simp [h4g]
  ring

private lemma matchingBoundary_orbit_ge_two :
    ∀ k : ℕ, alphaOrbit matchingBoundaryAlpha matchingBoundaryX (k + 2) = goldenInv ^ 2 := by
  have hg0 := goldenInv_pos
  have hg1 := goldenInv_lt_one
  have hg_half := one_half_lt_goldenInv
  have hα : matchingBoundaryAlpha = 17 / 40 := matchingBoundaryAlpha_def
  have hinv_g2 : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    linear_combination (goldenInv + 1) * goldenInv_sq
  have hstep_g2 : alphaGaussMap matchingBoundaryAlpha (goldenInv ^ 2) = goldenInv ^ 2 := by
    have hg2_pos : 0 < goldenInv ^ 2 := pow_pos hg0 2
    rw [alphaGaussMap_of_ne_zero hg2_pos.ne', hinv_g2]
    have hfl : ⌊2 + goldenInv - matchingBoundaryAlpha + 1⌋ = 3 :=
      Int.floor_eq_iff.mpr ⟨by rw [hα]; norm_num; linarith, by rw [hα]; norm_num; linarith⟩
    have hneg : 2 + goldenInv - (3 : ℝ) < 0 := by linarith
    rw [hfl, Int.cast_ofNat, abs_of_neg hneg, neg_sub, goldenInv_sq]
    ring
  intro k
  induction k with
  | zero =>
    rw [zero_add, show (2 : ℕ) = 1 + 1 by rfl, alphaOrbit_succ, matchingBoundary_orbit_step1]
    have h1_pos : (0 : ℝ) < (4 + goldenInv)⁻¹ := inv_pos.mpr (by linarith)
    rw [alphaGaussMap_of_ne_zero h1_pos.ne', inv_inv]
    have hfl : ⌊4 + goldenInv - matchingBoundaryAlpha + 1⌋ = 5 :=
      Int.floor_eq_iff.mpr ⟨by rw [hα]; norm_num; linarith, by rw [hα]; norm_num; linarith⟩
    have hneg : 4 + goldenInv - (5 : ℝ) < 0 := by linarith
    rw [hfl, Int.cast_ofNat, abs_of_neg hneg, neg_sub, goldenInv_sq]
    ring
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by ring, alphaOrbit_succ, ih, hstep_g2]

private lemma matchingBoundary_brjunoFun_ne_top :
    brjunoFun matchingBoundaryAlpha matchingBoundaryX ≠ ⊤ := by
  have hsum : Summable (brjunoTerm matchingBoundaryAlpha matchingBoundaryX) := by
    rw [← summable_nat_add_iff 2]
    have hconst : ∀ k : ℕ,
        brjunoTerm matchingBoundaryAlpha matchingBoundaryX (k + 2) =
          (alphaBeta matchingBoundaryAlpha matchingBoundaryX 2 *
            Real.log (1 / goldenInv ^ 2)) * (goldenInv ^ 2) ^ k := by
      intro k
      dsimp only [brjunoTerm]
      rw [matchingBoundary_orbit_ge_two k]
      have hbeta : alphaBeta matchingBoundaryAlpha matchingBoundaryX (k + 2) =
          alphaBeta matchingBoundaryAlpha matchingBoundaryX 2 * (goldenInv ^ 2) ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show k + 1 + 2 = k + 2 + 1 by ring, alphaBeta_succ, ih,
            matchingBoundary_orbit_ge_two k, pow_succ]
          ring
      rw [hbeta]; ring
    simp_rw [hconst]
    exact (summable_geometric_of_lt_one (sq_nonneg _)
      (by rw [goldenInv_sq]; linarith [goldenInv_pos])).mul_left _
  rw [brjunoFun_of_irrational matchingBoundaryX_irrational]
  have hne : ∑' j : ℕ, ENNReal.ofReal
      (brjunoTerm matchingBoundaryAlpha matchingBoundaryX j) ≠ ⊤ := hsum.tsum_ofReal_ne_top
  simpa [brjunoTerm] using hne

/-- **Boundary Counterexample (`not_lemma_5_6_L_literal`)**: For
$\alpha' = (2 + (3 + g)^{-1})^{-1}$, $\alpha = 17/40$, and $x = 1 - \alpha'$, we have
$\gamma < \alpha < \alpha' < 1/2$ and $B_\alpha(x), B_{\alpha'}(x) < \infty$, yet
$x_k \notin (1 - \alpha', 1 - \alpha]$ for every $k \in \mathbb{N}$ while
$B_\alpha(x) - B_{\alpha'}(x) = h(1 - \alpha') > 0$, refuting the literal `(1 - α', 1 - α]`
formula in Lemma 5.6 Case `(L)` (`BCM.tex:1253, 1258`) when $x_0 = 1 - \alpha'$. -/
theorem not_lemma_5_6_L_literal :
    ∃ α α' x : ℝ, silverInv < α ∧ α < α' ∧ α' < 1 / 2 ∧
      Irrational x ∧ brjunoFun α x ≠ ⊤ ∧ brjunoFun α' x ≠ ⊤ ∧
      0 < (brjunoFun α x).toReal - (brjunoFun α' x).toReal ∧
      (∑' k : ℕ, alphaBeta α x k *
        (if alphaOrbit α x k ∈ Ioc (1 - α') (1 - α) then
          matchingWeight (alphaOrbit α x k) else 0)) = 0 := by
  have hα_pos : 0 < matchingBoundaryAlpha :=
    silverInv_pos.trans silverInv_lt_matchingBoundaryAlpha
  have hα_le1 : matchingBoundaryAlpha ≤ 1 := by rw [matchingBoundaryAlpha_def]; norm_num
  have hα'_pos : 0 < matchingBoundaryAlpha' := by linarith [matchingBoundaryAlpha'_bounds.1]
  have hα'_le1 : matchingBoundaryAlpha' ≤ 1 := by linarith [matchingBoundaryAlpha'_bounds.2]
  have hα'_lt : matchingBoundaryAlpha < matchingBoundaryAlpha' := by
    rw [matchingBoundaryAlpha_def]; linarith [matchingBoundaryAlpha'_bounds.1]
  have hα'_le : matchingBoundaryAlpha' ≤ 1 / 2 := by linarith [matchingBoundaryAlpha'_bounds.2]
  have hfin_α := matchingBoundary_brjunoFun_ne_top
  have hfin_α' : brjunoFun matchingBoundaryAlpha' matchingBoundaryX ≠ ⊤ :=
    (brjunoFun_ne_top_iff_of_pos hα_pos hα_le1 hα'_pos hα'_le1
      matchingBoundaryX).mp hfin_α
  have hx0 := matchingBoundary_orbit_zero
  have hnot : ∀ k : ℕ,
      alphaOrbit matchingBoundaryAlpha matchingBoundaryX k ∉
        Ioc (1 - matchingBoundaryAlpha') (1 - matchingBoundaryAlpha) := by
    intro k
    rcases k with _ | _ | k
    · rw [hx0, matchingBoundaryX_def]
      exact fun h ↦ lt_irrefl _ h.1
    · rw [matchingBoundary_orbit_step1]
      have h1 : (4 + goldenInv)⁻¹ < 1 / 4 := by
        rw [one_div, inv_lt_inv₀ (by linarith [goldenInv_pos]) (by norm_num)]
        linarith [goldenInv_pos]
      exact fun h ↦ by linarith [h.1, matchingBoundaryAlpha'_bounds.2]
    · rw [matchingBoundary_orbit_ge_two k, goldenInv_sq]
      exact fun h ↦ by linarith [h.1, one_half_lt_goldenInv, matchingBoundaryAlpha'_bounds.2]
  refine ⟨matchingBoundaryAlpha, matchingBoundaryAlpha', matchingBoundaryX,
    silverInv_lt_matchingBoundaryAlpha, hα'_lt, by linarith [matchingBoundaryAlpha'_bounds.2],
    matchingBoundaryX_irrational, hfin_α, hfin_α', ?_, ?_⟩
  · rw [brjunoFun_sub_eq_tsum_of_L_sharp silverInv_lt_matchingBoundaryAlpha hα'_lt hα'_le
      matchingBoundaryX_irrational hfin_α]
    have hmem0 : alphaOrbit matchingBoundaryAlpha matchingBoundaryX 0 ∈
        Icc (1 - matchingBoundaryAlpha') (1 - matchingBoundaryAlpha) := by
      rw [hx0, matchingBoundaryX_def]
      exact ⟨le_rfl, by linarith⟩
    have h0_eq : (if alphaOrbit matchingBoundaryAlpha matchingBoundaryX 0 ∈
          Icc (1 - matchingBoundaryAlpha') (1 - matchingBoundaryAlpha) then
        matchingWeight (alphaOrbit matchingBoundaryAlpha matchingBoundaryX 0) else 0) =
        matchingWeight matchingBoundaryX := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem0 h), hx0]
    have htail_zero : ∀ k : ℕ, alphaBeta matchingBoundaryAlpha matchingBoundaryX (k + 1) *
        (if alphaOrbit matchingBoundaryAlpha matchingBoundaryX (k + 1) ∈
            Ioc (1 - matchingBoundaryAlpha') (1 - matchingBoundaryAlpha) then
          matchingWeight (alphaOrbit matchingBoundaryAlpha matchingBoundaryX (k + 1)) else 0) =
        0 := fun k ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot (k + 1))), mul_zero]
    simp_rw [htail_zero]
    rw [tsum_zero, add_zero, h0_eq, matchingBoundaryX_def]
    refine matchingWeight_pos_of_mem_Ioo (by linarith [matchingBoundaryAlpha'_bounds.2]) ?_
    exact (sub_lt_sub_left (silverInv_lt_matchingBoundaryAlpha.trans hα'_lt) 1).trans
      one_sub_silverInv_lt_gammaStar
  · have hzero : ∀ k : ℕ, alphaBeta matchingBoundaryAlpha matchingBoundaryX k *
        (if alphaOrbit matchingBoundaryAlpha matchingBoundaryX k ∈
            Ioc (1 - matchingBoundaryAlpha') (1 - matchingBoundaryAlpha) then
          matchingWeight (alphaOrbit matchingBoundaryAlpha matchingBoundaryX k) else 0) =
        0 := fun k ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot k)), mul_zero]
    simp_rw [hzero]
    exact tsum_zero

end Lemma56Series

/-! ### Weak and Strict `ENNReal` Inequalities for All $x \in \mathbb{R}$ -/

section MonotonicityInequalities

/-- Weak monotonicity in Case `(R)` on $[1/2, \gamma^*]$ (`BCM.tex:1333`):
$B_{\alpha'}(x) \le B_\alpha(x)$ for all $x \in \mathbb{R}$. -/
theorem brjunoFun_le_of_R_nonneg {α α' : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαγ : α ≤ gammaStar) (x : ℝ) :
    brjunoFun α' x ≤ brjunoFun α x := by
  have hαg : α < goldenInv := hαγ.trans_lt gammaStar_lt_goldenInv
  have hα1 : α ≤ 1 := (hαg.trans goldenInv_lt_one).le
  by_cases hfin : brjunoFun α x = ⊤
  · rw [hfin]; exact le_top
  · have hx := irrational_of_brjunoFun_ne_top hfin
    have hfin' := (brjunoFun_ne_top_iff_of_pos (by linarith) hα1 (by linarith)
      (hα'α.le.trans hα1) x).mp hfin
    rw [← ENNReal.toReal_le_toReal hfin' hfin, ← sub_nonneg,
      brjunoFun_sub_eq_tsum_of_R hα' hα'α hαφ hαg hx hfin]
    refine tsum_nonneg fun k ↦ ?_
    split_ifs with hmem
    · exact mul_nonneg (alphaBeta_nonneg α x k)
        (matchingWeight_nonneg_of_mem_Ico (hα'.trans hmem.1) (hmem.2.le.trans hαγ))
    · exact (mul_zero (alphaBeta α x k)).ge

/-- Weak reverse monotonicity in Case `(R)` on $[\gamma^*, g)$ (`BCM.tex:322, 1333`):
$B_\alpha(x) \le B_{\alpha'}(x)$ for all $x \in \mathbb{R}$. -/
theorem brjunoFun_le_of_R_nonpos {α α' : ℝ} (hγα' : gammaStar ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (x : ℝ) :
    brjunoFun α x ≤ brjunoFun α' x := by
  have hα' : 1 / 2 ≤ α' := one_half_lt_gammaStar.le.trans hγα'
  have hα1_lt : α < 1 := hαg.trans goldenInv_lt_one
  by_cases hfin' : brjunoFun α' x = ⊤
  · rw [hfin']; exact le_top
  · have hx := irrational_of_brjunoFun_ne_top hfin'
    have hfin := (brjunoFun_ne_top_iff_of_pos (by linarith) (hα'α.le.trans hα1_lt.le)
      (by linarith) hα1_lt.le x).mp hfin'
    rw [← ENNReal.toReal_le_toReal hfin hfin', ← sub_nonpos,
      brjunoFun_sub_eq_tsum_of_R hα' hα'α hαφ hαg hx hfin]
    refine tsum_nonpos fun k ↦ ?_
    split_ifs with hmem
    · exact mul_nonpos_of_nonneg_of_nonpos (alphaBeta_nonneg α x k)
        (matchingWeight_nonpos_of_mem_Ico (hγα'.trans hmem.1) (hmem.2.trans hα1_lt))
    · exact (mul_zero (alphaBeta α x k)).le

/-- Weak monotonicity in Case `(L)` on $(\gamma, 1/2]$ (`BCM.tex:1334-1336`):
$B_{\alpha'}(x) \le B_\alpha(x)$ for all $x \in \mathbb{R}$. -/
theorem brjunoFun_le_of_L {α α' : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (x : ℝ) : brjunoFun α' x ≤ brjunoFun α x := by
  have hα0 : 0 < α := silverInv_pos.trans hγα
  have hα'1 : α' ≤ 1 := hα'.trans (by norm_num)
  by_cases hfin : brjunoFun α x = ⊤
  · rw [hfin]; exact le_top
  · have hx := irrational_of_brjunoFun_ne_top hfin
    have hfin' := (brjunoFun_ne_top_iff_of_pos hα0 (hαα'.le.trans hα'1) (hα0.trans hαα')
      hα'1 x).mp hfin
    rw [← ENNReal.toReal_le_toReal hfin' hfin, ← sub_nonneg,
      brjunoFun_sub_eq_tsum_of_L_sharp hγα hαα' hα' hx hfin]
    refine add_nonneg ?_ (tsum_nonneg fun k ↦ ?_)
    · split_ifs with hmem
      · exact matchingWeight_nonneg_of_mem_Icc_L hγα hα' hmem
      · exact le_rfl
    · split_ifs with hmem
      · exact mul_nonneg (alphaBeta_nonneg α x (k + 1))
          (matchingWeight_pos_of_mem_Ioc_L hγα hα' hmem).le
      · exact (mul_zero (alphaBeta α x (k + 1))).ge

/-- Strict monotonicity in Case `(R)` on $[1/2, \gamma^*]$ when the orbit visits
$(\alpha', \alpha)$ (`BCM.tex:1333`). -/
theorem brjunoFun_lt_of_R_pos_visit {α α' x : ℝ} (hα' : 1 / 2 ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαγ : α ≤ gammaStar) (hfin : brjunoFun α x ≠ ⊤)
    (hvisit : ∃ k : ℕ, alphaOrbit α x k ∈ Ioo α' α) :
    brjunoFun α' x < brjunoFun α x := by
  have hx := irrational_of_brjunoFun_ne_top hfin
  have hαg : α < goldenInv := hαγ.trans_lt gammaStar_lt_goldenInv
  have hα1 : α ≤ 1 := (hαg.trans goldenInv_lt_one).le
  have hfin' := (brjunoFun_ne_top_iff_of_pos (by linarith) hα1 (by linarith)
    (hα'α.le.trans hα1) x).mp hfin
  rw [← ENNReal.toReal_lt_toReal hfin' hfin, ← sub_pos,
    brjunoFun_sub_eq_tsum_of_R hα' hα'α hαφ hαg hx hfin]
  obtain ⟨k, hk⟩ := hvisit
  let f : ℕ → ℝ := fun j ↦ alphaBeta α x j *
    (if alphaOrbit α x j ∈ Ico α' α then matchingWeight (alphaOrbit α x j) else 0)
  have hf_sum : Summable f := summable_matchingTerm_R hα' hα'α hαg.le hx
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    dsimp only [f]; split_ifs with hmem
    · exact mul_nonneg (alphaBeta_nonneg α x j)
        (matchingWeight_nonneg_of_mem_Ico (hα'.trans hmem.1) (hmem.2.le.trans hαγ))
    · simp
  have hfk_pos : 0 < f k := by
    dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk.1.le, hk.2⟩ h)]
    exact mul_pos (alphaBeta_pos_of_orbit_ne_zero fun j _ ↦ (irrational_alphaOrbit hx j).ne_zero)
      (matchingWeight_pos_of_mem_Ioo (hα'.trans_lt hk.1) (hk.2.trans_le hαγ))
  exact lt_of_lt_of_le hfk_pos (hf_sum.le_tsum k fun j _ ↦ hf_nn j)

/-- Strict reverse monotonicity in Case `(R)` on $[\gamma^*, g)$ when the orbit visits
$(\alpha', \alpha)$ (`BCM.tex:1333`). -/
theorem brjunoFun_lt_of_R_neg_visit {α α' x : ℝ} (hγα' : gammaStar ≤ α') (hα'α : α' < α)
    (hαφ : α ≤ matchingPhi α') (hαg : α < goldenInv) (hfin' : brjunoFun α' x ≠ ⊤)
    (hvisit : ∃ k : ℕ, alphaOrbit α x k ∈ Ioo α' α) :
    brjunoFun α x < brjunoFun α' x := by
  have hx := irrational_of_brjunoFun_ne_top hfin'
  have hα' : 1 / 2 ≤ α' := one_half_lt_gammaStar.le.trans hγα'
  have hα1_lt : α < 1 := hαg.trans goldenInv_lt_one
  have hfin := (brjunoFun_ne_top_iff_of_pos (by linarith) (hα'α.le.trans hα1_lt.le)
    (by linarith) hα1_lt.le x).mp hfin'
  rw [← ENNReal.toReal_lt_toReal hfin hfin', ← sub_neg,
    brjunoFun_sub_eq_tsum_of_R hα' hα'α hαφ hαg hx hfin]
  obtain ⟨k, hk⟩ := hvisit
  let f : ℕ → ℝ := fun j ↦ -(alphaBeta α x j *
    (if alphaOrbit α x j ∈ Ico α' α then matchingWeight (alphaOrbit α x j) else 0))
  have hf_sum : Summable f := (summable_matchingTerm_R hα' hα'α hαg.le hx).neg
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    dsimp only [f]; split_ifs with hmem
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (alphaBeta_nonneg α x j)
        (matchingWeight_nonpos_of_mem_Ico (hγα'.trans hmem.1) (hmem.2.trans hα1_lt)))
    · simp
  have hfk_pos : 0 < f k := by
    dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk.1.le, hk.2⟩ h), neg_pos]
    exact mul_neg_of_pos_of_neg
      (alphaBeta_pos_of_orbit_ne_zero fun j _ ↦ (irrational_alphaOrbit hx j).ne_zero)
      (matchingWeight_neg_of_mem_Ioo (hγα'.trans_lt hk.1) (hk.2.trans hα1_lt))
  have hneg_sum : 0 < ∑' j : ℕ, f j :=
    lt_of_lt_of_le hfk_pos (hf_sum.le_tsum k fun j _ ↦ hf_nn j)
  simpa [f, tsum_neg] using hneg_sum

/-- Strict monotonicity in Case `(L)` on $(\gamma, 1/2]$ when the orbit visits
$(1 - \alpha', 1 - \alpha)$ (`BCM.tex:1334-1336`). -/
theorem brjunoFun_lt_of_L_visit {α α' x : ℝ} (hγα : silverInv < α) (hαα' : α < α')
    (hα' : α' ≤ 1 / 2) (hfin : brjunoFun α x ≠ ⊤)
    (hvisit : ∃ k : ℕ, alphaOrbit α x k ∈ Ioo (1 - α') (1 - α)) :
    brjunoFun α' x < brjunoFun α x := by
  have hx := irrational_of_brjunoFun_ne_top hfin
  have hα0 : 0 < α := silverInv_pos.trans hγα
  have hα'1 : α' ≤ 1 := hα'.trans (by norm_num)
  have hfin' := (brjunoFun_ne_top_iff_of_pos hα0 (hαα'.le.trans hα'1) (hα0.trans hαα')
    hα'1 x).mp hfin
  rw [← ENNReal.toReal_lt_toReal hfin' hfin, ← sub_pos,
    brjunoFun_sub_eq_tsum_of_L_sharp hγα hαα' hα' hx hfin]
  let f : ℕ → ℝ := fun j ↦ alphaBeta α x (j + 1) *
    (if alphaOrbit α x (j + 1) ∈ Ioc (1 - α') (1 - α) then
      matchingWeight (alphaOrbit α x (j + 1)) else 0)
  have hf_sum : Summable f := summable_matchingTerm_L_succ hγα hαα' hα' hx
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    dsimp only [f]; split_ifs with hmem
    · exact mul_nonneg (alphaBeta_nonneg α x (j + 1))
        (matchingWeight_pos_of_mem_Ioc_L hγα hα' hmem).le
    · simp
  have h0_nn : 0 ≤ if alphaOrbit α x 0 ∈ Icc (1 - α') (1 - α) then
      matchingWeight (alphaOrbit α x 0) else 0 := by
    split_ifs with hmem
    · exact matchingWeight_nonneg_of_mem_Icc_L hγα hα' hmem
    · exact le_rfl
  obtain ⟨k, hk⟩ := hvisit
  cases k with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk.1.le, hk.2.le⟩ h)]
    exact add_pos_of_pos_of_nonneg (matchingWeight_pos_of_mem_Ioc_L hγα hα' ⟨hk.1, hk.2.le⟩)
      (tsum_nonneg hf_nn)
  | succ m =>
    have hfk_pos : 0 < f m := by
      dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk.1, hk.2.le⟩ h)]
      exact mul_pos (alphaBeta_pos_of_orbit_ne_zero fun j _ ↦ (irrational_alphaOrbit hx j).ne_zero)
        (matchingWeight_pos_of_mem_Ioc_L hγα hα' ⟨hk.1, hk.2.le⟩)
    exact add_pos_of_nonneg_of_pos h0_nn
      (lt_of_lt_of_le hfk_pos (hf_sum.le_tsum m fun j _ ↦ hf_nn j))

end MonotonicityInequalities

end Papers.arxiv_2401_17679
