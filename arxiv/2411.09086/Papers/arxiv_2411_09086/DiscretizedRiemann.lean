module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Sigma
public import Papers.arxiv_2411_09086.GeneralizedRiemann
public import Papers.arxiv_2411_09086.MovingJump

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discretized Riemann Solution and Rarefaction Sub-Splitting

The discretized generalized Riemann solution (dgRS), compression collapse horizon, rarefaction
sub-splitting by the local flow group property, strict characteristic monotonicity across
sub-levels, and characteristic-bracketed jump speeds from Section 3.2 of Manas Bhatnagar and
Robin Young, *Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`),
formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `grpCollapseHorizon`, `grpCollapseHorizon_pos`, `grpCollapseHorizon_le_simpleWaveCenterTime`,
  `IsRarefactionSubSplit`, `exists_rarefactionSubSplit`, `rarefactionSubSplit_sum_abs_cube_le`.
* `dgRSSubLevel`, `dgRSSubLevel_eq_simpleCurve_sum`, `dgRSSubLevel_succ_eq_simpleCurve`,
  `strictMono_eigenval_dgRSSubLevel`, `dgRSIndexOrderIso`, `dgRSFlatSpeed`,
  `strictMono_dgRSFlatSpeed_iff`, `dgRSFlatLevel`, `dgRSApprox`, `IsDiscretizedGRPSolution`,
  `exists_discretizedGRPSolution`, `exists_characteristic_bracketed_dgRSSpeeds`.

## Source correspondence

* Compression collapse horizon and rarefaction sub-splitting (`\eqref{zki}`):
  `grpCollapseHorizon`, `grpCollapseHorizon_pos`, `IsRarefactionSubSplit`,
  `exists_rarefactionSubSplit`, `rarefactionSubSplit_sum_abs_cube_le`, `dgRSSubLevel`,
  `dgRSSubLevel_succ_eq_simpleCurve`, `strictMono_eigenval_dgRSSubLevel`.
* Discretized Riemann solution and characteristic-bracketed jump speeds:
  `dgRSApprox`, `IsDiscretizedGRPSolution`, `exists_discretizedGRPSolution`,
  `exists_characteristic_bracketed_dgRSSpeeds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped ENNReal NNReal

/-! ### Discretized Riemann Solution and Rarefaction Sub-Splitting -/

section DiscretizedRiemannSolution

variable {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)

/-- Positive compression-collapse horizon $t_\# > 0$. -/
noncomputable def grpCollapseHorizon (L : ConservationLaw N) (w : Fin N → ℝ)
    (uChain : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  let S := Finset.univ.filter fun k : Fin N ↦
    0 < w k ∧ L.eigenval k (uChain k.succ) < L.eigenval k (uChain k.castSucc)
  if hS : S.Nonempty then
    S.inf' hS fun k ↦ simpleWaveCenterTime L k (uChain k.castSucc) (uChain k.succ) (w k)
  else 1

theorem grpCollapseHorizon_pos (L : ConservationLaw N) (w : Fin N → ℝ)
    (uChain : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) : 0 < grpCollapseHorizon L w uChain := by
  dsimp only [grpCollapseHorizon]; split_ifs with hS
  · refine (Finset.lt_inf'_iff _).mpr fun k hk ↦ ?_
    rw [simpleWaveCenterTime_def]
    exact div_pos (Finset.mem_filter.mp hk).2.1 (sub_pos.mpr (Finset.mem_filter.mp hk).2.2)
  · exact zero_lt_one

theorem grpCollapseHorizon_le_simpleWaveCenterTime (L : ConservationLaw N) (w : Fin N → ℝ)
    (uChain : Fin (N + 1) → EuclideanSpace ℝ (Fin N)) {k : Fin N} (hwk : 0 < w k)
    (hlt : L.eigenval k (uChain k.succ) < L.eigenval k (uChain k.castSucc)) :
    grpCollapseHorizon L w uChain ≤
      simpleWaveCenterTime L k (uChain k.castSucc) (uChain k.succ) (w k) := by
  have hk : k ∈ Finset.univ.filter (fun j : Fin N ↦
      0 < w j ∧ L.eigenval j (uChain j.succ) < L.eigenval j (uChain j.castSucc)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk, hlt⟩
  dsimp only [grpCollapseHorizon]; split_ifs with hS
  · exact Finset.inf'_le _ hk
  · exact absurd ⟨k, hk⟩ hS

/-- Admissible rarefaction sub-splitting at maximum step threshold $\eta > 0$. -/
@[expose] def IsRarefactionSubSplit (L : ConservationLaw N) (ζ : Fin N → ℝ) (η : ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) : Prop :=
  (∀ k : Fin N, 0 < M k) ∧ (∀ k : Fin N, ¬(L.IsGenuinelyNonlinear k ∧ η < ζ k) → M k = 1) ∧
  (∀ k : Fin N, ∑ i : Fin (M k), subStrength k i = ζ k) ∧
  (∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k →
    ∀ i : Fin (M k), 0 < subStrength k i ∧ (η < ζ k → subStrength k i ≤ η))

/-- Existence of a uniform `IsRarefactionSubSplit` for any $\zeta$ and $\eta > 0$. -/
theorem exists_rarefactionSubSplit (L : ConservationLaw N) (ζ : Fin N → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ),
      IsRarefactionSubSplit L ζ η M subStrength := by
  classical
  let M : Fin N → ℕ := fun k ↦ if L.IsGenuinelyNonlinear k ∧ η < ζ k then ⌈ζ k / η⌉₊ else 1
  have hM_pos : ∀ k : Fin N, 0 < M k := fun k ↦ by
    dsimp only [M]; split_ifs with hk
    · exact Nat.ceil_pos.mpr (div_pos (hη.trans hk.2) hη)
    · exact Nat.one_pos
  refine ⟨M, fun k _ ↦ ζ k / (M k : ℝ), hM_pos, fun k hk ↦ by simp [M, hk], fun k ↦ ?_,
    fun k hgnl hζ_pos _ ↦ ⟨div_pos hζ_pos (Nat.cast_pos.mpr (hM_pos k)), fun hζ ↦ ?_⟩⟩
  · simp [mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := ℝ)).mpr (hM_pos k).ne')]
  · have hM_eq : M k = ⌈ζ k / η⌉₊ := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgnl, hζ⟩ h
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hM_pos k)), hM_eq, mul_comm]
    exact (div_le_iff₀ hη).mp (Nat.le_ceil (ζ k / η))

/-- Cubic sub-step sum bound $\sum_{i=1}^{M_k} |\zeta_k^{(i)}|^3 \le \eta^2 |\zeta_k|$ for any
sub-split rarefaction ($\zeta_k \ge 0$ on GNL) or weak wave ($|\zeta_k| \le \eta$). -/
theorem rarefactionSubSplit_sum_abs_cube_le {ζ : Fin N → ℝ} {η : ℝ} (hη : 0 < η)
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    (hsplit : IsRarefactionSubSplit L ζ η M subStrength) {k : Fin N}
    (hk : (L.IsGenuinelyNonlinear k ∧ 0 ≤ ζ k) ∨ |ζ k| ≤ η) :
    ∑ i : Fin (M k), |subStrength k i| ^ 3 ≤ η ^ 2 * |ζ k| := by
  by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
  · have hpos : ∀ i : Fin (M k), 0 < subStrength k i := fun i ↦ (hsplit.2.2.2 k hrar.1 hrar.2 i).1
    have hle_η : ∀ i : Fin (M k), subStrength k i ≤ η := fun i ↦ by
      by_cases hgt : η < ζ k
      · exact (hsplit.2.2.2 k hrar.1 hrar.2 i).2 hgt
      · linarith [Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i), hsplit.2.2.1 k]
    calc ∑ i : Fin (M k), |subStrength k i| ^ 3
        ≤ ∑ i : Fin (M k), η ^ 2 * subStrength k i := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_of_pos (hpos i), pow_succ _ 2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos i).le (hle_η i) 2) (hpos i).le
      _ = η ^ 2 * ∑ i : Fin (M k), subStrength k i := (Finset.mul_sum _ _ _).symm
      _ = η ^ 2 * |ζ k| := by rw [hsplit.2.2.1 k, abs_of_pos hrar.2]
  · have hle_abs : |ζ k| ≤ η := by
      rcases hk with ⟨hgnl, h0⟩ | habs
      · simpa [le_antisymm (not_lt.mp fun hp ↦ hrar ⟨hgnl, hp⟩) h0] using hη.le
      · exact habs
    have hM1 : M k = 1 := hsplit.2.1 k fun ⟨h1, h2⟩ ↦ hrar ⟨h1, hη.trans h2⟩
    let e : Fin 1 ≃ Fin (M k) := finCongr hM1.symm
    have hs0 : subStrength k (e 0) = ζ k := by
      have hsum := hsplit.2.2.1 k; rwa [← Equiv.sum_comp e, Fin.sum_univ_one] at hsum
    rw [← Equiv.sum_comp e, Fin.sum_univ_one, hs0, pow_succ |ζ k| 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (ζ k)) hle_abs 2)
      (abs_nonneg (ζ k))

/-- Intermediate sub-levels $u_k^{(i)}$ ($0 \le i \le M_k$) of the $k$-th family in the dgRS. -/
noncomputable def dgRSSubLevel (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N)
    (i : Fin (M k + 1)) : EuclideanSpace ℝ (Fin N) :=
  if i.val = 0 then grpChain W w uL ζ k.castSucc
  else if i.val = M k then grpChain W w uL ζ k.succ
  else W.simpleCurve k (grpChain W w uL ζ k.castSucc)
    (∑ j : Fin (M k), if j.val < i.val then subStrength k j else 0)

@[simp] theorem dgRSSubLevel_zero (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N) :
    dgRSSubLevel W w uL ζ M subStrength k 0 = grpChain W w uL ζ k.castSucc := by
  rw [dgRSSubLevel]; simp

theorem dgRSSubLevel_last (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    {M : Fin N → ℕ} (hM : ∀ k, 0 < M k) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N) :
    dgRSSubLevel W w uL ζ M subStrength k (Fin.last (M k)) = grpChain W w uL ζ k.succ := by
  simp [dgRSSubLevel, (hM k).ne']

/-- Cumulative simple-curve representation of `dgRSSubLevel` on rarefactions ($\zeta_k > 0$). -/
theorem dgRSSubLevel_eq_simpleCurve_sum {w : Fin N → ℝ} {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    (hsum : ∀ k, ∑ j : Fin (M k), subStrength k j = ζ k) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) (hζ_pos : 0 < ζ k)
    (hζ_dom : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc)) (i : Fin (M k + 1)) :
    dgRSSubLevel W w uL ζ M subStrength k i =
      W.simpleCurve k (grpChain W w uL ζ k.castSucc)
        (∑ j : Fin (M k), if j.val < i.val then subStrength k j else 0) := by
  have hu_k := grpChain_mem_domain W w huL hζ k.castSucc
  dsimp only [dgRSSubLevel]; split_ifs with hi0 hiM
  · simp [hi0, W.simpleCurve_zero k _ hu_k]
  · have hall : (∑ j : Fin (M k), if j.val < i.val then subStrength k j else 0) = ζ k := by
      rw [← hsum k]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hiM, j.isLt]
    rw [hall, grpChain_succ, grpBranch_def]; split_ifs with hwk
    · exact W.elemCurve_eq_simpleCurve_of_nonneg k hgnl _ hu_k (ζ k) hζ_dom hζ_pos.le
    · rfl
  · rfl

/-- Group-property recursion $u_k^{(i+1)} = W_k(u_k^{(i)}, \zeta_k^{(i)})$ via `simpleCurve_add`. -/
theorem dgRSSubLevel_succ_eq_simpleCurve {w : Fin N → ℝ} {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    (hsum : ∀ k, ∑ j : Fin (M k), subStrength k j = ζ k) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) (hζ_pos : 0 < ζ k)
    (hζ_dom : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc))
    (hpos : ∀ j : Fin (M k), 0 ≤ subStrength k j) (i : Fin (M k))
    (hstep : subStrength k i ∈
      W.simpleDomain k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)) :
    dgRSSubLevel W w uL ζ M subStrength k i.succ =
      W.simpleCurve k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc) (subStrength k i) := by
  let u₀ := grpChain W w uL ζ k.castSucc
  have hu₀ : u₀ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  let s₁ := ∑ j : Fin (M k), if j.val < i.val then subStrength k j else 0
  let s₂ := ∑ j : Fin (M k), if j.val < i.val + 1 then subStrength k j else 0
  have hs_add : s₂ = s₁ + subStrength k i := by
    have hsingle : subStrength k i = ∑ j : Fin (M k), if j = i then subStrength k j else 0 := by
      simp
    dsimp only [s₁, s₂]; rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · have hji : j ≠ i := fun h ↦ hlt.ne (congrArg Fin.val h)
      simp [hlt, Nat.lt_succ_of_lt hlt, hji]
    · have hj : j = i := Fin.ext heq; subst hj; simp
    · have hji : j ≠ i := fun h ↦ hgt.ne' (congrArg Fin.val h)
      simp [show ¬j.val < i.val + 1 by omega, show ¬j.val < i.val by omega, hji]
  have hmem_s : ∀ m : ℕ, (∑ j : Fin (M k), if j.val < m then subStrength k j else 0) ∈
      W.simpleDomain k u₀ := fun m ↦
    (W.ordConnected_simpleDomain k u₀ hu₀).out (W.zero_mem_simpleDomain k u₀ hu₀) hζ_dom
      ⟨Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hpos j; exact le_rfl],
       (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hpos j]).trans_eq
         (hsum k)⟩
  rw [dgRSSubLevel_eq_simpleCurve_sum W huL hζ hsum hgnl hζ_pos hζ_dom i.castSucc] at hstep ⊢
  rw [dgRSSubLevel_eq_simpleCurve_sum W huL hζ hsum hgnl hζ_pos hζ_dom i.succ]
  change W.simpleCurve k u₀ s₂ = W.simpleCurve k (W.simpleCurve k u₀ s₁) (subStrength k i)
  rw [hs_add]
  exact W.simpleCurve_add k u₀ hu₀ s₁ (hmem_s i.val) (subStrength k i) hstep
    (hs_add ▸ hmem_s (i.val + 1))

/-- Strict monotonicity of $\lambda_k(u_k^{(i)})$ across rarefaction sub-levels. -/
theorem strictMono_eigenval_dgRSSubLevel {w : Fin N → ℝ} {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    (hsum : ∀ k, ∑ j : Fin (M k), subStrength k j = ζ k) {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) (hζ_pos : 0 < ζ k)
    (hζ_dom : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc))
    (hpos : ∀ j : Fin (M k), 0 < subStrength k j) :
    StrictMono
      (fun i : Fin (M k + 1) ↦ L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i)) := by
  have hu₀ := grpChain_mem_domain W w huL hζ k.castSucc
  intro a b hab; dsimp only
  rw [dgRSSubLevel_eq_simpleCurve_sum W huL hζ hsum hgnl hζ_pos hζ_dom a,
    dgRSSubLevel_eq_simpleCurve_sum W huL hζ hsum hgnl hζ_pos hζ_dom b]
  have hmem : ∀ m : ℕ, (∑ j : Fin (M k), if j.val < m then subStrength k j else 0) ∈
      W.simpleDomain k (grpChain W w uL ζ k.castSucc) := fun m ↦
    (W.ordConnected_simpleDomain k _ hu₀).out (W.zero_mem_simpleDomain k _ hu₀) hζ_dom
      ⟨Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact (hpos j).le; exact le_rfl],
       (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact (hpos j).le]).trans_eq
         (hsum k)⟩
  refine W.strictMonoOn_eigenval_simpleCurve hgnl hu₀ (hmem a.val) (hmem b.val) ?_
  let j₀ : Fin (M k) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
  refine Finset.sum_lt_sum (fun j _ ↦ ?_)
    ⟨j₀, Finset.mem_univ j₀, by simp [j₀, Fin.lt_def.mp hab, hpos j₀]⟩
  by_cases hj : j.val < a.val
  · have hjb : j.val < b.val := hj.trans hab
    simp [hj, hjb]
  · simp only [hj, ↓reduceIte]
    split_ifs <;> [exact (hpos j).le; exact le_rfl]

/-- Lexicographic order isomorphism flattening `(k : Fin N, i : Fin (M k))` to
`Fin (∑ k, M k)`. -/
noncomputable def dgRSIndexOrderIso (M : Fin N → ℕ) :
    Fin (∑ k : Fin N, M k) ≃o Lex (Σ k : Fin N, Fin (M k)) :=
  Fintype.orderIsoFinOfCardEq (Lex (Σ k : Fin N, Fin (M k)))
    ((Fintype.card_congr toLex.symm).trans (by simp [Fintype.card_sigma]))

/-- Flattened jump speeds $s_1, \dots, s_m$ across all families and sub-waves. -/
noncomputable def dgRSFlatSpeed (M : Fin N → ℕ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (j : Fin (∑ k : Fin N, M k)) : ℝ :=
  s (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2

@[simp] theorem dgRSFlatSpeed_apply (M : Fin N → ℕ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (j : Fin (∑ k : Fin N, M k)) :
    dgRSFlatSpeed M s j =
      s (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2 := by
  rw [dgRSFlatSpeed]

theorem strictMono_dgRSFlatSpeed_iff (M : Fin N → ℕ) (s : ∀ k : Fin N, Fin (M k) → ℝ) :
    StrictMono (dgRSFlatSpeed M s) ↔
      (∀ k : Fin N, StrictMono (s k)) ∧
      (∀ k₁ k₂ : Fin N, k₁ < k₂ → ∀ i₁ i₂, s k₁ i₁ < s k₂ i₂) := by
  have heq : StrictMono (dgRSFlatSpeed M s) ↔
      StrictMono (fun x : Lex (Σ k : Fin N, Fin (M k)) ↦ s (ofLex x).1 (ofLex x).2) :=
    ⟨fun h a b hab ↦ by
      have hlt := h ((dgRSIndexOrderIso M).symm.strictMono hab)
      dsimp only [dgRSFlatSpeed] at hlt
      rwa [(dgRSIndexOrderIso M).apply_symm_apply, (dgRSIndexOrderIso M).apply_symm_apply] at hlt,
     fun h a b hab ↦ h ((dgRSIndexOrderIso M).strictMono hab)⟩
  rw [heq]
  exact ⟨fun h ↦ ⟨fun k i₁ i₂ hi ↦ h (Sigma.Lex.right _ _ hi),
    fun k₁ k₂ hk i₁ i₂ ↦ h (Sigma.Lex.left _ _ hk)⟩,
    fun ⟨hin, hout⟩ _ _ hab ↦ by
      obtain ⟨_, _, hk⟩ | ⟨_, _, hi⟩ := hab
      · exact hout _ _ hk _ _
      · exact hin _ hi⟩

/-- Flattened piecewise-constant levels $U_0, \dots, U_m$ across all families and sub-waves. -/
noncomputable def dgRSFlatLevel (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    (p : Fin ((∑ k : Fin N, M k) + 1)) : EuclideanSpace ℝ (Fin N) :=
  if hp : p.val < ∑ k : Fin N, M k then
    let idx := ofLex (dgRSIndexOrderIso M ⟨p.val, hp⟩)
    dgRSSubLevel W w uL ζ M subStrength idx.1 idx.2.castSucc
  else grpChain W w uL ζ (Fin.last N)

private lemma dgRSFlatLevel_of_lt (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    {p : Fin ((∑ k : Fin N, M k) + 1)} (hp : p.val < ∑ k : Fin N, M k) :
    dgRSFlatLevel W w uL ζ M subStrength p =
      dgRSSubLevel W w uL ζ M subStrength (ofLex (dgRSIndexOrderIso M ⟨p.val, hp⟩)).1
        (ofLex (dgRSIndexOrderIso M ⟨p.val, hp⟩)).2.castSucc := by
  simp only [dgRSFlatLevel, hp, ↓reduceDIte]

private lemma dgRSFlatLevel_of_not_lt (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N))
    (ζ : Fin N → ℝ) (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    {p : Fin ((∑ k : Fin N, M k) + 1)} (hp : ¬(p.val < ∑ k : Fin N, M k)) :
    dgRSFlatLevel W w uL ζ M subStrength p = grpChain W w uL ζ (Fin.last N) := by
  simp only [dgRSFlatLevel, hp, ↓reduceDIte]

theorem dgRSFlatLevel_castSucc (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (j : Fin (∑ k : Fin N, M k)) :
    dgRSFlatLevel W w uL ζ M subStrength j.castSucc =
      dgRSSubLevel W w uL ζ M subStrength (ofLex (dgRSIndexOrderIso M j)).1
        (ofLex (dgRSIndexOrderIso M j)).2.castSucc := by
  rw [dgRSFlatLevel_of_lt W w uL ζ M subStrength j.isLt]; rfl

theorem dgRSFlatLevel_succ (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    {M : Fin N → ℕ} (hM : ∀ k, 0 < M k) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    (j : Fin (∑ k : Fin N, M k)) :
    dgRSFlatLevel W w uL ζ M subStrength j.succ =
      dgRSSubLevel W w uL ζ M subStrength (ofLex (dgRSIndexOrderIso M j)).1
        (ofLex (dgRSIndexOrderIso M j)).2.succ := by
  let e := dgRSIndexOrderIso M
  have hcov : ∀ {x' : Lex (Σ k : Fin N, Fin (M k))}, e j < x' →
      (∀ (ky : Fin N) (iy : Fin (M ky)), e j < toLex ⟨ky, iy⟩ → toLex ⟨ky, iy⟩ < x' → False) →
      ∃ hlt : (j.succ).val < ∑ k : Fin N, M k, e ⟨(j.succ).val, hlt⟩ = x' := by
    intro x' hlt hmin
    have hlt_j : j < e.symm x' := e.lt_iff_lt.mp (by rwa [e.apply_symm_apply])
    have hsucc_lt : (j.succ).val < ∑ k : Fin N, M k :=
      (Nat.succ_le_of_lt hlt_j).trans_lt (e.symm x').isLt
    refine ⟨hsucc_lt, ?_⟩
    have heq : (⟨(j.succ).val, hsucc_lt⟩ : Fin (∑ k : Fin N, M k)) = e.symm x' := by
      refine le_antisymm (Nat.succ_le_of_lt hlt_j) (not_lt.mp fun hb ↦ ?_)
      rcases hy : ofLex (e ⟨(j.succ).val, hsucc_lt⟩) with ⟨ky, iy⟩
      have hy' : e ⟨(j.succ).val, hsucc_lt⟩ = toLex ⟨ky, iy⟩ := by rw [← toLex_ofLex (e _), hy]
      exact hmin ky iy (hy' ▸ e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.val)))
        (hy' ▸ (e.apply_symm_apply x') ▸ e.strictMono hb)
    rw [heq, e.apply_symm_apply]
  change dgRSFlatLevel W w uL ζ M subStrength j.succ =
    dgRSSubLevel W w uL ζ M subStrength (ofLex (e j)).1 (ofLex (e j)).2.succ
  rcases hej : ofLex (e j) with ⟨k, i⟩
  have hej' : e j = toLex ⟨k, i⟩ := by rw [← toLex_ofLex (e j), hej]
  dsimp only
  by_cases hi : i.val + 1 < M k
  · obtain ⟨hsucc_lt, hex⟩ := hcov (x' := toLex ⟨k, ⟨i.val + 1, hi⟩⟩)
      (hej' ▸ Sigma.Lex.right _ _ (Fin.lt_def.mpr (Nat.lt_succ_self i.val))) fun ky iy h1 h2 ↦ by
        rw [hej'] at h1
        rcases Sigma.Lex.lt_def.mp h1 with hk1 | ⟨heq1, hi1⟩
        · change k < ky at hk1
          rcases Sigma.Lex.lt_def.mp h2 with hk2 | ⟨heq2, _⟩
          · exact lt_asymm hk1 hk2
          · change ky = k at heq2; subst heq2; exact lt_irrefl _ hk1
        · change k = ky at heq1; subst heq1
          rcases Sigma.Lex.lt_def.mp h2 with hk2 | ⟨heq2, hi2⟩
          · exact lt_irrefl _ hk2
          · cases Subsingleton.elim heq2 rfl
            exact absurd (Fin.lt_def.mp hi2) (not_lt.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi1)))
    rw [dgRSFlatLevel_of_lt W w uL ζ M subStrength hsucc_lt]
    change dgRSSubLevel W w uL ζ M subStrength (ofLex (e ⟨(j.succ).val, hsucc_lt⟩)).1
      (ofLex (e ⟨(j.succ).val, hsucc_lt⟩)).2.castSucc = _
    rw [hex]; rfl
  · have hi_eq : i.val + 1 = M k := by have := i.isLt; omega
    have hisucc : i.succ = Fin.last (M k) := Fin.ext hi_eq
    by_cases hk : k.val + 1 < N
    · let k' : Fin N := ⟨k.val + 1, hk⟩
      obtain ⟨hsucc_lt, hex⟩ := hcov (x' := toLex ⟨k', ⟨0, hM k'⟩⟩)
        (hej' ▸ Sigma.Lex.left _ _ (Fin.lt_def.mpr (Nat.lt_succ_self k.val)))
        fun ky iy h1 h2 ↦ by
          rw [hej'] at h1
          rcases Sigma.Lex.lt_def.mp h1 with hk1 | ⟨heq1, hi1⟩
          · change k < ky at hk1
            rcases Sigma.Lex.lt_def.mp h2 with hk2 | ⟨heq2, hi2⟩
            · exact absurd (Fin.lt_def.mp hk2)
                (not_lt.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hk1)))
            · change ky = k' at heq2; subst heq2
              exact Nat.not_lt_zero iy.val (Fin.lt_def.mp hi2)
          · change k = ky at heq1; subst heq1
            change i < iy at hi1
            rcases Sigma.Lex.lt_def.mp h2 with hk2 | ⟨heq2, _⟩
            · have := iy.isLt; have := Fin.lt_def.mp hi1; omega
            · change k = k' at heq2
              have := congrArg Fin.val heq2; dsimp [k'] at this; omega
      rw [dgRSFlatLevel_of_lt W w uL ζ M subStrength hsucc_lt]
      change dgRSSubLevel W w uL ζ M subStrength (ofLex (e ⟨(j.succ).val, hsucc_lt⟩)).1
        (ofLex (e ⟨(j.succ).val, hsucc_lt⟩)).2.castSucc = _
      rw [hex, ofLex_toLex, hisucc, dgRSSubLevel_last W w uL ζ hM]; rfl
    · have hk_eq : k.val + 1 = N := by have := k.isLt; omega
      have hmax : ¬((j.succ).val < ∑ k : Fin N, M k) := fun hlt ↦ by
        have h1 : toLex ⟨k, i⟩ < e ⟨(j.succ).val, hlt⟩ :=
          hej' ▸ e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
        rcases hm : ofLex (e ⟨(j.succ).val, hlt⟩) with ⟨ky, iy⟩
        rw [← toLex_ofLex (e _), hm] at h1
        rcases Sigma.Lex.lt_def.mp h1 with hk1 | ⟨heq1, hi1⟩
        · change k < ky at hk1
          have := ky.isLt; have := Fin.lt_def.mp hk1; omega
        · change k = ky at heq1; subst heq1
          change i < iy at hi1
          have := iy.isLt; have := Fin.lt_def.mp hi1; omega
      rw [dgRSFlatLevel_of_not_lt W w uL ζ M subStrength hmax, hisucc,
        dgRSSubLevel_last W w uL ζ hM, show k.succ = Fin.last N from Fin.ext hk_eq]

theorem dgRSFlatLevel_zero (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    {M : Fin N → ℕ} (hM : ∀ k, 0 < M k) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) :
    dgRSFlatLevel W w uL ζ M subStrength 0 = uL := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dgRSFlatLevel]
  · have hm : (0 : Fin ((∑ k : Fin N, M k) + 1)).val < ∑ k : Fin N, M k :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨⟨0, hN⟩, Finset.mem_univ _, hM _⟩
    let x₀ : Lex (Σ k : Fin N, Fin (M k)) := toLex ⟨⟨0, hN⟩, ⟨0, hM _⟩⟩
    have he0 : dgRSIndexOrderIso M ⟨0, hm⟩ = x₀ := by
      refine le_antisymm ?_ ?_
      · have hle := (dgRSIndexOrderIso M).monotone
          (show (⟨0, hm⟩ : Fin (∑ k : Fin N, M k)) ≤ (dgRSIndexOrderIso M).symm x₀ from
            Nat.zero_le _)
        rwa [(dgRSIndexOrderIso M).apply_symm_apply] at hle
      · rcases hp : ofLex (dgRSIndexOrderIso M ⟨0, hm⟩) with ⟨ky, iy⟩
        rw [← toLex_ofLex (dgRSIndexOrderIso M ⟨0, hm⟩), hp]
        rcases eq_or_lt_of_le (Nat.zero_le ky.val) with heq | hlt
        · have hky : ky = ⟨0, hN⟩ := Fin.ext heq.symm; subst hky
          exact Sigma.Lex.le_def.mpr (Or.inr ⟨rfl, Fin.le_def.mpr (Nat.zero_le iy.val)⟩)
        · exact Sigma.Lex.le_def.mpr (Or.inl (Fin.lt_def.mpr hlt))
    rw [dgRSFlatLevel_of_lt W w uL ζ M subStrength hm,
      show (⟨(0 : Fin (_ + 1)).val, hm⟩ : Fin _) = ⟨0, hm⟩ from rfl, he0]
    simp [x₀]

theorem dgRSFlatLevel_last (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) :
    dgRSFlatLevel W w uL ζ M subStrength (Fin.last (∑ k : Fin N, M k)) =
      grpChain W w uL ζ (Fin.last N) := by
  simp [dgRSFlatLevel]

/-- Piecewise-constant spacetime dgRS approximation $u(t, x)$ emanating from the origin. -/
noncomputable def dgRSApprox (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    (s : ∀ k : Fin N, Fin (M k) → ℝ) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  piecewiseFromLevels (dgRSFlatLevel W w uL ζ M subStrength) (fun j ↦ dgRSFlatSpeed M s j * t) x

/-- Far-left evaluation $u(t, x) = u_L$ to the left of all jump rays. -/
theorem dgRSApprox_of_lt_first (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    {M : Fin N → ℕ} (hM : ∀ k, 0 < M k) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    (s : ∀ k : Fin N, Fin (M k) → ℝ) {t x : ℝ}
    (hx : ∀ j : Fin (∑ k : Fin N, M k), x < dgRSFlatSpeed M s j * t) :
    dgRSApprox W w uL ζ M subStrength s t x = uL := by
  rw [dgRSApprox, piecewiseFromLevels_of_lt_first _ hx, dgRSFlatLevel_zero W w uL ζ hM]

/-- Far-right evaluation $u(t, x) = u_R$ to the right of all jump rays on any gRP solution. -/
theorem dgRSApprox_of_gt_last {w : Fin N → ℝ} {uL uR : EuclideanSpace ℝ (Fin N)} {ζ : Fin N → ℝ}
    (hsol : IsGRPSolution W uL uR w ζ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ) {t x : ℝ}
    (hx : ∀ j : Fin (∑ k : Fin N, M k), dgRSFlatSpeed M s j * t < x) :
    dgRSApprox W w uL ζ M subStrength s t x = uR := by
  rw [dgRSApprox, piecewiseFromLevels_of_gt_last _ hx, dgRSFlatLevel_last, hsol.2.2]

/-- Sector evaluation $u(t, x) = U_j^+$ between consecutive rays $s_j t < x < s_{j+1} t$. -/
theorem dgRSApprox_between_jumps (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    {M : Fin N → ℕ} (hM : ∀ k, 0 < M k) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    {s : ∀ k : Fin N, Fin (M k) → ℝ} (hs : StrictMono (dgRSFlatSpeed M s))
    {t x : ℝ} (ht : 0 < t) {j₁ j₂ : Fin (∑ k : Fin N, M k)} (hconsec : j₁.val + 1 = j₂.val)
    (hxL : dgRSFlatSpeed M s j₁ * t < x) (hxR : x < dgRSFlatSpeed M s j₂ * t) :
    dgRSApprox W w uL ζ M subStrength s t x =
      dgRSSubLevel W w uL ζ M subStrength (ofLex (dgRSIndexOrderIso M j₁)).1
        (ofLex (dgRSIndexOrderIso M j₁)).2.succ := by
  rw [dgRSApprox, ← dgRSFlatLevel_succ W w uL ζ hM subStrength j₁]
  refine piecewiseFromLevels_of_btwn _ (k := j₁.succ) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right (hs.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hi)))
      ht.le).trans_lt hxL
  · exact hxR.trans_le (mul_le_mul_of_nonneg_right (hs.monotone (Fin.le_def.mpr (hconsec ▸ hi)))
      ht.le)

/-- Discretized generalized Riemann solution predicate for threshold $\eta > 0$. -/
@[expose] def IsDiscretizedGRPSolution (uL uR : EuclideanSpace ℝ (Fin N)) (w ζ : Fin N → ℝ) (η : ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    (s : ∀ k : Fin N, Fin (M k) → ℝ) : Prop :=
  IsGRPSolution W uL uR w ζ ∧ IsRarefactionSubSplit L ζ η M subStrength ∧
    StrictMono (dgRSFlatSpeed M s)

/-- Existence of a discretized gRP approximation for any gRP solution and threshold $\eta > 0$. -/
theorem exists_discretizedGRPSolution {uL uR : EuclideanSpace ℝ (Fin N)} {w ζ : Fin N → ℝ}
    (hsol : IsGRPSolution W uL uR w ζ) {η : ℝ} (hη : 0 < η) :
    ∃ (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
      (s : ∀ k : Fin N, Fin (M k) → ℝ),
      IsDiscretizedGRPSolution W uL uR w ζ η M subStrength s := by
  obtain ⟨M, subStrength, hsplit⟩ := exists_rarefactionSubSplit L ζ hη
  let s : ∀ k : Fin N, Fin (M k) → ℝ := fun k i ↦
    ((dgRSIndexOrderIso M).symm (toLex ⟨k, i⟩)).val
  have hflat : dgRSFlatSpeed M s = fun j ↦ (j.val : ℝ) := funext fun j ↦ by
    simp [dgRSFlatSpeed, s]
  exact ⟨M, subStrength, s, hsol, hsplit, hflat ▸ fun a b hab ↦ Nat.cast_lt.mpr hab⟩

/-- Existence of characteristic-bracketed strictly increasing dgRS speeds whenever no positive-width
compression reverses the bounding speeds (`w = 0` or `∀ k, 0 < w k → 0 ≤ ζ k`). -/
theorem exists_characteristic_bracketed_dgRSSpeeds (hpure : L.HasPureFieldTypes)
    (hlax : L.HasExtendedLax) {uL uR : EuclideanSpace ℝ (Fin N)} {w ζ : Fin N → ℝ}
    (hsol : IsGRPSolution W uL uR w ζ) {η : ℝ} (hη : 0 < η) {M : Fin N → ℕ}
    {subStrength : ∀ k : Fin N, Fin (M k) → ℝ} (hsplit : IsRarefactionSubSplit L ζ η M subStrength)
    (hnocomp : ∀ k : Fin N, 0 < w k → 0 ≤ ζ k) (hw_nonneg : ∀ k : Fin N, 0 ≤ w k)
    (hrar_dom : ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k →
      ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc)) :
    ∃ s : ∀ k : Fin N, Fin (M k) → ℝ,
      StrictMono (dgRSFlatSpeed M s) ∧
      (∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k → ∀ i : Fin (M k),
        s k i ∈ Ioo (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc))
          (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.succ))) ∧
      (∀ k : Fin N, ¬(L.IsGenuinelyNonlinear k ∧ 0 < ζ k) → ∀ i : Fin (M k),
        s k i = grpWaveLeftSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k)) := by
  classical
  let s : ∀ k : Fin N, Fin (M k) → ℝ := fun k i ↦
    if L.IsGenuinelyNonlinear k ∧ 0 < ζ k then
      (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc) +
        L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.succ)) / 2
    else grpWaveLeftSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k)
  have hrar_mid : ∀ k (hgnl : L.IsGenuinelyNonlinear k) (hpos : 0 < ζ k) (i : Fin (M k)),
      s k i ∈ Ioo (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc))
        (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.succ)) := fun k hgnl hpos i ↦ by
    have hlt := strictMono_eigenval_dgRSSubLevel W hsol.1 hsol.2.1 hsplit.2.2.1 hgnl hpos
      (hrar_dom k hgnl hpos) (fun j ↦ (hsplit.2.2.2 k hgnl hpos j).1) i.castSucc_lt_succ
    have hs_eq : s k i = (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc) +
        L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.succ)) / 2 :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgnl, hpos⟩ h
    rw [hs_eq]; constructor <;> linarith
  have hbds : ∀ k (i : Fin (M k)),
      grpWaveLeftSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k) ≤ s k i ∧
      s k i ≤ grpWaveRightSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k) := fun k i ↦ by
    by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
    · have hmono := (strictMono_eigenval_dgRSSubLevel W hsol.1 hsol.2.1 hsplit.2.2.1 hrar.1 hrar.2
        (hrar_dom k hrar.1 hrar.2) (fun j ↦ (hsplit.2.2.2 k hrar.1 hrar.2 j).1)).monotone
      have hmid := hrar_mid k hrar.1 hrar.2 i
      have h0_le : L.eigenval k (grpChain W w uL ζ k.castSucc) ≤
          L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc) := by
        simpa only [dgRSSubLevel_zero] using hmono (Fin.zero_le i.castSucc)
      have hlast : s k i ≤ L.eigenval k (grpChain W w uL ζ k.succ) :=
        hmid.2.le.trans (dgRSSubLevel_last W w uL ζ hsplit.1 subStrength k ▸
          hmono (Fin.le_last i.succ))
      rw [grpChain_succ] at hlast
      simp [grpWaveLeftSpeed_def, grpWaveRightSpeed_def, not_lt.mpr hrar.2.le,
        h0_le.trans hmid.1.le, hlast]
    · have hs_eq : s k i = grpWaveLeftSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hrar
      rw [hs_eq]; refine ⟨le_rfl, ?_⟩
      by_cases hc : w k = 0 ∧ ζ k < 0
      · simp [grpWaveLeftSpeed_def, grpWaveRightSpeed_def, hc.1, hc.2]
      · simp only [grpWaveLeftSpeed_def, grpWaveRightSpeed_def, hc, ↓reduceIte]
        rcases hpure k with hgnl | hld
        · have hle0 : ζ k ≤ 0 := not_lt.mp fun hp ↦ hrar ⟨hgnl, hp⟩
          have hζ0 : ζ k = 0 := by
            by_cases hwp : 0 < w k
            · exact le_antisymm hle0 (hnocomp k hwp)
            · have hwk0 : w k = 0 := le_antisymm (not_lt.mp hwp) (hw_nonneg k)
              exact le_antisymm hle0 (not_lt.mp fun hn ↦ hc ⟨hwk0, hn⟩)
          rw [hζ0, grpBranch_zero W w k (grpChain_mem_domain W w hsol.1 hsol.2.1 k.castSucc)]
        · have hu_k := grpChain_mem_domain W w hsol.1 hsol.2.1 k.castSucc
          obtain ⟨hd, hce⟩ := W.elemCurve_eq_simpleCurve_of_linearlyDegenerate k hld _ hu_k
          have hmS : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc) := by
            have hm := hsol.2.1 k
            by_cases hwk : w k = 0
            · rw [← hd]; simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hm
            · simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hm
          have hbr : grpBranch W w k (grpChain W w uL ζ k.castSucc) (ζ k) =
              W.simpleCurve k (grpChain W w uL ζ k.castSucc) (ζ k) := by
            by_cases hwk : w k = 0 <;> simp [grpBranch_def, hwk, (hce (ζ k) hmS).1]
          rw [hbr, W.eigenval_simpleCurve_eq_of_isLinearlyDegenerate hld hu_k hmS]
  have hchain_lt : ∀ a b : Fin N, a < b →
      grpWaveRightSpeed W w a (grpChain W w uL ζ a.castSucc) (ζ a) <
        grpWaveLeftSpeed W w b (grpChain W w uL ζ b.castSucc) (ζ b) := by
    suffices ∀ d (a b : Fin N), a < b → b.val - a.val = d →
        grpWaveRightSpeed W w a (grpChain W w uL ζ a.castSucc) (ζ a) <
          grpWaveLeftSpeed W w b (grpChain W w uL ζ b.castSucc) (ζ b) from
      fun a b hab ↦ this (b.val - a.val) a b hab rfl
    intro d; induction d with
    | zero => intro a b hab hd; have := Fin.lt_def.mp hab; omega
    | succ d ih =>
      intro a b hab hd
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact grpChain_waveSpeed_lt_of_zero_intermediate W hpure hlax hsol.1 hsol.2.1 hab
          fun j haj hjb ↦ by have := Fin.lt_def.mp haj; have := Fin.lt_def.mp hjb; omega
      · let b' : Fin N := ⟨a.val + d, by have := b.isLt; omega⟩
        have hb'_val : b'.val = a.val + d := rfl
        have h1 := ih a b' (Fin.lt_def.mpr (by omega)) (by omega)
        have h2 := grpChain_waveSpeed_lt_of_zero_intermediate W hpure hlax hsol.1 hsol.2.1
          (k := b') (k' := b) (Fin.lt_def.mpr (by omega))
          fun j h1' h2' ↦ by have := Fin.lt_def.mp h1'; have := Fin.lt_def.mp h2'; omega
        exact (h1.trans_le
          ((hbds b' ⟨0, hsplit.1 b'⟩).1.trans (hbds b' ⟨0, hsplit.1 b'⟩).2)).trans h2
  refine ⟨s, (strictMono_dgRSFlatSpeed_iff M s).mpr ⟨fun k i₁ i₂ hi ↦ ?_,
    fun k₁ k₂ hk i₁ i₂ ↦ ((hbds k₁ i₁).2.trans_lt (hchain_lt k₁ k₂ hk)).trans_le (hbds k₂ i₂).1⟩,
    hrar_mid, fun k hnot _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot⟩
  by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
  · have hmono := (strictMono_eigenval_dgRSSubLevel W hsol.1 hsol.2.1 hsplit.2.2.1 hrar.1 hrar.2
      (hrar_dom k hrar.1 hrar.2) (fun j ↦ (hsplit.2.2.2 k hrar.1 hrar.2 j).1)).monotone
    exact ((hrar_mid k hrar.1 hrar.2 i₁).2.trans_le
      (hmono (Fin.le_def.mpr (Nat.succ_le_of_lt hi)))).trans (hrar_mid k hrar.1 hrar.2 i₂).1
  · have hM1 : M k = 1 := hsplit.2.1 k fun ⟨h1, h2⟩ ↦ hrar ⟨h1, hη.trans h2⟩
    have := i₂.isLt; have := Fin.lt_def.mp hi; omega

end DiscretizedRiemannSolution

end Papers.arxiv_2411_09086
