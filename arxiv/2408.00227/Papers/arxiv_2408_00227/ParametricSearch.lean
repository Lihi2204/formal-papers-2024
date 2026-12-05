module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00227.ShortestPathTrees

import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-!
# Parametric Shortest Paths (Section 4)

This module formalizes Section 4 of Joy Z. Wan, *Finding a Shortest $M$-link Path in a Monge
Directed Acyclic Graph* (`arXiv:2408.00227`, lines 625–899):

* Basic parametric characterizations (`paramMinDist_eq_min`, `mem_paramLinkSet_iff`,
  `paramLinkSet_eq_Icc`, monotonicity of $\delta_s(m, n)$ in $m$ and $n$).
* **Theorem 4.1 (`t_window`)**: `paramDMin_le_iff`, `paramDMax_ge_iff`, and the interval
  characterization `mem_paramLinkSet_iff_mem_lambdaInterval`.
* **Lemma 4.2 (`l_monotone_lambda`)**: `paramDMax_le_paramDMin_of_lt` (and monotonicity of
  $d_s^{\min}(\lambda, n)$ and $d_s^{\max}(\lambda, n)$ in $\lambda$).
* **Lemma 4.3 (`l_vertical`)**: `lambdaInterval_antitone_along_shortestPath`.
* **Corollary 4.4 (`c_probebound`)**: `probe_bound_of_shortestPath`.
* Path reconstruction `reconstructShortestLinkPath` from any $\lambda \in \Lambda_s(M, N)$
  via $T_s^{\min}(\lambda)$, $T_s^{\max}(\lambda)$, and $Q \oplus_M P$ (lines 678–696).
-/

public section

namespace Papers.arxiv_2408_00227

namespace MongeDAG

variable {s N : ℕ}

/-! ### Basic Properties of $G_s(\lambda)$ and $\delta_s(m, n)$ -/

theorem paramMinDist_self (G : MongeDAG s N) (lam : ℝ) : G.paramMinDist lam s = 0 :=
  (G.shift lam).minDist_self

theorem paramDMin_self (G : MongeDAG s N) (lam : ℝ) : G.paramDMin lam s = 0 :=
  (G.shift lam).dMin_self

theorem paramDMax_self (G : MongeDAG s N) (lam : ℝ) : G.paramDMax lam s = 0 :=
  (G.shift lam).dMax_self

theorem paramMinDist_eq_min (G : MongeDAG s N) (lam : ℝ) {n : ℕ} (hn : s < n) (hnN : n ≤ N) :
    G.paramMinDist lam n =
      (Finset.Icc 1 (n - s)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun m ↦ G.minLinkLen m n - m * lam) := by
  change (G.shift lam).minDist n = _
  rw [(G.shift lam).minDist_eq_min_minLinkLen hn]
  refine Finset.inf'_congr (Finset.nonempty_Icc.mpr (by omega)) rfl fun m hm ↦ ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm₁, hm₂⟩
  exact G.minLinkLen_shift lam hn hnN hm₁ hm₂

theorem mem_paramLinkSet_iff (G : MongeDAG s N) (lam : ℝ) {m n : ℕ}
    (hn : s < n) (hnN : n ≤ N) :
    m ∈ G.paramLinkSet lam n ↔
      1 ≤ m ∧ m ≤ n - s ∧ G.minLinkLen m n - m * lam = G.paramMinDist lam n := by
  change m ∈ (G.shift lam).shortestLinkSet n ↔
    1 ≤ m ∧ m ≤ n - s ∧ G.minLinkLen m n - m * lam = (G.shift lam).minDist n
  rw [(G.shift lam).mem_shortestLinkSet_iff hn]
  constructor
  · rintro ⟨hm₁, hm₂, heq⟩
    exact ⟨hm₁, hm₂, by rwa [G.minLinkLen_shift lam hn hnN hm₁ hm₂] at heq⟩
  · rintro ⟨hm₁, hm₂, heq⟩
    exact ⟨hm₁, hm₂, by rwa [G.minLinkLen_shift lam hn hnN hm₁ hm₂]⟩

theorem paramLinkSet_eq_Icc (G : MongeDAG s N) (lam : ℝ) {n : ℕ}
    (hsn : s ≤ n) (hnN : n ≤ N) :
    G.paramLinkSet lam n = Finset.Icc (G.paramDMin lam n) (G.paramDMax lam n) :=
  (G.shift lam).shortestLinkSet_eq_Icc hsn hnN

theorem paramDMin_mono_node (G : MongeDAG s N) (lam : ℝ) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.paramDMin lam n₁ ≤ G.paramDMin lam n₂ :=
  (G.shift lam).dMin_mono hsn₁ hn₁₂ hn₂N

theorem paramDMax_mono_node (G : MongeDAG s N) (lam : ℝ) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.paramDMax lam n₁ ≤ G.paramDMax lam n₂ :=
  (G.shift lam).dMax_mono hsn₁ hn₁₂ hn₂N

/-- Discrete convexity of $m \mapsto f_s(m, n)$ from Lemma `l_bimontone`:
$\delta_s(m_1, n) \le \delta_s(m_2, n)$ for $1 \le m_1 \le m_2 < n - s$. -/
theorem deltaReal_mono_links (G : MongeDAG s N) {n m₁ m₂ : ℕ}
    (hn : s < n) (hnN : n ≤ N) (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ < n - s) :
    G.deltaReal m₁ n ≤ G.deltaReal m₂ n := by
  induction m₂, hm₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep : G.deltaReal k n ≤ G.deltaReal (k + 1) n := by
      have hbi := G.minLinkLen_bimonotone hn le_rfl hnN (m₁ := k) (by omega) (m₂ := k + 2)
        (by omega) (by omega) (m := k + 1) (by omega) (by omega)
      have hsub : k + (k + 2) - (k + 1) = k + 1 := by omega
      rw [hsub] at hbi
      change G.minLinkLen (k + 1) n - G.minLinkLen k n ≤
        G.minLinkLen (k + 2) n - G.minLinkLen (k + 1) n
      linarith
    exact le_trans (ih (by omega)) hstep

/-- Extended-real monotonicity of $\delta_s(m, n)$ in $m \in [0 : n - s]$
(Section 4, lines 713–715). -/
theorem delta_mono_links (G : MongeDAG s N) {n m₁ m₂ : ℕ}
    (hn : s < n) (hnN : n ≤ N) (hm₁₂ : m₁ ≤ m₂) :
    G.delta m₁ n ≤ G.delta m₂ n := by
  by_cases h1 : m₁ = 0
  · subst h1; rw [G.delta_zero]; exact bot_le
  · by_cases h2 : m₂ < n - s
    · rw [G.delta_eq_coe (by omega) (by omega), G.delta_eq_coe (by omega) h2,
        EReal.coe_le_coe_iff]
      exact G.deltaReal_mono_links hn hnN (by omega) hm₁₂ h2
    · rw [G.delta_top (m := m₂) (by omega) (by omega)]
      exact le_top

/-- Finite downward monotonicity of $\delta_s(m, n)$ in $n$ from Lemma `l_bimontone`:
$\delta_s(m, n_1) \le \delta_s(m, n_2)$ for $s + m < n_2 \le n_1 \le N$. -/
theorem deltaReal_anti_node (G : MongeDAG s N) {m n₁ n₂ : ℕ}
    (hm₁ : 1 ≤ m) (hn₂ : s + m < n₂) (hn₂₁ : n₂ ≤ n₁) (hn₁N : n₁ ≤ N) :
    G.deltaReal m n₁ ≤ G.deltaReal m n₂ := by
  have hbi := G.minLinkLen_bimonotone (n₁ := n₁) (n₂ := n₂) (by omega) hn₂₁ hn₁N
    hm₁ (m₂ := m + 1) (by omega) (by omega) (m := m + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel] at hbi
  change G.minLinkLen (m + 1) n₁ - G.minLinkLen m n₁ ≤ G.minLinkLen (m + 1) n₂ - G.minLinkLen m n₂
  linarith

/-- Extended-real downward monotonicity of $\delta_s(m, n)$ in $n \in [s + m : N]$
(Section 4, lines 713–715 and 857–859). -/
theorem delta_anti_node (G : MongeDAG s N) {m n₁ n₂ : ℕ}
    (hn₂ : s < n₂) (hn₂₁ : n₂ ≤ n₁) (hn₁N : n₁ ≤ N) :
    G.delta m n₁ ≤ G.delta m n₂ := by
  by_cases h0 : m = 0
  · subst h0; simp [delta_zero]
  · by_cases h2 : m < n₂ - s
    · rw [G.delta_eq_coe (by omega) (by omega), G.delta_eq_coe (by omega) h2,
        EReal.coe_le_coe_iff]
      exact G.deltaReal_anti_node (by omega) (by omega) hn₂₁ hn₁N
    · rw [G.delta_top (n := n₂) (by omega) (by omega)]
      exact le_top

/-! ### Theorem 4.1 (`t_window`, main.tex:721–732) -/

private theorem delta_strict_bounds (G : MongeDAG s N) (lam : ℝ) {n : ℕ}
    (hn : s < n) (hnN : n ≤ N) :
    G.delta (G.paramDMin lam n - 1) n < (lam : EReal) ∧
    (lam : EReal) < G.delta (G.paramDMax lam n) n := by
  constructor
  · change G.delta ((G.shift lam).dMin n - 1) n < (lam : EReal)
    set j := (G.shift lam).dMin n
    have hj_mem := (G.mem_paramLinkSet_iff lam hn hnN).mp ((G.shift lam).dMin_mem (le_of_lt hn))
    by_cases hj1 : j = 1
    · rw [hj1, Nat.sub_self, G.delta_zero]
      exact EReal.bot_lt_coe lam
    · have hj_gt : 1 < j := by omega
      have hnot : j - 1 ∉ G.paramLinkSet lam n := fun hm ↦
        not_le_of_gt (show j - 1 < j by omega) ((G.shift lam).dMin_le_of_mem hm)
      have hle : G.paramMinDist lam n ≤ G.minLinkLen (j - 1) n - (j - 1 : ℕ) * lam := by
        have h := (G.shift lam).minDist_le_minLinkLen hn (m := j - 1) (by omega) (by omega)
        rwa [G.minLinkLen_shift lam hn hnN (by omega) (by omega)] at h
      have hne : G.minLinkLen (j - 1) n - (j - 1 : ℕ) * lam ≠ G.paramMinDist lam n := fun heq ↦
        hnot ((G.mem_paramLinkSet_iff lam hn hnN).mpr ⟨by omega, by omega, heq⟩)
      have hlt : G.paramMinDist lam n < G.minLinkLen (j - 1) n - (j - 1 : ℕ) * lam :=
        lt_of_le_of_ne hle hne.symm
      rw [G.delta_eq_coe (by omega) (by omega), EReal.coe_lt_coe_iff]
      change G.minLinkLen (j - 1 + 1) n - G.minLinkLen (j - 1) n < lam
      have hsub1 : j - 1 + 1 = j := by omega
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub1]
      rw [hcast] at hlt
      linarith [hj_mem.2.2]
  · change (lam : EReal) < G.delta ((G.shift lam).dMax n) n
    set j := (G.shift lam).dMax n
    have hj_mem := (G.mem_paramLinkSet_iff lam hn hnN).mp ((G.shift lam).dMax_mem (le_of_lt hn))
    by_cases hjtop : j = n - s
    · rw [G.delta_top hj_mem.1 (by omega)]
      exact EReal.coe_lt_top lam
    · have hj_lt : j < n - s := by omega
      have hnot : j + 1 ∉ G.paramLinkSet lam n := fun hm ↦
        not_le_of_gt (Nat.lt_succ_self j) ((G.shift lam).le_dMax_of_mem hm)
      have hle : G.paramMinDist lam n ≤ G.minLinkLen (j + 1) n - (j + 1 : ℕ) * lam := by
        have h := (G.shift lam).minDist_le_minLinkLen hn (m := j + 1) (by omega) (by omega)
        rwa [G.minLinkLen_shift lam hn hnN (by omega) (by omega)] at h
      have hne : G.minLinkLen (j + 1) n - (j + 1 : ℕ) * lam ≠ G.paramMinDist lam n := fun heq ↦
        hnot ((G.mem_paramLinkSet_iff lam hn hnN).mpr ⟨by omega, by omega, heq⟩)
      have hlt : G.paramMinDist lam n < G.minLinkLen (j + 1) n - (j + 1 : ℕ) * lam :=
        lt_of_le_of_ne hle hne.symm
      rw [G.delta_eq_coe hj_mem.1 hj_lt, EReal.coe_lt_coe_iff]
      change lam < G.minLinkLen (j + 1) n - G.minLinkLen j n
      rw [Nat.cast_add, Nat.cast_one] at hlt
      linarith [hj_mem.2.2]

private theorem delta_nonstrict_bounds (G : MongeDAG s N) (lam : ℝ) {n : ℕ}
    (hn : s < n) (hnN : n ≤ N) :
    G.delta (G.paramDMax lam n - 1) n ≤ (lam : EReal) ∧
    (lam : EReal) ≤ G.delta (G.paramDMin lam n) n := by
  have hle : (G.shift lam).dMin n ≤ (G.shift lam).dMax n :=
    (G.shift lam).dMin_le_dMax (le_of_lt hn)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hs := G.delta_strict_bounds lam hn hnN
    exact ⟨by change G.delta ((G.shift lam).dMax n - 1) n ≤ (lam : EReal)
              rw [← heq]; exact le_of_lt hs.1,
           by change (lam : EReal) ≤ G.delta ((G.shift lam).dMin n) n
              rw [heq]; exact le_of_lt hs.2⟩
  · have hIcc : (G.shift lam).shortestLinkSet n =
        Finset.Icc ((G.shift lam).dMin n) ((G.shift lam).dMax n) :=
      (G.shift lam).shortestLinkSet_eq_Icc (le_of_lt hn) hnN
    have hdmin_pos : 1 ≤ (G.shift lam).dMin n := (G.shift lam).dMin_pos hn
    have hdmax_le : (G.shift lam).dMax n ≤ n - s := (G.shift lam).dMax_le_sub hn
    constructor
    · change G.delta ((G.shift lam).dMax n - 1) n ≤ (lam : EReal)
      set j := (G.shift lam).dMax n
      have hj_mem := (G.mem_paramLinkSet_iff lam hn hnN).mp ((G.shift lam).dMax_mem (le_of_lt hn))
      have hj1_mem : j - 1 ∈ G.paramLinkSet lam n := by
        change j - 1 ∈ (G.shift lam).shortestLinkSet n
        rw [hIcc, Finset.mem_Icc]; omega
      have hj1_spec := (G.mem_paramLinkSet_iff lam hn hnN).mp hj1_mem
      rw [G.delta_eq_coe (by omega) (by omega), EReal.coe_le_coe_iff]
      change G.minLinkLen (j - 1 + 1) n - G.minLinkLen (j - 1) n ≤ lam
      have hsub1 : j - 1 + 1 = j := by omega
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub1]
      rw [hcast] at hj1_spec
      linarith [hj_mem.2.2, hj1_spec.2.2]
    · change (lam : EReal) ≤ G.delta ((G.shift lam).dMin n) n
      set j := (G.shift lam).dMin n
      have hj_mem := (G.mem_paramLinkSet_iff lam hn hnN).mp ((G.shift lam).dMin_mem (le_of_lt hn))
      have hj1_mem : j + 1 ∈ G.paramLinkSet lam n := by
        change j + 1 ∈ (G.shift lam).shortestLinkSet n
        rw [hIcc, Finset.mem_Icc]; omega
      have hj1_spec := (G.mem_paramLinkSet_iff lam hn hnN).mp hj1_mem
      rw [G.delta_eq_coe hj_mem.1 (by omega), EReal.coe_le_coe_iff]
      change lam ≤ G.minLinkLen (j + 1) n - G.minLinkLen j n
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by simp
      rw [hcast] at hj1_spec
      linarith [hj_mem.2.2, hj1_spec.2.2]

/-- **Theorem 4.1 (`t_window`, main.tex:721–732), part 1**:
for $(m, n) \in \mathcal{L}_s$ and $\lambda \in \mathbb{R}$,
$d_s^{\min}(\lambda, n) \le m \iff \lambda \le \delta_s(m, n)$. -/
theorem paramDMin_le_iff (G : MongeDAG s N) {m n : ℕ} (hmn : (m, n) ∈ LinkLattice s N)
    (lam : ℝ) : G.paramDMin lam n ≤ m ↔ (lam : EReal) ≤ G.delta m n := by
  rcases mem_linkLattice_iff.mp hmn with ⟨hn, hnN, _, _⟩
  have hst := G.delta_strict_bounds lam hn hnN
  have hns := G.delta_nonstrict_bounds lam hn hnN
  constructor
  · intro hle
    exact le_trans hns.2 (G.delta_mono_links hn hnN hle)
  · intro hle
    by_contra hgt
    push Not at hgt
    have h1 : G.delta m n ≤ G.delta (G.paramDMin lam n - 1) n :=
      G.delta_mono_links hn hnN (by omega)
    exact not_lt_of_ge (le_trans hle h1) hst.1

/-- **Theorem 4.1 (`t_window`, main.tex:721–732), part 2**:
for $(m, n) \in \mathcal{L}_s$ and $\lambda \in \mathbb{R}$,
$d_s^{\max}(\lambda, n) \ge m \iff \lambda \ge \delta_s(m - 1, n)$. -/
theorem paramDMax_ge_iff (G : MongeDAG s N) {m n : ℕ} (hmn : (m, n) ∈ LinkLattice s N)
    (lam : ℝ) : m ≤ G.paramDMax lam n ↔ G.delta (m - 1) n ≤ (lam : EReal) := by
  rcases mem_linkLattice_iff.mp hmn with ⟨hn, hnN, _, _⟩
  dsimp only at hn hnN
  have hst := G.delta_strict_bounds lam hn hnN
  have hns := G.delta_nonstrict_bounds lam hn hnN
  constructor
  · intro hge
    exact le_trans (G.delta_mono_links hn hnN (by omega)) hns.1
  · intro hge
    by_contra hlt
    push Not at hlt
    have h1 : G.delta (G.paramDMax lam n) n ≤ G.delta (m - 1) n :=
      G.delta_mono_links hn hnN (by omega)
    exact not_lt_of_ge (le_trans h1 hge) hst.2

/-- Consequence of **Theorem 4.1 (`t_window`, main.tex:805–816)**:
$m \in D_s(\lambda, n) \iff \lambda \in \Lambda_s(m, n)$ for $(m, n) \in \mathcal{L}_s$. -/
theorem mem_paramLinkSet_iff_mem_lambdaInterval (G : MongeDAG s N) {m n : ℕ}
    (hmn : (m, n) ∈ LinkLattice s N) (lam : ℝ) :
    m ∈ G.paramLinkSet lam n ↔ lam ∈ G.lambdaInterval m n := by
  rcases mem_linkLattice_iff.mp hmn with ⟨hn, hnN, _, _⟩
  rw [G.paramLinkSet_eq_Icc lam (le_of_lt hn) hnN, Finset.mem_Icc,
    G.paramDMin_le_iff hmn lam, G.paramDMax_ge_iff hmn lam, mem_lambdaInterval_iff, and_comm]

theorem deltaReal_mem_lambdaInterval (G : MongeDAG s N) {m n : ℕ}
    (hn : s < n) (hnN : n ≤ N) (hm₁ : 1 ≤ m) (hm₂ : m < n - s) :
    G.deltaReal m n ∈ G.lambdaInterval m n ∧ G.deltaReal m n ∈ G.lambdaInterval (m + 1) n := by
  have heq : G.delta m n = (G.deltaReal m n : EReal) := G.delta_eq_coe hm₁ hm₂
  constructor
  · rw [mem_lambdaInterval_iff, ← heq]
    exact ⟨G.delta_mono_links hn hnN (Nat.sub_le m 1), le_rfl⟩
  · rw [mem_lambdaInterval_iff, Nat.add_sub_cancel, ← heq]
    exact ⟨le_rfl, G.delta_mono_links hn hnN (Nat.le_succ m)⟩

/-! ### Lemma 4.2 (`l_monotone_lambda`, main.tex:828–832) -/

/-- **Lemma 4.2 (`l_monotone_lambda`, main.tex:828–832)**: for any $n \in [s : N]$ and
$\lambda_1 < \lambda_2$, $d_s^{\max}(\lambda_1, n) \le d_s^{\min}(\lambda_2, n)$. -/
theorem paramDMax_le_paramDMin_of_lt (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N)
    {lam₁ lam₂ : ℝ} (hlt : lam₁ < lam₂) :
    G.paramDMax lam₁ n ≤ G.paramDMin lam₂ n := by
  rcases eq_or_lt_of_le hsn with rfl | hn
  · rw [G.paramDMax_self, G.paramDMin_self]
  · set m₁ := G.paramDMax lam₁ n
    set m₂ := G.paramDMin lam₂ n
    have h1 := (G.mem_paramLinkSet_iff lam₁ hn hnN).mp ((G.shift lam₁).dMax_mem (le_of_lt hn))
    have h2 := (G.mem_paramLinkSet_iff lam₂ hn hnN).mp ((G.shift lam₂).dMin_mem (le_of_lt hn))
    have hle1 : G.minLinkLen m₁ n - m₁ * lam₁ ≤ G.minLinkLen m₂ n - m₂ * lam₁ := by
      rw [h1.2.2]
      have h := (G.shift lam₁).minDist_le_minLinkLen hn h2.1 h2.2.1
      rwa [G.minLinkLen_shift lam₁ hn hnN h2.1 h2.2.1] at h
    have hle2 : G.minLinkLen m₂ n - m₂ * lam₂ ≤ G.minLinkLen m₁ n - m₁ * lam₂ := by
      rw [h2.2.2]
      have h := (G.shift lam₂).minDist_le_minLinkLen hn h1.1 h1.2.1
      rwa [G.minLinkLen_shift lam₂ hn hnN h1.1 h1.2.1] at h
    have hprod : (m₁ : ℝ) * (lam₂ - lam₁) ≤ (m₂ : ℝ) * (lam₂ - lam₁) := by linarith
    have hreal : (m₁ : ℝ) ≤ (m₂ : ℝ) := le_of_mul_le_mul_right hprod (sub_pos.mpr hlt)
    exact_mod_cast hreal

theorem paramDMin_mono_lambda (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    G.paramDMin lam₁ n ≤ G.paramDMin lam₂ n := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_trans ((G.shift lam₁).dMin_le_dMax hsn) (G.paramDMax_le_paramDMin_of_lt hsn hnN hlt)

theorem paramDMax_mono_lambda (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    G.paramDMax lam₁ n ≤ G.paramDMax lam₂ n := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_trans (G.paramDMax_le_paramDMin_of_lt hsn hnN hlt) ((G.shift lam₂).dMin_le_dMax hsn)

/-! ### Lemma 4.3 (`l_vertical`) and Corollary 4.4 (`c_probebound`) -/

/-- Step version of **Lemma 4.3 (`l_vertical`, main.tex:864–873)**: along any shortest $m$-link
$s$-$n$ path $P = (v_0, \dots, v_m) \in \mathcal{P}_s^*(m, n)$,
$\Lambda_s(i + 1, v_{i + 1}) \subseteq \Lambda_s(i, v_i)$ for all $1 \le i < m$. -/
theorem lambdaInterval_step_subset (G : MongeDAG s N) {m n : ℕ}
    {P : DAGPath s N m} (hP : P ∈ G.shortestLinkPaths m n)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i < m) :
    G.lambdaInterval (i + 1) (P.node ⟨i + 1, by omega⟩) ⊆
      G.lambdaInterval i (P.node ⟨i, by omega⟩) := by
  intro lam hlam
  have hPs : P.start = s := (G.mem_shortestLinkPaths_eq_iff.mp hP).1
  have hvi1_gt : s < P.node ⟨i + 1, by omega⟩ := by
    have := P.node_ge_add ⟨i + 1, by omega⟩
    change P.start + (i + 1) ≤ P.node ⟨i + 1, by omega⟩ at this
    omega
  have hvi1_N : P.node ⟨i + 1, by omega⟩ ≤ N := (P.mem_bounds _).2
  have hvi1_sub : i + 1 ≤ P.node ⟨i + 1, by omega⟩ - s := by
    have := P.node_ge_add ⟨i + 1, by omega⟩
    change P.start + (i + 1) ≤ P.node ⟨i + 1, by omega⟩ at this
    omega
  have hvi_gt : s < P.node ⟨i, by omega⟩ := by
    have := P.node_ge_add ⟨i, by omega⟩
    change P.start + i ≤ P.node ⟨i, by omega⟩ at this
    omega
  have hvi_N : P.node ⟨i, by omega⟩ ≤ N := (P.mem_bounds _).2
  have hvi_sub : i ≤ P.node ⟨i, by omega⟩ - s := by
    have := P.node_ge_add ⟨i, by omega⟩
    change P.start + i ≤ P.node ⟨i, by omega⟩ at this
    omega
  have hmem_L1 : (i + 1, P.node ⟨i + 1, by omega⟩) ∈ LinkLattice s N :=
    mem_linkLattice_iff.mpr ⟨hvi1_gt, hvi1_N, by omega, hvi1_sub⟩
  have hmem_L0 : (i, P.node ⟨i, by omega⟩) ∈ LinkLattice s N :=
    mem_linkLattice_iff.mpr ⟨hvi_gt, hvi_N, hi₁, hvi_sub⟩
  have hi1_D : i + 1 ∈ G.paramLinkSet lam (P.node ⟨i + 1, by omega⟩) :=
    (G.mem_paramLinkSet_iff_mem_lambdaInterval hmem_L1 lam).mpr hlam
  have htake1 : P.take (i + 1) (by omega) ∈
      G.shortestLinkPaths (i + 1) (P.node ⟨i + 1, by omega⟩) :=
    G.shortestLinkPaths_take hP (by omega)
  have htake1_shift : (P.take (i + 1) (by omega)).length (G.shift lam).c =
      G.paramMinDist lam (P.node ⟨i + 1, by omega⟩) := by
    have h1 := (G.mem_shortestLinkPaths_eq_iff.mp htake1).2.2
    have h2 := ((G.mem_paramLinkSet_iff lam hvi1_gt hvi1_N).mp hi1_D).2.2
    rw [G.length_shift_dag lam, h1, h2]
  have hinit_eq : (P.take (i + 1) (by omega)).init = P.take i (by omega) := by
    ext j; simp [DAGPath.node_init, DAGPath.node_take]
  have hsplit := (P.take (i + 1) (by omega)).length_eq_init_add (G.shift lam).c
  rw [hinit_eq, DAGPath.finish_take, DAGPath.finish_take] at hsplit
  have hpred : (G.shift lam).minDist (P.node ⟨i + 1, by omega⟩) ≤
      (G.shift lam).minDist (P.node ⟨i, by omega⟩) +
        (G.shift lam).c (P.node ⟨i, by omega⟩) (P.node ⟨i + 1, by omega⟩) :=
    (G.shift lam).minDist_le_pred (le_of_lt hvi_gt)
      (P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) hvi1_N
  have htake0_ge : (G.shift lam).minDist (P.node ⟨i, by omega⟩) ≤
      (P.take i (by omega)).length (G.shift lam).c :=
    (G.shift lam).minDist_le_length (P.take i (by omega)) (by simp [hPs]) (by simp)
  have htake0_eq : (P.take i (by omega)).length (G.shift lam).c =
      G.paramMinDist lam (P.node ⟨i, by omega⟩) := by
    change (P.take (i + 1) (by omega)).length (G.shift lam).c =
      (G.shift lam).minDist (P.node ⟨i + 1, by omega⟩) at htake1_shift
    change (P.take i (by omega)).length (G.shift lam).c =
      (G.shift lam).minDist (P.node ⟨i, by omega⟩)
    linarith
  have hf_eq : (G.shift lam).minLinkLen i (P.node ⟨i, by omega⟩) =
      G.paramMinDist lam (P.node ⟨i, by omega⟩) :=
    le_antisymm
      (htake0_eq ▸ (G.shift lam).minLinkLen_le_length (P.take i (by omega)) (by simp [hPs])
        (by simp))
      ((G.shift lam).minDist_le_minLinkLen hvi_gt hi₁ hvi_sub)
  have hi_D : i ∈ G.paramLinkSet lam (P.node ⟨i, by omega⟩) := by
    rw [G.mem_paramLinkSet_iff lam hvi_gt hvi_N]
    refine ⟨hi₁, hvi_sub, ?_⟩
    rwa [← G.minLinkLen_shift lam hvi_gt hvi_N hi₁ hvi_sub]
  exact (G.mem_paramLinkSet_iff_mem_lambdaInterval hmem_L0 lam).mp hi_D

/-- **Lemma 4.3 (`l_vertical`, main.tex:864–873)**: for any $(m, n) \in \mathcal{L}_s$ and any
shortest path $P = (v_0, \dots, v_m) \in \mathcal{P}_s^*(m, n)$, the intervals $\Lambda_s(i, v_i)$
are nested downward: $\Lambda_s(j, v_j) \subseteq \Lambda_s(i, v_i)$ for $1 \le i \le j \le m$. -/
theorem lambdaInterval_antitone_along_shortestPath (G : MongeDAG s N) {m n : ℕ}
    {P : DAGPath s N m} (hP : P ∈ G.shortestLinkPaths m n)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    G.lambdaInterval j (P.node ⟨j, by omega⟩) ⊆ G.lambdaInterval i (P.node ⟨i, by omega⟩) := by
  induction j, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hk ih =>
    exact Set.Subset.trans (G.lambdaInterval_step_subset hP (by omega) (by omega)) (ih (by omega))

/-- **Corollary 4.4 (`c_probebound`, main.tex:892–897)**: for any $1 \le m \le M \le N - s - 1$
and any shortest path $P = (v_0, \dots, v_{M + 1}) \in \mathcal{P}_s^*(M + 1, N)$,
$v_{m + 1} \in [s + m + 1 : N - M + m]$ and $\delta_s(m, v_{m + 1}) \le \delta_s(M, N)$. -/
theorem probe_bound_of_shortestPath (G : MongeDAG s N) {m M : ℕ}
    (hm : 1 ≤ m) (hmM : m ≤ M) (hMN : M ≤ N - s - 1)
    {P : DAGPath s N (M + 1)} (hP : P ∈ G.shortestLinkPaths (M + 1) N) :
    let v := P.node ⟨m + 1, by omega⟩
    s + m + 1 ≤ v ∧ v ≤ N - M + m ∧ G.delta m v ≤ G.delta M N ∧
      G.deltaReal m v ≤ G.deltaReal M N := by
  have hPspec := G.mem_shortestLinkPaths_eq_iff.mp hP
  set v := P.node ⟨m + 1, by omega⟩
  have hv_lo : s + m + 1 ≤ v := by
    have h := P.node_ge_add ⟨m + 1, by omega⟩
    change P.start + (m + 1) ≤ v at h
    omega
  have hv_hi : v ≤ N - M + m := by
    have h := P.node_le_sub ⟨m + 1, by omega⟩
    change v + (M + 1 - (m + 1)) ≤ P.finish at h
    omega
  have hsub : G.lambdaInterval (M + 1) N ⊆ G.lambdaInterval (m + 1) v := by
    have h := G.lambdaInterval_antitone_along_shortestPath hP
      (i := m + 1) (j := M + 1) (by omega) (by omega) le_rfl
    have hlast : P.node ⟨M + 1, by omega⟩ = N := hPspec.2.1
    simpa [hlast, v] using h
  have hMlt : M < N - s := Nat.lt_of_le_pred (Nat.sub_pos_of_lt G.hsN) hMN
  have hmem : G.deltaReal M N ∈ G.lambdaInterval (M + 1) N :=
    (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (by omega) hMlt).2
  have hmem_v : G.deltaReal M N ∈ G.lambdaInterval (m + 1) v := hsub hmem
  have hle_ereal : G.delta m v ≤ G.delta M N := by
    rw [G.delta_eq_coe (by omega) hMlt]
    simpa [Nat.add_sub_cancel] using (mem_lambdaInterval_iff G).mp hmem_v |>.1
  have hle_real : G.deltaReal m v ≤ G.deltaReal M N := by
    have h1 := hle_ereal
    rw [G.delta_eq_coe hm (by omega), G.delta_eq_coe (by omega) hMlt, EReal.coe_le_coe_iff] at h1
    exact h1
  exact ⟨hv_lo, hv_hi, hle_ereal, hle_real⟩

/-! ### Parametric Path Reconstruction (Section 4, lines 678–696) -/

/-- Reconstruct a shortest $M$-link $s$-$N$ path in $G_s$ from any $\lambda \in \Lambda_s(M, N)$
by taking the $s$-$N$ tree paths $P$ in $T_s^{\min}(\lambda)$ and $Q$ in $T_s^{\max}(\lambda)$
and forming $Q \oplus_M P$ (Section 4, lines 678–696). -/
noncomputable def reconstructFromLambda (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s) (lam : ℝ) (hlam : lam ∈ G.lambdaInterval M N) :
    DAGPath s N M :=
  let G' := G.shift lam
  have hmem : M ∈ G.paramLinkSet lam N :=
    (G.mem_paramLinkSet_iff_mem_lambdaInterval
      (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, hM₁, hM₂⟩) lam).mpr hlam
  have hIcc := G.paramLinkSet_eq_Icc lam (le_of_lt G.hsN) le_rfl
  have hMbounds : G.paramDMin lam N ≤ M ∧ M ≤ G.paramDMax lam N :=
    Finset.mem_Icc.mp (hIcc ▸ hmem)
  have hd1 : sptDepth s G'.minParent N = G'.dMin N :=
    G'.sptDepth_minParent_eq_dMin (le_of_lt G.hsN) le_rfl
  have hd2 : sptDepth s G'.maxParent N = G'.dMax N :=
    G'.sptDepth_maxParent_eq_dMax (le_of_lt G.hsN) le_rfl
  let P : DAGPath s N (G'.dMin N) :=
    hd1 ▸ G'.sptPath G'.minParent G'.isParentSelection_minParent N (le_of_lt G.hsN) le_rfl
  let Q : DAGPath s N (G'.dMax N) :=
    hd2 ▸ G'.sptPath G'.maxParent G'.isParentSelection_maxParent N (le_of_lt G.hsN) le_rfl
  have hPspec :=
    G'.sptPath_spec G'.minParent G'.isParentSelection_minParent N (le_of_lt G.hsN) le_rfl
  have hQspec :=
    G'.sptPath_spec G'.maxParent G'.isParentSelection_maxParent N (le_of_lt G.hsN) le_rfl
  have hcast_s : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (R : DAGPath s N k₁),
      (hk ▸ R).start = R.start := by
    rintro _ _ rfl _; rfl
  have hcast_f : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (R : DAGPath s N k₁),
      (hk ▸ R).finish = R.finish := by
    rintro _ _ rfl _; rfl
  pathSwapPlus P Q (G'.dMin_pos G.hsN) hMbounds.1 hMbounds.2
    (by rw [hcast_s, hcast_s, hPspec.1, hQspec.1])
    (by rw [hcast_f, hcast_f, hPspec.2.1, hQspec.2.1])

/-- Correctness of parametric path reconstruction (Section 4, lines 689–696):
for any $\lambda \in \Lambda_s(M, N)$, `reconstructFromLambda` produces a path in
$\mathcal{P}_s^*(M, N)$. -/
theorem reconstructFromLambda_mem (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s) (lam : ℝ) (hlam : lam ∈ G.lambdaInterval M N) :
    G.reconstructFromLambda hM₁ hM₂ lam hlam ∈ G.shortestLinkPaths M N := by
  let G' := G.shift lam
  have hmem : M ∈ G.paramLinkSet lam N :=
    (G.mem_paramLinkSet_iff_mem_lambdaInterval
      (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, hM₁, hM₂⟩) lam).mpr hlam
  have hIcc := G.paramLinkSet_eq_Icc lam (le_of_lt G.hsN) le_rfl
  have hMbounds : G.paramDMin lam N ≤ M ∧ M ≤ G.paramDMax lam N :=
    Finset.mem_Icc.mp (hIcc ▸ hmem)
  have hd1 : sptDepth s G'.minParent N = G'.dMin N :=
    G'.sptDepth_minParent_eq_dMin (le_of_lt G.hsN) le_rfl
  have hd2 : sptDepth s G'.maxParent N = G'.dMax N :=
    G'.sptDepth_maxParent_eq_dMax (le_of_lt G.hsN) le_rfl
  let P : DAGPath s N (G'.dMin N) :=
    hd1 ▸ G'.sptPath G'.minParent G'.isParentSelection_minParent N (le_of_lt G.hsN) le_rfl
  let Q : DAGPath s N (G'.dMax N) :=
    hd2 ▸ G'.sptPath G'.maxParent G'.isParentSelection_maxParent N (le_of_lt G.hsN) le_rfl
  have hPspec :=
    G'.sptPath_spec G'.minParent G'.isParentSelection_minParent N (le_of_lt G.hsN) le_rfl
  have hQspec :=
    G'.sptPath_spec G'.maxParent G'.isParentSelection_maxParent N (le_of_lt G.hsN) le_rfl
  have hcast_s : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (R : DAGPath s N k₁),
      (hk ▸ R).start = R.start := by
    rintro _ _ rfl _; rfl
  have hcast_f : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (R : DAGPath s N k₁),
      (hk ▸ R).finish = R.finish := by
    rintro _ _ rfl _; rfl
  have hcast_l : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (R : DAGPath s N k₁),
      (hk ▸ R).length G'.c = R.length G'.c := by rintro _ _ rfl _; rfl
  have hPs : P.start = s := by rw [hcast_s, hPspec.1]
  have hPf : P.finish = N := by rw [hcast_f, hPspec.2.1]
  have hPl : P.length G'.c = G'.minDist N := by rw [hcast_l, hPspec.2.2]
  have hQs : Q.start = s := by rw [hcast_s, hQspec.1]
  have hQf : Q.finish = N := by rw [hcast_f, hQspec.2.1]
  have hQl : Q.length G'.c = G'.minDist N := by rw [hcast_l, hQspec.2.2]
  have hex := G'.shortestPath_exchange G.hsN P hPs hPf hPl Q hQs hQf hQl
    hMbounds.1 hMbounds.2
  rw [← G.shortestLinkPaths_shift lam G.hsN le_rfl hM₁ hM₂]
  exact hex.2.2.2.1

end MongeDAG

end Papers.arxiv_2408_00227
