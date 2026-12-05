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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_00227.Defs
public import Papers.arxiv_2408_00227.LinearDP
public import Papers.arxiv_2408_00227.ParametricSearch
public import Papers.arxiv_2408_00227.PBF
public import Papers.arxiv_2408_00227.SMAWK

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The $m$-Probe, Graph Contraction, and the `Probe` Procedure (Section 5)

This module formalizes Section 5 of Joy Z. Wan (`arXiv:2408.00227`, lines 901–1265):

* `mProbe`: the $m$-probe $r = \min \{ n \in [s + m + 1 : N - M + m] :
  \delta_s(m, n) \le \delta_s(M, N) \}$ (well-defined by Corollary 4.4 `c_probebound`).
* `contractEdge` and `contractDAG`: the contracted Monge DAG $G_{r - 1}$ on $[r - 1 : N]$ with
  source edges $h(j) = \min_{s + m \le i < r} (f_s(m, i) + c_s(i, j))$ for $j \in [r : N]$.
* **Theorem 5.1 (`t_probe`, lines 942–947)**: `contractDAG_monge` and
  `lambdaInterval_contractDAG_eq` — $G_{r - 1}$ is Monge, and whenever
  $\delta_s(m, r) \notin \Lambda_s(M, N)$, $\Lambda_{r - 1}(M - m, N) = \Lambda_s(M, N)$.
* `probe`: cost-tracked (`CostM`) three-phase procedure consisting of exponential search
  (Table 2, lines 1082–1121), binary search (Table 3 & prose line 1134, lines 1126–1160), and
  SMAWK contraction (Table 4, lines 1165–1188).
* **Lemma 5.2 (`l_HoC`, lines 1198–1205)**: `probe_spec` and `probe_complexity` proving exact
  correctness, $O(m(r - s - m + 1) + (N - s + 1)\log_2(r - s - m + 1))$ time, and $O(N)$ space.
-/

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

public section

variable {s N : ℕ}

/-! ### The $m$-Probe and Graph Contraction (Section 5, lines 907–938) -/

namespace MongeDAG

/-- Candidate set $\{ n \in [s + m + 1 : N - M + m] : \delta_s(m, n) \le \delta_s(M, N) \}$
defining the $m$-probe $r$ (Section 5, lines 908–911). -/
noncomputable def mProbeSet (G : MongeDAG s N) (M m : ℕ) : Finset ℕ :=
  let _ := Classical.propDecidable
  (Finset.Icc (s + m + 1) (N - M + m)).filter (fun n ↦ G.deltaReal m n ≤ G.deltaReal M N)

theorem mem_mProbeSet_iff (G : MongeDAG s N) {M m n : ℕ} :
    n ∈ G.mProbeSet M m ↔
      s + m + 1 ≤ n ∧ n ≤ N - M + m ∧ G.deltaReal m n ≤ G.deltaReal M N := by
  simp [mProbeSet, and_assoc]

/-- The candidate set `mProbeSet` is nonempty by Corollary 4.4 (`c_probebound`, lines 910–911). -/
theorem mProbeSet_nonempty (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    (G.mProbeSet M m).Nonempty := by
  obtain ⟨P, hP⟩ := G.exists_shortestLinkPath G.hsN le_rfl (m := M + 1) (by omega) (by omega)
  have hpb := G.probe_bound_of_shortestPath (by omega : 1 ≤ m) (by omega : m ≤ M) hM₂ hP
  exact ⟨P.node ⟨m + 1, by omega⟩, G.mem_mProbeSet_iff.mpr ⟨hpb.1, hpb.2.1, hpb.2.2.2⟩⟩

/-- The $m$-probe $r$ of $G_s$ (Section 5, lines 908–911): the least
$r \in [s + m + 1 : N - M + m]$ such that $\delta_s(m, r) \le \delta_s(M, N)$. -/
noncomputable def mProbe (G : MongeDAG s N) (M m : ℕ)
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) : ℕ :=
  (G.mProbeSet M m).min' (G.mProbeSet_nonempty hM₁ hM₂ hm₁ hm₂)

theorem mProbe_mem (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    G.mProbe M m hM₁ hM₂ hm₁ hm₂ ∈ G.mProbeSet M m :=
  Finset.min'_mem _ _

theorem mProbe_ge (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    s + m + 1 ≤ G.mProbe M m hM₁ hM₂ hm₁ hm₂ :=
  (G.mem_mProbeSet_iff.mp (G.mProbe_mem hM₁ hM₂ hm₁ hm₂)).1

theorem mProbe_le (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    G.mProbe M m hM₁ hM₂ hm₁ hm₂ ≤ N - M + m :=
  (G.mem_mProbeSet_iff.mp (G.mProbe_mem hM₁ hM₂ hm₁ hm₂)).2.1

theorem mProbe_deltaReal_le (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    G.deltaReal m (G.mProbe M m hM₁ hM₂ hm₁ hm₂) ≤ G.deltaReal M N :=
  (G.mem_mProbeSet_iff.mp (G.mProbe_mem hM₁ hM₂ hm₁ hm₂)).2.2

theorem mProbe_le_of_deltaReal_le (G : MongeDAG s N) {M m n : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (hn₁ : s + m + 1 ≤ n) (hn₂ : n ≤ N - M + m) (hle : G.deltaReal m n ≤ G.deltaReal M N) :
    G.mProbe M m hM₁ hM₂ hm₁ hm₂ ≤ n :=
  Finset.min'_le _ n (G.mem_mProbeSet_iff.mpr ⟨hn₁, hn₂, hle⟩)

theorem lt_mProbe_deltaReal_gt (G : MongeDAG s N) {M m n : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (hn₁ : s + m + 1 ≤ n) (hlt : n < G.mProbe M m hM₁ hM₂ hm₁ hm₂) :
    G.deltaReal M N < G.deltaReal m n := by
  by_contra hle
  push Not at hle
  have hrle := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  have h := G.mProbe_le_of_deltaReal_le hM₁ hM₂ hm₁ hm₂ hn₁ (by omega) hle
  omega

/-- Contraction source edge length $h(j) = \min_{s + m \le i < r} (f_s(m, i) + c_s(i, j))$
(Section 5, lines 916–920). -/
noncomputable def contractEdge (G : MongeDAG s N) (m r : ℕ) (hr : s + m < r) (j : ℕ) : ℝ :=
  (Finset.Ico (s + m) r).inf' (Finset.nonempty_Ico.mpr hr) (fun i ↦ G.minLinkLen m i + G.c i j)

theorem contractEdge_le (G : MongeDAG s N) {m r i : ℕ} (hr : s + m < r)
    (hi₁ : s + m ≤ i) (hi₂ : i < r) (j : ℕ) :
    G.contractEdge m r hr j ≤ G.minLinkLen m i + G.c i j :=
  Finset.inf'_le (f := fun u ↦ G.minLinkLen m u + G.c u j) (Finset.mem_Ico.mpr ⟨hi₁, hi₂⟩)

theorem exists_contractEdge_attained (G : MongeDAG s N) {m r : ℕ} (hr : s + m < r) (j : ℕ) :
    ∃ i, s + m ≤ i ∧ i < r ∧ G.contractEdge m r hr j = G.minLinkLen m i + G.c i j := by
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_Ico.mpr hr) (fun u ↦ G.minLinkLen m u + G.c u j)
  rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
  exact ⟨i, h1, h2, heq⟩

/-- **Theorem 5.1, Part 1 (`t_probe`, main.tex:943 & 951–975)**: the contracted DAG $G_{r - 1}$
on $[r - 1 : N]$ with edge weights $h(j)$ out of $r - 1$ and $c_s$ elsewhere is a Monge DAG. -/
noncomputable def contractDAG (G : MongeDAG s N) (m r : ℕ)
    (hm : 1 ≤ m) (hr : s + m < r) (hrN : r < N) : MongeDAG (r - 1) N where
  hs := by have := G.hs; omega
  hsN := by omega
  c i j := if i = r - 1 then G.contractEdge m r hr j else G.c i j
  monge := by
    intro i₁ i₂ j₁ j₂ hi₁ h12 h2j1 hj12 hj2N
    have hi₂_ne : i₂ ≠ r - 1 := by omega
    by_cases h1 : i₁ = r - 1
    · simp only [h1, ite_true, hi₂_ne, ite_false]
      obtain ⟨i, hi_lo, hi_hi, hi_eq⟩ := G.exists_contractEdge_attained hr j₂
      have hj1_le := G.contractEdge_le hr hi_lo hi_hi j₁
      have hm_ineq := G.monge (by omega : s ≤ i) (by omega : i < i₂) h2j1 hj12 hj2N
      linarith
    · simp only [h1, hi₂_ne, ite_false]
      exact G.monge (by omega : s ≤ i₁) h12 h2j1 hj12 hj2N

theorem contractDAG_c_root (G : MongeDAG s N) {m r : ℕ}
    (hm : 1 ≤ m) (hr : s + m < r) (hrN : r < N) (j : ℕ) :
    (G.contractDAG m r hm hr hrN).c (r - 1) j = G.contractEdge m r hr j := by
  simp [contractDAG]

theorem contractDAG_c_other (G : MongeDAG s N) {m r i : ℕ}
    (hm : 1 ≤ m) (hr : s + m < r) (hrN : r < N) (hi : i ≠ r - 1) (j : ℕ) :
    (G.contractDAG m r hm hr hrN).c i j = G.c i j := by
  simp [contractDAG, hi]

/-- Explicit statement of **Theorem 5.1, Part 1 (`t_probe`, main.tex:943)**: the contracted
edge-length function satisfies the Monge inequality on $[r - 1 : N]$. -/
theorem contractDAG_monge (G : MongeDAG s N) {m r : ℕ}
    (hm : 1 ≤ m) (hr : s + m < r) (hrN : r < N) :
    ∀ {i₁ i₂ j₁ j₂}, r - 1 ≤ i₁ → i₁ < i₂ → i₂ < j₁ → j₁ < j₂ → j₂ ≤ N →
      (G.contractDAG m r hm hr hrN).c i₁ j₁ + (G.contractDAG m r hm hr hrN).c i₂ j₂ ≤
      (G.contractDAG m r hm hr hrN).c i₁ j₂ + (G.contractDAG m r hm hr hrN).c i₂ j₁ :=
  fun h1 h2 h3 h4 h5 ↦ (G.contractDAG m r hm hr hrN).monge h1 h2 h3 h4 h5

/-! ### Theorem 5.1, Part 2: Preservation of $\Lambda_s(M, N)$ under Contraction -/

/-- Along any shortest $M'$-link $s$-$N$ path $Q = (v_0, \dots, v_{M'})$ with
$M' \in [M - 1 : M + 1]$, if $\delta_s(m, r) \notin \Lambda_s(M, N)$ then $v_m < r \le v_{m + 1}$
(Section 5, lines 991–1005). -/
private theorem probe_path_straddle (G : MongeDAG s N) {M m M' : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (hnot : G.deltaReal m (G.mProbe M m hM₁ hM₂ hm₁ hm₂) ∉ G.lambdaInterval M N)
    (hM'₁ : M - 1 ≤ M') (hM'₂ : M' ≤ M + 1)
    {Q : DAGPath s N M'} (hQ : Q ∈ G.shortestLinkPaths M' N) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    Q.node ⟨m, by omega⟩ < r ∧ r ≤ Q.node ⟨m + 1, by omega⟩ := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  have hr_ge : s + m + 1 ≤ r := G.mProbe_ge hM₁ hM₂ hm₁ hm₂
  have hr_le : r ≤ N - M + m := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  have hr_dle : G.deltaReal m r ≤ G.deltaReal M N := G.mProbe_deltaReal_le hM₁ hM₂ hm₁ hm₂
  have hr_lt : G.deltaReal m r < G.deltaReal (M - 1) N := by
    by_contra hge
    push Not at hge
    apply hnot
    rw [mem_lambdaInterval_iff, G.delta_eq_coe (by omega) (by omega),
      G.delta_eq_coe (by omega) (by omega)]
    exact ⟨EReal.coe_le_coe_iff.mpr hge, EReal.coe_le_coe_iff.mpr hr_dle⟩
  have hQspec := G.mem_shortestLinkPaths_eq_iff.mp hQ
  set vm := Q.node ⟨m, by omega⟩
  set vm1 := Q.node ⟨m + 1, by omega⟩
  have hvm_ge : s + m ≤ vm := by
    have h := Q.node_ge_add ⟨m, by omega⟩
    change Q.start + m ≤ vm at h; omega
  have hvm1_ge : s + m + 1 ≤ vm1 := by
    have h := Q.node_ge_add ⟨m + 1, by omega⟩
    change Q.start + (m + 1) ≤ vm1 at h; omega
  have hvm_lt_vm1 : vm < vm1 := Q.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
  have hvm1_le_N : vm1 ≤ N := (Q.mem_bounds _).2
  have hvm_le_N : vm ≤ N := (Q.mem_bounds _).2
  constructor
  · -- Prove `vm < r`
    by_cases hbase : vm = s + m
    · omega
    · have hvm_gt : s + m + 1 ≤ vm := by omega
      have hsub : G.lambdaInterval M' N ⊆ G.lambdaInterval m vm := by
        have h := G.lambdaInterval_antitone_along_shortestPath hQ (i := m) (j := M')
          (by omega) (by omega) le_rfl
        have hlast : Q.node ⟨M', by omega⟩ = N := hQspec.2.1
        simpa [hlast, vm] using h
      have hge_M1 : G.deltaReal (M - 1) N ≤ G.deltaReal m vm := by
        have hmem_m : G.deltaReal (M - 1) N ∈ G.lambdaInterval m vm ∨
            G.deltaReal M N ∈ G.lambdaInterval m vm := by
          by_cases hM'eq : M' = M + 1
          · right
            subst hM'eq
            exact hsub (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (by omega) (by omega)).2
          · left
            have hM'le : M' ≤ M := by omega
            rcases eq_or_lt_of_le hM'₁ with rfl | hgt
            · exact hsub (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (by omega) (by omega)).1
            · have hM'eqM : M' = M := by omega
              rw [hM'eqM] at hsub
              have hmemM := (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (m := M - 1)
                (by omega) (by omega)).2
              rw [show M - 1 + 1 = M by omega] at hmemM
              exact hsub hmemM
        rcases hmem_m with hmem | hmem
        · have h2 := (G.mem_lambdaInterval_iff.mp hmem).2
          rw [G.delta_eq_coe (by omega) (by omega)] at h2
          exact EReal.coe_le_coe_iff.mp h2
        · have h2 := (G.mem_lambdaInterval_iff.mp hmem).2
          rw [G.delta_eq_coe (by omega) (by omega)] at h2
          have h3 := EReal.coe_le_coe_iff.mp h2
          have hmono := G.deltaReal_mono_links G.hsN le_rfl (by omega : 1 ≤ M - 1) (by omega)
            (by omega : M < N - s)
          exact le_trans hmono h3
      by_contra hge
      push Not at hge
      have hanti := G.deltaReal_anti_node (by omega : 1 ≤ m) hr_ge hge hvm_le_N
      linarith
  · -- Prove `r ≤ vm1`
    by_cases hbig : N - M + m < vm1
    · omega
    · have hvm1_le : vm1 ≤ N - M + m := by omega
      have hsub : G.lambdaInterval M' N ⊆ G.lambdaInterval (m + 1) vm1 := by
        have h := G.lambdaInterval_antitone_along_shortestPath hQ (i := m + 1) (j := M')
          (by omega) (by omega) le_rfl
        have hlast : Q.node ⟨M', by omega⟩ = N := hQspec.2.1
        simpa [hlast, vm1] using h
      have hmem : G.deltaReal (M' - 1) N ∈ G.lambdaInterval (m + 1) vm1 := by
        have hM'1_mem : G.deltaReal (M' - 1) N ∈ G.lambdaInterval M' N := by
          have h1 := (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (m := M' - 1)
            (by omega) (by omega)).2
          rwa [show M' - 1 + 1 = M' by omega] at h1
        exact hsub hM'1_mem
      have h1 := (G.mem_lambdaInterval_iff.mp hmem).1
      rw [show m + 1 - 1 = m by omega, G.delta_eq_coe (by omega) (by omega)] at h1
      have hle1 : G.deltaReal m vm1 ≤ G.deltaReal (M' - 1) N := EReal.coe_le_coe_iff.mp h1
      have hle2 : G.deltaReal (M' - 1) N ≤ G.deltaReal M N :=
        G.deltaReal_mono_links G.hsN le_rfl (by omega) (by omega) (by omega)
      exact G.mProbe_le_of_deltaReal_le hM₁ hM₂ hm₁ hm₂ hvm1_ge hvm1_le (le_trans hle1 hle2)

/-- For $M' \in [M - 1 : M + 1]$, if $\delta_s(m, r) \notin \Lambda_s(M, N)$ then the shortest
$(M' - m)$-link $(r - 1)$-$N$ path length in $G_{r - 1}$ equals $f_s(M', N)$ in $G_s$
(Section 5, lines 982–1031). -/
theorem minLinkLen_contractDAG_eq (G : MongeDAG s N) {M m M' : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (hnot : G.deltaReal m (G.mProbe M m hM₁ hM₂ hm₁ hm₂) ∉ G.lambdaInterval M N)
    (hM'₁ : M - 1 ≤ M') (hM'₂ : M' ≤ M + 1) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    let hr : s + m < r := by have := G.mProbe_ge hM₁ hM₂ hm₁ hm₂; omega
    let hrN : r < N := by have := G.mProbe_le hM₁ hM₂ hm₁ hm₂; omega
    (G.contractDAG m r (by omega) hr hrN).minLinkLen (M' - m) N = G.minLinkLen M' N := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  have hr : s + m < r := by have := G.mProbe_ge hM₁ hM₂ hm₁ hm₂; omega
  have hrN : r < N := by have := G.mProbe_le hM₁ hM₂ hm₁ hm₂; omega
  have hr_le : r ≤ N - M + m := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  let Gr := G.contractDAG m r (by omega) hr hrN
  apply le_antisymm
  · -- `Gr.minLinkLen (M' - m) N ≤ G.minLinkLen M' N`
    obtain ⟨Q, hQmem⟩ := G.exists_shortestLinkPath G.hsN le_rfl (m := M') (by omega) (by omega)
    obtain ⟨hQs, hQn, hQl⟩ := G.mem_shortestLinkPaths_eq_iff.mp hQmem
    have hstr := G.probe_path_straddle hM₁ hM₂ hm₁ hm₂ hnot hM'₁ hM'₂ hQmem
    set vm := Q.node ⟨m, by omega⟩
    set vm1 := Q.node ⟨m + 1, by omega⟩
    have hvm_ge : s + m ≤ vm := by
      have h := Q.node_ge_add ⟨m, by omega⟩
      change Q.start + m ≤ vm at h; omega
    let Q' : DAGPath (r - 1) N (M' - m) :=
      { node := fun i ↦ if i.val = 0 then r - 1 else Q.node ⟨m + i.val, by omega⟩
        strictMono := by
          intro a b hab
          by_cases ha : a.val = 0
          · have hb : b.val ≠ 0 := by omega
            simp only [ha, hb, ite_true, ite_false]
            have h1 : vm1 ≤ Q.node ⟨m + b.val, by omega⟩ :=
              Q.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
            omega
          · have hb : b.val ≠ 0 := by omega
            simp only [ha, hb, ite_false]
            exact Q.strictMono (Fin.mk_lt_mk.mpr (by omega))
        start_ge := by simp
        end_le := by
          have hne : (Fin.last (M' - m)).val ≠ 0 := by simp; omega
          simp only [hne, ite_false]
          exact (Q.mem_bounds _).2 }
    have hQ's : Q'.start = r - 1 := by
      change Q'.node 0 = r - 1
      simp [Q']
    have hQ'f : Q'.finish = N := by
      have hne : (Fin.last (M' - m)).val ≠ 0 := by simp; omega
      have heq : (⟨m + (Fin.last (M' - m)).val, by omega⟩ : Fin (M' + 1)) = Fin.last M' := by
        ext; simp; omega
      change Q'.node (Fin.last (M' - m)) = N
      simp only [Q', hne, ite_false, heq]
      exact hQn
    have hQ'len : Q'.length Gr.c ≤ Q.length G.c := by
      -- Split `Q'` at step 0 vs `≥ 1`
      have hsplit_Q' :
          Q'.length Gr.c = Gr.c (r - 1) vm1 + (Q.drop (m + 1) (by omega)).length G.c := by
        simp only [DAGPath.length_eq_sum]
        have hk : M' - m = (M' - (m + 1)) + 1 := by omega
        have hsum_cast :
            ∑ i : Fin (M' - m), Gr.c (Q'.node i.castSucc) (Q'.node i.succ) =
              Gr.c (Q'.node ⟨0, by omega⟩) (Q'.node ⟨1, by omega⟩) +
              ∑ j : Fin (M' - (m + 1)),
                Gr.c (Q'.node ⟨j.val + 1, by omega⟩) (Q'.node ⟨j.val + 2, by omega⟩) := by
          have h1 := Finset.sum_equiv (finCongr hk) (s := Finset.univ) (t := Finset.univ)
            (f := fun i : Fin (M' - m) ↦ Gr.c (Q'.node i.castSucc) (Q'.node i.succ))
            (g := fun i : Fin (M' - (m + 1) + 1) ↦
              Gr.c (Q'.node ⟨i.val, by omega⟩) (Q'.node ⟨i.val + 1, by omega⟩))
            (fun _ ↦ by simp) (fun i _ ↦ rfl)
          rw [h1, Fin.sum_univ_succ]
          rfl
        rw [hsum_cast]
        have hhead : Gr.c (Q'.node ⟨0, by omega⟩) (Q'.node ⟨1, by omega⟩) = Gr.c (r - 1) vm1 := by
          simp [Q', vm1]
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgt : Q.node ⟨m + (j.val + 1), by omega⟩ ≠ r - 1 := by
          have h1 : vm1 ≤ Q.node ⟨m + (j.val + 1), by omega⟩ :=
            Q.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
        simp only [Q', Nat.succ_ne_zero, ite_false, Gr, contractDAG_c_other G (by omega) hr hrN
          hgt, DAGPath.node_drop]
        congr 2 <;> ext <;> simp <;> omega
      have hfirst : Gr.c (r - 1) vm1 ≤ (Q.take (m + 1) (by omega)).length G.c := by
        have hce : Gr.c (r - 1) vm1 ≤ G.minLinkLen m vm + G.c vm vm1 := by
          rw [contractDAG_c_root]
          exact G.contractEdge_le hr hvm_ge hstr.1 vm1
        have hinit : (Q.take (m + 1) (by omega)).init = Q.take m (by omega) := by
          ext i; simp [DAGPath.node_init, DAGPath.node_take]
        have hlen1 := (Q.take (m + 1) (by omega)).length_eq_init_add G.c
        rw [hinit, DAGPath.finish_take, DAGPath.finish_take] at hlen1
        have hml := G.minLinkLen_le_length (Q.take m (by omega)) (n := vm) (by simp [hQs])
          (by simp [vm])
        linarith
      have hQsplit := Q.length_take_add_drop G.c (m + 1) (by omega)
      linarith
    calc Gr.minLinkLen (M' - m) N
        ≤ Q'.length Gr.c := Gr.minLinkLen_le_length Q' hQ's hQ'f
      _ ≤ Q.length G.c := hQ'len
      _ = G.minLinkLen M' N := hQl
  · -- `G.minLinkLen M' N ≤ Gr.minLinkLen (M' - m) N`
    obtain ⟨P, hPmem⟩ := Gr.exists_shortestLinkPath Gr.hsN le_rfl (m := M' - m)
      (by omega) (by omega)
    obtain ⟨hPs, hPn, hPl⟩ := Gr.mem_shortestLinkPaths_eq_iff.mp hPmem
    set u1 := P.node ⟨1, by omega⟩
    have hu1_ge : r ≤ u1 := by
      have h := P.strictMono
        (show (⟨0, by omega⟩ : Fin (M' - m + 1)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      change P.start < u1 at h; omega
    obtain ⟨i, hi_lo, hi_hi, hi_eq⟩ := G.exists_contractEdge_attained hr u1
    obtain ⟨R, hRmem⟩ := G.exists_shortestLinkPath (m := m) (n := i)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hRs, hRi, hRl⟩ := G.mem_shortestLinkPaths_eq_iff.mp hRmem
    let P' : DAGPath s N M' :=
      { node := fun j ↦
          if hj : j.val ≤ m then R.node ⟨j.val, by omega⟩
          else P.node ⟨j.val - m, by omega⟩
        strictMono := by
          intro a b hab
          by_cases ha : a.val ≤ m
          · by_cases hb : b.val ≤ m
            · simp only [ha, hb, dite_true]
              exact R.strictMono (Fin.mk_lt_mk.mpr hab)
            · simp only [ha, hb, dite_true, dite_false]
              have h1 : R.node ⟨a.val, by omega⟩ ≤ i := by
                rw [← hRi]
                exact R.strictMono.monotone (Fin.le_last _)
              have h2 : u1 ≤ P.node ⟨b.val - m, by omega⟩ :=
                P.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
              omega
          · have hb : ¬ b.val ≤ m := by omega
            simp only [ha, hb, dite_false]
            exact P.strictMono (Fin.mk_lt_mk.mpr (by omega))
        start_ge := by
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_le, ↓reduceDIte, Fin.zero_eta]
          exact R.start_ge
        end_le := by
          have hne : ¬ (Fin.last M').val ≤ m := by simp; omega
          simp only [hne, dite_false]
          exact (P.mem_bounds _).2 }
    have hP's : P'.start = s := by
      change P'.node 0 = s
      have h0 : P'.node 0 = R.node 0 := by simp [P']
      rw [h0]
      exact hRs
    have hP'f : P'.finish = N := by
      have hne : ¬ (Fin.last M').val ≤ m := by simp; omega
      have heq : (⟨(Fin.last M').val - m, by omega⟩ : Fin (M' - m + 1)) = Fin.last (M' - m) := by
        ext; simp
      change P'.node (Fin.last M') = N
      simp only [P', hne, dite_false, heq]
      exact hPn
    have hP'len : P'.length G.c = P.length Gr.c := by
      have htake_eq : P'.take m (by omega) = R := by
        ext j; simp [P', show j.val ≤ m by omega]
      have htake1_init : (P'.take (m + 1) (by omega)).init = R := by
        ext j; simp [P', show j.val ≤ m by omega]
      have htake1_len : (P'.take (m + 1) (by omega)).length G.c = Gr.c (r - 1) u1 := by
        have h1 := (P'.take (m + 1) (by omega)).length_eq_init_add G.c
        rw [htake1_init, hRi, hRl] at h1
        have hfin : (P'.take (m + 1) (by omega)).finish = u1 := by
          have hne : ¬ m + 1 ≤ m := by omega
          simp [DAGPath.finish_take, P', hne, u1]
        rw [hfin] at h1
        rw [h1, contractDAG_c_root, hi_eq]
      have hdrop_len : (P'.drop (m + 1) (by omega)).length G.c =
          (P.drop 1 (by omega)).length Gr.c := by
        simp only [DAGPath.length_eq_sum]
        have hk : M' - (m + 1) = M' - m - 1 := by omega
        refine Finset.sum_equiv (finCongr hk) (fun _ ↦ by simp) ?_
        intro j _
        have h1 : ¬ m + 1 + j.val ≤ m := by omega
        have h2 : ¬ m + 1 + (j.val + 1) ≤ m := by omega
        have hne : P.node ⟨1 + j.val, by omega⟩ ≠ r - 1 := by
          have := P.strictMono.monotone (show (⟨1, by omega⟩ : Fin (M' - m + 1)) ≤
            ⟨1 + j.val, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
          change u1 ≤ P.node ⟨1 + j.val, by omega⟩ at this
          omega
        simp only [DAGPath.node_drop, P', h1, h2, dite_false, Fin.val_castSucc, Fin.val_succ,
          finCongr_apply, Fin.val_cast, Gr, contractDAG_c_other G (by omega) hr hrN hne]
        congr 2 <;> ext <;> simp <;> omega
      have hPsplit : P.length Gr.c = Gr.c (r - 1) u1 + (P.drop 1 (by omega)).length Gr.c := by
        have h := P.length_take_add_drop Gr.c 1 (by omega)
        have ht1 : (P.take 1 (by omega)).length Gr.c = Gr.c (r - 1) u1 := by
          simp only [DAGPath.length_eq_sum, Fin.sum_univ_one, DAGPath.node_take, Fin.val_castSucc,
            Fin.val_succ, Fin.val_zero, zero_add]
          exact congrArg (fun a ↦ Gr.c a u1) hPs
        linarith
      have hP'split := P'.length_take_add_drop G.c (m + 1) (by omega)
      linarith
    calc G.minLinkLen M' N
        ≤ P'.length G.c := G.minLinkLen_le_length P' hP's hP'f
      _ = P.length Gr.c := hP'len
      _ = Gr.minLinkLen (M' - m) N := hPl

/-- **Theorem 5.1, Part 2 (`t_probe`, main.tex:943–946)**: if
$\delta_s(m, r) \notin \Lambda_s(M, N)$, then $\Lambda_{r - 1}(M - m, N)$ in the contracted
Monge DAG $G_{r - 1}$ coincides with $\Lambda_s(M, N)$ in $G_s$. -/
theorem lambdaInterval_contractDAG_eq (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (hnot : G.deltaReal m (G.mProbe M m hM₁ hM₂ hm₁ hm₂) ∉ G.lambdaInterval M N) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    let hr : s + m < r := by have := G.mProbe_ge hM₁ hM₂ hm₁ hm₂; omega
    let hrN : r < N := by have := G.mProbe_le hM₁ hM₂ hm₁ hm₂; omega
    (G.contractDAG m r (by omega) hr hrN).lambdaInterval (M - m) N = G.lambdaInterval M N := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  have hr : s + m < r := by have := G.mProbe_ge hM₁ hM₂ hm₁ hm₂; omega
  have hr_le : r ≤ N - M + m := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  have hrN : r < N := by omega
  set Gr := G.contractDAG m r (by omega) hr hrN
  have hf_m1 : Gr.minLinkLen (M - m - 1) N = G.minLinkLen (M - 1) N := by
    have h := G.minLinkLen_contractDAG_eq hM₁ hM₂ hm₁ hm₂ hnot (M' := M - 1) le_rfl (by omega)
    dsimp only at h
    rwa [show M - 1 - m = M - m - 1 by omega] at h
  have hf_0 : Gr.minLinkLen (M - m) N = G.minLinkLen M N :=
    G.minLinkLen_contractDAG_eq hM₁ hM₂ hm₁ hm₂ hnot (M' := M) (by omega) (by omega)
  have hf_p1 : Gr.minLinkLen (M - m + 1) N = G.minLinkLen (M + 1) N := by
    have h := G.minLinkLen_contractDAG_eq hM₁ hM₂ hm₁ hm₂ hnot (M' := M + 1) (by omega) le_rfl
    dsimp only at h
    rwa [show M + 1 - m = M - m + 1 by omega] at h
  have hd_lo : Gr.delta (M - m - 1) N = G.delta (M - 1) N := by
    rw [Gr.delta_eq_coe (by omega) (by omega), G.delta_eq_coe (by omega) (by omega)]
    congr 1
    change Gr.minLinkLen (M - m - 1 + 1) N - Gr.minLinkLen (M - m - 1) N =
      G.minLinkLen (M - 1 + 1) N - G.minLinkLen (M - 1) N
    rw [show M - m - 1 + 1 = M - m by omega, show M - 1 + 1 = M by omega, hf_0, hf_m1]
  have hd_hi : Gr.delta (M - m) N = G.delta M N := by
    rw [Gr.delta_eq_coe (by omega) (by omega), G.delta_eq_coe (by omega) (by omega)]
    congr 1
    change Gr.minLinkLen (M - m + 1) N - Gr.minLinkLen (M - m) N =
      G.minLinkLen (M + 1) N - G.minLinkLen M N
    rw [hf_p1, hf_0]
  ext lam
  change lam ∈ Gr.lambdaInterval (M - m) N ↔ lam ∈ G.lambdaInterval M N
  simp only [mem_lambdaInterval_iff, hd_lo, hd_hi]

end MongeDAG

/-! ### Executable `Probe` Procedure (Section 5, Tables 2–4, lines 1037–1188) -/

/-- Outcome of `probe G M m`: either a direct hit `lam ∈ Λ_s(M, N)`, or a contraction at the
$m$-probe `r` returning the new source edge array `h` of size `N - r + 1`. -/
inductive ProbeResult where
  /-- Direct hit returning $\lambda \in \Lambda_s(M, N)$. -/
  | hit (lam : ℝ)
  /-- Contraction at $m$-probe $r$, with `h[j - r] = h(j)` for $j \in [r : N]$. -/
  | contracted (r : ℕ) (h : Array ℝ)

/-- Intermediate result of the exponential search phase (Table 2). -/
private inductive ExpSearchResult where
  | hit (lam : ℝ)
  | bracket (nLo nHi : ℕ) (f fBar : Array ℝ)

/-- Phase 1: Exponential search loop (Section 5, Table 2, lines 1082–1121). -/
private noncomputable def expSearchLoop (G : MongeDAG s N) (M m nLo nHi len : ℕ) :
    CostM ExpSearchResult :=
  let n := min (nLo + len) nHi
  if _hstep : nLo < n then do
    let (f, fBar) ← pbf G m n
    let lam := shiftedGet fBar (s + m + 1) n - shiftedGet f (s + m) n
    let M' ← CostM.withLiveSpace (f.size + fBar.size) (computeParamDMin G lam)
    CostM.tickBoth 1 (f.size + fBar.size)
    if M' = M then
      pure (.hit lam)
    else if M < M' then
      expSearchLoop G M m n nHi (2 * len)
    else
      pure (.bracket nLo n f fBar)
  else do
    CostM.tickBoth 1 0
    pure (.hit 0)
termination_by nHi - nLo

/-- Intermediate result of the binary search phase (Table 3 & prose line 1134). -/
private inductive BinSearchResult where
  | hit (lam : ℝ)
  | contract (r : ℕ)

/-- Phase 2: Binary search loop (Section 5, Table 3 & prose line 1134, lines 1126–1160). -/
private noncomputable def binSearchLoop (G : MongeDAG s N) (M m nLo nHi : ℕ)
    (f fBar : Array ℝ) : CostM BinSearchResult :=
  if _hgap : 1 < nHi - nLo then do
    let mid := (nLo + nHi + 1) / 2
    let lam := shiftedGet fBar (s + m + 1) mid - shiftedGet f (s + m) mid
    let M' ← CostM.withLiveSpace (f.size + fBar.size) (computeParamDMin G lam)
    CostM.tickBoth 1 (f.size + fBar.size)
    if M' = M then
      pure (.hit lam)
    else if M < M' then
      binSearchLoop G M m mid nHi f fBar
    else
      binSearchLoop G M m nLo mid f fBar
  else do
    let lam := shiftedGet fBar (s + m + 1) nHi - shiftedGet f (s + m) nHi
    let M'' ← CostM.withLiveSpace (f.size + fBar.size) (computeParamDMax G lam)
    CostM.tickBoth 1 (f.size + fBar.size)
    if M ≤ M'' then
      pure (.hit lam)
    else
      pure (.contract nHi)
termination_by nHi - nLo

/-- Phase 3: Contraction via SMAWK (Section 5, Table 4, lines 1165–1188). -/
private noncomputable def contractPhase (G : MongeDAG s N) (m r : ℕ) (f : Array ℝ) :
    CostM (Array ℝ) := do
  let rows := rangeList (s + m) (r - 1)
  let cols := rangeArray r N
  let idx ← CostM.withLiveSpace f.size
    (smawkColMin .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j) rows cols)
  let h : Array ℝ := Array.ofFn (fun t : Fin (N - r + 1) ↦
    let i := if ht : t.val < idx.size then idx[t.val] else s + m
    shiftedGet f (s + m) i + G.c i (r + t.val))
  CostM.tickBoth (N - r + 1) (f.size + idx.size + h.size)
  pure h

/-- Full three-phase **`Probe(s, m)`** procedure (Section 5, Tables 2–4, lines 1037–1188). -/
noncomputable def probe (G : MongeDAG s N) (M m : ℕ) : CostM ProbeResult := do
  let expRes ← expSearchLoop G M m (s + m) (N - M + m) 1
  match expRes with
  | .hit lam => pure (.hit lam)
  | .bracket nLo nHi f fBar =>
    let binRes ← binSearchLoop G M m nLo nHi f fBar
    match binRes with
    | .hit lam => pure (.hit lam)
    | .contract r =>
      let h ← contractPhase G m r f
      pure (.contracted r h)

/-! ### Correctness and Complexity Proofs for `probe` (Lemma 5.2 `l_HoC`) -/

private theorem paramDMin_eq_mem_lambdaInterval (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s) (lam : ℝ) (heq : G.paramDMin lam N = M) :
    lam ∈ G.lambdaInterval M N := by
  have hmem : M ∈ G.paramLinkSet lam N := by
    rw [G.paramLinkSet_eq_Icc lam (le_of_lt G.hsN) le_rfl, Finset.mem_Icc]
    exact ⟨le_of_eq heq, heq ▸ (G.shift lam).dMin_le_dMax (le_of_lt G.hsN)⟩
  exact (G.mem_paramLinkSet_iff_mem_lambdaInterval
    (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, hM₁, hM₂⟩) lam).mp hmem

private theorem paramDMin_le_iff_deltaReal_le (G : MongeDAG s N) {M : ℕ}
    (hM₁ : 1 ≤ M) (hM₂ : M ≤ N - s - 1) (lam : ℝ) :
    G.paramDMin lam N ≤ M ↔ lam ≤ G.deltaReal M N := by
  rw [G.paramDMin_le_iff (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, hM₁, by omega⟩) lam,
    G.delta_eq_coe hM₁ (by omega), EReal.coe_le_coe_iff]

private theorem expSearchLoop_step_eq (G : MongeDAG s N) (M m nLo nHi len : ℕ)
    (hstep : nLo < min (nLo + len) nHi) :
    expSearchLoop G M m nLo nHi len = (do
      let n := min (nLo + len) nHi
      let (f, fBar) ← pbf G m n
      let lam := shiftedGet fBar (s + m + 1) n - shiftedGet f (s + m) n
      let M' ← CostM.withLiveSpace (f.size + fBar.size) (computeParamDMin G lam)
      CostM.tickBoth 1 (f.size + fBar.size)
      if M' = M then pure (.hit lam)
      else if M < M' then expSearchLoop G M m n nHi (2 * len)
      else pure (.bracket nLo n f fBar)) := by
  conv_lhs => unfold expSearchLoop
  simp only [dite_eq_left hstep]

private theorem expSearchLoop_spec (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ Nat.clog 2 (G.mProbe M m hM₁ hM₂ hm₁ hm₂ - s - m + 1)) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    let k := Nat.clog 2 (r - s - m + 1)
    let out := expSearchLoop G M m (s + m - 1 + 2 ^ (j - 1)) (N - M + m) (2 ^ (j - 1))
    (match out.ret with
     | .hit lam => lam ∈ G.lambdaInterval M N
     | .bracket nLo nHi f fBar =>
       s + m ≤ nLo ∧ nLo < r ∧ r ≤ nHi ∧ nHi ≤ N - M + m ∧
       nHi - nLo ≤ 2 ^ (k - 1) ∧
       (∃ hsz1 : f.size = nHi - s + 1 - m,
         ∀ (v : ℕ) (hv1 : s + m ≤ v) (hv2 : v ≤ nHi),
           f[v - (s + m)]'(by rw [hsz1]; omega) = G.minLinkLen m v) ∧
       (∃ hsz2 : fBar.size = nHi - s - m,
         ∀ (v : ℕ) (hv1 : s + m + 1 ≤ v) (hv2 : v ≤ nHi),
           fBar[v - (s + m + 1)]'(by rw [hsz2]; omega) = G.minLinkLen (m + 1) v)) ∧
    out.time.steps ≤ 24 * m * (2 ^ (k + 1) - 2 ^ j) +
      (k + 1 - j) * (182 * (N - s + 1) + 5) ∧
    out.time.space ≤ 32 * (N - s + 1) + 8 := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  set k := Nat.clog 2 (r - s - m + 1)
  have hr_ge : s + m + 1 ≤ r := G.mProbe_ge hM₁ hM₂ hm₁ hm₂
  have hr_le : r ≤ N - M + m := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  have hk_pos : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hpow_lo : 2 ^ (k - 1) < r - s - m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow_hi : r - s - m + 1 ≤ 2 ^ k := Nat.le_pow_clog (by omega) _
  suffices ∀ (rem j : ℕ), k - j = rem → 1 ≤ j → j ≤ k →
      let out := expSearchLoop G M m (s + m - 1 + 2 ^ (j - 1)) (N - M + m) (2 ^ (j - 1))
      (match out.ret with
       | .hit lam => lam ∈ G.lambdaInterval M N
       | .bracket nLo nHi f fBar =>
         s + m ≤ nLo ∧ nLo < r ∧ r ≤ nHi ∧ nHi ≤ N - M + m ∧
         nHi - nLo ≤ 2 ^ (k - 1) ∧
         (∃ hsz1 : f.size = nHi - s + 1 - m,
           ∀ (v : ℕ) (hv1 : s + m ≤ v) (hv2 : v ≤ nHi),
             f[v - (s + m)]'(by rw [hsz1]; omega) = G.minLinkLen m v) ∧
         (∃ hsz2 : fBar.size = nHi - s - m,
           ∀ (v : ℕ) (hv1 : s + m + 1 ≤ v) (hv2 : v ≤ nHi),
             fBar[v - (s + m + 1)]'(by rw [hsz2]; omega) = G.minLinkLen (m + 1) v)) ∧
      out.time.steps ≤ 24 * m * (2 ^ (k + 1) - 2 ^ j) +
        (k + 1 - j) * (182 * (N - s + 1) + 5) ∧
      out.time.space ≤ 32 * (N - s + 1) + 8 by
    exact this (k - j) j rfl hj1 hjk
  intro rem
  induction rem with
  | zero =>
    intro j hrem hj1 hjk
    have hjk_eq : j = k := by omega
    subst hjk_eq
    set nLo := s + m - 1 + 2 ^ (k - 1)
    set n := min (nLo + 2 ^ (k - 1)) (N - M + m)
    have hpow_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
    have htwo : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega
    have hnLo_lt_r : nLo < r := by omega
    have hr_le_n : r ≤ n := by omega
    have hstep : nLo < n := by omega
    have hn_gt : s + m < n := by omega
    have hn_le_N : n ≤ N := by omega
    have hpbf := pbf_spec G (by omega : 1 ≤ m) hn_gt hn_le_N
    obtain ⟨pRes, hpRes_eq⟩ : ∃ a, (pbf G m n).ret = a := ⟨_, rfl⟩
    dsimp only at hpbf
    simp only [hpRes_eq] at hpbf
    let f := pRes.1
    let fBar := pRes.2
    have hf_sz : f.size = n - s + 1 - m := hpbf.1.1
    have hfBar_sz : fBar.size = n - s - m := hpbf.2.1.1
    have hlam_eq : shiftedGet fBar (s + m + 1) n - shiftedGet f (s + m) n = G.deltaReal m n := by
      rw [shiftedGet_eq (by rw [hfBar_sz]; omega), shiftedGet_eq (by rw [hf_sz]; omega),
        hpbf.2.1.2 n (by omega) le_rfl, hpbf.1.2 n (by omega) le_rfl]
    have hdmin := computeParamDMin_spec G (G.deltaReal m n)
    have hdmin_le : G.paramDMin (G.deltaReal m n) N ≤ M := by
      rw [paramDMin_le_iff_deltaReal_le G (by omega) hM₂]
      exact le_trans (G.deltaReal_anti_node (by omega) hr_ge hr_le_n hn_le_N)
        (G.mProbe_deltaReal_le hM₁ hM₂ hm₁ hm₂)
    have hM'_not_gt : ¬ M < (computeParamDMin G (G.deltaReal m n)).ret := by
      rw [hdmin.1]; omega
    have hW_le : n - s + 1 - m ≤ 2 ^ k := by omega
    have hpow_sub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
      rw [pow_succ]; omega
    by_cases hhit : (computeParamDMin G (G.deltaReal m n)).ret = M
    · have hret : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).ret =
          .hit (G.deltaReal m n) := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
          hpRes_eq, hlam_eq, hhit, ite_true, nLo, n, f, fBar]
      have hst : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).time.steps =
          (pbf G m n).time.steps + ((computeParamDMin G (G.deltaReal m n)).time.steps + 1) := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace,
          hpRes_eq, hlam_eq, hhit, ite_true, nLo, n, f, fBar, Nat.add_zero]
      have hsp : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).time.space =
          max (pbf G m n).time.space
            (max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m n)).time.space)
              (f.size + fBar.size)) := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace,
          hpRes_eq, hlam_eq, hhit, ite_true, nLo, n, f, fBar, Nat.max_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hret]
        exact paramDMin_eq_mem_lambdaInterval G (by omega) (by omega) _ (hdmin.1.symm.trans hhit)
      · rw [hst, hpow_sub, show k + 1 - k = 1 by omega, Nat.one_mul]
        have hmul : 24 * m * (n - s + 1 - m) ≤ 24 * m * 2 ^ k := Nat.mul_le_mul_left _ hW_le
        omega
      · rw [hsp]; simp only [max_le_iff]; omega
    · have hret : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).ret =
          .bracket nLo n f fBar := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
          hpRes_eq, hlam_eq, hhit, hM'_not_gt, ite_false, nLo, n, f, fBar]
      have hst : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).time.steps =
          (pbf G m n).time.steps + ((computeParamDMin G (G.deltaReal m n)).time.steps + 1) := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace,
          hpRes_eq, hlam_eq, hhit, hM'_not_gt, ite_false, nLo, n, f, fBar, Nat.add_zero]
      have hsp : (expSearchLoop G M m nLo (N - M + m) (2 ^ (k - 1))).time.space =
          max (pbf G m n).time.space
            (max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m n)).time.space)
              (f.size + fBar.size)) := by
        rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (k - 1)) hstep]
        simp only [CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace,
          hpRes_eq, hlam_eq, hhit, hM'_not_gt, ite_false, nLo, n, f, fBar, Nat.max_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hret]
        exact ⟨by omega, hnLo_lt_r, hr_le_n, Nat.min_le_right _ _, by omega,
          ⟨hf_sz, hpbf.1.2⟩, ⟨hfBar_sz, hpbf.2.1.2⟩⟩
      · rw [hst, hpow_sub, show k + 1 - k = 1 by omega, Nat.one_mul]
        have hmul : 24 * m * (n - s + 1 - m) ≤ 24 * m * 2 ^ k := Nat.mul_le_mul_left _ hW_le
        omega
      · rw [hsp]; simp only [max_le_iff]; omega
  | succ rem ih =>
    intro j hrem hj1 hjk
    have hjlt : j < k := by omega
    set nLo := s + m - 1 + 2 ^ (j - 1)
    have hpow_j : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_jm1 : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
      have : j = (j - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega
    have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ 2 (by omega)
    have hn_eq : min (nLo + 2 ^ (j - 1)) (N - M + m) = s + m - 1 + 2 ^ j := by
      have : nLo + 2 ^ (j - 1) = s + m - 1 + 2 ^ j := by omega
      rw [this]
      exact min_eq_left (by omega)
    set n := s + m - 1 + 2 ^ j
    have hstep : nLo < n := by omega
    have hn_lt_r : n < r := by omega
    have hn_gt : s + m < n := by omega
    have hn_le_N : n ≤ N := by omega
    have hpbf := pbf_spec G (by omega : 1 ≤ m) hn_gt hn_le_N
    obtain ⟨pRes, hpRes_eq⟩ : ∃ a, (pbf G m n).ret = a := ⟨_, rfl⟩
    dsimp only at hpbf
    simp only [hpRes_eq] at hpbf
    let f := pRes.1
    let fBar := pRes.2
    have hf_sz : f.size = n - s + 1 - m := hpbf.1.1
    have hfBar_sz : fBar.size = n - s - m := hpbf.2.1.1
    have hlam_eq : shiftedGet fBar (s + m + 1) n - shiftedGet f (s + m) n = G.deltaReal m n := by
      rw [shiftedGet_eq (by rw [hfBar_sz]; omega), shiftedGet_eq (by rw [hf_sz]; omega),
        hpbf.2.1.2 n (by omega) le_rfl, hpbf.1.2 n (by omega) le_rfl]
    have hdmin := computeParamDMin_spec G (G.deltaReal m n)
    have hM'_gt : M < (computeParamDMin G (G.deltaReal m n)).ret := by
      rw [hdmin.1]
      by_contra hle
      push Not at hle
      have h1 := (paramDMin_le_iff_deltaReal_le G (by omega) hM₂ _).mp hle
      have h2 := G.lt_mProbe_deltaReal_gt hM₁ hM₂ hm₁ hm₂ (by omega) hn_lt_r
      linarith
    have hM'_ne : (computeParamDMin G (G.deltaReal m n)).ret ≠ M := by omega
    have hstep' : nLo < min (nLo + 2 ^ (j - 1)) (N - M + m) := by rw [hn_eq]; exact hstep
    have h2mul : 2 * 2 ^ (j - 1) = 2 ^ j := by omega
    have hW_eq : n - s + 1 - m = 2 ^ j := by omega
    have hpow_le_k : 2 ^ (j + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; omega
    have hgeo : 24 * m * 2 ^ j + 24 * m * (2 ^ (k + 1) - 2 ^ (j + 1)) =
        24 * m * (2 ^ (k + 1) - 2 ^ j) := by
      rw [← Nat.mul_add]
      congr 1; omega
    have hlin : (182 * (N - s + 1) + 5) + (k + 1 - (j + 1)) * (182 * (N - s + 1) + 5) =
        (k + 1 - j) * (182 * (N - s + 1) + 5) := by
      have h1 : k + 1 - j = 1 + (k + 1 - (j + 1)) := by omega
      conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
    have hpbf_st : (pbf G m n).time.steps ≤ 24 * m * 2 ^ j := by
      rw [← hW_eq]; exact hpbf.2.2.2.1
    have hpbf_sp : (pbf G m n).time.space ≤ 32 * (N - s + 1) + 8 := by
      have := hpbf.2.2.2.2; omega
    have hdm_st : (computeParamDMin G (G.deltaReal m n)).time.steps + 1 ≤
        182 * (N - s + 1) + 5 := by
      have := hdmin.2.1; omega
    have hdm_sp : f.size + fBar.size + (computeParamDMin G (G.deltaReal m n)).time.space ≤
        32 * (N - s + 1) + 8 := by
      have := hdmin.2.2; omega
    have hf_sp : f.size + fBar.size ≤ 32 * (N - s + 1) + 8 := by omega
    have hrec := ih (j + 1) (by omega) (by omega) (by omega)
    dsimp only at hrec
    rw [Nat.add_sub_cancel] at hrec
    have hret : (expSearchLoop G M m nLo (N - M + m) (2 ^ (j - 1))).ret =
        (expSearchLoop G M m n (N - M + m) (2 ^ j)).ret := by
      rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (j - 1)) hstep']
      simp only [hn_eq, h2mul, TimeM.ret_bind, CostM.ret_withLiveSpace,
        hpRes_eq, hlam_eq, hM'_ne, ite_false, hM'_gt, ite_true, nLo, n, f, fBar]
    have hst : (expSearchLoop G M m nLo (N - M + m) (2 ^ (j - 1))).time.steps =
        (pbf G m n).time.steps + ((computeParamDMin G (G.deltaReal m n)).time.steps +
          (1 + (expSearchLoop G M m n (N - M + m) (2 ^ j)).time.steps)) := by
      rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (j - 1)) hstep']
      simp only [hn_eq, h2mul, CostM.steps_bind, CostM.steps_withLiveSpace,
        CostM.steps_tickBoth, CostM.ret_withLiveSpace, hpRes_eq, hlam_eq, hM'_ne, ite_false,
        hM'_gt, ite_true, nLo, n, f, fBar]
    have hsp : (expSearchLoop G M m nLo (N - M + m) (2 ^ (j - 1))).time.space =
        max (pbf G m n).time.space
          (max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m n)).time.space)
            (max (f.size + fBar.size)
              (expSearchLoop G M m n (N - M + m) (2 ^ j)).time.space)) := by
      rw [expSearchLoop_step_eq G M m nLo (N - M + m) (2 ^ (j - 1)) hstep']
      simp only [hn_eq, h2mul, CostM.space_bind, CostM.space_withLiveSpace,
        CostM.space_tickBoth, CostM.ret_withLiveSpace, hpRes_eq, hlam_eq, hM'_ne, ite_false,
        hM'_gt, ite_true, nLo, n, f, fBar]
    refine ⟨by rw [hret]; exact hrec.1, ?_, ?_⟩
    · rw [hst]
      have hrec_st := hrec.2.1
      have h1 : (computeParamDMin G (G.deltaReal m n)).time.steps +
          (1 + (expSearchLoop G M m n (N - M + m) (2 ^ j)).time.steps) =
          ((computeParamDMin G (G.deltaReal m n)).time.steps + 1) +
            (expSearchLoop G M m n (N - M + m) (2 ^ j)).time.steps := by
        ac_rfl
      rw [h1]
      calc (pbf G m n).time.steps +
            (((computeParamDMin G (G.deltaReal m n)).time.steps + 1) +
              (expSearchLoop G M m n (N - M + m) (2 ^ j)).time.steps)
          ≤ 24 * m * 2 ^ j + ((182 * (N - s + 1) + 5) +
              (24 * m * (2 ^ (k + 1) - 2 ^ (j + 1)) +
                (k + 1 - (j + 1)) * (182 * (N - s + 1) + 5))) :=
            Nat.add_le_add hpbf_st (Nat.add_le_add hdm_st hrec_st)
        _ = (24 * m * 2 ^ j + 24 * m * (2 ^ (k + 1) - 2 ^ (j + 1))) +
            ((182 * (N - s + 1) + 5) + (k + 1 - (j + 1)) * (182 * (N - s + 1) + 5)) := by
            ac_rfl
        _ = 24 * m * (2 ^ (k + 1) - 2 ^ j) + (k + 1 - j) * (182 * (N - s + 1) + 5) := by
            rw [hgeo, hlin]
    · rw [hsp]
      exact max_le hpbf_sp (max_le hdm_sp (max_le hf_sp hrec.2.2))

private theorem binSearchLoop_spec (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2)
    (b nLo nHi : ℕ) (f fBar : Array ℝ)
    (hnLo_ge : s + m ≤ nLo) (hnLo_lt : nLo < G.mProbe M m hM₁ hM₂ hm₁ hm₂)
    (hr_le : G.mProbe M m hM₁ hM₂ hm₁ hm₂ ≤ nHi) (hnHi_le : nHi ≤ N - M + m)
    (hgap : nHi - nLo ≤ 2 ^ b)
    (hfsz : f.size ≤ N - s + 1) (hfBarsz : fBar.size ≤ N - s + 1)
    (hf_val : ∀ (v : ℕ), s + m ≤ v → v ≤ nHi →
      shiftedGet f (s + m) v = G.minLinkLen m v)
    (hfBar_val : ∀ (v : ℕ), s + m + 1 ≤ v → v ≤ nHi →
      shiftedGet fBar (s + m + 1) v = G.minLinkLen (m + 1) v) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    let out := binSearchLoop G M m nLo nHi f fBar
    (match out.ret with
     | .hit lam => lam ∈ G.lambdaInterval M N
     | .contract r' => r' = r ∧ G.deltaReal m r ∉ G.lambdaInterval M N) ∧
    out.time.steps ≤ (b + 1) * (182 * (N - s + 1) + 5) ∧
    out.time.space ≤ 32 * (N - s + 1) + 8 := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  induction b generalizing nLo nHi with
  | zero =>
    have hnot : ¬ (1 < nHi - nLo) := by simp at hgap; omega
    have hr_eq : nHi = r := by omega
    have hlam_eq : shiftedGet fBar (s + m + 1) nHi - shiftedGet f (s + m) nHi =
        G.deltaReal m r := by
      rw [hfBar_val nHi (by omega) le_rfl, hf_val nHi (by omega) le_rfl, hr_eq]
    have hdmax := computeParamDMax_spec G (G.deltaReal m r)
    have hdmin_le : G.paramDMin (G.deltaReal m r) N ≤ M := by
      rw [paramDMin_le_iff_deltaReal_le G (by omega) hM₂]
      exact G.mProbe_deltaReal_le hM₁ hM₂ hm₁ hm₂
    by_cases hhit : M ≤ (computeParamDMax G (G.deltaReal m r)).ret
    · have hret : (binSearchLoop G M m nLo nHi f fBar).ret = .hit (G.deltaReal m r) := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
          hlam_eq, hhit, ite_true]
      have hst : (binSearchLoop G M m nLo nHi f fBar).time.steps =
          (computeParamDMax G (G.deltaReal m r)).time.steps + 1 := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace,
          hlam_eq, hhit, ite_true, Nat.add_zero]
      have hsp : (binSearchLoop G M m nLo nHi f fBar).time.space =
          max (f.size + fBar.size + (computeParamDMax G (G.deltaReal m r)).time.space)
            (f.size + fBar.size) := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace,
          hlam_eq, hhit, ite_true, Nat.max_zero]
      refine ⟨?_, by rw [hst]; omega, by rw [hsp]; simp only [max_le_iff]; omega⟩
      rw [hret]
      have hmem : M ∈ G.paramLinkSet (G.deltaReal m r) N := by
        rw [G.paramLinkSet_eq_Icc _ (le_of_lt G.hsN) le_rfl, Finset.mem_Icc]
        exact ⟨hdmin_le, hdmax.1 ▸ hhit⟩
      exact (G.mem_paramLinkSet_iff_mem_lambdaInterval
        (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, by omega, by omega⟩) _).mp hmem
    · have hret : (binSearchLoop G M m nLo nHi f fBar).ret = .contract nHi := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
          hlam_eq, hhit, ite_false]
      have hst : (binSearchLoop G M m nLo nHi f fBar).time.steps =
          (computeParamDMax G (G.deltaReal m r)).time.steps + 1 := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace,
          hlam_eq, hhit, ite_false, Nat.add_zero]
      have hsp : (binSearchLoop G M m nLo nHi f fBar).time.space =
          max (f.size + fBar.size + (computeParamDMax G (G.deltaReal m r)).time.space)
            (f.size + fBar.size) := by
        conv_lhs => unfold binSearchLoop
        simp only [dite_eq_right hnot, CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace,
          hlam_eq, hhit, ite_false, Nat.max_zero]
      refine ⟨?_, by rw [hst]; omega, by rw [hsp]; simp only [max_le_iff]; omega⟩
      rw [hret]
      refine ⟨hr_eq, fun hmem ↦ ?_⟩
      have hM_in := (G.mem_paramLinkSet_iff_mem_lambdaInterval
        (mem_linkLattice_iff.mpr ⟨G.hsN, le_rfl, by omega, by omega⟩) _).mpr hmem
      rw [G.paramLinkSet_eq_Icc _ (le_of_lt G.hsN) le_rfl, Finset.mem_Icc] at hM_in
      rw [hdmax.1] at hhit
      exact hhit hM_in.2
  | succ b ih =>
    by_cases hgt1 : 1 < nHi - nLo
    · set mid := (nLo + nHi + 1) / 2
      have hmid_lo : nLo < mid := by omega
      have hmid_hi : mid < nHi := by omega
      have hpow_s : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; omega
      have hgap_lo : mid - nLo ≤ 2 ^ b := by omega
      have hgap_hi : nHi - mid ≤ 2 ^ b := by omega
      have hlam_eq : shiftedGet fBar (s + m + 1) mid - shiftedGet f (s + m) mid =
          G.deltaReal m mid := by
        rw [hfBar_val mid (by omega) (by omega), hf_val mid (by omega) (by omega)]
      have hdmin := computeParamDMin_spec G (G.deltaReal m mid)
      by_cases hhit : (computeParamDMin G (G.deltaReal m mid)).ret = M
      · have hret : (binSearchLoop G M m nLo nHi f fBar).ret = .hit (G.deltaReal m mid) := by
          conv_lhs => unfold binSearchLoop
          simp only [dite_eq_left hgt1, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
            hlam_eq, hhit, ite_true, mid]
        have hst : (binSearchLoop G M m nLo nHi f fBar).time.steps =
            (computeParamDMin G (G.deltaReal m mid)).time.steps + 1 := by
          conv_lhs => unfold binSearchLoop
          simp only [dite_eq_left hgt1, CostM.steps_bind, CostM.steps_withLiveSpace,
            CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace,
            hlam_eq, hhit, ite_true, mid, Nat.add_zero]
        have hsp : (binSearchLoop G M m nLo nHi f fBar).time.space =
            max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m mid)).time.space)
              (f.size + fBar.size) := by
          conv_lhs => unfold binSearchLoop
          simp only [dite_eq_left hgt1, CostM.space_bind, CostM.space_withLiveSpace,
            CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace,
            hlam_eq, hhit, ite_true, mid, Nat.max_zero]
        have hle_b : 182 * (N - s + 1) + 5 ≤ (b + 1 + 1) * (182 * (N - s + 1) + 5) :=
          Nat.le_mul_of_pos_left _ (by omega)
        refine ⟨?_, by rw [hst]; omega, by rw [hsp]; simp only [max_le_iff]; omega⟩
        rw [hret]
        exact paramDMin_eq_mem_lambdaInterval G (by omega) (by omega) _ (hdmin.1.symm.trans hhit)
      · by_cases hgtM : M < (computeParamDMin G (G.deltaReal m mid)).ret
        · have hmid_lt_r : mid < r := by
            by_contra hge
            push Not at hge
            have h1 : G.deltaReal m mid ≤ G.deltaReal M N :=
              le_trans (G.deltaReal_anti_node (by omega) (G.mProbe_ge hM₁ hM₂ hm₁ hm₂) hge
                (by omega)) (G.mProbe_deltaReal_le hM₁ hM₂ hm₁ hm₂)
            have h2 := (paramDMin_le_iff_deltaReal_le G (by omega) hM₂ _).mpr h1
            omega
          have hrec := ih mid nHi (by omega) hnHi_le hgap_hi hf_val hfBar_val hmid_lt_r hr_le
          have hret : (binSearchLoop G M m nLo nHi f fBar).ret =
              (binSearchLoop G M m mid nHi f fBar).ret := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, TimeM.ret_bind, CostM.ret_withLiveSpace,
              hlam_eq, hhit, ite_false, hgtM, ite_true, mid]
          have hst : (binSearchLoop G M m nLo nHi f fBar).time.steps =
              (computeParamDMin G (G.deltaReal m mid)).time.steps +
                (1 + (binSearchLoop G M m mid nHi f fBar).time.steps) := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, CostM.steps_bind, CostM.steps_withLiveSpace,
              CostM.steps_tickBoth, CostM.ret_withLiveSpace,
              hlam_eq, hhit, ite_false, hgtM, ite_true, mid]
          have hsp : (binSearchLoop G M m nLo nHi f fBar).time.space =
              max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m mid)).time.space)
                (max (f.size + fBar.size) (binSearchLoop G M m mid nHi f fBar).time.space) := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, CostM.space_bind, CostM.space_withLiveSpace,
              CostM.space_tickBoth, CostM.ret_withLiveSpace,
              hlam_eq, hhit, ite_false, hgtM, ite_true, mid]
          have hmul : (b + 1 + 1) * (182 * (N - s + 1) + 5) =
              (182 * (N - s + 1) + 5) + (b + 1) * (182 * (N - s + 1) + 5) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          refine ⟨by rw [hret]; exact hrec.1, by rw [hst]; omega,
            by rw [hsp]; simp only [max_le_iff]; omega⟩
        · have hr_le_mid : r ≤ mid := by
            have hle : G.paramDMin (G.deltaReal m mid) N ≤ M := by omega
            have hdle := (paramDMin_le_iff_deltaReal_le G (by omega) hM₂ _).mp hle
            exact G.mProbe_le_of_deltaReal_le hM₁ hM₂ hm₁ hm₂ (by omega) (by omega) hdle
          have hrec := ih nLo mid hnLo_ge (by omega) hgap_lo
            (fun v hv1 hv2 ↦ hf_val v hv1 (by omega))
            (fun v hv1 hv2 ↦ hfBar_val v hv1 (by omega))
            hnLo_lt hr_le_mid
          have hret : (binSearchLoop G M m nLo nHi f fBar).ret =
              (binSearchLoop G M m nLo mid f fBar).ret := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, TimeM.ret_bind, CostM.ret_withLiveSpace,
              hlam_eq, hhit, hgtM, ite_false, mid]
          have hst : (binSearchLoop G M m nLo nHi f fBar).time.steps =
              (computeParamDMin G (G.deltaReal m mid)).time.steps +
                (1 + (binSearchLoop G M m nLo mid f fBar).time.steps) := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, CostM.steps_bind, CostM.steps_withLiveSpace,
              CostM.steps_tickBoth, CostM.ret_withLiveSpace,
              hlam_eq, hhit, hgtM, ite_false, mid]
          have hsp : (binSearchLoop G M m nLo nHi f fBar).time.space =
              max (f.size + fBar.size + (computeParamDMin G (G.deltaReal m mid)).time.space)
                (max (f.size + fBar.size) (binSearchLoop G M m nLo mid f fBar).time.space) := by
            conv_lhs => unfold binSearchLoop
            simp only [dite_eq_left hgt1, CostM.space_bind, CostM.space_withLiveSpace,
              CostM.space_tickBoth, CostM.ret_withLiveSpace,
              hlam_eq, hhit, hgtM, ite_false, mid]
          have hmul : (b + 1 + 1) * (182 * (N - s + 1) + 5) =
              (182 * (N - s + 1) + 5) + (b + 1) * (182 * (N - s + 1) + 5) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          refine ⟨by rw [hret]; exact hrec.1, by rw [hst]; omega,
            by rw [hsp]; simp only [max_le_iff]; omega⟩
    · have hgap0 : nHi - nLo ≤ 2 ^ b := by
        have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
        omega
      have hrec := ih nLo nHi hnLo_ge hnHi_le hgap0 hf_val hfBar_val hnLo_lt hr_le
      have hmul : (b + 1) * (182 * (N - s + 1) + 5) ≤ (b + 1 + 1) * (182 * (N - s + 1) + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨hrec.1, le_trans hrec.2.1 hmul, hrec.2.2⟩

private theorem contractPhase_spec (G : MongeDAG s N) {m r : ℕ}
    (hr : s + m < r) (hrN : r ≤ N) (f : Array ℝ)
    (hfsz : f.size ≤ N - s + 1)
    (hf_val : ∀ (i : ℕ), s + m ≤ i → i < r →
      shiftedGet f (s + m) i = G.minLinkLen m i) :
    let out := contractPhase G m r f
    (∃ hsz : out.ret.size = N - r + 1,
      ∀ (j : ℕ) (hj1 : r ≤ j) (hj2 : j ≤ N),
        out.ret[j - r]'(by rw [hsz]; omega) = G.contractEdge m r hr j) ∧
    out.time.steps ≤ 23 * (N - s + 1) + 1 ∧
    out.time.space ≤ 22 * (N - s + 1) + 4 := by
  let rows := rangeList (s + m) (r - 1)
  let cols := rangeArray r N
  have hrows_len : rows.length = r - s - m := by
    rw [rangeList_length_of_le (by omega)]; omega
  have hcols_sz : cols.size = N - r + 1 := rangeArray_size_of_le hrN
  have hM := isUpperMonge_of_mongeDAG G (shiftedGet f (s + m)) rows cols
    (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
    (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
  have hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j := by
    intro j hj
    have hj' := mem_rangeArray_toList_iff.mp hj
    exact ⟨s + m, mem_rangeList_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩
  have hsm_spec := smawkColMin_spec .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  have hsm_st := smawkColMin_steps_le .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  have hsm_sp := smawkColMin_space_le .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  obtain ⟨idx, hidx_eq⟩ :
      ∃ a, (smawkColMin .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j) rows cols).ret = a :=
    ⟨_, rfl⟩
  dsimp only at hsm_spec
  simp only [hidx_eq] at hsm_spec
  have hidx_sz : idx.size = N - r + 1 := by rw [hsm_spec.1, hcols_sz]
  let h : Array ℝ := Array.ofFn (fun t : Fin (N - r + 1) ↦
    let i := if ht : t.val < idx.size then idx[t.val] else s + m
    shiftedGet f (s + m) i + G.c i (r + t.val))
  have hh_sz : h.size = N - r + 1 := by simp [h]
  have hret : (contractPhase G m r f).ret = h := by
    simp only [contractPhase, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
      hidx_eq, rows, cols, h]
  have hst : (contractPhase G m r f).time.steps =
      (smawkColMin .first (fun i j ↦ shiftedGet f (s + m) i + G.c i j) rows cols).time.steps +
      (N - r + 1) := by
    simp only [contractPhase, CostM.steps_bind, CostM.steps_withLiveSpace, CostM.steps_tickBoth,
      CostM.steps_pure, CostM.ret_withLiveSpace, hidx_eq, rows, cols, Nat.add_zero]
  have hsp : (contractPhase G m r f).time.space =
      max (f.size + (smawkColMin .first
          (fun i j ↦ shiftedGet f (s + m) i + G.c i j) rows cols).time.space)
        (f.size + idx.size + h.size) := by
    simp only [contractPhase, CostM.space_bind, CostM.space_withLiveSpace, CostM.space_tickBoth,
      CostM.space_pure, CostM.ret_withLiveSpace, hidx_eq, rows, cols, h, Nat.max_zero]
  refine ⟨⟨by rw [hret]; exact hh_sz, ?_⟩, by rw [hst]; omega,
    by rw [hsp]; simp only [max_le_iff]; omega⟩
  intro j hj1 hj2
  simp only [hret]
  set t := j - r
  have ht1 : t < cols.size := by omega
  have ht2 : t < idx.size := by omega
  have hopt := isOptRow_iff.mp (hsm_spec.2 t ht1)
  have hcolEq : cols[t]'ht1 = j := by rw [rangeArray_getElem ht1]; omega
  have hi_mem := mem_rangeList_iff.mp hopt.1
  have hget : h[t]'(by rw [hh_sz]; omega) =
      shiftedGet f (s + m) (idx[t]'ht2) + G.c (idx[t]'ht2) j := by
    have hj_eq : r + t = j := by omega
    simp [h, ht2, hj_eq]
  rw [hget]
  apply le_antisymm
  · obtain ⟨u, hu1, hu2, hu_eq⟩ := G.exists_contractEdge_attained hr j
    rw [hu_eq]
    have hle := hopt.2.2.1 u (mem_rangeList_iff.mpr ⟨hu1, by omega⟩) (by rw [hcolEq]; omega)
    rw [hcolEq, hf_val u hu1 hu2] at hle
    exact hle
  · rw [hf_val (idx[t]'ht2) hi_mem.1 (by omega)]
    exact G.contractEdge_le hr hi_mem.1 (by omega) j

/-- Exact correctness and explicit integer cost bounds for `probe G M m`. -/
theorem probe_spec (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    let hr : s + m < r := by have := G.mProbe_ge hM₁ hM₂ hm₁ hm₂; omega
    let hrN : r < N := by have := G.mProbe_le hM₁ hM₂ hm₁ hm₂; omega
    let k := Nat.clog 2 (r - s - m + 1)
    let out := probe G M m
    (match out.ret with
     | .hit lam => lam ∈ G.lambdaInterval M N
     | .contracted r' h =>
       r' = r ∧ G.deltaReal m r ∉ G.lambdaInterval M N ∧
       (G.contractDAG m r (by omega) hr hrN).lambdaInterval (M - m) N = G.lambdaInterval M N ∧
       (∃ hsz : h.size = N - r + 1,
         ∀ (j : ℕ) (hj1 : r ≤ j) (hj2 : j ≤ N),
           h[j - r]'(by rw [hsz]; omega) = G.contractEdge m r hr j)) ∧
    out.time.steps ≤ 96 * m * (r - s - m + 1) + 400 * (N - s + 1) * k ∧
    out.time.space ≤ 32 * (N - s + 1) + 8 := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  have hr_ge : s + m + 1 ≤ r := G.mProbe_ge hM₁ hM₂ hm₁ hm₂
  have hr_le : r ≤ N - M + m := G.mProbe_le hM₁ hM₂ hm₁ hm₂
  have hr : s + m < r := by omega
  have hrN : r < N := by omega
  set k := Nat.clog 2 (r - s - m + 1)
  have hk_pos : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hpow_lo : 2 ^ (k - 1) < r - s - m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow_bound : 2 ^ (k + 1) - 2 ^ 1 ≤ 4 * (r - s - m + 1) := by
    have h1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have hk2 : k + 1 = (k - 1) + 2 := by omega
      rw [hk2, pow_add]; ring
    omega
  have hexp := expSearchLoop_spec G hM₁ hM₂ hm₁ hm₂ 1 le_rfl hk_pos
  have hs0 : s + m - 1 + 2 ^ (1 - 1) = s + m := by omega
  have hl0 : (2 : ℕ) ^ (1 - 1) = 1 := by simp
  have hr_def : G.mProbe M m hM₁ hM₂ hm₁ hm₂ = r := rfl
  have hk_def : Nat.clog 2 (r - s - m + 1) = k := rfl
  dsimp only at hexp ⊢
  simp only [hr_def, hk_def] at hexp ⊢
  rw [hs0, hl0] at hexp
  have hm_bound : 24 * m * (2 ^ (k + 1) - 2 ^ 1) ≤ 96 * m * (r - s - m + 1) := by
    calc 24 * m * (2 ^ (k + 1) - 2 ^ 1)
        ≤ 24 * m * (4 * (r - s - m + 1)) := Nat.mul_le_mul_left _ hpow_bound
      _ = 96 * m * (r - s - m + 1) := by ring
  have hk_step : k * (182 * (N - s + 1) + 5) ≤ 187 * (N - s + 1) * k := by
    have : 182 * (N - s + 1) + 5 ≤ 187 * (N - s + 1) := by omega
    calc k * (182 * (N - s + 1) + 5)
        ≤ k * (187 * (N - s + 1)) := Nat.mul_le_mul_left k this
      _ = 187 * (N - s + 1) * k := by ring
  have hsum400 : 187 * (N - s + 1) * k + 187 * (N - s + 1) * k + 26 * (N - s + 1) * k =
      400 * (N - s + 1) * k := by ring
  cases hres1 : (expSearchLoop G M m (s + m) (N - M + m) 1).ret with
  | hit lam =>
    rw [hres1] at hexp
    have hret : (probe G M m).ret = .hit lam := by
      simp [probe, hres1]
    have hst : (probe G M m).time.steps =
        (expSearchLoop G M m (s + m) (N - M + m) 1).time.steps := by
      simp [probe, hres1]
    have hsp : (probe G M m).time.space =
        (expSearchLoop G M m (s + m) (N - M + m) 1).time.space := by
      simp [probe, hres1]
    refine ⟨by rw [hret]; exact hexp.1, ?_, by rw [hsp]; exact hexp.2.2⟩
    rw [hst]
    have h1 : k + 1 - 1 = k := by omega
    rw [h1] at hexp
    omega
  | bracket nLo nHi f fBar =>
    rw [hres1] at hexp
    rcases hexp.1 with ⟨hnLo_ge, hnLo_lt, hr_le_nHi, hnHi_le, hgap, ⟨hf_sz, hf_val⟩,
      ⟨hfBar_sz, hfBar_val⟩⟩
    have hbin := binSearchLoop_spec G hM₁ hM₂ hm₁ hm₂ (k - 1) nLo nHi f fBar
      hnLo_ge hnLo_lt hr_le_nHi hnHi_le hgap (by omega) (by omega)
      (fun v hv1 hv2 ↦ by
        rw [shiftedGet_eq (by rw [hf_sz]; omega)]
        exact hf_val v hv1 hv2)
      (fun v hv1 hv2 ↦ by
        rw [shiftedGet_eq (by rw [hfBar_sz]; omega)]
        exact hfBar_val v hv1 hv2)
    dsimp only at hbin
    simp only [hr_def] at hbin
    have hkm1 : k - 1 + 1 = k := by omega
    rw [hkm1] at hbin
    cases hres2 : (binSearchLoop G M m nLo nHi f fBar).ret with
    | hit lam =>
      rw [hres2] at hbin
      have hret : (probe G M m).ret = .hit lam := by
        simp [probe, hres1, hres2]
      have hst : (probe G M m).time.steps =
          (expSearchLoop G M m (s + m) (N - M + m) 1).time.steps +
            (binSearchLoop G M m nLo nHi f fBar).time.steps := by
        simp [probe, hres1, hres2]
      have hsp : (probe G M m).time.space =
          max (expSearchLoop G M m (s + m) (N - M + m) 1).time.space
            (binSearchLoop G M m nLo nHi f fBar).time.space := by
        simp [probe, hres1, hres2]
      refine ⟨by rw [hret]; exact hbin.1, ?_,
        by rw [hsp]; simp only [max_le_iff]; exact ⟨hexp.2.2, hbin.2.2⟩⟩
      rw [hst]
      have h1 : k + 1 - 1 = k := by omega
      rw [h1] at hexp
      omega
    | contract r' =>
      rw [hres2] at hbin
      rcases hbin.1 with ⟨hr'_eq, hnot⟩
      subst hr'_eq
      have hcon := contractPhase_spec G hr (le_of_lt hrN) f (by omega)
        (fun i hi1 hi2 ↦ by
          rw [shiftedGet_eq (by rw [hf_sz]; omega)]
          exact hf_val i hi1 (by omega))
      dsimp only at hcon
      obtain ⟨hArr, hhArr_eq⟩ : ∃ a, (contractPhase G m r f).ret = a := ⟨_, rfl⟩
      simp only [hhArr_eq] at hcon
      have hret : (probe G M m).ret = .contracted r hArr := by
        simp [probe, hres1, hres2, hhArr_eq]
      have hst : (probe G M m).time.steps =
          (expSearchLoop G M m (s + m) (N - M + m) 1).time.steps +
            ((binSearchLoop G M m nLo nHi f fBar).time.steps +
              (contractPhase G m r f).time.steps) := by
        simp [probe, hres1, hres2]
      have hsp : (probe G M m).time.space =
          max (expSearchLoop G M m (s + m) (N - M + m) 1).time.space
            (max (binSearchLoop G M m nLo nHi f fBar).time.space
              (contractPhase G m r f).time.space) := by
        simp [probe, hres1, hres2]
      refine ⟨?_, ?_, ?_⟩
      · rw [hret]
        exact ⟨rfl, hnot, G.lambdaInterval_contractDAG_eq hM₁ hM₂ hm₁ hm₂ hnot, hcon.1⟩
      · rw [hst]
        have h1 : k + 1 - 1 = k := by omega
        rw [h1] at hexp
        have hcon_k : 23 * (N - s + 1) + 1 ≤ 26 * (N - s + 1) * k := by
          have h2 : 23 * (N - s + 1) + 1 ≤ 26 * (N - s + 1) := by omega
          exact le_trans h2 (Nat.le_mul_of_pos_right _ hk_pos)
        omega
      · rw [hsp]; simp only [max_le_iff]; omega

/-- **Lemma 5.2 (`l_HoC`, main.tex:1198–1205)**: the procedure `probe G M m` runs in
$O(m(r - s - m + 1) + (N - s + 1)\log_2(r - s - m + 1))$ time and $O(N)$ space, with explicit
universal constants (`C_time = 800`, `C_space = 40`). -/
theorem probe_complexity (G : MongeDAG s N) {M m : ℕ}
    (hM₁ : 4 ≤ M) (hM₂ : M ≤ N - s - 1) (hm₁ : 2 ≤ m) (hm₂ : m ≤ M - 2) :
    let r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
    ((probe G M m).time.steps : ℝ) ≤
      800 * ((m : ℝ) * ((r - s - m + 1 : ℕ) : ℝ) +
        ((N - s + 1 : ℕ) : ℝ) * Real.logb 2 ((r - s - m + 1 : ℕ) : ℝ)) ∧
    (probe G M m).time.space ≤ 40 * N := by
  set r := G.mProbe M m hM₁ hM₂ hm₁ hm₂
  set d := r - s - m + 1
  have hr_ge : s + m + 1 ≤ r := G.mProbe_ge hM₁ hM₂ hm₁ hm₂
  have hd2 : 2 ≤ d := by omega
  set k := Nat.clog 2 d
  have hk_pos : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hspec := probe_spec G hM₁ hM₂ hm₁ hm₂
  dsimp only at hspec
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd2)
  have hk_le_log : (k : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) := by
    have hpow_lt : 2 ^ (k - 1) < d := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) < (d : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_lt
    have hlt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 (d : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hpow_r
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := by omega
      exact_mod_cast this
    linarith
  constructor
  · have hsteps_r : ((probe G M m).time.steps : ℝ) ≤
        96 * (m : ℝ) * (d : ℝ) + 400 * ((N - s + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hspec.2.1
    have hNs_nonneg : (0 : ℝ) ≤ ((N - s + 1 : ℕ) : ℝ) := by positivity
    have hmd_nonneg : (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) := by positivity
    nlinarith
  · have hs := G.hs
    have hsN := G.hsN
    omega

end

end Papers.arxiv_2408_00227
