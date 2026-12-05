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

public import Papers.arxiv_2408_00227.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Minimal and Maximal Shortest-Path Trees (Section 3)

This module formalizes Section 3 of Joy Z. Wan, *Finding a Shortest $M$-link Path in a Monge
Directed Acyclic Graph* (`arXiv:2408.00227`, lines 388–623):

* Path swapping `pathSwapPlus` ($Q \oplus_m P$), `pathSwapMinus` ($Q \ominus_m P$), and the
  submodularity inequality `pathSwap_length_le` (eq. `eq_swap`, lines 466–525).
* **Lemma 3.2 (`l_SPexchange`)**: `shortestPath_exchange` and `shortestLinkSet_eq_Icc`.
* **Lemma 3.3 (`l_bimontone`)**: `minLinkLen_bimonotone` and `minLinkLen_submodular`
  (including `TauCeti.IsSubmodular` on `LinkPoint`).
* Parent monotonicity: `minParent_mono` and `maxParent_mono` (lines 426–429).
* **Lemma 3.4 (`l_depthmonotone`)**: `dMin_mono` and `dMax_mono`.
* **Theorem 3.1 (`t_depth`)**: `sptDepth_minParent_eq_dMin`, `sptDepth_maxParent_eq_dMax`, and
  consecutiveness of equal-depth vertices (`sptDepth_minParent_consecutive`,
  `sptDepth_maxParent_consecutive`).
-/

public section

namespace Papers.arxiv_2408_00227

namespace MongeDAG

variable {s N : ℕ}

/-! ### Path Swapping Construction (Section 3, lines 466–525) -/

private theorem dagPath_cast_start' {k₁ k₂ : ℕ} (hk : k₁ = k₂) (P : DAGPath s N k₁) :
    (hk ▸ P).start = P.start := by subst hk; rfl

private theorem dagPath_cast_finish' {k₁ k₂ : ℕ} (hk : k₁ = k₂) (P : DAGPath s N k₁) :
    (hk ▸ P).finish = P.finish := by subst hk; rfl

private theorem dagPath_cast_length' {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c : ℕ → ℕ → ℝ)
    (P : DAGPath s N k₁) : (hk ▸ P).length c = P.length c := by subst hk; rfl

private theorem dagPath_length_split_edge {m : ℕ} (c : ℕ → ℕ → ℝ) (P : DAGPath s N m)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m) :
    P.length c =
      (P.take (k - 1) (by omega)).length c +
      c (P.node ⟨k - 1, by omega⟩) (P.node ⟨k, by omega⟩) +
      (P.drop k hk₂).length c := by
  rw [← P.length_take_add_drop c k hk₂]
  congr 1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h1 := (P.take (j + 1) hk₂).length_eq_init_add c
  have hinit : (P.take (j + 1) hk₂).init = P.take j (by omega) := by
    ext i
    simp [DAGPath.node_init, DAGPath.node_take]
  rw [hinit] at h1
  simpa [DAGPath.finish_take] using h1

private theorem exists_swap_index {m₁ m₂ m : ℕ}
    (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hfin : Q.finish ≤ P.finish) :
    ∃ k : ℕ, ∃ hk : 1 ≤ k ∧ k ≤ m₁,
      Q.node ⟨m - m₁ + k, by omega⟩ ≤ P.node ⟨k, by omega⟩ := by
  refine ⟨m₁, ⟨hm₁, le_rfl⟩, ?_⟩
  have hq : Q.node ⟨m - m₁ + m₁, by omega⟩ ≤ Q.finish :=
    Q.strictMono.monotone (Fin.le_last _)
  have hp : P.node ⟨m₁, by omega⟩ = P.finish := rfl
  omega

/-- The least crossing index $k \in [1 : m_1]$ in Step 1 of path swapping (lines 494–504)
satisfying $u_k \ge v_{m - m_1 + k}$. -/
def pathSwapIndex {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hfin : Q.finish ≤ P.finish) : ℕ :=
  let S : Finset ℕ := (Finset.Icc 1 m₁).filter (fun k ↦
    if hk : k ≤ m₁ then Q.node ⟨m - m₁ + k, by omega⟩ ≤ P.node ⟨k, by omega⟩ else False)
  have hne : S.Nonempty := by
    refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁, le_rfl⟩, ?_⟩⟩
    simp only [le_refl, dite_true]
    have hq : Q.node ⟨m - m₁ + m₁, by omega⟩ ≤ Q.finish :=
      Q.strictMono.monotone (Fin.le_last _)
    have hp : P.node ⟨m₁, by omega⟩ = P.finish := rfl
    omega
  S.min' hne

theorem pathSwapIndex_spec {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    let k := pathSwapIndex P Q hm₁ hm_lo hm_hi hfin
    ∃ hk₁ : 1 ≤ k, ∃ hk₂ : k ≤ m₁,
      P.node ⟨k - 1, by omega⟩ ≤ Q.node ⟨m - m₁ + k - 1, by omega⟩ ∧
      Q.node ⟨m - m₁ + k - 1, by omega⟩ < Q.node ⟨m - m₁ + k, by omega⟩ ∧
      Q.node ⟨m - m₁ + k, by omega⟩ ≤ P.node ⟨k, by omega⟩ := by
  intro k
  let S : Finset ℕ := (Finset.Icc 1 m₁).filter (fun j ↦
    if hj : j ≤ m₁ then Q.node ⟨m - m₁ + j, by omega⟩ ≤ P.node ⟨j, by omega⟩ else False)
  have hne : S.Nonempty := by
    refine ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁, le_rfl⟩, ?_⟩⟩
    simp only [le_refl, dite_true]
    have hq : Q.node ⟨m - m₁ + m₁, by omega⟩ ≤ Q.finish :=
      Q.strictMono.monotone (Fin.le_last _)
    have hp : P.node ⟨m₁, by omega⟩ = P.finish := rfl
    omega
  have hk_eq : k = S.min' hne := rfl
  have hk_mem : k ∈ S := hk_eq ▸ Finset.min'_mem S hne
  rcases Finset.mem_filter.mp hk_mem with ⟨hk_Icc, hk_prop⟩
  rcases Finset.mem_Icc.mp hk_Icc with ⟨hk₁, hk₂⟩
  simp only [hk₂, dite_true] at hk_prop
  refine ⟨hk₁, hk₂, ?_, Q.strictMono (Fin.mk_lt_mk.mpr (by omega)), hk_prop⟩
  by_cases hkeq : k = 1
  · have hp0 : P.node ⟨k - 1, by omega⟩ = P.start := by
      change P.node ⟨k - 1, by omega⟩ = P.node 0
      congr 1; ext; simp [hkeq]
    have hq0 : Q.start ≤ Q.node ⟨m - m₁ + k - 1, by omega⟩ :=
      Q.strictMono.monotone (Fin.zero_le _)
    omega
  · have hlt : k - 1 < k := by omega
    have hnotmem : k - 1 ∉ S := fun hm ↦ not_le_of_gt hlt (hk_eq ▸ Finset.min'_le S (k - 1) hm)
    by_contra hcontra
    push Not at hcontra
    have hmem' : k - 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [show k - 1 ≤ m₁ by omega, dite_true]
      have hidx : (⟨m - m₁ + (k - 1), by omega⟩ : Fin (m₂ + 1)) =
          ⟨m - m₁ + k - 1, by omega⟩ := by ext; simp; omega
      rw [hidx]
      exact le_of_lt hcontra
    exact hnotmem hmem'

/-- The swapped $m$-link $v_0$-$u_{m_1}$ path $Q \oplus_m P$ (Section 3, line 512). -/
def pathSwapPlus {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) : DAGPath s N m :=
  let k := pathSwapIndex P Q hm₁ hm_lo hm_hi hfin
  let hspec := pathSwapIndex_spec P Q hm₁ hm_lo hm_hi hstart hfin
  let hk₁ : 1 ≤ k := hspec.1
  let hk₂ : k ≤ m₁ := hspec.2.1
  let hlt : Q.node ⟨m - m₁ + k - 1, by omega⟩ < P.node ⟨k, by omega⟩ :=
    lt_of_lt_of_le hspec.2.2.2.1 hspec.2.2.2.2
  let a := m - m₁ + k - 1
  let leftPart : DAGPath s N (a + 1) :=
    (Q.take a (by omega)).snoc (P.node ⟨k, by omega⟩)
      (by simpa [DAGPath.finish_take, a] using hlt) (P.mem_bounds _).2
  let rightPart : DAGPath s N (m₁ - k) := P.drop k hk₂
  have hlen : a + 1 + (m₁ - k) = m := by omega
  hlen ▸ leftPart.concat rightPart (by simp [leftPart, rightPart])

/-- The swapped $(m_1 + m_2 - m)$-link $u_0$-$v_{m_2}$ path $Q \ominus_m P$
(Section 3, line 514). -/
def pathSwapMinus {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) : DAGPath s N (m₁ + m₂ - m) :=
  let k := pathSwapIndex P Q hm₁ hm_lo hm_hi hfin
  let hspec := pathSwapIndex_spec P Q hm₁ hm_lo hm_hi hstart hfin
  let hk₁ : 1 ≤ k := hspec.1
  let hk₂ : k ≤ m₁ := hspec.2.1
  let hlt : P.node ⟨k - 1, by omega⟩ < Q.node ⟨m - m₁ + k, by omega⟩ :=
    lt_of_le_of_lt hspec.2.2.1 hspec.2.2.2.1
  let b := m - m₁ + k
  let leftPart : DAGPath s N ((k - 1) + 1) :=
    (P.take (k - 1) (by omega)).snoc (Q.node ⟨b, by omega⟩)
      (by simpa [DAGPath.finish_take, b] using hlt) (Q.mem_bounds _).2
  let rightPart : DAGPath s N (m₂ - b) := Q.drop b (by omega)
  have hlen : (k - 1) + 1 + (m₂ - b) = m₁ + m₂ - m := by omega
  hlen ▸ leftPart.concat rightPart (by simp [leftPart, rightPart])

theorem pathSwapPlus_start {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    (pathSwapPlus P Q hm₁ hm_lo hm_hi hstart hfin).start = Q.start := by
  unfold pathSwapPlus
  rw [dagPath_cast_start', DAGPath.start_concat, DAGPath.start_snoc, DAGPath.start_take]

theorem pathSwapPlus_finish {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    (pathSwapPlus P Q hm₁ hm_lo hm_hi hstart hfin).finish = P.finish := by
  unfold pathSwapPlus
  rw [dagPath_cast_finish', DAGPath.finish_concat, DAGPath.finish_drop]

theorem pathSwapMinus_start {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    (pathSwapMinus P Q hm₁ hm_lo hm_hi hstart hfin).start = P.start := by
  unfold pathSwapMinus
  rw [dagPath_cast_start', DAGPath.start_concat, DAGPath.start_snoc, DAGPath.start_take]

theorem pathSwapMinus_finish {m₁ m₂ m : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    (pathSwapMinus P Q hm₁ hm_lo hm_hi hstart hfin).finish = Q.finish := by
  unfold pathSwapMinus
  rw [dagPath_cast_finish', DAGPath.finish_concat, DAGPath.finish_drop]

/-- Path-swapping length inequality (Section 3, eq. `eq_swap`, lines 522–525):
$c_s(Q \oplus_m P) + c_s(Q \ominus_m P) \le c_s(P) + c_s(Q)$. -/
theorem pathSwap_length_le (G : MongeDAG s N) {m₁ m₂ m : ℕ}
    (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (hm₁ : 1 ≤ m₁) (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂)
    (hstart : P.start ≤ Q.start) (hfin : Q.finish ≤ P.finish) :
    (pathSwapPlus P Q hm₁ hm_lo hm_hi hstart hfin).length G.c +
      (pathSwapMinus P Q hm₁ hm_lo hm_hi hstart hfin).length G.c ≤
      P.length G.c + Q.length G.c := by
  set k := pathSwapIndex P Q hm₁ hm_lo hm_hi hfin
  have hspec := pathSwapIndex_spec P Q hm₁ hm_lo hm_hi hstart hfin
  rcases hspec with ⟨hk₁, hk₂, hle₁, hlt₂, hle₃⟩
  set b := m - m₁ + k
  have hb₁ : 1 ≤ b := by omega
  have hb₂ : b ≤ m₂ := by omega
  have hP := dagPath_length_split_edge G.c P hk₁ hk₂
  have hQ := dagPath_length_split_edge G.c Q hb₁ hb₂
  have hPlus : (pathSwapPlus P Q hm₁ hm_lo hm_hi hstart hfin).length G.c =
      (Q.take (b - 1) (by omega)).length G.c +
      G.c (Q.node ⟨b - 1, by omega⟩) (P.node ⟨k, by omega⟩) +
      (P.drop k hk₂).length G.c := by
    unfold pathSwapPlus
    rw [dagPath_cast_length', DAGPath.length_concat, DAGPath.length_snoc, DAGPath.finish_take]
  have hMinus : (pathSwapMinus P Q hm₁ hm_lo hm_hi hstart hfin).length G.c =
      (P.take (k - 1) (by omega)).length G.c +
      G.c (P.node ⟨k - 1, by omega⟩) (Q.node ⟨b, by omega⟩) +
      (Q.drop b hb₂).length G.c := by
    unfold pathSwapMinus
    rw [dagPath_cast_length', DAGPath.length_concat, DAGPath.length_snoc, DAGPath.finish_take]
  have hmonge :
      G.c (P.node ⟨k - 1, by omega⟩) (Q.node ⟨b, by omega⟩) +
        G.c (Q.node ⟨b - 1, by omega⟩) (P.node ⟨k, by omega⟩) ≤
      G.c (P.node ⟨k - 1, by omega⟩) (P.node ⟨k, by omega⟩) +
        G.c (Q.node ⟨b - 1, by omega⟩) (Q.node ⟨b, by omega⟩) :=
    G.monge_le (P.mem_bounds _).1 hle₁ hlt₂ hle₃ (P.mem_bounds _).2
  linarith

/-! ### Lemma 3.2 (`l_SPexchange`), Lemma 3.3 (`l_bimontone`), and Lemma 3.4 (`l_depthmonotone`) -/

/-- **Lemma 3.2 (`l_SPexchange`, main.tex:536–544)**: if `P` (resp., `Q`) is a shortest $s$-$n$
path with $d_s^{\min}(n)$ (resp., $d_s^{\max}(n)$) links and
$m \in [d_s^{\min}(n) : d_s^{\max}(n)]$, then $Q \oplus_m P$ is a shortest $s$-$n$ path with $m$
links, and $D_s(n) = [d_s^{\min}(n) : d_s^{\max}(n)]$. -/
theorem shortestPath_exchange (G : MongeDAG s N) {n m : ℕ}
    (hn : s < n)
    (P : DAGPath s N (G.dMin n)) (hPs : P.start = s) (hPn : P.finish = n)
    (hPl : P.length G.c = G.minDist n)
    (Q : DAGPath s N (G.dMax n)) (hQs : Q.start = s) (hQn : Q.finish = n)
    (hQl : Q.length G.c = G.minDist n)
    (hm₁ : G.dMin n ≤ m) (hm₂ : m ≤ G.dMax n) :
    let R := pathSwapPlus P Q (G.dMin_pos hn) hm₁ hm₂ (by omega) (by omega)
    R.start = s ∧ R.finish = n ∧ R.length G.c = G.minDist n ∧
    R ∈ G.shortestLinkPaths m n ∧ m ∈ G.shortestLinkSet n := by
  have hdpos : 1 ≤ G.dMin n := G.dMin_pos hn
  have hstart : P.start ≤ Q.start := by omega
  have hfin : Q.finish ≤ P.finish := by omega
  let R := pathSwapPlus P Q hdpos hm₁ hm₂ hstart hfin
  let R' := pathSwapMinus P Q hdpos hm₁ hm₂ hstart hfin
  have hRs : R.start = s := by rw [pathSwapPlus_start, hQs]
  have hRf : R.finish = n := by rw [pathSwapPlus_finish, hPn]
  have hR's : R'.start = s := by rw [pathSwapMinus_start, hPs]
  have hR'f : R'.finish = n := by rw [pathSwapMinus_finish, hQn]
  have hswap := G.pathSwap_length_le P Q hdpos hm₁ hm₂ hstart hfin
  have hRge : G.minDist n ≤ R.length G.c := G.minDist_le_length R hRs hRf
  have hR'ge : G.minDist n ≤ R'.length G.c := G.minDist_le_length R' hR's hR'f
  have hRlen : R.length G.c = G.minDist n := by linarith
  have hm_sub : m ≤ n - s := le_trans hm₂ (G.dMax_le_sub hn)
  have hf_eq : G.minLinkLen m n = G.minDist n :=
    le_antisymm (hRlen ▸ G.minLinkLen_le_length R hRs hRf)
      (G.minDist_le_minLinkLen hn (le_trans hdpos hm₁) hm_sub)
  refine ⟨hRs, hRf, hRlen, (G.mem_shortestLinkPaths_eq_iff).mpr ⟨hRs, hRf, hRlen.trans hf_eq.symm⟩,
    (G.mem_shortestLinkSet_iff hn).mpr ⟨le_trans hdpos hm₁, hm_sub, hf_eq⟩⟩

/-- Interval characterization of $D_s(n)$ from **Lemma 3.2 (`l_SPexchange`, main.tex:541–543)**:
$D_s(n) = [d_s^{\min}(n) : d_s^{\max}(n)]$ for every $n \in [s : N]$. -/
theorem shortestLinkSet_eq_Icc (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    G.shortestLinkSet n = Finset.Icc (G.dMin n) (G.dMax n) := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · simp [shortestLinkSet_self, dMin_self, dMax_self]
  · ext m
    rw [Finset.mem_Icc]
    constructor
    · intro hm
      exact ⟨G.dMin_le_of_mem hm, G.le_dMax_of_mem hm⟩
    · rintro ⟨hm₁, hm₂⟩
      have hmin_mem := (G.mem_shortestLinkSet_iff hlt).mp (G.dMin_mem (le_of_lt hlt))
      have hmax_mem := (G.mem_shortestLinkSet_iff hlt).mp (G.dMax_mem (le_of_lt hlt))
      obtain ⟨P, hP⟩ := G.exists_shortestLinkPath hlt hnN hmin_mem.1 hmin_mem.2.1
      rcases (G.mem_shortestLinkPaths_eq_iff).mp hP with ⟨hPs, hPn, hPl⟩
      obtain ⟨Q, hQ⟩ := G.exists_shortestLinkPath hlt hnN hmax_mem.1 hmax_mem.2.1
      rcases (G.mem_shortestLinkPaths_eq_iff).mp hQ with ⟨hQs, hQn, hQl⟩
      exact (G.shortestPath_exchange hlt P hPs hPn (hPl.trans hmin_mem.2.2)
        Q hQs hQn (hQl.trans hmax_mem.2.2) hm₁ hm₂).2.2.2.2

/-- **Lemma 3.3 (`l_bimontone`, main.tex:555–564)**: for $N \ge n_1 \ge n_2 > s$,
$1 \le m_1 \le m_2 \le n_2 - s$, and $m \in [m_1 : m_2]$,
$f_s(m_1, n_1) + f_s(m_2, n_2) \ge f_s(m, n_1) + f_s(m_1 + m_2 - m, n_2)$. -/
theorem minLinkLen_bimonotone (G : MongeDAG s N) {n₁ n₂ m₁ m₂ m : ℕ}
    (hn₂ : s < n₂) (hn₂₁ : n₂ ≤ n₁) (hn₁N : n₁ ≤ N)
    (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n₂ - s)
    (hm_lo : m₁ ≤ m) (hm_hi : m ≤ m₂) :
    G.minLinkLen m n₁ + G.minLinkLen (m₁ + m₂ - m) n₂ ≤
      G.minLinkLen m₁ n₁ + G.minLinkLen m₂ n₂ := by
  obtain ⟨P, hP⟩ :=
    G.exists_shortestLinkPath (lt_of_lt_of_le hn₂ hn₂₁) hn₁N hm₁ (by omega)
  rcases (G.mem_shortestLinkPaths_eq_iff).mp hP with ⟨hPs, hPn₁, hPl⟩
  obtain ⟨Q, hQ⟩ :=
    G.exists_shortestLinkPath hn₂ (le_trans hn₂₁ hn₁N) (le_trans hm₁ hm₁₂) hm₂
  rcases (G.mem_shortestLinkPaths_eq_iff).mp hQ with ⟨hQs, hQn₂, hQl⟩
  have hstart : P.start ≤ Q.start := by omega
  have hfin : Q.finish ≤ P.finish := by omega
  let R := pathSwapPlus P Q hm₁ hm_lo hm_hi hstart hfin
  let R' := pathSwapMinus P Q hm₁ hm_lo hm_hi hstart hfin
  have hswap := G.pathSwap_length_le P Q hm₁ hm_lo hm_hi hstart hfin
  have hRle : G.minLinkLen m n₁ ≤ R.length G.c :=
    G.minLinkLen_le_length R (by rw [pathSwapPlus_start, hQs]) (by rw [pathSwapPlus_finish, hPn₁])
  have hR'le : G.minLinkLen (m₁ + m₂ - m) n₂ ≤ R'.length G.c :=
    G.minLinkLen_le_length R' (by rw [pathSwapMinus_start, hPs])
      (by rw [pathSwapMinus_finish, hQn₂])
  linarith

/-- Second part of **Lemma 3.3 (`l_bimontone`, main.tex:562–563)**:
$f_s(m, n)$ is submodular on $\mathcal{L}_s$. -/
theorem minLinkLen_submodular (G : MongeDAG s N) :
    IsSubmodularOn (LinkLattice s N) G.minLinkLen := by
  rw [isSubmodularOn_iff]
  rintro ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ hlt₁ hlt₂
  rcases mem_linkLattice_iff.mp hp₁ with ⟨_, hn₁N, hm₁, _⟩
  rcases mem_linkLattice_iff.mp hp₂ with ⟨hn₂, _, _, hm₂⟩
  have h := G.minLinkLen_bimonotone hn₂ (le_of_lt hlt₂) hn₁N hm₁ (le_of_lt hlt₁) hm₂
    (le_of_lt hlt₁) le_rfl
  rw [Nat.add_sub_cancel] at h
  linarith

/-- `TauCeti.IsSubmodular` formulation of **Lemma 3.3 (`l_bimontone`)** on `LinkPoint s N`. -/
theorem minLinkLen_tauCeti_isSubmodular (G : MongeDAG s N) :
    TauCeti.IsSubmodular (fun p : LinkPoint s N ↦ G.minLinkLen p.links p.vertex) :=
  isSubmodularOn_linkLattice_iff_tauCeti.mp G.minLinkLen_submodular

/-- Monotonicity of minimal optimal parents $\pi_s^{\min}(n)$ on $[s : N]$
(Section 3, lines 426–429). -/
theorem minParent_mono (G : MongeDAG s N) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.minParent n₁ ≤ G.minParent n₂ := by
  rcases eq_or_lt_of_le hsn₁ with rfl | hn₁
  · rw [G.minParent_self]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hn₁₂ with rfl | hn₁₂'
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      have h1 := (G.mem_optParents_iff hn₁).mp (G.minParent_mem (le_of_lt hn₁) (by omega))
      have h2 := (G.mem_optParents_iff (lt_trans hn₁ hn₁₂')).mp
        (G.minParent_mem (by omega) hn₂N)
      have hmonge := G.monge h2.1 hlt h1.2.1 hn₁₂' hn₂N
      have hlt_opt : G.minDist (G.minParent n₁) + G.c (G.minParent n₁) n₁ <
          G.minDist (G.minParent n₂) + G.c (G.minParent n₂) n₁ := by
        have hle := G.minDist_le_pred h2.1 (lt_trans hlt h1.2.1) (by omega)
        rcases lt_or_eq_of_le (h1.2.2 ▸ hle) with hstrict | heq
        · exact hstrict
        · have hmem : G.minParent n₂ ∈ G.optParents n₁ :=
            (G.mem_optParents_iff hn₁).mpr ⟨h2.1, lt_trans hlt h1.2.1, heq.symm.trans h1.2.2⟩
          exact absurd (G.minParent_le_of_mem hmem) (not_le_of_gt hlt)
      have hle2 := G.minDist_le_pred h1.1 (lt_trans h1.2.1 hn₁₂') hn₂N
      linarith [h2.2.2]

/-- Monotonicity of maximal optimal parents $\pi_s^{\max}(n)$ on $[s : N]$
(Section 3, lines 426–429). -/
theorem maxParent_mono (G : MongeDAG s N) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.maxParent n₁ ≤ G.maxParent n₂ := by
  rcases eq_or_lt_of_le hsn₁ with rfl | hn₁
  · rw [G.maxParent_self]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hn₁₂ with rfl | hn₁₂'
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      have h1 := (G.mem_optParents_iff hn₁).mp (G.maxParent_mem (le_of_lt hn₁) (by omega))
      have h2 := (G.mem_optParents_iff (lt_trans hn₁ hn₁₂')).mp
        (G.maxParent_mem (by omega) hn₂N)
      have hmonge := G.monge h2.1 hlt h1.2.1 hn₁₂' hn₂N
      have hlt_opt : G.minDist (G.maxParent n₂) + G.c (G.maxParent n₂) n₂ <
          G.minDist (G.maxParent n₁) + G.c (G.maxParent n₁) n₂ := by
        have hle := G.minDist_le_pred h1.1 (lt_trans h1.2.1 hn₁₂') hn₂N
        rcases lt_or_eq_of_le (h2.2.2 ▸ hle) with hstrict | heq
        · exact hstrict
        · have hmem : G.maxParent n₁ ∈ G.optParents n₂ :=
            (G.mem_optParents_iff (lt_trans hn₁ hn₁₂')).mpr
              ⟨h1.1, lt_trans h1.2.1 hn₁₂', heq.symm.trans h2.2.2⟩
          exact absurd (G.le_maxParent_of_mem hmem) (not_le_of_gt hlt)
      have hle1 := G.minDist_le_pred h2.1 (lt_trans hlt h1.2.1) (by omega)
      linarith [h1.2.2]

/-- **Lemma 3.4 (`l_depthmonotone`, main.tex:577–580), part 1**:
$d_s^{\min}(n)$ increases with $n \in [s : N]$. -/
theorem dMin_mono (G : MongeDAG s N) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.dMin n₁ ≤ G.dMin n₂ := by
  rcases eq_or_lt_of_le hsn₁ with rfl | hn₁
  · rw [G.dMin_self]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hn₁₂ with rfl | hn₁₂'
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      have hm₁ := (G.mem_shortestLinkSet_iff (lt_trans hn₁ hn₁₂')).mp (G.dMin_mem (by omega))
      have hm₂ := (G.mem_shortestLinkSet_iff hn₁).mp (G.dMin_mem (le_of_lt hn₁))
      have hsub := G.minLinkLen_bimonotone hn₁ hn₁₂ hn₂N hm₁.1 (le_of_lt hlt) hm₂.2.1
        (le_of_lt hlt) le_rfl
      rw [Nat.add_sub_cancel] at hsub
      have hstrict : G.minLinkLen (G.dMin n₁) n₁ < G.minLinkLen (G.dMin n₂) n₁ := by
        have hle := G.minDist_le_minLinkLen hn₁ hm₁.1 (le_trans (le_of_lt hlt) hm₂.2.1)
        rcases lt_or_eq_of_le (hm₂.2.2 ▸ hle) with hst | heq
        · exact hst
        · have hmem : G.dMin n₂ ∈ G.shortestLinkSet n₁ :=
            (G.mem_shortestLinkSet_iff hn₁).mpr
              ⟨hm₁.1, le_trans (le_of_lt hlt) hm₂.2.1, heq.symm.trans hm₂.2.2⟩
          exact absurd (G.dMin_le_of_mem hmem) (not_le_of_gt hlt)
      have hle2 := G.minDist_le_minLinkLen (lt_trans hn₁ hn₁₂') hm₂.1 (by omega)
      linarith [hm₁.2.2]

/-- **Lemma 3.4 (`l_depthmonotone`, main.tex:577–580), part 2**:
$d_s^{\max}(n)$ increases with $n \in [s : N]$. -/
theorem dMax_mono (G : MongeDAG s N) {n₁ n₂ : ℕ}
    (hsn₁ : s ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂N : n₂ ≤ N) :
    G.dMax n₁ ≤ G.dMax n₂ := by
  rcases eq_or_lt_of_le hsn₁ with rfl | hn₁
  · rw [G.dMax_self]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hn₁₂ with rfl | hn₁₂'
    · exact le_rfl
    · by_contra hlt
      push Not at hlt
      have hm₁ := (G.mem_shortestLinkSet_iff (lt_trans hn₁ hn₁₂')).mp (G.dMax_mem (by omega))
      have hm₂ := (G.mem_shortestLinkSet_iff hn₁).mp (G.dMax_mem (le_of_lt hn₁))
      have hsub := G.minLinkLen_bimonotone hn₁ hn₁₂ hn₂N hm₁.1 (le_of_lt hlt) hm₂.2.1
        (le_of_lt hlt) le_rfl
      rw [Nat.add_sub_cancel] at hsub
      have hstrict : G.minLinkLen (G.dMax n₂) n₂ < G.minLinkLen (G.dMax n₁) n₂ := by
        have hle := G.minDist_le_minLinkLen (lt_trans hn₁ hn₁₂') hm₂.1 (by omega)
        rcases lt_or_eq_of_le (hm₁.2.2 ▸ hle) with hst | heq
        · exact hst
        · have hmem : G.dMax n₁ ∈ G.shortestLinkSet n₂ :=
            (G.mem_shortestLinkSet_iff (lt_trans hn₁ hn₁₂')).mpr
              ⟨hm₂.1, by omega, heq.symm.trans hm₁.2.2⟩
          exact absurd (G.le_dMax_of_mem hmem) (not_le_of_gt hlt)
      have hle1 := G.minDist_le_minLinkLen hn₁ hm₁.1 (le_trans (le_of_lt hlt) hm₂.2.1)
      linarith [hm₂.2.2]

/-! ### Theorem 3.1 (`t_depth`, main.tex:457–462) -/

private theorem mem_shortestLinkSet_of_optParent (G : MongeDAG s N) {i n m : ℕ}
    (hn : s < n) (hnN : n ≤ N) (hi : i ∈ G.optParents n) (hm : m ∈ G.shortestLinkSet i) :
    m + 1 ∈ G.shortestLinkSet n := by
  have hi_spec := (G.mem_optParents_iff hn).mp hi
  have hP : ∃ P : DAGPath s N m, P.start = s ∧ P.finish = i ∧ P.length G.c = G.minDist i := by
    rcases eq_or_lt_of_le hi_spec.1 with rfl | hsi
    · rw [G.shortestLinkSet_self, Finset.mem_singleton] at hm
      subst hm
      exact ⟨DAGPath.nil s le_rfl (le_of_lt G.hsN), by simp, by simp, by simp [minDist_self]⟩
    · have hm' := (G.mem_shortestLinkSet_iff hsi).mp hm
      obtain ⟨P, hP⟩ := G.exists_shortestLinkPath hsi (by omega) hm'.1 hm'.2.1
      rcases (G.mem_shortestLinkPaths_eq_iff).mp hP with ⟨hPs, hPi, hPl⟩
      exact ⟨P, hPs, hPi, hPl.trans hm'.2.2⟩
  obtain ⟨P, hPs, hPi, hPl⟩ := hP
  let P' := P.snoc n (by omega) hnN
  have hP'len : P'.length G.c = G.minDist n := by
    rw [DAGPath.length_snoc, hPi, hPl, hi_spec.2.2]
  have hm_sub : m + 1 ≤ n - s := by
    have h := P'.links_le_diff
    rw [DAGPath.start_snoc, hPs, DAGPath.finish_snoc] at h
    exact h
  have hf_eq : G.minLinkLen (m + 1) n = G.minDist n :=
    le_antisymm (hP'len ▸ G.minLinkLen_le_length P' (by simp [P', hPs]) (by simp [P']))
      (G.minDist_le_minLinkLen hn (by omega) hm_sub)
  exact (G.mem_shortestLinkSet_iff hn).mpr ⟨by omega, hm_sub, hf_eq⟩

private theorem exists_optParent_of_mem_shortestLinkSet (G : MongeDAG s N) {n m : ℕ}
    (hn : s < n) (hnN : n ≤ N) (hm : m ∈ G.shortestLinkSet n) :
    ∃ i ∈ G.optParents n, m - 1 ∈ G.shortestLinkSet i := by
  have hm' := (G.mem_shortestLinkSet_iff hn).mp hm
  obtain ⟨P, hP⟩ := G.exists_shortestLinkPath hn hnN hm'.1 hm'.2.1
  rcases (G.mem_shortestLinkPaths_eq_iff).mp hP with ⟨hPs, hPn, hPl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let i := P.init.finish
  have hsi : s ≤ i := by
    rw [← hPs, ← DAGPath.start_init]
    exact P.init.start_le_finish
  have hin : i < n := by rw [← hPn]; exact P.init_finish_lt
  have hlen_split := P.length_eq_init_add G.c
  rw [hPn] at hlen_split
  change P.length G.c = P.init.length G.c + G.c i n at hlen_split
  have hPinit_ge : G.minDist i ≤ P.init.length G.c :=
    G.minDist_le_length P.init (by simp [hPs]) rfl
  have hdist_le : G.minDist n ≤ G.minDist i + G.c i n := G.minDist_le_pred hsi hin hnN
  have hPinit_eq : P.init.length G.c = G.minDist i := by linarith [hPl, hm'.2.2]
  have hi_opt : i ∈ G.optParents n :=
    (G.mem_optParents_iff hn).mpr ⟨hsi, hin, by linarith [hPl, hm'.2.2]⟩
  refine ⟨i, hi_opt, ?_⟩
  simp only [Nat.succ_sub_one]
  rcases eq_or_lt_of_le hsi with heqi | hsi'
  · have hk0 : k = 0 := by
      have h := P.init.links_le_diff
      rw [DAGPath.start_init, hPs] at h
      change k ≤ i - s at h
      omega
    subst hk0
    rw [← heqi]
    simp [shortestLinkSet_self]
  · have hkpos : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      subst hkeq
      have : P.init.start = P.init.finish := rfl
      rw [DAGPath.start_init, hPs] at this
      omega
    have hksub : k ≤ i - s := by
      have h := P.init.links_le_diff
      rw [DAGPath.start_init, hPs] at h
      exact h
    have hf_eq : G.minLinkLen k i = G.minDist i :=
      le_antisymm (hPinit_eq ▸ G.minLinkLen_le_length P.init (by simp [hPs]) rfl)
        (G.minDist_le_minLinkLen hsi' hkpos hksub)
    exact (G.mem_shortestLinkSet_iff hsi').mpr ⟨hkpos, hksub, hf_eq⟩

/-- **Theorem 3.1 (`t_depth`, main.tex:457–462), minimal SPT part**: the depth of every
$n \in [s : N]$ in $T_s^{\min}$ is exactly $d_s^{\min}(n)$. -/
theorem sptDepth_minParent_eq_dMin (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    sptDepth s G.minParent n = G.dMin n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hsn with rfl | hn
    · rw [sptDepth_self, G.dMin_self]
    · have hpi_mem := G.minParent_mem (le_of_lt hn) hnN
      have hpi_spec := (G.mem_optParents_iff hn).mp hpi_mem
      rw [G.sptDepth_of_parentSelection G.isParentSelection_minParent hn hnN,
        ih (G.minParent n) hpi_spec.2.1 hpi_spec.1 (by omega)]
      apply le_antisymm
      · obtain ⟨i, hi_opt, hmem_i⟩ :=
          G.exists_optParent_of_mem_shortestLinkSet hn hnN (G.dMin_mem (le_of_lt hn))
        have hi_spec := (G.mem_optParents_iff hn).mp hi_opt
        have h1 : G.dMin (G.minParent n) ≤ G.dMin i :=
          G.dMin_mono hpi_spec.1 (G.minParent_le_of_mem hi_opt) (by omega)
        have h2 : G.dMin i ≤ G.dMin n - 1 := G.dMin_le_of_mem hmem_i
        have hpos : 1 ≤ G.dMin n := G.dMin_pos hn
        omega
      · have hmem := G.mem_shortestLinkSet_of_optParent hn hnN hpi_mem (G.dMin_mem hpi_spec.1)
        have hle := G.dMin_le_of_mem hmem
        omega

/-- **Theorem 3.1 (`t_depth`, main.tex:457–462), maximal SPT part**: the depth of every
$n \in [s : N]$ in $T_s^{\max}$ is exactly $d_s^{\max}(n)$. -/
theorem sptDepth_maxParent_eq_dMax (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    sptDepth s G.maxParent n = G.dMax n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hsn with rfl | hn
    · rw [sptDepth_self, G.dMax_self]
    · have hpi_mem := G.maxParent_mem (le_of_lt hn) hnN
      have hpi_spec := (G.mem_optParents_iff hn).mp hpi_mem
      rw [G.sptDepth_of_parentSelection G.isParentSelection_maxParent hn hnN,
        ih (G.maxParent n) hpi_spec.2.1 hpi_spec.1 (by omega)]
      apply le_antisymm
      · have hmem := G.mem_shortestLinkSet_of_optParent hn hnN hpi_mem (G.dMax_mem hpi_spec.1)
        have hle := G.le_dMax_of_mem hmem
        omega
      · obtain ⟨i, hi_opt, hmem_i⟩ :=
          G.exists_optParent_of_mem_shortestLinkSet hn hnN (G.dMax_mem (le_of_lt hn))
        have hi_spec := (G.mem_optParents_iff hn).mp hi_opt
        have h1 : G.dMax i ≤ G.dMax (G.maxParent n) :=
          G.dMax_mono hi_spec.1 (G.le_maxParent_of_mem hi_opt) (by omega)
        have h2 : G.dMax n - 1 ≤ G.dMax i := G.le_dMax_of_mem hmem_i
        have hpos : 1 ≤ G.dMax n := le_trans (G.dMin_pos hn) (G.dMin_le_dMax (le_of_lt hn))
        omega

/-- **Theorem 3.1 (`t_depth`, main.tex:460–461)**: all nodes with the same depth in $T_s^{\min}$
are consecutive (order-convex in $[s : N]$). -/
theorem sptDepth_minParent_consecutive (G : MongeDAG s N) {n₁ n₂ n₃ : ℕ}
    (hs₁ : s ≤ n₁) (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (h₃N : n₃ ≤ N)
    (heq : sptDepth s G.minParent n₁ = sptDepth s G.minParent n₃) :
    sptDepth s G.minParent n₂ = sptDepth s G.minParent n₁ := by
  rw [G.sptDepth_minParent_eq_dMin hs₁ (by omega),
    G.sptDepth_minParent_eq_dMin (by omega) h₃N] at heq
  rw [G.sptDepth_minParent_eq_dMin (by omega) (by omega),
    G.sptDepth_minParent_eq_dMin hs₁ (by omega)]
  have h1 := G.dMin_mono hs₁ h₁₂ (by omega)
  have h2 := G.dMin_mono (by omega) h₂₃ h₃N
  omega

/-- **Theorem 3.1 (`t_depth`, main.tex:460–461)**: all nodes with the same depth in $T_s^{\max}$
are consecutive (order-convex in $[s : N]$). -/
theorem sptDepth_maxParent_consecutive (G : MongeDAG s N) {n₁ n₂ n₃ : ℕ}
    (hs₁ : s ≤ n₁) (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (h₃N : n₃ ≤ N)
    (heq : sptDepth s G.maxParent n₁ = sptDepth s G.maxParent n₃) :
    sptDepth s G.maxParent n₂ = sptDepth s G.maxParent n₁ := by
  rw [G.sptDepth_maxParent_eq_dMax hs₁ (by omega),
    G.sptDepth_maxParent_eq_dMax (by omega) h₃N] at heq
  rw [G.sptDepth_maxParent_eq_dMax (by omega) (by omega),
    G.sptDepth_maxParent_eq_dMax hs₁ (by omega)]
  have h1 := G.dMax_mono hs₁ h₁₂ (by omega)
  have h2 := G.dMax_mono (by omega) h₂₃ h₃N
  omega

end MongeDAG

end Papers.arxiv_2408_00227
