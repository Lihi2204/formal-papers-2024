module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Afshari, M. Afshari, "Eccentricity and
   algebraic connectivity of graphs", arXiv:2407.02535, https://arxiv.org/abs/2407.02535, DOI:
   https://doi.org/10.1016/j.disc.2025.114663. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02535.CutLayerBounds

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Eccentricity Vertex-Count Lower Bound on Algebraic Connectivity

This module formalizes the vertex-count distance-power lower bound (`\label{g1}` for $\ell \ge 3$,
lines 97–106 and proof lines 122–275; the cited $\ell = 2$ bound $\lambda_2 \ge s_2 / n$ from
Afshari 2023 is external prior work and unformalized) under standard Lean axioms for
B. Afshari and M. Afshari, *Eccentricity and Algebraic Connectivity of Graphs*
(`arXiv:2407.02535`,
`Eccentricity_and_algebraic_connectivity_of_graphs.tex`), together
with its diameter corollary (guarded by $2 \le \mathrm{diam}(G)$), Mohar's bound, sharpness
counterexamples at $d = 1$ ($K_3$) and $\ell = 2$ ($P_4$), and a joint non-vacuity witness on
$P_4$:

1. **Spectral contradiction for $\gamma L(G) - L(G^{(\ell)}) \succeq 0$ ($\ell \ge 3$)**
   (`Papers.arxiv_2407_02535.posSemidef_sub_graphPower_of_three_le`): assuming a negative
   eigenvalue $\mu < 0$ of $M = \gamma L(G) - L(G^{(\ell)})$ with eigenvector $v$, we transfer
   $G$ to `Fin n` via an antitone permutation of $v$, normalize the maximum positive prefix cut
   to $1$, apply `prefixCutSum_graphPower_le_gamma`, and obtain the contradiction
   $0 \le \mu \sum_{i < k} x'_i < 0$.
2. **Main vertex-count theorem**:
   `Papers.arxiv_2407_02535.mul_eccentLeCount_div_le_algebraicConnectivity` proves
   $$\frac{4 s_\ell(G)}{(\ell - 2 + 4/n) n^2} \le a(G)$$
   for every simple graph $G$ on a nontrivial finite vertex type and every $\ell \ge 3$.
3. **Diameter corollary and Mohar's bound**:
   `Papers.arxiv_2407_02535.four_div_le_algebraicConnectivity_of_two_le_diam` establishes
   $\frac{4}{(d - 2 + 4/n) n} \le a(G)$ whenever $G$ is connected with $\mathrm{diam}(G) \ge 2$,
   and `Papers.arxiv_2407_02535.four_div_diam_mul_card_le_algebraicConnectivity` deduces
   Mohar's bound $\frac{4}{d n} \le a(G)$ for all connected graphs on nontrivial finite vertex
   sets.
4. **Sharpness counterexamples and joint non-vacuity witness**:
   - `Papers.arxiv_2407_02535.top_fin_three_diam_one_counterexample` shows that $K_3$ satisfies
     $\mathrm{diam}(K_3) = 1$ and $a(K_3) = 3 < 4 = \frac{4}{(1 - 2 + 4/3) \cdot 3}$, so the
     guard $2 \le \mathrm{diam}(G)$ is sharp.
   - `Papers.arxiv_2407_02535.pathGraph_four_cutSum_two_gt_gamma` shows that $P_4$ with
     $x = (3/2, 1/2, -1/2, -3/2)$ satisfies all normalized prefix-cut hypotheses while its
     $2$-power cut sum at $k = 2$ is $5 > 4 = \gamma(\ell = 2)$, so $3 \le \ell$ is sharp.
   - `Papers.arxiv_2407_02535.pathGraph_four_vertexCountBound_witness` verifies all hypotheses
     and exact bounds on `SimpleGraph.pathGraph 4` at $\ell = 3$ and $\mathrm{diam}(P_4) = 3$.
   - `Papers.arxiv_2407_02535.pathGraph_three_diam_two_witness` verifies the boundary
     $\mathrm{diam}(P_3) = 2$ case of the diameter corollary.
   - `Papers.arxiv_2407_02535.pathGraph_five_vertexCountBound_witness` verifies
     $0 < s_3(P_5) = 3 < 5$ and $4/15 \le a(P_5)$ on `SimpleGraph.pathGraph 5`.

## Main declarations

* `Papers.arxiv_2407_02535.posSemidef_sub_graphPower_of_three_le`
* `Papers.arxiv_2407_02535.mul_eccentLeCount_div_le_algebraicConnectivity`
* `Papers.arxiv_2407_02535.four_div_le_algebraicConnectivity_of_two_le_diam`
* `Papers.arxiv_2407_02535.four_div_diam_mul_card_le_algebraicConnectivity`
* `Papers.arxiv_2407_02535.top_fin_three_diam_one_counterexample`
* `Papers.arxiv_2407_02535.pathGraph_four_cutSum_two_gt_gamma`
* `Papers.arxiv_2407_02535.pathGraph_four_vertexCountBound_witness`
* `Papers.arxiv_2407_02535.pathGraph_three_diam_two_witness`
* `Papers.arxiv_2407_02535.pathGraph_five_vertexCountBound_witness`

## Source correspondence

* `Eccentricity_and_algebraic_connectivity_of_graphs.tex`
  (`arXiv:2407.02535`):
  - Spectral contradiction (`M \succeq 0`, lines 125–148 and 262–275):
    `posSemidef_sub_graphPower_of_three_le`.
  - Main theorem (`\label{g1}`, abstract lines 55–56 for $\ell \ge 3$ — $\ell = 2$ is cited
    external prior work and unformalized — text lines 97–101, proof lines 122–136):
    `mul_eccentLeCount_div_le_algebraicConnectivity`.
  - Diameter corollary and Mohar's bound (abstract lines 57–58, text lines 102–106; guarded by
    `2 ≤ G.diam`):
    `four_div_le_algebraicConnectivity_of_two_le_diam`,
    `four_div_diam_mul_card_le_algebraicConnectivity`.

## Formalization Notes

See `README.md#formalization-notes` for the explicit `2 ≤ G.diam` requirement on the
diameter corollary (lines 57–58 and 103–106 of the source omit `d ≥ 2`, while the statement
fails on complete graphs $K_n$ with $n \ge 3$ and $d = 1$, witnessed by
`top_fin_three_diam_one_counterexample`).
-/

public section

namespace Papers.arxiv_2407_02535

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Positive-Semidefinite Laplacian Comparison for Distance Powers ($\ell \ge 3$) -/

private lemma sum_lapMatrix_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V → ℝ) :
    ∑ u : V, (H.lapMatrix ℝ *ᵥ v) u = 0 := by
  have h1 : (1 : V → ℝ) ⬝ᵥ (H.lapMatrix ℝ *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (H.isSymm_lapMatrix ℝ).eq, H.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
  simpa [dotProduct] using h1

private lemma lapMatrix_comap_mulVec {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : Fin n ≃ V) [DecidableRel (H.comap e).Adj]
    (v : V → ℝ) (i : Fin n) :
    ((H.comap e).lapMatrix ℝ *ᵥ (v ∘ e)) i = (H.lapMatrix ℝ *ᵥ v) (e i) := by
  rw [lapMatrix_mulVec_apply', lapMatrix_mulVec_apply']
  refine Finset.sum_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun u hu ↦ ⟨e.symm u, ?_, e.apply_symm_apply u⟩) (fun _ _ ↦ rfl)
  · rw [mem_neighborFinset] at hj ⊢
    exact hj
  · rw [mem_neighborFinset] at hu ⊢
    simpa [comap_adj] using hu

private lemma graphPower_comap_eq {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : Fin n ≃ V)
    (l : ℕ) :
    (G.comap e).graphPower l = (G.graphPower l).comap e := by
  let iso : G.comap e ≃g G := ⟨e, Iff.rfl⟩
  ext i j
  exact ((iso.graphPower l).map_rel_iff (a := i) (b := j)).symm

private lemma exists_pos_prefixCutSum_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x)
    (hsum : ∑ i : Fin n, x i = 0) (hsq : ∑ i : Fin n, x i ^ 2 = 1) :
    ∃ q ∈ Finset.Ico 1 n, 0 < prefixCutSum G x q := by
  classical
  by_contra! hnonpos
  have hadj : ∀ a b : Fin n, G.Adj a b → x a = x b := by
    have hpair : ∀ a b : Fin n, a < b → G.Adj a b → x a = x b := by
      intro a b hab hG_adj
      have ha1 : 1 ≤ a.val + 1 := Nat.succ_pos _
      have hab_val : a.val < b.val := hab
      have han : a.val + 1 < n := by omega
      have hcut0 : prefixCutSum G x (a.val + 1) ≤ 0 :=
        hnonpos (a.val + 1) (Finset.mem_Ico.mpr ⟨ha1, han⟩)
      have hmem : (a, b) ∈ prefixCutPairs G (a.val + 1) :=
        mem_prefixCutPairs.mpr ⟨Nat.lt_succ_self _, hab_val, hG_adj⟩
      have hnonneg : ∀ p ∈ prefixCutPairs G (a.val + 1), 0 ≤ x p.1 - x p.2 := by
        intro p hp
        rw [mem_prefixCutPairs] at hp
        exact sub_nonneg.mpr (hx (Fin.le_def.mpr (hp.1.le.trans hp.2.1)))
      have hle : x a - x b ≤ prefixCutSum G x (a.val + 1) := by
        rw [prefixCutSum_def]
        exact Finset.single_le_sum hnonneg hmem
      have hge : 0 ≤ x a - x b := hnonneg (a, b) hmem
      linarith
    intro a b hG_adj
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hpair a b hab hG_adj
    · rfl
    · exact (hpair b a hba hG_adj.symm).symm
  have hconst : ∀ a b : Fin n, x a = x b := by
    intro a b
    obtain ⟨w⟩ := hG a b
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  have hn0 : 0 < n := Fin.pos (hG.nonempty.some)
  let i0 : Fin n := ⟨0, hn0⟩
  have hx0 : (n : ℝ) * x i0 = 0 := by
    have heq : ∑ i : Fin n, x i = ∑ _i : Fin n, x i0 :=
      Finset.sum_congr rfl fun i _ ↦ hconst i i0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heq
    linarith
  have hxi0 : x i0 = 0 :=
    (mul_eq_zero.mp hx0).resolve_left (Nat.cast_ne_zero.mpr hn0.ne')
  have hx_zero : ∀ i : Fin n, x i = 0 := fun i ↦ (hconst i i0).trans hxi0
  simp [hx_zero] at hsq

private lemma sum_prefixSet_pos_of_cutSum_eq_one {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    (hx : Antitone x) (hsum : ∑ i : Fin n, x i = 0) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hk_cut : prefixCutSum G x k = 1) :
    0 < ∑ i ∈ prefixSet n k, x i := by
  classical
  have hzero_sum : ∑ i ∈ prefixSet n k, x i + ∑ j ∈ complSet n k, x j = 0 := by
    rw [complSet_eq_sdiff, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), hsum]
    ring
  have hprod : ∑ p ∈ prefixSet n k ×ˢ complSet n k, (x p.1 - x p.2) =
      (n : ℝ) * ∑ i ∈ prefixSet n k, x i := by
    rw [Finset.sum_product]
    have hinner : ∀ i ∈ prefixSet n k,
        ∑ j ∈ complSet n k, (x i - x j) =
          ((n - k : ℕ) : ℝ) * x i - ∑ j ∈ complSet n k, x j := by
      intro i _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_complSet hkn.le]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, card_prefixSet hkn.le]
    have hcomp_sum : ∑ j ∈ complSet n k, x j = -∑ i ∈ prefixSet n k, x i := by linarith
    rw [hcomp_sum]
    push_cast [Nat.cast_sub hkn.le]
    ring
  have hnonneg : ∀ p ∈ prefixSet n k ×ˢ complSet n k, 0 ≤ x p.1 - x p.2 := by
    intro p hp
    rw [Finset.mem_product, mem_prefixSet, mem_complSet] at hp
    exact sub_nonneg.mpr (hx (Fin.le_def.mpr (hp.1.le.trans hp.2)))
  have hpos_prod : 0 < ∑ p ∈ prefixSet n k ×ˢ complSet n k, (x p.1 - x p.2) := by
    by_contra! hle
    have hprod0 : ∑ p ∈ prefixSet n k ×ˢ complSet n k, (x p.1 - x p.2) = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnonneg)
    have hpair0 : ∀ p ∈ prefixSet n k ×ˢ complSet n k, x p.1 - x p.2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hprod0
    have hcut0 : prefixCutSum G x k = 0 := by
      rw [prefixCutSum_def]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [mem_prefixCutPairs] at hp
      exact hpair0 p (Finset.mem_product.mpr ⟨mem_prefixSet.mpr hp.1, mem_complSet.mpr hp.2.1⟩)
    linarith
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  nlinarith

/-- Positive-semidefinite Laplacian comparison for distance powers with $\ell \ge 3$: for every
connected simple graph $G$ on a nontrivial finite vertex set $V$ and every $\ell \ge 3$,
$\left((\ell - 2 + \frac{4}{|V|}) \frac{|V|^2}{4}\right) L(G) - L(G^{(\ell)}) \succeq 0$. -/
theorem posSemidef_sub_graphPower_of_three_le
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {l : ℕ} (hl : 3 ≤ l)
    [DecidableRel G.Adj] [DecidableRel (G.graphPower l).Adj] :
    ((((l : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 4) •
        G.lapMatrix ℝ - (G.graphPower l).lapMatrix ℝ).PosSemidef := by
  classical
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  let γ : ℝ := ((l : ℝ) - 2 + 4 / (n : ℝ)) * (n : ℝ) ^ 2 / 4
  let M : Matrix V V ℝ := γ • G.lapMatrix ℝ - (G.graphPower l).lapMatrix ℝ
  have hHerm : M.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ ((G.graphPower l).isHermitian_lapMatrix ℝ)
    exact (G.isHermitian_lapMatrix ℝ).smul (IsSelfAdjoint.all γ)
  by_contra hnot_psd
  rw [hHerm.posSemidef_iff_eigenvalues_nonneg, Pi.le_def, not_forall] at hnot_psd
  obtain ⟨i₀, hi₀⟩ := hnot_psd
  have hμ_neg : hHerm.eigenvalues i₀ < 0 := lt_of_not_ge hi₀
  set μ : ℝ := hHerm.eigenvalues i₀
  let v : V → ℝ := fun u ↦ hHerm.eigenvectorBasis i₀ u
  have heig : M *ᵥ v = μ • v := hHerm.mulVec_eigenvectorBasis i₀
  have hv_sq : ∑ u : V, v u ^ 2 = 1 := by
    have hnorm := (hHerm.eigenvectorBasis.orthonormal).1 i₀
    have hnorm_sq : ‖hHerm.eigenvectorBasis i₀‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm_sq
    simpa [Real.norm_eq_abs, sq_abs, v] using hnorm_sq
  have hv_sum : ∑ u : V, v u = 0 := by
    have hMv_sum : ∑ u : V, (M *ᵥ v) u = 0 := by
      have hMv_eq : ∀ u : V, (M *ᵥ v) u =
          γ * (G.lapMatrix ℝ *ᵥ v) u - ((G.graphPower l).lapMatrix ℝ *ᵥ v) u := by
        intro u
        simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
      simp_rw [hMv_eq, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_lapMatrix_mulVec_eq_zero G v, sum_lapMatrix_mulVec_eq_zero (G.graphPower l) v]
      ring
    have hμ_sum : μ * ∑ u : V, v u = 0 := by
      have heig_sum : ∑ u : V, (M *ᵥ v) u = ∑ u : V, (μ • v) u :=
        Finset.sum_congr rfl fun u _ ↦ congr_fun heig u
      rw [hMv_sum] at heig_sum
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at heig_sum
      exact heig_sum.symm
    exact (mul_eq_zero.mp hμ_sum).resolve_left hμ_neg.ne
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (v ∘ e₀)
  let e : Fin n ≃ V := σ.trans e₀
  let x : Fin n → ℝ := v ∘ e
  have hx_anti : Antitone x := by
    change Antitone ((v ∘ e₀) ∘ σ)
    exact Tuple.antitone_sortDesc (v ∘ e₀)
  have hx_sum : ∑ i : Fin n, x i = 0 := by
    simpa [x] using Equiv.sum_comp e v |>.trans hv_sum
  have hx_sq : ∑ i : Fin n, x i ^ 2 = 1 := by
    simpa [x] using Equiv.sum_comp e (fun u ↦ v u ^ 2) |>.trans hv_sq
  let G₀ : SimpleGraph (Fin n) := G.comap e
  let eIso : G₀ ≃g G := ⟨e, Iff.rfl⟩
  have hG₀_conn : G₀.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨w⟩ := hG (e i) (e j)
    exact ⟨(w.map eIso.symm.toHom).copy (e.symm_apply_apply i) (e.symm_apply_apply j)⟩
  have hIco_ne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn2⟩⟩
  obtain ⟨q₀, hq₀, hq₀_pos⟩ := exists_pos_prefixCutSum_of_connected hG₀_conn hx_anti hx_sum hx_sq
  obtain ⟨k, hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.Ico 1 n) (prefixCutSum G₀ x) hIco_ne
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk_mem).1
  have hkn : k < n := (Finset.mem_Ico.mp hk_mem).2
  set C : ℝ := prefixCutSum G₀ x k
  have hC_pos : 0 < C := hq₀_pos.trans_le (hk_max q₀ hq₀)
  let x' : Fin n → ℝ := C⁻¹ • x
  have hx'_anti : Antitone x' := fun i j hij ↦
    mul_le_mul_of_nonneg_left (hx_anti hij) (inv_nonneg.mpr hC_pos.le)
  have hx'_sum : ∑ i : Fin n, x' i = 0 := by
    simp [x', ← Finset.mul_sum, hx_sum]
  have hx'_cut_k : prefixCutSum G₀ x' k = 1 := by
    rw [prefixCutSum_smul, show prefixCutSum G₀ x k = C from rfl, inv_mul_cancel₀ hC_pos.ne']
  have hcut : ∀ q : ℕ, 1 ≤ q → q < n → prefixCutSum G₀ x' q ≤ 1 := by
    intro q hq1 hqn
    rw [prefixCutSum_smul, ← div_eq_inv_mul, div_le_one hC_pos]
    exact hk_max q (Finset.mem_Ico.mpr ⟨hq1, hqn⟩)
  have hpow_le := prefixCutSum_graphPower_le_gamma hG₀_conn hx'_anti hcut hk1 hkn hl
  have hpow_comap : G₀.graphPower l = (G.graphPower l).comap e := graphPower_comap_eq G e l
  have hM_mulVec : ∀ i : Fin n,
      γ * (G₀.lapMatrix ℝ *ᵥ x') i - ((G₀.graphPower l).lapMatrix ℝ *ᵥ x') i = μ * x' i := by
    intro i
    have hLG : (G₀.lapMatrix ℝ *ᵥ x') i = C⁻¹ * (G.lapMatrix ℝ *ᵥ v) (e i) := by
      have heq : x' = (fun u ↦ C⁻¹ * v u) ∘ e := rfl
      rw [heq, lapMatrix_comap_mulVec G e]
      have hsmul : G.lapMatrix ℝ *ᵥ (fun u ↦ C⁻¹ * v u) = C⁻¹ • (G.lapMatrix ℝ *ᵥ v) := by
        simpa [Pi.smul_def, smul_eq_mul] using Matrix.mulVec_smul (G.lapMatrix ℝ) C⁻¹ v
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
    have hLGl : ((G₀.graphPower l).lapMatrix ℝ *ᵥ x') i =
        C⁻¹ * ((G.graphPower l).lapMatrix ℝ *ᵥ v) (e i) := by
      have heq : x' = (fun u ↦ C⁻¹ * v u) ∘ e := rfl
      have hlap : (G₀.graphPower l).lapMatrix ℝ = ((G.graphPower l).comap e).lapMatrix ℝ := by
        congr 1
      rw [hlap, heq, lapMatrix_comap_mulVec (G.graphPower l) e]
      have hsmul : (G.graphPower l).lapMatrix ℝ *ᵥ (fun u ↦ C⁻¹ * v u) =
          C⁻¹ • ((G.graphPower l).lapMatrix ℝ *ᵥ v) := by
        simpa [Pi.smul_def, smul_eq_mul] using
          Matrix.mulVec_smul ((G.graphPower l).lapMatrix ℝ) C⁻¹ v
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
    have hM_at := congr_fun heig (e i)
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hM_at
    rw [hLG, hLGl]
    change γ * (C⁻¹ * (G.lapMatrix ℝ *ᵥ v) (e i)) -
        C⁻¹ * ((G.graphPower l).lapMatrix ℝ *ᵥ v) (e i) = μ * (C⁻¹ * v (e i))
    calc
      γ * (C⁻¹ * (G.lapMatrix ℝ *ᵥ v) (e i)) -
          C⁻¹ * ((G.graphPower l).lapMatrix ℝ *ᵥ v) (e i)
          = C⁻¹ * (γ * (G.lapMatrix ℝ *ᵥ v) (e i) -
              ((G.graphPower l).lapMatrix ℝ *ᵥ v) (e i)) := by ring
      _ = C⁻¹ * (μ * v (e i)) := by rw [hM_at]
      _ = μ * (C⁻¹ * v (e i)) := by ring
  have hsum_ident : γ * prefixCutSum G₀ x' k - prefixCutSum (G₀.graphPower l) x' k =
      μ * ∑ i ∈ prefixSet n k, x' i := by
    rw [← sum_prefixSet_lapMatrix_mulVec G₀ x' k,
      ← sum_prefixSet_lapMatrix_mulVec (G₀.graphPower l) x' k,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [smul_eq_mul] using hM_mulVec i
  have hprefix_pos : 0 < ∑ i ∈ prefixSet n k, x' i :=
    sum_prefixSet_pos_of_cutSum_eq_one hx'_anti hx'_sum hk1 hkn hx'_cut_k
  have hneg : μ * ∑ i ∈ prefixSet n k, x' i < 0 :=
    mul_neg_of_neg_of_pos hμ_neg hprefix_pos
  have hnonneg : 0 ≤ γ * prefixCutSum G₀ x' k - prefixCutSum (G₀.graphPower l) x' k := by
    rw [hx'_cut_k, mul_one]
    exact sub_nonneg.mpr hpow_le
  linarith

/-! ### 2. Main Vertex-Count Bound, Diameter Corollary, and Mohar's Bound -/

/-- Main eccentricity vertex-count lower bound on algebraic connectivity: on any nontrivial finite
vertex set $V$, for every simple graph $G$ and every $\ell \ge 3$,
$$\frac{4 s_\ell(G)}{(\ell - 2 + 4 / |V|) |V|^2} \le a(G).$$ -/
theorem mul_eccentLeCount_div_le_algebraicConnectivity
    {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) {l : ℕ} (hl : 3 ≤ l) :
    (4 * (eccentLeCount G l : ℝ)) /
        (((l : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2) ≤
      G.algebraicConnectivity := by
  by_cases hG : G.Connected
  · classical
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hl2 : (0 : ℝ) < (l : ℝ) - 2 := by
      have : (2 : ℝ) < l := by exact_mod_cast (by omega : 2 < l)
      linarith
    have hγ_pos : 0 < ((l : ℝ) - 2 + 4 / n) * n ^ 2 / 4 := by positivity
    have hpsd := posSemidef_sub_graphPower_of_three_le hG hl
    have hdiv := div_le_algebraicConnectivity_of_posSemidef_sub_graphPower G l hγ_pos hpsd
    have heq : (4 * (eccentLeCount G l : ℝ)) / (((l : ℝ) - 2 + 4 / n) * n ^ 2) =
        (eccentLeCount G l : ℝ) / (((l : ℝ) - 2 + 4 / n) * n ^ 2 / 4) := by
      field_simp
    rwa [heq]
  · rw [eccentLeCount_eq_zero_of_not_connected hG, Nat.cast_zero, mul_zero, zero_div]
    exact algebraicConnectivity_nonneg G

/-- Diameter-refined lower bound on algebraic connectivity: for every connected finite simple
graph $G$ on a nontrivial vertex set with $\mathrm{diam}(G) \ge 2$,
$$\frac{4}{(\mathrm{diam}(G) - 2 + 4 / |V|) |V|} \le a(G).$$ -/
theorem four_div_le_algebraicConnectivity_of_two_le_diam
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hd : 2 ≤ G.diam) :
    4 / (((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) ≤
      G.algebraicConnectivity := by
  rcases eq_or_lt_of_le hd with hd2 | hd3
  · have h1 := one_le_algebraicConnectivity_of_diam_le_two hG hd2.symm.le
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq :
        4 / (((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) = 1 := by
      rw [← hd2]
      push_cast
      field_simp
      ring
    rwa [heq]
  · have hmain := mul_eccentLeCount_div_le_algebraicConnectivity G hd3
    rw [eccentLeCount_diam hG] at hmain
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have heq :
        4 / (((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) =
          (4 * (Fintype.card V : ℝ)) /
            (((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2) := by
      field_simp
    rwa [heq]

/-- Mohar's algebraic connectivity lower bound: for every connected finite simple graph $G$ on a
nontrivial vertex set $V$,
$$\frac{4}{\mathrm{diam}(G) \cdot |V|} \le a(G).$$ -/
theorem four_div_diam_mul_card_le_algebraicConnectivity
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    4 / ((G.diam : ℝ) * (Fintype.card V : ℝ)) ≤ G.algebraicConnectivity := by
  have hd_ne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hG
  have hd1 : 1 ≤ G.diam := Nat.one_le_iff_ne_zero.mpr hd_ne
  rcases eq_or_lt_of_le hd1 with hd_eq1 | hd2
  · have htop : G = ⊤ := G.diam_eq_one.mp hd_eq1.symm
    subst htop
    rw [← hd_eq1, algebraicConnectivity_top]
    have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
    have h4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by nlinarith
    rw [Nat.cast_one, one_mul, div_le_iff₀ hn_pos]
    exact h4
  · have hrefined := four_div_le_algebraicConnectivity_of_two_le_diam hG hd2
    have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
    have h4n : 4 / (Fintype.card V : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    have hd_pos : (0 : ℝ) < G.diam := by
      exact_mod_cast (show 0 < G.diam by omega)
    have hden_pos :
        0 < ((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) := by
      have : (2 : ℝ) ≤ G.diam := by exact_mod_cast hd2
      have h4n_pos : 0 < 4 / (Fintype.card V : ℝ) := by positivity
      positivity
    have hden_le :
        ((G.diam : ℝ) - 2 + 4 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ≤
          (G.diam : ℝ) * (Fintype.card V : ℝ) := by
      nlinarith
    exact (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le).trans hrefined

/-! ### 3. Sharpness Counterexamples and Joint Non-Vacuity Witness -/

/-- Sharpness counterexample showing the `2 ≤ G.diam` guard is essential for the diameter
corollary: the complete graph $K_3$ on `Fin 3` is connected with $\mathrm{diam}(K_3) = 1$ and
$a(K_3) = 3 < 4 = \frac{4}{(1 - 2 + 4/3) \cdot 3}$. -/
theorem top_fin_three_diam_one_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).diam = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity <
        4 / ((((⊤ : SimpleGraph (Fin 3)).diam : ℝ) - 2 + 4 / (Fintype.card (Fin 3) : ℝ)) *
          (Fintype.card (Fin 3) : ℝ)) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hdiam : (⊤ : SimpleGraph (Fin 3)).diam = 1 := diam_top
  have ha : (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
    simpa using (algebraicConnectivity_top (V := Fin 3))
  refine ⟨hconn, hdiam, ha, ?_⟩
  rw [hdiam, ha, Fintype.card_fin]
  norm_num

/-- Sharpness counterexample showing `3 ≤ l` is essential for the uniform prefix-cut bound: on
`pathGraph 4` with $x = (3/2, 1/2, -1/2, -3/2)$, $x$ is antitone, sums to $0$, and has unit
$P_4$-cut sums at every $1 \le q < 4$, yet the $P_4^{(2)}$-cut sum at $k = 2$ equals $5 > 4$. -/
theorem pathGraph_four_cutSum_two_gt_gamma :
    let x : Fin 4 → ℝ := ![3 / 2, 1 / 2, -1 / 2, -3 / 2]
    Antitone x ∧
      (∑ i : Fin 4, x i) = 0 ∧
      (∀ q : ℕ, 1 ≤ q → q < 4 → prefixCutSum (pathGraph 4) x q = 1) ∧
      (((2 : ℝ) - 2 + 4 / (4 : ℝ)) * (4 : ℝ) ^ 2 / 4) <
        prefixCutSum ((pathGraph 4).graphPower 2) x 2 := by
  classical
  dsimp only
  let x : Fin 4 → ℝ := ![3 / 2, 1 / 2, -1 / 2, -3 / 2]
  have hx_anti : Antitone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num
  have hx_sum : ∑ i : Fin 4, x i = 0 := by
    simp [Fin.sum_univ_four, x]
    norm_num
  have hcut_one : ∀ q : ℕ, 1 ≤ q → q < 4 → prefixCutSum (pathGraph 4) x q = 1 := by
    intro q hq1 hq4
    rw [prefixCutSum_def]
    interval_cases q
    · have hpairs : prefixCutPairs (pathGraph 4) 1 = {(0, 1)} := by
        ext p
        rcases p with ⟨a, b⟩
        simp only [mem_prefixCutPairs, pathGraph_adj, Finset.mem_singleton, Prod.ext_iff]
        fin_cases a <;> fin_cases b <;> decide
      rw [hpairs, Finset.sum_singleton]
      simp [x]
      norm_num
    · have hpairs : prefixCutPairs (pathGraph 4) 2 = {(1, 2)} := by
        ext p
        rcases p with ⟨a, b⟩
        simp only [mem_prefixCutPairs, pathGraph_adj, Finset.mem_singleton, Prod.ext_iff]
        fin_cases a <;> fin_cases b <;> decide
      rw [hpairs, Finset.sum_singleton]
      simp [x]
      norm_num
    · have hpairs : prefixCutPairs (pathGraph 4) 3 = {(2, 3)} := by
        ext p
        rcases p with ⟨a, b⟩
        simp only [mem_prefixCutPairs, pathGraph_adj, Finset.mem_singleton, Prod.ext_iff]
        fin_cases a <;> fin_cases b <;> decide
      rw [hpairs, Finset.sum_singleton]
      simp [x]
      norm_num
  have hpow_cut : prefixCutSum ((pathGraph 4).graphPower 2) x 2 = 5 := by
    rw [prefixCutSum_def]
    have hpairs : prefixCutPairs ((pathGraph 4).graphPower 2) 2 = {(0, 2), (1, 2), (1, 3)} := by
      ext p
      rcases p with ⟨a, b⟩
      simp only [mem_prefixCutPairs, graphPower_adj, edist_pathGraph, Finset.mem_insert,
        Finset.mem_singleton, Prod.ext_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [hpairs]
    have h02 : ((0 : Fin 4), (2 : Fin 4)) ∉ ({(1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) := by
      decide
    have h12 : ((1 : Fin 4), (2 : Fin 4)) ∉ ({(1, 3)} : Finset (Fin 4 × Fin 4)) := by decide
    rw [Finset.sum_insert h02, Finset.sum_insert h12, Finset.sum_singleton]
    simp [x]
    norm_num
  refine ⟨hx_anti, hx_sum, hcut_one, ?_⟩
  rw [hpow_cut]
  norm_num

/-- Concrete joint non-vacuity witness on the $4$-vertex path graph $P_4$: `pathGraph 4` is
connected with $s_3(P_4) = 4$, $\mathrm{diam}(P_4) = 3 \ge 2$, the vertex-count bound at
$\ell = 3$ and the diameter corollary both evaluate to $1 / 2$ (strictly improving Mohar's bound
$1 / 3$), and $1 / 2 \le a(P_4)$. -/
theorem pathGraph_four_vertexCountBound_witness :
    (pathGraph 4).Connected ∧
      eccentLeCount (pathGraph 4) 3 = 4 ∧
      (pathGraph 4).diam = 3 ∧
      2 ≤ (pathGraph 4).diam ∧
      (4 * (eccentLeCount (pathGraph 4) 3 : ℝ)) /
          (((3 : ℝ) - 2 + 4 / (Fintype.card (Fin 4) : ℝ)) *
            (Fintype.card (Fin 4) : ℝ) ^ 2) = 1 / 2 ∧
      4 / ((((pathGraph 4).diam : ℝ) - 2 + 4 / (Fintype.card (Fin 4) : ℝ)) *
          (Fintype.card (Fin 4) : ℝ)) = 1 / 2 ∧
      4 / (((pathGraph 4).diam : ℝ) * (Fintype.card (Fin 4) : ℝ)) = 1 / 3 ∧
      (1 : ℝ) / 3 < 1 / 2 ∧
      (1 : ℝ) / 2 ≤ (pathGraph 4).algebraicConnectivity := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 4).diam = 3 := by
    have hediam : (pathGraph 4).ediam = 3 := by
      refine le_antisymm ?_ ?_
      · rw [ediam_le_iff]
        intro u v
        rw [edist_pathGraph]
        fin_cases u <;> fin_cases v <;> norm_num
      · have h03 : ((3 : ℕ) : ℕ∞) ≤ (pathGraph 4).edist 0 3 := by
          rw [edist_pathGraph]
          norm_num
        exact h03.trans edist_le_ediam
    have hnat := (pathGraph 4).natCast_diam_eq_ediam_iff.mpr
      ((pathGraph 4).connected_iff_ediam_ne_top.mp hconn)
    rw [hediam] at hnat
    exact Nat.cast_injective hnat
  have hecc : eccentLeCount (pathGraph 4) 3 = 4 := by
    simpa [hdiam, Fintype.card_fin] using eccentLeCount_diam hconn
  have hd2 : 2 ≤ (pathGraph 4).diam := by omega
  have hg1_eq :
      (4 * (eccentLeCount (pathGraph 4) 3 : ℝ)) /
          (((3 : ℝ) - 2 + 4 / (Fintype.card (Fin 4) : ℝ)) *
            (Fintype.card (Fin 4) : ℝ) ^ 2) = 1 / 2 := by
    rw [hecc, Fintype.card_fin]
    norm_num
  have hdiam_eq :
      4 / ((((pathGraph 4).diam : ℝ) - 2 + 4 / (Fintype.card (Fin 4) : ℝ)) *
          (Fintype.card (Fin 4) : ℝ)) = 1 / 2 := by
    rw [hdiam, Fintype.card_fin]
    norm_num
  have hmohar_eq :
      4 / (((pathGraph 4).diam : ℝ) * (Fintype.card (Fin 4) : ℝ)) = 1 / 3 := by
    rw [hdiam, Fintype.card_fin]
    norm_num
  have hbound : (1 : ℝ) / 2 ≤ (pathGraph 4).algebraicConnectivity := by
    have h := four_div_le_algebraicConnectivity_of_two_le_diam hconn hd2
    rwa [hdiam_eq] at h
  exact ⟨hconn, hecc, hdiam, hd2, hg1_eq, hdiam_eq, hmohar_eq, by norm_num, hbound⟩

/-- Boundary joint non-vacuity witness on the $3$-vertex path graph $P_3$: `pathGraph 3` is
connected with $\mathrm{diam}(P_3) = 2$, the diameter corollary evaluates to $1$, and
$1 \le a(P_3)$. -/
theorem pathGraph_three_diam_two_witness :
    (pathGraph 3).Connected ∧
      (pathGraph 3).diam = 2 ∧
      4 / ((((pathGraph 3).diam : ℝ) - 2 + 4 / (Fintype.card (Fin 3) : ℝ)) *
          (Fintype.card (Fin 3) : ℝ)) = 1 ∧
      1 ≤ (pathGraph 3).algebraicConnectivity := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 3).diam = 2 := by
    have hediam : (pathGraph 3).ediam = 2 := by
      refine le_antisymm ?_ ?_
      · rw [ediam_le_iff]
        intro u v
        rw [edist_pathGraph]
        fin_cases u <;> fin_cases v <;> norm_num
      · have h02 : ((2 : ℕ) : ℕ∞) ≤ (pathGraph 3).edist 0 2 := by
          rw [edist_pathGraph]
          norm_num
        exact h02.trans edist_le_ediam
    have hnat := (pathGraph 3).natCast_diam_eq_ediam_iff.mpr
      ((pathGraph 3).connected_iff_ediam_ne_top.mp hconn)
    rw [hediam] at hnat
    exact Nat.cast_injective hnat
  have hdiam_eq :
      4 / ((((pathGraph 3).diam : ℝ) - 2 + 4 / (Fintype.card (Fin 3) : ℝ)) *
          (Fintype.card (Fin 3) : ℝ)) = 1 := by
    rw [hdiam, Fintype.card_fin]
    norm_num
  have hbound : 1 ≤ (pathGraph 3).algebraicConnectivity := by
    have h := four_div_le_algebraicConnectivity_of_two_le_diam hconn (by omega)
    rwa [hdiam_eq] at h
  exact ⟨hconn, hdiam, hdiam_eq, hbound⟩

/-- Interior joint non-vacuity witness on the $5$-vertex path graph $P_5$ at $\ell = 3$:
$0 < s_3(P_5) = 3 < 5$, the vertex-count bound evaluates to $4 / 15$, and
$4 / 15 \le a(P_5)$. -/
theorem pathGraph_five_vertexCountBound_witness :
    (pathGraph 5).Connected ∧
      eccentLeCount (pathGraph 5) 3 = 3 ∧
      (4 * (eccentLeCount (pathGraph 5) 3 : ℝ)) /
          (((3 : ℝ) - 2 + 4 / (Fintype.card (Fin 5) : ℝ)) *
            (Fintype.card (Fin 5) : ℝ) ^ 2) = 4 / 15 ∧
      (4 : ℝ) / 15 ≤ (pathGraph 5).algebraicConnectivity := by
  classical
  have hconn : (pathGraph 5).Connected := connected_pathGraph.mpr (by decide)
  have hecc : eccentLeCount (pathGraph 5) 3 = 3 := by
    rw [eccentLeCount_def]
    have hfilt : (Finset.univ.filter fun u : Fin 5 ↦ (pathGraph 5).eccent u ≤ (3 : ℕ)) =
        {(1 : Fin 5), 2, 3} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eccent_le_iff, edist_pathGraph,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases u
      · refine ⟨fun h ↦ False.elim ?_, by decide⟩
        have h04 := h 4
        norm_num at h04
      · refine ⟨fun _ ↦ by decide, fun _ v ↦ ?_⟩
        fin_cases v <;> norm_num
      · refine ⟨fun _ ↦ by decide, fun _ v ↦ ?_⟩
        fin_cases v <;> norm_num
      · refine ⟨fun _ ↦ by decide, fun _ v ↦ ?_⟩
        fin_cases v <;> norm_num
      · refine ⟨fun h ↦ False.elim ?_, by decide⟩
        have h40 := h 0
        norm_num at h40
    rw [hfilt]
    decide
  have hratio :
      (4 * (eccentLeCount (pathGraph 5) 3 : ℝ)) /
          (((3 : ℝ) - 2 + 4 / (Fintype.card (Fin 5) : ℝ)) *
            (Fintype.card (Fin 5) : ℝ) ^ 2) = 4 / 15 := by
    rw [hecc, Fintype.card_fin]
    norm_num
  have hbound : (4 : ℝ) / 15 ≤ (pathGraph 5).algebraicConnectivity := by
    have h := mul_eccentLeCount_div_le_algebraicConnectivity (pathGraph 5) (l := 3) le_rfl
    rw [hecc, Fintype.card_fin] at h
    norm_num at h
    exact h
  exact ⟨hconn, hecc, hratio, hbound⟩

end Papers.arxiv_2407_02535
