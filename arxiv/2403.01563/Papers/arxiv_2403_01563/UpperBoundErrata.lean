module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import Papers.arxiv_2403_01563.Concentration

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Errata Counterexample and $\alpha = 1 / 2$ Clique-Sampling Bound for `arXiv:2403.01563v1`

This module formalizes the boundary analysis at $\varepsilon \ge 1 / 2$ for *The $k$-representation
number of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- Cauchy–Schwarz lower bound `kCoverNumber_completeBipartiteGraph_ge` showing
  $\Phi_k(K_{m, m}) \ge m^2 / k$ for all $m \ge 1$ and $k \ge 1$.
- Counterexample `lemma3_8_false_of_half_le_eps` demonstrating that Lemma 3.8
  (`\label{thm: upperbound}`) fails for every $\varepsilon \ge 1 / 2$ without the standing
  hypothesis $\varepsilon < 1 / 2$.
- Clique-sampling $1$-cover bound at $\alpha = 1 / 2$ (`clique_cover_bound_of_isAlphaTGood_half`)
  and the resulting upper bound `upper_bound_of_half_le_eps` for all $\varepsilon \ge 1 / 2$.

## Main declarations

- `Papers.«arxiv-2403.01563».kCoverNumber_completeBipartiteGraph_ge`
- `Papers.«arxiv-2403.01563».lemma3_8_false_of_half_le_eps`
- `Papers.«arxiv-2403.01563».clique_cover_bound_of_isAlphaTGood_half`
- `Papers.«arxiv-2403.01563».upper_bound_of_half_le_eps`

## Source correspondence

- `Section3.tex`: `\label{thm: upperbound}` and
  `\label{thm:main}` (upper bound for $\varepsilon \ge 1 / 2$ via $k = 1$ clique covering).
- `Section2.tex`: inequality
  $\Phi_k(G) \le \Phi_1(G) + (k - 1)$ (`kCoverNumber_le_kCoverNumber_one_add`).

## Formalization notes

- Lemma 3.8 (`\label{thm: upperbound}`) in `Section3.tex` omits the hypothesis $\varepsilon < 1/2$:
  when $\varepsilon \ge 1 / 2$, $\alpha = k^{-1/2 + \varepsilon} \ge 1$ makes $T > \binom{t}{2}$,
  so `IsAlphaTGood G α t` holds vacuously for every graph including $K_{m, m}$, violating the
  claimed bound (`lemma3_8_false_of_half_le_eps`).
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators unitInterval

/-! ### 1. Asymptotic and Combinatorial Helpers -/

private lemma tendsto_log_log_atTop_errata :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_log_rpow_le_mul_rpow_errata (p c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ p ≤ c * (n : ℝ) ^ r := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ p) =o[atTop] (fun x : ℝ ↦ x ^ r) :=
    isLittleO_log_rpow_rpow_atTop p hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.bound hc),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with n hbn hlog _
  have hlog' : 1 ≤ Real.log n := hlog
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at hbn

private lemma eventually_log_log_rpow_le_mul_log_rpow_errata (p c r : ℝ) (hc : 0 < c)
    (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (Real.log (Real.log n)) ^ p ≤ c * (Real.log n) ^ r := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ p) =o[atTop] (fun x : ℝ ↦ x ^ r) :=
    isLittleO_log_rpow_rpow_atTop p hr
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht_log.eventually (ho.bound hc),
    tendsto_log_log_atTop_errata.eventually_ge_atTop 1,
    ht_log.eventually_ge_atTop 1] with n hbn hll hlog
  have hll' : 1 ≤ Real.log (Real.log n) := hll
  have hlog' : 1 ≤ Real.log n := hlog
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) r)] at hbn

private lemma mul_choose_eq_real_errata (a b : ℕ) (hb : 1 ≤ b) :
    (b : ℝ) * (a.choose b : ℝ) = (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) := by
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b' => simp
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      have h := Nat.add_one_mul_choose_eq a' b'
      have hcast : ((b' + 1 : ℕ) : ℝ) * ((a' + 1).choose (b' + 1) : ℝ) =
          ((a' + 1 : ℕ) : ℝ) * (a'.choose b' : ℝ) := by
        exact_mod_cast (by simpa [Nat.mul_comm] using h.symm)
      simpa using hcast

private lemma expectedQuasicliques_eq_mul_edge_errata {n t T : ℕ} (ht : 2 ≤ t) (htn : t ≤ n)
    (hT : 1 ≤ T) :
    expectedQuasicliques n t T =
      expectedQuasicliquesEdge n t T *
        (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) *
        ((t.choose 2 : ℝ) / (2 * (T : ℝ))) := by
  have hn2 : 2 ≤ n := le_trans ht htn
  have hnt : ¬ (n < 0 ∨ t < 0 ∨ T < 0) := by omega
  have hnt2 : ¬ (n < 2 ∨ t < 2 ∨ T < 1) := by omega
  change expectedQuasicliquesContaining n t T 0 0 =
    expectedQuasicliquesContaining n t T 2 1 *
      (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) *
      ((t.choose 2 : ℝ) / (2 * (T : ℝ)))
  rw [expectedQuasicliquesContaining_def, expectedQuasicliquesContaining_def,
    ite_eq_right_iff.mpr (fun h ↦ (hnt h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnt2 h).elim)]
  have h02 : Nat.choose 0 2 = 0 := by norm_num
  have h22 : Nat.choose 2 2 = 1 := by norm_num
  simp only [Nat.sub_zero, h02, h22, Nat.cast_zero, Nat.cast_one, zero_sub]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ n by omega)
  have ht_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ t by omega)
  have hch_n1 : (t : ℝ) * (n.choose t : ℝ) = (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) :=
    mul_choose_eq_real_errata n t (by omega)
  have hch_n2 : ((t : ℝ) - 1) * ((n - 1).choose (t - 1) : ℝ) =
      ((n : ℝ) - 1) * ((n - 2).choose (t - 2) : ℝ) := by
    rw [← ht_cast, ← hn_cast]
    simpa [Nat.sub_sub] using mul_choose_eq_real_errata (n - 1) (t - 1) (by omega)
  have hch_n : ((t : ℝ) * ((t : ℝ) - 1)) * (n.choose t : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1)) * ((n - 2).choose (t - 2) : ℝ) := by
    calc ((t : ℝ) * ((t : ℝ) - 1)) * (n.choose t : ℝ)
        = ((t : ℝ) - 1) * ((t : ℝ) * (n.choose t : ℝ)) := by ring
      _ = ((t : ℝ) - 1) * ((n : ℝ) * ((n - 1).choose (t - 1) : ℝ)) := by rw [hch_n1]
      _ = (n : ℝ) * (((t : ℝ) - 1) * ((n - 1).choose (t - 1) : ℝ)) := by ring
      _ = (n : ℝ) * (((n : ℝ) - 1) * ((n - 2).choose (t - 2) : ℝ)) := by rw [hch_n2]
      _ = ((n : ℝ) * ((n : ℝ) - 1)) * ((n - 2).choose (t - 2) : ℝ) := by ring
  have hch_T : (T : ℝ) * ((t.choose 2).choose T : ℝ) =
      (t.choose 2 : ℝ) * ((t.choose 2 - 1).choose (T - 1) : ℝ) :=
    mul_choose_eq_real_errata (t.choose 2) T hT
  have hpow : (2 : ℝ) ^ (-(t.choose 2 : ℝ)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) - (t.choose 2 : ℝ)) := by
    rw [show (1 : ℝ) - (t.choose 2 : ℝ) = 1 + -(t.choose 2 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hch_n_div : (n.choose t : ℝ) =
      ((n - 2).choose (t - 2) : ℝ) *
        (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) := by
    field_simp [mul_ne_zero ht_pos.ne' ht1_pos.ne']
    linarith [hch_n]
  have hch_T_div : ((t.choose 2).choose T : ℝ) =
      ((t.choose 2 - 1).choose (T - 1) : ℝ) * ((t.choose 2 : ℝ) / (T : ℝ)) := by
    field_simp [hT_pos.ne']
    linarith [hch_T]
  rw [hpow, hch_n_div, hch_T_div]
  ring

private lemma choose_two_le_sq_div_two_errata (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast h.le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  linarith only [hr, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]

private lemma kCoverNumber_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (k : ℕ) :
    kCoverNumber (G.comap e) k = kCoverNumber G k := by
  classical
  have hcov : ∀ 𝒞 : Multiset (Finset V),
      IsKCover (G.comap e) k 𝒞 ↔ IsKCover G k (𝒞.map (Finset.map e.toEmbedding)) := by
    intro 𝒞
    have hcnt : ∀ u v : V,
        pairCoverCount (𝒞.map (Finset.map e.toEmbedding)) (e u) (e v) =
          pairCoverCount 𝒞 u v := by
      intro u v
      rw [pairCoverCount_eq_card_filter, pairCoverCount_eq_card_filter, Multiset.filter_map,
        Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun C _ ↦ ?_
      simp
    simp only [isKCover_iff, SimpleGraph.comap_adj]
    constructor
    · intro h u' v' huv'
      have heuv : e.symm u' ≠ e.symm v' := fun heq ↦ huv' (e.symm.injective heq)
      have h1 := h heuv
      have hcnt' : pairCoverCount (𝒞.map (Finset.map e.toEmbedding)) u' v' =
          pairCoverCount 𝒞 (e.symm u') (e.symm v') := by
        simpa using hcnt (e.symm u') (e.symm v')
      rw [hcnt']
      simpa using h1
    · intro h u v huv
      have heuv : e u ≠ e v := e.injective.ne huv
      have h1 := h heuv
      rw [hcnt u v] at h1
      exact h1
  have hcov_back : ∀ 𝒟 : Multiset (Finset W),
      IsKCover G k 𝒟 → IsKCover (G.comap e) k (𝒟.map (Finset.map e.symm.toEmbedding)) := by
    intro 𝒟 h𝒟
    have h1 := (hcov (𝒟.map (Finset.map e.symm.toEmbedding))).mpr
    refine h1 ?_
    have hid : (𝒟.map (Finset.map e.symm.toEmbedding)).map (Finset.map e.toEmbedding) = 𝒟 := by
      rw [Multiset.map_map]
      convert Multiset.map_id' 𝒟 using 2
      ext w
      simp
    rwa [hid]
  rw [kCoverNumber_def, kCoverNumber_def]
  congr 1
  ext m
  constructor
  · rintro ⟨𝒞, rfl, h𝒞⟩
    exact ⟨𝒞.map (Finset.map e.toEmbedding), by simp, (hcov 𝒞).mp h𝒞⟩
  · rintro ⟨𝒟, rfl, h𝒟⟩
    exact ⟨𝒟.map (Finset.map e.symm.toEmbedding), by simp, hcov_back 𝒟 h𝒟⟩

/-! ### 2. Cauchy–Schwarz Lower Bound on $\Phi_k(K_{m, m})$ and Errata Witness -/

/-- Cauchy–Schwarz lower bound on the $k$-covering number of the balanced complete bipartite graph
$K_{m, m}$: for every $m \ge 1$ and $k \ge 1$, $\Phi_k(K_{m, m}) \ge m^2 / k$. -/
theorem kCoverNumber_completeBipartiteGraph_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m : ℝ) ^ 2 / (k : ℝ) ≤
      (kCoverNumber (completeBipartiteGraph (Fin m) (Fin m)) k : ℝ) := by
  classical
  let G : SimpleGraph (Fin m ⊕ Fin m) := completeBipartiteGraph (Fin m) (Fin m)
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_card_eq_kCoverNumber G hk
  rw [← hcard]
  induction 𝒞 using Quotient.inductionOn with
  | _ L =>
    let r : ℕ := L.length
    let C : Fin r → Finset (Fin m ⊕ Fin m) := fun i ↦ L[i.1]'i.2
    have h𝒞eq : (Quotient.mk'' L : Multiset (Finset (Fin m ⊕ Fin m))) =
        (Finset.univ : Finset (Fin r)).val.map C := by
      have hL : L = List.ofFn C :=
        List.ext_getElem (by simp [r]) (fun i hi _ ↦ by simp [C])
      change Multiset.ofList L = (Finset.univ : Finset (Fin r)).val.map C
      rw [hL, Fin.univ_val_map]
    change (m : ℝ) ^ 2 / (k : ℝ) ≤ (Multiset.card (Quotient.mk'' L) : ℝ)
    have hcard_eq : Multiset.card (Quotient.mk'' L) = r := by simp [r]
    rw [hcard_eq]
    have hcov_r : IsKCover G k ((Finset.univ : Finset (Fin r)).val.map C) := h𝒞eq ▸ h𝒞
    have hcnt_eq : ∀ x y : Fin m ⊕ Fin m,
        pairCoverCount ((Finset.univ : Finset (Fin r)).val.map C) x y =
          ((Finset.univ : Finset (Fin r)).filter fun i ↦ x ∈ C i ∧ y ∈ C i).card := by
      intro x y
      rw [pairCoverCount_eq_card_filter, Multiset.filter_map, Multiset.card_map]
      rfl
    let A : Fin r → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin m ↦ Sum.inl u ∈ C i).card
    let B : Fin r → ℕ := fun i ↦ (Finset.univ.filter fun v : Fin m ↦ Sum.inr v ∈ C i).card
    have hprod_lb : k * m ^ 2 ≤ ∑ i : Fin r, A i * B i := by
      have hpair : ∀ u v : Fin m,
          k ≤ ((Finset.univ : Finset (Fin r)).filter fun i ↦
            Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i).card := by
        intro u v
        rw [← hcnt_eq]
        refine ((isKCover_iff.mp hcov_r) (by simp)).1 ?_
        rw [completeBipartiteGraph_adj]
        simp
      have hsum_le : k * m ^ 2 ≤
          ∑ u : Fin m, ∑ v : Fin m,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦
              Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i).card := by
        calc k * m ^ 2 = ∑ _u : Fin m, ∑ _v : Fin m, k := by
              simp [Finset.sum_const, sq, mul_comm, mul_left_comm]
          _ ≤ ∑ u : Fin m, ∑ v : Fin m, _ :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
      have hsum_eq :
          ∑ u : Fin m, ∑ v : Fin m,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦
              Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i).card =
          ∑ i : Fin r, A i * B i := by
        simp_rw [Finset.card_filter]
        have hswap :
            (∑ u : Fin m, ∑ v : Fin m, ∑ i : Fin r,
              if Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i then 1 else 0) =
            ∑ i : Fin r, ∑ u : Fin m, ∑ v : Fin m,
              if Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i then 1 else 0 := by
          trans ∑ u : Fin m, ∑ i : Fin r, ∑ v : Fin m,
              if Sum.inl u ∈ C i ∧ Sum.inr v ∈ C i then 1 else 0
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [A, B]
        simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hu : Sum.inl u ∈ C i <;> by_cases hv : Sum.inr v ∈ C i <;> simp [hu, hv]
      exact hsum_le.trans_eq hsum_eq
    have hchoose_left : ∑ i : Fin r, (A i).choose 2 ≤ (k - 1) * m.choose 2 := by
      have hpair : ∀ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          ((Finset.univ : Finset (Fin r)).filter fun i ↦
            ∀ u ∈ p, Sum.inl u ∈ C i).card ≤ k - 1 := by
        intro p hp
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
        have hlt : pairCoverCount ((Finset.univ : Finset (Fin r)).val.map C)
            (Sum.inl u) (Sum.inl v) < k := by
          refine ((isKCover_iff.mp hcov_r) (by simp [huv])).2 ?_
          rw [completeBipartiteGraph_adj]
          simp
        rw [hcnt_eq] at hlt
        rw [show ((Finset.univ : Finset (Fin r)).filter fun i ↦
              ∀ w ∈ ({u, v} : Finset (Fin m)), Sum.inl w ∈ C i) =
            (Finset.univ : Finset (Fin r)).filter fun i ↦
              Sum.inl u ∈ C i ∧ Sum.inl v ∈ C i by ext i; simp]
        omega
      have hsum_le :
          ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦ ∀ u ∈ p, Sum.inl u ∈ C i).card ≤
          (k - 1) * m.choose 2 := by
        calc ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, _
            ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (k - 1) :=
              Finset.sum_le_sum hpair
          _ = (k - 1) * m.choose 2 := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_comm]
      have hsum_eq :
          ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦ ∀ u ∈ p, Sum.inl u ∈ C i).card =
          ∑ i : Fin r, (A i).choose 2 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [A]
        rw [← Finset.card_filter,
          show ((Finset.univ : Finset (Fin m)).powersetCard 2).filter
              (fun p ↦ ∀ u ∈ p, Sum.inl u ∈ C i) =
              ((Finset.univ : Finset (Fin m)).filter fun u ↦ Sum.inl u ∈ C i).powersetCard 2 by
            ext p; simp [Finset.mem_powersetCard, Finset.subset_iff, and_comm],
          Finset.card_powersetCard]
      exact hsum_eq.symm.trans_le hsum_le
    have hchoose_right : ∑ i : Fin r, (B i).choose 2 ≤ (k - 1) * m.choose 2 := by
      have hpair : ∀ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
          ((Finset.univ : Finset (Fin r)).filter fun i ↦
            ∀ v ∈ p, Sum.inr v ∈ C i).card ≤ k - 1 := by
        intro p hp
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
        have hlt : pairCoverCount ((Finset.univ : Finset (Fin r)).val.map C)
            (Sum.inr u) (Sum.inr v) < k := by
          refine ((isKCover_iff.mp hcov_r) (by simp [huv])).2 ?_
          rw [completeBipartiteGraph_adj]
          simp
        rw [hcnt_eq] at hlt
        rw [show ((Finset.univ : Finset (Fin r)).filter fun i ↦
              ∀ w ∈ ({u, v} : Finset (Fin m)), Sum.inr w ∈ C i) =
            (Finset.univ : Finset (Fin r)).filter fun i ↦
              Sum.inr u ∈ C i ∧ Sum.inr v ∈ C i by ext i; simp]
        omega
      have hsum_le :
          ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦ ∀ v ∈ p, Sum.inr v ∈ C i).card ≤
          (k - 1) * m.choose 2 := by
        calc ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, _
            ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (k - 1) :=
              Finset.sum_le_sum hpair
          _ = (k - 1) * m.choose 2 := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_comm]
      have hsum_eq :
          ∑ p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            ((Finset.univ : Finset (Fin r)).filter fun i ↦ ∀ v ∈ p, Sum.inr v ∈ C i).card =
          ∑ i : Fin r, (B i).choose 2 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [B]
        rw [← Finset.card_filter,
          show ((Finset.univ : Finset (Fin m)).powersetCard 2).filter
              (fun p ↦ ∀ v ∈ p, Sum.inr v ∈ C i) =
              ((Finset.univ : Finset (Fin m)).filter fun v ↦ Sum.inr v ∈ C i).powersetCard 2 by
            ext p; simp [Finset.mem_powersetCard, Finset.subset_iff, and_comm],
          Finset.card_powersetCard]
      exact hsum_eq.symm.trans_le hsum_le
    let a : Fin r → ℝ := fun i ↦ (A i : ℝ)
    let b : Fin r → ℝ := fun i ↦ (B i : ℝ)
    let S : ℝ := ∑ i : Fin r, (a i + b i)
    have hchoose_sq : ∀ x : ℕ, 2 * (x.choose 2 : ℝ) + (x : ℝ) = (x : ℝ) ^ 2 := by
      intro x
      have hnat : 2 * x.choose 2 = x * (x - 1) := by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hcast : (2 : ℝ) * (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) := by
          have h1 : (2 : ℝ) * (x.choose 2 : ℝ) = ((x * (x - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [h1, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx), Nat.cast_one]
        linarith only [hcast]
    have hsum_sq_eq :
        ∑ i : Fin r, (a i ^ 2 + b i ^ 2) =
          2 * ∑ i : Fin r, ((A i).choose 2 : ℝ) +
          2 * ∑ i : Fin r, ((B i).choose 2 : ℝ) + S := by
      have hid : ∀ i : Fin r,
          a i ^ 2 + b i ^ 2 =
            2 * ((A i).choose 2 : ℝ) + 2 * ((B i).choose 2 : ℝ) + (a i + b i) := by
        intro i
        have ha := hchoose_sq (A i)
        have hb := hchoose_sq (B i)
        dsimp [a, b]
        linarith only [ha, hb]
      dsimp [S]
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hch_bd :
        2 * ∑ i : Fin r, ((A i).choose 2 : ℝ) + 2 * ∑ i : Fin r, ((B i).choose 2 : ℝ) ≤
          2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2 := by
      have hA : ∑ i : Fin r, ((A i).choose 2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (m.choose 2 : ℝ) := by
        exact_mod_cast hchoose_left
      have hB : ∑ i : Fin r, ((B i).choose 2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (m.choose 2 : ℝ) := by
        exact_mod_cast hchoose_right
      rw [Nat.cast_sub hk, Nat.cast_one] at hA hB
      have hch_m : 2 * (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have := hchoose_sq m
        linarith only [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [this]
      calc 2 * ∑ i : Fin r, ((A i).choose 2 : ℝ) + 2 * ∑ i : Fin r, ((B i).choose 2 : ℝ)
          ≤ 2 * (((k : ℝ) - 1) * (m.choose 2 : ℝ)) +
              2 * (((k : ℝ) - 1) * (m.choose 2 : ℝ)) := by linarith only [hA, hB]
        _ = 2 * ((k : ℝ) - 1) * (2 * (m.choose 2 : ℝ)) := by ring
        _ ≤ 2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hch_m (by linarith only [hk1_nn])
    have hsum_sq_le : ∑ i : Fin r, (a i ^ 2 + b i ^ 2) ≤ 2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2 + S := by
      linarith only [hsum_sq_eq, hch_bd]
    have hprod_lbR : 2 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ∑ i : Fin r, (a i ^ 2 + b i ^ 2) := by
      have h1 : (k : ℝ) * (m : ℝ) ^ 2 ≤ ∑ i : Fin r, a i * b i := by
        dsimp [a, b]; exact_mod_cast hprod_lb
      have h2 : ∑ i : Fin r, 2 * (a i * b i) ≤ ∑ i : Fin r, (a i ^ 2 + b i ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        nlinarith only [sq_nonneg (a i - b i)]
      rw [← Finset.mul_sum] at h2
      linarith only [h1, h2]
    have hS_lb : 2 * (m : ℝ) ^ 2 ≤ S := by linarith only [hprod_lbR, hsum_sq_le]
    have hS_pos : 0 < S := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith only [hS_lb, hm1]
    have hCS := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun i ↦ a i + b i)
    simp only [Finset.card_univ, Fintype.card_fin] at hCS
    have hsum_apb_sq : ∑ i : Fin r, (a i + b i) ^ 2 ≤ 2 * (k : ℝ) * S := by
      have h1 : ∑ i : Fin r, (a i + b i) ^ 2 ≤ 2 * ∑ i : Fin r, (a i ^ 2 + b i ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        nlinarith only [sq_nonneg (a i - b i)]
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [this]
      have h2 : 2 * ((k : ℝ) - 1) * (m : ℝ) ^ 2 ≤ ((k : ℝ) - 1) * S := by
        have hmul := mul_le_mul_of_nonneg_left hS_lb hk1_nn
        linarith only [hmul]
      linarith only [h1, hsum_sq_le, h2]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hS2_le : S ^ 2 ≤ (r : ℝ) * (2 * (k : ℝ) * S) :=
      hCS.trans (mul_le_mul_of_nonneg_left hsum_apb_sq (Nat.cast_nonneg r))
    have hS_le_rk : S ≤ (r : ℝ) * (2 * (k : ℝ)) := by
      have hdiff : 0 ≤ S * ((r : ℝ) * (2 * (k : ℝ)) - S) := by nlinarith only [hS2_le]
      have hnonneg : 0 ≤ (r : ℝ) * (2 * (k : ℝ)) - S := nonneg_of_mul_nonneg_right hdiff hS_pos
      linarith only [hnonneg]
    have hm_le_rk : (m : ℝ) ^ 2 ≤ (r : ℝ) * (k : ℝ) := by linarith only [hS_lb, hS_le_rk]
    exact (div_le_iff₀ hk_pos).mpr hm_le_rk

/-- Counterexample witnessing that Lemma 3.8 (`\label{thm: upperbound}`) fails for every
$\varepsilon \ge 1 / 2$ without the hypothesis $\varepsilon < 1 / 2$: taking $n = 2m$ large,
$k = \lceil (\log \log n)^{1/\varepsilon} \rceil$, and $G \cong K_{m, m}$ gives an
$(\alpha, t)$-good graph (vacuously, since $T > \binom{t}{2}$) whose $k$-covering number exceeds
any claimed upper bound $c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$. -/
theorem lemma3_8_false_of_half_le_eps :
    ∀ ε : ℝ, 1 / 2 ≤ ε → ∀ c₂ : ℝ, 0 < c₂ → ∀ n₁ : ℕ,
      ∃ (n : ℕ) (k : ℕ) (G : SimpleGraph (Fin n)),
        n₁ ≤ n ∧
        (Real.log (Real.log n)) ^ (1 / ε) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ Real.log n ∧
        IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
          ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log n⌋₊ ∧
        c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) <
          (kCoverNumber G k : ℝ) := by
  intro ε hε c₂ hc₂ n₁
  have hε_pos : 0 < ε := by linarith only [hε]
  have htend_2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h1 : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ n₁ ≤ 2 * m :=
    (Filter.eventually_ge_atTop (max 2 n₁)).mono fun m hm ↦
      ⟨le_trans (le_max_left _ _) hm, by have := le_trans (le_max_right 2 n₁) hm; omega⟩
  have h2 : ∀ᶠ m : ℕ in atTop, 2 ≤ Real.log (Real.log (2 * m : ℕ)) :=
    (tendsto_log_log_atTop_errata.comp htend_2m).eventually_ge_atTop 2
  have h3 : ∀ᶠ m : ℕ in atTop,
      (Real.log (Real.log (2 * m : ℕ))) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (2 * m : ℕ) :=
    (htend_2m.eventually (eventually_log_log_rpow_le_mul_log_rpow_errata 2 (1 / 2) 1
      (by norm_num) one_pos)).mono fun _ hm ↦ by simpa [Real.rpow_one] using hm
  have h4 : ∀ᶠ m : ℕ in atTop,
      (Real.log (Real.log (2 * m : ℕ))) ^ (2 : ℝ) ≤
        (constC / (4 * (2 : ℝ) ^ (2 * ε - 1))) * Real.log (2 * m : ℕ) :=
    (htend_2m.eventually (eventually_log_log_rpow_le_mul_log_rpow_errata 2
      (constC / (4 * (2 : ℝ) ^ (2 * ε - 1))) 1
      (div_pos constC_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)))
      one_pos)).mono fun _ hm ↦ by simpa [Real.rpow_one] using hm
  have h5 : ∀ᶠ m : ℕ in atTop,
      (Real.log (Real.log (2 * m : ℕ))) ^ (4 : ℝ) ≤
        (1 / (8 * c₂ * (2 : ℝ) ^ (4 * ε))) * (Real.log (2 * m : ℕ)) ^ (2 : ℝ) :=
    htend_2m.eventually (eventually_log_log_rpow_le_mul_log_rpow_errata 4
      (1 / (8 * c₂ * (2 : ℝ) ^ (4 * ε))) 2
      (div_pos one_pos (mul_pos (mul_pos (by norm_num) hc₂)
        (Real.rpow_pos_of_pos (by norm_num) _))) (by norm_num))
  obtain ⟨m, hm⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
  rcases hm with ⟨⟨hm2, hn1⟩, hll2, hsq_log, hsq_t, hpow4⟩
  have hm1 : 1 ≤ m := by omega
  set n : ℕ := 2 * m
  set L : ℝ := Real.log (Real.log n)
  set k : ℕ := ⌈L ^ (1 / ε)⌉₊
  set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
  set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
  let e : Fin m ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (two_mul m).symm).toEquiv
  let G : SimpleGraph (Fin n) := (completeBipartiteGraph (Fin m) (Fin m)).comap e.symm
  have hL1 : 1 ≤ L := by linarith only [hll2]
  have hL_pos : 0 < L := by linarith only [hll2]
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge2 : 2 ≤ Real.log n := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
      have h1e := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      have h2e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1e, h2e]
    have hlog_ge_exp2 : Real.exp 2 ≤ Real.log n := by
      have h := Real.exp_le_exp.mpr hll2
      rwa [Real.exp_log hlog_pos] at h
    exact hexp2.trans hlog_ge_exp2
  have hk_lo : L ^ (1 / ε) ≤ (k : ℝ) := Nat.le_ceil _
  have hL_pow_ge1 : 1 ≤ L ^ (1 / ε) := Real.one_le_rpow hL1 (div_pos one_pos hε_pos).le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_lo, hL_pow_ge1]
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith only [hk_lo, hL_pow_ge1] : (1 : ℝ) ≤ (k : ℝ))
  have hk_le_two_pow : (k : ℝ) ≤ 2 * L ^ (1 / ε) := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hL_pos.le (1 / ε))
    linarith only [hlt, hL_pow_ge1]
  have hk_hi : (k : ℝ) ≤ Real.log n := by
    have hexp_le : 1 / ε ≤ 2 := by
      rw [div_le_iff₀ hε_pos]
      linarith only [hε]
    have hL_le_sq : L ^ (1 / ε) ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hL_pos.le (1 / ε))
    linarith only [hlt, hL_le_sq, hsq_log, hlog_ge2]
  have ht3 : 3 ≤ t := by
    have hL_pow_le_sq : L ^ ((2 * ε - 1) / ε) ≤ L ^ (2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      rw [div_le_iff₀ hε_pos]
      linarith only [hε]
    have hk_pow_le : (k : ℝ) ^ (2 * ε - 1) ≤ (2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ) := by
      calc (k : ℝ) ^ (2 * ε - 1)
          ≤ (2 * L ^ (1 / ε)) ^ (2 * ε - 1) :=
            Real.rpow_le_rpow hk_pos.le hk_le_two_pow (by linarith only [hε])
        _ = (2 : ℝ) ^ (2 * ε - 1) * (L ^ (1 / ε)) ^ (2 * ε - 1) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)
        _ = (2 : ℝ) ^ (2 * ε - 1) * L ^ ((2 * ε - 1) / ε) := by
            rw [← Real.rpow_mul hL_pos.le]
            congr 2; field_simp [hε_pos.ne']
        _ ≤ (2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_pow_le_sq (Real.rpow_nonneg (by norm_num) _)
    have hα_inv_eq : α ^ (-2 : ℤ) = ((k : ℝ) ^ (2 * ε - 1))⁻¹ := by
      rw [← Real.rpow_intCast α (-2), show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl,
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le]
      congr 1; norm_num; ring
    have hpow2_pos : 0 < (2 : ℝ) ^ (2 * ε - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hden_pos : 0 < (2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ) :=
      mul_pos hpow2_pos (Real.rpow_pos_of_pos hL_pos 2)
    have hinv_ge : ((2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ))⁻¹ ≤ α ^ (-2 : ℤ) := by
      rw [hα_inv_eq]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hk_pow_le
    have h4_le : 4 ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
      have hmul : 4 * ((2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ)) ≤ constC * Real.log n := by
        have h1 := mul_le_mul_of_nonneg_left hsq_t
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpow2_pos.le)
        have h2 : 4 * (2 : ℝ) ^ (2 * ε - 1) * (constC / (4 * (2 : ℝ) ^ (2 * ε - 1)) * Real.log n) =
            constC * Real.log n := by
          field_simp [hpow2_pos.ne']
        linarith only [h1, h2]
      have hdiv : 4 ≤ constC * Real.log n * ((2 : ℝ) ^ (2 * ε - 1) * L ^ (2 : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
        linarith only [hmul]
      have hmul2 := mul_le_mul_of_nonneg_left hinv_ge (mul_nonneg constC_pos.le hlog_pos.le)
      linarith only [hdiv, hmul2]
    have hlt := Nat.sub_one_lt_floor (constC * α ^ (-2 : ℤ) * Real.log n)
    exact_mod_cast (by linarith only [h4_le, hlt] : (3 : ℝ) ≤ (t : ℝ))
  have hs3 : 3 ≤ t.choose 2 :=
    le_trans (by decide : 3 ≤ (3 : ℕ).choose 2) (Nat.choose_le_choose 2 ht3)
  have hT_gt : t.choose 2 < quasicliqueEdges α t := by
    have hα_ge1 : 1 ≤ α :=
      Real.one_le_rpow (by linarith only [hk_lo, hL_pow_ge1]) (by linarith only [hε])
    have hs_pos : (0 : ℝ) < (t.choose 2 : ℝ) := by exact_mod_cast (by omega : 0 < t.choose 2)
    have hreal : (t.choose 2 : ℝ) + 3 / 2 ≤ (1 / 2 + α) * (t.choose 2 : ℝ) := by
      have hs3r : (3 : ℝ) ≤ (t.choose 2 : ℝ) := by exact_mod_cast hs3
      nlinarith only [hα_ge1, hs3r]
    have hlt := Nat.sub_one_lt_floor ((1 / 2 + α) * (t.choose 2 : ℝ))
    rw [← quasicliqueEdges_def] at hlt
    exact_mod_cast (by linarith only [hreal, hlt] : (t.choose 2 : ℝ) < (quasicliqueEdges α t : ℝ))
  have hQ_empty : quasicliques G α t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Q hQ
    rcases mem_quasicliques_iff.mp hQ with ⟨hQt, hQe, _⟩
    have hle := inducedEdges_le_choose_two G Q
    rw [hQt, hQe] at hle
    omega
  have hQU_empty : ∀ U : Finset (Fin n), quasicliquesContaining G α t U = ∅ := by
    intro U
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Q hQ
    have hmem := (mem_quasicliquesContaining_iff.mp hQ).1
    rw [hQ_empty] at hmem
    exact Finset.notMem_empty Q hmem
  have hgood : IsAlphaTGood G α t := by
    rw [isAlphaTGood_iff]
    have hT1 : t.choose 2 - 1 < quasicliqueEdges α t - 1 := by omega
    have hT0 : t.choose 2 - 1 < quasicliqueEdges α t := by omega
    have hN0 : expectedQuasicliques (Fintype.card (Fin n)) t (quasicliqueEdges α t) = 0 := by
      change expectedQuasicliquesContaining (Fintype.card (Fin n)) t (quasicliqueEdges α t) 0 0 = 0
      rw [expectedQuasicliquesContaining_def]
      split_ifs
      · rfl
      · simp [Nat.choose_eq_zero_of_lt hT_gt]
    have hN1 : expectedQuasicliquesEdge (Fintype.card (Fin n)) t (quasicliqueEdges α t) = 0 := by
      change expectedQuasicliquesContaining (Fintype.card (Fin n)) t (quasicliqueEdges α t) 2 1 = 0
      rw [expectedQuasicliquesContaining_def]
      split_ifs
      · rfl
      · simp [Nat.choose_eq_zero_of_lt hT1]
    have hN2 :
        expectedQuasicliquesNonEdge (Fintype.card (Fin n)) t (quasicliqueEdges α t) = 0 := by
      change expectedQuasicliquesContaining (Fintype.card (Fin n)) t (quasicliqueEdges α t) 2 0 = 0
      rw [expectedQuasicliquesContaining_def]
      split_ifs
      · rfl
      · simp [Nat.choose_eq_zero_of_lt hT0]
    refine ⟨?_, ?_, ?_⟩
    · intro U _ _
      rw [hQU_empty, hN1, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
      norm_num
    · intro U _ _
      rw [hQU_empty, hN2, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
      norm_num
    · rw [hQ_empty, hN0, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
      norm_num
  have hcov_lb : (m : ℝ) ^ 2 / (k : ℝ) ≤ (kCoverNumber G k : ℝ) := by
    have heq : kCoverNumber G k = kCoverNumber (completeBipartiteGraph (Fin m) (Fin m)) k := by
      have hcomap : completeBipartiteGraph (Fin m) (Fin m) = G.comap e := by
        ext x y
        simp [G]
      rw [hcomap]
      exact (kCoverNumber_comap e G k).symm
    rw [heq]
    exact kCoverNumber_completeBipartiteGraph_ge hm1 hk1
  have hstrict :
      c₂ * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) < (m : ℝ) ^ 2 / (k : ℝ) := by
    have hk4e_le : (k : ℝ) ^ (4 * ε) ≤ (2 : ℝ) ^ (4 * ε) * L ^ (4 : ℝ) := by
      calc (k : ℝ) ^ (4 * ε)
          ≤ (2 * L ^ (1 / ε)) ^ (4 * ε) :=
            Real.rpow_le_rpow hk_pos.le hk_le_two_pow (by linarith only [hε])
        _ = (2 : ℝ) ^ (4 * ε) * (L ^ (1 / ε)) ^ (4 * ε) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)
        _ = (2 : ℝ) ^ (4 * ε) * L ^ (4 : ℝ) := by
            rw [← Real.rpow_mul hL_pos.le]
            congr 2; field_simp [hε_pos.ne']
    have h4c2_lt : 4 * c₂ * (k : ℝ) ^ (4 * ε) < (Real.log n) ^ 2 := by
      have h2pow_pos : 0 < (2 : ℝ) ^ (4 * ε) := Real.rpow_pos_of_pos (by norm_num) _
      have h1 : 4 * c₂ * ((2 : ℝ) ^ (4 * ε) * L ^ (4 : ℝ)) ≤ (1 / 2 : ℝ) * (Real.log n) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hpow4
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc₂.le) h2pow_pos.le)
        have hid : 4 * c₂ * (2 : ℝ) ^ (4 * ε) *
            (1 / (8 * c₂ * (2 : ℝ) ^ (4 * ε)) * (Real.log n) ^ (2 : ℝ)) =
            (1 / 2 : ℝ) * (Real.log n) ^ 2 := by
          rw [Real.rpow_two]; field_simp [hc₂.ne', h2pow_pos.ne']; norm_num
        linarith only [hmul, hid]
      have h2 : 4 * c₂ * (k : ℝ) ^ (4 * ε) ≤ 4 * c₂ * ((2 : ℝ) ^ (4 * ε) * L ^ (4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hk4e_le (mul_nonneg (by norm_num) hc₂.le)
      have hlog_sq_pos : 0 < (Real.log n) ^ 2 := pow_pos hlog_pos 2
      linarith only [h1, h2, hlog_sq_pos]
    have hden_pos : 0 < (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hk_pos _) (pow_pos hlog_pos 2)
    rw [div_lt_div_iff₀ hden_pos hk_pos]
    have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (rfl : n = 2 * m)
    have hk_split : (k : ℝ) ^ (1 - 4 * ε) * (k : ℝ) ^ (4 * ε) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show (1 - 4 * ε) + 4 * ε = 1 by ring, Real.rpow_one]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    calc c₂ * (n : ℝ) ^ 2 * (k : ℝ)
        = c₂ * (4 * (m : ℝ) ^ 2) * ((k : ℝ) ^ (1 - 4 * ε) * (k : ℝ) ^ (4 * ε)) := by
            rw [hn_eq, hk_split]; ring
      _ = (4 * c₂ * (k : ℝ) ^ (4 * ε)) * ((m : ℝ) ^ 2 * (k : ℝ) ^ (1 - 4 * ε)) := by ring
      _ < (Real.log n) ^ 2 * ((m : ℝ) ^ 2 * (k : ℝ) ^ (1 - 4 * ε)) :=
          mul_lt_mul_of_pos_right h4c2_lt (mul_pos (sq_pos_of_pos hm_pos)
            (Real.rpow_pos_of_pos hk_pos _))
      _ = (m : ℝ) ^ 2 * ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) := by ring
  exact ⟨n, k, G, hn1, hk_lo, hk_hi, hgood, hstrict.trans_le hcov_lb⟩

/-! ### 3. Clique-Sampling $1$-Cover Bound at $\alpha = 1 / 2$ and $\varepsilon \ge 1 / 2$ -/

private noncomputable def randSubsetErrata {V : Type*} (𝒬 : Finset (Finset V))
    (ω : 𝒬 → ℕ) : Finset (Finset V) := by
  classical exact (Finset.univ.filter fun Q : 𝒬 ↦ ω Q = 1).image Subtype.val

private lemma randSubsetErrata_subset {V : Type*} (𝒬 : Finset (Finset V)) (ω : 𝒬 → ℕ) :
    randSubsetErrata 𝒬 ω ⊆ 𝒬 := by
  classical
  intro C hC
  have hC' : C ∈ (Finset.univ.filter fun Q : 𝒬 ↦ ω Q = 1).image Subtype.val := hC
  rcases Finset.mem_image.mp hC' with ⟨Q, _, rfl⟩
  exact Q.2

private lemma card_randSubsetErrata_eq {V : Type*} (𝒬 : Finset (Finset V)) (ω : 𝒬 → ℕ) :
    (randSubsetErrata 𝒬 ω).card = ((Finset.univ : Finset 𝒬).filter fun Q ↦ ω Q = 1).card := by
  classical
  exact Finset.card_image_of_injective _ Subtype.val_injective

private lemma integral_card_filter_real_errata {ι κ : Type*} (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] (E : Finset κ) (Q : κ → (ι → ℕ) → Prop)
    [∀ e ω, Decidable (Q e ω)] (hm : ∀ e ∈ E, MeasurableSet {ω : ι → ℕ | Q e ω}) :
    ∫ ω, ((E.filter fun e ↦ Q e ω).card : ℝ) ∂P = ∑ e ∈ E, P.real {ω | Q e ω} := by
  have hfun : (fun ω : ι → ℕ ↦ ((E.filter fun e ↦ Q e ω).card : ℝ)) =
      fun ω ↦ ∑ e ∈ E, ({ω' : ι → ℕ | Q e ω'}).indicator (1 : (ι → ℕ) → ℝ) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : Q e ω <;> simp [h]
  rw [hfun, integral_finsetSum]
  · exact Finset.sum_congr rfl fun e he ↦ integral_indicator_one (hm e he)
  · exact fun e he ↦ (integrable_const (1 : ℝ)).indicator (hm e he)

private lemma integrable_card_filter_real_errata {ι κ : Type*} (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] (E : Finset κ) (Q : κ → (ι → ℕ) → Prop)
    [∀ e ω, Decidable (Q e ω)] (hm : ∀ e ∈ E, MeasurableSet {ω : ι → ℕ | Q e ω}) :
    Integrable (fun ω ↦ ((E.filter fun e ↦ Q e ω).card : ℝ)) P := by
  classical
  have hfun : (fun ω : ι → ℕ ↦ ((E.filter fun e ↦ Q e ω).card : ℝ)) =
      fun ω ↦ ∑ e ∈ E, ({ω' : ι → ℕ | Q e ω'}).indicator (1 : (ι → ℕ) → ℝ) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : Q e ω <;> simp [h]
  rw [hfun]
  clear hfun
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E' he ih =>
    have hstep : (fun ω : ι → ℕ ↦
        ∑ x ∈ insert e E', ({ω' : ι → ℕ | Q x ω'}).indicator (1 : (ι → ℕ) → ℝ) ω) =
        fun ω ↦ ({ω' : ι → ℕ | Q e ω'}).indicator (1 : (ι → ℕ) → ℝ) ω +
          ∑ x ∈ E', ({ω' : ι → ℕ | Q x ω'}).indicator (1 : (ι → ℕ) → ℝ) ω :=
      funext fun ω ↦ Finset.sum_insert he
    rw [hstep]
    exact ((integrable_const (1 : ℝ)).indicator (hm e (Finset.mem_insert_self e E'))).add
      (ih fun x hx ↦ hm x (Finset.mem_insert_of_mem hx))

private lemma measureReal_pi_compl_singleton_one_errata {ι : Type*} [Fintype ι]
    (q : unitInterval) (S : Finset ι) :
    (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)).real {ω : ι → ℕ | ∀ i ∈ S, ω i ≠ 1} =
      (1 - (q : ℝ)) ^ S.card := by
  have hset : {ω : ι → ℕ | ∀ i ∈ S, ω i ≠ 1} = (S : Set ι).pi fun _ ↦ ({1} : Set ℕ)ᶜ := by
    ext ω; simp [Set.mem_pi]
  rw [hset, measureReal_def, Measure.pi_pi_finset]
  have hber : Ber((1 : ℕ), 0, q) ({1} : Set ℕ)ᶜ = ENNReal.ofReal (1 - (q : ℝ)) := by
    have hreal : Ber((1 : ℕ), 0, q).real ({1} : Set ℕ)ᶜ = 1 - (q : ℝ) := by
      rw [measureReal_compl (measurableSet_singleton 1), probReal_univ,
        bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Finset.prod_congr rfl fun _ _ ↦ hber, ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one q))]

private lemma expectedQuasicliquesEdge_half_gt_n_pow_four {n t : ℕ}
    (hn : 4 ≤ n) (ht20 : 20 ≤ t) (ht_le : (t : ℝ) ≤ 4 * constC * Real.log n)
    (hsqrt : 32 * constC * Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hlog_large : 10 ≤ Real.log n) :
    (n : ℝ) ^ 4 < expectedQuasicliquesEdge n t (t.choose 2) := by
  let s : ℕ := t.choose 2
  have hs15 : 15 ≤ s :=
    le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 (by omega))
  have hs_le_t2 : (s : ℝ) ≤ (t : ℝ) ^ 2 / 2 := choose_two_le_sq_div_two_errata t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_large]
  have h2t_le_n : 2 * t ≤ n := by
    have hn_half : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) :=
      Real.rpow_le_self_of_one_le hn_ge1 (by norm_num)
    have ht_le_n : (t : ℝ) ≤ (n : ℝ) / 8 := by linarith only [ht_le, hsqrt, hn_half]
    exact_mod_cast (by linarith only [ht_le_n] : 2 * (t : ℝ) ≤ (n : ℝ))
  have hchoose_n : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (t - 2) ≤ ((n - 2).choose (t - 2) : ℝ) := by
    have hfac : (Nat.factorial (t - 2) : ℝ) ≤ ((t - 2 : ℕ) : ℝ) ^ (t - 2) := by
      exact_mod_cast Nat.factorial_le_pow (t - 2)
    have ht_pos_m2 : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 2)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (t - 2) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (t - 2)
    have hbase : (n : ℝ) ^ (1 / 2 : ℝ) ≤
        ((n - 2 + 1 - (t - 2) : ℕ) : ℝ) / ((t - 2 : ℕ) : ℝ) := by
      have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this]
      have ha1 : (n : ℝ) / 4 ≤ ((n - 2 + 1 - (t - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : t - 2 ≤ n - 2 + 1), Nat.cast_add, Nat.cast_one]
        have htm2 : ((t - 2 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have h8t : (8 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
            have hn_half : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) :=
              Real.rpow_le_self_of_one_le hn_ge1 (by norm_num)
            linarith only [ht_le, hsqrt, hn_half]
          have hsub : ((t - 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 2
          linarith only [h8t, hsub]
        linarith only [hn2_ge, htm2]
      have hden_pos : 0 < 32 * constC * Real.log n :=
        mul_pos (mul_pos (by norm_num) constC_pos) hlog_pos
      calc (n : ℝ) ^ (1 / 2 : ℝ)
          = (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
            have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
            linarith only [hmul]
        _ ≤ (n : ℝ) / (32 * constC * Real.log n) :=
            div_le_div_of_nonneg_left hn_pos.le hden_pos hsqrt
        _ = ((n : ℝ) / 4) / (8 * constC * Real.log n) := by ring
        _ ≤ ((n : ℝ) / 4) / (t : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < t))
              (by linarith only [ht_le])
        _ ≤ ((n - 2 + 1 - (t - 2) : ℕ) : ℝ) / ((t - 2 : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) ha1 ht_pos_m2 (by exact_mod_cast Nat.sub_le t 2)
    have hpow := Nat.pow_le_choose (α := ℝ) (t - 2) (n - 2)
    calc ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (t - 2)
        ≤ (((n - 2 + 1 - (t - 2) : ℕ) : ℝ) / ((t - 2 : ℕ) : ℝ)) ^ (t - 2) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hbase (t - 2)
      _ = ((n - 2 + 1 - (t - 2) : ℕ) : ℝ) ^ (t - 2) / ((t - 2 : ℕ) : ℝ) ^ (t - 2) :=
          div_pow _ _ _
      _ ≤ ((n - 2 + 1 - (t - 2) : ℕ) : ℝ) ^ (t - 2) / (Nat.factorial (t - 2) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
      _ ≤ ((n - 2).choose (t - 2) : ℝ) := hpow
  have hpow_choose_n : Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n) ≤
      ((n - 2).choose (t - 2) : ℝ) := by
    have hexp_n : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (t - 2) =
        Real.exp ((1 / 2 : ℝ) * ((t - 2 : ℕ) : ℝ) * Real.log n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    have htm2_ge : (2 / 3 : ℝ) * (t : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ t)]; push_cast
      have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 6 ≤ t)
      linarith only [this]
    have hle_exp : (1 / 3 : ℝ) * (t : ℝ) * Real.log n ≤
        (1 / 2 : ℝ) * ((t - 2 : ℕ) : ℝ) * Real.log n := by nlinarith only [htm2_ge, hlog_pos]
    exact ((Real.exp_le_exp.mpr hle_exp).trans_eq hexp_n.symm).trans hchoose_n
  have h2pow_lb : Real.exp (-(1 / 50 : ℝ) * (t : ℝ) * Real.log n) ≤ (2 : ℝ) ^ (1 - (s : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(s : ℝ)) ≤ (2 : ℝ) ^ (1 - (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have h2 : (Real.log 2) * (s : ℝ) ≤ (1 / 50 : ℝ) * (t : ℝ) * Real.log n := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hst : (s : ℝ) ≤ (t : ℝ) * (2 * constC * Real.log n) := by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hmul := mul_le_mul_of_nonneg_left ht_le ht_nn
        linarith only [hs_le_t2, hmul, show (t : ℝ) ^ 2 = (t : ℝ) * (t : ℝ) by ring]
      have hmul := mul_le_mul_of_nonneg_left hst hlog2_pos.le
      have heq : Real.log 2 * ((t : ℝ) * (2 * constC * Real.log n)) =
          (1 / 50 : ℝ) * (t : ℝ) * Real.log n := by
        calc Real.log 2 * ((t : ℝ) * (2 * constC * Real.log n))
            = 2 * (constC * Real.log 2) * (t : ℝ) * Real.log n := by ring
          _ = (1 / 50 : ℝ) * (t : ℝ) * Real.log n := by rw [constC_mul_log_two]; ring
      linarith only [hmul, heq]
    have hexp_eq : Real.exp (-(1 / 50 : ℝ) * (t : ℝ) * Real.log n) ≤ (2 : ℝ) ^ (-(s : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      linarith only [h2]
    exact hexp_eq.trans h1
  have hN1_eq : expectedQuasicliquesEdge n t s =
      ((n - 2).choose (t - 2) : ℝ) * (2 : ℝ) ^ (1 - (s : ℝ)) := by
    have hnt2 : ¬ (n < 2 ∨ t < 2 ∨ s < 1) := by omega
    have hs_eq : t.choose 2 = s := rfl
    change expectedQuasicliquesContaining n t s 2 1 = _
    rw [expectedQuasicliquesContaining_def, ite_eq_right_iff.mpr (fun h ↦ (hnt2 h).elim), hs_eq]
    simp
  have hprod_ge : Real.exp (((1 / 3 : ℝ) - 1 / 50) * (t : ℝ) * Real.log n) ≤
      expectedQuasicliquesEdge n t s := by
    rw [hN1_eq]
    have hmul := mul_le_mul hpow_choose_n h2pow_lb (Real.exp_pos _).le (Nat.cast_nonneg _)
    rw [← Real.exp_add] at hmul
    refine le_trans (le_of_eq ?_) hmul
    congr 1; ring
  have hn4_lt : (n : ℝ) ^ 4 < Real.exp (((1 / 3 : ℝ) - 1 / 50) * (t : ℝ) * Real.log n) := by
    have hn4_eq : (n : ℝ) ^ 4 = Real.exp (4 * Real.log n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]; simp
    rw [hn4_eq, Real.exp_lt_exp]
    have htR : (20 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht20
    nlinarith only [htR, hlog_large]
  exact hn4_lt.trans_le hprod_ge

/-- Clique-sampling $1$-cover bound at $\alpha = 1 / 2$: for all sufficiently large $(\frac{1}{2},
t)$-good graphs on $n$ vertices (with $t = \lfloor 4 c \log n \rfloor$), $\Phi_1(G) \le C_1 n^2 \log
\log n / \log^2 n$. -/
theorem clique_cover_bound_of_isAlphaTGood_half :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V →
        IsAlphaTGood G (1 / 2)
          ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card V)⌋₊ →
        (kCoverNumber G 1 : ℝ) ≤
          C₁ * (Fintype.card V : ℝ) ^ 2 * Real.log (Real.log (Fintype.card V)) /
            (Real.log (Fintype.card V)) ^ 2 := by
  classical
  refine ⟨4 / constC ^ 2, div_pos (by norm_num) (pow_pos constC_pos 2), ?_⟩
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  have h2 : ∀ᶠ n : ℕ in atTop, 100 ≤ 4 * constC * Real.log n := by
    filter_upwards [hlog_atTop.eventually_ge_atTop (100 / (4 * constC))] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) constC_pos.le)
    have hc : 4 * constC * (100 / (4 * constC)) = 100 := by field_simp [constC_pos.ne']
    linarith only [hmul, hc]
  have h3 : ∀ᶠ n : ℕ in atTop, 10 ≤ Real.log n := hlog_atTop.eventually_ge_atTop 10
  have h4 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
    tendsto_log_log_atTop_errata.eventually_ge_atTop 1
  have h5 : ∀ᶠ n : ℕ in atTop, 32 * constC * Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_log_rpow_le_mul_rpow_errata 1 (1 / (32 * constC)) (1 / 2)
      (div_pos one_pos (mul_pos (by norm_num) constC_pos)) (by norm_num)] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) constC_pos.le)
    have hc : 32 * constC * (1 / (32 * constC) * (n : ℝ) ^ (1 / 2 : ℝ)) =
        (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp [constC_pos.ne']
    rw [Real.rpow_one] at hmul
    linarith only [hmul, hc]
  have h6 : ∀ᶠ n : ℕ in atTop, 4 * Real.log 10 / constA ≤ Real.log n :=
    hlog_atTop.eventually_ge_atTop (4 * Real.log 10 / constA)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  refine ⟨n₀, fun {V} _ G hn hgood ↦ ?_⟩
  set n : ℕ := Fintype.card V
  set t : ℕ := ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n⌋₊
  obtain ⟨hn4, ht_real100, hlog10, hll1, hsqrt, hconstA⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := by linarith only [hlog10]
  have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hll1]
  have hfour_pow : ((1 / 2 : ℝ) ^ (-2 : ℤ)) = 4 := by norm_num
  set t_real : ℝ := 4 * constC * Real.log n
  have ht_real_eq : constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log n = t_real := by
    rw [hfour_pow]; dsimp [t_real]; ring
  have ht_floor_le : (t : ℝ) ≤ t_real := by
    rw [show t = ⌊t_real⌋₊ by dsimp [t]; rw [ht_real_eq]]
    exact Nat.floor_le (by linarith only [ht_real100])
  have ht_gt_sub : t_real - 1 < (t : ℝ) := by
    rw [show t = ⌊t_real⌋₊ by dsimp [t]; rw [ht_real_eq]]
    exact Nat.sub_one_lt_floor _
  have ht20 : 20 ≤ t := by
    have : (20 : ℝ) ≤ (t : ℝ) := by linarith only [ht_real100, ht_gt_sub]
    exact_mod_cast this
  have ht_ge_99 : (99 / 100 : ℝ) * t_real ≤ (t : ℝ) := by linarith only [ht_gt_sub, ht_real100]
  have ht1_ge_98 : (98 / 100 : ℝ) * t_real ≤ (t : ℝ) - 1 := by linarith only [ht_gt_sub, ht_real100]
  have ht_le_n : t ≤ n := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnh : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := Real.rpow_le_self_of_one_le hn_ge1 (by norm_num)
    exact_mod_cast (by linarith only [ht_floor_le, hsqrt, hnh] : (t : ℝ) ≤ (n : ℝ))
  let s : ℕ := t.choose 2
  have hs_pos_nat : 1 ≤ s :=
    le_trans (by decide : 1 ≤ (20 : ℕ).choose 2) (Nat.choose_le_choose 2 ht20)
  have hT_eq : quasicliqueEdges (1 / 2) t = s := by
    rw [quasicliqueEdges_def]
    norm_num [s]
  set N₀ : ℝ := expectedQuasicliques n t s
  set N₁ : ℝ := expectedQuasicliquesEdge n t s
  have hN1_gt : (n : ℝ) ^ 4 < N₁ :=
    expectedQuasicliquesEdge_half_gt_n_pow_four hn4 ht20 ht_floor_le hsqrt hlog10
  have hN1_pos : 0 < N₁ := lt_trans (pow_pos hn_pos 4) hN1_gt
  have herr_le : (n : ℝ) ^ (-constA * (1 / 2 : ℝ) ^ 2) ≤ 1 / 10 := by
    have heq : (n : ℝ) ^ (-constA * (1 / 2 : ℝ) ^ 2) = Real.exp (-(constA / 4) * Real.log n) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have h10 : (1 / 10 : ℝ) = Real.exp (-Real.log 10) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10), one_div]
    have hexp : -(constA / 4) * Real.log n ≤ -Real.log 10 := by
      have hmul := mul_le_mul_of_nonneg_left hconstA
        (div_nonneg constA_pos.le (by norm_num : (0 : ℝ) ≤ 4))
      have hc : constA / 4 * (4 * Real.log 10 / constA) = Real.log 10 := by
        field_simp [constA_pos.ne']
      linarith only [hmul, hc]
    rw [heq, h10]
    exact Real.exp_le_exp.mpr hexp
  set q : ℝ := 3 * Real.log (Real.log n) / N₁
  have hq_pos : 0 < q := div_pos (mul_pos (by norm_num) hll_pos) hN1_pos
  have hq_lt : q < 1 := by
    rw [div_lt_one hN1_pos]
    have hll_le_n : Real.log (Real.log n) ≤ (n : ℝ) := by
      have h1 : Real.log (Real.log n) ≤ Real.log n - 1 := Real.log_le_sub_one_of_pos hlog_pos
      have h2 : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
      linarith only [h1, h2]
    have hn4_ge : 3 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h64 : (64 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 3
        linarith only [h]
      nlinarith only [h64, hn_pos]
    linarith only [hll_le_n, hn4_ge, hN1_gt]
  let q_unit : unitInterval := ⟨q, hq_pos.le, hq_lt.le⟩
  let 𝒬 : Finset (Finset V) := quasicliques G (1 / 2) t
  let P : Measure (𝒬 → ℕ) := Measure.pi fun _ : 𝒬 ↦ Ber((1 : ℕ), 0, q_unit)
  let 𝒞 : (𝒬 → ℕ) → Finset (Finset V) := fun ω ↦ randSubsetErrata 𝒬 ω
  let E_edges : Finset (Finset V) :=
    (Finset.univ.powersetCard 2).filter fun e ↦ inducedEdges G e = 1
  let uncov : (𝒬 → ℕ) → Finset (Finset V) := fun ω ↦
    E_edges.filter fun e ↦ ∀ C ∈ 𝒞 ω, ¬ e ⊆ C
  have hcov_all : ∀ ω : 𝒬 → ℕ, IsKCover G 1 ((𝒞 ω).val + (uncov ω).val) := by
    intro ω
    rw [isKCover_iff]
    intro u v huv
    let e : Finset V := {u, v}
    have he2 : e.card = 2 := Finset.card_pair huv
    constructor
    · intro hadj
      rw [pairCoverCount_add]
      by_cases hC : ∃ C ∈ 𝒞 ω, e ⊆ C
      · rcases hC with ⟨C, hCm, heC⟩
        have hge : 1 ≤ pairCoverCount (𝒞 ω).val u v := by
          rw [pairCoverCount_eq_card_filter]
          change 1 ≤ ((𝒞 ω).filter fun C' ↦ u ∈ C' ∧ v ∈ C').card
          exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr
            ⟨hCm, heC (by simp [e]), heC (by simp [e])⟩⟩
        omega
      · have he1 : inducedEdges G e = 1 := by
          dsimp [e]; rw [inducedEdges_pair G huv, ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
        have he_mem : e ∈ uncov ω := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he2⟩, he1⟩,
           fun C hCm hsub ↦ hC ⟨C, hCm, hsub⟩⟩
        have hge : 1 ≤ pairCoverCount (uncov ω).val u v := by
          rw [pairCoverCount_eq_card_filter]
          change 1 ≤ ((uncov ω).filter fun C' ↦ u ∈ C' ∧ v ∈ C').card
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he_mem, by simp [e], by simp [e]⟩⟩
        omega
    · intro hnadj
      rw [pairCoverCount_add]
      have hC0 : pairCoverCount (𝒞 ω).val u v = 0 := by
        rw [pairCoverCount_eq_card_filter]
        change ((𝒞 ω).filter fun C ↦ u ∈ C ∧ v ∈ C).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C hC ⟨huC, hvC⟩
        have hCq := mem_quasicliques_iff.mp (randSubsetErrata_subset 𝒬 ω hC)
        have hfull : ((C.powersetCard 2).filter fun f ↦ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → G.Adj a b) =
            C.powersetCard 2 := by
          refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
          have h1 := hCq.2.1
          rw [inducedEdges_eq_card_filter_powersetCard, hT_eq] at h1
          refine le_of_eq ?_
          rw [Finset.card_powersetCard, hCq.1, show t.choose 2 = s from rfl, ← h1]
          congr 2
        have he_in : e ∈ C.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
            ⟨huC, Finset.singleton_subset_iff.mpr hvC⟩, he2⟩
        rw [← hfull] at he_in
        exact hnadj ((Finset.mem_filter.mp he_in).2 u (by simp [e]) v (by simp [e]) huv)
      have hU0 : pairCoverCount (uncov ω).val u v = 0 := by
        rw [pairCoverCount_eq_card_filter]
        change ((uncov ω).filter fun C ↦ u ∈ C ∧ v ∈ C).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf ⟨huf, hvf⟩
        have hf_E := (Finset.mem_filter.mp hf).1
        rcases Finset.mem_filter.mp hf_E with ⟨hf_p, hf1⟩
        have hf2 : f.card = 2 := (Finset.mem_powersetCard.mp hf_p).2
        have hfeq : e = f := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hvf⟩)
          (by rw [he2, hf2])
        have he0 : inducedEdges G e = 0 := by
          dsimp [e]; rw [inducedEdges_pair G huv, ite_eq_right_iff.mpr (fun h ↦ (hnadj h).elim)]
        rw [hfeq, hf1] at he0
        omega
      rw [hC0, hU0]
      norm_num
  have hgood' := isAlphaTGood_iff.mp hgood
  rw [hT_eq] at hgood'
  rcases hgood' with ⟨hgood_e, _, hgood_0⟩
  have hN0_eq := expectedQuasicliques_eq_mul_edge_errata (by omega : 2 ≤ t) ht_le_n hs_pos_nat
  let S_e : Finset V → Finset 𝒬 := fun e ↦ Finset.univ.filter fun Q : 𝒬 ↦ e ⊆ Q.1
  have hsub_iff : ∀ (e : Finset V) (ω : 𝒬 → ℕ),
      (∀ C ∈ 𝒞 ω, ¬ e ⊆ C) ↔ ∀ Q ∈ S_e e, ω Q ≠ 1 := by
    intro e ω
    simp only [𝒞, randSubsetErrata, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_exists_index, and_imp, S_e]
    constructor
    · intro h Q hQ hω1; exact h Q.1 Q hω1 rfl hQ
    · intro h C Q hω1 rfl hsub; exact h Q hsub hω1
  have hm_uncov : ∀ e ∈ E_edges, MeasurableSet {ω : 𝒬 → ℕ | ∀ C ∈ 𝒞 ω, ¬ e ⊆ C} := by
    intro e _
    have heq : {ω : 𝒬 → ℕ | ∀ C ∈ 𝒞 ω, ¬ e ⊆ C} = {ω : 𝒬 → ℕ | ∀ Q ∈ S_e e, ω Q ≠ 1} := by
      ext ω; exact hsub_iff e ω
    rw [heq]
    have hset : {ω : 𝒬 → ℕ | ∀ Q ∈ S_e e, ω Q ≠ 1} =
        ⋂ Q ∈ S_e e, (fun ω : 𝒬 → ℕ ↦ ω Q) ⁻¹' ({1} : Set ℕ)ᶜ := by ext ω; simp
    rw [hset]
    exact Finset.measurableSet_biInter (S_e e) fun Q _ ↦
      (measurableSet_singleton 1).compl.preimage (measurable_pi_apply Q)
  have hEC : ∫ ω, ((𝒞 ω).card : ℝ) ∂P ≤
      (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := by
    have hfun : (fun ω : 𝒬 → ℕ ↦ ((𝒞 ω).card : ℝ)) =
        fun ω ↦ (((Finset.univ : Finset 𝒬).filter fun Q ↦ ω Q = 1).card : ℝ) :=
      funext fun ω ↦ by rw [card_randSubsetErrata_eq]
    rw [hfun, integral_card_filter_real_errata P Finset.univ (fun Q ω ↦ ω Q = 1)
      fun Q _ ↦ (measurable_pi_apply Q) (measurableSet_singleton 1)]
    have hpt : ∀ Q : 𝒬, P.real {ω : 𝒬 → ℕ | ω Q = 1} = q := by
      intro Q
      have hev := hasLaw_eval_pi_bernoulliMeasure (ι := 𝒬) q_unit Q
      rw [hev.measureReal_eq (p := fun m : ℕ ↦ m = 1) MeasurableSet.of_discrete,
        show {m : ℕ | m = 1} = ({1} : Set ℕ) from Set.ofPred_eq_eq_singleton,
        bernoulliMeasure_real_apply_of_mem_of_notMem q_unit (measurableSet_singleton 1) rfl
          (by simp)]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm _ q]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (20 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht20
      linarith only [this]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
    have hN0_nn : 0 ≤ N₀ := by
      dsimp [N₀]
      rw [hN0_eq]
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith only [this]
      exact mul_nonneg (mul_nonneg hN1_pos.le (div_nonneg (mul_nonneg hn_pos.le hnm1)
        (mul_pos ht_pos ht1_pos).le)) (div_nonneg hs_pos.le (mul_nonneg (by norm_num) hs_pos.le))
    have h𝒬_le : (𝒬.card : ℝ) ≤ (11 / 10 : ℝ) * N₀ := by
      have h1 := (inPM_iff.mp hgood_0).2
      have h2 := mul_le_mul_of_nonneg_right herr_le hN0_nn
      linarith only [h1, h2]
    have hqN0 : q * N₀ =
        (3 / 2 : ℝ) * Real.log (Real.log n) *
          (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) := by
      dsimp [q, N₀, N₁]
      rw [hN0_eq]
      have hs_eq : (t.choose 2 : ℝ) = (s : ℝ) := rfl
      have hN1_ne : expectedQuasicliquesEdge n t s ≠ 0 := hN1_pos.ne'
      rw [hs_eq]
      field_simp [hN1_ne, hs_pos.ne']
    have hden_ge : (97 / 100 : ℝ) * (16 * constC ^ 2 * (Real.log n) ^ 2) ≤
        (t : ℝ) * ((t : ℝ) - 1) := by
      have h1 : (99 / 100 : ℝ) * (98 / 100 : ℝ) * t_real ^ 2 ≤ (t : ℝ) * ((t : ℝ) - 1) := by
        nlinarith only [ht_ge_99, ht1_ge_98, ht_real100]
      have h2 : t_real ^ 2 = 16 * constC ^ 2 * (Real.log n) ^ 2 := by dsimp [t_real]; ring
      linarith only [h1, h2, show 0 ≤ 16 * constC ^ 2 * (Real.log n) ^ 2 by positivity]
    have hnum_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_pos]
    have hden_pos : 0 < (97 / 100 : ℝ) * (16 * constC ^ 2 * (Real.log n) ^ 2) :=
      mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (pow_pos constC_pos 2))
        (pow_pos hlog_pos 2))
    have hfrac_le : ((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1)) ≤
        (n : ℝ) ^ 2 / ((97 / 100 : ℝ) * (16 * constC ^ 2 * (Real.log n) ^ 2)) :=
      div_le_div₀ (sq_nonneg _) hnum_le hden_pos hden_ge
    calc q * (𝒬.card : ℝ) ≤ q * ((11 / 10 : ℝ) * N₀) := mul_le_mul_of_nonneg_left h𝒬_le hq_pos.le
      _ = (11 / 10 : ℝ) * (q * N₀) := by ring
      _ ≤ (11 / 10 : ℝ) * ((3 / 2 : ℝ) * Real.log (Real.log n) *
            ((n : ℝ) ^ 2 / ((97 / 100 : ℝ) * (16 * constC ^ 2 * (Real.log n) ^ 2)))) := by
          rw [hqN0]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg (by norm_num) hll_pos.le)) (by norm_num)
      _ = ((33 / 20 : ℝ) / ((97 / 100 : ℝ) * 16)) *
            ((1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2) := by
          field_simp [constC_pos.ne', hlog_pos.ne']; ring
      _ ≤ 1 * ((1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := one_mul _
  have hEU : ∫ ω, ((uncov ω).card : ℝ) ∂P ≤
      (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := by
    rw [integral_card_filter_real_errata P E_edges (fun e ω ↦ ∀ C ∈ 𝒞 ω, ¬ e ⊆ C) hm_uncov]
    have hpt : ∀ e ∈ E_edges, P.real {ω : 𝒬 → ℕ | ∀ C ∈ 𝒞 ω, ¬ e ⊆ C} ≤
        (Real.log n) ^ (-(5 / 2 : ℝ)) := by
      intro e he
      have heq : {ω : 𝒬 → ℕ | ∀ C ∈ 𝒞 ω, ¬ e ⊆ C} = {ω : 𝒬 → ℕ | ∀ Q ∈ S_e e, ω Q ≠ 1} := by
        ext ω; exact hsub_iff e ω
      rw [heq, measureReal_pi_compl_singleton_one_errata q_unit (S_e e)]
      have hS_card : (S_e e).card = (quasicliquesContaining G (1 / 2) t e).card := by
        refine Finset.card_bij (fun Q _ ↦ Q.1) ?_ ?_ ?_
        · intro Q hQ
          exact mem_quasicliquesContaining_iff.mpr ⟨Q.2, (Finset.mem_filter.mp hQ).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro Q hQ
          rcases mem_quasicliquesContaining_iff.mp hQ with ⟨hQ1, heQ⟩
          exact ⟨⟨Q, hQ1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heQ⟩, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨hep, he1⟩
      have he2 : e.card = 2 := (Finset.mem_powersetCard.mp hep).2
      have hge_N1 : (9 / 10 : ℝ) * N₁ ≤ ((S_e e).card : ℝ) := by
        have h1 := (inPM_iff.mp (hgood_e e he2 he1)).1
        have h2 := mul_le_mul_of_nonneg_right herr_le hN1_pos.le
        rw [hS_card]
        linarith only [h1, h2]
      have h1mq_le : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
      have hpow_le : (1 - q) ^ (S_e e).card ≤ Real.exp (-q * ((S_e e).card : ℝ)) := by
        have h1 : (1 - q) ^ (S_e e).card ≤ (Real.exp (-q)) ^ (S_e e).card :=
          pow_le_pow_left₀ (sub_nonneg.mpr hq_lt.le) h1mq_le _
        have h2 : (Real.exp (-q)) ^ (S_e e).card = Real.exp (-q * ((S_e e).card : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        linarith only [h1, h2]
      have hqS_ge : (5 / 2 : ℝ) * Real.log (Real.log n) ≤ q * ((S_e e).card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hge_N1 hq_pos.le
        have heq_q : q * ((9 / 10 : ℝ) * N₁) = (27 / 10 : ℝ) * Real.log (Real.log n) := by
          dsimp [q]; field_simp [hN1_pos.ne']; ring
        linarith only [hmul, heq_q, hll_pos]
      have hexp_le : Real.exp (-q * ((S_e e).card : ℝ)) ≤ (Real.log n) ^ (-(5 / 2 : ℝ)) := by
        have h1 : Real.exp (-q * ((S_e e).card : ℝ)) ≤
            Real.exp (-(5 / 2 : ℝ) * Real.log (Real.log n)) :=
          Real.exp_le_exp.mpr (by linarith only [hqS_ge])
        have h2 : Real.exp (-(5 / 2 : ℝ) * Real.log (Real.log n)) =
            (Real.log n) ^ (-(5 / 2 : ℝ)) := by
          rw [show -(5 / 2 : ℝ) * Real.log (Real.log n) = Real.log (Real.log n) * -(5 / 2 : ℝ)
            by ring, ← Real.rpow_def_of_pos hlog_pos]
        exact h1.trans_eq h2
      exact hpow_le.trans hexp_le
    have hEe_card : (E_edges.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h1 : E_edges.card ≤ (Finset.univ.powersetCard 2).card := Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ] at h1
      exact (Nat.cast_le.mpr h1).trans (choose_two_le_sq_div_two_errata n)
    have hconstC_sq : constC ^ 2 ≤ 2 := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          rw [Real.exp_neg] at h1
          have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at hmul
          linarith only [hmul]
        have h3 := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      have hc_le : constC ≤ 1 / 50 := by
        rw [constC_def, div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
        linarith only [hlog2]
      nlinarith only [constC_pos, hc_le]
    have hrpow_le : (Real.log n) ^ (-(5 / 2 : ℝ)) ≤ 1 / (Real.log n) ^ 2 := by
      have h1 : (Real.log n) ^ (-(5 / 2 : ℝ)) ≤ (Real.log n) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog10]) (by norm_num)
      have h2 : (Real.log n) ^ (-2 : ℝ) = 1 / (Real.log n) ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
          Real.rpow_natCast, one_div]
      linarith only [h1, h2]
    calc ∑ e ∈ E_edges, P.real {ω : 𝒬 → ℕ | ∀ C ∈ 𝒞 ω, ¬ e ⊆ C}
        ≤ ∑ _e ∈ E_edges, (Real.log n) ^ (-(5 / 2 : ℝ)) := Finset.sum_le_sum hpt
      _ = (E_edges.card : ℝ) * (Real.log n) ^ (-(5 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 2 / 2) * (1 / (Real.log n) ^ 2) :=
          mul_le_mul hEe_card hrpow_le (Real.rpow_nonneg hlog_pos.le _) (by positivity)
      _ ≤ (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := by
          have hhalf_le : (1 / 2 : ℝ) ≤ (1 / constC ^ 2) * Real.log (Real.log n) := by
            have hinv : (1 / 2 : ℝ) ≤ 1 / constC ^ 2 := by
              rw [le_div_iff₀ (pow_pos constC_pos 2)]
              linarith only [hconstC_sq]
            nlinarith only [hinv, hll1, show 0 ≤ 1 / constC ^ 2 by positivity]
          have hmul := mul_le_mul_of_nonneg_right hhalf_le
            (div_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (Real.log n)))
          linarith only [hmul,
            show ((n : ℝ) ^ 2 / 2) * (1 / (Real.log n) ^ 2) =
              (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / (Real.log n) ^ 2) by ring,
            show (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 =
              ((1 / constC ^ 2) * Real.log (Real.log n)) * ((n : ℝ) ^ 2 / (Real.log n) ^ 2) by ring]
  let f : (𝒬 → ℕ) → ℝ := fun ω ↦ ((𝒞 ω).card : ℝ) + ((uncov ω).card : ℝ)
  have hintC : Integrable (fun ω ↦ ((𝒞 ω).card : ℝ)) P := by
    have hfun : (fun ω : 𝒬 → ℕ ↦ ((𝒞 ω).card : ℝ)) =
        fun ω ↦ (((Finset.univ : Finset 𝒬).filter fun Q ↦ ω Q = 1).card : ℝ) :=
      funext fun ω ↦ by rw [card_randSubsetErrata_eq]
    rw [hfun]
    exact integrable_card_filter_real_errata P Finset.univ (fun Q ω ↦ ω Q = 1)
      fun Q _ ↦ (measurable_pi_apply Q) (measurableSet_singleton 1)
  have hintU : Integrable (fun ω ↦ ((uncov ω).card : ℝ)) P :=
    integrable_card_filter_real_errata P E_edges (fun e ω ↦ ∀ C ∈ 𝒞 ω, ¬ e ⊆ C) hm_uncov
  have hf_int : Integrable f P := hintC.add hintU
  set B : ℝ := (4 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2
  have hf_int_le : ∫ ω, f ω ∂P ≤ B := by
    have hadd : ∫ ω, f ω ∂P = (∫ ω, ((𝒞 ω).card : ℝ) ∂P) + ∫ ω, ((uncov ω).card : ℝ) ∂P :=
      integral_add hintC hintU
    have h2le : (2 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 ≤ B := by
      have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := by positivity
      have hc : 2 / constC ^ 2 ≤ 4 / constC ^ 2 := by
        have hinv : 0 ≤ 1 / constC ^ 2 := by positivity
        calc (2 : ℝ) / constC ^ 2 = 2 * (1 / constC ^ 2) := div_eq_mul_one_div _ _
          _ ≤ 4 * (1 / constC ^ 2) := by linarith only [hinv]
          _ = 4 / constC ^ 2 := (div_eq_mul_one_div _ _).symm
      calc (2 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2
          = (2 / constC ^ 2) * ((n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2) := by ring
        _ ≤ (4 / constC ^ 2) * ((n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2) :=
            mul_le_mul_of_nonneg_right hc hnn
        _ = B := by dsimp [B]; ring
    have hsum_eq :
        (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 +
          (1 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 =
        (2 / constC ^ 2) * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 := by ring
    linarith only [hadd, hEC, hEU, h2le, hsum_eq]
  have hex : ∃ ω : 𝒬 → ℕ, f ω ≤ B := by
    by_contra hall
    push Not at hall
    have hsupp : Function.support (fun ω ↦ f ω - B) = Set.univ := by
      ext ω; simp [sub_ne_zero.mpr (hall ω).ne']
    have hpos : 0 < ∫ ω, (f ω - B) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sub_nonneg.mpr (hall ω).le)
        (hf_int.sub (integrable_const B)), hsupp]
      simp
    rw [integral_sub hf_int (integrable_const B), integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hpos
    linarith only [sub_pos.mp hpos, hf_int_le]
  obtain ⟨ω, hω⟩ := hex
  have hcov_le : (kCoverNumber G 1 : ℝ) ≤ f ω := by
    have hnat : kCoverNumber G 1 ≤ (𝒞 ω).card + (uncov ω).card := by
      simpa using (hcov_all ω).kCoverNumber_le
    dsimp [f]
    exact_mod_cast hnat
  exact hcov_le.trans hω

/-- Upper bound for $\varepsilon \ge 1 / 2$ deduced from `clique_cover_bound_of_isAlphaTGood_half`
and $\Phi_k(G) \le \Phi_1(G) + (k - 1)$ (`kCoverNumber_le_kCoverNumber_one_add`). -/
theorem upper_bound_of_half_le_eps :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 1 / 2 ≤ ε → ∃ n₁ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
        n₁ ≤ Fintype.card V →
        (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ) →
        (k : ℝ) ≤ Real.log (Fintype.card V) →
        IsAlphaTGood G (1 / 2)
          ⌊constC * ((1 / 2 : ℝ) ^ (-2 : ℤ)) * Real.log (Fintype.card V)⌋₊ →
          (kCoverNumber G k : ℝ) ≤
            c₂ * (Fintype.card V : ℝ) ^ 2 /
              ((k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2) := by
  obtain ⟨C₁, hC₁_pos, n₀, hn₀⟩ := clique_cover_bound_of_isAlphaTGood_half
  refine ⟨C₁ + 1, by linarith only [hC₁_pos], fun ε hε ↦ ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (Real.log n) :=
    tendsto_log_log_atTop_errata.eventually_ge_atTop 2
  have h2 : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ (3 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
    (eventually_log_rpow_le_mul_rpow_errata 3 1 2 one_pos (by norm_num)).mono fun _ hn ↦ by
      simpa using hn
  have h3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨max n₀ n₂, fun {V} _ G k hn hk_lo hk_hi hgood ↦ ?_⟩
  set n : ℕ := Fintype.card V
  obtain ⟨hll2, hlog3_le, hn3⟩ := hn₂ n ((le_max_right n₀ n₂).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hll2]
  have hε_pos : 0 < ε := by linarith only [hε]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    have hpow := Real.one_le_rpow (by linarith only [hll2] : 1 ≤ Real.log (Real.log n))
      (div_pos one_pos hε_pos).le
    exact hpow.trans hk_lo
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge1]
  have hk1 : 1 ≤ k := by exact_mod_cast hk_ge1
  have hk4e1_ge : (Real.log (Real.log n)) ^ (2 : ℝ) ≤ (k : ℝ) ^ (4 * ε - 1) := by
    have h4e1_nn : 0 ≤ 4 * ε - 1 := by linarith only [hε]
    have h1 : ((Real.log (Real.log n)) ^ (1 / ε)) ^ (4 * ε - 1) ≤ (k : ℝ) ^ (4 * ε - 1) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hll_pos.le _) hk_lo h4e1_nn
    have h2 : ((Real.log (Real.log n)) ^ (1 / ε)) ^ (4 * ε - 1) =
        (Real.log (Real.log n)) ^ (4 - 1 / ε) := by
      rw [← Real.rpow_mul hll_pos.le]
      congr 1; field_simp [hε_pos.ne']
    have h3 : (Real.log (Real.log n)) ^ (2 : ℝ) ≤ (Real.log (Real.log n)) ^ (4 - 1 / ε) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hll2]) ?_
      have : 1 / ε ≤ 2 := (div_le_iff₀ hε_pos).mpr (by linarith only [hε])
      linarith only [this]
    linarith only [h1, h2, h3]
  have hll_le_sq : Real.log (Real.log n) ≤ (Real.log (Real.log n)) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith only [hll2]
  have h1_le_sq : 1 ≤ (Real.log (Real.log n)) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith only [hll2]
  have hll_le_k : Real.log (Real.log n) ≤ (k : ℝ) ^ (4 * ε - 1) := hll_le_sq.trans hk4e1_ge
  have h1_le_k : 1 ≤ (k : ℝ) ^ (4 * ε - 1) := h1_le_sq.trans hk4e1_ge
  have hcov1 : (kCoverNumber G 1 : ℝ) ≤
      C₁ * (n : ℝ) ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 2 :=
    hn₀ G ((le_max_left n₀ n₂).trans hn) hgood
  have hcov_add : (kCoverNumber G k : ℝ) ≤ (kCoverNumber G 1 : ℝ) + ((k : ℝ) - 1) := by
    have hnat := kCoverNumber_le_kCoverNumber_one_add G hk1
    have hcast : (kCoverNumber G k : ℝ) ≤ (kCoverNumber G 1 : ℝ) + ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hk1, Nat.cast_one] at hcast
  have hk_sub_le : (k : ℝ) - 1 ≤ (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 := by
    have hlog3_eq : (Real.log n) ^ (3 : ℝ) = (Real.log n) ^ 3 := Real.rpow_natCast _ 3
    have hn2_eq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_two _
    rw [hlog3_eq, hn2_eq] at hlog3_le
    have hlog_le_div : Real.log n ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 2)]
      linarith only [hlog3_le, show Real.log n * (Real.log n) ^ 2 = (Real.log n) ^ 3 by ring]
    have hdiv_le : (n : ℝ) ^ 2 / (Real.log n) ^ 2 ≤
        (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith only [h1_le_k, sq_nonneg (n : ℝ)]
    linarith only [hk_hi, hlog_le_div, hdiv_le]
  have hcov1_le : (kCoverNumber G 1 : ℝ) ≤
      C₁ * (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 := by
    refine hcov1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hll_le_k (mul_nonneg hC₁_pos.le (sq_nonneg (n : ℝ)))
    linarith only [hmul]
  have hinv_eq : (k : ℝ) ^ (4 * ε - 1) = ((k : ℝ) ^ (1 - 4 * ε))⁻¹ := by
    rw [← Real.rpow_neg hk_pos.le]; congr 1; ring
  have hsum : (kCoverNumber G k : ℝ) ≤
      (C₁ + 1) * (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 := by
    linarith only [hcov_add, hcov1_le, hk_sub_le,
      show (C₁ + 1) * (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 =
        C₁ * (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 +
          (n : ℝ) ^ 2 * (k : ℝ) ^ (4 * ε - 1) / (Real.log n) ^ 2 by ring]
  refine hsum.trans_eq ?_
  rw [hinv_eq]
  field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', hlog_pos.ne']

end Papers.arxiv_2403_01563
