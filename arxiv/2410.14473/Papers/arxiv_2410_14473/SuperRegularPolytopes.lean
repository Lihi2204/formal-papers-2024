module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_14473.VertexToVertexMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Regular Polytopes and Vertex-to-Vertex Distance Concentration

Concentration of normalized distances between pairs of vertices in $\mathcal{V}(p, N)$ around
$\sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})}$ and $1 / \sqrt{2}$, together with quantitative
super-regularity of $K$-polytopes with vertices in $\mathcal{V}(p, N)$.

## Main declarations

- `Papers.«arxiv-2410.14473».avgSqDistVertices_bounds`: uniform bounds
  $\frac{5}{18} \le A_{p, N}(\mathcal{V}, \mathcal{V}) \le 1$ for odd primes $p$ and $N \ge 1$.
- `Papers.«arxiv-2410.14473».card_filter_normalizedDist_vertices_ge`: concentration of
  vertex-to-vertex normalized distances in
  $[\sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})} - 1 / p^\eta,
  \sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})} + 1 / p^\eta]$.
- `Papers.«arxiv-2410.14473».almost_all_polytopes_superRegular_inv_explicit`,
  `Papers.«arxiv-2410.14473».almost_all_polytopes_superRegular_inv`: explicit and existential
  quantitative super-regularity of $K$-polytopes in $\mathcal{V}(p, N)$ with tolerance $1 / T$.
- `Papers.«arxiv-2410.14473».prop_bad_vertex_pairs_le`: $O(\varepsilon^{-2} p^{-1})$ upper bound on
  the proportion of vertex pairs whose normalized distance deviates from $1 / \sqrt{2}$ by at
  least $\varepsilon$.
- `Papers.«arxiv-2410.14473».prop_good_polytopes_ge`: $1 - O(K^2 \varepsilon^{-2} p^{-1})$ lower
  bound on the proportion of $K$-polytopes with all pairwise normalized distances within
  $\varepsilon$ of $1 / \sqrt{2}$.

## Source correspondence

Formalizes Subsection 1.1 (`\label{TheoremMaineps}`, `\label{eqTheoremMaineps}`,
`\label{CorollaryKeps}`) and Subsections 5.4–5.5 (`\label{eqBoundAverageVV}`,
`\label{eqMlb1VV}`, `\label{eqMlb2VV}`, `\label{Theorem5}`, `\label{subsectionKpolytopes}`,
`\label{TheoremKVV}`, `\label{eqTmin2}`, `\label{eqTheoremKVV}`) of `arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Prime, Chebyshev, and product-filtering helper lemmas -/

private lemma odd_prime_three_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  obtain ⟨k, hk⟩ := hodd
  have := hp.two_le
  omega

private lemma three_le_prime_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private lemma inv_sub_sq_bound {p : ℕ} (hp3 : 3 ≤ p) :
    5 / 9 ≤ 1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have h1 : 1 / (p : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma filter_complement_ratio {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (hS : 0 < (S.card : ℝ)) {c : ℝ}
    (hc : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) / (S.card : ℝ) ≤ c) :
    1 - c ≤ ((S.filter P).card : ℝ) / (S.card : ℝ) := by
  have hadd :
      ((S.filter P).card : ℝ) + ((S.filter (fun x ↦ ¬ P x)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not P
  rw [le_div_iff₀ hS]
  have hmul : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) ≤ c * (S.card : ℝ) :=
    (div_le_iff₀ hS).mp hc
  linarith

private lemma chebyshev_sq_filter_bound {α : Type*} (S : Finset α) (f : α → ℝ) (a r M : ℝ)
    (hS : 0 < (S.card : ℝ)) (ha : 0 < a) (hr : 0 < r) (hf : ∀ x ∈ S, 0 ≤ f x)
    (hM : (S.card : ℝ)⁻¹ * ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M) :
    ((S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)).card : ℝ) / (S.card : ℝ) ≤
      M / (a * r ^ 2) := by
  set bad := S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)
  have hterm : ∀ x ∈ bad, a * r ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    have hnot : r < |f x - Real.sqrt a| := lt_of_not_ge hx.2
    have hfx : 0 ≤ f x := hf x hx.1
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    have hsum_nn : 0 ≤ f x + Real.sqrt a := by linarith [Real.sqrt_nonneg a]
    have hfac : |f x - Real.sqrt a| * (f x + Real.sqrt a) = |(f x) ^ 2 - a| := by
      rw [← abs_of_nonneg hsum_nn, ← abs_mul]
      congr 1
      nlinarith [hsqa]
    have hlin : Real.sqrt a * r ≤ |(f x) ^ 2 - a| := by
      rw [← hfac]
      have hr1 : r ≤ |f x - Real.sqrt a| := hnot.le
      have hr2 : Real.sqrt a ≤ f x + Real.sqrt a := by linarith
      calc Real.sqrt a * r
          ≤ Real.sqrt a * |f x - Real.sqrt a| :=
            mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg a)
        _ ≤ (f x + Real.sqrt a) * |f x - Real.sqrt a| :=
            mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
        _ = |f x - Real.sqrt a| * (f x + Real.sqrt a) := by ring
    have hsq_le : (Real.sqrt a * r) ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := by
      rw [← sq_abs ((f x) ^ 2 - a)]
      exact sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg a) hr.le]) hlin
    calc a * r ^ 2 = (Real.sqrt a * r) ^ 2 := by rw [mul_pow, hsqa]
      _ ≤ ((f x) ^ 2 - a) ^ 2 := hsq_le
  have hsum : (bad.card : ℝ) * (a * r ^ 2) ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 := by
    calc (bad.card : ℝ) * (a * r ^ 2)
        = ∑ _x ∈ bad, (a * r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, ((f x) ^ 2 - a) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsum_le : ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M * (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM hS.le
    rw [mul_inv_cancel_left₀ hS.ne'] at h1
    linarith
  have hmul : (bad.card : ℝ) * (a * r ^ 2) ≤ M * (S.card : ℝ) := hsum.trans hsum_le
  have har : 0 < a * r ^ 2 := by positivity
  rw [div_le_div_iff₀ hS har]
  nlinarith

private lemma rpow_inv_sq_mul {p : ℕ} (hp : p.Prime) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    0 < 1 / (p : ℝ) ^ η ∧
      0 < (p : ℝ) ^ (1 - 2 * η) ∧
      (p : ℝ) * (1 / (p : ℝ) ^ η) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpη_pos : 0 < (p : ℝ) ^ η := Real.rpow_pos_of_pos hp_pos η
  have hinv_pos : 0 < 1 / (p : ℝ) ^ η := one_div_pos.mpr hpη_pos
  have hpow_pos : 0 < (p : ℝ) ^ (1 - 2 * η) :=
    zero_lt_one.trans (Real.one_lt_rpow hp1 (by linarith))
  have heq : (p : ℝ) * (1 / (p : ℝ) ^ η) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
    have hinv : 1 / (p : ℝ) ^ η = (p : ℝ) ^ (-η) := by
      rw [one_div, Real.rpow_neg hp_pos.le]
    rw [hinv]
    calc (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2
        = (p : ℝ) ^ (1 : ℝ) * ((p : ℝ) ^ (-η) * (p : ℝ) ^ (-η)) := by
          rw [Real.rpow_one, sq]
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-η + -η) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ ((1 : ℝ) + (-η + -η)) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ (1 - 2 * η) := by ring_nf
  exact ⟨hinv_pos, hpow_pos, heq⟩

private lemma card_piFinset_pair_bad {K : ℕ} {α : Type*} (V : Finset α) (P : α → α → Prop)
    [DecidablePred (fun xy : α × α ↦ P xy.1 xy.2)] {j k : Fin K} (hjk : j ≠ k)
    [DecidablePred (fun f : Fin K → α ↦ ¬ P (f j) (f k))] :
    ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j) (f k))).card * V.card ^ 2 =
      ((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card * V.card ^ K := by
  classical
  let rest := Fintype.piFinset fun _ : {i : Fin K // i ≠ j ∧ i ≠ k} ↦ V
  let fwd : (Fin K → α) → (α × α) × ({i : Fin K // i ≠ j ∧ i ≠ k} → α) :=
    fun f ↦ ((f j, f k), fun i ↦ f i.1)
  let bwd : (α × α) × ({i : Fin K // i ≠ j ∧ i ≠ k} → α) → (Fin K → α) :=
    fun p i ↦ if h1 : i = j then p.1.1 else if h2 : i = k then p.1.2 else p.2 ⟨i, h1, h2⟩
  have hcard_bij :
      ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j) (f k))).card =
        (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)) ×ˢ rest).card := by
    refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset]
      exact ⟨⟨⟨hf.1 j, hf.1 k⟩, hf.2⟩, fun i ↦ hf.1 i.1⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
        Fintype.mem_piFinset] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [bwd]; split_ifs
        · exact hp.1.1.1
        · exact hp.1.1.2
        · exact hp.2 _
      · dsimp only [bwd]; simp [hjk.symm, hp.1.2]
    · intro f _
      ext i
      dsimp only [fwd, bwd]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    · intro p _
      ext1
      · dsimp only [fwd, bwd]; simp [hjk.symm]
      · ext i; dsimp only [fwd, bwd]; simp [i.2.1, i.2.2]
  have hK2 : 2 ≤ K := by omega
  have hsub_card : Fintype.card {i : Fin K // i ≠ j ∧ i ≠ k} = K - 2 := by
    have hset : (Finset.univ.filter fun i : Fin K ↦ i ≠ j ∧ i ≠ k) =
        (Finset.univ.erase j).erase k := by
      ext i; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hjk.symm, Finset.mem_univ k⟩), Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest_card : rest.card = V.card ^ (K - 2) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hsub_card]
  calc ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j) (f k))).card * V.card ^ 2
      = ((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card * rest.card * V.card ^ 2 := by
        rw [hcard_bij, Finset.card_product]
    _ = ((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card * (V.card ^ (K - 2) * V.card ^ 2) := by
        rw [hrest_card]; ring
    _ = ((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card * V.card ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hK2]

private lemma card_lt_pairs_mul_two {K : ℕ} (hK : 2 ≤ K) :
    2 * (((Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 < jk.2)).card : ℝ) ≤
      (K : ℝ) * ((K : ℝ) - 1) := by
  let pairs := (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 < jk.2)
  let swapped := pairs.image Prod.swap
  have hdisj : Disjoint pairs swapped := by
    rw [Finset.disjoint_left]
    intro jk h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨ab, hab, rfl⟩
    rw [Finset.mem_filter] at hab
    exact lt_asymm h1.2 hab.2
  have hsub : pairs ∪ swapped ⊆
      (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 ≠ jk.2) := by
    intro jk hjk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hjk with h1 | h2
    · rw [Finset.mem_filter] at h1; exact h1.2.ne
    · rw [Finset.mem_image] at h2
      rcases h2 with ⟨ab, hab, rfl⟩
      rw [Finset.mem_filter] at hab
      exact hab.2.ne.symm
  have hswap_card : swapped.card = pairs.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hoff_card :
      ((Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 ≠ jk.2)).card =
        K * (K - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K × Fin K))) (fun jk ↦ jk.1 ≠ jk.2)
    have hdiag : ((Finset.univ : Finset (Fin K × Fin K)).filter
        (fun jk ↦ ¬ jk.1 ≠ jk.2)).card = K := by
      have heq : (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ ¬ jk.1 ≠ jk.2) =
          Finset.univ.image (fun j : Fin K ↦ (j, j)) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin]
    rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
    have hmul : K * K = K * (K - 1) + K := by
      calc K * K = K * ((K - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
        _ = K * (K - 1) + K := by ring
    omega
  have hnat : 2 * pairs.card ≤ K * (K - 1) := by
    calc 2 * pairs.card = pairs.card + swapped.card := by rw [hswap_card]; ring
      _ = (pairs ∪ swapped).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ ((Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 ≠ jk.2)).card :=
          Finset.card_le_card hsub
      _ = K * (K - 1) := hoff_card
  have hcast : (2 : ℝ) * (pairs.card : ℝ) ≤ (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at hcast

private lemma piFinset_all_pair_bad_ratio {K : ℕ} (hK : 2 ≤ K) {α : Type*}
    (V : Finset α) (P : α → α → Prop) [DecidablePred (fun xy : α × α ↦ P xy.1 xy.2)]
    [DecidablePred (fun f : Fin K → α ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))]
    (hV : 0 < V.card) {c : ℝ}
    (hc : (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) / ((V.card : ℝ) ^ 2) ≤ c) :
    (((Fintype.piFinset fun _ : Fin K ↦ V).filter
        (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))).card : ℝ) / ((V.card : ℝ) ^ K) ≤
      (K : ℝ) * ((K : ℝ) - 1) / 2 * c := by
  classical
  set VK := Fintype.piFinset fun _ : Fin K ↦ V
  set pairs := (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 < jk.2)
  have hsub : VK.filter (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k)) ⊆
      pairs.biUnion (fun jk ↦ VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hnot := hf.2
    push Not at hnot
    rcases hnot with ⟨j, k, hjk, hP⟩
    exact Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩,
      Finset.mem_filter.mpr ⟨hf.1, hP⟩⟩
  have hcard_nat :
      (VK.filter (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))).card ≤
        ∑ jk ∈ pairs, (VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ jk ∈ pairs,
      ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ) / ((V.card : ℝ) ^ K) ≤ c := by
    intro jk hjk
    rw [Finset.mem_filter] at hjk
    have hVR2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
      positivity
    have hVKR : (0 : ℝ) < (V.card : ℝ) ^ K := by
      have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
      positivity
    have hce : ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ) * (V.card : ℝ) ^ 2 =
        (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) * (V.card : ℝ) ^ K := by
      exact_mod_cast card_piFinset_pair_bad V P hjk.2.ne
    calc ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ) / ((V.card : ℝ) ^ K)
        = (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) / ((V.card : ℝ) ^ 2) := by
          rw [div_eq_div_iff hVKR.ne' hVR2.ne']; exact hce
      _ ≤ c := by convert hc using 2
  have hcardR :
      ((VK.filter (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))).card : ℝ) ≤
        ∑ jk ∈ pairs, ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hVKR : (0 : ℝ) < (V.card : ℝ) ^ K := by
    have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
    positivity
  have hc_nonneg : 0 ≤ c := by
    have h0 : 0 ≤
        (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) / ((V.card : ℝ) ^ 2) := by
      positivity
    have hc' : (((V ×ˢ V).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) / ((V.card : ℝ) ^ 2) ≤ c := by
      convert hc using 2
    exact h0.trans hc'
  have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    linarith [card_lt_pairs_mul_two hK]
  have hgoal :
      ((VK.filter (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))).card : ℝ) /
          ((V.card : ℝ) ^ K) ≤
        (K : ℝ) * ((K : ℝ) - 1) / 2 * c := by
    calc ((VK.filter (fun f ↦ ¬ ∀ j k : Fin K, j < k → P (f j) (f k))).card : ℝ) /
            ((V.card : ℝ) ^ K)
        ≤ (∑ jk ∈ pairs, ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ)) /
            ((V.card : ℝ) ^ K) := div_le_div_of_nonneg_right hcardR hVKR.le
      _ = ∑ jk ∈ pairs, ((VK.filter (fun f ↦ ¬ P (f jk.1) (f jk.2))).card : ℝ) /
            ((V.card : ℝ) ^ K) := Finset.sum_div _ _ _
      _ ≤ ∑ _jk ∈ pairs, c := Finset.sum_le_sum hterm
      _ = (pairs.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2) * c := mul_le_mul_of_nonneg_right hpairs_le hc_nonneg
  convert hgoal using 2

/-! ### Bounds on $A_{p, N}(\mathcal{V}, \mathcal{V})$ and vertex-to-vertex concentration -/

/-- Uniform bounds on the average squared normalized distance between two vertices of
$\mathcal{V}(p, N)$: for any odd prime $p$ and integer $N \ge 1$,
$\frac{5}{18} \le A_{p, N}(\mathcal{V}, \mathcal{V}) \le 1$. -/
theorem avgSqDistVertices_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N) :
    5 / 18 ≤ avgSqDistVertices hp N ∧ avgSqDistVertices hp N ≤ 1 := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hodd
  have h59 := inv_sub_sq_bound hp3
  rw [avgSqDistVertices_eq hp hN]
  have h1 : 0 ≤ 1 / (p : ℝ) := by positivity
  have h2 : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma bad_normalizedDist_vertices_ratio_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        ¬ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤ r)).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
      9 / (10 * ((p : ℝ) - 1) * r ^ 2) := by
  have hodd : Odd p := three_le_prime_odd hp hp3
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hV2_pos : (0 : ℝ) < ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    positivity
  obtain ⟨hA, _⟩ := avgSqDistVertices_bounds hp hodd hN
  have hA_pos : 0 < avgSqDistVertices hp N := by linarith
  have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hM : ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).card : ℝ)⁻¹ *
      ∑ β ∈ cyclotomicVertices p N ×ˢ cyclotomicVertices p N,
        ((normalizedDist hp N β.1 β.2) ^ 2 - avgSqDistVertices hp N) ^ 2 ≤
      1 / (4 * ((p : ℝ) - 1)) := by
    have hsum_eq :
        ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).card : ℝ)⁻¹ *
          ∑ β ∈ cyclotomicVertices p N ×ˢ cyclotomicVertices p N,
            ((normalizedDist hp N β.1 β.2) ^ 2 - avgSqDistVertices hp N) ^ 2 =
          secondMomentVertices hp N := by
      rw [secondMomentVertices_def, Finset.card_product, Nat.cast_mul, ← sq, Finset.sum_product]
    rw [hsum_eq, secondMomentVertices_eq hp hN]
    have hle1 : 1 - 1 / (p : ℝ) ^ 2 - 4 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4 ≤ 1 := by
      have h1 : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
      have h2 : 0 ≤ 4 / (p : ℝ) ^ 3 := by positivity
      have h3 : 0 ≤ 3 / (p : ℝ) ^ 4 := by positivity
      linarith
    calc (1 / (4 * ((p : ℝ) - 1))) *
          (1 - 1 / (p : ℝ) ^ 2 - 4 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4)
        ≤ (1 / (4 * ((p : ℝ) - 1))) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = 1 / (4 * ((p : ℝ) - 1)) := mul_one _
  have hcheb := chebyshev_sq_filter_bound (cyclotomicVertices p N ×ˢ cyclotomicVertices p N)
    (fun β ↦ normalizedDist hp N β.1 β.2) (avgSqDistVertices hp N) r
    (1 / (4 * ((p : ℝ) - 1))) hV2_pos hA_pos hr (fun β _ ↦ normalizedDist_nonneg hp N β.1 β.2) hM
  rw [Finset.card_product, Nat.cast_mul, ← sq] at hcheb
  have hden : (5 / 18 : ℝ) * r ^ 2 ≤ avgSqDistVertices hp N * r ^ 2 :=
    mul_le_mul_of_nonneg_right hA (sq_nonneg r)
  have hden_pos : 0 < (5 / 18 : ℝ) * r ^ 2 := by positivity
  calc (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤ r)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2)
      ≤ (1 / (4 * ((p : ℝ) - 1))) / (avgSqDistVertices hp N * r ^ 2) := hcheb
    _ ≤ (1 / (4 * ((p : ℝ) - 1))) / ((5 / 18 : ℝ) * r ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = 9 / (10 * ((p : ℝ) - 1) * r ^ 2) := by
        field_simp [hp1_pos.ne', hr.ne']
        ring

/-- Concentration of vertex-to-vertex normalized distances around
$\sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})}$: for any $\eta \in (0, 1/2)$, $N \ge 1$, and odd
prime $p$, at least a $1 - 2 / p^{1 - 2\eta}$ proportion of pairs
$(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ satisfy
$\sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})} - 1 / p^\eta \le \mathfrak{d}_{p, N}(\beta_1, \beta_2)
\le \sqrt{A_{p, N}(\mathcal{V}, \mathcal{V})} + 1 / p^\eta$. -/
theorem card_filter_normalizedDist_vertices_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    1 - 2 / (p : ℝ) ^ (1 - 2 * η) ≤
      (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        Real.sqrt (avgSqDistVertices hp N) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N β.1 β.2 ∧
          normalizedDist hp N β.1 β.2 ≤
            Real.sqrt (avgSqDistVertices hp N) + 1 / (p : ℝ) ^ η)).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hodd
  have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hV2_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hprod_card :
      ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).card : ℝ) =
        ((cyclotomicVertices p N).card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, ← sq]
  obtain ⟨hr_pos, hpow_pos, hr_eq⟩ := rpow_inv_sq_mul hp hη0 hη1
  have hbad := bad_normalizedDist_vertices_ratio_le hp hp3 hN hr_pos
  have hbad2 :
      (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤
            1 / (p : ℝ) ^ η)).card : ℝ) /
          (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).card : ℝ)) ≤
        2 / (p : ℝ) ^ (1 - 2 * η) := by
    rw [hprod_card]
    calc _ ≤ 9 / (10 * ((p : ℝ) - 1) * (1 / (p : ℝ) ^ η) ^ 2) := hbad
      _ ≤ 2 / (p : ℝ) ^ (1 - 2 * η) := by
          rw [div_le_div_iff₀ (by positivity) hpow_pos, ← hr_eq]
          nlinarith [sq_pos_of_pos hr_pos]
  have hcomp := filter_complement_ratio (cyclotomicVertices p N ×ˢ cyclotomicVertices p N)
    (fun β ↦ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤ 1 / (p : ℝ) ^ η)
    (by rw [hprod_card]; exact hV2_pos) hbad2
  rw [hprod_card] at hcomp
  have heq :
      (cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤ 1 / (p : ℝ) ^ η) =
      (cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        Real.sqrt (avgSqDistVertices hp N) - 1 / (p : ℝ) ^ η ≤ normalizedDist hp N β.1 β.2 ∧
          normalizedDist hp N β.1 β.2 ≤
            Real.sqrt (avgSqDistVertices hp N) + 1 / (p : ℝ) ^ η) := by
    ext β
    simp only [Finset.mem_filter, abs_sub_le_iff]
    constructor <;> rintro ⟨hβ, h1, h2⟩ <;> exact ⟨hβ, by linarith, by linarith⟩
  rw [← heq]
  exact hcomp

/-! ### Super-regularity of $K$-polytopes in $\mathcal{V}(p, N)$ -/

/-- Explicit quantitative super-regularity of $K$-polytopes in $\mathcal{V}(p, N)$ with constants
$C_5 = 3 / 4$ and $C_6 = 4$: for any prime $p \ge 3$, integers $N \ge 1$ and $K \ge 2$, and real
$1 < T \le \frac{3}{4} p$, at least a $1 - 4 K (K - 1) T^2 / p$ proportion of $K$-tuples
$(\beta_1, \dots, \beta_K) \in \mathcal{V}(p, N)^K$ satisfy
$|\mathfrak{d}_{p, N}(\beta_j, \beta_k) - 1 / \sqrt{2}| \le 1 / T$ for all $j < k$. -/
theorem almost_all_polytopes_superRegular_inv_explicit {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {N : ℕ} (hN : 1 ≤ N) {K : ℕ} (hK : 2 ≤ K) {T : ℝ} (hT1 : 1 < T)
    (hT5 : T ≤ (3 / 4 : ℝ) * (p : ℝ)) :
    1 - 4 * (K : ℝ) * ((K : ℝ) - 1) * T ^ 2 / (p : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N).filter (fun β ↦
        ∀ j k : Fin K, j < k →
          |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / T)).card : ℝ) /
        (((cyclotomicVertices p N).card : ℝ) ^ K) := by
  classical
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hr_pos : 0 < 1 / (2 * T) := by positivity
  have hodd : Odd p := three_le_prime_odd hp hp3
  have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  obtain ⟨hA, _⟩ := avgSqDistVertices_bounds hp hodd hN
  have hA_sqrt_gt : 1 / 2 < Real.sqrt (avgSqDistVertices hp N) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs2_gt : 1 / 2 < 1 / Real.sqrt 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) hs2_pos]
    have hs2_lt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsum_gt : 1 ≤ 1 / Real.sqrt 2 + Real.sqrt (avgSqDistVertices hp N) := by linarith
  have hdiff_sqrt : |Real.sqrt (avgSqDistVertices hp N) - 1 / Real.sqrt 2| ≤ 1 / (2 * T) := by
    have hsum_nn : 0 ≤ 1 / Real.sqrt 2 + Real.sqrt (avgSqDistVertices hp N) := by linarith
    have hfac : |Real.sqrt (avgSqDistVertices hp N) - 1 / Real.sqrt 2| *
        (1 / Real.sqrt 2 + Real.sqrt (avgSqDistVertices hp N)) =
        |avgSqDistVertices hp N - 1 / 2| := by
      rw [← abs_of_nonneg hsum_nn, ← abs_mul]
      congr 1
      have hsA := Real.sq_sqrt (by linarith : 0 ≤ avgSqDistVertices hp N)
      have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hA_diff : |avgSqDistVertices hp N - 1 / 2| ≤ 2 / (3 * (p : ℝ)) := by
      rw [avgSqDistVertices_eq hp hN]
      have hid : (1 / 2 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) - 1 / 2 =
          -(1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) := by ring
      have hterm_nn : 0 ≤ 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2) := by positivity
      rw [hid, abs_neg, abs_of_nonneg hterm_nn]
      have hcomb : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2) =
          ((p : ℝ) + 1) / (2 * (p : ℝ) ^ 2) := by
        field_simp [hp_pos.ne']
      rw [hcomb, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : |Real.sqrt (avgSqDistVertices hp N) - 1 / Real.sqrt 2| ≤
        |avgSqDistVertices hp N - 1 / 2| := by
      calc |Real.sqrt (avgSqDistVertices hp N) - 1 / Real.sqrt 2|
          ≤ |Real.sqrt (avgSqDistVertices hp N) - 1 / Real.sqrt 2| *
              (1 / Real.sqrt 2 + Real.sqrt (avgSqDistVertices hp N)) :=
            le_mul_of_one_le_right (abs_nonneg _) hsum_gt
        _ = |avgSqDistVertices hp N - 1 / 2| := hfac
    have h2 : 2 / (3 * (p : ℝ)) ≤ 1 / (2 * T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h1.trans (hA_diff.trans h2)
  have hbad_pair := bad_normalizedDist_vertices_ratio_le hp hp3 hN hr_pos
  have hbad_inv_sqrt2 :
      (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ 1 / T)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
        8 * T ^ 2 / (p : ℝ) := by
    have hsub :
        (cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ 1 / T) ⊆
        (cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤
            1 / (2 * T)) := by
      intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨hβ.1, fun hle ↦ hβ.2 ?_⟩
      have htri := abs_sub_le (normalizedDist hp N β.1 β.2)
        (Real.sqrt (avgSqDistVertices hp N)) (1 / Real.sqrt 2)
      have hsum_t : 1 / (2 * T) + 1 / (2 * T) = 1 / T := by
        field_simp [hT_pos.ne']
        ring
      linarith
    have hcard_le :
        (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ 1 / T)).card : ℝ) /
            (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
          (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
            ¬ |normalizedDist hp N β.1 β.2 - Real.sqrt (avgSqDistVertices hp N)| ≤
              1 / (2 * T))).card : ℝ) /
            (((cyclotomicVertices p N).card : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hbound_8 : 9 / (10 * ((p : ℝ) - 1) * (1 / (2 * T)) ^ 2) ≤ 8 * T ^ 2 / (p : ℝ) := by
      have hid : 9 / (10 * ((p : ℝ) - 1) * (1 / (2 * T)) ^ 2) =
          18 * T ^ 2 / (5 * ((p : ℝ) - 1)) := by
        field_simp [hp1_pos.ne', hT_pos.ne']
        ring
      rw [hid, div_le_div_iff₀ (by positivity) hp_pos]
      nlinarith [sq_pos_of_pos hT_pos]
    exact hcard_le.trans (hbad_pair.trans hbound_8)
  have hV_card_pos : 0 < (cyclotomicVertices p N).card := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hV_K_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) ^ K := by
    rw [card_cyclotomicVertices hp hN]; positivity
  set VK := Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N
  have hVK_card : (VK.card : ℝ) = ((cyclotomicVertices p N).card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hunion := piFinset_all_pair_bad_ratio hK (cyclotomicVertices p N)
    (fun x y ↦ |normalizedDist hp N x y - 1 / Real.sqrt 2| ≤ 1 / T) hV_card_pos
    (by convert hbad_inv_sqrt2 using 2)
  have hunion' :
      ((VK.filter (fun β ↦ ¬ ∀ j k : Fin K, j < k →
          |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / T)).card : ℝ) /
          (VK.card : ℝ) ≤
        4 * (K : ℝ) * ((K : ℝ) - 1) * T ^ 2 / (p : ℝ) := by
    rw [hVK_card]
    calc _ ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * (8 * T ^ 2 / (p : ℝ)) := hunion
      _ = 4 * (K : ℝ) * ((K : ℝ) - 1) * T ^ 2 / (p : ℝ) := by ring
  have hcomp := filter_complement_ratio VK
    (fun β ↦ ∀ j k : Fin K, j < k →
      |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / T)
    (by rw [hVK_card]; exact hV_K_pos) hunion'
  rw [hVK_card] at hcomp
  convert hcomp using 2

/-- Quantitative super-regularity of $K$-polytopes in $\mathcal{V}(p, N)$: there exist absolute
positive constants $C_5, C_6$ such that for any prime $p \ge 3$, integers $N \ge 1$ and $K \ge 2$,
and real $1 < T \le C_5 p$, at least a $1 - C_6 K (K - 1) T^2 / p$ proportion of $K$-tuples
$(\beta_1, \dots, \beta_K) \in \mathcal{V}(p, N)^K$ satisfy
$|\mathfrak{d}_{p, N}(\beta_j, \beta_k) - 1 / \sqrt{2}| \le 1 / T$ for all $j < k$. -/
theorem almost_all_polytopes_superRegular_inv :
    ∃ C₅ C₆ : ℝ, 0 < C₅ ∧ 0 < C₆ ∧
      ∀ {p : ℕ} (hp : p.Prime), 3 ≤ p → ∀ {N : ℕ}, 1 ≤ N → ∀ {K : ℕ}, 2 ≤ K →
        ∀ {T : ℝ}, 1 < T → T ≤ C₅ * (p : ℝ) →
          1 - C₆ * (K : ℝ) * ((K : ℝ) - 1) * T ^ 2 / (p : ℝ) ≤
            (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N).filter (fun β ↦
              ∀ j k : Fin K, j < k →
                |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / T)).card : ℝ) /
              (((cyclotomicVertices p N).card : ℝ) ^ K) :=
  ⟨3 / 4, 4, by norm_num, by norm_num,
    fun {_p} hp hp3 {_N} hN {_K} hK {_T} hT1 hT5 ↦
      almost_all_polytopes_superRegular_inv_explicit hp hp3 hN hK hT1 hT5⟩

/-- There exist absolute positive constants $C_1, C_2$ such that for all $\varepsilon \in (0, 1)$,
all integers $N \ge 1$, and all primes $p > C_1 / \varepsilon$, the proportion of pairs
$(\beta_1, \beta_2) \in \mathcal{V}(p, N)^2$ with
$|\mathfrak{d}_{p, N}(\beta_1, \beta_2) - 1 / \sqrt{2}| \ge \varepsilon$ is at most
$C_2 / (\varepsilon^2 p)$. -/
theorem prop_bad_vertex_pairs_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℕ} (hp : p.Prime),
        C₁ / ε < (p : ℝ) →
          (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
            ε ≤ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2|)).card : ℝ) /
            (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
            C₂ / (ε ^ 2 * (p : ℝ)) := by
  classical
  obtain ⟨C₅, C₆, hC₅, hC₆, hKVV⟩ := almost_all_polytopes_superRegular_inv
  refine ⟨max 3 (2 / C₅), 8 * C₆, by positivity, by positivity,
    fun {ε} hε0 hε1 {N} hN {p} hp hp_gt ↦ ?_⟩
  have hC1_ge3 : 3 ≤ max 3 (2 / C₅) := le_max_left _ _
  have hC1_ge2 : 2 / C₅ ≤ max 3 (2 / C₅) := le_max_right _ _
  have hp3 : 3 ≤ p := by
    have h3 : (3 : ℝ) < (p : ℝ) := by
      calc (3 : ℝ) = 3 / 1 := by ring
        _ ≤ 3 / ε := div_le_div_of_nonneg_left (by norm_num) hε0 hε1.le
        _ ≤ max 3 (2 / C₅) / ε := div_le_div_of_nonneg_right hC1_ge3 hε0.le
        _ < (p : ℝ) := hp_gt
    exact_mod_cast h3.le
  have hT1 : 1 < 2 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hT5 : 2 / ε ≤ C₅ * (p : ℝ) := by
    have h2 : (2 / C₅) / ε < (p : ℝ) :=
      (div_le_div_of_nonneg_right hC1_ge2 hε0.le).trans_lt hp_gt
    have h2a : 2 / C₅ < (p : ℝ) * ε := (div_lt_iff₀ hε0).mp h2
    have h2b : 2 < (p : ℝ) * ε * C₅ := (div_lt_iff₀ hC₅).mp h2a
    exact ((div_lt_iff₀ hε0).mpr (by linarith)).le
  have hKVV2 := hKVV hp hp3 hN (K := 2) le_rfl hT1 hT5
  have hV2_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  let e : (Fin 2 → cyclotomicSubfield p) ≃ cyclotomicSubfield p × cyclotomicSubfield p :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun xy i ↦ if i = 0 then xy.1 else xy.2
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun xy ↦ by ext <;> rfl }
  have hbij :
      ((Fintype.piFinset fun _ : Fin 2 ↦ cyclotomicVertices p N).filter (fun β ↦
        ∀ j k : Fin 2, j < k →
          |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / (2 / ε))).card =
      ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card := by
    refine Finset.card_nbij' e e.symm ?_ ?_ (fun f _ ↦ e.left_inv f) (fun x _ ↦ e.right_inv x)
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hf.1 0, hf.1 1⟩, ?_⟩
      simpa [e, one_div_div] using hf.2 0 1 (by decide)
    · intro xy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxy
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ by fin_cases i <;> [exact hxy.1.1; exact hxy.1.2], fun j k hjk ↦ ?_⟩
      fin_cases j <;> fin_cases k
      · exact False.elim (lt_irrefl _ hjk)
      · simpa [e, one_div_div] using hxy.2
      · exact False.elim (by cases hjk)
      · exact False.elim (lt_irrefl _ hjk)
  have hKVV2' :
      1 - C₆ * (2 : ℝ) * ((2 : ℝ) - 1) * (2 / ε) ^ 2 / (p : ℝ) ≤
        (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
    refine hKVV2.trans_eq ?_
    congr 1
    convert congrArg (Nat.cast : ℕ → ℝ) hbij using 2
  have hbad_le :
      ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        ε ≤ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2|)).card ≤
      ((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card := by
    refine Finset.card_le_card fun β hβ ↦ ?_
    rw [Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, by linarith⟩
  have hcomp_eq :
      (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) =
        1 - (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) := by
    have hadd :
        (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) +
        (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) =
        ((cyclotomicVertices p N).card : ℝ) ^ 2 := by
      have hnat := Finset.card_filter_add_card_filter_not
        (s := cyclotomicVertices p N ×ˢ cyclotomicVertices p N)
        (fun β ↦ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)
      rw [Finset.card_product, ← sq] at hnat
      exact_mod_cast hnat
    rw [eq_sub_iff_add_eq, add_comm, ← add_div, hadd, div_self hV2_pos.ne']
  have hratio_le :
      (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
        ε ≤ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2|)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
        C₆ * (2 : ℝ) * ((2 : ℝ) - 1) * (2 / ε) ^ 2 / (p : ℝ) := by
    have h1 :
        (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          ε ≤ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2|)).card : ℝ) /
            (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
          (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
            ¬ |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) /
            (((cyclotomicVertices p N).card : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbad_le) hV2_pos.le
    have h2 :
        1 - (((cyclotomicVertices p N ×ˢ cyclotomicVertices p N).filter (fun β ↦
          |normalizedDist hp N β.1 β.2 - 1 / Real.sqrt 2| ≤ ε / 2)).card : ℝ) /
          (((cyclotomicVertices p N).card : ℝ) ^ 2) ≤
        C₆ * (2 : ℝ) * ((2 : ℝ) - 1) * (2 / ε) ^ 2 / (p : ℝ) := by
      linarith [hKVV2']
    have h3 := (h1.trans_eq hcomp_eq).trans h2
    convert h3 using 2
  have hid : C₆ * (2 : ℝ) * ((2 : ℝ) - 1) * (2 / ε) ^ 2 / (p : ℝ) =
      8 * C₆ / (ε ^ 2 * (p : ℝ)) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    field_simp [hε0.ne', hp_pos.ne']
    ring
  exact hratio_le.trans_eq hid

/-- Quantitative super-regularity of $K$-polytopes in terms of $\varepsilon \in (0, 1)$: there
exist absolute positive constants $C_1, C_2$ such that for any $\varepsilon \in (0, 1)$, all
integers $N \ge 1$ and $K \ge 2$, and all primes $p > C_1 / \varepsilon$, at least a
$1 - C_2 K^2 / (\varepsilon^2 p)$ proportion of $K$-tuples in $\mathcal{V}(p, N)^K$ have all
pairwise normalized distances within $\varepsilon$ of $1 / \sqrt{2}$. -/
theorem prop_good_polytopes_ge :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {N : ℕ}, 1 ≤ N → ∀ {K : ℕ}, 2 ≤ K →
        ∀ {p : ℕ} (hp : p.Prime), C₁ / ε < (p : ℝ) →
          1 - C₂ * (K : ℝ) ^ 2 / (ε ^ 2 * (p : ℝ)) ≤
            (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N).filter (fun β ↦
              ∀ j k : Fin K, j < k →
                |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε)).card : ℝ) /
              (((cyclotomicVertices p N).card : ℝ) ^ K) := by
  obtain ⟨C₅, C₆, hC₅, hC₆, hKVV⟩ := almost_all_polytopes_superRegular_inv
  refine ⟨max 3 (1 / C₅), C₆, by positivity, hC₆,
    fun {ε} hε0 hε1 {N} hN {K} hK {p} hp hp_gt ↦ ?_⟩
  have hC1_ge3 : 3 ≤ max 3 (1 / C₅) := le_max_left _ _
  have hC1_ge1 : 1 / C₅ ≤ max 3 (1 / C₅) := le_max_right _ _
  have hp3 : 3 ≤ p := by
    have h3 : (3 : ℝ) < (p : ℝ) := by
      calc (3 : ℝ) = 3 / 1 := by ring
        _ ≤ 3 / ε := div_le_div_of_nonneg_left (by norm_num) hε0 hε1.le
        _ ≤ max 3 (1 / C₅) / ε := div_le_div_of_nonneg_right hC1_ge3 hε0.le
        _ < (p : ℝ) := hp_gt
    exact_mod_cast h3.le
  have hT1 : 1 < 1 / ε := one_lt_one_div hε0 hε1
  have hT5 : 1 / ε ≤ C₅ * (p : ℝ) := by
    have h2 : (1 / C₅) / ε < (p : ℝ) :=
      (div_le_div_of_nonneg_right hC1_ge1 hε0.le).trans_lt hp_gt
    have h2a : 1 / C₅ < (p : ℝ) * ε := (div_lt_iff₀ hε0).mp h2
    have h2b : 1 < (p : ℝ) * ε * C₅ := (div_lt_iff₀ hC₅).mp h2a
    exact ((div_lt_iff₀ hε0).mpr (by linarith)).le
  have hKVV_p := hKVV hp hp3 hN hK hT1 hT5
  have h1div : (1 : ℝ) / (1 / ε) = ε := one_div_one_div ε
  simp_rw [h1div] at hKVV_p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hmono :
      C₆ * (K : ℝ) * ((K : ℝ) - 1) * (1 / ε) ^ 2 / (p : ℝ) ≤
        C₆ * (K : ℝ) ^ 2 / (ε ^ 2 * (p : ℝ)) := by
    have hid : C₆ * (K : ℝ) * ((K : ℝ) - 1) * (1 / ε) ^ 2 / (p : ℝ) =
        C₆ * (K : ℝ) * ((K : ℝ) - 1) / (ε ^ 2 * (p : ℝ)) := by
      field_simp [hε0.ne', hp_pos.ne']
    rw [hid]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
    nlinarith [hC₆]
  linarith

end Papers.arxiv_2410_14473
