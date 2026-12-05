module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.AlternatingOracleBounds
public import Papers.arxiv_2410_01760.BlindOracleBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Upper Bound for `AlternatingOracle` (`Lemma_LongChain`, `Lemma_MainResult`,
`Theorem_MainResult`)

This module completes the main competitive-ratio proof of Skachkov, Ponomaryov, Dorn, and Demin
(*Learning-Augmented Online Caching: New Upper Bounds*, arXiv:2410.01760):

* **Lemma 7.1 (`Lemma_LongChain`, `main.tex:716–721`)**: For any divisible monochromatic chain
  `(b₀, …, b_{6m-1})` of length `d = 6m` in an eviction graph of `AlternatingOracle` with at most
  `ψ` short triples (`L_i ≤ k / 10`) in either the left or right half,
  `∑ i, η(b_i) ≥ (d / 6 - ψ)² · k / 20`.
* **Lemma 7.3 (`Lemma_MainResult`, `main.tex:799–805`)**: For `k ≥ 10`, there exists a universal
  constant `c > 0` (`mainResultConst := 40 * chernoffTheta (1/10) (1/8)`) such that
  `E[OBJ_B] ≤ max (230 · OPT + 60 · √(60 · η · OPT / k)) c`.
* **Theorem 5.1 (`Theorem_MainResult`, `main.tex:310–312`)**: For ALL `k ≥ 1`, with zero additive
  constant, there exist explicit universal constants `C₁, C₂ > 0` such that
  `E[OBJ_B] ≤ C₁ · OPT + C₂ · √(η · OPT / k)` (and equivalently, for every nonempty sequence,
  `E[OBJ_B] / OPT ≤ C · (1 + √(η / (k · OPT)))`).

## Main definitions

* `Papers.arxiv_2410_01760.evictTime`, `Papers.arxiv_2410_01760.centralLinkLen`: eviction
  time and central-link length `L_i = ν(c_i) - t(c_i)` of a chain triple.
* `Papers.arxiv_2410_01760.IsDivisibleChain`, `Papers.arxiv_2410_01760.IsShortTriple`,
  `Papers.arxiv_2410_01760.maxShortTriples`: divisible chains of `2m` alternating triples and
  short-triple counts (`main.tex:712–715`).
* `Papers.arxiv_2410_01760.mainResultConst`: explicit universal threshold constant `c > 0`.

## Main results

* `Papers.arxiv_2410_01760.lemma_longChain`: Lemma 7.1 (`Lemma_LongChain`).
* `Papers.arxiv_2410_01760.lemma_mainResult`: Lemma 7.3 (`Lemma_MainResult`).
* `Papers.arxiv_2410_01760.theorem_mainResult` and
  `Papers.arxiv_2410_01760.theorem_mainResult_ratio`: Theorem 5.1 (`Theorem_MainResult`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2410_01760

/-! ### Divisible chains, central-link lengths, and `Lemma_LongChain` (Lemma 7.1) -/

section LongChain

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- Eviction time step of an index `c : Fin T` in `tr` (`0` if `c` is never evicted). -/
noncomputable def evictTime {σ : Fin T → α} (tr : CacheTrace k σ) (c : Fin T) : ℕ := by
  classical
  exact if h : ∃ t : Fin T, tr.evicted t = some c then (Classical.choose h).val else 0

omit [DecidableEq α] in
theorem evictTime_eq_of_evicted {σ : Fin T → α} {tr : CacheTrace k σ} {t c : Fin T}
    (hev : tr.evicted t = some c) : evictTime tr c = t.val := by
  classical
  unfold evictTime
  have hex : ∃ s : Fin T, tr.evicted s = some c := ⟨t, hev⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg Fin.val (tr.eq_of_evicted_eq_some (Classical.choose_spec hex) hev)

/-- Length `L = ν(c) - t(c)` of the central link of a triple whose middle element is `c`
(`main.tex:712`). -/
@[expose] noncomputable def centralLinkLen (σ : Fin T → α) (tr : CacheTrace k σ) (c : Fin T) : ℕ :=
  nextReq σ c - evictTime tr c

/-- A triple with middle element `c` is *short* if its central-link length satisfies `L ≤ k / 10`
(`main.tex:712`). -/
@[expose] def IsShortTriple (k : ℕ) (σ : Fin T → α) (tr : CacheTrace k σ) (c : Fin T) : Prop :=
  (centralLinkLen σ tr c : ℝ) ≤ (k : ℝ) / 10

/-- A chain `b : Fin (6 * m) → Fin T` is *divisible* (`main.tex:714`) if its `6m` elements form
an eviction chain partitioned into `2m` triples `(BlindOracle, RandomAlg, Corrector)`. -/
@[expose] def IsDivisibleChain (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    (m : ℕ) (b : Fin (6 * m) → Fin T) : Prop :=
  IsChain (alternatingOracleTrace hk σ ω q) b ∧
    ∀ hm : 0 < m, ∃ t₀ : Fin T,
      (alternatingOracleTrace hk σ ω q).evicted t₀ = some (b ⟨0, by omega⟩) ∧
      evictModeOf hk σ ω q t₀ = some .blindOracle

/-- Number of short triples in the left half (`i = 0, …, m - 1`) of a divisible chain. -/
noncomputable def leftShortCount (k : ℕ) (σ : Fin T → α) (tr : CacheTrace k σ) (m : ℕ)
    (b : Fin (6 * m) → Fin T) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦
    IsShortTriple k σ tr (b ⟨3 * i.val + 1, by omega⟩)).card

/-- Number of short triples in the right half (`i = m, …, 2m - 1`) of a divisible chain. -/
noncomputable def rightShortCount (k : ℕ) (σ : Fin T → α) (tr : CacheTrace k σ) (m : ℕ)
    (b : Fin (6 * m) → Fin T) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦
    IsShortTriple k σ tr (b ⟨3 * (m + i.val) + 1, by omega⟩)).card

/-- Maximum number `ψ` of short triples in either the left or right group of a divisible chain
(`main.tex:717`). -/
@[expose] noncomputable def maxShortTriples (k : ℕ) (σ : Fin T → α) (tr : CacheTrace k σ) (m : ℕ)
    (b : Fin (6 * m) → Fin T) : ℕ :=
  max (leftShortCount k σ tr m b) (rightShortCount k σ tr m b)

/-- Every element in a chain of length `d ≥ 2` is evicted at a unique time step, and eviction times
increase strictly along the chain. -/
private theorem chain_evicted_and_mono {σ : Fin T → α} {tr : CacheTrace k σ} {d : ℕ}
    {b : Fin d → Fin T} (hchain : IsChain tr b) (hd : 2 ≤ d) :
    (∀ r : Fin d, ∃ t : Fin T, tr.evicted t = some (b r)) ∧
    (∀ (r : ℕ) (hr : r + 1 < d), evictTime tr (b ⟨r, by omega⟩) <
      nextReq σ (b ⟨r, by omega⟩) ∧
      nextReq σ (b ⟨r, by omega⟩) = evictTime tr (b ⟨r + 1, hr⟩)) := by
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hr : r.val + 1 < d
    · obtain ⟨⟨t₁, h1⟩, _⟩ := hchain r.val hr
      exact ⟨t₁, h1⟩
    · obtain ⟨_, ⟨hν, h2⟩⟩ := hchain (r.val - 1) (by omega)
      have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin d) = r := by apply Fin.ext; dsimp only; omega
      exact ⟨⟨nextReq σ (b ⟨r.val - 1, by omega⟩), hν⟩, heq ▸ h2⟩
  · obtain ⟨⟨t₁, h1⟩, ⟨hν, h2⟩⟩ := hchain r hr
    rw [evictTime_eq_of_evicted h1, evictTime_eq_of_evicted h2]
    exact ⟨tr.lt_nextReq_of_evicted h1, rfl⟩

/-- Strict monotonicity of `evictTime tr (b ·)` along any chain of length `d ≥ 2`. -/
private theorem chain_evictTime_strictMono {σ : Fin T → α} {tr : CacheTrace k σ} {d : ℕ}
    {b : Fin d → Fin T} (hchain : IsChain tr b) (hd : 2 ≤ d) :
    StrictMono fun r : Fin d ↦ evictTime tr (b r) := by
  have hmono := (chain_evicted_and_mono hchain hd).2
  have hsucc : ∀ (i : ℕ) (hi : i + 1 < d),
      evictTime tr (b ⟨i, by omega⟩) < evictTime tr (b ⟨i + 1, hi⟩) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hmono i hi
    omega
  intro r₁ r₂ hlt
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
  induction s generalizing r₂ with
  | zero =>
    have hr₂ : r₂ = ⟨r₁.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [hr₂]
    exact hsucc r₁.val (by omega)
  | succ s ih =>
    let rm : Fin d := ⟨r₁.val + 1 + s, by omega⟩
    have hrm_val : rm.val = r₁.val + 1 + s := rfl
    have h1 : evictTime tr (b r₁) < evictTime tr (b rm) :=
      ih (Fin.lt_def.mpr (by omega)) (by omega)
    have hr₂ : r₂ = ⟨rm.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [hr₂]
    exact lt_trans h1 (hsucc rm.val (by omega))

/-- Mode periodicity along a divisible chain: index `r` has mode `.blindOracle`, `.randomAlg`, or
`.corrector` according to `r.val % 3`. -/
private theorem divisibleChain_mode (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) {m : ℕ} {b : Fin (6 * m) → Fin T}
    (hdiv : IsDivisibleChain hk σ ω q m b) :
    ∀ r : Fin (6 * m), ∃ t : Fin T,
      (alternatingOracleTrace hk σ ω q).evicted t = some (b r) ∧
      evictModeOf hk σ ω q t = some (match r.val % 3 with
        | 0 => .blindOracle
        | 1 => .randomAlg
        | _ => .corrector) := by
  intro r
  have hm : 0 < m := by have := r.isLt; omega
  obtain ⟨rval, hrlt⟩ := r
  induction rval with
  | zero =>
    obtain ⟨t₀, hev₀, hm₀⟩ := hdiv.2 hm
    exact ⟨t₀, hev₀, hm₀⟩
  | succ n ih =>
    obtain ⟨t₁, hev₁, hm₁⟩ := ih (by omega)
    obtain ⟨⟨t₁', hev₁'⟩, ⟨hν, hev₂⟩⟩ := hdiv.1 n hrlt
    have ht_eq : t₁' = t₁ :=
      (alternatingOracleTrace hk σ ω q).eq_of_evicted_eq_some hev₁' hev₁
    subst ht_eq
    have hm₂ := triggers_evictMode_next hk σ ω q hev₁ hev₂ rfl hm₁
    refine ⟨⟨nextReq σ (b ⟨n, by omega⟩), hν⟩, hev₂, ?_⟩
    rw [hm₂]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have h' : (n + 1) % 3 = 1 := by omega
      simp [h, h']
    · have h' : (n + 1) % 3 = 2 := by omega
      simp [h, h']
    · have h' : (n + 1) % 3 = 0 := by omega
      simp [h, h']

/-- Weighted-index lower bound: for any subset `G ⊆ Fin m`,
`2 * ∑ j ∈ G, (j.val + 1) ≥ G.card * (G.card + 1)`. -/
private theorem two_mul_sum_succ_ge_card_mul_succ {m : ℕ} (G : Finset (Fin m)) :
    G.card * (G.card + 1) ≤ 2 * ∑ j ∈ G, (j.val + 1) := by
  let e := G.orderEmbOfFin rfl
  have he_ge : ∀ r : Fin G.card, r.val ≤ (e r).val := by
    intro ⟨rv, hrv⟩
    induction rv with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h1 : n ≤ (e ⟨n, by omega⟩).val := ih (by omega)
      have h2 : e ⟨n, by omega⟩ < e ⟨n + 1, hrv⟩ :=
        e.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
      have h3 : (e ⟨n, by omega⟩).val < (e ⟨n + 1, hrv⟩).val := Fin.lt_def.mp h2
      dsimp only
      omega
  have hsum_eq : ∑ j ∈ G, (j.val + 1) = ∑ r : Fin G.card, ((e r).val + 1) := by
    refine (Finset.sum_nbij (fun r : Fin G.card ↦ e r)
      (fun r _ ↦ Finset.orderEmbOfFin_mem G rfl r)
      (fun r₁ _ r₂ _ h ↦ e.injective h)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hrange := Finset.range_orderEmbOfFin G rfl
    have hmem : j ∈ Set.range e := hrange.symm ▸ hj
    obtain ⟨r, rfl⟩ := hmem
    exact ⟨r, Finset.mem_univ _, rfl⟩
  have hsum_ge : ∑ r : Fin G.card, (r.val + 1) ≤ ∑ r : Fin G.card, ((e r).val + 1) :=
    Finset.sum_le_sum fun r _ ↦ Nat.add_le_add_right (he_ge r) 1
  have htri : ∀ s : ℕ, 2 * ∑ r : Fin s, (r.val + 1) = s * (s + 1) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, mul_add]
      rw [ih]
      ring
  have htri_G := htri G.card
  omega

/-- Telescoping upper bound on a sum of disjoint subinterval lengths along a monotone sequence. -/
private theorem sum_sub_le_sub_of_mono {n : ℕ} (a b : ℕ → ℕ)
    (hab : ∀ j, j < n → a j ≤ b j) (hba : ∀ j, j + 1 < n → b j ≤ a (j + 1)) :
    ∀ {lo hi : ℕ}, lo < hi → hi ≤ n →
      ∑ j ∈ Finset.Ico lo hi, (b j - a j) ≤ b (hi - 1) - a lo := by
  intro lo hi hlt hhi
  have hle_all : ∀ s : ℕ, lo + s < n → a lo ≤ b (lo + s) := by
    intro s
    induction s with
    | zero => intro h; simpa using hab lo h
    | succ s ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hba (lo + s) (by omega)
      have h3 := hab (lo + s + 1) (by omega)
      rw [← Nat.add_assoc]
      omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  induction s generalizing hi with
  | zero =>
    have hhi_eq : hi = lo + 1 := by omega
    subst hhi_eq
    simp
  | succ s ih =>
    have hhi_eq : hi = (lo + 1 + s) + 1 := by omega
    have hsplit : Finset.Ico lo hi = insert (lo + 1 + s) (Finset.Ico lo (lo + 1 + s)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : lo + 1 + s ∉ Finset.Ico lo (lo + 1 + s) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hprev := ih (hi := lo + 1 + s) (by omega) (by omega) (by omega)
    have h1 := hab (lo + 1 + s) (by omega)
    have h2 : b (lo + s) ≤ a (lo + 1 + s) := by
      have := hba (lo + s) (by omega)
      have heq : lo + s + 1 = lo + 1 + s := by omega
      rwa [heq] at this
    have h3 : a lo ≤ b (lo + s) := hle_all s (by omega)
    have hidx : lo + 1 + s - 1 = lo + s := by omega
    have hidx2 : hi - 1 = lo + 1 + s := by omega
    rw [hidx] at hprev
    rw [hidx2]
    omega

/-- **Lemma 7.1 (`Lemma_LongChain`, `main.tex:716–721`)**:
Let `B` be `AlternatingOracle`, `H` an eviction graph of `B`, and `(a, b₀), …, (a, b_{6m-1})`
edges of `H` forming a divisible chain of length `d = 6m` with at most `ψ` short triples in either
the left or right half. Then `∑ r, η(b r) ≥ (d / 6 - ψ)² · k / 20`. -/
theorem lemma_longChain (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    (H : EvictionGraph (alternatingOracleTrace hk σ ω q))
    {a : Fin T} {m : ℕ} {b : Fin (6 * m) → Fin T}
    (hedges : ∀ r : Fin (6 * m), (a, b r) ∈ H.edges)
    (hdiv : IsDivisibleChain hk σ ω q m b) :
    (((6 * m : ℕ) : ℝ) / 6 -
      (maxShortTriples k σ (alternatingOracleTrace hk σ ω q) m b : ℝ)) ^ 2 * (k : ℝ) / 20 ≤
      ∑ r : Fin (6 * m), loss σ ω (b r) := by
  classical
  let tr := alternatingOracleTrace hk σ ω q
  let ψ := maxShortTriples k σ tr m b
  by_cases hm0 : m = 0
  · subst hm0
    have hψ0 : maxShortTriples k σ (alternatingOracleTrace hk σ ω q) 0 b = 0 := by
      simp [maxShortTriples, leftShortCount, rightShortCount]
    simp [hψ0]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hd : 2 ≤ 6 * m := by omega
    have hmono := chain_evictTime_strictMono hdiv.1 hd
    have hstep := (chain_evicted_and_mono hdiv.1 hd).2
    have hmodes := divisibleChain_mode hk σ ω q hdiv
    have hψ_le_m : ψ ≤ m := by
      have h1 : leftShortCount k σ tr m b ≤ m := by
        unfold leftShortCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h2 : rightShortCount k σ tr m b ≤ m := by
        unfold rightShortCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact max_le h1 h2
    -- Totalized `ℕ`-indexed central link length `L j` (`0` for `j ≥ 2m`)
    let L (j : ℕ) : ℕ :=
      if hj : j < 2 * m then centralLinkLen σ tr (b ⟨3 * j + 1, by omega⟩) else 0
    have hL_eq : ∀ (j : ℕ) (hj : j < 2 * m),
        L j = evictTime tr (b ⟨3 * j + 2, by omega⟩) -
          evictTime tr (b ⟨3 * j + 1, by omega⟩) := by
      intro j hj
      have hs := (hstep (3 * j + 1) (by omega)).2
      simp only [L, hj, ↓reduceDIte, centralLinkLen]
      rw [hs]
    have hfinish : ∀ (val : Fin m → ℕ)
        (hcard_ge : m - ψ ≤ (Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (val j : ℝ)).card),
        (((6 * m : ℕ) : ℝ) / 6 - (ψ : ℝ)) ^ 2 * (k : ℝ) / 20 ≤
          ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (val j : ℝ) := by
      intro val hcard_ge
      let G := Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (val j : ℝ)
      have hsum1 : ∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ) * ((k : ℝ) / 10) ≤
          ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (val j : ℝ) := by
        calc ∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ) * ((k : ℝ) / 10)
            ≤ ∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ) * (val j : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hlt := (Finset.mem_filter.mp hj).2
              exact mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
          _ ≤ ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (val j : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
      have htri : (G.card : ℝ) * ((G.card : ℝ) + 1) ≤ 2 * ∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ) := by
        have h := two_mul_sum_succ_ge_card_mul_succ G
        exact_mod_cast h
      have hG_ge : (m : ℝ) - (ψ : ℝ) ≤ (G.card : ℝ) := by
        have h : ((m - ψ : ℕ) : ℝ) ≤ (G.card : ℝ) := Nat.cast_le.mpr hcard_ge
        rwa [Nat.cast_sub hψ_le_m] at h
      have hnn : (0 : ℝ) ≤ (m : ℝ) - (ψ : ℝ) := by
        have : (ψ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hψ_le_m; linarith
      have hsq : ((m : ℝ) - (ψ : ℝ)) ^ 2 ≤ (G.card : ℝ) * ((G.card : ℝ) + 1) := by nlinarith
      have h6m : ((6 * m : ℕ) : ℝ) / 6 = (m : ℝ) := by push_cast; ring
      rw [h6m]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) / 10 := by positivity
      calc ((m : ℝ) - (ψ : ℝ)) ^ 2 * (k : ℝ) / 20
          = (((m : ℝ) - (ψ : ℝ)) ^ 2 / 2) * ((k : ℝ) / 10) := by ring
        _ ≤ (∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ)) * ((k : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right (by linarith) hk_nn
        _ = ∑ j ∈ G, ((j.val + 1 : ℕ) : ℝ) * ((k : ℝ) / 10) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (val j : ℝ) := hsum1
    let t_mid : ℕ := evictTime tr (b ⟨3 * (m - 1) + 2, by omega⟩)
    by_cases hcase : (t_mid : ℝ) ≤ ω a
    · -- Case 1: `t_mid ≤ ω a` — left group `BlindOracle` evictions `l_0, …, l_{m-1}`
      have hloss_l : ∀ i : Fin m,
          (∑ j ∈ Finset.Ico i.val m, (L j : ℝ)) ≤ loss σ ω (b ⟨3 * i.val, by omega⟩) := by
        intro i
        obtain ⟨tl, hevl, hml⟩ := hmodes ⟨3 * i.val, by omega⟩
        have hmod0 : (3 * i.val) % 3 = 0 := by omega
        simp only [hmod0] at hml
        obtain ⟨t', hev', ha_mem, _⟩ := H.edge_valid (a, b ⟨3 * i.val, by omega⟩)
          (hedges ⟨3 * i.val, by omega⟩)
        have hteq : t' = tl := tr.eq_of_evicted_eq_some hev' hevl
        rw [hteq] at ha_mem
        have hω_le : ω a ≤ ω (b ⟨3 * i.val, by omega⟩) :=
          blindOracle_evict_le hk σ ω q hevl hml ha_mem
        have hν_l : nextReq σ (b ⟨3 * i.val, by omega⟩) =
            evictTime tr (b ⟨3 * i.val + 1, by omega⟩) :=
          (hstep (3 * i.val) (by omega)).2
        have htele : ∑ j ∈ Finset.Ico i.val m, L j ≤
            t_mid - evictTime tr (b ⟨3 * i.val + 1, by omega⟩) := by
          let aSeq (j : ℕ) : ℕ :=
            if hj : j < m then evictTime tr (b ⟨3 * j + 1, by omega⟩) else 0
          let bSeq (j : ℕ) : ℕ :=
            if hj : j < m then evictTime tr (b ⟨3 * j + 2, by omega⟩) else 0
          have hsub := sum_sub_le_sub_of_mono (n := m) aSeq bSeq
            (fun j hj ↦ by
              simp only [aSeq, bSeq, hj, ↓reduceDIte]
              exact (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le)
            (fun j hj ↦ by
              have hj' : j < m := by omega
              simp only [aSeq, bSeq, hj, hj', ↓reduceDIte]
              exact (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le)
            (lo := i.val) (hi := m) i.isLt le_rfl
          have heq_l : ∑ j ∈ Finset.Ico i.val m, L j =
              ∑ j ∈ Finset.Ico i.val m, (bSeq j - aSeq j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j < m := (Finset.mem_Ico.mp hj).2
            simp only [hjm, ↓reduceDIte, aSeq, bSeq]
            exact hL_eq j (by omega)
          rw [heq_l]
          have hb_last : bSeq (m - 1) = t_mid := by
            simp only [bSeq, show m - 1 < m by omega, ↓reduceDIte, t_mid]
          have ha_lo : aSeq i.val = evictTime tr (b ⟨3 * i.val + 1, by omega⟩) := by
            simp only [aSeq, i.isLt, ↓reduceDIte]
          rw [hb_last, ha_lo] at hsub
          exact hsub
        have hle_tmid : evictTime tr (b ⟨3 * i.val + 1, by omega⟩) ≤ t_mid :=
          (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le
        have hteleR : (∑ j ∈ Finset.Ico i.val m, (L j : ℝ)) ≤
            (t_mid : ℝ) - (evictTime tr (b ⟨3 * i.val + 1, by omega⟩) : ℝ) := by
          have h2 : ((∑ j ∈ Finset.Ico i.val m, L j : ℕ) : ℝ) ≤
              ((t_mid - evictTime tr (b ⟨3 * i.val + 1, by omega⟩) : ℕ) : ℝ) :=
            Nat.cast_le.mpr htele
          rwa [Nat.cast_sum, Nat.cast_sub hle_tmid] at h2
        have hloss_ge : (t_mid : ℝ) - (nextReq σ (b ⟨3 * i.val, by omega⟩) : ℝ) ≤
            loss σ ω (b ⟨3 * i.val, by omega⟩) := by
          have h1 := sub_le_rightLoss σ ω (b ⟨3 * i.val, by omega⟩)
          have h2 := rightLoss_le_loss σ ω (b ⟨3 * i.val, by omega⟩)
          linarith
        rw [hν_l] at hloss_ge
        linarith
      have hswap : ∑ i : Fin m, ∑ j ∈ Finset.Ico i.val m, (L j : ℝ) =
          ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (L j.val : ℝ) := by
        have h1 : ∀ i : Fin m,
            ∑ j ∈ Finset.Ico i.val m, (L j : ℝ) =
              ∑ j : Fin m, if i.val ≤ j.val then (L j.val : ℝ) else 0 := by
          intro i
          rw [← Finset.sum_filter]
          refine (Finset.sum_nbij (fun j : Fin m ↦ j.val)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun j₁ _ j₂ _ h ↦ Fin.ext h)
            (fun v hv ↦ ⟨⟨v, (Finset.mem_Ico.mp hv).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hv).1⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun i : Fin m ↦ i.val ≤ j.val).card = j.val + 1 := by
          have himg : (Finset.univ.filter fun i : Fin m ↦ i.val ≤ j.val).image Fin.val =
              Finset.range (j.val + 1) := by
            ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hv; exact ⟨⟨v, by omega⟩, Nat.le_of_lt_succ hv, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        exact_mod_cast hcard
      have hsub_sum : ∑ i : Fin m, loss σ ω (b ⟨3 * i.val, by omega⟩) ≤
          ∑ r : Fin (6 * m), loss σ ω (b r) := by
        let f : Fin m → Fin (6 * m) := fun i ↦ ⟨3 * i.val, by omega⟩
        have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
          have := congrArg Fin.val h; dsimp only [f] at this; exact Fin.ext (by omega)
        calc ∑ i : Fin m, loss σ ω (b (f i))
            = ∑ r ∈ Finset.univ.image f, loss σ ω (b r) :=
              (Finset.sum_image (f := fun r ↦ loss σ ω (b r)) fun _ _ _ _ h ↦ hfinj h).symm
          _ ≤ ∑ r : Fin (6 * m), loss σ ω (b r) :=
              Finset.sum_le_univ_sum_of_nonneg fun r ↦ loss_nonneg σ ω (b r)
      have hcard_ge : m - ψ ≤
          (Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (L j.val : ℝ)).card := by
        have hcompl : (Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (L j.val : ℝ)).card +
            leftShortCount k σ tr m b = m := by
          unfold leftShortCount IsShortTriple
          have hu : (Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (L j.val : ℝ)) ∪
              (Finset.univ.filter fun j : Fin m ↦
                (centralLinkLen σ tr (b ⟨3 * j.val + 1, by omega⟩) : ℝ) ≤ (k : ℝ) / 10) =
              Finset.univ := by
            ext j
            have hj2 : j.val < 2 * m := by omega
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, hj2,
              ↓reduceDIte]
            exact iff_true_intro (lt_or_ge _ _)
          have hd : Disjoint
              (Finset.univ.filter fun j : Fin m ↦ (k : ℝ) / 10 < (L j.val : ℝ))
              (Finset.univ.filter fun j : Fin m ↦
                (centralLinkLen σ tr (b ⟨3 * j.val + 1, by omega⟩) : ℝ) ≤ (k : ℝ) / 10) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            have hj2 : j.val < 2 * m := by omega
            simp only [L, hj2, ↓reduceDIte] at a1; linarith
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hle_ψ : leftShortCount k σ tr m b ≤ ψ := le_max_left _ _
        omega
      calc (((6 * m : ℕ) : ℝ) / 6 - (ψ : ℝ)) ^ 2 * (k : ℝ) / 20
          ≤ ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) * (L j.val : ℝ) :=
            hfinish (fun j ↦ L j.val) hcard_ge
        _ = ∑ i : Fin m, ∑ j ∈ Finset.Ico i.val m, (L j : ℝ) := hswap.symm
        _ ≤ ∑ i : Fin m, loss σ ω (b ⟨3 * i.val, by omega⟩) :=
            Finset.sum_le_sum fun i _ ↦ hloss_l i
        _ ≤ ∑ r : Fin (6 * m), loss σ ω (b r) := hsub_sum
    · -- Case 2: `ω a < t_mid` — right group `Corrector` evictions `r_m, …, r_{2m-1}`
      push Not at hcase
      have hloss_r : ∀ i : Fin m,
          (∑ j ∈ Finset.Ico m (m + i.val + 1), (L j : ℝ)) ≤
            loss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩) := by
        intro i
        obtain ⟨tr_t, hevr, hmr⟩ := hmodes ⟨3 * (m + i.val) + 2, by omega⟩
        have hmod2 : (3 * (m + i.val) + 2) % 3 = 2 := by omega
        simp only [hmod2] at hmr
        obtain ⟨t', hev', ha_mem, _⟩ := H.edge_valid (a, b ⟨3 * (m + i.val) + 2, by omega⟩)
          (hedges ⟨3 * (m + i.val) + 2, by omega⟩)
        have hteq : t' = tr_t := tr.eq_of_evicted_eq_some hev' hevr
        rw [hteq] at ha_mem
        have htmid_lt : t_mid < tr_t.val := by
          rw [← evictTime_eq_of_evicted hevr]
          exact hmono (Fin.lt_def.mpr (by dsimp only; omega))
        have hωa_lt : ω a < (tr_t.val : ℝ) :=
          lt_trans hcase (Nat.cast_lt.mpr htmid_lt)
        have hω_le : ω (b ⟨3 * (m + i.val) + 2, by omega⟩) ≤ ω a :=
          corrector_evict_le_of_lt hk σ ω q hevr hmr ha_mem hωa_lt
        have htele : ∑ j ∈ Finset.Ico m (m + i.val + 1), L j ≤
            evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) -
              evictTime tr (b ⟨3 * m + 1, by omega⟩) := by
          let aSeq (j : ℕ) : ℕ :=
            if hj : j < 2 * m then evictTime tr (b ⟨3 * j + 1, by omega⟩) else 0
          let bSeq (j : ℕ) : ℕ :=
            if hj : j < 2 * m then evictTime tr (b ⟨3 * j + 2, by omega⟩) else 0
          have hsub := sum_sub_le_sub_of_mono (n := 2 * m) aSeq bSeq
            (fun j hj ↦ by
              simp only [aSeq, bSeq, hj, ↓reduceDIte]
              exact (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le)
            (fun j hj ↦ by
              have hj' : j < 2 * m := by omega
              simp only [aSeq, bSeq, hj, hj', ↓reduceDIte]
              exact (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le)
            (lo := m) (hi := m + i.val + 1) (by omega) (by omega)
          have heq_r : ∑ j ∈ Finset.Ico m (m + i.val + 1), L j =
              ∑ j ∈ Finset.Ico m (m + i.val + 1), (bSeq j - aSeq j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj2 : j < 2 * m := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (by omega)
            simp only [hj2, ↓reduceDIte, aSeq, bSeq]
            exact hL_eq j hj2
          rw [heq_r]
          have hb_last : bSeq (m + i.val + 1 - 1) =
              evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) := by
            have hidx : m + i.val + 1 - 1 = m + i.val := by omega
            simp only [hidx, bSeq, show m + i.val < 2 * m by omega, ↓reduceDIte]
          have ha_lo : aSeq m = evictTime tr (b ⟨3 * m + 1, by omega⟩) := by
            simp only [aSeq, show m < 2 * m by omega, ↓reduceDIte]
          rw [hb_last, ha_lo] at hsub
          exact hsub
        have htmid_le_cm : t_mid ≤ evictTime tr (b ⟨3 * m + 1, by omega⟩) :=
          (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le
        have hcm_le_ri : evictTime tr (b ⟨3 * m + 1, by omega⟩) ≤
            evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) :=
          (hmono (Fin.lt_def.mpr (by dsimp only; omega))).le
        have hri_lt_ν : evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) <
            nextReq σ (b ⟨3 * (m + i.val) + 2, by omega⟩) := by
          rw [evictTime_eq_of_evicted hevr]
          exact tr.lt_nextReq_of_evicted hevr
        have hteleR : (∑ j ∈ Finset.Ico m (m + i.val + 1), (L j : ℝ)) ≤
            (nextReq σ (b ⟨3 * (m + i.val) + 2, by omega⟩) : ℝ) - (t_mid : ℝ) := by
          have h2 : ((∑ j ∈ Finset.Ico m (m + i.val + 1), L j : ℕ) : ℝ) ≤
              ((evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) -
                evictTime tr (b ⟨3 * m + 1, by omega⟩) : ℕ) : ℝ) := Nat.cast_le.mpr htele
          rw [Nat.cast_sum, Nat.cast_sub hcm_le_ri] at h2
          have h3 : (t_mid : ℝ) ≤ (evictTime tr (b ⟨3 * m + 1, by omega⟩) : ℝ) :=
            Nat.cast_le.mpr htmid_le_cm
          have h4 : (evictTime tr (b ⟨3 * (m + i.val) + 2, by omega⟩) : ℝ) ≤
              (nextReq σ (b ⟨3 * (m + i.val) + 2, by omega⟩) : ℝ) :=
            Nat.cast_le.mpr hri_lt_ν.le
          linarith
        have hloss_ge : (nextReq σ (b ⟨3 * (m + i.val) + 2, by omega⟩) : ℝ) - (t_mid : ℝ) ≤
            loss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩) := by
          have h1 := sub_le_leftLoss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩)
          have h2 := leftLoss_le_loss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩)
          linarith
        linarith
      let L' : Fin m → ℕ := fun u ↦ L (2 * m - 1 - u.val)
      have hswap : ∑ i : Fin m, ∑ j ∈ Finset.Ico m (m + i.val + 1), (L j : ℝ) =
          ∑ u : Fin m, ((u.val + 1 : ℕ) : ℝ) * (L' u : ℝ) := by
        have h1 : ∀ i : Fin m,
            ∑ j ∈ Finset.Ico m (m + i.val + 1), (L j : ℝ) =
              ∑ u : Fin m, if m - 1 - i.val ≤ u.val then (L' u : ℝ) else 0 := by
          intro i
          rw [← Finset.sum_filter]
          refine (Finset.sum_nbij (fun u : Fin m ↦ 2 * m - 1 - u.val)
            (fun u hu ↦ by
              have hge := (Finset.mem_filter.mp hu).2
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun u₁ _ u₂ _ h ↦ by dsimp only at h; exact Fin.ext (by omega))
            (fun v hv ↦ by
              obtain ⟨h1v, h2v⟩ := Finset.mem_Ico.mp hv
              refine ⟨⟨2 * m - 1 - v, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                by dsimp only; omega⟩)
            (fun _ _ ↦ rfl)).symm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun i : Fin m ↦ m - 1 - i.val ≤ u.val).card =
            u.val + 1 := by
          have himg : (Finset.univ.filter fun i : Fin m ↦ m - 1 - i.val ≤ u.val).image
              (fun i : Fin m ↦ m - 1 - i.val) = Finset.range (u.val + 1) := by
            ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hv
              refine ⟨⟨m - 1 - v, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega
          have hinj : Set.InjOn (fun i : Fin m ↦ m - 1 - i.val)
              ((Finset.univ.filter fun i : Fin m ↦ m - 1 - i.val ≤ u.val : Finset (Fin m)) :
                Set (Fin m)) := fun i₁ _ i₂ _ h ↦ by dsimp only at h; exact Fin.ext (by omega)
          rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
        exact_mod_cast hcard
      have hsub_sum : ∑ i : Fin m, loss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩) ≤
          ∑ r : Fin (6 * m), loss σ ω (b r) := by
        let f : Fin m → Fin (6 * m) := fun i ↦ ⟨3 * (m + i.val) + 2, by omega⟩
        have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
          have := congrArg Fin.val h; dsimp only [f] at this; exact Fin.ext (by omega)
        calc ∑ i : Fin m, loss σ ω (b (f i))
            = ∑ r ∈ Finset.univ.image f, loss σ ω (b r) :=
              (Finset.sum_image (f := fun r ↦ loss σ ω (b r)) fun _ _ _ _ h ↦ hfinj h).symm
          _ ≤ ∑ r : Fin (6 * m), loss σ ω (b r) :=
              Finset.sum_le_univ_sum_of_nonneg fun r ↦ loss_nonneg σ ω (b r)
      have hcard_ge : m - ψ ≤
          (Finset.univ.filter fun u : Fin m ↦ (k : ℝ) / 10 < (L' u : ℝ)).card := by
        have hshort_eq : (Finset.univ.filter fun u : Fin m ↦ (L' u : ℝ) ≤ (k : ℝ) / 10).card =
            rightShortCount k σ tr m b := by
          unfold rightShortCount IsShortTriple
          refine Finset.card_bij (fun u _ ↦ (⟨m - 1 - u.val, by omega⟩ : Fin m))
            (fun u hu ↦ by
              have hle := (Finset.mem_filter.mp hu).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hu2 : 2 * m - 1 - u.val < 2 * m := by omega
              simp only [L', L, hu2, ↓reduceDIte] at hle
              have hidx : (⟨3 * (m + (m - 1 - u.val)) + 1, by omega⟩ : Fin (6 * m)) =
                  ⟨3 * (2 * m - 1 - u.val) + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
              rwa [hidx])
            (fun u₁ _ u₂ _ h ↦ by
              have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
            (fun i hi ↦ by
              refine ⟨⟨m - 1 - i.val, by omega⟩, ?_, by apply Fin.ext; dsimp only; omega⟩
              have hle := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hu2 : 2 * m - 1 - (m - 1 - i.val) < 2 * m := by omega
              simp only [L', L, hu2, ↓reduceDIte]
              have hidx : (⟨3 * (2 * m - 1 - (m - 1 - i.val)) + 1, by omega⟩ : Fin (6 * m)) =
                  ⟨3 * (m + i.val) + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
              rwa [hidx])
        have hcompl : (Finset.univ.filter fun u : Fin m ↦ (k : ℝ) / 10 < (L' u : ℝ)).card +
            (Finset.univ.filter fun u : Fin m ↦ (L' u : ℝ) ≤ (k : ℝ) / 10).card = m := by
          have hu : (Finset.univ.filter fun u : Fin m ↦ (k : ℝ) / 10 < (L' u : ℝ)) ∪
              (Finset.univ.filter fun u : Fin m ↦ (L' u : ℝ) ≤ (k : ℝ) / 10) = Finset.univ := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (lt_or_ge _ _)
          have hd : Disjoint (Finset.univ.filter fun u : Fin m ↦ (k : ℝ) / 10 < (L' u : ℝ))
              (Finset.univ.filter fun u : Fin m ↦ (L' u : ℝ) ≤ (k : ℝ) / 10) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            linarith
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hle_ψ : rightShortCount k σ tr m b ≤ ψ := le_max_right _ _
        omega
      calc (((6 * m : ℕ) : ℝ) / 6 - (ψ : ℝ)) ^ 2 * (k : ℝ) / 20
          ≤ ∑ u : Fin m, ((u.val + 1 : ℕ) : ℝ) * (L' u : ℝ) := hfinish L' hcard_ge
        _ = ∑ i : Fin m, ∑ j ∈ Finset.Ico m (m + i.val + 1), (L j : ℝ) := hswap.symm
        _ ≤ ∑ i : Fin m, loss σ ω (b ⟨3 * (m + i.val) + 2, by omega⟩) :=
            Finset.sum_le_sum fun i _ ↦ hloss_r i
        _ ≤ ∑ r : Fin (6 * m), loss σ ω (b r) := hsub_sum

end LongChain

/-! ### Pushforward law of short-rank indicator bits and `Lemma_MainResult` (Lemma 7.3) -/

section MainBounds

/-- Pushforward of the uniform rank tape `rankTapePMF hk T` under the coordinatewise short-rank
indicator `q ↦ (r ↦ decide ((q r).val < k / 10))` is `bernoulliTuplePMF T ((k / 10 : ℝ) / k)`. -/
private theorem rankTapePMF_map_short {k T : ℕ} (hk : 0 < k) :
    (rankTapePMF hk T).map (fun (q : Fin T → Fin k) (r : Fin T) ↦ decide ((q r).val < k / 10)) =
      bernoulliTuplePMF T (((k / 10 : ℕ) : ℝ) / (k : ℝ))
        (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.div_le_self k 10) (by positivity)) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let γ : ℝ := ((k / 10 : ℕ) : ℝ) / (k : ℝ)
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.div_le_self k 10) hkR.le
  let ξ : (Fin T → Fin k) → Fin T → Bool := fun q r ↦ decide ((q r).val < k / 10)
  ext η
  rw [PMF.map_apply, tsum_fintype]
  have hterm : ∀ q : Fin T → Fin k,
      (rankTapePMF hk T) q = ENNReal.ofReal (((k : ℝ) ^ T)⁻¹) := fun q ↦ by
    rw [← rankTapePMF_apply_toReal hk T q, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let fiber (b : Bool) : Finset (Fin k) :=
    Finset.univ.filter fun x : Fin k ↦ decide (x.val < k / 10) = b
  have hfilt_eq : (Finset.univ.filter fun q : Fin T → Fin k ↦ η = ξ q) =
      Fintype.piFinset fun r : Fin T ↦ fiber (η r) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber, ξ]
    exact ⟨fun h r ↦ (congrFun h r).symm, fun h ↦ funext fun r ↦ (h r).symm⟩
  have hfib_true : (fiber true).card = k / 10 := by
    have himg : (fiber true).image Fin.val = Finset.range (k / 10) := by
      ext v
      simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, lt_of_lt_of_le hv (Nat.div_le_self k 10)⟩, hv, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hfib_false : (fiber false).card = k - k / 10 := by
    have hu : fiber true ∪ fiber false = Finset.univ := by
      ext x; simp only [fiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases decide (x.val < k / 10) <;> simp
    have hd : Disjoint (fiber true) (fiber false) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      rw [a1] at a2; cases a2
    have hsum := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_fin, hfib_true] at hsum
    omega
  rw [hfilt_eq, Fintype.card_piFinset]
  have hprod_rhs : bernoulliTuplePMF T γ hγ0 hγ1 η =
      ENNReal.ofReal (∏ r : Fin T, (if η r then γ else 1 - γ)) := by
    rw [bernoulliTuplePMF_apply]
    have hcoord : ∀ r : Fin T,
        bernoulliPMF γ hγ0 hγ1 (η r) = ENNReal.ofReal (if η r then γ else 1 - γ) := by
      intro r; cases η r <;> simp [bernoulliPMF_true, bernoulliPMF_false]
    simp_rw [hcoord]
    rw [ENNReal.ofReal_prod_of_nonneg fun r _ ↦ by cases η r <;> simp <;> linarith]
  rw [hprod_rhs]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [Nat.cast_prod]
  have hpow : ((k : ℝ) ^ T)⁻¹ = ∏ _r : Fin T, (k : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  cases η r with
  | true =>
    simp only [↓reduceIte, hfib_true, γ, div_eq_mul_inv]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hfib_false, γ]
    rw [Nat.cast_sub (Nat.div_le_self k 10)]
    field_simp [hkR.ne']

/-- Explicit positive universal constant `c = 40 · θ(1/10, 1/8)` appearing in Lemma 7.3
(`Lemma_MainResult`). -/
@[expose] noncomputable def mainResultConst : ℝ :=
  40 * chernoffTheta (1 / 10) (1 / 8)

theorem mainResultConst_pos : 0 < mainResultConst := by
  unfold mainResultConst
  have hθ : 0 < chernoffTheta (1 / 10) (1 / 8) := chernoffTheta_pos (by norm_num) (by norm_num)
  positivity

/-- Deterministic per-realization bound (`main.tex:843`) for `k ≥ 10`:
for every rank tape `q : Fin T → Fin k`,
`OBJ_B(q) ≤ 23 · OPT + 6 · √(60 · η · OPT / k) + 6 · S(ξ(q), OBJ_B(q))`. -/
private theorem alternatingOracle_det_bound {α : Type*} [DecidableEq α] {k T : ℕ} (hk : 10 ≤ k)
    (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k) :
    ((alternatingOracleTrace (Nat.lt_of_lt_of_le (by decide) hk) σ ω q).obj : ℝ) ≤
      23 * (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) +
        6 * Real.sqrt (60 * totalLoss σ ω *
          (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) / (k : ℝ)) +
        6 * (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10))
          (alternatingOracleTrace (Nat.lt_of_lt_of_le (by decide) hk) σ ω q).obj : ℝ) := by
  classical
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  let tr := alternatingOracleTrace hk0 σ ω q
  obtain ⟨H, hchains, hcol_le, hobj_le⟩ := lemma_coloredErrorGraphExistence hk0 tr
  have htrim : ∀ col ∈ H.usedColors, ∃ (a : Fin T) (m : ℕ) (b : Fin (6 * m) → Fin T),
      (∀ r : Fin (6 * m), (a, b r) ∈ H.edges ∧ H.color (a, b r) = col) ∧
      IsDivisibleChain hk0 σ ω q m b ∧
      Function.Injective b ∧
      (H.edges.filter fun e ↦ H.color e = col).card ≤ 6 * m + 7 := by
    intro col hcol
    obtain ⟨a, d, j, hd_pos, hj_chain, hj_inj, hj_img⟩ := hchains col hcol
    have hcard_col : (H.edges.filter fun e ↦ H.color e = col).card = d := by
      rw [← hj_img]
      have hinj_pair : Function.Injective (fun r : Fin d ↦ (a, j r)) :=
        fun r₁ r₂ h ↦ hj_inj (congrArg Prod.snd h)
      rw [Finset.card_image_of_injective _ hinj_pair, Finset.card_univ, Fintype.card_fin]
    by_cases hd2 : d < 2
    · refine ⟨a, 0, Fin.elim0, fun r ↦ r.elim0, ⟨fun r hr ↦ by omega, fun hm ↦ by omega⟩,
        fun r ↦ r.elim0, by omega⟩
    · have hd_ge2 : 2 ≤ d := Nat.le_of_not_lt hd2
      obtain ⟨t₀, hev₀⟩ := (chain_evicted_and_mono hj_chain hd_ge2).1 ⟨0, by omega⟩
      have hm₀_some : (evictModeOf hk0 σ ω q t₀).isSome :=
        (evictModeOf_isSome_iff hk0 σ ω q t₀).mpr (by change (tr.evicted t₀).isSome; simp [hev₀])
      obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp hm₀_some
      let skip : ℕ := match m₀ with
        | .blindOracle => 0
        | .corrector => 1
        | .randomAlg => 2
      let m : ℕ := (d - skip) / 6
      have hskip_le2 : skip ≤ 2 := by cases m₀ <;> simp [skip]
      have hlen : skip + 6 * m ≤ d := by
        dsimp only [m]
        by_cases hs : skip ≤ d
        · have := Nat.mul_div_le (d - skip) 6; omega
        · have : d - skip = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hs)
          have hm0 : (d - skip) / 6 = 0 := by simp [this]
          omega
      have hcard_ub : d ≤ 6 * m + 7 := by dsimp only [m]; omega
      let b : Fin (6 * m) → Fin T := fun r ↦ j ⟨skip + r.val, by omega⟩
      have hb_edges : ∀ r : Fin (6 * m), (a, b r) ∈ H.edges ∧ H.color (a, b r) = col := by
        intro r
        have hmem : (a, b r) ∈ H.edges.filter fun e ↦ H.color e = col := by
          rw [← hj_img]
          exact Finset.mem_image.mpr ⟨⟨skip + r.val, by omega⟩, Finset.mem_univ _, rfl⟩
        exact Finset.mem_filter.mp hmem
      have hb_chain : IsChain tr b := fun r hr ↦ by
        have h := hj_chain (skip + r) (by omega)
        have h1 : (⟨skip + r, by omega⟩ : Fin d) = ⟨skip + (⟨r, by omega⟩ : Fin (6 * m)).val,
            by omega⟩ := rfl
        have h2 : (⟨skip + r + 1, by omega⟩ : Fin d) =
            ⟨skip + (⟨r + 1, hr⟩ : Fin (6 * m)).val, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        simpa only [b, h1, h2] using h
      have hb_first : ∀ hm_pos : 0 < m, ∃ t : Fin T,
          tr.evicted t = some (b ⟨0, by omega⟩) ∧ evictModeOf hk0 σ ω q t = some .blindOracle := by
        intro hm_pos
        cases m₀ with
        | blindOracle =>
          exact ⟨t₀, hev₀, hm₀⟩
        | corrector =>
          obtain ⟨⟨t₁', hev₁'⟩, ⟨hν₁, hev₁⟩⟩ := hj_chain 0 (by omega)
          have ht_eq : t₁' = t₀ := tr.eq_of_evicted_eq_some hev₁' hev₀
          subst ht_eq
          have hm₁ := triggers_evictMode_next hk0 σ ω q hev₀ hev₁ rfl hm₀
          exact ⟨⟨nextReq σ (j ⟨0, by omega⟩), hν₁⟩, hev₁, by simpa using hm₁⟩
        | randomAlg =>
          obtain ⟨⟨t₁', hev₁'⟩, ⟨hν₁, hev₁⟩⟩ := hj_chain 0 (by omega)
          have ht_eq : t₁' = t₀ := tr.eq_of_evicted_eq_some hev₁' hev₀
          subst ht_eq
          have hm₁ := triggers_evictMode_next hk0 σ ω q hev₀ hev₁ rfl hm₀
          obtain ⟨⟨t₂', hev₂'⟩, ⟨hν₂, hev₂⟩⟩ := hj_chain 1 (by omega)
          have ht_eq2 : t₂' = ⟨nextReq σ (j ⟨0, by omega⟩), hν₁⟩ :=
            tr.eq_of_evicted_eq_some hev₂' hev₁
          subst ht_eq2
          have hm₂ := triggers_evictMode_next hk0 σ ω q hev₁ hev₂ rfl hm₁
          exact ⟨⟨nextReq σ (j ⟨1, by omega⟩), hν₂⟩, hev₂, by simpa using hm₂⟩
      have hb_inj : Function.Injective b := fun r₁ r₂ h ↦ by
        have := congrArg Fin.val (hj_inj h); dsimp only at this; exact Fin.ext (by omega)
      exact ⟨a, m, b, hb_edges, ⟨hb_chain, hb_first⟩, hb_inj, by omega⟩
  let aOf (col : H.usedColors) : Fin T := Classical.choose (htrim col.1 col.2)
  let mOf (col : H.usedColors) : ℕ := Classical.choose (Classical.choose_spec (htrim col.1 col.2))
  let bOf (col : H.usedColors) : Fin (6 * mOf col) → Fin T :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (htrim col.1 col.2)))
  have hspec (col : H.usedColors) :
      (∀ r : Fin (6 * mOf col),
        (aOf col, bOf col r) ∈ H.edges ∧ H.color (aOf col, bOf col r) = col.1) ∧
      IsDivisibleChain hk0 σ ω q (mOf col) (bOf col) ∧
      Function.Injective (bOf col) ∧
      (H.edges.filter fun e ↦ H.color e = col.1).card ≤ 6 * mOf col + 7 :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htrim col.1 col.2)))
  have hb_disj : ∀ (c₁ c₂ : H.usedColors) (r₁ : Fin (6 * mOf c₁)) (r₂ : Fin (6 * mOf c₂)),
      bOf c₁ r₁ = bOf c₂ r₂ → c₁ = c₂ := by
    intro c₁ c₂ r₁ r₂ heq
    obtain ⟨he₁, hcol₁⟩ := (hspec c₁).1 r₁
    obtain ⟨he₂, hcol₂⟩ := (hspec c₂).1 r₂
    have ha_eq : aOf c₁ = aOf c₂ := H.inDegree_le_one (aOf c₁) (aOf c₂) (bOf c₁ r₁) he₁ (heq ▸ he₂)
    have hpair : (aOf c₁, bOf c₁ r₁) = (aOf c₂, bOf c₂ r₂) := Prod.ext ha_eq heq
    exact Subtype.ext (hcol₁.symm.trans ((congrArg H.color hpair).trans hcol₂))
  -- Step 1: `tr.obj ≤ 23 * opt + ∑ col, 6 * mOf col`
  have hedges_split : H.edges.card =
      ∑ col ∈ H.usedColors.attach, (H.edges.filter fun e ↦ H.color e = col.1).card := by
    rw [Finset.sum_attach H.usedColors (fun col ↦ (H.edges.filter fun e ↦ H.color e = col).card)]
    exact Finset.card_eq_sum_card_fiberwise (s := H.edges) (t := H.usedColors)
      (f := H.color) (fun e he ↦ H.color_mem e he)
  have hobj_trimmed : tr.obj ≤ 23 * opt hk0 σ + ∑ col ∈ H.usedColors.attach, 6 * mOf col := by
    have hsum_le : ∑ col ∈ H.usedColors.attach, (H.edges.filter fun e ↦ H.color e = col.1).card ≤
        ∑ col ∈ H.usedColors.attach, (6 * mOf col + 7) :=
      Finset.sum_le_sum fun col _ ↦ (hspec col).2.2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul] at hsum_le
    omega
  -- Step 2: sum of per-chain losses ≤ `totalLoss σ ω`
  let ψOf (col : H.usedColors) : ℕ := maxShortTriples k σ tr (mOf col) (bOf col)
  have htot_eq : ∑ x : Fin T, loss σ ω x = totalLoss σ ω := by
    rw [← sum_rightLoss_add_sum_leftLoss, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ loss_eq_rightLoss_add_leftLoss σ ω t
  have hsum_loss_le :
      (∑ col ∈ H.usedColors.attach, ∑ r : Fin (6 * mOf col), loss σ ω (bOf col r)) ≤
        totalLoss σ ω := by
    let S (col : H.usedColors) : Finset (Fin T) := Finset.univ.image (bOf col)
    have hS_sum : ∀ col : H.usedColors,
        ∑ r : Fin (6 * mOf col), loss σ ω (bOf col r) = ∑ x ∈ S col, loss σ ω x :=
      fun col ↦ (Finset.sum_image (f := fun x ↦ loss σ ω x)
        fun _ _ _ _ h ↦ (hspec col).2.2.1 h).symm
    simp_rw [hS_sum]
    have hdisj : (H.usedColors.attach : Set H.usedColors).PairwiseDisjoint S := by
      intro c₁ _ c₂ _ hne
      change Disjoint (S c₁) (S c₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hb_disj c₁ c₂ r₁ r₂ heq.symm)
    rw [← Finset.sum_biUnion hdisj, ← htot_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ loss_nonneg σ ω x
  -- Step 3: apply `lemma_longChain` + Cauchy–Schwarz
  have hsum_sq : (∑ col ∈ H.usedColors.attach,
      (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)) ^ 2) * (k : ℝ) / 20 ≤ totalLoss σ ω := by
    calc (∑ col ∈ H.usedColors.attach,
          (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)) ^ 2) * (k : ℝ) / 20
        = ∑ col ∈ H.usedColors.attach,
            (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)) ^ 2 * (k : ℝ) / 20 := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ col ∈ H.usedColors.attach, ∑ r : Fin (6 * mOf col), loss σ ω (bOf col r) := by
          refine Finset.sum_le_sum fun col _ ↦
            lemma_longChain hk0 σ ω q H.toEvictionGraph (fun r ↦ ((hspec col).1 r).1)
              (hspec col).2.1
      _ ≤ totalLoss σ ω := hsum_loss_le
  have hcs : (∑ col ∈ H.usedColors.attach, (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ))) ≤
      Real.sqrt (60 * totalLoss σ ω * (opt hk0 σ : ℝ) / (k : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := sq_sum_le_card_mul_sum_sq (s := H.usedColors.attach)
      (f := fun col : H.usedColors ↦ (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)))
    rw [Finset.card_attach] at hsq
    have hsum_sq' : (∑ col ∈ H.usedColors.attach,
        (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)) ^ 2) ≤ 20 * totalLoss σ ω / (k : ℝ) := by
      rw [le_div_iff₀ hkR]
      linarith
    have hcolR : (H.usedColors.card : ℝ) ≤ 3 * (opt hk0 σ : ℝ) := by exact_mod_cast hcol_le
    calc (∑ col ∈ H.usedColors.attach, (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ))) ^ 2
        ≤ (H.usedColors.card : ℝ) *
            ∑ col ∈ H.usedColors.attach, (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ)) ^ 2 := hsq
      _ ≤ (3 * (opt hk0 σ : ℝ)) * (20 * totalLoss σ ω / (k : ℝ)) :=
          mul_le_mul hcolR hsum_sq' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = 60 * totalLoss σ ω * (opt hk0 σ : ℝ) / (k : ℝ) := by ring
  -- Step 4: `∑ col, ψOf col ≤ prefixOnes (shortBits q) tr.obj`
  have hψ_le_prefix : (∑ col ∈ H.usedColors.attach, ψOf col) ≤
      prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10)) tr.obj := by
    let shortSet (col : H.usedColors) : Finset (Fin T) :=
      (Finset.univ.filter fun i : Fin (2 * mOf col) ↦
        IsShortTriple k σ tr (bOf col ⟨3 * i.val + 1, by omega⟩)).image
          (fun i ↦ bOf col ⟨3 * i.val + 1, by omega⟩)
    have hψ_le_card : ∀ col : H.usedColors, ψOf col ≤ (shortSet col).card := by
      intro col
      have hinj_c : Function.Injective (fun i : Fin (2 * mOf col) ↦
          bOf col ⟨3 * i.val + 1, by omega⟩) := fun i₁ i₂ h ↦ by
        have := congrArg Fin.val ((hspec col).2.2.1 h); dsimp only at this; exact Fin.ext (by omega)
      rw [Finset.card_image_of_injective _ hinj_c]
      refine max_le ?_ ?_
      · unfold leftShortCount
        refine Finset.card_le_card_of_injOn (fun i : Fin (mOf col) ↦ (⟨i.val, by omega⟩ : Fin _))
          (fun i hi ↦ by
            have hs := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          (fun i₁ _ i₂ _ h ↦ by
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext this)
      · unfold rightShortCount
        refine Finset.card_le_card_of_injOn
          (fun i : Fin (mOf col) ↦ (⟨mOf col + i.val, by omega⟩ : Fin _))
          (fun i hi ↦ by
            have hs := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          (fun i₁ _ i₂ _ h ↦ by
            have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
    have hdisj_short : (H.usedColors.attach : Set H.usedColors).PairwiseDisjoint shortSet := by
      intro c₁ _ c₂ _ hne
      change Disjoint (shortSet c₁) (shortSet c₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hb_disj c₁ c₂ ⟨3 * i₁.val + 1, by omega⟩ ⟨3 * i₂.val + 1, by omega⟩ heq.symm)
    let allShort : Finset (Fin T) := H.usedColors.attach.biUnion shortSet
    have hsum_ψ : ∑ col ∈ H.usedColors.attach, ψOf col ≤ allShort.card := by
      rw [Finset.card_biUnion hdisj_short]
      exact Finset.sum_le_sum fun col _ ↦ hψ_le_card col
    have hallShort_spec : ∀ c ∈ allShort, ∃ (t : Fin T) (hidx : tr.objUpTo t.castSucc < T),
        tr.evicted t = some c ∧ tr.objUpTo t.castSucc < tr.obj ∧
        (q ⟨tr.objUpTo t.castSucc, hidx⟩).val < k / 10 := by
      intro c hc
      obtain ⟨col, _, hc_col⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc_col
      have hshort : IsShortTriple k σ tr (bOf col ⟨3 * i.val + 1, by omega⟩) :=
        (Finset.mem_filter.mp hi).2
      have hdiv_col := (hspec col).2.1
      obtain ⟨t_c, hev_c, hm_c⟩ :=
        divisibleChain_mode hk0 σ ω q hdiv_col ⟨3 * i.val + 1, by omega⟩
      have hmod1 : (3 * i.val + 1) % 3 = 1 := by omega
      simp only [hmod1] at hm_c
      obtain ⟨_, ⟨hν_lt, _⟩⟩ := hdiv_col.1 (3 * i.val + 1) (by omega)
      obtain ⟨hidx, hlt_obj, hrank⟩ := randomAlg_rank_le_len hk0 σ ω q hev_c hm_c hν_lt
      have hlen_eq : centralLinkLen σ tr (bOf col ⟨3 * i.val + 1, by omega⟩) =
          nextReq σ (bOf col ⟨3 * i.val + 1, by omega⟩) - t_c.val := by
        unfold centralLinkLen
        rw [evictTime_eq_of_evicted hev_c]
      have hlen_le_k10 : centralLinkLen σ tr (bOf col ⟨3 * i.val + 1, by omega⟩) ≤ k / 10 := by
        unfold IsShortTriple at hshort
        have h10 :
            10 * (centralLinkLen σ tr (bOf col ⟨3 * i.val + 1, by omega⟩) : ℝ) ≤ (k : ℝ) := by
          linarith
        have h10_nat : 10 * centralLinkLen σ tr (bOf col ⟨3 * i.val + 1, by omega⟩) ≤ k := by
          exact_mod_cast h10
        omega
      refine ⟨t_c, hidx, hev_c, hlt_obj, ?_⟩
      change (q ⟨(alternatingOracleTrace hk0 σ ω q).objUpTo t_c.castSucc, hidx⟩).val < k / 10
      omega
    have hobj_lt_of_miss : ∀ {t₁ t₂ : Fin T}, t₁ < t₂ → tr.isMiss t₁ →
        tr.objUpTo t₁.castSucc < tr.objUpTo t₂.castSucc := by
      intro t₁ t₂ hlt hmiss₁
      have hmono : ∀ (a b : Fin (T + 1)), a ≤ b → tr.objUpTo a ≤ tr.objUpTo b := by
        intro a b hle
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
        induction s generalizing b with
        | zero => have : b = a := Fin.ext (by omega); rw [this]
        | succ s ih =>
          let u : Fin T := ⟨b.val - 1, by omega⟩
          have hu_val : u.val = b.val - 1 := rfl
          have hb : b = u.succ := Fin.ext (by simp only [Fin.val_succ, hu_val]; omega)
          have hle' : a ≤ u.castSucc :=
            Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc, hu_val]; omega)
          rw [hb, CacheTrace.objUpTo_succ]
          exact (ih u.castSucc hle' (by simp only [Fin.val_castSucc, hu_val]; omega)).trans
            (Nat.le_add_right _ _)
      have hle_t : t₁.succ ≤ t₂.castSucc :=
        Fin.le_iff_val_le_val.mpr (by
          simp only [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hlt)
      have hstep1 := hmono t₁.succ t₂.castSucc hle_t
      rw [tr.objUpTo_succ] at hstep1
      simp only [hmiss₁, ↓reduceIte] at hstep1
      omega
    let g (c : Fin T) : Fin T :=
      if hc : c ∈ allShort then
        ⟨tr.objUpTo (Classical.choose (hallShort_spec c hc)).castSucc,
          Classical.choose (Classical.choose_spec (hallShort_spec c hc))⟩
      else c
    have hg_mem : ∀ c ∈ allShort,
        g c ∈ Finset.univ.filter (fun r : Fin T ↦
          r.val < tr.obj ∧ decide ((q r).val < k / 10) = true) := by
      intro c hc
      have hs := Classical.choose_spec (Classical.choose_spec (hallShort_spec c hc))
      have hgc : g c = ⟨tr.objUpTo (Classical.choose (hallShort_spec c hc)).castSucc,
          Classical.choose (Classical.choose_spec (hallShort_spec c hc))⟩ := by
        dsimp only [g]; simp only [hc, ↓reduceDIte]
      rw [hgc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.1, decide_eq_true hs.2.2⟩
    have hg_inj : Set.InjOn g (allShort : Set (Fin T)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ allShort := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ allShort := Finset.mem_coe.mp hc₂
      have h1 := Classical.choose_spec (Classical.choose_spec (hallShort_spec c₁ hc₁'))
      have h2 := Classical.choose_spec (Classical.choose_spec (hallShort_spec c₂ hc₂'))
      have hg1 : (g c₁).val = tr.objUpTo (Classical.choose (hallShort_spec c₁ hc₁')).castSucc := by
        dsimp only [g]; simp only [hc₁', ↓reduceDIte]
      have hg2 : (g c₂).val = tr.objUpTo (Classical.choose (hallShort_spec c₂ hc₂')).castSucc := by
        dsimp only [g]; simp only [hc₂', ↓reduceDIte]
      have hval_eq : tr.objUpTo (Classical.choose (hallShort_spec c₁ hc₁')).castSucc =
          tr.objUpTo (Classical.choose (hallShort_spec c₂ hc₂')).castSucc :=
        hg1.symm.trans ((congrArg Fin.val heq).trans hg2)
      have ht_eq : Classical.choose (hallShort_spec c₁ hc₁') =
          Classical.choose (hallShort_spec c₂ hc₂') := by
        rcases lt_trichotomy (Classical.choose (hallShort_spec c₁ hc₁'))
            (Classical.choose (hallShort_spec c₂ hc₂')) with hlt | hEq | hgt
        · exact absurd hval_eq (ne_of_lt (hobj_lt_of_miss hlt (tr.evicted_eq_some_spec h1.1).1))
        · exact hEq
        · exact absurd hval_eq.symm
            (ne_of_lt (hobj_lt_of_miss hgt (tr.evicted_eq_some_spec h2.1).1))
      exact Option.some.inj (h1.1.symm.trans ((congrArg tr.evicted ht_eq).trans h2.1))
    calc ∑ col ∈ H.usedColors.attach, ψOf col
        ≤ allShort.card := hsum_ψ
      _ = (allShort.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.univ.filter fun r : Fin T ↦
            r.val < tr.obj ∧ decide ((q r).val < k / 10) = true).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
      _ = prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10)) tr.obj := rfl
  -- Combine Steps 1, 3, and 4
  have hobj_R : (tr.obj : ℝ) ≤
      23 * (opt hk0 σ : ℝ) + ∑ col ∈ H.usedColors.attach, ((6 * mOf col : ℕ) : ℝ) := by
    have h : (tr.obj : ℝ) ≤
        ((23 * opt hk0 σ + ∑ col ∈ H.usedColors.attach, 6 * mOf col : ℕ) : ℝ) :=
      Nat.cast_le.mpr hobj_trimmed
    simpa [Nat.cast_sum] using h
  have h6_split : ∑ col ∈ H.usedColors.attach, ((6 * mOf col : ℕ) : ℝ) =
      6 * (∑ col ∈ H.usedColors.attach, (((6 * mOf col : ℕ) : ℝ) / 6 - (ψOf col : ℝ))) +
        6 * (∑ col ∈ H.usedColors.attach, (ψOf col : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ ↦ by ring
  have hψR : (∑ col ∈ H.usedColors.attach, (ψOf col : ℝ)) ≤
      (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10)) tr.obj : ℝ) := by
    have h : ((∑ col ∈ H.usedColors.attach, ψOf col : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hψ_le_prefix
    simpa [Nat.cast_sum] using h
  change (tr.obj : ℝ) ≤ 23 * (opt hk0 σ : ℝ) +
    6 * Real.sqrt (60 * totalLoss σ ω * (opt hk0 σ : ℝ) / (k : ℝ)) +
    6 * (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10)) tr.obj : ℝ)
  linarith

/-- **Lemma 7.3 (`Lemma_MainResult`, explicit constant form, `main.tex:799–805`)**:
For every `k ≥ 10`, `σ : Fin T → α`, and `ω : Fin T → ℝ`,
`E[OBJ_B] ≤ max (230 · OPT + 60 · √(60 · η · OPT / k)) mainResultConst`. -/
theorem lemma_mainResult_explicit {α : Type*} [DecidableEq α] {k T : ℕ} (hk : 10 ≤ k)
    (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedCost (Nat.lt_of_lt_of_le (by decide) hk) σ ω ≤
      max (230 * (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) +
        60 * Real.sqrt (60 * totalLoss σ ω *
          (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) / (k : ℝ)))
        mainResultConst := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  set E := alternatingOracleExpectedCost hk0 σ ω
  set A := 23 * (opt hk0 σ : ℝ) +
    6 * Real.sqrt (60 * totalLoss σ ω * (opt hk0 σ : ℝ) / (k : ℝ))
  by_cases hE : E ≤ mainResultConst
  · exact le_trans hE (le_max_right _ _)
  · push Not at hE
    let γ : ℝ := ((k / 10 : ℕ) : ℝ) / (k : ℝ)
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.div_le_self k 10) hkR.le
    have hγμ : γ ≤ 1 / 10 := by
      dsimp only [γ]
      rw [div_le_div_iff₀ hkR (by norm_num : (0 : ℝ) < 10)]
      have hnat : (k / 10) * 10 ≤ k := Nat.div_mul_le_self k 10
      have hreal : ((k / 10 : ℕ) : ℝ) * 10 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hchern := bernoulli_prefixOnes_expect_le_of_map (rankTapePMF hk0 T) T
      hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 10) hγμ (by norm_num : (1 / 10 : ℝ) < 1 / 8)
      (fun q r ↦ decide ((q r).val < k / 10)) (rankTapePMF_map_short hk0)
      (fun q ↦ (alternatingOracleTrace hk0 σ ω q).obj)
      (fun q ↦ (Finset.card_filter_le _ _).trans (by simp))
    rw [← alternatingOracleExpectedCost_eq_tape hk0 σ ω] at hchern
    have hsum1 : ∑ q : Fin T → Fin k, ((rankTapePMF hk0 T) q).toReal = 1 := by
      simp_rw [rankTapePMF_apply_toReal hk0 T]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_ne_zero T hkR.ne')
    have hE_le : E ≤ A + 6 * expectedReal (rankTapePMF hk0 T)
        (fun q ↦ (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10))
          (alternatingOracleTrace hk0 σ ω q).obj : ℝ)) := by
      dsimp only [E]
      rw [alternatingOracleExpectedCost_eq_tape hk0 σ ω, expectedReal_eq_sum, expectedReal_eq_sum]
      calc ∑ q, ((rankTapePMF hk0 T) q).toReal * ((alternatingOracleTrace hk0 σ ω q).obj : ℝ)
          ≤ ∑ q, ((rankTapePMF hk0 T) q).toReal *
              (A + 6 * (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10))
                (alternatingOracleTrace hk0 σ ω q).obj : ℝ)) := by
            refine Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_left (alternatingOracle_det_bound hk σ ω q) ENNReal.toReal_nonneg
        _ = (∑ q, ((rankTapePMF hk0 T) q).toReal) * A +
              6 * ∑ q, ((rankTapePMF hk0 T) q).toReal *
                (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10))
                  (alternatingOracleTrace hk0 σ ω q).obj : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              mul_left_comm ((rankTapePMF hk0 T) _).toReal 6, ← Finset.mul_sum]
        _ = A + 6 * ∑ q, ((rankTapePMF hk0 T) q).toReal *
              (prefixOnes (fun r : Fin T ↦ decide ((q r).val < k / 10))
                (alternatingOracleTrace hk0 σ ω q).obj : ℝ) := by rw [hsum1, one_mul]
    have hθ_eq : chernoffTheta (1 / 10) (1 / 8) = mainResultConst / 40 := by
      unfold mainResultConst; ring
    have h10A : E ≤ 10 * A := by linarith
    refine le_trans h10A (le_trans (le_of_eq ?_) (le_max_left _ _))
    dsimp only [A]; ring

/-- **Lemma 7.3 (`Lemma_MainResult`, `main.tex:799–805`)**:
There exists a universal absolute constant `c > 0` such that for all `k ≥ 10`, `σ : Fin T → α`,
and `ω : Fin T → ℝ`,
`E[OBJ_B] ≤ max (230 · OPT + 60 · √(60 · η · OPT / k)) c`. -/
theorem lemma_mainResult.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : Type u} [DecidableEq α] {k T : ℕ} (hk : 10 ≤ k)
        (σ : Fin T → α) (ω : Fin T → ℝ),
        alternatingOracleExpectedCost (Nat.lt_of_lt_of_le (by decide) hk) σ ω ≤
          max (230 * (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) +
            60 * Real.sqrt (60 * totalLoss σ ω *
              (opt (Nat.lt_of_lt_of_le (by decide) hk) σ : ℝ) / (k : ℝ))) c :=
  ⟨mainResultConst, mainResultConst_pos, fun hk σ ω ↦ lemma_mainResult_explicit hk σ ω⟩

/-! ### Theorem 5.1 (`Theorem_MainResult`, `main.tex:310–312`) -/

/-- **Theorem 5.1 (`Theorem_MainResult`, `main.tex:310–312`)**:
The `AlternatingOracle` algorithm is `O(√(η / (k · OPT)))`-competitive unconditionally for ALL
cache capacities `k ≥ 1`, with zero additive constant: there exist universal constants `C₁, C₂ > 0`
such that for every `k ≥ 1`, `σ : Fin T → α`, and `ω : Fin T → ℝ`,
`E[OBJ_B] ≤ C₁ · OPT + C₂ · √(η · OPT / k)`. -/
theorem theorem_mainResult.{u} :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {α : Type u} [DecidableEq α] {k T : ℕ} (hk : 0 < k)
        (σ : Fin T → α) (ω : Fin T → ℝ),
        alternatingOracleExpectedCost hk σ ω ≤
          C₁ * (opt hk σ : ℝ) +
            C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
  refine ⟨230 + mainResultConst, 60 * Real.sqrt 60, by linarith [mainResultConst_pos],
    by positivity, ?_⟩
  intro α _ k T hk σ ω
  by_cases hT0 : T = 0
  · subst hT0
    have hcost0 : alternatingOracleExpectedCost hk σ ω = 0 := rfl
    have hopt0 : opt hk σ = 0 := by
      rw [opt_eq, CacheTrace.obj_eq_card_filter]; simp
    rw [hcost0, hopt0]
    simp
  · have hT : 0 < T := Nat.pos_of_ne_zero hT0
    have hopt_pos : 1 ≤ opt hk σ := by
      rw [opt_eq, CacheTrace.obj_eq_card_filter]
      refine Finset.card_pos.mpr ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [CacheTrace.isMiss_iff]
      intro j hj
      have h0 := (beladyTrace hk σ).idxSet_zero
      change j ∈ (beladyTrace hk σ).idxSet 0 at hj
      rw [h0] at hj
      exact absurd hj (Finset.notMem_empty j)
    have hoptR : (1 : ℝ) ≤ (opt hk σ : ℝ) := by exact_mod_cast hopt_pos
    by_cases hk10 : 10 ≤ k
    · have hmain := lemma_mainResult_explicit hk10 σ ω
      have hsqrt_eq : Real.sqrt (60 * totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) =
          Real.sqrt 60 * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
        rw [show 60 * totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ) =
          60 * (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
      have hmax_le :
          max (230 * (opt hk σ : ℝ) +
              60 * Real.sqrt (60 * totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)))
            mainResultConst ≤
          (230 + mainResultConst) * (opt hk σ : ℝ) +
            60 * Real.sqrt 60 * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
        rw [hsqrt_eq]
        refine max_le ?_ ?_
        · nlinarith [mainResultConst_pos]
        · have : 0 ≤ 60 * Real.sqrt 60 *
              Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by positivity
          nlinarith [mainResultConst_pos]
      exact hmain.trans hmax_le
    · have hlin := alternatingOracle_expectedCost_le_linear hk σ ω
      have hk_le9 : (k : ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
      have h3k4 : 3 * (k : ℝ) + 4 ≤ 230 + mainResultConst := by
        linarith [mainResultConst_pos]
      have hterm2 : 0 ≤ 60 * Real.sqrt 60 *
          Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by positivity
      calc alternatingOracleExpectedCost hk σ ω
          ≤ (3 * (k : ℝ) + 4) * (opt hk σ : ℝ) := hlin
        _ ≤ (230 + mainResultConst) * (opt hk σ : ℝ) :=
            mul_le_mul_of_nonneg_right h3k4 (by linarith)
        _ ≤ (230 + mainResultConst) * (opt hk σ : ℝ) +
              60 * Real.sqrt 60 * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) :=
            le_add_of_nonneg_right hterm2

/-- **Theorem 5.1 (`Theorem_MainResult`, explicit competitive-ratio form, `main.tex:310–312`)**:
For every nonempty request sequence (`T > 0`) and every cache capacity `k ≥ 1`,
`E[OBJ_B] / OPT ≤ C · (1 + √(η / (k · OPT)))`. -/
theorem theorem_mainResult_ratio.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type u} [DecidableEq α] {k T : ℕ} (hk : 0 < k), 0 < T →
        ∀ (σ : Fin T → α) (ω : Fin T → ℝ),
          alternatingOracleExpectedCost hk σ ω / (opt hk σ : ℝ) ≤
            C * (1 + Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ)))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := theorem_mainResult.{u}
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro α _ k T hk hT σ ω
  have hopt_pos : 0 < opt hk σ := by
    rw [opt_eq, CacheTrace.obj_eq_card_filter]
    refine Finset.card_pos.mpr ⟨⟨0, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [CacheTrace.isMiss_iff]
    intro j hj
    have h0 := (beladyTrace hk σ).idxSet_zero
    change j ∈ (beladyTrace hk σ).idxSet 0 at hj
    rw [h0] at hj
    exact absurd hj (Finset.notMem_empty j)
  have hoptR : (0 : ℝ) < (opt hk σ : ℝ) := by exact_mod_cast hopt_pos
  have hbound := hmain hk σ ω
  rw [div_le_iff₀ hoptR]
  have hsqrt_id : Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ))) * (opt hk σ : ℝ) =
      Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
    calc Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ))) * (opt hk σ : ℝ)
        = Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ))) *
            Real.sqrt ((opt hk σ : ℝ) ^ 2) := by rw [Real.sqrt_sq hoptR.le]
      _ = Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ)) * (opt hk σ : ℝ) ^ 2) :=
          (Real.sqrt_mul (div_nonneg (totalLoss_nonneg σ ω) (by positivity)) _).symm
      _ = Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
          congr 1; field_simp [hoptR.ne']
  calc alternatingOracleExpectedCost hk σ ω
      ≤ C₁ * (opt hk σ : ℝ) + C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := hbound
    _ ≤ max C₁ C₂ * (opt hk σ : ℝ) +
          max C₁ C₂ * Real.sqrt (totalLoss σ ω * (opt hk σ : ℝ) / (k : ℝ)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C₁ C₂ * (1 + Real.sqrt (totalLoss σ ω / ((k : ℝ) * (opt hk σ : ℝ)))) *
          (opt hk σ : ℝ) := by
        rw [← hsqrt_id]; ring

end MainBounds

end Papers.arxiv_2410_01760
