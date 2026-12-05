module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Dirichlet
public import Papers.arxiv_2407_15533.OddDirichlet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Self-Repellent Branching Random Walk: Frozen-Dirichlet Upper Bound

Formalization of Section 3.3 (`\label{ss.optfull}`, lines 1223–1282 of `explosion-arxiv.tex`,
`arXiv:2407.15533`) constructing the frozen-Dirichlet configuration $h^{**}$ that spreads particles
harmonically up to generation $M$ and freezes descendants at their generation-$M$ ancestors
thereafter, yielding the $(\beta\varepsilon)^{2/3} 2^{4N/3}$ upper bound on the minimal total
cost. Formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.freezeConfig`: configuration extending `dirichletSol u M` up to
  generation $M$ by holding every descendant at `dirichletSol u M (z.take M)`.
* `Papers.arxiv_2407_15533.spreadCost_freezeConfig`: identity
  $S_{\mathrm{spr}}(h^{**}, \mathbb{T}^{(N)}) = S_{\mathrm{spr}}(\mathrm{dirichletSol}\ u\ M,
  \mathbb{T}^{(M)})$ for $M \le N$.
* `Papers.arxiv_2407_15533.repulsionCost_freezeConfig_linearBoundary`,
  `Papers.arxiv_2407_15533.totalCost_freezeConfig_linearBoundary_eq`,
  `Papers.arxiv_2407_15533.totalCost_freezeConfig_linearBoundary_asymptotic`,
  `Papers.arxiv_2407_15533.totalCost_freezeConfig_linearBoundary_le`: exact repulsion cost
  $\beta \cdot \frac{2}{3}(2^{2N-M+1} + 2^M - 3 \cdot 2^N)$, exact decomposition, $O(\varepsilon^2
  M^2 2^M)$ asymptotic expansion, and uniform upper bound.
* `Papers.arxiv_2407_15533.exists_totalCost_le_const_mul`,
  `Papers.arxiv_2407_15533.totalCost_min_le_const_mul`,
  `Papers.arxiv_2407_15533.totalCost_min_le_of_fixed_params`,
  `Papers.arxiv_2407_15533.totalCost_min_le_source_const`,
  `Papers.arxiv_2407_15533.totalCost_min_le_source_const_of_fixed_params`: non-asymptotic and
  large-$N$ upper bounds on the minimal total cost with constant $3$ and Lemma
  `\label{upperbound.1}`'s exact stated constant $(16/3)^{1/3}(\frac{4}{3} +
  \frac{2}{8}(16/3)^{1/3})$.

## Source correspondence

* `\label{almost-opt.1}` (lines 1241–1275): `freezeConfig`, `spreadCost_freezeConfig`,
  `repulsionCost_freezeConfig_linearBoundary`, `totalCost_freezeConfig_linearBoundary_eq`,
  `totalCost_freezeConfig_linearBoundary_asymptotic`, `totalCost_freezeConfig_linearBoundary_le`.
* `\label{upperbound.1}`, `\label{upperbound.2}` (lines 1226–1282):
  `exists_totalCost_le_const_mul`, `totalCost_min_le_const_mul`,
  `totalCost_min_le_of_fixed_params`, `totalCost_min_le_source_const`,
  `totalCost_min_le_source_const_of_fixed_params`.

## Formalization Notes

* In `\label{upperbound.1}` (`explosion-arxiv.tex` lines 1228–1281), the source omits the
  parameter-window condition $2^{-2N} \le \beta/\varepsilon^2 \le 2^N$ needed for the optimal
  freezing time $M \approx \frac{2N}{3} + \frac{1}{3}\log_2(\beta/\varepsilon^2)$ to lie in
  $[1, N]$, and omits the $\frac{1}{2}$ factor from `\label{spread}` (whose true continuous
  optimization minimum is $\frac{3}{4}(4/3)^{2/3} \approx 0.9086$), while computing the stated
  constant $(16/3)^{1/3}(\frac{4}{3} + \frac{2}{8}(16/3)^{1/3}) \approx 3.0927$ via a sign slip
  on $(16/3)^{-1/3}$. Because $3 < 3.0927$, the literal inequality `\label{upperbound.2}` holds;
  we establish both the tightened uniform bound $3 (\beta\varepsilon)^{2/3} 2^{4N/3}$ and the
  literal `\label{upperbound.2}` constant across the parameter window and for all sufficiently
  large $N$ at fixed $\beta, \varepsilon > 0$.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Frozen-Dirichlet configuration and spread-out cost invariance -/

/-- Frozen-Dirichlet configuration $h^{**}$: follows `dirichletSol u M` up to generation `M` and
keeps all descendants at generation `> M` fixed at their generation-`M` ancestor position
`dirichletSol u M (z.take M)`. -/
noncomputable def freezeConfig (u : List Bool → ℝ) (M : ℕ) (z : List Bool) : ℝ :=
  dirichletSol u M (z.take M)

/-- Unfolding identity for `freezeConfig`. -/
theorem freezeConfig_def (u : List Bool → ℝ) (M : ℕ) (z : List Bool) :
    freezeConfig u M z = dirichletSol u M (z.take M) := by rfl

/-- At the root `[]`, `freezeConfig u M [] = 0`. -/
@[simp, grind =]
theorem freezeConfig_nil (u : List Bool → ℝ) (M : ℕ) : freezeConfig u M [] = 0 := by
  simp [freezeConfig_def]

/-- On words of length at most `M`, `freezeConfig u M z` coincides with `dirichletSol u M z`. -/
theorem freezeConfig_of_length_le (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz : z.length ≤ M) :
    freezeConfig u M z = dirichletSol u M z := by
  rw [freezeConfig_def, List.take_of_length_le hz]

/-- For `M < z.length`, `freezeConfig u M z = freezeConfig u M z.dropLast`. -/
theorem freezeConfig_eq_dropLast_of_length_gt (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz : M < z.length) :
    freezeConfig u M z = freezeConfig u M z.dropLast := by
  rw [freezeConfig_def, freezeConfig_def, List.dropLast_eq_take, List.take_take,
    Nat.min_eq_left (by omega)]

/-- Freezing descendants after generation `M` incurs zero additional spread-out cost:
`spreadCost (freezeConfig u M) N = spreadCost (dirichletSol u M) M` for `M ≤ N`. -/
theorem spreadCost_freezeConfig (u : List Bool → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    spreadCost (freezeConfig u M) N = spreadCost (dirichletSol u M) M := by
  rw [spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr]
  congr 1
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  rw [show Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union hdisj]
  have hfirst :
      ∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n, (freezeConfig u M z - freezeConfig u M z.dropLast) ^ 2 =
      ∑ n ∈ Finset.Icc 1 M,
        ∑ z ∈ binGen n, (dirichletSol u M z - dirichletSol u M z.dropLast) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hzlen : z.length = n := mem_binGen_iff.mp hz
    rw [freezeConfig_of_length_le u (by omega),
      freezeConfig_of_length_le u (by simp [hzlen]; omega)]
  have hsecond :
      ∑ n ∈ Finset.Icc (M + 1) N,
        ∑ z ∈ binGen n, (freezeConfig u M z - freezeConfig u M z.dropLast) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun z hz ↦ ?_
    have hnM : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hzlen : z.length = n := mem_binGen_iff.mp hz
    rw [freezeConfig_eq_dropLast_of_length_gt u (by omega), sub_self, sq, mul_zero]
  rw [hfirst, hsecond, add_zero]

/-! ### Exact repulsion cost after freezing the equispaced linear profile -/

private lemma collisionCountAt_freezeConfig_linearBoundary_add (M k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    collisionCountAt (freezeConfig (linearBoundary M ε) M) ε (M + k) =
      2 ^ M * (2 ^ k * (2 ^ k - 1)) := by
  let hStar := freezeConfig (linearBoundary M ε) M
  let P := (binGen (M + k) ×ˢ binGen (M + k)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ |hStar p.1 - hStar p.2| < ε)
  let Q := ((binGen M ×ˢ binGen k) ×ˢ (binGen M ×ˢ binGen k)).filter
    (fun q ↦ q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2)
  rw [collisionCountAt_def, ← Finset.sum_product', ← Finset.card_filter]
  change P.card = 2 ^ M * (2 ^ k * (2 ^ k - 1))
  have hcard_P : P.card = Q.card := by
    refine Finset.card_bij (fun p _ ↦ ((p.1.take M, p.1.drop M), (p.2.take M, p.2.drop M)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨hp1, hp2⟩, hpne, hpdist⟩ := hp
      have hp1len : p.1.length = M + k := mem_binGen_iff.mp hp1
      have hp2len : p.2.length = M + k := mem_binGen_iff.mp hp2
      have htake1 : p.1.take M ∈ binGen M := mem_binGen_iff.mpr (by simp [hp1len])
      have htake2 : p.2.take M ∈ binGen M := mem_binGen_iff.mpr (by simp [hp2len])
      have hdrop1 : p.1.drop M ∈ binGen k := mem_binGen_iff.mpr (by simp [hp1len])
      have hdrop2 : p.2.drop M ∈ binGen k := mem_binGen_iff.mpr (by simp [hp2len])
      have hsame : p.1.take M = p.2.take M := by
        by_contra hne_w
        have hsep := abs_sub_linearDirichletSol_ge hε le_rfl htake1 htake2 hne_w
        dsimp only [hStar, freezeConfig] at hpdist
        rw [← eq_dirichletSol_of_isTreeHarmonic (isTreeHarmonic_linearDirichletSol M ε)
            (by simp [hp1len]),
          ← eq_dirichletSol_of_isTreeHarmonic (isTreeHarmonic_linearDirichletSol M ε)
            (by simp [hp2len])] at hpdist
        linarith
      refine ⟨⟨⟨htake1, hdrop1⟩, ⟨htake2, hdrop2⟩⟩, hsame, fun hdrop_eq ↦ hpne ?_⟩
      rw [← List.take_append_drop M p.1, ← List.take_append_drop M p.2, hsame, hdrop_eq]
    · simp only [Prod.mk.injEq] at heq
      ext1
      · rw [← List.take_append_drop M p₁.1, ← List.take_append_drop M p₂.1, heq.1.1, heq.1.2]
      · rw [← List.take_append_drop M p₁.2, ← List.take_append_drop M p₂.2, heq.2.1, heq.2.2]
    · simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      obtain ⟨⟨⟨hw1, hy1⟩, ⟨hw2, hy2⟩⟩, hweq, hyne⟩ := hq
      have hw1len : q.1.1.length = M := mem_binGen_iff.mp hw1
      have hw2len : q.2.1.length = M := mem_binGen_iff.mp hw2
      have hy1len : q.1.2.length = k := mem_binGen_iff.mp hy1
      have hy2len : q.2.2.length = k := mem_binGen_iff.mp hy2
      refine ⟨⟨q.1.1 ++ q.1.2, q.2.1 ++ q.2.2⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · exact append_mem_binGen hw1 hy1
      · exact append_mem_binGen hw2 hy2
      · intro happ
        have hdrop := congrArg (List.drop M) happ
        rw [List.drop_left' hw1len, List.drop_left' hw2len] at hdrop
        exact hyne hdrop
      · dsimp only [hStar, freezeConfig]
        rw [List.take_left' hw1len, List.take_left' hw2len, hweq, sub_self, abs_zero]
        exact hε
      · ext1 <;> ext1
        · exact List.take_left' hw1len
        · exact List.drop_left' hw1len
        · exact List.take_left' hw2len
        · exact List.drop_left' hw2len
  let R := (binGen M).sigma fun _ ↦ (binGen k ×ˢ binGen k).filter (fun p ↦ p.1 ≠ p.2)
  have hcard_Q : Q.card = R.card := by
    refine Finset.card_bij (fun q _ ↦ ⟨q.1.1, (q.1.2, q.2.2)⟩)
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun r hr ↦ ?_)
    · simp only [Q, R, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
      exact ⟨hq.1.1.1, ⟨hq.1.1.2, hq.1.2.2⟩, hq.2.2⟩
    · simp only [Q, Finset.mem_filter] at hq₁ hq₂
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      ext1 <;> ext1
      · exact heq.1
      · exact heq.2.1
      · rw [← hq₁.2.1, ← hq₂.2.1, heq.1]
      · exact heq.2.2
    · simp only [Q, R, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hr ⊢
      refine ⟨((r.1, r.2.1), (r.1, r.2.2)), ⟨⟨⟨hr.1, hr.2.1.1⟩, ⟨hr.1, hr.2.1.2⟩⟩, rfl,
        hr.2.2⟩, rfl⟩
  have hcard_off : ((binGen k ×ˢ binGen k).filter (fun p ↦ p.1 ≠ p.2)).card =
      2 ^ k * (2 ^ k - 1) := by
    have hpart : ((binGen k ×ˢ binGen k).filter (fun p ↦ p.1 ≠ p.2)).card +
        ((binGen k ×ˢ binGen k).filter (fun p ↦ ¬ p.1 ≠ p.2)).card =
        (binGen k ×ˢ binGen k).card := Finset.card_filter_add_card_filter_not _
    have hdiag : ((binGen k ×ˢ binGen k).filter (fun p ↦ ¬ p.1 ≠ p.2)).card = 2 ^ k := by
      have heq : (binGen k ×ˢ binGen k).filter (fun p ↦ ¬ p.1 ≠ p.2) =
          (binGen k).image (fun y ↦ (y, y)) := by
        ext ⟨y₁, y₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hy₁, _⟩, rfl⟩; exact ⟨y₁, hy₁, rfl, rfl⟩
        · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨⟨hy, hy⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_binGen]
    rw [Finset.card_product, card_binGen, hdiag] at hpart
    have hle : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_self _
    have hsub : 2 ^ k * 2 ^ k - 2 ^ k = 2 ^ k * (2 ^ k - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hcard_P, hcard_Q]
  simp only [R, Finset.card_sigma, Finset.sum_const, card_binGen, smul_eq_mul, hcard_off]

private lemma sum_Icc_two_pow_frozen (M D : ℕ) :
    3 * ∑ k ∈ Finset.Icc 1 D, (2 : ℝ) ^ M * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1)) =
      2 * ((2 : ℝ) ^ (M + 2 * D + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ (M + D)) := by
  induction D with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
      Nat.add_zero]
    rw [pow_succ']
    ring
  | succ D ih =>
    rw [show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add, ih]
    have hp1 : (2 : ℝ) ^ (M + 2 * (D + 1) + 1) = 4 * (2 : ℝ) ^ (M + 2 * D + 1) := by
      rw [show M + 2 * (D + 1) + 1 = (M + 2 * D + 1) + 2 by omega, pow_add]; norm_num; ring
    have hp2 : (2 : ℝ) ^ (M + (D + 1)) = 2 * (2 : ℝ) ^ (M + D) := by
      rw [show M + (D + 1) = (M + D) + 1 by omega, pow_succ']
    have hp3 : (2 : ℝ) ^ M * ((2 : ℝ) ^ (D + 1) * (2 : ℝ) ^ (D + 1)) =
        2 * (2 : ℝ) ^ (M + 2 * D + 1) := by
      rw [← pow_add, ← pow_add, show M + (D + 1 + (D + 1)) = (M + 2 * D + 1) + 1 by omega,
        pow_succ']
    have hp4 : (2 : ℝ) ^ M * (2 : ℝ) ^ (D + 1) = 2 * (2 : ℝ) ^ (M + D) := by
      rw [← pow_add, show M + (D + 1) = (M + D) + 1 by omega, pow_succ']
    rw [hp1, hp2]
    calc 3 * ((2 : ℝ) ^ M * ((2 : ℝ) ^ (D + 1) * ((2 : ℝ) ^ (D + 1) - 1))) +
          2 * ((2 : ℝ) ^ (M + 2 * D + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ (M + D))
        = 3 * ((2 : ℝ) ^ M * ((2 : ℝ) ^ (D + 1) * (2 : ℝ) ^ (D + 1))) -
            3 * ((2 : ℝ) ^ M * (2 : ℝ) ^ (D + 1)) +
            2 * ((2 : ℝ) ^ (M + 2 * D + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ (M + D)) := by ring
      _ = 3 * (2 * (2 : ℝ) ^ (M + 2 * D + 1)) - 3 * (2 * (2 : ℝ) ^ (M + D)) +
            2 * ((2 : ℝ) ^ (M + 2 * D + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ (M + D)) := by
          rw [hp3, hp4]
      _ = _ := by ring

/-- Exact repulsion cost of the frozen equispaced linear configuration
`freezeConfig (linearBoundary M ε) M` at horizon `N` for `1 ≤ M ≤ N` and `0 < ε`. -/
theorem repulsionCost_freezeConfig_linearBoundary {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    repulsionCost (freezeConfig (linearBoundary M ε) M) β ε N =
      β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) := by
  let hStar := freezeConfig (linearBoundary M ε) M
  rw [repulsionCost_def, totalCollisionTime_def, Nat.cast_sum]
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  rw [show Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union hdisj]
  have hlow_zero :
      ∑ n ∈ Finset.Icc 1 M, (collisionCountAt hStar ε n : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hcongr : collisionCountAt hStar ε n =
        collisionCountAt (linearDirichletSol M ε) ε n :=
      collisionCountAt_congr fun z hz ↦ by
        have hzlen : z.length = n := mem_binGen_iff.mp hz
        have hzle : z.length ≤ M := by omega
        exact (freezeConfig_of_length_le (linearBoundary M ε) hzle).trans
          (eq_dirichletSol_of_isTreeHarmonic (isTreeHarmonic_linearDirichletSol M ε) hzle).symm
    rw [hcongr, collisionCountAt_linearDirichletSol_eq_zero hε hnM, Nat.cast_zero]
  have hshift :
      ∑ n ∈ Finset.Icc (M + 1) N, (collisionCountAt hStar ε n : ℝ) =
      ∑ k ∈ Finset.Icc 1 (N - M), (2 : ℝ) ^ M * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1)) := by
    refine Finset.sum_bij (fun n _ ↦ n - M)
      (fun n hn ↦ by
        have := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        exact ⟨M + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun n hn ↦ by
        have hn' := Finset.mem_Icc.mp hn
        have hmk : M + (n - M) = n := by omega
        have hcol := collisionCountAt_freezeConfig_linearBoundary_add M (n - M) hε
        rw [hmk] at hcol
        rw [hcol, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
  rw [hlow_zero, zero_add, hshift]
  have hsum := sum_Icc_two_pow_frozen M (N - M)
  rw [show M + 2 * (N - M) + 1 = 2 * N - M + 1 by omega,
    show M + (N - M) = N by omega] at hsum
  calc β * ∑ k ∈ Finset.Icc 1 (N - M), (2 : ℝ) ^ M * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1))
      = (β / 3) * (3 * ∑ k ∈ Finset.Icc 1 (N - M),
          (2 : ℝ) ^ M * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1))) := by ring
    _ = (β / 3) * (2 * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N)) := by
        rw [hsum]
    _ = β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) := by
        ring

/-- Exact combined energy decomposition of `freezeConfig (linearBoundary M ε) M` in terms of
`spreadCost (oddDirichletSol M ε) M` (`1 ≤ M ≤ N`, `0 < ε`). -/
theorem totalCost_freezeConfig_linearBoundary_eq {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    totalCost (freezeConfig (linearBoundary M ε) M) β ε N =
      spreadCost (oddDirichletSol M ε) M +
        β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) := by
  rw [totalCost_def, spreadCost_freezeConfig (linearBoundary M ε) hMN,
    repulsionCost_freezeConfig_linearBoundary hM hMN β hε,
    spreadCost_congr_of_length_le fun z hz ↦
      (eq_dirichletSol_of_isTreeHarmonic (isTreeHarmonic_linearDirichletSol M ε) hz).symm,
    spreadCost_oddDirichletSol_eq_linear]

/-- Leading-order asymptotic expansion of `totalCost (freezeConfig (linearBoundary M ε) M) β ε N`
(`\label{almost-opt.1}` with the $\frac{1}{2}$ factor repaired per `\label{conjecture.2}`). -/
theorem totalCost_freezeConfig_linearBoundary_asymptotic {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |totalCost (freezeConfig (linearBoundary M ε) M) β ε N -
      (ε ^ 2 * (2 : ℝ) ^ (2 * M - 4) +
        β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N))| ≤
      4 * ε ^ 2 * ((M : ℝ) ^ 2 + 1) * (2 : ℝ) ^ M := by
  rw [totalCost_freezeConfig_linearBoundary_eq hM hMN β hε]
  have hasymp := spreadCost_oddDirichletSol_asymptotic hM ε
  simpa [add_sub_add_right_eq_sub] using hasymp

/-- Total cost upper bound for `freezeConfig (linearBoundary M ε) M` (`1 ≤ M ≤ N`, `0 < ε`). -/
theorem totalCost_freezeConfig_linearBoundary_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    totalCost (freezeConfig (linearBoundary M ε) M) β ε N ≤
      ε ^ 2 * (2 : ℝ) ^ (2 * M - 2) +
        β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) := by
  rw [totalCost_def, spreadCost_freezeConfig (linearBoundary M ε) hMN,
    repulsionCost_freezeConfig_linearBoundary hM hMN β hε]
  have hdir : spreadCost (dirichletSol (linearBoundary M ε) M) M =
      spreadCost (linearDirichletSol M ε) M :=
    spreadCost_congr_of_length_le fun z hz ↦
      (eq_dirichletSol_of_isTreeHarmonic (isTreeHarmonic_linearDirichletSol M ε) hz).symm
  rw [hdir]
  have hspr := spreadCost_linearDirichletSol_le M ε
  linarith

/-! ### Universal upper bound on the minimal total cost -/

private lemma rpow_scale_cubed' {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 =
      (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := by
  have h1 : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (2 * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (N : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, h1, h2]

private lemma eps_sq_mul_rpow_scale_sq' {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (N : ℕ) :
    ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 =
      (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hpow2 : ((2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [mul_pow, hpow2, ← mul_assoc]
  congr 1
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have hlhs : (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (β * ε) ^ 2 := by
    have hcube : ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = β / ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (ε ^ 2 * ((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3
        = (ε ^ 2) ^ 3 * (((β / ε ^ 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by ring
      _ = (ε ^ 2) ^ 3 * (β / ε ^ 2) ^ 2 := by rw [hcube]
      _ = (β * ε) ^ 2 := by field_simp [hε.ne']
  have hrhs : ((β * ε) ^ ((2 : ℝ) / 3)) ^ 3 = (β * ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  dsimp only
  rw [hlhs, hrhs]

/-- Existence of a rooted configuration achieving total cost at most
`3 * (β * ε) ^ (2 / 3) * 2 ^ (4 * N / 3)` across the parameter window
`2 ^ (-(2 * N : ℤ)) ≤ β / ε ^ 2 ≤ 2 ^ (N : ℤ)`. -/
theorem exists_totalCost_le_const_mul {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ)) :
    ∃ h : List Bool → ℝ, h [] = 0 ∧
      totalCost h β ε N ≤
        3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  let x : ℝ := (β / ε ^ 2) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) * (N : ℝ) / 3)
  have hx_pos : 0 < x := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hx3 : x ^ 3 = (β / ε ^ 2) * (2 : ℝ) ^ (2 * N) := rpow_scale_cubed' hβ hε N
  have hx_ge_one : 1 ≤ x := by
    have h1 : (1 : ℝ) ^ 3 ≤ x ^ 3 := by
      rw [one_pow, hx3]
      have hmul := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ (-(2 * (N : ℤ))) * (2 : ℝ) ^ (2 * N) = 1 := by
        rw [← zpow_natCast (2 : ℝ) (2 * N), ← zpow_add₀ (by norm_num)]
        have hexp : -(2 * (N : ℤ)) + ((2 * N : ℕ) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero]
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  have hx_le_two_pow : x ≤ (2 : ℝ) ^ N := by
    have h1 : x ^ 3 ≤ ((2 : ℝ) ^ N) ^ 3 := by
      rw [hx3]
      have hmul := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * N))
      have hpow : (2 : ℝ) ^ (N : ℤ) * (2 : ℝ) ^ (2 * N) = ((2 : ℝ) ^ N) ^ 3 := by
        rw [zpow_natCast, ← pow_add, ← pow_mul]
        congr 1
        omega
      linarith
    exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h1
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ x ≤ (2 : ℝ) ^ m := ⟨N, hN, hx_le_two_pow⟩
  let M : ℕ := Nat.find hex
  have hM_spec : 1 ≤ M ∧ x ≤ (2 : ℝ) ^ M := Nat.find_spec hex
  have hM1 : 1 ≤ M := hM_spec.1
  have hx_le_M : x ≤ (2 : ℝ) ^ M := hM_spec.2
  have hMN : M ≤ N := Nat.find_min' hex ⟨hN, hx_le_two_pow⟩
  have hM_pred_le : (2 : ℝ) ^ (M - 1) ≤ x := by
    rcases eq_or_lt_of_le hM1 with h1 | hgt1
    · rw [← h1, Nat.sub_self, pow_zero]
      exact hx_ge_one
    · have hlt : M - 1 < M := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact (hnot (by omega)).le
  refine ⟨freezeConfig (linearBoundary M ε) M, freezeConfig_nil _ _, ?_⟩
  have htot := totalCost_freezeConfig_linearBoundary_le hM1 hMN β hε
  have hscale : ε ^ 2 * x ^ 2 = (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) :=
    eps_sq_mul_rpow_scale_sq' hβ hε N
  have hspr_bound : ε ^ 2 * (2 : ℝ) ^ (2 * M - 2) ≤
      1 * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := by
    have hp : (2 : ℝ) ^ (2 * M - 2) = ((2 : ℝ) ^ (M - 1)) ^ 2 := by
      rw [← pow_mul, show (M - 1) * 2 = 2 * M - 2 by omega]
    have hsq : ((2 : ℝ) ^ (M - 1)) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_pred_le 2
    rw [hp, ← hscale]
    nlinarith [sq_nonneg ε]
  have hrep_bound :
      β * (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N) ≤
      2 * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := by
    have h2M_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * N - M) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp_succ : (2 : ℝ) ^ (2 * N - M + 1) = 2 * (2 : ℝ) ^ (2 * N - M) := pow_succ' 2 _
    have h3N_nn : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ N := by positivity
    have hbracket : (2 : ℝ) ^ (2 * N - M + 1) + (2 : ℝ) ^ M - 3 * (2 : ℝ) ^ N ≤
        3 * (2 : ℝ) ^ (2 * N - M) := by linarith
    have hprod_2N : (2 : ℝ) ^ (2 * N - M) * (2 : ℝ) ^ M = (2 : ℝ) ^ (2 * N) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : M ≤ 2 * N)]
    have hdiv_le : (2 : ℝ) ^ (2 * N - M) ≤ (2 : ℝ) ^ (2 * N) / x := by
      rw [le_div_iff₀ hx_pos, ← hprod_2N]
      exact mul_le_mul_of_nonneg_left hx_le_M (by positivity)
    have hrel : β * ((2 : ℝ) ^ (2 * N) / x) = ε ^ 2 * x ^ 2 := by
      have hcube_eq : ε ^ 2 * x ^ 3 = β * (2 : ℝ) ^ (2 * N) := by
        rw [hx3]
        field_simp [hε.ne']
      apply mul_left_cancel₀ hx_pos.ne'
      calc x * (β * ((2 : ℝ) ^ (2 * N) / x))
          = β * (2 : ℝ) ^ (2 * N) := by field_simp [hx_pos.ne']
        _ = ε ^ 2 * x ^ 3 := hcube_eq.symm
        _ = x * (ε ^ 2 * x ^ 2) := by ring
    rw [← hscale]
    nlinarith
  rw [mul_assoc]
  linarith

/-- Non-asymptotic upper bound on any global minimizer's total cost. -/
theorem totalCost_min_le_const_mul {hStar : List Bool → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ))
    (hmin : IsCostMinimizer hStar β ε N) :
    totalCost hStar β ε N ≤
      3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  obtain ⟨h, _, hcost⟩ := exists_totalCost_le_const_mul hβ hε hN hlo hhi
  exact (isCostMinimizer_iff.mp hmin h).trans hcost

/-- Asymptotic large-`N` version of the upper bound on global minimizers for fixed positive
parameters `β, ε > 0`. -/
theorem totalCost_min_le_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, IsCostMinimizer hStar β ε N →
      totalCost hStar β ε N ≤
        3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
  have hr_pos : 0 < β / ε ^ 2 := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (β / ε ^ 2)⁻¹
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (β / ε ^ 2)
  refine ⟨max 1 (max M₁ M₂), fun N hN hStar hmin ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNM₁ : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM₂ : M₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2 := by
    have hpow : (β / ε ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * N) := by
      have h1 : (M₁ : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
        have hnat : M₁ ≤ 2 ^ (2 * N) :=
          le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      linarith
    have hinv := inv_anti₀ (inv_pos.mpr hr_pos) hpow
    rw [inv_inv, ← zpow_natCast (2 : ℝ) (2 * N), ← zpow_neg] at hinv
    simpa using hinv
  have hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ) := by
    have hnat : M₂ ≤ 2 ^ N :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) hNM₂)
    have hreal : (M₂ : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hnat
    rw [zpow_natCast]
    linarith
  exact totalCost_min_le_const_mul hβ hε hN1 hlo hhi hmin

private lemma three_le_upperbound_source_const :
    (3 : ℝ) ≤
      (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have h1 : (172 / 100 : ℝ) < (16 / 3 : ℝ) ^ ((1 : ℝ) / 3) := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    have hr : ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 16 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hr]
    norm_num
  nlinarith

/-- Non-asymptotic form of Lemma `\label{upperbound.1}` with the exact
stated source constant `(16/3)^(1/3) * (4/3 + (2/8) * (16/3)^(1/3))`. -/
theorem totalCost_min_le_source_const {hStar : List Bool → ℝ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) (hlo : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ β / ε ^ 2)
    (hhi : β / ε ^ 2 ≤ (2 : ℝ) ^ (N : ℤ))
    (hmin : IsCostMinimizer hStar β ε N) :
    totalCost hStar β ε N ≤
      (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((2 : ℝ) / 3) *
        ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) := by
  have hmin_le := totalCost_min_le_const_mul hβ hε hN hlo hhi hmin
  have hscale_nn : 0 ≤ (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right three_le_upperbound_source_const hscale_nn
  have hrew : 3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) =
      3 * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := mul_assoc _ _ _
  have hrhs : (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((2 : ℝ) / 3) *
        ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) =
      ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) *
        ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := by ring
  rw [hrhs]
  exact hmin_le.trans (hrew ▸ hmul)

/-- Large-`N` fixed-parameter form of Lemma `\label{upperbound.1}` with
the exact stated source constant `(16/3)^(1/3) * (4/3 + (2/8) * (16/3)^(1/3))`. -/
theorem totalCost_min_le_source_const_of_fixed_params {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hStar : List Bool → ℝ, IsCostMinimizer hStar β ε N →
      totalCost hStar β ε N ≤
        (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((2 : ℝ) / 3) *
          ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) *
            (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) := by
  obtain ⟨N₀, hN₀⟩ := totalCost_min_le_of_fixed_params hβ hε
  refine ⟨N₀, fun N hN hStar hmin ↦ ?_⟩
  have hmin_le := hN₀ N hN hStar hmin
  have hscale_nn : 0 ≤ (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right three_le_upperbound_source_const hscale_nn
  have hrew : 3 * (β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) =
      3 * ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := mul_assoc _ _ _
  have hrhs : (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3) * (β * ε) ^ ((2 : ℝ) / 3) *
        ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) =
      ((16 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (4 / 3 + (2 / 8) * (16 / 3 : ℝ) ^ ((1 : ℝ) / 3))) *
        ((β * ε) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) * (N : ℝ) / 3)) := by ring
  rw [hrhs]
  exact hmin_le.trans (hrew ▸ hmul)

end Papers.arxiv_2407_15533
