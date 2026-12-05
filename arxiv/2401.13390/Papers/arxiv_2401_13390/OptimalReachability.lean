module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kiefer, Richard Mayr, Mahsa
   Shirmohammadi, Patrick Totzke, "Memoryless Strategies in Stochastic Reachability Games",
   arXiv:2401.13390 (v1), https://arxiv.org/abs/2401.13390v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Papers.arxiv_2401_13390.RedirectedReachability

/-!
# Memoryless Optimal and $\varepsilon$-Optimal Strategies in Stochastic Reachability Games

Formalizes Section 6 (*Proof of Theorem 1*, `esparza.tex:943-1019`) and Theorem 1 (`theorem:main`,
`esparza.tex:731-734`) of *Memoryless Strategies in Stochastic Reachability Games*
(`arXiv:2401.13390v1`):

- **Uniform gift gap (`exists_uniform_gift_gap`, `esparza.tex:944-952`)**: Because $S_0$ and
  Min's action sets are finite, there exists $\gamma > 0$ such that every non-value-preserving
  Min action $b$ against $\sigma_0(s)$ at $s \in S_0$ increases expected value by at least
  $\gamma$.
- **Unique-zero-sink specialization (`exists_memoryless_opt_of_unique_zeroVal`,
  `esparza.tex:943-1019`)**: When $\mathrm{val}^{-1}(0) = \{\bot\}$, combining $\sigma_0$ on
  $S_0$ (with leak $\varepsilon_1$ on value-increasing Min actions) and a finite-support
  $\varepsilon_1$-optimal strategy on the redirected game $\mathcal{G}_1$ (with leak $\delta_3$)
  produces a memoryless strategy that is optimal from every $s \in S_0$ and
  $\varepsilon$-optimal from every $s \in S$.
- **Theorem 1 (`exists_memoryless_isEpsOptimalMax_and_isOptimalMax_reachTarget`, `theorem:main`,
  `esparza.tex:731-734`)**: In every finite-state concurrent reachability game where Min's
  action sets are finite (Max's action sets may be countably infinite), for every $\varepsilon > 0$
  there exists a single memoryless strategy $\sigma$ for Max that is $\varepsilon$-optimal from
  every state $s \in S$ and simultaneously optimal from every state $s \in S$ from which Max has
  an optimal strategy.

## Main declarations

- `Papers.arxiv_2401_13390.exists_memoryless_opt_of_unique_zeroVal`
- `Papers.arxiv_2401_13390.exists_memoryless_isEpsOptimalMax_and_isOptimalMax_reachTarget`

## Source correspondence

Corresponds to Theorem 1 (`theorem:main`, `esparza.tex:731-734`) and Section 6
(`esparza.tex:943-1019`) of `esparza.tex` (`arXiv:2401.13390v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Papers.arxiv_2401_13390

section OptimalReachabilityProof

universe u v w

variable {S : Type u}

private lemma abs_playProb_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    |playProb G s σ π E| ≤ 1 :=
  abs_le.mpr ⟨by linarith [playProb_nonneg G s σ π E], playProb_le_one G s σ π E⟩

private lemma playProb_univ (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) :
    playProb G s σ π Set.univ = 1 := by
  rw [← Set.compl_empty, playProb_compl G s σ π MeasurableSet.empty]
  simp [playProb_def]

private lemma expect_playProb_eq_const (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (μ : PMF S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) (c : ℝ)
    (hE : ∀ s₁ : S, playProb G s₁ σ π E = c) :
    expect μ (fun s₁ ↦ playProb G s₁ σ π E) = c := by
  simp_rw [hE, expect_const]

private lemma measurableSet_step_at {G : ConcurrentGame.{u, v, w} S}
    (k : ℕ) (P : Step G → Prop) :
    MeasurableSet {ω : Play G | P (ω k)} :=
  (measurable_pi_apply k) trivial

private lemma expect_sub_const_right {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (c : ℝ) : expect μ (fun x ↦ f x - c) = expect μ f - c := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf μ.support_nonempty.some)
  rw [expect_sub μ (C := C + |c|) (fun x ↦ (hf x).trans (by linarith [abs_nonneg c]))
    (fun _ ↦ by linarith), expect_const]

private lemma expect_three_le {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f g : A → B → C → ℝ} {M : ℝ} (hf : ∀ a b c, |f a b c| ≤ M) (hg : ∀ a b c, |g a b c| ≤ M)
    (hle : ∀ a b c, f a b c ≤ g a b c) :
    expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) ≤
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (g a b))) :=
  expect_le_of_le α (C := M) (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b))
    (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hg a b)) fun a ↦
    expect_le_of_le β (C := M) (fun b ↦ abs_expect_le _ (hf a b))
      (fun b ↦ abs_expect_le _ (hg a b)) fun b ↦
      expect_le_of_le (γ a b) (C := M) (hf a b) (hg a b) (hle a b)

private lemma expect_three_sub_const {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f : A → B → C → ℝ} {M : ℝ} (hf : ∀ a b c, |f a b c| ≤ M) (c : ℝ) :
    expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (fun s₁ ↦ f a b s₁ - c))) =
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) - c := by
  simp_rw [expect_sub_const_right (γ _ _) (hf _ _) c,
    expect_sub_const_right β (fun b ↦ abs_expect_le _ (hf _ b)) c,
    expect_sub_const_right α (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b)) c]

private lemma expect_mixedTrans_ge_of_pure_ge (G : ConcurrentGame.{u, v, w} S)
    (s : S) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s))
    {v : S → ℝ} {C c : ℝ} (hv : ∀ t, |v t| ≤ C)
    (hpure : ∀ b : G.ActMin s, c ≤ expect (G.mixedTrans s α (PMF.pure b)) v) :
    c ≤ expect (G.mixedTrans s α β) v := by
  rw [G.expect_mixedTrans_eq s α β hv,
    expect_comm α β (fun a b ↦ expect (G.trans s a b) v) (C := C)
      (fun a b ↦ abs_expect_le (G.trans s a b) hv)]
  refine (expect_const β c).symm.trans_le
    (expect_le_of_le β (C := max |c| C)
      (fun _ ↦ le_max_left _ _)
      (fun b ↦ (abs_expect_le α fun a ↦ abs_expect_le (G.trans s a b) hv).trans
        (le_max_right _ _))
      fun b ↦ (hpure b).trans_eq ?_)
  rw [G.expect_mixedTrans_eq s α (PMF.pure b) hv]
  refine tsum_congr fun a ↦ congrArg _ (expect_pure b _)

/-- Uniform gift gap (`esparza.tex:944-952`): across all $s \in S_0$ and all non-value-preserving
Min actions $b \in B(s)$, $\langle p(s, \sigma_0(s), b), \mathrm{val} \rangle - \mathrm{val}(s)$
is bounded below by a uniform constant $\gamma > 0$. -/
private lemma exists_uniform_gift_gap (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top : S)
    (α₀ : (s : S) → PMF (G.ActMax s))
    (hopt : ∀ s ∈ optSet G top, IsOptPreserving G top s (α₀ s)) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      ∀ (s : S), s ∈ optSet G top → ∀ (b : G.ActMin s),
        ¬ IsValuePreserving G top s (α₀ s) b →
        gameVal G (reachTarget G top) s + γ ≤
          expect (G.mixedTrans s (α₀ s) (PMF.pure b)) (gameVal G (reachTarget G top)) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := fun s : S ↦ Fintype.ofFinite (G.ActMin s)
  let P : Finset (Σ s : S, G.ActMin s) :=
    Finset.univ.filter fun p ↦ p.1 ∈ optSet G top ∧ ¬ IsValuePreserving G top p.1 (α₀ p.1) p.2
  let gap : (Σ s : S, G.ActMin s) → ℝ := fun p ↦
    expect (G.mixedTrans p.1 (α₀ p.1) (PMF.pure p.2)) (gameVal G (reachTarget G top)) -
      gameVal G (reachTarget G top) p.1
  by_cases hP : P.Nonempty
  · refine ⟨min 1 (P.inf' hP gap), lt_min zero_lt_one ?_, min_le_left _ _, fun s hs b hnvp ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; intro p hp
      obtain ⟨hs_opt, hnvp⟩ := (Finset.mem_filter.mp hp).2
      have hge := (hopt p.1 hs_opt p.2).1
      have hne : expect (G.mixedTrans p.1 (α₀ p.1) (PMF.pure p.2))
          (gameVal G (reachTarget G top)) ≠ gameVal G (reachTarget G top) p.1 := hnvp
      dsimp only [gap]; linarith [lt_of_le_of_ne hge hne.symm]
    · have hp : (⟨s, b⟩ : Σ s' : S, G.ActMin s') ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hnvp⟩
      have hle := (min_le_right 1 (P.inf' hP gap)).trans (Finset.inf'_le gap hp)
      dsimp only [gap] at hle; linarith
  · refine ⟨1, zero_lt_one, le_rfl, fun s hs b hnvp ↦ ?_⟩
    exfalso; exact hP ⟨⟨s, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hnvp⟩⟩

/-- Auxiliary leaky finite-support safety approximation on the redirected game $\mathcal{G}_1$
(`esparza.tex:960-970`), extracted directly from Proposition 2's construction. -/
private lemma exists_redirected_leaky_safety (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ (sub₁ : (u : RedirectState G top bot) → Set (G.ActMax u.1))
      (hsub₁_ne : ∀ u, (sub₁ u).Nonempty)
      (δ₃ : ℝ) (hδ₃0 : 0 < δ₃) (hδ₃1 : δ₃ ≤ min (1 / 2) ε₁)
      (α₁ : (u : RedirectState G top bot) → PMF (sub₁ u)),
      (∀ u, (sub₁ u).Finite) ∧
      (let G₁ := redirectGame G top bot;
       let G₁_sub := restrictActMax G₁ sub₁ hsub₁_ne;
       let leak₁ : (u : RedirectState G top bot) → G₁_sub.ActMin u → ℝ :=
         fun u _ ↦ @ite ℝ (u = redirectTop G top bot) (Classical.propDecidable _) 0 δ₃;
       let G1_leak := leakToBot G₁_sub (redirectBot G top bot) leak₁
         (fun u _ ↦ (by dsimp only [leak₁]; split_ifs <;> linarith))
         (fun u _ ↦ (by
           dsimp only [leak₁]; have := min_le_left (1 / 2 : ℝ) ε₁; split_ifs <;> linarith));
       let v₁ : RedirectState G top bot → ℝ :=
         gameVal G1_leak (avoidTarget G1_leak (redirectBot G top bot));
       v₁ (redirectTop G top bot) = 1 ∧
       v₁ (redirectBot G top bot) = 0 ∧
       (∀ u, 0 ≤ v₁ u ∧ v₁ u ≤ 1) ∧
       (∀ u, gameVal G (reachTarget G top) u.1 - ε₁ ≤ v₁ u) ∧
       (∀ (u : RedirectState G top bot) (b : G.ActMin u.1),
         v₁ u ≤ expect (G1_leak.mixedTrans u (α₁ u) (PMF.pure b)) v₁)) := by
  classical
  let G₁ := redirectGame G top bot
  let top₁ := redirectTop G top bot
  let bot₁ := redirectBot G top bot
  have htop₁ : G₁.IsSink top₁ := redirectGame_isSink_top G htop
  have hbot₁ : G₁.IsSink bot₁ := redirectGame_isSink_bot G hbot hne
  have hne₁ : top₁ ≠ bot₁ := redirectTop_ne_redirectBot G hne
  have hfinMin₁ : ∀ u : RedirectState G top bot, Finite (G₁.ActMin u) := fun u ↦ hfinMin u.1
  let _ := Fintype.ofFinite (RedirectState G top bot)
  set ε' : ℝ := min (1 / 2) ε₁
  have hε'0 : 0 < ε' := lt_min (by norm_num) hε₁
  have hε'_half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'_le : ε' ≤ ε₁ := min_le_right _ _
  set η₁ : ℝ := ε' / 3; set η₂ : ℝ := ε' / 3; set η₃ : ℝ := ε' / 3
  have hη₁ : 0 < η₁ := div_pos hε'0 (by norm_num)
  have hη₂ : 0 < η₂ := div_pos hε'0 (by norm_num)
  have hη₃ : 0 < η₃ := div_pos hε'0 (by norm_num)
  have hfin_ev : ∀ᶠ k in Filter.atTop, ∀ u ∈ (Finset.univ : Finset (RedirectState G top bot)),
      gameVal G₁ (reachTarget G₁ top₁) u - η₁ < gameVal G₁ (reachWithinTarget G₁ top₁ k) u := by
    rw [Filter.eventually_all_finset]; intro u _
    have htend := tendsto_gameVal_reachWithinSet G₁ {top₁} u
    rw [← gameVal_reachSet_eq_horizonLimitVal G₁ hfinMin₁ {top₁} u] at htend
    exact htend.eventually (lt_mem_nhds (sub_lt_self _ hη₁))
  have hev_all : ∀ᶠ k in Filter.atTop, ∀ u : RedirectState G top bot,
      gameVal G₁ (reachTarget G₁ top₁) u - η₁ < gameVal G₁ (reachWithinTarget G₁ top₁ k) u :=
    hfin_ev.mono fun k hk u ↦ hk u (Finset.mem_univ u)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
  set n : ℕ := max N 1
  have hn_ge_N : N ≤ n := le_max_left N 1
  have hn_pos_nat : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hex_step : ∀ (i : ℕ) (u : RedirectState G top bot),
      ∃ α : PMF (G₁.ActMax u), α.support.Finite ∧
        (u ≠ top₁ → ∀ β : PMF (G₁.ActMin u),
          gameVal G₁ (reachWithinTarget G₁ top₁ (i + 1)) u - η₂ / (n : ℝ) ≤
            expect (G₁.mixedTrans u α β) (gameVal G₁ (reachWithinTarget G₁ top₁ i))) := by
    intro i u
    by_cases hu : u = top₁
    · refine ⟨PMF.pure (G₁.actMax_nonempty u).some, ?_, fun h ↦ (h hu).elim⟩; simp
    · have hfin : ∀ t : RedirectState G top bot, Finite (G₁.ActMax t) ∨ Finite (G₁.ActMin t) :=
        fun t ↦ Or.inr (hfinMin₁ t)
      let vi : RedirectState G top bot → ℝ := gameVal G₁ (reachWithinTarget G₁ top₁ i)
      have hvi_bdd : ∀ t, |vi t| ≤ 1 := fun t ↦
        abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G₁ {top₁} i t],
          gameVal_reachWithinSet_le_one G₁ {top₁} i t⟩
      let K : G₁.ActMax u → G₁.ActMin u → ℝ := fun a b ↦ expect (G₁.trans u a b) vi
      have hK_bdd : ∀ a b, |K a b| ≤ 1 := fun a b ↦ abs_expect_le (G₁.trans u a b) hvi_bdd
      have hbell := gameVal_reachWithinSet_succ_of_not_mem G₁ hfin
        (Set.mem_singleton_iff.not.mpr hu) i
      change gameVal G₁ (reachWithinTarget G₁ top₁ (i + 1)) u =
        ⨆ α, ⨅ β, expect (G₁.mixedTrans u α β) vi at hbell
      simp_rw [expect_mixedTrans_eq_mixedPayoff G₁ u _ _ hvi_bdd] at hbell
      obtain ⟨_, ⟨α₀, rfl⟩, hα₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
        (hbell ▸ sub_lt_self (gameVal G₁ (reachWithinTarget G₁ top₁ (i + 1)) u)
          (half_pos (div_pos hη₂ hn_pos)))
      obtain ⟨α, hα_supp, hα_approx⟩ :=
        exists_finite_support_pmf_approx α₀ K hK_bdd (half_pos (div_pos hη₂ hn_pos))
      refine ⟨α, hα_supp, fun _ β ↦ ?_⟩; rw [hbell]
      have h1 : (⨆ α, ⨅ β, mixedPayoff (fun a b ↦ expect (G₁.trans u a b) vi) α β) -
          (η₂ / (n : ℝ)) / 2 ≤ mixedPayoff K α₀ β :=
        hα₀.le.trans (csInf_le (bddBelow_mixedPayoff K hK_bdd α₀) ⟨β, rfl⟩)
      have h2 := (abs_le.mp (hα_approx β)).1
      rw [expect_mixedTrans_eq_mixedPayoff G₁ u α β hvi_bdd]; linarith
  let α : ℕ → (u : RedirectState G top bot) → PMF (G₁.ActMax u) := fun i u ↦ (hex_step i u).choose
  let sub₁ : (u : RedirectState G top bot) → Set (G.ActMax u.1) :=
    fun u ↦ ⋃ i ∈ Finset.range (n + 1), (α i u).support
  have hsub₁_fin : ∀ u, (sub₁ u).Finite := fun u ↦
    (Finset.range (n + 1)).finite_toSet.biUnion fun i _ ↦ (hex_step i u).choose_spec.1
  have hsub₁_ne : ∀ u, (sub₁ u).Nonempty := fun u ↦ by
    obtain ⟨a₀, ha₀⟩ := (α 0 u).support_nonempty
    exact ⟨a₀, Set.mem_biUnion (Finset.mem_range.mpr (Nat.zero_lt_succ n)) ha₀⟩
  set δ₃ : ℝ := η₃ / (n : ℝ)
  have hδ₃0 : 0 < δ₃ := div_pos hη₃ hn_pos
  have hδ₃1 : δ₃ ≤ ε' := by
    dsimp only [δ₃, η₃]
    have h1 : (ε' / 3) / (n : ℝ) ≤ ε' / 3 := div_le_self (by linarith) hn_ge_one
    linarith
  let G₁_sub := restrictActMax G₁ sub₁ hsub₁_ne
  let leak₁ : (u : RedirectState G top bot) → G₁_sub.ActMin u → ℝ :=
    fun u _ ↦ @ite ℝ (u = redirectTop G top bot) (Classical.propDecidable _) 0 δ₃
  have hleak₁0 : ∀ u b, 0 ≤ leak₁ u b := fun u _ ↦ by
    dsimp only [leak₁]; split_ifs <;> linarith
  have hleak₁1 : ∀ u b, leak₁ u b ≤ 1 := fun u _ ↦ by
    dsimp only [leak₁]; split_ifs <;> linarith
  let G1_leak := leakToBot G₁_sub bot₁ leak₁ hleak₁0 hleak₁1
  have hfinMax₁ : ∀ u : RedirectState G top bot, Finite (G1_leak.ActMax u) :=
    fun u ↦ (hsub₁_fin u).to_subtype
  let v₁ : RedirectState G top bot → ℝ := gameVal G1_leak (avoidTarget G1_leak bot₁)
  have htop₁_sub := restrictActMax_isSink G₁ sub₁ hsub₁_ne htop₁
  have hbot₁_sub := restrictActMax_isSink G₁ sub₁ hsub₁_ne hbot₁
  have htop₁_leak : G1_leak.IsSink top₁ :=
    leakToBot_isSink_of_no_leak G₁_sub bot₁ leak₁ hleak₁0 hleak₁1 htop₁_sub
      fun _ ↦ ite_eq_left rfl
  have hbot₁_leak : G1_leak.IsSink bot₁ :=
    leakToBot_isSink_bot G₁_sub hbot₁_sub leak₁ hleak₁0 hleak₁1
  have hv₁_top : v₁ top₁ = 1 := by
    dsimp only [v₁]
    refine le_antisymm (gameVal_le_one _ _ _) ?_
    let σ₀ : StrategyMax G1_leak := fun h ↦ PMF.pure (G1_leak.actMax_nonempty h.lastState).some
    let π₀ : StrategyMin G1_leak := fun h ↦ PMF.pure (G1_leak.actMin_nonempty h.lastState).some
    let _ : Nonempty (StrategyMax G1_leak) := ⟨σ₀⟩
    let _ : Nonempty (StrategyMin G1_leak) := ⟨π₀⟩
    have h1_le : (1 : ℝ) ≤ sInf (Set.range fun π : StrategyMin G1_leak ↦
        playProb G1_leak top₁ σ₀ π (avoidTarget G1_leak bot₁)) := by
      refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π ↦ ?_)
      let ind : RedirectState G top bot → ℝ := fun u ↦ if u = top₁ then 1 else 0
      have hind_bot : ind bot₁ = 0 := ite_eq_right hne₁.symm
      have hsub : ∀ h : History G1_leak,
          ind h.lastState ≤ expect (G1_leak.mixedTrans h.lastState (σ₀ h) (π h)) ind := by
        rintro ⟨zs, u⟩
        by_cases hh : u = top₁
        · subst hh
          rw [htop₁_leak.mixedTrans, expect_pure]
        · dsimp only [ind]; rw [ite_eq_right hh]
          exact expect_nonneg _ fun v ↦ by split_ifs <;> norm_num
      have hge := playProb_avoidTarget_ge_of_subharmonic G1_leak
        (fun u ↦ by dsimp only [ind]; split_ifs <;> norm_num)
        (fun u ↦ by dsimp only [ind]; split_ifs <;> norm_num)
        hind_bot σ₀ π hsub top₁
      dsimp only [ind] at hge; rwa [ite_eq_left rfl] at hge
    have hbdd : BddAbove (Set.range fun σ : StrategyMax G1_leak ↦
        sInf (Set.range fun π : StrategyMin G1_leak ↦
          playProb G1_leak top₁ σ π (avoidTarget G1_leak bot₁))) :=
      ⟨1, Set.forall_mem_range.mpr fun _ ↦
        csInf_le_of_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ playProb_nonneg _ _ _ _ _⟩
          ⟨π₀, rfl⟩ (playProb_le_one _ _ _ _ _)⟩
    exact h1_le.trans (le_csSup hbdd ⟨σ₀, rfl⟩)
  have hv₁_bot : v₁ bot₁ = 0 := by
    dsimp only [v₁]; rw [avoidTarget_def,
      gameVal_avoidSet_eq_one_sub_dual G1_leak hfinMax₁ {bot₁} bot₁,
      gameVal_reachSet_of_mem G1_leak.dual (Set.mem_singleton bot₁), sub_self]
  have hv₁_bdd : ∀ u, 0 ≤ v₁ u ∧ v₁ u ≤ 1 := fun u ↦
    ⟨gameVal_nonneg G1_leak (avoidTarget G1_leak bot₁) u,
      gameVal_le_one G1_leak (avoidTarget G1_leak bot₁) u⟩
  have hv₁_abs : ∀ u, |v₁ u| ≤ 1 := fun u ↦
    abs_le.mpr ⟨by linarith [(hv₁_bdd u).1], (hv₁_bdd u).2⟩
  have hex_α₁ : ∀ u : RedirectState G top bot, ∃ α_u : PMF (G1_leak.ActMax u),
      ∀ β : PMF (G1_leak.ActMin u), v₁ u ≤ expect (G1_leak.mixedTrans u α_u β) v₁ := by
    intro u
    by_cases hu : u = bot₁
    · subst hu
      refine ⟨PMF.pure (G1_leak.actMax_nonempty bot₁).some, fun β ↦ ?_⟩
      rw [hv₁_bot]; exact expect_nonneg _ fun t ↦ (hv₁_bdd t).1
    · have _ : Finite (G1_leak.ActMax u) := hfinMax₁ u
      let K : G1_leak.ActMax u → G1_leak.ActMin u → ℝ := fun a b ↦ expect (G1_leak.trans u a b) v₁
      have hKbdd : ∀ a b, |K a b| ≤ 1 := fun a b ↦ abs_expect_le (G1_leak.trans u a b) hv₁_abs
      obtain ⟨α_u, hα_u⟩ := exists_isMax_sInf_mixedPayoff_of_finite_left K hKbdd
      refine ⟨α_u, fun β ↦ ?_⟩
      have hbell :
          v₁ u = sInf (Set.range fun β' : PMF (G1_leak.ActMin u) ↦ mixedPayoff K α_u β') := by
        dsimp only [v₁]; rw [avoidTarget_def,
          gameVal_avoidSet_bellman G1_leak hfinMax₁ (Set.mem_singleton_iff.not.mpr hu)]
        change sSup (Set.range fun α' : PMF (G1_leak.ActMax u) ↦
          sInf (Set.range fun β' : PMF (G1_leak.ActMin u) ↦
            expect (G1_leak.mixedTrans u α' β') v₁)) = _
        simp_rw [expect_mixedTrans_eq_mixedPayoff G1_leak u _ _ hv₁_abs]
        exact hα_u.symm
      rw [hbell, expect_mixedTrans_eq_mixedPayoff G1_leak u α_u β hv₁_abs]
      exact csInf_le (bddBelow_mixedPayoff K hKbdd α_u) ⟨β, rfl⟩
  let α₁ : (u : RedirectState G top bot) → PMF (sub₁ u) := fun u ↦ (hex_α₁ u).choose
  have hσₙ_approx : ∀ (u : RedirectState G top bot) (π : StrategyMin G₁),
      gameVal G₁ (reachWithinTarget G₁ top₁ n) u - η₂ ≤
        playProb G₁ u (markovMax fun j t ↦ α (n - 1 - j) t) π
          (reachWithinTarget G₁ top₁ n) := by
    intro u π
    have h_ind : ∀ (k : ℕ) (t : RedirectState G top bot) (ρ : StrategyMin G₁),
        gameVal G₁ (reachWithinTarget G₁ top₁ k) t - (k : ℝ) * (η₂ / (n : ℝ)) ≤
          playProb G₁ t (markovMax fun j w ↦ α (k - 1 - j) w) ρ
            (reachWithinTarget G₁ top₁ k) := by
      intro k; induction k with
      | zero =>
        intro t ρ; rw [gameVal_reachWithinSet_zero, playProb_reachWithinSet_zero]; simp
      | succ m ih =>
        intro t ρ
        by_cases ht : t = top₁
        · subst ht
          rw [gameVal_reachWithinSet_succ_of_mem G₁ (Set.mem_singleton top₁),
            playProb_reachWithinSet_succ_of_mem G₁ (Set.mem_singleton top₁)]
          have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (η₂ / (n : ℝ)) := by positivity
          linarith
        · rw [playProb_reachWithinSet_succ_of_not_mem G₁ (Set.mem_singleton_iff.not.mpr ht)]
          have hshift : ∀ z : Step G₁,
              shiftMax (markovMax fun j w ↦ α ((m + 1) - 1 - j) w) z =
                markovMax fun j w ↦ α (m - 1 - j) w := by
            intro z; funext ⟨zs, w⟩
            simp only [shiftMax_apply, markovMax_apply, History.consStep_def, List.length_cons]
            congr 1; omega
          simp_rw [hshift]
          have hsingle : (markovMax fun j w ↦ α ((m + 1) - 1 - j) w) (History.single t) =
              α m t := by simp [markovMax_apply]
          change gameVal G₁ (reachWithinTarget G₁ top₁ (m + 1)) t -
              ((m + 1 : ℕ) : ℝ) * (η₂ / (n : ℝ)) ≤
            expect ((markovMax fun j w ↦ α ((m + 1) - 1 - j) w) (History.single t)) (fun a ↦
              expect (ρ (History.single t)) (fun b ↦ expect (G₁.trans t a b) (fun t₁ ↦
                playProb G₁ t₁ (markovMax fun j w ↦ α (m - 1 - j) w) (shiftMin ρ ⟨t, a, b⟩)
                  (reachWithinTarget G₁ top₁ m))))
          rw [hsingle]
          let vm := gameVal G₁ (reachWithinTarget G₁ top₁ m)
          have hvm_bdd : ∀ w, |vm w| ≤ 1 := fun w ↦
            abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G₁ {top₁} m w],
              gameVal_reachWithinSet_le_one G₁ {top₁} m w⟩
          have hmδ : 0 ≤ (m : ℝ) * (η₂ / (n : ℝ)) := by positivity
          let β₀ : PMF (G₁.ActMin t) := ρ (History.single t)
          have hstep : expect (G₁.mixedTrans t (α m t) β₀) vm -
              (m : ℝ) * (η₂ / (n : ℝ)) ≤
              expect (α m t) (fun a ↦ expect β₀ (fun b ↦
                expect (G₁.trans t a b) (fun t₁ ↦
                  playProb G₁ t₁ (markovMax fun j w ↦ α (m - 1 - j) w) (shiftMin ρ ⟨t, a, b⟩)
                    (reachWithinTarget G₁ top₁ m)))) := by
            rw [G₁.expect_mixedTrans_eq t (α m t) β₀ hvm_bdd,
              ← expect_three_sub_const (α m t) β₀ (G₁.trans t)
                (fun _ _ w ↦ hvm_bdd w) ((m : ℝ) * (η₂ / (n : ℝ)))]
            exact expect_three_le (α m t) β₀ (G₁.trans t)
              (M := 1 + (m : ℝ) * (η₂ / (n : ℝ)))
              (fun _ _ w ↦ (abs_sub _ _).trans
                (by rw [abs_of_nonneg hmδ]; linarith [hvm_bdd w]))
              (fun _ _ _ ↦ (abs_playProb_le_one _ _ _ _ _).trans (by linarith))
              (fun a b t₁ ↦ ih t₁ (shiftMin ρ ⟨t, a, b⟩))
          have hαm := sub_le_sub_right
            ((hex_step m t).choose_spec.2 ht (ρ (History.single t))) ((m : ℝ) * (η₂ / (n : ℝ)))
          have hcast : ((m + 1 : ℕ) : ℝ) * (η₂ / (n : ℝ)) =
              (m : ℝ) * (η₂ / (n : ℝ)) + η₂ / (n : ℝ) := by push_cast; ring
          rw [hcast, sub_add_eq_sub_sub]
          exact ((sub_right_comm _ (η₂ / (n : ℝ)) ((m : ℝ) * (η₂ / (n : ℝ)))) ▸ hαm).trans hstep
    have hnη : (n : ℝ) * (η₂ / (n : ℝ)) = η₂ := mul_div_cancel₀ η₂ hn_pos.ne'
    have h1 := h_ind n u π; linarith
  have hv₁_approx : ∀ u, gameVal G (reachTarget G top) u.1 - ε₁ ≤ v₁ u := by
    intro u
    rw [← gameVal_redirectGame G hfinMin htop hbot hne u]
    let σₙ := markovMax fun j t ↦ α (n - 1 - j) t
    have hσₙ_supp : SupportedInSubMax sub₁ σₙ := fun h _ a ha ↦
      Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ha
    let σₙ_sub : StrategyMax G₁_sub := restrictStrategyMax (hne := hsub₁_ne) hσₙ_supp
    let σₙ' : StrategyMax G1_leak := toLeakToBotMax σₙ_sub
    let π₀' : StrategyMin G1_leak := fun h ↦ PMF.pure (G1_leak.actMin_nonempty h.lastState).some
    let _ : Nonempty (StrategyMin G1_leak) := ⟨π₀'⟩
    have hbdd_inf : BddAbove (Set.range fun τ : StrategyMax G1_leak ↦
        sInf (Set.range fun π' : StrategyMin G1_leak ↦
          playProb G1_leak u τ π' (avoidTarget G1_leak bot₁))) :=
      ⟨1, Set.forall_mem_range.mpr fun τ ↦ (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦
        playProb_nonneg _ _ _ _ _⟩ ⟨π₀', rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
    have hval_ge : gameVal G₁ (reachWithinTarget G₁ top₁ n) u - η₂ - η₃ ≤ v₁ u := by
      dsimp only [v₁]; rw [gameVal_def]
      refine (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π' ↦ ?_)).trans
        (le_csSup hbdd_inf ⟨σₙ', rfl⟩)
      let π'_sub : StrategyMin G₁_sub := ofLeakToBotMin π'
      have hπ'_eq : toLeakToBotMin (bot := bot₁) (h0 := hleak₁0) (h1 := hleak₁1) π'_sub = π' := by
        funext ⟨zs, st⟩; dsimp only [π'_sub]; rw [toLeakToBotMin_apply, ofLeakToBotMin_apply]
        congr 1; ext1; · dsimp only; induction zs <;> simp [*]
        · rfl
      rw [← hπ'_eq]
      have h_avoid_eq := playProb_leakToBot_avoidTarget_eq_reachTarget
        G₁_sub htop₁_sub hbot₁_sub hne₁ leak₁ hleak₁0 hleak₁1 (fun _ ↦ ite_eq_left rfl)
        ⟨δ₃, hδ₃0, fun t ht _ _ ↦ (ite_eq_right ht).ge⟩ u σₙ_sub π'_sub
      have h_reach_ge := playProb_mono G1_leak u σₙ' (toLeakToBotMin π'_sub)
        (reachWithinSet_subset_reachSet G1_leak {top₁} n)
      have h_leak_ge := playProb_leakToBot_reachWithinSet_ge G₁_sub bot₁ {top₁}
        leak₁ hleak₁0 hleak₁1 hδ₃0.le (fun t _ ↦ by dsimp only [leak₁]; split_ifs <;> linarith)
        u σₙ_sub π'_sub n
      have h_sub_eq := playProb_restrictActMax_supported_reachWithinSet
        G₁ sub₁ hsub₁_ne hσₙ_supp π'_sub {top₁} u n
      have hnδ₃ : (n : ℝ) * δ₃ = η₃ := mul_div_cancel₀ η₃ hn_pos.ne'
      have h_orig := hσₙ_approx u (liftStrategyMin π'_sub)
      rw [gameVal_def] at h_orig
      rw [reachTarget_def] at h_avoid_eq; rw [reachWithinTarget_def] at h_orig
      dsimp only [G1_leak, G₁_sub, σₙ', σₙ_sub, σₙ] at *; linarith
    have h6 := (hN n hn_ge_N u).le
    dsimp only [η₁, η₂, η₃] at hval_ge h6; linarith
  refine ⟨sub₁, hsub₁_ne, δ₃, hδ₃0, hδ₃1, α₁, hsub₁_fin, ?_⟩
  dsimp only [v₁, G1_leak, G₁_sub, leak₁, top₁, bot₁, G₁] at hv₁_top hv₁_bot hv₁_bdd
  dsimp only [v₁, G1_leak, G₁_sub, leak₁, top₁, bot₁, G₁] at hv₁_approx hex_α₁
  exact ⟨hv₁_top, hv₁_bot, hv₁_bdd, hv₁_approx, fun u b ↦ (hex_α₁ u).choose_spec (PMF.pure b)⟩

/-- Predicate stating that a play avoids `bot` and takes at least `m` steps with leak `≥ η`
outside `{top, bot}` within its first `N` transitions. -/
private def hasAtLeastLeakyWithin {G : ConcurrentGame.{u, v, w} S}
    (top bot : S) (leak : (s : S) → G.ActMin s → ℝ) (η : ℝ) :
    ℕ → ℕ → Play G → Prop
  | _, 0, ω => (ω 0).state ≠ bot
  | 0, _ + 1, _ => False
  | N + 1, m + 1, ω =>
      (ω 0).state ≠ bot ∧
      (((ω 0).state ≠ top ∧ (ω 0).state ≠ bot ∧ η ≤ leak (ω 0).state (ω 0).actMin ∧
          hasAtLeastLeakyWithin top bot leak η N m (fun k ↦ ω (k + 1))) ∨
       (¬ ((ω 0).state ≠ top ∧ (ω 0).state ≠ bot ∧ η ≤ leak (ω 0).state (ω 0).actMin) ∧
          hasAtLeastLeakyWithin top bot leak η N (m + 1) (fun k ↦ ω (k + 1))))

private lemma hasAtLeastLeakyWithin_mono_steps {G : ConcurrentGame.{u, v, w} S}
    (top bot : S) (leak : (s : S) → G.ActMin s → ℝ) (η : ℝ) :
    ∀ {N m₁ m₂ : ℕ} {ω : Play G}, m₁ ≤ m₂ →
      hasAtLeastLeakyWithin top bot leak η N m₂ ω →
      hasAtLeastLeakyWithin top bot leak η N m₁ ω
  | N, 0, m₂, _, _, h => by
    cases N with
    | zero => cases m₂ with | zero => exact h | succ _ => exact h.elim
    | succ _ => cases m₂ with | zero => exact h | succ _ => exact h.1
  | 0, m₁ + 1, 0, _, hm, _ => by omega
  | 0, m₁ + 1, m₂ + 1, _, _, h => h
  | N + 1, m₁ + 1, 0, _, hm, _ => by omega
  | N + 1, m₁ + 1, m₂ + 1, ω, hm, ⟨h0, Or.inl ⟨hc1, hc2, hc3, hrest⟩⟩ =>
      ⟨h0, Or.inl ⟨hc1, hc2, hc3,
        hasAtLeastLeakyWithin_mono_steps top bot leak η (Nat.le_of_succ_le_succ hm) hrest⟩⟩
  | N + 1, m₁ + 1, m₂ + 1, ω, hm, ⟨h0, Or.inr ⟨hnc, hrest⟩⟩ =>
      ⟨h0, Or.inr ⟨hnc, hasAtLeastLeakyWithin_mono_steps top bot leak η hm hrest⟩⟩

private lemma hasAtLeastLeakyWithin_mono_horizon {G : ConcurrentGame.{u, v, w} S}
    (top bot : S) (leak : (s : S) → G.ActMin s → ℝ) (η : ℝ) :
    ∀ {N₁ N₂ m : ℕ} {ω : Play G}, N₁ ≤ N₂ →
      hasAtLeastLeakyWithin top bot leak η N₁ m ω →
      hasAtLeastLeakyWithin top bot leak η N₂ m ω
  | N₁, N₂, 0, _, _, h => by cases N₁ <;> cases N₂ <;> exact h
  | 0, _, m + 1, _, _, h => h.elim
  | N₁ + 1, 0, m + 1, _, hN, _ => by omega
  | N₁ + 1, N₂ + 1, m + 1, ω, hN, ⟨h0, Or.inl ⟨hc1, hc2, hc3, hrest⟩⟩ =>
      ⟨h0, Or.inl ⟨hc1, hc2, hc3,
        hasAtLeastLeakyWithin_mono_horizon top bot leak η (Nat.le_of_succ_le_succ hN) hrest⟩⟩
  | N₁ + 1, N₂ + 1, m + 1, ω, hN, ⟨h0, Or.inr ⟨hnc, hrest⟩⟩ =>
      ⟨h0, Or.inr ⟨hnc,
        hasAtLeastLeakyWithin_mono_horizon top bot leak η (Nat.le_of_succ_le_succ hN) hrest⟩⟩

private lemma measurableSet_hasAtLeastLeakyWithin {G : ConcurrentGame.{u, v, w} S}
    (top bot : S) (leak : (s : S) → G.ActMin s → ℝ) (η : ℝ) :
    ∀ (N m : ℕ), MeasurableSet {ω : Play G | hasAtLeastLeakyWithin top bot leak η N m ω}
  | N, 0 => by cases N <;> exact measurableSet_step_at 0 fun z ↦ z.state ≠ bot
  | 0, _ + 1 => MeasurableSet.empty
  | N + 1, m + 1 => by
    have hm0 : MeasurableSet {ω : Play G | (ω 0).state ≠ bot} :=
      measurableSet_step_at 0 fun z ↦ z.state ≠ bot
    have hm_cond : MeasurableSet {ω : Play G |
        (ω 0).state ≠ top ∧ (ω 0).state ≠ bot ∧ η ≤ leak (ω 0).state (ω 0).actMin} :=
      measurableSet_step_at 0 fun z ↦ z.state ≠ top ∧ z.state ≠ bot ∧ η ≤ leak z.state z.actMin
    have hshift : Measurable (fun (ω : Play G) (k : ℕ) ↦ ω (k + 1)) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
    have h1 := hshift (measurableSet_hasAtLeastLeakyWithin top bot leak η N m)
    have h2 := hshift (measurableSet_hasAtLeastLeakyWithin top bot leak η N (m + 1))
    have heq : {ω : Play G | hasAtLeastLeakyWithin top bot leak η (N + 1) (m + 1) ω} =
        {ω : Play G | (ω 0).state ≠ bot} ∩
          (({ω : Play G | (ω 0).state ≠ top ∧ (ω 0).state ≠ bot ∧
              η ≤ leak (ω 0).state (ω 0).actMin} ∩
            {ω : Play G | hasAtLeastLeakyWithin top bot leak η N m (fun k ↦ ω (k + 1))}) ∪
           ({ω : Play G | (ω 0).state ≠ top ∧ (ω 0).state ≠ bot ∧
              η ≤ leak (ω 0).state (ω 0).actMin}ᶜ ∩
            {ω : Play G |
              hasAtLeastLeakyWithin top bot leak η N (m + 1) (fun k ↦ ω (k + 1))})) := by
      ext ω; simp only [hasAtLeastLeakyWithin, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [heq]; exact hm0.inter ((hm_cond.inter h1).union (hm_cond.compl.inter h2))

private lemma playProb_hasAtLeastLeakyWithin_le
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    {η : ℝ} (_hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∀ (N m : ℕ) (s : S) (σ : StrategyMax G) (π : StrategyMin G),
      playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
          {ω : Play (leakToBot G bot leak h0 h1) |
            hasAtLeastLeakyWithin (G := leakToBot G bot leak h0 h1) top bot leak η N m ω} ≤
        (1 - η) ^ m := by
  classical
  let G' := leakToBot G bot leak h0 h1
  have hbot_zero : ∀ (N m : ℕ) (σ : StrategyMax G) (π : StrategyMin G),
      playProb G' bot (toLeakToBotMax σ) (toLeakToBotMin π)
        {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N m ω} = 0 := by
    intro N m σ π
    refine le_antisymm ?_ (playProb_nonneg _ _ _ _ _)
    have hsub : {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N m ω} ⊆
        {ω : Play G' | (ω 0).state = bot}ᶜ := by
      intro ω hω h0
      cases N with
      | zero => cases m with
        | zero => exact hω h0
        | succ _ => exact hω.elim
      | succ _ => cases m with
        | zero => exact hω h0
        | succ _ => exact hω.1 h0
    have hmeas : MeasurableSet {ω : Play G' | (ω 0).state = bot} :=
      measurableSet_step_at 0 fun z ↦ z.state = bot
    exact (playProb_mono G' bot _ _ hsub).trans_eq
      (by rw [playProb_compl G' bot _ _ hmeas, playProb_state_zero]; ring)
  intro N; induction N with
  | zero =>
    intro m s σ π; cases m with
    | zero => rw [pow_zero]; exact playProb_le_one _ _ _ _ _
    | succ k =>
      have hempty : {ω : Play G' |
          hasAtLeastLeakyWithin (G := G') top bot leak η 0 (k + 1) ω} = ∅ := rfl
      rw [hempty, playProb_def]; simp [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - η)]
  | succ N ih =>
    intro m s σ π; cases m with
    | zero => rw [pow_zero]; exact playProb_le_one _ _ _ _ _
    | succ m =>
      by_cases hs_bot : s = bot
      · subst hs_bot; rw [hbot_zero]; exact pow_nonneg (by linarith) _
      · rw [playProb_step G' s (toLeakToBotMax σ) (toLeakToBotMin π)
          (measurableSet_hasAtLeastLeakyWithin (G := G') top bot leak η (N + 1) (m + 1))]
        let α₀ : PMF (G.ActMax s) := σ (History.single s)
        let β₀ : PMF (G.ActMin s) := π (History.single s)
        let trans' : G.ActMax s → G.ActMin s → PMF S := G'.trans s
        change expect α₀ (fun a ↦ expect β₀ (fun b ↦ expect (trans' a b) (fun s₁ ↦
            playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
              (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
              (consPlay ⟨s, a, b⟩ ⁻¹'
                {ω : Play G' |
                  hasAtLeastLeakyWithin (G := G') top bot leak η (N + 1) (m + 1) ω})))) ≤ _
        refine expect_le_const α₀ (C := (1 - η) ^ (m + 1)) fun a ↦ ?_
        rw [abs_of_nonneg (expect_nonneg _ fun _ ↦ expect_nonneg _ fun _ ↦
          playProb_nonneg _ _ _ _ _)]
        refine expect_le_const β₀ (C := (1 - η) ^ (m + 1)) fun b ↦ ?_
        rw [abs_of_nonneg (expect_nonneg _ fun _ ↦ playProb_nonneg _ _ _ _ _)]
        by_cases hcond : s ≠ top ∧ s ≠ bot ∧ η ≤ leak s b
        · have hpre : consPlay (⟨s, a, b⟩ : Step G') ⁻¹'
              {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η (N + 1) (m + 1) ω} =
            {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N m ω} := by
            ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasAtLeastLeakyWithin,
              consPlay_zero, consPlay_succ]
            exact ⟨fun h ↦ h.2.elim (fun h1 ↦ h1.2.2.2) (fun h2 ↦ (h2.1 hcond).elim),
              fun h ↦ ⟨hs_bot, Or.inl ⟨hcond.1, hcond.2.1, hcond.2.2, h⟩⟩⟩
          rw [hpre, expect_leakToBot_trans G bot leak h0 h1 s a b (C := 1) fun s₁ ↦
            abs_playProb_le_one G' s₁ _ _ _, hbot_zero, mul_zero, add_zero]
          have hexp_le : expect (G.trans s a b) (fun s₁ ↦
              playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
                (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
                {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N m ω}) ≤
              (1 - η) ^ m := by
            refine expect_le_const (G.trans s a b) (C := (1 - η) ^ m) fun s₁ ↦ ?_
            rw [abs_of_nonneg (playProb_nonneg G' s₁ _ _ _)]; exact ih m s₁ _ _
          have hexp_nn : 0 ≤ expect (G.trans s a b) (fun s₁ ↦
              playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
                (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
                {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N m ω}) :=
            expect_nonneg (G.trans s a b) fun _ ↦ playProb_nonneg _ _ _ _ _
          have hleak_ge := hcond.2.2
          rw [pow_succ']; nlinarith [h1 s b]
        · have hpre : consPlay (⟨s, a, b⟩ : Step G') ⁻¹'
              {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η (N + 1) (m + 1) ω} =
            {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N (m + 1) ω} := by
            ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasAtLeastLeakyWithin,
              consPlay_zero, consPlay_succ]
            exact ⟨fun h ↦ h.2.elim (fun h1 ↦ (hcond ⟨h1.1, h1.2.1, h1.2.2.1⟩).elim)
              (fun h2 ↦ h2.2), fun h ↦ ⟨hs_bot, Or.inr ⟨hcond, h⟩⟩⟩
          rw [hpre, expect_leakToBot_trans G bot leak h0 h1 s a b (C := 1) fun s₁ ↦
            abs_playProb_le_one G' s₁ _ _ _, hbot_zero, mul_zero, add_zero]
          have hexp_le : expect (G.trans s a b) (fun s₁ ↦
              playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
                (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
                {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N (m + 1) ω}) ≤
              (1 - η) ^ (m + 1) := by
            refine expect_le_const (G.trans s a b) (C := (1 - η) ^ (m + 1)) fun s₁ ↦ ?_
            rw [abs_of_nonneg (playProb_nonneg G' s₁ _ _ _)]; exact ih (m + 1) s₁ _ _
          have hexp_nn : 0 ≤ expect (G.trans s a b) (fun s₁ ↦
              playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
                (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
                {ω : Play G' | hasAtLeastLeakyWithin (G := G') top bot leak η N (m + 1) ω}) :=
            expect_nonneg (G.trans s a b) fun _ ↦ playProb_nonneg _ _ _ _ _
          nlinarith [h0 s b, h1 s b]

/-- Finite-horizon window of `stayOptPosFromEvent` from stage `N` to `N + M`. -/
private def stayOptPosFromWithin (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N M : ℕ) : Set (Play G) :=
  {ω : Play G | ∀ k, N ≤ k → k ≤ N + M →
    (ω k).state ∈ optPosSet G top bot ∧ (ω k).state ≠ top ∧
    IsValuePreserving G top (ω k).state
      (optPosWitnessAction G hfinMin htop hbot hne hzero (ω k).state) (ω k).actMin}

private lemma measurableSet_stayOptPosFromWithin (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N M : ℕ) :
    MeasurableSet (stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) := by
  have heq : stayOptPosFromWithin G hfinMin htop hbot hne hzero N M =
      ⋂ k ∈ Finset.range (N + M + 1), {ω : Play G | N ≤ k →
        (ω k).state ∈ optPosSet G top bot ∧ (ω k).state ≠ top ∧
        IsValuePreserving G top (ω k).state
          (optPosWitnessAction G hfinMin htop hbot hne hzero (ω k).state) (ω k).actMin} := by
    ext ω
    simp only [stayOptPosFromWithin, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro h k hk hNk; exact h k hNk (Nat.lt_succ_iff.mp hk)
    · intro h k hNk hkNM; exact h k (Nat.lt_succ_of_le hkNM) hNk
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_step_at k fun z ↦ N ≤ k →
      z.state ∈ optPosSet G top bot ∧ z.state ≠ top ∧
      IsValuePreserving G top z.state
        (optPosWitnessAction G hfinMin htop hbot hne hzero z.state) z.actMin

private lemma playProb_leakToBot_restrict_stayOptPosFromWithin_le
    (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot})
    (sub : (s : S) → Set (G.ActMax s)) (hsub_ne : ∀ s, (sub s).Nonempty)
    (leak : (s : S) → (restrictActMax G sub hsub_ne).ActMin s → ℝ)
    (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1) :
    ∀ (N M : ℕ) (s : S) (α_res : (s : S) → PMF (sub s)) (π : StrategyMin G),
      playProb (leakToBot (restrictActMax G sub hsub_ne) bot leak h0 h1) s
          (toLeakToBotMax (memorylessMax α_res))
          (toLeakToBotMin (restrictStrategyMin (sub := sub) (hne := hsub_ne) π))
          ((fun (ω : Play (leakToBot (restrictActMax G sub hsub_ne) bot leak h0 h1)) (k : ℕ) ↦
              (⟨(ω k).state, (ω k).actMax.1, (ω k).actMin⟩ : Step G)) ⁻¹'
            stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) ≤
        playProb G s (memorylessMax (liftActionMax α_res)) π
          (stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) := by
  classical
  let G_res := restrictActMax G sub hsub_ne
  let G_leak := leakToBot G_res bot leak h0 h1
  let liftPlay : Play G_leak → Play G := fun ω k ↦ ⟨(ω k).state, (ω k).actMax.1, (ω k).actMin⟩
  have hlift_meas : Measurable liftPlay :=
    Measurable.of_eval fun k ↦
      Measurable.comp (g := fun z : Step G_leak ↦ (⟨z.state, z.actMax.1, z.actMin⟩ : Step G))
        (f := fun ω : Play G_leak ↦ ω k) (fun _ _ ↦ trivial)
        (measurable_pi_apply k)
  have hbot_not_optPos : bot ∉ optPosSet G top bot := fun h ↦ h.2 rfl
  intro N; induction N with
  | zero =>
    intro M; induction M with
    | zero =>
      intro s α_res π
      rw [playProb_step G_leak s _ _
          (hlift_meas (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ 0 0)),
        playProb_step G s _ _ (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ 0 0)]
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      have hπ_single : (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
          (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) (History.single s) = β₀ := rfl
      rw [hπ_single]
      change expect (α_res s) (fun a' ↦ expect β₀ (fun b ↦ expect (G_leak.trans s a' b) (fun s₁ ↦
          playProb G_leak s₁ _ _ _))) ≤
        expect ((α_res s).map Subtype.val) (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b)
          (fun s₁ ↦ playProb G s₁ _ _ _)))
      rw [expect_map (α_res s) Subtype.val (C := 1) fun _ ↦
        abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _]
      refine expect_le_of_le (α_res s) (C := 1)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
        fun a' ↦ expect_le_of_le β₀ (C := 1)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _) fun b ↦ ?_
      by_cases hcond : s ∈ optPosSet G top bot ∧ s ≠ top ∧
          IsValuePreserving G top s
            (optPosWitnessAction G hfinMin htop hbot hne hzero s) b
      · have hpre1 : ∀ _s₁ : S, consPlay (⟨s, a', b⟩ : Step G_leak) ⁻¹'
            (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 0) = Set.univ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin, liftPlay, Set.mem_univ, iff_true]
          intro k _ hk0; have hk : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hk; exact hcond
        have hpre2 : ∀ _s₁ : S, consPlay (⟨s, a'.1, b⟩ : Step G) ⁻¹'
            stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 0 = Set.univ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin, Set.mem_univ, iff_true]
          intro k _ hk0; have hk : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hk; exact hcond
        rw [expect_playProb_eq_const G_leak _ _ _ _ 1 fun s₁ ↦ by rw [hpre1 s₁, playProb_univ],
          expect_playProb_eq_const G _ _ _ _ 1 fun s₁ ↦ by rw [hpre2 s₁, playProb_univ]]
      · have hpre1 : ∀ _s₁ : S, consPlay (⟨s, a', b⟩ : Step G_leak) ⁻¹'
            (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 0) = ∅ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin, liftPlay,
            Set.mem_empty_iff_false, iff_false]
          intro h; exact hcond (h 0 le_rfl le_rfl)
        have hpre2 : ∀ _s₁ : S, consPlay (⟨s, a'.1, b⟩ : Step G) ⁻¹'
            stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 0 = ∅ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin,
            Set.mem_empty_iff_false, iff_false]
          intro h; exact hcond (h 0 le_rfl le_rfl)
        rw [expect_playProb_eq_const G_leak _ _ _ _ 0 fun s₁ ↦ by
            rw [hpre1 s₁, playProb_def, MeasureTheory.measure_empty, ENNReal.toReal_zero],
          expect_playProb_eq_const G _ _ _ _ 0 fun s₁ ↦ by
            rw [hpre2 s₁, playProb_def, MeasureTheory.measure_empty, ENNReal.toReal_zero]]
    | succ M ihM =>
      intro s α_res π
      rw [playProb_step G_leak s _ _
          (hlift_meas (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ 0 (M + 1))),
        playProb_step G s _ _ (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ 0 (M + 1))]
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      have hπ_single : (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
          (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) (History.single s) = β₀ := rfl
      rw [hπ_single]
      change expect (α_res s) (fun a' ↦ expect β₀ (fun b ↦ expect (G_leak.trans s a' b) (fun s₁ ↦
          playProb G_leak s₁ _ _ _))) ≤
        expect ((α_res s).map Subtype.val) (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b)
          (fun s₁ ↦ playProb G s₁ _ _ _)))
      rw [expect_map (α_res s) Subtype.val (C := 1) fun _ ↦
        abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _]
      refine expect_le_of_le (α_res s) (C := 1)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
        fun a' ↦ expect_le_of_le β₀ (C := 1)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _) fun b ↦ ?_
      by_cases hcond : s ∈ optPosSet G top bot ∧ s ≠ top ∧
          IsValuePreserving G top s
            (optPosWitnessAction G hfinMin htop hbot hne hzero s) b
      · have hpre1 : consPlay (⟨s, a', b⟩ : Step G_leak) ⁻¹'
            (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 (M + 1)) =
          liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 M := by
          ext ω; simp only [Set.mem_preimage, stayOptPosFromWithin, liftPlay]
          refine ⟨fun h k _ hk ↦ h (k + 1) (Nat.zero_le _) (by omega), fun h k _ hk ↦ ?_⟩
          cases k with | zero => exact hcond | succ j => exact h j (Nat.zero_le _) (by omega)
        have hpre2 : consPlay (⟨s, a'.1, b⟩ : Step G) ⁻¹'
            stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 (M + 1) =
          stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 M := by
          ext ω; simp only [Set.mem_preimage, stayOptPosFromWithin]
          refine ⟨fun h k _ hk ↦ h (k + 1) (Nat.zero_le _) (by omega), fun h k _ hk ↦ ?_⟩
          cases k with | zero => exact hcond | succ j => exact h j (Nat.zero_le _) (by omega)
        simp_rw [hpre1, hpre2]
        have hbot_p : playProb G_leak bot
            (shiftMax (toLeakToBotMax (bot := bot) (h0 := h0) (h1 := h1) (memorylessMax α_res))
              ⟨s, a', b⟩)
            (shiftMin (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
              (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) ⟨s, a', b⟩)
            (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 M) = 0 := by
          refine le_antisymm ?_ (playProb_nonneg _ _ _ _ _)
          have hsub : liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 M ⊆
              {ω : Play G_leak | (ω 0).state = bot}ᶜ :=
            fun ω hω h0' ↦ hbot_not_optPos (h0' ▸ (hω 0 le_rfl (by omega)).1)
          have hmeas : MeasurableSet {ω : Play G_leak | (ω 0).state = bot} :=
            measurableSet_step_at 0 fun z ↦ z.state = bot
          exact (playProb_mono G_leak bot _ _ hsub).trans_eq
            (by rw [playProb_compl G_leak bot _ _ hmeas, playProb_state_zero]; ring)
        rw [expect_leakToBot_trans G_res bot leak h0 h1 s a' b (C := 1) fun s₁ ↦
          abs_playProb_le_one G_leak s₁ _ _ _, hbot_p, mul_zero, add_zero]
        have hshift_σ : shiftMax (toLeakToBotMax (bot := bot) (h0 := h0) (h1 := h1)
            (memorylessMax α_res)) ⟨s, a', b⟩ =
            toLeakToBotMax (memorylessMax α_res) := rfl
        have hshift_π : shiftMin (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
            (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) ⟨s, a', b⟩ =
            toLeakToBotMin (restrictStrategyMin (sub := sub) (hne := hsub_ne)
              (shiftMin π ⟨s, a'.1, b⟩)) := rfl
        have hshift_G : shiftMax (memorylessMax (liftActionMax α_res)) ⟨s, a'.1, b⟩ =
            memorylessMax (liftActionMax α_res) := rfl
        simp_rw [hshift_σ, hshift_π, hshift_G]
        have hexp_le := expect_le_of_le (G.trans s a'.1 b) (C := 1)
          (fun s₁ ↦ abs_playProb_le_one G_leak s₁ _ _ _)
          (fun s₁ ↦ abs_playProb_le_one G s₁ _ _ _)
          (fun s₁ ↦ ihM s₁ α_res (shiftMin π ⟨s, a'.1, b⟩))
        exact (mul_le_mul_of_nonneg_left hexp_le (by linarith [h1 s b])).trans
          (mul_le_of_le_one_left (expect_nonneg _ fun _ ↦ playProb_nonneg _ _ _ _ _)
            (by linarith [h0 s b]))
      · have hpre1 : ∀ _s₁ : S, consPlay (⟨s, a', b⟩ : Step G_leak) ⁻¹'
            (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 (M + 1)) = ∅ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin, liftPlay,
            Set.mem_empty_iff_false, iff_false]
          intro h; exact hcond (h 0 le_rfl (Nat.zero_le _))
        have hpre2 : ∀ _s₁ : S, consPlay (⟨s, a'.1, b⟩ : Step G) ⁻¹'
            stayOptPosFromWithin G hfinMin htop hbot hne hzero 0 (M + 1) = ∅ := by
          intro (_ : S); ext ω
          simp only [Set.mem_preimage, stayOptPosFromWithin,
            Set.mem_empty_iff_false, iff_false]
          intro h; exact hcond (h 0 le_rfl (Nat.zero_le _))
        rw [expect_playProb_eq_const G_leak _ _ _ _ 0 fun s₁ ↦ by
            rw [hpre1 s₁, playProb_def, MeasureTheory.measure_empty, ENNReal.toReal_zero],
          expect_playProb_eq_const G _ _ _ _ 0 fun s₁ ↦ by
            rw [hpre2 s₁, playProb_def, MeasureTheory.measure_empty, ENNReal.toReal_zero]]
  | succ N ihN =>
    intro M s α_res π
    rw [playProb_step G_leak s _ _
        (hlift_meas (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ (N + 1) M)),
      playProb_step G s _ _ (measurableSet_stayOptPosFromWithin _ _ _ _ _ _ (N + 1) M)]
    let β₀ : PMF (G.ActMin s) := π (History.single s)
    have hπ_single : (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
        (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) (History.single s) = β₀ := rfl
    rw [hπ_single]
    change expect (α_res s) (fun a' ↦ expect β₀ (fun b ↦ expect (G_leak.trans s a' b) (fun s₁ ↦
        playProb G_leak s₁ _ _ _))) ≤
      expect ((α_res s).map Subtype.val) (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b)
        (fun s₁ ↦ playProb G s₁ _ _ _)))
    rw [expect_map (α_res s) Subtype.val (C := 1) fun _ ↦
      abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _]
    refine expect_le_of_le (α_res s) (C := 1)
      (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
      (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
      fun a' ↦ expect_le_of_le β₀ (C := 1)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
        (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _) fun b ↦ ?_
    have hpre1 : consPlay (⟨s, a', b⟩ : Step G_leak) ⁻¹'
        (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero (N + 1) M) =
      liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M := by
      ext ω; simp only [Set.mem_preimage, stayOptPosFromWithin, liftPlay]
      refine ⟨fun h k hk1 hk2 ↦ h (k + 1) (by omega) (by omega), fun h k hk1 hk2 ↦ ?_⟩
      cases k with | zero => omega | succ j => exact h j (by omega) (by omega)
    have hpre2 : consPlay (⟨s, a'.1, b⟩ : Step G) ⁻¹'
        stayOptPosFromWithin G hfinMin htop hbot hne hzero (N + 1) M =
      stayOptPosFromWithin G hfinMin htop hbot hne hzero N M := by
      ext ω; simp only [Set.mem_preimage, stayOptPosFromWithin]
      refine ⟨fun h k hk1 hk2 ↦ h (k + 1) (by omega) (by omega), fun h k hk1 hk2 ↦ ?_⟩
      cases k with | zero => omega | succ j => exact h j (by omega) (by omega)
    simp_rw [hpre1, hpre2]
    rw [expect_leakToBot_trans G_res bot leak h0 h1 s a' b (C := 1) fun s₁ ↦
      abs_playProb_le_one G_leak s₁ _ _ _]
    have hshift_σ : shiftMax (toLeakToBotMax (bot := bot) (h0 := h0) (h1 := h1)
        (memorylessMax α_res)) ⟨s, a', b⟩ =
        toLeakToBotMax (memorylessMax α_res) := rfl
    have hshift_π : shiftMin (toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1)
        (restrictStrategyMin (sub := sub) (hne := hsub_ne) π)) ⟨s, a', b⟩ =
        toLeakToBotMin (restrictStrategyMin (sub := sub) (hne := hsub_ne)
          (shiftMin π ⟨s, a'.1, b⟩)) := rfl
    have hshift_G : shiftMax (memorylessMax (liftActionMax α_res)) ⟨s, a'.1, b⟩ =
        memorylessMax (liftActionMax α_res) := rfl
    simp_rw [hshift_σ, hshift_π, hshift_G]
    have hbot_le_G :
        playProb G_leak bot (toLeakToBotMax (memorylessMax α_res))
          (toLeakToBotMin (restrictStrategyMin (sub := sub) (hne := hsub_ne)
            (shiftMin π ⟨s, a'.1, b⟩)))
          (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) ≤
        playProb G bot (memorylessMax (liftActionMax α_res)) (shiftMin π ⟨s, a'.1, b⟩)
          (stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) :=
      ihN M bot α_res (shiftMin π ⟨s, a'.1, b⟩)
    have hbot_G_zero :
        playProb G bot (memorylessMax (liftActionMax α_res)) (shiftMin π ⟨s, a'.1, b⟩)
          (stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) = 0 := by
      refine le_antisymm ?_ (playProb_nonneg _ _ _ _ _)
      have hsub : stayOptPosFromWithin G hfinMin htop hbot hne hzero N M ⊆
          {ω : Play G | (ω N).state = bot}ᶜ :=
        fun ω hω hN' ↦ hbot_not_optPos (hN' ▸ (hω N le_rfl (Nat.le_add_right N M)).1)
      have hmeas : MeasurableSet {ω : Play G | (ω N).state = bot} :=
        measurableSet_step_at N fun z ↦ z.state = bot
      have hsink_bot : ∀ (k : ℕ) (π' : StrategyMin G),
          playProb G bot (memorylessMax (liftActionMax α_res)) π'
            {ω : Play G | (ω k).state = bot} = 1 := by
        intro k
        induction k with
        | zero => intro π'; exact playProb_state_zero G bot _ _
        | succ k ihk =>
          intro π'
          rw [playProb_step G bot _ _ (measurableSet_step_at (k + 1) fun z ↦ z.state = bot)]
          refine (tsum_congr fun a ↦ ?_).trans
            (expect_const (memorylessMax (liftActionMax α_res) (History.single bot)) 1)
          dsimp only; congr 1
          refine (tsum_congr fun b' ↦ ?_).trans
            (expect_const (π' (History.single bot)) 1)
          dsimp only; congr 1
          rw [hbot a b', expect_pure]
          exact ihk (shiftMin π' ⟨bot, a, b'⟩)
      exact (playProb_mono G bot _ _ hsub).trans_eq
        (by rw [playProb_compl G bot _ _ hmeas, hsink_bot N _]; ring)
    have hbot_p : playProb G_leak bot (toLeakToBotMax (memorylessMax α_res))
        (toLeakToBotMin (restrictStrategyMin (sub := sub) (hne := hsub_ne)
          (shiftMin π ⟨s, a'.1, b⟩)))
        (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) = 0 :=
      le_antisymm (hbot_le_G.trans_eq hbot_G_zero) (playProb_nonneg _ _ _ _ _)
    rw [hbot_p, mul_zero, add_zero]
    have hexp_le := expect_le_of_le (G.trans s a'.1 b) (C := 1)
      (fun s₁ ↦ abs_playProb_le_one G_leak s₁ _ _ _)
      (fun s₁ ↦ abs_playProb_le_one G s₁ _ _ _)
      (fun s₁ ↦ ihN M s₁ α_res (shiftMin π ⟨s, a'.1, b⟩))
    exact (mul_le_mul_of_nonneg_left hexp_le (by linarith [h1 s b])).trans
      (mul_le_of_le_one_left (expect_nonneg _ fun _ ↦ playProb_nonneg _ _ _ _ _)
        (by linarith [h0 s b]))

/-- **Unique-zero-sink case of Theorem 1 (`esparza.tex:943-1019`)**: When `top ≠ bot` are sinks
with `zeroValSet G top = {bot}`, Max has a single memoryless strategy that is $\varepsilon$-optimal
for $\mathrm{Reach}(\top)$ from every state $s \in S$ and simultaneously optimal from every
$s \in S_0$. -/
theorem exists_memoryless_opt_of_unique_zeroVal (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : StrategyMax G, IsMemorylessMax σ ∧
      (∀ s : S, IsEpsOptimalMax G (reachTarget G top) s ε σ) ∧
      (∀ s ∈ optSet G top, IsOptimalMax G (reachTarget G top) s σ) := by
  classical
  let val := gameVal G (reachTarget G top)
  let σ₀ := optPosWitnessAction G hfinMin htop hbot hne hzero
  have hσ₀_opt : ∀ s ∈ optSet G top, IsOptPreserving G top s (σ₀ s) := by
    intro s hs
    by_cases hs_bot : s = bot
    · subst hs_bot; exact isOptPreserving_of_isSink G top hbot hs _
    · exact optPosWitnessAction_isOptPreserving G hfinMin htop hbot hne hzero ⟨hs, hs_bot⟩
  obtain ⟨γ, hγ0, hγ1, hgap⟩ := exists_uniform_gift_gap G hfinMin top σ₀ hσ₀_opt
  set ε₁ : ℝ := min (min (ε / 2) (1 / 2)) (γ / 2)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (half_pos hε) (by norm_num)) (half_pos hγ0)
  have hε₁_eps : ε₁ ≤ ε := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hε₁_half : ε₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_gap : 2 * ε₁ ≤ γ := by have := min_le_right (min (ε / 2) (1 / 2)) (γ / 2); linarith
  obtain ⟨sub₁, hsub₁_ne, δ₃, hδ₃0, hδ₃1, α₁, _,
      hv₁_top, hv₁_bot, hv₁_bdd, hv₁_approx, hv₁_sub⟩ :=
    exists_redirected_leaky_safety G hfinMin htop hbot hne hε₁0
  let G₁ := redirectGame G top bot
  let G₁_sub := restrictActMax G₁ sub₁ hsub₁_ne
  let leak₁ : (u : RedirectState G top bot) → G₁_sub.ActMin u → ℝ :=
    fun u _ ↦ @ite ℝ (u = redirectTop G top bot) (Classical.propDecidable _) 0 δ₃
  have hleak₁0 : ∀ u b, 0 ≤ leak₁ u b := fun u _ ↦ by
    dsimp only [leak₁]; split_ifs <;> linarith
  have hleak₁1 : ∀ u b, leak₁ u b ≤ 1 := fun u _ ↦ by
    dsimp only [leak₁]; have := min_le_left (1 / 2 : ℝ) ε₁; split_ifs <;> linarith
  let G1_leak := leakToBot G₁_sub (redirectBot G top bot) leak₁ hleak₁0 hleak₁1
  let v₁ : RedirectState G top bot → ℝ :=
    gameVal G1_leak (avoidTarget G1_leak (redirectBot G top bot))
  let sub : (s : S) → Set (G.ActMax s) := fun s ↦
    if hs : s ∈ optSet G top then (σ₀ s).support else sub₁ ⟨s, Or.inl hs⟩
  have hsub_ne : ∀ s : S, (sub s).Nonempty := fun s ↦ by
    dsimp only [sub]; split_ifs with hs
    · exact (σ₀ s).support_nonempty
    · exact hsub₁_ne ⟨s, Or.inl hs⟩
  let G_res := restrictActMax G sub hsub_ne
  let α_res : (s : S) → PMF (sub s) := fun s ↦
    if hs : s ∈ optSet G top then
      restrictPMFToSet (σ₀ s) (by dsimp only [sub]; rw [dite_eq_left hs])
    else
      have hsub_eq : sub s = sub₁ ⟨s, Or.inl hs⟩ := dite_eq_right hs
      hsub_eq ▸ α₁ ⟨s, Or.inl hs⟩
  let leak : (s : S) → G_res.ActMin s → ℝ := fun s b ↦
    if hs : s ∈ optSet G top then
      if IsValuePreserving G top s (σ₀ s) b then 0 else ε₁
    else δ₃
  have hleak0 : ∀ s b, 0 ≤ leak s b := fun s b ↦ by
    dsimp only [leak]; split_ifs <;> linarith
  have hleak1 : ∀ s b, leak s b ≤ 1 := fun s b ↦ by
    dsimp only [leak]; have := min_le_left (1 / 2 : ℝ) ε₁; split_ifs <;> linarith
  let G_leak := leakToBot G_res bot leak hleak0 hleak1
  let v : S → ℝ := fun s ↦ if hs : s ∈ optSet G top then val s else v₁ ⟨s, Or.inl hs⟩
  have hv_top : v top = 1 := by
    dsimp only [v]; rw [dite_eq_left (top_mem_optSet G top)]
    exact gameVal_reachSet_of_mem G (Set.mem_singleton top)
  have hv_bot : v bot = 0 := by
    dsimp only [v]; rw [dite_eq_left (bot_mem_optSet G hbot hne)]
    exact (mem_zeroValSet_iff G top bot).mp (bot_mem_zeroValSet G hbot hne)
  have hv0 : ∀ s : S, 0 ≤ v s := fun s ↦ by
    dsimp only [v]; split_ifs
    · exact gameVal_nonneg G (reachTarget G top) s
    · exact (hv₁_bdd _).1
  have hv1 : ∀ s : S, v s ≤ 1 := fun s ↦ by
    dsimp only [v]; split_ifs
    · exact gameVal_le_one G (reachTarget G top) s
    · exact (hv₁_bdd _).2
  have hv_bdd : ∀ s : S, |v s| ≤ 1 := fun s ↦ abs_le.mpr ⟨by linarith [hv0 s], hv1 s⟩
  have hval_sub_eps₁ : ∀ s : S, val s - ε₁ ≤ v s := fun s ↦ by
    dsimp only [v]; split_ifs with hs
    · linarith
    · exact hv₁_approx ⟨s, Or.inl hs⟩
  have hv₁_abs : ∀ u : RedirectState G top bot, |v₁ u| ≤ 1 := fun u ↦
    abs_le.mpr ⟨by linarith [(hv₁_bdd u).1], (hv₁_bdd u).2⟩
  have hlift_opt : ∀ {s : S} (hs : s ∈ optSet G top), liftActionMax α_res s = σ₀ s := by
    intro s hs; ext a
    rw [liftActionMax_apply]; dsimp only [α_res]; rw [dite_eq_left hs, PMF.map_apply]
    by_cases ha : a ∈ (σ₀ s).support
    · have ha_sub : a ∈ sub s := by dsimp only [sub]; rw [dite_eq_left hs]; exact ha
      rw [tsum_eq_single ⟨a, ha_sub⟩]
      · rw [ite_eq_left rfl]; rfl
      · intro x hx; have : a ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm); simp [this]
    · have h0 : σ₀ s a = 0 := by_contra fun hne0 ↦ ha ((PMF.mem_support_iff (σ₀ s) a).mpr hne0)
      rw [h0, tsum_eq_zero_iff.mpr fun x ↦ by
        have hx_supp : x.1 ∈ (σ₀ s).support := by simpa [sub, hs] using x.2
        have : a ≠ x.1 := fun h ↦ ha (h ▸ hx_supp)
        simp [this]]
  have hlift_nonOpt : ∀ {s : S} (hs : s ∉ optSet G top),
      liftActionMax α_res s =
        liftActionMax (G := redirectGame G top bot) α₁
          (⟨s, Or.inl hs⟩ : RedirectState G top bot) := by
    intro s hs; ext a
    let u : RedirectState G top bot := ⟨s, Or.inl hs⟩
    have hsub_eq : sub s = sub₁ u := dite_eq_right hs
    have hα_eq : α_res s = hsub_eq.symm ▸ α₁ u := dite_eq_right hs
    have hrhs : liftActionMax (G := redirectGame G top bot) α₁ u = PMF.map Subtype.val (α₁ u) := rfl
    rw [liftActionMax_apply, hrhs, hα_eq]
    clear hα_eq; generalize sub s = U at hsub_eq; subst hsub_eq; rfl
  have hsub_pure : ∀ (s : S) (b : G_leak.ActMin s),
      v s ≤ expect (G_leak.mixedTrans s (toLeakToBotMax (memorylessMax α_res) (History.single s))
        (PMF.pure b)) v := by
    intro s b
    change v s ≤ expect (G_leak.mixedTrans s (α_res s) (PMF.pure b)) v
    rw [G_leak.expect_mixedTrans_eq s (α_res s) (PMF.pure b) hv_bdd]
    simp_rw [expect_pure]
    have hleak_step : ∀ a' : sub s,
        expect (G_leak.trans s (a' : G_leak.ActMax s) b) v =
          (1 - leak s b) * expect (G.trans s a'.1 b) v := by
      intro a'
      rw [expect_leakToBot_trans G_res bot leak hleak0 hleak1 s a' b hv_bdd, hv_bot,
        mul_zero, add_zero]
      rfl
    have hrew_step : expect (α_res s) (fun a' : G_leak.ActMax s ↦ expect (G_leak.trans s a' b) v) =
        expect (α_res s) (fun a' : sub s ↦ (1 - leak s b) * expect (G.trans s a'.1 b) v) :=
      tsum_congr fun a' ↦ congrArg _ (hleak_step a')
    refine hrew_step.trans_ge ?_
    have hpull : expect (α_res s) (fun a' : sub s ↦
          (1 - leak s b) * expect (G.trans s a'.1 b) v) =
        (1 - leak s b) * expect (liftActionMax α_res s) (fun a : G.ActMax s ↦
          expect (G.trans s a b) v) := by
      rw [liftActionMax_apply,
        expect_map (α_res s) Subtype.val (C := 1) fun a ↦ abs_expect_le _ hv_bdd]
      simp only [expect_def]
      rw [← tsum_mul_left]
      refine tsum_congr fun a' ↦ by ring
    rw [hpull]
    by_cases hs : s ∈ optSet G top
    · rw [hlift_opt hs]
      have hv_s : v s = val s := by dsimp only [v]; rw [dite_eq_left hs]
      rw [hv_s]
      by_cases hvp : IsValuePreserving G top s (σ₀ s) b
      · have hleak_0 : leak s b = 0 := by
          dsimp only [leak]; rw [dite_eq_left hs, ite_eq_left hvp]
        rw [hleak_0, sub_zero, one_mul]
        have heq_val : expect (σ₀ s) (fun a ↦ expect (G.trans s a b) v) =
            expect (σ₀ s) (fun a ↦ expect (G.trans s a b) val) := by
          simp only [expect_def]
          refine tsum_congr fun a ↦ ?_
          by_cases ha : a ∈ (σ₀ s).support
          · congr 1; refine tsum_congr fun t ↦ ?_
            by_cases ht : t ∈ (G.trans s a b).support
            · have ht_opt : t ∈ optSet G top := (hσ₀_opt s hs b).2 hvp a ha t ht
              have hvt : v t = val t := by dsimp only [v]; rw [dite_eq_left ht_opt]
              rw [hvt]
            · have ht0 : G.trans s a b t = 0 :=
                by_contra fun hne0 ↦ ht ((PMF.mem_support_iff (G.trans s a b) t).mpr hne0)
              simp [ht0]
          · have ha0 : σ₀ s a = 0 :=
              by_contra fun hne0 ↦ ha ((PMF.mem_support_iff (σ₀ s) a).mpr hne0)
            simp [ha0]
        have hm_eq : expect (G.mixedTrans s (σ₀ s) (PMF.pure b)) val =
            expect (σ₀ s) (fun a ↦ expect (G.trans s a b) val) := by
          rw [G.expect_mixedTrans_eq s (σ₀ s) (PMF.pure b) (fun t ↦
            abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) t],
              gameVal_le_one G (reachTarget G top) t⟩)]
          congr 1 with a; exact expect_pure _ _
        rw [heq_val, ← hm_eq]
        exact hvp.ge
      · have hleak_ε₁ : leak s b = ε₁ := by
          dsimp only [leak]; rw [dite_eq_left hs, ite_eq_right hvp]
        rw [hleak_ε₁]
        have hval_abs : ∀ t : S, |val t| ≤ 1 := fun t ↦
          abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) t],
            gameVal_le_one G (reachTarget G top) t⟩
        have hε₁_abs : |ε₁| ≤ 1 := by rw [abs_of_pos hε₁0]; linarith
        have hm_val_eq : expect (G.mixedTrans s (σ₀ s) (PMF.pure b)) val =
            expect (σ₀ s) (fun a ↦ expect (G.trans s a b) val) := by
          rw [G.expect_mixedTrans_eq s (σ₀ s) (PMF.pure b) hval_abs]
          congr 1 with a; exact expect_pure _ _
        have hexp_ge : expect (G.mixedTrans s (σ₀ s) (PMF.pure b)) val - ε₁ ≤
            expect (σ₀ s) (fun a ↦ expect (G.trans s a b) v) := by
          rw [hm_val_eq, ← expect_const (σ₀ s) ε₁,
            ← expect_sub (σ₀ s) (C := 1) (fun a ↦ abs_expect_le _ hval_abs) (fun _ ↦ hε₁_abs)]
          refine expect_le_of_le (σ₀ s) (C := 2)
            (fun a ↦ (abs_sub _ _).trans (by linarith [abs_expect_le (G.trans s a b) hval_abs]))
            (fun a ↦ (abs_expect_le (G.trans s a b) hv_bdd).trans (by norm_num))
            fun a ↦ ?_
          rw [← expect_const (G.trans s a b) ε₁,
            ← expect_sub (G.trans s a b) (C := 1) hval_abs (fun _ ↦ hε₁_abs)]
          exact expect_le_of_le (G.trans s a b) (C := 2)
            (fun t ↦ (abs_sub _ _).trans (by linarith [hval_abs t]))
            (fun t ↦ (hv_bdd t).trans (by norm_num))
            hval_sub_eps₁
        have hgap_b := hgap s hs b hvp
        have hexp_val_le : expect (G.mixedTrans s (σ₀ s) (PMF.pure b)) val ≤ 1 := by
          rw [hm_val_eq]
          exact expect_le_const (σ₀ s) (C := 1) fun a ↦ abs_expect_le _ hval_abs
        nlinarith
    · let u : RedirectState G top bot := ⟨s, Or.inl hs⟩
      have hv_s : v s = v₁ u := by dsimp only [v]; rw [dite_eq_right hs]
      have hleak_δ₃ : leak s b = δ₃ := by dsimp only [leak]; rw [dite_eq_right hs]
      have hu_ne_top : u ≠ redirectTop G top bot :=
        fun h ↦ hs ((show s = top from congrArg Subtype.val h) ▸ top_mem_optSet G top)
      rw [hv_s, hleak_δ₃, hlift_nonOpt hs]
      have hred := expect_redirectGame_mixedTrans_eq G top bot u
        (liftActionMax (G := G₁) α₁ u) (PMF.pure b) hv₁_abs hv₁_top hv₁_bot
      have hv_match : (fun s' : S ↦
          @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
            (fun _ ↦ gameVal G (reachTarget G top) s')
            (fun hs' ↦ v₁ ⟨s', Or.inl hs'⟩)) = v :=
        rfl
      rw [hv_match,
        G.expect_mixedTrans_eq u.1 (liftActionMax (G := G₁) α₁ u) (PMF.pure b) hv_bdd] at hred
      have hred' : expect (G₁.mixedTrans u (liftActionMax (G := G₁) α₁ u) (PMF.pure b)) v₁ =
          expect (liftActionMax (G := G₁) α₁ u) (fun a ↦ expect (G.trans u.1 a b) v) :=
        hred.trans (tsum_congr fun a ↦ congrArg _ (expect_pure _ _))
      have h1_step : v₁ u ≤
          (1 - δ₃) * expect (G₁.mixedTrans u (liftActionMax (G := G₁) α₁ u) (PMF.pure b)) v₁ := by
        have hs0 : v₁ u ≤
            expect (G1_leak.mixedTrans u (α₁ u) (PMF.pure (b : G1_leak.ActMin u))) v₁ :=
          hv₁_sub u b
        rw [G1_leak.expect_mixedTrans_eq u (α₁ u) (PMF.pure (b : G1_leak.ActMin u)) hv₁_abs] at hs0
        rw [G₁.expect_mixedTrans_eq u (liftActionMax (G := G₁) α₁ u) (PMF.pure b) hv₁_abs]
        have h1_lhs : expect (α₁ u) (fun a' ↦ expect (PMF.pure (b : G1_leak.ActMin u))
            (fun b' ↦ expect (G1_leak.trans u a' b') v₁)) =
            expect (α₁ u) (fun a' : sub₁ u ↦ expect (G1_leak.trans u a' b) v₁) := by
          congr 1 with a'; exact expect_pure _ _
        have h1_rhs : expect (liftActionMax (G := G₁) α₁ u)
            (fun a ↦ expect (PMF.pure b) (fun b' ↦ expect (G₁.trans u a b') v₁)) =
            expect (liftActionMax (G := G₁) α₁ u)
              (fun a : G₁.ActMax u ↦ expect (G₁.trans u a b) v₁) := by
          congr 1 with a; exact expect_pure _ _
        have hs1 : v₁ u ≤ expect (α₁ u) (fun a' : sub₁ u ↦ expect (G1_leak.trans u a' b) v₁) :=
          hs0.trans_eq h1_lhs
        have h1_pull : expect (α₁ u) (fun a' : sub₁ u ↦ expect (G1_leak.trans u a' b) v₁) =
            (1 - δ₃) * expect (liftActionMax (G := G₁) α₁ u)
              (fun a : G₁.ActMax u ↦ expect (G₁.trans u a b) v₁) := by
          have h_each : ∀ a' : sub₁ u,
              expect (G1_leak.trans u a' b) v₁ = (1 - δ₃) * expect (G₁.trans u a'.1 b) v₁ := by
            intro a'
            have hv₁_bot' : v₁ (redirectBot G top bot) = 0 := hv₁_bot
            rw [expect_leakToBot_trans G₁_sub (redirectBot G top bot) leak₁
              hleak₁0 hleak₁1 u a' b hv₁_abs, hv₁_bot', mul_zero, add_zero]
            have hlk : leak₁ u b = δ₃ := by dsimp only [leak₁]; exact ite_eq_right hu_ne_top
            rw [hlk]; rfl
          simp_rw [h_each]
          have hmap := expect_map (α₁ u) Subtype.val (C := 1)
            (f := fun a : G₁.ActMax u ↦ expect (G₁.trans u a b) v₁) fun _ ↦ abs_expect_le _ hv₁_abs
          have hlhs : liftActionMax (G := G₁) α₁ u = PMF.map Subtype.val (α₁ u) := rfl
          rw [hlhs]
          refine Eq.trans ?_ (congrArg _ hmap.symm)
          simp only [expect_def]
          rw [← tsum_mul_left]
          refine tsum_congr fun a' ↦ by ring
        exact hs1.trans_eq (h1_pull.trans (congrArg _ h1_rhs.symm))
      exact h1_step.trans_eq (congrArg _ hred')
  let σ_final : StrategyMax G := memorylessMax (liftActionMax α_res)
  have hmain_bound : ∀ (s₀ : S) (π : StrategyMin G),
      v s₀ ≤ playProb G s₀ σ_final π (reachTarget G top) := by
    intro s₀ π
    let σ_comb : StrategyMax G_leak := toLeakToBotMax (memorylessMax α_res)
    let π_res : StrategyMin G_res := restrictStrategyMin (sub := sub) (hne := hsub_ne) π
    let π' : StrategyMin G_leak := toLeakToBotMin π_res
    have hsub_all : ∀ h : History G_leak,
        v h.lastState ≤ expect (G_leak.mixedTrans h.lastState (σ_comb h) (π' h)) v := by
      intro h
      have hmem : σ_comb h = σ_comb (History.single h.lastState) := rfl
      rw [hmem]
      exact expect_mixedTrans_ge_of_pure_ge G_leak h.lastState _ (π' h) hv_bdd
        (hsub_pure h.lastState)
    have h_avoid_ge : v s₀ ≤ playProb G_leak s₀ σ_comb π' (avoidTarget G_leak bot) :=
      playProb_avoidTarget_ge_of_subharmonic G_leak hv0 hv1 hv_bot σ_comb π' hsub_all s₀
    have h_avoid_le_reach :
        playProb G_leak s₀ σ_comb π' (avoidTarget G_leak bot) ≤
          playProb G_leak s₀ σ_comb π' (reachTarget G_leak top) := by
      set η : ℝ := min ε₁ δ₃
      have hη0 : 0 < η := lt_min hε₁0 hδ₃0
      have hη1 : η ≤ 1 := (min_le_left _ _).trans (by linarith)
      let liftPlay (ω : Play G_leak) (k : ℕ) : Step G := ⟨(ω k).state, (ω k).actMax.1, (ω k).actMin⟩
      let badLeaky : Set (Play G_leak) := ⋂ m : ℕ, ⋃ N : ℕ,
        {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω}
      let badStuck : Set (Play G_leak) := ⋃ N : ℕ, ⋂ M : ℕ,
        liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M
      have hdiff_sub : avoidTarget G_leak bot \ reachTarget G_leak top ⊆ badLeaky ∪ badStuck := by
        intro ω ⟨hav, hnr⟩
        have hnot_bot : ∀ k : ℕ, (ω k).state ≠ bot := by
          intro k hk; exact hav ⟨k, hk⟩
        have hnot_top : ∀ k : ℕ, (ω k).state ≠ top := by
          intro k hk; exact hnr ⟨k, hk⟩
        by_cases hev : ∃ N : ℕ, ∀ k ≥ N,
            ¬ ((ω k).state ≠ top ∧ (ω k).state ≠ bot ∧
              η ≤ leak (ω k).state (ω k).actMin)
        · right
          obtain ⟨N, hN⟩ := hev
          refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun M k hk1 _ ↦ ?_⟩
          have hnot_leak : ¬ η ≤ leak (ω k).state (ω k).actMin :=
            fun hle ↦ hN k hk1 ⟨hnot_top k, hnot_bot k, hle⟩
          have hk_opt : (ω k).state ∈ optSet G top := by
            by_contra hno
            have hlk : leak (ω k).state (ω k).actMin = δ₃ := by
              dsimp only [leak]; exact dite_eq_right hno
            exact hnot_leak (hlk ▸ min_le_right ε₁ δ₃)
          have hk_vp : IsValuePreserving G top (ω k).state (σ₀ (ω k).state) (ω k).actMin := by
            by_contra hnvp
            have hlk : leak (ω k).state (ω k).actMin = ε₁ := by
              dsimp only [leak]; rw [dite_eq_left hk_opt, ite_eq_right hnvp]
            exact hnot_leak (hlk ▸ min_le_left ε₁ δ₃)
          exact ⟨⟨hk_opt, hnot_bot k⟩, hnot_top k, hk_vp⟩
        · left
          rw [not_exists] at hev
          have hinf : ∀ k₀ : ℕ, ∃ k ≥ k₀,
              (ω k).state ≠ top ∧ (ω k).state ≠ bot ∧ η ≤ leak (ω k).state (ω k).actMin := by
            intro k₀; have := hev k₀; push Not at this; exact this
          refine Set.mem_iInter.mpr fun m ↦ ?_
          have hreach_m : ∀ (m : ℕ) (k₀ : ℕ), ∃ N : ℕ,
              hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m (fun j ↦ ω (k₀ + j)) := by
            intro m; induction m with
            | zero =>
              intro k₀; refine ⟨0, ?_⟩
              change (ω (k₀ + 0)).state ≠ bot; exact hnot_bot _
            | succ m ih =>
              intro k₀
              obtain ⟨k, hk_ge, hcond_k⟩ := hinf k₀
              obtain ⟨N₁, hN₁⟩ := ih (k + 1)
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
              have hd_ind : ∀ (d : ℕ) (t₀ : ℕ),
                  (ω (t₀ + d)).state ≠ top ∧ (ω (t₀ + d)).state ≠ bot ∧
                    η ≤ leak (ω (t₀ + d)).state (ω (t₀ + d)).actMin →
                  hasAtLeastLeakyWithin (G := G_leak) top bot leak η N₁ m
                    (fun j ↦ ω (t₀ + d + 1 + j)) →
                  hasAtLeastLeakyWithin (G := G_leak) top bot leak η (d + N₁ + 1) (m + 1)
                    (fun j ↦ ω (t₀ + j)) := by
                intro d; induction d with
                | zero =>
                  intro t₀ hc hrest
                  simp only [Nat.add_zero] at hc hrest ⊢
                  rw [Nat.zero_add]
                  refine ⟨hnot_bot t₀, Or.inl ⟨hc.1, hc.2.1, hc.2.2, ?_⟩⟩
                  have hshift0 : (fun k ↦ ω (t₀ + (k + 1))) = fun j ↦ ω (t₀ + 1 + j) :=
                    funext fun j ↦ congrArg ω (by omega)
                  rw [hshift0]; exact hrest
                | succ d ihd =>
                  intro t₀ hc hrest
                  have heq1 : t₀ + (d + 1) = t₀ + 1 + d := by omega
                  have heq2 : (fun j ↦ ω (t₀ + (d + 1) + 1 + j)) =
                      fun j ↦ ω (t₀ + 1 + d + 1 + j) :=
                    funext fun j ↦ congrArg ω (by omega)
                  rw [heq1] at hc; rw [heq2] at hrest
                  have hstep1 := ihd (t₀ + 1) hc hrest
                  have hrew : (d + 1) + N₁ + 1 = (d + N₁) + 1 + 1 := by omega
                  rw [hrew]
                  refine ⟨hnot_bot t₀, ?_⟩
                  by_cases hc0 : (ω (t₀ + 0)).state ≠ top ∧ (ω (t₀ + 0)).state ≠ bot ∧
                      η ≤ leak (ω (t₀ + 0)).state (ω (t₀ + 0)).actMin
                  · left; refine ⟨hc0.1, hc0.2.1, hc0.2.2, ?_⟩
                    have hshift : (fun j ↦ ω (t₀ + (j + 1))) = fun j ↦ ω (t₀ + 1 + j) :=
                      funext fun j ↦ congrArg ω (by omega)
                    rw [hshift]
                    exact hasAtLeastLeakyWithin_mono_steps (G := G_leak) top bot leak η
                      (N := d + N₁ + 1) (m₁ := m) (m₂ := m + 1) (Nat.le_add_right m 1)
                      (ω := fun j ↦ ω (t₀ + 1 + j)) hstep1
                  · right; refine ⟨hc0, ?_⟩
                    have hshift : (fun j ↦ ω (t₀ + (j + 1))) = fun j ↦ ω (t₀ + 1 + j) :=
                      funext fun j ↦ congrArg ω (by omega)
                    rw [hshift]; exact hstep1
              exact ⟨d + N₁ + 1, hd_ind d k₀ hcond_k hN₁⟩
          obtain ⟨N, hN⟩ := hreach_m m 0
          exact Set.mem_iUnion.mpr ⟨N, by simpa using hN⟩
      have hbadLeaky_null : playMeasure G_leak s₀ σ_comb π' badLeaky = 0 := by
        have hle_m : ∀ m : ℕ, playProb G_leak s₀ σ_comb π' badLeaky ≤ (1 - η) ^ m := by
          intro m
          have hsub_m : badLeaky ⊆ ⋃ N : ℕ,
              {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω} :=
            Set.iInter_subset _ m
          have htend_N := MeasureTheory.tendsto_measure_iUnion_atTop
            (μ := playMeasure G_leak s₀ σ_comb π')
            (s := fun N : ℕ ↦
              {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω})
            (fun _ _ hN ω' hω ↦
              hasAtLeastLeakyWithin_mono_horizon (G := G_leak) top bot leak η hN
                (Set.mem_ofPred.mp hω))
          have htoReal : Filter.Tendsto
              (fun N : ℕ ↦ playProb G_leak s₀ σ_comb π'
                {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω})
              Filter.atTop
              (nhds (playProb G_leak s₀ σ_comb π' (⋃ N : ℕ,
                {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω}))) :=
            (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htend_N
          have hunion_le : playProb G_leak s₀ σ_comb π' (⋃ N : ℕ,
              {ω : Play G_leak | hasAtLeastLeakyWithin (G := G_leak) top bot leak η N m ω}) ≤
              (1 - η) ^ m :=
            le_of_tendsto' htoReal fun N ↦
              playProb_hasAtLeastLeakyWithin_le G_res top bot leak hleak0 hleak1 hη0 hη1 N m
                s₀ (memorylessMax α_res) π_res
          exact (playProb_mono G_leak s₀ σ_comb π' hsub_m).trans hunion_le
        have hzero_p : playProb G_leak s₀ σ_comb π' badLeaky = 0 :=
          le_antisymm (ge_of_tendsto'
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)) hle_m)
            (playProb_nonneg _ _ _ _ _)
        rw [playProb_def, ENNReal.toReal_eq_zero_iff] at hzero_p
        exact hzero_p.resolve_right (MeasureTheory.measure_ne_top _ _)
      have hbadStuck_null : playMeasure G_leak s₀ σ_comb π' badStuck = 0 := by
        refine MeasureTheory.measure_iUnion_null fun N ↦ ?_
        have hlift_meas : Measurable liftPlay :=
          Measurable.of_eval fun k ↦
            Measurable.comp (g := fun z : Step G_leak ↦ (⟨z.state, z.actMax.1, z.actMin⟩ : Step G))
              (f := fun ω : Play G_leak ↦ ω k) (fun _ _ ↦ trivial)
              (measurable_pi_apply k)
        have hanti : Antitone fun M : ℕ ↦
            liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M := by
          intro M₁ M₂ hM ω hω k hk1 hk2; exact hω k hk1 (by omega)
        have htend_M := MeasureTheory.tendsto_measure_iInter_atTop
          (μ := playMeasure G_leak s₀ σ_comb π')
          (fun M ↦ (hlift_meas (measurableSet_stayOptPosFromWithin G hfinMin htop hbot hne hzero
            N M)).nullMeasurableSet)
          hanti ⟨0, MeasureTheory.measure_ne_top _ _⟩
        have htoReal : Filter.Tendsto
            (fun M : ℕ ↦ playProb G_leak s₀ σ_comb π'
              (liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M))
            Filter.atTop
            (nhds (playProb G_leak s₀ σ_comb π' (⋂ M : ℕ,
              liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M))) :=
          (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htend_M
        have hevent_eq : (⋂ M : ℕ, stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) =
            stayOptPosFromEvent G hfinMin htop hbot hne hzero N := by
          ext ω; simp only [stayOptPosFromWithin, stayOptPosFromEvent_def, Set.mem_iInter,
            Set.mem_ofPred_eq]
          exact ⟨fun h k hk ↦ h (k - N) k hk (by omega), fun h M k hk _ ↦ h k hk⟩
        have hevent_zero :
            playProb G s₀ σ_final π (stayOptPosFromEvent G hfinMin htop hbot hne hzero N) = 0 :=
          playProb_stayOptPosFromEvent_eq_zero G hfinMin htop hbot hne hzero N s₀ σ_final π
            (fun h hh ↦ hlift_opt hh.1)
        have hanti_G : Antitone fun M : ℕ ↦
            stayOptPosFromWithin G hfinMin htop hbot hne hzero N M :=
          fun M₁ M₂ hM _ hω k hk1 hk2 ↦ hω k hk1 (by omega)
        have htend_G := MeasureTheory.tendsto_measure_iInter_atTop
          (μ := playMeasure G s₀ σ_final π)
          (fun M ↦ (measurableSet_stayOptPosFromWithin G hfinMin htop hbot hne hzero
            N M).nullMeasurableSet)
          hanti_G ⟨0, MeasureTheory.measure_ne_top _ _⟩
        have htoReal_G : Filter.Tendsto
            (fun M : ℕ ↦ playProb G s₀ σ_final π
              (stayOptPosFromWithin G hfinMin htop hbot hne hzero N M))
            Filter.atTop
            (nhds (playProb G s₀ σ_final π (⋂ M : ℕ,
              stayOptPosFromWithin G hfinMin htop hbot hne hzero N M))) :=
          (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htend_G
        rw [hevent_eq, hevent_zero] at htoReal_G
        have hlim_le : playProb G_leak s₀ σ_comb π' (⋂ M : ℕ,
            liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) ≤ 0 :=
          le_of_tendsto_of_tendsto' htoReal htoReal_G fun M ↦
            playProb_leakToBot_restrict_stayOptPosFromWithin_le G hfinMin htop hbot hne hzero
              sub hsub_ne leak hleak0 hleak1 N M s₀ α_res π
        have hp0 : playProb G_leak s₀ σ_comb π' (⋂ M : ℕ,
            liftPlay ⁻¹' stayOptPosFromWithin G hfinMin htop hbot hne hzero N M) = 0 :=
          le_antisymm hlim_le (playProb_nonneg _ _ _ _ _)
        rw [playProb_def, ENNReal.toReal_eq_zero_iff] at hp0
        exact hp0.resolve_right (MeasureTheory.measure_ne_top _ _)
      have hdiff_null :
          playMeasure G_leak s₀ σ_comb π' (avoidTarget G_leak bot \ reachTarget G_leak top) = 0 :=
        le_antisymm ((MeasureTheory.measure_mono hdiff_sub).trans
          ((MeasureTheory.measure_union_le _ _).trans (by simp [hbadLeaky_null, hbadStuck_null])))
          bot_le
      have hav_sub : avoidTarget G_leak bot ⊆
          reachTarget G_leak top ∪ (avoidTarget G_leak bot \ reachTarget G_leak top) :=
        fun ω hω ↦ by
          by_cases hr : ω ∈ reachTarget G_leak top
          · exact Or.inl hr
          · exact Or.inr ⟨hω, hr⟩
      have hm_le :=
        (MeasureTheory.measure_mono (μ := playMeasure G_leak s₀ σ_comb π') hav_sub).trans
          (MeasureTheory.measure_union_le _ _)
      rw [hdiff_null, add_zero] at hm_le
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hm_le
    have h_reach_le_res :
        playProb G_leak s₀ σ_comb π' (reachTarget G_leak top) ≤
          playProb G_res s₀ (memorylessMax α_res) π_res (reachTarget G_res top) :=
      playProb_leakToBot_reachTarget_le G_res
        (restrictActMax_isSink G sub hsub_ne hbot) hne.symm leak hleak0 hleak1
        s₀ (memorylessMax α_res) π_res
    have h_res_eq :
        playProb G_res s₀ (memorylessMax α_res) π_res (reachTarget G_res top) =
          playProb G s₀ σ_final π (reachTarget G top) :=
      playProb_restrictActMax_memoryless_reachSet G sub hsub_ne α_res π {top} s₀
    linarith
  refine ⟨σ_final, isMemorylessMax_memorylessMax _, ?_, ?_⟩
  · intro s₀ π
    have h1 := hmain_bound s₀ π
    have h2 := hval_sub_eps₁ s₀
    dsimp only [val] at h2; linarith
  · intro s₀ hs₀
    rw [isOptimalMax_iff]; intro π
    have h1 := hmain_bound s₀ π
    have hv_eq : v s₀ = val s₀ := by dsimp only [v]; rw [dite_eq_left hs₀]
    dsimp only [val] at hv_eq; linarith

/-- **Theorem 1 (`theorem:main`, `esparza.tex:731-734`)**: In every finite-state concurrent
stochastic reachability game where Min's action sets are finite (while Max's action sets may be
countably infinite), for every $\varepsilon > 0$ there exists a memoryless strategy $\sigma$ for
Max that is $\varepsilon$-optimal from every state $s \in S$ and simultaneously optimal from every
state $s \in S$ from which Max has an optimal strategy. -/
theorem exists_memoryless_isEpsOptimalMax_and_isOptimalMax_reachTarget
    (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top : S} (htop : G.IsSink top) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : StrategyMax G, IsMemorylessMax σ ∧
      (∀ s : S, IsEpsOptimalMax G (reachTarget G top) s ε σ) ∧
      (∀ s ∈ optSet G top, IsOptimalMax G (reachTarget G top) s σ) := by
  classical
  let G_opt := adjoinSinkGame G
  let top_opt : Option S := some top
  let bot_opt : Option S := none
  have htop_opt : G_opt.IsSink top_opt := adjoinSinkGame_isSink_some G htop
  have hbot_opt : G_opt.IsSink bot_opt := adjoinSinkGame_isSink_none G
  have hne_opt : top_opt ≠ bot_opt := Option.some_ne_none top
  have hfinMin_opt : ∀ u : Option S, Finite (G_opt.ActMin u) := fun u ↦ by
    cases u with
    | some s => exact hfinMin s
    | none => exact Finite.of_fintype PUnit.{w + 1}
  let G_col := collapseGame G_opt top_opt bot_opt
  let top_col := collapseTop G_opt (bot := bot_opt) htop_opt
  let bot_col := collapseBot G_opt top_opt bot_opt
  have htop_col : G_col.IsSink top_col := collapseGame_isSink_top G_opt htop_opt
  have hbot_col : G_col.IsSink bot_col := collapseGame_isSink_bot G_opt hbot_opt hne_opt
  have hne_col : top_col ≠ bot_col := collapseTop_ne_collapseBot G_opt htop_opt hne_opt
  have hzero_col : zeroValSet G_col top_col = {bot_col} :=
    zeroValSet_collapseGame G_opt hfinMin_opt htop_opt hbot_opt hne_opt
  have hfinMin_col : ∀ u : CollapseState G_opt top_opt bot_opt, Finite (G_col.ActMin u) :=
    fun u ↦ hfinMin_opt u.1
  obtain ⟨σ_col, hmem_col, heps_col, hopt_col⟩ :=
    exists_memoryless_opt_of_unique_zeroVal G_col hfinMin_col htop_col hbot_col hne_col hzero_col hε
  rcases hmem_col with ⟨α_col, hσ_col⟩
  rw [hσ_col] at heps_col hopt_col
  let α_opt : (u : Option S) → PMF (G_opt.ActMax u) := liftCollapseActionMax α_col
  let α : (s : S) → PMF (G.ActMax s) := fun s ↦ α_opt (some s)
  refine ⟨memorylessMax α, isMemorylessMax_memorylessMax α, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact isEpsOptimalMax_restrictOption G top α_opt
      (isEpsOptimalMax_liftCollapseActionMax G_opt hfinMin_opt htop_opt hbot_opt hne_opt
        hε.le α_col heps_col) s
  · exact isOptimalMax_restrictOption G top α_opt
      (fun u hu ↦ isOptimalMax_liftCollapseActionMax G_opt hfinMin_opt htop_opt hbot_opt hne_opt
        α_col hopt_col hu) hs

end OptimalReachabilityProof

end Papers.arxiv_2401_13390
