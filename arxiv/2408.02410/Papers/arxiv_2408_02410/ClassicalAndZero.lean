module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Papers.arxiv_2408_02410.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Responder Subgame Nash Equilibria, Classical Cases, and Zero-Offer SPNEs

Formalization of responder subgame Nash equilibria (with and without rejection), the no-rejection
theorem in positive-offer subgames, the linear simplex best-response support characterization,
extensive-form subgame-perfect Nash equilibria (SPNE), classical 1P–1R, 1P–LR, and KP–1R benchmarks,
and degenerate zero-offer SPNEs for general $(K, L)$ (`arXiv:2408.02410v1`).

## Main declarations

- `Papers.arxiv_2408_02410.IsResponderSubgameNashWithReject`,
  `Papers.arxiv_2408_02410.IsResponderSubgameNash`,
  `Papers.arxiv_2408_02410.isResponderSubgameNashWithReject_iff_isResponderSubgameNash`,
  `Papers.arxiv_2408_02410.responderPayoff_update_eq_base_add_sum_erase`,
  `Papers.arxiv_2408_02410.isBestResponseOn_responderPayoff_simplex_iff`: responder subgame Nash
  equilibria, no-rejection theorem, and linear best-response support characterization.
- `Papers.arxiv_2408_02410.IsSubgamePerfectEquilibrium`,
  `Papers.arxiv_2408_02410.IsTwoStageNormalFormNash`,
  `Papers.arxiv_2408_02410.exists_continuum_nash_one_one`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_one_one_iff`,
  `Papers.arxiv_2408_02410.isGridSPNE_one_many_eps`,
  `Papers.arxiv_2408_02410.isGridSPNE_one_one_eps`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_one_many_iff`,
  `Papers.arxiv_2408_02410.exists_pair_offer_one_of_spne_many_one`,
  `Papers.arxiv_2408_02410.exists_spne_many_one_of_pair_offer_one`: extensive-form SPNE and
  classical 1P–1R, 1P–LR, and KP–1R benchmarks.
- `Papers.arxiv_2408_02410.not_isSubgamePerfectEquilibrium_zero_of_lt`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_zero_iff_exists_embedding`,
  `Papers.arxiv_2408_02410.exists_zero_spne_extending_embedding`,
  `Papers.arxiv_2408_02410.exists_zero_spne_iff_le`: general $(K, L)$ zero-offer SPNE
  characterization.

## Source correspondence

Anchored to `main.tex` and `supplementary.tex`
(`arXiv:2408.02410v1`):
- `\label{sec:model}`: `IsSubgamePerfectEquilibrium`, `IsTwoStageNormalFormNash`,
  `exists_continuum_nash_one_one`, `isSubgamePerfectEquilibrium_one_one_iff`,
  `isGridSPNE_one_many_eps`, `isGridSPNE_one_one_eps`,
  `isSubgamePerfectEquilibrium_one_many_iff`, `exists_pair_offer_one_of_spne_many_one`,
  `exists_spne_many_one_of_pair_offer_one`.
- `\label{sec:generalPR}` and `\label{eq:resp_derivative}`:
  `IsResponderSubgameNashWithReject`, `IsResponderSubgameNash`,
  `isResponderSubgameNashWithReject_iff_isResponderSubgameNash`,
  `responderPayoff_update_eq_base_add_sum_erase`,
  `isBestResponseOn_responderPayoff_simplex_iff`, `proposerPayoff_zero_eq_one_iff`,
  `eq_one_of_unique_pos_offer_subgameNash`, `zero_spne_proposerPayoff_eq_one_and_exists_embedding`,
  `not_isSubgamePerfectEquilibrium_zero_of_lt`,
  `isSubgamePerfectEquilibrium_zero_iff_exists_embedding`,
  `exists_zero_spne_extending_embedding`, `exists_zero_spne_iff_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Responder Subgame Nash Equilibria and No-Rejection Theorem -/

section SubgameEquilibria

/-- Responder subgame Nash equilibrium predicate allowing positive rejection probability
(`subSimplex K` per responder). -/
def IsResponderSubgameNashWithReject {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin L ↦ subSimplex K)
    (fun l p' ↦ responderPayoff s p' l) p

/-- Definitional equality for `IsResponderSubgameNashWithReject`. -/
theorem isResponderSubgameNashWithReject_def {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) :
    IsResponderSubgameNashWithReject s p =
      GameTheory.IsNashEquilibriumOn (fun _ : Fin L ↦ subSimplex K)
        (fun l p' ↦ responderPayoff s p' l) p := rfl

@[simp, grind =]
theorem isResponderSubgameNashWithReject_iff {K L : ℕ} {s : Fin K → ℝ}
    {p : Fin L → Fin K → ℝ} :
    IsResponderSubgameNashWithReject s p ↔
      (∀ l, p l ∈ subSimplex K) ∧
        ∀ l, ∀ q ∈ subSimplex K,
          responderPayoff s (Function.update p l q) l ≤ responderPayoff s p l :=
  GameTheory.isNashEquilibriumOn_iff

/-- Responder subgame Nash equilibrium predicate restricted to non-rejecting simplex strategies
(`simplexSet K` per responder). -/
def IsResponderSubgameNash {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin L ↦ simplexSet K)
    (fun l p' ↦ responderPayoff s p' l) p

/-- Definitional equality for `IsResponderSubgameNash`. -/
theorem isResponderSubgameNash_def {K L : ℕ} (s : Fin K → ℝ) (p : Fin L → Fin K → ℝ) :
    IsResponderSubgameNash s p =
      GameTheory.IsNashEquilibriumOn (fun _ : Fin L ↦ simplexSet K)
        (fun l p' ↦ responderPayoff s p' l) p := rfl

@[simp, grind =]
theorem isResponderSubgameNash_iff {K L : ℕ} {s : Fin K → ℝ} {p : Fin L → Fin K → ℝ} :
    IsResponderSubgameNash s p ↔
      (∀ l, p l ∈ simplexSet K) ∧
        ∀ l, ∀ q ∈ simplexSet K,
          responderPayoff s (Function.update p l q) l ≤ responderPayoff s p l :=
  GameTheory.isNashEquilibriumOn_iff

/-- Under zero offers $s = 0$, every strategy profile $p \in \mathrm{responderSubStrategySet}\,K\,L$
is a responder subgame Nash equilibrium allowing rejection. -/
theorem isResponderSubgameNashWithReject_zero_iff {K L : ℕ} {p : Fin L → Fin K → ℝ} :
    IsResponderSubgameNashWithReject (0 : Fin K → ℝ) p ↔ p ∈ responderSubStrategySet K L := by
  simp only [isResponderSubgameNashWithReject_iff, mem_responderSubStrategySet_iff,
    responderPayoff_zero, le_refl, implies_true, and_true]

private lemma add_unused_mass_mem_simplexSet {K : ℕ} {q : Fin K → ℝ} (hq : q ∈ subSimplex K)
    (i₀ : Fin K) : Function.update q i₀ (q i₀ + (1 - ∑ i, q i)) ∈ simplexSet K := by
  let q' := Function.update q i₀ (q i₀ + (1 - ∑ i, q i))
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]; linarith [hq.1 i, hq.2]
    · simp only [Function.update_of_ne hi]; exact hq.1 i
  · rw [← Finset.add_sum_erase Finset.univ q' (Finset.mem_univ i₀)]
    have herase : ∑ i ∈ Finset.univ.erase i₀, q' i = ∑ i ∈ Finset.univ.erase i₀, q i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have htot := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)
    simp only [q', Function.update_self] at herase ⊢; linarith

/-- **No-rejection theorem in positive-offer subgames**: whenever $s \in [0, 1]^K$ has at least
one strictly positive offer $s_{i_0} > 0$, a responder strategy profile $p$ is a Nash equilibrium
allowing rejection (`subSimplex K`) if and only if it assigns zero probability to rejection
($\forall l,\, \sum_i p_{l,i} = 1$) and is a Nash equilibrium on `simplexSet K`. -/
theorem isResponderSubgameNashWithReject_iff_isResponderSubgameNash {K L : ℕ} {s : Fin K → ℝ}
    (hs : s ∈ offerSet K) (hpos : ∃ i, 0 < s i) {p : Fin L → Fin K → ℝ} :
    IsResponderSubgameNashWithReject s p ↔ IsResponderSubgameNash s p := by
  obtain ⟨i₀, hi₀⟩ := hpos
  constructor
  · intro h
    rw [isResponderSubgameNashWithReject_iff] at h
    have hp_sub : p ∈ responderSubStrategySet K L := mem_responderSubStrategySet_iff.mpr h.1
    have hsum_one (l : Fin L) : ∑ i, p l i = 1 := by
      by_contra hne
      have hδ : 0 < 1 - ∑ i, p l i := sub_pos.mpr (lt_of_le_of_ne (h.1 l).2 hne)
      let q := Function.update (p l) i₀ (p l i₀ + (1 - ∑ i, p l i))
      have hle := h.2 l q
        (simplexSet_subset_subSimplex K (add_unused_mass_mem_simplexSet (h.1 l) i₀))
      rw [responderPayoff_update_self, responderPayoff_apply] at hle
      have hdiff :
          (∑ i : Fin K, s i * responderWeight p l i * q i) -
            (∑ i : Fin K, s i * responderWeight p l i * p l i) =
            s i₀ * responderWeight p l i₀ * (1 - ∑ i, p l i) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
        · simp only [q, Function.update_self]; ring
        · intro i _ hii₀; simp only [q, Function.update_of_ne hii₀, sub_self]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      linarith [mul_pos (mul_pos hi₀ (responderWeight_pos hp_sub l i₀)) hδ]
    exact isResponderSubgameNash_iff.mpr
      ⟨fun l ↦ ⟨(h.1 l).1, hsum_one l⟩, fun l q hq ↦ h.2 l q (simplexSet_subset_subSimplex K hq)⟩
  · intro h
    rw [isResponderSubgameNash_iff] at h
    have hp_sub : p ∈ responderSubStrategySet K L :=
      responderSimplexStrategySet_subset_responderSubStrategySet K L
        (mem_responderSimplexStrategySet_iff.mpr h.1)
    refine isResponderSubgameNashWithReject_iff.mpr
      ⟨fun l ↦ simplexSet_subset_subSimplex K (h.1 l), fun l q hq ↦ ?_⟩
    let q' := Function.update q i₀ (q i₀ + (1 - ∑ i, q i))
    refine (?_ : responderPayoff s (Function.update p l q) l ≤
        responderPayoff s (Function.update p l q') l).trans
      (h.2 l q' (add_unused_mass_mem_simplexSet hq i₀))
    rw [responderPayoff_update_self, responderPayoff_update_self]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp only [q', Function.update_self]
      exact mul_le_mul_of_nonneg_left (by linarith [hq.2])
        (mul_nonneg (mem_offerSet_iff.mp hs i).1 (responderWeight_pos hp_sub l i).le)
    · simp only [q', Function.update_of_ne hi, le_refl]

/-- Coordinate-elimination identity on the simplex: when $\sum_j q_j = 1$, eliminating coordinate
$k$ via $q_k = 1 - \sum_{i \ne k} q_i$ expresses $\Pi_{R,l}(s, (p_{-l}, q))$ with linear marginal
slope $s_i W_{l,i}(p) - s_k W_{l,k}(p)$ in each coordinate $i \ne k$. -/
theorem responderPayoff_update_eq_base_add_sum_erase {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) (l : Fin L) {q : Fin K → ℝ} (hq : ∑ i, q i = 1) (k : Fin K) :
    responderPayoff s (Function.update p l q) l =
      s k * responderWeight p l k +
        ∑ i ∈ Finset.univ.erase k,
          (s i * responderWeight p l i - s k * responderWeight p l k) * q i := by
  rw [responderPayoff_update_self,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ s i * responderWeight p l i * q i)
      (Finset.mem_univ k)]
  have hqk : q k = 1 - ∑ i ∈ Finset.univ.erase k, q i := by
    have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ k); linarith
  simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hqk]; ring

/-- **Simplex best-response support characterization**: a mixed strategy
$q \in \mathrm{simplexSet}\,K$ is a constrained best response for responder $l$ on `simplexSet K`
if and only if every proposer $i$ played with positive probability ($q_i > 0$) attains the maximal
weighted offer $s_i W_{l,i}(p) \ge s_j W_{l,j}(p)$ across all proposers $j$. -/
theorem isBestResponseOn_responderPayoff_simplex_iff {K L : ℕ} (s : Fin K → ℝ)
    (p : Fin L → Fin K → ℝ) (l : Fin L) (q : Fin K → ℝ) :
    GameTheory.IsBestResponseOn (fun _ : Fin L ↦ simplexSet K)
      (fun l' p' ↦ responderPayoff s p' l') l p q ↔
      q ∈ simplexSet K ∧
        ∀ i : Fin K, 0 < q i → ∀ j : Fin K,
          s j * responderWeight p l j ≤ s i * responderWeight p l i := by
  rw [GameTheory.isBestResponseOn_iff]
  have hsingle_pay (m : Fin K) :
      responderPayoff s (Function.update p l (Pi.single m 1)) l = s m * responderWeight p l m := by
    rw [responderPayoff_update_self, Finset.sum_eq_single m]
    · simp only [Pi.single_eq_same, mul_one]
    · intro r _ hrm; simp only [Pi.single_eq_of_ne hrm, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  constructor
  · rintro ⟨hq, hopt⟩
    have hv (m : Fin K) :
        s m * responderWeight p l m ≤ responderPayoff s (Function.update p l q) l :=
      hsingle_pay m ▸ hopt (Pi.single m 1) (single_mem_simplexSet m)
    refine ⟨hq, fun i hqi j ↦ (hv j).trans ?_⟩
    by_contra hlt; push Not at hlt
    have hstrict : ∑ m : Fin K, s m * responderWeight p l m * q m <
        ∑ m : Fin K, responderPayoff s (Function.update p l q) l * q m :=
      Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_right (hv m) (hq.1 m))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right hlt hqi⟩
    rw [← Finset.mul_sum, hq.2, mul_one, ← responderPayoff_update_self] at hstrict
    exact hstrict.false
  · rintro ⟨hq, hsupp⟩
    refine ⟨hq, fun z hz ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin K, 0 < q i₀ := by
      by_contra hall; push Not at hall
      linarith [hq.2, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (hall i) (hq.1 i)]
    have hmax := hsupp i₀ hi₀
    have hq_eq :
        ∑ i : Fin K, s i * responderWeight p l i * q i = s i₀ * responderWeight p l i₀ := by
      rw [show (∑ i : Fin K, s i * responderWeight p l i * q i) =
          ∑ i : Fin K, s i₀ * responderWeight p l i₀ * q i from
        Finset.sum_congr rfl fun i _ ↦ by
          rcases lt_or_eq_of_le (hq.1 i) with hpos_i | hzero_i
          · rw [le_antisymm (hsupp i hpos_i i₀) (hmax i)]
          · rw [← hzero_i, mul_zero, mul_zero],
        ← Finset.mul_sum, hq.2, mul_one]
    rw [responderPayoff_update_self, responderPayoff_update_self, hq_eq,
      ← mul_one (s i₀ * responderWeight p l i₀), ← hz.2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmax i) (hz.1 i)

end SubgameEquilibria

/-! ### 2. Extensive-Form SPNE, Classical Cases, and Degenerate Zero-Offer SPNEs -/

section SubgamePerfectAndBenchmarks

/-- Extensive-form subgame-perfect Nash equilibrium (SPNE) of the two-stage MPMR Ultimatum Game:
responders play a subgame Nash equilibrium on every $s' \in [0, 1]^K$, and proposers play a Nash
equilibrium in $[0, 1]^K$ given $\sigma$. -/
def IsSubgamePerfectEquilibrium {K L : ℕ} (s : Fin K → ℝ)
    (σ : (Fin K → ℝ) → Fin L → Fin K → ℝ) : Prop :=
  (∀ s' ∈ offerSet K, IsResponderSubgameNashWithReject s' (σ s')) ∧
    GameTheory.IsNashEquilibriumOn (fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1)
      (fun i s' ↦ proposerPayoff s' (σ s') i) s

/-- Definitional equality for `IsSubgamePerfectEquilibrium`. -/
theorem isSubgamePerfectEquilibrium_def {K L : ℕ} (s : Fin K → ℝ)
    (σ : (Fin K → ℝ) → Fin L → Fin K → ℝ) : IsSubgamePerfectEquilibrium s σ =
      ((∀ s' ∈ offerSet K, IsResponderSubgameNashWithReject s' (σ s')) ∧
        GameTheory.IsNashEquilibriumOn (fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1)
          (fun i s' ↦ proposerPayoff s' (σ s') i) s) := rfl

@[grind =]
theorem isSubgamePerfectEquilibrium_iff {K L : ℕ} {s : Fin K → ℝ}
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ} :
    IsSubgamePerfectEquilibrium s σ ↔
      (∀ s' ∈ offerSet K, IsResponderSubgameNashWithReject s' (σ s')) ∧ s ∈ offerSet K ∧
        ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          proposerPayoff (Function.update s i x) (σ (Function.update s i x)) i ≤
            proposerPayoff s (σ s) i := by
  simp only [IsSubgamePerfectEquilibrium, GameTheory.isNashEquilibriumOn_iff, mem_offerSet_iff,
    Set.mem_Icc]

/-- Unrefined normal-form Nash equilibrium of the two-stage MPMR Ultimatum Game. -/
def IsTwoStageNormalFormNash {K L : ℕ} (s : Fin K → ℝ)
    (σ : (Fin K → ℝ) → Fin L → Fin K → ℝ) : Prop :=
  s ∈ offerSet K ∧ (∀ s', σ s' ∈ responderSubStrategySet K L) ∧
    (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      proposerPayoff (Function.update s i x) (σ (Function.update s i x)) i ≤
        proposerPayoff s (σ s) i) ∧ IsResponderSubgameNashWithReject s (σ s)

/-- Definitional equality for `IsTwoStageNormalFormNash`. -/
theorem isTwoStageNormalFormNash_def {K L : ℕ} (s : Fin K → ℝ)
    (σ : (Fin K → ℝ) → Fin L → Fin K → ℝ) : IsTwoStageNormalFormNash s σ =
      (s ∈ offerSet K ∧ (∀ s', σ s' ∈ responderSubStrategySet K L) ∧
        (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          proposerPayoff (Function.update s i x) (σ (Function.update s i x)) i ≤
            proposerPayoff s (σ s) i) ∧ IsResponderSubgameNashWithReject s (σ s)) := rfl

/-- Every SPNE with contingent responder plans in `responderSubStrategySet K L` is normal-form
Nash. -/
theorem IsSubgamePerfectEquilibrium.isTwoStageNormalFormNash {K L : ℕ} {s : Fin K → ℝ}
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ} (h : IsSubgamePerfectEquilibrium s σ)
    (hσ : ∀ s', σ s' ∈ responderSubStrategySet K L) : IsTwoStageNormalFormNash s σ := by
  rw [isSubgamePerfectEquilibrium_iff] at h; exact ⟨h.2.1, hσ, h.2.2, h.1 s h.2.1⟩

/-- **1P–1R continuum of unrefined Nash equilibria**: for every $s_0 \in [0, 1]$, offering $s_0$
with threshold acceptance $s_0 \le s'_0$ or exact-match acceptance $s'_0 = s_0$ is a Nash
equilibrium. -/
theorem exists_continuum_nash_one_one (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsTwoStageNormalFormNash (K := 1) (L := 1) (fun _ ↦ s₀)
        (fun s' _ _ ↦ if s₀ ≤ s' 0 then 1 else 0) ∧
      IsTwoStageNormalFormNash (K := 1) (L := 1) (fun _ ↦ s₀)
        (fun s' _ _ ↦ if s' 0 = s₀ then 1 else 0) := by
  have hsub_thresh (c : Prop) [Decidable c] :
      (fun _ : Fin 1 ↦ if c then (1 : ℝ) else 0) ∈ subSimplex 1 := by
    simp only [mem_subSimplex_iff, Fin.sum_univ_one]
    split_ifs <;> exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hresp_opt : IsResponderSubgameNashWithReject (K := 1) (L := 1) (fun _ ↦ s₀)
      (fun _ _ ↦ (1 : ℝ)) := by
    refine isResponderSubgameNashWithReject_iff.mpr ⟨fun _ ↦ ?_, fun l q hq ↦ ?_⟩
    · simp only [mem_subSimplex_iff, Fin.sum_univ_one, zero_le_one, le_refl, implies_true, and_self]
    · rw [Fin.eq_zero l]
      simp only [responderPayoff_apply, Fin.sum_univ_one, responderWeight_one_right, mul_one,
        Function.update_self]
      exact mul_le_of_le_one_right hs₀.1 (apply_le_one_of_mem_subSimplex hq 0)
  constructor
  · refine ⟨fun _ _ ↦ hs₀, fun _ _ _ ↦ hsub_thresh _, fun i x _ ↦ ?_,
      by simpa only [le_refl, ↓reduceIte] using hresp_opt⟩
    rw [Fin.eq_zero i]
    simp only [proposerPayoff_apply, Fin.prod_univ_one, Function.update_self, le_refl, ↓reduceIte,
      sub_self, sub_zero, mul_one]
    split_ifs with hge <;> simp only [sub_self, sub_zero, mul_one, mul_zero] <;> linarith [hs₀.2]
  · refine ⟨fun _ _ ↦ hs₀, fun _ _ _ ↦ hsub_thresh _, fun i x _ ↦ ?_,
      by simpa only [↓reduceIte] using hresp_opt⟩
    rw [Fin.eq_zero i]
    simp only [proposerPayoff_apply, Fin.prod_univ_one, Function.update_self, ↓reduceIte,
      sub_self, sub_zero, mul_one]
    split_ifs with heq
    · subst heq; simp only [sub_self, sub_zero, mul_one, le_refl]
    · simp only [sub_zero, sub_self, mul_zero]; linarith [hs₀.2]

/-- If proposer $i$ makes the unique positive offer ($s_i > 0$ and $s_j = 0$ for $j \ne i$), every
responder in a subgame Nash equilibrium chooses proposer $i$ with probability $1$. -/
theorem eq_one_of_unique_pos_offer_subgameNash {K L : ℕ} {s : Fin K → ℝ} (hs : s ∈ offerSet K)
    {i : Fin K} (hi : 0 < s i) (hzero : ∀ j : Fin K, j ≠ i → s j = 0)
    {p : Fin L → Fin K → ℝ} (hp : IsResponderSubgameNashWithReject s p) (l : Fin L) :
    p l i = 1 := by
  have hsimp := (isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨i, hi⟩).mp hp
  have hp_sub : p ∈ responderSubStrategySet K L :=
    responderSimplexStrategySet_subset_responderSubStrategySet K L
      (mem_responderSimplexStrategySet_iff.mpr (isResponderSubgameNash_iff.mp hsimp).1)
  have hbr := (isBestResponseOn_responderPayoff_simplex_iff s p l (p l)).mp
    ((GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hsimp) l)
  have hother0 : ∀ j ∈ Finset.univ.erase i, p l j = 0 := by
    intro j hj; by_contra hj_ne
    have hle := hbr.2 j (lt_of_le_of_ne (hbr.1.1 j) (Ne.symm hj_ne)) i
    rw [hzero j (Finset.ne_of_mem_erase hj), zero_mul] at hle
    linarith [mul_pos hi (responderWeight_pos hp_sub l i)]
  have hsum := Finset.add_sum_erase Finset.univ (p l) (Finset.mem_univ i)
  rw [hbr.1.2, Finset.sum_eq_zero hother0, add_zero] at hsum; exact hsum

/-- When $K = 1$, in any subgame with positive offer $s'_0 > 0$, every responder accepts with
probability $1$. -/
theorem eq_one_of_isResponderSubgameNashWithReject_one_proposer {L : ℕ} {s' : Fin 1 → ℝ}
    (hs' : s' ∈ offerSet 1) (hpos : 0 < s' 0) {p : Fin L → Fin 1 → ℝ}
    (hp : IsResponderSubgameNashWithReject s' p) (l : Fin L) : p l 0 = 1 :=
  eq_one_of_unique_pos_offer_subgameNash hs' hpos (fun j hj ↦ (hj (Fin.eq_zero j)).elim) hp l

/-- At zero offers $s = 0$, proposer $i$ earns payoff $1$ iff some responder chooses $i$ with
probability $1$. -/
theorem proposerPayoff_zero_eq_one_iff {K L : ℕ} {p : Fin L → Fin K → ℝ} {i : Fin K} :
    proposerPayoff (0 : Fin K → ℝ) p i = 1 ↔ ∃ l : Fin L, p l i = 1 := by
  rw [proposerPayoff_apply, Pi.zero_apply, sub_zero, one_mul]
  refine ⟨fun h1 ↦ ?_, fun ⟨l, hl1⟩ ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl1, sub_self]), sub_zero]⟩
  obtain ⟨l, _, hl0⟩ := Finset.prod_eq_zero_iff.mp (by linarith : (∏ l : Fin L, (1 - p l i)) = 0)
  exact ⟨l, by linarith⟩

/-- **Necessity of full proposer coverage in any zero-offer SPNE**: for $1 \le L$, if `(0, σ)` is
an SPNE, then every proposer earns payoff $1$ and there exists an injection $e : \mathrm{Fin}\,K
\hookrightarrow \mathrm{Fin}\,L$ with $\sigma(0)_{e(i), i} = 1$. -/
theorem zero_spne_proposerPayoff_eq_one_and_exists_embedding {K L : ℕ} (hL : 1 ≤ L)
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ} (h : IsSubgamePerfectEquilibrium (0 : Fin K → ℝ) σ) :
    (∀ i : Fin K, proposerPayoff (0 : Fin K → ℝ) (σ 0) i = 1) ∧
      ∃ e : Fin K ↪ Fin L, ∀ i : Fin K, σ 0 (e i) i = 1 := by
  obtain ⟨hsub, _, hprop⟩ := isSubgamePerfectEquilibrium_iff.mp h
  have hσ0_sub : σ 0 ∈ responderSubStrategySet K L :=
    isResponderSubgameNashWithReject_zero_iff.mp (hsub 0 (zero_mem_offerSet K))
  have hall_pay1 (i : Fin K) : proposerPayoff (0 : Fin K → ℝ) (σ 0) i = 1 := by
    let P₀ := proposerPayoff (0 : Fin K → ℝ) (σ 0) i
    have hP₀_eq : P₀ = 1 - ∏ l : Fin L, (1 - σ 0 l i) := by
      dsimp only [P₀]; rw [proposerPayoff_apply, Pi.zero_apply, sub_zero, one_mul]
    have hb := prod_one_sub_bounds hσ0_sub i
    by_contra hne1
    have hlt1 : P₀ < 1 := lt_of_le_of_ne (by linarith [hP₀_eq, hb.1]) hne1
    let ε : ℝ := (1 - P₀) / 2
    have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [show ε = (1 - P₀) / 2 from rfl],
        by linarith [show ε = (1 - P₀) / 2 from rfl, hP₀_eq, hb.2]⟩
    let s' := Function.update (0 : Fin K → ℝ) i ε
    have hs'_mem : s' ∈ offerSet K :=
      update_mem_offerSet (zero_mem_offerSet K) i hε_Ioo.1.le hε_Ioo.2.le
    have hall_choose := eq_one_of_unique_pos_offer_subgameNash hs'_mem (i := i)
      (by simp only [s', Function.update_self]; exact hε_Ioo.1)
      (fun j hji ↦ by simp only [s', Function.update_of_ne hji, Pi.zero_apply]) (hsub s' hs'_mem)
    have hl₀ : Fin L := ⟨0, hL⟩
    have hdev : proposerPayoff s' (σ s') i ≤ P₀ := hprop i ε ⟨hε_Ioo.1.le, hε_Ioo.2.le⟩
    rw [proposerPayoff_apply, Finset.prod_eq_zero (Finset.mem_univ hl₀)
      (by rw [hall_choose hl₀, sub_self]), sub_zero, mul_one] at hdev
    simp only [s', Function.update_self] at hdev
    linarith [show ε = (1 - P₀) / 2 from rfl, hdev, hlt1]
  choose f hf using fun i ↦ proposerPayoff_zero_eq_one_iff.mp (hall_pay1 i)
  refine ⟨hall_pay1, ⟨⟨f, fun i j hij ↦ ?_⟩, hf⟩⟩
  by_contra hne
  have hzero_j : σ 0 (f i) j = 0 :=
    eq_zero_of_mem_subSimplex_of_eq_one (mem_responderSubStrategySet_iff.mp hσ0_sub (f i))
      (hf i) (Ne.symm hne)
  rw [hij, hf j] at hzero_j; norm_num at hzero_j

/-- **Nonexistence of zero-offer SPNEs when $L < K$ ($1 \le L$)**. -/
theorem not_isSubgamePerfectEquilibrium_zero_of_lt {K L : ℕ} (hL : 1 ≤ L) (hLK : L < K)
    (σ : (Fin K → ℝ) → Fin L → Fin K → ℝ) : ¬ IsSubgamePerfectEquilibrium (0 : Fin K → ℝ) σ := by
  intro h
  obtain ⟨_, ⟨e, _⟩⟩ := zero_spne_proposerPayoff_eq_one_and_exists_embedding hL h
  have hcard := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- **Characterization of zero-offer SPNE responder strategies at $s = 0$**. -/
theorem isSubgamePerfectEquilibrium_zero_iff_exists_embedding {K L : ℕ} (hL : 1 ≤ L)
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ}
    (hsub : ∀ s' ∈ offerSet K, IsResponderSubgameNashWithReject s' (σ s')) :
    IsSubgamePerfectEquilibrium (0 : Fin K → ℝ) σ ↔
      ∃ e : Fin K ↪ Fin L, ∀ i : Fin K, σ 0 (e i) i = 1 := by
  refine ⟨fun h ↦ (zero_spne_proposerPayoff_eq_one_and_exists_embedding hL h).2, fun ⟨e, he⟩ ↦ ?_⟩
  refine isSubgamePerfectEquilibrium_iff.mpr ⟨hsub, zero_mem_offerSet K, fun i x hx ↦ ?_⟩
  rw [proposerPayoff_zero_eq_one_iff.mpr ⟨e i, he i⟩]
  let s' := Function.update (0 : Fin K → ℝ) i x
  have hσs'_sub : σ s' ∈ responderSubStrategySet K L :=
    mem_responderSubStrategySet_iff.mpr (isResponderSubgameNashWithReject_iff.mp
      (hsub s' (update_mem_offerSet (zero_mem_offerSet K) i hx.1 hx.2))).1
  have hb := prod_one_sub_bounds hσs'_sub i
  rw [proposerPayoff_apply]
  change (1 - s' i) * (1 - ∏ l : Fin L, (1 - σ s' l i)) ≤ 1
  simp only [s', Function.update_self]; nlinarith [hx.1, hx.2, hb.1, hb.2]

/-- **1P–LR ($K = 1, L \ge 1$) continuous-offer SPNE characterization**: `(s, σ)` is an SPNE iff
$s_0 = 0$, $\sigma(0) \in \mathrm{responderSubStrategySet}\,1\,L$ with $\exists l,\, \sigma(0)_{l,0}
= 1$, and $\forall s' \in [0, 1]^1,\, s'_0 > 0 \Rightarrow \forall l,\, \sigma(s')_{l,0} = 1$. -/
theorem isSubgamePerfectEquilibrium_one_many_iff {L : ℕ} (hL : 1 ≤ L) {s : Fin 1 → ℝ}
    {σ : (Fin 1 → ℝ) → Fin L → Fin 1 → ℝ} :
    IsSubgamePerfectEquilibrium s σ ↔
      s 0 = 0 ∧ σ 0 ∈ responderSubStrategySet 1 L ∧ (∃ l : Fin L, σ 0 l 0 = 1) ∧
        ∀ s' ∈ offerSet 1, 0 < s' 0 → ∀ l : Fin L, σ s' l 0 = 1 := by
  have h0_eq (x : Fin 1 → ℝ) (hx : x 0 = 0) : x = 0 := by
    ext i; rw [Fin.eq_zero i, hx, Pi.zero_apply]
  constructor
  · intro h
    have ⟨hsub, hs_mem, hprop⟩ := isSubgamePerfectEquilibrium_iff.mp h
    have hpos_accept : ∀ s' ∈ offerSet 1, 0 < s' 0 → ∀ l : Fin L, σ s' l 0 = 1 := fun s' hs' hp l ↦
      eq_one_of_isResponderSubgameNashWithReject_one_proposer hs' hp (hsub s' hs') l
    have hs0 : s 0 = 0 := by
      by_contra hne
      have hs0_pos : 0 < s 0 := lt_of_le_of_ne (mem_offerSet_iff.mp hs_mem 0).1 (Ne.symm hne)
      have hs_sub : σ s ∈ responderSubStrategySet 1 L :=
        mem_responderSubStrategySet_iff.mpr
          (isResponderSubgameNashWithReject_iff.mp (hsub s hs_mem)).1
      have hs_pay_le : proposerPayoff s (σ s) 0 ≤ 1 - s 0 := by
        rw [proposerPayoff_apply]
        nlinarith [(mem_offerSet_iff.mp hs_mem 0).2, (prod_one_sub_bounds hs_sub 0).1]
      have hx_Ioo : s 0 / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [(mem_offerSet_iff.mp hs_mem 0).2]⟩
      have hall1 := hpos_accept _ (update_mem_offerSet hs_mem 0 hx_Ioo.1.le hx_Ioo.2.le)
        (by simp only [Function.update_self, hx_Ioo.1])
      have hl₀ : Fin L := ⟨0, hL⟩
      have hdev := hprop 0 (s 0 / 2) ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
      rw [proposerPayoff_apply, Function.update_self,
        Finset.prod_eq_zero (Finset.mem_univ hl₀) (by rw [hall1 hl₀, sub_self]), sub_zero,
        mul_one] at hdev
      linarith [hs0_pos, hs_pay_le, hdev]
    obtain ⟨_, ⟨e, he⟩⟩ := zero_spne_proposerPayoff_eq_one_and_exists_embedding hL (h0_eq s hs0 ▸ h)
    exact ⟨hs0, isResponderSubgameNashWithReject_zero_iff.mp (hsub 0 (zero_mem_offerSet 1)),
      ⟨e 0, he 0⟩, hpos_accept⟩
  · rintro ⟨hs0, hσ0_sub, ⟨l₀, hl₀⟩, hpos_accept⟩
    have hsub : ∀ s' ∈ offerSet 1, IsResponderSubgameNashWithReject s' (σ s') := by
      intro s' hs'; by_cases hs'0 : s' 0 = 0
      · rw [h0_eq s' hs'0, isResponderSubgameNashWithReject_zero_iff]; exact hσ0_sub
      · have hpos : 0 < s' 0 := lt_of_le_of_ne (mem_offerSet_iff.mp hs' 0).1 (Ne.symm hs'0)
        rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs' ⟨0, hpos⟩,
          isResponderSubgameNash_iff]
        refine ⟨fun l ↦ ?_, fun l q hq ↦ ?_⟩
        · simp only [mem_simplexSet_iff, Fin.sum_univ_one, hpos_accept s' hs' hpos l, and_true]
          intro j; rw [Fin.eq_zero j, hpos_accept s' hs' hpos l]; exact zero_le_one
        · have hq0 : q 0 = 1 := by simpa only [mem_simplexSet_iff, Fin.sum_univ_one] using hq.2
          rw [show q = σ s' l by ext j; rw [Fin.eq_zero j, hq0, hpos_accept s' hs' hpos l],
            Function.update_eq_self]
    rw [h0_eq s hs0]
    exact (isSubgamePerfectEquilibrium_zero_iff_exists_embedding hL hsub).mpr
      ⟨⟨fun _ ↦ l₀, fun i j _ ↦ Subsingleton.elim i j⟩, fun i ↦ by rw [Fin.eq_zero i]; exact hl₀⟩

/-- **1P–1R ($K = 1, L = 1$) unique continuous-offer SPNE**: `(s, σ)` is an SPNE iff $s_0 = 0$ and
$\sigma(s')_{0,0} = 1$ for every $s' \in [0, 1]^1$. -/
theorem isSubgamePerfectEquilibrium_one_one_iff {s : Fin 1 → ℝ}
    {σ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ} :
    IsSubgamePerfectEquilibrium s σ ↔ s 0 = 0 ∧ ∀ s' ∈ offerSet 1, σ s' 0 0 = 1 := by
  rw [isSubgamePerfectEquilibrium_one_many_iff le_rfl]
  refine ⟨fun ⟨hs0, _, ⟨l₀, hl₀⟩, hpos⟩ ↦ ⟨hs0, fun s' hs' ↦ ?_⟩, fun ⟨hs0, hall⟩ ↦ ?_⟩
  · rw [Fin.eq_zero l₀] at hl₀; by_cases hs'0 : s' 0 = 0
    · rw [show s' = 0 by ext i; rw [Fin.eq_zero i, hs'0, Pi.zero_apply]]; exact hl₀
    · exact hpos s' hs' (lt_of_le_of_ne (mem_offerSet_iff.mp hs' 0).1 (Ne.symm hs'0)) 0
  · refine ⟨hs0, mem_responderSubStrategySet_iff.mpr fun l ↦ ?_, ⟨0, hall 0 (zero_mem_offerSet 1)⟩,
      fun s' hs' _ l ↦ by rw [Fin.eq_zero l]; exact hall s' hs'⟩
    rw [Fin.eq_zero l]
    simp only [mem_subSimplex_iff, Fin.sum_univ_one, hall 0 (zero_mem_offerSet 1), le_refl,
      and_true]
    intro i; rw [Fin.eq_zero i, hall 0 (zero_mem_offerSet 1)]; exact zero_le_one

/-- **Discrete-grid $\varepsilon > 0$ SPNE for $K = 1, L \ge 1$**: on a grid $G \subseteq [0, 1]$
with smallest positive offer $\varepsilon \in (0, 1)$, rejecting $0$ and accepting positive offers
yields a subgame-perfect equilibrium at offer $\varepsilon$. -/
theorem isGridSPNE_one_many_eps {L : ℕ} (hL : 1 ≤ L) {G : Set ℝ} {ε : ℝ}
    (hG_sub : G ⊆ Set.Icc (0 : ℝ) 1) (hε_mem : ε ∈ G) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hG_min : ∀ x ∈ G, x = 0 ∨ ε ≤ x) :
    let σ : (Fin 1 → ℝ) → Fin L → Fin 1 → ℝ := fun s' _ _ ↦ if s' 0 = 0 then 0 else 1
    (∀ s' ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ G), IsResponderSubgameNashWithReject s' (σ s')) ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 1 ↦ G)
        (fun i s' ↦ proposerPayoff s' (σ s') i) (fun _ ↦ ε) := by
  intro σ
  refine ⟨fun s' hs' ↦ ?_, GameTheory.isNashEquilibriumOn_iff.mpr ⟨fun _ ↦ hε_mem, fun i x hx ↦ ?_⟩⟩
  · have hs'_Icc : s' ∈ offerSet 1 := fun i _ ↦ hG_sub (hs' i trivial)
    by_cases hs'0 : s' 0 = 0
    · rw [show s' = 0 by ext i; rw [Fin.eq_zero i, hs'0, Pi.zero_apply],
        isResponderSubgameNashWithReject_zero_iff, mem_responderSubStrategySet_iff]
      intro _; simp only [σ, Pi.zero_apply, ↓reduceIte]; exact zero_mem_subSimplex 1
    · have hpos : 0 < s' 0 := lt_of_le_of_ne (mem_offerSet_iff.mp hs'_Icc 0).1 (Ne.symm hs'0)
      rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs'_Icc ⟨0, hpos⟩,
        isResponderSubgameNash_iff]
      refine ⟨fun _ ↦ ?_, fun l q hq ↦ ?_⟩
      · simp only [σ, hs'0, ↓reduceIte, mem_simplexSet_iff, Fin.sum_univ_one, and_true]
        intro _; norm_num
      · have hq0 : q 0 = 1 := by simpa only [mem_simplexSet_iff, Fin.sum_univ_one] using hq.2
        rw [show q = σ s' l by ext i; rw [Fin.eq_zero i, hq0]; simp only [σ, hs'0, ↓reduceIte],
          Function.update_eq_self]
  · rw [Fin.eq_zero i]
    have hl₀ : Fin L := ⟨0, hL⟩
    have hrhs : proposerPayoff (fun _ ↦ ε) (σ (fun _ ↦ ε)) 0 = 1 - ε := by
      rw [proposerPayoff_apply, Finset.prod_eq_zero (Finset.mem_univ hl₀)
        (by simp only [σ, hε_pos.ne', ↓reduceIte, sub_self]), sub_zero, mul_one]
    rw [hrhs, proposerPayoff_apply, Function.update_self]
    rcases hG_min x hx with rfl | hge
    · simp only [σ, Function.update_self, ↓reduceIte, sub_zero, Finset.prod_const_one, sub_self,
        mul_zero]; linarith [hε_lt]
    · have hx_ne : x ≠ 0 := (lt_of_lt_of_le hε_pos hge).ne'
      rw [Finset.prod_eq_zero (Finset.mem_univ hl₀)
        (by simp only [σ, Function.update_self, hx_ne, ↓reduceIte, sub_self]), sub_zero, mul_one]
      linarith

/-- **1P–1R discrete-grid $\varepsilon > 0$ SPNE**: special case $L = 1$ of
`isGridSPNE_one_many_eps`. -/
theorem isGridSPNE_one_one_eps {G : Set ℝ} {ε : ℝ}
    (hG_sub : G ⊆ Set.Icc (0 : ℝ) 1) (hε_mem : ε ∈ G) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hG_min : ∀ x ∈ G, x = 0 ∨ ε ≤ x) :
    let σ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ := fun s' _ _ ↦ if s' 0 = 0 then 0 else 1
    (∀ s' ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ G), IsResponderSubgameNashWithReject s' (σ s')) ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 1 ↦ G)
        (fun i s' ↦ proposerPayoff s' (σ s') i) (fun _ ↦ ε) :=
  isGridSPNE_one_many_eps le_rfl hG_sub hε_mem hε_pos hε_lt hG_min

private lemma subgame_prob_eq_zero_of_lt_max {K : ℕ} {s : Fin K → ℝ} (hs : s ∈ offerSet K)
    {p : Fin 1 → Fin K → ℝ} (hp : IsResponderSubgameNashWithReject s p) {i j : Fin K}
    (hij : s j < s i) : p 0 j = 0 := by
  have hi_pos : 0 < s i := lt_of_le_of_lt (mem_offerSet_iff.mp hs j).1 hij
  have hsimp := (isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨i, hi_pos⟩).mp hp
  have hbr := (isBestResponseOn_responderPayoff_simplex_iff s p 0 (p 0)).mp
    ((GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hsimp) 0)
  by_contra hne0
  have hle := hbr.2 j (lt_of_le_of_ne (hbr.1.1 j) (Ne.symm hne0)) i
  simp only [responderWeight_one_right, mul_one] at hle; linarith

/-- **KP–1R ($K \ge 2, L = 1$) Bertrand-like SPNE necessity**: when $K \ge 2$ proposers compete
for a single responder ($L = 1$), in any SPNE `(s, σ)`, every proposer earns expected payoff $0$
and at least two distinct proposers $i \ne j$ offer $s_i = 1$ and $s_j = 1$. -/
theorem exists_pair_offer_one_of_spne_many_one {K : ℕ} (hK : 2 ≤ K) {s : Fin K → ℝ}
    {σ : (Fin K → ℝ) → Fin 1 → Fin K → ℝ} (h : IsSubgamePerfectEquilibrium s σ) :
    (∀ i : Fin K, proposerPayoff s (σ s) i = 0) ∧
      ∃ i j : Fin K, i ≠ j ∧ s i = 1 ∧ s j = 1 := by
  let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hsub, hs_mem, hprop⟩ := isSubgamePerfectEquilibrium_iff.mp h
  have hdev_pay (k : Fin K) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
      (hgt : ∀ j : Fin K, j ≠ k → s j < x) : 1 - x ≤ proposerPayoff s (σ s) k := by
    let s' := Function.update s k x
    have hs'_mem : s' ∈ offerSet K := update_mem_offerSet hs_mem k hx.1.le hx.2.le
    have hsimp := (isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs'_mem
      ⟨k, by simp only [s', Function.update_self]; exact hx.1⟩).mp (hsub s' hs'_mem)
    have hzero_other : ∀ j ∈ Finset.univ.erase k, σ s' 0 j = 0 := fun j hj ↦
      subgame_prob_eq_zero_of_lt_max hs'_mem (hsub s' hs'_mem) (i := k) (j := j) (by
        simp only [s', Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        exact hgt j (Finset.ne_of_mem_erase hj))
    have hsum := Finset.add_sum_erase Finset.univ (σ s' 0) (Finset.mem_univ k)
    rw [((isResponderSubgameNash_iff.mp hsimp).1 0).2, Finset.sum_eq_zero hzero_other, add_zero]
      at hsum
    have hle := hprop k x ⟨hx.1.le, hx.2.le⟩
    change proposerPayoff s' (σ s') k ≤ proposerPayoff s (σ s) k at hle
    rw [proposerPayoff_apply, Fin.prod_univ_one, hsum, sub_self, sub_zero, mul_one] at hle
    simpa only [s', Function.update_self] using hle
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hex_other : ∃ j₀ : Fin K, j₀ ≠ i_max := by
    by_cases h0 : (⟨0, by omega⟩ : Fin K) = i_max
    · exact ⟨⟨1, by omega⟩, fun h1 ↦ by
        have heq := h1.trans h0.symm; simp only [Fin.mk.injEq, one_ne_zero] at heq⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hs_imax_one : s i_max = 1 := by
    by_contra hne1
    have hlt1 : s i_max < 1 := lt_of_le_of_ne (mem_offerSet_iff.mp hs_mem i_max).2 hne1
    obtain ⟨j₀, hj₀_ne⟩ := hex_other
    have hσs_sub := (isResponderSubgameNashWithReject_iff.mp (hsub s hs_mem)).1 0
    have hpair_sum : σ s 0 i_max + σ s 0 j₀ ≤ 1 := by
      rw [← Finset.sum_pair hj₀_ne.symm]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ hσs_sub.1 k).trans hσs_sub.2
    have ⟨k₀, hk₀_lt⟩ : ∃ k₀ : Fin K, proposerPayoff s (σ s) k₀ < 1 - s i_max := by
      rcases lt_or_eq_of_le (hi_max j₀ (Finset.mem_univ j₀)) with hlt_j₀ | heq_j₀
      · refine ⟨j₀, ?_⟩
        rw [proposerPayoff_apply, Fin.prod_univ_one,
          subgame_prob_eq_zero_of_lt_max hs_mem (hsub s hs_mem) hlt_j₀, sub_zero, sub_self,
          mul_zero]; linarith
      · by_cases hhalf : σ s 0 i_max < 1
        · refine ⟨i_max, ?_⟩
          rw [proposerPayoff_apply, Fin.prod_univ_one, sub_sub_cancel]; nlinarith [hlt1, hhalf]
        · refine ⟨j₀, ?_⟩
          rw [proposerPayoff_apply, Fin.prod_univ_one, sub_sub_cancel, heq_j₀]
          nlinarith [hlt1, hpair_sum, hhalf]
    let P₀ := proposerPayoff s (σ s) k₀
    have hP₀_nonneg : 0 ≤ P₀ := by
      dsimp only [P₀]; rw [proposerPayoff_apply, Fin.prod_univ_one, sub_sub_cancel]
      exact mul_nonneg (by linarith [(mem_offerSet_iff.mp hs_mem k₀).2]) (hσs_sub.1 k₀)
    let x : ℝ := 1 - (1 - s i_max + P₀) / 2
    have hx_gt : s i_max < x := by linarith [show x = 1 - (1 - s i_max + P₀) / 2 from rfl, hk₀_lt]
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (mem_offerSet_iff.mp hs_mem i_max).1 hx_gt,
        by linarith [show x = 1 - (1 - s i_max + P₀) / 2 from rfl]⟩
    have hdev := hdev_pay k₀ x hx_Ioo fun j _ ↦ lt_of_le_of_lt (hi_max j (Finset.mem_univ j)) hx_gt
    linarith [show x = 1 - (1 - s i_max + P₀) / 2 from rfl, hdev, hk₀_lt]
  obtain ⟨j₀, hj₀_ne⟩ := hex_other
  obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase i_max) s
    ⟨j₀, Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩⟩
  have hs_jmax_one : s j_max = 1 := by
    by_contra hne1
    have hlt1 : s j_max < 1 := lt_of_le_of_ne (mem_offerSet_iff.mp hs_mem j_max).2 hne1
    have hx_Ioo : (s j_max + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(mem_offerSet_iff.mp hs_mem j_max).1], by linarith⟩
    have hdev := hdev_pay i_max ((s j_max + 1) / 2) hx_Ioo fun j hji ↦ by
      linarith [hj_max j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    rw [proposerPayoff_apply, hs_imax_one, sub_self, zero_mul] at hdev; linarith
  have hall_pay0 (i : Fin K) : proposerPayoff s (σ s) i = 0 := by
    by_cases hs1 : s i = 1
    · rw [proposerPayoff_apply, hs1, sub_self, zero_mul]
    · have hlt : s i < s i_max :=
        hs_imax_one ▸ lt_of_le_of_ne (mem_offerSet_iff.mp hs_mem i).2 hs1
      rw [proposerPayoff_apply, Fin.prod_univ_one,
        subgame_prob_eq_zero_of_lt_max hs_mem (hsub s hs_mem) hlt, sub_zero, sub_self, mul_zero]
  exact ⟨hall_pay0,
    ⟨i_max, j_max, (Finset.ne_of_mem_erase hj_mem).symm, hs_imax_one, hs_jmax_one⟩⟩

/-- **KP–1R ($K \ge 2, L = 1$) Bertrand-like SPNE sufficiency**: any offer profile $s \in [0, 1]^K$
with two distinct proposers $i \ne j$ offering $s_i = 1$ and $s_j = 1$ extends to an SPNE. -/
theorem exists_spne_many_one_of_pair_offer_one {K : ℕ} {s : Fin K → ℝ} (hs : s ∈ offerSet K)
    {i j : Fin K} (hij : i ≠ j) (hi : s i = 1) (hj : s j = 1) :
    ∃ σ : (Fin K → ℝ) → Fin 1 → Fin K → ℝ, IsSubgamePerfectEquilibrium s σ := by
  classical
  have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let σ : (Fin K → ℝ) → Fin 1 → Fin K → ℝ := fun s' _ ↦
    Pi.single (Classical.choose (Finset.exists_max_image Finset.univ s' hne_univ)) (1 : ℝ)
  refine ⟨σ, isSubgamePerfectEquilibrium_iff.mpr ⟨fun s' hs' ↦ ?_, hs, fun k x hx ↦ ?_⟩⟩
  · let m := Classical.choose (Finset.exists_max_image Finset.univ s' hne_univ)
    have hm_spec := Classical.choose_spec (Finset.exists_max_image Finset.univ s' hne_univ)
    refine isResponderSubgameNashWithReject_iff.mpr
      ⟨fun _ ↦ single_mem_subSimplex m, fun l q hq ↦ ?_⟩
    rw [Fin.eq_zero l]
    simp only [responderPayoff_apply, responderWeight_one_right, mul_one, Function.update_self]
    rw [show (∑ r : Fin K, s' r * σ s' 0 r) = s' m by
      change (∑ r : Fin K, s' r * (Pi.single m (1 : ℝ) : Fin K → ℝ) r) = s' m
      rw [Finset.sum_eq_single m]
      · simp only [Pi.single_eq_same, mul_one]
      · intro r _ hrm; simp only [Pi.single_eq_of_ne hrm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ m)).elim, ← mul_one (s' m)]
    refine (Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (hm_spec.2 r (Finset.mem_univ r)) (hq.1 r)).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hq.2 (mem_offerSet_iff.mp hs' m).1
  · have hrhs_nonneg : 0 ≤ proposerPayoff s (σ s) k := by
      rw [proposerPayoff_apply, Fin.prod_univ_one, sub_sub_cancel]
      exact mul_nonneg (by linarith [(mem_offerSet_iff.mp hs k).2]) ((single_mem_subSimplex _).1 k)
    obtain ⟨r, _, hsr1⟩ : ∃ r : Fin K, r ≠ k ∧ Function.update s k x r = 1 := by
      by_cases hik : i = k
      · exact ⟨j, fun hjk ↦ hij (hik.trans hjk.symm),
          by rw [Function.update_of_ne (fun hjk ↦ hij (hik.trans hjk.symm)), hj]⟩
      · exact ⟨i, hik, by rw [Function.update_of_ne hik, hi]⟩
    let s' := Function.update s k x
    let m := Classical.choose (Finset.exists_max_image Finset.univ s' hne_univ)
    have hm_spec := Classical.choose_spec (Finset.exists_max_image Finset.univ s' hne_univ)
    have hsm1 : s' m = 1 := le_antisymm
      (mem_offerSet_iff.mp (update_mem_offerSet hs k hx.1 hx.2) m).2
      (hsr1 ▸ hm_spec.2 r (Finset.mem_univ r))
    have hlhs0 : proposerPayoff s' (σ s') k = 0 := by
      rw [proposerPayoff_apply, Fin.prod_univ_one, sub_sub_cancel]
      change (1 - s' k) * (Pi.single m (1 : ℝ) : Fin K → ℝ) k = 0
      by_cases hkm : k = m
      · rw [hkm, hsm1, sub_self, zero_mul]
      · rw [Pi.single_eq_of_ne hkm, mul_zero]
    linarith [hlhs0, hrhs_nonneg]

/-- **Existence of a responder subgame Nash equilibrium**: for $1 \le K$ and any offer profile $s$,
the stage-2 responder subgame admits a Nash equilibrium on `simplexSet K`. -/
theorem exists_isResponderSubgameNash {K L : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    ∃ p : Fin L → Fin K → ℝ, IsResponderSubgameNash s p := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let u : Fin L → (Fin L → Fin K) → ℝ := fun l b ↦ pureResponderPayoff s (fun l' ↦ some (b l')) l
  obtain ⟨τ, hτ⟩ := GameTheory.exists_isMixedNashEquilibrium u
  refine ⟨fun l ↦ ⇑(τ l).weights, ?_⟩
  have hnash := GameTheory.isNashEquilibriumOn_range_weights_multilinearPayoff_iff.mpr hτ
  rw [← simplexSet_eq_range_stdSimplex_weights K, GameTheory.isNashEquilibriumOn_iff] at hnash
  have hmult_eq (q : Fin L → Fin K → ℝ) (hq : ∀ l, q l ∈ simplexSet K) (l : Fin L) :
      GameTheory.multilinearPayoff u l q = responderPayoff s q l := by
    rw [← multilinearPayoff_pureResponderPayoff_eq s q l, GameTheory.multilinearPayoff_apply,
      GameTheory.multilinearPayoff_apply]
    let emb : (Fin L → Fin K) ↪ (Fin L → Option (Fin K)) :=
      ⟨fun b l' ↦ some (b l'), fun _ _ hb ↦ funext fun l' ↦ Option.some.inj (congrFun hb l')⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun a _ ha ↦ by
        have hex_none : ∃ l', a l' = none := by
          by_contra hall_some; push Not at hall_some
          choose b hb using fun l' ↦ Option.ne_none_iff_exists'.mp (hall_some l')
          exact ha (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, funext fun l' ↦ (hb l').symm⟩)
        obtain ⟨l', hl'⟩ := hex_none
        rw [Finset.prod_eq_zero (Finset.mem_univ l')
          (by rw [hl', optionWeight_none, (hq l').2, sub_self]), zero_mul]),
      Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  refine isResponderSubgameNash_iff.mpr ⟨hnash.1, fun l z hz ↦ ?_⟩
  have hupd_mem (l' : Fin L) : Function.update (fun k ↦ ⇑(τ k).weights) l z l' ∈ simplexSet K := by
    by_cases hl' : l' = l
    · subst hl'; simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne hl'] using hnash.1 l'
  have hle := hnash.2 l z hz
  rwa [hmult_eq _ hupd_mem l, hmult_eq _ hnash.1 l] at hle

/-- Every offer profile $s \in [0, 1]^K$ ($1 \le K$) admits a responder subgame Nash equilibrium
allowing rejection. -/
theorem exists_isResponderSubgameNashWithReject {K L : ℕ} (hK : 1 ≤ K) {s : Fin K → ℝ}
    (hs : s ∈ offerSet K) : ∃ p : Fin L → Fin K → ℝ, IsResponderSubgameNashWithReject s p := by
  by_cases hpos : ∃ i, 0 < s i
  · obtain ⟨p, hp⟩ := exists_isResponderSubgameNash hK s
    exact ⟨p, (isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs hpos).mpr hp⟩
  · refine ⟨0, isResponderSubgameNashWithReject_iff.mpr ⟨fun _ ↦ zero_mem_subSimplex K, ?_⟩⟩
    push Not at hpos
    have hs0 : s = 0 := funext fun i ↦ le_antisymm (hpos i) (mem_offerSet_iff.mp hs i).1
    subst hs0; intro _ _ _; simp only [responderPayoff_zero, le_refl]

/-- **Constructive extension of any responder coverage embedding at $s = 0$ to a full SPNE**:
for $1 \le K \le L$, any injection $e : \mathrm{Fin}\,K \hookrightarrow \mathrm{Fin}\,L$ and
strategies $p_0 \in \mathrm{responderSubStrategySet}\,K\,L$ for $l \notin \mathrm{range}(e)$
extend to a zero-offer SPNE `(0, σ)`. -/
theorem exists_zero_spne_extending_embedding {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (e : Fin K ↪ Fin L) (p₀ : Fin L → Fin K → ℝ) (hp₀ : p₀ ∈ responderSubStrategySet K L) :
    ∃ σ : (Fin K → ℝ) → Fin L → Fin K → ℝ,
      IsSubgamePerfectEquilibrium (0 : Fin K → ℝ) σ ∧
      (∀ i : Fin K, σ 0 (e i) = Pi.single i 1) ∧
      (∀ l : Fin L, l ∉ Set.range e → σ 0 l = p₀ l) := by
  classical
  let p_zero : Fin L → Fin K → ℝ := fun l ↦
    if h : ∃ i : Fin K, e i = l then Pi.single (Classical.choose h) (1 : ℝ) else p₀ l
  have hp_zero_mem : p_zero ∈ responderSubStrategySet K L := by
    rw [mem_responderSubStrategySet_iff]; intro l; dsimp only [p_zero]
    split_ifs
    · exact single_mem_subSimplex _
    · exact mem_responderSubStrategySet_iff.mp hp₀ l
  have hp_zero_emb (i : Fin K) : p_zero (e i) = Pi.single i (1 : ℝ) := by
    have hex : ∃ j : Fin K, e j = e i := ⟨i, rfl⟩
    simp only [p_zero, hex, ↓reduceDIte, e.injective (Classical.choose_spec hex)]
  have hp_zero_compl (l : Fin L) (hl : l ∉ Set.range e) : p_zero l = p₀ l := by
    have hnot : ¬ ∃ i : Fin K, e i = l := hl; simp only [p_zero, hnot, ↓reduceDIte]
  let σ : (Fin K → ℝ) → Fin L → Fin K → ℝ := fun s' ↦
    if s' = 0 then p_zero
    else if hs' : s' ∈ offerSet K then
      Classical.choose (exists_isResponderSubgameNashWithReject hK hs')
    else 0
  have hsub : ∀ s' ∈ offerSet K, IsResponderSubgameNashWithReject s' (σ s') := by
    intro s' hs'; dsimp only [σ]; split_ifs with hs'0
    · subst hs'0; exact isResponderSubgameNashWithReject_zero_iff.mpr hp_zero_mem
    · exact Classical.choose_spec (exists_isResponderSubgameNashWithReject hK hs')
  refine ⟨σ, (isSubgamePerfectEquilibrium_zero_iff_exists_embedding hL hsub).mpr
    ⟨e, fun i ↦ by simp only [σ, ↓reduceIte, hp_zero_emb i, Pi.single_eq_same]⟩,
    fun i ↦ by simp only [σ, ↓reduceIte, hp_zero_emb i],
    fun l hl ↦ by simp only [σ, ↓reduceIte, hp_zero_compl l hl]⟩

/-- **Existence of degenerate zero-offer SPNEs iff $K \le L$**: for $1 \le K$ and $1 \le L$, there
exists a contingent responder strategy $\sigma$ forming a zero-offer SPNE `(0, σ)` iff $K \le L$. -/
theorem exists_zero_spne_iff_le {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (∃ σ : (Fin K → ℝ) → Fin L → Fin K → ℝ, IsSubgamePerfectEquilibrium (0 : Fin K → ℝ) σ) ↔
      K ≤ L := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hKL ↦ ?_⟩
  · by_contra hnot
    exact not_isSubgamePerfectEquilibrium_zero_of_lt hL (Nat.lt_of_not_le hnot) σ hσ
  · obtain ⟨σ, hσ, _, _⟩ := exists_zero_spne_extending_embedding hK hL (Fin.castLEEmb hKL) 0
      (mem_responderSubStrategySet_iff.mpr fun _ ↦ zero_mem_subSimplex K)
    exact ⟨σ, hσ⟩

end SubgamePerfectAndBenchmarks

end Papers.arxiv_2408_02410
