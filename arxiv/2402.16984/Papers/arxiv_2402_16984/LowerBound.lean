module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Griffin Johnston, Vojtěch Rödl,
   Marcelo Sales, "Note on set representation of bounded degree hypergaphs", arXiv:2402.16984,
   https://arxiv.org/abs/2402.16984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16984.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Lower Bounds on Set Representation Numbers and Source Discrepancies

This module formalizes the counting lower bound for the minimum set representation number
`\tilde{θ}(G)` of bounded-degree `r`-uniform hypergraphs (`r ≥ 3`), together with Lean
counterexamples documenting two discrepancies in the source text:

1. **Hypergraph and matching families**: `boundedDegHypergraphs r n Δ`, `matchingsOn r S q`,
   and `almostPerfectMatchings r n`.
2. **Exact matching count & lower bound**: `factorial_mul_card_matchingsOn`,
   `card_almostPerfectMatchings_sq_ge`, and `claim_number_of_matchings`.
3. **Repaired lower bound (`Δ ≤ n`)**: `lower_bound_main_thm`, establishing that for `r ≥ 3` and
   sufficiently large `n` with `Δ ≤ n`, there exists an `r`-uniform hypergraph `G` on `Fin n` with
   `G.maxDegree ≤ Δ` and `\tilde{θ}(G) ≥ (Δ / 4) * log n`.
4. **Source discrepancy counterexamples**:
   - `mainThm2_unguarded_counterexample`: without `Δ ≤ n`, the inequality `\tilde{θ}(G) ≥ (Δ / 4) *
     log n` fails for every `r ≥ 3` and `n₀` by choosing `n = max n₀ 3` and `Δ = 4 * C(n, r) + 1`.
   - `eqn_numberofgraphs_counterexample`: the direct injection inequality
     `#(boundedDegHypergraphs 3 n n) ≥ (#(almostPerfectMatchings 3 n)).choose n` fails for all
     sufficiently large `n`.

## Main declarations

- `Papers.arxiv_2402_16984.boundedDegHypergraphs`, `almostPerfectMatchings`, `matchingsOn`.
- `Papers.arxiv_2402_16984.factorial_mul_card_matchingsOn`,
  `Papers.arxiv_2402_16984.factorial_mul_card_almostPerfectMatchings`,
  `Papers.arxiv_2402_16984.card_almostPerfectMatchings_sq_ge`,
  `Papers.arxiv_2402_16984.claim_number_of_matchings`.
- `Papers.arxiv_2402_16984.lower_bound_main_thm`.
- `Papers.arxiv_2402_16984.mainThm2_unguarded_counterexample`,
  `Papers.arxiv_2402_16984.eqn_numberofgraphs_counterexample`.

## Source correspondence

- `NoteonSetRepresentationofBoundedDegreeHypergraphs.tex`:
  - Section 1 (`\label{MainThm2}`, repaired with `Δ ≤ n`) and Section 3 (`Proof of Lower Bound`).

## Formalization Notes

- Section 1, Theorem 1.2 omits the hypothesis `Δ ≤ n` (`mainThm2_unguarded_counterexample`).
- Section 3, inequality `(14)` claims
  `|\mathcal{H}^{(r)}(n, Δ)| ≥ \binom{|\mathcal{M}^{(r)}(n)|}{Δ}`
  (`eqn_numberofgraphs_counterexample`); repaired in `lower_bound_main_thm` via the fiber bound
  over unions of `Δ` almost perfect matchings.
-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2402_16984

section Families

/-- The finite set of all `r`-uniform hypergraphs on `Fin n` whose vertex degrees are all at
most `Δ`. -/
def boundedDegHypergraphs (r n Δ : ℕ) : Finset (TauCeti.UniformHypergraph r (Fin n)) :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
      fun E ↦ ∀ v : Fin n, #(E.filter (v ∈ ·)) ≤ Δ).attach.map
    ⟨fun E ↦ ⟨E.1, fun _ he ↦
        (Finset.mem_powersetCard.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp E.2).1 he)).2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg TauCeti.UniformHypergraph.edges h)⟩

/-- Membership in `boundedDegHypergraphs r n Δ` is equivalent to every vertex having degree at
most `Δ`. -/
@[simp]
theorem mem_boundedDegHypergraphs_iff {r n Δ : ℕ} {G : TauCeti.UniformHypergraph r (Fin n)} :
    G ∈ boundedDegHypergraphs r n Δ ↔ ∀ v : Fin n, G.degree v ≤ Δ := by
  rw [boundedDegHypergraphs, Finset.mem_map]
  constructor
  · rintro ⟨⟨E, hE⟩, -, hEq⟩ v
    have hdeg : ∀ w : Fin n, #(E.filter (w ∈ ·)) ≤ Δ := (Finset.mem_filter.mp hE).2
    have hE_eq : G.edges = E := by rw [← hEq]; rfl
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def, hE_eq]
    exact hdeg v
  · intro hdeg
    have hE : G.edges ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
        fun E ↦ ∀ v : Fin n, #(E.filter (v ∈ ·)) ≤ Δ := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr G.edges_subset_powersetCard, fun v ↦ ?_⟩
      simpa [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
        using hdeg v
    exact ⟨⟨G.edges, hE⟩, Finset.mem_attach _ _, TauCeti.UniformHypergraph.ext rfl⟩

/-- When `Fin n` is nonempty, membership in `boundedDegHypergraphs r n Δ` is equivalent to
`G.maxDegree ≤ Δ`. -/
theorem mem_boundedDegHypergraphs_iff_maxDegree {r n Δ : ℕ} [Nonempty (Fin n)]
    {G : TauCeti.UniformHypergraph r (Fin n)} :
    G ∈ boundedDegHypergraphs r n Δ ↔ G.maxDegree ≤ Δ := by
  rw [mem_boundedDegHypergraphs_iff]
  exact ⟨TauCeti.UniformHypergraph.maxDegree_le_of_forall_degree_le,
    fun h v ↦ (G.degree_le_maxDegree v).trans h⟩

/-- The finite set of all `q`-edge `r`-uniform matchings supported on `S : Finset (Fin n)`. -/
def matchingsOn (r : ℕ) {n : ℕ} (S : Finset (Fin n)) (q : ℕ) :
    Finset (Finset (Finset (Fin n))) :=
  (S.powersetCard r).powerset.filter fun M ↦
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e ∩ f = ∅) ∧ M.card = q

/-- Membership characterization for `matchingsOn r S q`. -/
theorem mem_matchingsOn_iff {r n q : ℕ} {S : Finset (Fin n)} {M : Finset (Finset (Fin n))} :
    M ∈ matchingsOn r S q ↔
      (∀ e ∈ M, e ⊆ S ∧ e.card = r) ∧
        (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ M.card = q := by
  rw [matchingsOn, Finset.mem_filter, Finset.mem_powerset]
  simp only [Finset.subset_iff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub, hdisj, hcard⟩
    refine ⟨hsub, fun e he f hf hne ↦ Finset.disjoint_iff_inter_eq_empty.mpr (hdisj e he f hf hne),
      hcard⟩
  · rintro ⟨hsub, hdisj, hcard⟩
    refine ⟨hsub, fun e he f hf hne ↦ Finset.disjoint_iff_inter_eq_empty.mp (hdisj he hf hne),
      hcard⟩

/-- The finite set of all almost perfect `r`-uniform matchings on `Fin n` (having `n / r` pairwise
disjoint `r`-element edges). -/
def almostPerfectMatchings (r n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  matchingsOn r Finset.univ (n / r)

/-- Membership characterization for `almostPerfectMatchings r n`. -/
@[simp]
theorem mem_almostPerfectMatchings_iff {r n : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ almostPerfectMatchings r n ↔
      (∀ e ∈ M, e.card = r) ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ M.card = n / r := by
  rw [almostPerfectMatchings, mem_matchingsOn_iff]
  simp

end Families

section MatchingCounting

private lemma factorial_le_pow (k : ℕ) : k ! ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc
      (k + 1) * k ! ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left (k + 1) ih
      _ ≤ (k + 1) * (k + 1) ^ k :=
        Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by ring

private lemma card_matchingsOn_zero {r n : ℕ} (S : Finset (Fin n)) :
    #(matchingsOn r S 0) = 1 := by
  have heq : matchingsOn r S 0 = {∅} := by
    ext M
    rw [mem_matchingsOn_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨-, -, hcard⟩
      exact Finset.card_eq_zero.mp hcard
    · rintro rfl
      simp
  rw [heq, Finset.card_singleton]

private lemma card_matchingsOn_succ_identity {r n q : ℕ} (hr : 1 ≤ r) (S : Finset (Fin n)) :
    (q + 1) * #(matchingsOn r S (q + 1)) =
      ∑ e ∈ S.powersetCard r, #(matchingsOn r (S \ e) q) := by
  have h1 : (q + 1) * #(matchingsOn r S (q + 1)) =
      #((matchingsOn r S (q + 1)).sigma fun M ↦ M) := by
    rw [Finset.card_sigma]
    have hterm : ∀ M ∈ matchingsOn r S (q + 1), #M = q + 1 := fun M hM ↦
      (mem_matchingsOn_iff.mp hM).2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ S.powersetCard r, #(matchingsOn r (S \ e) q) =
      #((S.powersetCard r).sigma fun e ↦ matchingsOn r (S \ e) q) :=
    (Finset.card_sigma _ _).symm
  rw [h1, h2]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_
  · rintro ⟨M, e⟩ hp
    dsimp only at hp ⊢
    rcases Finset.mem_sigma.mp hp with ⟨hM, he⟩
    rcases mem_matchingsOn_iff.mp hM with ⟨hsub, hdisj, hcard⟩
    have he_sub : e ⊆ S ∧ e.card = r := hsub e he
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr he_sub, mem_matchingsOn_iff.mpr ?_⟩
    refine ⟨fun f hf ↦ ?_, hdisj.subset (Finset.erase_subset e M), ?_⟩
    · have hfM : f ∈ M := Finset.mem_of_mem_erase hf
      have hfne : f ≠ e := Finset.ne_of_mem_erase hf
      exact ⟨Finset.subset_sdiff.mpr ⟨(hsub f hfM).1, hdisj hfM he hfne⟩, (hsub f hfM).2⟩
    · rw [Finset.card_erase_of_mem he, hcard, Nat.add_sub_cancel]
  · rintro ⟨M₁, e₁⟩ hp₁ ⟨M₂, e₂⟩ hp₂ hEq
    dsimp only at hEq
    rcases Finset.mem_sigma.mp hp₁ with ⟨-, he₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨-, he₂⟩
    dsimp only at he₁ he₂
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hEq
    subst he_eq
    have her_eq : M₁.erase e₁ = M₂.erase e₁ := eq_of_heq (Sigma.ext_iff.mp hEq).2
    have hM_eq : M₁ = M₂ := by
      rw [← Finset.insert_erase he₁, ← Finset.insert_erase he₂, her_eq]
    subst hM_eq
    rfl
  · rintro ⟨e, M'⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨he, hM'⟩
    rcases Finset.mem_powersetCard.mp he with ⟨heS, hecard⟩
    rcases mem_matchingsOn_iff.mp hM' with ⟨hsub', hdisj', hcard'⟩
    have he_notMem : e ∉ M' := by
      intro heM'
      have hsub_sdiff : e ⊆ S \ e := (hsub' e heM').1
      have hdisj_self : Disjoint e e := (Finset.subset_sdiff.mp hsub_sdiff).2
      have hemp : e = ∅ := Disjoint.eq_bot_of_le hdisj_self le_rfl
      rw [hemp, Finset.card_empty] at hecard
      omega
    have hM_mem : insert e M' ∈ matchingsOn r S (q + 1) := by
      refine mem_matchingsOn_iff.mpr ⟨fun f hf ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hf with rfl | hf'
        · exact ⟨heS, hecard⟩
        · exact ⟨(hsub' f hf').1.trans Finset.sdiff_subset, (hsub' f hf').2⟩
      · rw [Finset.coe_insert]
        refine (Set.pairwiseDisjoint_insert_of_notMem he_notMem).mpr ⟨hdisj', fun f hf' ↦ ?_⟩
        exact (Finset.subset_sdiff.mp (hsub' f hf').1).2.symm
      · rw [Finset.card_insert_of_notMem he_notMem, hcard']
    refine ⟨⟨insert e M', e⟩, Finset.mem_sigma.mpr ⟨hM_mem, Finset.mem_insert_self e M'⟩, ?_⟩
    simp [Finset.erase_insert he_notMem]

/-- Exact factorial identity counting `q`-edge `r`-uniform matchings on any vertex subset `S`
of size `r * q + s`. -/
theorem factorial_mul_card_matchingsOn {r n s : ℕ} (hr : 1 ≤ r) :
    ∀ (q : ℕ) (S : Finset (Fin n)), S.card = r * q + s →
      q ! * #(matchingsOn r S q) * (r !) ^ q * s ! = (r * q + s)! := by
  intro q
  induction q with
  | zero =>
    intro S hS
    rw [card_matchingsOn_zero S]
    simp
  | succ q ih =>
    intro S hS
    have hsum :
        ∑ e ∈ S.powersetCard r, q ! * #(matchingsOn r (S \ e) q) * (r !) ^ q * s ! =
          ∑ _e ∈ S.powersetCard r, (r * q + s)! := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases Finset.mem_powersetCard.mp he with ⟨heS, hecard⟩
      have hSe : (S \ e).card = r * q + s := by
        rw [Finset.card_sdiff_of_subset heS, hecard, hS, mul_add, mul_one]
        omega
      exact ih (S \ e) hSe
    have hsum_lhs :
        ∑ e ∈ S.powersetCard r, q ! * #(matchingsOn r (S \ e) q) * (r !) ^ q * s ! =
          q ! * (∑ e ∈ S.powersetCard r, #(matchingsOn r (S \ e) q)) * (r !) ^ q * s ! := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_rhs :
        (∑ _e ∈ S.powersetCard r, (r * q + s)!) = (r + (r * q + s)).choose r * (r * q + s)! := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hS,
        show r * (q + 1) + s = r + (r * q + s) by ring]
    calc
      (q + 1)! * #(matchingsOn r S (q + 1)) * (r !) ^ (q + 1) * s !
          = r ! * (q ! * ((q + 1) * #(matchingsOn r S (q + 1))) * (r !) ^ q * s !) := by
            rw [Nat.factorial_succ, pow_succ]
            ring
      _ = r ! * (q ! * (∑ e ∈ S.powersetCard r, #(matchingsOn r (S \ e) q)) *
            (r !) ^ q * s !) := by
            rw [card_matchingsOn_succ_identity hr S]
      _ = r ! * ((r + (r * q + s)).choose r * (r * q + s)!) := by
            rw [← hsum_lhs, hsum, hsum_rhs]
      _ = (r + (r * q + s)).choose (r * q + s) * r ! * (r * q + s)! := by
            rw [Nat.choose_symm_add]
            ring
      _ = (r + (r * q + s))! := Nat.add_choose_mul_factorial_mul_factorial r (r * q + s)
      _ = (r * (q + 1) + s)! := by rw [show r + (r * q + s) = r * (q + 1) + s by ring]

/-- Exact factorial identity counting almost perfect `r`-uniform matchings on `Fin n` for
`1 ≤ r`. -/
theorem factorial_mul_card_almostPerfectMatchings {r n : ℕ} (hr : 1 ≤ r) :
    (n / r)! * #(almostPerfectMatchings r n) * (r !) ^ (n / r) * (n % r)! = n ! := by
  have huniv : (Finset.univ : Finset (Fin n)).card = r * (n / r) + n % r := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.div_add_mod]
  have hid := factorial_mul_card_matchingsOn hr (n / r) Finset.univ huniv
  simpa [almostPerfectMatchings, Nat.div_add_mod] using hid

private lemma pow_div_exp_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    simp [mul_one, ← Real.exp_nat_mul]
  rw [hexp] at h
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ n := pow_pos (Real.exp_pos 1) n
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_pow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at h
  linarith [h]

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma four_mul_sq_le_two_pow : ∀ {n : ℕ}, 9 ≤ n → 4 * n ^ 2 ≤ 2 ^ n
  | 0, hn => by omega
  | n + 1, hn => by
    by_cases h9 : 9 ≤ n
    · have ih := four_mul_sq_le_two_pow h9
      rw [pow_succ' 2 n]
      have hstep : 4 * (n + 1) ^ 2 ≤ 2 * (4 * n ^ 2) := by nlinarith
      exact hstep.trans (Nat.mul_le_mul_left 2 ih)
    · obtain rfl : n = 8 := by omega
      norm_num

/-- Square lower bound on the number of almost perfect `r`-uniform matchings on `Fin n` for `r ≥ 3`
and sufficiently large `n`. -/
theorem card_almostPerfectMatchings_sq_ge (r : ℕ) (hr : 3 ≤ r) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((n : ℝ) / (Real.exp 1 * r)) ^ n ≤ (#(almostPerfectMatchings r n) : ℝ) ^ 2 := by
  refine ⟨max (54 * r ^ 3) ((r !) ^ 6), fun n hn ↦ ?_⟩
  have hn54 : 54 * r ^ 3 ≤ n := (le_max_left _ _).trans hn
  have hnf6 : (r !) ^ 6 ≤ n := (le_max_right _ _).trans hn
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hn1_nat : 1 ≤ n := le_trans (by
    calc 1 ≤ 54 * 3 ^ 3 := by norm_num
      _ ≤ 54 * r ^ 3 := Nat.mul_le_mul_left 54 (Nat.pow_le_pow_left hr 3)) hn54
  set q := n / r
  set s := n % r
  set M := #(almostPerfectMatchings r n)
  set D : ℝ := (q ! : ℝ) * (r ! : ℝ) ^ q * (s ! : ℝ)
  have hD_pos : 0 < D := by positivity
  have hidR : (M : ℝ) * D = (n ! : ℝ) := by
    have hid := factorial_mul_card_almostPerfectMatchings (n := n) hr1
    have hid' : ((q ! * M * (r !) ^ q * s ! : ℕ) : ℝ) = (n ! : ℝ) := by exact_mod_cast hid
    push_cast at hid'
    dsimp [D]
    linarith
  have h_num : (Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2 ≤ (n : ℝ) ^ (n - 2 * q) := by
    have h3q : 3 * q ≤ n := by
      calc 3 * q ≤ r * q := Nat.mul_le_mul_right q hr
        _ ≤ r * q + s := Nat.le_add_right _ _
        _ = n := Nat.div_add_mod n r
    have h3exp : (Real.exp 1 * r) ^ 3 ≤ (n : ℝ) / 2 := by
      have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hbase : Real.exp 1 * r ≤ 3 * r := mul_le_mul_of_nonneg_right hexp3.le hr_pos.le
      have h27 : ((27 * r ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h27_nat : 2 * (27 * r ^ 3) ≤ n := by linarith
        have h27_R : ((2 * (27 * r ^ 3) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h27_nat
        rw [Nat.cast_mul, Nat.cast_ofNat] at h27_R
        linarith
      calc
        (Real.exp 1 * r) ^ 3 ≤ (3 * (r : ℝ)) ^ 3 := by gcongr
        _ = ((27 * r ^ 3 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (n : ℝ) / 2 := h27
    have hr6 : (r ! : ℝ) ^ 6 ≤ (2 : ℝ) ^ n := by
      have hlt : (r !) ^ 6 < 2 ^ ((r !) ^ 6) := lt_two_pow_self ((r !) ^ 6)
      have hle1 : ((r ! : ℝ) ^ 6) ≤ (2 : ℝ) ^ ((r !) ^ 6) := by exact_mod_cast hlt.le
      exact hle1.trans (pow_le_pow_right₀ (by norm_num) hnf6)
    have hcube : ((Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ (n - 2 * q)) ^ 3 := by
      calc
        ((Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2) ^ 3
            = ((Real.exp 1 * r) ^ 3) ^ n * (r ! : ℝ) ^ 6 := by ring
        _ ≤ ((n : ℝ) / 2) ^ n * (2 : ℝ) ^ n := by gcongr
        _ = (n : ℝ) ^ n := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (by norm_num))]
        _ ≤ (n : ℝ) ^ (3 * (n - 2 * q)) :=
          pow_le_pow_right₀ (by exact_mod_cast hn1_nat) (by omega)
        _ = ((n : ℝ) ^ (n - 2 * q)) ^ 3 := by rw [← pow_mul, mul_comm 3]
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hcube
  have hD_bound : D ^ 2 ≤ ((n : ℝ) * r / Real.exp 1) ^ n := by
    have hq_fac : (q ! : ℝ) ≤ (n : ℝ) ^ q := by
      have h1 : q ! ≤ q ^ q := factorial_le_pow q
      have h2 : q ^ q ≤ n ^ q := Nat.pow_le_pow_left (Nat.div_le_self n r) q
      exact_mod_cast h1.trans h2
    have hr_fac : (r ! : ℝ) ^ q ≤ (r : ℝ) ^ n := by
      have h1 : r ! ≤ r ^ r := factorial_le_pow r
      have hrq : r * q ≤ n := (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
      have h2 : (r !) ^ q ≤ r ^ (r * q) := by
        calc (r !) ^ q ≤ (r ^ r) ^ q := Nat.pow_le_pow_left h1 q
          _ = r ^ (r * q) := (pow_mul r r q).symm
      exact_mod_cast h2.trans (Nat.pow_le_pow_right hr1 hrq)
    have hs_fac : (s ! : ℝ) ≤ (r ! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.mod_lt n hr1).le
    have hD_le : D ≤ (n : ℝ) ^ q * (r : ℝ) ^ n * (r ! : ℝ) := by
      dsimp [D]
      gcongr
    have hD_sq : D ^ 2 ≤ (n : ℝ) ^ (2 * q) * (r : ℝ) ^ (2 * n) * (r ! : ℝ) ^ 2 := by
      calc D ^ 2 ≤ ((n : ℝ) ^ q * (r : ℝ) ^ n * (r ! : ℝ)) ^ 2 := by gcongr
        _ = (n : ℝ) ^ (2 * q) * (r : ℝ) ^ (2 * n) * (r ! : ℝ) ^ 2 := by ring_nf
    have h2q_le : 2 * q ≤ n := by
      calc 2 * q ≤ r * q := Nat.mul_le_mul_right q (by omega)
        _ ≤ n := (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
    have hstep : (n : ℝ) ^ (2 * q) * (Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by
      calc
        (n : ℝ) ^ (2 * q) * (Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2
            = (n : ℝ) ^ (2 * q) * ((Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2) := by ring
        _ ≤ (n : ℝ) ^ (2 * q) * (n : ℝ) ^ (n - 2 * q) := by gcongr
        _ = (n : ℝ) ^ (2 * q + (n - 2 * q)) := (pow_add _ _ _).symm
        _ = (n : ℝ) ^ n := by rw [Nat.add_sub_of_le h2q_le]
    have hmul : (n : ℝ) ^ (2 * q) * (r : ℝ) ^ (2 * n) * (r ! : ℝ) ^ 2 * (Real.exp 1) ^ n ≤
        ((n : ℝ) * r) ^ n := by
      calc
        (n : ℝ) ^ (2 * q) * (r : ℝ) ^ (2 * n) * (r ! : ℝ) ^ 2 * (Real.exp 1) ^ n
            = ((n : ℝ) ^ (2 * q) * (Real.exp 1 * r) ^ n * (r ! : ℝ) ^ 2) * (r : ℝ) ^ n := by
              ring
        _ ≤ (n : ℝ) ^ n * (r : ℝ) ^ n := by gcongr
        _ = ((n : ℝ) * r) ^ n := (mul_pow _ _ _).symm
    have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ n := pow_pos (Real.exp_pos 1) n
    calc
      D ^ 2 ≤ (n : ℝ) ^ (2 * q) * (r : ℝ) ^ (2 * n) * (r ! : ℝ) ^ 2 := hD_sq
      _ ≤ ((n : ℝ) * r) ^ n / (Real.exp 1) ^ n := (le_div_iff₀ hexp_pos).mpr hmul
      _ = ((n : ℝ) * r / Real.exp 1) ^ n := (div_pow _ _ _).symm
  have hfac_sq : ((n : ℝ) / Real.exp 1) ^ (2 * n) ≤ (n ! : ℝ) ^ 2 := by
    have h1 := pow_div_exp_le_factorial n
    calc
      ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm 2 n]
      _ ≤ (n ! : ℝ) ^ 2 := by gcongr
  have hprod : ((n : ℝ) / (Real.exp 1 * r)) ^ n * D ^ 2 ≤ (M : ℝ) ^ 2 * D ^ 2 := by
    calc
      ((n : ℝ) / (Real.exp 1 * r)) ^ n * D ^ 2
          ≤ ((n : ℝ) / (Real.exp 1 * r)) ^ n * ((n : ℝ) * r / Real.exp 1) ^ n := by gcongr
      _ = (((n : ℝ) / (Real.exp 1 * r)) * ((n : ℝ) * r / Real.exp 1)) ^ n :=
        (mul_pow _ _ _).symm
      _ = (((n : ℝ) / Real.exp 1) ^ 2) ^ n := by
        congr 1
        field_simp [hr_pos.ne', (Real.exp_pos 1).ne']
      _ = ((n : ℝ) / Real.exp 1) ^ (2 * n) := by rw [← pow_mul, mul_comm 2 n]
      _ ≤ (n ! : ℝ) ^ 2 := hfac_sq
      _ = ((M : ℝ) * D) ^ 2 := by rw [hidR]
      _ = (M : ℝ) ^ 2 * D ^ 2 := by ring
  exact le_of_mul_le_mul_right hprod (pow_pos hD_pos 2)

/-- Lower bound on the number of almost perfect `r`-uniform matchings on `Fin n`: for `r ≥ 3`
and all sufficiently large `n`, `#(almostPerfectMatchings r n) ≥ (n / (e * r))^(n / 2)`. -/
theorem claim_number_of_matchings (r : ℕ) (hr : 3 ≤ r) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((n : ℝ) / (Real.exp 1 * (r : ℝ))) ^ ((n : ℝ) / 2) ≤
        (#(almostPerfectMatchings r n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := card_almostPerfectMatchings_sq_ge r hr
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hx_nonneg : 0 ≤ (n : ℝ) / (Real.exp 1 * (r : ℝ)) := by positivity
  have hsq := Real.sqrt_le_sqrt (hn₀ n hn)
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
  have hrpow : ((n : ℝ) / (Real.exp 1 * (r : ℝ))) ^ ((n : ℝ) / 2) =
      Real.sqrt (((n : ℝ) / (Real.exp 1 * (r : ℝ))) ^ n) := by
    rw [show ((n : ℝ) / 2) = (n : ℝ) * (1 / 2) by ring,
      Real.rpow_mul hx_nonneg, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rwa [hrpow]

end MatchingCounting

section LowerBoundProof

private lemma biUnion_mem_boundedDegHypergraphs {r n Δ : ℕ}
    {S : Finset (Finset (Finset (Fin n)))}
    (hS : S ⊆ almostPerfectMatchings r n) (hcard : S.card = Δ) :
    ⟨S.biUnion id, fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
      exact (mem_almostPerfectMatchings_iff.mp (hS hM)).1 e heM⟩ ∈
      boundedDegHypergraphs r n Δ := by
  refine mem_boundedDegHypergraphs_iff.mpr fun v ↦ ?_
  let G : TauCeti.UniformHypergraph r (Fin n) :=
    ⟨S.biUnion id, fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
      exact (mem_almostPerfectMatchings_iff.mp (hS hM)).1 e heM⟩
  have hsub : G.incEdges v ⊆ S.biUnion fun M ↦ M.filter (v ∈ ·) := by
    intro e he
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hv⟩
    rcases Finset.mem_biUnion.mp heG with ⟨M, hM, heM⟩
    exact Finset.mem_biUnion.mpr ⟨M, hM, Finset.mem_filter.mpr ⟨heM, hv⟩⟩
  have hdeg_one : ∀ M ∈ S, #(M.filter (v ∈ ·)) ≤ 1 := by
    intro M hM
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    rcases Finset.mem_filter.mp he₁ with ⟨he₁M, hv₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂M, hv₂⟩
    by_contra hne
    have hdisj := (mem_almostPerfectMatchings_iff.mp (hS hM)).2.1 he₁M he₂M hne
    exact Finset.disjoint_left.mp hdisj hv₁ hv₂
  calc
    G.degree v = #(G.incEdges v) := TauCeti.UniformHypergraph.degree_def G v
    _ ≤ #(S.biUnion fun M ↦ M.filter (v ∈ ·)) := Finset.card_le_card hsub
    _ ≤ ∑ M ∈ S, #(M.filter (v ∈ ·)) := Finset.card_biUnion_le
    _ ≤ ∑ _M ∈ S, 1 := Finset.sum_le_sum hdeg_one
    _ = Δ := by simp [hcard]

private lemma card_fiber_biUnion_le {r n Δ : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) (hΔ : Δ ≤ n)
    {G : TauCeti.UniformHypergraph r (Fin n)} (hG : G ∈ boundedDegHypergraphs r n Δ) :
    #(((almostPerfectMatchings r n).powersetCard Δ).filter fun S ↦ S.biUnion id = G.edges) ≤
      ((n ^ 2).choose (n / r)).choose Δ := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmax : G.maxDegree ≤ Δ := mem_boundedDegHypergraphs_iff_maxDegree.mp hG
  have hedges : #G.edges ≤ n ^ 2 := by
    have hhand := G.mul_card_edges_le_card_mul_maxDegree
    rw [Fintype.card_fin] at hhand
    have hle : r * #G.edges ≤ n ^ 2 := by
      calc r * #G.edges ≤ n * G.maxDegree := hhand
        _ ≤ n * Δ := Nat.mul_le_mul_left n hmax
        _ ≤ n * n := Nat.mul_le_mul_left n hΔ
        _ = n ^ 2 := (sq n).symm
    have hr1 : 1 ≤ r := by omega
    exact (Nat.le_mul_of_pos_left _ hr1).trans hle
  have hsub :
      ((almostPerfectMatchings r n).powersetCard Δ).filter (fun S ↦ S.biUnion id = G.edges) ⊆
        (G.edges.powersetCard (n / r)).powersetCard Δ := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS_pc, hS_eq⟩
    rcases Finset.mem_powersetCard.mp hS_pc with ⟨hS_sub, hS_card⟩
    refine Finset.mem_powersetCard.mpr ⟨fun M hM ↦ ?_, hS_card⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, (mem_almostPerfectMatchings_iff.mp (hS_sub hM)).2.2⟩
    rw [← hS_eq]
    intro e he
    exact Finset.mem_biUnion.mpr ⟨M, hM, he⟩
  calc
    #(((almostPerfectMatchings r n).powersetCard Δ).filter fun S ↦ S.biUnion id = G.edges)
        ≤ #((G.edges.powersetCard (n / r)).powersetCard Δ) := Finset.card_le_card hsub
    _ = ((#G.edges).choose (n / r)).choose Δ := by simp [Finset.card_powersetCard]
    _ ≤ ((n ^ 2).choose (n / r)).choose Δ :=
      Nat.choose_le_choose Δ (Nat.choose_le_choose (n / r) hedges)

private lemma choose_almostPerfectMatchings_le {r n Δ : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hΔ : Δ ≤ n) :
    (#(almostPerfectMatchings r n)).choose Δ ≤
      ((n ^ 2).choose (n / r)).choose Δ * #(boundedDegHypergraphs r n Δ) := by
  classical
  let f : Finset (Finset (Finset (Fin n))) → TauCeti.UniformHypergraph r (Fin n) := fun S ↦
    ⟨(S.biUnion id).filter (·.card = r), fun _ he ↦ (Finset.mem_filter.mp he).2⟩
  have hmaps : ∀ S ∈ (almostPerfectMatchings r n).powersetCard Δ,
      f S ∈ boundedDegHypergraphs r n Δ := by
    intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hS_sub, hS_card⟩
    have hf_eq : (S.biUnion id).filter (·.card = r) = S.biUnion id := by
      refine Finset.filter_true_of_mem fun e he ↦ ?_
      rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
      exact (mem_almostPerfectMatchings_iff.mp (hS_sub hM)).1 e heM
    have hmem := biUnion_mem_boundedDegHypergraphs hS_sub hS_card
    have heq : f S = ⟨S.biUnion id, fun e he ↦ by
        rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
        exact (mem_almostPerfectMatchings_iff.mp (hS_sub hM)).1 e heM⟩ :=
      TauCeti.UniformHypergraph.ext hf_eq
    rwa [heq]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ G ∈ boundedDegHypergraphs r n Δ,
      #(((almostPerfectMatchings r n).powersetCard Δ).filter fun S ↦ f S = G) ≤
        ((n ^ 2).choose (n / r)).choose Δ := by
    intro G hG
    have hsub : ((almostPerfectMatchings r n).powersetCard Δ).filter (fun S ↦ f S = G) ⊆
        ((almostPerfectMatchings r n).powersetCard Δ).filter
          (fun S ↦ S.biUnion id = G.edges) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS_pc, hfS⟩
      rcases Finset.mem_powersetCard.mp hS_pc with ⟨hS_sub, _⟩
      have hf_eq : (S.biUnion id).filter (·.card = r) = S.biUnion id := by
        refine Finset.filter_true_of_mem fun e he ↦ ?_
        rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
        exact (mem_almostPerfectMatchings_iff.mp (hS_sub hM)).1 e heM
      have hGeq : S.biUnion id = G.edges := by
        rw [← hf_eq]
        exact congrArg TauCeti.UniformHypergraph.edges hfS
      exact Finset.mem_filter.mpr ⟨hS_pc, hGeq⟩
    exact (Finset.card_le_card hsub).trans (card_fiber_biUnion_le hr hn hΔ hG)
  calc
    (#(almostPerfectMatchings r n)).choose Δ
        = #((almostPerfectMatchings r n).powersetCard Δ) := (Finset.card_powersetCard _ _).symm
    _ = ∑ G ∈ boundedDegHypergraphs r n Δ,
          #(((almostPerfectMatchings r n).powersetCard Δ).filter fun S ↦ f S = G) := hsum
    _ ≤ ∑ _G ∈ boundedDegHypergraphs r n Δ, ((n ^ 2).choose (n / r)).choose Δ :=
      Finset.sum_le_sum hfib
    _ = ((n ^ 2).choose (n / r)).choose Δ * #(boundedDegHypergraphs r n Δ) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_boundedDegHypergraphs_ge {r n Δ : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) (hΔ : Δ ≤ n)
    (hM_ge : 2 * Δ ≤ #(almostPerfectMatchings r n)) :
    ((n : ℝ) ^ (n - 2 * (n / r)) / (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ))) ^ Δ ≤
      (#(boundedDegHypergraphs r n Δ) : ℝ) := by
  set M := #(almostPerfectMatchings r n)
  set q := n / r
  set s := n % r
  set H := #(boundedDegHypergraphs r n Δ)
  have hchoose_le : (M.choose Δ : ℝ) ≤ ((((n ^ 2).choose q).choose Δ : ℕ) : ℝ) * (H : ℝ) := by
    exact_mod_cast choose_almostPerfectMatchings_le hr hn hΔ
  have hM_low : ((M : ℝ) / 2) ^ Δ / (Δ ! : ℝ) ≤ (M.choose Δ : ℝ) := by
    have hpow := Nat.pow_le_choose (α := ℝ) Δ M
    have hhalf : (M : ℝ) / 2 ≤ ((M + 1 - Δ : ℕ) : ℝ) := by
      have hnat : M ≤ 2 * (M + 1 - Δ) := by omega
      have hnatR : (M : ℝ) ≤ (2 * (M + 1 - Δ) : ℕ) := by exact_mod_cast hnat
      push_cast at hnatR
      linarith
    have hdiv : ((M : ℝ) / 2) ^ Δ / (Δ ! : ℝ) ≤ ((M + 1 - Δ : ℕ) : ℝ) ^ Δ / (Δ ! : ℝ) := by
      gcongr
    exact hdiv.trans hpow
  have hB_up : ((((n ^ 2).choose q).choose Δ : ℕ) : ℝ) ≤
      ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ / (Δ ! : ℝ) := by
    have h1 : (((n ^ 2).choose q : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * q) / (q ! : ℝ) := by
      have hc := Nat.choose_le_pow_div (α := ℝ) q (n ^ 2)
      push_cast at hc
      rwa [← pow_mul] at hc
    have h2 : ((((n ^ 2).choose q).choose Δ : ℕ) : ℝ) ≤
        (((n ^ 2).choose q : ℕ) : ℝ) ^ Δ / (Δ ! : ℝ) :=
      Nat.choose_le_pow_div (α := ℝ) Δ ((n ^ 2).choose q)
    have h3 : (((n ^ 2).choose q : ℕ) : ℝ) ^ Δ / (Δ ! : ℝ) ≤
        ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ / (Δ ! : ℝ) := by gcongr
    exact h2.trans h3
  have hΔ_pos : (0 : ℝ) < (Δ ! : ℝ) := by exact_mod_cast Nat.factorial_pos Δ
  have hno_fac : ((M : ℝ) / 2) ^ Δ ≤ ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ * (H : ℝ) := by
    have hmul : ((M : ℝ) / 2) ^ Δ / (Δ ! : ℝ) ≤
        ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ / (Δ ! : ℝ) * (H : ℝ) := by
      calc ((M : ℝ) / 2) ^ Δ / (Δ ! : ℝ) ≤ (M.choose Δ : ℝ) := hM_low
        _ ≤ ((((n ^ 2).choose q).choose Δ : ℕ) : ℝ) * (H : ℝ) := hchoose_le
        _ ≤ ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ / (Δ ! : ℝ) * (H : ℝ) := by gcongr
    rw [div_mul_eq_mul_div] at hmul
    exact (div_le_div_iff_of_pos_right hΔ_pos).mp hmul
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q ! : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hbase_pos : (0 : ℝ) < ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ := by positivity
  have hMq_low : (n : ℝ) ^ n / ((Real.exp 1 * r) ^ n * (r ! : ℝ)) ≤ (M : ℝ) * (q ! : ℝ) := by
    have hr1 : 1 ≤ r := by omega
    have hid := factorial_mul_card_almostPerfectMatchings (n := n) hr1
    have hidR : (M : ℝ) * (q ! : ℝ) * ((r ! : ℝ) ^ q * (s ! : ℝ)) = (n ! : ℝ) := by
      have hid' : ((q ! * M * (r !) ^ q * s ! : ℕ) : ℝ) = (n ! : ℝ) := by exact_mod_cast hid
      push_cast at hid'
      linarith
    have hden_pos : (0 : ℝ) < (r ! : ℝ) ^ q * (s ! : ℝ) := by positivity
    have hrq : r * q ≤ n := (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
    have hrfac : (r ! : ℝ) ^ q ≤ (r : ℝ) ^ n := by
      have h1 : r ! ≤ r ^ r := factorial_le_pow r
      have h2 : (r !) ^ q ≤ r ^ (r * q) := by
        calc (r !) ^ q ≤ (r ^ r) ^ q := Nat.pow_le_pow_left h1 q
          _ = r ^ (r * q) := (pow_mul r r q).symm
      exact_mod_cast h2.trans (Nat.pow_le_pow_right hr1 hrq)
    have hsfac : (s ! : ℝ) ≤ (r ! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.mod_lt n hr1).le
    have hden_up : (r ! : ℝ) ^ q * (s ! : ℝ) ≤ (r : ℝ) ^ n * (r ! : ℝ) := by gcongr
    have hnf_low : (n : ℝ) ^ n / (Real.exp 1) ^ n ≤ (n ! : ℝ) := by
      simpa [div_pow] using pow_div_exp_le_factorial n
    have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ n := pow_pos (Real.exp_pos 1) n
    have hmain : (n : ℝ) ^ n / ((Real.exp 1) ^ n * ((r : ℝ) ^ n * (r ! : ℝ))) ≤
        (n ! : ℝ) / ((r ! : ℝ) ^ q * (s ! : ℝ)) := by
      calc
        (n : ℝ) ^ n / ((Real.exp 1) ^ n * ((r : ℝ) ^ n * (r ! : ℝ)))
            = ((n : ℝ) ^ n / (Real.exp 1) ^ n) / ((r : ℝ) ^ n * (r ! : ℝ)) := by
              rw [div_div]
        _ ≤ (n ! : ℝ) / ((r : ℝ) ^ n * (r ! : ℝ)) := by gcongr
        _ ≤ (n ! : ℝ) / ((r ! : ℝ) ^ q * (s ! : ℝ)) := by gcongr
    have hdiv_eq : (n ! : ℝ) / ((r ! : ℝ) ^ q * (s ! : ℝ)) = (M : ℝ) * (q ! : ℝ) := by
      rw [← hidR, mul_div_cancel_right₀ _ hden_pos.ne']
    rw [hdiv_eq] at hmain
    simpa [mul_pow, mul_assoc] using hmain
  have h2q_le : 2 * q ≤ n := by
    calc 2 * q ≤ r * q := Nat.mul_le_mul_right q (by omega)
      _ ≤ n := (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
  have hbase_step :
      (n : ℝ) ^ (n - 2 * q) / (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ)) ≤
        ((M : ℝ) / 2) / ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) := by
    have heq1 : ((M : ℝ) / 2) / ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) =
        ((M : ℝ) * (q ! : ℝ)) / (2 * (n : ℝ) ^ (2 * q)) := by
      field_simp [hn_pos.ne', hq_pos.ne']
    have heq2 : (n : ℝ) ^ (n - 2 * q) / (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ)) =
        ((n : ℝ) ^ n / ((Real.exp 1 * r) ^ n * (r ! : ℝ))) / (2 * (n : ℝ) ^ (2 * q)) := by
      have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2 * q) * (n : ℝ) ^ (2 * q) := by
        rw [← pow_add, Nat.sub_add_cancel h2q_le]
      rw [hpow]
      field_simp [hn_pos.ne', (Real.exp_pos 1).ne', (show (r : ℝ) ≠ 0 by positivity),
        (show (r ! : ℝ) ≠ 0 by positivity)]
    rw [heq1, heq2]
    gcongr
  calc
    ((n : ℝ) ^ (n - 2 * q) / (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ))) ^ Δ
        ≤ (((M : ℝ) / 2) / ((n : ℝ) ^ (2 * q) / (q ! : ℝ))) ^ Δ := by gcongr
    _ = ((M : ℝ) / 2) ^ Δ / ((n : ℝ) ^ (2 * q) / (q ! : ℝ)) ^ Δ := div_pow _ _ _
    _ ≤ (H : ℝ) := (div_le_iff₀ hbase_pos).mpr (by simpa [mul_comm] using hno_fac)

private lemma card_filter_eq_of_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    @Finset.card α (@Finset.filter α p d₁ s) = @Finset.card α (@Finset.filter α p d₂ s) := by
  rw [Subsingleton.elim d₁ d₂]

private def reconstructHypergraph (r t : ℕ) (V : Type*) [Fintype V]
    (p : Fin t × (V → Finset (Fin t))) :
    TauCeti.UniformHypergraph r V where
  edges := ((Finset.univ : Finset V).powersetCard r).filter fun e ↦
    p.1.1 + 1 ≤ #((Finset.univ : Finset (Fin t)).filter fun x ↦ ∀ v ∈ e, x ∈ p.2 v)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma exists_mem_boundedDegHypergraphs_lt_tildeRepNum {r n Δ t : ℕ} (hr : 1 ≤ r)
    (hcard : (t + 1) * 2 ^ (t * n) < #(boundedDegHypergraphs r n Δ)) :
    ∃ G ∈ boundedDegHypergraphs r n Δ, t < tildeRepNum G := by
  classical
  let bad := (boundedDegHypergraphs r n Δ).filter fun G ↦ tildeRepNum G ≤ t
  have hbad_le : #bad ≤ (t + 1) * 2 ^ (t * n) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hsub : bad ⊆ {TauCeti.UniformHypergraph.empty r (Fin n)} := by
        intro G hG
        have hle : tildeRepNum G ≤ 0 := (Finset.mem_filter.mp hG).2
        rcases exists_k_le_of_tildeRepNum_le hr hle with rfl | ⟨k, hk1, hk0, -⟩
        · exact Finset.mem_singleton_self _
        · omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : bad ⊆ Finset.univ.image (reconstructHypergraph r t (Fin n)) := by
        intro G hG
        have hle : tildeRepNum G ≤ t := (Finset.mem_filter.mp hG).2
        obtain ⟨k, hk1, hkt, F, hF⟩ := exists_k_le_of_tildeRepNum_le_of_pos hr ht_pos hle
        refine Finset.mem_image.mpr ⟨(⟨k - 1, by omega⟩, F), Finset.mem_univ _, ?_⟩
        refine TauCeti.UniformHypergraph.ext (Finset.ext fun e ↦ ?_)
        simp only [reconstructHypergraph, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Nat.sub_add_cancel hk1]
        constructor
        · rintro ⟨her, hk_le⟩
          exact (hF.2 e her).mpr (hk_le.trans_eq (card_filter_eq_of_dec _ _ _ _))
        · intro heG
          exact ⟨G.edge_card e heG,
            ((hF.2 e (G.edge_card e heG)).mp heG).trans_eq (card_filter_eq_of_dec _ _ _ _)⟩
      have himg_le : #(Finset.univ.image (reconstructHypergraph r t (Fin n))) ≤
          t * 2 ^ (t * n) := by
        calc
          #(Finset.univ.image (reconstructHypergraph r t (Fin n)))
              ≤ #(Finset.univ : Finset (Fin t × (Fin n → Finset (Fin t)))) :=
            Finset.card_image_le
          _ = t * 2 ^ (t * n) := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_finset,
              Fintype.card_fin, ← pow_mul]
      exact (Finset.card_le_card hsub).trans
        (himg_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)))
  have hlt : #bad < #(boundedDegHypergraphs r n Δ) := hbad_le.trans_lt hcard
  have hnot_sub : ¬ boundedDegHypergraphs r n Δ ⊆ bad := fun hsub ↦
    not_lt.mpr (Finset.card_le_card hsub) hlt
  obtain ⟨G, hG, hG_not⟩ := Finset.not_subset.mp hnot_sub
  have ht_lt : t < tildeRepNum G := by
    by_contra hle
    exact hG_not (Finset.mem_filter.mpr ⟨hG, not_lt.mp hle⟩)
  exact ⟨G, hG, ht_lt⟩

/-- **Lower bound for `\tilde{θ}`**: for every `r ≥ 3`, there exists `n₀` such that for all
`n ≥ n₀` and `Δ ≤ n`, there exists an `r`-uniform hypergraph `G` on `Fin n` with `G.maxDegree ≤ Δ`
and `\tilde{θ}(G) ≥ (Δ / 4) * log n`. -/
theorem lower_bound_main_thm (r : ℕ) (hr : 3 ≤ r) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n Δ : ℕ, n₀ ≤ n → Δ ≤ n →
      ∀ [Nonempty (Fin n)],
        ∃ G : TauCeti.UniformHypergraph r (Fin n),
          G.maxDegree ≤ Δ ∧ (Δ : ℝ) / 4 * Real.log n ≤ (tildeRepNum G : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := card_almostPerfectMatchings_sq_ge r hr
  let K : ℝ := Real.log 2 + Real.log (Real.exp 1 * r) + Real.log (r !)
  obtain ⟨n₂, hn₂⟩ :=
    (Filter.tendsto_atTop.mp Real.tendsto_log_atTop (12 * K)).exists_forall_of_atTop
  refine ⟨max 42 (max (max 9 (6 * r)) (max n₁ (Nat.ceil n₂))), by omega,
    fun n Δ hn hΔ _hne ↦ ?_⟩
  have hn42 : 42 ≤ n := (le_max_left _ _).trans hn
  have hn9 : 9 ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn6r : 6 * r ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : n₁ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn2 : n₂ ≤ (n : ℝ) := by
    have hceil : Nat.ceil n₂ ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    exact (Nat.le_ceil n₂).trans (by exact_mod_cast hceil)
  have hKlog : 12 * K ≤ Real.log n := hn₂ n hn2
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · refine ⟨TauCeti.UniformHypergraph.empty r (Fin n), ?_, ?_⟩
    · refine TauCeti.UniformHypergraph.maxDegree_le_of_forall_degree_le fun v ↦ ?_
      simp
    · simp
  · have hM_ge : 2 * Δ ≤ #(almostPerfectMatchings r n) := by
      have hsq : ((n : ℝ) / (Real.exp 1 * r)) ^ n ≤ (#(almostPerfectMatchings r n) : ℝ) ^ 2 :=
        hn₁ n hn1
      have hbase2 : (2 : ℝ) ≤ (n : ℝ) / (Real.exp 1 * r) := by
        have hexp3 : Real.exp 1 * r ≤ 3 * r :=
          mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
        have h6rR : (2 : ℝ) * (Real.exp 1 * r) ≤ n := by
          have : 2 * (3 * r) ≤ n := by omega
          have hR : ((2 * (3 * r) : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at hR
          linarith [mul_le_mul_of_nonneg_left hexp3 (by norm_num : (0 : ℝ) ≤ 2)]
        exact (le_div_iff₀ (by positivity)).mpr h6rR
      have h2pow : 4 * n ^ 2 ≤ 2 ^ n := four_mul_sq_le_two_pow hn9
      have h2n_sq : ((2 * n : ℕ) : ℝ) ^ 2 ≤ (#(almostPerfectMatchings r n) : ℝ) ^ 2 := by
        calc
          ((2 * n : ℕ) : ℝ) ^ 2 = ((4 * n ^ 2 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2pow
          _ = (2 : ℝ) ^ n := by push_cast; rfl
          _ ≤ ((n : ℝ) / (Real.exp 1 * r)) ^ n := pow_le_pow_left₀ (by norm_num) hbase2 n
          _ ≤ (#(almostPerfectMatchings r n) : ℝ) ^ 2 := hsq
      have h2n_le : 2 * n ≤ #(almostPerfectMatchings r n) := by
        exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) h2n_sq
      omega
    have hH_low := card_boundedDegHypergraphs_ge hr (by omega : 1 ≤ n) hΔ hM_ge
    set x : ℝ := (Δ : ℝ) / 4 * Real.log n
    set t : ℕ := Nat.floor x
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hx_nonneg : 0 ≤ x := by positivity
    have ht_le : (t : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hLHS_pos : 0 < ((t : ℝ) + 1) * (2 : ℝ) ^ (t * n) := by positivity
    have hbase_pos :
        0 < (n : ℝ) ^ (n - 2 * (n / r)) / (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ)) := by
      positivity
    have hRHS_pos : 0 < ((n : ℝ) ^ (n - 2 * (n / r)) /
        (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ))) ^ Δ := pow_pos hbase_pos Δ
    have hlog_LHS : Real.log (((t : ℝ) + 1) * (2 : ℝ) ^ (t * n)) ≤
        (69 / 280 : ℝ) * Δ * n * Real.log n := by
      have ht_up : (t : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
        have hlog_le_n : Real.log n ≤ n :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hΔR : (Δ : ℝ) ≤ n := by exact_mod_cast hΔ
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have ht_n2 : (t : ℝ) ≤ (n : ℝ) ^ 2 := by
          calc (t : ℝ) ≤ (Δ : ℝ) / 4 * Real.log n := ht_le
            _ ≤ (n : ℝ) * (n : ℝ) := by
              have h1 : (Δ : ℝ) / 4 ≤ n := by linarith
              exact mul_le_mul h1 hlog_le_n (by positivity) (by positivity)
            _ = (n : ℝ) ^ 2 := (sq _).symm
        nlinarith [sq_nonneg (n : ℝ)]
      have hlog_t1 : Real.log ((t : ℝ) + 1) ≤ 3 * Real.log n := by
        calc Real.log ((t : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 3) :=
              Real.log_le_log (by positivity) ht_up
          _ = 3 * Real.log n := by rw [Real.log_pow]; norm_num
      have h3_le : 3 * Real.log n ≤ (1 / 14 : ℝ) * Δ * n * Real.log n := by
        have hn42R : (42 : ℝ) ≤ n := by exact_mod_cast hn42
        have hΔ1R : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ_pos
        have h1 : (3 : ℝ) ≤ (1 / 14 : ℝ) * Δ * n := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 hlog_pos.le
      have hlog2_lt : Real.log 2 / 4 ≤ (7 / 40 : ℝ) := by linarith [Real.log_two_lt_d9]
      have hpow_term : ((t * n : ℕ) : ℝ) * Real.log 2 ≤ (7 / 40 : ℝ) * Δ * n * Real.log n := by
        push_cast
        have htn : (t : ℝ) * n ≤ ((Δ : ℝ) / 4 * Real.log n) * n :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
        have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        calc (t : ℝ) * n * Real.log 2 ≤ (Δ : ℝ) / 4 * Real.log n * n * Real.log 2 :=
              mul_le_mul_of_nonneg_right htn hlog2_pos
          _ = (Real.log 2 / 4) * (Δ * n * Real.log n) := by ring
          _ ≤ (7 / 40 : ℝ) * (Δ * n * Real.log n) :=
              mul_le_mul_of_nonneg_right hlog2_lt (by positivity)
          _ = (7 / 40 : ℝ) * Δ * n * Real.log n := by ring
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      linarith
    have hlog_RHS : (1 / 4 : ℝ) * Δ * n * Real.log n ≤
        Real.log (((n : ℝ) ^ (n - 2 * (n / r)) /
          (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ))) ^ Δ) := by
      rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h3sub : ((n - 2 * (n / r) : ℕ) : ℝ) ≥ (n : ℝ) / 3 := by
        have h3q : 3 * (n / r) ≤ n := by
          calc 3 * (n / r) ≤ r * (n / r) := Nat.mul_le_mul_right (n / r) hr
            _ ≤ n := (Nat.le_add_right _ _).trans_eq (Nat.div_add_mod n r)
        have h2q : 2 * (n / r) ≤ n := by omega
        have hnat : n ≤ 3 * (n - 2 * (n / r)) := by omega
        have hR : (n : ℝ) ≤ (3 * (n - 2 * (n / r)) : ℕ) := by exact_mod_cast hnat
        push_cast at hR
        linarith
      have hC_le : Real.log 2 + (n : ℝ) * Real.log (Real.exp 1 * r) + Real.log (r !) ≤
          (n : ℝ) * K := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        have hlogrfac_nn : 0 ≤ Real.log (r !) :=
          Real.log_nonneg (by exact_mod_cast Nat.factorial_pos r)
        have hlog2_le : Real.log 2 ≤ n * Real.log 2 := le_mul_of_one_le_left hlog2_nn h1n
        have hlogrfac_le : Real.log (r !) ≤ n * Real.log (r !) :=
          le_mul_of_one_le_left hlogrfac_nn h1n
        dsimp [K]
        linarith
      have hnK_le : (n : ℝ) * K ≤ (1 / 12 : ℝ) * n * Real.log n := by
        have hK_le : K ≤ (1 / 12 : ℝ) * Real.log n := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg n)]
      have hinner : (1 / 4 : ℝ) * n * Real.log n ≤
          ((n - 2 * (n / r) : ℕ) : ℝ) * Real.log n -
            (Real.log 2 + (n : ℝ) * Real.log (Real.exp 1 * r) + Real.log (r !)) := by
        have hmul : (n : ℝ) / 3 * Real.log n ≤ ((n - 2 * (n / r) : ℕ) : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right h3sub hlog_pos.le
        linarith
      have hΔR_nn : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
      calc (1 / 4 : ℝ) * Δ * n * Real.log n = (Δ : ℝ) * ((1 / 4 : ℝ) * n * Real.log n) := by ring
        _ ≤ (Δ : ℝ) * (((n - 2 * (n / r) : ℕ) : ℝ) * Real.log n -
            (Real.log 2 + (n : ℝ) * Real.log (Real.exp 1 * r) + Real.log (r !))) :=
          mul_le_mul_of_nonneg_left hinner hΔR_nn
    have hlog_lt : Real.log (((t : ℝ) + 1) * (2 : ℝ) ^ (t * n)) <
        Real.log (((n : ℝ) ^ (n - 2 * (n / r)) /
          (2 * (Real.exp 1 * r) ^ n * (r ! : ℝ))) ^ Δ) := by
      have hΔnlog_pos : 0 < (Δ : ℝ) * n * Real.log n := by positivity
      have hgap : (69 / 280 : ℝ) * Δ * n * Real.log n < (1 / 4 : ℝ) * Δ * n * Real.log n := by
        nlinarith
      linarith
    have hcard_R : (((t + 1) * 2 ^ (t * n) : ℕ) : ℝ) < (#(boundedDegHypergraphs r n Δ) : ℝ) := by
      have hpow_lt := (Real.log_lt_log_iff hLHS_pos hRHS_pos).mp hlog_lt
      push_cast
      exact hpow_lt.trans_le hH_low
    have hcard : (t + 1) * 2 ^ (t * n) < #(boundedDegHypergraphs r n Δ) := by exact_mod_cast hcard_R
    obtain ⟨G, hG, ht_lt⟩ :=
      exists_mem_boundedDegHypergraphs_lt_tildeRepNum (by omega : 1 ≤ r) hcard
    refine ⟨G, mem_boundedDegHypergraphs_iff_maxDegree.mp hG, ?_⟩
    have hx_lt : x < (t : ℝ) + 1 := Nat.lt_floor_add_one x
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (tildeRepNum G : ℝ) := by exact_mod_cast ht_lt
    push_cast at ht1_le
    exact hx_lt.le.trans ht1_le

end LowerBoundProof

section SourceErrata

/-- Without the upper bound `Δ ≤ n`, the lower bound `tildeRepNum G ≥ (Δ / 4) * log n` fails
for every `r ≥ 3` and every threshold `n₀`, taking `n = max n₀ 3` and `Δ = 4 * C(n, r) + 1`. -/
theorem mainThm2_unguarded_counterexample (r : ℕ) (_hr : 3 ≤ r) (n₀ : ℕ) :
    ∃ n Δ : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧
      ∀ G : TauCeti.UniformHypergraph r (Fin n),
        ∀ [Nonempty (Fin n)],
          G.maxDegree ≤ Δ → (tildeRepNum G : ℝ) < (Δ : ℝ) / 4 * Real.log n := by
  let n := max n₀ 3
  let Δ := 4 * n.choose r + 1
  refine ⟨n, Δ, le_max_left n₀ 3, (by omega : 1 ≤ 3).trans (le_max_right n₀ 3),
    fun G _hne _hdeg ↦ ?_⟩
  have hle_edges : tildeRepNum G ≤ n.choose r := by
    calc tildeRepNum G ≤ #G.edges := tildeRepNum_le_card_edges G
      _ ≤ (Fintype.card (Fin n)).choose r := G.card_edges_le
      _ = n.choose r := by rw [Fintype.card_fin]
  have hle_R : (tildeRepNum G : ℝ) ≤ (n.choose r : ℝ) := by exact_mod_cast hle_edges
  have hlt_Δ : (n.choose r : ℝ) < (Δ : ℝ) / 4 := by
    have : (Δ : ℝ) = 4 * (n.choose r : ℝ) + 1 := by
      dsimp [Δ]
      push_cast
      ring
    linarith
  have hlog1 : 1 < Real.log n := by
    have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    have h3n : (3 : ℝ) ≤ n := by exact_mod_cast le_max_right n₀ 3
    exact hlog3.trans_le (Real.log_le_log (by norm_num) h3n)
  have hΔ_pos : 0 < (Δ : ℝ) / 4 := by positivity
  calc
    (tildeRepNum G : ℝ) ≤ (n.choose r : ℝ) := hle_R
    _ < (Δ : ℝ) / 4 := hlt_Δ
    _ = (Δ : ℝ) / 4 * 1 := (mul_one _).symm
    _ < (Δ : ℝ) / 4 * Real.log n := mul_lt_mul_of_pos_left hlog1 hΔ_pos

private lemma choose_le_choose_of_le_half {N k K : ℕ} (hk : k ≤ K) (hK : K ≤ N / 2) :
    N.choose k ≤ N.choose K := by
  induction K with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ K ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- For `r = 3` and `Δ = n`, the direct injection inequality
`#(boundedDegHypergraphs 3 n n) ≥ (#(almostPerfectMatchings 3 n)).choose n` fails for all
sufficiently large `n`. -/
theorem eqn_numberofgraphs_counterexample :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      #(boundedDegHypergraphs 3 n n) < (#(almostPerfectMatchings 3 n)).choose n := by
  obtain ⟨n₁, hn₁⟩ := card_almostPerfectMatchings_sq_ge 3 (by norm_num)
  refine ⟨max n₁ 140000000, fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_big : 140000000 ≤ n := (le_max_right _ _).trans hn
  have hn10 : 10 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  set K := n ^ 2 / 3
  set N := n.choose 3
  set M := #(almostPerfectMatchings 3 n)
  set H := #(boundedDegHypergraphs 3 n n)
  have h3K : 3 * K ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 3
  have h4K : n ^ 2 ≤ 4 * K := by
    have hdiv := Nat.div_add_mod (n ^ 2) 3
    have hmod : n ^ 2 % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hK3 : 3 ≤ K := by
      have : 3 * 3 ≤ n ^ 2 := by nlinarith
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
    omega
  have hK_pos : 1 ≤ K := by
    have : 3 ≤ n ^ 2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
  have h6N : 6 * N = n * (n - 1) * (n - 2) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [Nat.factorial_succ, Nat.factorial_two] at hd
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hd
    linarith
  have hK_half : K ≤ N / 2 := by
    have h4n : 4 * n ≤ (n - 1) * (n - 2) := by
      have h10' : 1 ≤ n ∧ 2 ≤ n := by omega
      zify [h10'.1, h10'.2]
      nlinarith
    have h12K : 12 * K ≤ 6 * N := by
      calc 12 * K = 4 * (3 * K) := by ring
        _ ≤ 4 * n ^ 2 := Nat.mul_le_mul_left 4 h3K
        _ = n * (4 * n) := by ring
        _ ≤ n * ((n - 1) * (n - 2)) := Nat.mul_le_mul_left n h4n
        _ = 6 * N := by rw [h6N, mul_assoc]
    omega
  have hH_up_nat : H ≤ (K + 1) * N.choose K := by
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega : 0 < n)
    let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
    have hU_card : #U = N := by simp [U, N]
    have hinj : ∀ G₁ ∈ boundedDegHypergraphs 3 n n, ∀ G₂ ∈ boundedDegHypergraphs 3 n n,
        G₁.edges = G₂.edges → G₁ = G₂ := fun _ _ _ _ h ↦ TauCeti.UniformHypergraph.ext h
    have hmaps : ∀ G ∈ boundedDegHypergraphs 3 n n,
        G.edges ∈ (Finset.range (K + 1)).biUnion fun k ↦ U.powersetCard k := by
      intro G hG
      have hmax : G.maxDegree ≤ n := mem_boundedDegHypergraphs_iff_maxDegree.mp hG
      have hhand := G.mul_card_edges_le_card_mul_maxDegree
      rw [Fintype.card_fin] at hhand
      have h3e : 3 * #G.edges ≤ n ^ 2 := by
        calc 3 * #G.edges ≤ n * G.maxDegree := hhand
          _ ≤ n * n := Nat.mul_le_mul_left n hmax
          _ = n ^ 2 := (sq n).symm
      have he_le : #G.edges ≤ K := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      exact Finset.mem_biUnion.mpr ⟨#G.edges, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨G.edges_subset_powersetCard, rfl⟩⟩
    have hle_img : H ≤ #((Finset.range (K + 1)).biUnion fun k ↦ U.powersetCard k) :=
      Finset.card_le_card_of_injOn TauCeti.UniformHypergraph.edges
        (fun G hG ↦ hmaps G hG) (fun G₁ h₁ G₂ h₂ h ↦ hinj G₁ h₁ G₂ h₂ h)
    calc
      H ≤ #((Finset.range (K + 1)).biUnion fun k ↦ U.powersetCard k) := hle_img
      _ ≤ ∑ k ∈ Finset.range (K + 1), #(U.powersetCard k) := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (K + 1), N.choose k := by simp [Finset.card_powersetCard, hU_card]
      _ ≤ ∑ _k ∈ Finset.range (K + 1), N.choose K :=
        Finset.sum_le_sum fun k hk ↦
          choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hK_half
      _ = (K + 1) * N.choose K := by simp [Finset.sum_const]
  have hH_up_R : (H : ℝ) ≤ ((n : ℝ) ^ 2 + 1) * (2 * (n : ℝ)) ^ K := by
    have hc1 : (N.choose K : ℝ) ≤ (N : ℝ) ^ K / (K ! : ℝ) := Nat.choose_le_pow_div K N
    have hc2 : ((K : ℝ) / Real.exp 1) ^ K ≤ (K ! : ℝ) := pow_div_exp_le_factorial K
    have hc3 : (N.choose K : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K := by
      have hK_posR : (0 : ℝ) < K := by exact_mod_cast hK_pos
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hdiv_le : 1 / (K ! : ℝ) ≤ (Real.exp 1 / (K : ℝ)) ^ K := by
        rw [one_div_le (by exact_mod_cast Nat.factorial_pos K) (by positivity),
          one_div, ← inv_pow, inv_div]
        exact hc2
      calc
        (N.choose K : ℝ) ≤ (N : ℝ) ^ K * (1 / (K ! : ℝ)) := by simpa [div_eq_mul_inv] using hc1
        _ ≤ (N : ℝ) ^ K * (Real.exp 1 / (K : ℝ)) ^ K := by gcongr
        _ = (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K := by rw [← mul_pow]; ring_nf
    have hbase : Real.exp 1 * (N : ℝ) / (K : ℝ) ≤ 2 * (n : ℝ) := by
      have hN_up : (N : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
        have h6N_le : 6 * N ≤ n ^ 3 := by
          rw [h6N]
          calc n * (n - 1) * (n - 2) ≤ n * n * n :=
                Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
            _ = n ^ 3 := by ring
        have hR : ((6 * N : ℕ) : ℝ) ≤ (n ^ 3 : ℕ) := by exact_mod_cast h6N_le
        push_cast at hR
        linarith
      have hK_low : (n : ℝ) ^ 2 / 4 ≤ (K : ℝ) := by
        have hR : (n ^ 2 : ℝ) ≤ (4 * K : ℕ) := by exact_mod_cast h4K
        push_cast at hR
        linarith
      have hnum : Real.exp 1 * (N : ℝ) ≤ 3 * ((n : ℝ) ^ 3 / 6) := by
        exact mul_le_mul Real.exp_one_lt_three.le hN_up (Nat.cast_nonneg N) (by norm_num)
      calc
        Real.exp 1 * (N : ℝ) / (K : ℝ)
            ≤ (3 * ((n : ℝ) ^ 3 / 6)) / ((n : ℝ) ^ 2 / 4) := by gcongr
        _ = 2 * (n : ℝ) := by field_simp [hn_pos.ne']; ring
    have hKp1 : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      have hK_le : K ≤ n ^ 2 := by omega
      exact_mod_cast Nat.succ_le_succ hK_le
    have hH_R : (H : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (N.choose K : ℝ) := by exact_mod_cast hH_up_nat
    calc
      (H : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (N.choose K : ℝ) := hH_R
      _ ≤ ((n : ℝ) ^ 2 + 1) * (Real.exp 1 * (N : ℝ) / (K : ℝ)) ^ K := by gcongr
      _ ≤ ((n : ℝ) ^ 2 + 1) * (2 * (n : ℝ)) ^ K := by gcongr
  have hH_sq : (H : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (2 * K) := by
    have h2K_le : 2 * K ≤ n ^ 2 := by omega
    have hk : ((2 * (n : ℝ)) ^ K) ^ 2 = (2 : ℝ) ^ (2 * K) * (n : ℝ) ^ (2 * K) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm K 2]
    calc
      (H : ℝ) ^ 2 ≤ (((n : ℝ) ^ 2 + 1) * (2 * (n : ℝ)) ^ K) ^ 2 := by gcongr
      _ = ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (2 * K) * (n : ℝ) ^ (2 * K) := by
        rw [mul_pow, hk, mul_assoc]
      _ ≤ ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (2 * K) := by gcongr; norm_num
  have hM_sq : ((n : ℝ) / (Real.exp 1 * 3)) ^ n ≤ (M : ℝ) ^ 2 := hn₁ n hn1
  have hM_ge : 2 * n ≤ M := by
    have hbase2 : (2 : ℝ) ≤ (n : ℝ) / (Real.exp 1 * 3) := by
      have hexp3 : Real.exp 1 * 3 ≤ 9 := by linarith [Real.exp_one_lt_three]
      have h18 : (2 : ℝ) * (Real.exp 1 * 3) ≤ n := by
        have : (18 : ℝ) ≤ n := by exact_mod_cast (by omega : 18 ≤ n)
        linarith
      exact (le_div_iff₀ (by positivity)).mpr h18
    have h2pow : 4 * n ^ 2 ≤ 2 ^ n := four_mul_sq_le_two_pow (by omega)
    have h2n_sq : ((2 * n : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      calc
        ((2 * n : ℕ) : ℝ) ^ 2 = ((4 * n ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2pow
        _ = (2 : ℝ) ^ n := by push_cast; rfl
        _ ≤ ((n : ℝ) / (Real.exp 1 * 3)) ^ n := pow_le_pow_left₀ (by norm_num) hbase2 n
        _ ≤ (M : ℝ) ^ 2 := hM_sq
    exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) h2n_sq
  have hRHS_low : ((M : ℝ) / (2 * (n : ℝ))) ^ n ≤ (M.choose n : ℝ) := by
    have h1 := Nat.pow_le_choose (α := ℝ) n M
    have h2 : (M : ℝ) / 2 ≤ ((M + 1 - n : ℕ) : ℝ) := by
      have : M ≤ 2 * (M + 1 - n) := by omega
      have hR : (M : ℝ) ≤ (2 * (M + 1 - n) : ℕ) := by exact_mod_cast this
      push_cast at hR
      linarith
    have h3 : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
    have hnfac_pos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc
      ((M : ℝ) / (2 * (n : ℝ))) ^ n = ((M : ℝ) / 2) ^ n / (n : ℝ) ^ n := by
        rw [div_pow, mul_pow, ← div_div, div_pow]
      _ ≤ ((M + 1 - n : ℕ) : ℝ) ^ n / (n ! : ℝ) := by gcongr
      _ ≤ (M.choose n : ℝ) := h1
  have hRHS_sq : (n : ℝ) ^ (n ^ 2) / ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) ≤
      (M.choose n : ℝ) ^ 2 := by
    have h1 : ((M : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ n ≤ (M.choose n : ℝ) ^ 2 := by
      calc
        ((M : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ n = (((M : ℝ) / (2 * (n : ℝ))) ^ 2) ^ n := by
          congr 1
          ring
        _ = (((M : ℝ) / (2 * (n : ℝ))) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
        _ ≤ (M.choose n : ℝ) ^ 2 := by gcongr
    have h2 : (n : ℝ) ^ (n ^ 2) / ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) ≤
        ((M : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ n := by
      have hnum : (((n : ℝ) / (Real.exp 1 * 3)) ^ n) ^ n =
          (n : ℝ) ^ (n ^ 2) / (3 * Real.exp 1) ^ (n ^ 2) := by
        rw [← pow_mul, ← sq, div_pow, mul_comm (Real.exp 1) 3]
      calc
        (n : ℝ) ^ (n ^ 2) / ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n)
            = (((n : ℝ) / (Real.exp 1 * 3)) ^ n) ^ n / (4 * (n : ℝ) ^ 2) ^ n := by
              rw [hnum, div_div]
        _ ≤ ((M : ℝ) ^ 2) ^ n / (4 * (n : ℝ) ^ 2) ^ n := by gcongr
        _ = ((M : ℝ) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ n := (div_pow _ _ _).symm
    exact h2.trans h1
  have hgap :
      ((n : ℝ) ^ 2 + 1) ^ 2 * (6 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n <
        (n : ℝ) ^ (n ^ 2 - 2 * K) := by
    have h6n_le : 6 * n + 12 ≤ n ^ 2 := by nlinarith
    have h2_6n_le : 2 * (6 * n + 12) ≤ n ^ 2 := by nlinarith
    have hcube :
        (((n : ℝ) ^ 2 + 1) ^ 2 * (6 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) ^ 3 <
          ((n : ℝ) ^ (n ^ 2 - 2 * K)) ^ 3 := by
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ n ^ 2)
      have hpoly : ((n : ℝ) ^ 2 + 1) ^ 6 * (4 * (n : ℝ) ^ 2) ^ (3 * n) ≤
          (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (6 * n + 12) := by
        have hp1 : ((n : ℝ) ^ 2 + 1) ^ 6 ≤ 64 * (n : ℝ) ^ 12 := by
          have : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by linarith
          calc ((n : ℝ) ^ 2 + 1) ^ 6 ≤ (2 * (n : ℝ) ^ 2) ^ 6 := by gcongr
            _ = 64 * (n : ℝ) ^ 12 := by ring
        have hp2 : (4 * (n : ℝ) ^ 2) ^ (3 * n) = 64 ^ n * (n : ℝ) ^ (6 * n) := by
          rw [mul_pow, ← pow_mul,
            show (4 : ℝ) ^ (3 * n) = ((4 : ℝ) ^ 3) ^ n by rw [← pow_mul, mul_comm 3 n]]
          norm_num
          congr 1
          ring
        have hp3 : (64 : ℝ) * 64 ^ n ≤ (2 : ℝ) ^ (n ^ 2) := by
          have h12n : 6 * (n + 1) ≤ n ^ 2 := by nlinarith
          calc (64 : ℝ) * 64 ^ n = ((2 : ℝ) ^ 6) ^ (n + 1) := by rw [pow_succ']; norm_num
            _ = (2 : ℝ) ^ (6 * (n + 1)) := by rw [← pow_mul]
            _ ≤ (2 : ℝ) ^ (n ^ 2) := pow_le_pow_right₀ (by norm_num) h12n
        calc
          ((n : ℝ) ^ 2 + 1) ^ 6 * (4 * (n : ℝ) ^ 2) ^ (3 * n)
              = ((n : ℝ) ^ 2 + 1) ^ 6 * (64 ^ n * (n : ℝ) ^ (6 * n)) := by rw [hp2]
          _ ≤ (64 * (n : ℝ) ^ 12) * (64 ^ n * (n : ℝ) ^ (6 * n)) := by gcongr
          _ = (64 * 64 ^ n) * (n : ℝ) ^ (6 * n + 12) := by rw [pow_add]; ring
          _ ≤ (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (6 * n + 12) := by gcongr
      have hsq_exp : ((2 : ℝ) ^ (n ^ 2) * (6 * Real.exp 1) ^ (3 * n ^ 2)) ^ 2 <
          ((n : ℝ) ^ (n ^ 2 - (6 * n + 12))) ^ 2 := by
        have hconst : 2 * (6 * Real.exp 1) ^ 3 < 11664 := by
          have h6e : 6 * Real.exp 1 < 18 := by linarith [Real.exp_one_lt_three]
          have h6e3 : (6 * Real.exp 1) ^ 3 < 18 ^ 3 :=
            pow_lt_pow_left₀ h6e (by positivity) (by norm_num)
          norm_num at h6e3 ⊢
          linarith
        have hconst_sq : (2 * (6 * Real.exp 1) ^ 3) ^ 2 < (n : ℝ) := by
          have hn_const : (136048896 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 136048896 < n)
          have hsq1 : (2 * (6 * Real.exp 1) ^ 3) ^ 2 < 11664 ^ 2 :=
            pow_lt_pow_left₀ hconst (by positivity) (by norm_num)
          norm_num at hsq1
          linarith
        have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
        have hre : (2 : ℝ) ^ (n ^ 2) * (6 * Real.exp 1) ^ (3 * n ^ 2) =
            (2 * (6 * Real.exp 1) ^ 3) ^ (n ^ 2) := by
          rw [pow_mul, ← mul_pow]
        calc
          ((2 : ℝ) ^ (n ^ 2) * (6 * Real.exp 1) ^ (3 * n ^ 2)) ^ 2
              = ((2 * (6 * Real.exp 1) ^ 3) ^ 2) ^ (n ^ 2) := by
                rw [hre, ← pow_mul, mul_comm (n ^ 2) 2, pow_mul]
          _ < (n : ℝ) ^ (n ^ 2) := pow_lt_pow_left₀ hconst_sq (by positivity) (by omega)
          _ ≤ (n : ℝ) ^ (2 * (n ^ 2 - (6 * n + 12))) := by
            refine pow_le_pow_right₀ ?_ (by omega)
            exact_mod_cast (by omega : 1 ≤ n)
          _ = ((n : ℝ) ^ (n ^ 2 - (6 * n + 12))) ^ 2 := by rw [← pow_mul, mul_comm 2]
      have hexp_lt : (2 : ℝ) ^ (n ^ 2) * (6 * Real.exp 1) ^ (3 * n ^ 2) <
          (n : ℝ) ^ (n ^ 2 - (6 * n + 12)) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_exp
      have h3n2K : n ^ 2 ≤ 3 * (n ^ 2 - 2 * K) := by omega
      calc
        (((n : ℝ) ^ 2 + 1) ^ 2 * (6 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) ^ 3
            = (((n : ℝ) ^ 2 + 1) ^ 6 * (4 * (n : ℝ) ^ 2) ^ (3 * n)) *
                (6 * Real.exp 1) ^ (3 * n ^ 2) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              ring_nf
        _ ≤ ((2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (6 * n + 12)) * (6 * Real.exp 1) ^ (3 * n ^ 2) := by
          gcongr
        _ = ((2 : ℝ) ^ (n ^ 2) * (6 * Real.exp 1) ^ (3 * n ^ 2)) * (n : ℝ) ^ (6 * n + 12) := by
          ring
        _ < (n : ℝ) ^ (n ^ 2 - (6 * n + 12)) * (n : ℝ) ^ (6 * n + 12) := by gcongr
        _ = (n : ℝ) ^ (n ^ 2) := by rw [← pow_add, Nat.sub_add_cancel h6n_le]
        _ ≤ (n : ℝ) ^ (3 * (n ^ 2 - 2 * K)) := by
          refine pow_le_pow_right₀ ?_ h3n2K
          exact_mod_cast (by omega : 1 ≤ n)
        _ = ((n : ℝ) ^ (n ^ 2 - 2 * K)) ^ 3 := by rw [← pow_mul, mul_comm 3]
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
  have hH_lt_sq : (H : ℝ) ^ 2 < (M.choose n : ℝ) ^ 2 := by
    have h2K_le : 2 * K ≤ n ^ 2 := by omega
    have h6e_pow : (6 * Real.exp 1) ^ (n ^ 2) = (2 : ℝ) ^ (n ^ 2) * (3 * Real.exp 1) ^ (n ^ 2) := by
      rw [← mul_pow]
      congr 1
      ring
    have hmul_lt : ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (2 * K) *
        ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) < (n : ℝ) ^ (n ^ 2) := by
      calc
        ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (2 * K) *
            ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n)
            = (((n : ℝ) ^ 2 + 1) ^ 2 * (6 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) *
                (n : ℝ) ^ (2 * K) := by
              rw [h6e_pow]
              ring
        _ < (n : ℝ) ^ (n ^ 2 - 2 * K) * (n : ℝ) ^ (2 * K) := by gcongr
        _ = (n : ℝ) ^ (n ^ 2) := by rw [← pow_add, Nat.sub_add_cancel h2K_le]
    have hden_pos : 0 < (3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n := by positivity
    have hlt_mid : ((n : ℝ) ^ 2 + 1) ^ 2 * (2 : ℝ) ^ (n ^ 2) * (n : ℝ) ^ (2 * K) <
        (n : ℝ) ^ (n ^ 2) / ((3 * Real.exp 1) ^ (n ^ 2) * (4 * (n : ℝ) ^ 2) ^ n) :=
      (lt_div_iff₀ hden_pos).mpr hmul_lt
    exact (hH_sq.trans_lt hlt_mid).trans_le hRHS_sq
  exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hH_lt_sq

end SourceErrata

end Papers.arxiv_2402_16984
