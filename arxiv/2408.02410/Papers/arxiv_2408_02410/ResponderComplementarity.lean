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

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Papers.arxiv_2408_02410.ClassicalAndZero

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# General $(K, L)$ Responders' Weight Function, Asymmetric Continuum, and Complementarity

Formalization of Section "$K$ Proposers and $L$ Responders — Responders' Strategy"
(`arXiv:2408.02410v1`, `main.tex` lines 250–305) and SI Lemmas 1–2 (`supplementary.tex` lines
163–210):
- SI Lemma 1 showing $f(x) = (1 - (1 - x)^L)/x$ ($f(0) = L$) is continuous, positive, and
  strictly decreasing on $[0, 1]$, and bridging $L \cdot W_{l,i}(p, \dots, p) = f(p_i)$;
- positive definiteness of constant-plus-positive-diagonal matrices (SI Lemma 2);
- continuum of asymmetric responder Nash equilibria for $K = 3, L = 2$ under identical offers;
- existence and uniqueness of the responder complementarity equilibrium $p^*$ (`main.tex`
  eqs. (10)–(11)) via the strictly increasing root function $h(p_K)$.

## Main declarations

- `Papers.arxiv_2408_02410.symmWeightFn`,
  `Papers.arxiv_2408_02410.symmWeightFn_eq_sum_range`,
  `Papers.arxiv_2408_02410.symmWeightFn_strictAntiOn`,
  `Papers.arxiv_2408_02410.responderWeight_const_eq`: SI Lemma 1 and symmetric weight bridge.
- `Papers.arxiv_2408_02410.posDef_constAddDiag`: SI Lemma 2 positive definiteness.
- `Papers.arxiv_2408_02410.threeByTwo_identicalOffers_nash_continuum`: $K = 3, L = 2$ asymmetric
  Nash equilibrium continuum.
- `Papers.arxiv_2408_02410.IsResponderESSProfile`,
  `Papers.arxiv_2408_02410.clampedInvSymmWeight`,
  `Papers.arxiv_2408_02410.responderESSSumFn`,
  `Papers.arxiv_2408_02410.existsUnique_isResponderESSProfile`: existence and uniqueness of the
  complementarity equilibrium $p^*$ via $h(p_K)$.

## Source correspondence

Anchored to `main.tex` (`\label{sec:generalPR}`, lines 250–305)
and `supplementary.tex` (`\label{app:subs_ess_general}`, lines 163–210).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Symmetric Responder Weight Function $f(x)$ (SI Lemma 1) and SI Lemma 2 -/

section SymmetricWeightFunction

/-- The symmetric responder weight function $f(x) = (1 - (1 - x)^L)/x$ with $f(0) = L$
(`main.tex` line 281, `supplementary.tex` Lemma 1). -/
noncomputable def symmWeightFn (L : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then (L : ℝ) else (1 - (1 - x) ^ L) / x

/-- Definitional equality for `symmWeightFn`. -/
theorem symmWeightFn_def (L : ℕ) (x : ℝ) :
    symmWeightFn L x = if x = 0 then (L : ℝ) else (1 - (1 - x) ^ L) / x := rfl

/-- Polynomial expansion $f(x) = \sum_{j=0}^{L-1} (1 - x)^j$ valid for all $x \in \mathbb{R}$. -/
theorem symmWeightFn_eq_sum_range (L : ℕ) (x : ℝ) :
    symmWeightFn L x = ∑ j ∈ Finset.range L, (1 - x) ^ j := by
  by_cases hx : x = 0
  · subst hx; simp [symmWeightFn_def]
  · simp only [symmWeightFn_def, hx, ↓reduceIte]
    rw [div_eq_iff hx]
    induction L with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ← ih, pow_succ]
      ring

/-- Continuity of `symmWeightFn L` on all of $\mathbb{R}$ (SI Lemma 1). -/
theorem continuous_symmWeightFn (L : ℕ) : Continuous (symmWeightFn L) := by
  have hfun : symmWeightFn L = fun x ↦ ∑ j ∈ Finset.range L, (1 - x) ^ j :=
    funext (symmWeightFn_eq_sum_range L)
  rw [hfun]
  refine Finset.induction_on (Finset.range L) (by simpa using continuous_const) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact ((continuous_const.sub continuous_id).pow a).add ih

/-- Endpoint value $f(0) = L$. -/
@[simp]
theorem symmWeightFn_zero (L : ℕ) : symmWeightFn L 0 = (L : ℝ) := by
  simp [symmWeightFn_def]

/-- Endpoint value $f(1) = 1$ for $1 \le L$. -/
@[simp]
theorem symmWeightFn_one {L : ℕ} (hL : 1 ≤ L) : symmWeightFn L 1 = 1 := by
  simp only [symmWeightFn_def, one_ne_zero, ↓reduceIte, sub_self, zero_pow (by omega : L ≠ 0),
    sub_zero, div_one]

/-- **SI Lemma 1**: for $L \ge 2$, `symmWeightFn L` is strictly
decreasing on $[0, 1]$. -/
theorem symmWeightFn_strictAntiOn {L : ℕ} (hL : 2 ≤ L) :
    StrictAntiOn (symmWeightFn L) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [symmWeightFn_eq_sum_range, symmWeightFn_eq_sum_range]
  have h1y_nn : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1x_lt : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  have hle : ∀ j ∈ Finset.range L, (1 - y) ^ j ≤ (1 - x) ^ j := fun j _ ↦
    pow_le_pow_left₀ h1y_nn h1x_lt.le j
  have h1_mem : 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have h1_lt : (1 - y) ^ 1 < (1 - x) ^ 1 := by simpa using h1x_lt
  exact Finset.sum_lt_sum hle ⟨1, h1_mem, h1_lt⟩

/-- Bounds $1 \le f(x) \le L$ and strict positivity $0 < f(x)$ on $[0, 1]$ for $L \ge 2$
(SI Lemma 1). -/
theorem symmWeightFn_bounds {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    1 ≤ symmWeightFn L x ∧ symmWeightFn L x ≤ (L : ℝ) ∧ 0 < symmWeightFn L x := by
  have hanti := symmWeightFn_strictAntiOn hL
  have hL1 : 1 ≤ L := Nat.le_of_succ_le hL
  have hlo : 1 ≤ symmWeightFn L x := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [symmWeightFn_one hL1]
    · rw [← symmWeightFn_one hL1]
      exact (hanti hx ⟨zero_le_one, le_rfl⟩ hlt).le
  have hhi : symmWeightFn L x ≤ (L : ℝ) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rw [symmWeightFn_zero]
    · rw [← symmWeightFn_zero]
      exact (hanti ⟨le_rfl, zero_le_one⟩ hx hgt).le
  exact ⟨hlo, hhi, zero_lt_one.trans_le hlo⟩

private lemma succ_mul_choose_nat (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      linarith

private lemma binomial_inv_weighted_sum (n : ℕ) (x : ℝ) :
    ((n + 1 : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (1 / ((k : ℝ) + 1)) * x ^ k * (1 - x) ^ (n - k) =
      symmWeightFn (n + 1) x := by
  by_cases hx : x = 0
  · subst hx
    rw [symmWeightFn_zero, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [zero_pow hk0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim
  · simp only [symmWeightFn_def, hx, ↓reduceIte]
    rw [eq_div_iff hx]
    have hbin := add_pow x (1 - x) (n + 1)
    rw [add_sub_cancel, one_pow, Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hbin
    have h1x : 1 - (1 - x) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n + 1 - (k + 1)) := by
      have hcomm :
          (∑ k ∈ Finset.range (n + 1),
            x ^ (k + 1) * (1 - x) ^ (n + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1) : ℝ)) =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n + 1 - (k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hterm :
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n + 1 - (k + 1))) =
        x * ((n + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (1 / ((k : ℝ) + 1)) * x ^ k * (1 - x) ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hchoose : ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) =
          (Nat.choose (n + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast succ_mul_choose_nat n k
      have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      rw [hsub, pow_succ']
      calc
        (Nat.choose (n + 1) (k + 1) : ℝ) * (x * x ^ k) * (1 - x) ^ (n - k)
          = x * ((Nat.choose (n + 1) (k + 1) : ℝ) * ((k : ℝ) + 1)) *
              (1 / ((k : ℝ) + 1)) * x ^ k * (1 - x) ^ (n - k) := by
              field_simp [hk1]
        _ = x * (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) *
              (1 / ((k : ℝ) + 1)) * x ^ k * (1 - x) ^ (n - k) := by rw [hchoose]
        _ = x * ((n + 1 : ℕ) : ℝ) *
              ((Nat.choose n k : ℝ) * (1 / ((k : ℝ) + 1)) * x ^ k * (1 - x) ^ (n - k)) := by
              ring
    rw [h1x, hterm]
    ring

/-- **Symmetric responder weight bridge (`main.tex` eq. (9), `supplementary.tex` System S)**:
when all responders play the same strategy $p : \mathrm{Fin}\,K \to \mathbb{R}$,
$L \cdot W_{l,i}(p, \dots, p) = f(p_i)$ for every $l \in \mathrm{Fin}\,L$ and
$i \in \mathrm{Fin}\,K$. -/
theorem responderWeight_const_eq {K L : ℕ} (p : Fin K → ℝ) (l : Fin L) (i : Fin K) :
    (L : ℝ) * responderWeight (fun _ : Fin L ↦ p) l i = symmWeightFn L (p i) := by
  cases L with
  | zero => exact Fin.elim0 l
  | succ n =>
    have herase_card : (Finset.univ.erase l).card = n := by
      have h := Finset.card_erase_add_one (Finset.mem_univ l)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [← binomial_inv_weighted_sum n (p i)]
    congr 1
    rw [responderWeight_def]
    have hmaps : ∀ S ∈ (Finset.univ.erase l).powerset, S.card ∈ Finset.range (n + 1) :=
      fun S hS ↦ by
        rw [Finset.mem_range]
        have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
        omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : ((Finset.univ.erase l).powerset.filter fun S ↦ S.card = k) =
        (Finset.univ.erase l).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hfilt]
    have hconst : ∀ S ∈ (Finset.univ.erase l).powersetCard k,
        (1 / ((S.card : ℝ) + 1)) * (∏ _m ∈ S, p i) *
          (∏ _m ∈ (Finset.univ.erase l) \ S, (1 - p i)) =
        (1 / ((k : ℝ) + 1)) * p i ^ k * (1 - p i) ^ (n - k) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.prod_const, Finset.prod_const, hS.2, Finset.card_sdiff_of_subset hS.1,
        herase_card, hS.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, herase_card,
      nsmul_eq_mul]
    ring

/-- **SI Lemma 2**: any symmetric $K \times K$ matrix with
off-diagonal entries $C > 0$ and diagonal entries $C + \varepsilon_i$ ($\varepsilon_i > 0$) is
positive definite. -/
theorem posDef_constAddDiag {K : ℕ} {C : ℝ} {ε : Fin K → ℝ} (hC : 0 < C)
    (hε : ∀ i : Fin K, 0 < ε i) : (GameTheory.constAddDiagMatrix C ε).PosDef :=
  GameTheory.posDef_constAddDiagMatrix hC hε

end SymmetricWeightFunction

/-! ### 2. Asymmetric Responder Nash Continuum for $K = 3, L = 2$ -/

section AsymmetricExample

/-- **Continuum of asymmetric responder Nash equilibria for $K = 3$ proposers and $L = 2$
responders (`main.tex` line 266)**: when all three proposers make the same positive offer
$s \in (0, 1]$, both the symmetric profile $(1/3, 1/3, 1/3)$ and the continuum of asymmetric
profiles $(1, 0, 0), (0, x, 1 - x)$ ($x \in [0, 1]$) are responder subgame Nash equilibria. -/
theorem threeByTwo_identicalOffers_nash_continuum {s : ℝ} (hs0 : 0 < s) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsResponderSubgameNash (fun _ : Fin 3 ↦ s) (fun _ : Fin 2 ↦ fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      IsResponderSubgameNash (fun _ : Fin 3 ↦ s) ![![1, 0, 0], ![0, x, 1 - x]] := by
  have hs_nn : 0 ≤ s := hs0.le
  have hsymm_mem : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∈ simplexSet 3 := by
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Fin.sum_univ_three]; norm_num
  have h0_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ simplexSet 3 := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Fin.sum_univ_three]; norm_num
  have hx_mem : (![0, x, 1 - x] : Fin 3 → ℝ) ∈ simplexSet 3 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [hx0, sub_nonneg.mpr hx1], ?_⟩
    rw [Fin.sum_univ_three]; simp
  have hw_eval (q : Fin 3 → ℝ) (l : Fin 2) (i : Fin 3) :
      responderWeight (fun _ : Fin 2 ↦ q) l i = 1 - q i / 2 := by
    have h := responderWeight_const_eq q l i
    rw [symmWeightFn_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_ofNat, pow_zero, pow_one] at h
    linarith
  refine ⟨isResponderSubgameNash_iff.mpr ⟨fun _ ↦ hsymm_mem, fun l q hq ↦ ?_⟩,
    isResponderSubgameNash_iff.mpr ⟨fun l ↦ by fin_cases l <;> assumption, fun l q hq ↦ ?_⟩⟩
  · rw [responderPayoff_update_self, responderPayoff_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hw_eval]
    have hq_sum : q 0 + q 1 + q 2 = 1 := by simpa only [Fin.sum_univ_three] using hq.2
    have hconst :
        s * (1 - 1 / 3 / 2) * q 0 + s * (1 - 1 / 3 / 2) * q 1 + s * (1 - 1 / 3 / 2) * q 2 =
          s * (1 - 1 / 3 / 2) * (q 0 + q 1 + q 2) := by ring
    rw [hconst, hq_sum]
    ring_nf; exact le_rfl
  · have h_erase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
      ext k; fin_cases k <;> simp
    have h_erase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
      ext k; fin_cases k <;> simp
    have hpow0 : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    have hpow1 : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
    have hw_pair (a b : Fin 3 → ℝ) (i : Fin 3) :
        responderWeight (![a, b] : Fin 2 → Fin 3 → ℝ) 0 i = 1 - b i / 2 ∧
        responderWeight (![a, b] : Fin 2 → Fin 3 → ℝ) 1 i = 1 - a i / 2 := by
      constructor
      · rw [responderWeight_def, h_erase0, hpow0,
          Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {1})]
        simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty,
          Finset.sdiff_empty, Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero,
          Finset.card_singleton, Nat.cast_one, Finset.sdiff_self]
        ring
      · rw [responderWeight_def, h_erase1, hpow1,
          Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
        simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.prod_empty,
          Finset.sdiff_empty, Finset.prod_singleton, Matrix.cons_val_zero, Finset.card_singleton,
          Nat.cast_one, Finset.sdiff_self]
        ring
    have hq0 : 0 ≤ q 0 := hq.1 0
    have hq1 : 0 ≤ q 1 := hq.1 1
    have hq2 : 0 ≤ q 2 := hq.1 2
    have hq_sum : q 0 + q 1 + q 2 = 1 := by simpa only [Fin.sum_univ_three] using hq.2
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [responderPayoff_update_self, responderPayoff_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [(hw_pair _ _ _).1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h0 : s * (1 - 0 / 2) * 1 + s * (1 - x / 2) * 0 + s * (1 - (1 - x) / 2) * 0 = s := by
        ring
      rw [h0]
      have h1_nn : 0 ≤ s * (x / 2) * q 1 := by positivity
      have h2_nn : 0 ≤ s * ((1 - x) / 2) * q 2 := by
        have hx1_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        positivity
      nlinarith
    · rw [responderPayoff_update_self, responderPayoff_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [(hw_pair _ _ _).2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 : s * (1 - 1 / 2) * 0 + s * (1 - 0 / 2) * x + s * (1 - 0 / 2) * (1 - x) = s := by
        ring
      rw [h1]
      have h0_nn : 0 ≤ s * (1 / 2) * q 0 := by positivity
      nlinarith

end AsymmetricExample

/-! ### 3. Existence and Uniqueness of the Complementarity Equilibrium $p^*$ (`eq:eq_rules`) -/

section ResponderESSExistence

/-- Complementarity equilibrium condition (`main.tex` eq. (10), `supplementary.tex` eq. (19))
for symmetric responder strategies $p \in \mathrm{simplexSet}\,K$ under sorted offers
$s_0 \le s_1 \le \dots \le s_{K-1}$ with $s_{K-1} > 0$: $p_{K-1} > 0$ and for every $i < K - 1$,
either $p_i = 0$ and $s_i f(p_i) \le s_{K-1} f(p_{K-1})$, or $p_i > 0$ and
$s_i f(p_i) = s_{K-1} f(p_{K-1})$. -/
def IsResponderESSProfile (K L : ℕ) (s p : Fin K → ℝ) : Prop :=
  p ∈ simplexSet K ∧
    (∀ hK : 1 ≤ K, 0 < p ⟨K - 1, by omega⟩) ∧
    ∀ (hK : 1 ≤ K) (i : Fin K), i.1 < K - 1 →
      (p i = 0 ∧
        s i * symmWeightFn L (p i) ≤ s ⟨K - 1, by omega⟩ * symmWeightFn L (p ⟨K - 1, by omega⟩)) ∨
      (0 < p i ∧
        s i * symmWeightFn L (p i) = s ⟨K - 1, by omega⟩ * symmWeightFn L (p ⟨K - 1, by omega⟩))

/-- Existence and uniqueness of the inverse $f_L^{-1}(y) \in [0, 1]$ for $y \in [1, L]$. -/
theorem existsUnique_symmWeightFn_inv {L : ℕ} (hL : 2 ≤ L) {y : ℝ}
    (hy1 : 1 ≤ y) (hyL : y ≤ (L : ℝ)) :
    ∃! x : ℝ, x ∈ Set.Icc 0 1 ∧ symmWeightFn L x = y := by
  have hcont : ContinuousOn (symmWeightFn L) (Set.Icc 0 1) :=
    (continuous_symmWeightFn L).continuousOn
  have h0 : symmWeightFn L 0 = (L : ℝ) := symmWeightFn_zero L
  have h1 : symmWeightFn L 1 = 1 := symmWeightFn_one (by omega)
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont
    ⟨h1 ▸ hy1, h0 ▸ hyL⟩
  refine ⟨x, ⟨hx_mem, hx_eq⟩, fun x' ⟨hx'_mem, hx'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hx'_eq.trans hx_eq.symm)
      (symmWeightFn_strictAntiOn hL hx'_mem hx_mem hlt).ne.symm
  · exact absurd (hx_eq.trans hx'_eq.symm)
      (symmWeightFn_strictAntiOn hL hx_mem hx'_mem hgt).ne.symm

/-- Clamped inverse $f_0^{-1} : \mathbb{R} \to [0, 1]$ (`main.tex` eq. (11)): equals $f^{-1}(y)$
for $y \in [1, L]$, $0$ for $y \ge L$, and $1$ for $y \le 1$. -/
noncomputable def clampedInvSymmWeight (L : ℕ) (y : ℝ) : ℝ :=
  if h : 2 ≤ L ∧ 1 ≤ y ∧ y ≤ (L : ℝ) then
    Classical.choose (existsUnique_symmWeightFn_inv h.1 h.2.1 h.2.2)
  else if (L : ℝ) < y then 0 else 1

/-- Range and right-inverse specification of `clampedInvSymmWeight L` on `[1, L]`. -/
theorem clampedInvSymmWeight_spec {L : ℕ} (hL : 2 ≤ L) {y : ℝ}
    (hy1 : 1 ≤ y) (hyL : y ≤ (L : ℝ)) :
    clampedInvSymmWeight L y ∈ Set.Icc 0 1 ∧ symmWeightFn L (clampedInvSymmWeight L y) = y := by
  have h : 2 ≤ L ∧ 1 ≤ y ∧ y ≤ (L : ℝ) := ⟨hL, hy1, hyL⟩
  simp only [clampedInvSymmWeight, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_symmWeightFn_inv hL hy1 hyL)).1

/-- Left-inverse identity `clampedInvSymmWeight L (symmWeightFn L x) = x` on `[0, 1]`. -/
theorem clampedInvSymmWeight_symmWeightFn {L : ℕ} (hL : 2 ≤ L) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    clampedInvSymmWeight L (symmWeightFn L x) = x := by
  have hb := symmWeightFn_bounds hL hx
  exact (existsUnique_symmWeightFn_inv hL hb.1 hb.2.1).unique
    (clampedInvSymmWeight_spec hL hb.1 hb.2.1) ⟨hx, rfl⟩

/-- Upper clamping `clampedInvSymmWeight L y = 0` for `L ≤ y`. -/
theorem clampedInvSymmWeight_eq_zero_of_ge {L : ℕ} (hL : 2 ≤ L) {y : ℝ}
    (hyL : (L : ℝ) ≤ y) : clampedInvSymmWeight L y = 0 := by
  rcases eq_or_lt_of_le hyL with rfl | hgt
  · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    obtain ⟨hmem, heq⟩ := clampedInvSymmWeight_spec hL hL1 le_rfl
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 ∧ symmWeightFn L 0 = (L : ℝ) :=
      ⟨⟨le_rfl, zero_le_one⟩, symmWeightFn_zero L⟩
    exact (existsUnique_symmWeightFn_inv hL hL1 le_rfl).unique ⟨hmem, heq⟩ h0
  · have hnot : ¬ (2 ≤ L ∧ 1 ≤ y ∧ y ≤ (L : ℝ)) := fun h ↦ not_lt_of_ge h.2.2 hgt
    simp only [clampedInvSymmWeight, hnot, ↓reduceDIte, hgt, ↓reduceIte]

/-- Non-negativity of `clampedInvSymmWeight L y` for `1 ≤ y`. -/
theorem clampedInvSymmWeight_nonneg {L : ℕ} (hL : 2 ≤ L) {y : ℝ} (hy1 : 1 ≤ y) :
    0 ≤ clampedInvSymmWeight L y := by
  by_cases hyL : y ≤ (L : ℝ)
  · exact (clampedInvSymmWeight_spec hL hy1 hyL).1.1
  · rw [clampedInvSymmWeight_eq_zero_of_ge hL (not_le.mp hyL).le]

/-- Weak monotonicity (`AntitoneOn`) of `clampedInvSymmWeight L` on `[1, ∞)`. -/
theorem clampedInvSymmWeight_antitoneOn {L : ℕ} (hL : 2 ≤ L) :
    AntitoneOn (clampedInvSymmWeight L) (Set.Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_cases hy₂L : (L : ℝ) ≤ y₂
  · rw [clampedInvSymmWeight_eq_zero_of_ge hL hy₂L]
    exact clampedInvSymmWeight_nonneg hL hy₁
  · have hy₂_lt : y₂ < (L : ℝ) := not_le.mp hy₂L
    have hy₁_lt : y₁ < (L : ℝ) := hle.trans_lt hy₂_lt
    obtain ⟨hm₁, he₁⟩ := clampedInvSymmWeight_spec hL hy₁ hy₁_lt.le
    obtain ⟨hm₂, he₂⟩ := clampedInvSymmWeight_spec hL hy₂ hy₂_lt.le
    by_contra hnot
    have hlt : clampedInvSymmWeight L y₁ < clampedInvSymmWeight L y₂ := not_le.mp hnot
    have hgt := symmWeightFn_strictAntiOn hL hm₁ hm₂ hlt
    linarith

/-- Strict monotonicity (`StrictAntiOn`) of `clampedInvSymmWeight L` on `[1, L]`. -/
theorem clampedInvSymmWeight_strictAntiOn {L : ℕ} (hL : 2 ≤ L) :
    StrictAntiOn (clampedInvSymmWeight L) (Set.Icc 1 (L : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨_, he₁⟩ := clampedInvSymmWeight_spec hL hy₁.1 hy₁.2
  obtain ⟨_, he₂⟩ := clampedInvSymmWeight_spec hL hy₂.1 hy₂.2
  refine lt_of_le_of_ne (clampedInvSymmWeight_antitoneOn hL hy₁.1 hy₂.1 hlt.le) fun heq ↦ ?_
  have hval := congrArg (symmWeightFn L) heq
  rw [he₁, he₂] at hval
  exact hlt.ne hval.symm

private lemma clampedInvSymmWeight_continuousOn_Icc {L : ℕ} (hL : 2 ≤ L) :
    ContinuousOn (clampedInvSymmWeight L) (Set.Icc 1 (L : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨hx_mem, hx_eq⟩ := clampedInvSymmWeight_spec hL hy.1 hy.2
  set x := clampedInvSymmWeight L y
  let a := max 0 (x - ε / 2)
  let b := min 1 (x + ε / 2)
  have ha_mem : a ∈ Set.Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx_mem.2])⟩
  have hb_mem : b ∈ Set.Icc 0 1 :=
    ⟨le_min (by linarith [hx_mem.1]) (by linarith [hx_mem.1]), min_le_left _ _⟩
  have ha_le_x : a ≤ x := max_le hx_mem.1 (by linarith)
  have hx_le_b : x ≤ b := le_min hx_mem.2 (by linarith)
  have hfa_ge : y ≤ symmWeightFn L a := by
    rcases eq_or_lt_of_le ha_le_x with hax | hax
    · rw [hax, hx_eq]
    · rw [← hx_eq]; exact (symmWeightFn_strictAntiOn hL ha_mem hx_mem hax).le
  have hfb_le : symmWeightFn L b ≤ y := by
    rcases eq_or_lt_of_le hx_le_b with hxb | hxb
    · rw [← hxb, hx_eq]
    · rw [← hx_eq]; exact (symmWeightFn_strictAntiOn hL hx_mem hb_mem hxb).le
  let δ₁ := if x = 0 then (1 : ℝ) else symmWeightFn L a - y
  let δ₂ := if x = 1 then (1 : ℝ) else y - symmWeightFn L b
  have hδ₁ : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with hx0
    · exact zero_lt_one
    · have hax : a < x := max_lt (lt_of_le_of_ne hx_mem.1 (Ne.symm hx0)) (by linarith)
      rw [← hx_eq]; exact sub_pos.mpr (symmWeightFn_strictAntiOn hL ha_mem hx_mem hax)
  have hδ₂ : 0 < δ₂ := by
    dsimp only [δ₂]; split_ifs with hx1
    · exact zero_lt_one
    · have hxb : x < b := lt_min (lt_of_le_of_ne hx_mem.2 hx1) (by linarith)
      rw [← hx_eq]; exact sub_pos.mpr (symmWeightFn_strictAntiOn hL hx_mem hb_mem hxb)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y' hy' hdist ↦ ?_⟩
  obtain ⟨hx'_mem, hx'_eq⟩ := clampedInvSymmWeight_spec hL hy'.1 hy'.2
  set x' := clampedInvSymmWeight L y'
  rw [Real.dist_eq] at hdist ⊢
  have ha_le_x' : a ≤ x' := by
    by_cases hx0 : x = 0
    · have h1 : 0 - ε / 2 ≤ x' := by linarith [hx'_mem.1]
      simp only [a, hx0]
      exact max_le hx'_mem.1 h1
    · have hδ₁_eq : δ₁ = symmWeightFn L a - y := ite_eq_right_iff.mpr fun h ↦ absurd h hx0
      have hy'_lt : y' < symmWeightFn L a := by
        have h1 := (abs_lt.mp hdist).2
        have h2 := min_le_left δ₁ δ₂
        linarith
      by_contra hlt
      exact not_lt_of_ge (symmWeightFn_strictAntiOn hL hx'_mem ha_mem (not_le.mp hlt)).le
        (hx'_eq ▸ hy'_lt)
  have hx'_le_b : x' ≤ b := by
    by_cases hx1 : x = 1
    · have h2 : x' ≤ 1 + ε / 2 := by linarith [hx'_mem.2]
      simp only [b, hx1]
      exact le_min hx'_mem.2 h2
    · have hδ₂_eq : δ₂ = y - symmWeightFn L b := ite_eq_right_iff.mpr fun h ↦ absurd h hx1
      have hy'_gt : symmWeightFn L b < y' := by
        have h1 := (abs_lt.mp hdist).1
        have h2 := min_le_right δ₁ δ₂
        linarith
      by_contra hlt
      exact not_lt_of_ge (symmWeightFn_strictAntiOn hL hb_mem hx'_mem (not_le.mp hlt)).le
        (hx'_eq ▸ hy'_gt)
  have ha_bound : x - ε / 2 ≤ a := le_max_right _ _
  have hb_bound : b ≤ x + ε / 2 := min_le_right _ _
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `clampedInvSymmWeight L` on `[1, ∞)` for `L ≥ 2`. -/
theorem clampedInvSymmWeight_continuousOn {L : ℕ} (hL : 2 ≤ L) :
    ContinuousOn (clampedInvSymmWeight L) (Set.Ici 1) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have h_left := clampedInvSymmWeight_continuousOn_Icc hL
  have h_right : ContinuousOn (clampedInvSymmWeight L) (Set.Ici (L : ℝ)) :=
    continuousOn_const.congr fun y hy ↦ clampedInvSymmWeight_eq_zero_of_ge hL hy
  have hunion : Set.Icc (1 : ℝ) (L : ℝ) ∪ Set.Ici (L : ℝ) = Set.Ici 1 :=
    Set.Icc_union_Ici_eq_Ici hL1
  rw [← hunion]
  exact h_left.union_of_isClosed h_right isClosed_Icc isClosed_Ici

/-- Auxiliary strictly increasing root function $h(p_K)$ (`main.tex` eq. (11)) whose unique root
$h(p_K^*) = 1$ determines the responder ESS strategy. -/
noncomputable def responderESSSumFn (K L : ℕ) (s : Fin K → ℝ) (t : ℝ) : ℝ :=
  t + ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < K - 1),
    if hK : 1 ≤ K then
      if s i = 0 then 0
      else clampedInvSymmWeight L ((s ⟨K - 1, by omega⟩ / s i) * symmWeightFn L t)
    else 0

/-- **Existence and uniqueness of the responder ESS profile $p^*$ (`main.tex` eqs. (10)–(11))**:
for $K \ge 2$, $L \ge 2$, and sorted offers $0 \le s_0 \le s_1 \le \dots \le s_{K-1}$ with
$s_{K-1} > 0$, there exists a unique $p \in \mathrm{simplexSet}\,K$ satisfying
`IsResponderESSProfile K L s p`; moreover $p_{K-1} = 1$ iff $s_{K-1} \ge L \cdot s_{K-2}$. -/
theorem existsUnique_isResponderESSProfile {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs0 : 0 ≤ s ⟨0, by omega⟩) (hmono : Monotone s)
    (hsK : 0 < s ⟨K - 1, by omega⟩) :
    (∃! p : Fin K → ℝ, IsResponderESSProfile K L s p) ∧
      ∀ p : Fin K → ℝ, IsResponderESSProfile K L s p →
        (p ⟨K - 1, by omega⟩ = 1 ↔ (L : ℝ) * s ⟨K - 2, by omega⟩ ≤ s ⟨K - 1, by omega⟩) := by
  have hK1 : 1 ≤ K := by omega
  set iK : Fin K := ⟨K - 1, by omega⟩
  set iK2 : Fin K := ⟨K - 2, by omega⟩
  set I := Finset.univ.filter (fun i : Fin K ↦ i.1 < K - 1)
  have hsi_nonneg : ∀ i : Fin K, 0 ≤ s i := fun i ↦ hs0.trans (hmono (Nat.zero_le i.1))
  have hsi_le : ∀ i : Fin K, s i ≤ s iK := fun i ↦ hmono (Nat.le_sub_one_of_lt i.isLt)
  have harg_ge_one : ∀ i ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1, s i ≠ 0 →
      1 ≤ (s iK / s i) * symmWeightFn L t := by
    intro i _ t ht hsi0
    have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
    have hratio : 1 ≤ s iK / s i := (one_le_div hsi_pos).mpr (hsi_le i)
    have hf1 : 1 ≤ symmWeightFn L t := (symmWeightFn_bounds hL ht).1
    nlinarith
  have hh_zero : responderESSSumFn K L s 0 = 0 := by
    simp only [responderESSSumFn, hK1, ↓reduceDIte, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hsi0
    · rfl
    · have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
      rw [symmWeightFn_zero]
      apply clampedInvSymmWeight_eq_zero_of_ge hL
      have hratio : 1 ≤ s iK / s i := (one_le_div hsi_pos).mpr (hsi_le i)
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      nlinarith
  have hh_one_ge : 1 ≤ responderESSSumFn K L s 1 := by
    simp only [responderESSSumFn, hK1, ↓reduceDIte, le_add_iff_nonneg_right]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    split_ifs with hsi0
    · exact le_rfl
    · exact clampedInvSymmWeight_nonneg hL (harg_ge_one i hi 1 ⟨zero_le_one, le_rfl⟩ hsi0)
  have hh_strictMono : StrictMonoOn (responderESSSumFn K L s) (Set.Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    simp only [responderESSSumFn, hK1, ↓reduceDIte]
    refine add_lt_add_of_lt_of_le hlt (Finset.sum_le_sum fun i hi ↦ ?_)
    split_ifs with hsi0
    · exact le_rfl
    · have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
      have hf_lt : symmWeightFn L t₂ < symmWeightFn L t₁ :=
        symmWeightFn_strictAntiOn hL ht₁ ht₂ hlt
      have harg_le : (s iK / s i) * symmWeightFn L t₂ ≤ (s iK / s i) * symmWeightFn L t₁ :=
        mul_le_mul_of_nonneg_left hf_lt.le (div_nonneg hsK.le hsi_pos.le)
      exact clampedInvSymmWeight_antitoneOn hL
        (harg_ge_one i hi t₂ ht₂ hsi0) (harg_ge_one i hi t₁ ht₁ hsi0) harg_le
  have hh_cont : ContinuousOn (responderESSSumFn K L s) (Set.Icc 0 1) := by
    have hfun : ∀ t, responderESSSumFn K L s t =
        t + ∑ i ∈ I, if s i = 0 then 0 else
          clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L t) := fun t ↦ by
      simp [responderESSSumFn, hK1, I, iK]
    have hterm_cont : ∀ i ∈ I, ContinuousOn
        (fun t ↦ if s i = 0 then 0 else
          clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L t)) (Set.Icc 0 1) := by
      intro i hiI
      by_cases hsi0 : s i = 0
      · simp only [hsi0, ↓reduceIte]; exact continuousOn_const
      · simp only [hsi0, ↓reduceIte]
        refine (clampedInvSymmWeight_continuousOn hL).comp ?_
          (fun t ht ↦ harg_ge_one i hiI t ht hsi0)
        exact continuousOn_const.mul (continuous_symmWeightFn L).continuousOn
    rw [show responderESSSumFn K L s = _ from funext hfun]
    refine continuousOn_id.add ?_
    revert hterm_cont
    refine Finset.induction_on I (fun _ ↦ by simp [continuousOn_const])
      (fun i S hiS ih hterm ↦ ?_)
    simp_rw [Finset.sum_insert hiS]
    exact (hterm i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hh_cont ⟨by linarith [hh_zero], hh_one_ge⟩
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with rfl | hpos
    · linarith [hh_zero, htStar_eq]
    · exact hpos
  let pStar : Fin K → ℝ := fun i ↦
    if i.1 < K - 1 then
      if s i = 0 then 0 else clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L tStar)
    else tStar
  have hpStar_mem : pStar ∈ simplexSet K := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [pStar]; split_ifs with hi hsi0
      · exact le_rfl
      · exact clampedInvSymmWeight_nonneg hL
          (harg_ge_one i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) tStar htStar_mem hsi0)
      · exact htStar_mem.1
    · have hiK_not : iK ∉ I := by simp [I, iK]
      have huniv : Finset.univ = insert iK I := by
        ext i; simp only [Finset.mem_univ, true_iff, Finset.mem_insert, I, Finset.mem_filter,
          true_and, Fin.ext_iff, iK]
        rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl heq
      rw [huniv, Finset.sum_insert hiK_not]
      have hp_iK : pStar iK = tStar := by simp [pStar, iK]
      have hsum_I : ∑ i ∈ I, pStar i =
          ∑ i ∈ I, if s i = 0 then 0
            else clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L tStar) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i.1 < K - 1 := (Finset.mem_filter.mp hi).2
        simp [pStar, hlt]
      rw [hp_iK, hsum_I]
      simpa [responderESSSumFn, hK1, I, iK] using htStar_eq
  have hpStar_prof : IsResponderESSProfile K L s pStar := by
    refine ⟨hpStar_mem, fun _ ↦ by simpa [pStar, iK] using htStar_pos, fun _ i hlt ↦ ?_⟩
    have hp_iK : pStar iK = tStar := by simp [pStar, iK]
    have hp_i : pStar i = if s i = 0 then 0
        else clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L tStar) := by
      simp [pStar, hlt]
    rw [hp_i, hp_iK]
    by_cases hsi0 : s i = 0
    · simp only [hsi0, ↓reduceIte, zero_mul, true_and, lt_irrefl, false_and, or_false]
      exact mul_nonneg hsK.le (symmWeightFn_bounds hL htStar_mem).2.2.le
    · simp only [hsi0, ↓reduceIte]
      have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
      set y := (s iK / s i) * symmWeightFn L tStar
      have hy1 : 1 ≤ y := harg_ge_one i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        tStar htStar_mem hsi0
      by_cases hyL : (L : ℝ) ≤ y
      · left
        rw [clampedInvSymmWeight_eq_zero_of_ge hL hyL, symmWeightFn_zero]
        refine ⟨rfl, ?_⟩
        have hmul := (le_div_iff₀ hsi_pos).mp (by
          have : (L : ℝ) ≤ (s iK / s i) * symmWeightFn L tStar := hyL
          calc
            (L : ℝ) = (L : ℝ) := rfl
            _ ≤ (s iK * symmWeightFn L tStar) / s i := by
              simpa only [div_mul_eq_mul_div] using this)
        linarith
      · right
        have hyL_lt : y < (L : ℝ) := not_le.mp hyL
        obtain ⟨hinv_mem, hinv_eq⟩ := clampedInvSymmWeight_spec hL hy1 hyL_lt.le
        have hinv_pos : 0 < clampedInvSymmWeight L y := by
          rcases eq_or_lt_of_le hinv_mem.1 with h0 | hpos
          · rw [← h0, symmWeightFn_zero] at hinv_eq; linarith
          · exact hpos
        refine ⟨hinv_pos, ?_⟩
        rw [hinv_eq]
        dsimp only [y]
        field_simp [hsi_pos.ne']
        ring
  have hunique : ∀ p : Fin K → ℝ, IsResponderESSProfile K L s p → p = pStar := by
    intro p ⟨hp_mem, _, hp_cond⟩
    have ht_mem : p iK ∈ Set.Icc 0 1 := ⟨hp_mem.1 iK, apply_le_one_of_mem_subSimplex
      (simplexSet_subset_subSimplex K hp_mem) iK⟩
    have hp_coord : ∀ i ∈ I, p i = if s i = 0 then 0
        else clampedInvSymmWeight L ((s iK / s i) * symmWeightFn L (p iK)) := by
      intro i hi
      have hlt : i.1 < K - 1 := (Finset.mem_filter.mp hi).2
      rcases hp_cond hK1 i hlt with ⟨hpi0, hle_i⟩ | ⟨_, heq_i⟩
      · by_cases hsi0 : s i = 0
        · simp [hpi0, hsi0]
        · simp only [hsi0, ↓reduceIte]
          rw [hpi0, symmWeightFn_zero] at hle_i
          have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
          have hyL : (L : ℝ) ≤ (s iK / s i) * symmWeightFn L (p iK) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hsi_pos]; linarith
          rw [hpi0, clampedInvSymmWeight_eq_zero_of_ge hL hyL]
      · have hsi0 : s i ≠ 0 := by
          intro h0; rw [h0, zero_mul] at heq_i
          have hpos_rhs := mul_pos hsK (symmWeightFn_bounds hL ht_mem).2.2
          linarith
        simp only [hsi0, ↓reduceIte]
        have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
        have hpi_mem : p i ∈ Set.Icc 0 1 := ⟨hp_mem.1 i, apply_le_one_of_mem_subSimplex
          (simplexSet_subset_subSimplex K hp_mem) i⟩
        have hy_eq : (s iK / s i) * symmWeightFn L (p iK) = symmWeightFn L (p i) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsi_pos.ne']
          linarith [heq_i]
        have hy_bounds := symmWeightFn_bounds hL hpi_mem
        obtain ⟨hinv_mem, hinv_eq⟩ := clampedInvSymmWeight_spec hL
          (hy_eq ▸ hy_bounds.1) (hy_eq ▸ hy_bounds.2.1)
        exact (existsUnique_symmWeightFn_inv hL
          (hy_eq ▸ hy_bounds.1) (hy_eq ▸ hy_bounds.2.1)).unique
          ⟨hpi_mem, hy_eq.symm⟩ ⟨hinv_mem, hinv_eq⟩
    have hh_p : responderESSSumFn K L s (p iK) = 1 := by
      have hiK_not : iK ∉ I := by simp [I, iK]
      have huniv : Finset.univ = insert iK I := by
        ext i; simp only [Finset.mem_univ, true_iff, Finset.mem_insert, I, Finset.mem_filter,
          true_and, Fin.ext_iff, iK]
        rcases lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl heq
      have hsum := hp_mem.2
      rw [huniv, Finset.sum_insert hiK_not, Finset.sum_congr rfl hp_coord] at hsum
      simpa [responderESSSumFn, hK1, I, iK] using hsum
    have ht_eq : p iK = tStar := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hh_p.trans htStar_eq.symm) (hh_strictMono ht_mem htStar_mem hlt).ne
      · exact absurd (htStar_eq.trans hh_p.symm) (hh_strictMono htStar_mem ht_mem hgt).ne
    ext i
    by_cases hlt : i.1 < K - 1
    · rw [hp_coord i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩), ht_eq]
      simp [pStar, hlt]
    · have hi_eq : i = iK := Fin.ext (by dsimp only [iK]; omega)
      rw [hi_eq, ht_eq]
      simp [pStar, iK]
  refine ⟨⟨pStar, hpStar_prof, hunique⟩, fun p hp ↦ ?_⟩
  rw [hunique p hp]
  have hp_iK : pStar iK = tStar := by simp [pStar, iK]
  rw [hp_iK]
  constructor
  · intro ht1
    rcases hpStar_prof.2.2 hK1 iK2 (by dsimp only [iK2]; omega) with ⟨h0, hle⟩ | ⟨_, _⟩
    · rw [h0, hp_iK, ht1, symmWeightFn_one (by omega), mul_one, symmWeightFn_zero] at hle
      linarith
    · exfalso
      have h1_sum := hpStar_mem.2
      have hne_iK : iK2 ≠ iK := Fin.ne_of_val_ne (by dsimp only [iK2, iK]; omega)
      have hpair : pStar iK2 + pStar iK ≤ ∑ i, pStar i := by
        rw [← Finset.sum_pair hne_iK]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ ↦ hpStar_mem.1 i
      rw [hp_iK, ht1] at hpair
      linarith
  · intro hthresh
    have hh1 : responderESSSumFn K L s 1 = 1 := by
      simp only [responderESSSumFn, hK1, ↓reduceDIte, add_eq_left]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      split_ifs with hsi0
      · rfl
      · have hsi_pos : 0 < s i := lt_of_le_of_ne (hsi_nonneg i) (Ne.symm hsi0)
        have hlt : i.1 < K - 1 := (Finset.mem_filter.mp hi).2
        have hsi_le2 : s i ≤ s iK2 := hmono (by
          change i.1 ≤ K - 2
          omega)
        rw [symmWeightFn_one (by omega), mul_one]
        apply clampedInvSymmWeight_eq_zero_of_ge hL
        rw [le_div_iff₀ hsi_pos]
        nlinarith
    by_contra ht_ne1
    have ht_lt1 : tStar < 1 := lt_of_le_of_ne htStar_mem.2 ht_ne1
    exact absurd (htStar_eq.trans hh1.symm)
      (hh_strictMono htStar_mem ⟨zero_le_one, le_rfl⟩ ht_lt1).ne

end ResponderESSExistence

end Papers.arxiv_2408_02410
