module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Paturi
public import Papers.arxiv_2407_08385.RecursiveComposition
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_08385.BelovsSpanProgram
import Papers.arxiv_2407_08385.PromiseComposition

/-!
# Symmetric Outer Composition (Theorem 2.10) and Unified Theorem 1.1(1)

This module assembles Links 1–4 from `Paturi.lean`, `PromiseComposition.lean`, and
`BelovsSpanProgram.lean` into Theorem 2.10 (`DavidBGK18`, `th: outerfunctionsymmetric`), and
combines it with `RecursiveComposition.theorem_1_1_outer_non_and_or` to obtain the unified
Theorem 1.1(1) (`th:for any recursive function`) for all non-degenerate base functions `h`
(including `AND_t` and `OR_t`), unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2407_08385.theorem_2_10_symmetric_outer`: Theorem 2.10 (`DavidBGK18`),
  `adeg(f) · adeg(g) ≤ C · (⌈log₂(n + 1)⌉ + 1) · adeg(f ∘ g)` for every symmetric
  `f : {0,1}^n → {0,1}` and every `g : {0,1}^m → {0,1}`.
* `Papers.arxiv_2407_08385.recBool_or`, `Papers.arxiv_2407_08385.recBool_and`:
  recursive powers of `OR_t` and `AND_t` are `OR_{t^d}` and `AND_{t^d}`.
* `Papers.arxiv_2407_08385.theorem_1_1_outer`: unified Theorem 1.1(1) for every `h` depending
  on all `t ≥ 2` variables.
* `Papers.arxiv_2407_08385.theorem_1_1_outer_polylog`: constant-arity `polylog(t^d)` form of
  Theorem 1.1(1).
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Elementary invariance and promise-threshold helper lemmas -/

private theorem approxDegree_eq_zero_of_const {n : ℕ} {f : BooleanFunction n} {c : Bool}
    (hc : ∀ x, f x = c) (ε : ℝ≥0) : approxDegree ε f = 0 := by
  refine Nat.le_zero.1 (approxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (bitVal ℝ c)) ?_)
  intro x; rw [hc x, sub_self, abs_zero]; exact ε.coe_nonneg

private theorem lowDegree_zero_const {n : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) 0) (x y : BitString n) : p x = p y := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S, hS, rfl⟩ := hq
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst hS0; simp [monomial]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
  | smul _ _ _ ih => simp [ih]

private theorem exists_monotone_edge_weight {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ (z₀ : BitString N) (i₀ : Fin N),
      z₀ i₀ = false ∧ weight z₀ = k - 1 ∧ weight (Function.update z₀ i₀ true) = k := by
  let z₀ : BitString N := fun i : Fin N => decide (i.val < k - 1)
  let i₀ : Fin N := ⟨k - 1, by omega⟩
  refine ⟨z₀, i₀, by simp [z₀, i₀], weight_prefix (by omega), ?_⟩
  have hupd : Function.update z₀ i₀ true = fun i : Fin N => decide (i.val < k) := by
    funext i
    by_cases h : i = i₀
    · subst h; simp [i₀]; omega
    · rw [Function.update_of_ne h]
      have hne : i.val ≠ k - 1 := fun hv => h (Fin.ext hv)
      dsimp only [z₀]
      by_cases hlt : i.val < k - 1
      · simp [hlt, show i.val < k by omega]
      · simp [hlt, show ¬(i.val < k) by omega]
  rw [hupd]
  exact weight_prefix hkN

private theorem promise_threshold_linear_lb {N k : ℕ} (hk1 : 1 ≤ k)
    (hk_lo : N ≤ 4 * k) (hk_hi : 4 * k ≤ 3 * N) :
    (1 / 960 : ℝ) * (N : ℝ) ≤
      (promiseApproxDegree (fun z : BitString N => weight z = k - 1)
        (fun z : BitString N => weight z = k) (1 / 3) : ℝ) := by
  set P0 : BitString N → Prop := fun z => weight z = k - 1
  set P1 : BitString N → Prop := fun z => weight z = k
  have hdisj : ∀ z, ¬(P0 z ∧ P1 z) := fun z ⟨h0, h1⟩ => by dsimp only [P0, P1] at h0 h1; omega
  obtain ⟨p, hp_mem, hp_pa⟩ :=
    exists_mem_lowDegree_promiseApproxDegree hdisj (by norm_num : (0 : ℝ) ≤ 1 / 3)
  set D := promiseApproxDegree P0 P1 (1 / 3)
  have hD_pos : 1 ≤ D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0] at hp_mem
    obtain ⟨z₀, i₀, _, hz0, hz1⟩ := exists_monotone_edge_weight hk1 (by omega : k ≤ N)
    have hconst := lowDegree_zero_const hp_mem z₀ (Function.update z₀ i₀ true)
    have hlo := hp_pa.2.1 z₀ hz0
    have hhi := hp_pa.2.2 (Function.update z₀ i₀ true) hz1
    linarith
  have hN_le : N ≤ 480 * (D + 1) :=
    promise_threshold_degree_lower_bound hk1 hk_lo hk_hi hp_mem hp_pa
  have h960 : N ≤ 960 * D := by omega
  have h960R : (N : ℝ) ≤ 960 * (D : ℝ) := by exact_mod_cast h960
  linarith

private theorem symProfile_comp_not {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    {w : ℕ} (hw : w ≤ n) :
    symProfile (fun x => f fun i => !x i) w = symProfile f (n - w) := by
  classical
  have h1 := (isSymmetric_comp_not hf).eval_eq_symProfile (fun i : Fin n => decide (i.val < w))
  rw [weight_prefix hw] at h1
  rw [← h1, hf.eval_eq_symProfile]
  congr 1
  have hcomp_w : weight (fun i : Fin n => !decide (i.val < w)) +
      weight (fun i : Fin n => decide (i.val < w)) = n := by
    simp only [weight]
    have hdisj : Disjoint (univ.filter fun i : Fin n => (!decide (i.val < w)) = true)
        (univ.filter fun i : Fin n => decide (i.val < w) = true) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (mem_filter.1 h1).2; have h2' := (mem_filter.1 h2).2
      rw [h2'] at h1'; cases h1'
    have hunion : (univ.filter fun i : Fin n => (!decide (i.val < w)) = true) ∪
        (univ.filter fun i : Fin n => decide (i.val < w) = true) = univ := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
      cases decide (i.val < w) <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hp := weight_prefix hw
  dsimp only
  omega

private theorem symProfile_not {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    {w : ℕ} (hw : w ≤ n) :
    symProfile (fun x => !f x) w = !symProfile f w := by
  have h1 := (isSymmetric_not hf).eval_eq_symProfile (fun i : Fin n => decide (i.val < w))
  have h2 := hf.eval_eq_symProfile (fun i : Fin n => decide (i.val < w))
  rw [weight_prefix hw] at h1 h2
  rw [← h1, ← h2]

private theorem boolComp_comp_not_eq {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    boolComp (fun z => f fun i => !z i) (fun y => !g y) = boolComp f g := by
  funext x; simp [boolComp_apply]

/-! ### Core asymmetric-jump composition step for Theorem 2.10 -/

/-- Core composition inequality once a symmetric function `f` has a `false → true` weight jump
`symProfile f (k - 1) = false`, `symProfile f k = true` (`1 ≤ k`, `2 k ≤ n`). -/
private theorem symmetric_comp_core_of_jump
    {C3A C3B C_bel : ℕ} (hC3B : 0 < C3B) (hCbel : 0 < C_bel)
    (h3A : ∀ {t m D_Q : ℕ} {P0 P1 : BitString t → Prop} (g : BooleanFunction m),
      1 ≤ t → (∀ z, ¬(P0 z ∧ P1 z)) →
      (1 / 960 : ℝ) * (t : ℝ) ≤ (promiseApproxDegree P0 P1 (1 / 3) : ℝ) →
      (2 ≤ promiseApproxDegree P0 P1 (1 / 3) ∨
        ∃ (z₀ : BitString t) (i₀ : Fin t),
          z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true)) →
      ∀ {Q : BitString (t * m) → ℝ}, Q ∈ lowDegree ℝ (Fin (t * m)) D_Q →
        IsPromiseApprox (fun x => P0 fun i => g (splitBlock x i))
          (fun x => P1 fun i => g (splitBlock x i)) (1 / 3) Q →
        t * approxDegree (1 / 3) g ≤ C3A * D_Q)
    (h3B : ∀ {t N D_Q : ℕ} {P0 P1 : BitString t → Prop} {G0 G1 : BitString N → Prop},
      1 ≤ t → (∀ z, ¬(P0 z ∧ P1 z)) → (∀ y, ¬(G0 y ∧ G1 y)) →
      (1 / 960 : ℝ) * (t : ℝ) ≤ (promiseApproxDegree P0 P1 (1 / 3) : ℝ) →
      (2 ≤ promiseApproxDegree P0 P1 (1 / 3) ∨
        ∃ (z₀ : BitString t) (i₀ : Fin t),
          z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true)) →
      ∀ {Q : BitString (t * N) → ℝ}, Q ∈ lowDegree ℝ (Fin (t * N)) D_Q →
        IsPromiseApprox (promiseComp0 P0 G0 G1) (promiseComp1 P1 G0 G1) (1 / 3) Q →
        t * promiseApproxDegree G0 G1 (1 / 3) ≤ C3B * D_Q)
    (hbel : ∀ {s m D : ℕ} (g : BooleanFunction m),
      1 ≤ s → (∃ y₀ : BitString m, g y₀ = false) →
      (∃ P ∈ lowDegree ℝ (Fin (s * m)) D,
        IsPromiseApprox (fun x => prOR0 s fun i => g (splitBlock x i))
          (fun x => prOR1 s fun i => g (splitBlock x i)) (1 / 3) P) →
      ∃ Q ∈ lowDegree ℝ (Fin ((2 * s) * m))
          (C_bel * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D),
        IsPromiseApprox (fun x => prMaj0 s fun i => g (splitBlock x i))
          (fun x => prMaj1 s fun i => g (splitBlock x i)) (1 / 3) Q)
    {n m k D_Q : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) (g : BooleanFunction m)
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hjump0 : symProfile f (k - 1) = false) (hjump1 : symProfile f k = true)
    (hpat : approxDegree (1 / 3) f ≤ 48 * (Nat.sqrt (k * n) + 1))
    (hg0 : ∃ y₀ : BitString m, g y₀ = false)
    {Q_f : BitString (n * m) → ℝ} (hQf_mem : Q_f ∈ lowDegree ℝ (Fin (n * m)) D_Q)
    (hQf_pa : IsPromiseApprox (fun x => boolComp f g x = false)
      (fun x => boolComp f g x = true) (1 / 3) Q_f) :
    approxDegree (1 / 3) f * approxDegree (1 / 3) g ≤
      96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) * D_Q := by
  classical
  have hn_pos : 1 ≤ n := by omega
  by_cases hsmall : n ≤ 4 * k
  · have hP_lb := promise_threshold_linear_lb (N := n) (k := k) hk1 hsmall (by omega)
    have hP_edge := exists_monotone_edge_weight (N := n) (k := k) hk1 (by omega)
    have hQ_pa' : IsPromiseApprox
        (fun x => weight (fun i : Fin n => g (splitBlock x i)) = k - 1)
        (fun x => weight (fun i : Fin n => g (splitBlock x i)) = k) (1 / 3) Q_f := by
      refine ⟨hQf_pa.1, fun x hx => hQf_pa.2.1 x ?_, fun x hx => hQf_pa.2.2 x ?_⟩
      · change f (fun i => g (splitBlock x i)) = false
        rw [hf.eval_eq_symProfile, hx, hjump0]
      · change f (fun i => g (splitBlock x i)) = true
        rw [hf.eval_eq_symProfile, hx, hjump1]
    have hstep := h3A g hn_pos (fun z ⟨h0, h1⟩ => by omega) hP_lb (Or.inr hP_edge) hQf_mem hQ_pa'
    have hpat_n : approxDegree (1 / 3) f ≤ 96 * n := by
      have hkn : k * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hsq : Nat.sqrt (k * n) ≤ n :=
        (Nat.sqrt_le_sqrt hkn).trans_eq (Nat.sqrt_eq n)
      omega
    have hfac : 96 * C3A ≤ 96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) := by
      have h1 : 1 ≤ C_bel * C3B * (Nat.clog 2 (n + 1) + 1) := Nat.succ_le_of_lt (by positivity)
      calc 96 * C3A = 96 * C3A * 1 := (mul_one _).symm
        _ ≤ 96 * C3A * (C_bel * C3B * (Nat.clog 2 (n + 1) + 1)) := Nat.mul_le_mul_left _ h1
        _ = 96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) := by ring
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) g
        ≤ 96 * n * approxDegree (1 / 3) g := Nat.mul_le_mul_right _ hpat_n
      _ = 96 * (n * approxDegree (1 / 3) g) := by ring
      _ ≤ 96 * (C3A * D_Q) := Nat.mul_le_mul_left 96 hstep
      _ = (96 * C3A) * D_Q := by ring
      _ ≤ (96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1)) * D_Q :=
          Nat.mul_le_mul_right D_Q hfac
  · push Not at hsmall
    obtain ⟨y₀, hy₀⟩ := hg0
    set s : ℕ := n / (2 * k)
    have hs2 : 2 ≤ s := by
      have h1 : 2 * (2 * k) ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).2 h1
    have hs_pos : 1 ≤ s := by omega
    have h2ks_le : 2 * k * s ≤ n := Nat.mul_div_le n (2 * k)
    have hn_lt : n < 2 * k * (s + 1) := by
      rw [Nat.mul_succ]
      have hrem : 2 * k * s + n % (2 * k) = n := Nat.div_add_mod n (2 * k)
      have hmod := Nat.mod_lt n (by omega : 0 < 2 * k)
      omega
    have hn_le_4ks : n ≤ 4 * k * s := by nlinarith
    -- Restrict `Q_f` to `2 k` blocks of size `s` (padding remaining `n - 2 k s` blocks with `y₀`).
    let emb : BitString ((2 * k) * (s * m)) → BitString (n * m) := fun X =>
      joinBlock fun i : Fin n =>
        if h : i.val < 2 * k * s then
          splitBlock (splitBlock X ⟨i.val / s, (Nat.div_lt_iff_lt_mul (by omega)).2 (by
            simpa [mul_comm] using h)⟩) ⟨i.val % s, Nat.mod_lt i.val (by omega)⟩
        else y₀
    have hemb_deg : ∀ idx : Fin (n * m),
        (fun X : BitString ((2 * k) * (s * m)) => bitVal ℝ (emb X idx)) ∈
          lowDegree ℝ (Fin ((2 * k) * (s * m))) 1 := by
      intro idx
      set p := finProdFinEquiv.symm idx
      by_cases hlt : p.1.val < 2 * k * s
      · set a : Fin (2 * k) :=
          ⟨p.1.val / s, (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [mul_comm] using hlt)⟩
        set b : Fin s := ⟨p.1.val % s, Nat.mod_lt p.1.val (by omega)⟩
        have heq : (fun X : BitString ((2 * k) * (s * m)) => bitVal ℝ (emb X idx)) =
            monomial ℝ {finProdFinEquiv (a, finProdFinEquiv (b, p.2))} := by
          funext X
          have hval : emb X idx = splitBlock (splitBlock X a) b p.2 := by
            change (if h : p.1.val < 2 * k * s then
              splitBlock (splitBlock X ⟨p.1.val / s, _⟩) ⟨p.1.val % s, _⟩ else y₀) p.2 = _
            simp only [hlt, ↓reduceDIte, a, b]
          rw [hval, monomial_singleton]; rfl
        rw [heq]; exact monomial_mem_lowDegree (by simp)
      · have heq : (fun X : BitString ((2 * k) * (s * m)) => bitVal ℝ (emb X idx)) =
            fun _ => bitVal ℝ (y₀ p.2) := by
          funext X
          have hval : emb X idx = y₀ p.2 := by
            change (if h : p.1.val < 2 * k * s then
              splitBlock (splitBlock X ⟨p.1.val / s, _⟩) ⟨p.1.val % s, _⟩ else y₀) p.2 = _
            simp only [hlt, ↓reduceDIte]
          rw [hval]
        rw [heq]; exact const_mem_lowDegree 1 _
    let Q_red : BitString ((2 * k) * (s * m)) → ℝ := fun X => Q_f (emb X)
    have hQred_mem : Q_red ∈ lowDegree ℝ (Fin ((2 * k) * (s * m))) D_Q :=
      comp_mem_lowDegree hemb_deg hQf_mem
    have hemb_weight (X : BitString ((2 * k) * (s * m))) :
        weight (fun i : Fin n => g (splitBlock (emb X) i)) =
          ∑ a : Fin (2 * k), weight (fun b : Fin s => g (splitBlock (splitBlock X a) b)) := by
      have hsplit_i (i : Fin n) :
          splitBlock (emb X) i =
            if h : i.val < 2 * k * s then
              splitBlock (splitBlock X ⟨i.val / s, (Nat.div_lt_iff_lt_mul (by omega)).2 (by
                simpa [mul_comm] using h)⟩) ⟨i.val % s, Nat.mod_lt i.val (by omega)⟩
            else y₀ :=
        splitBlock_joinBlock _ i
      simp only [weight, hsplit_i]
      rw [← card_sigma]
      refine card_bij
        (fun i hi =>
          have hlt : i.val < 2 * k * s := by
            by_contra hnot
            have hm := (mem_filter.1 hi).2
            simp only [hnot, ↓reduceDIte, hy₀] at hm; cases hm
          ⟨⟨i.val / s, (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [mul_comm] using hlt)⟩,
           ⟨i.val % s, Nat.mod_lt i.val (by omega)⟩⟩)
        (fun i hi => by
          have hlt : i.val < 2 * k * s := by
            by_contra hnot
            have hm := (mem_filter.1 hi).2
            simp only [hnot, ↓reduceDIte, hy₀] at hm; cases hm
          have hm := (mem_filter.1 hi).2
          simp only [hlt, ↓reduceDIte] at hm
          exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hm⟩⟩)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have hdiv : i₁.val / s = i₂.val / s := by
            have := congrArg (fun p : Σ _ : Fin (2 * k), Fin s => p.1.val) h
            simpa using this
          have hmod : i₁.val % s = i₂.val % s := by
            have := congrArg (fun p : Σ _ : Fin (2 * k), Fin s => p.2.val) h
            simpa using this
          apply Fin.ext
          have h1 := Nat.div_add_mod i₁.val s
          have h2 := Nat.div_add_mod i₂.val s
          rw [hdiv, hmod] at h1
          omega)
        (fun p hp => by
          have hval : p.1.val * s + p.2.val < 2 * k * s := by
            have h1 : p.1.val + 1 ≤ 2 * k := p.1.isLt
            have h2 : p.2.val < s := p.2.isLt
            nlinarith
          have hlt_n : p.1.val * s + p.2.val < n := lt_of_lt_of_le hval h2ks_le
          have hdiv_eq : (p.1.val * s + p.2.val) / s = p.1.val := by
            rw [mul_comm, Nat.mul_add_div (by omega : 0 < s), Nat.div_eq_of_lt p.2.isLt, add_zero]
          have hmod_eq : (p.1.val * s + p.2.val) % s = p.2.val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
          have hmem_p : g (splitBlock (splitBlock X p.1) p.2) = true :=
            (mem_filter.1 (mem_sigma.1 hp).2).2
          refine ⟨⟨p.1.val * s + p.2.val, hlt_n⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · simp only [hval, ↓reduceDIte]
            have ha : (⟨(p.1.val * s + p.2.val) / s,
                (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [mul_comm] using hval)⟩ :
                Fin (2 * k)) = p.1 := Fin.ext hdiv_eq
            have hb : (⟨(p.1.val * s + p.2.val) % s,
                Nat.mod_lt (p.1.val * s + p.2.val) (by omega)⟩ : Fin s) = p.2 := Fin.ext hmod_eq
            rw [ha, hb]; exact hmem_p
          · exact Sigma.ext (Fin.ext hdiv_eq) (heq_of_eq (Fin.ext hmod_eq)))
    let P0 : BitString (2 * k) → Prop := fun z => weight z = k - 1
    let P1 : BitString (2 * k) → Prop := fun z => weight z = k
    let G0 : BitString (s * m) → Prop := fun y => prOR0 s fun b => g (splitBlock y b)
    let G1 : BitString (s * m) → Prop := fun y => prOR1 s fun b => g (splitBlock y b)
    have hdisjP : ∀ z, ¬(P0 z ∧ P1 z) := fun z ⟨h0, h1⟩ => by dsimp only [P0, P1] at h0 h1; omega
    have hdisjG : ∀ y, ¬(G0 y ∧ G1 y) := fun y ⟨h0, h1⟩ => by
      dsimp only [G0, G1] at h0 h1
      rw [prOR0_iff] at h0; rw [prOR1_iff] at h1; omega
    have hQred_pa :
        IsPromiseApprox (promiseComp0 P0 G0 G1) (promiseComp1 P1 G0 G1) (1 / 3) Q_red := by
      have hwt_match (X : BitString ((2 * k) * (s * m))) (z : BitString (2 * k))
          (hz : ∀ a : Fin (2 * k), if z a then G1 (splitBlock X a) else G0 (splitBlock X a)) :
          weight (fun i : Fin n => g (splitBlock (emb X) i)) = weight z := by
        rw [hemb_weight X, weight_eq_sum_toNat]
        refine sum_congr rfl fun a _ => ?_
        have ha := hz a
        cases hza : z a <;>
          simp only [hza, Bool.false_eq_true, ↓reduceIte, G0, G1, prOR0_iff, prOR1_iff] at ha
        · simpa [hza] using ha
        · simpa [hza] using ha
      refine ⟨fun X => hQf_pa.1 (emb X), fun X ⟨z, hz, hPz⟩ => hQf_pa.2.1 (emb X) ?_,
        fun X ⟨z, hz, hPz⟩ => hQf_pa.2.2 (emb X) ?_⟩
      · change f (fun i => g (splitBlock (emb X) i)) = false
        rw [hf.eval_eq_symProfile, hwt_match X z hz, hPz, hjump0]
      · change f (fun i => g (splitBlock (emb X) i)) = true
        rw [hf.eval_eq_symProfile, hwt_match X z hz, hPz, hjump1]
    -- Link 2 + Link 3B on `(P0, P1) ∘ (G0, G1)`.
    have hP_lb := promise_threshold_linear_lb (N := 2 * k) (k := k) hk1 (by omega) (by omega)
    have hP_edge := exists_monotone_edge_weight (N := 2 * k) (k := k) hk1 (by omega)
    have hstep1 : 2 * k * promiseApproxDegree G0 G1 (1 / 3) ≤ C3B * D_Q :=
      h3B (by omega) hdisjP hdisjG hP_lb (Or.inr hP_edge) hQred_mem hQred_pa
    -- Link 4: convert optimal `PrOR_s ∘ g` approximator into `PrMaj_{2 s} ∘ g` approximator.
    set D_or : ℕ := promiseApproxDegree G0 G1 (1 / 3)
    obtain ⟨P_or, hPor_mem, hPor_pa⟩ :=
      exists_mem_lowDegree_promiseApproxDegree hdisjG (by norm_num : (0 : ℝ) ≤ 1 / 3)
    obtain ⟨Q_maj, hQmaj_mem, hQmaj_pa⟩ := hbel g hs_pos ⟨y₀, hy₀⟩ ⟨P_or, hPor_mem, hPor_pa⟩
    -- Link 2 + Link 3A on `PrMaj_{2 s} ∘ g`.
    have hM_lb := promise_threshold_linear_lb (N := 2 * s) (k := s + 1) (by omega) (by omega)
      (by omega)
    have hM_edge := exists_monotone_edge_weight (N := 2 * s) (k := s + 1) (by omega) (by omega)
    have hstep2 : 2 * s * approxDegree (1 / 3) g ≤
        C3A * (C_bel * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D_or) := by
      have hdisjM : ∀ z : BitString (2 * s), ¬(weight z = s + 1 - 1 ∧ weight z = s + 1) :=
        fun z ⟨h0, h1⟩ => by omega
      exact h3A g (by omega) hdisjM hM_lb (Or.inr hM_edge) hQmaj_mem hQmaj_pa
    -- Combine via `(√s + 1)^2 ≤ 4 s` without division.
    have hsq_le_4s : (Nat.sqrt s + 1) * (Nat.sqrt s + 1) ≤ 4 * s := by
      have hsqrt_pos : 1 ≤ Nat.sqrt s := Nat.le_sqrt.2 (by omega)
      have hle2 : Nat.sqrt s + 1 ≤ 2 * Nat.sqrt s := by omega
      have hmul := Nat.mul_le_mul hle2 hle2
      have hsq : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
      nlinarith
    have hstep2_red : (Nat.sqrt s + 1) * approxDegree (1 / 3) g ≤
        2 * C3A * C_bel * (Nat.clog 2 (s + 1) + 1) * D_or := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (Nat.sqrt s))
      calc (Nat.sqrt s + 1) * ((Nat.sqrt s + 1) * approxDegree (1 / 3) g)
          = ((Nat.sqrt s + 1) * (Nat.sqrt s + 1)) * approxDegree (1 / 3) g := by ring
        _ ≤ (4 * s) * approxDegree (1 / 3) g := Nat.mul_le_mul_right _ hsq_le_4s
        _ = 2 * (2 * s * approxDegree (1 / 3) g) := by ring
        _ ≤ 2 * (C3A * (C_bel * (Nat.sqrt s + 1) * (Nat.clog 2 (s + 1) + 1) * D_or)) :=
            Nat.mul_le_mul_left 2 hstep2
        _ = (Nat.sqrt s + 1) * (2 * C3A * C_bel * (Nat.clog 2 (s + 1) + 1) * D_or) := by ring
    have hpat_kn : Nat.sqrt (k * n) + 1 ≤ 2 * k * (Nat.sqrt s + 1) := by
      have hs_lt : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
      have hlt : k * n < (2 * k * (Nat.sqrt s + 1)) * (2 * k * (Nat.sqrt s + 1)) := by
        have h1 : k * n ≤ 4 * k * k * s := by
          calc k * n ≤ k * (4 * k * s) := Nat.mul_le_mul_left k hn_le_4ks
            _ = 4 * k * k * s := by ring
        have h2 : 4 * k * k * s < 4 * k * k * ((Nat.sqrt s + 1) * (Nat.sqrt s + 1)) :=
          Nat.mul_lt_mul_of_pos_left hs_lt (by positivity)
        have h3 : 4 * k * k * ((Nat.sqrt s + 1) * (Nat.sqrt s + 1)) =
            (2 * k * (Nat.sqrt s + 1)) * (2 * k * (Nat.sqrt s + 1)) := by ring
        omega
      have hsqrt_lt : Nat.sqrt (k * n) < 2 * k * (Nat.sqrt s + 1) :=
        Nat.sqrt_lt'.2 (by rwa [sq])
      omega
    have hs_le_n : s ≤ n := Nat.div_le_self n (2 * k)
    have hclog_le : Nat.clog 2 (s + 1) + 1 ≤ Nat.clog 2 (n + 1) + 1 :=
      Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) g
        ≤ 48 * (Nat.sqrt (k * n) + 1) * approxDegree (1 / 3) g :=
          Nat.mul_le_mul_right _ hpat
      _ ≤ 48 * (2 * k * (Nat.sqrt s + 1)) * approxDegree (1 / 3) g :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 48 hpat_kn)
      _ = 48 * (2 * k) * ((Nat.sqrt s + 1) * approxDegree (1 / 3) g) := by ring
      _ ≤ 48 * (2 * k) * (2 * C3A * C_bel * (Nat.clog 2 (s + 1) + 1) * D_or) :=
          Nat.mul_le_mul_left _ hstep2_red
      _ = 96 * C3A * C_bel * (Nat.clog 2 (s + 1) + 1) * (2 * k * D_or) := by ring
      _ ≤ 96 * C3A * C_bel * (Nat.clog 2 (n + 1) + 1) * (C3B * D_Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hclog_le) hstep1
      _ = 96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) * D_Q := by ring

/-! ### Theorem 2.10 (`DavidBGK18`, `th: outerfunctionsymmetric`) -/

/-- **Theorem 2.10 (`DavidBGK18`, `th: outerfunctionsymmetric`)**:
There exists an absolute constant `C > 0` such that for every symmetric Boolean function
`f : {0,1}^n → {0,1}` and every Boolean function `g : {0,1}^m → {0,1}`,
`adeg_{1/3}(f) · adeg_{1/3}(g) ≤ C · (⌈log₂(n + 1)⌉ + 1) · adeg_{1/3}(f ∘ g)`. -/
theorem theorem_2_10_symmetric_outer :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
      IsSymmetric f →
      approxDegree (1 / 3) f * approxDegree (1 / 3) g ≤
        C * (Nat.clog 2 (n + 1) + 1) * approxDegree (1 / 3) (boolComp f g) := by
  classical
  obtain ⟨C3A, hC3A, h3A⟩ := full_promise_outer_comp_total_inner (α := 1 / 960) (by norm_num)
  obtain ⟨C3B, hC3B, h3B⟩ := full_promise_outer_comp_promise_inner (α := 1 / 960) (by norm_num)
  obtain ⟨C_bel, hCbel, hbel⟩ := prMaj_comp_of_prOR_comp
  obtain ⟨C_red, hCred, hred⟩ := promise_error_reduction_log (ε₁ := 2 / 5)
    (by norm_num) (by norm_num)
  set B_red : ℕ := C_red * (Nat.ceil (Real.log (1 / (1 / 3 : ℝ))) + 1)
  have hB_pos : 0 < B_red := by positivity
  refine ⟨96 * C3A * C_bel * C3B * B_red, by positivity, fun {n m} f g hf => ?_⟩
  -- Handle constant `f` or constant `g`.
  by_cases hf_const : ∀ x y : BitString n, f x = f y
  · rw [approxDegree_eq_zero_of_const (fun x => hf_const x (fun _ => false)), zero_mul]
    exact Nat.zero_le _
  by_cases hg_const : ∀ y₁ y₂ : BitString m, g y₁ = g y₂
  · rw [approxDegree_eq_zero_of_const (fun y => hg_const y (fun _ => false)), mul_zero]
    exact Nat.zero_le _
  push Not at hf_const hg_const
  have hg_surj : (∃ y₀ : BitString m, g y₀ = false) ∧ (∃ y₁ : BitString m, g y₁ = true) := by
    obtain ⟨y₁, y₂, hne⟩ := hg_const
    cases h1 : g y₁ <;> cases h2 : g y₂
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨y₁, h1⟩, ⟨y₂, h2⟩⟩
    · exact ⟨⟨y₂, h2⟩, ⟨y₁, h1⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  -- Handle `n = 0` and `n = 1`.
  rcases lt_or_ge n 2 with hn_lt2 | hn_ge2
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exfalso
      obtain ⟨x₁, x₂, hne⟩ := hf_const
      exact hne (congrArg f (funext fun i => i.elim0))
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have hdeg_f : approxDegree (1 / 3) f ≤ 1 := approxDegree_le_card
      have hdeg_g : approxDegree (1 / 3) g ≤ approxDegree (1 / 3) (boolComp f g) := by
        have hdiff : f (fun _ => false) ≠ f (fun _ => true) := by
          obtain ⟨x₁, x₂, hne⟩ := hf_const
          have hfx (x : BitString 1) : x = (fun _ => x 0) := funext fun i => by
            rw [Fin.eq_zero i]
          rw [hfx x₁, hfx x₂] at hne
          cases h1 : x₁ 0 <;> cases h2 : x₂ 0
          · rw [h1, h2] at hne; exact absurd rfl hne
          · rwa [h1, h2] at hne
          · rw [h1, h2] at hne; exact hne.symm
          · rw [h1, h2] at hne; exact absurd rfl hne
        have hcomp_eq : (∀ x, boolComp f g x = g (fun j => x ((finCongr (Nat.one_mul m)).symm j))) ∨
            (∀ x, boolComp f g x = !g (fun j => x ((finCongr (Nat.one_mul m)).symm j))) := by
          cases h0 : f (fun _ => false) <;> cases h1 : f (fun _ => true)
          · exact absurd (h0.trans h1.symm) hdiff
          · left; intro x
            change f (fun i : Fin 1 => g (splitBlock x i)) = _
            have harg : (fun i : Fin 1 => g (splitBlock x i)) = fun _ => g (splitBlock x 0) :=
              funext fun i => by rw [Fin.eq_zero i]
            rw [harg]
            have hsb : splitBlock x 0 = fun j => x ((finCongr (Nat.one_mul m)).symm j) := by
              funext j; simp only [splitBlock_apply, finProdFinEquiv]; congr 1
            rw [hsb]
            cases g (fun j => x ((finCongr (Nat.one_mul m)).symm j)) <;> simp [h0, h1]
          · right; intro x
            change f (fun i : Fin 1 => g (splitBlock x i)) = _
            have harg : (fun i : Fin 1 => g (splitBlock x i)) = fun _ => g (splitBlock x 0) :=
              funext fun i => by rw [Fin.eq_zero i]
            rw [harg]
            have hsb : splitBlock x 0 = fun j => x ((finCongr (Nat.one_mul m)).symm j) := by
              funext j; simp only [splitBlock_apply, finProdFinEquiv]; congr 1
            rw [hsb]
            cases g (fun j => x ((finCongr (Nat.one_mul m)).symm j)) <;> simp [h0, h1]
          · exact absurd (h0.trans h1.symm) hdiff
        rcases hcomp_eq with heq | heq
        · have heq' : boolComp f g = fun x => g (fun j => x ((finCongr (Nat.one_mul m)).symm j)) :=
            funext heq
          rw [heq', approxDegree_comp_equiv]
        · have heq' : boolComp f g =
              fun x => !(fun y => g (fun j => y ((finCongr (Nat.one_mul m)).symm j))) x :=
            funext heq
          rw [heq', approxDegree_not, approxDegree_comp_equiv]
      have hC_ge1 : 1 ≤ 96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (1 + 1) + 1) :=
        Nat.succ_le_of_lt (by positivity)
      calc approxDegree (1 / 3) f * approxDegree (1 / 3) g
          ≤ 1 * approxDegree (1 / 3) (boolComp f g) := Nat.mul_le_mul hdeg_f hdeg_g
        _ ≤ (96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (1 + 1) + 1)) *
              approxDegree (1 / 3) (boolComp f g) := Nat.mul_le_mul_right _ hC_ge1
  -- For `n ≥ 2`, build a `1/3`-promise approximator `Q_f` of `boolComp f g` of degree `B_red * D`.
  set D_fg := approxDegree (1 / 3) (boolComp f g)
  obtain ⟨P_fg, hPfg_mem, hPfg_approx⟩ :=
    exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := boolComp f g)
  obtain ⟨Q_25, hQ25_mem, hQ25_pa⟩ := isPromiseApprox_of_approx hPfg_mem (by
    intro x; simpa using hPfg_approx x)
  obtain ⟨Q_f, hQf_mem, hQf_pa⟩ := hred (ε₂ := 1 / 3) (by norm_num) hQ25_mem hQ25_pa
  -- Helper to convert `Q_f` to `!f` (`1 - Q_f`).
  have hQ_neg (Q : BitString (n * m) → ℝ) {D : ℕ}
      (hQ : Q ∈ lowDegree ℝ (Fin (n * m)) D)
      (hpa : IsPromiseApprox (fun x => boolComp f g x = false)
        (fun x => boolComp f g x = true) (1 / 3) Q) :
      (fun x => 1 - Q x) ∈ lowDegree ℝ (Fin (n * m)) D ∧
      IsPromiseApprox (fun x => boolComp (fun z => !f z) g x = false)
        (fun x => boolComp (fun z => !f z) g x = true) (1 / 3) (fun x => 1 - Q x) := by
    refine ⟨Submodule.sub_mem _ (const_mem_lowDegree D 1) hQ,
      fun x => ⟨by linarith [(hpa.1 x).2], by linarith [(hpa.1 x).1]⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · have ht : boolComp f g x = true := by
        change (!boolComp f g x) = false at hx; cases h : boolComp f g x <;> simp_all
      linarith [hpa.2.2 x ht]
    · have hf0 : boolComp f g x = false := by
        change (!boolComp f g x) = true at hx; cases h : boolComp f g x <;> simp_all
      linarith [hpa.2.1 x hf0]
  -- Subcase 1: odd `n ≥ 3` with a jump right across the middle `n/2 → n/2 + 1`.
  by_cases hmid : n % 2 = 1 ∧ symProfile f (n / 2) ≠ symProfile f (n / 2 + 1)
  · set k := n / 2 + 1
    have hk1 : 1 ≤ k := by omega
    have hk_lo : n ≤ 4 * k := by omega
    have hk_hi : 4 * k ≤ 3 * n := by omega
    have hP_lb := promise_threshold_linear_lb hk1 hk_lo hk_hi
    have hP_edge := exists_monotone_edge_weight hk1 (by omega : k ≤ n)
    have hstep_mid : n * approxDegree (1 / 3) g ≤ C3A * (B_red * D_fg) := by
      cases h0 : symProfile f (n / 2) <;> cases h1 : symProfile f (n / 2 + 1)
      · exact absurd (h0.trans h1.symm) hmid.2
      · refine h3A g (by omega) (fun z ⟨a, b⟩ => by omega) hP_lb (Or.inr hP_edge) hQf_mem
          ⟨hQf_pa.1, fun x hx => hQf_pa.2.1 x ?_, fun x hx => hQf_pa.2.2 x ?_⟩
        · change f (fun i => g (splitBlock x i)) = false
          rw [hf.eval_eq_symProfile, show weight (fun i => g (splitBlock x i)) = n / 2 by omega, h0]
        · change f (fun i => g (splitBlock x i)) = true
          rw [hf.eval_eq_symProfile, hx, h1]
      · obtain ⟨hQn_mem, hQn_pa⟩ := hQ_neg Q_f hQf_mem hQf_pa
        refine h3A g (by omega) (fun z ⟨a, b⟩ => by omega) hP_lb (Or.inr hP_edge) hQn_mem
          ⟨hQn_pa.1, fun x hx => hQn_pa.2.1 x ?_, fun x hx => hQn_pa.2.2 x ?_⟩
        · change (!f (fun i => g (splitBlock x i))) = false
          rw [hf.eval_eq_symProfile, show weight (fun i => g (splitBlock x i)) = n / 2 by omega, h0]
          rfl
        · change (!f (fun i => g (splitBlock x i))) = true
          rw [hf.eval_eq_symProfile, hx, h1]; rfl
      · exact absurd (h0.trans h1.symm) hmid.2
    have hfac : C3A * B_red ≤ 96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (n + 1) + 1) := by
      have h1 : 1 ≤ 96 * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) :=
        Nat.succ_le_of_lt (by positivity)
      calc C3A * B_red = C3A * B_red * 1 := (mul_one _).symm
        _ ≤ C3A * B_red * (96 * C_bel * C3B * (Nat.clog 2 (n + 1) + 1)) := Nat.mul_le_mul_left _ h1
        _ = 96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (n + 1) + 1) := by ring
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) g
        ≤ n * approxDegree (1 / 3) g := Nat.mul_le_mul_right _ approxDegree_le_card
      _ ≤ C3A * (B_red * D_fg) := hstep_mid
      _ = (C3A * B_red) * D_fg := by ring
      _ ≤ (96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (n + 1) + 1)) * D_fg :=
          Nat.mul_le_mul_right D_fg hfac
  -- Subcase 2: `symProfile f (n / 2) = symProfile f (n - n / 2)`. Find largest `k ≤ n / 2`
  -- where a jump occurs at `(k - 1, k)` or `(n - k, n - k + 1)`.
  have hmid_eq : symProfile f (n / 2) = symProfile f (n - n / 2) := by
    by_cases heven : n % 2 = 0
    · congr 1; omega
    · have hodd : n % 2 = 1 := by omega
      have hEq : symProfile f (n / 2) = symProfile f (n / 2 + 1) := by
        by_contra hne; exact hmid ⟨hodd, hne⟩
      rw [show n - n / 2 = n / 2 + 1 by omega]; exact hEq
  let S_diff : Finset ℕ := (Icc 1 (n / 2)).filter fun j =>
    symProfile f (j - 1) ≠ symProfile f j ∨ symProfile f (n - j) ≠ symProfile f (n - j + 1)
  have hS_ne : S_diff.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hno (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n / 2) :
        symProfile f (j - 1) = symProfile f j ∧
          symProfile f (n - j) = symProfile f (n - j + 1) := by
      have hnot : j ∉ S_diff := by rw [hE]; simp
      simp only [S_diff, mem_filter, mem_Icc, hj1, hj2, and_self, true_and, not_or,
        Classical.not_not] at hnot
      exact hnot
    have hlo : ∀ w, w ≤ n / 2 → symProfile f w = symProfile f (n / 2) := by
      intro w hw
      have hdesc : ∀ d, d ≤ n / 2 → symProfile f (n / 2 - d) = symProfile f (n / 2) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hstep := (hno (n / 2 - d) (by omega) (by omega)).1
          rw [show n / 2 - (d + 1) = n / 2 - d - 1 by omega, hstep]
          exact ih (by omega)
      simpa [show n / 2 - (n / 2 - w) = w by omega] using hdesc (n / 2 - w) (by omega)
    have hhi : ∀ w, n - n / 2 ≤ w → w ≤ n → symProfile f w = symProfile f (n - n / 2) := by
      intro w hw1 hw2
      have hasc : ∀ d, d ≤ n / 2 → symProfile f (n - n / 2 + d) = symProfile f (n - n / 2) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hstep := (hno (n / 2 - d) (by omega) (by omega)).2
          rw [show n - n / 2 + (d + 1) = n - (n / 2 - d) + 1 by omega, ← hstep,
            show n - (n / 2 - d) = n - n / 2 + d by omega]
          exact ih (by omega)
      simpa [show n - n / 2 + (w - (n - n / 2)) = w by omega] using
        hasc (w - (n - n / 2)) (by omega)
    obtain ⟨x₁, x₂, hne⟩ := hf_const
    have hconst_all (x : BitString n) : f x = symProfile f (n / 2) := by
      rw [hf.eval_eq_symProfile]
      rcases le_or_gt (weight x) (n / 2) with h | h
      · exact hlo (weight x) h
      · rw [hhi (weight x) (by omega) (weight_le_length x), ← hmid_eq]
    exact hne ((hconst_all x₁).trans (hconst_all x₂).symm)
  set k : ℕ := S_diff.max' hS_ne
  have hk_mem : k ∈ S_diff := max'_mem S_diff hS_ne
  have hk1 : 1 ≤ k := (mem_Icc.1 (mem_filter.1 hk_mem).1).1
  have hk_half : k ≤ n / 2 := (mem_Icc.1 (mem_filter.1 hk_mem).1).2
  have h2k : 2 * k ≤ n := by omega
  have hplateau : ∀ w, k ≤ w → w ≤ n - k → symProfile f w = symProfile f (n / 2) := by
    have hno (j : ℕ) (hjk : k < j) (hj2 : j ≤ n / 2) :
        symProfile f (j - 1) = symProfile f j ∧
          symProfile f (n - j) = symProfile f (n - j + 1) := by
      have hnot : j ∉ S_diff := fun hj => by have := le_max' S_diff j hj; omega
      simp only [S_diff, mem_filter, mem_Icc, show 1 ≤ j by omega, hj2, and_self, true_and, not_or,
        Classical.not_not] at hnot
      exact hnot
    have hlo : ∀ d, d ≤ n / 2 - k → symProfile f (n / 2 - d) = symProfile f (n / 2) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := (hno (n / 2 - d) (by omega) (by omega)).1
        rw [show n / 2 - (d + 1) = n / 2 - d - 1 by omega, hstep]
        exact ih (by omega)
    have hhi : ∀ d, d ≤ n / 2 - k → symProfile f (n - n / 2 + d) = symProfile f (n - n / 2) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := (hno (n / 2 - d) (by omega) (by omega)).2
        rw [show n - n / 2 + (d + 1) = n - (n / 2 - d) + 1 by omega, ← hstep,
          show n - (n / 2 - d) = n - n / 2 + d by omega]
        exact ih (by omega)
    intro w hwk hwnk
    rcases le_or_gt w (n / 2) with h | h
    · simpa [show n / 2 - (n / 2 - w) = w by omega] using hlo (n / 2 - w) (by omega)
    · rw [show w = n - n / 2 + (w - (n - n / 2)) by omega, hhi (w - (n - n / 2)) (by omega),
        ← hmid_eq]
  have hpat_f : approxDegree (1 / 3) f ≤ 48 * (Nat.sqrt (k * n) + 1) :=
    paturi_upper_bound hf hk1 h2k (symProfile f (n / 2)) hplateau
  have hk_jump : symProfile f (k - 1) ≠ symProfile f k ∨
      symProfile f (n - k) ≠ symProfile f (n - k + 1) := (mem_filter.1 hk_mem).2
  have hmul_assoc_rhs :
      96 * C3A * C_bel * C3B * (Nat.clog 2 (n + 1) + 1) * (B_red * D_fg) =
        96 * C3A * C_bel * C3B * B_red * (Nat.clog 2 (n + 1) + 1) * D_fg := by ring
  rcases hk_jump with hlo_jump | hhi_jump
  · cases h0 : symProfile f (k - 1) <;> cases h1 : symProfile f k
    · exact absurd (h0.trans h1.symm) hlo_jump
    · rw [← hmul_assoc_rhs]
      exact symmetric_comp_core_of_jump hC3B hCbel h3A h3B hbel hf g hk1 h2k h0 h1 hpat_f
        hg_surj.1 hQf_mem hQf_pa
    · obtain ⟨hQn_mem, hQn_pa⟩ := hQ_neg Q_f hQf_mem hQf_pa
      rw [← hmul_assoc_rhs, ← approxDegree_not (1 / 3) f]
      exact symmetric_comp_core_of_jump hC3B hCbel h3A h3B hbel (isSymmetric_not hf) g hk1 h2k
        (by rw [symProfile_not hf (by omega), h0]; rfl)
        (by rw [symProfile_not hf (by omega), h1]; rfl)
        (by rw [approxDegree_not]; exact hpat_f) hg_surj.1 hQn_mem hQn_pa
    · exact absurd (h0.trans h1.symm) hlo_jump
  · -- Flip inputs of `f` and output of `g` so the jump moves to `(k - 1, k)`.
    let f' : BooleanFunction n := fun z => f fun i => !z i
    let g' : BooleanFunction m := fun y => !g y
    have hf'_sym : IsSymmetric f' := isSymmetric_comp_not hf
    have hcomp_eq : boolComp f' g' = boolComp f g := boolComp_comp_not_eq f g
    have hf'_deg : approxDegree (1 / 3) f' = approxDegree (1 / 3) f :=
      approxDegree_comp_not f (1 / 3)
    have hg'_deg : approxDegree (1 / 3) g' = approxDegree (1 / 3) g := approxDegree_not (1 / 3) g
    have hQf_pa' : IsPromiseApprox (fun x => boolComp f' g' x = false)
        (fun x => boolComp f' g' x = true) (1 / 3) Q_f := by simpa [hcomp_eq] using hQf_pa
    have hg'_0 : ∃ y₀ : BitString m, g' y₀ = false :=
      let ⟨y₁, hy₁⟩ := hg_surj.2; ⟨y₁, by simp [g', hy₁]⟩
    have hsp_km1 : symProfile f' (k - 1) = symProfile f (n - k + 1) := by
      have h := symProfile_comp_not hf (by omega : k - 1 ≤ n)
      rwa [show n - (k - 1) = n - k + 1 by omega] at h
    have hsp_k : symProfile f' k = symProfile f (n - k) :=
      symProfile_comp_not hf (by omega : k ≤ n)
    have hjump' : symProfile f' (k - 1) ≠ symProfile f' k := by
      rw [hsp_km1, hsp_k]; exact hhi_jump.symm
    rw [← hf'_deg, ← hg'_deg, ← hmul_assoc_rhs]
    cases h0 : symProfile f' (k - 1) <;> cases h1 : symProfile f' k
    · exact absurd (h0.trans h1.symm) hjump'
    · exact symmetric_comp_core_of_jump hC3B hCbel h3A h3B hbel hf'_sym g' hk1 h2k h0 h1
        (by rw [hf'_deg]; exact hpat_f) hg'_0 hQf_mem hQf_pa'
    · have hQn : (fun x => 1 - Q_f x) ∈ lowDegree ℝ (Fin (n * m)) (B_red * D_fg) ∧
          IsPromiseApprox (fun x => boolComp (fun z => !f' z) g' x = false)
            (fun x => boolComp (fun z => !f' z) g' x = true) (1 / 3) (fun x => 1 - Q_f x) := by
        refine ⟨Submodule.sub_mem _ (const_mem_lowDegree _ 1) hQf_mem,
          fun x => ⟨by linarith [(hQf_pa'.1 x).2], by linarith [(hQf_pa'.1 x).1]⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · have ht : boolComp f' g' x = true := by
            change (!boolComp f' g' x) = false at hx
            cases h : boolComp f' g' x
            · rw [h] at hx; cases hx
            · rfl
          linarith [hQf_pa'.2.2 x ht]
        · have hf0 : boolComp f' g' x = false := by
            change (!boolComp f' g' x) = true at hx
            cases h : boolComp f' g' x
            · rfl
            · rw [h] at hx; cases hx
          linarith [hQf_pa'.2.1 x hf0]
      rw [← approxDegree_not (1 / 3) f']
      exact symmetric_comp_core_of_jump hC3B hCbel h3A h3B hbel (isSymmetric_not hf'_sym) g'
        hk1 h2k (by rw [symProfile_not hf'_sym (by omega), h0]; rfl)
        (by rw [symProfile_not hf'_sym (by omega), h1]; rfl)
        (by rw [approxDegree_not, hf'_deg]; exact hpat_f) hg'_0 hQn.1 hQn.2
    · exact absurd (h0.trans h1.symm) hjump'

/-! ### Recursive `OR_t` and `AND_t`, and Unified Theorem 1.1(1) -/

/-- Recursive `d`-fold composition of `OR_t` equals `OR_{t^d}`. -/
theorem recBool_or {t : ℕ} (d : ℕ) :
    recBool (threshold t 1) d = threshold (t ^ d) 1 := by
  induction d with
  | zero =>
    funext x
    simp only [recBool_zero, threshold_one_right]
    symm
    cases hx : x ⟨0, Nat.one_pos⟩
    · simp only [decide_eq_false_iff_not, not_exists]
      intro i
      have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      rw [hi, hx]; decide
    · simp only [decide_eq_true_eq]
      exact ⟨⟨0, Nat.one_pos⟩, hx⟩
  | succ d ih =>
    funext x
    rw [recBool_succ, ih]
    change threshold (t ^ d) 1 (fun i => threshold t 1 (splitBlock (x : BitString (t ^ d * t)) i)) =
      threshold (t ^ (d + 1)) 1 x
    simp only [threshold_one_right]
    apply decide_eq_decide.2
    constructor
    · rintro ⟨i, hi⟩
      rw [decide_eq_true_eq] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨finProdFinEquiv (i, j), hj⟩
    · rintro ⟨k, hk⟩
      let k' : Fin (t ^ d * t) := k
      refine ⟨(finProdFinEquiv.symm k').1, decide_eq_true ⟨(finProdFinEquiv.symm k').2, ?_⟩⟩
      change x (finProdFinEquiv (finProdFinEquiv.symm k')) = true
      rw [finProdFinEquiv.apply_symm_apply k']
      exact hk

/-- Recursive `d`-fold composition of `AND_t` equals `AND_{t^d}`. -/
theorem recBool_and {t : ℕ} (d : ℕ) :
    recBool (threshold t t) d = threshold (t ^ d) (t ^ d) := by
  induction d with
  | zero =>
    funext x
    simp only [recBool_zero, threshold_self]
    symm
    cases hx : x ⟨0, Nat.one_pos⟩
    · simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨⟨0, Nat.one_pos⟩, by rw [hx]; decide⟩
    · simp only [decide_eq_true_eq]
      intro i
      have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      rw [hi, hx]
  | succ d ih =>
    funext x
    rw [recBool_succ, ih]
    change threshold (t ^ d) (t ^ d)
        (fun i => threshold t t (splitBlock (x : BitString (t ^ d * t)) i)) =
      threshold (t ^ (d + 1)) (t ^ (d + 1)) x
    simp only [threshold_self]
    apply decide_eq_decide.2
    constructor
    · intro hall k
      let k' : Fin (t ^ d * t) := k
      have hi := hall (finProdFinEquiv.symm k').1
      rw [decide_eq_true_eq] at hi
      have hj := hi (finProdFinEquiv.symm k').2
      change x (finProdFinEquiv (finProdFinEquiv.symm k')) = true at hj
      rwa [finProdFinEquiv.apply_symm_apply k'] at hj
    · intro hall i
      rw [decide_eq_true_eq]
      intro j
      exact hall (finProdFinEquiv (i, j))

/-- **Theorem 1.1 (part 1 — unified outer recursive function `f = h^d` for all `h`)**:
For every base function `h : {0,1}^t → {0,1}` (`t ≥ 2`) depending on all `t` variables
(including `OR_t` and `AND_t`), every depth `d`, and every inner function `g : {0,1}^m → {0,1}`,
`adeg(h^d) · adeg(g) ≤ C · t^{30 ⌈log₂(4 ⌈log₂(t^d + 1)⌉ + 11)⌉ + 162} · adeg(h^d ∘ g)`. -/
theorem theorem_1_1_outer :
    ∃ C : ℕ, 0 < C ∧ ∀ {t d m : ℕ}, 2 ≤ t →
      ∀ (h : BooleanFunction t) (g : BooleanFunction m),
        DependsOnAll h →
        approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
          C * t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (t ^ d + 1) + 11) + 162) *
            approxDegree (1 / 3) (boolComp (recBool h d) g) := by
  obtain ⟨C₁, hC₁, hnon⟩ := theorem_1_1_outer_non_and_or
  obtain ⟨C₂, hC₂, hsym⟩ := theorem_2_10_symmetric_outer
  refine ⟨max C₁ C₂, by positivity, fun {t d m} ht h g hdep => ?_⟩
  by_cases hor : h = threshold t 1
  · subst hor
    have hrec_sym : IsSymmetric (recBool (threshold t 1) d) := by
      rw [recBool_or d]; exact isSymmetric_threshold (t ^ d) 1
    have hbound := hsym (recBool (threshold t 1) d) g hrec_sym
    set L := Nat.clog 2 (t ^ d + 1)
    have hL_le : L + 1 ≤ t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) := by
      have h1 : L + 1 ≤ 4 * L + 11 := by omega
      have h2 : 4 * L + 11 ≤ 2 ^ Nat.clog 2 (4 * L + 11) :=
        Nat.le_pow_clog (by decide : 1 < 2) (4 * L + 11)
      have h3 : 2 ^ Nat.clog 2 (4 * L + 11) ≤ t ^ Nat.clog 2 (4 * L + 11) :=
        Nat.pow_le_pow_left ht _
      have h4 : t ^ Nat.clog 2 (4 * L + 11) ≤ t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact h1.trans (h2.trans (h3.trans h4))
    exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right C₁ C₂) hL_le))
  · by_cases hand : h = threshold t t
    · subst hand
      have hrec_sym : IsSymmetric (recBool (threshold t t) d) := by
        rw [recBool_and d]; exact isSymmetric_threshold (t ^ d) (t ^ d)
      have hbound := hsym (recBool (threshold t t) d) g hrec_sym
      set L := Nat.clog 2 (t ^ d + 1)
      have hL_le : L + 1 ≤ t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) := by
        have h1 : L + 1 ≤ 4 * L + 11 := by omega
        have h2 : 4 * L + 11 ≤ 2 ^ Nat.clog 2 (4 * L + 11) :=
          Nat.le_pow_clog (by decide : 1 < 2) (4 * L + 11)
        have h3 : 2 ^ Nat.clog 2 (4 * L + 11) ≤ t ^ Nat.clog 2 (4 * L + 11) :=
          Nat.pow_le_pow_left ht _
        have h4 : t ^ Nat.clog 2 (4 * L + 11) ≤ t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact h1.trans (h2.trans (h3.trans h4))
      exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right C₁ C₂) hL_le))
    · exact (hnon ht h g hdep hor hand).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left C₁ C₂)))

/-- Constant-arity `polylog(t^d)` form of unified Theorem 1.1(1) for all `h` depending on all
`t ≥ 2` variables (including `OR_t` and `AND_t`). -/
theorem theorem_1_1_outer_polylog {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ {d m : ℕ} (h : BooleanFunction t) (g : BooleanFunction m),
      DependsOnAll h →
      approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
        C * (Nat.clog 2 (t ^ d + 1) + 1) ^ (30 * Nat.clog 2 t) *
          approxDegree (1 / 3) (boolComp (recBool h d) g) := by
  obtain ⟨C₁, hC₁, hnon⟩ := theorem_1_1_outer_non_and_or_polylog ht
  obtain ⟨C₂, hC₂, hsym⟩ := theorem_2_10_symmetric_outer
  have hexp_pos : 1 ≤ 30 * Nat.clog 2 t := by
    have hclog : 1 ≤ Nat.clog 2 t := by
      have := Nat.le_pow_clog (by decide : 1 < 2) t
      by_contra h0
      have hz : Nat.clog 2 t = 0 := by omega
      rw [hz, pow_zero] at this; omega
    omega
  refine ⟨max C₁ C₂, by positivity, fun {d m} h g hdep => ?_⟩
  by_cases hor : h = threshold t 1
  · subst hor
    have hrec_sym : IsSymmetric (recBool (threshold t 1) d) := by
      rw [recBool_or d]; exact isSymmetric_threshold (t ^ d) 1
    have hbound := hsym (recBool (threshold t 1) d) g hrec_sym
    have hpow : Nat.clog 2 (t ^ d + 1) + 1 ≤
        (Nat.clog 2 (t ^ d + 1) + 1) ^ (30 * Nat.clog 2 t) :=
      Nat.le_self_pow (by omega) _
    exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right C₁ C₂) hpow))
  · by_cases hand : h = threshold t t
    · subst hand
      have hrec_sym : IsSymmetric (recBool (threshold t t) d) := by
        rw [recBool_and d]; exact isSymmetric_threshold (t ^ d) (t ^ d)
      have hbound := hsym (recBool (threshold t t) d) g hrec_sym
      have hpow : Nat.clog 2 (t ^ d + 1) + 1 ≤
          (Nat.clog 2 (t ^ d + 1) + 1) ^ (30 * Nat.clog 2 t) :=
        Nat.le_self_pow (by omega) _
      exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right C₁ C₂) hpow))
    · exact (hnon h g hdep hor hand).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left C₁ C₂)))

end Papers.arxiv_2407_08385
