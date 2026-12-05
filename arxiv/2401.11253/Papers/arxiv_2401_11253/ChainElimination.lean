module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2401_11253.ChainSplitting

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FinCases

/-!
# Fibonacci Elimination Degrees, Comb Models, and Four-Cycle Posets

Formalizes polynomial elimination on `(m + 1)`-block acyclic chains (`chainElimPoly`, exact
degree `Nat.fib (m + 1)` via `chainElimPoly_natDegree_eq_fib`), structural non-constructibility,
the four-block diagram, the nine-vertex comb diagram,
and the eight-vertex four-cycle orthomodular poset (`\label{f:4cycle}`, `egirth = 4`) from
Section 10 (lines 830–978) of `arXiv:2401.11253v1`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph Polynomial

section ChainEliminationAndNonConstructibility
/-- Recursive 5-tuple `(P_k, Q_k, D_k, P_{k-1}, D_{k-1})` in `ℝ[X]` eliminating the chain splitting
parameters `c_k = P_k(c_0) / D_k(c_0)` and `1 - c_k = Q_k(c_0) / D_k(c_0)`. -/
noncomputable def chainPolyRec (a b : ℕ → ℝ) : ℕ → ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X] × ℝ[X]
  | 0 => (Polynomial.X, 1 - Polynomial.X, 1, 0, 1)
  | k + 1 =>
    let (P, Q, D, Pp, Dp) := chainPolyRec a b k
    let R : ℝ[X] := if k = 0 then Polynomial.C (a 0)
      else Polynomial.C (a k) * Dp + Polynomial.C (b (k - 1)) * Pp
    let Dprev : ℝ[X] := if k = 0 then 1 else Dp
    let Q' : ℝ[X] := P * R - Polynomial.C (a (k + 1)) * Q * Dprev
    let D' : ℝ[X] := Polynomial.C (b (k + 1)) * Q * Dprev
    (D' - Q', Q', D', P, D)
/-- Univariate elimination polynomial for an `(m + 1)`-block acyclic chain: any split solution `c`
satisfies `(chainElimPoly a b).IsRoot (c 0)`, with exact degree `Nat.fib (m + 1)`. -/
noncomputable def chainElimPoly {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) : ℝ[X] :=
  -(chainPolyRec (fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else 1)
    (fun k ↦ if hk : k < m then b ⟨k, hk⟩ else 1) m).2.1
/-- Base step `chainPolyRec a b 0`. -/
theorem chainPolyRec_zero (a b : ℕ → ℝ) :
    chainPolyRec a b 0 = (Polynomial.X, 1 - Polynomial.X, 1, 0, 1) := by rfl
/-- Recursive step `chainPolyRec a b (k + 1)`. -/
theorem chainPolyRec_succ (a b : ℕ → ℝ) (k : ℕ) :
    chainPolyRec a b (k + 1) =
      let (P, Q, D, Pp, Dp) := chainPolyRec a b k
      let R : ℝ[X] := if k = 0 then Polynomial.C (a 0)
        else Polynomial.C (a k) * Dp + Polynomial.C (b (k - 1)) * Pp
      let Dprev : ℝ[X] := if k = 0 then 1 else Dp
      let Q' : ℝ[X] := P * R - Polynomial.C (a (k + 1)) * Q * Dprev
      let D' : ℝ[X] := Polynomial.C (b (k + 1)) * Q * Dprev
      (D' - Q', Q', D', P, D) := by rfl
/-- Unfolding lemma for `chainElimPoly`. -/
theorem chainElimPoly_def {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    chainElimPoly a b = -(chainPolyRec (fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else 1)
      (fun k ↦ if hk : k < m then b ⟨k, hk⟩ else 1) m).2.1 := by rfl
private abbrev PolyDS (p : ℝ[X]) (d : ℕ) (s : ℝ) : Prop :=
  p ≠ 0 ∧ p.natDegree = d ∧ 0 < s * p.leadingCoeff
private lemma polyDS_mul {p q : ℝ[X]} {dp dq : ℕ} {sp sq : ℝ}
    (hp : PolyDS p dp sp) (hq : PolyDS q dq sq) : PolyDS (p * q) (dp + dq) (sp * sq) :=
  ⟨mul_ne_zero hp.1 hq.1, by rw [Polynomial.natDegree_mul hp.1 hq.1, hp.2.1, hq.2.1], by
    rw [Polynomial.leadingCoeff_mul]; nlinarith [mul_pos hp.2.2 hq.2.2]⟩
private lemma polyDS_C_mul {c : ℝ} {p : ℝ[X]} {d : ℕ} {s : ℝ} (hc : 0 < c) (hp : PolyDS p d s) :
    PolyDS (Polynomial.C c * p) d s := by
  have hC0 := Polynomial.C_ne_zero.mpr hc.ne'
  exact ⟨mul_ne_zero hC0 hp.1,
    by rw [Polynomial.natDegree_mul hC0 hp.1, Polynomial.natDegree_C, zero_add, hp.2.1],
    by rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; nlinarith [mul_pos hc hp.2.2]⟩
private lemma polyDS_neg {p : ℝ[X]} {d : ℕ} {s : ℝ} (hp : PolyDS p d s) : PolyDS (-p) d (-s) :=
  ⟨neg_ne_zero.mpr hp.1, Polynomial.natDegree_neg p ▸ hp.2.1,
    by rw [Polynomial.leadingCoeff_neg]; linarith [hp.2.2]⟩
private lemma polyDS_add {p q : ℝ[X]} {d : ℕ} {s : ℝ} (hp : PolyDS p d s)
    (hq : q.natDegree < d ∨ PolyDS q d s) : PolyDS (p + q) d s := by
  rcases hq with hlt | hq
  · have hdl := Polynomial.degree_lt_degree (show q.natDegree < p.natDegree by omega)
    have hne : p + q ≠ 0 := fun h0 ↦ WithBot.coe_ne_bot <| by
      have h := (Polynomial.degree_add_eq_left_of_degree_lt hdl).symm
      rwa [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hp.1] at h
    exact ⟨hne, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hp.2.1],
      (Polynomial.leadingCoeff_add_of_degree_lt' hdl).symm ▸ hp.2.2⟩
  · have hdeg : p.degree = q.degree := by
      rw [Polynomial.degree_eq_natDegree hp.1, Polynomial.degree_eq_natDegree hq.1, hp.2.1, hq.2.1]
    have hlc : p.leadingCoeff + q.leadingCoeff ≠ 0 := fun h0 ↦ by
      linarith [hp.2.2, hq.2.2, show s * (p.leadingCoeff + q.leadingCoeff) = 0 by rw [h0, mul_zero]]
    have hda : (p + q).degree = p.degree := by
      have hmax := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero (p := p) (q := q)
        (by simpa [Polynomial.leadingCoeff, hp.2.1, hq.2.1] using hlc)
      rwa [hdeg, max_self, ← hdeg] at hmax
    have hne : p + q ≠ 0 := fun h0 ↦ WithBot.bot_ne_coe <| by
      rwa [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hp.1] at hda
    exact ⟨hne,
      by rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp.1] at hda
         exact (WithBot.coe_injective hda).trans hp.2.1,
      by rw [Polynomial.leadingCoeff_add_of_degree_eq hdeg hlc]; linarith [hp.2.2, hq.2.2]⟩
private lemma chainPolyRec_degree_sign {a b : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (n : ℕ) : let t := chainPolyRec a b n; let σ : ℕ → ℝ := fun j ↦ if j % 3 = 1 then -1 else 1
    let dd : ℕ → ℕ := fun j ↦ if j % 2 = 0 then Nat.fib (j + 1) - 1 else Nat.fib (j + 1)
    PolyDS t.1 (Nat.fib (n + 1)) (σ n) ∧ PolyDS t.2.1 (Nat.fib (n + 1)) (-σ n) ∧
    PolyDS t.2.2.1 (dd n) (σ n) ∧ (1 ≤ n →
      PolyDS t.2.2.2.1 (Nat.fib n) (σ (n - 1)) ∧ PolyDS t.2.2.2.2 (dd (n - 1)) (σ (n - 1))) := by
  set σ : ℕ → ℝ := fun j ↦ if j % 3 = 1 then -1 else 1
  set dd : ℕ → ℕ := fun j ↦ if j % 2 = 0 then Nat.fib (j + 1) - 1 else Nat.fib (j + 1)
  have hfp : ∀ j, 0 < Nat.fib (j + 1) := fun j ↦ Nat.fib_pos.mpr (Nat.succ_pos j)
  induction n with
  | zero =>
    refine ⟨⟨Polynomial.X_ne_zero, by simp [chainPolyRec, Nat.fib], by simp [chainPolyRec, σ]⟩,
      ?_, ⟨one_ne_zero, by simp [chainPolyRec, dd, Nat.fib], by simp [chainPolyRec, σ]⟩, by omega⟩
    rw [chainPolyRec, show (1 - Polynomial.X : ℝ[X]) = -Polynomial.X + Polynomial.C 1 by
      rw [Polynomial.C_1, sub_eq_add_neg, add_comm]]
    simpa [Nat.fib, σ] using polyDS_add
      (polyDS_neg (s := (1 : ℝ)) ⟨Polynomial.X_ne_zero, Polynomial.natDegree_X, by simp⟩)
      (Or.inl (by simp))
  | succ n ih =>
    rcases hrec : chainPolyRec a b n with ⟨P, Q, D, Pp, Dp⟩
    rw [hrec] at ih; obtain ⟨hP, hQ, hD, hprev⟩ := ih
    have hfs : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by rw [Nat.fib_add_two]; omega
    let R : ℝ[X] := if n = 0 then Polynomial.C (a 0)
      else Polynomial.C (a n) * Dp + Polynomial.C (b (n - 1)) * Pp
    let Dprev : ℝ[X] := if n = 0 then 1 else Dp
    let s0 : ℝ := if n = 0 then 1 else σ (n - 1)
    let dp : ℕ := if n % 2 = 0 then Nat.fib n else Nat.fib n - 1
    have hRD : PolyDS R (Nat.fib n) s0 ∧ PolyDS Dprev dp s0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp [R, Dprev, s0, dp, PolyDS, Nat.fib, (ha 0).ne', ha 0]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0; obtain ⟨hPp, hDp⟩ := hprev hn1
        have h1 := polyDS_C_mul (ha n) hDp; have h2 := polyDS_C_mul (hb (n - 1)) hPp
        have hdp : dd (n - 1) = dp := by
          dsimp [dd, dp]; rw [Nat.sub_add_cancel hn1]; split_ifs <;> simp_all <;> omega
        simp only [R, Dprev, s0, hn0, ↓reduceIte]; refine ⟨?_, hdp ▸ hDp⟩
        rw [add_comm]; refine polyDS_add h2 ?_
        by_cases hp : (n - 1) % 2 = 0
        · left; rw [h1.2.1]; have := hfp (n - 1); dsimp [dd]
          rw [Nat.sub_add_cancel hn1] at *; simp [hp]; omega
        · right; exact (show dd (n - 1) = Nat.fib n by
            dsimp [dd]; rw [Nat.sub_add_cancel hn1]; simp [hp]) ▸ h1
    have hsign : -(σ n * s0) = σ (n + 1) := by
      by_cases hn0 : n = 0; · subst hn0; simp [s0, σ]
      dsimp [s0, σ]; simp only [hn0, ↓reduceIte]
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
      · simp [h0, show (n - 1) % 3 = 2 by omega, show (n + 1) % 3 = 1 by omega]
      · simp [h1, show (n - 1) % 3 = 0 by omega, show (n + 1) % 3 = 2 by omega]
      · simp [h2, show (n - 1) % 3 = 1 by omega, show (n + 1) % 3 = 0 by omega]
    have hPR := polyDS_mul hP hRD.1; have hQD := polyDS_mul hQ hRD.2
    have hneg_aQD := polyDS_neg (polyDS_C_mul (ha (n + 1)) hQD)
    have hD'_raw := polyDS_C_mul (hb (n + 1)) hQD
    have hQ' : PolyDS (P * R - Polynomial.C (a (n + 1)) * Q * Dprev) (Nat.fib (n + 2))
        (-σ (n + 1)) := by
      rw [sub_eq_add_neg, mul_assoc, ← hsign, neg_neg]; refine polyDS_add (hfs ▸ hPR) ?_
      by_cases hp : n % 2 = 0
      · right; exact (show Nat.fib (n + 1) + dp = Nat.fib (n + 2) by simp [dp, hp, hfs]) ▸
          (show -((-σ n) * s0) = σ n * s0 by ring) ▸ hneg_aQD
      · left; rw [hneg_aQD.2.1]; have := hfp (n - 1)
        rw [Nat.sub_add_cancel (by omega)] at this; dsimp [dp]; simp [hp]; omega
    have hD'_deg : Nat.fib (n + 1) + dp = dd (n + 1) := by
      dsimp [dp, dd]; by_cases hp : n % 2 = 0
      · simp [hp, show ¬ (n + 1) % 2 = 0 by omega, hfs]
      · have := hfp (n - 1); rw [Nat.sub_add_cancel (by omega)] at this
        simp [hp, show (n + 1) % 2 = 0 by omega, hfs]; omega
    have hD' : PolyDS (Polynomial.C (b (n + 1)) * Q * Dprev) (dd (n + 1)) (σ (n + 1)) := by
      rw [mul_assoc, ← hsign, ← hD'_deg]
      exact ⟨hD'_raw.1, hD'_raw.2.1, by convert hD'_raw.2.2 using 2; ring⟩
    have hP' : PolyDS (Polynomial.C (b (n + 1)) * Q * Dprev -
        (P * R - Polynomial.C (a (n + 1)) * Q * Dprev)) (Nat.fib (n + 2)) (σ (n + 1)) := by
      rw [sub_eq_add_neg, add_comm]; refine polyDS_add (by simpa using polyDS_neg hQ') ?_
      by_cases hp : (n + 1) % 2 = 0
      · left; rw [hD'.2.1]; have := hfp (n + 1); dsimp [dd]; simp [hp, this]
      · right; exact (show dd (n + 1) = Nat.fib (n + 2) by dsimp [dd]; simp [hp]) ▸ hD'
    simpa only [chainPolyRec, hrec] using ⟨hP', hQ', hD', fun _ ↦ ⟨hP, hD⟩⟩
/-- **Exact Fibonacci degree theorem** (correcting Section 10, lines 831–832, 837): for every
`m : ℕ` and strictly positive `a, b`, `(chainElimPoly a b).natDegree = Nat.fib (m + 1)`. -/
theorem chainElimPoly_natDegree_eq_fib {m : ℕ} {a : Fin (m + 1) → ℝ}
    {b : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    chainElimPoly a b ≠ 0 ∧ (chainElimPoly a b).natDegree = Nat.fib (m + 1) := by
  have hdeg := (chainPolyRec_degree_sign (a := fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else 1)
    (b := fun k ↦ if hk : k < m then b ⟨k, hk⟩ else 1)
    (fun k ↦ by split_ifs with h; exacts [ha ⟨k, h⟩, zero_lt_one])
    (fun k ↦ by split_ifs with h; exacts [hb ⟨k, h⟩, zero_lt_one]) m).2.1
  exact ⟨neg_ne_zero.mpr hdeg.1, by rw [chainElimPoly, Polynomial.natDegree_neg]; exact hdeg.2.1⟩
/-- **Elimination soundness**: if `1 ≤ m` and `IsChainSplitSolution a b c`, then `c 0` is a root
of `chainElimPoly a b`. -/
theorem chainElimPoly_isRoot_of_isChainSplitSolution {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    {b c : Fin m → ℝ} (hsol : IsChainSplitSolution a b c) :
    (chainElimPoly a b).IsRoot (c ⟨0, hm⟩) := by
  let a' : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else 1
  let b' : ℕ → ℝ := fun k ↦ if hk : k < m then b ⟨k, hk⟩ else 1
  let x₀ : ℝ := c ⟨0, hm⟩
  have hstep : ∀ (k : ℕ) (hk : k < m) (P Q D Pp Dp : ℝ[X]),
      Polynomial.eval x₀ D * c ⟨k, hk⟩ = Polynomial.eval x₀ P →
      Polynomial.eval x₀ D * (1 - c ⟨k, hk⟩) = Polynomial.eval x₀ Q →
      (∀ _ : 0 < k, Polynomial.eval x₀ Dp * c ⟨k - 1, by omega⟩ = Polynomial.eval x₀ Pp) →
      Polynomial.eval x₀ (P * (if k = 0 then Polynomial.C (a' 0)
            else Polynomial.C (a' k) * Dp + Polynomial.C (b' (k - 1)) * Pp) -
          Polynomial.C (a' (k + 1)) * Q * (if k = 0 then 1 else Dp)) =
        Polynomial.eval x₀ (Q * (if k = 0 then 1 else Dp)) *
          (if h1 : k + 1 < m then (1 - c ⟨k + 1, h1⟩) * b' (k + 1) else 0) :=
    fun k hk P Q D Pp Dp hP hQ hPp ↦ by
      have hEq := (isChainSplitSolution_iff.mp hsol).2 ⟨k, hk⟩
      rw [chainRatio_def, chainRatio_def, prevSplit_succ, nextSplit_castSucc] at hEq
      have hL : prevSplit c b (⟨k, hk⟩ : Fin m).castSucc =
          if h0 : 0 < k then c ⟨k - 1, by omega⟩ * b' (k - 1) else 0 := by
        by_cases hk0 : k = 0
        · subst hk0; simp [show (⟨0, hk⟩ : Fin m).castSucc = 0 from Fin.ext rfl]
        · have hkm : k - 1 < m := by omega
          rw [show (⟨k, hk⟩ : Fin m).castSucc = (⟨k - 1, hkm⟩ : Fin m).succ from
            Fin.ext (by simp; omega), prevSplit_succ]; simp [Nat.pos_of_ne_zero hk0, b', hkm]
      have hR : nextSplit c b (⟨k, hk⟩ : Fin m).succ =
          if h1 : k + 1 < m then (1 - c ⟨k + 1, h1⟩) * b' (k + 1) else 0 := by
        by_cases h1 : k + 1 < m
        · rw [show (⟨k, hk⟩ : Fin m).succ = (⟨k + 1, h1⟩ : Fin m).castSucc from Fin.ext rfl,
            nextSplit_castSucc]; simp [h1, b']
        · rw [show (⟨k, hk⟩ : Fin m).succ = Fin.last m from Fin.ext (by simp; omega),
            nextSplit_last]; simp [h1]
      rw [hL, hR, show a (⟨k, hk⟩ : Fin m).succ = a' (k + 1) by simp [a', hk],
        show a (⟨k, hk⟩ : Fin m).castSucc = a' k by simp [a', hk.le]] at hEq
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, lt_self_iff_false, ↓reduceDIte, add_zero,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, mul_one] at hEq ⊢
        rw [← hP, ← hQ]; linear_combination -Polynomial.eval x₀ D * hEq
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0; have hPp' := hPp hpos
        simp only [hk0, ↓reduceIte, hpos, ↓reduceDIte, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C] at hEq ⊢
        rw [← hP, ← hQ, ← hPp']
        linear_combination -(Polynomial.eval x₀ D * Polynomial.eval x₀ Dp) * hEq
  have hind : ∀ (k : ℕ) (hk : k < m), let t := chainPolyRec a' b' k
      Polynomial.eval x₀ t.2.2.1 * c ⟨k, hk⟩ = Polynomial.eval x₀ t.1 ∧
      Polynomial.eval x₀ t.2.2.1 * (1 - c ⟨k, hk⟩) = Polynomial.eval x₀ t.2.1 ∧
      (∀ _ : 0 < k, Polynomial.eval x₀ t.2.2.2.2 * c ⟨k - 1, by omega⟩ =
        Polynomial.eval x₀ t.2.2.2.1) := fun k ↦ by
    induction k with
    | zero => intro hk; simp [chainPolyRec, x₀]
    | succ k ih =>
      intro hk1; obtain ⟨hP, hQ, hPp⟩ := ih (by omega)
      rcases hrec : chainPolyRec a' b' k with ⟨P, Q, D, Pp, Dp⟩; rw [hrec] at hP hQ hPp
      have hQ' := hstep k (by omega) P Q D Pp Dp hP hQ hPp
      simp only [hk1, ↓reduceDIte, Polynomial.eval_mul] at hQ'
      simp only [chainPolyRec, hrec, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hQ']
      exact ⟨by ring, by ring, fun _ ↦ hP⟩
  have hkm : m - 1 < m := by omega
  obtain ⟨hP, hQ, hPp⟩ := hind (m - 1) hkm
  rcases hrec : chainPolyRec a' b' (m - 1) with ⟨P, Q, D, Pp, Dp⟩; rw [hrec] at hP hQ hPp
  rw [Polynomial.IsRoot.def, chainElimPoly, Polynomial.eval_neg, neg_eq_zero]
  change Polynomial.eval x₀ (chainPolyRec a' b' m).2.1 = 0
  rw [congrArg (chainPolyRec a' b') (Nat.sub_add_cancel hm).symm]; simp only [chainPolyRec, hrec]
  simpa only [show ¬ (m - 1 + 1 < m) by omega, ↓reduceDIte, mul_zero] using
    hstep (m - 1) hkm P Q D Pp Dp hP hQ hPp
/-- Explicit elimination degrees for `m = 1` (`1`), `m = 2` (`2`), `m = 3` (`3`, Fig. 6), and
`m = 4` (`5`, correcting the paper's `deg = m` claim). -/
theorem chainElimPoly_natDegree_examples :
    (∀ (a : Fin 2 → ℝ) (b : Fin 1 → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      (chainElimPoly a b).natDegree = 1) ∧
    (∀ (a : Fin 3 → ℝ) (b : Fin 2 → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      (chainElimPoly a b).natDegree = 2) ∧
    (∀ (a : Fin 4 → ℝ) (b : Fin 3 → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      (chainElimPoly a b).natDegree = 3) ∧
    (∀ (a : Fin 5 → ℝ) (b : Fin 4 → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      (chainElimPoly a b).natDegree = 5) :=
  ⟨fun _ _ ha hb ↦ (chainElimPoly_natDegree_eq_fib ha hb).2,
   fun _ _ ha hb ↦ (chainElimPoly_natDegree_eq_fib ha hb).2,
   fun _ _ ha hb ↦ (chainElimPoly_natDegree_eq_fib ha hb).2,
   fun _ _ ha hb ↦ (chainElimPoly_natDegree_eq_fib ha hb).2⟩
/-- **Structural non-constructibility criterion**: every connected constructible hypergraph either
has a common outcome in every operation, or every operation meets at least two other operations. -/
theorem IsConstructible.sInter_nonempty_or_forall_edge_meets_two {α : Type*} {H : Hypergraph α}
    (hc : IsConstructible H) (hconn : H.IsConnected) :
    (⋂₀ E(H)).Nonempty ∨
      ∀ B ∈ E(H), ∃ B₁ ∈ E(H), ∃ B₂ ∈ E(H),
        B₁ ≠ B ∧ B₂ ≠ B ∧ B₁ ≠ B₂ ∧ (B ∩ B₁).Nonempty ∧ (B ∩ B₂).Nonempty := by
  induction hc with
  | classical _ hne => left; rw [classicalHypergraph_edgeSet, Set.sInter_singleton]; exact hne
  | @horizontalSum k hk H hdisj hH ih =>
    have hk1 : k = 1 := by
      by_contra hne; let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
      obtain ⟨x₀, hx₀⟩ := (hH i₀).isOutcomeHypergraph.vertexSet_nonempty
      obtain ⟨x₁, hx₁⟩ := (hH i₁).isOutcomeHypergraph.vertexSet_nonempty
      obtain ⟨w⟩ := (Hypergraph.isConnected_iff_exists_walk.mp hconn).2
        (by rw [horizontalSum_vertexSet]; exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ _, hx₀⟩)
        (by rw [horizontalSum_vertexSet]; exact Set.mem_iUnion₂.mpr ⟨i₁, Finset.mem_univ _, hx₁⟩)
      have hstay : ∀ {u v : α},
          (Papers.arxiv_2401_11253.horizontalSum Finset.univ H).Walk u v →
          u ∈ V(H i₀) → v ∈ V(H i₀) := fun w ↦ by
        induction w with
        | nil _ => exact id
        | @cons _ _ _ e he _ hv _ _ ihw =>
          intro hu₀; obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp (horizontalSum_edgeSet _ _ ▸ he)
          have hji : j = i₀ := by_contra fun hne' ↦ Set.disjoint_left.mp (hdisj hne')
            ((H j).mem_vertexSet_of_mem_edgeSet hj ‹_›) hu₀
          exact ihw (hji ▸ (H j).mem_vertexSet_of_mem_edgeSet hj hv)
      exact Set.disjoint_left.mp (hdisj (by simp [i₀, i₁, Fin.ext_iff])) (hstay w hx₀) hx₁
    subst hk1; rw [show Papers.arxiv_2401_11253.horizontalSum Finset.univ H = H 0 by
      ext x <;> simp [horizontalSum_vertexSet, horizontalSum_edgeSet]] at hconn ⊢
    exact ih 0 hconn
  | @directProd k hk H hdisj hH ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hEq : Papers.arxiv_2401_11253.directProd Finset.univ H = H 0 := by
        ext x; · simp [directProd_vertexSet]
        · simp only [mem_directProd_edgeSet_iff, Finset.mem_univ, forall_const, Set.iUnion_true]
          refine ⟨fun ⟨C, hC, h⟩ ↦ ?_,
            fun hx ↦ ⟨fun _ ↦ x, fun j ↦ Subsingleton.elim j 0 ▸ hx, by ext y; simp⟩⟩
          rw [show (⋃ j : Fin 1, C j) = C 0 by ext y; simp] at h; exact h ▸ hC 0
      rw [hEq] at hconn ⊢; exact ih 0 hconn
    · by_cases hone : ∃ i : Fin k, (⋂₀ E(H i)).Nonempty
      · left; obtain ⟨i, x, hx⟩ := hone; refine ⟨x, Set.mem_sInter.mpr fun B hB ↦ ?_⟩
        obtain ⟨C, hC, rfl⟩ := mem_directProd_edgeSet_iff.mp hB
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _,
          Set.mem_sInter.mp hx _ (hC i (Finset.mem_univ _))⟩
      · right; push Not at hone
        have htwo : ∀ i : Fin k, ∀ C ∈ E(H i), ∃ C' ∈ E(H i), C' ≠ C := fun i C hC ↦ by
          by_contra hnot; push Not at hnot
          obtain ⟨x, hx⟩ := (hH i).isOutcomeHypergraph.nonempty_of_mem_edgeSet hC
          have hxI : x ∈ ⋂₀ E(H i) := Set.mem_sInter.mpr fun B hB ↦ (hnot B hB).symm ▸ hx
          rw [hone i] at hxI; exact hxI
        let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
        have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
        intro B hB; obtain ⟨C, hC, rfl⟩ := mem_directProd_edgeSet_iff.mp hB
        obtain ⟨C₀', hC₀', hne₀⟩ := htwo i₀ (C i₀) (hC i₀ (Finset.mem_univ _))
        obtain ⟨C₁', hC₁', hne₁⟩ := htwo i₁ (C i₁) (hC i₁ (Finset.mem_univ _))
        let U (l : Fin k) (C' : Set α) := Function.update C l C'
        have hupd : ∀ (l : Fin k) {C' : Set α}, C' ∈ E(H l) →
            ∀ j ∈ (Finset.univ : Finset (Fin k)), U l C' j ∈ E(H j) := fun l {C'} hC' j _ ↦ by
          by_cases hj : j = l; · subst hj; simp [U, hC']
          · simp [U, hj, hC j (Finset.mem_univ _)]
        have hF₁ := hupd i₀ hC₀'; have hF₂ := hupd i₁ hC₁'
        have hueq : ∀ {G₁ G₂ : Fin k → Set α}, (∀ j, G₁ j ∈ E(H j)) → (∀ j, G₂ j ∈ E(H j)) →
            (⋃ j ∈ (Finset.univ : Finset (Fin k)), G₁ j) =
              (⋃ j ∈ (Finset.univ : Finset (Fin k)), G₂ j) → ∀ j, G₁ j = G₂ j := by
          have hs : ∀ {P Q : Fin k → Set α}, (∀ l, P l ∈ E(H l)) → (∀ l, Q l ∈ E(H l)) →
              (⋃ l ∈ (Finset.univ : Finset (Fin k)), P l) ⊆
              (⋃ l ∈ (Finset.univ : Finset (Fin k)), Q l) → ∀ j, P j ⊆ Q j :=
            fun hP hQ hsub j x hx ↦ by
              obtain ⟨l, _, hxl⟩ := Set.mem_iUnion₂.mp
                (hsub (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ _, hx⟩))
              exact (by_contra fun hne : l ≠ j ↦ Set.disjoint_left.mp (hdisj hne)
                ((H l).mem_vertexSet_of_mem_edgeSet (hQ l) hxl)
                ((H j).mem_vertexSet_of_mem_edgeSet (hP j) hx)) ▸ hxl
          intro _ _ h1 h2 heq j
          exact Set.Subset.antisymm (hs h1 h2 heq.subset j) (hs h2 h1 heq.symm.subset j)
        obtain ⟨x₁, hx₁⟩ := (hH i₁).isOutcomeHypergraph.nonempty_of_mem_edgeSet
          (hC i₁ (Finset.mem_univ _))
        obtain ⟨x₀, hx₀⟩ := (hH i₀).isOutcomeHypergraph.nonempty_of_mem_edgeSet
          (hC i₀ (Finset.mem_univ _))
        have hF₁' : ∀ j, U i₀ C₀' j ∈ E(H j) := fun j ↦ hF₁ j (Finset.mem_univ _)
        have hF₂' : ∀ j, U i₁ C₁' j ∈ E(H j) := fun j ↦ hF₂ j (Finset.mem_univ _)
        have hC' : ∀ j, C j ∈ E(H j) := fun j ↦ hC j (Finset.mem_univ _)
        refine ⟨⋃ j ∈ Finset.univ, U i₀ C₀' j, mem_directProd_edgeSet_iff.mpr ⟨_, hF₁, rfl⟩,
          ⋃ j ∈ Finset.univ, U i₁ C₁' j, mem_directProd_edgeSet_iff.mpr ⟨_, hF₂, rfl⟩,
          fun e ↦ hne₀ (by simpa [U] using hueq hF₁' hC' e i₀),
          fun e ↦ hne₁ (by simpa [U] using hueq hF₂' hC' e i₁),
          fun e ↦ hne₀ (by simpa [U, h01] using hueq hF₁' hF₂' e i₀),
          ⟨x₁, Set.mem_iUnion₂.mpr ⟨i₁, Finset.mem_univ _, hx₁⟩,
            Set.mem_iUnion₂.mpr ⟨i₁, Finset.mem_univ _, by simp [U, h01.symm, hx₁]⟩⟩,
          ⟨x₀, Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ _, hx₀⟩,
            Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_univ _, by simp [U, h01, hx₀]⟩⟩⟩
/-- Every `(m + 1)`-block chain with `m ≥ 2` (`≥ 3` blocks) is non-constructible. -/
theorem not_isConstructible_chainHypergraph {α : Type*} {m : ℕ} (hm : 2 ≤ m)
    {A : Fin (m + 1) → Set α} {y : Fin m → α} (h : IsChainBlocks A y) :
    ¬ IsConstructible (chainHypergraph A) := by
  intro hc
  rcases hc.sInter_nonempty_or_forall_edge_meets_two h.isConnected with ⟨x, hx⟩ | hall
  · exact Set.disjoint_left.mp (h.disjoint_of_add_two_le (i := 0) (j := ⟨2, by omega⟩) (by simp))
      (Set.mem_sInter.mp hx (A 0) (chainHypergraph_edgeSet A ▸ Set.mem_range_self 0))
      (Set.mem_sInter.mp hx (A ⟨2, by omega⟩) (chainHypergraph_edgeSet A ▸ Set.mem_range_self _))
  · rw [chainHypergraph_edgeSet] at hall
    obtain ⟨B₁, ⟨i₁, rfl⟩, B₂, ⟨i₂, rfl⟩, h10, h20, h12, hi₁, hi₂⟩ :=
      hall (A 0) (Set.mem_range_self 0)
    have h1 : ∀ {i : Fin (m + 1)}, A i ≠ A 0 → (A 0 ∩ A i).Nonempty → i.1 = 1 := fun {i} hne hi ↦ by
      have hi0 : i.1 ≠ 0 := fun hz ↦ hne (congrArg A (Fin.ext hz))
      by_contra hne1; exact Set.not_disjoint_iff_nonempty_inter.mpr hi
        (h.disjoint_of_add_two_le (i := 0) (j := i) (by simp; omega))
    exact h12 (congrArg A (Fin.ext ((h1 h10 hi₁).trans (h1 h20 hi₂).symm)))
/-- The four-block chain blocks of Fig. 6 on `Fin 9`. -/
def chainShortBlocks : Fin 4 → Set (Fin 9) := ![{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}]
/-- The four-block Greechie diagram of Fig. 6 (`\label{f:chain_short}`, degree `Nat.fib 4 = 3`). -/
def chainShortHypergraph : Hypergraph (Fin 9) := chainHypergraph chainShortBlocks
theorem isChainBlocks_chainShortBlocks :
    IsChainBlocks chainShortBlocks (![2, 4, 6] : Fin 3 → Fin 9) := by
  rw [isChainBlocks_iff]
  refine ⟨fun _ ↦ Set.toFinite _, fun i ↦ ?_, fun i j h ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> ext x <;> fin_cases x <;> simp [chainShortBlocks]
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all [chainShortBlocks, Set.disjoint_left]
  · fin_cases i
    · exact ⟨0, mem_chainInterior_iff.mpr ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩⟩
    · exact ⟨3, mem_chainInterior_iff.mpr ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩⟩
    · exact ⟨5, mem_chainInterior_iff.mpr ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩⟩
    · exact ⟨7, mem_chainInterior_iff.mpr ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩⟩
theorem isLinearGreechieOML_chainShortHypergraph : IsLinearGreechieOML chainShortHypergraph := by
  refine isLinearGreechieOML_chainHypergraph isChainBlocks_chainShortBlocks ?_ ?_
  · exact (Set.ncard_pair (show (0 : Fin 9) ≠ 1 by decide)).symm.trans_le (Set.ncard_le_ncard (by
      rintro x (rfl | rfl) <;> rw [mem_chainInterior_iff] <;> exact ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩) (Set.toFinite _))
  · exact (Set.ncard_pair (show (7 : Fin 9) ≠ 8 by decide)).symm.trans_le (Set.ncard_le_ncard (by
      rintro x (rfl | rfl) <;> rw [mem_chainInterior_iff] <;> exact ⟨by simp [chainShortBlocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chainShortBlocks]⟩) (Set.toFinite _))
theorem not_isConstructible_chainShortHypergraph : ¬ IsConstructible chainShortHypergraph :=
  not_isConstructible_chainHypergraph (by omega) isChainBlocks_chainShortBlocks
theorem existsUnique_probState_isMLE_chainShortHypergraph {n : Fin 9 → ℕ}
    (hn : ∀ x ∈ V(chainShortHypergraph), 0 < n x) :
    ∃! s : ProbState chainShortHypergraph, s.IsMLE n :=
  existsUnique_probState_isMLE_chainHypergraph isChainBlocks_chainShortBlocks hn
end ChainEliminationAndNonConstructibility

section CombAndFourCycle
private lemma hasBlockDiffTwo_of_isLinear_ncard_three {α : Type*} {H : Hypergraph α}
    (hlin : H.IsLinear) (h3 : ∀ B ∈ E(H), B.Finite ∧ B.ncard = 3) : HasBlockDiffTwo H := by
  classical
  rw [hasBlockDiffTwo_iff]; intro B₁ hB₁ B₂ hB₂ hne
  have h1 := (h3 B₁ hB₁).1; have h2 := (h3 B₂ hB₂).1
  have hinter : (h1.toFinset ∩ h2.toFinset).card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy ↦
    hlin.inter_subsingleton hB₁ hB₂ hne (by simpa using hx) (by simpa using hy)
  have hdiff : (B₁ \ B₂).ncard = (h1.toFinset \ h2.toFinset).card := by
    rw [Set.ncard_eq_toFinset_card _ h1.sdiff]; congr 1; ext x; simp
  have htot := Finset.card_sdiff_add_card_inter h1.toFinset h2.toFinset
  rw [← Set.ncard_eq_toFinset_card _ h1, (h3 B₁ hB₁).2] at htot; omega
private lemma fin_triple_ncard {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin N)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
private lemma existsUnique_isMLE_of_fin_triples {N : ℕ} {H : Hypergraph (Fin N)}
    (h3 : ∀ B ∈ E(H), B.ncard = 3) {n : Fin N → ℕ} (hn : ∀ x ∈ V(H), 0 < n x) :
    ∃! s : ProbState H, s.IsMLE n :=
  existsUnique_probState_isMLE_of_forall_pos (Set.toFinite _) hn
    ⟨fun _ ↦ (1 : ℝ) / 3, (isProb_iff_sum_toFinset (Set.toFinite _)).mpr
      ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun B hB ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card B _, h3 B hB]; norm_num⟩,
    fun _ _ ↦ by norm_num⟩
/-- The nine-vertex comb Greechie diagram of Fig. 8 (`\label{f:comb}`, lines 915–942). -/
def combHypergraph : Hypergraph (Fin 9) where
  vertexSet := Set.univ
  edgeSet := {{2, 3, 6}, {0, 1, 2}, {3, 4, 5}, {6, 7, 8}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
@[simp, grind =] theorem combHypergraph_vertexSet : V(combHypergraph) = Set.univ := by rfl
@[simp, grind =] theorem combHypergraph_edgeSet :
    E(combHypergraph) = {{2, 3, 6}, {0, 1, 2}, {3, 4, 5}, {6, 7, 8}} := by rfl
private lemma comb_disj :
    Disjoint ({0, 1, 2} : Set (Fin 9)) {3, 4, 5} ∧ Disjoint ({0, 1, 2} : Set (Fin 9)) {6, 7, 8} ∧
    Disjoint ({3, 4, 5} : Set (Fin 9)) {6, 7, 8} :=
  ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with rfl | rfl | rfl <;> simp at h2,
   Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with rfl | rfl | rfl <;> simp at h2,
   Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with rfl | rfl | rfl <;> simp at h2⟩
private lemma comb_pendant_neighbor {L B : Set (Fin 9)}
    (hL : L = {0, 1, 2} ∨ L = {3, 4, 5} ∨ L = {6, 7, 8})
    (hB : B ∈ E(combHypergraph)) (hne : B ≠ L) (hi : (L ∩ B).Nonempty) : B = {2, 3, 6} := by
  have hd := Set.not_disjoint_iff_nonempty_inter.mpr hi
  rcases hL with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;> first
    | rfl | exact absurd rfl hne | exact absurd comb_disj.1 hd | exact absurd comb_disj.2.1 hd
    | exact absurd comb_disj.2.2 hd | exact absurd comb_disj.1.symm hd
    | exact absurd comb_disj.2.1.symm hd | exact absurd comb_disj.2.2.symm hd
private lemma combHypergraph_isLinear : combHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def, combHypergraph_edgeSet]
  rintro B₁ (rfl | rfl | rfl | rfl) B₂ (rfl | rfl | rfl | rfl) hne <;> first
    | exact absurd rfl hne
    | exact fun x hx y hy ↦ by
        rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl <;> simp_all
theorem isAcyclic_combHypergraph : combHypergraph.IsAcyclic := by
  classical
  rw [Hypergraph.isAcyclic_def]; intro u w hw
  have h3 : 3 ≤ w.length := Hypergraph.le_egirth.mp
    (Hypergraph.three_le_egirth_iff_isLinear.mpr combHypergraph_isLinear) u w hw
  have hno_leaf : ∀ e ∈ w.edges, e = ({2, 3, 6} : Set (Fin 9)) := fun e he ↦ by
    rcases (combHypergraph_edgeSet ▸ w.mem_edgeSet_of_mem_edges he) with rfl | hL; · rfl
    obtain ⟨e₁, he₁, e₂, he₂, h1, h2, h12, hi₁, hi₂⟩ :=
      exists_two_other_edges_of_mem_edges_isCycle w hw h3 he
    exact (h12 ((comb_pendant_neighbor hL (w.mem_edgeSet_of_mem_edges he₁) h1 hi₁).trans
      (comb_pendant_neighbor hL (w.mem_edgeSet_of_mem_edges he₂) h2 hi₂).symm)).elim
  have hcard := Finset.card_le_card (show w.edges.toFinset ⊆ ({{2, 3, 6}} : Finset (Set (Fin 9)))
    from fun e he ↦ Finset.mem_singleton.mpr (hno_leaf e (List.mem_toFinset.mp he)))
  rw [List.toFinset_card_of_nodup hw.2.2, w.length_edges] at hcard; simp at hcard; omega
theorem isLinearGreechieOML_combHypergraph : IsLinearGreechieOML combHypergraph := by
  rw [isLinearGreechieOML_iff, isOutcomeHypergraph_iff]
  refine ⟨⟨Set.toFinite _, Set.univ_nonempty, ?_, ?_⟩, combHypergraph_isLinear,
    hasBlockDiffTwo_of_isLinear_ncard_three combHypergraph_isLinear ?_,
    Hypergraph.egirth_eq_top_iff_isAcyclic.mpr isAcyclic_combHypergraph ▸ le_top⟩
  · rintro B (rfl | rfl | rfl | rfl) <;>
      first | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨6, by decide⟩
  · ext x; simp only [combHypergraph_edgeSet, combHypergraph_vertexSet, Set.mem_sUnion,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> first
      | exact ⟨{0, 1, 2}, Or.inr (Or.inl rfl), by decide⟩
      | exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
      | exact ⟨{6, 7, 8}, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  · rintro B (rfl | rfl | rfl | rfl) <;>
      exact ⟨Set.toFinite _, fin_triple_ncard (by decide) (by decide) (by decide)⟩
theorem not_isConstructible_combHypergraph : ¬ IsConstructible combHypergraph := by
  intro hc
  have hconn : combHypergraph.IsConnected := by
    rw [Hypergraph.isConnected_def]; refine ⟨⟨2, Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
    have st : ∀ {e : Set (Fin 9)} {a b : Fin 9}, e ∈ E(combHypergraph) → a ∈ e → b ∈ e →
        combHypergraph.VertReachable a b := fun he ha hb ↦
      Hypergraph.VertReachable.of_mem_edgeSet he ha hb
    have hr : ∀ x : Fin 9, combHypergraph.VertReachable x 2 := fun x ↦ by
      fin_cases x <;> first
        | exact Hypergraph.VertReachable.refl (Set.mem_univ _)
        | exact st (e := {0, 1, 2}) (by simp) (by decide) (by decide)
        | exact st (e := {2, 3, 6}) (by simp) (by decide) (by decide)
        | exact (st (e := {3, 4, 5}) (b := 3) (by simp) (by decide) (by decide)).trans
            (st (e := {2, 3, 6}) (by simp) (by decide) (by decide))
        | exact (st (e := {6, 7, 8}) (b := 6) (by simp) (by decide) (by decide)).trans
            (st (e := {2, 3, 6}) (by simp) (by decide) (by decide))
    exact (hr u).trans (hr v).symm
  rcases hc.sInter_nonempty_or_forall_edge_meets_two hconn with ⟨x, hx⟩ | hall
  · exact Set.disjoint_left.mp comb_disj.1
      (Set.mem_sInter.mp hx {0, 1, 2} (by simp)) (Set.mem_sInter.mp hx {3, 4, 5} (by simp))
  · obtain ⟨B₁, hB₁, B₂, hB₂, h1, h2, h12, hi₁, hi₂⟩ := hall {0, 1, 2} (by simp)
    exact h12 ((comb_pendant_neighbor (Or.inl rfl) hB₁ h1 hi₁).trans
      (comb_pendant_neighbor (Or.inl rfl) hB₂ h2 hi₂).symm)
/-- `combHypergraph` cannot be represented as a linear chain (`IsChainBlocks`): its central block
`{2, 3, 6}` meets three distinct other operations. -/
theorem not_isChainBlocks_combHypergraph :
    ¬ ∃ (m : ℕ) (A : Fin (m + 1) → Set (Fin 9)) (y : Fin m → Fin 9),
      IsChainBlocks A y ∧ E(combHypergraph) = Set.range A := by
  rintro ⟨m, A, y, h, hE⟩
  have hm : ∀ B ∈ E(combHypergraph), ∃ i, A i = B := fun B hB ↦ by rwa [hE] at hB
  obtain ⟨i₀, hi₀⟩ := hm {2, 3, 6} (by simp); obtain ⟨i₁, hi₁⟩ := hm {0, 1, 2} (by simp)
  obtain ⟨i₂, hi₂⟩ := hm {3, 4, 5} (by simp); obtain ⟨i₃, hi₃⟩ := hm {6, 7, 8} (by simp)
  have hcl : ∀ i : Fin (m + 1), (A i₀ ∩ A i).Nonempty →
      i.1 + 1 = i₀.1 ∨ i.1 = i₀.1 ∨ i₀.1 + 1 = i.1 := fun i hi ↦ by
    by_contra hnot; push Not at hnot; have hnd := Set.not_disjoint_iff_nonempty_inter.mpr hi
    exact (Nat.lt_or_gt_of_ne hnot.2.1).elim
      (fun _ ↦ hnd (h.disjoint_of_add_two_le (by omega)).symm)
      (fun _ ↦ hnd (h.disjoint_of_add_two_le (by omega)))
  have hne : ∀ (i j : Fin (m + 1)) (x : Fin 9), x ∈ A i → x ∉ A j → i.1 ≠ j.1 :=
    fun i j x hi hj hv ↦ hj (congrArg A (Fin.ext hv) ▸ hi)
  have := hcl i₁ ⟨2, by simp [hi₀, hi₁]⟩; have := hcl i₂ ⟨3, by simp [hi₀, hi₂]⟩
  have := hcl i₃ ⟨6, by simp [hi₀, hi₃]⟩
  have := hne i₁ i₀ 0 (by simp [hi₁]) (by simp [hi₀])
  have := hne i₂ i₀ 4 (by simp [hi₂]) (by simp [hi₀])
  have := hne i₃ i₀ 7 (by simp [hi₃]) (by simp [hi₀])
  have := hne i₁ i₂ 0 (by simp [hi₁]) (by simp [hi₂])
  have := hne i₁ i₃ 0 (by simp [hi₁]) (by simp [hi₃])
  have := hne i₂ i₃ 4 (by simp [hi₂]) (by simp [hi₃]); omega
theorem existsUnique_probState_isMLE_combHypergraph {n : Fin 9 → ℕ}
    (hn : ∀ x ∈ V(combHypergraph), 0 < n x) : ∃! s : ProbState combHypergraph, s.IsMLE n :=
  existsUnique_isMLE_of_fin_triples (by
    rintro B (rfl | rfl | rfl | rfl) <;> exact fin_triple_ncard (by decide) (by decide) (by decide))
    hn
/-- The eight-vertex four-cycle Greechie diagram of Fig. 9 (`\label{f:4cycle}`, lines 916–977),
the smallest linear Greechie orthomodular poset that is not an orthomodular lattice. -/
def fourCycleHypergraph : Hypergraph (Fin 8) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
@[simp, grind =] theorem fourCycleHypergraph_vertexSet : V(fourCycleHypergraph) = Set.univ := by rfl
@[simp, grind =] theorem fourCycleHypergraph_edgeSet :
    E(fourCycleHypergraph) = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}} := by rfl
private lemma fourCycle_disj : Disjoint ({0, 1, 2} : Set (Fin 8)) {4, 5, 6} ∧
    Disjoint ({2, 3, 4} : Set (Fin 8)) {6, 7, 0} :=
  ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with rfl | rfl | rfl <;> simp at h2,
   Set.disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with rfl | rfl | rfl <;> simp at h2⟩
private lemma fourCycleHypergraph_isLinear : fourCycleHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def, fourCycleHypergraph_edgeSet]
  rintro B₁ (rfl | rfl | rfl | rfl) B₂ (rfl | rfl | rfl | rfl) hne <;> first
    | exact absurd rfl hne
    | exact fun x hx y hy ↦ by
        rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl <;> simp_all
/-- The extended Berge girth of `fourCycleHypergraph` is exactly `4`. -/
theorem fourCycleHypergraph_egirth : fourCycleHypergraph.egirth = 4 := by
  have hge : (4 : ℕ∞) ≤ fourCycleHypergraph.egirth := by
    change ((4 : ℕ) : ℕ∞) ≤ fourCycleHypergraph.egirth; rw [Hypergraph.le_egirth]; intro u w hw
    have h3 : 3 ≤ w.length := Hypergraph.le_egirth.mp
      (Hypergraph.three_le_egirth_iff_isLinear.mpr fourCycleHypergraph_isLinear) u w hw
    by_contra hlt; have hlen : w.length = 3 := by omega
    rcases w with _ | ⟨e₁, he₁, hu₁, hv₁, _, _ | ⟨e₂, he₂, hv₂, hz₂, _,
        _ | ⟨e₃, he₃, hz₃, hu₃, _, _ | _⟩⟩⟩ <;> simp at hlen
    have hed := hw.2.2; simp only [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_nil,
      List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hed
    obtain ⟨⟨h12, h13⟩, h23, -⟩ := hed
    have hb : ∀ {A B : Set (Fin 8)} {x : Fin 8}, Disjoint A B → x ∈ A → x ∈ B → False :=
      fun hd ha hb ↦ Set.disjoint_left.mp hd ha hb
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      rcases he₃ with rfl | rfl | rfl | rfl <;> first
      | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
      | exact hb fourCycle_disj.1 hv₁ hv₂ | exact hb fourCycle_disj.1.symm hv₁ hv₂
      | exact hb fourCycle_disj.2 hv₁ hv₂ | exact hb fourCycle_disj.2.symm hv₁ hv₂
      | exact hb fourCycle_disj.1 hz₂ hz₃ | exact hb fourCycle_disj.1.symm hz₂ hz₃
      | exact hb fourCycle_disj.2 hz₂ hz₃ | exact hb fourCycle_disj.2.symm hz₂ hz₃
      | exact hb fourCycle_disj.1 hu₁ hu₃ | exact hb fourCycle_disj.1.symm hu₁ hu₃
      | exact hb fourCycle_disj.2 hu₁ hu₃ | exact hb fourCycle_disj.2.symm hu₁ hu₃
  have hle : fourCycleHypergraph.egirth ≤ 4 := by
    let w : fourCycleHypergraph.Walk 0 0 :=
      Hypergraph.Walk.cons (v := 2) (e := {0, 1, 2}) (by simp) (by simp) (by simp) (by decide) <|
      Hypergraph.Walk.cons (v := 4) (e := {2, 3, 4}) (by simp) (by simp) (by simp) (by decide) <|
      Hypergraph.Walk.cons (v := 6) (e := {4, 5, 6}) (by simp) (by simp) (by simp) (by decide) <|
      Hypergraph.Walk.cons (v := 0) (e := {6, 7, 0}) (by simp) (by simp) (by simp) (by decide)
        (Hypergraph.Walk.nil (Set.mem_univ 0))
    have hcyc : w.IsCycle := by
      refine ⟨by decide, by decide, ?_⟩
      change ([({0, 1, 2} : Set (Fin 8)), {2, 3, 4}, {4, 5, 6}, {6, 7, 0}]).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun e ↦ by simpa using congrArg ((0 : Fin 8) ∈ ·) e,
        fun e ↦ by simpa using congrArg ((0 : Fin 8) ∈ ·) e,
        fun e ↦ by simpa using congrArg ((1 : Fin 8) ∈ ·) e⟩,
        ⟨fun e ↦ by simpa using congrArg ((2 : Fin 8) ∈ ·) e,
        fun e ↦ by simpa using congrArg ((2 : Fin 8) ∈ ·) e⟩,
        fun e ↦ by simpa using congrArg ((4 : Fin 8) ∈ ·) e⟩
    exact (iInf_le_of_le (0 : Fin 8) (iInf_le_of_le w (iInf_le _ hcyc))).trans_eq rfl
  exact le_antisymm hle hge
theorem isLinearGreechieOMP_fourCycleHypergraph : IsLinearGreechieOMP fourCycleHypergraph := by
  rw [isLinearGreechieOMP_iff, isOutcomeHypergraph_iff]
  refine ⟨⟨Set.toFinite _, Set.univ_nonempty, ?_, ?_⟩, fourCycleHypergraph_isLinear,
    hasBlockDiffTwo_of_isLinear_ncard_three fourCycleHypergraph_isLinear ?_,
    fourCycleHypergraph_egirth.symm.le⟩
  · rintro B (rfl | rfl | rfl | rfl) <;>
      first | exact ⟨0, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨4, by decide⟩
  · ext x; simp only [fourCycleHypergraph_edgeSet, fourCycleHypergraph_vertexSet, Set.mem_sUnion,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> first
      | exact ⟨{0, 1, 2}, Or.inl rfl, by decide⟩
      | exact ⟨{2, 3, 4}, Or.inr (Or.inl rfl), by decide⟩
      | exact ⟨{4, 5, 6}, Or.inr (Or.inr (Or.inl rfl)), by decide⟩
      | exact ⟨{6, 7, 0}, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  · rintro B (rfl | rfl | rfl | rfl) <;>
      exact ⟨Set.toFinite _, fin_triple_ncard (by decide) (by decide) (by decide)⟩
theorem not_isLinearGreechieOML_fourCycleHypergraph :
    ¬ IsLinearGreechieOML fourCycleHypergraph := fun h ↦ by
  have h5 := h.five_le_egirth; rw [fourCycleHypergraph_egirth] at h5; exact absurd h5 (by decide)
theorem existsUnique_probState_isMLE_fourCycleHypergraph {n : Fin 8 → ℕ}
    (hn : ∀ x ∈ V(fourCycleHypergraph), 0 < n x) :
    ∃! s : ProbState fourCycleHypergraph, s.IsMLE n :=
  existsUnique_isMLE_of_fin_triples (by
    rintro B (rfl | rfl | rfl | rfl) <;> exact fin_triple_ncard (by decide) (by decide) (by decide))
    hn
end CombAndFourCycle
end Papers.arxiv_2401_11253
