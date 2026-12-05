module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19012.MSRL

import Mathlib.Tactic.Linarith

/-!
# Strict Algorithmic Expressiveness of `For_est` over `M-SRL` (`arXiv:2402.19012`, Section 5)

This module formalizes Section 5 of `arXiv:2402.19012` together with the concrete inversion example
from Remark 2.3 (`main.tex:1027-1030`):

- **Remark 2.3 (`remark23_example_fwd_and_bwd`)**: concrete forward/backward execution of
  `from (i = -4 or 0) to (i = 1 or 0) { j += 1 }` and its syntactic inverse.
- **Definition 10 (`signTerm`) & Fact 2 (`fact2_sign_complexity`)**: `O(1)`-time, `O(1)`-space sign
  computation in `For_est`.
- **Listing 1 (`minPosTerm`), Listing 2 (`minNegTerm`), `minGenTerm`, and Proposition 1
  (`forest_optimal_minimum`)**: computing `min m n` for all `m, n : ℤ` in time `O(min(|m|, |n|))`.
- **Proposition 2 (`msrl_no_optimal_minimum`)**: single-variable obstinacy for `M-SRL` — no `M-SRL`
  program computes `min m n` in time `O(min(|m|, |n|))` (or indeed in time `g (min(|m|, |n|))` for
  any `g : ℕ → ℕ`, even when restricted to `ℕ`).
- **Theorem 4 (`forest_strictly_more_expressive_than_msrl`)**: `For_est` simulates every well-formed
  `M-SRL` program and is strictly algorithmically more expressive than `M-SRL`.
-/

namespace Papers.arxiv_2402_19012

public section

variable {V : Type*}

/-! ## Remark 2.3 Concrete Inversion Example -/

/-- The example term `from (i = -4 or 0) to (i = 1 or 0) { j += 1 }` from Remark 2.3
(`main.tex:1027-1030`). -/
def remark23Term {V : Type*} (i j : V) : ForestTerm V :=
  .fromTo i (.const (-4)) .false (.const 1) .false (.inc j (.const 1))

/-- Well-formedness of the Remark 2.3 example term whenever `i ≠ j`. -/
theorem remark23Term_isWF [DecidableEq V] {i j : V} (hij : i ≠ j) :
    (remark23Term i j).IsWF := by
  refine .fromTo (.inc (by simp)) ?_ (by simp) (by simp)
  simp [hij]

/-- Remark 2.3 (`main.tex:1027-1030`): starting from `σ i = -4` and `σ j = 2`, the term
`remark23Term i j` terminates in `σ[i ↦ 1, j ↦ 7]`, and its syntactic inverse recovers `σ`. -/
theorem remark23_example_fwd_and_bwd [DecidableEq V] {i j : V} (hij : i ≠ j)
    {σ : State V} (hi : σ i = -4) (hj : σ j = 2) :
    let σ' : State V := Function.update (Function.update σ i 1) j 7
    EvalF σ (remark23Term i j) (some σ') ∧ EvalF σ' (remark23Term i j).inv (some σ) := by
  have hiter : ∀ k : ℕ, k ≤ 5 → ∀ s : State V,
      s i = -4 + (5 - k : ℕ) → s j = 2 + (5 - k : ℕ) →
      EvalFExt (some s) (forwardLoopTerm i .false (.const 1) .false (.inc j (.const 1)))
        (some (Function.update (Function.update s i 1) j 7)) := by
    intro k
    induction k with
    | zero =>
        intro _ s hsi hsj
        have hEq : Function.update (Function.update s i 1) j 7 = s := by
          ext y
          by_cases hyj : y = j
          · subst hyj; rw [Function.update_self]; omega
          · by_cases hyi : y = i
            · subst hyi; rw [Function.update_of_ne hyj, Function.update_self]; omega
            · rw [Function.update_of_ne hyj, Function.update_of_ne hyi]
        rw [hEq]
        exact evalFExt_forwardLoop_base (Or.inl (by simp [hsi]))
    | succ k ih =>
        intro hk s hsi hsj
        have hinc : EvalF s (.inc j (.const 1)) (some (Function.update s j (s j + 1))) := by
          simpa only [evalA_const] using evalF_inc s j (.const 1)
        set s₁ : State V :=
          Function.update (Function.update s j (s j + 1)) i
            (Function.update s j (s j + 1) i + 1)
        have hrest := ih (by omega) s₁
          (by simp only [s₁]; rw [Function.update_self, Function.update_of_ne hij]; omega)
          (by simp only [s₁]; rw [Function.update_of_ne hij.symm, Function.update_self]; omega)
        have hupd : Function.update (Function.update s₁ i 1) j 7 =
            Function.update (Function.update s i 1) j 7 := by
          ext y
          by_cases hyj : y = j
          · subst hyj; rw [Function.update_self, Function.update_self]
          · by_cases hyi : y = i
            · subst hyi
              rw [Function.update_of_ne hyj, Function.update_self, Function.update_of_ne hyj,
                Function.update_self]
            · rw [Function.update_of_ne hyj, Function.update_of_ne hyi, Function.update_of_ne hyj,
                Function.update_of_ne hyi]
              simp only [s₁]
              rw [Function.update_of_ne hyi, Function.update_of_ne hyj]
        rw [hupd] at hrest
        exact evalFExt_forwardLoop_step (by simp; omega) (by simp) hinc (by simp) hrest
  have hfwd : EvalF σ (remark23Term i j)
      (some (Function.update (Function.update σ i 1) j 7)) := by
    refine evalF_fromTo_fwd (by simp) (by simp; omega) (by simp; omega) (Or.inl (by simp [hi])) ?_
    exact hiter 5 le_rfl σ (by omega) (by omega)
  exact ⟨hfwd, (forest_reversibility (remark23Term_isWF hij) σ _).mp hfwd⟩

/-! ## Definition 10 (`sign`) and Fact 2 (`O(1)` Time and Space) -/

/-- The three-valued sign of an integer (`main.tex:1261-1266`). -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Definition 10 (`definition:sign`, `main.tex:1249-1256`): `For_est` term computing the sign of
`x` in `O(1)` time and `O(1)` space into variables `i` and `s`. -/
def signTerm {V : Type*} (x i s : V) : ForestTerm V :=
  .fromTo i (.const 0) .false (.var x) (.not (.eq (.var s) (.const 0))) (.inc s (.const 1))

/-- Well-formedness of `signTerm` for pairwise distinct `x, i, s`. -/
theorem signTerm_isWF [DecidableEq V] {x i s : V}
    (hxi : x ≠ i) (hxs : x ≠ s) (his : i ≠ s) :
    (signTerm x i s).IsWF := by
  refine .fromTo (.inc (by simp)) ?_ (by simp) (by simp [hxi.symm])
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [AExpr.dom_const, AExpr.dom_var, Finset.union_empty, Finset.mem_union,
    Finset.mem_singleton] at hy1
  simp only [ForestTerm.wdom_inc, Finset.mem_singleton] at hy2
  rcases hy1 with rfl | rfl
  · exact his hy2
  · exact hxs hy2

/-- Exact variable domain of `signTerm`: `{x, i, s}`. -/
theorem signTerm_dom [DecidableEq V] (x i s : V) :
    (signTerm x i s).dom = {x, i, s} := by
  ext y
  simp [signTerm]
  tauto

/-- Write domain of `signTerm`: `{i, s}`. -/
theorem signTerm_wdom [DecidableEq V] (x i s : V) :
    (signTerm x i s).wdom = {i, s} := by
  ext y
  simp [signTerm]
  tauto

/-- Exact step-counted specification of `signTerm` (`main.tex:1258-1275`): from `σ i = 0, σ s = 0`,
`signTerm x i s` terminates in at most `15` steps with `σ[i ↦ intSign (σ x), s ↦ intSign (σ x)]`. -/
theorem signTerm_spec_steps [DecidableEq V] {x i s : V}
    (hxi : x ≠ i) (hxs : x ≠ s) (his : i ≠ s)
    {σ : State V} (hi : σ i = 0) (hs : σ s = 0) :
    ∃ t : ℕ, t ≤ 15 ∧
      EvalFStep σ (signTerm x i s)
        (some (Function.update (Function.update σ i (intSign (σ x))) s (intSign (σ x)))) t := by
  rcases lt_trichotomy (σ x) 0 with hneg | hzero | hpos
  · have hsign : intSign (σ x) = -1 := by
      have hnotpos : ¬ 0 < σ x := by omega
      simp [intSign, hnotpos, hneg]
    have hinv : (ForestTerm.inc s (.const 1)).inv = .dec s (.const 1) := ForestTerm.inv_inc s _
    set σ₁ : State V := Function.update σ i (σ i - 1)
    have hdec : EvalFStep σ₁ (ForestTerm.inc s (.const 1)).inv
        (some (Function.update σ₁ s (σ₁ s - 1))) 1 := by
      rw [hinv]
      simpa only [evalA_const] using evalFStep_dec σ₁ s (.const 1)
    set μ : State V := Function.update σ₁ s (σ₁ s - 1)
    have hμs : μ s = -1 := by
      simp only [μ, σ₁]
      rw [Function.update_self, Function.update_of_ne his.symm, hs]
      omega
    have hμeq : μ = Function.update (Function.update σ i (intSign (σ x))) s (intSign (σ x)) := by
      rw [hsign]
      ext y
      by_cases hys : y = s
      · subst hys; rw [Function.update_self, hμs]
      · by_cases hyi : y = i
        · subst hyi
          simp only [μ, σ₁]
          rw [Function.update_of_ne hys, Function.update_self, Function.update_of_ne hys,
            Function.update_self, hi]
          omega
        · simp only [μ, σ₁]
          rw [Function.update_of_ne hys, Function.update_of_ne hyi, Function.update_of_ne hys,
            Function.update_of_ne hyi]
    have hbase : EvalFExtStep (some μ)
        (backwardLoopTerm i .false (.var x) (.not (.eq (.var s) (.const 0)))
          (.inc s (.const 1))) (some μ) 2 := by
      refine evalFExtStep_backwardLoop_base (Or.inr ?_)
      simp [hμs]
    have hloop : EvalFExtStep (some σ)
        (backwardLoopTerm i .false (.var x) (.not (.eq (.var s) (.const 0)))
          (.inc s (.const 1))) (some μ) (1 + 2 + 6) :=
      evalFExtStep_backwardLoop_step (by simp [hi]; omega) (by simp [hs]) hdec (by simp) hbase
    have hstep := evalFStep_fromTo_bwd (e_u := .const 0) (by simp; omega) (by simp [hi]; omega)
      (by simp [hi]) (Or.inl (by simp [hi])) hloop
    rw [hμeq] at hstep
    exact ⟨_, by omega, hstep⟩
  · have hsign : intSign (σ x) = 0 := by simp [intSign, hzero]
    have hEq : Function.update (Function.update σ i (intSign (σ x))) s (intSign (σ x)) = σ := by
      rw [hsign]
      ext y
      by_cases hys : y = s
      · subst hys; rw [Function.update_self, hs]
      · by_cases hyi : y = i
        · subst hyi; rw [Function.update_of_ne hys, Function.update_self, hi]
        · rw [Function.update_of_ne hys, Function.update_of_ne hyi]
    have hbase : EvalFExtStep (some σ)
        (forwardLoopTerm i .false (.var x) (.not (.eq (.var s) (.const 0)))
          (.inc s (.const 1))) (some σ) 2 :=
      evalFExtStep_forwardLoop_base (Or.inl (by simp [hi, hzero]))
    have hstep := evalFStep_fromTo_fwd (e_u := .const 0) (by simp [hzero]) (by simp [hi])
      (by simp [hi, hzero]) (Or.inl (by simp [hi])) hbase
    rw [hEq]
    exact ⟨_, by omega, hstep⟩
  · have hsign : intSign (σ x) = 1 := by simp [intSign, hpos]
    have hinc : EvalFStep σ (.inc s (.const 1)) (some (Function.update σ s (σ s + 1))) 1 := by
      simpa only [evalA_const] using evalFStep_inc σ s (.const 1)
    set μ : State V := Function.update σ s (σ s + 1)
    set μ₁ : State V := Function.update μ i (μ i + 1)
    have hμ₁s : μ₁ s = 1 := by
      simp only [μ₁, μ]
      rw [Function.update_of_ne his.symm, Function.update_self, hs]
      omega
    have hμ₁eq : μ₁ = Function.update (Function.update σ i (intSign (σ x))) s (intSign (σ x)) := by
      rw [hsign]
      ext y
      by_cases hys : y = s
      · subst hys; rw [Function.update_self, hμ₁s]
      · by_cases hyi : y = i
        · subst hyi
          simp only [μ₁, μ]
          rw [Function.update_self, Function.update_of_ne his, hi, Function.update_of_ne his,
            Function.update_self]
          omega
        · simp only [μ₁, μ]
          rw [Function.update_of_ne hyi, Function.update_of_ne hys, Function.update_of_ne hys,
            Function.update_of_ne hyi]
    have hbase : EvalFExtStep (some μ₁)
        (forwardLoopTerm i .false (.var x) (.not (.eq (.var s) (.const 0)))
          (.inc s (.const 1))) (some μ₁) 2 := by
      refine evalFExtStep_forwardLoop_base (Or.inr ?_)
      simp [hμ₁s]
    have hloop : EvalFExtStep (some σ)
        (forwardLoopTerm i .false (.var x) (.not (.eq (.var s) (.const 0)))
          (.inc s (.const 1))) (some μ₁) (1 + 2 + 6) :=
      evalFExtStep_forwardLoop_step (by simp [hi]; omega) (by simp [hs]) hinc (by simp) hbase
    have hstep := evalFStep_fromTo_fwd (e_u := .const 0) (by simp; omega) (by simp [hi])
      (by simp [hi]; omega) (Or.inl (by simp [hi])) hloop
    rw [hμ₁eq] at hstep
    exact ⟨_, by omega, hstep⟩

/-- **Fact 2 (`main.tex:1272-1275`)**: both time and space complexities of `signTerm` are `O(1)`:
it uses `3` variables, runs in `≤ 15` steps independent of `σ x`, and stores only values in
`{-1, 0, 1}` in its auxiliary registers `i, s`. -/
theorem fact2_sign_complexity [DecidableEq V] {x i s : V}
    (hxi : x ≠ i) (hxs : x ≠ s) (his : i ≠ s) :
    (signTerm x i s).IsWF ∧
    (signTerm x i s).dom.card = 3 ∧
    ∀ (σ : State V), σ i = 0 → σ s = 0 →
      ∃ (τ : State V) (t : ℕ),
        EvalFStep σ (signTerm x i s) (some τ) t ∧
        t ≤ 15 ∧
        τ i = intSign (σ x) ∧ τ s = intSign (σ x) ∧
        (τ i).natAbs ≤ 1 ∧ (τ s).natAbs ≤ 1 := by
  refine ⟨signTerm_isWF hxi hxs his, ?_, fun σ hi hs => ?_⟩
  · rw [signTerm_dom]
    have h1 : x ∉ ({i, s} : Finset V) := by simp [hxi, hxs]
    have h2 : i ∉ ({s} : Finset V) := by simp [his]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  · rcases signTerm_spec_steps hxi hxs his hi hs with ⟨t, ht, hev⟩
    refine ⟨_, t, hev, ht, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne his, Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne his, Function.update_self]
      simp only [intSign]
      split_ifs <;> omega
    · rw [Function.update_self]
      simp only [intSign]
      split_ifs <;> omega

/-! ## Listing 1 (`minPos`), Listing 2 (`minNeg`), `minGen`, and Proposition 1 -/

/-- Listing 1 (`listing:Minimum minimumF in forest`, `main.tex:432-443`): `For_est` term
computing `min m n` for `m, n ≥ 0` in `O(min(m, n))` steps. -/
def minPosTerm {V : Type*} (x y minV i found : V) : ForestTerm V :=
  .seq (.inc minV (.var x))
    (.fromTo i (.const 0) .false (.var x) (.eq (.var found) (.const 1))
      (.ite (.eq (.var i) (.var y))
        (.seq (.dec minV (.var x)) (.seq (.inc minV (.var y)) (.inc found (.const 1))))
        .skip))

/-- Well-formedness of `minPosTerm` for pairwise distinct `x, y, minV, i, found`. -/
theorem minPosTerm_isWF [DecidableEq V] {x y minV i found : V}
    (hxm : x ≠ minV) (hxi : x ≠ i) (hxf : x ≠ found)
    (hym : y ≠ minV) (hyf : y ≠ found)
    (hmi : minV ≠ i) (hif : i ≠ found) :
    (minPosTerm x y minV i found).IsWF := by
  have hbody : (ForestTerm.ite (.eq (.var i) (.var y))
      (.seq (.dec minV (.var x)) (.seq (.inc minV (.var y)) (.inc found (.const 1))))
      .skip).IsWF := by
    refine .ite (.seq (.dec (by simp [hxm.symm]))
      (.seq (.inc (by simp [hym.symm])) (.inc (by simp)))) .skip ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [BExpr.dom_eq, AExpr.dom_var, Finset.mem_union, Finset.mem_singleton] at hz1
    simp only [ForestTerm.wdom_seq, ForestTerm.wdom_dec, ForestTerm.wdom_inc, ForestTerm.wdom_skip,
      Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
      first | exact hmi rfl | exact hif rfl | exact hym rfl | exact hyf rfl
  refine .seq (.inc (by simp [hxm.symm])) (.fromTo hbody ?_ (by simp) (by simp [hxi.symm]))
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [AExpr.dom_const, AExpr.dom_var, Finset.union_empty, Finset.mem_union,
    Finset.mem_singleton] at hz1
  simp only [ForestTerm.wdom_ite, ForestTerm.wdom_seq, ForestTerm.wdom_dec, ForestTerm.wdom_inc,
    ForestTerm.wdom_skip, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
    first | exact hmi rfl | exact hif rfl | exact hxm rfl | exact hxf rfl

/-- Step-counted specification of `minPosTerm` for `m, n ≥ 0`: computes `min m n` in at most
`8 * min m.natAbs n.natAbs + 22` steps. -/
theorem minPosTerm_spec_steps [DecidableEq V] {x y minV i found : V}
    (hxm : x ≠ minV) (hxi : x ≠ i)
    (hym : y ≠ minV) (hyi : y ≠ i)
    (hmi : minV ≠ i) (hmf : minV ≠ found) (hif : i ≠ found)
    {σ : State V} {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hx : σ x = m) (hy : σ y = n) (hmin : σ minV = 0) (hi : σ i = 0) (hf : σ found = 0) :
    ∃ (τ : State V) (t : ℕ),
      EvalFStep σ (minPosTerm x y minV i found) (some τ) t ∧
      τ minV = min m n ∧ t ≤ 8 * min m.natAbs n.natAbs + 22 := by
  let body : ForestTerm V :=
    .ite (.eq (.var i) (.var y))
      (.seq (.dec minV (.var x)) (.seq (.inc minV (.var y)) (.inc found (.const 1))))
      .skip
  have hloop : ∀ d : ℕ, ∀ s : State V,
      s x = m → s y = n → s minV = m → s found = 0 →
      0 ≤ s i → s i ≤ min m n → (min m n - s i).toNat = d →
      ∃ (τ : State V) (t : ℕ),
        EvalFExtStep (some s)
          (forwardLoopTerm i .false (.var x) (.eq (.var found) (.const 1)) body) (some τ) t ∧
        τ minV = min m n ∧ t ≤ 8 * d + 14 := by
    intro d
    induction d with
    | zero =>
        intro s hsx hsy hsmin hsf hsi0 hsimin hd
        have hsi_eq : s i = min m n := by omega
        by_cases hmn : m ≤ n
        · have hmin_eq : min m n = m := min_eq_left hmn
          refine ⟨s, 2, evalFExtStep_forwardLoop_base (Or.inl ?_), by omega, by omega⟩
          simp [hsi_eq, hmin_eq, hsx]
        · have hmin_eq : min m n = n := min_eq_right (by omega)
          have hdec : EvalFStep s (.dec minV (.var x))
              (some (Function.update s minV (s minV - m))) 1 := by
            have h := evalFStep_dec s minV (.var x)
            simpa only [evalA_var, hsx] using h
          set s₁ : State V := Function.update s minV (s minV - m)
          have hinc1 : EvalFStep s₁ (.inc minV (.var y))
              (some (Function.update s₁ minV (s₁ minV + n))) 1 := by
            have h := evalFStep_inc s₁ minV (.var y)
            have hs₁y : s₁ y = n := by
              simp only [s₁]; rw [Function.update_of_ne hym, hsy]
            simpa only [evalA_var, hs₁y] using h
          set s₂ : State V := Function.update s₁ minV (s₁ minV + n)
          have hinc2 : EvalFStep s₂ (.inc found (.const 1))
              (some (Function.update s₂ found (s₂ found + 1))) 1 := by
            simpa only [evalA_const] using evalFStep_inc s₂ found (.const 1)
          set μ : State V := Function.update s₂ found (s₂ found + 1)
          have hbodyStep : EvalFStep s body (some μ) (((1 + ((1 + 1 + 1)) + 1)) + 1) :=
            evalFStep_ite_true (by simp [hsi_eq, hmin_eq, hsy])
              (evalFStep_seq_some hdec (evalFStep_seq_some hinc1 hinc2))
          set μ₁ : State V := Function.update μ i (μ i + 1)
          have hμ₁f : μ₁ found = 1 := by
            simp only [μ₁, μ, s₂, s₁]
            rw [Function.update_of_ne hif.symm, Function.update_self,
              Function.update_of_ne hmf.symm, Function.update_of_ne hmf.symm, hsf]
            omega
          have hμ₁min : μ₁ minV = min m n := by
            simp only [μ₁, μ, s₂, s₁]
            rw [Function.update_of_ne hmi, Function.update_of_ne hmf, Function.update_self,
              Function.update_self, hsmin, hmin_eq]
            omega
          have hbase : EvalFExtStep (some μ₁)
              (forwardLoopTerm i .false (.var x) (.eq (.var found) (.const 1)) body)
              (some μ₁) 2 :=
            evalFExtStep_forwardLoop_base (Or.inr (by simp [hμ₁f]))
          have hstep := evalFExtStep_forwardLoop_step
            (by simp [hsi_eq, hmin_eq, hsx]; omega) (by simp [hsf]) hbodyStep (by simp) hbase
          exact ⟨μ₁, _, hstep, hμ₁min, by omega⟩
    | succ d ih =>
        intro s hsx hsy hsmin hsf hsi0 hsimin hd
        have hlt : s i < min m n := by omega
        have hbodyStep : EvalFStep s body (some s) (1 + 1) :=
          evalFStep_ite_false (by simp [hsy]; omega) (evalFStep_skip s)
        set s₁ : State V := Function.update s i (s i + 1)
        rcases ih s₁
            (by simp only [s₁]; rw [Function.update_of_ne hxi, hsx])
            (by simp only [s₁]; rw [Function.update_of_ne hyi, hsy])
            (by simp only [s₁]; rw [Function.update_of_ne hmi, hsmin])
            (by simp only [s₁]; rw [Function.update_of_ne hif.symm, hsf])
            (by simp only [s₁]; rw [Function.update_self]; omega)
            (by simp only [s₁]; rw [Function.update_self]; omega)
            (by simp only [s₁]; rw [Function.update_self]; omega) with
          ⟨τ, trest, hrest, hτmin, htrest⟩
        have hstep := evalFExtStep_forwardLoop_step
          (by simp [hsx]; omega) (by simp [hsf]) hbodyStep (by simp) hrest
        exact ⟨τ, _, hstep, hτmin, by omega⟩
  have hinit : EvalFStep σ (.inc minV (.var x)) (some (Function.update σ minV (σ minV + m))) 1 := by
    have h := evalFStep_inc σ minV (.var x)
    simpa only [evalA_var, hx] using h
  set σ₀ : State V := Function.update σ minV (σ minV + m)
  rcases hloop (min m n).toNat σ₀
      (by simp only [σ₀]; rw [Function.update_of_ne hxm, hx])
      (by simp only [σ₀]; rw [Function.update_of_ne hym, hy])
      (by simp only [σ₀]; rw [Function.update_self, hmin, zero_add])
      (by simp only [σ₀]; rw [Function.update_of_ne hmf.symm, hf])
      (by simp only [σ₀]; rw [Function.update_of_ne hmi.symm, hi])
      (by simp only [σ₀]; rw [Function.update_of_ne hmi.symm, hi]; exact le_min hm hn)
      (by simp only [σ₀]; rw [Function.update_of_ne hmi.symm, hi, sub_zero]) with
    ⟨τ, tloop, hloopStep, hτmin, htloop⟩
  have hfromTo := evalFStep_fromTo_fwd (e_u := .const 0)
    (by simp only [evalA_const, evalA_var, σ₀]; rw [Function.update_of_ne hxm, hx]; exact hm)
    (by simp only [evalA_const, σ₀]; rw [Function.update_of_ne hmi.symm, hi])
    (by simp only [evalA_var, σ₀]; rw [Function.update_of_ne hmi.symm, hi,
      Function.update_of_ne hxm, hx]; exact hm)
    (Or.inl (by simp only [evalA_const, σ₀]; rw [Function.update_of_ne hmi.symm, hi]))
    hloopStep
  have hfull := evalFStep_seq_some hinit hfromTo
  have hnatEq : (min m n).toNat = min m.natAbs n.natAbs := by omega
  exact ⟨τ, _, hfull, hτmin, by omega⟩

/-- Listing 2 (`listing:minimum between two negatives`, `main.tex:1281-1291`): `For_est` term
computing `min m n` for `m, n ≤ 0` in `O(min(|m|, |n|))` steps. -/
def minNegTerm {V : Type*} (x y minV i found : V) : ForestTerm V :=
  .seq (.inc minV (.var y))
    (.fromTo i (.const 0) .false (.sub (.const 0) (.var x)) (.eq (.var found) (.const 1))
      (.ite (.eq (.var i) (.sub (.const 0) (.var y)))
        (.seq (.dec minV (.var y)) (.seq (.inc minV (.var x)) (.inc found (.const 1))))
        .skip))

/-- Well-formedness of `minNegTerm` for pairwise distinct `x, y, minV, i, found`. -/
theorem minNegTerm_isWF [DecidableEq V] {x y minV i found : V}
    (hxm : x ≠ minV) (hxi : x ≠ i) (hxf : x ≠ found)
    (hym : y ≠ minV) (hyf : y ≠ found)
    (hmi : minV ≠ i) (hif : i ≠ found) :
    (minNegTerm x y minV i found).IsWF := by
  have hbody : (ForestTerm.ite (.eq (.var i) (.sub (.const 0) (.var y)))
      (.seq (.dec minV (.var y)) (.seq (.inc minV (.var x)) (.inc found (.const 1))))
      .skip).IsWF := by
    refine .ite (.seq (.dec (by simp [hym.symm]))
      (.seq (.inc (by simp [hxm.symm])) (.inc (by simp)))) .skip ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [BExpr.dom_eq, AExpr.dom_var, AExpr.dom_sub, AExpr.dom_const,
      Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at hz1
    simp only [ForestTerm.wdom_seq, ForestTerm.wdom_dec, ForestTerm.wdom_inc, ForestTerm.wdom_skip,
      Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
      first | exact hmi rfl | exact hif rfl | exact hym rfl | exact hyf rfl
  refine .seq (.inc (by simp [hym.symm])) (.fromTo hbody ?_ (by simp) (by simp [hxi.symm]))
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [AExpr.dom_sub, AExpr.dom_const, AExpr.dom_var, Finset.empty_union, Finset.union_empty,
    Finset.mem_union, Finset.mem_singleton] at hz1
  simp only [ForestTerm.wdom_ite, ForestTerm.wdom_seq, ForestTerm.wdom_dec, ForestTerm.wdom_inc,
    ForestTerm.wdom_skip, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
    or_false] at hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;>
    first | exact hmi rfl | exact hif rfl | exact hxm rfl | exact hxf rfl

/-- Step-counted specification of `minNegTerm` for `m, n ≤ 0`: computes `min m n` in at most
`8 * min m.natAbs n.natAbs + 22` steps. -/
theorem minNegTerm_spec_steps [DecidableEq V] {x y minV i found : V}
    (hxm : x ≠ minV) (hxi : x ≠ i)
    (hym : y ≠ minV) (hyi : y ≠ i)
    (hmi : minV ≠ i) (hmf : minV ≠ found) (hif : i ≠ found)
    {σ : State V} {m n : ℤ} (hm : m ≤ 0) (hn : n ≤ 0)
    (hx : σ x = m) (hy : σ y = n) (hmin : σ minV = 0) (hi : σ i = 0) (hf : σ found = 0) :
    ∃ (τ : State V) (t : ℕ),
      EvalFStep σ (minNegTerm x y minV i found) (some τ) t ∧
      τ minV = min m n ∧ t ≤ 8 * min m.natAbs n.natAbs + 22 := by
  let body : ForestTerm V :=
    .ite (.eq (.var i) (.sub (.const 0) (.var y)))
      (.seq (.dec minV (.var y)) (.seq (.inc minV (.var x)) (.inc found (.const 1))))
      .skip
  have hloop : ∀ d : ℕ, ∀ s : State V,
      s x = m → s y = n → s minV = n → s found = 0 →
      0 ≤ s i → s i ≤ min (-m) (-n) → (min (-m) (-n) - s i).toNat = d →
      ∃ (τ : State V) (t : ℕ),
        EvalFExtStep (some s)
          (forwardLoopTerm i .false (.sub (.const 0) (.var x)) (.eq (.var found) (.const 1)) body)
          (some τ) t ∧
        τ minV = min m n ∧ t ≤ 8 * d + 14 := by
    intro d
    induction d with
    | zero =>
        intro s hsx hsy hsmin hsf hsi0 hsimin hd
        have hsi_eq : s i = min (-m) (-n) := by omega
        by_cases hnm : n ≤ m
        · have hmin_eq : min (-m) (-n) = -m := min_eq_left (by omega)
          have hmin_mn : min m n = n := min_eq_right hnm
          refine ⟨s, 2, evalFExtStep_forwardLoop_base (Or.inl ?_), by omega, by omega⟩
          simp [hsi_eq, hmin_eq, hsx]
        · have hmin_eq : min (-m) (-n) = -n := min_eq_right (by omega)
          have hmin_mn : min m n = m := min_eq_left (by omega)
          have hdec : EvalFStep s (.dec minV (.var y))
              (some (Function.update s minV (s minV - n))) 1 := by
            have h := evalFStep_dec s minV (.var y)
            simpa only [evalA_var, hsy] using h
          set s₁ : State V := Function.update s minV (s minV - n)
          have hinc1 : EvalFStep s₁ (.inc minV (.var x))
              (some (Function.update s₁ minV (s₁ minV + m))) 1 := by
            have h := evalFStep_inc s₁ minV (.var x)
            have hs₁x : s₁ x = m := by
              simp only [s₁]; rw [Function.update_of_ne hxm, hsx]
            simpa only [evalA_var, hs₁x] using h
          set s₂ : State V := Function.update s₁ minV (s₁ minV + m)
          have hinc2 : EvalFStep s₂ (.inc found (.const 1))
              (some (Function.update s₂ found (s₂ found + 1))) 1 := by
            simpa only [evalA_const] using evalFStep_inc s₂ found (.const 1)
          set μ : State V := Function.update s₂ found (s₂ found + 1)
          have hbodyStep : EvalFStep s body (some μ) (((1 + ((1 + 1 + 1)) + 1)) + 1) :=
            evalFStep_ite_true (by simp [hsi_eq, hmin_eq, hsy])
              (evalFStep_seq_some hdec (evalFStep_seq_some hinc1 hinc2))
          set μ₁ : State V := Function.update μ i (μ i + 1)
          have hμ₁f : μ₁ found = 1 := by
            simp only [μ₁, μ, s₂, s₁]
            rw [Function.update_of_ne hif.symm, Function.update_self,
              Function.update_of_ne hmf.symm, Function.update_of_ne hmf.symm, hsf]
            omega
          have hμ₁min : μ₁ minV = min m n := by
            simp only [μ₁, μ, s₂, s₁]
            rw [Function.update_of_ne hmi, Function.update_of_ne hmf, Function.update_self,
              Function.update_self, hsmin, hmin_mn]
            omega
          have hbase : EvalFExtStep (some μ₁)
              (forwardLoopTerm i .false (.sub (.const 0) (.var x))
                (.eq (.var found) (.const 1)) body)
              (some μ₁) 2 :=
            evalFExtStep_forwardLoop_base (Or.inr (by simp [hμ₁f]))
          have hstep := evalFExtStep_forwardLoop_step
            (by simp [hsi_eq, hmin_eq, hsx]; omega) (by simp [hsf]) hbodyStep (by simp) hbase
          exact ⟨μ₁, _, hstep, hμ₁min, by omega⟩
    | succ d ih =>
        intro s hsx hsy hsmin hsf hsi0 hsimin hd
        have hlt : s i < min (-m) (-n) := by omega
        have hbodyStep : EvalFStep s body (some s) (1 + 1) :=
          evalFStep_ite_false (by simp [hsy]; omega) (evalFStep_skip s)
        set s₁ : State V := Function.update s i (s i + 1)
        rcases ih s₁
            (by simp only [s₁]; rw [Function.update_of_ne hxi, hsx])
            (by simp only [s₁]; rw [Function.update_of_ne hyi, hsy])
            (by simp only [s₁]; rw [Function.update_of_ne hmi, hsmin])
            (by simp only [s₁]; rw [Function.update_of_ne hif.symm, hsf])
            (by simp only [s₁]; rw [Function.update_self]; omega)
            (by simp only [s₁]; rw [Function.update_self]; omega)
            (by simp only [s₁]; rw [Function.update_self]; omega) with
          ⟨τ, trest, hrest, hτmin, htrest⟩
        have hstep := evalFExtStep_forwardLoop_step
          (by simp [hsx]; omega) (by simp [hsf]) hbodyStep (by simp) hrest
        exact ⟨τ, _, hstep, hτmin, by omega⟩
  have hinit : EvalFStep σ (.inc minV (.var y)) (some (Function.update σ minV (σ minV + n))) 1 := by
    have h := evalFStep_inc σ minV (.var y)
    simpa only [evalA_var, hy] using h
  set σ₀ : State V := Function.update σ minV (σ minV + n)
  rcases hloop (min (-m) (-n)).toNat σ₀
      (by simp only [σ₀]; rw [Function.update_of_ne hxm, hx])
      (by simp only [σ₀]; rw [Function.update_of_ne hym, hy])
      (by simp only [σ₀]; rw [Function.update_self, hmin, zero_add])
      (by simp only [σ₀]; rw [Function.update_of_ne hmf.symm, hf])
      (by simp only [σ₀]; rw [Function.update_of_ne hmi.symm, hi])
      (by
        simp only [σ₀]
        rw [Function.update_of_ne hmi.symm, hi]
        exact le_min (by omega) (by omega))
      (by simp only [σ₀]; rw [Function.update_of_ne hmi.symm, hi, sub_zero]) with
    ⟨τ, tloop, hloopStep, hτmin, htloop⟩
  have hfromTo := evalFStep_fromTo_fwd (e_u := .const 0)
    (by
      simp only [evalA_const, evalA_sub, evalA_var, σ₀]
      rw [Function.update_of_ne hxm, hx]
      omega)
    (by simp only [evalA_const, σ₀]; rw [Function.update_of_ne hmi.symm, hi])
    (by simp only [evalA_sub, evalA_const, evalA_var, σ₀]
        rw [Function.update_of_ne hmi.symm, hi, Function.update_of_ne hxm, hx]; omega)
    (Or.inl (by simp only [evalA_const, σ₀]; rw [Function.update_of_ne hmi.symm, hi]))
    hloopStep
  have hfull := evalFStep_seq_some hinit hfromTo
  have hnatEq : (min (-m) (-n)).toNat = min m.natAbs n.natAbs := by omega
  exact ⟨τ, _, hfull, hτmin, by omega⟩

/-- General minimum term `minGen` (`main.tex:1294-1308`) using two `sign` calls and dispatching
between `minNeg`, direct copy (when signs differ), and `minPos`. -/
def minGenTerm {V : Type*} (x y minV i found ix sx iy sy : V) : ForestTerm V :=
  .seq (signTerm x ix sx)
    (.seq (signTerm y iy sy)
      (.ite (.and (.eq (.var sx) (.const (-1))) (.eq (.var sy) (.const (-1))))
        (minNegTerm x y minV i found)
        (.ite (.eq (.var sx) (.const (-1)))
          (.inc minV (.var x))
          (.ite (.eq (.var sy) (.const (-1)))
            (.inc minV (.var y))
            (minPosTerm x y minV i found)))))

private theorem minPosTerm_wdom_sub {x y minV i found : ℕ} :
    ∀ z ∈ (minPosTerm x y minV i found).wdom, z = minV ∨ z = i ∨ z = found := by
  intro z hz
  simp only [minPosTerm, ForestTerm.wdom_seq, ForestTerm.wdom_inc, ForestTerm.wdom_fromTo,
    ForestTerm.wdom_ite, ForestTerm.wdom_dec, ForestTerm.wdom_skip, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false] at hz
  tauto

private theorem minNegTerm_wdom_sub {x y minV i found : ℕ} :
    ∀ z ∈ (minNegTerm x y minV i found).wdom, z = minV ∨ z = i ∨ z = found := by
  intro z hz
  simp only [minNegTerm, ForestTerm.wdom_seq, ForestTerm.wdom_inc, ForestTerm.wdom_fromTo,
    ForestTerm.wdom_ite, ForestTerm.wdom_dec, ForestTerm.wdom_skip, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false] at hz
  tauto

/-- Well-formedness of `minGenTerm 0 1 2 3 4 5 6 7 8`. -/
theorem minGenTerm_isWF : (minGenTerm (0 : ℕ) 1 2 3 4 5 6 7 8).IsWF := by
  have hs1 : (signTerm (0 : ℕ) 5 6).IsWF := signTerm_isWF (by omega) (by omega) (by omega)
  have hs2 : (signTerm (1 : ℕ) 7 8).IsWF := signTerm_isWF (by omega) (by omega) (by omega)
  have hneg : (minNegTerm (0 : ℕ) 1 2 3 4).IsWF :=
    minNegTerm_isWF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpos : (minPosTerm (0 : ℕ) 1 2 3 4).IsWF :=
    minPosTerm_isWF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hite3 : (ForestTerm.ite (.eq (.var 8) (.const (-1)))
      (.inc 2 (.var 1)) (minPosTerm (0 : ℕ) 1 2 3 4)).IsWF := by
    refine .ite (.inc (by simp)) hpos ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hz1' : z = 8 := by simpa using hz1
    simp only [ForestTerm.wdom_inc, Finset.mem_union, Finset.mem_singleton] at hz2
    rcases hz2 with rfl | hz2
    · omega
    · have := minPosTerm_wdom_sub z hz2; omega
  have hite2 : (ForestTerm.ite (.eq (.var 6) (.const (-1)))
      (.inc 2 (.var 0))
      (.ite (.eq (.var 8) (.const (-1)))
        (.inc 2 (.var 1)) (minPosTerm (0 : ℕ) 1 2 3 4))).IsWF := by
    refine .ite (.inc (by simp)) hite3 ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hz1' : z = 6 := by simpa using hz1
    simp only [ForestTerm.wdom_ite, ForestTerm.wdom_inc, Finset.mem_union,
      Finset.mem_singleton] at hz2
    rcases hz2 with rfl | rfl | hz2
    · omega
    · omega
    · have := minPosTerm_wdom_sub z hz2; omega
  have hite1 : (ForestTerm.ite (.and (.eq (.var 6) (.const (-1))) (.eq (.var 8) (.const (-1))))
      (minNegTerm (0 : ℕ) 1 2 3 4)
      (.ite (.eq (.var 6) (.const (-1)))
        (.inc 2 (.var 0))
        (.ite (.eq (.var 8) (.const (-1)))
          (.inc 2 (.var 1)) (minPosTerm (0 : ℕ) 1 2 3 4)))).IsWF := by
    refine .ite hneg hite2 ?_
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [BExpr.dom_and, BExpr.dom_eq, AExpr.dom_var, AExpr.dom_const, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton] at hz1
    simp only [ForestTerm.wdom_ite, ForestTerm.wdom_inc, Finset.mem_union,
      Finset.mem_singleton] at hz2
    rcases hz2 with hz2 | rfl | rfl | hz2
    · have := minNegTerm_wdom_sub z hz2; omega
    · omega
    · omega
    · have := minPosTerm_wdom_sub z hz2; omega
  exact .seq hs1 (.seq hs2 hite1)

/-- Step-counted specification of `minGenTerm 0 1 2 3 4 5 6 7 8` on all `m, n : ℤ`: computes
`min m n` into register `2` in at most `8 * min m.natAbs n.natAbs + 57` steps. -/
theorem minGenTerm_spec_steps (m n : ℤ) (σ : State ℕ)
    (hx : σ 0 = m) (hy : σ 1 = n) (hzero : ∀ r, 2 ≤ r → σ r = 0) :
    ∃ (τ : State ℕ) (t : ℕ),
      EvalFStep σ (minGenTerm 0 1 2 3 4 5 6 7 8) (some τ) t ∧
      τ 2 = min m n ∧ t ≤ 8 * min m.natAbs n.natAbs + 57 := by
  rcases signTerm_spec_steps (x := (0 : ℕ)) (i := 5) (s := 6) (by omega) (by omega) (by omega)
      (hzero 5 (by omega)) (hzero 6 (by omega)) with ⟨t1, ht1, hs1⟩
  set σ₁ : State ℕ :=
    Function.update (Function.update σ 5 (intSign (σ 0))) 6 (intSign (σ 0))
  have hσ₁ : ∀ r, r ≠ 5 → r ≠ 6 → σ₁ r = σ r := fun r h5 h6 => by
    simp only [σ₁]
    rw [Function.update_of_ne h6, Function.update_of_ne h5]
  rcases signTerm_spec_steps (x := (1 : ℕ)) (i := 7) (s := 8) (by omega) (by omega) (by omega)
      (σ := σ₁) (by rw [hσ₁ 7 (by omega) (by omega)]; exact hzero 7 (by omega))
      (by rw [hσ₁ 8 (by omega) (by omega)]; exact hzero 8 (by omega)) with ⟨t2, ht2, hs2⟩
  set σ₂ : State ℕ :=
    Function.update (Function.update σ₁ 7 (intSign (σ₁ 1))) 8 (intSign (σ₁ 1))
  have hσ₂ : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → σ₂ r = σ r := fun r h5 h6 h7 h8 => by
    simp only [σ₂]
    rw [Function.update_of_ne h8, Function.update_of_ne h7, hσ₁ r h5 h6]
  have hσ₂0 : σ₂ 0 = m := by rw [hσ₂ 0 (by omega) (by omega) (by omega) (by omega), hx]
  have hσ₂1 : σ₂ 1 = n := by rw [hσ₂ 1 (by omega) (by omega) (by omega) (by omega), hy]
  have hσ₂2 : σ₂ 2 = 0 := by rw [hσ₂ 2 (by omega) (by omega) (by omega) (by omega), hzero 2 le_rfl]
  have hσ₂3 : σ₂ 3 = 0 := by
    rw [hσ₂ 3 (by omega) (by omega) (by omega) (by omega), hzero 3 (by omega)]
  have hσ₂4 : σ₂ 4 = 0 := by
    rw [hσ₂ 4 (by omega) (by omega) (by omega) (by omega), hzero 4 (by omega)]
  have hσ₂6 : σ₂ 6 = intSign m := by
    simp only [σ₂, σ₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self, hx]
  have hσ₂8 : σ₂ 8 = intSign n := by
    simp only [σ₂]
    rw [Function.update_self, hσ₁ 1 (by omega) (by omega), hy]
  let body : ForestTerm ℕ :=
    .ite (.and (.eq (.var 6) (.const (-1))) (.eq (.var 8) (.const (-1))))
      (minNegTerm 0 1 2 3 4)
      (.ite (.eq (.var 6) (.const (-1)))
        (.inc 2 (.var 0))
        (.ite (.eq (.var 8) (.const (-1)))
          (.inc 2 (.var 1))
          (minPosTerm 0 1 2 3 4)))
  have hbody : ∃ (τ : State ℕ) (tb : ℕ),
      EvalFStep σ₂ body (some τ) tb ∧ τ 2 = min m n ∧ tb ≤ 8 * min m.natAbs n.natAbs + 25 := by
    by_cases hm : m < 0
    · have hsm : intSign m = -1 := by
        have hnotpos : ¬ 0 < m := by omega
        simp [intSign, hnotpos, hm]
      by_cases hn : n < 0
      · have hsn : intSign n = -1 := by
          have hnotpos : ¬ 0 < n := by omega
          simp [intSign, hnotpos, hn]
        rcases minNegTerm_spec_steps (x := (0 : ℕ)) (y := 1) (minV := 2) (i := 3) (found := 4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) hσ₂0 hσ₂1 hσ₂2 hσ₂3 hσ₂4 with
          ⟨τ, tneg, hneg, hτ2, htneg⟩
        have hb1 :
            evalB σ₂ (.and (.eq (.var 6) (.const (-1))) (.eq (.var 8) (.const (-1)))) = 1 := by
          simp [hσ₂6, hσ₂8, hsm, hsn]
        exact ⟨τ, tneg + 1, evalFStep_ite_true hb1 hneg, hτ2, by omega⟩
      · have hsn : intSign n ≠ -1 := by
          simp only [intSign]
          split_ifs <;> omega
        have hb1 :
            evalB σ₂ (.and (.eq (.var 6) (.const (-1))) (.eq (.var 8) (.const (-1)))) = 0 := by
          simp [hσ₂6, hσ₂8, hsm, hsn]
        have hb2 : evalB σ₂ (.eq (.var 6) (.const (-1))) = 1 := by simp [hσ₂6, hsm]
        have hinc : EvalFStep σ₂ (.inc 2 (.var 0))
            (some (Function.update σ₂ 2 (σ₂ 2 + m))) 1 := by
          simpa only [evalA_var, hσ₂0] using evalFStep_inc σ₂ 2 (.var 0)
        refine ⟨Function.update σ₂ 2 (σ₂ 2 + m), 1 + 1 + 1,
          evalFStep_ite_false hb1 (evalFStep_ite_true hb2 hinc), ?_, by omega⟩
        rw [Function.update_self, hσ₂2, zero_add, min_eq_left (by omega)]
    · have hsm : intSign m ≠ -1 := by
        simp only [intSign]
        split_ifs <;> omega
      have hb1 : evalB σ₂ (.and (.eq (.var 6) (.const (-1))) (.eq (.var 8) (.const (-1)))) = 0 := by
        simp [hσ₂6, hsm]
      have hb2 : evalB σ₂ (.eq (.var 6) (.const (-1))) = 0 := by simp [hσ₂6, hsm]
      by_cases hn : n < 0
      · have hsn : intSign n = -1 := by
          have hnotpos : ¬ 0 < n := by omega
          simp [intSign, hnotpos, hn]
        have hb3 : evalB σ₂ (.eq (.var 8) (.const (-1))) = 1 := by simp [hσ₂8, hsn]
        have hinc : EvalFStep σ₂ (.inc 2 (.var 1))
            (some (Function.update σ₂ 2 (σ₂ 2 + n))) 1 := by
          simpa only [evalA_var, hσ₂1] using evalFStep_inc σ₂ 2 (.var 1)
        refine ⟨Function.update σ₂ 2 (σ₂ 2 + n), 1 + 1 + 1 + 1,
          evalFStep_ite_false hb1 (evalFStep_ite_false hb2 (evalFStep_ite_true hb3 hinc)),
          ?_, by omega⟩
        rw [Function.update_self, hσ₂2, zero_add, min_eq_right (by omega)]
      · have hsn : intSign n ≠ -1 := by
          simp only [intSign]
          split_ifs <;> omega
        have hb3 : evalB σ₂ (.eq (.var 8) (.const (-1))) = 0 := by simp [hσ₂8, hsn]
        rcases minPosTerm_spec_steps (x := (0 : ℕ)) (y := 1) (minV := 2) (i := 3) (found := 4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) hσ₂0 hσ₂1 hσ₂2 hσ₂3 hσ₂4 with
          ⟨τ, tpos, hpos, hτ2, htpos⟩
        exact ⟨τ, tpos + 1 + 1 + 1,
          evalFStep_ite_false hb1 (evalFStep_ite_false hb2 (evalFStep_ite_false hb3 hpos)),
          hτ2, by omega⟩
  rcases hbody with ⟨τ, tb, hbStep, hτ2, htb⟩
  exact ⟨τ, _, evalFStep_seq_some hs1 (evalFStep_seq_some hs2 hbStep), hτ2, by omega⟩

/-- **Proposition 1 (`proposition:optimal minimum in forest`, `main.tex:1309-1312`)**: there exists
a well-formed `For_est` term computing `min m n` for all `m, n : ℤ` in time `O(min(|m|, |n|))`. -/
theorem forest_optimal_minimum :
    ∃ (F : ForestTerm ℕ) (C D : ℕ), F.IsWF ∧
      ∀ (m n : ℤ) (σ : State ℕ),
        σ 0 = m → σ 1 = n → (∀ r, 2 ≤ r → σ r = 0) →
        ∃ (τ : State ℕ) (t : ℕ),
          EvalFStep σ F (some τ) t ∧ τ 2 = min m n ∧ t ≤ C * min m.natAbs n.natAbs + D :=
  ⟨minGenTerm 0 1 2 3 4 5 6 7 8, 8, 57, minGenTerm_isWF, minGenTerm_spec_steps⟩

/-! ## Proposition 2: Ultimate Obstinacy — `M-SRL` Has No Optimal Minimum Algorithm -/

/-- A 1-parameter family of states `f : ℕ → State V` is affine if every register grows affinely
in the parameter `m : ℕ`. -/
def IsAffineNatFamily (f : ℕ → State V) : Prop :=
  ∀ x : V, ∃ a c : ℤ, ∀ m : ℕ, f m x = a * (m : ℤ) + c

/-- **Single-variable obstinacy for `M-SRL`**: if an `M-SRL` program executes in uniformly bounded
steps `≤ B` along an affine family of states `f : ℕ → State V`, then on every register it acts as
a constant translation `f m x + d` independent of `m`. -/
theorem msrl_bounded_steps_is_translation [DecidableEq V] (P : MSRLTerm V) :
    ∀ (dir : Bool) (f : ℕ → State V) (B : ℕ),
      IsAffineNatFamily f →
      (∀ m : ℕ, stepsMSRLDir dir P (f m) ≤ B) →
      ∀ x : V, ∃ d : ℤ, ∀ m : ℕ, evalMSRLDir dir P (f m) x = f m x + d := by
  induction P with
  | inc r =>
      intro dir f _ _ _ x
      cases dir
      · refine ⟨if x = r then -1 else 0, fun m => ?_⟩
        rw [evalMSRLDir_false_inc]
        by_cases hxr : x = r
        · subst hxr; rw [Function.update_self]; simp; omega
        · rw [Function.update_of_ne hxr]; simp [hxr]
      · refine ⟨if x = r then 1 else 0, fun m => ?_⟩
        rw [evalMSRLDir_true_inc]
        by_cases hxr : x = r
        · subst hxr; rw [Function.update_self]; simp
        · rw [Function.update_of_ne hxr]; simp [hxr]
  | dec r =>
      intro dir f _ _ _ x
      cases dir
      · refine ⟨if x = r then 1 else 0, fun m => ?_⟩
        rw [evalMSRLDir_false_dec]
        by_cases hxr : x = r
        · subst hxr; rw [Function.update_self]; simp
        · rw [Function.update_of_ne hxr]; simp [hxr]
      · refine ⟨if x = r then -1 else 0, fun m => ?_⟩
        rw [evalMSRLDir_true_dec]
        by_cases hxr : x = r
        · subst hxr; rw [Function.update_self]; simp; omega
        · rw [Function.update_of_ne hxr]; simp [hxr]
  | seq P Q ihP ihQ =>
      intro dir f B hf hB x
      cases dir
      · have hBQ : ∀ m, stepsMSRLDir false Q (f m) ≤ B := fun m => by
          have hm := hB m; rw [stepsMSRLDir_false_seq] at hm; omega
        have hBP : ∀ m, stepsMSRLDir false P (evalMSRLDir false Q (f m)) ≤ B := fun m => by
          have hm := hB m; rw [stepsMSRLDir_false_seq] at hm; omega
        have htrQ := ihQ false f B hf hBQ
        have hf1 : IsAffineNatFamily (fun m => evalMSRLDir false Q (f m)) := fun y => by
          rcases hf y with ⟨a, c, hy⟩
          rcases htrQ y with ⟨d, hd⟩
          exact ⟨a, c + d, fun m => by dsimp only; rw [hd m, hy m]; omega⟩
        rcases htrQ x with ⟨dQ, hdQ⟩
        rcases ihP false (fun m => evalMSRLDir false Q (f m)) B hf1 hBP x with ⟨dP, hdP⟩
        exact ⟨dQ + dP, fun m => by rw [evalMSRLDir_false_seq, hdP m, hdQ m]; omega⟩
      · have hBP : ∀ m, stepsMSRLDir true P (f m) ≤ B := fun m => by
          have hm := hB m; rw [stepsMSRLDir_true_seq] at hm; omega
        have hBQ : ∀ m, stepsMSRLDir true Q (evalMSRLDir true P (f m)) ≤ B := fun m => by
          have hm := hB m; rw [stepsMSRLDir_true_seq] at hm; omega
        have htrP := ihP true f B hf hBP
        have hf1 : IsAffineNatFamily (fun m => evalMSRLDir true P (f m)) := fun y => by
          rcases hf y with ⟨a, c, hy⟩
          rcases htrP y with ⟨d, hd⟩
          exact ⟨a, c + d, fun m => by dsimp only; rw [hd m, hy m]; omega⟩
        rcases htrP x with ⟨dP, hdP⟩
        rcases ihQ true (fun m => evalMSRLDir true P (f m)) B hf1 hBQ x with ⟨dQ, hdQ⟩
        exact ⟨dP + dQ, fun m => by rw [evalMSRLDir_true_seq, hdQ m, hdP m]; omega⟩
  | forLoop r Q ihQ =>
      intro dir f B hf hB x
      rcases hf r with ⟨ar, cr, hr⟩
      have har : ar = 0 := by
        have h0 : (ar * (0 : ℕ) + cr).natAbs ≤ B := by
          rw [← hr 0]
          exact le_trans (natAbs_le_stepsMSRLDir_forLoop dir r Q (f 0)) (hB 0)
        have h1 : (ar * ((2 * B + 1 : ℕ) : ℤ) + cr).natAbs ≤ B := by
          rw [← hr (2 * B + 1)]
          exact le_trans (natAbs_le_stepsMSRLDir_forLoop dir r Q (f (2 * B + 1))) (hB (2 * B + 1))
        have hc_lo : -(B : ℤ) ≤ cr := by omega
        have hc_hi : cr ≤ (B : ℤ) := by omega
        have h1_lo : -(B : ℤ) ≤ ar * ((2 * B + 1 : ℕ) : ℤ) + cr := by omega
        have h1_hi : ar * ((2 * B + 1 : ℕ) : ℤ) + cr ≤ (B : ℤ) := by omega
        push_cast at h1_lo h1_hi
        by_contra hne
        have hpos_neg : 1 ≤ ar ∨ ar ≤ -1 := by omega
        rcases hpos_neg with hpos | hneg <;> nlinarith
      have hconst : ∀ m : ℕ, f m r = cr := fun m => by
        rw [hr m, har, zero_mul, zero_add]
      have hiter_tr : ∀ (d' : Bool) (k : ℕ) (g : ℕ → State V),
          IsAffineNatFamily g →
          (∀ m : ℕ, iterSteps (evalMSRLDir d' Q) (stepsMSRLDir d' Q) k (g m) ≤ B) →
          ∀ y : V, ∃ d : ℤ, ∀ m : ℕ, (evalMSRLDir d' Q)^[k] (g m) y = g m y + d := by
        intro d' k
        induction k with
        | zero =>
            intro g _ _ y
            exact ⟨0, fun m => by simp⟩
        | succ k ihk =>
            intro g hg hBg y
            have hstep : ∀ m, stepsMSRLDir d' Q (g m) ≤ B := fun m => by
              have hm := hBg m; simp only [iterSteps_succ] at hm; omega
            have hrest : ∀ m, iterSteps (evalMSRLDir d' Q) (stepsMSRLDir d' Q) k
                (evalMSRLDir d' Q (g m)) ≤ B := fun m => by
              have hm := hBg m; simp only [iterSteps_succ] at hm; omega
            have htr1 := ihQ d' g B hg hstep
            have hg1 : IsAffineNatFamily (fun m => evalMSRLDir d' Q (g m)) := fun z => by
              rcases hg z with ⟨a, c, hz⟩
              rcases htr1 z with ⟨d, hd⟩
              exact ⟨a, c + d, fun m => by dsimp only; rw [hd m, hz m]; omega⟩
            rcases htr1 y with ⟨d1, hd1⟩
            rcases ihk (fun m => evalMSRLDir d' Q (g m)) hg1 hrest y with ⟨d2, hd2⟩
            exact ⟨d1 + d2, fun m => by
              rw [Function.iterate_succ_apply, hd2 m, hd1 m]; omega⟩
      by_cases hcr : 0 ≤ cr
      · have hBg : ∀ m, iterSteps (evalMSRLDir dir Q) (stepsMSRLDir dir Q) cr.toNat (f m) ≤ B := by
          intro m
          have hm := hB m
          rw [stepsMSRLDir_forLoop_nonneg dir (by rw [hconst m]; exact hcr), hconst m] at hm
          exact hm
        rcases hiter_tr dir cr.toNat f hf hBg x with ⟨d, hd⟩
        exact ⟨d, fun m => by
          rw [evalMSRLDir_forLoop_nonneg dir (by rw [hconst m]; exact hcr), hconst m]
          exact hd m⟩
      · have hcr_neg : cr < 0 := by omega
        have hBg : ∀ m, iterSteps (evalMSRLDir (!dir) Q) (stepsMSRLDir (!dir) Q)
            (-cr).toNat (f m) ≤ B := by
          intro m
          have hm := hB m
          rw [stepsMSRLDir_forLoop_neg dir (by rw [hconst m]; exact hcr_neg), hconst m] at hm
          exact hm
        rcases hiter_tr (!dir) (-cr).toNat f hf hBg x with ⟨d, hd⟩
        exact ⟨d, fun m => by
          rw [evalMSRLDir_forLoop_neg dir (by rw [hconst m]; exact hcr_neg), hconst m]
          exact hd m⟩

/-- Strong form of Proposition 2: no `M-SRL` program computes `min m n` (even restricted to
`m, n : ℕ`) in time bounded by ANY function `g (min m n)` of the minimum input alone. -/
theorem msrl_no_optimal_minimum_general [DecidableEq V]
    (P : MSRLTerm V) (rm rn rout : V) (hmn : rm ≠ rn) (σ₀ : State V) (g : ℕ → ℕ)
    (hcomp : ∀ m n : ℕ,
      let σ := Function.update (Function.update σ₀ rm (m : ℤ)) rn (n : ℤ)
      evalMSRL P σ rout = (min m n : ℤ) ∧ stepsMSRL P σ ≤ g (min m n)) :
    False := by
  let f : ℕ → State V := fun m => Function.update (Function.update σ₀ rm (m : ℤ)) rn 1
  have hf : IsAffineNatFamily f := fun x => by
    by_cases hxn : x = rn
    · subst hxn; exact ⟨0, 1, fun m => by simp [f]⟩
    · by_cases hxm : x = rm
      · subst hxm; exact ⟨1, 0, fun m => by simp [f, Function.update_of_ne hmn]⟩
      · exact ⟨0, σ₀ x, fun m => by simp [f, Function.update_of_ne hxn, Function.update_of_ne hxm]⟩
  have hB : ∀ m : ℕ, stepsMSRLDir true P (f m) ≤ max (g 0) (g 1) := by
    intro m
    have hm := (hcomp m 1).2
    rw [stepsMSRL_eq_dir] at hm
    have hmin01 : min m 1 = 0 ∨ min m 1 = 1 := by omega
    rcases hmin01 with h0 | h1
    · rw [h0] at hm; exact le_trans hm (le_max_left _ _)
    · rw [h1] at hm; exact le_trans hm (le_max_right _ _)
  rcases msrl_bounded_steps_is_translation P true f (max (g 0) (g 1)) hf hB rout with ⟨d, hd⟩
  rcases hf rout with ⟨a, c, haf⟩
  have h0 : (0 : ℤ) = a * (0 : ℕ) + c + d := by
    have h := (hcomp 0 1).1
    have hd0 := hd 0
    simp only [f, Nat.cast_one] at hd0 h
    rw [evalMSRL_eq_dir, hd0] at h
    have haf0 := haf 0
    simp only [f] at haf0
    rw [haf0] at h
    simpa using h.symm
  have h1 : (1 : ℤ) = a * (1 : ℕ) + c + d := by
    have h := (hcomp 1 1).1
    have hd1 := hd 1
    simp only [f, Nat.cast_one] at hd1 h
    rw [evalMSRL_eq_dir, hd1] at h
    have haf1 := haf 1
    simp only [f, Nat.cast_one] at haf1
    rw [haf1] at h
    simpa using h.symm
  have h2 : (1 : ℤ) = a * (2 : ℕ) + c + d := by
    have h := (hcomp 2 1).1
    have hd2 := hd 2
    simp only [f, Nat.cast_one] at hd2 h
    rw [evalMSRL_eq_dir, hd2] at h
    have haf2 := haf 2
    simp only [f] at haf2
    rw [haf2] at h
    simpa using h.symm
  omega

/-- **Proposition 2 (`proposition:no optimal minimum in MSRL`, `main.tex:1326-1329`)**: no `M-SRL`
program computes `min m n` for all `m, n : ℤ` in time `O(min(|m|, |n|))`. -/
theorem msrl_no_optimal_minimum [DecidableEq V]
    (P : MSRLTerm V) (rm rn rout : V) (hmn : rm ≠ rn) (σ₀ : State V) (C D : ℕ) :
    ¬ (∀ m n : ℤ,
      let σ := Function.update (Function.update σ₀ rm m) rn n
      evalMSRL P σ rout = min m n ∧ stepsMSRL P σ ≤ C * min m.natAbs n.natAbs + D) := by
  intro h
  refine msrl_no_optimal_minimum_general P rm rn rout hmn σ₀ (fun k => C * k + D) (fun m n => ?_)
  have hmn' := h (m : ℤ) (n : ℤ)
  simpa using hmn'

/-! ## Theorem 4: Strict Algorithmic Expressiveness of `For_est` over `M-SRL` -/

/-- **Theorem 4 (`theorem:forest more expressive than MSRL`, `main.tex:1237-1240`)**: `For_est` is
strictly algorithmically more expressive than `M-SRL`:
1. Every well-formed `M-SRL` program is faithfully simulated by a well-formed `For_est` program
   (Theorem 3);
2. There exists a well-formed `For_est` term computing `min m n` for all `m, n : ℤ` in time
   `O(min(|m|, |n|))` (Proposition 1);
3. No `M-SRL` program computes `min m n` for all `m, n : ℤ` in time `O(min(|m|, |n|))`
   (Proposition 2). -/
theorem forest_strictly_more_expressive_than_msrl :
    (∀ P : MSRLTerm ℕ, P.IsWF →
      ∃ F : ForestTerm ℕ, F.IsWF ∧ IsTranslation P F ∧
        ∀ σ τ σh : State ℕ, evalMSRL P σ = τ → Simulates P F σ σh →
          ∃ τh : State ℕ, EvalF σh F (some τh) ∧ Simulates P F τ τh) ∧
    (∃ (F : ForestTerm ℕ) (C D : ℕ), F.IsWF ∧
      ∀ (m n : ℤ) (σ : State ℕ),
        σ 0 = m → σ 1 = n → (∀ r, 2 ≤ r → σ r = 0) →
        ∃ (τ : State ℕ) (t : ℕ),
          EvalFStep σ F (some τ) t ∧ τ 2 = min m n ∧ t ≤ C * min m.natAbs n.natAbs + D) ∧
    (∀ (P : MSRLTerm ℕ) (rm rn rout : ℕ), rm ≠ rn → ∀ (σ₀ : State ℕ) (C D : ℕ),
      ¬ (∀ m n : ℤ,
        let σ := Function.update (Function.update σ₀ rm m) rn n
        evalMSRL P σ rout = min m n ∧ stepsMSRL P σ ≤ C * min m.natAbs n.natAbs + D)) := by
  refine ⟨fun P hP => ?_, forest_optimal_minimum,
    fun P rm rn rout hmn σ₀ C D => msrl_no_optimal_minimum P rm rn rout hmn σ₀ C D⟩
  exact ⟨translateMSRL P, (isTranslation_translateMSRL P).isWF hP, isTranslation_translateMSRL P,
    fun σ τ σh hev hsim => forest_complete_wrt_msrl_translate hP hev hsim⟩

/-! ## Concrete Non-Degenerate Joint Witnesses -/

/-- Concrete joint witness confirming `minGenTerm` computes `min (-3) (-5) = -5` in at most
`8 * 3 + 57 = 81` steps on a non-degenerate negative state. -/
theorem minGen_witness_neg :
    let σ : State ℕ := fun r => if r = 0 then -3 else if r = 1 then -5 else 0
    ∃ (τ : State ℕ) (t : ℕ),
      EvalFStep σ (minGenTerm 0 1 2 3 4 5 6 7 8) (some τ) t ∧ τ 2 = -5 ∧ t ≤ 81 := by
  have h := minGenTerm_spec_steps (-3) (-5)
    (fun r => if r = 0 then -3 else if r = 1 then -5 else 0)
    (by simp) (by simp) (fun r hr => by split_ifs <;> omega)
  rcases h with ⟨τ, t, hev, h2, ht⟩
  exact ⟨τ, t, hev, by omega, by omega⟩

/-- Concrete joint witness confirming `minGenTerm` computes `min 4 2 = 2` in at most
`8 * 2 + 57 = 73` steps on a non-degenerate positive state. -/
theorem minGen_witness_pos :
    let σ : State ℕ := fun r => if r = 0 then 4 else if r = 1 then 2 else 0
    ∃ (τ : State ℕ) (t : ℕ),
      EvalFStep σ (minGenTerm 0 1 2 3 4 5 6 7 8) (some τ) t ∧ τ 2 = 2 ∧ t ≤ 73 := by
  have h := minGenTerm_spec_steps 4 2
    (fun r => if r = 0 then 4 else if r = 1 then 2 else 0)
    (by simp) (by simp) (fun r hr => by split_ifs <;> omega)
  rcases h with ⟨τ, t, hev, h2, ht⟩
  exact ⟨τ, t, hev, by omega, by omega⟩

end

end Papers.arxiv_2402_19012
