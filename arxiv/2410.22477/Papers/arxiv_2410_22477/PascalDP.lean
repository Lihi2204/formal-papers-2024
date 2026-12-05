module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PascalArith
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Realized Word-RAM Binomial-Table and Pascal-DP Subroutines

This module constructs and verifies `Realizes .exact` (width-blind, deterministic) Word-RAM
subroutines `chooseTableProg`, `readVecBitProg`, and `pascalDPProg` for computing binomial sizes,
prefix offsets, and Pascal-ordered degree-`≤ q` multilinear monomial evaluations.

## Main definitions

* `chooseTableProg`, `readVecBitProg`, `pascalDPProg`.

## Main results

* `chooseTableProg_realizes`, `chooseTableProg_spec`.
* `readVecBitProg_realizes`, `readVecBitProg_spec`.
* `pascalDPProg_realizes`, `pascalDPProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### 3. Realized `chooseTableProg` (`O(D · q)`) -/

/-- One backward Pascal addition step `lenBase[t] += lenBase[t - 1]` for `t = q - r`. -/
def chooseInnerStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let q := Prod.fst (Prod.fst x)
  let lenBase := Prod.snd (Prod.fst x)
  let r := Prod.snd x
  let t := q - r
  let a ← Memory.read (lenBase + t)
  let b ← Memory.read (lenBase + (t - 1))
  Memory.write (lenBase + t) (a + b)
  pure (r + 1)

/-- Safety predicate for `chooseInnerStep`. -/
abbrev ChooseInnerSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let q := Prod.fst (Prod.fst x)
  let lenBase := Prod.snd (Prod.fst x)
  let r := Prod.snd x
  let t := q - r
  r < q ∧ Fits w 1 ∧ Fits w (lenBase + q + 1) ∧ Fits w (r + 1) ∧
  Fits w (s.mem (lenBase + t) + s.mem (lenBase + (t - 1)))

theorem chooseInnerStep_realizes :
    Realizes .exact chooseInnerStep (appendWords (appendWords wordWords wordWords) wordWords)
      wordWords ChooseInnerSafe (fun _ _ => 0) := by
  unfold chooseInnerStep
  realize
  all_goals first
    | (have := h.1; omega)
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2.2

/-- One outer coordinate step of `chooseTableProg`. -/
def chooseOuterStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate chooseInnerStep (Prod.fst x) (Prod.fst (Prod.fst x)) 0
  pure (Prod.snd x + 1)

/-- Safety predicate for `chooseOuterStep`. -/
abbrev ChooseOuterSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w (Prod.snd x + 1) ∧
  iterationSafe chooseInnerStep ChooseInnerSafe w (Prod.fst x) (Prod.fst (Prod.fst x)) 0 s

theorem chooseOuterStep_realizes :
    Realizes .exact chooseOuterStep (appendWords (appendWords wordWords wordWords) wordWords)
      wordWords ChooseOuterSafe (fun x _ => Prod.fst (Prod.fst x)) := by
  unfold chooseOuterStep
  realize [chooseInnerStep_realizes]
  all_goals first
    | exact h.1
    | exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- One summation step accumulating `M_tot = ∑_{t=0}^q lenBase[t]` and storing prefix offsets
at `offBase[t] = pascalPrefixLen D t`. -/
def prefixSumStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let lenBase := Prod.fst (Prod.fst x)
  let offBase := Prod.snd (Prod.fst x)
  let t := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  Memory.write (offBase + t) acc
  let v ← Memory.read (lenBase + t)
  pure (t + 1, acc + v)

/-- Safety predicate for `prefixSumStep`. -/
abbrev PrefixSumSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let lenBase := Prod.fst (Prod.fst x)
  let offBase := Prod.snd (Prod.fst x)
  let t := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  Fits w (offBase + t) ∧ Fits w (lenBase + t) ∧ Fits w (t + 1) ∧
  Fits w (acc + Function.update s.mem (offBase + t) acc (lenBase + t))

theorem prefixSumStep_realizes :
    Realizes .exact prefixSumStep
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) PrefixSumSafe (fun _ _ => 0) := by
  unfold prefixSumStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2

/-- Environment for `chooseTableProg`. -/
structure ChooseEnv where
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Base address of the binomial length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ

/-- Word encoding of `ChooseEnv`. -/
word_enc_structure encChooseEnv : ChooseEnv where
  D : wordWords, q : wordWords, lenBase : wordWords, offBase : wordWords

/-- Computes `D.choose t` into `lenBase[t]`, `pascalPrefixLen D t` into `offBase[t]` for all
`t ≤ q`, and returns `pascalTotalLen D q`. -/
def chooseTableProg (env : ChooseEnv) : Memory.Prog ℕ := do
  let _ ← zeroFillProg (env.lenBase, env.q + 1)
  Memory.write env.lenBase 1
  let _ ← iterate chooseOuterStep (env.q, env.lenBase) env.D 0
  let res ← iterate prefixSumStep (env.lenBase, env.offBase) (env.q + 1) (0, 0)
  pure (Prod.snd res)

/-- Safety predicate for `chooseTableProg`. -/
abbrev ChooseTableSafe (w : ℕ) (env : ChooseEnv) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.lenBase, env.q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem env.lenBase 1 }
  let s3 := (Memory.spec 0).clientState s2 (iterate chooseOuterStep (env.q, env.lenBase) env.D 0)
  Fits w 1 ∧ Fits w (env.q + 1) ∧ ZeroFillSafe w (env.lenBase, env.q + 1) s ∧
  iterationSafe chooseOuterStep ChooseOuterSafe w (env.q, env.lenBase) env.D 0 s2 ∧
  iterationSafe prefixSumStep PrefixSumSafe w (env.lenBase, env.offBase) (env.q + 1) (0, 0) s3

theorem chooseTableProg_realizes :
    Realizes .exact chooseTableProg encChooseEnv wordWords
      ChooseTableSafe (fun env _ => (env.q + 1) + env.D * (env.q + 1) + (env.q + 1)) := by
  unfold chooseTableProg
  realize [zeroFillProg_realizes, chooseOuterStep_realizes, prefixSumStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact iterationSafe_imp h.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.2.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (have hwk1 : ∀ m a s,
           iterationWork chooseOuterStep (fun _ _ => d.q) (d.q, d.lenBase) m a s =
             m * (d.q + 1) := by
         intro m; induction m with
         | zero => intro _ _; simp [iterationWork]
         | succ m ih => intro a s; simp only [iterationWork, ih]; ring
       rw [hwk1]; omega)

private theorem pascalPrefixLen_eq_total (D q : ℕ) :
    pascalPrefixLen D (q + 1) = pascalTotalLen D q := by
  rw [pascalTotalLen_eq]
  have hsum : ∀ m : ℕ, pascalPrefixLen D m = ∑ r ∈ Finset.range m, D.choose r := by
    intro m; induction m with
    | zero => rw [pascalPrefixLen_zero]; simp
    | succ m ih => rw [pascalPrefixLen_succ, ih, Finset.sum_range_succ]
  exact hsum (q + 1)

/-- Exact specification of `chooseTableProg`: fills `lenBase[t] = D.choose t`,
`offBase[t] = pascalPrefixLen D t`, and returns `pascalTotalLen D q`. -/
theorem chooseTableProg_spec {w : ℕ} (D q lenBase offBase : ℕ) (s₀ : Memory.State)
    (hdisj : lenBase + q + 1 ≤ offBase)
    (hfr : offBase + q + 1 ≤ s₀.frontier)
    (hfit : Fits w (offBase + q + pascalTotalLen D q + D + 6)) :
    let env : ChooseEnv := ⟨D, q, lenBase, offBase⟩
    ChooseTableSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (chooseTableProg env)) ∧
    memoryCost (chooseTableProg env) s₀ ≤ (q + 1) + 1 + D * (3 * q) + 2 * (q + 1) ∧
    (Memory.spec 0).clientResult s₀ (chooseTableProg env) = pascalTotalLen D q ∧
    let s' := (Memory.spec 0).clientState s₀ (chooseTableProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < offBase) ∨ offBase + q + 1 ≤ a →
      s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, s'.mem (lenBase + t) = D.choose t) ∧
    (∀ t ≤ q, s'.mem (offBase + t) = pascalPrefixLen D t) := by
  dsimp only
  let env : ChooseEnv := ⟨D, q, lenBase, offBase⟩
  have hch_le : ∀ k ≤ D, ∀ t ≤ q, k.choose t ≤ pascalTotalLen D q := by
    intro k hk t ht
    have h1 : k.choose t ≤ D.choose t := Nat.choose_le_choose t hk
    have h2 : D.choose t ≤ pascalTotalLen D q := by
      rw [pascalTotalLen_eq]
      exact Finset.single_le_sum (f := fun r => D.choose r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  have hzf := zeroFillProg_spec lenBase (q + 1) s₀ (by omega) (hfit.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s₀ (zeroFillProg (lenBase, q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem lenBase 1 }
  have hs2_fr : s2.frontier = s₀.frontier := hzf.2.2.2.1
  have hs2_out : ∀ a, a < lenBase ∨ lenBase + q + 1 ≤ a → s2.mem a = s₀.mem a := by
    intro a ha
    dsimp only [s2]
    rw [Function.update_of_ne (by omega)]
    exact hzf.2.2.2.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega)
  have hs2_val : ∀ t ≤ q, s2.mem (lenBase + t) = (0 : ℕ).choose t := by
    intro t ht
    cases t with
    | zero => simp [s2]
    | succ t' =>
      dsimp only [s2]
      rw [Function.update_of_ne (by omega), hzf.2.2.2.2.2 (t' + 1) (by omega)]
      simp
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun k kCur st =>
    k = kCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < lenBase ∨ lenBase + q + 1 ≤ a → st.mem a = s₀.mem a) ∧
    (∀ t ≤ q, st.mem (lenBase + t) = k.choose t)
  have houter := iterate_spec_full chooseOuterStep ChooseOuterSafe
    (fun x _ => Prod.fst (Prod.fst x)) (q, lenBase) (3 * q) q D InvOut
    (fun k hk kCur st ⟨rfl, hstfr, hstout, hstval⟩ => by
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun r rCur st' =>
        r = rCur ∧ st'.frontier = s₀.frontier ∧
        (∀ a, a < lenBase ∨ lenBase + q + 1 ≤ a → st'.mem a = s₀.mem a) ∧
        (∀ t ≤ q - r, st'.mem (lenBase + t) = k.choose t) ∧
        (∀ t, q - r < t → t ≤ q → st'.mem (lenBase + t) = (k + 1).choose t)
      have hinner := iterate_spec_full chooseInnerStep ChooseInnerSafe (fun _ _ => 0)
        (q, lenBase) 3 0 q InvIn
        (fun r hr rCur st' ⟨rfl, hfr', hout', hlo', hhi'⟩ => by
          set t := q - r
          have ht1 : 1 ≤ t := by omega
          have htq : t ≤ q := by omega
          have ha : st'.mem (lenBase + t) = k.choose t := hlo' t (by omega)
          have hb : st'.mem (lenBase + (t - 1)) = k.choose (t - 1) := hlo' (t - 1) (by omega)
          have hsum_eq : k.choose t + k.choose (t - 1) = (k + 1).choose t := by
            obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
            rw [ht', Nat.choose_succ_succ, Nat.add_comm]; simp
          have hsum_le : k.choose t + k.choose (t - 1) ≤ pascalTotalLen D q := by
            rw [hsum_eq]; exact hch_le (k + 1) (by omega) t htq
          have hstep_eq : chooseInnerStep ((q, lenBase), r) =
              (Memory.read (lenBase + t) >>= fun a =>
                Memory.read (lenBase + (t - 1)) >>= fun b =>
                Memory.write (lenBase + t) (a + b) >>= fun _ => pure (r + 1)) := rfl
          refine ⟨⟨hr, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
              hfit.of_le (by omega), hfit.of_le (by dsimp only; rw [ha, hb]; omega)⟩,
            ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_eq]
            exact validHistory_read_bind (by rw [hfr']; omega)
              (validHistory_read_bind (by rw [hfr']; omega)
                (validHistory_write_bind (by rw [hfr']; omega)
                  (hfit.of_le (by rw [ha, hb]; omega)) (validHistory_pure w _ _)))
          · rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', memoryCost_write, memoryCost_pure]
          · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientState_write,
              StateTransitionSpec.clientResult_pure,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_pure, ha, hb, hsum_eq]
            refine ⟨rfl, hfr', fun a ha' => ?_, fun t' ht' => ?_, fun t' ht'1 ht'2 => ?_⟩
            · dsimp only
              rw [Function.update_of_ne (show a ≠ lenBase + t by omega)]
              exact hout' a ha'
            · dsimp only
              rw [Function.update_of_ne (show lenBase + t' ≠ lenBase + t by omega)]
              exact hlo' t' (by omega)
            · dsimp only
              by_cases hteq : t' = t
              · subst hteq; simp
              · rw [Function.update_of_ne (show lenBase + t' ≠ lenBase + t by omega)]
                exact hhi' t' (by omega) ht'2)
        0 st ⟨rfl, hstfr, hstout, fun t ht => hstval t (by omega), fun _ h1 h2 => by omega⟩
      have hstep_eq : chooseOuterStep ((q, lenBase), k) =
          (iterate chooseInnerStep (q, lenBase) q 0 >>= fun _ => pure (k + 1)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hinner.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]; exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have := hinner.2.2.1; omega
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr', hout', hlo', hhi'⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr', hout', fun t ht => ?_⟩
        cases t with
        | zero => simpa using hlo' 0 (by omega)
        | succ t' => exact hhi' (t' + 1) (by omega) ht)
    0 s2 ⟨rfl, hs2_fr, hs2_out, hs2_val⟩
  set s3 := (Memory.spec 0).clientState s2 (iterate chooseOuterStep (q, lenBase) D 0)
  obtain ⟨_, hs3_fr, hs3_out, hs3_len⟩ := houter.2.2.2.2
  let InvPref : ℕ → ℕ × ℕ → Memory.State → Prop := fun t p st =>
    p.1 = t ∧ p.2 = pascalPrefixLen D t ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < offBase) ∨ offBase + q + 1 ≤ a →
      st.mem a = s₀.mem a) ∧
    (∀ r ≤ q, st.mem (lenBase + r) = D.choose r) ∧
    (∀ r < t, st.mem (offBase + r) = pascalPrefixLen D r)
  have hpref := iterate_spec_full prefixSumStep PrefixSumSafe (fun _ _ => 0)
    (lenBase, offBase) 2 0 (q + 1) InvPref
    (fun t ht p st hinv => by
      rcases p with ⟨tCur, acc⟩
      obtain ⟨hteq, hacc, hfr', hout', hlen', hoff'⟩ := hinv
      dsimp only at hteq hacc
      subst tCur; subst acc
      have hv : st.mem (lenBase + t) = D.choose t := hlen' t (by omega)
      have hnext_le : pascalPrefixLen D t + D.choose t ≤ pascalTotalLen D q := by
        rw [← pascalPrefixLen_succ]; exact pascalPrefixLen_le_total D q (by omega)
      have hread_ne : Function.update st.mem (offBase + t) (pascalPrefixLen D t) (lenBase + t) =
          D.choose t := by rw [Function.update_of_ne (by omega)]; exact hv
      have hstep_eq : prefixSumStep ((lenBase, offBase), (t, pascalPrefixLen D t)) =
          (Memory.write (offBase + t) (pascalPrefixLen D t) >>= fun _ =>
            Memory.read (lenBase + t) >>= fun v => pure (t + 1, pascalPrefixLen D t + v)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
          hfit.of_le (by dsimp only; omega),
          hfit.of_le (by dsimp only; rw [hread_ne]; omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        exact validHistory_write_bind (by rw [hfr']; omega) (hfit.of_le (by omega))
          (validHistory_read_bind (by rw [hfr']; omega) (validHistory_pure w _ _))
      · rw [hstep_eq, memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientState_pure]
        dsimp only
        rw [hread_ne, ← pascalPrefixLen_succ]
        refine ⟨rfl, rfl, hfr', fun a ha => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (show a ≠ offBase + t by
              rcases ha with h | ⟨h1, h2⟩ | h <;> omega)]
          exact hout' a ha
        · dsimp only
          rw [Function.update_of_ne (show lenBase + r ≠ offBase + t by omega)]
          exact hlen' r hr
        · dsimp only
          by_cases hreq : r = t
          · subst hreq; simp
          · rw [Function.update_of_ne (show offBase + r ≠ offBase + t by omega)]
            exact hoff' r (by omega))
    (0, 0) s3 ⟨rfl, (pascalPrefixLen_zero D).symm, hs3_fr,
      fun a ha => hs3_out a (by rcases ha with h | ⟨h1, _⟩ | h <;> [left; right; right] <;> omega),
      hs3_len, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hprog_eq : chooseTableProg env =
      (zeroFillProg (lenBase, q + 1) >>= fun _ =>
        Memory.write lenBase 1 >>= fun _ =>
        iterate chooseOuterStep (q, lenBase) D 0 >>= fun _ =>
        iterate prefixSumStep (lenBase, offBase) (q + 1) (0, 0) >>= fun res => pure res.2) := rfl
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [env]; omega),
      hzf.1, houter.1, hpref.1⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hzf.2.1 ?_
    rw [clientState_width]
    refine validHistory_write_bind (by rw [hzf.2.2.2.1]; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_bind_step houter.2.1 ?_
    rw [clientState_width]
    exact validHistory_bind_step hpref.2.1 (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_write,
      clientState_write, memoryCost_bind', clientState_width 0, memoryCost_bind',
      memoryCost_pure, Nat.add_zero]
    have h1 := hzf.2.2.1
    have h2 : memoryCost (iterate chooseOuterStep (q, lenBase) D 0) s2 ≤ D * (3 * q) :=
      houter.2.2.1
    have h3 : memoryCost (iterate prefixSumStep (lenBase, offBase) (q + 1) (0, 0)) s3 ≤
        (q + 1) * 2 := hpref.2.2.1
    dsimp only [s3, s2, s1] at h2 h3; omega
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      clientState_write, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    exact hpref.2.2.2.2.2.1.trans (pascalPrefixLen_eq_total D q)
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      clientState_write, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    obtain ⟨_, _, hfr', hout', hlen', hoff'⟩ := hpref.2.2.2.2
    exact ⟨hfr', hout', hlen', fun t ht => hoff' t (by omega)⟩

/-! ### 4. Realized `readVecBitProg` and `pascalDPProg` (`O(D · q · M_tot)`) -/

/-- Reads the `k`-th bit of a vector at `vecAddr` under mode `0` (raw OV), `1` (`cpPadX`), or `2`
(`cpPadY`). -/
def readVecBitProg (args : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let d := Prod.fst (Prod.fst args)
  let mode := Prod.snd (Prod.fst args)
  let vecAddr := Prod.fst (Prod.snd args)
  let k := Prod.snd (Prod.snd args)
  if mode = 0 then
    Memory.read (vecAddr + k)
  else if mode = 1 then
    if k < d then Memory.read (vecAddr + k)
    else do
      let b ← Memory.read (vecAddr + (k - d))
      pure (if b = 0 then 1 else 0)
  else
    if k < d then do
      let b ← Memory.read (vecAddr + k)
      pure (if b = 0 then 1 else 0)
    else
      Memory.read (vecAddr + (k - d))

/-- Safety predicate for `readVecBitProg`. -/
abbrev ReadVecBitSafe (w : ℕ) (args : (ℕ × ℕ) × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let vecAddr := Prod.fst (Prod.snd args)
  let k := Prod.snd (Prod.snd args)
  Fits w 1 ∧ Fits w (vecAddr + k)

theorem readVecBitProg_realizes :
    Realizes .exact readVecBitProg
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      wordWords ReadVecBitSafe (fun _ _ => 0) := by
  unfold readVecBitProg
  realize
  all_goals first
    | omega
    | exact h.1
    | exact h.2
    | exact h.2.of_le (by omega)

/-- Exact specification of `readVecBitProg` for OV (`mode = 0`), `cpPadX` (`mode = 1`), and
`cpPadY` (`mode = 2`). -/
theorem readVecBitProg_spec {w d : ℕ} (mode vecAddr k : ℕ) (v : Fin d → Bool) (s : Memory.State)
    (hfr : vecAddr + d ≤ s.frontier)
    (hmem : ∀ j : Fin d, s.mem (vecAddr + j.val) = if v j then 1 else 0)
    (hk : if mode = 0 then k < d else k < d + d)
    (hfit : Fits w (vecAddr + k + 2)) :
    ReadVecBitSafe w ((d, mode), (vecAddr, k)) s ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readVecBitProg ((d, mode), (vecAddr, k)))) ∧
    memoryCost (readVecBitProg ((d, mode), (vecAddr, k))) s = 1 ∧
    (Memory.spec 0).clientState s (readVecBitProg ((d, mode), (vecAddr, k))) = s ∧
    (mode = 0 → ∀ h : k < d,
      (Memory.spec 0).clientResult s (readVecBitProg ((d, 0), (vecAddr, k))) =
        if v ⟨k, h⟩ then 1 else 0) ∧
    (mode = 1 → ∀ h : k < d + d,
      (Memory.spec 0).clientResult s (readVecBitProg ((d, 1), (vecAddr, k))) =
        if cpPadX v ⟨k, h⟩ then 1 else 0) ∧
    (mode = 2 → ∀ h : k < d + d,
      (Memory.spec 0).clientResult s (readVecBitProg ((d, 2), (vecAddr, k))) =
        if cpPadY v ⟨k, h⟩ then 1 else 0) := by
  have hsafe : ReadVecBitSafe w ((d, mode), (vecAddr, k)) s :=
    ⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega)⟩
  by_cases hm0 : mode = 0
  · subst hm0
    have hkd : k < d := by simpa using hk
    have heq : readVecBitProg ((d, 0), (vecAddr, k)) = Memory.read (vecAddr + k) := by
      simp [readVecBitProg]
    refine ⟨hsafe, ?_, ?_, ?_, fun _ _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
    · rw [heq]; exact validHistory_read (by omega)
    · rw [heq, memoryCost_read]
    · rw [heq, clientState_read]
    · rw [heq, clientResult_read]; exact hmem ⟨k, hkd⟩
  · have hk2 : k < d + d := by simpa [hm0] using hk
    by_cases hm1 : mode = 1
    · subst hm1
      by_cases hkd : k < d
      · have heq : readVecBitProg ((d, 1), (vecAddr, k)) = Memory.read (vecAddr + k) := by
          simp [readVecBitProg, hkd]
        refine ⟨hsafe, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ h => ?_,
          fun h => absurd h (by decide)⟩
        · rw [heq]; exact validHistory_read (by omega)
        · rw [heq, memoryCost_read]
        · rw [heq, clientState_read]
        · rw [heq, clientResult_read, hmem ⟨k, hkd⟩]
          have hcast : (⟨k, h⟩ : Fin (d + d)) = Fin.castAdd d ⟨k, hkd⟩ := rfl
          rw [hcast, cpPadX_castAdd]
      · have heq : readVecBitProg ((d, 1), (vecAddr, k)) =
            (Memory.read (vecAddr + (k - d)) >>= fun b => pure (if b = 0 then 1 else 0)) := by
          simp [readVecBitProg, hkd]
        refine ⟨hsafe, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ h => ?_,
          fun h => absurd h (by decide)⟩
        · rw [heq]; exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        · rw [heq, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
        · rw [heq, StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
        · rw [heq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
            StateTransitionSpec.clientResult_pure, hmem ⟨k - d, by omega⟩]
          have hcast : (⟨k, h⟩ : Fin (d + d)) = Fin.natAdd d ⟨k - d, by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hcast, cpPadX_natAdd]; cases v ⟨k - d, by omega⟩ <;> rfl
    · by_cases hkd : k < d
      · have heq : readVecBitProg ((d, mode), (vecAddr, k)) =
            (Memory.read (vecAddr + k) >>= fun b => pure (if b = 0 then 1 else 0)) := by
          simp [readVecBitProg, hm0, hm1, hkd]
        refine ⟨hsafe, ?_, ?_, ?_, fun h => absurd h hm0, fun h => absurd h hm1, fun hm2 h => ?_⟩
        · rw [heq]; exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        · rw [heq, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
        · rw [heq, StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
        · subst hm2
          rw [heq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
            StateTransitionSpec.clientResult_pure, hmem ⟨k, hkd⟩]
          have hcast : (⟨k, h⟩ : Fin (d + d)) = Fin.castAdd d ⟨k, hkd⟩ := rfl
          rw [hcast, cpPadY_castAdd]; cases v ⟨k, hkd⟩ <;> rfl
      · have heq : readVecBitProg ((d, mode), (vecAddr, k)) = Memory.read (vecAddr + (k - d)) := by
          simp [readVecBitProg, hm0, hm1, hkd]
        refine ⟨hsafe, ?_, ?_, ?_, fun h => absurd h hm0, fun h => absurd h hm1, fun hm2 h => ?_⟩
        · rw [heq]; exact validHistory_read (by omega)
        · rw [heq, memoryCost_read]
        · rw [heq, clientState_read]
        · subst hm2
          rw [heq, clientResult_read, hmem ⟨k - d, by omega⟩]
          have hcast : (⟨k, h⟩ : Fin (d + d)) = Fin.natAdd d ⟨k - d, by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hcast, cpPadY_natAdd]

/-- Environment for copying/gating one Pascal row (`srcBase → dstBase`) by bit `bit`. -/
structure PascalCopyEnv where
  /-- Source row base address. -/ srcBase : ℕ
  /-- Destination row base address. -/ dstBase : ℕ
  /-- Gating Boolean bit (`0` or `1`). -/ bit : ℕ

/-- Word encoding of `PascalCopyEnv`. -/
word_enc_structure encPascalCopyEnv : PascalCopyEnv where
  srcBase : wordWords, dstBase : wordWords, bit : wordWords

/-- One element copy step of `pascalDPProg`: copies `srcBase[idx]` gated by `bit` to `dstBase[idx]`.
-/
def pascalCopyStep (x : PascalCopyEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let idx := Prod.snd x
  let v ← Memory.read (env.srcBase + idx)
  Memory.write (env.dstBase + idx) (if env.bit = 1 then v else 0)
  pure (idx + 1)

/-- Safety predicate for `pascalCopyStep`. -/
abbrev PascalCopyStepSafe (w : ℕ) (x : PascalCopyEnv × ℕ) (_ : Memory.State) : Prop :=
  let env := Prod.fst x
  let idx := Prod.snd x
  Fits w 1 ∧ Fits w (env.srcBase + idx) ∧ Fits w (env.dstBase + idx) ∧ Fits w (idx + 1)

theorem pascalCopyStep_realizes :
    Realizes .exact pascalCopyStep (appendWords encPascalCopyEnv wordWords) wordWords
      PascalCopyStepSafe (fun _ _ => 0) := by
  unfold pascalCopyStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2

/-- Environment for one backward degree update of `pascalDPProg`. -/
structure PascalRowEnv where
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Per-degree buffer stride. -/ stride : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Current feature bit (`0` or `1`). -/ bit : ℕ

/-- Word encoding of `PascalRowEnv`. -/
word_enc_structure encPascalRowEnv : PascalRowEnv where
  q : wordWords, stride : wordWords, lenBase : wordWords, bufBase : wordWords, bit : wordWords

/-- One backward degree step `t = q - r` (`1 ≤ t ≤ q`) of `pascalDPProg`. -/
def pascalRowStep (x : PascalRowEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let r := Prod.snd x
  let t := env.q - r
  let lt ← Memory.read (env.lenBase + t)
  let lp ← Memory.read (env.lenBase + (t - 1))
  let srcBase := env.bufBase + (t - 1) * env.stride
  let dstBase := env.bufBase + t * env.stride + lt
  let _ ← iterate pascalCopyStep ⟨srcBase, dstBase, env.bit⟩ lp 0
  Memory.write (env.lenBase + t) (lt + lp)
  pure (r + 1)

/-- Safety predicate for `pascalRowStep`. -/
abbrev PascalRowStepSafe (w : ℕ) (x : PascalRowEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let r := Prod.snd x
  let t := env.q - r
  let lt := s.mem (env.lenBase + t)
  let lp := s.mem (env.lenBase + (t - 1))
  let srcBase := env.bufBase + (t - 1) * env.stride
  let dstBase := env.bufBase + t * env.stride + lt
  r < env.q ∧ Fits w 1 ∧ Fits w (env.lenBase + env.q + 1) ∧ Fits w (r + 1) ∧
  Fits w srcBase ∧ Fits w dstBase ∧ Fits w (lt + lp) ∧
  iterationSafe pascalCopyStep PascalCopyStepSafe w ⟨srcBase, dstBase, env.bit⟩ lp 0 s

private theorem iterationWork_congr {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (w₁ w₂ : δ × σ → Memory.State → ℕ) (d : δ)
    (heq : ∀ a s, w₁ (d, a) s = w₂ (d, a) s) :
    ∀ m a s, iterationWork body w₁ d m a s = iterationWork body w₂ d m a s := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih => intro a s; simp only [iterationWork, heq, ih]

theorem pascalRowStep_realizes :
    Realizes .exact pascalRowStep (appendWords encPascalRowEnv wordWords) wordWords
      PascalRowStepSafe (fun x s =>
        let env := Prod.fst x; s.mem (env.lenBase + (env.q - Prod.snd x - 1))) := by
  unfold pascalRowStep
  realize [pascalCopyStep_realizes]
  all_goals first
    | (have := h.1; omega)
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.2.2.1
    | (exact iterationSafe_imp h.2.2.2.2.2.2.2 (fun _ => rfl) fun _ _ hs =>
        ⟨⟨⟨by dsimp only; have h1 : d.2 < d.1.q := h.1; omega,
           by dsimp only; have h1 : d.2 < d.1.q := h.1; omega⟩, h.2.2.2.2.1⟩,
          ⟨⟨by dsimp only; have h1 : d.2 < d.1.q := h.1; omega, h.2.2.2.2.2.1⟩, hs⟩⟩)

/-- Environment for the full `pascalDPProg` over one vector (`D = d` if `mode = 0` else `d + d`). -/
structure PascalDPEnv where
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Feature encoding mode (`0`: OV, `1`: CP `X`, `2`: CP `Y`). -/ mode : ℕ
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Per-degree buffer stride. -/ stride : ℕ
  /-- Base address of the input vector. -/ vecAddr : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ

/-- Word encoding of `PascalDPEnv`. -/
word_enc_structure encPascalDPEnv : PascalDPEnv where
  d : wordWords, D : wordWords, mode : wordWords, q : wordWords, stride : wordWords,
  vecAddr : wordWords, lenBase : wordWords, bufBase : wordWords

/-- One coordinate step `k → k + 1` of `pascalDPProg`. -/
def pascalDPCoordStep (x : PascalDPEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let k := Prod.snd x
  let bit ← readVecBitProg ((env.d, env.mode), (env.vecAddr, k))
  let _ ← iterate pascalRowStep ⟨env.q, env.stride, env.lenBase, env.bufBase, bit⟩ env.q 0
  pure (k + 1)

/-- Safety predicate for `pascalDPCoordStep`. -/
abbrev PascalDPCoordSafe (w : ℕ) (x : PascalDPEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let k := Prod.snd x
  let bit := (Memory.spec 0).clientResult s (readVecBitProg ((env.d, env.mode), (env.vecAddr, k)))
  Fits w (k + 1) ∧ ReadVecBitSafe w ((env.d, env.mode), (env.vecAddr, k)) s ∧
  iterationSafe pascalRowStep PascalRowStepSafe w
    ⟨env.q, env.stride, env.lenBase, env.bufBase, bit⟩ env.q 0 s

/-- Work function for `pascalDPCoordStep` (exact `iterationWork` of `pascalRowStep`). -/
def pascalDPCoordWork (x : PascalDPEnv × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst x
  let k := Prod.snd x
  let bit := (Memory.spec 0).clientResult s (readVecBitProg ((env.d, env.mode), (env.vecAddr, k)))
  iterationWork pascalRowStep
    (fun y st => st.mem ((Prod.fst y).lenBase + ((Prod.fst y).q - Prod.snd y - 1)))
    ⟨env.q, env.stride, env.lenBase, env.bufBase, bit⟩ env.q 0 s

private theorem clientState_readVecBitProg (w : ℕ) (args : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec w).clientState s (readVecBitProg args) = s := by
  unfold readVecBitProg
  dsimp only
  split_ifs
  · exact clientState_read w s _
  · exact clientState_read w s _
  · rw [StateTransitionSpec.clientState_bind, clientState_read,
      StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_bind, clientState_read,
      StateTransitionSpec.clientState_pure]
  · exact clientState_read w s _

theorem pascalDPCoordStep_realizes :
    Realizes .exact pascalDPCoordStep (appendWords encPascalDPEnv wordWords) wordWords
      PascalDPCoordSafe pascalDPCoordWork := by
  unfold pascalDPCoordStep
  realize [readVecBitProg_realizes, pascalRowStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | (rw [clientState_readVecBitProg, clientResult_width];
       exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => hs))
    | (dsimp only [pascalDPCoordWork]
       rw [clientState_readVecBitProg]
       apply le_of_eq; apply iterationWork_congr; intro _ _; rfl)

/-- Evaluates `pascalList D v t` (`0 ≤ t ≤ q`) into `bufBase + t * stride + idx` (`idx < C(D, t)`)
and leaves `lenBase[t] = D.choose t`. -/
def pascalDPProg (env : PascalDPEnv) : Memory.Prog ℕ := do
  let _ ← zeroFillProg (env.lenBase, env.q + 1)
  Memory.write env.lenBase 1
  Memory.write env.bufBase 1
  iterate pascalDPCoordStep env env.D 0

/-- Safety predicate for `pascalDPProg`. -/
abbrev PascalDPSafe (w : ℕ) (env : PascalDPEnv) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.lenBase, env.q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem env.lenBase 1 }
  let s3 : Memory.State := { s2 with mem := Function.update s2.mem env.bufBase 1 }
  Fits w 1 ∧ Fits w (env.q + 1) ∧
  ZeroFillSafe w (env.lenBase, env.q + 1) s ∧
  iterationSafe pascalDPCoordStep PascalDPCoordSafe w env env.D 0 s3

/-- Work function for `pascalDPProg`. -/
def pascalDPWork (env : PascalDPEnv) (s : Memory.State) : ℕ :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.lenBase, env.q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem env.lenBase 1 }
  let s3 : Memory.State := { s2 with mem := Function.update s2.mem env.bufBase 1 }
  (env.q + 1) + iterationWork pascalDPCoordStep pascalDPCoordWork env env.D 0 s3

theorem pascalDPProg_realizes :
    Realizes .exact pascalDPProg encPascalDPEnv wordWords PascalDPSafe pascalDPWork := by
  unfold pascalDPProg
  realize [zeroFillProg_realizes, pascalDPCoordStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact iterationSafe_imp h.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (dsimp only [pascalDPWork]
       apply Nat.add_le_add_left; apply le_of_eq; apply iterationWork_congr; intro _ _; rfl)

/-- Exact specification of `pascalDPProg`: computes `pascalList D (modeVec mode v) t` into
`bufBase + t * stride + idx` for all `t ≤ q` and `idx < D.choose t`, preserving all memory outside
`[lenBase, lenBase + q + 1)` and `[bufBase, bufBase + (q + 1) * stride)`. -/
theorem pascalDPProg_spec {w d : ℕ} (mode q stride vecAddr lenBase bufBase : ℕ)
    (v : Fin d → Bool) (s₀ : Memory.State)
    (hmode : mode ≤ 2)
    (hstride : pascalTotalLen (if mode = 0 then d else d + d) q ≤ stride)
    (hvec_disj1 : vecAddr + d ≤ lenBase)
    (hlen_disj : lenBase + q + 1 ≤ bufBase)
    (hfr : bufBase + (q + 1) * stride ≤ s₀.frontier)
    (hvec_mem : ∀ j : Fin d, s₀.mem (vecAddr + j.val) = if v j then 1 else 0)
    (hfit : Fits w (bufBase + (q + 1) * stride + 2 * d + q + 8)) :
    let D := if mode = 0 then d else d + d
    let env : PascalDPEnv := ⟨d, D, mode, q, stride, vecAddr, lenBase, bufBase⟩
    PascalDPSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (pascalDPProg env)) ∧
    memoryCost (pascalDPProg env) s₀ ≤
      (q + 1) + 2 + D * (1 + q * (2 * stride + 3)) ∧
    pascalDPWork env s₀ ≤ (q + 1) + D * (q * (stride + 1) + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (pascalDPProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < bufBase) ∨
        bufBase + (q + 1) * stride ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ t ≤ q, s'.mem (lenBase + t) = D.choose t) ∧
    (∀ t ≤ q, ∀ idx < D.choose t,
      s'.mem (bufBase + t * stride + idx) = (pascalList D (modeVec mode v) t).getD idx 0) := by
  dsimp only
  set D := if mode = 0 then d else d + d with hD_def
  let env : PascalDPEnv := ⟨d, D, mode, q, stride, vecAddr, lenBase, bufBase⟩
  let wVec : Fin D → Bool := modeVec mode v
  have hD_le_2d : D ≤ 2 * d := by rw [hD_def]; split_ifs <;> omega
  have hch_le : ∀ k ≤ D, ∀ t ≤ q, k.choose t ≤ stride := fun k hk t ht => by
    have h1 : k.choose t ≤ D.choose t := Nat.choose_le_choose t hk
    have h2 : D.choose t ≤ pascalTotalLen D q := by
      rw [pascalTotalLen_eq]
      exact Finset.single_le_sum (f := fun r => D.choose r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  have hst_pos : 1 ≤ stride := (pascalTotalLen_pos D q).trans hstride
  have hge1 : 1 ≤ (q + 1) * stride := Nat.mul_pos (Nat.succ_pos q) hst_pos
  have hzf := zeroFillProg_spec lenBase (q + 1) s₀ (by omega) (hfit.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s₀ (zeroFillProg (lenBase, q + 1))
  let s2 : Memory.State := { s1 with mem := Function.update s1.mem lenBase 1 }
  let s3 : Memory.State := { s2 with mem := Function.update s2.mem bufBase 1 }
  have hs3_fr : s3.frontier = s₀.frontier := hzf.2.2.2.1
  have hs3_out : ∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < bufBase) ∨
      bufBase + (q + 1) * stride ≤ a → s3.mem a = s₀.mem a := by
    intro a ha
    dsimp only [s3, s2]
    rw [Function.update_of_ne (by rcases ha with h | ⟨_, _⟩ | h <;> omega),
      Function.update_of_ne (by rcases ha with h | ⟨_, _⟩ | h <;> omega)]
    exact hzf.2.2.2.2.1 a (by rcases ha with h | ⟨_, _⟩ | h <;> [left; right; right] <;> omega)
  have hs3_len : ∀ t ≤ q, s3.mem (lenBase + t) = (0 : ℕ).choose t := by
    intro t ht
    dsimp only [s3, s2]
    rw [Function.update_of_ne (by omega)]
    cases t with
    | zero => simp
    | succ t' =>
      rw [Function.update_of_ne (by omega), hzf.2.2.2.2.2 (t' + 1) (by omega)]; simp
  have hs3_buf : ∀ t ≤ q, ∀ idx < (0 : ℕ).choose t,
      s3.mem (bufBase + t * stride + idx) =
        (pascalList 0 (fun j => wVec ⟨j.val, by omega⟩) t).getD idx 0 := by
    intro t ht idx hidx
    cases t with
    | zero =>
      have h0 : idx = 0 := by simpa using hidx
      subst h0; rw [pascalList_zero]; simp [s3]
    | succ t' => simp at hidx
  let prefixVec : ∀ k ≤ D, Fin k → Bool := fun k hk j => wVec ⟨j.val, by omega⟩
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun k kCur st =>
    k = kCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < bufBase) ∨
        bufBase + (q + 1) * stride ≤ a → st.mem a = s₀.mem a) ∧
    (∀ t ≤ q, st.mem (lenBase + t) = k.choose t) ∧
    (∀ (hk : k ≤ D), ∀ t ≤ q, ∀ idx < k.choose t,
      st.mem (bufBase + t * stride + idx) = (pascalList k (prefixVec k hk) t).getD idx 0)
  have houter := iterate_spec_full pascalDPCoordStep PascalDPCoordSafe pascalDPCoordWork
    env (1 + q * (2 * stride + 3)) (q * (stride + 1)) D InvOut
    (fun k hk kCur st hinvOut => by
      obtain ⟨rfl, hstfr, hstout, hstlen, hstbuf⟩ := hinvOut
      have hvec_st : ∀ j : Fin d, st.mem (vecAddr + j.val) = if v j then 1 else 0 := fun j => by
        rw [hstout _ (Or.inl (by omega))]; exact hvec_mem j
      have hk_cond : if mode = 0 then k < d else k < d + d := by
        rw [hD_def] at hk; split_ifs with hm0 <;> simp_all
      have hbit := readVecBitProg_spec mode vecAddr k v st (by rw [hstfr]; omega)
        hvec_st hk_cond (hfit.of_le (by omega))
      set bit := (Memory.spec 0).clientResult st (readVecBitProg ((d, mode), (vecAddr, k)))
      have hbit_eq : bit = if wVec ⟨k, hk⟩ then 1 else 0 := by
        dsimp only [bit, wVec]
        by_cases hm0 : mode = 0
        · have h1 := hbit.2.2.2.2.1 hm0 (by simpa [hm0] using hk_cond)
          have hmv : modeVec mode v ⟨k, hk⟩ = v ⟨k, by simpa [hm0] using hk_cond⟩ := by
            subst hm0; exact modeVec_zero v ⟨k, by simpa using hk_cond⟩
          simp only [hmv]; subst hm0; exact h1
        · by_cases hm1 : mode = 1
          · have h1 := hbit.2.2.2.2.2.1 hm1 (by simpa [hm1] using hk_cond)
            have hmv : modeVec mode v ⟨k, hk⟩ = cpPadX v ⟨k, by simpa [hm1] using hk_cond⟩ := by
              subst hm1; exact modeVec_one v ⟨k, by simpa using hk_cond⟩
            simp only [hmv]; subst hm1; exact h1
          · have hm2 : mode = 2 := by omega
            have h1 := hbit.2.2.2.2.2.2 hm2 (by simpa [hm2] using hk_cond)
            have hmv : modeVec mode v ⟨k, hk⟩ = cpPadY v ⟨k, by simpa [hm2] using hk_cond⟩ := by
              subst hm2; exact modeVec_two v ⟨k, by simpa using hk_cond⟩
            simp only [hmv]; subst hm2; exact h1
      let rowEnv : PascalRowEnv := ⟨q, stride, lenBase, bufBase, bit⟩
      let InvRow : ℕ → ℕ → Memory.State → Prop := fun r rCur st' =>
        r = rCur ∧ st'.frontier = s₀.frontier ∧
        (∀ a, a < lenBase ∨ (lenBase + q + 1 ≤ a ∧ a < bufBase) ∨
            bufBase + (q + 1) * stride ≤ a → st'.mem a = s₀.mem a) ∧
        (∀ t ≤ q - r, st'.mem (lenBase + t) = k.choose t) ∧
        (∀ t, q - r < t → t ≤ q → st'.mem (lenBase + t) = (k + 1).choose t) ∧
        (∀ t ≤ q - r, ∀ idx < k.choose t,
          st'.mem (bufBase + t * stride + idx) =
            (pascalList k (prefixVec k (by omega)) t).getD idx 0) ∧
        (∀ t, q - r < t → t ≤ q → ∀ idx < (k + 1).choose t,
          st'.mem (bufBase + t * stride + idx) =
            (pascalList (k + 1) (prefixVec (k + 1) hk) t).getD idx 0)
      have hrow := iterate_spec_full pascalRowStep PascalRowStepSafe
        (fun y st' => st'.mem ((Prod.fst y).lenBase + ((Prod.fst y).q - Prod.snd y - 1)))
        rowEnv (2 * stride + 3) stride q InvRow
        (fun r hr rCur st' hinvRow => by
          obtain ⟨rfl, hfr', hout', hlen_lo, hlen_hi, hbuf_lo, hbuf_hi⟩ := hinvRow
          set t := q - r
          have ht1 : 1 ≤ t := by omega
          have htq : t ≤ q := by omega
          have hlt_eq : st'.mem (lenBase + t) = k.choose t := hlen_lo t (by omega)
          have hlp_eq : st'.mem (lenBase + (t - 1)) = k.choose (t - 1) := hlen_lo (t - 1) (by omega)
          have hsum_ch : k.choose t + k.choose (t - 1) = (k + 1).choose t := by
            obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
            rw [ht', Nat.choose_succ_succ, Nat.add_comm]; simp
          have hsum_le : k.choose t + k.choose (t - 1) ≤ stride := by
            rw [hsum_ch]; exact hch_le (k + 1) hk t htq
          have htmul : (t + 1) * stride ≤ (q + 1) * stride :=
            Nat.mul_le_mul_right stride (by omega)
          rw [Nat.add_one_mul] at htmul
          have htm1_mul : (t - 1) * stride + stride = t * stride := by
            obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
            rw [ht']; simp [Nat.add_one_mul]
          set srcBase := bufBase + (t - 1) * stride
          set dstBase := bufBase + t * stride + k.choose t
          let copyEnv : PascalCopyEnv := ⟨srcBase, dstBase, bit⟩
          let InvCopy : ℕ → ℕ → Memory.State → Prop := fun j jCur st'' =>
            j = jCur ∧ st''.frontier = s₀.frontier ∧
            (∀ a, a < dstBase ∨ dstBase + k.choose (t - 1) ≤ a → st''.mem a = st'.mem a) ∧
            (∀ i < j, st''.mem (dstBase + i) =
              if wVec ⟨k, hk⟩ then
                (pascalList k (prefixVec k (by omega)) (t - 1)).getD i 0
              else 0)
          have hcopy := iterate_spec_full pascalCopyStep PascalCopyStepSafe (fun _ _ => 0)
            copyEnv 2 0 (k.choose (t - 1)) InvCopy
            (fun j hj jCur st'' hinvCopy => by
              obtain ⟨rfl, hfr'', hout'', hdone''⟩ := hinvCopy
              have hsrc_lt : srcBase + j < dstBase := by omega
              have hsrc_val : st''.mem (srcBase + j) =
                  (pascalList k (prefixVec k (by omega)) (t - 1)).getD j 0 := by
                rw [hout'' _ (Or.inl hsrc_lt)]
                exact hbuf_lo (t - 1) (by omega) j hj
              have hval_le : st''.mem (srcBase + j) ≤ 1 := by
                rw [hsrc_val]; exact pascalList_getD_le_one _ _ _
              have hstep_c : pascalCopyStep (copyEnv, j) =
                  (Memory.read (srcBase + j) >>= fun val =>
                    Memory.write (dstBase + j) (if bit = 1 then val else 0) >>= fun _ =>
                    pure (j + 1)) := rfl
              refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [copyEnv]; omega),
                  hfit.of_le (by dsimp only [copyEnv]; omega), hfit.of_le (by omega)⟩,
                ?_, ?_, le_rfl, ?_⟩
              · rw [hstep_c]
                refine validHistory_read_bind (by rw [hfr'']; omega) ?_
                have hvfit : Fits w (if bit = 1 then st''.mem (srcBase + j) else 0) := by
                  split_ifs <;> exact hfit.of_le (by omega)
                exact validHistory_write_bind (by rw [hfr'']; omega) hvfit
                  (validHistory_pure w _ _)
              · rw [hstep_c, memoryCost_bind', memoryCost_read, clientState_read,
                  memoryCost_bind', memoryCost_write, memoryCost_pure]
              · rw [hstep_c, StateTransitionSpec.clientResult_bind, clientResult_read,
                  clientState_read, StateTransitionSpec.clientResult_bind, clientState_write,
                  StateTransitionSpec.clientResult_pure,
                  StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
                  StateTransitionSpec.clientState_bind, clientState_write,
                  StateTransitionSpec.clientState_pure]
                refine ⟨rfl, hfr'', fun a ha => ?_, fun i hi => ?_⟩
                · dsimp only
                  rw [Function.update_of_ne (show a ≠ dstBase + j by omega)]
                  exact hout'' a ha
                · dsimp only
                  by_cases hij : i = j
                  · subst hij; simp only [Function.update_self, hsrc_val, hbit_eq]
                    cases wVec ⟨k, hk⟩ <;> simp
                  · rw [Function.update_of_ne (show dstBase + i ≠ dstBase + j by omega)]
                    exact hdone'' i (by omega))
            0 st' ⟨rfl, hfr', fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          have hstep_r : pascalRowStep (rowEnv, r) =
              (Memory.read (lenBase + t) >>= fun lt =>
                Memory.read (lenBase + (t - 1)) >>= fun lp =>
                iterate pascalCopyStep ⟨bufBase + (t - 1) * stride,
                  bufBase + t * stride + lt, bit⟩ lp 0 >>= fun _ =>
                Memory.write (lenBase + t) (lt + lp) >>= fun _ => pure (r + 1)) := rfl
          have hsafe_r : PascalRowStepSafe w (rowEnv, r) st' := by
            have hmul_sub : (q - r - 1) * stride = (t - 1) * stride := rfl
            have hmul_t : (q - r) * stride = t * stride := rfl
            refine ⟨hr, hfit.of_le (by omega), hfit.of_le (by dsimp only [rowEnv]; omega),
              hfit.of_le (by omega),
              hfit.of_le (by dsimp only [rowEnv]; rw [hmul_sub]; omega), ?_, ?_, ?_⟩
            · dsimp only [rowEnv]; rw [hlt_eq, hmul_t]; exact hfit.of_le (by omega)
            · dsimp only [rowEnv]; rw [hlt_eq, hlp_eq]; exact hfit.of_le (by omega)
            · dsimp only [rowEnv]; rw [hlt_eq, hlp_eq]; exact hcopy.1
          refine ⟨hsafe_r, ?_, ?_, ?_, ?_⟩
          · rw [hstep_r]
            refine validHistory_read_bind (by rw [hfr']; omega)
              (validHistory_read_bind (by rw [hfr']; omega) ?_)
            rw [hlt_eq, hlp_eq]
            refine validHistory_bind_step hcopy.2.1 ?_
            rw [clientState_width]
            exact validHistory_write_bind (by rw [hcopy.2.2.2.2.2.1]; omega)
              (hfit.of_le (by omega)) (validHistory_pure w _ _)
          · rw [hstep_r, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hlt_eq,
              hlp_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_write,
              memoryCost_pure]
            have h1 : memoryCost (iterate pascalCopyStep copyEnv (k.choose (t - 1)) 0) st' ≤
                k.choose (t - 1) * 2 := hcopy.2.2.1
            have h2 := hch_le k (by omega) (t - 1) (by omega)
            dsimp only [copyEnv, srcBase, dstBase] at h1
            omega
          · dsimp only [rowEnv]; rw [hlp_eq]; exact hch_le k (by omega) (t - 1) (by omega)
          · rw [hstep_r, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, hlt_eq, hlp_eq, StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_bind, clientState_write,
              StateTransitionSpec.clientResult_pure,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
              hlt_eq, hlp_eq, StateTransitionSpec.clientState_bind,
              StateTransitionSpec.clientState_bind, clientState_write,
              StateTransitionSpec.clientState_pure, hsum_ch]
            obtain ⟨_, hfr'', hout'', hdone''⟩ := hcopy.2.2.2.2
            refine ⟨rfl, hfr'', fun a ha => ?_, fun t' ht' => ?_, fun t' ht'1 ht'2 => ?_,
              fun t' ht' idx hidx => ?_, fun t' ht'1 ht'2 idx hidx => ?_⟩
            · dsimp only
              rw [Function.update_of_ne (show a ≠ lenBase + t by
                  rcases ha with h | ⟨_, _⟩ | h <;> omega),
                hout'' a (by rcases ha with h | ⟨_, _⟩ | h <;> [left; left; right] <;> omega)]
              exact hout' a ha
            · dsimp only
              rw [Function.update_of_ne (show lenBase + t' ≠ lenBase + t by omega),
                hout'' _ (Or.inl (by omega))]
              exact hlen_lo t' (by omega)
            · dsimp only
              by_cases hteq : t' = t
              · subst hteq; simp
              · rw [Function.update_of_ne (show lenBase + t' ≠ lenBase + t by omega),
                  hout'' _ (Or.inl (by omega))]
                exact hlen_hi t' (by omega) ht'2
            · dsimp only
              have hne_buf : bufBase + t' * stride + idx < dstBase := by
                have h1 : (t' + 1) * stride ≤ t * stride := Nat.mul_le_mul_right stride (by omega)
                rw [Nat.add_one_mul] at h1
                have h2 := hch_le k (by omega) t' (by omega)
                omega
              rw [Function.update_of_ne (show bufBase + t' * stride + idx ≠ lenBase + t by omega),
                hout'' _ (Or.inl hne_buf)]
              exact hbuf_lo t' (by omega) idx hidx
            · dsimp only
              by_cases hteq : t' = t
              · subst hteq
                rw [Function.update_of_ne (show bufBase + t * stride + idx ≠ lenBase + t by omega)]
                obtain ⟨t₀, ht₀⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
                have hcomp : prefixVec (k + 1) hk ∘ Fin.castSucc = prefixVec k (by omega) := rfl
                have hlast : prefixVec (k + 1) hk (Fin.last k) = wVec ⟨k, hk⟩ := rfl
                have hlenL : (pascalList k (prefixVec k (by omega)) (t₀ + 1)).length =
                    k.choose (t₀ + 1) := pascalList_length _ _ _
                have hlenR : ((pascalList k (prefixVec k (by omega)) t₀).map
                    fun x => if wVec ⟨k, hk⟩ then x else 0).length = k.choose t₀ := by
                  rw [List.length_map, pascalList_length]
                by_cases hlt : idx < k.choose (t₀ + 1)
                · have hlt_dst : bufBase + t * stride + idx < dstBase := by
                    dsimp only [dstBase]; rw [ht₀]; exact Nat.add_lt_add_left hlt _
                  rw [hout'' _ (Or.inl hlt_dst), ht₀, pascalList_succ_succ, hcomp, hlast,
                    list_getD_of_lt _ _ (by rw [List.length_append, hlenL]; omega),
                    List.getElem_append_left (by omega),
                    ← list_getD_of_lt _ _ (by omega)]
                  exact hbuf_lo (t₀ + 1) (by omega) idx hlt
                · have hj : idx - k.choose (t₀ + 1) < k.choose t₀ := by
                    rw [ht₀, Nat.choose_succ_succ, Nat.succ_eq_add_one] at hidx; omega
                  have haddr : bufBase + t * stride + idx =
                      dstBase + (idx - k.choose (t₀ + 1)) := by
                    dsimp only [dstBase]; rw [ht₀, Nat.succ_eq_add_one]; omega
                  have ht_sub : t - 1 = t₀ := by omega
                  have hd := hdone'' (idx - k.choose (t₀ + 1)) (by rw [ht_sub]; exact hj)
                  dsimp only [copyEnv, srcBase, dstBase] at hd ⊢
                  have hRHS : (pascalList (k + 1) (prefixVec (k + 1) hk) t).getD idx 0 =
                      if wVec ⟨k, hk⟩ = true then
                        (pascalList k (prefixVec k (by omega)) t₀).getD (idx - k.choose (t₀ + 1)) 0
                      else 0 := by
                    rw [ht₀, pascalList_succ_succ, hcomp, hlast,
                      list_getD_of_lt _ _ (by rw [List.length_append, hlenL, hlenR]; omega),
                      List.getElem_append_right (by omega), List.getElem_map]
                    simp only [hlenL, ← list_getD_of_lt (pascalList k (prefixVec k (by omega)) t₀) 0
                      (i := idx - k.choose (t₀ + 1)) (by rw [pascalList_length]; exact hj)]
                  rw [haddr]
                  dsimp only [dstBase]
                  rw [hd, ht_sub, hRHS]
              · have hge_buf : dstBase + k.choose (t - 1) ≤ bufBase + t' * stride + idx := by
                  have h1 : (t + 1) * stride ≤ t' * stride :=
                    Nat.mul_le_mul_right stride (by omega)
                  rw [Nat.add_one_mul] at h1
                  omega
                rw [Function.update_of_ne (show bufBase + t' * stride + idx ≠ lenBase + t by omega),
                  hout'' _ (Or.inr hge_buf)]
                exact hbuf_hi t' (by omega) ht'2 idx hidx)
        0 st ⟨rfl, hstfr, hstout, fun t ht => hstlen t (by omega), fun _ h1 h2 => by omega,
          fun t ht idx hidx => hstbuf (by omega) t (by omega) idx hidx, fun _ h1 h2 => by omega⟩
      have hstep_c : pascalDPCoordStep (env, k) =
          (readVecBitProg ((d, mode), (vecAddr, k)) >>= fun b =>
            iterate pascalRowStep ⟨q, stride, lenBase, bufBase, b⟩ q 0 >>= fun _ =>
            pure (k + 1)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hbit.1, hrow.1⟩, ?_, ?_, ?_, ?_⟩
      · rw [hstep_c]
        refine validHistory_bind_step hbit.2.1 ?_
        rw [clientState_width, hbit.2.2.2.1, clientResult_width]
        exact validHistory_bind_step hrow.2.1 (validHistory_pure w _ _)
      · rw [hstep_c, memoryCost_bind', hbit.2.2.1, clientState_width 0, hbit.2.2.2.1,
          memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have h1 : memoryCost (iterate pascalRowStep rowEnv q 0) st ≤ q * (2 * stride + 3) :=
          hrow.2.2.1
        dsimp only [rowEnv, bit] at h1
        omega
      · exact hrow.2.2.2.1
      · rw [hstep_c, StateTransitionSpec.clientResult_bind, hbit.2.2.2.1,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, hbit.2.2.2.1,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr', hout', hlen_lo, hlen_hi, hbuf_lo, hbuf_hi⟩ := hrow.2.2.2.2
        refine ⟨rfl, hfr', hout', fun t ht => ?_, fun _ t ht idx hidx => ?_⟩
        · cases t with
          | zero => simpa using hlen_lo 0 (by omega)
          | succ t' => exact hlen_hi (t' + 1) (by omega) ht
        · cases t with
          | zero =>
            have h0 : idx = 0 := by simpa using hidx
            subst h0
            have := hbuf_lo 0 (by omega) 0 (by simp)
            rw [pascalList_zero] at this ⊢
            exact this
          | succ t' => exact hbuf_hi (t' + 1) (by omega) ht idx hidx)
    0 s3 ⟨rfl, hs3_fr, hs3_out, hs3_len, fun _ => hs3_buf⟩
  have hprog_eq : pascalDPProg env =
      (zeroFillProg (lenBase, q + 1) >>= fun _ =>
        Memory.write lenBase 1 >>= fun _ =>
        Memory.write bufBase 1 >>= fun _ =>
        iterate pascalDPCoordStep env D 0) := rfl
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [env]; omega), hzf.1, houter.1⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hzf.2.1 ?_
    rw [clientState_width]
    refine validHistory_write_bind (by rw [hzf.2.2.2.1]; omega) (hfit.of_le (by omega)) ?_
    exact validHistory_write_bind (by rw [hzf.2.2.2.1]; omega) (hfit.of_le (by omega)) houter.2.1
  · rw [hprog_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_write,
      clientState_write, memoryCost_bind', memoryCost_write, clientState_write]
    have h1 := hzf.2.2.1
    have h2 : memoryCost (iterate pascalDPCoordStep env D 0) s3 ≤
        D * (1 + q * (2 * stride + 3)) := houter.2.2.1
    dsimp only [s3, s2, s1] at h2 ⊢
    rw [← hD_def]; omega
  · dsimp only [pascalDPWork]
    have h1 : iterationWork pascalDPCoordStep pascalDPCoordWork env D 0 s3 ≤
        D * (q * (stride + 1) + 1) := houter.2.2.2.1
    dsimp only [s3, s2, s1, env] at h1 ⊢
    rw [← hD_def]; omega
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      clientState_write, StateTransitionSpec.clientState_bind, clientState_write]
    obtain ⟨_, hfr', hout', hlen', hbuf'⟩ := houter.2.2.2.2
    refine ⟨hfr', hout', hlen', fun t ht idx hidx => ?_⟩
    have h := hbuf' le_rfl t ht idx hidx
    have heq : prefixVec D le_rfl = wVec := by funext j; rfl
    simpa only [heq] using h

end Papers.arxiv_2410_22477
