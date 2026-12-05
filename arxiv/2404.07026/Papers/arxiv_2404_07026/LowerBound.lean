module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_07026.BiasedIndex
public import Papers.arxiv_2404_07026.Model
public import Papers.arxiv_2404_07026.Prelims
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity Lower Bounds for `chain_{n,k}` and `aug-chain_{n,k}` (Section 3)

This module formalizes Section 3 (`lb.tex` and `augchain.tex`) of Janani Sundaresan,
*Optimal Communication Complexity of Chained Index* (`arXiv:2404.07026`), proving the optimal
`Ω(n - k log n)` randomized blackboard communication complexity lower bounds for both
`aug-chain_{n,k}` (**Theorem 3.12**, `thm:aug-chain-lb`) and `chain_{n,k}` (**Theorem 1.3**,
`thm:main`), together with **Observation 3.3** (`obs:indep-sigma-Z`), **Claim 3.4**
(`clm:entropy-low`), and **Lemma 3.5** (`lem:dist-ub`).

## Main definitions

* `Papers.arxiv_2404_07026.augChainHardDistBiased`,
  `Papers.arxiv_2404_07026.augChainHardDist`: the hard input distribution `D` for
  `aug-chain_{n,k}` (with general prior `pZ` and uniform `Z`).
* `Papers.arxiv_2404_07026.chainHardDist`: the hard input distribution `D` for `chain_{n,k}`
  (`lb.tex:58-64`).

## Main results

* `Papers.arxiv_2404_07026.chainHardDist_cond_indep`: **Observation 3.3** (`obs:indep-sigma-Z`),
  conditional independence of `(X_i, σ_i)` from the preceding transcript `Γ_{< i}` given `Z`.
* `Papers.arxiv_2404_07026.chainHardDist_entropy_low`: **Claim 3.4** (`clm:entropy-low`),
  `H(Z | Γ) ≤ 24 / 25` for any deterministic protocol succeeding with probability `≥ 2 / 3`.
* `Papers.arxiv_2404_07026.augChain_dist_entropy_lower_bound`,
  `Papers.arxiv_2404_07026.chain_dist_entropy_lower_bound`: **Lemma 3.5** (`lem:dist-ub`),
  establishing both the sharp `2 / n` bound (in terms of `∑ H(M_j | Γ_{< j})` and `H(M)`) and
  the literal `12 / n` bound stated in `lb.tex:121`.
* `Papers.arxiv_2404_07026.augChain_comm_lower_bound`: **Theorem 3.12** (`thm:aug-chain-lb`),
  proving `n / 75 - k log₂ n ≤ s` (and `1 ≤ s`) for all `n, k ≥ 1`.
* `Papers.arxiv_2404_07026.chain_comm_lower_bound`: **Theorem 1.3** (`thm:main`), proving
  `n / 75 - k log₂ n ≤ s` (and `1 ≤ s`) for all `n, k ≥ 1`, plus non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib Cslib.Probability.PMF
open scoped ENNReal

/-! ### Hard input distributions for `aug-chain_{n,k}` and `chain_{n,k}` -/

/-- Hard distribution for `aug-chain_{n,k}` with an arbitrary prior `pZ : PMF Bool` on the target
bit `Z`: sample `z ~ pZ`, then independently for each `i : Fin k` sample `(X_i, σ_i)` uniformly
from `balancedPairsWithBit n z` and reveal `augReveal X_i σ_i`. -/
noncomputable def augChainHardDistBiased (n k : ℕ) (hn : 2 ≤ n) (heven : Even n) (pZ : PMF Bool) :
    PMF (Bool × AugChainInput n k) :=
  pZ.bind fun z =>
    (pi fun _ : Fin k =>
      uniformOfFinset (balancedPairsWithBit n z) (balancedPairsWithBit_nonempty hn heven z)).map
      fun xs => (z, (fun i => (xs i).1, fun i => augReveal (xs i).1 (xs i).2))

/-- Hard distribution `D` for `aug-chain_{n,k}` with uniform target bit `Z ~ Uniform(Bool)`. -/
noncomputable def augChainHardDist (n k : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    PMF (Bool × AugChainInput n k) :=
  augChainHardDistBiased n k hn heven (uniformOfFintype Bool)

/-- Hard distribution `D` for `chain_{n,k}` (`lb.tex:58-64`), obtained from `augChainHardDist` by
forgetting the revealed prefixes `X_i(< σ_i)`. -/
noncomputable def chainHardDist (n k : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    PMF (Bool × ChainInput n k) :=
  (augChainHardDist n k hn heven).map fun t => (t.1, (t.2.1, fun i => (t.2.2 i).1))

theorem mem_support_augChainHardDistBiased {n k : ℕ} {hn : 2 ≤ n} {heven : Even n}
    {pZ : PMF Bool} {t : Bool × AugChainInput n k}
    (ht : t ∈ (augChainHardDistBiased n k hn heven pZ).support) :
    t.2 ∈ AugChainPromise n k ∧ ∀ i : Fin k, t.2.1 i (t.2.2 i).1 = t.1 := by
  obtain ⟨z, _, ht'⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨xs, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
  have hall : ∀ i : Fin k, (xs i).1 (xs i).2 = z := by
    intro i
    have hi := (mem_support_pi_iff _ xs).mp hxs i
    have hmem : xs i ∈ balancedPairsWithBit n z := by
      rw [PMF.mem_support_iff, uniformOfFinset_apply] at hi
      by_contra hnot; simp [hnot] at hi
    exact (mem_balancedPairsWithBit_iff.mp hmem).2
  refine ⟨mem_augChainPromise_iff.mpr ⟨fun i => by simp only [augReveal_fst], z, fun i => by
    simp only [augReveal_fst]; exact hall i⟩, fun i => by simp only [augReveal_fst]; exact hall i⟩

theorem mem_support_chainHardDist {n k : ℕ} {hn : 2 ≤ n} {heven : Even n}
    {t : Bool × ChainInput n k}
    (ht : t ∈ (chainHardDist n k hn heven).support) :
    t.2 ∈ ChainPromise n k ∧ ∀ i : Fin k, t.2.1 i (t.2.2 i) = t.1 := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  have ⟨hprom, hall⟩ := mem_support_augChainHardDistBiased hu
  exact ⟨mem_chainPromise_iff.mpr ⟨u.1, hall⟩, hall⟩

/-! ### Observation 3.3: Conditional independence given `Z` (`obs:indep-sigma-Z`) -/

/-- **Observation 3.3** (`obs:indep-sigma-Z`, `lb.tex:84-89`): under `chainHardDist`, for any
fixed bit `z : Bool` and any round `i : Fin k`, the pair `(X_i, σ_i)` is independent of all other
inputs (hence of the preceding blackboard transcript `Γ_{< i}`) conditioned on `Z = z`. -/
theorem chainHardDist_cond_indep {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (z : Bool)
    (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)) (i : Fin k) :
    let condZ : PMF (ChainInput n k) :=
      (pi fun _ : Fin k =>
        uniformOfFinset (balancedPairsWithBit n z) (balancedPairsWithBit_nonempty hn heven z)).map
        fun xs => (fun j => (xs j).1, fun j => (xs j).2)
    AreIndep (condZ.map fun p =>
      (tuplePrefix (π.boundedTranscript p.1 p.2) i, (p.1 i, p.2 i))) := by
  classical
  intro condZ
  -- Express `tuplePrefix (π.boundedTranscript x r) i` as a function of coordinates `j ≠ i` alone.
  have hprefix_indep :
      ∀ (x₁ x₂ : Fin k → Fin n → Bool) (r₁ r₂ : Fin k → Fin n),
        (∀ j : Fin k, j < i → x₁ j = x₂ j ∧ r₁ j = r₂ j) →
        tuplePrefix (π.boundedTranscript x₁ r₁) i = tuplePrefix (π.boundedTranscript x₂ r₂) i := by
    have haux :
        ∀ {m : ℕ} {X : Fin m → Type} {Rev : Fin m → Type}
          (π' : BlackboardProtocol m X Rev)
          (x₁ x₂ : ∀ j, X j) (r₁ r₂ : ∀ j, Rev j) (i : Fin m),
          (∀ j : Fin m, j < i → x₁ j = x₂ j ∧ r₁ j = r₂ j) →
          ∀ j : Fin m, j < i → π'.messagesAt x₁ r₁ j = π'.messagesAt x₂ r₂ j := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _ i; exact i.elim0
      | succ m ih =>
        intro X Rev π' x₁ x₂ r₁ r₂ i hlt j hj
        let tr : MsgTree (X 0)
            (Rev 0 → BlackboardProtocol m (fun u => X u.succ) (fun u => Rev u.succ)) := π'
        have h0lt : (0 : Fin (m + 1)) < i := lt_of_le_of_lt (Fin.zero_le j) hj
        have ⟨hx0, hr0⟩ := hlt 0 h0lt
        induction j using Fin.cases with
        | zero =>
          change (BlackboardProtocol.round tr).messagesAt x₁ r₁ 0 =
            (BlackboardProtocol.round tr).messagesAt x₂ r₂ 0
          simp only [BlackboardProtocol.messagesAt_zero, hx0]
        | succ j' =>
          cases i using Fin.cases with
          | zero => exact absurd hj (Fin.not_lt_zero _)
          | succ i' =>
            change (BlackboardProtocol.round tr).messagesAt x₁ r₁ j'.succ =
              (BlackboardProtocol.round tr).messagesAt x₂ r₂ j'.succ
            simp only [BlackboardProtocol.messagesAt_succ, hx0, hr0]
            exact ih ((tr.run (x₂ 0)) (r₂ 0)) (fun u => x₁ u.succ) (fun u => x₂ u.succ)
              (fun u => r₁ u.succ) (fun u => r₂ u.succ) i'
              (fun u hu => hlt u.succ (Fin.succ_lt_succ_iff.mpr hu)) j'
              (Fin.succ_lt_succ_iff.mp hj)
    intro x₁ x₂ r₁ r₂ hlt
    funext u
    have hult : (⟨u.1, u.2.trans i.2⟩ : Fin k) < i := u.2
    have hmsg := haux π x₁ x₂ r₁ r₂ i hlt ⟨u.1, u.2.trans i.2⟩ hult
    have hr := (hlt ⟨u.1, u.2.trans i.2⟩ hult).2
    simp only [tuplePrefix_apply, BlackboardProtocol.boundedTranscript_eq,
      BlackboardProtocol.boundedTranscriptWith_apply, BlackboardProtocol.boundedMessagesWith_apply,
      hmsg, hr]
  -- Split `pi` into coordinate `i` and all remaining coordinates using `pi_bind_update_pair`.
  set q := uniformOfFinset (balancedPairsWithBit n z) (balancedPairsWithBit_nonempty hn heven z)
  let base : PMF (Fin k → (Fin n → Bool) × Fin n) := pi fun _ : Fin k => q
  let preOf (xs : Fin k → (Fin n → Bool) × Fin n) :=
    tuplePrefix (π.boundedTranscript (fun j => (xs j).1) (fun j => (xs j).2)) i
  have hpre_upd (xs : Fin k → (Fin n → Bool) × Fin n) (v : (Fin n → Bool) × Fin n) :
      preOf (Function.update xs i v) = preOf xs := by
    apply hprefix_indep
    intro j hj
    have hne : j ≠ i := ne_of_lt hj
    simp [Function.update_of_ne hne]
  have hjoint_eq :
      condZ.map (fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i, (p.1 i, p.2 i))) =
      (base.map preOf).bind fun pre => q.map fun v => (pre, v) := by
    have h1 :
        condZ.map (fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i, (p.1 i, p.2 i))) =
        base.map fun xs => (preOf xs, xs i) := by
      simp only [condZ, base, q, preOf, PMF.map_comp, Function.comp_def]
    rw [h1]
    have hsplit := pi_bind_update_pair (fun _ : Fin k => q) i
    have h2 := congrArg (PMF.map fun pair : ((Fin n → Bool) × Fin n) ×
        (Fin k → (Fin n → Bool) × Fin n) => (preOf pair.2, pair.1)) hsplit
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h2
    have h2' : base.map (fun xs => (preOf xs, xs i)) =
        q.bind fun v => (pi (Function.update (fun _ : Fin k => q) i (PMF.pure v))).map
          fun xs => (preOf xs, v) := h2.symm
    rw [h2']
    -- For every `v`, `(pi (Function.update _ i (pure v))).map preOf = base.map preOf`.
    have hconst (v : (Fin n → Bool) × Fin n) :
        (pi (Function.update (fun _ : Fin k => q) i (PMF.pure v))).map preOf = base.map preOf := by
      have hupd : pi (Function.update (fun _ : Fin k => q) i (PMF.pure v)) =
          base.map fun xs => Function.update xs i v := by
        ext ys
        rw [pi_apply, PMF.map_apply, tsum_fintype]
        by_cases hysi : ys i = v
        · have hterm :
              (∑ xs : Fin k → (Fin n → Bool) × Fin n,
                if ys = Function.update xs i v then base xs else 0) =
              ∑ xs : Fin k → (Fin n → Bool) × Fin n,
                if ∀ j ≠ i, xs j = ys j then base xs else 0 := by
            refine Finset.sum_congr rfl fun xs _ => ?_
            have hiff : (ys = Function.update xs i v) ↔ (∀ j ≠ i, xs j = ys j) := by
              constructor
              · intro heq j hj
                have := congrFun heq j
                rw [Function.update_of_ne hj] at this
                exact this.symm
              · intro hall
                funext j
                by_cases hj : j = i
                · subst hj; simp [hysi]
                · simp [Function.update_of_ne hj, hall j hj]
            split_ifs with ha hb1 hb2
            · rfl
            · exact absurd (hiff.mp ha) hb1
            · exact absurd (hiff.mpr hb2) ha
            · rfl
          refine Eq.trans ?_ (Eq.trans (Finset.sum_congr rfl fun xs _ => ?_) hterm).symm
          swap
          · split_ifs <;> rfl
          have hsum_eq :
              ∑ xs : Fin k → (Fin n → Bool) × Fin n,
                (if ∀ j ≠ i, xs j = ys j then base xs else 0) =
              ∑ u : (Fin n → Bool) × Fin n, base (Function.update ys i u) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun xs _ => xs i) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro xs₁ h₁ xs₂ h₂ hxi
              have h₁' := (Finset.mem_filter.mp h₁).2
              have h₂' := (Finset.mem_filter.mp h₂).2
              funext j
              by_cases hj : j = i
              · subst hj; exact hxi
              · exact (h₁' j hj).trans (h₂' j hj).symm
            · intro u _
              refine ⟨Function.update ys i u, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro j hj; exact Function.update_of_ne hj _ _
            · intro xs hxs
              have hxs' := (Finset.mem_filter.mp hxs).2
              congr 1; funext j
              by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact hxs' j hj
          rw [hsum_eq]
          have hfact (u : (Fin n → Bool) × Fin n) :
              base (Function.update ys i u) =
              q u * ∏ j ∈ Finset.univ.erase i, q (ys j) := by
            rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          simp_rw [hfact, ← Finset.sum_mul]
          have hqsum : ∑ u : (Fin n → Bool) × Fin n, q u = 1 := by
            have := q.tsum_coe; rwa [tsum_fintype] at this
          rw [hqsum, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            Function.update_self, PMF.pure_apply, hysi]
          simp only [↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            Function.update_self, PMF.pure_apply]
          simp only [hysi, ↓reduceIte, zero_mul]
          symm
          exact Finset.sum_eq_zero fun xs _ => by
            have hne : ys ≠ Function.update xs i v := fun h =>
              hysi (by have := congrFun h i; simpa using this)
            simp [hne]
      rw [hupd, PMF.map_comp]
      congr 1; funext xs; exact hpre_upd xs v
    have h3 :
        q.bind (fun v => (pi (Function.update (fun _ : Fin k => q) i (PMF.pure v))).map
          fun xs => (preOf xs, v)) =
        q.bind fun v => (base.map preOf).map fun pre => (pre, v) := by
      congr 1; funext v
      have hm : (pi (Function.update (fun _ : Fin k => q) i (PMF.pure v))).map
          (fun xs => (preOf xs, v)) =
          ((pi (Function.update (fun _ : Fin k => q) i (PMF.pure v))).map preOf).map (·, v) := by
        rw [PMF.map_comp]; rfl
      rw [hm, hconst v]
    rw [h3]
    ext ⟨pre, v⟩
    rw [bind_map_prodMk_apply, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single v]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single pre]
      · simp [mul_comm]
      · intro pre' _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v' _ hne
      refine mul_eq_zero_of_right _ ?_
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun pre' _ => by
        simp [show ¬((pre, v) = (pre', v')) from fun h => hne (Prod.mk.inj h).2.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hjoint_eq, areIndep_iff]
  intro pre v
  have hfst : ((base.map preOf).bind fun pre => q.map fun v => (pre, v)).map Prod.fst =
      base.map preOf := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconstQ : ∀ p : Fin i.1 → BoundedBits π.worstCaseCost × Fin n,
        q.map (fun _ => p) = PMF.pure p := fun _ => PMF.map_const _ _
    simp_rw [hconstQ, PMF.bind_pure]
  have hsnd : ((base.map preOf).bind fun pre => q.map fun v => (pre, v)).map Prod.snd = q := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun x : (Fin n → Bool) × Fin n => x) = id from rfl, PMF.map_id]
  rw [hfst, hsnd, bind_map_prodMk_apply]

/-! ### Claim 3.4: Successful protocols reduce target entropy (`clm:entropy-low`) -/

/-- **Claim 3.4** (`clm:entropy-low`, `lb.tex:104-115`, augmented version): if a deterministic
protocol `π` for `aug-chain_{n,k}` has distributional error at most `1 / 3` under
`augChainHardDist`, then `H(Z | Γ) ≤ 24 / 25`. -/
theorem augChainHardDist_entropy_low {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n))
    (herr : (blackboardRandomizedCost k (fun _ => Fin n → Bool)
        (fun _ => AugRev n)).distributionalError π
        ((augChainHardDist n k hn heven).map Prod.snd) (AugChainRel n k) ≤ 1 / 3) :
    conditionalEntropy ((augChainHardDist n k hn heven).map
      fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) ≤ 24 / 25 := by
  let D := augChainHardDist n k hn heven
  have hsucc : 1 - (1 / 3 : ℝ) ≤
      (D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }).toReal := by
    have hcomp := toOuterMeasure_toReal_add_compl D
      { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }
    have hsub :
        (D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ).toReal ≤
          1 / 3 := by
      refine le_trans ?_ herr
      simp only [RandomizedCost.distributionalError, Cslib.Probability.PMF.errorProb,
        blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
      apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      have hinc : { t : Bool × AugChainInput n k |
            π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ ∩ D.support ⊆
          Prod.snd ⁻¹' { p | ¬AugChainRel n k p (π.eval p.1 p.2) } := by
        intro t ⟨htc, hts⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, augChainRel_iff]
        intro hrel
        apply htc
        simp only [Set.mem_ofPred_eq, BlackboardProtocol.decodeOut_boundedTranscript]
        have hall := (mem_support_augChainHardDistBiased hts).2
        have hi0 : Fin k := ⟨0, hk⟩
        exact (hrel hi0).symm.trans (hall hi0)
      calc
        D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ
          = D.toOuterMeasure ({ t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ ∩
              D.support) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun t => ?_
            by_cases hs : t ∈ D.support
            · simp [Set.indicator, hs]
            · simp [Set.indicator, (PMF.apply_eq_zero_iff D t).mpr hs]
        _ ≤ D.toOuterMeasure (Prod.snd ⁻¹' { p | ¬AugChainRel n k p (π.eval p.1 p.2) }) :=
            D.toOuterMeasure.mono hinc
    linarith
  exact (fano_binary D Prod.fst (fun t => π.boundedTranscript t.2.1 t.2.2) π.decodeOut
    (by norm_num) (by norm_num) hsucc).trans binEntropyBits_one_third_le

/-- **Claim 3.4** (`clm:entropy-low`, `lb.tex:104-115`): if a deterministic protocol `π` for
`chain_{n,k}` has distributional error at most `1 / 3` under `chainHardDist`, then
`H(Z | Γ) ≤ 24 / 25`. -/
theorem chainHardDist_entropy_low {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n))
    (herr : (blackboardRandomizedCost k (fun _ => Fin n → Bool)
        (fun _ => Fin n)).distributionalError π
        ((chainHardDist n k hn heven).map Prod.snd) (ChainRel n k) ≤ 1 / 3) :
    conditionalEntropy ((chainHardDist n k hn heven).map
      fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) ≤ 24 / 25 := by
  let D := chainHardDist n k hn heven
  have hsucc : 1 - (1 / 3 : ℝ) ≤
      (D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }).toReal := by
    have hcomp := toOuterMeasure_toReal_add_compl D
      { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }
    have hsub :
        (D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ).toReal ≤
          1 / 3 := by
      refine le_trans ?_ herr
      simp only [RandomizedCost.distributionalError, Cslib.Probability.PMF.errorProb,
        blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
      apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      have hinc : { t : Bool × ChainInput n k |
            π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ ∩ D.support ⊆
          Prod.snd ⁻¹' { p | ¬ChainRel n k p (π.eval p.1 p.2) } := by
        intro t ⟨htc, hts⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, chainRel_iff]
        intro hrel
        apply htc
        simp only [Set.mem_ofPred_eq, BlackboardProtocol.decodeOut_boundedTranscript]
        have hall := (mem_support_chainHardDist hts).2
        have hi0 : Fin k := ⟨0, hk⟩
        exact (hrel hi0).symm.trans (hall hi0)
      calc
        D.toOuterMeasure { t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ
          = D.toOuterMeasure ({ t | π.decodeOut (π.boundedTranscript t.2.1 t.2.2) = t.1 }ᶜ ∩
              D.support) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun t => ?_
            by_cases hs : t ∈ D.support
            · simp [Set.indicator, hs]
            · simp [Set.indicator, (PMF.apply_eq_zero_iff D t).mpr hs]
        _ ≤ D.toOuterMeasure (Prod.snd ⁻¹' { p | ¬ChainRel n k p (π.eval p.1 p.2) }) :=
            D.toOuterMeasure.mono hinc
    linarith
  exact (fano_binary D Prod.fst (fun t => π.boundedTranscript t.2.1 t.2.2) π.decodeOut
    (by norm_num) (by norm_num) hsucc).trans binEntropyBits_one_third_le

/-! ### Lemma 3.5 (`lem:dist-ub`): Structural induction peeling round 0 off `aug-chain` -/

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

private theorem pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

/-- Biased-prior structural induction for **Lemma 3.5** (`lem:dist-ub`) and **Theorem 3.12**
(`thm:aug-chain-lb`): for any even `n ≥ 2`, any `k`, any deterministic `aug-chain_{n,k}` protocol
`π` with `π.worstCaseCost ≤ bound`, and any prior `pZ : PMF Bool` on `Z`,
`H(Z) - (2 / n) * (∑ j, H(M_j | Γ_{< j}) + k log₂ n) ≤ H(Z | Γ)`. -/
theorem augChain_dist_entropy_lower_bound_biased :
    ∀ {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (bound : ℕ)
      (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n))
      (hbound : π.worstCaseCost ≤ bound) (pZ : PMF Bool),
      let D := augChainHardDistBiased n k hn heven pZ
      entropy pZ - (2 / (n : ℝ)) *
          (∑ i : Fin k, conditionalEntropy (D.map fun t =>
              (tuplePrefix (π.boundedTranscriptWith bound hbound t.2.1 t.2.2) i,
                π.boundedMessagesWith bound hbound t.2.1 t.2.2 i)) +
            (k : ℝ) * Real.logb 2 n) ≤
        conditionalEntropy (D.map fun t => (π.boundedTranscriptWith bound hbound t.2.1 t.2.2, t.1))
  | n, 0, hn, heven, bound, b, hbound, pZ => by
    intro D
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero, mul_zero,
      sub_zero]
    let emptyT : Fin 0 → BoundedBits bound × AugRev n := Fin.elim0
    have hconst : D.map (fun t =>
        (b.boundedTranscriptWith bound hbound t.2.1 t.2.2, t.1)) =
        (D.map Prod.fst).map (emptyT, ·) := by
      rw [PMF.map_comp]
      congr 1; funext t
      exact Prod.ext (funext fun i => i.elim0) rfl
    have hZ : D.map Prod.fst = pZ := by
      simp only [D, augChainHardDistBiased, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hconstZ : ∀ z : Bool,
          (pi fun _ : Fin 0 => uniformOfFinset (balancedPairsWithBit n z)
            (balancedPairsWithBit_nonempty hn heven z)).map (fun _ => z) = PMF.pure z :=
        fun z => PMF.map_const _ z
      simp_rw [hconstZ, PMF.bind_pure]
    rw [hconst, conditionalEntropy_map_const, hZ]
  | n, k + 1, hn, heven, bound, t, hbound, pZ => by
    classical
    intro D
    let tr : MsgTree (Fin n → Bool)
        (AugRev n → BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)) := t
    have hbound' :
        (BlackboardProtocol.round (X := fun _ => Fin n → Bool) (Rev := fun _ => AugRev n)
          tr).worstCaseCost ≤ bound := hbound
    -- Step 1: Identify round-0 marginal `(Z, X_0, σ_0)` with `biasedIndexDist n θ`.
    set θ : ℝ := (pZ true).toReal - 1 / 2
    have hθ0 : -1 / 2 ≤ θ := by
      have : 0 ≤ (pZ true).toReal := ENNReal.toReal_nonneg
      dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 / 2 := by
      have : (pZ true).toReal ≤ 1 := by
        have h1 : pZ true ≤ 1 := PMF.coe_le_one pZ true
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
      dsimp only [θ]; linarith
    have hcoin_eq : coin (biasToUnitInterval θ hθ0 hθ1) = pZ := by
      ext b
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      have hsum : (pZ true).toReal + (pZ false).toReal = 1 := by
        simpa [Fintype.sum_bool] using sum_toReal pZ
      cases b <;> simp [coin_apply_toReal, biasToUnitInterval_coe, θ]
      linarith
    have hlen0 : ∀ X0 : Fin n → Bool, (tr.transcript X0).length ≤ bound := by
      intro X0
      let x : Fin (k + 1) → Fin n → Bool := Fin.cases X0 fun _ _ => false
      let r : Fin (k + 1) → AugRev n :=
        fun _ => ⟨⟨0, by omega⟩, fun j => absurd j.2 (Nat.not_lt_zero _)⟩
      have h1 := (BlackboardProtocol.round tr).messagesAt_length_le_commAt x r 0
      have h2 := (BlackboardProtocol.round tr).commAt_le_worstCaseCost x r
      rw [BlackboardProtocol.messagesAt_zero] at h1
      simp only [x, Fin.cases_zero] at h1
      exact (h1.trans h2).trans hbound'
    let msg0 (X0 : Fin n → Bool) : BoundedBits bound := tr.boundedTranscriptWith bound hlen0 X0
    let γ0 (x : Bool × AugChainInput n (k + 1)) : BoundedBits bound × AugRev n :=
      (msg0 (x.2.1 0), x.2.2 0)
    -- Step 2: Factor `D` via `pi_fin_succ` into `(z, (X_0, σ_0))` and independent tail `xs_tail`.
    let qPair (z : Bool) : PMF ((Fin n → Bool) × Fin n) :=
      uniformOfFinset (balancedPairsWithBit n z) (balancedPairsWithBit_nonempty hn heven z)
    let tailDist (z : Bool) : PMF (AugChainInput n k) :=
      (pi fun _ : Fin k => qPair z).map fun xs =>
        (fun j => (xs j).1, fun j => augReveal (xs j).1 (xs j).2)
    have hD_factor :
        D = (biasedIndexDist n hn heven θ hθ0 hθ1).bind fun head =>
          (tailDist head.1).map fun tail =>
            (head.1, (Fin.cons head.2.1 tail.1,
              Fin.cons (augReveal head.2.1 head.2.2) tail.2)) := by
      rw [biasedIndexDist_bind, hcoin_eq]
      simp only [D, augChainHardDistBiased, tailDist, qPair]
      congr 1; funext z
      rw [pi_fin_succ k (qPair z)]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext head0
      congr 1; funext tail0
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · cases i using Fin.cases <;> rfl
      · cases i using Fin.cases <;> rfl
    -- Step 3: Condition on round-0 transcript `γ0`.
    let joint0 : PMF ((BoundedBits bound × AugRev n) × (Bool × AugChainInput n (k + 1))) :=
      D.map fun x => (γ0 x, x)
    let p0 : PMF (BoundedBits bound × AugRev n) := joint0.map Prod.fst
    let headJoint : PMF ((BoundedBits bound × AugRev n) × Bool) :=
      (biasedIndexDist n hn heven θ hθ0 hθ1).map fun h => ((msg0 h.2.1, augReveal h.2.1 h.2.2), h.1)
    have hp0_eq : p0 = headJoint.map Prod.fst := by
      simp only [p0, joint0, headJoint, hD_factor, γ0, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Fin.cons_zero]
      have hconst0 : ∀ a : Bool × (Fin n → Bool) × Fin n,
          (tailDist a.1).map (fun _ => (msg0 a.2.1, augReveal a.2.1 a.2.2)) =
            PMF.pure (msg0 a.2.1, augReveal a.2.1 a.2.2) :=
        fun a => PMF.map_const _ _
      simp_rw [hconst0]
      rfl
    -- Conditioned on `γ0 = g`, the tail `(Z, tailIn)` is `augChainHardDistBiased` on `headJoint`.
    let tailIn (x : Bool × AugChainInput n (k + 1)) : Bool × AugChainInput n k :=
      (x.1, (fun j => x.2.1 j.succ, fun j => x.2.2 j.succ))
    have hcond_tail (g : BoundedBits bound × AugRev n) (hg : g ∈ p0.support) :
        (conditionalSnd joint0 g).map tailIn =
          augChainHardDistBiased n k hn heven (conditionalSnd headJoint g) := by
      have hg' : g ∈ (headJoint.map Prod.fst).support := hp0_eq ▸ hg
      ext ⟨z, tail⟩
      have hhead_pos : headJoint.map Prod.fst g ≠ 0 := (PMF.mem_support_iff _ _).mp hg'
      have hp0_pos : p0 g ≠ 0 := (PMF.mem_support_iff _ _).mp hg
      -- Compare `p0 g * LHS (z, tail)` and `p0 g * RHS (z, tail)`.
      have hmul_eq :
          p0 g * ((conditionalSnd joint0 g).map tailIn (z, tail)) =
          (headJoint.map Prod.fst g) *
            (augChainHardDistBiased n k hn heven (conditionalSnd headJoint g) (z, tail)) := by
        -- LHS: `joint0.map (fun pair => (pair.1, tailIn pair.2)) (g, (z, tail))`.
        have hlhs :
            p0 g * ((conditionalSnd joint0 g).map tailIn (z, tail)) =
            (joint0.map fun pair => (pair.1, tailIn pair.2)) (g, (z, tail)) := by
          have h1 := congrArg
            (fun ν : PMF ((BoundedBits bound × AugRev n) × (Bool × AugChainInput n (k + 1))) =>
              (ν.map fun pair => (pair.1, tailIn pair.2)) (g, (z, tail)))
            (bind_conditionalSnd joint0)
          rw [← h1, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single g]
          · congr 1
            simp only [PMF.map_comp, Function.comp_def, PMF.map_apply]
            rw [tsum_fintype, tsum_fintype]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : (z, tail) = tailIn x
            · simp [hx]
            · simp [hx]
          · intro g' _ hne
            refine mul_eq_zero_of_right _ ?_
            simp only [PMF.map_comp, Function.comp_def, PMF.map_apply]
            rw [tsum_fintype]
            exact Finset.sum_eq_zero fun x _ => by
              simp [show ¬((g, (z, tail)) = (g', tailIn x)) from fun h =>
                hne (Prod.mk.inj h).1.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        -- Compute `(joint0.map (pair ↦ (pair.1, tailIn pair.2))) (g, (z, tail))` from `hD_factor`.
        have hjoint_tail :
            joint0.map (fun pair => (pair.1, tailIn pair.2)) =
            headJoint.bind fun gz => (tailDist gz.2).map fun tl => (gz.1, (gz.2, tl)) := by
          simp only [joint0, headJoint, hD_factor, γ0, tailIn, PMF.map_bind, PMF.map_comp,
            PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
        rw [hlhs, hjoint_tail]
        have hrhs :
            (headJoint.bind fun gz => (tailDist gz.2).map fun tl => (gz.1, (gz.2, tl)))
              (g, (z, tail)) = headJoint (g, z) * tailDist z tail := by
          simp only [PMF.bind_apply, PMF.map_apply]
          rw [tsum_fintype, Finset.sum_eq_single (g, z)]
          · rw [tsum_fintype, Finset.sum_eq_single tail]
            · simp
            · intro tl _ htl
              simp [show ¬((g, (z, tail)) = (g, (z, tl))) from fun h =>
                htl (Prod.mk.inj (Prod.mk.inj h).2).2.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro gz _ hgz
            have h0 : ∑' tl,
                (if (g, (z, tail)) = (gz.1, (gz.2, tl)) then tailDist gz.2 tl else 0) = 0 := by
              rw [tsum_fintype]
              exact Finset.sum_eq_zero fun tl _ => by
                simp [show ¬((g, (z, tail)) = (gz.1, (gz.2, tl))) from fun h =>
                  hgz (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).1.symm)]
            rw [h0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hrhs]
        -- Now compute RHS: `headJoint.map Prod.fst g * augChainHardDistBiased ... (z, tail)`.
        have haug_app :
            augChainHardDistBiased n k hn heven (conditionalSnd headJoint g) (z, tail) =
            conditionalSnd headJoint g z * tailDist z tail := by
          simp only [augChainHardDistBiased, tailDist, PMF.bind_apply, PMF.map_apply]
          rw [tsum_fintype, Finset.sum_eq_single z]
          · congr 1
            rw [tsum_fintype, tsum_fintype]
            refine Finset.sum_congr rfl fun xs _ => ?_
            by_cases hx : tail = (fun i => (xs i).1, fun i => augReveal (xs i).1 (xs i).2)
            · simp [hx, qPair]
            · simp [hx]
          · intro z' _ hz'
            refine mul_eq_zero_of_right _ ?_
            rw [tsum_fintype]
            exact Finset.sum_eq_zero fun xs _ => by
              split_ifs with h
              · exact absurd (Prod.mk.inj h).1 hz'.symm
              · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [haug_app, ← mul_assoc, marginal_mul_conditionalSnd]
      rw [hp0_eq] at hmul_eq
      exact (ENNReal.mul_right_inj hhead_pos (PMF.apply_ne_top _ _)).mp hmul_eq
    -- Step 4: Define continuation protocol `nextOf g` for each `g : BoundedBits bound × AugRev n`.
    let nextOf (g : BoundedBits bound × AugRev n) :
        BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n) :=
      if h : ∃ X0 : Fin n → Bool, msg0 X0 = g.1 then (tr.run h.choose) g.2
      else BlackboardProtocol.const false
    have hnextOf_bound (g : BoundedBits bound × AugRev n) : (nextOf g).worstCaseCost ≤ bound := by
      dsimp only [nextOf]
      split_ifs with h
      · rw [BlackboardProtocol.worstCaseCost_le_iff]
        intro xTail rTail
        let x : Fin (k + 1) → Fin n → Bool := Fin.cases h.choose xTail
        let r : Fin (k + 1) → AugRev n := Fin.cases g.2 rTail
        have hc := (BlackboardProtocol.round tr).commAt_le_worstCaseCost x r
        have hstep : ((tr.run h.choose) g.2).commAt xTail rTail ≤
            (BlackboardProtocol.round tr).commAt x r := by
          rw [BlackboardProtocol.commAt_round]
          simp only [x, r, Fin.cases_zero, Fin.cases_succ]
          exact Nat.le_add_left _ _
        exact (hstep.trans hc).trans hbound'
      · rw [BlackboardProtocol.worstCaseCost_const]; exact Nat.zero_le _
    have hnextOf_eq (x : Bool × AugChainInput n (k + 1)) :
        nextOf (γ0 x) = (tr.run (x.2.1 0)) (x.2.2 0) := by
      have hex : ∃ X0 : Fin n → Bool, msg0 X0 = (γ0 x).1 := ⟨x.2.1 0, rfl⟩
      simp only [nextOf, hex, ↓reduceDIte]
      have htr : tr.transcript hex.choose = tr.transcript (x.2.1 0) :=
        tr.boundedTranscriptWith_injective bound hlen0 hex.choose_spec
      rw [tr.run_eq_of_transcript_eq htr]
    have hreplay : D = p0.bind (conditionalSnd joint0) := by
      have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint0)
      have h1 : joint0.map Prod.snd = D := by
        simp only [joint0, PMF.map_comp, Function.comp_def,
          show (fun x : Bool × AugChainInput n (k + 1) => x) = id from rfl, PMF.map_id]
      have h2 : ((joint0.map Prod.fst).bind fun a => (conditionalSnd joint0 a).map (a, ·)).map
          Prod.snd = p0.bind (conditionalSnd joint0) := by
        simp only [p0, PMF.map_bind, PMF.map_comp, Function.comp_def,
          show (fun x : Bool × AugChainInput n (k + 1) => x) = id from rfl, PMF.map_id]
      exact h1.symm.trans (h.symm.trans h2)
    -- Step 5: Expand `H(Z | Γ)` and `∑_{j ≥ 1} H(M_j | Γ_{< j})` over `g ~ p0`.
    have hZ_expand :
        conditionalEntropy (D.map fun x =>
          ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound' x.2.1 x.2.2, x.1)) =
        ∑ g : BoundedBits bound × AugRev n, (p0 g).toReal *
          conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
            ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.2.1 q.2.2, q.1)) := by
      let combine (pair : (BoundedBits bound × AugRev n) × (Fin k → BoundedBits bound × AugRev n)) :
          Fin (k + 1) → BoundedBits bound × AugRev n :=
        Fin.cons pair.1 pair.2
      have hcomb_inj : Function.Injective combine := by
        rintro ⟨g₁, tl₁⟩ ⟨g₂, tl₂⟩ h
        refine Prod.ext ?_ (funext fun j => ?_)
        · simpa [combine] using congrFun h 0
        · simpa [combine] using congrFun h j.succ
      let ker (g : BoundedBits bound × AugRev n) :
          PMF ((Fin k → BoundedBits bound × AugRev n) × Bool) :=
        ((conditionalSnd joint0 g).map tailIn).map fun q =>
          ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.2.1 q.2.2, q.1)
      let bigDist := p0.bind fun g => (ker g).map fun pair => ((g, pair.1), pair.2)
      have hbig_eq :
          bigDist.map (fun pair => (combine pair.1, pair.2)) =
          D.map fun x =>
            ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound' x.2.1 x.2.2,
              x.1) := by
        conv_rhs => rw [hreplay, PMF.map_bind]
        simp only [bigDist, ker, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine pmf_bind_congr_support p0 _ _ fun g hg => ?_
        refine pmf_map_congr_support (conditionalSnd joint0 g) _ _ fun x hx => ?_
        have hxg := (mem_support_conditionalSnd_iff joint0 g hg x).mp hx
        obtain ⟨x', _, hgx⟩ := (PMF.mem_support_map_iff _ _ _).mp hxg
        have hg_eq : γ0 x = g := (Prod.mk.inj hgx).2 ▸ (Prod.mk.inj hgx).1
        refine Prod.ext (funext fun i => ?_) rfl
        cases i using Fin.cases with
        | zero =>
          simp only [combine, Fin.cons_zero, ← hg_eq, γ0, msg0,
            BlackboardProtocol.boundedTranscriptWith_apply]
          rw [BlackboardProtocol.boundedMessagesWith_round_zero
            (X := fun _ => Fin n → Bool) (Rev := fun _ => AugRev n) tr bound hbound' hlen0]
        | succ j =>
          have hnext_b : ((tr.run (x.2.1 0)) (x.2.2 0)).worstCaseCost ≤ bound := by
            rw [← hnextOf_eq x]; exact hnextOf_bound (γ0 x)
          have hnxt := hnextOf_eq x
          simp only [combine, Fin.cons_succ, ← hg_eq, tailIn,
            BlackboardProtocol.boundedTranscriptWith_apply]
          rw [BlackboardProtocol.boundedMessagesWith_round_succ tr bound hbound'
            x.2.1 x.2.2 hnext_b]
          congr 1
          generalize_proofs hp1
          revert hp1
          rw [hnxt]
          intro _; rfl
      rw [← hbig_eq, condEntropy_map_fst_of_injective _ hcomb_inj]
      let toSig : (BoundedBits bound × AugRev n) × (Fin k → BoundedBits bound × AugRev n) →
          Σ _ : BoundedBits bound × AugRev n, Fin k → BoundedBits bound × AugRev n :=
        fun u => ⟨u.1, u.2⟩
      have htoSig_inj : Function.Injective toSig := fun a b h => by
        cases a; cases b
        simp only [toSig, Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      rw [← condEntropy_map_fst_of_injective bigDist htoSig_inj]
      have hsig : bigDist.map (fun x => (toSig x.1, x.2)) =
          p0.bind fun g => (ker g).map fun pair => (⟨g, pair.1⟩, pair.2) := by
        simp only [bigDist, PMF.map_bind, PMF.map_comp, Function.comp_def, toSig]
      rw [hsig, conditionalEntropy_bind_sigma p0 ker]
    have hM_succ_expand (j : Fin k) :
        conditionalEntropy (D.map fun x =>
          (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
              x.2.1 x.2.2) j.succ,
            (BlackboardProtocol.round tr).boundedMessagesWith bound hbound' x.2.1 x.2.2 j.succ)) =
        ∑ g : BoundedBits bound × AugRev n, (p0 g).toReal *
          conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
            (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.2.1 q.2.2) j,
              (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.2.1 q.2.2 j)) := by
      let PreJ := Fin j.1 → BoundedBits bound × AugRev n
      let PreJSucc := Fin j.succ.1 → BoundedBits bound × AugRev n
      let combine (pair : (BoundedBits bound × AugRev n) × PreJ) : PreJSucc :=
        fun u =>
          if h0u : u.1 = 0 then pair.1
          else pair.2 ⟨u.1 - 1, by have := u.2; simp only [Fin.val_succ] at this; omega⟩
      have hcomb_inj : Function.Injective combine := by
        rintro ⟨g₁, pre₁⟩ ⟨g₂, pre₂⟩ heq
        have h0' := congrFun heq ⟨0, Nat.zero_lt_succ j.1⟩
        simp only [combine, ↓reduceDIte] at h0'
        refine Prod.ext h0' (funext fun v => ?_)
        have hv := congrFun heq ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩
        simp only [combine, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hv
        exact hv
      let ker (g : BoundedBits bound × AugRev n) : PMF (PreJ × BoundedBits bound) :=
        ((conditionalSnd joint0 g).map tailIn).map fun q =>
          (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.2.1 q.2.2) j,
            (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.2.1 q.2.2 j)
      let bigDist := p0.bind fun g => (ker g).map fun pair => ((g, pair.1), pair.2)
      have hbig_eq :
          bigDist.map (fun pair => (combine pair.1, pair.2)) =
          D.map fun x =>
            (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
                x.2.1 x.2.2) j.succ,
              (BlackboardProtocol.round tr).boundedMessagesWith bound hbound'
                x.2.1 x.2.2 j.succ) := by
        conv_rhs => rw [hreplay, PMF.map_bind]
        simp only [bigDist, ker, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine pmf_bind_congr_support p0 _ _ fun g hg => ?_
        refine pmf_map_congr_support (conditionalSnd joint0 g) _ _ fun x hx => ?_
        have hxg := (mem_support_conditionalSnd_iff joint0 g hg x).mp hx
        obtain ⟨x', _, hgx⟩ := (PMF.mem_support_map_iff _ _ _).mp hxg
        have hg_eq : γ0 x = g := (Prod.mk.inj hgx).2 ▸ (Prod.mk.inj hgx).1
        have hnext_b : ((tr.run (x.2.1 0)) (x.2.2 0)).worstCaseCost ≤ bound := by
          rw [← hnextOf_eq x]; exact hnextOf_bound (γ0 x)
        have hnxt := hnextOf_eq x
        refine Prod.ext (funext fun u => ?_) ?_
        · dsimp only [combine]
          split_ifs with h0u
          · have hu0 : (⟨u.1, u.2.trans j.succ.2⟩ : Fin (k + 1)) = 0 := by ext; exact h0u
            simp only [tuplePrefix_apply, hu0, ← hg_eq, γ0, msg0,
              BlackboardProtocol.boundedTranscriptWith_apply]
            rw [BlackboardProtocol.boundedMessagesWith_round_zero
              (X := fun _ => Fin n → Bool) (Rev := fun _ => AugRev n) tr bound hbound' hlen0]
          · have hsu : (⟨u.1, u.2.trans j.succ.2⟩ : Fin (k + 1)) =
                (⟨u.1 - 1, by
                  have := u.2; simp only [Fin.val_succ] at this; omega⟩ : Fin k).succ := by
              ext; simp only [Fin.val_succ]; omega
            simp only [tuplePrefix_apply, hsu, ← hg_eq, tailIn,
              BlackboardProtocol.boundedTranscriptWith_apply]
            rw [BlackboardProtocol.boundedMessagesWith_round_succ tr bound hbound'
              x.2.1 x.2.2 hnext_b]
            congr 1
            generalize_proofs hp1
            revert hp1
            rw [hnxt]
            intro _; rfl
        · simp only [← hg_eq, tailIn]
          rw [BlackboardProtocol.boundedMessagesWith_round_succ tr bound hbound'
            x.2.1 x.2.2 hnext_b]
          generalize_proofs hp1
          revert hp1
          rw [hnxt]
          intro _; rfl
      rw [← hbig_eq, condEntropy_map_fst_of_injective _ hcomb_inj]
      let toSig : (BoundedBits bound × AugRev n) × PreJ →
          Σ _ : BoundedBits bound × AugRev n, PreJ := fun u => ⟨u.1, u.2⟩
      have htoSig_inj : Function.Injective toSig := fun a b h => by
        cases a; cases b
        simp only [toSig, Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      rw [← condEntropy_map_fst_of_injective bigDist htoSig_inj]
      have hsig : bigDist.map (fun x => (toSig x.1, x.2)) =
          p0.bind fun g => (ker g).map fun pair => (⟨g, pair.1⟩, pair.2) := by
        simp only [bigDist, PMF.map_bind, PMF.map_comp, Function.comp_def, toSig]
      rw [hsig, conditionalEntropy_bind_sigma p0 ker]
    -- Step 6: Apply induction hypothesis on each `g ∈ p0.support` and average over `g ~ p0`.
    have hIH_avg :
        conditionalEntropy headJoint -
          (2 / (n : ℝ)) *
            (∑ j : Fin k, conditionalEntropy (D.map fun x =>
                (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
                    x.2.1 x.2.2) j.succ,
                  (BlackboardProtocol.round tr).boundedMessagesWith bound hbound'
                    x.2.1 x.2.2 j.succ)) +
              (k : ℝ) * Real.logb 2 n) ≤
        conditionalEntropy (D.map fun x =>
          ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound' x.2.1 x.2.2,
            x.1)) := by
      rw [hZ_expand]
      have hsum_succ :
          ∑ j : Fin k, conditionalEntropy (D.map fun x =>
              (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
                  x.2.1 x.2.2) j.succ,
                (BlackboardProtocol.round tr).boundedMessagesWith bound hbound'
                  x.2.1 x.2.2 j.succ)) =
          ∑ g : BoundedBits bound × AugRev n, (p0 g).toReal *
            ∑ j : Fin k, conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
              (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.2.1 q.2.2) j,
                (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.2.1 q.2.2 j)) := by
        simp_rw [hM_succ_expand]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      have hHhead : conditionalEntropy headJoint =
          ∑ g : BoundedBits bound × AugRev n, (p0 g).toReal *
            entropy (conditionalSnd headJoint g) := by
        rw [conditionalEntropy_eq_sum, hp0_eq]
      rw [hHhead, hsum_succ]
      have hconst_sum :
          (k : ℝ) * Real.logb 2 n =
          ∑ g : BoundedBits bound × AugRev n, (p0 g).toReal * ((k : ℝ) * Real.logb 2 n) := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]
      rw [hconst_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : g ∈ p0.support
      · have hih := augChain_dist_entropy_lower_bound_biased hn heven bound (nextOf g)
          (hnextOf_bound g) (conditionalSnd headJoint g)
        dsimp only at hih
        rw [← hcond_tail g hg] at hih
        have hmul := mul_le_mul_of_nonneg_left hih (ENNReal.toReal_nonneg (a := p0 g))
        linarith
      · have h0 : (p0 g).toReal = 0 := by simp [(PMF.apply_eq_zero_iff p0 g).mpr hg]
        simp [h0]
    -- Step 7: Apply `biasedAugIndex_entropy_lower_bound` (`clm:bias-aug-ind`) to round 0.
    have hround0 := biasedAugIndex_entropy_lower_bound hn heven hθ0 hθ1 msg0
    dsimp only at hround0
    have hH_pZ : binEntropyBits (1 / 2 + θ) = entropy pZ := by
      rw [entropy_bool_eq_binEntropyBits]
      congr 1; dsimp only [θ]; ring
    have hM0_eq :
        entropy ((biasedIndexDist n hn heven θ hθ0 hθ1).map fun x => msg0 x.2.1) =
        conditionalEntropy (D.map fun x =>
          (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
              x.2.1 x.2.2) 0,
            (BlackboardProtocol.round tr).boundedMessagesWith bound hbound' x.2.1 x.2.2 0)) := by
      let emptyPre : ∀ j : Fin ((0 : Fin (k + 1)).1),
          BoundedBits bound × AugRev n := fun j => absurd j.2 (Nat.not_lt_zero _)
      have htriv :
          (D.map fun x =>
            (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
                x.2.1 x.2.2) 0,
              (BlackboardProtocol.round tr).boundedMessagesWith bound hbound' x.2.1 x.2.2 0)) =
          ((biasedIndexDist n hn heven θ hθ0 hθ1).map fun x => msg0 x.2.1).map (emptyPre, ·) := by
        simp only [hD_factor, PMF.map_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext head
        have hconst : (tailDist head.1).map (fun tail =>
            (tuplePrefix ((BlackboardProtocol.round (X := fun _ => Fin n → Bool)
                (Rev := fun _ => AugRev n) tr).boundedTranscriptWith bound hbound'
                (Fin.cons head.2.1 tail.1) (Fin.cons (augReveal head.2.1 head.2.2) tail.2)) 0,
              (BlackboardProtocol.round (X := fun _ => Fin n → Bool)
                (Rev := fun _ => AugRev n) tr).boundedMessagesWith bound hbound'
                (Fin.cons head.2.1 tail.1) (Fin.cons (augReveal head.2.1 head.2.2) tail.2) 0)) =
            PMF.pure (emptyPre, msg0 head.2.1) := by
          have hfn : ∀ tail : AugChainInput n k,
              (tuplePrefix ((BlackboardProtocol.round (X := fun _ => Fin n → Bool)
                  (Rev := fun _ => AugRev n) tr).boundedTranscriptWith bound hbound'
                  (Fin.cons head.2.1 tail.1) (Fin.cons (augReveal head.2.1 head.2.2) tail.2)) 0,
                (BlackboardProtocol.round (X := fun _ => Fin n → Bool)
                  (Rev := fun _ => AugRev n) tr).boundedMessagesWith bound hbound'
                  (Fin.cons head.2.1 tail.1) (Fin.cons (augReveal head.2.1 head.2.2) tail.2) 0) =
              (emptyPre, msg0 head.2.1) := fun tail => by
            refine Prod.ext (funext fun j => absurd j.2 (Nat.not_lt_zero _)) ?_
            exact BlackboardProtocol.boundedMessagesWith_round_zero
              (X := fun _ => Fin n → Bool) (Rev := fun _ => AugRev n) tr bound hbound' hlen0 _ _
          rw [funext hfn]
          exact PMF.map_const (tailDist head.1) (emptyPre, msg0 head.2.1)
        exact hconst
      rw [htriv, conditionalEntropy_map_const]
    rw [hH_pZ, hM0_eq] at hround0
    change entropy pZ - (2 / (n : ℝ)) *
        (∑ i : Fin (k + 1), conditionalEntropy (D.map fun x =>
            (tuplePrefix ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound'
                x.2.1 x.2.2) i,
              (BlackboardProtocol.round tr).boundedMessagesWith bound hbound' x.2.1 x.2.2 i)) +
          ((k + 1 : ℕ) : ℝ) * Real.logb 2 n) ≤
      conditionalEntropy (D.map fun x =>
        ((BlackboardProtocol.round tr).boundedTranscriptWith bound hbound' x.2.1 x.2.2, x.1))
    rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Lemma 3.5** (`lem:dist-ub`, sharp `aug-chain` version): for any even `n ≥ 2` and any
deterministic protocol `π` for `aug-chain_{n,k}`,
`1 - (2 / n) * (∑ j, H(M_j | Γ_{< j}) + k log₂ n) ≤ H(Z | Γ)` and
`1 - (2 / n) * (H(M) + k log₂ n) ≤ H(Z | Γ)`. -/
theorem augChain_dist_entropy_lower_bound {n k : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)) :
    let D := augChainHardDist n k hn heven
    1 - (2 / (n : ℝ)) *
        (∑ i : Fin k, conditionalEntropy (D.map fun t =>
            (tuplePrefix (π.boundedTranscript t.2.1 t.2.2) i,
              π.boundedMessages t.2.1 t.2.2 i)) +
          (k : ℝ) * Real.logb 2 n) ≤
      conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) ∧
    1 - (2 / (n : ℝ)) *
        (entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) + (k : ℝ) * Real.logb 2 n) ≤
      conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) := by
  intro D
  have h1 := augChain_dist_entropy_lower_bound_biased hn heven π.worstCaseCost π le_rfl
    (uniformOfFintype Bool)
  have hunif : entropy (uniformOfFintype Bool) = 1 := by
    rw [entropy_bool_eq_binEntropyBits]
    have : (uniformOfFintype Bool true).toReal = 1 / 2 := by
      simp [uniformOfFintype_apply]
    rw [this, binEntropyBits_half]
  dsimp only at h1
  rw [hunif] at h1
  have hD : augChainHardDistBiased n k hn heven (uniformOfFintype Bool) = D := rfl
  rw [hD] at h1
  simp only [← BlackboardProtocol.boundedTranscript_eq,
    ← BlackboardProtocol.boundedMessages_eq] at h1
  refine ⟨h1, ?_⟩
  have hsum_le := π.sum_condEntropy_msg_le_entropy_messages (D.map Prod.snd)
  have hmap_sum :
      ∑ i : Fin k, conditionalEntropy ((D.map Prod.snd).map fun p =>
          (tuplePrefix (π.boundedTranscript p.1 p.2) i, π.boundedMessages p.1 p.2 i)) =
      ∑ i : Fin k, conditionalEntropy (D.map fun t =>
          (tuplePrefix (π.boundedTranscript t.2.1 t.2.2) i, π.boundedMessages t.2.1 t.2.2 i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.map_comp]; rfl
  have hmap_M : (D.map Prod.snd).map (fun p => π.boundedMessages p.1 p.2) =
      D.map fun t => π.boundedMessages t.2.1 t.2.2 := by
    rw [PMF.map_comp]; rfl
  rw [hmap_sum, hmap_M] at hsum_le
  have h2n_nonneg : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  nlinarith

/-- **Lemma 3.5** (`lem:dist-ub`, `lb.tex:119-123`, `chain_{n,k}` version): for any even `n ≥ 2`
and any deterministic protocol `π` for `chain_{n,k}`, BOTH the sharp `2 / n` bound and the literal
`12 / n` bound of `lb.tex:121` hold:
`1 - (12 / n) * (H(M) + k log₂ n) ≤ 1 - (2 / n) * (H(M) + k log₂ n) ≤ H(Z | Γ)`. -/
theorem chain_dist_entropy_lower_bound {n k : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)) :
    let D := chainHardDist n k hn heven
    1 - (2 / (n : ℝ)) *
        (entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) + (k : ℝ) * Real.logb 2 n) ≤
      conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) ∧
    1 - (12 / (n : ℝ)) *
        (entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) + (k : ℝ) * Real.logb 2 n) ≤
      conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) := by
  intro D
  let π' : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n) :=
    π.comap (fun _ x => x) (fun _ r => r.1)
  have hcost_le : π'.worstCaseCost ≤ π.worstCaseCost := by
    rw [BlackboardProtocol.worstCaseCost_le_iff]
    intro x r
    rw [BlackboardProtocol.commAt_comap]
    exact π.commAt_le_worstCaseCost x (fun i => (r i).1)
  have hcost_ge : π.worstCaseCost ≤ π'.worstCaseCost := by
    rw [BlackboardProtocol.worstCaseCost_le_iff]
    intro x σ
    let r : Fin k → AugRev n := fun i => augReveal (x i) (σ i)
    have hc := π'.commAt_le_worstCaseCost x r
    rw [BlackboardProtocol.commAt_comap] at hc
    simpa only [r, augReveal_fst] using hc
  have hcost_eq : π'.worstCaseCost = π.worstCaseCost := le_antisymm hcost_le hcost_ge
  have hmsg_comap : ∀ (x : Fin k → Fin n → Bool) (r : Fin k → AugRev n) (i : Fin k),
      π'.messagesAt x r i = π.messagesAt x (fun j => (r j).1) i :=
    fun x r i => BlackboardProtocol.messagesAt_comap (fun _ y => y) (fun _ rev => rev.1) π x r i
  have haug := (augChain_dist_entropy_lower_bound hn heven π').2
  -- Compare `H(M)` (identical!) and `H(Z | Γ_aug) ≤ H(Z | Γ_chain)`.
  have hcast_list : ∀ {d₁ d₂ : ℕ} (hc : d₁ = d₂) (l₁ l₂ : List Bool)
      (h₁ : l₁.length ≤ d₁) (h₂ : l₂.length ≤ d₂), l₁ = l₂ →
      hc ▸ listToBoundedBits l₁ h₁ = listToBoundedBits l₂ h₂ := by
    rintro d₁ _ rfl l₁ _ h₁ h₂ rfl; rfl
  have hHM_eq :
      entropy ((augChainHardDist n k hn heven).map fun t => π'.boundedMessages t.2.1 t.2.2) =
      entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) := by
    let castM : (Fin k → BoundedBits π'.worstCaseCost) → (Fin k → BoundedBits π.worstCaseCost) :=
      fun f i => hcost_eq ▸ f i
    have hinj : Function.Injective castM := by
      intro f g h
      funext i
      have hi := congrFun h i
      dsimp only [castM] at hi
      generalize hq : π'.worstCaseCost = c₁ at hcost_eq f g hi
      generalize hr : π.worstCaseCost = c₂ at hcost_eq hi
      subst hcost_eq
      exact hi
    rw [← entropy_map_of_injective _ hinj]
    congr 1
    simp only [D, chainHardDist, PMF.map_comp, Function.comp_def]
    congr 1; funext t; funext i
    dsimp only [castM]
    simp only [BlackboardProtocol.boundedMessages_eq, BlackboardProtocol.boundedMessagesWith_apply]
    exact hcast_list hcost_eq _ _ _ _ (hmsg_comap t.2.1 t.2.2 i)
  have hHZ_le :
      conditionalEntropy ((augChainHardDist n k hn heven).map
        fun t => (π'.boundedTranscript t.2.1 t.2.2, t.1)) ≤
      conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) := by
    let dropPref : (Fin k → BoundedBits π'.worstCaseCost × AugRev n) →
        (Fin k → BoundedBits π.worstCaseCost × Fin n) :=
      fun γ i => (hcost_eq ▸ (γ i).1, (γ i).2.1)
    have h := conditionalEntropy_map_fst_ge
      ((augChainHardDist n k hn heven).map fun t => (π'.boundedTranscript t.2.1 t.2.2, t.1))
      dropPref
    refine h.trans_eq ?_
    congr 1
    simp only [D, chainHardDist, PMF.map_comp, Function.comp_def]
    congr 1; funext t
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only [dropPref]
    simp only [BlackboardProtocol.boundedTranscript_eq,
      BlackboardProtocol.boundedTranscriptWith_apply, BlackboardProtocol.boundedMessagesWith_apply]
    exact Prod.ext (hcast_list hcost_eq _ _ _ _ (hmsg_comap t.2.1 t.2.2 i)) rfl
  have h2 :
      1 - (2 / (n : ℝ)) *
          (entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) + (k : ℝ) * Real.logb 2 n) ≤
        conditionalEntropy (D.map fun t => (π.boundedTranscript t.2.1 t.2.2, t.1)) := by
    rw [hHM_eq] at haug
    exact haug.trans hHZ_le
  refine ⟨h2, ?_⟩
  have hnonneg :
      0 ≤ entropy (D.map fun t => π.boundedMessages t.2.1 t.2.2) + (k : ℝ) * Real.logb 2 n :=
    add_nonneg (entropy_nonneg _)
      (mul_nonneg (Nat.cast_nonneg k)
        (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))))
  have hle : 2 / (n : ℝ) ≤ 12 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  nlinarith

/-! ### Theorems 3.12 (`thm:aug-chain-lb`) and 1.3 (`thm:main`): Optimal lower bounds -/

/-- Any protocol with `worstCaseCost = 0` produces the same output on all inputs with identical
revelations. -/
private theorem eval_const_of_worstCaseCost_eq_zero :
    ∀ {k : ℕ} {X : Fin k → Type*} {Rev : Fin k → Type*}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
      (π : BlackboardProtocol k X Rev),
      π.worstCaseCost = 0 →
      ∀ (x₁ x₂ : ∀ i, X i) (r : ∀ i, Rev i), π.eval x₁ r = π.eval x₂ r
  | 0, _, _, _, _, b, _, x₁, x₂, r => by
    change (BlackboardProtocol.finish b.down).eval x₁ r =
      (BlackboardProtocol.finish b.down).eval x₂ r
    simp only [BlackboardProtocol.eval_finish]
  | _ + 1, _, _, _, _, t, h0, x₁, x₂, r => by
    let tr : MsgTree _ _ := t
    have h0' : (BlackboardProtocol.round tr).worstCaseCost = 0 := h0
    have htr₁ : tr.transcript (x₁ 0) = [] := by
      have hc := (BlackboardProtocol.round tr).commAt_le_worstCaseCost x₁ r
      rw [h0', BlackboardProtocol.commAt_round] at hc
      exact List.eq_nil_of_length_eq_zero (by omega)
    have htr₂ : tr.transcript (x₂ 0) = [] := by
      have hc := (BlackboardProtocol.round tr).commAt_le_worstCaseCost x₂ r
      rw [h0', BlackboardProtocol.commAt_round] at hc
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hrun : tr.run (x₁ 0) = tr.run (x₂ 0) := tr.run_eq_of_transcript_eq (htr₁.trans htr₂.symm)
    change (BlackboardProtocol.round tr).eval x₁ r = (BlackboardProtocol.round tr).eval x₂ r
    simp only [BlackboardProtocol.eval_round, hrun]
    refine eval_const_of_worstCaseCost_eq_zero ((tr.run (x₂ 0)) (r 0)) ?_ _ _ _
    have hle : ((tr.run (x₂ 0)) (r 0)).worstCaseCost ≤ 0 := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro xT rT
      have hc := (BlackboardProtocol.round tr).commAt_le_worstCaseCost
        (Fin.cases (x₂ 0) xT) (Fin.cases (r 0) rT)
      rw [h0', BlackboardProtocol.commAt_round] at hc
      simp only [Fin.cases_zero, Fin.cases_succ] at hc
      exact (Nat.le_add_left _ _).trans hc
    omega

/-- Every randomized protocol solving `aug-chain_{n,k}` with error `≤ 1 / 3` (`n, k ≥ 1`) must
communicate at least `1` bit. -/
theorem augChain_comm_ge_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)))
    (hsol : (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).Solves
      μ (1 / 3) (AugChainRel n k) (AugChainPromise n k))
    {s : ℕ} (hcost : maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
      (fun _ => AugRev n)).cost μ ≤ s) :
    1 ≤ s := by
  by_contra hs
  have hs0 : s = 0 := by omega
  subst hs0
  -- Two valid `aug-chain` inputs with empty revelation `σ_i = 0`, `X_i ≡ false` vs `true`.
  let r0 : Fin k → AugRev n := fun _ => ⟨⟨0, hn⟩, fun j => absurd j.2 (Nat.not_lt_zero _)⟩
  let p0 : AugChainInput n k := (fun _ _ => false, r0)
  let p1 : AugChainInput n k := (fun _ _ => true, r0)
  have hp0 : p0 ∈ AugChainPromise n k := by
    refine mem_augChainPromise_iff.mpr ⟨fun i => ?_, false, fun _ => rfl⟩
    rw [augReveal_eq]
    refine Sigma.ext rfl (heq_of_eq (funext fun j => absurd j.2 (Nat.not_lt_zero _)))
  have hp1 : p1 ∈ AugChainPromise n k := by
    refine mem_augChainPromise_iff.mpr ⟨fun i => ?_, true, fun _ => rfl⟩
    rw [augReveal_eq]
    refine Sigma.ext rfl (heq_of_eq (funext fun j => absurd j.2 (Nat.not_lt_zero _)))
  -- Every `π ∈ μ.support` has `worstCaseCost = 0`, hence `π.eval p0.1 r0 = π.eval p1.1 r0`.
  have hsame : ∀ π ∈ μ.support, π.eval p0.1 r0 = π.eval p1.1 r0 := by
    intro π hπ
    have hle : (π.worstCaseCost : ℕ∞) ≤ 0 := by
      have h1 := maxCost_le_iff.mp hcost π hπ
      simpa [blackboardRandomizedCost_cost] using h1
    have h0 : π.worstCaseCost = 0 := Nat.le_zero.mp (Nat.cast_le.mp hle)
    exact eval_const_of_worstCaseCost_eq_zero π h0 p0.1 p1.1 r0
  -- On every `π ∈ μ.support`, `π` must err on at least one of `p0` or `p1`.
  have hcov : μ.support ⊆
      { π | ¬AugChainRel n k p0 (π.eval p0.1 p0.2) } ∪
      { π | ¬AugChainRel n k p1 (π.eval p1.1 p1.2) } := by
    intro π hπ
    by_cases hb : π.eval p0.1 r0 = false
    · right
      simp only [Set.mem_ofPred_eq, augChainRel_iff, p1]
      intro h
      have h0 := h ⟨0, hk⟩
      rw [← hsame π hπ, hb] at h0
      exact Bool.noConfusion h0
    · left
      simp only [Set.mem_ofPred_eq, augChainRel_iff, p0]
      intro h
      exact hb (h ⟨0, hk⟩).symm
  have hsum_ge : 1 ≤
      (μ.toOuterMeasure { π | ¬AugChainRel n k p0 (π.eval p0.1 p0.2) }).toReal +
      (μ.toOuterMeasure { π | ¬AugChainRel n k p1 (π.eval p1.1 p1.2) }).toReal := by
    have huniv : μ.toOuterMeasure μ.support = 1 := by
      rw [PMF.toOuterMeasure_apply]
      have : ∑' π, μ.support.indicator μ π = ∑' π, μ π := by
        refine tsum_congr fun π => ?_
        by_cases h : π ∈ μ.support
        · simp [Set.indicator, h]
        · simp [Set.indicator, (PMF.apply_eq_zero_iff μ π).mpr h]
      rw [this, μ.tsum_coe]
    have hunion : ∀ s t : Set _,
        μ.toOuterMeasure (s ∪ t) ≤ μ.toOuterMeasure s + μ.toOuterMeasure t := by
      intro s t
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      refine tsum_le_tsum fun x => ?_
      by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator, hs, ht]
    have hle_enn : 1 ≤
        μ.toOuterMeasure { π | ¬AugChainRel n k p0 (π.eval p0.1 p0.2) } +
        μ.toOuterMeasure { π | ¬AugChainRel n k p1 (π.eval p1.1 p1.2) } := by
      calc
        (1 : ℝ≥0∞) = μ.toOuterMeasure μ.support := huniv.symm
        _ ≤ μ.toOuterMeasure ({ π | ¬AugChainRel n k p0 (π.eval p0.1 p0.2) } ∪
              { π | ¬AugChainRel n k p1 (π.eval p1.1 p1.2) }) := μ.toOuterMeasure.mono hcov
        _ ≤ _ := hunion _ _
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle_enn
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (toOuterMeasure_ne_top _ _)
      (toOuterMeasure_ne_top _ _)] at hto
  have he0 : (μ.toOuterMeasure { π | ¬AugChainRel n k p0 (π.eval p0.1 p0.2) }).toReal ≤ 1 / 3 := by
    simpa only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval] using hsol p0 hp0
  have he1 : (μ.toOuterMeasure { π | ¬AugChainRel n k p1 (π.eval p1.1 p1.2) }).toReal ≤ 1 / 3 := by
    simpa only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval] using hsol p1 hp1
  linarith

/-- Even-`n` sharp version of **Theorem 3.12** (`thm:aug-chain-lb`): for every even `n ≥ 2` and
every `k ≥ 1`, any public-coin randomized protocol solving `aug-chain_{n,k}` with error `≤ 1 / 3`
and worst-case cost `≤ s` satisfies `(n : ℝ) / 50 - k * log₂ n ≤ s`. -/
theorem augChain_comm_lower_bound_even {n k : ℕ} (hn : 2 ≤ n) (heven : Even n) (hk : 1 ≤ k)
    (μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)))
    (hsol : (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).Solves
      μ (1 / 3) (AugChainRel n k) (AugChainPromise n k))
    {s : ℕ} (hcost : maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
      (fun _ => AugRev n)).cost μ ≤ s) :
    (n : ℝ) / 50 - (k : ℝ) * Real.logb 2 n ≤ (s : ℝ) := by
  let D := augChainHardDist n k hn heven
  have hsupp : ∀ p ∈ (D.map Prod.snd).support, p ∈ AugChainPromise n k := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact (mem_support_augChainHardDistBiased ht).1
  obtain ⟨π, hπ_supp, hπ_err⟩ := hsol.exists_distributionalError_le (D.map Prod.snd) hsupp
  have hπ_cost : π.worstCaseCost ≤ s := by
    have h1 := maxCost_le_iff.mp hcost π hπ_supp
    rw [blackboardRandomizedCost_cost] at h1
    exact Nat.cast_le.mp h1
  have hlow := augChainHardDist_entropy_low hn heven hk π hπ_err
  have hlb := (augChain_dist_entropy_lower_bound hn heven π).1
  have hkraft := π.sum_condEntropy_msg_le_cost (D.map Prod.snd)
  have hmap_sum :
      ∑ i : Fin k, conditionalEntropy ((D.map Prod.snd).map fun p =>
          (tuplePrefix (π.boundedTranscript p.1 p.2) i, π.boundedMessages p.1 p.2 i)) =
      ∑ i : Fin k, conditionalEntropy (D.map fun t =>
          (tuplePrefix (π.boundedTranscript t.2.1 t.2.2) i, π.boundedMessages t.2.1 t.2.2 i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.map_comp]; rfl
  rw [hmap_sum] at hkraft
  have hπ_cost_r : (π.worstCaseCost : ℝ) ≤ s := Nat.cast_le.mpr hπ_cost
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcomb : 1 - (2 / (n : ℝ)) * ((s : ℝ) + (k : ℝ) * Real.logb 2 n) ≤ 24 / 25 := by
    have h1 : (2 / (n : ℝ)) *
        (∑ i : Fin k, conditionalEntropy (D.map fun t =>
            (tuplePrefix (π.boundedTranscript t.2.1 t.2.2) i, π.boundedMessages t.2.1 t.2.2 i)) +
          (k : ℝ) * Real.logb 2 n) ≤
        (2 / (n : ℝ)) * ((s : ℝ) + (k : ℝ) * Real.logb 2 n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h125 : (1 / 25 : ℝ) ≤ (2 / (n : ℝ)) * ((s : ℝ) + (k : ℝ) * Real.logb 2 n) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h125 (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hcancel : (n : ℝ) / 2 * ((2 / (n : ℝ)) * ((s : ℝ) + (k : ℝ) * Real.logb 2 n)) =
      (s : ℝ) + (k : ℝ) * Real.logb 2 n := by
    field_simp
  rw [hcancel] at hmul
  linarith

/-- Padding monotonicity for `aug-chain`: any protocol for `aug-chain_{n + 1, k}` yields a protocol
for `aug-chain_{n, k}` with the same error and at most the same worst-case cost (by appending a
trailing `false` bit to each string `X_i`). -/
theorem augChain_solves_pred {n k : ℕ}
    (μ : PMF (BlackboardProtocol k (fun _ => Fin (n + 1) → Bool) (fun _ => AugRev (n + 1))))
    (hsol : (blackboardRandomizedCost k (fun _ => Fin (n + 1) → Bool)
        (fun _ => AugRev (n + 1))).Solves
      μ (1 / 3) (AugChainRel (n + 1) k) (AugChainPromise (n + 1) k))
    {s : ℕ} (hcost : maxCost (blackboardRandomizedCost k (fun _ => Fin (n + 1) → Bool)
      (fun _ => AugRev (n + 1))).cost μ ≤ s) :
    ∃ μ' : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)),
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).Solves
        μ' (1 / 3) (AugChainRel n k) (AugChainPromise n k) ∧
      maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
        (fun _ => AugRev n)).cost μ' ≤ s := by
  let padX (X : Fin n → Bool) : Fin (n + 1) → Bool := Fin.snoc X false
  let padRev (r : AugRev n) : AugRev (n + 1) := ⟨r.1.castSucc, r.2⟩
  let shrink (π : BlackboardProtocol k (fun _ => Fin (n + 1) → Bool) (fun _ => AugRev (n + 1))) :
      BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n) :=
    π.comap (fun _ => padX) (fun _ => padRev)
  refine ⟨μ.map shrink, ?_, ?_⟩
  · intro p hp
    let p' : AugChainInput (n + 1) k := (fun i => padX (p.1 i), fun i => padRev (p.2 i))
    have hp' : p' ∈ AugChainPromise (n + 1) k := by
      rcases mem_augChainPromise_iff.mp hp with ⟨hrev, z, hall⟩
      refine mem_augChainPromise_iff.mpr ⟨fun i => ?_, z, fun i => ?_⟩
      · have hi := hrev i
        rw [augReveal_eq] at hi ⊢
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        have hj : (p.2 i).2 j = p.1 i ⟨j.1, j.2.trans (p.2 i).1.2⟩ := by
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hi).2
          simpa [stringPrefix_apply] using congrFun h2 j
        rw [show (p'.2 i).2 j = (p.2 i).2 j from rfl, hj]
        simp only [p', stringPrefix_apply, padX, padRev, Fin.val_castSucc]
        have hlt : j.1 < n := j.2.trans (p.2 i).1.2
        have hidx : (⟨j.1, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = (⟨j.1, hlt⟩ : Fin n).castSucc :=
          rfl
        rw [hidx, Fin.snoc_castSucc]
      · simp only [p', padX, padRev, Fin.snoc_castSucc, hall i]
    have herr := hsol p' hp'
    refine le_trans ?_ herr
    simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
    have hpre : shrink ⁻¹' { π' | ¬AugChainRel n k p (π'.eval p.1 p.2) } =
        { π | ¬AugChainRel (n + 1) k p' (π.eval p'.1 p'.2) } := by
      ext π
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, shrink, BlackboardProtocol.eval_comap,
        augChainRel_iff, p', padX, padRev, Fin.snoc_castSucc]
    rw [hpre]
  · refine maxCost_le_iff.mpr fun π' hπ' => ?_
    obtain ⟨π, hπ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ'
    have hle : (shrink π).worstCaseCost ≤ π.worstCaseCost := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x r
      rw [BlackboardProtocol.commAt_comap]
      exact π.commAt_le_worstCaseCost (fun i => padX (x i)) (fun i => padRev (r i))
    have h1 := maxCost_le_iff.mp hcost π hπ
    simp only [blackboardRandomizedCost_cost] at h1 ⊢
    exact (Nat.cast_le.mpr hle).trans h1

/-- **Theorem 3.12** (`thm:aug-chain-lb`, `augchain.tex:35-37`): for ALL `n ≥ 1` and ALL `k ≥ 1`,
every public-coin randomized protocol solving `aug-chain_{n,k}` with probability of success at
least `2 / 3` (error `≤ 1 / 3`) and worst-case cost `≤ s` requires
`n / 75 - k * log₂ n ≤ s` (and `1 ≤ s`) bits of communication. -/
theorem augChain_comm_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n)))
    (hsol : (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).Solves
      μ (1 / 3) (AugChainRel n k) (AugChainPromise n k))
    {s : ℕ} (hcost : maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
      (fun _ => AugRev n)).cost μ ≤ s) :
    (n : ℝ) / 75 - (k : ℝ) * Real.logb 2 n ≤ (s : ℝ) ∧ 1 ≤ s := by
  have hs1 := augChain_comm_ge_one hn hk μ hsol hcost
  refine ⟨?_, hs1⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hs1r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    simp only [Nat.cast_one, Real.logb_one, mul_zero, sub_zero]
    linarith
  have hn2 : 2 ≤ n := by omega
  rcases Nat.even_or_odd n with heven | hodd
  · have h := augChain_comm_lower_bound_even hn2 heven hk μ hsol hcost
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · obtain ⟨m, rfl⟩ := hodd
    have hm1 : 1 ≤ m := by omega
    obtain ⟨μ', hsol', hcost'⟩ := augChain_solves_pred μ hsol hcost
    have heven' : Even (2 * m) := ⟨m, by omega⟩
    have h := augChain_comm_lower_bound_even (by omega : 2 ≤ 2 * m) heven' hk μ' hsol' hcost'
    have hlog : Real.logb 2 (2 * m : ℕ) ≤ Real.logb 2 (2 * m + 1 : ℕ) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast Nat.le_succ (2 * m))
    have hfrac : ((2 * m + 1 : ℕ) : ℝ) / 75 ≤ ((2 * m : ℕ) : ℝ) / 50 := by
      have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast; linarith
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- **Theorem 1.3** (`thm:main`, `intro.tex:41-44` & `lb.tex:41-43`): for ALL `n ≥ 1` and ALL
`k ≥ 1`, every public-coin randomized protocol solving `chain_{n,k}` with probability of success at
least `2 / 3` (error `≤ 1 / 3`) and worst-case cost `≤ s` requires
`n / 75 - k * log₂ n ≤ s` (and `1 ≤ s`) bits of communication. -/
theorem chain_comm_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)))
    (hsol : (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
      μ (1 / 3) (ChainRel n k) (ChainPromise n k))
    {s : ℕ} (hcost : maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
      (fun _ => Fin n)).cost μ ≤ s) :
    (n : ℝ) / 75 - (k : ℝ) * Real.logb 2 n ≤ (s : ℝ) ∧ 1 ≤ s := by
  let lift (π : BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)) :
      BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => AugRev n) :=
    π.comap (fun _ x => x) (fun _ r => r.1)
  have hsol' :
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).Solves
        (μ.map lift) (1 / 3) (AugChainRel n k) (AugChainPromise n k) := by
    intro p hp
    have herr :=
      hsol (p.1, fun i => (p.2 i).1) (mem_chainPromise_iff.mpr (mem_augChainPromise_iff.mp hp).2)
    refine le_trans ?_ herr
    simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
      blackboardRandomizedCost_eval, PMF.toOuterMeasure_map_apply]
    have hpre : lift ⁻¹' { π' | ¬AugChainRel n k p (π'.eval p.1 p.2) } =
        { π | ¬ChainRel n k (p.1, fun i => (p.2 i).1) (π.eval p.1 fun i => (p.2 i).1) } := by
      ext π
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, lift, BlackboardProtocol.eval_comap,
        augChainRel_iff, chainRel_iff]
    rw [hpre]
  have hcost' :
      maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).cost
        (μ.map lift) ≤ s := by
    refine maxCost_le_iff.mpr fun π' hπ' => ?_
    obtain ⟨π, hπ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hπ'
    have hle : (lift π).worstCaseCost ≤ π.worstCaseCost := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x r
      rw [BlackboardProtocol.commAt_comap]
      exact π.commAt_le_worstCaseCost x (fun i => (r i).1)
    have h1 := maxCost_le_iff.mp hcost π hπ
    simp only [blackboardRandomizedCost_cost] at h1 ⊢
    exact (Nat.cast_le.mpr hle).trans h1
  exact augChain_comm_lower_bound hn hk (μ.map lift) hsol' hcost'

/-- `ℕ∞` complexity form of **Theorem 1.3** (`thm:main`) and **Theorem 3.12** (`thm:aug-chain-lb`):
for `n, k ≥ 1` with `k * log₂ n ≤ n / 150`, both `augChainRandCC n k (1/3)` and
`chainRandCC n k (1/3)` are at least `⌈n / 150⌉` (`Ω(n)`). -/
theorem augChainRandCC_ge_linear {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hklog : (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 150) :
    ((Nat.ceil ((n : ℝ) / 150) : ℕ) : ℕ∞) ≤ augChainRandCC n k (1 / 3) := by
  rw [augChainRandCC_eq, RandomizedCost.le_ecomplexity_iff]
  intro μ hsol
  by_cases htop : maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool)
      (fun _ => AugRev n)).cost μ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hs]
    have hlb := (augChain_comm_lower_bound hn hk μ hsol (by rw [← hs])).1
    have hceil : (Nat.ceil ((n : ℝ) / 150) : ℕ) ≤ s :=
      Nat.ceil_le.mpr (by linarith)
    exact Nat.cast_le.mpr hceil

theorem chainRandCC_ge_linear {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hklog : (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 150) :
    ((Nat.ceil ((n : ℝ) / 150) : ℕ) : ℕ∞) ≤ chainRandCC n k (1 / 3) :=
  (augChainRandCC_ge_linear hn hk hklog).trans (augChainRandCC_le_chainRandCC n k (1 / 3))

/-! ### Non-vacuity witness for `chain_{n,k}` (exact trivial protocol sending `X_0`) -/

/-- Non-degenerate joint-hypothesis witness showing that `ChainPromise n k` is inhabited and
solvable by a genuine deterministic `BlackboardProtocol` of worst-case cost `n` (player `0` writes
all `n` bits of `X_0` and players `1..k-1` stay silent, so player `k+1` reads `X_0(σ_0)`). -/
theorem chain_nonvacuity_witness (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (ChainPromise n k).Nonempty ∧
    ∃ μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)),
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves
        μ (1 / 3) (ChainRel n k) (ChainPromise n k) ∧
      maxCost (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).cost μ ≤ n := by
  refine ⟨⟨(fun _ _ => false, fun _ => ⟨0, hn⟩),
    mem_chainPromise_iff.mpr ⟨false, fun _ => rfl⟩⟩, ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    let π : BlackboardProtocol (k' + 1) (fun _ => Fin n → Bool) (fun _ => Fin n) :=
      BlackboardProtocol.round (MsgTree.sendBits n (fun X0 => X0)
        fun X0 σ0 => BlackboardProtocol.const (X0 σ0))
    have heval : ∀ p : ChainInput n (k' + 1), π.eval p.1 p.2 = p.1 0 (p.2 0) := by
      intro p
      simp [π, BlackboardProtocol.eval_round, MsgTree.run_sendBits, BlackboardProtocol.eval_const]
    have hcost : π.worstCaseCost ≤ n := by
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x r
      simp [π, BlackboardProtocol.commAt_round, MsgTree.transcript_length_sendBits,
        MsgTree.run_sendBits, BlackboardProtocol.commAt_const]
    refine ⟨PMF.pure π, ?_, ?_⟩
    · refine RandomizedCost.solves_pure ?_ (by norm_num)
      intro p hp
      rcases mem_chainPromise_iff.mp hp with ⟨z, hz⟩
      simp only [blackboardRandomizedCost_eval, heval, chainRel_iff]
      intro i
      rw [hz i, hz 0]
    · rw [maxCost_pure, blackboardRandomizedCost_cost]
      exact Nat.cast_le.mpr hcost

end Papers.arxiv_2404_07026
