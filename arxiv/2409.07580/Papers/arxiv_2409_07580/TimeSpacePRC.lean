module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.PRG.NextBit
public import Papers.arxiv_2409_07580.TimeSpaceBitBP
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Space Resilient PRC (`SSR`): Pseudorandomness & Main Theorems (Section 6.4–6.5)

This module formalizes Section 6.4 and Section 6.5 of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`, `time-space.tex:136-200`),
unconditionally under standard Lean axioms.

## Main results

* `ssr_nextBit_reduction_finite`: finite reduction from next-bit prediction of flattened `ssrScheme`
  codewords to sparse-LPN next-bit prediction.
* `unpredictability_of_Enc` (`lem: unpredictability_of_Enc`, `time-space.tex:138-156`): next-bit
  unpredictability of `q(n)` codewords of `ssrScheme` against `O(n (log n)^{0.99} / ε)`-space
  branching programs.
* `bitBP_yao_hybrid_finite`, `timeSpace_pseudorandom` (`time-space.tex:158-163`): width-preserving
  Yao hybrid showing pseudorandomness of `ssrScheme` against `O(n (log n)^{0.99} / ε)`-space
  branching programs.
* `ssr_keySize_log_le`, `timeSpace_main_theorem` (`thm: time-space-main-thm`,
  `time-space.tex:167-180`, repaired for `0 < δ ≤ 1 / 100`), `timeSpace_main_corollary`
  (`cor: time-space-main-thm`, `time-space.tex:183-199`, repaired for `0 < δ ≤ 1 / 100`), and
  `timeSpace_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto Filter
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Lemma 6.9 (`lem: unpredictability_of_Enc`, `time-space.tex:138-156`) -/

/-- Finite next-bit reduction for `ssrScheme` (both Case A: random head bit, and Case B: noisy
parity bit): for any `idx : Fin (q * (n + k'))` and width-`W` prefix branching program `P`, there
exist `g ≤ q`, `bp : LearningBP (Fin n → Bool) g W`, and `pred : Fin W → (Fin n → Bool) → Bool`
whose sparse-LPN next-bit bias upper-bounds `|Pr[P(X_{< idx}) = X_{idx}] - 1 / 2|`. -/
theorem ssr_nextBit_reduction_finite {ℓf k'f qf : ℕ → ℕ} (hℓf : ∀ m, ℓf m ≤ m)
    {εf : ℕ → ℝ≥0} (hεf : ∀ m, εf m ≤ 1 / 2) {n W : ℕ}
    (δ : ℝ) (idx : Fin (qf n * (n + k'f n))) (P : BitBP idx.val W) :
    ∃ (g : ℕ) (_ : g ≤ qf n) (bp : LearningBP (Fin n → Bool) g W)
      (pred : Fin W → (Fin n → Bool) → Bool),
      |(((ssrMultiWordFlat ℓf k'f hℓf εf hεf δ qf n).map fun x =>
            decide (P.eval (finTake idx.val idx.isLt.le x) = x idx)) true).toReal - 1 / 2| ≤
        |bpNextBitSuccess bp (sparseParityMatrix (ℓf n) n) (2 * (εf n : ℝ)) pred - 1 / 2| := by
  classical
  let ℓ : ℕ := ℓf n
  let k' : ℕ := k'f n
  let q : ℕ := qf n
  let ε : ℝ≥0 := εf n
  have hℓ : ℓ ≤ n := hℓf n
  have hε : ε ≤ 1 / 2 := hεf n
  let L := n + k'
  let gp := finProdFinEquiv.symm idx
  let g : Fin q := gp.1
  let pos : Fin L := gp.2
  have hidx_val : idx.val = g.val * L + pos.val := by
    have heq : finProdFinEquiv (g, pos) = idx := finProdFinEquiv.apply_symm_apply idx
    have hv := congrArg Fin.val heq
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at hv
    linarith
  have hg1_le : g.val + 1 ≤ q := g.isLt
  -- Restrict from `q` codewords to the first `g.val + 1` codewords (covers indices `≤ idx`).
  let U_key := Cslib.Probability.PMF.pi fun _ : Fin k' =>
    Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n) (hammingSphere_nonempty hℓ)
  let U_a := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let U_e := bernoulliPi (fun _ : Fin k' => ssrNoiseRate ε hε)
    (fun _ => ssrNoiseRate_le_one ε hε)
  let encOne : (Fin k' → Fin n → Bool) → PMF (Fin L → Bool) := fun sk =>
    U_a.bind fun a => U_e.map fun e => ssrJoin a (fun c => xor (boolInnerProd a (sk c)) (e c))
  let prefixOf : (Fin (g.val + 1) → Fin L → Bool) → Fin idx.val → Bool := fun xs t =>
    let p := finProdFinEquiv.symm (⟨t.val, lt_trans t.isLt idx.isLt⟩ : Fin (q * L))
    have hp1 : p.1.val < g.val + 1 := by
      have hv : p.1.val * L + p.2.val = t.val := by
        have h1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply
          (⟨t.val, lt_trans t.isLt idx.isLt⟩ : Fin (q * L)))
        change (finProdFinEquiv (p.1, p.2)).val = t.val at h1
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h1
        linarith
      have hlt : p.1.val * L + p.2.val < g.val * L + pos.val := by omega
      by_contra hge
      have hge' : g.val + 1 ≤ p.1.val := by omega
      have hmul : (g.val + 1) * L ≤ p.1.val * L := Nat.mul_le_mul_right L hge'
      have : g.val * L + pos.val < (g.val + 1) * L := by
        rw [Nat.add_mul, one_mul]; omega
      omega
    xs ⟨p.1.val, hp1⟩ p.2
  have hrestrict :
      ((ssrMultiWordFlat ℓf k'f hℓf εf hεf δ qf n).map fun x =>
        decide (P.eval (finTake idx.val idx.isLt.le x) = x idx)) =
      U_key.bind fun sk =>
        (Cslib.Probability.PMF.pi fun _ : Fin (g.val + 1) => encOne sk).map fun xs =>
          decide (P.eval (prefixOf xs) = xs (Fin.last g.val) pos) := by
    have hflat : ssrMultiWordFlat ℓf k'f hℓf εf hεf δ qf n =
        (U_key.bind fun sk => Cslib.Probability.PMF.pi fun _ : Fin q => encOne sk).map
          (@flattenCodewords q L) := by
      have h1 : ssrMultiWordFlat ℓf k'f hℓf εf hεf δ qf n =
          ((ssrScheme ℓf k'f hℓf εf hεf δ).multiSampleReal qf n).map (@flattenCodewords q L) :=
        ssrMultiWordFlat_eq_map ℓf k'f hℓf εf hεf δ qf n
      have h2 : (ssrScheme ℓf k'f hℓf εf hεf δ).multiSampleReal qf n =
          U_key.bind fun sk => Cslib.Probability.PMF.pi fun _ : Fin q => encOne sk := by
        rw [ZeroBitSecretKeyPRC.multiSampleReal_eq_bind, ssrScheme_keyGen]
        congr 1
      exact h1.trans (congrArg (PMF.map (@flattenCodewords q L)) h2)
    rw [hflat]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext sk
    have htake := pi_map_take (encOne sk) hg1_le
    rw [← htake, PMF.map_comp]
    congr 1
  rw [hrestrict]
  have hql : idx.val < q * L := idx.isLt
  by_cases hpos : pos.val < n
  · -- Case A: `idx` lies in the fresh uniform `n`-bit head `a_g` → exact probability `1 / 2`.
    have hhalf : ((U_key.bind fun sk =>
        (Cslib.Probability.PMF.pi fun _ : Fin (g.val + 1) => encOne sk).map fun xs =>
          decide (P.eval (prefixOf xs) = xs (Fin.last g.val) pos)) true) = 2⁻¹ := by
      refine Cslib.Probability.PMF.bind_apply_of_forall U_key fun sk => ?_
      rw [pi_fin_succ (encOne sk) g.val, PMF.map_bind]
      refine Cslib.Probability.PMF.bind_apply_of_forall _ fun prev => ?_
      simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
      dsimp only [encOne]
      rw [PMF.map_bind]
      have hupd := Cslib.Probability.PMF.bind_uniformOfFintype_update (⟨pos.val, hpos⟩ : Fin n)
        (fun a => (U_e.map fun e => ssrJoin a (fun c => xor (boolInnerProd a (sk c)) (e c))).map
          fun last => decide (P.eval (prefixOf (Fin.snoc prev last)) = last pos))
      rw [hupd, PMF.bind_comm]
      refine Cslib.Probability.PMF.bind_apply_of_forall U_a fun a => ?_
      -- Neither `prefixOf (Fin.snoc prev last)` nor `pos` depends on `e`, and `prefixOf` does not
      -- read coordinate `⟨pos.val, hpos⟩` of `a`!
      have hindep : ∀ (r : Bool) (e : Fin k' → Bool),
          prefixOf (Fin.snoc prev (ssrJoin (Function.update a ⟨pos.val, hpos⟩ r)
            (fun c => xor (boolInnerProd (Function.update a ⟨pos.val, hpos⟩ r) (sk c)) (e c)))) =
          prefixOf (Fin.snoc prev (ssrJoin a (fun _ => false))) := fun r e => by
        funext t
        dsimp only [prefixOf]
        set p := finProdFinEquiv.symm (⟨t.val, lt_trans t.isLt idx.isLt⟩ : Fin (q * L))
        have hv : p.1.val * L + p.2.val = t.val := by
          have h1 := congrArg Fin.val (finProdFinEquiv.apply_symm_apply
            (⟨t.val, lt_trans t.isLt idx.isLt⟩ : Fin (q * L)))
          change (finProdFinEquiv (p.1, p.2)).val = t.val at h1
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h1
          linarith
        by_cases hr : p.1.val < g.val
        · have hcast : (⟨p.1.val, by omega⟩ : Fin (g.val + 1)) =
              (⟨p.1.val, hr⟩ : Fin g.val).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · have hge : p.1.val = g.val := by
            have : p.1.val * L + p.2.val < g.val * L + pos.val := by omega
            by_contra hne
            have h1 : g.val + 1 ≤ p.1.val := by omega
            have h2 : (g.val + 1) * L ≤ p.1.val * L := Nat.mul_le_mul_right L h1
            rw [Nat.add_mul, one_mul] at h2; omega
          have hlast : (⟨p.1.val, by omega⟩ : Fin (g.val + 1)) = Fin.last g.val := Fin.ext hge
          have hp2_lt : p.2.val < pos.val := by
            rw [hge] at hv; omega
          have hp2_n : p.2.val < n := lt_trans hp2_lt hpos
          have hp2_eq : p.2 = Fin.castAdd k' ⟨p.2.val, hp2_n⟩ := Fin.ext rfl
          have hne_coord : (⟨p.2.val, hp2_n⟩ : Fin n) ≠ ⟨pos.val, hpos⟩ :=
            fun h => ne_of_lt hp2_lt (congrArg (Fin.val : Fin n → ℕ) h)
          rw [hlast, Fin.snoc_last, Fin.snoc_last, hp2_eq]
          simp only [ssrJoin_castAdd, Function.update_of_ne hne_coord]
      have hbit : ∀ (r : Bool) (e : Fin k' → Bool),
          ssrJoin (Function.update a ⟨pos.val, hpos⟩ r)
            (fun c => xor (boolInnerProd (Function.update a ⟨pos.val, hpos⟩ r) (sk c)) (e c)) pos =
          r := fun r e => by
        have hpos_eq : pos = Fin.castAdd k' ⟨pos.val, hpos⟩ := Fin.ext rfl
        exact (congrArg (ssrJoin (Function.update a ⟨pos.val, hpos⟩ r)
          (fun c => xor (boolInnerProd (Function.update a ⟨pos.val, hpos⟩ r) (sk c)) (e c)))
          hpos_eq).trans (by simp only [ssrJoin_castAdd, Function.update_self])
      set guess := P.eval (prefixOf (Fin.snoc prev (ssrJoin a (fun _ => false))))
      have hinner : ∀ r : Bool,
          ((U_e.map fun e => ssrJoin (Function.update a ⟨pos.val, hpos⟩ r)
              (fun c => xor (boolInnerProd (Function.update a ⟨pos.val, hpos⟩ r) (sk c)) (e c))).map
            fun last => decide (P.eval (prefixOf (Fin.snoc prev last)) = last pos)) =
          PMF.pure (decide (guess = r)) := fun r => by
        rw [PMF.map_comp]
        have hconst : ((fun last => decide (P.eval (prefixOf (Fin.snoc prev last)) = last pos)) ∘
            fun e : Fin k' → Bool => ssrJoin (Function.update a ⟨pos.val, hpos⟩ r)
              (fun c => xor (boolInnerProd (Function.update a ⟨pos.val, hpos⟩ r) (sk c)) (e c))) =
            Function.const (Fin k' → Bool) (decide (guess = r)) := by
          funext e
          simp only [Function.comp_def, Function.const_apply, hindep r e, hbit r e, guess]
        rw [hconst, PMF.map_const]
      simp_rw [hinner]
      rw [PMF.bind_apply, tsum_bool]
      cases guess <;>
        simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool]
    rw [hhalf, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    refine ⟨0, Nat.zero_le q, ⟨P.init, fun i => Fin.elim0 i⟩, fun _ _ => false, ?_⟩
    norm_num
  · -- Case B: `n ≤ pos.val`, so `pos.val = n + j.val` for `j : Fin k'`.
    have hj_lt : pos.val - n < k' := by omega
    let j : Fin k' := ⟨pos.val - n, hj_lt⟩
    have hpos_eq : pos = Fin.natAdd n j := Fin.ext (by simp only [Fin.val_natAdd, j]; omega)
    -- Auxiliary randomness `aux = (sk_other, e_other_prev, e_other_last)`.
    let Aux := (Fin k' → Fin n → Bool) × (Fin g.val → Fin k' → Bool) × (Fin k' → Bool)
    let μ_aux : PMF Aux :=
      U_key.bind fun sk0 =>
        (Cslib.Probability.PMF.pi fun _ : Fin g.val => U_e).bind fun eprev0 =>
          U_e.map fun elast0 => (sk0, eprev0, elast0)
    -- For each fixed `aux`, construct a width-`W` `LearningBP` of length `g.val` and predictor
    -- `pred_aux` simulating `P`.
    let mkWord : (Fin k' → Fin n → Bool) → (Fin k' → Bool) → (Fin n → Bool) → Bool →
        (Fin L → Bool) := fun sk0 e0 a b =>
      ssrJoin a (fun c => if c = j then b else xor (boolInnerProd a (sk0 c)) (e0 c))
    let bpAux : Aux → LearningBP (Fin n → Bool) g.val W := fun ⟨sk0, eprev0, _⟩ =>
      { init := P.init
        step := fun r v a b =>
          runBitBlock P (r.val * L) (by
              have hr : r.val + 1 ≤ g.val := r.isLt
              have hmul : (r.val + 1) * L ≤ g.val * L := Nat.mul_le_mul_right L hr
              rw [Nat.add_mul, one_mul] at hmul; omega)
            v (mkWord sk0 (eprev0 r) a b) }
    let predAux : Aux → Fin W → (Fin n → Bool) → Bool := fun ⟨sk0, _, elast0⟩ v a =>
      let finalState := runBitBlock P (g.val * L) (by omega) v
        (fun t : Fin pos.val =>
          if htn : t.val < n then a ⟨t.val, htn⟩
          else xor (boolInnerProd a (sk0 ⟨t.val - n, by omega⟩))
            (elast0 ⟨t.val - n, by omega⟩))
      P.out finalState
    -- Check that for EVERY `aux`, `s`, `samps`, `last`, `(bpAux aux, predAux aux)` produces the
    -- exact same bit as `P.eval (prefixOf xs)`!
    have hsim : ∀ (aux : Aux) (s : Fin n → Bool)
        (samps : Fin g.val → (Fin n → Bool) × Bool) (last : (Fin n → Bool) × Bool),
        let sk := Function.update aux.1 j s
        let xs : Fin (g.val + 1) → Fin L → Bool :=
          Fin.snoc
            (fun r => mkWord aux.1 (aux.2.1 r) (samps r).1 (samps r).2)
            (mkWord aux.1 aux.2.2 last.1 last.2)
        predAux aux ((bpAux aux).run samps) last.1 = P.eval (prefixOf xs) := by
      intro ⟨sk0, eprev0, elast0⟩ s samps last
      dsimp only [predAux]
      rw [BitBP.eval_eq_out]
      congr 1
      let xs : Fin (g.val + 1) → Fin L → Bool :=
        Fin.snoc
          (fun r => mkWord sk0 (eprev0 r) (samps r).1 (samps r).2)
          (mkWord sk0 elast0 last.1 last.2)
      -- First prove by induction on `k ≤ g.val` that `(bpAux _).runPrefix k _ (finTake k _ samps)`
      -- equals `P.runPrefix (prefixOf xs) (k * L) _`.
      have hpref_k : ∀ (k : ℕ) (hk : k ≤ g.val),
          (bpAux (sk0, eprev0, elast0)).runPrefix k hk (finTake k hk samps) =
            P.runPrefix (prefixOf xs) (k * L) (by
              have hmul : k * L ≤ g.val * L := Nat.mul_le_mul_right L hk
              omega) := by
        intro k
        induction k with
        | zero => intro _; simp only [Nat.zero_mul]; rfl
        | succ k ih =>
          intro hk
          rw [LearningBP.runPrefix_succ]
          have hinit : Fin.init (finTake (k + 1) hk samps) =
              finTake k (Nat.le_of_succ_le hk) samps := by
            funext i; rfl
          rw [hinit, ih (Nat.le_of_succ_le hk)]
          dsimp only [bpAux]
          have hlast_eq : finTake (k + 1) hk samps (Fin.last k) = samps ⟨k, hk⟩ := rfl
          rw [hlast_eq]
          have hgoal_eq : (k + 1) * L = k * L + L := by rw [Nat.add_mul, one_mul]
          have hkl_le : k * L + L ≤ g.val * L := by
            rw [← hgoal_eq]; exact Nat.mul_le_mul_right L hk
          have hblk := runBitBlock_eq_runPrefix P (prefixOf xs) (k * L) (by omega)
            (mkWord sk0 (eprev0 ⟨k, hk⟩) (samps ⟨k, hk⟩).1 (samps ⟨k, hk⟩).2)
            (fun t => by
              dsimp only [prefixOf]
              have hpair : finProdFinEquiv.symm
                  (⟨k * L + t.val, by omega⟩ : Fin (q * L)) =
                  (⟨k, lt_trans hk g.isLt⟩, t) := by
                apply finProdFinEquiv.injective
                rw [finProdFinEquiv.apply_symm_apply]
                exact Fin.ext (by simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring)
              simp only [hpair]
              have hcast : (⟨k, lt_trans hk (Nat.lt_succ_self g.val)⟩ : Fin (g.val + 1)) =
                  (⟨k, hk⟩ : Fin g.val).castSucc := rfl
              rw [hcast]
              simp only [xs, Fin.snoc_castSucc])
          have hcast_rp : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ ≤ idx.val) (h₂ : m₂ ≤ idx.val), m₁ = m₂ →
              P.runPrefix (prefixOf xs) m₁ h₁ = P.runPrefix (prefixOf xs) m₂ h₂ := by
            rintro _ _ _ _ rfl; rfl
          exact hblk.trans (hcast_rp _ _ _ _ hgoal_eq.symm)
      have hg_state : (bpAux (sk0, eprev0, elast0)).run samps =
          P.runPrefix (prefixOf xs) (g.val * L) (by omega) := by
        rw [← (bpAux (sk0, eprev0, elast0)).runPrefix_eq_run samps]
        have htake_id : finTake g.val le_rfl samps = samps := by funext i; rfl
        simpa [htake_id] using hpref_k g.val le_rfl
      rw [hg_state]
      have hblk_last := runBitBlock_eq_runPrefix P (prefixOf xs) (g.val * L) (by omega)
        (fun t : Fin pos.val =>
          if htn : t.val < n then last.1 ⟨t.val, htn⟩
          else xor (boolInnerProd last.1 (sk0 ⟨t.val - n, by omega⟩))
            (elast0 ⟨t.val - n, by omega⟩))
        (fun t => by
          dsimp only [prefixOf]
          have hpair : finProdFinEquiv.symm
              (⟨g.val * L + t.val, by omega⟩ : Fin (q * L)) =
              (g, ⟨t.val, lt_trans t.isLt pos.isLt⟩) := by
            apply finProdFinEquiv.injective
            rw [finProdFinEquiv.apply_symm_apply]
            exact Fin.ext (by simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring)
          simp only [hpair]
          have hlast_g : (⟨g.val, Nat.lt_succ_self g.val⟩ : Fin (g.val + 1)) = Fin.last g.val :=
            Fin.ext rfl
          simp only [xs, hlast_g, Fin.snoc_last, mkWord]
          by_cases htn : t.val < n
          · have hcast : (⟨t.val, lt_trans t.isLt pos.isLt⟩ : Fin L) =
                Fin.castAdd k' ⟨t.val, htn⟩ := Fin.ext rfl
            simp only [htn, ↓reduceDIte]
            rw [hcast]
            simp only [ssrJoin_castAdd]
          · have hcast : (⟨t.val, lt_trans t.isLt pos.isLt⟩ : Fin L) =
                Fin.natAdd n ⟨t.val - n, by omega⟩ :=
              Fin.ext (by simp only [Fin.val_natAdd]; omega)
            have hnej : (⟨t.val - n, by omega⟩ : Fin k') ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
            simp only [htn, ↓reduceDIte]
            rw [hcast]
            simp only [ssrJoin_natAdd, hnej, ↓reduceIte])
      have hcast_rp : ∀ (m₁ m₂ : ℕ) (h₁ : m₁ ≤ idx.val) (h₂ : m₂ ≤ idx.val), m₁ = m₂ →
          P.runPrefix (prefixOf xs) m₁ h₁ = P.runPrefix (prefixOf xs) m₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      exact hblk_last.trans (hcast_rp _ _ _ _ hidx_val.symm)
    -- Rewrite the `ssrMultiWordFlat` prediction distribution as an expectation over `aux ← μ_aux`
    -- of the sparse-LPN next-bit prediction distribution for `(bpAux aux, predAux aux)`!
    let U_sph := Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
      (hammingSphere_nonempty hℓ)
    have havg_pmf :
        (U_key.bind fun sk =>
          (Cslib.Probability.PMF.pi fun _ : Fin (g.val + 1) => encOne sk).map fun xs =>
            decide (P.eval (prefixOf xs) = xs (Fin.last g.val) pos)) =
        μ_aux.bind fun aux =>
          U_sph.bind fun s =>
            (Cslib.Probability.PMF.pi fun _ : Fin g.val => singleNoisyLPN n ε hε s).bind
              fun samps =>
                (singleNoisyLPN n ε hε s).map fun last =>
                  decide (predAux aux ((bpAux aux).run samps) last.1 = last.2) := by
      -- Overwrite coordinate `j` of `sk` and of each `e_r` via `pi_overwrite_coord`.
      have hsk_ow : U_key = U_key.bind fun sk0 => U_sph.map fun s => Function.update sk0 j s :=
        (pi_overwrite_coord (fun _ : Fin k' => U_sph) j).symm
      have he_ow : U_e = U_e.bind fun e0 =>
          (bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).map fun ej =>
            Function.update e0 j ej :=
        (pi_overwrite_coord (fun _ : Fin k' =>
          bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)) j).symm
      have henc_ow : ∀ (sk0 : Fin k' → Fin n → Bool) (s : Fin n → Bool),
          encOne (Function.update sk0 j s) =
            U_e.bind fun e0 => (singleNoisyLPN n ε hε s).map fun ab =>
              mkWord sk0 e0 ab.1 ab.2 := fun sk0 s => by
        dsimp only [encOne]
        rw [singleNoisyLPN_eq_bind]
        conv_lhs => rw [he_ow]
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm]
        congr 1; funext e0; congr 1; funext a; congr 1; funext ej
        dsimp only [mkWord]
        congr 1; funext c
        by_cases hc : c = j
        · subst hc; simp
        · simp [hc]
      have hpi_comm : ∀ (sk0 : Fin k' → Fin n → Bool) (s : Fin n → Bool),
          (Cslib.Probability.PMF.pi fun _ : Fin g.val => encOne (Function.update sk0 j s)) =
            (Cslib.Probability.PMF.pi fun _ : Fin g.val => U_e).bind fun eprev0 =>
              (Cslib.Probability.PMF.pi fun _ : Fin g.val => singleNoisyLPN n ε hε s).map
                fun samps r => mkWord sk0 (eprev0 r) (samps r).1 (samps r).2 := fun sk0 s => by
        induction g.val with
        | zero =>
          ext f
          have h1 := (Cslib.Probability.PMF.pi
            fun _ : Fin 0 => encOne (Function.update sk0 j s)).tsum_coe
          have h2 := ((Cslib.Probability.PMF.pi fun _ : Fin 0 => U_e).bind fun eprev0 =>
            (Cslib.Probability.PMF.pi fun _ : Fin 0 => singleNoisyLPN n ε hε s).map
              fun samps r => mkWord sk0 (eprev0 r) (samps r).1 (samps r).2).tsum_coe
          rw [tsum_eq_single f (fun y hy => absurd (Subsingleton.elim y f) hy)] at h1 h2
          exact h1.trans h2.symm
        | succ m ih =>
          rw [pi_fin_succ, pi_fin_succ, pi_fin_succ, ih, henc_ow sk0 s]
          simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
          congr 1; funext eprev0
          rw [PMF.bind_comm]
          congr 1; funext e_last
          congr 1; funext samps
          congr 1; funext ab
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp
          · simp
      conv_lhs =>
        rw [hsk_ow]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, pi_fin_succ]
        simp only [hpi_comm]
        simp only [henc_ow, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
          Function.comp_def]
      dsimp only [μ_aux]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      congr 1; funext sk0
      conv_lhs => rw [PMF.bind_comm]
      congr 1; funext eprev0
      conv_lhs =>
        arg 2; ext s
        rw [PMF.bind_comm]
      conv_lhs => rw [PMF.bind_comm]
      congr 1; funext elast0
      congr 1; funext s
      congr 1; funext samps
      congr 1; funext last
      congr 1
      have htar : mkWord sk0 elast0 last.1 last.2 pos = last.2 := by
        rw [hpos_eq]
        simp only [mkWord, ssrJoin_natAdd, ↓reduceIte]
      rw [Fin.snoc_last, htar, ← hsim (sk0, eprev0, elast0) s samps last]
    -- Rewrite the probability as an average over `aux` and pick the maximizer!
    rw [havg_pmf, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    have hsum_aux1 : ∑ aux : Aux, (μ_aux aux).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal μ_aux.tsum_coe
      rw [tsum_fintype,
        ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h1
      exact h1
    have hdiff_eq : (∑ aux : Aux, (μ_aux aux *
          (U_sph.bind fun s =>
            (Cslib.Probability.PMF.pi fun _ : Fin g.val => singleNoisyLPN n ε hε s).bind
              fun samps =>
                (singleNoisyLPN n ε hε s).map fun last =>
                  decide (predAux aux ((bpAux aux).run samps) last.1 = last.2)) true).toReal) -
          1 / 2 =
        ∑ aux : Aux, (μ_aux aux).toReal *
          (bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) -
            1 / 2) := by
      have h1 : ∀ aux : Aux,
          (μ_aux aux *
            (U_sph.bind fun s =>
              (Cslib.Probability.PMF.pi fun _ : Fin g.val => singleNoisyLPN n ε hε s).bind
                fun samps =>
                  (singleNoisyLPN n ε hε s).map fun last =>
                    decide (predAux aux ((bpAux aux).run samps) last.1 = last.2)) true).toReal =
          (μ_aux aux).toReal *
            bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) :=
        fun aux => by
          rw [ENNReal.toReal_mul, bpNextBitSuccess_eq_pmf hℓ hε (bpAux aux) (predAux aux)]
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_aux1, one_mul]
    rw [hdiff_eq]
    have hAux_ne : (Finset.univ : Finset Aux).Nonempty :=
      ⟨(fun _ _ => false, fun _ _ => false, fun _ => false), Finset.mem_univ _⟩
    obtain ⟨aux_star, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun aux : Aux =>
        |bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) - 1 / 2|)
      hAux_ne
    refine ⟨g.val, g.isLt.le, bpAux aux_star, predAux aux_star, ?_⟩
    calc |∑ aux : Aux, (μ_aux aux).toReal *
            (bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) -
              1 / 2)|
        ≤ ∑ aux : Aux, |(μ_aux aux).toReal *
            (bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) -
              1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ aux : Aux, (μ_aux aux).toReal *
            |bpNextBitSuccess (bpAux aux) (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) (predAux aux) -
              1 / 2| := by
          refine Finset.sum_congr rfl fun aux _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ aux : Aux, (μ_aux aux).toReal *
            |bpNextBitSuccess (bpAux aux_star) (sparseParityMatrix ℓ n) (2 * (ε : ℝ))
              (predAux aux_star) - 1 / 2| :=
          Finset.sum_le_sum fun aux _ =>
            mul_le_mul_of_nonneg_left (hmax aux (Finset.mem_univ _)) ENNReal.toReal_nonneg
      _ = |bpNextBitSuccess (bpAux aux_star) (sparseParityMatrix ℓ n) (2 * (ε : ℝ))
            (predAux aux_star) - 1 / 2| := by
          rw [← Finset.sum_mul, hsum_aux1, one_mul]

/-- **Lemma 6.9 (`lem: unpredictability_of_Enc`, `time-space.tex:138-156`)**:
for `ℓ(n) = Θ(log n)`, `0 < ε(n) ≤ 1 / 2`, polynomially many codewords `q(n)`, and branching
program width `W(n) ≤ 2^{C_W n (log n)^{0.99} / ε(n)}`, the flattened distribution of `q(n)`
codewords of `ssrScheme` is unconditionally next-bit unpredictable (in the strong two-sided sense
`|Pr[P(X_{< idx}) = X_{idx}] - 1 / 2| = negl(n)`). -/
theorem unpredictability_of_Enc {ℓ k' q W : ℕ → ℕ} (hℓ : ∀ n, ℓ n ≤ n)
    {ε : ℕ → ℝ≥0} (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2) (δ : ℝ)
    {c₁ c₂ C_W : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCW : 0 ≤ C_W)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hq_poly : Cslib.PolynomiallyBounded q)
    (hW_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / (ε n : ℝ)))
    (idx : ∀ n, Fin (q n * (n + k' n)))
    (P : ∀ n, BitBP (idx n).val (W n)) :
    Negligible fun n =>
      Real.toNNReal |(((ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n).map fun x =>
        decide ((P n).eval (finTake (idx n).val (idx n).isLt.le x) = x (idx n))) true).toReal -
        1 / 2| := by
  -- Apply `ssr_nextBit_reduction_finite` pointwise and package the maximizing `(g, bp, pred)`.
  have hex : ∀ n, ∃ (g : ℕ) (_ : g ≤ q n) (bp : LearningBP (Fin n → Bool) g (W n))
      (pred : Fin (W n) → (Fin n → Bool) → Bool),
      |(((ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n).map fun x =>
        decide ((P n).eval (finTake (idx n).val (idx n).isLt.le x) = x (idx n))) true).toReal -
        1 / 2| ≤
      |bpNextBitSuccess bp (sparseParityMatrix (ℓ n) n) (2 * (ε n : ℝ)) pred - 1 / 2| :=
    fun n => ssr_nextBit_reduction_finite hℓ hε_le δ (idx n) (P n)
  choose g hg_le bp pred hbound using hex
  have hg_poly : Cslib.PolynomiallyBounded g := by
    rcases hq_poly with ⟨d, hq_ev⟩
    exact ⟨d, hq_ev.mono fun n hqn => (hg_le n).trans hqn⟩
  have hnb := sparseLPN_timeSpace_nextBit_unpredictable hc₁ hc₂ hCW hℓ_lo hℓ_hi
    (fun n => by exact_mod_cast hε_pos n) (fun n => by exact_mod_cast hε_le n)
    hg_poly hW_bound bp pred
  refine isErrorClass_negligible.mono hnb fun n => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
  exact hbound n

/-! ### Width-preserving Yao hybrid & Lemma 6.10 (`time-space.tex:158-163`) -/

/-- Prefix branching program of width `W` implementing `nextBitGuess D.eval i r u` for fixed
`(i, r, u)`. -/
private def BitBP.toNextBitPredictor {L W : ℕ} (D : BitBP L W) (i : Fin L) (r : Bool)
    (u : Fin L → Bool) : BitBP i.val W where
  init := D.init
  step k v b := D.step ⟨k.val, lt_trans k.isLt i.isLt⟩ v b
  out v :=
    let suffix : Fin L → Bool := fun j => if j = i then r else u j
    let finalState := D.runSuffix suffix i.val v L i.isLt.le le_rfl
    if D.out finalState then r else !r

private theorem BitBP.toNextBitPredictor_eval {L W : ℕ} (D : BitBP L W) (i : Fin L) (r : Bool)
    (u : Fin L → Bool) (x : Fin i.val → Bool) :
    (D.toNextBitPredictor i r u).eval x = PRG.nextBitGuess D.eval i r u x := by
  let y : Fin L → Bool := fun j =>
    if h : (j : ℕ) < i then x ⟨j, h⟩ else if j = i then r else u j
  have hpref : (D.toNextBitPredictor i r u).runPrefix x i.val le_rfl =
      D.runPrefix y i.val i.isLt.le := by
    have hrec : ∀ (k : ℕ) (hk : k ≤ i.val),
        (D.toNextBitPredictor i r u).runPrefix x k hk =
          D.runPrefix y k (le_trans hk i.isLt.le) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        change D.step ⟨k, lt_trans hk i.isLt⟩
          ((D.toNextBitPredictor i r u).runPrefix x k (Nat.le_of_succ_le hk)) (x ⟨k, hk⟩) =
          D.step ⟨k, lt_trans hk i.isLt⟩
            (D.runPrefix y k (le_trans (Nat.le_of_succ_le hk) i.isLt.le))
            (y ⟨k, lt_trans hk i.isLt⟩)
        rw [ih (Nat.le_of_succ_le hk)]
        congr 1
        have hk' : k < i.val := hk
        dsimp only [y]
        simp only [hk', ↓reduceDIte]
    exact hrec i.val le_rfl
  rw [BitBP.eval_eq_out, hpref]
  dsimp only [BitBP.toNextBitPredictor, PRG.nextBitGuess]
  rw [BitBP.eval_eq_out]
  have hsuf : D.runSuffix (fun j => if j = i then r else u j) i.val
        (D.runPrefix y i.val i.isLt.le) L i.isLt.le le_rfl =
      D.runSuffix y i.val (D.runPrefix y i.val i.isLt.le) L i.isLt.le le_rfl := by
    refine D.runSuffix_congr i.val _ L i.isLt.le le_rfl fun j hj _ => ?_
    have hnot : ¬ (j : ℕ) < i := by omega
    dsimp only [y]
    simp only [hnot, ↓reduceDIte]
  rw [hsuf, D.runSuffix_runPrefix y i.val i.isLt.le L i.isLt.le le_rfl]

/-- Width-preserving Yao hybrid lemma: for any `0 < L`, any `μ : PMF (Fin L → Bool)`, and any
width-`W` branching program `D : BitBP L W`, there exist a bit position `i : Fin L` and a width-`W`
prefix branching program `P : BitBP i.val W` with `advantage ≤ L * nextBitGap`. -/
theorem bitBP_yao_hybrid_finite {L W : ℕ} (hL : 0 < L) (μ : PMF (Fin L → Bool)) (D : BitBP L W) :
    ∃ (i : Fin L) (P : BitBP i.val W),
      |(μ.map D.eval true).toReal -
          ((Cslib.Probability.PMF.uniformOfFintype (Fin L → Bool)).map D.eval true).toReal| ≤
        (L : ℝ) * |((μ.map fun x =>
          decide (P.eval (finTake i.val i.isLt.le x) = x i)) true).toReal - 1 / 2| := by
  let U := Cslib.Probability.PMF.uniformOfFintype (Fin L → Bool)
  let H : ℕ → PMF (Fin L → Bool) := fun k =>
    μ.bind fun y => U.map fun z j => if j.val < k then y j else z j
  have hH0 : H 0 = U := by
    simp only [H, Nat.not_lt_zero, ↓reduceIte, PMF.bind_const]
    exact PMF.map_id U
  have hHL : H L = μ := by
    simp only [H]
    have h1 : ∀ y : Fin L → Bool,
        U.map (fun z j => if j.val < L then y j else z j) = PMF.pure y := fun y => by
      have hc : (fun (z : Fin L → Bool) (j : Fin L) => if j.val < L then y j else z j) =
          Function.const (Fin L → Bool) y := by
        funext z j; simp [j.isLt]
      rw [hc, PMF.map_const]
    simp_rw [h1, PMF.bind_pure]
  have htele : (μ.map D.eval true).toReal - (U.map D.eval true).toReal =
      ∑ i : Fin L,
        (((H (i.val + 1)).map D.eval true).toReal - ((H i.val).map D.eval true).toReal) := by
    rw [← hHL, ← hH0]
    exact ((Fin.sum_univ_eq_sum_range
      (fun k => ((H (k + 1)).map D.eval true).toReal - ((H k).map D.eval true).toReal) L).trans
      (Finset.sum_range_sub (fun k => ((H k).map D.eval true).toReal) L)).symm
  -- Express each hybrid gap `i` as the average over `(r, u)` of `nextBitGuess` prediction gaps.
  have hgap_eq : ∀ i : Fin L,
      ((H (i.val + 1)).map D.eval true).toReal - ((H i.val).map D.eval true).toReal =
        ∑ r : Bool, ∑ u : Fin L → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
            (((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i)) true).toReal - 1 / 2) := by
    intro i
    have hpad : ∀ (y z : Fin L → Bool) (r : Bool),
        (fun j : Fin L => if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
          else if j = i then r else z j) =
          fun j : Fin L => if (j : ℕ) < i then y j else Function.update z i r j := fun y z r => by
      funext j; split_ifs <;> simp_all [finTake_apply]
    have hsucc : ∀ (y z : Fin L → Bool),
        (fun j : Fin L => if (j : ℕ) < i then y j else Function.update z i (y i) j) =
          fun j : Fin L => if (j : ℕ) < i + 1 then y j else z j := fun y z => by
      funext j
      rw [Function.update_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        split_ifs <;> first | rfl | omega
    have hgd := PRG.toReal_bind_guessOfDistinguisher μ (fun y => y i)
      (fun y r => U.bind fun z => PMF.pure (D.eval fun j =>
        if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
        else if j = i then r else z j))
    have hR1 : (μ.bind fun y => U.bind fun z => PMF.pure (D.eval fun j =>
          if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
          else if j = i then y i else z j)) = (H (i.val + 1)).map D.eval := by
      simp only [H, PMF.map_bind, PMF.map_comp, Function.comp_def, hpad, hsucc]
      rfl
    have hR2 : (μ.bind fun y => (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun r =>
          U.bind fun z => PMF.pure (D.eval fun j =>
            if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
            else if j = i then r else z j)) = (H i.val).map D.eval := by
      simp only [hpad]
      have hcomm : ∀ y : Fin L → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun r =>
            U.bind fun z => PMF.pure (D.eval fun j =>
              if (j : ℕ) < i then y j else Function.update z i r j)) =
          U.map fun z => D.eval fun j => if (j : ℕ) < i then y j else z j := fun y => by
        exact (Cslib.Probability.PMF.bind_uniformOfFintype_update i fun w =>
          PMF.pure (D.eval fun j => if (j : ℕ) < i then y j else w j)).symm
      simp_rw [hcomm]
      simp only [H, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hR1, hR2] at hgd
    have hL_eq : (μ.bind fun y => (PRG.guessOfDistinguisher fun r => U.bind fun z =>
          PMF.pure (D.eval fun j =>
            if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
            else if j = i then r else z j)).map fun g => decide (g = y i)) =
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun r =>
          U.bind fun u =>
            μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i) := by
      have hnp : ∀ y : Fin L → Bool,
          (PRG.guessOfDistinguisher fun r => U.bind fun z =>
            PMF.pure (D.eval fun j =>
              if h : (j : ℕ) < i then finTake i.val i.isLt.le y ⟨j, h⟩
              else if j = i then r else z j)) =
          (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun r =>
            U.map fun u => (D.toNextBitPredictor i r u).eval (finTake i.val i.isLt.le y) := by
        intro y
        have h1 := PRG.nextBitPredictor_pure D.eval i (finTake i.val i.isLt.le y)
        simp only [BitBP.toNextBitPredictor_eval]
        exact h1
      simp_rw [hnp]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm]
      congr 1; funext r
      change (μ.bind fun y => U.bind fun u => PMF.pure (decide ((D.toNextBitPredictor i r u).eval
        (finTake i.val i.isLt.le y) = y i))) = _
      rw [PMF.bind_comm]
      rfl
    rw [hL_eq] at hgd
    have hsum1 : ∑ r : Bool, ∑ u : Fin L → Bool,
        (Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal = 1 := by
      have hu1 : ∑ u : Fin L → Bool, (U u).toReal = 1 := by
        have h := congrArg ENNReal.toReal U.tsum_coe
        rw [tsum_fintype,
          ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
        exact h
      have hr1 : ∑ r : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool r).toReal = 1 := by
        have h := congrArg ENNReal.toReal (Cslib.Probability.PMF.uniformOfFintype Bool).tsum_coe
        rw [tsum_fintype,
          ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
        exact h
      simp_rw [← Finset.mul_sum, hu1, mul_one, hr1]
    have hprob_expand :
        (((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun r =>
          U.bind fun u =>
            μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i)) true).toReal =
        ∑ r : Bool, ∑ u : Fin L → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
            ((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i)) true).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ENNReal.toReal_mul]; ring
    rw [hprob_expand] at hgd
    have hsub : ∑ r : Bool, ∑ u : Fin L → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
            (((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i)) true).toReal - 1 / 2) =
        (∑ r : Bool, ∑ u : Fin L → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
            ((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
              (finTake i.val i.isLt.le y) = y i)) true).toReal) - 1 / 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    linarith
  -- Choose `(i*, r*, u*)` maximizing the absolute prediction gap.
  let Tri := Fin L × Bool × (Fin L → Bool)
  have hTri_ne : (Finset.univ : Finset Tri).Nonempty :=
    ⟨(⟨0, hL⟩, false, fun _ => false), Finset.mem_univ _⟩
  obtain ⟨⟨i_star, r_star, u_star⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun t : Tri =>
      |((μ.map fun y => decide ((D.toNextBitPredictor t.1 t.2.1 t.2.2).eval
        (finTake t.1.val t.1.isLt.le y) = y t.1)) true).toReal - 1 / 2|)
    hTri_ne
  refine ⟨i_star, D.toNextBitPredictor i_star r_star u_star, ?_⟩
  set M := |((μ.map fun y => decide ((D.toNextBitPredictor i_star r_star u_star).eval
    (finTake i_star.val i_star.isLt.le y) = y i_star)) true).toReal - 1 / 2|
  have hper_i : ∀ i : Fin L,
      |((H (i.val + 1)).map D.eval true).toReal - ((H i.val).map D.eval true).toReal| ≤ M := by
    intro i
    rw [hgap_eq i]
    have hsum1 : ∑ r : Bool, ∑ u : Fin L → Bool,
        (Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal = 1 := by
      have hu1 : ∑ u : Fin L → Bool, (U u).toReal = 1 := by
        have h := congrArg ENNReal.toReal U.tsum_coe
        rw [tsum_fintype,
          ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
        exact h
      have hr1 : ∑ r : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool r).toReal = 1 := by
        have h := congrArg ENNReal.toReal (Cslib.Probability.PMF.uniformOfFintype Bool).tsum_coe
        rw [tsum_fintype,
          ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
        exact h
      simp_rw [← Finset.mul_sum, hu1, mul_one, hr1]
    calc |∑ r : Bool, ∑ u : Fin L → Bool,
            ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
              (((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
                (finTake i.val i.isLt.le y) = y i)) true).toReal - 1 / 2)|
        ≤ ∑ r : Bool, |∑ u : Fin L → Bool,
            ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
              (((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
                (finTake i.val i.isLt.le y) = y i)) true).toReal - 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Bool, ∑ u : Fin L → Bool,
            |((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) *
              (((μ.map fun y => decide ((D.toNextBitPredictor i r u).eval
                (finTake i.val i.isLt.le y) = y i)) true).toReal - 1 / 2)| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Bool, ∑ u : Fin L → Bool,
            ((Cslib.Probability.PMF.uniformOfFintype Bool r).toReal * (U u).toReal) * M := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          exact mul_le_mul_of_nonneg_left (hmax (i, r, u) (Finset.mem_univ _))
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = M := by
          simp_rw [← Finset.sum_mul, hsum1, one_mul]
  rw [htele]
  calc |∑ i : Fin L,
          (((H (i.val + 1)).map D.eval true).toReal - ((H i.val).map D.eval true).toReal)|
      ≤ ∑ i : Fin L,
          |((H (i.val + 1)).map D.eval true).toReal - ((H i.val).map D.eval true).toReal| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin L, M := Finset.sum_le_sum fun i _ => hper_i i
    _ = (L : ℝ) * M := by simp

/-- **Lemma 6.10 (`time-space.tex:158-163`)**:
for `ℓ(n) = Θ(log n)`, `0 < ε(n) ≤ 1 / 2`, polynomially bounded `k'(n)` and `q(n)`, and branching
program width `W(n) ≤ 2^{C_W n (log n)^{0.99} / ε(n)}`, `ssrScheme` is unconditionally pseudorandom
against width-`W(n)` branching-program distinguishers receiving `q(n)` codewords. -/
theorem timeSpace_pseudorandom {ℓ k' q W : ℕ → ℕ} (hℓ : ∀ n, ℓ n ≤ n)
    {ε : ℕ → ℝ≥0} (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2) (δ : ℝ)
    {c₁ c₂ C_W : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCW : 0 ≤ C_W)
    (hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, c₁ * Real.log (n : ℝ) ≤ (ℓ n : ℝ))
    (hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c₂ * Real.log (n : ℝ))
    (hk'_poly : Cslib.PolynomiallyBounded k')
    (hq_poly : Cslib.PolynomiallyBounded q)
    (hW_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / (ε n : ℝ))) :
    EnsembleIndistinguishable
      ((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleReal q)
      ((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q)
      (SpaceBoundedBitBPAdmissible (fun n => n + k' n) q W)
      Negligible := by
  intro A ⟨D, hD⟩
  -- Compare each `n` via `bitBP_yao_hybrid_finite` (when `0 < q n * (n + k' n)`) or trivially `0`.
  have hflat_unif : ∀ n,
      ((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n).map flattenCodewords =
        Cslib.Probability.PMF.uniformOfFintype (Fin (q n * (n + k' n)) → Bool) := fun n => by
    have hunif : (ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n =
        Cslib.Probability.PMF.pi fun _ : Fin (q n) =>
          Cslib.Probability.PMF.uniformOfFintype (Fin (n + k' n) → Bool) :=
      ZeroBitSecretKeyPRC.multiSampleUniform_eq_pi _ q n
    rw [hunif, Cslib.Probability.PMF.pi_uniformOfFintype]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (flattenEquiv (q n) (n + k' n))
  have hadv_eq : ∀ n,
      (Game.advantage
        (((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleReal q n).bind (A n))
        (((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n).bind (A n)) : ℝ) =
      |((ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n).map (D n).eval true).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (q n * (n + k' n)) → Bool)).map
          (D n).eval true).toReal| := fun n => by
    simp only [Game.coe_advantage, Game.coe_succProbability]
    have h1 : ((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleReal q n).bind (A n) =
        (ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n).map (D n).eval := by
      let p : PMF (Fin (q n) → Fin (n + k' n) → Bool) :=
        (ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleReal q n
      change p.bind (fun xs => A n xs) = (p.map flattenCodewords).map (D n).eval
      rw [PMF.map_comp]
      exact congrArg p.bind (funext fun xs => hD n xs)
    have h2 : ((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n).bind (A n) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (q n * (n + k' n)) → Bool)).map
          (D n).eval := by
      let p : PMF (Fin (q n) → Fin (n + k' n) → Bool) :=
        (ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n
      have hfu : p.map flattenCodewords =
          Cslib.Probability.PMF.uniformOfFintype (Fin (q n * (n + k' n)) → Bool) := hflat_unif n
      change p.bind (fun xs => A n xs) = _
      rw [← hfu, PMF.map_comp]
      exact congrArg p.bind (funext fun xs => hD n xs)
    rw [h1, h2]
  -- Package the maximizing `(g, bp, pred)` across all `n` (splitting on `0 < q n * (n + k' n)`).
  have hpoint : ∀ n, ∃ (g : ℕ) (_ : g ≤ q n) (bp : LearningBP (Fin n → Bool) g (W n))
      (pred : Fin (W n) → (Fin n → Bool) → Bool),
      (Game.advantage
        (((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleReal q n).bind (A n))
        (((ssrScheme ℓ k' hℓ ε hε_le δ).multiSampleUniform q n).bind (A n)) : ℝ) ≤
      ((q n * (n + k' n) : ℕ) : ℝ) *
        |bpNextBitSuccess bp (sparseParityMatrix (ℓ n) n) (2 * (ε n : ℝ)) pred - 1 / 2| := by
    intro n
    rw [hadv_eq n]
    by_cases hL : 0 < q n * (n + k' n)
    · obtain ⟨i, P, hyao⟩ := bitBP_yao_hybrid_finite hL
        (ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n) (D n)
      obtain ⟨g, hg, bp, pred, hred⟩ :=
        ssr_nextBit_reduction_finite hℓ hε_le δ i P
      exact ⟨g, hg, bp, pred, hyao.trans (mul_le_mul_of_nonneg_left hred (Nat.cast_nonneg _))⟩
    · have hL0 : q n * (n + k' n) = 0 := by omega
      have hsub : Subsingleton (Fin (q n * (n + k' n)) → Bool) := by
        rw [hL0]; infer_instance
      have heq_pmf : ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n =
          Cslib.Probability.PMF.uniformOfFintype (Fin (q n * (n + k' n)) → Bool) := by
        ext x
        have h1 := (ssrMultiWordFlat ℓ k' hℓ ε hε_le δ q n).tsum_coe
        have h2 := (Cslib.Probability.PMF.uniformOfFintype
          (Fin (q n * (n + k' n)) → Bool)).tsum_coe
        rw [tsum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy)] at h1 h2
        exact h1.trans h2.symm
      rw [heq_pmf, sub_self, abs_zero]
      exact ⟨0, Nat.zero_le _, ⟨(D n).init, fun i => Fin.elim0 i⟩, fun _ _ => false, by positivity⟩
  choose g hg_le bp pred hbound using hpoint
  have hg_poly : Cslib.PolynomiallyBounded g := by
    rcases hq_poly with ⟨d, hq_ev⟩
    exact ⟨d, hq_ev.mono fun n hqn => (hg_le n).trans hqn⟩
  have hL_poly : Cslib.PolynomiallyBounded (fun n => q n * (n + k' n)) := by
    have hid : Cslib.PolynomiallyBounded (fun n : ℕ => n) := by fun_prop
    exact hq_poly.mul (hid.add hk'_poly)
  have hnb := sparseLPN_timeSpace_nextBit_unpredictable hc₁ hc₂ hCW hℓ_lo hℓ_hi
    (fun n => by exact_mod_cast hε_pos n) (fun n => by exact_mod_cast hε_le n)
    hg_poly hW_bound bp pred
  have hmul := hnb.polynomiallyBounded_mul hL_poly
  refine isErrorClass_negligible.mono hmul fun n => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (abs_nonneg _)]
  exact hbound n

/-! ### Key-size bound, Theorem 6.9 (`thm: time-space-main-thm`), and Corollary 6.10 -/

/-- Logarithmic key-size upper bound for `ssrScheme`: `log (|S_{ℓ, n}|^{k'}) ≤ k' * ℓ * log n`. -/
theorem ssr_keySize_log_le {n ℓ k' : ℕ} (hn : 1 ≤ n) :
    Real.log (Fintype.card (Fin k' → ↥(hammingSphere ℓ n)) : ℝ) ≤
      (k' : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_coe, card_hammingSphere, Fintype.card_fin]
  have hch_le : n.choose ℓ ≤ n ^ ℓ :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos ℓ)).trans
      (by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n ℓ)
  have hpow_le : (n.choose ℓ) ^ k' ≤ (n ^ ℓ) ^ k' := Nat.pow_le_pow_left hch_le k'
  by_cases h0 : (n.choose ℓ) ^ k' = 0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hn))
  · have hpos : (0 : ℝ) < ((n.choose ℓ) ^ k' : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc Real.log (((n.choose ℓ) ^ k' : ℕ) : ℝ)
        ≤ Real.log (((n ^ ℓ) ^ k' : ℕ) : ℝ) :=
          Real.log_le_log hpos (by exact_mod_cast hpow_le)
      _ = (k' : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) := by
          push_cast
          rw [Real.log_pow, Real.log_pow]; ring

/-- **Theorem 6.9 (`thm: time-space-main-thm`, `time-space.tex:167-180`, repaired for
`0 < δ ≤ 1 / 100`)**: for any constant `0 < δ ≤ 1 / 100`, any constant `p ∈ [0, 1 / 2)`, and any
inverse-polynomially bounded `ε : ℕ → ℝ≥0` (`0 < ε n ≤ 1 / 2`), letting
`k'(n) = ⌈(2 n^{2 δ} / ε(n))²⌉₊`, there exists `c > 0` such that `ssrScheme (min n ⌊c log n⌋₊) k'`
is a zero-bit secret-key PRC with:
1. output length `n + k'(n)`,
2. robustness to `BSC(p)`,
3. soundness (`0 < δ`),
4. key size `O(k'(n) * (log n)²)` (`log |SK n| ≤ c * k'(n) * (log n)²`),
5. unconditional pseudorandomness against every `PolynomiallyBounded`-sample,
   `O(n (log n)^{0.99} / ε(n))`-space branching-program distinguisher. -/
theorem timeSpace_main_theorem {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    {p : ℝ≥0} (hp : (p : ℝ) < 1 / 2)
    {ε : ℕ → ℝ≥0} (hε_pos : ∀ n, 0 < ε n) (hε_le : ∀ n, ε n ≤ 1 / 2)
    (hε_inv_poly : ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop, 1 / (ε n : ℝ) ≤ C * (n : ℝ) ^ d) :
    let k' : ℕ → ℕ := fun n => Nat.ceil ((2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2)
    ∃ c : ℝ, 0 < c ∧
      let ℓ : ℕ → ℕ := fun n => min n ⌊c * Real.log (n : ℝ)⌋₊
      let scheme := ssrScheme ℓ k' (fun _ => min_le_left _ _) ε hε_le δ
      (∀ n, scheme.codeLen n = n + k' n) ∧
      scheme.IsRobust (bscChannel p (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith)) ∧
      scheme.IsSound ∧
      (∀ n, 1 ≤ n →
        Real.log (Fintype.card (Fin (k' n) → ↥(hammingSphere (ℓ n) n)) : ℝ) ≤
          c * (k' n : ℝ) * (Real.log (n : ℝ)) ^ 2) ∧
      (∀ (q W : ℕ → ℕ) (C_W : ℝ), 0 ≤ C_W →
        Cslib.PolynomiallyBounded q →
        (∀ᶠ n : ℕ in Filter.atTop,
          (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / (ε n : ℝ))) →
        EnsembleIndistinguishable (scheme.multiSampleReal q) (scheme.multiSampleUniform q)
          (SpaceBoundedBitBPAdmissible (fun n => n + k' n) q W) Negligible) := by
  intro k'
  have hk'_ge : ∀ᶠ n : ℕ in Filter.atTop, (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 ≤ (k' n : ℝ) :=
    Filter.Eventually.of_forall fun n => Nat.le_ceil _
  obtain ⟨c, hc_pos, hrob⟩ := timeSpace_robust hp hδ0 hε_pos hε_le hk'_ge
  refine ⟨c, hc_pos, ?_⟩
  intro ℓ scheme
  -- Prove `ℓ(n) = Θ(log n)` (`(c / 2) log n ≤ ℓ n ≤ c log n` eventually).
  have hℓ_hi : ∀ᶠ n : ℕ in Filter.atTop, (ℓ n : ℝ) ≤ c * Real.log (n : ℝ) :=
    (Filter.eventually_ge_atTop 1).mono fun n hn1 =>
      (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (mul_nonneg hc_pos.le (Real.log_nonneg (by exact_mod_cast hn1))))
  have hℓ_lo : ∀ᶠ n : ℕ in Filter.atTop, (c / 2) * Real.log (n : ℝ) ≤ (ℓ n : ℝ) := by
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, 2 / c ≤ Real.log (n : ℝ) :=
      hlog_atTop.eventually_ge_atTop _
    have hlog_div : Filter.Tendsto (fun n : ℕ => c * Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have h1 := ((tendsto_const_nhds (x := c)).mul h0).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, Real.rpow_one, mul_div_assoc] using h1
    have hle_n : ∀ᶠ n : ℕ in Filter.atTop, c * Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
      hlog_div.eventually (Iic_mem_nhds (by norm_num))
    refine ((hlog_big.and hle_n).and (Filter.eventually_ge_atTop 2)).mono
      fun n ⟨⟨hbig, hdiv⟩, hn2⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hclog_le_n : c * Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := (div_le_iff₀ hn_pos).mp hdiv; linarith
    have hmin_eq : ℓ n = ⌊c * Real.log (n : ℝ)⌋₊ :=
      min_eq_right (Nat.floor_le_of_le hclog_le_n)
    rw [hmin_eq]
    have hfl := Nat.sub_one_lt_floor (c * Real.log (n : ℝ))
    have h1 : (1 : ℝ) ≤ (c / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hc_pos).mp hbig; linarith
    linarith
  -- Prove `k'` is `PolynomiallyBounded` and `n^δ ≤ k' n` eventually.
  have hk'_poly : Cslib.PolynomiallyBounded k' := by
    rcases hε_inv_poly with ⟨C, d, hC_pos, hε_ev⟩
    refine ⟨2 * d + 3, ?_⟩
    refine (hε_ev.and (Filter.eventually_ge_atTop (max 2 (Nat.ceil (4 * C ^ 2) + 1)))).mono
      fun n ⟨hεn, hnM⟩ => ?_
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnM
    have hnC : ((Nat.ceil (4 * C ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hnM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hε_n : (0 : ℝ) < ε n := by exact_mod_cast hε_pos n
    have hnd_le : (n : ℝ) ^ (2 * δ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (2 * δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hδ1])
        _ = (n : ℝ) := Real.rpow_one _
    have hbase : 2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ) ≤ 2 * C * (n : ℝ) ^ (d + 1) := by
      rw [div_eq_mul_one_div]
      calc 2 * (n : ℝ) ^ (2 * δ) * (1 / (ε n : ℝ))
          ≤ 2 * (n : ℝ) * (C * (n : ℝ) ^ d) :=
            mul_le_mul (by linarith) hεn (by positivity) (by positivity)
        _ = 2 * C * (n : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
    have hsq : (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 ≤
        4 * C ^ 2 * (n : ℝ) ^ (2 * d + 2) := by
      calc _ ≤ (2 * C * (n : ℝ) ^ (d + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase 2
        _ = 4 * C ^ 2 * (n : ℝ) ^ (2 * d + 2) := by
            rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
    have hceil_le : (k' n : ℝ) ≤ (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (2 * d + 2) := one_le_pow₀ hn1
    have hC_ceil : 4 * C ^ 2 ≤ (Nat.ceil (4 * C ^ 2) : ℝ) := Nat.le_ceil _
    have hreal : (k' n : ℝ) ≤ (n : ℝ) ^ (2 * d + 3) := by
      have h1 : (k' n : ℝ) ≤ ((Nat.ceil (4 * C ^ 2) + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * d + 2) := by
        push_cast
        nlinarith [sq_nonneg C]
      calc (k' n : ℝ) ≤ ((Nat.ceil (4 * C ^ 2) + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * d + 2) := h1
        _ ≤ (n : ℝ) * (n : ℝ) ^ (2 * d + 2) :=
            mul_le_mul_of_nonneg_right hnC (by positivity)
        _ = (n : ℝ) ^ (2 * d + 3) := by rw [← pow_succ']
    exact_mod_cast hreal
  have hk'_lo : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ δ ≤ (k' n : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn1 => ?_
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hε_n : (0 : ℝ) < ε n := by exact_mod_cast hε_pos n
    have hε_half : (ε n : ℝ) ≤ 1 / 2 := by exact_mod_cast hε_le n
    have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1r hδ0.le
    have hnd_le : (n : ℝ) ^ δ ≤ (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 := by
      have h1 : (n : ℝ) ^ δ ≤ 2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ) := by
        have h2d : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (2 * δ) :=
          Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
        rw [le_div_iff₀ hε_n]; nlinarith
      nlinarith
    exact hnd_le.trans (Nat.le_ceil _)
  refine ⟨fun _ => rfl, hrob,
    timeSpace_sound (fun _ => min_le_left _ _) hε_le hδ0 (by positivity) hc_pos hℓ_lo hℓ_hi
      hk'_poly hk'_lo,
    fun n hn1 => ?_, fun q W C_W hCW hq_poly hW_bound => ?_⟩
  · have hkey := ssr_keySize_log_le (ℓ := ℓ n) (k' := k' n) hn1
    have hℓ_le : (ℓ n : ℝ) ≤ c * Real.log (n : ℝ) :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (mul_nonneg hc_pos.le (Real.log_nonneg (by exact_mod_cast hn1))))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    calc Real.log (Fintype.card (Fin (k' n) → ↥(hammingSphere (ℓ n) n)) : ℝ)
        ≤ (k' n : ℝ) * (ℓ n : ℝ) * Real.log (n : ℝ) := hkey
      _ ≤ (k' n : ℝ) * (c * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le (Nat.cast_nonneg _)) hlog_nn
      _ = c * (k' n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
  · exact timeSpace_pseudorandom (fun _ => min_le_left _ _) hε_pos hε_le δ
      (by positivity) hc_pos hCW hℓ_lo hℓ_hi hk'_poly hq_poly hW_bound

/-- Noise parameter `ε(n) = min (1 / 2) (max (1 / (n + 2)) (log n * n^{-1/2 + 2 δ}))` used in
Corollary 6.10 (`cor: time-space-main-thm`, `time-space.tex:198`), equaling
`log n * n^{-1/2 + 2 δ}` for all sufficiently large `n` while satisfying `0 < ε n ≤ 1 / 2` for all
`n : ℕ`. -/
@[expose]
noncomputable def timeSpaceCorEps (δ : ℝ) (n : ℕ) : ℝ≥0 :=
  min (1 / 2 : ℝ≥0) (Real.toNNReal (max (1 / ((n : ℝ) + 2))
    (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ))))

/-- **Corollary 6.10 (`cor: time-space-main-thm`, `time-space.tex:183-199`, repaired for
`0 < δ ≤ 1 / 100`)**: instantiating Theorem 6.9 with `ε(n) = log(n) * n^{-1/2 + 2 δ}` yields a
zero-bit secret-key PRC with:
1. output length `O(n)` (`codeLen n ≤ 6 n` eventually),
2. robustness to `BSC(p)` for any constant `p < 1 / 2`,
3. soundness (`0 < δ`),
4. key size `O(n)` (`log |SK n| ≤ 5 c n` eventually),
5. unconditional pseudorandomness against every `PolynomiallyBounded`-sample,
   `O(n^{1.5 - 2 δ} / (log n)^{0.01})`-space branching-program distinguisher. -/
theorem timeSpace_main_corollary {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    {p : ℝ≥0} (hp : (p : ℝ) < 1 / 2) :
    let ε := timeSpaceCorEps δ
    let hε_le : ∀ n, ε n ≤ 1 / 2 := fun _ => min_le_left _ _
    let k' : ℕ → ℕ := fun n => Nat.ceil ((2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2)
    ∃ c : ℝ, 0 < c ∧
      let ℓ : ℕ → ℕ := fun n => min n ⌊c * Real.log (n : ℝ)⌋₊
      let scheme := ssrScheme ℓ k' (fun _ => min_le_left _ _) ε hε_le δ
      (∀ᶠ n : ℕ in Filter.atTop, (scheme.codeLen n : ℝ) ≤ 6 * (n : ℝ)) ∧
      scheme.IsRobust (bscChannel p (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith)) ∧
      scheme.IsSound ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        Real.log (Fintype.card (Fin (k' n) → ↥(hammingSphere (ℓ n) n)) : ℝ) ≤
          5 * c * (n : ℝ)) ∧
      (∀ (q W : ℕ → ℕ) (C_W : ℝ), 0 ≤ C_W →
        Cslib.PolynomiallyBounded q →
        (∀ᶠ n : ℕ in Filter.atTop,
          (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) /
            (Real.log (n : ℝ)) ^ (0.01 : ℝ))) →
        EnsembleIndistinguishable (scheme.multiSampleReal q) (scheme.multiSampleUniform q)
          (SpaceBoundedBitBPAdmissible (fun n => n + k' n) q W) Negligible) := by
  intro ε hε_le k'
  have hε_pos : ∀ n, 0 < ε n := fun n => by
    dsimp only [ε, timeSpaceCorEps]
    refine lt_min (by norm_num) ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, Real.coe_toNNReal _ (le_trans (by positivity)
      (le_max_left _ _))]
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) (le_max_left _ _)
  -- Eventually `ε n = log n * n^(-1/2 + 2 δ)`.
  have hε_ev_eq : ∀ᶠ n : ℕ in Filter.atTop,
      (ε n : ℝ) = Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) := by
    have hα : 0 < (1 / 2 : ℝ) - 2 * δ := by linarith
    have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 / 2 : ℝ) - 2 * δ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (n : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) ≤ 1 / 2 :=
      (h0.comp tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by norm_num))
    have hlog_ge1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    refine ((hsmall.and hlog_ge1).and (Filter.eventually_ge_atTop 4)).mono
      fun n ⟨⟨hsm, hlg⟩, hn4⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hrpow_eq : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) =
        Real.log (n : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
      rw [show -(1 / 2 : ℝ) + 2 * δ = -((1 / 2 : ℝ) - 2 * δ) by ring,
        Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
    have hle_half : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) ≤ 1 / 2 := by
      rwa [hrpow_eq]
    have hge_inv : 1 / ((n : ℝ) + 2) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) := by
      rw [hrpow_eq]
      have hpow_le : (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) ≤ (n : ℝ) + 2 := by
        have h1 : (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
        rw [Real.rpow_one] at h1; linarith
      calc 1 / ((n : ℝ) + 2) ≤ 1 / (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hpow_le
        _ ≤ Real.log (n : ℝ) / (n : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) :=
            div_le_div_of_nonneg_right hlg (Real.rpow_pos_of_pos hn_pos _).le
    have hmax : max (1 / ((n : ℝ) + 2)) (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) =
        Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) := max_eq_right hge_inv
    dsimp only [ε, timeSpaceCorEps]
    rw [NNReal.coe_min, hmax, Real.coe_toNNReal _ (by positivity)]
    exact min_eq_right (by simpa using hle_half)
  have hε_inv_poly : ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop, 1 / (ε n : ℝ) ≤ C * (n : ℝ) ^ d := by
    refine ⟨3, 1, by norm_num, (Filter.eventually_ge_atTop 1).mono fun n hn1 => ?_⟩
    have hge : 1 / ((n : ℝ) + 2) ≤ (ε n : ℝ) := by
      dsimp only [ε, timeSpaceCorEps]
      rw [NNReal.coe_min, Real.coe_toNNReal _ (le_trans (by positivity) (le_max_left _ _))]
      have h1 : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ n by positivity])
      exact le_min (by simpa using h1) (le_max_left _ _)
    have h1 : 1 / (ε n : ℝ) ≤ (n : ℝ) + 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hε_pos n)]
      have h2 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
      have h3 : ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) = 1 := by field_simp
      linarith
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [pow_one]; linarith
  obtain ⟨c, hc_pos, hlen, hrob, hsnd, hkey, hpr⟩ :=
    timeSpace_main_theorem hδ0 hδ1 hp hε_pos hε_le hε_inv_poly
  refine ⟨c, hc_pos, ?_⟩
  intro ℓ scheme
  -- Bound `k' n ≤ 4 * n / (log n)^2 + 1` eventually.
  have hk'_ub : ∀ᶠ n : ℕ in Filter.atTop,
      (k' n : ℝ) ≤ 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + 1 := by
    refine (hε_ev_eq.and (Filter.eventually_ge_atTop 3)).mono fun n ⟨hεn, hn3⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hsq_eq : (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2 =
        4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [hεn]
      have hpow : (n : ℝ) ^ (2 * δ) / (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      have hdiv : 2 * (n : ℝ) ^ (2 * δ) / (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) =
          2 * (n : ℝ) ^ (1 / 2 : ℝ) / Real.log (n : ℝ) := by
        rw [← hpow]; ring
      rw [hdiv, div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
      norm_num
    have hceil := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2)).le
    dsimp only [k']; linarith
  have hlog2_div_n : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simpa [Function.comp_def] using h0.comp tendsto_natCast_atTop_atTop
  have hlog2_le_n : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    refine ((hlog2_div_n.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (Filter.eventually_ge_atTop 1)).mono fun n ⟨h1, hn1⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have := (div_le_iff₀ hn_pos).mp h1; linarith
  have hlog_ge1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine ⟨?_, hrob, hsnd, ?_, ?_⟩
  · refine ((hk'_ub.and hlog_ge1).and (Filter.eventually_ge_atTop 1)).mono
      fun n ⟨⟨hku, hlg⟩, hn1⟩ => ?_
    rw [hlen n]; push_cast
    have hlog_sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hdiv_le : 4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) :=
      div_le_self (by positivity) hlog_sq
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  · refine ((hk'_ub.and hlog2_le_n).and (Filter.eventually_ge_atTop 3)).mono
      fun n ⟨⟨hku, hl2n⟩, hn3⟩ => ?_
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h1 := hkey n (by omega)
    have h2 : (k' n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 5 * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hku (sq_nonneg (Real.log (n : ℝ)))
      have hsimp : (4 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + 1) * (Real.log (n : ℝ)) ^ 2 =
          4 * (n : ℝ) + (Real.log (n : ℝ)) ^ 2 := by field_simp
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc_pos.le
    linarith
  · intro q W C_W hCW hq_poly hW_bound
    refine hpr q W C_W hCW hq_poly ?_
    refine ((hW_bound.and hε_ev_eq).and (Filter.eventually_ge_atTop 3)).mono
      fun n ⟨⟨hWn, hεn⟩, hn3⟩ => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hexp_eq : C_W * (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ) =
        C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) / (ε n : ℝ) := by
      rw [hεn]
      have hn_eq : (n : ℝ) / (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) =
          (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) := by
        calc (n : ℝ) / (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)
            = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 - (-(1 / 2 : ℝ) + 2 * δ)) := (Real.rpow_sub hn_pos _ _).symm
          _ = (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) := by congr 1; ring
      have hlog_eq : (Real.log (n : ℝ)) ^ (0.99 : ℝ) / Real.log (n : ℝ) =
          1 / (Real.log (n : ℝ)) ^ (0.01 : ℝ) := by
        calc (Real.log (n : ℝ)) ^ (0.99 : ℝ) / Real.log (n : ℝ)
            = (Real.log (n : ℝ)) ^ (0.99 : ℝ) / (Real.log (n : ℝ)) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (Real.log (n : ℝ)) ^ (0.99 - 1 : ℝ) := (Real.rpow_sub hlog_pos _ _).symm
          _ = (Real.log (n : ℝ)) ^ (-(0.01 : ℝ)) := by norm_num
          _ = 1 / (Real.log (n : ℝ)) ^ (0.01 : ℝ) := by rw [Real.rpow_neg hlog_pos.le, one_div]
      calc C_W * (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) / (Real.log (n : ℝ)) ^ (0.01 : ℝ)
          = C_W * ((n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ)) * (1 / (Real.log (n : ℝ)) ^ (0.01 : ℝ)) := by
            ring
        _ = C_W * ((n : ℝ) / (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) *
              ((Real.log (n : ℝ)) ^ (0.99 : ℝ) / Real.log (n : ℝ)) := by rw [hn_eq, hlog_eq]
        _ = C_W * (n : ℝ) * (Real.log (n : ℝ)) ^ (0.99 : ℝ) /
              (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) := by ring
    rwa [hexp_eq] at hWn

/-! ### Non-vacuity witness for Section 6 (`timeSpace_main_corollary` at `p = 1/4, δ = 1/200`) -/

/-- Concrete non-degenerate instantiation of `timeSpace_main_corollary` at `p = 1 / 4` and
`δ = 1 / 200`: gives an explicit unconditional `O(n)`-length, `O(n)`-key-size zero-bit secret-key
PRC robust to `BSC(1/4)`, sound, and pseudorandom against `O(n^{1.49} / (log n)^{0.01})`-space
branching programs. -/
theorem timeSpace_nonvacuous_witness :
    let δ : ℝ := 1 / 200
    let ε := timeSpaceCorEps δ
    let hε_le : ∀ n, ε n ≤ 1 / 2 := fun _ => min_le_left _ _
    let k' : ℕ → ℕ := fun n => Nat.ceil ((2 * (n : ℝ) ^ (2 * δ) / (ε n : ℝ)) ^ 2)
    ∃ c : ℝ, 0 < c ∧
      let ℓ : ℕ → ℕ := fun n => min n ⌊c * Real.log (n : ℝ)⌋₊
      let scheme := ssrScheme ℓ k' (fun _ => min_le_left _ _) ε hε_le δ
      (∀ᶠ n : ℕ in Filter.atTop, (scheme.codeLen n : ℝ) ≤ 6 * (n : ℝ)) ∧
      scheme.IsRobust (bscChannel (1 / 4 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num)) ∧
      scheme.IsSound ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        Real.log (Fintype.card (Fin (k' n) → ↥(hammingSphere (ℓ n) n)) : ℝ) ≤
          5 * c * (n : ℝ)) ∧
      (∀ (q W : ℕ → ℕ) (C_W : ℝ), 0 ≤ C_W →
        Cslib.PolynomiallyBounded q →
        (∀ᶠ n : ℕ in Filter.atTop,
          (W n : ℝ) ≤ (2 : ℝ) ^ (C_W * (n : ℝ) ^ ((3 / 2 : ℝ) - 2 * δ) /
            (Real.log (n : ℝ)) ^ (0.01 : ℝ))) →
        EnsembleIndistinguishable (scheme.multiSampleReal q) (scheme.multiSampleUniform q)
          (SpaceBoundedBitBPAdmissible (fun n => n + k' n) q W) Negligible) :=
  timeSpace_main_corollary (δ := 1 / 200) (by norm_num) (by norm_num)
    (p := (1 / 4 : ℝ≥0)) (by norm_num)

end Papers.arxiv_2409_07580
