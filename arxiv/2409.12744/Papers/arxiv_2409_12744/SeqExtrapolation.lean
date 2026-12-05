module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12744.NextBitExtrapolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm


/-!
# Sequential Conditional Sampler Construction
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 3: Conditional Sampling Extrapolation (`t:extrapolation`,
  `sec_preliminaries.tex:71`) -/

/-- Exact conditional distribution `D(· | y)` of the first coordinate given `y` (falling back to
uniform `n`-bit strings outside the marginal support). -/
@[expose] noncomputable def pairCondDist (D : PMF (List Bool × List Bool)) (y : List Bool)
    (n : ℕ) : PMF (List Bool) := by
  classical
  exact if hy : ∃ a ∈ ({xy : List Bool × List Bool | xy.2 = y} : Set _), a ∈ D.support then
    (D.filter {xy | xy.2 = y} hy).map Prod.fst
  else BitString.uniformList n

theorem pairCondDist_apply_toReal {D : PMF (List Bool × List Bool)} {y : List Bool} {n : ℕ}
    (hy : y ∈ (D.map Prod.snd).support) (x : List Bool) :
    (pairCondDist D y n x).toReal = pairCondProb D x y := by
  have hex : ∃ a ∈ ({xy : List Bool × List Bool | xy.2 = y} : Set _), a ∈ D.support := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨xy, h1, h2⟩
    exact ⟨xy, h2, h1⟩
  unfold pairCondDist
  rw [dite_eq_left hex, PMF.map_apply]
  have hfilter : (D.filter ({xy : List Bool × List Bool | xy.2 = y}) hex (x, y)).toReal =
      pairCondProb D x y := by
    rw [PMF.filter_apply_toReal]
    simp only [Set.mem_ofPred_eq, ↓reduceIte]
    have hmeas : (D.toOuterMeasure {xy : List Bool × List Bool | xy.2 = y}).toReal =
        ((D.map Prod.snd) y).toReal := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun a => by
          by_cases h : a ∈ ({xy : List Bool × List Bool | xy.2 = y} : Set _) <;>
            simp [Set.indicator, h, PMF.apply_ne_top]),
        PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
      refine tsum_congr fun ab => ?_
      by_cases h2 : ab.2 = y
      · simp [Set.indicator, h2]
      · simp [Set.indicator, h2, Ne.symm h2]
    rw [hmeas]
    rfl
  rw [← hfilter]
  refine congrArg ENNReal.toReal ?_
  by_cases hmem : (x, y) ∈ (D.filter ({xy : List Bool × List Bool | xy.2 = y}) hex).support
  · rw [tsum_eq_single (x, y)]
    · simp
    · intro ab hab
      by_cases h1 : x = ab.1
      · by_cases h2 : ab.2 = y
        · exact absurd (Prod.ext h1.symm h2) hab
        · have hf : D.filter ({xy : List Bool × List Bool | xy.2 = y}) hex ab = 0 := by
            rw [PMF.apply_eq_zero_iff]
            intro hsub
            rw [PMF.mem_support_filter_iff] at hsub
            exact h2 hsub.1
          simp [hf]
      · simp [h1]
  · have hzero : D.filter ({xy : List Bool × List Bool | xy.2 = y}) hex (x, y) = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hmem
    rw [hzero]
    refine tsum_eq_zero_iff.mpr fun ab => ?_
    by_cases h1 : x = ab.1
    · by_cases h2 : ab.2 = y
      · have hab : ab = (x, y) := Prod.ext h1.symm h2
        rw [hab, hzero]
        simp
      · have hf : D.filter ({xy : List Bool × List Bool | xy.2 = y}) hex ab = 0 := by
          rw [PMF.apply_eq_zero_iff]
          intro hsub
          rw [PMF.mem_support_filter_iff] at hsub
          exact h2 hsub.1
        simp [hf]
    · simp [h1]

theorem mem_support_pairCondDist_of_mem_snd {D : PMF (List Bool × List Bool)} {y : List Bool}
    {n : ℕ} (hy : y ∈ (D.map Prod.snd).support) {x : List Bool}
    (hx : x ∈ (pairCondDist D y n).support) :
    ∃ ab ∈ D.support, ab.2 = y ∧ ab.1 = x := by
  have hex : ∃ a ∈ ({xy : List Bool × List Bool | xy.2 = y} : Set _), a ∈ D.support := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨xy, h1, h2⟩
    exact ⟨xy, h2, h1⟩
  unfold pairCondDist at hx
  rw [dite_eq_left hex, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨ab, hab, rfl⟩
  rw [PMF.mem_support_filter_iff] at hab
  exact ⟨ab, hab.2, hab.1, rfl⟩

/-- Sequential conditional sampler: generates `k` bits autoregressively given condition `y` and
parameter `M` using a next-bit sampler `ExtBit`. -/
noncomputable def seqExt (ExtBit : List Bool × ℕ → ProbComp Bool)
    (y : List Bool) (M : ℕ) : ℕ → List Bool → ProbComp (List Bool)
  | 0, acc => pure acc
  | k + 1, acc => do
    let b ← ExtBit (y ++ acc, M)
    seqExt ExtBit y M k (acc ++ [b])

private lemma eval_seqExt_succ (ExtBit : List Bool × ℕ → ProbComp Bool)
    (y : List Bool) (M k : ℕ) :
    ProbComp.eval (seqExt ExtBit y M (k + 1) []) =
      (ProbComp.eval (seqExt ExtBit y M k [])).bind fun acc =>
        (ProbComp.eval (ExtBit (y ++ acc, M))).map fun b => acc ++ [b] := by
  suffices hgen : ∀ (k : ℕ) (acc : List Bool),
      ProbComp.eval (seqExt ExtBit y M (k + 1) acc) =
        (ProbComp.eval (seqExt ExtBit y M k acc)).bind fun acc' =>
          (ProbComp.eval (ExtBit (y ++ acc', M))).map fun b => acc' ++ [b] from hgen k []
  intro k
  induction k with
  | zero =>
    intro acc
    dsimp only [seqExt]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rfl
  | succ k ih =>
    intro acc
    change (do let a ← ExtBit (y ++ acc, M); seqExt ExtBit y M (k + 1) (acc ++ [a])).eval =
      (do let a ← ExtBit (y ++ acc, M); seqExt ExtBit y M k (acc ++ [a])).eval.bind fun acc' =>
        (ExtBit (y ++ acc', M)).eval.map fun b => acc' ++ [b]
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ih (acc ++ [a])

lemma isPPTOn_seqExt {α : Type} {input : α ↪ List Bool}
    {ExtBit : List Bool × ℕ → ProbComp Bool}
    (hExtBit : IsPPTOn (encPair encBits encUnary) encBool ExtBit)
    {yFn : α → List Bool} {kFn mFn : α → ℕ}
    (hy : ComputableInPolyTime yFn input encBits)
    (hk : ComputableInPolyTime kFn input encUnary)
    (hm : ComputableInPolyTime mFn input encUnary)
    (hk_le : ∀ a, kFn a ≤ (input a).length + (yFn a).length) :
    IsPPTOn input encBits (fun a => seqExt ExtBit (yFn a) (mFn a) (kFn a) []) := by
  obtain ⟨cB, dB, evalB, hevalB, _, hlawB⟩ := hExtBit.exists_total_seeded_evaluator
  let rowW : α → ℕ := fun a => cB * (2 * ((yFn a).length + kFn a) + 2 * mFn a + 3) ^ dB
  have hrowW : ComputableInPolyTime rowW input encUnary := by
    have hlenY : ComputableInPolyTime (fun a => (yFn a).length) input encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hy
    dsimp only [rowW]
    fun_prop
  have htot : ComputableInPolyTime (fun a => kFn a * rowW a) input encUnary :=
    ComputableInPolyTime.unary_mul.comp (hk.prod hrowW)
  let seededOut : α × List Bool → List Bool := fun (a, coins) =>
    (List.range (kFn a)).foldl
      (fun acc d => acc ++ [evalB (yFn a ++ acc, mFn a) (BitString.listRow (rowW a) d coins)])
      []
  have hseededOut : ComputableInPolyTime seededOut (encPair input encBits) encBits := by
    let encIn := encPair input encBits
    have hfa : ComputableInPolyTime (fun q : α × List Bool => q.1) encIn input :=
      ComputableInPolyTime.fst input encBits
    have hfc : ComputableInPolyTime (fun q : α × List Bool => q.2) encIn encBits :=
      ComputableInPolyTime.snd input encBits
    have hrange : ComputableInPolyTime (fun q : α × List Bool => List.range (kFn q.1))
        encIn (encList encUnary) :=
      ComputableInPolyTime.range.comp (hk.comp hfa)
    have hinit : ComputableInPolyTime (fun _ : α × List Bool => ([] : List Bool))
        encIn encBits :=
      ComputableInPolyTime.const []
    let encStep := encPair (encPair encIn encBits) encUnary
    have hq_a : ComputableInPolyTime (fun r : ((α × List Bool) × List Bool) × ℕ => r.1.1.1)
        encStep input := by fun_prop
    have hq_c : ComputableInPolyTime (fun r : ((α × List Bool) × List Bool) × ℕ => r.1.1.2)
        encStep encBits := by fun_prop
    have hq_acc : ComputableInPolyTime (fun r : ((α × List Bool) × List Bool) × ℕ => r.1.2)
        encStep encBits := by fun_prop
    have hq_d : ComputableInPolyTime (fun r : ((α × List Bool) × List Bool) × ℕ => r.2)
        encStep encUnary := by fun_prop
    have hrow_step : ComputableInPolyTime
        (fun r : ((α × List Bool) × List Bool) × ℕ =>
          BitString.listRow (rowW r.1.1.1) r.2 r.1.1.2) encStep encBits :=
      computableInPolyTime_listRow.comp (((hrowW.comp hq_a).prod hq_d).prod hq_c)
    have harg_step : ComputableInPolyTime
        (fun r : ((α × List Bool) × List Bool) × ℕ =>
          (yFn r.1.1.1 ++ r.1.2, mFn r.1.1.1)) encStep (encPair encBits encUnary) :=
      (ComputableInPolyTime.bitsAppend (hy.comp hq_a) hq_acc).prod (hm.comp hq_a)
    have hbit_step : ComputableInPolyTime
        (fun r : ((α × List Bool) × List Bool) × ℕ =>
          evalB (yFn r.1.1.1 ++ r.1.2, mFn r.1.1.1) (BitString.listRow (rowW r.1.1.1) r.2 r.1.1.2))
        encStep encBool :=
      hevalB.comp (harg_step.prod hrow_step)
    have hstep : ComputableInPolyTime
        (fun r : ((α × List Bool) × List Bool) × ℕ =>
          r.1.2 ++ [evalB (yFn r.1.1.1 ++ r.1.2, mFn r.1.1.1)
            (BitString.listRow (rowW r.1.1.1) r.2 r.1.1.2)])
        encStep encBits := by
      have hsing : ComputableInPolyTime
          (fun r : ((α × List Bool) × List Bool) × ℕ =>
            [evalB (yFn r.1.1.1 ++ r.1.2, mFn r.1.1.1)
              (BitString.listRow (rowW r.1.1.1) r.2 r.1.1.2)])
          encStep encBits :=
        (ComputableInPolyTime.of_finite (fun b : Bool => ([b] : List Bool))
          (encIn := encBool) (encOut := encBits)).comp hbit_step
      exact ComputableInPolyTime.bitsAppend hq_acc hsing
    obtain ⟨cy, dy, hcy⟩ := hy.polyBounded_length.exists_le
    let growth : α × List Bool → ℕ := fun q =>
      (input q.1).length + cy * ((input q.1).length + 1) ^ dy
    have hpoly : PolyBounded (fun q : α × List Bool => (encIn q).length) growth := by
      refine PolyBounded.of_forall_le (1 + cy) (dy + 1) fun q => ?_
      have hlen1 : (input q.1).length ≤ (encIn q).length := by
        simp only [encIn, encPair_apply, List.length_append, length_frame]; omega
      have hp1 : ((input q.1).length + 1) ^ dy ≤ ((encIn q).length + 1) ^ (dy + 1) :=
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen1 1) dy).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      have h1_le : (input q.1).length ≤ ((encIn q).length + 1) ^ (dy + 1) :=
        (Nat.le_succ_of_le hlen1).trans (Nat.le_self_pow (by omega) _)
      dsimp only [growth]
      nlinarith
    have hfold_step : ∀ q (acc : List Bool) d,
        acc.length ≤ d → d ∈ List.range (kFn q.1) →
        (encBits (acc ++ [evalB (yFn q.1 ++ acc, mFn q.1)
          (BitString.listRow (rowW q.1) d q.2)])).length ≤ growth q := by
      intro q acc d hacc_d hd
      have hdk : d < kFn q.1 := List.mem_range.mp hd
      have hk_bd := hk_le q.1
      have hy_bd := hcy q.1
      simp only [encBits_apply] at hy_bd ⊢
      rw [List.length_append, List.length_singleton]
      dsimp only [growth]
      omega
    -- Use step bound `(acc.length ≤ growth q)` by checking index along `List.range`!
    -- Simpler: use `trunc : List.take (kFn q.1)` wait — `acc` always has length `< kFn q.1`!
    -- Wait: `foldlWithInput_of_bounded_growth` requires invariant `∀ state, ∀ d ∈ list,
    -- (encBits state).length ≤ growth q → (encBits (step state d)).length ≤ growth q`?
    -- Wait: in `acc ++ [b]`, if `acc.length ≤ kFn q.1`, then `acc.length + 1` could be `kFn + 1`!
    -- Even easier: compute `step` as `(acc ++ [b]).take (kFn q.1)`!
    -- For any `d < kFn q.1`, starting from `[]`, `acc.length` is NEVER truncated (`acc.length = d <
    -- kFn`)!
    -- AND `(encBits ((acc ++ [b]).take (kFn q.1))).length ≤ kFn q.1 ≤ growth q` holds
    -- UNCONDITIONALLY!
    let stepClip : (α × List Bool) → List Bool → ℕ → List Bool := fun q acc d =>
      (acc ++ [evalB (yFn q.1 ++ acc, mFn q.1) (BitString.listRow (rowW q.1) d q.2)]).take (kFn q.1)
    have hstepClip : ComputableInPolyTime
        (fun r : ((α × List Bool) × List Bool) × ℕ => stepClip r.1.1 r.1.2 r.2)
        encStep encBits :=
      ComputableInPolyTime.bitsTakeWithInput hstep (hk.comp hq_a)
    have hfoldClip : ComputableInPolyTime
        (fun q : α × List Bool => (List.range (kFn q.1)).foldl (stepClip q) [])
        encIn encBits := by
      refine ComputableInPolyTime.foldlWithInput_of_bounded_growth hinit
        ⟨hrange, hstepClip, inferInstance, inferInstance⟩ ⟨hpoly, fun q acc d _ => ?_⟩
      simp only [stepClip, encBits_apply]
      have htk : ((acc ++ [evalB (yFn q.1 ++ acc, mFn q.1)
          (BitString.listRow (rowW q.1) d q.2)]).take (kFn q.1)).length ≤ kFn q.1 :=
        List.length_take_le _ _
      have hk_bd := hk_le q.1
      have hy_bd := hcy q.1
      simp only [encBits_apply] at hy_bd
      dsimp only [growth]
      omega
    have hfold_eq : ∀ q : α × List Bool,
        seededOut q = (List.range (kFn q.1)).foldl (stepClip q) [] := fun q => by
      have hgen : ∀ m : ℕ, m ≤ kFn q.1 →
          (List.range m).foldl (fun acc d =>
            acc ++ [evalB (yFn q.1 ++ acc, mFn q.1) (BitString.listRow (rowW q.1) d q.2)]) [] =
          (List.range m).foldl (stepClip q) [] ∧
          ((List.range m).foldl (stepClip q) []).length = m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          obtain ⟨hl, hr⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.foldl_cons, List.foldl_nil, hl]
          have hlen1 : (((List.range m).foldl (stepClip q) []) ++
              [evalB (yFn q.1 ++ (List.range m).foldl (stepClip q) [], mFn q.1)
                (BitString.listRow (rowW q.1) m q.2)]).length = m + 1 := by
            rw [List.length_append, List.length_singleton, hr]
          have hclip : stepClip q ((List.range m).foldl (stepClip q) []) m =
              ((List.range m).foldl (stepClip q) []) ++
                [evalB (yFn q.1 ++ (List.range m).foldl (stepClip q) [], mFn q.1)
                  (BitString.listRow (rowW q.1) m q.2)] := by
            dsimp only [stepClip]
            exact List.take_of_length_le (by rw [hlen1]; exact hm)
          rw [hclip, hlen1]
          exact ⟨rfl, rfl⟩
      exact (hgen (kFn q.1) le_rfl).1
    refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ hfoldClip
    funext q; exact (hfold_eq q).symm
  refine (IsPPTOn.of_seeded htot hseededOut).congr fun a => ?_
  have heval_eq : ∀ k ≤ kFn a,
      ProbComp.eval (seqExt ExtBit (yFn a) (mFn a) k []) =
        (BitString.uniformList (k * rowW a)).map fun coins =>
          (List.range k).foldl
            (fun acc d =>
              acc ++ [evalB (yFn a ++ acc, mFn a) (BitString.listRow (rowW a) d coins)]) [] := by
    intro k hk_kfn
    induction k with
    | zero =>
      simp only [seqExt, ProbComp.eval_pure, List.range_zero, List.foldl_nil, zero_mul,
        BitString.uniformList_zero, PMF.pure_map]
    | succ k ih =>
      have hk_le' : k ≤ kFn a := by omega
      rw [eval_seqExt_succ, ih hk_le', PMF.bind_map]
      have hsplit : (k + 1) * rowW a = k * rowW a + rowW a := by ring
      rw [hsplit, BitString.uniformList_add, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun coinsK hcoinsK => ?_
      have hlenK := BitString.length_of_mem_support_uniformList hcoinsK
      let acc := (List.range k).foldl
        (fun acc d =>
          acc ++ [evalB (yFn a ++ acc, mFn a) (BitString.listRow (rowW a) d coinsK)]) []
      have hacc_len : acc.length ≤ k := by
        have hlen_fold : ∀ m (l : List Bool),
            ((List.range m).foldl (fun acc d => acc ++ [evalB (yFn a ++ acc, mFn a)
              (BitString.listRow (rowW a) d coinsK)]) l).length = l.length + m := by
          intro m
          induction m with
          | zero => intro l; simp
          | succ m ihm =>
            intro l
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.length_append, List.length_singleton, ihm]
            rfl
        simpa [acc] using (hlen_fold k []).le
      have hbudget : cB * ((encPair encBits encUnary (yFn a ++ acc, mFn a)).length + 1) ^ dB ≤
          rowW a := by
        have hlen : (encPair encBits encUnary (yFn a ++ acc, mFn a)).length + 1 ≤
            2 * ((yFn a).length + kFn a) + 2 * mFn a + 3 := by
          simp [encPair_apply, encBits_apply, encUnary_apply]; omega
        exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlen dB)
      dsimp only [Function.comp_def]
      rw [hlawB (yFn a ++ acc, mFn a) (rowW a) hbudget, PMF.map_comp, PMF.map_comp]
      refine Probability.PMF.map_congr_on_support _ _ _ fun coins1 hcoins1 => ?_
      have hlen1 := BitString.length_of_mem_support_uniformList hcoins1
      dsimp only [Function.comp_apply]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfold_pref : ∀ m ≤ k,
          (List.range m).foldl (fun acc' d =>
            acc' ++ [evalB (yFn a ++ acc', mFn a)
              (BitString.listRow (rowW a) d (coinsK ++ coins1))]) [] =
          (List.range m).foldl (fun acc' d =>
            acc' ++ [evalB (yFn a ++ acc', mFn a)
              (BitString.listRow (rowW a) d coinsK)]) [] := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.foldl_cons, List.foldl_nil, ihm (by omega)]
          have hrow_eq : BitString.listRow (rowW a) m (coinsK ++ coins1) =
              BitString.listRow (rowW a) m coinsK := by
            dsimp only [BitString.listRow]
            have hm_le : m * rowW a + rowW a ≤ coinsK.length := by
              rw [← Nat.succ_mul, hlenK]; exact Nat.mul_le_mul_right _ hm
            have h1 : (coinsK ++ coins1).drop (m * rowW a) =
                coinsK.drop (m * rowW a) ++ coins1 := List.drop_append_of_le_length (by omega)
            have hle_drop : rowW a ≤ (coinsK.drop (m * rowW a)).length := by
              rw [List.length_drop]; omega
            have hle_app : rowW a ≤ (coinsK.drop (m * rowW a) ++ coins1).length := by
              rw [List.length_append]; omega
            rw [h1, List.take_append_of_le_length hle_app,
              List.take_append_of_le_length hle_drop,
              List.take_append_of_le_length hle_drop]
          rw [hrow_eq]
      have hrow_k : BitString.listRow (rowW a) k (coinsK ++ coins1) = coins1 := by
        dsimp only [BitString.listRow]
        rw [List.drop_left' hlenK, List.take_left' hlen1]
      rw [hfold_pref k le_rfl, hrow_k]
  rw [ProbComp.eval_map, BitString.eval_sampleList]
  exact (heval_eq (kFn a) le_rfl).symm

private lemma tvDistList_seqStep {k : ℕ}
    (P Q : PMF (List Bool))
    (hP : ∀ x ∈ P.support, x.length = k) (hQ : ∀ x ∈ Q.support, x.length = k)
    (pNext qNext : List Bool → PMF Bool) :
    tvDistList (k + 1)
        (P.bind fun acc => (pNext acc).map fun b => acc ++ [b])
        (Q.bind fun acc => (qNext acc).map fun b => acc ++ [b]) ≤
      tvDistList k P Q +
        ∑ u : BitString k, (Q (List.ofFn u)).toReal *
          dist (pNext (List.ofFn u)) (qNext (List.ofFn u)) := by
  let e : BitString k × Bool → BitString (k + 1) := fun (u, b) =>
    BitString.ofList (k + 1) (List.ofFn u ++ [b])
  let P₀ := P.map (BitString.ofList k)
  let Q₀ := Q.map (BitString.ofList k)
  have hP_map :
      (P.bind fun acc => (pNext acc).map fun b => acc ++ [b]).map (BitString.ofList (k + 1)) =
      (P₀.bind fun u => (pNext (List.ofFn u)).map (u, ·)).map e := by
    rw [PMF.map_bind, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support P _ _ fun acc hacc => ?_
    have hal := hP acc hacc
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp, BitString.ofFn_ofList hal]
    refine Probability.PMF.map_congr_on_support _ _ _ fun b _ => ?_
    simp [e, BitString.ofFn_ofList hal]
  have hQ_map :
      (Q.bind fun acc => (qNext acc).map fun b => acc ++ [b]).map (BitString.ofList (k + 1)) =
      (Q₀.bind fun u => (qNext (List.ofFn u)).map (u, ·)).map e := by
    rw [PMF.map_bind, PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support Q _ _ fun acc hacc => ?_
    have hal := hQ acc hacc
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp, BitString.ofFn_ofList hal]
    refine Probability.PMF.map_congr_on_support _ _ _ fun b _ => ?_
    simp [e, BitString.ofFn_ofList hal]
  let M_PQ := (P₀.bind fun u => (pNext (List.ofFn u)).map (u, ·)).map e
  let M_QQ := (Q₀.bind fun u => (pNext (List.ofFn u)).map (u, ·)).map e
  have htri : tvDistList (k + 1)
        (P.bind fun acc => (pNext acc).map fun b => acc ++ [b])
        (Q.bind fun acc => (qNext acc).map fun b => acc ++ [b]) ≤
      dist M_PQ M_QQ + dist M_QQ ((Q₀.bind fun u => (qNext (List.ofFn u)).map (u, ·)).map e) := by
    rw [tvDistList_eq]
    rw [hP_map, hQ_map]
    exact dist_triangle _ M_QQ _
  have hd1 : dist M_PQ M_QQ ≤ tvDistList k P Q := by
    have h1 : M_PQ = P₀.bind (fun u => ((pNext (List.ofFn u)).map (u, ·)).map e) := by
      dsimp only [M_PQ]; rw [PMF.map_bind]
    have h2 : M_QQ = Q₀.bind (fun u => ((pNext (List.ofFn u)).map (u, ·)).map e) := by
      dsimp only [M_QQ]; rw [PMF.map_bind]
    rw [h1, h2]
    let f : BitString k → PMF (BitString (k + 1)) := fun u =>
      ((pNext (List.ofFn u)).map (u, ·)).map e
    have hkernel : dist (P₀.bind f) (Q₀.bind f) ≤ dist P₀ Q₀ := by
      rw [PMF.dist_eq, PMF.dist_eq]
      calc (∑ b : BitString (k + 1),
              |((P₀.bind f b).toReal) - ((Q₀.bind f b).toReal)|) / 2
          = (∑ b : BitString (k + 1),
              |∑ u : BitString k, ((P₀ u).toReal - (Q₀ u).toReal) * (f u b).toReal|) / 2 := by
            congr 1; refine Finset.sum_congr rfl fun b _ => ?_
            rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top
                (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
              ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top
                (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
            simp only [ENNReal.toReal_mul, ← Finset.sum_sub_distrib, sub_mul]
        _ ≤ (∑ b : BitString (k + 1),
              ∑ u : BitString k, |(P₀ u).toReal - (Q₀ u).toReal| * (f u b).toReal) / 2 := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) (by norm_num)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ = (∑ u : BitString k,
              |(P₀ u).toReal - (Q₀ u).toReal| * ∑ b : BitString (k + 1), (f u b).toReal) / 2 := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
        _ = (∑ u : BitString k, |(P₀ u).toReal - (Q₀ u).toReal|) / 2 := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => by rw [PMF.sum_toReal (f u), mul_one]
    exact hkernel
  have hd2 : dist M_QQ ((Q₀.bind fun u => (qNext (List.ofFn u)).map (u, ·)).map e) ≤
      ∑ u : BitString k, (Q (List.ofFn u)).toReal *
        dist (pNext (List.ofFn u)) (qNext (List.ofFn u)) := by
    refine (PMF.dist_map_le _ _ e).trans ?_
    rw [PMF.dist_bind_pair]
    refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
    have hQ₀_u : Q₀ u = Q (List.ofFn u) := by
      dsimp only [Q₀]
      rw [PMF.map_apply, tsum_eq_single (List.ofFn u)]
      · simp [BitString.ofList_ofFn]
      · intro x hx
        by_cases hlen : x.length = k
        · have hneq : u ≠ BitString.ofList k x :=
          fun h => hx (by rw [h, BitString.ofFn_ofList hlen])
          simp [hneq]
        · have hzero : Q x = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm => hlen (hQ x hm)
          simp [hzero]
    rw [hQ₀_u]
  linarith

private lemma pairCondDist_eq_seqNext {D : PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
    {y : List Bool} (hy : y ∈ (D.map Prod.snd).support) :
    let swapD : PMF (List Bool) := D.map fun xy => xy.2 ++ xy.1
    let seqQ : ℕ → PMF (List Bool) := Nat.rec (PMF.pure []) fun _ prev =>
      prev.bind fun acc => (nextBitDist swapD (y ++ acc)).map fun b => acc ++ [b]
    ∀ k ≤ n,
      (∀ acc ∈ (seqQ k).support, acc.length = k) ∧
      (∀ acc ∈ (seqQ k).support,
        (seqQ k acc).toReal = prefixCondProb swapD acc y) := by
  intro swapD seqQ k hk
  have hy_len : y.length = n := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
    exact (hD_len _ hxy₀).2
  have hswap_len : ∀ z ∈ swapD.support, z.length = 2 * n := by
    intro z hz
    rw [PMF.mem_support_map_iff] at hz
    rcases hz with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
    have := hD_len _ hxy₀
    simp [this.1, this.2]; omega
  have hpref_y : 0 < prefixProb swapD y := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
    have h1 : D (x₀, y₀) ≤ swapD (y₀ ++ x₀) := by
      rw [PMF.map_apply]
      have h1a : D (x₀, y₀) = @ite ℝ≥0∞ (y₀ ++ x₀ = (x₀, y₀).2 ++ (x₀, y₀).1)
          (Classical.propDecidable _) (D (x₀, y₀)) 0 := by
        rw [ite_eq_left rfl]
      exact h1a ▸ le_tsum (fun a : List Bool × List Bool =>
        @ite ℝ≥0∞ (y₀ ++ x₀ = a.2 ++ a.1) (Classical.propDecidable _) (D a) 0) (x₀, y₀)
    have htake : (y₀ ++ x₀).take y₀.length = y₀ := List.take_left' rfl
    have h2 : swapD (y₀ ++ x₀) ≤ (swapD.map fun z => decide (z.take y₀.length = y₀)) true := by
      conv_rhs => rw [PMF.map_apply]
      have h2a : swapD (y₀ ++ x₀) = @ite ℝ≥0∞
          (true = decide ((y₀ ++ x₀).take y₀.length = y₀))
          (Classical.propDecidable _) (swapD (y₀ ++ x₀)) 0 := by
        rw [ite_eq_left (decide_eq_true htake).symm]
      exact h2a ▸ le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take y₀.length = y₀))
        (Classical.propDecidable _) (swapD z) 0) (y₀ ++ x₀)
    have hpos : 0 < (swapD.map fun z => decide (z.take y₀.length = y₀)) true :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy₀)) (h1.trans h2)
    exact ENNReal.toReal_pos hpos.ne' (PMF.apply_ne_top _ _)
  induction k with
  | zero =>
    refine ⟨fun acc ha => by
      change acc ∈ (PMF.pure [] : PMF (List Bool)).support at ha
      rw [PMF.mem_support_pure_iff] at ha; subst ha; simp,
      fun acc ha => ?_⟩
    change acc ∈ (PMF.pure [] : PMF (List Bool)).support at ha
    change ((PMF.pure [] : PMF (List Bool)) acc).toReal = _
    rw [PMF.mem_support_pure_iff] at ha
    subst ha
    simp [prefixCondProb_eq, div_self hpref_y.ne']
  | succ k ih =>
    obtain ⟨ih_len, ih_prob⟩ := ih (by omega)
    constructor
    · intro acc hacc
      dsimp only [seqQ] at hacc
      rw [PMF.mem_support_bind_iff] at hacc
      rcases hacc with ⟨acc₀, hacc₀, hb⟩
      rw [PMF.mem_support_map_iff] at hb
      rcases hb with ⟨b, _, rfl⟩
      simp [ih_len acc₀ hacc₀]
    · intro acc hacc
      dsimp only [seqQ] at hacc ⊢
      have hlen_acc : acc.length = k + 1 := by
        rw [PMF.mem_support_bind_iff] at hacc
        rcases hacc with ⟨acc₀, hacc₀, hb⟩
        rw [PMF.mem_support_map_iff] at hb
        rcases hb with ⟨b, _, rfl⟩
        simp [ih_len acc₀ hacc₀]
      let acc₀ := acc.take k
      let b₀ := acc[k]'(by omega)
      have hacc_eq : acc = acc₀ ++ [b₀] := by
        calc acc = acc.take (k + 1) := (List.take_of_length_le hlen_acc.le).symm
          _ = acc₀ ++ [b₀] := List.take_succ_eq_append_getElem (by omega)
      have hsingle : (seqQ (k + 1) acc).toReal =
          (seqQ k acc₀).toReal * ((nextBitDist swapD (y ++ acc₀)) b₀).toReal := by
        have happ : seqQ (k + 1) acc =
            (seqQ k acc₀) * (nextBitDist swapD (y ++ acc₀) b₀) := by
          dsimp only [seqQ]
          rw [PMF.bind_apply, tsum_eq_single acc₀]
          · congr 1
            rw [PMF.map_apply, tsum_eq_single b₀]
            · simp [hacc_eq]
            · intro b hb
              have hne : acc ≠ acc₀ ++ [b] := fun h => by
                apply hb
                have := congrArg (fun l : List Bool => l[k]?) (hacc_eq.symm.trans h)
                have hk_len0 : acc₀.length = k := by rw [List.length_take, hlen_acc]; omega
                simp [hk_len0] at this
                exact this.symm
              simp [hne]
          · intro u hu
            by_cases hulen : u.length = k
            · have hzero_map : ((nextBitDist swapD (y ++ u)).map fun b => u ++ [b]) acc = 0 := by
                rw [PMF.map_apply, tsum_eq_zero_iff]
                intro b
                have hne : acc ≠ u ++ [b] := fun h => by
                  apply hu
                  have := congrArg (List.take k) (hacc_eq.symm.trans h)
                  have hk_len0 : acc₀.length = k := by rw [List.length_take, hlen_acc]; omega
                  rw [List.take_left' hk_len0, List.take_left' hulen] at this
                  exact this.symm
                simp [hne]
              simp [hzero_map]
            · have hzero : seqQ k u = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                hulen (ih_len u hm)
              dsimp only [seqQ] at hzero
              exact mul_eq_zero_of_left hzero _
        rw [happ, ENNReal.toReal_mul]
      rw [hsingle]
      by_cases hacc₀_supp : acc₀ ∈ (seqQ k).support
      · have hpref_yacc₀ : 0 < prefixProb swapD (y ++ acc₀) := by
          have h1 := ih_prob acc₀ hacc₀_supp
          have hpos_seq : 0 < (seqQ k acc₀).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hacc₀_supp) (PMF.apply_ne_top _ _)
          rw [h1] at hpos_seq
          rw [prefixCondProb_eq] at hpos_seq
          exact (div_pos_iff_of_pos_right hpref_y).mp hpos_seq
        have hnb_b₀ : ((nextBitDist swapD (y ++ acc₀)) b₀).toReal =
            prefixCondProb swapD [b₀] (y ++ acc₀) := by
          have hlen_lt : ∀ z ∈ swapD.support, (y ++ acc₀).length < z.length := by
            intro z hz
            have hzl := hswap_len z hz
            have hk_len0 : acc₀.length = k := by rw [List.length_take, hlen_acc]; omega
            rw [List.length_append, hy_len, hk_len0]
            omega
          cases b₀
          · have hp_add := prefixCondProb_add_bits swapD (y ++ acc₀) hpref_yacc₀ hlen_lt
            have hle1 : prefixCondProb swapD [true] (y ++ acc₀) ≤ 1 := by
              rw [prefixCondProb_eq, div_le_one hpref_yacc₀]
              exact prefixProb_append_le _ _ _
            have hnn : 0 ≤ prefixCondProb swapD [true] (y ++ acc₀) :=
              div_nonneg (prefixProb_nonneg _ _) hpref_yacc₀.le
            have h1_sub : 1 - ENNReal.ofReal (prefixCondProb swapD [true] (y ++ acc₀)) =
                ENNReal.ofReal (1 - prefixCondProb swapD [true] (y ++ acc₀)) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hnn]
            rw [nextBitDist_apply_false_of_pos hpref_yacc₀, h1_sub,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hle1)]
            linarith
          · exact nextBitDist_toReal_true_of_pos hpref_yacc₀
        rw [ih_prob acc₀ hacc₀_supp, hnb_b₀]
        rw [prefixCondProb_eq, prefixCondProb_eq, prefixCondProb_eq]
        rw [hacc_eq, ← List.append_assoc]
        field_simp [hpref_y.ne', hpref_yacc₀.ne']
      · have hzero : (seqQ k acc₀).toReal = 0 := by
          rw [(PMF.apply_eq_zero_iff _ _).mpr hacc₀_supp, ENNReal.toReal_zero]
        exfalso
        have : seqQ (k + 1) acc = 0 := by
          have := hsingle
          rw [hzero, zero_mul] at this
          exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (PMF.apply_ne_top _ _)
        exact ((PMF.mem_support_iff _ _).mp hacc) this

private lemma seqQ_n_eq_pairCondDist {D : PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
    {y : List Bool} (hy : y ∈ (D.map Prod.snd).support) :
    let swapD : PMF (List Bool) := D.map fun xy => xy.2 ++ xy.1
    let seqQ : ℕ → PMF (List Bool) := Nat.rec (PMF.pure []) fun _ prev =>
      prev.bind fun acc => (nextBitDist swapD (y ++ acc)).map fun b => acc ++ [b]
    seqQ n = pairCondDist D y n := by
  intro swapD seqQ
  have hy_len : y.length = n := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
    exact (hD_len _ hxy₀).2
  ext x
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  by_cases hx : x ∈ (seqQ n).support
  · have hlen := (pairCondDist_eq_seqNext hD_len hy n le_rfl).1 x hx
    have hprob := (pairCondDist_eq_seqNext hD_len hy n le_rfl).2 x hx
    rw [pairCondDist_apply_toReal hy, hprob]
    rw [prefixCondProb_eq]
    have hnum : prefixProb swapD (y ++ x) = (D (x, y)).toReal := by
      rw [prefixProb_eq]
      rw [PMF.map_comp, PMF.map_apply]
      dsimp only [Function.comp_def]
      rw [ENNReal.tsum_toReal_eq (fun _ => by
        split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
      rw [tsum_eq_single (x, y)]
      · simp [hlen, hy_len]
      · intro ab hab
        by_cases hmem : ab ∈ D.support
        · have hab_len := hD_len ab hmem
          have htake : (ab.2 ++ ab.1).take (y ++ x).length = y ++ x → ab = (x, y) := by
            intro ht
            have htlen : (ab.2 ++ ab.1).length = (y ++ x).length := by
              rw [List.length_append, List.length_append, hab_len.1, hab_len.2, hlen, hy_len]
            rw [List.take_of_length_le htlen.le] at ht
            have h1 : ab.2 = y := by
              have := congrArg (List.take n) ht
              simpa [List.take_left' hab_len.2, List.take_left' hy_len] using this
            have h2 : ab.1 = x := by
              have := congrArg (List.drop n) ht
              simpa [List.drop_left' hab_len.2, List.drop_left' hy_len] using this
            exact Prod.ext h2 h1
          by_cases hdec : (ab.2 ++ ab.1).take (y ++ x).length = y ++ x
          · exact absurd (htake hdec) hab
          · have hdec' : ¬ (ab.2 ++ ab.1).take (y.length + x.length) = y ++ x := by
              simpa [List.length_append] using hdec
            simp [hdec']
        · have hzero : D ab = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
          simp [hzero]
    have hden : prefixProb swapD y = ((D.map Prod.snd) y).toReal := by
      rw [prefixProb_eq]
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      dsimp only [Function.comp_def]
      rw [ENNReal.tsum_toReal_eq (fun _ => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
        ENNReal.tsum_toReal_eq (fun _ => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
      refine tsum_congr fun ab => ?_
      by_cases hmem : ab ∈ D.support
      · have hab_len := hD_len ab hmem
        have htake : (ab.2 ++ ab.1).take y.length = ab.2 := by
          rw [hy_len]; exact List.take_left' hab_len.2
        by_cases h2 : y = ab.2
        · subst h2; simp [htake]
        · simp [h2, htake, Ne.symm h2]
      · have hzero : D ab = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
        simp [hzero]
    rw [hnum, hden]
    rfl
  · have hzero1 : (seqQ n x).toReal = 0 := by
      rw [(PMF.apply_eq_zero_iff _ _).mpr hx, ENNReal.toReal_zero]
    have hzero2 : (pairCondDist D y n x).toReal = 0 := by
      by_contra hnz
      have hx_mem : x ∈ (pairCondDist D y n).support :=
        (PMF.mem_support_iff _ _).mpr fun h0 => hnz (by rw [h0, ENNReal.toReal_zero])
      have hex : ∃ a ∈ ({xy : List Bool × List Bool | xy.2 = y} : Set _), a ∈ D.support := by
        rw [PMF.mem_support_map_iff] at hy
        rcases hy with ⟨xy, h1, h2⟩
        exact ⟨xy, h2, h1⟩
      unfold pairCondDist at hx_mem
      rw [dite_eq_left hex, PMF.mem_support_map_iff] at hx_mem
      rcases hx_mem with ⟨ab, hab, rfl⟩
      rw [PMF.mem_support_filter_iff] at hab
      rcases hab with ⟨hab_y, hab_supp⟩
      have hab_y' : ab.2 = y := hab_y
      subst hab_y'
      have hpos : 0 < pairCondProb D ab.1 ab.2 := by
        rw [pairCondProb_eq]
        exact div_pos
          (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hab_supp) (PMF.apply_ne_top _ _))
          (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _))
      have hprob_all := pairCondDist_eq_seqNext hD_len hy
      have : ∀ k ≤ n, (ab.1.take k) ∈ (seqQ k).support := by
        intro k hk
        induction k with
        | zero => simp [seqQ]
        | succ k ihk =>
          dsimp only [seqQ]
          rw [PMF.mem_support_bind_iff]
          refine ⟨ab.1.take k, ihk (by omega), (PMF.mem_support_map_iff _ _ _).mpr
            ⟨ab.1[k]'(by have := (hD_len ab hab_supp).1; omega), ?_, ?_⟩⟩
          · have hxy_supp : ab.2 ++ ab.1 ∈ swapD.support :=
              (PMF.mem_support_map_iff _ _ _).mpr ⟨ab, hab_supp, rfl⟩
            have hab_len := (hD_len ab hab_supp).1
            have hpref_pos : 0 < prefixProb swapD (ab.2 ++ ab.1.take k) := by
              have hle : swapD (ab.2 ++ ab.1) ≤ (swapD.map fun z =>
                  decide (z.take (ab.2 ++ ab.1.take k).length = ab.2 ++ ab.1.take k)) true := by
                conv_rhs => rw [PMF.map_apply]
                have ht : (ab.2 ++ ab.1).take (ab.2 ++ ab.1.take k).length =
                  ab.2 ++ ab.1.take k := by
                  rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
                  rw [List.take_append, List.take_of_length_le (by omega),
                    Nat.add_sub_cancel_left]
                have h1a : swapD (ab.2 ++ ab.1) = @ite ℝ≥0∞
                    (true = decide ((ab.2 ++ ab.1).take (ab.2 ++ ab.1.take k).length =
                      ab.2 ++ ab.1.take k))
                    (Classical.propDecidable _) (swapD (ab.2 ++ ab.1)) 0 := by
                  rw [ite_eq_left (decide_eq_true ht).symm]
                exact h1a ▸ le_tsum (fun z => @ite ℝ≥0∞
                  (true = decide (z.take (ab.2 ++ ab.1.take k).length = ab.2 ++ ab.1.take k))
                  (Classical.propDecidable _) (swapD z) 0) (ab.2 ++ ab.1)
              have hp : 0 < (swapD.map fun z =>
                  decide (z.take (ab.2 ++ ab.1.take k).length = ab.2 ++ ab.1.take k)) true :=
                lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy_supp)) hle
              exact ENNReal.toReal_pos hp.ne' (PMF.apply_ne_top _ _)
            have hbit_pos : 0 < prefixProb swapD ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)])
              := by
              have hle : swapD (ab.2 ++ ab.1) ≤ (swapD.map fun z =>
                  decide (z.take ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]).length =
                    (ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)])) true := by
                conv_rhs => rw [PMF.map_apply]
                have ht : (ab.2 ++ ab.1).take
                    ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]).length =
                    (ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)] := by
                  have hmin : min k ab.1.length = k := Nat.min_eq_left (by omega)
                  rw [List.length_append, List.length_append, List.length_singleton,
                    List.length_take, hmin, List.append_assoc,
                    ← List.take_succ_eq_append_getElem (by omega : k < ab.1.length),
                    List.take_append, List.take_of_length_le (by omega),
                    Nat.add_assoc ab.2.length k 1, Nat.add_sub_cancel_left]
                have h1a : swapD (ab.2 ++ ab.1) = @ite ℝ≥0∞
                    (true = decide ((ab.2 ++ ab.1).take
                      ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]).length =
                      (ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]))
                    (Classical.propDecidable _) (swapD (ab.2 ++ ab.1)) 0 := by
                  rw [ite_eq_left (decide_eq_true ht).symm]
                exact h1a ▸ le_tsum (fun z => @ite ℝ≥0∞
                  (true = decide (z.take ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]).length =
                    (ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]))
                  (Classical.propDecidable _) (swapD z) 0) (ab.2 ++ ab.1)
              have hp : 0 < (swapD.map fun z =>
                  decide (z.take ((ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)]).length =
                    (ab.2 ++ ab.1.take k) ++ [ab.1[k]'(by omega)])) true :=
                lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy_supp)) hle
              exact ENNReal.toReal_pos hp.ne' (PMF.apply_ne_top _ _)
            cases hb : ab.1[k]'(by omega)
            · rw [PMF.mem_support_iff, nextBitDist_apply_false_of_pos hpref_pos]
              intro h1
              have hle1 : prefixCondProb swapD [true] (ab.2 ++ ab.1.take k) ≤ 1 := by
                rw [prefixCondProb_eq, div_le_one hpref_pos]; exact prefixProb_append_le _ _ _
              have hnn_pc : 0 ≤ prefixCondProb swapD [true] (ab.2 ++ ab.1.take k) :=
                div_nonneg (prefixProb_nonneg _ _) hpref_pos.le
              have hc : 1 - prefixCondProb swapD [true] (ab.2 ++ ab.1.take k) = 0 := by
                have := congrArg ENNReal.toReal h1
                rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hle1) ENNReal.one_ne_top,
                  ENNReal.toReal_one, ENNReal.toReal_ofReal hnn_pc,
                  ENNReal.toReal_zero] at this
                exact this
              have hlen_lt : ∀ z ∈ swapD.support, (ab.2 ++ ab.1.take k).length < z.length := by
                intro z hz
                rw [PMF.mem_support_map_iff] at hz
                rcases hz with ⟨⟨a₁, a₂⟩, ha, rfl⟩
                have := hD_len _ ha
                rw [List.length_append, hy_len, List.length_take, hab_len,
                  Nat.min_eq_left (by omega), List.length_append, this.1, this.2]
                omega
              have hadd := prefixCondProb_add_bits swapD (ab.2 ++ ab.1.take k) hpref_pos hlen_lt
              have hf0 : prefixCondProb swapD [false] (ab.2 ++ ab.1.take k) = 0 := by linarith
              rw [prefixCondProb_eq] at hf0
              rw [hb] at hbit_pos
              have : 0 < prefixProb swapD ((ab.2 ++ ab.1.take k) ++ [false]) /
                  prefixProb swapD (ab.2 ++ ab.1.take k) := div_pos hbit_pos hpref_pos
              linarith
            · rw [PMF.mem_support_iff, nextBitDist_apply_true_of_pos hpref_pos]
              rw [hb] at hbit_pos
              exact (ENNReal.ofReal_pos.mpr (div_pos hbit_pos hpref_pos)).ne'
          · exact (List.take_succ_eq_append_getElem (by
              have := (hD_len ab hab_supp).1; omega)).symm
      have hx_supp := this n le_rfl
      rw [List.take_of_length_le (hD_len ab hab_supp).1.le] at hx_supp
      exact hx hx_supp
    rw [hzero1, hzero2]

private lemma tvDistList_seqExt_le {D : PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
    (ExtBit : List Bool × ℕ → ProbComp Bool) (M : ℕ)
    {y : List Bool} (hy : y ∈ (D.map Prod.snd).support) :
    let swapD : PMF (List Bool) := D.map fun xy => xy.2 ++ xy.1
    let condY := pairCondDist D y n
    let seqQ : ℕ → PMF (List Bool) := Nat.rec (PMF.pure []) fun _ prev =>
      prev.bind fun acc => (nextBitDist swapD (y ++ acc)).map fun b => acc ++ [b]
    tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) condY ≤
      ∑ k : Fin n, ∑ u : BitString k.1,
        (seqQ k.1 (List.ofFn u)).toReal *
          dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
            (nextBitDist swapD (y ++ List.ofFn u)) := by
  intro swapD condY seqQ
  have hseq_eq : condY = seqQ n := (seqQ_n_eq_pairCondDist hD_len hy).symm
  rw [hseq_eq]
  have hlenP : ∀ k ≤ n, ∀ acc ∈ (ProbComp.eval (seqExt ExtBit y M k [])).support,
      acc.length = k := by
    intro k hk acc hacc
    induction k generalizing acc with
    | zero =>
      dsimp only [seqExt] at hacc
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hacc
      subst hacc; simp
    | succ k ih =>
      rw [eval_seqExt_succ, PMF.mem_support_bind_iff] at hacc
      rcases hacc with ⟨acc₀, hacc₀, hb⟩
      rw [PMF.mem_support_map_iff] at hb
      rcases hb with ⟨b, _, rfl⟩
      simp [ih (by omega) acc₀ hacc₀]
  have hrec : ∀ k ≤ n,
      tvDistList k (ProbComp.eval (seqExt ExtBit y M k [])) (seqQ k) ≤
        ∑ j ∈ Finset.range k, ∑ u : BitString j,
          (seqQ j (List.ofFn u)).toReal *
            dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
              (nextBitDist swapD (y ++ List.ofFn u)) := by
    intro k hk
    induction k with
    | zero =>
      simp [seqExt, seqQ, tvDistList_eq, ProbComp.eval_pure]
    | succ k ih =>
      have hk_le : k ≤ n := by omega
      have hstep := tvDistList_seqStep (ProbComp.eval (seqExt ExtBit y M k [])) (seqQ k)
        (hlenP k hk_le) (pairCondDist_eq_seqNext hD_len hy k hk_le).1
        (fun acc => ProbComp.eval (ExtBit (y ++ acc, M)))
        (fun acc => nextBitDist swapD (y ++ acc))
      rw [← eval_seqExt_succ] at hstep
      have hseqQ_succ : (seqQ k).bind (fun acc =>
          (nextBitDist swapD (y ++ acc)).map fun b => acc ++ [b]) = seqQ (k + 1) := rfl
      rw [hseqQ_succ] at hstep
      have h1 := ih hk_le
      rw [Finset.sum_range_succ]
      linarith
  calc tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) (seqQ n)
      ≤ ∑ j ∈ Finset.range n, ∑ u : BitString j, _ := hrec n le_rfl
    _ = ∑ k : Fin n, ∑ u : BitString k.1, _ :=
        (Fin.sum_univ_eq_sum_range (fun j => ∑ u : BitString j,
          (seqQ j (List.ofFn u)).toReal *
            dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
              (nextBitDist swapD (y ++ List.ofFn u))) n).symm

lemma tvDistList_seqExt_cond_expect_le {D : PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
    (ExtBit : List Bool × ℕ → ProbComp Bool) (M : ℕ)
    {y : List Bool} (hy : y ∈ (D.map Prod.snd).support) :
    let swapD : PMF (List Bool) := D.map fun xy => xy.2 ++ xy.1
    tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) (pairCondDist D y n) ≤
      ∑ k : Fin n, ∑' x : List Bool, (pairCondDist D y n x).toReal *
        dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
          (nextBitDist swapD (y ++ x.take k.1)) := by
  intro swapD
  refine (tvDistList_seqExt_le hD_len ExtBit M hy).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  let condY := pairCondDist D y n
  let seqQ : ℕ → PMF (List Bool) := Nat.rec (PMF.pure []) fun _ prev =>
    prev.bind fun acc => (nextBitDist swapD (y ++ acc)).map fun b => acc ++ [b]
  have hy_len : y.length = n := by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
    exact (hD_len _ hxy₀).2
  have hcondY_len : ∀ x ∈ condY.support, x.length = n := by
    intro x hx
    dsimp only [condY] at hx
    rw [← seqQ_n_eq_pairCondDist hD_len hy] at hx
    exact (pairCondDist_eq_seqNext hD_len hy n le_rfl).1 x hx
  have hmarg : ∀ u : BitString k.1,
      (seqQ k.1 (List.ofFn u)).toReal =
        ∑' x : List Bool, if x.take k.1 = List.ofFn u then (condY x).toReal else 0 := by
    intro u
    have hpref_y : 0 < prefixProb swapD y := by
      rw [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩
      have h1 : D (x₀, y₀) ≤ swapD (y₀ ++ x₀) := by
        rw [PMF.map_apply]
        have h1a : D (x₀, y₀) = @ite ℝ≥0∞ (y₀ ++ x₀ = (x₀, y₀).2 ++ (x₀, y₀).1)
            (Classical.propDecidable _) (D (x₀, y₀)) 0 := by
          rw [ite_eq_left rfl]
        exact h1a ▸ le_tsum (fun xy => @ite ℝ≥0∞ (y₀ ++ x₀ = xy.2 ++ xy.1)
          (Classical.propDecidable _) (D xy) 0) (x₀, y₀)
      have htake : (y₀ ++ x₀).take y₀.length = y₀ := List.take_left' rfl
      have h2 : swapD (y₀ ++ x₀) ≤ (swapD.map fun z => decide (z.take y₀.length = y₀)) true := by
        conv_rhs => rw [PMF.map_apply]
        have h2a : swapD (y₀ ++ x₀) = @ite ℝ≥0∞
            (true = decide ((y₀ ++ x₀).take y₀.length = y₀))
            (Classical.propDecidable _) (swapD (y₀ ++ x₀)) 0 := by
          rw [ite_eq_left (decide_eq_true htake).symm]
        exact h2a ▸ le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take y₀.length = y₀))
          (Classical.propDecidable _) (swapD z) 0) (y₀ ++ x₀)
      have hpos : 0 < (swapD.map fun z => decide (z.take y₀.length = y₀)) true :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy₀)) (h1.trans h2)
      exact ENNReal.toReal_pos hpos.ne' (PMF.apply_ne_top _ _)
    have hsum_R : (∑' x : List Bool, if x.take k.1 = List.ofFn u then (condY x).toReal else 0) =
        prefixCondProb swapD (List.ofFn u) y := by
      let Sfin : Finset (BitString n) := Finset.univ.filter fun x =>
        (List.ofFn x).take k.1 = List.ofFn u
      have hsupp : Function.support (fun x : List Bool =>
          if x.take k.1 = List.ofFn u then (condY x).toReal else 0) ⊆
          (Finset.univ.image fun x : BitString n => List.ofFn x : Finset (List Bool)) := by
        intro x hx
        have hnz : (condY x).toReal ≠ 0 := by
          intro h0; simp [h0] at hx
        have hx_supp : x ∈ condY.support :=
          (PMF.mem_support_iff _ _).mpr fun h0 => hnz (by rw [h0, ENNReal.toReal_zero])
        exact Finset.mem_image.mpr ⟨BitString.ofList n x, Finset.mem_univ _,
          BitString.ofFn_ofList (hcondY_len x hx_supp)⟩
      rw [tsum_eq_sum (fun x hx => Function.notMem_support.mp fun hm => hx (hsupp hm)),
        Finset.sum_image (fun a _ b _ h => List.ofFn_inj.mp h)]
      have hterm : ∀ x : BitString n,
          (if (List.ofFn x).take k.1 = List.ofFn u then (condY (List.ofFn x)).toReal else 0) =
          (if (List.ofFn x).take k.1 = List.ofFn u then (D (List.ofFn x, y)).toReal else 0) /
            ((D.map Prod.snd) y).toReal := fun x => by
        by_cases ht : (List.ofFn x).take k.1 = List.ofFn u
        · dsimp only [condY]
          rw [ite_eq_left ht, ite_eq_left ht, pairCondDist_apply_toReal hy]
          rfl
        · rw [ite_eq_right ht, ite_eq_right ht, zero_div]
      simp_rw [hterm, ← Finset.sum_div]
      have hpref_num : ∑ x : BitString n,
            (if (List.ofFn x).take k.1 = List.ofFn u then (D (List.ofFn x, y)).toReal else 0) =
          prefixProb swapD (y ++ List.ofFn u) := by
        rw [prefixProb_eq]
        rw [PMF.map_comp, PMF.map_apply]
        dsimp only [Function.comp_def]
        rw [ENNReal.tsum_toReal_eq (fun _ => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
        rw [tsum_eq_sum (s := (Finset.univ : Finset (BitString n)).image fun x =>
              (List.ofFn x, y)) (fun ab hab => by
            by_cases hm : ab ∈ D.support
            · have hne : ¬ (ab.2 ++ ab.1).take (y ++ List.ofFn u).length = y ++ List.ofFn u := by
                intro heq
                apply hab
                have hab_len := hD_len ab hm
                have htake_y := congrArg (List.take n) heq
                have hy_eq : ab.2 = y := by
                  have hlen_yu : (y ++ List.ofFn u).length = n + k.1 := by simp [hy_len]
                  rw [List.take_take, Nat.min_eq_left (by rw [hlen_yu]; omega),
                    List.take_left' hab_len.2, List.take_left' hy_len] at htake_y
                  exact htake_y
                refine Finset.mem_image.mpr ⟨BitString.ofList n ab.1, Finset.mem_univ _, ?_⟩
                exact Prod.ext (BitString.ofFn_ofList hab_len.1) hy_eq.symm
              have hne' : ¬ (ab.2 ++ ab.1).take (y.length + k.1) = y ++ List.ofFn u := by
                simpa [List.length_append] using hne
              simp [hne']
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hm]),
          Finset.sum_image (fun a _ b _ h => List.ofFn_inj.mp (Prod.ext_iff.mp h).1)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have htake_eq : ((y ++ List.ofFn x).take (y ++ List.ofFn u).length = y ++ List.ofFn u) ↔
            (List.ofFn x).take k.1 = List.ofFn u := by
          rw [List.length_append, List.length_ofFn, hy_len,
            show (y ++ List.ofFn x).take (n + k.1) = y ++ (List.ofFn x).take k.1 by
              rw [List.take_append, List.take_of_length_le (by omega), hy_len,
                Nat.add_sub_cancel_left]]
          simp
        dsimp only [Function.comp_def]
        by_cases ht : (List.ofFn x).take k.1 = List.ofFn u
        · have ht' : (y ++ List.ofFn x).take (y.length + k.1) = y ++ List.ofFn u := by
            simpa [hy_len] using htake_eq.mpr ht
          simp [ht, ht']
        · have ht' : ¬ (y ++ List.ofFn x).take (y.length + k.1) = y ++ List.ofFn u := by
            simpa [hy_len] using mt htake_eq.mp ht
          simp [ht, ht']
      have hden_eq : ((D.map Prod.snd) y).toReal = prefixProb swapD y := by
        rw [prefixProb_eq]
        rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
        dsimp only [Function.comp_def]
        rw [ENNReal.tsum_toReal_eq (fun _ => by
            split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
          ENNReal.tsum_toReal_eq (fun _ => by
            split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
        refine tsum_congr fun ab => ?_
        by_cases hm : ab ∈ D.support
        · have hab_len := hD_len ab hm
          have htake : (ab.2 ++ ab.1).take y.length = ab.2 := by
            rw [hy_len]; exact List.take_left' hab_len.2
          by_cases h2 : y = ab.2
          · subst h2; simp [htake]
          · simp [h2, htake, Ne.symm h2]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hm]
      rw [hpref_num, hden_eq]
      rfl
    by_cases hu : List.ofFn u ∈ (seqQ k.1).support
    · rw [(pairCondDist_eq_seqNext hD_len hy k.1 k.2.le).2 _ hu, hsum_R]
    · have hzero1 : (seqQ k.1 (List.ofFn u)).toReal = 0 := by
        rw [(PMF.apply_eq_zero_iff _ _).mpr hu, ENNReal.toReal_zero]
      have hzero2 : prefixCondProb swapD (List.ofFn u) y = 0 := by
        by_contra hnz
        have hpos : 0 < prefixProb swapD (y ++ List.ofFn u) := by
          rw [prefixCondProb_eq] at hnz
          exact (div_pos_iff_of_pos_right hpref_y).mp (lt_of_le_of_ne (div_nonneg
            (prefixProb_nonneg _ _) hpref_y.le) (Ne.symm hnz))
        rw [← hsum_R] at hnz
        have hex_x : ∃ x : List Bool, (x.take k.1 = List.ofFn u) ∧ x ∈ condY.support := by
          by_contra hnone
          push Not at hnone
          have hsum0 : ∑' x : List Bool, (if x.take k.1 =
            List.ofFn u then (condY x).toReal else 0) = 0 := by
            trans ∑' _ : List Bool, (0 : ℝ)
            · refine tsum_congr fun x => ?_
              by_cases ht : x.take k.1 = List.ofFn u
              · simp [ht, (PMF.apply_eq_zero_iff _ _).mpr (hnone x ht)]
              · simp [ht]
            · exact tsum_zero
          exact hnz hsum0
        rcases hex_x with ⟨x, hxt, hxs⟩
        -- Trace back `x.take k.1` in `seqQ k.1` via `pairCondDist_eq_seqNext`:
        have hprob_nn : 0 < prefixProb swapD (y ++ List.ofFn u) := hpos
        have htrace : ∀ j ≤ n, x.take j ∈ (seqQ j).support := by
          intro j hj
          induction j with
          | zero => simp [seqQ]
          | succ j ihj =>
            dsimp only [seqQ]
            rw [PMF.mem_support_bind_iff]
            have hx_len := hcondY_len x hxs
            refine ⟨x.take j, ihj (by omega), (PMF.mem_support_map_iff _ _ _).mpr
              ⟨x[j]'(by omega), ?_, ?_⟩⟩
            · have hpref_j : 0 < prefixProb swapD (y ++ x.take j) := by
                have hpos_j : 0 < (condY x).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hxs) (PMF.apply_ne_top _ _)
                rw [pairCondDist_apply_toReal hy] at hpos_j
                rw [pairCondProb_eq] at hpos_j
                have hnum_pos : 0 < (D (x, y)).toReal :=
                  (div_pos_iff_of_pos_right (ENNReal.toReal_pos
                    ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _))).mp hpos_j
                have hDx_supp : (x, y) ∈ D.support :=
                  (PMF.mem_support_iff _ _).mpr fun h0 =>
                    hnum_pos.ne' (by rw [h0, ENNReal.toReal_zero])
                have hxy_supp : y ++ x ∈ swapD.support :=
                  (PMF.mem_support_map_iff _ _ _).mpr ⟨(x, y), hDx_supp, rfl⟩
                have hle : swapD (y ++ x) ≤ (swapD.map fun z =>
                    decide (z.take (y ++ x.take j).length = y ++ x.take j)) true := by
                  conv_rhs => rw [PMF.map_apply]
                  have ht : (y ++ x).take (y ++ x.take j).length = y ++ x.take j := by
                    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega),
                      List.take_append, List.take_of_length_le (by omega),
                      Nat.add_sub_cancel_left]
                  have h1a : swapD (y ++ x) = @ite ℝ≥0∞
                      (true = decide ((y ++ x).take (y ++ x.take j).length = y ++ x.take j))
                      (Classical.propDecidable _) (swapD (y ++ x)) 0 := by
                    rw [ite_eq_left (decide_eq_true ht).symm]
                  exact h1a ▸ le_tsum (fun z => @ite ℝ≥0∞
                    (true = decide (z.take (y ++ x.take j).length = y ++ x.take j))
                    (Classical.propDecidable _) (swapD z) 0) (y ++ x)
                exact ENNReal.toReal_pos (lt_of_lt_of_le
                  (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy_supp)) hle).ne'
                  (PMF.apply_ne_top _ _)
              have hbit_j : 0 < prefixProb swapD ((y ++ x.take j) ++ [x[j]'(by omega)]) := by
                have hpos_j : 0 < (condY x).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hxs) (PMF.apply_ne_top _ _)
                rw [pairCondDist_apply_toReal hy] at hpos_j
                rw [pairCondProb_eq] at hpos_j
                have hnum_pos : 0 < (D (x, y)).toReal :=
                  (div_pos_iff_of_pos_right (ENNReal.toReal_pos
                    ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _))).mp hpos_j
                have hDx_supp : (x, y) ∈ D.support :=
                  (PMF.mem_support_iff _ _).mpr fun h0 =>
                    hnum_pos.ne' (by rw [h0, ENNReal.toReal_zero])
                have hxy_supp : y ++ x ∈ swapD.support :=
                  (PMF.mem_support_map_iff _ _ _).mpr ⟨(x, y), hDx_supp, rfl⟩
                have hle : swapD (y ++ x) ≤ (swapD.map fun z =>
                    decide (z.take ((y ++ x.take j) ++ [x[j]'(by omega)]).length =
                      (y ++ x.take j) ++ [x[j]'(by omega)])) true := by
                  conv_rhs => rw [PMF.map_apply]
                  have ht : (y ++ x).take ((y ++ x.take j) ++ [x[j]'(by omega)]).length =
                      (y ++ x.take j) ++ [x[j]'(by omega)] := by
                    have hmin : min j x.length = j := Nat.min_eq_left (by omega)
                    rw [List.length_append, List.length_append, List.length_singleton,
                      List.length_take, hmin, List.append_assoc,
                      ← List.take_succ_eq_append_getElem (by omega : j < x.length),
                      List.take_append, List.take_of_length_le (by omega),
                      Nat.add_assoc y.length j 1, Nat.add_sub_cancel_left]
                  have h1a : swapD (y ++ x) = @ite ℝ≥0∞
                      (true = decide ((y ++ x).take
                        ((y ++ x.take j) ++ [x[j]'(by omega)]).length =
                        (y ++ x.take j) ++ [x[j]'(by omega)]))
                      (Classical.propDecidable _) (swapD (y ++ x)) 0 := by
                    rw [ite_eq_left (decide_eq_true ht).symm]
                  exact h1a ▸ le_tsum (fun z => @ite ℝ≥0∞
                    (true = decide (z.take ((y ++ x.take j) ++ [x[j]'(by omega)]).length =
                      (y ++ x.take j) ++ [x[j]'(by omega)]))
                    (Classical.propDecidable _) (swapD z) 0) (y ++ x)
                exact ENNReal.toReal_pos (lt_of_lt_of_le
                  (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxy_supp)) hle).ne'
                  (PMF.apply_ne_top _ _)
              cases hb : x[j]'(by omega)
              · rw [PMF.mem_support_iff, nextBitDist_apply_false_of_pos hpref_j]
                intro h1
                have hle1 : prefixCondProb swapD [true] (y ++ x.take j) ≤ 1 := by
                  rw [prefixCondProb_eq, div_le_one hpref_j]; exact prefixProb_append_le _ _ _
                have hnn_pc : 0 ≤ prefixCondProb swapD [true] (y ++ x.take j) :=
                  div_nonneg (prefixProb_nonneg _ _) hpref_j.le
                have hc : 1 - prefixCondProb swapD [true] (y ++ x.take j) = 0 := by
                  have := congrArg ENNReal.toReal h1
                  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hle1) ENNReal.one_ne_top,
                    ENNReal.toReal_one, ENNReal.toReal_ofReal hnn_pc,
                    ENNReal.toReal_zero] at this
                  exact this
                have hlen_lt : ∀ z ∈ swapD.support, (y ++ x.take j).length < z.length := by
                  intro z hz
                  have hzl := hD_len
                  rw [PMF.mem_support_map_iff] at hz
                  rcases hz with ⟨⟨a₁, a₂⟩, ha, rfl⟩
                  have := hD_len _ ha
                  rw [List.length_append, List.length_append, List.length_take, hy_len, hx_len,
                    Nat.min_eq_left (by omega), this.1, this.2]
                  omega
                have hadd := prefixCondProb_add_bits swapD (y ++ x.take j) hpref_j hlen_lt
                have hf0 : prefixCondProb swapD [false] (y ++ x.take j) = 0 := by linarith
                rw [prefixCondProb_eq] at hf0
                rw [hb] at hbit_j
                have : 0 < prefixProb swapD ((y ++ x.take j) ++ [false]) /
                    prefixProb swapD (y ++ x.take j) := div_pos hbit_j hpref_j
                linarith
              · rw [PMF.mem_support_iff, nextBitDist_apply_true_of_pos hpref_j]
                rw [hb] at hbit_j
                exact (ENNReal.ofReal_pos.mpr (div_pos hbit_j hpref_j)).ne'
            · exact (List.take_succ_eq_append_getElem (by omega : j < x.length)).symm
        have hu' := htrace k.1 k.2.le
        rw [hxt] at hu'
        exact hu hu'
      rw [hzero1, hsum_R, hzero2]
  change (∑ u : BitString k.1,
      (seqQ k.1 (List.ofFn u)).toReal *
        dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
          (nextBitDist swapD (y ++ List.ofFn u))) ≤
    ∑' x : List Bool, (condY x).toReal *
      dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
        (nextBitDist swapD (y ++ x.take k.1))
  simp_rw [hmarg]
  have hsum_tsum :
      (∑ u : BitString k.1,
        (∑' x : List Bool, if x.take k.1 = List.ofFn u then (condY x).toReal else 0) *
          dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
            (nextBitDist swapD (y ++ List.ofFn u))) =
      ∑' x : List Bool, (condY x).toReal *
        dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
          (nextBitDist swapD (y ++ x.take k.1)) := by
    have hsumm : ∀ u : BitString k.1, Summable fun x : List Bool =>
        (if x.take k.1 = List.ofFn u then (condY x).toReal else 0) *
          dist (ProbComp.eval (ExtBit (y ++ List.ofFn u, M)))
            (nextBitDist swapD (y ++ List.ofFn u)) := by
      intro u
      refine Summable.of_nonneg_of_le
        (fun x => mul_nonneg (by split_ifs <;> positivity) dist_nonneg)
        (fun x => ?_) ((Cslib.Probability.PMF.summable_toReal condY).mul_right 1)
      have h1 : (if x.take k.1 = List.ofFn u then (condY x).toReal else 0) ≤ (condY x).toReal := by
        split_ifs <;> simp [ENNReal.toReal_nonneg]
      exact mul_le_mul h1 (PMF.dist_le_one _ _) dist_nonneg ENNReal.toReal_nonneg
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun u _ => hsumm u)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ condY.support
    · have hlen := hcondY_len x hx
      let u₀ : BitString k.1 := BitString.ofList k.1 (x.take k.1)
      have hu₀ : x.take k.1 = List.ofFn u₀ := by
        rw [BitString.ofFn_ofList (by rw [List.length_take, hlen]; exact Nat.min_eq_left k.2.le)]
      rw [Finset.sum_eq_single u₀]
      · simp [hu₀]
      · intro u _ hne
        have hne_l : x.take k.1 ≠ List.ofFn u := fun h =>
          hne (List.ofFn_inj.mp (hu₀.symm.trans h)).symm
        simp [hne_l]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    · have hzero : (condY x).toReal = 0 := by
        rw [(PMF.apply_eq_zero_iff _ _).mpr hx, ENNReal.toReal_zero]
      simp [hzero]
  exact le_of_eq hsum_tsum


end Papers.arxiv_2409_12744
