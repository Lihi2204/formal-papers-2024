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

public import Papers.arxiv_2409_12744.BinaryParamBridge
public import Papers.arxiv_2409_12744.LevinCoding
public import Papers.arxiv_2409_12744.ShallowAndCoding
import CslibFrontier.Computability.Kolmogorov.SymmetryOfInformation
import CslibFrontier.Computability.Kolmogorov.Uncomputability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Kolmogorov Complexity Bridges & `rK^t` Simulation Toolkit (Section 4)

This module supplies the computability, plain Kolmogorov symmetry-of-information, and `rK^t`
simulation bridges needed for Section 4 (`SymmetryOfInfo.lean`) and Section 5 (`AvgHardness.lean`):

* `PolySamplablePair.toComputablePairDist`: every `PolySamplablePair` family is a
  `ComputablePairDist` family (exact counting over the seeded evaluator's coin length).
* `PolySamplablePair.mix`, `PolySamplablePair.sndZero`: closure of `PolySamplablePair` under
  uniform 1/2-1/2 mixtures and pairing the second marginal with `0^n`.
* Plain Kolmogorov complexity bridges from `CslibFrontier`:
  - `exists_condKPlain_add_kPlain_le_kPlain_pair`: `K(x | y) + K(y) ≤ K(x, y) + O(log(|x| + |y|))`.
  - `exists_kPlain_le_condKPlain_add_kPlain`: `K(x) ≤ K(x | y) + K(y) + O(log(|y|))`.
  - `exists_condKPlain_le_log_preimage`: `K(x | f(x)) ≤ log₂ |f⁻¹(f(x)) ∩ {0,1}^n| + O(log n)`.
  - `incompressible_condKPlain_joint`, `incompressible_kPlain_uniform`: joint-distribution and
    uniform-distribution incompressibility corollaries.
* Master `rK^t` simulation theorem `exists_condRKAt_map_of_binaryParam` (via
  `exists_condRandRunFor_of_binaryParam_boundedPrefix`) together with specialized corollaries for
  dropping `0^n`, pairing `(x, f(x))`, and padding/unpadding.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Bit-string enumeration and computability helpers -/

private lemma computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)) := by
    have ha : Computable (fun q : α × (ℕ × σ) => q.1) := Computable.fst
    have hi : Computable (fun q : α × (ℕ × σ) => q.2.1) := Computable.fst.comp Computable.snd
    have hs : Computable (fun q : α × (ℕ × σ) => q.2.2) := Computable.snd.comp Computable.snd
    have hget : Computable (fun q : α × (ℕ × σ) => (f q.1)[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp (hf.comp ha) hi
    have hsome : Computable₂ (fun (q : α × (ℕ × σ)) (b : β) => h q.1 (q.2.2, b)) :=
      hh.comp (ha.comp Computable.fst) (Computable.pair (hs.comp Computable.fst) Computable.snd)
    exact Computable.option_casesOn hget hs hsome
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a)
        (fun i s => Option.casesOn ((f a)[i]?) s (fun b => h a (s, b))) k =
      ((f a).take k).foldl (fun s b => h a (s, b)) (g a) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < (f a).length := by omega
      simp only [ih (Nat.le_of_lt hlt), List.getElem?_eq_getElem hlt,
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa [List.take_length] using htake (f a).length le_rfl

private lemma computable_list_foldr {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b, s)) (g a) := by
  have hrev : Computable (fun a => (f a).reverse) := Primrec.list_reverse.to_comp.comp hf
  have hh' : Computable₂ (fun (a : α) (p : σ × β) => h a (p.2, p.1)) :=
    hh.comp Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
  refine (computable_list_foldl hrev hg hh').of_eq fun a => ?_
  induction f a with
  | nil => simp
  | cons b bs ih => simp [List.reverse_cons, List.foldl_append, ih]

private lemma length_filter_eq_foldr {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length = l.foldr (fun x acc => bif P x then acc + 1 else acc) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => cases h : P x <;> simp [h, ih]

private lemma filter_eq_foldr {α : Type*} (l : List α) (P : α → Bool) :
    l.filter P = l.foldr (fun x acc => bif P x then x :: acc else acc) [] := by
  induction l with
  | nil => simp
  | cons x xs ih => cases h : P x <;> simp [h, ih]

private def bitStringsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitStringsOfLen n).map (false :: ·) ++ (bitStringsOfLen n).map (true :: ·)

private lemma mem_bitStringsOfLen_iff {n : ℕ} {x : List Bool} :
    x ∈ bitStringsOfLen n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [bitStringsOfLen]
  | succ n ih =>
    simp only [bitStringsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases x with
      | nil => simp at hlen
      | cons b u =>
        have hu : u ∈ bitStringsOfLen n := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

private lemma nodup_bitStringsOfLen (n : ℕ) : (bitStringsOfLen n).Nodup := by
  induction n with
  | zero => simp [bitStringsOfLen]
  | succ n ih =>
    simp only [bitStringsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), fun a ha b hb => ?_⟩
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
    simp

private lemma length_filter_bitStringsOfLen_eq_card {n : ℕ} (P : List Bool → Bool) :
    ((bitStringsOfLen n).filter P).length =
      (Finset.univ.filter fun z : BitString n => P (List.ofFn z) = true).card := by
  have hnodup := (nodup_bitStringsOfLen n).filter P
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun z _ => BitString.ofList n z) ?_ ?_ ?_
  · intro z hz
    simp only [List.mem_toFinset, List.mem_filter, mem_bitStringsOfLen_iff] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [BitString.ofFn_ofList hz.1]
    exact hz.2
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [List.mem_toFinset, List.mem_filter, mem_bitStringsOfLen_iff] at hz₁ hz₂
    have h := congrArg List.ofFn heq
    rwa [BitString.ofFn_ofList hz₁.1, BitString.ofFn_ofList hz₂.1] at h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨List.ofFn z, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, mem_bitStringsOfLen_iff, List.length_ofFn,
        true_and]
      exact hz
    · exact List.ofFn_injective (BitString.ofFn_ofList (List.length_ofFn (f := z)))

private lemma primrec_bitStringsOfLen : Primrec bitStringsOfLen := by
  have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.2.map (false :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
  have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.2.map (true :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : List (List Bool)) =>
      acc.map (false :: ·) ++ acc.map (true :: ·)) :=
    Primrec.to₂ (Primrec.list_append.comp hmapF hmapT)
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [bitStringsOfLen, ih]

private lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, pow_succ']

/-! ### `PolySamplablePair` closure & `ComputablePairDist` bridge -/

private lemma primrec_succ_pow (d : ℕ) : Primrec (fun n : ℕ => (n + 1) ^ d) := by
  induction d with
  | zero => simpa using Primrec.const 1
  | succ k ih => simpa [pow_succ'] using Primrec.nat_mul.comp (Primrec.succ.comp Primrec.id) ih

private lemma computable_eval_filter_count
    {evalS : ℕ → List Bool → List Bool × List Bool}
    (heval : Computable (fun a : ℕ × List Bool => evalS a.1 a.2))
    {B : ℕ → ℕ} (hB : Primrec B) :
    Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
      (((bitStringsOfLen (B a.1.1.1)).filter fun r =>
        decide (evalS a.1.1.1 r = (a.1.1.2, a.1.2))).length, 2 ^ (B a.1.1.1) - 1)) := by
  have hn : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hx : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ => a.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hy : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hden : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ => 2 ^ (B a.1.1.1) - 1) :=
    (Primrec.nat_sub.comp (primrec_pow2.comp hB) (Primrec.const 1)).to_comp.comp hn
  have hcnt : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
      ((bitStringsOfLen (B a.1.1.1)).filter fun r =>
        decide (evalS a.1.1.1 r = (a.1.1.2, a.1.2))).length) := by
    have hlist : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
        bitStringsOfLen (B a.1.1.1)) :=
      (primrec_bitStringsOfLen.comp hB).to_comp.comp hn
    have heq_pair :
        Computable (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
          decide (p.1 = p.2)) :=
      (PrimrecPred.decide Primrec.eq).to_comp
    have hpred' : Computable (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool =>
        decide (evalS q.1.1.1.1 q.2 = (q.1.1.1.2, q.1.1.2))) :=
      (heq_pair.comp (Computable.pair
        (heval.comp (Computable.pair (hn.comp Computable.fst) Computable.snd))
        (Computable.pair (hx.comp Computable.fst) (hy.comp Computable.fst)))).of_eq
        fun _ => rfl
    have hstep : Computable₂ (fun (a : ((ℕ × List Bool) × List Bool) × ℕ)
        (p : List Bool × ℕ) =>
          bif decide (evalS a.1.1.1 p.1 = (a.1.1.2, a.1.2)) then p.2 + 1 else p.2) := by
      have ha := Computable.fst (α := ((ℕ × List Bool) × List Bool) × ℕ) (β := List Bool × ℕ)
      have hp1 := Computable.fst.comp
        (Computable.snd (α := ((ℕ × List Bool) × List Bool) × ℕ) (β := List Bool × ℕ))
      have hp2 := Computable.snd.comp
        (Computable.snd (α := ((ℕ × List Bool) × List Bool) × ℕ) (β := List Bool × ℕ))
      exact ((Computable.cond (hpred'.comp (Computable.pair ha hp1))
        (Primrec.succ.to_comp.comp hp2) hp2).of_eq fun _ => rfl).to₂
    have hfold := computable_list_foldr hlist (Computable.const 0) hstep
    refine hfold.of_eq fun a => ?_
    exact (length_filter_eq_foldr (bitStringsOfLen (B a.1.1.1))
      (fun r => decide (evalS a.1.1.1 r = (a.1.1.2, a.1.2)))).symm
  exact Computable.pair hcnt hden

/-- Every `PolySamplablePair` distribution family is a `ComputablePairDist` family:
the exact mass `(D n (x, y)).toReal` equals the fraction of seeds `r ∈ {0, 1}^{B(n)}` mapped to
`(x, y)` by the sampler's deterministic seeded evaluator. -/
theorem PolySamplablePair.toComputablePairDist {D : ℕ → PMF (List Bool × List Bool)}
    (hD : PolySamplablePair D) : ComputablePairDist D := by
  refine ⟨hD.support_len, ?_⟩
  obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
  obtain ⟨c, d, evalS, hevalS, _, hlaw⟩ := IsPPTOn.exists_total_seeded_evaluator hs_ppt
  have hdec : Computable (fun w : List Bool => (unframe w, dropFrame w)) :=
    Computable.pair
      ComputableInPolyTime.unframe.isComputable.computable_bits
      ComputableInPolyTime.dropFrame.isComputable.computable_bits
  have heval_comp : Computable (fun a : ℕ × List Bool => evalS a.1 a.2) :=
    hevalS.isComputable.computable
      (computable_encPair computable_encUnary Computable.id) hdec
      (fun ⟨a, b⟩ => by simp)
  let B : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hB_prim : Primrec B := Primrec.nat_mul.comp (Primrec.const c) (primrec_succ_pow d)
  let f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ := fun n x y _m =>
    let cnt := ((bitStringsOfLen (B n)).filter fun r => decide (evalS n r = (x, y))).length
    (cnt, 2 ^ (B n) - 1)
  have hf_comp : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
      f a.1.1.1 a.1.1.2 a.1.2 a.2) :=
    (computable_eval_filter_count heval_comp hB_prim).of_eq fun _ => rfl
  refine ⟨f, hf_comp, fun n x y m => ?_⟩
  have hdist : (BitString.uniformList (B n)).map (evalS n) = D n := by
    rw [← hs_eval n, ← hlaw n (B n) (by simp [B, encUnary_apply])]
  have hexact : ratOfPair (f n x y m) = (D n (x, y)).toReal := by
    have hpm : (D n (x, y)) =
        (((bitStringsOfLen (B n)).filter fun r =>
          decide (evalS n r = (x, y))).length : ℕ) / ((2 : ℝ≥0∞) ^ (B n)) := by
      rw [← hdist, BitString.uniformList_map_apply, length_filter_bitStringsOfLen_eq_card]
      simp only [decide_eq_true_eq]
    have hpow_pos : 1 ≤ 2 ^ (B n) := Nat.one_le_pow _ _ (by omega)
    have hden_eq : 2 ^ (B n) - 1 + 1 = 2 ^ (B n) := Nat.sub_add_cancel hpow_pos
    rw [ratOfPair_eq]
    dsimp only [f]
    rw [hden_eq, hpm, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [hexact, sub_self, abs_zero]
  positivity

/-- Uniform 1/2-1/2 mixture of two `PolySamplablePair` families. -/
@[expose] noncomputable def mixPairDist (D₁ D₂ : ℕ → PMF (List Bool × List Bool))
    (n : ℕ) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype Bool).bind fun b => if b then D₁ n else D₂ n

theorem mixPairDist_map_decide_true (D₁ D₂ : ℕ → PMF (List Bool × List Bool)) (n : ℕ)
    (P : List Bool × List Bool → Bool) :
    ((mixPairDist D₁ D₂ n).map P true).toReal =
      (((D₁ n).map P true).toReal + ((D₂ n).map P true).toReal) / 2 := by
  have heq : (mixPairDist D₁ D₂ n).map P =
      (PMF.uniformOfFintype Bool).bind fun b =>
        if b then (D₁ n).map P else (D₂ n).map P := by
    unfold mixPairDist
    rw [PMF.map_bind]
    congr 1
    funext b
    cases b <;> rfl
  rw [heq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Bool.false_eq_true, ite_false, ite_true]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

theorem PolySamplablePair.mix {D₁ D₂ : ℕ → PMF (List Bool × List Bool)}
    (h1 : PolySamplablePair D₁) (h2 : PolySamplablePair D₂) :
    PolySamplablePair (mixPairDist D₁ D₂) := by
  refine ⟨fun n xy hxy => ?_, ?_⟩
  · unfold mixPairDist at hxy
    rw [PMF.mem_support_bind_iff] at hxy
    rcases hxy with ⟨b, _, hb⟩
    cases b
    · exact h2.support_len n xy hb
    · exact h1.support_len n xy hb
  · obtain ⟨s1, hs1_ppt, hs1_eval⟩ := h1.exists_sampler
    obtain ⟨s2, hs2_ppt, hs2_eval⟩ := h2.exists_sampler
    let sample : ℕ → ProbComp (List Bool × List Bool) := fun n => do
      let b ← ProbComp.uniform Bool
      if b then s1 n else s2 n
    refine ⟨sample, ?_, fun n => ?_⟩
    · refine IsPPTOn.bind_with (isPPTOn_uniform_bool encUnary) ?_
      exact IsPPTOn.ite (by fun_prop)
        (IsPPTOn.preprocess hs1_ppt (ComputableInPolyTime.fst encUnary encBool))
        (IsPPTOn.preprocess hs2_ppt (ComputableInPolyTime.fst encUnary encBool))
    · simp only [sample, ProbComp.eval_bind, ProbComp.eval_uniform, mixPairDist]
      congr 1
      funext b
      cases b <;> simp [hs1_eval n, hs2_eval n]

/-- Marginal distribution `(y, 0^n)` where `y` is drawn from the second component of `D n`. -/
@[expose] noncomputable def sndZeroPairDist (D : ℕ → PMF (List Bool × List Bool))
    (n : ℕ) : PMF (List Bool × List Bool) :=
  (D n).map fun xy => (xy.2, List.replicate n false)

theorem sndZeroPairDist_eq (D : ℕ → PMF (List Bool × List Bool)) (n : ℕ) :
    sndZeroPairDist D n = (D n).map fun xy => (xy.2, List.replicate n false) := rfl

theorem PolySamplablePair.sndZero {D : ℕ → PMF (List Bool × List Bool)}
    (hD : PolySamplablePair D) : PolySamplablePair (sndZeroPairDist D) := by
  refine ⟨fun n ab hab => ?_, ?_⟩
  · unfold sndZeroPairDist at hab
    rw [PMF.mem_support_map_iff] at hab
    rcases hab with ⟨xy, hxy, rfl⟩
    exact ⟨(hD.support_len n xy hxy).2, by simp⟩
  · obtain ⟨s, hs_ppt, hs_eval⟩ := hD.exists_sampler
    let sample : ℕ → ProbComp (List Bool × List Bool) := fun n => do
      let xy ← s n
      pure (xy.2, List.replicate n false)
    refine ⟨sample, ?_, fun n => ?_⟩
    · refine IsPPTOn.bind_with hs_ppt ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hn : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.1)
          (encPair encUnary (encPair encBits encBits)) encUnary := by fun_prop
      have hy : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.2)
          (encPair encUnary (encPair encBits encBits)) encBits := by fun_prop
      exact hy.prod ((ComputableInPolyTime.bitsReplicate false).comp hn)
    · simp only [sample, sndZeroPairDist, ProbComp.eval_bind, ProbComp.eval_pure, hs_eval n]
      rfl

/-! ### Plain Kolmogorov complexity (`kPlain`, `condKPlain`) bridges -/

theorem kPlain_ne_top (x : List Bool) : kPlain x ≠ ⊤ := by
  simpa [kPlain_eq] using DescriptionMethod.ecomplexity_universal_ne_top (Encodable.encode x)

theorem kPlain_eq_natCast_universal (x : List Bool) :
    kPlain x = (DescriptionMethod.universal.complexity (Encodable.encode x) : ℕ∞) := by
  simp [kPlain_eq]

theorem condKPlain_eq_natCast_condUniversal (x y : List Bool) :
    condKPlain x y =
      ((DescriptionMethod.condUniversal (Encodable.encode y)).complexity
        (Encodable.encode x) : ℕ∞) := by
  simp [condKPlain_eq]

theorem kPlain_toNat_eq_universal (x : List Bool) :
    (kPlain x).toNat = DescriptionMethod.universal.complexity (Encodable.encode x) := by
  rw [kPlain_eq_natCast_universal, ENat.toNat_natCast]

theorem condKPlain_toNat_eq_condUniversal (x y : List Bool) :
    (condKPlain x y).toNat =
      (DescriptionMethod.condUniversal (Encodable.encode y)).complexity (Encodable.encode x) := by
  rw [condKPlain_eq_natCast_condUniversal, ENat.toNat_natCast]

/-- Universal constant length upper bound `K(x) ≤ |x| + c₀`. -/
theorem exists_kPlain_le_length_add :
    ∃ c₀ : ℕ, ∀ x : List Bool, kPlain x ≤ (x.length + c₀ : ℕ) := by
  have hpart : Partrec (fun p : List Bool => Part.some (Encodable.encode p)) :=
    (Computable.encode.comp Computable.id).partrec
  obtain ⟨c₀, hc₀⟩ := DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hpart
  exact ⟨c₀, fun x => by simpa [kPlain_eq,
    Nat.cast_add] using hc₀ x (Encodable.encode x) (Part.mem_some _)⟩

/-- `K(x | y) ≤ K(x) + O(1)`. -/
theorem exists_condKPlain_le_kPlain_add :
    ∃ c : ℕ, ∀ x y : List Bool, (condKPlain x y).toNat ≤ (kPlain x).toNat + c := by
  obtain ⟨c, hc⟩ := exists_complexity_condUniversal_le
  exact ⟨c, fun x y => by
    rw [condKPlain_toNat_eq_condUniversal, kPlain_toNat_eq_universal]
    exact hc (Encodable.encode y) (Encodable.encode x)⟩

/-- Pairing invariance between `encPair encBits encBits (x, y)` and
`Nat.pair (encode x) (encode y)`. -/
theorem exists_abs_kPlain_pair_sub_universal_natPair :
    ∃ c : ℕ, ∀ x y : List Bool,
      |((kPlain (encPair encBits encBits (x, y))).toNat : ℤ) -
        (DescriptionMethod.universal.complexity
          (Nat.pair (Encodable.encode x) (Encodable.encode y)) : ℤ)| ≤ c ∧
      |((kPlain (encPair encBits encBits (x, y))).toNat : ℤ) -
        (DescriptionMethod.universal.complexity
          (Nat.pair (Encodable.encode y) (Encodable.encode x)) : ℤ)| ≤ c := by
  have hunf : Computable unframe := ComputableInPolyTime.unframe.isComputable.computable_bits
  have hdrop : Computable dropFrame := ComputableInPolyTime.dropFrame.isComputable.computable_bits
  let encPairNat : ℕ → ℕ := fun z =>
    let x := (Encodable.decode (α := List Bool) z.unpair.1).getD []
    let y := (Encodable.decode (α := List Bool) z.unpair.2).getD []
    Encodable.encode (encPair encBits encBits (x, y))
  let encPairSwapNat : ℕ → ℕ := fun z =>
    let y := (Encodable.decode (α := List Bool) z.unpair.1).getD []
    let x := (Encodable.decode (α := List Bool) z.unpair.2).getD []
    Encodable.encode (encPair encBits encBits (x, y))
  let natPairEnc : ℕ → ℕ := fun u =>
    let w := (Encodable.decode (α := List Bool) u).getD []
    Nat.pair (Encodable.encode (unframe w)) (Encodable.encode (dropFrame w))
  let natPairSwapEnc : ℕ → ℕ := fun u =>
    let w := (Encodable.decode (α := List Bool) u).getD []
    Nat.pair (Encodable.encode (dropFrame w)) (Encodable.encode (unframe w))
  have h1 : Computable encPairNat := by
    have hfr := ComputableInPolyTime.frame.isComputable.computable_bits
    have hx : Computable (fun z : ℕ => (Encodable.decode (α := List Bool) z.unpair.1).getD []) :=
      (Primrec.option_getD.to_comp.comp
        (Primrec.decode.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp)
        (Computable.const []))
    have hy : Computable (fun z : ℕ => (Encodable.decode (α := List Bool) z.unpair.2).getD []) :=
      (Primrec.option_getD.to_comp.comp
        (Primrec.decode.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
        (Computable.const []))
    exact Primrec.encode.to_comp.comp
      ((Primrec.list_append.to_comp.comp (hfr.comp hx) hy).of_eq fun _ => rfl)
  have h2 : Computable encPairSwapNat := by
    have hfr := ComputableInPolyTime.frame.isComputable.computable_bits
    have hy : Computable (fun z : ℕ => (Encodable.decode (α := List Bool) z.unpair.1).getD []) :=
      (Primrec.option_getD.to_comp.comp
        (Primrec.decode.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp)
        (Computable.const []))
    have hx : Computable (fun z : ℕ => (Encodable.decode (α := List Bool) z.unpair.2).getD []) :=
      (Primrec.option_getD.to_comp.comp
        (Primrec.decode.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
        (Computable.const []))
    exact Primrec.encode.to_comp.comp
      ((Primrec.list_append.to_comp.comp (hfr.comp hx) hy).of_eq fun _ => rfl)
  have h3 : Computable natPairEnc := by
    have hw : Computable (fun u : ℕ => (Encodable.decode (α := List Bool) u).getD []) :=
      Primrec.option_getD.to_comp.comp Primrec.decode.to_comp (Computable.const [])
    exact Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (hunf.comp hw))
      (Primrec.encode.to_comp.comp (hdrop.comp hw))
  have h4 : Computable natPairSwapEnc := by
    have hw : Computable (fun u : ℕ => (Encodable.decode (α := List Bool) u).getD []) :=
      Primrec.option_getD.to_comp.comp Primrec.decode.to_comp (Computable.const [])
    exact Primrec₂.natPair.to_comp.comp
      (Primrec.encode.to_comp.comp (hdrop.comp hw))
      (Primrec.encode.to_comp.comp (hunf.comp hw))
  obtain ⟨c1, hc1⟩ := exists_complexity_universal_comp_le h1
  obtain ⟨c2, hc2⟩ := exists_complexity_universal_comp_le h2
  obtain ⟨c3, hc3⟩ := exists_complexity_universal_comp_le h3
  obtain ⟨c4, hc4⟩ := exists_complexity_universal_comp_le h4
  refine ⟨c1 + c2 + c3 + c4, fun x y => ?_⟩
  have e1 : (kPlain (encPair encBits encBits (x, y))).toNat ≤
      DescriptionMethod.universal.complexity
        (Nat.pair (Encodable.encode x) (Encodable.encode y)) + c1 := by
    simpa [encPairNat, kPlain_toNat_eq_universal, Nat.unpair_pair, Encodable.encodek] using
      hc1 (Nat.pair (Encodable.encode x) (Encodable.encode y))
  have e2 : (kPlain (encPair encBits encBits (x, y))).toNat ≤
      DescriptionMethod.universal.complexity
        (Nat.pair (Encodable.encode y) (Encodable.encode x)) + c2 := by
    simpa [encPairSwapNat, kPlain_toNat_eq_universal, Nat.unpair_pair, Encodable.encodek] using
      hc2 (Nat.pair (Encodable.encode y) (Encodable.encode x))
  have e3 : DescriptionMethod.universal.complexity
        (Nat.pair (Encodable.encode x) (Encodable.encode y)) ≤
      (kPlain (encPair encBits encBits (x, y))).toNat + c3 := by
    simpa [natPairEnc, kPlain_toNat_eq_universal, Encodable.encodek,
      unframe_encPair, dropFrame_encPair] using
      hc3 (Encodable.encode (encPair encBits encBits (x, y)))
  have e4 : DescriptionMethod.universal.complexity
        (Nat.pair (Encodable.encode y) (Encodable.encode x)) ≤
      (kPlain (encPair encBits encBits (x, y))).toNat + c4 := by
    simpa [natPairSwapEnc, kPlain_toNat_eq_universal, Encodable.encodek,
      unframe_encPair, dropFrame_encPair] using
      hc4 (Encodable.encode (encPair encBits encBits (x, y)))
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

private lemma size_le_clog_two_add (m : ℕ) : m.size ≤ Nat.clog 2 (m + 2) := by
  have h1 : m < 2 ^ Nat.clog 2 (m + 2) := by
    have := Nat.le_pow_clog (by omega : 1 < 2) (m + 2)
    omega
  exact Nat.size_le.mpr h1

private lemma clog_linear_le (a b m : ℕ) (_ha : 1 ≤ a) (hm : 2 ≤ m) :
    Nat.clog 2 (a * m + b) ≤ Nat.clog 2 m + Nat.clog 2 (a + b + 2) := by
  have hmul : a * m + b ≤ (a + b + 2) * m := by
    have : b ≤ (b + 2) * m := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith
  refine (Nat.clog_mono_right 2 hmul).trans ?_
  refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
  rw [add_comm (Nat.clog 2 m), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) (Nat.le_pow_clog (by omega) _)

/-- **Symmetry of information for `kPlain`** (direction needed in Section 4):
`K(x | y) + K(y) ≤ K(x, y) + c * (⌈log₂(|x| + |y| + 2)⌉ + 1)`. -/
theorem exists_condKPlain_add_kPlain_le_kPlain_pair :
    ∃ c : ℕ, ∀ x y : List Bool,
      (condKPlain x y).toNat + (kPlain y).toNat ≤
        (kPlain (encPair encBits encBits (x, y))).toNat +
          c * (Nat.clog 2 (x.length + y.length + 2) + 1) := by
  obtain ⟨cSoI, hcSoI⟩ := exists_complexity_universal_add_condUniversal_le
  obtain ⟨cPair, hcPair⟩ := exists_abs_kPlain_pair_sub_universal_natPair
  obtain ⟨cLen, hcLen⟩ := exists_kPlain_le_length_add
  refine ⟨6 * (Nat.clog 2 (6 + (cLen + cPair + 2)) + 1) + (cSoI + cPair + 6), fun x y => ?_⟩
  have hsoi := hcSoI (Encodable.encode y) (Encodable.encode x)
  have hpair := (abs_le.mp (hcPair x y).2)
  have hlen : (kPlain (encPair encBits encBits (x, y))).toNat ≤
      2 * (x.length + y.length + 2) + (cLen + 1) := by
    have h1 := hcLen (encPair encBits encBits (x, y))
    have hne := kPlain_ne_top (encPair encBits encBits (x, y))
    have h2 : (kPlain (encPair encBits encBits (x, y))).toNat ≤
        (encPair encBits encBits (x, y)).length + cLen := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; simpa using h1
    have h3 : (encPair encBits encBits (x, y)).length ≤ 2 * x.length + y.length + 1 := by
      simp [encPair_apply, length_frame]; omega
    omega
  set K := DescriptionMethod.universal.complexity
    (Nat.pair (Encodable.encode y) (Encodable.encode x))
  have hK_le : K ≤ 2 * (x.length + y.length + 2) + (cLen + cPair + 1) := by omega
  have hK_size : K.size ≤ Nat.clog 2 (x.length + y.length + 2) +
      Nat.clog 2 (6 + (cLen + cPair + 2)) := by
    refine (size_le_clog_two_add K).trans ?_
    refine (Nat.clog_mono_right 2 (by omega : K + 2 ≤ 2 * (x.length + y.length + 2) +
      (cLen + cPair + 3))).trans ?_
    refine (clog_linear_le 2 (cLen + cPair + 3) (x.length + y.length + 2) (by omega)
      (by omega)).trans (Nat.add_le_add_left (Nat.clog_mono_right 2 (by omega)) _)
  have hK_sizesize : K.size.size ≤ K.size := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [condKPlain_toNat_eq_condUniversal, kPlain_toNat_eq_universal]
  have hmain : 2 * K.size + 4 * K.size.size + cSoI + cPair ≤
      (6 * (Nat.clog 2 (6 + (cLen + cPair + 2)) + 1) + (cSoI + cPair + 6)) *
        (Nat.clog 2 (x.length + y.length + 2) + 1) := by
    have h6 : 2 * K.size + 4 * K.size.size ≤
        6 * (Nat.clog 2 (x.length + y.length + 2) + Nat.clog 2 (6 + (cLen + cPair + 2))) := by
      omega
    have hpos : 0 ≤ Nat.clog 2 (x.length + y.length + 2) := Nat.zero_le _
    nlinarith
  omega

/-- Chain rule for `kPlain`:
`K(x) ≤ K(x | y) + K(y) + c * (⌈log₂(|y| + 2)⌉ + 1)`. -/
theorem exists_kPlain_le_condKPlain_add_kPlain :
    ∃ c : ℕ, ∀ x y : List Bool,
      (kPlain x).toNat ≤ (condKPlain x y).toNat + (kPlain y).toNat +
        c * (Nat.clog 2 (y.length + 2) + 1) := by
  obtain ⟨cPair, hcPair⟩ := exists_complexity_universal_pair_le
  obtain ⟨cFst, hcFst⟩ := exists_complexity_universal_comp_le
    (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨cLen, hcLen⟩ := exists_kPlain_le_length_add
  refine ⟨2 * (Nat.clog 2 (2 + cLen + 2) + 1) + (cPair + cFst), fun x y => ?_⟩
  have h1 := hcPair (Encodable.encode y) (Encodable.encode x)
  have h2 : DescriptionMethod.universal.complexity (Encodable.encode x) ≤
      DescriptionMethod.universal.complexity (Nat.pair (Encodable.encode y) (Encodable.encode x)) +
        cFst := by
    simpa [Nat.unpair_pair] using hcFst (Nat.pair (Encodable.encode y) (Encodable.encode x))
  have hlenY : DescriptionMethod.universal.complexity (Encodable.encode y) ≤ y.length + cLen := by
    have hne := kPlain_ne_top y
    have hle : (kPlain y).toNat ≤ y.length + cLen := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; simpa using hcLen y
    rwa [kPlain_toNat_eq_universal] at hle
  have hsz : (DescriptionMethod.universal.complexity (Encodable.encode y)).size ≤
      Nat.clog 2 (y.length + 2) + Nat.clog 2 (2 + cLen + 2) := by
    refine (size_le_clog_two_add _).trans ?_
    refine (Nat.clog_mono_right 2 (by omega :
      DescriptionMethod.universal.complexity (Encodable.encode y) + 2 ≤
        1 * (y.length + 2) + cLen)).trans ?_
    refine (clog_linear_le 1 cLen (y.length + 2) (by omega) (by omega)).trans
      (Nat.add_le_add_left (Nat.clog_mono_right 2 (by omega)) _)
  rw [kPlain_toNat_eq_universal, condKPlain_toNat_eq_condUniversal, kPlain_toNat_eq_universal]
  have h3 : 2 * (DescriptionMethod.universal.complexity (Encodable.encode y)).size +
      cPair + cFst ≤
      (2 * (Nat.clog 2 (2 + cLen + 2) + 1) + (cPair + cFst)) *
        (Nat.clog 2 (y.length + 2) + 1) := by
    nlinarith
  omega

/-- Preimage coding bound (`e:eq-1`, `sec_SoI.tex:123`):
for any computable function `f : List Bool → List Bool`, there exists `c` such that for all `n` and
`x` of length `n`,
`K(x | f(x)) ≤ log₂ |f⁻¹(f(x)) ∩ {0, 1}^n| + c * (⌈log₂(n + 2)⌉ + 1)`. -/
theorem exists_condKPlain_le_log_preimage {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ((condKPlain x (f x)).toNat : ℝ) ≤
        Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
          f (List.ofFn z) = f x).card : ℕ) : ℝ) +
          (c : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
  let dec : ℕ → List Bool →. ℕ := fun encY q =>
    match Encodable.decode (α := List Bool) encY with
    | none => Part.none
    | some y =>
      let parts := decodeSelfDelimiting q
      let n := parts.1.foldr Nat.bit 0
      let i := parts.2.foldr Nat.bit 0
      let filt := (bitStringsOfLen n).filter fun z => decide (f z = y)
      Part.ofOption ((filt[i]?).map Encodable.encode)
  have hdec : Partrec₂ dec := by
    have hd := primrec_decodeSelfDelimiting
    have hn : Computable (fun q : List Bool => (decodeSelfDelimiting q).1.foldr Nat.bit 0) :=
      (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp hd)).to_comp
    have hi : Computable (fun q : List Bool => (decodeSelfDelimiting q).2.foldr Nat.bit 0) :=
      (Primrec.list_foldr_nat_bit.comp (Primrec.snd.comp hd)).to_comp
    have hfilt : Computable₂ (fun (y q : List Bool) =>
        (bitStringsOfLen ((decodeSelfDelimiting q).1.foldr Nat.bit 0)).filter
          fun z => decide (f z = y)) := by
      have heqB : Computable (fun u : List Bool × List Bool => decide (u.1 = u.2)) :=
        (PrimrecPred.decide Primrec.eq).to_comp
      have hlist : Computable (fun yq : List Bool × List Bool =>
          bitStringsOfLen ((decodeSelfDelimiting yq.2).1.foldr Nat.bit 0)) :=
        primrec_bitStringsOfLen.to_comp.comp (hn.comp Computable.snd)
      have hpred' : Computable (fun q : (List Bool × List Bool) × List Bool =>
          decide (f q.2 = q.1.1)) :=
        (heqB.comp (Computable.pair (hf.comp Computable.snd)
          (Computable.fst.comp Computable.fst))).of_eq fun _ => rfl
      have hcons : Computable (fun p : List Bool × List (List Bool) => p.1 :: p.2) :=
        Primrec.list_cons.to_comp
      have hstep : Computable₂
          (fun (yq : List Bool × List Bool) (p : List Bool × List (List Bool)) =>
            bif decide (f p.1 = yq.1) then p.1 :: p.2 else p.2) := by
        have hyq := Computable.fst (α := List Bool × List Bool) (β := List Bool × List (List Bool))
        have hz := Computable.fst.comp
          (Computable.snd (α := List Bool × List Bool) (β := List Bool × List (List Bool)))
        have hacc := Computable.snd.comp
          (Computable.snd (α := List Bool × List Bool) (β := List Bool × List (List Bool)))
        exact ((Computable.cond (hpred'.comp (Computable.pair hyq hz))
          (hcons.comp (Computable.pair hz hacc)) hacc).of_eq fun _ => rfl).to₂
      have hfold := computable_list_foldr hlist (Computable.const []) hstep
      refine hfold.of_eq fun yq => ?_
      exact (filter_eq_foldr
        (bitStringsOfLen ((decodeSelfDelimiting yq.2).1.foldr Nat.bit 0))
        (fun z => decide (f z = yq.1))).symm
    have hopt : Computable (fun p : ℕ × List Bool =>
        (Encodable.decode (α := List Bool) p.1).bind fun y =>
          (((bitStringsOfLen ((decodeSelfDelimiting p.2).1.foldr Nat.bit 0)).filter
            fun z => decide (f z = y))[((decodeSelfDelimiting p.2).2.foldr Nat.bit 0)]?).map
              Encodable.encode) := by
      have hfilt' : Computable (fun yq : List Bool × List Bool =>
          (bitStringsOfLen ((decodeSelfDelimiting yq.2).1.foldr Nat.bit 0)).filter
            fun z => decide (f z = yq.1)) := hfilt
      have hgetElem? : Computable (fun p : List (List Bool) × ℕ => p.1[p.2]?) :=
        Primrec.list_getElem?.to_comp
      have hget_opt : Computable (fun yq : List Bool × List Bool =>
          ((bitStringsOfLen ((decodeSelfDelimiting yq.2).1.foldr Nat.bit 0)).filter
            fun z => decide (f z = yq.1))[(decodeSelfDelimiting yq.2).2.foldr Nat.bit 0]?) :=
        (hgetElem?.comp (Computable.pair hfilt' (hi.comp Computable.snd))).of_eq fun _ => rfl
      have hget_enc : Computable (fun yq : List Bool × List Bool =>
          (((bitStringsOfLen ((decodeSelfDelimiting yq.2).1.foldr Nat.bit 0)).filter
            fun z => decide (f z = yq.1))[(decodeSelfDelimiting yq.2).2.foldr Nat.bit 0]?).map
              Encodable.encode) :=
        Computable.option_map hget_opt
          ((Primrec.encode.to_comp : Computable (fun x : List Bool => Encodable.encode x)).comp
            Computable.snd).to₂
      have hget_bind : Computable (fun q : (ℕ × List Bool) × List Bool =>
          (((bitStringsOfLen ((decodeSelfDelimiting q.1.2).1.foldr Nat.bit 0)).filter
            fun z => decide (f z = q.2))[((decodeSelfDelimiting q.1.2).2.foldr
              Nat.bit 0)]?).map Encodable.encode) :=
        (hget_enc.comp (Computable.pair Computable.snd
          (Computable.snd.comp Computable.fst))).of_eq fun _ => rfl
      exact Computable.option_bind (Primrec.decode.to_comp.comp Computable.fst) hget_bind.to₂
    exact (Computable.ofOption hopt).of_eq fun ⟨encY, q⟩ => by
      dsimp only [dec]
      cases Encodable.decode (α := List Bool) encY <;> simp [Part.ofOption]
  obtain ⟨c0, hc0⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hdec
  refine ⟨c0 + 5, fun n x hx => ?_⟩
  let filt := (bitStringsOfLen n).filter fun z => decide (f z = f x)
  have hx_mem : x ∈ filt := by
    simp [filt, mem_bitStringsOfLen_iff, hx]
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx_mem
  let q := selfDelimitingCode n.bits ++ i.bits
  have hmem_dec : Encodable.encode x ∈ dec (Encodable.encode (f x)) q := by
    simp only [dec, Encodable.encodek, q, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits, Part.mem_ofOption]
    simp [filt, List.getElem?_eq_getElem hi_lt, hi_eq]
  have hk_le := hc0 (Encodable.encode (f x)) q (Encodable.encode x) hmem_dec
  have hne := condKPlain_ne_top x (f x)
  have hk_nat : (condKPlain x (f x)).toNat ≤ q.length + c0 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
    simpa [condKPlain_eq] using hk_le
  have hq_len : q.length = n.size + (2 * n.size.size + 1) + i.size := by
    simp [q, length_selfDelimitingCode, Nat.size_eq_bits_len]
  have hn_size : n.size ≤ Nat.clog 2 (n + 2) := size_le_clog_two_add n
  have hn_ss : n.size.size ≤ n.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have hcard_eq : filt.length =
      (Finset.univ.filter fun z : BitString n => f (List.ofFn z) = f x).card := by
    simpa [filt, decide_eq_true_eq] using
      length_filter_bitStringsOfLen_eq_card (n := n) (fun z => decide (f z = f x))
  have hi_real : (i.size : ℝ) ≤ Real.logb 2 (filt.length : ℝ) + 1 := by
    have hlen_pos : (0 : ℝ) < (filt.length : ℝ) := by exact_mod_cast (by omega : 0 < filt.length)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h1 : (1 : ℝ) ≤ filt.length := by exact_mod_cast (by omega : 1 ≤ filt.length)
      have hlog : 0 ≤ Real.logb 2 (filt.length : ℝ) := Real.logb_nonneg (by norm_num) h1
      simp only [Nat.size_zero, Nat.cast_zero]
      linarith
    · have hsz_pos : 1 ≤ i.size := Nat.size_pos.mpr hi_pos
      have hpow_le : 2 ^ (i.size - 1) ≤ i := by
        by_contra! hlt
        have hle := Nat.size_le.mpr hlt
        omega
      have hpow_lt : ((2 : ℝ) ^ (i.size - 1)) < (filt.length : ℝ) := by
        exact_mod_cast hpow_le.trans_lt hi_lt
      have hlog : ((i.size - 1 : ℕ) : ℝ) < Real.logb 2 (filt.length : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ (i.size - 1)) < Real.logb 2 (filt.length : ℝ) :=
          Real.logb_lt_logb (by norm_num) (by positivity) hpow_lt
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
        exact h1
      have hsub : ((i.size - 1 : ℕ) : ℝ) = (i.size : ℝ) - 1 := by
        rw [Nat.cast_sub hsz_pos, Nat.cast_one]
      linarith
  rw [← hcard_eq]
  have hnat_real : ((condKPlain x (f x)).toNat : ℝ) ≤
      ((n.size + (2 * n.size.size + 1) : ℕ) : ℝ) + (i.size : ℝ) + (c0 : ℝ) := by
    have hle : (condKPlain x (f x)).toNat ≤ (n.size + (2 * n.size.size + 1)) + i.size + c0 := by
      omega
    exact_mod_cast hle
  have hn_cast : ((n.size + (2 * n.size.size + 1) : ℕ) : ℝ) + 1 + (c0 : ℝ) ≤
      ((c0 + 5 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    have h1 : n.size + 2 * n.size.size ≤ 3 * Nat.clog 2 (n + 2) := by omega
    have h2 : c0 ≤ c0 * (Nat.clog 2 (n + 2) + 1) := Nat.le_mul_of_pos_right c0 (Nat.succ_pos _)
    have hnat :
        n.size + (2 * n.size.size + 1) + 1 + c0 ≤ (c0 + 5) * (Nat.clog 2 (n + 2) + 1) := by
      calc n.size + (2 * n.size.size + 1) + 1 + c0
          ≤ 3 * Nat.clog 2 (n + 2) + 2 + c0 := by omega
        _ ≤ 3 * (Nat.clog 2 (n + 2) + 1) + 2 * (Nat.clog 2 (n + 2) + 1) +
            c0 * (Nat.clog 2 (n + 2) + 1) := by omega
        _ = (c0 + 5) * (Nat.clog 2 (n + 2) + 1) := by ring
    exact_mod_cast hnat
  calc ((condKPlain x (f x)).toNat : ℝ)
      ≤ ((n.size + (2 * n.size.size + 1) : ℕ) : ℝ) + (i.size : ℝ) + (c0 : ℝ) := hnat_real
    _ ≤ ((n.size + (2 * n.size.size + 1) : ℕ) : ℝ) +
        (Real.logb 2 (filt.length : ℝ) + 1) + (c0 : ℝ) := by linarith [hi_real]
    _ = Real.logb 2 (filt.length : ℝ) +
        (((n.size + (2 * n.size.size + 1) : ℕ) : ℝ) + 1 + (c0 : ℝ)) := by ring
    _ ≤ Real.logb 2 (filt.length : ℝ) +
        ((c0 + 5 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by linarith [hn_cast]

/-! ### Joint & uniform incompressibility corollaries -/

/-- Joint-distribution form of `incompressible_condKPlain`:
`Pr_{(x, y) ~ D}[K(x | y) < -log₂ D(x | y) - α] ≤ (n + 2)^b / 2^α`. -/
theorem incompressible_condKPlain_joint :
    ∃ b : ℕ, ∀ (n : ℕ) (D : PMF (List Bool × List Bool))
      (_hlen : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n) (α : ℝ),
      (((D.map fun xy => decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
          -Real.logb 2 (pairCondProb D xy.1 xy.2) - α)) true).toReal) ≤
        ((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α := by
  obtain ⟨b, hb⟩ := incompressible_condKPlain
  refine ⟨b, fun n D hlen α => ?_⟩
  let S : Finset (List Bool × List Bool) :=
    (Finset.univ : Finset (BitString n × BitString n)).image fun u => (List.ofFn u.1, List.ofFn u.2)
  let Yfin : Finset (List Bool) :=
    (Finset.univ : Finset (BitString n)).image List.ofFn
  have hmemS : ∀ xy ∈ D.support, xy ∈ S := fun ⟨x, y⟩ hxy => by
    have hl := hlen (x, y) hxy
    exact Finset.mem_image.mpr
      ⟨(BitString.ofList n x, BitString.ofList n y), Finset.mem_univ _, by
        simp [BitString.ofFn_ofList hl.1, BitString.ofFn_ofList hl.2]⟩
  have hmemY : ∀ y ∈ (D.map Prod.snd).support, y ∈ Yfin := fun y hy => by
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨xy, hxy, rfl⟩
    exact Finset.mem_image.mpr ⟨BitString.ofList n xy.2, Finset.mem_univ _,
      BitString.ofFn_ofList (hlen xy hxy).2⟩
  let bad : List Bool × List Bool → Prop := fun xy =>
    ((condKPlain xy.1 xy.2).toNat : ℝ) < -Real.logb 2 (pairCondProb D xy.1 xy.2) - α
  have hprob_eq : (((D.map fun xy => decide (bad xy)) true).toReal) =
      ∑ xy ∈ S, if bad xy then (D xy).toReal else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun xy => by
      by_cases h : bad xy <;> simp [h, PMF.apply_ne_top])]
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun xy _ => by by_cases h : bad xy <;> simp [h]
    · intro xy hnot
      have h0 : D xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun h => hnot (hmemS xy h)
      simp [h0]
  rw [hprob_eq]
  have hgroup : (∑ xy ∈ S, if bad xy then (D xy).toReal else 0) ≤
      ∑ y ∈ Yfin, ((D.map Prod.snd) y).toReal *
        ∑' x : List Bool,
          if bad (x, y) ∧ 0 < pairCondProb D x y then pairCondProb D x y else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Yfin)]
    · refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : 0 < ((D.map Prod.snd) y).toReal
      · have hcond_eq : ∑ xy ∈ S.filter (fun xy => xy.2 = y),
            (if bad xy then (D xy).toReal else 0) =
            ((D.map Prod.snd) y).toReal *
              ∑ x ∈ Yfin,
                (if bad (x, y) ∧ 0 < pairCondProb D x y then pairCondProb D x y else 0) := by
          rw [Finset.mul_sum]
          have hbij : ∑ xy ∈ S.filter (fun xy => xy.2 = y),
              (if bad xy then (D xy).toReal else 0) =
              ∑ x ∈ Yfin, (if bad (x, y) then (D (x, y)).toReal else 0) := by
            refine Finset.sum_bij (fun xy _ => xy.1) ?_ ?_ ?_ ?_
            · rintro ⟨x, y'⟩ hxy
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S] at hxy
              rcases hxy.1 with ⟨⟨u, _⟩, hu⟩
              have := congrArg Prod.fst hu
              subst this
              exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
            · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
              simp only [Finset.mem_filter] at h₁ h₂
              exact Prod.ext heq (h₁.2.trans h₂.2.symm)
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
              rcases Finset.mem_image.mp ‹y ∈ Yfin› with ⟨v, _, hv⟩
              refine ⟨(List.ofFn u, y), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S]
              exact ⟨⟨(u, v), by rw [hv]⟩, trivial⟩
            · rintro ⟨x, y'⟩ hxy
              simp only [Finset.mem_filter] at hxy
              rw [hxy.2]
          rw [hbij]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hpos : 0 < pairCondProb D x y
          · have heq : ((D.map Prod.snd) y).toReal * pairCondProb D x y = (D (x, y)).toReal := by
              rw [pairCondProb_eq]; exact mul_div_cancel₀ _ hy.ne'
            by_cases hb' : bad (x, y)
            · simp only [hb', hpos, and_self, ite_true, heq]
            · simp only [hb', false_and, ite_false, mul_zero]
          · have h0 : (D (x, y)).toReal = 0 := by
              by_contra hne
              have hdpos : 0 < (D (x, y)).toReal :=
                lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
              apply hpos
              rw [pairCondProb_eq]
              exact div_pos hdpos hy
            simp [hpos, h0]
        rw [hcond_eq]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [tsum_eq_sum (s := Yfin)]
        intro x hx
        have hzero : pairCondProb D x y = 0 := by
          rw [pairCondProb_eq]
          have hsupp : (x, y) ∉ D.support := fun h => hx (Finset.mem_image.mpr
            ⟨BitString.ofList n x, Finset.mem_univ _, BitString.ofFn_ofList (hlen _ h).1⟩)
          have h0 : D (x, y) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [h0]
        simp [hzero]
      · have hy0 : ((D.map Prod.snd) y).toReal = 0 :=
          le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg
        have hyD0 : (D.map Prod.snd) y = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hy0).resolve_right (PMF.apply_ne_top _ _)
        rw [hy0, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun xy hxy => ?_)
        simp only [Finset.mem_filter] at hxy
        have hle : D xy ≤ (D.map Prod.snd) y := by
          rw [PMF.map_apply, ← hxy.2]
          have h1 : D xy = @ite ℝ≥0∞ (xy.2 = xy.2) (Classical.propDecidable _) (D xy) 0 := by
            simp
          rw [h1]
          exact le_tsum (fun a => @ite ℝ≥0∞ (xy.2 = a.2) (Classical.propDecidable _) (D a) 0) xy
        have hDxy0 : D xy = 0 := le_antisymm (hle.trans_eq hyD0) bot_le
        simp [hDxy0]
    · rintro ⟨x, y⟩ hxy
      rcases Finset.mem_image.mp hxy with ⟨⟨_, v⟩, _, hmk⟩
      have hy_eq : y = List.ofFn v := congrArg Prod.snd hmk.symm
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hy_eq.symm⟩
  refine hgroup.trans ?_
  calc ∑ y ∈ Yfin, ((D.map Prod.snd) y).toReal *
        ∑' x : List Bool,
          (if bad (x, y) ∧ 0 < pairCondProb D x y then pairCondProb D x y else 0)
      ≤ ∑ y ∈ Yfin, ((D.map Prod.snd) y).toReal *
          (((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α) := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : 0 < ((D.map Prod.snd) y).toReal
        · exact mul_le_mul_of_nonneg_left (hb n D hlen y hy α) ENNReal.toReal_nonneg
        · have hy0 : ((D.map Prod.snd) y).toReal = 0 :=
            le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg
          rw [hy0, zero_mul, zero_mul]
    _ = (∑ y ∈ Yfin, ((D.map Prod.snd) y).toReal) *
          (((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ∑ y ∈ Yfin, ((D.map Prod.snd) y).toReal
            ≤ ∑' y, ((D.map Prod.snd) y).toReal :=
              (Cslib.Probability.PMF.summable_toReal _).sum_le_tsum _
                (fun _ _ => ENNReal.toReal_nonneg)
          _ = 1 := Cslib.Probability.PMF.tsum_toReal _
    _ = ((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α := one_mul _

/-- Uniform-distribution incompressibility (`sec_SoI.tex:157`):
`Pr_{x ~ U_n}[K(x) < n - α] ≤ (n + 2)^b / 2^α`. -/
theorem incompressible_kPlain_uniform :
    ∃ b : ℕ, ∀ (n : ℕ) (α : ℝ),
      ((((BitString.uniformList n).map fun x =>
          decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α)) true).toReal) ≤
        ((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α := by
  obtain ⟨b, hb⟩ := incompressible_kPlain
  refine ⟨b, fun n α => ?_⟩
  have hlen : ∀ x ∈ (BitString.uniformList n).support, x.length = n :=
    fun x hx => BitString.length_of_mem_support_uniformList hx
  have hlog : ∀ x : List Bool, x.length = n →
      -Real.logb 2 (BitString.uniformList n x).toReal = (n : ℝ) := by
    intro x hx
    have hval : (BitString.uniformList n x).toReal = (2 : ℝ) ^ (-(n : ℤ)) := by
      have hx' : x = List.ofFn (BitString.ofList n x) := (BitString.ofFn_ofList hx).symm
      have h1 : (BitString.uniformList n x) = 1 / ((2 : ℝ≥0∞) ^ n) := by
        conv_lhs => rw [hx']
        rw [BitString.uniformList, PMF.map_apply, tsum_eq_single (BitString.ofList n x)]
        · simp [PMF.uniformOfFintype_apply]
        · intro u hu
          simp [List.ofFn_injective.ne hu.symm]
      rw [h1, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        one_div, ← zpow_natCast, ← zpow_neg]
    rw [hval, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
    simp
  have hcongr : ((BitString.uniformList n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α)) =
      ((BitString.uniformList n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < -Real.logb 2 (BitString.uniformList n x).toReal - α)) := by
    ext b'
    simp only [PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ (BitString.uniformList n).support
    · rw [hlog x (hlen x hx)]
    · have h0 : BitString.uniformList n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
      simp [h0]
  rw [hcongr]
  exact hb n (BitString.uniformList n) hlen α

end Papers.arxiv_2409_12744
