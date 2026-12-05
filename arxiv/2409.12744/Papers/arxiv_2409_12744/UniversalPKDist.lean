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

public import Papers.arxiv_2409_12744.SymmetryOfInfoAEOWF
import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.Primrec.List

/-!
# Section 4.3 (Part 3): Unpadded `rk`, Universal `pK^t` Distribution `Q`, and `REPred` Coding

Provides the shared infrastructure for `l:coding-avg-to-worst` (`AEAvgCoding → AEWorstCodingCD`)
and `l:soi-avg-to-worst` (`AEAvgSoI → AEWorstSoICD`):

* `exists_rk_unpadBits`: unpadding invariance `rk t' x ≤ rk T (padBits N x) + O(log(T + N + 2))`.
* `pkSamplerQ`, `pkDistQ`, `polySamplablePair_pkDistQ`: polynomial-time samplable universal
  `pK^t`-sampling pair distribution `Q_{⟨n + 1, t⟩}` (`sec_SoI.tex:234`) padded to length `M`.
* `pkExactDen`, `pkExactNum`, `pkExactSndNum`: exact rational formulas and computability for
  `pkDistQ` and its conditional probability `pairCondProb`.
* `pkDistQ_ge_two_pow_neg_pkAt`: lower bound `Q_M(x', y') ≥ Ω(1/M) * 2^(-pK^t(x, y))`.
* `exists_kPlain_le_neg_logb_pkDistQ_of_checkBad`: general lower-semicomputable Levin coding
  lemma for computable monotone-approximated `REPred` error families over `pkDistQ`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Unpadding invariance for unconditional `rk` -/

theorem exists_rk_unpadBits :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (T t' N n₁ : ℕ) (x : List Bool),
        x.length = n₁ → n₁ ≤ N →
        pSim.eval (T + N) ≤ t' →
        rk t' x ≤ rk T (padBits N x) + (c * (Nat.clog 2 (T + N + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun _ => []
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a => a.1.2.take a.1.1
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.const []
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits := by
    have hz : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hM : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    exact ComputableInPolyTime.bitsTakeWithInput hz hM
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pIn : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C (cL + 2)
  let pSim : Polynomial ℕ := p0.comp pIn + pL.comp pIn
  refine ⟨pSim, c0, fun m => ?_, fun a b hab => pSim.monotone_eval hab,
    fun T t' N n₁ x hx hn₁ ht' => ?_⟩
  · have h1 := hpL_ge (pIn.eval m)
    have h2 : m ≤ pIn.eval m := by
      simp [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; omega
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp]; omega
  · have hFO : FOut ((n₁, padBits N x), []) = x := by
      dsimp only [FOut]; rw [← hx, take_padBits]
    by_cases hbig : (N + cL : ℕ∞) < rk T (padBits N x)
    · have htL : pL.eval (x.length + ([] : List Bool).length) ≤ t' := by
        have h1 : pL.eval (x.length + ([] : List Bool).length) ≤ pL.eval (pIn.eval (T + N)) := by
          refine hpL_mono ?_
          simp only [List.length_nil, add_zero, pIn, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          omega
        have h2 : pL.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hrk : rk t' x ≤ (N + cL : ℕ) := by
        calc rk t' x ≤ condRKAt 1 t' x [] := condRKAt_mono_lam (by norm_num) _ _ _
          _ ≤ (x.length + cL : ℕ) := hlen x [] t' htL
          _ ≤ (N + cL : ℕ) := by exact_mod_cast (by omega : x.length + cL ≤ N + cL)
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : rk T (padBits N x) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (rk T (padBits N x)).toNat
      have hk_eq : rk T (padBits N x) = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ N + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + n₁ + k + ([] : List Bool).length ≤ pIn.eval (T + N) := by
        simp only [List.length_nil, add_zero, pIn, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have ht0 : p0.eval (T + n₁ + k + ([] : List Bool).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T (padBits N x) (FCond (n₁, [])) ≤ (k : ℕ∞) := by
        change rk T (padBits N x) ≤ (k : ℕ∞); rw [hk_eq]
      have hsim_res := hsim (lam := 2 / 3) (M := n₁) (T := T) (k := k) (t' := t')
        (a := padBits N x) (y' := []) hcond_le ht0
      rw [hFO] at hsim_res
      have hc_le : c0 * (Nat.clog 2 (T + n₁ + 2) + 1) ≤ c0 * (Nat.clog 2 (T + N + 2) + 1) :=
        Nat.mul_le_mul_left c0 (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
      rw [rk_eq, rkAt_eq]
      change condRKAt (2 / 3) t' x [] ≤
        condRKAt (2 / 3) T (padBits N x) [] + (c0 * (Nat.clog 2 (T + N + 2) + 1) : ℕ)
      have hk_eq' : condRKAt (2 / 3) T (padBits N x) [] = (k : ℕ∞) := hk_eq
      rw [hk_eq']
      exact hsim_res.trans (add_le_add le_rfl (Nat.cast_le.mpr hc_le))

/-! ### Computability and enumerating binary strings -/

theorem primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, pow_succ']

theorem computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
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

/-- Exact rational addition `(u₁/u₂) + (v₁/v₂)` represented as numerator-denominator pairs. -/
def ratAdd (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * v.2 + v.1 * u.2, u.2 * v.2)

theorem ratAdd_pos {u v : ℕ × ℕ} (hu : 0 < u.2) (hv : 0 < v.2) : 0 < (ratAdd u v).2 :=
  Nat.mul_pos hu hv

theorem ratAdd_val {u v : ℕ × ℕ} (hu : 0 < u.2) (hv : 0 < v.2) :
    ((ratAdd u v).1 : ℝ) / ((ratAdd u v).2 : ℝ) =
      (u.1 : ℝ) / (u.2 : ℝ) + (v.1 : ℝ) / (v.2 : ℝ) := by
  have hu' : (u.2 : ℝ) ≠ 0 := by positivity
  have hv' : (v.2 : ℝ) ≠ 0 := by positivity
  simp only [ratAdd, Nat.cast_add, Nat.cast_mul]
  field_simp [hu', hv']

theorem computable_ratAdd : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ratAdd p.1 p.2) := by
  have h11 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Computable.fst.comp Computable.fst
  have h12 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Computable.snd.comp Computable.fst
  have h21 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Computable.fst.comp Computable.snd
  have h22 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
  exact Computable.pair
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp h11 h22)
      (Primrec.nat_mul.to_comp.comp h21 h12))
    (Primrec.nat_mul.to_comp.comp h12 h22)

/-- Complete list of all binary strings of exact length `n`. -/
def allBitsQ : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitsQ n).map (false :: ·) ++ (allBitsQ n).map (true :: ·)

/-- Complete list of all binary strings of length at most `n`. -/
def allBitsUpToQ : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => allBitsUpToQ n ++ allBitsQ (n + 1)

theorem mem_allBitsQ_iff {n : ℕ} {x : List Bool} :
    x ∈ allBitsQ n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [allBitsQ]
  | succ n ih =>
    simp only [allBitsQ, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases x with
      | nil => simp at hlen
      | cons b u =>
        have hu : u ∈ allBitsQ n := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

theorem mem_allBitsUpToQ_iff {n : ℕ} {x : List Bool} :
    x ∈ allBitsUpToQ n ↔ x.length ≤ n := by
  induction n with
  | zero => simp [allBitsUpToQ]
  | succ n ih =>
    simp only [allBitsUpToQ, List.mem_append, ih, mem_allBitsQ_iff]
    omega

theorem nodup_allBitsQ (n : ℕ) : (allBitsQ n).Nodup := by
  induction n with
  | zero => simp [allBitsQ]
  | succ n ih =>
    simp only [allBitsQ, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), fun a ha b hb => ?_⟩
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
    simp

theorem length_allBitsQ (n : ℕ) : (allBitsQ n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBitsQ]
  | succ n ih => simp only [allBitsQ, List.length_append, List.length_map, ih, pow_succ]; omega

theorem primrec_allBitsQ : Primrec allBitsQ := by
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
  | succ n ih => simp [allBitsQ, ih]

theorem primrec_allBitsUpToQ : Primrec allBitsUpToQ := by
  have hstep : Primrec₂ (fun (n : ℕ) (acc : List (List Bool)) => acc ++ allBitsQ (n + 1)) :=
    Primrec.to₂ (Primrec.list_append.comp Primrec.snd
      (primrec_allBitsQ.comp (Primrec.succ.comp Primrec.fst)))
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [allBitsUpToQ, ih]

private lemma sum_allBitsQ_indicator_eq_uniformList {n : ℕ} (P : List Bool → ℝ≥0∞) :
    ((allBitsQ n).map P).sum = ∑' u : List Bool, if u.length = n then P u else 0 := by
  have h1 : ∑' u : List Bool, (if u.length = n then P u else 0) =
      ∑ u ∈ (allBitsQ n).toFinset, P u := by
    rw [tsum_eq_sum (s := (allBitsQ n).toFinset)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp [mem_allBitsQ_iff.mp (List.mem_toFinset.mp hu)]
    · intro u hu
      have hne : u.length ≠ n := fun h => hu (List.mem_toFinset.mpr (mem_allBitsQ_iff.mpr h))
      simp [hne]
  rw [h1, List.sum_toFinset _ (nodup_allBitsQ n)]

theorem telescoping_inv_prod_q (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 1) * (n + 2) : ℕ) : ℝ) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring

/-! ### Computable check for `condRK t x y` and `rk t x` -/

theorem computable_condRandRunFor :
    Computable (fun a : ((List Bool × List Bool) × List Bool) × ℕ =>
      condRandRunFor a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  have hIn : Computable (encPair (encPair (encPair encBits encBits) encBits) encUnary) :=
    computable_encPair
      (computable_encPair (computable_encPair Computable.id Computable.id) Computable.id)
      computable_encUnary
  exact computableInPolyTime_condRandRunFor.isComputable.computable_option_bits hIn

private lemma computable_decEq_q {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable₂ (fun u v : α => decide (u = v)) :=
  (PrimrecPred.decide Primrec.eq).to_comp

/-- Number of random coin strings of length `t` on which program `p` with auxiliary input `y`
outputs `x`. -/
noncomputable def randCountFor (p y : List Bool) (t : ℕ) (x : List Bool) : ℕ :=
  (allBitsQ t).foldl (fun acc r =>
    if condRandRunFor p y r t = some x then acc + 1 else acc) 0

theorem randCountFor_foldl (p y : List Bool) (t : ℕ) (x : List Bool) (l : List (List Bool))
    (acc : ℕ) :
    l.foldl (fun a r => if condRandRunFor p y r t = some x then a + 1 else a) acc =
      acc + (l.map fun r => if condRandRunFor p y r t = some x then 1 else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons r tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> omega

theorem randProb_eq_randCountFor (p y : List Bool) (t : ℕ) (x : List Bool) :
    randProb p y t x = (randCountFor p y t x : ℝ) / (2 : ℝ) ^ t := by
  have henn :
      ((BitString.uniformList t).map fun r => decide (condRandRunFor p y r t = some x)) true =
      ((randCountFor p y t x : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ t := by
    rw [PMF.map_apply]
    have hsum : (∑' r : List Bool, if true = decide (condRandRunFor p y r t = some x) then
        BitString.uniformList t r else 0) =
        ((allBitsQ t).map fun r =>
          if condRandRunFor p y r t = some x then (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ t else 0).sum := by
      rw [sum_allBitsQ_indicator_eq_uniformList]
      refine tsum_congr fun r => ?_
      by_cases hr : r.length = t
      · have hval : BitString.uniformList t r = 1 / (2 : ℝ≥0∞) ^ t := by
          let u0 := BitString.ofList t r
          have hu0 : r = List.ofFn u0 := (BitString.ofFn_ofList hr).symm
          rw [BitString.uniformList, PMF.map_apply, tsum_eq_single u0]
          · simp [← hu0, PMF.uniformOfFintype_apply, one_div]
          · intro u hu
            have hne : r ≠ List.ofFn u := fun h => hu (List.ofFn_injective (hu0.symm.trans h)).symm
            simp [hne]
        by_cases hc : condRandRunFor p y r t = some x
        · simp [hr, hc, hval]
        · simp [hr, hc]
      · have hsupp : r ∉ (BitString.uniformList t).support := fun h =>
          hr (BitString.length_of_mem_support_uniformList h)
        have h0 : BitString.uniformList t r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [hr, h0]
    have hsum' :
        (∑' (a : List Bool), @ite ℝ≥0∞ (true = decide (condRandRunFor p y a t = some x))
          (Classical.propDecidable _) (BitString.uniformList t a) 0) =
        ((allBitsQ t).map fun r =>
          if condRandRunFor p y r t = some x then (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ t else 0).sum := by
      convert hsum
    rw [hsum']
    have hcnt : randCountFor p y t x =
        ((allBitsQ t).map fun r => if condRandRunFor p y r t = some x then 1 else 0).sum := by
      simpa [randCountFor] using randCountFor_foldl p y t x (allBitsQ t) 0
    rw [hcnt]
    induction (allBitsQ t) with
    | nil => simp
    | cons r tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hc : condRandRunFor p y r t = some x
      · simp only [hc, ↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [← ENNReal.add_div]
      · simp [hc]
  rw [randProb_eq]
  rw [henn, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

theorem computable_randCountFor :
    Computable (fun a : ((List Bool × List Bool) × ℕ) × List Bool =>
      randCountFor a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  have hlist :
      Computable (fun a : ((List Bool × List Bool) × ℕ) × List Bool => allBitsQ a.1.2) :=
    primrec_allBitsQ.to_comp.comp (Computable.snd.comp Computable.fst)
  have hstep : Computable₂
      (fun (a : ((List Bool × List Bool) × ℕ) × List Bool) (accr : ℕ × List Bool) =>
        if condRandRunFor a.1.1.1 a.1.1.2 accr.2 a.1.2 = some a.2 then accr.1 + 1 else accr.1) := by
    have ha : Computable
        (Prod.fst : (((List Bool × List Bool) × ℕ) × List Bool) × (ℕ × List Bool) →
          ((List Bool × List Bool) × ℕ) × List Bool) := Computable.fst
    have haccr : Computable
        (Prod.snd : (((List Bool × List Bool) × ℕ) × List Bool) × (ℕ × List Bool) →
          ℕ × List Bool) := Computable.snd
    have hp := Computable.fst.comp (Computable.fst.comp (Computable.fst.comp ha))
    have hy := Computable.snd.comp (Computable.fst.comp (Computable.fst.comp ha))
    have ht := Computable.snd.comp (Computable.fst.comp ha)
    have hx := Computable.snd.comp ha
    have hr := Computable.snd.comp haccr
    have hacc := Computable.fst.comp haccr
    have harg := Computable.pair (Computable.pair (Computable.pair hp hy) hr) ht
    have hrun : Computable
        (fun q : (((List Bool × List Bool) × ℕ) × List Bool) × (ℕ × List Bool) =>
          condRandRunFor q.1.1.1.1 q.1.1.1.2 q.2.2 q.1.1.2) :=
      (computable_condRandRunFor.comp harg).of_eq fun _ => rfl
    have hcond : Computable
        (fun q : (((List Bool × List Bool) × ℕ) × List Bool) × (ℕ × List Bool) =>
          decide (condRandRunFor q.1.1.1.1 q.1.1.1.2 q.2.2 q.1.1.2 = some q.1.2)) :=
      ((computable_decEq_q (α := Option (List Bool))).comp hrun
        (Computable.option_some.comp hx)).of_eq fun _ => rfl
    exact (Computable.cond hcond (Primrec.succ.to_comp.comp hacc) hacc).of_eq fun q => by
      dsimp only
      split_ifs with h <;> simp [h]
  exact (computable_list_foldl hlist (Computable.const 0) hstep).of_eq fun _ => by
    simp [randCountFor]

theorem two_thirds_le_randProb_iff (p y : List Bool) (t : ℕ) (x : List Bool) :
    (2 / 3 : ℝ) ≤ randProb p y t x ↔ 2 * 2 ^ t ≤ 3 * randCountFor p y t x := by
  rw [randProb_eq_randCountFor]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpow]
  norm_cast
  rw [mul_comm (randCountFor p y t x) 3]

/-- Boolean decision procedure checking whether `condRK t x y ≤ B` by enumerating all programs
up to length `B`. -/
noncomputable def condRKLeBool (t : ℕ) (x y : List Bool) (B : ℕ) : Bool :=
  (allBitsUpToQ B).foldl (fun acc p =>
    acc || decide (2 * 2 ^ t ≤ 3 * randCountFor p y t x)) false

theorem condRKLeBool_foldl (t : ℕ) (x y : List Bool) (l : List (List Bool)) (acc : Bool) :
    l.foldl (fun a p => a || decide (2 * 2 ^ t ≤ 3 * randCountFor p y t x)) acc =
      (acc || decide (∃ p ∈ l, 2 * 2 ^ t ≤ 3 * randCountFor p y t x)) := by
  induction l generalizing acc with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    cases acc <;> by_cases h : 2 * 2 ^ t ≤ 3 * randCountFor p y t x <;> simp [h]

theorem condRKLeBool_eq_true_iff (t : ℕ) (x y : List Bool) (B : ℕ) :
    condRKLeBool t x y B = true ↔ condRK t x y ≤ (B : ℕ∞) := by
  unfold condRKLeBool
  rw [condRKLeBool_foldl, Bool.false_or, decide_eq_true_eq]
  change (∃ p ∈ allBitsUpToQ B, 2 * 2 ^ t ≤ 3 * randCountFor p y t x) ↔
    condRKAt (2 / 3) t x y ≤ B
  rw [condRKAt_le_natCast_iff]
  simp only [mem_allBitsUpToQ_iff, two_thirds_le_randProb_iff]

private theorem computable_condRKLeStep :
    Computable₂ (fun (a : (ℕ × List Bool) × (List Bool × ℕ)) (ap : Bool × List Bool) =>
      ap.1 || decide (2 * 2 ^ a.1.1 ≤ 3 * randCountFor ap.2 a.2.1 a.1.1 a.1.2)) := by
  have ha : Computable
      (Prod.fst : ((ℕ × List Bool) × (List Bool × ℕ)) × (Bool × List Bool) →
        (ℕ × List Bool) × (List Bool × ℕ)) := Computable.fst
  have hap : Computable
      (Prod.snd : ((ℕ × List Bool) × (List Bool × ℕ)) × (Bool × List Bool) →
        Bool × List Bool) := Computable.snd
  have hacc := Computable.fst.comp hap
  have hp := Computable.snd.comp hap
  have ht := Computable.fst.comp (Computable.fst.comp ha)
  have hx := Computable.snd.comp (Computable.fst.comp ha)
  have hy := Computable.fst.comp (Computable.snd.comp ha)
  have harg := Computable.pair (Computable.pair (Computable.pair hp hy) ht) hx
  have hr := (computable_randCountFor.comp harg).of_eq fun _ => rfl
  have hlhs := Primrec.nat_mul.to_comp.comp (Computable.const 2) (primrec_pow2.to_comp.comp ht)
  have hrhs := Primrec.nat_mul.to_comp.comp (Computable.const 3) hr
  have hle : Computable
      (fun q : ((ℕ × List Bool) × (List Bool × ℕ)) × (Bool × List Bool) =>
        decide (2 * 2 ^ q.1.1.1 ≤ 3 * randCountFor q.2.2 q.1.2.1 q.1.1.1 q.1.1.2)) :=
    ((PrimrecPred.decide Primrec.nat_le).to_comp.comp (Computable.pair hlhs hrhs)).of_eq
      fun _ => rfl
  exact (Primrec.or.to_comp.comp hacc hle).of_eq fun _ => rfl

theorem computable_condRKLeBool :
    Computable (fun a : (ℕ × List Bool) × (List Bool × ℕ) =>
      condRKLeBool a.1.1 a.1.2 a.2.1 a.2.2) := by
  have hlist : Computable (fun a : (ℕ × List Bool) × (List Bool × ℕ) => allBitsUpToQ a.2.2) :=
    primrec_allBitsUpToQ.to_comp.comp (Computable.snd.comp Computable.snd)
  exact (computable_list_foldl hlist (Computable.const false) computable_condRKLeStep).of_eq
    fun _ => by simp [condRKLeBool]

/-! ### Universal `pK^t`-sampling pair distribution `pkDistQ` (`sec_SoI.tex:234`) -/

/-- Additive constant bounding plain Kolmogorov complexity `kPlain x ≤ |x| + pkKPlainLenConst`. -/
noncomputable def pkKPlainLenConst : ℕ :=
  Classical.choose exists_kPlain_le_length_add

theorem kPlain_le_length_add_pkConst (x : List Bool) :
    kPlain x ≤ (x.length + pkKPlainLenConst : ℕ) :=
  Classical.choose_spec exists_kPlain_le_length_add x

/-- Program-length cutoff `4 * (M.unpair.1 - 1) + pkKPlainLenConst + 3` for the universal `pK^t`
sampler `pkSamplerQ`. -/
@[expose] noncomputable def pkBound (M : ℕ) : ℕ :=
  4 * (M.unpair.1 - 1) + pkKPlainLenConst + 3

@[fun_prop]
theorem computableInPolyTime_pkBound : ComputableInPolyTime pkBound encUnary encUnary := by
  unfold pkBound
  fun_prop

theorem pkBound_spec (n t : ℕ) :
    pkBound (Nat.pair (n + 1) t) = 4 * n + pkKPlainLenConst + 3 := by
  simp [pkBound, Nat.unpair_pair]

/-- Exact deterministic decoding map inside `pkSamplerQ`: given `(n, t, prog, r)`, simulates
`condRandRunFor prog [] r t`; if it outputs `encPair encBits encBits (u, v)` with `|u| = |v| = n`,
pads `(u, v)` to `M :=
  Nat.pair (n + 1) t`; otherwise outputs `(replicate M false, replicate M false)`. -/
def pkExactOut (n t : ℕ) (prog r : List Bool) : List Bool × List Bool :=
  let M := Nat.pair (n + 1) t
  match condRandRunFor prog [] r t with
  | none => (List.replicate M false, List.replicate M false)
  | some z =>
    let u := unframe z
    let v := dropFrame z
    if u.length = n ∧ v.length = n ∧ encPair encBits encBits (u, v) = z then
      (padBits M u, padBits M v)
    else (List.replicate M false, List.replicate M false)

theorem pkExactOut_eq_padBits_of_condRandRunFor {n t : ℕ} {prog r x y : List Bool}
    (hx : x.length = n) (hy : y.length = n)
    (hrun : condRandRunFor prog [] r t = some (encPair encBits encBits (x, y))) :
    pkExactOut n t prog r = (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y) := by
  unfold pkExactOut
  rw [hrun]
  simp [hx, hy]

/-- Universal `pK^t`-sampling PPT algorithm `Q_M` (`sec_SoI.tex:234`). When `M.unpair.1 = 0`,
outputs the dummy all-false pair of length `M`; when `M = Nat.pair (n + 1) t`, runs random
programs `prog` of length `s < dyadicSize (pkBound M)` on `t` random coins and extracts
`(u, v) ∈ {0,1}^n × {0,1}^n` padded to length `M`. -/
noncomputable def pkSamplerQ (M : ℕ) : ProbComp (List Bool × List Bool) := do
  let s ← ProbComp.sampleDyadicIndex (pkBound M)
  let prog ← BitString.sampleList s
  let r ← BitString.sampleList M.unpair.2
  pure <|
    if M.unpair.1 = 0 then (List.replicate M false, List.replicate M false)
    else pkExactOut (M.unpair.1 - 1) M.unpair.2 prog r

/-- The probability distribution family `{Q_M}` induced by `pkSamplerQ`. -/
noncomputable def pkDistQ (M : ℕ) : PMF (List Bool × List Bool) :=
  ProbComp.eval (pkSamplerQ M)

private def pkSomeBranch (Mn : ℕ × ℕ) (z : List Bool) : List Bool × List Bool :=
  let u := unframe z
  let v := dropFrame z
  if u.length = Mn.2 ∧ v.length = Mn.2 ∧ encPair encBits encBits (u, v) = z then
    (padBits Mn.1 u, padBits Mn.1 v)
  else (List.replicate Mn.1 false, List.replicate Mn.1 false)

private theorem computableInPolyTime_pkSomeBranch :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => pkSomeBranch p.1 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encPair encBits encBits) := by
  let E := encPair (encPair encUnary encUnary) encBits
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) E encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) E encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) E encBits := by fun_prop
  have hu := ComputableInPolyTime.unframe.comp hz
  have hv := ComputableInPolyTime.dropFrame.comp hz
  have hpad : ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encUnary encBits)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst encUnary encBits)
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))))
  have hcond1 := ComputableInPolyTime.unary_eq' (ComputableInPolyTime.length_bits.comp hu) hn
  have hcond2 := ComputableInPolyTime.unary_eq' (ComputableInPolyTime.length_bits.comp hv) hn
  have hpairUV : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => encPair encBits encBits (unframe p.2, dropFrame p.2))
      E encBits :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hu) hv)
      (fun _ => by simp [encPair_apply])
  have hcond3 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => encPair encBits encBits (unframe p.2, dropFrame p.2) == p.2)
      E encBool :=
    ComputableInPolyTime.beq hpairUV hz
  have hcond := ComputableInPolyTime.bool_and.comp
    (hcond1.prod (ComputableInPolyTime.bool_and.comp (hcond2.prod hcond3)))
  have hthen := (hpad.comp (hM.prod hu)).prod (hpad.comp (hM.prod hv))
  have helse :=
    ((ComputableInPolyTime.bitsReplicate false).comp hM).prod
      ((ComputableInPolyTime.bitsReplicate false).comp hM)
  exact ComputableInPolyTime.of_enc_eq (hcond.ite hthen helse) fun p => by
    dsimp only [pkSomeBranch, Function.comp_apply]
    split_ifs with h1 h2 h2
    · rfl
    · simp_all
    · simp_all
    · rfl

theorem polySamplablePair_pkDistQ : PolySamplablePair pkDistQ := by
  refine ⟨fun M xy hxy => ?_, ⟨pkSamplerQ, ?_, fun _ => rfl⟩⟩
  · dsimp only [pkDistQ, pkSamplerQ] at hxy
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hxy
    rcases hxy with ⟨s, _, prog, _, r, _, hxy⟩
    subst hxy
    split_ifs with ha
    · simp
    · unfold pkExactOut
      have hnp : Nat.pair (M.unpair.1 - 1 + 1) M.unpair.2 = M := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha), Nat.pair_unpair]
      rw [hnp]
      have hnM : M.unpair.1 - 1 ≤ M := by
        have h1 : M.unpair.1 ≤ M := Nat.unpair_left_le M
        omega
      cases condRandRunFor prog [] r M.unpair.2 with
      | none => simp
      | some z =>
        dsimp only
        split_ifs with huv
        · have huM : (unframe z).length ≤ M := huv.1.symm ▸ hnM
          have hvM : (dropFrame z).length ≤ M := huv.2.1.symm ▸ hnM
          simp [length_padBits huM, length_padBits hvM]
        · simp
  · refine IsPPTOn.bind_with (isPPTOn_sampleDyadicIndex computableInPolyTime_pkBound) ?_
    have hs : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.snd encUnary encUnary
    refine IsPPTOn.bind_with hs.sampleList ?_
    have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1.unpair.2)
        (encPair (encPair encUnary encUnary) encBits) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.unary_unpair'
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)))
    refine IsPPTOn.bind_with ht.sampleList ?_
    refine ComputableInPolyTime.isPPTOn ?_
    let EIn := encPair (encPair (encPair encUnary encUnary) encBits) encBits
    have hM : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List Bool) × List Bool) => q.1.1.1)
        EIn encUnary := by fun_prop
    have hprog : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List Bool) × List Bool) => q.1.2)
        EIn encBits := by fun_prop
    have hr : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List Bool) × List Bool) => q.2)
        EIn encBits := by fun_prop
    have h_u := ComputableInPolyTime.unary_unpair' hM
    have h_u1 := (ComputableInPolyTime.fst encUnary encUnary).comp h_u
    have h_u2 := (ComputableInPolyTime.snd encUnary encUnary).comp h_u
    have hn := ComputableInPolyTime.unary_sub' h_u1 (ComputableInPolyTime.const 1)
    have hdummy :=
      (ComputableInPolyTime.bitsReplicate false).comp hM |>.prod
        ((ComputableInPolyTime.bitsReplicate false).comp hM)
    have hM' : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List Bool) × List Bool) =>
          Nat.pair ((q.1.1.1.unpair.1 - 1) + 1) q.1.1.1.unpair.2) EIn encUnary := by
      let f1 := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
      exact ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.unary_lt' f1 h_u2).ite_decide
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h_u2 h_u2) f1)
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' f1 f1) f1) h_u2))
        (fun q => by simp [Nat.pair])
    have hrun := computableInPolyTime_condRandRunFor.comp
      (((hprog.prod (ComputableInPolyTime.const [])).prod hr).prod h_u2)
    have hnone :=
      (ComputableInPolyTime.bitsReplicate false).comp hM' |>.prod
        ((ComputableInPolyTime.bitsReplicate false).comp hM')
    let gMn : (((ℕ × ℕ) × List Bool) × List Bool) → ℕ × ℕ := fun q =>
      (Nat.pair ((q.1.1.1.unpair.1 - 1) + 1) q.1.1.1.unpair.2, q.1.1.1.unpair.1 - 1)
    let branchFn : (((ℕ × ℕ) × List Bool) × List Bool) → List Bool → List Bool × List Bool :=
      fun q z => pkSomeBranch (gMn q) z
    have hsome : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List Bool) × List Bool)) × List Bool => branchFn p.1 p.2)
        (encPair EIn encBits) (encPair encBits encBits) :=
      computableInPolyTime_pkSomeBranch.comp
        (((hM'.comp (ComputableInPolyTime.fst EIn encBits)).prod
          (hn.comp (ComputableInPolyTime.fst EIn encBits))).prod
          (ComputableInPolyTime.snd EIn encBits))
    have hexact := ComputableInPolyTime.optionElimWithInput hrun hnone hsome
    have hzero := ComputableInPolyTime.unary_eq' h_u1 (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.of_enc_eq (hzero.ite_decide hdummy hexact) fun q => by
      dsimp only [branchFn, gMn]
      by_cases h0 : q.1.1.1.unpair.1 = 0
      · simp [h0]
      · simp only [Function.comp_apply, h0, ↓reduceIte, pkExactOut]
        cases condRandRunFor q.1.2 [] q.2 q.1.1.1.unpair.2 with
        | none => rfl
        | some z => rfl

/-! ### Exact rational formulas and computability for `pkDistQ` -/

/-- Exact common denominator `S * 2^(S + t)` for `pkDistQ (Nat.pair (n + 1) t)`. -/
noncomputable def pkExactDen (n t : ℕ) : ℕ :=
  let S := dyadicSize (pkBound (Nat.pair (n + 1) t))
  S * 2 ^ (S + t)

theorem pkExactDen_pos (n t : ℕ) : 0 < pkExactDen n t := by
  unfold pkExactDen
  exact Nat.mul_pos (dyadicSize_pos _) (pow_pos (by omega) _)

/-- Exact numerator count for the probability `pkDistQ (Nat.pair (n + 1) t) (x', y')`. -/
noncomputable def pkExactNum (n t : ℕ) (x' y' : List Bool) : ℕ :=
  let S := dyadicSize (pkBound (Nat.pair (n + 1) t))
  (List.range S).foldl (fun acc s =>
    acc + 2 ^ (S - s) * ((allBitsQ s).foldl (fun accP prog =>
      accP + ((allBitsQ t).foldl (fun accR r =>
        if pkExactOut n t prog r = (x', y') then accR + 1 else accR) 0)) 0)) 0

/-- Exact numerator count for the marginal probability of `y'` under `pkDistQ`. -/
noncomputable def pkExactSndNum (n t : ℕ) (y' : List Bool) : ℕ :=
  let S := dyadicSize (pkBound (Nat.pair (n + 1) t))
  (List.range S).foldl (fun acc s =>
    acc + 2 ^ (S - s) * ((allBitsQ s).foldl (fun accP prog =>
      accP + ((allBitsQ t).foldl (fun accR r =>
        if (pkExactOut n t prog r).2 = y' then accR + 1 else accR) 0)) 0)) 0

private lemma pkExact_foldR_eq {α : Type*} [DecidableEq α] (g : List Bool → α) (a : α)
    (l : List (List Bool)) (acc : ℕ) :
    l.foldl (fun k r => if g r = a then k + 1 else k) acc =
      acc + (l.map fun r => if g r = a then 1 else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons r tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> omega

private lemma pkExact_foldP_eq {α : Type*} [DecidableEq α] (g : List Bool → List Bool → α)
    (a : α) (t : ℕ) (l : List (List Bool)) (acc : ℕ) :
    l.foldl (fun k prog =>
      k + ((allBitsQ t).foldl (fun kR r => if g prog r = a then kR + 1 else kR) 0)) acc =
      acc + (l.map fun prog =>
        ((allBitsQ t).map fun r => if g prog r = a then 1 else 0).sum).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons prog tl ih =>
    conv_lhs => rw [List.foldl_cons, pkExact_foldR_eq, zero_add]
    rw [ih, List.map_cons, List.sum_cons]
    omega

private lemma pkExact_foldS_eq (f : ℕ → ℕ) (l : List ℕ) (acc : ℕ) :
    l.foldl (fun k s => k + f s) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons s tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma list_map_range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma uniformList_apply_eq (k : ℕ) (u : List Bool) :
    BitString.uniformList k u = if u.length = k then 1 / (2 : ℝ≥0∞) ^ k else 0 := by
  by_cases hu : u.length = k
  · rw [ite_eq_left_iff.mpr fun h => absurd hu h]
    let u0 := BitString.ofList k u
    have hu0 : u = List.ofFn u0 := (BitString.ofFn_ofList hu).symm
    rw [BitString.uniformList, PMF.map_apply, tsum_eq_single u0]
    · simp [← hu0, PMF.uniformOfFintype_apply, one_div]
    · intro v hv
      have hne : u ≠ List.ofFn v := fun h => hv (List.ofFn_injective (hu0.symm.trans h)).symm
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hu]
    have hsupp : u ∉ (BitString.uniformList k).support := fun h =>
      hu (BitString.length_of_mem_support_uniformList h)
    exact (PMF.apply_eq_zero_iff _ _).mpr hsupp

private lemma tsum_uniformList_mul (k : ℕ) (f : List Bool → ℝ≥0∞) :
    (∑' u : List Bool, BitString.uniformList k u * f u) =
      ((allBitsQ k).map f).sum / (2 : ℝ≥0∞) ^ k := by
  have h1 : (fun u : List Bool => BitString.uniformList k u * f u) =
      fun u => if u.length = k then f u / (2 : ℝ≥0∞) ^ k else 0 := by
    funext u
    rw [uniformList_apply_eq]
    by_cases h : u.length = k <;> simp [h, div_eq_mul_inv, mul_comm]
  rw [h1, ← sum_allBitsQ_indicator_eq_uniformList (fun u => f u / (2 : ℝ≥0∞) ^ k)]
  clear * -
  induction (allBitsQ k) with
  | nil => simp
  | cons u tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [div_eq_mul_inv, add_mul]

private lemma ennreal_div_div_pow (a : ℝ≥0∞) {b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) :
    a / b / c = a / (c * b) := by
  simp only [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [ENNReal.mul_inv (Or.inr hbtop) (Or.inr hb0), mul_comm]

private lemma pmf_map_pure {α β : Type*} (f : α → β) (x : α) :
    PMF.map f (PMF.pure x) = PMF.pure (f x) :=
  PMF.ext fun b => by
    rw [PMF.map_apply, tsum_eq_single x]
    · simp [PMF.pure_apply]
    · intro a ha; simp [PMF.pure_apply, ha]

private lemma pkDistQ_eval_fold_eq {α : Type*} [DecidableEq α]
    (n t : ℕ) (proj : List Bool × List Bool → α) (a : α) :
    ((pkDistQ (Nat.pair (n + 1) t)).map proj a).toReal =
      (((let S := dyadicSize (pkBound (Nat.pair (n + 1) t))
        (List.range S).foldl (fun acc s =>
          acc + 2 ^ (S - s) * ((allBitsQ s).foldl (fun accP prog =>
            accP + ((allBitsQ t).foldl (fun accR r =>
              if proj (pkExactOut n t prog r) = a then accR + 1 else accR) 0)) 0)) 0) : ℕ) : ℝ) /
        (pkExactDen n t : ℝ) := by
  classical
  let M := Nat.pair (n + 1) t
  let S := dyadicSize (pkBound M)
  have hunp1 : M.unpair.1 = n + 1 := by simp [M, Nat.unpair_pair]
  have hunp2 : M.unpair.2 = t := by simp [M, Nat.unpair_pair]
  have hmap_eq : (pkDistQ M).map proj a =
      ∑ s : Fin S, ((1 : ℝ≥0∞) / S) *
        ∑' prog : List Bool, BitString.uniformList s.val prog *
          ∑' r : List Bool, BitString.uniformList t r *
            (if a = proj (pkExactOut n t prog r) then (1 : ℝ≥0∞) else 0) := by
    dsimp only [pkDistQ, pkSamplerQ]
    simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.map_bind, pmf_map_pure, PMF.bind_map, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, one_div, hunp1, hunp2,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PMF.pure_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [S]
    refine congrArg ((↑(dyadicSize (pkBound M)) : ℝ≥0∞)⁻¹ * ·) ?_
    refine tsum_congr fun prog => ?_
    refine congrArg (BitString.uniformList s.val prog * ·) ?_
    refine tsum_congr fun r => ?_
    split_ifs <;> simp
  let term : ℕ → ℕ := fun s =>
    ((allBitsQ s).foldl (fun accP prog =>
      accP + ((allBitsQ t).foldl (fun accR r =>
        if proj (pkExactOut n t prog r) = a then accR + 1 else accR) 0)) 0)
  have hterm_eq : ∀ s : ℕ,
      (∑' prog : List Bool, BitString.uniformList s prog *
        ∑' r : List Bool, BitString.uniformList t r *
          (if a = proj (pkExactOut n t prog r) then (1 : ℝ≥0∞) else 0)) =
      (term s : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ s * (2 : ℝ≥0∞) ^ t) := by
    intro s
    have hinner : ∀ prog, (∑' r : List Bool, BitString.uniformList t r *
        (if a = proj (pkExactOut n t prog r) then (1 : ℝ≥0∞) else 0)) =
        (((allBitsQ t).map fun r => if proj (pkExactOut n t prog r) = a then 1 else 0).sum : ℕ) /
          (2 : ℝ≥0∞) ^ t := by
      intro prog
      rw [tsum_uniformList_mul]
      congr 1
      clear * -
      induction (allBitsQ t) with
      | nil => simp
      | cons r tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        congr 1
        by_cases h : proj (pkExactOut n t prog r) = a
        · simp [h]
        · simp [h, Ne.symm h]
    simp_rw [hinner]
    rw [tsum_uniformList_mul]
    have hlist_div :
        ((allBitsQ s).map fun prog =>
          (((allBitsQ t).map fun r => if proj (pkExactOut n t prog r) = a then 1 else 0).sum :
            ℕ) / (2 : ℝ≥0∞) ^ t).sum =
        (term s : ℝ≥0∞) / (2 : ℝ≥0∞) ^ t := by
      dsimp only [term]
      rw [pkExact_foldP_eq, zero_add]
      clear * -
      induction (allBitsQ s) with
      | nil => simp
      | cons prog tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [ih]
        simp only [div_eq_mul_inv, add_mul]
    rw [hlist_div, ennreal_div_div_pow _ (pow_ne_zero _ (by norm_num))
      (ENNReal.pow_ne_top (by norm_num))]
  have hsum_enn : (pkDistQ M).map proj a =
      (((List.range S).foldl (fun acc s => acc + 2 ^ (S - s) * term s) 0 : ℕ) : ℝ≥0∞) /
        (pkExactDen n t : ℝ≥0∞) := by
    rw [hmap_eq]
    simp_rw [hterm_eq]
    have hfin_eq : ∀ s : Fin S,
        ((1 : ℝ≥0∞) / S) * ((term s.val : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t)) =
        ((2 ^ (S - s.val) * term s.val : ℕ) : ℝ≥0∞) / (pkExactDen n t : ℝ≥0∞) := by
      intro s
      have hsS : s.val ≤ S := s.isLt.le
      have hden_eq : (pkExactDen n t : ℝ≥0∞) =
          (S : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t) * (2 : ℝ≥0∞) ^ (S - s.val) := by
        have hnat : pkExactDen n t = S * (2 ^ s.val * 2 ^ t) * 2 ^ (S - s.val) := by
          unfold pkExactDen
          dsimp only [M, S]
          calc dyadicSize (pkBound (Nat.pair (n + 1) t)) *
                2 ^ (dyadicSize (pkBound (Nat.pair (n + 1) t)) + t)
              = dyadicSize (pkBound (Nat.pair (n + 1) t)) *
                  (2 ^ (s.val + (dyadicSize (pkBound (Nat.pair (n + 1) t)) - s.val)) * 2 ^ t) := by
                rw [Nat.add_sub_of_le hsS, pow_add]
            _ = _ := by rw [pow_add]; ring
        exact_mod_cast hnat
      have h2ne0 : (2 : ℝ≥0∞) ^ (S - s.val) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2netop : (2 : ℝ≥0∞) ^ (S - s.val) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have hprod0 : (2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
      have hprodtop : (2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
      have hmul_div :
          ((1 : ℝ≥0∞) / S) * ((term s.val : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t)) =
          (term s.val : ℝ≥0∞) / ((S : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s.val * (2 : ℝ≥0∞) ^ t)) := by
        simp only [div_eq_mul_inv, one_mul]
        rw [ENNReal.mul_inv (Or.inr hprodtop) (Or.inr hprod0), mul_left_comm]
      rw [hmul_div, hden_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_comm ((2 : ℝ≥0∞) ^ (S - s.val)) _]
      exact (ENNReal.mul_div_mul_right _ _ h2ne0 h2netop).symm
    rw [Finset.sum_congr rfl fun s _ => hfin_eq s]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    congr 1
    rw [pkExact_foldS_eq, zero_add]
    have hmap_sum : ((List.range S).map fun s => 2 ^ (S - s) * term s).sum =
        ∑ s : Fin S, 2 ^ (S - s.val) * term s.val := by
      rw [list_map_range_sum_nat, Fin.sum_univ_eq_sum_range (fun s => 2 ^ (S - s) * term s)]
    rw [← Nat.cast_sum, ← hmap_sum]
  rw [hsum_enn, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem pkDistQ_toReal_eq (n t : ℕ) (x' y' : List Bool) :
    (pkDistQ (Nat.pair (n + 1) t) (x', y')).toReal =
      (pkExactNum n t x' y' : ℝ) / (pkExactDen n t : ℝ) := by
  have h1 := pkDistQ_eval_fold_eq n t id (x', y')
  simpa [pkExactNum, PMF.map_id] using h1

theorem pkDistQ_snd_toReal_eq (n t : ℕ) (y' : List Bool) :
    (((pkDistQ (Nat.pair (n + 1) t)).map Prod.snd) y').toReal =
      (pkExactSndNum n t y' : ℝ) / (pkExactDen n t : ℝ) :=
  pkDistQ_eval_fold_eq n t Prod.snd y'

theorem pairCondProb_pkDistQ_eq (n t : ℕ) (x' y' : List Bool) :
    pairCondProb (pkDistQ (Nat.pair (n + 1) t)) x' y' =
      (pkExactNum n t x' y' : ℝ) / (pkExactSndNum n t y' : ℝ) := by
  rw [pairCondProb_eq]
  rw [pkDistQ_toReal_eq, pkDistQ_snd_toReal_eq]
  have hden : (pkExactDen n t : ℝ) ≠ 0 := by
    exact_mod_cast (pkExactDen_pos n t).ne'
  exact div_div_div_cancel_right₀ hden _ _

theorem computable_dyadicSize_pkBound :
    Computable (fun M : ℕ => dyadicSize (pkBound M)) :=
  (ComputableInPolyTime.unary_dyadicSize.comp computableInPolyTime_pkBound).isComputable.computable
    computable_encUnary Primrec.list_length.to_comp (fun b => by simp [encUnary_apply])

private theorem computable_replicate_false :
    Computable (fun n : ℕ => List.replicate n false) :=
  (ComputableInPolyTime.bitsReplicate false).isComputable.computable
    computable_encUnary Computable.id (fun _ => rfl)

private theorem computable_pkExactOut_some :
    Computable₂ (fun (a : ((ℕ × ℕ) × List Bool) × List Bool) (z : List Bool) =>
      let M := Nat.pair (a.1.1.1 + 1) a.1.1.2
      let u := unframe z
      let v := dropFrame z
      if u.length = a.1.1.1 ∧ v.length = a.1.1.1 ∧ encPair encBits encBits (u, v) = z then
        (padBits M u, padBits M v)
      else (List.replicate M false, List.replicate M false)) := by
  have ha : Computable
      (Prod.fst : (((ℕ × ℕ) × List Bool) × List Bool) × List Bool →
        ((ℕ × ℕ) × List Bool) × List Bool) := Computable.fst
  have hz : Computable
      (Prod.snd : (((ℕ × ℕ) × List Bool) × List Bool) × List Bool → List Bool) := Computable.snd
  have hn : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have ht : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hM : Computable
      (fun a : ((ℕ × ℕ) × List Bool) × List Bool => Nat.pair (a.1.1.1 + 1) a.1.1.2) :=
    Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have hunf : Computable unframe := ComputableInPolyTime.unframe.isComputable.computable_bits
  have hdrop : Computable dropFrame := ComputableInPolyTime.dropFrame.isComputable.computable_bits
  have hfr : Computable frame := ComputableInPolyTime.frame.isComputable.computable_bits
  have hpad : Computable (fun p : ℕ × List Bool => padBits p.1 p.2) :=
    (Primrec.list_append.to_comp.comp Computable.snd
      (computable_replicate_false.comp
        (Primrec.nat_sub.to_comp.comp Computable.fst
          (Primrec.list_length.to_comp.comp Computable.snd)))).of_eq fun _ => rfl
  have hu := hunf.comp hz
  have hv := hdrop.comp hz
  have hu_len := Primrec.list_length.to_comp.comp hu
  have hv_len := Primrec.list_length.to_comp.comp hv
  have hn' := hn.comp ha
  have hM' := hM.comp ha
  have hpairUV : Computable
      (fun q : (((ℕ × ℕ) × List Bool) × List Bool) × List Bool =>
        encPair encBits encBits (unframe q.2, dropFrame q.2)) :=
    (Primrec.list_append.to_comp.comp (hfr.comp hu) hv).of_eq fun q => by
      simp [encPair_apply]
  have hcond1 := (computable_decEq_q (α := ℕ)).comp hu_len hn'
  have hcond2 := (computable_decEq_q (α := ℕ)).comp hv_len hn'
  have hcond3 := (computable_decEq_q (α := List Bool)).comp hpairUV hz
  have hand : Computable₂ and := Primrec.and.to_comp
  have hcond := hand.comp hcond1 (hand.comp hcond2 hcond3)
  have hthen := Computable.pair (hpad.comp (Computable.pair hM' hu))
    (hpad.comp (Computable.pair hM' hv))
  have hdummy : Computable
      (fun a : ((ℕ × ℕ) × List Bool) × List Bool =>
        (List.replicate (Nat.pair (a.1.1.1 + 1) a.1.1.2) false,
          List.replicate (Nat.pair (a.1.1.1 + 1) a.1.1.2) false)) :=
    let hrep := computable_replicate_false.comp hM
    Computable.pair hrep hrep
  have helse := hdummy.comp ha
  exact (Computable.cond hcond hthen helse).of_eq fun q => by
    dsimp only
    split_ifs with h1 <;> simp_all

theorem computable_pkExactOut :
    Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool =>
      pkExactOut a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  have hn : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have ht : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hprog : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hr : Computable (fun a : ((ℕ × ℕ) × List Bool) × List Bool => a.2) := Computable.snd
  have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have harg := Computable.pair
    (Computable.pair (Computable.pair hprog (Computable.const ([] : List Bool))) hr) ht
  have hrun : Computable
      (fun a : ((ℕ × ℕ) × List Bool) × List Bool => condRandRunFor a.1.2 [] a.2 a.1.1.2) :=
    (computable_condRandRunFor.comp harg).of_eq fun _ => rfl
  have hdummy : Computable
      (fun a : ((ℕ × ℕ) × List Bool) × List Bool =>
        (List.replicate (Nat.pair (a.1.1.1 + 1) a.1.1.2) false,
          List.replicate (Nat.pair (a.1.1.1 + 1) a.1.1.2) false)) :=
    let hrep := computable_replicate_false.comp hM
    Computable.pair hrep hrep
  exact (Computable.option_casesOn hrun hdummy computable_pkExactOut_some).of_eq fun a => by
    dsimp only [pkExactOut]
    cases condRandRunFor a.1.2 [] a.2 a.1.1.2 <;> rfl

private def pkCountR (n t : ℕ) (x' y' prog : List Bool) : ℕ :=
  (allBitsQ t).foldl (fun accR r => if pkExactOut n t prog r = (x', y') then accR + 1 else accR) 0

private def pkCountP (n t : ℕ) (x' y' : List Bool) (s : ℕ) : ℕ :=
  (allBitsQ s).foldl (fun accP prog => accP + pkCountR n t x' y' prog) 0

private theorem computable_pkCountR :
    Computable (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × List Bool =>
      pkCountR q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  have hlist : Computable
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × List Bool => allBitsQ q.1.1.2) :=
    primrec_allBitsQ.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hstep : Computable₂
      (fun (q : ((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) (accR_r : ℕ × List Bool) =>
        if pkExactOut q.1.1.1 q.1.1.2 q.2 accR_r.2 = q.1.2 then accR_r.1 + 1 else accR_r.1) := by
    have hq : Computable
        (Prod.fst : (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) × (ℕ × List Bool) →
          ((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) := Computable.fst
    have harr : Computable
        (Prod.snd : (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) × (ℕ × List Bool) →
          ℕ × List Bool) := Computable.snd
    have h1 := Computable.fst.comp (Computable.fst.comp hq)
    have harg := Computable.pair (Computable.pair h1 (Computable.snd.comp hq))
      (Computable.snd.comp harr)
    have hout : Computable
        (fun p : (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) × (ℕ × List Bool) =>
          pkExactOut p.1.1.1.1 p.1.1.1.2 p.1.2 p.2.2) :=
      (computable_pkExactOut.comp harg).of_eq fun _ => rfl
    have htarget := Computable.snd.comp (Computable.fst.comp hq)
    have hacc := Computable.fst.comp harr
    have hcond : Computable
        (fun p : (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) × (ℕ × List Bool) =>
          decide (pkExactOut p.1.1.1.1 p.1.1.1.2 p.1.2 p.2.2 = p.1.1.2)) :=
      ((computable_decEq_q (α := List Bool × List Bool)).comp hout htarget).of_eq fun _ => rfl
    exact (Computable.cond hcond (Primrec.succ.to_comp.comp hacc) hacc).of_eq fun _ => by
      dsimp only; split_ifs with h <;> simp [h]
  exact (computable_list_foldl hlist (Computable.const 0) hstep).of_eq fun _ => by
    simp [pkCountR]

private theorem computable_pkCountP :
    Computable (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
      pkCountP q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  have hlist : Computable
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => allBitsQ q.2) :=
    primrec_allBitsQ.to_comp.comp Computable.snd
  have hq : Computable
      (Prod.fst : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × (ℕ × List Bool) →
        ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) := Computable.fst
  have hr : Computable
      (Prod.snd : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × (ℕ × List Bool) →
        ℕ × List Bool) := Computable.snd
  have hacc := Computable.fst.comp hr
  have harg := Computable.pair (Computable.fst.comp hq) (Computable.snd.comp hr)
  have hcnt : Computable
      (fun p : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × (ℕ × List Bool) =>
        pkCountR p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2.2) :=
    (computable_pkCountR.comp harg).of_eq fun _ => rfl
  have hstep : Computable₂
      (fun (q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) (accP_p : ℕ × List Bool) =>
        accP_p.1 + pkCountR q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 accP_p.2) :=
    (Primrec.nat_add.to_comp.comp hacc hcnt).of_eq fun _ => rfl
  exact (computable_list_foldl hlist (Computable.const 0) hstep).of_eq fun _ => by
    simp [pkCountP]

theorem computable_pkExactNum :
    Computable (fun a : (ℕ × ℕ) × (List Bool × List Bool) =>
      pkExactNum a.1.1 a.1.2 a.2.1 a.2.2) := by
  have ha_n : Computable (fun a : (ℕ × ℕ) × (List Bool × List Bool) => a.1.1) :=
    Computable.fst.comp Computable.fst
  have ha_t : Computable (fun a : (ℕ × ℕ) × (List Bool × List Bool) => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hS : Computable
      (fun a : (ℕ × ℕ) × (List Bool × List Bool) =>
        dyadicSize (pkBound (Nat.pair (a.1.1 + 1) a.1.2))) :=
    (computable_dyadicSize_pkBound.comp
      (Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp ha_n) ha_t)).of_eq fun _ => rfl
  have hrange := Primrec.list_range.to_comp.comp hS
  have hstepS : Computable₂
      (fun (a : (ℕ × ℕ) × (List Bool × List Bool)) (accS_s : ℕ × ℕ) =>
        accS_s.1 + 2 ^ (dyadicSize (pkBound (Nat.pair (a.1.1 + 1) a.1.2)) - accS_s.2) *
          pkCountP a.1.1 a.1.2 a.2.1 a.2.2 accS_s.2) := by
    have ha : Computable
        (Prod.fst : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ) →
          (ℕ × ℕ) × (List Bool × List Bool)) := Computable.fst
    have hr : Computable
        (Prod.snd : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ) → ℕ × ℕ) := Computable.snd
    have hacc := Computable.fst.comp hr
    have hs := Computable.snd.comp hr
    have hpow := primrec_pow2.to_comp.comp (Primrec.nat_sub.to_comp.comp (hS.comp ha) hs)
    have hfp : Computable
        (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ) =>
          pkCountP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.2) :=
      (computable_pkCountP.comp (Computable.pair ha hs)).of_eq fun _ => rfl
    have hmul := Primrec.nat_mul.to_comp.comp hpow hfp
    exact (Primrec.nat_add.to_comp.comp hacc hmul).of_eq fun _ => rfl
  exact (computable_list_foldl hrange (Computable.const 0) hstepS).of_eq fun a => by
    simp only [pkExactNum, pkCountP, pkCountR]

private def pkCountSndR (n t : ℕ) (y' prog : List Bool) : ℕ :=
  (allBitsQ t).foldl (fun accR r =>
    if (pkExactOut n t prog r).2 = y' then accR + 1 else accR) 0

private def pkCountSndP (n t : ℕ) (y' : List Bool) (s : ℕ) : ℕ :=
  (allBitsQ s).foldl (fun accP prog => accP + pkCountSndR n t y' prog) 0

private theorem computable_pkCountSndR :
    Computable (fun q : ((ℕ × ℕ) × List Bool) × List Bool =>
      pkCountSndR q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hlist : Computable (fun q : ((ℕ × ℕ) × List Bool) × List Bool => allBitsQ q.1.1.2) :=
    primrec_allBitsQ.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hstep : Computable₂
      (fun (q : ((ℕ × ℕ) × List Bool) × List Bool) (accR_r : ℕ × List Bool) =>
        if (pkExactOut q.1.1.1 q.1.1.2 q.2 accR_r.2).2 =
          q.1.2 then accR_r.1 + 1 else accR_r.1) := by
    have hq : Computable
        (Prod.fst : (((ℕ × ℕ) × List Bool) × List Bool) × (ℕ × List Bool) →
          ((ℕ × ℕ) × List Bool) × List Bool) := Computable.fst
    have harr : Computable
        (Prod.snd : (((ℕ × ℕ) × List Bool) × List Bool) × (ℕ × List Bool) →
          ℕ × List Bool) := Computable.snd
    have h1 := Computable.fst.comp (Computable.fst.comp hq)
    have harg := Computable.pair (Computable.pair h1 (Computable.snd.comp hq))
      (Computable.snd.comp harr)
    have hout : Computable
        (fun p : (((ℕ × ℕ) × List Bool) × List Bool) × (ℕ × List Bool) =>
          (pkExactOut p.1.1.1.1 p.1.1.1.2 p.1.2 p.2.2).2) :=
      (Computable.snd.comp (computable_pkExactOut.comp harg)).of_eq fun _ => rfl
    have htarget := Computable.snd.comp (Computable.fst.comp hq)
    have hacc := Computable.fst.comp harr
    have hcond : Computable
        (fun p : (((ℕ × ℕ) × List Bool) × List Bool) × (ℕ × List Bool) =>
          decide ((pkExactOut p.1.1.1.1 p.1.1.1.2 p.1.2 p.2.2).2 = p.1.1.2)) :=
      ((computable_decEq_q (α := List Bool)).comp hout htarget).of_eq fun _ => rfl
    exact (Computable.cond hcond (Primrec.succ.to_comp.comp hacc) hacc).of_eq fun _ => by
      dsimp only; split_ifs with h <;> simp [h]
  exact (computable_list_foldl hlist (Computable.const 0) hstep).of_eq fun _ => by
    simp [pkCountSndR]

private theorem computable_pkCountSndP :
    Computable (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      pkCountSndP q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hlist : Computable (fun q : ((ℕ × ℕ) × List Bool) × ℕ => allBitsQ q.2) :=
    primrec_allBitsQ.to_comp.comp Computable.snd
  have hq : Computable
      (Prod.fst : (((ℕ × ℕ) × List Bool) × ℕ) × (ℕ × List Bool) →
        ((ℕ × ℕ) × List Bool) × ℕ) := Computable.fst
  have hr : Computable
      (Prod.snd : (((ℕ × ℕ) × List Bool) × ℕ) × (ℕ × List Bool) → ℕ × List Bool) := Computable.snd
  have hacc := Computable.fst.comp hr
  have harg := Computable.pair (Computable.fst.comp hq) (Computable.snd.comp hr)
  have hcnt : Computable
      (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × (ℕ × List Bool) =>
        pkCountSndR p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2.2) :=
    (computable_pkCountSndR.comp harg).of_eq fun _ => rfl
  have hstep : Computable₂
      (fun (q : ((ℕ × ℕ) × List Bool) × ℕ) (accP_p : ℕ × List Bool) =>
        accP_p.1 + pkCountSndR q.1.1.1 q.1.1.2 q.1.2 accP_p.2) :=
    (Primrec.nat_add.to_comp.comp hacc hcnt).of_eq fun _ => rfl
  exact (computable_list_foldl hlist (Computable.const 0) hstep).of_eq fun _ => by
    simp [pkCountSndP]

theorem computable_pkExactSndNum :
    Computable (fun a : (ℕ × ℕ) × List Bool => pkExactSndNum a.1.1 a.1.2 a.2) := by
  have ha_n : Computable (fun a : (ℕ × ℕ) × List Bool => a.1.1) :=
    Computable.fst.comp Computable.fst
  have ha_t : Computable (fun a : (ℕ × ℕ) × List Bool => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hS : Computable
      (fun a : (ℕ × ℕ) × List Bool => dyadicSize (pkBound (Nat.pair (a.1.1 + 1) a.1.2))) :=
    (computable_dyadicSize_pkBound.comp
      (Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp ha_n) ha_t)).of_eq fun _ => rfl
  have hrange := Primrec.list_range.to_comp.comp hS
  have hstepS : Computable₂ (fun (a : (ℕ × ℕ) × List Bool) (accS_s : ℕ × ℕ) =>
      accS_s.1 + 2 ^ (dyadicSize (pkBound (Nat.pair (a.1.1 + 1) a.1.2)) - accS_s.2) *
        pkCountSndP a.1.1 a.1.2 a.2 accS_s.2) := by
    have ha : Computable (Prod.fst : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) → (ℕ × ℕ) × List Bool) :=
      Computable.fst
    have hr : Computable (Prod.snd : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) → ℕ × ℕ) := Computable.snd
    have hacc := Computable.fst.comp hr
    have hs := Computable.snd.comp hr
    have hpow := primrec_pow2.to_comp.comp (Primrec.nat_sub.to_comp.comp (hS.comp ha) hs)
    have hfp : Computable
        (fun p : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) =>
          pkCountSndP p.1.1.1 p.1.1.2 p.1.2 p.2.2) :=
      (computable_pkCountSndP.comp (Computable.pair ha hs)).of_eq fun _ => rfl
    have hmul := Primrec.nat_mul.to_comp.comp hpow hfp
    exact (Primrec.nat_add.to_comp.comp hacc hmul).of_eq fun _ => rfl
  exact (computable_list_foldl hrange (Computable.const 0) hstepS).of_eq fun a => by
    simp only [pkExactSndNum, pkCountSndP, pkCountSndR]

/-! ### `pK^t`-dominance lower bound for `pkDistQ` (`sec_SoI.tex:243`) -/

private lemma ennreal_finset_sum_tsum {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑ a ∈ s, ∑' b, f a b) = ∑' b, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← tsum_add]
    refine tsum_congr fun b => ?_
    rw [Finset.sum_insert ha]

theorem pkDistQ_ge_two_pow_neg_pkAt {n t k : ℕ} {x y : List Bool}
    (hx : x.length = n) (hy : y.length = n)
    (hk_bd : k ≤ pkBound (Nat.pair (n + 1) t))
    (hpk : pkAt t (encPair encBits encBits (x, y)) ≤ (k : ℕ∞)) :
    (2 : ℝ) / 3 * (1 / (dyadicSize (pkBound (Nat.pair (n + 1) t)) : ℝ)) * (1 / (2 : ℝ) ^ k) ≤
      (pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal := by
  classical
  let M := Nat.pair (n + 1) t
  let S := dyadicSize (pkBound M)
  let x' := padBits M x
  let y' := padBits M y
  let z := encPair encBits encBits (x, y)
  have hk_lt_S : k < S := lt_of_le_of_lt hk_bd (lt_dyadicSize _)
  have hpk_cond := condPKAt_le_iff.mp hpk
  have hunp1 : M.unpair.1 = n + 1 := by simp [M, Nat.unpair_pair]
  have hunp2 : M.unpair.2 = t := by simp [M, Nat.unpair_pair]
  have hsplit : pkDistQ M (x', y') =
      ∑' r : List Bool, BitString.uniformList t r *
        (∑ s : Fin S, ((1 : ℝ≥0∞) / S) *
          ∑' prog : List Bool, BitString.uniformList s.val prog *
            (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) := by
    have h0 : pkDistQ M (x', y') =
        ∑ s : Fin S, ((S : ℝ≥0∞)⁻¹ *
          ∑' prog : List Bool, BitString.uniformList s.val prog *
            ∑' r : List Bool, BitString.uniformList t r *
              (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) := by
      dsimp only [pkDistQ, pkSamplerQ]
      simp only [ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_map, PMF.bind_apply, tsum_fintype,
        PMF.uniformOfFintype_apply, Fintype.card_fin, hunp1, hunp2,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PMF.pure_apply, Function.comp_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [S]
      refine congrArg ((↑(dyadicSize (pkBound M)) : ℝ≥0∞)⁻¹ * ·) ?_
      refine tsum_congr fun prog => ?_
      refine congrArg (BitString.uniformList s.val prog * ·) ?_
      refine tsum_congr fun r => ?_
      split_ifs <;> simp
    have hstep1 : ∀ s : Fin S,
        ((S : ℝ≥0∞)⁻¹ *
          ∑' prog : List Bool, BitString.uniformList s.val prog *
            ∑' r : List Bool, BitString.uniformList t r *
              (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) =
        ∑' r : List Bool, BitString.uniformList t r *
          ((S : ℝ≥0∞)⁻¹ * ∑' prog : List Bool, BitString.uniformList s.val prog *
            (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) := by
      intro s
      have hpull_p : ∀ prog : List Bool,
          BitString.uniformList s.val prog *
            ∑' r : List Bool, BitString.uniformList t r *
              (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0) =
          ∑' r : List Bool, BitString.uniformList s.val prog *
            (BitString.uniformList t r *
              if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0) :=
        fun prog => ENNReal.tsum_mul_left.symm
      simp_rw [hpull_p]
      rw [ENNReal.tsum_mul_left.symm]
      have hswap :
          (∑' prog : List Bool, (S : ℝ≥0∞)⁻¹ *
            ∑' r : List Bool, BitString.uniformList s.val prog *
              (BitString.uniformList t r *
                if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) =
          ∑' prog : List Bool, ∑' r : List Bool, (S : ℝ≥0∞)⁻¹ *
            (BitString.uniformList s.val prog * (BitString.uniformList t r *
              if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) :=
        tsum_congr fun _ => ENNReal.tsum_mul_left.symm
      rw [hswap, tsum_comm]
      refine tsum_congr fun r => ?_
      have hre : ∀ prog : List Bool,
          (S : ℝ≥0∞)⁻¹ * (BitString.uniformList s.val prog * (BitString.uniformList t r *
            if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) =
          BitString.uniformList t r * ((S : ℝ≥0∞)⁻¹ *
            (BitString.uniformList s.val prog *
              if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) := by
        intro prog; ring
      simp_rw [hre, ENNReal.tsum_mul_left]
    rw [h0, Finset.sum_congr rfl fun s _ => hstep1 s, ennreal_finset_sum_tsum]
    refine tsum_congr fun r => ?_
    rw [Finset.mul_sum]
    simp only [one_div]
  have hgood_r : ∀ r : List Bool,
      (condRandTM [] r).etimeBoundedComplexity t z ≤ k →
      ((1 : ℝ≥0∞) / S) * (1 / (2 : ℝ≥0∞) ^ k) ≤
        ∑ s : Fin S, ((1 : ℝ≥0∞) / S) *
          ∑' prog : List Bool, BitString.uniformList s.val prog *
            (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0) := by
    intro r hr
    rw [DescriptionMethod.etimeBoundedComplexity_le_natCast_iff] at hr
    rcases hr with ⟨p_r, hp_len, hrun⟩
    rw [condRandTM_runFor, Option.mem_def] at hrun
    have hp_lt : p_r.length < S := lt_of_le_of_lt hp_len hk_lt_S
    let s₀ : Fin S := ⟨p_r.length, hp_lt⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ s₀))
    refine mul_le_mul' le_rfl ?_
    have hmatch : (x', y') = pkExactOut n t p_r r :=
      (pkExactOut_eq_padBits_of_condRandRunFor hx hy hrun).symm
    have hsingle : BitString.uniformList s₀.val p_r *
        (if (x', y') = pkExactOut n t p_r r then (1 : ℝ≥0∞) else 0) =
        1 / (2 : ℝ≥0∞) ^ p_r.length := by
      simp [s₀, uniformList_apply_eq, hmatch]
    refine le_trans ?_ (le_tsum (fun prog : List Bool => BitString.uniformList s₀.val prog *
      (if (x', y') = pkExactOut n t prog r then (1 : ℝ≥0∞) else 0)) p_r)
    rw [hsingle, one_div, one_div]
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hp_len)
  have henn :
      ((BitString.uniformList t).map fun r =>
        decide ((condRandTM [] r).etimeBoundedComplexity t z ≤ k)) true *
        (((1 : ℝ≥0∞) / S) * (1 / (2 : ℝ≥0∞) ^ k)) ≤ pkDistQ M (x', y') := by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right, hsplit]
    refine tsum_le_tsum fun r => ?_
    by_cases hr : (condRandTM [] r).etimeBoundedComplexity t z ≤ k
    · simp only [decide_eq_true hr, ↓reduceIte]
      exact mul_le_mul' le_rfl (hgood_r r hr)
    · simp [hr]
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  have hnonneg : 0 ≤ (1 / (S : ℝ)) * (1 / (2 : ℝ) ^ k) := by positivity
  rw [mul_assoc (2 / 3 : ℝ)]
  exact le_trans (mul_le_mul_of_nonneg_right hpk_cond hnonneg) hreal

theorem computable_pkExactDen :
    Computable (fun a : ℕ × ℕ => pkExactDen a.1 a.2) := by
  have ha1 : Computable (Prod.fst : ℕ × ℕ → ℕ) := Computable.fst
  have ha2 : Computable (Prod.snd : ℕ × ℕ → ℕ) := Computable.snd
  have hS : Computable (fun a : ℕ × ℕ => dyadicSize (pkBound (Nat.pair (a.1 + 1) a.2))) :=
    computable_dyadicSize_pkBound.comp
      (Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp ha1) ha2)
  have hpow : Computable (fun a : ℕ × ℕ =>
      2 ^ (dyadicSize (pkBound (Nat.pair (a.1 + 1) a.2)) + a.2)) :=
    primrec_pow2.to_comp.comp (Primrec.nat_add.to_comp.comp hS ha2)
  exact (Primrec.nat_mul.to_comp.comp hS hpow).of_eq fun _ => rfl

end Papers.arxiv_2409_12744


