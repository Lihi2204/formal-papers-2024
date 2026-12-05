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

public import Papers.arxiv_2409_12744.REPredCoding
import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.PartrecCode
/-! # Section 4.3 (Part 5a): Conditional Padding and Computable-Pair Levin Coding

Formalizes:
* `exists_condKPlain_padBits_le`: conditional plain Kolmogorov complexity padding overhead
  `K(padBits M x | padBits M y) ≤ K(x | y) + O(log(n + 2))`.
* `exists_condKPlain_le_neg_logb_of_computablePairDist`: conditional Levin coding for any
  `ComputablePairDist` family without `log n` overhead.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Conditional plain Kolmogorov complexity padding helper -/

private def padDecLen (q : List Bool) : ℕ :=
  (decodeSelfDelimiting q).1.foldr Nat.bit 0

private def padDecCode (q : List Bool) : Nat.Partrec.Code :=
  Denumerable.ofNat Nat.Partrec.Code
    ((decodeSelfDelimiting (decodeSelfDelimiting q).2).1.foldr Nat.bit 0)

private def padDecProg (q : List Bool) : List Bool :=
  (decodeSelfDelimiting (decodeSelfDelimiting q).2).2

private def padDecEval (y' q : List Bool) (s : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln s (padDecCode q)
    (Nat.pair (Encodable.encode (y'.take (padDecLen q))) (Encodable.encode (padDecProg q)))

private def padDecWrap (y' : List Bool) (encX : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool) encX).map fun x => Encodable.encode (padBits y'.length x)

private def padDecStep (a : ℕ × List Bool) (s : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool) a.1).bind fun y' =>
    (padDecEval y' a.2 s).bind (padDecWrap y')

private def padDec (encY' : ℕ) (q : List Bool) : Part ℕ :=
  Nat.rfindOpt (padDecStep (encY', q))

private lemma computable_padDecLen : Computable padDecLen :=
  (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp primrec_decodeSelfDelimiting)).to_comp

private lemma computable_padDecCode : Computable padDecCode :=
  ((Computable.ofNat Nat.Partrec.Code).comp
    (computable_padDecLen.comp (Primrec.snd.comp primrec_decodeSelfDelimiting).to_comp)).of_eq
    fun _ => rfl

private lemma computable_padDecProg : Computable padDecProg :=
  (Primrec.snd.comp (primrec_decodeSelfDelimiting.comp
    (Primrec.snd.comp primrec_decodeSelfDelimiting))).to_comp

private lemma computable_padDecEval :
    Computable (fun r : (List Bool × List Bool) × ℕ => padDecEval r.1.1 r.1.2 r.2) := by
  have hy : Computable (fun r : (List Bool × List Bool) × ℕ => r.1.1) :=
    Computable.fst.comp Computable.fst
  have hq : Computable (fun r : (List Bool × List Bool) × ℕ => r.1.2) :=
    Computable.snd.comp Computable.fst
  have hs : Computable (fun r : (List Bool × List Bool) × ℕ => r.2) := Computable.snd
  have htake : Computable (fun r : (List Bool × List Bool) × ℕ => r.1.1.take (padDecLen r.1.2)) :=
    Primrec.list_take.to_comp.comp (computable_padDecLen.comp hq) hy
  have harg := Primrec₂.natPair.to_comp.comp
    (Primrec.encode.to_comp.comp htake)
    (Primrec.encode.to_comp.comp (computable_padDecProg.comp hq))
  exact (Nat.Partrec.Code.primrec_evaln.to_comp.comp
    (Computable.pair (Computable.pair hs (computable_padDecCode.comp hq)) harg)).of_eq
    fun _ => rfl

private lemma computable_padDecWrap : Computable₂ padDecWrap := by
  have hrepFalse : Computable (fun n : ℕ => List.replicate n false) :=
    (ComputableInPolyTime.bitsReplicate false).isComputable.computable
      computable_encUnary Computable.id (fun _ => rfl)
  have hpad : Computable (fun p : ℕ × List Bool => padBits p.1 p.2) :=
    (Primrec.list_append.to_comp.comp Computable.snd
      (hrepFalse.comp (Primrec.nat_sub.to_comp.comp Computable.fst
        (Primrec.list_length.to_comp.comp Computable.snd)))).of_eq fun _ => rfl
  have hmap : Computable (fun p : (List Bool × ℕ) × List Bool =>
      Encodable.encode (padBits p.1.1.length p.2)) :=
    (Primrec.encode.to_comp.comp
      (hpad.comp (Computable.pair
        (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.fst))
        Computable.snd))).of_eq fun _ => rfl
  exact (Computable.option_map (Primrec.decode.to_comp.comp Computable.snd) hmap.to₂).of_eq
    fun _ => rfl

private lemma computable_padDecStep : Computable₂ padDecStep := by
  have ha1 : Computable (fun a : (ℕ × List Bool) × ℕ => a.1.1) :=
    Computable.fst.comp Computable.fst
  have ha2 : Computable (fun a : (ℕ × List Bool) × ℕ => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hs : Computable (fun a : (ℕ × List Bool) × ℕ => a.2) := Computable.snd
  have hev : Computable (fun r : ((ℕ × List Bool) × ℕ) × List Bool =>
      padDecEval r.2 r.1.1.2 r.1.2) :=
    (computable_padDecEval.comp
      (Computable.pair (Computable.pair Computable.snd (ha2.comp Computable.fst))
        (hs.comp Computable.fst))).of_eq fun _ => rfl
  have hwrap : Computable (fun p : (((ℕ × List Bool) × ℕ) × List Bool) × ℕ =>
      padDecWrap p.1.2 p.2) :=
    (computable_padDecWrap.comp (Computable.snd.comp Computable.fst) Computable.snd).of_eq
      fun _ => rfl
  have hinner : Computable (fun r : ((ℕ × List Bool) × ℕ) × List Bool =>
      (padDecEval r.2 r.1.1.2 r.1.2).bind (padDecWrap r.2)) :=
    (Computable.option_bind hev hwrap.to₂).of_eq fun _ => rfl
  exact (Computable.option_bind (Primrec.decode.to_comp.comp ha1) hinner.to₂).of_eq fun _ => rfl

private lemma partrec2_padDec : Partrec₂ padDec :=
  (Partrec.rfindOpt computable_padDecStep).to₂

private lemma padDecStep_mono {a s₁ s₂ v} (hle : s₁ ≤ s₂) (hv : v ∈ padDecStep a s₁) :
    v ∈ padDecStep a s₂ := by
  dsimp only [padDecStep, padDecEval] at hv ⊢
  cases hd : Encodable.decode (α := List Bool) a.1 with
  | none => simp [hd] at hv
  | some y' =>
    simp only [hd, Option.bind_some, Option.mem_def, Option.bind_eq_some_iff] at hv ⊢
    rcases hv with ⟨encX, hev, htail⟩
    exact ⟨encX, Nat.Partrec.Code.evaln_mono hle hev, htail⟩

theorem exists_condKPlain_padBits_le :
    ∃ c : ℕ, ∀ (M n : ℕ) (x y : List Bool),
      x.length = n → y.length = n → n ≤ M →
      (condKPlain (padBits M x) (padBits M y)).toNat ≤
        (condKPlain x y).toNat + 3 * Nat.clog 2 (n + 2) + c := by
  obtain ⟨c0, hc0⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ partrec2_padDec
  refine ⟨c0 + 2, fun M n x y hx hy hnM => ?_⟩
  have hne_xy : condKPlain x y ≠ ⊤ := condKPlain_ne_top x y
  obtain ⟨p, hp_prod, hp_len⟩ :=
    DescriptionMethod.exists_length_eq_ecomplexity (M := condUniversal (Encodable.encode y))
      (x := Encodable.encode x) (by simpa [condKPlain_eq] using hne_xy)
  let q := selfDelimitingCode n.bits ++ p
  have hy'_take : (padBits M y).take n = y := by rw [← hy, take_padBits]
  have hy'_len : (padBits M y).length = M := length_padBits (hy.symm ▸ hnM)
  have hmem : Encodable.encode (padBits M x) ∈ padDec (Encodable.encode (padBits M y)) q := by
    have hp_eval : Encodable.encode x ∈
        (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting p).1.foldr Nat.bit 0)).eval
          (Nat.pair (Encodable.encode y) (Encodable.encode (decodeSelfDelimiting p).2)) :=
      condUniversal_produces_iff.mp hp_prod
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hp_eval
    dsimp only [padDec]
    rw [Nat.rfindOpt_mono (fun hle => padDecStep_mono hle)]
    refine ⟨s, ?_⟩
    dsimp only [padDecStep, padDecEval, padDecWrap, padDecLen, padDecCode, padDecProg]
    rw [Encodable.encodek]
    simp only [q, decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, hy'_take,
      Option.bind_some, Option.mem_def, Option.bind_eq_some_iff]
    exact ⟨Encodable.encode x, hs, by dsimp only [padDecWrap]; rw [Encodable.encodek, hy'_len]; rfl⟩
  have hk_le := hc0 (Encodable.encode (padBits M y)) q (Encodable.encode (padBits M x)) hmem
  have hne_pad := condKPlain_ne_top (padBits M x) (padBits M y)
  have hnat : (condKPlain (padBits M x) (padBits M y)).toNat ≤ q.length + c0 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_pad]
    simpa [condKPlain_eq] using hk_le
  have hp_eq : p.length = (condKPlain x y).toNat := by
    rw [condKPlain_toNat_eq_condUniversal, ← ENat.natCast_inj, hp_len]
    exact (natCast_complexity (ecomplexity_condUniversal_ne_top _ _)).symm
  have hn_size : n.size ≤ Nat.clog 2 (n + 2) := by
    exact Nat.size_le.mpr (by have := Nat.le_pow_clog (by omega : 1 < 2) (n + 2); omega)
  have hn_ss : n.size.size ≤ n.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have hq_len : q.length = n.size + (2 * n.size.size + 1) + p.length := by
    simp [q, length_selfDelimitingCode, Nat.size_eq_bits_len]
  omega

/-! ### Conditional Levin coding for `ComputablePairDist` -/

private def hasMemBits (x : List Bool) (l : List (List Bool)) : Bool :=
  l.foldl (fun acc z => acc || decide (z = x)) false

private lemma hasMemBits_foldl (x : List Bool) (l : List (List Bool)) (acc : Bool) :
    l.foldl (fun a z => a || decide (z = x)) acc = (acc || decide (x ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons z tl ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    cases acc <;> by_cases h : x = z <;> simp [h, eq_comm]

private lemma hasMemBits_eq_true_iff (x : List Bool) (l : List (List Bool)) :
    hasMemBits x l = true ↔ x ∈ l := by
  simp [hasMemBits, hasMemBits_foldl]

private lemma computable_hasMemBits :
    Computable (fun p : List Bool × List (List Bool) => hasMemBits p.1 p.2) := by
  have hlist : Computable (Prod.snd : List Bool × List (List Bool) → List (List Bool)) :=
    Computable.snd
  have hstep : Computable₂ (fun (p : List Bool × List (List Bool)) (az : Bool × List Bool) =>
      az.1 || decide (az.2 = p.1)) := by
    have hp : Computable (Prod.fst : (List Bool × List (List Bool)) × (Bool × List Bool) →
        List Bool × List (List Bool)) := Computable.fst
    have haz : Computable (Prod.snd : (List Bool × List (List Bool)) × (Bool × List Bool) →
        Bool × List Bool) := Computable.snd
    have heq : Computable (fun u : List Bool × List Bool => decide (u.1 = u.2)) :=
      (PrimrecPred.decide Primrec.eq).to_comp
    have hcmp : Computable (fun q : (List Bool × List (List Bool)) × (Bool × List Bool) =>
        decide (q.2.2 = q.1.1)) :=
      (heq.comp (Computable.pair (Computable.snd.comp haz) (Computable.fst.comp hp))).of_eq
        fun _ => rfl
    exact (Primrec.or.to_comp.comp (Computable.fst.comp haz) hcmp).of_eq fun _ => rfl
  exact (computable_list_foldl hlist (Computable.const false) hstep).of_eq fun _ => rfl

private lemma foldr_nat_bit_replicate_false (k : ℕ) :
    (List.replicate k false).foldr Nat.bit 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma foldr_nat_bit_append_replicate_false (l : List Bool) (k : ℕ) :
    (l ++ List.replicate k false).foldr Nat.bit 0 = l.foldr Nat.bit 0 := by
  rw [List.foldr_append, foldr_nat_bit_replicate_false]

private lemma bits_pad_lt_pow {i L : ℕ} (hi : i < 2 ^ L) :
    let q := i.bits ++ List.replicate (L - i.bits.length) false
    q.length = L ∧ q.foldr Nat.bit 0 = i := by
  have hsz : i.bits.length ≤ L := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hi
  refine ⟨by simp [hsz], ?_⟩
  rw [foldr_nat_bit_append_replicate_false, Nat.foldr_bit_bits]

theorem exists_condKPlain_le_neg_logb_of_computablePairDist
    {D : ℕ → PMF (List Bool × List Bool)} (hD : ComputablePairDist D) :
    ∃ c_D : ℕ, ∀ (n : ℕ) (x y : List Bool),
      (x, y) ∈ (D n).support →
      ((condKPlain x y).toNat : ℝ) ≤ -Real.logb 2 (pairCondProb (D n) x y) + (c_D : ℝ) := by
  classical
  obtain ⟨f, hf_comp, hf_approx⟩ := hD.exists_approx
  let sumPair : List Bool → ℕ → ℕ × ℕ := fun y m =>
    (allBitsQ y.length).foldl
      (fun acc x' => ratAdd acc ((f y.length x' y m).1, (f y.length x' y m).2 + 1)) (0, 1)
  let goodAt : List Bool → ℕ → ℕ → List Bool → Bool := fun y L m x =>
    let p := f y.length x y m
    let S := sumPair y m
    decide (p.2 + 1 < p.1 * (m + 1) ∧
      (p.2 + 1) * (S.1 * (m + 1) + 2 ^ y.length * S.2) <
        2 ^ L * (p.1 * (m + 1) - (p.2 + 1)) * S.2)
  let seenStep : List Bool → ℕ → ℕ → List (List Bool) → List (List Bool) := fun y L m acc =>
    (allBitsQ y.length).foldl
      (fun l x => if !hasMemBits x l && goodAt y L m x then l ++ [x] else l) acc
  let seen : List Bool → ℕ → ℕ → List (List Bool) := fun y L s =>
    Nat.rec [] (fun m acc => seenStep y L m acc) s
  let stepOpt : ℕ × List Bool → ℕ → Option ℕ := fun a s =>
    (Encodable.decode (α := List Bool) a.1).bind fun y =>
      ((seen y a.2.length s)[a.2.foldr Nat.bit 0]?).map Encodable.encode
  let dec : ℕ → List Bool →. ℕ := fun encY q => Nat.rfindOpt (stepOpt (encY, q))
  have hsumPair_pos_val : ∀ y m, 0 < (sumPair y m).2 ∧
      ((sumPair y m).1 : ℝ) / ((sumPair y m).2 : ℝ) =
        ((allBitsQ y.length).map fun x' => ratOfPair (f y.length x' y m)).sum := by
    intro y m
    have hgen : ∀ (l : List (List Bool)) (acc : ℕ × ℕ), 0 < acc.2 →
        0 < (l.foldl (fun a x' => ratAdd a ((f y.length x' y m).1, (f y.length x' y m).2 + 1))
          acc).2 ∧
        ((l.foldl (fun a x' => ratAdd a ((f y.length x' y m).1, (f y.length x' y m).2 + 1))
          acc).1 : ℝ) /
        ((l.foldl (fun a x' => ratAdd a ((f y.length x' y m).1, (f y.length x' y m).2 + 1))
          acc).2 : ℝ) =
        (acc.1 : ℝ) / (acc.2 : ℝ) +
          (l.map fun x' => ratOfPair (f y.length x' y m)).sum := by
      intro l
      induction l with
      | nil => intro acc hacc; simp [hacc]
      | cons x' tl ih =>
        intro acc hacc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hpos1 := ratAdd_pos hacc (v := ((f y.length x' y m).1, (f y.length x' y m).2 + 1))
          (Nat.succ_pos _)
        obtain ⟨hp, hv⟩ := ih _ hpos1
        refine ⟨hp, ?_⟩
        rw [hv, ratAdd_val hacc (v := ((f y.length x' y m).1, (f y.length x' y m).2 + 1))
          (Nat.succ_pos _)]
        rw [ratOfPair_eq]
        ring
    simpa [sumPair] using hgen (allBitsQ y.length) (0, 1) Nat.one_pos
  have hsum_approx : ∀ n (y : List Bool), y.length = n → ∀ m,
      |((sumPair y m).1 : ℝ) / ((sumPair y m).2 : ℝ) - ((D n).map Prod.snd y).toReal| ≤
        (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) := by
    intro n y hy m
    rw [(hsumPair_pos_val y m).2, hy]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmarg : ((D n).map Prod.snd y).toReal =
        ((allBitsQ n).map fun x' => (D n (x', y)).toReal).sum := by
      rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun a => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top]
      have hfin : ∑' a : List Bool × List Bool,
          (if y = a.2 then D n a else 0).toReal =
          ∑ x' ∈ (allBitsQ n).toFinset, (D n (x', y)).toReal := by
        rw [tsum_eq_sum (s := (allBitsQ n).toFinset.image (fun x' => (x', y)))]
        · rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
          refine Finset.sum_congr rfl fun x' _ => by simp
        · rintro ⟨x', y'⟩ hnot
          by_cases hy' : y = y'
          · subst hy'
            have hnot_mem : x' ∉ (allBitsQ n).toFinset := fun h =>
              hnot (Finset.mem_image.mpr ⟨x', h, rfl⟩)
            have hnot_supp : (x', y) ∉ (D n).support := fun h =>
              hnot_mem (List.mem_toFinset.mpr (mem_allBitsQ_iff.mpr (hD.support_len n (x', y) h).1))
            have h0 : D n (x', y) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hnot_supp
            simp [h0]
          · simp [hy']
      rw [← List.sum_toFinset _ (nodup_allBitsQ n), ← hfin]
      exact tsum_congr fun a => by by_cases h : y = a.2 <;> simp [h]
    rw [hmarg]
    have hdiff_sum : ∀ l : List (List Bool),
        |(l.map fun x' => ratOfPair (f n x' y m)).sum -
          (l.map fun x' => (D n (x', y)).toReal).sum| ≤
          (l.length : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons x' tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hf_approx n x' y m
        have heq : (ratOfPair (f n x' y m) + (tl.map fun z => ratOfPair (f n z y m)).sum) -
            ((D n (x', y)).toReal + (tl.map fun z => (D n (z, y)).toReal).sum) =
            (ratOfPair (f n x' y m) - (D n (x', y)).toReal) +
            ((tl.map fun z => ratOfPair (f n z y m)).sum -
              (tl.map fun z => (D n (z, y)).toReal).sum) := by ring
        rw [heq]
        calc _ ≤ |ratOfPair (f n x' y m) - (D n (x', y)).toReal| +
              |(tl.map fun z => ratOfPair (f n z y m)).sum -
                (tl.map fun z => (D n (z, y)).toReal).sum| := abs_add_le _ _
          _ ≤ 1 / ((m + 1 : ℕ) : ℝ) + (tl.length : ℝ) / ((m + 1 : ℕ) : ℝ) := add_le_add h1 ih
          _ = ((tl.length + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa [length_allBitsQ n] using hdiff_sum (allBitsQ n)
  have hgood_sound : ∀ y L m x, y.length = y.length →
      goodAt y L m x = true → 1 / (2 : ℝ) ^ L < pairCondProb (D y.length) x y := by
    intro y L m x _ hgood
    dsimp only [goodAt] at hgood
    rw [decide_eq_true_eq] at hgood
    obtain ⟨hlt1, hlt2⟩ := hgood
    set p := f y.length x y m
    set S := sumPair y m
    have hS_pos : (0 : ℝ) < (S.2 : ℝ) := by exact_mod_cast (hsumPair_pos_val y m).1
    have hp2_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpowL_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hlt2_r : ((p.2 + 1 : ℕ) : ℝ) * ((S.1 : ℝ) * ((m + 1 : ℕ) : ℝ) +
          (2 : ℝ) ^ y.length * (S.2 : ℝ)) <
        (2 : ℝ) ^ L * (((p.1 * (m + 1) - (p.2 + 1) : ℕ) : ℝ)) * (S.2 : ℝ) := by
      exact_mod_cast hlt2
    rw [Nat.cast_sub hlt1.le, Nat.cast_mul] at hlt2_r
    have hden_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L :=
      by positivity
    have hineq : ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L <
        ratOfPair p - 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [ratOfPair_eq]
      have hdiv := div_lt_div_of_pos_right hlt2_r hden_pos
      have hlhs : ((p.2 + 1 : ℕ) : ℝ) * ((S.1 : ℝ) * ((m + 1 : ℕ) : ℝ) +
            (2 : ℝ) ^ y.length * (S.2 : ℝ)) /
          (((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L) =
          ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L := by
        field_simp [hp2_pos.ne', hm_pos.ne', hS_pos.ne', hpowL_pos.ne']
      have hrhs : (2 : ℝ) ^ L * ((p.1 : ℝ) * ((m + 1 : ℕ) : ℝ) - ((p.2 + 1 : ℕ) : ℝ)) * (S.2 : ℝ) /
          (((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L) =
          (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hp2_pos.ne', hm_pos.ne', hS_pos.ne', hpowL_pos.ne']
      linarith [hdiv]
    have hlb : ratOfPair p - 1 / ((m + 1 : ℕ) : ℝ) ≤ (D y.length (x, y)).toReal := by
      have h := (abs_le.mp (hf_approx y.length x y m)).2
      linarith
    have hub : ((D y.length).map Prod.snd y).toReal ≤
        (S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ) := by
      have h := (abs_le.mp (hsum_approx y.length y rfl m)).1
      linarith
    have hS_nonneg : 0 ≤ (S.1 : ℝ) / (S.2 : ℝ) := by positivity
    have hlhs_pos : 0 < ((S.1 : ℝ) / (S.2 : ℝ) +
        (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L := by positivity
    have hDxy_pos : 0 < (D y.length (x, y)).toReal := by linarith
    have hD_marg_pos : 0 < ((D y.length).map Prod.snd y).toReal := by
      have hle : D y.length (x, y) ≤ (D y.length).map Prod.snd y := by
        rw [PMF.map_apply]
        have h1 : D y.length (x, y) =
            @ite ℝ≥0∞ (y = (x, y).2) (Classical.propDecidable _) (D y.length (x, y)) 0 := by simp
        rw [h1]
        exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D y.length a) 0)
          (x, y)
      exact lt_of_lt_of_le hDxy_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    have hmarg_div : ((D y.length).map Prod.snd y).toReal / (2 : ℝ) ^ L <
        (D y.length (x, y)).toReal := by
      have h1 : ((D y.length).map Prod.snd y).toReal / (2 : ℝ) ^ L ≤
          ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L :=
        div_le_div_of_nonneg_right hub hpowL_pos.le
      linarith
    rw [pairCondProb_eq]
    rw [lt_div_iff₀ hD_marg_pos, one_div_mul_eq_div]
    linarith
  have hgood_complete : ∀ n x y L, (x, y) ∈ (D n).support →
      1 / (2 : ℝ) ^ L < pairCondProb (D n) x y →
      ∃ m, goodAt y L m x = true := by
    intro n x y L hxy hprob
    have hy_len : y.length = n := (hD.support_len n (x, y) hxy).2
    have hDxy_pos : 0 < (D n (x, y)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hxy) (PMF.apply_ne_top _ _)
    have hmarg_pos : 0 < ((D n).map Prod.snd y).toReal := by
      have hle : D n (x, y) ≤ (D n).map Prod.snd y := by
        rw [PMF.map_apply]
        have h1 : D n (x, y) =
            @ite ℝ≥0∞ (y = (x, y).2) (Classical.propDecidable _) (D n (x, y)) 0 := by simp
        rw [h1]
        exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D n a) 0) (x, y)
      exact lt_of_lt_of_le hDxy_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    have hgap : 0 < (D n (x, y)).toReal - ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L := by
      have hprob' : 1 / (2 : ℝ) ^ L * ((D n).map Prod.snd y).toReal < (D n (x, y)).toReal := by
        rw [pairCondProb_eq] at hprob
        exact (lt_div_iff₀ hmarg_pos).mp hprob
      rw [one_div_mul_eq_div] at hprob'
      linarith
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 <
        ((D n (x, y)).toReal - ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L) /
          (2 + 2 * (2 : ℝ) ^ n) by positivity)
    have hm_ineq : 2 * (1 / ((m + 1 : ℕ) : ℝ)) + 2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ)) <
        (D n (x, y)).toReal - ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L := by
      have hm1 := mul_lt_mul_of_pos_right hm (show 0 < (2 + 2 * (2 : ℝ) ^ n) by positivity)
      have heq : (1 / ((m : ℝ) + 1)) * (2 + 2 * (2 : ℝ) ^ n) =
          2 * (1 / ((m + 1 : ℕ) : ℝ)) + 2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      have heq2 : ((D n (x, y)).toReal - ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L) /
          (2 + 2 * (2 : ℝ) ^ n) * (2 + 2 * (2 : ℝ) ^ n) =
          (D n (x, y)).toReal - ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    refine ⟨m, ?_⟩
    dsimp only [goodAt]
    rw [decide_eq_true_eq]
    set p := f y.length x y m
    set S := sumPair y m
    have hS_pos : (0 : ℝ) < (S.2 : ℝ) := by exact_mod_cast (hsumPair_pos_val y m).1
    have hp_ap := hf_approx n x y m
    have hS_ap := hsum_approx n y hy_len m
    have hp_lb : (D n (x, y)).toReal - 1 / ((m + 1 : ℕ) : ℝ) ≤ ratOfPair p := by
      have h := (abs_le.mp hp_ap).1; simpa [p, hy_len] using h
    have hS_ub : (S.1 : ℝ) / (S.2 : ℝ) ≤
        ((D n).map Prod.snd y).toReal + (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) := by
      have h := (abs_le.mp hS_ap).2; linarith
    have hpowL_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have hdiv_powL : (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L ≤
        (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) :=
      div_le_self (by positivity) hpowL_ge1
    have hstrict : ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) /
          (2 : ℝ) ^ L <
        ratOfPair p - 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [hy_len]
      have h1 : ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L ≤
          (((D n).map Prod.snd y).toReal + 2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ))) /
            (2 : ℝ) ^ L := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith
      have h2 : (2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ))) / (2 : ℝ) ^ L ≤
          2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ)) :=
        div_le_self (by positivity) hpowL_ge1
      have hadd : (((D n).map Prod.snd y).toReal + 2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ))) /
            (2 : ℝ) ^ L =
          ((D n).map Prod.snd y).toReal / (2 : ℝ) ^ L +
            (2 * ((2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ))) / (2 : ℝ) ^ L := by ring
      linarith
    have hS_nonneg : 0 ≤ (S.1 : ℝ) / (S.2 : ℝ) := by positivity
    have hp_pos_r : 0 < ratOfPair p - 1 / ((m + 1 : ℕ) : ℝ) := by
      have : 0 < ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L :=
        by positivity
      linarith
    have hp1_lt : p.2 + 1 < p.1 * (m + 1) := by
      rw [ratOfPair_eq] at hp_pos_r
      have hp2_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : 1 / ((m + 1 : ℕ) : ℝ) < (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) := by linarith
      rw [div_lt_div_iff₀ hm_pos hp2_pos, one_mul] at h1
      exact_mod_cast h1
    refine ⟨hp1_lt, ?_⟩
    have hden_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L :=
      by positivity
    have hmul := mul_lt_mul_of_pos_right hstrict hden_pos
    have hp2_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpowL_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hlhs : ((S.1 : ℝ) / (S.2 : ℝ) + (2 : ℝ) ^ y.length / ((m + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ L *
          (((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L) =
        ((p.2 + 1 : ℕ) : ℝ) * ((S.1 : ℝ) * ((m + 1 : ℕ) : ℝ) +
          (2 : ℝ) ^ y.length * (S.2 : ℝ)) := by
      field_simp [hp2_pos.ne', hm_pos.ne', hS_pos.ne', hpowL_pos.ne']
    have hrhs : (ratOfPair p - 1 / ((m + 1 : ℕ) : ℝ)) *
          (((p.2 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L) =
        (2 : ℝ) ^ L * ((p.1 : ℝ) * ((m + 1 : ℕ) : ℝ) - ((p.2 + 1 : ℕ) : ℝ)) * (S.2 : ℝ) := by
      rw [ratOfPair_eq]
      field_simp [hp2_pos.ne', hm_pos.ne', hS_pos.ne', hpowL_pos.ne']
    have hfinal_r : ((p.2 + 1 : ℕ) : ℝ) * ((S.1 : ℝ) * ((m + 1 : ℕ) : ℝ) +
          (2 : ℝ) ^ y.length * (S.2 : ℝ)) <
        (2 : ℝ) ^ L * ((p.1 : ℝ) * ((m + 1 : ℕ) : ℝ) - ((p.2 + 1 : ℕ) : ℝ)) * (S.2 : ℝ) := by
      linarith
    have hsub_eq : ((p.1 * (m + 1) - (p.2 + 1) : ℕ) : ℝ) =
        (p.1 : ℝ) * ((m + 1 : ℕ) : ℝ) - ((p.2 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp1_lt.le, Nat.cast_mul]
    rw [← hsub_eq] at hfinal_r
    exact_mod_cast hfinal_r
  have hseen_prefix : ∀ y L s, ∃ rest, seen y L (s + 1) = seen y L s ++ rest := by
    intro y L s
    change ∃ rest, seenStep y L s (seen y L s) = seen y L s ++ rest
    have hfold : ∀ (l acc : List (List Bool)), ∃ rest,
        l.foldl (fun a x => if !hasMemBits x a && goodAt y L s x then a ++ [x] else a) acc =
          acc ++ rest := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨[], by simp⟩
      | cons x tl ih =>
        intro acc
        simp only [List.foldl_cons]
        by_cases hcond : (!hasMemBits x acc && goodAt y L s x) = true
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond)]
          obtain ⟨r, hr⟩ := ih (acc ++ [x])
          exact ⟨x :: r, by simpa [List.append_assoc] using hr⟩
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hcond h)]
          exact ih acc
    exact hfold (allBitsQ y.length) (seen y L s)
  have hseen_mono : ∀ {y L s₁ s₂}, s₁ ≤ s₂ → ∃ rest, seen y L s₂ = seen y L s₁ ++ rest := by
    intro y L s₁ s₂ hle
    induction hle with
    | refl => exact ⟨[], by simp⟩
    | step h ih =>
      obtain ⟨r1, hr1⟩ := ih
      obtain ⟨r2, hr2⟩ := hseen_prefix y L _
      exact ⟨r1 ++ r2, by rw [hr2, hr1, List.append_assoc]⟩
  have hseen_nodup_mem : ∀ y L s, (seen y L s).Nodup ∧
      ∀ x ∈ seen y L s, x.length = y.length ∧ ∃ m < s, goodAt y L m x = true := by
    intro y L s
    induction s with
    | zero => simp [seen]
    | succ s ih =>
      have hfold : ∀ (l acc : List (List Bool)), acc.Nodup →
          (∀ x ∈ acc, x.length = y.length ∧ ∃ m < s + 1, goodAt y L m x = true) →
          (∀ x ∈ l, x.length = y.length) →
          let res := l.foldl
            (fun a x => if !hasMemBits x a && goodAt y L s x then a ++ [x] else a) acc
          res.Nodup ∧ ∀ x ∈ res, x.length = y.length ∧ ∃ m < s + 1, goodAt y L m x = true := by
        intro l
        induction l with
        | nil => intro acc hnd hmem _; exact ⟨hnd, hmem⟩
        | cons x tl ih_l =>
          intro acc hnd hmem hl
          simp only [List.foldl_cons]
          have hx_len : x.length = y.length := hl x (by simp)
          have htl_len : ∀ z ∈ tl, z.length = y.length := fun z hz => hl z (by simp [hz])
          by_cases hcond : (!hasMemBits x acc && goodAt y L s x) = true
          · simp only [hcond, ↓reduceIte]
            have hnot_acc : x ∉ acc := by
              have h1 := (Bool.and_eq_true_iff.mp hcond).1
              simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasMemBits_eq_true_iff] at h1
              exact h1
            have hgood_x : goodAt y L s x = true := (Bool.and_eq_true_iff.mp hcond).2
            have hnd' : (acc ++ [x]).Nodup := by
              rw [List.nodup_append]
              refine ⟨hnd, List.nodup_singleton x, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              exact fun heq => hnot_acc (heq ▸ ha)
            have hmem' : ∀ z ∈ acc ++ [x],
                z.length = y.length ∧ ∃ m < s + 1, goodAt y L m z = true := by
              intro z hz
              simp only [List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · exact hmem z hz
              · exact ⟨hx_len, s, Nat.lt_succ_self s, hgood_x⟩
            exact ih_l (acc ++ [x]) hnd' hmem' htl_len
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact ih_l acc hnd hmem htl_len
      refine hfold (allBitsQ y.length) (seen y L s) ih.1 ?_ (fun x hx => mem_allBitsQ_iff.mp hx)
      intro x hx
      obtain ⟨hxlen, m, hm, hgm⟩ := ih.2 x hx
      exact ⟨hxlen, m, Nat.lt_succ_of_lt hm, hgm⟩
  have hseen_step_mem : ∀ y L s x, x.length = y.length → goodAt y L s x = true →
      x ∈ seen y L (s + 1) := by
    intro y L s x hxlen hgood
    have hx_all : x ∈ allBitsQ y.length := mem_allBitsQ_iff.mpr hxlen
    have hfold : ∀ (l₁ l₂ acc : List (List Bool)), x ∈ l₂ →
        x ∈ (l₁ ++ l₂).foldl
          (fun a z => if !hasMemBits z a && goodAt y L s z then a ++ [z] else a) acc := by
      intro l₁ l₂ acc hx2
      have hgen : ∀ (l a : List (List Bool)), (x ∈ a ∨ x ∈ l) →
          x ∈ l.foldl
            (fun a' z => if !hasMemBits z a' && goodAt y L s z then a' ++ [z] else a') a := by
        intro l
        induction l with
        | nil => intro a ha; simpa using ha
        | cons z tl ih_l =>
          intro a ha
          simp only [List.foldl_cons]
          refine ih_l _ ?_
          by_cases hcond : (!hasMemBits z a && goodAt y L s z) = true
          · simp only [hcond, ↓reduceIte, List.mem_append, List.mem_singleton]
            rcases ha with ha | ha
            · exact Or.inl (Or.inl ha)
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | htl
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr htl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            rcases ha with ha | ha
            · exact Or.inl ha
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | htl
              · have hx_in : hasMemBits x a = true := by
                  by_contra hn
                  have hb : (!hasMemBits x a && goodAt y L s x) = true := by
                    simp [Bool.eq_false_iff, hn, hgood]
                  exact hcond hb
                exact Or.inl ((hasMemBits_eq_true_iff x a).mp hx_in)
              · exact Or.inr htl
      exact hgen (l₁ ++ l₂) acc (Or.inr (List.mem_append_right l₁ hx2))
    simpa [seen, seenStep] using hfold [] (allBitsQ y.length) (seen y L s) hx_all
  have hseen_len_lt : ∀ y L s, (seen y L s).length < 2 ^ L := by
    intro y L s
    by_contra hge
    push Not at hge
    obtain ⟨hnd, hmem⟩ := hseen_nodup_mem y L s
    have hpos_sum : (seen y L s).length • (1 / (2 : ℝ) ^ L) <
        ∑ x ∈ (seen y L s).toFinset, pairCondProb (D y.length) x y := by
      have hlen_pos : 0 < (seen y L s).length := Nat.lt_of_lt_of_le (pow_pos (by omega) L) hge
      have hne : (seen y L s).toFinset.Nonempty := by
        rw [← Finset.card_pos, List.toFinset_card_of_nodup hnd]
        exact hlen_pos
      have hsum_gt : ∑ _x ∈ (seen y L s).toFinset, (1 / (2 : ℝ) ^ L) <
          ∑ x ∈ (seen y L s).toFinset, pairCondProb (D y.length) x y := by
        refine Finset.sum_lt_sum (fun x hx => ?_) ?_
        · obtain ⟨hxlen, m, _, hgm⟩ := hmem x (List.mem_toFinset.mp hx)
          exact (hgood_sound y L m x rfl hgm).le
        · obtain ⟨x0, hx0⟩ := hne
          obtain ⟨hxlen, m, _, hgm⟩ := hmem x0 (List.mem_toFinset.mp hx0)
          exact ⟨x0, hx0, hgood_sound y L m x0 rfl hgm⟩
      simpa [Finset.sum_const, List.toFinset_card_of_nodup hnd] using hsum_gt
    have hle1 : ∑ x ∈ (seen y L s).toFinset, pairCondProb (D y.length) x y ≤ 1 := by
      by_cases hy : 0 < ((D y.length).map Prod.snd y).toReal
      · simp_rw [pairCondProb_eq]
        rw [← Finset.sum_div, div_le_one hy]
        rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun a => by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top]
        have hsumm : Summable fun xy : List Bool × List Bool =>
            (@ite ℝ≥0∞ (y = xy.2) (Classical.propDecidable _) (D y.length xy) 0).toReal := by
          refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun xy => ?_)
            (Cslib.Probability.PMF.summable_toReal (D y.length))
          by_cases hy' : y = xy.2
          · simp [hy']
          · simp [hy', ENNReal.toReal_nonneg]
        have hinj : ∀ a ∈ (seen y L s).toFinset, ∀ b ∈ (seen y L s).toFinset,
            (a, y) = (b, y) → a = b := fun a _ b _ h => (Prod.mk.inj h).1
        calc ∑ x ∈ (seen y L s).toFinset, (D y.length (x, y)).toReal
            = ∑ xy ∈ (seen y L s).toFinset.image (fun x => (x, y)),
                (@ite ℝ≥0∞ (y = xy.2) (Classical.propDecidable _) (D y.length xy) 0).toReal := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
              refine Finset.sum_congr rfl fun x _ => by simp
          _ ≤ ∑' xy : List Bool × List Bool,
                (@ite ℝ≥0∞ (y = xy.2) (Classical.propDecidable _) (D y.length xy) 0).toReal :=
              Summable.sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg) hsumm
      · have hy0 : ((D y.length).map Prod.snd y).toReal = 0 :=
          le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg
        have hzero : ∑ x ∈ (seen y L s).toFinset, pairCondProb (D y.length) x y = 0 :=
          Finset.sum_eq_zero fun x _ => by simp only [pairCondProb_eq, hy0, div_zero]
        linarith
    have hge1 : 1 ≤ (seen y L s).length • (1 / (2 : ℝ) ^ L) := by
      rw [nsmul_eq_mul]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have h1 : (2 : ℝ) ^ L ≤ ((seen y L s).length : ℝ) := by exact_mod_cast hge
      rw [mul_one_div, le_div_iff₀ hpow_pos, one_mul]
      exact h1
    linarith
  have hcomp_sumPair : Computable (fun p : List Bool × ℕ => sumPair p.1 p.2) := by
    have hlist : Computable (fun p : List Bool × ℕ => allBitsQ p.1.length) :=
      primrec_allBitsQ.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)
    have hstep : Computable₂ (fun (p : List Bool × ℕ) (accx : (ℕ × ℕ) × List Bool) =>
        ratAdd accx.1 ((f p.1.length accx.2 p.1 p.2).1, (f p.1.length accx.2 p.1 p.2).2 + 1)) := by
      have hp : Computable (Prod.fst : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) → List Bool × ℕ) :=
        Computable.fst
      have hax : Computable (Prod.snd : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) →
        (ℕ × ℕ) × List Bool) :=
        Computable.snd
      have hn : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.1.1.length) :=
        Primrec.list_length.to_comp.comp (Computable.fst.comp hp)
      have hx' := Computable.snd.comp hax
      have hy := Computable.fst.comp hp
      have hm := Computable.snd.comp hp
      have hfp : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          f q.1.1.length q.2.2 q.1.1 q.1.2) :=
        (hf_comp.comp (Computable.pair (Computable.pair (Computable.pair hn hx') hy) hm)).of_eq
          fun _ => rfl
      have hr : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          ((f q.1.1.length q.2.2 q.1.1 q.1.2).1, (f q.1.1.length q.2.2 q.1.1 q.1.2).2 + 1)) :=
        Computable.pair (Computable.fst.comp hfp)
          (Primrec.succ.to_comp.comp (Computable.snd.comp hfp))
      exact (computable_ratAdd.comp (Computable.pair (Computable.fst.comp hax) hr)).of_eq
        fun _ => rfl
    exact (computable_list_foldl hlist (Computable.const (0, 1)) hstep).of_eq fun _ => rfl
  have hcomp_goodAt : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) =>
      goodAt q.1.1 q.1.2 q.2.1 q.2.2) := by
    have hy : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hL : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hm : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hx : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hlenY := Primrec.list_length.to_comp.comp hy
    have hfp : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) =>
        f q.1.1.length q.2.2 q.1.1 q.2.1) :=
      (hf_comp.comp (Computable.pair (Computable.pair (Computable.pair hlenY hx) hy) hm)).of_eq
        fun _ => rfl
    have hS : Computable (fun q : (List Bool × ℕ) × (ℕ × List Bool) => sumPair q.1.1 q.2.1) :=
      (hcomp_sumPair.comp (Computable.pair hy hm)).of_eq fun _ => rfl
    have hp1 := Computable.fst.comp hfp
    have hp2_1 := Primrec.succ.to_comp.comp (Computable.snd.comp hfp)
    have hm_1 := Primrec.succ.to_comp.comp hm
    have hS1 := Computable.fst.comp hS
    have hS2 := Computable.snd.comp hS
    have hpowY := primrec_pow2.to_comp.comp hlenY
    have hpowL := primrec_pow2.to_comp.comp hL
    have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
    have hadd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
    have hsub : Computable₂ (fun a b : ℕ => a - b) := Primrec.nat_sub.to_comp
    have hlt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
      (PrimrecPred.decide Primrec.nat_lt).to_comp
    have hand : Computable₂ and := Primrec.and.to_comp
    have hp1m := hmul.comp hp1 hm_1
    have hcond1 := hlt.comp hp2_1 hp1m
    have hlhs := hmul.comp hp2_1 (hadd.comp (hmul.comp hS1 hm_1) (hmul.comp hpowY hS2))
    have hrhs := hmul.comp (hmul.comp hpowL (hsub.comp hp1m hp2_1)) hS2
    have hcond2 := hlt.comp hlhs hrhs
    exact (hand.comp hcond1 hcond2).of_eq fun q => by
      dsimp only [goodAt]
      simp
  have hcomp_seenStep : Computable (fun q : ((List Bool × ℕ) × ℕ) × List (List Bool) =>
      seenStep q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hlist : Computable (fun q : ((List Bool × ℕ) × ℕ) × List (List Bool) =>
        allBitsQ q.1.1.1.length) :=
      primrec_allBitsQ.to_comp.comp (Primrec.list_length.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))
    have hg : Computable (fun q : ((List Bool × ℕ) × ℕ) × List (List Bool) => q.2) := Computable.snd
    have hstep : Computable₂ (fun (q : ((List Bool × ℕ) × ℕ) × List (List Bool))
        (lx : List (List Bool) × List Bool) =>
        if !hasMemBits lx.2 lx.1 && goodAt q.1.1.1 q.1.1.2 q.1.2 lx.2 then lx.1 ++ [lx.2] else lx.1)
          := by
      have hq : Computable (Prod.fst : (((List Bool × ℕ) × ℕ) × List (List Bool)) ×
          (List (List Bool) × List Bool) → ((List Bool × ℕ) × ℕ) × List (List Bool)) :=
            Computable.fst
      have hlx : Computable (Prod.snd : (((List Bool × ℕ) × ℕ) × List (List Bool)) ×
          (List (List Bool) × List Bool) → List (List Bool) × List Bool) := Computable.snd
      have hl := Computable.fst.comp hlx
      have hx := Computable.snd.comp hlx
      have hy := Computable.fst.comp (Computable.fst.comp (Computable.fst.comp hq))
      have hL := Computable.snd.comp (Computable.fst.comp (Computable.fst.comp hq))
      have hm := Computable.snd.comp (Computable.fst.comp hq)
      have hmem := Primrec.not.to_comp.comp (computable_hasMemBits.comp (Computable.pair hx hl))
      have hgd : Computable (fun r : (((List Bool × ℕ) × ℕ) × List (List Bool)) ×
          (List (List Bool) × List Bool) => goodAt r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2.2) :=
        (hcomp_goodAt.comp (Computable.pair (Computable.pair hy hL) (Computable.pair hm hx))).of_eq
          fun _ => rfl
      have hcond := Primrec.and.to_comp.comp hmem hgd
      have happ := Primrec.list_concat.to_comp.comp hl hx
      exact (Computable.cond hcond happ hl).of_eq fun r => by
        dsimp only
        split_ifs with h <;> simp [h]
    exact (computable_list_foldl hlist hg hstep).of_eq fun _ => rfl
  have hcomp_seen : Computable (fun q : (List Bool × ℕ) × ℕ => seen q.1.1 q.1.2 q.2) := by
    have hs : Computable (Prod.snd : (List Bool × ℕ) × ℕ → ℕ) := Computable.snd
    have hstep : Computable₂ (fun (q : (List Bool × ℕ) × ℕ) (m_acc : ℕ × List (List Bool)) =>
        seenStep q.1.1 q.1.2 m_acc.1 m_acc.2) :=
      ((hcomp_seenStep.comp (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl).to₂
    exact (Computable.nat_rec hs (Computable.const []) hstep).of_eq fun _ => rfl
  have hcomp_stepOpt : Computable₂ stepOpt := by
    have ha : Computable (Prod.fst : (ℕ × List Bool) × ℕ → ℕ × List Bool) := Computable.fst
    have hget : Computable (fun q : ((ℕ × List Bool) × ℕ) × List Bool =>
        ((seen q.2 q.1.1.2.length q.1.2)[q.1.1.2.foldr Nat.bit 0]?).map Encodable.encode) := by
      have hq : Computable (Prod.fst : (((ℕ × List Bool) × ℕ) × List Bool) → (ℕ × List Bool) × ℕ) :=
        Computable.fst
      have hy : Computable (Prod.snd : (((ℕ × List Bool) × ℕ) × List Bool) → List Bool) :=
        Computable.snd
      have hL := Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.fst.comp hq))
      have hs' := Computable.snd.comp hq
      have hidx := Primrec.list_foldr_nat_bit.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp hq))
      have hlist : Computable (fun r : ((ℕ × List Bool) × ℕ) × List Bool =>
          seen r.2 r.1.1.2.length r.1.2) :=
        (hcomp_seen.comp (Computable.pair (Computable.pair hy hL) hs')).of_eq fun _ => rfl
      have hgetElem := Primrec.list_getElem?.to_comp.comp hlist hidx
      exact (Computable.option_map hgetElem (Primrec.encode.to_comp.comp Computable.snd).to₂).of_eq
        fun _ => rfl
    exact (Computable.option_bind (Primrec.decode.to_comp.comp (Computable.fst.comp ha))
      hget.to₂).of_eq fun _ => rfl
  have hdec : Partrec₂ dec := (Partrec.rfindOpt hcomp_stepOpt).to₂
  obtain ⟨c0, hc0⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hdec
  refine ⟨c0 + 1, fun n x y hxy => ?_⟩
  have hsupp_len := hD.support_len n (x, y) hxy
  have hDxy_pos : 0 < (D n (x, y)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hxy) (PMF.apply_ne_top _ _)
  have hDxy_le_marg : (D n (x, y)).toReal ≤ ((D n).map Prod.snd y).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.map_apply]
    have h1 : D n (x, y) =
        @ite ℝ≥0∞ (y = (x, y).2) (Classical.propDecidable _) (D n (x, y)) 0 := by simp
    rw [h1]
    exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D n a) 0) (x, y)
  have hcond_pos : 0 < pairCondProb (D n) x y :=
    div_pos hDxy_pos (lt_of_lt_of_le hDxy_pos hDxy_le_marg)
  have hcond_le1 : pairCondProb (D n) x y ≤ 1 :=
    (div_le_one (lt_of_lt_of_le hDxy_pos hDxy_le_marg)).mpr hDxy_le_marg
  have hneg_nonneg : 0 ≤ -Real.logb 2 (pairCondProb (D n) x y) := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hcond_pos.le hcond_le1
    linarith
  let L : ℕ := Int.toNat ⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ + 1
  have hL_gt : -Real.logb 2 (pairCondProb (D n) x y) < (L : ℝ) := by
    have hfl_nonneg : 0 ≤ ⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ :=
      Int.floor_nonneg.mpr hneg_nonneg
    have hfl_lt := Int.lt_floor_add_one (-Real.logb 2 (pairCondProb (D n) x y))
    have hcast : ((Int.toNat ⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ : ℕ) : ℝ) =
        (⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]
    dsimp only [L]
    push_cast
    linarith
  have hL_le : (L : ℝ) ≤ -Real.logb 2 (pairCondProb (D n) x y) + 1 := by
    have hfl_nonneg : 0 ≤ ⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ :=
      Int.floor_nonneg.mpr hneg_nonneg
    have hfl_le := Int.floor_le (-Real.logb 2 (pairCondProb (D n) x y))
    have hcast : ((Int.toNat ⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ : ℕ) : ℝ) =
        (⌊-Real.logb 2 (pairCondProb (D n) x y)⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]
    dsimp only [L]
    push_cast
    linarith
  have hpowL : 1 / (2 : ℝ) ^ L < pairCondProb (D n) x y := by
    have hneg_lt : -(L : ℝ) < Real.logb 2 (pairCondProb (D n) x y) := by linarith
    have h1 : (2 : ℝ) ^ (-(L : ℝ)) < (2 : ℝ) ^ Real.logb 2 (pairCondProb (D n) x y) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) hcond_pos,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at h1
    exact h1
  obtain ⟨m, hm_good⟩ := hgood_complete n x y L hxy hpowL
  have hx_mem_seen : x ∈ seen y L (m + 1) :=
    hseen_step_mem y L m x (hsupp_len.1.trans hsupp_len.2.symm) hm_good
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hx_mem_seen
  have hidx_lt_pow : idx < 2 ^ L := lt_of_lt_of_le hidx_lt (hseen_len_lt y L (m + 1)).le
  let q := idx.bits ++ List.replicate (L - idx.bits.length) false
  obtain ⟨hq_len, hq_fold⟩ := bits_pad_lt_pow hidx_lt_pow
  change q.length = L at hq_len
  change q.foldr Nat.bit 0 = idx at hq_fold
  have hstepOpt_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ {v}, v ∈ stepOpt (Encodable.encode y, q) s₁ →
      v ∈ stepOpt (Encodable.encode y, q) s₂ := by
    intro s₁ s₂ hle v hv
    dsimp only [stepOpt] at hv ⊢
    rw [Encodable.encodek] at hv ⊢
    simp only [Option.bind_some, hq_len, hq_fold, Option.mem_def,
      Option.map_eq_some_iff] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨rest, hr⟩ := hseen_mono (y := y) (L := L) hle
    have hw' : (seen y L s₂)[idx]? = some w := by
      rw [hr]
      have hidx_len : idx < (seen y L s₁).length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hw
        cases hw
      rw [List.getElem?_append_left hidx_len]
      exact hw
    exact ⟨w, hw', rfl⟩
  have hmem_step : Encodable.encode x ∈ stepOpt (Encodable.encode y, q) (m + 1) := by
    dsimp only [stepOpt]
    rw [Encodable.encodek]
    simp only [Option.bind_some, hq_len, hq_fold, Option.mem_def, Option.map_eq_some_iff]
    exact ⟨x, by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq], rfl⟩
  have hmem_dec : Encodable.encode x ∈ dec (Encodable.encode y) q := by
    dsimp only [dec]
    rw [Nat.rfindOpt_mono (fun hle => hstepOpt_mono hle)]
    exact ⟨m + 1, hmem_step⟩
  have hk_le := hc0 (Encodable.encode y) q (Encodable.encode x) hmem_dec
  have hne := condKPlain_ne_top x y
  have hk_nat : (condKPlain x y).toNat ≤ q.length + c0 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
    simpa [condKPlain_eq] using hk_le
  have hk_real : ((condKPlain x y).toNat : ℝ) ≤ (L : ℝ) + (c0 : ℝ) := by
    have : (condKPlain x y).toNat ≤ L + c0 := hq_len ▸ hk_nat
    exact_mod_cast this
  push_cast
  linarith


end Papers.arxiv_2409_12744
