module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.LegendreThreeSquares
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Complexity.Classes.Oracle.BinarySearch
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SLPs as Sums of Three Squares (§2.1 and §2.2)

Formalization of the three-squares lower and upper bounds in *PosSLP and Sum of Squares*
(`arXiv:2403.00115`):

- `exists_isThreeSoS_pair` (`lem:nn23sos`): for every `n : ℕ`, at least one of `n` or `n + 2`
  is a sum of three integer squares.
- `not_isThreeSoS_seven_mul_pow_four` (`lem:gen3sos`): for every `M > 0`, `7 * M ^ 4` is not
  a sum of three integer squares.
- `equSLP_reduces_threeSoSSLP` (`lem:3sosseqslphard`): `EquSLP ≤_P ThreeSoSSLP`.
- `posSLP_mem_PWithOracle_threeSoSSLP` / `posSLP_turingReducible_threeSoSSLP` (`thm:3soshard`):
  `PosSLP ∈ P^{ThreeSoSSLP}` (equivalently `PosSLP ≤^P_T ThreeSoSSLP`).
- `threeSoSSLP_mem_PWithOracle_div2SLP_posSLP` (`thm:threesostodivslp`):
  `ThreeSoSSLP ∈ P^{{Div2SLP, PosSLP}}`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity IntSLP Turing.MultiTapeTM

/-! ### Section 2.1: Lower Bound for `3SoSSLP` -/

/-- **Lemma (`lem:nn23sos`)**: For every `n : ℕ`, at least one of `n` and `n + 2` is a sum of
three integer squares. -/
theorem exists_isThreeSoS_pair (n : ℕ) :
    IsThreeSoS (n : ℤ) ∨ IsThreeSoS ((n + 2 : ℕ) : ℤ) := by
  by_cases hn : IsThreeSoS (n : ℤ)
  · exact Or.inl hn
  · right
    rw [isThreeSoS_nat_iff] at hn ⊢
    push Not at hn
    obtain ⟨a, k, rfl⟩ := hn
    rintro ⟨b, c, hbc⟩
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have h4 : 4 ∣ 4 ^ (b' + 1) * (8 * c + 7) := by
          rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) _
        rw [← hbc] at h4
        omega
    | succ a' =>
      have h4a : 4 ∣ 4 ^ (a' + 1) * (8 * k + 7) := by
        rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) _
      cases b with
      | zero =>
        have heven : 2 ∣ 4 ^ (a' + 1) * (8 * k + 7) + 2 :=
          dvd_add (dvd_trans (by decide : 2 ∣ 4) h4a) dvd_rfl
        rw [hbc] at heven
        omega
      | succ b' =>
        have h4b : 4 ∣ 4 ^ (b' + 1) * (8 * c + 7) := by
          rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) _
        rw [← hbc] at h4b
        have h42 : 4 ∣ 2 := (Nat.dvd_add_right h4a).mp h4b
        omega

/-- **Lemma (`lem:gen3sos`)**: For every strictly positive integer `M > 0`, `7 * M ^ 4` is not
a sum of three integer squares. -/
theorem not_isThreeSoS_seven_mul_pow_four {M : ℤ} (hM : 0 < M) :
    ¬ IsThreeSoS (7 * M ^ 4) := by
  let m : ℕ := M.toNat
  have hm_pos : 0 < m := by omega
  have hM_eq : M = (m : ℤ) := by omega
  let e : ℕ := m.factorization 2
  have hdvd : 2 ^ e ∣ m := Nat.ordProj_dvd m 2
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : u % 2 = 1 := by
    by_contra heven
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (e + 1) ∣ m := by
      rw [hu, pow_succ]
      exact mul_dvd_mul_left (2 ^ e) h2u
    have hle : e + 1 ≤ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hu4_mod8 : u ^ 4 % 8 = 1 := by
    have h : u ^ 4 % 8 = (u % 8) ^ 4 % 8 := by
      rw [Nat.pow_mod]
    rw [h]
    have hmod : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases hmod with h | h | h | h <;> rw [h] <;> norm_num
  have h7u4_mod8 : (7 * u ^ 4) % 8 = 7 := by
    rw [Nat.mul_mod, hu4_mod8]
  have h7m4 : 7 * m ^ 4 = 4 ^ (2 * e) * (8 * ((7 * u ^ 4) / 8) + 7) := by
    have hdiv : 8 * ((7 * u ^ 4) / 8) + 7 = 7 * u ^ 4 := by omega
    rw [hdiv, hu, mul_pow, ← pow_mul]
    have h4 : 4 ^ (2 * e) = 2 ^ (e * 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [h4]; ring
  have hcast : 7 * M ^ 4 = ((4 ^ (2 * e) * (8 * ((7 * u ^ 4) / 8) + 7) : ℕ) : ℤ) := by
    rw [← h7m4, hM_eq]; push_cast; ring
  rw [hcast]
  exact not_isThreeSoS_four_pow_mul_eight_add_seven (2 * e) ((7 * u ^ 4) / 8)

/-- Polynomial-time gadget `P ↦ 7 * (P^2)^4` reducing `EquSLP` to `ThreeSoSSLP`. -/
def equToThreeSoSGadget (P : IntSLP) : IntSLP :=
  IntSLP.mul (IntSLP.ofNatBinary 7) P.sq.sq.sq

theorem eval_equToThreeSoSGadget (P : IntSLP) :
    (equToThreeSoSGadget P).eval = 7 * (P.eval ^ 2) ^ 4 := by
  simp only [equToThreeSoSGadget, IntSLP.eval_mul, IntSLP.eval_ofNatBinary, IntSLP.eval_sq]
  push_cast; ring

@[fun_prop]
theorem computableInPolyTime_equToThreeSoSGadget :
    ComputableInPolyTime equToThreeSoSGadget encIntSLP encIntSLP :=
  IntSLP.computableInPolyTime_mul.comp
    ((ComputableInPolyTime.const (IntSLP.ofNatBinary 7)).prod
      (IntSLP.computableInPolyTime_sq.comp
        (IntSLP.computableInPolyTime_sq.comp IntSLP.computableInPolyTime_sq)))

/-- **Lemma (`lem:3sosseqslphard`)**: `EquSLP ≤_P ThreeSoSSLP`. -/
theorem equSLP_reduces_threeSoSSLP :
    PolyTimeReducible encIntSLP encIntSLP EquSLP ThreeSoSSLP := by
  refine ⟨equToThreeSoSGadget, computableInPolyTime_equToThreeSoSGadget, fun P => ?_⟩
  change P.eval = 0 ↔ IsThreeSoS (equToThreeSoSGadget P).eval
  rw [eval_equToThreeSoSGadget]
  constructor
  · intro h0
    rw [h0]
    exact ⟨0, 0, 0, by norm_num⟩
  · intro h3
    by_contra hne
    have hM : 0 < P.eval ^ 2 := sq_pos_of_ne_zero hne
    exact not_isThreeSoS_seven_mul_pow_four hM h3

/-- **Theorem (`thm:3soshard`)**: `PosSLP ∈ P^{ThreeSoSSLP}`. -/
theorem posSLP_mem_PWithOracle_threeSoSSLP :
    PosSLP ∈ PWithOracle (encIntSLP '' ThreeSoSSLP) encIntSLP := by
  classical
  let O := encIntSLP '' ThreeSoSSLP
  let qMem : (IntSLP → IntSLP) → (IntSLP → Bool) :=
    fun f P => decide (encIntSLP (f P) ∈ O)
  have hQuery : ∀ {f : IntSLP → IntSLP}, ComputableInPolyTime f encIntSLP encIntSLP →
      ComputableInPolyTimeWithOracle O (qMem f) encIntSLP encBool := fun hf =>
    (computableInPolyTimeWithOracle_mem O).preprocess hf.encoding_comp
  have hfEq0 : ComputableInPolyTime equToThreeSoSGadget encIntSLP encIntSLP := by fun_prop
  have hfEqm1 : ComputableInPolyTime
      (fun P : IntSLP => equToThreeSoSGadget (IntSLP.add P IntSLP.one))
      encIntSLP encIntSLP :=
    computableInPolyTime_equToThreeSoSGadget.comp
      (IntSLP.computableInPolyTime_add.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const IntSLP.one)))
  have hfEqm2 : ComputableInPolyTime
      (fun P : IntSLP => equToThreeSoSGadget (IntSLP.add P (IntSLP.ofNatBinary 2)))
      encIntSLP encIntSLP :=
    computableInPolyTime_equToThreeSoSGadget.comp
      (IntSLP.computableInPolyTime_add.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (IntSLP.ofNatBinary 2))))
  have hfAdd2 : ComputableInPolyTime
      (fun P : IntSLP => IntSLP.add P (IntSLP.ofNatBinary 2))
      encIntSLP encIntSLP :=
    IntSLP.computableInPolyTime_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (IntSLP.ofNatBinary 2)))
  have hq0 := hQuery hfEq0
  have hqm1 := hQuery hfEqm1
  have hqm2 := hQuery hfEqm2
  have hsos0 := hQuery ComputableInPolyTime.id'
  have hsos2 := hQuery hfAdd2
  have hall := hq0.prod (hqm1.prod (hqm2.prod (hsos0.prod hsos2)))
  let combine : Bool × Bool × Bool × Bool × Bool → Bool :=
    fun b => !(b.1 || b.2.1 || b.2.2.1) && (b.2.2.2.1 || b.2.2.2.2)
  refine ⟨fun P => combine (qMem equToThreeSoSGadget P,
      qMem (fun Q => equToThreeSoSGadget (IntSLP.add Q IntSLP.one)) P,
      qMem (fun Q => equToThreeSoSGadget (IntSLP.add Q (IntSLP.ofNatBinary 2))) P,
      qMem id P, qMem (fun Q => IntSLP.add Q (IntSLP.ofNatBinary 2)) P),
    hall.map (ComputableInPolyTime.of_finite combine), fun P => ?_⟩
  have hO_iff : ∀ Q : IntSLP, encIntSLP Q ∈ O ↔ IsThreeSoS Q.eval := fun Q =>
    encIntSLP.injective.mem_set_image
  have heq_iff : ∀ Q : IntSLP, encIntSLP (equToThreeSoSGadget Q) ∈ O ↔ Q.eval = 0 := by
    intro Q
    rw [hO_iff, eval_equToThreeSoSGadget]
    constructor
    · intro h3
      by_contra hne
      exact not_isThreeSoS_seven_mul_pow_four (sq_pos_of_ne_zero hne) h3
    · intro h0; rw [h0]; exact ⟨0, 0, 0, by norm_num⟩
  have h1 : qMem equToThreeSoSGadget P = true ↔ P.eval = 0 := by
    simp only [qMem, decide_eq_true_eq, heq_iff]
  have h2 : qMem (fun Q => equToThreeSoSGadget (IntSLP.add Q IntSLP.one)) P = true ↔
      P.eval = -1 := by
    simp only [qMem, decide_eq_true_eq, heq_iff, IntSLP.eval_add, IntSLP.eval_one]
    omega
  have h3 : qMem (fun Q => equToThreeSoSGadget (IntSLP.add Q (IntSLP.ofNatBinary 2))) P = true ↔
      P.eval = -2 := by
    simp only [qMem, decide_eq_true_eq, heq_iff, IntSLP.eval_add, IntSLP.eval_ofNatBinary]
    omega
  have h4 : qMem id P = true ↔ IsThreeSoS P.eval := by
    simp only [qMem, id_eq, decide_eq_true_eq, hO_iff]
  have h5 : qMem (fun Q => IntSLP.add Q (IntSLP.ofNatBinary 2)) P = true ↔
      IsThreeSoS (P.eval + 2) := by
    simp only [qMem, decide_eq_true_eq, hO_iff, IntSLP.eval_add, IntSLP.eval_ofNatBinary]
    rfl
  change 0 < P.eval ↔ combine _ = true
  simp only [combine, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Bool.eq_false_iff,
    ne_eq, h1, h2, h3, h4, h5]
  constructor
  · intro hpos
    refine ⟨by omega, ?_⟩
    have hpair := exists_isThreeSoS_pair P.eval.toNat
    have heq : (P.eval.toNat : ℤ) = P.eval := Int.toNat_of_nonneg (by omega)
    rcases hpair with h | h
    · left; rwa [heq] at h
    · right; push_cast at h; rwa [heq] at h
  · rintro ⟨hne, hsos | hsos⟩
    · have hnn := (isThreeSoS_iff P.eval).mp hsos |>.1
      omega
    · have hnn := (isThreeSoS_iff (P.eval + 2)).mp hsos |>.1
      omega

/-- **Theorem (`thm:3soshard`, Turing-reducibility form)**: `PosSLP ≤^P_T ThreeSoSSLP`. -/
theorem posSLP_turingReducible_threeSoSSLP :
    PolyTimeTuringReducible encIntSLP encIntSLP PosSLP ThreeSoSSLP :=
  posSLP_mem_PWithOracle_threeSoSSLP

/-! ### Section 2.2: Upper Bound `3SoSSLP ∈ P^{{Div2SLP, PosSLP}}` (`thm:threesostodivslp`) -/

/-- Auxiliary binary-search oracle language matching `BinarySearch.search`'s query format
`encPair encBits encNat (encIntSLP P, k)` for `(P, k) ∈ Div2SLP`. -/
private def div2SearchOracle : Set (List Bool) :=
  {w | ∃ P : IntSLP, ∃ k : ℕ, w = encPair encBits encNat (encIntSLP P, k) ∧ (P, k) ∈ Div2SLP}

private theorem div2SearchOracle_reduces_taggedUnion :
    PolyTimeReducible encBits encBits div2SearchOracle
      (taggedUnion (encPair encIntSLP encNat '' Div2SLP) (encIntSLP '' PosSLP)) := by
  let D := Decoder.pair Decoder.bits Decoder.nat
  let dec : List Bool → IntSLP × ℕ := fun w =>
    let p := D.decode w
    (IntSLP.decoderIntSLP.decode p.1, p.2)
  let valid : List Bool → Bool := fun w =>
    let p := D.decode w
    let P := IntSLP.decoderIntSLP.decode p.1
    (encIntSLP P == p.1) && (encPair encBits encNat (p.1, p.2) == w)
  let noWord : List Bool := false :: encPair encIntSLP encNat (IntSLP.one, 1)
  let red : List Bool → List Bool := fun w =>
    if valid w then false :: encPair encIntSLP encNat (dec w) else noWord
  have hD : ComputableInPolyTime D.decode encBits (encPair encBits encNat) :=
    D.computableInPolyTime
  have hP : ComputableInPolyTime (fun w => (dec w).1) encBits encIntSLP :=
    IntSLP.decoderIntSLP.computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits encNat).comp hD)
  have hk : ComputableInPolyTime (fun w => (dec w).2) encBits encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp hD
  have hdec : ComputableInPolyTime dec encBits (encPair encIntSLP encNat) := hP.prod hk
  have hvalid : ComputableInPolyTime valid encBits encBool := by
    have hp1 : ComputableInPolyTime (fun w => (D.decode w).1) encBits encBits :=
      (ComputableInPolyTime.fst encBits encNat).comp hD
    have heq1 : ComputableInPolyTime (fun w => encIntSLP (dec w).1 == (D.decode w).1)
        encBits encBool :=
      hP.encoding_comp.beq hp1
    have hencPair : ComputableInPolyTime
        (fun w => encPair encBits encNat ((D.decode w).1, (D.decode w).2)) encBits encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encNat) (encOut := encBits)
        fun _ => rfl).comp hD
    have heq2 : ComputableInPolyTime
        (fun w => encPair encBits encNat ((D.decode w).1, (D.decode w).2) == w)
        encBits encBool :=
      hencPair.beq ComputableInPolyTime.id'
    exact heq1.bool_and' heq2
  have htrue : ComputableInPolyTime (fun w => false :: encPair encIntSLP encNat (dec w))
      encBits encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hdec.encoding_comp
  have hred : ComputableInPolyTime red encBits encBits :=
    ComputableInPolyTime.ite hvalid htrue (ComputableInPolyTime.const noWord)
  refine ⟨red, hred, fun w => ?_⟩
  by_cases hv : valid w = true
  · have hpair : encPair encBits encNat ((D.decode w).1, (D.decode w).2) = w := by
      have := (Bool.and_eq_true _ _).mp hv |>.2
      exact beq_iff_eq.mp this
    have hPeq : encIntSLP (dec w).1 = (D.decode w).1 := by
      have := (Bool.and_eq_true _ _).mp hv |>.1
      exact beq_iff_eq.mp this
    have hw_eq : w = encPair encBits encNat (encIntSLP (dec w).1, (dec w).2) := by
      rw [hPeq]; exact hpair.symm
    have hred_eq : red w = false :: encPair encIntSLP encNat (dec w) := by
      simp [red, hv]
    rw [hred_eq]
    change w ∈ div2SearchOracle ↔ encPair encIntSLP encNat (dec w) ∈
      encPair encIntSLP encNat '' Div2SLP
    rw [(encPair encIntSLP encNat).injective.mem_set_image]
    constructor
    · rintro ⟨P, k, hwk, hdiv⟩
      rw [hw_eq] at hwk
      have h1 := (encPair encBits encNat).injective hwk
      have hP' : (dec w).1 = P := encIntSLP.injective (congrArg Prod.fst h1)
      have hk' : (dec w).2 = k := congrArg Prod.snd h1
      rwa [show dec w = (P, k) from Prod.ext hP' hk']
    · intro hdiv
      exact ⟨(dec w).1, (dec w).2, hw_eq, hdiv⟩
  · have hred_eq : red w = noWord := by simp [red, hv]
    rw [hred_eq]
    have hno : noWord ∉
        taggedUnion (encPair encIntSLP encNat '' Div2SLP) (encIntSLP '' PosSLP) := by
      change encPair encIntSLP encNat (IntSLP.one, 1) ∉ encPair encIntSLP encNat '' Div2SLP
      rw [(encPair encIntSLP encNat).injective.mem_set_image, mem_Div2SLP]
      simp
    have hnot : w ∉ div2SearchOracle := by
      rintro ⟨P, k, rfl, _⟩
      apply hv
      simp only [valid, D, Decoder.decode_enc, beq_self_eq_true, Bool.and_self]
    exact ⟨fun h => absurd h hnot, fun h => absurd h hno⟩

/-- **Theorem (`thm:threesostodivslp`)**: `ThreeSoSSLP ∈ P^{{Div2SLP, PosSLP}}`.
The combined oracle `{Div2SLP, PosSLP}` is represented canonically as
`taggedUnion (encPair encIntSLP encNat '' Div2SLP) (encIntSLP '' PosSLP)`. -/
theorem threeSoSSLP_mem_PWithOracle_div2SLP_posSLP :
    ThreeSoSSLP ∈
      PWithOracle (taggedUnion (encPair encIntSLP encNat '' Div2SLP) (encIntSLP '' PosSLP))
        encIntSLP := by
  classical
  let O := taggedUnion (encPair encIntSLP encNat '' Div2SLP) (encIntSLP '' PosSLP)
  -- Binary search for the 2-adic valuation `v₂(|P.eval|)` using `div2SearchOracle`.
  let searchFn : IntSLP → ℕ := fun P =>
    Cslib.OracleComp.interpret (m := Id) (languageOracle div2SearchOracle)
      (BinarySearch.search (encIntSLP P) (P.size + 1))
  have hsearch_div2 :
      ComputableInPolyTimeWithOracle div2SearchOracle searchFn encIntSLP encNat := by
    refine ⟨fun P => BinarySearch.search (encIntSLP P) (P.size + 1), ?_, fun _ => rfl⟩
    exact BinarySearch.isOraclePPTOn_search
      (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.unary_succ.comp IntSLP.computableInPolyTime_size)
  have hsearch_O : ComputableInPolyTimeWithOracle O searchFn encIntSLP encNat :=
    hsearch_div2.of_polyTimeReducible div2SearchOracle_reduces_taggedUnion
  -- Query `PosSLP` for `P` and `-P`, and `Div2SLP` for `(P + 2^t, t + 3)`.
  have hPos : ComputableInPolyTimeWithOracle O (fun P : IntSLP => decide (0 < P.eval))
      encIntSLP encBool := by
    have hq := (computableInPolyTimeWithOracle_mem O).preprocess
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
        (ComputableInPolyTime.of_eq (f := encIntSLP) (encIn := encIntSLP) (encOut := encBits)
          fun _ => rfl))
    convert hq using 1
    funext P
    change decide (0 < P.eval) = decide (encIntSLP P ∈ encIntSLP '' PosSLP)
    rw [encIntSLP.injective.mem_set_image]
    exact decide_eq_decide.mpr Iff.rfl
  have hNegPos : ComputableInPolyTimeWithOracle O (fun P : IntSLP => decide (P.eval < 0))
      encIntSLP encBool := by
    have hq := hPos.preprocess IntSLP.computableInPolyTime_neg
    convert hq using 1
    funext P
    simp only [IntSLP.eval_neg, Left.neg_pos_iff]
  have hDivCheck : ComputableInPolyTimeWithOracle O
      (fun p : IntSLP × ℕ => decide (2 ^ (p.2 + 3) ∣ (p.1.eval + (2 : ℤ) ^ p.2).natAbs))
      (encPair encIntSLP encNat) encBool := by
    have hQ : ComputableInPolyTime
        (fun p : IntSLP × ℕ => (IntSLP.add p.1 (IntSLP.powTwo p.2), p.2 + 3))
        (encPair encIntSLP encNat) (encPair encIntSLP encNat) :=
      (IntSLP.computableInPolyTime_add.comp
        ((ComputableInPolyTime.fst encIntSLP encNat).prod
          (IntSLP.computableInPolyTime_powTwo.comp
            (ComputableInPolyTime.snd encIntSLP encNat)))).prod
        ((ComputableInPolyTime.snd encIntSLP encNat).binary_add'
          (ComputableInPolyTime.const 3))
    have hq := (computableInPolyTimeWithOracle_mem O).preprocess
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hQ.encoding_comp)
    convert hq using 1
    funext ⟨P, t⟩
    change decide (2 ^ (t + 3) ∣ (P.eval + (2 : ℤ) ^ t).natAbs) =
      decide (encPair encIntSLP encNat (IntSLP.add P (IntSLP.powTwo t), t + 3) ∈
        encPair encIntSLP encNat '' Div2SLP)
    rw [(encPair encIntSLP encNat).injective.mem_set_image, mem_Div2SLP]
    simp
  have hDivAtT : ComputableInPolyTimeWithOracle O
      (fun P : IntSLP => decide (2 ^ (searchFn P + 3) ∣ (P.eval + (2 : ℤ) ^ searchFn P).natAbs))
      encIntSLP encBool :=
    hDivCheck.comp_with hsearch_O
  have hEvenT : ComputableInPolyTimeWithOracle O
      (fun P : IntSLP => decide (searchFn P % 2 = 0)) encIntSLP encBool :=
    hsearch_O.map (by
      have hmod : ComputableInPolyTime (fun t : ℕ => t % 2) encNat encNat :=
        ComputableInPolyTime.id'.binary_mod' (ComputableInPolyTime.const 2)
      have hev : ComputableInPolyTime (fun t : ℕ => decide (t % 2 = 0)) encNat encBool :=
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hmod)).of_enc_eq
          fun t => congrArg encBool (by
            cases h : t % 2 <;> simp [h])
      exact hev)
  let decider : IntSLP → Bool := fun P =>
    if decide (P.eval < 0) then false
    else if !decide (0 < P.eval) then true
    else !(decide (searchFn P % 2 = 0) &&
      decide (2 ^ (searchFn P + 3) ∣ (P.eval + (2 : ℤ) ^ searchFn P).natAbs))
  have hdecider : ComputableInPolyTimeWithOracle O decider encIntSLP encBool := by
    have hall := hNegPos.prod (hPos.prod (hEvenT.prod hDivAtT))
    let f : Bool × Bool × Bool × Bool → Bool := fun b =>
      if b.1 then false else if !b.2.1 then true else !(b.2.2.1 && b.2.2.2)
    exact hall.map (ComputableInPolyTime.of_finite f)
  refine ⟨decider, hdecider, fun P => ?_⟩
  change IsThreeSoS P.eval ↔ decider P = true
  rcases lt_trichotomy P.eval 0 with hneg | hzero | hpos
  · have hnot : ¬ IsThreeSoS P.eval := fun h => by
      have := (isThreeSoS_iff P.eval).mp h |>.1; omega
    simp [decider, hneg, hnot]
  · have hyes : IsThreeSoS 0 := ⟨0, 0, 0, by omega⟩
    simp [decider, hzero, hyes]
  · -- Positive case `0 < P.eval`: `searchFn P = P.eval.natAbs.factorization 2`.
    let n : ℕ := P.eval.natAbs
    have hn_pos : 0 < n := Int.natAbs_pos.mpr (by omega)
    let t : ℕ := n.factorization 2
    have hsearch_eq : searchFn P = t := by
      apply BinarySearch.interpret_id_search
      · intro k
        constructor
        · rintro ⟨P', k', hpair, hdiv⟩
          have h1 := (encPair encBits encNat).injective hpair
          have hP' : P = P' := encIntSLP.injective (congrArg Prod.fst h1)
          have hk' : k = k' := congrArg Prod.snd h1
          subst hP'; subst hk'
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hn_pos.ne').mp hdiv
        · intro hk
          exact ⟨P, k, rfl, (Nat.prime_two.pow_dvd_iff_le_factorization hn_pos.ne').mpr hk⟩
      · have hle1 : 2 ^ t ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n 2)
        have hle2 : n ≤ 2 ^ (2 ^ P.size) := P.natAbs_eval_le
        have ht_le : t ≤ 2 ^ P.size :=
          (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hle1.trans hle2)
        have : 2 ^ P.size < 2 ^ (P.size + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
        omega
    have hnot_neg : ¬ P.eval < 0 := by omega
    have hdec : decider P = true ↔
        t % 2 ≠ 0 ∨ ¬ 2 ^ (t + 3) ∣ (P.eval + (2 : ℤ) ^ t).natAbs := by
      simp only [decider, hnot_neg, hpos, hsearch_eq, decide_false, decide_true,
        Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rw [hdec]
    have hPn : P.eval = (n : ℤ) := by
      have := Int.natAbs_of_nonneg (by omega : 0 ≤ P.eval)
      omega
    rw [hPn, isThreeSoS_nat_iff]
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd n 2
    have hm_odd : m % 2 = 1 := by
      by_contra heven
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hpow : 2 ^ (t + 1) ∣ n := by
        rw [hm, pow_succ]; exact mul_dvd_mul_left (2 ^ t) h2m
      have : t + 1 ≤ t := (Nat.prime_two.pow_dvd_iff_le_factorization hn_pos.ne').mp hpow
      omega
    have hsum_nat : ((n : ℤ) + (2 : ℤ) ^ t).natAbs = 2 ^ t * (m + 1) := by
      have hcast : (n : ℤ) + (2 : ℤ) ^ t = ((2 ^ t * (m + 1) : ℕ) : ℤ) := by
        rw [hm]; push_cast; ring
      rw [hcast, Int.natAbs_natCast]
    rw [hsum_nat]
    have hdvd_iff : 2 ^ (t + 3) ∣ 2 ^ t * (m + 1) ↔ m % 8 = 7 := by
      rw [pow_add, mul_dvd_mul_iff_left (by positivity : 2 ^ t ≠ 0)]
      have : 2 ^ 3 = 8 := by norm_num
      rw [this]
      omega
    rw [hdvd_iff]
    constructor
    · intro hnot
      by_cases heven : t % 2 = 0
      · right
        intro hm7
        apply hnot
        refine ⟨t / 2, m / 8, ?_⟩
        have ht2 : 2 * (t / 2) = t := by omega
        have h4 : 4 ^ (t / 2) = 2 ^ t := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ht2]
        rw [h4, hm]
        congr 1; omega
      · exact Or.inl heven
    · intro hor
      rintro ⟨a, k, hak⟩
      have heq : 2 ^ (2 * a) * (8 * k + 7) = 2 ^ t * m := by
        have h4 : 4 ^ a = 2 ^ (2 * a) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [← h4, ← hak, hm]
      have h2a_eq : 2 * a = t := by
        have hfac := congrArg (fun x => x.factorization 2) heq
        have hcop1 : (8 * k + 7).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by omega)
        have hcop2 : m.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by omega)
        rw [Nat.factorization_mul (by positivity) (by omega),
          Nat.factorization_mul (by positivity) (by omega)] at hfac
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same, hcop1, hcop2, add_zero] at hfac
        exact hfac
      have hm_eq : m = 8 * k + 7 := by
        rw [h2a_eq] at heq
        exact (mul_left_cancel₀ (by positivity : 2 ^ t ≠ 0) heq).symm
      rcases hor with hodd | hm7
      · omega
      · exact hm7 (by omega)

end Papers.arxiv_2403_00115
