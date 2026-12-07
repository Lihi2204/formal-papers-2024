module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.MinorityPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Minority: Level-by-Level `degLex` Multivariate Division and Coefficient Bounds

This module constructs the explicit reverse-`degLex` level-by-level multivariate division
algorithm (`divMonomStep`, `divLevel`, `divDownFrom`, `minorityProveRaw`) against the
`d`-truncated reduced `degLex` Gröbner basis of Algorithm 1, proves its polynomial-time step
certificate (`polytime_divMonomStep`), and establishes polynomial bit-size bounds (`levelDen`,
`levelNum`, `divLevel_spec`) using the single-`±1`-same-degree-tail structure of Algorithm 1
basis polynomials.

## Main definitions

* `Papers.arxiv_2410_22102.divMonomStep`, `Papers.arxiv_2410_22102.divLevel`,
  `Papers.arxiv_2410_22102.divDownFrom`, `Papers.arxiv_2410_22102.minorityProveRaw`:
  explicit `degLex` Gröbner division and membership-certificate extractor.
* `Papers.arxiv_2410_22102.PreLevelInv`: joint algebraic and bit-size invariant across degree
  levels.

## Main results

* `Papers.arxiv_2410_22102.polytime_divMonomStep`: single monomial-elimination step runs in
  polynomial time.
* `Papers.arxiv_2410_22102.divLevel_spec`: each degree level preserves exact decomposition and
  polynomial coefficient bit-size.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

/-! ### Executable degree-by-degree `degLex` multivariate division with certificate tracking -/

section DegreeByDegreeDivision

/-- Division state `(cur, rem, cert)` tracking the remaining polynomial `cur`, irreducible
remainder `rem`, and accumulated `(cofactor, generator)` certificate `cert`. -/
abbrev DivState : Type := RawPoly × RawPoly × RawCert

/-- Canonical binary encoding of `DivState`. -/
abbrev encDivState : DivState ↪ List Bool :=
  encPair encRawPoly (encPair encRawPoly encRawCert)

/-- Encoded bit-length formula for `encDivState`. -/
theorem length_encDivState (st : DivState) :
    (encDivState st).length =
      2 * (encRawPoly st.1).length + 1 +
        (2 * (encRawPoly st.2.1).length + 1 + (encRawCert st.2.2).length) := by
  simp [encDivState]

/-- Find the first basis element `g ∈ G` whose leading monomial divides `μ`, returning `(ν, g)`
with `LM(g) * ν = μ`. -/
def findBasisDivisor (G : List RawPoly) (μ : RawMonom) : Option (RawMonom × RawPoly) :=
  match G.find? (fun g ↦ (rawMonomDiv μ (g.headD ([], 0)).1).isSome) with
  | none => none
  | some g =>
      match rawMonomDiv μ (g.headD ([], 0)).1 with
      | none => none
      | some ν => some (ν, g)

/-- Single monomial elimination step at `μ`: if `μ` has nonzero coefficient `c` in `cur`, either
reduce it against `findBasisDivisor G μ` (recording `(c X^ν, g)` in `cert`) or move `c X^μ` into
`rem`. -/
@[expose]
def divMonomStep (G : List RawPoly) (st : DivState) (μ : RawMonom) : DivState :=
  let cur := st.1
  let rem := st.2.1
  let cert := st.2.2
  match cur.find? (fun t ↦ decide (t.1 = μ)) with
  | none => st
  | some t =>
      let c := t.2
      match findBasisDivisor G μ with
      | none =>
          (rawPolySub cur (rawPolyMonom μ c), rawPolyAdd rem (rawPolyMonom μ c), cert)
      | some pr =>
          (rawPolySub cur (rawPolyMonomMul c pr.1 pr.2), rem,
            cert ++ [(rawPolyMonom pr.1 c, pr.2)])

/-- Eliminate all degree-`m` monomials in strictly decreasing `degLex` order. -/
@[expose]
def divLevel (G : List RawPoly) (n m : ℕ) (st : DivState) : DivState :=
  (enumMonomsDeg n m).reverse.foldl (divMonomStep G) st

/-- Fold characterization of `divLevel`. -/
theorem divLevel_eq_foldl (G : List RawPoly) (n m : ℕ) (st : DivState) :
    divLevel G n m st = (enumMonomsDeg n m).reverse.foldl (divMonomStep G) st := rfl

/-- Eliminate degree levels `m, m - 1, …, 0` successively. -/
@[expose]
def divDownFrom (G : List RawPoly) (n : ℕ) : ℕ → DivState → DivState
  | 0, st => divLevel G n 0 st
  | m + 1, st => divDownFrom G n m (divLevel G n (m + 1) st)

/-- Base case `divDownFrom G n 0 st = divLevel G n 0 st`. -/
theorem divDownFrom_zero (G : List RawPoly) (n : ℕ) (st : DivState) :
    divDownFrom G n 0 st = divLevel G n 0 st := rfl

/-- Step equation `divDownFrom G n (m + 1) st = divDownFrom G n m (divLevel G n (m + 1) st)`. -/
theorem divDownFrom_succ (G : List RawPoly) (n m : ℕ) (st : DivState) :
    divDownFrom G n (m + 1) st = divDownFrom G n m (divLevel G n (m + 1) st) := rfl

/-- Raw certificate finder for a polynomial `f` of total degree `≤ d` against a `d`-truncated
monic `degLex` Gröbner basis `G` (special-casing the unsatisfiable basis `[[([], 1)]]`). -/
@[expose]
def minorityProveRaw (d n : ℕ) (G : List RawPoly) (f : RawPoly) : Option RawCert :=
  if f.isEmpty then some []
  else if G = [[([], 1)]] then some [(f, [([], 1)])]
  else
    let res := divDownFrom G n d (f, ([], []))
    if res.2.1.isEmpty then some res.2.2 else none

/-- Conditional branch characterization of `minorityProveRaw`. -/
theorem minorityProveRaw_eq_ite (d n : ℕ) (G : List RawPoly) (f : RawPoly) :
    minorityProveRaw d n G f =
      if f.isEmpty then some []
      else if G = [[([], 1)]] then some [(f, [([], 1)])]
      else
        let res := divDownFrom G n d (f, ([], []))
        if res.2.1.isEmpty then some res.2.2 else none := rfl

/-- Bounded-degree Gröbner membership certificate finder for `IMPd Γ d` on a Boolean
minority-closed constraint language `Γ`. -/
@[expose]
noncomputable def minorityProveMembership {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (inp : IMPdInput Γ d) :
    Option (List (MvPolynomial (Fin inp.inst.numVars) ℚ ×
                  MvPolynomial (Fin inp.inst.numVars) ℚ)) :=
  let ri := instanceToRaw Γ inp.inst
  let G := minorityRawGB (minorityRawTemplates hΓ) d ri
  (minorityProveRaw d inp.inst.numVars G (mvPolyToRaw inp.poly)).map (rawToCert inp.inst.numVars)

/-! ### Polynomial-time computability of a single division step -/

/-- Uniform polynomial-time computability of `findBasisDivisor`. -/
theorem polytime_findBasisDivisor :
    ComputableInPolyTime (fun p : List RawPoly × RawMonom ↦ findBasisDivisor p.1 p.2)
      (encPair (encList encRawPoly) encRawMonom)
      (encOption (encPair encRawMonom encRawPoly)) := by
  let encIn := encPair (encList encRawPoly) encRawMonom
  have hG := ComputableInPolyTime.fst (encList encRawPoly) encRawMonom
  have hμ := ComputableInPolyTime.snd (encList encRawPoly) encRawMonom
  have hhd : ComputableInPolyTime (fun g : RawPoly ↦ (g.headD ([], 0)).1)
      encRawPoly encRawMonom :=
    ((ComputableInPolyTime.headD (encA := encPair encRawMonom encRat)
      (encL := encRawPoly) ([], (0 : ℚ)))).fst'
  have htest : ComputableInPolyTime (fun r : RawMonom × RawPoly ↦
      (rawMonomDiv r.1 (r.2.headD ([], 0)).1).isSome)
      (encPair encRawMonom encRawPoly) encBool :=
    (polytime_rawMonomDiv.comp
      ((ComputableInPolyTime.fst _ _).prod (hhd.comp (ComputableInPolyTime.snd _ _)))).optionIsSome
  have hf := ComputableInPolyTime.findWith htest hμ hG
  have hg := hf.optionGetDWithInput (ComputableInPolyTime.const (encOut := encRawPoly) [])
  have hdiv := polytime_rawMonomDiv.comp (hμ.prod (hhd.comp hg))
  have hν := hdiv.optionGetDWithInput (ComputableInPolyTime.const (encOut := encRawMonom) [])
  have hcond := ComputableInPolyTime.bool_and' hf.optionIsSome hdiv.optionIsSome
  refine (hcond.ite
    ((ComputableInPolyTime.optionSome (encPair encRawMonom encRawPoly)).comp (hν.prod hg))
    (ComputableInPolyTime.const none)).of_enc_eq fun ⟨G, μ⟩ ↦ ?_
  dsimp only [findBasisDivisor]
  refine congrArg (encOption (encPair encRawMonom encRawPoly)) ?_
  have haux : ∀ o : Option RawPoly,
      (match o with
        | none => none
        | some g => match rawMonomDiv μ (g.headD ([], 0)).1 with
          | none => none | some ν => some (ν, g)) =
      (if (o.isSome && (rawMonomDiv μ ((o.getD []).headD ([], 0)).1).isSome) = true then
        some ((rawMonomDiv μ ((o.getD []).headD ([], 0)).1).getD [], o.getD [])
      else none) := fun o ↦ by
    cases o with
    | none => rfl
    | some g =>
      have h2 : ∀ d : Option RawMonom,
          (match d with | none => none | some ν => some (ν, g)) =
          (if (true && d.isSome) = true then some (d.getD [], g) else none) :=
        fun d ↦ by cases d <;> rfl
      exact h2 _
  exact haux _

private def divNoneOp (r : DivState × (RawMonom × ℚ)) : DivState :=
  let m := rawPolyMonom r.2.1 r.2.2
  (rawPolySub r.1.1 m, rawPolyAdd r.1.2.1 m, r.1.2.2)

private def divSomeOp (r : DivState × (ℚ × (RawMonom × RawPoly))) : DivState :=
  (rawPolySub r.1.1 (rawPolyMonomMul r.2.1 r.2.2.1 r.2.2.2), r.1.2.1,
    r.1.2.2 ++ [(rawPolyMonom r.2.2.1 r.2.1, r.2.2.2)])

private theorem polytime_divNoneOp :
    ComputableInPolyTime divNoneOp
      (encPair encDivState (encPair encRawMonom encRat)) encDivState := by
  let encT := encPair encRawMonom encRat
  have hs := ComputableInPolyTime.fst encDivState encT
  have ht := ComputableInPolyTime.snd encDivState encT
  have hm := polytime_rawPolyMonom.comp ht
  exact (polytime_rawPolySub.comp (hs.fst'.prod hm)).prod
    ((polytime_rawPolyAdd.comp (hs.snd'.fst'.prod hm)).prod hs.snd'.snd')

private theorem polytime_divSomeOp :
    ComputableInPolyTime divSomeOp
      (encPair encDivState (encPair encRat (encPair encRawMonom encRawPoly))) encDivState := by
  let encCP := encPair encRawPoly encRawPoly
  let encX := encPair encRat (encPair encRawMonom encRawPoly)
  have hx := ComputableInPolyTime.snd encDivState encX
  have hmul := polytime_rawPolyMonomMul.comp ((hx.fst'.prod hx.snd'.fst').prod hx.snd'.snd')
  have hsub := polytime_rawPolySub.comp
    ((ComputableInPolyTime.fst encDivState encX).fst'.prod hmul)
  have hcp : ComputableInPolyTime
      (fun r : ℚ × (RawMonom × RawPoly) ↦ (rawPolyMonom r.2.1 r.1, r.2.2)) encX encCP :=
    (polytime_rawPolyMonom.comp
      ((ComputableInPolyTime.snd encRat (encPair encRawMonom encRawPoly)).fst'.prod
        (ComputableInPolyTime.fst encRat (encPair encRawMonom encRawPoly)))).prod
      (ComputableInPolyTime.snd encRat (encPair encRawMonom encRawPoly)).snd'
  have hsing : ComputableInPolyTime (fun x : RawPoly × RawPoly ↦ [x]) encCP (encList encCP) :=
    ((ComputableInPolyTime.cons encCP).comp
      (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.const (encOut := encList encCP) []))).of_enc_eq fun _ ↦ rfl
  have happ : ComputableInPolyTime
      (fun r : DivState × (ℚ × (RawMonom × RawPoly)) ↦
        r.1.2.2 ++ [(rawPolyMonom r.2.2.1 r.2.1, r.2.2.2)])
      (encPair encDivState encX) (encList encCP) :=
    ((ComputableInPolyTime.listAppend encCP).comp
      ((ComputableInPolyTime.fst encDivState encX).snd'.snd'.prod
        (hsing.comp (hcp.comp (ComputableInPolyTime.snd encDivState encX))))).of_enc_eq
      fun _ ↦ rfl
  exact (hsub.prod ((ComputableInPolyTime.fst encDivState encX).snd'.fst'.prod happ)).of_enc_eq
    fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl

private theorem divMonomStep_eq_ite (G : List RawPoly) (st : DivState) (μ : RawMonom) :
    divMonomStep G st μ =
      let o1 := st.1.find? (fun t ↦ decide (t.1 = μ))
      let o2 := findBasisDivisor G μ
      if o1.isSome = true then
        if o2.isSome = true then divSomeOp (st, ((o1.getD ([], 0)).2, o2.getD ([], [])))
        else divNoneOp (st, (μ, (o1.getD ([], 0)).2))
      else st := by
  dsimp only [divMonomStep]
  cases st.1.find? (fun t ↦ decide (t.1 = μ)) with
  | none => rfl
  | some t => cases findBasisDivisor G μ <;> rfl

/-- Uniform polynomial-time computability of `divMonomStep`. -/
theorem polytime_divMonomStep :
    let encS := encPair (encList encRawPoly) encDivState
    ComputableInPolyTime
      (fun p : (List RawPoly × DivState) × RawMonom ↦ (p.1.1, divMonomStep p.1.1 p.1.2 p.2))
      (encPair encS encRawMonom) encS := by
  intro encS
  let encT := encPair encRawMonom encRat
  let encIn := encPair encS encRawMonom
  have hp1 := ComputableInPolyTime.fst encS encRawMonom
  have hμ := ComputableInPolyTime.snd encS encRawMonom
  have hG := hp1.fst'
  have hst := hp1.snd'
  have hcur := hst.fst'
  have hrem := hst.snd'.fst'
  have hcert := hst.snd'.snd'
  have hft := ComputableInPolyTime.findWith
    ((ComputableInPolyTime.snd encRawMonom encT).fst'.decide_eq'
      (ComputableInPolyTime.fst encRawMonom encT))
    hμ hcur
  have hc := (hft.optionGetDWithInput
    (ComputableInPolyTime.const (encOut := encT) ([], (0 : ℚ)))).snd'
  have hfd := polytime_findBasisDivisor.comp (hG.prod hμ)
  have hpr := hfd.optionGetDWithInput
    (ComputableInPolyTime.const (encOut := encPair encRawMonom encRawPoly) ([], []))
  have hnext : ComputableInPolyTime (fun p : (List RawPoly × DivState) × RawMonom ↦
      divMonomStep p.1.1 p.1.2 p.2) encIn encDivState :=
    (hft.optionIsSome.ite
      (hfd.optionIsSome.ite (polytime_divSomeOp.comp (hst.prod (hc.prod hpr)))
        (polytime_divNoneOp.comp (hst.prod (hμ.prod hc)))) hst).of_enc_eq
      fun ⟨⟨G, st⟩, μ⟩ ↦ congrArg encDivState (divMonomStep_eq_ite G st μ)
  exact hG.prod hnext

/-! ### Rational integer-scaling arithmetic helpers (no denominator blow-up) -/

/-- If `q.den ∣ D` (`D ≥ 1`), then `q * D` is an integer (`den = 1`), `q.den ≤ D`, and
`q.num.natAbs ≤ (q * D).num.natAbs`. -/
private theorem rat_scaled_int {q : ℚ} {D : ℕ} (hD : 0 < D) (hdvd : q.den ∣ D) :
    (q * (D : ℚ)).den = 1 ∧
      q * (D : ℚ) = ((q * (D : ℚ)).num : ℚ) ∧
      q.den ≤ D ∧
      q.num.natAbs ≤ (q * (D : ℚ)).num.natAbs := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hD
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
  have heq : q * ((q.den * k : ℕ) : ℚ) = ((q.num * (k : ℤ) : ℤ) : ℚ) := by
    calc q * ((q.den * k : ℕ) : ℚ)
        = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * (k : ℚ)) := by
          rw [Nat.cast_mul, Rat.num_div_den]
      _ = (q.num : ℚ) * (k : ℚ) := by rw [← mul_assoc, div_mul_cancel₀ _ hqden_ne]
      _ = _ := by push_cast; rfl
  have hden : (q * ((q.den * k : ℕ) : ℚ)).den = 1 := by rw [heq]; exact Rat.den_intCast _
  have hnum : (q * ((q.den * k : ℕ) : ℚ)).num = q.num * (k : ℤ) := by
    rw [heq]; exact Rat.num_intCast _
  refine ⟨hden, by rw [hnum, heq], Nat.le_mul_of_pos_right q.den hk_pos, ?_⟩
  rw [hnum, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ hk_pos

/-- Scaling monotonicity: if `q.den ∣ D` (`D ≥ 1`), then for any `E ≥ 1`, `q.den ∣ E * D` and
`(q * (E * D)).num.natAbs = E * (q * D).num.natAbs`. -/
private theorem rat_scaled_mul {q : ℚ} {D : ℕ} (hD : 0 < D) (hdvd : q.den ∣ D) (E : ℕ) :
    q.den ∣ E * D ∧
      (q * ((E * D : ℕ) : ℚ)).num.natAbs = E * (q * (D : ℚ)).num.natAbs := by
  obtain ⟨_, hqD, _, _⟩ := rat_scaled_int hD hdvd
  refine ⟨dvd_mul_of_dvd_right hdvd E, ?_⟩
  set z : ℤ := (q * (D : ℚ)).num
  have heq : q * ((E * D : ℕ) : ℚ) = (((E : ℤ) * z : ℤ) : ℚ) := by
    rw [Nat.cast_mul, mul_left_comm, hqD, Int.cast_mul, Int.cast_natCast]
  rw [heq, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast]

/-- Scaled addition/subtraction: if `q₁.den ∣ D` and `q₂.den ∣ D` (`D ≥ 1`), then
`(q₁ - q₂).den ∣ D` and `((q₁ - q₂) * D).num.natAbs ≤ (q₁ * D).num.natAbs + (q₂ * D).num.natAbs`. -/
private theorem rat_scaled_sub {q₁ q₂ : ℚ} {D : ℕ} (hD : 0 < D)
    (h₁ : q₁.den ∣ D) (h₂ : q₂.den ∣ D) :
    (q₁ - q₂).den ∣ D ∧
      ((q₁ - q₂) * (D : ℚ)).num.natAbs ≤
        (q₁ * (D : ℚ)).num.natAbs + (q₂ * (D : ℚ)).num.natAbs := by
  obtain ⟨_, heq₁, _, _⟩ := rat_scaled_int hD h₁
  obtain ⟨_, heq₂, _, _⟩ := rat_scaled_int hD h₂
  set z₁ : ℤ := (q₁ * (D : ℚ)).num
  set z₂ : ℤ := (q₂ * (D : ℚ)).num
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hsub_mul : (q₁ - q₂) * (D : ℚ) = ((z₁ - z₂ : ℤ) : ℚ) := by
    rw [sub_mul, heq₁, heq₂]; push_cast; rfl
  have hsub_eq : q₁ - q₂ = ((z₁ - z₂ : ℤ) : ℚ) / (D : ℚ) := by
    rw [eq_div_iff hD_ne, hsub_mul]
  have hdvd : (q₁ - q₂).den ∣ D := by
    have hmul : ((q₁ - q₂).num : ℚ) * (D : ℚ) =
        ((z₁ - z₂ : ℤ) : ℚ) * ((q₁ - q₂).den : ℚ) := by
      have h1 : (q₁ - q₂) * (D : ℚ) = ((q₁ - q₂).num : ℚ) / ((q₁ - q₂).den : ℚ) * (D : ℚ) := by
        rw [Rat.num_div_den]
      have hqd : ((q₁ - q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q₁ - q₂).pos.ne'
      rw [hsub_mul] at h1
      field_simp [hqd] at h1
      linarith
    have hmulZ : (q₁ - q₂).num * (D : ℤ) = (z₁ - z₂) * ((q₁ - q₂).den : ℤ) := by
      exact_mod_cast hmul
    have hdvdZ : ((q₁ - q₂).den : ℤ) ∣ (q₁ - q₂).num * (D : ℤ) :=
      ⟨z₁ - z₂, by rw [hmulZ, mul_comm]⟩
    have hcop : IsCoprime ((q₁ - q₂).den : ℤ) (q₁ - q₂).num :=
      Int.isCoprime_iff_gcd_eq_one.2
        (by simpa [Int.gcd] using Nat.coprime_comm.1 (q₁ - q₂).reduced)
    exact Int.natCast_dvd_natCast.1 (hcop.dvd_of_dvd_mul_left hdvdZ)
  refine ⟨hdvd, ?_⟩
  rw [hsub_mul, Rat.num_intCast, sub_eq_add_neg]
  exact (Int.natAbs_add_le z₁ (-z₂)).trans (by rw [Int.natAbs_neg])

/-- Scaled product: if `c.den ∣ D` (`D ≥ 1`) and `a.den ∣ E` (`E ≥ 1`), then `(c * a).den ∣ E * D`
and `((c * a) * (E * D)).num.natAbs ≤ (c * D).num.natAbs * (E * a.num.natAbs)`. -/
private theorem rat_scaled_prod {c a : ℚ} {D E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hc : c.den ∣ D) (ha : a.den ∣ E) :
    (c * a).den ∣ E * D ∧
      ((c * a) * ((E * D : ℕ) : ℚ)).num.natAbs ≤
        (c * (D : ℚ)).num.natAbs * (E * a.num.natAbs) := by
  obtain ⟨_, hcD, _, _⟩ := rat_scaled_int hD hc
  obtain ⟨k, rfl⟩ := ha
  have hk_le : k ≤ a.den * k := Nat.le_mul_of_pos_left k a.pos
  have haden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.pos.ne'
  have haE : a * ((a.den * k : ℕ) : ℚ) = ((a.num * (k : ℤ) : ℤ) : ℚ) := by
    calc a * ((a.den * k : ℕ) : ℚ)
        = ((a.num : ℚ) / (a.den : ℚ)) * ((a.den : ℚ) * (k : ℚ)) := by
          rw [Nat.cast_mul, Rat.num_div_den]
      _ = (a.num : ℚ) * (k : ℚ) := by rw [← mul_assoc, div_mul_cancel₀ _ haden_ne]
      _ = _ := by push_cast; rfl
  set zc : ℤ := (c * (D : ℚ)).num
  set za : ℤ := a.num * (k : ℤ)
  have hmul : (c * a) * (((a.den * k) * D : ℕ) : ℚ) = ((zc * za : ℤ) : ℚ) := by
    calc c * a * (((a.den * k) * D : ℕ) : ℚ)
        = (c * (D : ℚ)) * (a * ((a.den * k : ℕ) : ℚ)) := by push_cast; ring
      _ = (zc : ℚ) * (za : ℚ) := by rw [hcD, haE]
      _ = _ := by push_cast; rfl
  have hdvd : (c * a).den ∣ (a.den * k) * D := by
    have hqd : ((c * a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (c * a).pos.ne'
    have h1 : (c * a) * (((a.den * k) * D : ℕ) : ℚ) =
        ((c * a).num : ℚ) / ((c * a).den : ℚ) * (((a.den * k) * D : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
    rw [hmul] at h1
    have h2 : ((zc * za : ℤ) : ℚ) * ((c * a).den : ℚ) =
        ((c * a).num : ℚ) * (((a.den * k) * D : ℕ) : ℚ) := by
      rw [h1]; field_simp [hqd]
    have hZ : (c * a).num * (((a.den * k) * D : ℕ) : ℤ) =
        ((c * a).den : ℤ) * (zc * za) := by
      have : (zc * za) * ((c * a).den : ℤ) = (c * a).num * (((a.den * k) * D : ℕ) : ℤ) := by
        exact_mod_cast h2
      linarith
    have hcop : IsCoprime ((c * a).den : ℤ) (c * a).num :=
      Int.isCoprime_iff_gcd_eq_one.2
        (by simpa [Int.gcd] using Nat.coprime_comm.1 (c * a).reduced)
    exact Int.natCast_dvd_natCast.1 (hcop.dvd_of_dvd_mul_left ⟨zc * za, hZ⟩)
  refine ⟨hdvd, ?_⟩
  rw [hmul, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hk_le)

/-- Degree-`m` scaled `ℓ₁` numerator norm of a polynomial `p` at denominator `D`. -/
private noncomputable def levelL1 (n m D : ℕ) (p : MvPolynomial (Fin n) ℚ) : ℕ :=
  ∑ α ∈ p.support with (monomToRaw α).length = m, (p.coeff α * (D : ℚ)).num.natAbs

/-- Coefficient lookup lemma for well-formed `RawPoly`. -/
theorem coeff_find_of_wf {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) {t : RawMonom × ℚ}
    (ht : t ∈ p) :
    (rawToMvPoly n p).coeff (rawToMonom n t.1) = t.2 := by
  have ht_wf := (hp.1 t ht).1
  rw [coeff_rawToMvPoly_of_wf hp, monomToRaw_rawToMonom ht_wf]
  cases hf : p.find? (fun s ↦ decide (s.1 = t.1)) with
  | none =>
    have := List.find?_eq_none.1 hf t ht
    simp at this
  | some s =>
    have hsm := List.mem_of_find?_eq_some hf
    have hseq : s.1 = t.1 := of_decide_eq_true (List.find?_some (p :=
      fun x : RawMonom × ℚ ↦ decide (x.1 = t.1)) hf)
    have hnd : p.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      hp.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
    have : s = t := by
      have haux : ∀ (l : RawPoly), l.Pairwise (fun a b ↦ a.1 ≠ b.1) → s ∈ l → t ∈ l → s = t := by
        intro l hl hs1 ht1
        induction l with
        | nil => cases ht1
        | cons u us ih =>
          obtain ⟨hu, hus⟩ := List.pairwise_cons.1 hl
          rcases List.mem_cons.1 hs1 with rfl | h1 <;>
            rcases List.mem_cons.1 ht1 with rfl | h2
          · rfl
          · exact absurd hseq (hu _ h2)
          · exact absurd hseq.symm (hu _ h1)
          · exact ih hus h1 h2
      exact haux p hnd hsm ht
    rw [this]

/-- Every nonzero coefficient of a well-formed `RawPoly` appears verbatim as a term. -/
theorem mem_of_coeff_ne_zero_of_wf {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p)
    {α : Fin n →₀ ℕ} (hα : (rawToMvPoly n p).coeff α ≠ 0) :
    (monomToRaw α, (rawToMvPoly n p).coeff α) ∈ p := by
  have hc := coeff_rawToMvPoly_of_wf hp α
  cases hf : p.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
  | none => rw [hf] at hc; exact absurd hc hα
  | some t =>
    rw [hf] at hc
    have htm := List.mem_of_find?_eq_some hf
    have hteq : t.1 = monomToRaw α := of_decide_eq_true (List.find?_some (p :=
      fun x : RawMonom × ℚ ↦ decide (x.1 = monomToRaw α)) hf)
    rcases t with ⟨tm, tq⟩
    dsimp at hteq hc
    subst hteq hc
    exact htm

private theorem length_le_card_support_of_wf {n : ℕ} {p : RawPoly} (hp : RawPoly.WF n p) :
    p.length ≤ (rawToMvPoly n p).support.card := by
  have hnd : p.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    hp.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
  have hinj : (p.map fun t ↦ rawToMonom n t.1).Nodup := by
    rw [List.nodup_map_iff_inj_on (hnd.imp fun h heq ↦ h (congrArg Prod.fst heq))]
    intro a ha b hb heq
    have hma : a.1 = b.1 := by
      rw [← monomToRaw_rawToMonom (hp.1 a ha).1, heq, monomToRaw_rawToMonom (hp.1 b hb).1]
    have hca := coeff_find_of_wf hp ha
    have hcb := coeff_find_of_wf hp hb
    exact Prod.ext hma (by rw [← hca, ← hcb, hma])
  have hsub : (p.map fun t ↦ rawToMonom n t.1).toFinset ⊆ (rawToMvPoly n p).support := by
    intro α hα
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hα)
    rw [mem_support_iff, coeff_find_of_wf hp ht]
    exact (hp.1 t ht).2
  calc p.length = (p.map fun t ↦ rawToMonom n t.1).length := (List.length_map _).symm
    _ = (p.map fun t ↦ rawToMonom n t.1).toFinset.card := (List.toFinset_card_of_nodup hinj).symm
    _ ≤ (rawToMvPoly n p).support.card := Finset.card_le_card hsub

/-- Term-count bound `p.length ≤ (n + 1) ^ d` for degree-`≤ d` well-formed `RawPoly`. -/
theorem length_le_enumUpTo_of_wf {n d : ℕ} {p : RawPoly} (hp : RawPoly.WF n p)
    (hdeg : ∀ t ∈ p, t.1.length ≤ d) :
    p.length ≤ (d + 1) * (n + 1) ^ d := by
  have hsub : (rawToMvPoly n p).support ⊆
      ((enumMonomsUpTo n d).map (rawToMonom n)).toFinset := by
    intro α hα
    have ht := mem_of_coeff_ne_zero_of_wf hp (mem_support_iff.1 hα)
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨monomToRaw α, (enumMonomsUpTo_spec n d).1 _ |>.2
      ⟨monomToRaw_wf α, hdeg _ ht⟩, rawToMonom_monomToRaw α⟩
  calc p.length ≤ (rawToMvPoly n p).support.card := length_le_card_support_of_wf hp
    _ ≤ ((enumMonomsUpTo n d).map (rawToMonom n)).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((enumMonomsUpTo n d).map (rawToMonom n)).length := List.toFinset_card_le _
    _ = (enumMonomsUpTo n d).length := List.length_map _
    _ ≤ (d + 1) * (n + 1) ^ d := (enumMonomsUpTo_spec n d).2.2

/-- Single-step invariant of `divMonomStep G` during degree-`m` elimination against a basis `G`
of `IsMinorityBasisPoly` generators. -/
private theorem divMonomStep_invariant {Γ : Language booleanDomain} {C : Instance Γ}
    {d : ℕ} {B : List RawMonom} {G : List RawPoly}
    (hG : ∀ g ∈ G, IsMinorityBasisPoly C d B g)
    (_hB_deg : ∀ b ∈ B, b.length ≤ d)
    (f : MvPolynomial (Fin C.numVars) ℚ) (hf_ne : f ≠ 0)
    {m : ℕ} (hmd : m ≤ d)
    {D_m N_m M_m R_den R_num i : ℕ}
    (hD_pos : 0 < D_m) (_hR_pos : 0 < R_den)
    (hD_le_R : D_m ≤ R_den) (hM_le_R : M_m ≤ R_num)
    {seen : List RawMonom} {μ : RawMonom}
    (hμ_wf : RawMonom.WF C.numVars μ) (hμ_len : μ.length = m)
    (hseen : ∀ s ∈ seen, s.length = m ∧ rawMonomLt μ s = true)
    {st : DivState}
    (hcur_wf : RawPoly.WF C.numVars st.1) (hrem_wf : RawPoly.WF C.numVars st.2.1)
    (hcert_wf : ∀ pr ∈ st.2.2, RawPoly.WF C.numVars pr.1 ∧ RawPoly.WF C.numVars pr.2 ∧ pr.2 ∈ G)
    (hdecomp : f = rawToMvPoly C.numVars st.1 + rawToMvPoly C.numVars st.2.1 +
      (st.2.2.map fun pr ↦ rawToMvPoly C.numVars pr.1 * rawToMvPoly C.numVars pr.2).sum)
    (hcur_deg : ∀ t ∈ st.1, t.1.length ≤ m ∧ t.1 ∉ seen ∧
      (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars t.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)))
    (hrem_irred : ∀ t ∈ st.2.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ R_num ∧ t.2.den ≤ R_den ∧
      (t.1.length = m → t.1 ∈ seen) ∧
      ∀ g ∈ G, ¬ rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars t.1)
    (hcert_spec : st.2.2.length ≤ ((d - m) * (C.numVars + 1) ^ d) + i ∧
      ∀ pr ∈ st.2.2, pr.1.length ≤ 1 ∧
        (∀ t ∈ pr.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ R_num ∧ t.2.den ≤ R_den) ∧
        let h := rawToMvPoly C.numVars pr.1
        let g := rawToMvPoly C.numVars pr.2
        g ∈ C.combinatorialIdeal ∧
        (h * g).totalDegree ≤ f.totalDegree ∧
        (h ≠ 0 → g ≠ 0 → h.totalDegree + g.totalDegree ≤ f.totalDegree ∧
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree g) +
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree h) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)))
    (hcur_top : (∀ t ∈ st.1, t.1.length = m → t.2.den ∣ D_m) ∧
      levelL1 C.numVars m D_m (rawToMvPoly C.numVars st.1) ≤ M_m)
    (hcur_low : ∀ t ∈ st.1, t.1.length < m →
      t.2.den ∣ 2 ^ d * D_m ∧
      (t.2 * ((2 ^ d * D_m : ℕ) : ℚ)).num.natAbs ≤
        2 ^ d * N_m + i * (2 ^ d * (2 ^ d * puNumBound d) * M_m)) :
    let st' := divMonomStep G st μ
    let seen' := seen ++ [μ]
    RawPoly.WF C.numVars st'.1 ∧ RawPoly.WF C.numVars st'.2.1 ∧
    (∀ pr ∈ st'.2.2, RawPoly.WF C.numVars pr.1 ∧ RawPoly.WF C.numVars pr.2 ∧ pr.2 ∈ G) ∧
    (f = rawToMvPoly C.numVars st'.1 + rawToMvPoly C.numVars st'.2.1 +
      (st'.2.2.map fun pr ↦ rawToMvPoly C.numVars pr.1 * rawToMvPoly C.numVars pr.2).sum) ∧
    (∀ t ∈ st'.1, t.1.length ≤ m ∧ t.1 ∉ seen' ∧
      (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars t.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
    (∀ t ∈ st'.2.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ R_num ∧ t.2.den ≤ R_den ∧
      (t.1.length = m → t.1 ∈ seen') ∧
      ∀ g ∈ G, ¬ rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars t.1) ∧
    (st'.2.2.length ≤ ((d - m) * (C.numVars + 1) ^ d) + (i + 1) ∧
      ∀ pr ∈ st'.2.2, pr.1.length ≤ 1 ∧
        (∀ t ∈ pr.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ R_num ∧ t.2.den ≤ R_den) ∧
        let h := rawToMvPoly C.numVars pr.1
        let g := rawToMvPoly C.numVars pr.2
        g ∈ C.combinatorialIdeal ∧
        (h * g).totalDegree ≤ f.totalDegree ∧
        (h ≠ 0 → g ≠ 0 → h.totalDegree + g.totalDegree ≤ f.totalDegree ∧
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree g) +
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree h) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
    ((∀ t ∈ st'.1, t.1.length = m → t.2.den ∣ D_m) ∧
      levelL1 C.numVars m D_m (rawToMvPoly C.numVars st'.1) ≤ M_m) ∧
    (∀ t ∈ st'.1, t.1.length < m →
      t.2.den ∣ 2 ^ d * D_m ∧
      (t.2 * ((2 ^ d * D_m : ℕ) : ℚ)).num.natAbs ≤
        2 ^ d * N_m + (i + 1) * (2 ^ d * (2 ^ d * puNumBound d) * M_m)) := by
  let n := C.numVars
  dsimp only [divMonomStep]
  have h2D_pos : 0 < 2 ^ d * D_m := Nat.mul_pos (by positivity) hD_pos
  cases hft : st.1.find? (fun t ↦ decide (t.1 = μ)) with
  | none =>
    have hnot_cur : ∀ t ∈ st.1, t.1 ≠ μ := fun t ht heq ↦ by
      have := List.find?_eq_none.1 hft t ht; simp [heq] at this
    refine ⟨hcur_wf, hrem_wf, hcert_wf, hdecomp,
      fun t ht ↦ ⟨(hcur_deg t ht).1, fun hm ↦ by
        rcases List.mem_append.1 hm with h1 | h2
        · exact (hcur_deg t ht).2.1 h1
        · exact hnot_cur t ht (List.mem_singleton.1 h2), (hcur_deg t ht).2.2⟩,
      fun t ht ↦ ⟨(hrem_irred t ht).1, (hrem_irred t ht).2.1, (hrem_irred t ht).2.2.1,
        fun hl ↦ List.mem_append_left _ ((hrem_irred t ht).2.2.2.1 hl),
        (hrem_irred t ht).2.2.2.2⟩,
      ⟨hcert_spec.1.trans (Nat.le_succ _), hcert_spec.2⟩, hcur_top,
      fun t ht hlt ↦ ⟨(hcur_low t ht hlt).1,
        (hcur_low t ht hlt).2.trans (by rw [Nat.succ_mul]; omega)⟩⟩
  | some t₀ =>
    have ht₀_mem : t₀ ∈ st.1 := List.mem_of_find?_eq_some hft
    have ht₀_eq : t₀.1 = μ := of_decide_eq_true (List.find?_some (p :=
      fun x : RawMonom × ℚ ↦ decide (x.1 = μ)) hft)
    set c : ℚ := t₀.2
    have hc_ne : c ≠ 0 := (hcur_wf.1 t₀ ht₀_mem).2
    have hc_coeff : (rawToMvPoly n st.1).coeff (rawToMonom n μ) = c := by
      simpa [ht₀_eq] using coeff_find_of_wf hcur_wf ht₀_mem
    have hμ_not_seen : μ ∉ seen := ht₀_eq ▸ (hcur_deg t₀ ht₀_mem).2.1
    have hμ_le_f : _root_.MonomialOrder.degLex.toSyn (rawToMonom n μ) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f) := by
      rw [← ht₀_eq]; exact (hcur_deg t₀ ht₀_mem).2.2 hf_ne
    have hμ_supp : rawToMonom n μ ∈
        (rawToMvPoly n st.1).support.filter (fun α ↦ (monomToRaw α).length = m) :=
      Finset.mem_filter.2 ⟨mem_support_iff.2 (hc_coeff ▸ hc_ne),
        by rw [monomToRaw_rawToMonom hμ_wf, hμ_len]⟩
    have hc_dvd : c.den ∣ D_m := hcur_top.1 t₀ ht₀_mem (by rw [ht₀_eq, hμ_len])
    have hc_scaled_le : (c * (D_m : ℚ)).num.natAbs ≤ M_m := by
      have hle : (c * (D_m : ℚ)).num.natAbs ≤ levelL1 n m D_m (rawToMvPoly n st.1) := by
        rw [← hc_coeff]
        exact Finset.single_le_sum (f :=
          fun α ↦ ((rawToMvPoly n st.1).coeff α * (D_m : ℚ)).num.natAbs)
          (fun _ _ ↦ Nat.zero_le _) hμ_supp
      exact hle.trans hcur_top.2
    obtain ⟨_, _, hc_den_le, hc_num_le⟩ := rat_scaled_int hD_pos hc_dvd
    have hc_R : c.num.natAbs ≤ R_num ∧ c.den ≤ R_den :=
      ⟨hc_num_le.trans (hc_scaled_le.trans hM_le_R), hc_den_le.trans hD_le_R⟩
    cases hfd : findBasisDivisor G μ with
    | none =>
      have hirred : ∀ g ∈ G, ¬ rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n μ := by
        intro g hg
        obtain ⟨hg_wf, q, tail, rfl, _, _, _, _, _, _⟩ := hG g hg
        have hq_wf : RawMonom.WF n q := (hg_wf.1 (q, 1) List.mem_cons_self).1
        have hnone_div : rawMonomDiv μ q = none := by
          dsimp only [findBasisDivisor] at hfd
          cases hf' : G.find? (fun g' ↦ (rawMonomDiv μ (g'.headD ([], 0)).1).isSome) with
          | none =>
            have := List.find?_eq_none.1 hf' ((q, 1) :: tail) hg
            cases hd : rawMonomDiv μ q <;> simp [hd] at this ⊢
          | some g' =>
            rw [hf'] at hfd
            have hsome := List.find?_some hf'
            have hsome' : (rawMonomDiv μ (g'.headD ([], 0)).1).isSome = true :=
              List.find?_some
                (p := fun g' : RawPoly ↦ (rawMonomDiv μ (g'.headD ([], 0)).1).isSome) hf'
            cases hd' : rawMonomDiv μ (g'.headD ([], 0)).1 with
            | none => rw [hd'] at hsome'; cases hsome'
            | some ν => simp only [hd'] at hfd; cases hfd
        exact (rawMonomDiv_spec hμ_wf hq_wf).2 hnone_div
      obtain ⟨hmon_wf, hmon_mv⟩ := rawPolyMonom_spec hμ_wf c
      obtain ⟨hcur'_wf, hcur'_mv⟩ := rawPolySub_spec hcur_wf hmon_wf
      obtain ⟨hrem'_wf, hrem'_mv⟩ := rawPolyAdd_spec hrem_wf hmon_wf
      have hcur'_coeff : ∀ α, (rawToMvPoly n (rawPolySub st.1 (rawPolyMonom μ c))).coeff α =
          if α = rawToMonom n μ then 0 else (rawToMvPoly n st.1).coeff α := fun α ↦ by
        rw [hcur'_mv, hmon_mv, coeff_sub, coeff_monomial]
        by_cases h : α = rawToMonom n μ
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hc_coeff, sub_self]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero]
      have hcur'_sub : ∀ t ∈ rawPolySub st.1 (rawPolyMonom μ c), t ∈ st.1 ∧ t.1 ≠ μ := by
        intro t ht
        have htc := coeff_find_of_wf hcur'_wf ht
        have ht_ne : t.2 ≠ 0 := (hcur'_wf.1 t ht).2
        have hne : rawToMonom n t.1 ≠ rawToMonom n μ := fun heq ↦ by
          rw [hcur'_coeff, ite_eq_left heq] at htc; exact ht_ne htc.symm
        rw [hcur'_coeff, ite_eq_right hne] at htc
        have hm := mem_of_coeff_ne_zero_of_wf hcur_wf (htc.symm ▸ ht_ne)
        rw [monomToRaw_rawToMonom (hcur'_wf.1 t ht).1, htc] at hm
        exact ⟨hm, fun h ↦ hne (congrArg (rawToMonom n) h)⟩
      have hrem'_coeff : ∀ α, (rawToMvPoly n (rawPolyAdd st.2.1 (rawPolyMonom μ c))).coeff α =
          if α = rawToMonom n μ then c else (rawToMvPoly n st.2.1).coeff α := fun α ↦ by
        rw [hrem'_mv, hmon_mv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
        by_cases h : α = rawToMonom n μ
        · subst h
          have h0 : (rawToMvPoly n st.2.1).coeff (rawToMonom n μ) = 0 := by
            by_contra hnz
            have hm := mem_of_coeff_ne_zero_of_wf hrem_wf hnz
            rw [monomToRaw_rawToMonom hμ_wf] at hm
            exact hμ_not_seen ((hrem_irred _ hm).2.2.2.1 hμ_len)
          rw [ite_eq_left rfl, ite_eq_left rfl, h0, zero_add]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]
      refine ⟨hcur'_wf, hrem'_wf, hcert_wf, ?_, ?_, ?_,
        ⟨hcert_spec.1.trans (Nat.le_succ _), hcert_spec.2⟩, ?_, ?_⟩
      · rw [hdecomp, hcur'_mv, hrem'_mv, hmon_mv]; ring
      · intro t ht
        obtain ⟨hts, hne⟩ := hcur'_sub t ht
        exact ⟨(hcur_deg t hts).1, fun hm ↦ by
          rcases List.mem_append.1 hm with h1 | h2
          · exact (hcur_deg t hts).2.1 h1
          · exact hne (List.mem_singleton.1 h2), (hcur_deg t hts).2.2⟩
      · intro t ht
        have htc := coeff_find_of_wf hrem'_wf ht
        have ht_wf := (hrem'_wf.1 t ht).1
        have ht_nz := (hrem'_wf.1 t ht).2
        rw [hrem'_coeff] at htc
        by_cases heq : rawToMonom n t.1 = rawToMonom n μ
        · rw [ite_eq_left heq] at htc
          have htm_eq : t.1 = μ := by
            rw [← monomToRaw_rawToMonom ht_wf, heq, monomToRaw_rawToMonom hμ_wf]
          rcases t with ⟨tm, tq⟩; dsimp at htm_eq htc; subst htm_eq htc
          exact ⟨hμ_len.trans_le hmd, hc_R.1, hc_R.2, fun _ ↦ by simp, hirred⟩
        · rw [ite_eq_right heq] at htc
          have hm := mem_of_coeff_ne_zero_of_wf hrem_wf (htc.symm ▸ ht_nz)
          rw [monomToRaw_rawToMonom ht_wf, htc] at hm
          obtain ⟨h1, h2, h3, h4, h5⟩ := hrem_irred t hm
          exact ⟨h1, h2, h3, fun hl ↦ List.mem_append_left _ (h4 hl), h5⟩
      · refine ⟨fun t ht hl ↦ hcur_top.1 t (hcur'_sub t ht).1 hl, ?_⟩
        refine (Finset.sum_le_sum_of_subset (f := fun α ↦
          ((rawToMvPoly n (rawPolySub st.1 (rawPolyMonom μ c))).coeff α * (D_m : ℚ)).num.natAbs)
          (s := (rawToMvPoly n (rawPolySub st.1 (rawPolyMonom μ c))).support.filter
            fun α ↦ (monomToRaw α).length = m)
          (t := (rawToMvPoly n st.1).support.filter fun α ↦ (monomToRaw α).length = m)
          fun α hα ↦ ?_).trans
          ((Finset.sum_le_sum fun α hα ↦ ?_).trans hcur_top.2)
        · obtain ⟨hs, hl⟩ := Finset.mem_filter.1 hα
          rw [mem_support_iff, hcur'_coeff] at hs
          split_ifs at hs with h
          · exact absurd rfl hs
          · exact Finset.mem_filter.2 ⟨mem_support_iff.2 hs, hl⟩
        · rw [hcur'_coeff]; by_cases h : α = rawToMonom n μ
          · rw [ite_eq_left h]; simp
          · rw [ite_eq_right h]
      · intro t ht hlt
        obtain ⟨h1, h2⟩ := hcur_low t (hcur'_sub t ht).1 hlt
        exact ⟨h1, h2.trans (by rw [Nat.succ_mul]; omega)⟩
    | some pr =>
      rcases pr with ⟨ν, g⟩
      have hfd_spec : g ∈ G ∧ rawMonomDiv μ (g.headD ([], 0)).1 = some ν := by
        dsimp only [findBasisDivisor] at hfd
        cases hf' : G.find? (fun g' ↦ (rawMonomDiv μ (g'.headD ([], 0)).1).isSome) with
        | none => rw [hf'] at hfd; cases hfd
        | some g' =>
          rw [hf'] at hfd
          cases hd' : rawMonomDiv μ (g'.headD ([], 0)).1 with
          | none => simp only [hd'] at hfd; cases hfd
          | some ν' =>
            simp only [hd', Option.some.injEq, Prod.mk.injEq] at hfd
            obtain ⟨rfl, rfl⟩ := hfd
            exact ⟨List.mem_of_find?_eq_some hf', hd'⟩
      obtain ⟨hg_mem, hdiv_eq⟩ := hfd_spec
      obtain ⟨hg_wf, q, tail, rfl, hq_pos, hq_le, hg_ideal, _, htail, htail_top⟩ := hG g hg_mem
      dsimp only [List.headD_cons] at hdiv_eq
      have hq_wf : RawMonom.WF n q := (hg_wf.1 (q, 1) List.mem_cons_self).1
      obtain ⟨hν_wf, hqν_add, hνq_len⟩ := (rawMonomDiv_spec hμ_wf hq_wf).1 ν hdiv_eq
      obtain ⟨hmg_wf, hmg_mv⟩ := rawPolyMonomMul_spec c hν_wf hg_wf
      obtain ⟨hcur'_wf, hcur'_mv⟩ := rawPolySub_spec hcur_wf hmg_wf
      obtain ⟨hmonν_wf, hmonν_mv⟩ := rawPolyMonom_spec hν_wf c
      obtain ⟨hg_ne, hg_deg, _, hg_tdeg⟩ := rawToMvPoly_cons_leading hg_wf
      -- Decompose `g = X^q + rawToMvPoly n tail`!
      have htail_wf : RawPoly.WF n tail :=
        ⟨fun t ht ↦ hg_wf.1 t (List.mem_cons_of_mem _ ht), (List.pairwise_cons.1 hg_wf.2).2⟩
      have hg_split : rawToMvPoly n ((q, 1) :: tail) =
          monomial (rawToMonom n q) 1 + rawToMvPoly n tail :=
        rawToMvPoly_cons n (q, 1) tail
      have hcur'_eq : rawToMvPoly n (rawPolySub st.1 (rawPolyMonomMul c ν ((q, 1) :: tail))) =
          (rawToMvPoly n st.1 - monomial (rawToMonom n μ) c) -
            monomial (rawToMonom n ν) c * rawToMvPoly n tail := by
        rw [hcur'_mv, hmg_mv, hg_split, mul_add, monomial_mul_monomial, mul_one,
          add_comm (rawToMonom n ν), hqν_add]
        ring
      have htail_lt_μ : ∀ α ∈ (monomial (rawToMonom n ν) c * rawToMvPoly n tail).support,
          ∃ u ∈ tail, α = rawToMonom n (rawMonomMul ν u.1) ∧
            (rawToMvPoly n tail).coeff (rawToMonom n u.1) = u.2 ∧
            (monomial (rawToMonom n ν) c * rawToMvPoly n tail).coeff α = c * u.2 ∧
            rawMonomLt (rawMonomMul ν u.1) μ = true ∧
            (rawMonomMul ν u.1).length ≤ m := by
        intro α hα
        have hnz := mem_support_iff.1 hα
        rw [coeff_monomial_mul'] at hnz
        split_ifs at hnz with hle
        · have hc_u_nz : (rawToMvPoly n tail).coeff (α - rawToMonom n ν) ≠ 0 :=
            right_ne_zero_of_mul hnz
          have hu := mem_of_coeff_ne_zero_of_wf htail_wf hc_u_nz
          have hu_wf : RawMonom.WF n (monomToRaw (α - rawToMonom n ν)) := (htail_wf.1 _ hu).1
          obtain ⟨hprod_wf, hprod_len, hprod_eq⟩ := rawMonomMul_spec hν_wf hu_wf
          have hα_eq : α = rawToMonom n (rawMonomMul ν (monomToRaw (α - rawToMonom n ν))) := by
            rw [hprod_eq, rawToMonom_monomToRaw, add_tsub_cancel_of_le hle]
          have hu_lt_q : rawMonomLt (monomToRaw (α - rawToMonom n ν)) q = true :=
            (htail _ hu).2.1
          have hprod_lt : rawMonomLt (rawMonomMul ν (monomToRaw (α - rawToMonom n ν))) μ =
              true := by
            have huq : _root_.MonomialOrder.degLex.toSyn
                  (rawToMonom n (monomToRaw (α - rawToMonom n ν))) <
                _root_.MonomialOrder.degLex.toSyn (rawToMonom n q) :=
              (rawMonomLt_iff_degLex_lt hu_wf hq_wf).1 hu_lt_q
            refine (rawMonomLt_iff_degLex_lt hprod_wf hμ_wf).2 ?_
            rw [hprod_eq, ← hqν_add, add_comm (rawToMonom n q), map_add, map_add]
            exact add_lt_add_right huq (_root_.MonomialOrder.degLex.toSyn (rawToMonom n ν))
          have hlen_le : (rawMonomMul ν (monomToRaw (α - rawToMonom n ν))).length ≤ m := by
            have hdlt := (rawMonomLt_iff_degLex_lt hprod_wf hμ_wf).1 hprod_lt
            rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff] at hdlt
            simp only [ofDegLex_toDegLex, degree_rawToMonom hprod_wf,
              degree_rawToMonom hμ_wf, hμ_len] at hdlt
            rcases hdlt with h1 | ⟨h1, _⟩ <;> omega
          refine ⟨_, hu, hα_eq, coeff_find_of_wf htail_wf hu, ?_, hprod_lt, hlen_le⟩
          rw [coeff_monomial_mul', ite_eq_left hle]
        · exact absurd rfl hnz
      have hμ_zero : (rawToMvPoly n (rawPolySub st.1
          (rawPolyMonomMul c ν ((q, 1) :: tail)))).coeff (rawToMonom n μ) = 0 := by
        rw [hcur'_eq, coeff_sub, coeff_sub, hc_coeff, coeff_monomial, ite_eq_left rfl, sub_self,
          zero_sub, neg_eq_zero]
        by_contra hnz
        obtain ⟨u, _, hα_eq, _, _, hlt, _⟩ := htail_lt_μ _ (mem_support_iff.2 hnz)
        have hwf_p := (rawMonomMul_spec hν_wf (htail_wf.1 u ‹_›).1).1
        have heq_m : rawMonomMul ν u.1 = μ := by
          rw [← monomToRaw_rawToMonom hwf_p, ← hα_eq, monomToRaw_rawToMonom hμ_wf]
        rw [heq_m, rawMonomLt_irrefl] at hlt; cases hlt
      refine ⟨hcur'_wf, hrem_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_append.1 hpr with h1 | h2
        · exact hcert_wf pr h1
        · rw [List.mem_singleton.1 h2]
          exact ⟨hmonν_wf, hg_wf, hg_mem⟩
      · rw [hdecomp, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          hcur'_mv, hmg_mv, hmonν_mv]
        ring
      · intro t ht
        have ht_wf := (hcur'_wf.1 t ht).1
        have ht_nz := (hcur'_wf.1 t ht).2
        have htc := coeff_find_of_wf hcur'_wf ht
        have ht_ne_μ : t.1 ≠ μ := fun h ↦ ht_nz (by rw [← htc, h, hμ_zero])
        rw [hcur'_eq, coeff_sub, coeff_sub, coeff_monomial,
          ite_eq_right (fun h ↦ ht_ne_μ (by rw [← monomToRaw_rawToMonom hμ_wf, h,
            monomToRaw_rawToMonom ht_wf])), sub_zero] at htc
        by_cases h1 : (rawToMvPoly n st.1).coeff (rawToMonom n t.1) ≠ 0
        · have hm := mem_of_coeff_ne_zero_of_wf hcur_wf h1
          rw [monomToRaw_rawToMonom ht_wf] at hm
          exact ⟨(hcur_deg _ hm).1, fun hs ↦ by
            rcases List.mem_append.1 hs with ha | hb
            · exact (hcur_deg _ hm).2.1 ha
            · exact ht_ne_μ (List.mem_singleton.1 hb), (hcur_deg _ hm).2.2⟩
        · push Not at h1
          rw [h1, zero_sub] at htc
          have h2 : (monomial (rawToMonom n ν) c * rawToMvPoly n tail).coeff
              (rawToMonom n t.1) ≠ 0 := fun h0 ↦ ht_nz (by rw [← htc, h0, neg_zero])
          obtain ⟨u, _, hα_eq, _, _, hlt, hlen_le⟩ := htail_lt_μ _ (mem_support_iff.2 h2)
          have hwf_p := (rawMonomMul_spec hν_wf (htail_wf.1 u ‹_›).1).1
          have hteq : t.1 = rawMonomMul ν u.1 := by
            rw [← monomToRaw_rawToMonom ht_wf, hα_eq, monomToRaw_rawToMonom hwf_p]
          rw [hteq]
          refine ⟨hlen_le, fun hs ↦ ?_, fun hfnz ↦ ?_⟩
          · rcases List.mem_append.1 hs with ha | hb
            · have := rawMonomLt_trans hlt (hseen _ ha).2
              rw [rawMonomLt_irrefl] at this; cases this
            · rw [List.mem_singleton.1 hb, rawMonomLt_irrefl] at hlt; cases hlt
          · have hlt' : _root_.MonomialOrder.degLex.toSyn (rawToMonom n (rawMonomMul ν u.1)) <
                _root_.MonomialOrder.degLex.toSyn (rawToMonom n μ) :=
              (rawMonomLt_iff_degLex_lt hwf_p hμ_wf).1 hlt
            exact le_of_lt (lt_of_lt_of_le hlt' hμ_le_f)
      · intro t ht
        obtain ⟨h1, h2, h3, h4, h5⟩ := hrem_irred t ht
        exact ⟨h1, h2, h3, fun hl ↦ List.mem_append_left _ (h4 hl), h5⟩
      · refine ⟨by rw [List.length_append, List.length_singleton]; have := hcert_spec.1; omega,
          fun pr hpr ↦ ?_⟩
        rcases List.mem_append.1 hpr with h1 | h2
        · exact hcert_spec.2 pr h1
        · rw [List.mem_singleton.1 h2]
          dsimp only
          have hmon_eq : rawPolyMonom ν c = [(ν, c)] := rawPolyMonom_of_ne ν hc_ne
          have hμ_tdeg : μ.length ≤ f.totalDegree := by
            rw [← totalDegree_eq_degree_degLex_degree, ← degree_rawToMonom hμ_wf]
            rcases lt_or_eq_of_le hμ_le_f with hlt | heq
            · change rawToMonom n μ ≺[_root_.MonomialOrder.degLex] _ at hlt
              rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff] at hlt
              simp only [ofDegLex_toDegLex] at hlt
              rcases hlt with h1 | ⟨h1, _⟩
              · exact h1.le
              · exact h1.le
            · rw [_root_.MonomialOrder.degLex.toSyn.injective heq]
          have hh_deg : _root_.MonomialOrder.degLex.degree (monomial (rawToMonom n ν) c) =
              rawToMonom n ν := by
            rw [_root_.MonomialOrder.degree_monomial, ite_eq_right hc_ne]
          have hh_tdeg : (monomial (rawToMonom n ν) c).totalDegree = ν.length := by
            rw [totalDegree_monomial _ hc_ne]; exact degree_rawToMonom hν_wf
          have hml1 : (rawPolyMonom ν c).length ≤ 1 := by rw [hmon_eq]; simp
          refine ⟨hml1, fun t ht ↦ ?_, hg_ideal, ?_, fun _ _ ↦ ?_⟩
          · rw [hmon_eq] at ht; rw [List.mem_singleton.1 ht]
            exact ⟨(by omega : ν.length ≤ m).trans hmd, hc_R.1, hc_R.2⟩
          · rw [hmonν_mv]
            exact (totalDegree_mul _ _).trans (by rw [hh_tdeg, hg_tdeg.1, hνq_len]; exact hμ_tdeg)
          · rw [hmonν_mv, hh_tdeg, hg_tdeg.1, hνq_len, hg_deg, hh_deg, ← map_add, hqν_add]
            exact ⟨hμ_tdeg, hμ_le_f⟩
      · -- Key non-increasing `levelL1` proof using the `±1` single-same-degree-tail invariant!
        set p' := rawToMvPoly n (rawPolySub st.1 (rawPolyMonomMul c ν ((q, 1) :: tail)))
        set p₀ := rawToMvPoly n st.1
        set S₀ := p₀.support.filter fun α ↦ (monomToRaw α).length = m
        set S' := p'.support.filter fun α ↦ (monomToRaw α).length = m
        rcases htail_top with hall_lt | ⟨b, s, hs_pm, hbs_mem, hb_len, hrest_lt⟩
        · have hsame : ∀ α, (monomToRaw α).length = m →
              p'.coeff α = if α = rawToMonom n μ then 0 else p₀.coeff α := fun α hα ↦ by
            by_cases hαμ : α = rawToMonom n μ
            · subst hαμ; simp [p', hμ_zero]
            · rw [ite_eq_right hαμ]
              rw [hcur'_eq, coeff_sub, coeff_sub, coeff_monomial, ite_eq_right (Ne.symm hαμ),
                sub_zero, sub_eq_self]
              by_contra hnz
              obtain ⟨u, hu, hα_eq, _, _, _, _⟩ := htail_lt_μ α (mem_support_iff.2 hnz)
              obtain ⟨hp_wf, hp_len, _⟩ := rawMonomMul_spec hν_wf (htail_wf.1 u hu).1
              have := hall_lt u hu
              rw [hα_eq, monomToRaw_rawToMonom hp_wf, hp_len] at hα
              omega
          refine ⟨fun t ht hl ↦ ?_, ?_⟩
          · have htc := coeff_find_of_wf hcur'_wf ht
            have ht_wf := (hcur'_wf.1 t ht).1
            have ht_nz := (hcur'_wf.1 t ht).2
            change p'.coeff (rawToMonom n t.1) = t.2 at htc
            rw [hsame _ (by rw [monomToRaw_rawToMonom ht_wf, hl])] at htc
            split_ifs at htc with h
            · exact absurd htc.symm ht_nz
            · have hm := mem_of_coeff_ne_zero_of_wf hcur_wf (htc.symm ▸ ht_nz)
              rw [monomToRaw_rawToMonom ht_wf, htc] at hm
              exact hcur_top.1 t hm hl
          · refine ((Finset.sum_le_sum_of_subset (s := S') (t := S₀) fun α hα ↦ ?_).trans
              (Finset.sum_le_sum fun α hα ↦ ?_)).trans hcur_top.2
            · obtain ⟨hs, hl⟩ := Finset.mem_filter.1 hα
              rw [mem_support_iff, hsame α hl] at hs
              split_ifs at hs with h
              · exact absurd rfl hs
              · exact Finset.mem_filter.2 ⟨mem_support_iff.2 hs, hl⟩
            · rw [hsame α (Finset.mem_filter.1 hα).2]; split_ifs <;> simp
        · -- Single same-degree tail term `(b, s)` with `s = 1` or `s = -1`!
          have hb_wf : RawMonom.WF n b := (htail_wf.1 (b, s) hbs_mem).1
          obtain ⟨hμ'_wf, hμ'_len_eq, hμ'_add⟩ := rawMonomMul_spec hν_wf hb_wf
          set μ' := rawMonomMul ν b
          have hμ'_len : μ'.length = m := by rw [hμ'_len_eq, hb_len, hνq_len, hμ_len]
          have hμ'_ne_μ : rawToMonom n μ' ≠ rawToMonom n μ := by
            intro heq
            have hbq : rawToMonom n b = rawToMonom n q :=
              add_left_cancel (a := rawToMonom n ν)
                (by rw [← hμ'_add, heq, ← hqν_add, add_comm])
            have hbeq : b = q := by
              rw [← monomToRaw_rawToMonom hb_wf, hbq, monomToRaw_rawToMonom hq_wf]
            have hlt := (htail (b, s) hbs_mem).2.1
            rw [hbeq, rawMonomLt_irrefl] at hlt; cases hlt
          have hsame : ∀ α, (monomToRaw α).length = m →
              p'.coeff α =
                if α = rawToMonom n μ then 0
                else if α = rawToMonom n μ' then p₀.coeff α - c * s
                else p₀.coeff α := fun α hα ↦ by
            by_cases hαμ : α = rawToMonom n μ
            · subst hαμ; simp [p', hμ_zero]
            · rw [ite_eq_right hαμ]
              rw [hcur'_eq, coeff_sub, coeff_sub, coeff_monomial, ite_eq_right (Ne.symm hαμ),
                sub_zero]
              by_cases hαμ' : α = rawToMonom n μ'
              · rw [ite_eq_left hαμ', hαμ', hμ'_add, coeff_monomial_mul',
                  ite_eq_left le_self_add, add_tsub_cancel_left,
                  show (rawToMvPoly n tail).coeff (rawToMonom n b) = s from
                    coeff_find_of_wf htail_wf hbs_mem]
              · rw [ite_eq_right hαμ', sub_eq_self]
                by_contra hnz
                obtain ⟨u, hu, hα_eq, _, _, _, _⟩ := htail_lt_μ α (mem_support_iff.2 hnz)
                have hne_bs : u ≠ (b, s) := fun h ↦ hαμ' (by rw [hα_eq, h])
                obtain ⟨hp_wf, hp_len, _⟩ := rawMonomMul_spec hν_wf (htail_wf.1 u hu).1
                have := hrest_lt u hu hne_bs
                rw [hα_eq, monomToRaw_rawToMonom hp_wf, hp_len] at hα
                omega
          have hcs_dvd : (c * s).den ∣ D_m ∧
              (c * s * (D_m : ℚ)).num.natAbs = (c * (D_m : ℚ)).num.natAbs := by
            rcases hs_pm with rfl | rfl
            · simp [hc_dvd]
            · exact ⟨by simpa using hc_dvd, by
                rw [mul_neg_one, neg_mul, Rat.num_neg_eq_neg_num, Int.natAbs_neg]⟩
          have hp0_dvd : ∀ α, (monomToRaw α).length = m → (p₀.coeff α).den ∣ D_m := fun α hα ↦ by
            by_cases h0 : p₀.coeff α = 0
            · rw [h0]; simp
            · exact hcur_top.1 _ (mem_of_coeff_ne_zero_of_wf hcur_wf h0) hα
          have hμ'_sub := rat_scaled_sub hD_pos (hp0_dvd _ (by
            rw [monomToRaw_rawToMonom hμ'_wf, hμ'_len])) hcs_dvd.1
          refine ⟨fun t ht hl ↦ ?_, ?_⟩
          · have ht_wf := (hcur'_wf.1 t ht).1
            have ht_nz := (hcur'_wf.1 t ht).2
            have htc : p'.coeff (rawToMonom n t.1) = t.2 := coeff_find_of_wf hcur'_wf ht
            have hml : (monomToRaw (rawToMonom n t.1)).length = m := by
              rw [monomToRaw_rawToMonom ht_wf, hl]
            rw [hsame _ hml] at htc
            split_ifs at htc with h1 h2
            · exact absurd htc.symm ht_nz
            · rw [← htc, h2]; exact hμ'_sub.1
            · rw [← htc]; exact hp0_dvd _ hml
          · set T : Finset (Fin n →₀ ℕ) := insert (rawToMonom n μ') (S₀.erase (rawToMonom n μ))
            have hS'_sub : S' ⊆ T := fun α hα ↦ by
              obtain ⟨hs, hl⟩ := Finset.mem_filter.1 hα
              rw [mem_support_iff, hsame α hl] at hs
              by_cases h1 : α = rawToMonom n μ
              · simp [h1] at hs
              · by_cases h2 : α = rawToMonom n μ'
                · exact Finset.mem_insert.2 (Or.inl h2)
                · rw [ite_eq_right h1, ite_eq_right h2] at hs
                  exact Finset.mem_insert.2 (Or.inr
                    (Finset.mem_erase.2 ⟨h1, Finset.mem_filter.2 ⟨mem_support_iff.2 hs, hl⟩⟩))
            have hsum_le : levelL1 n m D_m p' ≤
                ∑ α ∈ T, (p'.coeff α * (D_m : ℚ)).num.natAbs :=
              Finset.sum_le_sum_of_subset hS'_sub
            have hμ'_notin : rawToMonom n μ' ∉ (S₀.erase (rawToMonom n μ)).erase
                (rawToMonom n μ') := Finset.notMem_erase _ _
            have hT_eq : T = insert (rawToMonom n μ')
                ((S₀.erase (rawToMonom n μ)).erase (rawToMonom n μ')) := by
              ext α; simp [T]
            rw [hT_eq, Finset.sum_insert hμ'_notin] at hsum_le
            have hrest_eq : ∑ α ∈ (S₀.erase (rawToMonom n μ)).erase (rawToMonom n μ'),
                (p'.coeff α * (D_m : ℚ)).num.natAbs =
                ∑ α ∈ (S₀.erase (rawToMonom n μ)).erase (rawToMonom n μ'),
                (p₀.coeff α * (D_m : ℚ)).num.natAbs :=
              Finset.sum_congr rfl fun α hα ↦ by
                have hne1 : α ≠ rawToMonom n μ' := (Finset.mem_erase.1 hα).1
                have hne2 : α ≠ rawToMonom n μ := (Finset.mem_erase.1 (Finset.mem_erase.1 hα).2).1
                have hl : (monomToRaw α).length = m :=
                  (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hα).2).2).2
                rw [hsame α hl, ite_eq_right hne2, ite_eq_right hne1]
            have hμ'_val : (p'.coeff (rawToMonom n μ') * (D_m : ℚ)).num.natAbs ≤
                (p₀.coeff (rawToMonom n μ') * (D_m : ℚ)).num.natAbs +
                  (p₀.coeff (rawToMonom n μ) * (D_m : ℚ)).num.natAbs := by
              rw [hsame _ (by rw [monomToRaw_rawToMonom hμ'_wf, hμ'_len]),
                ite_eq_right hμ'_ne_μ, ite_eq_left rfl, hc_coeff, ← hcs_dvd.2]
              exact hμ'_sub.2
            have hS0_split : (p₀.coeff (rawToMonom n μ) * (D_m : ℚ)).num.natAbs +
                ((p₀.coeff (rawToMonom n μ') * (D_m : ℚ)).num.natAbs +
                  ∑ α ∈ (S₀.erase (rawToMonom n μ)).erase (rawToMonom n μ'),
                    (p₀.coeff α * (D_m : ℚ)).num.natAbs) =
                levelL1 n m D_m p₀ := by
              have her1 := Finset.add_sum_erase S₀
                (fun α ↦ (p₀.coeff α * (D_m : ℚ)).num.natAbs) hμ_supp
              by_cases hmem' : rawToMonom n μ' ∈ S₀.erase (rawToMonom n μ)
              · have her2 := Finset.add_sum_erase (S₀.erase (rawToMonom n μ))
                  (fun α ↦ (p₀.coeff α * (D_m : ℚ)).num.natAbs) hmem'
                rw [her2, her1]; rfl
              · have h0 : p₀.coeff (rawToMonom n μ') = 0 := by
                  by_contra hnz
                  exact hmem' (Finset.mem_erase.2 ⟨hμ'_ne_μ, Finset.mem_filter.2
                    ⟨mem_support_iff.2 hnz, by rw [monomToRaw_rawToMonom hμ'_wf, hμ'_len]⟩⟩)
                rw [Finset.erase_eq_of_notMem hmem', h0, zero_mul, Rat.num_zero,
                  Int.natAbs_zero, zero_add, her1]; rfl
            calc levelL1 n m D_m p'
                ≤ (p'.coeff (rawToMonom n μ') * (D_m : ℚ)).num.natAbs +
                    ∑ α ∈ (S₀.erase (rawToMonom n μ)).erase (rawToMonom n μ'),
                      (p₀.coeff α * (D_m : ℚ)).num.natAbs := by rwa [hrest_eq] at hsum_le
              _ ≤ levelL1 n m D_m p₀ := by linarith [hμ'_val, hS0_split]
              _ ≤ M_m := hcur_top.2
      · -- Lower-degree terms (`t.1.length < m`): `den ∣ 2^d * D_m` and additive numerator step!
        intro t ht hlt
        have ht_wf := (hcur'_wf.1 t ht).1
        have ht_ne_μ : rawToMonom n t.1 ≠ rawToMonom n μ := fun heq ↦ by
          have : t.1.length = μ.length := by
            rw [← monomToRaw_rawToMonom ht_wf, heq, monomToRaw_rawToMonom hμ_wf]
          omega
        have htc := coeff_find_of_wf hcur'_wf ht
        rw [hcur'_eq, coeff_sub, coeff_sub, coeff_monomial, ite_eq_right ht_ne_μ.symm,
          sub_zero] at htc
        set q₁ := (rawToMvPoly n st.1).coeff (rawToMonom n t.1)
        set q₂ := (monomial (rawToMonom n ν) c * rawToMvPoly n tail).coeff (rawToMonom n t.1)
        have hq₁ : q₁.den ∣ 2 ^ d * D_m ∧
            (q₁ * ((2 ^ d * D_m : ℕ) : ℚ)).num.natAbs ≤
              2 ^ d * N_m + i * (2 ^ d * (2 ^ d * puNumBound d) * M_m) := by
          by_cases h0 : q₁ = 0
          · simp [h0]
          · have hm := mem_of_coeff_ne_zero_of_wf hcur_wf h0
            rw [monomToRaw_rawToMonom ht_wf] at hm
            exact hcur_low _ hm hlt
        have hq₂ : q₂.den ∣ 2 ^ d * D_m ∧
            (q₂ * ((2 ^ d * D_m : ℕ) : ℚ)).num.natAbs ≤
              2 ^ d * (2 ^ d * puNumBound d) * M_m := by
          by_cases h0 : q₂ = 0
          · simp [h0]
          · obtain ⟨u, hu, _, _, hce, _, _⟩ := htail_lt_μ _ (mem_support_iff.2 h0)
            change q₂ = c * u.2 at hce
            rw [hce]
            obtain ⟨_, _, hu_den, hu_num⟩ := htail u hu
            have hu_den_d : u.2.den ∣ 2 ^ d :=
              hu_den.trans (Nat.pow_dvd_pow 2 hq_le)
            have hu_num_d : u.2.num.natAbs ≤ 2 ^ d * puNumBound d :=
              hu_num.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hq_le)
                (puNumBound_mono hq_le))
            obtain ⟨hdvd_p, hnum_p⟩ := rat_scaled_prod hD_pos (by positivity : 0 < 2 ^ d)
              hc_dvd hu_den_d
            refine ⟨hdvd_p, hnum_p.trans ?_⟩
            calc (c * (D_m : ℚ)).num.natAbs * (2 ^ d * u.2.num.natAbs)
                ≤ M_m * (2 ^ d * (2 ^ d * puNumBound d)) :=
                  Nat.mul_le_mul hc_scaled_le (Nat.mul_le_mul_left _ hu_num_d)
              _ = 2 ^ d * (2 ^ d * puNumBound d) * M_m := by ring
        obtain ⟨hd_sub, hn_sub⟩ := rat_scaled_sub h2D_pos hq₁.1 hq₂.1
        rw [← htc]
        exact ⟨hd_sub, hn_sub.trans (by
          have h1 := hq₁.2; have h2 := hq₂.2; rw [Nat.succ_mul]; omega)⟩

/-- Common-denominator growth factor after descending `k` degree levels in `divDownFrom`. -/
@[expose]
def levelDen (d D₀ k : ℕ) : ℕ := (2 ^ d) ^ k * D₀

/-- Closed-form power expression for `levelDen`. -/
theorem levelDen_eq_pow_mul (d D₀ k : ℕ) : levelDen d D₀ k = (2 ^ d) ^ k * D₀ := rfl

/-- Scaled-numerator bound after descending `k` degree levels in `divDownFrom`. -/
@[expose]
def levelNum (d n N₀ k : ℕ) : ℕ :=
  ((2 ^ d * (2 ^ d * puNumBound d + 1)) * (n + 1) ^ (2 * d)) ^ k * N₀

/-- Closed-form power expression for `levelNum`. -/
theorem levelNum_eq_pow_mul (d n N₀ k : ℕ) :
    levelNum d n N₀ k =
      ((2 ^ d * (2 ^ d * puNumBound d + 1)) * (n + 1) ^ (2 * d)) ^ k * N₀ := rfl

private theorem levelDen_pos {d D₀ : ℕ} (hD₀ : 0 < D₀) (k : ℕ) : 0 < levelDen d D₀ k :=
  Nat.mul_pos (by positivity) hD₀

private theorem levelNum_pos {d n N₀ : ℕ} (hN₀ : 0 < N₀) (k : ℕ) : 0 < levelNum d n N₀ k :=
  by unfold levelNum; positivity

private theorem levelDen_le_succ (d D₀ k : ℕ) : levelDen d D₀ k ≤ levelDen d D₀ (k + 1) := by
  dsimp [levelDen]
  rw [pow_succ', mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem levelNum_step (d n N₀ k : ℕ) :
    2 ^ d * levelNum d n N₀ k +
      (n + 1) ^ d * (2 ^ d * (2 ^ d * puNumBound d) * ((n + 1) ^ d * levelNum d n N₀ k)) ≤
      levelNum d n N₀ (k + 1) := by
  dsimp [levelNum]
  rw [pow_succ', mul_assoc]
  have h1 : 1 ≤ (n + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpow : (n + 1) ^ d * (n + 1) ^ d = (n + 1) ^ (2 * d) := by
    rw [← pow_add, two_mul]
  set X := (2 ^ d * ((2 ^ d * puNumBound d + 1) * (n + 1) ^ (2 * d))) ^ k * N₀
  have h2 : 2 ^ d * X ≤ 2 ^ d * ((n + 1) ^ (2 * d) * X) :=
    Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right X h1)
  calc 2 ^ d * X + (n + 1) ^ d * (2 ^ d * (2 ^ d * puNumBound d) * ((n + 1) ^ d * X))
      = 2 ^ d * X + 2 ^ d * (2 ^ d * puNumBound d) * (((n + 1) ^ d * (n + 1) ^ d) * X) := by ring
    _ = 2 ^ d * X + 2 ^ d * (2 ^ d * puNumBound d) * ((n + 1) ^ (2 * d) * X) := by rw [hpow]
    _ ≤ 2 ^ d * ((n + 1) ^ (2 * d) * X) +
        2 ^ d * (2 ^ d * puNumBound d) * ((n + 1) ^ (2 * d) * X) := Nat.add_le_add_right h2 _
    _ = 2 ^ d * (2 ^ d * puNumBound d + 1) * (n + 1) ^ (2 * d) * X := by ring
    _ = _ := by ring

/-- Level-by-level algebraic, denominator, and numerator invariant for `divDownFrom`. -/
@[expose]
def PreLevelInv {Γ : Language booleanDomain} (C : Instance Γ) (d : ℕ)
    (G : List RawPoly) (f : MvPolynomial (Fin C.numVars) ℚ)
    (D₀ N₀ : ℕ) (m : ℕ) (st : DivState) : Prop :=
  let n := C.numVars
  let k := d - m
  let Dm := levelDen d D₀ k
  let Nm := levelNum d n N₀ k
  let Rden := levelDen d D₀ (d + 1)
  let Rnum := (n + 1) ^ d * levelNum d n N₀ (d + 1)
  RawPoly.WF n st.1 ∧ RawPoly.WF n st.2.1 ∧
  (∀ pr ∈ st.2.2, RawPoly.WF n pr.1 ∧ RawPoly.WF n pr.2 ∧ pr.2 ∈ G) ∧
  (f = rawToMvPoly n st.1 + rawToMvPoly n st.2.1 +
    (st.2.2.map fun pr ↦ rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum) ∧
  (∀ t ∈ st.1, t.1.length ≤ m ∧ t.2.den ∣ Dm ∧ (t.2 * (Dm : ℚ)).num.natAbs ≤ Nm ∧
    _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
      _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
  (∀ t ∈ st.2.1, t.1.length ≤ d ∧ m < t.1.length ∧
    t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden ∧
    ∀ g ∈ G, ¬ rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n t.1) ∧
  (st.2.2.length ≤ k * (n + 1) ^ d ∧
    ∀ pr ∈ st.2.2, pr.1.length ≤ 1 ∧
      (∀ t ∈ pr.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden) ∧
      let h := rawToMvPoly n pr.1
      let g := rawToMvPoly n pr.2
      g ∈ C.combinatorialIdeal ∧
      (h * g).totalDegree ≤ f.totalDegree ∧
      (h ≠ 0 → g ≠ 0 → h.totalDegree + g.totalDegree ≤ f.totalDegree ∧
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree g) +
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree h) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)))

/-- Exact preservation of `PreLevelInv` across one degree level `divLevel G n m st`. -/
theorem divLevel_spec {Γ : Language booleanDomain} {C : Instance Γ} {d : ℕ}
    {B : List RawMonom} {G : List RawPoly}
    (hG : ∀ g ∈ G, IsMinorityBasisPoly C d B g)
    (hB_deg : ∀ b ∈ B, b.length ≤ d)
    {f : MvPolynomial (Fin C.numVars) ℚ} (hf_ne : f ≠ 0)
    {D₀ N₀ : ℕ} (hD₀ : 0 < D₀) (_hN₀ : 0 < N₀)
    {m : ℕ} (hmd : m ≤ d) {st : DivState}
    (hpre : PreLevelInv C d G f D₀ N₀ m st) :
    (∀ i ≤ (enumMonomsDeg C.numVars m).reverse.length,
      RawPoly.WF C.numVars
          (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).1 ∧
      RawPoly.WF C.numVars
          (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).2.1 ∧
      (∀ t ∈ (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).1,
        t.1.length ≤ d ∧
        t.2.num.natAbs ≤ (C.numVars + 1) ^ d * levelNum d C.numVars N₀ (d + 1) ∧
        t.2.den ≤ levelDen d D₀ (d + 1)) ∧
      (∀ t ∈ (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).2.1,
        t.1.length ≤ d ∧
        t.2.num.natAbs ≤ (C.numVars + 1) ^ d * levelNum d C.numVars N₀ (d + 1) ∧
        t.2.den ≤ levelDen d D₀ (d + 1)) ∧
      (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).2.2.length ≤
        (d + 1) * (C.numVars + 1) ^ d ∧
      (∀ pr ∈ (((enumMonomsDeg C.numVars m).reverse.take i).foldl (divMonomStep G) st).2.2,
        RawPoly.WF C.numVars pr.1 ∧ pr.1.length ≤ 1 ∧ pr.2 ∈ G ∧
        ∀ t ∈ pr.1, t.1.length ≤ d ∧
          t.2.num.natAbs ≤ (C.numVars + 1) ^ d * levelNum d C.numVars N₀ (d + 1) ∧
          t.2.den ≤ levelDen d D₀ (d + 1))) ∧
    ((∀ m', m = m' + 1 → PreLevelInv C d G f D₀ N₀ m' (divLevel G C.numVars m st)) ∧
      (m = 0 →
        (divLevel G C.numVars 0 st).1 = [] ∧
        RawPoly.WF C.numVars (divLevel G C.numVars 0 st).2.1 ∧
        (∀ pr ∈ (divLevel G C.numVars 0 st).2.2,
          RawPoly.WF C.numVars pr.1 ∧ RawPoly.WF C.numVars pr.2 ∧ pr.2 ∈ G) ∧
        (f = rawToMvPoly C.numVars (divLevel G C.numVars 0 st).2.1 +
          ((divLevel G C.numVars 0 st).2.2.map
            fun pr ↦ rawToMvPoly C.numVars pr.1 * rawToMvPoly C.numVars pr.2).sum) ∧
        (∀ t ∈ (divLevel G C.numVars 0 st).2.1, t.1.length ≤ d ∧
          ∀ g ∈ G, ¬ rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars t.1) ∧
        (∀ pr ∈ (divLevel G C.numVars 0 st).2.2,
          rawToMvPoly C.numVars pr.2 ∈ C.combinatorialIdeal ∧
          (rawToMvPoly C.numVars pr.1 * rawToMvPoly C.numVars pr.2).totalDegree ≤
            f.totalDegree ∧
          (rawToMvPoly C.numVars pr.1 ≠ 0 → rawToMvPoly C.numVars pr.2 ≠ 0 →
            (rawToMvPoly C.numVars pr.1).totalDegree +
              (rawToMvPoly C.numVars pr.2).totalDegree ≤ f.totalDegree ∧
            _root_.MonomialOrder.degLex.toSyn
                (_root_.MonomialOrder.degLex.degree (rawToMvPoly C.numVars pr.2)) +
              _root_.MonomialOrder.degLex.toSyn
                (_root_.MonomialOrder.degLex.degree (rawToMvPoly C.numVars pr.1)) ≤
              _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))))) := by
  let n := C.numVars
  set k := d - m
  set Dm := levelDen d D₀ k
  set Nm := levelNum d n N₀ k
  set Mm := (n + 1) ^ d * Nm
  set Rden := levelDen d D₀ (d + 1)
  set Rnum := (n + 1) ^ d * levelNum d n N₀ (d + 1)
  set rev := (enumMonomsDeg n m).reverse
  obtain ⟨henum_mem, henum_pw, henum_len⟩ := enumMonomsDeg_spec n m
  have hrev_pw : rev.Pairwise (fun a b ↦ rawMonomLt b a = true) :=
    List.pairwise_reverse.2 henum_pw
  have hrev_len_le : rev.length ≤ (n + 1) ^ d := by
    rw [List.length_reverse]
    exact henum_len.trans ((Nat.pow_le_pow_left (Nat.le_succ n) m).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hmd))
  have hden_mono : Monotone (levelDen d D₀) :=
    monotone_nat_of_le_succ (levelDen_le_succ d D₀)
  have hnum_mono : Monotone (levelNum d n N₀) :=
    monotone_nat_of_le_succ fun j ↦ by
      have h := levelNum_step d n N₀ j
      have h1 : levelNum d n N₀ j ≤ 2 ^ d * levelNum d n N₀ j :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
  have hDm_pos : 0 < Dm := levelDen_pos hD₀ k
  have hR_pos : 0 < Rden := levelDen_pos hD₀ (d + 1)
  have hk_lt : k + 1 ≤ d + 1 := by omega
  have hDm_le_R : Dm ≤ Rden := hden_mono (by omega : k ≤ d + 1)
  have hMm_le_R : Mm ≤ Rnum := Nat.mul_le_mul_left _ (hnum_mono (by omega : k ≤ d + 1))
  obtain ⟨hcw0, hrw0, hctw0, hdec0, hcd0, hri0, hcs0⟩ := hpre
  have hl1_init : levelL1 n m Dm (rawToMvPoly n st.1) ≤ Mm := by
    set S := (rawToMvPoly n st.1).support.filter fun α ↦ (monomToRaw α).length = m
    have hcard : S.card ≤ (n + 1) ^ d := by
      have hsub : S ⊆ ((enumMonomsDeg n m).map (rawToMonom n)).toFinset := fun α hα ↦ by
        obtain ⟨_, hl⟩ := Finset.mem_filter.1 hα
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨monomToRaw α, (henum_mem _).2 ⟨monomToRaw_wf α, hl⟩, rawToMonom_monomToRaw α⟩
      calc S.card ≤ ((enumMonomsDeg n m).map (rawToMonom n)).toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ ((enumMonomsDeg n m).map (rawToMonom n)).length := List.toFinset_card_le _
        _ = rev.length := by simp [rev]
        _ ≤ (n + 1) ^ d := hrev_len_le
    calc levelL1 n m Dm (rawToMvPoly n st.1)
        ≤ ∑ _α ∈ S, Nm := Finset.sum_le_sum fun α hα ↦ by
          have ht := mem_of_coeff_ne_zero_of_wf hcw0 (mem_support_iff.1 (Finset.mem_filter.1 hα).1)
          exact (hcd0 _ ht).2.2.1
      _ = S.card * Nm := by simp
      _ ≤ Mm := Nat.mul_le_mul_right Nm hcard
  have hloop : ∀ i ≤ rev.length,
      let seen := rev.take i
      let sti := seen.foldl (divMonomStep G) st
      RawPoly.WF n sti.1 ∧ RawPoly.WF n sti.2.1 ∧
      (∀ pr ∈ sti.2.2, RawPoly.WF n pr.1 ∧ RawPoly.WF n pr.2 ∧ pr.2 ∈ G) ∧
      (f = rawToMvPoly n sti.1 + rawToMvPoly n sti.2.1 +
        (sti.2.2.map fun pr ↦ rawToMvPoly n pr.1 * rawToMvPoly n pr.2).sum) ∧
      (∀ t ∈ sti.1, t.1.length ≤ m ∧ t.1 ∉ seen ∧
        (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
      (∀ t ∈ sti.2.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden ∧
        (t.1.length = m → t.1 ∈ seen) ∧
        ∀ g ∈ G, ¬ rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n t.1) ∧
      (sti.2.2.length ≤ k * (n + 1) ^ d + i ∧
        ∀ pr ∈ sti.2.2, pr.1.length ≤ 1 ∧
          (∀ t ∈ pr.1, t.1.length ≤ d ∧ t.2.num.natAbs ≤ Rnum ∧ t.2.den ≤ Rden) ∧
          let h := rawToMvPoly n pr.1
          let g := rawToMvPoly n pr.2
          g ∈ C.combinatorialIdeal ∧
          (h * g).totalDegree ≤ f.totalDegree ∧
          (h ≠ 0 → g ≠ 0 → h.totalDegree + g.totalDegree ≤ f.totalDegree ∧
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree g) +
              _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree h) ≤
              _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
      ((∀ t ∈ sti.1, t.1.length = m → t.2.den ∣ Dm) ∧
        levelL1 n m Dm (rawToMvPoly n sti.1) ≤ Mm) ∧
      (∀ t ∈ sti.1, t.1.length < m →
        t.2.den ∣ 2 ^ d * Dm ∧
        (t.2 * ((2 ^ d * Dm : ℕ) : ℚ)).num.natAbs ≤
          2 ^ d * Nm + i * (2 ^ d * (2 ^ d * puNumBound d) * Mm)) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨hcw0, hrw0, hctw0, hdec0,
        fun t ht ↦ ⟨(hcd0 t ht).1, by simp, fun _ ↦ (hcd0 t ht).2.2.2⟩,
        fun t ht ↦ ⟨(hri0 t ht).1, (hri0 t ht).2.2.1, (hri0 t ht).2.2.2.1,
          fun hl ↦ absurd hl (hri0 t ht).2.1.ne', (hri0 t ht).2.2.2.2⟩,
        ⟨by simpa using hcs0.1, hcs0.2⟩,
        ⟨fun t ht _ ↦ (hcd0 t ht).2.1, hl1_init⟩,
        fun t ht _ ↦ ?_⟩
      obtain ⟨hdv, hnm⟩ := rat_scaled_mul hDm_pos (hcd0 t ht).2.1 (2 ^ d)
      exact ⟨hdv, by rw [hnm, zero_mul, add_zero]; exact Nat.mul_le_mul_left _ (hcd0 t ht).2.2.1⟩
    | succ i ih =>
      have hlt : i < rev.length := Nat.lt_of_succ_le hi
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih hlt.le
      have hμ_mem : rev[i] ∈ enumMonomsDeg n m := List.mem_reverse.1 (List.getElem_mem hlt)
      obtain ⟨hμ_wf, hμ_len⟩ := (henum_mem rev[i]).1 hμ_mem
      have hseen : ∀ s ∈ rev.take i, s.length = m ∧ rawMonomLt rev[i] s = true := by
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hji : j < i := by rw [List.length_take, Nat.min_eq_left hlt.le] at hj; exact hj
        have hlt_pw : rawMonomLt rev[i] rev[j] = true := List.pairwise_iff_getElem.1 hrev_pw j i
          (hji.trans hlt) hlt hji
        rw [List.getElem_take]
        exact ⟨((henum_mem rev[j]).1 (List.mem_reverse.1 (List.getElem_mem (hji.trans hlt)))).2,
          hlt_pw⟩
      have htk : rev.take (i + 1) = rev.take i ++ [rev[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      dsimp only
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact divMonomStep_invariant hG hB_deg f hf_ne hmd hDm_pos hR_pos hDm_le_R hMm_le_R
        hμ_wf hμ_len hseen h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨fun i hi ↦ ?_, ⟨fun m' hm' ↦ ?_, fun hm0 ↦ ?_⟩⟩
  · obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩ := hloop i hi
    have hi_le : i ≤ (n + 1) ^ d := hi.trans hrev_len_le
    refine ⟨h1, h2, fun t ht ↦ ?_,
      fun t ht ↦ ⟨(h6 t ht).1, (h6 t ht).2.1, (h6 t ht).2.2.1⟩,
      h7.1.trans (by
        calc k * (n + 1) ^ d + i ≤ d * (n + 1) ^ d + (n + 1) ^ d :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hi_le
          _ = (d + 1) * (n + 1) ^ d := by ring),
      fun pr hpr ↦ ⟨(h3 pr hpr).1, (h7.2 pr hpr).1, (h3 pr hpr).2.2, (h7.2 pr hpr).2.1⟩⟩
    have htm_le : t.1.length ≤ m := (h5 t ht).1
    rcases lt_or_eq_of_le htm_le with hlt | heq
    · obtain ⟨hdv, hsc⟩ := h9 t ht hlt
      obtain ⟨_, _, hden_le, hnum_le⟩ := rat_scaled_int (Nat.mul_pos (by positivity) hDm_pos) hdv
      have hden_eq : 2 ^ d * Dm = levelDen d D₀ (k + 1) := by
        dsimp [Dm, levelDen]; rw [pow_succ', mul_assoc]
      have hnum_k1 : (t.2 * ((2 ^ d * Dm : ℕ) : ℚ)).num.natAbs ≤ levelNum d n N₀ (k + 1) :=
        (hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) _)).trans
          (levelNum_step d n N₀ k)
      exact ⟨hlt.le.trans hmd,
        (hnum_le.trans hnum_k1).trans
          ((hnum_mono hk_lt).trans (Nat.le_mul_of_pos_left _ (by positivity))),
        hden_le.trans (hden_eq ▸ hden_mono hk_lt)⟩
    · have hdv := h8.1 t ht heq
      obtain ⟨_, _, hden_le, hnum_le⟩ := rat_scaled_int hDm_pos hdv
      have hsc : (t.2 * (Dm : ℚ)).num.natAbs ≤ Mm := by
        have htc := coeff_find_of_wf h1 ht
        have hsupp : rawToMonom n t.1 ∈
            (rawToMvPoly n ((rev.take i).foldl (divMonomStep G) st).1).support.filter
              (fun α ↦ (monomToRaw α).length = m) :=
          Finset.mem_filter.2 ⟨mem_support_iff.2 (htc ▸ (h1.1 t ht).2),
            by rw [monomToRaw_rawToMonom (h1.1 t ht).1, heq]⟩
        rw [← htc]
        exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsupp).trans h8.2
      exact ⟨heq ▸ hmd, hnum_le.trans (hsc.trans hMm_le_R), hden_le.trans hDm_le_R⟩
  · -- End of level `m = m' + 1`: establish `PreLevelInv ... m'`!
    have hfin := hloop rev.length le_rfl
    rw [List.take_length] at hfin
    change _ at hfin
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := hfin
    have hk_eq : d - m' = k + 1 := by omega
    refine ⟨h1, h2, h3, h4, fun t ht ↦ ?_, fun t ht ↦ ?_, ⟨?_, h7.2⟩⟩
    · have hne_m : t.1.length ≠ m := fun hl ↦
        (h5 t ht).2.1 (List.mem_reverse.2 ((henum_mem t.1).2 ⟨(h1.1 t ht).1, hl⟩))
      have hlt_m : t.1.length < m := lt_of_le_of_ne (h5 t ht).1 hne_m
      obtain ⟨hdv, hsc⟩ := h9 t ht hlt_m
      have hden_eq : 2 ^ d * Dm = levelDen d D₀ (d - m') := by
        rw [hk_eq]; dsimp [Dm, levelDen]; rw [pow_succ', mul_assoc]
      have hnum_le : (t.2 * ((levelDen d D₀ (d - m') : ℕ) : ℚ)).num.natAbs ≤
          levelNum d n N₀ (d - m') := by
        rw [← hden_eq, hk_eq]
        exact (hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrev_len_le) _)).trans
          (levelNum_step d n N₀ k)
      exact ⟨by omega, hden_eq ▸ hdv, hnum_le, (h5 t ht).2.2 hf_ne⟩
    · obtain ⟨hd, hn', hdn', hsm, hir⟩ := h6 t ht
      have hgt : m' < t.1.length := by
        by_contra hle; push Not at hle
        have hlt_m : t.1.length < m := by omega
        -- Any term in `fin.2.1` either was in `st.2.1` (`m < length`) or was added at level `m`
        -- (`length = m`)! Check via a tiny auxiliary or `hri0`:
        have hge_m : ∀ j ≤ rev.length,
            ∀ u ∈ ((rev.take j).foldl (divMonomStep G) st).2.1, m ≤ u.1.length := by
          intro j hj; induction j with
          | zero => intro u hu; exact (hri0 u hu).2.1.le
          | succ j ihj =>
            have hjl : j < rev.length := Nat.lt_of_succ_le hj
            rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
            set prev := (rev.take j).foldl (divMonomStep G) st
            have hpw := (hloop j hjl.le).2.1
            have hμm := (henum_mem rev[j]).1 (List.mem_reverse.1 (List.getElem_mem hjl))
            dsimp only [divMonomStep]
            cases prev.1.find? _ with
            | none => exact ihj hjl.le
            | some t₀ =>
              cases findBasisDivisor G rev[j] with
              | some _ => exact ihj hjl.le
              | none =>
                intro u hu
                obtain ⟨hmw, hmmv⟩ := rawPolyMonom_spec hμm.1 t₀.2
                obtain ⟨haw, hamv⟩ := rawPolyAdd_spec hpw hmw
                have huc := coeff_find_of_wf haw hu
                have hunz := (haw.1 u hu).2
                rw [hamv, hmmv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                  coeff_monomial] at huc
                by_cases he : rawToMonom n rev[j] = rawToMonom n u.1
                · have : u.1 = rev[j] := by
                    rw [← monomToRaw_rawToMonom (haw.1 u hu).1, ← he,
                      monomToRaw_rawToMonom hμm.1]
                  rw [this, hμm.2]
                · rw [ite_eq_right he, add_zero] at huc
                  have hm := mem_of_coeff_ne_zero_of_wf hpw (huc.symm ▸ hunz)
                  rw [monomToRaw_rawToMonom (haw.1 u hu).1, huc] at hm
                  exact ihj hjl.le _ hm
        have hge := hge_m rev.length le_rfl t (by rwa [List.take_length])
        omega
      exact ⟨hd, hgt, hn', hdn', hir⟩
    · rw [hk_eq, Nat.succ_mul]
      exact h7.1.trans (Nat.add_le_add_left hrev_len_le _)
  · -- End of level `m = 0`: `cur = []`!
    subst hm0
    have hfin := hloop rev.length le_rfl
    rw [List.take_length] at hfin
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hfin
    have hcur_nil : (rev.foldl (divMonomStep G) st).1 = [] := by
      cases hc : (rev.foldl (divMonomStep G) st).1 with
      | nil => rfl
      | cons t ts =>
        have htm : t ∈ (rev.foldl (divMonomStep G) st).1 := hc ▸ List.mem_cons_self
        have hl0 : t.1.length = 0 := Nat.eq_zero_of_le_zero (h5 t htm).1
        have hmem_rev : t.1 ∈ rev := List.mem_reverse.2 ((henum_mem t.1).2 ⟨(h1.1 t htm).1, hl0⟩)
        exact absurd hmem_rev (h5 t htm).2.1
    refine ⟨hcur_nil, h2, h3, ?_, fun t ht ↦ ⟨(h6 t ht).1, (h6 t ht).2.2.2.2⟩,
      fun pr hpr ↦ (h7.2 pr hpr).2.2⟩
    rw [h4, hcur_nil]
    change rawToMvPoly n [] + _ + _ = _
    simp [rawToMvPoly_nil, divLevel, rev, n]


end DegreeByDegreeDivision

end Papers.arxiv_2410_22102
