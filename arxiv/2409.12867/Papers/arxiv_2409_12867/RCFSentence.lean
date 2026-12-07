module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.LocalTorusDensity
public import PaperLib.ModelTheory.Algebra.IsRealClosed.Decidability

import Papers.arxiv_2409_12867.DimensionDichotomy
import TauCeti.ModelTheory.Order

/-!
# First-Order `RCF` Sentences for `ℚ(i)`-Varieties (`arXiv:2409.12867v1`, Proposition 3.3)

This module constructs the explicit first-order sentences in
`FirstOrder.Language.ring.sum FirstOrder.Language.order` translating formula `(3.1)` of
`arXiv:2409.12867v1` (`tori.tex:549`) for `ℚ(i)`-polynomial systems and proves their semantic
equivalences in `ℝ` under standard Lean axioms (`real_realize_zariskiDenseRCFSentenceCoords_iff`,
`real_realize_zariskiDenseRCFSentence_iff`, `real_realize_zariskiDenseRCFSentenceCoordFree_iff`,
`real_realize_zariskiDenseRCFSentenceComponents_iff`).
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring Set

section EffectiveRCFDecision

/-- Syntactic presentation `((a, da), (b, db))` of a Gaussian rational
`(a / (da + 1)) + (b / (db + 1)) * I ∈ ℚ(i)`. -/
abbrev QICoeff : Type := (ℤ × ℕ) × (ℤ × ℕ)

/-- Syntactic monomial `(exps, c)` representing `c * ∏_{j} z_j^{exps[j]}`. -/
abbrev QIMonomial : Type := List ℕ × QICoeff

/-- Syntactic presentation of a multivariate polynomial over `ℚ(i)` as a list of monomials. -/
abbrev QIPoly : Type := List QIMonomial

/-- Canonical conversion of `(q_re, q_im) ∈ ℚ × ℚ` (`q_re + q_im * I ∈ ℚ(i)`) into `QICoeff`. -/
def qiCoeffOfRatPair (q : ℚ × ℚ) : QICoeff :=
  ((q.1.num, q.1.den - 1), (q.2.num, q.2.den - 1))

/-- Complex evaluation of `c : QICoeff`. -/
noncomputable def evalQICoeff (c : QICoeff) : ℂ :=
  ((c.1.1 : ℂ) / ((c.1.2 + 1 : ℕ) : ℂ)) + ((c.2.1 : ℂ) / ((c.2.2 + 1 : ℕ) : ℂ)) * Complex.I

/-- `qiCoeffOfRatPair` evaluates to `(q.1 : ℂ) + (q.2 : ℂ) * I`. -/
theorem evalQICoeff_qiCoeffOfRatPair (q : ℚ × ℚ) :
    evalQICoeff (qiCoeffOfRatPair q) = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
  dsimp [evalQICoeff, qiCoeffOfRatPair]
  have hd1 : q.1.den - 1 + 1 = q.1.den := Nat.sub_add_cancel q.1.pos
  have hd2 : q.2.den - 1 + 1 = q.2.den := Nat.sub_add_cancel q.2.pos
  rw [hd1, hd2, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Rat.cast_def, Complex.ofReal_ratCast, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Rat.cast_def, Complex.ofReal_ratCast]

/-- Complex evaluation of an exponent list `exps` on `z : Fin n → ℂ`. -/
noncomputable def evalMonomial {n : ℕ} (z : Fin n → ℂ) (exps : List ℕ) : ℂ :=
  (exps.foldl
    (fun (st : ℕ × ℂ) e ↦ (st.1 + 1, st.2 * (if hj : st.1 < n then (z ⟨st.1, hj⟩) ^ e else 1)))
    (0, 1)).2

/-- Complex evaluation of a `ℚ(i)`-polynomial presentation `p : QIPoly` on `z : Fin n → ℂ`. -/
noncomputable def evalQIPoly {n : ℕ} (z : Fin n → ℂ) (p : QIPoly) : ℂ :=
  p.foldl (fun acc m ↦ acc + evalQICoeff m.2 * evalMonomial z m.1) 0

/-- Affine algebraic variety `V ⊆ ℂ^n` cut out by a finite system `P : List QIPoly` of
`ℚ(i)`-polynomials. -/
def varietyOfQISystem (n : ℕ) (P : List QIPoly) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | ∀ p ∈ P, evalQIPoly z p = 0}

theorem evalQICoeff_def (c : QICoeff) :
    evalQICoeff c = ((c.1.1 : ℂ) / ((c.1.2 + 1 : ℕ) : ℂ)) +
      ((c.2.1 : ℂ) / ((c.2.2 + 1 : ℕ) : ℂ)) * Complex.I := by rfl

theorem evalMonomial_def {n : ℕ} (z : Fin n → ℂ) (exps : List ℕ) :
    evalMonomial z exps = (exps.foldl
      (fun (st : ℕ × ℂ) e ↦
        (st.1 + 1, st.2 * (if hj : st.1 < n then (z ⟨st.1, hj⟩) ^ e else 1)))
      (0, 1)).2 := by rfl

theorem evalQIPoly_def {n : ℕ} (z : Fin n → ℂ) (p : QIPoly) :
    evalQIPoly z p = p.foldl (fun acc m ↦ acc + evalQICoeff m.2 * evalMonomial z m.1) 0 := by rfl

theorem varietyOfQISystem_def (n : ℕ) (P : List QIPoly) :
    varietyOfQISystem n P = {z : Fin n → ℂ | ∀ p ∈ P, evalQIPoly z p = 0} := by rfl

private noncomputable def mvPolyOfMonomial (n : ℕ) (exps : List ℕ) : MvPolynomial (Fin n) ℂ :=
  (exps.foldl
    (fun (st : ℕ × MvPolynomial (Fin n) ℂ) e ↦
      (st.1 + 1, st.2 * (if hj : st.1 < n then MvPolynomial.X ⟨st.1, hj⟩ ^ e else 1)))
    (0, 1)).2

private noncomputable def mvPolyOfQIPoly (n : ℕ) (p : QIPoly) : MvPolynomial (Fin n) ℂ :=
  p.foldl (fun acc m ↦ acc + MvPolynomial.C (evalQICoeff m.2) * mvPolyOfMonomial n m.1) 0

private lemma eval_mvPolyOfMonomial {n : ℕ} (z : Fin n → ℂ) (exps : List ℕ) :
    MvPolynomial.eval z (mvPolyOfMonomial n exps) = evalMonomial z exps := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (q : MvPolynomial (Fin n) ℂ),
      MvPolynomial.eval z
        (l.foldl (fun (st : ℕ × MvPolynomial (Fin n) ℂ) e ↦
          (st.1 + 1, st.2 * (if hj : st.1 < n then MvPolynomial.X ⟨st.1, hj⟩ ^ e else 1)))
          (j, q)).2 =
        (l.foldl (fun (st : ℕ × ℂ) e ↦
          (st.1 + 1, st.2 * (if hj : st.1 < n then (z ⟨st.1, hj⟩) ^ e else 1)))
          (j, MvPolynomial.eval z q)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j q
      simp only [List.foldl_cons]
      rw [ih (j + 1)]
      congr 2
      split_ifs <;> simp [map_mul, map_pow]
  simpa [mvPolyOfMonomial, evalMonomial] using haux exps 0 1

private lemma eval_mvPolyOfQIPoly {n : ℕ} (z : Fin n → ℂ) (p : QIPoly) :
    MvPolynomial.eval z (mvPolyOfQIPoly n p) = evalQIPoly z p := by
  have haux : ∀ (l : QIPoly) (q : MvPolynomial (Fin n) ℂ),
      MvPolynomial.eval z
        (l.foldl (fun acc m ↦ acc + MvPolynomial.C (evalQICoeff m.2) * mvPolyOfMonomial n m.1) q) =
        l.foldl (fun acc m ↦ acc + evalQICoeff m.2 * evalMonomial z m.1)
          (MvPolynomial.eval z q) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m ms ih =>
      intro q
      simp only [List.foldl_cons]
      rw [ih]
      simp [map_add, map_mul, eval_mvPolyOfMonomial]
  simpa [mvPolyOfQIPoly, evalQIPoly] using haux p 0

/-- Every `varietyOfQISystem n P` is an algebraic variety (`IsAlgebraicVariety`). -/
theorem isAlgebraicVariety_varietyOfQISystem (n : ℕ) (P : List QIPoly) :
    IsAlgebraicVariety (varietyOfQISystem n P) := by
  classical
  rw [isAlgebraicVariety_def]
  have heq : varietyOfQISystem n P =
      MvPolynomial.zeroLocus ℂ (Ideal.span ((P.map (mvPolyOfQIPoly n)).toFinset :
        Set (MvPolynomial (Fin n) ℂ))) := by
    ext z
    rw [varietyOfQISystem, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.span]
    constructor
    · intro hz q hq
      refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval z q = 0) ?_
        (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
      intro r hr
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      rw [MvPolynomial.aeval_eq_eval, eval_mvPolyOfQIPoly]
      exact hz p hp
    · intro hz p hp
      have hmem : mvPolyOfQIPoly n p ∈
          ((P.map (mvPolyOfQIPoly n)).toFinset : Set (MvPolynomial (Fin n) ℂ)) := by
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        exact ⟨p, hp, rfl⟩
      have h0 := hz _ (Submodule.subset_span hmem)
      rwa [MvPolynomial.aeval_eq_eval, eval_mvPolyOfQIPoly] at h0
  rw [heq]
  exact isClosed_affineZariski_zeroLocus _

/-! #### Ordered-ring term & formula constructors with transparent Gödel-code recurrences -/

/-- Ordered-ring language `Language.ring.sum Language.order`. -/
abbrev lOring : Language.{0, 0} := Language.ring.sum Language.order
/-- Left language inclusion `Language.ring →ᴸ lOring`. -/
abbrev inlR : Language.ring →ᴸ lOring := LHom.sumInl
/-- Right language inclusion `Language.order →ᴸ lOring`. -/
abbrev inrO : Language.order →ᴸ lOring := LHom.sumInr

/-- Bound variable `&i` in `lOring`. -/
def rVarTerm {k : ℕ} (i : Fin k) : lOring.Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

/-- Constant `0` term in `lOring`. -/
def rZeroTerm {k : ℕ} : lOring.Term (Empty ⊕ Fin k) :=
  Term.func (inlR.onFunction FirstOrder.Ring.zeroFunc) ![]

/-- Constant `1` term in `lOring`. -/
def rOneTerm {k : ℕ} : lOring.Term (Empty ⊕ Fin k) :=
  Term.func (inlR.onFunction FirstOrder.Ring.oneFunc) ![]

/-- Unary negation term in `lOring`. -/
def rNegTerm {k : ℕ} (t : lOring.Term (Empty ⊕ Fin k)) : lOring.Term (Empty ⊕ Fin k) :=
  Term.func (inlR.onFunction FirstOrder.Ring.negFunc) ![t]

/-- Binary addition term in `lOring`. -/
def rAddTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    lOring.Term (Empty ⊕ Fin k) :=
  Term.func (inlR.onFunction FirstOrder.Ring.addFunc) ![t₁, t₂]

/-- Binary multiplication term in `lOring`. -/
def rMulTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    lOring.Term (Empty ⊕ Fin k) :=
  Term.func (inlR.onFunction FirstOrder.Ring.mulFunc) ![t₁, t₂]

/-- Positive natural numeral `d + 1` in `lOring`. -/
def rPosNatTerm {k : ℕ} : ℕ → lOring.Term (Empty ⊕ Fin k)
  | 0 => rOneTerm
  | d + 1 => rAddTerm (rPosNatTerm d) rOneTerm

/-- Natural numeral `d` in `lOring`. -/
def rNatTerm {k : ℕ} : ℕ → lOring.Term (Empty ⊕ Fin k)
  | 0 => rZeroTerm
  | d + 1 => rAddTerm (rNatTerm d) rOneTerm

/-- Integer numeral `z` in `lOring`. -/
def rIntTerm {k : ℕ} : ℤ → lOring.Term (Empty ⊕ Fin k)
  | Int.ofNat n => rNatTerm n
  | Int.negSucc n => rNegTerm (rNatTerm (n + 1))

/-- Atomic inequality `t₁ ≤ t₂` in `lOring`. -/
def rLeFormula {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    lOring.BoundedFormula Empty k :=
  BoundedFormula.rel (inrO.onRelation (leSymb : Language.order.Relations 2)) ![t₁, t₂]

/-- Strict inequality `t₁ < t₂` in `lOring`. -/
def rLtFormula {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    lOring.BoundedFormula Empty k :=
  rLeFormula t₁ t₂ ⊓ (t₁ =' t₂).not

theorem rVarTerm_def {k : ℕ} (i : Fin k) : rVarTerm i = Term.var (Sum.inr i) := by rfl

theorem rZeroTerm_def {k : ℕ} :
    rZeroTerm (k := k) = Term.func (inlR.onFunction FirstOrder.Ring.zeroFunc) ![] := by rfl

theorem rOneTerm_def {k : ℕ} :
    rOneTerm (k := k) = Term.func (inlR.onFunction FirstOrder.Ring.oneFunc) ![] := by rfl

theorem rNegTerm_def {k : ℕ} (t : lOring.Term (Empty ⊕ Fin k)) :
    rNegTerm t = Term.func (inlR.onFunction FirstOrder.Ring.negFunc) ![t] := by rfl

theorem rAddTerm_def {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    rAddTerm t₁ t₂ = Term.func (inlR.onFunction FirstOrder.Ring.addFunc) ![t₁, t₂] := by rfl

theorem rMulTerm_def {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    rMulTerm t₁ t₂ = Term.func (inlR.onFunction FirstOrder.Ring.mulFunc) ![t₁, t₂] := by rfl

theorem rPosNatTerm_zero {k : ℕ} : rPosNatTerm (k := k) 0 = rOneTerm := by rfl

theorem rPosNatTerm_succ {k : ℕ} (d : ℕ) :
    rPosNatTerm (k := k) (d + 1) = rAddTerm (rPosNatTerm d) rOneTerm := by rfl

theorem rNatTerm_zero {k : ℕ} : rNatTerm (k := k) 0 = rZeroTerm := by rfl

theorem rNatTerm_succ {k : ℕ} (d : ℕ) :
    rNatTerm (k := k) (d + 1) = rAddTerm (rNatTerm d) rOneTerm := by rfl

theorem rIntTerm_ofNat {k : ℕ} (n : ℕ) :
    rIntTerm (k := k) (Int.ofNat n) = rNatTerm n := by rfl

theorem rIntTerm_negSucc {k : ℕ} (n : ℕ) :
    rIntTerm (k := k) (Int.negSucc n) = rNegTerm (rNatTerm (n + 1)) := by rfl

theorem rLeFormula_def {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    rLeFormula t₁ t₂ =
      BoundedFormula.rel (inrO.onRelation (leSymb : Language.order.Relations 2)) ![t₁, t₂] := by
  rfl

theorem rLtFormula_def {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    rLtFormula t₁ t₂ = rLeFormula t₁ t₂ ⊓ (t₁ =' t₂).not := by rfl

/-- Local `FirstOrder.Ring.CompatibleRing` structure on `ℝ`. -/
local instance instCompatibleRingReal : CompatibleRing ℝ := compatibleRingOfRing ℝ
/-- Local `Language.order.Structure` structure on `ℝ`. -/
local instance instOrderStructureReal : Language.order.Structure ℝ := Language.orderStructure ℝ

section RealizeLocalSyntax

variable {k : ℕ} (xs : Fin k → ℝ)

private lemma rRealize_var (i : Fin k) :
    (rVarTerm i).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma rRealize_zero :
    (rZeroTerm (k := k)).realize (Sum.elim Empty.elim xs) = 0 := by
  rw [rZeroTerm, Term.realize_func]
  dsimp only [inlR]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → lOring.Term (Empty ⊕ Fin k)) i)) = ![] := funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_zero _

private lemma rRealize_one :
    (rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) = 1 := by
  rw [rOneTerm, Term.realize_func]
  dsimp only [inlR]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → lOring.Term (Empty ⊕ Fin k)) i)) = ![] := funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_one _

private lemma rRealize_neg (t : lOring.Term (Empty ⊕ Fin k)) :
    (rNegTerm t).realize (Sum.elim Empty.elim xs) = -(t.realize (Sum.elim Empty.elim xs)) := by
  rw [rNegTerm, Term.realize_func]
  dsimp only [inlR]
  have hvec : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (![t] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t] := by ext i; fin_cases i; rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_neg _

private lemma rRealize_add (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rAddTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) + t₂.realize (Sum.elim Empty.elim xs) := by
  rw [rAddTerm, Term.realize_func]
  dsimp only [inlR]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_add _

private lemma rRealize_mul (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rMulTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) * t₂.realize (Sum.elim Empty.elim xs) := by
  rw [rMulTerm, Term.realize_func]
  dsimp only [inlR]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_mul _

private lemma rRealize_posNat (d : ℕ) :
    (rPosNatTerm (k := k) d).realize (Sum.elim Empty.elim xs) = ((d + 1 : ℕ) : ℝ) := by
  induction d with
  | zero => simp [rPosNatTerm, rRealize_one]
  | succ d ih =>
    rw [rPosNatTerm, rRealize_add, ih, rRealize_one]
    push_cast; ring

private lemma rRealize_nat (d : ℕ) :
    (rNatTerm (k := k) d).realize (Sum.elim Empty.elim xs) = (d : ℝ) := by
  induction d with
  | zero => simp [rNatTerm, rRealize_zero]
  | succ d ih =>
    rw [rNatTerm, rRealize_add, ih, rRealize_one]
    push_cast; ring

private lemma rRealize_int (z : ℤ) :
    (rIntTerm (k := k) z).realize (Sum.elim Empty.elim xs) = (z : ℝ) := by
  cases z with
  | ofNat n => simp [rIntTerm, rRealize_nat]
  | negSucc n => simp [rIntTerm, rRealize_neg, rRealize_nat, Int.cast_negSucc]

private lemma rRealize_lt (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rLtFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) < t₂.realize (Sum.elim Empty.elim xs) := by
  dsimp [rLtFormula]
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
  have hle : (rLeFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := by
    rw [rLeFormula]
    dsimp only [BoundedFormula.Realize]
    have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
        ![Term.realize (Sum.elim Empty.elim xs) t₁,
          Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
    rw [hvec, show inrO.onRelation (leSymb : Language.order.Relations 2) =
      (leSymb : lOring.Relations 2) from rfl]
    exact relMap_leSymb (L := lOring) (M := ℝ) _
  rw [hle, lt_iff_le_and_ne]

end RealizeLocalSyntax

/-! #### Complex arithmetic on pairs of ordered-ring terms -/

/-- Complex multiplication on pairs of real `lOring` terms. -/
def cpxMulTerm {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
  (rAddTerm (rMulTerm p.1 q.1) (rNegTerm (rMulTerm p.2 q.2)),
   rAddTerm (rMulTerm p.1 q.2) (rMulTerm p.2 q.1))

/-- Complex natural power on pairs of real `lOring` terms. -/
def cpxPowTerm {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    ℕ → lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)
  | 0 => (rOneTerm, rZeroTerm)
  | e + 1 => cpxMulTerm (cpxPowTerm p e) p

/-- Complex monomial term pair for an exponent list `exps`. -/
def monomialCpxTerm {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (exps : List ℕ) : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
  (exps.foldl
    (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
      (st.1 + 1,
       cpxMulTerm st.2
         (if hj : st.1 < n then
            cpxPowTerm
              (rVarTerm ⟨offset + 2 * st.1, by omega⟩,
               rVarTerm ⟨offset + 2 * st.1 + 1, by omega⟩) e
          else (rOneTerm, rZeroTerm))))
    (0, (rOneTerm, rZeroTerm))).2

/-- Denominator-cleared real/imaginary/denominator terms for `p : QIPoly`. -/
def polyClearedTerm {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (p : QIPoly) :
    (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) ×
      lOring.Term (Empty ⊕ Fin k) :=
  p.foldl
    (fun acc m ↦
      let a := m.2.1.1
      let da := m.2.1.2
      let b := m.2.2.1
      let db := m.2.2.2
      let dab := rMulTerm (rPosNatTerm da) (rPosNatTerm db)
      let cre := rMulTerm (rIntTerm a) (rPosNatTerm db)
      let cim := rMulTerm (rIntTerm b) (rPosNatTerm da)
      let mon := monomialCpxTerm n offset hoff m.1
      let cm := cpxMulTerm (cre, cim) mon
      ((rAddTerm (rMulTerm dab acc.1.1) (rMulTerm acc.2 cm.1),
        rAddTerm (rMulTerm dab acc.1.2) (rMulTerm acc.2 cm.2)),
       rMulTerm dab acc.2))
    ((rZeroTerm, rZeroTerm), rOneTerm)

/-- Bounded formula asserting membership in `varietyOfQISystem n P`. -/
def varietyFormula {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (P : List QIPoly) : lOring.BoundedFormula Empty k :=
  P.foldl
    (fun φ p ↦
      let cl := polyClearedTerm n offset hoff p
      φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm)))
    ⊤

/-- Bounded formula asserting membership in `unitTorus m`. -/
def unitTorusFormula {k : ℕ} (offset : ℕ) :
    ∀ (m : ℕ), offset + 2 * m ≤ k → lOring.BoundedFormula Empty k
  | 0, _ => ⊤
  | m + 1, hm =>
    let vx := rVarTerm ⟨offset + 2 * m, by omega⟩
    let vy := rVarTerm ⟨offset + 2 * m + 1, by omega⟩
    unitTorusFormula offset m (by omega) ⊓
      (rAddTerm (rMulTerm vx vx) (rMulTerm vy vy) =' rOneTerm)

/-- Euclidean squared-distance term along `coords`. -/
def sumSqCoordsTerm {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d ≤ k)
    (coords : List ℕ) : lOring.Term (Empty ⊕ Fin k) :=
  (coords.foldl
    (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
      if h : st.1 < d ∧ c < n then
        let dx := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩)
          (rNegTerm (rVarTerm ⟨2 * c, by omega⟩))
        let dy := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩)
          (rNegTerm (rVarTerm ⟨2 * c + 1, by omega⟩))
        (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
      else (st.1 + 1, st.2))
    (0, rZeroTerm)).2

/-- Coordinate-equality bounded formula along `coords`. -/
def projEqFormula {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d + 2 * n ≤ k)
    (coords : List ℕ) : lOring.BoundedFormula Empty k :=
  (coords.foldl
    (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
      if h : st.1 < d ∧ c < n then
        let eqRe := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c, by omega⟩ ='
          rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩
        let eqIm := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c + 1, by omega⟩ ='
          rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩
        (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
      else (st.1 + 1, st.2))
    (0, ⊤)).2

/-- Iterated existential quantifier over `m` inner bound variables. -/
def iterEx : ∀ {k m : ℕ}, lOring.BoundedFormula Empty (k + m) →
    lOring.BoundedFormula Empty k
  | _, 0, φ => φ
  | k, m + 1, φ => iterEx (k := k) (m := m) φ.ex

/-- Iterated universal quantifier over `m` inner bound variables. -/
def iterAll : ∀ {k m : ℕ}, lOring.BoundedFormula Empty (k + m) →
    lOring.BoundedFormula Empty k
  | _, 0, φ => φ
  | k, m + 1, φ => iterAll (k := k) (m := m) φ.all

/-- Iterated existential closure producing a sentence from `m` bound variables. -/
def iterEx0 : ∀ {m : ℕ}, lOring.BoundedFormula Empty m → lOring.Sentence
  | 0, φ => φ
  | _ + 1, φ => iterEx0 φ.ex

/-- First-order `RCF` sentence encoding local torus-density formula `(3.1)` (`tori.tex:549`) along
a coordinate list `coords : List ℕ` for `varietyOfQISystem n P`. -/
def zariskiDenseRCFSentenceCoords (n : ℕ) (coords : List ℕ) (P : List QIPoly) :
    (Language.ring.sum Language.order).Sentence :=
  let d := coords.length
  let k₀ := 2 * n + 1
  let k₁ := k₀ + 2 * d
  let k₂ := k₁ + 2 * n
  let x₀_V := varietyFormula (k := k₀) n 0 (by omega) P
  let x₀_T := unitTorusFormula (k := k₀) 0 n (by omega)
  let eps_pos := rLtFormula (k := k₀) rZeroTerm (rVarTerm ⟨2 * n, by omega⟩)
  let z_T := unitTorusFormula (k := k₁) (2 * n + 1) d (by omega)
  let dist_lt := rLtFormula (k := k₁)
    (sumSqCoordsTerm (k := k₁) n d (by omega) coords) (rVarTerm ⟨2 * n, by omega⟩)
  let y_V := varietyFormula (k := k₂) n (2 * n + 1 + 2 * d) (by omega) P
  let y_T := unitTorusFormula (k := k₂) (2 * n + 1 + 2 * d) n (by omega)
  let y_proj := projEqFormula (k := k₂) n d (by omega) coords
  let ex_y := iterEx (k := k₁) (m := 2 * n) ((y_V ⊓ y_T) ⊓ y_proj)
  let all_z := iterAll (k := k₀) (m := 2 * d) ((z_T ⊓ dist_lt).imp ex_y)
  iterEx0 (((x₀_V ⊓ x₀_T) ⊓ eps_pos) ⊓ all_z)

/-- First-order `RCF` sentence encoding formula `(3.1)` (`tori.tex:549`) for projection onto the
first `d` coordinates (`coords = List.range d`). -/
def zariskiDenseRCFSentence (n d : ℕ) (P : List QIPoly) :
    (Language.ring.sum Language.order).Sentence :=
  zariskiDenseRCFSentenceCoords n (List.range d) P

/-- Strictly increasing sublists of `[0, ..., n - 1]`. -/
def powersetRange : ℕ → List (List ℕ)
  | 0 => [ [] ]
  | m + 1 => powersetRange m ++ (powersetRange m).map (fun l ↦ l ++ [m])

/-- Coordinate-free first-order `RCF` sentence for an irreducible `d`-dimensional `ℚ(i)`-variety
`varietyOfQISystem n P` (disjoining `zariskiDenseRCFSentenceCoords` over all `d`-element coordinate
sublists of `{0, ..., n - 1}`). -/
def zariskiDenseRCFSentenceCoordFree (n d : ℕ) (P : List QIPoly) :
    (Language.ring.sum Language.order).Sentence :=
  ((powersetRange n).filter (fun l ↦ decide (l.length = d))).foldl
    (fun σ coords ↦ σ ⊔ zariskiDenseRCFSentenceCoords n coords P) ⊥

/-- First-order `RCF` sentence for a reducible `ℚ(i)`-variety presented by a finite list of
irredundant irreducible component pairs `(P_s, d_s)`. -/
def zariskiDenseRCFSentenceComponents (n : ℕ) (comps : List (List QIPoly × ℕ)) :
    (Language.ring.sum Language.order).Sentence :=
  comps.foldl (fun σ c ↦ σ ⊓ zariskiDenseRCFSentenceCoordFree n c.2 c.1) ⊤

theorem cpxMulTerm_def {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    cpxMulTerm p q =
      (rAddTerm (rMulTerm p.1 q.1) (rNegTerm (rMulTerm p.2 q.2)),
       rAddTerm (rMulTerm p.1 q.2) (rMulTerm p.2 q.1)) := by rfl

theorem cpxPowTerm_zero {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    cpxPowTerm p 0 = (rOneTerm, rZeroTerm) := by rfl

theorem cpxPowTerm_succ {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) (e : ℕ) :
    cpxPowTerm p (e + 1) = cpxMulTerm (cpxPowTerm p e) p := by rfl

theorem monomialCpxTerm_def {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (exps : List ℕ) :
    monomialCpxTerm n offset hoff exps =
      (exps.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          (st.1 + 1,
           cpxMulTerm st.2
             (if hj : st.1 < n then
                cpxPowTerm
                  (rVarTerm ⟨offset + 2 * st.1, by omega⟩,
                   rVarTerm ⟨offset + 2 * st.1 + 1, by omega⟩) e
              else (rOneTerm, rZeroTerm))))
        (0, (rOneTerm, rZeroTerm))).2 := by rfl

theorem polyClearedTerm_def {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (p : QIPoly) :
    polyClearedTerm n offset hoff p =
      p.foldl
        (fun acc m ↦
          let dab := rMulTerm (rPosNatTerm m.2.1.2) (rPosNatTerm m.2.2.2)
          let cre := rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm m.2.2.2)
          let cim := rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm m.2.1.2)
          let mon := monomialCpxTerm n offset hoff m.1
          let cm := cpxMulTerm (cre, cim) mon
          ((rAddTerm (rMulTerm dab acc.1.1) (rMulTerm acc.2 cm.1),
            rAddTerm (rMulTerm dab acc.1.2) (rMulTerm acc.2 cm.2)),
           rMulTerm dab acc.2))
        ((rZeroTerm, rZeroTerm), rOneTerm) := by rfl

theorem varietyFormula_def {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (P : List QIPoly) :
    varietyFormula n offset hoff P =
      P.foldl
        (fun φ p ↦
          let cl := polyClearedTerm n offset hoff p
          φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm)))
        ⊤ := by rfl

theorem unitTorusFormula_zero {k : ℕ} (offset : ℕ) (hm : offset + 2 * 0 ≤ k) :
    unitTorusFormula (k := k) offset 0 hm = ⊤ := by rfl

theorem unitTorusFormula_succ {k : ℕ} (offset m : ℕ) (hm : offset + 2 * (m + 1) ≤ k) :
    unitTorusFormula (k := k) offset (m + 1) hm =
      unitTorusFormula offset m (by omega) ⊓
        (rAddTerm
          (rMulTerm (rVarTerm ⟨offset + 2 * m, by omega⟩) (rVarTerm ⟨offset + 2 * m, by omega⟩))
          (rMulTerm (rVarTerm ⟨offset + 2 * m + 1, by omega⟩)
            (rVarTerm ⟨offset + 2 * m + 1, by omega⟩)) =' rOneTerm) := by rfl

theorem sumSqCoordsTerm_def {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d ≤ k)
    (coords : List ℕ) :
    sumSqCoordsTerm n d hk coords =
      (coords.foldl
        (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
          if h : st.1 < d ∧ c < n then
            let dx := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩)
              (rNegTerm (rVarTerm ⟨2 * c, by omega⟩))
            let dy := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩)
              (rNegTerm (rVarTerm ⟨2 * c + 1, by omega⟩))
            (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
          else (st.1 + 1, st.2))
        (0, rZeroTerm)).2 := by rfl

theorem projEqFormula_def {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d + 2 * n ≤ k)
    (coords : List ℕ) :
    projEqFormula n d hk coords =
      (coords.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
          if h : st.1 < d ∧ c < n then
            let eqRe := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c, by omega⟩ ='
              rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩
            let eqIm := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c + 1, by omega⟩ ='
              rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩
            (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
          else (st.1 + 1, st.2))
        (0, ⊤)).2 := by rfl

theorem iterEx_zero {k : ℕ} (φ : lOring.BoundedFormula Empty (k + 0)) :
    iterEx (k := k) (m := 0) φ = φ := by rfl

theorem iterEx_succ {k m : ℕ} (φ : lOring.BoundedFormula Empty (k + (m + 1))) :
    iterEx (k := k) (m := m + 1) φ = iterEx (k := k) (m := m) φ.ex := by rfl

theorem iterAll_zero {k : ℕ} (φ : lOring.BoundedFormula Empty (k + 0)) :
    iterAll (k := k) (m := 0) φ = φ := by rfl

theorem iterAll_succ {k m : ℕ} (φ : lOring.BoundedFormula Empty (k + (m + 1))) :
    iterAll (k := k) (m := m + 1) φ = iterAll (k := k) (m := m) φ.all := by rfl

theorem iterEx0_zero (φ : lOring.BoundedFormula Empty 0) : iterEx0 φ = φ := by rfl

theorem iterEx0_succ {m : ℕ} (φ : lOring.BoundedFormula Empty (m + 1)) :
    iterEx0 φ = iterEx0 φ.ex := by rfl

theorem zariskiDenseRCFSentenceCoords_def (n : ℕ) (coords : List ℕ) (P : List QIPoly) :
    zariskiDenseRCFSentenceCoords n coords P =
      let d := coords.length
      let k₀ := 2 * n + 1
      let k₁ := k₀ + 2 * d
      let k₂ := k₁ + 2 * n
      let x₀_V := varietyFormula (k := k₀) n 0 (by omega) P
      let x₀_T := unitTorusFormula (k := k₀) 0 n (by omega)
      let eps_pos := rLtFormula (k := k₀) rZeroTerm (rVarTerm ⟨2 * n, by omega⟩)
      let z_T := unitTorusFormula (k := k₁) (2 * n + 1) d (by omega)
      let dist_lt := rLtFormula (k := k₁)
        (sumSqCoordsTerm (k := k₁) n d (by omega) coords) (rVarTerm ⟨2 * n, by omega⟩)
      let y_V := varietyFormula (k := k₂) n (2 * n + 1 + 2 * d) (by omega) P
      let y_T := unitTorusFormula (k := k₂) (2 * n + 1 + 2 * d) n (by omega)
      let y_proj := projEqFormula (k := k₂) n d (by omega) coords
      let ex_y := iterEx (k := k₁) (m := 2 * n) ((y_V ⊓ y_T) ⊓ y_proj)
      let all_z := iterAll (k := k₀) (m := 2 * d) ((z_T ⊓ dist_lt).imp ex_y)
      iterEx0 (((x₀_V ⊓ x₀_T) ⊓ eps_pos) ⊓ all_z) := by rfl

theorem zariskiDenseRCFSentence_def (n d : ℕ) (P : List QIPoly) :
    zariskiDenseRCFSentence n d P = zariskiDenseRCFSentenceCoords n (List.range d) P := by rfl

theorem powersetRange_zero : powersetRange 0 = [ [] ] := by rfl

theorem powersetRange_succ (m : ℕ) :
    powersetRange (m + 1) = powersetRange m ++ (powersetRange m).map (fun l ↦ l ++ [m]) := by rfl

theorem zariskiDenseRCFSentenceCoordFree_def (n d : ℕ) (P : List QIPoly) :
    zariskiDenseRCFSentenceCoordFree n d P =
      ((powersetRange n).filter (fun l ↦ decide (l.length = d))).foldl
        (fun σ coords ↦ σ ⊔ zariskiDenseRCFSentenceCoords n coords P) ⊥ := by rfl

theorem zariskiDenseRCFSentenceComponents_def (n : ℕ) (comps : List (List QIPoly × ℕ)) :
    zariskiDenseRCFSentenceComponents n comps =
      comps.foldl (fun σ c ↦ σ ⊓ zariskiDenseRCFSentenceCoordFree n c.2 c.1) ⊤ := by rfl

/-! #### Semantic Realization of the First-Order `RCF` Sentences in `ℝ` -/

private noncomputable def realizeCpx {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) : ℂ :=
  ⟨p.1.realize (Sum.elim Empty.elim xs), p.2.realize (Sum.elim Empty.elim xs)⟩

private def tupleAt {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ) (hoff : offset + 2 * n ≤ k) :
    Fin n → ℂ :=
  fun j ↦ ⟨xs ⟨offset + 2 * j.1, by omega⟩, xs ⟨offset + 2 * j.1 + 1, by omega⟩⟩

private lemma realizeCpx_cpxMul {k : ℕ} (xs : Fin k → ℝ)
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    realizeCpx xs (cpxMulTerm p q) = realizeCpx xs p * realizeCpx xs q := by
  apply Complex.ext
  · simp [realizeCpx, cpxMulTerm, rRealize_add, rRealize_mul, rRealize_neg, Complex.mul_re,
      sub_eq_add_neg]
  · simp [realizeCpx, cpxMulTerm, rRealize_add, rRealize_mul, Complex.mul_im]

private lemma realizeCpx_cpxPow {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) (e : ℕ) :
    realizeCpx xs (cpxPowTerm p e) = (realizeCpx xs p) ^ e := by
  induction e with
  | zero =>
    apply Complex.ext <;> simp [realizeCpx, cpxPowTerm, rRealize_one, rRealize_zero]
  | succ e ih =>
    rw [cpxPowTerm, realizeCpx_cpxMul, ih, pow_succ]

private lemma realizeCpx_monomial {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (exps : List ℕ) :
    realizeCpx xs (monomialCpxTerm n offset hoff exps) =
      evalMonomial (tupleAt xs n offset hoff) exps := by
  have haux : ∀ (l : List ℕ) (j : ℕ)
      (q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      realizeCpx xs
        (l.foldl
          (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
            (st.1 + 1,
             cpxMulTerm st.2
               (if hj : st.1 < n then
                  cpxPowTerm
                    (rVarTerm ⟨offset + 2 * st.1, by omega⟩,
                     rVarTerm ⟨offset + 2 * st.1 + 1, by omega⟩) e
                else (rOneTerm, rZeroTerm))))
          (j, q)).2 =
        (l.foldl
          (fun (st : ℕ × ℂ) e ↦
            (st.1 + 1,
             st.2 * (if hj : st.1 < n then (tupleAt xs n offset hoff ⟨st.1, hj⟩) ^ e else 1)))
          (j, realizeCpx xs q)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j q
      simp only [List.foldl_cons]
      rw [ih (j + 1)]
      congr 2
      rw [realizeCpx_cpxMul]
      congr 1
      split_ifs with hj
      · rw [realizeCpx_cpxPow]
        rfl
      · apply Complex.ext <;> simp [realizeCpx, rRealize_one, rRealize_zero]
  have hone : realizeCpx xs (rOneTerm, rZeroTerm) = 1 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_one, rRealize_zero]
  simpa [monomialCpxTerm, evalMonomial, hone] using haux exps 0 (rOneTerm, rZeroTerm)

private lemma realize_polyCleared {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (p : QIPoly) :
    let cl := polyClearedTerm n offset hoff p
    0 < cl.2.realize (Sum.elim Empty.elim xs) ∧
      realizeCpx xs cl.1 =
        ((cl.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) *
          evalQIPoly (tupleAt xs n offset hoff) p := by
  have haux : ∀ (l : QIPoly)
      (acc : (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) ×
        lOring.Term (Empty ⊕ Fin k))
      (S : ℂ),
      0 < acc.2.realize (Sum.elim Empty.elim xs) →
      realizeCpx xs acc.1 = ((acc.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * S →
      let res := l.foldl
        (fun acc m ↦
          let a := m.2.1.1; let da := m.2.1.2; let b := m.2.2.1; let db := m.2.2.2
          let dab := rMulTerm (rPosNatTerm da) (rPosNatTerm db)
          let cre := rMulTerm (rIntTerm a) (rPosNatTerm db)
          let cim := rMulTerm (rIntTerm b) (rPosNatTerm da)
          let mon := monomialCpxTerm n offset hoff m.1
          let cm := cpxMulTerm (cre, cim) mon
          ((rAddTerm (rMulTerm dab acc.1.1) (rMulTerm acc.2 cm.1),
            rAddTerm (rMulTerm dab acc.1.2) (rMulTerm acc.2 cm.2)),
           rMulTerm dab acc.2)) acc
      0 < res.2.realize (Sum.elim Empty.elim xs) ∧
        realizeCpx xs res.1 =
          ((res.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) *
            l.foldl
              (fun s m ↦ s + evalQICoeff m.2 * evalMonomial (tupleAt xs n offset hoff) m.1) S := by
    intro l
    induction l with
    | nil => intro acc S hpos heq; exact ⟨hpos, heq⟩
    | cons m ms ih =>
      intro acc S hpos heq
      simp only [List.foldl_cons]
      let da := m.2.1.2
      let db := m.2.2.2
      have hda_pos : (0 : ℝ) < ((da + 1 : ℕ) : ℝ) := by positivity
      have hdb_pos : (0 : ℝ) < ((db + 1 : ℕ) : ℝ) := by positivity
      refine ih _ _ ?_ ?_
      · simp only [rRealize_mul, rRealize_posNat]
        exact mul_pos (mul_pos hda_pos hdb_pos) hpos
      · have hcm : realizeCpx xs
            (cpxMulTerm
              (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
               rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da))
              (monomialCpxTerm n offset hoff m.1)) =
            (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) *
              (evalQICoeff m.2 * evalMonomial (tupleAt xs n offset hoff) m.1) := by
          rw [realizeCpx_cpxMul, realizeCpx_monomial]
          have hc : realizeCpx xs
              (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
               rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da)) =
              (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) * evalQICoeff m.2 := by
            have hda_ne : ((da + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero da)
            have hdb_ne : ((db + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero db)
            have hlhs : realizeCpx xs
                (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
                 rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da)) =
                (m.2.1.1 : ℂ) * ((db + 1 : ℕ) : ℂ) +
                  (m.2.2.1 : ℂ) * ((da + 1 : ℕ) : ℂ) * Complex.I := by
              apply Complex.ext <;>
                simp [realizeCpx, rRealize_mul, rRealize_int, rRealize_posNat]
            rw [hlhs, evalQICoeff]
            change _ = (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) *
              (((m.2.1.1 : ℂ) / ((da + 1 : ℕ) : ℂ)) +
                ((m.2.2.1 : ℂ) / ((db + 1 : ℕ) : ℂ)) * Complex.I)
            field_simp [hda_ne, hdb_ne]
          rw [hc, mul_assoc]
        have hlin : ∀ (u v : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))
            (c₁ c₂ : lOring.Term (Empty ⊕ Fin k)),
            realizeCpx xs
              (rAddTerm (rMulTerm c₁ u.1) (rMulTerm c₂ v.1),
               rAddTerm (rMulTerm c₁ u.2) (rMulTerm c₂ v.2)) =
              ((c₁.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * realizeCpx xs u +
                ((c₂.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * realizeCpx xs v := by
          intro u v c₁ c₂
          apply Complex.ext <;> simp [realizeCpx, rRealize_add, rRealize_mul]
        rw [hlin, heq, hcm]
        simp only [rRealize_mul, rRealize_posNat, Complex.ofReal_mul, Complex.ofReal_natCast]
        ring
  have h0_pos : (0 : ℝ) < (rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) := by
    rw [rRealize_one]; exact one_pos
  have h0_eq : realizeCpx xs (rZeroTerm, rZeroTerm) =
      (((rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * 0 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_zero]
  exact haux p ((rZeroTerm, rZeroTerm), rOneTerm) 0 h0_pos h0_eq

private lemma realize_varietyFormula {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (P : List QIPoly) :
    (varietyFormula n offset hoff P).Realize Empty.elim xs ↔
      tupleAt xs n offset hoff ∈ varietyOfQISystem n P := by
  have hsingle : ∀ p : QIPoly,
      let cl := polyClearedTerm n offset hoff p
      ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm)).Realize Empty.elim xs ↔
        evalQIPoly (tupleAt xs n offset hoff) p = 0 := fun p ↦ by
    obtain ⟨hpos, heq⟩ := realize_polyCleared xs n offset hoff p
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rRealize_zero]
    have hc0 : realizeCpx xs (polyClearedTerm n offset hoff p).1 = 0 ↔
        ((polyClearedTerm n offset hoff p).1.1.realize (Sum.elim Empty.elim xs) = 0 ∧
         (polyClearedTerm n offset hoff p).1.2.realize (Sum.elim Empty.elim xs) = 0) := by
      simp [Complex.ext_iff, realizeCpx]
    rw [← hc0, heq, mul_eq_zero]
    have hne : (((polyClearedTerm n offset hoff p).2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) ≠
        0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩
  have haux : ∀ (L : List QIPoly) (φ₀ : lOring.BoundedFormula Empty k),
      (L.foldl
        (fun φ p ↦
          let cl := polyClearedTerm n offset hoff p
          φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm))) φ₀).Realize Empty.elim xs ↔
        φ₀.Realize Empty.elim xs ∧ ∀ p ∈ L, evalQIPoly (tupleAt xs n offset hoff) p = 0 := by
    intro L
    induction L with
    | nil => intro φ₀; simp
    | cons p ps ih =>
      intro φ₀
      simp only [List.foldl_cons, ih, BoundedFormula.realize_inf, hsingle p, List.mem_cons]
      simp only [forall_eq_or_imp, and_assoc]
  simpa [varietyFormula, varietyOfQISystem] using haux P ⊤

private lemma realize_unitTorusFormula {k : ℕ} (xs : Fin k → ℝ) (offset m : ℕ)
    (hm : offset + 2 * m ≤ k) :
    (unitTorusFormula offset m hm).Realize Empty.elim xs ↔
      tupleAt xs m offset hm ∈ unitTorus m := by
  induction m with
  | zero =>
    simp [unitTorusFormula, mem_unitTorus_iff]
  | succ m ih =>
    rw [unitTorusFormula, BoundedFormula.realize_inf, ih (by omega),
      BoundedFormula.realize_bdEqual, rRealize_add, rRealize_mul, rRealize_mul, rRealize_var,
      rRealize_var, rRealize_one, mem_unitTorus_iff, mem_unitTorus_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ j
      refine Fin.lastCases ?_ (fun i ↦ hinit i) j
      rw [mem_unitCircle_iff]
      have hns : Complex.normSq (tupleAt xs (m + 1) offset hm (Fin.last m)) = 1 := by
        simpa [tupleAt, Complex.normSq_apply] using hlast
      rw [Complex.norm_def, hns, Real.sqrt_one]
    · intro hall
      refine ⟨fun i ↦ hall i.castSucc, ?_⟩
      have hn : ‖tupleAt xs (m + 1) offset hm (Fin.last m)‖ = 1 :=
        mem_unitCircle_iff.1 (hall (Fin.last m))
      have hns := Complex.normSq_eq_norm_sq (tupleAt xs (m + 1) offset hm (Fin.last m))
      rw [hn, one_pow, Complex.normSq_apply] at hns
      simpa [tupleAt] using hns

private lemma realize_sumSqCoordsTerm {k : ℕ} (xs : Fin k → ℝ) (n : ℕ) (coords : List ℕ)
    (hk : 2 * n + 1 + 2 * coords.length ≤ k) (hc : ∀ c ∈ coords, c < n) :
    (sumSqCoordsTerm n coords.length hk coords).realize (Sum.elim Empty.elim xs) =
      ∑ i : Fin coords.length,
        Complex.normSq
          (tupleAt xs coords.length (2 * n + 1) hk i -
            tupleAt xs n 0 (by omega) ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩) := by
  let d := coords.length
  let z := tupleAt xs d (2 * n + 1) hk
  let x₀ := tupleAt xs n 0 (by omega)
  have haux : ∀ (cs : List ℕ) (idx : ℕ) (hidx : idx + cs.length = d)
      (hcs : ∀ c ∈ cs, c < n) (acc : lOring.Term (Empty ⊕ Fin k)),
      (cs.foldl
        (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
          if h : st.1 < d ∧ c < n then
            let dx := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩)
              (rNegTerm (rVarTerm ⟨2 * c, by omega⟩))
            let dy := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩)
              (rNegTerm (rVarTerm ⟨2 * c + 1, by omega⟩))
            (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
          else (st.1 + 1, st.2))
        (idx, acc)).2.realize (Sum.elim Empty.elim xs) =
      acc.realize (Sum.elim Empty.elim xs) +
        ∑ j : Fin cs.length,
          Complex.normSq
            (z ⟨idx + j.1, by omega⟩ - x₀ ⟨cs[j.1], hcs _ (List.getElem_mem j.2)⟩) := by
    intro cs
    induction cs with
    | nil => intro idx _ _ acc; simp
    | cons c cs' ih =>
      intro idx hidx hcs acc
      have hlen : (c :: cs').length = cs'.length + 1 := rfl
      have hidx' : (idx + 1) + cs'.length = d := by omega
      have hc_lt : c < n := hcs c List.mem_cons_self
      have hcond : idx < d ∧ c < n := ⟨by omega, hc_lt⟩
      simp only [List.foldl_cons, dite_eq_left hcond]
      dsimp only [List.length_cons]
      rw [ih (idx + 1) hidx' (fun u hu ↦ hcs u (List.mem_cons_of_mem c hu)),
        Fin.sum_univ_succ]
      simp only [rRealize_add, rRealize_mul, rRealize_neg, rRealize_var, Fin.val_zero, add_zero,
        Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      have hns : (xs ⟨2 * n + 1 + 2 * idx, by omega⟩ + -xs ⟨2 * c, by omega⟩) *
            (xs ⟨2 * n + 1 + 2 * idx, by omega⟩ + -xs ⟨2 * c, by omega⟩) +
          (xs ⟨2 * n + 1 + 2 * idx + 1, by omega⟩ + -xs ⟨2 * c + 1, by omega⟩) *
            (xs ⟨2 * n + 1 + 2 * idx + 1, by omega⟩ + -xs ⟨2 * c + 1, by omega⟩) =
          Complex.normSq (z ⟨idx, by omega⟩ - x₀ ⟨c, hc_lt⟩) := by
        simp [z, x₀, tupleAt, Complex.normSq_apply, sub_eq_add_neg]
      rw [hns, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx_j : (⟨idx + 1 + j.1, by omega⟩ : Fin d) = ⟨idx + (j.1 + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [hidx_j]
  have h0 := haux coords 0 (Nat.zero_add d) hc rZeroTerm
  simpa [sumSqCoordsTerm, rRealize_zero, z, x₀] using h0

private lemma realize_projEqFormula {k : ℕ} (xs : Fin k → ℝ) (n : ℕ) (coords : List ℕ)
    (hk : 2 * n + 1 + 2 * coords.length + 2 * n ≤ k) (hc : ∀ c ∈ coords, c < n) :
    (projEqFormula n coords.length hk coords).Realize Empty.elim xs ↔
      ∀ i : Fin coords.length,
        tupleAt xs n (2 * n + 1 + 2 * coords.length) hk
          ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩ =
          tupleAt xs coords.length (2 * n + 1) (by omega) i := by
  let d := coords.length
  let y := tupleAt xs n (2 * n + 1 + 2 * d) hk
  let z := tupleAt xs d (2 * n + 1) (by omega)
  have haux : ∀ (cs : List ℕ) (idx : ℕ) (hidx : idx + cs.length = d)
      (hcs : ∀ c ∈ cs, c < n) (φ₀ : lOring.BoundedFormula Empty k),
      (cs.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
          if h : st.1 < d ∧ c < n then
            let eqRe := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c, by omega⟩ ='
              rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩
            let eqIm := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c + 1, by omega⟩ ='
              rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩
            (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
          else (st.1 + 1, st.2))
        (idx, φ₀)).2.Realize Empty.elim xs ↔
      φ₀.Realize Empty.elim xs ∧
        ∀ j : Fin cs.length,
          y ⟨cs[j.1], hcs _ (List.getElem_mem j.2)⟩ = z ⟨idx + j.1, by omega⟩ := by
    intro cs
    induction cs with
    | nil => intro idx _ _ φ₀; simp
    | cons c cs' ih =>
      intro idx hidx hcs φ₀
      have hlen : (c :: cs').length = cs'.length + 1 := rfl
      have hidx' : (idx + 1) + cs'.length = d := by omega
      have hc_lt : c < n := hcs c List.mem_cons_self
      have hcond : idx < d ∧ c < n := ⟨by omega, hc_lt⟩
      simp only [List.foldl_cons, dite_eq_left hcond, ih (idx + 1) hidx'
        (fun u hu ↦ hcs u (List.mem_cons_of_mem c hu)),
        BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rRealize_var]
      have hhead : (xs ⟨2 * n + 1 + 2 * d + 2 * c, by omega⟩ =
            xs ⟨2 * n + 1 + 2 * idx, by omega⟩ ∧
          xs ⟨2 * n + 1 + 2 * d + 2 * c + 1, by omega⟩ =
            xs ⟨2 * n + 1 + 2 * idx + 1, by omega⟩) ↔
          y ⟨c, hc_lt⟩ = z ⟨idx, by omega⟩ := by
        simp [y, z, tupleAt, Complex.ext_iff]
      rw [hhead]
      constructor
      · rintro ⟨⟨hφ, h0⟩, hrest⟩
        refine ⟨hφ, fun j ↦ Fin.cases h0 (fun i ↦ ?_) j⟩
        have hi := hrest i
        have hidx_i : (⟨idx + 1 + i.1, by omega⟩ : Fin d) = ⟨idx + (i.1 + 1), by omega⟩ := by
          ext; dsimp; omega
        simpa [hidx_i] using hi
      · rintro ⟨hφ, hall⟩
        refine ⟨⟨hφ, hall 0⟩, fun i ↦ ?_⟩
        have hi := hall i.succ
        have hidx_i : (⟨idx + 1 + i.1, by omega⟩ : Fin d) = ⟨idx + (i.1 + 1), by omega⟩ := by
          ext; dsimp; omega
        simpa [hidx_i] using hi
  simpa [projEqFormula, y, z] using haux coords 0 (Nat.zero_add d) hc ⊤

private def finAppend {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ}, (Fin m → α) → (Fin (k + m) → α)
  | 0, _ => xs
  | m + 1, ys => Fin.snoc (finAppend xs (Fin.init ys)) (ys (Fin.last m))

private lemma finAppend_left {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ} (ys : Fin m → α) (i : Fin k), finAppend xs ys ⟨i.1, by omega⟩ = xs i
  | 0, _, _ => rfl
  | m + 1, ys, i => by
    have heq : (⟨i.1, by omega⟩ : Fin (k + m + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
    rw [finAppend, heq, Fin.snoc_castSucc]
    exact finAppend_left xs (Fin.init ys) i

private lemma finAppend_right {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ} (ys : Fin m → α) (j : Fin m), finAppend xs ys ⟨k + j.1, by omega⟩ = ys j
  | 0, _, j => j.elim0
  | m + 1, ys, j => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hl : (⟨k + (Fin.last m).1, by omega⟩ : Fin (k + (m + 1))) = Fin.last (k + m) :=
        Fin.ext (by simp)
      rw [finAppend, hl]
      exact Fin.snoc_last (α := fun _ ↦ α) _ _
    · have hc : (⟨k + i.castSucc.1, by omega⟩ : Fin (k + (m + 1))) =
          Fin.castSucc ⟨k + i.1, by have := i.2; change _ < k + m; omega⟩ := Fin.ext (by simp)
      rw [finAppend, hc]
      exact (Fin.snoc_castSucc (α := fun _ ↦ α) _ _ _).trans (finAppend_right xs (Fin.init ys) i)

private lemma realize_iterEx_iff {k : ℕ} (xs : Fin k → ℝ) :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      (iterEx (k := k) (m := m) φ).Realize Empty.elim xs ↔
        ∃ ys : Fin m → ℝ, φ.Realize Empty.elim (finAppend xs ys)
  | 0, φ => ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m + 1, φ => by
    rw [iterEx, realize_iterEx_iff xs φ.ex]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys₀, a, h⟩
      refine ⟨Fin.snoc ys₀ a, ?_⟩
      simpa [finAppend, Fin.init_snoc, Fin.snoc_last] using h
    · rintro ⟨ys, h⟩
      exact ⟨Fin.init ys, ys (Fin.last m), h⟩

private lemma realize_iterAll_iff {k : ℕ} (xs : Fin k → ℝ) :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      (iterAll (k := k) (m := m) φ).Realize Empty.elim xs ↔
        ∀ ys : Fin m → ℝ, φ.Realize Empty.elim (finAppend xs ys)
  | 0, φ => ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | m + 1, φ => by
    rw [iterAll, realize_iterAll_iff xs φ.all]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hall ys
      exact hall (Fin.init ys) (ys (Fin.last m))
    · intro hall ys₀ a
      have h := hall (Fin.snoc ys₀ a)
      simpa [finAppend, Fin.init_snoc, Fin.snoc_last] using h

private lemma realize_iterEx0_iff :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty m),
      (ℝ ⊨ iterEx0 φ) ↔ ∃ xs : Fin m → ℝ, φ.Realize Empty.elim xs
  | 0, φ => by
    dsimp only [iterEx0, Sentence.Realize, Formula.Realize]
    exact ⟨fun h ↦ ⟨Fin.elim0, by convert h⟩, fun ⟨_, h⟩ ↦ by convert h⟩
  | m + 1, φ => by
    rw [iterEx0, realize_iterEx0_iff φ.ex]
    simp only [BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, a, h⟩ ↦ ⟨Fin.snoc xs a, h⟩,
      fun ⟨ys, h⟩ ↦ ⟨Fin.init ys, ys (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

private def cpxToRealVec {m : ℕ} (z : Fin m → ℂ) (r : Fin (2 * m)) : ℝ :=
  if r.1 % 2 = 0 then (z ⟨r.1 / 2, by omega⟩).re else (z ⟨r.1 / 2, by omega⟩).im

private lemma tupleAt_cpxToRealVec {m : ℕ} (z : Fin m → ℂ) :
    tupleAt (cpxToRealVec z) m 0 (by omega) = z := by
  ext j
  have h0 : (2 * j.1) % 2 = 0 := by omega
  have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
  have hd0 : (2 * j.1) / 2 = j.1 := by omega
  have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
  apply Complex.ext
  · simp [tupleAt, cpxToRealVec, h0, hd0]
  · simp [tupleAt, cpxToRealVec, h1, hd1]

/-- Semantic equivalence of `zariskiDenseRCFSentenceCoords` in `ℝ`: for any coordinate list `coords`
with `∀ c ∈ coords, c < n`, `ℝ ⊨ zariskiDenseRCFSentenceCoords n coords P` holds iff
`localTorusDensitySumSqCond` holds along `i ↦ ⟨coords[i], ...⟩`. -/
theorem real_realize_zariskiDenseRCFSentenceCoords_iff (n : ℕ) (coords : List ℕ)
    (hc : ∀ c ∈ coords, c < n) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    (ℝ ⊨ zariskiDenseRCFSentenceCoords n coords P) ↔
      localTorusDensitySumSqCond
        (fun i : Fin coords.length ↦ ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩)
        (varietyOfQISystem n P) := by
  intro _ _
  let d := coords.length
  let κ : Fin d → Fin n := fun i ↦ ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩
  rw [zariskiDenseRCFSentenceCoords, realize_iterEx0_iff, localTorusDensitySumSqCond_def]
  constructor
  · rintro ⟨xs₀, hxs₀⟩
    simp only [BoundedFormula.realize_inf] at hxs₀
    obtain ⟨⟨⟨hx₀V_raw, hx₀T_raw⟩, heps_raw⟩, hall_z_raw⟩ := hxs₀
    let x₀ : Fin n → ℂ := tupleAt xs₀ n 0 (by omega)
    let ε : ℝ := xs₀ ⟨2 * n, by omega⟩
    have hx₀V : x₀ ∈ varietyOfQISystem n P :=
      (realize_varietyFormula xs₀ n 0 (by omega) P).1 hx₀V_raw
    have hx₀T : x₀ ∈ unitTorus n := (realize_unitTorusFormula xs₀ 0 n (by omega)).1 hx₀T_raw
    have hε : 0 < ε := by
      have h := (rRealize_lt xs₀ rZeroTerm (rVarTerm ⟨2 * n, by omega⟩)).1 heps_raw
      simpa [rRealize_zero, rRealize_var, ε] using h
    refine ⟨x₀, ⟨hx₀V, hx₀T⟩, ε, hε, fun z hzT hsum ↦ ?_⟩
    let zs : Fin (2 * d) → ℝ := cpxToRealVec z
    let xs₁ := finAppend xs₀ zs
    have htuple_z : tupleAt xs₁ d (2 * n + 1) (by omega) = z := by
      have heq : tupleAt xs₁ d (2 * n + 1) (by omega) = tupleAt zs d 0 (by omega) := by
        ext i
        apply Complex.ext
        · simpa [tupleAt, xs₁] using finAppend_right xs₀ zs ⟨2 * i.1, by omega⟩
        · simpa [tupleAt, xs₁, add_assoc] using finAppend_right xs₀ zs ⟨2 * i.1 + 1, by omega⟩
      rw [heq, tupleAt_cpxToRealVec]
    have htuple_x₀₁ : tupleAt xs₁ n 0 (by omega) = x₀ := by
      ext j
      apply Complex.ext
      · simpa [tupleAt, xs₁, x₀] using finAppend_left xs₀ zs ⟨2 * j.1, by omega⟩
      · simpa [tupleAt, xs₁, x₀] using finAppend_left xs₀ zs ⟨2 * j.1 + 1, by omega⟩
    have heps₁ : xs₁ ⟨2 * n, by omega⟩ = ε := finAppend_left xs₀ zs ⟨2 * n, by omega⟩
    have hz_step := (realize_iterAll_iff xs₀ _).1 hall_z_raw zs
    rw [BoundedFormula.realize_imp] at hz_step
    have hz_ant : (unitTorusFormula (2 * n + 1) d (by omega) ⊓
        rLtFormula (sumSqCoordsTerm n d (by omega) coords)
          (rVarTerm ⟨2 * n, by omega⟩)).Realize Empty.elim xs₁ := by
      rw [BoundedFormula.realize_inf, realize_unitTorusFormula, rRealize_lt,
        realize_sumSqCoordsTerm xs₁ n coords (by omega) hc, rRealize_var]
      rw [htuple_z, htuple_x₀₁, heps₁]
      exact ⟨hzT, hsum⟩
    obtain ⟨ys, hys⟩ := (realize_iterEx_iff xs₁ _).1 (hz_step hz_ant)
    let xs₂ := finAppend xs₁ ys
    simp only [BoundedFormula.realize_inf] at hys
    obtain ⟨⟨hyV_raw, hyT_raw⟩, hyproj_raw⟩ := hys
    let y : Fin n → ℂ := tupleAt xs₂ n (2 * n + 1 + 2 * d) (by omega)
    have hyV : y ∈ varietyOfQISystem n P :=
      (realize_varietyFormula xs₂ n (2 * n + 1 + 2 * d) (by omega) P).1 hyV_raw
    have hyT : y ∈ unitTorus n :=
      (realize_unitTorusFormula xs₂ (2 * n + 1 + 2 * d) n (by omega)).1 hyT_raw
    have htuple_z₂ : tupleAt xs₂ d (2 * n + 1) (by omega) = z := by
      rw [← htuple_z]
      ext i
      apply Complex.ext
      · simpa [tupleAt, xs₂] using finAppend_left xs₁ ys ⟨2 * n + 1 + 2 * i.1, by omega⟩
      · simpa [tupleAt, xs₂] using finAppend_left xs₁ ys ⟨2 * n + 1 + 2 * i.1 + 1, by omega⟩
    have hproj := (realize_projEqFormula xs₂ n coords (by omega) hc).1 hyproj_raw
    refine ⟨y, ⟨hyV, hyT⟩, funext fun i ↦ ?_⟩
    rw [coordProj_apply]
    dsimp only [y, d, κ] at htuple_z₂ ⊢
    rw [← htuple_z₂]
    exact hproj i
  · rintro ⟨x₀, ⟨hx₀V, hx₀T⟩, ε, hε, hlift⟩
    let xs₀ : Fin (2 * n + 1) → ℝ := Fin.snoc (cpxToRealVec x₀) ε
    have htuple_x₀ : tupleAt xs₀ n 0 (by omega) = x₀ := by
      have heq : tupleAt xs₀ n 0 (by omega) = tupleAt (cpxToRealVec x₀) n 0 (by omega) := by
        ext j
        apply Complex.ext
        · have hc0 : (⟨0 + 2 * j.1, by omega⟩ : Fin (2 * n + 1)) =
            Fin.castSucc ⟨0 + 2 * j.1, by omega⟩ := rfl
          dsimp only [tupleAt, xs₀]
          rw [hc0, Fin.snoc_castSucc]
        · have hc1 : (⟨0 + 2 * j.1 + 1, by omega⟩ : Fin (2 * n + 1)) =
            Fin.castSucc ⟨0 + 2 * j.1 + 1, by omega⟩ := rfl
          dsimp only [tupleAt, xs₀]
          rw [hc1, Fin.snoc_castSucc]
      rw [heq, tupleAt_cpxToRealVec]
    have heps₀ : xs₀ ⟨2 * n, by omega⟩ = ε := by
      have hl : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := rfl
      dsimp only [xs₀]
      rw [hl, Fin.snoc_last]
    refine ⟨xs₀, ?_⟩
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨⟨(realize_varietyFormula xs₀ n 0 (by omega) P).2 (htuple_x₀.symm ▸ hx₀V),
        (realize_unitTorusFormula xs₀ 0 n (by omega)).2 (htuple_x₀.symm ▸ hx₀T)⟩, ?_⟩, ?_⟩
    · rw [rRealize_lt, rRealize_zero, rRealize_var, heps₀]
      exact hε
    · rw [realize_iterAll_iff]
      intro zs
      let xs₁ := finAppend xs₀ zs
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_unitTorusFormula,
        rRealize_lt, realize_sumSqCoordsTerm xs₁ n coords (by omega) hc, rRealize_var]
      rintro ⟨hzT, hsum⟩
      have htuple_x₀₁ : tupleAt xs₁ n 0 (by omega) = x₀ := by
        rw [← htuple_x₀]
        ext j
        apply Complex.ext
        · simpa [tupleAt, xs₁] using finAppend_left xs₀ zs ⟨2 * j.1, by omega⟩
        · simpa [tupleAt, xs₁] using finAppend_left xs₀ zs ⟨2 * j.1 + 1, by omega⟩
      have heps₁ : finAppend xs₀ zs ⟨2 * n, by omega⟩ = ε := by
        rw [← heps₀]
        exact finAppend_left xs₀ zs ⟨2 * n, by omega⟩
      rw [htuple_x₀₁, heps₁] at hsum
      let z := tupleAt xs₁ d (2 * n + 1) (by omega)
      obtain ⟨y, ⟨hyV, hyT⟩, hyz⟩ := hlift z hzT hsum
      rw [realize_iterEx_iff]
      let ys : Fin (2 * n) → ℝ := cpxToRealVec y
      let xs₂ := finAppend xs₁ ys
      have htuple_y : tupleAt xs₂ n (2 * n + 1 + 2 * d) (by omega) = y := by
        have heq : tupleAt xs₂ n (2 * n + 1 + 2 * d) (by omega) = tupleAt ys n 0 (by omega) := by
          ext j
          apply Complex.ext
          · simpa [tupleAt, xs₂] using finAppend_right xs₁ ys ⟨2 * j.1, by omega⟩
          · simpa [tupleAt, xs₂, add_assoc] using finAppend_right xs₁ ys ⟨2 * j.1 + 1, by omega⟩
        rw [heq, tupleAt_cpxToRealVec]
      have htuple_z₂ : tupleAt xs₂ d (2 * n + 1) (by omega) = z := by
        ext i
        apply Complex.ext
        · simpa [tupleAt, xs₂, z] using finAppend_left xs₁ ys ⟨2 * n + 1 + 2 * i.1, by omega⟩
        · simpa [tupleAt, xs₂, z] using finAppend_left xs₁ ys ⟨2 * n + 1 + 2 * i.1 + 1, by omega⟩
      refine ⟨ys, ?_⟩
      simp only [BoundedFormula.realize_inf]
      refine ⟨⟨(realize_varietyFormula xs₂ n (2 * n + 1 + 2 * d) (by omega) P).2
          (htuple_y.symm ▸ hyV),
        (realize_unitTorusFormula xs₂ (2 * n + 1 + 2 * d) n (by omega)).2
          (htuple_y.symm ▸ hyT)⟩, ?_⟩
      rw [realize_projEqFormula xs₂ n coords (by omega) hc, htuple_y, htuple_z₂]
      intro i
      simpa [coordProj_apply, κ] using congrFun hyz i

private lemma localTorusDensitySumSqCond_of_equiv {n d₁ d₂ : ℕ} {V : Set (Fin n → ℂ)}
    {κ₁ : Fin d₁ → Fin n} {κ₂ : Fin d₂ → Fin n} (e : Fin d₁ ≃ Fin d₂)
    (he : ∀ i, κ₂ (e i) = κ₁ i) (h1_cond : localTorusDensitySumSqCond κ₁ V) :
    localTorusDensitySumSqCond κ₂ V := by
  rw [localTorusDensitySumSqCond_def] at h1_cond ⊢
  obtain ⟨x₀, hx₀, ε, hε, h⟩ := h1_cond
  refine ⟨x₀, hx₀, ε, hε, fun z hz hsum ↦ ?_⟩
  have hsum' : (∑ i : Fin d₁, Complex.normSq (z (e i) - x₀ (κ₁ i))) < ε := by
    have h1 : (∑ i : Fin d₁, Complex.normSq (z (e i) - x₀ (κ₂ (e i)))) =
        ∑ j : Fin d₂, Complex.normSq (z j - x₀ (κ₂ j)) :=
      e.sum_comp (fun j : Fin d₂ ↦ Complex.normSq (z j - x₀ (κ₂ j)))
    simpa [he] using h1.trans_lt hsum
  obtain ⟨y, hy, hyz⟩ := h (z ∘ e)
    (mem_unitTorus_iff.2 fun i ↦ (mem_unitTorus_iff.1 hz) (e i)) hsum'
  refine ⟨y, hy, funext fun j ↦ ?_⟩
  have hj := congrFun hyz (e.symm j)
  simpa [coordProj_apply, ← he] using hj

private lemma localTorusDensitySumSqCond_congr_equiv {n d₁ d₂ : ℕ} {V : Set (Fin n → ℂ)}
    {κ₁ : Fin d₁ → Fin n} {κ₂ : Fin d₂ → Fin n} (e : Fin d₁ ≃ Fin d₂)
    (he : ∀ i, κ₂ (e i) = κ₁ i) :
    localTorusDensitySumSqCond κ₁ V ↔ localTorusDensitySumSqCond κ₂ V :=
  ⟨localTorusDensitySumSqCond_of_equiv e he,
   localTorusDensitySumSqCond_of_equiv e.symm fun j ↦ by rw [← he (e.symm j), e.apply_symm_apply]⟩

/-- Exact `ℝ`-satisfaction equivalence for `zariskiDenseRCFSentence` (`tori.tex:549`, formula
`(3.1)` on the first `d` coordinates). -/
theorem real_realize_zariskiDenseRCFSentence_iff {n d : ℕ} (hd : d ≤ n) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    (ℝ ⊨ zariskiDenseRCFSentence n d P) ↔
      localTorusDensityCond hd (varietyOfQISystem n P) := by
  intro _ _
  have hc : ∀ c ∈ List.range d, c < n := fun c hmem ↦ lt_of_lt_of_le (List.mem_range.1 hmem) hd
  have hcoords : (ℝ ⊨ zariskiDenseRCFSentenceCoords n (List.range d) P) ↔ _ :=
    real_realize_zariskiDenseRCFSentenceCoords_iff n (List.range d) hc P
  rw [zariskiDenseRCFSentence, hcoords, localTorusDensityCond_iff_sumSq hd]
  let e : Fin (List.range d).length ≃ Fin d := finCongr List.length_range
  exact localTorusDensitySumSqCond_congr_equiv e (fun i ↦ by ext; simp [e])

private lemma powersetRange_nodup_and_lt :
    ∀ (m : ℕ) (l : List ℕ), l ∈ powersetRange m → l.Nodup ∧ ∀ c ∈ l, c < m
  | 0, l, hl => by
    simp only [powersetRange, List.mem_singleton] at hl
    subst hl
    exact ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | m + 1, l, hl => by
    simp only [powersetRange, List.mem_append, List.mem_map] at hl
    rcases hl with hl0 | ⟨l', hl', rfl⟩
    · obtain ⟨hnd, hlt⟩ := powersetRange_nodup_and_lt m l hl0
      exact ⟨hnd, fun c hc ↦ lt_trans (hlt c hc) (Nat.lt_succ_self m)⟩
    · obtain ⟨hnd, hlt⟩ := powersetRange_nodup_and_lt m l' hl'
      refine ⟨List.Nodup.append hnd (List.nodup_singleton m) ?_, fun c hc ↦ ?_⟩
      · intro a ha hmem
        rw [List.mem_singleton] at hmem
        subst hmem
        exact Nat.lt_irrefl a (hlt a ha)
      · rcases List.mem_append.1 hc with hc' | hcm
        · exact lt_trans (hlt c hc') (Nat.lt_succ_self m)
        · rw [List.mem_singleton.1 hcm]
          exact Nat.lt_succ_self m

private lemma exists_mem_powersetRange :
    ∀ (m : ℕ) (t : Finset ℕ), (∀ c ∈ t, c < m) →
      ∃ l ∈ powersetRange m, l.toFinset = t
  | 0, t, ht => by
    have hem : t = ∅ := Finset.eq_empty_of_forall_notMem fun c hc ↦ Nat.not_lt_zero c (ht c hc)
    subst hem
    exact ⟨[], List.mem_singleton_self [], rfl⟩
  | m + 1, t, ht => by
    have ht' : ∀ c ∈ t.erase m, c < m := fun c hc ↦ by
      obtain ⟨hneq, hct⟩ := Finset.mem_erase.1 hc
      have hlt := ht c hct
      omega
    obtain ⟨l', hl', hfin⟩ := exists_mem_powersetRange m (t.erase m) ht'
    by_cases hm : m ∈ t
    · refine ⟨l' ++ [m], List.mem_append_right _ (List.mem_map.2 ⟨l', hl', rfl⟩), ?_⟩
      have hs : ([m] : List ℕ).toFinset = {m} := by simp
      rw [List.toFinset_append, hfin, hs, Finset.union_comm, Finset.singleton_union,
        Finset.insert_erase hm]
    · refine ⟨l', List.mem_append_left _ hl', ?_⟩
      rw [hfin, Finset.erase_eq_of_notMem hm]

/-- Coordinate-free `ℝ`-satisfaction equivalence: for any irreducible `ℚ(i)`-variety
`V = varietyOfQISystem n P` of complex dimension `d`, `ℝ ⊨ zariskiDenseRCFSentenceCoordFree n d P`
holds if and only if `V ∩ 𝕊₁^n` is Zariski dense in `V`. -/
theorem real_realize_zariskiDenseRCFSentenceCoordFree_iff {n d : ℕ} {P : List QIPoly}
    (hV_irr : IsIrreducibleVariety (varietyOfQISystem n P))
    (hV_dim : complexDim (varietyOfQISystem n P) = (d : WithBot ℕ∞)) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    (ℝ ⊨ zariskiDenseRCFSentenceCoordFree n d P) ↔
      ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P) := by
  intro _ _
  let V := varietyOfQISystem n P
  have hV_cl : IsAlgebraicVariety V := isAlgebraicVariety_varietyOfQISystem n P
  have hfold_or : ∀ (L : List (List ℕ)) (σ₀ : lOring.Sentence),
      (ℝ ⊨ L.foldl (fun σ coords ↦ σ ⊔ zariskiDenseRCFSentenceCoords n coords P) σ₀) ↔
        (ℝ ⊨ σ₀) ∨ ∃ coords ∈ L, ℝ ⊨ zariskiDenseRCFSentenceCoords n coords P := by
    intro L
    induction L with
    | nil => intro σ₀; simp
    | cons c cs ih =>
      intro σ₀
      simp only [List.foldl_cons, ih, List.mem_cons]
      have hsup : (ℝ ⊨ (σ₀ ⊔ zariskiDenseRCFSentenceCoords n c P : lOring.Sentence)) ↔
          (ℝ ⊨ σ₀) ∨ (ℝ ⊨ zariskiDenseRCFSentenceCoords n c P) := by
        simp [Sentence.Realize, Formula.Realize]
      rw [hsup]
      simp only [exists_eq_or_imp, or_assoc]
  have hbot : ¬ (ℝ ⊨ (⊥ : lOring.Sentence)) := by simp [Sentence.Realize, Formula.Realize]
  rw [zariskiDenseRCFSentenceCoordFree, hfold_or, or_iff_right hbot,
    proposition_3_5_coordFree hV_cl hV_irr hV_dim]
  constructor
  · rintro ⟨coords, hmem, hsat⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨hmem_pow, hlen⟩ := hmem
    obtain ⟨hnd, hc⟩ := powersetRange_nodup_and_lt n coords hmem_pow
    have hcoords : (ℝ ⊨ zariskiDenseRCFSentenceCoords n coords P) ↔ _ :=
      real_realize_zariskiDenseRCFSentenceCoords_iff n coords hc P
    have hloc := hcoords.1 hsat
    let κ' : Fin coords.length ↪ Fin n :=
      ⟨fun i ↦ ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩, fun i₁ i₂ heq ↦ by
        have hv : coords[i₁.1] = coords[i₂.1] := congrArg Fin.val heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hv)⟩
    let e : Fin coords.length ≃ Fin d := finCongr hlen
    let κ : Fin d ↪ Fin n := ⟨fun j ↦ κ' (e.symm j), κ'.injective.comp e.symm.injective⟩
    exact ⟨κ, (localTorusDensitySumSqCond_congr_equiv e
      (fun i ↦ by simp only [κ, e]; rfl)).1 hloc⟩
  · rintro ⟨κ, hloc⟩
    classical
    let t : Finset ℕ := (Finset.univ.image κ).image Fin.val
    have ht_lt : ∀ c ∈ t, c < n := by
      intro c hc
      simp only [t, Finset.mem_image] at hc
      obtain ⟨j, _, rfl⟩ := hc
      exact j.2
    obtain ⟨coords, hmem_pow, htoFin⟩ := exists_mem_powersetRange n t ht_lt
    obtain ⟨hnd, hc⟩ := powersetRange_nodup_and_lt n coords hmem_pow
    have hlen : coords.length = d := by
      rw [← List.toFinset_card_of_nodup hnd, htoFin,
        Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_image_of_injective _ κ.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨coords, List.mem_filter.2 ⟨hmem_pow, decide_eq_true hlen⟩, ?_⟩
    have hcoords : (ℝ ⊨ zariskiDenseRCFSentenceCoords n coords P) ↔ _ :=
      real_realize_zariskiDenseRCFSentenceCoords_iff n coords hc P
    rw [hcoords]
    let κ' : Fin coords.length ↪ Fin n :=
      ⟨fun i ↦ ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩, fun i₁ i₂ heq ↦ by
        have hv : coords[i₁.1] = coords[i₂.1] := congrArg Fin.val heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hv)⟩
    have hrange : Set.range κ' = Set.range κ := by
      ext j
      simp only [Set.mem_range, κ']
      constructor
      · rintro ⟨i, hi⟩
        have hmem_t : j.1 ∈ t := by
          rw [← htoFin, List.mem_toFinset, ← hi]
          exact List.getElem_mem i.2
        simp only [t, Finset.mem_image, Finset.mem_univ, true_and] at hmem_t
        obtain ⟨u, ⟨idx, rfl⟩, hval⟩ := hmem_t
        exact ⟨idx, Fin.ext hval⟩
      · rintro ⟨idx, rfl⟩
        have hmem_c : (κ idx).1 ∈ coords := by
          rw [← List.mem_toFinset, htoFin]
          exact Finset.mem_image_of_mem Fin.val (Finset.mem_image_of_mem κ (Finset.mem_univ idx))
        obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.1 hmem_c
        exact ⟨⟨i, hi_lt⟩, Fin.ext hi⟩
    let eRange : {x // x ∈ Set.range κ} ≃ {x // x ∈ Set.range κ'} :=
      { toFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e : Fin d ≃ Fin coords.length :=
      (Equiv.ofInjective κ κ.injective).trans
        (eRange.trans (Equiv.ofInjective κ' κ'.injective).symm)
    have he : ∀ j : Fin d, κ' (e j) = κ j := fun j ↦ by
      have h1 : (⟨κ' (e j), Set.mem_range_self (e j)⟩ : {x // x ∈ Set.range κ'}) =
          Equiv.ofInjective κ' κ'.injective (e j) := rfl
      have h2 := congrArg Subtype.val h1
      simpa [e, eRange] using h2
    exact (localTorusDensitySumSqCond_congr_equiv e he).1 hloc

/-- Component-wise `ℝ`-satisfaction equivalence for reducible `ℚ(i)`-varieties presented by a list
`comps : List (List QIPoly × ℕ)` of irredundant irreducible components `(P_s, d_s)`. -/
theorem real_realize_zariskiDenseRCFSentenceComponents_iff {n : ℕ} {V : Set (Fin n → ℂ)}
    {comps : List (List QIPoly × ℕ)}
    (h_irred : ∀ c ∈ comps, IsIrreducibleVariety (varietyOfQISystem n c.1))
    (h_dim : ∀ c ∈ comps, complexDim (varietyOfQISystem n c.1) = (c.2 : WithBot ℕ∞))
    (h_anti : IsAntichain (· ⊆ ·) {W | ∃ c ∈ comps, varietyOfQISystem n c.1 = W})
    (hV_eq : V = ⋃ c ∈ comps, varietyOfQISystem n c.1) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    (ℝ ⊨ zariskiDenseRCFSentenceComponents n comps) ↔
      ZariskiDenseIn (V ∩ unitTorus n) V := by
  intro _ _
  have hfold_and : ∀ (L : List (List QIPoly × ℕ)) (σ₀ : lOring.Sentence),
      (ℝ ⊨ L.foldl (fun σ c ↦ σ ⊓ zariskiDenseRCFSentenceCoordFree n c.2 c.1) σ₀) ↔
        (ℝ ⊨ σ₀) ∧ ∀ c ∈ L, ℝ ⊨ zariskiDenseRCFSentenceCoordFree n c.2 c.1 := by
    intro L
    induction L with
    | nil => intro σ₀; simp
    | cons c cs ih =>
      intro σ₀
      simp only [List.foldl_cons, ih, List.mem_cons]
      have hinf : (ℝ ⊨ (σ₀ ⊓ zariskiDenseRCFSentenceCoordFree n c.2 c.1 : lOring.Sentence)) ↔
          (ℝ ⊨ σ₀) ∧ (ℝ ⊨ zariskiDenseRCFSentenceCoordFree n c.2 c.1) := by
        simp [Sentence.Realize, Formula.Realize]
      rw [hinf]
      simp only [forall_eq_or_imp, and_assoc]
  have htop : ℝ ⊨ (⊤ : lOring.Sentence) := by simp [Sentence.Realize, Formula.Realize]
  rw [zariskiDenseRCFSentenceComponents, hfold_and, and_iff_right htop]
  let S : Set (Set (Fin n → ℂ)) := {W | ∃ c ∈ comps, varietyOfQISystem n c.1 = W}
  have hSf : S.Finite := by
    classical
    refine ((comps.map fun c ↦ varietyOfQISystem n c.1).toFinset.finite_toSet).subset ?_
    rintro W ⟨c, hc, rfl⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨c, hc, rfl⟩
  have hSc : ∀ W ∈ S, IsAlgebraicVariety W := by
    rintro _ ⟨c, _, rfl⟩
    exact isAlgebraicVariety_varietyOfQISystem n c.1
  have hSi : ∀ W ∈ S, IsIrreducibleVariety W := by
    rintro _ ⟨c, hc, rfl⟩
    exact h_irred c hc
  have hV_sUnion : V = ⋃₀ S := by
    rw [hV_eq]
    ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨varietyOfQISystem n c.1, ⟨c, hc, rfl⟩, hx⟩,
      fun ⟨_, ⟨c, hc, rfl⟩, hx⟩ ↦ ⟨c, hc, hx⟩⟩
  constructor
  · intro hall
    rw [zariskiDenseIn_def]
    refine ⟨Set.inter_subset_left, fun x hxV ↦ ?_⟩
    rw [hV_eq, Set.mem_iUnion₂] at hxV
    obtain ⟨c, hc, hxc⟩ := hxV
    have hcf : (ℝ ⊨ zariskiDenseRCFSentenceCoordFree n c.2 c.1) ↔ _ :=
      real_realize_zariskiDenseRCFSentenceCoordFree_iff (h_irred c hc) (h_dim c hc)
    have hzd_c := hcf.1 (hall c hc)
    have hsub : varietyOfQISystem n c.1 ∩ unitTorus n ⊆ V ∩ unitTorus n :=
      Set.inter_subset_inter_left _ (fun z hz ↦ hV_eq ▸ Set.mem_iUnion₂.2 ⟨c, hc, hz⟩)
    exact (MvPolynomial.zariskiClosure ℂ).monotone hsub
      ((zariskiDenseIn_def _ _ ▸ hzd_c).2 hxc)
  · intro hzd c hc
    have hW_mem : varietyOfQISystem n c.1 ∈ S := ⟨c, hc, rfl⟩
    have hzd_c := zariskiDenseIn_components_of_antichain hSf hSc hSi h_anti hV_sUnion hzd
      (varietyOfQISystem n c.1) hW_mem
    have hcf : (ℝ ⊨ zariskiDenseRCFSentenceCoordFree n c.2 c.1) ↔ _ :=
      real_realize_zariskiDenseRCFSentenceCoordFree_iff (h_irred c hc) (h_dim c hc)
    exact hcf.2 hzd_c


end EffectiveRCFDecision

end Papers.arxiv_2409_12867

end
