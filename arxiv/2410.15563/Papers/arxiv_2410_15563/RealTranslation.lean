module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.MonotoneSolovay
public import Papers.arxiv_2410_15563.Monotonization
public import Papers.arxiv_2410_15563.PiecewiseLinear
public import Papers.arxiv_2410_15563.QTranslation
public import Papers.arxiv_2410_15563.RDefs
public import Papers.arxiv_2410_15563.Type2Helpers

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Left-Limit Convergence and Left-c.e. Equivalence for $\mathbb{R}$-Translation Functions

This module formalizes the remaining results of Section 1.4 of Ivan Titov's preprint
*Variants of Solovay reducibility* (`arXiv:2410.15563v3`) under standard Lean axioms, building on
`Monotonization.lean`:

- **Left-limit convergence**: `monotoneRTranslation_tendsto_of_tendsto`.
- **Standalone equivalence and closure for left-c.e. reals**:
  `leftce_standalone_equivalence_real` on $(0, \infty)$, `leftce_downward_closed_real`
  ($0 < \beta$), `leftce_upward_closed_real` ($0 \le \beta$), `leftce_closed_real` ($0 < \beta$),
  and boundary counterexamples (`counterexample_leftce_equiv_real_nonpos`,
  `counterexample_leftce_downward_closed_real_nonpos`,
  `counterexample_leftce_upward_closed_real_neg`).

## Main declarations

- `Papers.arxiv_2410_15563.monotoneRTranslation_tendsto_of_tendsto`,
  `Papers.arxiv_2410_15563.leftce_standalone_equivalence_real`,
  `Papers.arxiv_2410_15563.leftce_downward_closed_real`,
  `Papers.arxiv_2410_15563.leftce_upward_closed_real`,
  `Papers.arxiv_2410_15563.leftce_closed_real`,
  `Papers.arxiv_2410_15563.counterexample_leftce_equiv_real_nonpos`,
  `Papers.arxiv_2410_15563.counterexample_leftce_downward_closed_real_nonpos`,
  `Papers.arxiv_2410_15563.counterexample_leftce_upward_closed_real_neg`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`, Section 1.4):
  `\label{real-monotone-function-left-to-limit}`,
  `\label{leftce-standalone-real}`.

## Formalization Notes

- `\label{leftce-standalone-equivalence-real}` (line 403) and `\label{leftce-standalone-real}`
  (line 456) quantify over $\alpha, \beta \in \mathbb{R}$, whereas $[0, \beta) = \emptyset$ when
  $\beta \le 0$ and $[0, 0) = \emptyset$ cannot receive values from $[0, \alpha)$ for $\alpha > 0$
  (`counterexample_leftce_equiv_real_nonpos`, `counterexample_leftce_downward_closed_real_nonpos`,
  `counterexample_leftce_upward_closed_real_neg`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

/-! ### Private oracle and Type-2 evaluation helpers -/

section RealHelpers

private lemma ioo_mem_nhdsWithin_Iio' {a b : ℝ} (h : a < b) :
    Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) := by
  rw [show Set.Ioo a b = Set.Iio b ∩ Set.Ioi a by ext x; exact and_comm]
  exact inter_mem_nhdsWithin (Set.Iio b) (Ioi_mem_nhds h)

private lemma two_zpow_neg_eq_double' (k : ℤ) : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [show -k = -(k + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring

private lemma mem_gt_nhds_two_zpow_neg {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ) ^ (-(n : ℤ)) < ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε))
  exact ⟨N, hN⟩

private def goodReal2Core (M : Code) (a : ℕ → ℚ) (n idx : ℕ) (bVal : ℚ)
    (idx' m s : ℕ) : Bool :=
  bif decide (idx < idx') && decide (n < idx') && decide (n < m) then
    Option.casesOn (approxAtFuel M (a idx') m s) false fun r ↦
      decide (bVal < r - (2 : ℚ) ^ (-(m : ℤ)))
  else false

private def goodReal2 (M : Code) (a : ℕ → ℚ) (n : ℕ) (st : ℕ × ℚ) (code : ℕ) : Bool :=
  let p := Denumerable.ofNat ((ℕ × ℕ) × ℕ) code
  goodReal2Core M a n st.1 st.2 p.1.1 p.1.2 p.2

private def stepReal2 (M : Code) (a : ℕ → ℚ) (_n : ℕ) (_st : ℕ × ℚ) (code : ℕ) : ℕ × ℚ :=
  let p := Denumerable.ofNat ((ℕ × ℕ) × ℕ) code
  let idx' := p.1.1
  let m := p.1.2
  let s := p.2
  (idx', (approxAtFuel M (a idx') m s).getD 0 - (2 : ℚ) ^ (-(m : ℤ)))

private def goodReal2App (M : Code) (a : ℕ → ℚ) (bVal : ℚ) (idx' m s : ℕ) : Bool :=
  (approxAtFuel M (a idx') m s).elim false fun r ↦ decide (bVal < r - (2 : ℚ) ^ (-(m : ℤ)))

private lemma computable_goodReal2App (M : Code) {a : ℕ → ℚ} (ha : Computable a) :
    Computable fun p : (ℚ × ℕ) × (ℕ × ℕ) ↦ goodReal2App M a p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (ℚ × ℕ) × (ℕ × ℕ)
  have hb : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hidx' : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hm : Computable fun p : P ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hs : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  let args : P → (ℚ × ℕ) × ℕ := fun p ↦ ((a p.1.2, p.2.1), p.2.2)
  have hargs : Computable args := ((ha.comp hidx').pair hm).pair hs
  have happ : Computable fun p : P ↦ approxAtFuel M (a p.1.2) p.2.1 p.2.2 :=
    ((computable_approxAtFuel M).comp hargs).of_eq fun _ ↦ rfl
  let cmp : P → ℚ → Option Bool := fun p r ↦
    some (decide (p.1.1 < r - (2 : ℚ) ^ (-(p.2.1 : ℤ))))
  have hcmp : Computable₂ cmp :=
    Computable₂.mk <| Primrec.option_some.to_comp.comp <|
      computable_ratLt_bool.comp (hb.comp Computable.fst)
        (computable_rat_sub.comp Computable.snd
          (computable_rat_pow2_neg_nat.comp (hm.comp Computable.fst)))
  have hbind := Computable.option_bind happ hcmp
  have hget := Primrec.option_getD.to_comp.comp hbind (Computable.const false)
  refine hget.of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply, goodReal2App, cmp]
  cases approxAtFuel M (a p.1.2) p.2.1 p.2.2 <;> rfl

private lemma computable_goodReal2 (M : Code) {a : ℕ → ℚ} (ha : Computable a) :
    Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ goodReal2 M a p.1.1 p.1.2 p.2 := by
  let P := (ℕ × (ℕ × ℚ)) × ℕ
  have hn : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hidx : Computable fun p : P ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hb : Computable fun p : P ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hp : Computable fun p : P ↦ Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2 :=
    (Primrec.ofNat ((ℕ × ℕ) × ℕ)).to_comp.comp Computable.snd
  have hidx' : Computable fun p : P ↦ (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1 :=
    Computable.fst.comp (Computable.fst.comp hp)
  have hm : Computable fun p : P ↦ (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.2 :=
    Computable.snd.comp (Computable.fst.comp hp)
  have hs : Computable fun p : P ↦ (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).2 :=
    Computable.snd.comp hp
  have hcond : Computable fun p : P ↦
      decide (p.1.2.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1) &&
      decide (p.1.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1) &&
      decide (p.1.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.2) :=
    Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp hidx hidx')
        (Primrec.nat_lt.decide.to_comp.comp hn hidx'))
      (Primrec.nat_lt.decide.to_comp.comp hn hm)
  let appArgs : P → (ℚ × ℕ) × (ℕ × ℕ) := fun p ↦
    ((p.1.2.2, (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1),
      ((Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.2, (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).2))
  have happArgs : Computable appArgs := (hb.pair hidx').pair (hm.pair hs)
  have happ : Computable fun p : P ↦ goodReal2App M a (appArgs p).1.1 (appArgs p).1.2
      (appArgs p).2.1 (appArgs p).2.2 :=
    (computable_goodReal2App M ha).comp happArgs
  refine (Computable.cond hcond happ (Computable.const false)).of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply, goodReal2, goodReal2Core, goodReal2App, appArgs]
  cases decide (p.1.2.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1) &&
      decide (p.1.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1) &&
      decide (p.1.1 < (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.2) <;>
    cases approxAtFuel M (a (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.1)
      (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).1.2 (Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2).2 <;>
    rfl

private def stepReal2Val (M : Code) (a : ℕ → ℚ) (p : (ℕ × ℕ) × ℕ) : ℕ × ℚ :=
  (p.1.1, (approxAtFuel M (a p.1.1) p.1.2 p.2).getD 0 - (2 : ℚ) ^ (-(p.1.2 : ℤ)))

private lemma computable_stepReal2 (M : Code) {a : ℕ → ℚ} (ha : Computable a) :
    Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ stepReal2 M a p.1.1 p.1.2 p.2 := by
  let Q := (ℕ × ℕ) × ℕ
  let hq1 : Computable fun q : Q ↦ q.1.1 := Computable.fst.comp Computable.fst
  let hq2 : Computable fun q : Q ↦ q.1.2 := Computable.snd.comp Computable.fst
  let hq3 : Computable fun q : Q ↦ q.2 := Computable.snd
  let args : Q → (ℚ × ℕ) × ℕ := fun q ↦ ((a q.1.1, q.1.2), q.2)
  have hargs : Computable args := ((ha.comp hq1).pair hq2).pair hq3
  have happ : Computable fun q : Q ↦ approxAtFuel M (a q.1.1) q.1.2 q.2 :=
    ((computable_approxAtFuel M).comp hargs).of_eq fun _ ↦ rfl
  have hval : Computable (stepReal2Val M a) :=
    (hq1.pair (computable_rat_sub.comp
      (Primrec.option_getD.to_comp.comp happ (Computable.const (0 : ℚ)))
      (computable_rat_pow2_neg_nat.comp hq2))).of_eq fun _ ↦ rfl
  have hp : Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ Denumerable.ofNat ((ℕ × ℕ) × ℕ) p.2 :=
    (Primrec.ofNat ((ℕ × ℕ) × ℕ)).to_comp.comp Computable.snd
  exact (hval.comp hp).of_eq fun _ ↦ rfl

private def goodReal3Core (M : Code) (a : ℕ → ℚ) (n j : ℕ) (bVal q' : ℚ)
    (m j' s : ℕ) : Bool :=
  bif decide (bVal < q') && decide (j < j') && decide (n + 3 ≤ m) then
    Option.casesOn (approxAtFuel M q' m s) false fun r ↦
      decide (a j + (2 : ℚ) ^ (-(m : ℤ)) < r - (2 : ℚ) ^ (-(m : ℤ))) &&
        decide (r + (2 : ℚ) ^ (-((m : ℤ) - 2)) < a j' - (2 : ℚ) ^ (-((m : ℤ) - 2)))
  else false

private def goodReal3 (M : Code) (a : ℕ → ℚ) (n : ℕ) (st : ℕ × ℚ) (code : ℕ) : Bool :=
  let p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
  goodReal3Core M a n st.1 st.2 p.1.1 p.1.2 p.2.1 p.2.2

private def stepReal3 (_n : ℕ) (_st : ℕ × ℚ) (code : ℕ) : ℕ × ℚ :=
  let p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
  (p.2.1, p.1.1)

private def goodReal3App (M : Code) (a : ℕ → ℚ) (j : ℕ) (q' : ℚ) (m j' s : ℕ) : Bool :=
  (approxAtFuel M q' m s).elim false fun r ↦
    decide (a j + (2 : ℚ) ^ (-(m : ℤ)) < r - (2 : ℚ) ^ (-(m : ℤ))) &&
      decide (r + (2 : ℚ) ^ (-((m : ℤ) - 2)) < a j' - (2 : ℚ) ^ (-((m : ℤ) - 2)))

private lemma computable_goodReal3App (M : Code) {a : ℕ → ℚ} (ha : Computable a) :
    Computable fun p : (ℕ × ℚ) × (ℕ × (ℕ × ℕ)) ↦
      goodReal3App M a p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 := by
  let P := (ℕ × ℚ) × (ℕ × (ℕ × ℕ))
  have hj : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hq' : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hm : Computable fun p : P ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hj' : Computable fun p : P ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hs : Computable fun p : P ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  let args : P → (ℚ × ℕ) × ℕ := fun p ↦ ((p.1.2, p.2.1), p.2.2.2)
  have hargs : Computable args := (hq'.pair hm).pair hs
  have happ : Computable fun p : P ↦ approxAtFuel M p.1.2 p.2.1 p.2.2.2 :=
    ((computable_approxAtFuel M).comp hargs).of_eq fun _ ↦ rfl
  have hpowM : Computable fun p : P ↦ (2 : ℚ) ^ (-(p.2.1 : ℤ)) :=
    computable_rat_pow2_neg_nat.comp hm
  have hpowM2 : Computable fun p : P ↦ (2 : ℚ) ^ (-((p.2.1 : ℤ) - 2)) :=
    computable_rat_pow2_neg.comp
      (primrec_int_sub.to_comp.comp (primrec_int_ofNat.to_comp.comp hm) (Computable.const 2))
  let cmp : P → ℚ → Option Bool := fun p r ↦
    some (decide (a p.1.1 + (2 : ℚ) ^ (-(p.2.1 : ℤ)) < r - (2 : ℚ) ^ (-(p.2.1 : ℤ))) &&
      decide (r + (2 : ℚ) ^ (-((p.2.1 : ℤ) - 2)) < a p.2.2.1 - (2 : ℚ) ^ (-((p.2.1 : ℤ) - 2))))
  have hcmp : Computable₂ cmp :=
    Computable₂.mk <| (Primrec.option_some.to_comp.comp <| Primrec.and.to_comp.comp
      (computable_ratLt_bool.comp
        (computable_rat_add.comp (ha.comp (hj.comp Computable.fst)) (hpowM.comp Computable.fst))
        (computable_rat_sub.comp Computable.snd (hpowM.comp Computable.fst)))
      (computable_ratLt_bool.comp
        (computable_rat_add.comp Computable.snd (hpowM2.comp Computable.fst))
        (computable_rat_sub.comp (ha.comp (hj'.comp Computable.fst))
          (hpowM2.comp Computable.fst)))).of_eq fun _ ↦ rfl
  have hbind := Computable.option_bind happ hcmp
  have hget := Primrec.option_getD.to_comp.comp hbind (Computable.const false)
  refine hget.of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply, goodReal3App, cmp]
  cases approxAtFuel M p.1.2 p.2.1 p.2.2.2 <;> rfl

private lemma computable_goodReal3 (M : Code) {a : ℕ → ℚ} (ha : Computable a) :
    Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ goodReal3 M a p.1.1 p.1.2 p.2 := by
  let P := (ℕ × (ℕ × ℚ)) × ℕ
  have hn : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hj : Computable fun p : P ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hb : Computable fun p : P ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hp : Computable fun p : P ↦ Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2 :=
    (Primrec.ofNat ((ℚ × ℕ) × (ℕ × ℕ))).to_comp.comp Computable.snd
  have hq' : Computable fun p : P ↦ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.1 :=
    Computable.fst.comp (Computable.fst.comp hp)
  have hm : Computable fun p : P ↦ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.2 :=
    Computable.snd.comp (Computable.fst.comp hp)
  have hj' : Computable fun p : P ↦ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.1 :=
    Computable.fst.comp (Computable.snd.comp hp)
  have hs : Computable fun p : P ↦ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.2 :=
    Computable.snd.comp (Computable.snd.comp hp)
  have hcond : Computable fun p : P ↦
      decide (p.1.2.2 < (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.1) &&
      decide (p.1.2.1 < (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.1) &&
      decide (p.1.1 + 3 ≤ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.2) :=
    Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (computable_ratLt_bool.comp hb hq')
        (Primrec.nat_lt.decide.to_comp.comp hj hj'))
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp hn (Computable.const 3)) hm)
  let appArgs : P → (ℕ × ℚ) × (ℕ × (ℕ × ℕ)) := fun p ↦
    ((p.1.2.1, (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.1),
      ((Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.2,
        ((Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.1,
          (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.2)))
  have happArgs : Computable appArgs := (hj.pair hq').pair (hm.pair (hj'.pair hs))
  have happ : Computable fun p : P ↦ goodReal3App M a (appArgs p).1.1 (appArgs p).1.2
      (appArgs p).2.1 (appArgs p).2.2.1 (appArgs p).2.2.2 :=
    (computable_goodReal3App M ha).comp happArgs
  refine (Computable.cond hcond happ (Computable.const false)).of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply, goodReal3, goodReal3Core, goodReal3App, appArgs]
  cases decide (p.1.2.2 < (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.1) &&
      decide (p.1.2.1 < (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.1) &&
      decide (p.1.1 + 3 ≤ (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.2) <;>
    cases approxAtFuel M (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.1
      (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).1.2
      (Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2).2.2 <;>
    rfl

private lemma computable_stepReal3 :
    Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ stepReal3 p.1.1 p.1.2 p.2 := by
  have hp :
      Computable fun p : (ℕ × (ℕ × ℚ)) × ℕ ↦ Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) p.2 :=
    (Primrec.ofNat ((ℚ × ℕ) × (ℕ × ℕ))).to_comp.comp Computable.snd
  exact ((Computable.fst.comp (Computable.snd.comp hp)).pair
    (Computable.fst.comp (Computable.fst.comp hp))).of_eq fun _ ↦ rfl

end RealHelpers

/-! ### Left-limit convergence and standalone equivalence for left-c.e. reals -/

section LeftCEEquivalence

/-- If $f$ is a monotone nondecreasing $\mathbb{R}$-translation function from $\beta$ to $\alpha$
and $(x_n)$ is a sequence in $[0, \beta)$ with $\lim_{n \to \infty} f(x_n) = \alpha$, then
$\lim_{n \to \infty} x_n = \beta$. -/
theorem monotoneRTranslation_tendsto_of_tendsto {f : ℝ → ℝ} {β α : ℝ}
    (hf : IsRTranslationFun f β α) (hf_mono : MonotoneOn f (Set.Ico 0 β))
    {x : ℕ → ℝ} (hx_mem : ∀ n : ℕ, x n ∈ Set.Ico 0 β)
    (hfx_tend : Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (𝓝 α)) :
    Filter.Tendsto x Filter.atTop (𝓝 β) := by
  have hβ : 0 < β := (hx_mem 0).1.trans_lt (hx_mem 0).2
  rw [Metric.tendsto_atTop]; intro ε hε
  let y : ℝ := β - min (ε / 2) (β / 2)
  have hy_pos : 0 < min (ε / 2) (β / 2) := lt_min (half_pos hε) (half_pos hβ)
  have hy_mem : y ∈ Set.Ico 0 β := by
    dsimp only [y]
    constructor <;> linarith [min_le_left (ε / 2) (β / 2), min_le_right (ε / 2) (β / 2)]
  have hfy_lt : f y < α := (hf.mapsTo hy_mem).2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hfx_tend.eventually (lt_mem_nhds hfy_lt))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hy_lt_xn : y < x n := by
    by_contra hle
    exact (not_lt_of_ge (hf_mono (hx_mem n) hy_mem (not_lt.mp hle))) (hN n hn)
  rw [Real.dist_eq, abs_lt]
  have hmin_le : min (ε / 2) (β / 2) ≤ ε / 2 := min_le_left (ε / 2) (β / 2)
  exact ⟨by linarith, by linarith [(hx_mem n).2]⟩

/-- For $\alpha > 0$ and $\beta > 0$ with $\alpha$ left-c.e., the following are equivalent:
(i) $\beta$ is left-c.e.;
(ii) there exists an $\mathbb{R}$-translation function from $\alpha$ to $\beta$;
(iii) there exists an $\mathbb{R}$-translation function from $\beta$ to $\alpha$. -/
theorem leftce_standalone_equivalence_real {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hlα : IsLeftComputableReal α) :
    [IsLeftComputableReal β,
      ∃ f : ℝ → ℝ, IsRTranslationFun f α β,
      ∃ f : ℝ → ℝ, IsRTranslationFun f β α].TFAE := by
  tfae_have 1 → 2 := fun hlβ ↦ exists_rTranslationFun_of_leftce_pos hβ hα hlβ hlα
  tfae_have 1 → 3 := fun hlβ ↦ exists_rTranslationFun_of_leftce_pos hα hβ hlα hlβ
  tfae_have 2 → 1 := by
    rintro ⟨f, hf⟩
    obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
      isLeftComputableReal_iff_strictMono.mp hlα
    obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, ha_lt⟩ :=
      shift_prepend_zero' hα haRaw_comp haRaw_strict haRaw_tend
    obtain ⟨M, hM, _⟩ := exists_code_monotonizeR_propertyA hf
    have hf_mon := monotonizeR_isRTranslationFun hα hf
    let Inv : (ℕ × ℚ) → Prop := fun st ↦
      (st.2 : ℝ) < β ∧ (st.2 : ℝ) ≤ monotonizeR f (a st.1 : ℝ)
    have hx₀ : Inv (0, 0) :=
      ⟨by simpa using hβ, by
        simpa [ha0] using (hf_mon.mapsTo ⟨by simp [ha0], ha_lt 0⟩).1⟩
    have hex : ∀ n st, Inv st → ∃ code, goodReal2 M a n st code = true := by
      rintro n ⟨idx, bVal⟩ ⟨hbβ, _⟩
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_mon.tendsto (β - bVal)
        (sub_pos.mpr hbβ)
      obtain ⟨N, hN⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hδ))).exists
      let idx' := max (max idx n) N + 1
      have ha_mem : (a idx' : ℝ) ∈ Set.Ico 0 α :=
        ⟨Rat.cast_nonneg.mpr (ha0 ▸ ha_strict.monotone (Nat.zero_le _)), ha_lt idx'⟩
      have ha_near : |(a idx' : ℝ) - α| < δ := by
        rw [abs_of_neg (sub_neg.mpr (ha_lt idx')), neg_sub]
        have h1 : (a N : ℝ) ≤ (a idx' : ℝ) := Rat.cast_le.mpr (ha_strict.monotone (by omega))
        linarith
      have hdist_f := hlim ha_mem.2 ha_near
      rw [Real.dist_eq, abs_lt] at hdist_f
      have hgap : (0 : ℝ) < monotonizeR f (a idx' : ℝ) - (bVal : ℝ) := by linarith
      obtain ⟨M₁, hM₁⟩ := mem_gt_nhds_two_zpow_neg (half_pos hgap)
      let m := max n M₁ + 1
      obtain ⟨s, r, happ⟩ := exists_approxAtFuel hM ha_mem m
      have hr_dist :=
        Type2HaltsWithTol.dist_lt hM ha_mem tendsto_const_nhds (approxAtFuel_halts happ)
      rw [abs_lt] at hr_dist
      have hp_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(M₁ : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hlt_real : (bVal : ℝ) < (r : ℝ) - (2 : ℝ) ^ (-(m : ℤ)) := by linarith [hM₁ M₁ le_rfl]
      have hlt_rat : bVal < r - (2 : ℚ) ^ (-(m : ℤ)) := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact hlt_real
      refine ⟨@Encodable.encode ((ℕ × ℕ) × ℕ) Primcodable.toEncodable ((idx', m), s), ?_⟩
      dsimp only [goodReal2, goodReal2Core]
      rw [Denumerable.ofNat_encode]
      have h1 : (decide (idx < idx') && decide (n < idx') && decide (n < m)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      dsimp only
      rw [h1, Bool.cond_true, happ]
      exact decide_eq_true hlt_rat
    have hinv : ∀ n st code, Inv st → goodReal2 M a n st code = true →
        Inv (stepReal2 M a n st code) := by
      rintro n ⟨idx, bVal⟩ code _ hgood
      dsimp only [goodReal2, goodReal2Core, stepReal2] at hgood ⊢
      set p := Denumerable.ofNat ((ℕ × ℕ) × ℕ) code
      cases hc1 : decide (idx < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2)
      · rw [hc1] at hgood; simp at hgood
      · change (bif decide (idx < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2) then
            Option.casesOn (approxAtFuel M (a p.1.1) p.1.2 p.2) false fun r ↦
              decide (bVal < r - (2 : ℚ) ^ (-(p.1.2 : ℤ)))
          else false) = true at hgood
        rw [hc1] at hgood
        cases happ : approxAtFuel M (a p.1.1) p.1.2 p.2 with
        | none => rw [happ] at hgood; simp at hgood
        | some r =>
          rw [happ] at hgood
          have ha_mem : (a p.1.1 : ℝ) ∈ Set.Ico 0 α :=
            ⟨Rat.cast_nonneg.mpr (ha0 ▸ ha_strict.monotone (Nat.zero_le _)), ha_lt p.1.1⟩
          have hr_dist :=
            Type2HaltsWithTol.dist_lt hM ha_mem tendsto_const_nhds (approxAtFuel_halts happ)
          rw [abs_lt] at hr_dist
          simp only [Option.getD_some]
          change ((r - (2 : ℚ) ^ (-(p.1.2 : ℤ)) : ℚ) : ℝ) < β ∧
            ((r - (2 : ℚ) ^ (-(p.1.2 : ℤ)) : ℚ) : ℝ) ≤ monotonizeR f (a p.1.1 : ℝ)
          push_cast
          exact ⟨by linarith [(hf_mon.mapsTo ha_mem).2], by linarith⟩
    obtain ⟨seq, _, hseq_comp, hseq_prop⟩ :=
      computable_rfind_iter' (0, 0) (goodReal2 M a) (stepReal2 M a)
        (computable_goodReal2 M ha_comp) (computable_stepReal2 M ha_comp) Inv hx₀ hex hinv
    let bSeq : ℕ → ℚ := fun n ↦ (seq n).2
    have hbSeq_comp : Computable bSeq := Computable.snd.comp hseq_comp
    have hbSeq_strict : StrictMono bSeq := strictMono_nat_of_lt_succ fun n ↦ by
      obtain ⟨code, hgood, hnext⟩ := (hseq_prop n).2
      dsimp only [goodReal2, goodReal2Core, stepReal2] at hgood hnext
      set p := Denumerable.ofNat ((ℕ × ℕ) × ℕ) code
      cases hc1 : decide ((seq n).1 < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2)
      · rw [hc1] at hgood; simp at hgood
      · change (bif decide ((seq n).1 < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2) then
            Option.casesOn (approxAtFuel M (a p.1.1) p.1.2 p.2) false fun r ↦
              decide ((seq n).2 < r - (2 : ℚ) ^ (-(p.1.2 : ℤ)))
          else false) = true at hgood
        rw [hc1] at hgood
        cases happ : approxAtFuel M (a p.1.1) p.1.2 p.2 with
        | none => rw [happ] at hgood; simp at hgood
        | some r =>
          rw [happ] at hgood
          have hlt := decide_eq_true_eq.mp hgood
          have hb_next : bSeq (n + 1) = r - (2 : ℚ) ^ (-(p.1.2 : ℤ)) := by
            simp [bSeq, hnext, happ]
          exact hb_next ▸ hlt
    have hbSeq_tend : Filter.Tendsto (fun n ↦ (bSeq n : ℝ)) Filter.atTop (𝓝 β) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hf_mon.tendsto (ε / 2) (by positivity)
      obtain ⟨N₁, hN₁⟩ := (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hδ))).exists
      obtain ⟨N₂, hN₂⟩ := mem_gt_nhds_two_zpow_neg (by positivity : 0 < ε / 4)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      obtain ⟨code, hgood, hnext⟩ := (hseq_prop n).2
      dsimp only [goodReal2, goodReal2Core, stepReal2] at hgood hnext
      set p := Denumerable.ofNat ((ℕ × ℕ) × ℕ) code
      cases hc1 : decide ((seq n).1 < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2)
      · rw [hc1] at hgood; simp at hgood
      · change (bif decide ((seq n).1 < p.1.1) && decide (n < p.1.1) && decide (n < p.1.2) then
            Option.casesOn (approxAtFuel M (a p.1.1) p.1.2 p.2) false fun r ↦
              decide ((seq n).2 < r - (2 : ℚ) ^ (-(p.1.2 : ℤ)))
          else false) = true at hgood
        rw [hc1] at hgood
        cases happ : approxAtFuel M (a p.1.1) p.1.2 p.2 with
        | none => rw [happ] at hgood; simp at hgood
        | some r =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
          have hb_next : bSeq (n + 1) = r - (2 : ℚ) ^ (-(p.1.2 : ℤ)) := by
            simp [bSeq, hnext, happ]
          have ha_mem : (a p.1.1 : ℝ) ∈ Set.Ico 0 α :=
            ⟨Rat.cast_nonneg.mpr (ha0 ▸ ha_strict.monotone (Nat.zero_le _)), ha_lt p.1.1⟩
          have hr_dist :=
            Type2HaltsWithTol.dist_lt hM ha_mem tendsto_const_nhds (approxAtFuel_halts happ)
          have ha_near : |(a p.1.1 : ℝ) - α| < δ := by
            rw [abs_of_neg (sub_neg.mpr (ha_lt p.1.1)), neg_sub]
            have h1 : (a N₁ : ℝ) ≤ (a p.1.1 : ℝ) :=
              Rat.cast_le.mpr (ha_strict.monotone (by omega))
            linarith
          have hf_near := hlim ha_mem.2 ha_near
          rw [Real.dist_eq] at hf_near
          rw [abs_lt] at hr_dist hf_near
          have hm_pow : (2 : ℝ) ^ (-(p.1.2 : ℤ)) < ε / 4 :=
            (zpow_le_zpow_right₀ (by norm_num) (by omega : -(p.1.2 : ℤ) ≤ -(N₂ : ℤ))).trans_lt
              (hN₂ N₂ le_rfl)
          rw [Real.dist_eq, abs_lt]
          push_cast [hb_next]
          constructor <;> linarith
    exact isLeftComputableReal_iff.mpr ⟨bSeq, hbSeq_comp, hbSeq_strict.monotone, hbSeq_tend⟩
  tfae_have 3 → 1 := by
    rintro ⟨f, hf⟩
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = β
    · obtain ⟨q, rfl⟩ := hrat
      exact isLeftComputableReal_iff.mpr
        ⟨fun _ ↦ q, Computable.const q, monotone_const, tendsto_const_nhds⟩
    · have hnotrat : ∀ q : ℚ, (q : ℝ) ≠ β := fun q hq ↦ hrat ⟨q, hq⟩
      obtain ⟨aRaw, haRaw_comp, haRaw_strict, haRaw_tend⟩ :=
        isLeftComputableReal_iff_strictMono.mp hlα
      obtain ⟨a, ha0, ha_comp, ha_strict, ha_tend, ha_lt⟩ :=
        shift_prepend_zero' hα haRaw_comp haRaw_strict haRaw_tend
      obtain ⟨M, hM, hPropA⟩ := exists_code_monotonizeR_propertyA hf
      have hf_mon := monotonizeR_isRTranslationFun hβ hf
      have hf_mono : MonotoneOn (monotonizeR f) (Set.Ico 0 β) :=
        monotonizeR_monotone hf.computableOn.continuousOn
      have hf0_lt : monotonizeR f 0 < α := (hf_mon.mapsTo ⟨le_rfl, hβ⟩).2
      obtain ⟨j₀, hj₀⟩ := (ha_tend.eventually (lt_mem_nhds hf0_lt)).exists
      let Inv : (ℕ × ℚ) → Prop := fun st ↦
        0 ≤ st.2 ∧ (st.2 : ℝ) < β ∧ monotonizeR f (st.2 : ℝ) < (a st.1 : ℝ)
      have hx₀ : Inv (j₀, 0) := ⟨le_rfl, by simpa using hβ, by simpa using hj₀⟩
      have hex : ∀ n st, Inv st → ∃ code, goodReal3 M a n st code = true := by
        rintro n ⟨j, bVal⟩ ⟨hb0, hbβ, _⟩
        have hgap1 : (0 : ℝ) < α - (a j : ℝ) := sub_pos.mpr (ha_lt j)
        obtain ⟨M₁, hM₁⟩ := mem_gt_nhds_two_zpow_neg (half_pos hgap1)
        obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_mon.tendsto
          ((2 : ℝ) ^ (-((M₁ : ℤ) + 1))) (by positivity)
        obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_rat_btwn (max_lt hbβ (sub_lt_self β hδ))
        have hq'0 : 0 ≤ q' := Rat.cast_nonneg (K := ℝ).mp
          ((Rat.cast_nonneg.mpr hb0).trans ((le_max_left _ _).trans_lt hq'_lo).le)
        have hq'_mem : (q' : ℝ) ∈ Set.Ico 0 β := ⟨Rat.cast_nonneg.mpr hq'0, hq'_hi⟩
        have hq'_near : |(q' : ℝ) - β| < δ := by
          rw [abs_of_neg (sub_neg.mpr hq'_hi), neg_sub]
          linarith [le_max_right (bVal : ℝ) (β - δ)]
        have hf_near := hlim hq'_mem.2 hq'_near
        rw [Real.dist_eq, abs_lt] at hf_near
        have hpow_M₁ : (2 : ℝ) ^ (-((M₁ : ℤ) + 1)) ≤ (2 : ℝ) ^ (-(M₁ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have haj_lt_fq' : (a j : ℝ) < monotonizeR f (q' : ℝ) := by
          have h1 := hM₁ M₁ le_rfl
          linarith
        obtain ⟨j', hj'⟩ := (ha_tend.eventually (lt_mem_nhds (hf_mon.mapsTo hq'_mem).2)).exists
        let j'' := max (j + 1) j'
        have hfq'_lt_aj'' : monotonizeR f (q' : ℝ) < (a j'' : ℝ) :=
          hj'.trans_le (Rat.cast_le.mpr (ha_strict.monotone (le_max_right _ _)))
        let gap :=
          min (monotonizeR f (q' : ℝ) - (a j : ℝ)) ((a j'' : ℝ) - monotonizeR f (q' : ℝ))
        have hgap_pos : 0 < gap := lt_min (sub_pos.mpr haj_lt_fq') (sub_pos.mpr hfq'_lt_aj'')
        obtain ⟨M₂, hM₂⟩ := mem_gt_nhds_two_zpow_neg (by positivity : 0 < gap / 3)
        let m := max (n + 3) (M₂ + 2)
        obtain ⟨s, r, happ⟩ := exists_approxAtFuel hM hq'_mem m
        have hr_dist :=
          Type2HaltsWithTol.dist_lt hM hq'_mem tendsto_const_nhds (approxAtFuel_halts happ)
        rw [abs_lt] at hr_dist
        have hm2_le : (2 : ℝ) ^ (-((m : ℤ) - 2)) ≤ (2 : ℝ) ^ (-(M₂ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hm_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-((m : ℤ) - 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hm2_lt : (2 : ℝ) ^ (-((m : ℤ) - 2)) < gap / 3 :=
          hm2_le.trans_lt (hM₂ M₂ le_rfl)
        have hgap_le1 : gap ≤ monotonizeR f (q' : ℝ) - (a j : ℝ) := min_le_left _ _
        have hgap_le2 : gap ≤ (a j'' : ℝ) - monotonizeR f (q' : ℝ) := min_le_right _ _
        have hlt1_rat : a j + (2 : ℚ) ^ (-(m : ℤ)) < r - (2 : ℚ) ^ (-(m : ℤ)) := by
          rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
        have hlt2_rat : r + (2 : ℚ) ^ (-((m : ℤ) - 2)) < a j'' - (2 : ℚ) ^ (-((m : ℤ) - 2)) := by
          rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
        have hbq' : bVal < q' := Rat.cast_lt.mp ((le_max_left _ _).trans_lt hq'_lo)
        refine ⟨@Encodable.encode ((ℚ × ℕ) × (ℕ × ℕ)) Primcodable.toEncodable
          ((q', m), (j'', s)), ?_⟩
        dsimp only [goodReal3, goodReal3Core]
        rw [Denumerable.ofNat_encode]
        have h1 : (decide (bVal < q') && decide (j < j'') && decide (n + 3 ≤ m)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hbq', by omega⟩, by omega⟩
        dsimp only
        rw [h1, Bool.cond_true, happ]
        dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt1_rat, hlt2_rat⟩
      have hinv : ∀ n st code, Inv st → goodReal3 M a n st code = true →
          Inv (stepReal3 n st code) := by
        rintro n ⟨j, bVal⟩ code ⟨hb0, hbβ, _⟩ hgood
        dsimp only [goodReal3, goodReal3Core, stepReal3] at hgood ⊢
        set p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
        cases hc1 : decide (bVal < p.1.1) && decide (j < p.2.1) && decide (n + 3 ≤ p.1.2)
        · rw [hc1] at hgood; simp at hgood
        · change (bif decide (bVal < p.1.1) && decide (j < p.2.1) && decide (n + 3 ≤ p.1.2) then
              Option.casesOn (approxAtFuel M p.1.1 p.1.2 p.2.2) false fun r ↦
                decide (a j + (2 : ℚ) ^ (-(p.1.2 : ℤ)) < r - (2 : ℚ) ^ (-(p.1.2 : ℤ))) &&
                  decide (r + (2 : ℚ) ^ (-((p.1.2 : ℤ) - 2)) <
                    a p.2.1 - (2 : ℚ) ^ (-((p.1.2 : ℤ) - 2)))
            else false) = true at hgood
          rw [hc1] at hgood
          cases happ : approxAtFuel M p.1.1 p.1.2 p.2.2 with
          | none => rw [happ] at hgood; simp at hgood
          | some r =>
            rw [happ, Bool.cond_true] at hgood
            dsimp only at hgood
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hgood
            have hr_halts := approxAtFuel_halts happ
            have hq'_lt_β : (p.1.1 : ℝ) < β := by
              by_contra hle
              have hβ_lt_q' : β < (p.1.1 : ℝ) :=
                lt_of_le_of_ne (not_lt.mp hle) (hnotrat p.1.1).symm
              have hr_lt_real : (r : ℝ) + (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) <
                  (a p.2.1 : ℝ) - (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) := by
                have h := Rat.cast_lt (K := ℝ).mpr hgood.2
                push_cast at h; exact h
              have hr_lt_α : (r : ℝ) < α - 2 * (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) := by
                linarith [ha_lt p.2.1]
              obtain ⟨x, hx1, hx2⟩ :=
                ((hf_mon.tendsto.eventually (lt_mem_nhds (sub_lt_self α
                  (by positivity : 0 < (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)))))).and
                  (ioo_mem_nhdsWithin_Iio' hβ)).exists
              have hx_mem : x ∈ Set.Ico 0 β := ⟨hx2.1.le, hx2.2⟩
              obtain ⟨px, hpx_eff, hpx_tend⟩ := exists_effectiveApprox_of_real x
              obtain ⟨rx, hrx_halts, hrx_dist⟩ := hM.haltsWithTol hx_mem hpx_eff hpx_tend p.1.2
              have hpropA_lt :=
                hPropA hx_mem hβ_lt_q' hpx_eff hpx_tend p.1.2 r rx hr_halts hrx_halts
              rw [abs_lt] at hrx_dist
              have hpow2 : (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) =
                  2 * (2 : ℝ) ^ (-((p.1.2 : ℤ) - 1)) := by
                rw [two_zpow_neg_eq_double' ((p.1.2 : ℤ) - 2)]
                congr 2; omega
              have hpow1 : (2 : ℝ) ^ (-(p.1.2 : ℤ)) ≤ (2 : ℝ) ^ (-((p.1.2 : ℤ) - 1)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith
            have hq'0 : 0 ≤ p.1.1 := hb0.trans hc1.1.1.le
            have hq'_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 β := ⟨Rat.cast_nonneg.mpr hq'0, hq'_lt_β⟩
            have hr_dist := Type2HaltsWithTol.dist_lt hM hq'_mem tendsto_const_nhds hr_halts
            rw [abs_lt] at hr_dist
            have hlt2_real : (r : ℝ) + (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) <
                (a p.2.1 : ℝ) - (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) := by
              have h := Rat.cast_lt (K := ℝ).mpr hgood.2
              push_cast at h; exact h
            have hpow1 : (2 : ℝ) ^ (-(p.1.2 : ℤ)) ≤ (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((p.1.2 : ℤ) - 2)) := by positivity
            exact ⟨hq'0, hq'_lt_β, by linarith⟩
      obtain ⟨seq, _, hseq_comp, hseq_prop⟩ :=
        computable_rfind_iter' (j₀, 0) (goodReal3 M a) stepReal3
          (computable_goodReal3 M ha_comp) computable_stepReal3 Inv hx₀ hex hinv
      let bSeq : ℕ → ℚ := fun n ↦ (seq n).2
      have hbSeq_comp : Computable bSeq := Computable.snd.comp hseq_comp
      have hbSeq_strict : StrictMono bSeq := strictMono_nat_of_lt_succ fun n ↦ by
        obtain ⟨code, hgood, hnext⟩ := (hseq_prop n).2
        dsimp only [goodReal3, goodReal3Core, stepReal3] at hgood hnext
        set p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
        cases hc1 : decide ((seq n).2 < p.1.1) && decide ((seq n).1 < p.2.1) &&
            decide (n + 3 ≤ p.1.2)
        · rw [hc1] at hgood; simp at hgood
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
          have hb_next : bSeq (n + 1) = p.1.1 := by simp [bSeq, hnext]
          exact hb_next ▸ hc1.1.1
      have hj_ge : ∀ n : ℕ, n ≤ (seq n).1 := fun n ↦ by
        induction n with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          obtain ⟨code, hgood, hnext⟩ := (hseq_prop k).2
          dsimp only [goodReal3, goodReal3Core, stepReal3] at hgood hnext
          set p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
          cases hc1 : decide ((seq k).2 < p.1.1) && decide ((seq k).1 < p.2.1) &&
              decide (k + 3 ≤ p.1.2)
          · rw [hc1] at hgood; simp at hgood
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            have hj_next : (seq (k + 1)).1 = p.2.1 := by simp [hnext]
            omega
      have hf_tend : Filter.Tendsto (fun n ↦ monotonizeR f (bSeq n : ℝ)) Filter.atTop (𝓝 α) := by
        rw [← Filter.tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ :=
          Filter.eventually_atTop.mp (ha_tend.eventually (lt_mem_nhds (sub_lt_self α hε)))
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨code, hgood, hnext⟩ := (hseq_prop n).2
        dsimp only [goodReal3, goodReal3Core, stepReal3] at hgood hnext
        set p := Denumerable.ofNat ((ℚ × ℕ) × (ℕ × ℕ)) code
        cases hc1 : decide ((seq n).2 < p.1.1) && decide ((seq n).1 < p.2.1) &&
            decide (n + 3 ≤ p.1.2)
        · rw [hc1] at hgood; simp at hgood
        · change (bif decide ((seq n).2 < p.1.1) && decide ((seq n).1 < p.2.1) &&
              decide (n + 3 ≤ p.1.2) then
              Option.casesOn (approxAtFuel M p.1.1 p.1.2 p.2.2) false fun r ↦
                decide (a (seq n).1 + (2 : ℚ) ^ (-(p.1.2 : ℤ)) < r - (2 : ℚ) ^ (-(p.1.2 : ℤ))) &&
                  decide (r + (2 : ℚ) ^ (-((p.1.2 : ℤ) - 2)) <
                    a p.2.1 - (2 : ℚ) ^ (-((p.1.2 : ℤ) - 2)))
            else false) = true at hgood
          rw [hc1] at hgood
          cases happ : approxAtFuel M p.1.1 p.1.2 p.2.2 with
          | none => rw [happ] at hgood; simp at hgood
          | some r =>
            rw [happ, Bool.cond_true] at hgood
            dsimp only at hgood
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hgood
            have hb_next : bSeq (n + 1) = p.1.1 := by simp [bSeq, hnext]
            have hinv_next := (hseq_prop (n + 1)).1
            have hq'_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 β := by
              have h1 := hinv_next.1; have h2 := hinv_next.2.1
              rw [show (seq (n + 1)).2 = bSeq (n + 1) from rfl, hb_next] at h1 h2
              exact ⟨Rat.cast_nonneg.mpr h1, h2⟩
            have hr_dist := Type2HaltsWithTol.dist_lt hM hq'_mem tendsto_const_nhds
              (approxAtFuel_halts happ)
            rw [abs_lt] at hr_dist
            have hlt1_real : (a (seq n).1 : ℝ) + (2 : ℝ) ^ (-(p.1.2 : ℤ)) <
                (r : ℝ) - (2 : ℝ) ^ (-(p.1.2 : ℤ)) := by
              have h := Rat.cast_lt (K := ℝ).mpr hgood.1
              push_cast at h; exact h
            have ha_le_f : (a (seq n).1 : ℝ) < monotonizeR f (p.1.1 : ℝ) := by
              have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(p.1.2 : ℤ)) := by positivity
              linarith
            have haN_le : (a N : ℝ) ≤ (a (seq n).1 : ℝ) :=
              Rat.cast_le.mpr (ha_strict.monotone ((hj_ge n).trans' hn))
            have hf_lt_α := (hf_mon.mapsTo hq'_mem).2
            rw [hb_next, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hN N le_rfl], by linarith⟩
      have hb_mem : ∀ n : ℕ, (bSeq n : ℝ) ∈ Set.Ico 0 β := fun n ↦
        ⟨Rat.cast_nonneg.mpr (hseq_prop n).1.1, (hseq_prop n).1.2.1⟩
      exact isLeftComputableReal_iff.mpr ⟨bSeq, hbSeq_comp, hbSeq_strict.monotone,
        monotoneRTranslation_tendsto_of_tendsto hf_mon hf_mono hb_mem hf_tend⟩
  tfae_finish

/-- Downward closure of left-c.e. reals under $\le_{\mathrm{S}}^{\mathbb{R}}$ for $0 < \beta$. -/
theorem leftce_downward_closed_real {α β : ℝ}
    (hβ : 0 < β) (hlβ : IsLeftComputableReal β) (hr : RealSolovayReducible α β) :
    IsLeftComputableReal α := by
  rw [realSolovayReducible_iff] at hr
  obtain ⟨f, _, hf⟩ := hr
  have hα : 0 < α := (hf.mapsTo ⟨le_rfl, hβ⟩).1.trans_lt (hf.mapsTo ⟨le_rfl, hβ⟩).2
  exact ((leftce_standalone_equivalence_real hβ hα hlβ).out 2 1 :
    (∃ f : ℝ → ℝ, IsRTranslationFun f β α) ↔ IsLeftComputableReal α).mp ⟨f, hf⟩

/-- Upward closure of left-c.e. reals under $\le_{\mathrm{S}}^{\mathbb{R}}$ for $0 \le \beta$. -/
theorem leftce_upward_closed_real {α β : ℝ}
    (hβ : 0 ≤ β) (hlα : IsLeftComputableReal α) (hr : RealSolovayReducible α β) :
    IsLeftComputableReal β := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa using isLeftComputableReal_ratCast 0
  · rw [realSolovayReducible_iff] at hr
    obtain ⟨f, _, hf⟩ := hr
    have hα : 0 < α := (hf.mapsTo ⟨le_rfl, hβ_pos⟩).1.trans_lt (hf.mapsTo ⟨le_rfl, hβ_pos⟩).2
    exact ((leftce_standalone_equivalence_real hα hβ_pos hlα).out 3 1 :
      (∃ f : ℝ → ℝ, IsRTranslationFun f β α) ↔ IsLeftComputableReal β).mp ⟨f, hf⟩

/-- For $0 < \beta$, $\alpha \le_{\mathrm{S}}^{\mathbb{R}} \beta$ preserves left-c.e. reals both
upwards and downwards. -/
theorem leftce_closed_real {α β : ℝ}
    (hβ : 0 < β) (hr : RealSolovayReducible α β) :
    IsLeftComputableReal α ↔ IsLeftComputableReal β :=
  ⟨fun hlα ↦ leftce_upward_closed_real hβ.le hlα hr,
   fun hlβ ↦ leftce_downward_closed_real hβ hlβ hr⟩

private lemma constant_isRTranslationFun_of_nonpos {α β : ℝ} (hβ : β ≤ 0) :
    IsRTranslationFun (fun _ ↦ α) β α :=
  isRTranslationFun_iff.mpr
    ⟨isType2ComputableOn_iff.mpr ⟨Code.zero, type2ComputesOn_iff.mpr fun _ hx ↦
        False.elim (not_lt_of_ge hβ (hx.1.trans_lt hx.2))⟩,
      fun _ hx ↦ False.elim (not_lt_of_ge hβ (hx.1.trans_lt hx.2)),
      tendsto_const_nhds⟩

/-- Boundary counterexample for nonpositive reals: at $\alpha = 1/2 > 0$ and $\beta = 0$ (both
left-c.e.), no $\mathbb{R}$-translation function from $1/2$ to $0$ exists; and there exists a
non-left-c.e. real $\beta < 0$ admitting an $\mathbb{R}$-translation function to $1/2$. -/
theorem counterexample_leftce_equiv_real_nonpos :
    (IsLeftComputableReal (1 / 2 : ℝ) ∧ IsLeftComputableReal 0 ∧
      ¬ ∃ f : ℝ → ℝ, IsRTranslationFun f (1 / 2) 0) ∧
    (∃ β : ℝ, β < 0 ∧ ¬ IsLeftComputableReal β ∧
      ∃ f : ℝ → ℝ, IsRTranslationFun f β (1 / 2)) := by
  refine ⟨⟨by simpa using isLeftComputableReal_ratCast (1 / 2),
      by simpa using isLeftComputableReal_ratCast 0, ?_⟩, ?_⟩
  · rintro ⟨f, hf⟩
    have h := hf.mapsTo ⟨le_rfl, by norm_num⟩
    linarith [h.1, h.2]
  · obtain ⟨_, β, hβ_neg, _, hβ_not_lce, _⟩ := counterexample_leftce_upward_closed_monotone_neg
    exact ⟨β, hβ_neg, hβ_not_lce, fun _ ↦ 1 / 2, constant_isRTranslationFun_of_nonpos hβ_neg.le⟩

/-- Boundary counterexample at $\beta = 0 \in [0, 1)$: downward closure of left-c.e. reals under
$\le_{\mathrm{S}}^{\mathbb{R}}$ fails at $\beta = 0$ because $[0, 0) = \emptyset$ allows the
constant map $f \equiv \alpha$ to witness $\alpha \le_{\mathrm{S}}^{\mathbb{R}} 0$ for
non-left-c.e. $\alpha \in (0, 1)$. -/
theorem counterexample_leftce_downward_closed_real_nonpos :
    ∃ α β : ℝ, β = 0 ∧ IsLeftComputableReal β ∧ ¬ IsLeftComputableReal α ∧
      RealSolovayReducible α β := by
  obtain ⟨α, _, hα_not_lce, _⟩ := one_solovay_reducible_to_nonleftce
  refine ⟨α, 0, rfl, by simpa using isLeftComputableReal_ratCast 0, hα_not_lce, ?_⟩
  exact realSolovayReducible_iff.mpr
    ⟨fun _ ↦ α, ⟨0, LipschitzWith.const α⟩, constant_isRTranslationFun_of_nonpos le_rfl⟩

/-- Boundary counterexample for $\beta < 0$: upward closure of left-c.e. reals under
$\le_{\mathrm{S}}^{\mathbb{R}}$ fails when $\beta < 0$ because $[0, \beta) = \emptyset$ allows
$1 \le_{\mathrm{S}}^{\mathbb{R}} \beta$ for non-left-c.e. $\beta < 0$. -/
theorem counterexample_leftce_upward_closed_real_neg :
    ∃ α β : ℝ, β < 0 ∧ IsLeftComputableReal α ∧ ¬ IsLeftComputableReal β ∧
      RealSolovayReducible α β := by
  obtain ⟨_, β, hβ_neg, _, hβ_not_lce, _⟩ := counterexample_leftce_upward_closed_monotone_neg
  refine ⟨1, β, hβ_neg, by simpa using isLeftComputableReal_ratCast 1, hβ_not_lce, ?_⟩
  exact realSolovayReducible_iff.mpr
    ⟨fun _ ↦ 1, ⟨0, LipschitzWith.const 1⟩, constant_isRTranslationFun_of_nonpos hβ_neg.le⟩

end LeftCEEquivalence

end Papers.arxiv_2410_15563
