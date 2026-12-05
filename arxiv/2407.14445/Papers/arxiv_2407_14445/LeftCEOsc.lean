module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.Defs

import Papers.arxiv_2407_14445.LeftCEIndex
import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# Oscillating Nonmonotone Translation Functions

This module formalizes the Section 1 counterexample proposition
from `arXiv:2407.14445`: whenever $\alpha \le_S \beta$ on left-c.e. reals in $(0, 1)$ with
Solovay constant $c$, there exists a (nonmonotone) translation function $g$ witnessing
`SolovayRedVia α β c g` whose quotient $(\alpha - g(q)) / (\beta - q)$ oscillates along
`ratLeftFilter β` with $\liminf = 0$ and $\limsup > 0$.

## Main declarations

- `exists_nonmonotone_translationFn_oscillating`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - Section 1 nonmonotone oscillation proposition:
    `exists_nonmonotone_translationFn_oscillating`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability

section NonmonotoneOscillation

private def findPowAux (base r : ℚ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if r = base ^ (m + 1) then m + 1 else findPowAux base r m

private lemma computable_findPowAux (base : ℚ) : Computable₂ (findPowAux base) := by
  have heq : Computable fun p : ℚ × (ℕ × ℕ) ↦ decide (p.1 = base ^ (p.2.1 + 1)) :=
    Primrec.eq.decide.to_comp.comp Computable.fst
      (computable_rat_pow.comp (Computable.const base)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  have hstep : Computable fun p : ℚ × (ℕ × ℕ) ↦
      if p.1 = base ^ (p.2.1 + 1) then p.2.1 + 1 else p.2.2 :=
    (Computable.cond heq (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).of_eq fun p ↦ by
      by_cases h : p.1 = base ^ (p.2.1 + 1) <;> simp [h]
  refine Computable₂.mk <|
    (Computable.nat_rec Computable.snd (Computable.const 0)
      (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂).of_eq
      fun ⟨r, m⟩ ↦ ?_
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [findPowAux]
    split_ifs <;> simp_all

private lemma findPowAux_pos_spec {base r : ℚ} :
    ∀ {m : ℕ}, 0 < findPowAux base r m → r = base ^ (findPowAux base r m)
  | 0, h => by simp [findPowAux] at h
  | m + 1, h => by
    dsimp only [findPowAux] at h ⊢
    split_ifs at h ⊢ with heq
    · exact heq
    · exact findPowAux_pos_spec h

private lemma findPowAux_eq_of_eq {base : ℚ} (hbase : 1 < base) {k : ℕ} (hk : 1 ≤ k) :
    ∀ {m : ℕ}, k ≤ m → findPowAux base (base ^ k) m = k
  | 0, h => by omega
  | m + 1, h => by
    rw [findPowAux]
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hne : base ^ k ≠ base ^ (m + 1) := (pow_lt_pow_right₀ hbase hlt).ne
      simp only [hne, ↓reduceIte]
      exact findPowAux_eq_of_eq hbase hk (Nat.le_of_lt_succ hlt)

private def findPow (base r : ℚ) : ℕ :=
  findPowAux base r r.num.natAbs

private lemma computable_findPow (base : ℚ) : Computable (findPow base) :=
  (computable_findPowAux base).comp Computable.id
    (primrec_int_natAbs.to_comp.comp computable_rat_num)

private lemma findPow_pos_spec {base r : ℚ} (h : 0 < findPow base r) :
    r = base ^ (findPow base r) :=
  findPowAux_pos_spec h

private lemma findPow_pow_eq {base : ℕ} (hbase : 2 ≤ base) {k : ℕ} (hk : 1 ≤ k) :
    findPow (base : ℚ) ((base : ℚ) ^ k) = k := by
  have hcast : ((base : ℚ) ^ k) = (((base ^ k : ℕ) : ℚ)) := by norm_cast
  have hnum : ((base : ℚ) ^ k).num.natAbs = base ^ k := by
    rw [hcast, Rat.num_natCast, Int.natAbs_natCast]
  have hkle : k ≤ base ^ k :=
    (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hbase k)
  rw [findPow, hnum]
  exact findPowAux_eq_of_eq (by exact_mod_cast (by omega : 1 < base)) hk hkle

private lemma three_pow_mod_two (j : ℕ) : (3 ^ j) % 2 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_three_pow_disjoint {k j : ℕ} (hk : 1 ≤ k) :
    (1 : ℚ) / (2 : ℚ) ^ k + (1 : ℚ) / (3 : ℚ) ^ j ≠ 1 := by
  intro heq
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h3 : (3 : ℚ) ^ j ≠ 0 := by positivity
  have hmul : (3 : ℚ) ^ j + (2 : ℚ) ^ k = (2 : ℚ) ^ k * (3 : ℚ) ^ j := by
    field_simp at heq
    linarith
  have hnat : 3 ^ j + 2 ^ k = 2 ^ k * 3 ^ j := by exact_mod_cast hmul
  have hdvd2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hdvd_rhs : 2 ∣ 2 ^ k * 3 ^ j := dvd_mul_of_dvd_left hdvd2 _
  have hdvd3 : 2 ∣ 3 ^ j := (Nat.dvd_add_left hdvd2).mp (hnat ▸ hdvd_rhs)
  have hmod := three_pow_mod_two j
  omega

private def oscBranch₃ (a b : ℕ → ℚ) (c' : ℚ) (q : ℚ) (n : ℕ) : ℚ :=
  let k₃ := findPow 3 ((b (n + 1) - b n) / (b (n + 1) - q))
  if 0 < k₃ then
    let v := a (n + 1 + k₃) - c' * (b (n + 1 + k₃) - b (n + 1))
    if 0 ≤ v then v else a (n + 1)
  else
    a (n + 1)

private def oscOut (a b : ℕ → ℚ) (c' : ℚ) (q : ℚ) (m : ℕ) : ℚ :=
  if m = 0 then a 0
  else
    let n := m - 1
    let k₂ := findPow 2 ((b (n + 1) - b n) / (q - b n))
    if 0 < k₂ then a (n + k₂) else oscBranch₃ a b c' q n

private lemma computable_oscBranch₃ {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b)
    (c' : ℚ) : Computable₂ (oscBranch₃ a b c') := by
  let k₃ : ℚ × ℕ → ℕ := fun p ↦ findPow 3 ((b (p.2 + 1) - b p.2) / (b (p.2 + 1) - p.1))
  let v : ℚ × ℕ → ℚ := fun p ↦ a (p.2 + 1 + k₃ p) - c' * (b (p.2 + 1 + k₃ p) - b (p.2 + 1))
  have hbn : Computable fun p : ℚ × ℕ ↦ b p.2 := hb.comp Computable.snd
  have hbn1 : Computable fun p : ℚ × ℕ ↦ b (p.2 + 1) :=
    hb.comp (Computable.succ.comp Computable.snd)
  have han1 : Computable fun p : ℚ × ℕ ↦ a (p.2 + 1) :=
    ha.comp (Computable.succ.comp Computable.snd)
  have hk₃ : Computable k₃ :=
    (computable_findPow 3).comp
      (computable_rat_div.comp (computable_rat_sub.comp hbn1 hbn)
        (computable_rat_sub.comp hbn1 Computable.fst))
  have hidx₃ : Computable fun p : ℚ × ℕ ↦ p.2 + 1 + k₃ p :=
    Primrec.nat_add.to_comp.comp (Computable.succ.comp Computable.snd) hk₃
  have hv : Computable v :=
    computable_rat_sub.comp (ha.comp hidx₃)
      (computable_rat_mul.comp (Computable.const c')
        (computable_rat_sub.comp (hb.comp hidx₃) hbn1))
  have hpos₃ : Computable fun p : ℚ × ℕ ↦ decide (0 < k₃ p) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hk₃
  have hnonneg : Computable fun p : ℚ × ℕ ↦ decide (0 ≤ v p) :=
    computable_decide_rat_le (Computable.const 0) hv
  refine Computable₂.mk <| (Computable.cond hpos₃ (Computable.cond hnonneg hv han1) han1).of_eq
    fun p ↦ ?_
  dsimp only [oscBranch₃]
  by_cases h1 : 0 < k₃ p
  · by_cases h2 : 0 ≤ v p <;> simp [k₃, v, h1, h2]
  · simp [k₃, h1]

private lemma computable_oscOut_pred {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b)
    (c' : ℚ) : Computable fun p : ℚ × ℕ ↦
      let n := p.2 - 1
      let k₂ := findPow 2 ((b (n + 1) - b n) / (p.1 - b n))
      if 0 < k₂ then a (n + k₂) else oscBranch₃ a b c' p.1 n := by
  have hn : Computable fun p : ℚ × ℕ ↦ p.2 - 1 :=
    Primrec.pred.to_comp.comp Computable.snd
  have hbn : Computable fun p : ℚ × ℕ ↦ b (p.2 - 1) := hb.comp hn
  have hbn1 : Computable fun p : ℚ × ℕ ↦ b ((p.2 - 1) + 1) :=
    hb.comp (Computable.succ.comp hn)
  have hk₂ : Computable fun p : ℚ × ℕ ↦
      findPow 2 ((b ((p.2 - 1) + 1) - b (p.2 - 1)) / (p.1 - b (p.2 - 1))) :=
    (computable_findPow 2).comp
      (computable_rat_div.comp (computable_rat_sub.comp hbn1 hbn)
        (computable_rat_sub.comp Computable.fst hbn))
  have hidx₂ : Computable fun p : ℚ × ℕ ↦
      (p.2 - 1) + findPow 2 ((b ((p.2 - 1) + 1) - b (p.2 - 1)) / (p.1 - b (p.2 - 1))) :=
    Primrec.nat_add.to_comp.comp hn hk₂
  have hpos₂ : Computable fun p : ℚ × ℕ ↦
      decide (0 < findPow 2 ((b ((p.2 - 1) + 1) - b (p.2 - 1)) / (p.1 - b (p.2 - 1)))) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hk₂
  have hbr : Computable fun p : ℚ × ℕ ↦ oscBranch₃ a b c' p.1 (p.2 - 1) :=
    (computable_oscBranch₃ ha hb c').comp Computable.fst hn
  refine (Computable.cond hpos₂ (ha.comp hidx₂) hbr).of_eq fun p ↦ ?_
  dsimp only
  by_cases h1 : 0 < findPow 2 ((b ((p.2 - 1) + 1) - b (p.2 - 1)) / (p.1 - b (p.2 - 1)))
  · simp only [h1, decide_true, Bool.cond_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.cond_false, ↓reduceIte]

private lemma computable_oscOut {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b) (c' : ℚ) :
    Computable₂ (oscOut a b c') := by
  have hzero : Computable fun p : ℚ × ℕ ↦ decide (p.2 = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  refine Computable₂.mk <|
    (Computable.cond hzero (Computable.const (a 0))
      (computable_oscOut_pred ha hb c')).of_eq fun p ↦ ?_
  dsimp only [oscOut]
  by_cases hm : p.2 = 0
  · simp only [hm, decide_true, Bool.cond_true, ↓reduceIte]
  · simp only [hm, decide_false, Bool.cond_false, ↓reduceIte]

private def oscFn (a b : ℕ → ℚ) (c' : ℚ) (q : ℚ) : Part ℚ :=
  (strictSearchIndex b q).map (oscOut a b c' q)

private lemma oscFn_dom_iff {a b : ℕ → ℚ} {c' : ℚ} {q : ℚ} :
    (oscFn a b c' q).Dom ↔ 0 ≤ q ∧ q < 1 ∧ ∃ m : ℕ, q < b m :=
  strictSearchIndex_dom_iff

private lemma oscFn_get {a b : ℕ → ℚ} {c' : ℚ} {q : ℚ} (h : (oscFn a b c' q).Dom) :
    (oscFn a b c' q).get h = oscOut a b c' q ((strictSearchIndex b q).get h) :=
  rfl

private lemma oscFn_eval_dyadic {a b : ℕ → ℚ} {c' : ℚ} {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hb_strict : StrictMono b)
    (hb : IsStrictUnitLeftCEApprox b β) (n k : ℕ) (hk : 1 ≤ k) :
    let q := b n + (b (n + 1) - b n) / (2 : ℚ) ^ k
    0 ≤ q ∧ (q : ℝ) < β ∧ (b n : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b (n + 1) : ℝ) ∧
      partRatVal (oscFn a b c') q = a (n + k) := by
  intro q
  obtain ⟨_, hb_mono, hb_bnds, _⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hgap : 0 < b (n + 1) - b n := sub_pos.mpr (hb_strict (Nat.lt_succ_self n))
  have h2ge : (2 : ℚ) ≤ (2 : ℚ) ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hstep_pos : 0 < (b (n + 1) - b n) / (2 : ℚ) ^ k := div_pos hgap (by positivity)
  have hstep_lt : (b (n + 1) - b n) / (2 : ℚ) ^ k < b (n + 1) - b n := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hbn_lt_q : b n < q := by dsimp only [q]; linarith
  have hq_lt_bn1 : q < b (n + 1) := by dsimp only [q]; linarith
  have hq0 : 0 ≤ q := (hb_bnds n).1.trans hbn_lt_q.le
  have hqβ : (q : ℝ) < β := (Rat.cast_lt.mpr hq_lt_bn1).trans (hb_bnds (n + 1)).2
  have hdom : (oscFn a b c' q).Dom :=
    oscFn_dom_iff.mpr
      ⟨hq0, Rat.cast_lt.mp (hqβ.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ))), n + 1, hq_lt_bn1⟩
  have hidx_eq : (strictSearchIndex b q).get hdom = n + 1 := by
    set m := (strictSearchIndex b q).get hdom
    have hm := strictSearchIndex_spec hdom
    have hm_le : m ≤ n + 1 := by
      by_contra hlt
      exact not_lt.mpr (hm.2.2.2 (n + 1) (not_le.mp hlt)) hq_lt_bn1
    have hn_lt : n < m := by
      by_contra hle
      exact not_lt.mpr ((hb_mono (not_lt.mp hle)).trans hbn_lt_q.le) hm.2.2.1
    omega
  have hratio : (b (n + 1) - b n) / (q - b n) = (2 : ℚ) ^ k := by
    have hsub : q - b n = (b (n + 1) - b n) / (2 : ℚ) ^ k := by dsimp only [q]; ring
    rw [hsub, div_div_eq_mul_div, mul_div_cancel_left₀ _ hgap.ne']
  have hfp : findPow 2 ((b (n + 1) - b n) / (q - b n)) = k := by
    rw [hratio]
    exact findPow_pow_eq (base := 2) le_rfl hk
  refine ⟨hq0, hqβ, Rat.cast_lt.mpr hbn_lt_q, Rat.cast_lt.mpr hq_lt_bn1, ?_⟩
  rw [partRatVal_eq_get hdom, oscFn_get hdom, hidx_eq, oscOut]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hfp, show 0 < k by omega]

private lemma oscFn_eval_ternary {a b : ℕ → ℚ} {c' : ℚ} {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hb_strict : StrictMono b)
    (hb : IsStrictUnitLeftCEApprox b β) (n k : ℕ) (hk : 1 ≤ k) :
    let q := b (n + 1) - (b (n + 1) - b n) / (3 : ℚ) ^ k
    let v := a (n + 1 + k) - c' * (b (n + 1 + k) - b (n + 1))
    0 ≤ q ∧ (q : ℝ) < β ∧ (b n : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b (n + 1) : ℝ) ∧
      partRatVal (oscFn a b c') q = (if 0 ≤ v then v else a (n + 1)) := by
  intro q v
  obtain ⟨_, hb_mono, hb_bnds, _⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hgap : 0 < b (n + 1) - b n := sub_pos.mpr (hb_strict (Nat.lt_succ_self n))
  have h3ge : (3 : ℚ) ≤ (3 : ℚ) ^ k := by
    have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hstep_pos : 0 < (b (n + 1) - b n) / (3 : ℚ) ^ k := div_pos hgap (by positivity)
  have hstep_lt : (b (n + 1) - b n) / (3 : ℚ) ^ k < b (n + 1) - b n := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hbn_lt_q : b n < q := by dsimp only [q]; linarith
  have hq_lt_bn1 : q < b (n + 1) := by dsimp only [q]; linarith
  have hq0 : 0 ≤ q := (hb_bnds n).1.trans hbn_lt_q.le
  have hqβ : (q : ℝ) < β := (Rat.cast_lt.mpr hq_lt_bn1).trans (hb_bnds (n + 1)).2
  have hdom : (oscFn a b c' q).Dom :=
    oscFn_dom_iff.mpr
      ⟨hq0, Rat.cast_lt.mp (hqβ.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ))), n + 1, hq_lt_bn1⟩
  have hidx_eq : (strictSearchIndex b q).get hdom = n + 1 := by
    set m := (strictSearchIndex b q).get hdom
    have hm := strictSearchIndex_spec hdom
    have hm_le : m ≤ n + 1 := by
      by_contra hlt
      exact not_lt.mpr (hm.2.2.2 (n + 1) (not_le.mp hlt)) hq_lt_bn1
    have hn_lt : n < m := by
      by_contra hle
      exact not_lt.mpr ((hb_mono (not_lt.mp hle)).trans hbn_lt_q.le) hm.2.2.1
    omega
  have hk₂_zero : findPow 2 ((b (n + 1) - b n) / (q - b n)) = 0 := by
    by_contra hne
    have hpos : 0 < findPow 2 ((b (n + 1) - b n) / (q - b n)) := Nat.pos_of_ne_zero hne
    set j := findPow 2 ((b (n + 1) - b n) / (q - b n))
    have hspec : (b (n + 1) - b n) / (q - b n) = (2 : ℚ) ^ j := findPow_pos_spec hpos
    have hq_sub : q - b n = (b (n + 1) - b n) / (2 : ℚ) ^ j := by
      have hne_sub : q - b n ≠ 0 := (sub_pos.mpr hbn_lt_q).ne'
      have h2ne : (2 : ℚ) ^ j ≠ 0 := by positivity
      rw [eq_div_iff h2ne]
      rw [div_eq_iff hne_sub] at hspec
      linarith
    have hsum : (1 : ℚ) / (2 : ℚ) ^ j + (1 : ℚ) / (3 : ℚ) ^ k = 1 := by
      have hsum_gap : (b (n + 1) - b n) / (2 : ℚ) ^ j + (b (n + 1) - b n) / (3 : ℚ) ^ k =
          b (n + 1) - b n := by dsimp only [q] at hq_sub; linarith
      have hfac : (b (n + 1) - b n) * ((1 : ℚ) / (2 : ℚ) ^ j + (1 : ℚ) / (3 : ℚ) ^ k) =
          (b (n + 1) - b n) * 1 := by ring_nf at hsum_gap ⊢; linarith
      exact mul_left_cancel₀ hgap.ne' hfac
    exact two_pow_three_pow_disjoint hpos hsum
  have hratio₃ : (b (n + 1) - b n) / (b (n + 1) - q) = (3 : ℚ) ^ k := by
    have hsub : b (n + 1) - q = (b (n + 1) - b n) / (3 : ℚ) ^ k := by dsimp only [q]; ring
    rw [hsub, div_div_eq_mul_div, mul_div_cancel_left₀ _ hgap.ne']
  have hk₃ : findPow 3 ((b (n + 1) - b n) / (b (n + 1) - q)) = k := by
    rw [hratio₃]
    exact findPow_pow_eq (base := 3) (by norm_num) hk
  refine ⟨hq0, hqβ, Rat.cast_lt.mpr hbn_lt_q, Rat.cast_lt.mpr hq_lt_bn1, ?_⟩
  rw [partRatVal_eq_get hdom, oscFn_get hdom, hidx_eq, oscOut]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hk₂_zero, lt_self_iff_false,
    oscBranch₃, hk₃, show 0 < k by omega, v]

private lemma solovayRedVia_oscFn {a b : ℕ → ℚ} {c' : ℚ} {α β c : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ha : IsStrictUnitLeftCEApprox a α) (hb_strict : StrictMono b)
    (hb : IsStrictUnitLeftCEApprox b β)
    (hbound : ∀ n : ℕ, α - (a n : ℝ) < c * (β - (b n : ℝ)))
    (hc'_pos : (0 : ℚ) < c') (hc'_le : (c' : ℝ) ≤ c) :
    SolovayRedVia α β c (oscFn a b c') := by
  obtain ⟨ha_comp, ha_mono, ha_bnds, _⟩ := isStrictUnitLeftCEApprox_iff.mp ha
  obtain ⟨hb_comp, _, hb_bnds, hb_tend⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hc_pos : 0 < c := lt_of_lt_of_le (Rat.cast_pos.mpr hc'_pos) hc'_le
  refine solovayRedVia_of_solovay_cond hβ.1
    ((partrec_strictSearchIndex hb_comp).map (computable_oscOut ha_comp hb_comp c')) ?_ ?_
  · intro q hq
    obtain ⟨hq0, hq1, _, _⟩ := strictSearchIndex_spec hq
    rw [oscFn_get hq]
    refine ⟨hq0, hq1, ?_, ?_⟩
    · cases hm : (strictSearchIndex b q).get hq with
      | zero =>
        simp only [oscOut, ↓reduceIte]
        exact (ha_bnds 0).1
      | succ n =>
        simp only [oscOut, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oscBranch₃]
        split_ifs with h2 h3 hv
        · exact (ha_bnds _).1
        · exact hv
        · exact (ha_bnds _).1
        · exact (ha_bnds _).1
    · have hα1 : α < ((1 : ℚ) : ℝ) := by simpa using hα.2
      cases hm : (strictSearchIndex b q).get hq with
      | zero =>
        simp only [oscOut, ↓reduceIte]
        exact Rat.cast_lt.mp ((ha_bnds 0).2.trans hα1)
      | succ n =>
        simp only [oscOut, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oscBranch₃]
        split_ifs with h2 h3 hv
        · exact Rat.cast_lt.mp ((ha_bnds _).2.trans hα1)
        · set k₃ := findPow 3 ((b (n + 1) - b n) / (b (n + 1) - q))
          have hpos_diff : 0 < b (n + 1 + k₃) - b (n + 1) :=
            sub_pos.mpr (hb_strict (by omega))
          have hvlt : a (n + 1 + k₃) - c' * (b (n + 1 + k₃) - b (n + 1)) < a (n + 1 + k₃) := by
            nlinarith
          exact Rat.cast_lt.mp (((Rat.cast_lt.mpr hvlt).trans (ha_bnds _).2).trans hα1)
        · exact Rat.cast_lt.mp ((ha_bnds _).2.trans hα1)
        · exact Rat.cast_lt.mp ((ha_bnds _).2.trans hα1)
  · intro q hq0 hqβ
    obtain ⟨m₀, hm₀⟩ := (hb_tend.eventually (lt_mem_nhds hqβ)).exists
    have hdom : (oscFn a b c' q).Dom :=
      oscFn_dom_iff.mpr
        ⟨hq0, Rat.cast_lt.mp (hqβ.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ))),
          m₀, Rat.cast_lt.mp hm₀⟩
    have hqm : (q : ℝ) < (b ((strictSearchIndex b q).get hdom) : ℝ) :=
      Rat.cast_lt.mpr (strictSearchIndex_spec hdom).2.2.1
    refine ⟨hdom, ?_⟩
    rw [oscFn_get hdom]
    cases hm : (strictSearchIndex b q).get hdom with
    | zero =>
      rw [hm] at hqm
      simp only [oscOut, ↓reduceIte]
      have h0 := hbound 0
      exact ⟨sub_pos.mpr (ha_bnds 0).2, by nlinarith⟩
    | succ n =>
      rw [hm] at hqm
      simp only [oscOut, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oscBranch₃]
      split_ifs with h2 h3 hv
      · set k₂ := findPow 2 ((b (n + 1) - b n) / (q - b n))
        have hale : (a (n + 1) : ℝ) ≤ (a (n + k₂) : ℝ) :=
          Rat.cast_le.mpr (ha_mono (by omega))
        have hbn1 := hbound (n + 1)
        exact ⟨sub_pos.mpr (ha_bnds _).2, by nlinarith⟩
      · set k₃ := findPow 3 ((b (n + 1) - b n) / (b (n + 1) - q))
        have hdiff_pos : (0 : ℝ) < (b (n + 1 + k₃) : ℝ) - (b (n + 1) : ℝ) :=
          sub_pos.mpr (Rat.cast_lt.mpr (hb_strict (by omega)))
        have hbnk := hbound (n + 1 + k₃)
        have ha_lt := (ha_bnds (n + 1 + k₃)).2
        have hc'_pos_r : (0 : ℝ) < (c' : ℝ) := Rat.cast_pos.mpr hc'_pos
        push_cast
        exact ⟨by nlinarith, by nlinarith⟩
      · have hbn1 := hbound (n + 1)
        exact ⟨sub_pos.mpr (ha_bnds _).2, by nlinarith⟩
      · have hbn1 := hbound (n + 1)
        exact ⟨sub_pos.mpr (ha_bnds _).2, by nlinarith⟩

/-- For any left-c.e. reals $\alpha \in [0, 1)$ and $\beta \in (0, 1)$ with $\alpha \le_S \beta$
via a Solovay constant $c$, there exists a (nonmonotone) translation function $g$ witnessing
`SolovayRedVia α β c g` whose quotient $(\alpha - g(q)) / (\beta - q)$ oscillates along
`ratLeftFilter β` with $\liminf = 0$ and $\limsup > 0$. -/
theorem exists_nonmonotone_translationFn_oscillating {α β c : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hsol : SolovayRedWithConst α β c) :
    ∃ g : ℚ →. ℚ, SolovayRedVia α β c g ∧
      Filter.liminf (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
        (ratLeftFilter β) = 0 ∧
      0 < Filter.limsup (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
        (ratLeftFilter β) := by
  obtain ⟨g₀, hg₀⟩ := solovayRedWithConst_iff.mp hsol
  have hα_pos : 0 < α := (solovayRedVia_iff.mp hg₀).1.pos_right
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα.2⟩
  obtain ⟨b, hb_strict, hb⟩ := exists_strictMono_isStrictUnitLeftCEApprox hβ hβ_lce
  obtain ⟨_, _, hb_bnds, hb_tend⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  obtain ⟨a₀, ha₀⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hα_Ioo hα_lce
  obtain ⟨ha₀_comp, ha₀_mono, ha₀_bnds, ha₀_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha₀
  obtain ⟨f, hf_comp, hf_bound⟩ := exists_index_of_solovayRedWithConst hsol ha₀ hb
  let F := runningIndexMax f
  let a : ℕ → ℚ := fun n ↦ a₀ (F n)
  have ha : IsStrictUnitLeftCEApprox a α :=
    isStrictUnitLeftCEApprox_iff.mpr ⟨ha₀_comp.comp (computable_runningIndexMax hf_comp),
      ha₀_mono.comp (monotone_runningIndexMax f), fun n ↦ ha₀_bnds (F n),
      ha₀_tend.comp (Filter.tendsto_atTop_mono (self_le_runningIndexMax f) Filter.tendsto_id)⟩
  obtain ⟨_, _, ha_bnds, ha_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha
  have hbound : ∀ n : ℕ, α - (a n : ℝ) < c * (β - (b n : ℝ)) := fun n ↦ by
    have hle : (a₀ (f n) : ℝ) ≤ (a n : ℝ) :=
      Rat.cast_le.mpr (ha₀_mono (le_runningIndexMax_apply f n))
    linarith [hf_bound n]
  have hc_pos : 0 < c := by
    have h0 := hbound 0
    have ha0 : 0 < α - (a 0 : ℝ) := sub_pos.mpr (ha_bnds 0).2
    have hb0 : 0 < β - (b 0 : ℝ) := sub_pos.mpr (hb_bnds 0).2
    nlinarith
  obtain ⟨c', hc'_pos_r, hc'_lt_min⟩ := exists_rat_btwn (lt_min hc_pos one_pos)
  have hc'_pos : (0 : ℚ) < c' := Rat.cast_pos.mp hc'_pos_r
  have hc'_le : (c' : ℝ) ≤ c := (lt_min_iff.mp hc'_lt_min).1.le
  let g := oscFn a b c'
  have hg_sol : SolovayRedVia α β c g :=
    solovayRedVia_oscFn hα_Ioo hβ ha hb_strict hb hbound hc'_pos hc'_le
  let ρ : ℚ → ℝ := fun q ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))
  have hneBot : Filter.NeBot (ratLeftFilter β) := ratLeftFilter_neBot β
  have hρ_ev_nonneg : ∀ᶠ q : ℚ in ratLeftFilter β, (0 : ℝ) ≤ ρ q := by
    rw [eventually_ratLeftFilter_iff]
    refine ⟨0, hβ.1, fun q hq0 hqβ ↦ ?_⟩
    obtain ⟨h, hpos, _⟩ := (solovayRedVia_iff.mp hg_sol).2 q (Rat.cast_nonneg.mp hq0.le) hqβ
    dsimp only [ρ]
    rw [partRatVal_eq_get h]
    exact div_nonneg hpos.le (sub_pos.mpr hqβ).le
  have hρ_ev_le_c : ∀ᶠ q : ℚ in ratLeftFilter β, ρ q ≤ c := by
    rw [eventually_ratLeftFilter_iff]
    refine ⟨0, hβ.1, fun q hq0 hqβ ↦ ?_⟩
    obtain ⟨h, _, hlt⟩ := (solovayRedVia_iff.mp hg_sol).2 q (Rat.cast_nonneg.mp hq0.le) hqβ
    dsimp only [ρ]
    rw [partRatVal_eq_get h, div_le_iff₀ (sub_pos.mpr hqβ)]
    exact hlt.le
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) (ratLeftFilter β) ρ := ⟨0, hρ_ev_nonneg⟩
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) (ratLeftFilter β) ρ := ⟨c, hρ_ev_le_c⟩
  have hliminf_ge : 0 ≤ Filter.liminf ρ (ratLeftFilter β) :=
    Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge hρ_ev_nonneg
  have hliminf_le : Filter.liminf ρ (ratLeftFilter β) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ hbdd_ge
    rw [Filter.frequently_iff_forall_eventually_exists_and]
    intro P hP
    rw [eventually_ratLeftFilter_iff] at hP
    obtain ⟨δ, hδ, hPδ⟩ := hP
    obtain ⟨n, hn⟩ := (hb_tend.eventually (lt_mem_nhds hδ)).exists
    have hgap_pos : 0 < β - (b (n + 1) : ℝ) := sub_pos.mpr (hb_bnds (n + 1)).2
    have htarget : α - ε * (β - (b (n + 1) : ℝ)) < α := by nlinarith
    obtain ⟨k, hk1, hk_a⟩ := ((Filter.eventually_ge_atTop 1).and
      ((ha_tend.comp (Filter.tendsto_add_atTop_nat n)).eventually (lt_mem_nhds htarget))).exists
    obtain ⟨_, hqβ, hbn_q, hq_bn1, hgq⟩ :=
      oscFn_eval_dyadic (a := a) (c' := c') hβ hb_strict hb n k hk1
    let q := b n + (b (n + 1) - b n) / (2 : ℚ) ^ k
    refine ⟨q, ?_, hPδ q (hn.trans hbn_q) hqβ⟩
    dsimp only [ρ]
    rw [hgq, div_le_iff₀ (sub_pos.mpr hqβ)]
    have ha_k : α - (a (n + k) : ℝ) < ε * (β - (b (n + 1) : ℝ)) := by
      have hk_a' : α - ε * (β - (b (n + 1) : ℝ)) < (a (k + n) : ℝ) := hk_a
      rw [Nat.add_comm k n] at hk_a'
      linarith
    nlinarith
  have hlimsup_ge : (c' : ℝ) / 2 ≤ Filter.limsup ρ (ratLeftFilter β) := by
    refine Filter.le_limsup_of_frequently_le ?_ hbdd_le
    rw [Filter.frequently_iff_forall_eventually_exists_and]
    intro P hP
    rw [eventually_ratLeftFilter_iff] at hP
    obtain ⟨δ, hδ, hPδ⟩ := hP
    have hβ_thresh : β - α / (2 * (c' : ℝ)) < β := by
      have : 0 < α / (2 * (c' : ℝ)) := div_pos hα_pos (by positivity)
      linarith
    obtain ⟨n, hnδ, hnb⟩ := ((hb_tend.eventually (lt_mem_nhds hδ)).and
      ((hb_tend.comp (Filter.tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds hβ_thresh))).exists
    have hnb' : β - α / (2 * (c' : ℝ)) < (b (n + 1) : ℝ) := hnb
    have hc_small : (c' : ℝ) * (β - (b (n + 1) : ℝ)) < α / 2 := by
      have hsub : β - (b (n + 1) : ℝ) < α / (2 * (c' : ℝ)) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsub hc'_pos_r
      have hne : (c' : ℝ) ≠ 0 := hc'_pos_r.ne'
      have hsimp : (c' : ℝ) * (α / (2 * (c' : ℝ))) = α / 2 := by field_simp
      linarith
    have hgap_pos : 0 < β - (b (n + 1) : ℝ) := sub_pos.mpr (hb_bnds (n + 1)).2
    have hα_half : α / 2 < α := by linarith [hα_pos]
    have hβ_three_qtr : (b (n + 1) : ℝ) + (3 / 4 : ℝ) * (β - (b (n + 1) : ℝ)) < β := by linarith
    have htend_three : Filter.Tendsto
        (fun k : ℕ ↦ ((b (n + 1) : ℝ) - (b n : ℝ)) / (3 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((3 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h1 := h0.const_mul ((b (n + 1) : ℝ) - (b n : ℝ))
      simpa only [mul_zero, inv_pow, div_eq_mul_inv] using h1
    have h3_ev := htend_three.eventually
      (gt_mem_nhds (by linarith : 0 < (1 / 2 : ℝ) * (β - (b (n + 1) : ℝ))))
    have ha_ev := (ha_tend.comp (Filter.tendsto_add_atTop_nat (n + 1))).eventually
      (lt_mem_nhds hα_half)
    have hb_ev := (hb_tend.comp (Filter.tendsto_add_atTop_nat (n + 1))).eventually
      (lt_mem_nhds hβ_three_qtr)
    obtain ⟨k, ⟨⟨hk1, hk_a⟩, hk_b⟩, hk_3⟩ :=
      ((((Filter.eventually_ge_atTop 1).and ha_ev).and hb_ev).and h3_ev).exists
    obtain ⟨_, hqβ, hbn_q, hq_bn1, hgq⟩ :=
      oscFn_eval_ternary (a := a) (c' := c') hβ hb_strict hb n k hk1
    let q := b (n + 1) - (b (n + 1) - b n) / (3 : ℚ) ^ k
    let v := a (n + 1 + k) - c' * (b (n + 1 + k) - b (n + 1))
    have ha_k : α / 2 < (a (n + 1 + k) : ℝ) := by
      have hk_a' : α / 2 < (a (k + (n + 1)) : ℝ) := hk_a
      rwa [Nat.add_comm k (n + 1)] at hk_a'
    have hb_k : (b (n + 1) : ℝ) + (3 / 4 : ℝ) * (β - (b (n + 1) : ℝ)) < (b (n + 1 + k) : ℝ) := by
      have hk_b' : (b (n + 1) : ℝ) + (3 / 4 : ℝ) * (β - (b (n + 1) : ℝ)) < (b (k + (n + 1)) : ℝ) :=
        hk_b
      rwa [Nat.add_comm k (n + 1)] at hk_b'
    have hv_nonneg : 0 ≤ v := by
      have hvr : (0 : ℝ) < (v : ℝ) := by
        dsimp only [v]
        push_cast
        have hltβ : (b (n + 1 + k) : ℝ) < β := (hb_bnds (n + 1 + k)).2
        nlinarith
      exact Rat.cast_nonneg.mp hvr.le
    have hpart_v : partRatVal g q = v := by
      rw [hgq]
      simp only [hv_nonneg, ↓reduceIte, v]
    refine ⟨q, ?_, hPδ q (hnδ.trans hbn_q) hqβ⟩
    dsimp only [ρ]
    rw [hpart_v, le_div_iff₀ (sub_pos.mpr hqβ)]
    have hq_cast : (q : ℝ) = (b (n + 1) : ℝ) - ((b (n + 1) : ℝ) - (b n : ℝ)) / (3 : ℝ) ^ k := by
      dsimp only [q]; push_cast; rfl
    have hv_cast : (v : ℝ) =
        (a (n + 1 + k) : ℝ) - (c' : ℝ) * ((b (n + 1 + k) : ℝ) - (b (n + 1) : ℝ)) := by
      dsimp only [v]; push_cast; rfl
    have hden_le : β - (q : ℝ) ≤ (3 / 2 : ℝ) * (β - (b (n + 1) : ℝ)) := by
      rw [hq_cast]; linarith
    have hnum_ge : (3 / 4 : ℝ) * (c' : ℝ) * (β - (b (n + 1) : ℝ)) ≤ α - (v : ℝ) := by
      rw [hv_cast]
      have hα_ge : (a (n + 1 + k) : ℝ) < α := (ha_bnds (n + 1 + k)).2
      nlinarith
    nlinarith
  exact ⟨g, hg_sol, le_antisymm hliminf_le hliminf_ge, lt_of_lt_of_le (by positivity) hlimsup_ge⟩

/-- Boundary witness at `β = 0`: the standing-interval left endpoint `α = β = 0` admits
left-c.e. approximations `a_n = b_n = 0` with `0 - a_n ≤ 1 * (0 - b_n)`, yet `IsTranslationFn g 0 0`
(and hence `SolovayRedWithConst 0 0 1`) fails because `0 < β` is required for `[0, β) ∩ ℚ` to be
nonempty. -/
theorem not_solovayRedWithConst_zero_zero (c : ℝ) :
    IsLeftComputableReal (0 : ℝ) ∧ IsLeftCEApprox (fun _ : ℕ ↦ (0 : ℚ)) (0 : ℝ) ∧
      ¬ SolovayRedWithConst (0 : ℝ) (0 : ℝ) c := by
  refine ⟨by simpa using isLeftComputableReal_ratCast 0,
    isLeftCEApprox_iff.mpr ⟨Computable.const 0, monotone_const, by simp⟩, fun hsol ↦ ?_⟩
  obtain ⟨g, hg⟩ := solovayRedWithConst_iff.mp hsol
  exact absurd (solovayRedVia_iff.mp hg).1.pos_left (lt_irrefl 0)

end NonmonotoneOscillation

end Papers.arxiv_2407_14445
