module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.SchnorrRandom
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import Papers.arxiv_2410_15563.RDefs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Computable Randomness, Dyadic Interval Covering, and Disjointified Solovay Helpers

This module provides computable randomness, dyadic rational interval-covering, dominated Cauchy
series, and disjointified stage-difference helpers used in Section 2 (`RandomnessClosure.lean`)
of Ivan Titov's paper *Variants of Solovay reducibility* (`arXiv:2410.15563v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2410_15563.computable_realToCantor_of_isComputableReal`,
  `Papers.arxiv_2410_15563.not_isMartinLofRandom_of_isComputableReal`,
  `Papers.arxiv_2410_15563.not_isSchnorrRandom_of_isComputableReal`,
  `Papers.arxiv_2410_15563.mem_Ioo_zero_one_of_isMartinLofRandom_realToCantor`,
  `Papers.arxiv_2410_15563.mem_Ioo_zero_one_of_isSchnorrRandom_realToCantor`.
- `Papers.arxiv_2410_15563.wordLeftRat`, `Papers.arxiv_2410_15563.computable_wordLeftRat`,
  `Papers.arxiv_2410_15563.realToCantor_mem_wordLeftRat_bounds`,
  `Papers.arxiv_2410_15563.coverIntervalLen`, `Papers.arxiv_2410_15563.coverIntervalWords`,
  `Papers.arxiv_2410_15563.computable_coverIntervalWords`,
  `Papers.arxiv_2410_15563.fairCoinMeasure_coverIntervalWords_le`,
  `Papers.arxiv_2410_15563.realToCantor_mem_coverIntervalWords`.
- `Papers.arxiv_2410_15563.isComputablePoint_cauchyRepReal_tsum_of_le`.
- `Papers.arxiv_2410_15563.rawStageList`, `Papers.arxiv_2410_15563.rawStageDiffList`,
  `Papers.arxiv_2410_15563.computable_rawStageDiffList`,
  `Papers.arxiv_2410_15563.cylinderListSet_rawStageDiffList`,
  `Papers.arxiv_2410_15563.sum_toFinset_pow_rawStageDiffList_eq`,
  `Papers.arxiv_2410_15563.tsum_rawStageDiffList_eq`,
  `Papers.arxiv_2410_15563.capturesTotalSolovay_rawStageDiffList_of_capturesSolovay`.

## Source correspondence

- Supporting lemmas for Section 2 (`\label{computable-form-least-degree}` and the upward-closure
  proposition for Martin-Löf and Schnorr randomness under $\le_{\mathrm{cL}}^{\mathrm{open}}$ and
  $\le_{\mathrm{cL}}^{\mathrm{loc}}$) in `Artikel.tex`
  (`arXiv:2410.15563v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology ENNReal

namespace Papers.arxiv_2410_15563

open Computability MeasureTheory

/-! ### Private arithmetic and computability utilities -/

private lemma two_zpow_neg_cast_eq_inv_pow_real (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ)⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma tendsto_two_zpow_neg_real :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [two_zpow_neg_cast_eq_inv_pow_real] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma computable_decide_rat_rel {α : Type*} [Primcodable α] {R : ℚ × ℚ → Prop}
    [DecidablePred R] (hR : ComputablePred R) {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ decide (R (f a, g a)) := by
  obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.mp
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ hR)
  exact hb.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congrFun heq a).symm)

private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  have hget := Computable.list_getElem? (α := β)
  have hstep := Computable.option_casesOn (α := α × (ℕ × List β))
    (hget.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (Computable.cond (hp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const ([] : List β))
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hf))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ, Nat.rec ([] : List β) (fun k ih ↦ Option.casesOn (f a)[k]? ih fun b ↦
      bif p a b then ih ++ [b] else ih) k = ((f a).take k).filter (p a) by
    simpa using this (f a).length
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]
    by_cases hk : k < (f a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.filter_append]
      cases hpk : p a (f a)[k] <;> simp [hpk]
    · have hle : (f a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq
    fun n ↦ ?_
  induction n with | zero => rfl | succ n ih => simp [Nat.pow_succ, ih]

private lemma primrec_binaryWordToNat : Primrec MeasureTheory.binaryWordToNat := by
  have hbit : Primrec fun p : List Bool × (Bool × List Bool × ℕ) ↦ if p.2.1 then 1 else 0 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).of_eq
      fun p ↦ by cases p.2.1 <;> rfl
  have hstep := Primrec.nat_add.comp (Primrec.nat_mul.comp hbit (primrec_two_pow.comp
    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun σ ↦ ?_
  induction σ with
  | nil => rw [MeasureTheory.binaryWordToNat_nil]; rfl
  | cons b u ih => rw [MeasureTheory.binaryWordToNat_cons, ← ih]; rfl

private lemma eq_of_binaryWordToNat_eq_of_length_eq :
    ∀ {σ₁ σ₂ : List Bool},
      MeasureTheory.binaryWordToNat σ₁ = MeasureTheory.binaryWordToNat σ₂ →
      σ₁.length = σ₂.length → σ₁ = σ₂
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | b₁ :: u₁, b₂ :: u₂, hval, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [MeasureTheory.binaryWordToNat_cons, MeasureTheory.binaryWordToNat_cons, hlen] at hval
    have hu₁ := MeasureTheory.binaryWordToNat_lt_two_pow u₁
    have hu₂ := MeasureTheory.binaryWordToNat_lt_two_pow u₂
    rw [hlen] at hu₁
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
    subst hb; rw [eq_of_binaryWordToNat_eq_of_length_eq (by omega) hlen]

/-! ### Computability of `realToCantor x` for computable reals -/

section RealToCantorComputable

private lemma natFloor_two_pow_mul_rat_eq {q : ℚ} (hq : 0 < q) (n : ℕ) :
    ⌊(2 : ℝ) ^ (n + 1) * (q : ℝ)⌋₊ =
      ((2 : ℚ) ^ (n + 1) * q).num.natAbs / ((2 : ℚ) ^ (n + 1) * q).den := by
  set r : ℚ := (2 : ℚ) ^ (n + 1) * q
  have hr_pos : 0 < r := mul_pos (pow_pos (by norm_num) _) hq
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hnum_cast : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le]
  have hr_cast : (2 : ℝ) ^ (n + 1) * (q : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    have h1 : (2 : ℝ) ^ (n + 1) * (q : ℝ) = (r : ℝ) := by dsimp only [r]; push_cast; rfl
    rw [h1, Rat.cast_def r, hnum_cast]
  rw [hr_cast, Nat.floor_eq_iff (by positivity)]
  refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self r.num.natAbs r.den
  · have hlt := Nat.lt_mul_div_succ r.num.natAbs r.den_pos
    rw [mul_comm] at hlt; exact_mod_cast hlt

private lemma computable_realToCantor_of_rat {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    Computable (MeasureTheory.realToCantor (q : ℝ)) := by
  let r : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (n + 1) * q
  have hr_comp : Computable r := computable_rat_mul.comp
    (computable_rat_pow.comp (Computable.const (2 : ℚ)) Primrec.succ.to_comp) (Computable.const q)
  have hk_comp : Computable fun n ↦ (r n).num.natAbs / (r n).den := Primrec.nat_div.to_comp.comp
    (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp hr_comp))
    (computable_rat_den.comp hr_comp)
  have hdec : Computable fun n : ℕ ↦ decide (((r n).num.natAbs / (r n).den) % 2 = 1) :=
    (Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp hk_comp (Computable.const 2))
      (Computable.const 1)).of_eq fun _ ↦ by simp
  refine hdec.of_eq fun n ↦ ?_
  rw [MeasureTheory.realToCantor_of_mem_Ico (Rat.cast_nonneg.mpr hq0.le)
    (by simpa using Rat.cast_lt.mpr hq1) n, natFloor_two_pow_mul_rat_eq hq0 n]

private lemma two_pow_mul_ne_intCast_of_not_rat {x : ℝ} (hirr : ¬ ∃ q : ℚ, (q : ℝ) = x)
    (n : ℕ) (z : ℤ) : (2 : ℝ) ^ (n + 1) * x ≠ (z : ℝ) := by
  intro heq; apply hirr
  refine ⟨(z : ℚ) * (2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ)), ?_⟩; push_cast
  calc ((z : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
      = ((2 : ℝ) ^ (n + 1) * x) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by rw [heq]
    _ = x * ((2 : ℝ) ^ ((n + 1 : ℕ) : ℤ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
        rw [zpow_natCast]; ring
    _ = x := by rw [← zpow_add₀ (by norm_num)]; simp

private lemma computable_realToCantor_of_irrational {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : ¬ ∃ q : ℚ, (q : ℝ) = x)
    {q : ℕ → ℚ} (hqcomp : Computable q) (hqeff : IsEffectiveApprox q)
    (hqtend : Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x)) :
    Computable (MeasureTheory.realToCantor x) := by
  let lo : ℕ → ℕ → ℚ := fun n m ↦ (2 : ℚ) ^ (n + 1) * (q (m + 1) - (2 : ℚ) ^ (-(m : ℤ)))
  let hi : ℕ → ℕ → ℚ := fun n m ↦ (2 : ℚ) ^ (n + 1) * (q (m + 1) + (2 : ℚ) ^ (-(m : ℤ)))
  have hpow2 : Computable fun m : ℕ ↦ (2 : ℚ) ^ (-(m : ℤ)) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp primrec_int_ofNat.to_comp)
  have h2pow : Computable fun nz : ℕ × ℕ ↦ (2 : ℚ) ^ (nz.1 + 1) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)) (Primrec.succ.to_comp.comp Computable.fst)
  have hlo_comp : Computable₂ lo := (computable_rat_mul.comp h2pow
    (computable_rat_sub.comp (hqcomp.comp (Primrec.succ.to_comp.comp Computable.snd))
      (hpow2.comp Computable.snd))).to₂
  have hhi_comp : Computable₂ hi := (computable_rat_mul.comp h2pow
    (computable_rat_add.comp (hqcomp.comp (Primrec.succ.to_comp.comp Computable.snd))
      (hpow2.comp Computable.snd))).to₂
  let P (nz : ℕ × ℕ) : Prop :=
    (nz.2.unpair.2 : ℚ) < lo nz.1 nz.2.unpair.1 ∧
      hi nz.1 nz.2.unpair.1 < ((nz.2.unpair.2 + 1 : ℕ) : ℚ)
  have hm_comp : Computable fun nz : ℕ × ℕ ↦ nz.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hk_comp : Computable fun nz : ℕ × ℕ ↦ nz.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hP : ComputablePred P := Computable.computablePred <|
    (Primrec.and.to_comp.comp
      (computable_decide_rat_rel computablePred_rat_lt
        (computable_rat_ofNat.comp hk_comp) (hlo_comp.comp Computable.fst hm_comp))
      (computable_decide_rat_rel computablePred_rat_lt (hhi_comp.comp Computable.fst hm_comp)
        (computable_rat_ofNat.comp (Primrec.succ.to_comp.comp hk_comp)))).of_eq
      fun _ ↦ by simp [P]
  have hbounds : ∀ (n m : ℕ),
      (lo n m : ℝ) < (2 : ℝ) ^ (n + 1) * x ∧ (2 : ℝ) ^ (n + 1) * x < (hi n m : ℝ) := by
    intro n m; have hdist := abs_lt.mp (hqeff.abs_sub_succ_lt hqtend m)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    dsimp only [lo, hi]; push_cast
    exact ⟨mul_lt_mul_of_pos_left (by linarith) hpos, mul_lt_mul_of_pos_left (by linarith) hpos⟩
  have hex : ∀ n : ℕ, ∃ z : ℕ, P (n, z) := by
    intro n; set y : ℝ := (2 : ℝ) ^ (n + 1) * x; set k₀ : ℕ := ⌊y⌋₊
    have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
    have hk₀_ne : (k₀ : ℝ) ≠ y := by
      simpa only [Int.cast_natCast] using (two_pow_mul_ne_intCast_of_not_rat hirr n k₀).symm
    have hk₀_lt : (k₀ : ℝ) < y := lt_of_le_of_ne (Nat.floor_le hy_nn) hk₀_ne
    have hk₀_gt : y < ((k₀ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one y
    have hq_succ := hqtend.comp (Filter.tendsto_add_atTop_nat 1)
    have hlo_tend : Filter.Tendsto (fun m ↦ (lo n m : ℝ)) Filter.atTop (𝓝 y) := by
      have h1 := tendsto_const_nhds (x := (2 : ℝ) ^ (n + 1)).mul
        (hq_succ.sub tendsto_two_zpow_neg_real)
      rw [sub_zero] at h1; exact h1.congr fun m ↦ by dsimp only [lo]; push_cast; rfl
    have hhi_tend : Filter.Tendsto (fun m ↦ (hi n m : ℝ)) Filter.atTop (𝓝 y) := by
      have h1 := tendsto_const_nhds (x := (2 : ℝ) ^ (n + 1)).mul
        (hq_succ.add tendsto_two_zpow_neg_real)
      rw [add_zero] at h1; exact h1.congr fun m ↦ by dsimp only [hi]; push_cast; rfl
    obtain ⟨m, hm1, hm2⟩ :=
      ((hlo_tend.eventually (lt_mem_nhds hk₀_lt)).and
        (hhi_tend.eventually (gt_mem_nhds hk₀_gt))).exists
    exact ⟨Nat.pair m k₀, by simpa using Rat.cast_lt.mp hm1, by simpa using Rat.cast_lt.mp hm2⟩
  let zFun : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hfl_eq : ∀ n : ℕ, ⌊(2 : ℝ) ^ (n + 1) * x⌋₊ = (zFun n).unpair.2 := fun n ↦ by
    obtain ⟨h1, h2⟩ := Nat.find_spec (hex n); obtain ⟨hb1, hb2⟩ := hbounds n (zFun n).unpair.1
    have h1' : ((zFun n).unpair.2 : ℝ) < (lo n (zFun n).unpair.1 : ℝ) := Rat.cast_lt.mpr h1
    have h2' : (hi n (zFun n).unpair.1 : ℝ) < (((zFun n).unpair.2 + 1 : ℕ) : ℝ) :=
      Rat.cast_lt.mpr h2
    push_cast at h2'; exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  have hdec : Computable fun n : ℕ ↦ decide ((zFun n).unpair.2 % 2 = 1) :=
    (Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.find hP hex)))
      (Computable.const 2)) (Computable.const 1)).of_eq fun _ ↦ rfl
  exact hdec.of_eq fun n ↦ by rw [MeasureTheory.realToCantor_of_mem_Ico hx0.le hx1 n, hfl_eq n]

/-- The binary expansion `MeasureTheory.realToCantor x : ℕ → Bool` of any computable real
`x : ℝ` is a computable sequence. -/
theorem computable_realToCantor_of_isComputableReal {x : ℝ} (hx : IsComputableReal x) :
    Computable (MeasureTheory.realToCantor x) := by
  by_cases hx0 : x ≤ 0
  · exact (Computable.const false).of_eq fun n ↦ (MeasureTheory.realToCantor_of_nonpos hx0 n).symm
  · by_cases hx1 : 1 ≤ x
    · exact (Computable.const true).of_eq fun n ↦
        (MeasureTheory.realToCantor_of_one_le hx1 n).symm
    · have hpos : 0 < x := lt_of_not_ge hx0; have hlt1 : x < 1 := lt_of_not_ge hx1
      by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
      · obtain ⟨q, rfl⟩ := hrat
        exact computable_realToCantor_of_rat (Rat.cast_pos.mp hpos)
          (Rat.cast_lt.mp (by simpa using hlt1))
      · obtain ⟨q, hqcomp, hqeff, hqtend⟩ := isComputableReal_iff.mp hx
        exact computable_realToCantor_of_irrational hpos hlt1 hrat hqcomp hqeff hqtend

/-- The binary expansion `MeasureTheory.realToCantor x` of a computable real is never
Martin-Löf random. -/
theorem not_isMartinLofRandom_of_isComputableReal {x : ℝ} (hx : IsComputableReal x) :
    ¬ Computability.IsMartinLofRandom (MeasureTheory.realToCantor x) :=
  Computability.not_isMartinLofRandom_of_computable
    (computable_realToCantor_of_isComputableReal hx)

/-- The binary expansion `MeasureTheory.realToCantor x` of a computable real is never
Schnorr random. -/
theorem not_isSchnorrRandom_of_isComputableReal {x : ℝ} (hx : IsComputableReal x) :
    ¬ Computability.IsSchnorrRandom (MeasureTheory.realToCantor x) :=
  Computability.not_isSchnorrRandom_of_computable (computable_realToCantor_of_isComputableReal hx)

/-- If `MeasureTheory.realToCantor x` is Martin-Löf random, then `x` is not a computable real. -/
theorem not_isComputableReal_of_isMartinLofRandom_realToCantor {x : ℝ}
    (hx : Computability.IsMartinLofRandom (MeasureTheory.realToCantor x)) :
    ¬ IsComputableReal x :=
  fun hcomp ↦ not_isMartinLofRandom_of_isComputableReal hcomp hx

/-- If `MeasureTheory.realToCantor x` is Schnorr random, then `x` is not a computable real. -/
theorem not_isComputableReal_of_isSchnorrRandom_realToCantor {x : ℝ}
    (hx : Computability.IsSchnorrRandom (MeasureTheory.realToCantor x)) :
    ¬ IsComputableReal x :=
  fun hcomp ↦ not_isSchnorrRandom_of_isComputableReal hcomp hx

/-- Every real `x` whose binary expansion `MeasureTheory.realToCantor x` is Martin-Löf random
lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_zero_one_of_isMartinLofRandom_realToCantor {x : ℝ}
    (hx : Computability.IsMartinLofRandom (MeasureTheory.realToCantor x)) :
    x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · exact Computability.not_isMartinLofRandom_of_computable
      ((Computable.const false).of_eq fun n ↦
        (MeasureTheory.realToCantor_of_nonpos (not_lt.mp hle) n).symm) hx
  · exact Computability.not_isMartinLofRandom_of_computable
      ((Computable.const true).of_eq fun n ↦
        (MeasureTheory.realToCantor_of_one_le (not_lt.mp hle) n).symm) hx

/-- Every real `x` whose binary expansion `MeasureTheory.realToCantor x` is Schnorr random
lies strictly inside `(0, 1)`. -/
theorem mem_Ioo_zero_one_of_isSchnorrRandom_realToCantor {x : ℝ}
    (hx : Computability.IsSchnorrRandom (MeasureTheory.realToCantor x)) :
    x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩ <;> by_contra hle
  · exact Computability.not_isSchnorrRandom_of_computable
      ((Computable.const false).of_eq fun n ↦
        (MeasureTheory.realToCantor_of_nonpos (not_lt.mp hle) n).symm) hx
  · exact Computability.not_isSchnorrRandom_of_computable
      ((Computable.const true).of_eq fun n ↦
        (MeasureTheory.realToCantor_of_one_le (not_lt.mp hle) n).symm) hx

end RealToCantorComputable

/-! ### Dyadic interval left endpoints and open-interval covering -/

section DyadicCovering

/-- Rational left endpoint `binaryWordToNat σ * 2 ^ (-σ.length)` of the dyadic interval
corresponding to a finite binary word `σ`. -/
def wordLeftRat (σ : List Bool) : ℚ :=
  (MeasureTheory.binaryWordToNat σ : ℚ) * (2 : ℚ) ^ (-(σ.length : ℤ))

/-- Definitional formula for `wordLeftRat`. -/
theorem wordLeftRat_def (σ : List Bool) :
    wordLeftRat σ = (MeasureTheory.binaryWordToNat σ : ℚ) * (2 : ℚ) ^ (-(σ.length : ℤ)) :=
  rfl

/-- `wordLeftRat` is computable on `List Bool`. -/
theorem computable_wordLeftRat : Computable wordLeftRat :=
  (computable_rat_mul.comp (computable_rat_ofNat.comp primrec_binaryWordToNat.to_comp)
    (computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp
        (primrec_int_ofNat.to_comp.comp Primrec.list_length.to_comp)))).of_eq fun _ ↦ rfl

/-- Every dyadic left endpoint `wordLeftRat σ` is nonnegative. -/
theorem wordLeftRat_nonneg (σ : List Bool) : 0 ≤ wordLeftRat σ := by
  dsimp only [wordLeftRat]; positivity

/-- Every dyadic left endpoint `wordLeftRat σ` is strictly less than `1`. -/
theorem wordLeftRat_lt_one (σ : List Bool) : wordLeftRat σ < 1 := by
  have hlt : (MeasureTheory.binaryWordToNat σ : ℚ) < ((2 ^ σ.length : ℕ) : ℚ) :=
    Nat.cast_lt.mpr (MeasureTheory.binaryWordToNat_lt_two_pow σ)
  calc wordLeftRat σ
      < ((2 ^ σ.length : ℕ) : ℚ) * (2 : ℚ) ^ (-(σ.length : ℤ)) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
    _ = (2 : ℚ) ^ ((σ.length : ℤ) + -(σ.length : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    _ = 1 := by simp

/-- For `x ∈ [0, 1)`, `MeasureTheory.realToCantor x ∈ PiNat.wordCylinder σ` places `x` inside
the half-open dyadic interval `[wordLeftRat σ, wordLeftRat σ + 2 ^ (-σ.length))`. -/
theorem realToCantor_mem_wordLeftRat_bounds {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    {σ : List Bool} (hσ : MeasureTheory.realToCantor x ∈ PiNat.wordCylinder σ) :
    (wordLeftRat σ : ℝ) ≤ x ∧ x < (wordLeftRat σ : ℝ) + (2 : ℝ) ^ (-(σ.length : ℤ)) := by
  have hmem := (MeasureTheory.realToCantor_mem_wordCylinder_iff_of_mem_Ico hx σ).mp hσ
  have hleft : (wordLeftRat σ : ℝ) =
      (MeasureTheory.binaryWordToNat σ : ℝ) / (2 : ℝ) ^ σ.length := by
    dsimp only [wordLeftRat]; push_cast; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hright : (wordLeftRat σ : ℝ) + (2 : ℝ) ^ (-(σ.length : ℤ)) =
      (MeasureTheory.binaryWordToNat σ + 1 : ℝ) / (2 : ℝ) ^ σ.length := by
    rw [hleft, zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]; ring
  exact ⟨hleft ▸ hmem.1, hright ▸ hmem.2⟩

/-- For every `rad : ℚ`, either `rad ≤ 0` or `(2 : ℚ) ^ (-(k : ℤ)) ≤ rad` for some `k : ℕ`. -/
theorem exists_two_zpow_neg_le_or_nonpos (rad : ℚ) :
    ∃ k : ℕ, rad ≤ 0 ∨ (2 : ℚ) ^ (-(k : ℤ)) ≤ rad := by
  by_cases hrad : rad ≤ 0
  · exact ⟨0, Or.inl hrad⟩
  · have hpos : (0 : ℝ) < (rad : ℝ) := Rat.cast_pos.mpr (lt_of_not_ge hrad)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp tendsto_two_zpow_neg_real).2 _ hpos).exists
    refine ⟨k, Or.inr (Rat.cast_le (K := ℝ).mp ?_)⟩; push_cast; exact hk.le

/-- Dyadic subdivision depth chosen for open radius `rad : ℚ`: the smallest `k : ℕ` with
`(2 : ℚ) ^ (-(k : ℤ)) ≤ rad` when `0 < rad`, and `0` when `rad ≤ 0`. -/
def coverIntervalLen (rad : ℚ) : ℕ :=
  Nat.find (exists_two_zpow_neg_le_or_nonpos rad)

/-- Definitional formula for `coverIntervalLen`. -/
theorem coverIntervalLen_def (rad : ℚ) :
    coverIntervalLen rad = Nat.find (exists_two_zpow_neg_le_or_nonpos rad) :=
  rfl

/-- `coverIntervalLen : ℚ → ℕ` is computable. -/
theorem computable_coverIntervalLen : Computable coverIntervalLen := by
  have hfst : Computable fun p : ℚ × ℕ ↦ p.1 := Computable.fst
  have hsnd : Computable fun p : ℚ × ℕ ↦ p.2 := Computable.snd
  have h1 := computable_decide_rat_rel computablePred_rat_le hfst (Computable.const (0 : ℚ))
  have h2 := computable_decide_rat_rel computablePred_rat_le
    (computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hsnd))) hfst
  have hP : ComputablePred (α := ℚ × ℕ) fun p ↦ p.1 ≤ 0 ∨ (2 : ℚ) ^ (-(p.2 : ℤ)) ≤ p.1 :=
    Computable.computablePred <| (Primrec.or.to_comp.comp h1 h2).of_eq fun _ ↦ by simp
  exact (Computable.find hP exists_two_zpow_neg_le_or_nonpos).of_eq fun _ ↦ rfl

/-- For `0 < rad`, `(2 : ℚ) ^ (-(coverIntervalLen rad : ℤ)) ≤ rad`. -/
theorem coverIntervalLen_spec {rad : ℚ} (hrad : 0 < rad) :
    (2 : ℚ) ^ (-(coverIntervalLen rad : ℤ)) ≤ rad := by
  rw [coverIntervalLen_def]
  exact (Nat.find_spec (exists_two_zpow_neg_le_or_nonpos rad)).resolve_left (not_le.mpr hrad)

/-- Finite list of binary words of length `coverIntervalLen rad` whose dyadic intervals
intersect the open interval `(y - rad, y + rad)` (empty when `rad ≤ 0`). -/
def coverIntervalWords (y rad : ℚ) : List (List Bool) :=
  if 0 < rad then
    (Computability.wordsOfLength (coverIntervalLen rad)).filter fun σ ↦
      decide (y - rad < wordLeftRat σ + (2 : ℚ) ^ (-(σ.length : ℤ)) ∧ wordLeftRat σ < y + rad)
  else []

/-- Definitional formula for `coverIntervalWords`. -/
theorem coverIntervalWords_def (y rad : ℚ) :
    coverIntervalWords y rad =
      if 0 < rad then
        (Computability.wordsOfLength (coverIntervalLen rad)).filter fun σ ↦
          decide (y - rad < wordLeftRat σ + (2 : ℚ) ^ (-(σ.length : ℤ)) ∧ wordLeftRat σ < y + rad)
      else [] :=
  rfl

/-- Membership characterization for `coverIntervalWords y rad`. -/
@[simp, grind =]
theorem mem_coverIntervalWords_iff {y rad : ℚ} {σ : List Bool} :
    σ ∈ coverIntervalWords y rad ↔
      0 < rad ∧ σ.length = coverIntervalLen rad ∧
        y - rad < wordLeftRat σ + (2 : ℚ) ^ (-(σ.length : ℤ)) ∧ wordLeftRat σ < y + rad := by
  dsimp only [coverIntervalWords]; split_ifs with hrad <;> simp [hrad]

/-- `coverIntervalWords y rad` contains no duplicate words. -/
theorem nodup_coverIntervalWords (y rad : ℚ) : (coverIntervalWords y rad).Nodup := by
  dsimp only [coverIntervalWords]; split_ifs
  · exact (Computability.nodup_wordsOfLength _).filter _
  · exact List.nodup_nil

/-- `coverIntervalWords : ℚ → ℚ → List (List Bool)` is computable. -/
theorem computable_coverIntervalWords : Computable₂ coverIntervalWords := by
  have hcond : Computable fun p : ℚ × ℚ ↦ decide (0 < p.2) :=
    computable_decide_rat_rel computablePred_rat_lt (Computable.const (0 : ℚ)) Computable.snd
  have hwords : Computable fun p : ℚ × ℚ ↦
      Computability.wordsOfLength (coverIntervalLen p.2) :=
    Computability.primrec_wordsOfLength.to_comp.comp
      (computable_coverIntervalLen.comp Computable.snd)
  have hwl : Computable fun q : (ℚ × ℚ) × List Bool ↦ wordLeftRat q.2 :=
    computable_wordLeftRat.comp Computable.snd
  have hpow : Computable fun q : (ℚ × ℚ) × List Bool ↦ (2 : ℚ) ^ (-(q.2.length : ℤ)) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp
        (primrec_int_ofNat.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)))
  have h1 := computable_decide_rat_rel computablePred_rat_lt
    (computable_rat_sub.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))
    (computable_rat_add.comp hwl hpow)
  have h2 := computable_decide_rat_rel computablePred_rat_lt hwl
    (computable_rat_add.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))
  have hpred : Computable₂ fun (p : ℚ × ℚ) (σ : List Bool) ↦
      decide (p.1 - p.2 < wordLeftRat σ + (2 : ℚ) ^ (-(σ.length : ℤ)) ∧
        wordLeftRat σ < p.1 + p.2) :=
    Computable₂.mk <| (Primrec.and.to_comp.comp h1 h2).of_eq fun q ↦ by simp
  refine Computable₂.mk <| (Computable.cond hcond (computable_list_filter hwords hpred)
    (Computable.const ([] : List (List Bool)))).of_eq fun p ↦ ?_
  dsimp only [coverIntervalWords]; by_cases hrad : 0 < p.2 <;> simp [hrad]

/-- The fair-coin measure of `Computability.cylinderListSet (coverIntervalWords y rad)` is at
most `4 * rad` for every `y : ℚ` and `0 < rad`. -/
theorem fairCoinMeasure_coverIntervalWords_le {y rad : ℚ} (hrad : 0 < rad) :
    (Computability.fairCoinMeasure
      (Computability.cylinderListSet (coverIntervalWords y rad))).toReal ≤ 4 * (rad : ℝ) := by
  let L := coverIntervalWords y rad; let k := coverIntervalLen rad
  have hlen : ∀ σ ∈ L, σ.length = k := fun σ hσ ↦ (mem_coverIntervalWords_iff.mp hσ).2.1
  have hpf : InformationTheory.IsPrefixFree {σ : List Bool | σ ∈ L} :=
    InformationTheory.IsPrefixFree.of_length_eq k hlen
  have hmeas_eq : (Computability.fairCoinMeasure (Computability.cylinderListSet L)).toReal =
      (L.length : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    have hunion : Computability.cylinderListSet L = ⋃ σ ∈ L.toFinset, PiNat.wordCylinder σ := by
      ext X; simp [Computability.mem_cylinderListSet_iff]
    rw [hunion, MeasureTheory.measure_biUnion_finset]
    · have hsum : (∑ σ ∈ L.toFinset, Computability.fairCoinMeasure (PiNat.wordCylinder σ)) =
          (L.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
        have h1 : ∀ σ ∈ L.toFinset,
            Computability.fairCoinMeasure (PiNat.wordCylinder σ) = (2 : ℝ≥0∞)⁻¹ ^ k := by
          intro σ hσ
          rw [Computability.fairCoinMeasure_wordCylinder, hlen σ (List.mem_toFinset.mp hσ)]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
          List.toFinset_card_of_nodup (nodup_coverIntervalWords y rad)]
      rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, two_zpow_neg_cast_eq_inv_pow_real]
    · intro σ₁ hσ₁ σ₂ hσ₂ hne
      exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
        h.elim (fun h1 ↦ hne (hpf σ₁ (List.mem_toFinset.mp hσ₁) σ₂ (List.mem_toFinset.mp hσ₂) h1))
          (fun h2 ↦ hne (hpf σ₂ (List.mem_toFinset.mp hσ₂) σ₁ (List.mem_toFinset.mp hσ₁) h2).symm)
    · exact fun σ _ ↦ PiNat.measurableSet_wordCylinder σ
  rw [hmeas_eq]
  rcases Nat.eq_zero_or_pos L.length with hzero | hpos_len
  · rw [hzero, Nat.cast_zero, zero_mul]; positivity
  · let A : ℝ := ((y : ℝ) - (rad : ℝ)) * (2 : ℝ) ^ k - 1
    let B : ℝ := ((y : ℝ) + (rad : ℝ)) * (2 : ℝ) ^ k
    let m₁ : ℤ := ⌊A⌋ + 1; let m₂ : ℤ := ⌈B⌉ - 1
    let f : List Bool → ℤ := fun σ ↦ (MeasureTheory.binaryWordToNat σ : ℤ)
    have hmap : Set.MapsTo f L.toFinset (Finset.Icc m₁ m₂) := by
      intro σ hσ
      have hmem := mem_coverIntervalWords_iff.mp (List.mem_toFinset.mp hσ)
      have hlenσ : σ.length = k := hmem.2.1
      have h1 : (y : ℝ) - (rad : ℝ) < (wordLeftRat σ : ℝ) + (2 : ℝ) ^ (-(k : ℤ)) := by
        have h1' := Rat.cast_lt (K := ℝ).mpr hmem.2.2.1; push_cast at h1'; rwa [hlenσ] at h1'
      have h2 : (wordLeftRat σ : ℝ) < (y : ℝ) + (rad : ℝ) := by
        have h2' := Rat.cast_lt (K := ℝ).mpr hmem.2.2.2; push_cast at h2'; exact h2'
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hwl_mul : (wordLeftRat σ : ℝ) * (2 : ℝ) ^ k = (f σ : ℝ) := by
        dsimp only [wordLeftRat, f]; push_cast
        rw [hlenσ, ← zpow_natCast (2 : ℝ) k, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      have hz_mul : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ k = 1 := by
        rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num)]; simp
      have hA_lt : A < (f σ : ℝ) := by
        have hm := mul_lt_mul_of_pos_right h1 h2k; rw [add_mul, hwl_mul, hz_mul] at hm
        dsimp only [A]; linarith
      have hB_gt : (f σ : ℝ) < B := by
        have hm := mul_lt_mul_of_pos_right h2 h2k; rwa [hwl_mul] at hm
      have hm₁ : m₁ ≤ f σ := by have hfl := Int.floor_lt.mpr hA_lt; dsimp only [m₁]; omega
      have hm₂ : f σ ≤ m₂ := by have hce := Int.lt_ceil.mpr hB_gt; dsimp only [m₂]; omega
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm₁, hm₂⟩)
    have hinj : Set.InjOn f L.toFinset := fun σ₁ hσ₁ σ₂ hσ₂ hfeq ↦
      eq_of_binaryWordToNat_eq_of_length_eq (Int.ofNat_inj.mp hfeq)
        ((hlen σ₁ (List.mem_toFinset.mp hσ₁)).trans (hlen σ₂ (List.mem_toFinset.mp hσ₂)).symm)
    have hcard_le : L.length ≤ (Finset.Icc m₁ m₂).card := by
      rw [← List.toFinset_card_of_nodup (nodup_coverIntervalWords y rad)]
      exact Finset.card_le_card_of_injOn f hmap hinj
    obtain ⟨σ₀, hσ₀⟩ := List.length_pos_iff_exists_mem.mp hpos_len
    have hm_le : m₁ ≤ m₂ :=
      (Finset.mem_Icc.mp (Finset.mem_coe.mp (hmap (List.mem_toFinset.mpr hσ₀)))).1.trans
        (Finset.mem_Icc.mp (Finset.mem_coe.mp (hmap (List.mem_toFinset.mpr hσ₀)))).2
    have hcard_real : (L.length : ℝ) ≤ (m₂ : ℝ) + 1 - (m₁ : ℝ) := by
      have htoNat : ((m₂ + 1 - m₁).toNat : ℤ) = m₂ + 1 - m₁ := Int.toNat_of_nonneg (by omega)
      have h1 : ((Finset.Icc m₁ m₂).card : ℝ) = ((m₂ + 1 - m₁ : ℤ) : ℝ) := by
        rw [Int.card_Icc, ← Int.cast_natCast, htoNat]
      have h2 : (L.length : ℝ) ≤ ((Finset.Icc m₁ m₂).card : ℝ) := Nat.cast_le.mpr hcard_le
      rw [h1] at h2; push_cast at h2; linarith
    have hm₁_gt : A < (m₁ : ℝ) := by dsimp only [m₁]; push_cast; linarith [Int.lt_floor_add_one A]
    have hm₂_lt : (m₂ : ℝ) < B := by dsimp only [m₂]; push_cast; linarith [Int.ceil_lt_add_one B]
    have hlen_lt : (L.length : ℝ) ≤ 2 * (rad : ℝ) * (2 : ℝ) ^ k + 2 := by
      have hBA : B + 1 - A = 2 * (rad : ℝ) * (2 : ℝ) ^ k + 2 := by dsimp only [A, B]; ring
      linarith
    have hspec_real : (2 : ℝ) ^ (-(k : ℤ)) ≤ (rad : ℝ) := by
      simpa [k] using Rat.cast_le (K := ℝ).mpr (coverIntervalLen_spec hrad)
    calc (L.length : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
        ≤ (2 * (rad : ℝ) * (2 : ℝ) ^ k + 2) * (2 : ℝ) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right hlen_lt (by positivity)
      _ = 2 * (rad : ℝ) * ((2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ))) +
            2 * (2 : ℝ) ^ (-(k : ℤ)) := by rw [zpow_natCast]; ring
      _ = 2 * (rad : ℝ) + 2 * (2 : ℝ) ^ (-(k : ℤ)) := by rw [← zpow_add₀ (by norm_num)]; simp
      _ ≤ 4 * (rad : ℝ) := by linarith

/-- If `x ∈ (0, 1)` satisfies `|x - y| < rad` with `0 < rad`, then `MeasureTheory.realToCantor x`
lies in `Computability.cylinderListSet (coverIntervalWords y rad)`. -/
theorem realToCantor_mem_coverIntervalWords {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {y rad : ℚ} (hrad : 0 < rad) (hdist : |x - (y : ℝ)| < (rad : ℝ)) :
    MeasureTheory.realToCantor x ∈ Computability.cylinderListSet (coverIntervalWords y rad) := by
  let k := coverIntervalLen rad
  let σ := Computability.prefixWord (MeasureTheory.realToCantor x) k
  refine Computability.mem_cylinderListSet_iff.mpr
    ⟨σ, ?_, Computability.prefixWord_self_mem_wordCylinder _ _⟩
  obtain ⟨hwl_le, hwl_gt⟩ := realToCantor_mem_wordLeftRat_bounds ⟨hx.1.le, hx.2⟩
    (Computability.prefixWord_self_mem_wordCylinder (MeasureTheory.realToCantor x) k)
  obtain ⟨hsub_gt, hsub_lt⟩ := abs_lt.mp hdist
  have h1 : ((y - rad : ℚ) : ℝ) < ((wordLeftRat σ + (2 : ℚ) ^ (-(σ.length : ℤ)) : ℚ) : ℝ) := by
    push_cast; linarith
  have h2 : (wordLeftRat σ : ℝ) < ((y + rad : ℚ) : ℝ) := by push_cast; linarith
  exact mem_coverIntervalWords_iff.mpr
    ⟨hrad, Computability.length_prefixWord _ _, Rat.cast_lt.mp h1, Rat.cast_lt.mp h2⟩

end DyadicCovering

/-! ### Dominated computable real series -/

section DominatedComputableSeries

private def ratPrefixSum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ratPrefixSum f n + f n

private lemma computable_ratPrefixSum {f : ℕ → ℚ} (hf : Computable f) :
    Computable (ratPrefixSum f) := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with | zero => rfl | succ n ih => rw [ratPrefixSum, ← ih]; rfl

private lemma coe_ratPrefixSum (f : ℕ → ℚ) (n : ℕ) :
    (ratPrefixSum f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [ratPrefixSum]
  | succ n ih => rw [ratPrefixSum, Rat.cast_add, ih, Finset.sum_range_succ]

/-- If `0 ≤ a n ≤ b n` for computable rational sequences `a, b : ℕ → ℚ` and `∑' n, (b n : ℝ)` is
summable with a `cauchyRepReal`-computable sum, then `∑' n, (a n : ℝ)` is summable with a
`cauchyRepReal`-computable sum. -/
theorem isComputablePoint_cauchyRepReal_tsum_of_le {a b : ℕ → ℚ}
    (ha_comp : Computable a) (hb_comp : Computable b)
    (ha0 : ∀ n : ℕ, 0 ≤ a n) (hab : ∀ n : ℕ, a n ≤ b n)
    (hb_sum : Summable fun n : ℕ ↦ (b n : ℝ))
    (hb_pt : Computability.cauchyRepReal.IsComputablePoint (∑' n : ℕ, (b n : ℝ))) :
    Summable (fun n : ℕ ↦ (a n : ℝ)) ∧
      Computability.cauchyRepReal.IsComputablePoint (∑' n : ℕ, (a n : ℝ)) := by
  have ha_sum : Summable (fun n : ℕ ↦ (a n : ℝ)) :=
    Summable.of_nonneg_of_le (fun n ↦ Rat.cast_nonneg.mpr (ha0 n))
      (fun n ↦ Rat.cast_le.mpr (hab n)) hb_sum
  refine ⟨ha_sum, ?_⟩
  obtain ⟨p, hpcomp, hbp⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hb_pt
  let q : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (p n)
  let sA : ℕ → ℚ := ratPrefixSum a; let sB : ℕ → ℚ := ratPrefixSum b
  let B : ℝ := ∑' n : ℕ, (b n : ℝ); let A : ℝ := ∑' n : ℕ, (a n : ℝ)
  let P (k N : ℕ) : Prop := q N + (2 : ℚ) ^ (-(N : ℤ)) - sB N ≤ (2 : ℚ) ^ (-((k + 1 : ℕ) : ℤ))
  have hfst : Computable fun x : ℕ × ℕ ↦ x.1 := Computable.fst
  have hsnd : Computable fun x : ℕ × ℕ ↦ x.2 := Computable.snd
  have hlhs := computable_rat_sub.comp
    (computable_rat_add.comp (((Computable.ofNat ℚ).comp hpcomp).comp hsnd)
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hsnd))))
    ((computable_ratPrefixSum hb_comp).comp hsnd)
  have hrhs := computable_rat_zpow.comp (Computable.const (2 : ℚ))
    (primrec_int_neg.to_comp.comp
      (primrec_int_ofNat.to_comp.comp (Primrec.succ.to_comp.comp hfst)))
  have hP : ComputablePred (α := ℕ × ℕ) fun x ↦ P x.1 x.2 := Computable.computablePred <|
    (computable_decide_rat_rel computablePred_rat_le hlhs hrhs).of_eq fun _ ↦ rfl
  have hex : ∀ k : ℕ, ∃ N : ℕ, P k N := fun k ↦ by
    have htend_diff : Filter.Tendsto (fun N : ℕ ↦ (q N : ℝ) + (2 : ℝ) ^ (-(N : ℤ)) - (sB N : ℝ))
        Filter.atTop (𝓝 (B + 0 - B)) :=
      (((Computability.mem_cauchyRepReal_iff.mp hbp).2).add tendsto_two_zpow_neg_real).sub
        (hb_sum.hasSum.tendsto_sum_nat.congr fun N ↦ (coe_ratPrefixSum b N).symm)
    rw [add_zero, sub_self] at htend_diff
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
    obtain ⟨N, hN⟩ := ((tendsto_order.mp htend_diff).2 _ hpos).exists
    refine ⟨N, Rat.cast_le (K := ℝ).mp ?_⟩; push_cast; exact hN.le
  let NOf : ℕ → ℕ := fun k ↦ Nat.find (hex k); let r : ℕ → ℚ := fun k ↦ sA (NOf k)
  let out : ℕ → ℕ := fun k ↦ @Encodable.encode ℚ Primcodable.toEncodable (r k)
  refine Weihrauch.Representation.isComputablePoint_iff.mpr
    ⟨out,
      Computable.encode.comp ((computable_ratPrefixSum ha_comp).comp (Computable.find hP hex)),
      Computability.mem_cauchyRepReal_of_abs_sub_le fun k ↦ ?_⟩
  rw [show Denumerable.ofNat ℚ (out k) = r k from Denumerable.ofNat_encode (r k)]
  let N := NOf k
  have hspec : (q N : ℝ) + (2 : ℝ) ^ (-(N : ℤ)) - (sB N : ℝ) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
    have h1 := Rat.cast_le (K := ℝ).mpr (Nat.find_spec (hex k))
    push_cast at h1; simpa [Nat.cast_add, Nat.cast_one] using h1
  have hB_le : B ≤ (q N : ℝ) + (2 : ℝ) ^ (-(N : ℤ)) := by
    linarith [(abs_le.mp (Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hbp N)).2]
  have hsplit_B : (sB N : ℝ) + ∑' j : ℕ, (b (j + N) : ℝ) = B := by
    rw [coe_ratPrefixSum]; exact hb_sum.sum_add_tsum_nat_add N
  have hsplit_A : (r k : ℝ) + ∑' j : ℕ, (a (j + N) : ℝ) = A := by
    dsimp only [r, N]; rw [coe_ratPrefixSum]; exact ha_sum.sum_add_tsum_nat_add (NOf k)
  have htailA_sum := ha_sum.comp_injective (add_left_injective N)
  have htailB_sum := hb_sum.comp_injective (add_left_injective N)
  have htailA_nn : 0 ≤ ∑' j : ℕ, (a (j + N) : ℝ) :=
    htailA_sum.hasSum.nonneg fun j ↦ Rat.cast_nonneg.mpr (ha0 (j + N))
  have htail_le : ∑' j : ℕ, (a (j + N) : ℝ) ≤ ∑' j : ℕ, (b (j + N) : ℝ) :=
    htailA_sum.tsum_le_tsum (fun j ↦ Rat.cast_le.mpr (hab (j + N))) htailB_sum
  rw [abs_le]; constructor <;> linarith

end DominatedComputableSeries

/-! ### Disjointified stage-difference enumeration for Solovay tests -/

section DisjointifiedSolovay

/-- Stage-`s` cumulative list of binary words enumerated by Kleene code `c` at level `k`. -/
def rawStageList (c : Nat.Partrec.Code) (k : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := rawStageList c k s; let σ := Computability.stageProg s
    if (c.evaln s.unpair.1 (Encodable.encode (k, σ))).isSome then acc ++ [σ] else acc

/-- At stage `0`, `rawStageList c k 0` is `[]`. -/
@[simp, grind =]
theorem rawStageList_zero (c : Nat.Partrec.Code) (k : ℕ) : rawStageList c k 0 = [] := rfl

/-- Single-stage transition equation for `rawStageList`. -/
theorem rawStageList_succ (c : Nat.Partrec.Code) (k s : ℕ) :
    rawStageList c k (s + 1) =
      if (c.evaln s.unpair.1 (Encodable.encode (k, Computability.stageProg s))).isSome then
        rawStageList c k s ++ [Computability.stageProg s]
      else rawStageList c k s := rfl

/-- `rawStageList` is primitive recursive jointly in `((c, k), s)`. -/
theorem primrec_rawStageList :
    Primrec fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ rawStageList p.1.1 p.1.2 p.2 := by
  have hc : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × List (List Bool)) ↦ q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hk : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × List (List Bool)) ↦ q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hs : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × List (List Bool)) ↦ q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × List (List Bool)) ↦ q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hσ := Computability.primrec_stageProg.comp hs
  have hthen := Primrec.list_append.comp hacc (Primrec.list_cons.comp hσ (Primrec.const []))
  have hcond : PrimrecPred fun q : (Nat.Partrec.Code × ℕ) × (ℕ × List (List Bool)) ↦
      (q.1.1.evaln q.2.1.unpair.1
        (Encodable.encode (q.1.2, Computability.stageProg q.2.1))).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair hc).pair
        (Primrec.encode.comp (hk.pair hσ))))) (Primrec.const true)
  have hrec : Primrec₂ fun (ck : Nat.Partrec.Code × ℕ) (s : ℕ) ↦ rawStageList ck.1 ck.2 s := by
    refine (Primrec.nat_rec (Primrec.const ([] : List (List Bool)))
      (Primrec.ite hcond hthen hacc).to₂).of_eq fun ck s ↦ ?_
    induction s with | zero => rfl | succ s ih => rw [rawStageList_succ, ← ih]
  exact hrec

/-- For a fixed Kleene code `c`, `rawStageList c` is primitive recursive in `(k, s)`. -/
theorem primrec₂_rawStageList (c : Nat.Partrec.Code) : Primrec₂ (rawStageList c) :=
  Primrec₂.mk <| primrec_rawStageList.comp (((Primrec.const c).pair Primrec.fst).pair Primrec.snd)

/-- Stage monotonicity: `s₁ ≤ s₂ → rawStageList c k s₁ <+: rawStageList c k s₂`. -/
theorem isPrefix_rawStageList_of_le (c : Nat.Partrec.Code) {k s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    rawStageList c k s₁ <+: rawStageList c k s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [rawStageList_succ]; split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

/-- Membership monotonicity of `rawStageList` in the stage `s`. -/
theorem mem_rawStageList_of_le (c : Nat.Partrec.Code) {k s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    {σ : List Bool} (hσ : σ ∈ rawStageList c k s₁) : σ ∈ rawStageList c k s₂ :=
  (isPrefix_rawStageList_of_le c h).subset hσ

/-- Soundness of `rawStageList`: every `σ ∈ rawStageList c k s` lies in the halting domain of
`c` at `(k, σ)`. -/
theorem dom_of_mem_rawStageList (c : Nat.Partrec.Code) {k s : ℕ} {σ : List Bool}
    (hσ : σ ∈ rawStageList c k s) : (c.eval (Encodable.encode (k, σ))).Dom := by
  induction s with
  | zero => simp at hσ
  | succ s ih =>
    rw [rawStageList_succ] at hσ; split_ifs at hσ with hc
    · rcases List.mem_append.mp hσ with hmem | hmem
      · exact ih hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc
        exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    · exact ih hσ

/-- The union over all stages `s : ℕ` of `Computability.cylinderListSet (rawStageList c k s)`
coincides with the union of cylinders in the halting domain of `c` at level `k`. -/
theorem iUnion_cylinderListSet_rawStageList (c : Nat.Partrec.Code) (k : ℕ) :
    (⋃ s : ℕ, Computability.cylinderListSet (rawStageList c k s)) =
      ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom), PiNat.wordCylinder σ := by
  ext X; simp only [Set.mem_iUnion, Computability.mem_cylinderListSet_iff, exists_prop]
  refine ⟨fun ⟨s, σ, hσ, hX⟩ ↦ ⟨σ, dom_of_mem_rawStageList c hσ, hX⟩, fun ⟨σ, hdom, hX⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  let s := Nat.pair t (Encodable.encode σ)
  have hstage : Computability.stageProg s = σ := Computability.stageProg_pair_encode t σ
  have heval : (c.evaln s.unpair.1 (Encodable.encode (k, σ))).isSome = true := by
    rw [Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, ht⟩
  have hmem : σ ∈ rawStageList c k (s + 1) := by
    rw [rawStageList_succ, hstage]; split_ifs
    exact List.mem_append_right _ (List.mem_singleton_self σ)
  exact ⟨s + 1, σ, hmem, hX⟩

/-- Disjointified stage-`s` increment of binary words enumerated by Kleene code `c` at level `k`:
emits `Computability.cylinderDiffList (Computability.stageProg s) (rawStageList c k s)` when `c`
halts on `(k, Computability.stageProg s)` within `s.unpair.1` steps, and `[]` otherwise. -/
def rawStageDiffList (c : Nat.Partrec.Code) (k s : ℕ) : List (List Bool) :=
  if (c.evaln s.unpair.1 (Encodable.encode (k, Computability.stageProg s))).isSome then
    Computability.cylinderDiffList (Computability.stageProg s) (rawStageList c k s)
  else []

/-- `rawStageDiffList` is primitive recursive jointly in `((c, k), s)`. -/
theorem primrec_rawStageDiffList :
    Primrec fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ rawStageDiffList p.1.1 p.1.2 p.2 := by
  have hc : Primrec fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hs : Primrec fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hσ := Computability.primrec_stageProg.comp hs
  have hcond : PrimrecPred fun p : (Nat.Partrec.Code × ℕ) × ℕ ↦
      (p.1.1.evaln p.2.unpair.1
        (Encodable.encode (p.1.2, Computability.stageProg p.2))).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair hc).pair
        (Primrec.encode.comp (hk.pair hσ))))) (Primrec.const true)
  exact Primrec.ite hcond (Computability.primrec_cylinderDiffList.comp hσ primrec_rawStageList)
    (Primrec.const ([] : List (List Bool)))

/-- `rawStageDiffList` is computable as a binary function `(c, n) ↦ rawStageDiffList c n.1 n.2`
after unpairing `n`. -/
theorem computable_rawStageDiffList :
    Computable₂ fun (c : Nat.Partrec.Code) (n : ℕ) ↦ rawStageDiffList c n.unpair.1 n.unpair.2 :=
  Computable₂.mk <| (primrec_rawStageDiffList.comp
    ((Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).pair
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to_comp

/-- For any fixed Kleene code `c`, `n ↦ rawStageDiffList c n.unpair.1 n.unpair.2` is computable.
-/
theorem computable_rawStageDiffList_code (c : Nat.Partrec.Code) :
    Computable fun n : ℕ ↦ rawStageDiffList c n.unpair.1 n.unpair.2 :=
  computable_rawStageDiffList.comp (Computable.const c) Computable.id

/-- Every `rawStageDiffList c k s` has no duplicate words. -/
theorem nodup_rawStageDiffList (c : Nat.Partrec.Code) (k s : ℕ) :
    (rawStageDiffList c k s).Nodup := by
  dsimp only [rawStageDiffList]; split_ifs
  · exact Computability.nodup_cylinderDiffList _ _
  · exact List.nodup_nil

/-- The words in `rawStageDiffList c k s` form a prefix-free set. -/
theorem isPrefixFree_rawStageDiffList (c : Nat.Partrec.Code) (k s : ℕ) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ rawStageDiffList c k s} := by
  dsimp only [rawStageDiffList]; split_ifs
  · exact Computability.isPrefixFree_cylinderDiffList _ _
  · simp

/-- The cylinder union of `rawStageDiffList c k s` equals the exact set difference between
stage `s + 1` and stage `s` of `rawStageList c k`. -/
theorem cylinderListSet_rawStageDiffList (c : Nat.Partrec.Code) (k s : ℕ) :
    Computability.cylinderListSet (rawStageDiffList c k s) =
      Computability.cylinderListSet (rawStageList c k (s + 1)) \
        Computability.cylinderListSet (rawStageList c k s) := by
  dsimp only [rawStageDiffList]; rw [rawStageList_succ]; split_ifs with hc
  · rw [Computability.cylinderListSet_def (Computability.cylinderDiffList _ _),
      ← Computability.wordCylinder_diff_biUnion_eq_cylinderDiffList,
      ← Computability.cylinderListSet_def,
      Computability.cylinderListSet_append, Computability.cylinderListSet_singleton]
    ext X; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  · simp

/-- The fair-coin measure of `Computability.cylinderListSet (rawStageDiffList c k s)` equals the
sum of `2 ^ (-τ.length)` over `τ ∈ (rawStageDiffList c k s).toFinset`. -/
theorem fairCoinMeasure_cylinderListSet_rawStageDiffList_toReal (c : Nat.Partrec.Code) (k s : ℕ) :
    (Computability.fairCoinMeasure
      (Computability.cylinderListSet (rawStageDiffList c k s))).toReal =
      ∑ τ ∈ (rawStageDiffList c k s).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ)) := by
  let L := rawStageDiffList c k s; have hpf := isPrefixFree_rawStageDiffList c k s
  have hunion : Computability.cylinderListSet L = ⋃ τ ∈ L.toFinset, PiNat.wordCylinder τ := by
    ext X; simp [Computability.mem_cylinderListSet_iff]
  rw [hunion, MeasureTheory.measure_biUnion_finset]
  · simp only [Computability.fairCoinMeasure_wordCylinder]; rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        two_zpow_neg_cast_eq_inv_pow_real]
    · exact fun τ _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  · intro τ₁ hτ₁ τ₂ hτ₂ hne
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h1 ↦ hne (hpf τ₁ (List.mem_toFinset.mp hτ₁) τ₂ (List.mem_toFinset.mp hτ₂) h1))
        (fun h2 ↦ hne (hpf τ₂ (List.mem_toFinset.mp hτ₂) τ₁ (List.mem_toFinset.mp hτ₁) h2).symm)
  · exact fun τ _ ↦ PiNat.measurableSet_wordCylinder τ

/-- The `Finset` dyadic sum over `(rawStageDiffList c k s).toFinset` equals the stage-`s`
measure increment of `rawStageList c k`. -/
theorem sum_toFinset_pow_rawStageDiffList_eq (c : Nat.Partrec.Code) (k s : ℕ) :
    (∑ τ ∈ (rawStageDiffList c k s).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ))) =
      (Computability.fairCoinMeasure
        (Computability.cylinderListSet (rawStageList c k (s + 1)))).toReal -
      (Computability.fairCoinMeasure
        (Computability.cylinderListSet (rawStageList c k s))).toReal := by
  rw [← fairCoinMeasure_cylinderListSet_rawStageDiffList_toReal, cylinderListSet_rawStageDiffList]
  have hsub : Computability.cylinderListSet (rawStageList c k s) ⊆
      Computability.cylinderListSet (rawStageList c k (s + 1)) := fun X hX ↦ by
    rcases Computability.mem_cylinderListSet_iff.mp hX with ⟨σ, hσ, hXσ⟩
    exact Computability.mem_cylinderListSet_iff.mpr
      ⟨σ, mem_rawStageList_of_le c (Nat.le_succ s) hσ, hXσ⟩
  rw [MeasureTheory.measure_sdiff hsub
    (Computability.measurableSet_cylinderListSet _).nullMeasurableSet
    (Computability.fairCoinMeasure_cylinderListSet_ne_top _),
    ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub)
      (Computability.fairCoinMeasure_cylinderListSet_ne_top _)]

/-- The `List` dyadic sum over `rawStageDiffList c k s` equals the stage-`s` measure increment
of `rawStageList c k`. -/
theorem list_sum_pow_rawStageDiffList_eq (c : Nat.Partrec.Code) (k s : ℕ) :
    ((rawStageDiffList c k s).map fun τ : List Bool ↦ (2 : ℝ) ^ (-(τ.length : ℤ))).sum =
      (Computability.fairCoinMeasure
        (Computability.cylinderListSet (rawStageList c k (s + 1)))).toReal -
      (Computability.fairCoinMeasure
        (Computability.cylinderListSet (rawStageList c k s))).toReal := by
  rw [← List.sum_toFinset _ (nodup_rawStageDiffList c k s)]
  exact sum_toFinset_pow_rawStageDiffList_eq c k s

/-- Every uniformly c.e. open sequence `S` is enumerated by some Kleene code
`c : Nat.Partrec.Code`. -/
theorem exists_code_of_isUniformCEOpenSeq {S : ℕ → Set (ℕ → Bool)}
    (hS : Computability.IsUniformCEOpenSeq S) :
    ∃ c : Nat.Partrec.Code, ∀ k : ℕ,
      S k = ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom),
        PiNat.wordCylinder σ := by
  obtain ⟨R, hR, hSEq⟩ := Computability.isUniformCEOpenSeq_iff.mp hS
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, fun k ↦ ?_⟩
  have hdom : ∀ σ : List Bool, R (k, σ) ↔ (c.eval (Encodable.encode (k, σ))).Dom := fun σ ↦ by
    have ha := congr_fun hc (Encodable.encode (k, σ))
    simp only [Encodable.encodek] at ha; rw [ha, Part.dom_iff_mem]; simp
  rw [hSEq k]; ext X; simp [hdom]

private lemma summable_toReal_of_tsum_ne_top {f : ℕ → ℝ≥0∞} (hf : (∑' k : ℕ, f k) ≠ ⊤) :
    Summable fun k : ℕ ↦ (f k).toReal := by
  refine summable_of_sum_range_le (c := (∑' k : ℕ, f k).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ ?_
  have hfk : ∀ k : ℕ, f k ≠ ⊤ := fun k htop ↦ hf (top_unique (htop ▸ le_tsum f k))
  rw [← ENNReal.toReal_sum fun k _ ↦ hfk k]
  exact ENNReal.toReal_mono hf (sum_le_tsum (Finset.range N))

private lemma summable_and_tsum_unpair_of_step {f : ℕ → ℕ → ℝ}
    {U : ℕ → ℕ → Set (ℕ → Bool)} {S : ℕ → Set (ℕ → Bool)}
    (hf_nn : ∀ k s : ℕ, 0 ≤ f k s) (hU0 : ∀ k : ℕ, U k 0 = ∅)
    (hU_mono : ∀ k : ℕ, Monotone (U k)) (hU_iUnion : ∀ k : ℕ, (⋃ s : ℕ, U k s) = S k)
    (hstep : ∀ k s : ℕ, f k s =
      (Computability.fairCoinMeasure (U k (s + 1))).toReal -
        (Computability.fairCoinMeasure (U k s)).toReal)
    (hS_fin : (∑' k : ℕ, Computability.fairCoinMeasure (S k)) ≠ ⊤) :
    Summable (fun n : ℕ ↦ f n.unpair.1 n.unpair.2) ∧
    (∑' n : ℕ, f n.unpair.1 n.unpair.2) =
      ∑' k : ℕ, (Computability.fairCoinMeasure (S k)).toReal := by
  have hrow_hasSum : ∀ k : ℕ,
      HasSum (fun s : ℕ ↦ f k s) (Computability.fairCoinMeasure (S k)).toReal := by
    intro k
    refine (hasSum_iff_tendsto_nat_of_nonneg (hf_nn k) _).mpr ?_
    have hsum_range : ∀ T : ℕ,
        (∑ s ∈ Finset.range T, f k s) = (Computability.fairCoinMeasure (U k T)).toReal := by
      intro T
      rw [Finset.sum_congr rfl fun s _ ↦ hstep k s,
        Finset.sum_range_sub (fun s ↦ (Computability.fairCoinMeasure (U k s)).toReal) T,
        hU0 k, MeasureTheory.measure_empty, ENNReal.toReal_zero, sub_zero]
    have htend_enn : Filter.Tendsto (fun T : ℕ ↦ Computability.fairCoinMeasure (U k T))
        Filter.atTop (nhds (Computability.fairCoinMeasure (S k))) := by
      rw [← hU_iUnion k]; exact MeasureTheory.tendsto_measure_iUnion_atTop (hU_mono k)
    exact ((ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htend_enn).congr
      fun T ↦ (hsum_range T).symm
  have hw_sum : Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := by
    refine (summable_prod_of_nonneg fun p ↦ hf_nn p.1 p.2).mpr
      ⟨fun k ↦ (hrow_hasSum k).summable, ?_⟩
    rw [show (fun k : ℕ ↦ ∑' s : ℕ, f k s) =
      fun k : ℕ ↦ (Computability.fairCoinMeasure (S k)).toReal from
        funext fun k ↦ (hrow_hasSum k).tsum_eq]
    exact summable_toReal_of_tsum_ne_top hS_fin
  have hw_tsum :
      (∑' p : ℕ × ℕ, f p.1 p.2) = ∑' k : ℕ, (Computability.fairCoinMeasure (S k)).toReal := by
    rw [hw_sum.tsum_prod]; exact tsum_congr fun k ↦ (hrow_hasSum k).tsum_eq
  refine ⟨(Equiv.summable_iff Nat.pairEquiv.symm).mpr hw_sum, ?_⟩
  exact (Equiv.tsum_eq Nat.pairEquiv.symm (fun p : ℕ × ℕ ↦ f p.1 p.2)).trans hw_tsum

/-- Summability and exact total dyadic weight of `rawStageDiffList` across all `(k, s)` for a
Solovay test enumerated by Kleene code `c`. -/
theorem summable_and_tsum_rawStageDiffList {c : Nat.Partrec.Code} {S : ℕ → Set (ℕ → Bool)}
    (hSEq : ∀ k : ℕ, S k =
      ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom), PiNat.wordCylinder σ)
    (hS_fin : (∑' k : ℕ, Computability.fairCoinMeasure (S k)) ≠ ⊤) :
    Summable (fun n : ℕ ↦
      ∑ τ ∈ (rawStageDiffList c n.unpair.1 n.unpair.2).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ))) ∧
    (∑' n : ℕ,
      ∑ τ ∈ (rawStageDiffList c n.unpair.1 n.unpair.2).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ))) =
      ∑' k : ℕ, (Computability.fairCoinMeasure (S k)).toReal :=
  summable_and_tsum_unpair_of_step
    (f := fun k s ↦ ∑ τ ∈ (rawStageDiffList c k s).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ)))
    (U := fun k s ↦ Computability.cylinderListSet (rawStageList c k s))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun _ ↦ by simp)
    (fun k _ _ hle _ hX ↦ by
      rcases Computability.mem_cylinderListSet_iff.mp hX with ⟨σ, hσ, hXσ⟩
      exact Computability.mem_cylinderListSet_iff.mpr ⟨σ, mem_rawStageList_of_le c hle hσ, hXσ⟩)
    (fun k ↦ (iUnion_cylinderListSet_rawStageList c k).trans (hSEq k).symm)
    (sum_toFinset_pow_rawStageDiffList_eq c)
    hS_fin

/-- Exact total dyadic weight identity for `rawStageDiffList` across all `(k, s)`. -/
theorem tsum_rawStageDiffList_eq {c : Nat.Partrec.Code} {S : ℕ → Set (ℕ → Bool)}
    (hSEq : ∀ k : ℕ, S k =
      ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom), PiNat.wordCylinder σ)
    (hS_fin : (∑' k : ℕ, Computability.fairCoinMeasure (S k)) ≠ ⊤) :
    (∑' n : ℕ,
      ∑ τ ∈ (rawStageDiffList c n.unpair.1 n.unpair.2).toFinset, (2 : ℝ) ^ (-(τ.length : ℤ))) =
      ∑' k : ℕ, (Computability.fairCoinMeasure (S k)).toReal :=
  (summable_and_tsum_rawStageDiffList hSEq hS_fin).2

/-- Levelwise capture transfer: every `X ∈ S k` belongs to
`Computability.cylinderListSet (rawStageDiffList c k s)` at some stage `s : ℕ`. -/
theorem exists_mem_cylinderListSet_rawStageDiffList_of_mem {c : Nat.Partrec.Code}
    {S : ℕ → Set (ℕ → Bool)}
    (hSEq : ∀ k : ℕ, S k =
      ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom), PiNat.wordCylinder σ)
    {k : ℕ} {X : ℕ → Bool} (hX : X ∈ S k) :
    ∃ s : ℕ, X ∈ Computability.cylinderListSet (rawStageDiffList c k s) := by
  classical
  rw [hSEq k, ← iUnion_cylinderListSet_rawStageList c k] at hX
  obtain ⟨T, hXT⟩ := Set.mem_iUnion.mp hX
  have hex : ∃ t : ℕ, X ∈ Computability.cylinderListSet (rawStageList c k t) := ⟨T, hXT⟩
  let T₀ := Nat.find hex
  have hT₀_spec : X ∈ Computability.cylinderListSet (rawStageList c k T₀) := Nat.find_spec hex
  have hT₀_ne : T₀ ≠ 0 := by intro h0; rw [h0] at hT₀_spec; simp at hT₀_spec
  obtain ⟨s, hs⟩ : ∃ s : ℕ, T₀ = s + 1 := ⟨T₀ - 1, by omega⟩
  refine ⟨s, ?_⟩
  rw [cylinderListSet_rawStageDiffList, ← hs]
  exact ⟨hT₀_spec, Nat.find_min hex (by omega)⟩

/-- Infinitely-often capture transfer: if `S` captures `X` in Solovay's sense, then the
disjointified stage-difference sequence `n ↦ rawStageDiffList c n.unpair.1 n.unpair.2` captures
`X` infinitely often. -/
theorem capturesTotalSolovay_rawStageDiffList_of_capturesSolovay {c : Nat.Partrec.Code}
    {S : ℕ → Set (ℕ → Bool)}
    (hSEq : ∀ k : ℕ, S k =
      ⋃ (σ : List Bool) (_ : (c.eval (Encodable.encode (k, σ))).Dom), PiNat.wordCylinder σ)
    {X : ℕ → Bool} (hcap : Computability.CapturesSolovay S X) :
    Computability.CapturesTotalSolovay
      (fun n : ℕ ↦ rawStageDiffList c n.unpair.1 n.unpair.2) X := by
  rw [Computability.capturesTotalSolovay_iff_forall_exists_ge]
  intro N
  obtain ⟨k, hk, hXk⟩ := Computability.capturesSolovay_iff_forall_exists_ge.mp hcap (N + 1)
  obtain ⟨s, hXs⟩ := exists_mem_cylinderListSet_rawStageDiffList_of_mem hSEq hXk
  refine ⟨Nat.pair k s, (Nat.le_add_right N 1).trans (hk.trans (Nat.left_le_pair k s)), ?_⟩
  simpa only [Nat.unpair_pair] using hXs

end DisjointifiedSolovay

end Papers.arxiv_2410_15563
