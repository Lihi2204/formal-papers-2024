module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2401_12604.Pls
public import Papers.arxiv_2401_12604.PpaGluability
public import Papers.arxiv_2401_12604.Quantum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate instantiations (all proved unconditionally under
standard Lean axioms) for every custom structure and family parameter bundle introduced in
`Papers.arxiv_2401_12604`:

* `canonicalAZCParams`, `canonicalYZParams`: concrete Galois-field polynomial-hash instantiations
  of `AZCParams` and `YZParams` (with an injective multi-coordinate code `C n` over an alphabet of
  size `max 2 (2 ^ n)`), together with unconditional membership in `PAP^{dt}`.
* `uniformPseudoDistribution`, `witness_lonelyPseudoExpectation`: non-degenerate instances of
  `PseudoDistribution` and `PseudoExpectation` (both uniform and `0`-nonwitnessing on `Lonely_5`).
* `witness_isGluable_sod`, `witness_isPolyLogGluable`: non-degenerate instances of `IsGluable` and
  `IsPolyLogGluable`.
* `witness_zSA_and_realSA`: non-degenerate `ZSheraliAdamsProof` and `RealSAProof` on `SoL_4`.
* `witness_holePigeonReduction`, `witness_randDTReduction`, `witness_sodState`: non-degenerate
  instances of `HolePigeonReduction`, `RandDTReduction`, and `SodState.Valid`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.Probability

/-! ### Non-degenerate `AZCParams` and `YZParams` via `GaloisField 2 r` -/

private noncomputable def gf2Proj (r : ℕ) : GaloisField 2 r →+ ZMod 2 := by
  classical
  let B := Module.Basis.ofVectorSpace (ZMod 2) (GaloisField 2 r)
  have hne : B.repr (1 : GaloisField 2 r) ≠ 0 := fun h =>
    one_ne_zero (B.repr.injective (h.trans (map_zero _).symm))
  have hex : ∃ i, B.repr (1 : GaloisField 2 r) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  exact (B.coord hex.choose).toAddMonoidHom

private theorem gf2Proj_surjective (r : ℕ) : Function.Surjective (gf2Proj r) := by
  classical
  intro z
  fin_cases z
  · exact ⟨0, map_zero _⟩
  · refine ⟨1, ?_⟩
    unfold gf2Proj
    dsimp only
    set B := Module.Basis.ofVectorSpace (ZMod 2) (GaloisField 2 r)
    have hne : B.repr (1 : GaloisField 2 r) ≠ 0 := fun h =>
      one_ne_zero (B.repr.injective (h.trans (map_zero _).symm))
    have hex : ∃ i, B.repr (1 : GaloisField 2 r) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finsupp.ext hall)
    have hnz : (B.coord hex.choose) (1 : GaloisField 2 r) ≠ 0 := hex.choose_spec
    change (B.coord hex.choose) (1 : GaloisField 2 r) = 1
    generalize (B.coord hex.choose) (1 : GaloisField 2 r) = v at hnz ⊢
    fin_cases v
    · exact False.elim (hnz rfl)
    · rfl

private theorem card_galoisField2 (r : ℕ) (hr : r ≠ 0) :
    @Fintype.card (GaloisField 2 r) (Fintype.ofFinite _) = 2 ^ r := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 r hr

private noncomputable def gf2Embed (n : ℕ) :
    Fin n × Fin (2 ^ n * max 2 n) ↪
      GaloisField 2 (logSize (n * (2 ^ n * max 2 n))) := by
  classical
  let r := logSize (n * (2 ^ n * max 2 n))
  have hr : r ≠ 0 := by have := one_le_logSize (n * (2 ^ n * max 2 n)); omega
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  have hcard_le :
      Fintype.card (Fin n × Fin (2 ^ n * max 2 n)) ≤ Fintype.card (GaloisField 2 r) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_galoisField2 r hr]
    have hpow : n * (2 ^ n * max 2 n) + 2 ≤ 2 ^ r := Nat.le_pow_clog (by omega) _
    omega
  exact Classical.choice (Function.Embedding.nonempty_of_card_le hcard_le)

/-- Canonical non-degenerate `AZCParams` built from `polyBoolHash` over `𝔽_{2^r}` with
`r(n) = logSize (n * m(n))`, `t(n) = max 2 n`, `m(n) = 2^n * max 2 n`, and `λ(n) = max 1 n`. -/
noncomputable def canonicalAZCParams : AZCParams where
  m n := 2 ^ n * max 2 n
  t n := max 2 n
  lam n := max 1 n
  keyBits n := logSize (n * (2 ^ n * max 2 n)) * max 1 n
  Key n := Fin (max 1 n) → GaloisField 2 (logSize (n * (2 ^ n * max 2 n)))
  keyFintype n :=
    @Pi.instFintype (Fin (max 1 n))
      (fun _ => GaloisField 2 (logSize (n * (2 ^ n * max 2 n)))) _ _
      (fun _ => Fintype.ofFinite _)
  keyDecEq n := Classical.decEq _
  eKey n := by
    let r := logSize (n * (2 ^ n * max 2 n))
    have hr : r ≠ 0 := by have := one_le_logSize (n * (2 ^ n * max 2 n)); omega
    let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
    refine Fintype.equivFinOfCardEq ?_
    rw [Fintype.card_fun, Fintype.card_fin, card_galoisField2 r hr, ← pow_mul]
  H n :=
    polyBoolHash (max 1 n) (gf2Embed n) (gf2Proj (logSize (n * (2 ^ n * max 2 n))))
  hH n :=
    @isKWiseIndependentHash_polyBoolHash
      (GaloisField 2 (logSize (n * (2 ^ n * max 2 n)))) _ (Fintype.ofFinite _)
      n (2 ^ n * max 2 n) (max 1 n)
      (gf2Embed n) (gf2Proj (logSize (n * (2 ^ n * max 2 n))))
      (gf2Proj_surjective _)
  hlam n := le_max_right 1 n
  ht n := le_max_left 2 n
  hm n := le_rfl
  hkey_poly := by
    refine ⟨2, 2, fun n => ?_⟩
    set L := logSize (n * (2 ^ n * max 2 n))
    have hL1 : 1 ≤ L := one_le_logSize _
    by_cases hn0 : n = 0
    · subst hn0
      have hL : L = 1 := by decide
      rw [hL]; norm_num
    · have hn1 : 1 ≤ n := by omega
      have h2n : 2 ^ n ≤ n * (2 ^ n * max 2 n) := by
        calc 2 ^ n = 1 * (2 ^ n * 1) := by ring
          _ ≤ n * (2 ^ n * max 2 n) :=
              Nat.mul_le_mul hn1 (Nat.mul_le_mul_left _ (by omega))
      have hnL : n ≤ L := by
        dsimp only [L]; rw [logSize_eq_clog]
        exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
      have hmax : max 1 n = n := max_eq_right hn1
      rw [hmax]
      have hsq : L * n ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left L hnL
      nlinarith
  ht_poly := by
    refine ⟨2, 1, fun n => ?_⟩
    set L := logSize (n * (2 ^ n * max 2 n))
    have hL1 : 1 ≤ L := one_le_logSize _
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      have h2n : 2 ^ n ≤ n * (2 ^ n * max 2 n) := by
        calc 2 ^ n = 1 * (2 ^ n * 1) := by ring
          _ ≤ n * (2 ^ n * max 2 n) :=
              Nat.mul_le_mul hn1 (Nat.mul_le_mul_left _ (by omega))
      have hnL : n ≤ L := by
        dsimp only [L]; rw [logSize_eq_clog]
        exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
      simp only [pow_one]
      omega

/-- Canonical non-degenerate `YZParams` extending `canonicalAZCParams` with alphabet size
`sigma n = max 2 (2 ^ n)` and a multi-coordinate code `C n` that is injective for all `n ≥ 2`. -/
noncomputable def canonicalYZParams : YZParams where
  toAZCParams := canonicalAZCParams
  sigma n := max 2 (2 ^ n)
  C n j i :=
    ⟨if i.val = 0 then j.val / max 2 n else j.val % max 2 n, by
      split_ifs
      · have hlt : j.val < 2 ^ n * max 2 n := j.isLt
        have hdiv : j.val / max 2 n < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          exact hlt
        exact lt_of_lt_of_le hdiv (le_max_right 2 (2 ^ n))
      · have hmod : j.val % max 2 n < max 2 n := Nat.mod_lt _ (by omega)
        have hle : max 2 n ≤ max 2 (2 ^ n) := by
          have := Nat.lt_two_pow_self (n := n)
          omega
        exact lt_of_lt_of_le hmod hle⟩
  hcode_poly := by
    refine ⟨4, 1, fun n => ?_⟩
    simp only [pow_one, canonicalAZCParams]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [zero_mul]
      decide
    · have hn1 : 1 ≤ n := by omega
      have hmax_le : max 2 n ≤ max 2 (2 ^ n) := by
        have := Nat.lt_two_pow_self (n := n)
        omega
      have hpow_le : 2 ^ n ≤ max 2 (2 ^ n) := le_max_right 2 (2 ^ n)
      have hprod : n * (2 ^ n * max 2 n) ≤ (n * max 2 (2 ^ n)) * (n * max 2 (2 ^ n)) := by
        have h1 : 2 ^ n * max 2 n ≤ max 2 (2 ^ n) * max 2 (2 ^ n) :=
          Nat.mul_le_mul hpow_le hmax_le
        have h2 : n * (2 ^ n * max 2 n) ≤ n * (max 2 (2 ^ n) * max 2 (2 ^ n)) :=
          Nat.mul_le_mul_left n h1
        have h3 : n ≤ n * n := Nat.le_mul_self n
        calc n * (2 ^ n * max 2 n)
            ≤ n * (max 2 (2 ^ n) * max 2 (2 ^ n)) := h2
          _ ≤ (n * n) * (max 2 (2 ^ n) * max 2 (2 ^ n)) := Nat.mul_le_mul_right _ h3
          _ = (n * max 2 (2 ^ n)) * (n * max 2 (2 ^ n)) := by ring
      have hmono := logSize_mono hprod
      have hmul := logSize_mul_le (n * max 2 (2 ^ n)) (n * max 2 (2 ^ n))
      omega

theorem canonicalYZParams_code_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (canonicalYZParams.C n) := by
  intro j₁ j₂ heq
  have h0 := congrArg Fin.val (congrFun heq ⟨0, by omega⟩)
  have h1 := congrArg Fin.val (congrFun heq ⟨1, by omega⟩)
  simp only [canonicalYZParams, ↓reduceIte, Nat.one_ne_zero] at h0 h1
  apply Fin.ext
  rw [← Nat.div_add_mod j₁.val (max 2 n), ← Nat.div_add_mod j₂.val (max 2 n), h0, h1]

theorem witness_azcFamily_mem_PAPdt : azcFamily canonicalAZCParams ∈ PAPdt :=
  azcFamily_mem_PAPdt canonicalAZCParams

theorem witness_yzFamily_mem_PAPdt : yzFamily canonicalYZParams ∈ PAPdt :=
  yzFamily_mem_PAPdt canonicalYZParams

/-! ### Non-degenerate `PseudoDistribution`, `PseudoExpectation`, `IsGluable`, and SA witnesses -/

/-- The uniform degree-`d` pseudodistribution over `Fin n → Bool`. -/
noncomputable def uniformPseudoDistribution (n d : ℕ) : PseudoDistribution (Fin n) d where
  dist S _ _ := (1 / 2 : ℝ) ^ S.card
  nonneg _ _ _ := by positivity
  sum_one S _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul]
    rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  marginal S _ T hTS b := by
    classical
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter fun a : { i : Fin n // i ∈ S } → Bool =>
          ∀ t : { i : Fin n // i ∈ T }, a ⟨t.1, hTS t.2⟩ = b t).card =
          2 ^ (S.card - T.card) := by
      have hbij :
          (Finset.univ.filter fun a : { i : Fin n // i ∈ S } → Bool =>
            ∀ t : { i : Fin n // i ∈ T }, a ⟨t.1, hTS t.2⟩ = b t).card =
            Fintype.card ({ i : Fin n // i ∈ S \ T } → Bool) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun a _ x => a ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ heq
          funext ⟨i, hiS⟩
          by_cases hiT : i ∈ T
          · have h1 := (Finset.mem_filter.mp ha₁).2 ⟨i, hiT⟩
            have h2 := (Finset.mem_filter.mp ha₂).2 ⟨i, hiT⟩
            exact h1.trans h2.symm
          · exact congrFun heq ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiT⟩⟩
        · intro f _
          let a : { i : Fin n // i ∈ S } → Bool := fun x =>
            if hxT : x.1 ∈ T then b ⟨x.1, hxT⟩
            else f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxT⟩⟩
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩, ?_⟩
          · simp [a, t.2]
          · funext ⟨i, hiST⟩
            have hiT : i ∉ T := (Finset.mem_sdiff.mp hiST).2
            simp [a, hiT]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff_of_subset hTS]
    rw [hcard, one_div, inv_pow, inv_pow]
    have hadd : T.card + (S.card - T.card) = S.card :=
      Nat.add_sub_cancel' (Finset.card_le_card hTS)
    have hpow : (2 : ℝ) ^ S.card = (2 : ℝ) ^ T.card * (2 : ℝ) ^ (S.card - T.card) := by
      rw [← pow_add, hadd]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow, mul_inv]
    have hnz : (2 : ℝ) ^ (S.card - T.card) ≠ 0 := by positivity
    field_simp [hnz]

theorem witness_pseudoDistribution_nondeg :
    (uniformPseudoDistribution 4 2).toPseudoExpectation.evalConj Conjunction.one
      (by simp [Conjunction.one, Conjunction.deg]) = 1 :=
  (uniformPseudoDistribution 4 2).toPseudoExpectation.evalConj_one

theorem witness_lonelyPseudoExpectation_nondeg :
    (lonelyPseudoExpectation 4 2 (by decide)).IsEpsNonwitnessing
      (lonelyRel (2 * 4 + 1) (by decide)) 0 :=
  lonelyPseudoExpectation_zero_nonwitnessing 4 2 (by decide)

theorem witness_isGluable_sod :
    Nonempty (IsGluable (sodRel 64 (by decide)) 2
      ((2 + 2 + 2) * (bitWidth 64 + 2)) 2 2) :=
  isGluable_sodRel 64 2 2 2 (by decide) (by decide)

theorem witness_isPolyLogGluable :
    IsPolyLogGluable sodFamily ∧ IsPolyLogGluable lonelyFamily :=
  ⟨isPolyLogGluable_sodFamily, isPolyLogGluable_lonelyFamily⟩

theorem witness_zSA_and_realSA :
    Nonempty (ZSheraliAdamsProof (sinkOfLineRel 4 (by decide))
      (4 * 1 * bitWidth 4 + 1) (2 * 4 * 2 ^ (4 * 1 * bitWidth 4 + 1))) ∧
    ∃ W : ℝ, Nonempty (RealSAProof (sinkOfLineRel 4 (by decide))
      (4 * 1 * bitWidth 4 + 1) W) := by
  have hz := zSA_of_sinkOfLine_reduction (N := 4) (d := 1) (by decide)
    (DTReduction.id (sinkOfLineRel 4 (by decide)))
    (DTReduction.isDepthBounded_id _)
  refine ⟨hz, ?_⟩
  obtain ⟨P⟩ := hz
  refine ⟨∑ C : { C : Conjunction (Fin (4 * (2 * bitWidth 4))) //
      C.deg ≤ 4 * 1 * bitWidth 4 + 1 }, (P.wit C : ℝ), ⟨{
    junta := fun D => (P.junta D : ℝ)
    wit := fun C => (P.wit C : ℝ)
    junta_nonneg := fun D => Nat.cast_nonneg _
    wit_nonneg := fun C => Nat.cast_nonneg _
    wit_support := fun C hne => P.wit_support C (by exact_mod_cast hne)
    weight_le := le_rfl
    identity := P.identity }⟩⟩

/-- Non-degenerate `HolePigeonReduction` on `2-Pigeon^5_4`. -/
def witnessHolePigeonReduction :
    HolePigeonReduction (pigeonRel 2 5 4 (by decide)) 2 5 4 (1 * bitWidth 4) :=
  (DTReduction.id (pigeonRel 2 5 4 (by decide))).toHolePigeonReduction
    (DTReduction.isDepthBounded_id _)

/-- Non-degenerate randomized decision-tree reduction on `2-Pigeon^5_4` with uniform 2-seed
randomness (`Seed = Bool`, probability `1 / 2` per seed). -/
noncomputable def witnessRandDTReduction :
    RandDTReduction (pigeonRel 2 5 4 (by decide)) (pigeonRel 2 5 4 (by decide)) 1 where
  Seed := Bool
  dist _ := 1 / 2
  dist_nonneg _ := by norm_num
  dist_sum := by norm_num
  f _ := (DTReduction.id (pigeonRel 2 5 4 (by decide))).f
  g _ := (DTReduction.id (pigeonRel 2 5 4 (by decide))).g
  depth_f _ j := (DTReduction.isDepthBounded_id _).1 j
  depth_g _ o := (DTReduction.isDepthBounded_id _).2 o
  sound_prob x :=
    ⟨Finset.univ, fun _ _ o ho => (DTReduction.id _).correct x o ho, by norm_num⟩

/-- Non-degenerate valid `SodState` on the `4 × 4` grid with an active edge `(0, 0) → (1, 1)`. -/
def witnessSodState : SodState 4 where
  active u :=
    if u = (⟨0, by decide⟩, ⟨0, by decide⟩) ∨ u = (⟨1, by decide⟩, ⟨1, by decide⟩)
    then some true else none
  succ u :=
    if u = (⟨0, by decide⟩, ⟨0, by decide⟩) then some ⟨1, by decide⟩ else none

theorem witnessSodState_valid :
    witnessSodState.Valid (by decide) 3 ∧ witnessSodState.touched.card = 2 := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    dsimp only [witnessSodState] at hu ⊢
    split_ifs at hu ⊢ with h1 h2 <;> simp_all
  · intro u hu
    dsimp only [witnessSodState] at hu
    split_ifs at hu with h
    rcases h with rfl | rfl <;> decide
  · intro u c ha hs hlt
    dsimp only [witnessSodState] at ha hs ⊢
    split_ifs at hs with h0
    subst h0
    simp only [Option.some.injEq] at hs
    subst hs
    simp
  · classical
    have hset : witnessSodState.touched =
        {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩)} := by
      ext u
      rw [SodState.mem_touched_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, witnessSodState]
      split_ifs <;> simp_all
    rw [hset, Finset.card_pair]
    decide

end Papers.arxiv_2401_12604
