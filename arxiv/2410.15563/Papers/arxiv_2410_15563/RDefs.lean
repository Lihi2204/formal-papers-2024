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

public import PaperLib.Computability.ComputableAnalysis.OracleReal
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Computability.SingleOracle.Evaln

import TauCeti.Computability.SingleOracle.Primrec

/-!
# Computable Real Functions and Real Solovay Reducibility Definitions

This module formalizes Section 1.3 and the Section 1.4 definitions of Ivan Titov's paper
*Variants of Solovay reducibility* (`arXiv:2410.15563v3`) under standard Lean axioms:

- Effective rational approximations `IsEffectiveApprox`, computable reals `IsComputableReal`, and
  both directions of the effective distance-to-limit lemma (`effective_distance_to_limit_direct`
  and `effective_distance_to_limit_inverse`).
- Type-2 Turing machines on rational sequences via `TauCeti.Oracle.Single.Code`, bounded-tolerance
  halting `Type2HaltsWithTol`, uniform Type-2 computability `IsType2ComputableOn`, the exact
  equivalence `isType2ComputableOn_iff_isOracleComputableOn` with
  `Computability.IsOracleComputableOn`, Weihrauch's continuity theorem
  (`IsType2ComputableOn.continuousOn` and `IsType2ComputableOn.continuousOn_Ioo`), algebraic and
  composition closure laws (`mono`, `congr`, `const`, `id`, `neg`, `abs`, `add`, `sub`, `mul`,
  `comp`), and compilation from computable prefix step functions (`exists_code_of_computable_seq`,
  `exists_code_of_computable_option_seq`).
- Real translation functions `IsRTranslationFun`, real Solovay reducibility
  `RealSolovayReducible` ($\le_{\mathrm{S}}^{\mathbb{R}}$), weak real translation functions
  `IsWeakRTranslationFun`, and computable Lipschitz reducibilities on a c.e. open interval
  `ComputablyLipschitzOpen` ($\le_{\mathrm{cL}}^{\mathrm{open}}$) and locally
  `ComputablyLipschitzLocal` ($\le_{\mathrm{cL}}^{\mathrm{loc}}$), together with the core
  implications (`RealSolovayReducible.to_computablyLipschitzOpen`,
  `ComputablyLipschitzLocal.to_computablyLipschitzOpen`, and `computablyLipschitzLocal_iff_on_Icc`
  via clamping outside $[0, b]$).

## Main declarations

- `Papers.arxiv_2410_15563.IsEffectiveApprox`,
  `Papers.arxiv_2410_15563.effective_distance_to_limit_direct`,
  `Papers.arxiv_2410_15563.effective_distance_to_limit_inverse`,
  `Papers.arxiv_2410_15563.IsComputableReal`,
  `Papers.arxiv_2410_15563.isComputableReal_iff_isOracleComputableReal`.
- `Papers.arxiv_2410_15563.Type2HaltsWithTol`,
  `Papers.arxiv_2410_15563.Type2ComputesOn`,
  `Papers.arxiv_2410_15563.IsType2ComputableOn`,
  `Papers.arxiv_2410_15563.isType2ComputableOn_iff_isOracleComputableOn`,
  `Papers.arxiv_2410_15563.IsType2ComputableOn.continuousOn`,
  `Papers.arxiv_2410_15563.IsType2ComputableOn.continuousOn_Ioo`,
  `Papers.arxiv_2410_15563.exists_code_of_computable_seq`,
  `Papers.arxiv_2410_15563.exists_code_of_computable_option_seq`.
- `Papers.arxiv_2410_15563.IsRTranslationFun`,
  `Papers.arxiv_2410_15563.RealSolovayReducible`,
  `Papers.arxiv_2410_15563.IsWeakRTranslationFun`,
  `Papers.arxiv_2410_15563.ComputablyLipschitzOpen`,
  `Papers.arxiv_2410_15563.ComputablyLipschitzLocal`,
  `Papers.arxiv_2410_15563.RealSolovayReducible.to_computablyLipschitzOpen`,
  `Papers.arxiv_2410_15563.ComputablyLipschitzLocal.to_computablyLipschitzOpen`,
  `Papers.arxiv_2410_15563.computablyLipschitzLocal_iff_on_Icc`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v3`):
  - Section 1.3 (`Computable functions on reals`): `IsEffectiveApprox`,
    `effective_distance_to_limit_direct` (`\label{effective-distance-to-limit}`(a)),
    `effective_distance_to_limit_inverse` (`\label{effective-distance-to-limit}`(b)),
    `IsComputableReal`, `Type2HaltsWithTol`, `Type2ComputesOn`, `IsType2ComputableOn`,
    `IsType2ComputableOn.continuousOn`, `IsType2ComputableOn.continuousOn_Ioo`.
  - Section 1.4 (`Variants of Solovay reducibility defined via translation function on reals`):
    `IsRTranslationFun`, `RealSolovayReducible`,
    `IsWeakRTranslationFun`, `ComputablyLipschitzOpen`, `ComputablyLipschitzLocal`,
    `RealSolovayReducible.to_computablyLipschitzOpen`,
    `ComputablyLipschitzLocal.to_computablyLipschitzOpen`, `computablyLipschitzLocal_iff_on_Icc`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open TauCeti.Oracle.Single Computability

private lemma computable_encodeRat_std : Computable (Encodable.encode : ℚ → ℕ) :=
  Primrec₂.natPair.to_comp.comp (Computable.encode.comp computable_rat_num) computable_rat_den

private def decodeRatStd (k : ℕ) : ℚ := Rat.divInt (Denumerable.ofNat ℤ k.unpair.1) k.unpair.2

private lemma computable_decodeRatStd : Computable decodeRatStd :=
  computable_divInt.comp ((Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

@[simp]
private lemma decodeRatStd_encode (q : ℚ) : decodeRatStd (Encodable.encode q) = q := by
  have heq : Encodable.encode q = Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den := rfl
  have hz : Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable q.num) = q.num :=
    Equiv.intEquivNat.symm_apply_apply q.num
  rw [heq, decodeRatStd, Nat.unpair_pair, hz]
  exact Rat.num_divInt_den q

private def encRatList (L : List ℚ) : ℕ := Encodable.encode (L.map Encodable.encode)

private def decRatList (m : ℕ) : List ℚ := (Denumerable.ofNat (List ℕ) m).map decodeRatStd

private lemma computable_encRatList : Computable encRatList :=
  Computable.encode.comp (Computable.list_map Computable.id
    (computable_encodeRat_std.comp Computable.snd))

private lemma computable_decRatList : Computable decRatList :=
  Computable.list_map (Computable.ofNat (List ℕ)) (computable_decodeRatStd.comp Computable.snd)

@[simp]
private lemma decRatList_encRatList (L : List ℚ) : decRatList (encRatList L) = L := by
  simp only [decRatList, encRatList, Denumerable.ofNat_encode, List.map_map, Function.comp_def,
    decodeRatStd_encode, List.map_id']

private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma two_zpow_neg_eq_double (k : ℤ) : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
  rw [show -k = -(k + 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring

/-! ### Effective approximations and distance to limit -/

section EffectiveApprox

/-- A rational sequence $q_0, q_1, \dots$ is an effective approximation if
$|q_n - q_{n+1}| < 2^{-n}$ for every $n \in \mathbb{N}$. -/
def IsEffectiveApprox (q : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional equality for `IsEffectiveApprox`. -/
theorem isEffectiveApprox_def (q : ℕ → ℚ) :
    IsEffectiveApprox q =
      (∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ))) := by rfl

/-- Unfolding equivalence for `IsEffectiveApprox`. -/
@[simp, grind =]
theorem isEffectiveApprox_iff {q : ℕ → ℚ} :
    IsEffectiveApprox q ↔ ∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- Every constant rational sequence is an effective approximation. -/
theorem isEffectiveApprox_const (q : ℚ) : IsEffectiveApprox (fun _ ↦ q) := fun n ↦ by
  simp only [sub_self, abs_zero]; positivity

/-- Shifting an effective approximation preserves `IsEffectiveApprox`. -/
theorem IsEffectiveApprox.shift {q : ℕ → ℚ} (hq : IsEffectiveApprox q) (k : ℕ) :
    IsEffectiveApprox (fun n ↦ q (n + k)) := fun n ↦ by
  have h1 := (hq (n + k)).trans_le
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -((n + k : ℕ) : ℤ) ≤ -(n : ℤ)))
  simpa only [Nat.add_right_comm] using h1

/-- Positive non-vacuity witness for `IsEffectiveApprox`. -/
theorem exists_isEffectiveApprox : ∃ q : ℕ → ℚ, IsEffectiveApprox q :=
  ⟨fun _ ↦ 0, isEffectiveApprox_const 0⟩

/-- Negative non-tautology witness for `IsEffectiveApprox`. -/
theorem exists_not_isEffectiveApprox : ∃ q : ℕ → ℚ, ¬ IsEffectiveApprox q := by
  refine ⟨fun n ↦ n, fun h ↦ ?_⟩
  have h0 := h 0
  norm_num at h0

private lemma abs_sub_add_le_of_step_lt {q : ℕ → ℚ}
    (h : ∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)))
    (n j : ℕ) :
    |(q (n + 1) : ℝ) - (q (n + 1 + j) : ℝ)| ≤
      (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-((n + j : ℕ) : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := (h (n + 1 + j)).le
    have htri := abs_sub_le (q (n + 1) : ℝ) (q (n + 1 + j) : ℝ) (q (n + 1 + (j + 1)) : ℝ)
    have hpow : (2 : ℝ) ^ (-((n + j : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((n + 1 + j : ℕ) : ℤ)) + (2 : ℝ) ^ (-((n + (j + 1) : ℕ) : ℤ)) := by
      have h1 : -((n + j : ℕ) : ℤ) = -((n + 1 + j : ℕ) : ℤ) + 1 := by omega
      have h2 : -((n + (j + 1) : ℕ) : ℤ) = -((n + 1 + j : ℕ) : ℤ) := by omega
      rw [h1, h2, zpow_add₀ (by norm_num), zpow_one]; ring
    rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega] at htri ⊢
    rw [show n + (j + 1) = n + 1 + j by omega] at hpow ⊢
    linarith

private lemma abs_sub_le_of_le {q : ℕ → ℚ}
    (h : ∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)))
    {n m : ℕ} (hnm : n ≤ m) :
    |(q n : ℝ) - (q m : ℝ)| ≤ (2 : ℝ) ^ (-(n : ℤ)) + |(q n : ℝ) - (q (n + 1) : ℝ)| := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · simp only [sub_self, abs_zero]; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - (n + 1), by omega⟩
    have h1 := abs_sub_add_le_of_step_lt h n j
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n + j : ℕ) : ℤ)) := by positivity
    have htri := abs_sub_le (q n : ℝ) (q (n + 1) : ℝ) (q (n + 1 + j) : ℝ)
    linarith

private lemma abs_sub_lt_of_tendsto {q : ℕ → ℚ} {x : ℝ}
    (htend : Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x))
    (h : ∀ n : ℕ, |(q n : ℝ) - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)))
    (n : ℕ) :
    |x - (q n : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) - 1)) := by
  have hlim : Filter.Tendsto (fun m ↦ |(q n : ℝ) - (q m : ℝ)|) Filter.atTop
      (𝓝 |(q n : ℝ) - x|) :=
    (tendsto_const_nhds.sub htend).abs
  have hle : |(q n : ℝ) - x| ≤ (2 : ℝ) ^ (-(n : ℤ)) + |(q n : ℝ) - (q (n + 1) : ℝ)| := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hnm
    exact abs_sub_le_of_le h hnm
  have hlt : |(q n : ℝ) - x| < (2 : ℝ) ^ (-((n : ℤ) - 1)) := by
    have hpow : (2 : ℝ) ^ (-((n : ℤ) - 1)) = (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (-(n : ℤ)) := by
      have h1 : -((n : ℤ) - 1) = -(n : ℤ) + 1 := by omega
      rw [h1, zpow_add₀ (by norm_num), zpow_one]; ring
    linarith [h n]
  simpa only [abs_sub_comm] using hlt

/-- Every effective approximation $q_0, q_1, \dots$ converges to a real limit $x$ satisfying
$|x - q_n| < 2^{-(n - 1)}$ for all $n \in \mathbb{N}$. -/
theorem effective_distance_to_limit_direct {q : ℕ → ℚ} (hq : IsEffectiveApprox q) :
    ∃ x : ℝ, (∀ n : ℕ, |x - (q n : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) - 1))) ∧
      Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x) := by
  have hcau : CauchySeq (fun n ↦ (q n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have h1 := abs_sub_le_of_le hq hmn
      have h2 := (hq m).le
      have h3 : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    · rw [abs_sub_comm]
      have h1 := abs_sub_le_of_le hq hnm
      have h2 := (hq n).le
      have h3 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨x, fun n ↦ abs_sub_lt_of_tendsto hx hq n, hx⟩

/-- If a rational sequence $q_0, q_1, \dots$ converges to $x \in \mathbb{R}$ and satisfies
$|q_{n+1} - q_n| < 2^{-n}$ for all $n \in \mathbb{N}$, then $q$ is an effective approximation
and $|x - q_n| < 2^{-(n - 1)}$ for all $n \in \mathbb{N}$. -/
theorem effective_distance_to_limit_inverse {q : ℕ → ℚ} {x : ℝ}
    (htend : Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x))
    (h : ∀ n : ℕ, |(q (n + 1) : ℝ) - (q n : ℝ)| < (2 : ℝ) ^ (-(n : ℤ))) :
    IsEffectiveApprox q ∧ ∀ n : ℕ, |x - (q n : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) - 1)) := by
  have hq : IsEffectiveApprox q := fun n ↦ by rw [abs_sub_comm]; exact h n
  exact ⟨hq, fun n ↦ abs_sub_lt_of_tendsto htend hq n⟩

/-- Distance bound $|x - q_n| < 2^{-(n - 1)}$ for an effective approximation $q$ converging to
$x$. -/
theorem IsEffectiveApprox.abs_sub_lt {q : ℕ → ℚ} {x : ℝ} (hq : IsEffectiveApprox q)
    (htend : Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) :
    |x - (q n : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) - 1)) :=
  abs_sub_lt_of_tendsto htend hq n

/-- Shifted distance bound $|x - q_{n+1}| < 2^{-n}$ for an effective approximation $q$ converging
to $x$. -/
theorem IsEffectiveApprox.abs_sub_succ_lt {q : ℕ → ℚ} {x : ℝ} (hq : IsEffectiveApprox q)
    (htend : Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) :
    |x - (q (n + 1) : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)) := by
  have h := hq.abs_sub_lt htend (n + 1)
  have hexp : -(((n + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) := by omega
  rwa [hexp] at h

end EffectiveApprox

/-! ### Computable real numbers and dyadic rounding helpers -/

section ComputableReals

private lemma computable_decide_rat_rel {α : Type*} [Primcodable α] {R : ℚ × ℚ → Prop}
    [DecidablePred R] (hR : ComputablePred R) {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (R (f a, g a)) := by
  obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.mp
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ hR)
  exact hb.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congrFun heq a).symm)

private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
    computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 :=
    ComputablePred.computable_iff.mpr ⟨_, Primrec.and.to_comp.comp
      (computable_decide_rat_rel computablePred_rat_le hz Computable.fst)
      (computable_decide_rat_rel computablePred_rat_lt Computable.fst
        (computable_rat_add.comp hz (Computable.const 1))),
      funext fun _ ↦ propext (by simp)⟩
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 := fun q ↦
    ⟨@Encodable.encode ℤ Primcodable.toEncodable ⌊q⌋,
      by rw [Denumerable.ofNat_encode]; exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦
    (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm

private def roundDyadic (q : ℚ) (n : ℕ) : ℚ :=
  Computability.dyadicRat (2 * ⌊q * (2 : ℚ) ^ n⌋ + 1) (-((n : ℤ) + 1))

private lemma computable_roundDyadic : Computable₂ roundDyadic :=
  (Computability.computable_dyadicRat.comp
    (primrec_int_add.to_comp.comp
      (primrec_int_mul.to_comp.comp (Computable.const 2)
        (computable_rat_floor.comp (computable_rat_mul.comp Computable.fst
          (computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd))))
      (Computable.const 1))
    (primrec_int_neg.to_comp.comp (primrec_int_add.to_comp.comp
      (primrec_int_ofNat.to_comp.comp Computable.snd) (Computable.const 1)))).to₂

private lemma abs_roundDyadic_sub_le (q : ℚ) (n : ℕ) :
    |(roundDyadic q n : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
  set y : ℝ := (q : ℝ) * (2 : ℝ) ^ n
  have hfl1 : (⌊q * (2 : ℚ) ^ n⌋ : ℝ) ≤ y := by
    simpa only [y, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (q * (2 : ℚ) ^ n))
  have hfl2 : y < (⌊q * (2 : ℚ) ^ n⌋ : ℝ) + 1 := by
    simpa only [y, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_intCast] using (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one (q * (2 : ℚ) ^ n))
  have hfl : ⌊y⌋ = ⌊q * (2 : ℚ) ^ n⌋ := Int.floor_eq_iff.mpr ⟨hfl1, hfl2⟩
  have hcast : (roundDyadic q n : ℝ) =
      (2 * (⌊y⌋ : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
    simp only [roundDyadic, Computability.dyadicRat_apply, hfl]; push_cast; rfl
  have hmul : (q : ℝ) = y * (2 : ℝ) ^ (-(n : ℤ)) := by
    dsimp only [y]; rw [mul_assoc, ← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num)]; simp
  rw [hcast, hmul, two_zpow_neg_eq_double n, abs_le]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 1)) := by positivity
  constructor <;> nlinarith [Int.floor_le y, Int.lt_floor_add_one y]

/-- A real number $x \in \mathbb{R}$ is computable if there exists a computable effective
approximation $q : \mathbb{N} \to \mathbb{Q}$ converging to $x$. -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → ℚ, Computable q ∧ IsEffectiveApprox q ∧
    Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x)

/-- Definitional equality for `IsComputableReal`. -/
theorem isComputableReal_def (x : ℝ) :
    IsComputableReal x =
      (∃ q : ℕ → ℚ, Computable q ∧ IsEffectiveApprox q ∧
        Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x)) := by rfl

/-- Unfolding equivalence for `IsComputableReal`. -/
@[simp, grind =]
theorem isComputableReal_iff {x : ℝ} :
    IsComputableReal x ↔
      ∃ q : ℕ → ℚ, Computable q ∧ IsEffectiveApprox q ∧
        Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 x) := Iff.rfl

/-- Computability via effective rational approximations coincides with
`Computability.IsOracleComputableReal`. -/
theorem isComputableReal_iff_isOracleComputableReal {x : ℝ} :
    IsComputableReal x ↔ Computability.IsOracleComputableReal x := by
  rw [Computability.isOracleComputableReal_iff]
  constructor
  · rintro ⟨q, hqcomp, hqeff, hqtend⟩
    refine ⟨fun n ↦ roundDyadic (q (n + 2)) (n + 1),
      computable_roundDyadic.comp (hqcomp.comp (Primrec.nat_add.to_comp.comp Computable.id
        (Computable.const 2))) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)),
      fun n ↦ Computability.isDyadicRat_dyadicRat _ _, fun n ↦ ?_⟩
    have h1 := abs_roundDyadic_sub_le (q (n + 2)) (n + 1)
    have h2 : |(q (n + 2) : ℝ) - x| < (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      rw [abs_sub_comm]
      have h := hqeff.abs_sub_succ_lt hqtend (n + 1)
      have hexp : -(((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by omega
      rwa [hexp] at h
    have htri := abs_sub_le (roundDyadic (q (n + 2)) (n + 1) : ℝ) (q (n + 2) : ℝ) x
    have hpow1 : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (-(n : ℤ)) =
        (2 : ℝ) ^ (-((n : ℤ) + 1)) + (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      rw [two_zpow_neg_eq_double n]; ring
    linarith
  · rintro ⟨f, hfcomp, _, hflt⟩
    refine ⟨fun n ↦ f (n + 2),
      hfcomp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)),
      fun n ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · have h1 : |(f (n + 2) : ℝ) - x| < (2 : ℝ) ^ (-((n : ℤ) + 2)) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hflt (n + 2)
      have h2 : |(f (n + 3) : ℝ) - x| < (2 : ℝ) ^ (-((n : ℤ) + 3)) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hflt (n + 3)
      have htri := abs_sub_le (f (n + 2) : ℝ) x (f (n + 3) : ℝ)
      rw [abs_sub_comm x (f (n + 3) : ℝ)] at htri
      have hp1 : (2 : ℝ) ^ (-((n : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (-((n : ℤ) + 3)) < (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) =
          (2 : ℝ) ^ (-((n : ℤ) + 1)) + (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double n]; ring
      linarith
    · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hflt (n + 2)).trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)

/-- Every rational number is a computable real. -/
theorem isComputableReal_rat (q : ℚ) : IsComputableReal (q : ℝ) :=
  isComputableReal_iff_isOracleComputableReal.mpr (Computability.isOracleComputableReal_rat q)

/-- Zero is a computable real. -/
theorem isComputableReal_zero : IsComputableReal 0 :=
  isComputableReal_iff_isOracleComputableReal.mpr Computability.isOracleComputableReal_zero

/-- One is a computable real. -/
theorem isComputableReal_one : IsComputableReal 1 :=
  isComputableReal_iff_isOracleComputableReal.mpr Computability.isOracleComputableReal_one

end ComputableReals

/-! ### Type-2 Turing machines on rational sequences -/

section Type2Machines

private def codeSubstOracle (c d : Code) : Code :=
  match c with
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => d
  | .pair cf cg => .pair (codeSubstOracle cf d) (codeSubstOracle cg d)
  | .comp cf cg => .comp (codeSubstOracle cf d) (codeSubstOracle cg d)
  | .prec cf cg => .prec (codeSubstOracle cf d) (codeSubstOracle cg d)
  | .rfind' cf => .rfind' (codeSubstOracle cf d)

private lemma eval_codeSubstOracle (O : ℕ →. ℕ) (c d : Code) :
    Code.eval O (codeSubstOracle c d) = Code.eval (Code.eval O d) c := by
  induction c with
  | zero | succ | left | right | oracle =>
    exact funext fun _ ↦ by simp [codeSubstOracle]
  | pair cf cg ihf ihg =>
    exact funext fun _ ↦ by simp [codeSubstOracle, ihf, ihg]
  | comp cf cg ihf ihg =>
    exact funext fun _ ↦ by simp [codeSubstOracle, ihf, ihg]
  | prec cf cg ihf ihg =>
    rw [codeSubstOracle]
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a, n.unpair.2 = m
    induction m with
    | zero => simp [ihf]
    | succ m ihm => rw [Code.eval_prec_succ, Code.eval_prec_succ, ihm, ihg]
  | rfind' cf ihf =>
    rw [codeSubstOracle]
    refine funext fun n ↦ ?_
    rw [← Nat.pair_unpair n, Code.eval_rfind', Code.eval_rfind', ihf]

private lemma eval_comp_eq_some {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hg : Code.eval O cg x = Part.some y) (hf : Code.eval O cf y = Part.some z) :
    Code.eval O (Code.comp cf cg) x = Part.some z := by
  rw [Code.eval_comp]; exact Part.bind_eq_some_iff.mpr ⟨y, hg, hf⟩

private lemma mem_eval_comp_of_eq_some {O : ℕ →. ℕ} {cf cg : Code} {x z y : ℕ}
    (hg : Code.eval O cg x = Part.some z) :
    y ∈ Code.eval O (Code.comp cf cg) x ↔ y ∈ Code.eval O cf z := by
  rw [← Part.eq_some_iff, ← Part.eq_some_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ eval_comp_eq_some hg h⟩
  have h1 : Code.eval O (Code.comp cf cg) x = Part.some y := h
  rw [Code.eval_comp] at h1
  obtain ⟨w, hw, hy⟩ := Part.bind_eq_some_iff.mp h1
  have hwz : w = z := Part.some_inj.mp (hw.symm.trans hg)
  rwa [← hwz]

private lemma eval_pair_eq_some {O : ℕ →. ℕ} {cf cg : Code} {x y z : ℕ}
    (hf : Code.eval O cf x = Part.some y) (hg : Code.eval O cg x = Part.some z) :
    Code.eval O (Code.pair cf cg) x = Part.some (Nat.pair y z) :=
  Part.eq_some_iff.mpr (Code.mem_eval_pair.mpr ⟨y, Part.eq_some_iff.mp hf, z,
    Part.eq_some_iff.mp hg, rfl⟩)

private lemma exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ O x, Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩

private lemma exists_code_ratPrefix :
    ∃ c : Code, ∀ (p : ℕ → ℚ) (a k : ℕ),
      Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) c (Nat.pair a k) =
        Part.some (encRatList ((List.range k).map p)) := by
  obtain ⟨c0, hc0⟩ := exists_code_of_computable (Computable.const (encRatList []))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable (computable_encRatList.comp
    (Computable.list_append.comp
      (computable_decRatList.comp (Computable.fst.comp Computable.unpair))
      (Computable.list_cons.comp
        (computable_decodeRatStd.comp (Computable.snd.comp Computable.unpair))
        (Computable.const []))))
  refine ⟨Code.prec c0 (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
      (Code.comp Code.oracle (Code.comp Code.left Code.right)))), fun p a k ↦ ?_⟩
  induction k with
  | zero => rw [Code.eval_prec_zero, hc0]; rfl
  | succ k ih =>
    let lk := encRatList ((List.range k).map p)
    let O : ℕ →. ℕ := Computability.encodeRatOracle p
    rw [Code.eval_prec_succ]
    refine Part.bind_eq_some_iff.mpr ⟨lk, ih, ?_⟩
    have hr0 : Code.eval O Code.right (Nat.pair a (Nat.pair k lk)) = Part.some (Nat.pair k lk) := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair a (Nat.pair k lk))
    have hr1 : Code.eval O Code.right (Nat.pair k lk) = Part.some lk := by
      simpa only [Nat.unpair_pair] using Code.eval_right (O := O) (Nat.pair k lk)
    have hl1 : Code.eval O Code.left (Nat.pair k lk) = Part.some k := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair k lk)
    have h1 := eval_comp_eq_some hr0 hr1
    have horc : Code.eval O Code.oracle k = Part.some (Encodable.encode (p k)) := by simp [O]
    have h2 := eval_comp_eq_some (eval_comp_eq_some hr0 hl1) horc
    refine eval_comp_eq_some (eval_pair_eq_some h1 h2) ?_
    rw [hcs, List.range_succ, List.map_append, List.map_singleton]
    simp only [lk, Nat.unpair_pair, decRatList_encRatList, decodeRatStd_encode]

/-- Given a computable step function `step : List ℚ → ℕ → ℚ` and computable prefix-length bound
`len : ℕ → ℕ` such that `F p n = step ((List.range (len n)).map p) n`, there exists a single-oracle
program `M : TauCeti.Oracle.Single.Code` computing `Encodable.encode (F p n)` on input `n` from
oracle `Computability.encodeRatOracle p`. -/
theorem exists_code_of_computable_seq {F : (ℕ → ℚ) → ℕ → ℚ}
    {step : List ℚ → ℕ → ℚ} {len : ℕ → ℕ}
    (hstep : Computable₂ step) (hlen : Computable len)
    (hF : ∀ p n, F p n = step ((List.range (len n)).map p) n) :
    ∃ M : TauCeti.Oracle.Single.Code, ∀ (p : ℕ → ℚ) (n : ℕ),
      Encodable.encode (F p n) ∈ M.eval (Computability.encodeRatOracle p) n := by
  obtain ⟨cpref, hcpref⟩ := exists_code_ratPrefix
  obtain ⟨clen, hclen⟩ := exists_code_of_computable hlen
  obtain ⟨ceval, hceval⟩ := exists_code_of_computable (computable_encodeRat_std.comp
    (hstep.comp (computable_decRatList.comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)))
  let idCode : Code := Code.pair Code.left Code.right
  refine ⟨Code.comp ceval (Code.pair (Code.comp cpref (Code.pair idCode clen)) idCode),
    fun p n ↦ Part.eq_some_iff.mp ?_⟩
  have hid : Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) idCode n = Part.some n := by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some (Code.eval_left (O := (Computability.encodeRatOracle p : ℕ →. ℕ)) n)
        (Code.eval_right n)
  have hp1 := eval_comp_eq_some (eval_pair_eq_some hid (hclen _ n)) (hcpref p n (len n))
  refine eval_comp_eq_some (eval_pair_eq_some hp1 hid) ?_
  rw [hceval]
  simp only [Nat.unpair_pair, decRatList_encRatList, ← hF p n]

/-- Given a computable partial step function `step : List ℚ → ℕ → Option ℚ` that eventually
produces `some (F p n)` on a finite prefix `(List.range k).map p`, there exists a single-oracle
program `M : TauCeti.Oracle.Single.Code` computing `Encodable.encode (F p n)` on input `n` from
oracle `Computability.encodeRatOracle p`. -/
theorem exists_code_of_computable_option_seq {F : (ℕ → ℚ) → ℕ → ℚ}
    {step : List ℚ → ℕ → Option ℚ} (hstep : Computable₂ step)
    (hdom : ∀ p n, ∃ k, (step ((List.range k).map p) n).isSome)
    (hspec : ∀ p n k r, step ((List.range k).map p) n = some r → r = F p n) :
    ∃ M : TauCeti.Oracle.Single.Code, ∀ (p : ℕ → ℚ) (n : ℕ),
      Encodable.encode (F p n) ∈ M.eval (Computability.encodeRatOracle p) n := by
  obtain ⟨cpref, hcpref⟩ := exists_code_ratPrefix
  have hstepU : Computable fun z : ℕ ↦ step (decRatList z.unpair.2) z.unpair.1 :=
    hstep.comp (computable_decRatList.comp (Computable.snd.comp Computable.unpair))
      (Computable.fst.comp Computable.unpair)
  obtain ⟨ctest, hctest⟩ := exists_code_of_computable
    (Computable.cond (Primrec.option_isSome.to_comp.comp hstepU)
      (Computable.const (0 : ℕ)) (Computable.const 1))
  obtain ⟨cout, hcout⟩ := exists_code_of_computable (computable_encodeRat_std.comp
    (Computable.option_getD hstepU (Computable.const (0 : ℚ))))
  let idCode : Code := Code.pair Code.left Code.right
  let t : Code := Code.comp ctest (Code.pair Code.left cpref)
  let kSearch : Code := Code.comp (Code.rfind' t) (Code.pair idCode Code.zero)
  refine ⟨Code.comp cout (Code.pair idCode (Code.comp cpref (Code.pair idCode kSearch))),
    fun p n ↦ Part.eq_some_iff.mp ?_⟩
  let O : ℕ →. ℕ := Computability.encodeRatOracle p
  have hid : Code.eval O idCode n = Part.some n := by
    simpa only [Nat.pair_unpair] using
      eval_pair_eq_some (Code.eval_left (O := O) n) (Code.eval_right n)
  have ht : ∀ k : ℕ, Code.eval O t (Nat.pair n k) =
      Part.some (bif (step ((List.range k).map p) n).isSome then 0 else 1) := fun k ↦ by
    have hl : Code.eval O Code.left (Nat.pair n k) = Part.some n := by
      simpa only [Nat.unpair_pair] using Code.eval_left (O := O) (Nat.pair n k)
    refine eval_comp_eq_some (eval_pair_eq_some hl (hcpref p n k)) ?_
    rw [hctest]
    simp only [Nat.unpair_pair, decRatList_encRatList]
  let k₀ := Nat.find (hdom p n)
  have hk₀_spec : (step ((List.range k₀).map p) n).isSome = true := Nat.find_spec (hdom p n)
  have hkSearch : Code.eval O kSearch n = Part.some k₀ := by
    refine eval_comp_eq_some (eval_pair_eq_some hid (Code.eval_zero n)) (Part.eq_some_iff.mpr ?_)
    rw [Code.eval_rfind', Part.mem_map_iff]
    refine ⟨k₀, Nat.mem_rfind.mpr ⟨?_, fun {i} hi ↦ ?_⟩, Nat.add_zero k₀⟩
    · simp [ht k₀, hk₀_spec]
    · have hfalse : (step ((List.range i).map p) n).isSome = false :=
        Bool.eq_false_iff.mpr (Nat.find_min (hdom p n) hi)
      simp [ht i, hfalse]
  have hpref_k₀ := eval_comp_eq_some (eval_pair_eq_some hid hkSearch) (hcpref p n k₀)
  refine eval_comp_eq_some (eval_pair_eq_some hid hpref_k₀) ?_
  rw [hcout]
  simp only [Nat.unpair_pair, decRatList_encRatList]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hk₀_spec
  rw [hr, Option.getD_some, hspec p n k₀ r hr]

private lemma exists_evaln_of_forall_mem {M : Code} {p : ℕ → ℚ} {q : ℕ → ℚ} {n : ℕ}
    (h : ∀ i ≤ n + 1, Encodable.encode (q i) ∈ M.eval (Computability.encodeRatOracle p) i) :
    ∃ k : ℕ, ∀ i ≤ n + 1, ∃ d : Code.Halt,
      Code.evaln (fun z ↦ some (Computability.encodeRatOracle p z)) k M i = some d ∧
      d.output = Encodable.encode (q i) := by
  have hiff : ∀ i y : ℕ, y ∈ M.eval (Computability.encodeRatOracle p) i ↔
      ∃ k d, Code.evaln (fun z ↦ some (Computability.encodeRatOracle p z)) k M i = some d ∧
        d.output = y := fun i y ↦
    Code.mem_eval_iff_exists_evaln
      (O := (Computability.encodeRatOracle p : ℕ →. ℕ))
      (σ := fun z ↦ some (Computability.encodeRatOracle p z)) (fun _ _ ↦ by simp [eq_comm])
  induction n with
  | zero =>
    obtain ⟨k₀, d₀, hk₀, hd₀⟩ := (hiff 0 (Encodable.encode (q 0))).mp (h 0 (by omega))
    obtain ⟨k₁, d₁, hk₁, hd₁⟩ := (hiff 1 (Encodable.encode (q 1))).mp (h 1 (by omega))
    refine ⟨max k₀ k₁, fun i hi ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact ⟨d₀, Code.evaln_mono (le_max_left _ _) hk₀, hd₀⟩
    · exact ⟨d₁, Code.evaln_mono (le_max_right _ _) hk₁, hd₁⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih fun i hi ↦ h i (by omega)
    obtain ⟨kn, dn, hkn, hdn⟩ := (hiff (n + 2) (Encodable.encode (q (n + 2)))).mp (h (n + 2) le_rfl)
    refine ⟨max k kn, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨dn, Code.evaln_mono (le_max_right _ _) hkn, hdn⟩
    · obtain ⟨d, hd, hdo⟩ := hk i (Nat.lt_succ_iff.mp hlt)
      exact ⟨d, Code.evaln_mono (le_max_left _ _) hd, hdo⟩

/-- The computation of Type-2 oracle machine `M : TauCeti.Oracle.Single.Code` on rational oracle
sequence `p : ℕ → ℚ` with tolerance $2^{-n}$ halts with result `r : ℚ` if `p` is an effective
approximation and `M` outputs the first `n + 2` terms `q 0, ..., q (n + 1)` of an effective
approximation `q` with `r = q (n + 1)`. -/
def Type2HaltsWithTol (M : TauCeti.Oracle.Single.Code) (p : ℕ → ℚ) (n : ℕ) (r : ℚ) : Prop :=
  IsEffectiveApprox p ∧
    ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
      (∀ i ≤ n + 1, Encodable.encode (q i) ∈ M.eval (Computability.encodeRatOracle p) i) ∧
      r = q (n + 1)

/-- Definitional equality for `Type2HaltsWithTol`. -/
theorem type2HaltsWithTol_def (M : TauCeti.Oracle.Single.Code) (p : ℕ → ℚ) (n : ℕ) (r : ℚ) :
    Type2HaltsWithTol M p n r =
      (IsEffectiveApprox p ∧
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          (∀ i ≤ n + 1, Encodable.encode (q i) ∈ M.eval (Computability.encodeRatOracle p) i) ∧
          r = q (n + 1)) := by rfl

/-- Unfolding equivalence for `Type2HaltsWithTol`. -/
@[simp, grind =]
theorem type2HaltsWithTol_iff {M : TauCeti.Oracle.Single.Code} {p : ℕ → ℚ} {n : ℕ} {r : ℚ} :
    Type2HaltsWithTol M p n r ↔
      IsEffectiveApprox p ∧
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          (∀ i ≤ n + 1, Encodable.encode (q i) ∈ M.eval (Computability.encodeRatOracle p) i) ∧
          r = q (n + 1) := Iff.rfl

/-- Bounded-fuel characterization of `Type2HaltsWithTol` via
`TauCeti.Oracle.Single.Code.evaln`. -/
theorem type2HaltsWithTol_iff_evaln {M : TauCeti.Oracle.Single.Code} {p : ℕ → ℚ} {n : ℕ} {r : ℚ} :
    Type2HaltsWithTol M p n r ↔
      IsEffectiveApprox p ∧
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          (∃ k : ℕ, ∀ i ≤ n + 1, ∃ d : Code.Halt,
            Code.evaln (fun z ↦ some (Computability.encodeRatOracle p z)) k M i = some d ∧
            d.output = Encodable.encode (q i)) ∧
          r = q (n + 1) := by
  refine and_congr_right fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨exists_evaln_of_forall_mem, fun ⟨k, hk⟩ i hi ↦ ?_⟩
  obtain ⟨d, hd, hout⟩ := hk i hi
  exact (Code.mem_eval_iff_exists_evaln
    (O := (Computability.encodeRatOracle p : ℕ →. ℕ))
    (σ := fun z ↦ some (Computability.encodeRatOracle p z))
    (fun _ _ ↦ by simp [eq_comm])).mpr ⟨k, d, hd, hout⟩

/-- Finite-oracle-prefix bounded-fuel characterization of `Type2HaltsWithTol` using
`TauCeti.Oracle.Single.Code.evaln`. -/
theorem type2HaltsWithTol_iff_evaln_prefix {M : TauCeti.Oracle.Single.Code} {p : ℕ → ℚ}
    {n : ℕ} {r : ℚ} :
    Type2HaltsWithTol M p n r ↔
      IsEffectiveApprox p ∧
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          (∀ i ≤ n + 1, ∃ k : ℕ, ∃ d : Code.Halt,
            Code.evaln (fun z ↦ ((List.range k).map (Computability.encodeRatOracle p))[z]?)
              k M i = some d ∧ d.output = Encodable.encode (q i)) ∧
          r = q (n + 1) := by
  refine and_congr_right fun _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall₂_congr fun i _ ↦ ?_
  exact Code.mem_eval_iff_exists_evaln_range_map

/-- If `Type2HaltsWithTol M p n r`, then `p` is an effective approximation. -/
theorem Type2HaltsWithTol.isEffectiveApprox {M : TauCeti.Oracle.Single.Code} {p : ℕ → ℚ}
    {n : ℕ} {r : ℚ} (h : Type2HaltsWithTol M p n r) : IsEffectiveApprox p := h.1

/-- Determinism of `Type2HaltsWithTol`: the halting rational result `r` is unique. -/
theorem Type2HaltsWithTol.unique {M : TauCeti.Oracle.Single.Code} {p : ℕ → ℚ}
    {n : ℕ} {r₁ r₂ : ℚ} (h₁ : Type2HaltsWithTol M p n r₁) (h₂ : Type2HaltsWithTol M p n r₂) :
    r₁ = r₂ := by
  obtain ⟨-, q₁, -, hq₁, rfl⟩ := h₁
  obtain ⟨-, q₂, -, hq₂, rfl⟩ := h₂
  exact Encodable.encode_injective
    (Part.mem_unique (hq₁ (n + 1) le_rfl) (hq₂ (n + 1) le_rfl))

/-- Positive non-vacuity witness for `Type2HaltsWithTol`. -/
theorem exists_type2HaltsWithTol :
    ∃ (M : TauCeti.Oracle.Single.Code) (p : ℕ → ℚ) (n : ℕ) (r : ℚ), Type2HaltsWithTol M p n r := by
  obtain ⟨M, hM⟩ := exists_code_of_computable (Computable.const (Encodable.encode (0 : ℚ)))
  exact ⟨M, fun _ ↦ 0, 0, 0, isEffectiveApprox_const 0, fun _ ↦ 0, isEffectiveApprox_const 0,
    fun i _ ↦ Part.eq_some_iff.mp (hM _ i), rfl⟩

/-- Negative non-tautology witness for `Type2HaltsWithTol`: an oracle machine returning `0, 2, ...`
violates the effective-approximation step bound. -/
theorem exists_not_type2HaltsWithTol :
    ∃ (M : TauCeti.Oracle.Single.Code) (p : ℕ → ℚ) (n : ℕ) (r : ℚ),
      ¬ Type2HaltsWithTol M p n r := by
  obtain ⟨M, hM⟩ := exists_code_of_computable
    (computable_encodeRat_std.comp (computable_rat_mul.comp (Computable.const (2 : ℚ))
      (computable_rat_ofNat.comp Computable.id)))
  refine ⟨M, fun _ ↦ 0, 0, 2, fun ⟨_, q, hq, hmem, _⟩ ↦ ?_⟩
  have hq0 : q 0 = 0 := by
    have hm0 := hmem 0 (by omega)
    rw [hM, show (2 * ((id 0 : ℕ) : ℚ)) = 0 by norm_num] at hm0
    exact Encodable.encode_injective (Part.mem_some_iff.mp hm0)
  have hq1 : q 1 = 2 := by
    have hm1 := hmem 1 (by omega)
    rw [hM, show (2 * ((id 1 : ℕ) : ℚ)) = 2 by norm_num] at hm1
    exact Encodable.encode_injective (Part.mem_some_iff.mp hm1)
  have hstep := hq 0
  rw [hq0, hq1] at hstep
  norm_num at hstep

/-- Program `M : TauCeti.Oracle.Single.Code` computes `f : ℝ → ℝ` on `X : Set ℝ` in Type 2 if
for every `x ∈ X` and every effective approximation `p` converging to `x`, `M` with oracle
`Computability.encodeRatOracle p` produces an effective approximation `q` converging to `f x`. -/
def Type2ComputesOn (M : TauCeti.Oracle.Single.Code) (f : ℝ → ℝ) (X : Set ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃p : ℕ → ℚ⦄, IsEffectiveApprox p →
    Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x) →
    ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
      Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 (f x)) ∧
      ∀ n : ℕ, Encodable.encode (q n) ∈ M.eval (Computability.encodeRatOracle p) n

/-- Definitional equality for `Type2ComputesOn`. -/
theorem type2ComputesOn_def (M : TauCeti.Oracle.Single.Code) (f : ℝ → ℝ) (X : Set ℝ) :
    Type2ComputesOn M f X =
      (∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃p : ℕ → ℚ⦄, IsEffectiveApprox p →
        Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x) →
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 (f x)) ∧
          ∀ n : ℕ, Encodable.encode (q n) ∈ M.eval (Computability.encodeRatOracle p) n) := by rfl

/-- Unfolding equivalence for `Type2ComputesOn`. -/
@[simp, grind =]
theorem type2ComputesOn_iff {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ} :
    Type2ComputesOn M f X ↔
      ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃p : ℕ → ℚ⦄, IsEffectiveApprox p →
        Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x) →
        ∃ q : ℕ → ℚ, IsEffectiveApprox q ∧
          Filter.Tendsto (fun n ↦ (q n : ℝ)) Filter.atTop (𝓝 (f x)) ∧
          ∀ n : ℕ, Encodable.encode (q n) ∈ M.eval (Computability.encodeRatOracle p) n := Iff.rfl

/-- If `Type2ComputesOn M f X`, `x ∈ X`, and `p` converges to `x`, then any tolerance-$2^{-n}$
halting output `r` of `M` on `p` satisfies `|f x - r| < 2^{-n}`. -/
theorem Type2HaltsWithTol.dist_lt {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    (hM : Type2ComputesOn M f X) {x : ℝ} (hx : x ∈ X) {p : ℕ → ℚ}
    (htend : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x))
    {n : ℕ} {r : ℚ} (hr : Type2HaltsWithTol M p n r) :
    |f x - (r : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨hp, q₁, -, hq₁, rfl⟩ := hr
  obtain ⟨q₂, hq₂eff, hq₂tend, hq₂mem⟩ := hM hx hp htend
  have heq : q₁ (n + 1) = q₂ (n + 1) := Encodable.encode_injective
    (Part.mem_unique (hq₁ (n + 1) le_rfl) (hq₂mem (n + 1)))
  rw [heq]
  exact hq₂eff.abs_sub_succ_lt hq₂tend n

/-- If `Type2ComputesOn M f X` and `p` is an effective approximation converging to `x ∈ X`, then
for every `n : ℕ` there is a rational `r` with `Type2HaltsWithTol M p n r` and
`|f x - r| < 2^{-n}`. -/
theorem Type2ComputesOn.haltsWithTol {M : TauCeti.Oracle.Single.Code} {f : ℝ → ℝ} {X : Set ℝ}
    (hM : Type2ComputesOn M f X) {x : ℝ} (hx : x ∈ X) {p : ℕ → ℚ}
    (hp : IsEffectiveApprox p) (htend : Filter.Tendsto (fun n ↦ (p n : ℝ)) Filter.atTop (𝓝 x))
    (n : ℕ) :
    ∃ r : ℚ, Type2HaltsWithTol M p n r ∧ |f x - (r : ℝ)| < (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨q, hqeff, hqtend, hqmem⟩ := hM hx hp htend
  exact ⟨q (n + 1), ⟨hp, q, hqeff, fun i _ ↦ hqmem i, rfl⟩, hqeff.abs_sub_succ_lt hqtend n⟩

/-- A real function `f : ℝ → ℝ` is Type-2 computable on `X : Set ℝ` if there exists a single-oracle
program `M : TauCeti.Oracle.Single.Code` computing `f` on `X`. -/
def IsType2ComputableOn (f : ℝ → ℝ) (X : Set ℝ) : Prop :=
  ∃ M : TauCeti.Oracle.Single.Code, Type2ComputesOn M f X

/-- Definitional equality for `IsType2ComputableOn`. -/
theorem isType2ComputableOn_def (f : ℝ → ℝ) (X : Set ℝ) :
    IsType2ComputableOn f X = ∃ M : TauCeti.Oracle.Single.Code, Type2ComputesOn M f X := by rfl

/-- Unfolding equivalence for `IsType2ComputableOn`. -/
@[simp, grind =]
theorem isType2ComputableOn_iff {f : ℝ → ℝ} {X : Set ℝ} :
    IsType2ComputableOn f X ↔ ∃ M : TauCeti.Oracle.Single.Code, Type2ComputesOn M f X := Iff.rfl

/-- Exact equivalence between Type-2 computability `IsType2ComputableOn f X` over effective
rational approximations and `Computability.IsOracleComputableOn f X` over dyadic oracles. -/
theorem isType2ComputableOn_iff_isOracleComputableOn {f : ℝ → ℝ} {X : Set ℝ} :
    IsType2ComputableOn f X ↔ Computability.IsOracleComputableOn f X := by
  classical
  rw [Computability.isOracleComputableOn_iff]
  simp only [Computability.computesRealAt_iff, Computability.isDyadicOracle_iff]
  constructor
  · rintro ⟨M, hM⟩
    let dShift : Code := Code.comp Code.oracle (Code.comp Code.succ Code.succ)
    let MShift : Code := codeSubstOracle M dShift
    obtain ⟨cRound, hcRound⟩ := exists_code_of_computable (computable_encodeRat_std.comp
      (computable_roundDyadic.comp
        (computable_decodeRatStd.comp (Computable.snd.comp Computable.unpair))
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const 1))))
    let idCode : Code := Code.pair Code.left Code.right
    refine ⟨Code.comp cRound (Code.pair idCode (Code.comp MShift (Code.comp Code.succ Code.succ))),
      fun x hx φ hφ n ↦ ?_⟩
    let ψ : ℕ → ℚ := fun k ↦ φ (k + 2)
    have hψeff : IsEffectiveApprox ψ := fun k ↦ by
      have h1 : |(φ (k + 2) : ℝ) - x| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ.2 (k + 2)
      have h2 : |(φ (k + 3) : ℝ) - x| < (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ.2 (k + 3)
      have htri := abs_sub_le (φ (k + 2) : ℝ) x (φ (k + 3) : ℝ)
      rw [abs_sub_comm x (φ (k + 3) : ℝ)] at htri
      have hp1 : (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (-((k : ℤ) + 3)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
          (2 : ℝ) ^ (-((k : ℤ) + 1)) + (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double k]; ring
      linarith
    have hψtend : Filter.Tendsto (fun k ↦ (ψ k : ℝ)) Filter.atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hφ.2 (k + 2)).trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
    obtain ⟨q, hqeff, hqtend, hqmem⟩ := hM hx hψeff hψtend
    let r : ℚ := roundDyadic (q (n + 2)) (n + 1)
    refine ⟨r, Computability.isDyadicRat_dyadicRat _ _, ?_, ?_⟩
    · have hdShift : Code.eval (Computability.encodeRatOracle φ : ℕ →. ℕ) dShift =
          (Computability.encodeRatOracle ψ : ℕ →. ℕ) := funext fun k ↦ by
        exact eval_comp_eq_some (eval_comp_eq_some (Code.eval_succ k) (Code.eval_succ (k + 1)))
          (by simp [ψ])
      have hMShift : Encodable.encode (q (n + 2)) ∈
          Code.eval (Computability.encodeRatOracle φ : ℕ →. ℕ)
            (Code.comp MShift (Code.comp Code.succ Code.succ)) n := by
        rw [mem_eval_comp_of_eq_some
          (eval_comp_eq_some (Code.eval_succ n) (Code.eval_succ (n + 1))),
          eval_codeSubstOracle, hdShift]
        exact hqmem (n + 2)
      have hid : Code.eval (Computability.encodeRatOracle φ : ℕ →. ℕ) idCode n = Part.some n := by
        simpa only [Nat.pair_unpair] using
          eval_pair_eq_some
            (Code.eval_left (O := (Computability.encodeRatOracle φ : ℕ →. ℕ)) n)
            (Code.eval_right n)
      have hpair := eval_pair_eq_some hid (Part.eq_some_iff.mpr hMShift)
      exact Part.eq_some_iff.mp (eval_comp_eq_some hpair (by
        rw [hcRound]; simp [Nat.unpair_pair, r]))
    · have h1 := abs_roundDyadic_sub_le (q (n + 2)) (n + 1)
      have h2 : |(q (n + 2) : ℝ) - f x| < (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [abs_sub_comm]
        have h := hqeff.abs_sub_succ_lt hqtend (n + 1)
        have hexp : -(((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by omega
        rwa [hexp] at h
      have htri := abs_sub_le (r : ℝ) (q (n + 2) : ℝ) (f x)
      have hp1 : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) =
          (2 : ℝ) ^ (-((n : ℤ) + 1)) + (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double n]; ring
      linarith
  · rintro ⟨c, hc⟩
    obtain ⟨cRoundO, hcRoundO⟩ := exists_code_of_computable (computable_encodeRat_std.comp
      (computable_roundDyadic.comp
        (computable_decodeRatStd.comp (Computable.snd.comp Computable.unpair))
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const 2))))
    let idCode : Code := Code.pair Code.left Code.right
    let dDyadic : Code := Code.comp cRoundO (Code.pair idCode
      (Code.comp Code.oracle (Code.comp Code.succ (Code.comp Code.succ Code.succ))))
    refine ⟨Code.comp (codeSubstOracle c dDyadic) (Code.comp Code.succ Code.succ),
      fun x hx p hpeff hptend ↦ ?_⟩
    let φ : ℕ → ℚ := fun k ↦ roundDyadic (p (k + 3)) (k + 2)
    have hφ : (∀ k : ℕ, Computability.IsDyadicRat (φ k)) ∧
        ∀ k : ℕ, |(φ k : ℝ) - x| < (2 : ℝ) ^ (-(k : ℤ)) :=
      ⟨fun _ ↦ Computability.isDyadicRat_dyadicRat _ _, fun k ↦ by
        have h1 := abs_roundDyadic_sub_le (p (k + 3)) (k + 2)
        have h2 : |(p (k + 3) : ℝ) - x| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
          rw [abs_sub_comm]
          have h := hpeff.abs_sub_succ_lt hptend (k + 2)
          have hexp : -(((k + 2 : ℕ) : ℤ)) = -((k : ℤ) + 2) := by omega
          rwa [hexp] at h
        have htri := abs_sub_le (φ k : ℝ) (p (k + 3) : ℝ) x
        have hp1 : (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hp2 : (2 : ℝ) ^ (-((k : ℤ) + 2)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
          zpow_lt_zpow_right₀ (by norm_num) (by omega)
        have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
            (2 : ℝ) ^ (-((k : ℤ) + 1)) + (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
          rw [two_zpow_neg_eq_double k]; ring
        linarith⟩
    choose q hqdy hqmem hqlt using fun n : ℕ ↦ hc x hx hφ (n + 2)
    refine ⟨q, fun n ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun n ↦ ?_⟩
    · have h1 : |(q n : ℝ) - f x| < (2 : ℝ) ^ (-((n : ℤ) + 2)) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hqlt n
      have h2 : |(q (n + 1) : ℝ) - f x| < (2 : ℝ) ^ (-((n : ℤ) + 3)) := by
        have h := hqlt (n + 1)
        have hexp : -(((n + 1 + 2 : ℕ) : ℤ)) = -((n : ℤ) + 3) := by omega
        rwa [hexp] at h
      have htri := abs_sub_le (q n : ℝ) (f x) (q (n + 1) : ℝ)
      rw [abs_sub_comm (f x) (q (n + 1) : ℝ)] at htri
      have hp1 : (2 : ℝ) ^ (-((n : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (-((n : ℤ) + 3)) < (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) =
          (2 : ℝ) ^ (-((n : ℤ) + 1)) + (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [two_zpow_neg_eq_double n]; ring
      linarith
    · obtain ⟨N, hN⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hε)).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hqlt n).trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans_lt hN)
    · have hdDyadic : Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) dDyadic =
          (Computability.encodeRatOracle φ : ℕ →. ℕ) := funext fun k ↦ by
        have hid : Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ) idCode k = Part.some k := by
          simpa only [Nat.pair_unpair] using
            eval_pair_eq_some
              (Code.eval_left (O := (Computability.encodeRatOracle p : ℕ →. ℕ)) k)
              (Code.eval_right k)
        have horc : Code.eval (Computability.encodeRatOracle p : ℕ →. ℕ)
            (Code.comp Code.oracle (Code.comp Code.succ (Code.comp Code.succ Code.succ))) k =
            Part.some (Encodable.encode (p (k + 3))) :=
          eval_comp_eq_some
            (eval_comp_eq_some (eval_comp_eq_some (Code.eval_succ k) (Code.eval_succ (k + 1)))
              (Code.eval_succ (k + 2))) (by simp)
        refine eval_comp_eq_some (eval_pair_eq_some hid horc) ?_
        rw [hcRoundO]; simp [Nat.unpair_pair, φ]
      rw [mem_eval_comp_of_eq_some (eval_comp_eq_some (Code.eval_succ n) (Code.eval_succ (n + 1))),
        eval_codeSubstOracle, hdDyadic]
      exact hqmem n

/-- Weihrauch's continuity theorem: every Type-2 computable function on `X` is continuous on
`X`. -/
theorem IsType2ComputableOn.continuousOn {f : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X) :
    ContinuousOn f X :=
  (isType2ComputableOn_iff_isOracleComputableOn.mp hf).continuousOn

/-- Every Type-2 computable function on an open interval `(a, b)` is continuous on `(a, b)`. -/
theorem IsType2ComputableOn.continuousOn_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsType2ComputableOn f (Set.Ioo a b)) : ContinuousOn f (Set.Ioo a b) :=
  hf.continuousOn

/-- Type-2 computability is antitone in the domain `X`. -/
theorem IsType2ComputableOn.mono {f : ℝ → ℝ} {X Y : Set ℝ} (hf : IsType2ComputableOn f X)
    (hYX : Y ⊆ X) : IsType2ComputableOn f Y :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    ((isType2ComputableOn_iff_isOracleComputableOn.mp hf).mono hYX)

/-- Type-2 computability is preserved under extensional equality on `X`. -/
theorem IsType2ComputableOn.congr {f g : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X)
    (hfg : Set.EqOn f g X) : IsType2ComputableOn g X := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun x hx p hp htend ↦ by rw [← hfg hx]; exact hM hx hp htend⟩

/-- Constant functions with oracle-computable value are Type-2 computable on any `X : Set ℝ`. -/
theorem isType2ComputableOn_const {c : ℝ} (hc : Computability.IsOracleComputableReal c)
    (X : Set ℝ) : IsType2ComputableOn (fun _ ↦ c) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr (Computability.isOracleComputableOn_const hc X)

/-- Constant functions with computable real value are Type-2 computable on any `X : Set ℝ`. -/
theorem isType2ComputableOn_const_of_isComputableReal {c : ℝ} (hc : IsComputableReal c)
    (X : Set ℝ) : IsType2ComputableOn (fun _ ↦ c) X :=
  isType2ComputableOn_const (isComputableReal_iff_isOracleComputableReal.mp hc) X

/-- Rational constant functions are Type-2 computable on any `X : Set ℝ`. -/
theorem isType2ComputableOn_rat (q : ℚ) (X : Set ℝ) : IsType2ComputableOn (fun _ ↦ (q : ℝ)) X :=
  isType2ComputableOn_const (Computability.isOracleComputableReal_rat q) X

/-- The identity function is Type-2 computable on any `X : Set ℝ`. -/
theorem isType2ComputableOn_id (X : Set ℝ) : IsType2ComputableOn id X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr (Computability.isOracleComputableOn_id X)

/-- Type-2 computable functions on `X` are closed under negation. -/
theorem IsType2ComputableOn.neg {f : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X) :
    IsType2ComputableOn (fun x ↦ -f x) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    (isType2ComputableOn_iff_isOracleComputableOn.mp hf).neg

/-- Type-2 computable functions on `X` are closed under absolute value. -/
theorem IsType2ComputableOn.abs {f : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X) :
    IsType2ComputableOn (fun x ↦ |f x|) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    (isType2ComputableOn_iff_isOracleComputableOn.mp hf).abs

/-- Type-2 computable functions on `X` are closed under addition. -/
theorem IsType2ComputableOn.add {f g : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X)
    (hg : IsType2ComputableOn g X) : IsType2ComputableOn (fun x ↦ f x + g x) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    ((isType2ComputableOn_iff_isOracleComputableOn.mp hf).add
      (isType2ComputableOn_iff_isOracleComputableOn.mp hg))

/-- Type-2 computable functions on `X` are closed under subtraction. -/
theorem IsType2ComputableOn.sub {f g : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X)
    (hg : IsType2ComputableOn g X) : IsType2ComputableOn (fun x ↦ f x - g x) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    ((isType2ComputableOn_iff_isOracleComputableOn.mp hf).sub
      (isType2ComputableOn_iff_isOracleComputableOn.mp hg))

/-- Type-2 computable functions on `X` are closed under multiplication. -/
theorem IsType2ComputableOn.mul {f g : ℝ → ℝ} {X : Set ℝ} (hf : IsType2ComputableOn f X)
    (hg : IsType2ComputableOn g X) : IsType2ComputableOn (fun x ↦ f x * g x) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    ((isType2ComputableOn_iff_isOracleComputableOn.mp hf).mul
      (isType2ComputableOn_iff_isOracleComputableOn.mp hg))

/-- Type-2 computable functions are closed under composition along `Set.MapsTo f X Y`. -/
theorem IsType2ComputableOn.comp {f g : ℝ → ℝ} {X Y : Set ℝ} (hg : IsType2ComputableOn g Y)
    (hf : IsType2ComputableOn f X) (hXY : Set.MapsTo f X Y) :
    IsType2ComputableOn (g ∘ f) X :=
  isType2ComputableOn_iff_isOracleComputableOn.mpr
    ((isType2ComputableOn_iff_isOracleComputableOn.mp hg).comp
      (isType2ComputableOn_iff_isOracleComputableOn.mp hf) hXY)

/-- Positive non-vacuity witness for `IsType2ComputableOn`. -/
theorem exists_isType2ComputableOn : ∃ (f : ℝ → ℝ) (X : Set ℝ), IsType2ComputableOn f X :=
  ⟨id, Set.univ, isType2ComputableOn_id Set.univ⟩

/-- Negative non-tautology witness for `IsType2ComputableOn`. -/
theorem exists_not_isType2ComputableOn :
    ∃ (f : ℝ → ℝ) (X : Set ℝ), X.Nonempty ∧ ¬ IsType2ComputableOn f X := by
  obtain ⟨f, X, hX, hf⟩ := Computability.exists_not_isOracleComputableOn
  exact ⟨f, X, hX, fun h ↦ hf (isType2ComputableOn_iff_isOracleComputableOn.mp h)⟩

end Type2Machines

/-! ### Section 1.4: Real Solovay reducibility and computable Lipschitz reducibilities -/

section Section14Defs

/-- A function `f : ℝ → ℝ` is an $\mathbb{R}$-translation function from $\beta$ to $\alpha$ if it
is Type-2 computable on $[0, \beta)$, maps $[0, \beta)$ into $[0, \alpha)$, and satisfies
$\lim_{x \nearrow \beta} f(x) = \alpha$. -/
def IsRTranslationFun (f : ℝ → ℝ) (β α : ℝ) : Prop :=
  IsType2ComputableOn f (Set.Ico 0 β) ∧
    Set.MapsTo f (Set.Ico 0 β) (Set.Ico 0 α) ∧
    Filter.Tendsto f (𝓝[<] β) (𝓝 α)

/-- Definitional equality for `IsRTranslationFun`. -/
theorem isRTranslationFun_def (f : ℝ → ℝ) (β α : ℝ) :
    IsRTranslationFun f β α =
      (IsType2ComputableOn f (Set.Ico 0 β) ∧
        Set.MapsTo f (Set.Ico 0 β) (Set.Ico 0 α) ∧
        Filter.Tendsto f (𝓝[<] β) (𝓝 α)) := by rfl

/-- Unfolding equivalence for `IsRTranslationFun`. -/
@[simp, grind =]
theorem isRTranslationFun_iff {f : ℝ → ℝ} {β α : ℝ} :
    IsRTranslationFun f β α ↔
      IsType2ComputableOn f (Set.Ico 0 β) ∧
        Set.MapsTo f (Set.Ico 0 β) (Set.Ico 0 α) ∧
        Filter.Tendsto f (𝓝[<] β) (𝓝 α) := Iff.rfl

/-- An $\mathbb{R}$-translation function is Type-2 computable on $[0, \beta)$. -/
theorem IsRTranslationFun.computableOn {f : ℝ → ℝ} {β α : ℝ} (hf : IsRTranslationFun f β α) :
    IsType2ComputableOn f (Set.Ico 0 β) := hf.1

/-- An $\mathbb{R}$-translation function maps $[0, \beta)$ into $[0, \alpha)$. -/
theorem IsRTranslationFun.mapsTo {f : ℝ → ℝ} {β α : ℝ} (hf : IsRTranslationFun f β α) :
    Set.MapsTo f (Set.Ico 0 β) (Set.Ico 0 α) := hf.2.1

/-- An $\mathbb{R}$-translation function satisfies $\lim_{x \nearrow \beta} f(x) = \alpha$. -/
theorem IsRTranslationFun.tendsto {f : ℝ → ℝ} {β α : ℝ} (hf : IsRTranslationFun f β α) :
    Filter.Tendsto f (𝓝[<] β) (𝓝 α) := hf.2.2

/-- A real $\alpha$ is real Solovay reducible to $\beta$
($\alpha \le_{\mathrm{S}}^{\mathbb{R}} \beta$) if there exists a Lipschitz continuous
$\mathbb{R}$-translation function from $\beta$ to $\alpha$. -/
def RealSolovayReducible (α β : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsRTranslationFun f β α

/-- Definitional equality for `RealSolovayReducible`. -/
theorem realSolovayReducible_def (α β : ℝ) :
    RealSolovayReducible α β =
      (∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsRTranslationFun f β α) := by rfl

/-- Unfolding equivalence for `RealSolovayReducible`. -/
@[simp, grind =]
theorem realSolovayReducible_iff {α β : ℝ} :
    RealSolovayReducible α β ↔
      ∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsRTranslationFun f β α := Iff.rfl

/-- Reflexivity of `RealSolovayReducible`. -/
theorem realSolovayReducible_refl (α : ℝ) : RealSolovayReducible α α :=
  ⟨id, ⟨1, LipschitzWith.id⟩, isType2ComputableOn_id _, Set.mapsTo_id _,
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id⟩

/-- Positive non-vacuity witness for `RealSolovayReducible`. -/
theorem exists_realSolovayReducible : ∃ α β : ℝ, RealSolovayReducible α β :=
  ⟨1 / 2, 1 / 2, realSolovayReducible_refl (1 / 2)⟩

/-- Negative non-tautology witness for `RealSolovayReducible`: `0` is not real Solovay
reducible to `1` since `[0, 1)` is nonempty while `[0, 0)` is empty. -/
theorem exists_not_realSolovayReducible : ∃ α β : ℝ, ¬ RealSolovayReducible α β := by
  refine ⟨0, 1, fun ⟨f, _, hf⟩ ↦ ?_⟩
  have hmem := hf.mapsTo ⟨le_rfl, zero_lt_one⟩
  simp at hmem

/-- A function `f : ℝ → ℝ` is a weakly $\mathbb{R}$-translation function from $\beta$ to $\alpha$
if it is Type-2 computable on $[0, \beta)$ and satisfies $\lim_{x \nearrow \beta} f(x) = \alpha$. -/
def IsWeakRTranslationFun (f : ℝ → ℝ) (β α : ℝ) : Prop :=
  IsType2ComputableOn f (Set.Ico 0 β) ∧ Filter.Tendsto f (𝓝[<] β) (𝓝 α)

/-- Definitional equality for `IsWeakRTranslationFun`. -/
theorem isWeakRTranslationFun_def (f : ℝ → ℝ) (β α : ℝ) :
    IsWeakRTranslationFun f β α =
      (IsType2ComputableOn f (Set.Ico 0 β) ∧ Filter.Tendsto f (𝓝[<] β) (𝓝 α)) := by rfl

/-- Unfolding equivalence for `IsWeakRTranslationFun`. -/
@[simp, grind =]
theorem isWeakRTranslationFun_iff {f : ℝ → ℝ} {β α : ℝ} :
    IsWeakRTranslationFun f β α ↔
      IsType2ComputableOn f (Set.Ico 0 β) ∧ Filter.Tendsto f (𝓝[<] β) (𝓝 α) := Iff.rfl

/-- Every $\mathbb{R}$-translation function is a weakly $\mathbb{R}$-translation function. -/
theorem IsRTranslationFun.to_weak {f : ℝ → ℝ} {β α : ℝ} (hf : IsRTranslationFun f β α) :
    IsWeakRTranslationFun f β α := ⟨hf.1, hf.2.2⟩

/-- A real $\alpha$ is computably Lipschitz reducible to $\beta$ on a c.e. open interval
($\alpha \le_{\mathrm{cL}}^{\mathrm{open}} \beta$) if there exists a Lipschitz continuous weakly
$\mathbb{R}$-translation function from $\beta$ to $\alpha$. -/
def ComputablyLipschitzOpen (α β : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsWeakRTranslationFun f β α

/-- Definitional equality for `ComputablyLipschitzOpen`. -/
theorem computablyLipschitzOpen_def (α β : ℝ) :
    ComputablyLipschitzOpen α β =
      (∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsWeakRTranslationFun f β α) := by rfl

/-- Unfolding equivalence for `ComputablyLipschitzOpen`. -/
@[simp, grind =]
theorem computablyLipschitzOpen_iff {α β : ℝ} :
    ComputablyLipschitzOpen α β ↔
      ∃ f : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K f) ∧ IsWeakRTranslationFun f β α := Iff.rfl

/-- Reflexivity of `ComputablyLipschitzOpen`. -/
theorem computablyLipschitzOpen_refl (α : ℝ) : ComputablyLipschitzOpen α α :=
  ⟨id, ⟨1, LipschitzWith.id⟩, isType2ComputableOn_id _,
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id⟩

/-- Real Solovay reducibility implies computable Lipschitz reducibility on a c.e. open
interval: $\alpha \le_{\mathrm{S}}^{\mathbb{R}} \beta \implies
\alpha \le_{\mathrm{cL}}^{\mathrm{open}} \beta$. -/
theorem RealSolovayReducible.to_computablyLipschitzOpen {α β : ℝ}
    (h : RealSolovayReducible α β) : ComputablyLipschitzOpen α β := by
  obtain ⟨f, hlip, hf⟩ := h
  exact ⟨f, hlip, hf.to_weak⟩

/-- A real $\alpha$ is computably Lipschitz reducible to $\beta$ locally
($\alpha \le_{\mathrm{cL}}^{\mathrm{loc}} \beta$) if there exists a real $b > \beta$ and a
Lipschitz continuous function $f : \mathbb{R} \to \mathbb{R}$ that is Type-2 computable on
$[0, b]$ and satisfies $f(\beta) = \alpha$. -/
def ComputablyLipschitzLocal (α β : ℝ) : Prop :=
  ∃ b > β, ∃ f : ℝ → ℝ,
    (∃ K : NNReal, LipschitzWith K f) ∧ IsType2ComputableOn f (Set.Icc 0 b) ∧ f β = α

/-- Definitional equality for `ComputablyLipschitzLocal`. -/
theorem computablyLipschitzLocal_def (α β : ℝ) :
    ComputablyLipschitzLocal α β =
      (∃ b > β, ∃ f : ℝ → ℝ,
        (∃ K : NNReal, LipschitzWith K f) ∧ IsType2ComputableOn f (Set.Icc 0 b) ∧ f β = α) := by
  rfl

/-- Unfolding equivalence for `ComputablyLipschitzLocal`. -/
@[simp, grind =]
theorem computablyLipschitzLocal_iff {α β : ℝ} :
    ComputablyLipschitzLocal α β ↔
      ∃ b > β, ∃ f : ℝ → ℝ,
        (∃ K : NNReal, LipschitzWith K f) ∧ IsType2ComputableOn f (Set.Icc 0 b) ∧ f β = α :=
  Iff.rfl

/-- Reflexivity of `ComputablyLipschitzLocal`. -/
theorem computablyLipschitzLocal_refl (α : ℝ) : ComputablyLipschitzLocal α α :=
  ⟨α + 1, lt_add_one α, id, ⟨1, LipschitzWith.id⟩, isType2ComputableOn_id _, rfl⟩

/-- Local computable Lipschitz reducibility implies computable Lipschitz reducibility on a c.e. open
interval: $\alpha \le_{\mathrm{cL}}^{\mathrm{loc}} \beta \implies
\alpha \le_{\mathrm{cL}}^{\mathrm{open}} \beta$. -/
theorem ComputablyLipschitzLocal.to_computablyLipschitzOpen {α β : ℝ}
    (h : ComputablyLipschitzLocal α β) : ComputablyLipschitzOpen α β := by
  obtain ⟨b, hb, f, ⟨K, hlip⟩, hfcomp, hfβ⟩ := h
  refine ⟨f, ⟨K, hlip⟩,
    hfcomp.mono (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right hb.le)), ?_⟩
  rw [← hfβ]
  exact Filter.Tendsto.mono_left hlip.continuous.continuousAt nhdsWithin_le_nhds

/-- For $\beta \ge 0$, local computable Lipschitz reducibility
$\alpha \le_{\mathrm{cL}}^{\mathrm{loc}} \beta$ is equivalent to the existence of $b > \beta$
and $f : \mathbb{R} \to \mathbb{R}$ that is Lipschitz continuous on $[0, b]$, Type-2 computable on
$[0, b]$, and satisfies $f(\beta) = \alpha$, obtained by clamping outside $[0, b]$. -/
theorem computablyLipschitzLocal_iff_on_Icc {α β : ℝ} (hβ : 0 ≤ β) :
    ComputablyLipschitzLocal α β ↔
      ∃ b > β, ∃ f : ℝ → ℝ,
        (∃ K : NNReal, LipschitzOnWith K f (Set.Icc 0 b)) ∧
          IsType2ComputableOn f (Set.Icc 0 b) ∧ f β = α := by
  constructor
  · rintro ⟨b, hb, f, ⟨K, hlip⟩, hfcomp, hfβ⟩
    exact ⟨b, hb, f, ⟨K, hlip.lipschitzOnWith⟩, hfcomp, hfβ⟩
  · rintro ⟨b, hb, f, ⟨K, hlip⟩, hfcomp, hfβ⟩
    have hb0 : 0 ≤ b := hβ.trans hb.le
    let clamp : ℝ → ℝ := fun x ↦ max 0 (min x b)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc 0 b := fun x ↦
      ⟨le_max_left 0 (min x b), max_le hb0 (min_le_right x b)⟩
    have hclamp_eq : ∀ {x : ℝ}, x ∈ Set.Icc 0 b → clamp x = x := fun {x} hx ↦ by
      simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
    have hclamp_lip : ∀ x y : ℝ, |clamp x - clamp y| ≤ |x - y| := fun x y ↦ by
      dsimp only [clamp]
      rw [max_comm 0 (min x b), max_comm 0 (min y b)]
      refine (abs_max_sub_max_le_abs (min x b) (min y b) 0).trans ?_
      rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_le]
        constructor <;> linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]
      · rw [min_eq_right hx, min_eq_left hy, abs_le]
        constructor <;> linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]
      · simp [min_eq_right hx, min_eq_right hy]
    refine ⟨b, hb, fun x ↦ f (clamp x), ⟨K, ?_⟩, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have h1 := hlip.dist_le_mul _ (hclamp_mem x) _ (hclamp_mem y)
      rw [Real.dist_eq, Real.dist_eq] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left (hclamp_lip x y) K.coe_nonneg)
    · exact hfcomp.congr fun x hx ↦ (congrArg f (hclamp_eq hx)).symm
    · dsimp only
      rw [hclamp_eq ⟨hβ, hb.le⟩, hfβ]

/-- Positive non-vacuity witness for `ComputablyLipschitzLocal`. -/
theorem exists_computablyLipschitzLocal : ∃ α β : ℝ, ComputablyLipschitzLocal α β :=
  ⟨0, 0, computablyLipschitzLocal_refl 0⟩

/-- Positive non-vacuity witness for `ComputablyLipschitzOpen`. -/
theorem exists_computablyLipschitzOpen : ∃ α β : ℝ, ComputablyLipschitzOpen α β :=
  ⟨0, 0, computablyLipschitzOpen_refl 0⟩

/-- Negative non-tautology witness for `ComputablyLipschitzOpen`: a non-computable real is not
computably Lipschitz reducible on a c.e. open interval to `1`. -/
theorem exists_not_computablyLipschitzOpen : ∃ α β : ℝ, ¬ ComputablyLipschitzOpen α β := by
  obtain ⟨α, hα⟩ := Computability.exists_not_isOracleComputableReal
  refine ⟨α, 1, fun ⟨f, ⟨K, hlip⟩, hfcomp, hftend⟩ ↦ hα ?_⟩
  rw [Computability.isOracleComputableReal_iff]
  have hf1 : f 1 = α := tendsto_nhds_unique
    (Filter.Tendsto.mono_left hlip.continuous.continuousAt nhdsWithin_le_nhds) hftend
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K : ℝ) one_lt_two
  have hm_le : (K : ℝ) ≤ (2 : ℝ) ^ m := hm.le
  obtain ⟨c, hc⟩ := Computability.isOracleComputableOn_iff.mp
    (isType2ComputableOn_iff_isOracleComputableOn.mp hfcomp)
  simp only [Computability.computesRealAt_iff, Computability.isDyadicOracle_iff] at hc
  let p : ℕ → ℚ := fun k ↦ 1 - (2 : ℚ) ^ (-((k + m + 3 : ℕ) : ℤ))
  have hp_comp : Computable p := computable_rat_sub.comp (Computable.const 1)
    (computable_rat_zpow.comp (Computable.const 2)
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.id (Computable.const m))
          (Computable.const 3)))))
  have hp_dy : ∀ k : ℕ, Computability.IsDyadicRat (p k) := fun k ↦
    Computability.isDyadicRat_one.sub (Computability.isDyadicRat_two_zpow _)
  have hp_mem : ∀ k : ℕ, (p k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) := by positivity
    have hle1 : (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    push_cast [p] at hpos hle1 ⊢
    exact ⟨by linarith, by linarith⟩
  let ev : ℕ → ℕ → Option Code.Halt := fun k s ↦
    Code.evaln (fun z ↦ ((List.range s).map (fun _ ↦ Encodable.encode (p k)))[z]?) s c (k + 2)
  have hev_comp : Computable₂ ev := by
    have horc : Computable fun ks : ℕ × ℕ ↦
        (List.range ks.2).map (fun _ ↦ Encodable.encode (p ks.1)) :=
      Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
        (computable_encodeRat_std.comp (hp_comp.comp (Computable.fst.comp Computable.fst)))
    have hargs : Computable fun ks : ℕ × ℕ ↦
        ((List.range ks.2).map (fun _ ↦ Encodable.encode (p ks.1)), ks.2, c, ks.1 + 2) :=
      horc.pair (Computable.snd.pair ((Computable.const c).pair
        (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 2))))
    exact (Code.primrec_evaln_list.to_comp.comp hargs).to₂
  have hex : ∀ k : ℕ, ∃ s : ℕ, (ev k s).isSome := fun k ↦ by
    have hφ : (∀ _ : ℕ, Computability.IsDyadicRat (p k)) ∧
        ∀ j : ℕ, |(p k : ℝ) - (p k : ℝ)| < (2 : ℝ) ^ (-(j : ℤ)) :=
      ⟨fun _ ↦ hp_dy k, fun _ ↦ by simp only [sub_self, abs_zero]; positivity⟩
    obtain ⟨r, -, hrmem, -⟩ := hc (p k : ℝ) (hp_mem k) hφ (k + 2)
    obtain ⟨s, d, hsd, -⟩ := Code.mem_eval_iff_exists_evaln_range_map.mp hrmem
    have hsd' : ev k s = some d := by
      simpa only [ev, List.getElem?_map, Computability.encodeRatOracle_def] using hsd
    exact ⟨s, by simp [hsd']⟩
  let sFun : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hsFun_comp : Computable sFun :=
    Computable.find (ComputablePred.computable_iff.mpr
      ⟨_, Primrec.option_isSome.to_comp.comp (hev_comp.comp Computable.fst Computable.snd),
        funext fun _ ↦ propext (by simp)⟩) hex
  let g : ℕ → ℚ := fun k ↦ decodeRatStd ((ev k (sFun k)).getD ⟨0, 0⟩).output
  have hg_comp : Computable g := computable_decodeRatStd.comp
    (Code.Halt.primrec_output.to_comp.comp (Primrec.option_getD.to_comp.comp
      (hev_comp.comp Computable.id hsFun_comp) (Computable.const (⟨0, 0⟩ : Code.Halt))))
  have hg_spec : ∀ k : ℕ, Computability.IsDyadicRat (g k) ∧
      |(g k : ℝ) - f (p k : ℝ)| < (2 : ℝ) ^ (-((k : ℤ) + 2)) := fun k ↦ by
    have hφ : (∀ _ : ℕ, Computability.IsDyadicRat (p k)) ∧
        ∀ j : ℕ, |(p k : ℝ) - (p k : ℝ)| < (2 : ℝ) ^ (-(j : ℤ)) :=
      ⟨fun _ ↦ hp_dy k, fun _ ↦ by simp only [sub_self, abs_zero]; positivity⟩
    obtain ⟨r, hrdy, hrmem, hrlt⟩ := hc (p k : ℝ) (hp_mem k) hφ (k + 2)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hex k))
    have hd_evaln :
        Code.evaln (fun z ↦ some (Encodable.encode (p k))) (sFun k) c (k + 2) = some d := by
      simpa only [ev, sFun, Code.evaln_range_map] using hd
    have hd_mem : d.output ∈ c.eval (Computability.encodeRatOracle (fun _ ↦ p k)) (k + 2) :=
      Code.evaln_sound hd_evaln fun _ _ _ hy ↦ by simp only [Option.some.injEq] at hy; simp [hy]
    have hg_eq : g k = r := by
      have heq := Part.mem_unique hd_mem hrmem
      simp only [g, sFun, hd, Option.getD_some, heq, decodeRatStd_encode]
    rw [hg_eq]
    exact ⟨hrdy, by simpa only [Nat.cast_add, Nat.cast_ofNat] using hrlt⟩
  refine ⟨g, hg_comp, fun k ↦ (hg_spec k).1, fun k ↦ ?_⟩
  · have h1 := (hg_spec k).2
    have h2 : |f (p k : ℝ) - α| ≤ (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
      rw [← hf1]
      have hdist := (lipschitzWith_iff_dist_le_mul.mp hlip) (p k : ℝ) 1
      rw [Real.dist_eq, Real.dist_eq] at hdist
      have hp1 : |(p k : ℝ) - 1| = (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) := by positivity
        push_cast [p] at hpos ⊢
        rw [show (1 : ℝ) - (2 : ℝ) ^ (-((k : ℤ) + (m : ℤ) + 3)) - 1 =
          -((2 : ℝ) ^ (-((k : ℤ) + (m : ℤ) + 3))) by ring, abs_neg, abs_of_pos hpos]
      rw [hp1] at hdist
      have hmul : (K : ℝ) * (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) ≤
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
      refine hdist.trans (hmul.trans_eq ?_)
      rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]
      congr 1; omega
    have htri := abs_sub_le (g k : ℝ) (f (p k : ℝ)) α
    have hp2 : (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp3 : (2 : ℝ) ^ (-((k : ℤ) + 3)) < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) =
        (2 : ℝ) ^ (-((k : ℤ) + 1)) + (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
      rw [two_zpow_neg_eq_double k]; ring
    linarith

/-- Negative non-tautology witness for `ComputablyLipschitzLocal`. -/
theorem exists_not_computablyLipschitzLocal : ∃ α β : ℝ, ¬ ComputablyLipschitzLocal α β :=
  let ⟨α, β, h⟩ := exists_not_computablyLipschitzOpen
  ⟨α, β, fun hloc ↦ h hloc.to_computablyLipschitzOpen⟩

end Section14Defs

end Papers.arxiv_2410_15563
