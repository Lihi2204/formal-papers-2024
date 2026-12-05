module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Conformal
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2407_00694.MainAlgorithm
public import Papers.arxiv_2407_00694.QuasiPolyTM2
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Section 3.3 Consequences: Quasi-Polynomial Time and Bounded Conformality

Formalization of Section 3.3 (lines 436–464) of Arnaud Mary, *Enumeration of minimal transversals
of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`, 2026-01-30 revision).

## Main declarations

- Corollary 13: `two_pow_le_card_of_shatters`, `two_pow_vcDim_le_card`, `vcDim_lt_log2_add_one`,
  `dualizeQuasiPoly`, `solveTransHypQuasiPoly`, `exists_tm2_solveTransHypQuasiPoly_bound`,
  `computableInTime_solveTransHypQuasiPoly`.
- Proposition 14: `exists_mem_subset_of_mem_kExtension_of_isConformal`,
  `exists_mem_kExtension_not_subset_of_card_lt`.
- Corollary 15: `dualizeLoop2Budgeted_eq_none_of_isConformal`, `dualizeConformalBudgeted`,
  `dualizeConformal`, `dualizeExact_eq_dualizeConformal_of_isConformal`, `solveTransHypConformal`,
  `solveTransHypConformalFull`, `inP_transHyp_conformal_subtype`,
  `dualizeConformal_counterexample_of_card_lt`,
  `not_exists_finTM2_time_bound_conformal_without_numEdges_H`.

## Source correspondence

`vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision), §3.3:
Corollary 13 (lines 436–443), Proposition 14 (`\label{prop:conformal}`, lines 445–457),
and Corollary 15 (`\label{cor:conform}`, lines 459–464).

## Formalization Notes

- Corollary 15 (`\label{cor:conform}`, `vcdim4.tex:460`, `arXiv:2407.00694`) claims runtime
  `O(2^k (n |G|)^{k+1})` without a `|H|` factor, whereas reading `H` requires `Ω(|H|)` steps on
  `pairTransversals m` (`|H| = 2^m`, `|G| = m`); see
  `not_exists_finTM2_time_bound_conformal_without_numEdges_H`.
-/

public section

namespace Papers.arxiv_2407_00694

open scoped Finset
open Computability

section LocalHelpers

private lemma exists_poly_le_mul_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rcases hr with ⟨C₁, d₁, hr⟩; rcases hs with ⟨C₂, d₂, hs⟩
    refine ⟨C₁ + C₂, max d₁ d₂, fun n ↦ ?_⟩
    have h1 := (hr n).trans
      (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)))
    have h2 := (hs n).trans
      (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)))
    rw [Polynomial.eval_add, Nat.add_mul]; omega
  | monomial k c =>
    refine ⟨c, k, fun n ↦ ?_⟩; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

private lemma add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih => have := Nat.one_le_pow (k + 1) 2 (by omega); rw [pow_succ]; omega

private lemma sq_lt_two_pow_add_two (n : ℕ) : n ^ 2 < 2 ^ (n + 2) := by
  rcases n with _ | _ | _ | n <;> first | decide | (
    induction n with
    | zero => decide
    | succ k ih =>
      have hmul : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by rw [pow_two, pow_two]; nlinarith
      have hpow : 2 ^ (k + 4 + 2) = 2 * 2 ^ (k + 3 + 2) := by
        rw [show k + 4 + 2 = (k + 3 + 2) + 1 by omega, pow_succ']
      rw [show k + 1 + 3 = k + 4 by omega, hpow]
      rw [show k + 1 + 1 + 1 = k + 3 by omega] at ih; omega)

private lemma exists_conformal_poly_lt_two_pow (K d : ℕ) :
    ∃ m : ℕ, K * ((2 * m + 1) * (m + 1)) ^ d + 1 < 2 ^ m := by
  let A := K + 3 * d + 2; let B := 2 * d; let r := A + B + 4; let m := 2 ^ r; refine ⟨m, ?_⟩
  have h1m : 1 ≤ m := Nat.one_le_pow r 2 (by omega)
  have hm2 : 2 * m + 1 ≤ 2 ^ (r + 2) := by
    have : 2 ^ (r + 2) = 4 * m := by dsimp only [m]; rw [pow_add]; ring
    omega
  have hm1 : m + 1 ≤ 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 * m := by dsimp only [m]; rw [pow_succ']
    omega
  have hpowd := (Nat.pow_le_pow_left ((Nat.mul_le_mul hm2 hm1).trans_eq
    (by rw [← pow_add, show r + 2 + (r + 1) = 2 * r + 3 by omega])) d).trans_eq
    (by rw [← pow_mul])
  have hmain : K * ((2 * m + 1) * (m + 1)) ^ d + 1 ≤ 2 ^ (K + (2 * r + 3) * d + 1) := by
    have hmul := (Nat.mul_le_mul (Nat.lt_two_pow_self (n := K)).le hpowd).trans_eq
      (pow_add 2 K _).symm
    have := Nat.one_le_pow (K + (2 * r + 3) * d) 2 (by omega); rw [pow_succ]; omega
  have hr : A + B + 2 + 2 = r := rfl
  have hsq : (A + B + 2) ^ 2 < m := by simpa only [m, hr] using sq_lt_two_pow_add_two (A + B + 2)
  have hpoly : B * r + A ≤ (A + B + 2) ^ 2 := by dsimp only [A, B, r]; rw [pow_two]; nlinarith
  have hlin : K + (2 * r + 3) * d + 1 < B * r + A := by dsimp only [A, B]; nlinarith
  exact hmain.trans_lt (Nat.pow_lt_pow_right (by omega) (hlin.trans (hpoly.trans_lt hsq)))

private lemma decodeFinsetBits_edgeRowBits_mem {H : FinHypergraph} {j : ℕ} (hj : j < #H.2) :
    decodeFinsetBits H.1 ((List.range H.1).map fun v ↦ hyperedgeBit H j v) ∈ H.2 := by
  have hj' : j < (sortedHyperedges H.2).length := by rwa [length_sortedHyperedges]
  suffices h : decodeFinsetBits H.1 ((List.range H.1).map fun v ↦ hyperedgeBit H j v) =
      (sortedHyperedges H.2)[j]'hj' from h ▸ mem_sortedHyperedges_iff.mp (List.getElem_mem hj')
  ext v; rw [mem_decodeFinsetBits_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [v.2])]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some, hyperedgeBit_def]
  rw [getD_hyperedgeBits H hj v, decide_eq_true_eq]

private lemma notSubsetAnyEdgeBits_eq_true_iff {H : FinHypergraph} {candBits : List Bool} :
    notSubsetAnyEdgeBits H candBits = true ↔
      ∀ F ∈ H.2, ¬ (decodeFinsetBits H.1 candBits ⊆ F) := by
  rw [notSubsetAnyEdgeBits_def, List.all_eq_true]
  refine ⟨fun h F hF hsub ↦ ?_, fun hall j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedHyperedges_iff.mpr hF)
    have hjc : j < #H.2 := by rwa [← length_sortedHyperedges]
    obtain ⟨v, hvlt, hc⟩ := List.any_eq_true.mp (h j (List.mem_range.mpr hjc))
    rw [List.mem_range] at hvlt; rw [Bool.and_eq_true, Bool.not_eq_true', hyperedgeBit_def,
      getD_hyperedgeBits H hjc ⟨v, hvlt⟩, decide_eq_false_iff_not] at hc
    exact hc.2 (hsub ((mem_decodeFinsetBits_iff (n := H.1) (bs := candBits)
      (i := ⟨v, hvlt⟩)).mpr hc.1))
  · have hjc : j < #H.2 := List.mem_range.mp hj
    have hj' : j < (sortedHyperedges H.2).length := by rwa [length_sortedHyperedges]
    obtain ⟨v, hvE, hvF⟩ := Finset.not_subset.mp
      (hall _ (mem_sortedHyperedges_iff.mp (List.getElem_mem hj')))
    rw [List.any_eq_true]; refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', hyperedgeBit_def,
      getD_hyperedgeBits H hjc v, decide_eq_false_iff_not, ← mem_decodeFinsetBits_iff]
    exact ⟨hvE, hvF⟩

private lemma not_isStrictTuple_one_two (s : ℕ) : ¬ isStrictTuple 1 2 s = true := fun h ↦ by
  rw [isStrictTuple_eq_true_iff] at h
  have h0 := h 0 (by omega); have h1 := tupleDigit_lt s (0 + 1) (by omega : 0 < 1); omega

section PolyComb
variable {α αΓ β : Type} {ea : α → List αΓ} {eb : β → List Unit}
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
end PolyComb

end LocalHelpers

/-! ### Corollary 13: Quasi-Polynomial Bound `(n |G|)^{O(\log |H|)}` -/

section Corollary13

/-- Any finite set family shattering `U` contains at least `2 ^ #U` members. -/
theorem two_pow_le_card_of_shatters {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {U : Finset V} (h : H.Shatters U) : 2 ^ #U ≤ #H :=
  (Finset.shatters_iff_card_trace_eq.mp h) ▸ Finset.card_trace_le_card H U

/-- For any nonempty finite hypergraph `H`, `2 ^ H.vcDim ≤ #H`. -/
theorem two_pow_vcDim_le_card {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.Nonempty) : 2 ^ H.vcDim ≤ #H := by
  obtain ⟨U, hUcard, hU⟩ := Finset.exists_shatters_card_eq_vcDim hH
  exact hUcard ▸ two_pow_le_card_of_shatters hU

/-- Logarithmic VC-dimension upper bound: `H.vcDim < Nat.log 2 #H + 1` for every `H`. -/
theorem vcDim_lt_log2_add_one {V : Type*} [DecidableEq V] (H : Finset (Finset V)) :
    H.vcDim < Nat.log 2 #H + 1 := by
  by_cases hH : H.Nonempty
  · have hlog := (Nat.le_log_iff_pow_le (by omega) (Finset.card_pos.mpr hH).ne').mpr
      (two_pow_vcDim_le_card hH); omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.vcDim_empty]; omega

/-- Quasi-polynomial instantiation of `dualize` at threshold `quasiPolyK I`. -/
def dualizeQuasiPoly (I : TransHypInstance) : Option (List Bool) := dualize (quasiPolyK I) I

/-- Definitional unfolding of `dualizeQuasiPoly`. -/
lemma dualizeQuasiPoly_def (I : TransHypInstance) :
    dualizeQuasiPoly I = dualize (quasiPolyK I) I := by rfl

/-- Exact `"Yes"` characterization of `dualizeQuasiPoly` whenever `H ⊆ G.transversalDual`. -/
theorem dualizeQuasiPoly_eq_none_iff {n : ℕ} {H G : Finset (Finset (Fin n))}
    (hHG : H ⊆ G.transversalDual) :
    dualizeQuasiPoly (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H := by
  rw [dualizeQuasiPoly_def, quasiPolyK_def]
  exact dualize_eq_none_iff hHG (vcDim_lt_log2_add_one H)

/-- Unconditional soundness of `dualizeQuasiPoly`: any witness lies in `G.transversalDual \ H`. -/
theorem dualizeQuasiPoly_eq_some_implies {n : ℕ} {H G : Finset (Finset (Fin n))}
    {E_bits : List Bool} (h : dualizeQuasiPoly (⟨n, H⟩, ⟨n, G⟩) = some E_bits) :
    decodeFinsetBits n E_bits ∈ G.transversalDual \ H := by
  rw [dualizeQuasiPoly_def] at h; exact dualize_eq_some_implies h

/-- Quasi-polynomial `Trans-Hyp` solver at `(quasiPolyK I, quasiPolyB I)`. -/
def solveTransHypQuasiPoly (I : TransHypInstance) : Option (List Bool) :=
  solveTransHypBudgeted (quasiPolyK I) (quasiPolyB I) I

/-- Definitional unfolding of `solveTransHypQuasiPoly`. -/
lemma solveTransHypQuasiPoly_def (I : TransHypInstance) :
    solveTransHypQuasiPoly I = solveTransHypBudgeted (quasiPolyK I) (quasiPolyB I) I := by rfl

/-- Equality between `solveTransHypQuasiPoly I` and `solveTransHyp (quasiPolyK I) I`. -/
theorem solveTransHypQuasiPoly_eq_solveTransHyp (I : TransHypInstance) :
    solveTransHypQuasiPoly I = solveTransHyp (quasiPolyK I) I := by
  rw [solveTransHypQuasiPoly_def, solveTransHyp_def, quasiPolyB_def]

/-- Exact `"Yes"` characterization of `solveTransHypQuasiPoly` on valid instances `I`. -/
theorem solveTransHypQuasiPoly_eq_none_iff {I : TransHypInstance} (hvalid : IsValidTransHyp I) :
    solveTransHypQuasiPoly I = none ↔ IsDualPair I := by
  rw [solveTransHypQuasiPoly_eq_solveTransHyp, quasiPolyK_def]
  exact solveTransHyp_eq_none_iff hvalid (vcDim_lt_log2_add_one I.1.2)

/-- Unconditional soundness of `solveTransHypQuasiPoly` whenever `I.1.1 = I.2.1`. -/
theorem solveTransHypQuasiPoly_eq_some_implies {I : TransHypInstance} {E'_bits : List Bool}
    (hEq : I.1.1 = I.2.1) (h : solveTransHypQuasiPoly I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) := by
  rw [solveTransHypQuasiPoly_eq_solveTransHyp] at h; exact solveTransHyp_eq_some_implies hEq h

/-- **Corollary 13 (`FinTM2` `(n |G|)^{O(\log |H|)}` bound)**: `solveTransHypQuasiPoly` runs in
time `C * ((I.1.1 + 2) * (#I.2.2 + 2)) ^ (D * (Nat.log 2 #I.1.2 + 2))` when `I.1.1 = I.2.1`. -/
theorem exists_tm2_solveTransHypQuasiPoly_bound :
    ∃ M : Turing.TM2ComputableAux
        (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)) (Unit ⊕ Bool),
      ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
        ∀ I : TransHypInstance, I.1.1 = I.2.1 →
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((encodeTransHyp I).map M.inputAlphabet.invFun)
            (some ((encodeOptBits (solveTransHypQuasiPoly I)).map M.outputAlphabet.invFun))
            (C * ((I.1.1 + 2) * (#I.2.2 + 2)) ^ (D * (Nat.log 2 #I.1.2 + 2)))) := by
  obtain ⟨C₀, d₀, hM₁⟩ := M_prep_outputsInTime
  obtain ⟨p, hsolve⟩ := exists_poly_computableInTime_solveTransHypBudgeted
  obtain ⟨M₂, hp⟩ := computableInTime_iff.mp hsolve
  obtain ⟨C₂, d₂, hp_bd⟩ := exists_poly_le_mul_pow p
  obtain ⟨M, hM⟩ := tm2CompOutputsInTime M_prep M₂.toTM2ComputableAux
  let D := max (max d₀ 3) (max d₂ 1); let C := max (C₀ * 3 ^ d₀ + 192 + 14 + C₂ * 8 ^ d₂) 1
  refine ⟨M, C, D, le_max_right _ _, le_trans (by omega) (le_max_right _ _), fun I hEq ↦ ?_⟩
  let L₁ := encodeTransHyp I
  let L₂ := encodeProdList (encodeProdList unaryUnit unaryUnit) encodeTransHyp (quasiPolyArgs I)
  let L₃ := encodeOptBits (solveTransHypQuasiPoly I)
  have hM₂_out : Nonempty (Turing.TM2OutputsInTime M₂.tm (L₂.map M₂.inputAlphabet.invFun)
      (some (L₃.map M₂.outputAlphabet.invFun)) (p.eval L₂.length)) := by
    have hq : solveTransHypBudgeted (quasiPolyArgs I).1.1 (quasiPolyArgs I).1.2
        (quasiPolyArgs I).2 = solveTransHypQuasiPoly I := by
      rw [quasiPolyArgs_def, solveTransHypQuasiPoly_def]
    dsimp only [L₂, L₃]; rw [← hq]; exact ⟨(M₂.outputsFun (quasiPolyArgs I)).mono (hp L₂.length)⟩
  obtain ⟨hcomp⟩ := hM L₁ L₂ L₃ _ _ (hM₁ I) hM₂_out; refine ⟨hcomp.mono ?_⟩
  let Q := (I.1.1 + 2) * (#I.2.2 + 2); let K := Nat.log 2 #I.1.2 + 2
  have hQ2 : 2 ≤ Q := le_trans (by omega)
    (Nat.mul_le_mul (by omega : 2 ≤ I.1.1 + 2) (by omega : 1 ≤ #I.2.2 + 2))
  have hQ_pos : 1 ≤ Q := by omega
  have hQL : 1 ≤ Q ^ K := Nat.one_le_pow K Q hQ_pos
  have hQ_pow : Q ≤ Q ^ K :=
    (pow_one Q).symm.trans_le (Nat.pow_le_pow_right hQ_pos (by omega : 1 ≤ K))
  have hQK1 : #I.1.2 ≤ Q ^ (Nat.log 2 #I.1.2 + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) #I.1.2).le.trans (Nat.pow_le_pow_left hQ2 _)
  have hK_le : K ≤ Q ^ K := (add_two_le_two_pow_succ _).trans
    ((Nat.pow_le_pow_left hQ2 _).trans (Nat.pow_le_pow_right hQ_pos (by omega)))
  have hk_le : quasiPolyK I ≤ Q ^ K := by
    rw [quasiPolyK_def]; exact (by omega : _ ≤ K).trans hK_le
  have hn1 : I.1.1 + 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hm1 : #I.2.2 + 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hB_le : quasiPolyB I ≤ 3 * Q ^ K := by
    rw [quasiPolyB_def]; have hk_bd : quasiPolyK I ≤ K := by rw [quasiPolyK_def]; omega
    have hb1 := (Nat.pow_le_pow_left hn1 _).trans (Nat.pow_le_pow_right hQ_pos hk_bd)
    have hb2 := (Nat.pow_le_pow_left hQ2 _).trans (Nat.pow_le_pow_right hQ_pos hk_bd)
    have hb3 := (Nat.pow_le_pow_left hm1 _).trans (Nat.pow_le_pow_right hQ_pos hk_bd)
    omega
  have hL1_le : L₁.length ≤ 2 * Q ^ K := by
    have hlen1 : L₁.length = (2 * I.1.1 + #I.2.2 * (I.1.1 + 1)) + #I.1.2 * (I.1.1 + 1) := by
      dsimp only [L₁]; rw [length_encodeTransHyp]; nlinarith
    have hfst : 2 * I.1.1 + #I.2.2 * (I.1.1 + 1) ≤ Q := by dsimp only [Q]; nlinarith
    have hsnd : #I.1.2 * (I.1.1 + 1) ≤ Q ^ K :=
      (Nat.mul_le_mul hQK1 hn1).trans_eq (pow_succ Q _).symm
    omega
  have hL2_le : L₂.length ≤ 6 * Q ^ K := by
    dsimp only [L₂]; rw [quasiPolyArgs_def, length_encodeProdList, length_encodeProdList,
      length_unaryUnit, length_unaryUnit]; change quasiPolyK I + quasiPolyB I + L₁.length ≤ _
    omega
  have hpm : ∀ t ≤ D, Q ^ (t * K) ≤ Q ^ (D * K) := fun t ht ↦
    Nat.pow_le_pow_right hQ_pos (Nat.mul_le_mul_right K ht)
  have ht1a : C₀ * (L₁.length + 2) ^ d₀ ≤ (C₀ * 3 ^ d₀) * Q ^ (D * K) :=
    ((Nat.mul_le_mul_left C₀ ((Nat.pow_le_pow_left (by omega : L₁.length + 2 ≤ 3 * Q ^ K)
      d₀).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm K d₀]))).trans_eq (by ring)).trans
      (Nat.mul_le_mul_left _ (hpm d₀ ((le_max_left d₀ 3).trans (le_max_left _ _))))
  have ht1b : 16 * K * (I.1.1 + #I.2.2 + 12) * (quasiPolyB I + 1) ≤ 192 * Q ^ (D * K) := by
    have hsum : I.1.1 + #I.2.2 + 12 ≤ 3 * Q := by dsimp only [Q]; nlinarith
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hK_le)
      (hsum.trans (by omega : 3 * Q ≤ 3 * Q ^ K))) (by omega : quasiPolyB I + 1 ≤ 4 * Q ^ K)
    have heq : 16 * Q ^ K * (3 * Q ^ K) * (4 * Q ^ K) = 192 * Q ^ (3 * K) := by
      calc _ = 192 * (Q ^ K * Q ^ K * Q ^ K) := by ring
        _ = 192 * Q ^ (3 * K) := by rw [← pow_add, ← pow_add, show K + K + K = 3 * K by omega]
    exact hmul.trans (heq.le.trans (Nat.mul_le_mul_left 192
      (hpm 3 ((le_max_right d₀ 3).trans (le_max_left _ _)))))
  have ht2 : 2 * L₂.length + 2 ≤ 14 * Q ^ (D * K) :=
    (by omega : 2 * L₂.length + 2 ≤ 14 * Q ^ K).trans (Nat.mul_le_mul_left 14
      (by simpa only [one_mul] using hpm 1 (le_trans (by omega) (le_max_right _ _))))
  have ht3 : p.eval L₂.length ≤ (C₂ * 8 ^ d₂) * Q ^ (D * K) :=
    (((hp_bd L₂.length).trans (Nat.mul_le_mul_left C₂ ((Nat.pow_le_pow_left
      (by omega : L₂.length + 2 ≤ 8 * Q ^ K) d₂).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm K d₂])))).trans_eq (by ring)).trans
      (Nat.mul_le_mul_left _ (hpm d₂ ((le_max_left d₂ 1).trans (le_max_right _ _))))
  have hC : (C₀ * 3 ^ d₀ + 192 + 14 + C₂ * 8 ^ d₂) * Q ^ (D * K) ≤ C * Q ^ (D * K) :=
    Nat.mul_le_mul_right _ (le_max_left _ _)
  dsimp only [L₁, Q, K] at ht1a ht1b ht2 ht3 hC ⊢
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hC; omega

/-- **Corollary 13 (encoding-length `ComputableInTime` bound)**: `solveTransHypQuasiPoly` is
computable in time `C * (len + 2) ^ (D * (Nat.log 2 len + 2))`. -/
theorem computableInTime_solveTransHypQuasiPoly :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
      ComputableInTime encodeTransHyp encodeOptBits
        (fun len ↦ C * (len + 2) ^ (D * (Nat.log 2 len + 2))) solveTransHypQuasiPoly := by
  obtain ⟨C₁, D₁, _, _, hprep⟩ := computableInTime_quasiPolyArgs
  obtain ⟨p, hsolve⟩ := exists_poly_computableInTime_solveTransHypBudgeted
  obtain ⟨C₂, d₂, hp_bd⟩ := exists_poly_le_mul_pow p
  let B₁ : ℕ → ℕ := fun len ↦ 5 * (len + 2) ^ (Nat.log 2 len + 2)
  have hcomp := computableInTime_comp hprep hsolve p.monotone_eval_nat B₁
    length_encode_quasiPolyArgs_le
  have hfun : (fun q : (ℕ × ℕ) × TransHypInstance ↦ solveTransHypBudgeted q.1.1 q.1.2 q.2) ∘
      quasiPolyArgs = solveTransHypQuasiPoly := by
    funext I; rw [Function.comp_apply, quasiPolyArgs_def, solveTransHypQuasiPoly_def]
  rw [hfun] at hcomp; let D := max D₁ (max d₂ 1); let C := C₁ + 12 + C₂ * 7 ^ d₂ + 1
  refine ⟨C, D, by omega, le_trans (by omega) (le_max_right _ _), hcomp.mono fun len ↦ ?_⟩
  let L := Nat.log 2 len + 2; have hB1 : B₁ len = 5 * (len + 2) ^ L := rfl
  have hbase : 1 ≤ len + 2 := by omega
  have hpow1 : 1 ≤ (len + 2) ^ L := Nat.one_le_pow L (len + 2) hbase
  have hpm : ∀ t ≤ D, (len + 2) ^ (t * L) ≤ (len + 2) ^ (D * L) := fun t ht ↦
    Nat.pow_le_pow_right hbase (Nat.mul_le_mul_right L ht)
  have ht1 := Nat.mul_le_mul_left C₁ (hpm D₁ (le_max_left _ _))
  have ht2 : 2 * B₁ len + 2 ≤ 12 * (len + 2) ^ (D * L) :=
    (by rw [hB1]; omega : 2 * B₁ len + 2 ≤ 12 * (len + 2) ^ L).trans (Nat.mul_le_mul_left 12
      (by simpa only [one_mul] using hpm 1 (le_trans (by omega) (le_max_right _ _))))
  have ht3 : p.eval (B₁ len) ≤ (C₂ * 7 ^ d₂) * (len + 2) ^ (D * L) :=
    (((hp_bd (B₁ len)).trans (Nat.mul_le_mul_left C₂ ((Nat.pow_le_pow_left
      (by rw [hB1]; omega : B₁ len + 2 ≤ 7 * (len + 2) ^ L) d₂).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm L d₂])))).trans_eq (by ring)).trans
      (Nat.mul_le_mul_left _ (hpm d₂ ((le_max_left d₂ 1).trans (le_max_right _ _))))
  have hC : (C₁ + 12 + C₂ * 7 ^ d₂) * (len + 2) ^ (D * L) ≤ C * (len + 2) ^ (D * L) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [L] at ht1 ht2 ht3 hC ⊢; rw [Nat.add_mul, Nat.add_mul] at hC; omega

end Corollary13

/-! ### Proposition 14 (`prop:conformal`): `$k$-Extensions` of `$k$-Conformal` Hypergraphs -/

section Proposition14

/-- **Proposition 14 (`prop:conformal`, `vcdim4.tex:449-457`)**: if `k ≤ Fintype.card V` and
`H` is `k`-conformal, then every `E ∈ kExtension k H` is contained in some `F ∈ H`. -/
theorem exists_mem_subset_of_mem_kExtension_of_isConformal {V : Type*} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {k : ℕ} {E : Finset V}
    (hk : k ≤ Fintype.card V) (hconf : H.IsConformal k) (hE : E ∈ kExtension k H) :
    ∃ F ∈ H, E ⊆ F := by
  refine (Finset.isConformal_iff_forall_subset_covered.mp hconf) E fun Y hYE hYk ↦ ?_
  have hc : k - #Y ≤ #(Finset.univ \ Y) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; exact Nat.sub_le_sub_right hk #Y
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc
  have hdisj : Disjoint Y T :=
    Finset.disjoint_right.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp (hTsub hx)).2 hy
  obtain ⟨F, hFH, hEF⟩ := mem_kExtension_iff_forall.mp hE (Y ∪ T)
    (by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega)
  refine ⟨F, hFH, fun y hyY ↦ ?_⟩
  have hyi : y ∈ E ∩ (Y ∪ T) := Finset.mem_inter.mpr ⟨hYE hyY, Finset.mem_union_left T hyY⟩
  rw [hEF] at hyi; exact (Finset.mem_inter.mp hyi).1

/-- Boundary witness for Proposition 14: on `Fin 1` at `k = 2`, `H = {∅}` is `2`-conformal and
`{0} ∈ kExtension 2 H`, yet `{0}` is contained in no hyperedge of `H`. -/
theorem exists_mem_kExtension_not_subset_of_card_lt :
    ∃ (H : Finset (Finset (Fin 1))) (E : Finset (Fin 1)),
      H.IsConformal 2 ∧ E ∈ kExtension 2 H ∧ ¬ ∃ F ∈ H, E ⊆ F :=
  ⟨{∅}, {0}, (Finset.isConformal_card_univ ({∅} : Finset (Finset (Fin 1)))).mono (by decide),
    mem_kExtension_iff_forall.mpr fun S hS ↦
      absurd hS (by have := S.card_le_univ; simp at this; omega), by decide⟩

end Proposition14

/-! ### Corollary 15 (`cor:conform`): Bounded Conformality and Lower Bound -/

section Corollary15

/-- When `k ≤ I.1.1` and `I.1.2` is `k`-conformal, Loop 2 (`dualizeLoop2Budgeted`) returns `none`
for every budget `B : ℕ`, regardless of `I.1.2.vcDim`. -/
theorem dualizeLoop2Budgeted_eq_none_of_isConformal {k B : ℕ} {I : TransHypInstance}
    (hk : k ≤ I.1.1) (hconf : I.1.2.IsConformal k) : dualizeLoop2Budgeted k B I = none := by
  rw [dualizeLoop2Budgeted_def, Option.map_eq_none_iff, List.find?_eq_none]
  intro j hj; rw [List.mem_range] at hj; rw [Bool.and_eq_true, not_and]
  intro hnotSub _; rw [notSubsetAnyEdgeBits_eq_true_iff] at hnotSub
  have hmem : decodeFinsetBits I.1.1
      ((List.range I.1.1).map fun v ↦ hyperedgeBit (computeExtKBudgeted k B I.1) j v) ∈
      kExtension k I.1.2 :=
    computeExtKBudgeted_snd_subset k B I.1
      (decodeFinsetBits_edgeRowBits_mem (H := computeExtKBudgeted k B I.1) hj)
  obtain ⟨F, hFH, hEF⟩ := exists_mem_subset_of_mem_kExtension_of_isConformal
    (by simpa [Fintype.card_fin] using hk) hconf hmem
  exact hnotSub F hFH hEF

/-- Loop-1 budgeted specialization of `Dualize` for `$k$-conformal` hypergraphs. -/
def dualizeConformalBudgeted (k B : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  dualizeLoop1Budgeted k B I

/-- Definitional unfolding of `dualizeConformalBudgeted`. -/
lemma dualizeConformalBudgeted_def (k B : ℕ) (I : TransHypInstance) :
    dualizeConformalBudgeted k B I = dualizeLoop1Budgeted k B I := by rfl

/-- Fixed-`k` Loop-1 specialization of `Dualize` with budget
`(I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k`. -/
def dualizeConformal (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  dualizeLoop1Budgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I

/-- Definitional unfolding of `dualizeConformal`. -/
lemma dualizeConformal_def (k : ℕ) (I : TransHypInstance) :
    dualizeConformal k I =
      dualizeLoop1Budgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I := by rfl

/-- When `k ≤ I.1.1` and `I.1.2.IsConformal k`, `dualize k I = dualizeConformal k I`. -/
theorem dualize_eq_dualizeConformal_of_isConformal {k : ℕ} {I : TransHypInstance}
    (hk : k ≤ I.1.1) (hconf : I.1.2.IsConformal k) : dualize k I = dualizeConformal k I := by
  rw [dualize_def, dualizeBudgeted_def, dualizeConformal_def]
  rcases dualizeLoop1Budgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I with _ | w
  · simp [dualizeLoop2Budgeted_eq_none_of_isConformal hk hconf]
  · simp

/-- When `k ≤ I.1.1` and `I.1.2.IsConformal k`, the untruncated Algorithm 1 (`dualizeExact k I`)
equals `dualizeConformal k I` without any `vcDim` bound. -/
theorem dualizeExact_eq_dualizeConformal_of_isConformal {k : ℕ} {I : TransHypInstance}
    (hk : k ≤ I.1.1) (hconf : I.1.2.IsConformal k) : dualizeExact k I = dualizeConformal k I := by
  have hL1 := dualizeLoop1Budgeted_eq_of_le (k := k) (I := I)
    (B₁ := 2 * 2 ^ I.1.1 + (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k)
    (B₂ := (I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k)
    ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  rw [dualizeExact_def, dualizeBudgeted_def, dualizeConformal_def, hL1]
  rcases dualizeLoop1Budgeted k ((I.1.1 + 1) ^ k + 2 ^ k + (#I.2.2 + 1) ^ k) I with _ | w
  · simp [dualizeLoop2Budgeted_eq_none_of_isConformal hk hconf]
  · simp

/-- Unconditional soundness of `dualizeConformal`: any witness lies in `G.transversalDual \ H`. -/
theorem dualizeConformal_eq_some_implies {n k : ℕ} {H G : Finset (Finset (Fin n))}
    {E_bits : List Bool} (h : dualizeConformal k (⟨n, H⟩, ⟨n, G⟩) = some E_bits) :
    decodeFinsetBits n E_bits ∈ G.transversalDual \ H := by
  rw [dualizeConformal_def] at h; obtain ⟨hm, hn⟩ := dualizeLoop1Budgeted_eq_some_implies rfl h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_transversalDual_iff.mpr hm, hn⟩

/-- Exact `"Yes"` characterization of `dualizeConformal` when `k ≤ n`, `H ⊆ G.transversalDual`,
and `H.IsConformal k` (without assuming `H.vcDim < k`). -/
theorem dualizeConformal_eq_none_iff {n k : ℕ} {H G : Finset (Finset (Fin n))}
    (hk : k ≤ n) (hHG : H ⊆ G.transversalDual) (hconf : H.IsConformal k) :
    dualizeConformal k (⟨n, H⟩, ⟨n, G⟩) = none ↔ G.transversalDual = H := by
  constructor
  · intro hnone; rw [dualizeConformal_def] at hnone; dsimp only at hnone
    refine Finset.Subset.antisymm (fun E hEG ↦ ?_) hHG; by_contra hEnH
    have hnotExt : E ∉ kExtension k H := fun hExt ↦ by
      obtain ⟨F, hFH, hEF⟩ := exists_mem_subset_of_mem_kExtension_of_isConformal
        (by simpa [Fintype.card_fin] using hk) hconf hExt
      exact hEnH ((Finset.isAntichain_transversalDual G).eq hEG (hHG hFH) hEF ▸ hFH)
    have h1 := dualizeLoop1Budgeted_isSome_of_notMem_kExtension (Finset.mem_sdiff.mpr ⟨hEG, hEnH⟩)
      hnotExt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    rw [hnone] at h1; cases h1
  · rintro rfl; rcases h : dualizeConformal k (⟨n, G.transversalDual⟩, ⟨n, G⟩) with _ | E_bits
    · rfl
    · have hm := Finset.mem_sdiff.mp (dualizeConformal_eq_some_implies h); exact absurd hm.1 hm.2

/-- Loop-1 `Trans-Hyp` solver using `dualizeConformal k` in place of `dualize k`. -/
def solveTransHypConformal (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  if isSubsetTransversalDualBits I.1 I.2 then
    match dualizeConformal k I with
    | none => none | some E_bits => some (witnessFromDualDiffBits I.1 E_bits)
  else refuteNotSubsetDualWitness I.1 I.2

/-- Definitional unfolding of `solveTransHypConformal`. -/
lemma solveTransHypConformal_def (k : ℕ) (I : TransHypInstance) :
    solveTransHypConformal k I =
      if isSubsetTransversalDualBits I.1 I.2 then
        match dualizeConformal k I with
        | none => none | some E_bits => some (witnessFromDualDiffBits I.1 E_bits)
      else refuteNotSubsetDualWitness I.1 I.2 := by rfl

/-- Full conformal `Trans-Hyp` solver covering `I.1.1 < k` (via `solveTransHypSymm`) and
symmetric conformal inputs (`solveTransHypConformal` plus swapped `dualizeConformal`). -/
def solveTransHypConformalFull (k : ℕ) (I : TransHypInstance) : Option (List Bool) :=
  if I.1.1 < k then solveTransHypSymm k I
  else match solveTransHypConformal k I with
    | some E'_bits => some E'_bits | none => dualizeConformal k (I.2, I.1)

/-- Definitional unfolding of `solveTransHypConformalFull`. -/
lemma solveTransHypConformalFull_def (k : ℕ) (I : TransHypInstance) :
    solveTransHypConformalFull k I =
      if I.1.1 < k then solveTransHypSymm k I
      else match solveTransHypConformal k I with
        | some E'_bits => some E'_bits | none => dualizeConformal k (I.2, I.1) := by rfl

/-- For every fixed `k : ℕ`, `dualizeConformal k` is computable in polynomial time. -/
theorem computableInPolyTime_dualizeConformal (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (dualizeConformal k) := by
  have hB1 := ((computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  have hB3 := ((computableInPolyTime_snd_transHyp.comp
    computableInPolyTime_numEdges_finHypergraph).comp
    computableInPolyTime_succ_unary).comp (computableInPolyTime_pow_const k)
  exact (((pconst k).prodMk (padd (padd hB1 (pconst (2 ^ k))) hB3)).prodMk
    (computableInPolyTime_id encodeTransHyp)).comp computableInPolyTime_dualizeLoop1Budgeted

private theorem computableInPolyTime_solveTransHypConformal (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (solveTransHypConformal k) := by
  have hdual := computableInPolyTime_dualizeConformal k
  have hwit := ((computableInPolyTime_fst_transHyp.prodMk
    (hdual.comp computableInPolyTime_getD_optBits)).comp
    computableInPolyTime_witnessFromDualDiffBits).comp computableInPolyTime_some_optBits
  refine (ComputableInPolyTime.ite computableInPolyTime_isSubsetTransversalDualBits
    (ComputableInPolyTime.ite (hdual.comp computableInPolyTime_isSome_optBits) hwit
      (computableInPolyTime_none_optBits encodeTransHyp))
    computableInPolyTime_refuteNotSubsetDualWitness).of_eq fun I ↦ ?_
  dsimp only [Function.comp_apply]; rw [solveTransHypConformal_def]
  by_cases hs : isSubsetTransversalDualBits I.1 I.2 = true
  · have ho : dualizeConformal k I = none ∨ ∃ w, dualizeConformal k I = some w := by
      cases dualizeConformal k I <;> simp
    rcases ho with hE | ⟨w, hE⟩ <;> simp [hs, hE]
  · simp [hs]

/-- For every fixed `k : ℕ`, `solveTransHypConformalFull k` is computable in polynomial time. -/
theorem computableInPolyTime_solveTransHypConformalFull (k : ℕ) :
    ComputableInPolyTime encodeTransHyp encodeOptBits (solveTransHypConformalFull k) := by
  have hlt := plt (computableInPolyTime_fst_transHyp.comp
    computableInPolyTime_numVertices_finHypergraph) (pconst k)
  have h1 := computableInPolyTime_solveTransHypConformal k
  have h2 := (computableInPolyTime_snd_transHyp.prodMk computableInPolyTime_fst_transHyp).comp
    (computableInPolyTime_dualizeConformal k)
  refine (ComputableInPolyTime.ite hlt (computableInPolyTime_solveTransHypSymm k)
    (ComputableInPolyTime.ite (h1.comp computableInPolyTime_isSome_optBits) h1 h2)).of_eq
    fun I ↦ ?_
  dsimp only [Function.comp_apply]; rw [solveTransHypConformalFull_def]
  by_cases hlt' : I.1.1 < k
  · simp [hlt']
  · have ho : solveTransHypConformal k I = none ∨ ∃ w, solveTransHypConformal k I = some w := by
      cases solveTransHypConformal k I <;> simp
    rcases ho with hE | ⟨w, hE⟩ <;> simp [hlt', hE]

private theorem solveTransHypConformal_eq_some_implies {k : ℕ} {I : TransHypInstance}
    {E'_bits : List Bool} (hEq : I.1.1 = I.2.1)
    (h : solveTransHypConformal k I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) := by
  rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; dsimp only at hEq; subst hEq
  rw [solveTransHypConformal_def] at h
  by_cases hsub : isSubsetTransversalDualBits ⟨n₁, H⟩ ⟨n₁, G⟩ = true
  · simp only [hsub, ↓reduceIte] at h
    rcases hd : dualizeConformal k (⟨n₁, H⟩, ⟨n₁, G⟩) with _ | E_bits
    · rw [hd] at h; cases h
    · rw [hd] at h; injection h with hE'; subst hE'
      have hn : witnessFromDualDiffBits ⟨n₁, H⟩ E_bits =
          witnessFromDualDiffBits ⟨n₁, H⟩ (encodeFinsetBits (decodeFinsetBits n₁ E_bits)) := by
        rw [witnessFromDualDiffBits_def, witnessFromDualDiffBits_def,
          decodeFinsetBits_encodeFinsetBits]
      rw [hn]; exact Finset.mem_sdiff.mp (decodeFinsetBits_witnessFromDualDiffBits_mem_sdiff
        (isSubsetTransversalDualBits_mk_same_iff.mp hsub) (dualizeConformal_eq_some_implies hd))
  · simp only [hsub] at h
    exact refuteNotSubsetDualWitness_eq_some_implies (H := ⟨n₁, H⟩) (G := ⟨n₁, G⟩) (hEq := rfl) h

/-- Unconditional soundness of `solveTransHypConformalFull` whenever `I.1.1 = I.2.1`. -/
theorem solveTransHypConformalFull_eq_some_implies {k : ℕ} {I : TransHypInstance}
    {E'_bits : List Bool} (hEq : I.1.1 = I.2.1)
    (h : solveTransHypConformalFull k I = some E'_bits) :
    decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
      decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2) := by
  rw [solveTransHypConformalFull_def] at h
  by_cases hlt : I.1.1 < k
  · simp only [hlt, ↓reduceIte] at h; exact solveTransHypSymm_eq_some_implies hEq h
  · simp only [hlt, ↓reduceIte] at h
    rcases h1 : solveTransHypConformal k I with _ | w
    · rw [h1] at h; rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; dsimp only at hEq; subst hEq
      exact Finset.mem_sdiff.mp (dualizeConformal_eq_some_implies h)
    · rw [h1] at h; injection h with hw; subst hw
      exact solveTransHypConformal_eq_some_implies hEq h1

/-- **Corollary 15 (`cor:conform`, `"Yes"` case)**: on any valid `Trans-Hyp` instance `I`
where `I.1.2.IsConformal k ∨ I.2.2.IsConformal k` (no `k ≤ I.1.1` hypothesis required),
`solveTransHypConformalFull k I = none ↔ IsDualPair I`. -/
theorem solveTransHypConformalFull_eq_none_iff {k : ℕ} {I : TransHypInstance}
    (hvalid : IsValidTransHyp I) (hconf : I.1.2.IsConformal k ∨ I.2.2.IsConformal k) :
    solveTransHypConformalFull k I = none ↔ IsDualPair I := by
  by_cases hlt : I.1.1 < k
  · have hvc : I.1.2.vcDim < k ∨ I.2.2.vcDim < k := Or.inl (by
      have hc : I.1.2.vcDim ≤ Fintype.card (Fin I.1.1) := by
        rw [Finset.vcDim]; exact Finset.sup_le fun S _ ↦ S.card_le_univ
      rw [Fintype.card_fin] at hc; omega)
    rw [solveTransHypConformalFull_def]; simp only [hlt, ↓reduceIte]
    exact solveTransHypSymm_eq_none_iff hvalid hvc
  · have hk : k ≤ I.1.1 := Nat.le_of_not_lt hlt; constructor
    · intro hnone
      rw [solveTransHypConformalFull_def] at hnone; simp only [hlt, ↓reduceIte] at hnone
      rcases h1 : solveTransHypConformal k I with _ | w
      · rw [h1] at hnone; rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩
        have hEq := hvalid.numVertices_eq; dsimp only at hk hEq hconf; subst hEq
        obtain ⟨hA, hG⟩ := isValidTransHyp_mk_same_iff.mp hvalid
        have hsub : isSubsetTransversalDualBits ⟨n₁, H⟩ ⟨n₁, G⟩ = true := by
          by_contra hf0; have hf := Bool.eq_false_iff.mpr hf0
          have hs := refuteNotSubsetDualWitness_isSome_of_isValidTransHyp hvalid hf
          rw [solveTransHypConformal_def] at h1
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1; rw [h1] at hs; cases hs
        have hHG := isSubsetTransversalDualBits_mk_same_iff.mp hsub
        rw [solveTransHypConformal_def, hsub] at h1; simp only [↓reduceIte] at h1
        have hdc1 : dualizeConformal k (⟨n₁, H⟩, ⟨n₁, G⟩) = none := by
          rcases hd : dualizeConformal k (⟨n₁, H⟩, ⟨n₁, G⟩) with _ | _ <;> [rfl;
            (rw [hd] at h1; cases h1)]
        rw [isDualPair_mk_same_iff]; rcases hconf with hc1 | hc2
        · have hGD := (dualizeConformal_eq_none_iff hk hHG hc1).mp hdc1
          have hAG := (Finset.isAntichain_transversalDual H).subset (Finset.coe_subset.mpr hG)
          rw [← Finset.transversalDual_transversalDual_of_isAntichain hAG, hGD]
        · exact ((dualizeConformal_eq_none_iff hk hG hc2).mp hnone).symm
      · rw [h1] at hnone; cases hnone
    · intro hdual; rcases h : solveTransHypConformalFull k I with _ | E'_bits
      · rfl
      · obtain ⟨hm, hn⟩ := solveTransHypConformalFull_eq_some_implies hvalid.numVertices_eq h
        rcases I with ⟨⟨n₁, H⟩, ⟨n₂, G⟩⟩; obtain ⟨hEq, hD⟩ := hdual
        dsimp only at hEq hD hm hn; subst hEq; exact absurd (hD ▸ hm) hn

/-- **Corollary 15 (`cor:conform`, `InP`)**: for every fixed `k : ℕ`, `Trans-Hyp` restricted to
valid instances with `I.1.2.IsConformal k ∨ I.2.2.IsConformal k` belongs to `InP`. -/
theorem inP_transHyp_conformal_subtype (k : ℕ) :
    InP (fun x : {I : TransHypInstance //
        IsValidTransHyp I ∧ (I.1.2.IsConformal k ∨ I.2.2.IsConformal k)} ↦ encodeTransHyp x.1)
      {x | IsDualPair x.1} := by
  let S := {I : TransHypInstance //
    IsValidTransHyp I ∧ (I.1.2.IsConformal k ∨ I.2.2.IsConformal k)}
  have hre : ComputableInPolyTime (fun x : S ↦ encodeTransHyp x.1) encodeTransHyp Subtype.val :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  refine inP_iff.mpr ⟨fun x ↦ !(solveTransHypConformalFull k x.1).isSome, fun x ↦ ?_,
    ((hre.comp (computableInPolyTime_solveTransHypConformalFull k)).comp
      computableInPolyTime_isSome_optBits).not⟩
  change IsDualPair x.1 ↔ (!(solveTransHypConformalFull k x.1).isSome) = true
  rw [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    solveTransHypConformalFull_eq_none_iff x.2.1 x.2.2]

/-- Boundary witness for Loop 1 (`dualizeConformal`): on `(⟨1, ∅⟩, ⟨1, ∅⟩)` at `k = 2` (where
`k > n`), `IsValidTransHyp` and `IsConformal 2` hold and `¬ IsDualPair`, yet `dualizeConformal 2`
returns `none`. -/
theorem dualizeConformal_counterexample_of_card_lt :
    let I : TransHypInstance := (⟨1, ∅⟩, ⟨1, ∅⟩)
    IsValidTransHyp I ∧ I.1.2.IsConformal 2 ∧ ¬ IsDualPair I ∧ dualizeConformal 2 I = none := by
  refine ⟨isValidTransHyp_mk_same_iff.mpr ⟨by simp, Finset.empty_subset _⟩,
    Finset.isConformal_empty 2, ?_, ?_⟩
  · rw [isDualPair_mk_same_iff]; intro hEq
    have hmem : (∅ : Finset (Fin 1)) ∈ (∅ : Finset (Finset (Fin 1))).transversalDual := by
      rw [Finset.mem_transversalDual_iff, Finset.isMinimalTransversal_iff,
        Finset.isTransversal_iff]
      exact ⟨fun E hE ↦ absurd hE (Finset.notMem_empty E),
        fun T' hssub _ ↦ Finset.not_ssubset_empty T' hssub⟩
    rw [← hEq] at hmem; exact Finset.notMem_empty ∅ hmem
  · rw [dualizeConformal_def, dualizeLoop1Budgeted_def, Option.map_eq_none_iff,
      List.find?_eq_none]
    intro idx _; rw [Bool.and_eq_true, Bool.and_eq_true, not_and]
    intro ⟨hstrict, _⟩ _; exact absurd hstrict (not_isStrictTuple_one_two _)

/-- **Erratum counterexample for Corollary 15 (`cor:conform`, `vcdim4.tex:460`)**: no `FinTM2`
decider can decide `IsDualPair` on valid `2`-conformal `Trans-Hyp` instances in polynomial time
`C * ((I.1.1 + 1) * (#I.2.2 + 1)) ^ d` independent of `#I.1.2`. -/
theorem not_exists_finTM2_time_bound_conformal_without_numEdges_H :
    ∀ C d : ℕ, ¬ ∃ (M : Turing.TM2ComputableAux
        (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)) Bool)
        (dec : TransHypInstance → Bool),
      (∀ I : TransHypInstance, IsValidTransHyp I → I.1.2.IsConformal 2 →
        (IsDualPair I ↔ dec I = true)) ∧
      ∀ I : TransHypInstance, IsValidTransHyp I → I.1.2.IsConformal 2 →
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeTransHyp I).map M.inputAlphabet.invFun)
          (some [M.outputAlphabet.invFun (dec I)])
          (C * ((I.1.1 + 1) * (#I.2.2 + 1)) ^ d)) := by
  intro C d; rintro ⟨M, dec, _, htime⟩
  obtain ⟨m, hm⟩ := exists_conformal_poly_lt_two_pow (C * finTM2StepPopBound M.tm) d
  let I : TransHypInstance := (⟨2 * m, Finset.pairTransversals m⟩, ⟨2 * m, Finset.pairEdges m⟩)
  have hvalid : IsValidTransHyp I := isValidTransHyp_mk_same_iff.mpr
    ⟨Finset.isAntichain_pairTransversals m,
      (Finset.transversalDual_pairTransversals m).symm ▸ Finset.Subset.rfl⟩
  obtain ⟨hout⟩ := htime I hvalid (Finset.isConformal_two_pairTransversals m)
  have hdrain := tm2OutputsInTime_input_length_le_of_singleton_bool
    ((encodeTransHyp I).map M.inputAlphabet.invFun) (dec I) M.outputAlphabet.invFun
    (C * ((I.1.1 + 1) * (#I.2.2 + 1)) ^ d) hout
  rw [List.length_map] at hdrain
  have hlen : 2 ^ m ≤ (encodeTransHyp I).length := by
    have hc := Finset.card_pairTransversals m
    have he := length_encodeTransHyp I; dsimp only [I] at he ⊢; omega
  have hteq : C * ((I.1.1 + 1) * (#I.2.2 + 1)) ^ d = C * ((2 * m + 1) * (m + 1)) ^ d := by
    have hg : #I.2.2 = m := Finset.card_pairEdges m; rw [hg]
  rw [hteq] at hdrain
  have hmul : C * ((2 * m + 1) * (m + 1)) ^ d * finTM2StepPopBound M.tm =
      C * finTM2StepPopBound M.tm * ((2 * m + 1) * (m + 1)) ^ d := by ring
  omega

end Corollary15

end Papers.arxiv_2407_00694
