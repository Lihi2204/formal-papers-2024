module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng,
   "CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage", arXiv:2410.08120,
   https://arxiv.org/abs/2410.08120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08120/README.md.
-/

public import Papers.arxiv_2410_08120.MasterSecretSim
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Direct Proof of Master Secret Security under 3-wDBDHI (Theorem 4.3) and Concrete Non-Vacuity

Completes the direct proof of **Theorem 4.3** (`main.tex:727-732`) of Chen, Fan, and Tseng,
*CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`):
the proposed KA-PRE scheme `kapreScheme P` satisfies **Master Secret Security (MSS-PRE)** under
the 3-wDBDHI assumption, bypassing the refuted IND-1PRE-CCA/IND-2PRE-CCA theorems via the
zero-`O_rk`-abort reduction in `MasterSecretSim.lean`.

Also provides an intended-domain joint non-vacuity witness `concreteParams23` on the prime-order
bilinear group `ZMod 23` (`p = 23 ≥ 7`, `n = 10`, binary vector message space `Fin 10 → ZMod 2`,
and a strictly injective hash function `H₁`).

## Main definitions

* `Papers.arxiv_2410_08120.concreteM0`, `concreteM1`, `concreteParams23`, `concreteMSSWitness`

## Main results

* `Papers.arxiv_2410_08120.mssPre_reduces_to_wdbdhi3`
* `Papers.arxiv_2410_08120.kapreScheme_mssPreSecure_of_wdbdhi3` (Theorem 4.3, `main.tex:727-732`)
* `Papers.arxiv_2410_08120.concreteParams23_H1_injective`, `concreteParams23_nonvacuous`
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Step C: Coron Coin Probability Lower Bound (List Induction) -/

section CoronAnalysis

private lemma pmf_map_and_indep {α β : Type} (μ : PMF α) (ν : PMF β)
    (p : α → Bool) (q : β → Bool) :
    ((μ.bind fun a => ν.map fun b => (a, b)).map fun x => p x.1 && q x.2) true =
      μ.map p true * ν.map q true := by
  rw [PMF.map_bind, PMF.bind_apply]
  have hinner (a : α) :
      ((ν.map fun b => (a, b)).map fun x => p x.1 && q x.2) true =
        (if p a = true then 1 else 0) * ν.map q true := by
    rw [PMF.map_comp]
    cases hp : p a
    · simp only [Function.comp_def, hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ => by simp
    · simp only [Function.comp_def, hp, Bool.true_and, ↓reduceIte, one_mul]
  simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
  congr 1
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  cases hp : p a <;> simp

private lemma uniform_fin_eq_zero_prob (qSk : ℕ) :
    (PMF.uniformOfFintype (Fin (qSk + 1))).map (fun c => decide (c.val = 0)) true =
      ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  rw [tsum_eq_single (0 : Fin (qSk + 1))]
  · simp [PMF.uniformOfFintype_apply]
  · intro c hc
    have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp [hne]

private lemma uniform_fin_ne_zero_prob (qSk : ℕ) :
    (PMF.uniformOfFintype (Fin (qSk + 1))).map (fun c => decide (c.val ≠ 0)) true =
      (qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (qSk + 1)))]
  simp only [Fin.val_zero, ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte,
    zero_add]
  trans (∑ _c ∈ Finset.univ.erase (0 : Fin (qSk + 1)), ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹)
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hval : c.val ≠ 0 := fun hv => (Finset.mem_erase.mp hc).1 (Fin.ext hv)
    simp [hval, PMF.uniformOfFintype_apply]
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma isAbortedList_cons_entries_not_mem {P : KAPREParams} {qSk : ℕ}
    (bad : List (PublicKey P)) (e : SimEntry P qSk) (es : List (SimEntry P qSk))
    (hnm : e.pk ∉ bad) :
    isAbortedList bad (e :: es) = isAbortedList bad es := by
  induction bad with
  | nil => rfl
  | cons b tl ih =>
      have hne : e.pk ≠ b := fun h => hnm (by simp [h])
      have hnm' : e.pk ∉ tl := fun h => hnm (by simp [h])
      rw [isAbortedList_cons, isAbortedList_cons, ih hnm', findEntryList_cons_ne e es hne]

private lemma isAbortedList_cons_entries_mem {P : KAPREParams} {qSk : ℕ}
    (bad : List (PublicKey P)) (e : SimEntry P qSk) (es : List (SimEntry P qSk))
    (hm : e.pk ∈ bad) :
    (!isAbortedList bad (e :: es)) =
      (decide (e.coin.val ≠ 0) &&
        !isAbortedList (bad.filter fun b => decide (b ≠ e.pk)) es) := by
  induction bad with
  | nil => simp at hm
  | cons b tl ih =>
      rw [isAbortedList_cons]
      simp only [List.filter_cons]
      by_cases hbe : b = e.pk
      · subst hbe
        rw [findEntryList_cons_eq]
        simp only [ne_eq, not_true_eq_false, decide_false]
        rw [Bool.not_or]
        by_cases htl : e.pk ∈ tl
        · rw [ih htl]
          by_cases hc : e.coin.val = 0 <;> simp [hc]
        · rw [isAbortedList_cons_entries_not_mem tl e es htl]
          have hfilt : tl.filter (fun x => decide (x ≠ e.pk)) = tl := by
            refine List.filter_eq_self.mpr fun x hx => ?_
            have hne : x ≠ e.pk := fun h => htl (h ▸ hx)
            simp [hne]
          rw [hfilt]
          by_cases hc : e.coin.val = 0 <;> simp [hc]
      · have htl : e.pk ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm hbe)
        have hne' : e.pk ≠ b := Ne.symm hbe
        rw [findEntryList_cons_ne e es hne']
        simp only [hbe, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [Bool.not_or, isAbortedList_cons, Bool.not_or, ih htl]
        exact Bool.and_left_comm _ _ _

private lemma filter_length_lt_of_mem {α : Type} [DecidableEq α] {L : List α} {x : α} (h : x ∈ L) :
    (L.filter fun b => decide (b ≠ x)).length + 1 ≤ L.length := by
  induction L with
  | nil => simp at h
  | cons hd tl ih =>
      simp only [List.filter_cons]
      by_cases hhd : hd = x
      · subst hhd
        simp only [ne_eq, not_true_eq_false, decide_false, List.length_cons]
        exact Nat.add_le_add_right (List.length_filter_le _ _) 1
      · have htl : x ∈ tl := (List.mem_cons.mp h).resolve_left (Ne.symm hhd)
        simp only [ne_eq, hhd, not_false_eq_true, decide_true, List.length_cons]
        exact Nat.add_le_add_right (ih htl) 1

private lemma ratio_le_one (qSk : ℕ) :
    (qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := by
  calc
    (qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹
        ≤ ((qSk + 1 : ℕ) : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr; exact_mod_cast Nat.le_succ qSk
    _ = 1 := ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)

private lemma coron_not_aborted_prob_ge (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (L : List (PublicKey P × SecretKey P)) :
    ∀ bad : List (PublicKey P),
      ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ bad.length ≤
        (relateEntries P qSk a L).map (fun es => !(isAbortedList bad es)) true := by
  have hratio_le_one := ratio_le_one qSk
  induction L with
  | nil =>
      intro bad
      simp only [relateEntries_nil, PMF.pure_map, isAbortedList_entries_nil, Bool.not_false,
        PMF.pure_apply_self]
      exact pow_le_one₀ (by positivity) hratio_le_one
  | cons hd tl ih =>
      rcases hd with ⟨pk, sk⟩
      intro bad
      rw [relateEntries_cons]
      by_cases hmem : pk ∈ bad
      · have heq :
            (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
              fun es => !(isAbortedList bad es)) true =
            ((PMF.uniformOfFintype (Fin (qSk + 1))).map fun c => decide (c.val ≠ 0)) true *
            ((relateEntries P qSk a tl).map fun es =>
              !(isAbortedList (bad.filter fun b => decide (b ≠ pk)) es)) true := by
          have hpair :
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                fun es => !(isAbortedList bad es)) =
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => (c, es)).map
                fun x => decide (x.1.val ≠ 0) &&
                  !(isAbortedList (bad.filter fun b => decide (b ≠ pk)) x.2)) := by
            simp only [PMF.map_bind, PMF.map_comp]
            congr 1; funext c
            congr 1; funext es
            exact isAbortedList_cons_entries_mem bad (mkSimEntry P qSk a pk sk c) es hmem
          rw [hpair]
          exact pmf_map_and_indep _ _ (fun (c : Fin (qSk + 1)) => decide (c.val ≠ 0))
            (fun es => !isAbortedList (bad.filter fun b => decide (b ≠ pk)) es)
        rw [heq, uniform_fin_ne_zero_prob]
        have hlen := filter_length_lt_of_mem hmem
        calc
          ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ bad.length
              ≤ ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^
                  ((bad.filter fun b => decide (b ≠ pk)).length + 1) :=
                pow_le_pow_of_le_one (by positivity) hratio_le_one hlen
          _ = ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) *
                ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^
                  (bad.filter fun b => decide (b ≠ pk)).length := by
                rw [pow_succ']
          _ ≤ ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) *
                ((relateEntries P qSk a tl).map fun es =>
                  !(isAbortedList (bad.filter fun b => decide (b ≠ pk)) es)) true := by
                gcongr
                exact ih _
      · have heq :
            (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
              fun es => !(isAbortedList bad es)) =
            (relateEntries P qSk a tl).map fun es => !(isAbortedList bad es) := by
          rw [PMF.map_bind]
          have hconst : ∀ c : Fin (qSk + 1),
              ((relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                (fun es => !(isAbortedList bad es)) =
              (relateEntries P qSk a tl).map fun es => !(isAbortedList bad es) := by
            intro c
            rw [PMF.map_comp]
            congr 1; funext es
            exact congrArg Bool.not
              (isAbortedList_cons_entries_not_mem bad (mkSimEntry P qSk a pk sk c) es hmem)
          simp_rw [hconst]
          exact PMF.bind_const _ _
        rw [heq]
        exact ih bad

private def goodEntriesEvent {P : KAPREParams} {qSk : ℕ}
    (bad : List (PublicKey P)) (target : PublicKey P) (es : List (SimEntry P qSk)) : Bool :=
  !(isAbortedList bad es) &&
    match findEntryList es target with
    | none => false
    | some e => decide (e.coin.val = 0)

private lemma coron_good_event_prob_ge (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (L : List (PublicKey P × SecretKey P)) :
    ∀ (bad : List (PublicKey P)) (target : PublicKey P),
      target ∉ bad →
      (L.find? fun x => decide (x.1 = target)).isSome = true →
      ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ bad.length ≤
        (relateEntries P qSk a L).map (goodEntriesEvent bad target) true := by
  have hratio_le_one := ratio_le_one qSk
  induction L with
  | nil =>
      intro bad target _ hfind
      simp at hfind
  | cons hd tl ih =>
      rcases hd with ⟨pk, sk⟩
      intro bad target hnotbad hfind
      rw [relateEntries_cons]
      by_cases hpt : pk = target
      · subst hpt
        have heq :
            (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
              (goodEntriesEvent bad pk)) true =
            ((PMF.uniformOfFintype (Fin (qSk + 1))).map fun c => decide (c.val = 0)) true *
            ((relateEntries P qSk a tl).map fun es => !(isAbortedList bad es)) true := by
          have hpair :
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                (goodEntriesEvent bad pk)) =
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => (c, es)).map
                fun x => decide (x.1.val = 0) && !(isAbortedList bad x.2)) := by
            simp only [PMF.map_bind, PMF.map_comp]
            congr 1; funext c
            congr 1; funext es
            dsimp only [Function.comp_def, goodEntriesEvent]
            rw [isAbortedList_cons_entries_not_mem bad (mkSimEntry P qSk a pk sk c) es hnotbad]
            have hfind_hd : findEntryList (mkSimEntry P qSk a pk sk c :: es) pk =
                some (mkSimEntry P qSk a pk sk c) := by
              simpa [mkSimEntry_pk] using findEntryList_cons_eq (mkSimEntry P qSk a pk sk c) es
            rw [hfind_hd]
            dsimp only
            rw [mkSimEntry_coin, Bool.and_comm]
          rw [hpair]
          exact pmf_map_and_indep _ _ (fun (c : Fin (qSk + 1)) => decide (c.val = 0))
            (fun es => !isAbortedList bad es)
        rw [heq, uniform_fin_eq_zero_prob]
        gcongr
        exact coron_not_aborted_prob_ge P qSk a tl bad
      · have hfind_tl : (tl.find? fun x => decide (x.1 = target)).isSome = true := by
          simpa [List.find?_cons, hpt] using hfind
        by_cases hmem : pk ∈ bad
        · have heq :
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                (goodEntriesEvent bad target)) true =
              ((PMF.uniformOfFintype (Fin (qSk + 1))).map fun c => decide (c.val ≠ 0)) true *
              ((relateEntries P qSk a tl).map
                (goodEntriesEvent (bad.filter fun b => decide (b ≠ pk)) target)) true := by
            have hpair :
                (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                    (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                  (goodEntriesEvent bad target)) =
                (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                    (relateEntries P qSk a tl).map fun es => (c, es)).map
                  fun x => decide (x.1.val ≠ 0) &&
                    goodEntriesEvent (bad.filter fun b => decide (b ≠ pk)) target x.2) := by
              simp only [PMF.map_bind, PMF.map_comp]
              congr 1; funext c
              congr 1; funext es
              dsimp only [Function.comp_def, goodEntriesEvent]
              rw [isAbortedList_cons_entries_mem bad (mkSimEntry P qSk a pk sk c) es hmem,
                findEntryList_cons_ne (mkSimEntry P qSk a pk sk c) es
                  (by simpa [mkSimEntry_pk] using hpt),
                mkSimEntry_pk, mkSimEntry_coin, Bool.and_assoc]
            rw [hpair]
            exact pmf_map_and_indep _ _ (fun (c : Fin (qSk + 1)) => decide (c.val ≠ 0))
              (goodEntriesEvent (bad.filter fun b => decide (b ≠ pk)) target)
          rw [heq, uniform_fin_ne_zero_prob]
          have hlen := filter_length_lt_of_mem hmem
          have hnotbad' : target ∉ bad.filter fun b => decide (b ≠ pk) := by
            simp [List.mem_filter, hnotbad]
          calc
            ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ bad.length
                ≤ ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                    ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^
                      ((bad.filter fun b => decide (b ≠ pk)).length + 1) :=
                  mul_le_mul' le_rfl (pow_le_pow_of_le_one (by positivity) hratio_le_one hlen)
            _ = ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) *
                  (((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                    ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^
                      (bad.filter fun b => decide (b ≠ pk)).length) := by
                  rw [pow_succ']; ring
            _ ≤ ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) *
                  ((relateEntries P qSk a tl).map
                    (goodEntriesEvent (bad.filter fun b => decide (b ≠ pk)) target)) true := by
                  gcongr
                  exact ih _ target hnotbad' hfind_tl
        · have heq :
              (((PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                  (relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                (goodEntriesEvent bad target)) =
              (relateEntries P qSk a tl).map (goodEntriesEvent bad target) := by
            rw [PMF.map_bind]
            have hconst : ∀ c : Fin (qSk + 1),
                ((relateEntries P qSk a tl).map fun es => mkSimEntry P qSk a pk sk c :: es).map
                  (goodEntriesEvent bad target) =
                (relateEntries P qSk a tl).map (goodEntriesEvent bad target) := by
              intro c
              rw [PMF.map_comp]
              congr 1; funext es
              dsimp only [Function.comp_def, goodEntriesEvent]
              rw [isAbortedList_cons_entries_not_mem bad (mkSimEntry P qSk a pk sk c) es hmem,
                findEntryList_cons_ne (mkSimEntry P qSk a pk sk c) es
                  (by simpa [mkSimEntry_pk] using hpt)]
            simp_rw [hconst]
            exact PMF.bind_const _ _
          rw [heq]
          exact ih bad target hnotbad hfind_tl

private lemma coron_single_coin_bound (qSk : ℕ) :
    1 / (Real.exp 1 * (1 + (qSk : ℝ))) ≤
      (1 / (1 + (qSk : ℝ))) * ((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk := by
  have h := coron_true_maximizer_bound qSk
  dsimp only at h
  have hNpos : (0 : ℝ) < 1 + (qSk : ℝ) := by positivity
  have h1 : 1 - 2 * (1 / (2 * (1 + (qSk : ℝ)))) = (qSk : ℝ) / (1 + (qSk : ℝ)) := by
    field_simp; ring
  rw [h1] at h
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : 2 * (1 / (2 * Real.exp 1 * (1 + (qSk : ℝ)))) =
      1 / (Real.exp 1 * (1 + (qSk : ℝ))) := by
    field_simp
  have hrhs :
      2 * (((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk * (1 / (2 * (1 + (qSk : ℝ))))) =
        (1 / (1 + (qSk : ℝ))) * ((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk := by
    field_simp
  linarith

/-! ### Step D: Exact Real vs. Random World Probabilities -/

private lemma uniform_GT_eq_prob (B : SymmetricBilinearGroup) (qExp : B.GT) :
    (PMF.uniformOfFintype B.GT).map (fun Q => decide (Q = qExp)) true = (B.p : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single qExp]
  · simp [PMF.uniformOfFintype_apply, B.card_GT]
  · intro q hq
    simp [hq]

private lemma sim_recovery_exact (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) (b : ZMod P.B.p)
    (pkStar : PublicKey P) (skStar : SecretKey P) (st : MSSSimState P qSk)
    (hvalid : ∀ e ∈ st.entries, e.pk = pkOfSk P (e.realSk a))
    (e : SimEntry P qSk) (he : st.findEntry pkStar = some e)
    (hcoin : e.coin.val = 0) (hpk : pkStar = pkOfSk P skStar) :
    let aRec : (ZMod P.B.p)ˣ := skStar.a1 * e.x1⁻¹
    let aRecInv : ZMod P.B.p := (aRec⁻¹ : (ZMod P.B.p)ˣ)
    (aRecInv * aRecInv) • P.B.e (b • P.B.g) P.B.g =
      (b * (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p))) •
        P.B.Z := by
  dsimp only
  have hmem := findEntryList_mem_of_some he
  have hepk : e.pk = pkOfSk P (e.realSk a) := hvalid e hmem.1
  have hpk_eq : pkOfSk P skStar = pkOfSk P (e.realSk a) := by
    rw [← hpk, ← hmem.2, hepk]
  have hpk1 : (skStar.a1 : ZMod P.B.p) • P.B.g = ((e.realSk a).a1 : ZMod P.B.p) • P.B.g :=
    congrArg PublicKey.pk1 hpk_eq
  have ha1_val : (skStar.a1 : ZMod P.B.p) = ((e.realSk a).a1 : ZMod P.B.p) :=
    P.B.smul_g_injective hpk1
  have ha1 : skStar.a1 = a * e.x1 := by
    ext
    simpa [SimEntry.realSk_a1, hcoin] using ha1_val
  have haRec : skStar.a1 * e.x1⁻¹ = a := by
    rw [ha1, mul_inv_cancel_right]
  rw [haRec, map_smul, LinearMap.smul_apply, smul_smul, SymmetricBilinearGroup.e_g_g]
  congr 1; ring

private lemma real_accept_prob_eq (P : KAPREParams) (qSk : ℕ)
    (A : MSSAdversary (kapreScheme P)) (a : (ZMod P.B.p)ˣ) (b : ZMod P.B.p) :
    ProbComp.eval (mssToWdbdhi3Distinguisher P qSk A P.B.g
      (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g) ((a : ZMod P.B.p) • P.B.g)
      (((a : ZMod P.B.p) ^ 2) • P.B.g) (b • P.B.g)
      ((b * (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p))) •
        P.B.Z)) true =
      (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
        (simGoodPred P qSk) true := by
  let A_neg1 := ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g
  let A1 := (a : ZMod P.B.p) • P.B.g
  rw [mssToWdbdhi3Distinguisher_eval]
  refine (congrArg (fun μ : PMF Bool => μ true) ?_).trans
    (runWith_sim_eq_flag_of_not_aborted P qSk a (simGoodPred P qSk)
      (simGoodPred_of_aborted P qSk) (A ()) MSSSimState.empty)
  rw [PMF.map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rcases x with ⟨⟨pkStar, skStar⟩, st⟩
  have hval : ∀ e ∈ st.entries, e.pk = pkOfSk P (e.realSk a) :=
    ProbOracleComp.runWith_invariant (mssSimOraclePMF P qSk A_neg1 A1)
      (fun s => ∀ e ∈ s.entries, e.pk = pkOfSk P (e.realSk a))
      (mssSimOraclePMF_entries_valid P qSk a A_neg1) (A ())
      MSSSimState.empty (by simp) (pkStar, skStar) st hx
  dsimp only [Function.comp_def]
  rw [simGoodPred_eq]
  cases hbad :
      (st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpk_eq : pkStar = pkOfSk P skStar := by
      by_contra hne
      simp [hne] at hbad
    cases hfind : st.findEntry pkStar with
    | none => rfl
    | some e =>
        by_cases hc : e.coin.val = 0
        · have hq := sim_recovery_exact P qSk a b pkStar skStar st hval e hfind hc hpk_eq
          simp only [hc, ne_eq, not_true_eq_false, ite_false, decide_true]
          rw [hq]
          simp
        · simp [hc]
  · simp only [↓reduceIte]

private lemma random_accept_prob_eq (P : KAPREParams) (qSk : ℕ)
    (A : MSSAdversary (kapreScheme P)) (a : (ZMod P.B.p)ˣ) (b : ZMod P.B.p) :
    ((PMF.uniformOfFintype P.B.GT).bind fun Q =>
      ProbComp.eval (mssToWdbdhi3Distinguisher P qSk A P.B.g
        (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g) ((a : ZMod P.B.p) • P.B.g)
        (((a : ZMod P.B.p) ^ 2) • P.B.g) (b • P.B.g) Q)) true =
      (P.B.p : ℝ≥0∞)⁻¹ *
        (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
          (simGoodPred P qSk) true := by
  let A_neg1 := ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g
  let A1 := (a : ZMod P.B.p) • P.B.g
  simp_rw [mssToWdbdhi3Distinguisher_eval]
  rw [PMF.bind_comm, PMF.bind_apply]
  trans ((P.B.p : ℝ≥0∞)⁻¹ *
      (ProbOracleComp.runWith (mssSimOraclePMF P qSk A_neg1 A1) (A ()) MSSSimState.empty).map
        (simGoodPred P qSk) true)
  · rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rcases x with ⟨⟨pkStar, skStar⟩, st⟩
    rw [simGoodPred_eq]
    by_cases hbad :
        (st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar)) = true
    · simp only [hbad, ↓reduceIte, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, mul_zero]
    · have hbf :
          (st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar)) =
            false := Bool.eq_false_iff.mpr hbad
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      cases hfind : st.findEntry pkStar with
      | none =>
          simp only [PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero]
      | some e =>
          by_cases hc : e.coin.val = 0
          · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte, decide_true]
            have hu : ((PMF.uniformOfFintype P.B.GT).bind fun Q =>
                PMF.pure (decide (Q =
                  ((((skStar.a1 * e.x1⁻¹)⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) *
                    (((skStar.a1 * e.x1⁻¹)⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p)) •
                    P.B.e (b • P.B.g) P.B.g))) true = (P.B.p : ℝ≥0∞)⁻¹ :=
              uniform_GT_eq_prob P.B _
            rw [hu, mul_comm]
          · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, decide_false, Bool.true_eq_false,
              PMF.bind_const, PMF.pure_apply, mul_zero]
  · rw [runWith_sim_eq_flag_of_not_aborted P qSk a (simGoodPred P qSk)
      (simGoodPred_of_aborted P qSk) (A ()) MSSSimState.empty]

private lemma flag_good_prob_ge (P : KAPREParams) {qPk qSk qRk : ℕ}
    (A : MSSAdversary (kapreScheme P)) (hA : A.WithinQueries qPk qSk qRk)
    (a : (ZMod P.B.p)ˣ) :
    ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
        (mssPreGame (kapreScheme P) A true) ≤
      (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
        (simGoodPred P qSk) true := by
  have hratio_le_one := ratio_le_one qSk
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (mssOracle (kapreScheme P) ()) (mssFlagOraclePMF P qSk a)
    (relateState P qSk a) (ValidMSSState P) (validMSSState_preserve P)
    (mssOracle_step_simulation P qSk a) (A ()) PREOracleState.empty (validMSSState_empty P)
  rw [relateState_empty, PMF.pure_bind] at hsim
  rw [← hsim, PMF.map_bind, PMF.bind_apply]
  have hgame : mssPreGame (kapreScheme P) A true =
      ∑' x : (PublicKey P × SecretKey P) × PREOracleState (kapreScheme P),
        if true = (x.2.hasPk x.1.1 && !x.2.isCorrupted x.1.1 && decide (x.1.1 = pkOfSk P x.1.2))
        then ProbOracleComp.runWith (mssOracle (kapreScheme P) ()) (A ()) PREOracleState.empty x
        else 0 := by
    rw [mssPreGame_eval, kapreScheme_setup, ProbComp.eval_pure, PMF.pure_bind, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases h : x.1.1 = pkOfSk P x.1.2 <;> simp [h]
  rw [hgame, ← ENNReal.tsum_mul_left]
  refine CompleteLattice.summable.tsum_le_tsum (fun x => ?_) CompleteLattice.summable
  rcases x with ⟨⟨pkStar, skStar⟩, st⟩
  by_cases hmem : ((pkStar, skStar), st) ∈
      (ProbOracleComp.runWith (mssOracle (kapreScheme P) ()) (A ()) PREOracleState.empty).support
  · by_cases hwin :
        (st.hasPk pkStar && !st.isCorrupted pkStar && decide (pkStar = pkOfSk P skStar)) = true
    · simp only [hwin, ↓reduceIte]
      have hhas : st.hasPk pkStar = true := by
        simpa using (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwin).1 |>.1
      have hnc : st.isCorrupted pkStar = false := by
        have hnot := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwin).1).2
        simpa using hnot
      have hpk : pkStar = pkOfSk P skStar :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hwin).2
      have hval := ProbOracleComp.runWith_invariant (mssOracle (kapreScheme P) ())
        (ValidMSSState P) (validMSSState_preserve P) (A ()) PREOracleState.empty
        (validMSSState_empty P) (pkStar, skStar) st hmem
      have hq := hA () (by simp) (pkStar, skStar) st hmem
      have hbadlen : st.corrupted.length ≤ qSk := hval.2.1.le.trans hq.2.1
      have hnotbad : pkStar ∉ st.corrupted := by
        simpa [PREOracleState.isCorrupted_eq_decide] using hnc
      have hfind_some : (st.keys.find? fun y => decide (y.1 = pkStar)).isSome = true := by
        simpa [PREOracleState.hasPk_eq_isSome_find] using hhas
      have hgood_eq :
          (((relateState P qSk a st).map ((pkStar, skStar), ·)).map (simGoodPred P qSk)) true =
            (relateEntries P qSk a st.keys).map (goodEntriesEvent st.corrupted pkStar) true := by
        rw [PMF.map_comp, relateState_map]
        refine congrArg (fun f => ((relateEntries P qSk a st.keys).map f) true) ?_
        funext es
        dsimp only [Function.comp_def, goodEntriesEvent]
        rw [simGoodPred_eq, MSSSimState.findEntry_eq]
        simp only [hnotbad, decide_false, Bool.or_false]
        simp only [hpk, ne_eq, not_true_eq_false, decide_false, Bool.or_false]
        cases isAbortedList st.corrupted es <;> rfl
      rw [hgood_eq, mul_comm (ProbOracleComp.runWith _ _ _ _)]
      gcongr
      calc
        ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk
            ≤ ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ st.corrupted.length :=
              mul_le_mul' le_rfl (pow_le_pow_of_le_one (by positivity) hratio_le_one hbadlen)
        _ ≤ (relateEntries P qSk a st.keys).map (goodEntriesEvent st.corrupted pkStar) true :=
              coron_good_event_prob_ge P qSk a st.keys st.corrupted pkStar hnotbad hfind_some
    · simp [hwin]
  · have hz : ProbOracleComp.runWith (mssOracle (kapreScheme P) ()) (A ()) PREOracleState.empty
        ((pkStar, skStar), st) = 0 := by
      simpa [PMF.mem_support_iff] using hmem
    simp [hz]

private lemma real_sub_random_eq (P : KAPREParams) (qSk : ℕ)
    (A : MSSAdversary (kapreScheme P)) :
    let pGood : ℝ≥0∞ :=
      (PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind
        (fun a => (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ())
          MSSSimState.empty).map (simGoodPred P qSk)) true
    ProbComp.eval (wdbdhi3FixedRealExperiment P.B (mssToWdbdhi3Distinguisher P qSk A)) true =
      pGood ∧
    ProbComp.eval (wdbdhi3FixedRandomExperiment P.B (mssToWdbdhi3Distinguisher P qSk A)) true =
      (P.B.p : ℝ≥0∞)⁻¹ * pGood := by
  dsimp only
  constructor
  · rw [wdbdhi3FixedRealExperiment_eval, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun a => ?_
    congr 1
    rw [PMF.bind_apply]
    have hconst : ∀ b : ZMod P.B.p,
        ProbComp.eval (mssToWdbdhi3Distinguisher P qSk A P.B.g
          (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g) ((a : ZMod P.B.p) • P.B.g)
          (((a : ZMod P.B.p) ^ 2) • P.B.g) (b • P.B.g)
          ((b * (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p))) •
            P.B.Z)) true =
        (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
          (simGoodPred P qSk) true :=
      fun b => real_accept_prob_eq P qSk A a b
    simp_rw [hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · rw [wdbdhi3FixedRandomExperiment_eval, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [PMF.bind_apply]
    have hconst : ∀ b : ZMod P.B.p,
        ((PMF.uniformOfFintype P.B.GT).bind fun Q =>
          ProbComp.eval (mssToWdbdhi3Distinguisher P qSk A P.B.g
            (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g) ((a : ZMod P.B.p) • P.B.g)
            (((a : ZMod P.B.p) ^ 2) • P.B.g) (b • P.B.g) Q)) true =
        (P.B.p : ℝ≥0∞)⁻¹ *
          (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
            (simGoodPred P qSk) true :=
      fun b => random_accept_prob_eq P qSk A a b
    simp_rw [hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    ring

end CoronAnalysis

/-! ### Main Positive Security Theorem: Theorem 4.3 (`main.tex:727-732`) -/

/-- **Direct Quantitative Reduction for Theorem 4.3 (`main.tex:727-732`, MSS-PRE under 3-wDBDHI)**:
for every prime-order bilinear setup `P` and every MSS-PRE adversary `A` making at most
`(qPk, qSk, qRk)` queries, the explicit 3-wDBDHI distinguisher `mssToWdbdhi3Distinguisher P qSk A`
achieves advantage
`wdbdhi3FixedAdvantage P.B D ≥ ((p - 1) / p) · Adv_MSS(A) / (e · (1 + qSk))`.
Notice that this direct proof completely bypasses the refuted IND-1PRE-CCA/IND-2PRE-CCA theorems
and incurs zero `O_rk` aborts (no `qRk` loss). -/
theorem mssPre_reduces_to_wdbdhi3 (P : KAPREParams) {qPk qSk qRk : ℕ}
    (A : MSSAdversary (kapreScheme P)) (hA : A.WithinQueries qPk qSk qRk) :
    ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (mssPreAdvantage (kapreScheme P) A : ℝ) /
      (Real.exp 1 * (1 + (qSk : ℝ))) ≤
    (wdbdhi3FixedAdvantage P.B (mssToWdbdhi3Distinguisher P qSk A) : ℝ) := by
  have ⟨hreal, hrand⟩ := real_sub_random_eq P qSk A
  set pGood : ℝ≥0∞ :=
    (PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind
      (fun a => (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ())
        MSSSimState.empty).map (simGoodPred P qSk)) true
  have hpGood_le_one : pGood ≤ 1 := PMF.coe_le_one _ _
  have hpGood_ne_top : pGood ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpGood_le_one
  have hp_pos : (0 : ℝ) < (P.B.p : ℝ) := by exact_mod_cast P.B.prime_p.pos
  have hp_ge_one : (1 : ℝ) ≤ (P.B.p : ℝ) := by exact_mod_cast P.B.prime_p.one_le
  have hp_ne_zero : (P.B.p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr P.B.prime_p.ne_zero
  have hrealR :
      (Experiment.succProbability
        (wdbdhi3FixedRealExperiment P.B (mssToWdbdhi3Distinguisher P qSk A)) : ℝ) =
      pGood.toReal := by
    simp only [Experiment.succProbability, Game.succProbability, hreal]
    rfl
  have hrandR :
      (Experiment.succProbability
        (wdbdhi3FixedRandomExperiment P.B (mssToWdbdhi3Distinguisher P qSk A)) : ℝ) =
      (P.B.p : ℝ)⁻¹ * pGood.toReal := by
    simp only [Experiment.succProbability, Game.succProbability, hrand]
    change ((P.B.p : ℝ≥0∞)⁻¹ * pGood).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hadv :
      (wdbdhi3FixedAdvantage P.B (mssToWdbdhi3Distinguisher P qSk A) : ℝ) =
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * pGood.toReal := by
    rw [wdbdhi3FixedAdvantage_coe, hrealR, hrandR]
    have hdiff : pGood.toReal - (P.B.p : ℝ)⁻¹ * pGood.toReal =
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * pGood.toReal := by
      field_simp
    rw [hdiff, abs_of_nonneg]
    exact mul_nonneg (div_nonneg (by linarith) hp_pos.le) ENNReal.toReal_nonneg
  have hpGood_ge_enn :
      ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
          (mssPreGame (kapreScheme P) A true) ≤ pGood := by
    dsimp only [pGood]
    rw [PMF.bind_apply]
    calc
      ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
          (mssPreGame (kapreScheme P) A true)
          = (∑' a : (ZMod P.B.p)ˣ, (PMF.uniformOfFintype (ZMod P.B.p)ˣ) a) *
              (((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
                (mssPreGame (kapreScheme P) A true)) := by
              rw [PMF.tsum_coe, one_mul]
      _ = ∑' a : (ZMod P.B.p)ˣ, (PMF.uniformOfFintype (ZMod P.B.p)ˣ) a *
              (((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
                (mssPreGame (kapreScheme P) A true)) := by
              rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' a : (ZMod P.B.p)ˣ, (PMF.uniformOfFintype (ZMod P.B.p)ˣ) a *
              (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (A ()) MSSSimState.empty).map
                (simGoodPred P qSk) true := by
              refine CompleteLattice.summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable
              gcongr
              exact flag_good_prob_ge P A hA a
  have hpGood_ge_real :
      (1 / (1 + (qSk : ℝ))) * ((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk *
          (mssPreAdvantage (kapreScheme P) A : ℝ) ≤ pGood.toReal := by
    have hto := ENNReal.toReal_mono hpGood_ne_top hpGood_ge_enn
    have hadv_real :
        (mssPreGame (kapreScheme P) A true).toReal = (mssPreAdvantage (kapreScheme P) A : ℝ) :=
      (mssPreAdvantage_coe (kapreScheme P) A).symm
    have hlhs_eq :
        (((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((qSk : ℝ≥0∞) * ((qSk + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ qSk *
            (mssPreGame (kapreScheme P) A true)).toReal =
          (1 / (1 + (qSk : ℝ))) * ((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk *
            (mssPreAdvantage (kapreScheme P) A : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hadv_real]
      push_cast
      have h1 : ((qSk : ℝ) + 1)⁻¹ = 1 / (1 + (qSk : ℝ)) := by ring_nf
      rw [h1]
      ring
    rwa [hlhs_eq] at hto
  have hcoron := coron_single_coin_bound qSk
  have hAdv_nonneg : (0 : ℝ) ≤ (mssPreAdvantage (kapreScheme P) A : ℝ) := NNReal.coe_nonneg _
  have hfrac_nonneg : (0 : ℝ) ≤ (P.B.p - 1 : ℝ) / (P.B.p : ℝ) :=
    div_nonneg (by linarith) hp_pos.le
  rw [hadv]
  calc
    ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (mssPreAdvantage (kapreScheme P) A : ℝ) /
        (Real.exp 1 * (1 + (qSk : ℝ)))
        = ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) *
            ((1 / (Real.exp 1 * (1 + (qSk : ℝ)))) * (mssPreAdvantage (kapreScheme P) A : ℝ)) := by
          ring
    _ ≤ ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) *
          ((1 / (1 + (qSk : ℝ))) * ((qSk : ℝ) / (1 + (qSk : ℝ))) ^ qSk *
            (mssPreAdvantage (kapreScheme P) A : ℝ)) := by
          gcongr
    _ ≤ ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * pGood.toReal := by
          gcongr

/-- **Theorem 4.3 (`main.tex:727-732`, Master Secret Security of the Proposed KA-PRE Scheme)**:
if the 3-wDBDHI assumption holds with threshold `ε'` for an admissible class of distinguishers
closed under `mssToWdbdhi3Distinguisher P qSk`, then `kapreScheme P` is
`(qPk, qSk, qRk, ε)`-MSS-PRE secure for every `ε` with
`ε' ≤ ((p - 1) / p) · ε / (e · (1 + qSk))`. -/
theorem kapreScheme_mssPreSecure_of_wdbdhi3 (P : KAPREParams) {qPk qSk qRk : ℕ}
    {Admissible : WDBDHI3Distinguisher P.B → Prop} {ε' ε : ℝ≥0}
    (hhard : IsWDBDHI3Hard P.B Admissible ε')
    (hadm : ∀ A : MSSAdversary (kapreScheme P), A.WithinQueries qPk qSk qRk →
      Admissible (mssToWdbdhi3Distinguisher P qSk A))
    (hε : (ε' : ℝ) ≤ ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (ε : ℝ) /
      (Real.exp 1 * (1 + (qSk : ℝ)))) :
    IsMSSPreSecure (kapreScheme P) qPk qSk qRk ε := by
  intro A hA
  have hred := mssPre_reduces_to_wdbdhi3 P A hA
  have hDlt : (wdbdhi3FixedAdvantage P.B (mssToWdbdhi3Distinguisher P qSk A) : ℝ) < (ε' : ℝ) := by
    exact_mod_cast hhard _ (hadm A hA)
  have hlt :
      ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (mssPreAdvantage (kapreScheme P) A : ℝ) /
        (Real.exp 1 * (1 + (qSk : ℝ))) <
      ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (ε : ℝ) / (Real.exp 1 * (1 + (qSk : ℝ))) :=
    lt_of_le_of_lt hred (lt_of_lt_of_le hDlt hε)
  have hp2 : (2 : ℝ) ≤ (P.B.p : ℝ) := by exact_mod_cast P.B.prime_p.two_le
  have hpos_coeff :
      (0 : ℝ) < ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) / (Real.exp 1 * (1 + (qSk : ℝ))) := by
    apply div_pos
    · exact div_pos (by linarith) (by linarith)
    · positivity
  have hmul :
      ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) / (Real.exp 1 * (1 + (qSk : ℝ))) *
        (mssPreAdvantage (kapreScheme P) A : ℝ) <
      ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) / (Real.exp 1 * (1 + (qSk : ℝ))) * (ε : ℝ) := by
    have h1 :
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (mssPreAdvantage (kapreScheme P) A : ℝ) /
          (Real.exp 1 * (1 + (qSk : ℝ))) =
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) / (Real.exp 1 * (1 + (qSk : ℝ))) *
          (mssPreAdvantage (kapreScheme P) A : ℝ) := by ring
    have h2 :
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) * (ε : ℝ) / (Real.exp 1 * (1 + (qSk : ℝ))) =
        ((P.B.p - 1 : ℝ) / (P.B.p : ℝ)) / (Real.exp 1 * (1 + (qSk : ℝ))) * (ε : ℝ) := by ring
    rwa [h1, h2] at hlt
  exact_mod_cast (mul_lt_mul_iff_right₀ hpos_coeff).mp hmul

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Concrete 10-bit binary vector message `m₀ = 0 ∈ (ZMod 2)^10`. -/
@[expose] def concreteM0 : Fin 10 → ZMod 2 := 0

/-- Concrete 10-bit binary vector message `m₁ = (1, …, 1) ∈ (ZMod 2)^10`. -/
@[expose] def concreteM1 : Fin 10 → ZMod 2 := fun _ => 1

/-- `concreteM0 ≠ concreteM1`. -/
theorem concreteM0_ne_concreteM1 : concreteM0 ≠ concreteM1 := by
  intro h
  have h0 : concreteM0 0 = concreteM1 0 := congrFun h 0
  revert h0
  decide

/-- Concrete intended-domain parameter bundle over the prime-order bilinear group `ZMod 23`
(`p = 23 ≥ 7`), `n = 10` file types (matching Section 3.2.3), binary vector message space
`M = Fin 10 → ZMod 2`, and a **collision-free (injective)** hash function `H₁` packing
`(k.val + 23 * x.val) < 529 < 2^10` into its 10-bit binary expansion. -/
abbrev concreteParams23 : KAPREParams where
  B := zmodBilinearGroup 23 (by decide)
  n := 10
  n_pos := by decide
  d := (2 : ZMod 23)
  d_ne_zero := by decide
  u := (3 : ZMod 23)
  u_ne_zero := by decide
  v := (5 : ZMod 23)
  v_ne_zero := by decide
  w := (7 : ZMod 23)
  w_ne_zero := by decide
  M := Fin 10 → ZMod 2
  xor_self := by
    intro m
    ext i
    have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    exact hz (m i)
  H := fun x m => x + ∑ i : Fin 10, if m i = 1 then (2 ^ i.val : ZMod 23) else 0
  H₁ := fun (k : ZMod 23) (x : ZMod 23) i =>
    if Nat.testBit (k.val + 23 * x.val) i.val then 1 else 0

/-- The hash function `H₁` in `concreteParams23` is strictly injective (zero hash collisions). -/
theorem concreteParams23_H1_injective :
    Function.Injective (fun p : concreteParams23.B.GT × concreteParams23.B.G =>
      concreteParams23.H₁ p.1 p.2) := by
  rintro ⟨(k1 : ZMod 23), (x1 : ZMod 23)⟩ ⟨(k2 : ZMod 23), (x2 : ZMod 23)⟩ h
  have hlt1 : k1.val + 23 * x1.val < 2 ^ 10 := by
    have hk := k1.val_lt
    have hx := x1.val_lt
    omega
  have hlt2 : k2.val + 23 * x2.val < 2 ^ 10 := by
    have hk := k2.val_lt
    have hx := x2.val_lt
    omega
  have hcode : k1.val + 23 * x1.val = k2.val + 23 * x2.val := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < 10
    · have hi' := congrFun h ⟨i, hi⟩
      dsimp only [concreteParams23] at hi'
      cases hb1 : Nat.testBit (k1.val + 23 * x1.val) i <;>
        cases hb2 : Nat.testBit (k2.val + 23 * x2.val) i <;>
        simp [hb1, hb2] at hi' ⊢
    · have h1 : Nat.testBit (k1.val + 23 * x1.val) i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : Nat.testBit (k2.val + 23 * x2.val) i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  have hk1 := k1.val_lt
  have hk2 := k2.val_lt
  have hkv : k1.val = k2.val := by omega
  have hxv : x1.val = x2.val := by omega
  exact Prod.ext (ZMod.val_injective 23 hkv) (ZMod.val_injective 23 hxv)

/-- Simple valid MSS-PRE adversary on `concreteParams23` making `(qPk = 1, qSk = 0, qRk = 0)`
queries (witnessing non-vacuity of the MSS-PRE hypotheses in Theorems 2.1 and 4.3). -/
def concreteMSSWitness : MSSAdversary (kapreScheme concreteParams23) :=
  fun _ => do
    let pk : PublicKey concreteParams23 ←
      ProbOracleComp.query (spec := mssSpec (kapreScheme concreteParams23)) (MSSQuery.pk (0 : ℕ))
    pure (pk, ⟨1, 0, 0⟩)

/-- `concreteMSSWitness` satisfies `WithinQueries 1 0 0`. -/
theorem concreteMSSWitness_withinQueries :
    concreteMSSWitness.WithinQueries 1 0 0 := by
  intro par _ res st h
  dsimp only [concreteMSSWitness] at h
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, mssOracle_pk] at h
  obtain ⟨⟨pk, stA⟩, hstep, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨⟨pk', sk'⟩, _, heqA⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  dsimp only at heqA
  injection heqA with hpk hstA
  subst pk; subst stA
  rw [ProbOracleComp.runWith_pure] at hcont
  have hcont' := (PMF.mem_support_pure_iff _ _).mp hcont
  have hst := congrArg Prod.snd hcont'
  dsimp only at hst
  subst st
  simp

/-- **Joint Non-Vacuity Theorem**: on the concrete intended-domain setup `concreteParams23`
(`p = 23 ≥ 7`, `n = 10`, `M = (ZMod 2)^10`, injective `H₁`, `m₀ ≠ m₁`), all core hypotheses and
theorems across Sections 2–4 hold simultaneously without vacuity:
* `kapreScheme concreteParams23` is correct (Section 3.3);
* `H₁` is strictly injective (zero hash collisions);
* `ind1PreCcaAttack` is valid and achieves exact IND-1PRE-CCA advantage `1 / 2` (refuting
  Theorem 4.2);
* `ind2PreCcaAttackHonest` is valid and achieves exact IND-2PRE-CCA advantage `1 / 2` (refuting
  Theorem 4.1);
* the Section 4.2 reduction bound is strictly positive (`0 < 1/(2e) - 1/23`) while
  `paperInd1ReductionOnAttack` achieves `0`;
* `concreteMSSWitness` satisfies `WithinQueries 1 0 0` and obeys both Theorem 2.1
  (`mssPre_reduces_to_ind1PreCca`) and Theorem 4.3 (`mssPre_reduces_to_wdbdhi3`). -/
theorem concreteParams23_nonvacuous :
    (kapreScheme concreteParams23).IsCorrect ∧
    concreteM0 ≠ concreteM1 ∧
    Function.Injective (fun p : concreteParams23.B.GT × concreteParams23.B.G =>
      concreteParams23.H₁ p.1 p.2) ∧
    (ind1PreCcaAttack concreteParams23 concreteM0 concreteM1).IsValid 1 0 0 1 ∧
    ind1PreCcaAdvantage (kapreScheme concreteParams23)
      (ind1PreCcaAttack concreteParams23 concreteM0 concreteM1) = 1 / 2 ∧
    (ind2PreCcaAttackHonest concreteParams23 concreteM0 concreteM1).IsValid 2 0 0 1 1 ∧
    ind2PreCcaAdvantage (kapreScheme concreteParams23)
      (ind2PreCcaAttackHonest concreteParams23 concreteM0 concreteM1) = 1 / 2 ∧
    (0 : ℝ) < (1 / 2 : ℝ) / (Real.exp 1 * (1 + (0 : ℕ))) -
      (1 : ℕ) / (concreteParams23.B.p : ℝ) ∧
    concreteMSSWitness.WithinQueries 1 0 0 :=
  ⟨kapreScheme_isCorrect concreteParams23,
   concreteM0_ne_concreteM1,
   concreteParams23_H1_injective,
   ind1PreCcaAttack_isValid concreteParams23 concreteM0 concreteM1,
   ind1PreCcaAttack_advantage concreteParams23 concreteM0_ne_concreteM1,
   ind2PreCcaAttackHonest_isValid concreteParams23 concreteM0 concreteM1,
   ind2PreCcaAttackHonest_advantage concreteParams23 concreteM0_ne_concreteM1,
   paperInd1Reduction_violates_bound (p := 23) (by decide),
   concreteMSSWitness_withinQueries⟩

end Papers.arxiv_2410_08120
