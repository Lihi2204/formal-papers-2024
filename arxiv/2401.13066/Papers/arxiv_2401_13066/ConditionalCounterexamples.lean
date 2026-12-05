module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Predictors

import Mathlib.Computability.Halting
import Mathlib.Tactic
import Papers.arxiv_2401_13066.ConditionalBounds

/-!
# Section 2 (Part III): Zero-Denominator Counterexamples and Theorem 4

Formalizes the computability counterexamples for conditional probabilities in Lenhart K. Schubert,
*Predictability and Randomness* (`arXiv:2401.13066v1`), Section 2:

- **Theorem 3 (zero-denominator failure)** (`condUpperBound_ratio_not_tendsto_at_zero_denom`,
  `condUpperBound_not_decrementable_at_zero_denom`): at zero denominator
  `1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) = 0`, the naive quotient need not converge
  to `condUpperBound p v w`, and in general no computable antitone sequence `g ((v, w), n)` can
  converge to `condUpperBound p v w` on all `v` and nonempty `w`.
- **Theorem 4** (`not_incrementable_condProb1`, `not_incrementable_condProb2`): neither second-
  interpretation conditional probability `condProb1 p x y = p(xy)/p(x)` nor the non-premature-
  halting conditional probability `condProb2 p x y` is in general approachable from below.

## Source correspondence

- `main.tex`:
  - Theorem 3 (`main.tex:619-632`)
  - Theorem 4 (`main.tex:650-689`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology

/-! ### Private List, Halting, and Computability Helpers -/

private noncomputable def boolInd (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable _) 1 0

private lemma boolInd_of_pos {P : Prop} (h : P) : boolInd P = 1 := by
  dsimp only [boolInd]; split_ifs; rfl

private lemma boolInd_of_neg {P : Prop} (h : ¬ P) : boolInd P = 0 := by
  dsimp only [boolInd]; split_ifs; rfl

private lemma boolInd_bounds (P : Prop) : 0 ≤ boolInd P ∧ boolInd P ≤ 1 := by
  dsimp only [boolInd]; split_ifs <;> norm_num

private lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β} (hp : Computable p) (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ if p a then f a else g a :=
  (Computable.cond hp hf hg).of_eq fun a ↦ Bool.cond_eq_ite (p a) (f a) (g a)

private lemma primrec_list_replicate_const (b : Bool) :
    Primrec fun n : ℕ ↦ List.replicate n b := by
  refine (Primrec.nat_rec₁ ([] : List Bool)
    (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ← ih]

private lemma list_all_eq_iff_eq_replicate (l : List Bool) (b : Bool) :
    l.all (· == b) = true ↔ l = List.replicate l.length b := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, List.length_cons,
      List.replicate_succ, List.cons.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mpr h2⟩⟩

private lemma computable_list_all_eq (b : Bool) :
    Computable fun l : List Bool ↦ l.all (· == b) := by
  have hpred : PrimrecPred fun l : List Bool ↦ l = List.replicate l.length b :=
    Primrec.eq.comp Primrec.id ((primrec_list_replicate_const b).comp Primrec.list_length)
  exact hpred.decide.to_comp.of_eq fun l ↦ by
    by_cases h : l.all (· == b)
    · simp only [h, decide_eq_true_eq]
      exact (list_all_eq_iff_eq_replicate l b).mp h
    · simp only [h, decide_eq_false_iff_not]
      exact mt (list_all_eq_iff_eq_replicate l b).mpr h

private lemma computable_rat_range_sum {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → ℕ → ℚ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ j ∈ Finset.range (f a), g a j := by
  refine (Computable.nat_rec hf (Computable.const 0)
    (Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction f a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ← ih]

private def diagHalting (n : ℕ) : Prop :=
  ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom

private lemma primrec_ofNat_code : Primrec (Denumerable.ofNat Nat.Partrec.Code) :=
  Primrec.encode_iff.mp
    (Primrec.id.of_eq fun n : ℕ ↦ (Denumerable.encode_ofNat (α := Nat.Partrec.Code) n).symm)

private lemma not_rePred_compl_diagHalting : ¬ REPred fun n : ℕ ↦ ¬ diagHalting n := by
  intro hre
  refine ComputablePred.halting_problem_not_re 0
    ((hre.comp (Primrec.encode (α := Nat.Partrec.Code)).to_comp).of_eq fun c ↦ ?_)
  dsimp only [diagHalting]; rw [Denumerable.ofNat_encode]

private lemma evaln_zero_isSome_mono {s₁ s₂ n : ℕ} (hs : s₁ ≤ s₂)
    (h : (Nat.Partrec.Code.evaln s₁ (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome = true) :
    (Nat.Partrec.Code.evaln s₂ (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hs hy⟩

private lemma evaln_zero_isSome_iff_diagHalting (n : ℕ) :
    (∃ s : ℕ, (Nat.Partrec.Code.evaln s
      (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome = true) ↔ diagHalting n := by
  simp only [Option.isSome_iff_exists, Nat.Partrec.Code.evaln_complete, diagHalting,
    Part.dom_iff_mem]
  exact ⟨fun ⟨s, y, hy⟩ ↦ ⟨y, s, hy⟩, fun ⟨y, s, hy⟩ ↦ ⟨s, y, hy⟩⟩

private lemma computable_evaln_zero :
    Computable fun sn : ℕ × ℕ ↦
      (Nat.Partrec.Code.evaln sn.1 (Denumerable.ofNat Nat.Partrec.Code sn.2) 0).isSome :=
  (Primrec.option_isSome.comp
    (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.fst.pair (primrec_ofNat_code.comp Primrec.snd)).pair
        (Primrec.const 0)))).to_comp

private lemma rePred_exists_of_computablePred {P : ℕ → ℕ → Prop}
    (hP : ComputablePred fun mn : ℕ × ℕ ↦ P mn.1 mn.2) : REPred fun m ↦ ∃ n, P m n := by
  classical
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hP
  have hdom : ∀ m : ℕ, (Nat.rfind (fun n ↦ (Part.some (f (m, n)) : Part Bool))).Dom ↔
      ∃ n : ℕ, P m n := by
    intro m
    let p : ℕ →. Bool := fun n ↦ Part.some (f (m, n))
    change (Nat.rfind p).Dom ↔ _
    rw [Nat.rfind_dom]
    refine ⟨fun ⟨n, hn, _⟩ ↦ ?_, fun hex ↦ ?_⟩
    · simp only [p, Part.mem_some_iff] at hn
      exact ⟨n, (congr_fun hfeq (m, n)).mpr hn.symm⟩
    · have hex' : ∃ n, true ∈ p n := by
        obtain ⟨n, hn⟩ := hex
        exact ⟨n, by simp [p, (congr_fun hfeq (m, n)).mp hn]⟩
      exact ⟨Nat.find hex', Nat.find_spec hex', fun {k} _ ↦ by simp [p]⟩
  exact (Partrec.rfind hf.partrec.to₂).dom_re.of_eq hdom

private lemma rePred_exists_rat_rel {f g : ℕ × ℕ → ℚ} (hf : Computable f) (hg : Computable g) :
    REPred fun m : ℕ ↦ ∃ n : ℕ, f (m, n) < g (m, n) := by
  obtain ⟨flt, hflt, hflt_eq⟩ :=
    ComputablePred.computable_iff.mp Computability.computablePred_rat_lt
  exact rePred_exists_of_computablePred (ComputablePred.computable_iff.mpr
    ⟨fun mn ↦ flt (f mn, g mn), hflt.comp (hf.pair hg),
      funext fun mn ↦ congrArg (fun pred : ℚ × ℚ → Prop ↦ pred (f mn, g mn)) hflt_eq⟩)

/-! ### Theorem 3: Zero-Denominator Counterexamples -/

/-- At zero denominator `1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) = 0`, the naive
approximating quotient `(1 - ∑_{i=1}^{|vw|} gp(vw(i)^-, n)) / (1 - ∑_{i=1}^{|v|} gp(v(i)^-, n))`
for an underlying sequence `gp` of an incrementable predictor `p` need not converge to
`condUpperBound p v w` (here `0 / 0 = 0` while the quotient is constantly `1`). -/
theorem condUpperBound_ratio_not_tendsto_at_zero_denom :
    ∃ (p : List Bool → ℝ) (gp : List Bool × ℕ → ℚ) (v w : List Bool),
      IsIncrementablePredictor p ∧
      Underlies gp p ∧
      1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i) = 0 ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          (1 - ∑ i ∈ Finset.Icc 1 (v ++ w).length, (gp (prefixFlip (v ++ w) i, n) : ℝ)) /
            (1 - ∑ i ∈ Finset.Icc 1 v.length, (gp (prefixFlip v i, n) : ℝ)))
        atTop (𝓝 (condUpperBound p v w)) := by
  let p : List Bool → ℝ := fun x ↦ if x.all (· == true) then 1 else 0
  let gp : List Bool × ℕ → ℚ := fun xn ↦
    if xn.1.all (· == true) then 1 - 1 / ((xn.2 : ℚ) + 2) else 0
  have hp_pred : IsPredictor p := by
    refine isPredictor_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [p]; split_ifs <;> norm_num
    · have h0 : (x ++ [false]).all (· == true) = false := by simp
      have h1 : (x ++ [true]).all (· == true) = x.all (· == true) := by simp
      dsimp only [p]; rw [h0, h1]; cases x.all (· == true) <;> norm_num
  have hgp_comp : Computable gp :=
    computable_ite ((computable_list_all_eq true).comp Computable.fst)
      (Computability.computable_rat_sub.comp (Computable.const 1)
        (Computability.computable_rat_div.comp (Computable.const 1)
          (Computability.computable_rat_add.comp
            (Computability.computable_rat_ofNat.comp Computable.snd) (Computable.const 2))))
      (Computable.const 0)
  have hgp_under : Underlies gp p := by
    refine underlies_iff.mpr ⟨hgp_comp, fun x n ↦ ?_, fun x m n hmn ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [gp]; split_ifs
      · have hle : (1 : ℚ) / ((n : ℚ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (0 : ℚ) ≤ n by positivity]
        exact ⟨sub_nonneg.mpr hle, sub_le_self 1 (by positivity)⟩
      · norm_num
    · dsimp only [gp]; split_ifs
      · linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (m : ℚ) + 2)
          (by exact_mod_cast Nat.add_le_add_right hmn 2 : (m : ℚ) + 2 ≤ (n : ℚ) + 2)]
      · exact le_rfl
    · dsimp only [gp, p]; split_ifs
      · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        have hcast : (fun n : ℕ ↦ ((1 - 1 / ((n : ℚ) + 2) : ℚ) : ℝ)) =
            fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹ := by funext n; push_cast; rw [one_div]
        rw [hcast]; simpa using tendsto_const_nhds.sub ht
      · simp
  refine ⟨p, gp, [false], [false],
    isIncrementablePredictor_iff.mpr ⟨hp_pred, isIncrementable_iff.mpr ⟨gp, hgp_under⟩⟩,
    hgp_under, by simp [p, Finset.Icc_self], ?_⟩
  have hub : condUpperBound p [false] [false] = 0 := by
    rw [condUpperBound_def]; simp [p, Finset.Icc_self]
  have hratio : ∀ n : ℕ,
      (1 - ∑ i ∈ Finset.Icc 1 (([false] ++ [false]) : List Bool).length,
          (gp (prefixFlip ([false] ++ [false]) i, n) : ℝ)) /
        (1 - ∑ i ∈ Finset.Icc 1 ([false] : List Bool).length,
          (gp (prefixFlip [false] i, n) : ℝ)) = 1 := fun n ↦ by
    have hden : 1 - ∑ i ∈ Finset.Icc 1 ([false] : List Bool).length,
        (gp (prefixFlip [false] i, n) : ℝ) = ((n : ℝ) + 2)⁻¹ := by
      simp only [List.length_singleton, Finset.Icc_self, Finset.sum_singleton,
        prefixFlip_apply, List.take_succ_cons, List.take_zero, flipLast_singleton,
        Bool.not_false, gp, List.all_cons, beq_self_eq_true, List.all_nil, Bool.and_self,
        ↓reduceIte, Rat.cast_sub, Rat.cast_one, one_div]
      push_cast; ring
    have hnum : 1 - ∑ i ∈ Finset.Icc 1 (([false] ++ [false]) : List Bool).length,
        (gp (prefixFlip ([false] ++ [false]) i, n) : ℝ) = ((n : ℝ) + 2)⁻¹ := by
      rw [show (([false] ++ [false]) : List Bool).length = 2 from rfl,
        show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
      have h1 : prefixFlip ([false] ++ [false]) 1 = [true] := by simp
      have h2 : prefixFlip ([false] ++ [false]) 2 = [false, true] := by
        rw [prefixFlip_apply]; change flipLast [false, false] = [false, true]
        rw [flipLast_def]; dsimp only; rw [flipLast_singleton]; rfl
      rw [h1, h2]
      have hgp1 : (gp ([true], n) : ℝ) = 1 - ((n : ℝ) + 2)⁻¹ := by
        simp only [gp, List.all_cons, beq_self_eq_true, List.all_nil, Bool.and_self, ↓reduceIte,
          Rat.cast_sub, one_div]; push_cast; ring
      have hgp2 : (gp ([false, true], n) : ℝ) = 0 := by simp [gp]
      rw [hgp1, hgp2]; ring
    rw [hnum, hden]; exact div_self (inv_ne_zero (by positivity))
  rw [hub]; simp only [hratio]; intro h
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h01

private def haltStepBound (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (Nat.Partrec.Code.evaln (haltStepBound m n)
        (Denumerable.ofNat Nat.Partrec.Code m) 0).isSome then
      haltStepBound m n
    else n + 1

private lemma computable_haltStepBound : Computable₂ haltStepBound := by
  have hstep : Computable₂ fun (mn : ℕ × ℕ) (p : ℕ × ℕ) ↦
      if (Nat.Partrec.Code.evaln p.2 (Denumerable.ofNat Nat.Partrec.Code mn.1) 0).isSome then
        p.2
      else p.1 + 1 :=
    Computable₂.mk <| computable_ite
      (computable_evaln_zero.comp
        ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.snd)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
  refine Computable₂.mk <|
    (Computable.nat_rec Computable.snd (Computable.const 0) hstep).of_eq fun mn ↦ ?_
  induction mn.2 with | zero => rfl | succ k ih => simp [haltStepBound, ih]

private lemma haltStepBound_le (m n : ℕ) : haltStepBound m n ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    dsimp only [haltStepBound]; split_ifs
    · exact (haltStepBound_le m k).trans (Nat.le_succ k)
    · exact le_rfl

private lemma haltStepBound_mono (m : ℕ) : Monotone (haltStepBound m) :=
  monotone_nat_of_le_succ fun n ↦ by
    dsimp only [haltStepBound]; split_ifs
    · exact le_rfl
    · exact (haltStepBound_le m n).trans (Nat.le_succ n)

private lemma haltStepBound_eq_self {m N : ℕ}
    (h : ∀ k < N, (Nat.Partrec.Code.evaln k
      (Denumerable.ofNat Nat.Partrec.Code m) 0).isSome = false) :
    ∀ n ≤ N, haltStepBound m n = n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [haltStepBound]
    rw [ih (Nat.le_of_succ_le hn), h k hn]; rfl

private lemma haltStepBound_eq_find_of_ge {m : ℕ} (hm : diagHalting m) :
    ∀ n, Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm) ≤ n →
      haltStepBound m n = Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm) := by
  intro n hn
  induction hn with
  | refl =>
    exact haltStepBound_eq_self (fun k hk ↦ Bool.eq_false_iff.mpr
      (Nat.find_min ((evaln_zero_isSome_iff_diagHalting m).mpr hm) hk)) _ le_rfl
  | @step k _ ih =>
    dsimp only [haltStepBound]
    rw [ih, Nat.find_spec ((evaln_zero_isSome_iff_diagHalting m).mpr hm)]; rfl

private def haltApprox (mn : ℕ × ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ (mn.1 + 1) * (1 - (2 : ℚ)⁻¹ ^ haltStepBound mn.1 mn.2)

private lemma computable_haltApprox : Computable haltApprox :=
  Computability.computable_rat_mul.comp
    (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Computable.succ.comp Computable.fst))
    (Computability.computable_rat_sub.comp (Computable.const 1)
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (computable_haltStepBound.comp Computable.fst Computable.snd)))

private lemma haltApprox_bounds (m n : ℕ) : 0 ≤ haltApprox (m, n) ∧ haltApprox (m, n) ≤ 1 :=
  ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))),
    (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))).trans
      (pow_le_one₀ (by positivity) (by norm_num))⟩

private lemma haltApprox_mono (m : ℕ) : Monotone fun n : ℕ ↦ haltApprox (m, n) := fun _ _ h ↦
  mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (haltStepBound_mono m h))
      1)
    (by positivity)

private noncomputable def haltSup (m : ℕ) : ℝ :=
  @dite ℝ (diagHalting m) (Classical.propDecidable _)
    (fun hm ↦ (2 : ℝ)⁻¹ ^ (m + 1) *
      (1 - (2 : ℝ)⁻¹ ^ Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm)))
    (fun _ ↦ (2 : ℝ)⁻¹ ^ (m + 1))

private lemma haltSup_eq_pos {m : ℕ} (hm : diagHalting m) :
    haltSup m = (2 : ℝ)⁻¹ ^ (m + 1) *
      (1 - (2 : ℝ)⁻¹ ^ Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm)) := by
  dsimp only [haltSup]; split_ifs; rfl

private lemma haltSup_eq_neg {m : ℕ} (hm : ¬ diagHalting m) :
    haltSup m = (2 : ℝ)⁻¹ ^ (m + 1) := by
  dsimp only [haltSup]; split_ifs; rfl

private lemma haltSup_bounds (m : ℕ) : 0 ≤ haltSup m ∧ haltSup m ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
  by_cases hm : diagHalting m
  · rw [haltSup_eq_pos hm]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))),
      mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))⟩
  · rw [haltSup_eq_neg hm]; exact ⟨by positivity, le_rfl⟩

private lemma haltSup_lt_of_diagHalting {m : ℕ} (hm : diagHalting m) :
    haltSup m < (2 : ℝ)⁻¹ ^ (m + 1) := by
  rw [haltSup_eq_pos hm]
  have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm) := by
    positivity
  nlinarith

private lemma haltApprox_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (haltApprox (m, n) : ℝ)) atTop (𝓝 (haltSup m)) := by
  by_cases hm : diagHalting m
  · rw [haltSup_eq_pos hm]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨Nat.find ((evaln_zero_isSome_iff_diagHalting m).mpr hm), fun n hn ↦ ?_⟩)
    dsimp only [haltApprox]; rw [haltStepBound_eq_find_of_ge hm n hn]; push_cast; rfl
  · have hcongr : (fun n : ℕ ↦ (haltApprox (m, n) : ℝ)) =
        fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ n) := by
      funext n; dsimp only [haltApprox]
      rw [haltStepBound_eq_self (fun k _ ↦ Bool.eq_false_iff.mpr fun hk ↦
        hm ((evaln_zero_isSome_iff_diagHalting m).mp ⟨k, hk⟩)) n le_rfl]
      push_cast; rfl
    rw [hcongr, haltSup_eq_neg hm]
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * (1 - (2 : ℝ)⁻¹ ^ n)) atTop
        (𝓝 ((2 : ℝ)⁻¹ ^ (m + 1) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
    simpa only [sub_zero, mul_one] using hmul

private def haltRevKind : List Bool → ℕ
  | [] => 1
  | false :: t =>
    if t.all (· == false) then 1
    else match t with | true :: u => if u.all (· == false) then 3 else 0 | _ => 0
  | true :: t =>
    if t.all (· == false) then 2
    else match t with | false :: true :: u => if u.all (· == false) then 4 else 0 | _ => 0

private lemma computable_haltRevKind : Computable haltRevKind := by
  have hopt (b : Bool) : Computable fun o : Option Bool ↦ o == some b :=
    (Primrec.eq.comp Primrec.id (Primrec.const (some b))).decide.to_comp.of_eq fun o ↦ by
      cases o with | none => simp | some a => cases a <;> cases b <;> simp
  have hnone : Computable fun o : Option Bool ↦ o == (none : Option Bool) :=
    (Primrec.eq.comp Primrec.id (Primrec.const (none : Option Bool))).decide.to_comp.of_eq
      fun o ↦ by cases o <;> simp
  have hhead : Computable (List.head? : List Bool → Option Bool) := Primrec.list_head?.to_comp
  have htail : Computable (List.tail : List Bool → List Bool) := Primrec.list_tail.to_comp
  have hall : Computable fun r : List Bool ↦ r.all (· == false) := computable_list_all_eq false
  have hfb : Computable fun r : List Bool ↦
      if r.tail.all (· == false) then 1
      else if r.tail.head? == some true && r.tail.tail.all (· == false) then 3 else 0 :=
    computable_ite (hall.comp htail) (Computable.const 1)
      (computable_ite (Primrec.and.to_comp.comp ((hopt true).comp (hhead.comp htail))
        (hall.comp (htail.comp htail))) (Computable.const 3) (Computable.const 0))
  have htb : Computable fun r : List Bool ↦
      if r.tail.all (· == false) then 2
      else if r.tail.head? == some false && r.tail.tail.head? == some true &&
          r.tail.tail.tail.all (· == false) then 4 else 0 :=
    computable_ite (hall.comp htail) (Computable.const 2)
      (computable_ite (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp ((hopt false).comp (hhead.comp htail))
          ((hopt true).comp (hhead.comp (htail.comp htail))))
        (hall.comp (htail.comp (htail.comp htail)))) (Computable.const 4) (Computable.const 0))
  refine (computable_ite (hnone.comp hhead) (Computable.const 1)
    (computable_ite ((hopt false).comp hhead) hfb htb)).of_eq fun r ↦ ?_
  cases r with
  | nil => rfl
  | cons b t =>
    cases b <;> cases t with
    | nil => rfl
    | cons b2 u =>
      cases b2 with
      | false =>
        cases u with
        | nil => rfl
        | cons b3 _ => cases b3 <;> rfl
      | true => rfl

private noncomputable def zeroDenomPred (x : List Bool) : ℝ :=
  match haltRevKind x.reverse with
  | 1 | 2 => (2 : ℝ)⁻¹ ^ x.length
  | 3 => (2 : ℝ)⁻¹ ^ (x.length - 1)
  | 4 => haltSup (x.length - 3)
  | _ => 0

private def zeroDenomApprox (xn : List Bool × ℕ) : ℚ :=
  match haltRevKind xn.1.reverse with
  | 1 | 2 => (2 : ℚ)⁻¹ ^ xn.1.length
  | 3 => (2 : ℚ)⁻¹ ^ (xn.1.length - 1)
  | 4 => haltApprox (xn.1.length - 3, xn.2)
  | _ => 0

private lemma computable_zeroDenomApprox : Computable zeroDenomApprox := by
  have hk : Computable fun xn : List Bool × ℕ ↦ haltRevKind xn.1.reverse :=
    computable_haltRevKind.comp (Primrec.list_reverse.to_comp.comp Computable.fst)
  have heq (k : ℕ) : Computable fun xn : List Bool × ℕ ↦ decide (haltRevKind xn.1.reverse = k) :=
    (Primrec.eq.comp Primrec.id (Primrec.const k)).decide.to_comp.comp hk
  have h1 : Computable fun xn : List Bool × ℕ ↦ (2 : ℚ)⁻¹ ^ xn.1.length :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.list_length.to_comp.comp Computable.fst)
  have h3 : Computable fun xn : List Bool × ℕ ↦ (2 : ℚ)⁻¹ ^ (xn.1.length - 1) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.pred.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst))
  have h4 : Computable fun xn : List Bool × ℕ ↦ haltApprox (xn.1.length - 3, xn.2) :=
    computable_haltApprox.comp
      ((Primrec.nat_sub.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)
        (Computable.const 3)).pair Computable.snd)
  refine (computable_ite (Primrec.or.to_comp.comp (heq 1) (heq 2)) h1
    (computable_ite (heq 3) h3 (computable_ite (heq 4) h4 (Computable.const 0)))).of_eq fun xn ↦ ?_
  dsimp only [zeroDenomApprox]
  cases haltRevKind xn.1.reverse with
  | zero => simp
  | succ k => match k with | 0 | 1 | 2 | 3 => simp | _ + 4 => simp

private lemma zeroDenomPred_of_0 {x : List Bool} (h : haltRevKind x.reverse = 0) :
    zeroDenomPred x = 0 := by dsimp only [zeroDenomPred]; rw [h]; rfl

private lemma zeroDenomPred_of_1_2 {x : List Bool}
    (h : haltRevKind x.reverse = 1 ∨ haltRevKind x.reverse = 2) :
    zeroDenomPred x = (2 : ℝ)⁻¹ ^ x.length := by
  rcases h with h | h <;> simp [zeroDenomPred, h]

private lemma zeroDenomPred_of_3 {x : List Bool} (h : haltRevKind x.reverse = 3) :
    zeroDenomPred x = (2 : ℝ)⁻¹ ^ (x.length - 1) := by dsimp only [zeroDenomPred]; rw [h]; rfl

private lemma zeroDenomPred_of_4 {x : List Bool} (h : haltRevKind x.reverse = 4) :
    zeroDenomPred x = haltSup (x.length - 3) := by dsimp only [zeroDenomPred]; rw [h]; rfl

private lemma haltRevKind_eq_one_of_all_false {r : List Bool} (h : r.all (· == false) = true) :
    haltRevKind r = 1 := by
  cases r with
  | nil => rfl
  | cons b t =>
    cases b
    · change (if t.all (· == false) then 1 else _) = 1
      rw [show t.all (· == false) = true from h]; rfl
    · simp at h

private lemma zeroDenomPred_nonneg_le_one (x : List Bool) :
    0 ≤ zeroDenomPred x ∧ zeroDenomPred x ≤ 1 := by
  dsimp only [zeroDenomPred]
  cases haltRevKind x.reverse with
  | zero => norm_num
  | succ k =>
    match k with
    | 0 | 1 | 2 => exact ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
    | 3 => exact ⟨(haltSup_bounds _).1,
        (haltSup_bounds _).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
    | _ + 4 => norm_num

private lemma isPredictor_zeroDenomPred : IsPredictor zeroDenomPred := by
  refine isPredictor_iff.mpr ⟨zeroDenomPred_nonneg_le_one, fun x ↦ ?_⟩
  have h0_rev : (x ++ [false]).reverse = false :: x.reverse := by simp
  have h1_rev : (x ++ [true]).reverse = true :: x.reverse := by simp
  by_cases h1 : x.reverse.all (· == false) = true
  · have h0k : haltRevKind (x ++ [false]).reverse = 1 := by
      rw [h0_rev]; change (if x.reverse.all (· == false) then 1 else _) = 1; rw [h1]; rfl
    have h1k : haltRevKind (x ++ [true]).reverse = 2 := by
      rw [h1_rev]; change (if x.reverse.all (· == false) then 2 else _) = 2; rw [h1]; rfl
    rw [zeroDenomPred_of_1_2 (Or.inl h0k), zeroDenomPred_of_1_2 (Or.inr h1k),
      zeroDenomPred_of_1_2 (Or.inl (haltRevKind_eq_one_of_all_false h1))]
    simp only [List.length_append, List.length_singleton, pow_succ']; linarith
  · have h1f : x.reverse.all (· == false) = false := Bool.eq_false_iff.mpr h1
    cases hr : x.reverse with
    | nil => simp [hr] at h1f
    | cons b t =>
      cases b
      · have ht1 : t.all (· == false) = false := by rw [hr] at h1f; exact h1f
        cases t with
        | nil => simp at ht1
        | cons b2 u =>
          cases b2
          · have hu : u.all (· == false) = false := ht1
            have h0k : haltRevKind (x ++ [false]).reverse = 0 := by
              rw [h0_rev, hr]; change (if (false :: u).all (· == false) then 1 else _) = 0
              rw [show (false :: u).all (· == false) = false from hu]; rfl
            have h1k : haltRevKind (x ++ [true]).reverse = 0 := by
              rw [h1_rev, hr]; change (if (false :: u).all (· == false) then 2 else _) = 0
              rw [show (false :: u).all (· == false) = false from hu]; rfl
            have hpk : haltRevKind x.reverse = 0 := by
              rw [hr]; change (if (false :: u).all (· == false) then 1 else _) = 0
              rw [show (false :: u).all (· == false) = false from hu]; rfl
            rw [zeroDenomPred_of_0 h0k, zeroDenomPred_of_0 h1k, zeroDenomPred_of_0 hpk]; norm_num
          · have h0k : haltRevKind (x ++ [false]).reverse = 0 := by rw [h0_rev, hr]; rfl
            have h1k : haltRevKind (x ++ [true]).reverse =
                if u.all (· == false) then 4 else 0 := by rw [h1_rev, hr]; rfl
            have hpk : haltRevKind x.reverse = if u.all (· == false) then 3 else 0 := by
              rw [hr]; rfl
            by_cases hu : u.all (· == false) = true
            · have hlen : (x ++ [true]).length - 3 = x.length - 2 := by simp
              have hlen2 : x.length - 1 = x.length - 2 + 1 := by
                have := congrArg List.length hr; simp at this; omega
              rw [zeroDenomPred_of_0 h0k, zeroDenomPred_of_4 (by rw [h1k, hu]; rfl),
                zeroDenomPred_of_3 (by rw [hpk, hu]; rfl), zero_add, hlen, hlen2]
              exact (haltSup_bounds _).2
            · have huf : u.all (· == false) = false := Bool.eq_false_iff.mpr hu
              rw [zeroDenomPred_of_0 h0k, zeroDenomPred_of_0 (by rw [h1k, huf]; rfl),
                zeroDenomPred_of_0 (by rw [hpk, huf]; rfl)]; norm_num
      · by_cases ht : t.all (· == false) = true
        · have h0k : haltRevKind (x ++ [false]).reverse = 3 := by
            rw [h0_rev, hr]; change (if (true :: t).all (· == false) then 1 else
              if t.all (· == false) then 3 else 0) = 3
            rw [show (true :: t).all (· == false) = false from rfl, ht]; rfl
          have h1k : haltRevKind (x ++ [true]).reverse = 0 := by rw [h1_rev, hr]; rfl
          have hpk : haltRevKind x.reverse = 2 := by
            rw [hr]; change (if t.all (· == false) then 2 else _) = 2; rw [ht]; rfl
          rw [zeroDenomPred_of_3 h0k, zeroDenomPred_of_0 h1k, zeroDenomPred_of_1_2 (Or.inr hpk)]
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, add_zero]
          exact le_rfl
        · have htf : t.all (· == false) = false := Bool.eq_false_iff.mpr ht
          have h0k : haltRevKind (x ++ [false]).reverse = 0 := by
            rw [h0_rev, hr]; change (if (true :: t).all (· == false) then 1 else
              if t.all (· == false) then 3 else 0) = 0
            rw [show (true :: t).all (· == false) = false from rfl, htf]; rfl
          have h1k : haltRevKind (x ++ [true]).reverse = 0 := by rw [h1_rev, hr]; rfl
          rw [zeroDenomPred_of_0 h0k, zeroDenomPred_of_0 h1k, zero_add]
          exact (zeroDenomPred_nonneg_le_one x).1

private lemma isIncrementablePredictor_zeroDenomPred : IsIncrementablePredictor zeroDenomPred := by
  refine isIncrementablePredictor_iff.mpr ⟨isPredictor_zeroDenomPred,
    isIncrementable_iff.mpr ⟨zeroDenomApprox, underlies_iff.mpr
      ⟨computable_zeroDenomApprox, fun x n ↦ ?_, fun x _ _ hn ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · dsimp only [zeroDenomApprox]
    cases haltRevKind x.reverse with
    | zero => norm_num
    | succ k =>
      match k with
      | 0 | 1 | 2 => exact ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
      | 3 => exact haltApprox_bounds _ _
      | _ + 4 => norm_num
  · dsimp only [zeroDenomApprox]
    cases haltRevKind x.reverse with
    | zero => exact le_rfl
    | succ k =>
      match k with
      | 0 | 1 | 2 => exact le_rfl
      | 3 => exact haltApprox_mono _ hn
      | _ + 4 => exact le_rfl
  · dsimp only [zeroDenomApprox, zeroDenomPred]
    cases haltRevKind x.reverse with
    | zero => simp
    | succ k =>
      match k with
      | 0 | 1 | 2 => push_cast; exact tendsto_const_nhds
      | 3 => exact haltApprox_tendsto _
      | _ + 4 => simp

private lemma zeroDenomPred_eval (m : ℕ) :
    (∀ k : ℕ, zeroDenomPred (List.replicate k false ++ [true]) = (2 : ℝ)⁻¹ ^ (k + 1)) ∧
    zeroDenomPred (List.replicate (m + 1) false) = (2 : ℝ)⁻¹ ^ (m + 1) ∧
    zeroDenomPred (List.replicate m false ++ [true, true]) = 0 ∧
    zeroDenomPred (List.replicate m false ++ [true, false, true]) = haltSup m ∧
    zeroDenomPred (List.replicate m false ++ [true, false, false, true]) = 0 := by
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hk : haltRevKind (List.replicate k false ++ [true]).reverse = 2 := by
      rw [List.reverse_append]; simp [haltRevKind]
    rw [zeroDenomPred_of_1_2 (Or.inr hk)]; simp
  · rw [zeroDenomPred_of_1_2 (Or.inl (haltRevKind_eq_one_of_all_false (by simp)))]; simp
  · exact zeroDenomPred_of_0 (by rw [List.reverse_append]; rfl)
  · have hk : haltRevKind (List.replicate m false ++ [true, false, true]).reverse = 4 := by
      rw [List.reverse_append]; simp [haltRevKind]
    rw [zeroDenomPred_of_4 hk]; simp
  · exact zeroDenomPred_of_0 (by rw [List.reverse_append]; simp [haltRevKind])

private lemma sum_Icc_two_inv_pow (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (2 : ℝ)⁻¹ ^ i = 1 - (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ']; ring

private lemma condUpperBound_zeroDenomPred_eq (m : ℕ) :
    (diagHalting m →
      condUpperBound zeroDenomPred (List.replicate m false ++ [true, false, false]) [false] = 1) ∧
    (¬ diagHalting m →
      condUpperBound zeroDenomPred (List.replicate m false ++ [true, false, false]) [false] =
        0) := by
  let v := List.replicate m false ++ [true, false, false]
  have hv_len : v.length = m + 3 := by simp [v]
  have heval := zeroDenomPred_eval m
  have hv_take (k : ℕ) (hk : m ≤ k) :
      v.take k = List.replicate m false ++ [true, false, false].take (k - m) := by
    dsimp only [v]
    rw [List.take_append, List.length_replicate, List.take_replicate, min_eq_right hk]
  have hprefix_take : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      prefixFlip v i = List.replicate (i - 1) false ++ [true] := fun i hi1 him ↦ by
    have hti : v.take i = List.replicate i false := by
      dsimp only [v]
      rw [List.take_append_of_le_length (by simpa using him), List.take_replicate, min_eq_left him]
    rw [prefixFlip_apply, hti]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    simp [List.replicate_succ', flipLast_append_singleton]
  have hpf1 : prefixFlip v (m + 1) = List.replicate (m + 1) false := by
    have ht : v.take (m + 1) = List.replicate m false ++ [true] := by
      rw [hv_take (m + 1) (by omega), show m + 1 - m = 1 by omega]; rfl
    rw [prefixFlip_apply, ht, flipLast_append_singleton, List.replicate_succ']; rfl
  have hpf2 : prefixFlip v (m + 2) = List.replicate m false ++ [true, true] := by
    have ht : v.take (m + 2) = (List.replicate m false ++ [true]) ++ [false] := by
      rw [hv_take (m + 2) (by omega), show m + 2 - m = 2 by omega]; simp
    rw [prefixFlip_apply, ht, flipLast_append_singleton]; simp
  have hpf3 : prefixFlip v (m + 3) = List.replicate m false ++ [true, false, true] := by
    have ht : v.take (m + 3) = (List.replicate m false ++ [true, false]) ++ [false] := by
      rw [← hv_len, List.take_length]; simp [v]
    rw [prefixFlip_apply, ht, flipLast_append_singleton]; simp
  have hsum_v : ∑ i ∈ Finset.Icc 1 v.length, zeroDenomPred (prefixFlip v i) =
      (1 - (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ (m + 1) + haltSup m := by
    rw [hv_len, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), hpf1, hpf2, hpf3, heval.2.1, heval.2.2.1, heval.2.2.2.1]
    have hhead : ∑ i ∈ Finset.Icc 1 m, zeroDenomPred (prefixFlip v i) = 1 - (2 : ℝ)⁻¹ ^ m := by
      rw [← sum_Icc_two_inv_pow m]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [hprefix_take i hi.1 hi.2, heval.1 (i - 1)]; congr 1; omega
    rw [hhead]; ring
  have hsum_vw : ∑ i ∈ Finset.Icc 1 (v ++ [false]).length,
      zeroDenomPred (prefixFlip (v ++ [false]) i) =
      ∑ i ∈ Finset.Icc 1 v.length, zeroDenomPred (prefixFlip v i) := by
    rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
    have hfront : ∑ i ∈ Finset.Icc 1 v.length, zeroDenomPred (prefixFlip (v ++ [false]) i) =
        ∑ i ∈ Finset.Icc 1 v.length, zeroDenomPred (prefixFlip v i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; simp [prefixFlip_apply, List.take_append_of_le_length hi.2]
    have hlast : prefixFlip (v ++ [false]) (v.length + 1) =
        List.replicate m false ++ [true, false, false, true] := by
      rw [prefixFlip_apply, show v.length + 1 = (v ++ [false]).length by simp, List.take_length,
        flipLast_append_singleton]
      simp [v]
    rw [hfront, hlast, heval.2.2.2.2, add_zero]
  have hden_eq : 1 - ∑ i ∈ Finset.Icc 1 v.length, zeroDenomPred (prefixFlip v i) =
      (2 : ℝ)⁻¹ ^ (m + 1) - haltSup m := by
    rw [hsum_v]
    have : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ']; ring
    linarith
  rw [condUpperBound_def, hsum_vw, hden_eq]
  exact ⟨fun hm ↦ div_self (sub_pos.mpr (haltSup_lt_of_diagHalting hm)).ne',
    fun hm ↦ by rw [sub_eq_zero.mpr (haltSup_eq_neg hm).symm, zero_div]⟩

/-- **Theorem 3 (zero-denominator failure, unconstrained `ℚ` form)** (`main.tex:619-632`):
there exists an incrementable predictor `p` such that no computable antitone sequence
`g ((v, w), n) : ℚ` can converge to `condUpperBound p v w` for all `v` and nonempty `w`. -/
theorem condUpperBound_not_decrementable_rat :
    ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧
      ¬ ∃ g : (List Bool × List Bool) × ℕ → ℚ,
        Computable g ∧
        (∀ v w : List Bool, Antitone fun n : ℕ ↦ g ((v, w), n)) ∧
        (∀ v w : List Bool, w ≠ [] →
          Tendsto (fun n : ℕ ↦ (g ((v, w), n) : ℝ)) atTop (𝓝 (condUpperBound p v w))) := by
  refine ⟨zeroDenomPred, isIncrementablePredictor_zeroDenomPred, ?_⟩
  rintro ⟨g, hg_comp, hg_anti, hg_tend⟩
  have hiff : ∀ m : ℕ, ¬ diagHalting m ↔
      ∃ n : ℕ, g ((List.replicate m false ++ [true, false, false], [false]), n) < 1 := fun m ↦ by
    let vm := List.replicate m false ++ [true, false, false]
    have ht := hg_tend vm [false] (by simp)
    constructor
    · intro hm
      rw [(condUpperBound_zeroDenomPred_eq m).2 hm] at ht
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
      exact ⟨n, Rat.cast_lt (K := ℝ).mp (by simpa using hn)⟩
    · rintro ⟨n, hn⟩ hm
      rw [(condUpperBound_zeroDenomPred_eq m).1 hm] at ht
      have hge : (1 : ℝ) ≤ (g ((vm, [false]), n) : ℝ) :=
        le_of_tendsto ht (eventually_atTop.mpr ⟨n, fun _ hnk ↦ Rat.cast_le.mpr (hg_anti vm _ hnk)⟩)
      have hn' : (g ((vm, [false]), n) : ℝ) < 1 := by simpa using Rat.cast_lt (K := ℝ).mpr hn
      linarith
  have hvm : Computable fun m : ℕ ↦ List.replicate m false ++ [true, false, false] :=
    Primrec.list_append.to_comp.comp ((primrec_list_replicate_const false).to_comp)
      (Computable.const [true, false, false])
  have hf : Computable fun mn : ℕ × ℕ ↦
      g ((List.replicate mn.1 false ++ [true, false, false], [false]), mn.2) :=
    hg_comp.comp (((hvm.comp Computable.fst).pair (Computable.const [false])).pair Computable.snd)
  exact not_rePred_compl_diagHalting
    ((rePred_exists_rat_rel hf (Computable.const 1)).of_eq fun m ↦ (hiff m).symm)

/-- **Theorem 3 (zero-denominator failure)** (`main.tex:619-632`): There exists an incrementable
predictor `p` such that no computable antitone `[0, 1]`-valued sequence `g ((v, w), n)` can
converge to `condUpperBound p v w` for all `v` and nonempty `w` (when the denominator
`1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)` vanishes). -/
theorem condUpperBound_not_decrementable_at_zero_denom :
    ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧
      ¬ ∃ g : (List Bool × List Bool) × ℕ → ℚ,
        Computable g ∧
        (∀ (v w : List Bool) (n : ℕ), 0 ≤ g ((v, w), n) ∧ g ((v, w), n) ≤ 1) ∧
        (∀ v w : List Bool, Antitone fun n : ℕ ↦ g ((v, w), n)) ∧
        (∀ v w : List Bool, w ≠ [] →
          Tendsto (fun n : ℕ ↦ (g ((v, w), n) : ℝ)) atTop (𝓝 (condUpperBound p v w))) := by
  obtain ⟨p, hp, hnot⟩ := condUpperBound_not_decrementable_rat
  exact ⟨p, hp, fun ⟨g, h1, _, h3, h4⟩ ↦ hnot ⟨g, h1, h3, h4⟩⟩

/-! ### Theorem 4: Second-Interpretation Conditional Probabilities Need Not Be Incrementable -/

private lemma exists_ge_diagHalting (m : ℕ) : ∃ n ≥ m, diagHalting n := by
  have hinj : Function.Injective fun k : ℕ ↦ Encodable.encode (Nat.Partrec.Code.const k) := by
    intro k₁ k₂ h
    simpa using congrFun (congrArg Nat.Partrec.Code.eval (Encodable.encode_injective h)) 0
  obtain ⟨_, ⟨r, rfl⟩, hgt⟩ := (Set.infinite_range_of_injective hinj).exists_gt m
  exact ⟨Encodable.encode (Nat.Partrec.Code.const r), hgt.le, by simp [diagHalting]⟩

private lemma hasSum_two_inv_pow_succ : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) 1 := by
  have h0 : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) ((1 - (2 : ℝ)⁻¹)⁻¹) :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  simpa [pow_succ', show ((2 : ℝ)⁻¹) * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] using
    h0.mul_left (2 : ℝ)⁻¹

private noncomputable def tailHaltingMass (m : ℕ) : ℝ :=
  ∑' n : ℕ, boolInd (m ≤ n ∧ diagHalting n) * ((2 : ℝ)⁻¹) ^ (n + 1)

private lemma summable_tailHaltingMass (m : ℕ) :
    Summable fun n : ℕ ↦ boolInd (m ≤ n ∧ diagHalting n) * ((2 : ℝ)⁻¹) ^ (n + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (boolInd_bounds _).1 (by positivity))
    (fun _ ↦ mul_le_of_le_one_left (by positivity) (boolInd_bounds _).2)
    hasSum_two_inv_pow_succ.summable

private lemma sum_range_tailHalting_eq_zero {m k : ℕ} (hk : k ≤ m) :
    ∑ i ∈ Finset.range k, boolInd (m ≤ i ∧ diagHalting i) * ((2 : ℝ)⁻¹) ^ (i + 1) = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [boolInd_of_neg (fun h ↦ absurd h.1 (Nat.not_le_of_lt (lt_of_lt_of_le hi hk))), zero_mul]

private lemma tailHaltingMass_pos (m : ℕ) : 0 < tailHaltingMass m := by
  obtain ⟨n₀, hm, hn₀⟩ := exists_ge_diagHalting m
  have hterm : ((2 : ℝ)⁻¹) ^ (n₀ + 1) =
      boolInd (m ≤ n₀ ∧ diagHalting n₀) * ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by
    rw [boolInd_of_pos ⟨hm, hn₀⟩, one_mul]
  have hle := (summable_tailHaltingMass m).le_tsum n₀
    (fun _ _ ↦ mul_nonneg (boolInd_bounds _).1 (by positivity))
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by positivity
  rw [tailHaltingMass]; linarith

private lemma tailHaltingMass_le_pow (m : ℕ) : tailHaltingMass m ≤ (2 : ℝ)⁻¹ ^ m := by
  have hsum := summable_tailHaltingMass m
  have hsplit := hsum.sum_add_tsum_nat_add m
  rw [sum_range_tailHalting_eq_zero le_rfl, zero_add] at hsplit
  rw [tailHaltingMass, ← hsplit]
  have hle : (∑' k : ℕ,
      boolInd (m ≤ k + m ∧ diagHalting (k + m)) * ((2 : ℝ)⁻¹) ^ (k + m + 1)) ≤
      ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ m * ((2 : ℝ)⁻¹) ^ (k + 1) := by
    refine (hsum.comp_injective (add_left_injective m)).tsum_le_tsum (fun k ↦ ?_)
      (hasSum_two_inv_pow_succ.summable.mul_left _)
    have hpow : ((2 : ℝ)⁻¹) ^ (k + m + 1) = ((2 : ℝ)⁻¹) ^ m * ((2 : ℝ)⁻¹) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; exact mul_le_of_le_one_left (by positivity) (boolInd_bounds _).2
  rw [tsum_mul_left, hasSum_two_inv_pow_succ.tsum_eq, mul_one] at hle
  exact hle

private lemma tailHaltingMass_succ_eq (m : ℕ) :
    tailHaltingMass m = boolInd (diagHalting m) * ((2 : ℝ)⁻¹) ^ (m + 1) +
      tailHaltingMass (m + 1) := by
  have hsplit := (summable_tailHaltingMass m).sum_add_tsum_nat_add (m + 1)
  rw [Finset.sum_range_succ, sum_range_tailHalting_eq_zero le_rfl, zero_add] at hsplit
  have hsplit2 := (summable_tailHaltingMass (m + 1)).sum_add_tsum_nat_add (m + 1)
  rw [sum_range_tailHalting_eq_zero le_rfl, zero_add] at hsplit2
  have hm_term : boolInd (m ≤ m ∧ diagHalting m) = boolInd (diagHalting m) := by
    by_cases hm : diagHalting m
    · rw [boolInd_of_pos ⟨le_rfl, hm⟩, boolInd_of_pos hm]
    · rw [boolInd_of_neg (fun h ↦ hm h.2), boolInd_of_neg hm]
  have htail : (∑' k : ℕ,
      boolInd (m ≤ k + (m + 1) ∧ diagHalting (k + (m + 1))) * ((2 : ℝ)⁻¹) ^ (k + (m + 1) + 1)) =
      tailHaltingMass (m + 1) := by
    rw [tailHaltingMass, ← hsplit2]
    refine tsum_congr fun k ↦ ?_
    have hiff : (m ≤ k + (m + 1) ∧ diagHalting (k + (m + 1))) ↔
        (m + 1 ≤ k + (m + 1) ∧ diagHalting (k + (m + 1))) := and_congr_left' (by omega)
    by_cases h1 : m ≤ k + (m + 1) ∧ diagHalting (k + (m + 1))
    · rw [boolInd_of_pos h1, boolInd_of_pos (hiff.mp h1)]
    · rw [boolInd_of_neg h1, boolInd_of_neg (fun h ↦ h1 (hiff.mpr h))]
  conv_lhs => rw [tailHaltingMass]
  rw [← hsplit, hm_term, htail]

private lemma half_lt_tailHaltingMass_ratio_iff (m : ℕ) :
    (1 / 2 : ℝ) < tailHaltingMass (m + 1) / tailHaltingMass m ↔ ¬ diagHalting m := by
  have hm_pos := tailHaltingMass_pos m; have hm1_pos := tailHaltingMass_pos (m + 1)
  have hrec := tailHaltingMass_succ_eq m
  constructor
  · intro hlt hKm
    rw [boolInd_of_pos hKm, one_mul] at hrec
    have hle := tailHaltingMass_le_pow (m + 1)
    have h1 := mul_lt_mul_of_pos_left hlt hm_pos
    rw [mul_div_cancel₀ _ hm_pos.ne'] at h1; linarith
  · intro hnKm
    rw [boolInd_of_neg hnKm, zero_mul, zero_add] at hrec
    rw [hrec, div_self hm1_pos.ne']; norm_num

private def approxTailMass (ms : ℕ × ℕ) : ℚ :=
  ∑ n ∈ Finset.range ms.2,
    if ms.1 ≤ n ∧
        (Nat.Partrec.Code.evaln ms.2 (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome then
      (2 : ℚ)⁻¹ ^ (n + 1)
    else 0

private lemma computable_approxTailMass : Computable approxTailMass := by
  obtain ⟨flt, hflt, hflt_eq⟩ := ComputablePred.computable_iff.mp Primrec.nat_le.computablePred
  have hle : Computable fun msn : (ℕ × ℕ) × ℕ ↦ decide (msn.1.1 ≤ msn.2) :=
    (hflt.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun msn ↦ by
      have h := congrArg (fun pred : ℕ × ℕ → Prop ↦ pred (msn.1.1, msn.2)) hflt_eq
      dsimp only at h
      by_cases h1 : msn.1.1 ≤ msn.2
      · simp [h1, h.mp h1]
      · have hf : flt (msn.1.1, msn.2) = false := by cases hb : flt (msn.1.1, msn.2) <;> simp_all
        simp [h1, hf]
  have hev : Computable fun msn : (ℕ × ℕ) × ℕ ↦
      (Nat.Partrec.Code.evaln msn.1.2 (Denumerable.ofNat Nat.Partrec.Code msn.2) 0).isSome :=
    computable_evaln_zero.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have hterm : Computable₂ fun (ms : ℕ × ℕ) (n : ℕ) ↦
      if ms.1 ≤ n ∧
          (Nat.Partrec.Code.evaln ms.2 (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome then
        (2 : ℚ)⁻¹ ^ (n + 1)
      else 0 :=
    Computable₂.mk <| (computable_ite (Primrec.and.to_comp.comp hle hev)
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Computable.succ.comp Computable.snd))
      (Computable.const 0)).of_eq fun msn ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.succ_eq_add_one]
  exact computable_rat_range_sum Computable.snd hterm

private lemma approxTailMass_underlies (m : ℕ) :
    (∀ s : ℕ, 0 ≤ approxTailMass (m, s) ∧ approxTailMass (m, s) ≤ 1) ∧
    Monotone (fun s : ℕ ↦ approxTailMass (m, s)) ∧
    Tendsto (fun s : ℕ ↦ (approxTailMass (m, s) : ℝ)) atTop (𝓝 (tailHaltingMass m)) := by
  let term : ℕ → ℕ → ℚ := fun s n ↦
    if m ≤ n ∧ (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome then
      (2 : ℚ)⁻¹ ^ (n + 1)
    else 0
  let t : ℕ → ℝ := fun n ↦ boolInd (m ≤ n ∧ diagHalting n) * ((2 : ℝ)⁻¹) ^ (n + 1)
  have hterm_nn : ∀ s n, 0 ≤ term s n := fun s n ↦ by dsimp only [term]; split_ifs <;> positivity
  have hterm_mono : ∀ {s₁ s₂ n}, s₁ ≤ s₂ → term s₁ n ≤ term s₂ n := fun {s₁ s₂ n} hs ↦ by
    dsimp only [term]; split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 ⟨h1.1, evaln_zero_isSome_mono hs h1.2⟩)
    · positivity
    · exact le_rfl
  have hterm_le_t : ∀ s n, (term s n : ℝ) ≤ t n := fun s n ↦ by
    dsimp only [term, t]; split_ifs with h1
    · push_cast
      rw [boolInd_of_pos ⟨h1.1, (evaln_zero_isSome_iff_diagHalting n).mp ⟨s, h1.2⟩⟩, one_mul]
    · push_cast; exact mul_nonneg (boolInd_bounds _).1 (by positivity)
  have ht_sum : Summable t := summable_tailHaltingMass m
  have ha_le : ∀ s : ℕ, (approxTailMass (m, s) : ℝ) ≤ tailHaltingMass m := fun s ↦ by
    dsimp only [approxTailMass]; rw [Rat.cast_sum, tailHaltingMass]
    exact (Finset.sum_le_sum fun n _ ↦ hterm_le_t s n).trans
      (ht_sum.sum_le_tsum (Finset.range s) fun _ _ ↦
        mul_nonneg (boolInd_bounds _).1 (by positivity))
  have ha_mono : Monotone fun s : ℕ ↦ approxTailMass (m, s) :=
    monotone_nat_of_le_succ fun s ↦ by
      dsimp only [approxTailMass]; rw [Finset.sum_range_succ]
      exact le_add_of_le_of_nonneg
        (Finset.sum_le_sum fun n _ ↦ hterm_mono (Nat.le_succ s)) (hterm_nn (s + 1) s)
  refine ⟨fun s ↦ ⟨Finset.sum_nonneg fun n _ ↦ hterm_nn s n, Rat.cast_le (K := ℝ).mp (by
      push_cast; exact (ha_le s).trans ((tailHaltingMass_le_pow m).trans
        (pow_le_one₀ (by positivity) (by norm_num))))⟩, ha_mono, ?_⟩
  choose fuel hfuel_spec using fun n : ℕ ↦
    (by by_cases hKn : diagHalting n
        · obtain ⟨s, hs⟩ := (evaln_zero_isSome_iff_diagHalting n).mpr hKn; exact ⟨s, fun _ ↦ hs⟩
        · exact ⟨0, fun h ↦ absurd h hKn⟩ :
      ∃ s, diagHalting n →
        (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome = true)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hpart := ht_sum.hasSum.tendsto_sum_nat; rw [← tailHaltingMass] at hpart
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpart ε hε
  let S : ℕ := max N ((Finset.range N).sup fuel)
  refine ⟨S, fun s hs ↦ ?_⟩
  have hsum_eq : ∑ n ∈ Finset.range N, (term S n : ℝ) = ∑ n ∈ Finset.range N, t n :=
    Finset.sum_congr rfl fun n hn ↦ by
      dsimp only [term, t]; split_ifs with h1
      · push_cast
        rw [boolInd_of_pos ⟨h1.1, (evaln_zero_isSome_iff_diagHalting n).mp ⟨S, h1.2⟩⟩, one_mul]
      · push_cast; rw [boolInd_of_neg, zero_mul]
        rintro ⟨hmn, hKn⟩
        exact h1 ⟨hmn, evaln_zero_isSome_mono ((Finset.le_sup hn).trans (le_max_right N _))
          (hfuel_spec n hKn)⟩
  have hAS : ∑ n ∈ Finset.range N, t n ≤ (approxTailMass (m, S) : ℝ) := by
    dsimp only [approxTailMass]; rw [← hsum_eq, Rat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N _))
      fun n _ _ ↦ Rat.cast_nonneg.mpr (hterm_nn S n)
  have hAs : (approxTailMass (m, S) : ℝ) ≤ (approxTailMass (m, s) : ℝ) :=
    Rat.cast_le.mpr (ha_mono hs)
  have hdist := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdist ⊢
  exact ⟨by linarith [ha_le s], by linarith [ha_le s]⟩

private lemma not_exists_monotone_limit_tailHaltingMass_ratio :
    ¬ ∃ g : (List Bool × List Bool) × ℕ → ℚ,
      Computable g ∧
      (∀ m : ℕ, Monotone fun n : ℕ ↦ g ((List.replicate m false, [false]), n)) ∧
      (∀ m : ℕ,
        Tendsto (fun n : ℕ ↦ (g ((List.replicate m false, [false]), n) : ℝ)) atTop
          (𝓝 (tailHaltingMass (m + 1) / tailHaltingMass m))) := by
  rintro ⟨g, hg_comp, hg_mono, hg_tend⟩
  have hiff : ∀ m : ℕ,
      ¬ diagHalting m ↔ ∃ n : ℕ, (1 / 2 : ℚ) < g ((List.replicate m false, [false]), n) := by
    intro m; let xm := List.replicate m false
    rw [← half_lt_tailHaltingMass_ratio_iff m]; have ht := hg_tend m
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
      exact ⟨n, Rat.cast_lt (K := ℝ).mp (by push_cast; exact hn)⟩
    · rintro ⟨n, hn⟩
      have hle : (g ((xm, [false]), n) : ℝ) ≤ tailHaltingMass (m + 1) / tailHaltingMass m :=
        ge_of_tendsto ht
          (eventually_atTop.mpr ⟨n, fun _ hnk ↦ Rat.cast_le.mpr (hg_mono m hnk)⟩)
      have hn' : (1 / 2 : ℝ) < (g ((xm, [false]), n) : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ).mpr hn)
      linarith
  have hrep : Computable fun m : ℕ ↦ List.replicate m false :=
    (primrec_list_replicate_const false).to_comp
  have hf : Computable fun mn : ℕ × ℕ ↦ g ((List.replicate mn.1 false, [false]), mn.2) :=
    hg_comp.comp (((hrep.comp Computable.fst).pair (Computable.const [false])).pair Computable.snd)
  exact not_rePred_compl_diagHalting
    ((rePred_exists_rat_rel (Computable.const (1 / 2)) hf).of_eq fun m ↦ (hiff m).symm)

private lemma computable_zeroTailBranch {inner : List Bool × ℕ → ℚ} (hinner : Computable inner) :
    Computable fun xs : List Bool × ℕ ↦
      if xs.1.all (· == false) then approxTailMass (xs.1.length, xs.2) else inner xs :=
  computable_ite ((computable_list_all_eq false).comp Computable.fst)
    (computable_approxTailMass.comp
      ((Primrec.list_length.to_comp.comp Computable.fst).pair Computable.snd))
    hinner

private lemma underlies_zeroTailBranch {p : List Bool → ℝ} {gp : List Bool × ℕ → ℚ}
    (hgp_comp : Computable gp)
    (hp_true : ∀ x : List Bool, x.all (· == false) = true → p x = tailHaltingMass x.length)
    (hgp_true : ∀ (x : List Bool) (s : ℕ),
      x.all (· == false) = true → gp (x, s) = approxTailMass (x.length, s))
    (h_false_bounds : ∀ (x : List Bool) (s : ℕ),
      x.all (· == false) = false → 0 ≤ gp (x, s) ∧ gp (x, s) ≤ 1)
    (h_false_mono : ∀ (x : List Bool) {s₁ s₂ : ℕ},
      x.all (· == false) = false → s₁ ≤ s₂ → gp (x, s₁) ≤ gp (x, s₂))
    (h_false_tendsto : ∀ x : List Bool,
      x.all (· == false) = false → Tendsto (fun s : ℕ ↦ (gp (x, s) : ℝ)) atTop (𝓝 (p x))) :
    Underlies gp p := by
  refine underlies_iff.mpr ⟨hgp_comp, fun x s ↦ ?_, fun x s₁ s₂ hs ↦ ?_, fun x ↦ ?_⟩
  · cases h1 : x.all (· == false)
    · exact h_false_bounds x s h1
    · rw [hgp_true x s h1]; exact (approxTailMass_underlies x.length).1 s
  · dsimp only; cases h1 : x.all (· == false)
    · exact h_false_mono x h1 hs
    · rw [hgp_true x s₁ h1, hgp_true x s₂ h1]; exact (approxTailMass_underlies x.length).2.1 hs
  · cases h1 : x.all (· == false)
    · exact h_false_tendsto x h1
    · simp only [hgp_true x _ h1, hp_true x h1]; exact (approxTailMass_underlies x.length).2.2

/-- **Theorem 4 (first part)** (`main.tex:650-673`): There exists an incrementable predictor `p`
such that `condProb1 p` (`p(xy) / p(x)`) is not approachable from below. -/
theorem not_incrementable_condProb1 :
    ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧
      ¬ ∃ g : (List Bool × List Bool) × ℕ → ℚ,
        Computable g ∧
        (∀ x y : List Bool, Monotone fun n : ℕ ↦ g ((x, y), n)) ∧
        (∀ x y : List Bool,
          Tendsto (fun n : ℕ ↦ (g ((x, y), n) : ℝ)) atTop (𝓝 (condProb1 p x y))) := by
  let p : List Bool → ℝ := fun x ↦ if x.all (· == false) then tailHaltingMass x.length else 0
  have hp_pred : IsPredictor p := by
    refine isPredictor_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [p]; split_ifs
      · exact ⟨(tailHaltingMass_pos _).le,
          (tailHaltingMass_le_pow _).trans (pow_le_one₀ (by positivity) (by norm_num))⟩
      · norm_num
    · have h1 : (x ++ [true]).all (· == false) = false := by simp
      have h0 : (x ++ [false]).all (· == false) = x.all (· == false) := by simp
      dsimp only [p]; rw [h1, h0]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.length_append,
        List.length_singleton]
      split_ifs
      · have hrec := tailHaltingMass_succ_eq x.length
        have hnn : 0 ≤ boolInd (diagHalting x.length) * ((2 : ℝ)⁻¹) ^ (x.length + 1) :=
          mul_nonneg (boolInd_bounds _).1 (by positivity)
        linarith
      · exact le_rfl
  let gp : List Bool × ℕ → ℚ := fun xs ↦
    if xs.1.all (· == false) then approxTailMass (xs.1.length, xs.2) else 0
  have hgp_under : Underlies gp p :=
    underlies_zeroTailBranch (computable_zeroTailBranch (Computable.const 0))
      (fun x h1 ↦ by dsimp only [p]; simp only [h1, ↓reduceIte])
      (fun x s h1 ↦ by dsimp only [gp]; simp only [h1, ↓reduceIte])
      (fun x s h1 ↦ by dsimp only [gp]; simp only [h1, Bool.false_eq_true, ↓reduceIte]; norm_num)
      (fun x _ _ h1 _ ↦ by dsimp only [gp]; simp only [h1, Bool.false_eq_true, ↓reduceIte, le_rfl])
      (fun x h1 ↦ by
        dsimp only [gp, p]; simp only [h1, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero]
        exact tendsto_const_nhds)
  refine ⟨p, isIncrementablePredictor_iff.mpr ⟨hp_pred, isIncrementable_iff.mpr ⟨gp, hgp_under⟩⟩,
    ?_⟩
  rintro ⟨g, hg_comp, hg_mono, hg_tend⟩
  refine not_exists_monotone_limit_tailHaltingMass_ratio ⟨g, hg_comp,
    fun m ↦ hg_mono (List.replicate m false) [false], fun m ↦ ?_⟩
  have hcp : condProb1 p (List.replicate m false) [false] =
      tailHaltingMass (m + 1) / tailHaltingMass m := by
    rw [condProb1_apply]
    have hrep1 : (List.replicate m false ++ [false]).all (· == false) = true := by simp
    have hrep0 : (List.replicate m false).all (· == false) = true := by simp
    dsimp only [p]; rw [hrep1, hrep0]; simp [List.length_replicate]
  rw [← hcp]; exact hg_tend (List.replicate m false) [false]

/-- **Theorem 4 (second part)** (`main.tex:652-689`): There exists an incrementable predictor `p`
such that `condProb2 p` is not approachable from below. -/
theorem not_incrementable_condProb2 :
    ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧
      ¬ ∃ g : (List Bool × List Bool) × ℕ → ℚ,
        Computable g ∧
        (∀ x y : List Bool, Monotone fun n : ℕ ↦ g ((x, y), n)) ∧
        (∀ x y : List Bool,
          Tendsto (fun n : ℕ ↦ (g ((x, y), n) : ℝ)) atTop (𝓝 (condProb2 p x y))) := by
  let p : List Bool → ℝ := fun x ↦
    if x.all (· == false) then tailHaltingMass x.length
    else if x.dropLast.all (· == false) && x.getLastD false then
      boolInd (diagHalting (x.length - 1)) * ((2 : ℝ)⁻¹) ^ x.length
    else 0
  have hp_pred : IsPredictor p := by
    refine isPredictor_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [p]; split_ifs
      · exact ⟨(tailHaltingMass_pos _).le,
          (tailHaltingMass_le_pow _).trans (pow_le_one₀ (by positivity) (by norm_num))⟩
      · exact ⟨mul_nonneg (boolInd_bounds _).1 (by positivity),
          (mul_le_of_le_one_left (by positivity) (boolInd_bounds _).2).trans
            (pow_le_one₀ (by positivity) (by norm_num))⟩
      · norm_num
    · have h0_all : (x ++ [false]).all (· == false) = x.all (· == false) := by simp
      have h0_last : (x ++ [false]).getLastD false = false := by simp
      have h1_all : (x ++ [true]).all (· == false) = false := by simp
      have h1_drop : (x ++ [true]).dropLast = x := List.dropLast_concat
      have h1_last : (x ++ [true]).getLastD false = true := by simp
      dsimp only [p]; rw [h0_all, h0_last, h1_all, h1_drop, h1_last]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true, List.length_append,
        List.length_singleton, Nat.add_sub_cancel]
      cases hx : x.all (· == false)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs
        · exact mul_nonneg (boolInd_bounds _).1 (by positivity)
        · exact le_rfl
      · simp only [↓reduceIte]
        exact le_of_eq ((add_comm _ _).trans (tailHaltingMass_succ_eq _).symm)
  let gp : List Bool × ℕ → ℚ := fun xs ↦
    if xs.1.all (· == false) then approxTailMass (xs.1.length, xs.2)
    else if xs.1.dropLast.all (· == false) && xs.1.getLastD false then
      if (Nat.Partrec.Code.evaln xs.2
          (Denumerable.ofNat Nat.Partrec.Code (xs.1.length - 1)) 0).isSome then
        (2 : ℚ)⁻¹ ^ xs.1.length
      else 0
    else 0
  have hgp_comp : Computable gp := by
    have hdrop : Computable fun xs : List Bool × ℕ ↦ xs.1.dropLast :=
      ((Primrec.list_take.comp (Primrec.pred.comp Primrec.list_length) Primrec.id).to_comp.comp
        Computable.fst).of_eq fun xs ↦ List.dropLast_eq_take.symm
    have hlast : Computable fun xs : List Bool × ℕ ↦ xs.1.getLastD false := by
      have hget : Computable fun l : List Bool ↦ (l[l.length - 1]?).getD false :=
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.id (Primrec.pred.comp Primrec.list_length))
          (Primrec.const false)).to_comp
      refine (hget.comp Computable.fst).of_eq fun xs ↦ ?_
      induction xs.1 using List.reverseRecOn with | nil => rfl | append_singleton ys b _ => simp
    have hcond2 : Computable fun xs : List Bool × ℕ ↦
        xs.1.dropLast.all (· == false) && xs.1.getLastD false :=
      Primrec.and.to_comp.comp ((computable_list_all_eq false).comp hdrop) hlast
    have hev : Computable fun xs : List Bool × ℕ ↦
        (Nat.Partrec.Code.evaln xs.2
          (Denumerable.ofNat Nat.Partrec.Code (xs.1.length - 1)) 0).isSome :=
      computable_evaln_zero.comp (Computable.snd.pair
        (Primrec.pred.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)))
    have hpow : Computable fun xs : List Bool × ℕ ↦ (2 : ℚ)⁻¹ ^ xs.1.length :=
      Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.list_length.to_comp.comp Computable.fst)
    exact computable_zeroTailBranch
      (computable_ite hcond2 (computable_ite hev hpow (Computable.const 0)) (Computable.const 0))
  have hgp_under : Underlies gp p := by
    refine underlies_zeroTailBranch hgp_comp
      (fun x h1 ↦ by dsimp only [p]; simp only [h1, ↓reduceIte])
      (fun x s h1 ↦ by dsimp only [gp]; simp only [h1, ↓reduceIte])
      (fun x s h1 ↦ ?_) (fun x s₁ s₂ h1 hs ↦ ?_) (fun x h1 ↦ ?_)
    · dsimp only [gp]; simp only [h1, Bool.false_eq_true, ↓reduceIte]; split_ifs
      · exact ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
      · norm_num
      · norm_num
    · dsimp only [gp]; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h2 ha hb <;>
        first | exact le_rfl | positivity | exact False.elim (hb (evaln_zero_isSome_mono hs ha))
    · dsimp only [gp, p]; simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x.dropLast.all (· == false) && x.getLastD false
      · simp only [h2, ↓reduceIte]; by_cases hK : diagHalting (x.length - 1)
        · obtain ⟨S, hS⟩ := (evaln_zero_isSome_iff_diagHalting (x.length - 1)).mpr hK
          rw [boolInd_of_pos hK, one_mul]
          exact tendsto_const_nhds.congr'
            (eventually_atTop.mpr ⟨S, fun s hs ↦ by simp [evaln_zero_isSome_mono hs hS]⟩)
        · have hnone : ∀ s : ℕ, (Nat.Partrec.Code.evaln s
              (Denumerable.ofNat Nat.Partrec.Code (x.length - 1)) 0).isSome = false := fun s ↦
            Bool.eq_false_iff.mpr fun h ↦
              hK ((evaln_zero_isSome_iff_diagHalting (x.length - 1)).mp ⟨s, h⟩)
          rw [boolInd_of_neg hK, zero_mul]; simp [hnone]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero]; exact tendsto_const_nhds
  refine ⟨p, isIncrementablePredictor_iff.mpr ⟨hp_pred, isIncrementable_iff.mpr ⟨gp, hgp_under⟩⟩,
    ?_⟩
  rintro ⟨g, hg_comp, hg_mono, hg_tend⟩
  refine not_exists_monotone_limit_tailHaltingMass_ratio ⟨g, hg_comp,
    fun m ↦ hg_mono (List.replicate m false) [false], fun m ↦ ?_⟩
  have hcp : condProb2 p (List.replicate m false) [false] =
      tailHaltingMass (m + 1) / tailHaltingMass m := by
    rw [condProb2_singleton]; simp only [Bool.not_false]
    have h0_all : (List.replicate m false ++ [false]).all (· == false) = true := by simp
    have h1_all : (List.replicate m false ++ [true]).all (· == false) = false := by simp
    have h1_drop : (List.replicate m false ++ [true]).dropLast.all (· == false) = true := by simp
    have h1_last : (List.replicate m false ++ [true]).getLastD false = true := by simp
    have hlen_sub : (List.replicate m false ++ [true]).length - 1 = m := by simp
    have hp0 : p (List.replicate m false ++ [false]) = tailHaltingMass (m + 1) := by
      dsimp only [p]; rw [h0_all]; simp [List.length_replicate]
    have hp1 : p (List.replicate m false ++ [true]) =
        boolInd (diagHalting m) * ((2 : ℝ)⁻¹) ^ (m + 1) := by
      dsimp only [p]; rw [h1_all, h1_drop, h1_last, hlen_sub]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, List.length_append,
        List.length_singleton, List.length_replicate]
    have hden_eq : tailHaltingMass (m + 1) +
        boolInd (diagHalting m) * ((2 : ℝ)⁻¹) ^ (m + 1) = tailHaltingMass m := by
      rw [add_comm, ← tailHaltingMass_succ_eq m]
    rw [hp0, hp1, hden_eq]
  rw [← hcp]; exact hg_tend (List.replicate m false) [false]

end Papers.arxiv_2401_13066
