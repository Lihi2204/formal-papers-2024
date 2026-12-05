module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.FiniteModelBridge
public import Papers.arxiv_2410_01000.BoolTreeEval

/-!
# Soundness Bridge from `BoolTree` Exact Rational Evaluator to `hp.toPMF.toMeasure`

Cast-equivalence lemmas connecting the computable `ℚ`-valued `BoolTree` operators (`btCovarMask`,
`btStepCondProbTree`, `btFiniteBSeq`, `btPropensityFactor`, `btLambdaProd`, `btTrueWeight`,
`btPaperEIF`, `btTrueEIF`, `btLinearComb`, `btGFormulaMean`, `btIPWEstimand`, `btVariance`,
`BoolTree.checkWherePos`) to the finite-sum and measure-theoretic causal estimands on `(∀ v, Bool)`.

## Main declarations

- `Papers.«arxiv-2410.01000».btStepCondProb_cast_eq`
- `Papers.«arxiv-2410.01000».btFiniteBSeq_cast_eq`
- `Papers.«arxiv-2410.01000».btPropensityFactor_cast_eq`
- `Papers.«arxiv-2410.01000».btLambdaProd_cast_eq`
- `Papers.«arxiv-2410.01000».btTrueWeight_cast_eq`
- `Papers.«arxiv-2410.01000».btPaperEIF_cast_eq`
- `Papers.«arxiv-2410.01000».btTrueEIF_cast_eq`
- `Papers.«arxiv-2410.01000».gFormulaMean_eq_btGFormulaMean`
- `Papers.«arxiv-2410.01000».ipwEstimand_eq_btIPWEstimand`
- `Papers.«arxiv-2410.01000».asymptoticVariance_eq_btVariance`
- `Papers.«arxiv-2410.01000».strictOverlap_of_checkWherePos`
- `Papers.«arxiv-2410.01000».contrast_trueEIF_ae_eq_btLinearComb`
- `Papers.«arxiv-2410.01000».contrast_paperEIF_ae_eq_btLinearComb`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 4–5: soundness of
kernel-verified rational calculations for Examples 1–2 and source discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section BoolTreeBridge

variable {V : Type*} {n q : ℕ}

private lemma btCovarMask_iff (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true) (k : Fin (q + 1)) (v : V) :
    btCovarMask (fun j ↦ e (trtNodes j)) zMask k (e v) = true ↔
      v ∈ (Z k \ Set.range trtNodes) := by
  simp only [btCovarMask_apply, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.mem_finRange, true_implies, beq_iff_eq, Set.mem_sdiff, Set.mem_range, not_exists]
  refine ⟨fun ⟨hz, hnot⟩ ↦ ⟨(hzMask k v).mpr hz, fun j hj ↦ hnot j (by rw [hj])⟩,
    fun ⟨hz, hnot⟩ ↦ ⟨(hzMask k v).mp hz, fun j hj ↦ hnot j (e.injective hj)⟩⟩

private lemma btPastPred_iff (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (x : V → Bool) :
    btPastPred (fun j ↦ e (trtNodes j)) zMask a k (fun i ↦ x (e.symm i)) = true ↔
      x ∈ activePastEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k := by
  simp only [btPastPred_apply, List.all_eq_true, List.mem_finRange, true_implies,
    mem_activePastEvent_iff, mem_pastTrtOfNodeSet_iff, e.symm_apply_apply]
  refine ⟨fun h j hjS hjk ↦ ?_, fun h j ↦ ?_⟩
  · have hmem : (decide (j < k) && zMask k (e (trtNodes j))) = true := by
      simp [hjk, (hzMask k (trtNodes j)).mp hjS.2]
    have hj := h j
    rw [ite_eq_left hmem] at hj
    exact beq_iff_eq.mp hj
  · by_cases hjk : j < k <;> by_cases hz : zMask k (e (trtNodes j)) = true
    · simp only [hjk, decide_true, hz, Bool.and_self, ↓reduceIte, beq_iff_eq]
      exact h j ⟨hjk, (hzMask k (trtNodes j)).mpr hz⟩ hjk
    · simp [hjk, hz]
    · simp [hjk]
    · simp [hjk]

private lemma btStepPred_iff (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (x : V → Bool) :
    btStepPred (fun j ↦ e (trtNodes j)) zMask a k (fun i ↦ x (e.symm i)) = true ↔
      x ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k := by
  simp only [btStepPred_apply, Bool.and_eq_true, beq_iff_eq, e.symm_apply_apply,
    mem_activeStepEvent_iff]
  constructor
  · rintro ⟨hc, hp⟩
    have hp' := (btPastPred_iff e trtNodes Z zMask hzMask a k x).mp hp
    rw [mem_activePastEvent_iff] at hp'
    exact ⟨hc, hp'⟩
  · rintro ⟨hc, hp⟩
    refine ⟨hc, (btPastPred_iff e trtNodes Z zMask hzMask a k x).mpr ?_⟩
    rwa [mem_activePastEvent_iff]

private lemma btFullPrefixPred_iff (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (a : Fin (q + 1) → Bool) (k : ℕ) (x : V → Bool) :
    btFullPrefixPred (fun j ↦ e (trtNodes j)) a k (fun i ↦ x (e.symm i)) = true ↔
      x ∈ fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a k := by
  simp only [btFullPrefixPred_apply, List.all_eq_true, List.mem_finRange, true_implies,
    mem_fullTrtPrefixEvent_iff, e.symm_apply_apply]
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · have hmem : decide (j.1 < k) = true := decide_eq_true hj
    have hj' := h j
    rw [ite_eq_left hmem] at hj'
    exact beq_iff_eq.mp hj'
  · by_cases hj : j.1 < k
    · simp [hj, h j hj]
    · simp [hj]

private lemma sum_map_finRange {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private lemma prod_map_finRange {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).prod = ∏ k : Fin m, f k := by
  rw [← List.ofFn_eq_map, List.prod_ofFn]

variable [Fintype V]

private lemma cylMarg_cast_eq (e : V ≃ Fin n) (S : Set V) (mask : Fin n → Bool)
    (hmask : ∀ v, mask (e v) = true ↔ v ∈ S) (tree : BoolTree n) (f : (V → Bool) → ℝ)
    (hf : ∀ x, f x = (tree.eval (fun i ↦ x (e.symm i)) : ℝ)) (x : V → Bool) :
    ((tree.cylMarg mask).eval (fun i ↦ x (e.symm i)) : ℝ) = cylinderMarginal f S x := by
  classical
  rw [BoolTree.eval_cylMarg, cylinderMarginal_eq_sum, Rat.cast_sum, ← (piBoolEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcond : (∀ i : Fin n, mask i = true → b i = x (e.symm i)) ↔
      (∀ v ∈ S, (piBoolEquiv e b) v = x v) := by
    refine ⟨fun h v hv ↦ ?_, fun h i hi ↦ ?_⟩
    · have h1 := h (e v) ((hmask v).mpr hv)
      simpa using h1
    · have h1 := h (e.symm i) ((hmask (e.symm i)).mp (by simpa using hi))
      simpa using h1
  by_cases hc : ∀ i : Fin n, mask i = true → b i = x (e.symm i)
  · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), hf (piBoolEquiv e b)]
    congr 2; ext i; simp
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]; simp

/-- Cast equivalence for `btStepCondProbTree`. -/
lemma btStepCondProb_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (x : V → Bool) :
    ((btStepCondProbTree pTree (fun j ↦ e (trtNodes j)) zMask a k).eval
        (fun i ↦ x (e.symm i)) : ℝ) =
      finiteStepCondProb prob trtNodes Z a k x := by
  classical
  rw [btStepCondProbTree_def]
  dsimp only
  rw [finiteStepCondProb_def, BoolTree.eval_div, Rat.cast_div]
  have hnum := cylMarg_cast_eq e (Z k \ Set.range trtNodes)
    (btCovarMask (fun j ↦ e (trtNodes j)) zMask k)
    (btCovarMask_iff e trtNodes Z zMask hzMask k)
    (pTree.filter (btStepPred (fun j ↦ e (trtNodes j)) zMask a k))
    (fun y ↦ if y ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k
      then prob y else 0)
    (fun y ↦ by
      simp only [BoolTree.eval_filter, btStepPred_iff e trtNodes Z zMask hzMask a k y, hpTree y]
      split_ifs <;> simp) x
  have hden := cylMarg_cast_eq e (Z k \ Set.range trtNodes)
    (btCovarMask (fun j ↦ e (trtNodes j)) zMask k)
    (btCovarMask_iff e trtNodes Z zMask hzMask k) pTree prob hpTree x
  rw [hnum, hden]

/-- Cast equivalence for `btFiniteBSeq`. -/
lemma btFiniteBSeq_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) :
    ∀ k : ℕ, k ≤ q + 1 → ∀ x : V → Bool,
      ((btFiniteBSeq pTree yTree (fun j ↦ e (trtNodes j)) zMask a k).eval
          (fun i ↦ x (e.symm i)) : ℝ) =
        finiteBSeq prob trtNodes Z Y a k x := by
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkp : k = q + 1 := by omega
    subst hkp
    intro x
    rw [btFiniteBSeq_last]
    simp [finiteBSeq_last, hyTree x]
  | succ d ih =>
    have hk_lt : k < q + 1 := by omega
    have ih1 := ih (k + 1) (by omega) (by omega)
    intro x
    classical
    rw [btFiniteBSeq_lt _ _ _ _ _ hk_lt]
    dsimp only
    simp only [BoolTree.eval_div, Rat.cast_div]
    rw [finiteBSeq_lt prob trtNodes Z Y a hk_lt]
    let kf : Fin (q + 1) := ⟨k, hk_lt⟩
    have hnum := cylMarg_cast_eq e (Z kf \ Set.range trtNodes)
      (btCovarMask (fun j ↦ e (trtNodes j)) zMask kf)
      (btCovarMask_iff e trtNodes Z zMask hzMask kf)
      ((pTree.mul (btFiniteBSeq pTree yTree (fun j ↦ e (trtNodes j)) zMask a (k + 1))).filter
        (btStepPred (fun j ↦ e (trtNodes j)) zMask a kf))
      (fun y ↦ if y ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z)
        a kf then prob y * finiteBSeq prob trtNodes Z Y a (k + 1) y else 0)
      (fun y ↦ by
        simp only [BoolTree.eval_filter, apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_zero,
          BoolTree.eval_mul, Rat.cast_mul, btStepPred_iff e trtNodes Z zMask hzMask a kf y,
          hpTree y, ih1 y]) x
    have hden := cylMarg_cast_eq e (Z kf \ Set.range trtNodes)
      (btCovarMask (fun j ↦ e (trtNodes j)) zMask kf)
      (btCovarMask_iff e trtNodes Z zMask hzMask kf)
      (pTree.filter (btStepPred (fun j ↦ e (trtNodes j)) zMask a kf))
      (fun y ↦ if y ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z)
        a kf then prob y else 0)
      (fun y ↦ by
        simp only [BoolTree.eval_filter, btStepPred_iff e trtNodes Z zMask hzMask a kf y, hpTree y]
        split_ifs <;> simp) x
    rw [hnum, hden]

/-- Cast equivalence for `btPropensityFactor`. -/
lemma btPropensityFactor_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (x : V → Bool) :
    ((btPropensityFactor pTree (fun j ↦ e (trtNodes j)) zMask a k).eval
        (fun i ↦ x (e.symm i)) : ℝ) =
      finitePropensityFactor prob trtNodes Z a k x := by
  classical
  rw [btPropensityFactor_def]
  dsimp only
  rw [finitePropensityFactor_def, BoolTree.eval_div, Rat.cast_div]
  have hnum := cylMarg_cast_eq e (Z k \ Set.range trtNodes)
    (btCovarMask (fun j ↦ e (trtNodes j)) zMask k)
    (btCovarMask_iff e trtNodes Z zMask hzMask k)
    (pTree.filter (btStepPred (fun j ↦ e (trtNodes j)) zMask a k))
    (fun y ↦ if y ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k
      then prob y else 0)
    (fun y ↦ by
      simp only [BoolTree.eval_filter, btStepPred_iff e trtNodes Z zMask hzMask a k y, hpTree y]
      split_ifs <;> simp) x
  have hden := cylMarg_cast_eq e (Z k \ Set.range trtNodes)
    (btCovarMask (fun j ↦ e (trtNodes j)) zMask k)
    (btCovarMask_iff e trtNodes Z zMask hzMask k)
    (pTree.filter (btPastPred (fun j ↦ e (trtNodes j)) zMask a k))
    (fun y ↦ if y ∈ activePastEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k
      then prob y else 0)
    (fun y ↦ by
      simp only [BoolTree.eval_filter, btPastPred_iff e trtNodes Z zMask hzMask a k y, hpTree y]
      split_ifs <;> simp) x
  rw [hnum, hden]

/-- Cast equivalence for `btLambdaProd`. -/
lemma btLambdaProd_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (k : ℕ) (x : V → Bool) :
    ((btLambdaProd pTree (fun j ↦ e (trtNodes j)) zMask a k).eval
        (fun i ↦ x (e.symm i)) : ℝ) =
      finiteLambdaProd prob trtNodes Z a k x := by
  rw [btLambdaProd_def, finiteLambdaProd_def, eval_foldl_mul_ite, BoolTree.eval_const, one_mul,
    Rat.cast_list_prod]
  simp only [List.map_map, Function.comp_def, apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_one]
  rw [prod_map_finRange]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact btPropensityFactor_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree a j x
  · rfl

/-- Cast equivalence for `btTrueWeight`. -/
lemma btTrueWeight_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) :
    ∀ k : ℕ, k ≤ q + 1 → ∀ x : V → Bool,
      ((btTrueWeight pTree (fun j ↦ e (trtNodes j)) zMask a k).eval
          (fun i ↦ x (e.symm i)) : ℝ) =
        finiteTrueWeight prob trtNodes Z a k x := by
  intro k hk
  induction k with
  | zero => intro x; simp [btTrueWeight_zero, finiteTrueWeight_zero]
  | succ k ih =>
    have hk_lt : k < q + 1 := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hk_lt)
    intro x
    classical
    rw [btTrueWeight_succ _ _ _ _ hk_lt]
    dsimp only
    simp only [BoolTree.eval_div, Rat.cast_div]
    rw [finiteTrueWeight_succ prob trtNodes Z a hk_lt]
    let kf : Fin (q + 1) := ⟨k, hk_lt⟩
    have hnum_marg := cylMarg_cast_eq e (Z kf \ Set.range trtNodes)
      (btCovarMask (fun j ↦ e (trtNodes j)) zMask kf)
      (btCovarMask_iff e trtNodes Z zMask hzMask kf)
      (pTree.mul (btTrueWeight pTree (fun j ↦ e (trtNodes j)) zMask a k))
      (fun y ↦ prob y * finiteTrueWeight prob trtNodes Z a k y)
      (fun y ↦ by rw [BoolTree.eval_mul, Rat.cast_mul, hpTree y, ihk y]) x
    have hden := cylMarg_cast_eq e (Z kf \ Set.range trtNodes)
      (btCovarMask (fun j ↦ e (trtNodes j)) zMask kf)
      (btCovarMask_iff e trtNodes Z zMask hzMask kf)
      (pTree.filter (btStepPred (fun j ↦ e (trtNodes j)) zMask a kf))
      (fun y ↦ if y ∈ activeStepEvent (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z)
        a kf then prob y else 0)
      (fun y ↦ by
        simp only [BoolTree.eval_filter, btStepPred_iff e trtNodes Z zMask hzMask a kf y, hpTree y]
        split_ifs <;> simp) x
    rw [hden]
    congr 1
    simp only [BoolTree.eval_filter, apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_zero,
      btStepPred_iff e trtNodes Z zMask hzMask a ⟨k, hk_lt⟩ x]
    split_ifs
    · exact hnum_marg
    · rfl

/-- Cast equivalence for `btPaperEIF`. -/
lemma btPaperEIF_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (chi : ℚ) (x : V → Bool) :
    ((btPaperEIF pTree yTree (fun j ↦ e (trtNodes j)) zMask a chi).eval
        (fun i ↦ x (e.symm i)) : ℝ) =
      finitePaperEIF prob trtNodes Z Y a (chi : ℝ) x := by
  classical
  rw [btPaperEIF_def]
  dsimp only
  rw [finitePaperEIF_def, eval_foldl_add, Rat.cast_add, Rat.cast_list_sum]
  simp only [List.map_map, Function.comp_def, BoolTree.eval_mul, BoolTree.eval_div,
    BoolTree.eval_sub, BoolTree.eval_filter, BoolTree.eval_const, Rat.cast_mul, Rat.cast_div,
    Rat.cast_sub]
  have hb := btFiniteBSeq_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree Y yTree hyTree a
  have hlam := btLambdaProd_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree a
  rw [hlam (q + 1) x, ← hyTree x, hb q (Nat.le_succ q) x]
  simp only [btFullPrefixPred_iff e trtNodes a (q + 1) x]
  congr 1
  · split_ifs <;> simp
  · rw [sum_map_finRange]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hlam k.1 x, hb k.1 k.2.le x]
    simp only [btFullPrefixPred_iff e trtNodes a k.1 x]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, BoolTree.eval_const]
      split_ifs <;> simp
    · have hk1 : k.1 - 1 ≤ q + 1 := by omega
      simp only [hk0, ↓reduceIte, hb (k.1 - 1) hk1 x]
      split_ifs <;> simp

/-- Cast equivalence for `btTrueEIF`. -/
lemma btTrueEIF_cast_eq (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    (prob : (V → Bool) → ℝ) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (chi : ℚ) (x : V → Bool) :
    ((btTrueEIF pTree yTree (fun j ↦ e (trtNodes j)) zMask a chi).eval
        (fun i ↦ x (e.symm i)) : ℝ) =
      finiteTrueEIF prob trtNodes Z Y a (chi : ℝ) x := by
  rw [btTrueEIF_def]
  dsimp only
  rw [finiteTrueEIF_def, eval_foldl_add, Rat.cast_add, Rat.cast_list_sum]
  simp only [List.map_map, Function.comp_def, BoolTree.eval_mul, BoolTree.eval_sub, Rat.cast_mul,
    Rat.cast_sub]
  have hb := btFiniteBSeq_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree Y yTree hyTree a
  have hw := btTrueWeight_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree a
  rw [hw (q + 1) le_rfl x, ← hyTree x, hb q (Nat.le_succ q) x]
  congr 1
  rw [sum_map_finRange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hw k.1 k.2.le x, hb k.1 k.2.le x]
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · have hk1 : k.1 - 1 ≤ q + 1 := by omega
    simp [hk0, hb (k.1 - 1) hk1 x]

variable [DecidableEq V]

/-- Exact `ℝ`-cast equality for `btGFormulaMean`. -/
theorem gFormulaMean_eq_btGFormulaMean (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    {prob : (V → Bool) → ℝ} (hp : IsProbDist prob) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) :
    gFormulaMean hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a =
      (btGFormulaMean pTree yTree (fun j ↦ e (trtNodes j)) zMask a : ℝ) := by
  rw [gFormulaMean_eq_finite hp, btGFormulaMean_def, BoolTree.sum_eq_sum_eval, Rat.cast_sum,
    ← (piBoolEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb0 := btFiniteBSeq_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree Y yTree hyTree a 0
    (Nat.zero_le _) (piBoolEquiv e b)
  simp only [BoolTree.eval_mul, Rat.cast_mul, hpTree (piBoolEquiv e b)]
  have harg : (fun i ↦ piBoolEquiv e b (e.symm i)) = b := funext fun i ↦ by simp
  rw [harg, ← hb0, harg]

/-- Exact `ℝ`-cast equality for `btIPWEstimand`. -/
theorem ipwEstimand_eq_btIPWEstimand (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    {prob : (V → Bool) → ℝ} (hp : IsProbDist prob) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) :
    ipwEstimand hp.toPMF.toMeasure (fun j y ↦ y (trtNodes j)) Y
        (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z) (pastTrtOfNodeSet trtNodes Z) a =
      (btIPWEstimand pTree yTree (fun j ↦ e (trtNodes j)) zMask a : ℝ) := by
  classical
  rw [ipwEstimand_eq_finite hp, btIPWEstimand_def]
  dsimp only
  rw [BoolTree.sum_eq_sum_eval, Rat.cast_sum, ← (piBoolEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have harg : (fun i ↦ piBoolEquiv e b (e.symm i)) = b := funext fun i ↦ by simp
  have hlam : ((btLambdaProd pTree (fun j ↦ e (trtNodes j)) zMask a (q + 1)).eval b : ℝ) =
      finiteLambdaProd prob trtNodes Z a (q + 1) (piBoolEquiv e b) := by
    simpa only [harg] using
      btLambdaProd_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree a (q + 1) (piBoolEquiv e b)
  have hmem_iff : btFullPrefixPred (fun j ↦ e (trtNodes j)) a (q + 1) b = true ↔
      piBoolEquiv e b ∈ fullTrtPrefixEvent (fun j y ↦ y (trtNodes j)) a (q + 1) := by
    simpa only [harg] using btFullPrefixPred_iff e trtNodes a (q + 1) (piBoolEquiv e b)
  simp only [BoolTree.eval_mul, BoolTree.eval_filter, Rat.cast_mul,
    apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_zero, hmem_iff]
  rw [hpTree (piBoolEquiv e b), harg, finiteIPWIntegrand_def]
  dsimp only
  split_ifs with hmem
  · simp [hlam, hyTree (piBoolEquiv e b)]
  · simp

/-- Exact `ℝ`-cast equality for `btVariance`. -/
theorem asymptoticVariance_eq_btVariance (e : V ≃ Fin n) {prob : (V → Bool) → ℝ}
    (hp : IsProbDist prob) (pTree psiTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    {f : (V → Bool) → ℝ} (hf : f =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ (psiTree.eval (fun i ↦ x (e.symm i)) : ℝ)) :
    asymptoticVariance hp.toPMF.toMeasure f = (btVariance pTree psiTree : ℝ) := by
  rw [asymptoticVariance_def, variance_congr hf, ← asymptoticVariance_def,
    asymptoticVariance_pi_toMeasure hp, btVariance_def]
  dsimp only
  rw [Rat.cast_sub, Rat.cast_mul]
  have h1 : (∑ x : V → Bool, prob x * (psiTree.eval (fun i ↦ x (e.symm i)) : ℝ)) =
      ((pTree.mul psiTree).sum : ℝ) := by
    rw [BoolTree.sum_eq_sum_eval, Rat.cast_sum, ← (piBoolEquiv e).sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [hpTree (piBoolEquiv e b)]
  have h2 : (∑ x : V → Bool, prob x * (psiTree.eval (fun i ↦ x (e.symm i)) : ℝ) ^ 2) =
      ((pTree.mul (psiTree.mul psiTree)).sum : ℝ) := by
    rw [BoolTree.sum_eq_sum_eval, Rat.cast_sum, ← (piBoolEquiv e).sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [hpTree (piBoolEquiv e b), sq]
  rw [h1, h2, sq]

/-- Soundness of `BoolTree.checkWherePos` for strict overlap on `activeStepEvent`. -/
theorem strictOverlap_of_checkWherePos (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    {prob : (V → Bool) → ℝ} (hp : IsProbDist prob) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (a : Fin (q + 1) → Bool) (k : Fin (q + 1)) (δ : ℚ)
    (hchk : BoolTree.checkWherePos (fun r ↦ decide (δ ≤ r)) pTree
      (btStepCondProbTree pTree (fun j ↦ e (trtNodes j)) zMask a k) = true) :
    ∀ᵐ x ∂hp.toPMF.toMeasure, (δ : ℝ) ≤ hp.toPMF.toMeasure[(activeStepEvent
        (fun j y ↦ y (trtNodes j)) (pastTrtOfNodeSet trtNodes Z) a k).indicator
        (fun _ ↦ (1 : ℝ)) |
      covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z k] x := by
  rw [strictOverlap_iff_finite hp]
  intro x hx
  have hpos' : 0 < pTree.eval (fun i ↦ x (e.symm i)) := by
    have h1 : (0 : ℝ) < (pTree.eval (fun i ↦ x (e.symm i)) : ℝ) := hpTree x ▸ hx
    exact_mod_cast h1
  have hres := (BoolTree.checkWherePos_iff _ _ _).mp hchk (fun i ↦ x (e.symm i)) hpos'
  simp only [decide_eq_true_eq] at hres
  have hcast := btStepCondProb_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree a k x
  rw [← hcast]
  exact_mod_cast hres

/-- Exact `=ᵐ` bridge from `contrastEIF` of `trueEIF` to `btLinearComb` of `btTrueEIF`. -/
lemma contrast_trueEIF_ae_eq_btLinearComb {m : ℕ} (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    {prob : (V → Bool) → ℝ} (hp : IsProbDist prob) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (c : Fin m → ℚ) (a : Fin m → Fin (q + 1) → Bool) (chi : Fin m → ℚ) :
    contrastEIF (fun i ↦ (c i : ℝ)) (fun i ↦ trueEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) (a i) (chi i : ℝ)) =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ ((btLinearComb (List.finRange m) c fun i ↦
        btTrueEIF pTree yTree (fun j ↦ e (trtNodes j)) zMask (a i) (chi i)).eval
        (fun i ↦ x (e.symm i)) : ℝ) := by
  have hall := ae_all_iff.mpr fun i : Fin m ↦
    trueEIF_ae_eq_finiteTrueEIF hp trtNodes Z Y (a i) (chi i : ℝ)
  filter_upwards [hall] with x hx
  simp only [contrastEIF_apply, btLinearComb_def, eval_foldl_add, BoolTree.eval_const, zero_add,
    Rat.cast_list_sum, List.map_map, Function.comp_def, BoolTree.eval_smul, Rat.cast_mul]
  rw [sum_map_finRange]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i, btTrueEIF_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree Y yTree hyTree (a i)
    (chi i) x]

/-- Exact `=ᵐ` bridge from `contrastEIF` of `paperEIF` to `btLinearComb` of `btPaperEIF`. -/
lemma contrast_paperEIF_ae_eq_btLinearComb {m : ℕ} (e : V ≃ Fin n) (trtNodes : Fin (q + 1) → V)
    (Z : Fin (q + 1) → Set V) (zMask : Fin (q + 1) → Fin n → Bool)
    (hzMask : ∀ k v, v ∈ Z k ↔ zMask k (e v) = true)
    {prob : (V → Bool) → ℝ} (hp : IsProbDist prob) (pTree : BoolTree n)
    (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (Y : (V → Bool) → ℝ) (yTree : BoolTree n)
    (hyTree : ∀ x, Y x = (yTree.eval (fun i ↦ x (e.symm i)) : ℝ))
    (c : Fin m → ℚ) (a : Fin m → Fin (q + 1) → Bool) (chi : Fin m → ℚ) :
    contrastEIF (fun i ↦ (c i : ℝ)) (fun i ↦ paperEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) (a i) (chi i : ℝ)) =ᵐ[hp.toPMF.toMeasure]
      fun x ↦ ((btLinearComb (List.finRange m) c fun i ↦
        btPaperEIF pTree yTree (fun j ↦ e (trtNodes j)) zMask (a i) (chi i)).eval
        (fun i ↦ x (e.symm i)) : ℝ) := by
  have hall := ae_all_iff.mpr fun i : Fin m ↦
    paperEIF_ae_eq_finitePaperEIF hp trtNodes Z Y (a i) (chi i : ℝ)
  filter_upwards [hall] with x hx
  simp only [contrastEIF_apply, btLinearComb_def, eval_foldl_add, BoolTree.eval_const, zero_add,
    Rat.cast_list_sum, List.map_map, Function.comp_def, BoolTree.eval_smul, Rat.cast_mul]
  rw [sum_map_finRange]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i, btPaperEIF_cast_eq e trtNodes Z zMask hzMask prob pTree hpTree Y yTree hyTree (a i)
    (chi i) x]

end BoolTreeBridge

end Papers.arxiv_2410_01000
