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

public import Papers.arxiv_2410_01000.BoolTreeBridge

/-!
# Concrete `ex2DAG` Bayesian Networks, Errata Counterexamples, and Conjecture Refutation

Three explicit strictly positive binary Bayesian networks on the six-vertex Rotnitzky–Smucler
longitudinal causal graph `ex2DAG`, verified under standard Lean axioms via `BoolTreeBridge.lean`:
1. **Model A (`ex2ProbA`)**: pure dyadic network witnessing `ipwEstimand ≠ gFormulaMean` on
   `ex2Table2All 23`, `Var(Set 24) < Var(Set 1) < Var(Set 8)`, and strict optimality of Set 24.
2. **Model B (`ex2ProbB`)**: rational network reversing Set 1 vs Set 8, proving strict optimality
   of `ex2Table2All 24 = ({.h}, {.r})`, and refuting uniform optimality on `ex2DAG`.
3. **Model C (`ex2ProbPaperRev`)**: strictly positive `ex2DAG`-Markov network witnessing the
   `paperEIF` variance reversal (`Set 8 < Set 24`) alongside `trueEIF` reduction (`Set 24 < Set 8`).

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 4–5:
- Example 2 (`\label{ex:2}`, `\label{tab:2}`): `ex2Table2All`, `ex2ProbA_*`, `ex2ProbB_*`.
- Section 5 Conclusion (uniform optimality conjecture): `ex2_no_uniformly_optimal_table2_set`.
- Section 3 Definition 2 and Section 4 Lemma 4.2 / Theorem 4.3 errata counterexamples:
  `ex2ProbA_set24_ipw_ne_gFormula`, `ex2ProbPaperRev_paperEIF_set8_lt_set24`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### 1. Shared Parameterized `ex2DAG` Bayesian Network Setup -/

section SharedEx2Setup

/-- Canonical equivalence `Ex2Node ≃ Fin 6` mapping `(.a0, .h, .r, .q, .a1, .y)` to `0..5`. -/
def ex2Equiv : Ex2Node ≃ Fin 6 where
  toFun | .a0 => 0 | .h => 1 | .r => 2 | .q => 3 | .a1 => 4 | .y => 5
  invFun | 0 => .a0 | 1 => .h | 2 => .r | 3 => .q | 4 => .a1 | 5 => .y
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

@[simp] lemma ex2Equiv_a0 : ex2Equiv .a0 = 0 := by rfl
@[simp] lemma ex2Equiv_h : ex2Equiv .h = 1 := by rfl
@[simp] lemma ex2Equiv_r : ex2Equiv .r = 2 := by rfl
@[simp] lemma ex2Equiv_q : ex2Equiv .q = 3 := by rfl
@[simp] lemma ex2Equiv_a1 : ex2Equiv .a1 = 4 := by rfl
@[simp] lemma ex2Equiv_y : ex2Equiv .y = 5 := by rfl
@[simp] lemma ex2Equiv_symm_5 : ex2Equiv.symm 5 = .y := by rfl

private def bernQ (p : ℚ) (b : Bool) : ℚ := if b then p else 1 - p
private lemma bernQ_pos {p : ℚ} (hp : 0 < p ∧ p < 1) (b : Bool) : 0 < bernQ p b := by
  cases b <;> simp [bernQ] <;> linarith
private lemma bernQ_sum (p : ℚ) : (bernQ p true : ℝ) + (bernQ p false : ℝ) = 1 := by
  simp only [bernQ, ↓reduceIte, Bool.false_eq_true, Rat.cast_sub, Rat.cast_one]; ring

/-- Parameterized conditional probability table family on `ex2DAG`. -/
def mkEx2CPT (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ) (py : Bool → Bool → ℚ) :
    ∀ v : Ex2Node, (ex2DAG.inNeighborSet v → Bool) → Bool → ℝ
  | .a0, _, b => (bernQ pa0 b : ℝ)
  | .h, _, b => (bernQ ph b : ℝ)
  | .r, pa, b => (bernQ (pr (pa ⟨.a0, by simp⟩) (pa ⟨.h, by simp⟩)) b : ℝ)
  | .q, pa, b => (bernQ (pq (pa ⟨.r, by simp⟩)) b : ℝ)
  | .a1, pa, b => (bernQ (pa1 (pa ⟨.h, by simp⟩)) b : ℝ)
  | .y, pa, b => (bernQ (py (pa ⟨.q, by simp⟩) (pa ⟨.a1, by simp⟩)) b : ℝ)

/-- Joint probability mass function `bayesianJointDist ex2DAG (mkEx2CPT ...)` on `ex2DAG`. -/
def mkEx2Prob (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ) (py : Bool → Bool → ℚ) :
    (Ex2Node → Bool) → ℝ :=
  bayesianJointDist (α := fun _ ↦ Bool) ex2DAG (mkEx2CPT pa0 ph pr pq pa1 py)
lemma mkEx2Prob_def (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ) (py : Bool → Bool → ℚ) :
    mkEx2Prob pa0 ph pr pq pa1 py =
      bayesianJointDist (α := fun _ ↦ Bool) ex2DAG (mkEx2CPT pa0 ph pr pq pa1 py) := by rfl
/-- Computable rational joint mass function on `Fin 6 → Bool` matching `mkEx2Prob`. -/
def mkEx2ProbQ (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ) (py : Bool → Bool → ℚ)
    (b : Fin 6 → Bool) : ℚ :=
  bernQ pa0 (b 0) * bernQ ph (b 1) * bernQ (pr (b 0) (b 1)) (b 2) *
    bernQ (pq (b 2)) (b 3) * bernQ (pa1 (b 1)) (b 4) * bernQ (py (b 3) (b 4)) (b 5)
/-- Computable `BoolTree 6` storing the exact rational joint probabilities `mkEx2ProbQ`. -/
def mkEx2PTree (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ) (py : Bool → Bool → ℚ) :
    BoolTree 6 := BoolTree.ofFun (mkEx2ProbQ pa0 ph pr pq pa1 py)
lemma mkEx2PTree_def (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ)
    (py : Bool → Bool → ℚ) :
    mkEx2PTree pa0 ph pr pq pa1 py = BoolTree.ofFun (mkEx2ProbQ pa0 ph pr pq pa1 py) := by rfl

/-- Positivity and unit-interval bounds on the six rational CPT parameter families of `ex2DAG`. -/
abbrev Ex2OpenUnit (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ)
    (py : Bool → Bool → ℚ) : Prop :=
  (0 < pa0 ∧ pa0 < 1) ∧ (0 < ph ∧ ph < 1) ∧ (∀ a h, 0 < pr a h ∧ pr a h < 1) ∧
    (∀ r, 0 < pq r ∧ pq r < 1) ∧ (∀ h, 0 < pa1 h ∧ pa1 h < 1) ∧
    (∀ q a, 0 < py q a ∧ py q a < 1)

private lemma mkEx2CPT_pos {pa0 ph : ℚ} {pr : Bool → Bool → ℚ} {pq pa1 : Bool → ℚ}
    {py : Bool → Bool → ℚ} (h : Ex2OpenUnit pa0 ph pr pq pa1 py) (v : Ex2Node)
    (u : ex2DAG.inNeighborSet v → Bool) (b : Bool) : 0 < mkEx2CPT pa0 ph pr pq pa1 py v u b := by
  cases v <;> dsimp only [mkEx2CPT]
  · exact_mod_cast bernQ_pos h.1 b
  · exact_mod_cast bernQ_pos h.2.1 b
  · exact_mod_cast bernQ_pos (h.2.2.1 _ _) b
  · exact_mod_cast bernQ_pos (h.2.2.2.1 _) b
  · exact_mod_cast bernQ_pos (h.2.2.2.2.1 _) b
  · exact_mod_cast bernQ_pos (h.2.2.2.2.2 _ _) b

/-- Any parameter tuple in `(0, 1)` defines a valid CPT family on `ex2DAG`. -/
theorem isCondProbTableFamily_mkEx2CPT {pa0 ph : ℚ} {pr : Bool → Bool → ℚ} {pq pa1 : Bool → ℚ}
    {py : Bool → Bool → ℚ} (h : Ex2OpenUnit pa0 ph pr pq pa1 py) :
    IsCondProbTableFamily (α := fun _ ↦ Bool) ex2DAG (mkEx2CPT pa0 ph pr pq pa1 py) := by
  rw [isCondProbTableFamily_iff]; intro v u
  exact ⟨fun b ↦ (mkEx2CPT_pos h v u b).le,
    by cases v <;> simpa [Fintype.sum_bool, mkEx2CPT] using bernQ_sum _⟩

/-- `mkEx2Prob` is a valid probability distribution on `Ex2Node → Bool`. -/
theorem isProbDist_mkEx2Prob {pa0 ph : ℚ} {pr : Bool → Bool → ℚ} {pq pa1 : Bool → ℚ}
    {py : Bool → Bool → ℚ} (h : Ex2OpenUnit pa0 ph pr pq pa1 py) :
    IsProbDist (mkEx2Prob pa0 ph pr pq pa1 py) :=
  isProbDist_bayesianJointDist isAcyclic_ex2DAG (isCondProbTableFamily_mkEx2CPT h)

/-- `mkEx2Prob` is strictly positive on every configuration `x : Ex2Node → Bool`. -/
theorem mkEx2Prob_pos {pa0 ph : ℚ} {pr : Bool → Bool → ℚ} {pq pa1 : Bool → ℚ}
    {py : Bool → Bool → ℚ} (h : Ex2OpenUnit pa0 ph pr pq pa1 py) (x : Ex2Node → Bool) :
    0 < mkEx2Prob pa0 ph pr pq pa1 py x := by
  rw [mkEx2Prob_def, bayesianJointDist_apply]
  exact Finset.prod_pos fun v _ ↦ mkEx2CPT_pos h v _ (x v)

/-- `mkEx2Prob` satisfies the directed global Markov property for `ex2DAG`. -/
theorem isDirectedGlobalMarkov_mkEx2Prob {pa0 ph : ℚ} {pr : Bool → Bool → ℚ} {pq pa1 : Bool → ℚ}
    {py : Bool → Bool → ℚ} (h : Ex2OpenUnit pa0 ph pr pq pa1 py) :
    IsDirectedGlobalMarkov ex2DAG
      (blockCondIndep (fun v (x : Ex2Node → Bool) ↦ x v)
        (isProbDist_mkEx2Prob h).toPMF.toMeasure) :=
  isDirectedGlobalMarkov_blockCondIndep_of_cpt isAcyclic_ex2DAG (isCondProbTableFamily_mkEx2CPT h)

/-- Exact pointwise agreement between `mkEx2Prob` and the rational `BoolTree` `mkEx2PTree`. -/
theorem mkEx2Prob_eq_mkEx2PTree (pa0 ph : ℚ) (pr : Bool → Bool → ℚ) (pq pa1 : Bool → ℚ)
    (py : Bool → Bool → ℚ) (x : Ex2Node → Bool) :
    mkEx2Prob pa0 ph pr pq pa1 py x =
      ((mkEx2PTree pa0 ph pr pq pa1 py).eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ) := by
  rw [mkEx2Prob_def, bayesianJointDist_apply, mkEx2PTree_def, BoolTree.eval_ofFun, mkEx2ProbQ]
  have hprod : (∏ v : Ex2Node, mkEx2CPT pa0 ph pr pq pa1 py v (fun w ↦ x w.1) (x v)) =
      (bernQ pa0 (x .a0) : ℝ) * (bernQ ph (x .h) : ℝ) *
        (bernQ (pr (x .a0) (x .h)) (x .r) : ℝ) * (bernQ (pq (x .r)) (x .q) : ℝ) *
        (bernQ (pa1 (x .h)) (x .a1) : ℝ) * (bernQ (py (x .q) (x .a1)) (x .y) : ℝ) := by
    change Finset.prod ({.a0, .h, .r, .q, .a1, .y} : Finset Ex2Node) _ = _
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      reduceCtorEq, or_self, not_false_eq_true, mkEx2CPT]; ring
  rw [hprod]; push_cast; rfl

/-- Any strictly positive distribution on `Ex2Node → Bool` satisfies uniform strict overlap
(`δ > 0`) for every adjustment set `Z : Fin 2 → Set Ex2Node`, regime `b`, and stage `k`. -/
theorem strictOverlap_of_pos_ex2 {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (hpos : ∀ x, 0 < prob x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Z : Fin 2 → Set Ex2Node) (b : Fin 2 → Bool) (k : Fin 2),
      ∀ᵐ x ∂hp.toPMF.toMeasure, δ ≤ hp.toPMF.toMeasure[(activeStepEvent
          (fun j y ↦ y (ex2Trt j)) (pastTrtOfNodeSet ex2Trt Z) b k).indicator
          (fun _ ↦ (1 : ℝ)) | covarSigmaOfNodeSet (fun v x ↦ x v) ex2Trt Z k] x := by
  classical
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty prob
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hpos x
  refine ⟨δ, hδ_pos, fun Z b k ↦ ?_⟩
  rw [strictOverlap_iff_finite hp]; intro x _; rw [finiteStepCondProb_def]
  let S := Z k \ Set.range ex2Trt
  let E := activeStepEvent (fun j (y : Ex2Node → Bool) ↦ y (ex2Trt j))
    (pastTrtOfNodeSet ex2Trt Z) b k
  let x' : Ex2Node → Bool := fun v ↦ if v = .a0 then b 0 else if v = .a1 then b 1 else x v
  have hx'_agree : ∀ v ∈ S, x' v = x v := fun v hv ↦ by
    have h0 : v ≠ .a0 := fun h ↦ hv.2 ⟨0, by rw [ex2Trt_zero, h]⟩
    have h1 : v ≠ .a1 := fun h ↦ hv.2 ⟨1, by rw [ex2Trt_one, h]⟩
    simp [x', h0, h1]
  have hx'_mem : x' ∈ E := by
    rw [mem_activeStepEvent_iff]
    exact ⟨by fin_cases k <;> simp [x'], fun j _ _ ↦ by fin_cases j <;> simp [x']⟩
  have hnum_ge : δ ≤ cylinderMarginal (fun y ↦ if y ∈ E then prob y else 0) S x := by
    rw [cylinderMarginal_eq_sum]
    have hle := Finset.single_le_sum (f := fun y : Ex2Node → Bool ↦
      if ∀ v ∈ S, y v = x v then (if y ∈ E then prob y else 0) else 0)
      (fun y _ ↦ by split_ifs; exacts [hp.nonneg y, le_rfl, le_rfl]) (Finset.mem_univ x')
    rw [ite_eq_left_iff.mpr fun h ↦ (h hx'_agree).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hx'_mem).elim] at hle
    exact (Finset.inf'_le prob (Finset.mem_univ x')).trans hle
  have hden_pos : 0 < cylinderMarginal prob S x := by
    rw [cylinderMarginal_eq_sum]; exact lt_of_lt_of_le (hpos x) <| by
      simpa using Finset.single_le_sum (f := fun y : Ex2Node → Bool ↦
        if ∀ v ∈ S, y v = x v then prob y else 0)
        (fun y _ ↦ by split_ifs; exacts [hp.nonneg y, le_rfl]) (Finset.mem_univ x)
  have hden_le : cylinderMarginal prob S x ≤ 1 := by
    rw [cylinderMarginal_eq_sum, ← hp.sum_eq_one]
    exact Finset.sum_le_sum fun y _ ↦ by split_ifs; exacts [le_rfl, hp.nonneg y]
  rw [le_div_iff₀ hden_pos]
  exact (mul_le_of_le_one_right hδ_pos.le hden_le).trans hnum_ge

/-- Binary end-of-study outcome $Y(x) = \mathbf{1}\{x_Y = \mathrm{true}\}$ on `Ex2Node → Bool`. -/
def ex2Y (x : Ex2Node → Bool) : ℝ := if x .y then 1 else 0
lemma ex2Y_def : ex2Y = fun x ↦ if x .y then 1 else 0 := by rfl

/-- Computable `BoolTree 6` representation of `ex2Y`. -/
def ex2YTree : BoolTree 6 := BoolTree.ofFun fun b ↦ if b 5 then 1 else 0
lemma ex2Y_eq_ex2YTree (x : Ex2Node → Bool) :
    ex2Y x = (ex2YTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ) := by
  simp only [ex2Y, ex2YTree, BoolTree.eval_ofFun, ex2Equiv_symm_5]; split_ifs <;> simp

/-- `ex2Y` is measurable with respect to `blockSigma (fun v x ↦ x v) {.y}`. -/
theorem measurable_ex2Y_blockSigma :
    Measurable[blockSigma (fun v (x : Ex2Node → Bool) ↦ x v) {.y}] ex2Y := by
  have hblk : blockSigma (fun v (x : Ex2Node → Bool) ↦ x v) {.y} =
      MeasurableSpace.comap (fun x : Ex2Node → Bool ↦ x .y) inferInstance := by
    simp [blockSigma_def]
  rw [hblk]
  exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (comap_measurable _)

/-- `ex2Y` belongs to $L^2$ under any discrete product probability distribution `hp`. -/
theorem memLp_ex2Y {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob) :
    MemLp ex2Y 2 hp.toPMF.toMeasure := memLp_pi_fun hp ex2Y

/-- Constant treatment regime `a = (true, true)` on `Fin 2`. -/
def a11 : Fin 2 → Bool := ![true, true]
lemma a11_def : a11 = ![true, true] := by rfl

/-- All 26 sufficient time-dependent adjustment sets on `ex2DAG`, 0-indexed (`i : Fin 26`). -/
def ex2Table2All (i : Fin 26) : Fin 2 → Set Ex2Node :=
  match i.1 with
  | 0  => ![∅, {.a0, .q}]        | 1  => ![∅, {.a0, .r}]        | 2  => ![∅, {.a0, .h}]
  | 3  => ![∅, {.a0, .q, .r}]    | 4  => ![∅, {.a0, .q, .h}]    | 5  => ![∅, {.a0, .r, .h}]
  | 6  => ![∅, {.a0, .q, .r, .h}] | 7  => ![{.h}, {.a0, .q, .h}] | 8  => ![{.h}, {.a0, .r, .h}]
  | 9  => ![{.h}, {.a0, .r, .q, .h}] | 10 => ![{.h}, {.a0, .h}] | 11 => ![∅, {.q}]
  | 12 => ![∅, {.r}]             | 13 => ![∅, {.q, .r}]         | 14 => ![∅, {.q, .h}]
  | 15 => ![∅, {.r, .h}]         | 16 => ![∅, {.q, .r, .h}]     | 17 => ![{.h}, {.q, .h}]
  | 18 => ![{.h}, {.r, .h}]      | 19 => ![{.h}, {.r, .q, .h}]  | 20 => ![{.h}, {.a0, .q}]
  | 21 => ![{.h}, {.a0, .r}]     | 22 => ![{.h}, {.a0, .r, .q}] | 23 => ![{.h}, {.q}]
  | 24 => ![{.h}, {.r}]          | _  => ![{.h}, {.r, .q}]

/-- Treatment assignment family `A j x = x (ex2Trt j)` on `Ex2Node → Bool`. -/
abbrev ex2TrtA : Fin 2 → (Ex2Node → Bool) → Bool := fun j x ↦ x (ex2Trt j)
/-- Covariate $\sigma$-algebra family for adjustment set `ex2Table2All i`. -/
abbrev ex2Cov (i : Fin 26) : Fin 2 → MeasurableSpace (Ex2Node → Bool) :=
  covarSigmaOfNodeSet (fun v x ↦ x v) ex2Trt (ex2Table2All i)
/-- Past-treatment index family for adjustment set `ex2Table2All i`. -/
noncomputable abbrev ex2Past (i : Fin 26) : Fin 2 → Finset (Fin 2) :=
  pastTrtOfNodeSet ex2Trt (ex2Table2All i)
/-- Nonparametric efficient influence function `trueEIF` for adjustment set `ex2Table2All i`. -/
noncomputable abbrev ex2TrueEIF (P : Measure (Ex2Node → Bool)) (i : Fin 26) (chi : ℝ) :
    (Ex2Node → Bool) → ℝ := trueEIF P ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 chi
/-- Unadjusted influence function `paperEIF` for adjustment set `ex2Table2All i`. -/
noncomputable abbrev ex2PaperEIF (P : Measure (Ex2Node → Bool)) (i : Fin 26) (chi : ℝ) :
    (Ex2Node → Bool) → ℝ := paperEIF P ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 chi

private def mkMask6 (a0 h r q : Bool) : Fin 6 → Bool
  | 0 => a0 | 1 => h | 2 => r | 3 => q | 4 => false | 5 => false

/-- Computable Boolean coordinate masks on `Fin 6` for all 26 adjustment sets `ex2Table2All`. -/
def ex2Table2Mask (i : Fin 26) : Fin 2 → Fin 6 → Bool :=
  let m0 := mkMask6 false false false false
  let mh := mkMask6 false true false false
  match i.1 with
  | 0  => ![m0, mkMask6 true  false false true ] | 1  => ![m0, mkMask6 true  false true  false]
  | 2  => ![m0, mkMask6 true  true  false false] | 3  => ![m0, mkMask6 true  false true  true ]
  | 4  => ![m0, mkMask6 true  true  false true ] | 5  => ![m0, mkMask6 true  true  true  false]
  | 6  => ![m0, mkMask6 true  true  true  true ] | 7  => ![mh, mkMask6 true  true  false true ]
  | 8  => ![mh, mkMask6 true  true  true  false] | 9  => ![mh, mkMask6 true  true  true  true ]
  | 10 => ![mh, mkMask6 true  true  false false] | 11 => ![m0, mkMask6 false false false true ]
  | 12 => ![m0, mkMask6 false false true  false] | 13 => ![m0, mkMask6 false false true  true ]
  | 14 => ![m0, mkMask6 false true  false true ] | 15 => ![m0, mkMask6 false true  true  false]
  | 16 => ![m0, mkMask6 false true  true  true ] | 17 => ![mh, mkMask6 false true  false true ]
  | 18 => ![mh, mkMask6 false true  true  false] | 19 => ![mh, mkMask6 false true  true  true ]
  | 20 => ![mh, mkMask6 true  false false true ] | 21 => ![mh, mkMask6 true  false true  false]
  | 22 => ![mh, mkMask6 true  false true  true ] | 23 => ![mh, mkMask6 false false false true ]
  | 24 => ![mh, mkMask6 false false true  false] | _  => ![mh, mkMask6 false false true  true ]

private lemma mem_mkMask6_cases :
    (∀ v, v ∈ (∅ : Set Ex2Node) ↔ mkMask6 false false false false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.h} : Set Ex2Node) ↔ mkMask6 false true false false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.q} : Set Ex2Node) ↔ mkMask6 false false false true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.r} : Set Ex2Node) ↔ mkMask6 false false true false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.q, .r} : Set Ex2Node) ↔ mkMask6 false false true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.r, .q} : Set Ex2Node) ↔ mkMask6 false false true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.q, .h} : Set Ex2Node) ↔ mkMask6 false true false true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.r, .h} : Set Ex2Node) ↔ mkMask6 false true true false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.q, .r, .h} : Set Ex2Node) ↔ mkMask6 false true true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.r, .q, .h} : Set Ex2Node) ↔ mkMask6 false true true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .q} : Set Ex2Node) ↔ mkMask6 true false false true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .r} : Set Ex2Node) ↔ mkMask6 true false true false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .h} : Set Ex2Node) ↔ mkMask6 true true false false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .q, .r} : Set Ex2Node) ↔ mkMask6 true false true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .r, .q} : Set Ex2Node) ↔ mkMask6 true false true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .q, .h} : Set Ex2Node) ↔ mkMask6 true true false true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .r, .h} : Set Ex2Node) ↔ mkMask6 true true true false (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .q, .r, .h} : Set Ex2Node) ↔ mkMask6 true true true true (ex2Equiv v) = true) ∧
    (∀ v, v ∈ ({.a0, .r, .q, .h} : Set Ex2Node) ↔
      mkMask6 true true true true (ex2Equiv v) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro v; cases v <;> simp [mkMask6])

/-- Exact membership equivalence between `ex2Table2All` and `ex2Table2Mask`. -/
theorem ex2Table2Mask_iff (i : Fin 26) (k : Fin 2) (v : Ex2Node) :
    v ∈ ex2Table2All i k ↔ ex2Table2Mask i k (ex2Equiv v) = true := by
  obtain ⟨h0, hH, hQ, hR, hQR, hRQ, hQH, hRH, hQRH, hRQH, hAQ, hAR, hAH, hAQR, hARQ, hAQH, hARH,
    hAQRH, hARQH⟩ := mem_mkMask6_cases
  rcases k with ⟨_ | _ | k, hk⟩
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | n, _⟩ <;> first | exact h0 v | exact hH v
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | n, _⟩ <;>
      (first
        | exact hQ v | exact hR v | exact hQR v | exact hRQ v | exact hQH v | exact hRH v
        | exact hQRH v | exact hRQH v | exact hAQ v | exact hAR v | exact hAH v | exact hAQR v
        | exact hARQ v | exact hAQH v | exact hARH v | exact hAQRH v | exact hARQH v)
  · omega

private def ex2TrtIdx : Fin 2 → Fin 6 := ![0, 4]
private lemma ex2TrtIdx_eq : (fun j ↦ ex2Equiv (ex2Trt j)) = ex2TrtIdx := by
  ext j; fin_cases j <;> simp [ex2TrtIdx]

private def forceRat {α : Type*} (q : ℚ) (k : ℚ → α) : α :=
  match q with
  | ⟨.ofNat n, d, hd, hc⟩ => k ⟨.ofNat n, d, hd, hc⟩
  | ⟨.negSucc n, d, hd, hc⟩ => k ⟨.negSucc n, d, hd, hc⟩
private lemma forceRat_eq {α : Type*} (q : ℚ) (k : ℚ → α) : forceRat q k = k q := by
  rcases q with ⟨_ | _, _, _, _⟩ <;> rfl

private def forceTree {α : Type*} : {n : ℕ} → BoolTree n → (BoolTree n → α) → α
  | 0, .leaf q, k => forceRat q fun q' ↦ k (.leaf q')
  | _ + 1, .node f t, k => forceTree f fun f' ↦ forceTree t fun t' ↦ k (.node f' t')
private lemma forceTree_eq {α : Type*} {n : ℕ} (t : BoolTree n) (k : BoolTree n → α) :
    forceTree t k = k t := by
  induction t generalizing α with
  | leaf q => simp [forceTree, forceRat_eq]
  | node f t ihf iht => simp [forceTree, ihf, iht]

private def cylMargStrict : {n : ℕ} → (Fin n → Bool) → BoolTree n → BoolTree n
  | 0, _, .leaf q => .leaf q
  | _ + 1, mask, .node f t =>
    let f' := cylMargStrict (fun i ↦ mask i.succ) f
    let t' := cylMargStrict (fun i ↦ mask i.succ) t
    if mask 0 then .node f' t' else forceTree (f'.add t') fun s ↦ .node s s
private lemma cylMargStrict_eq {n : ℕ} (mask : Fin n → Bool) (t : BoolTree n) :
    cylMargStrict mask t = t.cylMarg mask := by
  induction n with
  | zero => cases t; rfl
  | succ n ih =>
    cases t; change (if mask 0 then _ else forceTree _ _) = (if mask 0 then _ else _)
    rw [ih, ih, forceTree_eq]
private def btSumMoments : {n : ℕ} → BoolTree n → BoolTree n → ℚ × ℚ
  | 0, .leaf p, .leaf v => (p * v, p * (v * v))
  | _ + 1, .node pf pt, .node vf vt =>
    match btSumMoments pf vf, btSumMoments pt vt with | (m1, s1), (m2, s2) => (m1 + m2, s1 + s2)
private lemma btSumMoments_eq {n : ℕ} (p v : BoolTree n) :
    btSumMoments p v = ((p.mul v).sum, (p.mul (v.mul v)).sum) := by
  induction n with
  | zero => cases p; cases v; rfl
  | succ n ih =>
    cases p with | node pf pt => cases v with | node vf vt =>
    change (match btSumMoments pf vf, btSumMoments pt vt with
      | (m1, s1), (m2, s2) => (m1 + m2, s1 + s2)) =
      ((pf.mul vf).sum + (pt.mul vt).sum, (pf.mul (vf.mul vf)).sum + (pt.mul (vt.mul vt)).sum)
    rw [ih pf vf, ih pt vt]

private def bt2VarFast (pTree yTree : BoolTree 6) (zMask : Fin 2 → Fin 6 → Bool) (chi : ℚ) : ℚ :=
  let m0 := btCovarMask ex2TrtIdx zMask 0; let s0 := btStepPred ex2TrtIdx zMask a11 0
  let m1 := btCovarMask ex2TrtIdx zMask 1; let s1 := btStepPred ex2TrtIdx zMask a11 1
  forceTree ((cylMargStrict m1 ((pTree.mul yTree).filter s1)).div
      (cylMargStrict m1 (pTree.filter s1))) fun b1 ↦
  forceTree ((cylMargStrict m0 ((pTree.mul b1).filter s0)).div
      (cylMargStrict m0 (pTree.filter s0))) fun b0 ↦
  forceTree (((cylMargStrict m0 (pTree.mul (BoolTree.const 6 1))).filter s0).div
      (cylMargStrict m0 (pTree.filter s0))) fun w1 ↦
  forceTree (((cylMargStrict m1 (pTree.mul w1)).filter s1).div
      (cylMargStrict m1 (pTree.filter s1))) fun w2 ↦
  let psi := ((w2.mul (yTree.sub b1)).add
    ((BoolTree.const 6 1).mul (b0.sub (BoolTree.const 6 chi)))).add (w1.mul (b1.sub b0))
  match btSumMoments pTree psi with | (m, s) => s - m * m

private lemma bt2VarFast_eq (pTree yTree : BoolTree 6) (zMask : Fin 2 → Fin 6 → Bool) (chi : ℚ) :
    bt2VarFast pTree yTree zMask chi =
      btVariance pTree (btTrueEIF pTree yTree ex2TrtIdx zMask a11 chi) := by
  dsimp only [bt2VarFast]
  simp only [forceTree_eq, cylMargStrict_eq, btSumMoments_eq, btVariance_def]
  have hb1 := (btFiniteBSeq_lt pTree yTree ex2TrtIdx zMask a11 (by decide : 1 < 2)).trans
    (by rw [btFiniteBSeq_last])
  have hb0 := btFiniteBSeq_lt pTree yTree ex2TrtIdx zMask a11 (by decide : 0 < 2)
  have hw1 := (btTrueWeight_succ pTree ex2TrtIdx zMask a11 (by decide : 0 < 2)).trans
    (by rw [btTrueWeight_zero])
  have hw2 := btTrueWeight_succ pTree ex2TrtIdx zMask a11 (by decide : 1 < 2)
  rw [btTrueEIF_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceEqDiff, ↓reduceIte,
    btTrueWeight_zero, hw2, hw1, hb0, hb1]
  rfl

private lemma ex2_gFormulaMean_eq_bt {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    (i : Fin 26) :
    gFormulaMean hp.toPMF.toMeasure ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 =
      (btGFormulaMean pTree ex2YTree ex2TrtIdx (ex2Table2Mask i) a11 : ℝ) := by
  rw [← ex2TrtIdx_eq]
  exact gFormulaMean_eq_btGFormulaMean ex2Equiv ex2Trt (ex2Table2All i) (ex2Table2Mask i)
    (ex2Table2Mask_iff i) hp pTree hpTree ex2Y ex2YTree ex2Y_eq_ex2YTree a11

private lemma ex2_ipw_ne_gFormula_of_bt {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    (i : Fin 26)
    (hne : btIPWEstimand pTree ex2YTree ex2TrtIdx (ex2Table2Mask i) a11 ≠
      btGFormulaMean pTree ex2YTree ex2TrtIdx (ex2Table2Mask i) a11) :
    ipwEstimand hp.toPMF.toMeasure ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 ≠
      gFormulaMean hp.toPMF.toMeasure ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 := by
  rw [ex2_gFormulaMean_eq_bt hp pTree hpTree i, ← ex2TrtIdx_eq,
    ipwEstimand_eq_btIPWEstimand ex2Equiv ex2Trt (ex2Table2All i) (ex2Table2Mask i)
      (ex2Table2Mask_iff i) hp pTree hpTree ex2Y ex2YTree ex2Y_eq_ex2YTree a11, ex2TrtIdx_eq]
  exact_mod_cast hne

private lemma ex2_var_trueEIF_eq_fast {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    (i : Fin 26) {chiR : ℝ} (chi : ℚ) (hchi : chiR = (chi : ℝ)) :
    asymptoticVariance hp.toPMF.toMeasure (ex2TrueEIF hp.toPMF.toMeasure i chiR) =
      (bt2VarFast pTree ex2YTree (ex2Table2Mask i) chi : ℝ) := by
  subst hchi; rw [bt2VarFast_eq, ← ex2TrtIdx_eq]
  exact asymptoticVariance_eq_btVariance ex2Equiv hp pTree _ hpTree
    ((trueEIF_ae_eq_finiteTrueEIF hp ex2Trt (ex2Table2All i) ex2Y a11 (chi : ℝ)).trans
      (Filter.EventuallyEq.of_eq (funext fun x ↦
        (btTrueEIF_cast_eq ex2Equiv ex2Trt (ex2Table2All i) (ex2Table2Mask i) (ex2Table2Mask_iff i)
          prob pTree hpTree ex2Y ex2YTree ex2Y_eq_ex2YTree a11 chi x).symm)))

private lemma ex2_var_trueEIF_lt_of_fast {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    (i j : Fin 26) {chiR : ℝ} (chi : ℚ) (hchi : chiR = (chi : ℝ))
    (hlt : bt2VarFast pTree ex2YTree (ex2Table2Mask i) chi <
      bt2VarFast pTree ex2YTree (ex2Table2Mask j) chi) :
    asymptoticVariance hp.toPMF.toMeasure (ex2TrueEIF hp.toPMF.toMeasure i chiR) <
      asymptoticVariance hp.toPMF.toMeasure (ex2TrueEIF hp.toPMF.toMeasure j chiR) := by
  rw [ex2_var_trueEIF_eq_fast hp pTree hpTree i chi hchi,
    ex2_var_trueEIF_eq_fast hp pTree hpTree j chi hchi]; exact_mod_cast hlt

private lemma ex2_var_paperEIF_eq_bt {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    (i : Fin 26) {chiR : ℝ} (chi : ℚ) (hchi : chiR = (chi : ℝ)) :
    asymptoticVariance hp.toPMF.toMeasure (ex2PaperEIF hp.toPMF.toMeasure i chiR) =
      (btVariance pTree (btPaperEIF pTree ex2YTree ex2TrtIdx (ex2Table2Mask i) a11 chi) : ℝ) := by
  subst hchi; rw [← ex2TrtIdx_eq]
  exact asymptoticVariance_eq_btVariance ex2Equiv hp pTree _ hpTree
    ((paperEIF_ae_eq_finitePaperEIF hp ex2Trt (ex2Table2All i) ex2Y a11 (chi : ℝ)).trans
      (Filter.EventuallyEq.of_eq (funext fun x ↦
        (btPaperEIF_cast_eq ex2Equiv ex2Trt (ex2Table2All i) (ex2Table2Mask i) (ex2Table2Mask_iff i)
          prob pTree hpTree ex2Y ex2YTree ex2Y_eq_ex2YTree a11 chi x).symm)))

private def checkAllGFormulaEq (pTree : BoolTree 6) (chi : ℚ) : Bool :=
  forceTree pTree fun p' ↦ forceTree ex2YTree fun y' ↦
    (List.finRange 26).all fun i ↦
      decide (btGFormulaMean p' y' ex2TrtIdx (ex2Table2Mask i) a11 = chi)

private lemma ex2_gFormulaMean_all_eq {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    {chiR : ℝ} (chi : ℚ) (hchi : chiR = (chi : ℝ))
    (hchk : checkAllGFormulaEq pTree chi = true) (i : Fin 26) :
    gFormulaMean hp.toPMF.toMeasure ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 = chiR := by
  rw [checkAllGFormulaEq, forceTree_eq, forceTree_eq] at hchk
  rw [hchi, ex2_gFormulaMean_eq_bt hp pTree hpTree i]
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk i (List.mem_finRange i))

private def checkStrictOptimal (pTree : BoolTree 6) (chi : ℚ) (iBest : Fin 26) : Bool :=
  forceTree pTree fun p' ↦ forceTree ex2YTree fun y' ↦
    forceRat (bt2VarFast p' y' (ex2Table2Mask iBest) chi) fun vBest ↦
      (List.finRange 26).all fun i ↦
        if i == iBest then true else decide (vBest < bt2VarFast p' y' (ex2Table2Mask i) chi)

private lemma ex2_strictOptimal_of_check {prob : (Ex2Node → Bool) → ℝ} (hp : IsProbDist prob)
    (pTree : BoolTree 6) (hpTree : ∀ x, prob x = (pTree.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ))
    {chiR : ℝ} (chi : ℚ) (hchi : chiR = (chi : ℝ)) (iBest : Fin 26)
    (hchk : checkStrictOptimal pTree chi iBest = true) (i : Fin 26) (hi : i ≠ iBest) :
    asymptoticVariance hp.toPMF.toMeasure (ex2TrueEIF hp.toPMF.toMeasure iBest chiR) <
      asymptoticVariance hp.toPMF.toMeasure (ex2TrueEIF hp.toPMF.toMeasure i chiR) := by
  rw [checkStrictOptimal, forceTree_eq, forceTree_eq, forceRat_eq] at hchk
  have hall := List.all_eq_true.mp hchk i (List.mem_finRange i)
  have hbeq : (i == iBest) = false := beq_false_of_ne hi
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
  exact ex2_var_trueEIF_lt_of_fast hp pTree hpTree iBest i chi hchi hall

end SharedEx2Setup

/-! ### 2. Model A (`ex2ProbA`, Pure Dyadic): Set 1 < Set 8, Set 24 Strictly Optimal -/

section ModelA

private def ex2PA_pr : Bool → Bool → ℚ
  | false, false => 3 / 4 | false, true => 1 / 4 | true, false => 1 / 4 | true, true => 3 / 4
private def ex2PA_pq : Bool → ℚ | false => 3 / 8 | true => 3 / 4
private def ex2PA_pa1 : Bool → ℚ | false => 7 / 8 | true => 1 / 8
private def ex2PA_py : Bool → Bool → ℚ | true, true => 1 / 4 | _, _ => 3 / 4

/-- Model A joint probability distribution on `Ex2Node → Bool` (pure dyadic parameters). -/
def ex2ProbA : (Ex2Node → Bool) → ℝ :=
  mkEx2Prob (1 / 2) (3 / 4) ex2PA_pr ex2PA_pq ex2PA_pa1 ex2PA_py
/-- Computable `BoolTree 6` for Model A. -/
def ex2PTreeA : BoolTree 6 := mkEx2PTree (1 / 2) (3 / 4) ex2PA_pr ex2PA_pq ex2PA_pa1 ex2PA_py
private lemma ex2PA_valid : Ex2OpenUnit (1 / 2) (3 / 4) ex2PA_pr ex2PA_pq ex2PA_pa1 ex2PA_py := by
  decide +kernel

/-- `ex2ProbA` is a valid probability distribution on `Ex2Node → Bool`. -/
theorem ex2ProbA_isProbDist : IsProbDist ex2ProbA := isProbDist_mkEx2Prob ex2PA_valid
/-- Measure induced by Model A on `Ex2Node → Bool`. -/
noncomputable abbrev ex2MeasA : Measure (Ex2Node → Bool) := ex2ProbA_isProbDist.toPMF.toMeasure
/-- `ex2ProbA` is strictly positive on every configuration `x : Ex2Node → Bool`. -/
theorem ex2ProbA_pos (x : Ex2Node → Bool) : 0 < ex2ProbA x := mkEx2Prob_pos ex2PA_valid x
/-- `ex2ProbA` satisfies the directed global Markov property for `ex2DAG`. -/
theorem ex2ProbA_globalMarkov :
    IsDirectedGlobalMarkov ex2DAG (blockCondIndep (fun v (x : Ex2Node → Bool) ↦ x v) ex2MeasA) :=
  isDirectedGlobalMarkov_mkEx2Prob ex2PA_valid
private lemma ex2ProbA_eq_tree (x : Ex2Node → Bool) :
    ex2ProbA x = (ex2PTreeA.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ) :=
  mkEx2Prob_eq_mkEx2PTree _ _ _ _ _ _ x

/-- Joint satisfiability of all longitudinal adjustment-comparison hypotheses on Model A. -/
theorem ex2ProbA_joint_satisfiability :
    let X : Ex2Node → (Ex2Node → Bool) → Bool := fun v x ↦ x v
    (∀ v, Measurable (X v)) ∧ IsDirectedGlobalMarkov ex2DAG (blockCondIndep X ex2MeasA) ∧
      Measurable[blockSigma X {.y}] ex2Y ∧ MemLp ex2Y 2 ex2MeasA ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasA, δ ≤ ex2MeasA[(activeStepEvent ex2TrtA (ex2Past 0) b k).indicator
        (fun _ ↦ (1 : ℝ)) | ex2Cov 0 k] x) ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasA, δ ≤ ex2MeasA[(activeStepEvent ex2TrtA (ex2Past 7) b k).indicator
        (fun _ ↦ (1 : ℝ)) | ex2Cov 7 k] x) := by
  obtain ⟨δ, hδ, hover⟩ := strictOverlap_of_pos_ex2 ex2ProbA_isProbDist ex2ProbA_pos
  exact ⟨fun v ↦ measurable_pi_apply v, ex2ProbA_globalMarkov, measurable_ex2Y_blockSigma,
    memLp_ex2Y ex2ProbA_isProbDist, δ, hδ, hover (ex2Table2All 0), hover (ex2Table2All 7)⟩

/-- All 26 sets in `ex2Table2All` identify the same $g$-formula mean `57 / 128` on Model A. -/
theorem ex2ProbA_gFormulaMean_eq (i : Fin 26) :
    gFormulaMean ex2MeasA ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 = (57 / 128 : ℝ) :=
  ex2_gFormulaMean_all_eq ex2ProbA_isProbDist ex2PTreeA ex2ProbA_eq_tree (57 / 128) (by norm_num)
    (by decide +kernel) i
/-- Counterexample showing `ipwEstimand ≠ gFormulaMean` on `ex2Table2All 23` under Model A. -/
theorem ex2ProbA_set24_ipw_ne_gFormula :
    ipwEstimand ex2MeasA ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 ≠
      gFormulaMean ex2MeasA ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 :=
  ex2_ipw_ne_gFormula_of_bt ex2ProbA_isProbDist ex2PTreeA ex2ProbA_eq_tree 23 (by decide +kernel)
/-- On Model A, `ex2Table2All 0` has strictly smaller `trueEIF` variance than `ex2Table2All 7`. -/
theorem ex2ProbA_var_set1_lt_set8 :
    asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 0 (57 / 128 : ℝ)) <
      asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 7 (57 / 128 : ℝ)) :=
  ex2_var_trueEIF_lt_of_fast ex2ProbA_isProbDist ex2PTreeA ex2ProbA_eq_tree 0 7 (57 / 128)
    (by norm_num) (by decide +kernel)
/-- On Model A, `ex2Table2All 23 = ({.h}, {.q})` is strictly optimal among all 26 sets. -/
theorem ex2ProbA_set24_strictly_optimal (i : Fin 26) (hi : i ≠ 23) :
    asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 23 (57 / 128 : ℝ)) <
      asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA i (57 / 128 : ℝ)) :=
  ex2_strictOptimal_of_check ex2ProbA_isProbDist ex2PTreeA ex2ProbA_eq_tree (57 / 128) (by norm_num)
    23 (by decide +kernel) i hi
/-- On Model A, `ex2Table2All 23` strictly dominates `ex2Table2All 0` in `trueEIF` variance. -/
theorem ex2ProbA_var_set24_lt_set1 :
    asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 23 (57 / 128 : ℝ)) <
      asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 0 (57 / 128 : ℝ)) :=
  ex2ProbA_set24_strictly_optimal 0 (by decide)
/-- On Model A, `ex2Table2All 23` strictly dominates `ex2Table2All 7` in `trueEIF` variance. -/
theorem ex2ProbA_var_set24_lt_set8 :
    asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 23 (57 / 128 : ℝ)) <
      asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA 7 (57 / 128 : ℝ)) :=
  ex2ProbA_set24_strictly_optimal 7 (by decide)

end ModelA

/-! ### 3. Model B (`ex2ProbB`): Set 8 < Set 1, Set 25 Strictly Optimal, Conjecture Refutation -/

section ModelB

private def ex2PB_pr : Bool → Bool → ℚ
  | false, false => 4 / 5 | false, true => 1 / 5 | true, false => 1 / 5 | true, true => 4 / 5
private def ex2PB_pq : Bool → ℚ | false => 1 / 4 | true => 3 / 4
private def ex2PB_pa1 : Bool → ℚ | false => 3 / 4 | true => 4 / 5
private def ex2PB_py : Bool → Bool → ℚ | false, _ => 4 / 5 | true, _ => 1 / 5

/-- Model B joint probability distribution on `Ex2Node → Bool`. -/
def ex2ProbB : (Ex2Node → Bool) → ℝ :=
  mkEx2Prob (1 / 4) (1 / 2) ex2PB_pr ex2PB_pq ex2PB_pa1 ex2PB_py
/-- Computable `BoolTree 6` for Model B. -/
def ex2PTreeB : BoolTree 6 := mkEx2PTree (1 / 4) (1 / 2) ex2PB_pr ex2PB_pq ex2PB_pa1 ex2PB_py
private lemma ex2PB_valid : Ex2OpenUnit (1 / 4) (1 / 2) ex2PB_pr ex2PB_pq ex2PB_pa1 ex2PB_py := by
  decide +kernel

/-- `ex2ProbB` is a valid probability distribution on `Ex2Node → Bool`. -/
theorem ex2ProbB_isProbDist : IsProbDist ex2ProbB := isProbDist_mkEx2Prob ex2PB_valid
/-- Measure induced by Model B on `Ex2Node → Bool`. -/
noncomputable abbrev ex2MeasB : Measure (Ex2Node → Bool) := ex2ProbB_isProbDist.toPMF.toMeasure
/-- `ex2ProbB` is strictly positive on every configuration `x : Ex2Node → Bool`. -/
theorem ex2ProbB_pos (x : Ex2Node → Bool) : 0 < ex2ProbB x := mkEx2Prob_pos ex2PB_valid x
/-- `ex2ProbB` satisfies the directed global Markov property for `ex2DAG`. -/
theorem ex2ProbB_globalMarkov :
    IsDirectedGlobalMarkov ex2DAG (blockCondIndep (fun v (x : Ex2Node → Bool) ↦ x v) ex2MeasB) :=
  isDirectedGlobalMarkov_mkEx2Prob ex2PB_valid
private lemma ex2ProbB_eq_tree (x : Ex2Node → Bool) :
    ex2ProbB x = (ex2PTreeB.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ) :=
  mkEx2Prob_eq_mkEx2PTree _ _ _ _ _ _ x

/-- Joint satisfiability of all longitudinal adjustment-comparison hypotheses on Model B. -/
theorem ex2ProbB_joint_satisfiability :
    let X : Ex2Node → (Ex2Node → Bool) → Bool := fun v x ↦ x v
    (∀ v, Measurable (X v)) ∧ IsDirectedGlobalMarkov ex2DAG (blockCondIndep X ex2MeasB) ∧
      Measurable[blockSigma X {.y}] ex2Y ∧ MemLp ex2Y 2 ex2MeasB ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasB, δ ≤ ex2MeasB[(activeStepEvent ex2TrtA (ex2Past 0) b k).indicator
        (fun _ ↦ (1 : ℝ)) | ex2Cov 0 k] x) ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasB, δ ≤ ex2MeasB[(activeStepEvent ex2TrtA (ex2Past 7) b k).indicator
        (fun _ ↦ (1 : ℝ)) | ex2Cov 7 k] x) := by
  obtain ⟨δ, hδ, hover⟩ := strictOverlap_of_pos_ex2 ex2ProbB_isProbDist ex2ProbB_pos
  exact ⟨fun v ↦ measurable_pi_apply v, ex2ProbB_globalMarkov, measurable_ex2Y_blockSigma,
    memLp_ex2Y ex2ProbB_isProbDist, δ, hδ, hover (ex2Table2All 0), hover (ex2Table2All 7)⟩

/-- All 26 sets in `ex2Table2All` identify the same $g$-formula mean `1 / 2` on Model B. -/
theorem ex2ProbB_gFormulaMean_eq (i : Fin 26) :
    gFormulaMean ex2MeasB ex2TrtA ex2Y (ex2Cov i) (ex2Past i) a11 = (1 / 2 : ℝ) :=
  ex2_gFormulaMean_all_eq ex2ProbB_isProbDist ex2PTreeB ex2ProbB_eq_tree (1 / 2) (by norm_num)
    (by decide +kernel) i

/-- On Model B, `ex2Table2All 7` has strictly smaller `trueEIF` variance than `ex2Table2All 0`. -/
theorem ex2ProbB_var_set8_lt_set1 :
    asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 7 (1 / 2 : ℝ)) <
      asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 0 (1 / 2 : ℝ)) :=
  ex2_var_trueEIF_lt_of_fast ex2ProbB_isProbDist ex2PTreeB ex2ProbB_eq_tree 7 0 (1 / 2)
    (by norm_num) (by decide +kernel)

/-- On Model B, `ex2Table2All 23` strictly dominates `ex2Table2All 7` in `trueEIF` variance. -/
theorem ex2ProbB_var_set24_lt_set8 :
    asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 23 (1 / 2 : ℝ)) <
      asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 7 (1 / 2 : ℝ)) :=
  ex2_var_trueEIF_lt_of_fast ex2ProbB_isProbDist ex2PTreeB ex2ProbB_eq_tree 23 7 (1 / 2)
    (by norm_num) (by decide +kernel)

/-- On Model B, `ex2Table2All 23` strictly dominates `ex2Table2All 0` in `trueEIF` variance. -/
theorem ex2ProbB_var_set24_lt_set1 :
    asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 23 (1 / 2 : ℝ)) <
      asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 0 (1 / 2 : ℝ)) :=
  ex2ProbB_var_set24_lt_set8.trans ex2ProbB_var_set8_lt_set1

/-- On Model B, `ex2Table2All 24 = ({.h}, {.r})` is strictly optimal among all 26 sets. -/
theorem ex2ProbB_set25_strictly_optimal (i : Fin 26) (hi : i ≠ 24) :
    asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 24 (1 / 2 : ℝ)) <
      asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB i (1 / 2 : ℝ)) :=
  ex2_strictOptimal_of_check ex2ProbB_isProbDist ex2PTreeB ex2ProbB_eq_tree (1 / 2) (by norm_num)
    24 (by decide +kernel) i hi

/-- On Model B, `ex2Table2All 24 = ({.h}, {.r})` strictly dominates `ex2Table2All 23`. -/
theorem ex2ProbB_var_set25_lt_set24 :
    asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 24 (1 / 2 : ℝ)) <
      asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB 23 (1 / 2 : ℝ)) :=
  ex2ProbB_set25_strictly_optimal 23 (by decide)

/-- Two-model witness refuting uniform optimality on `ex2DAG`: no adjustment set in
`ex2Table2All` simultaneously minimizes `trueEIF` asymptotic variance on Model A and Model B. -/
theorem ex2_no_uniformly_optimal_table2_set_AB :
    ¬ ∃ i : Fin 26,
      (∀ j : Fin 26,
        asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA i (57 / 128 : ℝ)) ≤
          asymptoticVariance ex2MeasA (ex2TrueEIF ex2MeasA j (57 / 128 : ℝ))) ∧
      (∀ j : Fin 26,
        asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB i (1 / 2 : ℝ)) ≤
          asymptoticVariance ex2MeasB (ex2TrueEIF ex2MeasB j (1 / 2 : ℝ))) := by
  rintro ⟨i, hA, hB⟩
  by_cases hi : i = 23
  · subst hi; exact not_lt_of_ge (hB 24) ex2ProbB_var_set25_lt_set24
  · exact not_lt_of_ge (hA 23) (ex2ProbA_set24_strictly_optimal i hi)

/-- Refutation of uniform optimality on `ex2DAG`: no adjustment set `i : Fin 26` minimizes
`asymptoticVariance P (trueEIF ...)` uniformly over all strictly positive `ex2DAG`-Markov
distributions satisfying strict overlap. -/
theorem ex2_no_uniformly_optimal_table2_set :
    ¬ ∃ i : Fin 26,
      ∀ (prob : (Ex2Node → Bool) → ℝ) (hp : IsProbDist prob), (∀ x, 0 < prob x) →
        IsDirectedGlobalMarkov ex2DAG
          (blockCondIndep (fun v (x : Ex2Node → Bool) ↦ x v) hp.toPMF.toMeasure) →
        (∃ δ : ℝ, 0 < δ ∧ ∀ (m : Fin 26) (b : Fin 2 → Bool) (k : Fin 2),
          ∀ᵐ x ∂hp.toPMF.toMeasure, δ ≤ hp.toPMF.toMeasure[(activeStepEvent
            ex2TrtA (ex2Past m) b k).indicator (fun _ ↦ (1 : ℝ)) | ex2Cov m k] x) →
        ∀ j : Fin 26,
          let P := hp.toPMF.toMeasure
          let chi := gFormulaMean P ex2TrtA ex2Y (ex2Cov 0) (ex2Past 0) a11
          asymptoticVariance P (ex2TrueEIF P i chi) ≤
            asymptoticVariance P (ex2TrueEIF P j chi) := by
  rintro ⟨i, hopt⟩
  refine ex2_no_uniformly_optimal_table2_set_AB ⟨i, ?_, ?_⟩
  · obtain ⟨δA, hδA, hovA⟩ := strictOverlap_of_pos_ex2 ex2ProbA_isProbDist ex2ProbA_pos
    intro j
    have hA := hopt ex2ProbA ex2ProbA_isProbDist ex2ProbA_pos ex2ProbA_globalMarkov
      ⟨δA, hδA, fun m ↦ hovA (ex2Table2All m)⟩ j
    dsimp only at hA; rwa [ex2ProbA_gFormulaMean_eq 0] at hA
  · obtain ⟨δB, hδB, hovB⟩ := strictOverlap_of_pos_ex2 ex2ProbB_isProbDist ex2ProbB_pos
    intro j
    have hB := hopt ex2ProbB ex2ProbB_isProbDist ex2ProbB_pos ex2ProbB_globalMarkov
      ⟨δB, hδB, fun m ↦ hovB (ex2Table2All m)⟩ j
    dsimp only at hB; rwa [ex2ProbB_gFormulaMean_eq 0] at hB

end ModelB

/-! ### 4. Model C (`ex2ProbPaperRev`): `paperEIF` Variance Reversal on Set 8 vs Set 24 -/

section ModelC

private def ex2PC_pr : Bool → Bool → ℚ
  | false, false => 1 / 10 | false, true => 4 / 5 | true, false => 9 / 10 | true, true => 1 / 10
private def ex2PC_pq : Bool → ℚ | false => 4 / 5 | true => 1 / 5
private def ex2PC_pa1 : Bool → ℚ | false => 1 / 5 | true => 1 / 10
private def ex2PC_py : Bool → Bool → ℚ | false, _ => 1 / 2 | true, _ => 1 / 10

/-- Model C joint probability distribution on `Ex2Node → Bool` witnessing the `paperEIF`
variance reversal between `ex2Table2All 7` and `ex2Table2All 23`. -/
def ex2ProbPaperRev : (Ex2Node → Bool) → ℝ :=
  mkEx2Prob (1 / 5) (4 / 5) ex2PC_pr ex2PC_pq ex2PC_pa1 ex2PC_py
/-- Computable `BoolTree 6` for Model C. -/
def ex2PTreePaperRev : BoolTree 6 :=
  mkEx2PTree (1 / 5) (4 / 5) ex2PC_pr ex2PC_pq ex2PC_pa1 ex2PC_py
private lemma ex2PC_valid : Ex2OpenUnit (1 / 5) (4 / 5) ex2PC_pr ex2PC_pq ex2PC_pa1 ex2PC_py := by
  decide +kernel

/-- `ex2ProbPaperRev` is a valid probability distribution on `Ex2Node → Bool`. -/
theorem ex2ProbPaperRev_isProbDist : IsProbDist ex2ProbPaperRev := isProbDist_mkEx2Prob ex2PC_valid
/-- Measure induced by Model C on `Ex2Node → Bool`. -/
noncomputable abbrev ex2MeasPaperRev : Measure (Ex2Node → Bool) :=
  ex2ProbPaperRev_isProbDist.toPMF.toMeasure
/-- `ex2ProbPaperRev` is strictly positive on every configuration `x : Ex2Node → Bool`. -/
theorem ex2ProbPaperRev_pos (x : Ex2Node → Bool) : 0 < ex2ProbPaperRev x :=
  mkEx2Prob_pos ex2PC_valid x
/-- `ex2ProbPaperRev` satisfies the directed global Markov property for `ex2DAG`. -/
theorem ex2ProbPaperRev_globalMarkov :
    IsDirectedGlobalMarkov ex2DAG
      (blockCondIndep (fun v (x : Ex2Node → Bool) ↦ x v) ex2MeasPaperRev) :=
  isDirectedGlobalMarkov_mkEx2Prob ex2PC_valid
private lemma ex2ProbPaperRev_eq_tree (x : Ex2Node → Bool) :
    ex2ProbPaperRev x = (ex2PTreePaperRev.eval (fun i ↦ x (ex2Equiv.symm i)) : ℝ) :=
  mkEx2Prob_eq_mkEx2PTree _ _ _ _ _ _ x

/-- `ex2ProbPaperRev` satisfies uniform strict overlap `δ > 0` for `ex2Table2All 7` and
`ex2Table2All 23` over all regimes `b : Fin 2 → Bool` and stages `k : Fin 2`. -/
theorem ex2ProbPaperRev_strictOverlap :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasPaperRev, δ ≤ ex2MeasPaperRev[(activeStepEvent ex2TrtA
        (ex2Past 7) b k).indicator (fun _ ↦ (1 : ℝ)) | ex2Cov 7 k] x) ∧
      (∀ b k, ∀ᵐ x ∂ex2MeasPaperRev, δ ≤ ex2MeasPaperRev[(activeStepEvent ex2TrtA
        (ex2Past 23) b k).indicator (fun _ ↦ (1 : ℝ)) | ex2Cov 23 k] x) := by
  obtain ⟨δ, hδ, hover⟩ := strictOverlap_of_pos_ex2 ex2ProbPaperRev_isProbDist ex2ProbPaperRev_pos
  exact ⟨δ, hδ, hover (ex2Table2All 7), hover (ex2Table2All 23)⟩

/-- On Model C, `ex2Table2All 23` and `ex2Table2All 7` identify the same $g$-formula mean
`303 / 1250`. -/
theorem ex2ProbPaperRev_gFormulaMean_set24_eq_set8 :
    gFormulaMean ex2MeasPaperRev ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 =
        gFormulaMean ex2MeasPaperRev ex2TrtA ex2Y (ex2Cov 7) (ex2Past 7) a11 ∧
      gFormulaMean ex2MeasPaperRev ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 =
        (303 / 1250 : ℝ) := by
  rw [ex2_gFormulaMean_eq_bt ex2ProbPaperRev_isProbDist ex2PTreePaperRev
      ex2ProbPaperRev_eq_tree 23,
    ex2_gFormulaMean_eq_bt ex2ProbPaperRev_isProbDist ex2PTreePaperRev
      ex2ProbPaperRev_eq_tree 7]
  have h1 : btGFormulaMean ex2PTreePaperRev ex2YTree ex2TrtIdx (ex2Table2Mask 23) a11 =
      btGFormulaMean ex2PTreePaperRev ex2YTree ex2TrtIdx (ex2Table2Mask 7) a11 := by decide +kernel
  have h2 : btGFormulaMean ex2PTreePaperRev ex2YTree ex2TrtIdx (ex2Table2Mask 23) a11 =
      (303 / 1250 : ℚ) := by decide +kernel
  refine ⟨by exact_mod_cast h1, ?_⟩
  rw [show (303 / 1250 : ℝ) = ((303 / 1250 : ℚ) : ℝ) by norm_num]; exact_mod_cast h2
/-- On Model C, `ipwEstimand` on `ex2Table2All 23` disagrees with `gFormulaMean`. -/
theorem ex2ProbPaperRev_set24_ipw_ne_gFormula :
    ipwEstimand ex2MeasPaperRev ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 ≠
      gFormulaMean ex2MeasPaperRev ex2TrtA ex2Y (ex2Cov 23) (ex2Past 23) a11 :=
  ex2_ipw_ne_gFormula_of_bt ex2ProbPaperRev_isProbDist ex2PTreePaperRev ex2ProbPaperRev_eq_tree 23
    (by decide +kernel)
/-- Counterexample showing that under `ex2ProbPaperRev`, the unadjusted `paperEIF` assigns
strictly smaller asymptotic variance to `ex2Table2All 7` than to `ex2Table2All 23`. -/
theorem ex2ProbPaperRev_paperEIF_set8_lt_set24 :
    asymptoticVariance ex2MeasPaperRev (ex2PaperEIF ex2MeasPaperRev 7 (303 / 1250 : ℝ)) <
      asymptoticVariance ex2MeasPaperRev (ex2PaperEIF ex2MeasPaperRev 23 (303 / 1250 : ℝ)) := by
  rw [ex2_var_paperEIF_eq_bt ex2ProbPaperRev_isProbDist ex2PTreePaperRev
      ex2ProbPaperRev_eq_tree 7 (303 / 1250) (by norm_num),
    ex2_var_paperEIF_eq_bt ex2ProbPaperRev_isProbDist ex2PTreePaperRev
      ex2ProbPaperRev_eq_tree 23 (303 / 1250) (by norm_num)]
  have hlt : btVariance ex2PTreePaperRev (btPaperEIF ex2PTreePaperRev ex2YTree ex2TrtIdx
        (ex2Table2Mask 7) a11 (303 / 1250)) <
      btVariance ex2PTreePaperRev (btPaperEIF ex2PTreePaperRev ex2YTree ex2TrtIdx
        (ex2Table2Mask 23) a11 (303 / 1250)) := by decide +kernel
  exact_mod_cast hlt
/-- On `ex2ProbPaperRev`, the nonparametric efficient influence function `trueEIF` strictly reduces
asymptotic variance from `ex2Table2All 7` to `ex2Table2All 23`. -/
theorem ex2ProbPaperRev_trueEIF_set24_lt_set8 :
    asymptoticVariance ex2MeasPaperRev (ex2TrueEIF ex2MeasPaperRev 23 (303 / 1250 : ℝ)) <
      asymptoticVariance ex2MeasPaperRev (ex2TrueEIF ex2MeasPaperRev 7 (303 / 1250 : ℝ)) :=
  ex2_var_trueEIF_lt_of_fast ex2ProbPaperRev_isProbDist ex2PTreePaperRev ex2ProbPaperRev_eq_tree
    23 7 (303 / 1250) (by norm_num) (by decide +kernel)

end ModelC
end Papers.arxiv_2410_01000
