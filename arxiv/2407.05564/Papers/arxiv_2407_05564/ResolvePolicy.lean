module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2407_05564.AssortmentSampling
public import Papers.arxiv_2407_05564.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Order.Compact

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix MeasureTheory

section PsiSolver

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Compactness of the feasible polytope `{x ∈ [0, 1]^N | PsiFeasible model K γ s x}`. -/
lemma isCompact_psiFeasible (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) :
    IsCompact {x : Fin N → ℝ | PsiFeasible model K γ s x} := by
  have heq : {x : Fin N → ℝ | PsiFeasible model K γ s x} =
      {x : Fin N → ℝ | FluidFeasible model K γ x} ∩ {x : Fin N → ℝ | mnlDenom model x ≤ s} := by
    ext x; simp [psiFeasible_iff]
  rw [heq]
  have hcont : Continuous (mnlDenom model) := by rw [funext (mnlDenom_def model)]; fun_prop
  exact (isCompact_fluidFeasible model K γ).inter_right (isClosed_le hcont continuous_const)

/-- Existence of an optimal solution to `Ψ(γ, s)` whenever `γ ≥ 0` and `1 ≤ s`. -/
theorem exists_isPsiOptimal (K : ℕ) {γ : Fin M → ℝ} {s : ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hs : 1 ≤ s) :
    ∃ x : Fin N → ℝ, IsPsiOptimal model K γ s x := by
  have hcont : Continuous (psiObj model) := by rw [funext (psiObj_def model)]; fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_psiFeasible model K γ s).exists_isMaxOn
    ⟨0, psiFeasible_zero model hγ hs⟩ hcont.continuousOn
  exact ⟨x, (isPsiOptimal_iff model K γ s x).mpr ⟨hx, fun y hy ↦ hmax hy⟩⟩

/-- LP subproblem solver returning an optimal solution to `Ψ(γ, s)` when `γ ≥ 0` and `1 ≤ s`,
and `0` otherwise. -/
noncomputable def solvePsiLP (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) : Fin N → ℝ := by
  classical
  exact if h : (∀ j, 0 ≤ γ j) ∧ 1 ≤ s then (exists_isPsiOptimal model K h.1 h.2).choose else 0

lemma solvePsiLP_def (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) :
    solvePsiLP model K γ s = by
      classical
      exact if h : (∀ j, 0 ≤ γ j) ∧ 1 ≤ s then (exists_isPsiOptimal model K h.1 h.2).choose
      else 0 := by rfl

/-- Optimality of `solvePsiLP` for `Ψ(γ, s)` whenever `γ ≥ 0` and `1 ≤ s`. -/
theorem solvePsiLP_isPsiOptimal (K : ℕ) {γ : Fin M → ℝ} {s : ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hs : 1 ≤ s) :
    IsPsiOptimal model K γ s (solvePsiLP model K γ s) := by
  classical
  rw [solvePsiLP_def]; split_ifs with h
  · exact (exists_isPsiOptimal model K h.1 h.2).choose_spec
  · exact absurd ⟨hγ, hs⟩ h

/-- Objective value `psiObj (solvePsiLP) = Ψ(γ, s)` whenever `γ ≥ 0` and `1 ≤ s`. -/
theorem psiObj_solvePsiLP_eq (K : ℕ) {γ : Fin M → ℝ} {s : ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hs : 1 ≤ s) :
    psiObj model (solvePsiLP model K γ s) = psiOptVal model K γ s :=
  isPsiOptimal_eq_psiOptVal model (solvePsiLP_isPsiOptimal model K hγ hs)

/-- Unconditional box bounds `solvePsiLP ∈ [0, 1]^N` for all `(γ, s)`. -/
lemma solvePsiLP_bounds (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) (i : Fin N) :
    0 ≤ solvePsiLP model K γ s i ∧ solvePsiLP model K γ s i ≤ 1 := by
  classical
  rw [solvePsiLP_def]; split_ifs with h
  · have hopt := (exists_isPsiOptimal model K h.1 h.2).choose_spec
    exact ((fluidFeasible_iff model K γ _).mp
      (((psiFeasible_iff model K γ s _).mp
        (((isPsiOptimal_iff model K γ s _).mp hopt).1)).1)).1 i
  · exact ⟨le_rfl, zero_le_one⟩

/-- Unconditional capacity bound `∑ i, solvePsiLP_i ≤ K` for all `(γ, s)`. -/
lemma solvePsiLP_sum_le (K : ℕ) (γ : Fin M → ℝ) (s : ℝ) :
    ∑ i : Fin N, solvePsiLP model K γ s i ≤ (K : ℝ) := by
  classical
  rw [solvePsiLP_def]; split_ifs with h
  · have hopt := (exists_isPsiOptimal model K h.1 h.2).choose_spec
    exact ((fluidFeasible_iff model K γ _).mp
      (((psiFeasible_iff model K γ s _).mp
        (((isPsiOptimal_iff model K γ s _).mp hopt).1)).1)).2.1
  · simp

end PsiSolver

section EpochPurchasePMF

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Number of purchases `n(i)` of product `i` in a single epoch purchase list `L`. -/
def epochItemCount (L : List (Fin N)) (i : Fin N) : ℕ := L.count i

lemma epochItemCount_def (L : List (Fin N)) (i : Fin N) :
    epochItemCount L i = L.count i := by rfl

@[simp]
lemma epochItemCount_nil (i : Fin N) : epochItemCount ([] : List (Fin N)) i = 0 := by rfl

lemma epochItemCount_cons (a : Fin N) (L : List (Fin N)) (i : Fin N) :
    epochItemCount (a :: L) i = epochItemCount L i + (if a = i then 1 else 0) := by
  simp [epochItemCount_def, List.count_cons, beq_iff_eq]

/-- Total number of periods `m = 1 + |L|` in an epoch (including terminating no-purchase). -/
def epochLength (L : List (Fin N)) : ℕ := 1 + L.length

lemma epochLength_def (L : List (Fin N)) : epochLength L = 1 + L.length := by rfl

@[simp]
lemma epochLength_nil : epochLength ([] : List (Fin N)) = 1 := by rfl

lemma epochLength_cons (a : Fin N) (L : List (Fin N)) :
    epochLength (a :: L) = epochLength L + 1 := by simp [epochLength_def]; omega

lemma epochLength_pos (L : List (Fin N)) : 0 < epochLength L := by rw [epochLength_def]; omega

/-- Realized profit `β = ∑_{a ∈ L} r_a` collected during an epoch purchase list `L`. -/
def epochProfit (L : List (Fin N)) : ℝ := (L.map model.r).sum

lemma epochProfit_def (L : List (Fin N)) : epochProfit model L = (L.map model.r).sum := by rfl

@[simp]
lemma epochProfit_nil : epochProfit model [] = 0 := by rfl

lemma epochProfit_cons (a : Fin N) (L : List (Fin N)) :
    epochProfit model (a :: L) = model.r a + epochProfit model L := by simp [epochProfit_def]

lemma epochProfit_nonneg (L : List (Fin N)) : 0 ≤ epochProfit model L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => rw [epochProfit_cons]; exact add_nonneg (model.r_nonneg a) ih

/-- Weighted sum identity `∑ i, c_i n(i) = (L.map c).sum` for any weight vector `c`. -/
lemma sum_mul_epochItemCount (c : Fin N → ℝ) (L : List (Fin N)) :
    ∑ i : Fin N, c i * (epochItemCount L i : ℝ) = (L.map c).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [epochItemCount_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib, ih,
      List.map_cons, List.sum_cons]
    have hsingle : (∑ i : Fin N, c i * ((if a = i then (1 : ℕ) else 0 : ℕ) : ℝ)) = c a := by
      simp [mul_ite]
    linarith

/-- Total purchase count `∑ i, n(i)` equals `L.length`. -/
lemma sum_epochItemCount (L : List (Fin N)) :
    ∑ i : Fin N, epochItemCount L i = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [epochItemCount_cons, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.length_cons]

/-- Epoch length `m = 1 + ∑ i, n(i)`. -/
lemma epochLength_eq_one_add_sum (L : List (Fin N)) :
    epochLength L = 1 + ∑ i : Fin N, epochItemCount L i := by
  rw [epochLength_def, sum_epochItemCount]

/-- Epoch profit `β = ∑ i, r_i n(i)`. -/
lemma epochProfit_eq_sum_mul (L : List (Fin N)) :
    epochProfit model L = ∑ i : Fin N, model.r i * (epochItemCount L i : ℝ) := by
  rw [epochProfit_def, sum_mul_epochItemCount]

/-- Probability weight `(∏_{a ∈ L} Pr[a | S]) · Pr[0 | S]` of purchase sequence `L` under `S`. -/
noncomputable def epochListWeight (S : Finset (Fin N)) (L : List (Fin N)) : ℝ :=
  (L.map (mnlChoiceProb model S)).prod * mnlNoPurchaseProb model S

lemma epochListWeight_def (S : Finset (Fin N)) (L : List (Fin N)) :
    epochListWeight model S L =
      (L.map (mnlChoiceProb model S)).prod * mnlNoPurchaseProb model S := by rfl

@[simp]
lemma epochListWeight_nil (S : Finset (Fin N)) :
    epochListWeight model S [] = mnlNoPurchaseProb model S := by simp [epochListWeight_def]

lemma epochListWeight_cons (S : Finset (Fin N)) (a : Fin N) (L : List (Fin N)) :
    epochListWeight model S (a :: L) =
      mnlChoiceProb model S a * epochListWeight model S L := by
  simp [epochListWeight_def, mul_assoc]

lemma epochListWeight_append (S : Finset (Fin N)) (u L : List (Fin N)) :
    epochListWeight model S (u ++ L) =
      (u.map (mnlChoiceProb model S)).prod * epochListWeight model S L := by
  simp [epochListWeight_def, List.map_append, List.prod_append, mul_assoc]

lemma epochListWeight_nonneg (S : Finset (Fin N)) (L : List (Fin N)) :
    0 ≤ epochListWeight model S L := by
  induction L with
  | nil => simp [(mnlNoPurchaseProb_pos model S).le]
  | cons a L ih => rw [epochListWeight_cons]; exact mul_nonneg (mnlChoiceProb_nonneg model S a) ih

lemma epochListWeight_pos_iff (S : Finset (Fin N)) (L : List (Fin N)) :
    0 < epochListWeight model S L ↔ ∀ i ∈ L, i ∈ S := by
  induction L with
  | nil => simp [mnlNoPurchaseProb_pos model S]
  | cons a L ih =>
    rw [epochListWeight_cons, List.forall_mem_cons]
    refine ⟨fun hpos ↦ ?_, fun ⟨haS, hL⟩ ↦ ?_⟩
    · have ha_pos := pos_of_mul_pos_left hpos (epochListWeight_nonneg model S L)
      have haS : a ∈ S := by by_contra hnot; simp [mnlChoiceProb_apply, hnot] at ha_pos
      exact ⟨haS, ih.mp (pos_of_mul_pos_right hpos (mnlChoiceProb_nonneg model S a))⟩
    · simp only [mnlChoiceProb_apply, haS, ↓reduceIte]
      exact mul_pos (div_pos (model.v_pos a) (assortmentDenom_pos model S)) (ih.mpr hL)

private lemma sigmaFinMk_eq {α : Type*} {m' m : ℕ} {g : Fin m' → α} {f : Fin m → α}
    (hm : m' = m) (h : ∀ i : Fin m', g i = f (i.cast hm)) :
    (⟨m', g⟩ : Σ k : ℕ, Fin k → α) = ⟨m, f⟩ := by
  subst hm; congr; ext i; exact h i

private def sigmaFinEquivList (α : Type*) : (Σ m : ℕ, Fin m → α) ≃ List α where
  toFun x := List.ofFn x.2
  invFun L := ⟨L.length, L.get⟩
  left_inv := fun ⟨_, f⟩ ↦ sigmaFinMk_eq List.length_ofFn
    (fun i ↦ by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact congrArg f (Fin.ext rfl))
  right_inv L := List.ofFn_get L

private lemma sum_ofFn_prod {α : Type*} [Fintype α] (p : α → ℝ) (m : ℕ) :
    (∑ f : Fin m → α, ((List.ofFn f).map p).prod) = (∑ a : α, p a) ^ m := by
  induction m with
  | zero => rw [Fintype.sum_subsingleton _ Fin.elim0]; simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α)).sum_comp]
    have hofFn : ∀ x : α × (Fin m → α),
        ((List.ofFn (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α) x)).map p).prod =
          p x.1 * ((List.ofFn x.2).map p).prod := fun ⟨_, _⟩ ↦ by simp
    simp_rw [hofFn]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, pow_succ']; rw [Finset.sum_mul]

private lemma mnlNoPurchaseProb_le_one (S : Finset (Fin N)) :
    mnlNoPurchaseProb model S ≤ 1 := by
  rw [mnlNoPurchaseProb_def, div_le_one (assortmentDenom_pos model S)]
  exact one_le_assortmentDenom model S

private lemma sum_mnlChoiceProb_eq (S : Finset (Fin N)) :
    ∑ i : Fin N, mnlChoiceProb model S i = 1 - mnlNoPurchaseProb model S := by
  linarith [mnlNoPurchaseProb_add_sum_choiceProb model S]

private lemma sum_ofFn_epochListWeight (S : Finset (Fin N)) (m : ℕ) :
    (∑ f : Fin m → Fin N, epochListWeight model S (List.ofFn f)) =
      (1 - mnlNoPurchaseProb model S) ^ m * mnlNoPurchaseProb model S := by
  simp only [epochListWeight_def, ← Finset.sum_mul, sum_ofFn_prod, sum_mnlChoiceProb_eq]

/-- Total probability mass of `epochListWeight` over `List (Fin N)` equals `1`. -/
theorem hasSum_epochListWeight (S : Finset (Fin N)) :
    HasSum (fun L : List (Fin N) ↦ ENNReal.ofReal (epochListWeight model S L)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, ← Equiv.tsum_eq (sigmaFinEquivList (Fin N))]
  change (∑' x : (Σ m : ℕ, Fin m → Fin N),
      ENNReal.ofReal (epochListWeight model S (List.ofFn x.2))) = 1
  rw [tsum_sigma (f := fun (m : ℕ) (f : Fin m → Fin N) ↦
    ENNReal.ofReal (epochListWeight model S (List.ofFn f)))]
  simp only [tsum_fintype]
  have hinner : ∀ m : ℕ,
      (∑ f : Fin m → Fin N, ENNReal.ofReal (epochListWeight model S (List.ofFn f))) =
        ENNReal.ofReal ((1 - mnlNoPurchaseProb model S) ^ m * mnlNoPurchaseProb model S) :=
    fun m ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ epochListWeight_nonneg model S _),
        sum_ofFn_epochListWeight]
  simp_rw [hinner]
  set p₀ := mnlNoPurchaseProb model S
  have hp₀_pos : 0 < p₀ := mnlNoPurchaseProb_pos model S
  have hq_nn : 0 ≤ 1 - p₀ := sub_nonneg.mpr (mnlNoPurchaseProb_le_one model S)
  have hq_lt : 1 - p₀ < 1 := by linarith
  have hgeom : Summable (fun m : ℕ ↦ (1 - p₀) ^ m * p₀) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_right p₀
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (pow_nonneg hq_nn m) hp₀_pos.le) hgeom,
    tsum_mul_right, tsum_geometric_of_lt_one hq_nn hq_lt, sub_sub_cancel,
    inv_mul_cancel₀ hp₀_pos.ne', ENNReal.ofReal_one]

/-- PMF over `List (Fin N)` for one complete MNL epoch offering assortment `S` repeatedly
until the first no-purchase event. -/
noncomputable def epochPurchaseListPMF (S : Finset (Fin N)) : PMF (List (Fin N)) :=
  ⟨fun L ↦ ENNReal.ofReal (epochListWeight model S L), hasSum_epochListWeight model S⟩

lemma epochPurchaseListPMF_apply (S : Finset (Fin N)) (L : List (Fin N)) :
    epochPurchaseListPMF model S L = ENNReal.ofReal (epochListWeight model S L) := by rfl

@[simp]
lemma epochPurchaseListPMF_toReal (S : Finset (Fin N)) (L : List (Fin N)) :
    (epochPurchaseListPMF model S L).toReal = epochListWeight model S L :=
  ENNReal.toReal_ofReal (epochListWeight_nonneg model S L)

lemma mem_support_epochPurchaseListPMF_iff (S : Finset (Fin N)) (L : List (Fin N)) :
    L ∈ (epochPurchaseListPMF model S).support ↔ ∀ i ∈ L, i ∈ S := by
  rw [PMF.mem_support_iff, epochPurchaseListPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact epochListWeight_pos_iff model S L

/-- Memoryless empty-list probability `Pr[L = []] = Pr[0 | S]`. -/
theorem epochPurchaseListPMF_nil (S : Finset (Fin N)) :
    (epochPurchaseListPMF model S []).toReal = mnlNoPurchaseProb model S := by simp

/-- Memoryless head-tail decomposition `Pr[i :: L] = Pr[i | S] · Pr[L]`. -/
theorem epochPurchaseListPMF_cons (S : Finset (Fin N)) (i : Fin N) (L : List (Fin N)) :
    (epochPurchaseListPMF model S (i :: L)).toReal =
      mnlChoiceProb model S i * (epochPurchaseListPMF model S L).toReal := by
  simp [epochListWeight_cons]

lemma summable_epochListWeight (S : Finset (Fin N)) :
    Summable (epochListWeight model S) := by
  have h := ENNReal.summable_toReal (f := fun L ↦ epochPurchaseListPMF model S L)
    (by rw [(epochPurchaseListPMF model S).tsum_coe]; exact ENNReal.one_ne_top)
  exact h.congr fun L ↦ epochPurchaseListPMF_toReal model S L

theorem tsum_epochListWeight (S : Finset (Fin N)) :
    ∑' L : List (Fin N), epochListWeight model S L = 1 := by
  have htsum := (epochPurchaseListPMF model S).tsum_coe
  have h := ENNReal.tsum_toReal_eq (fun L ↦ (epochPurchaseListPMF model S).apply_ne_top L)
  simpa [htsum] using h.symm

/-- Cylinder tail probability `∑'_{tail} Pr[u ++ tail] = ∏_{a ∈ u} Pr[a | S]`. -/
theorem tsum_epochListWeight_append (S : Finset (Fin N)) (u : List (Fin N)) :
    (∑' tail : List (Fin N), epochListWeight model S (u ++ tail)) =
      (u.map (mnlChoiceProb model S)).prod := by
  simp_rw [epochListWeight_append, tsum_mul_left, tsum_epochListWeight, mul_one]

/-- Polynomial-growth functions in `L.length` are integrable against `epochListWeight`. -/
lemma summable_epochListWeight_mul_of_le_pow (S : Finset (Fin N)) {g : List (Fin N) → ℝ}
    {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hg : ∀ L, |g L| ≤ C * ((L.length + 1 : ℕ) : ℝ) ^ d) :
    Summable (fun L : List (Fin N) ↦ epochListWeight model S L * g L) := by
  refine Summable.of_norm_bounded
    (g := fun L : List (Fin N) ↦ epochListWeight model S L * (C * ((L.length + 1 : ℕ) : ℝ) ^ d))
    ?_ (fun L ↦ ?_)
  · rw [← (sigmaFinEquivList (Fin N)).summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ mul_nonneg (epochListWeight_nonneg model S _)
      (by positivity))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hfiber : ∀ m : ℕ,
        (∑' f : Fin m → Fin N,
          epochListWeight model S (sigmaFinEquivList (Fin N) ⟨m, f⟩) *
            (C * (((sigmaFinEquivList (Fin N) ⟨m, f⟩).length + 1 : ℕ) : ℝ) ^ d)) =
        (C * mnlNoPurchaseProb model S) *
          (((m + 1 : ℕ) : ℝ) ^ d * (1 - mnlNoPurchaseProb model S) ^ m) := by
      intro m
      rw [tsum_fintype]
      change (∑ f : Fin m → Fin N, epochListWeight model S (List.ofFn f) *
          (C * (((List.ofFn f).length + 1 : ℕ) : ℝ) ^ d)) = _
      simp only [List.length_ofFn, ← Finset.sum_mul, sum_ofFn_epochListWeight]
      ring
    simp_rw [hfiber]
    refine Summable.mul_left _ ?_
    set q := 1 - mnlNoPurchaseProb model S
    have hq0 : 0 ≤ q := sub_nonneg.mpr (mnlNoPurchaseProb_le_one model S)
    have hq1 : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg hq0]; linarith [mnlNoPurchaseProb_pos model S]
    have hpow : Summable (fun m : ℕ ↦ ((m : ℝ) ^ d) * q ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one d hq1
    have hshift : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ d) * q ^ (m + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hpow
    by_cases hq_zero : q = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by simpa using hm
      simp [hq_zero, zero_pow hm0]
    · exact (hshift.mul_right q⁻¹).congr fun m ↦ by
        rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq_zero, mul_one]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (epochListWeight_nonneg model S L)]
    exact mul_le_mul_of_nonneg_left (hg L) (epochListWeight_nonneg model S L)

/-- Recursive head-tail expectation formula for `epochListWeight`. -/
lemma tsum_epochListWeight_head_tail (S : Finset (Fin N)) {g : List (Fin N) → ℝ}
    (hg : Summable (fun L : List (Fin N) ↦ epochListWeight model S L * g L)) :
    (∑' L : List (Fin N), epochListWeight model S L * g L) =
      mnlNoPurchaseProb model S * g [] +
        ∑ i : Fin N, mnlChoiceProb model S i *
          (∑' L : List (Fin N), epochListWeight model S L * g (i :: L)) := by
  rw [hg.tsum_eq_add_tsum_ite [], epochListWeight_nil]
  congr 1
  let consFn : Fin N × List (Fin N) → List (Fin N) := fun p ↦ p.1 :: p.2
  have hinj : Function.Injective consFn := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    injection h with ha hL; subst ha hL; rfl
  have hsupp : Function.support
      (fun L ↦ if L = [] then (0 : ℝ) else epochListWeight model S L * g L) ⊆
      Set.range consFn := by
    intro L hL
    cases L with
    | nil => exfalso; exact hL (by simp)
    | cons a tail => exact ⟨(a, tail), rfl⟩
  rw [← hinj.tsum_eq hsupp]
  have hcons_sum : Summable (fun p : Fin N × List (Fin N) ↦
      epochListWeight model S (p.1 :: p.2) * g (p.1 :: p.2)) := hg.comp_injective hinj
  have hite : (fun p : Fin N × List (Fin N) ↦
      if consFn p = [] then (0 : ℝ) else epochListWeight model S (consFn p) * g (consFn p)) =
      fun p : Fin N × List (Fin N) ↦ epochListWeight model S (p.1 :: p.2) * g (p.1 :: p.2) := by
    ext ⟨_, _⟩; simp [consFn]
  rw [hite, hcons_sum.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [epochListWeight_cons, mul_assoc, tsum_mul_left]

private lemma mnlChoiceProb_div_noPurchase (S : Finset (Fin N)) (i : Fin N) :
    mnlChoiceProb model S i / mnlNoPurchaseProb model S = indicatorVec S i * model.v i := by
  rw [mnlChoiceProb_apply, mnlNoPurchaseProb_def, indicatorVec_apply]
  have hpos : assortmentDenom model S ≠ 0 := (assortmentDenom_pos model S).ne'
  split_ifs with hi
  · field_simp [hpos]
  · simp

private lemma sum_mnlChoiceProb_mul_div_noPurchase (S : Finset (Fin N)) (c : Fin N → ℝ) :
    (∑ i : Fin N, mnlChoiceProb model S i * c i) / mnlNoPurchaseProb model S =
      ∑ i ∈ S, c i * model.v i := by
  rw [Finset.sum_div]
  have hterm : ∀ i : Fin N, mnlChoiceProb model S i * c i / mnlNoPurchaseProb model S =
      if i ∈ S then c i * model.v i else 0 := fun i ↦ by
    rw [mul_div_right_comm, mnlChoiceProb_div_noPurchase, indicatorVec_apply]
    split_ifs <;> ring
  simp_rw [hterm]; simp [Finset.sum_ite_mem]

private lemma abs_sum_map_le (c : Fin N → ℝ) (L : List (Fin N)) :
    |(L.map c).sum| ≤ (∑ i : Fin N, |c i|) * ((L.length + 1 : ℕ) : ℝ) ^ 1 := by
  have hC : 0 ≤ ∑ i : Fin N, |c i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  induction L with
  | nil => simp [hC]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, pow_one] at ih ⊢
    have ha : |c a| ≤ ∑ i : Fin N, |c i| :=
      Finset.single_le_sum (f := fun i ↦ |c i|) (fun i _ ↦ abs_nonneg (c i)) (Finset.mem_univ a)
    have htri := abs_add_le (c a) (L.map c).sum
    push_cast at ih ⊢; linarith

private lemma summable_epochListWeight_linear_sub_pow (S : Finset (Fin N)) (c : Fin N → ℝ)
    (μ : ℝ) (d : ℕ) :
    Summable (fun L ↦ epochListWeight model S L * ((L.map c).sum - μ) ^ d) := by
  set M := (∑ i : Fin N, |c i|) + |μ|
  refine summable_epochListWeight_mul_of_le_pow model S
    (by positivity : 0 ≤ M ^ d) (d := d) fun L ↦ ?_
  rw [abs_pow, ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ d
  have h1 := abs_sum_map_le c L
  rw [pow_one] at h1
  have hge1 : (1 : ℝ) ≤ ((L.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L.length
  nlinarith [abs_sub (L.map c).sum μ, abs_nonneg μ]

/-- First moment of a linear statistic `(L.map c).sum` over `epochPurchaseListPMF`. -/
theorem epochPurchaseListPMF_expect_linear (S : Finset (Fin N)) (c : Fin N → ℝ) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * (L.map c).sum) =
      ∑ i ∈ S, c i * model.v i := by
  simp only [epochPurchaseListPMF_toReal]
  have hsum1 : Summable (fun L ↦ epochListWeight model S L * (L.map c).sum) := by
    simpa using summable_epochListWeight_linear_sub_pow model S c 0 1
  have hrec := tsum_epochListWeight_head_tail model S hsum1
  set E := ∑' L : List (Fin N), epochListWeight model S L * (L.map c).sum
  have hcons : ∀ i : Fin N,
      (∑' L : List (Fin N), epochListWeight model S L * ((i :: L).map c).sum) = c i + E := by
    intro i
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [Summable.tsum_add ((summable_epochListWeight model S).mul_right (c i)) hsum1,
      tsum_mul_right, tsum_epochListWeight, one_mul]
  simp only [List.map_nil, List.sum_nil, mul_zero, zero_add, hcons, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_mnlChoiceProb_eq] at hrec
  have hp₀ : mnlNoPurchaseProb model S ≠ 0 := (mnlNoPurchaseProb_pos model S).ne'
  have hlin : mnlNoPurchaseProb model S * E = ∑ i : Fin N, mnlChoiceProb model S i * c i := by
    linarith
  rw [← sum_mnlChoiceProb_mul_div_noPurchase, ← hlin, mul_div_cancel_left₀ E hp₀]

/-- Second moment of a linear statistic `(L.map c).sum` over `epochPurchaseListPMF`. -/
theorem epochPurchaseListPMF_expect_linear_sq (S : Finset (Fin N)) (c : Fin N → ℝ) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * ((L.map c).sum) ^ 2) =
      (∑ i ∈ S, (c i) ^ 2 * model.v i) + 2 * (∑ i ∈ S, c i * model.v i) ^ 2 := by
  simp only [epochPurchaseListPMF_toReal]
  have hsum1 : Summable (fun L ↦ epochListWeight model S L * (L.map c).sum) := by
    simpa using summable_epochListWeight_linear_sub_pow model S c 0 1
  have hsum2 : Summable (fun L ↦ epochListWeight model S L * ((L.map c).sum) ^ 2) := by
    simpa using summable_epochListWeight_linear_sub_pow model S c 0 2
  have hE1 : (∑' L, epochListWeight model S L * (L.map c).sum) = ∑ i ∈ S, c i * model.v i := by
    simpa using epochPurchaseListPMF_expect_linear model S c
  have hrec := tsum_epochListWeight_head_tail model S hsum2
  set E2 := ∑' L : List (Fin N), epochListWeight model S L * ((L.map c).sum) ^ 2
  set μ := ∑ k ∈ S, c k * model.v k
  have hcons : ∀ i : Fin N,
      (∑' L, epochListWeight model S L * (((i :: L).map c).sum) ^ 2) =
        (c i) ^ 2 + 2 * c i * μ + E2 := fun i ↦ by
    have hexp : ∀ L : List (Fin N),
        epochListWeight model S L * (((i :: L).map c).sum) ^ 2 =
          (epochListWeight model S L * (c i) ^ 2 +
            (2 * c i) * (epochListWeight model S L * (L.map c).sum)) +
            epochListWeight model S L * ((L.map c).sum) ^ 2 := fun L ↦ by
      simp only [List.map_cons, List.sum_cons]; ring
    simp_rw [hexp]
    rw [Summable.tsum_add (((summable_epochListWeight model S).mul_right ((c i) ^ 2)).add
        (hsum1.mul_left (2 * c i))) hsum2,
      Summable.tsum_add ((summable_epochListWeight model S).mul_right ((c i) ^ 2))
        (hsum1.mul_left (2 * c i)),
      tsum_mul_right, tsum_epochListWeight, one_mul, tsum_mul_left, hE1]
  simp only [List.map_nil, List.sum_nil, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add, hcons] at hrec
  have hsplit : (∑ i : Fin N, mnlChoiceProb model S i * ((c i) ^ 2 + 2 * c i * μ + E2)) =
      (∑ i : Fin N, mnlChoiceProb model S i * (c i) ^ 2) +
        2 * μ * (∑ i : Fin N, mnlChoiceProb model S i * c i) +
        (1 - mnlNoPurchaseProb model S) * E2 := by
    have h1 : ∀ i : Fin N, mnlChoiceProb model S i * ((c i) ^ 2 + 2 * c i * μ + E2) =
        mnlChoiceProb model S i * (c i) ^ 2 +
          (2 * μ * (mnlChoiceProb model S i * c i) + mnlChoiceProb model S i * E2) :=
      fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_mnlChoiceProb_eq, add_assoc]
  rw [hsplit] at hrec
  have hp₀ : mnlNoPurchaseProb model S ≠ 0 := (mnlNoPurchaseProb_pos model S).ne'
  have hlin : mnlNoPurchaseProb model S * E2 =
      (∑ i : Fin N, mnlChoiceProb model S i * (c i) ^ 2) +
        2 * μ * (∑ i : Fin N, mnlChoiceProb model S i * c i) := by linarith
  calc E2 = (mnlNoPurchaseProb model S * E2) / mnlNoPurchaseProb model S := by
        rw [mul_div_cancel_left₀ E2 hp₀]
    _ = (∑ i : Fin N, mnlChoiceProb model S i * (c i) ^ 2) / mnlNoPurchaseProb model S +
          2 * μ * ((∑ i : Fin N, mnlChoiceProb model S i * c i) / mnlNoPurchaseProb model S) := by
        rw [hlin, add_div, mul_div_assoc]
    _ = (∑ i ∈ S, (c i) ^ 2 * model.v i) + 2 * (∑ i ∈ S, c i * model.v i) ^ 2 := by
        rw [sum_mnlChoiceProb_mul_div_noPurchase, sum_mnlChoiceProb_mul_div_noPurchase]; ring

/-- Exact variance of a linear statistic `(L.map c).sum` over `epochPurchaseListPMF`. -/
theorem epochPurchaseListPMF_var_linear (S : Finset (Fin N)) (c : Fin N → ℝ) :
    (∑' L : List (Fin N),
      ((epochPurchaseListPMF model S) L).toReal * ((L.map c).sum - ∑ i ∈ S, c i * model.v i) ^ 2) =
      (∑ i ∈ S, (c i) ^ 2 * model.v i) + (∑ i ∈ S, c i * model.v i) ^ 2 := by
  set μ := ∑ i ∈ S, c i * model.v i
  have hsum1 : Summable (fun L ↦ epochListWeight model S L * (L.map c).sum) := by
    simpa using summable_epochListWeight_linear_sub_pow model S c 0 1
  have hsum2 : Summable (fun L ↦ epochListWeight model S L * ((L.map c).sum) ^ 2) := by
    simpa using summable_epochListWeight_linear_sub_pow model S c 0 2
  have hE1 := epochPurchaseListPMF_expect_linear model S c
  have hE2 := epochPurchaseListPMF_expect_linear_sq model S c
  simp only [epochPurchaseListPMF_toReal] at hE1 hE2 ⊢
  have hexp : ∀ L : List (Fin N),
      epochListWeight model S L * ((L.map c).sum - μ) ^ 2 =
        (epochListWeight model S L * ((L.map c).sum) ^ 2 +
          (-2 * μ) * (epochListWeight model S L * (L.map c).sum)) +
          epochListWeight model S L * μ ^ 2 := fun _ ↦ by ring
  simp_rw [hexp]
  rw [Summable.tsum_add (hsum2.add (hsum1.mul_left (-2 * μ)))
      ((summable_epochListWeight model S).mul_right (μ ^ 2)),
    Summable.tsum_add hsum2 (hsum1.mul_left (-2 * μ)),
    tsum_mul_left, tsum_mul_right, tsum_epochListWeight, hE1, hE2]
  ring

/-- Conditional first moment `𝔼[n(i) | S] = 1_{i ∈ S} v_i`. -/
theorem epochPurchaseListPMF_expect_count (S : Finset (Fin N)) (i : Fin N) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * (epochItemCount L i : ℝ)) =
      indicatorVec S i * model.v i := by
  let c : Fin N → ℝ := fun k ↦ if k = i then 1 else 0
  have hrew : ∀ L : List (Fin N), (epochItemCount L i : ℝ) = (L.map c).sum := fun L ↦ by
    rw [← sum_mul_epochItemCount]; simp [c]
  simp_rw [hrew, epochPurchaseListPMF_expect_linear]; simp [c, indicatorVec_apply, ite_mul]

/-- Conditional second moment `𝔼[n(i)² | S] = 1_{i ∈ S} v_i (1 + 2 v_i)`. -/
theorem epochPurchaseListPMF_expect_count_sq (S : Finset (Fin N)) (i : Fin N) :
    (∑' L : List (Fin N),
      ((epochPurchaseListPMF model S) L).toReal * (epochItemCount L i : ℝ) ^ 2) =
      indicatorVec S i * model.v i * (1 + 2 * model.v i) := by
  let c : Fin N → ℝ := fun k ↦ if k = i then 1 else 0
  have hrew : ∀ L : List (Fin N), (epochItemCount L i : ℝ) = (L.map c).sum := fun L ↦ by
    rw [← sum_mul_epochItemCount]; simp [c]
  simp_rw [hrew, epochPurchaseListPMF_expect_linear_sq]; rw [indicatorVec_apply]
  simp only [c, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq']
  split_ifs <;> ring

/-- Conditional variance `𝔼[(n(i) - 1_{i ∈ S} v_i)² | S] = 1_{i ∈ S} v_i (1 + v_i)`. -/
theorem epochPurchaseListPMF_var_count (S : Finset (Fin N)) (i : Fin N) :
    (∑' L : List (Fin N),
      ((epochPurchaseListPMF model S) L).toReal *
        ((epochItemCount L i : ℝ) - indicatorVec S i * model.v i) ^ 2) =
      indicatorVec S i * model.v i * (1 + model.v i) := by
  let c : Fin N → ℝ := fun k ↦ if k = i then 1 else 0
  have h := epochPurchaseListPMF_var_linear model S c
  have hrew : ∀ L : List (Fin N),
      ((L.map c).sum - ∑ k ∈ S, c k * model.v k) =
        (epochItemCount L i : ℝ) - indicatorVec S i * model.v i := fun L ↦ by
    rw [← sum_mul_epochItemCount]; simp [c, indicatorVec_apply, ite_mul]
  simp_rw [hrew] at h
  rw [h, indicatorVec_apply]
  simp only [c, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq']
  split_ifs <;> ring

/-- Conditional expected purchase count `𝔼[|L| | S] = ∑_{i ∈ S} v_i`. -/
theorem epochPurchaseListPMF_expect_length (S : Finset (Fin N)) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * (L.length : ℝ)) =
      ∑ i ∈ S, model.v i := by
  have hrew : ∀ L : List (Fin N), (L.length : ℝ) = (L.map fun _ ↦ (1 : ℝ)).sum := by simp
  simp_rw [hrew, epochPurchaseListPMF_expect_linear, one_mul]

/-- Conditional expected epoch length `𝔼[m | S] = 1 + ∑_{i ∈ S} v_i`. -/
theorem epochPurchaseListPMF_expect_epochLength (S : Finset (Fin N)) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * (epochLength L : ℝ)) =
      assortmentDenom model S := by
  have h1 : Summable (fun L ↦ epochListWeight model S L * (L.length : ℝ)) :=
    summable_epochListWeight_mul_of_le_pow model S zero_le_one (d := 1) fun L ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; linarith
  have hexp : ∀ L : List (Fin N),
      ((epochPurchaseListPMF model S) L).toReal * (epochLength L : ℝ) =
        epochListWeight model S L + epochListWeight model S L * (L.length : ℝ) := fun L ↦ by
    rw [epochPurchaseListPMF_toReal, epochLength_def]; push_cast; ring
  simp_rw [hexp]
  rw [Summable.tsum_add (summable_epochListWeight model S) h1, tsum_epochListWeight,
    ← funext (fun L ↦ congrArg (· * (L.length : ℝ)) (epochPurchaseListPMF_toReal model S L)),
    epochPurchaseListPMF_expect_length, assortmentDenom_def]

/-- Conditional variance of `|L|` under `S`: `𝔼[(|L| - ∑_{i ∈ S} v_i)² | S] = V_S (1 + V_S)`. -/
theorem epochPurchaseListPMF_var_length (S : Finset (Fin N)) :
    (∑' L : List (Fin N),
      ((epochPurchaseListPMF model S) L).toReal * ((L.length : ℝ) - ∑ i ∈ S, model.v i) ^ 2) =
      (∑ i ∈ S, model.v i) * (1 + ∑ i ∈ S, model.v i) := by
  have hrew : ∀ L : List (Fin N), (L.length : ℝ) = (L.map fun _ ↦ (1 : ℝ)).sum := by simp
  have h := epochPurchaseListPMF_var_linear model S (fun _ ↦ (1 : ℝ))
  simp only [one_pow, one_mul, ← hrew] at h
  linarith

/-- Conditional expected profit `𝔼[β | S] = ∑_{i ∈ S} r_i v_i`. -/
theorem epochPurchaseListPMF_expect_profit (S : Finset (Fin N)) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * epochProfit model L) =
      ∑ i ∈ S, model.r i * model.v i := by
  simp_rw [epochProfit_def, epochPurchaseListPMF_expect_linear]

/-- Conditional fourth-moment bound `𝔼[m⁴ | S] ≤ 24 (1 + ∑_{i ∈ S} v_i)⁴`. -/
theorem epochPurchaseListPMF_expect_epochLength_pow_four (S : Finset (Fin N)) :
    (∑' L : List (Fin N), ((epochPurchaseListPMF model S) L).toReal * (epochLength L : ℝ) ^ 4) ≤
      24 * (assortmentDenom model S) ^ 4 := by
  simp only [epochPurchaseListPMF_toReal]
  have hsum : ∀ k : ℕ, Summable (fun L ↦ epochListWeight model S L * (epochLength L : ℝ) ^ k) :=
    fun k ↦ summable_epochListWeight_mul_of_le_pow model S zero_le_one (d := k) fun L ↦ by
      rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 L.length, one_mul]
  set D := assortmentDenom model S
  have hD_pos : 0 < D := assortmentDenom_pos model S
  have hV_nn : 0 ≤ D - 1 := sub_nonneg.mpr (one_le_assortmentDenom model S)
  have hp₀_ne : mnlNoPurchaseProb model S ≠ 0 := (mnlNoPurchaseProb_pos model S).ne'
  have hq_div : (1 - mnlNoPurchaseProb model S) / mnlNoPurchaseProb model S = D - 1 := by
    rw [mnlNoPurchaseProb_def, one_div, sub_div, div_self (inv_ne_zero hD_pos.ne'),
      div_inv_eq_mul, one_mul]
  have hstep : ∀ k : ℕ,
      (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ k) =
        1 + (D - 1) *
          ∑' L, epochListWeight model S L *
            (((epochLength L : ℝ) + 1) ^ k - (epochLength L : ℝ) ^ k) := by
    intro k
    have hsum_sh : Summable (fun L ↦ epochListWeight model S L * ((epochLength L : ℝ) + 1) ^ k) :=
      summable_epochListWeight_mul_of_le_pow model S (by positivity : (0 : ℝ) ≤ 2 ^ k) (d := k)
        fun L ↦ by
          rw [abs_of_nonneg (by positivity), epochLength_def, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          push_cast; linarith
    have hrec := tsum_epochListWeight_head_tail model S (hsum k)
    have hcons : ∀ i : Fin N,
        (∑' L, epochListWeight model S L * (epochLength (i :: L) : ℝ) ^ k) =
          ∑' L, epochListWeight model S L * ((epochLength L : ℝ) + 1) ^ k :=
      fun _ ↦ tsum_congr fun L ↦ by rw [epochLength_cons]; norm_cast
    simp only [epochLength_nil, Nat.cast_one, one_pow, mul_one, hcons, ← Finset.sum_mul,
      sum_mnlChoiceProb_eq] at hrec
    set Ek := ∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ k
    set Sk := ∑' L, epochListWeight model S L * ((epochLength L : ℝ) + 1) ^ k
    set Dk := ∑' L, epochListWeight model S L *
      (((epochLength L : ℝ) + 1) ^ k - (epochLength L : ℝ) ^ k)
    have hSk : Sk = Ek + Dk := by
      have hdiff : Sk - Ek = Dk := by
        rw [← Summable.tsum_sub hsum_sh (hsum k)]; exact tsum_congr fun _ ↦ (mul_sub _ _ _).symm
      linarith
    rw [hSk] at hrec
    have hlin : mnlNoPurchaseProb model S * Ek =
        mnlNoPurchaseProb model S + (1 - mnlNoPurchaseProb model S) * Dk := by linarith
    calc Ek = (mnlNoPurchaseProb model S * Ek) / mnlNoPurchaseProb model S := by
          rw [mul_div_cancel_left₀ Ek hp₀_ne]
      _ = 1 + ((1 - mnlNoPurchaseProb model S) / mnlNoPurchaseProb model S) * Dk := by
          rw [hlin, add_div, div_self hp₀_ne, mul_div_right_comm]
      _ = 1 + (D - 1) * Dk := by rw [hq_div]
  have hM1 : (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ 1) = D := by
    rw [hstep 1]; simp only [pow_one, add_sub_cancel_left, mul_one, tsum_epochListWeight]; ring
  have hM2 : (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ 2) =
      1 + (D - 1) * (2 * D + 1) := by
    rw [hstep 2]; congr 2
    simp_rw [show ∀ L, epochListWeight model S L *
        (((epochLength L : ℝ) + 1) ^ 2 - (epochLength L : ℝ) ^ 2) =
        2 * (epochListWeight model S L * (epochLength L : ℝ) ^ 1) +
          epochListWeight model S L from fun _ ↦ by ring]
    rw [Summable.tsum_add ((hsum 1).mul_left 2) (summable_epochListWeight model S),
      tsum_mul_left, hM1, tsum_epochListWeight]
  have hM3 : (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ 3) =
      1 + (D - 1) * (3 * (1 + (D - 1) * (2 * D + 1)) + 3 * D + 1) := by
    rw [hstep 3]; congr 2
    simp_rw [show ∀ L, epochListWeight model S L *
        (((epochLength L : ℝ) + 1) ^ 3 - (epochLength L : ℝ) ^ 3) =
        (3 * (epochListWeight model S L * (epochLength L : ℝ) ^ 2) +
          3 * (epochListWeight model S L * (epochLength L : ℝ) ^ 1)) +
          epochListWeight model S L from fun _ ↦ by ring]
    rw [Summable.tsum_add (((hsum 2).mul_left 3).add ((hsum 1).mul_left 3))
        (summable_epochListWeight model S),
      Summable.tsum_add ((hsum 2).mul_left 3) ((hsum 1).mul_left 3),
      tsum_mul_left, tsum_mul_left, hM2, hM1, tsum_epochListWeight]
  have hM4 : (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ 4) =
      1 + (D - 1) *
        (4 * (1 + (D - 1) * (3 * (1 + (D - 1) * (2 * D + 1)) + 3 * D + 1)) +
          6 * (1 + (D - 1) * (2 * D + 1)) + 4 * D + 1) := by
    rw [hstep 4]; congr 2
    simp_rw [show ∀ L, epochListWeight model S L *
        (((epochLength L : ℝ) + 1) ^ 4 - (epochLength L : ℝ) ^ 4) =
        ((4 * (epochListWeight model S L * (epochLength L : ℝ) ^ 3) +
          6 * (epochListWeight model S L * (epochLength L : ℝ) ^ 2)) +
          4 * (epochListWeight model S L * (epochLength L : ℝ) ^ 1)) +
          epochListWeight model S L from fun _ ↦ by ring]
    rw [Summable.tsum_add
        ((((hsum 3).mul_left 4).add ((hsum 2).mul_left 6)).add ((hsum 1).mul_left 4))
        (summable_epochListWeight model S),
      Summable.tsum_add (((hsum 3).mul_left 4).add ((hsum 2).mul_left 6))
        ((hsum 1).mul_left 4),
      Summable.tsum_add ((hsum 3).mul_left 4) ((hsum 2).mul_left 6),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hM3, hM2, hM1, tsum_epochListWeight]
  rw [hM4]
  have hdiff : 24 * D ^ 4 -
      (1 + (D - 1) *
        (4 * (1 + (D - 1) * (3 * (1 + (D - 1) * (2 * D + 1)) + 3 * D + 1)) +
          6 * (1 + (D - 1) * (2 * D + 1)) + 4 * D + 1)) =
      36 * (D - 1) ^ 3 + 94 * (D - 1) ^ 2 + 81 * (D - 1) + 23 := by ring
  have hnn : 0 ≤ 36 * (D - 1) ^ 3 + 94 * (D - 1) ^ 2 + 81 * (D - 1) + 23 := by positivity
  linarith

end EpochPurchasePMF

section SampleEpochAndLemma5

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Joint single-epoch PMF over `(S, L)` obtained by BvN assortment sampling from `x`
followed by offering `S` repeatedly until the first MNL no-purchase event. -/
noncomputable def sampleEpochPMF (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    PMF (Finset (Fin N) × List (Fin N)) :=
  PMF.bind (sampleAssortmentPMF K x hx01 hxK) fun S ↦
    PMF.map (fun L ↦ (S, L)) (epochPurchaseListPMF model S)

lemma sampleEpochPMF_def (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    sampleEpochPMF model K x hx01 hxK =
      PMF.bind (sampleAssortmentPMF K x hx01 hxK) fun S ↦
        PMF.map (fun L ↦ (S, L)) (epochPurchaseListPMF model S) := by rfl

lemma sampleEpochPMF_apply (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    (SL : Finset (Fin N) × List (Fin N)) :
    sampleEpochPMF model K x hx01 hxK SL =
      sampleAssortmentPMF K x hx01 hxK SL.1 * epochPurchaseListPMF model SL.1 SL.2 := by
  rw [sampleEpochPMF_def, PMF.bind_apply, tsum_eq_single SL.1]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single SL.2]
    · simp
    · intro L hne; simp [show SL ≠ (SL.1, L) from fun h ↦ hne (congrArg Prod.snd h).symm]
  · intro S hne
    have hzero : (PMF.map (fun L ↦ (S, L)) (epochPurchaseListPMF model S)) SL = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun L ↦ by
        simp [show SL ≠ (S, L) from fun h ↦ hne (congrArg Prod.fst h).symm]
    simp [hzero]

@[simp]
lemma sampleEpochPMF_toReal (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    (SL : Finset (Fin N) × List (Fin N)) :
    ((sampleEpochPMF model K x hx01 hxK) SL).toReal =
      ((sampleAssortmentPMF K x hx01 hxK) SL.1).toReal * epochListWeight model SL.1 SL.2 := by
  rw [sampleEpochPMF_apply, ENNReal.toReal_mul, epochPurchaseListPMF_toReal]

lemma sampleEpochPMF_support (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {SL : Finset (Fin N) × List (Fin N)}
    (hSL : SL ∈ (sampleEpochPMF model K x hx01 hxK).support) :
    SL.1.card ≤ K ∧ ∀ i ∈ SL.2, i ∈ SL.1 := by
  rw [PMF.mem_support_iff, sampleEpochPMF_apply, mul_ne_zero_iff] at hSL
  exact ⟨sampleAssortmentPMF_card_le K x hx01 hxK ((PMF.mem_support_iff _ _).mpr hSL.1),
    (mem_support_epochPurchaseListPMF_iff model SL.1 SL.2).mp
      ((PMF.mem_support_iff _ _).mpr hSL.2)⟩

/-- Summability of `f` under `sampleEpochPMF` from polynomial growth in `SL.2.length`. -/
lemma summable_sampleEpochPMF_mul_of_le_pow (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {f : Finset (Fin N) × List (Fin N) → ℝ} (C : ℝ) (d : ℕ) (hC : 0 ≤ C)
    (hf : ∀ SL, |f SL| ≤ C * ((SL.2.length + 1 : ℕ) : ℝ) ^ d) :
    Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal * f SL) := by
  have hnorm : Summable (fun SL : Finset (Fin N) × List (Fin N) ↦
      ‖((sampleEpochPMF model K x hx01 hxK) SL).toReal * f SL‖) := by
    rw [← (Equiv.sigmaEquivProd (Finset (Fin N)) (List (Fin N))).summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun S ↦ ?_, (hasSum_fintype _).summable⟩
    have hS := (summable_epochListWeight_mul_of_le_pow model S hC
      (g := fun L ↦ |f (S, L)|) fun L ↦ by simpa using hf (S, L)).mul_left
      ((sampleAssortmentPMF K x hx01 hxK S).toReal)
    exact hS.congr fun L ↦ by
      simp only [Equiv.sigmaEquivProd_apply, sampleEpochPMF_toReal, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (epochListWeight_nonneg model S L),
        mul_assoc]
  exact hnorm.of_norm

/-- Law of total expectation for `sampleEpochPMF` conditioning on the sampled assortment `S`. -/
theorem sampleEpochPMF_tsum_mul (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {f : Finset (Fin N) × List (Fin N) → ℝ}
    (hf : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal * f SL)) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal * f SL) =
      ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
        (∑' L : List (Fin N), epochListWeight model S L * f (S, L)) := by
  rw [hf.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun S _ ↦ by simp_rw [sampleEpochPMF_toReal, mul_assoc, tsum_mul_left]

/-- Centered product purchase deviation `Δ(i) = n(i) - v_i x_i`. -/
def epochDelta (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) (i : Fin N) : ℝ :=
  (epochItemCount SL.2 i : ℝ) - model.v i * x i

lemma epochDelta_def (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) (i : Fin N) :
    epochDelta model x SL i = (epochItemCount SL.2 i : ℝ) - model.v i * x i := by rfl

/-- Total purchase count deviation `Δ = ∑ i, Δ(i)`. -/
def epochDeltaSum (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) : ℝ :=
  ∑ i : Fin N, epochDelta model x SL i

lemma epochDeltaSum_def (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) :
    epochDeltaSum model x SL = ∑ i : Fin N, epochDelta model x SL i := by rfl

lemma epochDeltaSum_eq_length_sub (x : Fin N → ℝ) (SL : Finset (Fin N) × List (Fin N)) :
    epochDeltaSum model x SL = (SL.2.length : ℝ) - ∑ i : Fin N, model.v i * x i := by
  rw [epochDeltaSum_def]
  simp only [epochDelta_def, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_epochItemCount]

lemma epochDeltaSum_eq_epochLength_sub_mnlDenom (x : Fin N → ℝ)
    (SL : Finset (Fin N) × List (Fin N)) :
    epochDeltaSum model x SL = (epochLength SL.2 : ℝ) - mnlDenom model x := by
  rw [epochDeltaSum_eq_length_sub, epochLength_def, mnlDenom_def]; push_cast; ring

private lemma sum_weighted_v_le {K : ℕ} {S : Finset (Fin N)} (hcard : S.card ≤ K)
    {w : Fin N → ℝ} {B₀ W₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hW₀_nn : 0 ≤ W₀)
    (hB₀ : ∀ i, model.v i ≤ B₀) (hw : ∀ i, w i ≤ W₀) :
    ∑ i ∈ S, w i * model.v i ≤ W₀ * B₀ * (K : ℝ) := by
  calc ∑ i ∈ S, w i * model.v i
      ≤ ∑ _i ∈ S, W₀ * B₀ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hw i) (hB₀ i) (model.v_pos i).le hW₀_nn
    _ = (S.card : ℝ) * (W₀ * B₀) := by simp
    _ ≤ (K : ℝ) * (W₀ * B₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = W₀ * B₀ * (K : ℝ) := by ring

/-- Second-moment bound for any nonnegative weighted sum `∑_i c_i Δ(i)` (`0 ≤ c_i ≤ C₀`). -/
theorem sampleEpochPMF_expect_weighted_delta_sq_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {c : Fin N → ℝ} {B₀ C₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hC₀_nn : 0 ≤ C₀)
    (hB₀ : ∀ i, model.v i ≤ B₀) (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ C₀) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, c i * epochDelta model x SL i) ^ 2) ≤
      C₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) := by
  set μ_x := ∑ i : Fin N, (c i * model.v i) * x i
  have hrew : ∀ SL : Finset (Fin N) × List (Fin N),
      ∑ i : Fin N, c i * epochDelta model x SL i = (SL.2.map c).sum - μ_x := fun SL ↦ by
    simp only [μ_x, epochDelta_def, mul_sub, Finset.sum_sub_distrib, sum_mul_epochItemCount,
      mul_assoc]
  set M_c := (∑ i : Fin N, |c i|) + |μ_x|
  have hsum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, c i * epochDelta model x SL i) ^ 2) := by
    refine summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (M_c ^ 2) 2
      (sq_nonneg M_c) fun SL ↦ ?_
    rw [hrew, abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 := abs_sum_map_le c SL.2; rw [pow_one] at h1
    have hge1 : (1 : ℝ) ≤ ((SL.2.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith [abs_sub (SL.2.map c).sum μ_x, abs_nonneg μ_x]
  rw [sampleEpochPMF_tsum_mul model K x hx01 hxK hsum]
  have hinner : ∀ S : Finset (Fin N),
      (∑' L, epochListWeight model S L * (∑ i : Fin N, c i * epochDelta model x (S, L) i) ^ 2) =
        ((∑ i ∈ S, (c i) ^ 2 * model.v i) + (∑ i ∈ S, c i * model.v i) ^ 2) +
          ((∑ i ∈ S, c i * model.v i) - μ_x) ^ 2 := fun S ↦ by
    set μ_S := ∑ i ∈ S, c i * model.v i
    have hsumL1 := summable_epochListWeight_linear_sub_pow model S c μ_S 1
    have hsumL2 := summable_epochListWeight_linear_sub_pow model S c μ_S 2
    have hmean0 : (∑' L, epochListWeight model S L * ((L.map c).sum - μ_S)) = 0 := by
      simp_rw [mul_sub]
      have h1 : Summable (fun L ↦ epochListWeight model S L * (L.map c).sum) := by
        simpa using summable_epochListWeight_linear_sub_pow model S c 0 1
      rw [Summable.tsum_sub h1 ((summable_epochListWeight model S).mul_right μ_S),
        tsum_mul_right, tsum_epochListWeight, one_mul]
      have hE := epochPurchaseListPMF_expect_linear model S c
      simp only [epochPurchaseListPMF_toReal] at hE; linarith
    have hvar := epochPurchaseListPMF_var_linear model S c
    simp only [epochPurchaseListPMF_toReal] at hvar
    simp_rw [show ∀ L, epochListWeight model S L *
        (∑ i : Fin N, c i * epochDelta model x (S, L) i) ^ 2 =
        (epochListWeight model S L * ((L.map c).sum - μ_S) ^ 2 +
          (2 * (μ_S - μ_x)) * (epochListWeight model S L * ((L.map c).sum - μ_S))) +
          epochListWeight model S L * (μ_S - μ_x) ^ 2 from fun L ↦ by rw [hrew (S, L)]; ring]
    rw [Summable.tsum_add (hsumL2.add (by simpa using hsumL1.mul_left (2 * (μ_S - μ_x))))
        ((summable_epochListWeight model S).mul_right ((μ_S - μ_x) ^ 2)),
      Summable.tsum_add hsumL2 (by simpa using hsumL1.mul_left (2 * (μ_S - μ_x))),
      tsum_mul_left, hmean0, mul_zero, add_zero, tsum_mul_right, tsum_epochListWeight, one_mul,
      hvar]
  simp_rw [hinner]
  have hS_sq : (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
      (∑ i ∈ S, c i * model.v i) ^ 2) ≤ (C₀ * B₀ * (K : ℝ)) ^ 2 := by
    calc (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
          (∑ i ∈ S, c i * model.v i) ^ 2)
        ≤ ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
            (C₀ * B₀ * (K : ℝ)) ^ 2 := Finset.sum_le_sum fun S _ ↦ by
          by_cases hp0 : (sampleAssortmentPMF K x hx01 hxK) S = 0
          · simp [hp0]
          · have hcard := sampleAssortmentPMF_card_le K x hx01 hxK
              ((PMF.mem_support_iff _ _).mpr hp0)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀
                (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 i) (model.v_pos i).le)
                (sum_weighted_v_le model hcard hB₀_nn hC₀_nn hB₀ hc_le) 2)
              ENNReal.toReal_nonneg
      _ = (C₀ * B₀ * (K : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, sampleAssortmentPMF_sum_toReal, one_mul]
  have hvarS : (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
      ((∑ i ∈ S, c i * model.v i) - μ_x) ^ 2) ≤ (C₀ * B₀ * (K : ℝ)) ^ 2 := by
    simp_rw [show ∀ S : Finset (Fin N),
        ((sampleAssortmentPMF K x hx01 hxK) S).toReal * ((∑ i ∈ S, c i * model.v i) - μ_x) ^ 2 =
          ((sampleAssortmentPMF K x hx01 hxK) S).toReal * (∑ i ∈ S, c i * model.v i) ^ 2 -
            2 * μ_x * (((sampleAssortmentPMF K x hx01 hxK) S).toReal *
              (∑ i ∈ S, c i * model.v i)) +
            μ_x ^ 2 * ((sampleAssortmentPMF K x hx01 hxK) S).toReal from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sampleAssortmentPMF_expect_sum K x hx01 hxK (fun i ↦ c i * model.v i),
      sampleAssortmentPMF_sum_toReal K x hx01 hxK]
    nlinarith [sq_nonneg μ_x]
  have hlinS : (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
      (∑ i ∈ S, (c i) ^ 2 * model.v i)) ≤ C₀ ^ 2 * B₀ * (K : ℝ) := by
    calc (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
          (∑ i ∈ S, (c i) ^ 2 * model.v i))
        ≤ ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
            (C₀ ^ 2 * B₀ * (K : ℝ)) := Finset.sum_le_sum fun S _ ↦ by
          by_cases hp0 : (sampleAssortmentPMF K x hx01 hxK) S = 0
          · simp [hp0]
          · have hcard := sampleAssortmentPMF_card_le K x hx01 hxK
              ((PMF.mem_support_iff _ _).mpr hp0)
            exact mul_le_mul_of_nonneg_left
              (sum_weighted_v_le model hcard hB₀_nn (sq_nonneg C₀) hB₀
                (fun i ↦ pow_le_pow_left₀ (hc0 i) (hc_le i) 2))
              ENNReal.toReal_nonneg
      _ = C₀ ^ 2 * B₀ * (K : ℝ) := by
          rw [← Finset.sum_mul, sampleAssortmentPMF_sum_toReal, one_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  nlinarith

/-- Lemma 5: under single-epoch sampling from `x`, `epochDelta`
and `epochDeltaSum` are summable with exact expectation `0`, and expected epoch profit equals
`psiObj model x`. -/
theorem lem_delta_centered (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ)) :
    (∀ i : Fin N,
      Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDelta model x SL i) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDelta model x SL i) = 0) ∧
    (Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDeltaSum model x SL) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDeltaSum model x SL) = 0) ∧
    (Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochProfit model SL.2) ∧
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochProfit model SL.2) = psiObj model x) := by
  have hsum_delta : ∀ i : Fin N,
      Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDelta model x SL i) := fun i ↦ by
    have hv_pos := model.v_pos i
    refine summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (1 + model.v i) 1
      (by positivity) fun SL ↦ ?_
    rw [epochDelta_def, pow_one, abs_le]
    have hcnt0 : (0 : ℝ) ≤ (epochItemCount SL.2 i : ℝ) := Nat.cast_nonneg _
    have hcnt : (epochItemCount SL.2 i : ℝ) ≤ (SL.2.length : ℝ) := by
      exact_mod_cast List.count_le_length
    have hvx0 : 0 ≤ model.v i * x i := mul_nonneg hv_pos.le (hx01 i).1
    have hvx1 : model.v i * x i ≤ model.v i := mul_le_of_le_one_right hv_pos.le (hx01 i).2
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hmean_delta : ∀ i : Fin N,
      (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        epochDelta model x SL i) = 0 := fun i ↦ by
    rw [sampleEpochPMF_tsum_mul model K x hx01 hxK (hsum_delta i)]
    have hinner : ∀ S : Finset (Fin N),
        (∑' L, epochListWeight model S L * epochDelta model x (S, L) i) =
          indicatorVec S i * model.v i - model.v i * x i := fun S ↦ by
      have hcnt_sum : Summable (fun L ↦ epochListWeight model S L * (epochItemCount L i : ℝ)) :=
        summable_epochListWeight_mul_of_le_pow model S zero_le_one (d := 1) fun L ↦ by
          rw [abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]
          exact_mod_cast Nat.le_succ_of_le (List.count_le_length (a := i) (l := L))
      simp_rw [epochDelta_def, mul_sub]
      rw [Summable.tsum_sub hcnt_sum ((summable_epochListWeight model S).mul_right _),
        tsum_mul_right, tsum_epochListWeight, one_mul]
      have hE := epochPurchaseListPMF_expect_count model S i
      simp only [epochPurchaseListPMF_toReal] at hE; rw [hE]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ S : Finset (Fin N),
        ((sampleAssortmentPMF K x hx01 hxK) S).toReal * (indicatorVec S i * model.v i)) =
        model.v i * x i := by
      rw [← sampleAssortmentPMF_expect_indicatorVec K x hx01 hxK i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← Finset.sum_mul, sampleAssortmentPMF_sum_toReal, one_mul, sub_self]
  have hsum_dsum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      epochDeltaSum model x SL) :=
    (summable_sum (s := Finset.univ) fun i _ ↦ hsum_delta i).congr fun SL ↦ by
      rw [epochDeltaSum_def, Finset.mul_sum]
  have hmean_dsum : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      epochDeltaSum model x SL) = 0 := by
    simp_rw [epochDeltaSum_def, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun i _ ↦ hsum_delta i]
    exact Finset.sum_eq_zero fun i _ ↦ hmean_delta i
  have hsum_prof : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      epochProfit model SL.2) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK (∑ i : Fin N, |model.r i|) 1
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (model.r i)) fun SL ↦ by
        simpa [epochProfit_def] using abs_sum_map_le model.r SL.2
  have hmean_prof : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      epochProfit model SL.2) = psiObj model x := by
    rw [sampleEpochPMF_tsum_mul model K x hx01 hxK hsum_prof]
    simp_rw [show ∀ S : Finset (Fin N),
      (∑' L, epochListWeight model S L * epochProfit model L) =
        ∑ i ∈ S, model.r i * model.v i from fun S ↦ by
          simpa using epochPurchaseListPMF_expect_profit model S]
    rw [sampleAssortmentPMF_expect_sum K x hx01 hxK (fun i ↦ model.r i * model.v i), psiObj_def]
  exact ⟨fun i ↦ ⟨hsum_delta i, hmean_delta i⟩, ⟨hsum_dsum, hmean_dsum⟩, ⟨hsum_prof, hmean_prof⟩⟩

/-- Second-moment bound `𝔼[Δ²] ≤ B₀ K (1 + 2 B₀ K)` for `epochDeltaSum`. -/
theorem sampleEpochPMF_expect_deltaSum_sq_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochDeltaSum model x SL) ^ 2) ≤
      B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) := by
  simpa [epochDeltaSum_def, one_mul, one_pow] using
    sampleEpochPMF_expect_weighted_delta_sq_le model K x hx01 hxK
      (c := fun _ ↦ (1 : ℝ)) (C₀ := 1) hB₀_nn zero_le_one hB₀ (fun _ ↦ zero_le_one)
      (fun _ ↦ le_rfl)

/-- Second-moment bound `𝔼[(∑_i A_{ij} Δ(i))²] ≤ A₀² B₀ K (1 + 2 B₀ K)`. -/
theorem sampleEpochPMF_expect_resource_delta_sq_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {A₀ B₀ : ℝ} (hA₀_nn : 0 ≤ A₀) (hB₀_nn : 0 ≤ B₀)
    (hA₀ : ∀ i j, model.A i j ≤ A₀) (hB₀ : ∀ i, model.v i ≤ B₀) (j : Fin M) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, model.A i j * epochDelta model x SL i) ^ 2) ≤
      A₀ ^ 2 * B₀ * (K : ℝ) * (1 + 2 * B₀ * (K : ℝ)) :=
  sampleEpochPMF_expect_weighted_delta_sq_le model K x hx01 hxK hB₀_nn hA₀_nn hB₀
    (fun i ↦ model.A_nonneg i j) (fun i ↦ hA₀ i j)

/-- Fourth-moment bound `𝔼[m⁴] ≤ 24 (1 + B₀ K)⁴` under `sampleEpochPMF`. -/
theorem sampleEpochPMF_expect_epochLength_pow_four_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ i, model.v i ≤ B₀) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal * (epochLength SL.2 : ℝ) ^ 4) ≤
      24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
  have hsum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochLength SL.2 : ℝ) ^ 4) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
      rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 SL.2.length, one_mul]
  rw [sampleEpochPMF_tsum_mul model K x hx01 hxK hsum]
  calc (∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
        (∑' L, epochListWeight model S L * (epochLength L : ℝ) ^ 4))
      ≤ ∑ S : Finset (Fin N), ((sampleAssortmentPMF K x hx01 hxK) S).toReal *
          (24 * (1 + B₀ * (K : ℝ)) ^ 4) := Finset.sum_le_sum fun S _ ↦ by
        by_cases hp0 : (sampleAssortmentPMF K x hx01 hxK) S = 0
        · simp [hp0]
        · have hcard := sampleAssortmentPMF_card_le K x hx01 hxK ((PMF.mem_support_iff _ _).mpr hp0)
          have hD : assortmentDenom model S ≤ 1 + B₀ * (K : ℝ) := by
            rw [assortmentDenom_def]
            have hv := sum_weighted_v_le model hcard hB₀_nn zero_le_one hB₀
              (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ le_rfl)
            simp only [one_mul] at hv; linarith
          have h4 := epochPurchaseListPMF_expect_epochLength_pow_four model S
          simp only [epochPurchaseListPMF_toReal] at h4
          have hpow := pow_le_pow_left₀ (assortmentDenom_pos model S).le hD 4
          exact mul_le_mul_of_nonneg_left (h4.trans (by linarith)) ENNReal.toReal_nonneg
    _ = 24 * (1 + B₀ * (K : ℝ)) ^ 4 := by
        rw [← Finset.sum_mul, sampleAssortmentPMF_sum_toReal, one_mul]

/-- Fourth-moment bound `𝔼[(∑_i c_i Δ(i))⁴] ≤ 200 C₀⁴ (1 + B₀ K)⁴` for `0 ≤ c_i ≤ C₀`. -/
theorem sampleEpochPMF_expect_weighted_delta_pow_four_le (K : ℕ) (x : Fin N → ℝ)
    (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxK : ∑ i : Fin N, x i ≤ (K : ℝ))
    {c : Fin N → ℝ} {B₀ C₀ : ℝ} (hB₀_nn : 0 ≤ B₀) (hC₀_nn : 0 ≤ C₀)
    (hB₀ : ∀ i, model.v i ≤ B₀) (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ C₀) :
    (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, c i * epochDelta model x SL i) ^ 4) ≤
      200 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 := by
  have hpoint : ∀ SL : Finset (Fin N) × List (Fin N),
      (∑ i : Fin N, c i * epochDelta model x SL i) ^ 4 ≤
        8 * C₀ ^ 4 * (epochLength SL.2 : ℝ) ^ 4 + 8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    intro SL
    have hsum1 : 0 ≤ ∑ i : Fin N, c i * (epochItemCount SL.2 i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 i) (Nat.cast_nonneg _)
    have hsum1_le : ∑ i : Fin N, c i * (epochItemCount SL.2 i : ℝ) ≤
        C₀ * (epochLength SL.2 : ℝ) := by
      calc ∑ i : Fin N, c i * (epochItemCount SL.2 i : ℝ)
          ≤ ∑ i : Fin N, C₀ * (epochItemCount SL.2 i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc_le i) (Nat.cast_nonneg _)
        _ = C₀ * (SL.2.length : ℝ) := by rw [← Finset.mul_sum, ← Nat.cast_sum, sum_epochItemCount]
        _ ≤ C₀ * (epochLength SL.2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀_nn
            rw [epochLength_def]; push_cast; linarith
    have hsum2 : 0 ≤ ∑ i : Fin N, c i * (model.v i * x i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 i) (mul_nonneg (model.v_pos i).le (hx01 i).1)
    have hsum2_le : ∑ i : Fin N, c i * (model.v i * x i) ≤ C₀ * (1 + B₀ * (K : ℝ)) := by
      calc ∑ i : Fin N, c i * (model.v i * x i)
          ≤ ∑ i : Fin N, (C₀ * B₀) * x i := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hc_le i) (hB₀ i) (model.v_pos i).le hC₀_nn) (hx01 i).1
        _ = C₀ * B₀ * ∑ i : Fin N, x i := by rw [← Finset.mul_sum]
        _ ≤ C₀ * B₀ * (K : ℝ) := mul_le_mul_of_nonneg_left hxK (by positivity)
        _ ≤ C₀ * (1 + B₀ * (K : ℝ)) := by nlinarith
    set A := ∑ i : Fin N, c i * (epochItemCount SL.2 i : ℝ)
    set B := ∑ i : Fin N, c i * (model.v i * x i)
    have hsub : ∑ i : Fin N, c i * epochDelta model x SL i = A - B := by
      simp only [A, B, epochDelta_def, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    have h4 : (A - B) ^ 4 ≤ 8 * A ^ 4 + 8 * B ^ 4 := by
      have hnn : 0 ≤ (A + B) ^ 2 * ((A - B) ^ 2 + 2 * (A ^ 2 + B ^ 2)) := by positivity
      nlinarith [sq_nonneg A, sq_nonneg B]
    have hA4 : A ^ 4 ≤ C₀ ^ 4 * (epochLength SL.2 : ℝ) ^ 4 := by
      simpa [mul_pow] using pow_le_pow_left₀ hsum1 hsum1_le 4
    have hB4 : B ^ 4 ≤ C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 := by
      simpa [mul_pow] using pow_le_pow_left₀ hsum2 hsum2_le 4
    linarith
  have hsumL : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (∑ i : Fin N, c i * epochDelta model x SL i) ^ 4) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
      (fun SL ↦ mul_le_mul_of_nonneg_left (hpoint SL) ENNReal.toReal_nonneg) ?_
    have hm4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochLength SL.2 : ℝ) ^ 4) :=
      summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
        rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 SL.2.length, one_mul]
    have hc4 : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal) :=
      ENNReal.summable_toReal (by rw [(sampleEpochPMF model K x hx01 hxK).tsum_coe]; simp)
    exact ((hm4.mul_left (8 * C₀ ^ 4)).add
      (hc4.mul_right (8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4))).congr fun _ ↦ by ring
  have hm4_sum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (epochLength SL.2 : ℝ) ^ 4) :=
    summable_sampleEpochPMF_mul_of_le_pow model K x hx01 hxK 1 4 zero_le_one fun SL ↦ by
      rw [abs_of_nonneg (by positivity), epochLength_def, Nat.add_comm 1 SL.2.length, one_mul]
  have hc4_sum : Summable (fun SL ↦ ((sampleEpochPMF model K x hx01 hxK) SL).toReal) :=
    ENNReal.summable_toReal (by rw [(sampleEpochPMF model K x hx01 hxK).tsum_coe]; simp)
  have hle_tsum := Summable.tsum_le_tsum
    (fun SL ↦ mul_le_mul_of_nonneg_left (hpoint SL) ENNReal.toReal_nonneg) hsumL
    (((hm4_sum.mul_left (8 * C₀ ^ 4)).add
      (hc4_sum.mul_right (8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4))).congr fun _ ↦ by ring)
  have hrhs : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
      (8 * C₀ ^ 4 * (epochLength SL.2 : ℝ) ^ 4 + 8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4)) =
      8 * C₀ ^ 4 * (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (epochLength SL.2 : ℝ) ^ 4) + 8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4 := by
    simp_rw [show ∀ SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
        (8 * C₀ ^ 4 * (epochLength SL.2 : ℝ) ^ 4 + 8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4) =
        (8 * C₀ ^ 4) * (((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          (epochLength SL.2 : ℝ) ^ 4) +
        ((sampleEpochPMF model K x hx01 hxK) SL).toReal *
          (8 * C₀ ^ 4 * (1 + B₀ * (K : ℝ)) ^ 4) from fun _ ↦ by ring]
    rw [Summable.tsum_add (hm4_sum.mul_left _) (hc4_sum.mul_right _), tsum_mul_left,
      tsum_mul_right]
    have htot : (∑' SL, ((sampleEpochPMF model K x hx01 hxK) SL).toReal) = 1 := by
      have h := ENNReal.tsum_toReal_eq
        (fun SL ↦ (sampleEpochPMF model K x hx01 hxK).apply_ne_top SL)
      simpa [(sampleEpochPMF model K x hx01 hxK).tsum_coe] using h.symm
    rw [htot, one_mul]
  have hm4_le := sampleEpochPMF_expect_epochLength_pow_four_le model K x hx01 hxK hB₀_nn hB₀
  have hC4 : 0 ≤ C₀ ^ 4 := by positivity
  nlinarith

end SampleEpochAndLemma5

end

end Papers.arxiv_2407_05564
