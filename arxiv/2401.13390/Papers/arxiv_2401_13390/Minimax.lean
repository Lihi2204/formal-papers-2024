module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kiefer, Richard Mayr, Mahsa
   Shirmohammadi, Patrick Totzke, "Memoryless Strategies in Stochastic Reachability Games",
   arXiv:2401.13390 (v1), https://arxiv.org/abs/2401.13390v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Sion
public import Papers.arxiv_2401_13390.Defs

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Bilinear Minimax, Maximin Attainment, and Finite-Support Approximation on PMFs

Sion-von Neumann minimax equality, vertex reductions, compact attainment, and finite-support
approximation for bounded bilinear payoffs over probability mass functions `PMF A × PMF B` when
at least one of the action sets `A` or `B` is finite:

- `mixedPayoff`: bilinear expectation $\langle \alpha, \langle \beta, K \rangle \rangle$ over
  `PMF A × PMF B`, symmetry `mixedPayoff_swap`, and pure-action reductions
  `sInf_mixedPayoff_eq_sInf_pure`, `sSup_mixedPayoff_eq_sSup_pure`.
- `sSup_sInf_mixedPayoff_eq_sInf_sSup`: bilinear Sion minimax equality on `PMF A × PMF B` under
  `Finite A ∨ Finite B`, proved via `Sion.minimax`, `Convexity.StdSimplex`, and `lp (fun _ ↦ ℝ) 1`.
- `exists_isMax_sInf_mixedPayoff_of_finite_left` and
  `exists_isMin_sSup_mixedPayoff_of_finite_right`: attainment of the maximin (resp. minimax)
  mixed action by upper (resp. lower) semicontinuity on compact `Convexity.StdSimplex`.
- `exists_finite_support_pmf_approx`: uniform approximation of any `PMF A` by a finitely supported
  distribution on bounded payoffs.

## Main declarations

- `Papers.arxiv_2401_13390.mixedPayoff`
- `Papers.arxiv_2401_13390.sInf_mixedPayoff_eq_sInf_pure`
- `Papers.arxiv_2401_13390.sSup_mixedPayoff_eq_sSup_pure`
- `Papers.arxiv_2401_13390.sSup_sInf_mixedPayoff_eq_sInf_sSup`
- `Papers.arxiv_2401_13390.exists_isMax_sInf_mixedPayoff_of_finite_left`
- `Papers.arxiv_2401_13390.exists_isMin_sSup_mixedPayoff_of_finite_right`
- `Papers.arxiv_2401_13390.exists_finite_support_pmf_approx`

## Source correspondence

Supports Section 2 (`\eqref{eq:value}`), Section 4 (`proposition:safety-memoryless`), Section 5
(`lemma:v_infty-fixed`, `proposition:reach-eps`), and Section 6 (`theorem:main`) of
`esparza.tex` (`arXiv:2401.13390v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal Convexity

section BilinearPayoff

variable {A B : Type*}

/-- Bilinear payoff $\sum_{a \in A} \alpha(a) \sum_{b \in B} \beta(b) K(a, b)$ over mixed
actions $\alpha : \mathrm{PMF}\,A$ and $\beta : \mathrm{PMF}\,B$. -/
noncomputable def mixedPayoff (K : A → B → ℝ) (α : PMF A) (β : PMF B) : ℝ :=
  expect α (fun a ↦ expect β (fun b ↦ K a b))

lemma mixedPayoff_def (K : A → B → ℝ) (α : PMF A) (β : PMF B) :
    mixedPayoff K α β = expect α (fun a ↦ expect β (fun b ↦ K a b)) :=
  rfl

@[simp]
lemma mixedPayoff_pure_left (K : A → B → ℝ) (a : A) (β : PMF B) :
    mixedPayoff K (PMF.pure a) β = expect β (fun b ↦ K a b) := by
  simp [mixedPayoff]

lemma mixedPayoff_pure_pure (K : A → B → ℝ) (a : A) (b : B) :
    mixedPayoff K (PMF.pure a) (PMF.pure b) = K a b := by
  simp [mixedPayoff]

lemma abs_mixedPayoff_le (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (α : PMF A) (β : PMF B) : |mixedPayoff K α β| ≤ C := by
  refine abs_expect_le α fun a ↦ ?_
  exact abs_expect_le β (hK a)

lemma mixedPayoff_swap (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (α : PMF A) (β : PMF B) :
    mixedPayoff K α β = expect β (fun b ↦ expect α (fun a ↦ K a b)) := by
  obtain ⟨a₀, _⟩ := α.support_nonempty
  obtain ⟨b₀, _⟩ := β.support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hK a₀ b₀)
  have hprod : Summable fun p : A × B ↦ (α p.1).toReal * (β p.2).toReal * K p.1 p.2 := by
    refine Summable.of_norm_bounded (g := fun p : A × B ↦ (α p.1).toReal * (β p.2).toReal * C)
      ?_ ?_
    · have hrow : ∀ a : A, Summable (fun b : B ↦ (α a).toReal * (β b).toReal * C) := by
        intro a
        simp_rw [mul_assoc]
        exact ((summable_toReal_pmf β).mul_right C).mul_left _
      have hsum_rows : Summable (fun a : A ↦ ∑' b : B, (α a).toReal * (β b).toReal * C) := by
        have hcalc : (fun a : A ↦ ∑' b : B, (α a).toReal * (β b).toReal * C) =
            fun a ↦ (α a).toReal * C := by
          ext a
          simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right, tsum_toReal_pmf, one_mul]
        rw [hcalc]
        exact (summable_toReal_pmf α).mul_right C
      exact summable_prod_of_nonneg (fun p ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) hC) |>.mpr ⟨hrow, hsum_rows⟩
    · intro ⟨a, b⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hK a b)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hprod_swap : Summable fun q : B × A ↦ (α q.2).toReal * (β q.1).toReal * K q.2 q.1 :=
    (Equiv.prodComm B A).summable_iff.mpr hprod
  have hcomm : ∑' a : A, ∑' b : B, (α a).toReal * (β b).toReal * K a b =
      ∑' b : B, ∑' a : A, (α a).toReal * (β b).toReal * K a b := by
    rw [← hprod.tsum_prod' fun a ↦ hprod.comp_injective (Prod.mk_right_injective a),
      ← hprod_swap.tsum_prod' fun b ↦ hprod_swap.comp_injective (Prod.mk_right_injective b)]
    exact ((Equiv.prodComm B A).tsum_eq fun p : A × B ↦
      (α p.1).toReal * (β p.2).toReal * K p.1 p.2).symm
  rw [mixedPayoff_def, expect_def α, expect_def β]
  simp_rw [expect_def β, expect_def α, ← tsum_mul_left, ← mul_assoc]
  rw [hcomm]
  refine tsum_congr fun b ↦ tsum_congr fun a ↦ by ring

lemma mixedPayoff_pure_right (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (α : PMF A) (b : B) :
    mixedPayoff K α (PMF.pure b) = expect α (fun a ↦ K a b) := by
  rw [mixedPayoff_swap K hK, expect_pure]

lemma mixedPayoff_neg (K : A → B → ℝ) (α : PMF A) (β : PMF B) :
    mixedPayoff (fun a b ↦ -K a b) α β = -mixedPayoff K α β := by
  simp only [mixedPayoff, expect_def, mul_neg, tsum_neg]

lemma mixedPayoff_flip_neg (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (α : PMF A) (β : PMF B) :
    mixedPayoff (fun b a ↦ -K a b) β α = -mixedPayoff K α β := by
  rw [mixedPayoff_swap (fun b a ↦ -K a b) (fun b a ↦ by simpa using hK a b)]
  exact mixedPayoff_neg K α β

lemma expect_mixedTrans_eq_mixedPayoff {S : Type*} (G : ConcurrentGame S) (s : S)
    (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s)) {v : S → ℝ} {C : ℝ} (hv : ∀ t, |v t| ≤ C) :
    expect (G.mixedTrans s α β) v = mixedPayoff (fun a b ↦ expect (G.trans s a b) v) α β :=
  G.expect_mixedTrans_eq s α β hv

end BilinearPayoff

section VertexReductions

variable {A B : Type*} [Nonempty A] [Nonempty B]

omit [Nonempty A] [Nonempty B] in
lemma bddBelow_mixedPayoff (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) (α : PMF A) :
    BddBelow (Set.range fun β : PMF B ↦ mixedPayoff K α β) := by
  refine ⟨-C, ?_⟩
  rintro _ ⟨β, rfl⟩
  exact (abs_le.mp (abs_mixedPayoff_le K hK α β)).1

omit [Nonempty A] [Nonempty B] in
lemma bddAbove_mixedPayoff (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) (β : PMF B) :
    BddAbove (Set.range fun α : PMF A ↦ mixedPayoff K α β) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨α, rfl⟩
  exact (abs_le.mp (abs_mixedPayoff_le K hK α β)).2

omit [Nonempty A] in
lemma bddAbove_sInf_mixedPayoff (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    BddAbove (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨α, rfl⟩
  exact (csInf_le (bddBelow_mixedPayoff K hK α) ⟨PMF.pure (Classical.arbitrary B), rfl⟩).trans
    (abs_le.mp (abs_mixedPayoff_le K hK α _)).2

omit [Nonempty B] in
lemma bddBelow_sSup_mixedPayoff (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    BddBelow (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
  refine ⟨-C, ?_⟩
  rintro _ ⟨β, rfl⟩
  exact (abs_le.mp (abs_mixedPayoff_le K hK (PMF.pure (Classical.arbitrary A)) β)).1.trans
    (le_csSup (bddAbove_mixedPayoff K hK β) ⟨PMF.pure (Classical.arbitrary A), rfl⟩)

omit [Nonempty A] in
/-- For any mixed strategy $\alpha$ of Max, minimizing over mixed Min strategies $\beta$ coincides
with minimizing over pure Min actions $b \in B$. -/
theorem sInf_mixedPayoff_eq_sInf_pure (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (α : PMF A) :
    sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β) =
      sInf (Set.range fun b : B ↦ mixedPayoff K α (PMF.pure b)) := by
  have hbdd_pure : BddBelow (Set.range fun b : B ↦ mixedPayoff K α (PMF.pure b)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (abs_le.mp (abs_mixedPayoff_le K hK α (PMF.pure b))).1
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨b, rfl⟩
    exact csInf_le (bddBelow_mixedPayoff K hK α) ⟨PMF.pure b, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [mixedPayoff_swap K hK]
    have hle : ∀ b : B, sInf (Set.range fun b' : B ↦ mixedPayoff K α (PMF.pure b')) ≤
        expect α (fun a ↦ K a b) := by
      intro b
      rw [← mixedPayoff_pure_right K hK α b]
      exact csInf_le hbdd_pure ⟨b, rfl⟩
    calc
      sInf (Set.range fun b' : B ↦ mixedPayoff K α (PMF.pure b')) =
          expect β (fun _ ↦ sInf (Set.range fun b' : B ↦ mixedPayoff K α (PMF.pure b'))) :=
        (expect_const β _).symm
      _ ≤ expect β (fun b ↦ expect α (fun a ↦ K a b)) := by
        refine expect_le_of_le β (C := C) ?_ ?_ hle
        · intro _
          exact abs_le.mpr
            ⟨le_csInf (Set.range_nonempty _) (fun _ ⟨b, hb⟩ ↦
              hb ▸ (abs_le.mp (abs_mixedPayoff_le K hK α (PMF.pure b))).1),
            (csInf_le hbdd_pure ⟨Classical.arbitrary B, rfl⟩).trans
              (abs_le.mp (abs_mixedPayoff_le K hK α (PMF.pure _))).2⟩
        · intro b
          exact abs_expect_le α fun a ↦ hK a b

omit [Nonempty B] in
/-- For any mixed strategy $\beta$ of Min, maximizing over mixed Max strategies $\alpha$ coincides
with maximizing over pure Max actions $a \in A$. -/
theorem sSup_mixedPayoff_eq_sSup_pure (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (β : PMF B) :
    sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β) =
      sSup (Set.range fun a : A ↦ mixedPayoff K (PMF.pure a) β) := by
  have hbdd_pure : BddAbove (Set.range fun a : A ↦ mixedPayoff K (PMF.pure a) β) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (abs_le.mp (abs_mixedPayoff_le K hK (PMF.pure a) β)).2
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    have hle : ∀ a : A, expect β (fun b ↦ K a b) ≤
        sSup (Set.range fun a' : A ↦ mixedPayoff K (PMF.pure a') β) := by
      intro a
      rw [← mixedPayoff_pure_left K a β]
      exact le_csSup hbdd_pure ⟨a, rfl⟩
    calc
      mixedPayoff K α β = expect α (fun a ↦ expect β (fun b ↦ K a b)) := rfl
      _ ≤ expect α (fun _ ↦ sSup (Set.range fun a' : A ↦ mixedPayoff K (PMF.pure a') β)) := by
        refine expect_le_of_le α (C := C) ?_ ?_ hle
        · intro a
          exact abs_expect_le β (hK a)
        · intro _
          exact abs_le.mpr
            ⟨(abs_le.mp (abs_mixedPayoff_le K hK (PMF.pure (Classical.arbitrary A)) β)).1.trans
              (le_csSup hbdd_pure ⟨Classical.arbitrary A, rfl⟩),
            csSup_le (Set.range_nonempty _) (fun _ ⟨a, ha⟩ ↦
              ha ▸ (abs_le.mp (abs_mixedPayoff_le K hK (PMF.pure a) β)).2)⟩
      _ = sSup (Set.range fun a' : A ↦ mixedPayoff K (PMF.pure a') β) := expect_const α _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    exact le_csSup (bddAbove_mixedPayoff K hK β) ⟨PMF.pure a, rfl⟩

/-- Weak minimax inequality $\sup_\alpha \inf_\beta \le \inf_\beta \sup_\alpha$. -/
theorem sSup_sInf_mixedPayoff_le_sInf_sSup (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) ≤
      sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨α, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨β, rfl⟩
  exact (csInf_le (bddBelow_mixedPayoff K hK α) ⟨β, rfl⟩).trans
    (le_csSup (bddAbove_mixedPayoff K hK β) ⟨α, rfl⟩)

end VertexReductions

section SionMinimax

private noncomputable def pmfToLp {A : Type*} (α : PMF A) : lp (fun _ : A ↦ ℝ) 1 :=
  ⟨fun a ↦ (α a).toReal, memℓp_gen <| by
    simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using summable_toReal_pmf α⟩

private lemma pmfToLp_apply {A : Type*} (α : PMF A) (a : A) : pmfToLp α a = (α a).toReal :=
  rfl

private def lpSimplex (A : Type*) : Set (lp (fun _ : A ↦ ℝ) 1) :=
  { f | (∀ a, 0 ≤ f a) ∧ ∑' a, f a = 1 }

private lemma pmfToLp_mem_lpSimplex {A : Type*} (α : PMF A) : pmfToLp α ∈ lpSimplex A :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, tsum_toReal_pmf α⟩

private noncomputable def lpSimplexToPMF {A : Type*} {f : lp (fun _ : A ↦ ℝ) 1}
    (hf : f ∈ lpSimplex A) : PMF A :=
  ⟨fun a ↦ (Real.toNNReal (f a) : ℝ≥0∞), by
    have hnn : HasSum (fun a ↦ Real.toNNReal (f a)) 1 := by
      rw [← NNReal.hasSum_coe]
      have heq : (fun a ↦ (Real.toNNReal (f a) : ℝ)) = fun a ↦ f a :=
        funext fun a ↦ Real.coe_toNNReal (f a) (hf.1 a)
      rw [heq]
      convert (Memℓp.summable_of_one (lp.memℓp f)).hasSum
      exact hf.2.symm
    exact ENNReal.hasSum_coe.mpr hnn⟩

private lemma lpSimplexToPMF_apply {A : Type*} {f : lp (fun _ : A ↦ ℝ) 1}
    (hf : f ∈ lpSimplex A) (a : A) :
    (lpSimplexToPMF hf a).toReal = f a := by
  change ((Real.toNNReal (f a) : ℝ≥0∞)).toReal = f a
  rw [ENNReal.coe_toReal]
  exact Real.coe_toNNReal (f a) (hf.1 a)

private lemma convex_lpSimplex (A : Type*) : Convex ℝ (lpSimplex A) := by
  rintro f ⟨hf₀, hf₁⟩ g ⟨hg₀, hg₁⟩ c d hc hd hcd
  refine ⟨fun a ↦ add_nonneg (mul_nonneg hc (hf₀ a)) (mul_nonneg hd (hg₀ a)), ?_⟩
  have hf_sum : Summable (⇑f) := Memℓp.summable_of_one (lp.memℓp f)
  have hg_sum : Summable (⇑g) := Memℓp.summable_of_one (lp.memℓp g)
  change ∑' a : A, (c * f a + d * g a) = 1
  rw [Summable.tsum_add (hf_sum.mul_left c) (hg_sum.mul_left d), tsum_mul_left, tsum_mul_left,
    hf₁, hg₁, mul_one, mul_one, hcd]

private lemma convex_range_stdSimplex_weights (B : Type*) :
    Convex ℝ (Set.range (fun q : Convexity.StdSimplex ℝ B ↦ ⇑q.weights)) := by
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ a b ha hb hab
  refine ⟨⟨a • q₁.weights + b • q₂.weights, fun j ↦ ?_, ?_⟩, rfl⟩
  · exact add_nonneg (mul_nonneg ha (q₁.nonneg j)) (mul_nonneg hb (q₂.nonneg j))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum,
      q₁.total, q₂.total, hab]

private noncomputable def stdSimplexToPMF {B : Type*} [Fintype B]
    (q : Convexity.StdSimplex ℝ B) : PMF B :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (q.weights b)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ q.nonneg b, q.total_of_fintype,
      ENNReal.ofReal_one]

private noncomputable def pmfToStdSimplex {B : Type*} [Fintype B] (β : PMF B) :
    Convexity.StdSimplex ℝ B where
  weights := Finsupp.onFinset Finset.univ (fun b ↦ (β b).toReal) (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := by simp [ENNReal.toReal_nonneg]
  total := by simp

private lemma stdSimplexToPMF_apply {B : Type*} [Fintype B]
    (q : Convexity.StdSimplex ℝ B) (b : B) :
    (stdSimplexToPMF q b).toReal = q.weights b := by
  simp [stdSimplexToPMF, ENNReal.toReal_ofReal (q.nonneg b)]

private noncomputable def lpSimplexPayoff {A B : Type*} [Fintype B]
    (K : A → B → ℝ) (q : B → ℝ) (f : lp (fun _ : A ↦ ℝ) 1) : ℝ :=
  ∑ b : B, q b * ∑' a : A, f a * K a b

private lemma lpSimplexPayoff_eq_mixedPayoff {A B : Type*} [Fintype B]
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C)
    (q : Convexity.StdSimplex ℝ B) {f : lp (fun _ : A ↦ ℝ) 1} (hf : f ∈ lpSimplex A) :
    lpSimplexPayoff K (⇑q.weights) f =
      mixedPayoff K (lpSimplexToPMF hf) (stdSimplexToPMF q) := by
  rw [mixedPayoff_swap K hK]
  simp only [lpSimplexPayoff, expect_def, tsum_fintype, stdSimplexToPMF_apply,
    lpSimplexToPMF_apply]

private noncomputable def lpSimplexPayoffLinearLeft {A B : Type*} [Fintype B]
    (K : A → B → ℝ) (f : lp (fun _ : A ↦ ℝ) 1) : (B → ℝ) →ₗ[ℝ] ℝ where
  toFun q := lpSimplexPayoff K q f
  map_add' q₁ q₂ := by simp [lpSimplexPayoff, add_mul, Finset.sum_add_distrib]
  map_smul' c q := by simp [lpSimplexPayoff, mul_assoc, Finset.mul_sum]

private noncomputable def lpSimplexPayoffLinearRight {A B : Type*} [Fintype B]
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) (q : B → ℝ) :
    lp (fun _ : A ↦ ℝ) 1 →ₗ[ℝ] ℝ where
  toFun f := lpSimplexPayoff K q f
  map_add' f₁ f₂ := by
    have hsum : ∀ (f : lp (fun _ : A ↦ ℝ) 1) (b : B), Summable fun a ↦ f a * K a b := by
      intro f b
      refine ((Memℓp.summable_of_one (lp.memℓp f)).abs.mul_right (max C 0)).of_norm_bounded ?_
      intro a
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hK a b).trans (le_max_left C 0)) (abs_nonneg _)
    simp only [lpSimplexPayoff, lp.coeFn_add, Pi.add_apply, add_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(hsum f₁ b).tsum_add (hsum f₂ b), mul_add]
  map_smul' c f := by
    simp only [lpSimplexPayoff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [tsum_mul_left]
    ring

private lemma continuous_lpSimplexPayoff_left {A B : Type*} [Fintype B]
    (K : A → B → ℝ) (f : lp (fun _ : A ↦ ℝ) 1) :
    Continuous (fun q : B → ℝ ↦ lpSimplexPayoff K q f) := by
  unfold lpSimplexPayoff
  fun_prop

private lemma continuous_lpSimplexPayoff_right {A B : Type*} [Fintype B]
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) (q : B → ℝ) :
    Continuous (fun f : lp (fun _ : A ↦ ℝ) 1 ↦ lpSimplexPayoff K q f) := by
  by_cases hA : IsEmpty A
  · have h0 : (fun f : lp (fun _ : A ↦ ℝ) 1 ↦ lpSimplexPayoff K q f) = fun _ ↦ 0 := by
      ext f
      simp [lpSimplexPayoff]
    rw [h0]
    exact continuous_const
  rw [not_isEmpty_iff] at hA
  by_cases hB : IsEmpty B
  · have h0 : (fun f : lp (fun _ : A ↦ ℝ) 1 ↦ lpSimplexPayoff K q f) = fun _ ↦ 0 := by
      ext f
      simp [lpSimplexPayoff]
    rw [h0]
    exact continuous_const
  rw [not_isEmpty_iff] at hB
  have hC : 0 ≤ C := (abs_nonneg _).trans (hK hA.some hB.some)
  let L : lp (fun _ : A ↦ ℝ) 1 →ₗ[ℝ] ℝ := lpSimplexPayoffLinearRight K hK q
  have hbound : ∀ f : lp (fun _ : A ↦ ℝ) 1, ‖L f‖ ≤ ((∑ b : B, |q b|) * C) * ‖f‖ := by
    intro f
    change |lpSimplexPayoff K q f| ≤ (∑ b : B, |q b|) * C * ‖f‖
    have h1 : ∀ b : B, |∑' a : A, f a * K a b| ≤ C * ‖f‖ := by
      intro b
      have hsum_abs : Summable fun a : A ↦ |f a| * C :=
        (Memℓp.summable_of_one (lp.memℓp f)).abs.mul_right C
      have hsum_mul : Summable fun a : A ↦ f a * K a b := by
        refine hsum_abs.of_norm_bounded fun a ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hK a b) (abs_nonneg _)
      calc
        |∑' a : A, f a * K a b| ≤ ∑' a : A, |f a * K a b| :=
          norm_tsum_le_tsum_norm hsum_mul.norm
        _ ≤ ∑' a : A, |f a| * C :=
          hsum_mul.abs.tsum_le_tsum (fun a ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hK a b) (abs_nonneg _)) hsum_abs
        _ = C * ‖f‖ := by
          rw [tsum_mul_right, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp [Real.norm_eq_abs, mul_comm]
    calc
      |lpSimplexPayoff K q f| ≤ ∑ b : B, |q b * ∑' a : A, f a * K a b| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : B, |q b| * |∑' a : A, f a * K a b| := by
        simp_rw [abs_mul]
      _ ≤ ∑ b : B, |q b| * (C * ‖f‖) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h1 b) (abs_nonneg _)
      _ = (∑ b : B, |q b|) * C * ‖f‖ := by
        rw [← Finset.sum_mul, mul_assoc]
  exact (L.mkContinuous ((∑ b : B, |q b|) * C) hbound).continuous

private lemma minimax_fintype_right {A B : Type*} [Nonempty A] [Nonempty B] [Finite B]
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) =
      sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
  let _ := Fintype.ofFinite B
  let X : Set (B → ℝ) := Set.range (fun q : Convexity.StdSimplex ℝ B ↦ ⇑q.weights)
  let Y : Set (lp (fun _ : A ↦ ℝ) 1) := lpSimplex A
  have ne_X : X.Nonempty := ⟨_, ⟨Convexity.StdSimplex.single (Classical.arbitrary B), rfl⟩⟩
  have cX : Convex ℝ X := convex_range_stdSimplex_weights B
  have kX : IsCompact X :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ B).continuous
  have cY : Convex ℝ Y := convex_lpSimplex A
  have hfy : ∀ f ∈ Y, LowerSemicontinuousOn (fun q ↦ lpSimplexPayoff K q f) X := fun f _ ↦
    (continuous_lpSimplexPayoff_left K f).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ f ∈ Y, QuasiconvexOn ℝ X (fun q ↦ lpSimplexPayoff K q f) := fun f _ ↦
    ((lpSimplexPayoffLinearLeft K f).convexOn cX).quasiconvexOn
  have hfx : ∀ q ∈ X, UpperSemicontinuousOn (fun f ↦ lpSimplexPayoff K q f) Y := fun q _ ↦
    (continuous_lpSimplexPayoff_right K hK q).continuousOn.upperSemicontinuousOn
  have hfx' : ∀ q ∈ X, QuasiconcaveOn ℝ Y (fun f ↦ lpSimplexPayoff K q f) := fun q _ ↦
    ((lpSimplexPayoffLinearRight K hK q).concaveOn cY).quasiconcaveOn
  let sup_f : (B → ℝ) → ℝ := fun q ↦ sSup ((fun f ↦ lpSimplexPayoff K q f) '' Y)
  let inf_q : lp (fun _ : A ↦ ℝ) 1 → ℝ := fun f ↦ sInf ((fun q ↦ lpSimplexPayoff K q f) '' X)
  have hq_img : ∀ q : Convexity.StdSimplex ℝ B,
      (fun f ↦ lpSimplexPayoff K (⇑q.weights) f) '' Y =
        Set.range (fun α : PMF A ↦ mixedPayoff K α (stdSimplexToPMF q)) := by
    intro q
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨lpSimplexToPMF hf, (lpSimplexPayoff_eq_mixedPayoff K hK q hf).symm⟩
    · rintro ⟨α, rfl⟩
      refine ⟨pmfToLp α, pmfToLp_mem_lpSimplex α, ?_⟩
      dsimp only
      rw [lpSimplexPayoff_eq_mixedPayoff K hK q (pmfToLp_mem_lpSimplex α)]
      congr 1
      ext a
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (α.apply_ne_top a)]
      exact lpSimplexToPMF_apply (pmfToLp_mem_lpSimplex α) a
  have hf_img : ∀ {f : lp (fun _ : A ↦ ℝ) 1} (hf : f ∈ Y),
      (fun q ↦ lpSimplexPayoff K q f) '' X =
        Set.range (fun β : PMF B ↦ mixedPayoff K (lpSimplexToPMF hf) β) := by
    intro f hf
    ext r
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨stdSimplexToPMF q, (lpSimplexPayoff_eq_mixedPayoff K hK q hf).symm⟩
    · rintro ⟨β, rfl⟩
      refine ⟨⇑(pmfToStdSimplex β).weights, ⟨pmfToStdSimplex β, rfl⟩, ?_⟩
      dsimp only
      rw [lpSimplexPayoff_eq_mixedPayoff K hK (pmfToStdSimplex β) hf]
      congr 1
      ext b
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ b) (β.apply_ne_top b)]
      exact stdSimplexToPMF_apply (pmfToStdSimplex β) b
  have hsup_lub : ∀ q ∈ X, IsLUB {lpSimplexPayoff K q f | f ∈ Y} (sup_f q) := by
    rintro _ ⟨q, rfl⟩
    have hset : {lpSimplexPayoff K (⇑q.weights) f | f ∈ Y} =
        Set.range (fun α : PMF A ↦ mixedPayoff K α (stdSimplexToPMF q)) := by
      simpa [Set.image] using hq_img q
    have hval : sup_f (⇑q.weights) =
        sSup (Set.range (fun α : PMF A ↦ mixedPayoff K α (stdSimplexToPMF q))) := by
      change sSup ((fun f ↦ lpSimplexPayoff K (⇑q.weights) f) '' Y) = _
      rw [hq_img q]
    rw [hset, hval]
    exact isLUB_csSup (Set.range_nonempty _) (bddAbove_mixedPayoff K hK (stdSimplexToPMF q))
  have hinf_glb : ∀ f ∈ Y, IsGLB {lpSimplexPayoff K q f | q ∈ X} (inf_q f) := by
    intro f hf
    have hset : {lpSimplexPayoff K q f | q ∈ X} =
        Set.range (fun β : PMF B ↦ mixedPayoff K (lpSimplexToPMF hf) β) := by
      simpa [Set.image] using hf_img hf
    have hval : inf_q f =
        sInf (Set.range (fun β : PMF B ↦ mixedPayoff K (lpSimplexToPMF hf) β)) := by
      change sInf ((fun q ↦ lpSimplexPayoff K q f) '' X) = _
      rw [hf_img hf]
    rw [hset, hval]
    exact isGLB_csInf (Set.range_nonempty _) (bddBelow_mixedPayoff K hK (lpSimplexToPMF hf))
  have hinf_sup_eq :
      {sup_f q | q ∈ X} =
        Set.range (fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
    ext r
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨stdSimplexToPMF q, ?_⟩
      dsimp only
      rw [eq_comm]
      change sSup ((fun f ↦ lpSimplexPayoff K (⇑q.weights) f) '' Y) = _
      rw [hq_img q]
    · rintro ⟨β, rfl⟩
      refine ⟨⇑(pmfToStdSimplex β).weights, ⟨pmfToStdSimplex β, rfl⟩, ?_⟩
      dsimp only
      change sSup ((fun f ↦ lpSimplexPayoff K (⇑(pmfToStdSimplex β).weights) f) '' Y) = _
      rw [hq_img (pmfToStdSimplex β)]
      have hβ_eq : stdSimplexToPMF (pmfToStdSimplex β) = β := by
        ext b
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ b) (β.apply_ne_top b)]
        exact stdSimplexToPMF_apply (pmfToStdSimplex β) b
      rw [hβ_eq]
  have hsup_inf_eq :
      {inf_q f | f ∈ Y} =
        Set.range (fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨lpSimplexToPMF hf, ?_⟩
      dsimp only
      rw [eq_comm]
      change sInf ((fun q ↦ lpSimplexPayoff K q f) '' X) = _
      rw [hf_img hf]
    · rintro ⟨α, rfl⟩
      refine ⟨pmfToLp α, pmfToLp_mem_lpSimplex α, ?_⟩
      dsimp only
      change sInf ((fun q ↦ lpSimplexPayoff K q (pmfToLp α)) '' X) = _
      rw [hf_img (pmfToLp_mem_lpSimplex α)]
      have hα_eq : lpSimplexToPMF (pmfToLp_mem_lpSimplex α) = α := by
        ext a
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (α.apply_ne_top a)]
        exact lpSimplexToPMF_apply (pmfToLp_mem_lpSimplex α) a
      rw [hα_eq]
  have hinf_sup_glb :
      IsGLB {sup_f q | q ∈ X}
        (sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β))) := by
    rw [hinf_sup_eq]
    exact isGLB_csInf (Set.range_nonempty _) (bddBelow_sSup_mixedPayoff K hK)
  have hsup_inf_lub :
      IsLUB {inf_q f | f ∈ Y}
        (sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β))) := by
    rw [hsup_inf_eq]
    exact isLUB_csSup (Set.range_nonempty _) (bddAbove_sInf_mixedPayoff K hK)
  exact (Sion.minimax ne_X kX hfy hfy' cY hfx hfx' cX sup_f hsup_lub _ hinf_sup_glb inf_q
    hinf_glb _ hsup_inf_lub).symm

/-- **Sion-von Neumann bilinear minimax theorem on PMFs** when Min's action set is finite. -/
theorem sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_right {A B : Type*}
    [Nonempty A] [Nonempty B] [Finite B] (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) =
      sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) :=
  minimax_fintype_right K hK

private lemma sInf_range_neg {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : BddAbove (Set.range f)) :
    sInf (Set.range fun i ↦ -f i) = -sSup (Set.range f) := by
  have hbdd : BddBelow (Set.range fun i ↦ -f i) := by
    rcases hf with ⟨M, hM⟩
    refine ⟨-M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact neg_le_neg (hM ⟨i, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    rw [le_neg]
    exact csInf_le hbdd ⟨i, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact neg_le_neg (le_csSup hf ⟨i, rfl⟩)

private lemma sSup_range_neg {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : BddBelow (Set.range f)) :
    sSup (Set.range fun i ↦ -f i) = -sInf (Set.range f) := by
  have hbdd : BddAbove (Set.range fun i ↦ -f i) := by
    rcases hf with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact neg_le_neg (hm ⟨i, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact neg_le_neg (csInf_le hf ⟨i, rfl⟩)
  · rw [neg_le]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    rw [neg_le]
    exact le_csSup hbdd ⟨i, rfl⟩

/-- **Sion-von Neumann bilinear minimax theorem on PMFs** when Max's action set is finite. -/
theorem sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_left {A B : Type*}
    [Nonempty A] [Nonempty B] [Finite A] (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) =
      sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
  have hK' : ∀ b a, |-K a b| ≤ C := fun b a ↦ by simpa using hK a b
  have hflip := sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_right (A := B) (B := A)
    (fun b a ↦ -K a b) hK'
  have h1 : sSup (Set.range fun β : PMF B ↦
      sInf (Set.range fun α : PMF A ↦ mixedPayoff (fun b a ↦ -K a b) β α)) =
      -sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
    have hinner : ∀ β : PMF B,
        sInf (Set.range fun α : PMF A ↦ mixedPayoff (fun b a ↦ -K a b) β α) =
          -sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β) := by
      intro β
      simp_rw [mixedPayoff_flip_neg K hK]
      exact sInf_range_neg (fun α ↦ mixedPayoff K α β) (bddAbove_mixedPayoff K hK β)
    simp_rw [hinner]
    exact sSup_range_neg (fun β ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β))
      (bddBelow_sSup_mixedPayoff K hK)
  have h2 : sInf (Set.range fun α : PMF A ↦
      sSup (Set.range fun β : PMF B ↦ mixedPayoff (fun b a ↦ -K a b) β α)) =
      -sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) := by
    have hinner : ∀ α : PMF A,
        sSup (Set.range fun β : PMF B ↦ mixedPayoff (fun b a ↦ -K a b) β α) =
          -sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β) := by
      intro α
      simp_rw [mixedPayoff_flip_neg K hK]
      exact sSup_range_neg (fun β ↦ mixedPayoff K α β) (bddBelow_mixedPayoff K hK α)
    simp_rw [hinner]
    exact sInf_range_neg (fun α ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β))
      (bddAbove_sInf_mixedPayoff K hK)
  rw [h1, h2] at hflip
  linarith

/-- **Sion-von Neumann bilinear minimax theorem on PMFs** under one-sided finiteness
$\mathrm{Finite}\,A \lor \mathrm{Finite}\,B$. -/
theorem sSup_sInf_mixedPayoff_eq_sInf_sSup {A B : Type*} [Nonempty A] [Nonempty B]
    (hfin : Finite A ∨ Finite B) (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    sSup (Set.range fun α : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β)) =
      sInf (Set.range fun β : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β)) := by
  rcases hfin with hA | hB
  · exact sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_left K hK
  · exact sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_right K hK

private lemma upperSemicontinuousOn_sInf_continuous {X : Type*} {B : Type*}
    [TopologicalSpace X] [Nonempty B] (g : B → X → ℝ) (hg_cont : ∀ b, Continuous (g b))
    (hg_bdd : ∀ x, BddBelow (Set.range fun b ↦ g b x)) (S : Set X) :
    UpperSemicontinuousOn (fun x ↦ sInf (Set.range fun b ↦ g b x)) S := by
  rw [upperSemicontinuousOn_iff]
  intro x hx c hc
  have hlt : ∃ b : B, g b x < c := by
    by_contra! hge
    have hle : c ≤ sInf (Set.range fun b ↦ g b x) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨b, rfl⟩; exact hge b)
    exact (not_le.mpr hc) hle
  obtain ⟨b, hbc⟩ := hlt
  have hnhds : ∀ᶠ x' in nhdsWithin x S, g b x' < c :=
    ((hg_cont b).continuousWithinAt (s := S)).eventually (isOpen_gt' c |>.mem_nhds hbc)
  refine hnhds.mono fun x' hx' ↦ ?_
  exact (csInf_le (hg_bdd x') ⟨b, rfl⟩).trans_lt hx'

private lemma attainment_finite_left {A B : Type*} [Nonempty A] [Nonempty B] [Finite A]
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    ∃ α : PMF A,
      sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β) =
        sSup (Set.range fun α' : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α' β)) := by
  let _ := Fintype.ofFinite A
  have hC : 0 ≤ C := (abs_nonneg _).trans (hK (Classical.arbitrary A) (Classical.arbitrary B))
  let X : Set (A → ℝ) := Set.range (fun p : Convexity.StdSimplex ℝ A ↦ ⇑p.weights)
  have ne_X : X.Nonempty := ⟨_, ⟨Convexity.StdSimplex.single (Classical.arbitrary A), rfl⟩⟩
  have kX : IsCompact X :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous
  let g : B → (A → ℝ) → ℝ := fun b p ↦ ∑ a : A, p a * K a b
  have hg_cont : ∀ b, Continuous (g b) := fun b ↦ by
    unfold g
    fun_prop
  have hg_bdd : ∀ p, BddBelow (Set.range fun b ↦ g b p) := fun p ↦ by
    refine ⟨-(∑ a : A, |p a| * C), ?_⟩
    rintro _ ⟨b, rfl⟩
    have h : |g b p| ≤ ∑ a : A, |p a| * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hK a b) (abs_nonneg _))
    exact (abs_le.mp h).1
  have husc : UpperSemicontinuousOn (fun p ↦ sInf (Set.range fun b ↦ g b p)) X :=
    upperSemicontinuousOn_sInf_continuous g hg_cont hg_bdd X
  obtain ⟨p, hpX, hp_max⟩ := husc.exists_isMaxOn ne_X kX
  rcases hpX with ⟨q, rfl⟩
  refine ⟨stdSimplexToPMF q, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_sInf_mixedPayoff K hK) ⟨stdSimplexToPMF q, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α', rfl⟩
    have h_eq : ∀ q' : Convexity.StdSimplex ℝ A,
        sInf (Set.range fun β : PMF B ↦ mixedPayoff K (stdSimplexToPMF q') β) =
          sInf (Set.range fun b : B ↦ g b (⇑q'.weights)) := by
      intro q'
      rw [sInf_mixedPayoff_eq_sInf_pure K hK]
      congr 1
      ext r
      simp only [Set.mem_range]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, by
        simpa [g, mixedPayoff_pure_right K hK, expect_def, tsum_fintype,
          stdSimplexToPMF_apply] using hb⟩,
        fun ⟨b, hb⟩ ↦ ⟨b, by
        simpa [g, mixedPayoff_pure_right K hK, expect_def, tsum_fintype,
          stdSimplexToPMF_apply] using hb⟩⟩
    have hα'_eq : α' = stdSimplexToPMF (pmfToStdSimplex α') := by
      ext a
      rw [← ENNReal.toReal_eq_toReal_iff' (α'.apply_ne_top a) (PMF.apply_ne_top _ a)]
      exact (stdSimplexToPMF_apply (pmfToStdSimplex α') a).symm
    dsimp only
    rw [hα'_eq, h_eq, h_eq]
    exact hp_max ⟨pmfToStdSimplex α', rfl⟩

/-- When Max's action set is finite, the maximin value over `PMF A` is attained by some mixed
action $\alpha \in \mathrm{PMF}\,A$. -/
theorem exists_isMax_sInf_mixedPayoff_of_finite_left {A B : Type*} [Nonempty A] [Nonempty B]
    [Finite A] (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    ∃ α : PMF A,
      sInf (Set.range fun β : PMF B ↦ mixedPayoff K α β) =
        sSup (Set.range fun α' : PMF A ↦ sInf (Set.range fun β : PMF B ↦ mixedPayoff K α' β)) :=
  attainment_finite_left K hK

/-- When Min's action set is finite, the minimax value over `PMF B` is attained by some mixed
action $\beta \in \mathrm{PMF}\,B$. -/
theorem exists_isMin_sSup_mixedPayoff_of_finite_right {A B : Type*} [Nonempty A] [Nonempty B]
    [Finite B] (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) :
    ∃ β : PMF B,
      sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β) =
        sInf (Set.range fun β' : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β')) := by
  have hK' : ∀ b a, |-K a b| ≤ C := fun b a ↦ by simpa using hK a b
  obtain ⟨β, hβ⟩ := exists_isMax_sInf_mixedPayoff_of_finite_left (A := B) (B := A)
    (fun b a ↦ -K a b) hK'
  refine ⟨β, ?_⟩
  have hneg_l : sInf (Set.range fun α : PMF A ↦ mixedPayoff (fun b a ↦ -K a b) β α) =
      -sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β) := by
    simp_rw [mixedPayoff_flip_neg K hK]
    exact sInf_range_neg (fun α ↦ mixedPayoff K α β) (bddAbove_mixedPayoff K hK β)
  have hneg_r : sSup (Set.range fun β' : PMF B ↦
      sInf (Set.range fun α : PMF A ↦ mixedPayoff (fun b a ↦ -K a b) β' α)) =
      -sInf (Set.range fun β' : PMF B ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β')) := by
    have hinner : ∀ β' : PMF B,
        sInf (Set.range fun α : PMF A ↦ mixedPayoff (fun b a ↦ -K a b) β' α) =
          -sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β') := by
      intro β'
      simp_rw [mixedPayoff_flip_neg K hK]
      exact sInf_range_neg (fun α ↦ mixedPayoff K α β') (bddAbove_mixedPayoff K hK β')
    simp_rw [hinner]
    exact sSup_range_neg (fun β' ↦ sSup (Set.range fun α : PMF A ↦ mixedPayoff K α β'))
      (bddBelow_sSup_mixedPayoff K hK)
  rw [hneg_l, hneg_r] at hβ
  linarith

end SionMinimax

section FiniteSupportApprox

/-- Any mixed strategy $\alpha : \mathrm{PMF}\,A$ can be approximated within any $\varepsilon > 0$
uniformly over $\beta : \mathrm{PMF}\,B$ on any bounded payoff $K : A \to B \to \mathbb{R}$ by a
finitely supported distribution $\alpha' : \mathrm{PMF}\,A$. -/
theorem exists_finite_support_pmf_approx {A B : Type*} (α : PMF A)
    (K : A → B → ℝ) {C : ℝ} (hK : ∀ a b, |K a b| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ α' : PMF A, α'.support.Finite ∧
      ∀ β : PMF B, |mixedPayoff K α' β - mixedPayoff K α β| ≤ ε := by
  classical
  have hhas : HasSum (fun a : A ↦ (α a).toReal) 1 := by
    convert (summable_toReal_pmf α).hasSum
    exact (tsum_toReal_pmf α).symm
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hK' : ∀ a b, |K a b| ≤ C' := fun a b ↦ (hK a b).trans (le_max_left C 1)
  set δ : ℝ := min (1 / 2) (ε / (2 * C'))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hmem := hhas.eventually (Metric.ball_mem_nhds 1 hδ)
  obtain ⟨F, hF⟩ := hmem.exists
  rw [Real.dist_eq, abs_lt] at hF
  set S : ℝ := ∑ a ∈ F, (α a).toReal
  have hS_le : S ≤ 1 := by
    rw [← tsum_toReal_pmf α]
    exact (summable_toReal_pmf α).sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hS_pos : 0 < S := by
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hsum_one : ∑ a ∈ F, ENNReal.ofReal ((α a).toReal / S) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg ENNReal.toReal_nonneg hS_pos.le),
      ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one]
  obtain ⟨α', hα'_in, hα'_out, hα'_supp⟩ :
      ∃ α' : PMF A,
        (∀ a ∈ F, (α' a).toReal = (α a).toReal / S) ∧
        (∀ a ∉ F, (α' a).toReal = 0) ∧
        α'.support.Finite := by
    let f : A → ℝ≥0∞ := fun a ↦ if a ∈ F then ENNReal.ofReal ((α a).toReal / S) else 0
    have hf_sum : HasSum f 1 := by
      have hite : ∑ a ∈ F, f a = 1 := by
        rw [Finset.sum_congr rfl (fun a ha ↦ ite_eq_left ha)]
        exact hsum_one
      rw [← hite]
      exact hasSum_sum_of_ne_finset_zero fun a ha ↦ ite_eq_right ha
    refine ⟨⟨f, hf_sum⟩, ?_, ?_, ?_⟩
    · intro a ha
      change (f a).toReal = (α a).toReal / S
      dsimp only [f]
      rw [ite_eq_left ha, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hS_pos.le)]
    · intro a ha
      change (f a).toReal = 0
      dsimp only [f]
      rw [ite_eq_right ha, ENNReal.toReal_zero]
    · refine F.finite_toSet.subset fun a ha ↦ ?_
      change f a ≠ 0 at ha
      by_contra haF
      exact ha (ite_eq_right haF)
  refine ⟨α', hα'_supp, fun β ↦ ?_⟩
  · obtain ⟨b₀, _⟩ := β.support_nonempty
    let g : A → ℝ := fun a ↦ expect β (fun b ↦ K a b)
    have hg : ∀ a, |g a| ≤ C' := fun a ↦ abs_expect_le β (hK' a)
    have hdiff_sum : Summable fun a : A ↦ ((α' a).toReal - (α a).toReal) * g a := by
      have hsub := (summable_expect_of_bdd α' hg).sub (summable_expect_of_bdd α hg)
      have heq : (fun a : A ↦ (α' a).toReal * g a - (α a).toReal * g a) =
          fun a : A ↦ ((α' a).toReal - (α a).toReal) * g a :=
        funext fun a ↦ (sub_mul _ _ _).symm
      rwa [heq] at hsub
    have hdiff_abs : Summable fun a : A ↦ |((α' a).toReal - (α a).toReal) * g a| :=
      hdiff_sum.abs
    have hdiff_norm : Summable fun a : A ↦ ‖((α' a).toReal - (α a).toReal) * g a‖ := by
      simpa only [Real.norm_eq_abs] using hdiff_abs
    have hsum_norm_diff : Summable fun a : A ↦ |(α' a).toReal - (α a).toReal| :=
      ((summable_toReal_pmf α').sub (summable_toReal_pmf α)).abs
    have hdiff_eq : mixedPayoff K α' β - mixedPayoff K α β =
        ∑' a : A, ((α' a).toReal - (α a).toReal) * g a := by
      change expect α' g - expect α g = _
      rw [expect_def α', expect_def α,
        ← (summable_expect_of_bdd α' hg).tsum_sub (summable_expect_of_bdd α hg)]
      refine tsum_congr fun a ↦ ?_
      exact (sub_mul _ _ _).symm
    have h_l1_F : ∑ a ∈ F, |(α' a).toReal - (α a).toReal| = 1 - S := by
      have hge : ∀ a ∈ F, (α a).toReal ≤ (α' a).toReal := by
        intro a ha
        rw [hα'_in a ha]
        exact (le_div_iff₀ hS_pos).mpr (mul_le_of_le_one_right ENNReal.toReal_nonneg hS_le)
      calc
        ∑ a ∈ F, |(α' a).toReal - (α a).toReal|
            = ∑ a ∈ F, ((α' a).toReal - (α a).toReal) :=
          Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (sub_nonneg.mpr (hge a ha))
        _ = (∑ a ∈ F, (α' a).toReal) - S :=
          Finset.sum_sub_distrib (f := fun a ↦ (α' a).toReal) (g := fun a ↦ (α a).toReal)
        _ = 1 - S := by
          congr 1
          calc
            ∑ a ∈ F, (α' a).toReal = ∑ a ∈ F, ((α a).toReal / S) :=
              Finset.sum_congr rfl hα'_in
            _ = S / S := (Finset.sum_div F _ S).symm
            _ = 1 := div_self hS_pos.ne'
    have h_l1 : ∑' a : A, |(α' a).toReal - (α a).toReal| = 2 * (1 - S) := by
      have hsplit := hsum_norm_diff.sum_add_tsum_compl (s := F)
      have hcompl : ∑' x : ↑(F : Set A)ᶜ, |(α' x.1).toReal - (α x.1).toReal| = 1 - S := by
        have hcomp_α : ∑' x : ↑(F : Set A)ᶜ, (α x.1).toReal = 1 - S := by
          have h := (summable_toReal_pmf α).sum_add_tsum_compl (s := F)
          rw [tsum_toReal_pmf] at h
          linarith
        rw [← hcomp_α]
        refine tsum_congr fun ⟨a, ha⟩ ↦ ?_
        have haF : a ∉ F := by simpa using ha
        rw [hα'_out a haF, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [← hsplit, h_l1_F, hcompl]
      ring
    have h1S : 1 - S ≤ δ := by linarith
    have hδ_le : δ ≤ ε / (2 * C') := min_le_right _ _
    have hbound_sum : Summable fun a : A ↦ |(α' a).toReal - (α a).toReal| * C' :=
      hsum_norm_diff.mul_right C'
    have htsum_bound :
        ∑' a : A, |((α' a).toReal - (α a).toReal) * g a| ≤
          ∑' a : A, |(α' a).toReal - (α a).toReal| * C' :=
      Summable.tsum_le_tsum (fun a ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg a) (abs_nonneg _)) hdiff_abs hbound_sum
    have habs_le : |∑' a : A, ((α' a).toReal - (α a).toReal) * g a| ≤
        ∑' a : A, |((α' a).toReal - (α a).toReal) * g a| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_norm
    calc
      |mixedPayoff K α' β - mixedPayoff K α β|
          = |∑' a : A, ((α' a).toReal - (α a).toReal) * g a| := by rw [hdiff_eq]
      _ ≤ ∑' a : A, |((α' a).toReal - (α a).toReal) * g a| := habs_le
      _ ≤ ∑' a : A, |(α' a).toReal - (α a).toReal| * C' := htsum_bound
      _ = (∑' a : A, |(α' a).toReal - (α a).toReal|) * C' := tsum_mul_right
      _ = 2 * (1 - S) * C' := by rw [h_l1]
      _ ≤ 2 * δ * C' := by nlinarith [hC'.le]
      _ ≤ 2 * (ε / (2 * C')) * C' := by nlinarith [hC'.le]
      _ = ε := by
        have h2C : (2 : ℝ) * C' ≠ 0 := mul_ne_zero two_ne_zero hC'.ne'
        rw [mul_comm 2 (ε / (2 * C')), mul_assoc, div_mul_cancel₀ ε h2C]

end FiniteSupportApprox

end Papers.arxiv_2401_13390
