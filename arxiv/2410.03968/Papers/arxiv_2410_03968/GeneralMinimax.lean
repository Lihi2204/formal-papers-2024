module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v3), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_03968.InnerMinimization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# General $f$-Decoding Game KKT Optimality and First-Order Approximation (`arXiv:2410.03968v3`)

This module constructs the explicit Karush-Kuhn-Tucker primal-dual certificates and establishes
closed-form minimax optimality and differentiable first-order approximations for the general
one-step $f$-Decoding Game `(f-ODG)` in *Decoding Game: On Minimax Optimality of Heuristic Text
Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_03968.genDualNu`, `Papers.arxiv_2410_03968.genCase1DualGamma`,
  `Papers.arxiv_2410_03968.genCase1DualLambda`, `Papers.arxiv_2410_03968.genCase2DualGamma`,
  `Papers.arxiv_2410_03968.genCase2DualLambda`,
  `Papers.arxiv_2410_03968.genCase1_kkt_certificate`,
  `Papers.arxiv_2410_03968.genCase2_kkt_certificate`: explicit Karush-Kuhn-Tucker primal-dual
  certificates in both budget regimes.
- `Papers.arxiv_2410_03968.thm_general_form`,
  `Papers.arxiv_2410_03968.thm_general_form_of_strictMonoOn`: closed-form minimax-optimal
  Strategist distribution for `(f-ODG)`.
- `Papers.arxiv_2410_03968.genFirstOrderThresholdSum`,
  `Papers.arxiv_2410_03968.genFirstOrderSupportThreshold`,
  `Papers.arxiv_2410_03968.tendsto_genRegWeight_nhdsGT_zero`,
  `Papers.arxiv_2410_03968.tendsto_mul_genThresholdSum_nhdsGT_zero`,
  `Papers.arxiv_2410_03968.coro_opt_q_gen`,
  `Papers.arxiv_2410_03968.coro_opt_q_gen_of_strictMonoOn`: first-order limits as
  $\epsilon \downarrow 0$ and exact optimality of
  $\tilde q_i \propto f'(\hat p_i)^{-1} \mathbf{1}_{(1 \le i \le \hat I)}$ for the first-order
  $\ell_\infty$-regularized objective.

## Source correspondence

- `theory.tex:82–88`: Theorem 3.7.
- `theory.tex:89–92`: Corollary 3.8 first-order optimal weights and
  cutoff.
- `appendix.tex:77–135, 159–182`: KKT optimality
  analysis and explicit dual variables in Cases 1 and 2.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on non-degenerate difference
quotients `f (pHat.weights 0 - ε) < f (pHat.weights 0)` and positive top derivative
`0 < deriv f (pHat.weights 0)`.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

section KKTCertificatesAndMainTheorem

/-- Optimal scalar Lagrangian multiplier
$\nu^* = \left(\sum_{k \le \hat I} g^-(\hat p_k)^{-1}\right)^{-1}
  \left(\sum_{k \le \hat I} f(\hat p_k)/g^-(\hat p_k) - 1\right)$. -/
noncomputable def genDualNu {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) : ℝ :=
  let hatI := genSupportThreshold f pHat ε
  (∑ k ∈ Finset.univ.filter (· ≤ hatI),
    (f (pHat.weights k) - f (pHat.weights k - ε))⁻¹)⁻¹ *
    ((∑ k ∈ Finset.univ.filter (· ≤ hatI),
      f (pHat.weights k) / (f (pHat.weights k) - f (pHat.weights k - ε))) - 1)

lemma genDualNu_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    genDualNu f pHat ε =
      (∑ k ∈ Finset.univ.filter (· ≤ genSupportThreshold f pHat ε),
        (f (pHat.weights k) - f (pHat.weights k - ε))⁻¹)⁻¹ *
        ((∑ k ∈ Finset.univ.filter (· ≤ genSupportThreshold f pHat ε),
          f (pHat.weights k) / (f (pHat.weights k) - f (pHat.weights k - ε))) - 1) := by
  rfl

/-- Subgradient convex-combination weights $\gamma_{ij}$ for the interior-budget regime
(`0 < ε < pHat.weights (Fin.rev 0)`). -/
noncomputable def genCase1DualGamma {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i j : Fin d) : ℝ :=
  if i ≤ genSupportThreshold f pHat ε ∧ j = Fin.rev 0 then
    (f (pHat.weights i) - genDualNu f pHat ε) /
      (f (pHat.weights i) - f (pHat.weights i - ε))
  else 0

lemma genCase1DualGamma_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) (i j : Fin d) :
    genCase1DualGamma f pHat ε i j =
      if i ≤ genSupportThreshold f pHat ε ∧ j = Fin.rev 0 then
        (f (pHat.weights i) - genDualNu f pHat ε) /
          (f (pHat.weights i) - f (pHat.weights i - ε))
      else 0 := by
  rfl

/-- Nonnegativity dual multipliers $\lambda^*_i$ for the interior-budget regime
(`0 < ε < pHat.weights (Fin.rev 0)`). -/
noncomputable def genCase1DualLambda {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) : ℝ :=
  if genSupportThreshold f pHat ε < i then
    -f (pHat.weights i) -
      (if i = Fin.rev 0 then
        f (pHat.weights (Fin.rev 0) + ε) - f (pHat.weights (Fin.rev 0))
      else 0) + genDualNu f pHat ε
  else 0

lemma genCase1DualLambda_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) (i : Fin d) :
    genCase1DualLambda f pHat ε i =
      if genSupportThreshold f pHat ε < i then
        -f (pHat.weights i) -
          (if i = Fin.rev 0 then
            f (pHat.weights (Fin.rev 0) + ε) - f (pHat.weights (Fin.rev 0))
          else 0) + genDualNu f pHat ε
      else 0 := by
  rfl

/-- Subgradient convex-combination weights $\gamma_i$ for the boundary-budget regime
(`pHat.weights (Fin.rev 0) ≤ ε < pHat.weights 0`). -/
noncomputable def genCase2DualGamma {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) : ℝ :=
  if i ≤ genSupportThreshold f pHat ε then
    (f (pHat.weights i) - genDualNu f pHat ε) /
      (f (pHat.weights i) - f (pHat.weights i - ε))
  else 0

lemma genCase2DualGamma_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) (i : Fin d) :
    genCase2DualGamma f pHat ε i =
      if i ≤ genSupportThreshold f pHat ε then
        (f (pHat.weights i) - genDualNu f pHat ε) /
          (f (pHat.weights i) - f (pHat.weights i - ε))
      else 0 := by
  rfl

/-- Nonnegativity dual multipliers $\lambda^*_i = (\nu^* - f(\hat p_i)) \mathbf{1}_{(i > \hat I)}$
for the boundary-budget regime (`pHat.weights (Fin.rev 0) ≤ ε < pHat.weights 0`). -/
noncomputable def genCase2DualLambda {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) : ℝ :=
  if genSupportThreshold f pHat ε < i then genDualNu f pHat ε - f (pHat.weights i) else 0

lemma genCase2DualLambda_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) (i : Fin d) :
    genCase2DualLambda f pHat ε i =
      if genSupportThreshold f pHat ε < i then genDualNu f pHat ε - f (pHat.weights i) else 0 := by
  rfl

private lemma dual_prefix_bounds {d : ℕ} {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {w : Fin d → ℝ} {hatI : Fin d} {c : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hMono : MonotoneOn f (Set.Ioi 0))
    (hw_pos : ∀ k ≤ hatI, 0 < w k)
    (hSpec : ∑ k ∈ Finset.univ.filter (· < hatI),
      (f (pHat.weights k) - f (pHat.weights hatI)) / w k ≤ c) :
    let J := Finset.univ.filter (· ≤ hatI)
    let Z := ∑ k ∈ J, (w k)⁻¹
    let nu := Z⁻¹ * ((∑ k ∈ J, f (pHat.weights k) / w k) - c)
    0 < Z ∧
      (∀ a : ℝ, (∑ k ∈ J, (f (pHat.weights k) - a) / w k) - c = Z * (nu - a)) ∧
      (∀ i ≤ hatI, nu ≤ f (pHat.weights i)) ∧
      (∀ i : Fin d, hatI < i →
        (∀ I : Fin d, hatI < I → I ≤ i →
          c < ∑ k ∈ Finset.univ.filter (· < I), (f (pHat.weights k) - f (pHat.weights I)) / w k) →
        f (pHat.weights i) < nu) := by
  intro J Z nu
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hZ : 0 < Z := Finset.sum_pos
    (fun k hk ↦ inv_pos.mpr (hw_pos k (Finset.mem_filter.mp hk).2))
    ⟨hatI, Finset.mem_filter.mpr ⟨Finset.mem_univ hatI, le_rfl⟩⟩
  have hId : ∀ a : ℝ, (∑ k ∈ J, (f (pHat.weights k) - a) / w k) - c = Z * (nu - a) := fun a ↦ by
    have hnu : Z * nu = (∑ k ∈ J, f (pHat.weights k) / w k) - c :=
      mul_inv_cancel_left₀ hZ.ne' _
    have hsplit : ∑ k ∈ J, (f (pHat.weights k) - a) / w k =
        (∑ k ∈ J, f (pHat.weights k) / w k) - a * Z := by
      have hrew : ∀ k ∈ J, (f (pHat.weights k) - a) / w k =
          f (pHat.weights k) / w k - a * (w k)⁻¹ := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]; linarith
  refine ⟨hZ, hId, ?_, ?_⟩
  · intro i hi
    have hsplit : ∑ k ∈ J, (f (pHat.weights k) - f (pHat.weights i)) / w k ≤
        ∑ k ∈ Finset.univ.filter (· < i), (f (pHat.weights k) - f (pHat.weights i)) / w k := by
      have hsp := Finset.sum_filter_add_sum_filter_not J (fun k ↦ k < i)
        (fun k ↦ (f (pHat.weights k) - f (pHat.weights i)) / w k)
      have hpart : J.filter (fun k ↦ k < i) = Finset.univ.filter (· < i) := by
        ext k; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le.trans hi, h⟩⟩
      have hnonpos : ∑ k ∈ J.filter (fun k ↦ ¬ k < i),
          (f (pHat.weights k) - f (pHat.weights i)) / w k ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hMono (Set.mem_Ioi.mpr (hOrd'.1 k)) (Set.mem_Ioi.mpr (hOrd'.1 i))
            (hOrd'.2 (not_lt.mp (Finset.mem_filter.mp hk).2))))
          (hw_pos k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).le
      rw [hpart] at hsp; linarith
    have hmono := thresholdSum_mono_general hOrd hMono hi fun k hk ↦ (hw_pos k hk.le).le
    have hprod : Z * (nu - f (pHat.weights i)) ≤ 0 := by linarith [hId (f (pHat.weights i))]
    linarith [nonpos_of_mul_nonpos_right hprod hZ]
  · intro i hi hGt_i
    let hatI_succ : Fin d := ⟨hatI.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hi) i.isLt⟩
    have hsucc_gt : hatI < hatI_succ := by simp [hatI_succ, Fin.lt_def]
    have hsucc_le : hatI_succ ≤ i := by
      simp only [hatI_succ, Fin.le_def]; exact Nat.succ_le_of_lt hi
    have hS_succ := hGt_i hatI_succ hsucc_gt hsucc_le
    have hfilter_eq : Finset.univ.filter (· < hatI_succ) = J := by
      ext k; simp only [J, hatI_succ, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def, Fin.le_def]; omega
    rw [hfilter_eq] at hS_succ
    have hfi_le : f (pHat.weights i) ≤ f (pHat.weights hatI_succ) :=
      hMono (Set.mem_Ioi.mpr (hOrd'.1 i)) (Set.mem_Ioi.mpr (hOrd'.1 hatI_succ))
        (hOrd'.2 hsucc_le)
    have hsum_gt : c < ∑ k ∈ J, (f (pHat.weights k) - f (pHat.weights i)) / w k :=
      hS_succ.trans_le (Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right
        (by linarith) (hw_pos k (Finset.mem_filter.mp hk).2).le)
    have hprod : 0 < Z * (nu - f (pHat.weights i)) := by linarith [hId (f (pHat.weights i))]
    linarith [pos_of_mul_pos_right hprod hZ.le]

/-- Explicit KKT certificate (primal-dual feasibility, subgradient stationarity, and
complementary slackness) for the interior-budget regime (`0 < ε < pHat.weights (Fin.rev 0)`). -/
theorem genCase1_kkt_certificate {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hMono : MonotoneOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hε0_pos : 0 < ε) (hεLast : ε < pHat.weights (Fin.rev 0))
    (hSumLast : 1 ≤ ∑ i ∈ Finset.univ.filter (· < Fin.rev (0 : Fin d)),
      (f (pHat.weights i) - f (pHat.weights (Fin.rev 0) + ε)) /
        (f (pHat.weights i) - f (pHat.weights i - ε)))
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0))
    (hPos : ∀ i ≤ genSupportThreshold f pHat ε, 0 < genRegWeight f pHat ε i) :
    let qStar := prefixNormalizedSimplex (genRegWeight f pHat ε)
      (genSupportThreshold f pHat ε) hPos
    genSupportThreshold f pHat ε < Fin.rev 0 ∧
      (∀ i j : Fin d, 0 ≤ genCase1DualGamma f pHat ε i j) ∧
      (∑ i : Fin d, ∑ j : Fin d, genCase1DualGamma f pHat ε i j = 1) ∧
      (∀ i j : Fin d, genCase1DualGamma f pHat ε i j ≠ 0 →
        i ≠ j ∧ i ≤ genSupportThreshold f pHat ε ∧ j = Fin.rev 0) ∧
      (∀ i : Fin d, 0 ≤ genCase1DualLambda f pHat ε i) ∧
      (∀ i : Fin d, genCase1DualLambda f pHat ε i * qStar.weights i = 0) ∧
      (∀ i : Fin d,
        -f (pHat.weights i) +
          (f (pHat.weights i) - f (pHat.weights i - ε)) *
            (∑ j : Fin d, genCase1DualGamma f pHat ε i j) -
          (f (pHat.weights i + ε) - f (pHat.weights i)) *
            (∑ j : Fin d, genCase1DualGamma f pHat ε j i) -
          genCase1DualLambda f pHat ε i + genDualNu f pHat ε = 0) := by
  intro qStar
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hgt_all : ∀ k : Fin d, ε < pHat.weights k := fun k ↦
    lt_of_lt_of_le hεLast (hOrd'.2 (Fin.le_rev_iff.mpr (Fin.zero_le _)))
  have hε0 : ε < pHat.weights 0 := hgt_all 0
  let hatI := genSupportThreshold f pHat ε
  have hSpec := genSupportThreshold_spec (f := f) hε0
  have hAss : SatisfiesGenObjectiveAss f pHat ε :=
    (satisfiesGenObjectiveAss_def f pHat ε).mpr ⟨hMono, hConc, Or.inr ⟨hε0_pos, hεLast, hSumLast⟩⟩
  have hden_pos : ∀ k : Fin d, 0 < f (pHat.weights k) - f (pHat.weights k - ε) := fun k ↦
    backwardDiff_pos_of_weights_gt_eps hOrd hConc hε0_pos hNondeg (hgt_all k)
  obtain ⟨hZ, hId_nu, hnu_le_J_raw, hnu_gt_N_raw⟩ := dual_prefix_bounds (c := 1)
    (w := fun k ↦ f (pHat.weights k) - f (pHat.weights k - ε)) (hatI := hatI) hOrd hMono
    (fun k _ ↦ hden_pos k) (by simpa only [genThresholdSum_def, hatI] using hSpec.1)
  have hId_nu' : ∀ a : ℝ,
      (∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - a) / (f (pHat.weights k) - f (pHat.weights k - ε))) - 1 =
      (∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - f (pHat.weights k - ε))⁻¹) * (genDualNu f pHat ε - a) := fun a ↦ by
    simpa only [genDualNu_def, hatI] using hId_nu a
  have hnu_le_J : ∀ i ≤ hatI, genDualNu f pHat ε ≤ f (pHat.weights i) := fun i hi ↦ by
    simpa only [genDualNu_def, hatI] using hnu_le_J_raw i hi
  have hnu_gt_N : ∀ i : Fin d, hatI < i → f (pHat.weights i) < genDualNu f pHat ε := fun i hi ↦ by
    have hraw := hnu_gt_N_raw i hi fun I hI _ ↦ by
      simpa only [genThresholdSum_def] using one_lt_genThresholdSum_of_gt hε0 hI (hgt_all I)
    simpa only [genDualNu_def, hatI] using hraw
  have hhatI_lt_last : hatI < Fin.rev 0 := by
    have hlt_f : f (pHat.weights (Fin.rev 0)) < f (pHat.weights (Fin.rev 0) + ε) := by
      have hf0_gt : f (pHat.weights (Fin.rev 0) + ε) < f (pHat.weights 0) := by
        by_contra hge
        have hsum_nonpos : ∑ i ∈ Finset.univ.filter (· < Fin.rev (0 : Fin d)),
            (f (pHat.weights i) - f (pHat.weights (Fin.rev 0) + ε)) /
              (f (pHat.weights i) - f (pHat.weights i - ε)) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ div_nonpos_of_nonpos_of_nonneg (by
            linarith [hMono (Set.mem_Ioi.mpr (hOrd'.1 i)) (Set.mem_Ioi.mpr (hOrd'.1 0))
              (hOrd'.2 (Fin.zero_le i))]) (hden_pos i).le
        linarith
      rcases lt_or_ge (pHat.weights (Fin.rev 0) + ε) (pHat.weights 0) with hx₁_lt | hx₂_le
      · let x₀ := pHat.weights (Fin.rev 0); let x₂ := pHat.weights 0
        have hx₂₀ : 0 < x₂ - x₀ := by dsimp [x₀, x₂]; linarith
        let t : ℝ := ε / (x₂ - x₀)
        have ht0 : 0 < t := div_pos hε0_pos hx₂₀
        have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one hx₂₀]; dsimp [x₀, x₂]; linarith
        have hcomb : (1 - t) • x₀ + t • x₂ = x₀ + ε := by
          simp only [smul_eq_mul, t]; field_simp [hx₂₀.ne']; ring
        have hc := hConc.2 (Set.mem_Ioi.mpr (hOrd'.1 (Fin.rev 0)))
          (Set.mem_Ioi.mpr (hOrd'.1 0)) ht1.le ht0.le (by ring)
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc
        have hfx₀_lt : f x₀ < f x₂ := lt_of_le_of_lt
          (hMono (Set.mem_Ioi.mpr (hOrd'.1 (Fin.rev 0)))
            (Set.mem_Ioi.mpr (add_pos (hOrd'.1 (Fin.rev 0)) hε0_pos)) (by linarith)) hf0_gt
        nlinarith
      · linarith [hMono (Set.mem_Ioi.mpr (hOrd'.1 0))
          (Set.mem_Ioi.mpr (add_pos (hOrd'.1 (Fin.rev 0)) hε0_pos)) hx₂_le]
    have hd : 2 ≤ d := two_le_of_satisfiesGenObjectiveAss hAss
    have h0_mem : (0 : Fin d) ∈ Finset.univ.filter (· < Fin.rev (0 : Fin d)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero,
        Fin.val_rev]; omega
    have hS_last : 1 < genThresholdSum f pHat ε (Fin.rev 0) := by
      rw [genThresholdSum_def]
      have hstrict := Finset.sum_lt_sum (s := Finset.univ.filter (· < Fin.rev (0 : Fin d)))
        (f := fun i ↦ (f (pHat.weights i) - f (pHat.weights (Fin.rev 0) + ε)) /
          (f (pHat.weights i) - f (pHat.weights i - ε)))
        (g := fun i ↦ (f (pHat.weights i) - f (pHat.weights (Fin.rev 0))) /
          (f (pHat.weights i) - f (pHat.weights i - ε)))
        (fun i _ ↦ div_le_div_of_nonneg_right (by linarith) (hden_pos i).le)
        ⟨0, h0_mem, div_lt_div_of_pos_right (by linarith) (hden_pos 0)⟩
      linarith
    exact lt_of_le_of_ne (Fin.le_rev_iff.mpr (Fin.zero_le _)) fun heq ↦
      not_le_of_gt hS_last (heq ▸ hSpec.1)
  have hnu_ge_last : f (pHat.weights (Fin.rev 0) + ε) ≤ genDualNu f pHat ε := by
    let hatI_succ : Fin d := ⟨hatI.val + 1,
      lt_of_le_of_lt (Nat.succ_le_of_lt hhatI_lt_last) (Fin.rev (0 : Fin d)).isLt⟩
    have hfilter_eq : Finset.univ.filter (· < hatI_succ) = Finset.univ.filter (· ≤ hatI) := by
      ext k; simp only [hatI_succ, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def, Fin.le_def]; omega
    have hsum_ge : 1 ≤ ∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - f (pHat.weights (Fin.rev 0) + ε)) /
          (f (pHat.weights k) - f (pHat.weights k - ε)) := by
      rcases le_total (f (pHat.weights (Fin.rev 0) + ε)) (f (pHat.weights hatI_succ)) with
        hle_f | hge_f
      · have hS_succ := one_lt_genThresholdSum_of_gt hε0
          (show hatI < hatI_succ by simp [hatI_succ, Fin.lt_def]) (hgt_all hatI_succ)
        rw [genThresholdSum_def, hfilter_eq] at hS_succ
        exact hS_succ.le.trans (Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_right (by linarith) (hden_pos k).le)
      · have hsp := Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (· < Fin.rev (0 : Fin d))) (fun k ↦ k ≤ hatI)
          (fun k ↦ (f (pHat.weights k) - f (pHat.weights (Fin.rev 0) + ε)) /
            (f (pHat.weights k) - f (pHat.weights k - ε)))
        have hpart : (Finset.univ.filter (· < Fin.rev (0 : Fin d))).filter (fun k ↦ k ≤ hatI) =
            Finset.univ.filter (· ≤ hatI) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hhatI_lt_last, h⟩⟩
        have hnonpos : ∑ k ∈ (Finset.univ.filter (· < Fin.rev (0 : Fin d))).filter
            (fun k ↦ ¬ k ≤ hatI),
            (f (pHat.weights k) - f (pHat.weights (Fin.rev 0) + ε)) /
              (f (pHat.weights k) - f (pHat.weights k - ε)) ≤ 0 :=
          Finset.sum_nonpos fun k hk ↦ by
            have hk_le : hatI_succ ≤ k := by
              simp only [hatI_succ, Fin.le_def]
              exact Nat.succ_le_of_lt (not_le.mp (Finset.mem_filter.mp hk).2)
            have hfk : f (pHat.weights k) ≤ f (pHat.weights hatI_succ) :=
              hMono (Set.mem_Ioi.mpr (hOrd'.1 k)) (Set.mem_Ioi.mpr (hOrd'.1 hatI_succ))
                (hOrd'.2 hk_le)
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden_pos k).le
        rw [hpart] at hsp; linarith
    have hid := hId_nu' (f (pHat.weights (Fin.rev 0) + ε))
    have hmul : 0 ≤ (∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - f (pHat.weights k - ε))⁻¹) *
        (genDualNu f pHat ε - f (pHat.weights (Fin.rev 0) + ε)) := by linarith
    linarith [nonneg_of_mul_nonneg_right hmul hZ]
  have hsum_gamma_col : ∑ j : Fin d, genCase1DualGamma f pHat ε j (Fin.rev 0) = 1 := by
    have hrew : ∀ j : Fin d, genCase1DualGamma f pHat ε j (Fin.rev 0) =
        if j ≤ hatI then (f (pHat.weights j) - genDualNu f pHat ε) /
          (f (pHat.weights j) - f (pHat.weights j - ε)) else 0 := fun j ↦ by
      simp [genCase1DualGamma_def, hatI]
    simp_rw [hrew, ← Finset.sum_filter]
    have hid := hId_nu' (genDualNu f pHat ε); rw [sub_self, mul_zero] at hid; linarith
  refine ⟨hhatI_lt_last, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [genCase1DualGamma_def]; split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (hnu_le_J i h.1)) (hden_pos i).le
    · exact le_rfl
  · rw [Finset.sum_comm]
    have hcol : ∀ j : Fin d, ∑ i : Fin d, genCase1DualGamma f pHat ε i j =
        if j = Fin.rev 0 then 1 else 0 := fun j ↦ by
      by_cases hj : j = Fin.rev 0
      · subst hj; simp only [↓reduceIte]; exact hsum_gamma_col
      · simp [genCase1DualGamma_def, hj]
    simp [hcol]
  · intro i j hne; rw [genCase1DualGamma_def] at hne; split_ifs at hne with h
    · exact ⟨(lt_of_le_of_lt h.1 (h.2 ▸ hhatI_lt_last)).ne, h.1, h.2⟩
    · exact (hne rfl).elim
  · intro i; rw [genCase1DualLambda_def]; split_ifs with hi hlast
    · subst hlast; linarith
    · linarith [hnu_gt_N i hi]
    · exact le_rfl
  · intro i; rw [genCase1DualLambda_def]; by_cases hi : hatI < i
    · dsimp only [qStar]
      rw [prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI hPos hi, mul_zero]
    · simp [hi, hatI]
  · intro i; by_cases hi : i ≤ hatI
    · have hi_ne_last : i ≠ Fin.rev 0 := (lt_of_le_of_lt hi hhatI_lt_last).ne
      have hrow : ∑ j : Fin d, genCase1DualGamma f pHat ε i j =
          (f (pHat.weights i) - genDualNu f pHat ε) /
            (f (pHat.weights i) - f (pHat.weights i - ε)) := by
        have hrew : ∀ j : Fin d, genCase1DualGamma f pHat ε i j =
            if j = Fin.rev 0 then (f (pHat.weights i) - genDualNu f pHat ε) /
              (f (pHat.weights i) - f (pHat.weights i - ε)) else 0 := fun j ↦ by
          simp [genCase1DualGamma_def, hi, hatI]
        simp [hrew]
      have hcol0 : ∑ j : Fin d, genCase1DualGamma f pHat ε j i = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [genCase1DualGamma_def, hi_ne_last]
      have hlam0 : genCase1DualLambda f pHat ε i = 0 := by
        simp [genCase1DualLambda_def, not_lt.mpr hi, hatI]
      rw [hrow, hcol0, hlam0, mul_zero, mul_div_cancel₀ _ (hden_pos i).ne']; ring
    · have hi_gt : hatI < i := not_le.mp hi
      have hrow0 : ∑ j : Fin d, genCase1DualGamma f pHat ε i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [genCase1DualGamma_def, hi, hatI]
      rw [hrow0, mul_zero]; by_cases hlast : i = Fin.rev 0
      · subst hlast; rw [hsum_gamma_col, mul_one, genCase1DualLambda_def]
        simp only [hi_gt, ↓reduceIte, hatI]; ring
      · have hcol0 : ∑ j : Fin d, genCase1DualGamma f pHat ε j i = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [genCase1DualGamma_def, hlast]
        rw [hcol0, mul_zero, genCase1DualLambda_def]
        simp only [hi_gt, hlast, ↓reduceIte, hatI]; ring

/-- Explicit KKT certificate (primal-dual feasibility, subgradient stationarity, and
complementary slackness) on `{i : Fin d | ε < pHat.weights i}` for the boundary-budget regime
(`pHat.weights (Fin.rev 0) ≤ ε < pHat.weights 0`). -/
theorem genCase2_kkt_certificate {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hMono : MonotoneOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hLast : pHat.weights (Fin.rev 0) ≤ ε) (hε0 : ε < pHat.weights 0)
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0))
    (hPos : ∀ i ≤ genSupportThreshold f pHat ε, 0 < genRegWeight f pHat ε i) :
    let qStar := prefixNormalizedSimplex (genRegWeight f pHat ε)
      (genSupportThreshold f pHat ε) hPos
    (∀ j : Fin d, pHat.weights j ≤ ε → qStar.weights j = 0) ∧
      (∀ i : Fin d, 0 ≤ genCase2DualGamma f pHat ε i) ∧
      (∑ i : Fin d, genCase2DualGamma f pHat ε i = 1) ∧
      (∀ i : Fin d, genCase2DualGamma f pHat ε i ≠ 0 → i ≤ genSupportThreshold f pHat ε) ∧
      (∀ i : Fin d, ε < pHat.weights i → 0 ≤ genCase2DualLambda f pHat ε i) ∧
      (∀ i : Fin d, genCase2DualLambda f pHat ε i * qStar.weights i = 0) ∧
      (∀ i : Fin d, ε < pHat.weights i →
        -f (pHat.weights i) +
          (f (pHat.weights i) - f (pHat.weights i - ε)) * genCase2DualGamma f pHat ε i -
          genCase2DualLambda f pHat ε i + genDualNu f pHat ε = 0) := by
  intro qStar
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hε0_pos : 0 < ε := lt_of_lt_of_le (hOrd'.1 (Fin.rev 0)) hLast
  let hatI := genSupportThreshold f pHat ε
  have hSpec := genSupportThreshold_spec (f := f) hε0
  have hden_pos : ∀ k ≤ hatI, 0 < f (pHat.weights k) - f (pHat.weights k - ε) := fun k hk ↦
    backwardDiff_pos_of_weights_gt_eps hOrd hConc hε0_pos hNondeg
      (lt_of_lt_of_le hSpec.2 (hOrd'.2 hk))
  obtain ⟨_, hId_nu, hnu_le_J_raw, hnu_gt_N_raw⟩ := dual_prefix_bounds (c := 1)
    (w := fun k ↦ f (pHat.weights k) - f (pHat.weights k - ε)) (hatI := hatI) hOrd hMono hden_pos
    (by simpa only [genThresholdSum_def, hatI] using hSpec.1)
  have hId_nu' : ∀ a : ℝ,
      (∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - a) / (f (pHat.weights k) - f (pHat.weights k - ε))) - 1 =
      (∑ k ∈ Finset.univ.filter (· ≤ hatI),
        (f (pHat.weights k) - f (pHat.weights k - ε))⁻¹) * (genDualNu f pHat ε - a) := fun a ↦ by
    simpa only [genDualNu_def, hatI] using hId_nu a
  have hnu_le_J : ∀ i ≤ hatI, genDualNu f pHat ε ≤ f (pHat.weights i) := fun i hi ↦ by
    simpa only [genDualNu_def, hatI] using hnu_le_J_raw i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only [qStar]
    exact prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI hPos
      (by by_contra hle; exact (not_lt_of_ge hj) (lt_of_lt_of_le hSpec.2 (hOrd'.2 (not_lt.mp hle))))
  · intro i; rw [genCase2DualGamma_def]; split_ifs with hi
    · exact div_nonneg (sub_nonneg.mpr (hnu_le_J i hi)) (hden_pos i hi).le
    · exact le_rfl
  · simp_rw [genCase2DualGamma_def, ← Finset.sum_filter]
    have hid := hId_nu' (genDualNu f pHat ε); rw [sub_self, mul_zero] at hid; linarith
  · intro i hne; rw [genCase2DualGamma_def] at hne; split_ifs at hne with hi
    · exact hi
    · exact (hne rfl).elim
  · intro i hi_eps; rw [genCase2DualLambda_def]; split_ifs with hi
    · have hlt := hnu_gt_N_raw i hi fun I hI hIi ↦ by
        simpa only [genThresholdSum_def] using
          one_lt_genThresholdSum_of_gt hε0 hI (lt_of_lt_of_le hi_eps (hOrd'.2 hIi))
      have hlt' : f (pHat.weights i) < genDualNu f pHat ε := by
        simpa only [genDualNu_def, hatI] using hlt
      exact (sub_pos.mpr hlt').le
    · exact le_rfl
  · intro i; rw [genCase2DualLambda_def]; by_cases hi : hatI < i
    · dsimp only [qStar]
      rw [prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI hPos hi, mul_zero]
    · simp [hi, hatI]
  · intro i _; by_cases hi : i ≤ hatI
    · rw [genCase2DualGamma_def, genCase2DualLambda_def]
      simp only [hi, not_lt.mpr hi, ↓reduceIte, hatI, mul_div_cancel₀ _ (hden_pos i hi).ne']; ring
    · rw [genCase2DualGamma_def, genCase2DualLambda_def]
      simp only [hi, not_le.mp hi, ↓reduceIte, hatI, mul_zero]; ring

private lemma kkt_linf_optimality {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {u : Fin d → ℝ} {ε : ℝ} {hatI : Fin d}
    (hOrd : IsSortedPosSimplex pHat) (hMono : MonotoneOn f (Set.Ioi 0))
    (hε0_pos : 0 < ε) (hε0 : ε < pHat.weights 0) (hu_pos : ∀ k ≤ hatI, 0 < u k)
    (hhatI_eps : ε < pHat.weights hatI)
    (hSpec : ∑ k ∈ Finset.univ.filter (· < hatI),
      (f (pHat.weights k) - f (pHat.weights hatI)) / u k ≤ 1)
    (hGt : ∀ I : Fin d, hatI < I → ε < pHat.weights I →
      1 < ∑ k ∈ Finset.univ.filter (· < I), (f (pHat.weights k) - f (pHat.weights I)) / u k)
    {q : StdSimplex ℝ (Fin d)} (hqTail : ∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0) :
    let w : Fin d → ℝ := fun k ↦ ε / u k
    have hwPos : ∀ k ≤ hatI, 0 < w k := fun k hk ↦ div_pos hε0_pos (hu_pos k hk)
    let qStar := prefixNormalizedSimplex w hatI hwPos
    let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
    have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
    (∑ i : Fin d, q.weights i * f (pHat.weights i)) - A.sup' hAne (fun i ↦ q.weights i * u i) ≤
      (∑ i : Fin d, qStar.weights i * f (pHat.weights i)) -
        A.sup' hAne (fun i ↦ qStar.weights i * u i) := by
  intro w hwPos qStar A hAne
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  let J := Finset.univ.filter (· ≤ hatI)
  let Z := ∑ k ∈ J, (u k)⁻¹
  let nu := Z⁻¹ * ((∑ k ∈ J, f (pHat.weights k) / u k) - 1)
  obtain ⟨_, hId_nu, hnu_le_J, hnu_gt_N_raw⟩ :=
    dual_prefix_bounds (c := 1) (w := u) hOrd hMono hu_pos hSpec
  let gamma : Fin d → ℝ := fun i ↦ if i ≤ hatI then (f (pHat.weights i) - nu) / u i else 0
  let lam : Fin d → ℝ := fun i ↦ if hatI < i then nu - f (pHat.weights i) else 0
  have hγ0 : ∀ i : Fin d, 0 ≤ gamma i := fun i ↦ by
    dsimp [gamma]; split_ifs with hi
    · exact div_nonneg (sub_nonneg.mpr (hnu_le_J i hi)) (hu_pos i hi).le
    · exact le_rfl
  have hγ_sum : ∑ i : Fin d, gamma i = 1 := by
    dsimp [gamma]; rw [← Finset.sum_filter]
    have hid := hId_nu nu
    change (∑ k ∈ J, (f (pHat.weights k) - nu) / u k) - 1 = Z * (nu - nu) at hid
    rw [sub_self, mul_zero] at hid; linarith
  have hWsum_pos : 0 < ∑ k ∈ J, w k :=
    Finset.sum_pos (fun k hk ↦ hwPos k (Finset.mem_filter.mp hk).2)
      ⟨hatI, Finset.mem_filter.mpr ⟨Finset.mem_univ hatI, le_rfl⟩⟩
  let Wsum := ∑ k ∈ J, w k
  have hqStar_prod : ∀ i : Fin d, qStar.weights i * u i = if i ≤ hatI then ε / Wsum else 0 := by
    intro i; by_cases hi : i ≤ hatI
    · simp only [hi, ↓reduceIte]; dsimp only [qStar]
      rw [prefixNormalizedSimplex_weights_of_le w hatI hwPos hi]
      dsimp only [w, Wsum, J]; field_simp [hWsum_pos.ne', (hu_pos i hi).ne']
    · simp only [hi, ↓reduceIte]; dsimp only [qStar]
      rw [prefixNormalizedSimplex_weights_of_gt w hatI hwPos (not_le.mp hi), zero_mul]
  have hM_qStar : A.sup' hAne (fun i ↦ qStar.weights i * u i) = ε / Wsum := by
    apply le_antisymm
    · refine Finset.sup'_le hAne _ fun i _ ↦ ?_
      rw [hqStar_prod i]
      by_cases hi : i ≤ hatI
      · simp [hi]
      · simp only [hi, ↓reduceIte]; exact (div_pos hε0_pos hWsum_pos).le
    · have h0val : qStar.weights 0 * u 0 = ε / Wsum := by
        rw [hqStar_prod 0]; simp [Fin.zero_le hatI]
      exact h0val ▸ Finset.le_sup' (s := A) (f := fun i ↦ qStar.weights i * u i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hε0⟩)
  have hStat : ∀ i : Fin d, -f (pHat.weights i) + u i * gamma i - lam i + nu = 0 := fun i ↦ by
    by_cases hi : i ≤ hatI
    · dsimp [gamma, lam]; simp only [hi, not_lt.mpr hi, ↓reduceIte,
        mul_div_cancel₀ _ (hu_pos i hi).ne']; ring
    · dsimp [gamma, lam]; simp only [hi, not_le.mp hi, ↓reduceIte, mul_zero]; ring
  have hval_qStar : (∑ i : Fin d, qStar.weights i * f (pHat.weights i)) -
      A.sup' hAne (fun i ↦ qStar.weights i * u i) = nu := by
    have hterm : ∀ i : Fin d, qStar.weights i * f (pHat.weights i) =
        qStar.weights i * u i * gamma i + qStar.weights i * nu := fun i ↦ by
      have hcs : lam i * qStar.weights i = 0 := by
        dsimp only [lam, qStar]; by_cases hi : hatI < i
        · simp only [hi, ↓reduceIte]
          rw [prefixNormalizedSimplex_weights_of_gt w hatI hwPos hi, mul_zero]
        · simp [hi]
      have hmul := congrArg (fun x ↦ qStar.weights i * x) (hStat i)
      simp only [mul_zero] at hmul
      linarith [hmul, hcs]
    have hsum_ug : ∑ i : Fin d, qStar.weights i * u i * gamma i = ε / Wsum := by
      have hrew : ∀ i : Fin d, qStar.weights i * u i * gamma i = (ε / Wsum) * gamma i := fun i ↦ by
        by_cases hi : i ≤ hatI
        · rw [hqStar_prod i]; simp [hi]
        · dsimp [gamma]; simp [hi]
      simp_rw [hrew, ← Finset.mul_sum, hγ_sum, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, qStar.total_of_fintype, one_mul, hsum_ug,
      hM_qStar]; ring
  have hval_q : (∑ i : Fin d, q.weights i * f (pHat.weights i)) -
      A.sup' hAne (fun i ↦ q.weights i * u i) ≤ nu := by
    let Mq := A.sup' hAne (fun i ↦ q.weights i * u i)
    have hterm : ∀ i : Fin d, q.weights i * f (pHat.weights i) ≤
        q.weights i * u i * gamma i + q.weights i * nu := fun i ↦ by
      by_cases hqi : q.weights i = 0
      · simp [hqi]
      · have hi_eps : ε < pHat.weights i := by
          by_contra hle; exact hqi (hqTail i (not_lt.mp hle))
        have hli : 0 ≤ lam i := by
          dsimp [lam]; split_ifs with hi
          · exact (sub_pos.mpr (hnu_gt_N_raw i hi fun I hI hIi ↦
              hGt I hI (lt_of_lt_of_le hi_eps (hOrd'.2 hIi)))).le
          · exact le_rfl
        have hmul := congrArg (fun x ↦ q.weights i * x) (hStat i)
        simp only [mul_zero] at hmul
        have hql : 0 ≤ q.weights i * lam i := mul_nonneg (q.weights_nonneg i) hli
        linarith [hmul, hql]
    have hsum_ug : ∑ i : Fin d, q.weights i * u i * gamma i ≤ Mq := calc
      _ ≤ ∑ i : Fin d, Mq * gamma i := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : i ≤ hatI
            · exact mul_le_mul_of_nonneg_right (Finset.le_sup' (s := A)
                (f := fun k ↦ q.weights k * u k)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le hhatI_eps (hOrd'.2 hi)⟩))
                (hγ0 i)
            · dsimp [gamma]; simp [hi]
      _ = Mq := by rw [← Finset.mul_sum, hγ_sum, mul_one]
    have hsum_f : ∑ i : Fin d, q.weights i * f (pHat.weights i) ≤
        (∑ i : Fin d, q.weights i * u i * gamma i) + nu :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.total_of_fintype, one_mul])
    linarith
  linarith

/-- Closed-form minimax-optimal Strategist distribution for the general one-step $f$-Decoding
Game: under sorted positive reference probabilities, `SatisfiesGenObjectiveAss`, and
`f (pHat.weights 0 - ε) < f (pHat.weights 0)`, truncating at `genSupportThreshold f pHat ε`
with weights proportional to `genRegWeight f pHat ε` maximizes `oneStepObjWorstCase f q pHat ε`
over the probability simplex. -/
theorem thm_general_form {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε)
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0)) :
    ∃ hPos : ∀ i ≤ genSupportThreshold f pHat ε, 0 < genRegWeight f pHat ε i,
      IsOptOneStepObjQ f pHat ε
        (prefixNormalizedSimplex (genRegWeight f pHat ε)
          (genSupportThreshold f pHat ε) hPos) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde (genRegWeight f pHat ε)
          (genSupportThreshold f pHat ε) →
        IsOptOneStepObjQ f pHat ε qTilde := by
  have hPos := genRegWeight_pos_le_genSupportThreshold hOrd hAss hNondeg
  have hOpt : IsOptOneStepObjQ f pHat ε
      (prefixNormalizedSimplex (genRegWeight f pHat ε)
        (genSupportThreshold f pHat ε) hPos) := by
    rw [isOptOneStepObjQ_iff]
    intro q
    let hatI := genSupportThreshold f pHat ε
    let qStar := prefixNormalizedSimplex (genRegWeight f pHat ε) hatI hPos
    have hd := two_le_of_satisfiesGenObjectiveAss hAss
    have hε0_pos := eps_pos_of_satisfiesGenObjectiveAss hOrd hAss
    have hε0 := eps_lt_weights_zero_of_satisfiesGenObjectiveAss hOrd hAss
    have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
    have hSpec := genSupportThreshold_spec (f := f) hε0
    have hConc : ConcaveOn ℝ (Set.Ioi 0) f := ((satisfiesGenObjectiveAss_def f pHat ε).mp hAss).2.1
    rw [satisfiesGenObjectiveAss_def] at hAss
    rcases hAss with ⟨hMono, _, ⟨hLast, _, hBot⟩ | ⟨_, hεLast, hSumLast⟩⟩
    · by_cases hTail : ∃ j : Fin d, pHat.weights j ≤ ε ∧ q.weights j ≠ 0
      · rw [oneStepObjWorstCase_eq_bot_of_tail_ne_zero hε0 hBot hTail]; exact bot_le
      · push Not at hTail
        have hqStar_tail : ∀ j : Fin d, pHat.weights j ≤ ε → qStar.weights j = 0 := fun j hj ↦ by
          dsimp only [qStar]
          refine prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI hPos ?_
          by_contra hle
          apply not_lt_of_ge hj
          exact lt_of_lt_of_le hSpec.2 (hOrd'.2 (not_lt.mp hle))
        rw [(oneStepObjWorstCase_eq_of_tail_eq_zero hOrd hMono hConc hLast hε0 hTail).1,
          (oneStepObjWorstCase_eq_of_tail_eq_zero hOrd hMono hConc hLast hε0 hqStar_tail).1,
          EReal.coe_le_coe_iff]
        have hu_pos : ∀ k ≤ hatI, 0 < f (pHat.weights k) - f (pHat.weights k - ε) := fun k hk ↦
          backwardDiff_pos_of_weights_gt_eps hOrd hConc hε0_pos hNondeg
            (lt_of_lt_of_le hSpec.2 (hOrd'.2 hk))
        have hmain := kkt_linf_optimality (hatI := hatI) hOrd hMono hε0_pos hε0 hu_pos hSpec.2
          (by simpa only [genThresholdSum_def, hatI] using hSpec.1)
          (fun I hI hI_eps ↦ by
            simpa only [genThresholdSum_def] using one_lt_genThresholdSum_of_gt hε0 hI hI_eps)
          hTail
        have hqeq :
            prefixNormalizedSimplex
              (fun k ↦ ε / (f (pHat.weights k) - f (pHat.weights k - ε)))
              hatI (fun k hk ↦ div_pos hε0_pos (hu_pos k hk)) = qStar := by
          apply stdSimplex_ext; intro i
          dsimp only [qStar]
          rw [prefixNormalizedSimplex_def, prefixNormalizedSimplex_def]
          simp [genRegWeight_def]
        simpa [hqeq] using hmain
    · obtain ⟨hhatI_lt_last, hγ0, hγ_sum, hγ_supp, hlam0, hCS, hStat⟩ :=
        genCase1_kkt_certificate hOrd hMono hConc hε0_pos hεLast hSumLast hNondeg hPos
      have hgt_all : ∀ k : Fin d, ε < pHat.weights k := fun k ↦
        lt_of_lt_of_le hεLast (hOrd'.2 (Fin.le_rev_iff.mpr (Fin.zero_le _)))
      rw [oneStepObjWorstCase_eq_of_lt_last hOrd hConc hd hε0_pos hεLast,
        oneStepObjWorstCase_eq_of_lt_last hOrd hConc hd hε0_pos hεLast, EReal.coe_le_coe_iff]
      let hOff := offDiag_univ_nonempty_of_two_le hd
      let u : Fin d → ℝ := fun i ↦ f (pHat.weights i) - f (pHat.weights i - ε)
      let v : Fin d → ℝ := fun j ↦ f (pHat.weights j + ε) - f (pHat.weights j)
      let Wsum : ℝ := ∑ k ∈ Finset.univ.filter (· ≤ hatI), genRegWeight f pHat ε k
      have hWsum_pos : 0 < Wsum := Finset.sum_pos
        (fun k hk ↦ hPos k (Finset.mem_filter.mp hk).2)
        ⟨hatI, Finset.mem_filter.mpr ⟨Finset.mem_univ hatI, le_rfl⟩⟩
      have hqStar_prod : ∀ i : Fin d, qStar.weights i * u i = if i ≤ hatI then ε / Wsum else 0 :=
        fun i ↦ by
          by_cases hi : i ≤ hatI
          · have hden := backwardDiff_pos_of_weights_gt_eps hOrd hConc hε0_pos hNondeg (hgt_all i)
            simp only [hi, ↓reduceIte]; dsimp only [qStar, u, Wsum]
            rw [prefixNormalizedSimplex_weights_of_le (genRegWeight f pHat ε) hatI hPos hi,
              genRegWeight_def]
            field_simp [hWsum_pos.ne', hden.ne']
          · simp only [hi, ↓reduceIte]; dsimp only [qStar]
            rw [prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI hPos
              (not_le.mp hi), zero_mul]
      have hM_qStar : (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
          (fun ij ↦ qStar.weights ij.1 * u ij.1 - qStar.weights ij.2 * v ij.2) = ε / Wsum := by
        apply le_antisymm
        · refine Finset.sup'_le hOff _ fun ij _ ↦ ?_
          have hv0 : 0 ≤ qStar.weights ij.2 * v ij.2 := mul_nonneg (qStar.weights_nonneg ij.2)
            (sub_nonneg.mpr (hMono (Set.mem_Ioi.mpr (hOrd'.1 ij.2))
              (Set.mem_Ioi.mpr (add_pos (hOrd'.1 ij.2) hε0_pos)) (by linarith)))
          have hu_le : qStar.weights ij.1 * u ij.1 ≤ ε / Wsum := by
            rw [hqStar_prod ij.1]
            by_cases hij1 : ij.1 ≤ hatI
            · simp [hij1]
            · simp only [hij1, ↓reduceIte]; exact (div_pos hε0_pos hWsum_pos).le
          linarith
        · have hmem : ((0 : Fin d), Fin.rev 0) ∈ (Finset.univ : Finset (Fin d)).offDiag :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
              (lt_of_le_of_lt (Fin.zero_le hatI) hhatI_lt_last).ne⟩
          have hq_last : qStar.weights (Fin.rev 0) = 0 := by
            dsimp only [qStar]
            exact prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε) hatI
              hPos hhatI_lt_last
          have hval0 : qStar.weights 0 * u 0 - qStar.weights (Fin.rev 0) * v (Fin.rev 0) =
              ε / Wsum := by
            rw [hqStar_prod 0, hq_last, zero_mul, sub_zero]
            simp [Fin.zero_le hatI]
          exact hval0 ▸ Finset.le_sup' (s := (Finset.univ : Finset (Fin d)).offDiag)
            (f := fun ij : Fin d × Fin d ↦
              qStar.weights ij.1 * u ij.1 - qStar.weights ij.2 * v ij.2)
            hmem
      have hdouble_sum : ∀ r : StdSimplex ℝ (Fin d),
          ∑ i : Fin d, r.weights i *
            (u i * (∑ j : Fin d, genCase1DualGamma f pHat ε i j) -
              v i * (∑ j : Fin d, genCase1DualGamma f pHat ε j i)) =
          ∑ i : Fin d, ∑ j : Fin d,
            genCase1DualGamma f pHat ε i j * (r.weights i * u i - r.weights j * v j) := fun r ↦ by
        have h1 : ∑ i : Fin d, r.weights i *
            (u i * (∑ j : Fin d, genCase1DualGamma f pHat ε i j) -
              v i * (∑ j : Fin d, genCase1DualGamma f pHat ε j i)) =
            (∑ i : Fin d, ∑ j : Fin d, r.weights i * u i * genCase1DualGamma f pHat ε i j) -
              ∑ i : Fin d, ∑ j : Fin d, r.weights i * v i * genCase1DualGamma f pHat ε j i := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        rw [h1, Finset.sum_comm (f := fun i j ↦
          r.weights i * v i * genCase1DualGamma f pHat ε j i), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hval_qStar : (∑ k : Fin d, qStar.weights k * f (pHat.weights k)) -
          (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
            (fun ij ↦ qStar.weights ij.1 * u ij.1 - qStar.weights ij.2 * v ij.2) =
          genDualNu f pHat ε := by
        have hterm : ∀ i : Fin d, qStar.weights i * f (pHat.weights i) =
            qStar.weights i * (u i * (∑ j : Fin d, genCase1DualGamma f pHat ε i j) -
              v i * (∑ j : Fin d, genCase1DualGamma f pHat ε j i)) +
            qStar.weights i * genDualNu f pHat ε := fun i ↦ by
          have hmul := congrArg (fun x ↦ qStar.weights i * x) (hStat i)
          simp only [mul_zero] at hmul
          have hcs : genCase1DualLambda f pHat ε i * qStar.weights i = 0 := hCS i
          dsimp only [u, v]
          linarith [hmul, hcs]
        have hsum_uv : ∑ i : Fin d, ∑ j : Fin d, genCase1DualGamma f pHat ε i j *
            (qStar.weights i * u i - qStar.weights j * v j) = ε / Wsum := by
          have hcell : ∀ i j : Fin d, genCase1DualGamma f pHat ε i j *
              (qStar.weights i * u i - qStar.weights j * v j) =
              genCase1DualGamma f pHat ε i j * (ε / Wsum) := fun i j ↦ by
            by_cases hg : genCase1DualGamma f pHat ε i j = 0
            · simp [hg]
            · obtain ⟨_, hi_le, hj_eq⟩ := hγ_supp i j hg; subst hj_eq
              have hq_last : qStar.weights (Fin.rev 0) = 0 := by
                dsimp only [qStar]
                exact prefixNormalizedSimplex_weights_of_gt (genRegWeight f pHat ε)
                  hatI hPos hhatI_lt_last
              have hi' : i ≤ hatI := hi_le
              rw [hqStar_prod i, hq_last, zero_mul, sub_zero]
              simp [hi']
          simp_rw [hcell, ← Finset.sum_mul, hγ_sum, one_mul]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, hdouble_sum qStar, ← Finset.sum_mul, qStar.total_of_fintype,
          one_mul, hsum_uv, hM_qStar]; ring
      have hval_q : (∑ k : Fin d, q.weights k * f (pHat.weights k)) -
          (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
            (fun ij ↦ q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2) ≤
          genDualNu f pHat ε := by
        let Mq := (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
          (fun ij ↦ q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2)
        have hterm : ∀ i : Fin d, q.weights i * f (pHat.weights i) ≤
            q.weights i * (u i * (∑ j : Fin d, genCase1DualGamma f pHat ε i j) -
              v i * (∑ j : Fin d, genCase1DualGamma f pHat ε j i)) +
            q.weights i * genDualNu f pHat ε := fun i ↦ by
          have hmul := congrArg (fun x ↦ q.weights i * x) (hStat i)
          simp only [mul_zero] at hmul
          have hql : 0 ≤ q.weights i * genCase1DualLambda f pHat ε i :=
            mul_nonneg (q.weights_nonneg i) (hlam0 i)
          dsimp only [u, v]
          linarith [hmul, hql]
        have hsum_f : ∑ i : Fin d, q.weights i * f (pHat.weights i) ≤
            (∑ i : Fin d, ∑ j : Fin d, genCase1DualGamma f pHat ε i j *
              (q.weights i * u i - q.weights j * v j)) + genDualNu f pHat ε :=
          (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
            rw [Finset.sum_add_distrib, hdouble_sum q, ← Finset.sum_mul,
              q.total_of_fintype, one_mul])
        have hsum_uv : ∑ i : Fin d, ∑ j : Fin d, genCase1DualGamma f pHat ε i j *
            (q.weights i * u i - q.weights j * v j) ≤ Mq := calc
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, genCase1DualGamma f pHat ε i j * Mq :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                by_cases hg : genCase1DualGamma f pHat ε i j = 0
                · simp [hg]
                · obtain ⟨hij_ne, _, _⟩ := hγ_supp i j hg
                  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin d)).offDiag :=
                    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij_ne⟩
                  have hle : q.weights i * u i - q.weights j * v j ≤ Mq :=
                    Finset.le_sup' (s := (Finset.univ : Finset (Fin d)).offDiag)
                      (f := fun xy : Fin d × Fin d ↦ q.weights xy.1 * u xy.1 -
                        q.weights xy.2 * v xy.2)
                      hmem
                  exact mul_le_mul_of_nonneg_left hle (hγ0 i j)
          _ = Mq := by simp_rw [← Finset.sum_mul, hγ_sum, one_mul]
        linarith
      linarith
  refine ⟨hPos, hOpt, fun qTilde hProp ↦ ?_⟩
  rw [eq_prefixNormalizedSimplex_of_isPrefixProportional hPos hProp]; exact hOpt

/-- Specialization of `thm_general_form` when `f` is strictly increasing on `(0, ∞)`. -/
theorem thm_general_form_of_strictMonoOn {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε)
    (hStrict : StrictMonoOn f (Set.Ioi 0)) :
    ∃ hPos : ∀ i ≤ genSupportThreshold f pHat ε, 0 < genRegWeight f pHat ε i,
      IsOptOneStepObjQ f pHat ε
        (prefixNormalizedSimplex (genRegWeight f pHat ε)
          (genSupportThreshold f pHat ε) hPos) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde (genRegWeight f pHat ε)
          (genSupportThreshold f pHat ε) →
        IsOptOneStepObjQ f pHat ε qTilde := by
  have hε0 := eps_lt_weights_zero_of_satisfiesGenObjectiveAss hOrd hAss
  have hε := eps_pos_of_satisfiesGenObjectiveAss hOrd hAss
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  exact thm_general_form hOrd hAss
    (hStrict (Set.mem_Ioi.mpr (sub_pos.mpr hε0)) (Set.mem_Ioi.mpr (hOrd'.1 0)) (by linarith))

end KKTCertificatesAndMainTheorem

section FirstOrderApproximation

/-- First-order cumulative threshold sum
$\sum_{i < I} \frac{f(\hat p_i) - f(\hat p_I)}{f'(\hat p_i)}$. -/
noncomputable def genFirstOrderThresholdSum {d : ℕ} (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < I),
    (f (pHat.weights i) - f (pHat.weights I)) / deriv f (pHat.weights i)

lemma genFirstOrderThresholdSum_def {d : ℕ} (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (I : Fin d) :
    genFirstOrderThresholdSum f pHat I =
      ∑ i ∈ Finset.univ.filter (· < I),
        (f (pHat.weights i) - f (pHat.weights I)) / deriv f (pHat.weights i) := by
  rfl

@[simp]
lemma genFirstOrderThresholdSum_zero {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) :
    genFirstOrderThresholdSum f pHat 0 = 0 := by
  rw [genFirstOrderThresholdSum_def]
  convert Finset.sum_empty
  ext i; simp

/-- First-order support cutoff
$\hat I = \max\left\{I : \sum_{i < I} \frac{f(\hat p_i) - f(\hat p_I)}{f'(\hat p_i)} \le \epsilon,
  \; \hat p_I > \epsilon\right\}$. -/
noncomputable def genFirstOrderSupportThreshold {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun I : Fin d ↦
      genFirstOrderThresholdSum f pHat I ≤ ε ∧ ε < pHat.weights I).Nonempty then
    (Finset.univ.filter fun I : Fin d ↦
      genFirstOrderThresholdSum f pHat I ≤ ε ∧ ε < pHat.weights I).max' h
  else 0

lemma genFirstOrderSupportThreshold_def {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    genFirstOrderSupportThreshold f pHat ε =
      if h : (Finset.univ.filter fun I : Fin d ↦
          genFirstOrderThresholdSum f pHat I ≤ ε ∧ ε < pHat.weights I).Nonempty then
        (Finset.univ.filter fun I : Fin d ↦
          genFirstOrderThresholdSum f pHat I ≤ ε ∧ ε < pHat.weights I).max' h
      else 0 := by
  rfl

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As $\epsilon \downarrow 0$, the backward difference quotient weight `genRegWeight f pHat ε i`
converges to `(deriv f (pHat.weights i))⁻¹`. -/
theorem tendsto_genRegWeight_nhdsGT_zero {d : ℕ} {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {i : Fin d}
    (hd : HasDerivAt f (deriv f (pHat.weights i)) (pHat.weights i))
    (hne : deriv f (pHat.weights i) ≠ 0) :
    Tendsto (fun ε ↦ genRegWeight f pHat ε i) (𝓝[>] 0) (𝓝 (deriv f (pHat.weights i))⁻¹) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ε (hε : (0 : ℝ) < ε) ↦ neg_lt_zero.mpr hε⟩
  have hslope : Tendsto (fun ε : ℝ ↦ (f (pHat.weights i) - f (pHat.weights i - ε)) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv f (pHat.weights i))) := by
    have h1 := hd.tendsto_slope_zero_left.comp hneg
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [← sub_eq_add_neg]
    field_simp [hε.ne']
    ring
  have hinv := hslope.inv₀ hne
  refine hinv.congr' (eventually_nhdsWithin_of_forall fun ε (_ : (0 : ℝ) < ε) ↦ ?_)
  dsimp only
  rw [genRegWeight_def, inv_div]

/-- As $\epsilon \downarrow 0$, the scaled threshold sum `ε * genThresholdSum f pHat ε I`
converges to `genFirstOrderThresholdSum f pHat I`. -/
theorem tendsto_mul_genThresholdSum_nhdsGT_zero {d : ℕ} {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {I : Fin d}
    (hd : ∀ i < I, HasDerivAt f (deriv f (pHat.weights i)) (pHat.weights i))
    (hne : ∀ i < I, deriv f (pHat.weights i) ≠ 0) :
    Tendsto (fun ε ↦ ε * genThresholdSum f pHat ε I) (𝓝[>] 0)
      (𝓝 (genFirstOrderThresholdSum f pHat I)) := by
  have hsum : Tendsto (fun ε ↦ ∑ i ∈ Finset.univ.filter (· < I),
      (f (pHat.weights i) - f (pHat.weights I)) * genRegWeight f pHat ε i)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.univ.filter (· < I),
        (f (pHat.weights i) - f (pHat.weights I)) * (deriv f (pHat.weights i))⁻¹)) :=
    tendsto_sum_finset _ fun i hi ↦
      (tendsto_const_nhds.mul
        (tendsto_genRegWeight_nhdsGT_zero (hd i (Finset.mem_filter.mp hi).2)
          (hne i (Finset.mem_filter.mp hi).2)))
  have heq_lim : ∑ i ∈ Finset.univ.filter (· < I),
      (f (pHat.weights i) - f (pHat.weights I)) * (deriv f (pHat.weights i))⁻¹ =
      genFirstOrderThresholdSum f pHat I := by
    rw [genFirstOrderThresholdSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]
  rw [heq_lim] at hsum
  refine hsum.congr fun ε ↦ ?_
  rw [genThresholdSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genRegWeight_def]; ring

/-- A strictly increasing, concave, differentiable function on `(0, ∞)` has strictly positive
derivative everywhere on `(0, ∞)`. -/
theorem deriv_pos_of_strictMonoOn_concaveOn {f : ℝ → ℝ}
    (hStrict : StrictMonoOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hDiff : DifferentiableOn ℝ f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    0 < deriv f x := by
  have hDiffAt : DifferentiableAt ℝ f x :=
    (hDiff x (Set.mem_Ioi.mpr hx)).differentiableAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx))
  have hslope := hConc.slope_le_deriv (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith : x < x + 1) hDiffAt
  have hpos : 0 < slope f x (x + 1) := by
    rw [slope_def_field]
    have hlt := hStrict (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith))
      (by linarith : x < x + 1)
    exact div_pos (sub_pos.mpr hlt) (by linarith)
  exact lt_of_lt_of_le hpos hslope

/-- Under `IsSortedPosSimplex pHat`, concavity, and differentiability on `(0, ∞)` with
`0 < deriv f (pHat.weights 0)`, the derivative `deriv f (pHat.weights i)` is strictly positive
at every vocabulary index `i`. -/
theorem deriv_weights_pos_of_concaveOn {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} (hOrd : IsSortedPosSimplex pHat)
    (hConc : ConcaveOn ℝ (Set.Ioi 0) f) (hDiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hDeriv0 : 0 < deriv f (pHat.weights 0)) (i : Fin d) :
    0 < deriv f (pHat.weights i) := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hDiffAt : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx ↦
    (hDiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hAnti := hConc.antitoneOn_deriv hDiffAt
  have hle := hAnti (Set.mem_Ioi.mpr (hOrd'.1 i)) (Set.mem_Ioi.mpr (hOrd'.1 0))
    (hOrd'.2 (Fin.zero_le i))
  exact lt_of_lt_of_le hDeriv0 hle

/-- First-order $\ell_\infty$-regularized optimality: under sorted positive `pHat`, monotone
concave differentiable `f` on `(0, ∞)` with `0 < deriv f (pHat.weights 0)`, and
`0 < ε < pHat.weights 0`, any distribution `qTilde` proportional to `(deriv f (pHat.weights i))⁻¹`
on `{i | i ≤ genFirstOrderSupportThreshold f pHat ε}` maximizes the first-order regularized
objective $\bm q^\top f(\hat{\bm p}) - \epsilon \max_{\hat p_i > \epsilon} q_i f'(\hat p_i)$
over all distributions supported on `{i | ε < pHat.weights i}`. -/
theorem coro_opt_q_gen {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hMono : MonotoneOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hDiff : DifferentiableOn ℝ f (Set.Ioi 0)) (hDeriv0 : 0 < deriv f (pHat.weights 0))
    (hε0_pos : 0 < ε) (hε0 : ε < pHat.weights 0) :
    let hatI := genFirstOrderSupportThreshold f pHat ε
    let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
    have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
    ∃ hPos : ∀ i ≤ hatI, 0 < (deriv f (pHat.weights i))⁻¹,
      (∀ j : Fin d, pHat.weights j ≤ ε →
        (prefixNormalizedSimplex (fun i ↦ (deriv f (pHat.weights i))⁻¹) hatI hPos).weights j = 0) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde (fun i ↦ (deriv f (pHat.weights i))⁻¹) hatI →
        ∀ q : StdSimplex ℝ (Fin d),
          (∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0) →
          (∑ i : Fin d, q.weights i * f (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ q.weights i * deriv f (pHat.weights i)) ≤
            (∑ i : Fin d, qTilde.weights i * f (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ qTilde.weights i * deriv f (pHat.weights i)) := by
  intro hatI A hAne
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  have hDerivPos : ∀ i : Fin d, 0 < deriv f (pHat.weights i) :=
    deriv_weights_pos_of_concaveOn hOrd hConc hDiff hDeriv0
  have hPos : ∀ i ≤ hatI, 0 < (deriv f (pHat.weights i))⁻¹ := fun i _ ↦
    inv_pos.mpr (hDerivPos i)
  let S := Finset.univ.filter fun I : Fin d ↦
    genFirstOrderThresholdSum f pHat I ≤ ε ∧ ε < pHat.weights I
  have hSne : S.Nonempty := ⟨0, by simp [S, hε0_pos.le, hε0]⟩
  have hhatI_eq : hatI = S.max' hSne := by
    simp [hatI, genFirstOrderSupportThreshold_def, S, hSne]
  have hhatI_spec : genFirstOrderThresholdSum f pHat hatI ≤ ε ∧ ε < pHat.weights hatI := by
    rw [hhatI_eq]; exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hGt : ∀ I : Fin d, hatI < I → ε < pHat.weights I →
      ε < genFirstOrderThresholdSum f pHat I := fun I hI hI_eps ↦ by
    by_contra hle
    have hmem : I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ I, not_lt.mp hle, hI_eps⟩
    exact not_lt_of_ge (hhatI_eq ▸ Finset.le_max' S I hmem) hI
  refine ⟨hPos, fun j hj ↦ ?_, fun qTilde hProp q hqTail ↦ ?_⟩
  · refine prefixNormalizedSimplex_weights_of_gt _ hatI hPos ?_
    by_contra hle
    apply not_lt_of_ge hj
    exact lt_of_lt_of_le hhatI_spec.2 (hOrd'.2 (not_lt.mp hle))
  · rw [eq_prefixNormalizedSimplex_of_isPrefixProportional hPos hProp]
    have hSpec_u : ∑ k ∈ Finset.univ.filter (· < hatI),
        (f (pHat.weights k) - f (pHat.weights hatI)) / (ε * deriv f (pHat.weights k)) ≤ 1 := by
      have hrew : ∑ k ∈ Finset.univ.filter (· < hatI),
          (f (pHat.weights k) - f (pHat.weights hatI)) / (ε * deriv f (pHat.weights k)) =
          genFirstOrderThresholdSum f pHat hatI / ε := by
        rw [genFirstOrderThresholdSum_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [div_div, mul_comm]
      rw [hrew, div_le_one hε0_pos]; exact hhatI_spec.1
    have hGt_u : ∀ I : Fin d, hatI < I → ε < pHat.weights I →
        1 < ∑ k ∈ Finset.univ.filter (· < I),
          (f (pHat.weights k) - f (pHat.weights I)) / (ε * deriv f (pHat.weights k)) :=
      fun I hI hI_eps ↦ by
        have hrew : ∑ k ∈ Finset.univ.filter (· < I),
            (f (pHat.weights k) - f (pHat.weights I)) / (ε * deriv f (pHat.weights k)) =
            genFirstOrderThresholdSum f pHat I / ε := by
          rw [genFirstOrderThresholdSum_def, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [div_div, mul_comm]
        rw [hrew, one_lt_div hε0_pos]; exact hGt I hI hI_eps
    have hmain := kkt_linf_optimality (u := fun i ↦ ε * deriv f (pHat.weights i))
      hOrd hMono hε0_pos hε0 (fun k _ ↦ mul_pos hε0_pos (hDerivPos k))
      hhatI_spec.2 hSpec_u hGt_u hqTail
    have hq_eq : prefixNormalizedSimplex (fun k ↦ ε / (ε * deriv f (pHat.weights k))) hatI
        (fun k _ ↦ div_pos hε0_pos (mul_pos hε0_pos (hDerivPos k))) =
        prefixNormalizedSimplex (fun k ↦ (deriv f (pHat.weights k))⁻¹) hatI hPos := by
      apply stdSimplex_ext; intro i
      have hsimp : ∀ k : Fin d, ε / (ε * deriv f (pHat.weights k)) =
          (deriv f (pHat.weights k))⁻¹ := fun k ↦ by
        field_simp [hε0_pos.ne', (hDerivPos k).ne']
      simp_rw [prefixNormalizedSimplex_def, hsimp]
    have hsup_mul : ∀ r : StdSimplex ℝ (Fin d),
        A.sup' hAne (fun i ↦ r.weights i * (ε * deriv f (pHat.weights i))) =
          ε * A.sup' hAne (fun i ↦ r.weights i * deriv f (pHat.weights i)) := fun r ↦ by
      apply le_antisymm
      · refine Finset.sup'_le hAne _ fun i hi ↦ ?_
        have hle := Finset.le_sup' (s := A)
          (f := fun k ↦ r.weights k * deriv f (pHat.weights k)) hi
        have := mul_le_mul_of_nonneg_left hle hε0_pos.le; linarith
      · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hAne
          (fun i ↦ r.weights i * deriv f (pHat.weights i))
        have hle := Finset.le_sup' (s := A)
          (f := fun i ↦ r.weights i * (ε * deriv f (pHat.weights i))) hi₀
        rw [heq]
        calc
          ε * (r.weights i₀ * deriv f (pHat.weights i₀))
            = r.weights i₀ * (ε * deriv f (pHat.weights i₀)) := by ring
          _ ≤ A.sup' hAne (fun i ↦ r.weights i * (ε * deriv f (pHat.weights i))) := hle
    dsimp only at hmain
    rw [hq_eq, hsup_mul q, hsup_mul] at hmain
    exact hmain

/-- Specialization of `coro_opt_q_gen` when `f` is strictly increasing, concave, and
differentiable on `(0, ∞)`. -/
theorem coro_opt_q_gen_of_strictMonoOn {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hStrict : StrictMonoOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hDiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hε0_pos : 0 < ε) (hε0 : ε < pHat.weights 0) :
    let hatI := genFirstOrderSupportThreshold f pHat ε
    let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
    have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
    ∃ hPos : ∀ i ≤ hatI, 0 < (deriv f (pHat.weights i))⁻¹,
      (∀ j : Fin d, pHat.weights j ≤ ε →
        (prefixNormalizedSimplex (fun i ↦ (deriv f (pHat.weights i))⁻¹) hatI hPos).weights j = 0) ∧
      ∀ qTilde : StdSimplex ℝ (Fin d),
        IsPrefixProportional qTilde (fun i ↦ (deriv f (pHat.weights i))⁻¹) hatI →
        ∀ q : StdSimplex ℝ (Fin d),
          (∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0) →
          (∑ i : Fin d, q.weights i * f (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ q.weights i * deriv f (pHat.weights i)) ≤
            (∑ i : Fin d, qTilde.weights i * f (pHat.weights i)) -
              ε * A.sup' hAne (fun i ↦ qTilde.weights i * deriv f (pHat.weights i)) :=
  coro_opt_q_gen hOrd hStrict.monotoneOn hConc hDiff
    (deriv_pos_of_strictMonoOn_concaveOn hStrict hConc hDiff
      (((isSortedPosSimplex_iff pHat).mp hOrd).1 0))
    hε0_pos hε0

end FirstOrderApproximation

end Papers.arxiv_2410_03968
