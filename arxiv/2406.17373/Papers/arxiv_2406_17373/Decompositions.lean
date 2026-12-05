module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Raja, "Covering $B_X$ by finitely
   many convex sets", arXiv:2406.17373, https://arxiv.org/abs/2406.17373. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matias Raja,
"Covering $B_X$ by finitely many convex sets", arXiv:2406.17373,
https://arxiv.org/abs/2406.17373. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2406_17373/README.md.
-/

public import Papers.arxiv_2406_17373.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Convex Decompositions of the Unit Ball in $\ell_2$ and $c_0$

Formalization of Section 2 (Examples 2.1 and 2.2) of Matias Raja,
*Covering $B_X$ by finitely many convex sets*, `arXiv:2406.17373`.

We contrast the finite-codimensional ball radii forced to appear in finite closed convex coverings
of the closed unit ball in $\ell_2(\mathbb{N})$ versus $c_0(\mathbb{N})$:

1. In $H = \ell_2(\mathbb{N})$, for every $k \ge 1$ the closed unit ball $B_H$ decomposes into
   $2k$ isometric closed convex sets `hilbertCoverSet k j` ($j \in \mathrm{Fin}(2k)$) whose
   supremal finite-codimensional ball radius `hilbertCoverSupRadius k` satisfies
   `hilbertCoverSupRadius k ≤ hilbertCoverRadiusBound k`, with `hilbertCoverSupRadius 1 < 1` and
   `hilbertCoverSupRadius k → 0` as $k \to \infty$.
2. In $c_0(\mathbb{N}) = C_0(\mathbb{N}, \mathbb{R})$, for every finite covering
   $B_{c_0} = \bigcup_{j < k} A_j$ by closed convex sets, at least one piece $A_j$ contains a
   finite-codimensional ball of full radius $1$.

## Main declarations

- **Small finite-codimensional ball radii in $\ell_2(\mathbb{N})$** (`Papers.arxiv_2406_17373`):
  - `hilbertCoverSet`, `hilbertCoverSet_def`, `mem_hilbertCoverSet_iff`,
    `convex_hilbertCoverSet`, `isClosed_hilbertCoverSet`, `hilbertCoverSet_congruent`,
    `iUnion_hilbertCoverSet_eq_closedBall`.
  - `hilbertCoverRadiusBound`, `hilbertCoverRadiusBound_def`,
    `hilbertCoverSupRadius`, `hilbertCoverSupRadius_def`, `hilbertCoverSupRadius_nonneg`,
    `hilbertCoverSupRadius_pos`,
    `radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall`,
    `hilbertCoverSupRadius_le_hilbertCoverRadiusBound`,
    `hilbertCoverRadiusBound_one_lt_one`, `hilbertCoverSupRadius_one_lt_one`,
    `tendsto_hilbertCoverRadiusBound_atTop`, `tendsto_hilbertCoverSupRadius_atTop`.
- **Full-radius finite-codimensional balls in $c_0(\mathbb{N})$**:
  - `exists_containsFinCodimBall_one_of_c0_closedBall_eq_iUnion`.

## Source correspondence

- Section 2, Example 2.1 (`main.tex`, lines 79–100):
  `hilbertCoverSet`, `convex_hilbertCoverSet`, `isClosed_hilbertCoverSet`,
  `hilbertCoverSet_congruent`, `iUnion_hilbertCoverSet_eq_closedBall`,
  `hilbertCoverRadiusBound`, `hilbertCoverSupRadius`,
  `radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall`,
  `hilbertCoverSupRadius_le_hilbertCoverRadiusBound`, `hilbertCoverRadiusBound_one_lt_one`,
  `hilbertCoverSupRadius_one_lt_one`, `tendsto_hilbertCoverRadiusBound_atTop`,
  `tendsto_hilbertCoverSupRadius_atTop`.
- Section 2, Example 2.2 (`\label{cecero}`, lines 106–121):
  `exists_containsFinCodimBall_one_of_c0_closedBall_eq_iUnion`.
-/

public section

open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2406_17373

/-! ### Congruent closed convex decompositions of $B_{\ell_2}$ with vanishing radius -/

/-- For $k \ge 1$ and $j \in \{0, \dots, 2k - 1\}$ (representing $j + 1 \in \{1, \dots, 2k\}$),
the piece $A_{j+1} \subseteq B_{\ell_2}$ defined by
$(-1)^{j+1} x_0 \le \frac{1}{2} - k \sum_{m=0}^\infty x_{2km + j + 1}^2$. -/
noncomputable def hilbertCoverSet (k : ℕ) (j : Fin (2 * k)) :
    Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 |
    ((-1 : ℝ) ^ (j.val + 1)) * x 0 ≤
      1 / 2 - (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2}

theorem hilbertCoverSet_def (k : ℕ) (j : Fin (2 * k)) :
    hilbertCoverSet k j =
      {x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 |
        ((-1 : ℝ) ^ (j.val + 1)) * x 0 ≤
          1 / 2 - (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2} := by
  rfl

@[simp, grind =]
theorem mem_hilbertCoverSet_iff {k : ℕ} {j : Fin (2 * k)}
    {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ hilbertCoverSet k j ↔
      ‖x‖ ≤ 1 ∧
        ((-1 : ℝ) ^ (j.val + 1)) * x 0 ≤
          1 / 2 - (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2 := by
  simp [hilbertCoverSet]

private lemma hasSum_sq_lp_two (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ (x n) ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  have hfun : (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) = fun n : ℕ ↦ (x n) ^ 2 := by
    ext n
    change ‖x n‖ ^ (2 : ℝ) = (x n) ^ 2
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hrhs : ‖x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
  rwa [hfun, hrhs] at h

private lemma summable_sq_lp_two (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun n : ℕ ↦ (x n) ^ 2) :=
  (hasSum_sq_lp_two x).summable

private lemma tsum_sq_lp_two (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∑' n : ℕ, (x n) ^ 2) = ‖x‖ ^ 2 :=
  (hasSum_sq_lp_two x).tsum_eq

private lemma hilbertProg_injective {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    Function.Injective (fun m : ℕ ↦ 2 * k * m + (j.val + 1)) := by
  intro m₁ m₂ h
  dsimp only at h
  have hk0 : 0 < 2 * k := by omega
  exact Nat.eq_of_mul_eq_mul_left hk0 (by omega)

private lemma summable_hilbertProg_sq {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k))
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun m : ℕ ↦ (x (2 * k * m + (j.val + 1))) ^ 2) :=
  (summable_sq_lp_two x).comp_injective (hilbertProg_injective hk j)

/-- Each piece `hilbertCoverSet k j` is convex in $\ell_2(\mathbb{N})$. -/
theorem convex_hilbertCoverSet {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    Convex ℝ (hilbertCoverSet k j) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hilbertCoverSet_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · have hball := (convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (by simpa using hx.1) (by simpa using hy.1) ha hb hab
    simpa using hball
  · have hpt : ∀ m : ℕ,
        ((a • x + b • y) (2 * k * m + (j.val + 1))) ^ 2 ≤
          a * (x (2 * k * m + (j.val + 1))) ^ 2 +
            b * (y (2 * k * m + (j.val + 1))) ^ 2 := by
      intro m
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      set u := x (2 * k * m + (j.val + 1))
      set v := y (2 * k * m + (j.val + 1))
      have hdiff :
          a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        calc
          a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
              (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by
            rw [hab, one_mul]
          _ = a * b * (u - v) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
      linarith
    have hsum_xy : Summable (fun m : ℕ ↦
        a * (x (2 * k * m + (j.val + 1))) ^ 2 +
          b * (y (2 * k * m + (j.val + 1))) ^ 2) :=
      ((summable_hilbertProg_sq hk j x).mul_left a).add
        ((summable_hilbertProg_sq hk j y).mul_left b)
    have htsum_le :
        (∑' m : ℕ, ((a • x + b • y) (2 * k * m + (j.val + 1))) ^ 2) ≤
          a * (∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) +
            b * (∑' m : ℕ, (y (2 * k * m + (j.val + 1))) ^ 2) := by
      calc
        (∑' m : ℕ, ((a • x + b • y) (2 * k * m + (j.val + 1))) ^ 2) ≤
            ∑' m : ℕ, (a * (x (2 * k * m + (j.val + 1))) ^ 2 +
              b * (y (2 * k * m + (j.val + 1))) ^ 2) :=
          (summable_hilbertProg_sq hk j (a • x + b • y)).tsum_le_tsum hpt hsum_xy
        _ = a * (∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) +
              b * (∑' m : ℕ, (y (2 * k * m + (j.val + 1))) ^ 2) := by
          rw [((summable_hilbertProg_sq hk j x).mul_left a).tsum_add
            ((summable_hilbertProg_sq hk j y).mul_left b), tsum_mul_left, tsum_mul_left]
    have hkmul :
        (k : ℝ) * (∑' m : ℕ, ((a • x + b • y) (2 * k * m + (j.val + 1))) ^ 2) ≤
          a * ((k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) +
            b * ((k : ℝ) * ∑' m : ℕ, (y (2 * k * m + (j.val + 1))) ^ 2) := by
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have := mul_le_mul_of_nonneg_left htsum_le hk_nonneg
      linarith
    have hx0 : ((a • x + b • y : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) 0 = a * x 0 + b * y 0 := rfl
    rw [hx0]
    have hax := mul_le_mul_of_nonneg_left hx.2 ha
    have hby := mul_le_mul_of_nonneg_left hy.2 hb
    linarith

private lemma continuous_eval_lp_two (n : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x n) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa [dist_eq_norm] using
    lp.norm_apply_le_norm (p := 2) (by norm_num) (x - y) n

/-- Each piece `hilbertCoverSet k j` is norm-closed in $\ell_2(\mathbb{N})$. -/
theorem isClosed_hilbertCoverSet {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    IsClosed (hilbertCoverSet k j) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have heq :
      hilbertCoverSet k j =
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∩
          ⋂ N : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 2 |
            ((-1 : ℝ) ^ (j.val + 1)) * x 0 +
              (k : ℝ) * ∑ m ∈ Finset.range N, (x (2 * k * m + (j.val + 1))) ^ 2 ≤ 1 / 2} := by
    ext x
    simp only [mem_hilbertCoverSet_iff, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_iInter, Set.mem_ofPred]
    refine and_congr_right fun _ ↦ ?_
    have hsum : Summable (fun m : ℕ ↦ (x (2 * k * m + (j.val + 1))) ^ 2) :=
      summable_hilbertProg_sq hk j x
    constructor
    · intro h N
      have hfin :
          (∑ m ∈ Finset.range N, (x (2 * k * m + (j.val + 1))) ^ 2) ≤
            ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2 :=
        hsum.sum_le_tsum (Finset.range N) (fun m _ ↦ sq_nonneg _)
      have hkm :
          (k : ℝ) * (∑ m ∈ Finset.range N, (x (2 * k * m + (j.val + 1))) ^ 2) ≤
            (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_left hfin hk_pos.le
      linarith
    · intro h
      have hbound : ∀ N : ℕ,
          (∑ m ∈ Finset.range N, (x (2 * k * m + (j.val + 1))) ^ 2) ≤
            (1 / 2 - ((-1 : ℝ) ^ (j.val + 1)) * x 0) / (k : ℝ) := by
        intro N
        rw [le_div_iff₀ hk_pos]
        linarith [h N]
      have htsum :
          (∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) ≤
            (1 / 2 - ((-1 : ℝ) ^ (j.val + 1)) * x 0) / (k : ℝ) :=
        le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hbound)
      have hkm := (le_div_iff₀ hk_pos).mp htsum
      linarith
  rw [heq]
  refine Metric.isClosed_closedBall.inter (isClosed_iInter fun N ↦ ?_)
  refine isClosed_le ?_ continuous_const
  refine (continuous_const.mul (continuous_eval_lp_two 0)).add (continuous_const.mul ?_)
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((continuous_eval_lp_two _).pow 2)

private def hilbertProgPermFun (k : ℕ) (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    2 * k * (n / (2 * k)) +
      ((Equiv.swap j₁ j₂ ⟨n % (2 * k), Nat.mod_lt n (by omega)⟩).val + 1)

private lemma hilbertProgPermFun_involutive {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) :
    Function.Involutive (hilbertProgPermFun k hk j₁ j₂) := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    have hk0 : 0 < 2 * k := by omega
    set r : Fin (2 * k) := ⟨n % (2 * k), Nat.mod_lt n hk0⟩
    set r' : Fin (2 * k) := Equiv.swap j₁ j₂ r
    have hstep : hilbertProgPermFun k hk j₁ j₂ (n + 1) = (2 * k * (n / (2 * k)) + r'.val) + 1 := by
      simp [hilbertProgPermFun, r, r', Nat.add_assoc]
    rw [hstep, hilbertProgPermFun]
    have hdiv : (2 * k * (n / (2 * k)) + r'.val) / (2 * k) = n / (2 * k) := by
      rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt r'.isLt, add_zero]
    have hmod : (2 * k * (n / (2 * k)) + r'.val) % (2 * k) = r'.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
    have hfin : (⟨(2 * k * (n / (2 * k)) + r'.val) % (2 * k),
        Nat.mod_lt _ hk0⟩ : Fin (2 * k)) = r' := by
      ext
      exact hmod
    rw [hdiv, hfin]
    have hswap : Equiv.swap j₁ j₂ r' = r := Equiv.swap_apply_self j₁ j₂ r
    rw [hswap]
    have hdm := Nat.div_add_mod n (2 * k)
    change 2 * k * (n / (2 * k)) + (n % (2 * k) + 1) = n + 1
    omega

private def hilbertProgEquiv (k : ℕ) (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) : ℕ ≃ ℕ :=
  (hilbertProgPermFun_involutive hk j₁ j₂).toPerm

private lemma hilbertProgEquiv_zero {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) :
    hilbertProgEquiv k hk j₁ j₂ 0 = 0 :=
  rfl

private lemma hilbertProgEquiv_prog_right {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) (m : ℕ) :
    hilbertProgEquiv k hk j₁ j₂ (2 * k * m + (j₂.val + 1)) = 2 * k * m + (j₁.val + 1) := by
  have hk0 : 0 < 2 * k := by omega
  have heq : 2 * k * m + (j₂.val + 1) = (2 * k * m + j₂.val) + 1 := by omega
  change hilbertProgPermFun k hk j₁ j₂ (2 * k * m + (j₂.val + 1)) = 2 * k * m + (j₁.val + 1)
  rw [heq, hilbertProgPermFun]
  have hdiv : (2 * k * m + j₂.val) / (2 * k) = m := by
    rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt j₂.isLt, add_zero]
  have hmod : (2 * k * m + j₂.val) % (2 * k) = j₂.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
  have hfin : (⟨(2 * k * m + j₂.val) % (2 * k), Nat.mod_lt _ hk0⟩ : Fin (2 * k)) = j₂ := by
    ext
    exact hmod
  rw [hdiv, hfin, Equiv.swap_apply_right]

private def hilbertProgSign {k : ℕ} (j₁ j₂ : Fin (2 * k)) : ℕ → ℝ
  | 0 => (-1 : ℝ) ^ (j₁.val + j₂.val)
  | _ + 1 => 1

private lemma hilbertProgSign_sq {k : ℕ} (j₁ j₂ : Fin (2 * k)) (n : ℕ) :
    (hilbertProgSign j₁ j₂ n) ^ 2 = 1 := by
  cases n with
  | zero =>
    dsimp [hilbertProgSign]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  | succ _ =>
    simp [hilbertProgSign]

private lemma hilbertProgSign_comp_equiv {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) (n : ℕ) :
    hilbertProgSign j₁ j₂ (hilbertProgEquiv k hk j₁ j₂ n) = hilbertProgSign j₁ j₂ n := by
  cases n with
  | zero => rfl
  | succ n =>
    change hilbertProgSign j₁ j₂ (hilbertProgPermFun k hk j₁ j₂ (n + 1)) = 1
    dsimp [hilbertProgPermFun]
    rw [← Nat.add_assoc]
    rfl

private noncomputable def hilbertCongrMap (k : ℕ) (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k))
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ hilbertProgSign j₁ j₂ n * x (hilbertProgEquiv k hk j₁ j₂ n), by
    refine memℓp_gen ?_
    have hfun :
        (fun n : ℕ ↦ ‖hilbertProgSign j₁ j₂ n * x (hilbertProgEquiv k hk j₁ j₂ n)‖ ^
          (2 : ℝ≥0∞).toReal) =
          fun n : ℕ ↦ (x (hilbertProgEquiv k hk j₁ j₂ n)) ^ 2 := by
      ext n
      change ‖hilbertProgSign j₁ j₂ n * x (hilbertProgEquiv k hk j₁ j₂ n)‖ ^ (2 : ℝ) = _
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, hilbertProgSign_sq, one_mul]
    rw [hfun]
    exact (hilbertProgEquiv k hk j₁ j₂).summable_iff.mpr (summable_sq_lp_two x)⟩

private lemma hilbertCongrMap_norm {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k))
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖hilbertCongrMap k hk j₁ j₂ x‖ = ‖x‖ := by
  have hsq : ‖hilbertCongrMap k hk j₁ j₂ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← tsum_sq_lp_two, ← tsum_sq_lp_two x]
    have hpt : (fun n : ℕ ↦ ((hilbertCongrMap k hk j₁ j₂ x) n) ^ 2) =
        fun n : ℕ ↦ (x (hilbertProgEquiv k hk j₁ j₂ n)) ^ 2 := by
      ext n
      change (hilbertProgSign j₁ j₂ n * x (hilbertProgEquiv k hk j₁ j₂ n)) ^ 2 = _
      rw [mul_pow, hilbertProgSign_sq, one_mul]
    rw [hpt]
    exact (hilbertProgEquiv k hk j₁ j₂).tsum_eq (fun n ↦ (x n) ^ 2)
  have h1 : 0 ≤ ‖hilbertCongrMap k hk j₁ j₂ x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

private lemma hilbertCongrMap_involutive {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) :
    Function.Involutive (hilbertCongrMap k hk j₁ j₂) := by
  intro x
  ext n
  change hilbertProgSign j₁ j₂ n *
    (hilbertProgSign j₁ j₂ (hilbertProgEquiv k hk j₁ j₂ n) *
      x (hilbertProgEquiv k hk j₁ j₂ (hilbertProgEquiv k hk j₁ j₂ n))) = x n
  have hperm : hilbertProgEquiv k hk j₁ j₂ (hilbertProgEquiv k hk j₁ j₂ n) = n :=
    hilbertProgPermFun_involutive hk j₁ j₂ n
  rw [hilbertProgSign_comp_equiv hk j₁ j₂ n, hperm, ← mul_assoc, ← sq,
    hilbertProgSign_sq, one_mul]

/-- Any two pieces `hilbertCoverSet k j₁` and `hilbertCoverSet k j₂` are congruent via a
surjective linear isometry of $\ell_2(\mathbb{N})$. -/
theorem hilbertCoverSet_congruent {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (2 * k)) :
    ∃ U : (lp (fun _ : ℕ ↦ ℝ) 2) ≃ₗᵢ[ℝ] (lp (fun _ : ℕ ↦ ℝ) 2),
      U '' hilbertCoverSet k j₁ = hilbertCoverSet k j₂ := by
  let U : (lp (fun _ : ℕ ↦ ℝ) 2) ≃ₗᵢ[ℝ] (lp (fun _ : ℕ ↦ ℝ) 2) :=
    { toFun := hilbertCongrMap k hk j₁ j₂
      invFun := hilbertCongrMap k hk j₁ j₂
      left_inv := hilbertCongrMap_involutive hk j₁ j₂
      right_inv := hilbertCongrMap_involutive hk j₁ j₂
      map_add' := fun x y ↦ by
        ext n
        exact mul_add _ _ _
      map_smul' := fun c x ↦ by
        ext n
        change hilbertProgSign j₁ j₂ n * (c * x _) = c * (hilbertProgSign j₁ j₂ n * x _)
        ring
      norm_map' := hilbertCongrMap_norm hk j₁ j₂ }
  refine ⟨U, ?_⟩
  have hmem : ∀ x, U x ∈ hilbertCoverSet k j₂ ↔ x ∈ hilbertCoverSet k j₁ := by
    intro x
    simp only [mem_hilbertCoverSet_iff, U.norm_map]
    refine and_congr_right fun _ ↦ ?_
    have h0 : ((-1 : ℝ) ^ (j₂.val + 1)) * (U x) 0 = ((-1 : ℝ) ^ (j₁.val + 1)) * x 0 := by
      change ((-1 : ℝ) ^ (j₂.val + 1)) *
        (hilbertProgSign j₁ j₂ 0 * x (hilbertProgEquiv k hk j₁ j₂ 0)) = _
      rw [hilbertProgEquiv_zero]
      dsimp [hilbertProgSign]
      rw [← mul_assoc, ← pow_add]
      have hexp : j₂.val + 1 + (j₁.val + j₂.val) = (j₁.val + 1) + 2 * j₂.val := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    have hprog : ∀ m : ℕ,
        (U x) (2 * k * m + (j₂.val + 1)) = x (2 * k * m + (j₁.val + 1)) := by
      intro m
      have hpos : 2 * k * m + (j₂.val + 1) = (2 * k * m + j₂.val) + 1 := by omega
      change hilbertProgSign j₁ j₂ (2 * k * m + (j₂.val + 1)) *
        x (hilbertProgEquiv k hk j₁ j₂ (2 * k * m + (j₂.val + 1))) = _
      rw [hilbertProgEquiv_prog_right hk j₁ j₂ m, hpos]
      simp [hilbertProgSign]
    simp only [h0, hprog]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    refine ⟨U y, ?_, hilbertCongrMap_involutive hk j₁ j₂ y⟩
    have hy' : U (U y) ∈ hilbertCoverSet k j₂ := by
      rwa [show U (U y) = y from hilbertCongrMap_involutive hk j₁ j₂ y]
    exact (hmem (U y)).mp hy'

private lemma sum_alt_signs_even (k : ℕ) :
    (∑ j : Fin (2 * k), (-1 : ℝ) ^ (j.val + 1)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℝ) ^ (i + 1)) (2 * k)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, pow_mul]
      norm_num
    rw [h1, h2]
    ring

private def modDivEquiv {M : ℕ} (hM : 0 < M) : (Fin M × ℕ) ≃ ℕ where
  toFun p := M * p.2 + p.1.val
  invFun n := (⟨n % M, Nat.mod_lt n hM⟩, n / M)
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, q⟩
    ext
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · dsimp only
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]
  right_inv n := by
    dsimp only
    exact Nat.div_add_mod n M

/-- For every $k \ge 1$, the $2k$ pieces `hilbertCoverSet k j` cover the closed unit ball of
$\ell_2(\mathbb{N})$. -/
theorem iUnion_hilbertCoverSet_eq_closedBall {k : ℕ} (hk : 1 ≤ k) :
    (⋃ j : Fin (2 * k), hilbertCoverSet k j) =
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  ext x
  simp only [Set.mem_iUnion, mem_hilbertCoverSet_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨_, hx1, _⟩
    exact hx1
  · intro hx_norm
    by_contra! hnot
    have hstrict : ∀ j : Fin (2 * k),
        1 / 2 - (k : ℝ) * (∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) <
          ((-1 : ℝ) ^ (j.val + 1)) * x 0 :=
      fun j ↦ hnot j hx_norm
    have hne : (Finset.univ : Finset (Fin (2 * k))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt :
        (∑ j : Fin (2 * k),
          (1 / 2 - (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2)) <
        ∑ j : Fin (2 * k), ((-1 : ℝ) ^ (j.val + 1)) * x 0 :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hstrict j
    have hrhs : (∑ j : Fin (2 * k), ((-1 : ℝ) ^ (j.val + 1)) * x 0) = 0 := by
      rw [← Finset.sum_mul, sum_alt_signs_even, zero_mul]
    have hk0 : 0 < 2 * k := by omega
    let e : (Fin (2 * k) × ℕ) ≃ ℕ := modDivEquiv hk0
    have hshift_sum : Summable (fun n : ℕ ↦ (x (n + 1)) ^ 2) :=
      (summable_sq_lp_two x).comp_injective Nat.succ_injective
    have hprod_sum : Summable (fun p : Fin (2 * k) × ℕ ↦ (x (e p + 1)) ^ 2) :=
      e.summable_iff.mpr hshift_sum
    have hpart :
        (∑ j : Fin (2 * k), ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2) =
          ∑' n : ℕ, (x (n + 1)) ^ 2 := by
      have heq_idx : ∀ (j : Fin (2 * k)) (m : ℕ),
          2 * k * m + (j.val + 1) = e (j, m) + 1 := by
        intro j m
        dsimp [e, modDivEquiv]
        omega
      simp_rw [heq_idx]
      rw [← tsum_fintype (L := SummationFilter.unconditional _),
        ← hprod_sum.tsum_prod' (fun j ↦ by
          simpa [heq_idx] using summable_hilbertProg_sq hk j x)]
      exact e.tsum_eq (fun n ↦ (x (n + 1)) ^ 2)
    have hlhs :
        (∑ j : Fin (2 * k),
          (1 / 2 - (k : ℝ) * ∑' m : ℕ, (x (2 * k * m + (j.val + 1))) ^ 2)) =
          (k : ℝ) - (k : ℝ) * ∑' n : ℕ, (x (n + 1)) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_two, ← Finset.mul_sum, hpart]
      ring
    rw [hrhs, hlhs] at hsum_lt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hgt1 : 1 < ∑' n : ℕ, (x (n + 1)) ^ 2 := by
      nlinarith
    have htail_le : (∑' n : ℕ, (x (n + 1)) ^ 2) ≤ ‖x‖ ^ 2 := by
      rw [← tsum_sq_lp_two x, (summable_sq_lp_two x).tsum_eq_zero_add]
      linarith [sq_nonneg (x 0)]
    have hnorm_sq : ‖x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg x]
    linarith

/-- Explicit upper bound
$\sqrt{\frac{1}{2k}\left(1 - \frac{1}{k}\right) +
\frac{1}{2k}\sqrt{\left(1 - \frac{1}{k}\right)^2 + 3}}$
on the radius of any finite-codimensional ball contained in `hilbertCoverSet k j`. -/
noncomputable def hilbertCoverRadiusBound (k : ℕ) : ℝ :=
  Real.sqrt ((1 / (2 * (k : ℝ))) * (1 - 1 / (k : ℝ)) +
    (1 / (2 * (k : ℝ))) * Real.sqrt ((1 - 1 / (k : ℝ)) ^ 2 + 3))

theorem hilbertCoverRadiusBound_def (k : ℕ) :
    hilbertCoverRadiusBound k =
      Real.sqrt ((1 / (2 * (k : ℝ))) * (1 - 1 / (k : ℝ)) +
        (1 / (2 * (k : ℝ))) * Real.sqrt ((1 - 1 / (k : ℝ)) ^ 2 + 3)) := by
  rfl

/-- Supremum $r_k$ of nonnegative radii of finite-codimensional balls contained in the pieces
`hilbertCoverSet k j` ($j \in \mathrm{Fin}(2k)$). -/
noncomputable def hilbertCoverSupRadius (k : ℕ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ j : Fin (2 * k), ContainsFinCodimBall r (hilbertCoverSet k j)}

theorem hilbertCoverSupRadius_def (k : ℕ) :
    hilbertCoverSupRadius k =
      sSup {r : ℝ | 0 ≤ r ∧ ∃ j : Fin (2 * k), ContainsFinCodimBall r (hilbertCoverSet k j)} := by
  rfl

private lemma exists_unit_prog_orth_vec {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k))
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    [FiniteDimensional ℝ ((lp (fun _ : ℕ ↦ ℝ) 2) ⧸ Y)] :
    ∃ v : lp (fun _ : ℕ ↦ ℝ) 2,
      v ∈ subspaceUnitBall Y ∧
        ‖v‖ = 1 ∧
        v 0 = 0 ∧
        (∀ r : ℝ, ‖x₀ + r • v‖ ^ 2 = ‖x₀‖ ^ 2 + r ^ 2) ∧
        (∀ r : ℝ,
          (∑' m : ℕ, ((x₀ + r • v) (2 * k * m + (j.val + 1))) ^ 2) =
            (∑' m : ℕ, (x₀ (2 * k * m + (j.val + 1))) ^ 2) + r ^ 2) := by
  let φ : ℕ → ℕ := fun m ↦ 2 * k * m + (j.val + 1)
  have hφ_inj : Function.Injective φ := hilbertProg_injective hk j
  let d : ℕ := Module.finrank ℝ ((lp (fun _ : ℕ ↦ ℝ) 2) ⧸ Y)
  let embed : (Fin (d + 2) → ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ∑ m : Fin (d + 2),
      (LinearMap.proj m).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ m.val) (1 : ℝ))
  let orth : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ m : Fin (d + 2), (x₀ (φ m.val)) • LinearMap.proj m
  let L : (Fin (d + 2) → ℝ) →ₗ[ℝ] ((lp (fun _ : ℕ ↦ ℝ) 2) ⧸ Y) × ℝ :=
    LinearMap.prod (Y.mkQ.comp embed) orth
  have hdim_lt :
      Module.finrank ℝ (((lp (fun _ : ℕ ↦ ℝ) 2) ⧸ Y) × ℝ) <
        Module.finrank ℝ (Fin (d + 2) → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    change d + 1 < d + 2
    omega
  obtain ⟨α, hα_ker, hα_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim_lt)
  rw [LinearMap.mem_ker] at hα_ker
  have hmkQ : Y.mkQ (embed α) = 0 := congr_arg Prod.fst hα_ker
  have horth : orth α = 0 := congr_arg Prod.snd hα_ker
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := embed α
  have hw_apply : ∀ n : ℕ,
      w n = ∑ m : Fin (d + 2), α m * (if n = φ m.val then (1 : ℝ) else 0) := by
    intro n
    simp only [w, embed, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul]
  have hw_prog : ∀ m : Fin (d + 2), w (φ m.val) = α m := by
    intro m
    rw [hw_apply]
    have hterm : ∀ m' : Fin (d + 2),
        α m' * (if φ m.val = φ m'.val then (1 : ℝ) else 0) =
          if m' = m then α m else 0 := by
      intro m'
      by_cases hm : m' = m
      · subst hm; simp
      · have hne : φ m.val ≠ φ m'.val := fun heq ↦ hm (Fin.ext (hφ_inj heq).symm)
        simp [hm, hne]
    simp_rw [hterm]
    simp
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hα_ne
    ext m
    have hval := congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z (φ m.val)) hw0
    simpa [hw_prog m] using hval
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hwY : w ∈ Y := by
    simpa [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hmkQ
  have hv_ball : v ∈ subspaceUnitBall Y :=
    mem_subspaceUnitBall_iff.mpr ⟨hv_norm.le, Y.smul_mem _ hwY⟩
  have hv_supp : ∀ n : ℕ,
      n ∉ Finset.image (fun m : Fin (d + 2) ↦ φ m.val) Finset.univ → v n = 0 := by
    intro n hn
    have hwn : w n = 0 := by
      rw [hw_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : n ≠ φ m.val := fun heq ↦
        hn (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, heq.symm⟩)
      simp [hne]
    simp [v, lp.coeFn_smul, hwn]
  have hv0 : v 0 = 0 := by
    refine hv_supp 0 fun h0 ↦ ?_
    rcases Finset.mem_image.mp h0 with ⟨m, _, hm0⟩
    dsimp [φ] at hm0
    omega
  have hv_prog_supp : ∀ m : ℕ, d + 2 ≤ m → v (φ m) = 0 := by
    intro m hm
    refine hv_supp (φ m) fun hmem ↦ ?_
    rcases Finset.mem_image.mp hmem with ⟨m', _, hm'⟩
    have heq : m'.val = m := hφ_inj hm'
    omega
  have hv_orth_fin : (∑ m : Fin (d + 2), x₀ (φ m.val) * v (φ m.val)) = 0 := by
    have horth' : (∑ m : Fin (d + 2), x₀ (φ m.val) * α m) = 0 := by
      simpa [orth, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul] using horth
    have hrew : (∑ m : Fin (d + 2), x₀ (φ m.val) * v (φ m.val)) =
        ‖w‖⁻¹ * ∑ m : Fin (d + 2), x₀ (φ m.val) * α m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [v, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hw_prog m]
      ring
    rw [hrew, horth', mul_zero]
  have hv_orth_all : (∑' n : ℕ, x₀ n * v n) = 0 := by
    let S := Finset.image (fun m : Fin (d + 2) ↦ φ m.val) Finset.univ
    rw [tsum_eq_sum (s := S) (fun n hn ↦ by rw [hv_supp n hn, mul_zero]),
      Finset.sum_image (fun m₁ _ m₂ _ heq ↦ Fin.ext (hφ_inj heq)), hv_orth_fin]
  have hv_orth_prog : (∑' m : ℕ, x₀ (φ m) * v (φ m)) = 0 := by
    rw [tsum_eq_sum (s := Finset.range (d + 2))
      (fun m hm ↦ by rw [hv_prog_supp m (not_lt.mp (hm ∘ Finset.mem_range.mpr)), mul_zero]),
      ← Fin.sum_univ_eq_sum_range (fun m ↦ x₀ (φ m) * v (φ m)) (d + 2)]
    exact hv_orth_fin
  have hv_sq_prog : (∑' m : ℕ, (v (φ m)) ^ 2) = 1 := by
    let S := Finset.image (fun m : Fin (d + 2) ↦ φ m.val) Finset.univ
    have hall : (∑' n : ℕ, (v n) ^ 2) = ∑ m : Fin (d + 2), (v (φ m.val)) ^ 2 := by
      rw [tsum_eq_sum (s := S) (fun n hn ↦ by rw [hv_supp n hn, sq, zero_mul]),
        Finset.sum_image (fun m₁ _ m₂ _ heq ↦ Fin.ext (hφ_inj heq))]
    have hprog : (∑' m : ℕ, (v (φ m)) ^ 2) = ∑ m : Fin (d + 2), (v (φ m.val)) ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range (d + 2)) (fun m hm ↦ by
        rw [hv_prog_supp m (not_lt.mp (hm ∘ Finset.mem_range.mpr)), sq, zero_mul]),
        Fin.sum_univ_eq_sum_range (fun m ↦ (v (φ m)) ^ 2) (d + 2)]
    rw [hprog, ← hall, tsum_sq_lp_two v, hv_norm, one_pow]
  refine ⟨v, hv_ball, hv_norm, hv0, fun r ↦ ?_, fun r ↦ ?_⟩
  · have hcross : Summable (fun n : ℕ ↦ 2 * r * (x₀ n * v n)) := by
      refine summable_of_ne_finset_zero
        (s := Finset.image (fun m : Fin (d + 2) ↦ φ m.val) .univ) fun n hn ↦ ?_
      rw [hv_supp n hn, mul_zero, mul_zero]
    rw [← tsum_sq_lp_two (x₀ + r • v), ← tsum_sq_lp_two x₀]
    have hpt : (fun n : ℕ ↦ ((x₀ + r • v) n) ^ 2) =
        fun n : ℕ ↦ ((x₀ n) ^ 2 + 2 * r * (x₀ n * v n)) + r ^ 2 * (v n) ^ 2 := by
      ext n
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpt, ((summable_sq_lp_two x₀).add hcross).tsum_add
      ((summable_sq_lp_two v).mul_left (r ^ 2)),
      (summable_sq_lp_two x₀).tsum_add hcross, tsum_mul_left, hv_orth_all, mul_zero,
      add_zero, tsum_mul_left, tsum_sq_lp_two v, hv_norm, one_pow, mul_one]
  · have hcross_p : Summable (fun m : ℕ ↦ 2 * r * (x₀ (φ m) * v (φ m))) := by
      refine summable_of_ne_finset_zero (s := Finset.range (d + 2)) fun m hm ↦ ?_
      rw [hv_prog_supp m (not_lt.mp (hm ∘ Finset.mem_range.mpr)), mul_zero, mul_zero]
    have hpt : (fun m : ℕ ↦ ((x₀ + r • v) (φ m)) ^ 2) =
        fun m : ℕ ↦ ((x₀ (φ m)) ^ 2 + 2 * r * (x₀ (φ m) * v (φ m))) + r ^ 2 * (v (φ m)) ^ 2 := by
      ext m
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpt, ((summable_hilbertProg_sq hk j x₀).add hcross_p).tsum_add
      ((summable_hilbertProg_sq hk j v).mul_left (r ^ 2)),
      (summable_hilbertProg_sq hk j x₀).tsum_add hcross_p, tsum_mul_left, hv_orth_prog,
      mul_zero, add_zero, tsum_mul_left, hv_sq_prog, mul_one]

private lemma radius_le_bound_of_section_ineq {k : ℕ} (hk : 1 ≤ k) {r s₀ : ℝ} (hr : 0 ≤ r)
    (hs₀_r : s₀ ^ 2 + r ^ 2 ≤ 1) (hkr : (k : ℝ) * r ^ 2 - 1 / 2 ≤ -s₀) :
    r ≤ hilbertCoverRadiusBound k := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := by linarith
  set u : ℝ := r ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg r
  have hquad : (k : ℝ) ^ 2 * u ^ 2 - ((k : ℝ) - 1) * u - 3 / 4 ≤ 0 := by
    rcases le_or_gt 0 ((k : ℝ) * u - 1 / 2) with hpos | hneg
    · have hsq : ((k : ℝ) * u - 1 / 2) ^ 2 ≤ s₀ ^ 2 := by nlinarith
      nlinarith [hs₀_r]
    · have hku_nn : 0 ≤ (k : ℝ) * u := mul_nonneg hk_pos.le hu_nn
      have hk1_u : 0 ≤ ((k : ℝ) - 1) * u := mul_nonneg (by linarith) hu_nn
      nlinarith
  set b : ℝ := (1 / (2 * (k : ℝ))) * (1 - 1 / (k : ℝ))
  set S : ℝ := Real.sqrt ((1 - 1 / (k : ℝ)) ^ 2 + 3)
  have hS_sq : S ^ 2 = (1 - 1 / (k : ℝ)) ^ 2 + 3 := Real.sq_sqrt (by positivity)
  have hcomplete : (u - b) ^ 2 ≤ ((1 / (2 * (k : ℝ))) * S) ^ 2 := by
    have hk4_pos : 0 < 4 * (k : ℝ) ^ 4 := by positivity
    suffices hmul :
        4 * (k : ℝ) ^ 4 * (u - b) ^ 2 ≤ 4 * (k : ℝ) ^ 4 * ((1 / (2 * (k : ℝ))) * S) ^ 2 by
      exact le_of_mul_le_mul_left hmul hk4_pos
    have hlhs : 4 * (k : ℝ) ^ 4 * (u - b) ^ 2 =
        4 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 * u ^ 2 - ((k : ℝ) - 1) * u - 3 / 4) +
          (3 * (k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2) := by
      dsimp [b]
      field_simp
      ring
    have hrhs : 4 * (k : ℝ) ^ 4 * ((1 / (2 * (k : ℝ))) * S) ^ 2 =
        3 * (k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2 := by
      rw [mul_pow, hS_sq]
      field_simp
      ring
    rw [hlhs, hrhs]
    have hk2_nn : 0 ≤ 4 * (k : ℝ) ^ 2 := by positivity
    have hprod_le :
        4 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 * u ^ 2 - ((k : ℝ) - 1) * u - 3 / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk2_nn hquad
    linarith
  have hS_nn : 0 ≤ (1 / (2 * (k : ℝ))) * S := by positivity
  have hu_le : u ≤ b + (1 / (2 * (k : ℝ))) * S := by nlinarith
  rw [← Real.sqrt_sq hr, hilbertCoverRadiusBound_def]
  exact Real.sqrt_le_sqrt hu_le

/-- Every finite-codimensional ball of nonnegative radius $r$ contained in `hilbertCoverSet k j`
($k \ge 1$) satisfies $r \le \mathrm{hilbertCoverRadiusBound}\ k$. -/
theorem radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 ≤ r) {j : Fin (2 * k)}
    (h : ContainsFinCodimBall r (hilbertCoverSet k j)) :
    r ≤ hilbertCoverRadiusBound k := by
  rw [containsFinCodimBall_def] at h
  rcases h with ⟨x₀, _, Y, hquot, hsub⟩
  obtain ⟨v, hv_ball, _, hv0, hnorm_rv, hprog_rv⟩ := exists_unit_prog_orth_vec hk j x₀ Y
  have hmem_rv : x₀ + r • v ∈ hilbertCoverSet k j := hsub v hv_ball
  rw [mem_hilbertCoverSet_iff] at hmem_rv
  rcases hmem_rv with ⟨hrv_norm, hrv_ineq⟩
  set s₀ : ℝ := ((-1 : ℝ) ^ (j.val + 1)) * x₀ 0
  have hs₀_sq : s₀ ^ 2 = (x₀ 0) ^ 2 := by
    dsimp [s₀]
    rw [mul_pow, ← pow_mul, mul_comm (j.val + 1) 2, pow_mul]
    norm_num
  have hs₀_r_le : s₀ ^ 2 + r ^ 2 ≤ 1 := by
    have hx₀_0_le : (x₀ 0) ^ 2 ≤ ‖x₀‖ ^ 2 := by
      rw [← tsum_sq_lp_two x₀, (summable_sq_lp_two x₀).tsum_eq_zero_add]
      have htail : 0 ≤ ∑' n : ℕ, (x₀ (n + 1)) ^ 2 :=
        tsum_nonneg fun n : ℕ ↦ sq_nonneg (x₀ (n + 1))
      linarith
    have hrv_sq : ‖x₀ + r • v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x₀ + r • v)]
    linarith [hs₀_sq, hnorm_rv r]
  have hkr_le : (k : ℝ) * r ^ 2 - 1 / 2 ≤ -s₀ := by
    have hxrv0 : ((x₀ + r • v : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) 0 = x₀ 0 := by
      change x₀ 0 + r * v 0 = x₀ 0
      simp [hv0]
    rw [hxrv0, hprog_rv r] at hrv_ineq
    have hx₀_prog_nn : 0 ≤ ∑' m : ℕ, (x₀ (2 * k * m + (j.val + 1))) ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have hkx : 0 ≤ (k : ℝ) * ∑' m : ℕ, (x₀ (2 * k * m + (j.val + 1))) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg k) hx₀_prog_nn
    linarith
  exact radius_le_bound_of_section_ineq hk hr hs₀_r_le hkr_le

private lemma zero_mem_hilbertCoverRadii {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) ∈
      {r : ℝ | 0 ≤ r ∧ ∃ j : Fin (2 * k), ContainsFinCodimBall r (hilbertCoverSet k j)} := by
  refine ⟨le_rfl, ⟨0, by omega⟩, ?_⟩
  rw [containsFinCodimBall_def]
  refine ⟨0, ?_, ⊤, inferInstance, fun y _ ↦ ?_⟩
  · rw [mem_hilbertCoverSet_iff]
    simp
  · rw [zero_smul, add_zero, mem_hilbertCoverSet_iff]
    simp

/-- For every $k \in \mathbb{N}$, the supremal radius `hilbertCoverSupRadius k` is nonnegative. -/
theorem hilbertCoverSupRadius_nonneg (k : ℕ) : 0 ≤ hilbertCoverSupRadius k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hilbertCoverSupRadius_def]
  · refine le_csSup ⟨hilbertCoverRadiusBound k, ?_⟩ (zero_mem_hilbertCoverRadii hk)
    rintro r ⟨hr, j, hj⟩
    exact radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall hk hr hj

/-- For every $k \ge 1$, the pieces `hilbertCoverSet k j` contain a ball of strictly positive
radius around the origin, so `0 < hilbertCoverSupRadius k` (establishing positive-radius
non-vacuity of the supremum). -/
theorem hilbertCoverSupRadius_pos {k : ℕ} (hk : 1 ≤ k) : 0 < hilbertCoverSupRadius k := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let δ : ℝ := 1 / (4 * (k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let j₀ : Fin (2 * k) := ⟨0, by omega⟩
  have hδ_mem :
      δ ∈ {r : ℝ | 0 ≤ r ∧ ∃ j : Fin (2 * k), ContainsFinCodimBall r (hilbertCoverSet k j)} := by
    refine ⟨hδ_pos.le, j₀, ?_⟩
    rw [containsFinCodimBall_def]
    refine ⟨0, by simp [mem_hilbertCoverSet_iff], ⊤, inferInstance, fun y hy ↦ ?_⟩
    rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, -⟩
    rw [zero_add, mem_hilbertCoverSet_iff]
    let z : lp (fun _ : ℕ ↦ ℝ) 2 := δ • y
    have hz_norm_le : ‖z‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact mul_le_of_le_one_right hδ_pos.le hy_norm
    refine ⟨hz_norm_le.trans (by linarith), ?_⟩
    have hz0_le : ((-1 : ℝ) ^ (j₀.val + 1)) * z 0 ≤ 1 / 4 := by
      have habs : |((-1 : ℝ) ^ (j₀.val + 1)) * z 0| = ‖z 0‖ := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.norm_eq_abs]
      calc
        ((-1 : ℝ) ^ (j₀.val + 1)) * z 0 ≤ |((-1 : ℝ) ^ (j₀.val + 1)) * z 0| := le_abs_self _
        _ = ‖z 0‖ := habs
        _ ≤ ‖z‖ := lp.norm_apply_le_norm (p := 2) (by norm_num) z 0
        _ ≤ 1 / 4 := hz_norm_le.trans hδ_le_quarter
    let φ : ℕ → ℕ := fun m ↦ 2 * k * m + (j₀.val + 1)
    have hprog_le : (∑' m : ℕ, (z (φ m)) ^ 2) ≤ ‖z‖ ^ 2 := by
      refine le_of_tendsto (summable_hilbertProg_sq hk j₀ z).hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall fun N ↦ ?_)
      rw [← Finset.sum_image (f := fun n ↦ (z n) ^ 2) (g := φ)
        (fun m₁ _ m₂ _ h ↦ hilbertProg_injective hk j₀ h), ← tsum_sq_lp_two z]
      exact (summable_sq_lp_two z).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hkz_le : (k : ℝ) * (∑' m : ℕ, (z (φ m)) ^ 2) ≤ 1 / 16 := by
      have hz_sq : ‖z‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg z]
      have hkδ_sq : (k : ℝ) * δ ^ 2 = 1 / (16 * (k : ℝ)) := by
        dsimp [δ]
        field_simp
        ring
      have h16k : 1 / (16 * (k : ℝ)) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hkmul := mul_le_mul_of_nonneg_left (hprog_le.trans hz_sq) (Nat.cast_nonneg k)
      linarith
    linarith
  refine hδ_pos.trans_le (le_csSup ⟨hilbertCoverRadiusBound k, ?_⟩ hδ_mem)
  rintro r ⟨hr, j, hj⟩
  exact radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall hk hr hj

/-- For every $k \ge 1$, the supremum `hilbertCoverSupRadius k` of finite-codimensional ball radii
in the pieces `hilbertCoverSet k j` is bounded above by `hilbertCoverRadiusBound k`. -/
theorem hilbertCoverSupRadius_le_hilbertCoverRadiusBound {k : ℕ} (hk : 1 ≤ k) :
    hilbertCoverSupRadius k ≤ hilbertCoverRadiusBound k := by
  rw [hilbertCoverSupRadius_def]
  refine csSup_le ⟨0, zero_mem_hilbertCoverRadii hk⟩ ?_
  rintro r ⟨hr, j, hj⟩
  exact radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall hk hr hj

/-- At $k = 1$, the explicit upper bound satisfies
$\mathrm{hilbertCoverRadiusBound}\ 1 = \sqrt{\sqrt{3} / 2} < 1$. -/
theorem hilbertCoverRadiusBound_one_lt_one : hilbertCoverRadiusBound 1 < 1 := by
  have heq : hilbertCoverRadiusBound 1 = Real.sqrt (Real.sqrt 3 / 2) := by
    rw [hilbertCoverRadiusBound_def]
    congr 1
    norm_num
    ring_nf
  rw [heq]
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  have hlt1 : Real.sqrt 3 / 2 < 1 := by linarith
  calc
    Real.sqrt (Real.sqrt 3 / 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by positivity) hlt1
    _ = 1 := Real.sqrt_one

/-- For $k = 1$, the two congruent closed convex pieces covering $B_{\ell_2}$ have supremal
finite-codimensional ball radius strictly less than $1$. -/
theorem hilbertCoverSupRadius_one_lt_one : hilbertCoverSupRadius 1 < 1 :=
  (hilbertCoverSupRadius_le_hilbertCoverRadiusBound le_rfl).trans_lt
    hilbertCoverRadiusBound_one_lt_one

/-- As $k \to \infty$, the upper bound `hilbertCoverRadiusBound k` converges to $0$. -/
theorem tendsto_hilbertCoverRadiusBound_atTop :
    Filter.Tendsto hilbertCoverRadiusBound Filter.atTop (nhds 0) := by
  have h1k : Filter.Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h12k : Filter.Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ))) Filter.atTop (nhds 0) := by
    have hrew : (fun k : ℕ ↦ 1 / (2 * (k : ℝ))) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / (k : ℝ)) := by
      ext k
      ring
    rw [hrew]
    simpa using h1k.const_mul (1 / 2 : ℝ)
  have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / (k : ℝ)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h1k
  have hinner :
      Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((1 - 1 / (k : ℝ)) ^ 2 + 3)) Filter.atTop
        (nhds (Real.sqrt ((1 - 0) ^ 2 + 3))) :=
    (Real.continuous_sqrt.tendsto _).comp ((hsub.pow 2).add tendsto_const_nhds)
  have hrad :
      Filter.Tendsto
        (fun k : ℕ ↦ (1 / (2 * (k : ℝ))) * (1 - 1 / (k : ℝ)) +
          (1 / (2 * (k : ℝ))) * Real.sqrt ((1 - 1 / (k : ℝ)) ^ 2 + 3))
        Filter.atTop (nhds 0) := by
    simpa using (h12k.mul hsub).add (h12k.mul hinner)
  have hsqrt :
      Filter.Tendsto hilbertCoverRadiusBound Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hrad
  simpa using hsqrt

/-- As $k \to \infty$, the supremum `hilbertCoverSupRadius k` of finite-codimensional ball radii
in the $2k$-piece congruent closed convex cover of $B_{\ell_2}$ converges to $0$. -/
theorem tendsto_hilbertCoverSupRadius_atTop :
    Filter.Tendsto hilbertCoverSupRadius Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_hilbertCoverRadiusBound_atTop
    (Filter.Eventually.of_forall hilbertCoverSupRadius_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact hilbertCoverSupRadius_le_hilbertCoverRadiusBound hk

/-! ### Finite closed convex coverings of $B_{c_0}$ contain a radius-$1$ ball -/

private lemma hasSum_norm_lp_one (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    HasSum (fun n : ℕ ↦ ‖a n‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := 1) (by norm_num) a

private noncomputable def c0ToWeakDual :
    C₀(ℕ, ℝ) →ₗ[ℝ] WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) where
  toFun x := StrongDual.toWeakDual
    ((ContinuousLinearMap.apply ℝ ℝ x).comp
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' x y := by
    apply WeakDual.toStrongDual.injective
    ext a
    simp
  map_smul' c x := by
    apply WeakDual.toStrongDual.injective
    ext a
    simp

private lemma c0ToWeakDual_apply (x : C₀(ℕ, ℝ)) (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    c0ToWeakDual x a = ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ a x :=
  rfl

private lemma summable_lp_one_mul_bdd (a : lp (fun _ : ℕ ↦ ℝ) 1) {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 1) :
    Summable (fun n : ℕ ↦ a n * c n) := by
  refine Summable.of_norm_bounded (hasSum_norm_lp_one a).summable fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs (c n)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hc n)

private noncomputable def unitSeqToWeakDual (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun a ↦ ∑' n : ℕ, a n * c n
        map_add' := fun a b ↦ by
          have hpt : (fun n : ℕ ↦ ((a + b : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) n * c n) =
              fun n : ℕ ↦ a n * c n + b n * c n := by
            ext n
            exact add_mul (a n) (b n) (c n)
          rw [hpt]
          exact (summable_lp_one_mul_bdd a hc).tsum_add (summable_lp_one_mul_bdd b hc)
        map_smul' := fun r a ↦ by
          have hpt : (fun n : ℕ ↦ ((r • a : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) n * c n) =
              fun n : ℕ ↦ r * (a n * c n) := by
            ext n
            exact mul_assoc r (a n) (c n)
          rw [hpt, tsum_mul_left, RingHom.id_apply, smul_eq_mul] }
      1
      (fun a ↦ by
        have hsum_norm : Summable (fun n : ℕ ↦ ‖a n * c n‖) :=
          (summable_lp_one_mul_bdd a hc).norm
        calc
          ‖∑' n : ℕ, a n * c n‖ ≤ ∑' n : ℕ, ‖a n * c n‖ :=
            norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' n : ℕ, ‖a n‖ := by
            refine hsum_norm.tsum_le_tsum (fun n ↦ ?_) (hasSum_norm_lp_one a).summable
            rw [norm_mul, Real.norm_eq_abs (c n)]
            exact mul_le_of_le_one_right (norm_nonneg _) (hc n)
          _ = 1 * ‖a‖ := by rw [(hasSum_norm_lp_one a).tsum_eq, one_mul])

private lemma unitSeqToWeakDual_apply (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1)
    (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    unitSeqToWeakDual c hc a = ∑' n : ℕ, a n * c n :=
  rfl

private lemma weakDual_lp_one_ext {w₁ w₂ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (h : ∀ a : lp (fun _ : ℕ ↦ ℝ) 1, w₁ a = w₂ a) : w₁ = w₂ :=
  WeakDual.toStrongDual.injective (ContinuousLinearMap.ext h)

private lemma unitSeqToWeakDual_eq_c0ToWeakDual (x : C₀(ℕ, ℝ)) (hx : ∀ n, |x n| ≤ 1) :
    unitSeqToWeakDual (fun n ↦ x n) hx = c0ToWeakDual x := by
  refine weakDual_lp_one_ext fun a ↦ ?_
  rw [unitSeqToWeakDual_apply, c0ToWeakDual_apply, ZeroAtInftyContinuousMap.dualEquiv_apply]

private lemma tendsto_unitSeqToWeakDual {c : ℕ → ℕ → ℝ} (hc : ∀ M n, |c M n| ≤ 1)
    {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (hlim : ∀ n, Filter.Tendsto (fun M ↦ c M n) Filter.atTop (nhds (g n))) :
    Filter.Tendsto (fun M ↦ unitSeqToWeakDual (c M) (hc M)) Filter.atTop
      (nhds (unitSeqToWeakDual g hg)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro a
  change Filter.Tendsto (fun M ↦ ∑' n : ℕ, a n * c M n) Filter.atTop
    (nhds (∑' n : ℕ, a n * g n))
  refine tendsto_tsum_of_dominated_convergence (hasSum_norm_lp_one a).summable
    (fun n ↦ (hlim n).const_mul (a n)) (Filter.Eventually.of_forall fun M n ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (c M n)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hc M n)

private def signBool (t : Bool) : ℝ :=
  if t then 1 else -1

private lemma abs_signBool (t : Bool) : |signBool t| = 1 := by
  cases t <;> simp [signBool]

private noncomputable def cantorWeakMap (b : ℕ → Bool) :
    WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  unitSeqToWeakDual (fun n ↦ signBool (b n)) fun n ↦ (abs_signBool (b n)).le

private lemma continuous_cantorWeakMap : Continuous cantorWeakMap := by
  refine WeakDual.continuous_of_continuous_eval fun a ↦ ?_
  change Continuous fun b : ℕ → Bool ↦ ∑' n : ℕ, a n * signBool (b n)
  refine continuous_tsum
    (fun n ↦ continuous_const.mul
      ((continuous_of_discreteTopology (f := signBool)).comp (continuous_apply n)))
    (hasSum_norm_lp_one a).summable fun n b ↦ ?_
  rw [norm_mul, Real.norm_eq_abs (signBool (b n)), abs_signBool, mul_one]

/-- Every finite covering of the closed unit ball $B_{c_0}$ of $c_0(\mathbb{N}) = C_0(\mathbb{N},
\mathbb{R})$ by closed convex sets contains at least one piece with a finite-codimensional ball of
radius $1$. -/
theorem exists_containsFinCodimBall_one_of_c0_closedBall_eq_iUnion {k : ℕ}
    {A : Fin k → Set C₀(ℕ, ℝ)} (hA_conv : ∀ j, Convex ℝ (A j))
    (hA_closed : ∀ j, IsClosed (A j))
    (hcov : Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 = ⋃ j, A j) :
    ∃ j : Fin k, ContainsFinCodimBall 1 (A j) := by
  let K : Fin k → Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
    fun j ↦ closure (c0ToWeakDual '' A j)
  have hK_closed : ∀ j : Fin k, IsClosed (K j) := fun _ ↦ isClosed_closure
  have hK_conv : ∀ j : Fin k, Convex ℝ (K j) :=
    fun j ↦ ((hA_conv j).linear_image c0ToWeakDual).closure
  have hcantor_cov : ∀ b : ℕ → Bool, cantorWeakMap b ∈ ⋃ j : Fin k, K j := by
    intro b
    let trunc : ℕ → C₀(ℕ, ℝ) := fun M ↦
      ∑ n ∈ Finset.range M, ZeroAtInftyContinuousMap.single n (signBool (b n))
    have htrunc_apply : ∀ M n, trunc M n = if n < M then signBool (b n) else 0 := by
      intro M n
      simp [trunc, Finset.mem_range]
    have htrunc_abs : ∀ M n, |trunc M n| ≤ 1 := by
      intro M n
      rw [htrunc_apply]
      split_ifs
      · exact (abs_signBool (b n)).le
      · norm_num
    have htrunc_mem_union : ∀ M : ℕ, c0ToWeakDual (trunc M) ∈ ⋃ j : Fin k, K j := by
      intro M
      have hnorm : ‖trunc M‖ ≤ 1 := by
        rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
        intro n
        simpa [Real.norm_eq_abs] using htrunc_abs M n
      have hball : trunc M ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
      rw [hcov, Set.mem_iUnion] at hball
      rcases hball with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, subset_closure ⟨trunc M, hj, rfl⟩⟩
    have htend :
        Filter.Tendsto (fun M ↦ c0ToWeakDual (trunc M)) Filter.atTop
          (nhds (cantorWeakMap b)) := by
      have heq : (fun M ↦ c0ToWeakDual (trunc M)) =
          fun M ↦ unitSeqToWeakDual (fun n ↦ trunc M n) (htrunc_abs M) := by
        ext M : 1
        exact (unitSeqToWeakDual_eq_c0ToWeakDual (trunc M) (htrunc_abs M)).symm
      rw [heq]
      refine tendsto_unitSeqToWeakDual htrunc_abs (fun n ↦ (abs_signBool (b n)).le) fun n ↦ ?_
      refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun M hM ↦ ?_
      rw [htrunc_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot]
    exact (isClosed_iUnion_of_finite hK_closed).mem_of_tendsto htend
      (Filter.Eventually.of_forall htrunc_mem_union)
  have hpre_closed : ∀ j : Fin k, IsClosed (cantorWeakMap ⁻¹' (K j)) :=
    fun j ↦ (hK_closed j).preimage continuous_cantorWeakMap
  have hpre_univ : (⋃ j : Fin k, cantorWeakMap ⁻¹' (K j)) = Set.univ := by
    ext b
    simpa using hcantor_cov b
  obtain ⟨j, b₀, hb₀_int⟩ := nonempty_interior_of_iUnion_of_closed hpre_closed hpre_univ
  rw [mem_interior_iff_mem_nhds, nhds_pi, Filter.mem_pi] at hb₀_int
  rcases hb₀_int with ⟨I, hIfin, t, ht_nhds, hpi_sub⟩
  let N : ℕ := hIfin.toFinset.sup id + 1
  have hcyl : ∀ b : ℕ → Bool, (∀ n < N, b n = b₀ n) → cantorWeakMap b ∈ K j := by
    intro b hb
    apply hpi_sub
    intro n hnI
    have hn_lt : n < N := by
      have hn_mem : n ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hnI
      have hn_le : n ≤ hIfin.toFinset.sup id := Finset.le_sup (f := id) hn_mem
      omega
    rw [hb n hn_lt]
    exact mem_of_mem_nhds (ht_nhds n)
  let x₀ : C₀(ℕ, ℝ) :=
    ∑ n ∈ Finset.range N, ZeroAtInftyContinuousMap.single n (signBool (b₀ n))
  have hx₀_apply : ∀ n : ℕ, x₀ n = if n < N then signBool (b₀ n) else 0 := by
    intro n
    simp [x₀, Finset.mem_range]
  let restrictFin : C₀(ℕ, ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y i ↦ y i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Y : Submodule ℝ C₀(ℕ, ℝ) := LinearMap.ker restrictFin
  have hY_codim : FiniteDimensional ℝ (C₀(ℕ, ℝ) ⧸ Y) :=
    Module.Finite.equiv restrictFin.quotKerEquivRange.symm
  have hmixed_bdd : ∀ {z : ℕ → ℝ}, (∀ n, |z n| ≤ 1) → ∀ (L : ℕ) (bt : ℕ → Bool) (n : ℕ),
      |if n < L then z n else signBool (bt n)| ≤ 1 := by
    intro z hz L bt n
    split_ifs
    · exact hz n
    · exact (abs_signBool (bt n)).le
  have hmixed_mem : ∀ (z : ℕ → ℝ) (hz_bdd : ∀ n, |z n| ≤ 1)
      (_ : ∀ n < N, z n = signBool (b₀ n)) (M : ℕ) (bt : ℕ → Bool),
      unitSeqToWeakDual (fun n ↦ if n < N + M then z n else signBool (bt n))
        (hmixed_bdd hz_bdd (N + M) bt) ∈ K j := by
    intro z hz_bdd hz_init M
    induction M with
    | zero =>
      intro bt
      let b' : ℕ → Bool := fun n ↦ if n < N then b₀ n else bt n
      have hb'_init : ∀ n < N, b' n = b₀ n := fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
      have heq_w :
          unitSeqToWeakDual (fun n ↦ if n < N + 0 then z n else signBool (bt n))
            (hmixed_bdd hz_bdd (N + 0) bt) = cantorWeakMap b' := by
        refine weakDual_lp_one_ext fun a ↦ ?_
        rw [unitSeqToWeakDual_apply, cantorWeakMap, unitSeqToWeakDual_apply]
        refine tsum_congr fun n ↦ congr_arg (a n * ·) ?_
        by_cases hn : n < N
        · simp [b', hn, hz_init n hn]
        · simp [b', hn]
      rw [heq_w]
      exact hcyl b' hb'_init
    | succ M ih =>
      intro bt
      classical
      let bt₁ : ℕ → Bool := Function.update bt (N + M) true
      let bt₂ : ℕ → Bool := Function.update bt (N + M) false
      let u : ℝ := z (N + M)
      have hu_bounds : -1 ≤ u ∧ u ≤ 1 := abs_le.mp (hz_bdd (N + M))
      let α₁ : ℝ := (1 + u) / 2
      let α₂ : ℝ := (1 - u) / 2
      have hα₁ : 0 ≤ α₁ := by dsimp [α₁]; linarith
      have hα₂ : 0 ≤ α₂ := by dsimp [α₂]; linarith
      have hα_sum : α₁ + α₂ = 1 := by dsimp [α₁, α₂]; ring
      let w₁ := unitSeqToWeakDual (fun n ↦ if n < N + M then z n else signBool (bt₁ n))
        (hmixed_bdd hz_bdd (N + M) bt₁)
      let w₂ := unitSeqToWeakDual (fun n ↦ if n < N + M then z n else signBool (bt₂ n))
        (hmixed_bdd hz_bdd (N + M) bt₂)
      have hw_comb : α₁ • w₁ + α₂ • w₂ ∈ K j :=
        hK_conv j (ih bt₁) (ih bt₂) hα₁ hα₂ hα_sum
      have heq_step :
          unitSeqToWeakDual (fun n ↦ if n < N + (M + 1) then z n else signBool (bt n))
            (hmixed_bdd hz_bdd (N + (M + 1)) bt) = α₁ • w₁ + α₂ • w₂ := by
        refine weakDual_lp_one_ext fun a ↦ ?_
        let c₁ : ℕ → ℝ := fun n ↦ if n < N + M then z n else signBool (bt₁ n)
        let c₂ : ℕ → ℝ := fun n ↦ if n < N + M then z n else signBool (bt₂ n)
        have hc₁ : ∀ n, |c₁ n| ≤ 1 := hmixed_bdd hz_bdd (N + M) bt₁
        have hc₂ : ∀ n, |c₂ n| ≤ 1 := hmixed_bdd hz_bdd (N + M) bt₂
        have hrhs : (α₁ • w₁ + α₂ • w₂) a =
            α₁ * (∑' n : ℕ, a n * c₁ n) + α₂ * (∑' n : ℕ, a n * c₂ n) := rfl
        rw [hrhs, ← tsum_mul_left, ← tsum_mul_left,
          ← ((summable_lp_one_mul_bdd a hc₁).mul_left α₁).tsum_add
            ((summable_lp_one_mul_bdd a hc₂).mul_left α₂),
          unitSeqToWeakDual_apply]
        refine tsum_congr fun n ↦ ?_
        by_cases hlt : n < N + M
        · have hlt' : n < N + (M + 1) := by omega
          simp only [c₁, c₂, hlt, hlt', ↓reduceIte]
          calc
            a n * z n = (α₁ + α₂) * (a n * z n) := by rw [hα_sum, one_mul]
            _ = α₁ * (a n * z n) + α₂ * (a n * z n) := add_mul _ _ _
        · by_cases heq_n : n = N + M
          · subst heq_n
            have hlt' : N + M < N + (M + 1) := by omega
            simp only [c₁, c₂, hlt, hlt', ↓reduceIte, bt₁, bt₂, Function.update_self, signBool]
            dsimp [α₁, α₂, u]
            ring
          · have hlt' : ¬ n < N + (M + 1) := by omega
            simp only [c₁, c₂, hlt, hlt', ↓reduceIte, bt₁, bt₂, Function.update_of_ne heq_n]
            calc
              a n * signBool (bt n) = (α₁ + α₂) * (a n * signBool (bt n)) := by
                rw [hα_sum, one_mul]
              _ = α₁ * (a n * signBool (bt n)) + α₂ * (a n * signBool (bt n)) := add_mul _ _ _
      rwa [heq_step]
  have hmem_Aj : ∀ y ∈ subspaceUnitBall Y, x₀ + y ∈ A j := by
    intro y hy
    rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, hyY⟩
    have hy_zero : ∀ n < N, y n = 0 := fun n hn ↦ congr_fun hyY ⟨n, hn⟩
    have hxy_abs : ∀ n : ℕ, |(x₀ + y) n| ≤ 1 := by
      intro n
      change |x₀ n + y n| ≤ 1
      rw [hx₀_apply]
      by_cases hn : n < N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, hy_zero n hn, add_zero, abs_signBool]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_add]
        simpa [Real.norm_eq_abs] using (ZeroAtInftyContinuousMap.norm_le zero_le_one).mp hy_norm n
    have hxy_init : ∀ n < N, (x₀ + y) n = signBool (b₀ n) := by
      intro n hn
      change x₀ n + y n = signBool (b₀ n)
      rw [hx₀_apply, ite_eq_left_iff.mpr fun h ↦ absurd hn h, hy_zero n hn, add_zero]
    have hxy_in_Kj : c0ToWeakDual (x₀ + y) ∈ K j := by
      let bt₀ : ℕ → Bool := fun _ ↦ false
      let seqM : ℕ → ℕ → ℝ := fun M n ↦ if n < N + M then (x₀ + y) n else signBool (bt₀ n)
      have hseq_bdd : ∀ M n, |seqM M n| ≤ 1 := fun M ↦ hmixed_bdd hxy_abs (N + M) bt₀
      have hseq_mem : ∀ M : ℕ, unitSeqToWeakDual (seqM M) (hseq_bdd M) ∈ K j :=
        fun M ↦ hmixed_mem (fun n ↦ (x₀ + y) n) hxy_abs hxy_init M bt₀
      have htend :
          Filter.Tendsto (fun M ↦ unitSeqToWeakDual (seqM M) (hseq_bdd M)) Filter.atTop
            (nhds (c0ToWeakDual (x₀ + y))) := by
        rw [← unitSeqToWeakDual_eq_c0ToWeakDual (x₀ + y) hxy_abs]
        refine tendsto_unitSeqToWeakDual hseq_bdd hxy_abs fun n ↦ ?_
        refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun M hM ↦ ?_
        dsimp [seqM]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot
      exact (hK_closed j).mem_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
    by_contra hnot_Aj
    obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point (hA_conv j) (hA_closed j) hnot_Aj
    let a₀ : lp (fun _ : ℕ ↦ ℝ) 1 := (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm Λ
    have ha₀_eval : ∀ x : C₀(ℕ, ℝ), c0ToWeakDual x a₀ = Λ x := by
      intro x
      rw [c0ToWeakDual_apply, LinearIsometryEquiv.apply_symm_apply]
    let H_u : Set (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := {w | w a₀ ≤ u}
    have hHu_closed : IsClosed H_u :=
      isClosed_le (WeakDual.eval_continuous a₀) continuous_const
    have himg_sub : c0ToWeakDual '' A j ⊆ H_u := by
      rintro _ ⟨x, hxA, rfl⟩
      change c0ToWeakDual x a₀ ≤ u
      rw [ha₀_eval]
      exact (hΛ_lt x hxA).le
    have hKj_sub : K j ⊆ H_u := hHu_closed.closure_subset_iff.mpr himg_sub
    have hle_u : Λ (x₀ + y) ≤ u := by
      rw [← ha₀_eval]
      exact hKj_sub hxy_in_Kj
    linarith
  refine ⟨j, ?_⟩
  rw [containsFinCodimBall_def]
  refine ⟨x₀, ?_, Y, hY_codim, fun y hy ↦ ?_⟩
  · simpa using hmem_Aj 0 (zero_mem_subspaceUnitBall Y)
  · rw [one_smul]
    exact hmem_Aj y hy

end Papers.arxiv_2406_17373
