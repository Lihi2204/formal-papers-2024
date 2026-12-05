module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00576.Defs

/-!
# Online Lipschitz-Convex Extensibility and Nonsmooth Transfer (`arXiv:2406.00576v1`)

Online downward-shifted max-affine extension of `η`-approximate first-order oracle responses and
the universal black-box transfer theorem for `M`-Lipschitz convex optimization over `ℱ⁰(M, R)`
from Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu,
*A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
(`arXiv:2406.00576v1`), formalized under standard Lean axioms.

## Main declarations

- **Pointwise maximum upgrade**: `finalLipschitzExt`, `convexOn_finalLipschitzExt`,
  `isMLipschitz_finalLipschitzExt`, `isMLipschitzOn_finalLipschitzExt`, `lemma_finalFunc`,
  `lemma_finalFunc_onBall`.
- **Causal downward-shifted max-affine filter**: `lipExtFilter`, `lipExtShift`, `lipExtFt`,
  `lipExtPairs`, `isLeast_lipExtShift`, `lipExtPairs_eq_of_query_eq`, `lemma_FtExt`,
  `lemma_FtExt_isLipschitzExtension`, `lemma_FtApprox_variable_eta`, `lemma_FtApprox`.
- **Online Lipschitz-convex extensibility**: `maxStepAccuracy`, `thm_LipExt_of_approxPairs`,
  `thm_LipExt`, `thm_LipExt_onBall`, `thm_LipExt_variable_eta`,
  `exists_exactOracle_of_approxOracleOn`.
- **Approximate-to-Exact black-box transfer**: `approxToExactAlg`, `approxToExactOnlineProc`,
  `thm_main`, `thm_main_of_isApproxFirstOrderOracle`, `thm_main_sInf`, `thm_main_variable_eta`,
  `thm_main_variable_eta_stepOracles`.

## Source correspondence

Read against `main.tex` (`arXiv:2406.00576v1`):
- `\label{sec:results}`: `\label{thm:main}` (`thm_main`, `thm_main_of_isApproxFirstOrderOracle`,
  `thm_main_sInf`), variable per-step accuracy remark at `main.tex:264-265`
  (`thm_main_variable_eta`, `thm_main_variable_eta_stepOracles`).
- `\label{sec:optimization}`: `\label{thm:LipExt}` (`thm_LipExt`, `thm_LipExt_onBall`,
  `thm_LipExt_of_approxPairs`, `thm_LipExt_variable_eta`), `\label{proc:optimization}`
  (`approxToExactAlg`, `approxToExactOnlineProc`).
- `\label{sec:lipExt}`: `\label{lemma:finalFunc}` (`finalLipschitzExt`, `lemma_finalFunc`,
  `lemma_finalFunc_onBall`), `\label{proc:lipExt}` (`lipExtFilter`, `lipExtShift`, `lipExtFt`,
  `lipExtPairs`, `isLeast_lipExtShift`), `\label{lemma:FtExt}` (`lemma_FtExt`,
  `lemma_FtExt_isLipschitzExtension`), `\label{lemma:FtApprox}` (`lemma_FtApprox`,
  `lemma_FtApprox_variable_eta`).

## Formalization Notes

Boundary hypotheses for `\label{thm:main}` (`IsClosed X`, `X ⊆ Metric.closedBall 0 R`, and
`QueriesInBall R alg`) are documented with counterexamples in `README.md#formalization-notes`;
when `X ⊆ Metric.closedBall 0 R` is nonempty without assuming `IsClosed X`, `thm_main_sInf` proves
the transfer bound for algorithms whose exact error guarantee holds relative to `optVal X F`.
-/

public section
noncomputable section

open Metric Set BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2406_00576

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Pointwise Maximum Upgrade (`finalLipschitzExt` and `lemma_finalFunc`) -/

section FinalFunc
variable {d T : ℕ} {s : Set (Euc d)} {f F : Euc d → ℝ} {R δ M M' : ℝ}
  {xs : Fin T → Euc d} {pairs : Fin T → FirstOrderPair d}

/-- Pointwise maximum `max (F x) (f x - δ)` of a candidate extension `F` and the downward-shifted
objective `f - δ`. -/
def finalLipschitzExt (f F : Euc d → ℝ) (δ : ℝ) (x : Euc d) : ℝ :=
  max (F x) (f x - δ)

theorem finalLipschitzExt_def (f F : Euc d → ℝ) (δ : ℝ) :
    finalLipschitzExt f F δ = fun x ↦ max (F x) (f x - δ) := by rfl

@[simp, grind =]
theorem finalLipschitzExt_apply (f F : Euc d → ℝ) (δ : ℝ) (x : Euc d) :
    finalLipschitzExt f F δ x = max (F x) (f x - δ) := by rfl

theorem le_finalLipschitzExt_left (f F : Euc d → ℝ) (δ : ℝ) (x : Euc d) :
    F x ≤ finalLipschitzExt f F δ x :=
  le_max_left _ _

theorem sub_le_finalLipschitzExt (f F : Euc d → ℝ) (δ : ℝ) (x : Euc d) :
    f x - δ ≤ finalLipschitzExt f F δ x :=
  le_max_right _ _

theorem finalLipschitzExt_eq_left_of_le {x : Euc d} (h : f x ≤ F x + δ) :
    finalLipschitzExt f F δ x = F x :=
  max_eq_left (by linarith)

/-- Pointwise closeness `|finalLipschitzExt f F δ x - f x| ≤ δ` from the one-sided upper bound
`F x - δ ≤ f x` and `0 ≤ δ`. -/
theorem abs_finalLipschitzExt_sub_le {x : Euc d} (hδ : 0 ≤ δ) (hunder : F x - δ ≤ f x) :
    |finalLipschitzExt f F δ x - f x| ≤ δ := by
  rw [finalLipschitzExt_apply, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [le_max_right (F x) (f x - δ)]
  · have hmax : max (F x) (f x - δ) ≤ f x + δ := max_le (by linarith) (by linarith)
    linarith

/-- Convexity of `finalLipschitzExt f F δ` on `s` when both `F` and `f` are convex on `s`. -/
theorem convexOn_finalLipschitzExt (hF : ConvexOn ℝ s F) (hf : ConvexOn ℝ s f) (δ : ℝ) :
    ConvexOn ℝ s (finalLipschitzExt f F δ) := by
  refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [finalLipschitzExt_apply, max_le_iff]
  have hFxy := hF.2 hx hy ha hb hab
  have hfxy := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hFxy hfxy ⊢
  refine ⟨?_, ?_⟩
  · exact hFxy.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_finalLipschitzExt_left f F δ x) ha)
      (mul_le_mul_of_nonneg_left (le_finalLipschitzExt_left f F δ y) hb))
  · have hshift : f (a • x + b • y) - δ ≤ a * (f x - δ) + b * (f y - δ) := by
      have hδab : (a + b) * δ = δ := by rw [hab, one_mul]
      linarith
    exact hshift.trans (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_finalLipschitzExt f F δ x) ha)
      (mul_le_mul_of_nonneg_left (sub_le_finalLipschitzExt f F δ y) hb))

/-- Global `M'`-Lipschitz continuity of `finalLipschitzExt f F δ` when `F` is `M'`-Lipschitz and
`f` is `M`-Lipschitz with `M ≤ M'`. -/
theorem isMLipschitz_finalLipschitzExt (hF : IsMLipschitz M' F) (hf : IsMLipschitz M f)
    (hMM' : M ≤ M') (δ : ℝ) : IsMLipschitz M' (finalLipschitzExt f F δ) :=
  hF.max ((hf.mono hMM').sub_const δ)

/-- Domain-restricted `M'`-Lipschitz continuity of `finalLipschitzExt f F δ` on `s`. -/
theorem isMLipschitzOn_finalLipschitzExt (hF : IsMLipschitzOn s M' F) (hf : IsMLipschitzOn s M f)
    (hMM' : M ≤ M') (δ : ℝ) : IsMLipschitzOn s M' (finalLipschitzExt f F δ) := by
  rw [isMLipschitzOn_iff]
  intro x hx y hy
  rw [finalLipschitzExt_apply, finalLipschitzExt_apply, abs_le]
  have hFxy := abs_le.mp (isMLipschitzOn_iff.mp hF x hx y hy)
  have hfxy := abs_le.mp (isMLipschitzOn_iff.mp (hf.mono hMM') x hx y hy)
  constructor
  · rcases le_total (F y) (f y - δ) with h | h <;> simp only [h, max_eq_right, max_eq_left]
    · exact le_trans (by linarith) (sub_le_sub_right (le_max_right (F x) (f x - δ)) _)
    · exact le_trans (by linarith) (sub_le_sub_right (le_max_left (F x) (f x - δ)) _)
  · rcases le_total (F x) (f x - δ) with h | h <;> simp only [h, max_eq_right, max_eq_left]
    · exact le_trans (sub_le_sub_left (le_max_right (F y) (f y - δ)) _) (by linarith)
    · exact le_trans (sub_le_sub_left (le_max_left (F y) (f y - δ)) _) (by linarith)

/-- At any point `x` where `f x ≤ F x + δ`, every global Hilbert subgradient of `F` at `x` remains
a global Hilbert subgradient of `finalLipschitzExt f F δ` at `x`. -/
theorem mem_hilbertSubdiff_finalLipschitzExt_of_le {x g : Euc d} (h : f x ≤ F x + δ)
    (hg : g ∈ Optimization.hilbertSubdiff F x) :
    g ∈ Optimization.hilbertSubdiff (finalLipschitzExt f F δ) x := by
  rw [Optimization.mem_hilbertSubdiff_iff, finalLipschitzExt_eq_left_of_le h]
  intro y
  exact (Optimization.mem_hilbertSubdiff_iff.mp hg y).trans (le_finalLipschitzExt_left f F δ y)

/-- At any point `x ∈ s` where `f x ≤ F x + δ`, every `s`-constrained subgradient of `F` at `x`
remains an `s`-constrained subgradient of `finalLipschitzExt f F δ` at `x`. -/
theorem mem_subdiffOn_finalLipschitzExt_of_le {x g : Euc d} (hx : x ∈ s) (h : f x ≤ F x + δ)
    (hg : g ∈ Optimization.subdiffOn s F x) :
    g ∈ Optimization.subdiffOn s (finalLipschitzExt f F δ) x := by
  rw [Optimization.mem_subdiffOn_iff hx, finalLipschitzExt_eq_left_of_le h]
  intro y hy
  exact ((Optimization.mem_subdiffOn_iff hx).mp hg y hy).trans (le_finalLipschitzExt_left f F δ y)

/-- Upgrading approximate under-approximation on `closedBall 0 R` plus lower bounds at the queried
points `xs t` to two-sided uniform closeness `|F' x - f x| ≤ δ` on `closedBall 0 R` while
preserving global `M'`-Lipschitz convex extensibility via `F' = finalLipschitzExt f F δ`. -/
theorem lemma_finalFunc (hδ : 0 ≤ δ) (hMM' : M ≤ M') (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : IsMLipschitz M f) (hF : IsLipschitzExtension M' xs pairs F)
    (hunder : ∀ x ∈ Metric.closedBall 0 R, F x - δ ≤ f x)
    (hqueried : ∀ t : Fin T, f (xs t) ≤ F (xs t) + δ) :
    IsLipschitzExtension M' xs pairs (finalLipschitzExt f F δ) ∧
      ∀ x ∈ Metric.closedBall 0 R, |finalLipschitzExt f F δ x - f x| ≤ δ := by
  rw [isLipschitzExtension_iff] at hF ⊢
  obtain ⟨hF_conv, hF_lip, hF_ext⟩ := hF
  refine ⟨⟨convexOn_finalLipschitzExt hF_conv hf_conv δ,
    isMLipschitz_finalLipschitzExt hF_lip hf_lip hMM' δ, fun t ↦ ?_⟩,
    fun x hx ↦ abs_finalLipschitzExt_sub_le hδ (hunder x hx)⟩
  obtain ⟨hval, hsub⟩ := hF_ext t
  exact ⟨(finalLipschitzExt_eq_left_of_le (hqueried t)).trans hval,
    mem_hilbertSubdiff_finalLipschitzExt_of_le (hqueried t) hsub⟩

/-- Closed-ball counterpart of `lemma_finalFunc`: when `xs` lies in `closedBall 0 R` and `f`, `F`
are convex and Lipschitz on `closedBall 0 R`, `finalLipschitzExt f F δ` is an `M'`-Lipschitz convex
extension on `closedBall 0 R` within `δ` of `f` on `closedBall 0 R`. -/
theorem lemma_finalFunc_onBall (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (hδ : 0 ≤ δ) (hMM' : M ≤ M') (hf_conv : ConvexOn ℝ (Metric.closedBall 0 R) f)
    (hf_lip : IsMLipschitzOn (Metric.closedBall 0 R) M f)
    (hF : IsLipschitzExtensionOnBall R M' xs pairs F)
    (hunder : ∀ x ∈ Metric.closedBall 0 R, F x - δ ≤ f x)
    (hqueried : ∀ t : Fin T, f (xs t) ≤ F (xs t) + δ) :
    IsLipschitzExtensionOnBall R M' xs pairs (finalLipschitzExt f F δ) ∧
      ∀ x ∈ Metric.closedBall 0 R, |finalLipschitzExt f F δ x - f x| ≤ δ := by
  rw [isLipschitzExtensionOnBall_iff] at hF ⊢
  obtain ⟨hF_conv, hF_lip, hF_ext⟩ := hF
  refine ⟨⟨convexOn_finalLipschitzExt hF_conv hf_conv δ,
    isMLipschitzOn_finalLipschitzExt hF_lip hf_lip hMM' δ, fun t ↦ ?_⟩,
    fun x hx ↦ abs_finalLipschitzExt_sub_le hδ (hunder x hx)⟩
  obtain ⟨hval, hsub⟩ := hF_ext t
  exact ⟨(finalLipschitzExt_eq_left_of_le (hqueried t)).trans hval,
    mem_subdiffOn_finalLipschitzExt_of_le (hxs t) (hqueried t) hsub⟩

end FinalFunc

/-! ### 2. Online Downward-Shifted Max-Affine Procedure (`lipExtFilter` and `lipExtFt`) -/

private def prefixAt {α : Type*} {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → α) :
    Fin (m + 1) → α :=
  fun i ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩

private def finPrefix {α : Type*} {T : ℕ} (t : Fin T) (v : Fin T → α) :
    Fin (t.val + 1) → α :=
  fun i ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt t.isLt⟩

private def lipExtEnvAux {d : ℕ} :
    ∀ {n : ℕ}, (Fin (n + 1) → Euc d) → (Fin (n + 1) → FirstOrderPair d) → Euc d → ℝ
  | 0, xs, raw, x => (raw 0).1 + ⟪(raw 0).2, x - xs 0⟫_ℝ
  | k + 1, xs, raw, x =>
    let FPrev := lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw)
    let xLast := xs (Fin.last (k + 1))
    let pLast := raw (Fin.last (k + 1))
    let sStar := max 0 (Finset.univ.sup' Finset.univ_nonempty fun τ : Fin (k + 1) ↦
      pLast.1 + ⟪pLast.2, xs τ.castSucc - xLast⟫_ℝ - FPrev (xs τ.castSucc))
    max (FPrev x) (pLast.1 + ⟪pLast.2, x - xLast⟫_ℝ - sStar)

private def lipExtShiftAux {d : ℕ} :
    ∀ {n : ℕ}, (Fin (n + 1) → Euc d) → (Fin (n + 1) → FirstOrderPair d) → ℝ
  | 0, _, _ => 0
  | k + 1, xs, raw =>
    let FPrev := lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw)
    let xLast := xs (Fin.last (k + 1))
    let pLast := raw (Fin.last (k + 1))
    max 0 (Finset.univ.sup' Finset.univ_nonempty fun τ : Fin (k + 1) ↦
      pLast.1 + ⟪pLast.2, xs τ.castSucc - xLast⟫_ℝ - FPrev (xs τ.castSucc))

private def lipExtActiveGradAux {d : ℕ} :
    ∀ {n : ℕ}, (Fin (n + 1) → Euc d) → (Fin (n + 1) → FirstOrderPair d) → Euc d → Euc d
  | 0, _, raw, _ => (raw 0).2
  | k + 1, xs, raw, x => by
    classical
    let xsPrev := prefixAt k (Nat.le_succ k) xs
    let rawPrev := prefixAt k (Nat.le_succ k) raw
    let FPrev := lipExtEnvAux xsPrev rawPrev
    let xLast := xs (Fin.last (k + 1))
    let pLast := raw (Fin.last (k + 1))
    let sStar := lipExtShiftAux xs raw
    exact if FPrev x ≤ pLast.1 + ⟪pLast.2, x - xLast⟫_ℝ - sStar then pLast.2
      else lipExtActiveGradAux xsPrev rawPrev x

private lemma lipExtShiftAux_nonneg {d n : ℕ} (xs : Fin (n + 1) → Euc d)
    (raw : Fin (n + 1) → FirstOrderPair d) : 0 ≤ lipExtShiftAux xs raw := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact le_max_left 0 _

private lemma lipExtShiftAux_succ_le_iff {d k : ℕ} (xs : Fin (k + 2) → Euc d)
    (raw : Fin (k + 2) → FirstOrderPair d) {s : ℝ} :
    lipExtShiftAux xs raw ≤ s ↔ 0 ≤ s ∧ ∀ τ : Fin (k + 1),
      (raw (Fin.last (k + 1))).1 +
        ⟪(raw (Fin.last (k + 1))).2, xs τ.castSucc - xs (Fin.last (k + 1))⟫_ℝ -
        lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw)
          (xs τ.castSucc) ≤ s := by
  dsimp only [lipExtShiftAux]
  rw [max_le_iff, Finset.sup'_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun h τ ↦ h τ (Finset.mem_univ τ), fun h τ _ ↦ h τ⟩

private lemma affine_piece_le_prev_at_prior {d k : ℕ} (xs : Fin (k + 2) → Euc d)
    (raw : Fin (k + 2) → FirstOrderPair d) (τ : Fin (k + 1)) :
    (raw (Fin.last (k + 1))).1 +
      ⟪(raw (Fin.last (k + 1))).2, xs τ.castSucc - xs (Fin.last (k + 1))⟫_ℝ -
      lipExtShiftAux xs raw ≤
      lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw)
        (xs τ.castSucc) := by
  have hle := ((lipExtShiftAux_succ_le_iff xs raw).mp le_rfl).2 τ
  linarith

private lemma lipExtEnvAux_succ_apply {d k : ℕ} (xs : Fin (k + 2) → Euc d)
    (raw : Fin (k + 2) → FirstOrderPair d) (x : Euc d) :
    lipExtEnvAux xs raw x =
      max (lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw) x)
        ((raw (Fin.last (k + 1))).1 + ⟪(raw (Fin.last (k + 1))).2, x - xs (Fin.last (k + 1))⟫_ℝ -
          lipExtShiftAux xs raw) := rfl

private lemma lipExtEnvAux_mono_step {d k : ℕ} (xs : Fin (k + 2) → Euc d)
    (raw : Fin (k + 2) → FirstOrderPair d) (x : Euc d) :
    lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw) x ≤
      lipExtEnvAux xs raw x :=
  le_max_left _ _

private lemma lipExtEnvAux_mono {d : ℕ} :
    ∀ {n m : ℕ} (hm : m ≤ n) (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d)
      (x : Euc d),
      lipExtEnvAux (prefixAt m hm xs) (prefixAt m hm raw) x ≤ lipExtEnvAux xs raw x
  | 0, m, hm, _, _, _ => by obtain rfl := Nat.eq_zero_of_le_zero hm; exact le_rfl
  | k + 1, m, hm, xs, raw, x => by
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact le_rfl
    · have hm' : m ≤ k := Nat.le_of_lt_succ hlt
      exact (lipExtEnvAux_mono hm' (prefixAt k (Nat.le_succ k) xs)
        (prefixAt k (Nat.le_succ k) raw) x).trans (lipExtEnvAux_mono_step xs raw x)

private lemma lipExtEnvAux_eq_at_prefix {d : ℕ} :
    ∀ {n m : ℕ} (hm : m ≤ n) (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d),
      lipExtEnvAux xs raw (xs ⟨m, Nat.lt_succ_of_le hm⟩) =
        lipExtEnvAux (prefixAt m hm xs) (prefixAt m hm raw) (xs ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, m, hm, _, _ => by obtain rfl := Nat.eq_zero_of_le_zero hm; rfl
  | k + 1, m, hm, xs, raw => by
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hm' : m ≤ k := Nat.le_of_lt_succ hlt
      have hprior := affine_piece_le_prev_at_prior xs raw ⟨m, Nat.lt_succ_of_le hm'⟩
      have hmax : lipExtEnvAux xs raw (xs ⟨m, Nat.lt_succ_of_le hm⟩) =
          lipExtEnvAux (prefixAt k (Nat.le_succ k) xs) (prefixAt k (Nat.le_succ k) raw)
            (xs ⟨m, Nat.lt_succ_of_le hm⟩) := max_eq_left hprior
      exact hmax.trans (lipExtEnvAux_eq_at_prefix hm' (prefixAt k (Nat.le_succ k) xs)
        (prefixAt k (Nat.le_succ k) raw))

private lemma convexOn_affinePiece {d : ℕ} (c : ℝ) (g x₀ : Euc d) :
    ConvexOn ℝ Set.univ (fun x ↦ c + ⟪g, x - x₀⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  dsimp only
  rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul]
  have hcab : (a + b) * c = c := by rw [hab, one_mul]
  linarith

private lemma convexOn_lipExtEnvAux {d : ℕ} :
    ∀ {n : ℕ} (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d),
      ConvexOn ℝ Set.univ (lipExtEnvAux xs raw)
  | 0, xs, raw => convexOn_affinePiece (raw 0).1 (raw 0).2 (xs 0)
  | k + 1, xs, raw => by
    have hprev := convexOn_lipExtEnvAux (prefixAt k (Nat.le_succ k) xs)
      (prefixAt k (Nat.le_succ k) raw)
    have haff := convexOn_affinePiece ((raw (Fin.last (k + 1))).1 - lipExtShiftAux xs raw)
      (raw (Fin.last (k + 1))).2 (xs (Fin.last (k + 1)))
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [lipExtEnvAux_succ_apply, max_le_iff]
    have h1 := hprev.2 hx hy ha hb hab
    have h2 := haff.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · exact h1.trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    · have h2' : (raw (Fin.last (k + 1))).1 +
          ⟪(raw (Fin.last (k + 1))).2, (a • x + b • y) - xs (Fin.last (k + 1))⟫_ℝ -
          lipExtShiftAux xs raw ≤
          a * ((raw (Fin.last (k + 1))).1 +
            ⟪(raw (Fin.last (k + 1))).2, x - xs (Fin.last (k + 1))⟫_ℝ - lipExtShiftAux xs raw) +
          b * ((raw (Fin.last (k + 1))).1 +
            ⟪(raw (Fin.last (k + 1))).2, y - xs (Fin.last (k + 1))⟫_ℝ -
            lipExtShiftAux xs raw) := by linarith
      exact h2'.trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

private lemma isMLipschitz_affinePiece {d : ℕ} {M' : ℝ} (c : ℝ) {g : Euc d} (hg : ‖g‖ ≤ M')
    (x₀ : Euc d) : IsMLipschitz M' (fun x ↦ c + ⟪g, x - x₀⟫_ℝ) := by
  rw [isMLipschitz_iff]
  intro x y
  have hsub : (c + ⟪g, x - x₀⟫_ℝ) - (c + ⟪g, y - x₀⟫_ℝ) = ⟪g, x - y⟫_ℝ := by
    rw [add_sub_add_left_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  rw [hsub]
  exact (abs_real_inner_le_norm g (x - y)).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

private lemma isMLipschitz_lipExtEnvAux_of_norm_le {d : ℕ} {M' : ℝ} :
    ∀ {n : ℕ} (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d),
      (∀ j : Fin (n + 1), ‖(raw j).2‖ ≤ M') → IsMLipschitz M' (lipExtEnvAux xs raw)
  | 0, xs, raw, hnorm => isMLipschitz_affinePiece (raw 0).1 (hnorm 0) (xs 0)
  | k + 1, xs, raw, hnorm => by
    have hprev := isMLipschitz_lipExtEnvAux_of_norm_le (prefixAt k (Nat.le_succ k) xs)
      (prefixAt k (Nat.le_succ k) raw) (fun j ↦ hnorm j.castSucc)
    have haff := (isMLipschitz_affinePiece (raw (Fin.last (k + 1))).1
      (hnorm (Fin.last (k + 1))) (xs (Fin.last (k + 1)))).sub_const (lipExtShiftAux xs raw)
    exact hprev.max haff

private lemma lipExtActiveGradAux_mem_hilbertSubdiff {d : ℕ} :
    ∀ {n : ℕ} (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d) (x : Euc d),
      lipExtActiveGradAux xs raw x ∈ Optimization.hilbertSubdiff (lipExtEnvAux xs raw) x
  | 0, xs, raw, x => by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y; dsimp only [lipExtEnvAux, lipExtActiveGradAux]
    have hid : ⟪(raw 0).2, x - xs 0⟫_ℝ + ⟪(raw 0).2, y - x⟫_ℝ = ⟪(raw 0).2, y - xs 0⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel']
    linarith
  | k + 1, xs, raw, x => by
    classical
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    let xsPrev := prefixAt k (Nat.le_succ k) xs
    let rawPrev := prefixAt k (Nat.le_succ k) raw
    let FPrev := lipExtEnvAux xsPrev rawPrev
    let xLast := xs (Fin.last (k + 1))
    let pLast := raw (Fin.last (k + 1))
    let sStar := lipExtShiftAux xs raw
    dsimp only [lipExtActiveGradAux]
    change lipExtEnvAux xs raw x +
      ⟪if FPrev x ≤ pLast.1 + ⟪pLast.2, x - xLast⟫_ℝ - sStar then pLast.2
        else lipExtActiveGradAux xsPrev rawPrev x, y - x⟫_ℝ ≤ lipExtEnvAux xs raw y
    split_ifs with h
    · have hx : lipExtEnvAux xs raw x = pLast.1 + ⟪pLast.2, x - xLast⟫_ℝ - sStar := max_eq_right h
      have hy : pLast.1 + ⟪pLast.2, y - xLast⟫_ℝ - sStar ≤ lipExtEnvAux xs raw y := le_max_right _ _
      have hid : ⟪pLast.2, x - xLast⟫_ℝ + ⟪pLast.2, y - x⟫_ℝ = ⟪pLast.2, y - xLast⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel']
      linarith
    · push Not at h
      have hx : lipExtEnvAux xs raw x = FPrev x := max_eq_left h.le
      have hy : FPrev y ≤ lipExtEnvAux xs raw y := le_max_left _ _
      have hih := Optimization.mem_hilbertSubdiff_iff.mp
        (lipExtActiveGradAux_mem_hilbertSubdiff xsPrev rawPrev x) y
      linarith

/-- Causal online filter transforming prefix queries and approximate first-order pairs into
consistent exact first-order pairs of a downward-shifted max-affine convex envelope. -/
def lipExtFilter (d T : ℕ) : OnlineFirstOrderFilter d T :=
  fun t xs raw ↦ by
    classical
    let hex : ∃ m : ℕ, ∃ hm : m ≤ t.val, xs ⟨m, Nat.lt_succ_of_le hm⟩ = xs (Fin.last t.val) :=
      ⟨t.val, le_rfl, rfl⟩
    let m₀ := Nat.find hex
    let hm₀ : m₀ ≤ t.val := (Nat.find_spec hex).1
    exact (lipExtEnvAux xs raw (xs (Fin.last t.val)),
      lipExtActiveGradAux (prefixAt m₀ hm₀ xs) (prefixAt m₀ hm₀ raw)
        (xs ⟨m₀, Nat.lt_succ_of_le hm₀⟩))

/-- Nonnegative downward shift `s^*` computed at step `t` from `(xs 0, ..., xs t)` and
`(raw 0, ..., raw t)`. -/
def lipExtShift {d T : ℕ} (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T) : ℝ :=
  lipExtShiftAux (finPrefix t xs) (finPrefix t raw)

/-- Piecewise affine convex envelope `F_t` constructed at step `t` from `(xs 0, ..., xs t)` and
`(raw 0, ..., raw t)`. -/
def lipExtFt {d T : ℕ} (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T) :
    Euc d → ℝ :=
  lipExtEnvAux (finPrefix t xs) (finPrefix t raw)

/-- Sequence of modified first-order pairs `(\hat{f}_t, \hat{g}_t)` output by `lipExtFilter d T`
on query trajectory `xs` and raw oracle pairs `raw`. -/
def lipExtPairs {d T : ℕ} (xs : Fin T → Euc d) (raw : Fin T → FirstOrderPair d) (t : Fin T) :
    FirstOrderPair d :=
  lipExtFilter d T t (finPrefix t xs) (finPrefix t raw)

section LipExtAPI
variable {d T : ℕ} {xs : Fin T → Euc d} {raw : Fin T → FirstOrderPair d}

private lemma activeGradAtPrefix_zero {h0 : 0 < T} {m : ℕ} (hm : m ≤ 0) :
    lipExtActiveGradAux (prefixAt m hm (finPrefix ⟨0, h0⟩ xs))
      (prefixAt m hm (finPrefix ⟨0, h0⟩ raw))
      (finPrefix ⟨0, h0⟩ xs ⟨m, Nat.lt_succ_of_le hm⟩) = (raw ⟨0, h0⟩).2 := by
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
  rfl

private lemma activeGradAtPrefix_congr {a b : Fin T} {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ a.val) (hm₂ : m₂ ≤ b.val) (hmeq : m₁ = m₂) :
    lipExtActiveGradAux (prefixAt m₁ hm₁ (finPrefix a xs)) (prefixAt m₁ hm₁ (finPrefix a raw))
      (finPrefix a xs ⟨m₁, Nat.lt_succ_of_le hm₁⟩) =
    lipExtActiveGradAux (prefixAt m₂ hm₂ (finPrefix b xs)) (prefixAt m₂ hm₂ (finPrefix b raw))
      (finPrefix b xs ⟨m₂, Nat.lt_succ_of_le hm₂⟩) := by
  subst hmeq
  rfl

@[simp]
theorem lipExtShift_zero {h0 : 0 < T} : lipExtShift xs raw ⟨0, h0⟩ = 0 := by rfl

@[simp]
theorem lipExtFt_zero_apply {h0 : 0 < T} (x : Euc d) :
    lipExtFt xs raw ⟨0, h0⟩ x = (raw ⟨0, h0⟩).1 + ⟪(raw ⟨0, h0⟩).2, x - xs ⟨0, h0⟩⟫_ℝ := by rfl

@[simp]
theorem lipExtPairs_zero {h0 : 0 < T} : lipExtPairs xs raw ⟨0, h0⟩ = raw ⟨0, h0⟩ := by
  classical
  dsimp only [lipExtPairs, lipExtFilter]
  let hex : ∃ m : ℕ, ∃ hm : m ≤ 0,
      finPrefix ⟨0, h0⟩ xs ⟨m, Nat.lt_succ_of_le hm⟩ = finPrefix ⟨0, h0⟩ xs (Fin.last 0) :=
    ⟨0, le_rfl, rfl⟩
  ext : 1
  · dsimp only [lipExtEnvAux, finPrefix, Fin.last]
    simp
  · exact activeGradAtPrefix_zero (Nat.find_spec hex).1

theorem lipExtShift_succ {k : ℕ} (hk : k + 1 < T) :
    lipExtShift xs raw ⟨k + 1, hk⟩ =
      max 0 (Finset.univ.sup' Finset.univ_nonempty fun τ : Fin (k + 1) ↦
        (raw ⟨k + 1, hk⟩).1 +
          ⟪(raw ⟨k + 1, hk⟩).2, xs ⟨τ.val, Nat.lt_trans τ.isLt hk⟩ - xs ⟨k + 1, hk⟩⟫_ℝ -
          lipExtFt xs raw ⟨k, Nat.lt_of_succ_lt hk⟩ (xs ⟨τ.val, Nat.lt_trans τ.isLt hk⟩)) := by
  rfl

theorem lipExtFt_succ_apply {k : ℕ} (hk : k + 1 < T) (x : Euc d) :
    lipExtFt xs raw ⟨k + 1, hk⟩ x =
      max (lipExtFt xs raw ⟨k, Nat.lt_of_succ_lt hk⟩ x)
        ((raw ⟨k + 1, hk⟩).1 + ⟪(raw ⟨k + 1, hk⟩).2, x - xs ⟨k + 1, hk⟩⟫_ℝ -
          lipExtShift xs raw ⟨k + 1, hk⟩) := by rfl

theorem lipExtShift_nonneg (t : Fin T) : 0 ≤ lipExtShift xs raw t :=
  lipExtShiftAux_nonneg _ _

@[simp]
theorem lipExtPairs_fst (t : Fin T) :
    (lipExtPairs xs raw t).1 = lipExtFt xs raw t (xs t) := by rfl

/-- Exact variational characterization of `lipExtShift xs raw t` as the smallest nonnegative
downward shift preventing the new affine piece at step `t` from exceeding `F_{t-1}` at any prior
query point `xs τ` (`τ < t`). -/
theorem isLeast_lipExtShift (t : Fin T) :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∀ (τ : Fin T) (hτ : τ < t),
      (raw t).1 - s + ⟪(raw t).2, xs τ - xs t⟫_ℝ ≤
        lipExtFt xs raw ⟨t.val - 1, by omega⟩ (xs τ)} (lipExtShift xs raw t) := by
  rcases t with ⟨n, hn⟩
  cases n with
  | zero =>
    refine ⟨⟨lipExtShift_nonneg ⟨0, hn⟩, fun τ hτ ↦ by simp [Fin.lt_def] at hτ⟩, fun s hs ↦ ?_⟩
    rw [lipExtShift_zero]; exact hs.1
  | succ k =>
    have hiff : ∀ s : ℝ, lipExtShift xs raw ⟨k + 1, hn⟩ ≤ s ↔
        0 ≤ s ∧ ∀ (τ : Fin T) (_ : τ < ⟨k + 1, hn⟩),
          (raw ⟨k + 1, hn⟩).1 - s + ⟪(raw ⟨k + 1, hn⟩).2, xs τ - xs ⟨k + 1, hn⟩⟫_ℝ ≤
            lipExtFt xs raw ⟨k, Nat.lt_of_succ_lt hn⟩ (xs τ) := by
      intro s
      rw [lipExtShift, lipExtShiftAux_succ_le_iff]
      refine and_congr_right fun _ ↦ ⟨fun h τ hτ ↦ ?_, fun h τ ↦ ?_⟩
      · have h1 := h ⟨τ.val, hτ⟩
        dsimp only [finPrefix, Fin.castSucc, Fin.last] at h1
        change (raw ⟨k + 1, hn⟩).1 + ⟪(raw ⟨k + 1, hn⟩).2, xs τ - xs ⟨k + 1, hn⟩⟫_ℝ -
          lipExtFt xs raw ⟨k, Nat.lt_of_succ_lt hn⟩ (xs τ) ≤ s at h1
        linarith
      · have h1 := h ⟨τ.val, Nat.lt_trans τ.isLt hn⟩ τ.isLt
        dsimp only [finPrefix, Fin.castSucc, Fin.last]
        change (raw ⟨k + 1, hn⟩).1 +
          ⟪(raw ⟨k + 1, hn⟩).2, xs ⟨τ.val, Nat.lt_trans τ.isLt hn⟩ - xs ⟨k + 1, hn⟩⟫_ℝ -
          lipExtFt xs raw ⟨k, Nat.lt_of_succ_lt hn⟩ (xs ⟨τ.val, Nat.lt_trans τ.isLt hn⟩) ≤ s
        linarith
    exact ⟨(hiff _).mp le_rfl, fun s hs ↦ (hiff s).mpr hs⟩

/-- Locality of `lipExtPairs` in the raw responses: `lipExtPairs xs raw` depends on an oracle only
through its values at `xs 0, ..., xs (T - 1)`. -/
theorem lipExtPairs_congr_oracle {oracle₁ oracle₂ : Euc d → FirstOrderPair d}
    (h : ∀ t : Fin T, oracle₁ (xs t) = oracle₂ (xs t)) :
    lipExtPairs xs (fun t ↦ oracle₁ (xs t)) = lipExtPairs xs (fun t ↦ oracle₂ (xs t)) := by
  have hfun : (fun t ↦ oracle₁ (xs t)) = (fun t ↦ oracle₂ (xs t)) := funext h
  rw [hfun]

/-- Repeated-query consistency of `lipExtPairs`: equal query points `xs s = xs t` always receive
identical modified first-order pairs, even if raw responses differ across time steps. -/
theorem lipExtPairs_eq_of_query_eq {s t : Fin T} (h : xs s = xs t) :
    lipExtPairs xs raw s = lipExtPairs xs raw t := by
  classical
  have aux : ∀ {a b : Fin T}, a ≤ b → xs a = xs b →
      lipExtPairs xs raw a = lipExtPairs xs raw b := by
    intro a b hab heq
    let hexA : ∃ m : ℕ, ∃ hm : m ≤ a.val,
        finPrefix a xs ⟨m, Nat.lt_succ_of_le hm⟩ = finPrefix a xs (Fin.last a.val) :=
      ⟨a.val, le_rfl, rfl⟩
    let hexB : ∃ m : ℕ, ∃ hm : m ≤ b.val,
        finPrefix b xs ⟨m, Nat.lt_succ_of_le hm⟩ = finPrefix b xs (Fin.last b.val) :=
      ⟨b.val, le_rfl, rfl⟩
    have hmA_spec := Nat.find_spec hexA
    have hmB_spec := Nat.find_spec hexB
    have hleBA : Nat.find hexB ≤ Nat.find hexA :=
      Nat.find_min' hexB ⟨le_trans hmA_spec.1 hab, by
        dsimp only [finPrefix, Fin.last] at hmA_spec ⊢
        exact hmA_spec.2.trans heq⟩
    have hleAB : Nat.find hexA ≤ Nat.find hexB :=
      Nat.find_min' hexA ⟨le_trans hleBA hmA_spec.1, by
        dsimp only [finPrefix, Fin.last] at hmB_spec ⊢
        exact hmB_spec.2.trans heq.symm⟩
    have hm_eq : Nat.find hexA = Nat.find hexB := le_antisymm hleAB hleBA
    let m₀ := Nat.find hexA
    have hm₀A : m₀ ≤ a.val := hmA_spec.1
    have hm₀B : m₀ ≤ b.val := le_trans hm₀A hab
    have hx₀A : xs ⟨m₀, Nat.lt_of_le_of_lt hm₀A a.isLt⟩ = xs a := hmA_spec.2
    have hx₀B : xs ⟨m₀, Nat.lt_of_le_of_lt hm₀B b.isLt⟩ = xs b := hx₀A.trans heq
    ext : 1
    · rw [lipExtPairs_fst, lipExtPairs_fst]
      have h1 : lipExtFt xs raw a (xs a) =
          lipExtFt xs raw ⟨m₀, Nat.lt_of_le_of_lt hm₀A a.isLt⟩
            (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀A a.isLt⟩) := by
        rw [← hx₀A]; exact lipExtEnvAux_eq_at_prefix hm₀A (finPrefix a xs) (finPrefix a raw)
      have h2 : lipExtFt xs raw b (xs b) =
          lipExtFt xs raw ⟨m₀, Nat.lt_of_le_of_lt hm₀B b.isLt⟩
            (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀B b.isLt⟩) := by
        rw [← hx₀B]; exact lipExtEnvAux_eq_at_prefix hm₀B (finPrefix b xs) (finPrefix b raw)
      exact h1.trans h2.symm
    · exact activeGradAtPrefix_congr hmA_spec.1 hmB_spec.1 hm_eq
  rcases le_total s t with hst | hts
  · exact aux hst h
  · exact (aux hts h.symm).symm

/-- For every `j ≤ t`, `lipExtFt xs raw t` interpolates `(lipExtPairs xs raw j).1` with exact
Hilbert subgradient `(lipExtPairs xs raw j).2` at `xs j`. -/
theorem lipExtFt_extends_prefix {j t : Fin T} (hjt : j ≤ t) :
    lipExtFt xs raw t (xs j) = (lipExtPairs xs raw j).1 ∧
      (lipExtPairs xs raw j).2 ∈ Optimization.hilbertSubdiff (lipExtFt xs raw t) (xs j) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [lipExtPairs_fst]
    exact lipExtEnvAux_eq_at_prefix hjt (finPrefix t xs) (finPrefix t raw)
  · let hexJ : ∃ m : ℕ, ∃ hm : m ≤ j.val,
        finPrefix j xs ⟨m, Nat.lt_succ_of_le hm⟩ = finPrefix j xs (Fin.last j.val) :=
      ⟨j.val, le_rfl, rfl⟩
    let m₀ := Nat.find hexJ
    have hm₀J : m₀ ≤ j.val := (Nat.find_spec hexJ).1
    have hm₀T : m₀ ≤ t.val := le_trans hm₀J hjt
    have hx₀ : xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩ = xs j := (Nat.find_spec hexJ).2
    have hsub₀ := lipExtActiveGradAux_mem_hilbertSubdiff
      (prefixAt m₀ hm₀T (finPrefix t xs)) (prefixAt m₀ hm₀T (finPrefix t raw))
      (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩)
    have hval_eq : lipExtFt xs raw t (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩) =
        lipExtEnvAux (prefixAt m₀ hm₀T (finPrefix t xs)) (prefixAt m₀ hm₀T (finPrefix t raw))
          (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩) :=
      lipExtEnvAux_eq_at_prefix hm₀T (finPrefix t xs) (finPrefix t raw)
    rw [← hx₀, Optimization.mem_hilbertSubdiff_iff]
    intro y
    have hstep := Optimization.mem_hilbertSubdiff_iff.mp hsub₀ y
    have hmono := lipExtEnvAux_mono hm₀T (finPrefix t xs) (finPrefix t raw) y
    change lipExtFt xs raw t (xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩) +
      ⟪lipExtActiveGradAux (prefixAt m₀ hm₀J (finPrefix j xs))
        (prefixAt m₀ hm₀J (finPrefix j raw))
        (finPrefix j xs ⟨m₀, Nat.lt_succ_of_le hm₀J⟩),
        y - xs ⟨m₀, Nat.lt_of_le_of_lt hm₀T t.isLt⟩⟫_ℝ ≤ lipExtFt xs raw t y
    rw [hval_eq]
    exact hstep.trans hmono

end LipExtAPI

section FtExtAndApprox
variable {d T : ℕ} {f : Euc d → ℝ} {M R η : ℝ} {xs : Fin T → Euc d}
  {raw : Fin T → FirstOrderPair d}

private lemma norm_approx_grad_le {x : Euc d} {p : FirstOrderPair d} (hM : 0 ≤ M)
    (hf_lip : IsMLipschitz M f) (hp : IsApproxFirstOrderPair f R η x p) :
    ‖p.2‖ ≤ M + η / (2 * R) := by
  obtain ⟨_, g, hg, hgn⟩ := isApproxFirstOrderPair_iff.mp hp
  have hg_norm : ‖g‖ ≤ M := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hf_lip hM hg
  calc ‖p.2‖ = ‖g + (p.2 - g)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g‖ + ‖p.2 - g‖ := norm_add_le g (p.2 - g)
    _ ≤ M + η / (2 * R) := add_le_add hg_norm hgn

/-- At every step `t`, when `f` is `M`-Lipschitz (`0 ≤ M`) and `raw 0, ..., raw t` are
`η`-approximate first-order pairs for `f` at `xs 0, ..., xs t`, the step-`t` envelope
`lipExtFt xs raw t` is globally convex, `(M + η / (2 * R))`-Lipschitz, and extends the modified
pairs `lipExtPairs xs raw j` at `xs j` for all `j ≤ t`. -/
theorem lemma_FtExt (t : Fin T) (hM : 0 ≤ M) (hf_lip : IsMLipschitz M f)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R η (xs j) (raw j)) :
    ConvexOn ℝ Set.univ (lipExtFt xs raw t) ∧
      IsMLipschitz (M + η / (2 * R)) (lipExtFt xs raw t) ∧
      ∀ j : Fin T, j ≤ t →
        lipExtFt xs raw t (xs j) = (lipExtPairs xs raw j).1 ∧
        (lipExtPairs xs raw j).2 ∈ Optimization.hilbertSubdiff (lipExtFt xs raw t) (xs j) := by
  refine ⟨convexOn_lipExtEnvAux _ _, isMLipschitz_lipExtEnvAux_of_norm_le _ _ fun j ↦ ?_,
    fun j hj ↦ lipExtFt_extends_prefix hj⟩
  exact norm_approx_grad_le hM hf_lip
    (hraw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt))

/-- Prefix `IsLipschitzExtension` formulation of `lemma_FtExt` on `Fin (t.val + 1)`. -/
theorem lemma_FtExt_isLipschitzExtension (t : Fin T) (hM : 0 ≤ M) (hf_lip : IsMLipschitz M f)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R η (xs j) (raw j)) :
    IsLipschitzExtension (M + η / (2 * R))
      (fun j : Fin (t.val + 1) ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
      (fun j : Fin (t.val + 1) ↦ lipExtPairs xs raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
      (lipExtFt xs raw t) := by
  obtain ⟨hc, hl, hext⟩ := lemma_FtExt t hM hf_lip hraw
  exact isLipschitzExtension_iff.mpr ⟨hc, hl, fun j ↦
    hext ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt)⟩

private lemma raw_affine_le_add_error {x₀ x : Euc d} {p : FirstOrderPair d} {η₀ : ℝ}
    (hR : 0 < R) (hx₀ : x₀ ∈ Metric.closedBall 0 R) (hx : x ∈ Metric.closedBall 0 R)
    (hp : IsApproxFirstOrderPair f R η₀ x₀ p) :
    p.1 + ⟪p.2, x - x₀⟫_ℝ ≤ f x + (p.1 - f x₀) + η₀ := by
  obtain ⟨_, g, hg, hgn⟩ := isApproxFirstOrderPair_iff.mp hp
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg x
  have hx₀_norm : ‖x₀‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
  have hx_norm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hdiff_norm : ‖x - x₀‖ ≤ 2 * R := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ R + R := add_le_add hx_norm hx₀_norm
      _ = 2 * R := by ring
  have hcs : ⟪p.2 - g, x - x₀⟫_ℝ ≤ η₀ := by
    calc ⟪p.2 - g, x - x₀⟫_ℝ ≤ ‖p.2 - g‖ * ‖x - x₀‖ := real_inner_le_norm _ _
      _ ≤ (η₀ / (2 * R)) * (2 * R) :=
        mul_le_mul hgn hdiff_norm (norm_nonneg _) ((norm_nonneg _).trans hgn)
      _ = η₀ := div_mul_cancel₀ η₀ (by positivity)
  have hid : p.1 + ⟪p.2, x - x₀⟫_ℝ =
      (p.1 - f x₀) + (f x₀ + ⟪g, x - x₀⟫_ℝ) + ⟪p.2 - g, x - x₀⟫_ℝ := by
    have hinner : ⟪p.2, x - x₀⟫_ℝ = ⟪g, x - x₀⟫_ℝ + ⟪p.2 - g, x - x₀⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    linarith
  linarith

private lemma lipExtEnvAux_approx_variable {f : Euc d → ℝ} (hR : 0 < R) :
    ∀ {n : ℕ} (xs : Fin (n + 1) → Euc d) (raw : Fin (n + 1) → FirstOrderPair d)
      (ηs : Fin (n + 1) → ℝ),
      (∀ j : Fin (n + 1), xs j ∈ Metric.closedBall 0 R) →
      (∀ j : Fin (n + 1), IsApproxFirstOrderPair f R (ηs j) (xs j) (raw j)) →
      (∀ x ∈ Metric.closedBall 0 R,
        lipExtEnvAux xs raw x ≤ f x + 2 * ∑ j : Fin (n + 1), ηs j) ∧
      (∀ τ : Fin (n + 1),
        f (xs τ) - 2 * ∑ j : Fin (n + 1), ηs j ≤ lipExtEnvAux xs raw (xs τ))
  | 0, xs, raw, ηs, hxs, hraw => by
    have hv := abs_le.mp (isApproxFirstOrderPair_iff.mp (hraw 0)).1
    have hη0 : 0 ≤ ηs 0 := (abs_nonneg _).trans (isApproxFirstOrderPair_iff.mp (hraw 0)).1
    refine ⟨fun x hx ↦ ?_, fun τ ↦ ?_⟩
    · have haff := raw_affine_le_add_error hR (hxs 0) hx (hraw 0)
      rw [Fin.sum_univ_one]
      dsimp only [lipExtEnvAux]
      linarith
    · obtain rfl : τ = 0 := Fin.eq_zero τ
      rw [Fin.sum_univ_one]
      dsimp only [lipExtEnvAux]
      rw [sub_self, inner_zero_right, add_zero]
      linarith
  | k + 1, xs, raw, ηs, hxs, hraw => by
    let xsPrev := prefixAt k (Nat.le_succ k) xs
    let rawPrev := prefixAt k (Nat.le_succ k) raw
    let ηsPrev : Fin (k + 1) → ℝ := fun j ↦ ηs j.castSucc
    obtain ⟨ih_up, ih_low⟩ := lipExtEnvAux_approx_variable hR xsPrev rawPrev ηsPrev
      (fun j ↦ hxs j.castSucc) (fun j ↦ hraw j.castSucc)
    let xLast := xs (Fin.last (k + 1))
    let pLast := raw (Fin.last (k + 1))
    let ηLast := ηs (Fin.last (k + 1))
    let SPrev := ∑ j : Fin (k + 1), ηsPrev j
    have hsum : (∑ j : Fin (k + 2), ηs j) = SPrev + ηLast := Fin.sum_univ_castSucc ηs
    have hη_nonneg : ∀ j : Fin (k + 2), 0 ≤ ηs j :=
      fun j ↦ (abs_nonneg _).trans (isApproxFirstOrderPair_iff.mp (hraw j)).1
    have hSPrev_nonneg : 0 ≤ SPrev := Finset.sum_nonneg fun j _ ↦ hη_nonneg j.castSucc
    have hηLast_nonneg : 0 ≤ ηLast := hη_nonneg (Fin.last (k + 1))
    have hvLast := abs_le.mp (isApproxFirstOrderPair_iff.mp (hraw (Fin.last (k + 1)))).1
    let Δ := pLast.1 - f xLast
    have hshift_le : lipExtShiftAux xs raw ≤ max 0 (Δ + 2 * (SPrev + ηLast)) := by
      rw [lipExtShiftAux_succ_le_iff]
      refine ⟨le_max_left 0 _, fun τ ↦ (le_trans ?_ (le_max_right 0 _))⟩
      have haff := raw_affine_le_add_error hR (hxs (Fin.last (k + 1))) (hxs τ.castSucc)
        (hraw (Fin.last (k + 1)))
      have hlow : f (xs τ.castSucc) - 2 * SPrev ≤ lipExtEnvAux xsPrev rawPrev (xs τ.castSucc) :=
        ih_low τ
      dsimp only [Δ, pLast, xLast, ηLast, xsPrev, rawPrev] at haff hlow ⊢
      linarith
    refine ⟨fun x hx ↦ ?_, fun τ ↦ ?_⟩
    · rw [hsum, lipExtEnvAux_succ_apply, max_le_iff]
      refine ⟨?_, ?_⟩
      · have hup_x : lipExtEnvAux xsPrev rawPrev x ≤ f x + 2 * SPrev := ih_up x hx
        linarith
      · have haff := raw_affine_le_add_error hR (hxs (Fin.last (k + 1))) hx
          (hraw (Fin.last (k + 1)))
        have hs0 := lipExtShiftAux_nonneg xs raw
        dsimp only [ηLast] at hvLast ⊢
        linarith
    · rw [hsum]
      refine Fin.lastCases ?_ (fun j ↦ ?_) τ
      · have hge_piece : pLast.1 - lipExtShiftAux xs raw ≤ lipExtEnvAux xs raw xLast := by
          have hle : pLast.1 + ⟪pLast.2, xLast - xLast⟫_ℝ - lipExtShiftAux xs raw ≤
              lipExtEnvAux xs raw xLast := le_max_right _ _
          simpa only [sub_self, inner_zero_right, add_zero] using hle
        rcases le_total 0 (Δ + 2 * (SPrev + ηLast)) with hmax | hmax
        · rw [max_eq_right hmax] at hshift_le
          dsimp only [Δ, pLast, xLast] at hshift_le hge_piece ⊢
          linarith
        · rw [max_eq_left hmax] at hshift_le
          have hs_eq : lipExtShiftAux xs raw = 0 :=
            le_antisymm hshift_le (lipExtShiftAux_nonneg xs raw)
          dsimp only [pLast, xLast, ηLast] at hge_piece hvLast ⊢
          linarith
      · have hmono := lipExtEnvAux_mono_step xs raw (xs j.castSucc)
        have hlow : f (xs j.castSucc) - 2 * SPrev ≤ lipExtEnvAux xsPrev rawPrev (xs j.castSucc) :=
          ih_low j
        dsimp only [xsPrev, rawPrev] at hlow
        linarith

/-- Variable-accuracy approximation invariant for `lipExtFt`: when `raw j` is an `ηs j`-approximate
first-order pair at `xs j ∈ closedBall 0 R` for each `j ≤ t`, `lipExtFt xs raw t` satisfies the
under-approximation bound on `closedBall 0 R` and the queried-point lower bound with
`δ = 2 * ∑ j ∈ Finset.Iic t, ηs j`. -/
theorem lemma_FtApprox_variable_eta {ηs : Fin T → ℝ} (t : Fin T) (hR : 0 < R)
    (hxs : ∀ j : Fin T, j ≤ t → xs j ∈ Metric.closedBall 0 R)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R (ηs j) (xs j) (raw j)) :
    (∀ x ∈ Metric.closedBall 0 R,
      lipExtFt xs raw t x ≤ f x + 2 * ∑ j ∈ Finset.Iic t, ηs j) ∧
    (∀ τ : Fin T, τ ≤ t →
      f (xs τ) - 2 * ∑ j ∈ Finset.Iic t, ηs j ≤ lipExtFt xs raw t (xs τ)) := by
  obtain ⟨hup, hlow⟩ := lipExtEnvAux_approx_variable hR (finPrefix t xs) (finPrefix t raw)
    (finPrefix t ηs)
    (fun j ↦ hxs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt))
    (fun j ↦ hraw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt))
  have hsum_eq : (∑ j : Fin (t.val + 1), finPrefix t ηs j) = ∑ j ∈ Finset.Iic t, ηs j := by
    refine Finset.sum_bij
      (fun (j : Fin (t.val + 1)) _ ↦ (⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ : Fin T))
      (fun j _ ↦ Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (congrArg (Fin.val (n := T)) heq))
      (fun k hk ↦ ⟨⟨k.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum_eq]
  refine ⟨hup, fun τ hτ ↦ hlow ⟨τ.val, Nat.lt_succ_of_le hτ⟩⟩

/-- Approximation invariant for `lipExtFt` under uniform accuracy `η`: at step `t : Fin T`
(1-indexed iteration `t.val + 1`), `lipExtFt xs raw t x ≤ f x + 2 * η * (t.val + 1)` on
`closedBall 0 R` and `f (xs τ) - 2 * η * (t.val + 1) ≤ lipExtFt xs raw t (xs τ)` for `τ ≤ t`. -/
theorem lemma_FtApprox (t : Fin T) (hR : 0 < R)
    (hxs : ∀ j : Fin T, j ≤ t → xs j ∈ Metric.closedBall 0 R)
    (hraw : ∀ j : Fin T, j ≤ t → IsApproxFirstOrderPair f R η (xs j) (raw j)) :
    (∀ x ∈ Metric.closedBall 0 R, lipExtFt xs raw t x ≤ f x + 2 * η * (t.val + 1 : ℝ)) ∧
      (∀ τ : Fin T, τ ≤ t → f (xs τ) - 2 * η * (t.val + 1 : ℝ) ≤ lipExtFt xs raw t (xs τ)) := by
  obtain ⟨hup, hlow⟩ := lipExtEnvAux_approx_variable hR (finPrefix t xs) (finPrefix t raw)
    (fun _ ↦ η)
    (fun j ↦ hxs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt))
    (fun j ↦ hraw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (Nat.le_of_lt_succ j.isLt))
  have hsum : 2 * (∑ _ : Fin (t.val + 1), η) = 2 * η * (t.val + 1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  dsimp only [lipExtFt]
  refine ⟨fun x hx ↦ by linarith [hup x hx], fun τ hτ ↦ ?_⟩
  have hτ' := hlow ⟨τ.val, Nat.lt_succ_of_le hτ⟩
  dsimp only [finPrefix] at hτ'
  linarith

end FtExtAndApprox

/-! ### 3. Online Lipschitz-Convex Extensibility (`thm_LipExt`) -/

/-- Maximum per-step oracle accuracy `max_{t : Fin T} ηs t` (equal to `0` when `T = 0`). -/
def maxStepAccuracy {T : ℕ} (ηs : Fin T → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin T)).Nonempty then Finset.univ.sup' h ηs else 0

theorem le_maxStepAccuracy {T : ℕ} (ηs : Fin T → ℝ) (t : Fin T) :
    ηs t ≤ maxStepAccuracy ηs := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨t, Finset.mem_univ t⟩
  rw [maxStepAccuracy, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' ηs (Finset.mem_univ t)

theorem maxStepAccuracy_nonneg {T : ℕ} {ηs : Fin T → ℝ} (hηs : ∀ t : Fin T, 0 ≤ ηs t) :
    0 ≤ maxStepAccuracy ηs := by
  dsimp only [maxStepAccuracy]
  split_ifs with hne
  · obtain ⟨t, _⟩ := hne
    exact (hηs t).trans (Finset.le_sup' ηs (Finset.mem_univ t))
  · exact le_rfl

section OnlineLipExt
variable {d T : ℕ} {f : Euc d → ℝ} {M R η : ℝ} {xs : Fin T → Euc d}
  {raw : Fin T → FirstOrderPair d} {oracle : Euc d → FirstOrderPair d}

/-- Variable-accuracy online Lipschitz-convex extensibility: for `M`-Lipschitz convex `f`, query
points `xs` in `closedBall 0 R`, and per-step `ηs t`-approximate pairs `raw t`, the causal sequence
`lipExtPairs xs raw` is consistent on repeated queries and admits a global
`(M + maxStepAccuracy ηs / (2 * R))`-Lipschitz convex extension within `2 * ∑ t, ηs t` of `f` on
`closedBall 0 R`. -/
theorem thm_LipExt_variable_eta {ηs : Fin T → ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R (ηs t) (xs t) (raw t)) :
    (∀ s t : Fin T, xs s = xs t → lipExtPairs xs raw s = lipExtPairs xs raw t) ∧
      ∃ F : Euc d → ℝ,
        IsLipschitzExtension (M + maxStepAccuracy ηs / (2 * R)) xs (lipExtPairs xs raw) F ∧
        ∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ 2 * ∑ t : Fin T, ηs t := by
  have hηs : ∀ t : Fin T, 0 ≤ ηs t :=
    fun t ↦ (abs_nonneg _).trans (isApproxFirstOrderPair_iff.mp (hraw t)).1
  have hmax_nonneg : 0 ≤ maxStepAccuracy ηs := maxStepAccuracy_nonneg hηs
  have hMM' : M ≤ M + maxStepAccuracy ηs / (2 * R) :=
    le_add_of_nonneg_right (div_nonneg hmax_nonneg (by positivity))
  refine ⟨fun _ _ h ↦ lipExtPairs_eq_of_query_eq h, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨f, isLipschitzExtension_iff.mpr ⟨hf_conv, hf_lip.mono hMM', fun t ↦ Fin.elim0 t⟩,
      fun x _ ↦ ?_⟩
    simp
  · let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
    have hraw_max : ∀ j : Fin T, j ≤ tLast →
        IsApproxFirstOrderPair f R (maxStepAccuracy ηs) (xs j) (raw j) :=
      fun j _ ↦ (hraw j).mono_eta hR (le_maxStepAccuracy ηs j)
    obtain ⟨hc, hl, hext⟩ := lemma_FtExt tLast hM hf_lip hraw_max
    have hFt_ext : IsLipschitzExtension (M + maxStepAccuracy ηs / (2 * R)) xs
        (lipExtPairs xs raw) (lipExtFt xs raw tLast) :=
      isLipschitzExtension_iff.mpr ⟨hc, hl, fun t ↦ hext t (Nat.le_sub_one_of_lt t.isLt)⟩
    obtain ⟨hup, hlow⟩ := lemma_FtApprox_variable_eta tLast hR (fun j _ ↦ hxs j)
      (fun j _ ↦ hraw j)
    have hIic : Finset.Iic tLast = Finset.univ := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_sub_one_of_lt j.isLt
    rw [hIic] at hup hlow
    have hδ_nonneg : 0 ≤ 2 * ∑ t : Fin T, ηs t :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun t _ ↦ hηs t)
    refine ⟨finalLipschitzExt f (lipExtFt xs raw tLast) (2 * ∑ t : Fin T, ηs t),
      lemma_finalFunc hδ_nonneg hMM' hf_conv hf_lip hFt_ext
        (fun x hx ↦ by linarith [hup x hx])
        (fun t ↦ by linarith [hlow t (Nat.le_sub_one_of_lt t.isLt)])⟩

/-- Online Lipschitz-convex extensibility directly from `η`-approximate first-order pairs `raw` at
`xs 0, ..., xs (T - 1)`. -/
theorem thm_LipExt_of_approxPairs (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R η (xs t) (raw t)) :
    (∀ s t : Fin T, xs s = xs t → lipExtPairs xs raw s = lipExtPairs xs raw t) ∧
      ∃ F : Euc d → ℝ,
        IsLipschitzExtension (M + η / (2 * R)) xs (lipExtPairs xs raw) F ∧
        ∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ 2 * η * T := by
  obtain ⟨hrep, F, hF_ext, hF_approx⟩ :=
    thm_LipExt_variable_eta (ηs := fun _ ↦ η) hR hM hf_conv hf_lip hxs hraw
  have hmax_le : maxStepAccuracy (fun _ : Fin T ↦ η) ≤ η := by
    dsimp only [maxStepAccuracy]
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun _ _ ↦ le_rfl
    · exact hη
  have hM_mono : M + maxStepAccuracy (fun _ : Fin T ↦ η) / (2 * R) ≤ M + η / (2 * R) :=
    add_le_add_right (div_le_div_of_nonneg_right hmax_le (by positivity)) M
  rw [isLipschitzExtension_iff] at hF_ext
  refine ⟨hrep, F, isLipschitzExtension_iff.mpr ⟨hF_ext.1, hF_ext.2.1.mono hM_mono, hF_ext.2.2⟩,
    fun x hx ↦ ?_⟩
  have hsum : (2 : ℝ) * (∑ _ : Fin T, η) = 2 * η * T := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith [hF_approx x hx]

/-- Online first-order Lipschitz-convex extensibility: given an `M`-Lipschitz convex function `f`,
a sequence `xs` in `closedBall 0 R`, and an `η`-approximate first-order oracle on `closedBall 0 R`,
`lipExtFilter d T` probes `oracle` only at `xs 0, ..., xs (T - 1)` and produces repeated-query
consistent pairs admitting a global `(M + η / (2 * R))`-Lipschitz convex extension `F` satisfying
`|F x - f x| ≤ 2 * η * T` on `closedBall 0 R`. -/
theorem thm_LipExt (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    let pairs := lipExtPairs xs (fun t ↦ oracle (xs t))
    (∀ s t : Fin T, xs s = xs t → pairs s = pairs t) ∧
      ∃ F : Euc d → ℝ,
        IsLipschitzExtension (M + η / (2 * R)) xs pairs F ∧
        ∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ 2 * η * T :=
  thm_LipExt_of_approxPairs hR hM hη hf_conv hf_lip hxs
    (fun t ↦ isApproxFirstOrderOracleOn_iff.mp horacle (xs t) (hxs t))

/-- Closed-ball `IsLipschitzExtensionOnBall` corollary of `thm_LipExt`. -/
theorem thm_LipExt_onBall (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    let pairs := lipExtPairs xs (fun t ↦ oracle (xs t))
    (∀ s t : Fin T, xs s = xs t → pairs s = pairs t) ∧
      ∃ F : Euc d → ℝ,
        IsLipschitzExtensionOnBall R (M + η / (2 * R)) xs pairs F ∧
        ∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ 2 * η * T := by
  obtain ⟨hrep, F, hF_ext, hF_approx⟩ := thm_LipExt hR hM hη hf_conv hf_lip hxs horacle
  exact ⟨hrep, F, hF_ext.isLipschitzExtensionOnBall hxs, hF_approx⟩

/-- Packaging `thm_LipExt` with `exists_exactFirstOrderOracle_of_isLipschitzExtension`: produces
both the global `(M + η / (2 * R))`-Lipschitz convex extension `F` and a global exact first-order
oracle for `F` agreeing with `lipExtPairs xs (fun t ↦ oracle (xs t))` at all `xs t`. -/
theorem exists_exactOracle_of_approxOracleOn (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    ∃ (F : Euc d → ℝ) (exactOracle : Euc d → FirstOrderPair d),
      ConvexOn ℝ Set.univ F ∧ IsMLipschitz (M + η / (2 * R)) F ∧
      (∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ 2 * η * T) ∧
      IsExactFirstOrderOracle F exactOracle ∧
      ∀ t : Fin T, exactOracle (xs t) = lipExtPairs xs (fun j ↦ oracle (xs j)) t := by
  obtain ⟨hrep, F, hF_ext, hF_approx⟩ := thm_LipExt hR hM hη hf_conv hf_lip hxs horacle
  obtain ⟨exactOracle, hexact, hagree⟩ :=
    exists_exactFirstOrderOracle_of_isLipschitzExtension hF_ext hrep
  obtain ⟨hc, hl, _⟩ := isLipschitzExtension_iff.mp hF_ext
  exact ⟨F, exactOracle, hc, hl, hF_approx, hexact, hagree⟩

end OnlineLipExt

/-! ### 4. Black-Box Approximate-to-Exact Wrapper and Main Nonsmooth Transfer Theorems -/

/-- Black-box Approximate-to-Exact optimization wrapper transforming an exact `T`-step first-order
algorithm `alg` via the online filter `lipExtFilter d T`. -/
def approxToExactAlg {d T : ℕ} (alg : FirstOrderAlg d T) : FirstOrderAlg d T :=
  alg.wrapOnline (lipExtFilter d T)

theorem approxToExactAlg_def {d T : ℕ} (alg : FirstOrderAlg d T) :
    approxToExactAlg alg = alg.wrapOnline (lipExtFilter d T) := by rfl

/-- Online first-order procedure adapting a sequence of time-varying approximate first-order oracles
`stepOracles : Fin T → Euc d → FirstOrderPair d` via `lipExtFilter d T`. -/
def approxToExactOnlineProc {d T : ℕ} (stepOracles : Fin T → Euc d → FirstOrderPair d) :
    OnlineFirstOrderProc d T :=
  fun t xs ↦ lipExtFilter d T t xs
    (fun j ↦ stepOracles ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ (xs j))

section MainTransfer
variable {d T : ℕ} {X : Set (Euc d)} {f : Euc d → ℝ} {M R η errM' : ℝ}
  {alg : FirstOrderAlg d T} {oracle : Euc d → FirstOrderPair d}

private lemma inClassF0_of_closed_subset_ball {M' : ℝ} {F : Euc d → ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : IsMLipschitz M' F) :
    InClassF0 X M' R F := by
  have hX_compact : IsCompact X := (isCompact_closedBall 0 R).of_isClosed_subset hX_closed hX_sub
  obtain ⟨xStarF, hxStarF, hminF⟩ := hX_compact.exists_isMinOn hX_ne hF_lip.continuous.continuousOn
  exact inClassF0_iff.mpr ⟨hF_conv, hF_lip, xStarF, ⟨hxStarF, hX_sub hxStarF⟩, hminF⟩

private lemma transfer_bound_of_exactOracle {M' δ : ℝ} {F : Euc d → ℝ}
    {exactOracle : Euc d → FirstOrderPair d} {xBar xStar : Euc d}
    (hX_closed : IsClosed X) (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hxStar : xStar ∈ X ∩ Metric.closedBall 0 R) (hmin : IsMinOn f X xStar)
    (halg : HasExactGuaranteeF0 X M' R errM' alg)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : IsMLipschitz M' F)
    (hF_approx : ∀ x ∈ Metric.closedBall 0 R, |F x - f x| ≤ δ)
    (hexact : IsExactFirstOrderOracle F exactOracle)
    (hrun : xBar = alg.runWithOracle exactOracle) :
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 2 * δ := by
  have hF_class : InClassF0 X M' R F :=
    inClassF0_of_closed_subset_ball ⟨xStar, hxStar.1⟩ hX_closed hX_sub hF_conv hF_lip
  obtain ⟨hxBar_mem, hF_xBar⟩ :=
    hasExactGuaranteeF0_iff.mp halg F hF_class exactOracle
      (isExactFirstOrderOracle_iff.mp hexact)
  rw [← hrun] at hxBar_mem hF_xBar
  have hxBar_approx := (abs_le.mp (hF_approx _ (hX_sub hxBar_mem))).1
  have hxStar_approx := (abs_le.mp (hF_approx xStar hxStar.2)).2
  have hoptF_le : optVal X F ≤ F xStar := optVal_le_of_mem hF_class.bddBelow_image hxStar.1
  have hoptf_eq : optVal X f = f xStar := optVal_eq_of_isMinOn hxStar.1 hmin
  refine ⟨hxBar_mem, ?_⟩
  linarith

/-- The modified first-order pairs fed internally to `alg` by `approxToExactAlg alg` coincide with
`lipExtPairs` evaluated along the query trajectory of `approxToExactAlg alg`. -/
theorem wrappedPairs_approxToExactAlg_eq (alg : FirstOrderAlg d T)
    (oracle : Euc d → FirstOrderPair d) :
    alg.wrappedPairs (lipExtFilter d T) oracle =
      lipExtPairs ((approxToExactAlg alg).queriesWithOracle oracle)
        (fun j ↦ oracle ((approxToExactAlg alg).queriesWithOracle oracle j)) := by
  funext t
  exact alg.wrappedPairs_apply (lipExtFilter d T) oracle t

/-- Running `approxToExactAlg alg` against `oracle` evaluates `alg.output` on `lipExtPairs` along
the query trajectory of `approxToExactAlg alg`. -/
theorem runWithOracle_approxToExactAlg (alg : FirstOrderAlg d T)
    (oracle : Euc d → FirstOrderPair d) :
    (approxToExactAlg alg).runWithOracle oracle =
      alg.output (lipExtPairs ((approxToExactAlg alg).queriesWithOracle oracle)
        (fun j ↦ oracle ((approxToExactAlg alg).queriesWithOracle oracle j))) := by
  rw [approxToExactAlg_def]
  exact congrArg alg.output (wrappedPairs_approxToExactAlg_eq alg oracle)

/-- Universal black-box transfer theorem for nonsmooth Lipschitz convex optimization over
`InClassF0 X M R`: given closed `X ⊆ closedBall 0 R` and a `T`-step algorithm `alg` querying in
`closedBall 0 R` with exact error guarantee `errM'` on `InClassF0 X (M + η / (2 * R)) R`, running
`approxToExactAlg alg` against any `η`-approximate first-order oracle on `closedBall 0 R` outputs
`xBar ∈ X` satisfying `f xBar ≤ optVal X f + errM' + 4 * η * T`. -/
theorem thm_main (hX_closed : IsClosed X) (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η) (hq : QueriesInBall R alg)
    (halg : HasExactGuaranteeF0 X (M + η / (2 * R)) R errM' alg) (hf : InClassF0 X M R f)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    let xBar := (approxToExactAlg alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 4 * η * T := by
  obtain ⟨hf_conv, hf_lip, xStar, hxStar, hmin⟩ := inClassF0_iff.mp hf
  let xs := (approxToExactAlg alg).queriesWithOracle oracle
  have hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R :=
    (hq.wrapOnline (lipExtFilter d T)).queriesWithOracle_mem oracle
  obtain ⟨F, exactOracle, hF_conv, hF_lip, hF_approx, hexact, hagree⟩ :=
    exists_exactOracle_of_approxOracleOn hR hM hη hf_conv hf_lip hxs horacle
  have hrun : (approxToExactAlg alg).runWithOracle oracle = alg.runWithOracle exactOracle := by
    refine alg.runWithOracle_wrapOnline_eq (lipExtFilter d T) oracle exactOracle fun t ↦ ?_
    rw [wrappedPairs_approxToExactAlg_eq]
    exact hagree t
  obtain ⟨hxBar_mem, hbound⟩ := transfer_bound_of_exactOracle hX_closed hX_sub hxStar hmin halg
    hF_conv hF_lip hF_approx hexact hrun
  exact ⟨hxBar_mem, by linarith⟩

/-- Specialization of `thm_main` to a global `η`-approximate first-order oracle
`IsApproxFirstOrderOracle f R η oracle`. -/
theorem thm_main_of_isApproxFirstOrderOracle (hX_closed : IsClosed X)
    (hX_sub : X ⊆ Metric.closedBall 0 R) (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hq : QueriesInBall R alg) (halg : HasExactGuaranteeF0 X (M + η / (2 * R)) R errM' alg)
    (hf : InClassF0 X M R f) (horacle : IsApproxFirstOrderOracle f R η oracle) :
    let xBar := (approxToExactAlg alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 4 * η * T :=
  thm_main hX_closed hX_sub hR hM hη hq halg hf (horacle.isApproxFirstOrderOracleOn _)

/-- Infimum-based nonsmooth transfer theorem on arbitrary nonempty `X ⊆ closedBall 0 R` (without
assuming `IsClosed X` or attainment of a minimizer): when `alg` guarantees `optVal X F + errM'` on
every `(M + η / (2 * R))`-Lipschitz convex `F` bounded below on `X`, `approxToExactAlg alg` outputs
`xBar ∈ X` satisfying `f xBar ≤ optVal X f + errM' + 4 * η * T`. -/
theorem thm_main_sInf (hX_ne : X.Nonempty) (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η) (hq : QueriesInBall R alg)
    (halg : ∀ F, ConvexOn ℝ Set.univ F → IsMLipschitz (M + η / (2 * R)) F →
      BddBelow (F '' X) → ∀ exactOracle, IsExactFirstOrderOracle F exactOracle →
        alg.runWithOracle exactOracle ∈ X ∧
          F (alg.runWithOracle exactOracle) ≤ optVal X F + errM')
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : IsMLipschitz M f)
    (horacle : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    let xBar := (approxToExactAlg alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 4 * η * T := by
  let xs := (approxToExactAlg alg).queriesWithOracle oracle
  have hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R :=
    (hq.wrapOnline (lipExtFilter d T)).queriesWithOracle_mem oracle
  obtain ⟨F, exactOracle, hF_conv, hF_lip, hF_approx, hexact, hagree⟩ :=
    exists_exactOracle_of_approxOracleOn hR hM hη hf_conv hf_lip hxs horacle
  have hrun : (approxToExactAlg alg).runWithOracle oracle = alg.runWithOracle exactOracle := by
    refine alg.runWithOracle_wrapOnline_eq (lipExtFilter d T) oracle exactOracle fun t ↦ ?_
    rw [wrappedPairs_approxToExactAlg_eq]
    exact hagree t
  have hbdd_F : BddBelow (F '' X) :=
    (bddBelow_image_of_isCompact (isCompact_closedBall 0 R) hF_lip.continuous).mono
      (Set.image_mono hX_sub)
  have hbdd_f : BddBelow (f '' X) :=
    (bddBelow_image_of_isCompact (isCompact_closedBall 0 R) hf_lip.continuous).mono
      (Set.image_mono hX_sub)
  obtain ⟨hxBar_mem, hF_xBar⟩ := halg F hF_conv hF_lip hbdd_F exactOracle hexact
  rw [← hrun] at hxBar_mem hF_xBar
  have hxBar_approx := (abs_le.mp (hF_approx _ (hX_sub hxBar_mem))).1
  have hopt_diff := (abs_le.mp (abs_optVal_sub_le_of_forall_abs_sub_le hX_ne hbdd_F hbdd_f
    fun x hx ↦ hF_approx x (hX_sub hx))).2
  refine ⟨hxBar_mem, ?_⟩
  linarith

/-- Variable-accuracy transfer theorem for `approxToExactAlg alg` (adaptive to unknown per-step
accuracies `ηs : Fin T → ℝ`): when at each step `t` the oracle response at query point `x_t` is
`ηs t`-approximate, `approxToExactAlg alg` returns `xBar ∈ X` with additive error
`errM' + 4 * ∑ t : Fin T, ηs t` at effective Lipschitz constant
`M' = M + maxStepAccuracy ηs / (2 * R)`. -/
theorem thm_main_variable_eta {ηs : Fin T → ℝ} (hX_closed : IsClosed X)
    (hX_sub : X ⊆ Metric.closedBall 0 R) (hR : 0 < R) (hM : 0 ≤ M) (hq : QueriesInBall R alg)
    (halg : HasExactGuaranteeF0 X (M + maxStepAccuracy ηs / (2 * R)) R errM' alg)
    (hf : InClassF0 X M R f)
    (horacle : ∀ t : Fin T,
      let x_t := (approxToExactAlg alg).queriesWithOracle oracle t
      IsApproxFirstOrderPair f R (ηs t) x_t (oracle x_t)) :
    let xBar := (approxToExactAlg alg).runWithOracle oracle
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 4 * ∑ t : Fin T, ηs t := by
  obtain ⟨hf_conv, hf_lip, xStar, hxStar, hmin⟩ := inClassF0_iff.mp hf
  let xs := (approxToExactAlg alg).queriesWithOracle oracle
  have hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R :=
    (hq.wrapOnline (lipExtFilter d T)).queriesWithOracle_mem oracle
  obtain ⟨hrep, F, hF_ext, hF_approx⟩ :=
    thm_LipExt_variable_eta hR hM hf_conv hf_lip hxs horacle
  obtain ⟨exactOracle, hexact, hagree⟩ :=
    exists_exactFirstOrderOracle_of_isLipschitzExtension hF_ext hrep
  obtain ⟨hF_conv, hF_lip, _⟩ := isLipschitzExtension_iff.mp hF_ext
  have hrun : (approxToExactAlg alg).runWithOracle oracle = alg.runWithOracle exactOracle := by
    refine alg.runWithOracle_wrapOnline_eq (lipExtFilter d T) oracle exactOracle fun t ↦ ?_
    rw [wrappedPairs_approxToExactAlg_eq]
    exact hagree t
  obtain ⟨hxBar_mem, hbound⟩ := transfer_bound_of_exactOracle hX_closed hX_sub hxStar hmin halg
    hF_conv hF_lip hF_approx hexact hrun
  exact ⟨hxBar_mem, by linarith⟩

/-- Time-varying oracle transfer theorem via `approxToExactOnlineProc`: given a sequence of
iteration-dependent oracles `stepOracles t` satisfying
`IsApproxFirstOrderOracleOn (closedBall 0 R) f R (ηs t) (stepOracles t)` (allowing distinct noisy
responses even on repeated query points), `alg.runOnline (approxToExactOnlineProc stepOracles)`
returns `xBar ∈ X` with `f xBar ≤ optVal X f + errM' + 4 * ∑ t : Fin T, ηs t`. -/
theorem thm_main_variable_eta_stepOracles {ηs : Fin T → ℝ}
    {stepOracles : Fin T → Euc d → FirstOrderPair d}
    (hX_closed : IsClosed X) (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hR : 0 < R) (hM : 0 ≤ M) (hq : QueriesInBall R alg)
    (halg : HasExactGuaranteeF0 X (M + maxStepAccuracy ηs / (2 * R)) R errM' alg)
    (hf : InClassF0 X M R f)
    (horacles : ∀ t : Fin T,
      IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R (ηs t) (stepOracles t)) :
    let xBar := alg.runOnline (approxToExactOnlineProc stepOracles)
    xBar ∈ X ∧ f xBar ≤ optVal X f + errM' + 4 * ∑ t : Fin T, ηs t := by
  obtain ⟨hf_conv, hf_lip, xStar, hxStar, hmin⟩ := inClassF0_iff.mp hf
  let proc := approxToExactOnlineProc stepOracles
  let xs := alg.queriesOnline proc
  let raw : Fin T → FirstOrderPair d := fun t ↦ stepOracles t (xs t)
  have hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R := fun t ↦ hq.nextQuery_mem t _
  have hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R (ηs t) (xs t) (raw t) :=
    fun t ↦ isApproxFirstOrderOracleOn_iff.mp (horacles t) (xs t) (hxs t)
  obtain ⟨hrep, F, hF_ext, hF_approx⟩ :=
    thm_LipExt_variable_eta hR hM hf_conv hf_lip hxs hraw
  obtain ⟨exactOracle, hexact, hagree⟩ :=
    exists_exactFirstOrderOracle_of_isLipschitzExtension hF_ext hrep
  obtain ⟨hF_conv, hF_lip, _⟩ := isLipschitzExtension_iff.mp hF_ext
  have hrun : alg.runOnline proc = alg.runWithOracle exactOracle := by
    refine alg.runOnline_eq_runWithOracle proc exactOracle fun t ↦ ?_
    rw [hagree t, alg.responsesOnline_apply]
    rfl
  obtain ⟨hxBar_mem, hbound⟩ := transfer_bound_of_exactOracle hX_closed hX_sub hxStar hmin halg
    hF_conv hF_lip hF_approx hexact hrun
  exact ⟨hxBar_mem, by linarith⟩

end MainTransfer

end Papers.arxiv_2406_00576
