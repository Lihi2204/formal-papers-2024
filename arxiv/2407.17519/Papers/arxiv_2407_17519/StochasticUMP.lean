module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Klimza, Alexander Gasnikov, Fedor
   Stonyakin, Mohammad Alkousa, "Universal methods for variational inequalities: deterministic
   and stochastic cases", arXiv:2407.17519v2 (submitted 2024-07-17; updated 2024-10-03),
   https://arxiv.org/abs/2407.17519v2. Original paper copyright (c) 2024 Anton Klimza, Alexander
   Gasnikov, Fedor Stonyakin, and Mohammad Alkousa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization code licensed under
   Apache-2.0; see formalization.yaml); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2407_17519.Preliminaries
public import Papers.arxiv_2407_17519.ProximalStep

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Universal Mirror Proximal Method in the Stochastic Setting: Recurrence and Step-Size Bounds

This module formalizes the stochastic Universal Mirror Proximal (UMP) recurrence on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`): the adaptive two-step stochastic proximal recurrence and ergodic
averages, samplewise feasibility and step-size monotonicity, finite-history factorization, joint
Borel measurability and stream-based independence, conditioned stochastic oracle variance and
orthogonality bounds, and samplewise and expected adaptive step-size bounds across all Hölder
exponents $\nu \in [0, 1]$ without external integrability hypotheses, all proved under standard
Lean axioms.

## Main declarations

- **Recurrence and invariants**: `stochUMPInitL`, `stochUMPIter`, `stochUMPZ`, `stochUMPL`,
  `stochUMPW`, `stochUMPAvg`, `stochUMPZ_mem`, `stochUMPW_mem`, `stochUMPAvg_mem`,
  `stochUMPL_mono`, `stochUMPL_nonneg`.
- **Finite-history factorization, measurability, and independence**: `stochUMPHistIter`,
  `stochUMPHistW`, `stochUMPIter_eq_stochUMPHistIter`, `stochUMPW_eq_stochUMPHistW`,
  `measurable_stochUMPHistIter`, `measurable_stochUMPHistW`, `stochUMPStream`, `stochUMPRangeHist`,
  `measurable_stochUMPStream`, `iIndepFun_stochUMPStream_const`, `measurable_stochUMPRangeHist`,
  `stochUMPRangeHist_stochUMPStream`, `indepFun_stochUMPStream_range`, `indepFun_stochUMPStream_Z`,
  `indepFun_stochUMPStream_W`, `indepFun_stochUMPStream_WZL`, `measurable_stochUMPZ`,
  `measurable_stochUMPL`, `measurable_stochUMPW`, `measurable_stochUMPAvg`,
  `measurable_viGap_stochUMPAvg`, `indepFun_stochUMPZ_noise`, `indepFun_stochUMPW_noise`,
  `indepFun_stochUMPWZL_noise`, `ae_mk_stochUMPStream_of_pair`, `ae_mk_stochUMPStream`.
- **Conditioned stochastic oracle bounds**:
  `IsStochasticVIOracle.integrable_norm_sub_sq_and_integral_le`,
  `IsStochasticVIOracle.integrable_inner_sub_and_integral_eq_zero`.
- **Samplewise and expected step-size bounds**: `integrable_sqrt_and_integral_le`,
  `stochUMPL_le_samplewise`, `integrable_and_integral_stochUMPL_stochUMPStream`,
  `integrable_stochUMPL`, `integral_stochUMPL_le`, `integrable_stochUMPL_init`,
  `integral_stochUMPL_init_le`, `integral_stochUMPL_init_le_norm_add_sigma`.

## Source correspondence

Anchored to `arXiv:2407.17519v2` (`cas-sc-template.tex`, Section 3.2, lines 548–776):
- Algorithm 2 (lines 551–563): `stochUMPInitL`, `stochUMPIter`, `stochUMPZ`, `stochUMPW`,
  `stochUMPL`, `stochUMPAvg`.
- Lemma 4 (compiled fourth lemma, lines 669–776): `stochUMPL_le_samplewise`, `integrable_stochUMPL`,
  `integral_stochUMPL_le`, `integrable_stochUMPL_init`, `integral_stochUMPL_init_le`,
  `integral_stochUMPL_init_le_norm_add_sigma` (amended step-size bounds).

For mathematical notes on the $(k + 1)$-iterate indexing and two-step oracle noise adjustments
in Algorithm 2 and Lemma 4, see `README.md` (`## Formalization Notes`,
Section 3).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_17519

/-! ### Stochastic Universal Mirror Proximal Recurrence and Samplewise Invariants -/

section RecurrenceAndInvariants

variable {n : ℕ} {Ξ : Type*}

/-- Initial step-size scale $L_0 = \|g(z_0, \xi_{z_0})\|$ sampled at $z_0$. -/
@[expose] noncomputable def stochUMPInitL
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin n)) (ξ₀ : Ξ) : ℝ := ‖gStoch z₀ ξ₀‖

/-- Definitional unfolding of `stochUMPInitL`. -/
theorem stochUMPInitL_def (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin n)) (ξ₀ : Ξ) : stochUMPInitL gStoch z₀ ξ₀ = ‖gStoch z₀ ξ₀‖ := rfl

/-- Nonnegativity of `stochUMPInitL`. -/
@[simp]
theorem stochUMPInitL_nonneg (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin n)) (ξ₀ : Ξ) : 0 ≤ stochUMPInitL gStoch z₀ ξ₀ := norm_nonneg _

section ExplicitParams

variable (Q : Set (EuclideanSpace ℝ (Fin n)))
  (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
  (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (L₀ : ℝ) (ξZ ξW : ℕ → Ξ)

/-- Sample-path state recurrence `(z_k, L_k)` of the stochastic Universal Mirror Proximal method. -/
@[expose] noncomputable def stochUMPIter : ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (z₀, L₀)
  | k + 1 =>
    let p := stochUMPIter k
    let w := proxMin Q (gStoch p.1 (ξZ k)) p.1 p.2
    let zNext := proxMin Q (gStoch w (ξW k)) p.1 p.2
    (zNext, umpNextL D p.2 (gStoch w (ξW k)) w p.1 zNext)

/-- Initial state `(z₀, L₀)` of `stochUMPIter`. -/
@[simp, grind =]
theorem stochUMPIter_zero : stochUMPIter Q gStoch D z₀ L₀ ξZ ξW 0 = (z₀, L₀) := rfl

/-- One-step unfolding of `stochUMPIter` at `k + 1`. -/
theorem stochUMPIter_succ (k : ℕ) :
    stochUMPIter Q gStoch D z₀ L₀ ξZ ξW (k + 1) =
      let p := stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k
      let w := proxMin Q (gStoch p.1 (ξZ k)) p.1 p.2
      let zNext := proxMin Q (gStoch w (ξW k)) p.1 p.2
      (zNext, umpNextL D p.2 (gStoch w (ξW k)) w p.1 zNext) := rfl

/-- Proximal center sequence `z_k` of the stochastic Universal Mirror Proximal method. -/
@[expose] noncomputable def stochUMPZ (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k).1

/-- Definitional unfolding of `stochUMPZ`. -/
theorem stochUMPZ_def (k : ℕ) :
    stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k = (stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k).1 := rfl

/-- Initial iterate `stochUMPZ ... 0 = z₀`. -/
@[simp, grind =]
theorem stochUMPZ_zero : stochUMPZ Q gStoch D z₀ L₀ ξZ ξW 0 = z₀ := rfl

/-- Adaptive regularization parameter sequence `L_k` of the stochastic UMP method. -/
@[expose] noncomputable def stochUMPL (k : ℕ) : ℝ := (stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k).2

/-- Definitional unfolding of `stochUMPL`. -/
theorem stochUMPL_def (k : ℕ) :
    stochUMPL Q gStoch D z₀ L₀ ξZ ξW k = (stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k).2 := rfl

/-- Initial adaptive parameter `stochUMPL ... 0 = L₀`. -/
@[simp, grind =]
theorem stochUMPL_zero : stochUMPL Q gStoch D z₀ L₀ ξZ ξW 0 = L₀ := rfl

/-- Extragradient intermediate sequence `w_k = proxMin Q (gStoch z_k (ξZ k)) z_k L_k`. -/
@[expose] noncomputable def stochUMPW (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  proxMin Q (gStoch (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k) (ξZ k))
    (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k) (stochUMPL Q gStoch D z₀ L₀ ξZ ξW k)

/-- Definitional unfolding of `stochUMPW`. -/
theorem stochUMPW_def (k : ℕ) :
    stochUMPW Q gStoch D z₀ L₀ ξZ ξW k =
      proxMin Q (gStoch (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k) (ξZ k))
        (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k) (stochUMPL Q gStoch D z₀ L₀ ξZ ξW k) := rfl

/-- Initial intermediate point `stochUMPW ... 0`. -/
@[simp, grind =]
theorem stochUMPW_zero : stochUMPW Q gStoch D z₀ L₀ ξZ ξW 0 = proxMin Q (gStoch z₀ (ξZ 0)) z₀ L₀ :=
  rfl

/-- Step recurrence for `stochUMPZ` at `k + 1`. -/
theorem stochUMPZ_succ (k : ℕ) :
    stochUMPZ Q gStoch D z₀ L₀ ξZ ξW (k + 1) =
      proxMin Q (gStoch (stochUMPW Q gStoch D z₀ L₀ ξZ ξW k) (ξW k))
        (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k) (stochUMPL Q gStoch D z₀ L₀ ξZ ξW k) := rfl

/-- Step recurrence for `stochUMPL` at `k + 1`. -/
theorem stochUMPL_succ (k : ℕ) :
    stochUMPL Q gStoch D z₀ L₀ ξZ ξW (k + 1) =
      umpNextL D (stochUMPL Q gStoch D z₀ L₀ ξZ ξW k)
        (gStoch (stochUMPW Q gStoch D z₀ L₀ ξZ ξW k) (ξW k))
        (stochUMPW Q gStoch D z₀ L₀ ξZ ξW k)
        (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k)
        (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW (k + 1)) := rfl

/-- Ergodic `(k + 1)`-iterate average $\widehat{w}_k = \frac{1}{k + 1}\sum_{i=0}^k w_i$. -/
@[expose] noncomputable def stochUMPAvg (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), stochUMPW Q gStoch D z₀ L₀ ξZ ξW i

/-- Definitional unfolding of `stochUMPAvg`. -/
theorem stochUMPAvg_def (k : ℕ) :
    stochUMPAvg Q gStoch D z₀ L₀ ξZ ξW k =
      ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), stochUMPW Q gStoch D z₀ L₀ ξZ ξW i := rfl

/-- At `k = 0`, the ergodic average equals `stochUMPW ... 0`. -/
@[simp, grind =]
theorem stochUMPAvg_zero :
    stochUMPAvg Q gStoch D z₀ L₀ ξZ ξW 0 = stochUMPW Q gStoch D z₀ L₀ ξZ ξW 0 := by
  simp [stochUMPAvg_def]

/-- Recursive relation for `stochUMPAvg` at `k + 1`. -/
theorem stochUMPAvg_succ (k : ℕ) :
    stochUMPAvg Q gStoch D z₀ L₀ ξZ ξW (k + 1) =
      (((k : ℝ) + 1 + 1)⁻¹) •
        (((k : ℝ) + 1) • stochUMPAvg Q gStoch D z₀ L₀ ξZ ξW k +
          stochUMPW Q gStoch D z₀ L₀ ξZ ξW (k + 1)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [stochUMPAvg_def, stochUMPAvg_def, Finset.sum_range_succ, smul_smul,
    mul_inv_cancel₀ hk1, one_smul]
  push_cast; rfl

/-- Samplewise monotonicity of the adaptive regularization sequence `stochUMPL`. -/
theorem stochUMPL_mono : Monotone (stochUMPL Q gStoch D z₀ L₀ ξZ ξW) :=
  monotone_nat_of_le_succ fun k ↦ by rw [stochUMPL_succ]; exact le_umpNextL _ _ _ _ _ _

end ExplicitParams

variable {Q : Set (EuclideanSpace ℝ (Fin n))}
  {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {D L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {ξZ ξW : ℕ → Ξ}

/-- Every proximal center `stochUMPZ ... k` belongs to `Q` when `Q` is compact, convex, and
`z₀ ∈ Q`. -/
theorem stochUMPZ_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (k : ℕ) :
    stochUMPZ Q gStoch D z₀ L₀ ξZ ξW k ∈ Q := by
  cases k with
  | zero => exact hz₀
  | succ _ => rw [stochUMPZ_succ]; exact proxMin_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ _ _ _

/-- Every intermediate point `stochUMPW ... k` belongs to `Q` on a nonempty compact convex `Q`. -/
theorem stochUMPW_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (k : ℕ) : stochUMPW Q gStoch D z₀ L₀ ξZ ξW k ∈ Q := by
  rw [stochUMPW_def]; exact proxMin_mem hQ_comp hQ_conv hQ_ne _ _ _

/-- Every ergodic average `stochUMPAvg ... k` belongs to `Q` on a nonempty compact convex `Q`. -/
theorem stochUMPAvg_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (k : ℕ) : stochUMPAvg Q gStoch D z₀ L₀ ξZ ξW k ∈ Q := by
  rw [stochUMPAvg_def, Finset.smul_sum]
  refine hQ_conv.sum_mem (fun _ _ ↦ by positivity) ?_
    (fun i _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Samplewise nonnegativity of `stochUMPL` whenever `0 ≤ L₀`. -/
theorem stochUMPL_nonneg (hL₀ : 0 ≤ L₀) (k : ℕ) :
    0 ≤ stochUMPL Q gStoch D z₀ L₀ ξZ ξW k :=
  hL₀.trans (stochUMPL_mono Q gStoch D z₀ L₀ ξZ ξW (Nat.zero_le k))

end RecurrenceAndInvariants

/-! ### Finite-History Factorization, Measurability, and Independence -/

section MeasurabilityAndIndependence

/-- Finite-history state map computing `(z_k, L_k)` from `(L₀, (ξZ_0, ξW_0), ...,
(ξZ_{k-1}, ξW_{k-1}))`. -/
@[expose] noncomputable def stochUMPHistIter {n : ℕ} {Ξ : Type*}
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) :
    (k : ℕ) → ℝ × (Fin k → Ξ × Ξ) → EuclideanSpace ℝ (Fin n) × ℝ
  | 0, h => (z₀, h.1)
  | k + 1, h =>
    let p := stochUMPHistIter Q gStoch D z₀ k (h.1, fun j ↦ h.2 j.castSucc)
    let xi := h.2 (Fin.last k)
    let w := proxMin Q (gStoch p.1 xi.1) p.1 p.2
    let zNext := proxMin Q (gStoch w xi.2) p.1 p.2
    (zNext, umpNextL D p.2 (gStoch w xi.2) w p.1 zNext)

/-- Finite-history intermediate-point map computing `w_k` from history and `ξZ_k`. -/
@[expose] noncomputable def stochUMPHistW {n : ℕ} {Ξ : Type*}
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hw : (ℝ × (Fin k → Ξ × Ξ)) × Ξ) : EuclideanSpace ℝ (Fin n) :=
  let p := stochUMPHistIter Q gStoch D z₀ k hw.1
  proxMin Q (gStoch p.1 hw.2) p.1 p.2

/-- Exact factorization of `stochUMPIter ... k` through the first `k` noise pairs and `L₀`. -/
theorem stochUMPIter_eq_stochUMPHistIter {n : ℕ} {Ξ : Type*}
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (L₀ : ℝ) (ξZ ξW : ℕ → Ξ) (k : ℕ) :
    stochUMPIter Q gStoch D z₀ L₀ ξZ ξW k =
      stochUMPHistIter Q gStoch D z₀ k (L₀, fun j : Fin k ↦ (ξZ j, ξW j)) := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [stochUMPIter_succ, stochUMPHistIter, Fin.val_castSucc, Fin.val_last, ih]

/-- Exact factorization of `stochUMPW ... k` through the first `k` noise pairs, `L₀`, and `ξZ k`. -/
theorem stochUMPW_eq_stochUMPHistW {n : ℕ} {Ξ : Type*}
    (Q : Set (EuclideanSpace ℝ (Fin n)))
    (gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (L₀ : ℝ) (ξZ ξW : ℕ → Ξ) (k : ℕ) :
    stochUMPW Q gStoch D z₀ L₀ ξZ ξW k =
      stochUMPHistW Q gStoch D z₀ k ((L₀, fun j : Fin k ↦ (ξZ j, ξW j)), ξZ k) := by
  rw [stochUMPW_def, stochUMPZ_def, stochUMPL_def, stochUMPIter_eq_stochUMPHistIter]; rfl

/-- Joint Borel measurability of the finite-history state map `stochUMPHistIter ... k`. -/
theorem measurable_stochUMPHistIter {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable (stochUMPHistIter Q gStoch D z₀ k) := by
  induction k with
  | zero => exact measurable_const.prodMk measurable_fst
  | succ m ih =>
    have hres : Measurable (fun h : ℝ × (Fin (m + 1) → Ξ × Ξ) ↦
        (h.1, fun j : Fin m ↦ h.2 (Fin.castSucc j))) :=
      measurable_fst.prodMk (Measurable.of_eval fun j : Fin m ↦
        (measurable_pi_apply (a := Fin.castSucc j)).comp
          (measurable_snd (α := ℝ) (β := Fin (m + 1) → Ξ × Ξ)))
    have mp := ih.comp hres
    have mz := measurable_fst.comp mp
    have mL := measurable_snd.comp mp
    have mxi : Measurable (fun h : ℝ × (Fin (m + 1) → Ξ × Ξ) ↦ h.2 (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp measurable_snd
    have mw := measurable_proxMin_comp hQ_comp hQ_conv hQ_ne
      (hgStoch.comp (mz.prodMk (measurable_fst.comp mxi))) mz mL
    have mgw := hgStoch.comp (mw.prodMk (measurable_snd.comp mxi))
    have mzNext := measurable_proxMin_comp hQ_comp hQ_conv hQ_ne mgw mz mL
    exact mzNext.prodMk (measurable_umpNextL_comp D mL mgw mw mz mzNext)

/-- Joint Borel measurability of the finite-history intermediate-point map `stochUMPHistW ... k`. -/
theorem measurable_stochUMPHistW {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable (stochUMPHistW Q gStoch D z₀ k) := by
  have mp : Measurable (fun hw : (ℝ × (Fin k → Ξ × Ξ)) × Ξ ↦
      stochUMPHistIter Q gStoch D z₀ k hw.1) :=
    (measurable_stochUMPHistIter hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp measurable_fst
  exact measurable_proxMin_comp hQ_comp hQ_conv hQ_ne
    (hgStoch.comp ((measurable_fst.comp mp).prodMk measurable_snd))
    (measurable_fst.comp mp) (measurable_snd.comp mp)

/-- Interleaved noise stream packing `(ξ₀, (ξZ 0, ξW 0), (ξZ 1, ξW 1), ...)` into a single
`ℕ`-indexed sequence of random variables. -/
@[expose] def stochUMPStream {Ω Ξ : Type*} (ξ₀ : Ω → Ξ) (ξZ ξW : ℕ → Ω → Ξ) : ℕ → Ω → Ξ
  | 0 => ξ₀
  | m + 1 => if m % 2 = 0 then ξZ (m / 2) else ξW (m / 2)

/-- Initial element `stochUMPStream ξ₀ ξZ ξW 0 = ξ₀`. -/
@[simp, grind =]
theorem stochUMPStream_zero {Ω Ξ : Type*} (ξ₀ : Ω → Ξ) (ξZ ξW : ℕ → Ω → Ξ) :
    stochUMPStream ξ₀ ξZ ξW 0 = ξ₀ := rfl

/-- Step unfolding `stochUMPStream ξ₀ ξZ ξW (m + 1)`. -/
theorem stochUMPStream_succ {Ω Ξ : Type*} (ξ₀ : Ω → Ξ) (ξZ ξW : ℕ → Ω → Ξ) (m : ℕ) :
    stochUMPStream ξ₀ ξZ ξW (m + 1) = if m % 2 = 0 then ξZ (m / 2) else ξW (m / 2) := rfl

/-- Odd-indexed evaluation `stochUMPStream ξ₀ ξZ ξW (2 * j + 1) = ξZ j`. -/
theorem stochUMPStream_odd {Ω Ξ : Type*} (ξ₀ : Ω → Ξ) (ξZ ξW : ℕ → Ω → Ξ) (j : ℕ) :
    stochUMPStream ξ₀ ξZ ξW (2 * j + 1) = ξZ j := by
  rw [stochUMPStream_succ]; simp [Nat.mul_mod_right]

/-- Positive even-indexed evaluation `stochUMPStream ξ₀ ξZ ξW (2 * j + 2) = ξW j`. -/
theorem stochUMPStream_even {Ω Ξ : Type*} (ξ₀ : Ω → Ξ) (ξZ ξW : ℕ → Ω → Ξ) (j : ℕ) :
    stochUMPStream ξ₀ ξZ ξW (2 * j + 2) = ξW j := by
  rw [stochUMPStream_succ (m := 2 * j + 1)]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [h1, h2]

/-- Reassembling a single stream `ξ` from its initial entry, odd entries, and positive even entries
recovers `ξ`. -/
theorem stochUMPStream_eq_self {Ω Ξ : Type*} (ξ : ℕ → Ω → Ξ) :
    stochUMPStream (ξ 0) (fun j ω ↦ ξ (2 * j + 1) ω) (fun j ω ↦ ξ (2 * j + 2) ω) = ξ := by
  ext m ω
  cases m with
  | zero => rfl
  | succ l =>
    rw [stochUMPStream_succ]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp [hl] <;> congr 1 <;> omega

/-- Extracts `(initFn r_0, ((r_1, r_2), ..., (r_{2k-1}, r_{2k})))` from a finite prefix
`r : Finset.range N → Ξ` whenever `2 * k + 1 ≤ N`. -/
@[expose] noncomputable def stochUMPRangeHist {Ξ : Type*} (initFn : Ξ → ℝ) (k N : ℕ)
    (hk : 2 * k + 1 ≤ N) (r : Finset.range N → Ξ) : ℝ × (Fin k → Ξ × Ξ) :=
  (initFn (r ⟨0, Finset.mem_range.mpr (by omega)⟩),
    fun j : Fin k ↦
      (r ⟨2 * j.1 + 1, Finset.mem_range.mpr (by omega)⟩,
        r ⟨2 * j.1 + 2, Finset.mem_range.mpr (by omega)⟩))

/-- Definitional unfolding of `stochUMPRangeHist`. -/
theorem stochUMPRangeHist_def {Ξ : Type*} (initFn : Ξ → ℝ) (k N : ℕ) (hk : 2 * k + 1 ≤ N)
    (r : Finset.range N → Ξ) :
    stochUMPRangeHist initFn k N hk r =
      (initFn (r ⟨0, Finset.mem_range.mpr (by omega)⟩),
        fun j : Fin k ↦
          (r ⟨2 * j.1 + 1, Finset.mem_range.mpr (by omega)⟩,
            r ⟨2 * j.1 + 2, Finset.mem_range.mpr (by omega)⟩)) := rfl

/-- Evaluating `stochUMPRangeHist` on a prefix of `stochUMPStream ξ₀ ξZ ξW` yields the exact
finite-history input tuple `(initFn (ξ₀ ω), fun j ↦ (ξZ j ω, ξW j ω))`. -/
theorem stochUMPRangeHist_stochUMPStream {Ω Ξ : Type*} (initFn : Ξ → ℝ) (ξ₀ : Ω → Ξ)
    (ξZ ξW : ℕ → Ω → Ξ) (k N : ℕ) (hk : 2 * k + 1 ≤ N) (ω : Ω) :
    stochUMPRangeHist initFn k N hk (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω) =
      (initFn (ξ₀ ω), fun j : Fin k ↦ (ξZ j ω, ξW j ω)) := by
  simp only [stochUMPRangeHist_def, stochUMPStream_zero, stochUMPStream_odd, stochUMPStream_even]

/-- Borel measurability of `stochUMPRangeHist initFn k N hk` when `initFn` is measurable. -/
theorem measurable_stochUMPRangeHist {Ξ : Type*} [MeasurableSpace Ξ] {initFn : Ξ → ℝ}
    (hinit : Measurable initFn) (k N : ℕ) (hk : 2 * k + 1 ≤ N) :
    Measurable (stochUMPRangeHist (Ξ := Ξ) initFn k N hk) :=
  (hinit.comp (measurable_pi_apply (⟨0, Finset.mem_range.mpr (by omega)⟩ : Finset.range N))).prodMk
    (Measurable.of_eval fun j : Fin k ↦
      (measurable_pi_apply
        (⟨2 * j.1 + 1, Finset.mem_range.mpr (by omega)⟩ : Finset.range N)).prodMk
        (measurable_pi_apply
          (⟨2 * j.1 + 2, Finset.mem_range.mpr (by omega)⟩ : Finset.range N)))

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra hΩ; rw [not_nonempty_iff] at hΩ
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
  exact zero_ne_one h1

section StreamMeasurability

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma measurable_histTuple {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ (L₀ ω, fun j : Fin k ↦ (ξZ j ω, ξW j ω))) :=
  hL₀.prodMk (Measurable.of_eval fun j : Fin k ↦ (hξZ j).prodMk (hξW j))

/-- Coordinatewise measurability of `stochUMPStream ξ₀ ξZ ξW`. -/
theorem measurable_stochUMPStream {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hξ₀ : Measurable ξ₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) :
    ∀ m, Measurable (stochUMPStream ξ₀ ξZ ξW m)
  | 0 => hξ₀
  | m + 1 => by
    change Measurable (if m % 2 = 0 then ξZ (m / 2) else ξW (m / 2))
    split_ifs <;> [exact hξZ _; exact hξW _]

/-- Any measurable function of the prefix `(stochUMPStream ξ₀ ξZ ξW idx)_{idx < N}` is
independent of `stochUMPStream ξ₀ ξZ ξW N`. -/
theorem indepFun_stochUMPStream_range {μ : Measure Ω} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hξ₀ : Measurable ξ₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ) (N : ℕ)
    {α : Type*} [MeasurableSpace α] {F : (Finset.range N → Ξ) → α} (hF : Measurable F) :
    IndepFun (fun ω ↦ F (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω))
      (stochUMPStream ξ₀ ξZ ξW N) μ := by
  have hind := h_indep.indepFun_finset (Finset.range N) {N}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    (measurable_stochUMPStream hξ₀ hξZ hξW)
  let nSub : ({N} : Finset ℕ) := ⟨N, Finset.mem_singleton_self N⟩
  simpa only [Function.comp_def, nSub] using hind.comp hF (measurable_pi_apply nSub)

/-- Prepending a constant random variable `fun _ ↦ ξc` to mutually independent `(ξZ, ξW)`
preserves joint independence of `stochUMPStream (fun _ ↦ ξc) ξZ ξW`. -/
theorem iIndepFun_stochUMPStream_const {μ : Measure Ω} (ξc : Ξ) {ξZ ξW : ℕ → Ω → Ξ}
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ) :
    iIndepFun (stochUMPStream (fun _ ↦ ξc) ξZ ξW) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let toSum : ℕ → ℕ ⊕ ℕ := fun m ↦ if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  have htoSum_inj : Function.Injective toSum := by
    intro a b hab; dsimp only [toSum] at hab
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] at hab <;> omega
  have htail : iIndepFun (fun m ↦ stochUMPStream (fun _ ↦ ξc) ξZ ξW (m + 1)) μ :=
    (h_indep.precomp htoSum_inj).congr fun m ↦ Eventually.of_forall fun _ ↦ by
      dsimp only [toSum]; rw [stochUMPStream_succ]; split_ifs <;> rfl
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S' : Finset ℕ := (S.erase 0).image (· - 1)
  have hmem : ∀ m, m ∈ S' ↔ m + 1 ∈ S := by
    intro m; simp only [S', Finset.mem_image, Finset.mem_erase]
    exact ⟨by rintro ⟨a, ⟨ha0, haS⟩, rfl⟩; rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)],
      fun hm ↦ ⟨m + 1, ⟨Nat.succ_ne_zero m, hm⟩, rfl⟩⟩
  have hsub := htail.measure_inter_preimage_eq_mul S'
    (sets := fun m ↦ sets (m + 1)) (fun m hm ↦ hsets (m + 1) ((hmem m).mp hm))
  have hinter : (⋂ m ∈ S', stochUMPStream (fun _ ↦ ξc) ξZ ξW (m + 1) ⁻¹' sets (m + 1)) =
      ⋂ a ∈ S.erase 0, stochUMPStream (fun _ ↦ ξc) ξZ ξW a ⁻¹' sets a := by
    ext ω; simp only [Set.mem_iInter, hmem, Finset.mem_erase]
    exact ⟨fun h a ⟨ha0, haS⟩ ↦ Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0) ▸ h (a - 1)
      (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)]; exact haS),
      fun h m hm ↦ h (m + 1) ⟨Nat.succ_ne_zero m, hm⟩⟩
  have hprod : (∏ m ∈ S', μ (stochUMPStream (fun _ ↦ ξc) ξZ ξW (m + 1) ⁻¹' sets (m + 1))) =
      ∏ a ∈ S.erase 0, μ (stochUMPStream (fun _ ↦ ξc) ξZ ξW a ⁻¹' sets a) :=
    Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero m, (hmem m).mp hm⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun a ha ↦ ⟨a - 1, (hmem _).mpr
        (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)]
            exact (Finset.mem_erase.mp ha).2),
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)⟩)
      (fun _ _ ↦ rfl)
  rw [hinter, hprod] at hsub
  by_cases h0 : 0 ∈ S
  · rw [← Finset.insert_erase h0, Finset.set_biInter_insert,
      Finset.prod_insert (Finset.notMem_erase 0 S), stochUMPStream_zero]
    by_cases hc : ξc ∈ sets 0
    · rw [Set.eq_univ_of_forall (s := (fun _ : Ω ↦ ξc) ⁻¹' sets 0) (fun _ ↦ hc),
        Set.univ_inter, measure_univ, one_mul, hsub]
    · rw [Set.eq_empty_of_forall_notMem (s := (fun _ : Ω ↦ ξc) ⁻¹' sets 0) (fun _ ↦ hc),
        Set.empty_inter, measure_empty, zero_mul]
  · rwa [Finset.erase_eq_of_notMem h0] at hsub

/-- Given jointly independent random sequences `(ξZ, ξW)` identically distributed with `νξ` on a
probability space, constructs measurable a.e.-equal modifications `ξZ'`, `ξW'` and an anchor
`ξc : Ξ` such that `stochUMPStream (fun _ ↦ ξc) ξZ' ξW'` is jointly independent. -/
theorem ae_mk_stochUMPStream_of_pair {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {ξZ ξW : ℕ → Ω → Ξ} (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) :
    ∃ (ξc : Ξ) (ξZ' ξW' : ℕ → Ω → Ξ),
      (∀ i, Measurable (ξZ' i)) ∧ (∀ i, Measurable (ξW' i)) ∧
      iIndepFun (stochUMPStream (fun _ ↦ ξc) ξZ' ξW') μ ∧
      (∀ i, IdentDistrib (ξZ' i) id μ νξ) ∧ (∀ i, IdentDistrib (ξW' i) id μ νξ) ∧
      (∀ᵐ ω ∂μ, (fun i ↦ ξZ i ω) = (fun i ↦ ξZ' i ω) ∧
        (fun i ↦ ξW i ω) = (fun i ↦ ξW' i ω)) := by
  obtain ⟨ξc⟩ := nonempty_of_isProbabilityMeasure νξ
  let ξZ' : ℕ → Ω → Ξ := fun i ↦ ((hξZ_law i).aemeasurable_fst).mk (ξZ i)
  let ξW' : ℕ → Ω → Ξ := fun i ↦ ((hξW_law i).aemeasurable_fst).mk (ξW i)
  have hZ_ae : ∀ i, ξZ i =ᵐ[μ] ξZ' i := fun i ↦ ((hξZ_law i).aemeasurable_fst).ae_eq_mk
  have hW_ae : ∀ i, ξW i =ᵐ[μ] ξW' i := fun i ↦ ((hξW_law i).aemeasurable_fst).ae_eq_mk
  have hind' : iIndepFun (Sum.elim ξZ' ξW') μ :=
    h_indep.congr (fun q ↦ by cases q with | inl i => exact hZ_ae i | inr i => exact hW_ae i)
  refine ⟨ξc, ξZ', ξW', fun i ↦ ((hξZ_law i).aemeasurable_fst).measurable_mk,
    fun i ↦ ((hξW_law i).aemeasurable_fst).measurable_mk,
    iIndepFun_stochUMPStream_const ξc hind',
    fun i ↦ (IdentDistrib.of_ae_eq (hξZ_law i).aemeasurable_fst (hZ_ae i)).symm.trans (hξZ_law i),
    fun i ↦ (IdentDistrib.of_ae_eq (hξW_law i).aemeasurable_fst (hW_ae i)).symm.trans (hξW_law i),
    ?_⟩
  filter_upwards [(ae_all_iff.mpr hZ_ae).and (ae_all_iff.mpr hW_ae)] with _ ⟨h1, h2⟩
  exact ⟨funext h1, funext h2⟩

/-- Given an independent sequence `ξ : ℕ → Ω → Ξ` identically distributed with `νξ`, constructs a
measurable a.e.-equal modification `ξ'` whose paired `stochUMPStream` decomposition is jointly
independent. -/
theorem ae_mk_stochUMPStream {μ : Measure Ω} {νξ : Measure Ξ} {ξ : ℕ → Ω → Ξ}
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) :
    ∃ ξ' : ℕ → Ω → Ξ,
      (∀ m, Measurable (ξ' m)) ∧
      iIndepFun (stochUMPStream (ξ' 0) (fun i ω ↦ ξ' (2 * i + 1) ω)
        (fun i ω ↦ ξ' (2 * i + 2) ω)) μ ∧
      (∀ m, IdentDistrib (ξ' m) id μ νξ) ∧
      (∀ᵐ ω ∂μ, (fun m ↦ ξ m ω) = (fun m ↦ ξ' m ω)) := by
  let ξ' : ℕ → Ω → Ξ := fun m ↦ ((hξ_law m).aemeasurable_fst).mk (ξ m)
  have hae : ∀ m, ξ m =ᵐ[μ] ξ' m := fun m ↦ ((hξ_law m).aemeasurable_fst).ae_eq_mk
  have hind' : iIndepFun ξ' μ := h_indep.congr hae
  have hps : iIndepFun (stochUMPStream (ξ' 0) (fun i ω ↦ ξ' (2 * i + 1) ω)
      (fun i ω ↦ ξ' (2 * i + 2) ω)) μ := by rwa [stochUMPStream_eq_self]
  refine ⟨ξ', fun m ↦ ((hξ_law m).aemeasurable_fst).measurable_mk, hps,
    fun m ↦ (IdentDistrib.of_ae_eq (hξ_law m).aemeasurable_fst (hae m)).symm.trans (hξ_law m), ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with _ hω
  exact funext hω

end StreamMeasurability

section ProcessMeasurabilityAndNoise

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {Q : Set (EuclideanSpace ℝ (Fin n))}
  {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}

/-- Measurability of `ω ↦ stochUMPZ ... k` on a measurable space `Ω`. -/
theorem measurable_stochUMPZ {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch)) (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ stochUMPZ Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) := by
  have heq : (fun ω ↦ stochUMPZ Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) =
      fun ω ↦ (stochUMPHistIter Q gStoch D z₀ k (L₀ ω, fun j : Fin k ↦ (ξZ j ω, ξW j ω))).1 :=
    funext fun _ ↦ by rw [stochUMPZ_def, stochUMPIter_eq_stochUMPHistIter]
  rw [heq]
  exact measurable_fst.comp ((measurable_stochUMPHistIter hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp
    (measurable_histTuple hL₀ hξZ hξW k))

/-- Measurability of `ω ↦ stochUMPL ... k` on a measurable space `Ω`. -/
theorem measurable_stochUMPL {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch)) (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ stochUMPL Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) := by
  have heq : (fun ω ↦ stochUMPL Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) =
      fun ω ↦ (stochUMPHistIter Q gStoch D z₀ k (L₀ ω, fun j : Fin k ↦ (ξZ j ω, ξW j ω))).2 :=
    funext fun _ ↦ by rw [stochUMPL_def, stochUMPIter_eq_stochUMPHistIter]
  rw [heq]
  exact measurable_snd.comp ((measurable_stochUMPHistIter hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp
    (measurable_histTuple hL₀ hξZ hξW k))

/-- Measurability of `ω ↦ stochUMPW ... k` on a measurable space `Ω`. -/
theorem measurable_stochUMPW {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch)) (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ stochUMPW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) := by
  have heq : (fun ω ↦ stochUMPW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) =
      fun ω ↦ stochUMPHistW Q gStoch D z₀ k
        ((L₀ ω, fun j : Fin k ↦ (ξZ j ω, ξW j ω)), ξZ k ω) :=
    funext fun ω ↦ stochUMPW_eq_stochUMPHistW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k
  rw [heq]
  exact (measurable_stochUMPHistW hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp
    ((measurable_histTuple hL₀ hξZ hξW k).prodMk (hξZ k))

/-- Measurability of `ω ↦ stochUMPAvg ... k` on a measurable space `Ω`. -/
theorem measurable_stochUMPAvg {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch)) (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ stochUMPAvg Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k) := by
  simp only [stochUMPAvg_def]
  exact (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦
    measurable_stochUMPW hQ_comp hQ_conv hQ_ne hgStoch D z₀ hL₀ hξZ hξW i).const_smul
      ((k + 1 : ℝ)⁻¹)

/-- Measurability of `ω ↦ viGap Q g (stochUMPAvg ... k)` across all `ν ∈ [0, 1]`. -/
theorem measurable_viGap_stochUMPAvg {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ν Lν : ℝ} {L₀ : Ω → ℝ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hg_holder : IsHolderOn Q ν Lν g) (hgStoch : Measurable (Function.uncurry gStoch))
    (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n))
    (hL₀ : Measurable L₀) (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    Measurable (fun ω ↦ viGap Q g (stochUMPAvg Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k)) :=
  (measurable_viGap_of_isHolderOn hQ_comp hg_holder).comp
    (measurable_stochUMPAvg hQ_comp hQ_conv hQ_ne hgStoch D z₀ hL₀ hξZ hξW k)

/-- Stream independence implies `stochUMPZ ... k` with sampled `L₀(ω) = initFn (ξ₀ ω)` is
independent of `ξZ k`. -/
theorem indepFun_stochUMPStream_Z {μ : Measure Ω} {D : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (hinit : Measurable initFn) (hξ₀ : Measurable ξ₀)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ) (k : ℕ) :
    IndepFun (fun ω ↦ stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k) (ξZ k) μ := by
  have hind := indepFun_stochUMPStream_range hξ₀ hξZ hξW h_indep (2 * k + 1)
    (measurable_fst.comp ((measurable_stochUMPHistIter hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp
      (measurable_stochUMPRangeHist hinit k (2 * k + 1) le_rfl)))
  simpa only [Function.comp_apply, stochUMPRangeHist_stochUMPStream, stochUMPStream_odd,
    stochUMPZ_def, stochUMPIter_eq_stochUMPHistIter] using hind

/-- Stream independence implies `(stochUMPW ... k, stochUMPZ ... k, stochUMPL ... k)` with
sampled `L₀(ω) = initFn (ξ₀ ω)` is independent of `ξW k`. -/
theorem indepFun_stochUMPStream_WZL {μ : Measure Ω} {D : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (hinit : Measurable initFn) (hξ₀ : Measurable ξ₀)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ) (k : ℕ) :
    IndepFun
      (fun ω ↦ (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k,
        stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k,
        stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k))
      (ξW k) μ := by
  have hk : 2 * k + 1 < 2 * k + 2 := by omega
  let F : (Finset.range (2 * k + 2) → Ξ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ := fun r ↦
    let h := stochUMPRangeHist initFn k (2 * k + 2) hk.le r
    let p := stochUMPHistIter Q gStoch D z₀ k h
    (stochUMPHistW Q gStoch D z₀ k (h, r ⟨2 * k + 1, Finset.mem_range.mpr hk⟩), p.1, p.2)
  have hF : Measurable F := by
    have mh := measurable_stochUMPRangeHist (Ξ := Ξ) hinit k (2 * k + 2) hk.le
    have mp := (measurable_stochUMPHistIter hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp mh
    have mxi : Measurable (fun r : Finset.range (2 * k + 2) → Ξ ↦
        r ⟨2 * k + 1, Finset.mem_range.mpr hk⟩) := measurable_pi_apply _
    exact ((measurable_stochUMPHistW hQ_comp hQ_conv hQ_ne hgStoch D z₀ k).comp
      (mh.prodMk mxi)).prodMk ((measurable_fst.comp mp).prodMk (measurable_snd.comp mp))
  have hind := indepFun_stochUMPStream_range hξ₀ hξZ hξW h_indep (2 * k + 2) hF
  have hlhs : (fun ω ↦ F (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω)) =
      fun ω ↦ (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k,
        stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k,
        stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k) :=
    funext fun ω ↦ by
      simp only [F, stochUMPRangeHist_stochUMPStream, stochUMPStream_odd]
      rw [← stochUMPW_eq_stochUMPHistW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k,
        stochUMPZ_def, stochUMPL_def, stochUMPIter_eq_stochUMPHistIter]
  simpa only [hlhs, stochUMPStream_even] using hind

/-- Stream independence implies `stochUMPW ... k` with sampled `L₀(ω) = initFn (ξ₀ ω)` is
independent of `ξW k`. -/
theorem indepFun_stochUMPStream_W {μ : Measure Ω} {D : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (hinit : Measurable initFn) (hξ₀ : Measurable ξ₀)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ) (k : ℕ) :
    IndepFun (fun ω ↦ stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k) (ξW k) μ := by
  simpa only [Function.comp_def, id_eq] using
    (indepFun_stochUMPStream_WZL hQ_comp hQ_conv hQ_ne hgStoch hinit hξ₀ hξZ hξW h_indep k).comp
      measurable_fst measurable_id

/-- Mutual independence of `(Sum.elim ξZ ξW)` implies `stochUMPZ ... k` is independent of `ξZ k`. -/
theorem indepFun_stochUMPZ_noise {μ : Measure Ω} {D L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    IndepFun (fun ω ↦ stochUMPZ Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) (ξZ k) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  exact indepFun_stochUMPStream_Z (initFn := fun _ ↦ L₀) hQ_comp hQ_conv hQ_ne hgStoch
    measurable_const measurable_const hξZ hξW
    (iIndepFun_stochUMPStream_const (ξZ 0 ω₀) h_indep) k

/-- Mutual independence of `(Sum.elim ξZ ξW)` implies `(stochUMPW ... k, stochUMPZ ... k,
stochUMPL ... k)` is independent of `ξW k`. -/
theorem indepFun_stochUMPWZL_noise {μ : Measure Ω} {D L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    IndepFun
      (fun ω ↦ (stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k,
        stochUMPZ Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k,
        stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k))
      (ξW k) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  exact indepFun_stochUMPStream_WZL (initFn := fun _ ↦ L₀) hQ_comp hQ_conv hQ_ne hgStoch
    measurable_const measurable_const hξZ hξW
    (iIndepFun_stochUMPStream_const (ξZ 0 ω₀) h_indep) k

/-- Mutual independence of `(Sum.elim ξZ ξW)` implies `stochUMPW ... k` is independent of `ξW k`. -/
theorem indepFun_stochUMPW_noise {μ : Measure Ω} {D L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hgStoch : Measurable (Function.uncurry gStoch))
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ : ∀ i, Measurable (ξZ i)) (hξW : ∀ i, Measurable (ξW i)) (k : ℕ) :
    IndepFun (fun ω ↦ stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) (ξW k) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  exact indepFun_stochUMPStream_W (initFn := fun _ ↦ L₀) hQ_comp hQ_conv hQ_ne hgStoch
    measurable_const measurable_const hξZ hξW
    (iIndepFun_stochUMPStream_const (ξZ 0 ω₀) h_indep) k

end ProcessMeasurabilityAndNoise

end MeasurabilityAndIndependence

/-! ### Conditioned Stochastic Oracle Variance and Orthogonality Bounds -/

section ConditionedOracleBounds

private lemma indepFun_integrable_and_integral_eq {Ω Ξ α E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure νξ]
    {X : Ω → α} {Y : Ω → Ξ} {S : Set α} {φ : α → Ξ → E} {B : α → ℝ}
    (hX : Measurable X) (hS_meas : MeasurableSet S) (hXS : ∀ ω, X ω ∈ S)
    (hY_law : IdentDistrib Y id μ νξ) (h_indep : IndepFun X Y μ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hB_meas : Measurable B) (hBX_int : Integrable (fun ω ↦ B (X ω)) μ)
    (hφ_int : ∀ x ∈ S, Integrable (φ x) νξ)
    (hφ_bound : ∀ x ∈ S, ∫ ξ, ‖φ x ξ‖ ∂νξ ≤ B x) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) μ ∧
      ∫ ω, φ (X ω) (Y ω) ∂μ = ∫ x, (∫ ξ, φ x ξ ∂νξ) ∂(μ.map X) := by
  have hY_map : μ.map Y = νξ := by rw [hY_law.map_eq, Measure.map_id]
  have hprod_map : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod νξ := by
    rw [h_indep.map_prod_eq_prod_map_map hX.aemeasurable hY_law.aemeasurable_fst, hY_map]
  have haeS : ∀ᵐ x ∂(μ.map X), x ∈ S :=
    (ae_map_iff hX.aemeasurable hS_meas).mpr (Eventually.of_forall hXS)
  have hB_map : Integrable B (μ.map X) :=
    (integrable_map_measure hB_meas.aestronglyMeasurable hX.aemeasurable).mpr hBX_int
  have hnorm_int : Integrable (fun x ↦ ∫ ξ, ‖φ x ξ‖ ∂νξ) (μ.map X) := by
    refine hB_map.norm.mono'
      (hφ_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [haeS] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hφ_bound x hx).trans (le_abs_self (B x))
  have hprod_int : Integrable (Function.uncurry φ) ((μ.map X).prod νξ) :=
    (integrable_prod_iff hφ_meas.aestronglyMeasurable).mpr
      ⟨haeS.mono fun x hx ↦ hφ_int x hx, hnorm_int⟩
  have hcomp_int : Integrable (fun ω ↦ φ (X ω) (Y ω)) μ :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hX.aemeasurable.prodMk hY_law.aemeasurable_fst)).mp (hprod_map ▸ hprod_int)
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hcomp_int, ?_⟩
  change ∫ ω, Function.uncurry φ (X ω, Y ω) ∂μ = _
  rw [← integral_map (hX.aemeasurable.prodMk hY_law.aemeasurable_fst)
    hφ_meas.aestronglyMeasurable, hprod_map, integral_prod _ hprod_int]
  rfl

private lemma exists_measurable_oracleMean {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ) :
    ∃ gMeas : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable gMeas ∧ ∀ x ∈ Q, gMeas x = g x :=
  ⟨fun x ↦ ∫ ξ, gStoch x ξ ∂νξ,
    (horacle.measurable_uncurry.stronglyMeasurable.integral_prod_right).measurable,
    fun _ hx ↦ horacle.integral_eq hx⟩

/-- Conditioned second-moment oracle noise bound: when `X : Ω → Q` is measurable and independent
of `Y` with law `νξ`, `ω ↦ ‖gStoch (X ω) (Y ω) - g (X ω)‖ ^ 2` is Bochner integrable with
expectation at most `σ ^ 2`. -/
theorem IsStochasticVIOracle.integrable_norm_sub_sq_and_integral_le {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → Ξ}
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hQ_comp : IsCompact Q) (hX_meas : Measurable X) (hX_mem : ∀ ω, X ω ∈ Q)
    (hY_law : IdentDistrib Y id μ νξ) (h_indep : IndepFun X Y μ) :
    Integrable (fun ω ↦ ‖gStoch (X ω) (Y ω) - g (X ω)‖ ^ 2) μ ∧
      ∫ ω, ‖gStoch (X ω) (Y ω) - g (X ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have hQ_meas : MeasurableSet Q := hQ_comp.isClosed.measurableSet
  obtain ⟨gMeas, hgMeas_meas, hgMeas_eq⟩ := exists_measurable_oracleMean horacle
  let φSq : EuclideanSpace ℝ (Fin n) → Ξ → ℝ := fun x ξ ↦ ‖gStoch x ξ - gMeas x‖ ^ 2
  have hφSq_meas : Measurable (Function.uncurry φSq) :=
    ((horacle.measurable_uncurry.sub (hgMeas_meas.comp measurable_fst)).norm).pow_const 2
  have hφSq_int : ∀ x ∈ Q, Integrable (φSq x) νξ := fun x hx ↦ by
    simpa only [φSq, hgMeas_eq x hx] using horacle.integrable_norm_sub_sq hx
  have hφSq_bdd : ∀ x ∈ Q, ∫ ξ, ‖φSq x ξ‖ ∂νξ ≤ σ ^ 2 := fun x hx ↦ by
    have heq : (fun ξ ↦ ‖φSq x ξ‖) = fun ξ ↦ ‖gStoch x ξ - g x‖ ^ 2 :=
      funext fun ξ ↦ by simp [φSq, hgMeas_eq x hx]
    rw [heq]; exact horacle.variance_le hx
  obtain ⟨hint, heq_int⟩ := indepFun_integrable_and_integral_eq (B := fun _ ↦ σ ^ 2)
    hX_meas hQ_meas hX_mem hY_law h_indep hφSq_meas measurable_const
    (integrable_const (σ ^ 2)) hφSq_int hφSq_bdd
  have hfn_eq : (fun ω ↦ φSq (X ω) (Y ω)) = fun ω ↦ ‖gStoch (X ω) (Y ω) - g (X ω)‖ ^ 2 :=
    funext fun ω ↦ by simp [φSq, hgMeas_eq (X ω) (hX_mem ω)]
  rw [hfn_eq] at hint heq_int
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 : ∀ᵐ x ∂(μ.map X), ∫ ξ, φSq x ξ ∂νξ ≤ σ ^ 2 :=
    ((ae_map_iff hX_meas.aemeasurable hQ_meas).mpr (Eventually.of_forall hX_mem)).mono
      fun x hx ↦ by simpa only [φSq, hgMeas_eq x hx] using horacle.variance_le hx
  have hint_inner : Integrable (fun x ↦ ∫ ξ, φSq x ξ ∂νξ) (μ.map X) :=
    (integrable_const (σ ^ 2)).mono'
      (hφSq_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (by filter_upwards [h1] with x hx
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hx)
  exact ⟨hint, heq_int.trans_le ((integral_mono_ae hint_inner (integrable_const _) h1).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))⟩

/-- Conditioned oracle orthogonality: when `X = (V, Z)` is measurable with `Z ∈ Q`, `‖V‖` is
integrable, and `X` is independent of `Y` with law `νξ`, the inner product
`⟪(X ω).1, gStoch (X ω).2 (Y ω) - g (X ω).2⟫_ℝ` is Bochner integrable with zero expectation. -/
theorem IsStochasticVIOracle.integrable_inner_sub_and_integral_eq_zero {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {Y : Ω → Ξ}
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hQ_comp : IsCompact Q) (hX_meas : Measurable X) (hX_mem : ∀ ω, (X ω).2 ∈ Q)
    (hX1_int : Integrable (fun ω ↦ ‖(X ω).1‖) μ)
    (hY_law : IdentDistrib Y id μ νξ) (h_indep : IndepFun X Y μ) :
    Integrable (fun ω ↦ ⟪(X ω).1, gStoch (X ω).2 (Y ω) - g (X ω).2⟫_ℝ) μ ∧
      ∫ ω, ⟪(X ω).1, gStoch (X ω).2 (Y ω) - g (X ω).2⟫_ℝ ∂μ = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := Set.univ ×ˢ Q
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod hQ_comp.isClosed.measurableSet
  obtain ⟨gMeas, hgMeas_meas, hgMeas_eq⟩ := exists_measurable_oracleMean horacle
  let φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Ξ → ℝ :=
    fun p ξ ↦ ⟪p.1, gStoch p.2 ξ - gMeas p.2⟫_ℝ
  have hφ_meas : Measurable (Function.uncurry φ) :=
    Continuous.measurable (Continuous.inner
      (continuous_fst.comp continuous_fst) continuous_snd) |>.comp
      (measurable_fst.prodMk (horacle.measurable_uncurry.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) |>.sub
          (hgMeas_meas.comp (measurable_snd.comp measurable_fst))))
  have hφ_int : ∀ p ∈ S, Integrable (φ p) νξ := fun p hp ↦ by
    have hsub : Integrable (fun ξ ↦ gStoch p.2 ξ - g p.2) νξ :=
      (horacle.integrable hp.2).sub (integrable_const (g p.2))
    simpa only [φ, hgMeas_eq p.2 hp.2, innerSL_apply_apply] using
      (innerSL ℝ p.1).integrable_comp hsub
  have hφ_bdd : ∀ p ∈ S, ∫ ξ, ‖φ p ξ‖ ∂νξ ≤ ‖p.1‖ * (1 + σ ^ 2) := fun p hp ↦ by
    have hsq_int := horacle.integrable_norm_sub_sq hp.2
    have hdom_int : Integrable (fun ξ ↦ ‖p.1‖ * (1 + ‖gStoch p.2 ξ - g p.2‖ ^ 2)) νξ :=
      ((integrable_const (1 : ℝ)).add hsq_int).const_mul ‖p.1‖
    have hpt : ∀ ξ, ‖φ p ξ‖ ≤ ‖p.1‖ * (1 + ‖gStoch p.2 ξ - g p.2‖ ^ 2) := fun ξ ↦ by
      dsimp only [φ]; rw [hgMeas_eq p.2 hp.2]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      nlinarith [sq_nonneg (‖gStoch p.2 ξ - g p.2‖ - 1 / 2)]
    refine (integral_mono (hφ_int p hp).norm hdom_int hpt).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) hsq_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [horacle.variance_le hp.2]) (norm_nonneg _)
  obtain ⟨hint, heq_int⟩ := indepFun_integrable_and_integral_eq
    (B := fun p ↦ ‖p.1‖ * (1 + σ ^ 2)) hX_meas hS_meas (fun ω ↦ ⟨trivial, hX_mem ω⟩)
    hY_law h_indep hφ_meas (measurable_fst.norm.mul_const _) (hX1_int.mul_const _) hφ_int hφ_bdd
  have hfn : (fun ω ↦ φ (X ω) (Y ω)) = fun ω ↦ ⟪(X ω).1, gStoch (X ω).2 (Y ω) - g (X ω).2⟫_ℝ :=
    funext fun ω ↦ by simp [φ, hgMeas_eq (X ω).2 (hX_mem ω)]
  rw [hfn] at hint heq_int
  have haeS : ∀ᵐ p ∂(μ.map X), p ∈ S :=
    (ae_map_iff hX_meas.aemeasurable hS_meas).mpr
      (Eventually.of_forall fun ω ↦ ⟨trivial, hX_mem ω⟩)
  refine ⟨hint, heq_int.trans (integral_eq_zero_of_ae (haeS.mono fun p hp ↦ ?_))⟩
  have hsub : Integrable (fun ξ ↦ gStoch p.2 ξ - g p.2) νξ :=
    (horacle.integrable hp.2).sub (integrable_const (g p.2))
  have hcomm := (innerSL ℝ p.1).integral_comp_comm hsub
  simp only [innerSL_apply_apply] at hcomm
  have heq_p : (fun ξ ↦ φ p ξ) = fun ξ ↦ ⟪p.1, gStoch p.2 ξ - g p.2⟫_ℝ :=
    funext fun _ ↦ by simp [φ, hgMeas_eq p.2 hp.2]
  change ∫ ξ, φ p ξ ∂νξ = 0
  rw [heq_p, hcomm, integral_sub (horacle.integrable hp.2) (integrable_const _),
    horacle.integral_eq hp.2, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]

end ConditionedOracleBounds

/-! ### Samplewise and Expected Adaptive Step-Size Bounds -/

section StepSizeBounds

private lemma step_rpow_or_sq_of_lt_one {ν Lν δ D L L' x y : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hLν : 0 ≤ Lν) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hL : 0 ≤ L) (hLL' : L ≤ L') (hx0 : 0 ≤ x) (hxD : x ≤ D) (hy0 : 0 ≤ y) (hyD : y ≤ D)
    (hstep : D ^ 2 * (L' - L) ≤ max 0 (2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2))) :
    L' ^ (2 / (1 - ν)) ≤ (8 * Lν) ^ (2 / (1 - ν)) / D ^ 2 + L ^ (2 / (1 - ν)) ∨
      L' ^ (2 : ℝ) ≤ (64 / D ^ 2) * δ ^ 2 + L ^ (2 : ℝ) := by
  set r : ℝ := 2 / (1 - ν)
  have h1m : 0 < 1 - ν := sub_pos.mpr hν₁
  have hr_pos : 0 < r := div_pos zero_lt_two h1m
  have hr_ge_one : 1 ≤ r := by rw [le_div_iff₀ h1m]; linarith
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  rcases hLL'.eq_or_lt with rfl | hlt
  · left; linarith [div_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 8 * Lν) r) hD2.le]
  · have hL'_pos : 0 < L' := hL.trans_lt hlt
    have hmax_pos : 0 ≤ 2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) := by
      by_contra hneg; push Not at hneg
      rw [max_eq_left hneg.le] at hstep; nlinarith [mul_pos hD2 (sub_pos.mpr hlt)]
    rw [max_eq_right hmax_pos] at hstep
    rcases lt_or_ge (2 * L) L' with hbig | hsmall
    · have hxy_le : 2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) ≤
          2 * Lν * D ^ ν * D + 2 * δ * D := by
        have h1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hxD hν₀) (by positivity : 0 ≤ 2 * Lν))
          hyD hy0 (by positivity)
        have h2 : 2 * δ * y ≤ 2 * δ * D := mul_le_mul_of_nonneg_left hyD (by positivity)
        linarith [ (by positivity : 0 ≤ L * (x ^ 2 + y ^ 2)) ]
      have hL'_le : L' ≤ (4 * Lν * D ^ ν) / D + (4 * δ) / D :=
        ((le_div_iff₀ (half_pos hD2)).mpr
          (by nlinarith : L' * (D ^ 2 / 2) ≤ 2 * Lν * D ^ ν * D + 2 * δ * D)).trans_eq
          (by field_simp [hD.ne']; ring)
      rcases le_total ((4 * δ) / D) ((4 * Lν * D ^ ν) / D) with hdom | hdom
      · left
        have hD_split : D ^ ν / D = 1 / D ^ (1 - ν) := by
          have hEq : D ^ ν * D ^ (1 - ν) = D := by
            rw [← Real.rpow_add hD, add_sub_cancel, Real.rpow_one]
          have hne : D ^ (1 - ν) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
          field_simp [hD.ne', hne]; linarith
        have hsum2 : (4 * Lν * D ^ ν) / D + (4 * Lν * D ^ ν) / D = 8 * Lν * (D ^ ν / D) := by ring
        have hbound : L' ≤ (8 * Lν) / D ^ (1 - ν) :=
          (by linarith : L' ≤ 8 * Lν * (D ^ ν / D)).trans_eq (by rw [hD_split]; ring)
        have hrpow := Real.rpow_le_rpow hL'_pos.le hbound hr_pos.le
        rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hD.le _) r,
          ← Real.rpow_mul hD.le, show (1 - ν) * r = 2 from mul_div_cancel₀ 2 h1m.ne',
          Real.rpow_two] at hrpow
        linarith [Real.rpow_nonneg hL r]
      · right
        have hsum2 : (4 * δ) / D + (4 * δ) / D = 8 * δ / D := by ring
        have hsq : L' ^ 2 ≤ (64 / D ^ 2) * δ ^ 2 :=
          (pow_le_pow_left₀ hL'_pos.le (by linarith : L' ≤ 8 * δ / D) 2).trans_eq (by ring)
        rw [Real.rpow_two, Real.rpow_two]; linarith [sq_nonneg L]
    · have hquad : 2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) ≤
          2 * Lν * x ^ ν * y + 2 * δ * y - (L' / 2) * (x ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg x, sq_nonneg y]
      have htrade := two_mul_holder_add_noise_sub_quad_le hν₀ hν₁ hLν hδ (half_pos hL'_pos) hx0 hy0
      set A : ℝ := (1 - ν) * (2 : ℝ) ^ (1 / (1 - ν)) * Lν ^ r / (L' / 2) ^ ((1 + ν) / (1 - ν))
      set B : ℝ := 2 * δ ^ 2 / (L' / 2)
      have hAB : D ^ 2 * (L' - L) ≤ A + B := hstep.trans (hquad.trans htrade)
      rcases le_total B A with hdom | hdom
      · left
        have hdiff_pow := rpow_succ_sub_rpow_le hr_ge_one hL hLL'
        have hrm1 : r - 1 = (1 + ν) / (1 - ν) := by dsimp only [r]; field_simp [h1m.ne']; ring
        have hrmul : r * (1 - ν) = 2 := div_mul_cancel₀ 2 h1m.ne'
        have hL'p_pos : 0 < L' ^ (r - 1) := Real.rpow_pos_of_pos hL'_pos _
        have h2p_pos : 0 < (2 : ℝ) ^ ((1 + ν) / (1 - ν)) := Real.rpow_pos_of_pos zero_lt_two _
        have hA_eq : A = (1 - ν) * (2 : ℝ) ^ (1 / (1 - ν)) *
            (2 : ℝ) ^ ((1 + ν) / (1 - ν)) * Lν ^ r / L' ^ (r - 1) := by
          dsimp only [A]; rw [← hrm1, Real.div_rpow hL'_pos.le zero_le_two, hrm1]
          field_simp [hL'p_pos.ne', h2p_pos.ne']
        have h2pow : (4 : ℝ) * (2 : ℝ) ^ (1 / (1 - ν)) * (2 : ℝ) ^ ((1 + ν) / (1 - ν)) =
            (2 : ℝ) ^ ((4 - ν) / (1 - ν)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          congr 1; field_simp [h1m.ne']; ring
        have hA_simp : r * L' ^ (r - 1) * (2 * A / D ^ 2) =
            (2 : ℝ) ^ ((4 - ν) / (1 - ν)) * Lν ^ r / D ^ 2 := by
          rw [hA_eq]
          have hc1 : r * L' ^ (r - 1) *
              (2 * ((1 - ν) * (2 : ℝ) ^ (1 / (1 - ν)) * (2 : ℝ) ^ ((1 + ν) / (1 - ν)) * Lν ^ r /
                L' ^ (r - 1)) / D ^ 2) =
              (2 * (r * (1 - ν))) * (2 : ℝ) ^ (1 / (1 - ν)) * (2 : ℝ) ^ ((1 + ν) / (1 - ν)) *
                Lν ^ r / D ^ 2 := by field_simp [hL'p_pos.ne', hD2.ne']
          rw [hc1, hrmul, show (2 : ℝ) * 2 = 4 by norm_num, h2pow]
        have h8_le : (2 : ℝ) ^ ((4 - ν) / (1 - ν)) ≤ 8 ^ r := by
          rw [show (8 : ℝ) ^ r = (2 : ℝ) ^ (6 / (1 - ν)) by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
            congr 1; dsimp only [r]; ring]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (div_le_div_of_nonneg_right (by linarith) h1m.le)
        have hle1 : L' - L ≤ 2 * A / D ^ 2 := (le_div_iff₀ hD2).mpr (by linarith)
        have hstep_r : L' ^ r - L ^ r ≤ (8 * Lν) ^ r / D ^ 2 :=
          calc L' ^ r - L ^ r ≤ r * L' ^ (r - 1) * (L' - L) := hdiff_pow
            _ ≤ r * L' ^ (r - 1) * (2 * A / D ^ 2) :=
                mul_le_mul_of_nonneg_left hle1 (mul_nonneg hr_pos.le hL'p_pos.le)
            _ = (2 : ℝ) ^ ((4 - ν) / (1 - ν)) * Lν ^ r / D ^ 2 := hA_simp
            _ ≤ (8 ^ r * Lν ^ r) / D ^ 2 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h8_le (Real.rpow_nonneg hLν r)) hD2.le
            _ = (8 * Lν) ^ r / D ^ 2 := by rw [Real.mul_rpow (by norm_num) hLν]
        linarith
      · right
        have hB_eq : 2 * B = 8 * δ ^ 2 / L' := by dsimp only [B]; field_simp [hL'_pos.ne']; ring
        have hle1 : D ^ 2 * (L' - L) ≤ 8 * δ ^ 2 / L' := by linarith
        have hm := mul_le_mul_of_nonneg_left hle1 hL'_pos.le
        have hrhs : L' * (8 * δ ^ 2 / L') = 8 * δ ^ 2 := mul_div_cancel₀ _ hL'_pos.ne'
        have hsq_diff : L' ^ 2 - L ^ 2 ≤ (16 / D ^ 2) * δ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hD2]; nlinarith
        rw [Real.rpow_two, Real.rpow_two]
        linarith [show (16 / D ^ 2) * δ ^ 2 ≤ (64 / D ^ 2) * δ ^ 2 by gcongr; norm_num]

private lemma step_max_sq_of_eq_one {Lν δ D L L' x y : ℝ}
    (hLν : 0 ≤ Lν) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hL : 0 ≤ L) (hLL' : L ≤ L') (hxD : x ≤ D) (hy0 : 0 ≤ y) (hyD : y ≤ D)
    (hstep : D ^ 2 * (L' - L) ≤ max 0 (2 * Lν * x * y + 2 * δ * y - L * (x ^ 2 + y ^ 2))) :
    (max L' (8 * Lν)) ^ 2 - (max L (8 * Lν)) ^ 2 ≤ (64 / D ^ 2) * δ ^ 2 := by
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  rcases le_or_gt L' (8 * Lν) with hlow | hhigh
  · rw [max_eq_right hlow, max_eq_right (hLL'.trans hlow), sub_self]; positivity
  · rw [max_eq_left hhigh.le]
    rcases hLL'.eq_or_lt with rfl | hlt
    · rw [max_eq_left hhigh.le, sub_self]; positivity
    · have hL'_pos : 0 < L' := (by positivity : 0 ≤ 8 * Lν).trans_lt hhigh
      have hmax_pos : 0 ≤ 2 * Lν * x * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) := by
        by_contra hneg; push Not at hneg
        rw [max_eq_left hneg.le] at hstep; nlinarith [mul_pos hD2 (sub_pos.mpr hlt)]
      rw [max_eq_right hmax_pos] at hstep
      rcases lt_or_ge (2 * L) L' with hbig | hsmall
      · have hxy_le : 2 * Lν * x * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) ≤
            2 * Lν * D ^ 2 + 2 * δ * D := by
          have h1 : 2 * Lν * x * y ≤ 2 * Lν * D * D :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxD (by positivity)) hyD hy0 (by positivity)
          have h2 : 2 * δ * y ≤ 2 * δ * D := mul_le_mul_of_nonneg_left hyD (by positivity)
          nlinarith [ (by positivity : 0 ≤ L * (x ^ 2 + y ^ 2)) ]
        have hL'_le : L' ≤ 4 * Lν + (4 * δ) / D :=
          ((le_div_iff₀ (half_pos hD2)).mpr
            (by nlinarith : L' * (D ^ 2 / 2) ≤ 2 * Lν * D ^ 2 + 2 * δ * D)).trans_eq
            (by field_simp [hD.ne']; ring)
        have hsum2 : (4 * δ) / D + (4 * δ) / D = 8 * δ / D := by ring
        have hsq : L' ^ 2 ≤ (64 / D ^ 2) * δ ^ 2 :=
          (pow_le_pow_left₀ hL'_pos.le (by linarith : L' ≤ 8 * δ / D) 2).trans_eq (by ring)
        linarith [sq_nonneg (max L (8 * Lν))]
      · have h1 : 2 * Lν * x * y - (L / 2) * (x ^ 2 + y ^ 2) ≤ 0 := by
          nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
        have h2 : 2 * δ * y - (L / 2) * y ^ 2 ≤ 4 * δ ^ 2 / L' := by
          have hcomp : 0 ≤ (L' / 4) * (y - 4 * δ / L') ^ 2 := by positivity
          have hexp : (L' / 4) * (y - 4 * δ / L') ^ 2 =
              (L' / 4) * y ^ 2 - 2 * δ * y + 4 * δ ^ 2 / L' := by
            field_simp [hL'_pos.ne']; ring
          nlinarith [sq_nonneg y]
        have hle1 : D ^ 2 * (L' - L) ≤ 4 * δ ^ 2 / L' := by nlinarith [sq_nonneg x]
        have hm := mul_le_mul_of_nonneg_left hle1 hL'_pos.le
        have hrhs : L' * (4 * δ ^ 2 / L') = 4 * δ ^ 2 := mul_div_cancel₀ _ hL'_pos.ne'
        set M : ℝ := max L (8 * Lν)
        have hM_ge : L ≤ M := le_max_left _ _
        have hM_le : M ≤ L' := max_le hLL' hhigh.le
        have hM_nn : 0 ≤ M := hL.trans hM_ge
        have hsq_le : L' ^ 2 - M ^ 2 ≤ 2 * (L' * (L' - L)) := by nlinarith
        have hdiv : L' ^ 2 - M ^ 2 ≤ (8 / D ^ 2) * δ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hD2]
          linarith [mul_le_mul_of_nonneg_right hsq_le hD2.le]
        linarith [show (8 / D ^ 2) * δ ^ 2 ≤ (64 / D ^ 2) * δ ^ 2 by gcongr; norm_num]

/-- Samplewise adaptive step-size upper bound valid across **all** Hölder exponents
`ν ∈ [0, 1]` (including `ν = 0` and `ν = 1`) and all iteration counts `k : ℕ`. -/
theorem stochUMPL_le_samplewise {n : ℕ} {Ξ : Type*}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D ν Lν L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {ξZ ξW : ℕ → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_holder : IsHolderOn Q ν Lν g) (k : ℕ) :
    stochUMPL Q gStoch D z₀ L₀ ξZ ξW (k + 1) ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (8 / D) * Real.sqrt (∑ i ∈ Finset.range (k + 1),
          (‖gStoch (stochUMPW Q gStoch D z₀ L₀ ξZ ξW i) (ξW i) -
              g (stochUMPW Q gStoch D z₀ L₀ ξZ ξW i)‖ +
            ‖gStoch (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW i) (ξZ i) -
              g (stochUMPZ Q gStoch D z₀ L₀ ξZ ξW i)‖) ^ 2) + L₀ := by
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  let z := stochUMPZ Q gStoch D z₀ L₀ ξZ ξW
  let w := stochUMPW Q gStoch D z₀ L₀ ξZ ξW
  let L := stochUMPL Q gStoch D z₀ L₀ ξZ ξW
  let δ : ℕ → ℝ := fun i ↦ ‖gStoch (w i) (ξW i) - g (w i)‖ + ‖gStoch (z i) (ξZ i) - g (z i)‖
  have hstep_all : ∀ i : ℕ, D ^ 2 * (L (i + 1) - L i) ≤
      max 0 (2 * Lν * ‖w i - z i‖ ^ ν * ‖w i - z (i + 1)‖ + 2 * δ i * ‖w i - z (i + 1)‖ -
        L i * (‖w i - z i‖ ^ 2 + ‖w i - z (i + 1)‖ ^ 2)) := by
    intro i
    have hz_mem : z i ∈ Q := stochUMPZ_mem hQ_comp hQ_conv hz₀ i
    have hw_mem : w i ∈ Q := stochUMPW_mem hQ_comp hQ_conv hQ_ne i
    have hz1_mem : z (i + 1) ∈ Q := stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1)
    have hLi : 0 ≤ L i := stochUMPL_nonneg hL₀ i
    have hnum := mul_umpNextL_sub_le_of_isMinOn hQ_conv hD hLi hw_mem hz1_mem
      (gw := gStoch (w i) (ξW i)) (zNext := z (i + 1))
      (isMinOn_proxMin hQ_comp hQ_conv hQ_ne (gStoch (z i) (ξZ i)) (z i) (z i) hLi)
    rw [← stochUMPL_succ] at hnum
    have hdecomp : gStoch (w i) (ξW i) - gStoch (z i) (ξZ i) =
        (g (w i) - g (z i)) + (gStoch (w i) (ξW i) - g (w i)) -
          (gStoch (z i) (ξZ i) - g (z i)) := by abel
    have hnorm_diff : ‖gStoch (w i) (ξW i) - gStoch (z i) (ξZ i)‖ ≤
        Lν * ‖w i - z i‖ ^ ν + δ i := by
      rw [hdecomp]
      have h1 := norm_sub_le ((g (w i) - g (z i)) + (gStoch (w i) (ξW i) - g (w i)))
        (gStoch (z i) (ξZ i) - g (z i))
      have h2 := norm_add_le (g (w i) - g (z i)) (gStoch (w i) (ξW i) - g (w i))
      have h3 := hg_holder.norm_sub_le hw_mem hz_mem
      dsimp only [δ]; linarith
    have hcs := (real_inner_le_norm (gStoch (w i) (ξW i) - gStoch (z i) (ξZ i))
      (w i - z (i + 1))).trans (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _))
    exact hnum.trans (max_le_max_left 0 (by linarith))
  rcases hg_holder.nu_le_one.eq_or_lt with rfl | hν_lt
  · set M : ℕ → ℝ := fun i ↦ max (L i) (8 * Lν)
    have hM_step : ∀ i : ℕ, M (i + 1) ^ 2 - M i ^ 2 ≤ (64 / D ^ 2) * δ i ^ 2 := fun i ↦ by
      have hst := hstep_all i; rw [Real.rpow_one] at hst
      exact step_max_sq_of_eq_one hg_holder.const_nonneg (by positivity) hD
        (stochUMPL_nonneg hL₀ i) (stochUMPL_mono Q gStoch D z₀ L₀ ξZ ξW (Nat.le_succ i))
        (hD_bdd (w i) (stochUMPW_mem hQ_comp hQ_conv hQ_ne i)
          (z i) (stochUMPZ_mem hQ_comp hQ_conv hz₀ i))
        (norm_nonneg _) (hD_bdd (w i) (stochUMPW_mem hQ_comp hQ_conv hQ_ne i)
          (z (i + 1)) (stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1))) hst
    have hsum_sq : M (k + 1) ^ 2 ≤ M 0 ^ 2 +
        (64 / D ^ 2) * ∑ i ∈ Finset.range (k + 1), δ i ^ 2 := by
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) ↦ hM_step i
      rw [Finset.sum_range_sub (fun i ↦ M i ^ 2) (k + 1), ← Finset.mul_sum] at hle; linarith
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), δ i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM0_nn : 0 ≤ M 0 := le_max_of_le_left hL₀
    have hMk_le : M (k + 1) ≤ M 0 + (8 / D) * Real.sqrt (∑ i ∈ Finset.range (k + 1), δ i ^ 2) := by
      have hsqrt_le := Real.sqrt_le_sqrt hsum_sq
      rw [Real.sqrt_sq (le_max_of_le_left (stochUMPL_nonneg hL₀ (k + 1)))] at hsqrt_le
      refine hsqrt_le.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have hsq64 : ((8 / D) * Real.sqrt (∑ i ∈ Finset.range (k + 1), δ i ^ 2)) ^ 2 =
          (64 / D ^ 2) * ∑ i ∈ Finset.range (k + 1), δ i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS_nn]; ring
      nlinarith [ (by positivity :
        0 ≤ 2 * M 0 * ((8 / D) * Real.sqrt (∑ i ∈ Finset.range (k + 1), δ i ^ 2))) ]
    have hM0_le : M 0 ≤ 8 * Lν + L₀ := by
      dsimp only [M, L]; rw [stochUMPL_zero]
      exact max_le (by linarith [hg_holder.const_nonneg]) (by linarith)
    rw [show ((k + 1 : ℝ) / D ^ 2) ^ ((1 - (1 : ℝ)) / 2) = 1 by norm_num, mul_one]
    linarith [le_max_left (L (k + 1)) (8 * Lν)]
  · set r : ℝ := 2 / (1 - ν)
    have h1m : 0 < 1 - ν := sub_pos.mpr hν_lt
    have hr_ge_one : 1 ≤ r := by rw [le_div_iff₀ h1m]; linarith [hg_holder.nu_nonneg]
    let α : ℕ → ℝ := fun _ ↦ (8 * Lν) ^ r / D ^ 2
    let β : ℕ → ℝ := fun i ↦ (64 / D ^ 2) * δ i ^ 2
    have hrec : ∀ i : ℕ, L (i + 1) ^ r ≤ α i + L i ^ r ∨
        L (i + 1) ^ (2 : ℝ) ≤ β i + L i ^ (2 : ℝ) := fun i ↦
      step_rpow_or_sq_of_lt_one hg_holder.nu_nonneg hν_lt hg_holder.const_nonneg
        (by positivity) hD (stochUMPL_nonneg hL₀ i)
        (stochUMPL_mono Q gStoch D z₀ L₀ ξZ ξW (Nat.le_succ i))
        (norm_nonneg _) (hD_bdd (w i) (stochUMPW_mem hQ_comp hQ_conv hQ_ne i)
          (z i) (stochUMPZ_mem hQ_comp hQ_conv hz₀ i))
        (norm_nonneg _) (hD_bdd (w i) (stochUMPW_mem hQ_comp hQ_conv hQ_ne i)
          (z (i + 1)) (stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1))) (hstep_all i)
    have hseq := seq_le_rpow_sum_add_rpow_sum_add
      (fun i ↦ stochUMPL_nonneg hL₀ i)
      (fun _ ↦ div_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) hg_holder.const_nonneg) r)
        (sq_nonneg D))
      (fun i ↦ mul_nonneg (by positivity) (sq_nonneg (δ i)))
      hr_ge_one one_le_two hrec k
    have h1r : 1 / r = (1 - ν) / 2 := by dsimp only [r]; field_simp [h1m.ne']
    have hsum_α : (∑ _i ∈ Finset.range (k + 1), α _i) ^ (1 / r) =
        8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν := by
      simp only [α, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
      rw [show ((k : ℝ) + 1) * ((8 * Lν) ^ r / D ^ 2) =
          (((k : ℝ) + 1) / D ^ 2) * (8 * Lν) ^ r by ring,
        Real.mul_rpow (by positivity)
          (Real.rpow_nonneg (mul_nonneg (by norm_num) hg_holder.const_nonneg) r),
        ← Real.rpow_mul (mul_nonneg (by norm_num) hg_holder.const_nonneg),
        mul_one_div_cancel (div_pos zero_lt_two h1m).ne', Real.rpow_one, h1r]
      ring
    have hsum_β : (∑ i ∈ Finset.range (k + 1), β i) ^ (1 / (2 : ℝ)) =
        (8 / D) * Real.sqrt (∑ i ∈ Finset.range (k + 1), δ i ^ 2) := by
      simp only [β, ← Finset.mul_sum, ← Real.sqrt_eq_rpow]
      rw [Real.sqrt_mul (by positivity), show (64 : ℝ) / D ^ 2 = (8 / D) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rwa [hsum_α, hsum_β, stochUMPL_zero] at hseq

/-- Jensen square-root moment bound on a probability space: if `0 ≤ S ω`, `S` is Bochner
integrable, `0 ≤ B`, and `∫ ω, S ω ∂μ ≤ B ^ 2`, then `ω ↦ Real.sqrt (S ω)` is integrable with
expectation at most `B`. -/
theorem integrable_sqrt_and_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} {B : ℝ}
    (hS_nn : ∀ ω, 0 ≤ S ω) (hS_int : Integrable S μ) (hB : 0 ≤ B)
    (hS_bound : ∫ ω, S ω ∂μ ≤ B ^ 2) :
    Integrable (fun ω ↦ Real.sqrt (S ω)) μ ∧ ∫ ω, Real.sqrt (S ω) ∂μ ≤ B := by
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (S ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hS_int).mono'
      (Continuous.comp_aestronglyMeasurable Real.continuous_sqrt hS_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by linarith [hS_nn ω]) ?_
    rw [Real.sq_sqrt (hS_nn ω)]; nlinarith [hS_nn ω, sq_nonneg (S ω)]
  set c : ℝ := ∫ ω, Real.sqrt (S ω) ∂μ
  have hlin : Integrable (fun ω ↦ 2 * c * Real.sqrt (S ω)) μ := hsqrt_int.const_mul (2 * c)
  have hsub_int : Integrable (fun ω ↦ S ω - 2 * c * Real.sqrt (S ω)) μ := hS_int.sub hlin
  have hvar_nn : 0 ≤ ∫ ω, (Real.sqrt (S ω) - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (Real.sqrt (S ω) - c) ^ 2 ∂μ = (∫ ω, S ω ∂μ) - c ^ 2 := by
    calc ∫ ω, (Real.sqrt (S ω) - c) ^ 2 ∂μ
        = ∫ ω, ((S ω - 2 * c * Real.sqrt (S ω)) + c ^ 2) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            have hsq := Real.sq_sqrt (hS_nn ω); nlinarith)
      _ = (∫ ω, S ω ∂μ) - c ^ 2 := by
          rw [integral_add hsub_int (integrable_const (c ^ 2)),
            integral_sub hS_int hlin, integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul]; ring
  exact ⟨hsqrt_int, (abs_le_of_sq_le_sq' (by linarith : c ^ 2 ≤ B ^ 2) hB).2⟩

/-- Automatic Bochner integrability and repaired expected step-size bound for `stochUMPL` driven
by a measurable independent stream `stochUMPStream ξ₀ ξZ ξW` with initial scale `initFn (ξ₀ ω)`. -/
theorem integrable_and_integral_stochUMPL_stochUMPStream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D ν Lν σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hinit_meas : Measurable initFn) (hinit_nn : ∀ ξ, 0 ≤ initFn ξ)
    (hξ₀_meas : Measurable ξ₀)
    (hξZ_meas : ∀ i, Measurable (ξZ i)) (hξW_meas : ∀ i, Measurable (ξW i))
    (hinit_int : Integrable (fun ω ↦ initFn (ξ₀ ω)) μ)
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) :
    (∀ m : ℕ, Integrable
      (fun ω ↦ stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) m) μ) ∧
    (∀ k : ℕ,
      ∫ ω, stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1) ∂μ ≤
        8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
          (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + ∫ ω, initFn (ξ₀ ω) ∂μ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨gMeas, hgMeas_meas, hgMeas_eq⟩ := exists_measurable_oracleMean horacle
  have hnoise_Z := fun i ↦ horacle.integrable_norm_sub_sq_and_integral_le hQ_comp
    (measurable_stochUMPZ hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀
      (L₀ := fun ω ↦ initFn (ξ₀ ω)) (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i)
    (fun _ ↦ stochUMPZ_mem hQ_comp hQ_conv hz₀ i) (hξZ_law i)
    (indepFun_stochUMPStream_Z hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry hinit_meas
      hξ₀_meas hξZ_meas hξW_meas h_indep i)
  have hnoise_W := fun i ↦ horacle.integrable_norm_sub_sq_and_integral_le hQ_comp
    (measurable_stochUMPW hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀
      (L₀ := fun ω ↦ initFn (ξ₀ ω)) (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i)
    (fun _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i) (hξW_law i)
    (indepFun_stochUMPStream_W hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry hinit_meas
      hξ₀_meas hξZ_meas hξW_meas h_indep i)
  have hstep_main : ∀ k : ℕ,
      Integrable (fun ω ↦ stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1)) μ ∧
      ∫ ω, stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1) ∂μ ≤
        8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
          (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + ∫ ω, initFn (ξ₀ ω) ∂μ := by
    intro k
    let δW : ℕ → Ω → ℝ := fun i ω ↦
      ‖gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
        g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)‖
    let δZ : ℕ → Ω → ℝ := fun i ω ↦
      ‖gStoch (stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξZ i ω) -
        g (stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)‖
    let δSq : ℕ → Ω → ℝ := fun i ω ↦ (δW i ω + δZ i ω) ^ 2
    have hδSq_int_le : ∀ i : ℕ, Integrable (δSq i) μ ∧ ∫ ω, δSq i ω ∂μ ≤ 4 * σ ^ 2 := by
      intro i
      have hWi_m := measurable_stochUMPW hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry
        D z₀ (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i
      have hZi_m := measurable_stochUMPZ hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry
        D z₀ (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i
      have hδ_meas : Measurable (δSq i) := by
        have heq : δSq i = fun ω ↦
            (‖gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
                gMeas (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)‖ +
              ‖gStoch (stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξZ i ω) -
                gMeas (stochUMPZ Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)‖) ^ 2 :=
          funext fun _ ↦ by
            dsimp only [δSq, δW, δZ]
            rw [hgMeas_eq _ (stochUMPW_mem hQ_comp hQ_conv hQ_ne i),
              hgMeas_eq _ (stochUMPZ_mem hQ_comp hQ_conv hz₀ i)]
        rw [heq]
        exact ((((horacle.measurable_uncurry.comp (hWi_m.prodMk (hξW_meas i))).sub
          (hgMeas_meas.comp hWi_m)).norm).add
          (((horacle.measurable_uncurry.comp (hZi_m.prodMk (hξZ_meas i))).sub
            (hgMeas_meas.comp hZi_m)).norm)).pow_const 2
      have hW_int : Integrable (fun ω ↦ 2 * δW i ω ^ 2) μ := (hnoise_W i).1.const_mul 2
      have hZ_int : Integrable (fun ω ↦ 2 * δZ i ω ^ 2) μ := (hnoise_Z i).1.const_mul 2
      have hdom_int : Integrable (fun ω ↦ 2 * δW i ω ^ 2 + 2 * δZ i ω ^ 2) μ := hW_int.add hZ_int
      have hpoint : ∀ ω, δSq i ω ≤ 2 * δW i ω ^ 2 + 2 * δZ i ω ^ 2 :=
        fun ω ↦ by dsimp only [δSq]; nlinarith [sq_nonneg (δW i ω - δZ i ω)]
      have hint_δ : Integrable (δSq i) μ :=
        hdom_int.mono' hδ_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint ω)
      refine ⟨hint_δ, (integral_mono hint_δ hdom_int hpoint).trans ?_⟩
      rw [integral_add hW_int hZ_int, integral_const_mul, integral_const_mul]
      linarith [(hnoise_W i).2, (hnoise_Z i).2]
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (k + 1), δSq i ω
    have hS_int : Integrable S μ :=
      integrable_finsetSum (Finset.range (k + 1)) fun i _ ↦ (hδSq_int_le i).1
    have hS_bound : ∫ ω, S ω ∂μ ≤ (2 * Real.sqrt (k + 1 : ℝ) * σ) ^ 2 := by
      calc ∫ ω, S ω ∂μ
          = ∑ i ∈ Finset.range (k + 1), ∫ ω, δSq i ω ∂μ :=
            integral_finsetSum (Finset.range (k + 1)) fun i _ ↦ (hδSq_int_le i).1
        _ ≤ ∑ _i ∈ Finset.range (k + 1), (4 * σ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ (hδSq_int_le i).2
        _ = (2 * Real.sqrt (k + 1 : ℝ) * σ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    obtain ⟨hsqrt_int, hsqrt_le⟩ := integrable_sqrt_and_integral_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_int
      (mul_nonneg (by positivity) horacle.sigma_nonneg) hS_bound
    set Ck : ℝ := 8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν
    have h12_int : Integrable (fun ω ↦ Ck + (8 / D) * Real.sqrt (S ω)) μ :=
      (integrable_const Ck).add (hsqrt_int.const_mul (8 / D))
    have hRHS_int : Integrable (fun ω ↦ Ck + (8 / D) * Real.sqrt (S ω) + initFn (ξ₀ ω)) μ :=
      h12_int.add hinit_int
    have hLk1_meas := measurable_stochUMPL hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀
      (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas (k + 1)
    have hsample : ∀ ω, stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1) ≤
        Ck + (8 / D) * Real.sqrt (S ω) + initFn (ξ₀ ω) :=
      fun ω ↦ stochUMPL_le_samplewise hQ_comp hQ_conv hz₀ hD hD_bdd (hinit_nn (ξ₀ ω)) hg_holder k
    have hLk1_int : Integrable
        (fun ω ↦ stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1)) μ :=
      hRHS_int.mono' hLk1_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (stochUMPL_nonneg (hinit_nn (ξ₀ ω)) (k + 1))]; exact hsample ω)
    refine ⟨hLk1_int, (integral_mono hLk1_int hRHS_int hsample).trans ?_⟩
    rw [integral_add h12_int hinit_int,
      integral_add (integrable_const Ck) (hsqrt_int.const_mul (8 / D)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    calc Ck + (8 / D) * (∫ ω, Real.sqrt (S ω) ∂μ) + ∫ ω, initFn (ξ₀ ω) ∂μ
        ≤ Ck + (8 / D) * (2 * Real.sqrt (k + 1 : ℝ) * σ) + ∫ ω, initFn (ξ₀ ω) ∂μ := by gcongr
      _ = Ck + (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + ∫ ω, initFn (ξ₀ ω) ∂μ := by ring
  refine ⟨fun m ↦ ?_, fun k ↦ (hstep_main k).2⟩
  cases m with
  | zero => simpa using hinit_int
  | succ k => exact (hstep_main k).1

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
  {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {D ν Lν σ L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}

private lemma integrable_and_integral_stochUMPL_pair_aux {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ) (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) :
    (∀ m : ℕ, Integrable (fun ω ↦ stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) m) μ) ∧
    (∀ k : ℕ, ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + L₀) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ξc, ξZ', ξW', hZ_m, hW_m, hind', hZ_l, hW_l, hae⟩ :=
    ae_mk_stochUMPStream_of_pair h_indep hξZ_law hξW_law
  obtain ⟨hint', hle'⟩ := integrable_and_integral_stochUMPL_stochUMPStream hQ_comp hQ_conv hz₀ hD
    hD_bdd hg_holder horacle measurable_const (fun _ ↦ hL₀) measurable_const hZ_m hW_m
    (integrable_const L₀) hind' hZ_l hW_l
  have haeL : ∀ m : ℕ, (fun ω ↦ stochUMPL Q gStoch D z₀ L₀ (ξZ' · ω) (ξW' · ω) m) =ᵐ[μ]
      fun ω ↦ stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) m :=
    fun _ ↦ by filter_upwards [hae] with _ ⟨h1, h2⟩; rw [h1, h2]
  refine ⟨fun m ↦ (hint' m).congr (haeL m), fun k ↦ ?_⟩
  have hk := hle' k
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hk
  exact (integral_congr_ae (haeL (k + 1)).symm).trans_le hk

/-- Automatic Bochner integrability of `stochUMPL ... k` for deterministic `0 ≤ L₀`. -/
theorem integrable_stochUMPL {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    Integrable (fun ω ↦ stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) μ :=
  (integrable_and_integral_stochUMPL_pair_aux hQ_comp hQ_conv hz₀ hD hD_bdd hL₀ hg_holder horacle
    h_indep hξZ_law hξW_law).1 k

/-- Repaired expected adaptive step-size bound for deterministic `0 ≤ L₀` across `ν ∈ [0, 1]`. -/
theorem integral_stochUMPL_le {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + L₀ :=
  (integrable_and_integral_stochUMPL_pair_aux hQ_comp hQ_conv hz₀ hD hD_bdd hL₀ hg_holder horacle
    h_indep hξZ_law hξW_law).2 k

private lemma integrable_and_integral_stochUMPL_init_aux {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) :
    (∀ m : ℕ, Integrable (fun ω ↦ stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
      (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) m) μ) ∧
    (∀ k : ℕ, ∫ ω, stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) (k + 1) ∂μ ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ +
        ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ) := by
  obtain ⟨ξ', hξ'_m, hps, hξ'_l, hae⟩ := ae_mk_stochUMPStream h_indep hξ_law
  have hinit_m : Measurable (stochUMPInitL gStoch z₀) := (horacle.measurable_apply z₀).norm
  have hinit_int : Integrable (fun ω ↦ stochUMPInitL gStoch z₀ (ξ' 0 ω)) μ :=
    ((hξ'_l 0).comp hinit_m).integrable_iff.mpr (horacle.integrable_norm hz₀)
  obtain ⟨hint', hle'⟩ := integrable_and_integral_stochUMPL_stochUMPStream hQ_comp hQ_conv hz₀ hD
    hD_bdd hg_holder horacle hinit_m (fun _ ↦ stochUMPInitL_nonneg _ _ _) (hξ'_m 0)
    (fun i ↦ hξ'_m (2 * i + 1)) (fun i ↦ hξ'_m (2 * i + 2)) hinit_int hps
    (fun i ↦ hξ'_l (2 * i + 1)) (fun i ↦ hξ'_l (2 * i + 2))
  have haeL : ∀ m : ℕ,
      (fun ω ↦ stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ' 0 ω))
        (fun i ↦ ξ' (2 * i + 1) ω) (fun i ↦ ξ' (2 * i + 2) ω) m) =ᵐ[μ]
      fun ω ↦ stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) m := by
    intro m; filter_upwards [hae] with ω hω
    rw [congr_fun hω 0,
      show (fun i ↦ ξ (2 * i + 1) ω) = fun i ↦ ξ' (2 * i + 1) ω from
        funext fun i ↦ congr_fun hω (2 * i + 1),
      show (fun i ↦ ξ (2 * i + 2) ω) = fun i ↦ ξ' (2 * i + 2) ω from
        funext fun i ↦ congr_fun hω (2 * i + 2)]
  have heq0 : ∫ ω, stochUMPInitL gStoch z₀ (ξ' 0 ω) ∂μ =
      ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ :=
    integral_congr_ae (by filter_upwards [hae] with ω hω; rw [congr_fun hω 0])
  exact ⟨fun m ↦ (hint' m).congr (haeL m),
    fun k ↦ (integral_congr_ae (haeL (k + 1)).symm).trans_le (heq0 ▸ hle' k)⟩

/-- Automatic Bochner integrability of `stochUMPL` with sampled `L₀(ω) = ‖gStoch z₀ (ξ 0 ω)‖`. -/
theorem integrable_stochUMPL_init {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    Integrable (fun ω ↦ stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
      (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) μ :=
  (integrable_and_integral_stochUMPL_init_aux hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder horacle
    h_indep hξ_law).1 k

/-- Repaired expected adaptive step-size bound with sampled `L₀(ω) = ‖gStoch z₀ (ξ 0 ω)‖`. -/
theorem integral_stochUMPL_init_le {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    ∫ ω, stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) (k + 1) ∂μ ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ +
        ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ :=
  (integrable_and_integral_stochUMPL_init_aux hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder horacle
    h_indep hξ_law).2 k

/-- Explicit `‖g z₀‖ + σ` form of `integral_stochUMPL_init_le`. -/
theorem integral_stochUMPL_init_le_norm_add_sigma {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    ∫ ω, stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) (k + 1) ∂μ ≤
      8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + ‖g z₀‖ + σ := by
  have h1 := integral_stochUMPL_init_le hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder horacle
    h_indep hξ_law k
  have hid := ((hξ_law 0).comp (horacle.measurable_apply z₀).norm).integral_eq
  change ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ = ∫ ξ', ‖gStoch z₀ ξ'‖ ∂νξ at hid
  linarith [horacle.integral_norm_le hz₀]

end StepSizeBounds

end Papers.arxiv_2407_17519
