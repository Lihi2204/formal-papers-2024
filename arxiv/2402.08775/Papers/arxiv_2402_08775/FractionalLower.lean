module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Fractional Online Hypergraph Matching: Water-Filling Lower Bound

This module formalizes Algorithm 1 (`alg:water_filling`, `main.tex:330-337`), its two
illustrative scenarios (`main.tex:343-346`), its primal-dual analysis (`main.tex:355-437`), and
Theorem `thm:frac_lb` (`main.tex:350-353`) of Thorben Tröbst and Rajan Udwani,
*Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`), under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2402_08775.wfBase`, `Papers.arxiv_2402_08775.wfPrice`,
  `Papers.arxiv_2402_08775.wfStep`, `Papers.arxiv_2402_08775.waterFillingAlg`: Algorithm 1
  (`Hypergraph Water-Filling`, `main.tex:330-337`).
* `Papers.arxiv_2402_08775.wfRevenue`, `Papers.arxiv_2402_08775.wfUtility`: dual variables
  `r_i` and `u_e` from the primal-dual analysis (`main.tex:358-373`).
* `Papers.arxiv_2402_08775.wfError`: explicit `o(1)` error term
  `f(k) = (1 + ln(ln k)) / (ln k + ln(ln k))` for `k ≥ 3` (`f(k) = 1` for `k < 3`).

## Main results

* `Papers.arxiv_2402_08775.wfStep_continuous_spec`: exact equivalence between `wfStep` and the
  continuous water-filling rule of Algorithm 1 (`main.tex:333-334`).
* `Papers.arxiv_2402_08775.wfStep_scenario_i`, `Papers.arxiv_2402_08775.wfStep_scenario_ii`:
  illustrative scenarios `(i)` and `(ii)` (`main.tex:343-346`).
* `Papers.arxiv_2402_08775.wf_dual_sum_eq_alg` (`dual1`, `main.tex:359`) and
  `Papers.arxiv_2402_08775.wf_dual_edge_ge` (`dual2`, `main.tex:360`).
* `Papers.arxiv_2402_08775.waterFillingAlg_competitive_exact`: exact competitive ratio
  `(1 - 1 / ln k) / (ln k + ln(ln k))` for all `k ≥ 3`.
* `Papers.arxiv_2402_08775.thm_frac_lb` (`thm:frac_lb`, `main.tex:350-353`): existence of a
  non-negative `f(k) → 0` such that Algorithm 1 is `(1 - f(k)) / ln(k)`-competitive for all
  `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2402_08775

section WaterFilling

variable {V : Type*}

/-- The exponential base `k * ln k` used in Algorithm 1 (`alg:water_filling`, `main.tex:333`). -/
noncomputable def wfBase (k : ℕ) : ℝ :=
  (k : ℝ) * Real.log (k : ℝ)

/-- Expansion of `wfBase k` as `k * ln k`. -/
theorem wfBase_eq (k : ℕ) : wfBase k = (k : ℝ) * Real.log (k : ℝ) := by rfl

/-- For `k ≥ 3`, `1 < ln k`. -/
theorem one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) := by
  have h3 : Real.exp 1 < (k : ℝ) := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at hlog

/-- For `k ≥ 3`, `1 < k * ln k`. -/
theorem one_lt_wfBase {k : ℕ} (hk : 3 ≤ k) : 1 < wfBase k := by
  unfold wfBase
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- For `k ≥ 3`, `0 < k * ln k`. -/
theorem wfBase_pos {k : ℕ} (hk : 3 ≤ k) : 0 < wfBase k :=
  lt_trans zero_lt_one (one_lt_wfBase hk)

/-- For `k ≥ 3`, `ln (k * ln k) = ln k + ln (ln k)`. -/
theorem log_wfBase {k : ℕ} (hk : 3 ≤ k) :
    Real.log (wfBase k) = Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
  unfold wfBase
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hk)
  exact Real.log_mul hkpos.ne' hlogpos.ne'

/-- For `k ≥ 3`, `1 < ln (k * ln k)`. -/
theorem one_lt_log_wfBase {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (wfBase k) := by
  rw [log_wfBase hk]
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hloglog : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog
  linarith

/-- Price `∑_{i ∈ e} (k * ln k)^(x_i - 1)` of edge `e` under vertex loads `x` (`main.tex:333`). -/
noncomputable def wfPrice (k : ℕ) (x : V → ℝ) (e : Finset V) : ℝ :=
  ∑ i ∈ e, (wfBase k) ^ (x i - 1)

/-- Scaling identity: increasing the load of every vertex in `e` by `t` multiplies `wfPrice` by
`(k * ln k)^t`. -/
theorem wfPrice_updateLoad [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) (x : V → ℝ) (e : Finset V)
    (t : ℝ) :
    wfPrice k (updateLoad x e t) e = (wfBase k) ^ t * wfPrice k x e := by
  unfold wfPrice
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [updateLoad_of_mem x t hi]
  rw [show x i + t - 1 = t + (x i - 1) by ring, Real.rpow_add (wfBase_pos hk)]

/-- Positivity of `wfPrice` on nonempty edges when `k ≥ 3`. -/
theorem wfPrice_pos {k : ℕ} (hk : 3 ≤ k) (x : V → ℝ) {e : Finset V} (he : e.Nonempty) :
    0 < wfPrice k x e := by
  unfold wfPrice
  exact Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (wfBase_pos hk) _) he

/-- Monotonicity of `wfPrice` in vertex loads when `k ≥ 3`. -/
theorem wfPrice_mono {k : ℕ} (hk : 3 ≤ k) {x y : V → ℝ} (e : Finset V)
    (hxy : ∀ i ∈ e, x i ≤ y i) :
    wfPrice k x e ≤ wfPrice k y e := by
  unfold wfPrice
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_wfBase hk).le (by linarith [hxy i hi])

/-- Closed-form fractional allocation made by Algorithm 1 (`alg:water_filling`, `main.tex:333`)
upon arrival of edge `e` at current vertex loads `x`. -/
noncomputable def wfStep (k : ℕ) (x : V → ℝ) (e : Finset V) : ℝ :=
  if 3 ≤ k ∧ e.Nonempty ∧ wfPrice k x e < 1 then
    -Real.log (wfPrice k x e) / Real.log (wfBase k)
  else 0

/-- `wfStep` is always non-negative. -/
theorem wfStep_nonneg (k : ℕ) (x : V → ℝ) (e : Finset V) : 0 ≤ wfStep k x e := by
  unfold wfStep
  split_ifs with h
  · rcases h with ⟨hk, he, hlt⟩
    have hlogB : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
    have hlogP : Real.log (wfPrice k x e) < 0 := Real.log_neg (wfPrice_pos hk x he) hlt
    exact div_nonneg (by linarith) hlogB.le
  · exact le_rfl

/-- Exact continuous specification of `wfStep` matching Algorithm 1 (`main.tex:333-334`):
for `k ≥ 3`, nonempty `e`, and feasible `x` (`0 ≤ x i ≤ 1`), `y = wfStep k x e` keeps every load
in `[0, 1]`, reaches price `≥ 1` at `t = y`, and whenever `wfPrice k x e < 1`, satisfies
`wfPrice k (updateLoad x e t) e ≤ 1` for `0 ≤ t ≤ y`, `= 1` at `t = y`, and `> 1` for `t > y`. -/
theorem wfStep_continuous_spec [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) {x : V → ℝ} {e : Finset V}
    (hx_nn : ∀ i ∈ e, 0 ≤ x i) (hx_le : ∀ i ∈ e, x i ≤ 1) (he : e.Nonempty) :
    let y := wfStep k x e
    (0 ≤ y ∧ y ≤ 1 ∧ ∀ i ∈ e, x i + y ≤ 1) ∧
    (1 ≤ wfPrice k (updateLoad x e y) e) ∧
    (wfPrice k x e < 1 →
      wfPrice k (updateLoad x e y) e = 1 ∧
      (∀ t, 0 ≤ t → t ≤ y → wfPrice k (updateLoad x e t) e ≤ 1) ∧
      (∀ t, y < t → 1 < wfPrice k (updateLoad x e t) e)) := by
  intro y
  have hB1 : 1 < wfBase k := one_lt_wfBase hk
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  have hPpos : 0 < wfPrice k x e := wfPrice_pos hk x he
  by_cases hlt : wfPrice k x e < 1
  · have hy_eq : y = -Real.log (wfPrice k x e) / Real.log (wfBase k) := by
      simp [y, wfStep, hk, he, hlt]
    have hy0 : 0 ≤ y := wfStep_nonneg k x e
    have hprice_eq : wfPrice k (updateLoad x e y) e = 1 := by
      rw [wfPrice_updateLoad hk, hy_eq, Real.rpow_def_of_pos hBpos]
      have hmul : Real.log (wfBase k) * (-Real.log (wfPrice k x e) / Real.log (wfBase k)) =
          -Real.log (wfPrice k x e) := by
        field_simp [hLpos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log hPpos]
      field_simp [hPpos.ne']
    have hx_after_le : ∀ i ∈ e, x i + y ≤ 1 := by
      intro i hi
      have hterm_le : (wfBase k) ^ (x i + y - 1) ≤ 1 := by
        calc (wfBase k) ^ (x i + y - 1)
            = (wfBase k) ^ (updateLoad x e y i - 1) := by rw [updateLoad_of_mem x y hi]
          _ ≤ ∑ j ∈ e, (wfBase k) ^ (updateLoad x e y j - 1) :=
            Finset.single_le_sum (f := fun j ↦ (wfBase k) ^ (updateLoad x e y j - 1))
              (fun j _ ↦ (Real.rpow_pos_of_pos hBpos _).le) hi
          _ = wfPrice k (updateLoad x e y) e := rfl
          _ = 1 := hprice_eq
      by_contra hgt
      push Not at hgt
      have hgt1 : 1 < (wfBase k) ^ (x i + y - 1) := Real.one_lt_rpow hB1 (by linarith)
      linarith
    have hy1 : y ≤ 1 := by
      obtain ⟨i₀, hi₀⟩ := he
      linarith [hx_nn i₀ hi₀, hx_after_le i₀ hi₀]
    refine ⟨⟨hy0, hy1, hx_after_le⟩, hprice_eq.ge, fun _ ↦ ⟨hprice_eq, ?_, ?_⟩⟩
    · intro t _ hty
      calc wfPrice k (updateLoad x e t) e
          = (wfBase k) ^ t * wfPrice k x e := wfPrice_updateLoad hk x e t
        _ ≤ (wfBase k) ^ y * wfPrice k x e :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hB1.le hty) hPpos.le
        _ = wfPrice k (updateLoad x e y) e := (wfPrice_updateLoad hk x e y).symm
        _ = 1 := hprice_eq
    · intro t hyt
      calc 1 = wfPrice k (updateLoad x e y) e := hprice_eq.symm
        _ = (wfBase k) ^ y * wfPrice k x e := wfPrice_updateLoad hk x e y
        _ < (wfBase k) ^ t * wfPrice k x e :=
          mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hB1 hyt) hPpos
        _ = wfPrice k (updateLoad x e t) e := (wfPrice_updateLoad hk x e t).symm
  · have hy0 : y = 0 := by simp [y, wfStep, hlt]
    have hge1 : 1 ≤ wfPrice k x e := le_of_not_gt hlt
    have hupd : wfPrice k (updateLoad x e y) e = wfPrice k x e := by
      rw [hy0, wfPrice_updateLoad hk, Real.rpow_zero, one_mul]
    refine ⟨⟨hy0.ge, by linarith, fun i hi ↦ by linarith [hx_le i hi]⟩,
      hupd ▸ hge1, fun h ↦ (hlt h).elim⟩

/-- Illustrative Scenario `(i)` (`main.tex:343`): when `x_i = 0` for all `i ∈ e` with `|e| = k`
(`k ≥ 3`), Algorithm 1 allocates `ln(ln k) / (ln k + ln(ln k))`. -/
theorem wfStep_scenario_i {k : ℕ} (hk : 3 ≤ k) {x : V → ℝ} {e : Finset V}
    (hcard : e.card = k) (hx0 : ∀ i ∈ e, x i = 0) :
    wfStep k x e =
      Real.log (Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  have hprice : wfPrice k x e = (Real.log (k : ℝ))⁻¹ := by
    unfold wfPrice
    have hterm : ∀ i ∈ e, (wfBase k) ^ (x i - 1) = (wfBase k)⁻¹ := by
      intro i hi
      rw [hx0 i hi, zero_sub, Real.rpow_neg_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
    unfold wfBase
    field_simp [hkpos.ne', hlogpos.ne']
  have hlt1 : wfPrice k x e < 1 := by
    rw [hprice]
    exact inv_lt_one_of_one_lt₀ hlog
  have hcond : 3 ≤ k ∧ e.Nonempty ∧ wfPrice k x e < 1 := ⟨hk, hne, hlt1⟩
  simp only [wfStep, hcond, and_self, ↓reduceIte]
  rw [hprice, Real.log_inv, neg_neg, log_wfBase hk]

/-- Illustrative Scenario `(ii)` (`main.tex:346`): if at least `√(k ln k)` vertices in `e`
already have load `1 / 2` (and `k ≥ 3`), Algorithm 1 allocates `0` to `e`. -/
theorem wfStep_scenario_ii {k : ℕ} (hk : 3 ≤ k) {x : V → ℝ} {e s : Finset V}
    (hs : s ⊆ e) (hcard : Real.sqrt (wfBase k) ≤ (s.card : ℝ)) (hx : ∀ i ∈ s, x i = 1 / 2) :
    wfStep k x e = 0 := by
  have hBpos : 0 < wfBase k := wfBase_pos hk
  have hsqrt_pos : 0 < Real.sqrt (wfBase k) := Real.sqrt_pos.mpr hBpos
  have hprice_ge : 1 ≤ wfPrice k x e := by
    calc (1 : ℝ)
        = Real.sqrt (wfBase k) * (Real.sqrt (wfBase k))⁻¹ := by
          field_simp [hsqrt_pos.ne']
      _ ≤ (s.card : ℝ) * (Real.sqrt (wfBase k))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hsqrt_pos.le)
      _ = ∑ _i ∈ s, (Real.sqrt (wfBase k))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ s, (wfBase k) ^ (x i - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hx i hi, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hBpos.le,
            ← Real.sqrt_eq_rpow]
      _ ≤ ∑ i ∈ e, (wfBase k) ^ (x i - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ (Real.rpow_pos_of_pos hBpos _).le
  have hnotlt : ¬ wfPrice k x e < 1 := not_lt.mpr hprice_ge
  simp [wfStep, hnotlt]

/-- Algorithm 1 (**Hypergraph Water-Filling**, `alg:water_filling`, `main.tex:330-337`) as a
deterministic fractional online algorithm. -/
noncomputable def waterFillingAlg (V : Type*) (k : ℕ) : DetFracAlg V where
  choose _ load e := wfStep k load e

private theorem runLoad_waterFilling_nonneg [DecidableEq V] (k : ℕ) (arrivals : List (Finset V))
    (v : V) :
    0 ≤ (waterFillingAlg V k).runLoad arrivals v := by
  rw [DetFracAlg.runLoad_eq_sum]
  have hfeas := isFractionalMatching_iff.mp
    ((waterFillingAlg V k).isFractionalMatching_runWeightsVec arrivals)
  exact Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact (hfeas.1 j).1
    · exact le_rfl

private theorem runLoad_waterFilling_le_one [DecidableEq V] (k : ℕ) (arrivals : List (Finset V))
    (v : V) :
    (waterFillingAlg V k).runLoad arrivals v ≤ 1 := by
  rw [DetFracAlg.runLoad_eq_sum]
  exact (isFractionalMatching_iff.mp
    ((waterFillingAlg V k).isFractionalMatching_runWeightsVec arrivals)).2 v

private theorem runLoad_waterFilling_mono [DecidableEq V] (k : ℕ) (a₁ a₂ : List (Finset V))
    (v : V) :
    (waterFillingAlg V k).runLoad a₁ v ≤ (waterFillingAlg V k).runLoad (a₁ ++ a₂) v := by
  suffices ∀ hist load rest, load v ≤ (waterFillingAlg V k).runLoadFrom hist load rest v by
    rw [DetFracAlg.runLoad_append]
    exact this a₁ ((waterFillingAlg V k).runLoad a₁) a₂
  intro hist load rest
  induction rest generalizing hist load with
  | nil =>
    rw [DetFracAlg.runLoadFrom_nil]
  | cons e rest ih =>
    rw [DetFracAlg.runLoadFrom_cons]
    refine le_trans ?_ (ih (hist ++ [e]) _)
    by_cases hv : v ∈ e
    · rw [updateLoad_of_mem _ _ hv]
      linarith [fracStep_nonneg load e ((waterFillingAlg V k).choose hist load e)]
    · rw [updateLoad_of_notMem _ _ hv]

private theorem runWeights_waterFilling_append_singleton [DecidableEq V] {k : ℕ} (hk : 3 ≤ k)
    (hist : List (Finset V)) {e : Finset V} (he : e.Nonempty) :
    (waterFillingAlg V k).runWeights (hist ++ [e]) =
      (waterFillingAlg V k).runWeights hist ++
        [wfStep k ((waterFillingAlg V k).runLoad hist) e] := by
  rw [DetFracAlg.runWeights_append, DetFracAlg.runWeightsFrom_cons]
  dsimp only
  rw [DetFracAlg.runWeightsFrom_nil]
  congr 1
  have hspec := wfStep_continuous_spec hk
    (fun i _ ↦ runLoad_waterFilling_nonneg k hist i)
    (fun i _ ↦ runLoad_waterFilling_le_one k hist i) he
  have hstep :
      fracStep ((waterFillingAlg V k).runLoad hist) e
        ((waterFillingAlg V k).choose hist ((waterFillingAlg V k).runLoad hist) e) =
      wfStep k ((waterFillingAlg V k).runLoad hist) e :=
    fracStep_eq_self hspec.1.1 hspec.1.2.1 hspec.1.2.2
  simp [hstep]

private theorem runLoad_waterFilling_append_singleton [DecidableEq V] {k : ℕ} (hk : 3 ≤ k)
    (hist : List (Finset V)) {e : Finset V} (he : e.Nonempty) :
    (waterFillingAlg V k).runLoad (hist ++ [e]) =
      updateLoad ((waterFillingAlg V k).runLoad hist) e
        (wfStep k ((waterFillingAlg V k).runLoad hist) e) := by
  rw [DetFracAlg.runLoad_append, DetFracAlg.runLoadFrom_cons, DetFracAlg.runLoadFrom_nil]
  have hspec := wfStep_continuous_spec hk
    (fun i _ ↦ runLoad_waterFilling_nonneg k hist i)
    (fun i _ ↦ runLoad_waterFilling_le_one k hist i) he
  have hstep :
      fracStep ((waterFillingAlg V k).runLoad hist) e
        ((waterFillingAlg V k).choose hist ((waterFillingAlg V k).runLoad hist) e) =
      wfStep k ((waterFillingAlg V k).runLoad hist) e :=
    fracStep_eq_self hspec.1.1 hspec.1.2.1 hspec.1.2.2
  rw [hstep]

/-! ### Primal-dual analysis of Algorithm 1 (`main.tex:355-437`) -/

/-- The finite set of all offline vertices appearing in an arrival sequence. -/
def usedVerts [DecidableEq V] (arrivals : List (Finset V)) : Finset V :=
  arrivals.foldr (· ∪ ·) ∅

/-- Every vertex in an arriving edge belongs to `usedVerts arrivals`. -/
theorem subset_usedVerts_of_mem [DecidableEq V] {arrivals : List (Finset V)} {e : Finset V}
    (he : e ∈ arrivals) :
    e ⊆ usedVerts arrivals := by
  induction arrivals with
  | nil => cases he
  | cons a rest ih =>
    simp only [usedVerts, List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | hrest
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hrest) Finset.subset_union_right

/-- Outside `usedVerts arrivals`, every vertex has load `0`. -/
theorem runLoad_eq_zero_of_notMem_usedVerts [DecidableEq V] (A : DetFracAlg V)
    (arrivals : List (Finset V)) {v : V} (hv : v ∉ usedVerts arrivals) :
    A.runLoad arrivals v = 0 := by
  rw [DetFracAlg.runLoad_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : v ∉ arrivals[j.1] := fun h ↦ hv (subset_usedVerts_of_mem (List.getElem_mem j.2) h)
  simp [hnot]

/-- Vertex dual variable ("revenue") `r_i = ∫_0^{x_i} (k ln k)^{t - 1} dt`
(`main.tex:367-368, 414, 429-431`). -/
noncomputable def wfRevenue [DecidableEq V] (k : ℕ) (arrivals : List (Finset V)) (v : V) : ℝ :=
  ((wfBase k) ^ ((waterFillingAlg V k).runLoad arrivals v - 1) - (wfBase k) ^ (-1 : ℝ)) /
    Real.log (wfBase k)

/-- Edge dual variable ("utility") `u_e = y_e - ∑_{i ∈ e} Δr_i` (`main.tex:369-373`). -/
noncomputable def wfUtility [DecidableEq V] (k : ℕ) (arrivals : List (Finset V))
    (j : Fin arrivals.length) : ℝ :=
  let xBefore := (waterFillingAlg V k).runLoad (arrivals.take j.1)
  let e := arrivals[j.1]
  let y := (waterFillingAlg V k).runWeightsVec arrivals j
  let xAfter := updateLoad xBefore e y
  y - ∑ i ∈ e, ((wfBase k) ^ (xAfter i - 1) - (wfBase k) ^ (xBefore i - 1)) / Real.log (wfBase k)

/-- Vertex revenue `r_i` is non-negative when `k ≥ 3`. -/
theorem wfRevenue_nonneg [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) (arrivals : List (Finset V))
    (v : V) :
    0 ≤ wfRevenue k arrivals v := by
  unfold wfRevenue
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  have hnn : 0 ≤ (waterFillingAlg V k).runLoad arrivals v :=
    runLoad_waterFilling_nonneg k arrivals v
  have hpow : (wfBase k) ^ (-1 : ℝ) ≤
      (wfBase k) ^ ((waterFillingAlg V k).runLoad arrivals v - 1) :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_wfBase hk).le (by linarith)
  exact div_nonneg (sub_nonneg.mpr hpow) hLpos.le

/-- Vertex revenue vanishes outside `usedVerts arrivals`. -/
theorem wfRevenue_eq_zero_of_notMem [DecidableEq V] (k : ℕ) (arrivals : List (Finset V))
    {v : V} (hv : v ∉ usedVerts arrivals) :
    wfRevenue k arrivals v = 0 := by
  unfold wfRevenue
  rw [runLoad_eq_zero_of_notMem_usedVerts _ _ hv, zero_sub, sub_self, zero_div]

private theorem wfUtility_step_nonneg [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) {x : V → ℝ}
    {e : Finset V} (hx_nn : ∀ i ∈ e, 0 ≤ x i) (hx_le : ∀ i ∈ e, x i ≤ 1) (he : e.Nonempty) :
    let y := wfStep k x e
    let xAfter := updateLoad x e y
    0 ≤ y - ∑ i ∈ e,
      ((wfBase k) ^ (xAfter i - 1) - (wfBase k) ^ (x i - 1)) / Real.log (wfBase k) := by
  intro y xAfter
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  by_cases hlt : wfPrice k x e < 1
  · have hy_eq : y = -Real.log (wfPrice k x e) / Real.log (wfBase k) := by
      simp [y, wfStep, hk, he, hlt]
    have hspec := wfStep_continuous_spec hk hx_nn hx_le he
    have hPafter : wfPrice k xAfter e = 1 := (hspec.2.2 hlt).1
    have hsum :
        (∑ i ∈ e, ((wfBase k) ^ (xAfter i - 1) - (wfBase k) ^ (x i - 1)) / Real.log (wfBase k)) =
          (1 - wfPrice k x e) / Real.log (wfBase k) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      change (wfPrice k xAfter e - wfPrice k x e) / Real.log (wfBase k) = _
      rw [hPafter]
    rw [hsum, hy_eq, ← sub_div]
    refine div_nonneg ?_ hLpos.le
    have hlog := Real.log_le_sub_one_of_pos (wfPrice_pos hk x he)
    linarith
  · have hy0 : y = 0 := by simp [y, wfStep, hlt]
    have hxeq : ∀ i ∈ e, xAfter i = x i := fun i hi ↦ by
      simp only [xAfter, updateLoad_of_mem _ _ hi, hy0, add_zero]
    have hsum0 :
        (∑ i ∈ e, ((wfBase k) ^ (xAfter i - 1) - (wfBase k) ^ (x i - 1)) / Real.log (wfBase k)) =
          0 := Finset.sum_eq_zero fun i hi ↦ by rw [hxeq i hi, sub_self, zero_div]
    rw [hy0, hsum0, sub_self]

/-- Edge utility `u_e` is non-negative for every arriving nonempty edge when `k ≥ 3`. -/
theorem wfUtility_nonneg [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) {arrivals : List (Finset V)}
    (hne : ∀ e ∈ arrivals, e.Nonempty) (j : Fin arrivals.length) :
    0 ≤ wfUtility k arrivals j := by
  unfold wfUtility
  have hne_j : arrivals[j.1].Nonempty := hne _ (List.getElem_mem j.2)
  have hy_eq : (waterFillingAlg V k).runWeightsVec arrivals j =
      wfStep k ((waterFillingAlg V k).runLoad (arrivals.take j.1)) arrivals[j.1] := by
    have hsplit : arrivals = (arrivals.take j.1 ++ [arrivals[j.1]]) ++ arrivals.drop (j.1 + 1) := by
      rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
        List.take_append_drop]
    have htk_len : (arrivals.take j.1).length = j.1 := by
      rw [List.length_take, Nat.min_eq_left j.2.le]
    have h1 := (waterFillingAlg V k).runWeights_append (arrivals.take j.1 ++ [arrivals[j.1]])
      (arrivals.drop (j.1 + 1))
    rw [← hsplit, runWeights_waterFilling_append_singleton hk (arrivals.take j.1) hne_j] at h1
    have hget : (waterFillingAlg V k).runWeightsVec arrivals j =
        (((waterFillingAlg V k).runWeights (arrivals.take j.1) ++
          [wfStep k ((waterFillingAlg V k).runLoad (arrivals.take j.1)) arrivals[j.1]]) ++
          (waterFillingAlg V k).runWeightsFrom _ _ (arrivals.drop (j.1 + 1)))[j.1]'(by
            rw [← h1, DetFracAlg.length_runWeights]; exact j.2) := by
      rw [DetFracAlg.runWeightsVec_eq_getElem]
      congr 1
    rw [hget, List.getElem_append_left (by simp [htk_len]),
      List.getElem_append_right (by simp [htk_len])]
    simp [htk_len]
  rw [hy_eq]
  exact wfUtility_step_nonneg hk
    (fun i _ ↦ runLoad_waterFilling_nonneg k (arrivals.take j.1) i)
    (fun i _ ↦ runLoad_waterFilling_le_one k (arrivals.take j.1) i) hne_j

/-- **Dual Equation (1) (`dual1`, `main.tex:359, 372-373`)**: the sum of all edge utilities and
vertex revenues equals the total fractional matching weight `ALG` produced by Algorithm 1. -/
theorem wf_dual_sum_eq_alg [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) {arrivals : List (Finset V)}
    (hne : ∀ e ∈ arrivals, e.Nonempty) :
    (∑ j : Fin arrivals.length, wfUtility k arrivals j) +
      (∑ v ∈ usedVerts arrivals, wfRevenue k arrivals v) =
      (waterFillingAlg V k).totalWeight arrivals := by
  induction arrivals using List.reverseRecOn with
  | nil =>
    simp [usedVerts, DetFracAlg.totalWeight_eq_list_sum, DetFracAlg.runWeights_nil]
  | append_singleton hist e ih =>
    have hne_hist : ∀ f ∈ hist, f.Nonempty := fun f hf ↦ hne f (by simp [hf])
    have hne_e : e.Nonempty := hne e (by simp)
    have hih := ih hne_hist
    have hW := runWeights_waterFilling_append_singleton hk hist hne_e
    have hL := runLoad_waterFilling_append_singleton hk hist hne_e
    let y := wfStep k ((waterFillingAlg V k).runLoad hist) e
    have hAlg : (waterFillingAlg V k).totalWeight (hist ++ [e]) =
        (waterFillingAlg V k).totalWeight hist + y := by
      rw [DetFracAlg.totalWeight_eq_list_sum, hW, List.sum_append, List.sum_singleton,
        ← DetFracAlg.totalWeight_eq_list_sum]
    -- Split the utility sum into `hist` + last edge `e`.
    have hUtil :
        (∑ j : Fin (hist ++ [e]).length, wfUtility k (hist ++ [e]) j) =
          (∑ j : Fin hist.length, wfUtility k hist j) +
            (y - ∑ i ∈ e,
              ((wfBase k) ^ (updateLoad ((waterFillingAlg V k).runLoad hist) e y i - 1) -
                (wfBase k) ^ ((waterFillingAlg V k).runLoad hist i - 1)) /
                Real.log (wfBase k)) := by
      let eFin : Fin (hist.length + 1) ≃ Fin (hist ++ [e]).length := finCongr (by simp)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        unfold wfUtility
        have htake : (hist ++ [e]).take j.1 = hist.take j.1 := by
          rw [List.take_append_of_le_length j.2.le]
        have hgetE : (hist ++ [e])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = hist[j.1] :=
          List.getElem_append_left j.2
        have hgetW : (waterFillingAlg V k).runWeightsVec (hist ++ [e]) (eFin j.castSucc) =
            (waterFillingAlg V k).runWeightsVec hist j := by
          rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
          simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
          have hget' :
              ((waterFillingAlg V k).runWeights (hist ++ [e]))[j.1]'(by
                rw [DetFracAlg.length_runWeights]; simp [Nat.lt_succ_of_lt j.2]) =
              ((waterFillingAlg V k).runWeights hist ++ [y])[j.1]'(by
                rw [← hW, DetFracAlg.length_runWeights]; simp [Nat.lt_succ_of_lt j.2]) := by
            congr 1
          rw [hget', List.getElem_append_left (by rw [DetFracAlg.length_runWeights]; exact j.2)]
        rw [hgetW]
        simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, htake, hgetE]
      · unfold wfUtility
        have htake : (hist ++ [e]).take hist.length = hist := by simp
        have hgetE : (hist ++ [e])[hist.length]'(by simp) = e := by simp
        have hgetW :
            (waterFillingAlg V k).runWeightsVec (hist ++ [e]) (eFin (Fin.last hist.length)) =
              y := by
          rw [DetFracAlg.runWeightsVec_eq_getElem]
          simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_last]
          have hget' :
              ((waterFillingAlg V k).runWeights (hist ++ [e]))[hist.length]'(by
                rw [DetFracAlg.length_runWeights]; simp) =
              ((waterFillingAlg V k).runWeights hist ++ [y])[hist.length]'(by
                rw [← hW, DetFracAlg.length_runWeights]; simp) := by
            congr 1
          rw [hget', List.getElem_append_right (by rw [DetFracAlg.length_runWeights])]
          simp [DetFracAlg.length_runWeights]
        rw [hgetW]
        simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_last, htake, hgetE]
    -- Compute the revenue increment on `usedVerts (hist ++ [e]) = usedVerts hist ∪ e`.
    have hUsed : usedVerts (hist ++ [e]) = usedVerts hist ∪ e := by
      unfold usedVerts
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      have hfold : ∀ l : List (Finset V), l.foldr (· ∪ ·) e = l.foldr (· ∪ ·) ∅ ∪ e := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih' => simp only [List.foldr_cons, ih', Finset.union_assoc]
      exact hfold hist
    have hRev :
        (∑ v ∈ usedVerts (hist ++ [e]), wfRevenue k (hist ++ [e]) v) =
          (∑ v ∈ usedVerts hist, wfRevenue k hist v) +
            ∑ i ∈ e,
              ((wfBase k) ^ (updateLoad ((waterFillingAlg V k).runLoad hist) e y i - 1) -
                (wfBase k) ^ ((waterFillingAlg V k).runLoad hist i - 1)) / Real.log (wfBase k) := by
      have hsub_hist : usedVerts hist ⊆ usedVerts (hist ++ [e]) := by
        rw [hUsed]; exact Finset.subset_union_left
      have hsub_e : e ⊆ usedVerts (hist ++ [e]) := by
        rw [hUsed]; exact Finset.subset_union_right
      have hpad :
          (∑ v ∈ usedVerts (hist ++ [e]), wfRevenue k hist v) =
            ∑ v ∈ usedVerts hist, wfRevenue k hist v := by
        refine (Finset.sum_subset hsub_hist fun v _ hvnot ↦
          wfRevenue_eq_zero_of_notMem k hist hvnot).symm
      rw [← hpad]
      have hdiff :
          (∑ v ∈ usedVerts (hist ++ [e]), (wfRevenue k (hist ++ [e]) v - wfRevenue k hist v)) =
            ∑ i ∈ e,
              ((wfBase k) ^ (updateLoad ((waterFillingAlg V k).runLoad hist) e y i - 1) -
                (wfBase k) ^ ((waterFillingAlg V k).runLoad hist i - 1)) / Real.log (wfBase k) := by
        rw [← Finset.sum_subset hsub_e]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold wfRevenue
          rw [hL]
          ring
        · intro v _ hvnot
          unfold wfRevenue
          rw [hL, updateLoad_of_notMem _ _ hvnot, sub_self]
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    rw [hUtil, hRev, hAlg]
    linarith

/-- **Dual Equation (2) (`dual2`, `main.tex:360, 409-436`)**: for every arriving edge `e`
(`1 ≤ |e| ≤ k`, `k ≥ 3`), the dual constraint
`u_e + ∑_{i ∈ e} r_i ≥ (1 - 1 / ln k) / (ln k + ln(ln k))` holds. -/
theorem wf_dual_edge_ge [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) {arrivals : List (Finset V)}
    (hne : ∀ e ∈ arrivals, e.Nonempty) (hrank : IsRankK k arrivals) (j : Fin arrivals.length) :
    (1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) ≤
      wfUtility k arrivals j + ∑ i ∈ arrivals[j.1], wfRevenue k arrivals i := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one (one_lt_log_wfBase hk)
  have hne_j : arrivals[j.1].Nonempty := hne _ (List.getElem_mem j.2)
  have hcard_le : (arrivals[j.1].card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (isRankK_iff.mp hrank) _ (List.getElem_mem j.2)
  -- Immediately after processing edge `j`, its price is at least `1`.
  have hprice_after : 1 ≤ wfPrice k ((waterFillingAlg V k).runLoad (arrivals.take (j.1 + 1)))
      arrivals[j.1] := by
    have htake_eq : arrivals.take (j.1 + 1) = arrivals.take j.1 ++ [arrivals[j.1]] :=
      List.take_add_one (l := arrivals) (i := j.1) |>.trans (by simp [j.2])
    rw [htake_eq, runLoad_waterFilling_append_singleton hk (arrivals.take j.1) hne_j]
    exact (wfStep_continuous_spec hk
      (fun i _ ↦ runLoad_waterFilling_nonneg k (arrivals.take j.1) i)
      (fun i _ ↦ runLoad_waterFilling_le_one k (arrivals.take j.1) i) hne_j).2.1
  -- Since loads are monotone, the final price is also at least `1`.
  have hprice_final : 1 ≤ wfPrice k ((waterFillingAlg V k).runLoad arrivals) arrivals[j.1] := by
    refine hprice_after.trans (wfPrice_mono hk arrivals[j.1] fun i _ ↦ ?_)
    conv_rhs => rw [← List.take_append_drop (j.1 + 1) arrivals]
    exact runLoad_waterFilling_mono k _ _ i
  have hsum_rev :
      (∑ i ∈ arrivals[j.1], wfRevenue k arrivals i) =
        (wfPrice k ((waterFillingAlg V k).runLoad arrivals) arrivals[j.1] -
          (arrivals[j.1].card : ℝ) * (wfBase k)⁻¹) / Real.log (wfBase k) := by
    unfold wfRevenue wfPrice
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Real.rpow_neg_one]
  have hcard_div : (arrivals[j.1].card : ℝ) * (wfBase k)⁻¹ ≤ 1 / Real.log (k : ℝ) := by
    unfold wfBase
    have h1 : (arrivals[j.1].card : ℝ) * ((k : ℝ) * Real.log (k : ℝ))⁻¹ ≤
        (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have h2 : (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ))⁻¹ = 1 / Real.log (k : ℝ) := by
      field_simp [hkpos.ne', hlogpos.ne']
    linarith
  have hrev_ge :
      (1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) ≤
        ∑ i ∈ arrivals[j.1], wfRevenue k arrivals i := by
    rw [hsum_rev, ← log_wfBase hk]
    exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  linarith [wfUtility_nonneg hk hne j]

/-- Exact non-asymptotic competitive ratio of Algorithm 1 (`main.tex:355-437`): for every `k ≥ 3`
and every `k`-uniform arrival sequence, Algorithm 1 achieves competitive ratio
`(1 - 1 / ln k) / (ln k + ln(ln k))`. -/
theorem waterFillingAlg_competitive_exact (V : Type*) [DecidableEq V] {k : ℕ} (hk : 3 ≤ k) :
    IsDetFracCompetitive k (waterFillingAlg V k)
      ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) := by
  rw [isDetFracCompetitive_iff]
  intro arrivals hu x hx
  rw [isFractionalMatching_iff] at hx
  have hne : ∀ e ∈ arrivals, e.Nonempty := fun e he ↦ hu.nonempty_of_pos (by omega) he
  set c := (1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))
  calc c * fracMatchingVal x
      = ∑ j : Fin arrivals.length, x j * c := by
        rw [fracMatchingVal_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ ≤ ∑ j : Fin arrivals.length, x j *
          (wfUtility k arrivals j + ∑ i ∈ arrivals[j.1], wfRevenue k arrivals i) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (wf_dual_edge_ge hk hne hu.isRankK j) (hx.1 j).1
    _ = (∑ j : Fin arrivals.length, x j * wfUtility k arrivals j) +
          (∑ j : Fin arrivals.length, ∑ i ∈ arrivals[j.1], x j * wfRevenue k arrivals i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ j : Fin arrivals.length, wfUtility k arrivals j) +
          (∑ v ∈ usedVerts arrivals, wfRevenue k arrivals v) := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun j _ ↦ ?_
          have hu_nn := wfUtility_nonneg hk hne j
          calc x j * wfUtility k arrivals j ≤ 1 * wfUtility k arrivals j :=
                mul_le_mul_of_nonneg_right (hx.1 j).2 hu_nn
            _ = wfUtility k arrivals j := one_mul _
        · have hswap :
              (∑ j : Fin arrivals.length, ∑ i ∈ arrivals[j.1], x j * wfRevenue k arrivals i) =
                ∑ v ∈ usedVerts arrivals,
                  wfRevenue k arrivals v *
                    (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then x j else 0) := by
            have h1 : ∀ j : Fin arrivals.length,
                (∑ i ∈ arrivals[j.1], x j * wfRevenue k arrivals i) =
                  ∑ v ∈ usedVerts arrivals,
                    if v ∈ arrivals[j.1] then wfRevenue k arrivals v * x j else 0 := by
              intro j
              rw [← Finset.sum_filter]
              have hfilt : (usedVerts arrivals).filter (· ∈ arrivals[j.1]) = arrivals[j.1] := by
                ext v
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hv ↦ subset_usedVerts_of_mem (List.getElem_mem j.2) hv
              rw [hfilt]
              refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
          rw [hswap]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          calc wfRevenue k arrivals v *
                (∑ j : Fin arrivals.length, if v ∈ arrivals[j.1] then x j else 0)
              ≤ wfRevenue k arrivals v * 1 :=
                mul_le_mul_of_nonneg_left (hx.2 v) (wfRevenue_nonneg hk arrivals v)
            _ = wfRevenue k arrivals v := mul_one _
    _ = (waterFillingAlg V k).totalWeight arrivals := wf_dual_sum_eq_alg hk hne

/-- Explicit non-negative `o(1)` error term for Theorem `thm:frac_lb`:
`wfError k = (1 + ln(ln k)) / (ln k + ln(ln k))` for `k ≥ 3` and `1` for `k < 3`. -/
noncomputable def wfError (k : ℕ) : ℝ :=
  if 3 ≤ k then
    (1 + Real.log (Real.log (k : ℝ))) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))
  else 1

/-- Value of `wfError k` for `k ≥ 3`. -/
theorem wfError_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    wfError k =
      (1 + Real.log (Real.log (k : ℝ))) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
  simp [wfError, hk]

/-- `wfError k ≤ 1` for every `k`. -/
theorem wfError_le_one (k : ℕ) : wfError k ≤ 1 := by
  unfold wfError
  split_ifs with hk
  · have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
    have hloglog : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog
    rw [div_le_one (by linarith)]
    linarith
  · exact le_rfl

/-- `wfError` is a non-negative `o(1)` function (`AsymptoticError wfError`). -/
theorem asymptoticError_wfError : AsymptoticError wfError := by
  rw [asymptoticError_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · unfold wfError
    split_ifs with hk
    · have hlog := one_lt_log_of_three_le hk
      have hloglog : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  · rw [Metric.tendsto_atTop]
    intro ε hε
    -- For `k` large enough that `ln k ≥ max 2 (9 / ε^2)`:
    -- `ln (ln k) ≤ 2 √(ln k)`, so `wfError k ≤ (1 + 2 √(ln k)) / ln k ≤ 3 / √(ln k) < ε`.
    let M : ℝ := max 4 (16 / ε ^ 2)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp M)
    refine ⟨max 3 N, fun k hk ↦ ?_⟩
    have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
    have hkN : N ≤ k := le_trans (le_max_right _ _) hk
    have hlog_gt : M < Real.log (k : ℝ) := by
      have hexp_lt : Real.exp M < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hkN)
      have h := Real.log_lt_log (Real.exp_pos M) hexp_lt
      rwa [Real.log_exp] at h
    have hlog4 : 4 < Real.log (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlog_gt
    have hlog_eps : 16 / ε ^ 2 < Real.log (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_gt
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (k : ℝ)) := by
      have hsq : Real.log (k : ℝ) = Real.sqrt (Real.log (k : ℝ)) ^ 2 :=
        (Real.sq_sqrt hlog_pos.le).symm
      have h1 : Real.log (Real.log (k : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (k : ℝ))) := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) :=
      Real.log_pos (one_lt_log_of_three_le hk3)
    have hwf_nn : 0 ≤ wfError k := by
      simp only [wfError, hk3, ↓reduceIte]
      exact div_nonneg (by linarith) (by linarith)
    have hwf_lt : wfError k < ε := by
      simp only [wfError, hk3, ↓reduceIte]
      have h1_le_sqrt : 1 ≤ Real.sqrt (Real.log (k : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hnum : 1 + Real.log (Real.log (k : ℝ)) ≤ 3 * Real.sqrt (Real.log (k : ℝ)) := by
        linarith
      have hden : Real.log (k : ℝ) ≤ Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by linarith
      have hdiv1 :
          (1 + Real.log (Real.log (k : ℝ))) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) ≤
            (3 * Real.sqrt (Real.log (k : ℝ))) / Real.log (k : ℝ) :=
        calc (1 + Real.log (Real.log (k : ℝ))) /
                (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))
            ≤ (3 * Real.sqrt (Real.log (k : ℝ))) /
                (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ (3 * Real.sqrt (Real.log (k : ℝ))) / Real.log (k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hlog_pos hden
      have hsimp : (3 * Real.sqrt (Real.log (k : ℝ))) / Real.log (k : ℝ) =
          3 / Real.sqrt (Real.log (k : ℝ)) := by
        have hsq : Real.sqrt (Real.log (k : ℝ)) * Real.sqrt (Real.log (k : ℝ)) = Real.log (k : ℝ) :=
          Real.mul_self_sqrt hlog_pos.le
        field_simp [hsqrt_pos.ne', hlog_pos.ne']
        linarith
      have h4_lt : 4 / ε < Real.sqrt (Real.log (k : ℝ)) := by
        have hsq : (4 / ε) ^ 2 < Real.log (k : ℝ) := by
          rw [div_pow]; norm_num; exact hlog_eps
        have h := Real.sqrt_lt_sqrt (sq_nonneg (4 / ε)) hsq
        rwa [Real.sqrt_sq (by positivity)] at h
      have h3_lt : 3 / Real.sqrt (Real.log (k : ℝ)) < ε := by
        rw [div_lt_iff₀ hsqrt_pos]
        have h4 : 4 < ε * Real.sqrt (Real.log (k : ℝ)) := by
          have := (div_lt_iff₀ hε).mp h4_lt
          linarith
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hwf_nn]
    exact hwf_lt

/-- **Theorem (`thm:frac_lb`, `main.tex:350-353`, Informal Theorem 2 lower bound
`main.tex:115-117`)**: there exists a non-negative function `f(k)` with `lim_{k → ∞} f(k) = 0` such
that Algorithm 1 (`waterFillingAlg V k`) is `(1 - f(k)) / ln(k)`-competitive for the fractional
`k`-uniform online hypergraph matching problem for every `k ≥ 2`. -/
theorem thm_frac_lb :
    ∃ f : ℕ → ℝ, AsymptoticError f ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type*) [DecidableEq V],
        IsDetFracCompetitive k (waterFillingAlg V k) ((1 - f k) / Real.log (k : ℝ)) := by
  refine ⟨wfError, asymptoticError_wfError, fun k hk V _ ↦ ?_⟩
  by_cases hk3 : 3 ≤ k
  · have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk3
    have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
    have hLpos : 0 < Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
      have := Real.log_pos hlog; linarith
    have heq : (1 - wfError k) / Real.log (k : ℝ) =
        (1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by
      simp only [wfError, hk3, ↓reduceIte]
      field_simp [hlogpos.ne', hLpos.ne']
      ring
    rw [heq]
    exact waterFillingAlg_competitive_exact V hk3
  · have hk2 : k = 2 := by omega
    subst hk2
    rw [isDetFracCompetitive_iff]
    intro arrivals _ x _
    simp only [wfError, show ¬ (3 ≤ 2) by omega, ↓reduceIte, sub_self, zero_div, zero_mul]
    exact (waterFillingAlg V 2).totalWeight_nonneg arrivals

end WaterFilling

end Papers.arxiv_2402_08775
